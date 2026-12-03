//! Novel "Glass-Break" Honest-Minority Recovery & Compact `< 4 KB` Universal Fraud Certificates
//! for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code, zero admin keys.
//!
//! # Honest Threat Model Under a 99.9% Malicious Cartel (`f > (N - 1) / 3`)
//! Under standard BFT / FLP impossibility, no protocol can maintain uninterrupted automatic
//! liveness if `> 1/3` (up to `99.9%`!) of active validators collude to equivocate or sign
//! invalid state transitions. Vernam ALWAYS chooses **Safety over Liveness** - and then uses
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
//!    compromised, ONLY shard `k` freezes and reconstitutes - all other healthy shards continue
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
    ct_eq_32, domain_digest_256,
};
use crate::tokenomics::{SlashingOffense, TokenomicsEngine, ValidatorId};

/// Hard wire size cap for any serialized [`UniversalFraudCert`] (16 KiB, H-10).
/// Large enough to carry full WOTS+ equivocation pairs (> 5 KB), multi-parent DAG equivocation
/// proofs, lossless `StateFraudProof` witnesses, and full `ShardDeltaFraudProof` delta batches.
pub const MAX_UNIVERSAL_FRAUD_CERT_BYTES: usize = 16_384;

/// Magic bytes for compact binary [`UniversalFraudCert`].
pub const FRAUD_CERT_MAGIC: [u8; 4] = *b"VRFC";

/// Maximum embedded offender IDs in a single compact [`UniversalFraudCert`].
pub const MAX_CERT_OFFENDERS: usize = 64;

/// Maximum compact evidence payload inside [`UniversalFraudCert`] (`<= 15,360 B`, H-10).
pub const MAX_COMPACT_EVIDENCE_BYTES: usize = 15_360;

/// On-chain registered `ItStreamChannel` anchor required to verify `ChannelDispute` fraud certs
/// without trusting self-referential fields from the dispute payload (C-06).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChannelAnchorRecord {
    pub channel_id: u64,
    pub expected_r: u128,
    pub payer_hash_anchor: Digest32,
    pub counterparty_id: ValidatorId,
}

/// Epoch-aware recovery parent anchor mapping a `RecoveryGenesisHeader::header_hash()` to the
/// underlying pre-recovery parent `BlockHeader` (or `None` for height-0 canonical empty genesis)
/// and the authorized `recovery_epoch` (`HIGH-10`, `R15-CRIT-04`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoveryParentAnchorEntry {
    pub shard_id: u16,
    pub parent_checkpoint_height: u64,
    pub recovery_epoch: u64,
    pub pre_recovery_parent_header: Option<crate::safety_finality::BlockHeader>,
    /// Pre-recovery parent checkpoint hash replaced by this recovery genesis (`R15-CRIT-04`).
    pub pre_recovery_parent_hash: Option<Digest32>,
}

/// Canonical verification context anchoring [`UniversalFraudCert`] checks to chain state (C-02, C-03, C-06, C-07, M-02, M-04, HIGH-10).
#[derive(Clone, Copy)]
pub struct UniversalFraudVerifyContext<'a> {
    pub chain_id: u64,
    pub active_committee: Option<&'a BTreeSet<ValidatorId>>,
    /// Historical committees indexed by epoch so `ShieldWithdraw` (`VSW2`) fraud proofs from
    /// epoch `E` are strictly verified against epoch `E`'s committee (C-03).
    pub committees_by_epoch: Option<&'a BTreeMap<u64, BTreeSet<ValidatorId>>>,
    /// Authenticated finalized parent `BlockHeader`s keyed by `parent.header_hash()` (C-02).
    pub known_parent_headers: Option<&'a BTreeMap<Digest32, crate::safety_finality::BlockHeader>>,
    /// Epoch-aware recovery parent anchors keyed by `RecoveryGenesisHeader::header_hash()` so
    /// post-Glass-Break `StateFraud` certificates at height `cp.height + 1` verify cleanly (HIGH-10).
    pub recovery_parent_anchors: Option<&'a BTreeMap<Digest32, RecoveryParentAnchorEntry>>,
    pub tx_verifier: Option<&'a dyn crate::state_validity::TxAuthVerifier>,
    /// Registered on-chain OTS session delegation certificates (`cert_id -> owner_vid`, M-04).
    pub registered_session_certs: Option<&'a BTreeMap<Digest32, ValidatorId>>,
    /// Registered on-chain `AgentCapabilityCert` map (`cert_id -> (owner_vid, cert)`) required to
    /// cryptographically verify `CAPB` proofs without stateless bypasses (M-02, H-25).
    pub registered_cap_certs:
        Option<&'a BTreeMap<Digest32, (ValidatorId, crate::agent_capability::AgentCapabilityCert)>>,
    pub channel_anchors: Option<&'a BTreeMap<u64, ChannelAnchorRecord>>,
    /// Anchored pre-opening BDOZ `(k, s)` commitments `(session_id, victim_vid, culprit_vid) -> digest` (C-03).
    pub bdoz_key_commitments: Option<&'a crate::state_validity::BdozKeyCommitmentMap>,
    /// Canonical `GenesisConfig::genesis_hash()` (domain `VRNM_GENESIS_V2`) anchoring height-1
    /// `StateFraud` certs on genesis-anchored chains (`R15-HIGH-05`).
    pub genesis_hash: Option<Digest32>,
    /// Applied Glass-Break recovery boundaries `(rec_height, rec_epoch)` preventing cross-epoch
    /// or same-epoch recovery-straddling `Equivocation` certs from slashing honest survivors
    /// (`R15-CRIT-04`, `R15-HIGH-03`).
    pub recovery_boundaries: Option<&'a [(u64, u64)]>,
}

impl Default for UniversalFraudVerifyContext<'_> {
    fn default() -> Self {
        Self {
            chain_id: 1,
            active_committee: None,
            committees_by_epoch: None,
            known_parent_headers: None,
            recovery_parent_anchors: None,
            tx_verifier: None,
            registered_session_certs: None,
            registered_cap_certs: None,
            channel_anchors: None,
            bdoz_key_commitments: None,
            genesis_hash: None,
            recovery_boundaries: None,
        }
    }
}

/// Maximum number of stored consensus fraud certs / non-consensus dispute hashes per shard (M-17).
pub const MAX_STORED_FRAUD_CERTS: usize = 4_096;

/// Canonical signing payload binding offenders to a `StateFraud` header hash (C-06).
pub fn state_fraud_sign_bytes(
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    offending_block_hash: &Digest32,
) -> Vec<u8> {
    domain_digest_256(
        b"VRNM_STATE_FRAUD_ATTEST_V2",
        &[
            &chain_id.to_le_bytes(),
            &shard_id.to_le_bytes(),
            &epoch.to_le_bytes(),
            offending_block_hash,
        ],
    )
    .to_vec()
}

/// Canonical signing payload binding culprit / committee witnesses to a `SpdzBlame` transcript (C-06).
pub fn spdz_blame_sign_bytes(
    shard_id: u16,
    epoch: u64,
    session_id: u64,
    culprit_vid: ValidatorId,
    blame_bytes: &[u8],
) -> Vec<u8> {
    domain_digest_256(
        b"VRNM_SPDZ_BLAME_ATTEST_V2",
        &[
            &shard_id.to_le_bytes(),
            &epoch.to_le_bytes(),
            &session_id.to_le_bytes(),
            &culprit_vid.to_le_bytes(),
            blame_bytes,
        ],
    )
    .to_vec()
}

/// Canonical signing payload binding offending shard proposers/validators to a `ShardCheckpointHeader`
/// under the exact production `VRNM_SHARD_CHECKPOINT_V4` domain used by
/// `ShardCheckpointHeader::signing_bytes()` (C-06, C-11).
pub fn shard_delta_sign_bytes(_shard_id: u16, _epoch: u64, bad_header_bytes: &[u8]) -> Vec<u8> {
    crate::keccak::sha3_256_domain(b"VRNM_SHARD_CHECKPOINT_V4", bad_header_bytes).to_vec()
}

/// Canonical signing payload binding an authenticated signer to a `DelegationCapBreach` proof (C-06).
pub fn delegation_breach_sign_bytes(
    shard_id: u16,
    epoch: u64,
    cert_id: &Digest32,
    inner_proof_bytes: &[u8],
) -> Vec<u8> {
    domain_digest_256(
        b"VRNM_DELEG_BREACH_ATTEST_V2",
        &[
            &shard_id.to_le_bytes(),
            &epoch.to_le_bytes(),
            cert_id,
            inner_proof_bytes,
        ],
    )
    .to_vec()
}

/// Canonical signing payload binding an authenticated counterparty/witness to a `ChannelDispute` (C-06).
pub fn channel_dispute_sign_bytes(
    shard_id: u16,
    epoch: u64,
    channel_id: u64,
    dispute_bytes: &[u8],
) -> Vec<u8> {
    domain_digest_256(
        b"VRNM_CHAN_DISPUTE_ATTEST_V2",
        &[
            &shard_id.to_le_bytes(),
            &epoch.to_le_bytes(),
            &channel_id.to_le_bytes(),
            dispute_bytes,
        ],
    )
    .to_vec()
}

/// Canonical signing payload for a payer's ORIGINAL unilateral channel close claim (H-25).
///
/// The cheating payer already signs this message on-chain to initiate a unilateral close;
/// disputing a stale close verifies this original claim signature instead of demanding a
/// voluntary post-hoc offender signature over the payee's dispute proof.
pub fn unilateral_close_claim_sign_bytes(
    shard_id: u16,
    channel_id: u64,
    stale_seq: u64,
    stale_cumulative: u64,
) -> Vec<u8> {
    domain_digest_256(
        b"VRNM_CHAN_UNILATERAL_CLOSE_V3",
        &[
            &shard_id.to_le_bytes(),
            &channel_id.to_le_bytes(),
            &stale_seq.to_le_bytes(),
            &stale_cumulative.to_le_bytes(),
        ],
    )
    .to_vec()
}

/// Encode a `DelegatedSpendRequest` for compact `CAP2` inclusion inside `DCBQ` evidence (M-02, H-25).
pub fn encode_delegated_spend_request(
    req: &crate::agent_capability::DelegatedSpendRequest,
) -> Result<Vec<u8>, GlassBreakError> {
    let sig_bytes = req.agent_sig.to_bytes();
    let sig_len = u16::try_from(sig_bytes.len())
        .map_err(|_| GlassBreakError::InvalidProof("agent_sig exceeds u16 length".into()))?;
    let mut out = Vec::with_capacity(115 + sig_bytes.len());
    out.extend_from_slice(&req.cert_id);
    out.extend_from_slice(&req.epoch.to_le_bytes());
    out.push(req.domain_bit);
    out.extend_from_slice(&req.recipient);
    out.extend_from_slice(&req.amount.to_le_bytes());
    out.extend_from_slice(&req.memo_hash);
    out.extend_from_slice(&sig_len.to_le_bytes());
    out.extend_from_slice(&sig_bytes);
    Ok(out)
}

/// Decode a `DelegatedSpendRequest` produced by [`encode_delegated_spend_request`] (M-02, H-25).
pub fn decode_delegated_spend_request(
    bytes: &[u8],
) -> Option<crate::agent_capability::DelegatedSpendRequest> {
    if bytes.len() < 115 {
        return None;
    }
    let cert_id: [u8; 32] = bytes[0..32].try_into().ok()?;
    let epoch = u64::from_le_bytes(bytes[32..40].try_into().ok()?);
    let domain_bit = bytes[40];
    let recipient: [u8; 32] = bytes[41..73].try_into().ok()?;
    let amount = u64::from_le_bytes(bytes[73..81].try_into().ok()?);
    let memo_hash: [u8; 32] = bytes[81..113].try_into().ok()?;
    let sig_len = u16::from_le_bytes(bytes[113..115].try_into().ok()?) as usize;
    if bytes.len() != 115 + sig_len {
        return None;
    }
    let agent_sig = crate::ots_sig::OtsSignature::from_bytes(&bytes[115..]).ok()?;
    Some(crate::agent_capability::DelegatedSpendRequest {
        cert_id,
        epoch,
        domain_bit,
        recipient,
        amount,
        memo_hash,
        agent_sig,
    })
}

/// Encode self-authenticating `DCBQ` evidence (no voluntary post-hoc offender signature required, H-25).
pub fn encode_dcbq_evidence(inner: &[u8]) -> Result<Vec<u8>, GlassBreakError> {
    let inner_len = u16::try_from(inner.len()).map_err(|_| GlassBreakError::CertTooLarge {
        actual: inner.len(),
        max: MAX_COMPACT_EVIDENCE_BYTES,
    })?;
    let mut out = Vec::with_capacity(6 + inner.len());
    out.extend_from_slice(b"DCBQ");
    out.extend_from_slice(&inner_len.to_le_bytes());
    out.extend_from_slice(inner);
    if out.len() > MAX_COMPACT_EVIDENCE_BYTES {
        return Err(GlassBreakError::CertTooLarge {
            actual: out.len(),
            max: MAX_COMPACT_EVIDENCE_BYTES,
        });
    }
    Ok(out)
}

/// Decode self-authenticating `DCBQ` evidence produced by [`encode_dcbq_evidence`] (H-25).
pub fn decode_dcbq_evidence(bytes: &[u8]) -> Result<&[u8], GlassBreakError> {
    if bytes.len() < 6 || &bytes[0..4] != b"DCBQ" {
        return Err(GlassBreakError::InvalidProof(
            "malformed DCBQ evidence envelope".into(),
        ));
    }
    let inner_len = u16::from_le_bytes(bytes[4..6].try_into().unwrap()) as usize;
    if bytes.len() != 6 + inner_len {
        return Err(GlassBreakError::InvalidProof(
            "DCBQ evidence length mismatch".into(),
        ));
    }
    Ok(&bytes[6..])
}

/// Encode self-authenticating `CHDQ` channel-dispute evidence (`b"CHDQ" | inner_len(2) | inner`, M-07).
///
/// Relies strictly on the payer's embedded `VRNM_STR_UCLOSE_V4` close-claim WOTS+ signature and
/// newer-checkpoint WOTS+ signature verified by `ChannelDisputeProof::verify_dispute` against the
/// on-chain `payer_hash_anchor`, without requiring an unobtainable validator consensus signature.
pub fn encode_chdq_evidence(inner: &[u8]) -> Result<Vec<u8>, GlassBreakError> {
    let inner_len = u16::try_from(inner.len()).map_err(|_| GlassBreakError::CertTooLarge {
        actual: inner.len(),
        max: MAX_COMPACT_EVIDENCE_BYTES,
    })?;
    let mut out = Vec::with_capacity(6 + inner.len());
    out.extend_from_slice(b"CHDQ");
    out.extend_from_slice(&inner_len.to_le_bytes());
    out.extend_from_slice(inner);
    if out.len() > MAX_COMPACT_EVIDENCE_BYTES {
        return Err(GlassBreakError::CertTooLarge {
            actual: out.len(),
            max: MAX_COMPACT_EVIDENCE_BYTES,
        });
    }
    Ok(out)
}

/// Decode self-authenticating `CHDQ` channel-dispute evidence (`b"CHDQ" | inner_len(2) | inner`, M-07).
pub fn decode_chdq_evidence(bytes: &[u8]) -> Result<&[u8], GlassBreakError> {
    if bytes.len() < 6 || &bytes[0..4] != b"CHDQ" {
        return Err(GlassBreakError::InvalidProof(
            "malformed CHDQ evidence envelope".into(),
        ));
    }
    let inner_len = u16::from_le_bytes(bytes[4..6].try_into().unwrap()) as usize;
    if bytes.len() != 6 + inner_len {
        return Err(GlassBreakError::InvalidProof(
            "CHDQ evidence length mismatch".into(),
        ));
    }
    Ok(&bytes[6..])
}

/// Encode an authenticated fraud-evidence envelope:
/// `magic(4) | prefix | inner_len(2) | inner | sig_count(2) | [vid(8) | sig_len(2) | sig_bytes]*`
pub fn encode_authenticated_evidence(
    magic: &[u8; 4],
    prefix: &[u8],
    inner: &[u8],
    sigs: &[ValidatorVoteSig],
) -> Result<Vec<u8>, GlassBreakError> {
    if sigs.is_empty() || sigs.len() > MAX_CERT_OFFENDERS {
        return Err(GlassBreakError::InvalidProof(
            "authenticated evidence requires 1..=64 cryptographic signatures".into(),
        ));
    }
    let inner_len = u16::try_from(inner.len()).map_err(|_| GlassBreakError::CertTooLarge {
        actual: inner.len(),
        max: MAX_COMPACT_EVIDENCE_BYTES,
    })?;
    let mut out = Vec::with_capacity(4 + prefix.len() + 2 + inner.len() + 2 + sigs.len() * 128);
    out.extend_from_slice(magic);
    out.extend_from_slice(prefix);
    out.extend_from_slice(&inner_len.to_le_bytes());
    out.extend_from_slice(inner);
    out.extend_from_slice(&(sigs.len() as u16).to_le_bytes());
    for s in sigs {
        let slen = u16::try_from(s.ots_sig_bytes.len()).map_err(|_| {
            GlassBreakError::InvalidProof("validator signature exceeds u16 length".into())
        })?;
        out.extend_from_slice(&s.validator_id.to_le_bytes());
        out.extend_from_slice(&slen.to_le_bytes());
        out.extend_from_slice(&s.ots_sig_bytes);
    }
    if out.len() > MAX_COMPACT_EVIDENCE_BYTES {
        return Err(GlassBreakError::CertTooLarge {
            actual: out.len(),
            max: MAX_COMPACT_EVIDENCE_BYTES,
        });
    }
    Ok(out)
}

/// Decode an authenticated fraud-evidence envelope produced by [`encode_authenticated_evidence`].
pub fn decode_authenticated_evidence<'a>(
    bytes: &'a [u8],
    magic: &[u8; 4],
    prefix_len: usize,
) -> Result<(&'a [u8], &'a [u8], Vec<ValidatorVoteSig>), GlassBreakError> {
    let hdr = 4usize
        .checked_add(prefix_len)
        .and_then(|v| v.checked_add(2))
        .ok_or(GlassBreakError::InvalidEncoding("envelope header overflow"))?;
    if bytes.len() < hdr || &bytes[0..4] != magic {
        return Err(GlassBreakError::InvalidProof(
            "evidence missing required authenticated envelope magic".into(),
        ));
    }
    let prefix = &bytes[4..4 + prefix_len];
    let inner_len =
        u16::from_le_bytes([bytes[4 + prefix_len], bytes[5 + prefix_len]]) as usize;
    let inner_start = hdr;
    let inner_end = inner_start
        .checked_add(inner_len)
        .ok_or(GlassBreakError::InvalidEncoding("inner length overflow"))?;
    if bytes.len() < inner_end + 2 {
        return Err(GlassBreakError::InvalidEncoding("truncated authenticated evidence"));
    }
    let inner = &bytes[inner_start..inner_end];
    let sig_count = u16::from_le_bytes([bytes[inner_end], bytes[inner_end + 1]]) as usize;
    if sig_count == 0 || sig_count > MAX_CERT_OFFENDERS {
        return Err(GlassBreakError::InvalidProof(
            "authenticated evidence must contain 1..=64 signatures".into(),
        ));
    }
    let mut off = inner_end + 2;
    let mut sigs = Vec::with_capacity(sig_count);
    for _ in 0..sig_count {
        if off + 10 > bytes.len() {
            return Err(GlassBreakError::InvalidEncoding("truncated signature header"));
        }
        let vid = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
        let slen = u16::from_le_bytes(bytes[off + 8..off + 10].try_into().unwrap()) as usize;
        off += 10;
        if off + slen > bytes.len() {
            return Err(GlassBreakError::InvalidEncoding("truncated signature bytes"));
        }
        sigs.push(ValidatorVoteSig {
            validator_id: vid,
            ots_sig_bytes: bytes[off..off + slen].to_vec(),
            uss_tag: None,
        });
        off += slen;
    }
    if off != bytes.len() {
        return Err(GlassBreakError::InvalidEncoding(
            "trailing bytes in authenticated evidence envelope",
        ));
    }
    Ok((prefix, inner, sigs))
}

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

    /// Build a compact, self-verifying `UniversalFraudCert` directly from a verified
    /// [`EquivocationProof`], embedding both full signed headers (`EQP2`) so any receiver can
    /// independently verify signatures before slashing or freezing (C-19, H-10, M-19).
    pub fn from_verified_equivocation(
        shard_id: u16,
        proof: &EquivocationProof,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<Self, GlassBreakError> {
        proof
            .verify(verifier)
            .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
        if proof.header_a.shard_id != shard_id || proof.header_b.shard_id != shard_id {
            return Err(GlassBreakError::InvalidProof(
                "EquivocationProof shard_id does not match requested shard_id".into(),
            ));
        }
        // R15-HIGH-03: Permit cross-epoch same-height equivocations (`E` vs `E+1`) binding
        // `cert.epoch = max(epoch_a, epoch_b)` so Glass-Break recovery never deadlocks after
        // `FinalityGuard` freezes on cross-epoch double-finalization!
        let cert_epoch = proof.header_a.epoch.max(proof.header_b.epoch);
        // H-07: Bind EQP2/EQPF digest_a and digest_b to `full_header_hash()` so even same-view
        // equivocations differing only in proposer_id/timestamp_secs have distinct digests.
        let digest_a = proof.header_a.full_header_hash();
        let digest_b = proof.header_b.full_header_hash();
        let evidence = proof
            .to_compact_bytes()
            .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
        Self::new(
            UniversalFraudKind::Equivocation,
            shard_id,
            cert_epoch,
            proof.height,
            vec![proof.validator_id],
            digest_a,
            digest_b,
            evidence,
        )
    }

    /// Build a domain-scoped `SPB2` `SpdzBlame` [`UniversalFraudCert`] binding `(chain_id, shard_id, epoch)`
    /// into the envelope prefix, BDOZ commitment, and culprit pre-opening signature (M-05).
    #[allow(clippy::too_many_arguments)]
    pub fn from_scoped_spdz_blame(
        blame: &crate::spdz_mpc::BlameCertificate,
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        culprit_vid: ValidatorId,
        culprit_pre_opening_sig: &ValidatorVoteSig,
        verifier: &dyn ConsensusAuthVerifier,
        bdoz_key_commitments: Option<&crate::state_validity::BdozKeyCommitmentMap>,
    ) -> Result<Self, GlassBreakError> {
        crate::state_validity::verify_spdz_blame_transcript_scoped(
            blame,
            None,
            culprit_vid,
            bdoz_key_commitments,
            chain_id,
            shard_id,
            epoch,
        )
        .map_err(|e| GlassBreakError::InvalidProof(format!("{e:?}")))?;
        if culprit_pre_opening_sig.validator_id != culprit_vid {
            return Err(GlassBreakError::InvalidProof(
                "SpdzBlame pre-opening signature validator_id mismatches culprit".into(),
            ));
        }
        if blame.transcript_bytes.len() < 36 {
            return Err(GlassBreakError::InvalidProof(
                "SPDZ BlameCertificate transcript truncated".into(),
            ));
        }
        let ctx_hash: [u8; 32] = blame.transcript_bytes[4..36].try_into().unwrap();
        let pre_open_msg = crate::state_validity::spdz_blame_culprit_sign_bytes_scoped(
            chain_id,
            shard_id,
            epoch,
            &ctx_hash,
            blame.session_id,
            culprit_vid,
            &blame.transcript_bytes,
        )
        .map_err(|e| GlassBreakError::InvalidProof(format!("{e:?}")))?;
        if !verifier.verify_validator_vote_non_repudiable(
            culprit_vid,
            &pre_open_msg,
            culprit_pre_opening_sig,
        ) {
            return Err(GlassBreakError::InvalidProof(
                "SpdzBlame scoped culprit pre-opening signature failed verification".into(),
            ));
        }
        let mut prefix = [0u8; 26];
        prefix[0..8].copy_from_slice(&culprit_vid.to_le_bytes());
        prefix[8..16].copy_from_slice(&chain_id.to_le_bytes());
        prefix[16..18].copy_from_slice(&shard_id.to_le_bytes());
        prefix[18..26].copy_from_slice(&epoch.to_le_bytes());
        let inner = blame.to_compact_fraud_bytes();
        let evidence = encode_authenticated_evidence(
            b"SPB2",
            &prefix,
            &inner,
            std::slice::from_ref(culprit_pre_opening_sig),
        )?;
        let digest_b = domain_digest_256(b"VRNM_SPDZ_BLAME_V4", &[&evidence]);
        Self::new(
            UniversalFraudKind::SpdzBlame,
            shard_id,
            epoch,
            blame.session_id,
            vec![culprit_vid],
            ctx_hash,
            digest_b,
            evidence,
        )
    }

    /// Perform FULL cryptographic verification of this [`UniversalFraudCert`] against `verifier`
    /// using default context (`chain_id = 1`). Prefer [`Self::verify_with_context`] on non-Mainnet
    /// chains or when verifying on-chain channel/session/committee anchors (C-06, C-07).
    pub fn verify(&self, verifier: &dyn ConsensusAuthVerifier) -> Result<(), GlassBreakError> {
        self.verify_with_context(verifier, &UniversalFraudVerifyContext::default())
    }

    /// Perform FULL cryptographic verification of this [`UniversalFraudCert`] against `verifier`
    /// and chain context `ctx`, binding `self.offenders` cryptographically across ALL 6
    /// `UniversalFraudKind` variants BEFORE any slashing or shard freeze can occur (C-06, C-07, M-19).
    pub fn verify_with_context(
        &self,
        verifier: &dyn ConsensusAuthVerifier,
        ctx: &UniversalFraudVerifyContext<'_>,
    ) -> Result<(), GlassBreakError> {
        let _ = self.to_bytes()?;
        if self.offenders.is_empty() || self.offenders.len() > MAX_CERT_OFFENDERS {
            return Err(GlassBreakError::InvalidProof("invalid offenders list".into()));
        }
        let expected_offenders: BTreeSet<ValidatorId> = self.offenders.iter().copied().collect();
        if expected_offenders.len() != self.offenders.len() {
            return Err(GlassBreakError::InvalidProof("duplicate offenders in cert".into()));
        }

        // C-07: Enforce exact cardinality and strictly ascending `validator_id` ordering so
        // duplicated or reordered signatures can never mutate `evidence_bytes` or `cert_hash`.
        let verify_exact_offender_sigs = |msg: &[u8], sigs: &[ValidatorVoteSig]| -> Result<(), GlassBreakError> {
            if sigs.len() != expected_offenders.len() {
                return Err(GlassBreakError::InvalidProof(
                    "signature count must exactly equal cert.offenders length".into(),
                ));
            }
            let mut verified_signers = BTreeSet::new();
            let mut prev_vid: Option<ValidatorId> = None;
            for sig in sigs {
                if let Some(prev) = prev_vid
                    && sig.validator_id <= prev
                {
                    return Err(GlassBreakError::InvalidProof(
                        "offender signatures must be strictly ascending by validator_id with no duplicates"
                            .into(),
                    ));
                }
                prev_vid = Some(sig.validator_id);
                if !expected_offenders.contains(&sig.validator_id) {
                    return Err(GlassBreakError::InvalidProof(
                        "signature signer is not in cert.offenders".into(),
                    ));
                }
                if !verifier.verify_validator_vote_non_repudiable(sig.validator_id, msg, sig) {
                    return Err(GlassBreakError::InvalidProof(
                        "offender signature failed cryptographic verification".into(),
                    ));
                }
                verified_signers.insert(sig.validator_id);
            }
            if verified_signers != expected_offenders {
                return Err(GlassBreakError::InvalidProof(
                    "cert.offenders must match the exact set of cryptographically verified signers"
                        .into(),
                ));
            }
            Ok(())
        };

        match self.kind {
            UniversalFraudKind::Equivocation => {
                if self.evidence_bytes.starts_with(b"EQP2")
                    || self.evidence_bytes.starts_with(b"EQPF")
                {
                    let eq = EquivocationProof::from_compact_bytes(&self.evidence_bytes)
                        .ok_or_else(|| {
                            GlassBreakError::InvalidProof(
                                "malformed EQP2/EQPF equivocation evidence".into(),
                            )
                        })?;
                    eq.verify(verifier)
                        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                    // M-19 & R15-HIGH-03: Bind shard_id, height, digests, and `cert.epoch ==
                    // max(header_a.epoch, header_b.epoch)` (permitting cross-epoch equivocations
                    // when NOT straddling an applied Glass-Break recovery boundary!).
                    let expected_cert_epoch = eq.header_a.epoch.max(eq.header_b.epoch);
                    if self.offenders.len() != 1
                        || self.offenders[0] != eq.validator_id
                        || self.height_or_round != eq.height
                        || self.shard_id != eq.header_a.shard_id
                        || self.shard_id != eq.header_b.shard_id
                        || self.epoch != expected_cert_epoch
                        || self.digest_a != eq.header_a.full_header_hash()
                        || self.digest_b != eq.header_b.full_header_hash()
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "EQPF proof metadata (shard/epoch/height/digests) mismatches UniversalFraudCert"
                                .into(),
                        ));
                    }
                    // R15-CRIT-04 & R15-HIGH-03: Reject equivocation certs that straddle an applied
                    // Glass-Break recovery boundary (either cross-epoch across `(rec_height,
                    // rec_epoch)` OR linking pre-recovery parent vs recovery genesis at `rec_height + 1`).
                    if eq.header_a.epoch != eq.header_b.epoch {
                        let min_ep = eq.header_a.epoch.min(eq.header_b.epoch);
                        let max_ep = eq.header_a.epoch.max(eq.header_b.epoch);
                        if ctx.recovery_boundaries.is_some_and(|bounds| {
                            bounds.iter().any(|&(rec_height, rec_epoch)| {
                                rec_height < eq.height && min_ep < rec_epoch && rec_epoch <= max_ep
                            })
                        }) {
                            return Err(GlassBreakError::InvalidProof(
                                "cross-epoch equivocation straddles an applied Glass-Break recovery boundary"
                                    .into(),
                            ));
                        }
                    }
                    if let Some(anchors) = ctx.recovery_parent_anchors {
                        let straddles_link = anchors.iter().any(|(rec_hash, entry)| {
                            entry.shard_id == eq.header_a.shard_id
                                && entry.parent_checkpoint_height.checked_add(1) == Some(eq.height)
                                && entry.pre_recovery_parent_hash.is_some_and(|pre_hash| {
                                    (ct_eq_32(&eq.header_a.prev_header_hash, &pre_hash)
                                        && ct_eq_32(&eq.header_b.prev_header_hash, rec_hash))
                                        || (ct_eq_32(&eq.header_a.prev_header_hash, rec_hash)
                                            && ct_eq_32(&eq.header_b.prev_header_hash, &pre_hash))
                                })
                        });
                        if straddles_link {
                            return Err(GlassBreakError::InvalidProof(
                                "equivocation links pre-recovery parent vs recovery genesis at recovery boundary"
                                    .into(),
                            ));
                        }
                    }
                    Ok(())
                } else if self.evidence_bytes.starts_with(b"DGE2") {
                    let ev = &self.evidence_bytes;
                    if ev.len() < 8 {
                        return Err(GlassBreakError::InvalidProof("truncated DGE2 evidence".into()));
                    }
                    let len_a = u16::from_le_bytes([ev[4], ev[5]]) as usize;
                    let start_b = 6usize
                        .checked_add(len_a)
                        .ok_or_else(|| GlassBreakError::InvalidProof("DGE2 len_a overflow".into()))?;
                    if ev.len() < start_b + 2 {
                        return Err(GlassBreakError::InvalidProof("truncated DGE2 header B".into()));
                    }
                    let len_b = u16::from_le_bytes([ev[start_b], ev[start_b + 1]]) as usize;
                    if ev.len() != start_b + 2 + len_b {
                        return Err(GlassBreakError::InvalidProof("DGE2 byte length mismatch".into()));
                    }
                    let ha = crate::dag_consensus::CompactDagEquivHeader::from_bytes(&ev[6..start_b])
                        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                    let hb = crate::dag_consensus::CompactDagEquivHeader::from_bytes(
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
                            "DGE2 headers mismatch UniversalFraudCert metadata".into(),
                        ));
                    }
                    let da = ha.vertex_digest();
                    let db = hb.vertex_digest();
                    if da == db || da != self.digest_a || db != self.digest_b {
                        return Err(GlassBreakError::InvalidProof(
                            "DGE2 vertex digests mismatch or identical".into(),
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
                            "DGE2 author signatures failed cryptographic verification".into(),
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
                        "Equivocation cert must carry self-verifying EQP2/EQPF or DGEQ evidence"
                            .into(),
                    ))
                }
            }
            UniversalFraudKind::StateFraud => {
                // H-25: Authenticate StateFraud via the offenders' ORIGINAL BFT consensus vote
                // signatures over `offending_header.vote_sign_bytes(phase)` (never voluntary
                // post-hoc self-incrimination envelopes!).
                // Prefix layout (235 B): chain_id(8) | vote_phase(1) | offending_header(226).
                let (prefix, inner, sigs) = decode_authenticated_evidence(
                    &self.evidence_bytes,
                    b"SFAQ",
                    8 + 1 + crate::safety_finality::BLOCK_HEADER_BYTES,
                )?;
                let proof_chain_id = u64::from_le_bytes(prefix[0..8].try_into().unwrap());
                if proof_chain_id != ctx.chain_id {
                    return Err(GlassBreakError::InvalidProof(format!(
                        "StateFraud chain_id {proof_chain_id} mismatches context chain_id {}",
                        ctx.chain_id
                    )));
                }
                let vote_phase = crate::safety_finality::VotePhase::from_u8(prefix[8])
                    .ok_or_else(|| {
                        GlassBreakError::InvalidProof("invalid StateFraud VotePhase".into())
                    })?;
                // H-22: StateFraud must ONLY slash finalized Commit / HeaderFinality votes (never Prepare).
                if !matches!(
                    vote_phase,
                    crate::safety_finality::VotePhase::Commit
                        | crate::safety_finality::VotePhase::HeaderFinality
                ) {
                    return Err(GlassBreakError::InvalidProof(
                        "StateFraud requires VotePhase::Commit or VotePhase::HeaderFinality".into(),
                    ));
                }
                let hdr_arr: &[u8; crate::safety_finality::BLOCK_HEADER_BYTES] =
                    prefix[9..9 + crate::safety_finality::BLOCK_HEADER_BYTES]
                        .try_into()
                        .unwrap();
                let offending_header = crate::safety_finality::BlockHeader::from_bytes(hdr_arr);
                if offending_header.shard_id != self.shard_id
                    || offending_header.epoch != self.epoch
                    || offending_header.height != self.height_or_round
                    || self.digest_b != offending_header.header_hash()
                {
                    return Err(GlassBreakError::InvalidProof(
                        "StateFraud BlockHeader metadata or digest_b mismatches cert".into(),
                    ));
                }
                let sfp = crate::state_validity::StateFraudProof::from_compact_fraud_bytes(inner)
                    .ok_or_else(|| {
                        GlassBreakError::InvalidProof("malformed StateFraudProof evidence".into())
                    })?;
                if sfp.kind == crate::state_validity::FraudProofKind::SpdzMacCheaterBlame {
                    return Err(GlassBreakError::InvalidProof(
                        "SpdzMacCheaterBlame cannot be submitted as StateFraud".into(),
                    ));
                }
                // C-02: Cryptographically bind ALL 8 SupplySnapshot fields (including
                // `minted_in_current_epoch`) into offending_header.state_root!
                let expected_bad_state_root = crate::state_validity::bind_state_and_supply_root(
                    &sfp.bad_header.state_root,
                    &sfp.bad_header.supply,
                );
                // H-16: Bind cert.digest_a strictly to signed `offending_header.prev_header_hash`
                // (never unbound `sfp.prev_header.header_hash()`) so relayers cannot malleate
                // `fraud_bundle_root`!
                if sfp.offending_height != self.height_or_round
                    || sfp.bad_header.height != offending_header.height
                    || sfp.bad_header.epoch != offending_header.epoch
                    || !ct_eq_32(&sfp.bad_header.tx_root, &offending_header.tx_root)
                    || !ct_eq_32(&expected_bad_state_root, &offending_header.state_root)
                    || !ct_eq_32(
                        &sfp.bad_header.nullifier_root,
                        &offending_header.nullifier_root,
                    )
                    || sfp.bad_header.supply.total_minted != offending_header.total_minted
                    || sfp.bad_header.supply.total_burned != offending_header.total_burned
                    || sfp.bad_header.supply.circulating_supply
                        != offending_header.circulating_supply
                    || !ct_eq_32(&offending_header.prev_header_hash, &self.digest_a)
                {
                    return Err(GlassBreakError::InvalidProof(
                        "StateFraudProof metadata mismatches offending BlockHeader or cert".into(),
                    ));
                }
                // C-02, H-16 & HIGH-10: Unconditionally anchor ALL fields of sfp.prev_header
                // (including `tx_root` and genesis `prev_block_hash`) against an authenticated
                // parent BlockHeader, an epoch-aware Glass-Break recovery parent anchor at
                // `cp.height + 1`, or canonical empty genesis at height 1.
                let mut effective_recovery_epoch: Option<u64> = None;
                let check_parent_hdr =
                    |parent_hdr: &crate::safety_finality::BlockHeader| -> Result<(), GlassBreakError> {
                        let expected_prev_state_root =
                            crate::state_validity::bind_state_and_supply_root(
                                &sfp.prev_header.state_root,
                                &sfp.prev_header.supply,
                            );
                        let prev_genesis_link_ok = parent_hdr.height != 0
                            || sfp.prev_header.prev_block_hash == [0u8; 32];
                        if offending_header.shard_id != parent_hdr.shard_id
                            || parent_hdr.height.checked_add(1) != Some(offending_header.height)
                            || sfp.prev_header.height != parent_hdr.height
                            || sfp.prev_header.epoch != parent_hdr.epoch
                            || !prev_genesis_link_ok
                            || !ct_eq_32(&sfp.prev_header.tx_root, &parent_hdr.tx_root)
                            || !ct_eq_32(&expected_prev_state_root, &parent_hdr.state_root)
                            || !ct_eq_32(
                                &sfp.prev_header.nullifier_root,
                                &parent_hdr.nullifier_root,
                            )
                            || sfp.prev_header.supply.total_minted != parent_hdr.total_minted
                            || sfp.prev_header.supply.total_burned != parent_hdr.total_burned
                            || sfp.prev_header.supply.circulating_supply
                                != parent_hdr.circulating_supply
                        {
                            return Err(GlassBreakError::InvalidProof(
                                "StateFraudProof prev_header mismatches authenticated parent BlockHeader"
                                    .into(),
                            ));
                        }
                        Ok(())
                    };
                let check_empty_genesis = || -> Result<(), GlassBreakError> {
                    let empty_genesis_root = crate::state_validity::compute_merkle_root::<
                        crate::protocol_bridge::Sha3StateHash256,
                    >(&[]);
                    if sfp.prev_header.height != 0
                        || sfp.prev_header.epoch != 0
                        || sfp.prev_header.prev_block_hash != [0u8; 32]
                        || sfp.prev_header.supply != crate::state_validity::SupplySnapshot::default()
                        || !ct_eq_32(&sfp.prev_header.tx_root, &empty_genesis_root)
                        || !ct_eq_32(&sfp.prev_header.state_root, &empty_genesis_root)
                        || !ct_eq_32(&sfp.prev_header.nullifier_root, &empty_genesis_root)
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "height-1 StateFraudProof prev_header must match canonical empty genesis"
                                .into(),
                        ));
                    }
                    Ok(())
                };
                if let Some(parent_hdr) = ctx
                    .known_parent_headers
                    .and_then(|m| m.get(&offending_header.prev_header_hash))
                {
                    check_parent_hdr(parent_hdr)?;
                } else if let Some(rec_anchor) = ctx
                    .recovery_parent_anchors
                    .and_then(|m| m.get(&offending_header.prev_header_hash))
                {
                    if offending_header.shard_id != rec_anchor.shard_id
                        || offending_header.epoch < rec_anchor.recovery_epoch
                        || rec_anchor.parent_checkpoint_height.checked_add(1)
                            != Some(offending_header.height)
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "post-recovery StateFraudProof mismatches recovery parent anchor metadata"
                                .into(),
                        ));
                    }
                    if let Some(parent_hdr) = &rec_anchor.pre_recovery_parent_header {
                        if parent_hdr.height != rec_anchor.parent_checkpoint_height
                            || parent_hdr.shard_id != rec_anchor.shard_id
                        {
                            return Err(GlassBreakError::InvalidProof(
                                "recovery parent anchor header metadata inconsistent".into(),
                            ));
                        }
                        check_parent_hdr(parent_hdr)?;
                    } else if rec_anchor.parent_checkpoint_height == 0
                        && offending_header.height == 1
                    {
                        check_empty_genesis()?;
                    } else {
                        return Err(GlassBreakError::InvalidProof(
                            "non-genesis recovery parent anchor lacks pre_recovery_parent_header"
                                .into(),
                        ));
                    }
                    effective_recovery_epoch = Some(rec_anchor.recovery_epoch);
                } else if offending_header.height == 1
                    && (ct_eq_32(
                        &offending_header.prev_header_hash,
                        &crate::safety_finality::GENESIS_HEADER_HASH,
                    ) || ctx.genesis_hash.is_some_and(|gh| {
                        ct_eq_32(&offending_header.prev_header_hash, &gh)
                    }))
                {
                    check_empty_genesis()?;
                } else {
                    return Err(GlassBreakError::InvalidProof(
                        "StateFraudProof prev_header is not anchored to an authenticated parent BlockHeader"
                            .into(),
                    ));
                }
                // H-25: Verify offenders' original BFT consensus vote signatures directly!
                let vote_msg = offending_header.vote_sign_bytes(vote_phase);
                verify_exact_offender_sigs(&vote_msg, &sigs)?;

                // HIGH-10 & HIGH-13: Normalize ONLY `FraudProofKind::SupplyInflation` across an
                // authorized recovery epoch jump so valid post-recovery epoch jumps never falsely
                // slash, while genuine inflation, ShieldedPoolOverdraw, nullifier replay, and
                // unauthorized spends at `cp.height + 1` remain 100% provable.
                let effective_sfp = if sfp.kind == crate::state_validity::FraudProofKind::SupplyInflation
                    && let Some(rec_ep) = effective_recovery_epoch
                {
                    crate::safety_finality::normalize_recovery_supply_inflation_sfp(&sfp, rec_ep)
                        .ok_or_else(|| {
                            GlassBreakError::InvalidProof(
                                "failed to normalize post-recovery SupplyInflation StateFraudProof"
                                    .into(),
                            )
                        })?
                } else {
                    sfp
                };

                // C-03, C-07, C-17 & H-08: Verify using configured chain_id / custom TxAuthVerifier / active_committee.
                if let Some(custom_tx_v) = ctx.tx_verifier {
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
                            self.0.verify_shield_withdraw_auth_for_fraud_proof(
                                tx,
                                block_height,
                                epoch,
                            )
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
                    .map_err(|e| GlassBreakError::InvalidProof(format!("{e:?}")))?;
                } else {
                    // C-03: Verify historical ShieldWithdraw (VSW2) strictly against epoch E's
                    // historical committee (`committees_by_epoch[offending_header.epoch]`), never
                    // falling back to a rotated `active_committee`!
                    let historical_committee = ctx
                        .committees_by_epoch
                        .and_then(|m| m.get(&offending_header.epoch));
                    let tx_v = crate::protocol_bridge::BorrowedPublicTxAuthVerifier::new(
                        ctx.chain_id,
                        effective_sfp.offending_height,
                        historical_committee.map(|c| (c, verifier)),
                    )
                    .with_shard_id(offending_header.shard_id);
                    crate::state_validity::verify_state_fraud_proof::<
                        crate::protocol_bridge::Sha3StateHash256,
                        _,
                    >(&effective_sfp, &tx_v)
                    .map_err(|e| GlassBreakError::InvalidProof(format!("{e:?}")))?;
                }
                Ok(())
            }
            UniversalFraudKind::SpdzBlame => {
                // H-25, C-03, M-05 & R12 H-04: Require domain-scoped `SPB2` envelopes binding
                // `(culprit_vid, chain_id, shard_id, epoch)` across BOTH `SBD2` and `SNOC`
                // transcripts (unscoped legacy `SPBQ` is rejected unconditionally to prevent
                // cross-shard/cross-epoch/cross-chain metadata replay!).
                let (prefix, inner, sigs) =
                    decode_authenticated_evidence(&self.evidence_bytes, b"SPB2", 26)?;
                let culprit_vid = u64::from_le_bytes(prefix[0..8].try_into().unwrap());
                let prefix_chain_id = u64::from_le_bytes(prefix[8..16].try_into().unwrap());
                let prefix_shard_id = u16::from_le_bytes(prefix[16..18].try_into().unwrap());
                let prefix_epoch = u64::from_le_bytes(prefix[18..26].try_into().unwrap());
                if prefix_chain_id != ctx.chain_id
                    || prefix_shard_id != self.shard_id
                    || prefix_epoch != self.epoch
                {
                    return Err(GlassBreakError::InvalidProof(
                        "SPB2 SpdzBlame domain (chain_id, shard_id, epoch) mismatch".into(),
                    ));
                }
                if self.offenders.len() != 1 || self.offenders[0] != culprit_vid {
                    return Err(GlassBreakError::InvalidProof(
                        "SpdzBlame offenders must contain solely the attributed culprit_vid".into(),
                    ));
                }
                let blame = crate::spdz_mpc::BlameCertificate::from_compact_fraud_bytes(inner)
                    .ok_or_else(|| {
                        GlassBreakError::InvalidProof(
                            "malformed SPDZ BlameCertificate evidence".into(),
                        )
                    })?;
                if blame.session_id != self.height_or_round
                    || self.digest_b
                        != domain_digest_256(b"VRNM_SPDZ_BLAME_V4", &[&self.evidence_bytes])
                {
                    return Err(GlassBreakError::InvalidProof(
                        "SPDZ BlameCertificate metadata mismatch".into(),
                    ));
                }
                crate::state_validity::verify_spdz_blame_transcript_scoped(
                    &blame,
                    None,
                    culprit_vid,
                    ctx.bdoz_key_commitments,
                    ctx.chain_id,
                    self.shard_id,
                    self.epoch,
                )
                .map_err(|e| GlassBreakError::InvalidProof(format!("{e:?}")))?;
                if blame.transcript_bytes.len() < 36 {
                    return Err(GlassBreakError::InvalidProof(
                        "SPDZ BlameCertificate transcript truncated".into(),
                    ));
                }
                let ctx_hash: [u8; 32] = blame.transcript_bytes[4..36].try_into().unwrap();
                if self.digest_a != ctx_hash {
                    return Err(GlassBreakError::InvalidProof(
                        "SpdzBlame digest_a must equal transcript ctx_hash".into(),
                    ));
                }
                if sigs.len() != 1 || sigs[0].validator_id != culprit_vid {
                    return Err(GlassBreakError::InvalidProof(
                        "SpdzBlame must contain exactly one signature from culprit_vid".into(),
                    ));
                }
                let pre_open_msg = crate::state_validity::spdz_blame_culprit_sign_bytes_scoped(
                    ctx.chain_id,
                    self.shard_id,
                    self.epoch,
                    &ctx_hash,
                    blame.session_id,
                    culprit_vid,
                    &blame.transcript_bytes,
                )
                .map_err(|e| GlassBreakError::InvalidProof(format!("{e:?}")))?;
                if !verifier.verify_validator_vote_non_repudiable(
                    culprit_vid,
                    &pre_open_msg,
                    &sigs[0],
                ) {
                    return Err(GlassBreakError::InvalidProof(
                        "SpdzBlame requires culprit domain-scoped pre-opening SPDZ signature"
                            .into(),
                    ));
                }
                Ok(())
            }
            UniversalFraudKind::ShardDeltaFraud => {
                // C-05, C-06 & C-07: Require authenticated SDFQ envelope binding every offender via
                // canonical sorted signatures, derive `gamma` deterministically, and bind BOTH
                // `height_or_round` and `digest_b`!
                let (prefix, sdfp_bytes, sigs) =
                    decode_authenticated_evidence(&self.evidence_bytes, b"SDFQ", 16)?;
                let prefix_gamma = u128::from_le_bytes(prefix.try_into().unwrap());
                let sdfp =
                    crate::shard_fraud_proof::ShardDeltaFraudProof::from_compact_fraud_bytes(
                        sdfp_bytes,
                    )
                    .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                let derived_gamma =
                    crate::shard_fraud_proof::derive_shard_rlc_gamma(&sdfp.bad_header);
                if prefix_gamma != derived_gamma {
                    return Err(GlassBreakError::InvalidProof(
                        "ShardDeltaFraud gamma does not match deterministic committed transcript"
                            .into(),
                    ));
                }
                let hdr_bytes = sdfp.bad_header.to_bytes();
                if sdfp.bad_header.shard_id != self.shard_id
                    || sdfp.bad_header.epoch != self.epoch
                    || self.height_or_round != sdfp.bad_header.epoch
                    || self.digest_a != domain_digest_256(b"VRNM_SHARD_HDR_V4", &[&hdr_bytes])
                    || self.digest_b
                        != domain_digest_256(b"VRNM_SHARD_DELTA_FRAUD_V4", &[&self.evidence_bytes])
                {
                    return Err(GlassBreakError::InvalidProof(
                        "ShardDeltaFraud header metadata mismatch".into(),
                    ));
                }
                // C-11: Verify offender signatures against `ShardCheckpointHeader::signing_bytes()`
                // (`VRNM_SHARD_CHECKPOINT_V4`), matching real production shard committee signatures!
                let sign_msg = sdfp.bad_header.signing_bytes();
                verify_exact_offender_sigs(&sign_msg, &sigs)?;
                sdfp.verify_fraud(derived_gamma)
                    .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                Ok(())
            }
            UniversalFraudKind::DelegationCapBreach => {
                // H-25 & M-02: Authenticate directly via the embedded WOTS+ cert + offending
                // request/tx signatures (zero voluntary post-hoc offender signature required!),
                // and NEVER call zero-crypto `verify_stateless()` on `CAPB` proofs!
                let inner = decode_dcbq_evidence(&self.evidence_bytes)?;
                if let Some(certs) = ctx.registered_session_certs
                    && !certs.contains_key(&self.digest_a)
                {
                    return Err(GlassBreakError::InvalidProof(
                        "DelegationCapBreach cert_id is not registered on-chain".into(),
                    ));
                }
                if inner.starts_with(b"CAP2") {
                    if inner.len() < 8 {
                        return Err(GlassBreakError::InvalidProof(
                            "truncated CAP2 evidence".into(),
                        ));
                    }
                    let cap_len = u16::from_le_bytes(inner[4..6].try_into().unwrap()) as usize;
                    if 6 + cap_len + 2 > inner.len() {
                        return Err(GlassBreakError::InvalidProof(
                            "malformed CAP2 length".into(),
                        ));
                    }
                    let cap_bytes = &inner[6..6 + cap_len];
                    let req_off = 6 + cap_len;
                    let req_len =
                        u16::from_le_bytes(inner[req_off..req_off + 2].try_into().unwrap()) as usize;
                    if req_off + 2 + req_len != inner.len() {
                        return Err(GlassBreakError::InvalidProof(
                            "malformed CAP2 request length".into(),
                        ));
                    }
                    let req_bytes = &inner[req_off + 2..];
                    let cap =
                        crate::agent_capability::CapabilityBreachProof::from_compact_fraud_bytes(
                            cap_bytes,
                        )
                        .ok_or_else(|| {
                            GlassBreakError::InvalidProof("malformed CAPB evidence".into())
                        })?;
                    let req = decode_delegated_spend_request(req_bytes).ok_or_else(|| {
                        GlassBreakError::InvalidProof("malformed DelegatedSpendRequest".into())
                    })?;
                    let reg_caps = ctx.registered_cap_certs.ok_or_else(|| {
                        GlassBreakError::InvalidProof(
                            "CAPB fraud verification requires registered AgentCapabilityCert context"
                                .into(),
                        )
                    })?;
                    let (owner_vid, reg_cert) = reg_caps.get(&self.digest_a).ok_or_else(|| {
                        GlassBreakError::InvalidProof(
                            "CAPB cert_id is not registered in registered_cap_certs".into(),
                        )
                    })?;
                    if self.offenders.len() != 1 || self.offenders[0] != *owner_vid {
                        return Err(GlassBreakError::InvalidProof(
                            "CAPB offender must match registered capability cert owner".into(),
                        ));
                    }
                    if cap.cert_id != self.digest_a
                        || cap.header.shard_id != self.shard_id
                        || self.height_or_round != cap.attempted_amount
                        || !cap.verify_with_cert(reg_cert, &req, ctx.chain_id)
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "CapabilityBreachProof failed cryptographic verify_with_cert".into(),
                        ));
                    }
                } else if let Ok(deleg) =
                    crate::ots_session::DelegationCapBreachProof::from_compact_fraud_bytes(inner)
                {
                    // M-04: Fail closed unless (owner_vid, cert_id) is anchored in
                    // registered_session_certs AND offenders == [owner_vid]!
                    let reg_sessions = ctx.registered_session_certs.ok_or_else(|| {
                        GlassBreakError::InvalidProof(
                            "OTS DelegationCapBreach requires registered_session_certs owner anchor"
                                .into(),
                        )
                    })?;
                    let owner_vid = reg_sessions.get(&deleg.cert_id).ok_or_else(|| {
                        GlassBreakError::InvalidProof(
                            "OTS DelegationCapBreach cert_id is not anchored in registered_session_certs"
                                .into(),
                        )
                    })?;
                    if self.offenders.len() != 1 || self.offenders[0] != *owner_vid {
                        return Err(GlassBreakError::InvalidProof(
                            "OTS DelegationCapBreach offender must match registered session owner"
                                .into(),
                        ));
                    }
                    if deleg.cert_id != self.digest_a
                        || deleg.header.shard_id != self.shard_id
                        || deleg.header.chain_id != ctx.chain_id
                        || self.height_or_round != deleg.observed_value
                        || deleg.offending_tx_bytes.is_empty()
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "DelegationCapBreachProof metadata mismatch".into(),
                        ));
                    }
                    // Embedded cold-wallet WOTS+ delegation cert sig + hot-session WOTS+ tx sig
                    // are verified directly by `deleg.verify()` with zero post-hoc cooperation.
                    deleg
                        .verify()
                        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                } else {
                    return Err(GlassBreakError::InvalidProof(
                        "DelegationCapBreach cert must carry valid CAP2 or OTS breach proof".into(),
                    ));
                }
                Ok(())
            }
            UniversalFraudKind::ChannelDispute => {
                // H-25, C-11 & M-07: Rely directly on `ChannelDisputeProof::verify_dispute`
                // (which verifies BOTH the payer's `VRNM_STR_UCLOSE_V4` close-claim WOTS+
                // signature on leaf `STREAM_CLOSE_RESERVED_LEAF` AND the newer-checkpoint WOTS+
                // signature against the on-chain `payer_hash_anchor`), without requiring an
                // unobtainable validator consensus signature over `VRNM_CHAN_UNILATERAL_CLOSE_V3`!
                let inner = decode_chdq_evidence(&self.evidence_bytes)?;
                let disp =
                    crate::it_stream_channel::ChannelDisputeProof::from_compact_fraud_bytes(inner)
                        .ok_or_else(|| {
                            GlassBreakError::InvalidProof(
                                "malformed CHDP channel dispute evidence".into(),
                            )
                        })?;
                let anchors = ctx.channel_anchors.ok_or_else(|| {
                    GlassBreakError::InvalidProof(
                        "ChannelDispute requires registered on-chain ChannelAnchorRecord context"
                            .into(),
                    )
                })?;
                let anchor = anchors.get(&disp.channel_id).ok_or_else(|| {
                    GlassBreakError::InvalidProof(format!(
                        "ChannelDispute channel_id {} is not anchored on-chain",
                        disp.channel_id
                    ))
                })?;
                if self.offenders.len() != 1 || self.offenders[0] != anchor.counterparty_id {
                    return Err(GlassBreakError::InvalidProof(
                        "ChannelDispute offender must match anchored channel counterparty_id"
                            .into(),
                    ));
                }
                let is_stale_dispute = disp.newer_cumulative > disp.stale_cumulative
                    || (disp.newer_seq > disp.stale_seq
                        && disp.newer_cumulative >= disp.stale_cumulative);
                // L-03: Bind `digest_a` deterministically to `(disp.channel_id, disp.stale_seq)`
                // matching `protocol_bridge::bridge_channel_dispute_self_authenticated`, so a
                // single valid ChannelDispute cannot be mutated 4,096 times to saturate
                // `seen_non_consensus_disputes`!
                let expected_digest_a = domain_digest_256(
                    b"VRNM_CHAN_STALE_V4",
                    &[&disp.channel_id.to_le_bytes(), &disp.stale_seq.to_le_bytes()],
                );
                if disp.newer_seq != self.height_or_round
                    || self.digest_a != expected_digest_a
                    || !is_stale_dispute
                    || anchor.expected_r == 0
                    || anchor.payer_hash_anchor == [0u8; 32]
                    || !disp.verify_dispute(
                        anchor.expected_r,
                        disp.revealed_newer_pad,
                        &anchor.payer_hash_anchor,
                    )
                {
                    return Err(GlassBreakError::InvalidProof(
                        "ChannelDisputeProof failed anchored cryptographic verification".into(),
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

    /// Deterministic SHA3-256 hash uniquely identifying this serialized fraud certificate.
    pub fn cert_hash(&self) -> Digest32 {
        let bytes = self.to_bytes().unwrap_or_default();
        domain_digest_256(b"VRNM_UNIVERSAL_FRAUD_CERT_V1", &[&bytes])
    }

    /// Canonical per-offender offense identity key (H-16).
    ///
    /// Computing one key per `(offender_vid, offense)` ensures `fraud_bundle_root` is 100%
    /// invariant to how relayers split or merge offender subsets on multi-signer `StateFraud` or
    /// `ShardDeltaFraud` certs, eliminating zero-stake `fraud_bundle_root` deadlock!
    pub fn canonical_offense_key_for_offender(&self, vid: ValidatorId) -> Digest32 {
        let mut buf = Vec::with_capacity(104);
        buf.push(self.kind as u8);
        buf.extend_from_slice(&self.shard_id.to_le_bytes());
        buf.extend_from_slice(&self.height_or_round.to_le_bytes());
        buf.extend_from_slice(&1u16.to_le_bytes());
        buf.extend_from_slice(&vid.to_le_bytes());
        match self.kind {
            UniversalFraudKind::Equivocation => {
                buf.extend_from_slice(&self.epoch.to_le_bytes());
                let (d_lo, d_hi) = if self.digest_a <= self.digest_b {
                    (&self.digest_a, &self.digest_b)
                } else {
                    (&self.digest_b, &self.digest_a)
                };
                buf.extend_from_slice(d_lo);
                buf.extend_from_slice(d_hi);
            }
            UniversalFraudKind::StateFraud => {
                buf.extend_from_slice(&self.epoch.to_le_bytes());
                buf.extend_from_slice(&self.digest_a);
                buf.extend_from_slice(&self.digest_b);
            }
            UniversalFraudKind::SpdzBlame => {
                buf.extend_from_slice(&self.digest_a);
            }
            UniversalFraudKind::ShardDeltaFraud => {
                buf.extend_from_slice(&self.epoch.to_le_bytes());
                buf.extend_from_slice(&self.digest_a);
            }
            UniversalFraudKind::DelegationCapBreach | UniversalFraudKind::ChannelDispute => {
                buf.extend_from_slice(&self.digest_a);
            }
        }
        domain_digest_256(b"VRNM_CANONICAL_OFFENSE_KEY_V1", &[&buf])
    }

    /// Canonical sorted deduplicated per-`(offender_vid, offense)` keys for `fraud_bundle_root` (H-16).
    pub fn canonical_offender_offense_keys(&self) -> Vec<Digest32> {
        let mut sorted_offenders = self.offenders.clone();
        sorted_offenders.sort_unstable();
        sorted_offenders.dedup();
        sorted_offenders
            .into_iter()
            .map(|vid| self.canonical_offense_key_for_offender(vid))
            .collect()
    }

    /// Canonical, non-malleable offense identity key (C-07, H-16).
    pub fn canonical_offense_key(&self) -> Digest32 {
        let mut sorted_offenders = self.offenders.clone();
        sorted_offenders.sort_unstable();
        sorted_offenders.dedup();
        if sorted_offenders.len() == 1 {
            return self.canonical_offense_key_for_offender(sorted_offenders[0]);
        }
        let mut buf = Vec::with_capacity(96 + sorted_offenders.len() * 8);
        buf.push(self.kind as u8);
        buf.extend_from_slice(&self.shard_id.to_le_bytes());
        buf.extend_from_slice(&self.height_or_round.to_le_bytes());
        buf.extend_from_slice(&(sorted_offenders.len() as u16).to_le_bytes());
        for vid in &sorted_offenders {
            buf.extend_from_slice(&vid.to_le_bytes());
        }
        match self.kind {
            UniversalFraudKind::Equivocation => {
                buf.extend_from_slice(&self.epoch.to_le_bytes());
                let (d_lo, d_hi) = if self.digest_a <= self.digest_b {
                    (&self.digest_a, &self.digest_b)
                } else {
                    (&self.digest_b, &self.digest_a)
                };
                buf.extend_from_slice(d_lo);
                buf.extend_from_slice(d_hi);
            }
            UniversalFraudKind::StateFraud => {
                buf.extend_from_slice(&self.epoch.to_le_bytes());
                buf.extend_from_slice(&self.digest_a);
                buf.extend_from_slice(&self.digest_b);
            }
            UniversalFraudKind::SpdzBlame => {
                buf.extend_from_slice(&self.digest_a);
            }
            UniversalFraudKind::ShardDeltaFraud => {
                buf.extend_from_slice(&self.epoch.to_le_bytes());
                buf.extend_from_slice(&self.digest_a);
            }
            UniversalFraudKind::DelegationCapBreach | UniversalFraudKind::ChannelDispute => {
                buf.extend_from_slice(&self.digest_a);
            }
        }
        domain_digest_256(b"VRNM_CANONICAL_OFFENSE_KEY_V1", &[&buf])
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

/// Compute the canonical `fraud_bundle_root` over sorted canonical offense keys (C-06, C-07).
pub fn compute_fraud_bundle_root(cert_keys: &BTreeSet<Digest32>) -> Digest32 {
    let mut cert_hashes_raw = Vec::with_capacity(cert_keys.len() * 32);
    for h in cert_keys {
        cert_hashes_raw.extend_from_slice(h);
    }
    domain_digest_256(b"VRNM_FRAUD_BUNDLE_ROOT_V1", &[&cert_hashes_raw])
}

/// Per-shard zero-admin Glass-Break Honest-Minority Recovery coordinator.
///
/// Scoped to a single `shard_id` so compromising one shard NEVER halts healthy sibling shards.
#[derive(Debug, Clone)]
pub struct GlassBreakCoordinator {
    chain_id: u64,
    shard_id: u16,
    current_epoch: u64,
    active_committee: BTreeSet<ValidatorId>,
    /// Historical committees indexed by epoch for historical `ShieldWithdraw` fraud verification (C-03).
    committees_by_epoch: BTreeMap<u64, BTreeSet<ValidatorId>>,
    last_safe_checkpoint: SubjectiveCheckpoint,
    diversity_policy: QuorumDiversityPolicy,
    /// Minimum verified PoP epochs required for Outer Pool candidates during Glass-Break
    /// reconstitution (H-04: aligned with `ValidatorRegistry::bond_policy.outer_pool_probation_epochs`).
    min_recovery_pop_epochs: u64,
    state: GlassBreakState,
    /// Permanently banned offenders across all epochs (never re-admitted into any committee).
    proven_offenders: BTreeSet<ValidatorId>,
    /// Current-recovery offenders whose certs are stored in `self.fraud_certs` (C-03, H-02).
    /// Cleared atomically alongside `fraud_certs` and `proven_offense_keys` in `activate_recovery()`.
    active_recovery_offenders: BTreeSet<ValidatorId>,
    fraud_certs: BTreeMap<Digest32, UniversalFraudCert>,
    /// Canonical per-`(offender_vid, offense)` keys for the active recovery round used to compute
    /// a subset-invariant `fraud_bundle_root` (H-16, C-03, H-02).
    proven_offense_keys: BTreeSet<Digest32>,
    /// Verified epoch beacon scalar anchored into `recovery_seed` (H-20).
    epoch_beacon_gamma: u128,
    /// Deduplication set for non-consensus disputes (`DelegationCapBreach`, `ChannelDispute`)
    /// kept strictly separate from `fraud_certs` so they never pollute `fraud_bundle_root` (M-17).
    seen_non_consensus_disputes: BTreeSet<Digest32>,
    /// Authenticated finalized parent `BlockHeader`s anchored for `StateFraud` verification (C-02).
    known_parent_headers: BTreeMap<Digest32, crate::safety_finality::BlockHeader>,
    /// Epoch-aware recovery parent anchors keyed by `RecoveryGenesisHeader::header_hash()` so
    /// post-Glass-Break `StateFraud` certificates at `cp.height + 1` verify cleanly (HIGH-10).
    recovery_parent_anchors: BTreeMap<Digest32, RecoveryParentAnchorEntry>,
    channel_anchors: BTreeMap<u64, ChannelAnchorRecord>,
    /// Registered on-chain OTS session delegation certificates (`cert_id -> owner_vid`, M-04).
    registered_session_certs: BTreeMap<Digest32, ValidatorId>,
    registered_cap_certs:
        BTreeMap<Digest32, (ValidatorId, crate::agent_capability::AgentCapabilityCert)>,
    /// Pre-opening BDOZ `(k, s)` commitments `(session_id, victim_vid, culprit_vid) -> digest` (C-03).
    bdoz_key_commitments: crate::state_validity::BdozKeyCommitmentMap,
    /// Highest consensus epoch observed at or above `last_safe_checkpoint` so Glass-Break
    /// `recovery_epoch` strictly exceeds every pre-recovery vote epoch (`R15-CRIT-04`).
    max_observed_epoch: u64,
    /// Canonical height-0 genesis hash (`GenesisConfig::genesis_hash()` or `GENESIS_HEADER_HASH`)
    /// anchoring pre-recovery height-1 `StateFraud` certs (`R15-HIGH-05`).
    genesis_hash: Option<Digest32>,
    /// Applied Glass-Break recovery boundaries `(rec_height, rec_epoch)` preventing recovery-straddling
    /// `Equivocation` certs from slashing honest survivors (`R15-CRIT-04`, `R15-HIGH-03`).
    recovery_boundaries: Vec<(u64, u64)>,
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
        let mut committees_by_epoch = BTreeMap::new();
        committees_by_epoch.insert(current_epoch, committee_set.clone());
        let genesis_hash = if last_safe_checkpoint.height == 0 {
            Some(last_safe_checkpoint.header_hash)
        } else {
            None
        };
        Ok(Self {
            chain_id: 1,
            shard_id,
            current_epoch,
            active_committee: committee_set,
            committees_by_epoch,
            last_safe_checkpoint,
            diversity_policy,
            min_recovery_pop_epochs: 1,
            state: GlassBreakState::Normal,
            proven_offenders: BTreeSet::new(),
            active_recovery_offenders: BTreeSet::new(),
            fraud_certs: BTreeMap::new(),
            proven_offense_keys: BTreeSet::new(),
            epoch_beacon_gamma: 0,
            seen_non_consensus_disputes: BTreeSet::new(),
            known_parent_headers: BTreeMap::new(),
            recovery_parent_anchors: BTreeMap::new(),
            channel_anchors: BTreeMap::new(),
            registered_session_certs: BTreeMap::new(),
            registered_cap_certs: BTreeMap::new(),
            bdoz_key_commitments: BTreeMap::new(),
            max_observed_epoch: current_epoch,
            genesis_hash,
            recovery_boundaries: Vec::new(),
        })
    }

    /// Record any observed pre-recovery consensus epoch (e.g. from `FinalityGuard::current_epoch`)
    /// so `propose_reconstitution` selects `recovery_epoch > max_observed_epoch` (`R15-CRIT-04`).
    /// Bounded to `<= current_epoch + 1` and `< u64::MAX` (`R16-CRIT-04`). If already in
    /// `Reconstituting` with `plan.recovery_epoch <= epoch`, reverts `Reconstituting -> Frozen`
    /// monotonically (at most once per cycle) so skewed partitions converge on `E + 2` (`HIGH-02`).
    pub fn observe_epoch(&mut self, epoch: u64) {
        let max_allowed = self.current_epoch.saturating_add(1);
        if epoch > self.max_observed_epoch && epoch <= max_allowed && epoch < u64::MAX {
            self.max_observed_epoch = epoch;
            if let GlassBreakState::Reconstituting { plan } = &self.state
                && epoch >= plan.recovery_epoch
            {
                self.state = GlassBreakState::Frozen {
                    compromised_epoch: plan.compromised_epoch,
                    last_safe_checkpoint: plan.last_safe_checkpoint.clone(),
                };
            }
        }
    }

    /// Pin the canonical chain `GenesisConfig::genesis_hash()` for height-1 `StateFraud`
    /// verification (`R15-HIGH-05`).
    pub fn set_genesis_hash(&mut self, genesis_hash: Digest32) {
        self.genesis_hash = Some(genesis_hash);
    }

    /// Initialize a shard's Glass-Break coordinator aligned with a `CoreBondPolicy` so
    /// `min_recovery_pop_epochs` matches `ValidatorRegistry::reconstitute_after_glass_break` (H-04).
    pub fn new_with_bond_policy(
        shard_id: u16,
        current_epoch: u64,
        active_committee: Vec<ValidatorId>,
        last_safe_checkpoint: SubjectiveCheckpoint,
        diversity_policy: QuorumDiversityPolicy,
        bond_policy: &crate::dynamic_quorum::CoreBondPolicy,
    ) -> Result<Self, GlassBreakError> {
        let mut coord = Self::new(
            shard_id,
            current_epoch,
            active_committee,
            last_safe_checkpoint,
            diversity_policy,
        )?;
        coord.min_recovery_pop_epochs = bond_policy.outer_pool_probation_epochs.max(1);
        Ok(coord)
    }

    /// Configure the minimum verified PoP epochs required for Outer Pool recovery candidates (H-04).
    pub fn set_min_recovery_pop_epochs(&mut self, min_pop_epochs: u64) {
        self.min_recovery_pop_epochs = min_pop_epochs.max(1);
    }

    /// Configured minimum verified PoP epochs required for Outer Pool recovery candidates (H-04).
    #[inline]
    pub const fn min_recovery_pop_epochs(&self) -> u64 {
        self.min_recovery_pop_epochs
    }

    /// Current-recovery fraud certificates stored for this freeze/recovery cycle (C-03, H-02).
    pub fn stored_fraud_certs(&self) -> Vec<UniversalFraudCert> {
        self.fraud_certs.values().cloned().collect()
    }

    /// Record an authenticated finalized parent `BlockHeader` for `StateFraud` anchoring (C-02, M-20).
    pub fn record_known_parent_header(
        &mut self,
        parent_header: crate::safety_finality::BlockHeader,
    ) -> Result<(), GlassBreakError> {
        if parent_header.shard_id != self.shard_id {
            return Err(GlassBreakError::InvalidProof(format!(
                "parent header shard {} does not match coordinator shard {}",
                parent_header.shard_id, self.shard_id
            )));
        }
        self.known_parent_headers
            .insert(parent_header.header_hash(), parent_header);
        Ok(())
    }

    /// Record an epoch-aware recovery parent anchor mapping `recovery_header_hash` -> pre-recovery
    /// parent header + `recovery_epoch` for post-Glass-Break `StateFraud` verification (HIGH-10).
    pub fn record_recovery_parent_anchor(
        &mut self,
        recovery_header_hash: Digest32,
        parent_checkpoint_height: u64,
        recovery_epoch: u64,
        pre_recovery_parent_header: Option<crate::safety_finality::BlockHeader>,
    ) -> Result<(), GlassBreakError> {
        if let Some(ref hdr) = pre_recovery_parent_header {
            if hdr.shard_id != self.shard_id {
                return Err(GlassBreakError::InvalidProof(format!(
                    "recovery parent header shard {} does not match coordinator shard {}",
                    hdr.shard_id, self.shard_id
                )));
            }
            if hdr.height != parent_checkpoint_height {
                return Err(GlassBreakError::InvalidProof(format!(
                    "recovery parent header height {} does not match checkpoint height {}",
                    hdr.height, parent_checkpoint_height
                )));
            }
        } else if parent_checkpoint_height != 0 {
            return Err(GlassBreakError::InvalidProof(
                "non-genesis recovery parent anchor requires pre_recovery_parent_header".into(),
            ));
        }
        let pre_recovery_parent_hash = pre_recovery_parent_header
            .as_ref()
            .map(crate::safety_finality::BlockHeader::header_hash)
            .or_else(|| {
                (parent_checkpoint_height == 0).then(|| {
                    self.genesis_hash
                        .unwrap_or(crate::safety_finality::GENESIS_HEADER_HASH)
                })
            });
        self.recovery_parent_anchors.insert(
            recovery_header_hash,
            RecoveryParentAnchorEntry {
                shard_id: self.shard_id,
                parent_checkpoint_height,
                recovery_epoch,
                pre_recovery_parent_header,
                pre_recovery_parent_hash,
            },
        );
        Ok(())
    }

    /// Epoch-aware recovery parent anchors keyed by `RecoveryGenesisHeader::header_hash()` (HIGH-10).
    pub fn recovery_parent_anchors(&self) -> &BTreeMap<Digest32, RecoveryParentAnchorEntry> {
        &self.recovery_parent_anchors
    }

    /// Record a historical or current epoch committee without mutating `active_committee` (C-03).
    pub fn record_epoch_committee(&mut self, epoch: u64, committee: BTreeSet<ValidatorId>) {
        if !committee.is_empty() {
            self.committees_by_epoch.insert(epoch, committee);
        }
    }

    /// Rotate the active committee for `epoch`, preserving all prior epoch committees in
    /// `committees_by_epoch` for historical `ShieldWithdraw` fraud verification (C-03, HIGH-11).
    ///
    /// Rejects calls while frozen/reconstituting, rejects active committees containing any
    /// permanently banned `proven_offenders`, and clears per-epoch recovery state (`fraud_certs`,
    /// `active_recovery_offenders`, `proven_offense_keys`) when advancing `epoch > current_epoch`.
    pub fn set_active_committee_for_epoch(
        &mut self,
        epoch: u64,
        committee: Vec<ValidatorId>,
    ) -> Result<(), GlassBreakError> {
        if self.is_frozen() {
            return Err(GlassBreakError::InvalidTransition(
                "cannot rotate active committee via set_active_committee_for_epoch while frozen",
            ));
        }
        let committee_set: BTreeSet<ValidatorId> = committee.into_iter().collect();
        if committee_set.len() < 4 {
            return Err(GlassBreakError::InsufficientHonestCandidates {
                have: committee_set.len(),
                need: 4,
            });
        }
        if epoch >= self.current_epoch
            && let Some(&banned) = committee_set
                .iter()
                .find(|vid| self.proven_offenders.contains(vid))
        {
            return Err(GlassBreakError::InvalidProof(format!(
                "committee for epoch {epoch} contains permanently banned offender {banned}"
            )));
        }
        self.committees_by_epoch.insert(epoch, committee_set.clone());
        if epoch > self.current_epoch {
            // HIGH-11: Reset per-epoch recovery accumulators on normal epoch rotation so stale
            // <= f offenders from prior epochs never split recovery_seed or exhaust
            // MAX_STORED_FRAUD_CERTS (permanent bans stay in `self.proven_offenders`).
            self.fraud_certs.clear();
            self.active_recovery_offenders.clear();
            self.proven_offense_keys.clear();
            self.current_epoch = epoch;
            self.active_committee = committee_set;
        } else if epoch == self.current_epoch {
            self.active_committee = committee_set;
        }
        Ok(())
    }

    /// Historical committees indexed by epoch (C-03).
    pub fn committees_by_epoch(&self) -> &BTreeMap<u64, BTreeSet<ValidatorId>> {
        &self.committees_by_epoch
    }

    /// Configure the chain ID used when verifying `StateFraud` proofs (C-07).
    pub fn set_chain_id(&mut self, chain_id: u64) {
        self.chain_id = chain_id;
    }

    /// Pin the verified epoch beacon output `gamma` anchored into deterministic recovery seeds (H-20).
    pub fn set_epoch_beacon_gamma(&mut self, gamma: u128) {
        self.epoch_beacon_gamma = gamma;
    }

    /// Register an on-chain `ItStreamChannel` anchor for `ChannelDispute` verification (C-06).
    pub fn register_channel_anchor(&mut self, anchor: ChannelAnchorRecord) {
        self.channel_anchors.insert(anchor.channel_id, anchor);
    }

    /// Register an on-chain delegated session certificate ID and its owner for `DelegationCapBreach` verification (M-04).
    pub fn register_session_cert(&mut self, owner_vid: ValidatorId, cert_id: Digest32) {
        self.registered_session_certs.insert(cert_id, owner_vid);
    }

    /// Register a pre-opening BDOZ `(k, s)` commitment for `(session_id, victim_vid, culprit_vid)` (C-03).
    pub fn register_bdoz_key_commitment(
        &mut self,
        session_id: u64,
        victim_vid: ValidatorId,
        culprit_vid: ValidatorId,
        commitment: Digest32,
    ) {
        self.bdoz_key_commitments
            .insert((session_id, victim_vid, culprit_vid), commitment);
    }

    /// Register an on-chain `AgentCapabilityCert` and its owning `ValidatorId` for `CAP2` fraud verification (M-02).
    pub fn register_capability_cert(
        &mut self,
        owner_vid: ValidatorId,
        cert: crate::agent_capability::AgentCapabilityCert,
    ) {
        self.registered_session_certs.insert(cert.cert_id, owner_vid);
        self.registered_cap_certs
            .insert(cert.cert_id, (owner_vid, cert));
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
        // R16-CRIT-04: Strictly bound `cert.epoch` to `<= current_epoch + 1` and `< u64::MAX`
        // BEFORE verification or state mutation so no validator or zero-bond outsider can jump
        // `max_observed_epoch` ahead or brick recovery at `u64::MAX`!
        let max_allowed_cert_epoch = self
            .current_epoch
            .checked_add(1)
            .ok_or_else(|| GlassBreakError::InvalidProof("current_epoch overflow".into()))?;
        if cert.epoch > max_allowed_cert_epoch || cert.epoch == u64::MAX {
            return Err(GlassBreakError::InvalidProof(format!(
                "R16-CRIT-04: cert.epoch {} exceeds allowed bound <= {}",
                cert.epoch, max_allowed_cert_epoch
            )));
        }

        // MANDATORY full cryptographic & context-anchored verification BEFORE slashing or freezing (C-02, C-03, C-06, C-07, C-11, H-08, M-04, R15-CRIT-04, R15-HIGH-03, R15-HIGH-05)!
        let ctx = UniversalFraudVerifyContext {
            chain_id: self.chain_id,
            active_committee: Some(&self.active_committee),
            committees_by_epoch: Some(&self.committees_by_epoch),
            known_parent_headers: Some(&self.known_parent_headers),
            recovery_parent_anchors: Some(&self.recovery_parent_anchors),
            tx_verifier: None,
            registered_session_certs: Some(&self.registered_session_certs),
            registered_cap_certs: Some(&self.registered_cap_certs),
            channel_anchors: Some(&self.channel_anchors),
            bdoz_key_commitments: Some(&self.bdoz_key_commitments),
            genesis_hash: self.genesis_hash,
            recovery_boundaries: Some(&self.recovery_boundaries),
        };
        cert.verify_with_context(verifier, &ctx)?;
        // C-07: Deduplicate by canonical non-malleable offense identity key so mutating unchecked
        // fields or swapping headers can NEVER exhaust MAX_STORED_FRAUD_CERTS or split fraud_bundle_root.
        let offense_key = cert.canonical_offense_key();

        // C-06 & M-17: Strictly separate consensus-validator slashing proofs from non-validator
        // user/agent/channel disputes (`DelegationCapBreach`, `ChannelDispute`). Non-consensus
        // disputes NEVER slash validator bonds, NEVER trigger shard freeze, and NEVER enter
        // `self.fraud_certs` / `fraud_bundle_root`!
        let is_validator_consensus_fraud = matches!(
            cert.kind,
            UniversalFraudKind::Equivocation
                | UniversalFraudKind::StateFraud
                | UniversalFraudKind::SpdzBlame
                | UniversalFraudKind::ShardDeltaFraud
        );

        if !is_validator_consensus_fraud {
            if self.seen_non_consensus_disputes.len() < MAX_STORED_FRAUD_CERTS {
                self.seen_non_consensus_disputes.insert(offense_key);
            }
            return Ok((0, self.is_frozen()));
        }

        let per_offender_keys = cert.canonical_offender_offense_keys();
        if self.fraud_certs.contains_key(&offense_key)
            || (!per_offender_keys.is_empty()
                && per_offender_keys
                    .iter()
                    .all(|k| self.proven_offense_keys.contains(k)))
        {
            return Ok((0, self.is_frozen()));
        }

        // C-05: Reject multi-offender StateFraud / ShardDeltaFraud certs containing any non-committee
        // signer so an active offender can never piggyback unbonded/outsider keys into
        // `active_recovery_offenders`, grind `recovery_seed`, or brick FinalityGuard/LightClient.
        if matches!(
            cert.kind,
            UniversalFraudKind::StateFraud | UniversalFraudKind::ShardDeltaFraud
        ) && !self.active_committee.is_empty()
            && cert
                .offenders
                .iter()
                .any(|vid| !self.active_committee.contains(vid))
        {
            return Err(GlassBreakError::InvalidProof(
                "C-05: StateFraud/ShardDeltaFraud offenders must all belong to active_committee"
                    .into(),
            ));
        }

        // H-13 & C-05: Pre-compute whether this cert proves a new active-committee offender,
        // slashes a bonded validator, or adds a secondary active-committee offense key, and check
        // storage capacity BEFORE mutating `proven_offenders` or `tokenomics`!
        let will_prove_new_active = cert
            .offenders
            .iter()
            .any(|vid| self.active_committee.contains(vid) && !self.proven_offenders.contains(vid));
        let will_slash_bond = cert.offenders.iter().any(|&vid| {
            tokenomics.vault(vid).is_some_and(|v| {
                v.bond > 0 && v.status != crate::tokenomics::ValidatorStatus::Ejected
            })
        });
        let touches_active_committee = cert
            .offenders
            .iter()
            .any(|vid| self.active_committee.contains(vid));
        let will_store_primary =
            will_prove_new_active || (will_slash_bond && touches_active_committee);
        if will_store_primary && self.fraud_certs.len() >= MAX_STORED_FRAUD_CERTS {
            return Err(GlassBreakError::InvalidProof(
                "fraud_certs storage capacity reached".into(),
            ));
        }
        // Order-independent cross-gossip convergence (H-13) and R12 H-01 griefing defense:
        // During `Reconstituting`, skip storing secondary certs for already-slashed active
        // offenders so a zero-bond offender can NEVER mutate `fraud_certs` or stall recovery.
        // R15-MED-03: Also detect verified offenders belonging to a pending `Reconstituting`
        // committee plan even if they were ALREADY slashed in shared `tokenomics` (e.g. via
        // `ValidatorRegistry::apply_equivocation_proof`) so they are recorded in `proven_offenders`
        // and immediately revert `Reconstituting -> Frozen`!
        let touches_reconstituting = match &self.state {
            GlassBreakState::Reconstituting { plan } => cert.offenders.iter().any(|vid| {
                plan.reconstituted_committee.contains(vid) && !self.proven_offenders.contains(vid)
            }),
            _ => false,
        };
        let in_reconstituting = matches!(self.state, GlassBreakState::Reconstituting { .. });
        // R17-HIGH-02: If already in `Reconstituting` at `plan.recovery_epoch` and a verified
        // active-committee fraud cert arrives at a strictly higher allowed epoch (`E + 1 <= current + 1`)
        // that collides with `plan.recovery_epoch`, advance `max_observed_epoch` and revert
        // `Reconstituting -> Frozen` monotonically (at most once per cycle) so partitions with
        // skewed cert epochs (`E` vs `E + 1`) deterministically converge on `recovery_epoch = E + 2`.
        let raises_reconstituting_epoch = match &self.state {
            GlassBreakState::Reconstituting { plan } => {
                touches_active_committee
                    && cert.epoch > self.max_observed_epoch
                    && cert.epoch >= plan.recovery_epoch
            }
            _ => false,
        };
        let will_store_secondary = !in_reconstituting
            && !will_store_primary
            && touches_active_committee
            && self.fraud_certs.len() < MAX_STORED_FRAUD_CERTS / 2;

        // C-03, C-05, R15-MED-03 & R17-HIGH-02: Gate ALL state mutation strictly behind primary
        // active/bond slashing, reconstituting-candidate disqualification, monotonic
        // reconstituting-epoch advancement, or secondary active-committee cert storage.
        // Zero-bond / already-ejected unrelated outsider certs remain no-ops.
        if !will_store_primary
            && !will_slash_bond
            && !will_store_secondary
            && !touches_reconstituting
            && !raises_reconstituting_epoch
        {
            return Ok((0, self.is_frozen()));
        }

        // C-11: Only count offenders who are CURRENT members of `self.active_committee` and NOT
        // already proven/ejected toward triggering a new safety freeze! Non-committee outsiders
        // or already-ejected 0-bond validators can NEVER freeze any shard.
        let mut newly_proven_active_offenders = 0usize;
        for &vid in &cert.offenders {
            if self.active_committee.contains(&vid) && !self.proven_offenders.contains(&vid) {
                newly_proven_active_offenders += 1;
            }
        }
        let mut total_slashed = 0u64;
        let mut slashed_vids = BTreeSet::new();
        for &vid in &cert.offenders {
            if let Ok(rcpt) = tokenomics.slash_validator(vid, SlashingOffense::Equivocation) {
                total_slashed = total_slashed.saturating_add(rcpt.slashed_amount);
                if rcpt.slashed_amount > 0 {
                    slashed_vids.insert(vid);
                }
            }
        }

        let active_recovery_offenders_before = self.active_recovery_offenders.len();
        // C-03, C-05, C-07, H-16 & H-13:
        // - Only `self.active_committee` offenders may enter `active_recovery_offenders`,
        //   `proven_offense_keys`, and `fraud_certs` (matching FinalityGuard and ValidatorRegistry
        //   so outsiders can never poison `plan.slashed_offenders`, grind `recovery_seed`, or
        //   grief `Reconstituting`).
        // - Bonded non-committee outsiders are still slashed in `tokenomics` and permanently
        //   banned in `self.proven_offenders` (preventing Outer Pool promotion), without polluting
        //   `active_recovery_offenders` or `fraud_certs`!
        let store_active_recovery_cert =
            newly_proven_active_offenders > 0
                || (total_slashed > 0 && touches_active_committee)
                || will_store_secondary
                || raises_reconstituting_epoch;
        if store_active_recovery_cert {
            for &vid in &cert.offenders {
                if self.active_committee.contains(&vid) {
                    self.proven_offenders.insert(vid);
                    self.active_recovery_offenders.insert(vid);
                } else if slashed_vids.contains(&vid) {
                    self.proven_offenders.insert(vid);
                }
            }
            for k in per_offender_keys {
                self.proven_offense_keys.insert(k);
            }
            if raises_reconstituting_epoch && cert.epoch > self.max_observed_epoch {
                self.max_observed_epoch = cert.epoch;
            }
            if self.fraud_certs.len() < MAX_STORED_FRAUD_CERTS {
                // R15-CRIT-04 & R16-CRIT-04: Only advance `max_observed_epoch` after passing ALL
                // active-committee, capacity, and outsider no-op gates so zero-bond outsiders can
                // never cause split-brain `recovery_epoch` divergence across partitions!
                if cert.epoch > self.max_observed_epoch {
                    self.max_observed_epoch = cert.epoch;
                }
                self.fraud_certs.insert(offense_key, cert);
            }
        } else if !slashed_vids.is_empty() || touches_reconstituting {
            for &vid in &slashed_vids {
                self.proven_offenders.insert(vid);
            }
            if let GlassBreakState::Reconstituting { plan } = &self.state {
                for &vid in &cert.offenders {
                    if plan.reconstituted_committee.contains(&vid) {
                        self.proven_offenders.insert(vid);
                    }
                }
            }
        }
        let active_recovery_offenders_changed =
            self.active_recovery_offenders.len() != active_recovery_offenders_before;

        let active_offenders = self
            .proven_offenders
            .iter()
            .filter(|vid| self.active_committee.contains(vid))
            .count();

        // H-22, R12 H-01 & R17-HIGH-02: If a pending Reconstituting plan contains ANY proven
        // offender, `active_recovery_offenders` grew during Reconstituting, OR a verified higher-
        // epoch (`E + 1`) active-committee cert raised `max_observed_epoch >= plan.recovery_epoch`,
        // immediately revert `Reconstituting -> Frozen` so `propose_reconstitution()` re-runs cleanly!
        if let GlassBreakState::Reconstituting { plan } = &self.state
            && (active_recovery_offenders_changed
                || raises_reconstituting_epoch
                || plan
                    .reconstituted_committee
                    .iter()
                    .any(|vid| self.proven_offenders.contains(vid)))
        {
            self.state = GlassBreakState::Frozen {
                compromised_epoch: plan.compromised_epoch,
                last_safe_checkpoint: plan.last_safe_checkpoint.clone(),
            };
        }

        // C-11 & H-24: Freeze whenever newly proven active-committee offenders push
        // active_offenders > max_faults(), regardless of cert_epoch (so historical fraud certs
        // for currently-active offenders never permanently lock out safety freeze!).
        let should_freeze = newly_proven_active_offenders > 0 && active_offenders > self.max_faults();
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
        // C-03 & H-02: Derive `slashed_offenders` and `fraud_bundle_root` strictly from the
        // active-recovery sets backed by `self.fraud_certs`, while keeping permanent bans across
        // epochs in `self.proven_offenders` for candidate exclusion!
        let slashed_offenders: Vec<ValidatorId> =
            self.active_recovery_offenders.iter().copied().collect();

        // Compute deterministic subset-invariant fraud bundle root (H-16) & UNGRINDABLE recovery
        // seed anchored strictly to immutable pre-freeze chain entropy + verified epoch beacon +
        // sorted unique offender IDs (H-13, C-12: omitting `fraud_bundle_root` eliminates both
        // cross-partition cert-set divergence AND offline fraud-bundle grinding!).
        let fraud_bundle_root = compute_fraud_bundle_root(&self.proven_offense_keys);
        let mut off_raw = Vec::with_capacity(slashed_offenders.len() * 8);
        for &vid in &slashed_offenders {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let recovery_seed = domain_digest_256(
            b"VRNM_GLASS_BREAK_V3",
            &[
                &self.shard_id.to_le_bytes(),
                &compromised_epoch.to_le_bytes(),
                &self.epoch_beacon_gamma.to_le_bytes(),
                &safe_cp.height.to_le_bytes(),
                &safe_cp.header_hash,
                &safe_cp.state_root,
                &off_raw,
            ],
        );

        // Filter out 100% of permanently banned offenders and rank remaining honest candidates
        // deterministically (honest Core survivors prioritized first, then PoP-verified Outer Pool
        // meeting `min_recovery_pop_epochs` ranked by seed, H-04).
        let min_pop_epochs = self.min_recovery_pop_epochs.max(1);
        let mut eligible: Vec<RecoveryCandidate> = candidates
            .iter()
            .copied()
            .filter(|c| !self.proven_offenders.contains(&c.validator_id))
            .filter(|c| c.was_honest_core_survivor || c.verified_pop_epochs >= min_pop_epochs)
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

        // H-23: Run target-size greedy 4D diversity selection WITHOUT intermediate `trial.len() >= 4`
        // rejection against smaller `compute_bft_params(trial.len())`, so committees of size >= 7
        // (where `max_faults >= 2`) never deadlock when the first 2-3 ranked survivors share an
        // OS/ISA/compiler. Validate once against `compute_bft_params(size)` and step down `size`
        // only if fewer than `target_n` diverse candidates are available!
        let select_for_size = |size: usize| -> Option<(Vec<ValidatorId>, Vec<QuorumDiversityProfile>)> {
            let bft = compute_bft_params(size).ok()?;
            let max_os = self
                .diversity_policy
                .max_per_os_family
                .unwrap_or(bft.max_faults)
                .min(bft.max_faults)
                .max(1);
            let max_isa = self
                .diversity_policy
                .max_per_cpu_isa
                .unwrap_or(bft.max_faults)
                .min(bft.max_faults)
                .max(1);
            let max_comp = self
                .diversity_policy
                .max_per_compiler_lineage
                .unwrap_or(bft.max_faults)
                .min(bft.max_faults)
                .max(1);
            let max_asn = self.diversity_policy.max_per_asn.max(1);
            let max_geo = self.diversity_policy.max_per_geo_cell;

            let mut chosen_ids: Vec<ValidatorId> = Vec::with_capacity(size);
            let mut chosen_profiles: Vec<QuorumDiversityProfile> = Vec::with_capacity(size);
            for cand in &eligible {
                if chosen_ids.len() >= size {
                    break;
                }
                let d = cand.diversity;
                let os_cnt = chosen_profiles.iter().filter(|p| p.os_family == d.os_family).count();
                let isa_cnt = chosen_profiles.iter().filter(|p| p.cpu_isa == d.cpu_isa).count();
                let comp_cnt = chosen_profiles
                    .iter()
                    .filter(|p| p.compiler_lineage == d.compiler_lineage)
                    .count();
                let asn_cnt = chosen_profiles.iter().filter(|p| p.asn == d.asn).count();
                if os_cnt >= max_os || isa_cnt >= max_isa || comp_cnt >= max_comp || asn_cnt >= max_asn {
                    continue;
                }
                if let Some(mg) = max_geo {
                    let geo_cnt = chosen_profiles
                        .iter()
                        .filter(|p| p.geo_cell_id == d.geo_cell_id)
                        .count();
                    if geo_cnt >= mg {
                        continue;
                    }
                }
                chosen_profiles.push(d);
                chosen_ids.push(cand.validator_id);
            }
            if chosen_ids.len() != size {
                return None;
            }
            if self.diversity_policy.validate(&chosen_profiles, bft).is_err() {
                return None;
            }
            Some((chosen_ids, chosen_profiles))
        };

        let mut selected: Option<(Vec<ValidatorId>, Vec<QuorumDiversityProfile>)> = None;
        let max_possible = target_n.min(eligible.len());
        if max_possible >= 4 {
            for try_size in (4..=max_possible).rev() {
                if let Some(res) = select_for_size(try_size) {
                    selected = Some(res);
                    break;
                }
            }
        }
        let (mut chosen_ids, _chosen_profiles) = match selected {
            Some(res) => res,
            None => {
                return Err(GlassBreakError::InsufficientHonestCandidates {
                    have: eligible.len().min(3),
                    need: 4,
                });
            }
        };
        chosen_ids.sort_unstable();

        // R15-CRIT-04: Choose `recovery_epoch = max(compromised_epoch, max_observed_epoch,
        // max_fraud_epoch) + 1` so `recovery_epoch` strictly exceeds EVERY pre-recovery vote epoch
        // at `cp.height + 1` (preventing recovery epoch collision and false survivor slashing!).
        let max_fraud_epoch = self
            .fraud_certs
            .values()
            .map(|c| c.epoch)
            .max()
            .unwrap_or(compromised_epoch);
        let recovery_epoch = compromised_epoch
            .max(self.max_observed_epoch)
            .max(max_fraud_epoch)
            .checked_add(1)
            .ok_or(GlassBreakError::InvalidTransition(
                "R16-CRIT-04: recovery_epoch overflow",
            ))?;
        let plan = RecoveryCommitteePlan {
            shard_id: self.shard_id,
            compromised_epoch,
            recovery_epoch,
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

        // H-13: Align cross-partition recovery strictly on `slashed_offenders_root` and
        // `new_validator_set_root` (requiring non-zero `fraud_bundle_root`), so partitions that
        // proved the exact same `slashed_offenders` via different cert subsets never deadlock!
        let expected_genesis = plan.build_genesis_header();
        if header.shard_id != self.shard_id
            || header.recovery_epoch != plan.recovery_epoch
            || header.parent_checkpoint_height != plan.last_safe_checkpoint.height
            || header.parent_checkpoint_hash != plan.last_safe_checkpoint.header_hash
            || header.parent_state_root != plan.last_safe_checkpoint.state_root
            || header.slashed_offenders_root != expected_genesis.slashed_offenders_root
            || header.new_validator_set_root != plan.new_validator_set_root()
            || header.fraud_bundle_root == [0u8; 32]
        {
            return Err(GlassBreakError::CheckpointMismatch);
        }

        let new_set: BTreeSet<ValidatorId> =
            plan.reconstituted_committee.iter().copied().collect();
        // H-22: Never activate a recovery plan whose reconstituted_committee contains any proven offender.
        if new_set.iter().any(|vid| self.proven_offenders.contains(vid)) {
            return Err(GlassBreakError::InvalidTransition(
                "reconstituted committee contains a proven offender",
            ));
        }
        let bft = compute_bft_params(new_set.len()).map_err(|_| {
            GlassBreakError::InsufficientHonestCandidates {
                have: new_set.len(),
                need: 4,
            }
        })?;

        let retained_surviving_core: BTreeSet<ValidatorId> = self
            .active_committee
            .iter()
            .copied()
            .filter(|vid| !self.proven_offenders.contains(vid) && new_set.contains(vid))
            .collect();

        if header.signatures.len() > new_set.len() {
            return Err(GlassBreakError::InvalidProof(
                "RecoveryGenesisHeader signature count exceeds reconstituted committee size".into(),
            ));
        }
        let msg = header.sign_bytes();
        let mut seen_signers = BTreeSet::new();
        let mut valid_signers = BTreeSet::new();
        let mut valid_surviving_core_signers = BTreeSet::new();
        for sig in &header.signatures {
            if !seen_signers.insert(sig.validator_id) {
                return Err(GlassBreakError::InvalidProof(
                    "RecoveryGenesisHeader contains duplicate signer".into(),
                ));
            }
            if !new_set.contains(&sig.validator_id)
                || self.proven_offenders.contains(&sig.validator_id)
            {
                continue;
            }
            // R12 H-03: Globally broadcast RecoveryGenesisHeader uses non-repudiable public WOTS+
            // verification so Hybrid-Dual mode never deadlocks recovery!
            if verifier.verify_validator_vote_non_repudiable(sig.validator_id, &msg, sig) {
                valid_signers.insert(sig.validator_id);
                if retained_surviving_core.contains(&sig.validator_id) {
                    valid_surviving_core_signers.insert(sig.validator_id);
                }
            }
        }
        if valid_signers.len() < bft.threshold {
            return Err(GlassBreakError::InsufficientRecoverySignatures {
                have: valid_signers.len(),
                need: bft.threshold,
            });
        }
        // R12 C-04: Honest-minority-compatible surviving Core endorsement threshold (`>= 1` when
        // `retained_surviving_core` is non-empty), matching `ValidatorRegistry::reconstitute_after_glass_break`
        // so silent-cartel validators can NEVER deadlock recovery or split-brain across modules!
        let min_core_anchors = usize::from(!retained_surviving_core.is_empty());
        if valid_surviving_core_signers.len() < min_core_anchors {
            return Err(GlassBreakError::InsufficientRecoverySignatures {
                have: valid_surviving_core_signers.len(),
                need: min_core_anchors,
            });
        }

        // C-07 & H-02: Archive/prune resolved epoch fraud certs AND current-recovery offender/key
        // sets atomically on activation so MAX_STORED_FRAUD_CERTS is never exhausted AND subsequent
        // Glass-Break recoveries remain 100% consistent with `ValidatorRegistry` (while keeping
        // permanent bans in `self.proven_offenders`).
        self.fraud_certs.clear();
        self.active_recovery_offenders.clear();
        self.proven_offense_keys.clear();
        self.current_epoch = header.recovery_epoch;
        if header.recovery_epoch > self.max_observed_epoch {
            self.max_observed_epoch = header.recovery_epoch;
        }
        self.recovery_boundaries
            .push((header.parent_checkpoint_height, header.recovery_epoch));
        self.committees_by_epoch
            .insert(header.recovery_epoch, new_set.clone());
        self.active_committee = new_set;
        let rec_cp = header.to_subjective_checkpoint();
        // HIGH-10 & R15-CRIT-04: Record epoch-aware recovery parent anchor mapping
        // `recovery_header.header_hash()` to the pre-recovery parent `BlockHeader` (or canonical
        // empty genesis at height 0), `pre_recovery_parent_hash`, and `recovery_epoch`.
        let pre_parent_hdr = self
            .known_parent_headers
            .get(&header.parent_checkpoint_hash)
            .cloned()
            .or_else(|| {
                self.recovery_parent_anchors
                    .get(&header.parent_checkpoint_hash)
                    .and_then(|a| a.pre_recovery_parent_header.clone())
            });
        self.recovery_parent_anchors.insert(
            rec_cp.header_hash,
            RecoveryParentAnchorEntry {
                shard_id: header.shard_id,
                parent_checkpoint_height: header.parent_checkpoint_height,
                recovery_epoch: header.recovery_epoch,
                pre_recovery_parent_header: pre_parent_hdr,
                pre_recovery_parent_hash: Some(header.parent_checkpoint_hash),
            },
        );
        self.last_safe_checkpoint = rec_cp;
        self.state = GlassBreakState::Recovered {
            recovery_header: header.clone(),
            new_committee: plan.reconstituted_committee,
        };
        Ok(header)
    }

    /// Honest fork-choice rule (M-04): once in `Recovered` state, a competing branch MUST BOTH
    /// contain zero `self.proven_offenders` AND include a deduplicated `>= quorum` subset of the
    /// NEW `self.active_committee` before `ExistingBranch` is preferred; otherwise the verified
    /// fraud-backed `RecoveryGenesisHeader` (`RecoveryBranch`) wins unconditionally.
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
            let valid_new_committee_signers: BTreeSet<ValidatorId> = competing_branch_signers
                .iter()
                .copied()
                .filter(|vid| self.active_committee.contains(vid))
                .collect();
            let required_quorum =
                crate::safety_finality::bft_quorum_size(self.active_committee.len());
            if valid_new_committee_signers.len() < required_quorum {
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
            shard_id: 1,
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

        // 9 of 10 cartel validators double-sign; each produces a compact UniversalFraudCert!
        let mut total_burned_bond = 0u64;
        for vid in 0..9u64 {
            let eq = EquivocationProof {
                validator_id: vid,
                height: 101,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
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

        // Fork-choice (M-04): even if the 90% cartel mined 1,000,000 blocks ahead, honest nodes
        // strictly pick the fraud-backed RecoveryBranch; AND a competing branch lacking a quorum
        // of the NEW active_committee [9, 10, 11, 12] (even with zero proven offenders!) MUST
        // also lose to RecoveryBranch; only a >= quorum (3 of 4) clean NEW-committee branch wins!
        assert_eq!(
            shard1.choose_canonical_fork(&[0, 1, 2, 3, 4, 5, 6, 7, 8], 1_000_000),
            ForkChoiceWinner::RecoveryBranch
        );
        assert_eq!(
            shard1.choose_canonical_fork(&[9, 99, 100], 1_000_000),
            ForkChoiceWinner::RecoveryBranch,
            "M-04: unslashed non-quorum old-committee branch MUST NOT beat RecoveryBranch"
        );
        assert_eq!(
            shard1.choose_canonical_fork(&[9, 10, 11], 105),
            ForkChoiceWinner::ExistingBranch,
            "M-04: clean >= quorum of NEW active_committee may win ExistingBranch"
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

    #[test]
    fn test_h24_historical_offender_freeze_and_incremental_diversity_reconstitution() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..8u64 {
            if vid < 4 {
                tok.register_genesis_validator(vid).unwrap();
            }
            let mut seed = [0u8; 32];
            seed[0] = (vid + 70) as u8;
            let k = HashOtsValidatorKey::from_seed(vid, seed);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        let safe_cp = SubjectiveCheckpoint {
            height: 50,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        // Coordinator is at current_epoch = 10; historical equivocation happened at epoch 3 (< 10)!
        let mut coord = GlassBreakCoordinator::new(
            0,
            10,
            vec![0, 1, 2, 3],
            safe_cp,
            QuorumDiversityPolicy::default(),
        )
        .unwrap();

        let h_a = BlockHeader {
            shard_id: 0,
            height: 20,
            epoch: 3, // cert_epoch < current_epoch!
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
            timestamp_secs: 1_700_000_020,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0x99; 32];

        for vid in [0u64, 1u64] {
            let eq = EquivocationProof {
                validator_id: vid,
                height: 20,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[vid as usize].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a.clone(),
                sig_b: keys[vid as usize].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b.clone(),
            };
            let cert = UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap();
            coord.ingest_fraud_cert(cert, &auth, &mut tok).unwrap();
        }
        // H-24(1): Historical certs for > f (2 of 4) active offenders MUST trigger Frozen!
        assert!(
            coord.is_frozen(),
            "H-24: historical fraud certs for > f active offenders must trigger safety freeze"
        );

        // H-24(2): Two honest Linux survivors (V2, V3) plus 3 diverse Outer Pool candidates (V4, V5, V6):
        // incremental diversity caps from candidate 0 MUST pick 1 Linux survivor + V4 + V5 + V6 = 4 seats
        // instead of greedily packing both Linux survivors and failing at slot 3!
        let linux_p2 = diverse_profile(0);
        let mut linux_p3 = diverse_profile(0);
        linux_p3.asn = 65_099;
        let candidates = vec![
            RecoveryCandidate {
                validator_id: 2,
                was_honest_core_survivor: true,
                verified_pop_epochs: 5,
                diversity: linux_p2,
            },
            RecoveryCandidate {
                validator_id: 3,
                was_honest_core_survivor: true,
                verified_pop_epochs: 5,
                diversity: linux_p3,
            },
            RecoveryCandidate {
                validator_id: 4,
                was_honest_core_survivor: false,
                verified_pop_epochs: 3,
                diversity: diverse_profile(1),
            },
            RecoveryCandidate {
                validator_id: 5,
                was_honest_core_survivor: false,
                verified_pop_epochs: 3,
                diversity: diverse_profile(2),
            },
            RecoveryCandidate {
                validator_id: 6,
                was_honest_core_survivor: false,
                verified_pop_epochs: 3,
                diversity: diverse_profile(3),
            },
        ];
        let plan = coord.propose_reconstitution(&candidates, 4).unwrap();
        assert_eq!(plan.reconstituted_committee.len(), 4);
    }

    #[test]
    fn test_h22_offender_proven_during_reconstituting_blocks_activate_recovery_and_m20_shard_check() {
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for id in 0..7u64 {
            let k = HashOtsValidatorKey::from_seed(id, [id as u8 + 70; 32]);
            auth.register_public_key(k.public_key());
            keys.push(k);
            if id < 4 {
                tok.register_genesis_validator(id).unwrap();
            }
        }

        let safe_cp = SubjectiveCheckpoint {
            height: 10,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut coord = GlassBreakCoordinator::new(
            0,
            5,
            vec![0, 1, 2, 3],
            safe_cp,
            QuorumDiversityPolicy::default(),
        )
        .unwrap();

        // M-20: Cross-shard parent header MUST be rejected by record_known_parent_header.
        let wrong_shard_parent = BlockHeader {
            shard_id: 7,
            height: 10,
            epoch: 5,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x10; 32],
            state_root: [0x20; 32],
            validator_set_root: [0x30; 32],
            nullifier_root: [0x40; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_010,
        };
        assert!(
            coord.record_known_parent_header(wrong_shard_parent).is_err(),
            "M-20: cross-shard parent header MUST be rejected"
        );

        // Freeze shard by proving V0 and V1 equivocated.
        let h_a = BlockHeader {
            shard_id: 0,
            height: 11,
            epoch: 5,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x11; 32],
            state_root: [0x11; 32],
            validator_set_root: [0x01; 32],
            nullifier_root: [0x02; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_011,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0x99; 32];
        for vid in [0u64, 1u64] {
            let eq = EquivocationProof {
                validator_id: vid,
                height: 11,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[vid as usize].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a.clone(),
                sig_b: keys[vid as usize].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b.clone(),
            };
            let cert = UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap();
            coord.ingest_fraud_cert(cert, &auth, &mut tok).unwrap();
        }
        assert!(coord.is_frozen());

        // Propose reconstitution with {3, 4, 5, 6}.
        let candidates = vec![
            RecoveryCandidate {
                validator_id: 3,
                was_honest_core_survivor: true,
                verified_pop_epochs: 5,
                diversity: diverse_profile(0),
            },
            RecoveryCandidate {
                validator_id: 4,
                was_honest_core_survivor: false,
                verified_pop_epochs: 4,
                diversity: diverse_profile(1),
            },
            RecoveryCandidate {
                validator_id: 5,
                was_honest_core_survivor: false,
                verified_pop_epochs: 4,
                diversity: diverse_profile(2),
            },
            RecoveryCandidate {
                validator_id: 6,
                was_honest_core_survivor: false,
                verified_pop_epochs: 4,
                diversity: diverse_profile(3),
            },
        ];
        let plan = coord.propose_reconstitution(&candidates, 4).unwrap();
        assert_eq!(plan.reconstituted_committee, vec![3, 4, 5, 6]);

        // Build valid RecoveryGenesisHeader signed by {4, 5, 6} (3-of-4).
        let mut rec_hdr = plan.build_genesis_header();
        let rec_msg = rec_hdr.sign_bytes();
        rec_hdr.signatures = [4usize, 5, 6]
            .iter()
            .map(|&i| keys[i].sign_message(&rec_msg))
            .collect();

        // While Reconstituting, fraud cert arrives proving planned member V3 equivocated!
        let eq3 = EquivocationProof {
            validator_id: 3,
            height: 11,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[3].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_a.clone(),
            sig_b: keys[3].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_b.clone(),
        };
        let cert3 = UniversalFraudCert::from_verified_equivocation(0, &eq3, &auth).unwrap();
        coord.ingest_fraud_cert(cert3, &auth, &mut tok).unwrap();

        // H-22: Coordinator MUST have reverted from Reconstituting -> Frozen and MUST reject activate_recovery!
        assert!(matches!(coord.state(), GlassBreakState::Frozen { .. }));
        assert!(
            coord.activate_recovery(rec_hdr.clone(), &auth).is_err(),
            "H-22: activate_recovery MUST reject plan containing slashed offender V3"
        );

        // Even if state were directly Reconstituting with V3 in proven_offenders, activate_recovery still fails closed!
        coord.state = GlassBreakState::Reconstituting { plan };
        assert!(
            coord.activate_recovery(rec_hdr, &auth).is_err(),
            "H-22: activate_recovery defense-in-depth MUST reject any plan containing proven_offenders"
        );
    }

    #[test]
    fn test_c07_malleable_fraud_certs_cannot_exhaust_storage_or_split_bundle_root() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 180) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut tok = TokenomicsEngine::with_defaults();
        let bond = tok.config().required_bond;
        tok.mint_genesis_supply(bond * 10).unwrap();
        for vid in 0..4u64 {
            tok.register_validator(vid, bond).unwrap();
        }
        let cp = SubjectiveCheckpoint {
            height: 1,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut coord_a = GlassBreakCoordinator::new(
            0, 1, vec![0, 1, 2, 3], cp.clone(), QuorumDiversityPolicy::default(),
        ).unwrap();
        let mut coord_b = GlassBreakCoordinator::new(
            0, 1, vec![0, 1, 2, 3], cp, QuorumDiversityPolicy::default(),
        ).unwrap();

        // Build 1 valid domain-scoped SPB2 SpdzBlame cert for V1 (R12 H-04).
        let chain_id = 1u64;
        let ctx_hash = [0xAB; 32];
        let k_val = 0x12345u128;
        let s_val = 0x67890u128;
        let rho = [0x7Eu8; 16];
        let x_i = 42u128;
        let bad_tag = crate::field::add_mod(crate::field::add_mod(crate::field::mul_mod(k_val, x_i), s_val), 1);
        let tb = crate::state_validity::encode_verifiable_spdz_bdoz_blame_transcript(
            ctx_hash, 0, rho, k_val, s_val, x_i, bad_tag,
        );
        let blame = crate::spdz_mpc::BlameCertificate::new(
            9, Some(1), Some(0), crate::spdz_mpc::CheaterReason::PairwiseItMacMismatch, tb,
        );
        let scoped_msg = crate::state_validity::spdz_blame_culprit_sign_bytes_scoped(
            chain_id,
            0,
            1,
            &ctx_hash,
            9,
            1,
            &blame.transcript_bytes,
        )
        .unwrap();
        let pre_open_sig = keys[1].sign_message(&scoped_msg);
        let mut bdoz_commits = crate::state_validity::BdozKeyCommitmentMap::new();
        bdoz_commits.insert(
            (9, 0, 1),
            crate::state_validity::compute_bdoz_key_commitment_scoped(
                chain_id, 0, 1, 9, 0, 1, k_val, s_val, &rho,
            ),
        );
        coord_a.register_bdoz_key_commitment(9, 0, 1, bdoz_commits[&(9, 0, 1)]);
        coord_b.register_bdoz_key_commitment(9, 0, 1, bdoz_commits[&(9, 0, 1)]);
        let base_cert = crate::protocol_bridge::bridge_spdz_blame_to_universal_cert(
            &blame, chain_id, 0, 1, &[0, 1, 2, 3], &pre_open_sig, &auth, Some(&bdoz_commits),
        ).unwrap();

        // Mutating digest_a, epoch, or shard_id must fail verify_with_context immediately (C-07 & R12 H-04)!
        let mut bad_da = base_cert.clone();
        bad_da.digest_a[0] ^= 0x01;
        let ctx = UniversalFraudVerifyContext {
            chain_id,
            bdoz_key_commitments: Some(&bdoz_commits),
            ..Default::default()
        };
        assert!(bad_da.verify_with_context(&auth, &ctx).is_err());

        let mut tok_b = tok.clone();
        coord_a.ingest_fraud_cert(base_cert.clone(), &auth, &mut tok).unwrap();
        for mut_ep in 2..12u64 {
            let mut mutated = base_cert.clone();
            mutated.epoch = mut_ep;
            assert!(
                coord_a.ingest_fraud_cert(mutated, &auth, &mut tok).is_err(),
                "R12 H-04: cross-epoch metadata mutation of SBD2 SPB2 cert MUST be rejected"
            );
        }
        assert_eq!(
            coord_a.fraud_cert_count(),
            1,
            "C-07: rejected mutated copies MUST NOT consume additional fraud_certs slots"
        );
        // Coord B ingests the identical scoped cert -> IDENTICAL canonical_offense_key!
        coord_b.ingest_fraud_cert(base_cert, &auth, &mut tok_b).unwrap();
        assert_eq!(
            coord_a.fraud_certs.keys().collect::<Vec<_>>(),
            coord_b.fraud_certs.keys().collect::<Vec<_>>(),
            "C-07: identical scoped certs must yield identical fraud_bundle_root keys"
        );
    }

    #[test]
    fn test_h23_reconstitution_target_size_7_does_not_deadlock_on_2_same_os_survivors() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..7u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 200) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut tok = TokenomicsEngine::with_defaults();
        let bond = tok.config().required_bond;
        tok.mint_genesis_supply(bond * 20).unwrap();
        for vid in 0..7u64 {
            tok.register_validator(vid, bond).unwrap();
        }
        let cp = SubjectiveCheckpoint {
            height: 5,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut coord = GlassBreakCoordinator::new(
            0, 1, (0..7u64).collect(), cp, QuorumDiversityPolicy::default(),
        ).unwrap();
        // Freeze 7-node shard by proving 3 (> f = 2) equivocators: V0, V1, V2.
        let h_a = BlockHeader {
            shard_id: 0,
            height: 6,
            epoch: 1,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x11; 32],
            state_root: [0x11; 32],
            validator_set_root: [0x01; 32],
            nullifier_root: [0x02; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_006,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0x99; 32];
        for vid in [0u64, 1, 2] {
            let eq = EquivocationProof {
                validator_id: vid,
                height: 6,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[vid as usize].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a.clone(),
                sig_b: keys[vid as usize].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b.clone(),
            };
            let cert = UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap();
            coord.ingest_fraud_cert(cert, &auth, &mut tok).unwrap();
        }
        assert!(coord.is_frozen());

        // Top 2 honest Core survivors share Linux/x86_64/rustc_llvm (valid for N=7 where max_faults=2!),
        // plus 5 diverse Outer Pool candidates -> MUST select all 7 without deadlocking at slot 3!
        let mut p_linux_2 = diverse_profile(0);
        p_linux_2.asn = 65_100;
        p_linux_2.geo_cell_id = 100;
        let mut p_bsd_2 = diverse_profile(1);
        p_bsd_2.asn = 65_101;
        p_bsd_2.geo_cell_id = 101;
        let mut p_openbsd_2 = diverse_profile(2);
        p_openbsd_2.asn = 65_102;
        p_openbsd_2.geo_cell_id = 102;
        let candidates = vec![
            RecoveryCandidate { validator_id: 3, was_honest_core_survivor: true, verified_pop_epochs: 5, diversity: diverse_profile(0) },
            RecoveryCandidate { validator_id: 4, was_honest_core_survivor: true, verified_pop_epochs: 5, diversity: p_linux_2 },
            RecoveryCandidate { validator_id: 5, was_honest_core_survivor: true, verified_pop_epochs: 5, diversity: diverse_profile(1) },
            RecoveryCandidate { validator_id: 6, was_honest_core_survivor: true, verified_pop_epochs: 5, diversity: diverse_profile(2) },
            RecoveryCandidate { validator_id: 10, was_honest_core_survivor: false, verified_pop_epochs: 2, diversity: diverse_profile(3) },
            RecoveryCandidate { validator_id: 11, was_honest_core_survivor: false, verified_pop_epochs: 2, diversity: p_bsd_2 },
            RecoveryCandidate { validator_id: 12, was_honest_core_survivor: false, verified_pop_epochs: 2, diversity: p_openbsd_2 },
        ];
        let plan = coord
            .propose_reconstitution(&candidates, 7)
            .expect("H-23: target_committee_size = 7 with 2 same-OS survivors MUST NOT deadlock");
        assert_eq!(plan.reconstituted_committee.len(), 7);
    }

    #[test]
    fn test_r9_h16_h20_canonical_bundle_root_and_beacon_seed() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..8u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 180) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        // H-16: Two honest nodes ingesting the EXACT same offending StateFraud block split differently
        // (Node A: one 3-signer cert [0,1,2]; Node B: three 1-signer certs [0], [1], [2])
        // MUST derive the EXACT same canonical fraud_bundle_root and recovery_seed!
        let mut eng = crate::state_validity::DeterministicStateEngine::<crate::protocol_bridge::Sha3StateHash256>::genesis();
        let alice = [0x11u8; 32];
        let r1 = crate::state_validity::epoch_reward(1);
        let mint1 = crate::state_validity::ValidatedTx {
            kind: crate::state_validity::TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: r1,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let pub_v = crate::protocol_bridge::UnifiedTxAuthVerifier::public_ots(1, 1);
        let hdr1 = eng.apply_block_verified_at_epoch(1, &[mint1], &pub_v).unwrap();
        let mut evil_sup = hdr1.supply;
        evil_sup.total_minted += r1;
        evil_sup.circulating_supply += r1;
        evil_sup.liquid_supply += r1;
        evil_sup.express_balances_sum += r1;
        evil_sup.minted_in_current_epoch += r1;
        let bad_val_hdr = crate::state_validity::BlockValidityHeader {
            height: 2,
            epoch: 1,
            prev_block_hash: hdr1.header_hash::<crate::protocol_bridge::Sha3StateHash256>(),
            state_root: hdr1.state_root,
            tx_root: hdr1.tx_root,
            nullifier_root: hdr1.nullifier_root,
            supply: evil_sup,
        };
        let state_fp = eng.audit_proposed_block(&bad_val_hdr, &[], &pub_v).unwrap_err();

        let cp = SubjectiveCheckpoint {
            height: 1,
            header_hash: hdr1.header_hash::<crate::protocol_bridge::Sha3StateHash256>(),
            state_root: hdr1.state_root,
            validator_set_root: [0x33; 32],
        };
        let mut tok_a = TokenomicsEngine::with_defaults();
        tok_a.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        let mut tok_b = TokenomicsEngine::with_defaults();
        tok_b.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for vid in 0..4u64 {
            tok_a.register_genesis_validator(vid).unwrap();
            tok_b.register_genesis_validator(vid).unwrap();
        }
        let mut coord_a = GlassBreakCoordinator::new(
            0, 1, vec![0, 1, 2, 3], cp.clone(), QuorumDiversityPolicy::default(),
        ).unwrap();
        let mut coord_b = GlassBreakCoordinator::new(
            0, 1, vec![0, 1, 2, 3], cp, QuorumDiversityPolicy::default(),
        ).unwrap();
        // H-20: Bind the same verified epoch beacon gamma on both nodes.
        coord_a.set_epoch_beacon_gamma(0xCAFE_BABE_1234_5678);
        coord_b.set_epoch_beacon_gamma(0xCAFE_BABE_1234_5678);

        let parent_hdr = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 1,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: hdr1.tx_root,
            state_root: crate::state_validity::bind_state_and_supply_root(
                &hdr1.state_root,
                &hdr1.supply,
            ),
            validator_set_root: [0x33; 32],
            nullifier_root: hdr1.nullifier_root,
            total_minted: hdr1.supply.total_minted,
            total_burned: hdr1.supply.total_burned,
            circulating_supply: hdr1.supply.circulating_supply,
            timestamp_secs: 1_700_000_001,
        };
        let bad_hdr = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 1,
            view: 0,
            proposer_id: 0,
            prev_header_hash: parent_hdr.header_hash(),
            tx_root: bad_val_hdr.tx_root,
            state_root: crate::state_validity::bind_state_and_supply_root(
                &bad_val_hdr.state_root,
                &bad_val_hdr.supply,
            ),
            validator_set_root: [0x33; 32],
            nullifier_root: bad_val_hdr.nullifier_root,
            total_minted: evil_sup.total_minted,
            total_burned: evil_sup.total_burned,
            circulating_supply: evil_sup.circulating_supply,
            timestamp_secs: 1_700_000_002,
        };
        let msg = bad_hdr.vote_sign_bytes(VotePhase::Commit);
        let sigs_all: Vec<_> = [0usize, 1, 2].iter().map(|&i| keys[i].sign_message(&msg)).collect();
        coord_a.record_known_parent_header(parent_hdr.clone()).unwrap();
        coord_b.record_known_parent_header(parent_hdr.clone()).unwrap();
        let comm_set: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();

        // Node A gets one combined StateFraud cert for [0, 1, 2].
        let combined_cert = crate::protocol_bridge::bridge_state_fraud_to_universal_cert(
            &state_fp,
            Some(&parent_hdr),
            &bad_hdr,
            VotePhase::Commit,
            1,
            &sigs_all,
            &auth,
            Some(&comm_set),
        ).unwrap();
        coord_a.ingest_fraud_cert(combined_cert, &auth, &mut tok_a).unwrap();

        // Node B gets three individual StateFraud certs [2], [1], [0] in reverse order!
        for i in [2usize, 1, 0] {
            let single_sig = vec![keys[i].sign_message(&msg)];
            let single_cert = crate::protocol_bridge::bridge_state_fraud_to_universal_cert(
                &state_fp,
                Some(&parent_hdr),
                &bad_hdr,
                VotePhase::Commit,
                1,
                &single_sig,
                &auth,
                Some(&comm_set),
            ).unwrap();
            coord_b.ingest_fraud_cert(single_cert, &auth, &mut tok_b).unwrap();
        }
        assert!(coord_a.is_frozen() && coord_b.is_frozen());

        let cands = vec![
            RecoveryCandidate { validator_id: 3, was_honest_core_survivor: true, verified_pop_epochs: 5, diversity: diverse_profile(0) },
            RecoveryCandidate { validator_id: 4, was_honest_core_survivor: false, verified_pop_epochs: 2, diversity: diverse_profile(1) },
            RecoveryCandidate { validator_id: 5, was_honest_core_survivor: false, verified_pop_epochs: 2, diversity: diverse_profile(2) },
            RecoveryCandidate { validator_id: 6, was_honest_core_survivor: false, verified_pop_epochs: 2, diversity: diverse_profile(3) },
        ];
        let mut coord_c = coord_b.clone();
        let plan_a = coord_a.propose_reconstitution(&cands, 4).unwrap();
        let plan_b = coord_b.propose_reconstitution(&cands, 4).unwrap();
        assert_eq!(
            plan_a.fraud_bundle_root, plan_b.fraud_bundle_root,
            "H-16: subset-split StateFraud certs MUST produce identical canonical fraud_bundle_root"
        );
        assert_eq!(
            plan_a.recovery_seed, plan_b.recovery_seed,
            "H-16/H-20: identical beacon + canonical fraud_bundle_root MUST produce identical recovery_seed"
        );

        // H-20: Changing epoch_beacon_gamma changes recovery_seed deterministically.
        coord_c.set_epoch_beacon_gamma(0xDEAD_BEEF);
        let plan_c = coord_c.propose_reconstitution(&cands, 4).unwrap();
        assert_ne!(plan_a.recovery_seed, plan_c.recovery_seed);
    }

    #[test]
    fn test_h13_cross_partition_cert_order_and_subset_converge_to_identical_recovery() {
        // H-13 regression: Colluding offenders {0, 1} commit TWO offenses:
        //   - Equiv(0)
        //   - StateFraud([0, 1]) (and StateFraud([1]))
        // Partition A ingests StateFraud([0, 1]) first, then Equiv(0).
        // Partition B ingests Equiv(0) first, then StateFraud([1]).
        // Even WITHOUT seeing identical cert sets, BOTH partitions MUST derive the exact same
        // `recovery_seed`, `reconstituted_committee`, and accept each other's `RecoveryGenesisHeader`!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for id in 0..8u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(id, [id as u8 + 50; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut tok_a = TokenomicsEngine::with_defaults();
        tok_a.mint_genesis_supply(500_000 * crate::tokenomics::VERN_PER_VRNM).unwrap();
        let mut tok_b = TokenomicsEngine::with_defaults();
        tok_b.mint_genesis_supply(500_000 * crate::tokenomics::VERN_PER_VRNM).unwrap();
        for id in 0..8u64 {
            tok_a.register_genesis_validator(id).unwrap();
            tok_b.register_genesis_validator(id).unwrap();
        }
        let cp = SubjectiveCheckpoint {
            height: 1,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut coord_a = GlassBreakCoordinator::new(
            0,
            1,
            vec![0, 1, 2, 3],
            cp.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        let mut coord_b = GlassBreakCoordinator::new(
            0,
            1,
            vec![0, 1, 2, 3],
            cp.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        coord_a.set_epoch_beacon_gamma(0xCAFE_BABE_1234_5678);
        coord_b.set_epoch_beacon_gamma(0xCAFE_BABE_1234_5678);

        // Build Equiv(0).
        let eq_a = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 1,
            view: 0,
            proposer_id: 0,
            prev_header_hash: cp.header_hash,
            tx_root: [0x01; 32],
            state_root: [0xA1; 32],
            validator_set_root: cp.validator_set_root,
            nullifier_root: [0x02; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 2,
        };
        let mut eq_b = eq_a.clone();
        eq_b.state_root = [0xB2; 32];
        let eq_proof_0 = EquivocationProof {
            validator_id: 0,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[0].sign_message(&eq_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: eq_a,
            sig_b: keys[0].sign_message(&eq_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: eq_b,
        };
        let equiv_0 = UniversalFraudCert::from_verified_equivocation(0, &eq_proof_0, &auth).unwrap();

        // Build StateFraud([0, 1]) and StateFraud([1]).
        let empty_root = crate::state_validity::compute_merkle_root::<
            crate::protocol_bridge::Sha3StateHash256,
        >(&[]);
        let prev_sup = crate::state_validity::SupplySnapshot::default();
        let prev_val = crate::state_validity::BlockValidityHeader {
            height: 0,
            epoch: 0,
            prev_block_hash: [0u8; 32],
            state_root: empty_root,
            tx_root: empty_root,
            nullifier_root: empty_root,
            supply: prev_sup,
        };
        let mut bad_sup = prev_sup;
        bad_sup.total_minted = crate::tokenomics::MAX_SUPPLY + 1;
        bad_sup.circulating_supply = bad_sup.total_minted;
        bad_sup.liquid_supply = bad_sup.total_minted;
        bad_sup.express_balances_sum = bad_sup.total_minted;
        let bad_val = crate::state_validity::BlockValidityHeader {
            height: 1,
            epoch: 1,
            prev_block_hash: prev_val.header_hash::<crate::protocol_bridge::Sha3StateHash256>(),
            state_root: empty_root,
            tx_root: empty_root,
            nullifier_root: empty_root,
            supply: bad_sup,
        };
        let state_fp = crate::state_validity::StateFraudProof {
            offending_height: 1,
            offending_block_hash: bad_val.header_hash::<crate::protocol_bridge::Sha3StateHash256>(),
            prev_header: prev_val,
            bad_header: bad_val,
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
        let parent_hdr = BlockHeader {
            shard_id: 0,
            height: 0,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: crate::safety_finality::GENESIS_HEADER_HASH,
            tx_root: empty_root,
            state_root: crate::state_validity::bind_state_and_supply_root(&empty_root, &prev_sup),
            validator_set_root: [0u8; 32],
            nullifier_root: empty_root,
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 0,
        };
        let bad_hdr = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 1,
            view: 0,
            proposer_id: 0,
            prev_header_hash: parent_hdr.header_hash(),
            tx_root: empty_root,
            state_root: crate::state_validity::bind_state_and_supply_root(&empty_root, &bad_sup),
            validator_set_root: [0u8; 32],
            nullifier_root: empty_root,
            total_minted: bad_sup.total_minted,
            total_burned: 0,
            circulating_supply: bad_sup.circulating_supply,
            timestamp_secs: 1,
        };
        let msg = bad_hdr.vote_sign_bytes(VotePhase::Commit);
        let comm_set: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();
        let sf_01 = crate::protocol_bridge::bridge_state_fraud_to_universal_cert(
            &state_fp,
            Some(&parent_hdr),
            &bad_hdr,
            VotePhase::Commit,
            1,
            &[keys[0].sign_message(&msg), keys[1].sign_message(&msg)],
            &auth,
            Some(&comm_set),
        )
        .unwrap();
        let sf_1 = crate::protocol_bridge::bridge_state_fraud_to_universal_cert(
            &state_fp,
            Some(&parent_hdr),
            &bad_hdr,
            VotePhase::Commit,
            1,
            &[keys[1].sign_message(&msg)],
            &auth,
            Some(&comm_set),
        )
        .unwrap();

        // Partition A: StateFraud([0, 1]) only. Partition B: Equiv(0) then StateFraud([1]).
        coord_a.record_known_parent_header(parent_hdr.clone()).unwrap();
        coord_b.record_known_parent_header(parent_hdr).unwrap();
        coord_a.ingest_fraud_cert(sf_01.clone(), &auth, &mut tok_a).unwrap();
        coord_b.ingest_fraud_cert(equiv_0.clone(), &auth, &mut tok_b).unwrap();
        coord_b.ingest_fraud_cert(sf_1, &auth, &mut tok_b).unwrap();
        assert!(coord_a.is_frozen() && coord_b.is_frozen());

        // Cross-gossip order independence check: cloning A+equiv_0 vs B+sf_01 yields identical fraud_bundle_root!
        let mut cross_a = coord_a.clone();
        let mut cross_tok_a = tok_a.clone();
        cross_a.ingest_fraud_cert(equiv_0, &auth, &mut cross_tok_a).unwrap();
        let mut cross_b = coord_b.clone();
        let mut cross_tok_b = tok_b.clone();
        cross_b.ingest_fraud_cert(sf_01, &auth, &mut cross_tok_b).unwrap();

        let cands = vec![
            RecoveryCandidate { validator_id: 2, was_honest_core_survivor: true, verified_pop_epochs: 5, diversity: diverse_profile(0) },
            RecoveryCandidate { validator_id: 3, was_honest_core_survivor: true, verified_pop_epochs: 5, diversity: diverse_profile(1) },
            RecoveryCandidate { validator_id: 4, was_honest_core_survivor: false, verified_pop_epochs: 2, diversity: diverse_profile(2) },
            RecoveryCandidate { validator_id: 5, was_honest_core_survivor: false, verified_pop_epochs: 2, diversity: diverse_profile(3) },
        ];
        let plan_cross_a = cross_a.propose_reconstitution(&cands, 4).unwrap();
        let plan_cross_b = cross_b.propose_reconstitution(&cands, 4).unwrap();
        assert_eq!(
            plan_cross_a.fraud_bundle_root, plan_cross_b.fraud_bundle_root,
            "H-13: cross-gossiped certs in opposite orders MUST converge to identical fraud_bundle_root"
        );

        // Even BEFORE cross-gossip (strictly different cert sets proving the same offenders [0, 1]),
        // Partition A and Partition B MUST produce identical recovery_seed & committee and accept
        // each other's RecoveryGenesisHeader!
        let plan_a = coord_a.propose_reconstitution(&cands, 4).unwrap();
        let plan_b = coord_b.propose_reconstitution(&cands, 4).unwrap();
        assert_eq!(plan_a.recovery_seed, plan_b.recovery_seed);
        assert_eq!(plan_a.reconstituted_committee, plan_b.reconstituted_committee);

        let mut hdr_a = plan_a.build_genesis_header();
        let rmsg = hdr_a.sign_bytes();
        for &vid in &plan_a.reconstituted_committee {
            hdr_a.signatures.push(keys[vid as usize].sign_message(&rmsg));
        }
        coord_b
            .activate_recovery(hdr_a, &auth)
            .expect("H-13: Partition B MUST accept Partition A's RecoveryGenesisHeader");
    }

    #[test]
    fn test_r11_c03_h02_h04_m05_l03_glass_break_adversarial_regressions() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for i in 0..16u64 {
            let mut seed = [0u8; 32];
            seed[0..8].copy_from_slice(&i.to_le_bytes());
            seed[8] = 0xD1;
            let k = HashOtsValidatorKey::from_seed_with_height(i, seed, 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        // Outsider key (validator_id = 99, never registered in active committee or tokenomics -> bond == 0).
        let mut out_seed = [0u8; 32];
        out_seed[0] = 99;
        out_seed[8] = 0xE2;
        let out_key = HashOtsValidatorKey::from_seed_with_height(99, out_seed, 4);
        auth.register_public_key(out_key.public_key());

        let make_equiv_cert = |vid: u64, key: &HashOtsValidatorKey, shard: u16, epoch: u64, h: u64| {
            let mut ha = BlockHeader {
                shard_id: shard,
                height: h,
                epoch,
                view: 0,
                proposer_id: vid,
                prev_header_hash: [0x11; 32],
                tx_root: [0xA1; 32],
                state_root: [0xB1; 32],
                validator_set_root: [0xC1; 32],
                nullifier_root: [0xD1; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: h,
            };
            let mut hb = ha.clone();
            hb.state_root = [0xEE; 32];
            ha.tx_root = [0xAA; 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height: h,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: key.sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: key.sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            UniversalFraudCert::from_verified_equivocation(shard, &eq, &auth).unwrap()
        };

        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(5_000_000 * VERN_PER_VRNM).unwrap();
        for i in 0..12u64 {
            tok.register_genesis_validator(i).unwrap();
        }

        let cp = SubjectiveCheckpoint {
            height: 0,
            header_hash: crate::safety_finality::GENESIS_HEADER_HASH,
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };

        // H-04: Configure coordinator with CoreBondPolicy (default outer_pool_probation_epochs = 30).
        let bond_policy = crate::dynamic_quorum::CoreBondPolicy::default();
        assert_eq!(bond_policy.outer_pool_probation_epochs, 30);
        let mut coord = GlassBreakCoordinator::new_with_bond_policy(
            0,
            0,
            vec![0, 1, 2, 3],
            cp.clone(),
            QuorumDiversityPolicy::default(),
            &bond_policy,
        )
        .unwrap();
        assert_eq!(coord.min_recovery_pop_epochs(), 30);

        // C-03: Ingesting zero-bond non-committee outsider equivocation MUST be a complete no-op
        // (never mutates proven_offenders, never skews recovery_seed or bricks ValidatorRegistry)!
        let out_cert = make_equiv_cert(99, &out_key, 0, 0, 1);
        let (slashed_out, frozen_out) = coord.ingest_fraud_cert(out_cert, &auth, &mut tok).unwrap();
        assert_eq!(slashed_out, 0);
        assert!(!frozen_out);
        assert!(
            !coord.proven_offenders().contains(&99),
            "C-03: zero-bond outsider MUST NOT enter proven_offenders"
        );
        assert_eq!(coord.fraud_cert_count(), 0);

        // Recovery #1: Active cartel {0, 1} equivocate -> freeze!
        let c0 = make_equiv_cert(0, &keys[0], 0, 0, 1);
        let c1 = make_equiv_cert(1, &keys[1], 0, 0, 1);
        coord.ingest_fraud_cert(c0, &auth, &mut tok).unwrap();
        let (_, froze1) = coord.ingest_fraud_cert(c1, &auth, &mut tok).unwrap();
        assert!(froze1);

        // H-04: Outer pool candidates with only 5 PoP epochs (< 30) MUST be excluded; only >= 30 selected!
        let cands_r1 = vec![
            RecoveryCandidate { validator_id: 2, was_honest_core_survivor: true, verified_pop_epochs: 0, diversity: diverse_profile(0) },
            RecoveryCandidate { validator_id: 3, was_honest_core_survivor: true, verified_pop_epochs: 0, diversity: diverse_profile(1) },
            RecoveryCandidate { validator_id: 4, was_honest_core_survivor: false, verified_pop_epochs: 5, diversity: diverse_profile(2) },
            RecoveryCandidate { validator_id: 5, was_honest_core_survivor: false, verified_pop_epochs: 29, diversity: diverse_profile(3) },
            RecoveryCandidate { validator_id: 6, was_honest_core_survivor: false, verified_pop_epochs: 30, diversity: diverse_profile(2) },
            RecoveryCandidate { validator_id: 7, was_honest_core_survivor: false, verified_pop_epochs: 35, diversity: diverse_profile(3) },
        ];
        let plan1 = coord.propose_reconstitution(&cands_r1, 4).unwrap();
        assert_eq!(plan1.slashed_offenders, vec![0, 1]);
        assert!(
            !plan1.reconstituted_committee.contains(&4) && !plan1.reconstituted_committee.contains(&5),
            "H-04: Outer Pool candidates with < 30 PoP epochs MUST NOT be selected"
        );
        assert_eq!(plan1.reconstituted_committee, vec![2, 3, 6, 7]);
        // Verify fraud_bundle_root matches stored_fraud_certs() 1-to-1!
        let stored_keys1: BTreeSet<Digest32> = coord
            .stored_fraud_certs()
            .iter()
            .flat_map(UniversalFraudCert::canonical_offender_offense_keys)
            .collect();
        assert_eq!(plan1.fraud_bundle_root, compute_fraud_bundle_root(&stored_keys1));

        let mut hdr1 = plan1.build_genesis_header();
        let m1 = hdr1.sign_bytes();
        for &vid in &plan1.reconstituted_committee {
            hdr1.signatures.push(keys[vid as usize].sign_message(&m1));
        }
        coord.activate_recovery(hdr1, &auth).unwrap();
        assert_eq!(coord.fraud_cert_count(), 0);

        // H-02: Second freeze & Recovery #2 on the SAME shard! Cartel {2, 3} equivocate in epoch 1.
        let c2 = make_equiv_cert(2, &keys[2], 0, 1, 2);
        let c3 = make_equiv_cert(3, &keys[3], 0, 1, 2);
        coord.ingest_fraud_cert(c2, &auth, &mut tok).unwrap();
        let (_, froze2) = coord.ingest_fraud_cert(c3, &auth, &mut tok).unwrap();
        assert!(froze2, "H-02: second cartel freeze from Recovered MUST succeed");

        let cands_r2 = vec![
            RecoveryCandidate { validator_id: 0, was_honest_core_survivor: false, verified_pop_epochs: 100, diversity: diverse_profile(0) }, // historically banned!
            RecoveryCandidate { validator_id: 6, was_honest_core_survivor: true, verified_pop_epochs: 30, diversity: diverse_profile(2) },
            RecoveryCandidate { validator_id: 7, was_honest_core_survivor: true, verified_pop_epochs: 35, diversity: diverse_profile(3) },
            RecoveryCandidate { validator_id: 8, was_honest_core_survivor: false, verified_pop_epochs: 30, diversity: diverse_profile(0) },
            RecoveryCandidate { validator_id: 9, was_honest_core_survivor: false, verified_pop_epochs: 30, diversity: diverse_profile(1) },
        ];
        let plan2 = coord.propose_reconstitution(&cands_r2, 4).unwrap();
        assert_eq!(
            plan2.slashed_offenders,
            vec![2, 3],
            "H-02: second recovery plan.slashed_offenders MUST contain ONLY active-recovery offenders [2, 3]"
        );
        assert!(
            !plan2.reconstituted_committee.contains(&0),
            "H-02: historically banned offender 0 MUST stay permanently excluded"
        );
        assert_eq!(plan2.reconstituted_committee, vec![6, 7, 8, 9]);
        let stored_keys2: BTreeSet<Digest32> = coord
            .stored_fraud_certs()
            .iter()
            .flat_map(UniversalFraudCert::canonical_offender_offense_keys)
            .collect();
        assert_eq!(
            plan2.fraud_bundle_root,
            compute_fraud_bundle_root(&stored_keys2),
            "H-02: second recovery fraud_bundle_root MUST match active-recovery stored_fraud_certs()"
        );
        let mut hdr2 = plan2.build_genesis_header();
        let m2 = hdr2.sign_bytes();
        for &vid in &plan2.reconstituted_committee {
            hdr2.signatures.push(keys[vid as usize].sign_message(&m2));
        }
        coord.activate_recovery(hdr2, &auth).unwrap();

        // M-05: Domain-scoped SPB2 SNOC proof binds (chain_id, shard_id, epoch) and legacy SPBQ
        // rejects SNOC unconditionally!
        let ctx_hash = [0x44; 32];
        let snoc_tb = crate::state_validity::encode_verifiable_spdz_noncanon_blame_transcript(
            ctx_hash,
            crate::field::PRIME_P + 7,
        );
        let snoc_blame = crate::spdz_mpc::BlameCertificate::new(
            55,
            Some(1),
            Some(0),
            crate::spdz_mpc::CheaterReason::NonCanonicalElement,
            snoc_tb,
        );
        let scoped_msg = crate::state_validity::spdz_blame_culprit_sign_bytes_scoped(
            777,
            2,
            9,
            &ctx_hash,
            55,
            10,
            &snoc_blame.transcript_bytes,
        )
        .unwrap();
        let scoped_sig = keys[10].sign_message(&scoped_msg);
        let spb2_cert = UniversalFraudCert::from_scoped_spdz_blame(
            &snoc_blame,
            777,
            2,
            9,
            10,
            &scoped_sig,
            &auth,
            None,
        )
        .unwrap();
        let ok_ctx = UniversalFraudVerifyContext {
            chain_id: 777,
            ..Default::default()
        };
        assert!(spb2_cert.verify_with_context(&auth, &ok_ctx).is_ok());
        // Cross-chain replay fails!
        let wrong_chain_ctx = UniversalFraudVerifyContext {
            chain_id: 778,
            ..Default::default()
        };
        assert!(spb2_cert.verify_with_context(&auth, &wrong_chain_ctx).is_err());
        // Cross-shard replay fails!
        let mut wrong_shard = spb2_cert.clone();
        wrong_shard.shard_id = 3;
        assert!(wrong_shard.verify_with_context(&auth, &ok_ctx).is_err());
        // Cross-epoch replay fails!
        let mut wrong_epoch = spb2_cert;
        wrong_epoch.epoch = 10;
        assert!(wrong_epoch.verify_with_context(&auth, &ok_ctx).is_err());

        // Legacy SPBQ carrying SNOC MUST be rejected unconditionally!
        let legacy_msg = crate::state_validity::spdz_blame_culprit_sign_bytes(
            &ctx_hash,
            55,
            10,
            &snoc_blame.transcript_bytes,
        )
        .unwrap();
        let legacy_sig = keys[10].sign_message(&legacy_msg);
        let legacy_ev = encode_authenticated_evidence(
            b"SPBQ",
            &10u64.to_le_bytes(),
            &snoc_blame.to_compact_fraud_bytes(),
            &[legacy_sig],
        )
        .unwrap();
        let legacy_snoc = UniversalFraudCert::new(
            UniversalFraudKind::SpdzBlame,
            2,
            9,
            55,
            vec![10],
            ctx_hash,
            domain_digest_256(b"VRNM_SPDZ_BLAME_V4", &[&legacy_ev]),
            legacy_ev,
        )
        .unwrap();
        assert!(
            legacy_snoc.verify_with_context(&auth, &ok_ctx).is_err(),
            "M-05: unscoped legacy SPBQ carrying SNOC MUST be rejected"
        );

        // L-03: Mutating digest_a on ChannelDispute MUST fail verify_with_context!
        let ots_hdr = crate::ots_session::SessionDelegationHeader::new(
            1,
            0,
            1,
            50,
            1_000_000,
            10_000,
            crate::ots_session::SessionLane::ItStreamChannel,
            crate::address::VernamAddress::from_bytes([0x10u8; 32]),
            [0x20u8; 32],
        )
        .unwrap();
        let agent_hdr: crate::agent_capability::SessionDelegationHeader = (&ots_hdr).into();
        let mut ch = crate::it_stream_channel::ItStreamChannel::open(
            42,
            agent_hdr,
            5,
            [0x20u8; 32],
            [0x10u8; 32],
            500_000,
            100_000,
            64,
        )
        .unwrap();
        let t1 = ch.emit_tick(5, 1, 100).unwrap();
        ch.accept_tick(5, t1).unwrap();
        let t2 = ch.emit_tick(5, 2, 500).unwrap();
        ch.accept_tick(5, t2).unwrap();
        let close_claim = ch.initiate_unilateral_close(5, t1, 1).unwrap();
        let (disp_proof, _) = ch.contest_stale_close(close_claim).unwrap();
        let anchor = ChannelAnchorRecord {
            channel_id: disp_proof.channel_id,
            counterparty_id: 10,
            expected_r: disp_proof.revealed_r,
            payer_hash_anchor: disp_proof.payer_hash_anchor,
        };
        let ch_cert = crate::protocol_bridge::bridge_channel_dispute_self_authenticated(
            &disp_proof,
            &anchor,
            0,
            1,
        )
        .unwrap();
        let mut anchors = BTreeMap::new();
        anchors.insert(anchor.channel_id, anchor);
        let ch_ctx = UniversalFraudVerifyContext {
            channel_anchors: Some(&anchors),
            ..Default::default()
        };
        assert!(ch_cert.verify_with_context(&auth, &ch_ctx).is_ok());
        let mut mutated_ch = ch_cert;
        mutated_ch.digest_a[0] ^= 0xFF;
        assert!(
            mutated_ch.verify_with_context(&auth, &ch_ctx).is_err(),
            "L-03: mutating ChannelDispute digest_a MUST be rejected"
        );
    }

    #[test]
    fn test_r12_c04_h01_h02_h03_h04_glass_break_adversarial_regressions() {
        use crate::ots_sig::OtsSecretSeed;
        use crate::ots_wal::OtsKeystoreWal;
        use crate::protocol_bridge::WotsConsensusAuthVerifier;
        use crate::tokenomics::DEFAULT_REQUIRED_BOND;

        // 1. R12 H-01: Secondary cert from already-slashed offender during Reconstituting MUST NOT
        //    mutate fraud_certs or stall recovery; newly slashed bonded validator MUST revert
        //    Reconstituting -> Frozen so propose_reconstitution() can re-run cleanly!
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..14u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 130) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for vid in 0..14u64 {
            tok.register_validator(vid, DEFAULT_REQUIRED_BOND).unwrap();
        }
        let cp = SubjectiveCheckpoint {
            height: 10,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut coord = GlassBreakCoordinator::new(
            0,
            1,
            vec![0, 1, 2, 3],
            cp.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        let make_eq_cert = |vid: u64, height: u64, salt: u8, keys: &[HashOtsValidatorKey], auth: &ValidatorAuthRegistry| {
            let h_a = BlockHeader {
                shard_id: 0,
                height,
                epoch: 1,
                view: 0,
                proposer_id: vid,
                prev_header_hash: [0x11; 32],
                tx_root: [salt; 32],
                state_root: [0x22; 32],
                validator_set_root: [0x33; 32],
                nullifier_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 100 + height,
            };
            let mut h_b = h_a.clone();
            h_b.tx_root = [salt.wrapping_add(1); 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[vid as usize].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a,
                sig_b: keys[vid as usize].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b,
            };
            UniversalFraudCert::from_verified_equivocation(0, &eq, auth).unwrap()
        };

        // Slash {0, 1} (> f = 1) -> Frozen.
        coord.ingest_fraud_cert(make_eq_cert(0, 11, 0xA0, &keys, &auth), &auth, &mut tok).unwrap();
        coord.ingest_fraud_cert(make_eq_cert(1, 11, 0xB0, &keys, &auth), &auth, &mut tok).unwrap();
        assert!(coord.is_frozen());
        let candidates: Vec<_> = (2..8u64)
            .map(|vid| RecoveryCandidate {
                validator_id: vid,
                diversity: QuorumDiversityProfile {
                    os_family: (vid % 4) as u8,
                    cpu_isa: (vid % 4) as u8,
                    compiler_lineage: (vid % 4) as u8,
                    asn: 64_500 + vid as u32,
                    geo_cell_id: vid as u16,
                },
                verified_pop_epochs: 3,
                was_honest_core_survivor: vid <= 3,
            })
            .collect();
        let plan = coord.propose_reconstitution(&candidates, 4).unwrap();
        let certs_before = coord.fraud_cert_count();

        // H-01 (a): Already-slashed offender 0 broadcasts a secondary equivocation cert during
        // Reconstituting -> MUST be ignored as no-op (fraud_certs unchanged, stays Reconstituting)!
        let sec_cert = make_eq_cert(0, 12, 0xC0, &keys, &auth);
        let (slashed_sec, _) = coord.ingest_fraud_cert(sec_cert, &auth, &mut tok).unwrap();
        assert_eq!(slashed_sec, 0);
        assert_eq!(
            coord.fraud_cert_count(),
            certs_before,
            "R12 H-01: secondary cert from already-slashed offender MUST NOT mutate fraud_certs during Reconstituting"
        );
        assert!(matches!(coord.state(), GlassBreakState::Reconstituting { .. }));

        // C-05 Path B: A bonded non-committee, non-reconstituted outsider (vid = 12) self-equivocating
        // during Reconstituting MUST have its bond slashed and be permanently banned, MUST NOT enter
        // active_recovery_offenders/fraud_certs, and MUST NOT revert Reconstituting -> Frozen!
        assert!(!plan.reconstituted_committee.contains(&12));
        let mut coord_outsider = coord.clone();
        let mut tok_outsider = tok.clone();
        let outsider_cert = make_eq_cert(12, 13, 0xD0, &keys, &auth);
        let (slashed_out, _) = coord_outsider
            .ingest_fraud_cert(outsider_cert, &auth, &mut tok_outsider)
            .unwrap();
        assert!(slashed_out > 0);
        assert!(coord_outsider.proven_offenders().contains(&12));
        assert_eq!(coord_outsider.fraud_cert_count(), certs_before);
        assert!(
            matches!(coord_outsider.state(), GlassBreakState::Reconstituting { .. }),
            "C-05: non-committee non-reconstituted outsider MUST NOT revert Reconstituting -> Frozen"
        );

        // R12 H-01 (b): A newly slashed active-committee member (vid = 2) during Reconstituting
        // MUST revert Reconstituting -> Frozen so propose_reconstitution() can re-run cleanly!
        let mut coord_revert = coord.clone();
        let mut tok_revert = tok.clone();
        let active_new_cert = make_eq_cert(2, 13, 0xD4, &keys, &auth);
        let (slashed_act, _) = coord_revert
            .ingest_fraud_cert(active_new_cert, &auth, &mut tok_revert)
            .unwrap();
        assert!(slashed_act > 0);
        assert!(
            matches!(coord_revert.state(), GlassBreakState::Frozen { .. }),
            "R12 H-01: newly slashed active committee member during Reconstituting MUST revert Reconstituting -> Frozen"
        );
        let _reproposed = coord_revert
            .propose_reconstitution(&candidates, 4)
            .expect("R12 H-01: propose_reconstitution must succeed after reverting to Frozen");

        // 2. R12 C-04: Silent-cartel N = 7 ({1..=7}) where {1,2,3} equivocate, {4,5,6} stay silent,
        //    {7} is lone honest Core survivor, and {8..=13} are honest Outer Pool candidates.
        let mut tok7 = TokenomicsEngine::with_defaults();
        tok7.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for vid in 1..=13u64 {
            tok7.register_validator(vid, DEFAULT_REQUIRED_BOND).unwrap();
        }
        let mut coord7 = GlassBreakCoordinator::new(
            0,
            1,
            (1..=7u64).collect(),
            cp.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        for &evil in &[1u64, 2, 3] {
            coord7
                .ingest_fraud_cert(make_eq_cert(evil, 11, (0x10 + evil) as u8, &keys, &auth), &auth, &mut tok7)
                .unwrap();
        }
        assert!(coord7.is_frozen());
        let cand7: Vec<_> = (4..=13u64)
            .map(|vid| RecoveryCandidate {
                validator_id: vid,
                diversity: QuorumDiversityProfile {
                    os_family: (vid % 4) as u8,
                    cpu_isa: (vid % 4) as u8,
                    compiler_lineage: (vid % 4) as u8,
                    asn: 64_600 + vid as u32,
                    geo_cell_id: vid as u16,
                },
                verified_pop_epochs: 3,
                was_honest_core_survivor: vid <= 7,
            })
            .collect();
        let plan7 = coord7.propose_reconstitution(&cand7, 10).unwrap();
        assert_eq!(plan7.reconstituted_committee.len(), 10);

        // Zero surviving Core signatures (even if all 6 Outer Pool signers signed, or test with
        // smaller subset) -> MUST fail! And with 1 surviving Core sig ({7}) + {8..=13} = 7 >= quorum(10)=7 -> SUCCEEDS!
        let mut hdr7 = plan7.build_genesis_header();
        let msg7 = hdr7.sign_bytes();
        for &vid in &[7u64, 8, 9, 10, 11, 12, 13] {
            hdr7.signatures.push(keys[vid as usize].sign_message(&msg7));
        }
        coord7
            .activate_recovery(hdr7, &auth)
            .expect("R12 C-04: 1 honest surviving Core + 6 Outer Pool MUST activate recovery");

        // 3. R12 H-03: Hybrid-Dual WotsConsensusAuthVerifier (require_hybrid_dual = true, ZERO local
        //    IT shares) MUST still activate RecoveryGenesisHeader via verify_validator_vote_non_repudiable!
        let tmp = std::env::temp_dir().join("vernam_r12_h03_gb");
        let _ = std::fs::remove_dir_all(&tmp);
        let mut wots_auth = WotsConsensusAuthVerifier::new(1);
        wots_auth.require_hybrid_dual = true;
        let mut wals = BTreeMap::new();
        for vid in 0..8u64 {
            let d = tmp.join(format!("v{vid}"));
            let mut seed = [0u8; 32];
            seed[0] = (vid + 20) as u8;
            let wal = OtsKeystoreWal::create_from_seed_with_kdf(
                &d,
                OtsSecretSeed::from_master_seed(&seed),
                crate::address::Network::Mainnet,
                4,
                None,
                0,
            )
            .unwrap();
            wots_auth.register_validator(vid, wal.public_key().clone());
            wals.insert(vid, wal);
        }
        let mut tok_hd = TokenomicsEngine::with_defaults();
        tok_hd.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for vid in 0..8u64 {
            tok_hd.register_validator(vid, DEFAULT_REQUIRED_BOND).unwrap();
        }
        let mut coord_hd = GlassBreakCoordinator::new(
            0,
            1,
            vec![0, 1, 2, 3],
            cp,
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        for &evil in &[0u64, 1] {
            let h_a = BlockHeader {
                shard_id: 0,
                height: 11,
                epoch: 1,
                view: 0,
                proposer_id: evil,
                prev_header_hash: [0x11; 32],
                tx_root: [0x51; 32],
                state_root: [0x22; 32],
                validator_set_root: [0x33; 32],
                nullifier_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 111,
            };
            let mut h_b = h_a.clone();
            h_b.tx_root = [0x52; 32];
            let wal = wals.get_mut(&evil).unwrap();
            let sig_a = WotsConsensusAuthVerifier::sign_vote_wots(wal, evil, 1, &h_a.vote_sign_bytes(VotePhase::Commit)).unwrap();
            let sig_b = WotsConsensusAuthVerifier::sign_vote_wots(wal, evil, 1, &h_b.vote_sign_bytes(VotePhase::Commit)).unwrap();
            let eq = EquivocationProof {
                validator_id: evil,
                height: 11,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a,
                header_a: h_a,
                sig_b,
                header_b: h_b,
            };
            let cert = UniversalFraudCert::from_verified_equivocation(0, &eq, &wots_auth).unwrap();
            coord_hd.ingest_fraud_cert(cert, &wots_auth, &mut tok_hd).unwrap();
        }
        let plan_hd = coord_hd.propose_reconstitution(&candidates, 4).unwrap();
        let mut hdr_hd = plan_hd.build_genesis_header();
        let msg_hd = hdr_hd.sign_bytes();
        for &vid in &plan_hd.reconstituted_committee {
            let wal = wals.get_mut(&vid).unwrap();
            hdr_hd
                .signatures
                .push(WotsConsensusAuthVerifier::sign_vote_wots(wal, vid, 1, &msg_hd).unwrap());
        }
        coord_hd
            .activate_recovery(hdr_hd, &wots_auth)
            .expect("R12 H-03: Hybrid-Dual WotsConsensusAuthVerifier MUST NOT deadlock activate_recovery");
        let _ = std::fs::remove_dir_all(&tmp);

        // 4. R12 H-04: Unscoped legacy SPBQ carrying SBD2 MUST be rejected unconditionally,
        //    and SNOC blame bridged via bridge_spdz_blame_to_universal_cert MUST emit SPB2 and verify!
        let ctx_hash = [0x77; 32];
        let k_val = 0x12345u128;
        let s_val = 0x67890u128;
        let rho = [0x5Au8; 16];
        let x_i = 99u128;
        let bad_tag = crate::field::add_mod(crate::field::add_mod(crate::field::mul_mod(k_val, x_i), s_val), 1);
        let sbd2_tb = crate::state_validity::encode_verifiable_spdz_bdoz_blame_transcript(
            ctx_hash, 0, rho, k_val, s_val, x_i, bad_tag,
        );
        let sbd2_blame = crate::spdz_mpc::BlameCertificate::new(
            77, Some(1), Some(0), crate::spdz_mpc::CheaterReason::PairwiseItMacMismatch, sbd2_tb,
        );
        let legacy_sig = keys[1].sign_message(
            &crate::state_validity::spdz_blame_culprit_sign_bytes(&ctx_hash, 77, 1, &sbd2_blame.transcript_bytes).unwrap(),
        );
        let legacy_ev = encode_authenticated_evidence(
            b"SPBQ",
            &1u64.to_le_bytes(),
            &sbd2_blame.to_compact_fraud_bytes(),
            &[legacy_sig],
        )
        .unwrap();
        let legacy_sbd2 = UniversalFraudCert::new(
            UniversalFraudKind::SpdzBlame,
            0,
            1,
            77,
            vec![1],
            ctx_hash,
            domain_digest_256(b"VRNM_SPDZ_BLAME_V4", &[&legacy_ev]),
            legacy_ev,
        )
        .unwrap();
        let mut legacy_commits = crate::state_validity::BdozKeyCommitmentMap::new();
        legacy_commits.insert(
            (77, 0, 1),
            crate::state_validity::compute_bdoz_key_commitment(77, 0, 1, k_val, s_val, &rho),
        );
        let legacy_ctx = UniversalFraudVerifyContext {
            chain_id: 1,
            bdoz_key_commitments: Some(&legacy_commits),
            ..Default::default()
        };
        assert!(
            legacy_sbd2.verify_with_context(&auth, &legacy_ctx).is_err(),
            "R12 H-04: unscoped legacy SPBQ SBD2 cert MUST be rejected unconditionally"
        );

        let snoc_tb = crate::state_validity::encode_verifiable_spdz_noncanon_blame_transcript(
            ctx_hash,
            crate::field::PRIME_P + 5,
        );
        let snoc_blame = crate::spdz_mpc::BlameCertificate::new(
            88, Some(2), Some(0), crate::spdz_mpc::CheaterReason::NonCanonicalElement, snoc_tb,
        );
        let snoc_msg = crate::state_validity::spdz_blame_culprit_sign_bytes_scoped(
            42, 3, 7, &ctx_hash, 88, 2, &snoc_blame.transcript_bytes,
        )
        .unwrap();
        let snoc_sig = keys[2].sign_message(&snoc_msg);
        let bridged_snoc = crate::protocol_bridge::bridge_spdz_blame_to_universal_cert(
            &snoc_blame, 42, 3, 7, &[0, 1, 2, 3], &snoc_sig, &auth, None,
        )
        .expect("R12 H-04: bridge_spdz_blame_to_universal_cert MUST support SNOC transcripts via SPB2");
        let snoc_ctx = UniversalFraudVerifyContext {
            chain_id: 42,
            ..Default::default()
        };
        assert!(bridged_snoc.verify_with_context(&auth, &snoc_ctx).is_ok());
    }

    #[test]
    fn test_r13_high10_and_high11_post_recovery_state_fraud_and_normal_epoch_rotation_reset() {
        use crate::protocol_bridge::{
            BorrowedPublicTxAuthVerifier, Sha3StateHash256,
            bridge_state_fraud_to_universal_cert_with_recovery,
        };
        use crate::safety_finality::{BlockHeader, EquivocationProof, VotePhase};
        use crate::state_validity::{
            BlockValidityHeader, DeterministicStateEngine, FraudProofKind, TxKind, ValidatedTx,
            compute_merkle_root, epoch_reward,
        };

        let chain_id = 1u64;
        let shard_id = 0u16;
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..10u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 100) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut tok = TokenomicsEngine::with_defaults();
        for vid in 0..10u64 {
            tok.register_genesis_validator(vid).unwrap();
        }

        // Build honest block 1 (height 1, epoch 0) in DeterministicStateEngine with minted supply.
        let mut state_eng = DeterministicStateEngine::<Sha3StateHash256>::genesis();
        let pub_v0 = BorrowedPublicTxAuthVerifier::new(chain_id, 1, None);
        let alice = [0xA1u8; 32];
        let mint1 = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: 100_000,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let vh1 = state_eng
            .apply_block_verified_at_epoch(0, &[mint1], &pub_v0)
            .unwrap();
        let h1 = BlockHeader {
            shard_id,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: crate::safety_finality::GENESIS_HEADER_HASH,
            tx_root: vh1.tx_root,
            state_root: vh1.consensus_state_root(),
            validator_set_root: [0x22; 32],
            nullifier_root: vh1.nullifier_root,
            total_minted: vh1.supply.total_minted,
            total_burned: vh1.supply.total_burned,
            circulating_supply: vh1.supply.circulating_supply,
            timestamp_secs: 10,
        };
        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: h1.header_hash(),
            state_root: h1.state_root,
            validator_set_root: h1.validator_set_root,
        };

        // -----------------------------------------------------------------------
        // Part A (HIGH-11): <= f equivocation in epoch 0 followed by normal epoch
        // rotation to epoch 1 MUST reset per-epoch recovery state cleanly, reject
        // committees containing banned offenders, reject rotation while frozen, and
        // converge identically with a newly synced epoch-1 coordinator!
        // -----------------------------------------------------------------------
        let mut coord_long = GlassBreakCoordinator::new(
            shard_id,
            0,
            vec![0, 1, 2, 3],
            cp1.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        coord_long.record_known_parent_header(h1.clone()).unwrap();

        let h_ep0_a = BlockHeader {
            shard_id,
            height: 2,
            epoch: 0,
            view: 0,
            proposer_id: 3,
            prev_header_hash: h1.header_hash(),
            tx_root: [0x11; 32],
            state_root: h1.state_root,
            validator_set_root: [0x22; 32],
            nullifier_root: h1.nullifier_root,
            total_minted: h1.total_minted,
            total_burned: 0,
            circulating_supply: h1.circulating_supply,
            timestamp_secs: 20,
        };
        let mut h_ep0_b = h_ep0_a.clone();
        h_ep0_b.tx_root = [0x12; 32];
        let eq_v3 = EquivocationProof {
            validator_id: 3,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[3].sign_message(&h_ep0_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_ep0_a,
            sig_b: keys[3].sign_message(&h_ep0_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_ep0_b,
        };
        let cert_v3 = UniversalFraudCert::from_verified_equivocation(shard_id, &eq_v3, &auth).unwrap();
        let (_, froze) = coord_long
            .ingest_fraud_cert(cert_v3, &auth, &mut tok)
            .unwrap();
        assert!(!froze, "1 <= f=1 equivocation must NOT freeze");
        assert_eq!(coord_long.fraud_cert_count(), 1);
        assert!(coord_long.proven_offenders().contains(&3));

        // HIGH-11: Rotating into a committee containing permanently banned offender 3 MUST fail!
        assert!(
            coord_long
                .set_active_committee_for_epoch(1, vec![0, 1, 2, 3])
                .is_err(),
            "HIGH-11: set_active_committee_for_epoch MUST reject permanently banned offender"
        );
        // Clean normal rotation to epoch 1 with {0, 1, 2, 4} MUST clear per-epoch fraud accumulators
        // while keeping permanent ban on 3 in proven_offenders!
        coord_long
            .set_active_committee_for_epoch(1, vec![0, 1, 2, 4])
            .unwrap();
        assert_eq!(
            coord_long.fraud_cert_count(),
            0,
            "HIGH-11: normal epoch advance MUST clear stale per-epoch fraud_certs"
        );
        assert!(coord_long.proven_offenders().contains(&3));

        // Freshly synced epoch-1 node starts cleanly with {0, 1, 2, 4} and cp1.
        let mut coord_fresh = GlassBreakCoordinator::new(
            shard_id,
            1,
            vec![0, 1, 2, 4],
            cp1.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        coord_fresh.record_known_parent_header(h1.clone()).unwrap();

        // Now cartel {2, 4} (> f=1) equivocates in epoch 1 on BOTH coordinators!
        let h_ep1_a = BlockHeader {
            shard_id,
            height: 2,
            epoch: 1,
            view: 0,
            proposer_id: 2,
            prev_header_hash: h1.header_hash(),
            tx_root: [0x21; 32],
            state_root: h1.state_root,
            validator_set_root: [0x22; 32],
            nullifier_root: h1.nullifier_root,
            total_minted: h1.total_minted,
            total_burned: 0,
            circulating_supply: h1.circulating_supply,
            timestamp_secs: 30,
        };
        let mut h_ep1_b = h_ep1_a.clone();
        h_ep1_b.tx_root = [0x22; 32];
        let mut tok_fresh = tok.clone();
        for &evil in &[2usize, 4usize] {
            let eq = EquivocationProof {
                validator_id: evil as u64,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[evil].sign_message(&h_ep1_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_ep1_a.clone(),
                sig_b: keys[evil].sign_message(&h_ep1_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_ep1_b.clone(),
            };
            let cert = UniversalFraudCert::from_verified_equivocation(shard_id, &eq, &auth).unwrap();
            coord_long
                .ingest_fraud_cert(cert.clone(), &auth, &mut tok)
                .unwrap();
            coord_fresh
                .ingest_fraud_cert(cert, &auth, &mut tok_fresh)
                .unwrap();
        }
        assert!(coord_long.is_frozen());
        assert!(coord_fresh.is_frozen());
        // HIGH-11: Calling set_active_committee_for_epoch while Frozen MUST fail!
        assert!(
            matches!(
                coord_long.set_active_committee_for_epoch(2, vec![0, 1, 5, 6]),
                Err(GlassBreakError::InvalidTransition(_))
            ),
            "HIGH-11: set_active_committee_for_epoch MUST reject calls while Frozen"
        );

        let candidates: Vec<RecoveryCandidate> = [0u64, 1, 5, 6, 7, 8]
            .iter()
            .enumerate()
            .map(|(i, &vid)| RecoveryCandidate {
                validator_id: vid,
                was_honest_core_survivor: vid < 2,
                verified_pop_epochs: 2,
                diversity: diverse_profile(i),
            })
            .collect();
        let plan_long = coord_long.propose_reconstitution(&candidates, 6).unwrap();
        let plan_fresh = coord_fresh.propose_reconstitution(&candidates, 6).unwrap();
        assert_eq!(
            plan_long, plan_fresh,
            "HIGH-11: long-running and freshly-synced coordinators MUST produce identical RecoveryCommitteePlan (no split-brain)"
        );
        assert_eq!(plan_long.slashed_offenders, vec![2, 4]);
        assert_eq!(plan_long.recovery_epoch, 2);

        // Activate recovery into recovery_epoch = 2 (anchored at cp1 height = 1, E_cp = 0 -> jump 0 -> 2!).
        let mut rec_hdr = plan_long.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &plan_long.reconstituted_committee {
            rec_hdr.signatures.push(keys[vid as usize].sign_message(&rmsg));
        }
        coord_long.activate_recovery(rec_hdr.clone(), &auth).unwrap();
        assert!(!coord_long.is_frozen());
        let rec_hash = rec_hdr.header_hash();
        assert!(coord_long.recovery_parent_anchors().contains_key(&rec_hash));

        // -----------------------------------------------------------------------
        // Part B (HIGH-10): Post-Glass-Break StateFraud at height cp.height + 1 (height 2,
        // epoch 2, prev_header_hash == rec_hdr.header_hash()) MUST be provable via
        // bridge_state_fraud_to_universal_cert_with_recovery and GlassBreakCoordinator!
        // -----------------------------------------------------------------------
        let new_comm_set: BTreeSet<ValidatorId> =
            plan_long.reconstituted_committee.iter().copied().collect();

        // B1. Genuine post-recovery SupplyInflation (over-mint > epoch_reward(2)) at height 2, epoch 2!
        let mut bad_inf_sup = vh1.supply;
        let over_mint = epoch_reward(2) + 500;
        bad_inf_sup.total_minted += over_mint;
        bad_inf_sup.circulating_supply += over_mint;
        bad_inf_sup.liquid_supply += over_mint;
        bad_inf_sup.express_balances_sum += over_mint;
        bad_inf_sup.minted_in_current_epoch = over_mint;
        let bad_inf_vhdr = BlockValidityHeader {
            height: 2,
            epoch: 2,
            prev_block_hash: vh1.header_hash::<Sha3StateHash256>(),
            state_root: vh1.state_root,
            tx_root: compute_merkle_root::<Sha3StateHash256>(&[]),
            nullifier_root: vh1.nullifier_root,
            supply: bad_inf_sup,
        };
        let fp_inf = state_eng
            .audit_proposed_block(&bad_inf_vhdr, &[], &pub_v0)
            .unwrap_err();
        assert_eq!(fp_inf.kind, FraudProofKind::SupplyInflation);
        let off_inf_hdr = BlockHeader {
            shard_id,
            height: 2,
            epoch: 2,
            view: 0,
            proposer_id: 5,
            prev_header_hash: rec_hash,
            tx_root: bad_inf_vhdr.tx_root,
            state_root: bad_inf_vhdr.consensus_state_root(),
            validator_set_root: rec_hdr.new_validator_set_root,
            nullifier_root: bad_inf_vhdr.nullifier_root,
            total_minted: bad_inf_vhdr.supply.total_minted,
            total_burned: bad_inf_vhdr.supply.total_burned,
            circulating_supply: bad_inf_vhdr.supply.circulating_supply,
            timestamp_secs: 40,
        };
        let inf_vote_msg = off_inf_hdr.vote_sign_bytes(VotePhase::Commit);
        let inf_sigs = vec![
            keys[5].sign_message(&inf_vote_msg),
            keys[6].sign_message(&inf_vote_msg),
            keys[7].sign_message(&inf_vote_msg),
        ];
        let inf_cert = bridge_state_fraud_to_universal_cert_with_recovery(
            &fp_inf,
            Some(&h1),
            Some((&rec_hash, 2)),
            &off_inf_hdr,
            VotePhase::Commit,
            chain_id,
            &inf_sigs,
            &auth,
            Some(&new_comm_set),
        )
        .expect("HIGH-10: post-recovery SupplyInflation at cp.height + 1 MUST bridge cleanly");

        let mut coord_inf = coord_long.clone();
        let mut tok_inf = tok.clone();
        let (slashed_inf, froze_inf) = coord_inf
            .ingest_fraud_cert(inf_cert, &auth, &mut tok_inf)
            .expect("HIGH-10: GlassBreakCoordinator MUST verify and ingest post-recovery SupplyInflation");
        assert!(slashed_inf > 0);
        assert!(froze_inf, "HIGH-10: > f post-recovery cartel MUST freeze shard");

        // B2. Genuine post-recovery ShieldedPoolOverdraw at height 2, epoch 2 (must NOT be
        //     rejected by SupplyInflation normalization!).
        let wd_tx = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr: [0xBB; 32],
            recipient_addr: alice,
            amount: 500, // shielded_pool_locked is 0 -> overdraw!
            fee_burn: 0,
            ots_leaf_index: 1,
            auth_payload: vec![0xAA; 8],
        };
        let wd_leaves = vec![wd_tx.leaf_hash::<Sha3StateHash256>()];
        let mut zero_e2_sup = vh1.supply;
        zero_e2_sup.minted_in_current_epoch = 0;
        let bad_wd_vhdr = BlockValidityHeader {
            height: 2,
            epoch: 2,
            prev_block_hash: vh1.header_hash::<Sha3StateHash256>(),
            state_root: vh1.state_root,
            tx_root: compute_merkle_root::<Sha3StateHash256>(&wd_leaves),
            nullifier_root: vh1.nullifier_root,
            supply: zero_e2_sup,
        };
        let fp_wd = crate::state_validity::StateFraudProof {
            offending_height: 2,
            offending_block_hash: bad_wd_vhdr.header_hash::<Sha3StateHash256>(),
            prev_header: vh1.clone(),
            bad_header: bad_wd_vhdr.clone(),
            kind: FraudProofKind::ShieldedPoolOverdraw,
            tx_index: 0,
            tx: Some(wd_tx),
            tx_witness: crate::state_validity::build_merkle_witness::<Sha3StateHash256>(
                &wd_leaves, 0,
            ),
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
        let off_wd_hdr = BlockHeader {
            shard_id,
            height: 2,
            epoch: 2,
            view: 0,
            proposer_id: 5,
            prev_header_hash: rec_hash,
            tx_root: bad_wd_vhdr.tx_root,
            state_root: bad_wd_vhdr.consensus_state_root(),
            validator_set_root: rec_hdr.new_validator_set_root,
            nullifier_root: bad_wd_vhdr.nullifier_root,
            total_minted: bad_wd_vhdr.supply.total_minted,
            total_burned: bad_wd_vhdr.supply.total_burned,
            circulating_supply: bad_wd_vhdr.supply.circulating_supply,
            timestamp_secs: 45,
        };
        let wd_vote_msg = off_wd_hdr.vote_sign_bytes(VotePhase::Commit);
        let wd_off_sigs = vec![
            keys[5].sign_message(&wd_vote_msg),
            keys[6].sign_message(&wd_vote_msg),
            keys[7].sign_message(&wd_vote_msg),
        ];
        let wd_cert = bridge_state_fraud_to_universal_cert_with_recovery(
            &fp_wd,
            Some(&h1),
            Some((&rec_hash, 2)),
            &off_wd_hdr,
            VotePhase::Commit,
            chain_id,
            &wd_off_sigs,
            &auth,
            Some(&new_comm_set),
        )
        .expect("HIGH-10: post-recovery ShieldedPoolOverdraw at cp.height + 1 MUST bridge cleanly");
        let mut coord_wd = coord_long.clone();
        let mut tok_wd = tok.clone();
        let (slashed_wd, froze_wd) = coord_wd
            .ingest_fraud_cert(wd_cert, &auth, &mut tok_wd)
            .expect("HIGH-10: GlassBreakCoordinator MUST verify post-recovery ShieldedPoolOverdraw");
        assert!(slashed_wd > 0);
        assert!(froze_wd);

        // B3. Soundness: Valid post-recovery block at height 2, epoch 2 (authorized jump 0 -> 2!)
        //     MUST NOT falsely bridge or verify as SupplyInflation!
        let honest_e2_vhdr = BlockValidityHeader {
            height: 2,
            epoch: 2,
            prev_block_hash: vh1.header_hash::<Sha3StateHash256>(),
            state_root: vh1.state_root,
            tx_root: compute_merkle_root::<Sha3StateHash256>(&[]),
            nullifier_root: vh1.nullifier_root,
            supply: zero_e2_sup,
        };
        let false_fp = state_eng
            .audit_proposed_block(&honest_e2_vhdr, &[], &pub_v0)
            .unwrap_err();
        let honest_e2_hdr = BlockHeader {
            shard_id,
            height: 2,
            epoch: 2,
            view: 0,
            proposer_id: 0,
            prev_header_hash: rec_hash,
            tx_root: honest_e2_vhdr.tx_root,
            state_root: honest_e2_vhdr.consensus_state_root(),
            validator_set_root: rec_hdr.new_validator_set_root,
            nullifier_root: honest_e2_vhdr.nullifier_root,
            total_minted: honest_e2_vhdr.supply.total_minted,
            total_burned: honest_e2_vhdr.supply.total_burned,
            circulating_supply: honest_e2_vhdr.supply.circulating_supply,
            timestamp_secs: 50,
        };
        let h_msg = honest_e2_hdr.vote_sign_bytes(VotePhase::Commit);
        let h_sigs = vec![keys[0].sign_message(&h_msg), keys[1].sign_message(&h_msg)];
        assert!(
            bridge_state_fraud_to_universal_cert_with_recovery(
                &false_fp,
                Some(&h1),
                Some((&rec_hash, 2)),
                &honest_e2_hdr,
                VotePhase::Commit,
                chain_id,
                &h_sigs,
                &auth,
                Some(&new_comm_set),
            )
            .is_err(),
            "HIGH-10 soundness: valid post-recovery epoch-2 block MUST NOT verify as SupplyInflation"
        );
    }

    #[test]
    fn test_r14_c05_outsider_piggybacking_and_mid_reconstituting_grief_blocked() {
        use crate::protocol_bridge::{Sha3StateHash256, bridge_state_fraud_to_universal_cert};
        use crate::safety_finality::{
            BlockHeader, FinalityGuard, GENESIS_HEADER_HASH, HashOtsValidatorKey,
            ValidatorAuthRegistry, VotePhase,
        };
        use crate::state_validity::{
            BlockValidityHeader, DeterministicStateEngine, SupplySnapshot, TxKind, ValidatedTx,
            compute_merkle_root,
        };
        use crate::tokenomics::{DEFAULT_REQUIRED_BOND, VERN_PER_VRNM};

        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..10u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 50) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        // Unbonded outsider key (vid = 99, never registered in TokenomicsEngine or active_committee)
        let k_outsider = HashOtsValidatorKey::from_seed_with_height(99, [0xF9; 32], 5);
        auth.register_public_key(k_outsider.public_key());

        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for vid in 0..10u64 {
            tok.register_validator(vid, DEFAULT_REQUIRED_BOND).unwrap();
        }

        let cp = SubjectiveCheckpoint {
            height: 0,
            header_hash: GENESIS_HEADER_HASH,
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut coord = GlassBreakCoordinator::new(
            0,
            0,
            vec![0, 1, 2, 3],
            cp.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();

        // Path A (C-05): Active offender 0 co-signs an invalid StateFraud header with unbonded
        // non-committee outsider 99 -> MUST be rejected (no outsider piggybacking into
        // active_recovery_offenders or recovery_seed!).
        let eng = DeterministicStateEngine::<Sha3StateHash256>::genesis();
        let bad_mint = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: [0xAA; 32],
            amount: crate::tokenomics::smooth_epoch_reward(0) + 1,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let bad_vhdr = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: eng.tip_header().header_hash::<Sha3StateHash256>(),
            state_root: eng.tip_header().state_root,
            tx_root: compute_merkle_root::<Sha3StateHash256>(&[
                bad_mint.leaf_hash::<Sha3StateHash256>(),
            ]),
            nullifier_root: eng.tip_header().nullifier_root,
            supply: SupplySnapshot {
                total_minted: bad_mint.amount,
                circulating_supply: bad_mint.amount,
                liquid_supply: bad_mint.amount,
                express_balances_sum: bad_mint.amount,
                minted_in_current_epoch: bad_mint.amount,
                ..SupplySnapshot::default()
            },
        };
        let pub_v = crate::protocol_bridge::UnifiedTxAuthVerifier::public_ots(1, 1);
        let sfp = eng
            .audit_proposed_block(&bad_vhdr, &[bad_mint], &pub_v)
            .unwrap_err();
        let bad_bhdr = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: bad_vhdr.tx_root,
            state_root: bad_vhdr.consensus_state_root(),
            validator_set_root: [0x33; 32],
            nullifier_root: bad_vhdr.nullifier_root,
            total_minted: bad_vhdr.supply.total_minted,
            total_burned: 0,
            circulating_supply: bad_vhdr.supply.circulating_supply,
            timestamp_secs: 100,
        };
        let vote_msg = bad_bhdr.vote_sign_bytes(VotePhase::Commit);
        let piggyback_sigs = vec![
            keys[0].sign_message(&vote_msg),
            k_outsider.sign_message(&vote_msg),
        ];
        let piggyback_cert = bridge_state_fraud_to_universal_cert(
            &sfp,
            None,
            &bad_bhdr,
            VotePhase::Commit,
            1,
            &piggyback_sigs,
            &auth,
            None,
        )
        .unwrap();
        assert!(
            coord
                .ingest_fraud_cert(piggyback_cert, &auth, &mut tok)
                .is_err(),
            "C-05 Path A: StateFraud cert carrying non-committee outsider MUST be rejected"
        );
        assert!(coord.proven_offenders().is_empty());
        assert_eq!(coord.fraud_cert_count(), 0);

        // Now legitimately slash active offenders {0, 1} (> f = 1) -> Frozen -> Reconstituting!
        let make_eq = |vid: u64, h: u64, salt: u8| {
            let ha = BlockHeader {
                shard_id: 0,
                height: h,
                epoch: 0,
                view: 0,
                proposer_id: vid,
                prev_header_hash: GENESIS_HEADER_HASH,
                tx_root: [salt; 32],
                state_root: [0x22; 32],
                validator_set_root: [0x33; 32],
                nullifier_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 100 + h,
            };
            let mut hb = ha.clone();
            hb.tx_root = [salt.wrapping_add(1); 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height: h,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[vid as usize].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[vid as usize].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            (eq.clone(), UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap())
        };
        let (eq0, cert0) = make_eq(0, 1, 0x10);
        let (eq1, cert1) = make_eq(1, 1, 0x20);
        coord.ingest_fraud_cert(cert0, &auth, &mut tok).unwrap();
        coord.ingest_fraud_cert(cert1, &auth, &mut tok).unwrap();
        assert!(coord.is_frozen());

        let candidates: Vec<_> = (2..8u64)
            .map(|vid| RecoveryCandidate {
                validator_id: vid,
                diversity: QuorumDiversityProfile {
                    os_family: (vid % 4) as u8,
                    cpu_isa: (vid % 4) as u8,
                    compiler_lineage: (vid % 4) as u8,
                    asn: 65_100 + vid as u32,
                    geo_cell_id: vid as u16,
                },
                verified_pop_epochs: 3,
                was_honest_core_survivor: vid <= 3,
            })
            .collect();
        let plan = coord.propose_reconstitution(&candidates, 4).unwrap();
        assert_eq!(plan.slashed_offenders, vec![0, 1]);

        // Path B (C-05): Bonded non-committee outsider (vid = 9, not in active or reconstituted)
        // self-equivocates during Reconstituting -> slashed & banned, MUST NOT poison
        // active_recovery_offenders, MUST NOT revert Reconstituting -> Frozen, and FinalityGuard
        // recovery MUST still succeed cleanly!
        let (_eq9, cert9) = make_eq(9, 2, 0x90);
        let (slashed9, _) = coord.ingest_fraud_cert(cert9, &auth, &mut tok).unwrap();
        assert!(slashed9 > 0);
        assert!(coord.proven_offenders().contains(&9));
        assert!(matches!(coord.state(), GlassBreakState::Reconstituting { .. }));

        let mut rec_hdr = plan.build_genesis_header();
        let rec_msg = rec_hdr.sign_bytes();
        for &vid in &plan.reconstituted_committee {
            rec_hdr.signatures.push(keys[vid as usize].sign_message(&rec_msg));
        }
        let mut fg = FinalityGuard::new(4, 0).unwrap();
        fg.set_active_committee([0, 1, 2, 3].into_iter().collect());
        fg.submit_fraud_proof(crate::safety_finality::FraudProof::Equivocation(eq0), &auth)
            .unwrap();
        fg.submit_fraud_proof(crate::safety_finality::FraudProof::Equivocation(eq1), &auth)
            .unwrap();
        fg.pin_recovery_plan(&plan);
        fg.apply_glass_break_recovery(&rec_hdr, &auth, &plan.reconstituted_committee)
            .expect("C-05: FinalityGuard recovery MUST succeed when outsider equivocated mid-recovery");
    }

    #[test]
    fn test_r15_crit04_high03_high05_med03_cross_epoch_equiv_recovery_epoch_genesis_sf_and_reconstituting_offender()
    {
        use crate::protocol_bridge::Sha3StateHash256;
        use crate::state_validity::{
            BlockValidityHeader, FraudProofKind, StateFraudProof, SupplySnapshot,
            compute_merkle_root,
        };

        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for i in 0..10u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(i, [(i + 91) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for i in 0..10u64 {
            tok.register_genesis_validator(i).unwrap();
        }

        // 1. R15-HIGH-03 & R15-CRIT-04: Cross-epoch same-height equivocations (epoch 0 vs epoch 1)
        //    MUST construct & verify UniversalFraudCert (cert.epoch == 1), MUST be rejected when
        //    straddling an applied recovery boundary (0, 1), and MUST push recovery_epoch to 2!
        let custom_genesis_hash = domain_digest_256(b"VRNM_GENESIS_V2", &[b"vernam-r15-gb"]);
        let empty_root = compute_merkle_root::<Sha3StateHash256>(&[]);
        let zero_sup = SupplySnapshot::default();
        let bound_zero = crate::state_validity::bind_state_and_supply_root(&empty_root, &zero_sup);
        let cp0 = SubjectiveCheckpoint {
            height: 0,
            header_hash: custom_genesis_hash,
            state_root: bound_zero,
            validator_set_root: [0x33; 32],
        };
        let mut coord = GlassBreakCoordinator::new(
            0,
            0,
            vec![0, 1, 2, 3],
            cp0.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();

        let make_cross_ep_eq = |vid: u64, salt: u8| {
            let ha = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: 0,
                view: 0,
                proposer_id: vid,
                prev_header_hash: custom_genesis_hash,
                tx_root: [salt; 32],
                state_root: bound_zero,
                validator_set_root: [0x33; 32],
                nullifier_root: empty_root,
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 100,
            };
            let mut hb = ha.clone();
            hb.epoch = 1;
            hb.tx_root = [salt.wrapping_add(1); 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: Some(VotePhase::Commit),
                sig_a: keys[vid as usize].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[vid as usize].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap()
        };

        let cert0 = make_cross_ep_eq(0, 0x10);
        assert_eq!(cert0.epoch, 1, "R15-HIGH-03: cross-epoch cert.epoch MUST be max(0, 1) = 1");
        let straddle_ctx = UniversalFraudVerifyContext {
            recovery_boundaries: Some(&[(0, 1)]),
            ..Default::default()
        };
        assert!(
            cert0.verify_with_context(&auth, &straddle_ctx).is_err(),
            "R15-HIGH-03/CRIT-04: cross-epoch equivocation straddling recovery boundary (0, 1) MUST fail"
        );
        let cert1 = make_cross_ep_eq(1, 0x20);
        coord.ingest_fraud_cert(cert0, &auth, &mut tok).unwrap();
        let (_, froze) = coord.ingest_fraud_cert(cert1, &auth, &mut tok).unwrap();
        assert!(froze, "R15-HIGH-03: cross-epoch equivocations MUST freeze GlassBreakCoordinator");

        let candidates: Vec<_> = (2..8u64)
            .map(|vid| RecoveryCandidate {
                validator_id: vid,
                diversity: diverse_profile((vid % 4) as usize),
                verified_pop_epochs: 3,
                was_honest_core_survivor: vid <= 3,
            })
            .collect();
        let plan = coord.propose_reconstitution(&candidates, 4).unwrap();
        assert_eq!(
            plan.recovery_epoch, 2,
            "R15-CRIT-04: recovery_epoch MUST advance strictly past max observed pre-recovery epoch (1 -> 2)"
        );

        // 2. R15-MED-03: If a reconstituting Outer Pool candidate (chosen in plan.reconstituted_committee)
        //    is ALREADY slashed in the shared TokenomicsEngine before `coord.ingest_fraud_cert` runs,
        //    `coord` MUST STILL record it in `proven_offenders()` and revert Reconstituting -> Frozen!
        let outer_picked = *plan
            .reconstituted_committee
            .iter()
            .find(|&&v| v >= 4)
            .expect("must have at least one Outer Pool candidate in reconstituted committee");
        // Pre-slash outer_picked directly in shared TokenomicsEngine (simulating Registry/other shard).
        tok.slash_validator(
            outer_picked,
            crate::tokenomics::SlashingOffense::Equivocation,
        )
        .unwrap();
        let outer_cert = make_cross_ep_eq(outer_picked, 0x55);
        let (slashed_now, _) = coord.ingest_fraud_cert(outer_cert, &auth, &mut tok).unwrap();
        assert_eq!(slashed_now, 0, "already slashed in shared tokenomics");
        assert!(
            coord.proven_offenders().contains(&outer_picked),
            "R15-MED-03: already-slashed reconstituting candidate MUST still enter proven_offenders"
        );
        assert!(
            matches!(coord.state(), GlassBreakState::Frozen { .. }),
            "R15-MED-03: compromised reconstituting candidate MUST revert Reconstituting -> Frozen"
        );

        // 3. R15-HIGH-05: Pre-recovery height-1 UniversalFraudCert(StateFraud) anchored to
        //    GenesisConfig::genesis_hash() MUST verify cleanly with ctx.genesis_hash AND inside
        //    GlassBreakCoordinator initialized with cp0.header_hash == custom_genesis_hash!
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
        let sfp = StateFraudProof {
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
        let bad_h1 = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: custom_genesis_hash,
            tx_root: empty_root,
            state_root: crate::state_validity::bind_state_and_supply_root(&empty_root, &bad_sup),
            validator_set_root: [0x33; 32],
            nullifier_root: empty_root,
            total_minted: bad_sup.total_minted,
            total_burned: 0,
            circulating_supply: bad_sup.circulating_supply,
            timestamp_secs: 101,
        };
        let msg_h1 = bad_h1.vote_sign_bytes(VotePhase::Commit);
        let comm_set: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();
        let sf_cert = crate::protocol_bridge::bridge_state_fraud_to_universal_cert_with_genesis(
            &sfp,
            None,
            Some(&custom_genesis_hash),
            &bad_h1,
            VotePhase::Commit,
            1,
            &[keys[0].sign_message(&msg_h1), keys[1].sign_message(&msg_h1)],
            &auth,
            Some(&comm_set),
        )
        .unwrap();
        let no_gen_ctx = UniversalFraudVerifyContext {
            chain_id: 1,
            ..Default::default()
        };
        assert!(
            sf_cert.verify_with_context(&auth, &no_gen_ctx).is_err(),
            "R15-HIGH-05: height-1 StateFraud with custom genesis_hash MUST fail when genesis_hash is not provided"
        );
        let gen_ctx = UniversalFraudVerifyContext {
            chain_id: 1,
            genesis_hash: Some(custom_genesis_hash),
            ..Default::default()
        };
        sf_cert
            .verify_with_context(&auth, &gen_ctx)
            .expect("R15-HIGH-05: height-1 StateFraud with matching ctx.genesis_hash MUST verify");

        let mut coord_h5 = GlassBreakCoordinator::new(
            0,
            0,
            vec![0, 1, 2, 3],
            cp0,
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        let mut tok_h5 = TokenomicsEngine::with_defaults();
        tok_h5.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for i in 0..4u64 {
            tok_h5.register_genesis_validator(i).unwrap();
        }
        let (_, froze_h5) = coord_h5
            .ingest_fraud_cert(sf_cert, &auth, &mut tok_h5)
            .expect("R15-HIGH-05: GlassBreakCoordinator with cp0=genesis_hash MUST ingest height-1 StateFraud");
        assert!(froze_h5);
    }

    #[test]
    fn test_r16_crit04_low02_epoch_bound_no_premature_mutation_and_u64_max_guard() {
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in 0..9u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid as u8) + 41; 32], 6);
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }
        let cp0 = SubjectiveCheckpoint {
            height: 0,
            header_hash: GENESIS_HEADER_HASH,
            state_root: [0x11; 32],
            validator_set_root: [0x22; 32],
        };
        let mut coord_a = GlassBreakCoordinator::new(
            0,
            5,
            vec![0, 1, 2, 3],
            cp0.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        let mut coord_b = GlassBreakCoordinator::new(
            0,
            5,
            vec![0, 1, 2, 3],
            cp0,
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        let mut tok_a = TokenomicsEngine::with_defaults();
        let mut tok_b = TokenomicsEngine::with_defaults();
        tok_a.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        tok_b.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for vid in 0..8u64 {
            tok_a.register_genesis_validator(vid).unwrap();
            tok_b.register_genesis_validator(vid).unwrap();
        }
        // Outsider vid=8 has 0 bond (unregistered in tokenomics) and is NOT in active_committee!
        let make_eq_cert = |vid: u64, ep: u64, tag: u8| -> UniversalFraudCert {
            let ha = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: ep,
                view: 0,
                proposer_id: vid,
                prev_header_hash: GENESIS_HEADER_HASH,
                tx_root: [tag; 32],
                state_root: [0x11; 32],
                validator_set_root: [0x22; 32],
                nullifier_root: [0x33; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1_100,
            };
            let mut hb = ha.clone();
            hb.tx_root = [tag ^ 0xFF; 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[&vid].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[&vid].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap()
        };

        // 1. CRIT-04: Far-future cert.epoch (current_epoch + 100) AND u64::MAX MUST be rejected!
        assert!(
            coord_a
                .ingest_fraud_cert(make_eq_cert(8, 105, 0x10), &auth, &mut tok_a)
                .is_err(),
            "R16-CRIT-04: cert.epoch > current_epoch + 1 MUST be rejected"
        );
        assert!(
            coord_a
                .ingest_fraud_cert(make_eq_cert(8, u64::MAX, 0x20), &auth, &mut tok_a)
                .is_err(),
            "R16-CRIT-04: cert.epoch == u64::MAX MUST be rejected"
        );
        coord_a.observe_epoch(u64::MAX);

        // 2. CRIT-04: Zero-bond outsider equivocating at epoch = current_epoch + 1 (6) ONLY on
        //    Partition A hits the no-op gate and MUST NOT mutate max_observed_epoch!
        let (slashed_out, frozen_out) = coord_a
            .ingest_fraud_cert(make_eq_cert(8, 6, 0x30), &auth, &mut tok_a)
            .unwrap();
        assert_eq!(slashed_out, 0);
        assert!(!frozen_out);

        // Now active offenders {2, 3} equivocate at epoch 5 on BOTH Partition A and Partition B.
        for offender in [2u64, 3u64] {
            let c = make_eq_cert(offender, 5, 0x40 + offender as u8);
            coord_a.ingest_fraud_cert(c.clone(), &auth, &mut tok_a).unwrap();
            coord_b.ingest_fraud_cert(c, &auth, &mut tok_b).unwrap();
        }
        let prof = |i: usize| QuorumDiversityProfile {
            os_family: (i % 4) as u8,
            cpu_isa: (i % 4) as u8,
            compiler_lineage: (i % 4) as u8,
            asn: 65_200 + i as u32,
            geo_cell_id: (300 + i) as u16,
        };
        let cands: Vec<RecoveryCandidate> = [0u64, 1, 4, 5, 6, 7]
            .into_iter()
            .map(|vid| RecoveryCandidate {
                validator_id: vid,
                was_honest_core_survivor: vid < 4,
                verified_pop_epochs: 10,
                diversity: prof(vid as usize),
            })
            .collect();
        let plan_a = coord_a.propose_reconstitution(&cands, 4).unwrap();
        let plan_b = coord_b.propose_reconstitution(&cands, 4).unwrap();
        assert_eq!(
            plan_a.recovery_epoch, 6,
            "R16-CRIT-04: outsider no-op MUST NOT advance max_observed_epoch or split partitions!"
        );
        assert_eq!(plan_a.recovery_epoch, plan_b.recovery_epoch);

        // 3. LOW-02: record_recovery_parent_anchor MUST populate pre_recovery_parent_hash!
        let pre_h1 = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 5,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x55; 32],
            state_root: [0x66; 32],
            validator_set_root: [0x22; 32],
            nullifier_root: [0x77; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_200,
        };
        let rec_hash = [0x99; 32];
        coord_a
            .record_recovery_parent_anchor(rec_hash, 1, 6, Some(pre_h1.clone()))
            .unwrap();
        assert_eq!(
            coord_a.recovery_parent_anchors()[&rec_hash].pre_recovery_parent_hash,
            Some(pre_h1.header_hash()),
            "R16-LOW-02: record_recovery_parent_anchor MUST populate pre_recovery_parent_hash"
        );
    }

    #[test]
    fn test_r17_high02_skewed_reconstituting_epoch_converges_without_split_brain() {
        // Exact R17 HIGH-02 trace:
        // - Active committee {0, 1, 2, 3} at current_epoch = E (5).
        // - Offenders {2, 3} equivocate at epoch 5 (delivered to Partition A) AND at epoch 6 = E + 1
        //   (delivered to Partition B).
        // - Partition A enters Reconstituting with recovery_epoch = 6; Partition B enters
        //   Reconstituting with recovery_epoch = 7.
        // - Partition heals: Partition B gossips epoch-6 cert for already-slashed offender 2 to
        //   Partition A -> Partition A MUST update max_observed_epoch = 6 and revert
        //   Reconstituting -> Frozen so re-running propose_reconstitution converges monotonically
        //   with Partition B on recovery_epoch = 7!
        // - A second epoch-6 cert (offender 3) MUST NOT grief-revert Partition A again.
        // - observe_epoch(6) while in Reconstituting(6) MUST also revert cleanly to Frozen -> 7.
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in 0..8u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 60) as u8; 32], 10);
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }
        let cp = SubjectiveCheckpoint {
            height: 0,
            header_hash: GENESIS_HEADER_HASH,
            state_root: [0x11; 32],
            validator_set_root: [0x22; 32],
        };
        let make_coord = || {
            GlassBreakCoordinator::new(
                0,
                5,
                vec![0, 1, 2, 3],
                cp.clone(),
                QuorumDiversityPolicy::default(),
            )
            .unwrap()
        };
        let mut coord_a = make_coord();
        let mut coord_b = make_coord();
        let mut coord_c = make_coord();

        let make_tok = || {
            let mut tok = TokenomicsEngine::with_defaults();
            tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
            for vid in 0..8u64 {
                tok.register_genesis_validator(vid).unwrap();
            }
            tok
        };
        let mut tok_a = make_tok();
        let mut tok_b = make_tok();
        let mut tok_c = make_tok();

        let make_eq_cert = |vid: u64, ep: u64, tag: u8| -> UniversalFraudCert {
            let ha = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: ep,
                view: 0,
                proposer_id: vid,
                prev_header_hash: GENESIS_HEADER_HASH,
                tx_root: [tag; 32],
                state_root: [0x11; 32],
                validator_set_root: [0x22; 32],
                nullifier_root: [0x33; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1_100 + ep,
            };
            let mut hb = ha.clone();
            hb.tx_root = [tag ^ 0xFF; 32];
            let eq = EquivocationProof {
                validator_id: vid,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[&vid].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[&vid].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            UniversalFraudCert::from_verified_equivocation(0, &eq, &auth).unwrap()
        };

        let cert2_e5 = make_eq_cert(2, 5, 0x12);
        let cert3_e5 = make_eq_cert(3, 5, 0x13);
        let cert2_e6 = make_eq_cert(2, 6, 0x22);
        let cert3_e6 = make_eq_cert(3, 6, 0x23);

        // Partition A and C ingest epoch-5 certs; Partition B ingests epoch-6 certs.
        coord_a.ingest_fraud_cert(cert2_e5.clone(), &auth, &mut tok_a).unwrap();
        coord_a.ingest_fraud_cert(cert3_e5.clone(), &auth, &mut tok_a).unwrap();
        coord_c.ingest_fraud_cert(cert2_e5, &auth, &mut tok_c).unwrap();
        coord_c.ingest_fraud_cert(cert3_e5, &auth, &mut tok_c).unwrap();

        coord_b.ingest_fraud_cert(cert2_e6.clone(), &auth, &mut tok_b).unwrap();
        coord_b.ingest_fraud_cert(cert3_e6.clone(), &auth, &mut tok_b).unwrap();

        let prof = |i: usize| QuorumDiversityProfile {
            os_family: (i % 4) as u8,
            cpu_isa: (i % 4) as u8,
            compiler_lineage: (i % 4) as u8,
            asn: 65_300 + i as u32,
            geo_cell_id: (400 + i) as u16,
        };
        let cands: Vec<RecoveryCandidate> = [0u64, 1, 4, 5, 6, 7]
            .into_iter()
            .map(|vid| RecoveryCandidate {
                validator_id: vid,
                was_honest_core_survivor: vid < 4,
                verified_pop_epochs: 10,
                diversity: prof(vid as usize),
            })
            .collect();

        let plan_a1 = coord_a.propose_reconstitution(&cands, 4).unwrap();
        let plan_b = coord_b.propose_reconstitution(&cands, 4).unwrap();
        let plan_c1 = coord_c.propose_reconstitution(&cands, 4).unwrap();
        assert_eq!(plan_a1.recovery_epoch, 6);
        assert_eq!(plan_b.recovery_epoch, 7);
        assert_eq!(plan_c1.recovery_epoch, 6);

        // Partition heals: gossiping epoch-6 cert for ALREADY-SLASHED offender 2 to Partition A
        // MUST revert Partition A from Reconstituting(6) -> Frozen and raise max_observed_epoch!
        coord_a.ingest_fraud_cert(cert2_e6, &auth, &mut tok_a).unwrap();
        assert!(
            matches!(coord_a.state(), GlassBreakState::Frozen { .. }),
            "R17-HIGH-02: late epoch E+1 active-committee cert MUST revert Reconstituting(E+1) -> Frozen!"
        );
        let plan_a2 = coord_a.propose_reconstitution(&cands, 4).unwrap();
        assert_eq!(plan_a2.recovery_epoch, 7);
        assert_eq!(plan_a2.reconstituted_committee, plan_b.reconstituted_committee);
        assert_eq!(plan_a2.new_validator_set_root(), plan_b.new_validator_set_root());
        assert_eq!(
            plan_a2.build_genesis_header().slashed_offenders_root,
            plan_b.build_genesis_header().slashed_offenders_root
        );

        // Anti-griefing check: a SECOND epoch-6 cert (offender 3) MUST NOT revert Reconstituting(7)!
        coord_a.ingest_fraud_cert(cert3_e6, &auth, &mut tok_a).unwrap();
        assert!(
            matches!(coord_a.state(), GlassBreakState::Reconstituting { .. }),
            "R17-HIGH-02: second epoch E+1 cert MUST be a no-op once already converged at E+2!"
        );

        // observe_epoch(6) on Partition C while in Reconstituting(6) MUST also revert cleanly -> 7!
        coord_c.observe_epoch(6);
        assert!(matches!(coord_c.state(), GlassBreakState::Frozen { .. }));
        let plan_c2 = coord_c.propose_reconstitution(&cands, 4).unwrap();
        assert_eq!(plan_c2.recovery_epoch, 7);

        // Both Partition A and Partition B activate the EXACT SAME RecoveryGenesisHeader at epoch 7!
        let mut shared_hdr = plan_b.build_genesis_header();
        let sign_bytes = shared_hdr.sign_bytes();
        for &vid in &plan_b.reconstituted_committee {
            shared_hdr.signatures.push(keys[&vid].sign_message(&sign_bytes));
        }
        coord_a.activate_recovery(shared_hdr.clone(), &auth).unwrap();
        coord_b.activate_recovery(shared_hdr.clone(), &auth).unwrap();
        coord_c.activate_recovery(shared_hdr, &auth).unwrap();
        assert!(matches!(coord_a.state(), GlassBreakState::Recovered { .. }));
        assert!(matches!(coord_b.state(), GlassBreakState::Recovered { .. }));
        assert!(matches!(coord_c.state(), GlassBreakState::Recovered { .. }));
    }
}
