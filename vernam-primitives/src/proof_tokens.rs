//! Sealed proof-carrying authentication, quorum-certificate, and boot-status tokens
//! (`#![no_std]`, `#![forbid(unsafe_code)]`).
//!
//! All constructors verify cryptographic binding to [`ReplayContext`], canonical sorted
//! committee Merkle roots (`compute_committee_root`), signer addresses, OTS leaves,
//! canonical payload digests, and BFT quorum invariants; private fields prevent outer
//! code from forging any token (`rustc E0451/E0603`).

use core::marker::PhantomData;

use crate::bft_sm::{BftParams, BftSmError};
use crate::domains::{DomainTag, ReplayContext};
use crate::keccak256::{Sha3_256, ct_eq_32, sha3_256};

/// Maximum committee size supported by the zero-alloc stack Merkle tree (`2^6 = 64`).
pub const MAX_COMMITTEE_MERKLE: usize = 64;

/// Maximum sibling depth for [`CommitteeMerkleProof`] (`log2(MAX_COMMITTEE_MERKLE)`).
pub const MAX_COMMITTEE_MERKLE_DEPTH: usize = 6;

/// Errors produced when verifying and minting proof-carrying tokens.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofTokenError {
    /// Provided `ReplayContext` domain did not match the token's required `DomainTag`.
    InvalidDomain,
    /// Authentication tag or digest failed constant-time verification.
    AuthenticationFailed,
    /// BFT committee parameters failed validation.
    InvalidCommittee(BftSmError),
    /// Committee key list was empty, unsorted, or contained duplicate pubkeys.
    CommitteeNotCanonical,
    /// Provided committee keys or Merkle proof did not match `committee_root`.
    CommitteeRootMismatch,
    /// Claimed `signer_addr` did not match `derive_signer_addr(signer_key)`.
    SignerAddressMismatch,
    /// Signer count did not satisfy the required threshold (`>= t`, `>= f+1`, or `>= 2f+1`).
    QuorumNotMet,
    /// Duplicate validator ID appeared in a quorum certificate or boot-ack set.
    DuplicateSigner,
    /// Validator ID exceeded committee bounds (`>= committee_size`).
    InvalidValidatorId,
    /// One or more boot acks carried a mismatched `boot_nonce`, `committee_root`, or `chain_id`.
    BootAckMismatch,
    /// Batch exceeded maximum static verification capacity or was empty.
    InvalidBatch,
}

mod sealed {
    pub trait QcPhaseSealed {
        const EXPECTED_DOMAIN: super::DomainTag;
    }
}

/// Phase marker for BFT Prepare quorum certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhasePrepare;
/// Phase marker for BFT Commit quorum certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhaseCommit;
/// Phase marker for L1 Header Finality quorum certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhaseHeaderFinality;
/// Phase marker for Shielded Pool Withdrawal quorum certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhaseShieldWithdraw;
/// Phase marker for Shielded Pool SPDZ Solvency Audit quorum certificates (`CRIT-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhaseTurnstileAudit;

impl sealed::QcPhaseSealed for PhasePrepare {
    const EXPECTED_DOMAIN: DomainTag = DomainTag::BftVotePrepare;
}
impl sealed::QcPhaseSealed for PhaseCommit {
    const EXPECTED_DOMAIN: DomainTag = DomainTag::BftVoteCommit;
}
impl sealed::QcPhaseSealed for PhaseHeaderFinality {
    const EXPECTED_DOMAIN: DomainTag = DomainTag::BftHeaderFinality;
}
impl sealed::QcPhaseSealed for PhaseShieldWithdraw {
    const EXPECTED_DOMAIN: DomainTag = DomainTag::ShieldWithdrawAuth;
}
impl sealed::QcPhaseSealed for PhaseTurnstileAudit {
    const EXPECTED_DOMAIN: DomainTag = DomainTag::FraudCertTurnstile;
}

/// Trait implemented strictly by the sealed QC phases.
pub trait QcPhase: sealed::QcPhaseSealed {}
impl QcPhase for PhasePrepare {}
impl QcPhase for PhaseCommit {}
impl QcPhase for PhaseHeaderFinality {}
impl QcPhase for PhaseShieldWithdraw {}
impl QcPhase for PhaseTurnstileAudit {}

/// Trait implemented by payloads that can be cryptographically bound inside [`VerifiedAuth<T>`].
///
/// Guarantees that `VerifiedAuth<T>::verify_and_mint` derives `payload_digest` directly from
/// `payload` itself, preventing mismatched `payload` vs `payload_bytes` substitution (`CRIT-03`).
pub trait CanonicalAuthPayload {
    /// Deterministic SHA3-256 digest of the canonical encoding of `self`.
    fn canonical_payload_digest(&self) -> [u8; 32];
}

impl CanonicalAuthPayload for [u8; 32] {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-RAW-DIGEST-PAYLOAD-V1");
        h.update(self);
        h.finalize()
    }
}

impl CanonicalAuthPayload for &[u8] {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-RAW-BYTES-PAYLOAD-V1");
        h.update(&(self.len() as u64).to_le_bytes());
        h.update(self);
        h.finalize()
    }
}

/// Derive the canonical 32-byte signer address cryptographically bound to `signer_key`.
pub fn derive_signer_addr(signer_key: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-SIGNER-ADDR-V1");
    h.update(signer_key);
    h.finalize()
}

fn key_lt(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i = 0usize;
    while i < 32 {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

/// Validate that `committee_keys` is non-empty, strictly sorted in ascending lexicographical
/// order, and contains zero duplicate validator pubkeys.
pub fn validate_canonical_committee(committee_keys: &[[u8; 32]]) -> Result<(), ProofTokenError> {
    if committee_keys.is_empty() {
        return Err(ProofTokenError::CommitteeNotCanonical);
    }
    let mut i = 1usize;
    while i < committee_keys.len() {
        if !key_lt(&committee_keys[i - 1], &committee_keys[i]) {
            return Err(ProofTokenError::CommitteeNotCanonical);
        }
        i += 1;
    }
    Ok(())
}

fn committee_leaf_hash(committee_size: usize, validator_id: u64, key: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(&[0x00]);
    h.update(b"VRNM-COMM-LEAF-V1");
    h.update(&(committee_size as u64).to_le_bytes());
    h.update(&validator_id.to_le_bytes());
    h.update(key);
    h.finalize()
}

fn committee_node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(&[0x01]);
    h.update(b"VRNM-COMM-NODE-V1");
    h.update(left);
    h.update(right);
    h.finalize()
}

/// Compute the canonical SHA3-256 Merkle root over the sorted committee pubkeys (`CRIT-03`).
///
/// For `1 <= committee_keys.len() <= MAX_COMMITTEE_MERKLE` (64), sorts a stack copy in
/// ascending lexicographical order and folds a domain-separated binary SHA3-256 Merkle tree
/// binding `(committee_size, validator_id, pubkey)` at every leaf.
pub fn compute_committee_root(committee_keys: &[[u8; 32]]) -> [u8; 32] {
    let n = committee_keys.len();
    if n == 0 {
        return sha3_256(b"VRNM-COMMITTEE-EMPTY-V1");
    }
    if n <= MAX_COMMITTEE_MERKLE {
        let mut sorted = [[0u8; 32]; MAX_COMMITTEE_MERKLE];
        let mut i = 0usize;
        while i < n {
            sorted[i] = committee_keys[i];
            i += 1;
        }
        // Insertion sort into canonical ascending order (stack-only, zero alloc).
        let mut a = 1usize;
        while a < n {
            let cur = sorted[a];
            let mut b = a;
            while b > 0 && key_lt(&cur, &sorted[b - 1]) {
                sorted[b] = sorted[b - 1];
                b -= 1;
            }
            sorted[b] = cur;
            a += 1;
        }
        let mut level = [[0u8; 32]; MAX_COMMITTEE_MERKLE];
        let mut idx = 0usize;
        while idx < n {
            level[idx] = committee_leaf_hash(n, idx as u64, &sorted[idx]);
            idx += 1;
        }
        let mut cur_len = n;
        while cur_len > 1 {
            let mut next_len = 0usize;
            let mut j = 0usize;
            while j < cur_len {
                let left = level[j];
                let right = if j + 1 < cur_len { level[j + 1] } else { left };
                level[next_len] = committee_node_hash(&left, &right);
                next_len += 1;
                j += 2;
            }
            cur_len = next_len;
        }
        level[0]
    } else {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-COMM-LARGE-V1");
        h.update(&(n as u64).to_le_bytes());
        let mut idx = 0usize;
        while idx < n {
            let leaf = committee_leaf_hash(n, idx as u64, &committee_keys[idx]);
            h.update(&leaf);
            idx += 1;
        }
        h.finalize()
    }
}

/// Compact stack-only Merkle inclusion proof binding a single `(validator_id, validator_key)`
/// to `committee_root` (`CRIT-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CommitteeMerkleProof {
    pub siblings: [[u8; 32]; MAX_COMMITTEE_MERKLE_DEPTH],
    pub depth: usize,
}

/// Build a [`CommitteeMerkleProof`] for `validator_id` from canonical sorted `committee_keys`.
pub fn build_committee_merkle_proof(
    committee_keys: &[[u8; 32]],
    validator_id: u64,
) -> Result<CommitteeMerkleProof, ProofTokenError> {
    validate_canonical_committee(committee_keys)?;
    let n = committee_keys.len();
    let vid = validator_id as usize;
    if n > MAX_COMMITTEE_MERKLE || vid >= n {
        return Err(ProofTokenError::InvalidValidatorId);
    }
    let mut level = [[0u8; 32]; MAX_COMMITTEE_MERKLE];
    let mut i = 0usize;
    while i < n {
        level[i] = committee_leaf_hash(n, i as u64, &committee_keys[i]);
        i += 1;
    }
    let mut siblings = [[0u8; 32]; MAX_COMMITTEE_MERKLE_DEPTH];
    let mut depth = 0usize;
    let mut cur_len = n;
    let mut cur_idx = vid;
    while cur_len > 1 {
        let sib_idx = if (cur_idx & 1) == 0 {
            if cur_idx + 1 < cur_len {
                cur_idx + 1
            } else {
                cur_idx
            }
        } else {
            cur_idx - 1
        };
        siblings[depth] = level[sib_idx];
        depth += 1;

        let mut next_len = 0usize;
        let mut j = 0usize;
        while j < cur_len {
            let left = level[j];
            let right = if j + 1 < cur_len { level[j + 1] } else { left };
            level[next_len] = committee_node_hash(&left, &right);
            next_len += 1;
            j += 2;
        }
        cur_len = next_len;
        cur_idx >>= 1;
    }
    Ok(CommitteeMerkleProof { siblings, depth })
}

/// Verify a [`CommitteeMerkleProof`] binding `(validator_id, validator_key, committee_size)`
/// against `expected_committee_root`.
pub fn verify_committee_merkle_proof(
    validator_id: u64,
    validator_key: &[u8; 32],
    committee_size: usize,
    proof: &CommitteeMerkleProof,
    expected_committee_root: &[u8; 32],
) -> Result<(), ProofTokenError> {
    if committee_size == 0 || committee_size > MAX_COMMITTEE_MERKLE {
        return Err(ProofTokenError::CommitteeNotCanonical);
    }
    let vid = validator_id as usize;
    if vid >= committee_size || proof.depth > MAX_COMMITTEE_MERKLE_DEPTH {
        return Err(ProofTokenError::InvalidValidatorId);
    }
    let mut expected_depth = 0usize;
    let mut len = committee_size;
    while len > 1 {
        len = len.div_ceil(2);
        expected_depth += 1;
    }
    if proof.depth != expected_depth {
        return Err(ProofTokenError::CommitteeRootMismatch);
    }
    let mut acc = committee_leaf_hash(committee_size, validator_id, validator_key);
    let mut cur_idx = vid;
    let mut d = 0usize;
    while d < proof.depth {
        let sib = proof.siblings[d];
        acc = if (cur_idx & 1) == 0 {
            committee_node_hash(&acc, &sib)
        } else {
            committee_node_hash(&sib, &acc)
        };
        cur_idx >>= 1;
        d += 1;
    }
    if !ct_eq_32(&acc, expected_committee_root) {
        return Err(ProofTokenError::CommitteeRootMismatch);
    }
    Ok(())
}

/// Compute the canonical keyed SHA3-256 authenticator tag cryptographically binding
/// `(signer_key, signer_addr, ots_leaf, ctx, payload_digest)` (`CRIT-03`).
pub fn compute_keyed_auth_tag(
    signer_key: &[u8; 32],
    signer_addr: &[u8; 32],
    ots_leaf: u64,
    ctx: &ReplayContext,
    payload_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-AUTH-V2");
    h.update(signer_key);
    h.update(signer_addr);
    h.update(&ots_leaf.to_le_bytes());
    h.update(&ctx.to_canonical_bytes());
    h.update(payload_digest);
    h.finalize()
}

/// Compute the canonical per-validator BFT vote tag over
/// `(validator_key, ctx, height, view, digest, committee_root)`.
pub fn compute_qc_vote_tag(
    validator_key: &[u8; 32],
    ctx: &ReplayContext,
    height: u64,
    view: u64,
    digest: &[u8; 32],
    committee_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-QC-VOTE-V1");
    h.update(validator_key);
    h.update(&ctx.to_canonical_bytes());
    h.update(&height.to_le_bytes());
    h.update(&view.to_le_bytes());
    h.update(digest);
    h.update(committee_root);
    h.finalize()
}

/// Compute the canonical per-validator `BootStatusAck` authentication tag.
pub fn compute_boot_ack_tag(
    validator_key: &[u8; 32],
    ctx: &ReplayContext,
    validator_id: u64,
    boot_nonce: &[u8; 32],
    peer_tip_height: u64,
    peer_tip_qc_hash: &[u8; 32],
    committee_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-BOOT-ACK-V1");
    h.update(validator_key);
    h.update(&ctx.to_canonical_bytes());
    h.update(&validator_id.to_le_bytes());
    h.update(boot_nonce);
    h.update(&peer_tip_height.to_le_bytes());
    h.update(peer_tip_qc_hash);
    h.update(committee_root);
    h.finalize()
}

/// Sealed proof-carrying authentication token wrapping a verified payload `T`.
///
/// Private fields make it impossible for outer crates to construct `VerifiedAuth<T>`
/// without passing constant-time authentication bound to `(signer_addr, ots_leaf,
/// ReplayContext, payload.canonical_payload_digest())` (`CRIT-03`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedAuth<T> {
    payload: T,
    context: ReplayContext,
    signer_addr: [u8; 32],
    ots_leaf: u64,
    payload_digest: [u8; 32],
    auth_digest: [u8; 32],
}

impl<T: CanonicalAuthPayload> VerifiedAuth<T> {
    /// Verify `claimed_tag` against `(signer_key, signer_addr, ots_leaf, context,
    /// payload.canonical_payload_digest())` in constant time and mint a sealed
    /// [`VerifiedAuth<T>`] (`CRIT-03`).
    pub fn verify_and_mint(
        payload: T,
        context: ReplayContext,
        expected_domain: DomainTag,
        signer_addr: [u8; 32],
        signer_key: &[u8; 32],
        ots_leaf: u64,
        claimed_tag: &[u8; 32],
    ) -> Result<Self, ProofTokenError> {
        if context.domain != expected_domain {
            return Err(ProofTokenError::InvalidDomain);
        }
        let derived_addr = derive_signer_addr(signer_key);
        if !ct_eq_32(&derived_addr, &signer_addr) {
            return Err(ProofTokenError::SignerAddressMismatch);
        }
        let payload_digest = payload.canonical_payload_digest();
        let expected =
            compute_keyed_auth_tag(signer_key, &signer_addr, ots_leaf, &context, &payload_digest);
        if !ct_eq_32(&expected, claimed_tag) {
            return Err(ProofTokenError::AuthenticationFailed);
        }
        Ok(Self {
            payload,
            context,
            signer_addr,
            ots_leaf,
            payload_digest,
            auth_digest: expected,
        })
    }
}

impl<T> VerifiedAuth<T> {
    #[inline(always)]
    pub const fn payload(&self) -> &T {
        &self.payload
    }

    #[inline(always)]
    pub const fn context(&self) -> ReplayContext {
        self.context
    }

    #[inline(always)]
    pub const fn signer_addr(&self) -> [u8; 32] {
        self.signer_addr
    }

    #[inline(always)]
    pub const fn ots_leaf(&self) -> u64 {
        self.ots_leaf
    }

    #[inline(always)]
    pub const fn payload_digest(&self) -> [u8; 32] {
        self.payload_digest
    }

    #[inline(always)]
    pub const fn auth_digest(&self) -> [u8; 32] {
        self.auth_digest
    }

    #[inline(always)]
    pub fn into_payload(self) -> T {
        self.payload
    }
}

/// Sealed proof-carrying batch commitment representing a batch of verified Express
/// transactions bound to a single `ReplayContext` and deterministic SHA3-256 `tx_root`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedAuthBatch {
    context: ReplayContext,
    tx_count: usize,
    tx_root: [u8; 32],
    batch_signer_addr: [u8; 32],
}

impl VerifiedAuthBatch {
    /// Verify a batch authenticator over `(context, tx_count, tx_root)` and mint a sealed
    /// [`VerifiedAuthBatch`].
    pub fn verify_and_mint(
        context: ReplayContext,
        tx_count: usize,
        tx_root: [u8; 32],
        batch_key: &[u8; 32],
        claimed_tag: &[u8; 32],
    ) -> Result<Self, ProofTokenError> {
        if context.domain != DomainTag::ExpressTxAuth {
            return Err(ProofTokenError::InvalidDomain);
        }
        let mut h = Sha3_256::new();
        h.update(b"VRNM-AUTH-BATCH-V1");
        h.update(&(tx_count as u64).to_le_bytes());
        h.update(&tx_root);
        let batch_digest = h.finalize();
        let batch_signer_addr = derive_signer_addr(batch_key);
        let expected =
            compute_keyed_auth_tag(batch_key, &batch_signer_addr, 0, &context, &batch_digest);
        if !ct_eq_32(&expected, claimed_tag) {
            return Err(ProofTokenError::AuthenticationFailed);
        }
        Ok(Self {
            context,
            tx_count,
            tx_root,
            batch_signer_addr,
        })
    }

    #[inline(always)]
    pub const fn context(&self) -> ReplayContext {
        self.context
    }

    #[inline(always)]
    pub const fn tx_count(&self) -> usize {
        self.tx_count
    }

    #[inline(always)]
    pub const fn tx_root(&self) -> [u8; 32] {
        self.tx_root
    }

    #[inline(always)]
    pub const fn batch_signer_addr(&self) -> [u8; 32] {
        self.batch_signer_addr
    }
}

/// A single validator's signed vote entry passed to [`VerifiedQuorumCert::verify_and_mint`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuorumVoteInput {
    pub validator_id: u64,
    pub tag: [u8; 32],
}

/// Sealed phase-typed Quorum Certificate (`PhasePrepare`, `PhaseCommit`,
/// `PhaseHeaderFinality`, `PhaseShieldWithdraw`, or `PhaseTurnstileAudit`).
///
/// Private fields prevent outer code from forging a QC without presenting `>= params.threshold`
/// distinct valid committee votes from canonical sorted `committee_keys` whose Merkle root
/// matches `committee_root` (`CRIT-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedQuorumCert<P: QcPhase> {
    context: ReplayContext,
    height: u64,
    view: u64,
    digest: [u8; 32],
    signer_count: usize,
    params: BftParams,
    committee_root: [u8; 32],
    _phase: PhantomData<P>,
}

impl<P: QcPhase> VerifiedQuorumCert<P> {
    /// Verify `committee_keys` against `committee_root`, then verify `votes` against
    /// `committee_keys` and BFT safety `params`, minting a sealed `VerifiedQuorumCert<P>`
    /// iff `votes.len() >= params.threshold` with strictly distinct in-range validator IDs
    /// and valid constant-time vote authenticators (`CRIT-03`).
    pub fn verify_and_mint(
        context: ReplayContext,
        height: u64,
        view: u64,
        digest: [u8; 32],
        committee_root: [u8; 32],
        params: BftParams,
        committee_keys: &[[u8; 32]],
        votes: &[QuorumVoteInput],
    ) -> Result<Self, ProofTokenError> {
        if context.domain != P::EXPECTED_DOMAIN {
            return Err(ProofTokenError::InvalidDomain);
        }
        if !params.is_valid() || committee_keys.len() != params.committee_size {
            return Err(ProofTokenError::InvalidCommittee(
                BftSmError::InvalidCommitteeSize,
            ));
        }
        validate_canonical_committee(committee_keys)?;
        let computed_root = compute_committee_root(committee_keys);
        if !ct_eq_32(&computed_root, &committee_root) {
            return Err(ProofTokenError::CommitteeRootMismatch);
        }
        if votes.len() < params.threshold || votes.len() > params.committee_size {
            return Err(ProofTokenError::QuorumNotMet);
        }

        let mut i = 0usize;
        while i < votes.len() {
            let vid = votes[i].validator_id as usize;
            if vid >= committee_keys.len() {
                return Err(ProofTokenError::InvalidValidatorId);
            }
            let mut j = 0usize;
            while j < i {
                if votes[j].validator_id == votes[i].validator_id {
                    return Err(ProofTokenError::DuplicateSigner);
                }
                j += 1;
            }
            let expected = compute_qc_vote_tag(
                &committee_keys[vid],
                &context,
                height,
                view,
                &digest,
                &committee_root,
            );
            if !ct_eq_32(&expected, &votes[i].tag) {
                return Err(ProofTokenError::AuthenticationFailed);
            }
            i += 1;
        }

        Ok(Self {
            context,
            height,
            view,
            digest,
            signer_count: votes.len(),
            params,
            committee_root,
            _phase: PhantomData,
        })
    }

    #[inline(always)]
    pub const fn context(&self) -> ReplayContext {
        self.context
    }

    #[inline(always)]
    pub const fn height(&self) -> u64 {
        self.height
    }

    #[inline(always)]
    pub const fn view(&self) -> u64 {
        self.view
    }

    #[inline(always)]
    pub const fn digest(&self) -> [u8; 32] {
        self.digest
    }

    #[inline(always)]
    pub const fn signer_count(&self) -> usize {
        self.signer_count
    }

    #[inline(always)]
    pub const fn bft_params(&self) -> BftParams {
        self.params
    }

    #[inline(always)]
    pub const fn committee_root(&self) -> [u8; 32] {
        self.committee_root
    }
}

/// Sealed fresh-nonce `BootStatusAck` signed by an active committee validator (`CRIT-R2-04`,
/// `CRIT-03`).
///
/// Bound strictly to `DomainTag::BootStatusAck`, local `active_committee_root` (verified
/// against canonical sorted `committee_keys` or a [`CommitteeMerkleProof`]), and the booting
/// node's fresh `boot_nonce` (defeating 2-Sybil stale historical QC replay and key-root forgery).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BootStatusAck {
    validator_id: u64,
    context: ReplayContext,
    boot_nonce: [u8; 32],
    peer_tip_height: u64,
    peer_tip_qc_hash: [u8; 32],
    committee_root: [u8; 32],
}

impl BootStatusAck {
    /// Verify an active-committee validator's fresh-nonce `BootStatusAck` against the full
    /// canonical sorted `committee_keys` (cryptographically verified against `committee_root`)
    /// and mint the sealed token (`CRIT-03`).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_and_mint(
        validator_id: u64,
        context: ReplayContext,
        boot_nonce: [u8; 32],
        peer_tip_height: u64,
        peer_tip_qc_hash: [u8; 32],
        committee_root: [u8; 32],
        committee_keys: &[[u8; 32]],
        claimed_tag: &[u8; 32],
    ) -> Result<Self, ProofTokenError> {
        if context.domain != DomainTag::BootStatusAck {
            return Err(ProofTokenError::InvalidDomain);
        }
        validate_canonical_committee(committee_keys)?;
        let vid = validator_id as usize;
        if vid >= committee_keys.len() {
            return Err(ProofTokenError::InvalidValidatorId);
        }
        let computed_root = compute_committee_root(committee_keys);
        if !ct_eq_32(&computed_root, &committee_root) {
            return Err(ProofTokenError::CommitteeRootMismatch);
        }
        let expected = compute_boot_ack_tag(
            &committee_keys[vid],
            &context,
            validator_id,
            &boot_nonce,
            peer_tip_height,
            &peer_tip_qc_hash,
            &committee_root,
        );
        if !ct_eq_32(&expected, claimed_tag) {
            return Err(ProofTokenError::AuthenticationFailed);
        }
        Ok(Self {
            validator_id,
            context,
            boot_nonce,
            peer_tip_height,
            peer_tip_qc_hash,
            committee_root,
        })
    }

    /// Verify an active-committee validator's fresh-nonce `BootStatusAck` using a compact
    /// [`CommitteeMerkleProof`] authenticating `(validator_id, validator_key)` against
    /// `committee_root` (`CRIT-03`).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_and_mint_with_proof(
        validator_id: u64,
        context: ReplayContext,
        boot_nonce: [u8; 32],
        peer_tip_height: u64,
        peer_tip_qc_hash: [u8; 32],
        committee_root: [u8; 32],
        committee_size: usize,
        validator_key: &[u8; 32],
        proof: &CommitteeMerkleProof,
        claimed_tag: &[u8; 32],
    ) -> Result<Self, ProofTokenError> {
        if context.domain != DomainTag::BootStatusAck {
            return Err(ProofTokenError::InvalidDomain);
        }
        verify_committee_merkle_proof(
            validator_id,
            validator_key,
            committee_size,
            proof,
            &committee_root,
        )?;
        let expected = compute_boot_ack_tag(
            validator_key,
            &context,
            validator_id,
            &boot_nonce,
            peer_tip_height,
            &peer_tip_qc_hash,
            &committee_root,
        );
        if !ct_eq_32(&expected, claimed_tag) {
            return Err(ProofTokenError::AuthenticationFailed);
        }
        Ok(Self {
            validator_id,
            context,
            boot_nonce,
            peer_tip_height,
            peer_tip_qc_hash,
            committee_root,
        })
    }

    #[inline(always)]
    pub const fn validator_id(&self) -> u64 {
        self.validator_id
    }

    #[inline(always)]
    pub const fn context(&self) -> ReplayContext {
        self.context
    }

    #[inline(always)]
    pub const fn boot_nonce(&self) -> [u8; 32] {
        self.boot_nonce
    }

    #[inline(always)]
    pub const fn peer_tip_height(&self) -> u64 {
        self.peer_tip_height
    }

    #[inline(always)]
    pub const fn peer_tip_qc_hash(&self) -> [u8; 32] {
        self.peer_tip_qc_hash
    }

    #[inline(always)]
    pub const fn committee_root(&self) -> [u8; 32] {
        self.committee_root
    }
}

/// Boot catch-up quorum requirement (`CRIT-R2-04`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BootQuorumMode {
    /// Normal single-node rejoin: requires `>= f + 1` distinct active-committee acks
    /// (guaranteeing at least 1 honest active validator).
    ActiveCommitteeCatchUp,
    /// Coordinated total-network restart: requires `>= 2f + 1` distinct active-committee acks
    /// (guaranteeing at least `f + 1` honest validators at the true network tip).
    CoordinatedTotalRestart,
}

/// Verify a set of sealed [`BootStatusAck`] tokens against `(params, expected_chain_id,
/// expected_boot_nonce, expected_committee_root)` and return the maximum reported tip height.
pub fn verify_boot_ack_quorum(
    acks: &[BootStatusAck],
    params: BftParams,
    mode: BootQuorumMode,
    expected_chain_id: u64,
    expected_boot_nonce: &[u8; 32],
    expected_committee_root: &[u8; 32],
) -> Result<u64, ProofTokenError> {
    if !params.is_valid() {
        return Err(ProofTokenError::InvalidCommittee(
            BftSmError::InvalidCommitteeSize,
        ));
    }
    let required = match mode {
        BootQuorumMode::ActiveCommitteeCatchUp => params.max_faults + 1,
        BootQuorumMode::CoordinatedTotalRestart => 2 * params.max_faults + 1,
    };
    if acks.len() < required || acks.len() > params.committee_size {
        return Err(ProofTokenError::QuorumNotMet);
    }

    let mut max_tip = 0u64;
    let mut i = 0usize;
    while i < acks.len() {
        let ack = &acks[i];
        if (ack.validator_id as usize) >= params.committee_size {
            return Err(ProofTokenError::InvalidValidatorId);
        }
        if ack.context.chain_id != expected_chain_id
            || ack.context.domain != DomainTag::BootStatusAck
            || !ct_eq_32(&ack.boot_nonce, expected_boot_nonce)
            || !ct_eq_32(&ack.committee_root, expected_committee_root)
        {
            return Err(ProofTokenError::BootAckMismatch);
        }
        let mut j = 0usize;
        while j < i {
            if acks[j].validator_id == ack.validator_id {
                return Err(ProofTokenError::DuplicateSigner);
            }
            j += 1;
        }
        if ack.peer_tip_height > max_tip {
            max_tip = ack.peer_tip_height;
        }
        i += 1;
    }
    Ok(max_tip)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bft_sm::compute_bft_params;

    #[test]
    fn test_qc_and_boot_ack_quorum_verification_and_root_binding() {
        let params = compute_bft_params(4).unwrap(); // N=4, f=1, t=3
        let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
        let comm_root = compute_committee_root(&keys);
        let ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BftHeaderFinality);
        let digest = [0xABu8; 32];

        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                tag: compute_qc_vote_tag(&keys[0], &ctx, 1, 0, &digest, &comm_root),
            },
            QuorumVoteInput {
                validator_id: 1,
                tag: compute_qc_vote_tag(&keys[1], &ctx, 1, 0, &digest, &comm_root),
            },
            QuorumVoteInput {
                validator_id: 2,
                tag: compute_qc_vote_tag(&keys[2], &ctx, 1, 0, &digest, &comm_root),
            },
        ];

        let qc = VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
            ctx, 1, 0, digest, comm_root, params, &keys, &votes,
        )
        .unwrap();
        assert_eq!(qc.digest(), digest);
        assert_eq!(qc.signer_count(), 3);
        assert_eq!(qc.bft_params(), params);

        // CRIT-03: Forged attacker keys against target committee_root MUST be rejected!
        let attacker_keys = [[0x10u8; 32], [0x20u8; 32], [0x30u8; 32], [0x40u8; 32]];
        let attacker_votes = [
            QuorumVoteInput {
                validator_id: 0,
                tag: compute_qc_vote_tag(&attacker_keys[0], &ctx, 1, 0, &digest, &comm_root),
            },
            QuorumVoteInput {
                validator_id: 1,
                tag: compute_qc_vote_tag(&attacker_keys[1], &ctx, 1, 0, &digest, &comm_root),
            },
            QuorumVoteInput {
                validator_id: 2,
                tag: compute_qc_vote_tag(&attacker_keys[2], &ctx, 1, 0, &digest, &comm_root),
            },
        ];
        assert_eq!(
            VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
                ctx,
                1,
                0,
                digest,
                comm_root,
                params,
                &attacker_keys,
                &attacker_votes,
            ),
            Err(ProofTokenError::CommitteeRootMismatch)
        );

        // Duplicate signer rejected!
        let dup_votes = [votes[0], votes[0], votes[2]];
        assert_eq!(
            VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
                ctx, 1, 0, digest, comm_root, params, &keys, &dup_votes
            ),
            Err(ProofTokenError::DuplicateSigner)
        );

        // BootStatusAck >= f+1 (2 of 4) active catch-up & >= 2f+1 (3 of 4) total restart.
        let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
        let nonce = [0x77u8; 32];
        // Forged BootStatusAck with attacker keys against target comm_root MUST fail!
        assert_eq!(
            BootStatusAck::verify_and_mint(
                0,
                boot_ctx,
                nonce,
                10,
                digest,
                comm_root,
                &attacker_keys,
                &compute_boot_ack_tag(
                    &attacker_keys[0],
                    &boot_ctx,
                    0,
                    &nonce,
                    10,
                    &digest,
                    &comm_root,
                ),
            ),
            Err(ProofTokenError::CommitteeRootMismatch)
        );

        let a0 = BootStatusAck::verify_and_mint(
            0,
            boot_ctx,
            nonce,
            10,
            digest,
            comm_root,
            &keys,
            &compute_boot_ack_tag(&keys[0], &boot_ctx, 0, &nonce, 10, &digest, &comm_root),
        )
        .unwrap();
        let proof1 = build_committee_merkle_proof(&keys, 1).unwrap();
        let a1 = BootStatusAck::verify_and_mint_with_proof(
            1,
            boot_ctx,
            nonce,
            12,
            digest,
            comm_root,
            keys.len(),
            &keys[1],
            &proof1,
            &compute_boot_ack_tag(&keys[1], &boot_ctx, 1, &nonce, 12, &digest, &comm_root),
        )
        .unwrap();
        let a2 = BootStatusAck::verify_and_mint(
            2,
            boot_ctx,
            nonce,
            12,
            digest,
            comm_root,
            &keys,
            &compute_boot_ack_tag(&keys[2], &boot_ctx, 2, &nonce, 12, &digest, &comm_root),
        )
        .unwrap();

        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                &nonce,
                &comm_root
            ),
            Ok(12)
        );
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1],
                params,
                BootQuorumMode::CoordinatedTotalRestart,
                1,
                &nonce,
                &comm_root
            ),
            Err(ProofTokenError::QuorumNotMet)
        );
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1, a2],
                params,
                BootQuorumMode::CoordinatedTotalRestart,
                1,
                &nonce,
                &comm_root
            ),
            Ok(12)
        );
    }

    #[test]
    fn test_verified_auth_binds_signer_addr_ots_leaf_context_and_payload() {
        let key = [0x42u8; 32];
        let addr = derive_signer_addr(&key);
        let ctx = ReplayContext::new(1, 2, 5, 0, DomainTag::ExpressTxAuth);
        let payload = [0x99u8; 32];
        let pdig = payload.canonical_payload_digest();
        let tag = compute_keyed_auth_tag(&key, &addr, 7, &ctx, &pdig);

        let auth = VerifiedAuth::verify_and_mint(
            payload,
            ctx,
            DomainTag::ExpressTxAuth,
            addr,
            &key,
            7,
            &tag,
        )
        .unwrap();
        assert_eq!(auth.signer_addr(), addr);
        assert_eq!(auth.ots_leaf(), 7);
        assert_eq!(auth.payload_digest(), pdig);

        // Wrong ots_leaf MUST fail authentication!
        assert_eq!(
            VerifiedAuth::verify_and_mint(
                payload,
                ctx,
                DomainTag::ExpressTxAuth,
                addr,
                &key,
                8,
                &tag,
            ),
            Err(ProofTokenError::AuthenticationFailed)
        );

        // Wrong signer_addr MUST fail SignerAddressMismatch!
        assert_eq!(
            VerifiedAuth::verify_and_mint(
                payload,
                ctx,
                DomainTag::ExpressTxAuth,
                [0x00u8; 32],
                &key,
                7,
                &tag,
            ),
            Err(ProofTokenError::SignerAddressMismatch)
        );

        // Mutated payload MUST fail authentication!
        let mut bad_payload = payload;
        bad_payload[0] ^= 1;
        assert_eq!(
            VerifiedAuth::verify_and_mint(
                bad_payload,
                ctx,
                DomainTag::ExpressTxAuth,
                addr,
                &key,
                7,
                &tag,
            ),
            Err(ProofTokenError::AuthenticationFailed)
        );
    }
}
