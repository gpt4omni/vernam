//! Sealed proof-carrying authentication, quorum-certificate, and boot-status tokens
//! (`#![no_std]`, `#![forbid(unsafe_code)]`).
//!
//! All constructors verify cryptographic binding to [`ReplayContext`] and BFT quorum
//! invariants; private fields prevent outer code from forging any token (`rustc E0451/E0603`).

use core::marker::PhantomData;

use crate::bft_sm::{BftParams, BftSmError};
use crate::domains::{DomainTag, ReplayContext};
use crate::keccak256::{Sha3_256, ct_eq_32};

/// Errors produced when verifying and minting proof-carrying tokens.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofTokenError {
    /// Provided `ReplayContext` domain did not match the token's required `DomainTag`.
    InvalidDomain,
    /// Authentication tag or digest failed constant-time verification.
    AuthenticationFailed,
    /// BFT committee parameters failed validation.
    InvalidCommittee(BftSmError),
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

/// Trait implemented strictly by the four sealed QC phases.
pub trait QcPhase: sealed::QcPhaseSealed {}
impl QcPhase for PhasePrepare {}
impl QcPhase for PhaseCommit {}
impl QcPhase for PhaseHeaderFinality {}
impl QcPhase for PhaseShieldWithdraw {}

/// Compute the canonical keyed SHA3-256 authenticator tag for `(key, ctx, payload_bytes)`.
pub fn compute_keyed_auth_tag(
    signer_key: &[u8; 32],
    ctx: &ReplayContext,
    payload_bytes: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-AUTH-V1");
    h.update(signer_key);
    h.update(&ctx.to_canonical_bytes());
    h.update(&(payload_bytes.len() as u64).to_le_bytes());
    h.update(payload_bytes);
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
/// without passing constant-time authentication bound to `ReplayContext`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedAuth<T> {
    payload: T,
    context: ReplayContext,
    signer_addr: [u8; 32],
    ots_leaf: u64,
    auth_digest: [u8; 32],
}

impl<T> VerifiedAuth<T> {
    /// Verify `claimed_tag` against `(signer_key, context, payload_bytes)` in constant time
    /// and mint a sealed [`VerifiedAuth<T>`].
    pub fn verify_and_mint(
        payload: T,
        context: ReplayContext,
        expected_domain: DomainTag,
        signer_addr: [u8; 32],
        signer_key: &[u8; 32],
        ots_leaf: u64,
        payload_bytes: &[u8],
        claimed_tag: &[u8; 32],
    ) -> Result<Self, ProofTokenError> {
        if context.domain != expected_domain {
            return Err(ProofTokenError::InvalidDomain);
        }
        let expected = compute_keyed_auth_tag(signer_key, &context, payload_bytes);
        if !ct_eq_32(&expected, claimed_tag) {
            return Err(ProofTokenError::AuthenticationFailed);
        }
        Ok(Self {
            payload,
            context,
            signer_addr,
            ots_leaf,
            auth_digest: expected,
        })
    }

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
        let mut msg = [0u8; 40];
        msg[..8].copy_from_slice(&(tx_count as u64).to_le_bytes());
        msg[8..40].copy_from_slice(&tx_root);
        let expected = compute_keyed_auth_tag(batch_key, &context, &msg);
        if !ct_eq_32(&expected, claimed_tag) {
            return Err(ProofTokenError::AuthenticationFailed);
        }
        Ok(Self {
            context,
            tx_count,
            tx_root,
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
}

/// A single validator's signed vote entry passed to [`VerifiedQuorumCert::verify_and_mint`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuorumVoteInput {
    pub validator_id: u64,
    pub tag: [u8; 32],
}

/// Sealed phase-typed Quorum Certificate (`PhasePrepare`, `PhaseCommit`,
/// `PhaseHeaderFinality`, or `PhaseShieldWithdraw`).
///
/// Private fields prevent outer code from forging a QC without presenting `>= params.threshold`
/// distinct valid committee votes bound to `(context, height, view, digest, committee_root)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedQuorumCert<P: QcPhase> {
    context: ReplayContext,
    height: u64,
    view: u64,
    digest: [u8; 32],
    signer_count: usize,
    committee_root: [u8; 32],
    _phase: PhantomData<P>,
}

impl<P: QcPhase> VerifiedQuorumCert<P> {
    /// Verify `votes` against `committee_keys` and BFT safety `params`, minting a sealed
    /// `VerifiedQuorumCert<P>` iff `votes.len() >= params.threshold` with strictly distinct
    /// in-range validator IDs and valid constant-time vote authenticators.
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
    pub const fn committee_root(&self) -> [u8; 32] {
        self.committee_root
    }
}

/// Sealed fresh-nonce `BootStatusAck` signed by an active committee validator (`CRIT-R2-04`).
///
/// Bound strictly to `DomainTag::BootStatusAck`, local `active_committee_root`, and
/// the booting node's fresh `boot_nonce` (defeating 2-Sybil stale historical QC replay).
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
    /// Verify an active-committee validator's fresh-nonce `BootStatusAck` and mint the sealed token.
    pub fn verify_and_mint(
        validator_id: u64,
        context: ReplayContext,
        boot_nonce: [u8; 32],
        peer_tip_height: u64,
        peer_tip_qc_hash: [u8; 32],
        committee_root: [u8; 32],
        validator_key: &[u8; 32],
        claimed_tag: &[u8; 32],
    ) -> Result<Self, ProofTokenError> {
        if context.domain != DomainTag::BootStatusAck {
            return Err(ProofTokenError::InvalidDomain);
        }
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
    fn test_qc_and_boot_ack_quorum_verification() {
        let params = compute_bft_params(4).unwrap(); // N=4, f=1, t=3
        let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
        let ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BftHeaderFinality);
        let digest = [0xABu8; 32];
        let comm_root = [0xCDu8; 32];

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
        let a0 = BootStatusAck::verify_and_mint(
            0,
            boot_ctx,
            nonce,
            10,
            digest,
            comm_root,
            &keys[0],
            &compute_boot_ack_tag(&keys[0], &boot_ctx, 0, &nonce, 10, &digest, &comm_root),
        )
        .unwrap();
        let a1 = BootStatusAck::verify_and_mint(
            1,
            boot_ctx,
            nonce,
            12,
            digest,
            comm_root,
            &keys[1],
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
            &keys[2],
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
}
