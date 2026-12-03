//! Sealed asymmetric post-quantum proof-carrying authentication, quorum-certificate, and
//! boot-status tokens (`#![no_std]`, `#![forbid(unsafe_code)]`, ZERO heap allocations).
//!
//! Security model (`CRIT-04`, `HIGH-05`):
//! - Genuine asymmetric hash-based signatures (SHA3-256 WOTS+ `w = 16`, `67` chains +
//!   domain-separated Merkle authentication tree up to depth `MAX_OTS_MERKLE_DEPTH = 16`).
//! - Private signing keys ([`PqSignerKey`]) are opaque, `!Copy`, `!Clone`, and volatile-zeroized
//!   on `Drop`; they are NEVER passed to any verifier.
//! - All verifiers ([`VerifiedAuth::verify_and_mint`], [`VerifiedAuthBatch::verify_and_mint`],
//!   [`VerifiedQuorumCert::verify_and_mint`], [`BootStatusAck::verify_and_mint`],
//!   [`BootStatusAck::verify_and_mint_with_proof`]) accept ONLY 32-byte public commitment roots
//!   and [`PqSignature`] values, so no verifier or single compromised validator holding
//!   `committee_pubkeys` can ever forge another validator's vote or any user's transaction.

use core::fmt;
use core::marker::PhantomData;

use vernam_mem::volatile_zero_bytes;

use crate::bft_sm::{BftParams, BftSmError};
use crate::domains::{DomainTag, ReplayContext};
use crate::keccak256::{Sha3_256, ct_eq_32, sha3_256};

/// Maximum committee size supported by the zero-alloc stack Merkle tree (`2^6 = 64`).
pub const MAX_COMMITTEE_MERKLE: usize = 64;

/// Maximum sibling depth for [`CommitteeMerkleProof`] (`log2(MAX_COMMITTEE_MERKLE)`).
pub const MAX_COMMITTEE_MERKLE_DEPTH: usize = 6;

/// WOTS+ (`w = 16`, `n = 32`) total hash chains: `64` message nibbles + `3` checksum nibbles.
pub const WOTS_CHAINS: usize = 67;

/// WOTS+ Winternitz parameter `w = 16` (`15` maximum hash steps per chain).
pub const WOTS_MAX_STEP: u8 = 15;

/// Maximum Merkle tree height supported by [`PqSignerKey`] / [`PqSignature`] (`2^16 = 65,536` leaves).
pub const MAX_OTS_MERKLE_DEPTH: usize = 16;

/// Default Merkle tree height (`2^4 = 16` leaves) for fast zero-alloc OTS key generation.
pub const DEFAULT_OTS_TREE_HEIGHT: u8 = 4;

/// Errors produced when signing, verifying, and minting proof-carrying tokens.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofTokenError {
    /// Provided `ReplayContext` domain did not match the token's required `DomainTag`.
    InvalidDomain,
    /// Asymmetric WOTS+ Merkle signature failed constant-time verification.
    AuthenticationFailed,
    /// BFT committee parameters failed validation.
    InvalidCommittee(BftSmError),
    /// Committee public key list was empty, unsorted, or contained duplicate pubkeys.
    CommitteeNotCanonical,
    /// Provided committee public keys or Merkle proof did not match `committee_root`.
    CommitteeRootMismatch,
    /// Claimed `signer_addr` did not match `derive_signer_addr(signer_pubkey)`.
    SignerAddressMismatch,
    /// Signer count did not satisfy the required threshold (`>= t`, `>= f+1`, or `>= 2f+1`).
    QuorumNotMet,
    /// Duplicate validator ID appeared in a quorum certificate or boot-ack set.
    DuplicateSigner,
    /// Validator ID exceeded committee bounds (`>= committee_size`).
    InvalidValidatorId,
    /// One or more boot acks carried a mismatched `chain_id`, `shard_id`, `boot_nonce`,
    /// `committee_root`, or conflicting `peer_tip_qc_hash` (`HIGH-05`).
    BootAckMismatch,
    /// Batch exceeded maximum static verification capacity or was empty.
    InvalidBatch,
    /// OTS Merkle tree height exceeded `MAX_OTS_MERKLE_DEPTH`.
    InvalidTreeHeight,
    /// OTS leaf index exceeded `2^tree_height` or did not match signature leaf index.
    LeafIndexOutOfRange,
}

// ============================================================================
// Asymmetric Post-Quantum SHA3-256 WOTS+ Merkle Signatures (`CRIT-04`)
// ============================================================================

fn wots_nibbles(msg_digest: &[u8; 32]) -> [u8; WOTS_CHAINS] {
    let mut nibbles = [0u8; WOTS_CHAINS];
    let mut csum: u16 = 0;
    let mut i = 0usize;
    while i < 32 {
        let hi = (msg_digest[i] >> 4) & 0x0F;
        let lo = msg_digest[i] & 0x0F;
        nibbles[2 * i] = hi;
        nibbles[2 * i + 1] = lo;
        csum += (WOTS_MAX_STEP as u16) - (hi as u16);
        csum += (WOTS_MAX_STEP as u16) - (lo as u16);
        i += 1;
    }
    nibbles[64] = ((csum >> 8) & 0x0F) as u8;
    nibbles[65] = ((csum >> 4) & 0x0F) as u8;
    nibbles[66] = (csum & 0x0F) as u8;
    nibbles
}

fn derive_pk_salt(seed: &[u8; 32], tree_height: u8) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-PQ-SALT-V1");
    h.update(seed);
    h.update(&[tree_height]);
    h.finalize()
}

fn derive_wots_sk_elem(seed: &[u8; 32], leaf_index: u64, chain_idx: u8) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-WOTS-SK-V1");
    h.update(seed);
    h.update(&leaf_index.to_le_bytes());
    h.update(&[chain_idx]);
    h.finalize()
}

fn wots_chain_step(
    pk_salt: &[u8; 32],
    leaf_index: u64,
    chain_idx: u8,
    step_idx: u8,
    val: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-WOTS-F-V1");
    h.update(pk_salt);
    h.update(&leaf_index.to_le_bytes());
    h.update(&[chain_idx, step_idx]);
    h.update(val);
    h.finalize()
}

fn wots_chain_advance(
    pk_salt: &[u8; 32],
    leaf_index: u64,
    chain_idx: u8,
    start_step: u8,
    end_step: u8,
    mut elem: [u8; 32],
) -> [u8; 32] {
    let mut s = start_step;
    while s < end_step {
        elem = wots_chain_step(pk_salt, leaf_index, chain_idx, s, &elem);
        s += 1;
    }
    elem
}

fn compute_wots_leaf_hash_from_tips(
    pk_salt: &[u8; 32],
    tree_height: u8,
    leaf_index: u64,
    tips: &[[u8; 32]; WOTS_CHAINS],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-WOTS-LEAF-V1");
    h.update(pk_salt);
    h.update(&[tree_height]);
    h.update(&leaf_index.to_le_bytes());
    let mut c = 0usize;
    while c < WOTS_CHAINS {
        h.update(&tips[c]);
        c += 1;
    }
    h.finalize()
}

fn compute_wots_leaf_hash(
    seed: &[u8; 32],
    pk_salt: &[u8; 32],
    tree_height: u8,
    leaf_index: u64,
) -> [u8; 32] {
    let mut tips = [[0u8; 32]; WOTS_CHAINS];
    let mut c = 0usize;
    while c < WOTS_CHAINS {
        let mut sk = derive_wots_sk_elem(seed, leaf_index, c as u8);
        tips[c] = wots_chain_advance(pk_salt, leaf_index, c as u8, 0, WOTS_MAX_STEP, sk);
        volatile_zero_bytes(&mut sk);
        c += 1;
    }
    compute_wots_leaf_hash_from_tips(pk_salt, tree_height, leaf_index, &tips)
}

fn ots_merkle_node_hash(
    pk_salt: &[u8; 32],
    level: u8,
    parent_idx: u64,
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-OTS-NODE-V1");
    h.update(pk_salt);
    h.update(&[level]);
    h.update(&parent_idx.to_le_bytes());
    h.update(left);
    h.update(right);
    h.finalize()
}

fn compute_pq_public_key_root(
    tree_height: u8,
    pk_salt: &[u8; 32],
    merkle_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-PQ-PK-V1");
    h.update(&[tree_height]);
    h.update(pk_salt);
    h.update(merkle_root);
    h.finalize()
}

/// Iterative zero-alloc Treehash computing the Merkle root and optional authentication path
/// for `target_leaf` using strictly `O(tree_height)` stack memory.
fn treehash_root_and_path(
    seed: &[u8; 32],
    pk_salt: &[u8; 32],
    tree_height: u8,
    target_leaf: Option<u64>,
) -> ([u8; 32], [[u8; 32]; MAX_OTS_MERKLE_DEPTH]) {
    let total_leaves = 1u64 << tree_height;
    let mut stack_hash = [[0u8; 32]; MAX_OTS_MERKLE_DEPTH + 1];
    let mut stack_level = [0u8; MAX_OTS_MERKLE_DEPTH + 1];
    let mut stack_idx = [0u64; MAX_OTS_MERKLE_DEPTH + 1];
    let mut sp = 0usize;
    let mut auth_path = [[0u8; 32]; MAX_OTS_MERKLE_DEPTH];

    let mut leaf = 0u64;
    while leaf < total_leaves {
        let mut cur_hash = compute_wots_leaf_hash(seed, pk_salt, tree_height, leaf);
        let mut cur_level = 0u8;
        let mut cur_idx = leaf;

        if let Some(t) = target_leaf {
            if tree_height > 0 && cur_idx == (t ^ 1) {
                auth_path[0] = cur_hash;
            }
        }

        while sp > 0 && stack_level[sp - 1] == cur_level {
            sp -= 1;
            let left_hash = stack_hash[sp];
            let left_idx = stack_idx[sp];
            let parent_idx = left_idx >> 1;
            cur_hash = ots_merkle_node_hash(pk_salt, cur_level, parent_idx, &left_hash, &cur_hash);
            cur_level += 1;
            cur_idx = parent_idx;

            if let Some(t) = target_leaf {
                if cur_level < tree_height {
                    let target_at_level = t >> cur_level;
                    if cur_idx == (target_at_level ^ 1) {
                        auth_path[cur_level as usize] = cur_hash;
                    }
                }
            }
        }

        stack_hash[sp] = cur_hash;
        stack_level[sp] = cur_level;
        stack_idx[sp] = cur_idx;
        sp += 1;
        leaf += 1;
    }

    (stack_hash[0], auth_path)
}

/// Asymmetric post-quantum WOTS+ Merkle signature (`w = 16`, `67` SHA3-256 chains + Merkle
/// inclusion path up to `MAX_OTS_MERKLE_DEPTH = 16`) (`CRIT-04`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PqSignature {
    pub leaf_index: u64,
    pub tree_height: u8,
    pub pk_salt: [u8; 32],
    pub wots_chains: [[u8; 32]; WOTS_CHAINS],
    pub auth_path: [[u8; 32]; MAX_OTS_MERKLE_DEPTH],
}

/// Verify an asymmetric [`PqSignature`] over `msg_digest` against a 32-byte public key root
/// `expected_pubkey` in constant time (`CRIT-04`).
///
/// Requires ZERO private signing material!
pub fn verify_pq_signature(
    expected_pubkey: &[u8; 32],
    msg_digest: &[u8; 32],
    sig: &PqSignature,
) -> Result<(), ProofTokenError> {
    if (sig.tree_height as usize) > MAX_OTS_MERKLE_DEPTH {
        return Err(ProofTokenError::InvalidTreeHeight);
    }
    let max_leaves = 1u64 << sig.tree_height;
    if sig.leaf_index >= max_leaves {
        return Err(ProofTokenError::LeafIndexOutOfRange);
    }
    // F-07: Enforce canonical all-zero trailing unused `auth_path` slots so signatures
    // cannot carry non-canonical malleable garbage beyond `sig.tree_height`.
    let mut unused = sig.tree_height as usize;
    while unused < MAX_OTS_MERKLE_DEPTH {
        if !ct_eq_32(&sig.auth_path[unused], &[0u8; 32]) {
            return Err(ProofTokenError::AuthenticationFailed);
        }
        unused += 1;
    }

    let nibbles = wots_nibbles(msg_digest);
    let mut tips = [[0u8; 32]; WOTS_CHAINS];
    let mut c = 0usize;
    while c < WOTS_CHAINS {
        tips[c] = wots_chain_advance(
            &sig.pk_salt,
            sig.leaf_index,
            c as u8,
            nibbles[c],
            WOTS_MAX_STEP,
            sig.wots_chains[c],
        );
        c += 1;
    }

    let mut acc = compute_wots_leaf_hash_from_tips(
        &sig.pk_salt,
        sig.tree_height,
        sig.leaf_index,
        &tips,
    );
    let mut cur_idx = sig.leaf_index;
    let mut level = 0u8;
    while level < sig.tree_height {
        let sib = &sig.auth_path[level as usize];
        let parent_idx = cur_idx >> 1;
        acc = if (cur_idx & 1) == 0 {
            ots_merkle_node_hash(&sig.pk_salt, level, parent_idx, &acc, sib)
        } else {
            ots_merkle_node_hash(&sig.pk_salt, level, parent_idx, sib, &acc)
        };
        cur_idx = parent_idx;
        level += 1;
    }

    let computed_pk = compute_pq_public_key_root(sig.tree_height, &sig.pk_salt, &acc);
    if !ct_eq_32(&computed_pk, expected_pubkey) {
        return Err(ProofTokenError::AuthenticationFailed);
    }
    Ok(())
}

/// Private post-quantum WOTS+ Merkle signing key (`!Copy`, `!Clone`, volatile-zeroized on `Drop`).
///
/// Used ONLY by signers (validators / account holders) to produce [`PqSignature`] values.
/// Verifiers receive ONLY the 32-byte `public_key()` root (`CRIT-04`).
pub struct PqSignerKey {
    seed: [u8; 32],
    tree_height: u8,
    pk_salt: [u8; 32],
    public_key: [u8; 32],
}

impl PqSignerKey {
    /// Derive a post-quantum WOTS+ Merkle keypair from a private 32-byte `seed` and
    /// `tree_height` (`0..=MAX_OTS_MERKLE_DEPTH`).
    pub fn from_seed(seed: [u8; 32], tree_height: u8) -> Result<Self, ProofTokenError> {
        if (tree_height as usize) > MAX_OTS_MERKLE_DEPTH {
            return Err(ProofTokenError::InvalidTreeHeight);
        }
        let pk_salt = derive_pk_salt(&seed, tree_height);
        let (merkle_root, _) = treehash_root_and_path(&seed, &pk_salt, tree_height, None);
        let public_key = compute_pq_public_key_root(tree_height, &pk_salt, &merkle_root);
        Ok(Self {
            seed,
            tree_height,
            pk_salt,
            public_key,
        })
    }

    /// Derive a keypair using the default tree height (`DEFAULT_OTS_TREE_HEIGHT = 4`, 16 leaves).
    pub fn from_seed_default(seed: [u8; 32]) -> Result<Self, ProofTokenError> {
        Self::from_seed(seed, DEFAULT_OTS_TREE_HEIGHT)
    }

    /// Public 32-byte SHA3-256 Merkle root safe to publish to all verifiers and committees.
    #[inline(always)]
    pub const fn public_key(&self) -> [u8; 32] {
        self.public_key
    }

    /// Canonical 32-byte account signer address derived from `self.public_key()`.
    #[inline]
    pub fn signer_addr(&self) -> [u8; 32] {
        derive_signer_addr(&self.public_key)
    }

    #[inline(always)]
    pub const fn tree_height(&self) -> u8 {
        self.tree_height
    }

    #[inline(always)]
    pub const fn max_leaves(&self) -> u64 {
        1u64 << self.tree_height
    }

    /// Produce an asymmetric [`PqSignature`] over `msg_digest` using one-time leaf `leaf_index`.
    pub fn sign_digest(
        &self,
        leaf_index: u64,
        msg_digest: &[u8; 32],
    ) -> Result<PqSignature, ProofTokenError> {
        if leaf_index >= self.max_leaves() {
            return Err(ProofTokenError::LeafIndexOutOfRange);
        }
        let nibbles = wots_nibbles(msg_digest);
        let mut wots_chains = [[0u8; 32]; WOTS_CHAINS];
        let mut c = 0usize;
        while c < WOTS_CHAINS {
            let mut sk = derive_wots_sk_elem(&self.seed, leaf_index, c as u8);
            wots_chains[c] =
                wots_chain_advance(&self.pk_salt, leaf_index, c as u8, 0, nibbles[c], sk);
            volatile_zero_bytes(&mut sk);
            c += 1;
        }
        let (_, auth_path) =
            treehash_root_and_path(&self.seed, &self.pk_salt, self.tree_height, Some(leaf_index));
        Ok(PqSignature {
            leaf_index,
            tree_height: self.tree_height,
            pk_salt: self.pk_salt,
            wots_chains,
            auth_path,
        })
    }

    /// Sign a transaction authentication payload for [`VerifiedAuth::verify_and_mint`].
    pub fn sign_auth(
        &self,
        ots_leaf: u64,
        ctx: &ReplayContext,
        payload_digest: &[u8; 32],
    ) -> Result<PqSignature, ProofTokenError> {
        let signer_addr = self.signer_addr();
        let msg = compute_auth_message_digest(&signer_addr, ots_leaf, ctx, payload_digest);
        self.sign_digest(ots_leaf, &msg)
    }

    /// Sign a batch commitment for [`VerifiedAuthBatch::verify_and_mint`].
    pub fn sign_auth_batch(
        &self,
        leaf_index: u64,
        ctx: &ReplayContext,
        tx_count: usize,
        tx_root: &[u8; 32],
    ) -> Result<PqSignature, ProofTokenError> {
        let signer_addr = self.signer_addr();
        let msg = compute_auth_batch_digest(&signer_addr, leaf_index, ctx, tx_count, tx_root);
        self.sign_digest(leaf_index, &msg)
    }

    /// Sign a BFT quorum vote for [`VerifiedQuorumCert::verify_and_mint`], binding
    /// `validator_id` directly into the vote digest (`MEDIUM-01`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_qc_vote(
        &self,
        leaf_index: u64,
        ctx: &ReplayContext,
        validator_id: u64,
        height: u64,
        view: u64,
        digest: &[u8; 32],
        committee_root: &[u8; 32],
    ) -> Result<PqSignature, ProofTokenError> {
        let msg = compute_qc_vote_digest(ctx, validator_id, height, view, digest, committee_root);
        self.sign_digest(leaf_index, &msg)
    }

    /// Sign a fresh-nonce `BootStatusAck` for [`BootStatusAck::verify_and_mint`].
    #[allow(clippy::too_many_arguments)]
    pub fn sign_boot_ack(
        &self,
        leaf_index: u64,
        ctx: &ReplayContext,
        validator_id: u64,
        boot_nonce: &[u8; 32],
        peer_tip_height: u64,
        peer_tip_qc_hash: &[u8; 32],
        committee_root: &[u8; 32],
    ) -> Result<PqSignature, ProofTokenError> {
        let msg = compute_boot_ack_digest(
            ctx,
            validator_id,
            boot_nonce,
            peer_tip_height,
            peer_tip_qc_hash,
            committee_root,
        );
        self.sign_digest(leaf_index, &msg)
    }
}

impl Drop for PqSignerKey {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.seed);
    }
}

impl fmt::Debug for PqSignerKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PqSignerKey")
            .field("tree_height", &self.tree_height)
            .field("public_key", &self.public_key)
            .field("seed", &"[REDACTED]")
            .finish()
    }
}

// ============================================================================
// Sealed QC Phases & Canonical Auth Payloads
// ============================================================================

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
/// `payload` itself, preventing mismatched `payload` vs `payload_bytes` substitution.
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

/// Derive the canonical 32-byte signer address cryptographically bound to a 32-byte public key
/// (`signer_pubkey = PqSignerKey::public_key()`). NEVER pass private signing secrets!
pub fn derive_signer_addr(signer_pubkey: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-SIGNER-ADDR-V1");
    h.update(signer_pubkey);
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

/// Validate that `committee_pubkeys` is non-empty, strictly sorted in ascending lexicographical
/// order, and contains zero duplicate validator pubkeys.
pub fn validate_canonical_committee(committee_pubkeys: &[[u8; 32]]) -> Result<(), ProofTokenError> {
    if committee_pubkeys.is_empty() {
        return Err(ProofTokenError::CommitteeNotCanonical);
    }
    let mut i = 1usize;
    while i < committee_pubkeys.len() {
        if !key_lt(&committee_pubkeys[i - 1], &committee_pubkeys[i]) {
            return Err(ProofTokenError::CommitteeNotCanonical);
        }
        i += 1;
    }
    Ok(())
}

fn committee_leaf_hash(committee_size: usize, validator_id: u64, pubkey: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(&[0x00]);
    h.update(b"VRNM-COMM-LEAF-V1");
    h.update(&(committee_size as u64).to_le_bytes());
    h.update(&validator_id.to_le_bytes());
    h.update(pubkey);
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

/// Compute the canonical SHA3-256 Merkle root over the sorted committee public keys (`CRIT-04`).
///
/// For `1 <= committee_pubkeys.len() <= MAX_COMMITTEE_MERKLE` (64), sorts a stack copy in
/// ascending lexicographical order and folds a domain-separated binary SHA3-256 Merkle tree
/// binding `(committee_size, validator_id, pubkey)` at every leaf.
pub fn compute_committee_root(committee_pubkeys: &[[u8; 32]]) -> [u8; 32] {
    let n = committee_pubkeys.len();
    if n == 0 {
        return sha3_256(b"VRNM-COMMITTEE-EMPTY-V1");
    }
    if n <= MAX_COMMITTEE_MERKLE {
        let mut sorted = [[0u8; 32]; MAX_COMMITTEE_MERKLE];
        let mut i = 0usize;
        while i < n {
            sorted[i] = committee_pubkeys[i];
            i += 1;
        }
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
        // F-07: Zero-alloc order-independent canonical sorted hashing for `n > MAX_COMMITTEE_MERKLE`
        // using repeated `(key, original_idx)` minimum selection so unsorted slices produce the
        // exact same canonical root as ascending lexicographical order.
        let mut h = Sha3_256::new();
        h.update(b"VRNM-COMM-LARGE-V1");
        h.update(&(n as u64).to_le_bytes());
        let mut last_pair: Option<([u8; 32], usize)> = None;
        let mut out_idx = 0usize;
        while out_idx < n {
            let mut best: Option<([u8; 32], usize)> = None;
            let mut i = 0usize;
            while i < n {
                let k = committee_pubkeys[i];
                let after_last = match last_pair {
                    None => true,
                    Some((lk, li)) => key_lt(&lk, &k) || (ct_eq_32(&lk, &k) && i > li),
                };
                if after_last {
                    let is_better = match best {
                        None => true,
                        Some((bk, bi)) => key_lt(&k, &bk) || (ct_eq_32(&k, &bk) && i < bi),
                    };
                    if is_better {
                        best = Some((k, i));
                    }
                }
                i += 1;
            }
            if let Some((min_key, min_i)) = best {
                let leaf = committee_leaf_hash(n, out_idx as u64, &min_key);
                h.update(&leaf);
                last_pair = Some((min_key, min_i));
            }
            out_idx += 1;
        }
        h.finalize()
    }
}

/// Checked variant of [`compute_committee_root`] enforcing strictly ascending, non-empty,
/// duplicate-free canonical committee public keys via [`validate_canonical_committee`] (`F-07`).
pub fn compute_committee_root_checked(
    committee_pubkeys: &[[u8; 32]],
) -> Result<[u8; 32], ProofTokenError> {
    validate_canonical_committee(committee_pubkeys)?;
    Ok(compute_committee_root(committee_pubkeys))
}

/// Compact stack-only Merkle inclusion proof binding a single `(validator_id, validator_pubkey)`
/// to `committee_root`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CommitteeMerkleProof {
    pub siblings: [[u8; 32]; MAX_COMMITTEE_MERKLE_DEPTH],
    pub depth: usize,
}

/// Build a [`CommitteeMerkleProof`] for `validator_id` from canonical sorted `committee_pubkeys`.
pub fn build_committee_merkle_proof(
    committee_pubkeys: &[[u8; 32]],
    validator_id: u64,
) -> Result<CommitteeMerkleProof, ProofTokenError> {
    validate_canonical_committee(committee_pubkeys)?;
    let n = committee_pubkeys.len();
    let vid = usize::try_from(validator_id).map_err(|_| ProofTokenError::InvalidValidatorId)?;
    if n > MAX_COMMITTEE_MERKLE || vid >= n {
        return Err(ProofTokenError::InvalidValidatorId);
    }
    let mut level = [[0u8; 32]; MAX_COMMITTEE_MERKLE];
    let mut i = 0usize;
    while i < n {
        level[i] = committee_leaf_hash(n, i as u64, &committee_pubkeys[i]);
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

/// Verify a [`CommitteeMerkleProof`] binding `(validator_id, validator_pubkey, committee_size)`
/// against `expected_committee_root`.
pub fn verify_committee_merkle_proof(
    validator_id: u64,
    validator_pubkey: &[u8; 32],
    committee_size: usize,
    proof: &CommitteeMerkleProof,
    expected_committee_root: &[u8; 32],
) -> Result<(), ProofTokenError> {
    if committee_size == 0 || committee_size > MAX_COMMITTEE_MERKLE {
        return Err(ProofTokenError::CommitteeNotCanonical);
    }
    let vid = usize::try_from(validator_id).map_err(|_| ProofTokenError::InvalidValidatorId)?;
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
    let mut acc = committee_leaf_hash(committee_size, validator_id, validator_pubkey);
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

// ============================================================================
// Canonical Public Message Digests (Signed Asymmetrically via PqSignerKey)
// ============================================================================

/// Compute the canonical SHA3-256 message digest signed by a user's [`PqSignerKey`] for
/// [`VerifiedAuth<T>`] (`CRIT-04`).
pub fn compute_auth_message_digest(
    signer_addr: &[u8; 32],
    ots_leaf: u64,
    ctx: &ReplayContext,
    payload_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-PQ-AUTH-MSG-V1");
    h.update(signer_addr);
    h.update(&ots_leaf.to_le_bytes());
    h.update(&ctx.to_canonical_bytes());
    h.update(payload_digest);
    h.finalize()
}

/// Compute the canonical SHA3-256 message digest signed for [`VerifiedAuthBatch`].
pub fn compute_auth_batch_digest(
    batch_signer_addr: &[u8; 32],
    leaf_index: u64,
    ctx: &ReplayContext,
    tx_count: usize,
    tx_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-PQ-AUTH-BATCH-MSG-V1");
    h.update(batch_signer_addr);
    h.update(&leaf_index.to_le_bytes());
    h.update(&ctx.to_canonical_bytes());
    h.update(&(tx_count as u64).to_le_bytes());
    h.update(tx_root);
    h.finalize()
}

/// Compute the canonical SHA3-256 BFT vote message digest signed by each committee validator,
/// binding `validator_id` explicitly into the digest (`CRIT-04`, `MEDIUM-01`).
pub fn compute_qc_vote_digest(
    ctx: &ReplayContext,
    validator_id: u64,
    height: u64,
    view: u64,
    digest: &[u8; 32],
    committee_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-PQ-QC-VOTE-MSG-V2");
    h.update(&ctx.to_canonical_bytes());
    h.update(&validator_id.to_le_bytes());
    h.update(&height.to_le_bytes());
    h.update(&view.to_le_bytes());
    h.update(digest);
    h.update(committee_root);
    h.finalize()
}

/// Compute the canonical SHA3-256 `BootStatusAck` message digest signed by a committee validator
/// (`CRIT-04`, `HIGH-05`).
pub fn compute_boot_ack_digest(
    ctx: &ReplayContext,
    validator_id: u64,
    boot_nonce: &[u8; 32],
    peer_tip_height: u64,
    peer_tip_qc_hash: &[u8; 32],
    committee_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-PQ-BOOT-ACK-MSG-V1");
    h.update(&ctx.to_canonical_bytes());
    h.update(&validator_id.to_le_bytes());
    h.update(boot_nonce);
    h.update(&peer_tip_height.to_le_bytes());
    h.update(peer_tip_qc_hash);
    h.update(committee_root);
    h.finalize()
}

// ============================================================================
// Sealed Proof-Carrying Tokens
// ============================================================================

/// Sealed proof-carrying authentication token wrapping a verified payload `T`.
///
/// Private fields make it impossible for outer crates to construct `VerifiedAuth<T>`
/// without passing asymmetric WOTS+ Merkle signature verification bound to
/// `(signer_pubkey, signer_addr, ots_leaf, ReplayContext, payload.canonical_payload_digest())`
/// (`CRIT-04`).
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
    /// Verify asymmetric [`PqSignature`] against `(signer_pubkey, signer_addr, ots_leaf,
    /// context, payload.canonical_payload_digest())` and mint a sealed [`VerifiedAuth<T>`]
    /// (`CRIT-04`).
    pub fn verify_and_mint(
        payload: T,
        context: ReplayContext,
        expected_domain: DomainTag,
        signer_addr: [u8; 32],
        signer_pubkey: &[u8; 32],
        ots_leaf: u64,
        signature: &PqSignature,
    ) -> Result<Self, ProofTokenError> {
        if context.domain != expected_domain {
            return Err(ProofTokenError::InvalidDomain);
        }
        if signature.leaf_index != ots_leaf {
            return Err(ProofTokenError::LeafIndexOutOfRange);
        }
        let derived_addr = derive_signer_addr(signer_pubkey);
        if !ct_eq_32(&derived_addr, &signer_addr) {
            return Err(ProofTokenError::SignerAddressMismatch);
        }
        let payload_digest = payload.canonical_payload_digest();
        let auth_digest =
            compute_auth_message_digest(&signer_addr, ots_leaf, &context, &payload_digest);
        verify_pq_signature(signer_pubkey, &auth_digest, signature)?;
        Ok(Self {
            payload,
            context,
            signer_addr,
            ots_leaf,
            payload_digest,
            auth_digest,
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
    ots_leaf: u64,
}

impl VerifiedAuthBatch {
    /// Verify an asymmetric [`PqSignature`] over `(context, tx_count, tx_root)` against
    /// `batch_pubkey` and mint a sealed [`VerifiedAuthBatch`] (`CRIT-04`, `F-07`).
    pub fn verify_and_mint(
        context: ReplayContext,
        tx_count: usize,
        tx_root: [u8; 32],
        batch_pubkey: &[u8; 32],
        signature: &PqSignature,
    ) -> Result<Self, ProofTokenError> {
        if tx_count == 0 {
            return Err(ProofTokenError::InvalidBatch);
        }
        if context.domain != DomainTag::ExpressTxAuth {
            return Err(ProofTokenError::InvalidDomain);
        }
        let batch_signer_addr = derive_signer_addr(batch_pubkey);
        let msg = compute_auth_batch_digest(
            &batch_signer_addr,
            signature.leaf_index,
            &context,
            tx_count,
            &tx_root,
        );
        verify_pq_signature(batch_pubkey, &msg, signature)?;
        Ok(Self {
            context,
            tx_count,
            tx_root,
            batch_signer_addr,
            ots_leaf: signature.leaf_index,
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

    /// Return the verified OTS leaf index consumed by the batch signer (`F-07`).
    #[inline(always)]
    pub const fn ots_leaf(&self) -> u64 {
        self.ots_leaf
    }
}

/// A single validator's asymmetrically signed vote entry passed to
/// [`VerifiedQuorumCert::verify_and_mint`] (`CRIT-04`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuorumVoteInput {
    pub validator_id: u64,
    pub signature: PqSignature,
}

/// Sealed phase-typed Quorum Certificate (`PhasePrepare`, `PhaseCommit`,
/// `PhaseHeaderFinality`, `PhaseShieldWithdraw`, or `PhaseTurnstileAudit`).
///
/// Private fields prevent outer code from forging a QC without presenting `>= params.threshold`
/// distinct valid asymmetric committee signatures against canonical sorted `committee_pubkeys`
/// whose Merkle root matches `committee_root` (`CRIT-04`).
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
    /// Verify `committee_pubkeys` against `committee_root`, then verify each asymmetric
    /// [`PqSignature`] in `votes` against `committee_pubkeys[vid]` and BFT safety `params`,
    /// minting a sealed `VerifiedQuorumCert<P>` iff `votes.len() >= params.threshold` with
    /// strictly distinct in-range validator IDs (`CRIT-04`).
    pub fn verify_and_mint(
        context: ReplayContext,
        height: u64,
        view: u64,
        digest: [u8; 32],
        committee_root: [u8; 32],
        params: BftParams,
        committee_pubkeys: &[[u8; 32]],
        votes: &[QuorumVoteInput],
    ) -> Result<Self, ProofTokenError> {
        if context.domain != P::EXPECTED_DOMAIN {
            return Err(ProofTokenError::InvalidDomain);
        }
        if !params.is_valid() || committee_pubkeys.len() != params.committee_size {
            return Err(ProofTokenError::InvalidCommittee(
                BftSmError::InvalidCommitteeSize,
            ));
        }
        validate_canonical_committee(committee_pubkeys)?;
        let computed_root = compute_committee_root(committee_pubkeys);
        if !ct_eq_32(&computed_root, &committee_root) {
            return Err(ProofTokenError::CommitteeRootMismatch);
        }
        if votes.len() < params.threshold || votes.len() > params.committee_size {
            return Err(ProofTokenError::QuorumNotMet);
        }

        let mut i = 0usize;
        while i < votes.len() {
            let vid = usize::try_from(votes[i].validator_id)
                .map_err(|_| ProofTokenError::InvalidValidatorId)?;
            if vid >= committee_pubkeys.len() {
                return Err(ProofTokenError::InvalidValidatorId);
            }
            let mut j = 0usize;
            while j < i {
                if votes[j].validator_id == votes[i].validator_id {
                    return Err(ProofTokenError::DuplicateSigner);
                }
                j += 1;
            }
            let vote_msg = compute_qc_vote_digest(
                &context,
                votes[i].validator_id,
                height,
                view,
                &digest,
                &committee_root,
            );
            verify_pq_signature(&committee_pubkeys[vid], &vote_msg, &votes[i].signature)?;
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

/// Sealed fresh-nonce `BootStatusAck` asymmetrically signed by an active committee validator
/// (`CRIT-R2-04`, `CRIT-04`, `HIGH-05`, `HIGH-01`).
///
/// May optionally carry a verified [`VerifiedQuorumCert<PhaseHeaderFinality>`] cryptographically
/// proving that `peer_tip_height > 0` with `peer_tip_qc_hash` was genuinely finalized by the
/// active committee (`HIGH-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BootStatusAck {
    validator_id: u64,
    context: ReplayContext,
    boot_nonce: [u8; 32],
    peer_tip_height: u64,
    peer_tip_qc_hash: [u8; 32],
    committee_root: [u8; 32],
    tip_qc: Option<VerifiedQuorumCert<PhaseHeaderFinality>>,
}

impl BootStatusAck {
    fn validate_tip_qc(
        context: &ReplayContext,
        peer_tip_height: u64,
        peer_tip_qc_hash: &[u8; 32],
        committee_root: &[u8; 32],
        tip_qc: &VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<(), ProofTokenError> {
        let qc_ctx = tip_qc.context();
        if peer_tip_height == 0
            || tip_qc.height() != peer_tip_height
            || !ct_eq_32(&tip_qc.digest(), peer_tip_qc_hash)
            || qc_ctx.chain_id != context.chain_id
            || qc_ctx.shard_id != context.shard_id
            || !ct_eq_32(&tip_qc.committee_root(), committee_root)
        {
            return Err(ProofTokenError::BootAckMismatch);
        }
        Ok(())
    }

    /// Verify an active-committee validator's fresh-nonce `BootStatusAck` against canonical
    /// sorted `committee_pubkeys` and its asymmetric [`PqSignature`] (`CRIT-04`).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_and_mint(
        validator_id: u64,
        context: ReplayContext,
        boot_nonce: [u8; 32],
        peer_tip_height: u64,
        peer_tip_qc_hash: [u8; 32],
        committee_root: [u8; 32],
        committee_pubkeys: &[[u8; 32]],
        signature: &PqSignature,
    ) -> Result<Self, ProofTokenError> {
        if context.domain != DomainTag::BootStatusAck {
            return Err(ProofTokenError::InvalidDomain);
        }
        validate_canonical_committee(committee_pubkeys)?;
        let vid = usize::try_from(validator_id).map_err(|_| ProofTokenError::InvalidValidatorId)?;
        if vid >= committee_pubkeys.len() {
            return Err(ProofTokenError::InvalidValidatorId);
        }
        let computed_root = compute_committee_root(committee_pubkeys);
        if !ct_eq_32(&computed_root, &committee_root) {
            return Err(ProofTokenError::CommitteeRootMismatch);
        }
        let ack_msg = compute_boot_ack_digest(
            &context,
            validator_id,
            &boot_nonce,
            peer_tip_height,
            &peer_tip_qc_hash,
            &committee_root,
        );
        verify_pq_signature(&committee_pubkeys[vid], &ack_msg, signature)?;
        Ok(Self {
            validator_id,
            context,
            boot_nonce,
            peer_tip_height,
            peer_tip_qc_hash,
            committee_root,
            tip_qc: None,
        })
    }

    /// Verify an active-committee validator's fresh-nonce `BootStatusAck` AND attach a
    /// [`VerifiedQuorumCert<PhaseHeaderFinality>`] proving `(peer_tip_height, peer_tip_qc_hash)`
    /// (`HIGH-01`).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_and_mint_with_tip_qc(
        validator_id: u64,
        context: ReplayContext,
        boot_nonce: [u8; 32],
        peer_tip_height: u64,
        peer_tip_qc_hash: [u8; 32],
        committee_root: [u8; 32],
        committee_pubkeys: &[[u8; 32]],
        signature: &PqSignature,
        tip_qc: VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<Self, ProofTokenError> {
        let ack = Self::verify_and_mint(
            validator_id,
            context,
            boot_nonce,
            peer_tip_height,
            peer_tip_qc_hash,
            committee_root,
            committee_pubkeys,
            signature,
        )?;
        ack.with_verified_tip_qc(tip_qc)
    }

    /// Attach a [`VerifiedQuorumCert<PhaseHeaderFinality>`] proving this ack's claimed
    /// `(peer_tip_height, peer_tip_qc_hash)` (`HIGH-01`).
    pub fn with_verified_tip_qc(
        mut self,
        tip_qc: VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<Self, ProofTokenError> {
        Self::validate_tip_qc(
            &self.context,
            self.peer_tip_height,
            &self.peer_tip_qc_hash,
            &self.committee_root,
            &tip_qc,
        )?;
        self.tip_qc = Some(tip_qc);
        Ok(self)
    }

    /// Verify an active-committee validator's fresh-nonce `BootStatusAck` using a compact
    /// [`CommitteeMerkleProof`] authenticating `(validator_id, validator_pubkey)` against
    /// `committee_root` and verifying its asymmetric [`PqSignature`] (`CRIT-04`).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_and_mint_with_proof(
        validator_id: u64,
        context: ReplayContext,
        boot_nonce: [u8; 32],
        peer_tip_height: u64,
        peer_tip_qc_hash: [u8; 32],
        committee_root: [u8; 32],
        committee_size: usize,
        validator_pubkey: &[u8; 32],
        proof: &CommitteeMerkleProof,
        signature: &PqSignature,
    ) -> Result<Self, ProofTokenError> {
        if context.domain != DomainTag::BootStatusAck {
            return Err(ProofTokenError::InvalidDomain);
        }
        verify_committee_merkle_proof(
            validator_id,
            validator_pubkey,
            committee_size,
            proof,
            &committee_root,
        )?;
        let ack_msg = compute_boot_ack_digest(
            &context,
            validator_id,
            &boot_nonce,
            peer_tip_height,
            &peer_tip_qc_hash,
            &committee_root,
        );
        verify_pq_signature(validator_pubkey, &ack_msg, signature)?;
        Ok(Self {
            validator_id,
            context,
            boot_nonce,
            peer_tip_height,
            peer_tip_qc_hash,
            committee_root,
            tip_qc: None,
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

    #[inline(always)]
    pub const fn tip_qc(&self) -> Option<VerifiedQuorumCert<PhaseHeaderFinality>> {
        self.tip_qc
    }
}

/// Boot catch-up quorum requirement (`CRIT-R2-04`, `KRN-03`).
///
/// Both modes enforce strict BFT quorum intersection (`>= params.threshold`, where
/// `params.threshold >= 2f + 1` and `2 * params.threshold >= N + f + 1`), guaranteeing
/// `|Q_final intersect Q_boot| >= f + 1` (at least 1 honest validator who observed any
/// finalized tip `H_tip`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BootQuorumMode {
    /// Normal single-node rejoin: requires `>= params.threshold` (`>= 2f + 1`) distinct
    /// active-committee acks with verified tip evidence (`tip_qc` or `>= params.threshold`
    /// agreeing supporters) to prevent stale-tip unlock (`KRN-03`).
    ActiveCommitteeCatchUp,
    /// Coordinated total-network restart: requires `>= params.threshold` (`>= 2f + 1`)
    /// distinct active-committee acks (guaranteeing at least `f + 1` honest validators at
    /// the true network tip).
    CoordinatedTotalRestart,
}

/// Verified peer tip `(peer_tip_height, peer_tip_qc_hash)` returned by [`verify_boot_ack_quorum`]
/// (`HIGH-05`, `HIGH-01`, `KRN-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedBootTip {
    pub peer_tip_height: u64,
    pub peer_tip_qc_hash: [u8; 32],
}

/// Verify a set of sealed [`BootStatusAck`] tokens against `(params, expected_chain_id,
/// expected_shard_id, expected_boot_nonce, expected_committee_root)`, enforcing strict
/// cross-shard isolation, 32-bit safe `validator_id` bounds (`MEDIUM-01`), BFT quorum
/// intersection against any finalized tip (`KRN-03`), and `f`-Byzantine tip-poisoning
/// immunity (`HIGH-01`):
///
/// 1. Requires at least `params.threshold` (`>= 2f + 1` and `2 * threshold >= N + f + 1`)
///    distinct valid-participant committee validators so `|Q_final intersect Q_boot| >= f + 1`
///    (guaranteeing at least 1 honest validator from every finalized quorum `Q_final`).
/// 2. A claimed `(peer_tip_height, peer_tip_qc_hash)` is trusted ONLY if EITHER:
///    - `peer_tip_height > 0` and backed by a verified [`VerifiedQuorumCert<PhaseHeaderFinality>`]
///      matching `(params, expected_chain_id, expected_shard_id, expected_committee_root)`, OR
///    - `tip_qc.is_none()` and at least `params.threshold` distinct valid committee validators
///      in `acks` attest the exact same `(peer_tip_height, peer_tip_qc_hash)`.
/// 3. An ack counts toward the `params.threshold` valid-participant quorum iff it is trusted OR
///    attests genesis `(peer_tip_height == 0, tip_qc == None)`. Thus stripping `tip_qc` from an
///    honest validator at `H_tip > 0` CANNOT downgrade `max_tip` to a stale historical QC, and
///    up to `f` Byzantine validators with unproven heights CANNOT poison `max_tip` or DoS an
///    honest `params.threshold` quorum.
pub fn verify_boot_ack_quorum(
    acks: &[BootStatusAck],
    params: BftParams,
    mode: BootQuorumMode,
    expected_chain_id: u64,
    expected_shard_id: u16,
    expected_boot_nonce: &[u8; 32],
    expected_committee_root: &[u8; 32],
) -> Result<VerifiedBootTip, ProofTokenError> {
    if !params.is_valid() {
        return Err(ProofTokenError::InvalidCommittee(
            BftSmError::InvalidCommitteeSize,
        ));
    }
    let required = match mode {
        BootQuorumMode::ActiveCommitteeCatchUp | BootQuorumMode::CoordinatedTotalRestart => {
            params.threshold
        }
    };
    if acks.len() < required || acks.len() > params.committee_size {
        return Err(ProofTokenError::QuorumNotMet);
    }

    // Pass 1: Strict context, committee range (32-bit safe), and signer distinctness checks.
    let mut i = 0usize;
    while i < acks.len() {
        let ack = &acks[i];
        let vid =
            usize::try_from(ack.validator_id).map_err(|_| ProofTokenError::InvalidValidatorId)?;
        if vid >= params.committee_size {
            return Err(ProofTokenError::InvalidValidatorId);
        }
        if ack.context.chain_id != expected_chain_id
            || ack.context.shard_id != expected_shard_id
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
        i += 1;
    }

    let is_ack_trusted = |ack: &BootStatusAck| -> bool {
        let qc_verified = match ack.tip_qc {
            Some(qc) => {
                let qc_ctx = qc.context();
                ack.peer_tip_height > 0
                    && qc.bft_params() == params
                    && qc_ctx.chain_id == expected_chain_id
                    && qc_ctx.shard_id == expected_shard_id
                    && ct_eq_32(&qc.committee_root(), expected_committee_root)
                    && qc.height() == ack.peer_tip_height
                    && ct_eq_32(&qc.digest(), &ack.peer_tip_qc_hash)
            }
            None => false,
        };
        if qc_verified {
            return true;
        }
        if ack.tip_qc.is_some() {
            return false;
        }
        let mut supporters = 0usize;
        let mut k = 0usize;
        while k < acks.len() {
            if acks[k].peer_tip_height == ack.peer_tip_height
                && ct_eq_32(&acks[k].peer_tip_qc_hash, &ack.peer_tip_qc_hash)
            {
                supporters += 1;
            }
            k += 1;
        }
        supporters >= required
    };

    // Pass 2: Count valid participants, check equal-height trusted equivocation, and select
    // maximum trusted tip height.
    let mut valid_participants = 0usize;
    let mut max_tip = 0u64;
    let mut max_tip_qc_hash = [0u8; 32];
    let mut have_trusted_tip = false;

    let mut i = 0usize;
    while i < acks.len() {
        let ack = &acks[i];
        let trusted = is_ack_trusted(ack);
        let valid_participant = trusted || (ack.peer_tip_height == 0 && ack.tip_qc.is_none());
        if valid_participant {
            valid_participants += 1;
        }
        if trusted {
            let mut m = 0usize;
            while m < i {
                let prev = &acks[m];
                if is_ack_trusted(prev)
                    && prev.peer_tip_height == ack.peer_tip_height
                    && !ct_eq_32(&prev.peer_tip_qc_hash, &ack.peer_tip_qc_hash)
                {
                    return Err(ProofTokenError::BootAckMismatch);
                }
                m += 1;
            }
            if !have_trusted_tip || ack.peer_tip_height > max_tip {
                max_tip = ack.peer_tip_height;
                max_tip_qc_hash = ack.peer_tip_qc_hash;
                have_trusted_tip = true;
            }
        }
        i += 1;
    }

    if valid_participants < required {
        return Err(ProofTokenError::QuorumNotMet);
    }
    if !have_trusted_tip {
        return Err(ProofTokenError::BootAckMismatch);
    }

    Ok(VerifiedBootTip {
        peer_tip_height: max_tip,
        peer_tip_qc_hash: max_tip_qc_hash,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bft_sm::compute_bft_params;

    fn make_sorted_committee(seeds: [[u8; 32]; 4]) -> ([PqSignerKey; 4], [[u8; 32]; 4], [u8; 32]) {
        let mut signers = [
            PqSignerKey::from_seed(seeds[0], 3).unwrap(),
            PqSignerKey::from_seed(seeds[1], 3).unwrap(),
            PqSignerKey::from_seed(seeds[2], 3).unwrap(),
            PqSignerKey::from_seed(seeds[3], 3).unwrap(),
        ];
        // Insertion-sort signers by ascending public_key so committee_pubkeys is strictly canonical!
        for i in 1..4 {
            let mut j = i;
            while j > 0 && key_lt(&signers[j].public_key(), &signers[j - 1].public_key()) {
                signers.swap(j, j - 1);
                j -= 1;
            }
        }
        let pubkeys = [
            signers[0].public_key(),
            signers[1].public_key(),
            signers[2].public_key(),
            signers[3].public_key(),
        ];
        let comm_root = compute_committee_root(&pubkeys);
        (signers, pubkeys, comm_root)
    }

    #[test]
    fn test_asymmetric_qc_and_boot_ack_quorum_verification_and_cross_shard_rejection() {
        let params = compute_bft_params(4).unwrap(); // N=4, f=1, t=3
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BftHeaderFinality);
        let digest = [0xABu8; 32];

        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: signers[0]
                    .sign_qc_vote(0, &ctx, 0, 1, 0, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: signers[1]
                    .sign_qc_vote(0, &ctx, 1, 1, 0, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: signers[2]
                    .sign_qc_vote(0, &ctx, 2, 1, 0, &digest, &comm_root)
                    .unwrap(),
            },
        ];

        let qc = VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
            ctx, 1, 0, digest, comm_root, params, &pubkeys, &votes,
        )
        .unwrap();
        assert_eq!(qc.digest(), digest);
        assert_eq!(qc.signer_count(), 3);
        assert_eq!(qc.bft_params(), params);

        // CRIT-04: Compromised validator 0 holding ALL `pubkeys` + valid signatures on `digest`
        // CANNOT forge a vote for validator 1 on a different `forged_digest`, nor swap signatures!
        let forged_digest = [0xCDu8; 32];
        assert_eq!(
            VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
                ctx,
                1,
                0,
                forged_digest,
                comm_root,
                params,
                &pubkeys,
                &votes,
            ),
            Err(ProofTokenError::AuthenticationFailed)
        );
        // Substituting validator 0's signature under validator 1's ID MUST fail!
        let swapped_votes = [
            votes[0].clone(),
            QuorumVoteInput {
                validator_id: 1,
                signature: votes[0].signature.clone(),
            },
            votes[2].clone(),
        ];
        assert_eq!(
            VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
                ctx,
                1,
                0,
                digest,
                comm_root,
                params,
                &pubkeys,
                &swapped_votes,
            ),
            Err(ProofTokenError::AuthenticationFailed)
        );

        // Forged attacker committee against target committee_root MUST be rejected!
        let (att_signers, att_pubkeys, _) =
            make_sorted_committee([[0x10u8; 32], [0x20u8; 32], [0x30u8; 32], [0x40u8; 32]]);
        let att_votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: att_signers[0]
                    .sign_qc_vote(0, &ctx, 0, 1, 0, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: att_signers[1]
                    .sign_qc_vote(0, &ctx, 1, 1, 0, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: att_signers[2]
                    .sign_qc_vote(0, &ctx, 2, 1, 0, &digest, &comm_root)
                    .unwrap(),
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
                &att_pubkeys,
                &att_votes,
            ),
            Err(ProofTokenError::CommitteeRootMismatch)
        );

        // Duplicate signer rejected!
        let dup_votes = [votes[0].clone(), votes[0].clone(), votes[2].clone()];
        assert_eq!(
            VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
                ctx, 1, 0, digest, comm_root, params, &pubkeys, &dup_votes
            ),
            Err(ProofTokenError::DuplicateSigner)
        );

        // BootStatusAck >= f+1 (2 of 4) & >= 2f+1 (3 of 4) + HIGH-05 shard & tip_qc_hash binding
        // + HIGH-01 QC-backed / >= f+1 tip verification!
        let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
        let nonce = [0x77u8; 32];
        let hash_10 = [0x10u8; 32];
        let hash_12 = [0x12u8; 32];
        let hash_12_conflict = [0x99u8; 32];

        let mk_tip_qc = |leaf: u64, h: u64, dig: [u8; 32]| {
            let v = [
                QuorumVoteInput {
                    validator_id: 0,
                    signature: signers[0]
                        .sign_qc_vote(leaf, &ctx, 0, h, 0, &dig, &comm_root)
                        .unwrap(),
                },
                QuorumVoteInput {
                    validator_id: 1,
                    signature: signers[1]
                        .sign_qc_vote(leaf, &ctx, 1, h, 0, &dig, &comm_root)
                        .unwrap(),
                },
                QuorumVoteInput {
                    validator_id: 2,
                    signature: signers[2]
                        .sign_qc_vote(leaf, &ctx, 2, h, 0, &dig, &comm_root)
                        .unwrap(),
                },
            ];
            VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
                ctx, h, 0, dig, comm_root, params, &pubkeys, &v,
            )
            .unwrap()
        };
        let qc_10 = mk_tip_qc(3, 10, hash_10);
        let qc_12 = mk_tip_qc(4, 12, hash_12);

        let sig_a0 = signers[0]
            .sign_boot_ack(1, &boot_ctx, 0, &nonce, 10, &hash_10, &comm_root)
            .unwrap();
        let a0 = BootStatusAck::verify_and_mint_with_tip_qc(
            0, boot_ctx, nonce, 10, hash_10, comm_root, &pubkeys, &sig_a0, qc_10,
        )
        .unwrap();

        let proof1 = build_committee_merkle_proof(&pubkeys, 1).unwrap();
        let sig_a1 = signers[1]
            .sign_boot_ack(1, &boot_ctx, 1, &nonce, 12, &hash_12, &comm_root)
            .unwrap();
        let a1 = BootStatusAck::verify_and_mint_with_proof(
            1,
            boot_ctx,
            nonce,
            12,
            hash_12,
            comm_root,
            pubkeys.len(),
            &pubkeys[1],
            &proof1,
            &sig_a1,
        )
        .unwrap()
        .with_verified_tip_qc(qc_12)
        .unwrap();

        let sig_a2 = signers[2]
            .sign_boot_ack(1, &boot_ctx, 2, &nonce, 12, &hash_12, &comm_root)
            .unwrap();
        let a2 = BootStatusAck::verify_and_mint_with_tip_qc(
            2, boot_ctx, nonce, 12, hash_12, comm_root, &pubkeys, &sig_a2, qc_12,
        )
        .unwrap();
        let a2_unproven = BootStatusAck::verify_and_mint(
            2, boot_ctx, nonce, 12, hash_12, comm_root, &pubkeys, &sig_a2,
        )
        .unwrap();

        // KRN-03: f + 1 (2 of 4) acks MUST be rejected even for ActiveCommitteeCatchUp!
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                0,
                &nonce,
                &comm_root
            ),
            Err(ProofTokenError::QuorumNotMet)
        );
        // QC-backed tip (12, hash_12) wins cleanly over lower QC-backed tip (10, hash_10) with >= 2f+1 (3 of 4).
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1, a2],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                0,
                &nonce,
                &comm_root
            ),
            Ok(VerifiedBootTip {
                peer_tip_height: 12,
                peer_tip_qc_hash: hash_12,
            })
        );
        // HIGH-05: Cross-shard replay (acks signed for shard 0 verified against shard 1) MUST fail!
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1, a2],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                1,
                &nonce,
                &comm_root
            ),
            Err(ProofTokenError::BootAckMismatch)
        );
        // KRN-03: Stripping tip_qc from an honest validator at height 12 CANNOT allow 1 lagging
        // honest + 1 Byzantine at height 10 (with historical qc_10) to downgrade max_tip to 10!
        let a1_unproven = BootStatusAck::verify_and_mint(
            1, boot_ctx, nonce, 12, hash_12, comm_root, &pubkeys, &sig_a1,
        )
        .unwrap();
        let sig_byz_10 = signers[3]
            .sign_boot_ack(0, &boot_ctx, 3, &nonce, 10, &hash_10, &comm_root)
            .unwrap();
        let a3_byz_10 = BootStatusAck::verify_and_mint_with_tip_qc(
            3, boot_ctx, nonce, 10, hash_10, comm_root, &pubkeys, &sig_byz_10, qc_10,
        )
        .unwrap();
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a3_byz_10, a1_unproven],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                0,
                &nonce,
                &comm_root
            ),
            Err(ProofTokenError::QuorumNotMet)
        );
        // HIGH-01: Unproven conflicting acks without a QC or >= 2f+1 agreement MUST fail!
        let sig_a2_conflict = signers[2]
            .sign_boot_ack(2, &boot_ctx, 2, &nonce, 12, &hash_12_conflict, &comm_root)
            .unwrap();
        let a2_conflict = BootStatusAck::verify_and_mint(
            2,
            boot_ctx,
            nonce,
            12,
            hash_12_conflict,
            comm_root,
            &pubkeys,
            &sig_a2_conflict,
        )
        .unwrap();
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1_unproven, a2_conflict],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                0,
                &nonce,
                &comm_root
            ),
            Err(ProofTokenError::QuorumNotMet)
        );
        // HIGH-01: A single (f = 1) Byzantine ack claiming a conflicting hash at height 12
        // CANNOT DoS a 2f+1 QC-backed honest quorum!
        let sig_a3_12 = signers[3]
            .sign_boot_ack(2, &boot_ctx, 3, &nonce, 12, &hash_12, &comm_root)
            .unwrap();
        let a3_12 = BootStatusAck::verify_and_mint_with_tip_qc(
            3, boot_ctx, nonce, 12, hash_12, comm_root, &pubkeys, &sig_a3_12, qc_12,
        )
        .unwrap();
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1, a3_12, a2_conflict],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                0,
                &nonce,
                &comm_root
            ),
            Ok(VerifiedBootTip {
                peer_tip_height: 12,
                peer_tip_qc_hash: hash_12,
            })
        );
        // HIGH-01: A single (f = 1) Byzantine ack claiming unproven peer_tip_height = u64::MAX
        // CANNOT poison the verified tip!
        let sig_byz_max = signers[3]
            .sign_boot_ack(1, &boot_ctx, 3, &nonce, u64::MAX, &[0xFFu8; 32], &comm_root)
            .unwrap();
        let a3_byz_max = BootStatusAck::verify_and_mint(
            3,
            boot_ctx,
            nonce,
            u64::MAX,
            [0xFFu8; 32],
            comm_root,
            &pubkeys,
            &sig_byz_max,
        )
        .unwrap();
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1, a2, a3_byz_max],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                0,
                &nonce,
                &comm_root
            ),
            Ok(VerifiedBootTip {
                peer_tip_height: 12,
                peer_tip_qc_hash: hash_12,
            })
        );
        // When >= 2f+1 (3 of 4) honest validators agree on (12, hash_12) without QC + 1 Byzantine u64::MAX:
        let sig_a0_12 = signers[0]
            .sign_boot_ack(2, &boot_ctx, 0, &nonce, 12, &hash_12, &comm_root)
            .unwrap();
        let a0_12_unproven = BootStatusAck::verify_and_mint(
            0, boot_ctx, nonce, 12, hash_12, comm_root, &pubkeys, &sig_a0_12,
        )
        .unwrap();
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0_12_unproven, a1_unproven, a2_unproven, a3_byz_max],
                params,
                BootQuorumMode::CoordinatedTotalRestart,
                1,
                0,
                &nonce,
                &comm_root
            ),
            Ok(VerifiedBootTip {
                peer_tip_height: 12,
                peer_tip_qc_hash: hash_12,
            })
        );

        // KRN-03: Staggered honest heights (0, 10 with qc_10, 12 with qc_12) never deadlock!
        let sig_a2_0 = signers[2]
            .sign_boot_ack(3, &boot_ctx, 2, &nonce, 0, &[0x01u8; 32], &comm_root)
            .unwrap();
        let a2_genesis = BootStatusAck::verify_and_mint(
            2, boot_ctx, nonce, 0, [0x01u8; 32], comm_root, &pubkeys, &sig_a2_0,
        )
        .unwrap();
        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1, a2_genesis],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
                1,
                0,
                &nonce,
                &comm_root
            ),
            Ok(VerifiedBootTip {
                peer_tip_height: 12,
                peer_tip_qc_hash: hash_12,
            })
        );

        assert_eq!(
            verify_boot_ack_quorum(
                &[a0, a1],
                params,
                BootQuorumMode::CoordinatedTotalRestart,
                1,
                0,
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
                0,
                &nonce,
                &comm_root
            ),
            Ok(VerifiedBootTip {
                peer_tip_height: 12,
                peer_tip_qc_hash: hash_12,
            })
        );
    }

    #[test]
    fn test_medium01_validator_id_bounds_and_digest_binding() {
        let params = compute_bft_params(4).unwrap();
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BftHeaderFinality);
        let digest = [0xABu8; 32];

        // Digest MUST bind validator_id directly!
        let d0 = compute_qc_vote_digest(&ctx, 0, 1, 0, &digest, &comm_root);
        let d_hi = compute_qc_vote_digest(&ctx, 1u64 << 32, 1, 0, &digest, &comm_root);
        let d1 = compute_qc_vote_digest(&ctx, 1, 1, 0, &digest, &comm_root);
        assert_ne!(d0, d_hi);
        assert_ne!(d0, d1);

        // Forgery attempt with validator_id = 1u64 << 32 (and 2u64 << 32) using validator 0's sig
        // MUST be strictly rejected with InvalidValidatorId!
        let sig0 = signers[0]
            .sign_qc_vote(0, &ctx, 0, 1, 0, &digest, &comm_root)
            .unwrap();
        let forged_votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: sig0.clone(),
            },
            QuorumVoteInput {
                validator_id: 1u64 << 32,
                signature: sig0.clone(),
            },
            QuorumVoteInput {
                validator_id: 2u64 << 32,
                signature: sig0.clone(),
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
                &pubkeys,
                &forged_votes,
            ),
            Err(ProofTokenError::InvalidValidatorId)
        );
        // Out-of-bounds validator_id == committee_len and u64::MAX rejected across all helpers:
        for bad_id in [pubkeys.len() as u64, 1u64 << 32, u64::MAX] {
            assert_eq!(
                build_committee_merkle_proof(&pubkeys, bad_id),
                Err(ProofTokenError::InvalidValidatorId)
            );
            let proof0 = build_committee_merkle_proof(&pubkeys, 0).unwrap();
            assert_eq!(
                verify_committee_merkle_proof(bad_id, &pubkeys[0], pubkeys.len(), &proof0, &comm_root),
                Err(ProofTokenError::InvalidValidatorId)
            );
            let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
            let nonce = [0x33u8; 32];
            let sig_bad = signers[0]
                .sign_boot_ack(1, &boot_ctx, bad_id, &nonce, 0, &[0u8; 32], &comm_root)
                .unwrap();
            assert_eq!(
                BootStatusAck::verify_and_mint(
                    bad_id,
                    boot_ctx,
                    nonce,
                    0,
                    [0u8; 32],
                    comm_root,
                    &pubkeys,
                    &sig_bad,
                ),
                Err(ProofTokenError::InvalidValidatorId)
            );
        }
    }

    #[test]
    fn test_asymmetric_verified_auth_binds_pubkey_addr_ots_leaf_context_and_payload() {
        let signer = PqSignerKey::from_seed([0x42u8; 32], 4).unwrap();
        let pubkey = signer.public_key();
        let addr = signer.signer_addr();
        let ctx = ReplayContext::new(1, 2, 5, 0, DomainTag::ExpressTxAuth);
        let payload = [0x99u8; 32];
        let pdig = payload.canonical_payload_digest();
        let sig = signer.sign_auth(7, &ctx, &pdig).unwrap();

        let auth = VerifiedAuth::verify_and_mint(
            payload,
            ctx,
            DomainTag::ExpressTxAuth,
            addr,
            &pubkey,
            7,
            &sig,
        )
        .unwrap();
        assert_eq!(auth.signer_addr(), addr);
        assert_eq!(auth.ots_leaf(), 7);
        assert_eq!(auth.payload_digest(), pdig);

        // Wrong ots_leaf MUST fail LeafIndexOutOfRange!
        assert_eq!(
            VerifiedAuth::verify_and_mint(
                payload,
                ctx,
                DomainTag::ExpressTxAuth,
                addr,
                &pubkey,
                8,
                &sig,
            ),
            Err(ProofTokenError::LeafIndexOutOfRange)
        );

        // Wrong signer_addr MUST fail SignerAddressMismatch!
        assert_eq!(
            VerifiedAuth::verify_and_mint(
                payload,
                ctx,
                DomainTag::ExpressTxAuth,
                [0x00u8; 32],
                &pubkey,
                7,
                &sig,
            ),
            Err(ProofTokenError::SignerAddressMismatch)
        );

        // Mutated payload MUST fail asymmetric WOTS+ verification!
        let mut bad_payload = payload;
        bad_payload[0] ^= 1;
        assert_eq!(
            VerifiedAuth::verify_and_mint(
                bad_payload,
                ctx,
                DomainTag::ExpressTxAuth,
                addr,
                &pubkey,
                7,
                &sig,
            ),
            Err(ProofTokenError::AuthenticationFailed)
        );

        // Bit-flip in WOTS chain element MUST fail verification!
        let mut bad_sig = sig.clone();
        bad_sig.wots_chains[0][0] ^= 0x80;
        assert_eq!(
            VerifiedAuth::verify_and_mint(
                payload,
                ctx,
                DomainTag::ExpressTxAuth,
                addr,
                &pubkey,
                7,
                &bad_sig,
            ),
            Err(ProofTokenError::AuthenticationFailed)
        );

        // VerifiedAuthBatch asymmetric verification roundtrip + F-07 checks!
        let batch_sig = signer.sign_auth_batch(3, &ctx, 10, &[0x55u8; 32]).unwrap();
        let batch =
            VerifiedAuthBatch::verify_and_mint(ctx, 10, [0x55u8; 32], &pubkey, &batch_sig).unwrap();
        assert_eq!(batch.tx_count(), 10);
        assert_eq!(batch.batch_signer_addr(), addr);
        assert_eq!(batch.ots_leaf(), 3);

        // F-07: zero-count batch MUST be rejected!
        let empty_sig = signer.sign_auth_batch(4, &ctx, 0, &[0x55u8; 32]).unwrap();
        assert_eq!(
            VerifiedAuthBatch::verify_and_mint(ctx, 0, [0x55u8; 32], &pubkey, &empty_sig),
            Err(ProofTokenError::InvalidBatch)
        );

        // F-07: non-zero trailing unused auth_path slot MUST fail verification!
        let mut malleated_sig = sig.clone();
        malleated_sig.auth_path[malleated_sig.tree_height as usize][0] = 0x01;
        assert_eq!(
            VerifiedAuth::verify_and_mint(
                payload,
                ctx,
                DomainTag::ExpressTxAuth,
                addr,
                &pubkey,
                7,
                &malleated_sig,
            ),
            Err(ProofTokenError::AuthenticationFailed)
        );

        // F-07: compute_committee_root for n > 64 is order-independent (canonical sorted order)!
        let mut sorted_70 = [[0u8; 32]; 70];
        let mut idx = 0usize;
        while idx < 70 {
            sorted_70[idx][0] = idx as u8;
            sorted_70[idx][31] = (idx as u8).wrapping_mul(7);
            idx += 1;
        }
        let mut reversed_70 = sorted_70;
        let mut l = 0usize;
        let mut r = 69usize;
        while l < r {
            let tmp = reversed_70[l];
            reversed_70[l] = reversed_70[r];
            reversed_70[r] = tmp;
            l += 1;
            r -= 1;
        }
        assert_eq!(
            compute_committee_root(&sorted_70),
            compute_committee_root(&reversed_70)
        );
        assert!(compute_committee_root_checked(&sorted_70).is_ok());
        assert_eq!(
            compute_committee_root_checked(&reversed_70),
            Err(ProofTokenError::CommitteeNotCanonical)
        );
    }
}
