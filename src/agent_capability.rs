//! AGI Capability-Scoped Delegated Sub-Wallets (`std`-only, zero external crates).
//!
//! Enables a cold air-gapped human/DAO root `vrnm1...` WOTS+ Merkle wallet to delegate bounded,
//! revocable spending authority to autonomous AI agents without exposing the root seed.
//!
//! # Security Guarantees
//! - **Prompt-Injection Blast-Radius Containment**: Even if an AI agent is completely compromised
//!   via prompt injection or host RCE, consensus deterministically rejects ANY spend violating:
//!   `max_total_budget`, `max_per_tx`, `max_per_epoch`, `epoch_window`, `allowed_domains`,
//!   `allowed_recipients` whitelist, `chain_id` / `shard_id`, or owner `revocation`.
//! - **Unified Delegation Header (`#46`/`#50`)**: Directly embeds [`SessionDelegationHeader`]
//!   (`chain_id`, `shard_id`, `epoch_window`, `max_spend_cap`, `allowed_lane`, `session_key_root`)
//!   matching `OtsSessionDelegation` with zero duplicate delegation structs.
//! - **Compact Fraud Proof (`<= 640 B`)**: Every rejected capability breach produces a
//!   [`CapabilityBreachProof`] whose `to_compact_fraud_bytes()` is strictly `<= 640 B` for
//!   `UniversalFraudCert` (`<= 4,096 B`) gossip and slashing.
//!
//! Zero external crates.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::keccak::{Sha3_256, ct_eq_32, sha3_256_domain};
use crate::ots_sig::{
    OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, TxDomain,
    verify_ots_signature,
};

/// Maximum compact wire size for [`CapabilityBreachProof`] (`<= 640 B`).
pub const CAPABILITY_BREACH_PROOF_MAX_BYTES: usize = 640;

/// Bitmask constants for `allowed_domains` inside [`AgentCapabilityCert`].
pub const CAP_DOMAIN_EXPRESS: u8 = 0x01;
pub const CAP_DOMAIN_SHIELDED: u8 = 0x02;
pub const CAP_DOMAIN_STREAM_CHANNEL: u8 = 0x04;
pub const CAP_DOMAIN_BLIND_ESCROW: u8 = 0x08;
pub const CAP_DOMAIN_AGI_PROGRAM: u8 = 0x10;
pub const CAP_DOMAIN_ALL: u8 = 0x1F;

/// Shared delegation header aligned with `@crypto-architect`'s `OtsSessionDelegation` (`#46`/`#50`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SessionDelegationHeader {
    pub chain_id: u64,
    pub shard_id: u16,
    pub epoch_start: u64,
    pub epoch_end: u64,
    pub max_spend_cap: u64,
    pub allowed_lane: u8,
    pub session_key_root: [u8; 32],
}

impl SessionDelegationHeader {
    /// Canonical 67-byte encoding used in signing preimages and compact fraud proofs.
    pub fn to_bytes(&self) -> [u8; 67] {
        let mut out = [0u8; 67];
        out[0..8].copy_from_slice(&self.chain_id.to_le_bytes());
        out[8..10].copy_from_slice(&self.shard_id.to_le_bytes());
        out[10..18].copy_from_slice(&self.epoch_start.to_le_bytes());
        out[18..26].copy_from_slice(&self.epoch_end.to_le_bytes());
        out[26..34].copy_from_slice(&self.max_spend_cap.to_le_bytes());
        out[34] = self.allowed_lane;
        out[35..67].copy_from_slice(&self.session_key_root);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 67 {
            return None;
        }
        Some(Self {
            chain_id: u64::from_le_bytes(b[0..8].try_into().ok()?),
            shard_id: u16::from_le_bytes(b[8..10].try_into().ok()?),
            epoch_start: u64::from_le_bytes(b[10..18].try_into().ok()?),
            epoch_end: u64::from_le_bytes(b[18..26].try_into().ok()?),
            max_spend_cap: u64::from_le_bytes(b[26..34].try_into().ok()?),
            allowed_lane: b[34],
            session_key_root: b[35..67].try_into().ok()?,
        })
    }
}

/// Root-signed capability certificate granting strictly bounded spend rights to an AI agent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgentCapabilityCert {
    pub cert_id: [u8; 32],
    pub header: SessionDelegationHeader,
    pub owner_pubkey: OtsPublicKey,
    pub agent_pubkey: OtsPublicKey,
    pub max_per_tx: u64,
    pub max_per_epoch: u64,
    pub allowed_recipients: Vec<[u8; 32]>,
    pub revocation_nonce: u64,
    pub owner_sig: OtsSignature,
}

impl AgentCapabilityCert {
    /// Deterministic canonical body bytes signed by the root cold wallet.
    pub fn canonical_body_bytes(
        header: &SessionDelegationHeader,
        owner_pubkey: &OtsPublicKey,
        agent_pubkey: &OtsPublicKey,
        max_per_tx: u64,
        max_per_epoch: u64,
        allowed_recipients: &[[u8; 32]],
        revocation_nonce: u64,
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(256 + allowed_recipients.len() * 32);
        out.extend_from_slice(b"VRNM_AGENT_CAP_V1");
        out.extend_from_slice(&header.to_bytes());
        out.extend_from_slice(&owner_pubkey.to_bytes());
        out.extend_from_slice(&agent_pubkey.to_bytes());
        out.extend_from_slice(&max_per_tx.to_le_bytes());
        out.extend_from_slice(&max_per_epoch.to_le_bytes());
        out.extend_from_slice(&(allowed_recipients.len() as u16).to_le_bytes());
        for r in allowed_recipients {
            out.extend_from_slice(r);
        }
        out.extend_from_slice(&revocation_nonce.to_le_bytes());
        out
    }

    /// Issue and sign an [`AgentCapabilityCert`] offline from the owner's root WOTS+ Merkle tree.
    #[allow(clippy::too_many_arguments)]
    pub fn issue_signed(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        owner_leaf_index: u32,
        agent_pubkey: OtsPublicKey,
        chain_id: u64,
        shard_id: u16,
        epoch_start: u64,
        epoch_end: u64,
        max_total_budget: u64,
        max_per_tx: u64,
        max_per_epoch: u64,
        allowed_domains: u8,
        mut allowed_recipients: Vec<[u8; 32]>,
        revocation_nonce: u64,
    ) -> Result<Self, OtsError> {
        if allowed_recipients.len() > u16::MAX as usize
            || allowed_domains == 0
            || (allowed_domains & !CAP_DOMAIN_ALL) != 0
        {
            return Err(OtsError::InvalidSignature);
        }
        allowed_recipients.sort();
        allowed_recipients.dedup();
        let owner_pubkey = owner_tree.public_key();
        let header = SessionDelegationHeader {
            chain_id,
            shard_id,
            epoch_start,
            epoch_end,
            max_spend_cap: max_total_budget,
            allowed_lane: allowed_domains,
            session_key_root: agent_pubkey.root,
        };
        let body = Self::canonical_body_bytes(
            &header,
            &owner_pubkey,
            &agent_pubkey,
            max_per_tx,
            max_per_epoch,
            &allowed_recipients,
            revocation_nonce,
        );
        let cert_id = sha3_256_domain(b"VRNM_AGENT_CAP_ID_V1", &body);
        let owner_sig = owner_tree.sign_leaf_raw(
            owner_seed,
            owner_leaf_index,
            TxDomain::KeyRotate,
            chain_id,
            &body,
        )?;
        Ok(Self {
            cert_id,
            header,
            owner_pubkey,
            agent_pubkey,
            max_per_tx,
            max_per_epoch,
            allowed_recipients,
            revocation_nonce,
            owner_sig,
        })
    }

    /// Stateless cryptographic verification of the root owner's WOTS+ signature and invariants.
    pub fn verify_structure_and_signature(&self, expected_chain_id: u64) -> Result<(), OtsError> {
        if self.header.chain_id != expected_chain_id {
            return Err(OtsError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.header.chain_id,
            });
        }
        if self.header.epoch_start > self.header.epoch_end
            || self.header.allowed_lane == 0
            || (self.header.allowed_lane & !CAP_DOMAIN_ALL) != 0
            || self.allowed_recipients.len() > u16::MAX as usize
            || !self.allowed_recipients.windows(2).all(|w| w[0] < w[1])
            || !ct_eq_32(&self.header.session_key_root, &self.agent_pubkey.root)
            || self.max_per_tx > self.header.max_spend_cap
            || self.max_per_epoch > self.header.max_spend_cap
        {
            return Err(OtsError::InvalidSignature);
        }
        let body = Self::canonical_body_bytes(
            &self.header,
            &self.owner_pubkey,
            &self.agent_pubkey,
            self.max_per_tx,
            self.max_per_epoch,
            &self.allowed_recipients,
            self.revocation_nonce,
        );
        let expected_id = sha3_256_domain(b"VRNM_AGENT_CAP_ID_V1", &body);
        if !ct_eq_32(&expected_id, &self.cert_id) {
            return Err(OtsError::InvalidSignature);
        }
        verify_ots_signature(
            &self.owner_pubkey,
            TxDomain::KeyRotate,
            expected_chain_id,
            &body,
            &self.owner_sig,
        )
    }
}

/// Root-signed revocation certificate immediately killing a compromised agent's capability cert.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityRevocation {
    pub cert_id: [u8; 32],
    pub revocation_nonce: u64,
    pub owner_pubkey: OtsPublicKey,
    pub owner_sig: OtsSignature,
}

impl CapabilityRevocation {
    fn preimage(cert_id: &[u8; 32], revocation_nonce: u64) -> [u8; 56] {
        let mut out = [0u8; 56];
        out[0..16].copy_from_slice(b"VRNM_CAP_REVOKE1");
        out[16..48].copy_from_slice(cert_id);
        out[48..56].copy_from_slice(&revocation_nonce.to_le_bytes());
        out
    }

    pub fn sign(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        owner_leaf_index: u32,
        chain_id: u64,
        cert_id: [u8; 32],
        revocation_nonce: u64,
    ) -> Result<Self, OtsError> {
        let msg = Self::preimage(&cert_id, revocation_nonce);
        let owner_sig = owner_tree.sign_leaf_raw(
            owner_seed,
            owner_leaf_index,
            TxDomain::KeyRotate,
            chain_id,
            &msg,
        )?;
        Ok(Self {
            cert_id,
            revocation_nonce,
            owner_pubkey: owner_tree.public_key(),
            owner_sig,
        })
    }

    pub fn verify(&self, expected_owner: &OtsPublicKey, chain_id: u64) -> Result<(), OtsError> {
        if self.owner_pubkey != *expected_owner {
            return Err(OtsError::AddressMismatch);
        }
        let msg = Self::preimage(&self.cert_id, self.revocation_nonce);
        verify_ots_signature(
            &self.owner_pubkey,
            TxDomain::KeyRotate,
            chain_id,
            &msg,
            &self.owner_sig,
        )
    }
}

/// Signed spend request submitted by a delegated AI agent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DelegatedSpendRequest {
    pub cert_id: [u8; 32],
    pub epoch: u64,
    pub domain_bit: u8,
    pub recipient: [u8; 32],
    pub amount: u64,
    pub memo_hash: [u8; 32],
    pub agent_sig: OtsSignature,
}

impl DelegatedSpendRequest {
    pub fn signing_bytes(
        cert_id: &[u8; 32],
        epoch: u64,
        domain_bit: u8,
        recipient: &[u8; 32],
        amount: u64,
        memo_hash: &[u8; 32],
    ) -> [u8; 129] {
        let mut out = [0u8; 129];
        out[0..16].copy_from_slice(b"VRNM_AGENT_SPEND");
        out[16..48].copy_from_slice(cert_id);
        out[48..56].copy_from_slice(&epoch.to_le_bytes());
        out[56] = domain_bit;
        out[57..89].copy_from_slice(recipient);
        out[89..97].copy_from_slice(&amount.to_le_bytes());
        out[97..129].copy_from_slice(memo_hash);
        out
    }
}

/// Hot delegated sub-wallet held by an autonomous AI agent (holds ZERO access to root cold keys).
pub struct DelegatedAgentWallet {
    cert: AgentCapabilityCert,
    agent_seed: OtsSecretSeed,
    agent_tree: OtsMerkleTree,
    next_leaf: u32,
}

impl DelegatedAgentWallet {
    pub fn new(
        cert: AgentCapabilityCert,
        agent_seed: OtsSecretSeed,
        agent_tree: OtsMerkleTree,
    ) -> Result<Self, OtsError> {
        if agent_tree.public_key() != cert.agent_pubkey {
            return Err(OtsError::AddressMismatch);
        }
        Ok(Self {
            cert,
            agent_seed,
            agent_tree,
            next_leaf: 0,
        })
    }

    #[inline]
    pub fn cert(&self) -> &AgentCapabilityCert {
        &self.cert
    }

    /// Sign a spend request with the agent's next monotonic one-time leaf.
    pub fn sign_spend(
        &mut self,
        epoch: u64,
        domain_bit: u8,
        recipient: [u8; 32],
        amount: u64,
        memo_hash: [u8; 32],
    ) -> Result<DelegatedSpendRequest, OtsError> {
        let leaf = self.next_leaf;
        if leaf >= self.agent_tree.public_key().max_signatures() {
            return Err(OtsError::TreeExhausted);
        }
        let msg = DelegatedSpendRequest::signing_bytes(
            &self.cert.cert_id,
            epoch,
            domain_bit,
            &recipient,
            amount,
            &memo_hash,
        );
        let agent_sig = self.agent_tree.sign_leaf_raw(
            &self.agent_seed,
            leaf,
            TxDomain::Express,
            self.cert.header.chain_id,
            &msg,
        )?;
        self.next_leaf = leaf + 1;
        Ok(DelegatedSpendRequest {
            cert_id: self.cert.cert_id,
            epoch,
            domain_bit,
            recipient,
            amount,
            memo_hash,
            agent_sig,
        })
    }
}

/// Exact policy violation class proven by a [`CapabilityBreachProof`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CapabilityBreachKind {
    UnknownCert = 1,
    RevokedCert = 2,
    EpochOutOfWindow = 3,
    DisallowedDomain = 4,
    DisallowedRecipient = 5,
    PerTxCapExceeded = 6,
    PerEpochCapExceeded = 7,
    TotalBudgetExceeded = 8,
    AgentLeafReplay = 9,
    InvalidAgentSignature = 10,
}

/// Compact provable fraud certificate (`<= 640 B`) proving an agent or malicious block proposer
/// attempted to violate a delegated capability certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityBreachProof {
    pub cert_id: [u8; 32],
    pub header: SessionDelegationHeader,
    pub breach_kind: CapabilityBreachKind,
    pub attempted_epoch: u64,
    pub attempted_domain: u8,
    pub attempted_recipient: [u8; 32],
    pub attempted_amount: u64,
    pub observed_total_spent: u64,
    pub observed_epoch_spent: u64,
    pub agent_leaf_index: u32,
    pub request_digest: [u8; 32],
    pub sig_digest: [u8; 32],
}

impl CapabilityBreachProof {
    /// Deterministic compact binary wire encoding strictly `<= 640 B` (exact fixed 236 bytes!)
    /// for embedding inside `UniversalFraudCert` (`<= 4,096 B`).
    pub fn to_compact_fraud_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(236);
        out.extend_from_slice(b"CAPB"); // 4
        out.push(1u8); // version: 1
        out.push(self.breach_kind as u8); // 1
        out.extend_from_slice(&self.cert_id); // 32
        out.extend_from_slice(&self.header.to_bytes()); // 67
        out.extend_from_slice(&self.attempted_epoch.to_le_bytes()); // 8
        out.push(self.attempted_domain); // 1
        out.extend_from_slice(&self.attempted_recipient); // 32
        out.extend_from_slice(&self.attempted_amount.to_le_bytes()); // 8
        out.extend_from_slice(&self.observed_total_spent.to_le_bytes()); // 8
        out.extend_from_slice(&self.observed_epoch_spent.to_le_bytes()); // 8
        out.extend_from_slice(&self.agent_leaf_index.to_le_bytes()); // 4
        out.extend_from_slice(&self.request_digest); // 32
        out.extend_from_slice(&self.sig_digest); // 32
        debug_assert_eq!(out.len(), 238);
        debug_assert!(out.len() <= CAPABILITY_BREACH_PROOF_MAX_BYTES);
        out
    }

    /// Decode a compact [`CapabilityBreachProof`] produced by [`Self::to_compact_fraud_bytes`].
    pub fn from_compact_fraud_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 238 || &bytes[0..4] != b"CAPB" || bytes[4] != 1 {
            return None;
        }
        let breach_kind = match bytes[5] {
            1 => CapabilityBreachKind::UnknownCert,
            2 => CapabilityBreachKind::RevokedCert,
            3 => CapabilityBreachKind::EpochOutOfWindow,
            4 => CapabilityBreachKind::DisallowedDomain,
            5 => CapabilityBreachKind::DisallowedRecipient,
            6 => CapabilityBreachKind::PerTxCapExceeded,
            7 => CapabilityBreachKind::PerEpochCapExceeded,
            8 => CapabilityBreachKind::TotalBudgetExceeded,
            9 => CapabilityBreachKind::AgentLeafReplay,
            10 => CapabilityBreachKind::InvalidAgentSignature,
            _ => return None,
        };
        let cert_id: [u8; 32] = bytes[6..38].try_into().ok()?;
        let header = SessionDelegationHeader::from_bytes(&bytes[38..105])?;
        let attempted_epoch = u64::from_le_bytes(bytes[105..113].try_into().ok()?);
        let attempted_domain = bytes[113];
        let attempted_recipient: [u8; 32] = bytes[114..146].try_into().ok()?;
        let attempted_amount = u64::from_le_bytes(bytes[146..154].try_into().ok()?);
        let observed_total_spent = u64::from_le_bytes(bytes[154..162].try_into().ok()?);
        let observed_epoch_spent = u64::from_le_bytes(bytes[162..170].try_into().ok()?);
        let agent_leaf_index = u32::from_le_bytes(bytes[170..174].try_into().ok()?);
        let request_digest: [u8; 32] = bytes[174..206].try_into().ok()?;
        let sig_digest: [u8; 32] = bytes[206..238].try_into().ok()?;
        Some(Self {
            cert_id,
            header,
            breach_kind,
            attempted_epoch,
            attempted_domain,
            attempted_recipient,
            attempted_amount,
            observed_total_spent,
            observed_epoch_spent,
            agent_leaf_index,
            request_digest,
            sig_digest,
        })
    }

    /// Stateless self-consistency verification of quantitative header breaches (`EpochOutOfWindow`,
    /// `DisallowedDomain`, `TotalBudgetExceeded`).
    ///
    /// H-20: NEVER returns `true` for unverified stateful/signature breach kinds (`_ => false`!).
    /// Use [`Self::verify_with_cert`] for full cryptographic verification against the registered
    /// [`AgentCapabilityCert`] and signed [`DelegatedSpendRequest`].
    pub fn verify_stateless(&self) -> bool {
        if self.request_digest == [0u8; 32] || self.sig_digest == [0u8; 32] {
            return false;
        }
        match self.breach_kind {
            CapabilityBreachKind::EpochOutOfWindow => {
                self.attempted_epoch < self.header.epoch_start
                    || self.attempted_epoch > self.header.epoch_end
            }
            CapabilityBreachKind::DisallowedDomain => {
                !self.attempted_domain.is_power_of_two()
                    || (self.attempted_domain & !self.header.allowed_lane) != 0
            }
            CapabilityBreachKind::TotalBudgetExceeded => self
                .observed_total_spent
                .checked_add(self.attempted_amount)
                .map_or(true, |sum| sum > self.header.max_spend_cap),
            _ => false,
        }
    }

    /// Full cryptographic verification of ANY [`CapabilityBreachProof`] against the registered
    /// [`AgentCapabilityCert`] and signed [`DelegatedSpendRequest`] (H-20).
    pub fn verify_with_cert(
        &self,
        cert: &AgentCapabilityCert,
        req: &DelegatedSpendRequest,
        chain_id: u64,
    ) -> bool {
        if cert.verify_structure_and_signature(chain_id).is_err() {
            return false;
        }
        if !ct_eq_32(&self.cert_id, &cert.cert_id) || self.header != cert.header {
            return false;
        }
        let pre = DelegatedSpendRequest::signing_bytes(
            &req.cert_id,
            req.epoch,
            req.domain_bit,
            &req.recipient,
            req.amount,
            &req.memo_hash,
        );
        let expected_req_digest = sha3_256_domain(b"VRNM_CAP_REQ_V1", &pre);
        let mut sh = Sha3_256::new();
        sh.update(b"VRNM_CAP_SIG_V1");
        sh.update(&req.agent_sig.to_bytes());
        let expected_sig_digest = sh.finalize();
        if !ct_eq_32(&self.request_digest, &expected_req_digest)
            || !ct_eq_32(&self.sig_digest, &expected_sig_digest)
        {
            return false;
        }
        if self.breach_kind == CapabilityBreachKind::InvalidAgentSignature {
            return verify_ots_signature(
                &cert.agent_pubkey,
                TxDomain::Express,
                chain_id,
                &pre,
                &req.agent_sig,
            )
            .is_err();
        }
        // For ALL policy breaches, the agent MUST have genuinely signed the offending request!
        if verify_ots_signature(
            &cert.agent_pubkey,
            TxDomain::Express,
            chain_id,
            &pre,
            &req.agent_sig,
        )
        .is_err()
        {
            return false;
        }
        match self.breach_kind {
            CapabilityBreachKind::EpochOutOfWindow => {
                req.epoch < cert.header.epoch_start || req.epoch > cert.header.epoch_end
            }
            CapabilityBreachKind::DisallowedDomain => {
                !req.domain_bit.is_power_of_two()
                    || (req.domain_bit & !cert.header.allowed_lane) != 0
            }
            CapabilityBreachKind::DisallowedRecipient => {
                !cert.allowed_recipients.is_empty()
                    && cert.allowed_recipients.binary_search(&req.recipient).is_err()
            }
            CapabilityBreachKind::PerTxCapExceeded => {
                req.amount == 0 || req.amount > cert.max_per_tx
            }
            CapabilityBreachKind::PerEpochCapExceeded => self
                .observed_epoch_spent
                .checked_add(req.amount)
                .map_or(true, |sum| sum > cert.max_per_epoch),
            CapabilityBreachKind::TotalBudgetExceeded => self
                .observed_total_spent
                .checked_add(req.amount)
                .map_or(true, |sum| sum > cert.header.max_spend_cap),
            CapabilityBreachKind::RevokedCert | CapabilityBreachKind::AgentLeafReplay => true,
            CapabilityBreachKind::UnknownCert | CapabilityBreachKind::InvalidAgentSignature => {
                false
            }
        }
    }
}

impl fmt::Display for CapabilityBreachProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "CapabilityBreachProof({:?}, amount={}, epoch={})",
            self.breach_kind, self.attempted_amount, self.attempted_epoch
        )
    }
}

impl std::error::Error for CapabilityBreachProof {}

struct TrackedCapability {
    cert: AgentCapabilityCert,
    revoked: bool,
    total_spent: u64,
    epoch_spent: BTreeMap<u64, u64>,
    spent_agent_leaves: BTreeSet<u32>,
}

/// Deterministic consensus ledger tracker enforcing all AGI capability constraints.
pub struct CapabilityLedgerTracker {
    chain_id: u64,
    shard_id: Option<u16>,
    certs: BTreeMap<[u8; 32], TrackedCapability>,
    spent_owner_leaves: BTreeSet<([u8; 32], u32)>,
}

impl CapabilityLedgerTracker {
    pub const fn new(chain_id: u64) -> Self {
        Self {
            chain_id,
            shard_id: None,
            certs: BTreeMap::new(),
            spent_owner_leaves: BTreeSet::new(),
        }
    }

    /// Create a shard-scoped capability ledger tracker enforcing `cert.header.shard_id == shard_id`
    /// (M-10: prevents cross-shard budget multiplication!).
    pub const fn new_for_shard(chain_id: u64, shard_id: u16) -> Self {
        Self {
            chain_id,
            shard_id: Some(shard_id),
            certs: BTreeMap::new(),
            spent_owner_leaves: BTreeSet::new(),
        }
    }

    /// Register a newly issued root-signed [`AgentCapabilityCert`] (burns the owner's OTS leaf).
    ///
    /// H-20: Rejects duplicate `cert_id` (preventing un-revocation and spent-leaf/budget reset!).
    /// M-10: Enforces `cert.header.shard_id == expected_shard` when shard-scoped.
    pub fn register_cert(&mut self, cert: AgentCapabilityCert) -> Result<(), OtsError> {
        cert.verify_structure_and_signature(self.chain_id)?;
        if let Some(expected_shard) = self.shard_id
            && cert.header.shard_id != expected_shard
        {
            return Err(OtsError::InvalidSignature);
        }
        if self.certs.contains_key(&cert.cert_id) {
            return Err(OtsError::InvalidSignature);
        }
        let owner_key = (cert.owner_pubkey.root, cert.owner_sig.leaf_index);
        if self.spent_owner_leaves.contains(&owner_key) {
            return Err(OtsError::InvalidSignature);
        }
        self.spent_owner_leaves.insert(owner_key);
        self.certs.insert(
            cert.cert_id,
            TrackedCapability {
                cert,
                revoked: false,
                total_spent: 0,
                epoch_spent: BTreeMap::new(),
                spent_agent_leaves: BTreeSet::new(),
            },
        );
        Ok(())
    }

    /// Immediately revoke a capability cert using a root-signed [`CapabilityRevocation`].
    pub fn apply_revocation(&mut self, rev: &CapabilityRevocation) -> Result<(), OtsError> {
        let Some(entry) = self.certs.get_mut(&rev.cert_id) else {
            return Err(OtsError::InvalidSignature);
        };
        if rev.revocation_nonce != entry.cert.revocation_nonce {
            return Err(OtsError::InvalidSignature);
        }
        rev.verify(&entry.cert.owner_pubkey, self.chain_id)?;
        let owner_key = (rev.owner_pubkey.root, rev.owner_sig.leaf_index);
        if self.spent_owner_leaves.contains(&owner_key) {
            return Err(OtsError::InvalidSignature);
        }
        self.spent_owner_leaves.insert(owner_key);
        entry.revoked = true;
        Ok(())
    }

    fn build_breach(
        entry_hdr: SessionDelegationHeader,
        req: &DelegatedSpendRequest,
        kind: CapabilityBreachKind,
        total_spent: u64,
        epoch_spent: u64,
    ) -> CapabilityBreachProof {
        let pre = DelegatedSpendRequest::signing_bytes(
            &req.cert_id,
            req.epoch,
            req.domain_bit,
            &req.recipient,
            req.amount,
            &req.memo_hash,
        );
        let request_digest = sha3_256_domain(b"VRNM_CAP_REQ_V1", &pre);
        let mut sh = Sha3_256::new();
        sh.update(b"VRNM_CAP_SIG_V1");
        sh.update(&req.agent_sig.to_bytes());
        let sig_digest = sh.finalize();
        CapabilityBreachProof {
            cert_id: req.cert_id,
            header: entry_hdr,
            breach_kind: kind,
            attempted_epoch: req.epoch,
            attempted_domain: req.domain_bit,
            attempted_recipient: req.recipient,
            attempted_amount: req.amount,
            observed_total_spent: total_spent,
            observed_epoch_spent: epoch_spent,
            agent_leaf_index: req.agent_sig.leaf_index,
            request_digest,
            sig_digest,
        }
    }

    /// Validate and atomically commit an agent spend request.
    ///
    /// H-20: Cryptographically verifies `req.agent_sig` FIRST (before policy checks) so
    /// unauthenticated third parties can NEVER forge policy-breach slashing proofs against honest
    /// agents; uses `checked_add` for spend caps and enforces single-bit `domain_bit`.
    pub fn authorize_and_record_spend(
        &mut self,
        req: &DelegatedSpendRequest,
        current_epoch: u64,
    ) -> Result<(), CapabilityBreachProof> {
        let Some(entry) = self.certs.get_mut(&req.cert_id) else {
            let zero_hdr = SessionDelegationHeader {
                chain_id: self.chain_id,
                shard_id: self.shard_id.unwrap_or(0),
                epoch_start: 0,
                epoch_end: 0,
                max_spend_cap: 0,
                allowed_lane: 0,
                session_key_root: [0u8; 32],
            };
            return Err(Self::build_breach(
                zero_hdr,
                req,
                CapabilityBreachKind::UnknownCert,
                0,
                0,
            ));
        };

        let hdr = entry.cert.header;
        let cur_epoch_spent = entry.epoch_spent.get(&current_epoch).copied().unwrap_or(0);

        // 1. H-20: Cryptographic WOTS+ verification FIRST before attributing ANY policy breach!
        let pre = DelegatedSpendRequest::signing_bytes(
            &req.cert_id,
            req.epoch,
            req.domain_bit,
            &req.recipient,
            req.amount,
            &req.memo_hash,
        );
        if verify_ots_signature(
            &entry.cert.agent_pubkey,
            TxDomain::Express,
            self.chain_id,
            &pre,
            &req.agent_sig,
        )
        .is_err()
        {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::InvalidAgentSignature,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 2. Revocation check.
        if entry.revoked {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::RevokedCert,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 3. Epoch window & request epoch match check.
        if req.epoch != current_epoch
            || current_epoch < hdr.epoch_start
            || current_epoch > hdr.epoch_end
        {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::EpochOutOfWindow,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 4. H-20: Strict single-bit domain bitmask check (blocks multi-bit escalation like CAP_DOMAIN_ALL).
        if !req.domain_bit.is_power_of_two() || (req.domain_bit & !hdr.allowed_lane) != 0 {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::DisallowedDomain,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 5. Monotonic OTS leaf anti-replay check (checked before spend caps so replays are
        //    always classified as AgentLeafReplay).
        if entry.spent_agent_leaves.contains(&req.agent_sig.leaf_index) {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::AgentLeafReplay,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 6. Recipient whitelist check (if configured).
        if !entry.cert.allowed_recipients.is_empty()
            && entry
                .cert
                .allowed_recipients
                .binary_search(&req.recipient)
                .is_err()
        {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::DisallowedRecipient,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 7. Per-tx cap check.
        if req.amount == 0 || req.amount > entry.cert.max_per_tx {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::PerTxCapExceeded,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 8. H-20: Per-epoch cap check using checked_add (eliminates u64::MAX saturating_add bypass).
        let Some(next_epoch_spent) = cur_epoch_spent.checked_add(req.amount) else {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::PerEpochCapExceeded,
                entry.total_spent,
                cur_epoch_spent,
            ));
        };
        if next_epoch_spent > entry.cert.max_per_epoch {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::PerEpochCapExceeded,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 9. H-20: Cumulative total budget check using checked_add (eliminates u64::MAX bypass).
        let Some(next_total_spent) = entry.total_spent.checked_add(req.amount) else {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::TotalBudgetExceeded,
                entry.total_spent,
                cur_epoch_spent,
            ));
        };
        if next_total_spent > hdr.max_spend_cap {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::TotalBudgetExceeded,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // Commit state atomically.
        entry.spent_agent_leaves.insert(req.agent_sig.leaf_index);
        entry.total_spent = next_total_spent;
        entry.epoch_spent.insert(current_epoch, next_epoch_spent);
        Ok(())
    }

    pub fn total_spent(&self, cert_id: &[u8; 32]) -> Option<u64> {
        self.certs.get(cert_id).map(|e| e.total_spent)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_prompt_injected_agent_blocked_on_every_breach_vector() {
        // Adversarial Suite #4 from #29/#56:
        // Root cold wallet issues a tightly scoped capability cert to an AI agent.
        // A prompt-injected agent attempts EVERY breach vector:
        //   1) Over-per-tx spend
        //   2) Disallowed recipient (attacker address)
        //   3) Disallowed domain (Shielded when only Express+Stream allowed)
        //   4) Replay of already-spent agent leaf
        //   5) Over-per-epoch spend
        //   6) Expired epoch spend
        //   7) Over-total-budget drain
        //   8) Spend after owner revocation
        // Every breach is blocked AND emits a compact `<= 640 B` CapabilityBreachProof!
        let chain_id = 31337u64;
        let owner_seed = OtsSecretSeed::from_parts([0x11u8; 32], [0x22u8; 32]);
        let owner_tree = OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();

        let agent_seed = OtsSecretSeed::from_parts([0x33u8; 32], [0x44u8; 32]);
        let agent_tree = OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();

        let vendor_a = [0xAAu8; 32];
        let attacker = [0xEEu8; 32];

        let cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0,
            agent_tree.public_key(),
            chain_id,
            0,
            10,      // epoch_start
            12,      // epoch_end
            1_000,   // max_total_budget
            400,     // max_per_tx
            600,     // max_per_epoch
            CAP_DOMAIN_EXPRESS | CAP_DOMAIN_STREAM_CHANNEL,
            vec![vendor_a],
            99,
        )
        .unwrap();

        let mut tracker = CapabilityLedgerTracker::new(chain_id);
        tracker.register_cert(cert.clone()).unwrap();

        let mut wallet = DelegatedAgentWallet::new(cert.clone(), agent_seed, agent_tree).unwrap();

        // Valid spend #1: 400 vern to vendor_a in epoch 10 (Express).
        let req1 = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor_a, 400, [1u8; 32])
            .unwrap();
        tracker.authorize_and_record_spend(&req1, 10).unwrap();
        assert_eq!(tracker.total_spent(&cert.cert_id), Some(400));

        // Breach 1: Per-tx cap exceeded (401 > 400).
        let r_tx = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor_a, 401, [2u8; 32])
            .unwrap();
        let bp1 = tracker.authorize_and_record_spend(&r_tx, 10).unwrap_err();
        assert_eq!(bp1.breach_kind, CapabilityBreachKind::PerTxCapExceeded);
        let bytes1 = bp1.to_compact_fraud_bytes();
        assert!(bytes1.len() <= CAPABILITY_BREACH_PROOF_MAX_BYTES);
        assert_eq!(CapabilityBreachProof::from_compact_fraud_bytes(&bytes1), Some(bp1));

        // Breach 2: Disallowed recipient (prompt-injected attacker address).
        let r_rec = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, attacker, 100, [3u8; 32])
            .unwrap();
        let bp2 = tracker.authorize_and_record_spend(&r_rec, 10).unwrap_err();
        assert_eq!(bp2.breach_kind, CapabilityBreachKind::DisallowedRecipient);
        assert!(bp2.to_compact_fraud_bytes().len() <= CAPABILITY_BREACH_PROOF_MAX_BYTES);

        // Breach 3: Disallowed domain (Shielded not permitted).
        let r_dom = wallet
            .sign_spend(10, CAP_DOMAIN_SHIELDED, vendor_a, 100, [4u8; 32])
            .unwrap();
        let bp3 = tracker.authorize_and_record_spend(&r_dom, 10).unwrap_err();
        assert_eq!(bp3.breach_kind, CapabilityBreachKind::DisallowedDomain);
        assert!(bp3.verify_stateless());

        // Breach 4: Replay of valid req1 (leaf 0 already burned!).
        let bp4 = tracker.authorize_and_record_spend(&req1, 10).unwrap_err();
        assert_eq!(bp4.breach_kind, CapabilityBreachKind::AgentLeafReplay);

        // Breach 5: Per-epoch cap exceeded (400 + 250 = 650 > 600 in epoch 10).
        let r_ep = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor_a, 250, [5u8; 32])
            .unwrap();
        let bp5 = tracker.authorize_and_record_spend(&r_ep, 10).unwrap_err();
        assert_eq!(bp5.breach_kind, CapabilityBreachKind::PerEpochCapExceeded);

        // Breach 6: Expired epoch (epoch 13 > epoch_end 12).
        let r_exp = wallet
            .sign_spend(13, CAP_DOMAIN_EXPRESS, vendor_a, 100, [6u8; 32])
            .unwrap();
        let bp6 = tracker.authorize_and_record_spend(&r_exp, 13).unwrap_err();
        assert_eq!(bp6.breach_kind, CapabilityBreachKind::EpochOutOfWindow);
        assert!(bp6.verify_stateless());

        // Valid spend #2 in epoch 11: 400 vern (total = 800).
        let req2 = wallet
            .sign_spend(11, CAP_DOMAIN_STREAM_CHANNEL, vendor_a, 400, [7u8; 32])
            .unwrap();
        tracker.authorize_and_record_spend(&req2, 11).unwrap();
        assert_eq!(tracker.total_spent(&cert.cert_id), Some(800));

        // Breach 7: Total budget exceeded (800 + 300 = 1100 > 1000 in fresh epoch 12).
        let r_tot = wallet
            .sign_spend(12, CAP_DOMAIN_EXPRESS, vendor_a, 300, [8u8; 32])
            .unwrap();
        let bp7 = tracker.authorize_and_record_spend(&r_tot, 12).unwrap_err();
        assert_eq!(bp7.breach_kind, CapabilityBreachKind::TotalBudgetExceeded);
        assert!(bp7.verify_stateless());

        // Breach 8: Owner revokes capability -> even a tiny 1-vern spend is immediately blocked!
        let rev = CapabilityRevocation::sign(&owner_tree, &owner_seed, 1, chain_id, cert.cert_id, 99)
            .unwrap();
        tracker.apply_revocation(&rev).unwrap();
        let r_rev = wallet
            .sign_spend(12, CAP_DOMAIN_EXPRESS, vendor_a, 1, [9u8; 32])
            .unwrap();
        let bp8 = tracker.authorize_and_record_spend(&r_rev, 12).unwrap_err();
        assert_eq!(bp8.breach_kind, CapabilityBreachKind::RevokedCert);
        assert!(bp8.to_compact_fraud_bytes().len() <= CAPABILITY_BREACH_PROOF_MAX_BYTES);

        // Total spent NEVER exceeded the authorized 800 vern across all 8 attack vectors!
        assert_eq!(tracker.total_spent(&cert.cert_id), Some(800));
    }

    #[test]
    fn test_h20_m10_sig_first_multibit_domain_u64max_cap_dup_cert_and_shard_isolation() {
        let chain_id = 31337u64;
        let owner_seed = OtsSecretSeed::from_parts([0x51u8; 32], [0x52u8; 32]);
        let owner_tree = OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let agent_seed = OtsSecretSeed::from_parts([0x61u8; 32], [0x62u8; 32]);
        let agent_tree = OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
        let vendor = [0xAAu8; 32];

        let cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0,
            agent_tree.public_key(),
            chain_id,
            7, // shard 7
            10,
            20,
            u64::MAX, // max cap edge case (H-20 saturating_add bypass regression!)
            u64::MAX,
            u64::MAX,
            CAP_DOMAIN_EXPRESS,
            vec![vendor],
            1,
        )
        .unwrap();

        // M-10: Shard-scoped tracker rejects wrong shard_id!
        let mut wrong_shard = CapabilityLedgerTracker::new_for_shard(chain_id, 2);
        assert!(wrong_shard.register_cert(cert.clone()).is_err());

        let mut tracker = CapabilityLedgerTracker::new_for_shard(chain_id, 7);
        tracker.register_cert(cert.clone()).unwrap();

        // H-20: Re-registering the SAME cert_id with a fresh owner leaf MUST be rejected!
        let dup_cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            1, // fresh leaf
            agent_tree.public_key(),
            chain_id,
            7,
            10,
            20,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            CAP_DOMAIN_EXPRESS,
            vec![vendor],
            1,
        )
        .unwrap();
        assert_eq!(dup_cert.cert_id, cert.cert_id);
        assert!(tracker.register_cert(dup_cert).is_err());

        let mut wallet = DelegatedAgentWallet::new(cert.clone(), agent_seed, agent_tree).unwrap();

        // H-20: Forged signature on a policy-violating request MUST classify as InvalidAgentSignature
        // (NEVER a policy breach framing an honest agent!)
        let mut forged_req = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, [0xEEu8; 32], 100, [1u8; 32])
            .unwrap();
        forged_req.amount = 999; // invalidates WOTS+ signature!
        let bp_forged = tracker.authorize_and_record_spend(&forged_req, 10).unwrap_err();
        assert_eq!(bp_forged.breach_kind, CapabilityBreachKind::InvalidAgentSignature);
        assert!(!bp_forged.verify_stateless());

        // H-20: Multi-bit domain_bit (CAP_DOMAIN_ALL = 0x1F) when only Express (0x01) is allowed
        // MUST be rejected as DisallowedDomain!
        let multi_dom = wallet
            .sign_spend(10, CAP_DOMAIN_ALL, vendor, 10, [2u8; 32])
            .unwrap();
        let bp_dom = tracker.authorize_and_record_spend(&multi_dom, 10).unwrap_err();
        assert_eq!(bp_dom.breach_kind, CapabilityBreachKind::DisallowedDomain);
        assert!(bp_dom.verify_stateless());
        assert!(bp_dom.verify_with_cert(&cert, &multi_dom, chain_id));

        // H-20: Spend u64::MAX - 5, then attempt +10 -> checked_add MUST catch overflow even when
        // max_spend_cap == u64::MAX and max_per_epoch == u64::MAX!
        let huge1 = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor, u64::MAX - 5, [3u8; 32])
            .unwrap();
        tracker.authorize_and_record_spend(&huge1, 10).unwrap();
        let huge2 = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor, 10, [4u8; 32])
            .unwrap();
        let bp_ovf = tracker.authorize_and_record_spend(&huge2, 10).unwrap_err();
        assert_eq!(bp_ovf.breach_kind, CapabilityBreachKind::PerEpochCapExceeded);
        assert!(bp_ovf.verify_with_cert(&cert, &huge2, chain_id));
    }
}
