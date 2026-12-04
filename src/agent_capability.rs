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
use std::path::Path;

use crate::field::zeroize_slice;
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

    /// Issue and sign an [`AgentCapabilityCert`] offline from the owner's root WOTS+ Merkle tree
    /// using a crash-safe WAL-burned [`vernam_persist::OneTimeOtsLeaf`] (R15 HIGH-12: required on
    /// `--features mainnet`).
    #[allow(clippy::too_many_arguments)]
    pub fn issue_signed_with_verified_leaf(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        owner_leaf: vernam_persist::OneTimeOtsLeaf,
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
        if epoch_start > epoch_end
            || max_per_tx > max_per_epoch
            || max_per_epoch > max_total_budget
            || allowed_recipients.len() > u16::MAX as usize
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
        let owner_sig = owner_tree.sign_with_verified_leaf(
            owner_seed,
            owner_leaf,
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

    /// Issue and sign an [`AgentCapabilityCert`] using raw `owner_leaf_index` (gated out of
    /// `--features mainnet` builds by R15 HIGH-12; mainnet callers MUST burn a WAL leaf via
    /// [`vernam_persist::OtsWalStore`] and call [`Self::issue_signed_with_verified_leaf`]).
    #[cfg(any(test, not(feature = "mainnet")))]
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
        // L-10: Validate epoch ordering and cap monotonicity BEFORE burning an irreversible
        // owner WOTS+ leaf!
        if epoch_start > epoch_end
            || max_per_tx > max_per_epoch
            || max_per_epoch > max_total_budget
            || allowed_recipients.len() > u16::MAX as usize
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
            || self.max_per_tx > self.max_per_epoch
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

/// Root-signed revocation certificate immediately killing a compromised agent's capability cert
/// starting at `effective_epoch` (closing H-10: causal epoch ordering prevents revoking a cert at
/// epoch `E` from retroactively framing historical honest spends from epochs `< E`!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityRevocation {
    pub cert_id: [u8; 32],
    pub revocation_nonce: u64,
    pub effective_epoch: u64,
    pub owner_pubkey: OtsPublicKey,
    pub owner_sig: OtsSignature,
}

impl CapabilityRevocation {
    fn preimage(cert_id: &[u8; 32], revocation_nonce: u64, effective_epoch: u64) -> [u8; 64] {
        let mut out = [0u8; 64];
        out[0..16].copy_from_slice(b"VRNM_CAP_REVOKE2");
        out[16..48].copy_from_slice(cert_id);
        out[48..56].copy_from_slice(&revocation_nonce.to_le_bytes());
        out[56..64].copy_from_slice(&effective_epoch.to_le_bytes());
        out
    }

    /// Sign a capability revocation using a crash-safe WAL-burned [`vernam_persist::OneTimeOtsLeaf`]
    /// (R15 HIGH-12: required on `--features mainnet`).
    pub fn sign_with_verified_leaf(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        owner_leaf: vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        cert_id: [u8; 32],
        revocation_nonce: u64,
        effective_epoch: u64,
    ) -> Result<Self, OtsError> {
        let msg = Self::preimage(&cert_id, revocation_nonce, effective_epoch);
        let owner_sig = owner_tree.sign_with_verified_leaf(
            owner_seed,
            owner_leaf,
            TxDomain::KeyRotate,
            chain_id,
            &msg,
        )?;
        Ok(Self {
            cert_id,
            revocation_nonce,
            effective_epoch,
            owner_pubkey: owner_tree.public_key(),
            owner_sig,
        })
    }

    /// Sign a capability revocation using raw `owner_leaf_index` (gated out of `--features mainnet`
    /// by R15 HIGH-12; mainnet callers MUST use [`Self::sign_with_verified_leaf`]).
    #[cfg(any(test, not(feature = "mainnet")))]
    pub fn sign(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        owner_leaf_index: u32,
        chain_id: u64,
        cert_id: [u8; 32],
        revocation_nonce: u64,
        effective_epoch: u64,
    ) -> Result<Self, OtsError> {
        let msg = Self::preimage(&cert_id, revocation_nonce, effective_epoch);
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
            effective_epoch,
            owner_pubkey: owner_tree.public_key(),
            owner_sig,
        })
    }

    pub fn verify(&self, expected_owner: &OtsPublicKey, chain_id: u64) -> Result<(), OtsError> {
        if self.owner_pubkey != *expected_owner {
            return Err(OtsError::AddressMismatch);
        }
        let msg = Self::preimage(&self.cert_id, self.revocation_nonce, self.effective_epoch);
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
///
/// R15 HIGH-12: Mainnet builds enforce crash-safe WAL leaf persistence via [`Self::open_with_wal`]
/// and [`Self::sign_spend_with_wal`] (or caller-managed [`Self::sign_spend_with_verified_leaf`]),
/// eliminating volatile RAM `next_leaf = 0` resets that cause WOTS+ two-time signature compromise
/// across agent restarts.
pub struct DelegatedAgentWallet {
    cert: AgentCapabilityCert,
    agent_seed: OtsSecretSeed,
    agent_tree: OtsMerkleTree,
    wal: Option<vernam_persist::OtsWalStore>,
    #[cfg(any(test, not(feature = "mainnet")))]
    next_leaf: u32,
}

impl DelegatedAgentWallet {
    /// Open or initialize a crash-safe WAL-backed [`DelegatedAgentWallet`] persisting monotonic
    /// WOTS+ leaf indices via [`vernam_persist::OtsWalStore`] (`fsync` BEFORE signing, R15 HIGH-12).
    pub fn open_with_wal(
        cert: AgentCapabilityCert,
        agent_seed: OtsSecretSeed,
        agent_tree: OtsMerkleTree,
        wal_dir: impl AsRef<Path>,
    ) -> Result<Self, OtsError> {
        if agent_tree.public_key() != cert.agent_pubkey {
            return Err(OtsError::AddressMismatch);
        }
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AGENT_CAP_WAL_KEY_V1");
        h.update(agent_seed.sk_prf());
        h.update(&cert.agent_pubkey.root);
        let mut wal_key_seed = h.finalize();
        let wal_res =
            vernam_persist::OtsWalStore::open(wal_dir, cert.header.chain_id, wal_key_seed);
        zeroize_slice(&mut wal_key_seed);
        let wal = wal_res.map_err(|e| OtsError::CorruptKeystore(format!("agent WAL open failed: {e:?}")))?;
        #[cfg(any(test, not(feature = "mainnet")))]
        let next_leaf = u32::try_from(wal.next_leaf_index()).unwrap_or(u32::MAX);
        Ok(Self {
            cert,
            agent_seed,
            agent_tree,
            wal: Some(wal),
            #[cfg(any(test, not(feature = "mainnet")))]
            next_leaf,
        })
    }

    /// Construct a volatile in-memory [`DelegatedAgentWallet`] (gated out of `--features mainnet`
    /// by R15 HIGH-12; mainnet agents MUST use [`Self::open_with_wal`]).
    #[cfg(any(test, not(feature = "mainnet")))]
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
            wal: None,
            next_leaf: 0,
        })
    }

    #[inline]
    pub fn cert(&self) -> &AgentCapabilityCert {
        &self.cert
    }

    /// Next unused monotonic WOTS+ leaf index (reads the durable WAL when backed by `OtsWalStore`).
    #[inline]
    pub fn next_leaf_index(&self) -> u64 {
        if let Some(ref wal) = self.wal {
            wal.next_leaf_index()
        } else {
            #[cfg(any(test, not(feature = "mainnet")))]
            {
                self.next_leaf as u64
            }
            #[cfg(all(not(test), feature = "mainnet"))]
            {
                u64::MAX
            }
        }
    }

    /// Burn the next WOTS+ leaf durably to disk (`fsync` + HWM) via the attached `OtsWalStore`
    /// and sign a spend request (R15 HIGH-12: crash-safe mainnet signing entrypoint).
    pub fn sign_spend_with_wal(
        &mut self,
        epoch: u64,
        domain_bit: u8,
        recipient: [u8; 32],
        amount: u64,
        memo_hash: [u8; 32],
    ) -> Result<DelegatedSpendRequest, OtsError> {
        let Some(wal) = self.wal.as_mut() else {
            return Err(OtsError::CorruptKeystore(
                "DelegatedAgentWallet requires crash-safe OtsWalStore (open via open_with_wal)"
                    .into(),
            ));
        };
        if wal.next_leaf_index() >= self.agent_tree.public_key().max_signatures() as u64 {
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
        let msg_digest = sha3_256_domain(b"VRNM_AGENT_SPEND_WAL_V1", &msg);
        let leaf = wal
            .burn_leaf_and_fsync(msg_digest, 0)
            .map_err(|e| OtsError::CorruptKeystore(format!("agent WAL burn failed: {e:?}")))?;
        #[cfg(any(test, not(feature = "mainnet")))]
        {
            self.next_leaf = u32::try_from(wal.next_leaf_index()).unwrap_or(u32::MAX);
        }
        let agent_sig = self.agent_tree.sign_with_verified_leaf(
            &self.agent_seed,
            leaf,
            TxDomain::Express,
            self.cert.header.chain_id,
            &msg,
        )?;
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

    /// Sign a spend request consuming a caller-burned [`vernam_persist::OneTimeOtsLeaf`]
    /// (R15 HIGH-12: mainnet-safe entrypoint for external WAL-managed agent keys).
    pub fn sign_spend_with_verified_leaf(
        &self,
        leaf: vernam_persist::OneTimeOtsLeaf,
        epoch: u64,
        domain_bit: u8,
        recipient: [u8; 32],
        amount: u64,
        memo_hash: [u8; 32],
    ) -> Result<DelegatedSpendRequest, OtsError> {
        let msg = DelegatedSpendRequest::signing_bytes(
            &self.cert.cert_id,
            epoch,
            domain_bit,
            &recipient,
            amount,
            &memo_hash,
        );
        let agent_sig = self.agent_tree.sign_with_verified_leaf(
            &self.agent_seed,
            leaf,
            TxDomain::Express,
            self.cert.header.chain_id,
            &msg,
        )?;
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

    /// Sign a spend request with the agent's next monotonic one-time leaf (uses WAL automatically if
    /// opened via [`Self::open_with_wal`]; gated out of `--features mainnet` by R15 HIGH-12).
    #[cfg(any(test, not(feature = "mainnet")))]
    pub fn sign_spend(
        &mut self,
        epoch: u64,
        domain_bit: u8,
        recipient: [u8; 32],
        amount: u64,
        memo_hash: [u8; 32],
    ) -> Result<DelegatedSpendRequest, OtsError> {
        if self.wal.is_some() {
            return self.sign_spend_with_wal(epoch, domain_bit, recipient, amount, memo_hash);
        }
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

    /// M-02: Zero-crypto stateless CAPB verification is permanently disabled (FAIL-CLOSED).
    ///
    /// Always returns `false` so forged `CAPB` proofs can never pass without verifying the
    /// registered [`AgentCapabilityCert`] and signed [`DelegatedSpendRequest`] via
    /// [`Self::verify_with_cert`] or [`Self::verify_with_witness`].
    pub fn verify_stateless(&self) -> bool {
        let _ = self;
        false
    }

    /// Common cryptographic binding check shared by [`Self::verify_with_cert`] and
    /// [`Self::verify_with_witness`] (H-07):
    /// - Verifies `cert` structure & root OTS signature for `chain_id`.
    /// - Enforces `self.cert_id == cert.cert_id` AND `req.cert_id == cert.cert_id` (no cross-cert framing!).
    /// - Enforces exact field equality between `self` and `req` (epoch, domain, recipient, amount, leaf).
    /// - Verifies `request_digest`, `sig_digest`, and the agent's genuine WOTS+ signature on `req`.
    fn verify_common_binding(
        &self,
        cert: &AgentCapabilityCert,
        req: &DelegatedSpendRequest,
        chain_id: u64,
    ) -> bool {
        if cert.verify_structure_and_signature(chain_id).is_err() {
            return false;
        }
        if !ct_eq_32(&self.cert_id, &cert.cert_id)
            || !ct_eq_32(&req.cert_id, &cert.cert_id)
            || self.header != cert.header
        {
            return false;
        }
        if self.attempted_epoch != req.epoch
            || self.attempted_domain != req.domain_bit
            || !ct_eq_32(&self.attempted_recipient, &req.recipient)
            || self.attempted_amount != req.amount
            || self.agent_leaf_index != req.agent_sig.leaf_index
        {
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
        // For ALL policy breaches, the agent MUST have genuinely signed the offending request!
        verify_ots_signature(
            &cert.agent_pubkey,
            TxDomain::Express,
            chain_id,
            &pre,
            &req.agent_sig,
        )
        .is_ok()
    }

    /// Full cryptographic verification of cert-self-contained [`CapabilityBreachProof`]s against
    /// the registered [`AgentCapabilityCert`] and signed [`DelegatedSpendRequest`] (H-07, H-20).
    ///
    /// Stateful breach kinds (`RevokedCert`, `AgentLeafReplay`, and cumulative `PerEpochCapExceeded`
    /// / `TotalBudgetExceeded` requiring prior ledger spend) strictly return `false` here and MUST
    /// be verified via [`Self::verify_with_witness`] with cryptographic evidence (preventing any
    /// observer of an honest spend from framing the agent!).
    pub fn verify_with_cert(
        &self,
        cert: &AgentCapabilityCert,
        req: &DelegatedSpendRequest,
        chain_id: u64,
    ) -> bool {
        if !self.verify_common_binding(cert, req, chain_id) {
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
            // H-07: Without an authenticated ledger witness, ONLY a single self-exceeding request
            // can prove PerEpochCapExceeded or TotalBudgetExceeded (never trust self.observed_*!).
            CapabilityBreachKind::PerEpochCapExceeded => req.amount > cert.max_per_epoch,
            CapabilityBreachKind::TotalBudgetExceeded => req.amount > cert.header.max_spend_cap,
            // H-07: Stateful/non-policy breaches NEVER pass without cryptographic witness!
            CapabilityBreachKind::RevokedCert
            | CapabilityBreachKind::AgentLeafReplay
            | CapabilityBreachKind::UnknownCert
            | CapabilityBreachKind::InvalidAgentSignature => false,
        }
    }

    /// Full cryptographic verification of ANY [`CapabilityBreachProof`], including stateful
    /// breaches (`RevokedCert`, `AgentLeafReplay`, cumulative `PerEpochCapExceeded`, cumulative
    /// `TotalBudgetExceeded`), backed by an explicit cryptographic [`CapabilityBreachWitness`]
    /// (H-07).
    pub fn verify_with_witness(
        &self,
        cert: &AgentCapabilityCert,
        req: &DelegatedSpendRequest,
        chain_id: u64,
        witness: CapabilityBreachWitness<'_>,
    ) -> bool {
        if !self.verify_common_binding(cert, req, chain_id) {
            return false;
        }
        match (self.breach_kind, witness) {
            (
                CapabilityBreachKind::RevokedCert,
                CapabilityBreachWitness::RevocationInclusion {
                    revocation: rev,
                    inclusion_epoch,
                    inclusion_mac,
                    state_auth_key,
                },
            ) => {
                // H-19: Require consensus-authenticated `inclusion_epoch` (preventing offline
                // backdated `effective_epoch = 0` revocations from retroactively framing honest
                // historical spends!) AND enforce `req.epoch > inclusion_epoch.max(rev.effective_epoch)`.
                let expected_mac = compute_revocation_inclusion_mac(
                    chain_id,
                    rev,
                    inclusion_epoch,
                    state_auth_key,
                );
                let effective_floor = inclusion_epoch.max(rev.effective_epoch);
                ct_eq_32(&inclusion_mac, &expected_mac)
                    && rev.effective_epoch >= inclusion_epoch
                    && req.epoch > effective_floor
                    && ct_eq_32(&rev.cert_id, &cert.cert_id)
                    && rev.revocation_nonce == cert.revocation_nonce
                    && rev.verify(&cert.owner_pubkey, chain_id).is_ok()
            }
            (CapabilityBreachKind::AgentLeafReplay, CapabilityBreachWitness::PriorLeafSpend(prior)) => {
                if !ct_eq_32(&prior.cert_id, &cert.cert_id)
                    || prior.agent_sig.leaf_index != req.agent_sig.leaf_index
                {
                    return false;
                }
                let req_pre = DelegatedSpendRequest::signing_bytes(
                    &req.cert_id,
                    req.epoch,
                    req.domain_bit,
                    &req.recipient,
                    req.amount,
                    &req.memo_hash,
                );
                let prior_pre = DelegatedSpendRequest::signing_bytes(
                    &prior.cert_id,
                    prior.epoch,
                    prior.domain_bit,
                    &prior.recipient,
                    prior.amount,
                    &prior.memo_hash,
                );
                // H-07: Must be TWO DISTINCT agent-signed messages reusing the SAME WOTS+ leaf
                // so an observer merely re-broadcasting one honest spend cannot frame the agent!
                if req_pre == prior_pre {
                    return false;
                }
                verify_ots_signature(
                    &cert.agent_pubkey,
                    TxDomain::Express,
                    chain_id,
                    &prior_pre,
                    &prior.agent_sig,
                )
                .is_ok()
            }
            (
                CapabilityBreachKind::PerEpochCapExceeded,
                CapabilityBreachWitness::PriorSignedSpends {
                    priors,
                    state_auth_key,
                },
            ) => {
                // H-15: Every prior spend MUST carry a consensus-authenticated ledger inclusion
                // MAC proving it was actually committed on-chain (prevents dropped/unexecuted
                // mempool spends from falsely slashing honest agents!).
                let mut seen_leaves = BTreeSet::new();
                seen_leaves.insert(req.agent_sig.leaf_index);
                let mut verified_epoch_spent: u64 = 0;
                for ap in priors {
                    let p = &ap.req;
                    let expected_mac =
                        compute_prior_spend_inclusion_mac(chain_id, p, state_auth_key);
                    if !ct_eq_32(&ap.inclusion_mac, &expected_mac)
                        || !ct_eq_32(&p.cert_id, &cert.cert_id)
                        || p.epoch != req.epoch
                        || p.epoch < cert.header.epoch_start
                        || p.epoch > cert.header.epoch_end
                        || !seen_leaves.insert(p.agent_sig.leaf_index)
                    {
                        return false;
                    }
                    let pre = DelegatedSpendRequest::signing_bytes(
                        &p.cert_id,
                        p.epoch,
                        p.domain_bit,
                        &p.recipient,
                        p.amount,
                        &p.memo_hash,
                    );
                    if verify_ots_signature(
                        &cert.agent_pubkey,
                        TxDomain::Express,
                        chain_id,
                        &pre,
                        &p.agent_sig,
                    )
                    .is_err()
                    {
                        return false;
                    }
                    let Some(next) = verified_epoch_spent.checked_add(p.amount) else {
                        return false;
                    };
                    verified_epoch_spent = next;
                }
                verified_epoch_spent == self.observed_epoch_spent
                    && verified_epoch_spent
                        .checked_add(req.amount)
                        .map_or(true, |sum| sum > cert.max_per_epoch)
            }
            (
                CapabilityBreachKind::TotalBudgetExceeded,
                CapabilityBreachWitness::PriorSignedSpends {
                    priors,
                    state_auth_key,
                },
            ) => {
                // H-15: Require consensus-authenticated ledger inclusion MAC + in-window epoch on
                // every prior spend so unexecuted mempool spends cannot falsely slash honest agents.
                let mut seen_leaves = BTreeSet::new();
                seen_leaves.insert(req.agent_sig.leaf_index);
                let mut verified_total_spent: u64 = 0;
                for ap in priors {
                    let p = &ap.req;
                    let expected_mac =
                        compute_prior_spend_inclusion_mac(chain_id, p, state_auth_key);
                    if !ct_eq_32(&ap.inclusion_mac, &expected_mac)
                        || !ct_eq_32(&p.cert_id, &cert.cert_id)
                        || p.epoch < cert.header.epoch_start
                        || p.epoch > cert.header.epoch_end
                        || p.epoch > req.epoch
                        || !seen_leaves.insert(p.agent_sig.leaf_index)
                    {
                        return false;
                    }
                    let pre = DelegatedSpendRequest::signing_bytes(
                        &p.cert_id,
                        p.epoch,
                        p.domain_bit,
                        &p.recipient,
                        p.amount,
                        &p.memo_hash,
                    );
                    if verify_ots_signature(
                        &cert.agent_pubkey,
                        TxDomain::Express,
                        chain_id,
                        &pre,
                        &p.agent_sig,
                    )
                    .is_err()
                    {
                        return false;
                    }
                    let Some(next) = verified_total_spent.checked_add(p.amount) else {
                        return false;
                    };
                    verified_total_spent = next;
                }
                verified_total_spent == self.observed_total_spent
                    && verified_total_spent
                        .checked_add(req.amount)
                        .map_or(true, |sum| sum > cert.header.max_spend_cap)
            }
            (
                CapabilityBreachKind::RevokedCert
                | CapabilityBreachKind::PerEpochCapExceeded
                | CapabilityBreachKind::TotalBudgetExceeded,
                CapabilityBreachWitness::AuthenticatedLedgerState {
                    commitment,
                    state_auth_key,
                },
            ) => {
                // H-09 & H-10: Require exact pre-mutation binding to `(rejected_leaf_index,
                // rejected_request_digest)` so an already-settled honest spend can NEVER be
                // double-counted under a post-spend state commitment!
                if !commitment.verify(state_auth_key)
                    || commitment.chain_id != chain_id
                    || !ct_eq_32(&commitment.cert_id, &cert.cert_id)
                    || commitment.epoch != req.epoch
                    || commitment.rejected_leaf_index != req.agent_sig.leaf_index
                    || !ct_eq_32(&commitment.rejected_request_digest, &self.request_digest)
                {
                    return false;
                }
                match self.breach_kind {
                    CapabilityBreachKind::RevokedCert => {
                        // M-01: Match RevocationInclusion's strict causal boundary (`req.epoch > rev_ep`)
                        // so an honest in-flight epoch-E spend that raced a same-epoch revocation
                        // can NEVER be slashed!
                        commitment.revoked
                            && commitment
                                .revoked_at_epoch
                                .is_some_and(|rev_ep| req.epoch > rev_ep)
                    }
                    CapabilityBreachKind::PerEpochCapExceeded => {
                        commitment.epoch_spent == self.observed_epoch_spent
                            && commitment
                                .epoch_spent
                                .checked_add(req.amount)
                                .map_or(true, |sum| sum > cert.max_per_epoch)
                    }
                    CapabilityBreachKind::TotalBudgetExceeded => {
                        commitment.total_spent == self.observed_total_spent
                            && commitment
                                .total_spent
                                .checked_add(req.amount)
                                .map_or(true, |sum| sum > cert.header.max_spend_cap)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
}

/// Keyed authenticated pre-mutation snapshot of a capability's consensus ledger state bound to
/// a specific rejected `(rejected_leaf_index, rejected_request_digest)` (closing H-07, H-09, H-10).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityLedgerStateCommitment {
    pub chain_id: u64,
    pub cert_id: [u8; 32],
    pub epoch: u64,
    pub revoked: bool,
    pub revoked_at_epoch: Option<u64>,
    pub total_spent: u64,
    pub epoch_spent: u64,
    pub rejected_leaf_index: u32,
    pub rejected_request_digest: [u8; 32],
    pub auth_mac: [u8; 32],
}

impl CapabilityLedgerStateCommitment {
    #[allow(clippy::too_many_arguments)]
    fn compute_mac(
        chain_id: u64,
        cert_id: &[u8; 32],
        epoch: u64,
        revoked: bool,
        revoked_at_epoch: Option<u64>,
        total_spent: u64,
        epoch_spent: u64,
        rejected_leaf_index: u32,
        rejected_request_digest: &[u8; 32],
        state_auth_key: &[u8; 32],
    ) -> [u8; 32] {
        let mut sh = Sha3_256::new();
        sh.update(b"VRNM_CAP_STATE_COMMIT_V2");
        sh.update(state_auth_key);
        sh.update(&chain_id.to_le_bytes());
        sh.update(cert_id);
        sh.update(&epoch.to_le_bytes());
        sh.update(&[u8::from(revoked)]);
        sh.update(&[u8::from(revoked_at_epoch.is_some())]);
        sh.update(&revoked_at_epoch.unwrap_or(0).to_le_bytes());
        sh.update(&total_spent.to_le_bytes());
        sh.update(&epoch_spent.to_le_bytes());
        sh.update(&rejected_leaf_index.to_le_bytes());
        sh.update(rejected_request_digest);
        sh.finalize()
    }

    pub fn verify(&self, state_auth_key: &[u8; 32]) -> bool {
        let expected = Self::compute_mac(
            self.chain_id,
            &self.cert_id,
            self.epoch,
            self.revoked,
            self.revoked_at_epoch,
            self.total_spent,
            self.epoch_spent,
            self.rejected_leaf_index,
            &self.rejected_request_digest,
            state_auth_key,
        );
        ct_eq_32(&self.auth_mac, &expected)
    }
}

/// Compute the consensus-authenticated MAC binding a [`CapabilityRevocation`] to the exact
/// consensus `inclusion_epoch` at which it entered the ledger (closing H-19).
pub fn compute_revocation_inclusion_mac(
    chain_id: u64,
    rev: &CapabilityRevocation,
    inclusion_epoch: u64,
    state_auth_key: &[u8; 32],
) -> [u8; 32] {
    let mut sh = Sha3_256::new();
    sh.update(b"VRNM_CAP_REV_INCL_V1");
    sh.update(state_auth_key);
    sh.update(&chain_id.to_le_bytes());
    sh.update(&rev.cert_id);
    sh.update(&rev.revocation_nonce.to_le_bytes());
    sh.update(&rev.effective_epoch.to_le_bytes());
    sh.update(&inclusion_epoch.to_le_bytes());
    sh.finalize()
}

/// Consensus-authenticated inclusion proof proving a prior [`DelegatedSpendRequest`] was
/// actually committed on-chain before a breaching request (closing H-15).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthenticatedPriorSpend {
    pub req: DelegatedSpendRequest,
    pub inclusion_mac: [u8; 32],
}

/// Compute the consensus-authenticated ledger inclusion MAC for a committed prior
/// [`DelegatedSpendRequest`] (closing H-15).
pub fn compute_prior_spend_inclusion_mac(
    chain_id: u64,
    req: &DelegatedSpendRequest,
    state_auth_key: &[u8; 32],
) -> [u8; 32] {
    let pre = DelegatedSpendRequest::signing_bytes(
        &req.cert_id,
        req.epoch,
        req.domain_bit,
        &req.recipient,
        req.amount,
        &req.memo_hash,
    );
    let req_digest = sha3_256_domain(b"VRNM_CAP_REQ_V1", &pre);
    let mut sh = Sha3_256::new();
    sh.update(b"VRNM_CAP_PRIOR_INCL_V1");
    sh.update(state_auth_key);
    sh.update(&chain_id.to_le_bytes());
    sh.update(&req.cert_id);
    sh.update(&req.epoch.to_le_bytes());
    sh.update(&req.agent_sig.leaf_index.to_le_bytes());
    sh.update(&req_digest);
    sh.finalize()
}

/// Cryptographic witness proving a stateful [`CapabilityBreachKind`] violation (H-07, H-15, H-19).
pub enum CapabilityBreachWitness<'a> {
    /// Owner-signed [`CapabilityRevocation`] bound to consensus `inclusion_epoch` (H-19).
    RevocationInclusion {
        revocation: &'a CapabilityRevocation,
        inclusion_epoch: u64,
        inclusion_mac: [u8; 32],
        state_auth_key: &'a [u8; 32],
    },
    /// Second distinct agent-signed [`DelegatedSpendRequest`] on the same WOTS+ leaf proving
    /// `AgentLeafReplay` (double-signing).
    PriorLeafSpend(&'a DelegatedSpendRequest),
    /// Distinct consensus-committed prior [`AuthenticatedPriorSpend`]s whose cumulative sum plus
    /// `req.amount` exceeds `max_per_epoch` or `max_spend_cap` (H-15).
    PriorSignedSpends {
        priors: &'a [AuthenticatedPriorSpend],
        state_auth_key: &'a [u8; 32],
    },
    /// Consensus-authenticated ledger state commitment for `RevokedCert`, `PerEpochCapExceeded`,
    /// or `TotalBudgetExceeded`.
    AuthenticatedLedgerState {
        commitment: &'a CapabilityLedgerStateCommitment,
        state_auth_key: &'a [u8; 32],
    },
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

#[derive(Clone)]
struct TrackedCapability {
    cert: AgentCapabilityCert,
    revoked: bool,
    revoked_at_epoch: Option<u64>,
    total_spent: u64,
    epoch_spent: BTreeMap<u64, u64>,
    spent_agent_leaves: BTreeSet<u32>,
    /// Canonical request digest recorded for each committed agent WOTS+ leaf (H-15).
    committed_leaf_digests: BTreeMap<u32, [u8; 32]>,
}

/// Deterministic consensus ledger tracker enforcing all AGI capability constraints.
#[derive(Clone)]
pub struct CapabilityLedgerTracker {
    chain_id: u64,
    shard_id: Option<u16>,
    /// Monotonic consensus epoch watermark (H-16: prevents backward epoch regression!).
    last_epoch: u64,
    certs: BTreeMap<[u8; 32], TrackedCapability>,
    /// R15 HIGH-13: Unified global WOTS+ spent-leaf registry keyed by `(pubkey.root, leaf_index)`
    /// across ALL owner cert-issuance leaves, ALL owner revocation leaves, AND ALL agent spend
    /// leaves across EVERY registered certificate (eliminating cross-cert & owner/agent reuse!).
    spent_leaves: BTreeSet<([u8; 32], u32)>,
}

impl CapabilityLedgerTracker {
    pub const fn new(chain_id: u64) -> Self {
        Self {
            chain_id,
            shard_id: None,
            last_epoch: 0,
            certs: BTreeMap::new(),
            spent_leaves: BTreeSet::new(),
        }
    }

    /// Create a shard-scoped capability ledger tracker enforcing `cert.header.shard_id == shard_id`
    /// (M-10: prevents cross-shard budget multiplication!).
    pub const fn new_for_shard(chain_id: u64, shard_id: u16) -> Self {
        Self {
            chain_id,
            shard_id: Some(shard_id),
            last_epoch: 0,
            certs: BTreeMap::new(),
            spent_leaves: BTreeSet::new(),
        }
    }

    /// Read-only O(log N) query checking whether `(pubkey_root, leaf_index)` has already been
    /// burned ANYWHERE in this tracker (owner issuance, owner revocation, or any active/expired
    /// cert's agent spend; R15 HIGH-13 & HIGH-14).
    #[inline]
    pub fn is_leaf_spent(&self, pubkey_root: &[u8; 32], leaf_index: u32) -> bool {
        self.spent_leaves.contains(&(*pubkey_root, leaf_index))
    }

    /// Consensus chain ID bound to this capability ledger tracker.
    #[inline]
    pub const fn chain_id(&self) -> u64 {
        self.chain_id
    }

    /// Highest consensus epoch committed on this tracker (H-16).
    #[inline]
    pub const fn last_epoch(&self) -> u64 {
        self.last_epoch
    }

    /// Monotonically advance the tracker's consensus epoch watermark (H-16).
    pub fn advance_epoch(&mut self, epoch: u64) -> Result<(), CapabilityBreachKind> {
        if epoch < self.last_epoch {
            return Err(CapabilityBreachKind::EpochOutOfWindow);
        }
        self.last_epoch = epoch;
        Ok(())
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
        if self.spent_leaves.contains(&owner_key) {
            return Err(OtsError::InvalidSignature);
        }
        self.spent_leaves.insert(owner_key);
        self.certs.insert(
            cert.cert_id,
            TrackedCapability {
                cert,
                revoked: false,
                revoked_at_epoch: None,
                total_spent: 0,
                epoch_spent: BTreeMap::new(),
                spent_agent_leaves: BTreeSet::new(),
                committed_leaf_digests: BTreeMap::new(),
            },
        );
        Ok(())
    }

    /// Immediately revoke a capability cert starting at `rev.effective_epoch` using a root-signed
    /// [`CapabilityRevocation`] at consensus `current_epoch` (H-10, H-16, H-19).
    ///
    /// Strictly rejects non-monotonic `current_epoch < self.last_epoch` AND backdated revocations
    /// (`rev.effective_epoch < current_epoch`), and NEVER delays an already-recorded `revoked_at_epoch`.
    pub fn apply_revocation(
        &mut self,
        rev: &CapabilityRevocation,
        current_epoch: u64,
    ) -> Result<(), OtsError> {
        // H-16: Reject non-monotonic consensus epoch regression!
        if current_epoch < self.last_epoch {
            return Err(OtsError::InvalidSignature);
        }
        // H-19: Reject offline backdated revocations (`effective_epoch < current_epoch`).
        if rev.effective_epoch < current_epoch {
            return Err(OtsError::InvalidSignature);
        }
        let Some(entry) = self.certs.get_mut(&rev.cert_id) else {
            return Err(OtsError::InvalidSignature);
        };
        if rev.revocation_nonce != entry.cert.revocation_nonce {
            return Err(OtsError::InvalidSignature);
        }
        // M-01 / H-19: Permit strictly earlier emergency revocation (`current_epoch <= new_ep < prev_ep`),
        // while still forbidding delaying, repeating, or backdating `< current_epoch`!
        if let Some(prev_ep) = entry.revoked_at_epoch
            && rev.effective_epoch >= prev_ep
        {
            return Err(OtsError::InvalidSignature);
        }
        rev.verify(&entry.cert.owner_pubkey, self.chain_id)?;
        let owner_key = (rev.owner_pubkey.root, rev.owner_sig.leaf_index);
        if self.spent_leaves.contains(&owner_key) {
            return Err(OtsError::InvalidSignature);
        }
        self.spent_leaves.insert(owner_key);
        entry.revoked = true;
        entry.revoked_at_epoch = Some(rev.effective_epoch);
        if current_epoch > self.last_epoch {
            self.last_epoch = current_epoch;
        }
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

        // 2. Monotonic OTS leaf anti-replay check BEFORE revocation/caps so replayed historical
        //    spends are always classified accurately as `AgentLeafReplay` (L-10 & R15 HIGH-13:
        //    checks BOTH per-cert spent leaves AND unified global `(pubkey_root, leaf_index)` set
        //    to block cross-cert and owner/agent WOTS+ leaf reuse!).
        let agent_leaf_key = (entry.cert.agent_pubkey.root, req.agent_sig.leaf_index);
        if entry.spent_agent_leaves.contains(&req.agent_sig.leaf_index)
            || self.spent_leaves.contains(&agent_leaf_key)
        {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::AgentLeafReplay,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 3. Epoch window, request epoch match, & monotonic epoch watermark check BEFORE revocation (L-10, H-16).
        if current_epoch < self.last_epoch
            || req.epoch != current_epoch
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

        // 4. Causal revocation check (H-10): only active for epochs >= revoked_at_epoch.
        if entry.revoked
            && entry
                .revoked_at_epoch
                .is_none_or(|rev_ep| current_epoch >= rev_ep)
        {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::RevokedCert,
                entry.total_spent,
                cur_epoch_spent,
            ));
        }

        // 5. H-20: Strict single-bit domain bitmask check (blocks multi-bit escalation like CAP_DOMAIN_ALL).
        if !req.domain_bit.is_power_of_two() || (req.domain_bit & !hdr.allowed_lane) != 0 {
            return Err(Self::build_breach(
                hdr,
                req,
                CapabilityBreachKind::DisallowedDomain,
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

        // Commit state atomically, recording committed request digest (H-15), unified global
        // spent leaf (R15 HIGH-13), and monotonic epoch (H-16).
        let committed_digest = sha3_256_domain(b"VRNM_CAP_REQ_V1", &pre);
        entry.spent_agent_leaves.insert(req.agent_sig.leaf_index);
        entry
            .committed_leaf_digests
            .insert(req.agent_sig.leaf_index, committed_digest);
        entry.total_spent = next_total_spent;
        entry.epoch_spent.insert(current_epoch, next_epoch_spent);
        self.spent_leaves.insert(agent_leaf_key);
        if current_epoch > self.last_epoch {
            self.last_epoch = current_epoch;
        }
        Ok(())
    }

    /// Issue a consensus-authenticated [`AuthenticatedPriorSpend`] proving that `committed_req`
    /// was genuinely executed and committed on-chain (closing H-15).
    ///
    /// Returns `None` if `committed_req` was dropped in mempool or never committed on this ledger!
    pub fn sign_prior_spend_inclusion(
        &self,
        committed_req: &DelegatedSpendRequest,
        state_auth_key: &[u8; 32],
    ) -> Option<AuthenticatedPriorSpend> {
        let entry = self.certs.get(&committed_req.cert_id)?;
        let recorded_digest = entry
            .committed_leaf_digests
            .get(&committed_req.agent_sig.leaf_index)?;
        let pre = DelegatedSpendRequest::signing_bytes(
            &committed_req.cert_id,
            committed_req.epoch,
            committed_req.domain_bit,
            &committed_req.recipient,
            committed_req.amount,
            &committed_req.memo_hash,
        );
        let req_digest = sha3_256_domain(b"VRNM_CAP_REQ_V1", &pre);
        if !ct_eq_32(recorded_digest, &req_digest) {
            return None;
        }
        let inclusion_mac =
            compute_prior_spend_inclusion_mac(self.chain_id, committed_req, state_auth_key);
        Some(AuthenticatedPriorSpend {
            req: committed_req.clone(),
            inclusion_mac,
        })
    }

    pub fn total_spent(&self, cert_id: &[u8; 32]) -> Option<u64> {
        self.certs.get(cert_id).map(|e| e.total_spent)
    }

    pub fn is_revoked(&self, cert_id: &[u8; 32]) -> Option<bool> {
        self.certs.get(cert_id).map(|e| e.revoked)
    }

    pub fn cert(&self, cert_id: &[u8; 32]) -> Option<&AgentCapabilityCert> {
        self.certs.get(cert_id).map(|e| &e.cert)
    }

    /// Produce a consensus-authenticated pre-mutation [`CapabilityLedgerStateCommitment`] bound
    /// strictly to a rejected `req` (closing H-07 & H-09).
    ///
    /// Returns `None` if `req.agent_sig.leaf_index` is ALREADY in `spent_agent_leaves`, making it
    /// mathematically impossible to double-count an already-settled honest spend under a post-spend
    /// state commitment!
    pub fn sign_state_commitment(
        &self,
        rejected_req: &DelegatedSpendRequest,
        epoch: u64,
        state_auth_key: &[u8; 32],
    ) -> Option<CapabilityLedgerStateCommitment> {
        let entry = self.certs.get(&rejected_req.cert_id)?;
        // H-09 / R15 HIGH-13: NEVER sign a breach state commitment for a leaf already settled honestly!
        if entry
            .spent_agent_leaves
            .contains(&rejected_req.agent_sig.leaf_index)
            || self
                .spent_leaves
                .contains(&(entry.cert.agent_pubkey.root, rejected_req.agent_sig.leaf_index))
        {
            return None;
        }
        // HIGH-17: Enforce exact epoch match, monotonic ledger epoch (`epoch >= self.last_epoch`),
        // and certificate validity window so a dropped earlier-epoch request can NEVER be
        // retroactively slashed using spends committed in a later epoch!
        if epoch != rejected_req.epoch
            || epoch < self.last_epoch
            || !(entry.cert.header.epoch_start..=entry.cert.header.epoch_end).contains(&epoch)
        {
            return None;
        }
        let pre = DelegatedSpendRequest::signing_bytes(
            &rejected_req.cert_id,
            rejected_req.epoch,
            rejected_req.domain_bit,
            &rejected_req.recipient,
            rejected_req.amount,
            &rejected_req.memo_hash,
        );
        let rejected_request_digest = sha3_256_domain(b"VRNM_CAP_REQ_V1", &pre);
        let epoch_spent = entry.epoch_spent.get(&epoch).copied().unwrap_or(0);
        let auth_mac = CapabilityLedgerStateCommitment::compute_mac(
            self.chain_id,
            &rejected_req.cert_id,
            epoch,
            entry.revoked,
            entry.revoked_at_epoch,
            entry.total_spent,
            epoch_spent,
            rejected_req.agent_sig.leaf_index,
            &rejected_request_digest,
            state_auth_key,
        );
        Some(CapabilityLedgerStateCommitment {
            chain_id: self.chain_id,
            cert_id: rejected_req.cert_id,
            epoch,
            revoked: entry.revoked,
            revoked_at_epoch: entry.revoked_at_epoch,
            total_spent: entry.total_spent,
            epoch_spent,
            rejected_leaf_index: rejected_req.agent_sig.leaf_index,
            rejected_request_digest,
            auth_mac,
        })
    }

    /// M-08 / M-09: Pure read-only validation of a capability runtime action taking an explicit
    /// `prior_bundle_outflow` (aggregated across earlier legs of the same atomic `AgiIntentBundle`),
    /// returning the new cumulative `bundle_outflow` without cloning or mutating tracker state!
    pub fn validate_runtime_action_with_bundle_outflow(
        &self,
        cert_id: &[u8; 32],
        current_epoch: u64,
        domain_bit: u8,
        transfers: &[([u8; 32], u64)],
        prior_bundle_outflow: u64,
    ) -> Result<u64, CapabilityBreachKind> {
        let Some(entry) = self.certs.get(cert_id) else {
            return Err(CapabilityBreachKind::UnknownCert);
        };
        // H-16: Reject backward epoch regression before evaluating revocation, expiry, or caps!
        if current_epoch < self.last_epoch {
            return Err(CapabilityBreachKind::EpochOutOfWindow);
        }
        if entry.revoked
            && entry
                .revoked_at_epoch
                .is_none_or(|rev_ep| current_epoch >= rev_ep)
        {
            return Err(CapabilityBreachKind::RevokedCert);
        }
        let hdr = entry.cert.header;
        if current_epoch < hdr.epoch_start || current_epoch > hdr.epoch_end {
            return Err(CapabilityBreachKind::EpochOutOfWindow);
        }
        if !domain_bit.is_power_of_two() || (domain_bit & !hdr.allowed_lane) != 0 {
            return Err(CapabilityBreachKind::DisallowedDomain);
        }
        let mut leg_outflow: u64 = 0;
        let mut has_zero_transfer = false;
        for (recip, amt) in transfers {
            if *amt == 0 {
                has_zero_transfer = true;
            }
            if !entry.cert.allowed_recipients.is_empty()
                && entry.cert.allowed_recipients.binary_search(recip).is_err()
            {
                return Err(CapabilityBreachKind::DisallowedRecipient);
            }
            if *amt > entry.cert.max_per_tx {
                return Err(CapabilityBreachKind::PerTxCapExceeded);
            }
            leg_outflow = leg_outflow
                .checked_add(*amt)
                .ok_or(CapabilityBreachKind::PerTxCapExceeded)?;
        }
        // H-16: Reject zero-amount padding transfers whenever total outflow is non-zero.
        if leg_outflow > 0 && has_zero_transfer {
            return Err(CapabilityBreachKind::DisallowedRecipient);
        }
        // M-08: Enforce `prior_bundle_outflow + leg_outflow <= cert.max_per_tx` across the ENTIRE
        // atomic bundle so splitting outflows across multiple InvokeProgram legs cannot bypass max_per_tx!
        let next_bundle_outflow = prior_bundle_outflow
            .checked_add(leg_outflow)
            .ok_or(CapabilityBreachKind::PerTxCapExceeded)?;
        if next_bundle_outflow > entry.cert.max_per_tx {
            return Err(CapabilityBreachKind::PerTxCapExceeded);
        }
        let cur_epoch_spent = entry.epoch_spent.get(&current_epoch).copied().unwrap_or(0);
        let next_epoch_spent = cur_epoch_spent
            .checked_add(next_bundle_outflow)
            .ok_or(CapabilityBreachKind::PerEpochCapExceeded)?;
        if next_epoch_spent > entry.cert.max_per_epoch {
            return Err(CapabilityBreachKind::PerEpochCapExceeded);
        }
        let next_total_spent = entry
            .total_spent
            .checked_add(next_bundle_outflow)
            .ok_or(CapabilityBreachKind::TotalBudgetExceeded)?;
        if next_total_spent > hdr.max_spend_cap {
            return Err(CapabilityBreachKind::TotalBudgetExceeded);
        }
        Ok(next_bundle_outflow)
    }

    /// M-09 / M-26: Commit aggregated bundle outflow for `cert_id` at `current_epoch`, enforcing
    /// revocation, `epoch_start..=epoch_end`, `max_per_tx`, `max_per_epoch`, and `max_spend_cap`
    /// unconditionally so direct callers can NEVER bypass certificate bounds.
    pub fn commit_runtime_outflow(
        &mut self,
        cert_id: &[u8; 32],
        current_epoch: u64,
        total_bundle_outflow: u64,
    ) -> Result<(), CapabilityBreachKind> {
        if current_epoch < self.last_epoch {
            return Err(CapabilityBreachKind::EpochOutOfWindow);
        }
        let Some(entry) = self.certs.get_mut(cert_id) else {
            return Err(CapabilityBreachKind::UnknownCert);
        };
        if entry.revoked
            && entry
                .revoked_at_epoch
                .is_none_or(|rev_ep| current_epoch >= rev_ep)
        {
            return Err(CapabilityBreachKind::RevokedCert);
        }
        let hdr = &entry.cert.header;
        if current_epoch < hdr.epoch_start || current_epoch > hdr.epoch_end {
            return Err(CapabilityBreachKind::EpochOutOfWindow);
        }
        if total_bundle_outflow > entry.cert.max_per_tx {
            return Err(CapabilityBreachKind::PerTxCapExceeded);
        }
        let cur_epoch_spent = entry.epoch_spent.get(&current_epoch).copied().unwrap_or(0);
        let next_epoch_spent = cur_epoch_spent
            .checked_add(total_bundle_outflow)
            .ok_or(CapabilityBreachKind::PerEpochCapExceeded)?;
        let next_total_spent = entry
            .total_spent
            .checked_add(total_bundle_outflow)
            .ok_or(CapabilityBreachKind::TotalBudgetExceeded)?;
        if next_epoch_spent > entry.cert.max_per_epoch {
            return Err(CapabilityBreachKind::PerEpochCapExceeded);
        }
        if next_total_spent > hdr.max_spend_cap {
            return Err(CapabilityBreachKind::TotalBudgetExceeded);
        }
        entry.total_spent = next_total_spent;
        entry.epoch_spent.insert(current_epoch, next_epoch_spent);
        if current_epoch > self.last_epoch {
            self.last_epoch = current_epoch;
        }
        Ok(())
    }

    /// Compute the canonical domain-separated digest of a runtime `transfers` slice that must be
    /// bound into `DelegatedSpendRequest::memo_hash` for [`Self::authorize_and_record_runtime_action`]
    /// (closing H-16 multi-transfer recipient redirection).
    pub fn runtime_transfers_memo_hash(transfers: &[([u8; 32], u64)]) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_CAP_RUNTIME_TRANSFERS_V1");
        h.update(&(transfers.len() as u64).to_le_bytes());
        for (recip, amt) in transfers {
            h.update(recip);
            h.update(&amt.to_le_bytes());
        }
        h.finalize()
    }

    /// Enforce capability policy AND cryptographic WOTS+ agent signature verification for an
    /// `ObjectOwner::Capability(cert_id)` runtime invocation (M-09 / M-26 / H-16): verifies the
    /// agent's signed [`DelegatedSpendRequest`] (burning its one-time WOTS+ leaf), cryptographically
    /// binds the exact canonical `transfers` slice to `spend_req.memo_hash`, checks cert existence,
    /// non-revocation, epoch window, single-bit domain bitmask, recipient allowlist, per-tx cap,
    /// per-epoch cap, and cumulative total budget, and atomically records the outflow.
    pub fn authorize_and_record_runtime_action(
        &mut self,
        spend_req: &DelegatedSpendRequest,
        current_epoch: u64,
        domain_bit: u8,
        transfers: &[([u8; 32], u64)],
    ) -> Result<(), CapabilityBreachKind> {
        let total_outflow = self.validate_runtime_action_with_bundle_outflow(
            &spend_req.cert_id,
            current_epoch,
            domain_bit,
            transfers,
            0,
        )?;
        let expected_memo = Self::runtime_transfers_memo_hash(transfers);
        if spend_req.domain_bit != domain_bit
            || spend_req.epoch != current_epoch
            || spend_req.amount != total_outflow
            || !crate::keccak::ct_eq_32(&spend_req.memo_hash, &expected_memo)
        {
            return Err(CapabilityBreachKind::InvalidAgentSignature);
        }
        if transfers.len() == 1 && !crate::keccak::ct_eq_32(&spend_req.recipient, &transfers[0].0) {
            return Err(CapabilityBreachKind::DisallowedRecipient);
        }
        self.authorize_and_record_spend(spend_req, current_epoch)
            .map_err(|proof| proof.breach_kind)?;
        Ok(())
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
        // M-02: Zero-crypto verify_stateless fails closed; verify_with_cert passes!
        assert!(!bp3.verify_stateless());
        assert!(bp3.verify_with_cert(&cert, &r_dom, chain_id));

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
        assert!(!bp6.verify_stateless());
        assert!(bp6.verify_with_cert(&cert, &r_exp, chain_id));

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
        // H-07 & H-15: Cumulative budget breach MUST require consensus-authenticated prior-spend
        // inclusion proofs (unexecuted mempool spends cannot forge inclusion_mac)!
        let prior_auth_key = [0x44u8; 32];
        let p1 = tracker
            .sign_prior_spend_inclusion(&req1, &prior_auth_key)
            .unwrap();
        let p2 = tracker
            .sign_prior_spend_inclusion(&req2, &prior_auth_key)
            .unwrap();
        assert!(!bp7.verify_stateless());
        assert!(!bp7.verify_with_cert(&cert, &r_tot, chain_id));
        assert!(bp7.verify_with_witness(
            &cert,
            &r_tot,
            chain_id,
            CapabilityBreachWitness::PriorSignedSpends {
                priors: &[p1, p2],
                state_auth_key: &prior_auth_key,
            },
        ));

        // H-19 regression: Backdated offline revocation (`effective_epoch = 0`) at current_epoch = 11
        // MUST be rejected by `apply_revocation` AND cannot retroactively frame honest epoch-10 spend!
        let backdated_rev = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            2,
            chain_id,
            cert.cert_id,
            99,
            0,
        )
        .unwrap();
        assert!(tracker.apply_revocation(&backdated_rev, 11).is_err());

        // Breach 8: Owner revokes capability effective at epoch 11 (at current_epoch 11) -> epoch 12
        // spend is blocked and proves under consensus-authenticated RevocationInclusion!
        let auth_key = [0x44u8; 32];
        let rev = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            1,
            chain_id,
            cert.cert_id,
            99,
            11,
        )
        .unwrap();
        tracker.apply_revocation(&rev, 11).unwrap();
        let rev_incl_mac = compute_revocation_inclusion_mac(chain_id, &rev, 11, &auth_key);
        let r_rev = wallet
            .sign_spend(12, CAP_DOMAIN_EXPRESS, vendor_a, 1, [9u8; 32])
            .unwrap();
        let bp8 = tracker.authorize_and_record_spend(&r_rev, 12).unwrap_err();
        assert_eq!(bp8.breach_kind, CapabilityBreachKind::RevokedCert);
        assert!(bp8.to_compact_fraud_bytes().len() <= CAPABILITY_BREACH_PROOF_MAX_BYTES);
        // H-07: RevokedCert requires cryptographic revocation witness (NEVER unconditional true!).
        assert!(!bp8.verify_with_cert(&cert, &r_rev, chain_id));
        assert!(bp8.verify_with_witness(
            &cert,
            &r_rev,
            chain_id,
            CapabilityBreachWitness::RevocationInclusion {
                revocation: &rev,
                inclusion_epoch: 11,
                inclusion_mac: rev_incl_mac,
                state_auth_key: &auth_key,
            },
        ));
        // H-10 / H-19 regression: historical honest spend `req1` (epoch 10 < effective_epoch 11)
        // MUST NOT verify as RevokedCert under `rev` or backdated `backdated_rev`!
        let fake_retro_rev = CapabilityLedgerTracker::build_breach(
            cert.header,
            &req1,
            CapabilityBreachKind::RevokedCert,
            800,
            400,
        );
        assert!(
            !fake_retro_rev.verify_with_witness(
                &cert,
                &req1,
                chain_id,
                CapabilityBreachWitness::RevocationInclusion {
                    revocation: &rev,
                    inclusion_epoch: 11,
                    inclusion_mac: rev_incl_mac,
                    state_auth_key: &auth_key,
                },
            ),
            "H-10 regression: revocation at epoch 11 MUST NOT retroactively frame honest epoch-10 spend"
        );
        let bad_incl_mac = compute_revocation_inclusion_mac(chain_id, &backdated_rev, 11, &auth_key);
        assert!(
            !fake_retro_rev.verify_with_witness(
                &cert,
                &req1,
                chain_id,
                CapabilityBreachWitness::RevocationInclusion {
                    revocation: &backdated_rev,
                    inclusion_epoch: 11,
                    inclusion_mac: bad_incl_mac,
                    state_auth_key: &auth_key,
                },
            ),
            "H-19 regression: backdated revocation effective_epoch=0 at inclusion_epoch=11 MUST fail"
        );
        // H-09 regression: tracker MUST refuse to sign a state commitment for already-settled leaf `req1`!
        assert!(
            tracker
                .sign_state_commitment(&req1, 10, &auth_key)
                .is_none(),
            "H-09 regression: sign_state_commitment MUST return None for already-settled leaf"
        );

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
        assert!(!bp_dom.verify_stateless());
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
        let auth_key = [0x99u8; 32];
        let auth_huge1 = tracker
            .sign_prior_spend_inclusion(&huge1, &auth_key)
            .unwrap();
        // H-07 & H-15: Cumulative overflow breach requires consensus-authenticated prior-spend or ledger witness!
        assert!(!bp_ovf.verify_with_cert(&cert, &huge2, chain_id));
        assert!(bp_ovf.verify_with_witness(
            &cert,
            &huge2,
            chain_id,
            CapabilityBreachWitness::PriorSignedSpends {
                priors: &[auth_huge1],
                state_auth_key: &auth_key,
            },
        ));
        // H-09 regression: tracker refuses to sign a state commitment for already-settled `huge1`,
        // and signs a pre-mutation commitment strictly bound to rejected `huge2`!
        assert!(tracker.sign_state_commitment(&huge1, 10, &auth_key).is_none());
        let commit = tracker
            .sign_state_commitment(&huge2, 10, &auth_key)
            .unwrap();
        assert!(bp_ovf.verify_with_witness(
            &cert,
            &huge2,
            chain_id,
            CapabilityBreachWitness::AuthenticatedLedgerState {
                commitment: &commit,
                state_auth_key: &auth_key,
            },
        ));
        // Reusing `commit` (bound to `huge2`) to frame already-settled `huge1` MUST FAIL (H-09)!
        let framed_huge1 = CapabilityLedgerTracker::build_breach(
            cert.header,
            &huge1,
            CapabilityBreachKind::PerEpochCapExceeded,
            u64::MAX - 5,
            u64::MAX - 5,
        );
        assert!(
            !framed_huge1.verify_with_witness(
                &cert,
                &huge1,
                chain_id,
                CapabilityBreachWitness::AuthenticatedLedgerState {
                    commitment: &commit,
                    state_auth_key: &auth_key,
                },
            ),
            "H-09 regression: state commitment for rejected req2 MUST NOT frame settled honest req1"
        );
    }

    #[test]
    fn test_h07_regression_observer_cannot_frame_honest_agent_from_single_spend() {
        let chain_id = 31337u64;
        let owner_seed = OtsSecretSeed::from_parts([0x71u8; 32], [0x72u8; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let agent_seed = OtsSecretSeed::from_parts([0x81u8; 32], [0x82u8; 32]);
        let agent_tree =
            OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
        let vendor = [0xAAu8; 32];
        let other_vendor = [0xBBu8; 32];

        let cert1 = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            500,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![vendor],
            1,
        )
        .unwrap();
        // Second cert for the SAME agent pubkey with a different allowlist (tests cross-cert framing!).
        let cert2 = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            1,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            500,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![other_vendor],
            2,
        )
        .unwrap();

        let mut wallet = DelegatedAgentWallet::new(cert1.clone(), agent_seed, agent_tree).unwrap();
        // Single 100% honest spend under cert1!
        let honest_req = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor, 50, [0x11u8; 32])
            .unwrap();

        let pre = DelegatedSpendRequest::signing_bytes(
            &honest_req.cert_id,
            honest_req.epoch,
            honest_req.domain_bit,
            &honest_req.recipient,
            honest_req.amount,
            &honest_req.memo_hash,
        );
        let req_digest = sha3_256_domain(b"VRNM_CAP_REQ_V1", &pre);
        let mut sh = Sha3_256::new();
        sh.update(b"VRNM_CAP_SIG_V1");
        sh.update(&honest_req.agent_sig.to_bytes());
        let sig_digest = sh.finalize();

        // 1. Forging RevokedCert from honest_req MUST fail verify_with_cert!
        let fake_rev = CapabilityBreachProof {
            cert_id: cert1.cert_id,
            header: cert1.header,
            breach_kind: CapabilityBreachKind::RevokedCert,
            attempted_epoch: honest_req.epoch,
            attempted_domain: honest_req.domain_bit,
            attempted_recipient: honest_req.recipient,
            attempted_amount: honest_req.amount,
            observed_total_spent: 0,
            observed_epoch_spent: 0,
            agent_leaf_index: honest_req.agent_sig.leaf_index,
            request_digest: req_digest,
            sig_digest,
        };
        assert!(!fake_rev.verify_with_cert(&cert1, &honest_req, chain_id));

        // 2. Forging AgentLeafReplay (including passing honest_req as its own prior!) MUST fail!
        let mut fake_replay = fake_rev.clone();
        fake_replay.breach_kind = CapabilityBreachKind::AgentLeafReplay;
        assert!(!fake_replay.verify_with_cert(&cert1, &honest_req, chain_id));
        assert!(!fake_replay.verify_with_witness(
            &cert1,
            &honest_req,
            chain_id,
            CapabilityBreachWitness::PriorLeafSpend(&honest_req),
        ));

        // 3. Forging PerEpochCapExceeded / TotalBudgetExceeded with fabricated observed_* = u64::MAX MUST fail!
        let mut fake_epoch_cap = fake_rev.clone();
        fake_epoch_cap.breach_kind = CapabilityBreachKind::PerEpochCapExceeded;
        fake_epoch_cap.observed_epoch_spent = u64::MAX;
        assert!(!fake_epoch_cap.verify_with_cert(&cert1, &honest_req, chain_id));
        assert!(!fake_epoch_cap.verify_stateless());

        let mut fake_total_cap = fake_rev.clone();
        fake_total_cap.breach_kind = CapabilityBreachKind::TotalBudgetExceeded;
        fake_total_cap.observed_total_spent = u64::MAX;
        assert!(!fake_total_cap.verify_with_cert(&cert1, &honest_req, chain_id));
        assert!(!fake_total_cap.verify_stateless());

        // 4. Cross-cert framing: presenting honest_req (signed for cert1) against cert2 MUST fail!
        let fake_cross_cert = CapabilityBreachProof {
            cert_id: cert2.cert_id,
            header: cert2.header,
            breach_kind: CapabilityBreachKind::DisallowedRecipient,
            attempted_epoch: honest_req.epoch,
            attempted_domain: honest_req.domain_bit,
            attempted_recipient: honest_req.recipient,
            attempted_amount: honest_req.amount,
            observed_total_spent: 0,
            observed_epoch_spent: 0,
            agent_leaf_index: honest_req.agent_sig.leaf_index,
            request_digest: req_digest,
            sig_digest,
        };
        assert!(!fake_cross_cert.verify_with_cert(&cert2, &honest_req, chain_id));

        // 5. Forged state commitment with wrong MAC key MUST fail!
        let wrong_key = [0x11u8; 32];
        let real_key = [0x22u8; 32];
        let mut tracker = CapabilityLedgerTracker::new(chain_id);
        tracker.register_cert(cert1.clone()).unwrap();
        let bogus_commit = tracker
            .sign_state_commitment(&honest_req, 10, &wrong_key)
            .unwrap();
        assert!(!fake_epoch_cap.verify_with_witness(
            &cert1,
            &honest_req,
            chain_id,
            CapabilityBreachWitness::AuthenticatedLedgerState {
                commitment: &bogus_commit,
                state_auth_key: &real_key,
            },
        ));

        // M-01 #1: Future-scheduled revocation (effective_epoch=100 at current_epoch=10) MUST NOT
        // block an owner's emergency earlier revocation (effective_epoch=15 at current_epoch=12)!
        let rev_future = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            2,
            chain_id,
            cert1.cert_id,
            cert1.revocation_nonce,
            100,
        )
        .unwrap();
        tracker.apply_revocation(&rev_future, 10).unwrap();
        let rev_urgent = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            3,
            chain_id,
            cert1.cert_id,
            cert1.revocation_nonce,
            15,
        )
        .unwrap();
        tracker.apply_revocation(&rev_urgent, 12).unwrap();
        // Trying to delay it back to 50 MUST still be rejected!
        let rev_later = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            4,
            chain_id,
            cert1.cert_id,
            cert1.revocation_nonce,
            50,
        )
        .unwrap();
        assert!(tracker.apply_revocation(&rev_later, 12).is_err());

        // M-01 #2: AuthenticatedLedgerState boundary MUST be strict `req.epoch > rev_ep` so an
        // in-flight spend at epoch 15 (same epoch as revocation) CANNOT be slashed!
        let same_ep_req = wallet
            .sign_spend(15, CAP_DOMAIN_EXPRESS, vendor, 50, [0x22u8; 32])
            .unwrap();
        let same_ep_commit = tracker
            .sign_state_commitment(&same_ep_req, 15, &real_key)
            .unwrap();
        let same_ep_breach = CapabilityLedgerTracker::build_breach(
            cert1.header,
            &same_ep_req,
            CapabilityBreachKind::RevokedCert,
            0,
            0,
        );
        assert!(
            !same_ep_breach.verify_with_witness(
                &cert1,
                &same_ep_req,
                chain_id,
                CapabilityBreachWitness::AuthenticatedLedgerState {
                    commitment: &same_ep_commit,
                    state_auth_key: &real_key,
                },
            ),
            "M-01: same-epoch spend racing revocation MUST NOT be slashable"
        );
    }

    #[test]
    fn test_r7_h15_h16_l08_authenticated_prior_spends_monotonic_epoch_and_tx_cap_ordering() {
        let chain_id = 0x5652_4E4D_0000_0001u64;
        let owner_seed = OtsSecretSeed::from_master_seed(&[0x61u8; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let agent_seed = OtsSecretSeed::from_master_seed(&[0x62u8; 32]);
        let agent_tree =
            OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
        let vendor = [0xAAu8; 32];
        let state_auth_key = [0x77u8; 32];

        // L-08: Verify verify_structure_and_signature rejects max_per_tx > max_per_epoch even when
        // max_per_tx <= max_spend_cap!
        let mut malformed_cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            400,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![vendor],
            1,
        )
        .unwrap();
        malformed_cert.max_per_tx = 700; // > max_per_epoch (600) while <= max_spend_cap (1000)
        assert!(
            malformed_cert.verify_structure_and_signature(chain_id).is_err(),
            "L-08: verify_structure_and_signature must reject max_per_tx > max_per_epoch"
        );

        let cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            1,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            400,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![vendor],
            2,
        )
        .unwrap();
        let mut tracker = CapabilityLedgerTracker::new(chain_id);
        tracker.register_cert(cert.clone()).unwrap();
        let mut wallet = DelegatedAgentWallet::new(cert.clone(), agent_seed, agent_tree).unwrap();

        // H-15: Agent signs req_dropped (400 vern) which drops in mempool (NEVER committed), then
        // signs replacement req_ok (400 vern) which commits honestly!
        let req_dropped = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor, 400, [1u8; 32])
            .unwrap();
        let req_ok = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor, 400, [2u8; 32])
            .unwrap();
        tracker.authorize_and_record_spend(&req_ok, 10).unwrap();

        // Consensus tracker MUST return None for dropped mempool spend!
        assert!(
            tracker
                .sign_prior_spend_inclusion(&req_dropped, &state_auth_key)
                .is_none(),
            "H-15: unexecuted mempool spend must never receive inclusion MAC"
        );
        // Attacker fabricates an AuthenticatedPriorSpend with forged MAC -> MUST be rejected!
        let forged_prior = AuthenticatedPriorSpend {
            req: req_dropped.clone(),
            inclusion_mac: [0xEEu8; 32],
        };
        let framed = CapabilityLedgerTracker::build_breach(
            cert.header,
            &req_ok,
            CapabilityBreachKind::PerEpochCapExceeded,
            400,
            400,
        );
        assert!(
            !framed.verify_with_witness(
                &cert,
                &req_ok,
                chain_id,
                CapabilityBreachWitness::PriorSignedSpends {
                    priors: &[forged_prior],
                    state_auth_key: &state_auth_key,
                },
            ),
            "H-15: forged/unexecuted prior spend must not slash honest agent"
        );

        // H-16: Advance epoch to 12, then attempt backward regression to epoch 10 -> MUST fail!
        tracker.advance_epoch(12).unwrap();
        assert_eq!(tracker.last_epoch(), 12);
        assert_eq!(
            tracker.advance_epoch(11),
            Err(CapabilityBreachKind::EpochOutOfWindow)
        );
        let back_req = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor, 100, [3u8; 32])
            .unwrap();
        let back_err = tracker
            .authorize_and_record_spend(&back_req, 10)
            .unwrap_err();
        assert_eq!(back_err.breach_kind, CapabilityBreachKind::EpochOutOfWindow);
        assert_eq!(
            tracker.validate_runtime_action_with_bundle_outflow(
                &cert.cert_id,
                10,
                CAP_DOMAIN_EXPRESS,
                &[(vendor, 100)],
                0
            ),
            Err(CapabilityBreachKind::EpochOutOfWindow)
        );

        // R9 M-26: commit_runtime_outflow enforces epoch window, max_per_tx, and revocation;
        // authorize_and_record_runtime_action enforces cryptographic WOTS+ agent signature!
        assert_eq!(
            tracker.commit_runtime_outflow(&cert.cert_id, 12, 999_999),
            Err(CapabilityBreachKind::PerTxCapExceeded),
            "M-26: commit_runtime_outflow must enforce max_per_tx"
        );
        assert_eq!(
            tracker.commit_runtime_outflow(&cert.cert_id, 999, 100),
            Err(CapabilityBreachKind::EpochOutOfWindow),
            "M-26: commit_runtime_outflow must enforce epoch_end"
        );
        let memo_100 = CapabilityLedgerTracker::runtime_transfers_memo_hash(&[(vendor, 100)]);
        let mut forged_req = wallet
            .sign_spend(12, CAP_DOMAIN_EXPRESS, vendor, 100, memo_100)
            .unwrap();
        forged_req.agent_sig.wots_sig[0][0] ^= 0xFF;
        assert_eq!(
            tracker.authorize_and_record_runtime_action(
                &forged_req,
                12,
                CAP_DOMAIN_EXPRESS,
                &[(vendor, 100)]
            ),
            Err(CapabilityBreachKind::InvalidAgentSignature),
            "M-26: authorize_and_record_runtime_action must verify agent WOTS+ signature"
        );
        // H-16: Multi-transfer recipient redirection and zero-amount padding MUST be rejected!
        let attacker = [0xEEu8; 32];
        let agent_seed2 = OtsSecretSeed::from_parts([0x55u8; 32], [0x66u8; 32]);
        let agent_tree2 =
            OtsMerkleTree::from_seed(&agent_seed2, agent_seed2.derive_pub_seed(), 4).unwrap();
        let open_cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            3,
            agent_tree2.public_key(),
            chain_id,
            0,
            10,
            20,
            50_000,
            10_000,
            10_000,
            CAP_DOMAIN_EXPRESS,
            vec![],
            777,
        )
        .unwrap();
        tracker.register_cert(open_cert.clone()).unwrap();
        let mut open_wallet =
            DelegatedAgentWallet::new(open_cert.clone(), agent_seed2, agent_tree2).unwrap();
        let honest_transfers = [(vendor, 1_000)];
        let honest_memo = CapabilityLedgerTracker::runtime_transfers_memo_hash(&honest_transfers);
        let honest_req = open_wallet
            .sign_spend(12, CAP_DOMAIN_EXPRESS, vendor, 1_000, honest_memo)
            .unwrap();
        // Attack 1: Pad with (vendor, 0) and redirect 1_000 to attacker.
        assert_eq!(
            tracker.authorize_and_record_runtime_action(
                &honest_req,
                12,
                CAP_DOMAIN_EXPRESS,
                &[(attacker, 1_000), (vendor, 0)]
            ),
            Err(CapabilityBreachKind::DisallowedRecipient),
            "H-16: zero-amount transfer padding must be rejected"
        );
        // Attack 2: Split non-zero transfers without matching memo_hash.
        assert_eq!(
            tracker.authorize_and_record_runtime_action(
                &honest_req,
                12,
                CAP_DOMAIN_EXPRESS,
                &[(attacker, 999), (vendor, 1)]
            ),
            Err(CapabilityBreachKind::InvalidAgentSignature),
            "H-16: redirected multi-transfer must fail memo_hash binding"
        );
        // Legitimate matching single-transfer succeeds.
        tracker
            .authorize_and_record_runtime_action(
                &honest_req,
                12,
                CAP_DOMAIN_EXPRESS,
                &honest_transfers,
            )
            .unwrap();
        // Legitimate matching multi-transfer succeeds.
        let multi_transfers = [(vendor, 600), (attacker, 400)];
        let multi_memo = CapabilityLedgerTracker::runtime_transfers_memo_hash(&multi_transfers);
        let multi_req = open_wallet
            .sign_spend(12, CAP_DOMAIN_EXPRESS, vendor, 1_000, multi_memo)
            .unwrap();
        tracker
            .authorize_and_record_runtime_action(
                &multi_req,
                12,
                CAP_DOMAIN_EXPRESS,
                &multi_transfers,
            )
            .unwrap();

        // M-09: Scheduled future revocation must allow commit_runtime_outflow before effective_epoch
        // and reject at/after effective_epoch.
        let future_rev = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            4,
            chain_id,
            open_cert.cert_id,
            open_cert.revocation_nonce,
            15,
        )
        .unwrap();
        tracker.apply_revocation(&future_rev, 12).unwrap();
        assert!(
            tracker.commit_runtime_outflow(&open_cert.cert_id, 13, 100).is_ok(),
            "M-09: commit_runtime_outflow must honor future revoked_at_epoch (13 < 15)"
        );
        assert_eq!(
            tracker.commit_runtime_outflow(&open_cert.cert_id, 15, 100),
            Err(CapabilityBreachKind::RevokedCert),
            "M-09: commit_runtime_outflow must reject at/after revoked_at_epoch (15 >= 15)"
        );

        let rev = CapabilityRevocation::sign(
            &owner_tree,
            &owner_seed,
            2,
            chain_id,
            cert.cert_id,
            cert.revocation_nonce,
            15,
        )
        .unwrap();
        tracker.apply_revocation(&rev, 15).unwrap();
        assert_eq!(
            tracker.commit_runtime_outflow(&cert.cert_id, 15, 100),
            Err(CapabilityBreachKind::RevokedCert),
            "M-26: commit_runtime_outflow must reject revoked certs"
        );
    }

    /// HIGH-17 adversarial regression test:
    /// An honest agent signs an epoch-10 spend (600) that gets dropped in the mempool, then
    /// legitimately settles an epoch-11 spend (600) under a 1,000 total cap. Neither:
    /// 1. `PriorSignedSpends` pairing the future epoch-11 spend against the dropped epoch-10 tx, nor
    /// 2. `sign_state_commitment` at ledger epoch 11 for the stale epoch-10 tx
    /// may succeed in producing a valid `TotalBudgetExceeded` slashing proof!
    #[test]
    fn test_high17_no_retroactive_false_slashing_from_future_epoch_spend() {
        let chain_id = 777u64;
        let owner_seed = OtsSecretSeed::from_parts([0x41u8; 32], [0x51u8; 32]);
        let agent_seed = OtsSecretSeed::from_parts([0x42u8; 32], [0x52u8; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let agent_tree =
            OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
        let recip = [0x77u8; 32];
        let auth_key = [0x99u8; 32];

        let cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            600,
            1_000,
            CAP_DOMAIN_EXPRESS,
            vec![recip],
            1,
        )
        .unwrap();

        let mut tracker = CapabilityLedgerTracker::new(chain_id);
        tracker.register_cert(cert.clone()).unwrap();
        let mut wallet = DelegatedAgentWallet::new(cert.clone(), agent_seed, agent_tree).unwrap();

        // Honest agent signs epoch-10 request (600 <= 1_000) which is dropped from mempool.
        let dropped_ep10 = wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 600, [0x10; 32])
            .unwrap();

        // In epoch 11, honest agent legitimately settles a 600 spend (total_spent becomes 600).
        let settled_ep11 = wallet
            .sign_spend(11, CAP_DOMAIN_EXPRESS, recip, 600, [0x11; 32])
            .unwrap();
        tracker.authorize_and_record_spend(&settled_ep11, 11).unwrap();

        // Vector 1: Attacker constructs a TotalBudgetExceeded proof against `dropped_ep10`
        // citing the future-epoch `settled_ep11` as a "prior" spend -> MUST BE REJECTED!
        let prior_auth = tracker
            .sign_prior_spend_inclusion(&settled_ep11, &auth_key)
            .expect("settled epoch-11 spend is authenticated");
        let forged_breach = CapabilityLedgerTracker::build_breach(
            cert.header,
            &dropped_ep10,
            CapabilityBreachKind::TotalBudgetExceeded,
            600,
            0,
        );
        assert!(
            !forged_breach.verify_with_witness(
                &cert,
                &dropped_ep10,
                chain_id,
                CapabilityBreachWitness::PriorSignedSpends {
                    priors: &[prior_auth],
                    state_auth_key: &auth_key,
                },
            ),
            "HIGH-17: future-epoch prior spend (p.epoch=11 > req.epoch=10) MUST NOT slash honest agent"
        );

        // Vector 2: Attacker calls `sign_state_commitment(&dropped_ep10, 10, ...)` (stale epoch
        // < tracker.last_epoch = 11) or `sign_state_commitment(&dropped_ep10, 11, ...)` (epoch
        // != rejected_req.epoch) -> BOTH MUST RETURN None!
        assert!(
            tracker
                .sign_state_commitment(&dropped_ep10, 10, &auth_key)
                .is_none(),
            "HIGH-17: sign_state_commitment must reject stale epoch < last_epoch"
        );
        assert!(
            tracker
                .sign_state_commitment(&dropped_ep10, 11, &auth_key)
                .is_none(),
            "HIGH-17: sign_state_commitment must reject mismatched epoch != rejected_req.epoch"
        );
        // Out-of-window epoch must also be rejected (sign manually with epoch 25 > epoch_end 20).
        let mut out_of_win = wallet
            .sign_spend(12, CAP_DOMAIN_EXPRESS, recip, 600, [0x25; 32])
            .unwrap();
        out_of_win.epoch = 25;
        assert!(
            tracker
                .sign_state_commitment(&out_of_win, 25, &auth_key)
                .is_none(),
            "HIGH-17: sign_state_commitment must reject epoch outside cert window"
        );
    }

    #[test]
    fn test_r15_high12_wal_crash_restart_and_high13_unified_cross_cert_owner_agent_leaves() {
        let chain_id = 77_012u64;
        let owner_seed = OtsSecretSeed::from_master_seed(&[0xC1u8; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let agent_seed = OtsSecretSeed::from_master_seed(&[0xC2u8; 32]);
        let agent_tree =
            OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
        let recip = [0xD1u8; 32];

        // --- HIGH-12: Mainnet WAL-backed cert issuance, revocation, and DelegatedAgentWallet ---
        let base_tmp = std::env::temp_dir().join(format!(
            "vernam_r15_high12_cap_wal_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base_tmp);
        let owner_wal_dir = base_tmp.join("owner_wal");
        let agent_wal_dir = base_tmp.join("agent_wal");

        let mut owner_wal =
            vernam_persist::OtsWalStore::open(&owner_wal_dir, chain_id, [0xE1u8; 32]).unwrap();
        let owner_leaf_0 = owner_wal.burn_leaf_and_fsync([0x01u8; 32], 0).unwrap();
        let cert_a = AgentCapabilityCert::issue_signed_with_verified_leaf(
            &owner_tree,
            &owner_seed,
            owner_leaf_0,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            400,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![recip],
            1,
        )
        .unwrap();
        assert_eq!(cert_a.owner_sig.leaf_index, 0);

        let owner_leaf_1 = owner_wal.burn_leaf_and_fsync([0x02u8; 32], 0).unwrap();
        let cert_b = AgentCapabilityCert::issue_signed_with_verified_leaf(
            &owner_tree,
            &owner_seed,
            owner_leaf_1,
            agent_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            400,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![recip],
            2,
        )
        .unwrap();
        assert_eq!(cert_b.owner_sig.leaf_index, 1);

        // Open WAL-backed DelegatedAgentWallet, sign leaf 0, DROP (simulating crash/restart!),
        // reopen against the SAME WAL directory, and verify next spend strictly burns leaf 1!
        let req0 = {
            let mut wallet = DelegatedAgentWallet::open_with_wal(
                cert_a.clone(),
                OtsSecretSeed::from_master_seed(&[0xC2u8; 32]),
                agent_tree.clone(),
                &agent_wal_dir,
            )
            .unwrap();
            assert_eq!(wallet.next_leaf_index(), 0);
            let r = wallet
                .sign_spend_with_wal(10, CAP_DOMAIN_EXPRESS, recip, 100, [0xA0u8; 32])
                .unwrap();
            assert_eq!(r.agent_sig.leaf_index, 0);
            assert_eq!(wallet.next_leaf_index(), 1);
            r
        };
        let req1 = {
            let mut restarted = DelegatedAgentWallet::open_with_wal(
                cert_a.clone(),
                OtsSecretSeed::from_master_seed(&[0xC2u8; 32]),
                agent_tree.clone(),
                &agent_wal_dir,
            )
            .unwrap();
            assert_eq!(
                restarted.next_leaf_index(),
                1,
                "HIGH-12: crash/restarted WAL wallet must resume at leaf 1 (never reset to 0!)"
            );
            let r = restarted
                .sign_spend_with_wal(10, CAP_DOMAIN_EXPRESS, recip, 100, [0xA1u8; 32])
                .unwrap();
            assert_eq!(r.agent_sig.leaf_index, 1);
            r
        };

        let mut tracker = CapabilityLedgerTracker::new(chain_id);
        tracker.register_cert(cert_a.clone()).unwrap();
        tracker.register_cert(cert_b.clone()).unwrap();
        tracker.authorize_and_record_spend(&req0, 10).unwrap();
        tracker.authorize_and_record_spend(&req1, 10).unwrap();

        // --- HIGH-13 #1: Cross-cert agent WOTS+ leaf reuse MUST be rejected as AgentLeafReplay ---
        // A rogue volatile wallet on cert_b starts at leaf 0 (same agent_pubkey as cert_a!).
        let mut rogue_b_wallet = DelegatedAgentWallet::new(
            cert_b.clone(),
            OtsSecretSeed::from_master_seed(&[0xC2u8; 32]),
            agent_tree.clone(),
        )
        .unwrap();
        let cross_cert_reuse = rogue_b_wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 50, [0xB0u8; 32])
            .unwrap();
        assert_eq!(cross_cert_reuse.agent_sig.leaf_index, 0);
        let breach = tracker
            .authorize_and_record_spend(&cross_cert_reuse, 10)
            .unwrap_err();
        assert_eq!(
            breach.breach_kind,
            CapabilityBreachKind::AgentLeafReplay,
            "HIGH-13: reusing agent leaf 0 across cert_a and cert_b MUST fail as AgentLeafReplay"
        );
        assert!(tracker.is_leaf_spent(&agent_tree.public_key().root, 0));
        assert!(tracker.is_leaf_spent(&agent_tree.public_key().root, 1));
        assert!(tracker.is_leaf_spent(&owner_tree.public_key().root, 0));
        assert!(tracker.is_leaf_spent(&owner_tree.public_key().root, 1));

        // --- HIGH-13 #2: Owner/Agent cross-role leaf reuse MUST be rejected in BOTH directions ---
        // Issue self-delegated cert_c where owner_pubkey == agent_pubkey using owner leaf 2:
        let owner_leaf_2 = owner_wal.burn_leaf_and_fsync([0x03u8; 32], 0).unwrap();
        let cert_self = AgentCapabilityCert::issue_signed_with_verified_leaf(
            &owner_tree,
            &owner_seed,
            owner_leaf_2,
            owner_tree.public_key(),
            chain_id,
            0,
            10,
            20,
            1_000,
            400,
            600,
            CAP_DOMAIN_EXPRESS,
            vec![recip],
            3,
        )
        .unwrap();
        tracker.register_cert(cert_self.clone()).unwrap();
        // Attempting an agent spend with owner leaf 0 (already burned registering cert_a!) MUST fail!
        let mut self_wallet = DelegatedAgentWallet::new(
            cert_self.clone(),
            OtsSecretSeed::from_master_seed(&[0xC1u8; 32]),
            owner_tree.clone(),
        )
        .unwrap();
        let owner_leaf_as_agent = self_wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 10, [0xC0u8; 32])
            .unwrap();
        assert_eq!(owner_leaf_as_agent.agent_sig.leaf_index, 0);
        assert_eq!(
            tracker
                .authorize_and_record_spend(&owner_leaf_as_agent, 10)
                .unwrap_err()
                .breach_kind,
            CapabilityBreachKind::AgentLeafReplay,
            "HIGH-13: owner leaf 0 already burned in register_cert must NOT be usable as agent leaf"
        );
        // Conversely, spend leaf 3 as agent first, then attempt to revoke cert_self using leaf 3 as owner -> MUST fail!
        // Advance self_wallet past leaves 1, 2 to burn leaf 3 as an agent spend:
        let _ = self_wallet.sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 10, [0xC1u8; 32]).unwrap();
        let _ = self_wallet.sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 10, [0xC2u8; 32]).unwrap();
        let agent_leaf_3 = self_wallet
            .sign_spend(10, CAP_DOMAIN_EXPRESS, recip, 10, [0xC3u8; 32])
            .unwrap();
        assert_eq!(agent_leaf_3.agent_sig.leaf_index, 3);
        tracker.authorize_and_record_spend(&agent_leaf_3, 10).unwrap();

        let owner_leaf_3 = owner_wal.burn_leaf_and_fsync([0x04u8; 32], 0).unwrap();
        let rev_reusing_agent_leaf_3 = CapabilityRevocation::sign_with_verified_leaf(
            &owner_tree,
            &owner_seed,
            owner_leaf_3,
            chain_id,
            cert_self.cert_id,
            3,
            11,
        )
        .unwrap();
        assert_eq!(rev_reusing_agent_leaf_3.owner_sig.leaf_index, 3);
        assert!(
            tracker.apply_revocation(&rev_reusing_agent_leaf_3, 10).is_err(),
            "HIGH-13: leaf 3 already burned by agent spend must NOT be usable by owner apply_revocation"
        );

        let _ = std::fs::remove_dir_all(&base_tmp);
    }
}
