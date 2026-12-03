#![forbid(unsafe_code)]

//! Cross-Subnet Atomic Packet Bus (`SubnetPacketRouter`), Zero-Fork Pluggable
//! `CryptoSuiteRegistry` + `RotateSuiteTx`, and Trustless Atomic Proof-of-Delivery
//! `x402` Micro-Escrow (`AtomicDeliveryEscrow`).
//!
//! Security properties:
//! - Zero external crates, zero `unsafe` (`#![forbid(unsafe_code)]`).
//! - Hard L1 blast-radius containment across subnets: every cross-subnet packet traverses
//!   L1 [`GlobalCheckpointRoot`] + [`SubnetAssetTurnstile`] + [`TeleportNullifierBitmap`],
//!   enforcing `T_maturity`, gross `Delta_out` bounds, anti-replay nullifiers, and isolated
//!   per-subnet freeze containment.
//! - Zero-fork crypto-agility: live account suite rotation authenticated by WOTS+ strictly
//!   enforcing `new_suite.security_rank() >= old_suite.security_rank()` (zero silent downgrade).
//! - Trustless agent-to-agent `x402` settlement: atomic release against either constant-time
//!   SHA3-256 `HashLock` or deterministic `VernamCustomVm` predicate (`DeterministicVmCheck`),
//!   with guaranteed timeout refund after `deadline_unix` and strict balance conservation.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use vernam_primitives::crypto_suite::{
    CRYPTO_SUITE_PROTOCOL_VERSION, CryptoSuiteError, CryptoSuiteId, CryptoSuitePolicy,
    suite_domain_digest,
};
use vernam_primitives::domains::DomainTag;
use vernam_primitives::multi_asset_turnstile::{
    AssetId as PrimitiveAssetId, MultiAssetTurnstileError, TeleportNullifier,
};

use vernam_rs::address::VernamAddress;
use vernam_rs::hyperscale_das::{
    GlobalCheckpointRoot, HYPERSCALE_SHARDS, HyperscaleDasError, TeleportNullifierBitmap,
};
use vernam_rs::keccak::{Sha3_256, ct_eq_32, sha3_256};
use vernam_rs::ots_sig::{
    OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SpentLeafRegistry,
    TxDomain, verify_ots_signature,
};
use crate::sovereign_subnet::{
    ExitMerkleProof, compute_exit_merkle_root,
};
use crate::sovereign_vm::{
    MAX_VM_ARGS, MAX_VM_GAS_LIMIT, VernamCustomVm, VmError, VmExecutionContext, VmKvStore,
    VmProgram,
};
use vernam_rs::uss_it::{UssMessageLimbs, UssSignature, UssVerifierShare};

/// Strict upper bound on routable subnet IDs matching L1 `GlobalCheckpointRoot` freeze bitmap
/// (`CRIT-14`).
pub const MAX_SUBNETS: u32 = HYPERSCALE_SHARDS as u32;

/// Maximum message payload attached to a [`CrossSubnetPacket`] (`4 KiB`).
pub const MAX_PACKET_PAYLOAD_BYTES: usize = 4_096;

/// Maximum delivery payload size accepted by [`AtomicDeliveryEscrow`] `HashLock` (`64 KiB`).
pub const MAX_ESCROW_DELIVERY_BYTES: usize = 65_536;

/// Maximum delivery payload size accepted by `DeliveryCondition::DeterministicVmCheck` (`464 B`,
/// matching the exact 29 16-byte chunks packed into `args[3..MAX_VM_ARGS]`, `HIGH-09`).
pub const MAX_VM_ESCROW_DELIVERY_BYTES: usize = (MAX_VM_ARGS - 3) * 16;

/// Domain tag for deterministic [`CrossSubnetPacket::packet_id`] derivation.
const CROSS_SUBNET_PACKET_DOMAIN: &[u8] = b"VRNM-XSUBNET-PKT-V1";

/// Domain tag for canonical L2 cross-subnet packet Merkle leaf commitments (`CRIT-5`).
const CROSS_SUBNET_LEAF_DOMAIN: &[u8] = b"VRNM-XSUBNET-LEAF-V1";

/// Domain tag for WOTS+-signed packet initiation authorization (`CRIT-5`).
const CROSS_SUBNET_INIT_AUTH_DOMAIN: &[u8] = b"VRNM-XSUBNET-INIT-AUTH-V1";

/// Domain tag for WOTS+-signed packet cancellation authorization (`CRIT-5`).
const CROSS_SUBNET_CANCEL_AUTH_DOMAIN: &[u8] = b"VRNM-XSUBNET-CANCEL-AUTH-V1";

/// Domain tag for L1 validator quorum checkpoint attestation (`CRIT-5`).
const CROSS_SUBNET_CKPT_QUORUM_DOMAIN: &[u8] = b"VRNM-XSUBNET-CKPT-QC-V1";

/// Domain tag for [`RotateSuiteTx`] canonical signing payload.
const SUITE_ROTATE_DOMAIN: &[u8] = b"VRNM-SUITE-ROTATE-V1";

/// Domain tag for deterministic [`AtomicDeliveryEscrow`] ID derivation.
const ATOMIC_ESCROW_ID_DOMAIN: &[u8] = b"VRNM-X402-ESCROW-V1";

/// Domain tag for WOTS+-signed buyer escrow creation authorization (`HIGH-09`).
const ATOMIC_ESCROW_CREATE_DOMAIN: &[u8] = b"VRNM-X402-ESCROW-CREATE-V1";

/// Domain tag for [`DeliveryCondition`] commitment digest (`HIGH-09`).
const ATOMIC_ESCROW_COND_DOMAIN: &[u8] = b"VRNM-X402-ESCROW-COND-V1";

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by [`SubnetPacketRouter`], [`CryptoSuiteRegistry`], and [`AtomicDeliveryEscrow`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubnetRouterError {
    InvalidArgument(String),
    ArithmeticOverflow(&'static str),
    TurnstileNotRegistered {
        subnet_id: u32,
        asset_id: PrimitiveAssetId,
    },
    TurnstileAlreadyRegistered {
        subnet_id: u32,
        asset_id: PrimitiveAssetId,
    },
    Turnstile(MultiAssetTurnstileError),
    CheckpointRegression {
        current_seq: u64,
        offered_seq: u64,
    },
    SubnetFrozenInCheckpoint(u32),
    PacketNotFound([u8; 32]),
    PacketAlreadyPending([u8; 32]),
    PacketAlreadyDelivered([u8; 32]),
    NullifierReplayed(u64),
    BitmapError(String),
    CryptoSuite(CryptoSuiteError),
    SuiteNotRegistered(CryptoSuiteId),
    SuiteDisabled(CryptoSuiteId),
    SuiteMismatch {
        expected: CryptoSuiteId,
        provided: CryptoSuiteId,
    },
    InvalidNonce {
        expected: u64,
        provided: u64,
    },
    InvalidSignature(String),
    ReplayDetected(String),
    EscrowNotFound([u8; 32]),
    EscrowAlreadySettled([u8; 32]),
    InsufficientBalance {
        available: u64,
        requested: u64,
    },
    EscrowExpired {
        now_secs: u64,
        deadline_unix: u64,
    },
    EscrowNotExpired {
        now_secs: u64,
        deadline_unix: u64,
    },
    DeliveryHashMismatch,
    DeliveryVmPredicateFailed {
        expected_reg0: u128,
        actual_reg0: u128,
    },
    VmExecution(VmError),
    ConservationViolation(&'static str),
}

impl fmt::Display for SubnetRouterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidArgument(msg) => write!(f, "invalid argument: {msg}"),
            Self::ArithmeticOverflow(ctx) => write!(f, "checked arithmetic overflow in {ctx}"),
            Self::TurnstileNotRegistered { subnet_id, .. } => {
                write!(f, "turnstile not registered for subnet {subnet_id}")
            }
            Self::TurnstileAlreadyRegistered { subnet_id, .. } => {
                write!(f, "turnstile already registered for subnet {subnet_id}")
            }
            Self::Turnstile(e) => write!(f, "turnstile containment error: {e:?}"),
            Self::CheckpointRegression {
                current_seq,
                offered_seq,
            } => write!(
                f,
                "global checkpoint regression: offered seq {offered_seq} < current {current_seq}"
            ),
            Self::SubnetFrozenInCheckpoint(s) => {
                write!(f, "subnet {s} is frozen in L1 GlobalCheckpointRoot")
            }
            Self::PacketNotFound(_) => f.write_str("cross-subnet packet not found"),
            Self::PacketAlreadyPending(_) => f.write_str("cross-subnet packet already pending"),
            Self::PacketAlreadyDelivered(_) => {
                f.write_str("cross-subnet packet already delivered (replay rejected)")
            }
            Self::NullifierReplayed(seq) => {
                write!(f, "teleport nullifier bitmap slot {seq} already spent")
            }
            Self::BitmapError(msg) => write!(f, "teleport nullifier bitmap error: {msg}"),
            Self::CryptoSuite(e) => write!(f, "crypto suite policy error: {e:?}"),
            Self::SuiteNotRegistered(s) => write!(f, "crypto suite {s:?} is not registered"),
            Self::SuiteDisabled(s) => write!(f, "crypto suite {s:?} is disabled"),
            Self::SuiteMismatch { expected, provided } => write!(
                f,
                "account active suite mismatch: expected {expected:?}, got {provided:?}"
            ),
            Self::InvalidNonce { expected, provided } => {
                write!(f, "invalid rotation nonce: expected {expected}, got {provided}")
            }
            Self::InvalidSignature(msg) => write!(f, "invalid WOTS+ signature: {msg}"),
            Self::ReplayDetected(msg) => write!(f, "OTS replay detected: {msg}"),
            Self::EscrowNotFound(_) => f.write_str("atomic delivery escrow not found"),
            Self::EscrowAlreadySettled(_) => f.write_str("atomic delivery escrow already settled"),
            Self::InsufficientBalance {
                available,
                requested,
            } => write!(
                f,
                "insufficient balance: available {available} < requested {requested}"
            ),
            Self::EscrowExpired {
                now_secs,
                deadline_unix,
            } => write!(
                f,
                "escrow delivery deadline expired: now={now_secs} > deadline={deadline_unix}"
            ),
            Self::EscrowNotExpired {
                now_secs,
                deadline_unix,
            } => write!(
                f,
                "escrow not yet expired for refund: now={now_secs} <= deadline={deadline_unix}"
            ),
            Self::DeliveryHashMismatch => {
                f.write_str("delivered output SHA3-256 did not match HashLock commitment")
            }
            Self::DeliveryVmPredicateFailed {
                expected_reg0,
                actual_reg0,
            } => write!(
                f,
                "deterministic VM verifier returned r0={actual_reg0}, expected {expected_reg0}"
            ),
            Self::VmExecution(e) => write!(f, "escrow verifier VM execution failed: {e}"),
            Self::ConservationViolation(ctx) => {
                write!(f, "strict supply conservation violation in {ctx}")
            }
        }
    }
}

impl Error for SubnetRouterError {}

impl From<MultiAssetTurnstileError> for SubnetRouterError {
    fn from(e: MultiAssetTurnstileError) -> Self {
        Self::Turnstile(e)
    }
}

impl From<CryptoSuiteError> for SubnetRouterError {
    fn from(e: CryptoSuiteError) -> Self {
        Self::CryptoSuite(e)
    }
}

impl From<HyperscaleDasError> for SubnetRouterError {
    fn from(e: HyperscaleDasError) -> Self {
        match e {
            HyperscaleDasError::TeleportNullifierReplayed(idx) => Self::NullifierReplayed(idx),
            other => Self::BitmapError(other.to_string()),
        }
    }
}

impl From<OtsError> for SubnetRouterError {
    fn from(e: OtsError) -> Self {
        Self::InvalidSignature(e.to_string())
    }
}

impl From<VmError> for SubnetRouterError {
    fn from(e: VmError) -> Self {
        Self::VmExecution(e)
    }
}

// ============================================================================
// 1. Cross-Subnet Atomic Packet Bus (`SubnetPacketRouter`)
// ============================================================================

/// Atomic cross-subnet asset and message packet routed across L1 turnstile containment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrossSubnetPacket {
    pub packet_id: [u8; 32],
    pub chain_id: u64,
    pub source_subnet: u32,
    pub dest_subnet: u32,
    pub asset_id: PrimitiveAssetId,
    pub amount: u64,
    pub recipient: VernamAddress,
    pub packet_seq: u64,
    pub payload: Vec<u8>,
    pub initiated_secs: u64,
    pub nullifier: TeleportNullifier,
}

impl CrossSubnetPacket {
    /// Deterministically compute the canonical packet ID.
    #[allow(clippy::too_many_arguments)]
    pub fn derive_id(
        chain_id: u64,
        source_subnet: u32,
        dest_subnet: u32,
        asset_id: &PrimitiveAssetId,
        amount: u64,
        recipient: VernamAddress,
        packet_seq: u64,
        payload: &[u8],
        initiated_secs: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(CROSS_SUBNET_PACKET_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(&source_subnet.to_le_bytes());
        h.update(&dest_subnet.to_le_bytes());
        h.update(asset_id);
        h.update(&amount.to_le_bytes());
        h.update(recipient.as_bytes());
        h.update(&packet_seq.to_le_bytes());
        h.update(&(payload.len() as u32).to_le_bytes());
        h.update(payload);
        h.update(&initiated_secs.to_le_bytes());
        h.finalize()
    }
}

/// Receipt proving atomic cross-subnet routing completion across L1 turnstiles.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RoutedPacketReceipt {
    pub packet_id: [u8; 32],
    pub source_subnet: u32,
    pub dest_subnet: u32,
    pub asset_id: PrimitiveAssetId,
    pub amount: u64,
    pub source_escrow_after: u64,
    pub dest_escrow_after: u64,
    pub routed_at_secs: u64,
}

/// Scalable heap-backed per-`(subnet_id, asset_id)` L1 turnstile preserving all 6 hard
/// containment invariants without the fixed 32/128 no_std array bricking ceiling (`CRIT-13`).
#[derive(Debug, Clone)]
struct ScalableTurnstile {
    subnet_id: u32,
    #[allow(dead_code)]
    asset_id: PrimitiveAssetId,
    gross_deposited: u64,
    gross_withdrawn: u64,
    escrowed_balance: u64,
    maturity_secs: u64,
    frozen: bool,
    pending_reserved: u64,
    pending_exits: BTreeMap<[u8; 32], (u64, u64)>, // nullifier -> (amount, initiated_secs)
    spent_nullifiers: BTreeSet<[u8; 32]>,
}

impl ScalableTurnstile {
    fn new(subnet_id: u32, asset_id: PrimitiveAssetId, maturity_secs: u64, frozen: bool) -> Self {
        Self {
            subnet_id,
            asset_id,
            gross_deposited: 0,
            gross_withdrawn: 0,
            escrowed_balance: 0,
            maturity_secs,
            frozen,
            pending_reserved: 0,
            pending_exits: BTreeMap::new(),
            spent_nullifiers: BTreeSet::new(),
        }
    }

    #[inline]
    const fn escrowed_balance(&self) -> u64 {
        self.escrowed_balance
    }

    #[inline]
    const fn gross_deposited(&self) -> u64 {
        self.gross_deposited
    }

    #[inline]
    const fn maturity_secs(&self) -> u64 {
        self.maturity_secs
    }

    #[inline]
    const fn is_frozen(&self) -> bool {
        self.frozen
    }

    #[inline]
    fn freeze_subnet(&mut self) {
        self.frozen = true;
    }

    #[inline]
    fn check_invariants(&self) -> bool {
        self.gross_withdrawn <= self.gross_deposited
            && self.escrowed_balance == self.gross_deposited - self.gross_withdrawn
            && self.pending_reserved <= self.escrowed_balance
    }

    fn deposit(&mut self, amount: u64) -> Result<u64, MultiAssetTurnstileError> {
        if self.frozen {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        let new_gross = self
            .gross_deposited
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        let new_esc = self
            .escrowed_balance
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if new_esc != new_gross - self.gross_withdrawn {
            return Err(MultiAssetTurnstileError::InvariantViolation);
        }
        self.gross_deposited = new_gross;
        self.escrowed_balance = new_esc;
        Ok(self.escrowed_balance)
    }

    fn initiate_exit(
        &mut self,
        nullifier: TeleportNullifier,
        amount: u64,
        initiated_secs: u64,
    ) -> Result<(), MultiAssetTurnstileError> {
        if self.frozen {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if initiated_secs.checked_add(self.maturity_secs).is_none() {
            return Err(MultiAssetTurnstileError::ArithmeticOverflow);
        }
        let key = *nullifier.as_bytes();
        if self.spent_nullifiers.contains(&key) || self.pending_exits.contains_key(&key) {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
        let new_pending = self
            .pending_reserved
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if new_pending > self.escrowed_balance {
            return Err(MultiAssetTurnstileError::TurnstileOverdraw);
        }
        self.pending_exits.insert(key, (amount, initiated_secs));
        self.pending_reserved = new_pending;
        Ok(())
    }

    fn finalize_exit(
        &mut self,
        nullifier: TeleportNullifier,
        now_secs: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        if self.frozen {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        let key = *nullifier.as_bytes();
        if self.spent_nullifiers.contains(&key) {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
        let &(amount, initiated_secs) = self
            .pending_exits
            .get(&key)
            .ok_or(MultiAssetTurnstileError::PendingExitNotFound)?;
        let ready_at = initiated_secs
            .checked_add(self.maturity_secs)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        // LOW-9: Strictly past maturity (`now_secs > ready_at`) so finalization never races
        // an inclusive challenge deadline at exact `T + W`.
        if now_secs <= ready_at {
            return Err(MultiAssetTurnstileError::ExitNotMature {
                now_secs,
                ready_at_secs: ready_at,
            });
        }
        let new_gross_withdrawn = self
            .gross_withdrawn
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if new_gross_withdrawn > self.gross_deposited {
            return Err(MultiAssetTurnstileError::TurnstileOverdraw);
        }
        let new_esc = self
            .escrowed_balance
            .checked_sub(amount)
            .ok_or(MultiAssetTurnstileError::TurnstileOverdraw)?;
        let new_pending = self
            .pending_reserved
            .checked_sub(amount)
            .ok_or(MultiAssetTurnstileError::InvariantViolation)?;
        if new_esc != self.gross_deposited - new_gross_withdrawn || new_pending > new_esc {
            return Err(MultiAssetTurnstileError::InvariantViolation);
        }
        self.pending_exits.remove(&key);
        self.pending_reserved = new_pending;
        self.spent_nullifiers.insert(key);
        self.gross_withdrawn = new_gross_withdrawn;
        self.escrowed_balance = new_esc;
        Ok(amount)
    }

    fn cancel_pending_exit(
        &mut self,
        nullifier: TeleportNullifier,
        burn_nullifier: bool,
    ) -> Result<u64, MultiAssetTurnstileError> {
        let key = *nullifier.as_bytes();
        let &(amount, _) = self
            .pending_exits
            .get(&key)
            .ok_or(MultiAssetTurnstileError::PendingExitNotFound)?;
        if burn_nullifier && self.spent_nullifiers.contains(&key) {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
        let new_pending = self
            .pending_reserved
            .checked_sub(amount)
            .ok_or(MultiAssetTurnstileError::InvariantViolation)?;
        self.pending_exits.remove(&key);
        self.pending_reserved = new_pending;
        if burn_nullifier {
            self.spent_nullifiers.insert(key);
        }
        Ok(amount)
    }
}

/// Compute the canonical L2 Merkle leaf commitment for a cross-subnet packet (`CRIT-5`).
#[allow(clippy::too_many_arguments)]
pub fn compute_packet_merkle_leaf(
    chain_id: u64,
    source_subnet: u32,
    dest_subnet: u32,
    asset_id: &PrimitiveAssetId,
    amount: u64,
    recipient: VernamAddress,
    packet_seq: u64,
    payload: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(CROSS_SUBNET_LEAF_DOMAIN);
    h.update(&chain_id.to_le_bytes());
    h.update(&source_subnet.to_le_bytes());
    h.update(&dest_subnet.to_le_bytes());
    h.update(asset_id);
    h.update(&amount.to_le_bytes());
    h.update(recipient.as_bytes());
    h.update(&packet_seq.to_le_bytes());
    h.update(&(payload.len() as u32).to_le_bytes());
    h.update(payload);
    h.finalize()
}

/// WOTS+-authenticated source-subnet authorization + L2 Merkle inclusion proof required by
/// [`SubnetPacketRouter::initiate_packet`] (`CRIT-5`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedPacketInitAuth {
    pub l2_withdrawals_root: [u8; 32],
    pub merkle_proof: ExitMerkleProof,
    pub authorizer_pubkey: OtsPublicKey,
    pub authorizer_sig: OtsSignature,
}

impl SignedPacketInitAuth {
    /// Canonical domain-separated SHA3-256 digest signed by the source subnet's authorizer.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        source_subnet: u32,
        dest_subnet: u32,
        asset_id: &PrimitiveAssetId,
        amount: u64,
        recipient: VernamAddress,
        packet_seq: u64,
        payload: &[u8],
        l2_withdrawals_root: &[u8; 32],
        authorizer_pubkey: &OtsPublicKey,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(CROSS_SUBNET_INIT_AUTH_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(&source_subnet.to_le_bytes());
        h.update(&dest_subnet.to_le_bytes());
        h.update(asset_id);
        h.update(&amount.to_le_bytes());
        h.update(recipient.as_bytes());
        h.update(&packet_seq.to_le_bytes());
        h.update(&(payload.len() as u32).to_le_bytes());
        h.update(payload);
        h.update(l2_withdrawals_root);
        h.update(&authorizer_pubkey.to_bytes());
        h.finalize()
    }

    /// Production constructor using a WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`].
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        authorizer_tree: &OtsMerkleTree,
        authorizer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        source_subnet: u32,
        dest_subnet: u32,
        asset_id: &PrimitiveAssetId,
        amount: u64,
        recipient: VernamAddress,
        packet_seq: u64,
        payload: &[u8],
        l2_withdrawals_root: [u8; 32],
        merkle_proof: ExitMerkleProof,
    ) -> Result<Self, SubnetRouterError> {
        let authorizer_pubkey = authorizer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            source_subnet,
            dest_subnet,
            asset_id,
            amount,
            recipient,
            packet_seq,
            payload,
            &l2_withdrawals_root,
            &authorizer_pubkey,
        );
        let authorizer_sig = authorizer_tree.sign_with_verified_leaf(
            authorizer_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            l2_withdrawals_root,
            merkle_proof,
            authorizer_pubkey,
            authorizer_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        authorizer_tree: &OtsMerkleTree,
        authorizer_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        source_subnet: u32,
        dest_subnet: u32,
        asset_id: &PrimitiveAssetId,
        amount: u64,
        recipient: VernamAddress,
        packet_seq: u64,
        payload: &[u8],
        l2_withdrawals_root: [u8; 32],
        merkle_proof: ExitMerkleProof,
    ) -> Result<Self, SubnetRouterError> {
        let authorizer_pubkey = authorizer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            source_subnet,
            dest_subnet,
            asset_id,
            amount,
            recipient,
            packet_seq,
            payload,
            &l2_withdrawals_root,
            &authorizer_pubkey,
        );
        let authorizer_sig = authorizer_tree.sign_leaf_raw(
            authorizer_seed,
            leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            l2_withdrawals_root,
            merkle_proof,
            authorizer_pubkey,
            authorizer_sig,
        })
    }
}

/// WOTS+-authenticated cancellation proof required by [`SubnetPacketRouter::cancel_pending_packet`]
/// (`CRIT-5`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedPacketCancelAuth {
    pub packet_id: [u8; 32],
    pub burn_nullifier: bool,
    pub authorizer_pubkey: OtsPublicKey,
    pub authorizer_sig: OtsSignature,
}

impl SignedPacketCancelAuth {
    /// Canonical domain-separated SHA3-256 digest signed by the source subnet's authorizer.
    pub fn canonical_digest(
        chain_id: u64,
        packet_id: &[u8; 32],
        burn_nullifier: bool,
        authorizer_pubkey: &OtsPublicKey,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(CROSS_SUBNET_CANCEL_AUTH_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(packet_id);
        h.update(&[u8::from(burn_nullifier)]);
        h.update(&authorizer_pubkey.to_bytes());
        h.finalize()
    }

    /// Production constructor using a WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`].
    pub fn sign_with_verified_leaf(
        authorizer_tree: &OtsMerkleTree,
        authorizer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        packet_id: [u8; 32],
        burn_nullifier: bool,
    ) -> Result<Self, SubnetRouterError> {
        let authorizer_pubkey = authorizer_tree.public_key();
        let digest = Self::canonical_digest(chain_id, &packet_id, burn_nullifier, &authorizer_pubkey);
        let authorizer_sig = authorizer_tree.sign_with_verified_leaf(
            authorizer_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            packet_id,
            burn_nullifier,
            authorizer_pubkey,
            authorizer_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn sign(
        authorizer_tree: &OtsMerkleTree,
        authorizer_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        packet_id: [u8; 32],
        burn_nullifier: bool,
    ) -> Result<Self, SubnetRouterError> {
        let authorizer_pubkey = authorizer_tree.public_key();
        let digest = Self::canonical_digest(chain_id, &packet_id, burn_nullifier, &authorizer_pubkey);
        let authorizer_sig = authorizer_tree.sign_leaf_raw(
            authorizer_seed,
            leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            packet_id,
            burn_nullifier,
            authorizer_pubkey,
            authorizer_sig,
        })
    }
}

/// Individual L1 validator WOTS+ attestation over a [`GlobalCheckpointRoot`] (`CRIT-5`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckpointQuorumAttestation {
    pub validator_pubkey: OtsPublicKey,
    pub validator_sig: OtsSignature,
}

/// Compute the canonical domain-separated SHA3-256 digest of a [`GlobalCheckpointRoot`] signed
/// by L1 validators (`CRIT-5`, `H-13`). Commits every field including `global_supply`.
pub fn compute_checkpoint_quorum_digest(
    chain_id: u64,
    ckpt: &GlobalCheckpointRoot,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(CROSS_SUBNET_CKPT_QUORUM_DOMAIN);
    h.update(&chain_id.to_le_bytes());
    h.update(&ckpt.checkpoint_seq.0.to_le_bytes());
    h.update(&ckpt.timestamp_secs.to_le_bytes());
    h.update(&ckpt.emission_epoch.0.to_le_bytes());
    h.update(&ckpt.global_root);
    // H-13: Commit canonical 128-byte encoding of `global_supply` (all 8 supply vector fields)
    // so quorum signatures prevent forged-supply injection and front-run DoS of packet finalization.
    h.update(&ckpt.global_supply.to_canonical_bytes());
    for word in &ckpt.frozen_shard_bitmap {
        h.update(&word.to_le_bytes());
    }
    h.update(&ckpt.cumulative_freeze_paused_secs.to_le_bytes());
    h.finalize()
}

/// Cross-subnet atomic packet bus bridging `source_subnet` -> L1 [`GlobalCheckpointRoot`] +
/// scalable L1 turnstile containment + asset-scoped [`TeleportNullifierBitmap`] -> `dest_subnet`.
#[derive(Debug, Clone)]
pub struct SubnetPacketRouter {
    chain_id: u64,
    latest_checkpoint: GlobalCheckpointRoot,
    /// Verified finalized checkpoints trusted by this router (`CRIT-5`).
    finalized_checkpoints: BTreeMap<u64, GlobalCheckpointRoot>,
    /// Optional L1 validator committee + quorum authenticating `update_checkpoint_with_quorum` (`CRIT-5`).
    l1_committee: BTreeSet<VernamAddress>,
    l1_quorum: u16,
    last_l1_time_secs: u64,
    frozen_subnets: BTreeSet<u32>,
    /// Registered WOTS+ exit/cancel authorizer per `subnet_id` (`CRIT-5`).
    subnet_authorizers: BTreeMap<u32, VernamAddress>,
    /// Optional pinned L2 packet Merkle roots per `subnet_id` (`CRIT-5`).
    pinned_subnet_roots: BTreeMap<u32, BTreeSet<[u8; 32]>>,
    /// Spent WOTS+ leaves across packet auth, cancel auth, and checkpoint quorum votes (`CRIT-5`).
    spent_leaves: SpentLeafRegistry,
    turnstiles: BTreeMap<(u32, PrimitiveAssetId), ScalableTurnstile>,
    /// Asset-scoped anti-replay bitmaps keyed by `(source_subnet, asset_id)` (`CRIT-13`).
    nullifier_bitmaps: BTreeMap<(u32, PrimitiveAssetId), TeleportNullifierBitmap>,
    /// Reserved in-flight `(source_subnet, asset_id, packet_seq)` preventing concurrent seq collision (`CRIT-13`).
    pending_packet_seqs: BTreeSet<(u32, PrimitiveAssetId, u64)>,
    pending_packets: BTreeMap<[u8; 32], CrossSubnetPacket>,
    delivered_ids: BTreeSet<[u8; 32]>,
    dest_inboxes: BTreeMap<u32, Vec<CrossSubnetPacket>>,
}

impl SubnetPacketRouter {
    /// Construct a router anchored to an initial L1 [`GlobalCheckpointRoot`].
    pub fn new(chain_id: u64, initial_checkpoint: GlobalCheckpointRoot) -> Self {
        let mut frozen_subnets = BTreeSet::new();
        for sid in 0..MAX_SUBNETS {
            if initial_checkpoint
                .is_shard_frozen(sid as u16)
                .unwrap_or(false)
            {
                frozen_subnets.insert(sid);
            }
        }
        let mut finalized_checkpoints = BTreeMap::new();
        finalized_checkpoints.insert(initial_checkpoint.checkpoint_seq.0, initial_checkpoint);
        Self {
            chain_id,
            last_l1_time_secs: initial_checkpoint.timestamp_secs,
            latest_checkpoint: initial_checkpoint,
            finalized_checkpoints,
            l1_committee: BTreeSet::new(),
            l1_quorum: 0,
            frozen_subnets,
            subnet_authorizers: BTreeMap::new(),
            pinned_subnet_roots: BTreeMap::new(),
            spent_leaves: SpentLeafRegistry::default(),
            turnstiles: BTreeMap::new(),
            nullifier_bitmaps: BTreeMap::new(),
            pending_packet_seqs: BTreeSet::new(),
            pending_packets: BTreeMap::new(),
            delivered_ids: BTreeSet::new(),
            dest_inboxes: BTreeMap::new(),
        }
    }

    /// Pin an L1 validator committee and BFT quorum (`> 2/3`) so checkpoint updates MUST be
    /// quorum-authenticated via [`Self::update_checkpoint_with_quorum`] (`CRIT-5`).
    pub fn with_l1_quorum(
        mut self,
        committee_members: Vec<VernamAddress>,
        quorum: u16,
    ) -> Result<Self, SubnetRouterError> {
        let mut committee = BTreeSet::new();
        for addr in committee_members {
            if addr == VernamAddress::ZERO {
                return Err(SubnetRouterError::InvalidArgument(
                    "L1 committee member cannot be zero address".into(),
                ));
            }
            if !committee.insert(addr) {
                return Err(SubnetRouterError::InvalidArgument(
                    "duplicate validator in L1 checkpoint committee".into(),
                ));
            }
        }
        let n = committee.len() as u64;
        if n == 0 || u64::from(quorum) == 0 || u64::from(quorum) > n || u64::from(quorum) * 3 <= n * 2
        {
            return Err(SubnetRouterError::InvalidArgument(
                "L1 checkpoint quorum must be strictly > 2/3 of committee".into(),
            ));
        }
        self.l1_committee = committee;
        self.l1_quorum = quorum;
        Ok(self)
    }

    /// Pin a trusted L2 packet/withdrawals root for `subnet_id` (`CRIT-5`).
    pub fn pin_subnet_root(
        &mut self,
        subnet_id: u32,
        l2_withdrawals_root: [u8; 32],
    ) -> Result<(), SubnetRouterError> {
        Self::validate_subnet_id(subnet_id)?;
        if ct_eq_32(&l2_withdrawals_root, &[0u8; 32]) {
            return Err(SubnetRouterError::InvalidArgument(
                "pinned subnet withdrawals root cannot be zero".into(),
            ));
        }
        self.pinned_subnet_roots
            .entry(subnet_id)
            .or_default()
            .insert(l2_withdrawals_root);
        Ok(())
    }

    #[inline]
    pub const fn latest_checkpoint(&self) -> &GlobalCheckpointRoot {
        &self.latest_checkpoint
    }

    /// Advance the anchored L1 [`GlobalCheckpointRoot`] with `>= l1_quorum` distinct validator
    /// WOTS+ signatures (`CRIT-5`).
    pub fn update_checkpoint_with_quorum(
        &mut self,
        checkpoint: GlobalCheckpointRoot,
        attestations: &[CheckpointQuorumAttestation],
    ) -> Result<(), SubnetRouterError> {
        if self.l1_committee.is_empty() || self.l1_quorum == 0 {
            return Err(SubnetRouterError::InvalidArgument(
                "L1 committee not configured; call with_l1_quorum first".into(),
            ));
        }
        if attestations.len() < usize::from(self.l1_quorum) {
            return Err(SubnetRouterError::InvalidSignature(format!(
                "insufficient L1 checkpoint attestations: got {}, need >= {}",
                attestations.len(),
                self.l1_quorum
            )));
        }
        let digest = compute_checkpoint_quorum_digest(self.chain_id, &checkpoint);
        let mut seen = BTreeSet::new();
        let mut leaves = Vec::with_capacity(attestations.len());
        for att in attestations {
            let val_addr = att.validator_pubkey.address();
            if !self.l1_committee.contains(&val_addr) {
                return Err(SubnetRouterError::InvalidSignature(
                    "checkpoint attestation signer not in L1 committee".into(),
                ));
            }
            if !seen.insert(val_addr) {
                return Err(SubnetRouterError::InvalidSignature(
                    "duplicate validator in checkpoint quorum attestations".into(),
                ));
            }
            verify_ots_signature(
                &att.validator_pubkey,
                TxDomain::ValidatorConsensus,
                self.chain_id,
                &digest,
                &att.validator_sig,
            )?;
            self.spent_leaves
                .check_unspent(val_addr, att.validator_sig.leaf_index, digest)
                .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;
            leaves.push((val_addr, att.validator_sig.leaf_index, digest));
        }
        if seen.len() < usize::from(self.l1_quorum) {
            return Err(SubnetRouterError::InvalidSignature(
                "insufficient distinct L1 validators for checkpoint quorum".into(),
            ));
        }
        self.apply_verified_checkpoint(checkpoint)?;
        for (addr, leaf_idx, d) in leaves {
            self.spent_leaves
                .mark_spent(addr, leaf_idx, d)
                .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;
        }
        Ok(())
    }

    /// Strictly advance the anchored L1 [`GlobalCheckpointRoot`]:
    /// - When an L1 committee is configured via [`Self::with_l1_quorum`], rejects unauthenticated
    ///   updates (must use [`Self::update_checkpoint_with_quorum`], `CRIT-5`).
    /// - Enforces strictly increasing `checkpoint_seq` (blocks same-seq overwrite unfreeze, `CRIT-14`).
    /// - Enforces monotonic `timestamp_secs`.
    /// - Rejects any attempt to clear an already-frozen subnet bit and syncs newly frozen bits.
    pub fn update_checkpoint(
        &mut self,
        checkpoint: GlobalCheckpointRoot,
    ) -> Result<(), SubnetRouterError> {
        if !self.l1_committee.is_empty() {
            return Err(SubnetRouterError::InvalidSignature(
                "L1 quorum committee is configured; use update_checkpoint_with_quorum".into(),
            ));
        }
        self.apply_verified_checkpoint(checkpoint)
    }

    fn apply_verified_checkpoint(
        &mut self,
        checkpoint: GlobalCheckpointRoot,
    ) -> Result<(), SubnetRouterError> {
        if checkpoint.checkpoint_seq.0 <= self.latest_checkpoint.checkpoint_seq.0 {
            return Err(SubnetRouterError::CheckpointRegression {
                current_seq: self.latest_checkpoint.checkpoint_seq.0,
                offered_seq: checkpoint.checkpoint_seq.0,
            });
        }
        if checkpoint.timestamp_secs < self.latest_checkpoint.timestamp_secs {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "checkpoint timestamp regression: {} < {}",
                checkpoint.timestamp_secs, self.latest_checkpoint.timestamp_secs
            )));
        }
        // Fail closed if the offered checkpoint attempts to unfreeze any already-frozen subnet.
        for &frozen_sid in &self.frozen_subnets {
            if !checkpoint.is_shard_frozen(frozen_sid as u16)? {
                return Err(SubnetRouterError::SubnetFrozenInCheckpoint(frozen_sid));
            }
        }
        // Propagate any newly frozen shards from the new checkpoint into local freeze state.
        for sid in 0..MAX_SUBNETS {
            if checkpoint.is_shard_frozen(sid as u16)? && self.frozen_subnets.insert(sid) {
                for (&(ts_sid, _), ts) in &mut self.turnstiles {
                    if ts_sid == sid {
                        ts.freeze_subnet();
                    }
                }
            }
        }
        if checkpoint.timestamp_secs > self.last_l1_time_secs {
            self.last_l1_time_secs = checkpoint.timestamp_secs;
        }
        self.finalized_checkpoints
            .insert(checkpoint.checkpoint_seq.0, checkpoint);
        self.latest_checkpoint = checkpoint;
        Ok(())
    }

    /// Register a `(subnet_id, asset_id)` turnstile with its authorized WOTS+ signer, maturity
    /// window `maturity_secs`, and asset-scoped bounded anti-replay [`TeleportNullifierBitmap`]
    /// (`CRIT-5`, `CRIT-13`, `CRIT-14`).
    pub fn register_subnet_turnstile(
        &mut self,
        subnet_id: u32,
        asset_id: PrimitiveAssetId,
        authorizer: VernamAddress,
        maturity_secs: u64,
        bitmap_capacity_bits: usize,
    ) -> Result<(), SubnetRouterError> {
        Self::validate_subnet_id(subnet_id)?;
        if authorizer == VernamAddress::ZERO {
            return Err(SubnetRouterError::InvalidArgument(
                "subnet turnstile authorizer cannot be zero address".into(),
            ));
        }
        if self.is_subnet_frozen(subnet_id, &self.latest_checkpoint)? {
            return Err(SubnetRouterError::SubnetFrozenInCheckpoint(subnet_id));
        }
        if let Some(&existing_auth) = self.subnet_authorizers.get(&subnet_id)
            && !ct_eq_32(existing_auth.as_bytes(), authorizer.as_bytes())
        {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "subnet {subnet_id} already has a different registered authorizer"
            )));
        }
        let key = (subnet_id, asset_id);
        if self.turnstiles.contains_key(&key) {
            return Err(SubnetRouterError::TurnstileAlreadyRegistered {
                subnet_id,
                asset_id,
            });
        }
        let bitmap = TeleportNullifierBitmap::new(bitmap_capacity_bits)?;
        self.subnet_authorizers.insert(subnet_id, authorizer);
        self.nullifier_bitmaps.insert(key, bitmap);
        self.turnstiles.insert(
            key,
            ScalableTurnstile::new(subnet_id, asset_id, maturity_secs, false),
        );
        Ok(())
    }

    /// Deposit L1-escrowed `amount` of `asset_id` into `subnet_id`'s gross `Delta_out` turnstile.
    pub fn deposit_to_subnet(
        &mut self,
        subnet_id: u32,
        asset_id: PrimitiveAssetId,
        amount: u64,
    ) -> Result<u64, SubnetRouterError> {
        Self::validate_subnet_id(subnet_id)?;
        self.ensure_subnet_not_frozen_in_ckpt(subnet_id, &self.latest_checkpoint)?;
        let ts = self
            .turnstiles
            .get_mut(&(subnet_id, asset_id))
            .ok_or(SubnetRouterError::TurnstileNotRegistered {
                subnet_id,
                asset_id,
            })?;
        Ok(ts.deposit(amount)?)
    }

    /// Freeze ONLY `subnet_id` across its turnstiles, the explicit freeze set, and the router's
    /// active `latest_checkpoint` (`CRIT-14`, `L-02`).
    ///
    /// Isolated by construction: healthy subnets remain 100% operational and can still finalize
    /// packets presenting the genuine unmodified L1 quorum checkpoint in `finalized_checkpoints`.
    pub fn freeze_subnet(&mut self, subnet_id: u32) -> Result<(), SubnetRouterError> {
        Self::validate_subnet_id(subnet_id)?;
        self.frozen_subnets.insert(subnet_id);
        for (&(sid, _), ts) in &mut self.turnstiles {
            if sid == subnet_id {
                ts.freeze_subnet();
            }
        }
        self.latest_checkpoint
            .mark_shard_frozen(subnet_id as u16)?;
        Ok(())
    }

    /// Stage a cross-subnet packet out of `source_subnet`, reserving `amount` inside
    /// `source_subnet`'s gross `Delta_out` turnstile for `T_maturity` using server-observed
    /// monotonic L1 time `now_secs` (`CRIT-5`, `CRIT-13`, `CRIT-14`).
    ///
    /// Requires a verified [`SignedPacketInitAuth`] proving BOTH:
    /// 1. L2 Merkle inclusion of the canonical packet leaf against `auth.l2_withdrawals_root`
    ///    (and membership in `pinned_subnet_roots` if configured for `source_subnet`).
    /// 2. Valid single-use WOTS+ signature from `source_subnet`'s registered authorizer.
    #[allow(clippy::too_many_arguments)]
    pub fn initiate_packet(
        &mut self,
        source_subnet: u32,
        dest_subnet: u32,
        asset_id: PrimitiveAssetId,
        amount: u64,
        recipient: VernamAddress,
        packet_seq: u64,
        payload: Vec<u8>,
        now_secs: u64,
        auth: &SignedPacketInitAuth,
    ) -> Result<CrossSubnetPacket, SubnetRouterError> {
        Self::validate_subnet_id(source_subnet)?;
        Self::validate_subnet_id(dest_subnet)?;
        if source_subnet == dest_subnet {
            return Err(SubnetRouterError::InvalidArgument(
                "source_subnet and dest_subnet must differ".into(),
            ));
        }
        if now_secs < self.last_l1_time_secs {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "L1 clock regression on initiate_packet: now_secs {now_secs} < {}",
                self.last_l1_time_secs
            )));
        }
        if payload.len() > MAX_PACKET_PAYLOAD_BYTES {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "packet payload length {} exceeds max {MAX_PACKET_PAYLOAD_BYTES}",
                payload.len()
            )));
        }
        if !self.turnstiles.contains_key(&(dest_subnet, asset_id)) {
            return Err(SubnetRouterError::TurnstileNotRegistered {
                subnet_id: dest_subnet,
                asset_id,
            });
        }
        self.ensure_subnet_not_frozen_in_ckpt(source_subnet, &self.latest_checkpoint)?;
        self.ensure_subnet_not_frozen_in_ckpt(dest_subnet, &self.latest_checkpoint)?;
        if self.turnstiles[&(dest_subnet, asset_id)].is_frozen() {
            return Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::SubnetFrozen(dest_subnet),
            ));
        }

        // CRIT-5: Verify source-subnet registered authorizer, L2 Merkle inclusion proof,
        // and single-use WOTS+ signature before touching turnstile state!
        let expected_authorizer = *self.subnet_authorizers.get(&source_subnet).ok_or(
            SubnetRouterError::TurnstileNotRegistered {
                subnet_id: source_subnet,
                asset_id,
            },
        )?;
        if ct_eq_32(&auth.l2_withdrawals_root, &[0u8; 32]) {
            return Err(SubnetRouterError::InvalidSignature(
                "packet initiation l2_withdrawals_root cannot be zero".into(),
            ));
        }
        if let Some(pinned) = self.pinned_subnet_roots.get(&source_subnet)
            && !pinned.contains(&auth.l2_withdrawals_root)
        {
            return Err(SubnetRouterError::InvalidSignature(
                "packet l2_withdrawals_root is not pinned for source_subnet".into(),
            ));
        }
        let packet_leaf = compute_packet_merkle_leaf(
            self.chain_id,
            source_subnet,
            dest_subnet,
            &asset_id,
            amount,
            recipient,
            packet_seq,
            &payload,
        );
        let computed_root = compute_exit_merkle_root(packet_leaf, &auth.merkle_proof)
            .map_err(|e| SubnetRouterError::InvalidSignature(e.to_string()))?;
        if !ct_eq_32(&computed_root, &auth.l2_withdrawals_root) {
            return Err(SubnetRouterError::InvalidSignature(
                "packet Merkle inclusion proof does not match l2_withdrawals_root".into(),
            ));
        }
        let signer_addr = auth.authorizer_pubkey.address();
        if !ct_eq_32(signer_addr.as_bytes(), expected_authorizer.as_bytes()) {
            return Err(SubnetRouterError::InvalidSignature(
                "packet initiation signer does not match registered source_subnet authorizer"
                    .into(),
            ));
        }
        let auth_digest = SignedPacketInitAuth::canonical_digest(
            self.chain_id,
            source_subnet,
            dest_subnet,
            &asset_id,
            amount,
            recipient,
            packet_seq,
            &payload,
            &auth.l2_withdrawals_root,
            &auth.authorizer_pubkey,
        );
        verify_ots_signature(
            &auth.authorizer_pubkey,
            TxDomain::Express,
            self.chain_id,
            &auth_digest,
            &auth.authorizer_sig,
        )?;
        self.spent_leaves
            .check_unspent(signer_addr, auth.authorizer_sig.leaf_index, auth_digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;

        // CRIT-13: Check asset-scoped anti-replay bitmap AND reserve in-flight packet_seq
        // BEFORE reserving turnstile escrow.
        let src_key = (source_subnet, asset_id);
        let bitmap = self
            .nullifier_bitmaps
            .get(&src_key)
            .ok_or(SubnetRouterError::TurnstileNotRegistered {
                subnet_id: source_subnet,
                asset_id,
            })?;
        if bitmap.is_set(packet_seq)? {
            return Err(SubnetRouterError::NullifierReplayed(packet_seq));
        }
        let seq_key = (source_subnet, asset_id, packet_seq);
        if self.pending_packet_seqs.contains(&seq_key) {
            return Err(SubnetRouterError::NullifierReplayed(packet_seq));
        }

        let packet_id = CrossSubnetPacket::derive_id(
            self.chain_id,
            source_subnet,
            dest_subnet,
            &asset_id,
            amount,
            recipient,
            packet_seq,
            &payload,
            now_secs,
        );
        if self.pending_packets.contains_key(&packet_id) {
            return Err(SubnetRouterError::PacketAlreadyPending(packet_id));
        }
        if self.delivered_ids.contains(&packet_id) {
            return Err(SubnetRouterError::PacketAlreadyDelivered(packet_id));
        }

        let nullifier = TeleportNullifier::derive(
            self.chain_id,
            source_subnet,
            &asset_id,
            packet_seq,
            recipient.as_bytes(),
            amount,
        );

        let src_ts = self
            .turnstiles
            .get_mut(&src_key)
            .ok_or(SubnetRouterError::TurnstileNotRegistered {
                subnet_id: source_subnet,
                asset_id,
            })?;
        src_ts.initiate_exit(nullifier, amount, now_secs)?;

        self.spent_leaves
            .mark_spent(signer_addr, auth.authorizer_sig.leaf_index, auth_digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;

        let packet = CrossSubnetPacket {
            packet_id,
            chain_id: self.chain_id,
            source_subnet,
            dest_subnet,
            asset_id,
            amount,
            recipient,
            packet_seq,
            payload,
            initiated_secs: now_secs,
            nullifier,
        };
        self.pending_packet_seqs.insert(seq_key);
        self.pending_packets.insert(packet_id, packet.clone());
        self.last_l1_time_secs = now_secs;
        Ok(packet)
    }

    /// Cancel an unsettled pending packet, releasing its turnstile escrow reservation and
    /// in-flight `packet_seq` reservation (`CRIT-5`, `CRIT-13`). Requires a verified single-use
    /// [`SignedPacketCancelAuth`] signed by `source_subnet`'s registered authorizer.
    pub fn cancel_pending_packet(
        &mut self,
        packet_id: [u8; 32],
        burn_nullifier: bool,
        auth: &SignedPacketCancelAuth,
    ) -> Result<CrossSubnetPacket, SubnetRouterError> {
        let packet = self
            .pending_packets
            .get(&packet_id)
            .ok_or(SubnetRouterError::PacketNotFound(packet_id))?
            .clone();
        if !ct_eq_32(&auth.packet_id, &packet_id) || auth.burn_nullifier != burn_nullifier {
            return Err(SubnetRouterError::InvalidSignature(
                "cancel auth packet_id or burn_nullifier mismatch".into(),
            ));
        }
        let expected_authorizer = *self.subnet_authorizers.get(&packet.source_subnet).ok_or(
            SubnetRouterError::TurnstileNotRegistered {
                subnet_id: packet.source_subnet,
                asset_id: packet.asset_id,
            },
        )?;
        let signer_addr = auth.authorizer_pubkey.address();
        if !ct_eq_32(signer_addr.as_bytes(), expected_authorizer.as_bytes()) {
            return Err(SubnetRouterError::InvalidSignature(
                "cancel signer does not match registered source_subnet authorizer".into(),
            ));
        }
        let digest = SignedPacketCancelAuth::canonical_digest(
            self.chain_id,
            &packet_id,
            burn_nullifier,
            &auth.authorizer_pubkey,
        );
        verify_ots_signature(
            &auth.authorizer_pubkey,
            TxDomain::Express,
            self.chain_id,
            &digest,
            &auth.authorizer_sig,
        )?;
        self.spent_leaves
            .check_unspent(signer_addr, auth.authorizer_sig.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;

        let src_key = (packet.source_subnet, packet.asset_id);
        let src_ts = self
            .turnstiles
            .get_mut(&src_key)
            .ok_or(SubnetRouterError::TurnstileNotRegistered {
                subnet_id: packet.source_subnet,
                asset_id: packet.asset_id,
            })?;
        src_ts.cancel_pending_exit(packet.nullifier, burn_nullifier)?;
        if burn_nullifier {
            let bitmap = self
                .nullifier_bitmaps
                .get_mut(&src_key)
                .ok_or(SubnetRouterError::TurnstileNotRegistered {
                    subnet_id: packet.source_subnet,
                    asset_id: packet.asset_id,
                })?;
            bitmap.mark_spent(packet.packet_seq)?;
        }
        self.spent_leaves
            .mark_spent(signer_addr, auth.authorizer_sig.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;
        self.pending_packet_seqs
            .remove(&(packet.source_subnet, packet.asset_id, packet.packet_seq));
        self.pending_packets.remove(&packet_id);
        Ok(packet)
    }

    /// Atomically finalize a matured cross-subnet packet across L1:
    /// 1. Verifies `anchored_ckpt` strictly matches a router-trusted finalized
    ///    [`GlobalCheckpointRoot`] with `checkpoint_seq >= latest_checkpoint.checkpoint_seq`
    ///    (never trusting self-attested caller checkpoints, `CRIT-5`).
    /// 2. Enforces monotonic L1 `now_secs` and strict post-maturity
    ///    (`now_secs > ready_at_secs` AND `trusted_ckpt.timestamp_secs > ready_at_secs`, `LOW-9`).
    /// 3. Verifies neither `source_subnet` nor `dest_subnet` is frozen in `frozen_subnets`,
    ///    `latest_checkpoint`, `trusted_ckpt`, or turnstiles.
    /// 4. Verifies anti-replay nullifier in BOTH asset-scoped [`TeleportNullifierBitmap`] and turnstile.
    /// 5. Finalizes source turnstile exit and atomically credits `dest_subnet`'s turnstile & inbox.
    pub fn finalize_and_route_packet(
        &mut self,
        packet_id: [u8; 32],
        now_secs: u64,
        anchored_ckpt: &GlobalCheckpointRoot,
    ) -> Result<RoutedPacketReceipt, SubnetRouterError> {
        if self.delivered_ids.contains(&packet_id) {
            return Err(SubnetRouterError::PacketAlreadyDelivered(packet_id));
        }
        if now_secs < self.last_l1_time_secs {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "L1 clock regression on finalize_and_route_packet: now_secs {now_secs} < {}",
                self.last_l1_time_secs
            )));
        }
        if anchored_ckpt.checkpoint_seq.0 < self.latest_checkpoint.checkpoint_seq.0 {
            return Err(SubnetRouterError::CheckpointRegression {
                current_seq: self.latest_checkpoint.checkpoint_seq.0,
                offered_seq: anchored_ckpt.checkpoint_seq.0,
            });
        }
        // CRIT-5: Never trust an unverified caller-supplied GlobalCheckpointRoot!
        // `anchored_ckpt` MUST match a finalized checkpoint already authenticated & stored in this router.
        let trusted_ckpt = self
            .finalized_checkpoints
            .get(&anchored_ckpt.checkpoint_seq.0)
            .copied()
            .ok_or_else(|| {
                SubnetRouterError::InvalidSignature(
                    "anchored_ckpt is not a router-verified finalized GlobalCheckpointRoot (call update_checkpoint[_with_quorum] first)"
                        .into(),
                )
            })?;
        if trusted_ckpt != *anchored_ckpt {
            return Err(SubnetRouterError::InvalidSignature(
                "anchored_ckpt fields do not match router-verified finalized GlobalCheckpointRoot"
                    .into(),
            ));
        }
        let packet = self
            .pending_packets
            .get(&packet_id)
            .ok_or(SubnetRouterError::PacketNotFound(packet_id))?
            .clone();

        // Enforce isolated subnet freeze checks against explicit freeze set, router checkpoint,
        // and verified finalized checkpoint.
        self.ensure_subnet_not_frozen_in_ckpt(packet.source_subnet, &self.latest_checkpoint)?;
        self.ensure_subnet_not_frozen_in_ckpt(packet.dest_subnet, &self.latest_checkpoint)?;
        self.ensure_subnet_not_frozen_in_ckpt(packet.source_subnet, &trusted_ckpt)?;
        self.ensure_subnet_not_frozen_in_ckpt(packet.dest_subnet, &trusted_ckpt)?;

        // CRIT-5, CRIT-14, LOW-9: Enforce strict post-maturity (`> ready_at_secs`) against BOTH
        // server-observed `now_secs` AND router-trusted `trusted_ckpt.timestamp_secs`.
        let src_key = (packet.source_subnet, packet.asset_id);
        let maturity_secs = self
            .turnstiles
            .get(&src_key)
            .ok_or(SubnetRouterError::TurnstileNotRegistered {
                subnet_id: packet.source_subnet,
                asset_id: packet.asset_id,
            })?
            .maturity_secs();
        let ready_at_secs = packet
            .initiated_secs
            .checked_add(maturity_secs)
            .ok_or(SubnetRouterError::ArithmeticOverflow("packet_maturity"))?;
        if now_secs <= ready_at_secs {
            return Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature {
                    now_secs,
                    ready_at_secs,
                },
            ));
        }
        if trusted_ckpt.timestamp_secs <= ready_at_secs {
            return Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature {
                    now_secs: trusted_ckpt.timestamp_secs,
                    ready_at_secs,
                },
            ));
        }

        // Pre-flight destination turnstile checks BEFORE mutating source turnstile (atomicity!).
        {
            let dst_ts = self
                .turnstiles
                .get(&(packet.dest_subnet, packet.asset_id))
                .ok_or(SubnetRouterError::TurnstileNotRegistered {
                    subnet_id: packet.dest_subnet,
                    asset_id: packet.asset_id,
                })?;
            if dst_ts.is_frozen() {
                return Err(SubnetRouterError::Turnstile(
                    MultiAssetTurnstileError::SubnetFrozen(packet.dest_subnet),
                ));
            }
            if dst_ts.gross_deposited().checked_add(packet.amount).is_none()
                || dst_ts.escrowed_balance().checked_add(packet.amount).is_none()
            {
                return Err(SubnetRouterError::ArithmeticOverflow("dest_turnstile_deposit"));
            }
        }

        // Pre-flight asset-scoped bitmap anti-replay check BEFORE mutating source turnstile.
        {
            let bitmap = self
                .nullifier_bitmaps
                .get(&src_key)
                .ok_or(SubnetRouterError::TurnstileNotRegistered {
                    subnet_id: packet.source_subnet,
                    asset_id: packet.asset_id,
                })?;
            if bitmap.is_set(packet.packet_seq)? {
                return Err(SubnetRouterError::NullifierReplayed(packet.packet_seq));
            }
        }

        // Step 1: Finalize exit on source turnstile (enforces T_maturity + gross Delta_out + nullifier).
        let source_escrow_after = {
            let src_ts = self
                .turnstiles
                .get_mut(&src_key)
                .ok_or(SubnetRouterError::TurnstileNotRegistered {
                    subnet_id: packet.source_subnet,
                    asset_id: packet.asset_id,
                })?;
            let finalized_amount = src_ts.finalize_exit(packet.nullifier, now_secs)?;
            if finalized_amount != packet.amount {
                return Err(SubnetRouterError::ConservationViolation(
                    "finalized_exit_amount_mismatch",
                ));
            }
            src_ts.escrowed_balance()
        };

        // Step 2: Mark nullifier slot permanently spent in asset-scoped TeleportNullifierBitmap.
        let bitmap = self
            .nullifier_bitmaps
            .get_mut(&src_key)
            .ok_or(SubnetRouterError::TurnstileNotRegistered {
                subnet_id: packet.source_subnet,
                asset_id: packet.asset_id,
            })?;
        bitmap.mark_spent(packet.packet_seq)?;

        // Step 3: Atomically deposit exact amount into destination subnet turnstile.
        let dest_escrow_after = {
            let dst_ts = self
                .turnstiles
                .get_mut(&(packet.dest_subnet, packet.asset_id))
                .ok_or(SubnetRouterError::TurnstileNotRegistered {
                    subnet_id: packet.dest_subnet,
                    asset_id: packet.asset_id,
                })?;
            dst_ts.deposit(packet.amount)?
        };

        self.pending_packet_seqs
            .remove(&(packet.source_subnet, packet.asset_id, packet.packet_seq));
        self.pending_packets.remove(&packet_id);
        self.delivered_ids.insert(packet_id);
        self.dest_inboxes
            .entry(packet.dest_subnet)
            .or_default()
            .push(packet.clone());
        self.last_l1_time_secs = now_secs;

        Ok(RoutedPacketReceipt {
            packet_id,
            source_subnet: packet.source_subnet,
            dest_subnet: packet.dest_subnet,
            asset_id: packet.asset_id,
            amount: packet.amount,
            source_escrow_after,
            dest_escrow_after,
            routed_at_secs: now_secs,
        })
    }

    /// Return the escrowed balance of `(subnet_id, asset_id)` if registered.
    pub fn escrowed_balance(&self, subnet_id: u32, asset_id: PrimitiveAssetId) -> Option<u64> {
        self.turnstiles
            .get(&(subnet_id, asset_id))
            .map(ScalableTurnstile::escrowed_balance)
    }

    /// Return all packets atomically delivered to `dest_subnet`.
    pub fn delivered_to_subnet(&self, dest_subnet: u32) -> &[CrossSubnetPacket] {
        self.dest_inboxes
            .get(&dest_subnet)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Verify hard L1 containment invariants across every registered turnstile.
    pub fn verify_all_turnstile_invariants(&self) -> bool {
        self.turnstiles
            .values()
            .all(ScalableTurnstile::check_invariants)
    }

    fn validate_subnet_id(subnet_id: u32) -> Result<(), SubnetRouterError> {
        if subnet_id >= MAX_SUBNETS {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "subnet_id {subnet_id} exceeds MAX_SUBNETS ({MAX_SUBNETS})"
            )));
        }
        Ok(())
    }

    fn is_subnet_frozen(
        &self,
        subnet_id: u32,
        ckpt: &GlobalCheckpointRoot,
    ) -> Result<bool, SubnetRouterError> {
        Self::validate_subnet_id(subnet_id)?;
        if self.frozen_subnets.contains(&subnet_id) {
            return Ok(true);
        }
        Ok(ckpt.is_shard_frozen(subnet_id as u16)?)
    }

    fn ensure_subnet_not_frozen_in_ckpt(
        &self,
        subnet_id: u32,
        ckpt: &GlobalCheckpointRoot,
    ) -> Result<(), SubnetRouterError> {
        if self.is_subnet_frozen(subnet_id, ckpt)? {
            return Err(SubnetRouterError::SubnetFrozenInCheckpoint(subnet_id));
        }
        Ok(())
    }
}

// ============================================================================
// 2. Zero-Fork `CryptoSuiteRegistry` & WOTS+-Authenticated `RotateSuiteTx`
// ============================================================================

/// Metadata entry for a registered cryptographic suite inside [`CryptoSuiteRegistry`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuiteDescriptor {
    pub suite_id: CryptoSuiteId,
    pub name: String,
    pub protocol_version: u16,
    pub enabled: bool,
}

/// WOTS+ (and optional IT-USS for `HybridWotsUss`) authenticated live account suite rotation
/// transaction (`HIGH-08`, `MED-03`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RotateSuiteTx {
    pub chain_id: u64,
    pub account: VernamAddress,
    pub old_suite: CryptoSuiteId,
    pub new_suite: CryptoSuiteId,
    pub new_pubkey: OtsPublicKey,
    pub nonce: u64,
    pub signer_pubkey: OtsPublicKey,
    pub signature: OtsSignature,
    /// Mandatory single-use IT-USS signature whenever rotating from `CryptoSuiteId::HybridWotsUss`.
    pub uss_signature: Option<UssSignature>,
}

impl RotateSuiteTx {
    /// Canonical suite-domain-separated digest signed by the account's active WOTS+ (and USS) key.
    pub fn canonical_signing_digest(
        chain_id: u64,
        account: VernamAddress,
        old_suite: CryptoSuiteId,
        new_suite: CryptoSuiteId,
        new_pubkey: &OtsPublicKey,
        nonce: u64,
    ) -> [u8; 32] {
        let mut body = Vec::with_capacity(144);
        body.extend_from_slice(SUITE_ROTATE_DOMAIN);
        body.extend_from_slice(&chain_id.to_le_bytes());
        body.extend_from_slice(account.as_bytes());
        body.extend_from_slice(&old_suite.as_u16().to_le_bytes());
        body.extend_from_slice(&new_suite.as_u16().to_le_bytes());
        body.extend_from_slice(&new_pubkey.to_bytes());
        body.extend_from_slice(&nonce.to_le_bytes());
        suite_domain_digest(new_suite, DomainTag::AgiIntentAuth, &body)
    }

    /// Production constructor signing a live [`RotateSuiteTx`] with a durably WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] and explicit `account` address (works post-rotation,
    /// `HIGH-08`, `MED-03`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        signer_tree: &OtsMerkleTree,
        signer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        account: VernamAddress,
        old_suite: CryptoSuiteId,
        new_suite: CryptoSuiteId,
        new_pubkey: OtsPublicKey,
        nonce: u64,
        uss_signature: Option<UssSignature>,
    ) -> Result<Self, SubnetRouterError> {
        let digest = Self::canonical_signing_digest(
            chain_id,
            account,
            old_suite,
            new_suite,
            &new_pubkey,
            nonce,
        );
        let signature = signer_tree.sign_with_verified_leaf(
            signer_seed,
            leaf,
            TxDomain::KeyRotate,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            account,
            old_suite,
            new_suite,
            new_pubkey,
            nonce,
            signer_pubkey: signer_tree.public_key(),
            signature,
            uss_signature,
        })
    }

    /// Test/bench-sim raw leaf signing constructor accepting explicit `account` address
    /// (gated off on mainnet builds, `HIGH-08`, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        signer_tree: &OtsMerkleTree,
        signer_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        account: VernamAddress,
        old_suite: CryptoSuiteId,
        new_suite: CryptoSuiteId,
        new_pubkey: OtsPublicKey,
        nonce: u64,
        uss_signature: Option<UssSignature>,
    ) -> Result<Self, SubnetRouterError> {
        let digest = Self::canonical_signing_digest(
            chain_id,
            account,
            old_suite,
            new_suite,
            &new_pubkey,
            nonce,
        );
        let signature = signer_tree.sign_leaf_raw(
            signer_seed,
            leaf_index,
            TxDomain::KeyRotate,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            account,
            old_suite,
            new_suite,
            new_pubkey,
            nonce,
            signer_pubkey: signer_tree.public_key(),
            signature,
            uss_signature,
        })
    }
}

/// WOTS+-authenticated initial account registration for [`CryptoSuiteRegistry`] (`H-14`).
///
/// Prevents unauthenticated outsiders from front-running `register_account(pk_victim, HybridWotsUss)`
/// to permanently lock out a victim's suite rotation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedAccountRegistration {
    pub chain_id: u64,
    pub pubkey: OtsPublicKey,
    pub initial_suite: CryptoSuiteId,
    pub signature: OtsSignature,
}

impl SignedAccountRegistration {
    pub fn canonical_signing_digest(
        chain_id: u64,
        pubkey: &OtsPublicKey,
        initial_suite: CryptoSuiteId,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-CRYPTO-REG-ACCOUNT-V1");
        h.update(&chain_id.to_le_bytes());
        h.update(&pubkey.to_bytes());
        h.update(&initial_suite.as_u16().to_le_bytes());
        h.finalize()
    }

    /// Production constructor signing initial account registration with a WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`H-14`).
    pub fn sign_with_verified_leaf(
        tree: &OtsMerkleTree,
        seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        initial_suite: CryptoSuiteId,
    ) -> Result<Self, SubnetRouterError> {
        let pubkey = tree.public_key();
        let digest = Self::canonical_signing_digest(chain_id, &pubkey, initial_suite);
        let signature =
            tree.sign_with_verified_leaf(seed, leaf, TxDomain::KeyRotate, chain_id, &digest)?;
        Ok(Self {
            chain_id,
            pubkey,
            initial_suite,
            signature,
        })
    }

    /// Test/bench-sim helper signing initial account registration with a raw leaf index (`H-14`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn sign(
        tree: &OtsMerkleTree,
        seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        initial_suite: CryptoSuiteId,
    ) -> Result<Self, SubnetRouterError> {
        let pubkey = tree.public_key();
        let digest = Self::canonical_signing_digest(chain_id, &pubkey, initial_suite);
        let signature =
            tree.sign_leaf_raw(seed, leaf_index, TxDomain::KeyRotate, chain_id, &digest)?;
        Ok(Self {
            chain_id,
            pubkey,
            initial_suite,
            signature,
        })
    }
}

/// WOTS+ (and dual IT-USS when already `HybridWotsUss`) authenticated registration of a single-use
/// [`UssVerifierShare`] inside [`CryptoSuiteRegistry`] (`H-14`).
///
/// Prevents unauthenticated outsiders or WOTS+-only attackers from injecting attacker-controlled
/// USS verifier shares to bypass `HybridWotsUss` dual-factor rotation security.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedUssShareRegistration {
    pub chain_id: u64,
    pub account: VernamAddress,
    pub signer_pubkey: OtsPublicKey,
    pub share: UssVerifierShare,
    pub signature: OtsSignature,
    /// Mandatory single-use IT-USS signature from an ALREADY-registered share whenever `account`
    /// is already operating under `CryptoSuiteId::HybridWotsUss` (`H-14`).
    pub active_uss_signature: Option<UssSignature>,
}

impl SignedUssShareRegistration {
    pub fn canonical_signing_digest(
        chain_id: u64,
        account: VernamAddress,
        signer_pubkey: &OtsPublicKey,
        share: &UssVerifierShare,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-CRYPTO-REG-USS-SHARE-V1");
        h.update(&chain_id.to_le_bytes());
        h.update(account.as_bytes());
        h.update(&signer_pubkey.to_bytes());
        h.update(&share.to_bytes());
        h.finalize()
    }

    /// Production constructor authenticating a USS verifier share registration with a WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`H-14`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        signer_tree: &OtsMerkleTree,
        signer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        account: VernamAddress,
        share: UssVerifierShare,
        active_uss_signature: Option<UssSignature>,
    ) -> Result<Self, SubnetRouterError> {
        let signer_pubkey = signer_tree.public_key();
        let digest = Self::canonical_signing_digest(chain_id, account, &signer_pubkey, &share);
        let signature = signer_tree.sign_with_verified_leaf(
            signer_seed,
            leaf,
            TxDomain::KeyRotate,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            account,
            signer_pubkey,
            share,
            signature,
            active_uss_signature,
        })
    }

    /// Test/bench-sim helper authenticating a USS verifier share registration (`H-14`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        signer_tree: &OtsMerkleTree,
        signer_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        account: VernamAddress,
        share: UssVerifierShare,
        active_uss_signature: Option<UssSignature>,
    ) -> Result<Self, SubnetRouterError> {
        let signer_pubkey = signer_tree.public_key();
        let digest = Self::canonical_signing_digest(chain_id, account, &signer_pubkey, &share);
        let signature = signer_tree.sign_leaf_raw(
            signer_seed,
            leaf_index,
            TxDomain::KeyRotate,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            account,
            signer_pubkey,
            share,
            signature,
            active_uss_signature,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AccountSuiteState {
    active_suite: CryptoSuiteId,
    active_pubkey: OtsPublicKey,
    rotation_nonce: u64,
}

/// Live pluggable registry of cryptographic suites built on
/// [`vernam_primitives::crypto_suite::CryptoSuiteId`], enforcing strict monotonic security-rank
/// upgrades (`new_suite.security_rank() >= old_suite.security_rank()`), dual WOTS+ + IT-USS
/// verification on `HybridWotsUss` rotations (`HIGH-08`), and non-overwritable registration
/// (`CRIT-15`).
#[derive(Debug, Clone)]
pub struct CryptoSuiteRegistry {
    chain_id: u64,
    policy: CryptoSuitePolicy,
    suites: BTreeMap<CryptoSuiteId, SuiteDescriptor>,
    accounts: BTreeMap<VernamAddress, AccountSuiteState>,
    spent_leaves: SpentLeafRegistry,
    uss_verifier_shares: BTreeMap<(VernamAddress, u64), UssVerifierShare>,
    burned_uss_slots: BTreeSet<(VernamAddress, u64)>,
}

impl CryptoSuiteRegistry {
    /// Initialize a v6 registry with both `WotsSha3_256` and `HybridWotsUss` enabled.
    pub fn new(chain_id: u64) -> Self {
        let mut suites = BTreeMap::new();
        suites.insert(
            CryptoSuiteId::WotsSha3_256,
            SuiteDescriptor {
                suite_id: CryptoSuiteId::WotsSha3_256,
                name: "WOTS+-SHA3-256".into(),
                protocol_version: CRYPTO_SUITE_PROTOCOL_VERSION,
                enabled: true,
            },
        );
        suites.insert(
            CryptoSuiteId::HybridWotsUss,
            SuiteDescriptor {
                suite_id: CryptoSuiteId::HybridWotsUss,
                name: "Hybrid-WOTS+-USS-IT".into(),
                protocol_version: CRYPTO_SUITE_PROTOCOL_VERSION,
                enabled: true,
            },
        );
        Self {
            chain_id,
            policy: CryptoSuitePolicy::default_v6(),
            suites,
            accounts: BTreeMap::new(),
            spent_leaves: SpentLeafRegistry::default(),
            uss_verifier_shares: BTreeMap::new(),
            burned_uss_slots: BTreeSet::new(),
        }
    }

    /// Update the active [`CryptoSuitePolicy`] (e.g., tightening globally to `strict_hybrid_v6()`).
    pub fn set_policy(&mut self, policy: CryptoSuitePolicy) {
        self.policy = policy;
    }

    #[inline]
    pub const fn policy(&self) -> CryptoSuitePolicy {
        self.policy
    }

    /// Register or update metadata for a cryptographic suite.
    pub fn register_suite(&mut self, descriptor: SuiteDescriptor) {
        self.suites.insert(descriptor.suite_id, descriptor);
    }

    /// Enable or disable a registered suite live with zero fork.
    pub fn set_suite_enabled(
        &mut self,
        suite_id: CryptoSuiteId,
        enabled: bool,
    ) -> Result<(), SubnetRouterError> {
        let desc = self
            .suites
            .get_mut(&suite_id)
            .ok_or(SubnetRouterError::SuiteNotRegistered(suite_id))?;
        desc.enabled = enabled;
        Ok(())
    }

    /// Register a single-use IT-USS verifier share for `reg.account`, authenticated by the account's
    /// active WOTS+ key (tracked in `spent_leaves`) and, when already operating under
    /// `CryptoSuiteId::HybridWotsUss`, additionally authenticated by an already-registered single-use
    /// IT-USS factor (`HIGH-08`, `H-14`).
    pub fn register_uss_verifier_share(
        &mut self,
        reg: &SignedUssShareRegistration,
    ) -> Result<(), SubnetRouterError> {
        if reg.chain_id != self.chain_id {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "SignedUssShareRegistration chain_id mismatch: expected {}, got {}",
                self.chain_id, reg.chain_id
            )));
        }
        let validated_signer = OtsPublicKey::from_bytes(&reg.signer_pubkey.to_bytes())?;
        if let Some(existing) = self.accounts.get(&reg.account) {
            if existing.active_pubkey.to_bytes() != validated_signer.to_bytes() {
                return Err(SubnetRouterError::InvalidSignature(
                    "SignedUssShareRegistration signer_pubkey does not match account active key"
                        .into(),
                ));
            }
        } else {
            let derived = validated_signer.address();
            if !ct_eq_32(derived.as_bytes(), reg.account.as_bytes()) {
                return Err(SubnetRouterError::InvalidSignature(
                    "SignedUssShareRegistration signer_pubkey does not derive to account".into(),
                ));
            }
        }
        let key = (reg.account, reg.share.slot_id);
        if self.burned_uss_slots.contains(&key) || self.uss_verifier_shares.contains_key(&key) {
            return Err(SubnetRouterError::ReplayDetected(format!(
                "USS slot {} already registered or burned for account",
                reg.share.slot_id
            )));
        }
        let digest = SignedUssShareRegistration::canonical_signing_digest(
            reg.chain_id,
            reg.account,
            &validated_signer,
            &reg.share,
        );
        verify_ots_signature(
            &validated_signer,
            TxDomain::KeyRotate,
            self.chain_id,
            &digest,
            &reg.signature,
        )?;
        let signer_addr = validated_signer.address();
        self.spent_leaves
            .check_unspent(signer_addr, reg.signature.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;

        // H-14: When the account is ALREADY on `HybridWotsUss`, enrolling any additional USS
        // verifier share MUST also verify against an already-registered unburned USS share so a
        // WOTS+-only key compromise can NEVER inject rogue USS shares and bypass dual-factor auth!
        let mut uss_slot_to_burn: Option<u64> = None;
        if self.active_suite(reg.account) == CryptoSuiteId::HybridWotsUss {
            let active_uss = reg.active_uss_signature.as_ref().ok_or_else(|| {
                SubnetRouterError::InvalidSignature(
                    "registering new USS verifier share on HybridWotsUss account requires active UssSignature".into(),
                )
            })?;
            let active_key = (reg.account, active_uss.slot_id);
            if self.burned_uss_slots.contains(&active_key) {
                return Err(SubnetRouterError::ReplayDetected(format!(
                    "active USS slot {} already burned",
                    active_uss.slot_id
                )));
            }
            let existing_share = self.uss_verifier_shares.get(&active_key).ok_or_else(|| {
                SubnetRouterError::InvalidSignature(format!(
                    "no registered active UssVerifierShare for slot {}",
                    active_uss.slot_id
                ))
            })?;
            let msg_limbs = UssMessageLimbs::pack_bytes_injective(&digest).map_err(|e| {
                SubnetRouterError::InvalidSignature(format!("USS message pack failed: {e}"))
            })?;
            existing_share
                .verify(&msg_limbs, active_uss)
                .map_err(|e| {
                    SubnetRouterError::InvalidSignature(format!(
                        "active USS verification failed: {e}"
                    ))
                })?;
            uss_slot_to_burn = Some(active_uss.slot_id);
        }

        self.spent_leaves
            .mark_spent(signer_addr, reg.signature.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;
        if let Some(burned_slot) = uss_slot_to_burn {
            let active_key = (reg.account, burned_slot);
            let _ = self.uss_verifier_shares.remove(&active_key);
            self.burned_uss_slots.insert(active_key);
        }
        self.uss_verifier_shares.insert(key, reg.share.clone());
        Ok(())
    }

    /// Explicitly register a NEW account's initial active suite and validated public key,
    /// authenticated by the account owner's WOTS+ signature tracked in `spent_leaves`
    /// (`CRIT-15`, `HIGH-08`, `H-14`).
    pub fn register_account(
        &mut self,
        reg: &SignedAccountRegistration,
    ) -> Result<(), SubnetRouterError> {
        if reg.chain_id != self.chain_id {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "SignedAccountRegistration chain_id mismatch: expected {}, got {}",
                self.chain_id, reg.chain_id
            )));
        }
        let validated_pk = OtsPublicKey::from_bytes(&reg.pubkey.to_bytes())?;
        self.validate_suite_active(reg.initial_suite)?;
        let addr = validated_pk.address();
        if self.accounts.contains_key(&addr) {
            return Err(SubnetRouterError::InvalidArgument(
                "account already registered; use apply_rotate_suite to rotate keys or upgrade suite"
                    .into(),
            ));
        }
        let digest = SignedAccountRegistration::canonical_signing_digest(
            reg.chain_id,
            &validated_pk,
            reg.initial_suite,
        );
        verify_ots_signature(
            &validated_pk,
            TxDomain::KeyRotate,
            self.chain_id,
            &digest,
            &reg.signature,
        )?;
        self.spent_leaves
            .check_unspent(addr, reg.signature.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;
        self.spent_leaves
            .mark_spent(addr, reg.signature.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;
        self.accounts.insert(
            addr,
            AccountSuiteState {
                active_suite: reg.initial_suite,
                active_pubkey: validated_pk,
                rotation_nonce: 0,
            },
        );
        Ok(())
    }

    /// Return an account's active [`CryptoSuiteId`] (defaults to `WotsSha3_256` if unregistered).
    pub fn active_suite(&self, account: VernamAddress) -> CryptoSuiteId {
        self.accounts
            .get(&account)
            .map(|s| s.active_suite)
            .unwrap_or(CryptoSuiteId::WotsSha3_256)
    }

    /// Return an account's current rotation nonce.
    pub fn rotation_nonce(&self, account: VernamAddress) -> u64 {
        self.accounts
            .get(&account)
            .map(|s| s.rotation_nonce)
            .unwrap_or(0)
    }

    /// Apply a WOTS+ (and dual IT-USS for `HybridWotsUss`) authenticated [`RotateSuiteTx`] live
    /// with zero fork (`HIGH-08`).
    pub fn apply_rotate_suite(
        &mut self,
        tx: &RotateSuiteTx,
    ) -> Result<CryptoSuiteId, SubnetRouterError> {
        if tx.chain_id != self.chain_id {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "RotateSuiteTx chain_id mismatch: expected {}, got {}",
                self.chain_id, tx.chain_id
            )));
        }

        // HIGH-08: Validate `new_pubkey` format version and tree_height before accepting rotation.
        let validated_new_pk = OtsPublicKey::from_bytes(&tx.new_pubkey.to_bytes())?;

        let current_suite = self.active_suite(tx.account);
        if tx.old_suite != current_suite {
            return Err(SubnetRouterError::SuiteMismatch {
                expected: current_suite,
                provided: tx.old_suite,
            });
        }

        // Strict anti-downgrade check using vernam_primitives::crypto_suite!
        CryptoSuiteId::validate_no_downgrade(current_suite, tx.new_suite)?;
        self.validate_suite_active(tx.new_suite)?;

        let expected_nonce = self
            .rotation_nonce(tx.account)
            .checked_add(1)
            .ok_or(SubnetRouterError::ArithmeticOverflow("rotation_nonce"))?;
        if tx.nonce != expected_nonce {
            return Err(SubnetRouterError::InvalidNonce {
                expected: expected_nonce,
                provided: tx.nonce,
            });
        }

        // Verify signer matches registered active key (all fields including version and tree_height,
        // L-03) or derives directly to `tx.account` on first rotation.
        if let Some(existing) = self.accounts.get(&tx.account) {
            if existing.active_pubkey.to_bytes() != tx.signer_pubkey.to_bytes() {
                return Err(SubnetRouterError::InvalidSignature(
                    "RotateSuiteTx signer_pubkey does not match account active key".into(),
                ));
            }
        } else {
            let derived = tx.signer_pubkey.address();
            if !ct_eq_32(derived.as_bytes(), tx.account.as_bytes()) {
                return Err(SubnetRouterError::InvalidSignature(
                    "RotateSuiteTx signer_pubkey does not derive to tx.account".into(),
                ));
            }
        }

        let digest = RotateSuiteTx::canonical_signing_digest(
            tx.chain_id,
            tx.account,
            tx.old_suite,
            tx.new_suite,
            &validated_new_pk,
            tx.nonce,
        );
        verify_ots_signature(
            &tx.signer_pubkey,
            TxDomain::KeyRotate,
            self.chain_id,
            &digest,
            &tx.signature,
        )?;
        let signer_addr = tx.signer_pubkey.address();
        self.spent_leaves
            .check_unspent(signer_addr, tx.signature.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;

        // HIGH-08: Enforce dual IT-USS verification whenever current_suite == HybridWotsUss.
        let mut uss_slot_to_burn: Option<u64> = None;
        if current_suite == CryptoSuiteId::HybridWotsUss {
            let uss_sig = tx.uss_signature.as_ref().ok_or_else(|| {
                SubnetRouterError::InvalidSignature(
                    "HybridWotsUss suite rotation requires a valid single-use UssSignature".into(),
                )
            })?;
            let key = (tx.account, uss_sig.slot_id);
            if self.burned_uss_slots.contains(&key) {
                return Err(SubnetRouterError::ReplayDetected(format!(
                    "USS slot {} already burned",
                    uss_sig.slot_id
                )));
            }
            let share = self.uss_verifier_shares.get(&key).ok_or_else(|| {
                SubnetRouterError::InvalidSignature(format!(
                    "no registered UssVerifierShare for slot {}",
                    uss_sig.slot_id
                ))
            })?;
            let msg_limbs = UssMessageLimbs::pack_bytes_injective(&digest).map_err(|e| {
                SubnetRouterError::InvalidSignature(format!("USS message pack failed: {e}"))
            })?;
            share.verify(&msg_limbs, uss_sig).map_err(|e| {
                SubnetRouterError::InvalidSignature(format!("USS verification failed: {e}"))
            })?;
            uss_slot_to_burn = Some(uss_sig.slot_id);
        }

        // All cryptographic checks passed: burn OTS leaf and single-use USS verifier share.
        self.spent_leaves
            .mark_spent(signer_addr, tx.signature.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;
        if let Some(slot_id) = uss_slot_to_burn {
            let key = (tx.account, slot_id);
            let _ = self.uss_verifier_shares.remove(&key);
            self.burned_uss_slots.insert(key);
        }

        self.accounts.insert(
            tx.account,
            AccountSuiteState {
                active_suite: tx.new_suite,
                active_pubkey: validated_new_pk,
                rotation_nonce: expected_nonce,
            },
        );
        Ok(tx.new_suite)
    }

    fn validate_suite_active(&self, suite: CryptoSuiteId) -> Result<(), SubnetRouterError> {
        let desc = self
            .suites
            .get(&suite)
            .ok_or(SubnetRouterError::SuiteNotRegistered(suite))?;
        if !desc.enabled {
            return Err(SubnetRouterError::SuiteDisabled(suite));
        }
        self.policy
            .validate(desc.protocol_version, suite.as_u16())?;
        Ok(())
    }
}

// ============================================================================
// 3. Trustless Agent-to-Agent `x402` Atomic Proof-of-Delivery Micro-Escrow
// ============================================================================

/// Delivery verification predicate locking an [`AtomicDeliveryEscrow`] record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeliveryCondition {
    /// Constant-time SHA3-256 hash lock: releases iff `SHA3-256(delivered_output) == expected_hash`.
    HashLock([u8; 32]),
    /// Deterministic read-only [`VernamCustomVm`] predicate:
    /// packs `delivered_output` canonically into VM args (`arg0 = byte_len`, `arg1 = sha3_lo128`,
    /// `arg2 = sha3_hi128`, `arg3.. = little-endian u128 chunks of delivered_output`), executes
    /// `program` with zero asset capabilities, and releases iff `result.return_value == expected_reg0`.
    DeterministicVmCheck {
        program: VmProgram,
        expected_reg0: u128,
        gas_limit: u64,
    },
}

impl DeliveryCondition {
    /// Deterministic domain-separated commitment to this delivery condition (`HIGH-09`).
    pub fn commitment_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(ATOMIC_ESCROW_COND_DOMAIN);
        match self {
            Self::HashLock(expected_hash) => {
                h.update(&[1]);
                h.update(expected_hash);
            }
            Self::DeterministicVmCheck {
                program,
                expected_reg0,
                gas_limit,
            } => {
                h.update(&[2]);
                h.update(&program.program_id());
                h.update(&expected_reg0.to_le_bytes());
                h.update(&gas_limit.to_le_bytes());
            }
        }
        h.finalize()
    }
}

/// Buyer WOTS+-signed authorization required to lock funds into [`AtomicDeliveryEscrow`]
/// (`HIGH-09`, `MED-03`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedCreateEscrowAuth {
    pub chain_id: u64,
    pub buyer_pubkey: OtsPublicKey,
    pub seller: VernamAddress,
    pub asset_id: PrimitiveAssetId,
    pub amount: u64,
    pub deadline_unix: u64,
    pub condition_digest: [u8; 32],
    pub nonce: u64,
    pub buyer_sig: OtsSignature,
}

impl SignedCreateEscrowAuth {
    /// Canonical domain-separated SHA3-256 signing digest binding all escrow creation terms.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        buyer_pubkey: &OtsPublicKey,
        seller: VernamAddress,
        asset_id: &PrimitiveAssetId,
        amount: u64,
        deadline_unix: u64,
        condition_digest: &[u8; 32],
        nonce: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(ATOMIC_ESCROW_CREATE_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(&buyer_pubkey.to_bytes());
        h.update(seller.as_bytes());
        h.update(asset_id);
        h.update(&amount.to_le_bytes());
        h.update(&deadline_unix.to_le_bytes());
        h.update(condition_digest);
        h.update(&nonce.to_le_bytes());
        h.finalize()
    }

    /// Production constructor consuming a WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`MED-03`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        buyer_tree: &OtsMerkleTree,
        buyer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        seller: VernamAddress,
        asset_id: PrimitiveAssetId,
        amount: u64,
        deadline_unix: u64,
        condition: &DeliveryCondition,
        nonce: u64,
    ) -> Result<Self, SubnetRouterError> {
        let buyer_pubkey = buyer_tree.public_key();
        let condition_digest = condition.commitment_digest();
        let digest = Self::canonical_digest(
            chain_id,
            &buyer_pubkey,
            seller,
            &asset_id,
            amount,
            deadline_unix,
            &condition_digest,
            nonce,
        );
        let buyer_sig = buyer_tree.sign_with_verified_leaf(
            buyer_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            buyer_pubkey,
            seller,
            asset_id,
            amount,
            deadline_unix,
            condition_digest,
            nonce,
            buyer_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        buyer_tree: &OtsMerkleTree,
        buyer_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        seller: VernamAddress,
        asset_id: PrimitiveAssetId,
        amount: u64,
        deadline_unix: u64,
        condition: &DeliveryCondition,
        nonce: u64,
    ) -> Result<Self, SubnetRouterError> {
        let buyer_pubkey = buyer_tree.public_key();
        let condition_digest = condition.commitment_digest();
        let digest = Self::canonical_digest(
            chain_id,
            &buyer_pubkey,
            seller,
            &asset_id,
            amount,
            deadline_unix,
            &condition_digest,
            nonce,
        );
        let buyer_sig = buyer_tree.sign_leaf_raw(
            buyer_seed,
            leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            buyer_pubkey,
            seller,
            asset_id,
            amount,
            deadline_unix,
            condition_digest,
            nonce,
            buyer_sig,
        })
    }

    /// Verify chain_id, condition commitment, and buyer WOTS+ signature.
    pub fn verify(
        &self,
        expected_chain_id: u64,
        condition: &DeliveryCondition,
    ) -> Result<(VernamAddress, [u8; 32]), SubnetRouterError> {
        if self.chain_id != expected_chain_id {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "escrow auth chain_id mismatch: expected {expected_chain_id}, got {}",
                self.chain_id
            )));
        }
        let expected_cond_digest = condition.commitment_digest();
        if !ct_eq_32(&self.condition_digest, &expected_cond_digest) {
            return Err(SubnetRouterError::InvalidSignature(
                "escrow DeliveryCondition does not match buyer-signed condition_digest".into(),
            ));
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            &self.buyer_pubkey,
            self.seller,
            &self.asset_id,
            self.amount,
            self.deadline_unix,
            &self.condition_digest,
            self.nonce,
        );
        verify_ots_signature(
            &self.buyer_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.buyer_sig,
        )?;
        Ok((self.buyer_pubkey.address(), digest))
    }
}

/// Lifecycle state of a single `x402` micro-escrow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EscrowStatus {
    Locked,
    Released,
    Refunded,
}

/// Record of a locked agent-to-agent `x402` payment escrow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeliveryEscrowRecord {
    pub escrow_id: [u8; 32],
    pub buyer: VernamAddress,
    pub seller: VernamAddress,
    pub asset_id: PrimitiveAssetId,
    pub amount: u64,
    pub created_unix: u64,
    pub deadline_unix: u64,
    pub condition: DeliveryCondition,
    pub status: EscrowStatus,
    pub delivery_digest: Option<[u8; 32]>,
}

/// Receipt emitted on atomic delivery verification and payout release.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EscrowReleaseReceipt {
    pub escrow_id: [u8; 32],
    pub seller: VernamAddress,
    pub asset_id: PrimitiveAssetId,
    pub amount: u64,
    pub delivery_digest: [u8; 32],
    pub released_at_unix: u64,
}

/// Receipt emitted on expired escrow auto-refund to the buyer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EscrowRefundReceipt {
    pub escrow_id: [u8; 32],
    pub buyer: VernamAddress,
    pub asset_id: PrimitiveAssetId,
    pub amount: u64,
    pub refunded_at_unix: u64,
}

/// Trustless agent-to-agent `x402` payment escrow ledger with WOTS+ buyer auth, monotonic L1
/// clock, zero-truncation VM delivery checks, and exact supply conservation (`HIGH-09`).
#[derive(Debug, Clone)]
pub struct AtomicDeliveryEscrow {
    chain_id: u64,
    balances: BTreeMap<(VernamAddress, PrimitiveAssetId), u64>,
    total_deposited_by_asset: BTreeMap<PrimitiveAssetId, u64>,
    escrows: BTreeMap<[u8; 32], DeliveryEscrowRecord>,
    spent_leaves: SpentLeafRegistry,
    last_l1_time_secs: u64,
    next_seq: u64,
}

impl Default for AtomicDeliveryEscrow {
    fn default() -> Self {
        Self::new(1)
    }
}

impl AtomicDeliveryEscrow {
    pub fn new(chain_id: u64) -> Self {
        Self {
            chain_id,
            balances: BTreeMap::new(),
            total_deposited_by_asset: BTreeMap::new(),
            escrows: BTreeMap::new(),
            spent_leaves: SpentLeafRegistry::default(),
            last_l1_time_secs: 0,
            next_seq: 0,
        }
    }

    /// Credit `amount` of `asset_id` into `account`'s escrow-ledger balance.
    pub fn deposit(
        &mut self,
        account: VernamAddress,
        asset_id: PrimitiveAssetId,
        amount: u64,
    ) -> Result<u64, SubnetRouterError> {
        if amount == 0 {
            return Err(SubnetRouterError::InvalidArgument(
                "deposit amount must be > 0".into(),
            ));
        }
        let new_total = self
            .total_deposited_by_asset
            .get(&asset_id)
            .copied()
            .unwrap_or(0)
            .checked_add(amount)
            .ok_or(SubnetRouterError::ArithmeticOverflow("escrow_total_deposited"))?;
        let cur = self.balances.get(&(account, asset_id)).copied().unwrap_or(0);
        let new_bal = cur
            .checked_add(amount)
            .ok_or(SubnetRouterError::ArithmeticOverflow("escrow_account_balance"))?;
        self.total_deposited_by_asset.insert(asset_id, new_total);
        self.balances.insert((account, asset_id), new_bal);
        Ok(new_bal)
    }

    #[inline]
    pub fn balance_of(&self, account: VernamAddress, asset_id: PrimitiveAssetId) -> u64 {
        self.balances.get(&(account, asset_id)).copied().unwrap_or(0)
    }

    #[inline]
    pub fn get_escrow(&self, escrow_id: &[u8; 32]) -> Option<&DeliveryEscrowRecord> {
        self.escrows.get(escrow_id)
    }

    /// Lock `amount` of `asset_id` from the WOTS+-authenticated `buyer` into an atomic `x402`
    /// escrow payable to `seller` upon verified delivery before `deadline_unix`, or
    /// auto-refundable to `buyer` afterward (`HIGH-09`).
    pub fn create_escrow(
        &mut self,
        auth: &SignedCreateEscrowAuth,
        condition: DeliveryCondition,
        now_secs: u64,
    ) -> Result<[u8; 32], SubnetRouterError> {
        if now_secs < self.last_l1_time_secs {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "L1 clock regression on create_escrow: now_secs {now_secs} < {}",
                self.last_l1_time_secs
            )));
        }
        let (buyer, auth_digest) = auth.verify(self.chain_id, &condition)?;
        let seller = auth.seller;
        let asset_id = auth.asset_id;
        let amount = auth.amount;
        let deadline_unix = auth.deadline_unix;

        if amount == 0 {
            return Err(SubnetRouterError::InvalidArgument(
                "escrow amount must be > 0".into(),
            ));
        }
        if deadline_unix <= now_secs {
            return Err(SubnetRouterError::InvalidArgument(
                "escrow deadline_unix must be strictly greater than now_secs".into(),
            ));
        }
        if let DeliveryCondition::DeterministicVmCheck { gas_limit, .. } = &condition
            && (*gas_limit == 0 || *gas_limit > MAX_VM_GAS_LIMIT)
        {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "escrow VM gas_limit must be in 1..={MAX_VM_GAS_LIMIT}"
            )));
        }

        self.spent_leaves
            .check_unspent(buyer, auth.buyer_sig.leaf_index, auth_digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;

        let avail = self.balance_of(buyer, asset_id);
        if avail < amount {
            return Err(SubnetRouterError::InsufficientBalance {
                available: avail,
                requested: amount,
            });
        }

        let seq = self.next_seq;
        let next_seq = seq
            .checked_add(1)
            .ok_or(SubnetRouterError::ArithmeticOverflow("escrow_seq"))?;

        let mut h = Sha3_256::new();
        h.update(ATOMIC_ESCROW_ID_DOMAIN);
        h.update(&seq.to_le_bytes());
        h.update(buyer.as_bytes());
        h.update(seller.as_bytes());
        h.update(&asset_id);
        h.update(&amount.to_le_bytes());
        h.update(&deadline_unix.to_le_bytes());
        let escrow_id = h.finalize();

        // Burn buyer's OTS leaf and debit buyer atomically into escrow.
        self.spent_leaves
            .mark_spent(buyer, auth.buyer_sig.leaf_index, auth_digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;
        self.balances.insert((buyer, asset_id), avail - amount);
        self.next_seq = next_seq;
        self.last_l1_time_secs = now_secs;
        self.escrows.insert(
            escrow_id,
            DeliveryEscrowRecord {
                escrow_id,
                buyer,
                seller,
                asset_id,
                amount,
                created_unix: now_secs,
                deadline_unix,
                condition,
                status: EscrowStatus::Locked,
                delivery_digest: None,
            },
        );
        Ok(escrow_id)
    }

    /// Verify `delivered_output` against the escrow's [`DeliveryCondition`] and atomically
    /// release locked funds to `seller` if valid and `now_secs <= deadline_unix` (`HIGH-09`).
    pub fn deliver_and_release(
        &mut self,
        escrow_id: [u8; 32],
        delivered_output: &[u8],
        now_secs: u64,
    ) -> Result<EscrowReleaseReceipt, SubnetRouterError> {
        if now_secs < self.last_l1_time_secs {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "L1 clock regression on deliver_and_release: now_secs {now_secs} < {}",
                self.last_l1_time_secs
            )));
        }
        if delivered_output.len() > MAX_ESCROW_DELIVERY_BYTES {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "delivered output {} bytes exceeds max {MAX_ESCROW_DELIVERY_BYTES}",
                delivered_output.len()
            )));
        }
        let rec = self
            .escrows
            .get(&escrow_id)
            .ok_or(SubnetRouterError::EscrowNotFound(escrow_id))?;
        if rec.status != EscrowStatus::Locked {
            return Err(SubnetRouterError::EscrowAlreadySettled(escrow_id));
        }
        if now_secs > rec.deadline_unix {
            return Err(SubnetRouterError::EscrowExpired {
                now_secs,
                deadline_unix: rec.deadline_unix,
            });
        }

        let delivery_digest = sha3_256(delivered_output);
        match &rec.condition {
            DeliveryCondition::HashLock(expected_hash) => {
                if !ct_eq_32(&delivery_digest, expected_hash) {
                    return Err(SubnetRouterError::DeliveryHashMismatch);
                }
            }
            DeliveryCondition::DeterministicVmCheck {
                program,
                expected_reg0,
                gas_limit,
            } => {
                // HIGH-09: Reject payloads > 464 bytes to prevent silent truncation in VM args.
                if delivered_output.len() > MAX_VM_ESCROW_DELIVERY_BYTES {
                    return Err(SubnetRouterError::InvalidArgument(format!(
                        "DeterministicVmCheck payload {} bytes exceeds strict non-truncating limit {MAX_VM_ESCROW_DELIVERY_BYTES}",
                        delivered_output.len()
                    )));
                }
                let args = pack_delivery_vm_args(delivered_output, &delivery_digest);
                let mut sender_bytes = [0u8; 16];
                sender_bytes.copy_from_slice(&rec.seller.as_bytes()[0..16]);
                let ctx = VmExecutionContext {
                    sender_id: u128::from_le_bytes(sender_bytes),
                    timestamp_secs: now_secs,
                    block_height: 0,
                    gas_limit: *gas_limit,
                    args,
                    capabilities: vec![], // Pure read-only verification; zero spending authority.
                };
                let mut kv = VmKvStore::new();
                let res = VernamCustomVm::execute(program, &ctx, &mut kv)?;
                if res.return_value != *expected_reg0 {
                    return Err(SubnetRouterError::DeliveryVmPredicateFailed {
                        expected_reg0: *expected_reg0,
                        actual_reg0: res.return_value,
                    });
                }
            }
        }

        // Release funds atomically to seller.
        let seller = rec.seller;
        let asset_id = rec.asset_id;
        let amount = rec.amount;
        let seller_cur = self.balance_of(seller, asset_id);
        let seller_new = seller_cur
            .checked_add(amount)
            .ok_or(SubnetRouterError::ArithmeticOverflow("escrow_release_credit"))?;

        if let Some(mut_rec) = self.escrows.get_mut(&escrow_id) {
            mut_rec.status = EscrowStatus::Released;
            mut_rec.delivery_digest = Some(delivery_digest);
        }
        self.balances.insert((seller, asset_id), seller_new);
        self.last_l1_time_secs = now_secs;

        Ok(EscrowReleaseReceipt {
            escrow_id,
            seller,
            asset_id,
            amount,
            delivery_digest,
            released_at_unix: now_secs,
        })
    }

    /// Auto-refund an undelivered escrow back to `buyer` strictly after `deadline_unix` (`HIGH-09`).
    pub fn refund_expired(
        &mut self,
        escrow_id: [u8; 32],
        now_secs: u64,
    ) -> Result<EscrowRefundReceipt, SubnetRouterError> {
        if now_secs < self.last_l1_time_secs {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "L1 clock regression on refund_expired: now_secs {now_secs} < {}",
                self.last_l1_time_secs
            )));
        }
        let rec = self
            .escrows
            .get(&escrow_id)
            .ok_or(SubnetRouterError::EscrowNotFound(escrow_id))?;
        if rec.status != EscrowStatus::Locked {
            return Err(SubnetRouterError::EscrowAlreadySettled(escrow_id));
        }
        if now_secs <= rec.deadline_unix {
            return Err(SubnetRouterError::EscrowNotExpired {
                now_secs,
                deadline_unix: rec.deadline_unix,
            });
        }

        let buyer = rec.buyer;
        let asset_id = rec.asset_id;
        let amount = rec.amount;
        let buyer_cur = self.balance_of(buyer, asset_id);
        let buyer_new = buyer_cur
            .checked_add(amount)
            .ok_or(SubnetRouterError::ArithmeticOverflow("escrow_refund_credit"))?;

        if let Some(mut_rec) = self.escrows.get_mut(&escrow_id) {
            mut_rec.status = EscrowStatus::Refunded;
        }
        self.balances.insert((buyer, asset_id), buyer_new);
        self.last_l1_time_secs = now_secs;

        Ok(EscrowRefundReceipt {
            escrow_id,
            buyer,
            asset_id,
            amount,
            refunded_at_unix: now_secs,
        })
    }

    /// Verify exact global supply conservation for `asset_id`:
    /// `sum(account_balances) + sum(locked_escrows) == total_deposited`.
    pub fn verify_conservation(&self, asset_id: PrimitiveAssetId) -> Result<(), SubnetRouterError> {
        let expected = self
            .total_deposited_by_asset
            .get(&asset_id)
            .copied()
            .unwrap_or(0);
        let mut sum: u128 = 0;
        for (&(_, aid), &bal) in &self.balances {
            if aid == asset_id {
                sum += u128::from(bal);
            }
        }
        for rec in self.escrows.values() {
            if rec.asset_id == asset_id && rec.status == EscrowStatus::Locked {
                sum += u128::from(rec.amount);
            }
        }
        if sum != u128::from(expected) {
            return Err(SubnetRouterError::ConservationViolation(
                "atomic_delivery_escrow",
            ));
        }
        Ok(())
    }
}

/// Canonically pack `delivered_output` into deterministic VM input args:
/// - `arg[0]`: `delivered_output.len() as u128`
/// - `arg[1]`: `u128::from_le_bytes(digest[0..16])`
/// - `arg[2]`: `u128::from_le_bytes(digest[16..32])`
/// - `arg[3..MAX_VM_ARGS]`: sequential little-endian 16-byte chunks of `delivered_output`
///   (zero-padded on any trailing partial chunk).
pub fn pack_delivery_vm_args(delivered_output: &[u8], digest: &[u8; 32]) -> Vec<u128> {
    let mut lo = [0u8; 16];
    let mut hi = [0u8; 16];
    lo.copy_from_slice(&digest[0..16]);
    hi.copy_from_slice(&digest[16..32]);

    let max_chunks = MAX_VM_ARGS.saturating_sub(3);
    let chunk_count = delivered_output.len().div_ceil(16).min(max_chunks);
    let mut args = Vec::with_capacity(3 + chunk_count);
    args.push(delivered_output.len() as u128);
    args.push(u128::from_le_bytes(lo));
    args.push(u128::from_le_bytes(hi));

    for chunk in delivered_output.chunks(16).take(max_chunks) {
        let mut buf = [0u8; 16];
        buf[..chunk.len()].copy_from_slice(chunk);
        args.push(u128::from_le_bytes(buf));
    }
    args
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_rs::hyperscale_das::{
        CheckpointSeq, EmissionEpoch, FractalSupplyVectorV3, HYPERSCALE_BUCKETS,
    };
    use vernam_rs::ots_sig::MIN_TREE_HEIGHT;
    use crate::sovereign_vm::compile_vernam_script;
    use vernam_rs::uss_it::{UssParams, UssSigningSlot};
    use vernam_primitives::multi_asset_turnstile::NATIVE_VRNM_ASSET_ID;

    fn make_keypair(seed_byte: u8) -> (OtsSecretSeed, OtsMerkleTree, VernamAddress) {
        let seed = OtsSecretSeed::from_master_seed(&[seed_byte; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), MIN_TREE_HEIGHT)
            .expect("ots tree");
        let addr = tree.address();
        (seed, tree, addr)
    }

    fn make_checkpoint(seq: u64, ts: u64) -> GlobalCheckpointRoot {
        GlobalCheckpointRoot {
            checkpoint_seq: CheckpointSeq(seq),
            timestamp_secs: ts,
            emission_epoch: EmissionEpoch(0),
            global_root: [0x5Au8; 32],
            global_supply: FractalSupplyVectorV3::zero(),
            frozen_shard_bitmap: [0u64; HYPERSCALE_BUCKETS],
            cumulative_freeze_paused_secs: 0,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_packet_init_helper(
        tree: &OtsMerkleTree,
        seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        src: u32,
        dst: u32,
        asset: PrimitiveAssetId,
        amount: u64,
        recipient: VernamAddress,
        seq: u64,
        payload: &[u8],
    ) -> SignedPacketInitAuth {
        let leaf = compute_packet_merkle_leaf(chain_id, src, dst, &asset, amount, recipient, seq, payload);
        SignedPacketInitAuth::sign(
            tree,
            seed,
            leaf_index,
            chain_id,
            src,
            dst,
            &asset,
            amount,
            recipient,
            seq,
            payload,
            leaf,
            ExitMerkleProof::single_leaf(),
        )
        .unwrap()
    }

    #[test]
    fn test_subnet_packet_router_atomic_transfer_maturity_and_replay_rejection() {
        let ckpt = make_checkpoint(1, 1_000);
        let mut router = SubnetPacketRouter::new(1, ckpt);
        let (auth1_seed, auth1_tree, auth1) = make_keypair(0x40);
        let (_, _, auth2) = make_keypair(0x49);
        let (_, _, recipient) = make_keypair(0x41);

        // Register subnets 1 and 2 with T_maturity = 64 seconds.
        router
            .register_subnet_turnstile(1, NATIVE_VRNM_ASSET_ID, auth1, 64, 1_024)
            .unwrap();
        router
            .register_subnet_turnstile(2, NATIVE_VRNM_ASSET_ID, auth2, 64, 1_024)
            .unwrap();

        router
            .deposit_to_subnet(1, NATIVE_VRNM_ASSET_ID, 10_000)
            .unwrap();
        router
            .deposit_to_subnet(2, NATIVE_VRNM_ASSET_ID, 2_000)
            .unwrap();

        // Overdraw above gross deposited MUST be blocked immediately.
        let over_auth = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            0,
            1,
            1,
            2,
            NATIVE_VRNM_ASSET_ID,
            10_001,
            recipient,
            0,
            b"too-big",
        );
        assert!(matches!(
            router.initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                10_001,
                recipient,
                0,
                b"too-big".to_vec(),
                1_000,
                &over_auth,
            ),
            Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::TurnstileOverdraw
            ))
        ));

        // Initiate valid atomic cross-subnet packet of 3,500 VRNM.
        let init_auth = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            1,
            1,
            1,
            2,
            NATIVE_VRNM_ASSET_ID,
            3_500,
            recipient,
            7,
            b"xsubnet-msg-v1",
        );
        let pkt = router
            .initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                3_500,
                recipient,
                7,
                b"xsubnet-msg-v1".to_vec(),
                1_000,
                &init_auth,
            )
            .expect("initiate packet");

        // Premature finalization at t=1_064 (== ready_at_secs) MUST fail (LOW-9 strict >)!
        let boundary_ckpt = make_checkpoint(2, 1_064);
        router.update_checkpoint(boundary_ckpt).unwrap();
        assert!(matches!(
            router.finalize_and_route_packet(pkt.packet_id, 1_064, &boundary_ckpt),
            Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature {
                    now_secs: 1_064,
                    ready_at_secs: 1_064
                }
            ))
        ));

        // Strictly mature finalization at t=1_065 (> 1_064) with verified post-maturity checkpoint succeeds!
        let mature_ckpt = make_checkpoint(3, 1_065);
        router.update_checkpoint(mature_ckpt).unwrap();
        let rcpt = router
            .finalize_and_route_packet(pkt.packet_id, 1_065, &mature_ckpt)
            .expect("atomic route succeeds");
        assert_eq!(rcpt.source_escrow_after, 6_500);
        assert_eq!(rcpt.dest_escrow_after, 5_500);
        assert_eq!(router.escrowed_balance(1, NATIVE_VRNM_ASSET_ID), Some(6_500));
        assert_eq!(router.escrowed_balance(2, NATIVE_VRNM_ASSET_ID), Some(5_500));
        assert_eq!(router.delivered_to_subnet(2).len(), 1);
        assert!(router.verify_all_turnstile_invariants());

        // Replay of the exact same packet_id MUST fail.
        assert!(matches!(
            router.finalize_and_route_packet(pkt.packet_id, 1_070, &mature_ckpt),
            Err(SubnetRouterError::PacketAlreadyDelivered(_))
        ));

        // Replay of the same nullifier sequence slot (7) with a new payload MUST also fail!
        let replay_auth = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            2,
            1,
            1,
            2,
            NATIVE_VRNM_ASSET_ID,
            100,
            recipient,
            7,
            b"replayed-seq",
        );
        assert!(matches!(
            router.initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                100,
                recipient,
                7,
                b"replayed-seq".to_vec(),
                1_100,
                &replay_auth,
            ),
            Err(SubnetRouterError::NullifierReplayed(7))
        ));
    }

    #[test]
    fn test_subnet_packet_router_isolated_freeze_blocks_compromised_source_not_healthy_subnets() {
        let ckpt = make_checkpoint(1, 2_000);
        let mut router = SubnetPacketRouter::new(1, ckpt);
        let (auth1_seed, auth1_tree, auth1) = make_keypair(0x43);
        let (auth2_seed, auth2_tree, auth2) = make_keypair(0x44);
        let (_, _, auth3) = make_keypair(0x45);
        let (_, _, recipient) = make_keypair(0x42);

        for (sid, auth) in [(1u32, auth1), (2, auth2), (3, auth3)] {
            router
                .register_subnet_turnstile(sid, NATIVE_VRNM_ASSET_ID, auth, 10, 512)
                .unwrap();
            router
                .deposit_to_subnet(sid, NATIVE_VRNM_ASSET_ID, 5_000)
                .unwrap();
        }

        // Subnet 1 initiates a packet before fraud is discovered.
        let bad_auth = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            0,
            1,
            1,
            2,
            NATIVE_VRNM_ASSET_ID,
            1_000,
            recipient,
            1,
            b"from-compromised",
        );
        let bad_pkt = router
            .initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                1_000,
                recipient,
                1,
                b"from-compromised".to_vec(),
                2_000,
                &bad_auth,
            )
            .unwrap();

        // Freeze subnet 1 ONLY (isolated blast-radius containment).
        router.freeze_subnet(1).unwrap();
        let mut frozen_ckpt = make_checkpoint(2, 2_060);
        frozen_ckpt.mark_shard_frozen(1).unwrap();
        router.update_checkpoint(frozen_ckpt).unwrap();

        // Pending packet from frozen subnet 1 CANNOT be injected into healthy subnet 2!
        assert!(matches!(
            router.finalize_and_route_packet(bad_pkt.packet_id, 2_060, &frozen_ckpt),
            Err(SubnetRouterError::SubnetFrozenInCheckpoint(1))
        ));

        // New packets from frozen subnet 1 are also rejected.
        let blocked_auth = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            1,
            1,
            1,
            2,
            NATIVE_VRNM_ASSET_ID,
            500,
            recipient,
            2,
            b"blocked",
        );
        assert!(matches!(
            router.initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                500,
                recipient,
                2,
                b"blocked".to_vec(),
                2_060,
                &blocked_auth,
            ),
            Err(SubnetRouterError::SubnetFrozenInCheckpoint(1))
        ));

        // Meanwhile healthy subnets 2 -> 3 continue routing atomically with zero interruption!
        let good_auth = sign_packet_init_helper(
            &auth2_tree,
            &auth2_seed,
            0,
            1,
            2,
            3,
            NATIVE_VRNM_ASSET_ID,
            1_250,
            recipient,
            1,
            b"healthy-flow",
        );
        let good_pkt = router
            .initiate_packet(
                2,
                3,
                NATIVE_VRNM_ASSET_ID,
                1_250,
                recipient,
                1,
                b"healthy-flow".to_vec(),
                2_060,
                &good_auth,
            )
            .expect("healthy subnet 2 unaffected");
        let mut ckpt3 = make_checkpoint(3, 2_071);
        ckpt3.mark_shard_frozen(1).unwrap();
        router.update_checkpoint(ckpt3).unwrap();
        let rcpt = router
            .finalize_and_route_packet(good_pkt.packet_id, 2_071, &ckpt3)
            .expect("healthy route 2 -> 3 succeeds");
        assert_eq!(rcpt.source_escrow_after, 3_750);
        assert_eq!(rcpt.dest_escrow_after, 6_250);
        assert!(router.verify_all_turnstile_invariants());
    }

    #[test]
    fn test_crypto_suite_registry_upgrade_and_strict_downgrade_rejection() {
        let chain_id = 1u64;
        let mut reg = CryptoSuiteRegistry::new(chain_id);

        let (seed_v1, tree_v1, addr_v1) = make_keypair(0x61);
        let (seed_v2, tree_v2, _) = make_keypair(0x62);

        // Register account initially on baseline WotsSha3_256 (rank 1) with owner WOTS+ auth (H-14).
        let reg_v1 = SignedAccountRegistration::sign(
            &tree_v1,
            &seed_v1,
            10,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
        )
        .unwrap();
        reg.register_account(&reg_v1).unwrap();
        assert_eq!(reg.active_suite(addr_v1), CryptoSuiteId::WotsSha3_256);

        // Pre-enroll initial IT-USS verifier share with owner WOTS+ auth BEFORE upgrading to HybridWotsUss!
        let uss_params = UssParams::new(4, 1).unwrap();
        let uss_slot = UssSigningSlot::generate(1, uss_params).unwrap();
        let verifier_share = uss_slot.derive_verifier_share(0).unwrap();
        let reg_uss = SignedUssShareRegistration::sign(
            &tree_v1,
            &seed_v1,
            11,
            chain_id,
            addr_v1,
            verifier_share,
            None,
        )
        .unwrap();
        reg.register_uss_verifier_share(&reg_uss).unwrap();

        // Upgrade WotsSha3_256 (rank 1) -> HybridWotsUss (rank 2) with WOTS+ auth.
        let upgrade_tx = RotateSuiteTx::sign(
            &tree_v1,
            &seed_v1,
            0,
            chain_id,
            addr_v1,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_v2.public_key(),
            1,
            None,
        )
        .expect("sign upgrade");
        let active = reg.apply_rotate_suite(&upgrade_tx).expect("upgrade succeeds");
        assert_eq!(active, CryptoSuiteId::HybridWotsUss);
        assert_eq!(reg.active_suite(addr_v1), CryptoSuiteId::HybridWotsUss);
        assert_eq!(reg.rotation_nonce(addr_v1), 1);

        // Replay of upgrade_tx MUST fail.
        assert!(reg.apply_rotate_suite(&upgrade_tx).is_err());

        // Attempt silent downgrade HybridWotsUss (rank 2) -> WotsSha3_256 (rank 1) MUST FAIL!
        let downgrade_tx = RotateSuiteTx::sign(
            &tree_v2,
            &seed_v2,
            0,
            chain_id,
            addr_v1,
            CryptoSuiteId::HybridWotsUss,
            CryptoSuiteId::WotsSha3_256,
            tree_v1.public_key(),
            2,
            None,
        )
        .expect("sign downgrade attempt");
        assert!(matches!(
            reg.apply_rotate_suite(&downgrade_tx),
            Err(SubnetRouterError::CryptoSuite(
                CryptoSuiteError::SuiteDowngrade {
                    active: CryptoSuiteId::HybridWotsUss,
                    requested: CryptoSuiteId::WotsSha3_256,
                }
            ))
        ));
        assert_eq!(reg.active_suite(addr_v1), CryptoSuiteId::HybridWotsUss);

        // Same-rank key rotation under HybridWotsUss (rank 2 -> rank 2) MUST require valid USS
        // signature AND succeed when both WOTS+ and USS verify (HIGH-08)!
        let (_, tree_v3, _) = make_keypair(0x63);

        let digest_same = RotateSuiteTx::canonical_signing_digest(
            chain_id,
            addr_v1,
            CryptoSuiteId::HybridWotsUss,
            CryptoSuiteId::HybridWotsUss,
            &tree_v3.public_key(),
            2,
        );
        // Without USS signature -> MUST FAIL!
        let no_uss_tx = RotateSuiteTx::sign(
            &tree_v2,
            &seed_v2,
            1,
            chain_id,
            addr_v1,
            CryptoSuiteId::HybridWotsUss,
            CryptoSuiteId::HybridWotsUss,
            tree_v3.public_key(),
            2,
            None,
        )
        .unwrap();
        assert!(matches!(
            reg.apply_rotate_suite(&no_uss_tx),
            Err(SubnetRouterError::InvalidSignature(_))
        ));

        // With valid USS signature + explicit account in RotateSuiteTx::sign -> SUCCEEDS!
        let uss_limbs = UssMessageLimbs::pack_bytes_injective(&digest_same).unwrap();
        let uss_sig = uss_slot.sign_and_consume(&uss_limbs);
        let same_rank_tx = RotateSuiteTx::sign(
            &tree_v2,
            &seed_v2,
            1,
            chain_id,
            addr_v1,
            CryptoSuiteId::HybridWotsUss,
            CryptoSuiteId::HybridWotsUss,
            tree_v3.public_key(),
            2,
            Some(uss_sig),
        )
        .unwrap();
        assert_eq!(
            reg.apply_rotate_suite(&same_rank_tx)
                .expect("same-rank hybrid dual rotate"),
            CryptoSuiteId::HybridWotsUss
        );
        assert_eq!(reg.rotation_nonce(addr_v1), 2);
    }

    #[test]
    fn test_atomic_delivery_escrow_hash_lock_release_and_timeout_refund() {
        let mut ledger = AtomicDeliveryEscrow::new(1);
        let (buyer_seed, buyer_tree, buyer) = make_keypair(0x71);
        let (_, _, seller) = make_keypair(0x72);
        let asset = NATIVE_VRNM_ASSET_ID;

        ledger.deposit(buyer, asset, 10_000).unwrap();

        let expected_output = b"verified-inference-artifact-payload-v1";
        let expected_hash = sha3_256(expected_output);

        // Escrow 1: HashLock happy path with buyer WOTS+ auth.
        let cond1 = DeliveryCondition::HashLock(expected_hash);
        let auth1 = SignedCreateEscrowAuth::sign(
            &buyer_tree,
            &buyer_seed,
            0,
            1,
            seller,
            asset,
            4_000,
            1_500,
            &cond1,
            1,
        )
        .unwrap();
        let esc1 = ledger.create_escrow(&auth1, cond1, 1_000).unwrap();
        assert_eq!(ledger.balance_of(buyer, asset), 6_000);
        ledger.verify_conservation(asset).unwrap();

        // Wrong output MUST fail and keep funds locked.
        assert_eq!(
            ledger.deliver_and_release(esc1, b"forged-output", 1_100),
            Err(SubnetRouterError::DeliveryHashMismatch)
        );
        assert_eq!(ledger.balance_of(seller, asset), 0);

        // Early refund before deadline MUST fail.
        assert!(matches!(
            ledger.refund_expired(esc1, 1_500),
            Err(SubnetRouterError::EscrowNotExpired { .. })
        ));

        // Exact output releases atomically to seller!
        let rcpt = ledger
            .deliver_and_release(esc1, expected_output, 1_200)
            .expect("hash lock release");
        assert_eq!(rcpt.amount, 4_000);
        assert_eq!(rcpt.delivery_digest, expected_hash);
        assert_eq!(ledger.balance_of(seller, asset), 4_000);
        ledger.verify_conservation(asset).unwrap();

        // Double release or refund after settlement MUST fail.
        assert!(matches!(
            ledger.deliver_and_release(esc1, expected_output, 1_250),
            Err(SubnetRouterError::EscrowAlreadySettled(_))
        ));
        assert!(matches!(
            ledger.refund_expired(esc1, 2_000),
            Err(SubnetRouterError::EscrowAlreadySettled(_))
        ));

        // Escrow 2: Timeout auto-refund when seller fails to deliver before deadline.
        let cond2 = DeliveryCondition::HashLock([0xBBu8; 32]);
        let auth2 = SignedCreateEscrowAuth::sign(
            &buyer_tree,
            &buyer_seed,
            1,
            1,
            seller,
            asset,
            2_500,
            2_300,
            &cond2,
            2,
        )
        .unwrap();
        let esc2 = ledger.create_escrow(&auth2, cond2, 2_000).unwrap();
        assert_eq!(ledger.balance_of(buyer, asset), 3_500);

        // Late delivery at t=2_301 MUST be rejected.
        assert!(matches!(
            ledger.deliver_and_release(esc2, b"too-late", 2_301),
            Err(SubnetRouterError::EscrowExpired { .. })
        ));

        // Auto-refund after deadline returns 100% of locked amount to buyer.
        let refund = ledger.refund_expired(esc2, 2_301).expect("timeout refund");
        assert_eq!(refund.amount, 2_500);
        assert_eq!(ledger.balance_of(buyer, asset), 6_000);
        ledger.verify_conservation(asset).unwrap();
    }

    #[test]
    fn test_atomic_delivery_escrow_deterministic_vm_check_predicate() {
        let mut ledger = AtomicDeliveryEscrow::new(1);
        let (buyer_seed, buyer_tree, buyer) = make_keypair(0x81);
        let (_, _, seller) = make_keypair(0x82);
        let asset = [0x33u8; 32];

        ledger.deposit(buyer, asset, 5_000).unwrap();

        let verifier = compile_vernam_script(
            r#"
            LOAD_ARG r1, 0           // payload byte length
            LOAD_CONST r2, 32
            CMP_EQ r3, r1, r2
            ASSERT r3

            LOAD_ARG r4, 3           // quality_score
            LOAD_CONST r5, 95
            CMP_GE r6, r4, r5
            ASSERT r6

            LOAD_ARG r7, 4           // proof_factor
            FIELD_MUL r8, r4, r7
            LOAD_CONST r9, 9600
            CMP_EQ r10, r8, r9
            ASSERT r10

            LOAD_CONST r0, 1
            HALT
        "#,
        )
        .expect("compile verifier");

        let cond = DeliveryCondition::DeterministicVmCheck {
            program: verifier,
            expected_reg0: 1,
            gas_limit: 500,
        };
        let auth = SignedCreateEscrowAuth::sign(
            &buyer_tree,
            &buyer_seed,
            0,
            1,
            seller,
            asset,
            3_000,
            5_600,
            &cond,
            1,
        )
        .unwrap();
        let esc = ledger.create_escrow(&auth, cond, 5_000).unwrap();

        // Bad delivery (quality_score = 90 < 95) MUST fail VM assertion and NOT release funds.
        let mut bad_payload = Vec::with_capacity(32);
        bad_payload.extend_from_slice(&90u128.to_le_bytes());
        bad_payload.extend_from_slice(&100u128.to_le_bytes());
        assert!(matches!(
            ledger.deliver_and_release(esc, &bad_payload, 5_100),
            Err(SubnetRouterError::VmExecution(VmError::AssertionFailed { .. }))
        ));
        assert_eq!(ledger.balance_of(seller, asset), 0);

        // Valid delivery (quality_score = 96, proof_factor = 100 -> 96 * 100 = 9600) releases!
        let mut good_payload = Vec::with_capacity(32);
        good_payload.extend_from_slice(&96u128.to_le_bytes());
        good_payload.extend_from_slice(&100u128.to_le_bytes());
        let rcpt = ledger
            .deliver_and_release(esc, &good_payload, 5_200)
            .expect("VM-verified delivery releases atomically");
        assert_eq!(rcpt.amount, 3_000);
        assert_eq!(ledger.balance_of(seller, asset), 3_000);
        assert_eq!(ledger.balance_of(buyer, asset), 2_000);
        ledger.verify_conservation(asset).unwrap();
    }

    #[test]
    fn test_crypto_suite_registry_disabled_suite_bad_nonce_and_forged_signer_rejected() {
        let chain_id = 1u64;
        let mut reg = CryptoSuiteRegistry::new(chain_id);
        let (seed_a, tree_a, addr_a) = make_keypair(0x91);
        let (seed_attacker, tree_attacker, _) = make_keypair(0x92);
        let (_, tree_new, _) = make_keypair(0x93);

        let reg_a = SignedAccountRegistration::sign(
            &tree_a,
            &seed_a,
            10,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
        )
        .unwrap();
        reg.register_account(&reg_a).unwrap();

        // Wrong nonce (nonce=2 instead of 1) MUST be rejected.
        let bad_nonce = RotateSuiteTx::sign(
            &tree_a,
            &seed_a,
            0,
            chain_id,
            addr_a,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_new.public_key(),
            2,
            None,
        )
        .unwrap();
        assert!(matches!(
            reg.apply_rotate_suite(&bad_nonce),
            Err(SubnetRouterError::InvalidNonce {
                expected: 1,
                provided: 2
            })
        ));

        // Attacker signing a rotation claiming account = addr_a MUST be rejected.
        let forged = RotateSuiteTx::sign(
            &tree_attacker,
            &seed_attacker,
            0,
            chain_id,
            addr_a,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_new.public_key(),
            1,
            None,
        )
        .unwrap();
        assert!(matches!(
            reg.apply_rotate_suite(&forged),
            Err(SubnetRouterError::InvalidSignature(_))
        ));

        // Disabling HybridWotsUss live blocks rotations into it until re-enabled.
        reg.set_suite_enabled(CryptoSuiteId::HybridWotsUss, false)
            .unwrap();
        let blocked = RotateSuiteTx::sign(
            &tree_a,
            &seed_a,
            1,
            chain_id,
            addr_a,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_new.public_key(),
            1,
            None,
        )
        .unwrap();
        assert!(matches!(
            reg.apply_rotate_suite(&blocked),
            Err(SubnetRouterError::SuiteDisabled(
                CryptoSuiteId::HybridWotsUss
            ))
        ));

        // Re-enabling and enforcing strict_hybrid_v6 allows the upgrade cleanly.
        reg.set_suite_enabled(CryptoSuiteId::HybridWotsUss, true)
            .unwrap();
        reg.set_policy(CryptoSuitePolicy::strict_hybrid_v6());
        assert_eq!(
            reg.apply_rotate_suite(&blocked).expect("upgrade succeeds"),
            CryptoSuiteId::HybridWotsUss
        );
    }

    #[test]
    fn test_atomic_delivery_escrow_vm_wrong_return_gas_exhaustion_and_insufficient_balance() {
        let mut ledger = AtomicDeliveryEscrow::new(1);
        let (buyer_seed, buyer_tree, buyer) = make_keypair(0x9A);
        let (_, _, seller) = make_keypair(0x9B);
        let asset = NATIVE_VRNM_ASSET_ID;

        ledger.deposit(buyer, asset, 1_000).unwrap();

        // Insufficient buyer balance MUST fail cleanly.
        let cond_over = DeliveryCondition::HashLock([1u8; 32]);
        let auth_over = SignedCreateEscrowAuth::sign(
            &buyer_tree,
            &buyer_seed,
            0,
            1,
            seller,
            asset,
            1_001,
            200,
            &cond_over,
            1,
        )
        .unwrap();
        assert!(matches!(
            ledger.create_escrow(&auth_over, cond_over, 100),
            Err(SubnetRouterError::InsufficientBalance {
                available: 1_000,
                requested: 1_001
            })
        ));

        // Verifier returning r0 = 0 instead of expected_reg0 = 42 MUST reject release.
        let wrong_ret_prog = compile_vernam_script("LOAD_CONST r0, 0\nHALT").unwrap();
        let cond1 = DeliveryCondition::DeterministicVmCheck {
            program: wrong_ret_prog,
            expected_reg0: 42,
            gas_limit: 100,
        };
        let auth1 = SignedCreateEscrowAuth::sign(
            &buyer_tree,
            &buyer_seed,
            1,
            1,
            seller,
            asset,
            400,
            500,
            &cond1,
            2,
        )
        .unwrap();
        let esc1 = ledger.create_escrow(&auth1, cond1, 100).unwrap();
        assert_eq!(
            ledger.deliver_and_release(esc1, b"any", 200),
            Err(SubnetRouterError::DeliveryVmPredicateFailed {
                expected_reg0: 42,
                actual_reg0: 0
            })
        );

        // Infinite-loop verifier MUST hit GasExhausted safely and allow buyer refund after deadline.
        let spin_prog = compile_vernam_script("spin:\nJUMP spin\nHALT").unwrap();
        let cond2 = DeliveryCondition::DeterministicVmCheck {
            program: spin_prog,
            expected_reg0: 1,
            gas_limit: 40,
        };
        let auth2 = SignedCreateEscrowAuth::sign(
            &buyer_tree,
            &buyer_seed,
            2,
            1,
            seller,
            asset,
            600,
            500,
            &cond2,
            3,
        )
        .unwrap();
        let esc2 = ledger.create_escrow(&auth2, cond2, 200).unwrap();
        assert!(matches!(
            ledger.deliver_and_release(esc2, b"any", 200),
            Err(SubnetRouterError::VmExecution(VmError::GasExhausted { .. }))
        ));
        ledger.refund_expired(esc1, 501).unwrap();
        ledger.refund_expired(esc2, 501).unwrap();
        assert_eq!(ledger.balance_of(buyer, asset), 1_000);
        assert_eq!(ledger.balance_of(seller, asset), 0);
        ledger.verify_conservation(asset).unwrap();
    }

    #[test]
    fn test_crit13_asset_scoped_reserved_nullifiers_cancel_and_high_volume_throughput() {
        let ckpt = make_checkpoint(1, 1_000);
        let mut router = SubnetPacketRouter::new(1, ckpt);
        let auth1_seed = OtsSecretSeed::from_master_seed(&[0xA3; 32]);
        let auth1_tree =
            OtsMerkleTree::from_seed(&auth1_seed, auth1_seed.derive_pub_seed(), 9).unwrap();
        let auth1 = auth1_tree.address();
        let (_, _, auth2) = make_keypair(0xA4);
        let (_, _, recip) = make_keypair(0xA1);
        let asset_a = NATIVE_VRNM_ASSET_ID;
        let asset_b = [0xBBu8; 32];

        for &asset in &[asset_a, asset_b] {
            router
                .register_subnet_turnstile(1, asset, auth1, 10, 512)
                .unwrap();
            router
                .register_subnet_turnstile(2, asset, auth2, 10, 512)
                .unwrap();
            router.deposit_to_subnet(1, asset, 100_000).unwrap();
        }

        let mut leaf = 0u32;
        let mut next_leaf = || {
            let l = leaf;
            leaf += 1;
            l
        };

        // Same packet_seq=0 on TWO DIFFERENT ASSETS from subnet 1 MUST BOTH succeed (asset-scoped!).
        let auth_a = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            next_leaf(),
            1,
            1,
            2,
            asset_a,
            100,
            recip,
            0,
            b"a",
        );
        let pkt_a = router
            .initiate_packet(1, 2, asset_a, 100, recip, 0, b"a".to_vec(), 1_000, &auth_a)
            .unwrap();
        let auth_b = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            next_leaf(),
            1,
            1,
            2,
            asset_b,
            200,
            recip,
            0,
            b"b",
        );
        let pkt_b = router
            .initiate_packet(1, 2, asset_b, 200, recip, 0, b"b".to_vec(), 1_000, &auth_b)
            .unwrap();

        // Duplicate concurrent packet_seq=0 on the SAME (subnet 1, asset_a) MUST be rejected immediately!
        let auth_dup = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            next_leaf(),
            1,
            1,
            2,
            asset_a,
            50,
            recip,
            0,
            b"dup",
        );
        assert!(matches!(
            router.initiate_packet(1, 2, asset_a, 50, recip, 0, b"dup".to_vec(), 1_000, &auth_dup),
            Err(SubnetRouterError::NullifierReplayed(0))
        ));

        let mature = make_checkpoint(2, 1_011);
        router.update_checkpoint(mature).unwrap();
        router
            .finalize_and_route_packet(pkt_a.packet_id, 1_011, &mature)
            .unwrap();
        router
            .finalize_and_route_packet(pkt_b.packet_id, 1_011, &mature)
            .unwrap();

        // Cancel pending packet releases reservation cleanly (with authenticated cancel proof).
        let auth_c = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            next_leaf(),
            1,
            1,
            2,
            asset_a,
            500,
            recip,
            1,
            b"cancel-me",
        );
        let pkt_cancel = router
            .initiate_packet(
                1,
                2,
                asset_a,
                500,
                recip,
                1,
                b"cancel-me".to_vec(),
                1_011,
                &auth_c,
            )
            .unwrap();
        let cancel_auth = SignedPacketCancelAuth::sign(
            &auth1_tree,
            &auth1_seed,
            next_leaf(),
            1,
            pkt_cancel.packet_id,
            false,
        )
        .unwrap();
        router
            .cancel_pending_packet(pkt_cancel.packet_id, false, &cancel_auth)
            .unwrap();
        // Re-using seq 1 after non-burning cancel works cleanly.
        let auth_re = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            next_leaf(),
            1,
            1,
            2,
            asset_a,
            500,
            recip,
            1,
            b"retry",
        );
        let pkt_re = router
            .initiate_packet(
                1,
                2,
                asset_a,
                500,
                recip,
                1,
                b"retry".to_vec(),
                1_011,
                &auth_re,
            )
            .unwrap();
        let mature2 = make_checkpoint(3, 1_022);
        router.update_checkpoint(mature2).unwrap();
        router
            .finalize_and_route_packet(pkt_re.packet_id, 1_022, &mature2)
            .unwrap();

        // Prove > 150 lifetime packets succeed with ZERO 128-entry NullifierTableFull brick!
        for i in 2u64..160 {
            let t_init = 1_022 + i * 20;
            let auth_i = sign_packet_init_helper(
                &auth1_tree,
                &auth1_seed,
                next_leaf(),
                1,
                1,
                2,
                asset_a,
                10,
                recip,
                i,
                &[],
            );
            let p = router
                .initiate_packet(1, 2, asset_a, 10, recip, i, vec![], t_init, &auth_i)
                .unwrap();
            let ck = make_checkpoint(3 + i, t_init + 11);
            router.update_checkpoint(ck).unwrap();
            router
                .finalize_and_route_packet(p.packet_id, t_init + 11, &ck)
                .unwrap();
        }
        assert!(router.verify_all_turnstile_invariants());
    }

    #[test]
    fn test_crit14_subnet_id_bounds_monotonic_ckpt_freeze_and_maturity_enforcement() {
        let ckpt = make_checkpoint(5, 2_000);
        let mut router = SubnetPacketRouter::new(1, ckpt);
        let (auth1_seed, auth1_tree, auth1) = make_keypair(0xA5);
        let (_, _, auth2) = make_keypair(0xA6);
        let (_, _, recip) = make_keypair(0xA2);

        // subnet_id >= MAX_SUBNETS (4096) MUST be rejected everywhere!
        assert!(router
            .register_subnet_turnstile(MAX_SUBNETS, NATIVE_VRNM_ASSET_ID, auth1, 64, 128)
            .is_err());
        assert!(router.freeze_subnet(MAX_SUBNETS).is_err());

        router
            .register_subnet_turnstile(1, NATIVE_VRNM_ASSET_ID, auth1, 64, 128)
            .unwrap();
        router
            .register_subnet_turnstile(2, NATIVE_VRNM_ASSET_ID, auth2, 64, 128)
            .unwrap();
        router
            .deposit_to_subnet(1, NATIVE_VRNM_ASSET_ID, 5_000)
            .unwrap();

        // Backdated now_secs=0 (< 2_000) on initiate_packet MUST be rejected!
        let auth0 = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            0,
            1,
            1,
            2,
            NATIVE_VRNM_ASSET_ID,
            100,
            recip,
            0,
            &[],
        );
        assert!(router
            .initiate_packet(1, 2, NATIVE_VRNM_ASSET_ID, 100, recip, 0, vec![], 0, &auth0)
            .is_err());

        let pkt = router
            .initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                100,
                recip,
                0,
                vec![],
                2_000,
                &auth0,
            )
            .unwrap();

        // Stale pre-maturity checkpoint (ts=2_000 <= 2_064) MUST fail even when now_secs=2_065!
        let stale_ts_ckpt = make_checkpoint(5, 2_000);
        assert!(matches!(
            router.finalize_and_route_packet(pkt.packet_id, 2_065, &stale_ts_ckpt),
            Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature { .. }
            ))
        ));

        // Freeze subnet 1 -> same-seq update_checkpoint attempting unfreeze MUST FAIL!
        router.freeze_subnet(1).unwrap();
        let same_seq_unfreeze = make_checkpoint(5, 2_100);
        assert!(matches!(
            router.update_checkpoint(same_seq_unfreeze),
            Err(SubnetRouterError::CheckpointRegression { .. })
        ));
        // Higher-seq checkpoint clearing frozen bit MUST ALSO FAIL!
        let higher_seq_unfreeze = make_checkpoint(6, 2_100);
        assert!(matches!(
            router.update_checkpoint(higher_seq_unfreeze),
            Err(SubnetRouterError::SubnetFrozenInCheckpoint(1))
        ));
        // Registering a new asset on frozen subnet 1 MUST FAIL!
        assert!(matches!(
            router.register_subnet_turnstile(1, [0xCC; 32], auth1, 64, 128),
            Err(SubnetRouterError::SubnetFrozenInCheckpoint(1))
        ));
    }

    #[test]
    fn test_crit15_high08_account_overwrite_blocked_and_new_pubkey_validated() {
        let chain_id = 1u64;
        let mut reg = CryptoSuiteRegistry::new(chain_id);
        let (seed_v1, tree_v1, addr_v1) = make_keypair(0xB1);
        let (_seed_v2, tree_v2, _) = make_keypair(0xB2);

        let reg_v1 = SignedAccountRegistration::sign(
            &tree_v1,
            &seed_v1,
            10,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
        )
        .unwrap();
        reg.register_account(&reg_v1).unwrap();
        let upg = RotateSuiteTx::sign(
            &tree_v1,
            &seed_v1,
            0,
            chain_id,
            addr_v1,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_v2.public_key(),
            1,
            None,
        )
        .unwrap();
        reg.apply_rotate_suite(&upg).unwrap();

        // CRIT-15: Re-calling register_account with old key MUST NOT overwrite suite, key, or nonce!
        let reg_v1_again = SignedAccountRegistration::sign(
            &tree_v1,
            &seed_v1,
            11,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
        )
        .unwrap();
        assert!(reg.register_account(&reg_v1_again).is_err());
        assert_eq!(reg.active_suite(addr_v1), CryptoSuiteId::HybridWotsUss);
        assert_eq!(reg.rotation_nonce(addr_v1), 1);

        // HIGH-08: Corrupted new_pubkey (bad tree_height=99) MUST be rejected before bricking account!
        let (seed_c, tree_c, addr_c) = make_keypair(0xB3);
        let reg_c = SignedAccountRegistration::sign(
            &tree_c,
            &seed_c,
            10,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
        )
        .unwrap();
        reg.register_account(&reg_c).unwrap();
        let mut corrupt_pk = tree_v2.public_key();
        corrupt_pk.tree_height = 99;
        let bad_pk_tx = RotateSuiteTx::sign(
            &tree_c,
            &seed_c,
            0,
            chain_id,
            addr_c,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            corrupt_pk,
            1,
            None,
        )
        .unwrap();
        assert!(matches!(
            reg.apply_rotate_suite(&bad_pk_tx),
            Err(SubnetRouterError::InvalidSignature(_))
        ));
    }

    #[test]
    fn test_high09_escrow_vm_truncation_blocked_buyer_auth_and_monotonic_clock() {
        let mut ledger = AtomicDeliveryEscrow::new(1);
        let (buyer_seed, buyer_tree, buyer) = make_keypair(0xC1);
        let (atk_seed, atk_tree, _atk) = make_keypair(0xC2);
        let (_, _, seller) = make_keypair(0xC3);
        let asset = NATIVE_VRNM_ASSET_ID;
        ledger.deposit(buyer, asset, 10_000).unwrap();

        let trivial_prog = compile_vernam_script("LOAD_CONST r0, 1\nHALT").unwrap();
        let cond = DeliveryCondition::DeterministicVmCheck {
            program: trivial_prog,
            expected_reg0: 1,
            gas_limit: 500,
        };

        // 1. Attacker signing create_escrow cannot debit buyer (attacker has 0 balance)
        let atk_auth = SignedCreateEscrowAuth::sign(
            &atk_tree,
            &atk_seed,
            0,
            1,
            seller,
            asset,
            1_000,
            2_000,
            &cond,
            1,
        )
        .unwrap();
        assert!(matches!(
            ledger.create_escrow(&atk_auth, cond.clone(), 1_000),
            Err(SubnetRouterError::InsufficientBalance { .. })
        ));

        // 2. Buyer signs valid escrow; tampering condition MUST fail auth
        let auth = SignedCreateEscrowAuth::sign(
            &buyer_tree,
            &buyer_seed,
            0,
            1,
            seller,
            asset,
            1_000,
            2_000,
            &cond,
            1,
        )
        .unwrap();
        assert!(matches!(
            ledger.create_escrow(&auth, DeliveryCondition::HashLock([0u8; 32]), 1_000),
            Err(SubnetRouterError::InvalidSignature(_))
        ));
        let esc = ledger.create_escrow(&auth, cond, 1_000).unwrap();

        // 3. Replaying same buyer auth MUST fail
        assert!(matches!(
            ledger.create_escrow(
                &auth,
                DeliveryCondition::DeterministicVmCheck {
                    program: compile_vernam_script("LOAD_CONST r0, 1\nHALT").unwrap(),
                    expected_reg0: 1,
                    gas_limit: 500,
                },
                1_000
            ),
            Err(SubnetRouterError::ReplayDetected(_))
        ));

        // 4. Silent truncation attack: 465 bytes (> MAX_VM_ESCROW_DELIVERY_BYTES=464) MUST BE REJECTED!
        let oversized_vm_payload = vec![0x42u8; MAX_VM_ESCROW_DELIVERY_BYTES + 1];
        assert!(matches!(
            ledger.deliver_and_release(esc, &oversized_vm_payload, 1_100),
            Err(SubnetRouterError::InvalidArgument(_))
        ));

        // 5. Monotonic clock regression (now_secs=999 < 1_000) MUST BE REJECTED!
        assert!(matches!(
            ledger.deliver_and_release(esc, b"ok", 999),
            Err(SubnetRouterError::InvalidArgument(_))
        ));

        // 6. Exact 464-byte payload succeeds cleanly!
        let max_valid = vec![0x42u8; MAX_VM_ESCROW_DELIVERY_BYTES];
        ledger.deliver_and_release(esc, &max_valid, 1_100).unwrap();
        assert_eq!(ledger.balance_of(seller, asset), 1_000);
        ledger.verify_conservation(asset).unwrap();
    }

    #[test]
    fn test_r15_crit5_low9_authenticated_init_cancel_trusted_ckpt_and_strict_maturity() {
        let (v0_seed, v0_tree, v0) = make_keypair(0xC1);
        let (v1_seed, v1_tree, v1) = make_keypair(0xC2);
        let (v2_seed, v2_tree, v2) = make_keypair(0xC3);
        let (_v3_seed, _v3_tree, v3) = make_keypair(0xC4);
        let (auth1_seed, auth1_tree, auth1) = make_keypair(0xC5);
        let (_, _, auth2) = make_keypair(0xC6);
        let (atk_seed, atk_tree, attacker) = make_keypair(0xC7);
        let (_, _, recipient) = make_keypair(0xC8);

        let init_ckpt = make_checkpoint(1, 1_000);
        let mut router = SubnetPacketRouter::new(1, init_ckpt)
            .with_l1_quorum(vec![v0, v1, v2, v3], 3)
            .unwrap();
        router
            .register_subnet_turnstile(1, NATIVE_VRNM_ASSET_ID, auth1, 64, 1_024)
            .unwrap();
        router
            .register_subnet_turnstile(2, NATIVE_VRNM_ASSET_ID, auth2, 64, 1_024)
            .unwrap();
        router
            .deposit_to_subnet(1, NATIVE_VRNM_ASSET_ID, 10_000)
            .unwrap();

        // 1. CRIT-5: Unauthenticated/wrong-signer initiate_packet MUST fail!
        let forged_init = sign_packet_init_helper(
            &atk_tree,
            &atk_seed,
            0,
            1,
            1,
            2,
            NATIVE_VRNM_ASSET_ID,
            5_000,
            attacker,
            1,
            b"steal",
        );
        assert!(matches!(
            router.initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                5_000,
                attacker,
                1,
                b"steal".to_vec(),
                1_000,
                &forged_init,
            ),
            Err(SubnetRouterError::InvalidSignature(_))
        ));

        // 2. CRIT-5: Invalid Merkle proof (wrong root) MUST fail even with valid authorizer sig!
        let bad_merkle_auth = SignedPacketInitAuth::sign(
            &auth1_tree,
            &auth1_seed,
            0,
            1,
            1,
            2,
            &NATIVE_VRNM_ASSET_ID,
            2_000,
            recipient,
            1,
            b"honest",
            [0xEE; 32],
            ExitMerkleProof::single_leaf(),
        )
        .unwrap();
        assert!(matches!(
            router.initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                2_000,
                recipient,
                1,
                b"honest".to_vec(),
                1_000,
                &bad_merkle_auth,
            ),
            Err(SubnetRouterError::InvalidSignature(_))
        ));

        // 3. Valid authenticated + Merkle-pinned initiate_packet succeeds!
        let honest_leaf = compute_packet_merkle_leaf(
            1,
            1,
            2,
            &NATIVE_VRNM_ASSET_ID,
            2_000,
            recipient,
            1,
            b"honest",
        );
        router.pin_subnet_root(1, honest_leaf).unwrap();
        let valid_init = sign_packet_init_helper(
            &auth1_tree,
            &auth1_seed,
            1,
            1,
            1,
            2,
            NATIVE_VRNM_ASSET_ID,
            2_000,
            recipient,
            1,
            b"honest",
        );
        let pkt = router
            .initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                2_000,
                recipient,
                1,
                b"honest".to_vec(),
                1_000,
                &valid_init,
            )
            .unwrap();

        // 4. CRIT-5: Unauthenticated cancel_pending_packet(pkt, true) by attacker MUST fail!
        let forged_cancel = SignedPacketCancelAuth::sign(
            &atk_tree,
            &atk_seed,
            1,
            1,
            pkt.packet_id,
            true,
        )
        .unwrap();
        assert!(matches!(
            router.cancel_pending_packet(pkt.packet_id, true, &forged_cancel),
            Err(SubnetRouterError::InvalidSignature(_))
        ));

        // 5. CRIT-5: Self-attested fabricated GlobalCheckpointRoot with timestamp_secs = u64::MAX
        // MUST BE REJECTED by finalize_and_route_packet!
        let fabricated_ckpt = make_checkpoint(2, u64::MAX);
        assert!(matches!(
            router.finalize_and_route_packet(pkt.packet_id, 1_100, &fabricated_ckpt),
            Err(SubnetRouterError::InvalidSignature(_))
        ));
        // Unauthenticated update_checkpoint is ALSO rejected when L1 quorum is configured!
        assert!(matches!(
            router.update_checkpoint(fabricated_ckpt),
            Err(SubnetRouterError::InvalidSignature(_))
        ));

        // 6. LOW-9: Quorum-authenticated checkpoint at EXACT maturity boundary (1_064 == 1_000 + 64)
        // MUST fail; strictly past maturity (1_065 > 1_064) SUCCEEDS!
        let sign_ckpt_quorum = |ck: &GlobalCheckpointRoot, leaf: u32| {
            let d = compute_checkpoint_quorum_digest(1, ck);
            [(&v0_tree, &v0_seed), (&v1_tree, &v1_seed), (&v2_tree, &v2_seed)]
                .into_iter()
                .map(|(t, s)| CheckpointQuorumAttestation {
                    validator_pubkey: t.public_key(),
                    validator_sig: t
                        .sign_leaf_raw(s, leaf, TxDomain::ValidatorConsensus, 1, &d)
                        .unwrap(),
                })
                .collect::<Vec<_>>()
        };

        let exact_ckpt = make_checkpoint(2, 1_064);
        let atts_exact = sign_ckpt_quorum(&exact_ckpt, 0);
        router
            .update_checkpoint_with_quorum(exact_ckpt, &atts_exact)
            .unwrap();
        assert!(matches!(
            router.finalize_and_route_packet(pkt.packet_id, 1_064, &exact_ckpt),
            Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature { .. }
            ))
        ));

        let mature_ckpt = make_checkpoint(3, 1_065);
        let atts_mature = sign_ckpt_quorum(&mature_ckpt, 1);
        router
            .update_checkpoint_with_quorum(mature_ckpt, &atts_mature)
            .unwrap();
        let rcpt = router
            .finalize_and_route_packet(pkt.packet_id, 1_065, &mature_ckpt)
            .expect("quorum-verified post-maturity route must succeed");
        assert_eq!(rcpt.amount, 2_000);
        assert!(router.verify_all_turnstile_invariants());
    }

    #[test]
    fn test_r16_h13_h14_l02_l03_supply_quorum_auth_registration_and_isolated_freeze() {
        let chain_id = 1u64;
        let (v0_seed, v0_tree, v0) = make_keypair(0xE1);
        let (v1_seed, v1_tree, v1) = make_keypair(0xE2);
        let (v2_seed, v2_tree, v2) = make_keypair(0xE3);
        let (_v3_seed, _v3_tree, v3) = make_keypair(0xE4);

        // H-13: Mutating GlobalCheckpointRoot::global_supply MUST invalidate L1 quorum attestations!
        let mut router = SubnetPacketRouter::new(chain_id, make_checkpoint(1, 1_000))
            .with_l1_quorum(vec![v0, v1, v2, v3], 3)
            .unwrap();
        let genuine_ckpt = make_checkpoint(2, 1_100);
        let mut forged_supply_ckpt = genuine_ckpt;
        forged_supply_ckpt.global_supply.minted = 999_999_999;
        assert_ne!(
            compute_checkpoint_quorum_digest(chain_id, &genuine_ckpt),
            compute_checkpoint_quorum_digest(chain_id, &forged_supply_ckpt)
        );
        let genuine_digest = compute_checkpoint_quorum_digest(chain_id, &genuine_ckpt);
        let atts: Vec<CheckpointQuorumAttestation> = [
            (&v0_tree, &v0_seed),
            (&v1_tree, &v1_seed),
            (&v2_tree, &v2_seed),
        ]
        .into_iter()
        .map(|(t, s)| CheckpointQuorumAttestation {
            validator_pubkey: t.public_key(),
            validator_sig: t
                .sign_leaf_raw(s, 0, TxDomain::ValidatorConsensus, chain_id, &genuine_digest)
                .unwrap(),
        })
        .collect();
        // Front-running with mutated global_supply MUST be rejected (and MUST NOT burn leaves)!
        assert!(router
            .update_checkpoint_with_quorum(forged_supply_ckpt, &atts)
            .is_err());
        // Genuine unmodified checkpoint succeeds with the exact same attestations!
        router
            .update_checkpoint_with_quorum(genuine_ckpt, &atts)
            .expect("H-13: genuine checkpoint must succeed after forged-supply front-run rejection");

        // L-02: Freezing subnet 1 MUST NOT corrupt finalized_checkpoints[2] for healthy subnets 2 -> 3!
        let (auth2_seed, auth2_tree, auth2) = make_keypair(0xE5);
        let (_, _, auth3) = make_keypair(0xE6);
        let (_, _, recipient) = make_keypair(0xE7);
        let asset = [0xAA; 32];
        router
            .register_subnet_turnstile(2, asset, auth2, 64, 128)
            .unwrap();
        router
            .register_subnet_turnstile(3, asset, auth3, 64, 128)
            .unwrap();
        router.deposit_to_subnet(2, asset, 5_000).unwrap();
        let pkt_auth = sign_packet_init_helper(
            &auth2_tree,
            &auth2_seed,
            0,
            chain_id,
            2,
            3,
            asset,
            1_000,
            recipient,
            0,
            b"hi",
        );
        let pkt = router
            .initiate_packet(2, 3, asset, 1_000, recipient, 0, b"hi".to_vec(), 1_100, &pkt_auth)
            .unwrap();
        let ckpt3 = make_checkpoint(3, 1_200);
        let d3 = compute_checkpoint_quorum_digest(chain_id, &ckpt3);
        let atts3: Vec<CheckpointQuorumAttestation> = [
            (&v0_tree, &v0_seed),
            (&v1_tree, &v1_seed),
            (&v2_tree, &v2_seed),
        ]
        .into_iter()
        .map(|(t, s)| CheckpointQuorumAttestation {
            validator_pubkey: t.public_key(),
            validator_sig: t
                .sign_leaf_raw(s, 1, TxDomain::ValidatorConsensus, chain_id, &d3)
                .unwrap(),
        })
        .collect();
        router.update_checkpoint_with_quorum(ckpt3, &atts3).unwrap();
        // Freeze unrelated subnet 1 AFTER ckpt3 was finalized.
        router.freeze_subnet(1).unwrap();
        // Healthy subnet 2 -> 3 MUST still finalize using the genuine unmodified `ckpt3`!
        let rcpt = router
            .finalize_and_route_packet(pkt.packet_id, 1_200, &ckpt3)
            .expect("L-02: freezing subnet 1 must NOT break healthy subnet packet finalization");
        assert_eq!(rcpt.amount, 1_000);

        // H-14 & L-03: CryptoSuiteRegistry authentication + dual-factor USS share enrollment!
        let mut reg = CryptoSuiteRegistry::new(chain_id);
        let (victim_seed, victim_tree, victim_addr) = make_keypair(0xF1);
        let (victim2_seed, victim2_tree, _) = make_keypair(0xF2);
        let (atk_seed, atk_tree, _) = make_keypair(0xF3);

        // H-14 vector 1: Attacker CANNOT front-run register_account(victim_pk, HybridWotsUss)
        // using attacker's signature!
        let mut forged_reg = SignedAccountRegistration::sign(
            &atk_tree,
            &atk_seed,
            0,
            chain_id,
            CryptoSuiteId::HybridWotsUss,
        )
        .unwrap();
        forged_reg.pubkey = victim_tree.public_key();
        assert!(reg.register_account(&forged_reg).is_err());

        // Honest victim registers on WotsSha3_256 with victim's WOTS+ sig (leaf 0).
        let honest_reg = SignedAccountRegistration::sign(
            &victim_tree,
            &victim_seed,
            0,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
        )
        .unwrap();
        reg.register_account(&honest_reg).unwrap();
        // Replaying leaf 0 on any other op is blocked.
        let uss_params = UssParams::new(4, 1).unwrap();
        let victim_uss_slot1 = UssSigningSlot::generate(1, uss_params).unwrap();
        let victim_share1 = victim_uss_slot1.derive_verifier_share(0).unwrap();
        let replay_leaf_share = SignedUssShareRegistration::sign(
            &victim_tree,
            &victim_seed,
            0, // already spent in register_account!
            chain_id,
            victim_addr,
            victim_share1.clone(),
            None,
        )
        .unwrap();
        assert!(matches!(
            reg.register_uss_verifier_share(&replay_leaf_share),
            Err(SubnetRouterError::ReplayDetected(_))
        ));

        // Victim enrolls slot 1 honestly (leaf 1), then upgrades to HybridWotsUss (leaf 2).
        let reg_share1 = SignedUssShareRegistration::sign(
            &victim_tree,
            &victim_seed,
            1,
            chain_id,
            victim_addr,
            victim_share1,
            None,
        )
        .unwrap();
        reg.register_uss_verifier_share(&reg_share1).unwrap();
        let upgrade_tx = RotateSuiteTx::sign(
            &victim_tree,
            &victim_seed,
            2,
            chain_id,
            victim_addr,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            victim2_tree.public_key(),
            1,
            None,
        )
        .unwrap();
        reg.apply_rotate_suite(&upgrade_tx).unwrap();

        // H-14 vector 2: Even an attacker who COMPROMISED victim2's WOTS+ secret key CANNOT
        // register a rogue UssVerifierShare (slot 99) without an existing active IT-USS signature!
        let rogue_uss = UssSigningSlot::generate(99, uss_params).unwrap();
        let rogue_share = rogue_uss.derive_verifier_share(0).unwrap();
        let wots_only_inject = SignedUssShareRegistration::sign(
            &victim2_tree,
            &victim2_seed,
            0,
            chain_id,
            victim_addr,
            rogue_share.clone(),
            None, // missing active USS factor!
        )
        .unwrap();
        assert!(matches!(
            reg.register_uss_verifier_share(&wots_only_inject),
            Err(SubnetRouterError::InvalidSignature(_))
        ));

        // Honest dual-factor enrollment using victim's active USS slot 1 SUCCEEDS and burns slot 1!
        let enroll_digest = SignedUssShareRegistration::canonical_signing_digest(
            chain_id,
            victim_addr,
            &victim2_tree.public_key(),
            &rogue_share,
        );
        let enroll_limbs = UssMessageLimbs::pack_bytes_injective(&enroll_digest).unwrap();
        let active_uss_sig = victim_uss_slot1.sign_and_consume(&enroll_limbs);
        let dual_factor_reg = SignedUssShareRegistration::sign(
            &victim2_tree,
            &victim2_seed,
            0,
            chain_id,
            victim_addr,
            rogue_share,
            Some(active_uss_sig),
        )
        .unwrap();
        reg.register_uss_verifier_share(&dual_factor_reg).unwrap();
    }
}
