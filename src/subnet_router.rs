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
    AssetId as PrimitiveAssetId, MultiAssetTurnstileError, SubnetAssetTurnstile, TeleportNullifier,
};

use crate::address::VernamAddress;
use crate::hyperscale_das::{
    GlobalCheckpointRoot, HYPERSCALE_SHARDS, HyperscaleDasError, TeleportNullifierBitmap,
};
use crate::keccak::{Sha3_256, ct_eq_32, sha3_256};
use crate::ots_sig::{
    OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SpentLeafRegistry,
    TxDomain, verify_ots_signature,
};
use crate::sovereign_vm::{
    MAX_VM_ARGS, MAX_VM_GAS_LIMIT, VernamCustomVm, VmError, VmExecutionContext, VmKvStore,
    VmProgram,
};

/// Maximum message payload attached to a [`CrossSubnetPacket`] (`4 KiB`).
pub const MAX_PACKET_PAYLOAD_BYTES: usize = 4_096;

/// Maximum delivery payload size accepted by [`AtomicDeliveryEscrow`] (`64 KiB`).
pub const MAX_ESCROW_DELIVERY_BYTES: usize = 65_536;

/// Domain tag for deterministic [`CrossSubnetPacket::packet_id`] derivation.
const CROSS_SUBNET_PACKET_DOMAIN: &[u8] = b"VRNM-XSUBNET-PKT-V1";

/// Domain tag for [`RotateSuiteTx`] canonical signing payload.
const SUITE_ROTATE_DOMAIN: &[u8] = b"VRNM-SUITE-ROTATE-V1";

/// Domain tag for deterministic [`AtomicDeliveryEscrow`] ID derivation.
const ATOMIC_ESCROW_ID_DOMAIN: &[u8] = b"VRNM-X402-ESCROW-V1";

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

/// Cross-subnet atomic packet bus bridging `source_subnet` -> L1 [`GlobalCheckpointRoot`] +
/// [`SubnetAssetTurnstile`] + [`TeleportNullifierBitmap`] -> `dest_subnet`.
#[derive(Debug, Clone)]
pub struct SubnetPacketRouter {
    chain_id: u64,
    latest_checkpoint: GlobalCheckpointRoot,
    turnstiles: BTreeMap<(u32, PrimitiveAssetId), SubnetAssetTurnstile>,
    nullifier_bitmaps: BTreeMap<u32, TeleportNullifierBitmap>,
    pending_packets: BTreeMap<[u8; 32], CrossSubnetPacket>,
    delivered_ids: BTreeSet<[u8; 32]>,
    dest_inboxes: BTreeMap<u32, Vec<CrossSubnetPacket>>,
}

impl SubnetPacketRouter {
    /// Construct a router anchored to an initial L1 [`GlobalCheckpointRoot`].
    pub fn new(chain_id: u64, initial_checkpoint: GlobalCheckpointRoot) -> Self {
        Self {
            chain_id,
            latest_checkpoint: initial_checkpoint,
            turnstiles: BTreeMap::new(),
            nullifier_bitmaps: BTreeMap::new(),
            pending_packets: BTreeMap::new(),
            delivered_ids: BTreeSet::new(),
            dest_inboxes: BTreeMap::new(),
        }
    }

    #[inline]
    pub const fn latest_checkpoint(&self) -> &GlobalCheckpointRoot {
        &self.latest_checkpoint
    }

    /// Advance the anchored L1 [`GlobalCheckpointRoot`] monotonically.
    pub fn update_checkpoint(
        &mut self,
        checkpoint: GlobalCheckpointRoot,
    ) -> Result<(), SubnetRouterError> {
        if checkpoint.checkpoint_seq.0 < self.latest_checkpoint.checkpoint_seq.0 {
            return Err(SubnetRouterError::CheckpointRegression {
                current_seq: self.latest_checkpoint.checkpoint_seq.0,
                offered_seq: checkpoint.checkpoint_seq.0,
            });
        }
        self.latest_checkpoint = checkpoint;
        Ok(())
    }

    /// Register a `(subnet_id, asset_id)` turnstile with maturity window `maturity_secs` and
    /// bounded anti-replay [`TeleportNullifierBitmap`] for `subnet_id`.
    pub fn register_subnet_turnstile(
        &mut self,
        subnet_id: u32,
        asset_id: PrimitiveAssetId,
        maturity_secs: u64,
        bitmap_capacity_bits: usize,
    ) -> Result<(), SubnetRouterError> {
        let key = (subnet_id, asset_id);
        if self.turnstiles.contains_key(&key) {
            return Err(SubnetRouterError::TurnstileAlreadyRegistered {
                subnet_id,
                asset_id,
            });
        }
        if !self.nullifier_bitmaps.contains_key(&subnet_id) {
            let bitmap = TeleportNullifierBitmap::new(bitmap_capacity_bits)?;
            self.nullifier_bitmaps.insert(subnet_id, bitmap);
        }
        self.turnstiles.insert(
            key,
            SubnetAssetTurnstile::new(subnet_id, asset_id, maturity_secs),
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

    /// Freeze ONLY `subnet_id` across its turnstiles and the anchored [`GlobalCheckpointRoot`].
    ///
    /// Isolated by construction: healthy subnets remain 100% operational.
    pub fn freeze_subnet(&mut self, subnet_id: u32) -> Result<(), SubnetRouterError> {
        for (&(sid, _), ts) in &mut self.turnstiles {
            if sid == subnet_id {
                ts.freeze_subnet();
            }
        }
        if (subnet_id as usize) < HYPERSCALE_SHARDS {
            self.latest_checkpoint
                .mark_shard_frozen(subnet_id as u16)?;
        }
        Ok(())
    }

    /// Stage a cross-subnet packet out of `source_subnet`, reserving `amount` inside
    /// `source_subnet`'s gross `Delta_out` [`SubnetAssetTurnstile`] for `T_maturity`.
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
        initiated_secs: u64,
    ) -> Result<CrossSubnetPacket, SubnetRouterError> {
        if source_subnet == dest_subnet {
            return Err(SubnetRouterError::InvalidArgument(
                "source_subnet and dest_subnet must differ".into(),
            ));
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

        // Check anti-replay bitmap BEFORE reserving turnstile escrow.
        let bitmap = self
            .nullifier_bitmaps
            .get(&source_subnet)
            .ok_or(SubnetRouterError::TurnstileNotRegistered {
                subnet_id: source_subnet,
                asset_id,
            })?;
        if bitmap.is_set(packet_seq)? {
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
            initiated_secs,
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
            .get_mut(&(source_subnet, asset_id))
            .ok_or(SubnetRouterError::TurnstileNotRegistered {
                subnet_id: source_subnet,
                asset_id,
            })?;
        src_ts.initiate_exit(nullifier, amount, initiated_secs)?;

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
            initiated_secs,
            nullifier,
        };
        self.pending_packets.insert(packet_id, packet.clone());
        Ok(packet)
    }

    /// Atomically finalize a matured cross-subnet packet across L1:
    /// 1. Verifies neither `source_subnet` nor `dest_subnet` is frozen in `anchored_ckpt` or turnstile.
    /// 2. Verifies anti-replay nullifier in BOTH [`TeleportNullifierBitmap`] and [`SubnetAssetTurnstile`].
    /// 3. Finalizes the source turnstile exit (enforcing `T_maturity` and gross `Delta_out` containment).
    /// 4. Atomically credits `dest_subnet`'s turnstile and delivers the packet to `dest_subnet`'s inbox.
    pub fn finalize_and_route_packet(
        &mut self,
        packet_id: [u8; 32],
        now_secs: u64,
        anchored_ckpt: &GlobalCheckpointRoot,
    ) -> Result<RoutedPacketReceipt, SubnetRouterError> {
        if self.delivered_ids.contains(&packet_id) {
            return Err(SubnetRouterError::PacketAlreadyDelivered(packet_id));
        }
        let packet = self
            .pending_packets
            .get(&packet_id)
            .ok_or(SubnetRouterError::PacketNotFound(packet_id))?
            .clone();

        // Enforce isolated subnet freeze checks against BOTH router checkpoint and supplied checkpoint.
        self.ensure_subnet_not_frozen_in_ckpt(packet.source_subnet, &self.latest_checkpoint)?;
        self.ensure_subnet_not_frozen_in_ckpt(packet.dest_subnet, &self.latest_checkpoint)?;
        self.ensure_subnet_not_frozen_in_ckpt(packet.source_subnet, anchored_ckpt)?;
        self.ensure_subnet_not_frozen_in_ckpt(packet.dest_subnet, anchored_ckpt)?;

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

        // Pre-flight bitmap anti-replay check BEFORE mutating source turnstile.
        {
            let bitmap = self
                .nullifier_bitmaps
                .get(&packet.source_subnet)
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
                .get_mut(&(packet.source_subnet, packet.asset_id))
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

        // Step 2: Mark nullifier slot permanently spent in TeleportNullifierBitmap.
        let bitmap = self
            .nullifier_bitmaps
            .get_mut(&packet.source_subnet)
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

        self.pending_packets.remove(&packet_id);
        self.delivered_ids.insert(packet_id);
        self.dest_inboxes
            .entry(packet.dest_subnet)
            .or_default()
            .push(packet.clone());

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
            .map(SubnetAssetTurnstile::escrowed_balance)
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
        self.turnstiles.values().all(SubnetAssetTurnstile::check_invariants)
    }

    fn ensure_subnet_not_frozen_in_ckpt(
        &self,
        subnet_id: u32,
        ckpt: &GlobalCheckpointRoot,
    ) -> Result<(), SubnetRouterError> {
        if (subnet_id as usize) < HYPERSCALE_SHARDS && ckpt.is_shard_frozen(subnet_id as u16)? {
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

/// WOTS+-authenticated live account suite rotation transaction.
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
}

impl RotateSuiteTx {
    /// Canonical suite-domain-separated digest signed by the account's WOTS+ tree.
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

    /// Construct and WOTS+-sign a live [`RotateSuiteTx`].
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        signer_tree: &OtsMerkleTree,
        signer_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        old_suite: CryptoSuiteId,
        new_suite: CryptoSuiteId,
        new_pubkey: OtsPublicKey,
        nonce: u64,
    ) -> Result<Self, SubnetRouterError> {
        let account = signer_tree.address();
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
/// upgrades (`new_suite.security_rank() >= old_suite.security_rank()`) with zero silent downgrade.
#[derive(Debug, Clone)]
pub struct CryptoSuiteRegistry {
    chain_id: u64,
    policy: CryptoSuitePolicy,
    suites: BTreeMap<CryptoSuiteId, SuiteDescriptor>,
    accounts: BTreeMap<VernamAddress, AccountSuiteState>,
    spent_leaves: SpentLeafRegistry,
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

    /// Explicitly register an account's initial active suite and public key.
    pub fn register_account(
        &mut self,
        pubkey: OtsPublicKey,
        initial_suite: CryptoSuiteId,
    ) -> Result<(), SubnetRouterError> {
        self.validate_suite_active(initial_suite)?;
        let addr = pubkey.address();
        self.accounts.insert(
            addr,
            AccountSuiteState {
                active_suite: initial_suite,
                active_pubkey: pubkey,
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

    /// Apply a WOTS+-authenticated [`RotateSuiteTx`] live with zero fork.
    ///
    /// Strictly enforces:
    /// 1. `tx.chain_id == self.chain_id`
    /// 2. `tx.old_suite == current_active_suite`
    /// 3. `tx.new_suite` is registered, enabled, and accepted by `self.policy`
    /// 4. `tx.new_suite.security_rank() >= tx.old_suite.security_rank()` (ZERO silent downgrade!)
    /// 5. Monotonic `tx.nonce == current_nonce + 1`
    /// 6. Valid WOTS+ signature by the account's currently authorized key + `SpentLeafRegistry` anti-replay.
    pub fn apply_rotate_suite(&mut self, tx: &RotateSuiteTx) -> Result<CryptoSuiteId, SubnetRouterError> {
        if tx.chain_id != self.chain_id {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "RotateSuiteTx chain_id mismatch: expected {}, got {}",
                self.chain_id, tx.chain_id
            )));
        }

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

        // Verify signer matches registered active key (or derives directly to `tx.account` on first rotation).
        if let Some(existing) = self.accounts.get(&tx.account) {
            if !ct_eq_32(&existing.active_pubkey.root, &tx.signer_pubkey.root)
                || !ct_eq_32(&existing.active_pubkey.pub_seed, &tx.signer_pubkey.pub_seed)
            {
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
            &tx.new_pubkey,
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
        self.spent_leaves
            .mark_spent(signer_addr, tx.signature.leaf_index, digest)
            .map_err(|e| SubnetRouterError::ReplayDetected(e.to_string()))?;

        self.accounts.insert(
            tx.account,
            AccountSuiteState {
                active_suite: tx.new_suite,
                active_pubkey: tx.new_pubkey.clone(),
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

/// Trustless agent-to-agent `x402` payment escrow ledger with exact supply conservation.
#[derive(Debug, Clone, Default)]
pub struct AtomicDeliveryEscrow {
    balances: BTreeMap<(VernamAddress, PrimitiveAssetId), u64>,
    total_deposited_by_asset: BTreeMap<PrimitiveAssetId, u64>,
    escrows: BTreeMap<[u8; 32], DeliveryEscrowRecord>,
    next_seq: u64,
}

impl AtomicDeliveryEscrow {
    pub fn new() -> Self {
        Self::default()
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

    /// Lock `amount` of `asset_id` from `buyer` into an atomic `x402` escrow payable to `seller`
    /// upon verified delivery before `deadline_unix`, or auto-refundable to `buyer` afterward.
    #[allow(clippy::too_many_arguments)]
    pub fn create_escrow(
        &mut self,
        buyer: VernamAddress,
        seller: VernamAddress,
        asset_id: PrimitiveAssetId,
        amount: u64,
        created_unix: u64,
        deadline_unix: u64,
        condition: DeliveryCondition,
    ) -> Result<[u8; 32], SubnetRouterError> {
        if amount == 0 {
            return Err(SubnetRouterError::InvalidArgument(
                "escrow amount must be > 0".into(),
            ));
        }
        if deadline_unix <= created_unix {
            return Err(SubnetRouterError::InvalidArgument(
                "escrow deadline_unix must be strictly greater than created_unix".into(),
            ));
        }
        if let DeliveryCondition::DeterministicVmCheck { gas_limit, .. } = &condition
            && (*gas_limit == 0 || *gas_limit > MAX_VM_GAS_LIMIT)
        {
            return Err(SubnetRouterError::InvalidArgument(format!(
                "escrow VM gas_limit must be in 1..={MAX_VM_GAS_LIMIT}"
            )));
        }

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

        // Debit buyer atomically into escrow.
        self.balances.insert((buyer, asset_id), avail - amount);
        self.next_seq = next_seq;
        self.escrows.insert(
            escrow_id,
            DeliveryEscrowRecord {
                escrow_id,
                buyer,
                seller,
                asset_id,
                amount,
                created_unix,
                deadline_unix,
                condition,
                status: EscrowStatus::Locked,
                delivery_digest: None,
            },
        );
        Ok(escrow_id)
    }

    /// Verify `delivered_output` against the escrow's [`DeliveryCondition`] and atomically
    /// release locked funds to `seller` if valid and `now_secs <= deadline_unix`.
    pub fn deliver_and_release(
        &mut self,
        escrow_id: [u8; 32],
        delivered_output: &[u8],
        now_secs: u64,
    ) -> Result<EscrowReleaseReceipt, SubnetRouterError> {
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

        Ok(EscrowReleaseReceipt {
            escrow_id,
            seller,
            asset_id,
            amount,
            delivery_digest,
            released_at_unix: now_secs,
        })
    }

    /// Auto-refund an undelivered escrow back to `buyer` strictly after `deadline_unix`.
    pub fn refund_expired(
        &mut self,
        escrow_id: [u8; 32],
        now_secs: u64,
    ) -> Result<EscrowRefundReceipt, SubnetRouterError> {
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
    use crate::hyperscale_das::{
        CheckpointSeq, EmissionEpoch, FractalSupplyVectorV3, HYPERSCALE_BUCKETS,
    };
    use crate::ots_sig::MIN_TREE_HEIGHT;
    use crate::sovereign_vm::compile_vernam_script;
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
        }
    }

    #[test]
    fn test_subnet_packet_router_atomic_transfer_maturity_and_replay_rejection() {
        let ckpt = make_checkpoint(1, 1_000);
        let mut router = SubnetPacketRouter::new(1, ckpt);
        let (_, _, recipient) = make_keypair(0x41);

        // Register subnets 1 and 2 with T_maturity = 64 seconds.
        router
            .register_subnet_turnstile(1, NATIVE_VRNM_ASSET_ID, 64, 1_024)
            .unwrap();
        router
            .register_subnet_turnstile(2, NATIVE_VRNM_ASSET_ID, 64, 1_024)
            .unwrap();

        router
            .deposit_to_subnet(1, NATIVE_VRNM_ASSET_ID, 10_000)
            .unwrap();
        router
            .deposit_to_subnet(2, NATIVE_VRNM_ASSET_ID, 2_000)
            .unwrap();

        // Overdraw above gross deposited MUST be blocked immediately.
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
            ),
            Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::TurnstileOverdraw
            ))
        ));

        // Initiate valid atomic cross-subnet packet of 3,500 VRNM.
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
            )
            .expect("initiate packet");

        // Premature finalization at t=1_063 (< 1_064) MUST fail.
        assert!(matches!(
            router.finalize_and_route_packet(pkt.packet_id, 1_063, &ckpt),
            Err(SubnetRouterError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature {
                    now_secs: 1_063,
                    ready_at_secs: 1_064
                }
            ))
        ));

        // Mature finalization at t=1_064 atomically debits subnet 1 and credits subnet 2!
        let rcpt = router
            .finalize_and_route_packet(pkt.packet_id, 1_064, &ckpt)
            .expect("atomic route succeeds");
        assert_eq!(rcpt.source_escrow_after, 6_500);
        assert_eq!(rcpt.dest_escrow_after, 5_500);
        assert_eq!(router.escrowed_balance(1, NATIVE_VRNM_ASSET_ID), Some(6_500));
        assert_eq!(router.escrowed_balance(2, NATIVE_VRNM_ASSET_ID), Some(5_500));
        assert_eq!(router.delivered_to_subnet(2).len(), 1);
        assert!(router.verify_all_turnstile_invariants());

        // Replay of the exact same packet_id MUST fail.
        assert!(matches!(
            router.finalize_and_route_packet(pkt.packet_id, 1_070, &ckpt),
            Err(SubnetRouterError::PacketAlreadyDelivered(_))
        ));

        // Replay of the same nullifier sequence slot (7) with a new payload MUST also fail!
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
            ),
            Err(SubnetRouterError::NullifierReplayed(7))
        ));
    }

    #[test]
    fn test_subnet_packet_router_isolated_freeze_blocks_compromised_source_not_healthy_subnets() {
        let ckpt = make_checkpoint(1, 2_000);
        let mut router = SubnetPacketRouter::new(1, ckpt);
        let (_, _, recipient) = make_keypair(0x42);

        for sid in [1u32, 2, 3] {
            router
                .register_subnet_turnstile(sid, NATIVE_VRNM_ASSET_ID, 10, 512)
                .unwrap();
            router
                .deposit_to_subnet(sid, NATIVE_VRNM_ASSET_ID, 5_000)
                .unwrap();
        }

        // Subnet 1 initiates a packet before fraud is discovered.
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
            )
            .unwrap();

        // Freeze subnet 1 ONLY (isolated blast-radius containment).
        router.freeze_subnet(1).unwrap();
        let frozen_ckpt = *router.latest_checkpoint();

        // Pending packet from frozen subnet 1 CANNOT be injected into healthy subnet 2!
        assert!(matches!(
            router.finalize_and_route_packet(bad_pkt.packet_id, 2_050, &frozen_ckpt),
            Err(SubnetRouterError::SubnetFrozenInCheckpoint(1))
        ));

        // New packets from frozen subnet 1 are also rejected.
        assert!(matches!(
            router.initiate_packet(
                1,
                2,
                NATIVE_VRNM_ASSET_ID,
                500,
                recipient,
                2,
                b"blocked".to_vec(),
                2_050,
            ),
            Err(SubnetRouterError::SubnetFrozenInCheckpoint(1))
        ));

        // Meanwhile healthy subnets 2 -> 3 continue routing atomically with zero interruption!
        let good_pkt = router
            .initiate_packet(
                2,
                3,
                NATIVE_VRNM_ASSET_ID,
                1_250,
                recipient,
                1,
                b"healthy-flow".to_vec(),
                2_050,
            )
            .expect("healthy subnet 2 unaffected");
        let rcpt = router
            .finalize_and_route_packet(good_pkt.packet_id, 2_060, &frozen_ckpt)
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

        // Register account initially on baseline WotsSha3_256 (rank 1).
        reg.register_account(tree_v1.public_key(), CryptoSuiteId::WotsSha3_256)
            .unwrap();
        assert_eq!(reg.active_suite(addr_v1), CryptoSuiteId::WotsSha3_256);

        // Upgrade WotsSha3_256 (rank 1) -> HybridWotsUss (rank 2) with WOTS+ auth.
        let upgrade_tx = RotateSuiteTx::sign(
            &tree_v1,
            &seed_v1,
            0,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_v2.public_key(),
            1,
        )
        .expect("sign upgrade");
        let active = reg.apply_rotate_suite(&upgrade_tx).expect("upgrade succeeds");
        assert_eq!(active, CryptoSuiteId::HybridWotsUss);
        assert_eq!(reg.active_suite(addr_v1), CryptoSuiteId::HybridWotsUss);
        assert_eq!(reg.rotation_nonce(addr_v1), 1);

        // Replay of upgrade_tx MUST fail.
        assert!(reg.apply_rotate_suite(&upgrade_tx).is_err());

        // Attempt silent downgrade HybridWotsUss (rank 2) -> WotsSha3_256 (rank 1) MUST FAIL!
        let mut downgrade_tx = RotateSuiteTx::sign(
            &tree_v2,
            &seed_v2,
            0,
            chain_id,
            CryptoSuiteId::HybridWotsUss,
            CryptoSuiteId::WotsSha3_256,
            tree_v1.public_key(),
            2,
        )
        .expect("sign downgrade attempt");
        downgrade_tx.account = addr_v1;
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

        // Same-rank key rotation under HybridWotsUss (rank 2 -> rank 2) MUST succeed!
        let (_, tree_v3, _) = make_keypair(0x63);
        let digest_same = RotateSuiteTx::canonical_signing_digest(
            chain_id,
            addr_v1,
            CryptoSuiteId::HybridWotsUss,
            CryptoSuiteId::HybridWotsUss,
            &tree_v3.public_key(),
            2,
        );
        let sig_same = tree_v2
            .sign_leaf_raw(&seed_v2, 1, TxDomain::KeyRotate, chain_id, &digest_same)
            .unwrap();
        let same_rank_tx = RotateSuiteTx {
            chain_id,
            account: addr_v1,
            old_suite: CryptoSuiteId::HybridWotsUss,
            new_suite: CryptoSuiteId::HybridWotsUss,
            new_pubkey: tree_v3.public_key(),
            nonce: 2,
            signer_pubkey: tree_v2.public_key(),
            signature: sig_same,
        };
        assert_eq!(
            reg.apply_rotate_suite(&same_rank_tx).expect("same-rank rotate"),
            CryptoSuiteId::HybridWotsUss
        );
        assert_eq!(reg.rotation_nonce(addr_v1), 2);
    }

    #[test]
    fn test_atomic_delivery_escrow_hash_lock_release_and_timeout_refund() {
        let mut ledger = AtomicDeliveryEscrow::new();
        let (_, _, buyer) = make_keypair(0x71);
        let (_, _, seller) = make_keypair(0x72);
        let asset = NATIVE_VRNM_ASSET_ID;

        ledger.deposit(buyer, asset, 10_000).unwrap();

        let expected_output = b"verified-inference-artifact-payload-v1";
        let expected_hash = sha3_256(expected_output);

        // Escrow 1: HashLock happy path.
        let esc1 = ledger
            .create_escrow(
                buyer,
                seller,
                asset,
                4_000,
                1_000,
                1_500,
                DeliveryCondition::HashLock(expected_hash),
            )
            .unwrap();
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
        let esc2 = ledger
            .create_escrow(
                buyer,
                seller,
                asset,
                2_500,
                2_000,
                2_300,
                DeliveryCondition::HashLock([0xBBu8; 32]),
            )
            .unwrap();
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
        let mut ledger = AtomicDeliveryEscrow::new();
        let (_, _, buyer) = make_keypair(0x81);
        let (_, _, seller) = make_keypair(0x82);
        let asset = [0x33u8; 32];

        ledger.deposit(buyer, asset, 5_000).unwrap();

        // Buyer's deterministic VM verifier checks delivered output contains two u128 numbers
        // (arg3 = quality_score, arg4 = proof_factor) such that:
        //   arg0 == 32 (exact 32-byte payload),
        //   arg3 >= 95 (quality >= 95),
        //   FIELD_MUL(arg3, arg4) == 9_600 (exact algebraic verification).
        // Returns r0 = 1 on pass.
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

        let esc = ledger
            .create_escrow(
                buyer,
                seller,
                asset,
                3_000,
                5_000,
                5_600,
                DeliveryCondition::DeterministicVmCheck {
                    program: verifier,
                    expected_reg0: 1,
                    gas_limit: 500,
                },
            )
            .unwrap();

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

        reg.register_account(tree_a.public_key(), CryptoSuiteId::WotsSha3_256)
            .unwrap();

        // Wrong nonce (nonce=2 instead of 1) MUST be rejected.
        let bad_nonce = RotateSuiteTx::sign(
            &tree_a,
            &seed_a,
            0,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_new.public_key(),
            2,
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
        let mut forged = RotateSuiteTx::sign(
            &tree_attacker,
            &seed_attacker,
            0,
            chain_id,
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_new.public_key(),
            1,
        )
        .unwrap();
        forged.account = addr_a;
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
            CryptoSuiteId::WotsSha3_256,
            CryptoSuiteId::HybridWotsUss,
            tree_new.public_key(),
            1,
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
        let mut ledger = AtomicDeliveryEscrow::new();
        let (_, _, buyer) = make_keypair(0x9A);
        let (_, _, seller) = make_keypair(0x9B);
        let asset = NATIVE_VRNM_ASSET_ID;

        ledger.deposit(buyer, asset, 1_000).unwrap();

        // Insufficient buyer balance MUST fail cleanly.
        assert!(matches!(
            ledger.create_escrow(
                buyer,
                seller,
                asset,
                1_001,
                100,
                200,
                DeliveryCondition::HashLock([1u8; 32]),
            ),
            Err(SubnetRouterError::InsufficientBalance {
                available: 1_000,
                requested: 1_001
            })
        ));

        // Verifier returning r0 = 0 instead of expected_reg0 = 42 MUST reject release.
        let wrong_ret_prog = compile_vernam_script("LOAD_CONST r0, 0\nHALT").unwrap();
        let esc1 = ledger
            .create_escrow(
                buyer,
                seller,
                asset,
                400,
                100,
                500,
                DeliveryCondition::DeterministicVmCheck {
                    program: wrong_ret_prog,
                    expected_reg0: 42,
                    gas_limit: 100,
                },
            )
            .unwrap();
        assert_eq!(
            ledger.deliver_and_release(esc1, b"any", 200),
            Err(SubnetRouterError::DeliveryVmPredicateFailed {
                expected_reg0: 42,
                actual_reg0: 0
            })
        );

        // Infinite-loop verifier MUST hit GasExhausted safely and allow buyer refund after deadline.
        let spin_prog = compile_vernam_script("spin:\nJUMP spin\nHALT").unwrap();
        let esc2 = ledger
            .create_escrow(
                buyer,
                seller,
                asset,
                600,
                100,
                500,
                DeliveryCondition::DeterministicVmCheck {
                    program: spin_prog,
                    expected_reg0: 1,
                    gas_limit: 40,
                },
            )
            .unwrap();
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
}
