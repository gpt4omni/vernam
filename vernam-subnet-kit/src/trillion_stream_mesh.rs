//! Multi-Core 1 Trillion TPS L1+L2 Netted Stream Mesh (`MultiCoreStreamMesh`, `FastCwStreamLane`,
//! `NettedL1SettlementHub`, and `TrillionMeshReport`).
//!
//! # Architecture
//! 1. **Lock-Free Per-Core Sharded Execution (`MultiCoreStreamMesh`)**:
//!    - Spawns `num_workers` OS threads via `std::thread::scope` with zero cross-core mutex
//!      contention during tick processing. Each worker owns strictly disjoint active channel
//!      pairs (payer + payee state), disjoint pre-provisioned one-time pad books, and disjoint
//!      WOTS+ Merkle checkpoint trees.
//!    - Supports two honest, side-by-side cryptographic execution lanes with anti-DCE
//!      `std::hint::black_box`:
//!      - **Full `ItStreamChannel` Lane**: every tick executes real `ItStreamChannel::emit_tick`
//!        and `ItStreamChannel::accept_tick` (`SHA3-256` reverse hashchain + `GF(2^127-1)`
//!        Carter-Wegman MAC + monotonic sequence/cumulative checks + immediate one-time pad burn
//!        + periodic payer-only WOTS+ Merkle checkpoints).
//!      - **Pure-IT `FastCwStreamLane`**: every tick executes real `vernam_primitives::cw_mac`
//!        (`OneTimeCwKey::mac_elems` and `verify_elems` over `GF(2^127-1)` with leading monic
//!        sentinel + constant-time tag verification + immediate one-time pad burn) paired with
//!        periodic real WOTS+ Merkle settlement checkpoints every `K` ticks (default `32,768`).
//! 2. **Real L2 -> L1 Netted Settlement Engine (`NettedL1SettlementHub`)**:
//!    - Compresses `N` off-chain ticks per channel into 1 dual-WOTS+-signed cooperative balance
//!      delta (`NettedChannelClose`).
//!    - Settles every closed channel directly through
//!      `vernam_primitives::multi_asset_turnstile::SubnetAssetTurnstile`, enforcing gross
//!      `Delta_out <= gross_deposited`, `T_maturity` challenge windows, and `TeleportNullifier`
//!      replay protection, while checking exact balance conservation across all workers and
//!      channels (`sum(initial_deposits) == sum(final_balances)`).
//!    - Enforces live Byzantine stale-close dispute defense: a dishonest unilateral stale close
//!      is contested during `T_maturity` with a real `< 3.5 KB` `ChannelDisputeProof` (exact
//!      `1,681 B`), permanently burning the stale nullifier and slashing 100% of deposit + bond
//!      to the honest counterparty.
//! 3. **Honest Single-Node -> 1 Trillion TPS Fleet Calculator (`TrillionMeshReport`)**:
//!    - Reports directly measured single-machine multi-core TPS separately from the linear
//!      independent-machine horizontal projection (`machines_for_1t_tps`) and L1 settlement
//!      bandwidth utilization at `1,000,000:1` netting compression.
//!
//! Zero external crates, `#![forbid(unsafe_code)]`, checked arithmetic everywhere.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;
use std::hint::black_box;
use std::sync::{Condvar, Mutex};
use std::thread;
use std::time::Instant;

use vernam_primitives::cw_mac::{CwMacError, OneTimeCwKey};
use vernam_primitives::multi_asset_turnstile::{
    AssetId, MultiAssetTurnstileError, NATIVE_VRNM_ASSET_ID, SubnetAssetTurnstile,
    TeleportNullifier,
};

use vernam_rs::agent_capability::{CAP_DOMAIN_STREAM_CHANNEL, SessionDelegationHeader};
use vernam_rs::ct_hardening::ZeroizeU128Vec;
use vernam_rs::field::{PRIME_P, fill_os_random, random_nonzero_field_elem, zeroize_slice, zeroize_u128};
use vernam_rs::it_stream_channel::{
    CHANNEL_DISPUTE_PROOF_MAX_BYTES, ChannelDisputeProof, ChannelError, CooperativeCloseAuth,
    ItStreamChannel, MAX_HASHCHAIN_STEPS, STREAM_CHECKPOINT_INTERVAL, UnilateralCloseClaim,
};
use vernam_rs::keccak::{Sha3_256, Shake256Xof, ct_eq_32};
use vernam_rs::ots_sig::{
    MAX_TREE_HEIGHT, MIN_TREE_HEIGHT, OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed,
    OtsSignature, TxDomain, verify_ots_signature,
};

/// Fleet throughput target: 1 Trillion off-chain micro-payment TPS.
pub const TARGET_TRILLION_TPS: u64 = 1_000_000_000_000;

/// Vernam L1 reference target settlement capacity used for reference utilization ratios (`1.024B` L1 TPS).
/// Actual single-host dual-WOTS+ L1 settlement throughput is measured directly in `measured_l1_settlement_tps`.
pub const VERNAM_L1_CAPACITY_TPS: u64 = 1_024_000_000;

/// L1 transactions required per channel lifecycle (1 channel open/escrow deposit + 1 channel close).
pub const L1_TXS_PER_CHANNEL_LIFECYCLE: u64 = 2;

/// Target L2 -> L1 netting compression ratio (`1,000,000` off-chain ticks per channel lifecycle).
pub const DEFAULT_TARGET_NETTING_RATIO: u64 = 1_000_000;

/// Maximum permitted `FastCwCheckpoint` / `FastCwTick` sequence number (`2^40`, > 1 trillion ticks per channel).
/// Bounds per-channel sequence numbers to prevent `u64::MAX` overflow in hub counters (`C-07`, `M-07`).
pub const MAX_FAST_CW_SEQ: u64 = 1u64 << 40;

/// Default periodic WOTS+ Merkle checkpoint cadence for [`FastCwStreamLane`].
pub const DEFAULT_FAST_CW_CHECKPOINT_INTERVAL: u64 = STREAM_CHECKPOINT_INTERVAL;

/// Strict upper bound on compact [`ChannelDisputeProof`] wire bytes (`< 3.5 KB`).
pub const MAX_DISPUTE_PROOF_BYTES: usize = 3_500;

/// Default chain ID used by mesh benchmarks and helpers.
pub const DEFAULT_MESH_CHAIN_ID: u64 = 31_337;

/// Default sovereign subnet ID used by mesh benchmarks and helpers.
pub const DEFAULT_MESH_SUBNET_ID: u32 = 1;

/// Default L1 exit maturity challenge window (`T_maturity` in seconds).
pub const DEFAULT_EXIT_MATURITY_SECS: u64 = 60;

/// Maximum concurrent channels settled inside a single default [`MultiCoreStreamMesh`] hub run.
pub const MAX_MESH_CHANNELS_PER_HUB: usize = 512;

/// Canonical `< PRIME_P` domain separator (`"VRNMFCW1"`) for [`FastCwStreamLane`] Carter-Wegman tags.
const FAST_CW_TICK_DOMAIN: u128 = 0x5652_4E4D_4643_5731;

/// Canonical domain separator for [`FastCwCheckpoint`] WOTS+ signatures.
const FAST_CW_CHECKPOINT_DOMAIN: &[u8] = b"VRNM_FAST_CW_CP_V1";

/// Canonical domain separator for explicit payer-initiated [`FastCwPayerUnilateralCloseIntent`]
/// WOTS+ signatures on the dedicated reserved unilateral-close leaf (`C-06`).
const FAST_CW_PAYER_UNILATERAL_CLOSE_DOMAIN: &[u8] = b"VRNM_FAST_CW_UNILAT_CLOSE_V1";

/// Canonical domain separator for payee-initiated [`FastCwPayeeUnilateralCloseAuth`]
/// WOTS+ signatures required whenever `payer_close_intent` is `None` (`HIGH-22`).
const FAST_CW_PAYEE_UNILATERAL_CLOSE_DOMAIN: &[u8] = b"VRNM_FAST_CW_PAYEE_UNILAT_V1";

/// Canonical domain separator for [`NettedChannelClose`] dual WOTS+ settlement signatures.
const NETTED_CLOSE_DOMAIN: &[u8] = b"VRNM_NETTED_L1_CLOSE_V1";

/// Canonical domain separator for [`FastCwStreamLane`] SHAKE256 OTP pad expansion.
const FAST_CW_OTP_DOMAIN: &[u8] = b"VRNM_FAST_CW_LANE_OTP_V1";

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by [`FastCwStreamLane`], [`NettedL1SettlementHub`], and [`MultiCoreStreamMesh`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TrillionMeshError {
    InvalidConfig(&'static str),
    ArithmeticOverflow(&'static str),
    Channel(ChannelError),
    CwMac(CwMacError),
    Ots(String),
    Turnstile(MultiAssetTurnstileError),
    ChannelClosed,
    ChannelAlreadyRegistered(u64),
    ChannelNotRegistered(u64),
    ChannelAlreadySettled(u64),
    NonMonotonicSequence { expected_gt: u64, got: u64 },
    NonConsecutiveSequence { expected: u64, got: u64 },
    NonMonotonicCumulative { prev: u64, got: u64 },
    DepositExceeded { cumulative: u64, deposit: u64 },
    PadTapeExhausted { seq: u64, capacity: usize },
    CheckpointBudgetExhausted,
    MissingCheckpoint { seq: u64, interval: u64 },
    InvalidCheckpoint(&'static str),
    NoCheckpointsAvailable(u64),
    InvalidCooperativeClose(&'static str),
    PendingExitExists(u64),
    NoPendingExit(u64),
    DisputeWindowExpired { contest_secs: u64, ready_at_secs: u64 },
    DisputeProofTooLarge { actual: usize, max: usize },
    InvalidDisputeProof(&'static str),
    ConservationViolation { expected_deposits: u64, actual_total: u64 },
}

impl fmt::Display for TrillionMeshError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for TrillionMeshError {}

impl From<ChannelError> for TrillionMeshError {
    fn from(e: ChannelError) -> Self {
        Self::Channel(e)
    }
}

impl From<CwMacError> for TrillionMeshError {
    fn from(e: CwMacError) -> Self {
        Self::CwMac(e)
    }
}

impl From<MultiAssetTurnstileError> for TrillionMeshError {
    fn from(e: MultiAssetTurnstileError) -> Self {
        Self::Turnstile(e)
    }
}

impl From<OtsError> for TrillionMeshError {
    fn from(e: OtsError) -> Self {
        Self::Ots(e.to_string())
    }
}

// ============================================================================
// Internal Key & Pad Helpers
// ============================================================================

/// Select the smallest valid WOTS+ Merkle tree height supporting at least `needed_leaves`.
fn select_tree_height(needed_leaves: u32) -> Result<u8, TrillionMeshError> {
    let mut h = MIN_TREE_HEIGHT;
    while h <= MAX_TREE_HEIGHT {
        if (1u32 << h) >= needed_leaves {
            return Ok(h);
        }
        h += 1;
    }
    Err(TrillionMeshError::InvalidConfig(
        "required WOTS+ checkpoint leaf count exceeds MAX_TREE_HEIGHT",
    ))
}

/// Generate a fresh WOTS+ Merkle keypair from OS cryptographic randomness.
fn generate_fresh_ots_keypair(
    tree_height: u8,
) -> Result<(OtsSecretSeed, OtsMerkleTree), TrillionMeshError> {
    let mut raw_seed = [0u8; 32];
    fill_os_random(&mut raw_seed);
    let seed = OtsSecretSeed::from_master_seed(&raw_seed);
    zeroize_slice(&mut raw_seed);
    let pub_seed = seed.derive_pub_seed();
    let tree = OtsMerkleTree::from_seed(&seed, pub_seed, tree_height)?;
    Ok((seed, tree))
}

/// Expand `tape_capacity` unbiased canonical `F_(2^127 - 1)` one-time pads from fresh 256-bit
/// OS entropy via NIST FIPS 202 `SHAKE256` XOF with rejection sampling.
fn generate_fast_cw_otp_pads(
    chain_id: u64,
    subnet_id: u32,
    channel_id: u64,
    payer_addr: &[u8; 32],
    payee_addr: &[u8; 32],
    tape_capacity: usize,
) -> ZeroizeU128Vec {
    let mut os_seed = [0u8; 32];
    fill_os_random(&mut os_seed);
    let mut xof = Shake256Xof::new();
    xof.update(FAST_CW_OTP_DOMAIN);
    xof.update(&chain_id.to_le_bytes());
    xof.update(&subnet_id.to_le_bytes());
    xof.update(&channel_id.to_le_bytes());
    xof.update(payer_addr);
    xof.update(payee_addr);
    xof.update(&os_seed);
    zeroize_slice(&mut os_seed);
    let mut reader = xof.finalize_xof();

    let mut pads = ZeroizeU128Vec::with_capacity(tape_capacity);
    let mut raw = [0u8; 16];
    while pads.len() < tape_capacity {
        reader.squeeze(&mut raw);
        let cand = u128::from_le_bytes(raw) & PRIME_P;
        if cand < PRIME_P {
            pads.push(cand);
        }
    }
    zeroize_slice(&mut raw);
    pads
}

// ============================================================================
// 1. Pure-IT Fast-Lane CW-MAC Tick Engine (`FastCwStreamLane`)
// ============================================================================

/// Periodic WOTS+ Merkle settlement checkpoint emitted every `checkpoint_interval` ticks on a
/// [`FastCwStreamLane`] to anchor cumulative stream state with non-repudiable post-quantum auth.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FastCwCheckpoint {
    pub channel_id: u64,
    pub seq: u64,
    pub cumulative_paid: u64,
    pub leaf_index: u32,
    pub payer_sig: OtsSignature,
}

impl FastCwCheckpoint {
    /// Canonical domain-separated `SHA3-256` digest signed by the payer's WOTS+ Merkle tree.
    pub fn canonical_digest(
        chain_id: u64,
        subnet_id: u32,
        channel_id: u64,
        payer_addr: &[u8; 32],
        payee_addr: &[u8; 32],
        seq: u64,
        cumulative_paid: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(FAST_CW_CHECKPOINT_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(&subnet_id.to_le_bytes());
        h.update(&channel_id.to_le_bytes());
        h.update(payer_addr);
        h.update(payee_addr);
        h.update(&seq.to_le_bytes());
        h.update(&cumulative_paid.to_le_bytes());
        h.finalize()
    }
}

/// Single pure-IT Carter-Wegman MAC tick emitted on [`FastCwStreamLane`].
///
/// Authenticated by [`vernam_primitives::cw_mac::OneTimeCwKey::mac_elems`] over `GF(2^127 - 1)`
/// with leading monic sentinel `2` and a strictly single-use one-time pad, plus an attached
/// [`FastCwCheckpoint`] at every `checkpoint_interval` boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FastCwTick {
    pub channel_id: u64,
    pub seq: u64,
    pub cumulative_paid: u64,
    pub cw_tag: u128,
    pub checkpoint: Option<FastCwCheckpoint>,
}

/// Explicit domain-separated payer unilateral-close authorization signed on the dedicated
/// `unilateral_close_reserved_leaf` (`max_leaves - 2`) under `VRNM_FAST_CW_UNILAT_CLOSE_V1` (`C-06`).
///
/// Ordinary streaming checkpoints (`VRNM_FAST_CW_CP_V1` on leaves `< max_leaves - 2`) can NEVER
/// forge this intent, preventing a malicious payee from replaying an old streaming checkpoint as
/// a payer unilateral close to falsely slash the honest payer's `cheater_bond`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FastCwPayerUnilateralCloseIntent {
    pub channel_id: u64,
    pub seq: u64,
    pub cumulative_paid: u64,
    pub leaf_index: u32,
    pub payer_sig: OtsSignature,
}

impl FastCwPayerUnilateralCloseIntent {
    /// Canonical domain-separated `SHA3-256` digest for payer unilateral close intent (`C-06`).
    pub fn canonical_digest(
        chain_id: u64,
        subnet_id: u32,
        channel_id: u64,
        payer_addr: &[u8; 32],
        payee_addr: &[u8; 32],
        seq: u64,
        cumulative_paid: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(FAST_CW_PAYER_UNILATERAL_CLOSE_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(&subnet_id.to_le_bytes());
        h.update(&channel_id.to_le_bytes());
        h.update(payer_addr);
        h.update(payee_addr);
        h.update(&seq.to_le_bytes());
        h.update(&cumulative_paid.to_le_bytes());
        h.finalize()
    }
}

/// Explicit domain-separated payee unilateral-close / dispute authorization (`HIGH-22`).
///
/// Required whenever [`FastCwUnilateralCloseClaim::payer_close_intent`] is `None` so a dishonest
/// payer can NEVER submit a stale checkpoint with `payer_close_intent: None` to bypass
/// `cheater_bond` slashing!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FastCwPayeeUnilateralCloseAuth {
    pub channel_id: u64,
    pub seq: u64,
    pub cumulative_paid: u64,
    pub payee_pubkey: OtsPublicKey,
    pub leaf_index: u32,
    pub payee_sig: OtsSignature,
}

impl FastCwPayeeUnilateralCloseAuth {
    /// Canonical domain-separated `SHA3-256` digest for payee unilateral close auth (`HIGH-22`).
    pub fn canonical_digest(
        chain_id: u64,
        subnet_id: u32,
        channel_id: u64,
        payer_addr: &[u8; 32],
        payee_addr: &[u8; 32],
        seq: u64,
        cumulative_paid: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(FAST_CW_PAYEE_UNILATERAL_CLOSE_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(&subnet_id.to_le_bytes());
        h.update(&channel_id.to_le_bytes());
        h.update(payer_addr);
        h.update(payee_addr);
        h.update(&seq.to_le_bytes());
        h.update(&cumulative_paid.to_le_bytes());
        h.finalize()
    }
}

/// Disjoint payer-side state for [`FastCwStreamLane`].
pub struct FastCwPayerState {
    pub chain_id: u64,
    pub subnet_id: u32,
    pub asset_id: AssetId,
    pub channel_id: u64,
    pub payer_addr: [u8; 32],
    pub payee_addr: [u8; 32],
    pub deposit: u64,
    pub cheater_bond: u64,
    pub checkpoint_interval: u64,
    cw_r: u128,
    payer_pads: ZeroizeU128Vec,
    payer_tree: OtsMerkleTree,
    payer_seed: OtsSecretSeed,
    next_cp_leaf: u32,
    unilateral_close_reserved_leaf: u32,
    unilateral_close_leaf_used: bool,
    close_reserved_leaf: u32,
    last_emitted_seq: u64,
    last_emitted_cumulative: u64,
    checkpoints_signed: u64,
    closed: bool,
}

impl Drop for FastCwPayerState {
    fn drop(&mut self) {
        zeroize_u128(&mut self.cw_r);
    }
}

impl FastCwPayerState {
    #[inline]
    pub const fn last_emitted_seq(&self) -> u64 {
        self.last_emitted_seq
    }

    #[inline]
    pub const fn last_emitted_cumulative(&self) -> u64 {
        self.last_emitted_cumulative
    }

    #[inline]
    pub const fn checkpoints_signed(&self) -> u64 {
        self.checkpoints_signed
    }

    #[inline]
    pub fn pubkey(&self) -> OtsPublicKey {
        self.payer_tree.public_key()
    }

    /// Sign an explicit, domain-separated payer unilateral close claim on the dedicated
    /// `unilateral_close_reserved_leaf` (`C-06`, `MED-15`).
    ///
    /// Enforces a permanent single-use latch (`unilateral_close_leaf_used`) and `!self.closed`
    /// so `unilateral_close_reserved_leaf` can NEVER be reused to sign two distinct checkpoints!
    pub fn build_payer_unilateral_close_claim(
        &mut self,
        checkpoint: FastCwCheckpoint,
    ) -> Result<FastCwUnilateralCloseClaim, TrillionMeshError> {
        if self.closed {
            return Err(TrillionMeshError::ChannelClosed);
        }
        if self.unilateral_close_leaf_used {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "payer unilateral_close_reserved_leaf already consumed (WOTS+ one-time leaf reuse forbidden)",
            ));
        }
        let digest = FastCwPayerUnilateralCloseIntent::canonical_digest(
            self.chain_id,
            self.subnet_id,
            self.channel_id,
            &self.payer_addr,
            &self.payee_addr,
            checkpoint.seq,
            checkpoint.cumulative_paid,
        );
        self.unilateral_close_leaf_used = true;
        let payer_sig = self.payer_tree.sign_leaf_raw(
            &self.payer_seed,
            self.unilateral_close_reserved_leaf,
            TxDomain::Express,
            self.chain_id,
            &digest,
        )?;
        let intent = FastCwPayerUnilateralCloseIntent {
            channel_id: self.channel_id,
            seq: checkpoint.seq,
            cumulative_paid: checkpoint.cumulative_paid,
            leaf_index: self.unilateral_close_reserved_leaf,
            payer_sig,
        };
        Ok(FastCwUnilateralCloseClaim {
            channel_id: self.channel_id,
            checkpoint,
            payer_pubkey: self.payer_tree.public_key(),
            payer_close_intent: Some(intent),
            payee_close_auth: None,
        })
    }

    /// Emit one pure-IT CW-MAC tick, immediately volatile-zeroizing the single-use pad slot and
    /// attaching a real WOTS+ Merkle checkpoint whenever `next_seq % checkpoint_interval == 0`.
    pub fn emit_tick(
        &mut self,
        next_seq: u64,
        new_cumulative: u64,
    ) -> Result<FastCwTick, TrillionMeshError> {
        if self.closed {
            return Err(TrillionMeshError::ChannelClosed);
        }
        if next_seq > MAX_FAST_CW_SEQ {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "tick seq exceeds MAX_FAST_CW_SEQ",
            ));
        }
        if next_seq <= self.last_emitted_seq {
            return Err(TrillionMeshError::NonMonotonicSequence {
                expected_gt: self.last_emitted_seq,
                got: next_seq,
            });
        }
        let expected_seq = self
            .last_emitted_seq
            .checked_add(1)
            .ok_or(TrillionMeshError::ArithmeticOverflow("expected_seq overflow"))?;
        if next_seq != expected_seq {
            return Err(TrillionMeshError::NonConsecutiveSequence {
                expected: expected_seq,
                got: next_seq,
            });
        }
        if new_cumulative < self.last_emitted_cumulative {
            return Err(TrillionMeshError::NonMonotonicCumulative {
                prev: self.last_emitted_cumulative,
                got: new_cumulative,
            });
        }
        if new_cumulative > self.deposit {
            return Err(TrillionMeshError::DepositExceeded {
                cumulative: new_cumulative,
                deposit: self.deposit,
            });
        }
        let idx = usize::try_from(
            next_seq
                .checked_sub(1)
                .ok_or(TrillionMeshError::ArithmeticOverflow("seq underflow"))?,
        )
        .map_err(|_| TrillionMeshError::ArithmeticOverflow("seq usize overflow"))?;
        if idx >= self.payer_pads.len() {
            return Err(TrillionMeshError::PadTapeExhausted {
                seq: next_seq,
                capacity: self.payer_pads.len(),
            });
        }

        let checkpoint = if next_seq % self.checkpoint_interval == 0 {
            if self.next_cp_leaf >= self.unilateral_close_reserved_leaf {
                return Err(TrillionMeshError::CheckpointBudgetExhausted);
            }
            let leaf_index = self.next_cp_leaf;
            let digest = FastCwCheckpoint::canonical_digest(
                self.chain_id,
                self.subnet_id,
                self.channel_id,
                &self.payer_addr,
                &self.payee_addr,
                next_seq,
                new_cumulative,
            );
            let payer_sig = self.payer_tree.sign_leaf_raw(
                &self.payer_seed,
                leaf_index,
                TxDomain::Express,
                self.chain_id,
                &digest,
            )?;
            self.next_cp_leaf = self
                .next_cp_leaf
                .checked_add(1)
                .ok_or(TrillionMeshError::ArithmeticOverflow("checkpoint leaf overflow"))?;
            self.checkpoints_signed = self
                .checkpoints_signed
                .checked_add(1)
                .ok_or(TrillionMeshError::ArithmeticOverflow("checkpoint count overflow"))?;
            Some(FastCwCheckpoint {
                channel_id: self.channel_id,
                seq: next_seq,
                cumulative_paid: new_cumulative,
                leaf_index,
                payer_sig,
            })
        } else {
            None
        };

        let pad = self.payer_pads[idx];
        // Immediately burn the payer's single-use OTP pad slot so reuse is impossible.
        zeroize_u128(&mut self.payer_pads[idx]);

        let elems = [
            self.channel_id as u128,
            next_seq as u128,
            new_cumulative as u128,
        ];
        let cw_tag = OneTimeCwKey::new(self.cw_r, pad)?.mac_elems(FAST_CW_TICK_DOMAIN, &elems)?;

        self.last_emitted_seq = next_seq;
        self.last_emitted_cumulative = new_cumulative;

        Ok(FastCwTick {
            channel_id: self.channel_id,
            seq: next_seq,
            cumulative_paid: new_cumulative,
            cw_tag,
            checkpoint,
        })
    }
}

/// Disjoint payee-side state for [`FastCwStreamLane`].
pub struct FastCwPayeeState {
    pub chain_id: u64,
    pub subnet_id: u32,
    pub asset_id: AssetId,
    pub channel_id: u64,
    pub payer_addr: [u8; 32],
    pub payee_addr: [u8; 32],
    pub deposit: u64,
    pub cheater_bond: u64,
    pub checkpoint_interval: u64,
    cw_r: u128,
    payee_pads: ZeroizeU128Vec,
    payer_pubkey: OtsPublicKey,
    payee_tree: OtsMerkleTree,
    payee_seed: OtsSecretSeed,
    payer_unilateral_close_reserved_leaf: u32,
    payee_close_reserved_leaf: u32,
    next_payee_unilateral_leaf: u32,
    last_seq: u64,
    cumulative_paid: u64,
    last_checkpoint_seq: u64,
    last_checkpoint_cumulative: u64,
    last_checkpoint_leaf: Option<u32>,
    last_checkpoint: Option<FastCwCheckpoint>,
    checkpoints_verified: u64,
    closed: bool,
}

/// Unilateral L1 close or dispute-challenge claim backed by a payer-signed [`FastCwCheckpoint`].
///
/// - When `payer_close_intent` is `None`: MUST carry a valid domain-separated
///   [`FastCwPayeeUnilateralCloseAuth`] signed by the payee (`HIGH-22`) proving payee initiation
///   so a dishonest payer can NEVER dodge `cheater_bond` slashing by setting `payer_close_intent: None`.
/// - When `payer_close_intent` is `Some(intent)`: explicit payer-initiated unilateral close
///   signed under `VRNM_FAST_CW_UNILAT_CLOSE_V1` on the dedicated reserved leaf (`max_leaves - 2`),
///   which IS slashable (100% `deposit + cheater_bond`) if contested with any valid payer-signed
///   checkpoint bearing strictly higher `cumulative_paid` (`C-06`, `C-07`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FastCwUnilateralCloseClaim {
    pub channel_id: u64,
    pub checkpoint: FastCwCheckpoint,
    pub payer_pubkey: OtsPublicKey,
    pub payer_close_intent: Option<FastCwPayerUnilateralCloseIntent>,
    pub payee_close_auth: Option<FastCwPayeeUnilateralCloseAuth>,
}

impl FastCwUnilateralCloseClaim {
    /// Verify the payer's WOTS+ Merkle signature(s) and metadata binding against on-chain escrow state.
    pub fn verify(
        &self,
        chain_id: u64,
        subnet_id: u32,
        expected_payer_addr: &[u8; 32],
        expected_payee_addr: &[u8; 32],
        max_deposit: u64,
    ) -> Result<(), TrillionMeshError> {
        if self.checkpoint.channel_id != self.channel_id {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "unilateral claim channel_id mismatch",
            ));
        }
        if self.checkpoint.seq == 0 {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "unilateral checkpoint seq must be >= 1",
            ));
        }
        if self.checkpoint.seq > MAX_FAST_CW_SEQ {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "unilateral checkpoint seq exceeds MAX_FAST_CW_SEQ",
            ));
        }
        if self.checkpoint.cumulative_paid > max_deposit {
            return Err(TrillionMeshError::DepositExceeded {
                cumulative: self.checkpoint.cumulative_paid,
                deposit: max_deposit,
            });
        }
        if !ct_eq_32(&self.payer_pubkey.root, expected_payer_addr) {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "unilateral claim payer_pubkey root does not match registered payer",
            ));
        }
        if self.checkpoint.leaf_index != self.checkpoint.payer_sig.leaf_index {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "checkpoint leaf_index != payer_sig.leaf_index",
            ));
        }
        let max_leaves = 1u32
            .checked_shl(self.payer_pubkey.tree_height as u32)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payer tree leaves overflow"))?;
        let unilateral_close_reserved = max_leaves
            .checked_sub(2)
            .ok_or(TrillionMeshError::InvalidCheckpoint("payer OTS tree too small"))?;
        if self.checkpoint.leaf_index >= unilateral_close_reserved {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "checkpoint uses reserved close leaf or out-of-range leaf",
            ));
        }
        let digest = FastCwCheckpoint::canonical_digest(
            chain_id,
            subnet_id,
            self.channel_id,
            expected_payer_addr,
            expected_payee_addr,
            self.checkpoint.seq,
            self.checkpoint.cumulative_paid,
        );
        verify_ots_signature(
            &self.payer_pubkey,
            TxDomain::Express,
            chain_id,
            &digest,
            &self.checkpoint.payer_sig,
        )
        .map_err(|_| TrillionMeshError::InvalidCheckpoint("WOTS+ checkpoint signature invalid"))?;

        if let Some(ref intent) = self.payer_close_intent {
            if intent.channel_id != self.channel_id
                || intent.seq != self.checkpoint.seq
                || intent.cumulative_paid != self.checkpoint.cumulative_paid
            {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "payer unilateral close intent metadata does not match checkpoint",
                ));
            }
            if intent.leaf_index != intent.payer_sig.leaf_index
                || intent.leaf_index != unilateral_close_reserved
            {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "payer unilateral close intent must sign with dedicated reserved unilateral leaf",
                ));
            }
            let intent_digest = FastCwPayerUnilateralCloseIntent::canonical_digest(
                chain_id,
                subnet_id,
                self.channel_id,
                expected_payer_addr,
                expected_payee_addr,
                intent.seq,
                intent.cumulative_paid,
            );
            verify_ots_signature(
                &self.payer_pubkey,
                TxDomain::Express,
                chain_id,
                &intent_digest,
                &intent.payer_sig,
            )
            .map_err(|_| {
                TrillionMeshError::InvalidCheckpoint(
                    "WOTS+ payer unilateral close intent signature invalid",
                )
            })?;
        } else {
            // HIGH-22: Whenever `payer_close_intent` is `None`, require a valid domain-separated
            // payee WOTS+ signature so a dishonest payer can NEVER initiate a non-slashable
            // unilateral close!
            let payee_auth = self.payee_close_auth.as_ref().ok_or(
                TrillionMeshError::InvalidCheckpoint(
                    "unilateral close without payer_close_intent requires payee_close_auth WOTS+ signature",
                ),
            )?;
            if payee_auth.channel_id != self.channel_id
                || payee_auth.seq != self.checkpoint.seq
                || payee_auth.cumulative_paid != self.checkpoint.cumulative_paid
            {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "payee unilateral close auth metadata does not match checkpoint",
                ));
            }
            if !ct_eq_32(&payee_auth.payee_pubkey.root, expected_payee_addr) {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "payee unilateral close auth pubkey does not match registered payee",
                ));
            }
            let payee_max_leaves = 1u32
                .checked_shl(payee_auth.payee_pubkey.tree_height as u32)
                .ok_or(TrillionMeshError::ArithmeticOverflow("payee tree leaves overflow"))?;
            let payee_close_reserved = payee_max_leaves
                .checked_sub(1)
                .ok_or(TrillionMeshError::InvalidCheckpoint("payee OTS tree too small"))?;
            if payee_auth.leaf_index != payee_auth.payee_sig.leaf_index
                || payee_auth.leaf_index >= payee_close_reserved
            {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "payee unilateral close auth leaf invalid or uses cooperative close leaf",
                ));
            }
            let payee_digest = FastCwPayeeUnilateralCloseAuth::canonical_digest(
                chain_id,
                subnet_id,
                self.channel_id,
                expected_payer_addr,
                expected_payee_addr,
                payee_auth.seq,
                payee_auth.cumulative_paid,
            );
            verify_ots_signature(
                &payee_auth.payee_pubkey,
                TxDomain::Express,
                chain_id,
                &payee_digest,
                &payee_auth.payee_sig,
            )
            .map_err(|_| {
                TrillionMeshError::InvalidCheckpoint(
                    "WOTS+ payee unilateral close auth signature invalid",
                )
            })?;
        }
        Ok(())
    }
}

impl Drop for FastCwPayeeState {
    fn drop(&mut self) {
        zeroize_u128(&mut self.cw_r);
    }
}

impl FastCwPayeeState {
    #[inline]
    pub const fn last_seq(&self) -> u64 {
        self.last_seq
    }

    #[inline]
    pub const fn cumulative_paid(&self) -> u64 {
        self.cumulative_paid
    }

    #[inline]
    pub const fn checkpoints_verified(&self) -> u64 {
        self.checkpoints_verified
    }

    #[inline]
    pub const fn last_checkpoint_seq(&self) -> u64 {
        self.last_checkpoint_seq
    }

    #[inline]
    pub const fn last_checkpoint_cumulative(&self) -> u64 {
        self.last_checkpoint_cumulative
    }

    #[inline]
    pub fn latest_checkpoint(&self) -> Option<&FastCwCheckpoint> {
        self.last_checkpoint.as_ref()
    }

    /// Build a non-repudiable, payee-authenticated [`FastCwUnilateralCloseClaim`] from the latest
    /// verified WOTS+ checkpoint (`HIGH-22`). Consumes one fresh payee WOTS+ leaf so no leaf is
    /// ever reused across claims.
    pub fn build_unilateral_close_claim(
        &mut self,
    ) -> Result<FastCwUnilateralCloseClaim, TrillionMeshError> {
        if self.closed {
            return Err(TrillionMeshError::ChannelClosed);
        }
        let cp = self
            .last_checkpoint
            .clone()
            .ok_or(TrillionMeshError::NoCheckpointsAvailable(self.channel_id))?;
        if self.next_payee_unilateral_leaf >= self.payee_close_reserved_leaf {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "payee unilateral close WOTS+ leaf budget exhausted",
            ));
        }
        let leaf_index = self.next_payee_unilateral_leaf;
        self.next_payee_unilateral_leaf = leaf_index
            .checked_add(1)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payee leaf overflow"))?;
        let digest = FastCwPayeeUnilateralCloseAuth::canonical_digest(
            self.chain_id,
            self.subnet_id,
            self.channel_id,
            &self.payer_addr,
            &self.payee_addr,
            cp.seq,
            cp.cumulative_paid,
        );
        let payee_sig = self.payee_tree.sign_leaf_raw(
            &self.payee_seed,
            leaf_index,
            TxDomain::Express,
            self.chain_id,
            &digest,
        )?;
        Ok(FastCwUnilateralCloseClaim {
            channel_id: self.channel_id,
            checkpoint: cp.clone(),
            payer_pubkey: self.payer_pubkey,
            payer_close_intent: None,
            payee_close_auth: Some(FastCwPayeeUnilateralCloseAuth {
                channel_id: self.channel_id,
                seq: cp.seq,
                cumulative_paid: cp.cumulative_paid,
                payee_pubkey: self.payee_tree.public_key(),
                leaf_index,
                payee_sig,
            }),
        })
    }

    #[inline]
    pub fn pad_slot_is_zeroed(&self, seq: u64) -> Option<bool> {
        let idx = usize::try_from(seq.checked_sub(1)?).ok()?;
        self.payee_pads.get(idx).map(|&v| v == 0)
    }

    /// Verify and accept one pure-IT CW-MAC tick in constant time, verifying any required WOTS+
    /// Merkle checkpoint before burning the payee's single-use pad slot and advancing state.
    pub fn accept_tick(&mut self, tick: &FastCwTick) -> Result<(), TrillionMeshError> {
        if self.closed {
            return Err(TrillionMeshError::ChannelClosed);
        }
        if tick.seq > MAX_FAST_CW_SEQ {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "tick seq exceeds MAX_FAST_CW_SEQ",
            ));
        }
        if tick.channel_id != self.channel_id {
            return Err(TrillionMeshError::CwMac(CwMacError::InvalidTag));
        }
        if tick.seq <= self.last_seq {
            return Err(TrillionMeshError::NonMonotonicSequence {
                expected_gt: self.last_seq,
                got: tick.seq,
            });
        }
        // H-04: Enforce strict consecutive sequence progression so a malicious payer can NEVER
        // skip across checkpoint_interval boundaries to avoid producing WOTS+ checkpoints.
        let expected_seq = self
            .last_seq
            .checked_add(1)
            .ok_or(TrillionMeshError::ArithmeticOverflow("expected_seq overflow"))?;
        if tick.seq != expected_seq {
            return Err(TrillionMeshError::NonConsecutiveSequence {
                expected: expected_seq,
                got: tick.seq,
            });
        }
        if tick.cumulative_paid < self.cumulative_paid {
            return Err(TrillionMeshError::NonMonotonicCumulative {
                prev: self.cumulative_paid,
                got: tick.cumulative_paid,
            });
        }
        if tick.cumulative_paid > self.deposit {
            return Err(TrillionMeshError::DepositExceeded {
                cumulative: tick.cumulative_paid,
                deposit: self.deposit,
            });
        }
        let idx = usize::try_from(
            tick.seq
                .checked_sub(1)
                .ok_or(TrillionMeshError::ArithmeticOverflow("seq underflow"))?,
        )
        .map_err(|_| TrillionMeshError::ArithmeticOverflow("seq usize overflow"))?;
        if idx >= self.payee_pads.len() {
            return Err(TrillionMeshError::PadTapeExhausted {
                seq: tick.seq,
                capacity: self.payee_pads.len(),
            });
        }

        let pad = self.payee_pads[idx];
        let elems = [
            self.channel_id as u128,
            tick.seq as u128,
            tick.cumulative_paid as u128,
        ];
        OneTimeCwKey::new(self.cw_r, pad)?.verify_elems(FAST_CW_TICK_DOMAIN, &elems, tick.cw_tag)?;

        let checkpoint_required = tick.seq % self.checkpoint_interval == 0
            || (tick.seq / self.checkpoint_interval)
                > (self.last_checkpoint_seq / self.checkpoint_interval);
        if checkpoint_required && tick.checkpoint.is_none() {
            return Err(TrillionMeshError::MissingCheckpoint {
                seq: tick.seq,
                interval: self.checkpoint_interval,
            });
        }

        if let Some(cp) = &tick.checkpoint {
            if cp.channel_id != self.channel_id
                || cp.seq != tick.seq
                || cp.cumulative_paid != tick.cumulative_paid
            {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "checkpoint metadata does not match tick",
                ));
            }
            // H-03: Bind untrusted cp.leaf_index strictly to the Merkle-authenticated
            // cp.payer_sig.leaf_index before reserved-leaf and monotonicity checks!
            if cp.leaf_index != cp.payer_sig.leaf_index {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "checkpoint leaf_index != payer_sig.leaf_index",
                ));
            }
            if cp.leaf_index >= self.payer_unilateral_close_reserved_leaf {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "checkpoint uses reserved close leaf or out-of-range leaf",
                ));
            }
            if let Some(prev_leaf) = self.last_checkpoint_leaf
                && cp.leaf_index <= prev_leaf
            {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "checkpoint leaf index is not strictly monotonic",
                ));
            }
            let digest = FastCwCheckpoint::canonical_digest(
                self.chain_id,
                self.subnet_id,
                self.channel_id,
                &self.payer_addr,
                &self.payee_addr,
                cp.seq,
                cp.cumulative_paid,
            );
            verify_ots_signature(
                &self.payer_pubkey,
                TxDomain::Express,
                self.chain_id,
                &digest,
                &cp.payer_sig,
            )
            .map_err(|_| {
                TrillionMeshError::InvalidCheckpoint("WOTS+ checkpoint signature invalid")
            })?;

            self.last_checkpoint_seq = cp.seq;
            self.last_checkpoint_cumulative = cp.cumulative_paid;
            self.last_checkpoint_leaf = Some(cp.leaf_index);
            self.last_checkpoint = Some(cp.clone());
            self.checkpoints_verified = self
                .checkpoints_verified
                .checked_add(1)
                .ok_or(TrillionMeshError::ArithmeticOverflow("checkpoint verify overflow"))?;
        }

        // Burn payee's single-use OTP pad slot atomically on acceptance.
        zeroize_u128(&mut self.payee_pads[idx]);
        self.last_seq = tick.seq;
        self.cumulative_paid = tick.cumulative_paid;
        Ok(())
    }
}

/// Complete lock-free payer+payee pair for the Pure-IT `FastCwStreamLane` engine.
pub struct FastCwStreamLane {
    pub payer: FastCwPayerState,
    pub payee: FastCwPayeeState,
}

impl FastCwStreamLane {
    /// Open a fresh [`FastCwStreamLane`] with OS-random `SHAKE256`-expanded OTP pads and fresh
    /// payer/payee WOTS+ Merkle trees sized for `tape_capacity / checkpoint_interval` checkpoints
    /// plus a dedicated reserved close leaf.
    #[allow(clippy::too_many_arguments)]
    pub fn open(
        chain_id: u64,
        subnet_id: u32,
        asset_id: AssetId,
        channel_id: u64,
        deposit: u64,
        cheater_bond: u64,
        tape_capacity: usize,
        checkpoint_interval: u64,
    ) -> Result<Self, TrillionMeshError> {
        if channel_id >= (1u64 << 63) {
            return Err(TrillionMeshError::InvalidConfig(
                "channel_id must be < (1 << 63) to reserve MSB for slash nullifier domain separation",
            ));
        }
        if deposit == 0 || tape_capacity == 0 || checkpoint_interval == 0 {
            return Err(TrillionMeshError::InvalidConfig(
                "deposit, tape_capacity, and checkpoint_interval must be > 0",
            ));
        }
        deposit
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("deposit + cheater_bond overflow"))?;

        let expected_cps = (tape_capacity as u64) / checkpoint_interval;
        let needed_payer_leaves = u32::try_from(
            expected_cps
                .checked_add(3)
                .ok_or(TrillionMeshError::ArithmeticOverflow("leaf count overflow"))?,
        )
        .map_err(|_| TrillionMeshError::ArithmeticOverflow("leaf count u32 overflow"))?;
        let payer_height = select_tree_height(needed_payer_leaves)?;
        let (payer_seed, payer_tree) = generate_fresh_ots_keypair(payer_height)?;
        let (payee_seed, payee_tree) = generate_fresh_ots_keypair(MIN_TREE_HEIGHT)?;

        let payer_addr = payer_tree.public_key().root;
        let payee_addr = payee_tree.public_key().root;
        let pads = generate_fast_cw_otp_pads(
            chain_id,
            subnet_id,
            channel_id,
            &payer_addr,
            &payee_addr,
            tape_capacity,
        );

        Self::open_with_pre_shared_pads(
            chain_id,
            subnet_id,
            asset_id,
            channel_id,
            deposit,
            cheater_bond,
            checkpoint_interval,
            payer_seed,
            payer_tree,
            payee_seed,
            payee_tree,
            pads,
        )
    }

    /// Open a [`FastCwStreamLane`] using caller-supplied pre-shared OTP pads and WOTS+ trees.
    #[allow(clippy::too_many_arguments)]
    pub fn open_with_pre_shared_pads(
        chain_id: u64,
        subnet_id: u32,
        asset_id: AssetId,
        channel_id: u64,
        deposit: u64,
        cheater_bond: u64,
        checkpoint_interval: u64,
        payer_seed: OtsSecretSeed,
        payer_tree: OtsMerkleTree,
        payee_seed: OtsSecretSeed,
        payee_tree: OtsMerkleTree,
        pre_shared_pads: ZeroizeU128Vec,
    ) -> Result<Self, TrillionMeshError> {
        if channel_id >= (1u64 << 63) {
            return Err(TrillionMeshError::InvalidConfig(
                "channel_id must be < (1 << 63) to reserve MSB for slash nullifier domain separation",
            ));
        }
        if deposit == 0 || pre_shared_pads.is_empty() || checkpoint_interval == 0 {
            return Err(TrillionMeshError::InvalidConfig(
                "deposit, pads, and checkpoint_interval must be > 0",
            ));
        }
        deposit
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("deposit + cheater_bond overflow"))?;
        if pre_shared_pads.iter().any(|&p| p >= PRIME_P) {
            return Err(TrillionMeshError::InvalidConfig(
                "pre_shared_pads contains non-canonical field element",
            ));
        }

        let payer_pubkey = payer_tree.public_key();
        let payee_pubkey = payee_tree.public_key();
        let payer_max_leaves = 1u32
            .checked_shl(payer_pubkey.tree_height as u32)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payer tree leaves overflow"))?;
        let payee_max_leaves = 1u32
            .checked_shl(payee_pubkey.tree_height as u32)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payee tree leaves overflow"))?;
        let payer_close_reserved_leaf = payer_max_leaves
            .checked_sub(1)
            .ok_or(TrillionMeshError::InvalidConfig("empty payer OTS tree"))?;
        let payer_unilateral_close_reserved_leaf = payer_max_leaves
            .checked_sub(2)
            .ok_or(TrillionMeshError::InvalidConfig("payer OTS tree too small for reserved close leaves"))?;
        let payee_close_reserved_leaf = payee_max_leaves
            .checked_sub(1)
            .ok_or(TrillionMeshError::InvalidConfig("empty payee OTS tree"))?;

        let cw_r = random_nonzero_field_elem();
        let payee_pads = ZeroizeU128Vec::new(pre_shared_pads.to_vec());

        let payer = FastCwPayerState {
            chain_id,
            subnet_id,
            asset_id,
            channel_id,
            payer_addr: payer_pubkey.root,
            payee_addr: payee_pubkey.root,
            deposit,
            cheater_bond,
            checkpoint_interval,
            cw_r,
            payer_pads: pre_shared_pads,
            payer_tree,
            payer_seed,
            next_cp_leaf: 0,
            unilateral_close_reserved_leaf: payer_unilateral_close_reserved_leaf,
            unilateral_close_leaf_used: false,
            close_reserved_leaf: payer_close_reserved_leaf,
            last_emitted_seq: 0,
            last_emitted_cumulative: 0,
            checkpoints_signed: 0,
            closed: false,
        };
        let payee = FastCwPayeeState {
            chain_id,
            subnet_id,
            asset_id,
            channel_id,
            payer_addr: payer_pubkey.root,
            payee_addr: payee_pubkey.root,
            deposit,
            cheater_bond,
            checkpoint_interval,
            cw_r,
            payee_pads,
            payer_pubkey,
            payee_tree,
            payee_seed,
            payer_unilateral_close_reserved_leaf,
            payee_close_reserved_leaf,
            next_payee_unilateral_leaf: 0,
            last_seq: 0,
            cumulative_paid: 0,
            last_checkpoint_seq: 0,
            last_checkpoint_cumulative: 0,
            last_checkpoint_leaf: None,
            last_checkpoint: None,
            checkpoints_verified: 0,
            closed: false,
        };
        Ok(Self { payer, payee })
    }

    /// Execute one full payer-emit + anti-DCE barrier + payee-verify tick and return the verified
    /// 128-bit Carter-Wegman MAC tag for checksum accumulation.
    #[inline]
    pub fn emit_and_accept_tick(
        &mut self,
        next_seq: u64,
        new_cumulative: u64,
    ) -> Result<u128, TrillionMeshError> {
        let tick = self.payer.emit_tick(next_seq, new_cumulative)?;
        let tick = black_box(tick);
        self.payee.accept_tick(&tick)?;
        Ok(tick.cw_tag)
    }

    /// Cooperatively close the lane, compressing all off-chain ticks into ONE dual-WOTS+-signed
    /// [`NettedChannelClose`] ready for L1 turnstile settlement.
    pub fn cooperative_close(&mut self) -> Result<NettedChannelClose, TrillionMeshError> {
        if self.payer.closed || self.payee.closed {
            return Err(TrillionMeshError::ChannelClosed);
        }
        if self.payer.last_emitted_seq != self.payee.last_seq
            || self.payer.last_emitted_cumulative != self.payee.cumulative_paid
        {
            return Err(TrillionMeshError::InvalidCooperativeClose(
                "payer and payee stream states diverge",
            ));
        }
        let payee_payout = self.payee.cumulative_paid;
        let payer_refund = self
            .payee
            .deposit
            .checked_sub(payee_payout)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payer_refund underflow"))?;

        let close = NettedChannelClose::sign_both(
            self.payer.chain_id,
            self.payer.subnet_id,
            self.payer.asset_id,
            self.payer.channel_id,
            self.payee.last_seq,
            payee_payout,
            payer_refund,
            self.payee.last_seq,
            &self.payer.payer_tree,
            &self.payer.payer_seed,
            self.payer.close_reserved_leaf,
            &self.payee.payee_tree,
            &self.payee.payee_seed,
            self.payee.payee_close_reserved_leaf,
        )?;
        self.payer.closed = true;
        self.payee.closed = true;
        Ok(close)
    }
}

// ============================================================================
// 2. Real L2 -> L1 Netted Settlement Engine (`NettedL1SettlementHub`)
// ============================================================================

/// Single dual-WOTS+-signed cooperative L2 -> L1 netted channel close compressing `total_ticks_netted`
/// off-chain ticks into ONE L1 settlement delta (`payee_payout + payer_refund == deposit`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NettedChannelClose {
    pub chain_id: u64,
    pub subnet_id: u32,
    pub asset_id: AssetId,
    pub channel_id: u64,
    pub final_seq: u64,
    pub payee_payout: u64,
    pub payer_refund: u64,
    pub total_ticks_netted: u64,
    pub payer_pubkey: OtsPublicKey,
    pub payer_sig: OtsSignature,
    pub payee_pubkey: OtsPublicKey,
    pub payee_sig: OtsSignature,
}

impl NettedChannelClose {
    /// Canonical domain-separated `SHA3-256` digest co-signed by both payer and payee.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        subnet_id: u32,
        asset_id: &AssetId,
        channel_id: u64,
        payer_addr: &[u8; 32],
        payee_addr: &[u8; 32],
        final_seq: u64,
        payee_payout: u64,
        payer_refund: u64,
        total_ticks_netted: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(NETTED_CLOSE_DOMAIN);
        h.update(&chain_id.to_le_bytes());
        h.update(&subnet_id.to_le_bytes());
        h.update(asset_id);
        h.update(&channel_id.to_le_bytes());
        h.update(payer_addr);
        h.update(payee_addr);
        h.update(&final_seq.to_le_bytes());
        h.update(&payee_payout.to_le_bytes());
        h.update(&payer_refund.to_le_bytes());
        h.update(&total_ticks_netted.to_le_bytes());
        h.finalize()
    }

    /// Jointly sign a cooperative [`NettedChannelClose`] using both parties' WOTS+ Merkle trees.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_both(
        chain_id: u64,
        subnet_id: u32,
        asset_id: AssetId,
        channel_id: u64,
        final_seq: u64,
        payee_payout: u64,
        payer_refund: u64,
        total_ticks_netted: u64,
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        payer_leaf: u32,
        payee_tree: &OtsMerkleTree,
        payee_seed: &OtsSecretSeed,
        payee_leaf: u32,
    ) -> Result<Self, TrillionMeshError> {
        let payer_pubkey = payer_tree.public_key();
        let payee_pubkey = payee_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            subnet_id,
            &asset_id,
            channel_id,
            &payer_pubkey.root,
            &payee_pubkey.root,
            final_seq,
            payee_payout,
            payer_refund,
            total_ticks_netted,
        );
        let payer_sig = payer_tree.sign_leaf_raw(
            payer_seed,
            payer_leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        let payee_sig = payee_tree.sign_leaf_raw(
            payee_seed,
            payee_leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            subnet_id,
            asset_id,
            channel_id,
            final_seq,
            payee_payout,
            payer_refund,
            total_ticks_netted,
            payer_pubkey,
            payer_sig,
            payee_pubkey,
            payee_sig,
        })
    }

    /// Verify BOTH payer and payee WOTS+ Merkle signatures against the registered on-chain
    /// channel identities in constant time.
    pub fn verify_signatures(
        &self,
        expected_payer_addr: &[u8; 32],
        expected_payee_addr: &[u8; 32],
    ) -> Result<(), TrillionMeshError> {
        if !ct_eq_32(&self.payer_pubkey.root, expected_payer_addr)
            || !ct_eq_32(&self.payee_pubkey.root, expected_payee_addr)
        {
            return Err(TrillionMeshError::InvalidCooperativeClose(
                "close pubkey roots do not match registered channel parties",
            ));
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            self.subnet_id,
            &self.asset_id,
            self.channel_id,
            expected_payer_addr,
            expected_payee_addr,
            self.final_seq,
            self.payee_payout,
            self.payer_refund,
            self.total_ticks_netted,
        );
        verify_ots_signature(
            &self.payer_pubkey,
            TxDomain::Express,
            self.chain_id,
            &digest,
            &self.payer_sig,
        )
        .map_err(|_| TrillionMeshError::InvalidCooperativeClose("payer WOTS+ signature invalid"))?;
        verify_ots_signature(
            &self.payee_pubkey,
            TxDomain::Express,
            self.chain_id,
            &digest,
            &self.payee_sig,
        )
        .map_err(|_| TrillionMeshError::InvalidCooperativeClose("payee WOTS+ signature invalid"))?;
        Ok(())
    }
}

/// Explicit lane discriminator stored on [`RegisteredChannelEscrow`] (`CRIT-7`) so an
/// `ItStreamChannel` payer can NEVER hijack unilateral close through
/// `initiate_fast_cw_unilateral_close` (`cumulative_paid = 0`) and lock out `ChannelDisputeProof`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelLaneKind {
    ItStream,
    FastCw,
}

/// Registration tuple linking an active off-chain channel to its L1 turnstile escrow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChannelEscrowRegistration {
    pub channel_id: u64,
    pub lane_kind: ChannelLaneKind,
    pub payer_addr: [u8; 32],
    pub payee_addr: [u8; 32],
    pub payer_hash_anchor: [u8; 32],
    pub deposit: u64,
    pub cheater_bond: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PendingCooperativeClose {
    final_seq: u64,
    total_ticks_netted: u64,
    payee_payout: u64,
    payer_refund: u64,
    nullifier: TeleportNullifier,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PendingUnilateralExit {
    claim: UnilateralCloseClaim,
    nullifier: TeleportNullifier,
    initiated_secs: u64,
    ready_at_secs: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PendingFastCwUnilateralExit {
    checkpoint: FastCwCheckpoint,
    payer_initiated_slashable: bool,
    nullifier: TeleportNullifier,
    initiated_secs: u64,
    ready_at_secs: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PendingSlashExit {
    final_seq: u64,
    slash_payout: u64,
    nullifier: TeleportNullifier,
    ready_at_secs: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct RegisteredChannelEscrow {
    lane_kind: ChannelLaneKind,
    payer_addr: [u8; 32],
    payee_addr: [u8; 32],
    payer_hash_anchor: [u8; 32],
    deposit: u64,
    cheater_bond: u64,
    pending_cooperative: Option<PendingCooperativeClose>,
    pending_unilateral: Option<PendingUnilateralExit>,
    pending_fast_cw_unilateral: Option<PendingFastCwUnilateralExit>,
    pending_slash: Option<PendingSlashExit>,
    settled: bool,
}

impl RegisteredChannelEscrow {
    #[inline]
    fn has_pending_exit(&self) -> bool {
        self.pending_cooperative.is_some()
            || self.pending_unilateral.is_some()
            || self.pending_fast_cw_unilateral.is_some()
            || self.pending_slash.is_some()
    }
}

/// Finalized L1 settlement receipt returned by [`NettedL1SettlementHub`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NettedSettlementReceipt {
    pub channel_id: u64,
    pub final_seq: u64,
    pub total_ticks_netted: u64,
    pub payee_payout: u64,
    pub payer_refund: u64,
    pub cheater_bond_returned_to_payer: u64,
    pub slashed_cheater: bool,
    pub exit_nullifier: TeleportNullifier,
    pub finalized_at_secs: u64,
}

/// Real L2 -> L1 Netted Settlement Engine backed by Ring 0 [`SubnetAssetTurnstile`].
///
/// Enforces:
/// - `gross_withdrawn <= gross_deposited` on every exit via `SubnetAssetTurnstile`,
/// - `T_maturity` exit window before funds leave escrow,
/// - `TeleportNullifier` deduplication and anti-replay,
/// - 100% exact balance conservation (`sum(settled_balances) + escrowed == sum(initial_deposits)`),
/// - Live Byzantine stale-close dispute defense with `< 3.5 KB` `ChannelDisputeProof` slashing.
pub struct NettedL1SettlementHub<
    const MAX_PENDING: usize = 64,
    const MAX_NULLIFIERS: usize = 512,
> {
    chain_id: u64,
    turnstile: Box<SubnetAssetTurnstile<MAX_PENDING, MAX_NULLIFIERS>>,
    escrows: BTreeMap<u64, RegisteredChannelEscrow>,
    settled_balances: BTreeMap<[u8; 32], u64>,
    total_initial_deposits: u64,
    total_ticks_netted: u64,
    total_channels_settled: u64,
    total_cheaters_slashed: u64,
}

impl<const MAX_PENDING: usize, const MAX_NULLIFIERS: usize>
    NettedL1SettlementHub<MAX_PENDING, MAX_NULLIFIERS>
{
    /// Create a fresh L1 netted settlement hub anchored to `(chain_id, subnet_id, asset_id)`.
    pub fn new(chain_id: u64, subnet_id: u32, asset_id: AssetId, maturity_secs: u64) -> Self {
        Self {
            chain_id,
            turnstile: Box::new(SubnetAssetTurnstile::new(subnet_id, asset_id, maturity_secs)),
            escrows: BTreeMap::new(),
            settled_balances: BTreeMap::new(),
            total_initial_deposits: 0,
            total_ticks_netted: 0,
            total_channels_settled: 0,
            total_cheaters_slashed: 0,
        }
    }

    #[inline]
    pub fn turnstile(&self) -> &SubnetAssetTurnstile<MAX_PENDING, MAX_NULLIFIERS> {
        &self.turnstile
    }

    #[cfg(test)]
    pub(crate) fn turnstile_mut(&mut self) -> &mut SubnetAssetTurnstile<MAX_PENDING, MAX_NULLIFIERS> {
        &mut self.turnstile
    }

    #[inline]
    pub const fn total_initial_deposits(&self) -> u64 {
        self.total_initial_deposits
    }

    #[inline]
    pub const fn total_ticks_netted(&self) -> u64 {
        self.total_ticks_netted
    }

    #[inline]
    pub const fn total_channels_settled(&self) -> u64 {
        self.total_channels_settled
    }

    #[inline]
    pub const fn total_cheaters_slashed(&self) -> u64 {
        self.total_cheaters_slashed
    }

    #[inline]
    pub fn balance_of(&self, addr: &[u8; 32]) -> u64 {
        self.settled_balances.get(addr).copied().unwrap_or(0)
    }

    fn precheck_credit_one(&self, addr: [u8; 32], amount: u64) -> Result<(), TrillionMeshError> {
        if amount == 0 {
            return Ok(());
        }
        let current = self.settled_balances.get(&addr).copied().unwrap_or(0);
        current
            .checked_add(amount)
            .ok_or(TrillionMeshError::ArithmeticOverflow("settled balance overflow"))?;
        Ok(())
    }

    fn precheck_credit_two(
        &self,
        addr_a: [u8; 32],
        amount_a: u64,
        addr_b: [u8; 32],
        amount_b: u64,
    ) -> Result<(), TrillionMeshError> {
        if ct_eq_32(&addr_a, &addr_b) {
            let combined = amount_a
                .checked_add(amount_b)
                .ok_or(TrillionMeshError::ArithmeticOverflow("combined settled credit overflow"))?;
            self.precheck_credit_one(addr_a, combined)
        } else {
            self.precheck_credit_one(addr_a, amount_a)?;
            self.precheck_credit_one(addr_b, amount_b)
        }
    }

    /// Pre-validate EVERY [`SubnetAssetTurnstile::initiate_exit`] precondition strictly BEFORE
    /// calling `cancel_pending_exit` (`H-10`), guaranteeing a failed dispute can NEVER burn
    /// `pending_nullifier` while leaving the channel escrow stuck with a dangling pending exit.
    fn prevalidate_cancel_and_initiate_slash(
        &mut self,
        pending_nullifier: TeleportNullifier,
        pending_amount: u64,
        slash_nullifier: TeleportNullifier,
        slash_payout: u64,
        contest_secs: u64,
    ) -> Result<(), TrillionMeshError> {
        if self.turnstile.is_frozen() {
            return Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::SubnetFrozen(self.turnstile.subnet_id()),
            ));
        }
        if slash_payout == 0 {
            return Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ZeroAmount,
            ));
        }
        if contest_secs < self.turnstile.min_accepted_secs() {
            return Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ExpiredExitWindow {
                    initiated_secs: contest_secs,
                    min_accepted_secs: self.turnstile.min_accepted_secs(),
                },
            ));
        }
        if contest_secs
            .checked_add(self.turnstile.maturity_secs())
            .is_none()
        {
            return Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ArithmeticOverflow,
            ));
        }
        if !self.turnstile.is_nullifier_pending(&pending_nullifier) {
            return Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::PendingExitNotFound,
            ));
        }
        if slash_nullifier.ct_eq(&pending_nullifier)
            || self.turnstile.is_nullifier_spent(&slash_nullifier)
            || self.turnstile.is_nullifier_pending(&slash_nullifier)
        {
            return Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::DuplicateNullifier,
            ));
        }
        let post_cancel_reserved = self
            .turnstile
            .pending_reserved()
            .checked_sub(pending_amount)
            .ok_or(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::InvariantViolation,
            ))?;
        let post_slash_reserved = post_cancel_reserved
            .checked_add(slash_payout)
            .ok_or(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ArithmeticOverflow,
            ))?;
        if post_slash_reserved > self.turnstile.escrowed_balance() {
            return Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::TurnstileOverdraw,
            ));
        }
        // `cancel_pending_exit(..., true)` moves 1 slot from `pending_count` to `spent_count`,
        // leaving `spent_count + pending_count` unchanged; the subsequent `initiate_exit` needs
        // `spent_count + pending_count < MAX_NULLIFIERS`.
        if self
            .turnstile
            .spent_nullifier_count()
            .saturating_add(self.turnstile.pending_count())
            >= MAX_NULLIFIERS
        {
            let _ = self.turnstile.prune_expired_nullifiers(contest_secs);
            if self
                .turnstile
                .spent_nullifier_count()
                .saturating_add(self.turnstile.pending_count())
                >= MAX_NULLIFIERS
            {
                return Err(TrillionMeshError::Turnstile(
                    MultiAssetTurnstileError::NullifierTableFull,
                ));
            }
        }
        Ok(())
    }

    fn credit_balance(&mut self, addr: [u8; 32], amount: u64) -> Result<(), TrillionMeshError> {
        if amount == 0 {
            return Ok(());
        }
        let current = self.settled_balances.get(&addr).copied().unwrap_or(0);
        let updated = current
            .checked_add(amount)
            .ok_or(TrillionMeshError::ArithmeticOverflow("settled balance overflow"))?;
        self.settled_balances.insert(addr, updated);
        Ok(())
    }

    /// Lock a channel's `deposit + cheater_bond` into the L1 [`SubnetAssetTurnstile`] escrow.
    pub fn register_channel_escrow(
        &mut self,
        reg: ChannelEscrowRegistration,
    ) -> Result<(), TrillionMeshError> {
        // H-05: Reserve bit 63 exclusively for slash_exit_seq = channel_id | (1 << 63) so a
        // slash exit nullifier can NEVER collide with another channel's cooperative/unilateral exit.
        if reg.channel_id >= (1u64 << 63) {
            return Err(TrillionMeshError::InvalidConfig(
                "channel_id must be < (1 << 63) to prevent slash nullifier collision",
            ));
        }
        if reg.deposit == 0 {
            return Err(TrillionMeshError::InvalidConfig("channel deposit must be > 0"));
        }
        if self.escrows.contains_key(&reg.channel_id) {
            return Err(TrillionMeshError::ChannelAlreadyRegistered(reg.channel_id));
        }
        let total_lock = reg
            .deposit
            .checked_add(reg.cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("deposit + cheater_bond overflow"))?;
        let new_total_deposits = self
            .total_initial_deposits
            .checked_add(total_lock)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_initial_deposits overflow"))?;

        self.turnstile.deposit(total_lock)?;
        self.total_initial_deposits = new_total_deposits;
        self.escrows.insert(
            reg.channel_id,
            RegisteredChannelEscrow {
                lane_kind: reg.lane_kind,
                payer_addr: reg.payer_addr,
                payee_addr: reg.payee_addr,
                payer_hash_anchor: reg.payer_hash_anchor,
                deposit: reg.deposit,
                cheater_bond: reg.cheater_bond,
                pending_cooperative: None,
                pending_unilateral: None,
                pending_fast_cw_unilateral: None,
                pending_slash: None,
                settled: false,
            },
        );
        Ok(())
    }

    /// Verify a dual-WOTS+-signed [`NettedChannelClose`] and queue its exit in `SubnetAssetTurnstile`.
    pub fn initiate_cooperative_close(
        &mut self,
        close: &NettedChannelClose,
        initiated_secs: u64,
    ) -> Result<TeleportNullifier, TrillionMeshError> {
        if close.chain_id != self.chain_id
            || close.subnet_id != self.turnstile.subnet_id()
            || !ct_eq_32(&close.asset_id, &self.turnstile.asset_id())
        {
            return Err(TrillionMeshError::InvalidCooperativeClose(
                "close domain (chain/subnet/asset) mismatch",
            ));
        }
        let escrow = self
            .escrows
            .get(&close.channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(close.channel_id))?;
        if escrow.settled {
            return Err(TrillionMeshError::ChannelAlreadySettled(close.channel_id));
        }
        if escrow.has_pending_exit() {
            return Err(TrillionMeshError::PendingExitExists(close.channel_id));
        }
        close.verify_signatures(&escrow.payer_addr, &escrow.payee_addr)?;

        let sum_split = close
            .payee_payout
            .checked_add(close.payer_refund)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payout + refund overflow"))?;
        if sum_split != escrow.deposit {
            return Err(TrillionMeshError::InvalidCooperativeClose(
                "payee_payout + payer_refund does not equal registered deposit",
            ));
        }
        let total_release = escrow
            .deposit
            .checked_add(escrow.cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("deposit + cheater_bond overflow"))?;

        let nullifier = TeleportNullifier::derive(
            self.chain_id,
            self.turnstile.subnet_id(),
            &self.turnstile.asset_id(),
            close.channel_id,
            &escrow.payee_addr,
            total_release,
        );
        self.turnstile
            .initiate_exit(nullifier, total_release, initiated_secs)?;

        let escrow_mut = self
            .escrows
            .get_mut(&close.channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(close.channel_id))?;
        escrow_mut.pending_cooperative = Some(PendingCooperativeClose {
            final_seq: close.final_seq,
            total_ticks_netted: close.total_ticks_netted,
            payee_payout: close.payee_payout,
            payer_refund: close.payer_refund,
            nullifier,
        });
        Ok(nullifier)
    }

    /// Finalize a queued cooperative close once `now_secs >= initiated_secs + T_maturity`.
    pub fn finalize_cooperative_close(
        &mut self,
        channel_id: u64,
        now_secs: u64,
    ) -> Result<NettedSettlementReceipt, TrillionMeshError> {
        let (payer_addr, payee_addr, expected_release, cheater_bond, pending) = {
            let escrow = self
                .escrows
                .get(&channel_id)
                .ok_or(TrillionMeshError::ChannelNotRegistered(channel_id))?;
            if escrow.settled {
                return Err(TrillionMeshError::ChannelAlreadySettled(channel_id));
            }
            let pending = escrow
                .pending_cooperative
                .clone()
                .ok_or(TrillionMeshError::NoPendingExit(channel_id))?;
            let expected_release = escrow
                .deposit
                .checked_add(escrow.cheater_bond)
                .ok_or(TrillionMeshError::ArithmeticOverflow("release sum overflow"))?;
            (
                escrow.payer_addr,
                escrow.payee_addr,
                expected_release,
                escrow.cheater_bond,
                pending,
            )
        };

        // M-07: Pre-validate ALL post-release arithmetic & balance additions strictly BEFORE
        // calling `turnstile.finalize_exit` so turnstile state can never diverge on overflow.
        let payer_total = pending
            .payer_refund
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payer_total overflow"))?;
        self.precheck_credit_two(payee_addr, pending.payee_payout, payer_addr, payer_total)?;
        let new_total_ticks = self
            .total_ticks_netted
            .checked_add(pending.total_ticks_netted)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_ticks_netted overflow"))?;
        let new_total_settled = self
            .total_channels_settled
            .checked_add(1)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_channels_settled overflow"))?;

        let released = self.turnstile.finalize_exit(pending.nullifier, now_secs)?;
        if released != expected_release {
            return Err(TrillionMeshError::ConservationViolation {
                expected_deposits: expected_release,
                actual_total: released,
            });
        }

        self.credit_balance(payee_addr, pending.payee_payout)?;
        self.credit_balance(payer_addr, payer_total)?;

        let escrow_mut = self
            .escrows
            .get_mut(&channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(channel_id))?;
        escrow_mut.pending_cooperative = None;
        escrow_mut.settled = true;

        self.total_ticks_netted = new_total_ticks;
        self.total_channels_settled = new_total_settled;

        self.verify_conservation()?;

        Ok(NettedSettlementReceipt {
            channel_id,
            final_seq: pending.final_seq,
            total_ticks_netted: pending.total_ticks_netted,
            payee_payout: pending.payee_payout,
            payer_refund: pending.payer_refund,
            cheater_bond_returned_to_payer: cheater_bond,
            slashed_cheater: false,
            exit_nullifier: pending.nullifier,
            finalized_at_secs: now_secs,
        })
    }

    /// Settle an entire batch of dual-WOTS+-signed [`NettedChannelClose`] records through
    /// [`SubnetAssetTurnstile`], respecting `MAX_PENDING` capacity and `T_maturity` windows,
    /// and checking 100% exact balance conservation across all channels.
    pub fn settle_cooperative_batch(
        &mut self,
        closes: &[NettedChannelClose],
        initiated_secs: u64,
    ) -> Result<Vec<NettedSettlementReceipt>, TrillionMeshError> {
        let maturity = self.turnstile.maturity_secs();
        let finalize_secs = initiated_secs
            .checked_add(maturity)
            .ok_or(TrillionMeshError::ArithmeticOverflow("finalize_secs overflow"))?;
        let chunk_size = MAX_PENDING.max(1);
        let mut receipts = Vec::with_capacity(closes.len());

        for chunk in closes.chunks(chunk_size) {
            for close in chunk {
                self.initiate_cooperative_close(close, initiated_secs)?;
            }
            for close in chunk {
                receipts.push(self.finalize_cooperative_close(close.channel_id, finalize_secs)?);
            }
        }
        self.verify_conservation()?;
        Ok(receipts)
    }

    /// Directly exercise [`SubnetAssetTurnstile::initiate_exit`] to test turnstile containment
    /// against unbacked over-withdrawals or duplicate nullifiers (strictly `#[cfg(test)]`, H-05).
    #[cfg(test)]
    pub(crate) fn attempt_raw_turnstile_exit(
        &mut self,
        exit_seq: u64,
        recipient: [u8; 32],
        amount: u64,
        initiated_secs: u64,
    ) -> Result<TeleportNullifier, TrillionMeshError> {
        let nullifier = TeleportNullifier::derive(
            self.chain_id,
            self.turnstile.subnet_id(),
            &self.turnstile.asset_id(),
            exit_seq,
            &recipient,
            amount,
        );
        self.turnstile
            .initiate_exit(nullifier, amount, initiated_secs)?;
        Ok(nullifier)
    }

    /// Queue a payer-signed unilateral close claim on L1, locking the channel's escrow into a
    /// pending exit for the `T_maturity` challenge window.
    pub fn initiate_unilateral_close_claim(
        &mut self,
        claim: UnilateralCloseClaim,
        initiated_secs: u64,
    ) -> Result<TeleportNullifier, TrillionMeshError> {
        let escrow = self
            .escrows
            .get(&claim.channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(claim.channel_id))?;
        // CRIT-7: Strictly isolate ItStreamChannel unilateral close from FastCwStreamLane escrows.
        if escrow.lane_kind != ChannelLaneKind::ItStream {
            return Err(TrillionMeshError::InvalidDisputeProof(
                "channel escrow lane_kind mismatch: expected ChannelLaneKind::ItStream",
            ));
        }
        if escrow.settled {
            return Err(TrillionMeshError::ChannelAlreadySettled(claim.channel_id));
        }
        if escrow.has_pending_exit() {
            return Err(TrillionMeshError::PendingExitExists(claim.channel_id));
        }
        if claim.stale_cumulative > escrow.deposit {
            return Err(TrillionMeshError::DepositExceeded {
                cumulative: claim.stale_cumulative,
                deposit: escrow.deposit,
            });
        }
        if !claim.verify_anchor(&escrow.payer_addr, &escrow.payer_hash_anchor) {
            return Err(TrillionMeshError::InvalidDisputeProof(
                "unilateral close claim failed payer WOTS+ anchor verification",
            ));
        }
        let total_lock = escrow
            .deposit
            .checked_add(escrow.cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("deposit + cheater_bond overflow"))?;
        let ready_at_secs = initiated_secs
            .checked_add(self.turnstile.maturity_secs())
            .ok_or(TrillionMeshError::ArithmeticOverflow("unilateral ready_at_secs overflow"))?;
        let nullifier = TeleportNullifier::derive(
            self.chain_id,
            self.turnstile.subnet_id(),
            &self.turnstile.asset_id(),
            claim.channel_id,
            &escrow.payer_addr,
            total_lock,
        );
        self.turnstile
            .initiate_exit(nullifier, total_lock, initiated_secs)?;

        let escrow_mut = self
            .escrows
            .get_mut(&claim.channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(claim.channel_id))?;
        escrow_mut.pending_unilateral = Some(PendingUnilateralExit {
            claim,
            nullifier,
            initiated_secs,
            ready_at_secs,
        });
        Ok(nullifier)
    }

    /// Attempt to finalize an active unilateral close claim once `T_maturity` has elapsed.
    pub fn finalize_unilateral_close_claim(
        &mut self,
        channel_id: u64,
        now_secs: u64,
    ) -> Result<NettedSettlementReceipt, TrillionMeshError> {
        let (payer_addr, payee_addr, deposit, cheater_bond, pending) = {
            let escrow = self
                .escrows
                .get(&channel_id)
                .ok_or(TrillionMeshError::ChannelNotRegistered(channel_id))?;
            if escrow.lane_kind != ChannelLaneKind::ItStream {
                return Err(TrillionMeshError::InvalidDisputeProof(
                    "channel escrow lane_kind mismatch: expected ChannelLaneKind::ItStream",
                ));
            }
            if escrow.settled {
                return Err(TrillionMeshError::ChannelAlreadySettled(channel_id));
            }
            let pending = escrow
                .pending_unilateral
                .ok_or(TrillionMeshError::NoPendingExit(channel_id))?;
            (
                escrow.payer_addr,
                escrow.payee_addr,
                escrow.deposit,
                escrow.cheater_bond,
                pending,
            )
        };

        // M-07: Pre-validate ALL post-release arithmetic & balance additions strictly BEFORE
        // calling `turnstile.finalize_exit`.
        let expected_release = deposit
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("unilateral release overflow"))?;
        let payee_payout = pending.claim.stale_cumulative;
        let payer_refund = deposit
            .checked_sub(payee_payout)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payer_refund underflow"))?;
        let payer_total = payer_refund
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payer_total overflow"))?;
        self.precheck_credit_two(payee_addr, payee_payout, payer_addr, payer_total)?;
        let new_total_ticks = self
            .total_ticks_netted
            .checked_add(pending.claim.stale_seq)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_ticks_netted overflow"))?;
        let new_total_settled = self
            .total_channels_settled
            .checked_add(1)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_channels_settled overflow"))?;

        let released = self.turnstile.finalize_exit(pending.nullifier, now_secs)?;
        if released != expected_release {
            return Err(TrillionMeshError::ConservationViolation {
                expected_deposits: expected_release,
                actual_total: released,
            });
        }
        self.credit_balance(payee_addr, payee_payout)?;
        self.credit_balance(payer_addr, payer_total)?;

        let escrow_mut = self
            .escrows
            .get_mut(&channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(channel_id))?;
        escrow_mut.pending_unilateral = None;
        escrow_mut.settled = true;

        self.total_ticks_netted = new_total_ticks;
        self.total_channels_settled = new_total_settled;
        self.verify_conservation()?;

        Ok(NettedSettlementReceipt {
            channel_id,
            final_seq: pending.claim.stale_seq,
            total_ticks_netted: pending.claim.stale_seq,
            payee_payout,
            payer_refund,
            cheater_bond_returned_to_payer: cheater_bond,
            slashed_cheater: false,
            exit_nullifier: pending.nullifier,
            finalized_at_secs: now_secs,
        })
    }

    /// Live Byzantine stale-close dispute defense: verifies a compact `< 3.5 KB`
    /// [`ChannelDisputeProof`] against the REGISTERED on-chain `payer_hash_anchor` strictly
    /// BEFORE `pending.ready_at_secs`, cancels and burns the cheater's stale pending exit
    /// nullifier, and queues a 100% slash exit at real `contest_secs` (`T_maturity` enforced via
    /// [`Self::finalize_slash_exit`], M-03).
    pub fn contest_stale_close_with_proof(
        &mut self,
        proof: &ChannelDisputeProof,
        expected_r: u128,
        expected_pad_for_newer: u128,
        contest_secs: u64,
    ) -> Result<TeleportNullifier, TrillionMeshError> {
        let compact = proof.to_compact_fraud_bytes();
        if compact.len() > MAX_DISPUTE_PROOF_BYTES || compact.len() > CHANNEL_DISPUTE_PROOF_MAX_BYTES
        {
            return Err(TrillionMeshError::DisputeProofTooLarge {
                actual: compact.len(),
                max: MAX_DISPUTE_PROOF_BYTES.min(CHANNEL_DISPUTE_PROOF_MAX_BYTES),
            });
        }
        if ChannelDisputeProof::from_compact_fraud_bytes(&compact) != Some(*proof) {
            return Err(TrillionMeshError::InvalidDisputeProof(
                "dispute proof failed canonical compact round-trip",
            ));
        }

        let (payee_addr, deposit, cheater_bond, pending) = {
            let escrow = self
                .escrows
                .get(&proof.channel_id)
                .ok_or(TrillionMeshError::ChannelNotRegistered(proof.channel_id))?;
            if escrow.lane_kind != ChannelLaneKind::ItStream {
                return Err(TrillionMeshError::InvalidDisputeProof(
                    "channel escrow lane_kind mismatch: expected ChannelLaneKind::ItStream",
                ));
            }
            if escrow.settled {
                return Err(TrillionMeshError::ChannelAlreadySettled(proof.channel_id));
            }
            let pending = escrow
                .pending_unilateral
                .ok_or(TrillionMeshError::NoPendingExit(proof.channel_id))?;
            // M-03 & L-04: Enforce dispute strictly within `[pending.initiated_secs, pending.ready_at_secs)`.
            if contest_secs < pending.initiated_secs {
                return Err(TrillionMeshError::Turnstile(
                    MultiAssetTurnstileError::ExpiredExitWindow {
                        initiated_secs: contest_secs,
                        min_accepted_secs: pending.initiated_secs,
                    },
                ));
            }
            if contest_secs >= pending.ready_at_secs {
                return Err(TrillionMeshError::DisputeWindowExpired {
                    contest_secs,
                    ready_at_secs: pending.ready_at_secs,
                });
            }
            if !ct_eq_32(&proof.cheater_addr, &escrow.payer_addr)
                || proof.stale_close_claim != pending.claim
            {
                return Err(TrillionMeshError::InvalidDisputeProof(
                    "dispute proof does not match registered cheater or pending unilateral claim",
                ));
            }
            // Strictly verify against REGISTERED on-chain `escrow.payer_hash_anchor`.
            if !proof.verify_dispute(expected_r, expected_pad_for_newer, &escrow.payer_hash_anchor) {
                return Err(TrillionMeshError::InvalidDisputeProof(
                    "ChannelDisputeProof cryptographic verification failed",
                ));
            }
            (
                escrow.payee_addr,
                escrow.deposit,
                escrow.cheater_bond,
                pending,
            )
        };

        let slash_payout = deposit
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("slash_payout overflow"))?;
        let ready_at_secs = contest_secs
            .checked_add(self.turnstile.maturity_secs())
            .ok_or(TrillionMeshError::ArithmeticOverflow("slash ready_at_secs overflow"))?;
        // H-05: channel_id < (1 << 63) guarantees slash_exit_seq never collides with regular closes.
        let slash_exit_seq = proof.channel_id | (1u64 << 63);
        let slash_nullifier = TeleportNullifier::derive(
            self.chain_id,
            self.turnstile.subnet_id(),
            &self.turnstile.asset_id(),
            slash_exit_seq,
            &payee_addr,
            slash_payout,
        );

        // H-10: Pre-validate EVERY `initiate_exit` precondition strictly BEFORE cancelling
        // `pending.nullifier` so a failed dispute can never leave `pending_unilateral` stuck.
        self.prevalidate_cancel_and_initiate_slash(
            pending.nullifier,
            slash_payout,
            slash_nullifier,
            slash_payout,
            contest_secs,
        )?;

        // Cancel the cheater's pending exit and permanently burn the stale nullifier!
        self.turnstile.cancel_pending_exit(pending.nullifier, true)?;
        // M-03: Queue slash exit at real `contest_secs` without bypassing `T_maturity`.
        self.turnstile
            .initiate_exit(slash_nullifier, slash_payout, contest_secs)?;

        let escrow_mut = self
            .escrows
            .get_mut(&proof.channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(proof.channel_id))?;
        escrow_mut.pending_unilateral = None;
        escrow_mut.pending_slash = Some(PendingSlashExit {
            final_seq: proof.newer_seq,
            slash_payout,
            nullifier: slash_nullifier,
            ready_at_secs,
        });

        self.verify_conservation()?;
        Ok(slash_nullifier)
    }

    /// Finalize a queued 100% slash exit once real `now_secs >= contest_secs + T_maturity` (M-03).
    pub fn finalize_slash_exit(
        &mut self,
        channel_id: u64,
        now_secs: u64,
    ) -> Result<NettedSettlementReceipt, TrillionMeshError> {
        let (payee_addr, pending) = {
            let escrow = self
                .escrows
                .get(&channel_id)
                .ok_or(TrillionMeshError::ChannelNotRegistered(channel_id))?;
            if escrow.settled {
                return Err(TrillionMeshError::ChannelAlreadySettled(channel_id));
            }
            let pending = escrow
                .pending_slash
                .ok_or(TrillionMeshError::NoPendingExit(channel_id))?;
            (escrow.payee_addr, pending)
        };

        // M-07: Pre-validate ALL post-release arithmetic & balance additions strictly BEFORE
        // calling `turnstile.finalize_exit`.
        self.precheck_credit_one(payee_addr, pending.slash_payout)?;
        let new_total_ticks = self
            .total_ticks_netted
            .checked_add(pending.final_seq)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_ticks_netted overflow"))?;
        let new_total_settled = self
            .total_channels_settled
            .checked_add(1)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_channels_settled overflow"))?;
        let new_total_slashed = self
            .total_cheaters_slashed
            .checked_add(1)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_cheaters_slashed overflow"))?;

        let released = self.turnstile.finalize_exit(pending.nullifier, now_secs)?;
        if released != pending.slash_payout {
            return Err(TrillionMeshError::ConservationViolation {
                expected_deposits: pending.slash_payout,
                actual_total: released,
            });
        }

        // 100% slashing: honest payee receives full deposit + cheater bond; cheater gets 0.
        self.credit_balance(payee_addr, pending.slash_payout)?;

        let escrow_mut = self
            .escrows
            .get_mut(&channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(channel_id))?;
        escrow_mut.pending_slash = None;
        escrow_mut.settled = true;

        self.total_ticks_netted = new_total_ticks;
        self.total_channels_settled = new_total_settled;
        self.total_cheaters_slashed = new_total_slashed;

        self.verify_conservation()?;

        let _ = pending.ready_at_secs;
        Ok(NettedSettlementReceipt {
            channel_id,
            final_seq: pending.final_seq,
            total_ticks_netted: pending.final_seq,
            payee_payout: pending.slash_payout,
            payer_refund: 0,
            cheater_bond_returned_to_payer: 0,
            slashed_cheater: true,
            exit_nullifier: pending.nullifier,
            finalized_at_secs: now_secs,
        })
    }

    /// Queue a unilateral close for a [`FastCwStreamLane`] backed by a payer-signed WOTS+
    /// [`FastCwCheckpoint`], giving payees a trustless L1 exit if the payer stops cooperating (M-03).
    pub fn initiate_fast_cw_unilateral_close(
        &mut self,
        claim: &FastCwUnilateralCloseClaim,
        initiated_secs: u64,
    ) -> Result<TeleportNullifier, TrillionMeshError> {
        let escrow = self
            .escrows
            .get(&claim.channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(claim.channel_id))?;
        // CRIT-7: Forbid cross-lane unilateral close hijacking of an ItStreamChannel escrow!
        if escrow.lane_kind != ChannelLaneKind::FastCw {
            return Err(TrillionMeshError::InvalidCheckpoint(
                "channel escrow lane_kind mismatch: expected ChannelLaneKind::FastCw",
            ));
        }
        if escrow.settled {
            return Err(TrillionMeshError::ChannelAlreadySettled(claim.channel_id));
        }
        if escrow.has_pending_exit() {
            return Err(TrillionMeshError::PendingExitExists(claim.channel_id));
        }
        claim.verify(
            self.chain_id,
            self.turnstile.subnet_id(),
            &escrow.payer_addr,
            &escrow.payee_addr,
            escrow.deposit,
        )?;
        let total_lock = escrow
            .deposit
            .checked_add(escrow.cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("deposit + cheater_bond overflow"))?;
        let ready_at_secs = initiated_secs
            .checked_add(self.turnstile.maturity_secs())
            .ok_or(TrillionMeshError::ArithmeticOverflow("fast_cw ready_at_secs overflow"))?;
        let nullifier = TeleportNullifier::derive(
            self.chain_id,
            self.turnstile.subnet_id(),
            &self.turnstile.asset_id(),
            claim.channel_id,
            &escrow.payee_addr,
            total_lock,
        );
        self.turnstile
            .initiate_exit(nullifier, total_lock, initiated_secs)?;

        let escrow_mut = self
            .escrows
            .get_mut(&claim.channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(claim.channel_id))?;
        escrow_mut.pending_fast_cw_unilateral = Some(PendingFastCwUnilateralExit {
            checkpoint: claim.checkpoint.clone(),
            payer_initiated_slashable: claim.payer_close_intent.is_some(),
            nullifier,
            initiated_secs,
            ready_at_secs,
        });
        Ok(nullifier)
    }

    /// Finalize an uncontested [`FastCwStreamLane`] unilateral close once `T_maturity` elapses (M-03).
    pub fn finalize_fast_cw_unilateral_close(
        &mut self,
        channel_id: u64,
        now_secs: u64,
    ) -> Result<NettedSettlementReceipt, TrillionMeshError> {
        let (payer_addr, payee_addr, deposit, cheater_bond, pending) = {
            let escrow = self
                .escrows
                .get(&channel_id)
                .ok_or(TrillionMeshError::ChannelNotRegistered(channel_id))?;
            if escrow.lane_kind != ChannelLaneKind::FastCw {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "channel escrow lane_kind mismatch: expected ChannelLaneKind::FastCw",
                ));
            }
            if escrow.settled {
                return Err(TrillionMeshError::ChannelAlreadySettled(channel_id));
            }
            let pending = escrow
                .pending_fast_cw_unilateral
                .clone()
                .ok_or(TrillionMeshError::NoPendingExit(channel_id))?;
            (
                escrow.payer_addr,
                escrow.payee_addr,
                escrow.deposit,
                escrow.cheater_bond,
                pending,
            )
        };

        // M-07: Pre-validate ALL post-release arithmetic & balance additions strictly BEFORE
        // calling `turnstile.finalize_exit`.
        let expected_release = deposit
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("fast_cw release overflow"))?;
        let payee_payout = pending.checkpoint.cumulative_paid;
        let payer_refund = deposit
            .checked_sub(payee_payout)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payer_refund underflow"))?;
        let payer_total = payer_refund
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("payer_total overflow"))?;
        self.precheck_credit_two(payee_addr, payee_payout, payer_addr, payer_total)?;
        let new_total_ticks = self
            .total_ticks_netted
            .checked_add(pending.checkpoint.seq)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_ticks_netted overflow"))?;
        let new_total_settled = self
            .total_channels_settled
            .checked_add(1)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_channels_settled overflow"))?;

        let released = self.turnstile.finalize_exit(pending.nullifier, now_secs)?;
        if released != expected_release {
            return Err(TrillionMeshError::ConservationViolation {
                expected_deposits: expected_release,
                actual_total: released,
            });
        }

        self.credit_balance(payee_addr, payee_payout)?;
        self.credit_balance(payer_addr, payer_total)?;

        let escrow_mut = self
            .escrows
            .get_mut(&channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(channel_id))?;
        escrow_mut.pending_fast_cw_unilateral = None;
        escrow_mut.settled = true;

        self.total_ticks_netted = new_total_ticks;
        self.total_channels_settled = new_total_settled;
        self.verify_conservation()?;

        let _ = pending.ready_at_secs;
        Ok(NettedSettlementReceipt {
            channel_id,
            final_seq: pending.checkpoint.seq,
            total_ticks_netted: pending.checkpoint.seq,
            payee_payout,
            payer_refund,
            cheater_bond_returned_to_payer: cheater_bond,
            slashed_cheater: false,
            exit_nullifier: pending.nullifier,
            finalized_at_secs: now_secs,
        })
    }

    /// Contest a stale [`FastCwStreamLane`] unilateral close during `T_maturity` with any valid
    /// payer-signed [`FastCwCheckpoint`] bearing strictly higher `cumulative_paid` (`C-06`, `C-07`, `H-10`).
    ///
    /// - **Cumulative-paid dominance (`C-07`)**: ANY valid payer-signed checkpoint with
    ///   `newer.cumulative_paid > pending.cumulative_paid` is accepted regardless of `seq` or
    ///   `leaf_index`, defeating high-`seq`/high-`leaf_index` zero-payout griefing.
    /// - **Anti-framing (`C-06`)**: If the pending exit was initiated from an ordinary streaming
    ///   checkpoint (`payer_close_intent: None`) and both checkpoints are monotonically consistent
    ///   (`newer.seq > pending.seq && newer.leaf_index > pending.leaf_index`), payout is superseded
    ///   to `newer.checkpoint` WITHOUT falsely slashing the honest payer's `cheater_bond`!
    /// - **100% Cheater Slashing**: If the payer explicitly signed a `VRNM_FAST_CW_UNILAT_CLOSE_V1`
    ///   close intent (`payer_initiated_slashable == true`) OR cryptographically equivocated by
    ///   signing non-monotonic checkpoints (`newer.cumulative_paid > pending.cumulative_paid` while
    ///   `newer.seq <= pending.seq || newer.leaf_index <= pending.leaf_index`), pre-validates all
    ///   turnstile preconditions (`H-10`), cancels and burns the stale nullifier, and queues a
    ///   100% slash exit finalized via [`Self::finalize_slash_exit`] after `T_maturity`.
    pub fn contest_fast_cw_unilateral_close(
        &mut self,
        newer_claim: &FastCwUnilateralCloseClaim,
        contest_secs: u64,
    ) -> Result<TeleportNullifier, TrillionMeshError> {
        let (payee_addr, deposit, cheater_bond, pending) = {
            let escrow = self
                .escrows
                .get(&newer_claim.channel_id)
                .ok_or(TrillionMeshError::ChannelNotRegistered(newer_claim.channel_id))?;
            if escrow.lane_kind != ChannelLaneKind::FastCw {
                return Err(TrillionMeshError::InvalidCheckpoint(
                    "channel escrow lane_kind mismatch: expected ChannelLaneKind::FastCw",
                ));
            }
            if escrow.settled {
                return Err(TrillionMeshError::ChannelAlreadySettled(
                    newer_claim.channel_id,
                ));
            }
            let pending = escrow
                .pending_fast_cw_unilateral
                .clone()
                .ok_or(TrillionMeshError::NoPendingExit(newer_claim.channel_id))?;
            // L-04: Enforce contest_secs >= pending.initiated_secs (no backdated contest timestamps).
            if contest_secs < pending.initiated_secs {
                return Err(TrillionMeshError::Turnstile(
                    MultiAssetTurnstileError::ExpiredExitWindow {
                        initiated_secs: contest_secs,
                        min_accepted_secs: pending.initiated_secs,
                    },
                ));
            }
            if contest_secs >= pending.ready_at_secs {
                return Err(TrillionMeshError::DisputeWindowExpired {
                    contest_secs,
                    ready_at_secs: pending.ready_at_secs,
                });
            }
            newer_claim.verify(
                self.chain_id,
                self.turnstile.subnet_id(),
                &escrow.payer_addr,
                &escrow.payee_addr,
                escrow.deposit,
            )?;
            // C-07: Mirror ItStreamChannel's monotonicity invariant. Any valid payer-signed
            // checkpoint with strictly higher `cumulative_paid` proves underpayment regardless of
            // `seq` or `leaf_index`.
            if newer_claim.checkpoint.cumulative_paid <= pending.checkpoint.cumulative_paid {
                return Err(TrillionMeshError::InvalidDisputeProof(
                    "FastCw dispute checkpoint must have strictly higher cumulative_paid than pending unilateral claim",
                ));
            }
            (
                escrow.payee_addr,
                escrow.deposit,
                escrow.cheater_bond,
                pending,
            )
        };

        // C-06 + C-07: Slash ONLY when the payer explicitly signed a domain-separated unilateral
        // close intent for the stale state OR cryptographically equivocated with non-monotonic
        // (seq/leaf_index vs cumulative_paid) checkpoints! Ordinary streaming checkpoint exits
        // without payer equivocation cleanly supersede payout without framing the honest payer.
        let payer_equivocated_non_monotonic = newer_claim.checkpoint.seq <= pending.checkpoint.seq
            || newer_claim.checkpoint.leaf_index <= pending.checkpoint.leaf_index;
        let is_slashable_cheater =
            pending.payer_initiated_slashable || payer_equivocated_non_monotonic;

        if !is_slashable_cheater {
            let escrow_mut = self
                .escrows
                .get_mut(&newer_claim.channel_id)
                .ok_or(TrillionMeshError::ChannelNotRegistered(newer_claim.channel_id))?;
            if let Some(ref mut pending_mut) = escrow_mut.pending_fast_cw_unilateral {
                pending_mut.checkpoint = newer_claim.checkpoint.clone();
            }
            self.verify_conservation()?;
            return Ok(pending.nullifier);
        }

        let slash_payout = deposit
            .checked_add(cheater_bond)
            .ok_or(TrillionMeshError::ArithmeticOverflow("slash_payout overflow"))?;
        let ready_at_secs = contest_secs
            .checked_add(self.turnstile.maturity_secs())
            .ok_or(TrillionMeshError::ArithmeticOverflow("slash ready_at_secs overflow"))?;
        let slash_exit_seq = newer_claim.channel_id | (1u64 << 63);
        let slash_nullifier = TeleportNullifier::derive(
            self.chain_id,
            self.turnstile.subnet_id(),
            &self.turnstile.asset_id(),
            slash_exit_seq,
            &payee_addr,
            slash_payout,
        );

        // H-10: Pre-validate EVERY `initiate_exit` precondition strictly BEFORE cancelling
        // `pending.nullifier` so a failed dispute can never burn the nullifier and strand funds.
        self.prevalidate_cancel_and_initiate_slash(
            pending.nullifier,
            slash_payout,
            slash_nullifier,
            slash_payout,
            contest_secs,
        )?;

        self.turnstile.cancel_pending_exit(pending.nullifier, true)?;
        self.turnstile
            .initiate_exit(slash_nullifier, slash_payout, contest_secs)?;

        let escrow_mut = self
            .escrows
            .get_mut(&newer_claim.channel_id)
            .ok_or(TrillionMeshError::ChannelNotRegistered(newer_claim.channel_id))?;
        escrow_mut.pending_fast_cw_unilateral = None;
        escrow_mut.pending_slash = Some(PendingSlashExit {
            final_seq: newer_claim.checkpoint.seq,
            slash_payout,
            nullifier: slash_nullifier,
            ready_at_secs,
        });

        self.verify_conservation()?;
        Ok(slash_nullifier)
    }

    /// Verify 100% exact balance conservation across the L1 turnstile and all settled accounts:
    /// `sum(settled_balances) + turnstile.escrowed_balance() == total_initial_deposits`.
    pub fn verify_conservation(&self) -> Result<(u64, u64), TrillionMeshError> {
        if !self.turnstile.check_invariants() {
            return Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::InvariantViolation,
            ));
        }
        let mut final_balances_sum = 0u64;
        for &bal in self.settled_balances.values() {
            final_balances_sum = final_balances_sum
                .checked_add(bal)
                .ok_or(TrillionMeshError::ArithmeticOverflow("final_balances_sum overflow"))?;
        }
        let total_accounted = final_balances_sum
            .checked_add(self.turnstile.escrowed_balance())
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_accounted overflow"))?;
        if total_accounted != self.total_initial_deposits {
            return Err(TrillionMeshError::ConservationViolation {
                expected_deposits: self.total_initial_deposits,
                actual_total: total_accounted,
            });
        }
        Ok((self.total_initial_deposits, final_balances_sum))
    }
}

// ============================================================================
// 3. Multi-Core Sharded Mesh (`MultiCoreStreamMesh`) & Fleet Report (`TrillionMeshReport`)
// ============================================================================

/// Execution lane measured by [`MultiCoreStreamMesh`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StreamLaneKind {
    /// Full [`ItStreamChannel`] (`SHA3-256` reverse hashchain + `GF(2^127-1)` CW-MAC + pad burn +
    /// periodic payer-only WOTS+ Merkle checkpoints).
    FullItStreamChannel,
    /// Pure-IT [`FastCwStreamLane`] (`vernam_primitives::cw_mac` over `GF(2^127-1)` with monic
    /// sentinel + pad burn + periodic WOTS+ Merkle settlement checkpoints).
    FastCwPureIt,
}

impl StreamLaneKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FullItStreamChannel => "Full ItStreamChannel (SHA3-256 + CW-MAC + pad burn + WOTS+)",
            Self::FastCwPureIt => "Pure-IT FastCwStreamLane (CW-MAC + monic sentinel + pad burn + WOTS+)",
        }
    }
}

/// Configuration for [`MultiCoreStreamMesh`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MultiCoreMeshConfig {
    pub chain_id: u64,
    pub subnet_id: u32,
    pub asset_id: AssetId,
    /// Number of lock-free worker threads (`0` auto-detects `std::thread::available_parallelism`).
    pub num_workers: usize,
    /// Disjoint active channels owned by each worker.
    pub channels_per_worker: usize,
    /// Number of sequential payment ticks emitted and verified per channel.
    pub ticks_per_channel: u64,
    /// Micro-payment amount streamed per tick.
    pub unit_amount_per_tick: u64,
    /// Slashable cheater bond escrowed per channel.
    pub cheater_bond_per_channel: u64,
    /// Periodic WOTS+ checkpoint interval for [`FastCwStreamLane`].
    pub fast_cw_checkpoint_interval: u64,
    /// L1 exit maturity window (`T_maturity`) in seconds.
    pub maturity_secs: u64,
    /// Target L2 -> L1 netting ratio used in the fleet settlement calculator.
    pub target_netting_ratio: u64,
}

impl Default for MultiCoreMeshConfig {
    fn default() -> Self {
        Self {
            chain_id: DEFAULT_MESH_CHAIN_ID,
            subnet_id: DEFAULT_MESH_SUBNET_ID,
            asset_id: NATIVE_VRNM_ASSET_ID,
            num_workers: 0,
            channels_per_worker: 1,
            ticks_per_channel: DEFAULT_FAST_CW_CHECKPOINT_INTERVAL,
            unit_amount_per_tick: 10,
            cheater_bond_per_channel: 50_000,
            fast_cw_checkpoint_interval: DEFAULT_FAST_CW_CHECKPOINT_INTERVAL,
            maturity_secs: DEFAULT_EXIT_MATURITY_SECS,
            target_netting_ratio: DEFAULT_TARGET_NETTING_RATIO,
        }
    }
}

/// Honest single-node measurement + horizontal 1 Trillion TPS fleet projection.
#[derive(Debug, Clone, PartialEq)]
pub struct TrillionMeshReport {
    pub lane: StreamLaneKind,
    pub num_workers: usize,
    pub channels_per_worker: usize,
    pub total_channels: usize,
    pub total_ticks: u64,
    pub total_wots_checkpoints: u64,
    pub setup_secs: f64,
    pub execution_secs: f64,
    pub settlement_secs: f64,
    pub total_wall_secs: f64,
    /// Directly measured steady-state tick-only throughput on pre-provisioned pads (`ticks / execution_secs`).
    pub measured_local_tps: u64,
    /// Directly measured FULL-LIFECYCLE end-to-end throughput (`ticks / total_wall_secs`),
    /// explicitly including mandatory single-use OTP pad generation, WOTS+ keygen (`setup_secs`),
    /// tick execution (`execution_secs`), and L1 turnstile settlement (`settlement_secs`) (`B-01`).
    pub measured_end_to_end_tps: u64,
    /// Directly measured single-host dual-WOTS+ L1 settlement throughput (`(2 * total_channels) / settlement_secs`) (`B-01`).
    pub measured_l1_settlement_tps: u64,
    /// Measured off-chain ticks compressed per channel lifecycle (`total_ticks / total_channels`).
    pub measured_netting_compression_ratio: u64,
    /// Target L2 -> L1 netting ratio (`1,000,000:1`).
    pub target_netting_ratio: u64,
    /// Fleet target (`1_000_000_000_000` TPS).
    pub target_fleet_tps: u64,
    /// Honest independent-machine horizontal projection derived from FULL-LIFECYCLE
    /// `measured_end_to_end_tps` (including mandatory OTP pad generation + keygen + settlement):
    /// `ceil(1_000_000_000_000 / measured_end_to_end_tps)` (`B-01`).
    pub machines_for_1t_tps: u64,
    /// Steady-state tick-only horizontal projection (excluding pad generation & settlement):
    /// `ceil(1_000_000_000_000 / measured_local_tps)`.
    pub machines_for_1t_tps_steady_state: u64,
    /// Required L1 settlement TPS at `target_netting_ratio`, counting BOTH channel open + close
    /// (`2` L1 txs per channel lifecycle): `ceil((2 * 1T) / target_netting_ratio)` (`B-01`).
    pub required_l1_settlement_tps: u64,
    /// Required L1 settlement TPS at `measured_netting_compression_ratio`, counting BOTH channel
    /// open + close (`2` L1 txs per channel lifecycle): `ceil((2 * 1T) / measured_netting)` (`B-01`).
    pub required_l1_settlement_tps_at_measured_netting: u64,
    /// Reference Vernam L1 target capacity (`1_024_000_000` TPS; compare against `measured_l1_settlement_tps`).
    pub l1_capacity_tps: u64,
    /// Percentage of reference Vernam L1 capacity consumed by 1 Trillion off-chain TPS at `target_netting_ratio`.
    pub l1_capacity_utilization_pct: f64,
    /// Percentage of reference Vernam L1 capacity consumed by 1 Trillion off-chain TPS at `measured_netting_compression_ratio`.
    pub l1_capacity_utilization_pct_at_measured_netting: f64,
    /// Anti-DCE cryptographic tag checksum folded across every verified tick on every worker.
    pub anti_dce_checksum: u128,
    pub initial_deposits_sum: u64,
    pub final_balances_sum: u64,
    pub conservation_verified: bool,
    /// Explicit honest disclosure distinguishing local measurement from fleet projection.
    pub honest_disclosure: String,
}

impl TrillionMeshReport {
    /// Compute exact number of independent machines needed to reach 1 Trillion TPS.
    #[inline]
    pub const fn compute_machines_for_1t_tps(measured_tps: u64) -> u64 {
        let denom = if measured_tps == 0 {
            1
        } else {
            measured_tps
        };
        TARGET_TRILLION_TPS.div_ceil(denom)
    }

    /// Compute exact L1 settlement TPS required at `netting_ratio:1` compression, counting BOTH
    /// L1 channel open/escrow deposit AND L1 channel close (`L1_TXS_PER_CHANNEL_LIFECYCLE = 2`, `B-01`).
    #[inline]
    pub const fn compute_required_l1_settlement_tps(
        target_fleet_tps: u64,
        netting_ratio: u64,
    ) -> u64 {
        let denom = if netting_ratio == 0 { 1 } else { netting_ratio } as u128;
        let total_l1_txs_per_sec = (target_fleet_tps as u128) * (L1_TXS_PER_CHANNEL_LIFECYCLE as u128);
        total_l1_txs_per_sec.div_ceil(denom) as u64
    }

    /// Compute percentage of Vernam L1 capacity consumed by `required_l1_tps`.
    #[inline]
    pub fn compute_l1_utilization_pct(required_l1_tps: u64, l1_capacity_tps: u64) -> f64 {
        let cap = l1_capacity_tps.max(1) as f64;
        ((required_l1_tps as f64) * 100.0) / cap
    }

    /// Build a complete, honest [`TrillionMeshReport`] from measured timings and settlement totals.
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        lane: StreamLaneKind,
        num_workers: usize,
        channels_per_worker: usize,
        total_channels: usize,
        total_ticks: u64,
        total_wots_checkpoints: u64,
        setup_secs: f64,
        execution_secs: f64,
        settlement_secs: f64,
        total_wall_secs: f64,
        target_netting_ratio: u64,
        anti_dce_checksum: u128,
        initial_deposits_sum: u64,
        final_balances_sum: u64,
        conservation_verified: bool,
    ) -> Self {
        let safe_exec = execution_secs.max(1e-9);
        let safe_settle = settlement_secs.max(1e-9);
        // B-01: Full lifecycle E2E wall time MUST include mandatory single-use OTP pad generation
        // + WOTS+ keygen (`setup_secs`), tick execution (`execution_secs`), and L1 settlement
        // (`settlement_secs`).
        let safe_e2e_wall = total_wall_secs
            .max(setup_secs + execution_secs + settlement_secs)
            .max(1e-9);
        let measured_local_tps = ((total_ticks as f64) / safe_exec).floor().max(1.0) as u64;
        let measured_end_to_end_tps = ((total_ticks as f64) / safe_e2e_wall).floor().max(1.0) as u64;
        let measured_l1_settlement_tps = (((total_channels as u64).saturating_mul(L1_TXS_PER_CHANNEL_LIFECYCLE)) as f64
            / safe_settle)
            .floor()
            .max(1.0) as u64;
        let measured_netting_compression_ratio = total_ticks / (total_channels.max(1) as u64);
        // B-01: Primary `machines_for_1t_tps` uses honest full-lifecycle `measured_end_to_end_tps`
        // (including OTP pad generation + keygen + settlement); steady-state reported separately.
        let machines_for_1t_tps = Self::compute_machines_for_1t_tps(measured_end_to_end_tps);
        let machines_for_1t_tps_steady_state = Self::compute_machines_for_1t_tps(measured_local_tps);
        let required_l1_settlement_tps =
            Self::compute_required_l1_settlement_tps(TARGET_TRILLION_TPS, target_netting_ratio);
        let l1_capacity_utilization_pct =
            Self::compute_l1_utilization_pct(required_l1_settlement_tps, VERNAM_L1_CAPACITY_TPS);
        let required_l1_settlement_tps_at_measured_netting =
            Self::compute_required_l1_settlement_tps(
                TARGET_TRILLION_TPS,
                measured_netting_compression_ratio.max(1),
            );
        let l1_capacity_utilization_pct_at_measured_netting = Self::compute_l1_utilization_pct(
            required_l1_settlement_tps_at_measured_netting,
            VERNAM_L1_CAPACITY_TPS,
        );

        let lane_str = lane.as_str();
        let honest_disclosure = format!(
            "HONEST DISCLOSURE [{lane_str}]: in-process single-machine measurement only (zero network transport, wire serialization, or cross-machine latency; payer and payee execute on the same worker thread). measured_end_to_end_tps={measured_end_to_end_tps} ticks/sec is full-lifecycle throughput INCLUDING mandatory single-use OTP pad generation + WOTS+ keygen (setup_secs={setup_secs:.4}s), tick execution (execution_secs={execution_secs:.4}s), and cooperative-close WOTS+ signing + L1 turnstile settlement (settlement_secs={settlement_secs:.4}s, total_wall_secs={safe_e2e_wall:.4}s, measured_l1_settlement_tps={measured_l1_settlement_tps} L1 tx/sec). Steady-state tick-only throughput on pre-provisioned pads is measured_local_tps={measured_local_tps} ticks/sec across {num_workers} workers (total_ticks={total_ticks}, total_wots_checkpoints={total_wots_checkpoints}, anti_dce_checksum=0x{anti_dce_checksum:032x}). machines_for_1t_tps={machines_for_1t_tps} is derived from honest full-lifecycle measured_end_to_end_tps (steady-state tick-only projection={machines_for_1t_tps_steady_state}), assuming disjoint channels with zero cross-machine consensus per off-chain tick. Counting BOTH L1 channel open + close (2 L1 txs/channel): at measured {measured_netting_compression_ratio}:1 netting, 1T off-chain TPS requires {required_l1_settlement_tps_at_measured_netting} L1 TPS ({l1_capacity_utilization_pct_at_measured_netting:.3}% of reference {VERNAM_L1_CAPACITY_TPS} L1 target); at target {target_netting_ratio}:1 netting, it requires {required_l1_settlement_tps} L1 TPS ({l1_capacity_utilization_pct:.3}%)."
        );

        Self {
            lane,
            num_workers,
            channels_per_worker,
            total_channels,
            total_ticks,
            total_wots_checkpoints,
            setup_secs,
            execution_secs,
            settlement_secs,
            total_wall_secs,
            measured_local_tps,
            measured_end_to_end_tps,
            measured_l1_settlement_tps,
            measured_netting_compression_ratio,
            target_netting_ratio,
            target_fleet_tps: TARGET_TRILLION_TPS,
            machines_for_1t_tps,
            machines_for_1t_tps_steady_state,
            required_l1_settlement_tps,
            required_l1_settlement_tps_at_measured_netting,
            l1_capacity_tps: VERNAM_L1_CAPACITY_TPS,
            l1_capacity_utilization_pct,
            l1_capacity_utilization_pct_at_measured_netting,
            anti_dce_checksum,
            initial_deposits_sum,
            final_balances_sum,
            conservation_verified,
            honest_disclosure,
        }
    }
}

/// Side-by-side honest benchmark report covering both [`ItStreamChannel`] and [`FastCwStreamLane`].
#[derive(Debug, Clone, PartialEq)]
pub struct DualLaneMeshReport {
    pub full_it_channel: TrillionMeshReport,
    pub fast_cw_lane: TrillionMeshReport,
}

struct WorkerOutcome {
    ticks_verified: u64,
    checkpoints_verified: u64,
    anti_dce_checksum: u128,
    escrows: Vec<ChannelEscrowRegistration>,
    closes: Vec<NettedChannelClose>,
}

/// M-04: Abortable multi-thread barrier that wakes every waiting worker and the coordinator
/// immediately if any thread returns an error early or panics, preventing permanent deadlock.
struct AbortableBarrierState {
    arrived: usize,
    generation: usize,
    aborted: bool,
}

struct AbortableBarrier {
    total: usize,
    state: Mutex<AbortableBarrierState>,
    cvar: Condvar,
}

impl AbortableBarrier {
    fn new(total: usize) -> Self {
        Self {
            total: total.max(1),
            state: Mutex::new(AbortableBarrierState {
                arrived: 0,
                generation: 0,
                aborted: false,
            }),
            cvar: Condvar::new(),
        }
    }

    /// Wait until all `total` threads arrive, or return `false` immediately if aborted.
    fn wait(&self) -> bool {
        let mut st = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if st.aborted {
            return false;
        }
        let current_gen = st.generation;
        st.arrived += 1;
        if st.arrived == self.total {
            st.arrived = 0;
            st.generation = st.generation.wrapping_add(1);
            self.cvar.notify_all();
            return true;
        }
        while st.generation == current_gen && !st.aborted {
            st = self.cvar.wait(st).unwrap_or_else(|e| e.into_inner());
        }
        !st.aborted
    }

    /// Abort the barrier and wake all currently blocked threads.
    fn abort(&self) {
        let mut st = self.state.lock().unwrap_or_else(|e| e.into_inner());
        st.aborted = true;
        self.cvar.notify_all();
    }
}

/// RAII guard attached to every worker thread so any early `Err` return or panic unwind
/// aborts both mesh barriers before exiting the thread.
struct BarrierAbortGuard<'a> {
    start: &'a AbortableBarrier,
    end: &'a AbortableBarrier,
    disarmed: bool,
}

impl Drop for BarrierAbortGuard<'_> {
    fn drop(&mut self) {
        if !self.disarmed {
            self.start.abort();
            self.end.abort();
        }
    }
}

/// Lock-free per-core sharded L2 streaming mesh wired directly into [`NettedL1SettlementHub`].
pub struct MultiCoreStreamMesh {
    config: MultiCoreMeshConfig,
    resolved_workers: usize,
    total_channels: usize,
    deposit_per_channel: u64,
}

impl MultiCoreStreamMesh {
    /// Construct and validate a [`MultiCoreStreamMesh`] with checked arithmetic on all budgets.
    pub fn new(config: MultiCoreMeshConfig) -> Result<Self, TrillionMeshError> {
        let resolved_workers = if config.num_workers == 0 {
            thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(8)
        } else {
            config.num_workers
        };
        if resolved_workers == 0 {
            return Err(TrillionMeshError::InvalidConfig("num_workers must be >= 1"));
        }
        if config.channels_per_worker == 0 {
            return Err(TrillionMeshError::InvalidConfig(
                "channels_per_worker must be >= 1",
            ));
        }
        if config.ticks_per_channel == 0 {
            return Err(TrillionMeshError::InvalidConfig(
                "ticks_per_channel must be >= 1",
            ));
        }
        // M-04: Validate lane bounds upfront before spawning any worker threads.
        let ticks_usize = usize::try_from(config.ticks_per_channel)
            .map_err(|_| TrillionMeshError::ArithmeticOverflow("ticks_per_channel usize overflow"))?;
        if ticks_usize > MAX_HASHCHAIN_STEPS {
            return Err(TrillionMeshError::InvalidConfig(
                "ticks_per_channel exceeds MAX_HASHCHAIN_STEPS",
            ));
        }
        if config.unit_amount_per_tick == 0 {
            return Err(TrillionMeshError::InvalidConfig(
                "unit_amount_per_tick must be >= 1",
            ));
        }
        if config.fast_cw_checkpoint_interval == 0 {
            return Err(TrillionMeshError::InvalidConfig(
                "fast_cw_checkpoint_interval must be >= 1",
            ));
        }
        let expected_fast_cw_cps = config.ticks_per_channel / config.fast_cw_checkpoint_interval;
        let needed_fast_cw_leaves = u32::try_from(
            expected_fast_cw_cps
                .checked_add(3)
                .ok_or(TrillionMeshError::ArithmeticOverflow("checkpoint leaf count overflow"))?,
        )
        .map_err(|_| TrillionMeshError::ArithmeticOverflow("checkpoint leaf u32 overflow"))?;
        let _ = select_tree_height(needed_fast_cw_leaves)?;
        if config.target_netting_ratio == 0 {
            return Err(TrillionMeshError::InvalidConfig(
                "target_netting_ratio must be >= 1",
            ));
        }
        let total_channels = resolved_workers
            .checked_mul(config.channels_per_worker)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total_channels overflow"))?;
        if total_channels > MAX_MESH_CHANNELS_PER_HUB {
            return Err(TrillionMeshError::InvalidConfig(
                "total_channels exceeds MAX_MESH_CHANNELS_PER_HUB",
            ));
        }
        let deposit_per_channel = config
            .ticks_per_channel
            .checked_mul(config.unit_amount_per_tick)
            .ok_or(TrillionMeshError::ArithmeticOverflow("deposit_per_channel overflow"))?;
        let lock_per_channel = deposit_per_channel
            .checked_add(config.cheater_bond_per_channel)
            .ok_or(TrillionMeshError::ArithmeticOverflow("lock_per_channel overflow"))?;
        lock_per_channel
            .checked_mul(total_channels as u64)
            .ok_or(TrillionMeshError::ArithmeticOverflow("total escrowed funds overflow"))?;

        Ok(Self {
            config,
            resolved_workers,
            total_channels,
            deposit_per_channel,
        })
    }

    #[inline]
    pub const fn resolved_workers(&self) -> usize {
        self.resolved_workers
    }

    #[inline]
    pub const fn total_channels(&self) -> usize {
        self.total_channels
    }

    /// Execute the full [`ItStreamChannel`] multi-core mesh (`SHA3-256` hashchain + `GF(2^127-1)`
    /// CW-MAC + pad burn + WOTS+ checkpoints) and settle every channel through
    /// [`NettedL1SettlementHub`] (`SubnetAssetTurnstile`) with 100% balance conservation.
    pub fn run_full_it_channel_mesh(&self) -> Result<TrillionMeshReport, TrillionMeshError> {
        let ticks_usize = usize::try_from(self.config.ticks_per_channel)
            .map_err(|_| TrillionMeshError::ArithmeticOverflow("ticks_per_channel usize overflow"))?;
        if ticks_usize > MAX_HASHCHAIN_STEPS {
            return Err(TrillionMeshError::InvalidConfig(
                "ticks_per_channel exceeds ItStreamChannel MAX_HASHCHAIN_STEPS",
            ));
        }

        let wall_start = Instant::now();
        let start_barrier = AbortableBarrier::new(self.resolved_workers + 1);
        let end_barrier = AbortableBarrier::new(self.resolved_workers + 1);

        let mut setup_secs = 0.0f64;
        let mut execution_secs = 0.0f64;
        let mut settle_start_opt: Option<Instant> = None;

        let worker_results: Vec<Result<WorkerOutcome, TrillionMeshError>> =
            thread::scope(|scope| {
                let mut handles = Vec::with_capacity(self.resolved_workers);
                for worker_id in 0..self.resolved_workers {
                    let cfg = self.config;
                    let deposit = self.deposit_per_channel;
                    let start_b = &start_barrier;
                    let end_b = &end_barrier;

                    handles.push(scope.spawn(move || -> Result<WorkerOutcome, TrillionMeshError> {
                        let mut guard = BarrierAbortGuard {
                            start: start_b,
                            end: end_b,
                            disarmed: false,
                        };
                        struct OwnedItChannel {
                            channel: ItStreamChannel,
                            payer_seed: OtsSecretSeed,
                            payer_tree: OtsMerkleTree,
                            payee_seed: OtsSecretSeed,
                            payee_tree: OtsMerkleTree,
                        }

                        let mut owned = Vec::with_capacity(cfg.channels_per_worker);
                        let mut escrows = Vec::with_capacity(cfg.channels_per_worker);

                        for local_idx in 0..cfg.channels_per_worker {
                            let ch_idx = worker_id
                                .checked_mul(cfg.channels_per_worker)
                                .and_then(|v| v.checked_add(local_idx))
                                .and_then(|v| v.checked_add(1))
                                .ok_or(TrillionMeshError::ArithmeticOverflow(
                                    "channel_id overflow",
                                ))? as u64;

                            let (payer_seed, payer_tree) =
                                generate_fresh_ots_keypair(MIN_TREE_HEIGHT)?;
                            let (payee_seed, payee_tree) =
                                generate_fresh_ots_keypair(MIN_TREE_HEIGHT)?;
                            let payer_addr = payer_tree.public_key().root;
                            let payee_addr = payee_tree.public_key().root;

                            let deleg = SessionDelegationHeader {
                                chain_id: cfg.chain_id,
                                shard_id: (worker_id as u16),
                                epoch_start: 1,
                                epoch_end: 100,
                                max_spend_cap: deposit,
                                allowed_lane: CAP_DOMAIN_STREAM_CHANNEL,
                                session_key_root: payer_addr,
                            };

                            let ch = ItStreamChannel::open(
                                ch_idx,
                                deleg,
                                1,
                                payer_addr,
                                payee_addr,
                                deposit,
                                cfg.cheater_bond_per_channel,
                                ticks_usize,
                            )?;

                            escrows.push(ChannelEscrowRegistration {
                                channel_id: ch_idx,
                                lane_kind: ChannelLaneKind::ItStream,
                                payer_addr,
                                payee_addr,
                                payer_hash_anchor: ch.payer_hash_anchor,
                                deposit,
                                cheater_bond: cfg.cheater_bond_per_channel,
                            });

                            owned.push(OwnedItChannel {
                                channel: ch,
                                payer_seed,
                                payer_tree,
                                payee_seed,
                                payee_tree,
                            });
                        }

                        // Synchronize all workers so hot-loop wall time excludes setup.
                        if !start_b.wait() {
                            return Err(TrillionMeshError::InvalidConfig(
                                "mesh aborted during worker setup",
                            ));
                        }

                        let mut ticks_verified = 0u64;
                        let mut anti_dce_checksum = 0u128;
                        let mut checkpoints_verified = 0u64;

                        for item in &mut owned {
                            let mut last_cp_leaf: Option<u16> = None;
                            let mut cumulative = 0u64;
                            for seq in 1..=cfg.ticks_per_channel {
                                cumulative = cumulative.checked_add(cfg.unit_amount_per_tick).ok_or(
                                    TrillionMeshError::ArithmeticOverflow("cumulative overflow"),
                                )?;
                                let tick = item.channel.emit_tick(1, seq, cumulative)?;
                                let tick = black_box(tick);
                                if last_cp_leaf != Some(tick.checkpoint.leaf_index) {
                                    last_cp_leaf = Some(tick.checkpoint.leaf_index);
                                    checkpoints_verified = checkpoints_verified
                                        .checked_add(1)
                                        .ok_or(TrillionMeshError::ArithmeticOverflow(
                                            "checkpoints_verified overflow",
                                        ))?;
                                }
                                item.channel.accept_tick(1, tick)?;
                                let pre_mix = u128::from_le_bytes(
                                    tick.payer_preimage[0..16]
                                        .try_into()
                                        .expect("16-byte slice"),
                                );
                                anti_dce_checksum = anti_dce_checksum
                                    .wrapping_add(tick.cw_tag ^ pre_mix.rotate_left(7));
                                ticks_verified = ticks_verified.checked_add(1).ok_or(
                                    TrillionMeshError::ArithmeticOverflow("ticks_verified overflow"),
                                )?;
                            }
                        }

                        // Wait for every worker to finish hot tick loop before stopping timer.
                        let end_ok = end_b.wait();
                        guard.disarmed = true;
                        if !end_ok {
                            return Err(TrillionMeshError::InvalidConfig(
                                "mesh aborted during tick execution",
                            ));
                        }

                        // B-01: Cooperative-close WOTS+ signing runs while coordinator's
                        // `settle_start` timer is already ticking, so 100% of close signing
                        // latency is measured inside `settlement_secs`.
                        let mut closes = Vec::with_capacity(owned.len());
                        for item in &mut owned {
                            let final_seq = item.channel.last_seq();
                            let final_cum = item.channel.cumulative_paid();
                            // Leaf 0 closes ItStreamChannel itself; leaf 1 signs NettedChannelClose
                            // so no WOTS+ one-time leaf is ever reused!
                            let coop_auth = CooperativeCloseAuth::sign_both(
                                cfg.chain_id,
                                item.channel.channel_id,
                                final_seq,
                                final_cum,
                                &item.payer_tree,
                                &item.payer_seed,
                                0,
                                &item.payee_tree,
                                &item.payee_seed,
                                0,
                            )?;
                            let ch_settlement = item.channel.cooperative_close(&coop_auth)?;
                            let close = NettedChannelClose::sign_both(
                                cfg.chain_id,
                                cfg.subnet_id,
                                cfg.asset_id,
                                ch_settlement.channel_id,
                                ch_settlement.final_seq,
                                ch_settlement.payee_payout,
                                ch_settlement.payer_refund,
                                ch_settlement.total_ticks_netted,
                                &item.payer_tree,
                                &item.payer_seed,
                                1,
                                &item.payee_tree,
                                &item.payee_seed,
                                1,
                            )?;
                            closes.push(close);
                        }

                        Ok(WorkerOutcome {
                            ticks_verified,
                            checkpoints_verified,
                            anti_dce_checksum: black_box(anti_dce_checksum),
                            escrows,
                            closes,
                        })
                    }));
                }

                // Coordinator marks exact setup -> execution -> settlement boundaries.
                if start_barrier.wait() {
                    setup_secs = wall_start.elapsed().as_secs_f64();
                    let exec_start = Instant::now();
                    if end_barrier.wait() {
                        execution_secs = exec_start.elapsed().as_secs_f64();
                        // B-01: Start settlement timer immediately at end_barrier so worker
                        // cooperative-close WOTS+ signing is fully counted in settlement_secs!
                        settle_start_opt = Some(Instant::now());
                    }
                }

                handles
                    .into_iter()
                    .map(|h| {
                        h.join().map_err(|_| {
                            TrillionMeshError::InvalidConfig("worker thread panicked")
                        })?
                    })
                    .collect()
            });

        self.finalize_mesh_report(
            StreamLaneKind::FullItStreamChannel,
            wall_start,
            setup_secs,
            execution_secs,
            settle_start_opt.unwrap_or_else(Instant::now),
            worker_results,
        )
    }

    /// Execute the Pure-IT [`FastCwStreamLane`] multi-core mesh (`vernam_primitives::cw_mac` over
    /// `GF(2^127-1)` + monic sentinel + pad burn + periodic WOTS+ Merkle checkpoints) and settle
    /// every channel through [`NettedL1SettlementHub`] (`SubnetAssetTurnstile`).
    pub fn run_fast_cw_mesh(&self) -> Result<TrillionMeshReport, TrillionMeshError> {
        // B-01: Require at least 1 WOTS+ Merkle checkpoint per channel in checkpointed FastCw
        // benchmark runs so zero-checkpoint runs cannot under-report checkpoint signing overhead.
        if self.config.ticks_per_channel < self.config.fast_cw_checkpoint_interval {
            return Err(TrillionMeshError::InvalidConfig(
                "FastCwStreamLane benchmark requires ticks_per_channel >= fast_cw_checkpoint_interval",
            ));
        }
        let ticks_usize = usize::try_from(self.config.ticks_per_channel)
            .map_err(|_| TrillionMeshError::ArithmeticOverflow("ticks_per_channel usize overflow"))?;

        let wall_start = Instant::now();
        let start_barrier = AbortableBarrier::new(self.resolved_workers + 1);
        let end_barrier = AbortableBarrier::new(self.resolved_workers + 1);

        let mut setup_secs = 0.0f64;
        let mut execution_secs = 0.0f64;
        let mut settle_start_opt: Option<Instant> = None;

        let worker_results: Vec<Result<WorkerOutcome, TrillionMeshError>> =
            thread::scope(|scope| {
                let mut handles = Vec::with_capacity(self.resolved_workers);
                for worker_id in 0..self.resolved_workers {
                    let cfg = self.config;
                    let deposit = self.deposit_per_channel;
                    let start_b = &start_barrier;
                    let end_b = &end_barrier;

                    handles.push(scope.spawn(move || -> Result<WorkerOutcome, TrillionMeshError> {
                        let mut guard = BarrierAbortGuard {
                            start: start_b,
                            end: end_b,
                            disarmed: false,
                        };
                        let mut lanes = Vec::with_capacity(cfg.channels_per_worker);
                        let mut escrows = Vec::with_capacity(cfg.channels_per_worker);

                        for local_idx in 0..cfg.channels_per_worker {
                            let ch_idx = worker_id
                                .checked_mul(cfg.channels_per_worker)
                                .and_then(|v| v.checked_add(local_idx))
                                .and_then(|v| v.checked_add(1))
                                .ok_or(TrillionMeshError::ArithmeticOverflow(
                                    "channel_id overflow",
                                ))? as u64;

                            let lane = FastCwStreamLane::open(
                                cfg.chain_id,
                                cfg.subnet_id,
                                cfg.asset_id,
                                ch_idx,
                                deposit,
                                cfg.cheater_bond_per_channel,
                                ticks_usize,
                                cfg.fast_cw_checkpoint_interval,
                            )?;
                            escrows.push(ChannelEscrowRegistration {
                                channel_id: ch_idx,
                                lane_kind: ChannelLaneKind::FastCw,
                                payer_addr: lane.payer.payer_addr,
                                payee_addr: lane.payer.payee_addr,
                                payer_hash_anchor: [0u8; 32],
                                deposit,
                                cheater_bond: cfg.cheater_bond_per_channel,
                            });
                            lanes.push(lane);
                        }

                        if !start_b.wait() {
                            return Err(TrillionMeshError::InvalidConfig(
                                "mesh aborted during worker setup",
                            ));
                        }

                        let mut ticks_verified = 0u64;
                        let mut anti_dce_checksum = 0u128;

                        for lane in &mut lanes {
                            let mut cumulative = 0u64;
                            for seq in 1..=cfg.ticks_per_channel {
                                cumulative = cumulative.checked_add(cfg.unit_amount_per_tick).ok_or(
                                    TrillionMeshError::ArithmeticOverflow("cumulative overflow"),
                                )?;
                                let tag = lane.emit_and_accept_tick(seq, cumulative)?;
                                anti_dce_checksum =
                                    anti_dce_checksum.wrapping_add(tag.rotate_left(3));
                                ticks_verified = ticks_verified.checked_add(1).ok_or(
                                    TrillionMeshError::ArithmeticOverflow("ticks_verified overflow"),
                                )?;
                            }
                        }

                        let end_ok = end_b.wait();
                        guard.disarmed = true;
                        if !end_ok {
                            return Err(TrillionMeshError::InvalidConfig(
                                "mesh aborted during tick execution",
                            ));
                        }

                        // B-01: Cooperative-close WOTS+ signing runs inside coordinator's
                        // `settle_start` window.
                        let mut checkpoints_verified = 0u64;
                        let mut closes = Vec::with_capacity(lanes.len());
                        for lane in &mut lanes {
                            checkpoints_verified = checkpoints_verified
                                .checked_add(lane.payee.checkpoints_verified())
                                .ok_or(TrillionMeshError::ArithmeticOverflow(
                                    "checkpoints_verified overflow",
                                ))?;
                            closes.push(lane.cooperative_close()?);
                        }

                        Ok(WorkerOutcome {
                            ticks_verified,
                            checkpoints_verified,
                            anti_dce_checksum: black_box(anti_dce_checksum),
                            escrows,
                            closes,
                        })
                    }));
                }

                if start_barrier.wait() {
                    setup_secs = wall_start.elapsed().as_secs_f64();
                    let exec_start = Instant::now();
                    if end_barrier.wait() {
                        execution_secs = exec_start.elapsed().as_secs_f64();
                        settle_start_opt = Some(Instant::now());
                    }
                }

                handles
                    .into_iter()
                    .map(|h| {
                        h.join().map_err(|_| {
                            TrillionMeshError::InvalidConfig("worker thread panicked")
                        })?
                    })
                    .collect()
            });

        self.finalize_mesh_report(
            StreamLaneKind::FastCwPureIt,
            wall_start,
            setup_secs,
            execution_secs,
            settle_start_opt.unwrap_or_else(Instant::now),
            worker_results,
        )
    }

    /// Run both [`ItStreamChannel`] and [`FastCwStreamLane`] multi-core meshes side-by-side.
    pub fn run_dual_lane_benchmark(&self) -> Result<DualLaneMeshReport, TrillionMeshError> {
        let full_it_channel = self.run_full_it_channel_mesh()?;
        let fast_cw_lane = self.run_fast_cw_mesh()?;
        Ok(DualLaneMeshReport {
            full_it_channel,
            fast_cw_lane,
        })
    }

    fn finalize_mesh_report(
        &self,
        lane: StreamLaneKind,
        wall_start: Instant,
        setup_secs: f64,
        execution_secs: f64,
        settle_start: Instant,
        worker_results: Vec<Result<WorkerOutcome, TrillionMeshError>>,
    ) -> Result<TrillionMeshReport, TrillionMeshError> {
        let mut hub: NettedL1SettlementHub<64, MAX_MESH_CHANNELS_PER_HUB> =
            NettedL1SettlementHub::new(
                self.config.chain_id,
                self.config.subnet_id,
                self.config.asset_id,
                self.config.maturity_secs,
            );

        let mut total_ticks = 0u64;
        let mut total_wots_checkpoints = 0u64;
        let mut anti_dce_checksum = 0u128;
        let mut all_closes = Vec::with_capacity(self.total_channels);

        for outcome_res in worker_results {
            let outcome = outcome_res?;
            total_ticks = total_ticks
                .checked_add(outcome.ticks_verified)
                .ok_or(TrillionMeshError::ArithmeticOverflow("total_ticks overflow"))?;
            total_wots_checkpoints = total_wots_checkpoints
                .checked_add(outcome.checkpoints_verified)
                .ok_or(TrillionMeshError::ArithmeticOverflow(
                    "total_wots_checkpoints overflow",
                ))?;
            anti_dce_checksum = anti_dce_checksum.wrapping_add(outcome.anti_dce_checksum);
            for reg in outcome.escrows {
                hub.register_channel_escrow(reg)?;
            }
            all_closes.extend(outcome.closes);
        }

        let receipts = hub.settle_cooperative_batch(&all_closes, 1_000)?;
        if receipts.len() != self.total_channels {
            return Err(TrillionMeshError::InvalidConfig(
                "settled receipt count does not match total_channels",
            ));
        }

        let (initial_deposits_sum, final_balances_sum) = hub.verify_conservation()?;
        let conservation_verified =
            hub.turnstile().escrowed_balance() == 0 && initial_deposits_sum == final_balances_sum;
        if !conservation_verified {
            return Err(TrillionMeshError::ConservationViolation {
                expected_deposits: initial_deposits_sum,
                actual_total: final_balances_sum,
            });
        }

        let settlement_secs = settle_start.elapsed().as_secs_f64();
        let total_wall_secs = wall_start.elapsed().as_secs_f64();

        Ok(TrillionMeshReport::build(
            lane,
            self.resolved_workers,
            self.config.channels_per_worker,
            self.total_channels,
            total_ticks,
            total_wots_checkpoints,
            setup_secs,
            execution_secs,
            settlement_secs,
            total_wall_secs,
            self.config.target_netting_ratio,
            black_box(anti_dce_checksum),
            initial_deposits_sum,
            final_balances_sum,
            conservation_verified,
        ))
    }
}

// ============================================================================
// Comprehensive Unit, Adversarial & Multi-Core Wall-Clock Benchmark Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_multicore_it_stream_channel_emit_accept_and_conservation() {
        let cfg = MultiCoreMeshConfig {
            num_workers: 4,
            channels_per_worker: 2,
            ticks_per_channel: 512,
            unit_amount_per_tick: 15,
            cheater_bond_per_channel: 10_000,
            ..MultiCoreMeshConfig::default()
        };
        let mesh = MultiCoreStreamMesh::new(cfg).expect("valid mesh config");
        let report = mesh
            .run_full_it_channel_mesh()
            .expect("full ItStreamChannel multi-core mesh should succeed");

        assert_eq!(report.lane, StreamLaneKind::FullItStreamChannel);
        assert_eq!(report.num_workers, 4);
        assert_eq!(report.total_channels, 8);
        assert_eq!(report.total_ticks, 4_096);
        assert_eq!(report.total_wots_checkpoints, 8);
        assert!(report.conservation_verified);
        let expected_escrow = 8u64 * (512 * 15 + 10_000);
        assert_eq!(report.initial_deposits_sum, expected_escrow);
        assert_eq!(report.final_balances_sum, expected_escrow);
        assert_ne!(report.anti_dce_checksum, 0);
        assert_eq!(report.measured_netting_compression_ratio, 512);
    }

    #[test]
    fn test_multicore_fast_cw_stream_lane_checkpoints_and_conservation() {
        let cfg = MultiCoreMeshConfig {
            num_workers: 4,
            channels_per_worker: 2,
            ticks_per_channel: 1_024,
            unit_amount_per_tick: 25,
            cheater_bond_per_channel: 20_000,
            fast_cw_checkpoint_interval: 256,
            ..MultiCoreMeshConfig::default()
        };
        let mesh = MultiCoreStreamMesh::new(cfg).expect("valid mesh config");
        let report = mesh
            .run_fast_cw_mesh()
            .expect("FastCwStreamLane multi-core mesh should succeed");

        assert_eq!(report.lane, StreamLaneKind::FastCwPureIt);
        assert_eq!(report.num_workers, 4);
        assert_eq!(report.total_channels, 8);
        assert_eq!(report.total_ticks, 8_192);
        // 1,024 / 256 = 4 real WOTS+ checkpoints per channel * 8 channels = 32 checkpoints.
        assert_eq!(report.total_wots_checkpoints, 32);
        assert!(report.conservation_verified);
        let expected_escrow = 8u64 * (1_024 * 25 + 20_000);
        assert_eq!(report.initial_deposits_sum, expected_escrow);
        assert_eq!(report.final_balances_sum, expected_escrow);
        assert_ne!(report.anti_dce_checksum, 0);
    }

    #[test]
    fn test_fast_cw_lane_one_bit_mac_tamper_rejected() {
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            42,
            10_000,
            5_000,
            64,
            16,
        )
        .expect("open FastCwStreamLane");

        let valid_tick = lane.payer.emit_tick(1, 100).expect("emit tick 1");

        // 1. Flip 1 bit in cw_tag -> rejected in constant time.
        let mut bad_tag = valid_tick.clone();
        bad_tag.cw_tag ^= 1;
        assert_eq!(
            lane.payee.accept_tick(&bad_tag),
            Err(TrillionMeshError::CwMac(CwMacError::InvalidTag))
        );

        // 2. Non-canonical tag >= PRIME_P -> rejected.
        let mut non_canonical = valid_tick.clone();
        non_canonical.cw_tag = PRIME_P;
        assert_eq!(
            lane.payee.accept_tick(&non_canonical),
            Err(TrillionMeshError::CwMac(CwMacError::NonCanonicalTag))
        );

        // 3. Tamper cumulative_paid by +1 -> MAC invalid.
        let mut bad_amount = valid_tick.clone();
        bad_amount.cumulative_paid += 1;
        assert_eq!(
            lane.payee.accept_tick(&bad_amount),
            Err(TrillionMeshError::CwMac(CwMacError::InvalidTag))
        );

        // 4. Tamper channel_id -> rejected.
        let mut bad_channel = valid_tick.clone();
        bad_channel.channel_id += 1;
        assert_eq!(
            lane.payee.accept_tick(&bad_channel),
            Err(TrillionMeshError::CwMac(CwMacError::InvalidTag))
        );

        // 5. Untampered original tick still verifies cleanly (attacker packets did not DoS pad).
        lane.payee
            .accept_tick(&valid_tick)
            .expect("original valid tick must succeed");
        assert_eq!(lane.payee.last_seq(), 1);
        assert_eq!(lane.payee.cumulative_paid(), 100);
        assert_eq!(lane.payee.pad_slot_is_zeroed(1), Some(true));
    }

    #[test]
    fn test_fast_cw_lane_replayed_tick_and_checkpoint_tampering_rejected() {
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            77,
            10_000,
            5_000,
            64,
            4,
        )
        .expect("open FastCwStreamLane");

        let t1 = lane.payer.emit_tick(1, 50).expect("emit 1");
        lane.payee.accept_tick(&t1).expect("accept 1");

        // Replaying accepted tick 1 MUST be rejected and slot 1 pad is already burned.
        assert_eq!(
            lane.payee.accept_tick(&t1),
            Err(TrillionMeshError::NonMonotonicSequence {
                expected_gt: 1,
                got: 1,
            })
        );
        assert_eq!(lane.payee.pad_slot_is_zeroed(1), Some(true));

        // Advance to seq 2 and 3.
        assert!(lane.emit_and_accept_tick(2, 100).is_ok());
        assert!(lane.emit_and_accept_tick(3, 150).is_ok());

        // Seq 4 hits checkpoint_interval == 4 -> MUST carry valid WOTS+ checkpoint.
        let t4 = lane.payer.emit_tick(4, 200).expect("emit 4 with checkpoint");
        assert!(t4.checkpoint.is_some());

        // Stripping checkpoint at boundary -> rejected.
        let mut stripped = t4.clone();
        stripped.checkpoint = None;
        assert_eq!(
            lane.payee.accept_tick(&stripped),
            Err(TrillionMeshError::MissingCheckpoint {
                seq: 4,
                interval: 4,
            })
        );

        // Flipping 1 bit in WOTS+ checkpoint signature -> rejected.
        let mut bad_cp = t4.clone();
        bad_cp.checkpoint.as_mut().unwrap().payer_sig.wots_sig[0][0] ^= 0x01;
        assert_eq!(
            lane.payee.accept_tick(&bad_cp),
            Err(TrillionMeshError::InvalidCheckpoint(
                "WOTS+ checkpoint signature invalid"
            ))
        );

        // Genuine tick 4 with valid WOTS+ checkpoint succeeds.
        lane.payee
            .accept_tick(&t4)
            .expect("genuine checkpointed tick 4 succeeds");
        assert_eq!(lane.payee.checkpoints_verified(), 1);
        assert_eq!(lane.payee.last_checkpoint_seq(), 4);
        assert_eq!(lane.payee.last_checkpoint_cumulative(), 200);
    }

    #[test]
    fn test_byzantine_stale_close_dispute_proof_slashes_cheater_100pct() {
        let (_payer_seed, payer_tree) = generate_fresh_ots_keypair(MIN_TREE_HEIGHT).unwrap();
        let (_payee_seed, payee_tree) = generate_fresh_ots_keypair(MIN_TREE_HEIGHT).unwrap();
        let payer_addr = payer_tree.public_key().root;
        let payee_addr = payee_tree.public_key().root;

        let deposit = 200_000u64;
        let cheater_bond = 100_000u64;
        let deleg = SessionDelegationHeader {
            chain_id: DEFAULT_MESH_CHAIN_ID,
            shard_id: 0,
            epoch_start: 1,
            epoch_end: 50,
            max_spend_cap: deposit,
            allowed_lane: CAP_DOMAIN_STREAM_CHANNEL,
            session_key_root: payer_addr,
        };
        let mut ch = ItStreamChannel::open(
            901,
            deleg,
            5,
            payer_addr,
            payee_addr,
            deposit,
            cheater_bond,
            1_000,
        )
        .expect("open channel");

        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            DEFAULT_EXIT_MATURITY_SECS,
        );
        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 901,
            lane_kind: ChannelLaneKind::ItStream,
            payer_addr,
            payee_addr,
            payer_hash_anchor: ch.payer_hash_anchor,
            deposit,
            cheater_bond,
        })
        .expect("register escrow");

        let mut stale_tick = None;
        for seq in 1..=200u64 {
            let tk = ch.emit_tick(5, seq, seq * 500).expect("emit");
            ch.accept_tick(5, tk).expect("accept");
            if seq == 25 {
                stale_tick = Some(tk);
            }
        }

        // Dishonest payer submits stale unilateral close at seq=25 (12,500 instead of 100,000).
        let stale_claim = ch
            .initiate_unilateral_close(5, stale_tick.unwrap(), 7)
            .expect("sign stale unilateral close");
        let stale_nullifier = hub
            .initiate_unilateral_close_claim(stale_claim, 1_000)
            .expect("queue stale close on L1");

        // Premature finalization before T_maturity MUST fail!
        assert_eq!(
            hub.finalize_unilateral_close_claim(901, 1_059),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature {
                    now_secs: 1_059,
                    ready_at_secs: 1_060,
                }
            ))
        );

        // Honest payee produces real < 3.5 KB ChannelDisputeProof.
        let (proof, ch_settlement) = ch
            .contest_stale_close(stale_claim)
            .expect("build ChannelDisputeProof");
        assert!(ch_settlement.slashed_cheater);
        let compact = proof.to_compact_fraud_bytes();
        assert!(
            compact.len() < MAX_DISPUTE_PROOF_BYTES,
            "expected < 3.5 KB dispute proof, got {} bytes",
            compact.len()
        );
        assert!(compact.len() <= CHANNEL_DISPUTE_PROOF_MAX_BYTES);

        // 1-bit tampered dispute proof MUST be rejected before touching escrow.
        let mut tampered_proof = proof;
        tampered_proof.newer_tag ^= 1;
        assert_eq!(
            hub.contest_stale_close_with_proof(
                &tampered_proof,
                proof.revealed_r,
                proof.revealed_newer_pad,
                1_010,
            ),
            Err(TrillionMeshError::InvalidDisputeProof(
                "ChannelDisputeProof cryptographic verification failed"
            ))
        );

        // M-03: Contesting AFTER ready_at_secs (1_060) MUST fail with DisputeWindowExpired.
        assert_eq!(
            hub.contest_stale_close_with_proof(
                &proof,
                proof.revealed_r,
                proof.revealed_newer_pad,
                1_060,
            ),
            Err(TrillionMeshError::DisputeWindowExpired {
                contest_secs: 1_060,
                ready_at_secs: 1_060,
            })
        );

        // Genuine dispute proof cancels stale exit and queues 100% slash exit respecting T_maturity!
        let slash_nullifier = hub
            .contest_stale_close_with_proof(
                &proof,
                proof.revealed_r,
                proof.revealed_newer_pad,
                1_010,
            )
            .expect("L1 hub accepts genuine dispute proof and queues slash exit");
        assert!(hub.turnstile().is_nullifier_spent(&stale_nullifier));
        assert_eq!(hub.balance_of(&payee_addr), 0);
        assert_eq!(hub.turnstile().escrowed_balance(), deposit + cheater_bond);

        // M-03: Premature finalization of slash exit before T_maturity (1_010 + 60 = 1_070) MUST fail!
        assert_eq!(
            hub.finalize_slash_exit(901, 1_069),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature {
                    now_secs: 1_069,
                    ready_at_secs: 1_070,
                }
            ))
        );

        let receipt = hub
            .finalize_slash_exit(901, 1_070)
            .expect("slash exit finalizes cleanly after real T_maturity");
        assert!(receipt.slashed_cheater);
        assert_eq!(receipt.exit_nullifier, slash_nullifier);
        assert_eq!(receipt.finalized_at_secs, 1_070);
        assert_eq!(receipt.payee_payout, deposit + cheater_bond);
        assert_eq!(receipt.payer_refund, 0);
        assert_eq!(receipt.cheater_bond_returned_to_payer, 0);
        assert_eq!(hub.balance_of(&payee_addr), deposit + cheater_bond);
        assert_eq!(hub.balance_of(&payer_addr), 0);
        assert_eq!(hub.total_cheaters_slashed(), 1);
        assert_eq!(hub.turnstile().escrowed_balance(), 0);
        assert_eq!(
            hub.verify_conservation().unwrap(),
            (deposit + cheater_bond, deposit + cheater_bond)
        );
    }

    #[test]
    fn test_turnstile_over_withdrawal_maturity_and_nullifier_replay_rejected() {
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            501,
            50_000,
            10_000,
            32,
            16,
        )
        .unwrap();
        for seq in 1..=10u64 {
            lane.emit_and_accept_tick(seq, seq * 1_000).unwrap();
        }
        let close = lane.cooperative_close().unwrap();

        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 501,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: lane.payer.payer_addr,
            payee_addr: lane.payer.payee_addr,
            payer_hash_anchor: [0u8; 32],
            deposit: 50_000,
            cheater_bond: 10_000,
        })
        .unwrap();

        // 1. Over-withdrawal above gross_deposited (60,001 > 60,000) MUST fail in SubnetAssetTurnstile.
        assert_eq!(
            hub.attempt_raw_turnstile_exit(9_999, lane.payer.payee_addr, 60_001, 100),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::TurnstileOverdraw
            ))
        );

        // 2. Cooperative close whose split exceeds deposit MUST fail before touching turnstile.
        let inflated_close = NettedChannelClose::sign_both(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            501,
            10,
            40_000,
            20_000, // 60,000 != 50,000 deposit
            10,
            &lane.payer.payer_tree,
            &lane.payer.payer_seed,
            1,
            &lane.payee.payee_tree,
            &lane.payee.payee_seed,
            1,
        )
        .unwrap();
        assert_eq!(
            hub.initiate_cooperative_close(&inflated_close, 100),
            Err(TrillionMeshError::InvalidCooperativeClose(
                "payee_payout + payer_refund does not equal registered deposit"
            ))
        );

        // 3. Valid close respects T_maturity = 60s.
        let nullifier = hub.initiate_cooperative_close(&close, 100).unwrap();
        assert_eq!(
            hub.finalize_cooperative_close(501, 159),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature {
                    now_secs: 159,
                    ready_at_secs: 160,
                }
            ))
        );
        let receipt = hub.finalize_cooperative_close(501, 160).unwrap();
        assert_eq!(receipt.payee_payout, 10_000);
        assert_eq!(receipt.payer_refund, 40_000);
        assert_eq!(receipt.cheater_bond_returned_to_payer, 10_000);
        assert_eq!(hub.balance_of(&lane.payer.payee_addr), 10_000);
        assert_eq!(hub.balance_of(&lane.payer.payer_addr), 50_000);
        assert!(hub.turnstile().is_nullifier_spent(&nullifier));

        // 4. Replaying settled channel close or spent nullifier MUST fail.
        assert_eq!(
            hub.initiate_cooperative_close(&close, 200),
            Err(TrillionMeshError::ChannelAlreadySettled(501))
        );
        assert_eq!(
            hub.attempt_raw_turnstile_exit(501, lane.payer.payee_addr, 60_000, 200),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::DuplicateNullifier
            ))
        );
        assert_eq!(hub.verify_conservation().unwrap(), (60_000, 60_000));
    }

    #[test]
    fn test_netted_cooperative_close_tampered_wots_signature_rejected() {
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            612,
            20_000,
            5_000,
            16,
            8,
        )
        .unwrap();
        for seq in 1..=8u64 {
            lane.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let close = lane.cooperative_close().unwrap();

        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            30,
        );
        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 612,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: lane.payer.payer_addr,
            payee_addr: lane.payer.payee_addr,
            payer_hash_anchor: [0u8; 32],
            deposit: 20_000,
            cheater_bond: 5_000,
        })
        .unwrap();

        let mut bad_payer_sig = close.clone();
        bad_payer_sig.payer_sig.wots_sig[0][0] ^= 0x80;
        assert_eq!(
            hub.initiate_cooperative_close(&bad_payer_sig, 50),
            Err(TrillionMeshError::InvalidCooperativeClose(
                "payer WOTS+ signature invalid"
            ))
        );

        let mut bad_payee_sig = close.clone();
        bad_payee_sig.payee_sig.wots_sig[1][0] ^= 0x01;
        assert_eq!(
            hub.initiate_cooperative_close(&bad_payee_sig, 50),
            Err(TrillionMeshError::InvalidCooperativeClose(
                "payee WOTS+ signature invalid"
            ))
        );

        let mut bad_split = close.clone();
        bad_split.payee_payout += 1;
        bad_split.payer_refund -= 1;
        assert_eq!(
            hub.initiate_cooperative_close(&bad_split, 50),
            Err(TrillionMeshError::InvalidCooperativeClose(
                "payer WOTS+ signature invalid"
            ))
        );

        // Turnstile state remains completely untouched after all 3 rejected attacks.
        assert_eq!(hub.turnstile().pending_count(), 0);
        assert_eq!(hub.turnstile().escrowed_balance(), 25_000);
    }

    #[test]
    fn test_fleet_calculator_math_and_honest_disclosure_invariants() {
        assert_eq!(
            TrillionMeshReport::compute_machines_for_1t_tps(5_000_000),
            200_000
        );
        assert_eq!(
            TrillionMeshReport::compute_machines_for_1t_tps(0),
            TARGET_TRILLION_TPS
        );
        // B-01: Counts BOTH L1 channel open + close (2 L1 txs per channel lifecycle).
        let req_l1 = TrillionMeshReport::compute_required_l1_settlement_tps(
            TARGET_TRILLION_TPS,
            DEFAULT_TARGET_NETTING_RATIO,
        );
        assert_eq!(req_l1, 2_000_000);
        let util = TrillionMeshReport::compute_l1_utilization_pct(req_l1, VERNAM_L1_CAPACITY_TPS);
        assert!((util - 0.195_312_5).abs() < 1e-9);

        let report = TrillionMeshReport::build(
            StreamLaneKind::FastCwPureIt,
            8,
            1,
            8,
            8_000_000,
            240,
            0.38,
            1.6,
            0.02,
            2.0,
            DEFAULT_TARGET_NETTING_RATIO,
            0xDEAD_BEEF,
            80_000_000,
            80_000_000,
            true,
        );
        // Steady-state tick-only TPS = 8_000_000 / 1.6 = 5_000_000.
        assert_eq!(report.measured_local_tps, 5_000_000);
        // B-01: Full-lifecycle E2E TPS includes setup_secs (OTP pad gen + keygen) + exec + settle = 8_000_000 / 2.0 = 4_000_000.
        assert_eq!(report.measured_end_to_end_tps, 4_000_000);
        // B-01: Primary machines_for_1t_tps uses honest full-lifecycle E2E TPS (1T / 4M = 250_000).
        assert_eq!(report.machines_for_1t_tps, 250_000);
        assert_eq!(report.machines_for_1t_tps_steady_state, 200_000);
        // B-01: Measured dual-WOTS+ L1 settlement TPS = (8 * 2) / 0.02 = 800 L1 tx/sec.
        assert_eq!(report.measured_l1_settlement_tps, 800);
        assert_eq!(report.required_l1_settlement_tps, 2_000_000);
        assert!((report.l1_capacity_utilization_pct - 0.195_312_5).abs() < 1e-9);
        assert!(report.honest_disclosure.contains("HONEST DISCLOSURE"));
        assert!(report.honest_disclosure.contains("full-lifecycle"));
        assert!(report.honest_disclosure.contains("OTP pad generation"));
        assert!(!report.honest_disclosure.contains('\u{2014}'));
        assert!(!report.honest_disclosure.contains('\u{2013}'));
    }

    #[test]
    fn test_honest_multicore_1t_tps_mesh_projection() {
        let workers = thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(8)
            .clamp(1, 16);

        // Full scale in --release; compact scale in debug so unoptimized `cargo test` stays fast.
        let (it_ticks_per_channel, fast_ticks_per_channel, fast_cp_interval) =
            if cfg!(debug_assertions) {
                (2_048u64, 8_192u64, 2_048u64)
            } else {
                (65_536u64, 262_144u64, DEFAULT_FAST_CW_CHECKPOINT_INTERVAL)
            };

        let it_mesh = MultiCoreStreamMesh::new(MultiCoreMeshConfig {
            num_workers: workers,
            channels_per_worker: 1,
            ticks_per_channel: it_ticks_per_channel,
            unit_amount_per_tick: 10,
            cheater_bond_per_channel: 50_000,
            ..MultiCoreMeshConfig::default()
        })
        .expect("valid full ItStreamChannel mesh");
        let it_report = it_mesh
            .run_full_it_channel_mesh()
            .expect("full ItStreamChannel mesh run");

        let fast_mesh = MultiCoreStreamMesh::new(MultiCoreMeshConfig {
            num_workers: workers,
            channels_per_worker: 1,
            ticks_per_channel: fast_ticks_per_channel,
            unit_amount_per_tick: 10,
            cheater_bond_per_channel: 50_000,
            fast_cw_checkpoint_interval: fast_cp_interval,
            ..MultiCoreMeshConfig::default()
        })
        .expect("valid FastCwStreamLane mesh");
        let fast_report = fast_mesh
            .run_fast_cw_mesh()
            .expect("FastCwStreamLane mesh run");

        for rep in [&it_report, &fast_report] {
            eprintln!("\n=== VERNAM v6.1 MULTI-CORE 1T-TPS MESH REPORT ===");
            eprintln!("Lane:                 {}", rep.lane.as_str());
            eprintln!("Workers / Channels:   {} / {}", rep.num_workers, rep.total_channels);
            eprintln!("Verified Ticks:       {}", rep.total_ticks);
            eprintln!("WOTS+ Checkpoints:    {}", rep.total_wots_checkpoints);
            eprintln!("Setup / Exec / L1:    {:.4}s / {:.4}s / {:.4}s (total {:.4}s)", rep.setup_secs, rep.execution_secs, rep.settlement_secs, rep.total_wall_secs);
            eprintln!("Measured Local TPS:   {} ticks/sec", rep.measured_local_tps);
            eprintln!("Measured E2E TPS:     {} ticks/sec", rep.measured_end_to_end_tps);
            eprintln!("Measured Netting:     {}:1 ticks per L1 close tx", rep.measured_netting_compression_ratio);
            eprintln!("Machines for 1T TPS:  {} independent machines", rep.machines_for_1t_tps);
            eprintln!("Required L1 @ 1M:1:   {} L1 TPS ({:.3}% of {} L1 capacity)", rep.required_l1_settlement_tps, rep.l1_capacity_utilization_pct, rep.l1_capacity_tps);
            eprintln!("Balance Conservation: {} == {} (verified={})", rep.initial_deposits_sum, rep.final_balances_sum, rep.conservation_verified);
            eprintln!("Anti-DCE Checksum:    0x{:032x}", rep.anti_dce_checksum);
            eprintln!("{}", rep.honest_disclosure);

            assert!(rep.conservation_verified);
            assert_eq!(rep.initial_deposits_sum, rep.final_balances_sum);
            assert!(rep.measured_local_tps > 0);
            assert!(rep.measured_end_to_end_tps > 0);
            assert!(rep.measured_end_to_end_tps <= rep.measured_local_tps);
            assert!(rep.measured_l1_settlement_tps > 0);
            assert!(rep.machines_for_1t_tps >= rep.machines_for_1t_tps_steady_state);
            assert_eq!(rep.required_l1_settlement_tps, 2_000_000);
            assert!((rep.l1_capacity_utilization_pct - 0.195_312_5).abs() < 1e-9);
            assert!(rep.required_l1_settlement_tps_at_measured_netting > 0);
            assert!(rep.l1_capacity_utilization_pct_at_measured_netting > 0.0);
            assert!(rep.honest_disclosure.contains("in-process single-machine measurement only"));
            assert!(rep.honest_disclosure.contains("cooperative-close WOTS+ signing"));
            assert_ne!(rep.anti_dce_checksum, 0);
        }
    }

    #[test]
    fn test_h03_checkpoint_leaf_index_mismatch_and_reserved_leaf_hijack_rejected() {
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            801,
            10_000,
            2_000,
            16,
            2,
        )
        .unwrap();

        assert!(lane.emit_and_accept_tick(1, 100).is_ok());
        let mut t2 = lane.payer.emit_tick(2, 200).unwrap();
        // Attacker signs with reserved close leaf while lying in cp.leaf_index = 0.
        let digest2 = FastCwCheckpoint::canonical_digest(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            801,
            &lane.payer.payer_addr,
            &lane.payer.payee_addr,
            2,
            200,
        );
        let reserved_sig = lane
            .payer
            .payer_tree
            .sign_leaf_raw(
                &lane.payer.payer_seed,
                lane.payer.close_reserved_leaf,
                TxDomain::Express,
                DEFAULT_MESH_CHAIN_ID,
                &digest2,
            )
            .unwrap();
        let mut hijacked = t2.clone();
        hijacked.checkpoint.as_mut().unwrap().payer_sig = reserved_sig;
        hijacked.checkpoint.as_mut().unwrap().leaf_index = 0;
        assert_eq!(
            lane.payee.accept_tick(&hijacked),
            Err(TrillionMeshError::InvalidCheckpoint(
                "checkpoint leaf_index != payer_sig.leaf_index"
            ))
        );

        // Also reject forged cp.leaf_index != valid payer_sig.leaf_index (leaf reuse spoofing).
        t2.checkpoint.as_mut().unwrap().leaf_index = 1;
        assert_eq!(
            lane.payee.accept_tick(&t2),
            Err(TrillionMeshError::InvalidCheckpoint(
                "checkpoint leaf_index != payer_sig.leaf_index"
            ))
        );
    }

    #[test]
    fn test_h04_sequence_skipping_past_checkpoint_interval_rejected() {
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            802,
            10_000,
            2_000,
            16,
            4,
        )
        .unwrap();

        assert!(lane.emit_and_accept_tick(1, 100).is_ok());
        assert!(lane.emit_and_accept_tick(2, 200).is_ok());
        assert!(lane.emit_and_accept_tick(3, 300).is_ok());

        // Payer attempting to skip seq 4 (the checkpoint boundary) to seq 5 MUST fail on both sides.
        assert_eq!(
            lane.payer.emit_tick(5, 500),
            Err(TrillionMeshError::NonConsecutiveSequence {
                expected: 4,
                got: 5,
            })
        );

        // Even if a malicious payer manually forges a valid CW-MAC tick at seq 5 skipping seq 4,
        // FastCwPayeeState::accept_tick MUST reject it immediately!
        let pad5 = lane.payer.payer_pads[4];
        let forged_tag = OneTimeCwKey::new(lane.payer.cw_r, pad5)
            .unwrap()
            .mac_elems(FAST_CW_TICK_DOMAIN, &[802u128, 5u128, 500u128])
            .unwrap();
        let skipped_tick = FastCwTick {
            channel_id: 802,
            seq: 5,
            cumulative_paid: 500,
            cw_tag: forged_tag,
            checkpoint: None,
        };
        assert_eq!(
            lane.payee.accept_tick(&skipped_tick),
            Err(TrillionMeshError::NonConsecutiveSequence {
                expected: 4,
                got: 5,
            })
        );
    }

    #[test]
    fn test_h05_msb_channel_id_rejected_to_prevent_slash_nullifier_collision() {
        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        let err = hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 1u64 << 63,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: [1u8; 32],
            payee_addr: [2u8; 32],
            payer_hash_anchor: [0u8; 32],
            deposit: 10_000,
            cheater_bond: 1_000,
        });
        assert!(matches!(err, Err(TrillionMeshError::InvalidConfig(_))));

        let lane_err = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            (1u64 << 63) | 42,
            10_000,
            1_000,
            16,
            4,
        );
        assert!(matches!(lane_err, Err(TrillionMeshError::InvalidConfig(_))));
    }

    #[test]
    fn test_m03_fast_cw_unilateral_close_and_stale_checkpoint_dispute_slash() {
        // 1. Uncontested FastCw unilateral close by honest payee when payer disappears.
        let mut lane1 = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            810,
            10_000,
            2_000,
            16,
            4,
        )
        .unwrap();
        for seq in 1..=4u64 {
            lane1.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let claim1 = lane1.payee.build_unilateral_close_claim().unwrap();

        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 810,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: lane1.payer.payer_addr,
            payee_addr: lane1.payer.payee_addr,
            payer_hash_anchor: [0u8; 32],
            deposit: 10_000,
            cheater_bond: 2_000,
        })
        .unwrap();

        hub.initiate_fast_cw_unilateral_close(&claim1, 100).unwrap();
        assert!(matches!(
            hub.finalize_fast_cw_unilateral_close(810, 159),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature { .. }
            ))
        ));
        let r1 = hub.finalize_fast_cw_unilateral_close(810, 160).unwrap();
        assert!(!r1.slashed_cheater);
        assert_eq!(r1.payee_payout, 2_000);
        assert_eq!(r1.payer_refund, 8_000);
        assert_eq!(hub.balance_of(&lane1.payer.payee_addr), 2_000);
        assert_eq!(hub.balance_of(&lane1.payer.payer_addr), 10_000);

        // 2. Stale FastCw payer-signed unilateral close contested by newer checkpoint -> 100% slash respecting T_maturity.
        let mut lane2 = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            811,
            10_000,
            3_000,
            16,
            4,
        )
        .unwrap();
        for seq in 1..=4u64 {
            lane2.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let stale_cp = lane2.payee.latest_checkpoint().unwrap().clone();
        // C-06: Only an explicit domain-separated payer unilateral-close intent is slashable!
        let stale_claim = lane2
            .payer
            .build_payer_unilateral_close_claim(stale_cp)
            .unwrap();
        for seq in 5..=8u64 {
            lane2.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let newer_claim = lane2.payee.build_unilateral_close_claim().unwrap();

        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 811,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: lane2.payer.payer_addr,
            payee_addr: lane2.payer.payee_addr,
            payer_hash_anchor: [0u8; 32],
            deposit: 10_000,
            cheater_bond: 3_000,
        })
        .unwrap();

        let stale_nullifier = hub.initiate_fast_cw_unilateral_close(&stale_claim, 200).unwrap();
        assert_eq!(
            hub.contest_fast_cw_unilateral_close(&newer_claim, 260),
            Err(TrillionMeshError::DisputeWindowExpired {
                contest_secs: 260,
                ready_at_secs: 260,
            })
        );
        hub.contest_fast_cw_unilateral_close(&newer_claim, 210).unwrap();
        assert!(hub.turnstile().is_nullifier_spent(&stale_nullifier));
        assert!(matches!(
            hub.finalize_slash_exit(811, 269),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::ExitNotMature { .. }
            ))
        ));
        let r2 = hub.finalize_slash_exit(811, 270).unwrap();
        assert!(r2.slashed_cheater);
        assert_eq!(r2.payee_payout, 13_000);
        assert_eq!(hub.balance_of(&lane2.payer.payee_addr), 13_000);
        assert_eq!(hub.balance_of(&lane2.payer.payer_addr), 0);
        assert!(hub.verify_conservation().is_ok());
    }

    #[test]
    fn test_m04_upfront_config_validation_and_abortable_barrier_no_deadlock() {
        // Invalid ticks_per_channel > MAX_HASHCHAIN_STEPS rejected upfront in new().
        let bad_ticks = MultiCoreStreamMesh::new(MultiCoreMeshConfig {
            num_workers: 2,
            ticks_per_channel: (MAX_HASHCHAIN_STEPS as u64) + 1,
            ..MultiCoreMeshConfig::default()
        });
        assert!(matches!(bad_ticks, Err(TrillionMeshError::InvalidConfig(_))));

        // Invalid checkpoint leaf budget > (1 << MAX_TREE_HEIGHT) rejected upfront in new().
        let bad_cp_budget = MultiCoreStreamMesh::new(MultiCoreMeshConfig {
            num_workers: 2,
            ticks_per_channel: (1u64 << MAX_TREE_HEIGHT),
            fast_cw_checkpoint_interval: 1,
            ..MultiCoreMeshConfig::default()
        });
        assert!(matches!(bad_cp_budget, Err(TrillionMeshError::InvalidConfig(_))));

        // AbortableBarrier wakes blocked threads immediately when one worker aborts via Drop guard.
        let start_b = AbortableBarrier::new(3);
        let end_b = AbortableBarrier::new(3);
        thread::scope(|s| {
            let sb = &start_b;
            let eb = &end_b;
            let h1 = s.spawn(move || sb.wait());
            let h2 = s.spawn(move || {
                let _guard = BarrierAbortGuard {
                    start: sb,
                    end: eb,
                    disarmed: false,
                };
                // Simulate early error return before reaching start_b.wait()!
            });
            let coord_ok = start_b.wait();
            assert!(!coord_ok);
            assert!(!h1.join().unwrap());
            h2.join().unwrap();
        });
    }

    #[test]
    fn test_r14_c06_malicious_payee_cannot_frame_honest_payer_with_old_checkpoint() {
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            910,
            10_000,
            4_000,
            16,
            4,
        )
        .unwrap();

        for seq in 1..=4u64 {
            lane.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let cp1_claim = lane.payee.build_unilateral_close_claim().unwrap();
        assert!(cp1_claim.payer_close_intent.is_none());

        for seq in 5..=8u64 {
            lane.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let cp2_claim = lane.payee.build_unilateral_close_claim().unwrap();

        // Malicious payee tries to forge payer_close_intent by replaying ordinary streaming checkpoint sig!
        let mut forged_intent_claim = cp1_claim.clone();
        forged_intent_claim.payer_close_intent = Some(FastCwPayerUnilateralCloseIntent {
            channel_id: 910,
            seq: cp1_claim.checkpoint.seq,
            cumulative_paid: cp1_claim.checkpoint.cumulative_paid,
            leaf_index: cp1_claim.checkpoint.leaf_index,
            payer_sig: cp1_claim.checkpoint.payer_sig.clone(),
        });

        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 910,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: lane.payer.payer_addr,
            payee_addr: lane.payer.payee_addr,
            payer_hash_anchor: [0u8; 32],
            deposit: 10_000,
            cheater_bond: 4_000,
        })
        .unwrap();

        // Forged intent using non-reserved leaf / wrong domain MUST fail verification!
        assert!(matches!(
            hub.initiate_fast_cw_unilateral_close(&forged_intent_claim, 100),
            Err(TrillionMeshError::InvalidCheckpoint(_))
        ));

        // Malicious payee submits ordinary streaming cp1 (payer_close_intent: None), then contests with cp2.
        let n1 = hub.initiate_fast_cw_unilateral_close(&cp1_claim, 100).unwrap();
        let n2 = hub.contest_fast_cw_unilateral_close(&cp2_claim, 110).unwrap();
        // Payout is superseded in-place (same nullifier, ZERO false slashing of honest payer!).
        assert_eq!(n1, n2);
        assert_eq!(
            hub.finalize_slash_exit(910, 200),
            Err(TrillionMeshError::NoPendingExit(910))
        );
        let receipt = hub.finalize_fast_cw_unilateral_close(910, 160).unwrap();
        assert!(!receipt.slashed_cheater);
        assert_eq!(receipt.payee_payout, 4_000);
        assert_eq!(receipt.payer_refund, 6_000);
        assert_eq!(receipt.cheater_bond_returned_to_payer, 4_000);
        assert_eq!(hub.balance_of(&lane.payer.payee_addr), 4_000);
        assert_eq!(hub.balance_of(&lane.payer.payer_addr), 10_000);
        assert!(hub.verify_conservation().is_ok());
    }

    #[test]
    fn test_r14_c07_high_seq_zero_payout_griefing_still_contested_and_slashed() {
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            911,
            10_000,
            5_000,
            16,
            4,
        )
        .unwrap();

        // Honest streaming reaches seq=4, leaf=0, cumulative_paid=2,000.
        for seq in 1..=4u64 {
            lane.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let honest_cp_claim = lane.payee.build_unilateral_close_claim().unwrap();

        // Dishonest payer fabricates seq=u64::MAX -> rejected by MAX_FAST_CW_SEQ bound!
        let max_digest = FastCwCheckpoint::canonical_digest(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            911,
            &lane.payer.payer_addr,
            &lane.payer.payee_addr,
            u64::MAX,
            0,
        );
        let max_sig = lane
            .payer
            .payer_tree
            .sign_leaf_raw(
                &lane.payer.payer_seed,
                lane.payer.unilateral_close_reserved_leaf - 2,
                TxDomain::Express,
                DEFAULT_MESH_CHAIN_ID,
                &max_digest,
            )
            .unwrap();
        let u64_max_claim = FastCwUnilateralCloseClaim {
            channel_id: 911,
            checkpoint: FastCwCheckpoint {
                channel_id: 911,
                seq: u64::MAX,
                cumulative_paid: 0,
                leaf_index: lane.payer.unilateral_close_reserved_leaf - 2,
                payer_sig: max_sig,
            },
            payer_pubkey: lane.payer.pubkey(),
            payer_close_intent: None,
            payee_close_auth: None,
        };

        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 911,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: lane.payer.payer_addr,
            payee_addr: lane.payer.payee_addr,
            payer_hash_anchor: [0u8; 32],
            deposit: 10_000,
            cheater_bond: 5_000,
        })
        .unwrap();

        assert_eq!(
            hub.initiate_fast_cw_unilateral_close(&u64_max_claim, 100),
            Err(TrillionMeshError::InvalidCheckpoint(
                "unilateral checkpoint seq exceeds MAX_FAST_CW_SEQ"
            ))
        );

        // Dishonest payer fabricates high seq = MAX_FAST_CW_SEQ, high leaf = unilateral - 1,
        // cumulative_paid = 0:
        // 1) Without payer_close_intent or payee_close_auth -> REJECTED by HIGH-22!
        let fake_leaf = lane.payer.unilateral_close_reserved_leaf - 1;
        let fake_digest = FastCwCheckpoint::canonical_digest(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            911,
            &lane.payer.payer_addr,
            &lane.payer.payee_addr,
            MAX_FAST_CW_SEQ,
            0,
        );
        let fake_sig = lane
            .payer
            .payer_tree
            .sign_leaf_raw(
                &lane.payer.payer_seed,
                fake_leaf,
                TxDomain::Express,
                DEFAULT_MESH_CHAIN_ID,
                &fake_digest,
            )
            .unwrap();
        let fake_cp = FastCwCheckpoint {
            channel_id: 911,
            seq: MAX_FAST_CW_SEQ,
            cumulative_paid: 0,
            leaf_index: fake_leaf,
            payer_sig: fake_sig,
        };
        let unauth_high_seq_claim = FastCwUnilateralCloseClaim {
            channel_id: 911,
            checkpoint: fake_cp.clone(),
            payer_pubkey: lane.payer.pubkey(),
            payer_close_intent: None,
            payee_close_auth: None,
        };
        assert!(matches!(
            hub.initiate_fast_cw_unilateral_close(&unauth_high_seq_claim, 100),
            Err(TrillionMeshError::InvalidCheckpoint(_))
        ));
        // 2) With explicit payer_close_intent -> accepted as slashable, then contested & 100% slashed!
        let fake_high_seq_zero_claim = lane
            .payer
            .build_payer_unilateral_close_claim(fake_cp)
            .unwrap();

        let fake_nullifier = hub
            .initiate_fast_cw_unilateral_close(&fake_high_seq_zero_claim, 100)
            .unwrap();

        // Honest payee contests with lower seq=4, lower leaf=0, strictly HIGHER cumulative_paid=2,000!
        let _slash_nullifier = hub
            .contest_fast_cw_unilateral_close(&honest_cp_claim, 110)
            .expect("C-07: strictly higher cumulative_paid MUST always contest & slash high-seq 0-payout");
        assert!(hub.turnstile().is_nullifier_spent(&fake_nullifier));
        let receipt = hub.finalize_slash_exit(911, 170).unwrap();
        assert!(receipt.slashed_cheater);
        assert_eq!(receipt.payee_payout, 15_000);
        assert_eq!(hub.balance_of(&lane.payer.payee_addr), 15_000);
        assert_eq!(hub.balance_of(&lane.payer.payer_addr), 0);
        assert!(hub.verify_conservation().is_ok());
    }

    #[test]
    fn test_r14_h10_m07_b01_atomic_dispute_prevalidation_overflow_and_zero_checkpoint_rejected() {
        // 1. H-10: If turnstile is frozen (or nullifier table full) when contesting,
        // `contest_fast_cw_unilateral_close` MUST fail BEFORE cancelling pending nullifier!
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            912,
            10_000,
            2_000,
            16,
            4,
        )
        .unwrap();
        for seq in 1..=4u64 {
            lane.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let stale_cp = lane.payee.latest_checkpoint().unwrap().clone();
        let stale_payer_claim = lane
            .payer
            .build_payer_unilateral_close_claim(stale_cp)
            .unwrap();
        for seq in 5..=8u64 {
            lane.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let newer_claim = lane.payee.build_unilateral_close_claim().unwrap();

        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 912,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: lane.payer.payer_addr,
            payee_addr: lane.payer.payee_addr,
            payer_hash_anchor: [0u8; 32],
            deposit: 10_000,
            cheater_bond: 2_000,
        })
        .unwrap();

        let pending_nullifier = hub
            .initiate_fast_cw_unilateral_close(&stale_payer_claim, 100)
            .unwrap();
        // Freeze turnstile -> initiate_exit would fail with SubnetFrozen.
        hub.turnstile_mut().freeze_subnet();
        assert_eq!(
            hub.contest_fast_cw_unilateral_close(&newer_claim, 110),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::SubnetFrozen(DEFAULT_MESH_SUBNET_ID)
            ))
        );
        // Critical H-10 invariant: pending_nullifier MUST still be pending (NOT burned!) so funds
        // are never permanently orphaned!
        assert!(hub.turnstile().is_nullifier_pending(&pending_nullifier));
        assert!(!hub.turnstile().is_nullifier_spent(&pending_nullifier));
        assert!(hub.verify_conservation().is_ok());

        // 2. H-10 (nullifier table full at MAX_NULLIFIERS = 1): contest fails cleanly before cancel!
        let mut tiny_hub: NettedL1SettlementHub<4, 1> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        tiny_hub
            .register_channel_escrow(ChannelEscrowRegistration {
                channel_id: 912,
                lane_kind: ChannelLaneKind::FastCw,
                payer_addr: lane.payer.payer_addr,
                payee_addr: lane.payer.payee_addr,
                payer_hash_anchor: [0u8; 32],
                deposit: 10_000,
                cheater_bond: 2_000,
            })
            .unwrap();
        let tiny_pending = tiny_hub
            .initiate_fast_cw_unilateral_close(&stale_payer_claim, 100)
            .unwrap();
        // spent_count(0) + pending_count(1) == MAX_NULLIFIERS(1) -> slash initiate_exit cannot fit!
        assert_eq!(
            tiny_hub.contest_fast_cw_unilateral_close(&newer_claim, 110),
            Err(TrillionMeshError::Turnstile(
                MultiAssetTurnstileError::NullifierTableFull
            ))
        );
        assert!(tiny_hub.turnstile().is_nullifier_pending(&tiny_pending));
        assert!(!tiny_hub.turnstile().is_nullifier_spent(&tiny_pending));
        // Pending exit can still be finalized cleanly after T_maturity!
        let r = tiny_hub.finalize_fast_cw_unilateral_close(912, 160).unwrap();
        assert_eq!(r.payee_payout, 2_000);
        assert!(tiny_hub.verify_conservation().is_ok());

        // 3. M-07: Pre-check total_ticks_netted overflow BEFORE calling turnstile.finalize_exit!
        let mut ovf_hub: NettedL1SettlementHub<4, 8> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        ovf_hub
            .register_channel_escrow(ChannelEscrowRegistration {
                channel_id: 912,
                lane_kind: ChannelLaneKind::FastCw,
                payer_addr: lane.payer.payer_addr,
                payee_addr: lane.payer.payee_addr,
                payer_hash_anchor: [0u8; 32],
                deposit: 10_000,
                cheater_bond: 2_000,
            })
            .unwrap();
        let ovf_pending = ovf_hub
            .initiate_fast_cw_unilateral_close(&stale_payer_claim, 100)
            .unwrap();
        ovf_hub.total_ticks_netted = u64::MAX - 1;
        assert_eq!(
            ovf_hub.finalize_fast_cw_unilateral_close(912, 160),
            Err(TrillionMeshError::ArithmeticOverflow(
                "total_ticks_netted overflow"
            ))
        );
        // Critical M-07 invariant: turnstile.finalize_exit was NEVER called! Escrow & pending remain intact!
        assert!(ovf_hub.turnstile().is_nullifier_pending(&ovf_pending));
        assert_eq!(ovf_hub.turnstile().escrowed_balance(), 12_000);
        assert!(ovf_hub.verify_conservation().is_ok());

        // 4. B-01: Zero-checkpoint FastCw benchmark config MUST be rejected!
        let zero_cp_mesh = MultiCoreStreamMesh::new(MultiCoreMeshConfig {
            num_workers: 1,
            channels_per_worker: 1,
            ticks_per_channel: 100,
            fast_cw_checkpoint_interval: 256,
            ..MultiCoreMeshConfig::default()
        })
        .unwrap();
        assert!(matches!(
            zero_cp_mesh.run_fast_cw_mesh(),
            Err(TrillionMeshError::InvalidConfig(_))
        ));
    }

    #[test]
    fn test_r15_crit7_high22_med15_lane_isolation_payee_auth_and_single_use_leaf() {
        // 1. CRIT-7: ItStreamChannel payer MUST NOT be able to hijack unilateral close via
        // `initiate_fast_cw_unilateral_close` (`cumulative_paid = 0`) to steal streamed funds!
        let (payer_seed, payer_tree) = generate_fresh_ots_keypair(MIN_TREE_HEIGHT).unwrap();
        let (_payee_seed, payee_tree) = generate_fresh_ots_keypair(MIN_TREE_HEIGHT).unwrap();
        let payer_addr = payer_tree.public_key().root;
        let payee_addr = payee_tree.public_key().root;
        let deleg = SessionDelegationHeader {
            chain_id: DEFAULT_MESH_CHAIN_ID,
            shard_id: DEFAULT_MESH_SUBNET_ID as u16,
            session_key_root: payer_addr,
            max_spend_cap: 100_000,
            epoch_start: 0,
            epoch_end: 1_000,
            allowed_lane: CAP_DOMAIN_STREAM_CHANNEL,
        };
        let mut it_ch =
            ItStreamChannel::open(950, deleg, 1, payer_addr, payee_addr, 50_000, 10_000, 64)
                .unwrap();
        for seq in 1..=10u64 {
            let tk = it_ch.emit_tick(5, seq, seq * 5_000).unwrap();
            it_ch.accept_tick(5, tk).unwrap();
        }
        let mut hub: NettedL1SettlementHub<16, 64> = NettedL1SettlementHub::new(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            60,
        );
        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 950,
            lane_kind: ChannelLaneKind::ItStream,
            payer_addr,
            payee_addr,
            payer_hash_anchor: it_ch.payer_hash_anchor,
            deposit: 50_000,
            cheater_bond: 10_000,
        })
        .unwrap();

        // Dishonest ItStreamChannel payer signs a fabricated FastCwCheckpoint (cumulative_paid = 0)
        // AND even signs a payer_close_intent, attempting to hijack close through FastCw lane!
        let hijack_cp_digest = FastCwCheckpoint::canonical_digest(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            950,
            &payer_addr,
            &payee_addr,
            1,
            0,
        );
        let hijack_cp_sig = payer_tree
            .sign_leaf_raw(&payer_seed, 0, TxDomain::Express, DEFAULT_MESH_CHAIN_ID, &hijack_cp_digest)
            .unwrap();
        let hijack_intent_leaf = (1u32 << MIN_TREE_HEIGHT) - 2;
        let hijack_intent_digest = FastCwPayerUnilateralCloseIntent::canonical_digest(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            950,
            &payer_addr,
            &payee_addr,
            1,
            0,
        );
        let hijack_intent_sig = payer_tree
            .sign_leaf_raw(
                &payer_seed,
                hijack_intent_leaf,
                TxDomain::Express,
                DEFAULT_MESH_CHAIN_ID,
                &hijack_intent_digest,
            )
            .unwrap();
        let hijack_claim = FastCwUnilateralCloseClaim {
            channel_id: 950,
            checkpoint: FastCwCheckpoint {
                channel_id: 950,
                seq: 1,
                cumulative_paid: 0,
                leaf_index: 0,
                payer_sig: hijack_cp_sig,
            },
            payer_pubkey: payer_tree.public_key(),
            payer_close_intent: Some(FastCwPayerUnilateralCloseIntent {
                channel_id: 950,
                seq: 1,
                cumulative_paid: 0,
                leaf_index: hijack_intent_leaf,
                payer_sig: hijack_intent_sig,
            }),
            payee_close_auth: None,
        };
        assert!(matches!(
            hub.initiate_fast_cw_unilateral_close(&hijack_claim, 100),
            Err(TrillionMeshError::InvalidCheckpoint(_))
        ));

        // 2. HIGH-22 & MED-15: FastCwStreamLane payer cannot bypass slashing via
        // `payer_close_intent: None`, AND `build_payer_unilateral_close_claim` forbids leaf reuse!
        let mut lane = FastCwStreamLane::open(
            DEFAULT_MESH_CHAIN_ID,
            DEFAULT_MESH_SUBNET_ID,
            NATIVE_VRNM_ASSET_ID,
            951,
            10_000,
            3_000,
            16,
            4,
        )
        .unwrap();
        for seq in 1..=4u64 {
            lane.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let cp1 = lane.payee.latest_checkpoint().unwrap().clone();
        for seq in 5..=8u64 {
            lane.emit_and_accept_tick(seq, seq * 500).unwrap();
        }
        let cp2 = lane.payee.latest_checkpoint().unwrap().clone();

        hub.register_channel_escrow(ChannelEscrowRegistration {
            channel_id: 951,
            lane_kind: ChannelLaneKind::FastCw,
            payer_addr: lane.payer.payer_addr,
            payee_addr: lane.payer.payee_addr,
            payer_hash_anchor: [0u8; 32],
            deposit: 10_000,
            cheater_bond: 3_000,
        })
        .unwrap();

        // HIGH-22: Unauthenticated payer submission with `payer_close_intent: None` MUST fail!
        let unauth_stale = FastCwUnilateralCloseClaim {
            channel_id: 951,
            checkpoint: cp1.clone(),
            payer_pubkey: lane.payer.pubkey(),
            payer_close_intent: None,
            payee_close_auth: None,
        };
        assert!(matches!(
            hub.initiate_fast_cw_unilateral_close(&unauth_stale, 100),
            Err(TrillionMeshError::InvalidCheckpoint(_))
        ));

        // MED-15: First call to `build_payer_unilateral_close_claim` consumes reserved leaf;
        // second call on a distinct checkpoint MUST fail (zero WOTS+ leaf reuse)!
        let _claim_once = lane
            .payer
            .build_payer_unilateral_close_claim(cp1)
            .expect("first payer unilateral close claim succeeds");
        assert!(matches!(
            lane.payer.build_payer_unilateral_close_claim(cp2),
            Err(TrillionMeshError::InvalidCheckpoint(_))
        ));
    }
}
