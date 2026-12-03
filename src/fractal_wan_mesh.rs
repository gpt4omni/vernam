//! Fractal Autonomous Geo-Shard Mesh, Homomorphic Algebraic State-Delta Netting,
//! Reed-Solomon Erasure-Coded Data Availability over `F_(2^127 - 1)`, and 1-Hop Atomic
//! Cross-Shard Teleportation for Vernam (VRNM).
//!
//! Zero external crates (`std`-only Rust edition 2024).
//!
//! # Architecture Overview
//! 1. **Autonomous Geo-Shards (`FractalShardMesh`, `M = 1..=1024+`)**:
//!    Computes physically grounded per-validator NIC budgets and explicitly labels multi-shard
//!    aggregate throughput as linear scaling extrapolation from measured single-shard TCP TPS.
//! 2. **Homomorphic State-Delta Netting (`HomomorphicDeltaNetter`)**:
//!    Folds epoch bursts into sorted unique account deltas verifying exact integer zero-sum
//!    conservation in Z (not merely `mod PRIME_P`), full 64-bit amount binding, and an exact
//!    176-byte [`ShardCheckpointHeader`].
//! 3. **Zero-Dep Systematic Reed-Solomon DA over `F_(2^127 - 1)` (`RsErasureDa`)**:
//!    Splits shard batches into `(k, n)` erasure-coded shreds committed with a SHA3-256 Merkle
//!    tree (`da_root`), per-shred inclusion proofs, strict payload length bounds, and full
//!    codeword consistency verification on decode.
//! 4. **Lock-Free 1-Hop Cross-Shard Teleportation (`AtomicShardTeleportNode`)**:
//!    Moves coins and `OwnedObject`s across shards using single-use per-receipt pads, collision-free
//!    canonical limb encoding with explicit `has_object` bit, authenticated immutable checkpoints,
//!    and checked arithmetic.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;

use crate::ct_hardening::ct_eq_bytes;
use crate::field::{
    PRIME_P, add_mod, ct_eq_16, ct_eq_u128, mul_mod, reduce, sub_mod, try_inv_mod,
};
use crate::keccak::sha3_256_domain;
use crate::safety_finality::{ConsensusAuthVerifier, ValidatorVoteSig};
use crate::simd_field::{horner_stride8_batch_f127, precompute_r_pows_8};
use crate::tokenomics::ValidatorId;

/// Exact wire size of a [`ShardCheckpointHeader`] (176 bytes with full 32-byte `prev_root`,
/// `new_root`, `delta_cw_digest`, and `da_root`, C-05, H-16).
pub const SHARD_CHECKPOINT_HEADER_LEN: usize = 176;

/// Exact wire size of one [`AccountNetDelta`] (`4 B account_id + 16 B i128 = 20 B`).
pub const ACCOUNT_NET_DELTA_WIRE_LEN: usize = 20;

/// Strict wire cap for compact shard-delta fraud proofs fitting inside `16,384 B` `UniversalFraudCert` (H-10).
pub const MAX_COMPACT_SHARD_FRAUD_BYTES: usize = 15_360;

/// Maximum permitted absolute net delta per account in one epoch (`< 2^100 << PRIME_P`).
pub const MAX_ABS_NET_DELTA: i128 = 1i128 << 100;

/// Maximum permitted RS-DA payload size in bytes (16 MiB) to prevent allocation DoS.
pub const MAX_DA_PAYLOAD_BYTES: usize = 16 * 1024 * 1024;

/// Maximum teleport time-to-live in epochs (`expiry_epoch <= src_epoch + MAX_TELEPORT_TTL`, C-06).
pub const MAX_TELEPORT_TTL: u64 = 128;

/// Maximum outbox Merkle proof depth for teleport receipts (M-14).
pub const MAX_TELEPORT_MERKLE_DEPTH: usize = 32;

/// Errors returned by the Fractal WAN Mesh, Homomorphic Netter, RS-DA, and Teleport layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FractalMeshError {
    InvalidParameters(&'static str),
    SupplyConservationViolation { net_sum_mod_p: u128 },
    InvalidCheckpointHeader(&'static str),
    InsufficientDaShreds { have: usize, need: usize },
    DuplicateShredIndex(usize),
    InvalidShredIndex(usize),
    InvalidDaProof(&'static str),
    InvalidTeleportProof,
    TeleportNullifierReplayed([u8; 32]),
    ShardOutOfRange(u16),
    InsufficientBalance,
    ArithmeticOverflow(&'static str),
    ObjectAlreadyExists(u64),
    TeleportExpired,
    TeleportNotExpired,
}

impl fmt::Display for FractalMeshError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for FractalMeshError {}

// ============================================================================
// 1. Exact 176-Byte `ShardCheckpointHeader` & `HomomorphicDeltaNetter`
// ============================================================================

/// Compact **176-byte** global beacon checkpoint emitted by an autonomous shard after netting
/// an epoch burst (full 32-byte collision-resistant SHA3-256 `prev_root`, `new_root`,
/// `delta_cw_digest`, and `da_root`, C-05, H-16).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShardCheckpointHeader {
    pub shard_id: u16,
    pub flags: u16,
    pub tx_count: u32,
    pub epoch: u64,
    pub net_delta_count: u32,
    pub da_k: u16,
    pub da_n: u16,
    pub prev_root: [u8; 32],
    pub new_root: [u8; 32],
    pub delta_cw_digest: [u8; 32],
    pub rlc_proof_tag: [u8; 16],
    pub da_root: [u8; 32],
    pub supply_zero_tag: [u8; 8],
}

impl ShardCheckpointHeader {
    /// Zero-allocation exact 176-byte little-endian serialization.
    pub fn to_bytes(&self) -> [u8; SHARD_CHECKPOINT_HEADER_LEN] {
        let mut out = [0u8; SHARD_CHECKPOINT_HEADER_LEN];
        out[0..2].copy_from_slice(&self.shard_id.to_le_bytes());
        out[2..4].copy_from_slice(&self.flags.to_le_bytes());
        out[4..8].copy_from_slice(&self.tx_count.to_le_bytes());
        out[8..16].copy_from_slice(&self.epoch.to_le_bytes());
        out[16..20].copy_from_slice(&self.net_delta_count.to_le_bytes());
        out[20..22].copy_from_slice(&self.da_k.to_le_bytes());
        out[22..24].copy_from_slice(&self.da_n.to_le_bytes());
        out[24..56].copy_from_slice(&self.prev_root);
        out[56..88].copy_from_slice(&self.new_root);
        out[88..120].copy_from_slice(&self.delta_cw_digest);
        out[120..136].copy_from_slice(&self.rlc_proof_tag);
        out[136..168].copy_from_slice(&self.da_root);
        out[168..176].copy_from_slice(&self.supply_zero_tag);
        out
    }

    /// Domain-separated signing message for validator quorum attestation of this checkpoint.
    pub fn signing_bytes(&self) -> [u8; 32] {
        sha3_256_domain(b"VRNM_SHARD_CHECKPOINT_V4", &self.to_bytes())
    }

    /// Decode from an exact 176-byte slice.
    pub fn from_bytes(b: &[u8]) -> Result<Self, FractalMeshError> {
        if b.len() != SHARD_CHECKPOINT_HEADER_LEN {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "expected exact 176-byte ShardCheckpointHeader",
            ));
        }
        Ok(Self {
            shard_id: u16::from_le_bytes(b[0..2].try_into().unwrap()),
            flags: u16::from_le_bytes(b[2..4].try_into().unwrap()),
            tx_count: u32::from_le_bytes(b[4..8].try_into().unwrap()),
            epoch: u64::from_le_bytes(b[8..16].try_into().unwrap()),
            net_delta_count: u32::from_le_bytes(b[16..20].try_into().unwrap()),
            da_k: u16::from_le_bytes(b[20..22].try_into().unwrap()),
            da_n: u16::from_le_bytes(b[22..24].try_into().unwrap()),
            prev_root: b[24..56].try_into().unwrap(),
            new_root: b[56..88].try_into().unwrap(),
            delta_cw_digest: b[88..120].try_into().unwrap(),
            rlc_proof_tag: b[120..136].try_into().unwrap(),
            da_root: b[136..168].try_into().unwrap(),
            supply_zero_tag: b[168..176].try_into().unwrap(),
        })
    }
}

/// Deterministically derive the post-commit RLC challenge `gamma in [2, PRIME_P - 1]` from a
/// committed [`ShardCheckpointHeader`] transcript (C-05: never trust an unbound attacker `gamma`!).
pub fn derive_shard_rlc_gamma(header: &ShardCheckpointHeader) -> u128 {
    let mut buf = Vec::with_capacity(120);
    buf.extend_from_slice(&header.shard_id.to_le_bytes());
    buf.extend_from_slice(&header.epoch.to_le_bytes());
    buf.extend_from_slice(&header.tx_count.to_le_bytes());
    buf.extend_from_slice(&header.net_delta_count.to_le_bytes());
    buf.extend_from_slice(&header.prev_root);
    buf.extend_from_slice(&header.delta_cw_digest);
    buf.extend_from_slice(&header.da_root);
    let h = sha3_256_domain(b"VRNM_SHARD_RLC_GAMMA_V3", &buf);
    let g = reduce(u128::from_le_bytes(h[0..16].try_into().unwrap()) & ((1u128 << 127) - 1));
    if g < 2 { 2 } else { g }
}

/// Net state change for one active account after homomorphic epoch netting.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AccountNetDelta {
    pub account_id: u32,
    pub net_delta: i128,
}

/// Output of [`HomomorphicDeltaNetter::net_epoch_batch`].
#[derive(Debug, Clone)]
pub struct NettedEpochPackage {
    pub header: ShardCheckpointHeader,
    pub deltas: Vec<AccountNetDelta>,
    /// Raw bytes if every transaction had been broadcast globally without netting (`tx_count * 16 B`).
    pub raw_tx_bytes: usize,
    /// Netted state-delta + 176B checkpoint bytes (`176 + deltas.len() * 20`).
    pub netted_delta_bytes: usize,
    /// Compression ratio `raw_tx_bytes / netted_delta_bytes`.
    pub compression_ratio: f64,
}

/// Homomorphic Algebraic State-Delta Netter over `F_(2^127 - 1)` and exact integer Z.
pub struct HomomorphicDeltaNetter;

/// Internal/leaf node of the canonical ordered Merkle Sum Tree committing to `AccountNetDelta`s
/// (C-28 / H-12: commits subtree `height` and canonical left-complete balance so skewed depth->32
/// caterpillar trees are provably slashable at depth `<= 32`!).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeltaSumNode {
    pub hash: [u8; 32],
    pub sum: i128,
    pub min_acct: u32,
    pub max_acct: u32,
    pub count: u32,
    /// Canonical subtree height (`0` for leaves, `ceil(log2(count))` for canonical internal nodes).
    pub height: u8,
}

#[inline]
fn canonical_delta_tree_height(count: u32) -> u8 {
    if count <= 1 {
        0
    } else {
        (64 - ((count as u64) - 1).leading_zeros()) as u8
    }
}

impl DeltaSumNode {
    pub const WIRE_LEN: usize = 61;

    pub fn to_bytes(&self) -> [u8; Self::WIRE_LEN] {
        let mut out = [0u8; Self::WIRE_LEN];
        out[0..32].copy_from_slice(&self.hash);
        out[32..48].copy_from_slice(&self.sum.to_le_bytes());
        out[48..52].copy_from_slice(&self.min_acct.to_le_bytes());
        out[52..56].copy_from_slice(&self.max_acct.to_le_bytes());
        out[56..60].copy_from_slice(&self.count.to_le_bytes());
        out[60] = self.height;
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, FractalMeshError> {
        if b.len() != Self::WIRE_LEN {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "invalid DeltaSumNode byte length",
            ));
        }
        let mut hash = [0u8; 32];
        hash.copy_from_slice(&b[0..32]);
        Ok(Self {
            hash,
            sum: i128::from_le_bytes(b[32..48].try_into().unwrap()),
            min_acct: u32::from_le_bytes(b[48..52].try_into().unwrap()),
            max_acct: u32::from_le_bytes(b[52..56].try_into().unwrap()),
            count: u32::from_le_bytes(b[56..60].try_into().unwrap()),
            height: b[60],
        })
    }
}

fn hash_delta_sum_leaf(leaf_index: u32, account_id: u32, net_delta: i128) -> [u8; 32] {
    let mut buf = [0u8; 24];
    buf[0..4].copy_from_slice(&leaf_index.to_le_bytes());
    buf[4..8].copy_from_slice(&account_id.to_le_bytes());
    buf[8..24].copy_from_slice(&net_delta.to_le_bytes());
    sha3_256_domain(b"VRNM_DELTA_SUM_LEAF_V3", &buf)
}

fn hash_delta_sum_internal(left: &DeltaSumNode, right: &DeltaSumNode) -> [u8; 32] {
    let mut buf = [0u8; DeltaSumNode::WIRE_LEN * 2];
    buf[0..DeltaSumNode::WIRE_LEN].copy_from_slice(&left.to_bytes());
    buf[DeltaSumNode::WIRE_LEN..].copy_from_slice(&right.to_bytes());
    sha3_256_domain(b"VRNM_DELTA_SUM_NODE_V3", &buf)
}

fn hash_delta_sum_root(root: &DeltaSumNode) -> [u8; 32] {
    sha3_256_domain(b"VRNM_DELTA_SUM_ROOT_V3", &root.to_bytes())
}

fn combine_delta_sum_nodes(left: &DeltaSumNode, right: &DeltaSumNode) -> DeltaSumNode {
    DeltaSumNode {
        hash: hash_delta_sum_internal(left, right),
        sum: left.sum.wrapping_add(right.sum),
        min_acct: left.min_acct,
        max_acct: right.max_acct,
        count: left.count.saturating_add(right.count),
        height: left.height.max(right.height).saturating_add(1),
    }
}

fn build_delta_sum_tree_levels(deltas: &[AccountNetDelta]) -> Vec<Vec<DeltaSumNode>> {
    if deltas.is_empty() {
        return Vec::new();
    }
    let mut levels: Vec<Vec<DeltaSumNode>> = Vec::new();
    let leaves: Vec<DeltaSumNode> = deltas
        .iter()
        .enumerate()
        .map(|(i, d)| DeltaSumNode {
            hash: hash_delta_sum_leaf(i as u32, d.account_id, d.net_delta),
            sum: d.net_delta,
            min_acct: d.account_id,
            max_acct: d.account_id,
            count: 1,
            height: 0,
        })
        .collect();
    levels.push(leaves);
    while levels.last().unwrap().len() > 1 {
        let prev = levels.last().unwrap();
        let mut next = Vec::with_capacity(prev.len().div_ceil(2));
        let mut idx = 0usize;
        while idx < prev.len() {
            if idx + 1 < prev.len() {
                next.push(combine_delta_sum_nodes(&prev[idx], &prev[idx + 1]));
            } else {
                // Canonical odd-node promotion (no fake zero leaves; exact count & account range).
                next.push(prev[idx]);
            }
            idx += 2;
        }
        levels.push(next);
    }
    levels
}

fn extract_delta_sum_merkle_path(
    levels: &[Vec<DeltaSumNode>],
    start_level: usize,
    mut pos: usize,
) -> Vec<(bool, DeltaSumNode)> {
    let mut path = Vec::new();
    for level in &levels[start_level..levels.len().saturating_sub(1)] {
        if pos % 2 == 0 {
            if pos + 1 < level.len() {
                // Sibling is on the right (`is_right_sibling = true`).
                path.push((true, level[pos + 1]));
            }
        } else {
            // Sibling is on the left (`is_right_sibling = false`).
            path.push((false, level[pos - 1]));
        }
        pos /= 2;
    }
    path
}

/// Compact O(log N) Merkle Sum Tree fraud witness proving a fraudulent `ShardCheckpointHeader`
/// of ANY `net_delta_count` (including `>= 759` accounts, e.g. `1,024` or `100,000`, C-28)
/// in `< 2 KB` (`<< MAX_COMPACT_SHARD_FRAUD_BYTES = 15_360`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeltaSumMerkleFraud {
    /// Root sum is non-zero (`root.sum != 0`) or committed count mismatches `net_delta_count` (261 B total!).
    RootViolation { root: DeltaSumNode },
    /// A single leaf violates `net_delta != 0`, `|net_delta| <= MAX_ABS_NET_DELTA`, OR its
    /// committed `claimed_leaf` metadata (`sum`, `min_acct`, `max_acct`, `count`) disagrees with `leaf` (C-06).
    LeafViolation {
        leaf_index: u32,
        leaf: AccountNetDelta,
        claimed_leaf: DeltaSumNode,
        path: Vec<(bool, DeltaSumNode)>,
    },
    /// Two sibling subtrees violate strictly increasing `account_id` order (`left.max_acct >= right.min_acct`).
    OrderViolation {
        left: DeltaSumNode,
        right: DeltaSumNode,
        path: Vec<(bool, DeltaSumNode)>,
    },
    /// An internal node's claimed metadata (`sum`, `min_acct`, `max_acct`, `count`, or strict
    /// account ordering `left.max_acct < right.min_acct`) disagrees with `(left, right)` (C-06).
    InternalNodeViolation {
        claimed_parent: DeltaSumNode,
        left: DeltaSumNode,
        right: DeltaSumNode,
        path: Vec<(bool, DeltaSumNode)>,
    },
    /// Header commits to `VRNM_DELTA_SUM_EMPTY_V3` while claiming `net_delta_count != 0` (C-06).
    EmptyCountMismatch,
}

/// Compute the canonical 32-byte Merkle Sum Tree root over `deltas` (C-28).
fn compute_deltas_merkle_sum_root(deltas: &[AccountNetDelta]) -> [u8; 32] {
    if deltas.is_empty() {
        return sha3_256_domain(b"VRNM_DELTA_SUM_EMPTY_V3", &[]);
    }
    let levels = build_delta_sum_tree_levels(deltas);
    let root = levels.last().unwrap()[0];
    hash_delta_sum_root(&root)
}

impl HomomorphicDeltaNetter {
    /// Checked conversion of a signed `i128` delta into canonical `F_(2^127 - 1)` rejecting
    /// `|delta| >= PRIME_P` (C-05: eliminates `i128::MAX == PRIME_P` equivalence!).
    #[inline]
    pub fn signed_to_field_checked(delta: i128) -> Result<u128, FractalMeshError> {
        if delta.unsigned_abs() >= PRIME_P {
            return Err(FractalMeshError::SupplyConservationViolation {
                net_sum_mod_p: reduce(delta.unsigned_abs()),
            });
        }
        if delta >= 0 {
            Ok(delta as u128)
        } else {
            Ok(sub_mod(0, delta.unsigned_abs()))
        }
    }

    /// Convert a signed `i128` delta into canonical `F_(2^127 - 1)`.
    #[inline]
    pub fn signed_to_field(delta: i128) -> u128 {
        if delta >= 0 {
            reduce(delta as u128)
        } else {
            sub_mod(0, reduce(delta.unsigned_abs()))
        }
    }

    /// Collision-resistant 32-byte Merkle Sum Tree root over exact canonical signed `i128`
    /// `(account_id, net_delta)` encodings (C-05, C-28: enables O(log N) `< 2 KB` compact fraud
    /// proofs for checkpoints touching ANY number of accounts, including `>= 759`!).
    pub fn compute_deltas_digest(deltas: &[AccountNetDelta]) -> [u8; 32] {
        compute_deltas_merkle_sum_root(deltas)
    }

    /// Deterministic 32-byte shard `state_commit` chaining `prev_root` and `delta_digest` (H-16).
    pub fn compute_state_commit(prev_root: &[u8; 32], delta_digest: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 64];
        buf[0..32].copy_from_slice(prev_root);
        buf[32..64].copy_from_slice(delta_digest);
        sha3_256_domain(b"VRNM_SHARD_STATE_COMMIT_V3", &buf)
    }

    /// Empty teleport outbox Merkle root (used when an epoch emits zero outgoing teleports, H-16).
    pub fn empty_outbox_root() -> [u8; 32] {
        build_teleport_merkle_tree(&[]).0
    }

    /// Encode full 64-bit `(sender, recipient, amount)` tuples into canonical `< PRIME_P` limbs
    /// without dropping any bits of `amounts[i]`.
    fn encode_raw_batch_limbs(senders: &[u32], recipients: &[u32], amounts: &[u64]) -> Vec<u128> {
        let n = senders.len();
        let mut raw_limbs = Vec::with_capacity(n * 2);
        for i in 0..n {
            let w0 = (senders[i] as u128) | ((recipients[i] as u128) << 32);
            let w1 = amounts[i] as u128;
            raw_limbs.push(w0);
            raw_limbs.push(w1);
        }
        raw_limbs
    }

    /// Compute the deterministic 8-byte `supply_zero_tag` binding full 32-byte `new_root`,
    /// `rlc_proof_tag`, `net_delta_count`, and `tx_count`.
    fn compute_supply_zero_tag(
        new_root: &[u8; 32],
        rlc_proof_tag: &[u8; 16],
        net_delta_count: u32,
        tx_count: u32,
    ) -> [u8; 8] {
        let mut msg = [0u8; 56];
        msg[0..32].copy_from_slice(new_root);
        msg[32..48].copy_from_slice(rlc_proof_tag);
        msg[48..52].copy_from_slice(&net_delta_count.to_le_bytes());
        msg[52..56].copy_from_slice(&tx_count.to_le_bytes());
        let d = sha3_256_domain(b"VRNM_SHARD_SUPPLY_ZERO_V3", &msg);
        let mut tag = [0u8; 8];
        tag.copy_from_slice(&d[0..8]);
        tag
    }

    /// Fold `(senders, recipients, amounts)` into a verified zero-sum [`NettedEpochPackage`]
    /// with a 176-byte [`ShardCheckpointHeader`] unified with `AtomicShardTeleportNode` via
    /// `outbox_root` (C-05, H-16).
    #[allow(clippy::too_many_arguments)]
    pub fn net_epoch_batch_with_outbox(
        shard_id: u16,
        epoch: u64,
        prev_root: [u8; 32],
        outbox_root: [u8; 32],
        da_k: u16,
        da_n: u16,
        da_root: [u8; 32],
        senders: &[u32],
        recipients: &[u32],
        amounts: &[u64],
        _legacy_gamma_unused: u128,
    ) -> Result<NettedEpochPackage, FractalMeshError> {
        let n = senders.len();
        if recipients.len() != n || amounts.len() != n {
            return Err(FractalMeshError::InvalidParameters(
                "mismatched batch slice lengths",
            ));
        }
        let tx_count_u32 = u32::try_from(n).map_err(|_| {
            FractalMeshError::InvalidParameters("tx_count exceeds u32::MAX")
        })?;

        let mut net_map: BTreeMap<u32, i128> = BTreeMap::new();
        for i in 0..n {
            let s = senders[i];
            let r = recipients[i];
            if amounts[i] == 0 {
                return Err(FractalMeshError::InvalidParameters(
                    "zero transfer amount forbidden in shard batch",
                ));
            }
            if s == r {
                return Err(FractalMeshError::InvalidParameters(
                    "self-transfer forbidden in shard batch",
                ));
            }
            let a = amounts[i] as i128;
            let s_entry = net_map.entry(s).or_insert(0);
            *s_entry = s_entry
                .checked_sub(a)
                .ok_or(FractalMeshError::ArithmeticOverflow("sender net delta underflow"))?;
            let r_entry = net_map.entry(r).or_insert(0);
            *r_entry = r_entry
                .checked_add(a)
                .ok_or(FractalMeshError::ArithmeticOverflow("recipient net delta overflow"))?;
        }

        let raw_limbs = Self::encode_raw_batch_limbs(senders, recipients, amounts);

        // Drop zero-net accounts and verify BOTH exact integer zero-sum in Z and mod PRIME_P.
        let mut deltas = Vec::with_capacity(net_map.len());
        let mut supply_sum_f = 0u128;
        let mut exact_int_sum: i128 = 0;

        for (acct, d) in net_map {
            if d == 0 {
                continue;
            }
            if d.unsigned_abs() > (MAX_ABS_NET_DELTA as u128) || d.unsigned_abs() >= PRIME_P {
                return Err(FractalMeshError::SupplyConservationViolation {
                    net_sum_mod_p: Self::signed_to_field(d),
                });
            }
            exact_int_sum = exact_int_sum
                .checked_add(d)
                .ok_or(FractalMeshError::ArithmeticOverflow("exact net delta sum overflow"))?;
            let df = Self::signed_to_field_checked(d)?;
            supply_sum_f = add_mod(supply_sum_f, df);
            deltas.push(AccountNetDelta {
                account_id: acct,
                net_delta: d,
            });
        }

        if exact_int_sum != 0 || !ct_eq_u128(supply_sum_f, 0) {
            return Err(FractalMeshError::SupplyConservationViolation {
                net_sum_mod_p: if supply_sum_f == 0 {
                    Self::signed_to_field(exact_int_sum)
                } else {
                    supply_sum_f
                },
            });
        }

        let net_delta_count_u32 = u32::try_from(deltas.len()).map_err(|_| {
            FractalMeshError::InvalidParameters("net_delta_count exceeds u32::MAX")
        })?;

        // C-05 & H-16: Collision-resistant 32-byte SHA3-256 delta digest + unified 32-byte
        // `new_root = commit_state_and_outbox(compute_state_commit(prev_root, delta_digest), outbox_root)`!
        let delta_digest = Self::compute_deltas_digest(&deltas);
        let state_commit = Self::compute_state_commit(&prev_root, &delta_digest);
        let new_root = AtomicShardTeleportNode::commit_state_and_outbox(&state_commit, &outbox_root);

        let mut header = ShardCheckpointHeader {
            shard_id,
            flags: 1,
            tx_count: tx_count_u32,
            epoch,
            net_delta_count: net_delta_count_u32,
            da_k,
            da_n,
            prev_root,
            new_root,
            delta_cw_digest: delta_digest,
            rlc_proof_tag: [0u8; 16],
            da_root,
            supply_zero_tag: [0u8; 8],
        };
        // C-05: Deterministically derive `gamma` from the committed header transcript!
        let gamma = derive_shard_rlc_gamma(&header);
        let (pows, g8) = precompute_r_pows_8(gamma);
        let raw_rlc = horner_stride8_batch_f127(&raw_limbs, &pows, g8);
        let digest_f = reduce(u128::from_le_bytes(delta_digest[0..16].try_into().unwrap()));
        let rlc_proof = add_mod(mul_mod(raw_rlc, gamma), digest_f);
        let rlc_proof_bytes = rlc_proof.to_le_bytes();
        let supply_zero_tag = Self::compute_supply_zero_tag(
            &new_root,
            &rlc_proof_bytes,
            net_delta_count_u32,
            tx_count_u32,
        );
        header.rlc_proof_tag = rlc_proof_bytes;
        header.supply_zero_tag = supply_zero_tag;

        let raw_tx_bytes = n * 16;
        let netted_delta_bytes =
            SHARD_CHECKPOINT_HEADER_LEN + deltas.len() * ACCOUNT_NET_DELTA_WIRE_LEN;
        let compression_ratio = if netted_delta_bytes > 0 {
            (raw_tx_bytes as f64) / (netted_delta_bytes as f64)
        } else {
            1.0
        };

        Ok(NettedEpochPackage {
            header,
            deltas,
            raw_tx_bytes,
            netted_delta_bytes,
            compression_ratio,
        })
    }

    /// Fold `(senders, recipients, amounts)` into a verified zero-sum [`NettedEpochPackage`]
    /// using the canonical empty outbox root.
    #[allow(clippy::too_many_arguments)]
    pub fn net_epoch_batch(
        shard_id: u16,
        epoch: u64,
        prev_root: [u8; 32],
        da_k: u16,
        da_n: u16,
        da_root: [u8; 32],
        senders: &[u32],
        recipients: &[u32],
        amounts: &[u64],
        rlc_gamma: u128,
    ) -> Result<NettedEpochPackage, FractalMeshError> {
        Self::net_epoch_batch_with_outbox(
            shard_id,
            epoch,
            prev_root,
            Self::empty_outbox_root(),
            da_k,
            da_n,
            da_root,
            senders,
            recipients,
            amounts,
            rlc_gamma,
        )
    }

    /// Verify that a received [`ShardCheckpointHeader`] + `deltas` + `outbox_root` satisfies:
    /// 1. Exact count match (`deltas.len() == header.net_delta_count`).
    /// 2. Strictly sorted unique `account_id`s with non-zero bounded `|net_delta| <= MAX_ABS_NET_DELTA`.
    /// 3. Exact signed integer zero-sum conservation in Z (`exact_int_sum == 0`, preventing mod-P wraparound).
    /// 4. Exact 32-byte SHA3-256 `delta_cw_digest`, unified 32-byte `new_root`, and `supply_zero_tag`.
    pub fn verify_netted_deltas_with_outbox(
        header: &ShardCheckpointHeader,
        deltas: &[AccountNetDelta],
        outbox_root: &[u8; 32],
    ) -> Result<(), FractalMeshError> {
        if deltas.len() != header.net_delta_count as usize {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "deltas length does not match header.net_delta_count",
            ));
        }

        let mut supply_sum = 0u128;
        let mut exact_int_sum: i128 = 0;
        let mut prev_acct: Option<u32> = None;

        for d in deltas {
            if let Some(prev) = prev_acct {
                if d.account_id <= prev {
                    return Err(FractalMeshError::InvalidCheckpointHeader(
                        "deltas must have strictly increasing unique account_ids",
                    ));
                }
            }
            prev_acct = Some(d.account_id);

            if d.net_delta == 0 {
                return Err(FractalMeshError::InvalidCheckpointHeader(
                    "zero net_delta entry is not canonical",
                ));
            }
            if d.net_delta.unsigned_abs() > (MAX_ABS_NET_DELTA as u128)
                || d.net_delta.unsigned_abs() >= PRIME_P
            {
                return Err(FractalMeshError::SupplyConservationViolation {
                    net_sum_mod_p: Self::signed_to_field(d.net_delta),
                });
            }
            exact_int_sum = exact_int_sum.checked_add(d.net_delta).ok_or(
                FractalMeshError::SupplyConservationViolation {
                    net_sum_mod_p: u128::MAX,
                },
            )?;

            let df = Self::signed_to_field_checked(d.net_delta)?;
            supply_sum = add_mod(supply_sum, df);
        }

        if exact_int_sum != 0 || !ct_eq_u128(supply_sum, 0) {
            return Err(FractalMeshError::SupplyConservationViolation {
                net_sum_mod_p: if supply_sum == 0 {
                    exact_int_sum.unsigned_abs()
                } else {
                    supply_sum
                },
            });
        }

        let digest = Self::compute_deltas_digest(deltas);
        if !ct_eq_bytes(&digest, &header.delta_cw_digest) {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "delta_cw_digest mismatch",
            ));
        }
        let state_commit = Self::compute_state_commit(&header.prev_root, &digest);
        let expected_root =
            AtomicShardTeleportNode::commit_state_and_outbox(&state_commit, outbox_root);
        if !ct_eq_bytes(&expected_root, &header.new_root) {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "new_root chain mismatch",
            ));
        }
        let expected_sz_tag = Self::compute_supply_zero_tag(
            &header.new_root,
            &header.rlc_proof_tag,
            header.net_delta_count,
            header.tx_count,
        );
        if !ct_eq_bytes(&expected_sz_tag, &header.supply_zero_tag) {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "supply_zero_tag mismatch",
            ));
        }
        Ok(())
    }

    /// Verify netted deltas assuming the canonical empty outbox root.
    pub fn verify_netted_deltas(
        header: &ShardCheckpointHeader,
        deltas: &[AccountNetDelta],
        _legacy_gamma_unused: u128,
    ) -> Result<(), FractalMeshError> {
        Self::verify_netted_deltas_with_outbox(header, deltas, &Self::empty_outbox_root())
    }

    /// Verify netted deltas AND recompute exact 1-to-1 per-account net deltas from the raw
    /// transaction batch against an explicit `outbox_root` (H-06: works on epochs emitting `>= 1`
    /// cross-shard teleport as well as empty-outbox epochs!).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_netted_deltas_with_raw_batch_and_outbox(
        header: &ShardCheckpointHeader,
        deltas: &[AccountNetDelta],
        outbox_root: &[u8; 32],
        senders: &[u32],
        recipients: &[u32],
        amounts: &[u64],
        _legacy_gamma_unused: u128,
    ) -> Result<(), FractalMeshError> {
        Self::verify_netted_deltas_with_outbox(header, deltas, outbox_root)?;
        let n = senders.len();
        if recipients.len() != n || amounts.len() != n || n != header.tx_count as usize {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "raw batch length mismatch",
            ));
        }
        let mut net_map: BTreeMap<u32, i128> = BTreeMap::new();
        for i in 0..n {
            if amounts[i] == 0 {
                return Err(FractalMeshError::InvalidParameters(
                    "zero transfer amount forbidden in raw batch",
                ));
            }
            if senders[i] == recipients[i] {
                return Err(FractalMeshError::InvalidParameters(
                    "self-transfer forbidden in raw batch",
                ));
            }
            let a = amounts[i] as i128;
            let se = net_map.entry(senders[i]).or_insert(0);
            *se = se
                .checked_sub(a)
                .ok_or(FractalMeshError::ArithmeticOverflow("raw batch sender underflow"))?;
            let re = net_map.entry(recipients[i]).or_insert(0);
            *re = re
                .checked_add(a)
                .ok_or(FractalMeshError::ArithmeticOverflow("raw batch recipient overflow"))?;
        }
        let expected_deltas: Vec<AccountNetDelta> = net_map
            .into_iter()
            .filter(|&(_, d)| d != 0)
            .map(|(account_id, net_delta)| AccountNetDelta {
                account_id,
                net_delta,
            })
            .collect();
        if expected_deltas.as_slice() != deltas {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "claimed netted deltas do not match exact aggregation of raw transactions",
            ));
        }

        let gamma = derive_shard_rlc_gamma(header);
        let (pows, g8) = precompute_r_pows_8(gamma);
        let raw_limbs = Self::encode_raw_batch_limbs(senders, recipients, amounts);
        let raw_rlc = horner_stride8_batch_f127(&raw_limbs, &pows, g8);
        let digest_f = reduce(u128::from_le_bytes(
            header.delta_cw_digest[0..16].try_into().unwrap(),
        ));
        let expected_rlc_proof = add_mod(mul_mod(raw_rlc, gamma), digest_f).to_le_bytes();
        if !ct_eq_16(&expected_rlc_proof, &header.rlc_proof_tag) {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "rlc_proof_tag mismatch against raw batch",
            ));
        }
        Ok(())
    }

    /// Verify netted deltas AND raw transaction batch assuming the canonical empty outbox root.
    pub fn verify_netted_deltas_with_raw_batch(
        header: &ShardCheckpointHeader,
        deltas: &[AccountNetDelta],
        senders: &[u32],
        recipients: &[u32],
        amounts: &[u64],
        legacy_gamma_unused: u128,
    ) -> Result<(), FractalMeshError> {
        Self::verify_netted_deltas_with_raw_batch_and_outbox(
            header,
            deltas,
            &Self::empty_outbox_root(),
            senders,
            recipients,
            amounts,
            legacy_gamma_unused,
        )
    }

    /// Verify a validator quorum (`>= quorum` unique committee members) signed `header` (M-16).
    pub fn verify_checkpoint_quorum(
        header: &ShardCheckpointHeader,
        votes: &[(ValidatorId, ValidatorVoteSig)],
        committee: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FractalMeshError> {
        if committee.len() < 4 {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "validator committee must contain >= 4 distinct validators",
            ));
        }
        // M-16: Cap vote slice length and deduplicate `vid` BEFORE expensive WOTS+ verification,
        // short-circuiting immediately once quorum is reached!
        let max_votes = committee.len().saturating_mul(2);
        if votes.len() > max_votes {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "vote slice exceeds committee bound (M-16)",
            ));
        }
        let quorum = crate::safety_finality::bft_quorum_size(committee.len());
        let msg = header.signing_bytes();
        let mut seen_vids: BTreeSet<ValidatorId> = BTreeSet::new();
        let mut valid_signers: BTreeSet<ValidatorId> = BTreeSet::new();
        for (vid, sig) in votes {
            if !committee.contains(vid) || !seen_vids.insert(*vid) {
                continue;
            }
            if verifier.verify_validator_vote(*vid, &msg, sig) {
                valid_signers.insert(*vid);
                if valid_signers.len() >= quorum {
                    return Ok(());
                }
            }
        }
        Err(FractalMeshError::InvalidCheckpointHeader(
            "insufficient valid validator quorum signatures on ShardCheckpointHeader",
        ))
    }
}

// ============================================================================
// 2. Zero-Dep Systematic `(k, n)` Reed-Solomon Erasure-Coded DA over `F_(2^127 - 1)`
// ============================================================================

/// One erasure-coded Data Availability shred at evaluation point `index in 1..=n`,
/// carrying its SHA3-256 Merkle inclusion proof into `da_root`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RsDaShred {
    /// 1-based evaluation point `x_i in 1..=n` (`1..=k` are systematic data shreds; `k+1..=n` parity).
    pub index: usize,
    pub symbols: Vec<u128>,
    /// Sibling hashes from leaf (`index - 1`) to the 32-byte SHA3-256 DA Merkle root.
    pub merkle_proof: Vec<[u8; 32]>,
}

fn hash_shred_leaf(index: usize, symbols: &[u128]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(8 + symbols.len() * 16);
    buf.extend_from_slice(&(index as u32).to_le_bytes());
    buf.extend_from_slice(&(symbols.len() as u32).to_le_bytes());
    for &s in symbols {
        buf.extend_from_slice(&s.to_le_bytes());
    }
    sha3_256_domain(b"VRNM_RSDA_LEAF_V2", &buf)
}

fn hash_merkle_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 64];
    buf[0..32].copy_from_slice(left);
    buf[32..64].copy_from_slice(right);
    sha3_256_domain(b"VRNM_RSDA_NODE_V2", &buf)
}

fn build_da_merkle_tree(leaves: &[[u8; 32]]) -> ([u8; 32], Vec<Vec<[u8; 32]>>) {
    let n = leaves.len().max(1);
    let tree_size = n.next_power_of_two();
    let mut levels: Vec<Vec<[u8; 32]>> = Vec::new();
    let mut current = vec![[0u8; 32]; tree_size];
    current[..leaves.len()].copy_from_slice(leaves);
    levels.push(current);

    while levels.last().unwrap().len() > 1 {
        let prev = levels.last().unwrap();
        let mut next = Vec::with_capacity(prev.len() / 2);
        for pair in prev.chunks_exact(2) {
            next.push(hash_merkle_node(&pair[0], &pair[1]));
        }
        levels.push(next);
    }

    let root = levels.last().unwrap()[0];
    let depth = levels.len() - 1;
    let mut proofs = Vec::with_capacity(leaves.len());
    for leaf_idx in 0..leaves.len() {
        let mut proof = Vec::with_capacity(depth);
        let mut idx = leaf_idx;
        for level in &levels[..depth] {
            let sibling = idx ^ 1;
            proof.push(level[sibling]);
            idx >>= 1;
        }
        proofs.push(proof);
    }
    (root, proofs)
}

fn verify_da_merkle_proof(
    leaf_idx: usize,
    leaf_hash: [u8; 32],
    proof: &[[u8; 32]],
    expected_root: &[u8; 32],
) -> bool {
    let mut cur = leaf_hash;
    let mut idx = leaf_idx;
    for sib in proof {
        cur = if (idx & 1) == 0 {
            hash_merkle_node(&cur, sib)
        } else {
            hash_merkle_node(sib, &cur)
        };
        idx >>= 1;
    }
    idx == 0 && ct_eq_bytes(&cur, expected_root)
}

/// Systematic `(k, n)` Reed-Solomon Erasure-Coded Data Availability engine over `F_(2^127 - 1)`.
pub struct RsErasureDa {
    pub k: usize,
    pub n: usize,
    /// Precomputed Lagrange evaluation matrix `parity_matrix[parity_idx][data_idx]` for `x = k+1..=n`.
    parity_matrix: Vec<Vec<u128>>,
}

impl RsErasureDa {
    /// Create a systematic `(k, n)` Reed-Solomon encoder/decoder (`1 <= k < n <= 256`).
    pub fn new(k: usize, n: usize) -> Result<Self, FractalMeshError> {
        if k == 0 || n <= k || n > 256 {
            return Err(FractalMeshError::InvalidParameters(
                "require 1 <= k < n <= 256 for RS-DA",
            ));
        }
        let mut parity_matrix = Vec::with_capacity(n - k);
        for p in (k + 1)..=n {
            let x = p as u128;
            let mut row = Vec::with_capacity(k);
            for j in 1..=k {
                let xj = j as u128;
                let mut num = 1u128;
                let mut den = 1u128;
                for m in 1..=k {
                    if m == j {
                        continue;
                    }
                    let xm = m as u128;
                    num = mul_mod(num, sub_mod(x, xm));
                    den = mul_mod(den, sub_mod(xj, xm));
                }
                let inv_den = try_inv_mod(den)
                    .ok_or(FractalMeshError::InvalidParameters("zero RS-DA Lagrange denominator"))?;
                row.push(mul_mod(num, inv_den));
            }
            parity_matrix.push(row);
        }
        Ok(Self {
            k,
            n,
            parity_matrix,
        })
    }

    /// Checked fallible encoder enforcing `data.len() <= MAX_DA_PAYLOAD_BYTES` (M-12 / M-13).
    /// Encodes arbitrary byte data into `n` systematic + parity [`RsDaShred`]s with per-shred
    /// SHA3-256 Merkle proofs and the full 32-byte SHA3-256 `da_root`.
    pub fn try_encode_bytes_merkle(
        &self,
        data: &[u8],
    ) -> Result<(Vec<RsDaShred>, [u8; 32]), FractalMeshError> {
        if data.len() > MAX_DA_PAYLOAD_BYTES {
            return Err(FractalMeshError::InvalidParameters(
                "DA payload exceeds MAX_DA_PAYLOAD_BYTES",
            ));
        }
        let mut symbols = Vec::with_capacity(data.len().div_ceil(15) + 1 + self.k);
        symbols.push(data.len() as u128);
        for chunk in data.chunks(15) {
            let mut buf = [0u8; 16];
            buf[..chunk.len()].copy_from_slice(chunk);
            symbols.push(u128::from_le_bytes(buf));
        }
        let rem = symbols.len() % self.k;
        if rem != 0 {
            symbols.resize(symbols.len() + (self.k - rem), 0u128);
        }
        let cols = symbols.len() / self.k;

        let mut shreds = Vec::with_capacity(self.n);
        for j in 0..self.k {
            let mut row = Vec::with_capacity(cols);
            for c in 0..cols {
                row.push(symbols[c * self.k + j]);
            }
            shreds.push(RsDaShred {
                index: j + 1,
                symbols: row,
                merkle_proof: Vec::new(),
            });
        }
        for (p_idx, basis) in self.parity_matrix.iter().enumerate() {
            let mut row = vec![0u128; cols];
            for c in 0..cols {
                let mut acc = 0u128;
                for j in 0..self.k {
                    acc = add_mod(acc, mul_mod(basis[j], shreds[j].symbols[c]));
                }
                row[c] = acc;
            }
            shreds.push(RsDaShred {
                index: self.k + 1 + p_idx,
                symbols: row,
                merkle_proof: Vec::new(),
            });
        }

        let leaves: Vec<[u8; 32]> = shreds
            .iter()
            .map(|sh| hash_shred_leaf(sh.index, &sh.symbols))
            .collect();
        let (root_32, proofs) = build_da_merkle_tree(&leaves);
        for (sh, proof) in shreds.iter_mut().zip(proofs.into_iter()) {
            sh.merkle_proof = proof;
        }
        Ok((shreds, root_32))
    }

    /// Verify a single shred's SHA3-256 Merkle inclusion proof against a 32-byte `da_root`
    /// (O(log n) DAS light-client verification).
    /// M-13: Enforces non-empty columns (`cols > 0`), `MAX_DA_PAYLOAD_BYTES` column bound BEFORE
    /// allocating/hashing, and strict canonical `< PRIME_P` symbols so light clients and full
    /// nodes agree 100%!
    pub fn verify_shred_inclusion(&self, shred: &RsDaShred, expected_da_root: &[u8; 32]) -> bool {
        if shred.index == 0 || shred.index > self.n || shred.symbols.is_empty() {
            return false;
        }
        let max_allowed_symbols = (MAX_DA_PAYLOAD_BYTES / 15) + self.k + 2;
        if shred
            .symbols
            .len()
            .checked_mul(self.k)
            .is_none_or(|tot| tot > max_allowed_symbols)
        {
            return false;
        }
        if shred.symbols.iter().any(|&s| s >= PRIME_P) {
            return false;
        }
        let expected_depth = self.n.next_power_of_two().trailing_zeros() as usize;
        if shred.merkle_proof.len() != expected_depth {
            return false;
        }
        let leaf = hash_shred_leaf(shred.index, &shred.symbols);
        verify_da_merkle_proof(shred.index - 1, leaf, &shred.merkle_proof, expected_da_root)
    }

    /// Reconstruct systematic symbols from `shreds`, checking extra shreds for codeword consistency,
    /// and returning `(systematic_rows, unpacked_bytes)`.
    fn decode_internal(
        &self,
        shreds: &[RsDaShred],
    ) -> Result<(Vec<Vec<u128>>, Vec<u8>), FractalMeshError> {
        if shreds.len() < self.k {
            return Err(FractalMeshError::InsufficientDaShreds {
                have: shreds.len(),
                need: self.k,
            });
        }
        if shreds.len() > self.n {
            return Err(FractalMeshError::InvalidDaProof(
                "too many DA shreds provided (> n)",
            ));
        }
        let cols = shreds[0].symbols.len();
        // M-13: Reject cols == 0 (eliminates dual empty encoding!) and bound total_symbols upfront.
        if cols == 0 {
            return Err(FractalMeshError::InvalidDaProof(
                "shred symbols cannot be empty (cols == 0)",
            ));
        }
        // M-12: Bound total_symbols BEFORE allocating Lagrange matrices / systematic_rows / symbols
        // so oversized untrusted shreds cannot trigger OOM/CPU DoS before MAX_DA_PAYLOAD_BYTES check!
        let total_symbols = cols
            .checked_mul(self.k)
            .ok_or(FractalMeshError::InvalidParameters("symbol count overflow"))?;
        let max_allowed_symbols = (MAX_DA_PAYLOAD_BYTES / 15) + self.k + 2;
        if total_symbols > max_allowed_symbols {
            return Err(FractalMeshError::InvalidDaProof(
                "shred symbol count exceeds MAX_DA_PAYLOAD_BYTES bound",
            ));
        }
        let mut seen = HashSet::with_capacity(shreds.len());
        for sh in shreds {
            if sh.index == 0 || sh.index > self.n {
                return Err(FractalMeshError::InvalidShredIndex(sh.index));
            }
            if sh.symbols.len() != cols {
                return Err(FractalMeshError::InvalidParameters(
                    "mismatched shred symbol column count",
                ));
            }
            if !seen.insert(sh.index) {
                return Err(FractalMeshError::DuplicateShredIndex(sh.index));
            }
            for &sym in &sh.symbols {
                if sym >= PRIME_P {
                    return Err(FractalMeshError::InvalidDaProof(
                        "non-canonical field symbol >= PRIME_P",
                    ));
                }
            }
        }

        let chosen = &shreds[..self.k];

        // Precompute Lagrange recovery matrix evaluating at targets x = 1..=k from `chosen[i].index`.
        let mut rec_matrix = Vec::with_capacity(self.k);
        for target in 1..=self.k {
            let xt = target as u128;
            let mut row = Vec::with_capacity(self.k);
            for i in 0..self.k {
                let xi = chosen[i].index as u128;
                let mut num = 1u128;
                let mut den = 1u128;
                for m in 0..self.k {
                    if m == i {
                        continue;
                    }
                    let xm = chosen[m].index as u128;
                    num = mul_mod(num, sub_mod(xt, xm));
                    den = mul_mod(den, sub_mod(xi, xm));
                }
                let inv_den = try_inv_mod(den)
                    .ok_or(FractalMeshError::InvalidParameters("zero RS-DA Lagrange denominator"))?;
                row.push(mul_mod(num, inv_den));
            }
            rec_matrix.push(row);
        }

        let total_symbols = cols
            .checked_mul(self.k)
            .ok_or(FractalMeshError::InvalidParameters("symbol count overflow"))?;
        let mut systematic_rows = vec![vec![0u128; cols]; self.k];
        let mut symbols = Vec::with_capacity(total_symbols);
        for c in 0..cols {
            for target_idx in 0..self.k {
                let mut val = 0u128;
                for i in 0..self.k {
                    val = add_mod(val, mul_mod(rec_matrix[target_idx][i], chosen[i].symbols[c]));
                }
                systematic_rows[target_idx][c] = val;
                symbols.push(val);
            }
        }

        // Cross-check any additional provided shreds (> k) against the reconstructed codeword
        // to detect parity poisoning immediately.
        for extra in &shreds[self.k..] {
            if extra.index <= self.k {
                if extra.symbols != systematic_rows[extra.index - 1] {
                    return Err(FractalMeshError::InvalidDaProof(
                        "systematic shred disagrees with reconstructed codeword",
                    ));
                }
            } else {
                let basis = &self.parity_matrix[extra.index - self.k - 1];
                for c in 0..cols {
                    let mut expected = 0u128;
                    for j in 0..self.k {
                        expected = add_mod(expected, mul_mod(basis[j], systematic_rows[j][c]));
                    }
                    if !ct_eq_u128(expected, extra.symbols[c]) {
                        return Err(FractalMeshError::InvalidDaProof(
                            "parity shred disagrees with reconstructed codeword",
                        ));
                    }
                }
            }
        }

        if symbols.is_empty() {
            return Ok((systematic_rows, Vec::new()));
        }

        // Strict upper-bound validation BEFORE Vec::with_capacity (kills OOM abort on crafted symbols[0]).
        let max_capacity_bytes = (symbols.len() - 1)
            .checked_mul(15)
            .ok_or(FractalMeshError::InvalidParameters("capacity overflow"))?;
        let hard_cap = max_capacity_bytes.min(MAX_DA_PAYLOAD_BYTES);
        if symbols[0] > (hard_cap as u128) {
            return Err(FractalMeshError::InvalidDaProof(
                "decoded length header exceeds shred capacity or MAX_DA_PAYLOAD_BYTES",
            ));
        }
        let orig_len = symbols[0] as usize;
        // M-12: Enforce exact canonical column count so 1-byte payloads cannot be padded with
        // megabytes of trailing zero columns into distinct bloated `da_root` commitments!
        let expected_cols = (orig_len.div_ceil(15) + 1).div_ceil(self.k);
        if cols != expected_cols {
            return Err(FractalMeshError::InvalidDaProof(
                "non-canonical RS-DA column count (trailing zero-column padding forbidden)",
            ));
        }

        let mut out = Vec::with_capacity(orig_len);
        for &sym in &symbols[1..] {
            if sym >= (1u128 << 120) {
                return Err(FractalMeshError::InvalidDaProof(
                    "data symbol exceeds 15-byte canonical packing bound",
                ));
            }
            if out.len() >= orig_len {
                if sym != 0 {
                    return Err(FractalMeshError::InvalidDaProof(
                        "non-zero trailing padding symbol",
                    ));
                }
                continue;
            }
            let bytes = sym.to_le_bytes();
            let take = (orig_len - out.len()).min(15);
            if bytes[take..15].iter().any(|&b| b != 0) {
                return Err(FractalMeshError::InvalidDaProof(
                    "non-zero trailing bytes inside final data symbol",
                ));
            }
            out.extend_from_slice(&bytes[..take]);
        }
        if out.len() != orig_len {
            return Err(FractalMeshError::InvalidDaProof(
                "decoded payload shorter than header length",
            ));
        }
        Ok((systematic_rows, out))
    }

    /// Reconstruct the original byte payload from `>= k` distinct shreds, enforcing strict length
    /// bounds and codeword consistency across all provided shreds.
    pub fn decode_bytes(&self, shreds: &[RsDaShred]) -> Result<Vec<u8>, FractalMeshError> {
        let (_sys, out) = self.decode_internal(shreds)?;
        Ok(out)
    }

    /// Reconstruct the payload AND cryptographically verify:
    /// 1. Every provided shred's Merkle proof against `expected_da_root`.
    /// 2. Re-encoding all `n` shreds from the reconstructed systematic rows produces the EXACT
    ///    same `expected_da_root` (completely prevents split-brain parity poisoning!).
    pub fn decode_bytes_verified(
        &self,
        shreds: &[RsDaShred],
        expected_da_root: &[u8; 32],
    ) -> Result<Vec<u8>, FractalMeshError> {
        // M-16: Enforce `self.k <= shreds.len() <= self.n`, deduplicate `sh.index`, and bound
        // symbol dimensions STRICTLY BEFORE calling `verify_shred_inclusion` (prevents O(M) heap +
        // SHA3-256 DoS from duplicate or oversized untrusted shreds!).
        if shreds.len() < self.k {
            return Err(FractalMeshError::InsufficientDaShreds {
                have: shreds.len(),
                need: self.k,
            });
        }
        if shreds.len() > self.n {
            return Err(FractalMeshError::InvalidDaProof(
                "too many DA shreds provided (> n)",
            ));
        }
        let cols = shreds[0].symbols.len();
        if cols == 0 {
            return Err(FractalMeshError::InvalidDaProof(
                "shred symbols cannot be empty (cols == 0)",
            ));
        }
        let total_symbols = cols
            .checked_mul(self.k)
            .ok_or(FractalMeshError::InvalidParameters("symbol count overflow"))?;
        let max_allowed_symbols = (MAX_DA_PAYLOAD_BYTES / 15) + self.k + 2;
        if total_symbols > max_allowed_symbols {
            return Err(FractalMeshError::InvalidDaProof(
                "shred symbol count exceeds MAX_DA_PAYLOAD_BYTES bound",
            ));
        }
        let mut seen = HashSet::with_capacity(shreds.len());
        for sh in shreds {
            if sh.index == 0 || sh.index > self.n {
                return Err(FractalMeshError::InvalidShredIndex(sh.index));
            }
            if sh.symbols.len() != cols {
                return Err(FractalMeshError::InvalidParameters(
                    "mismatched shred symbol column count",
                ));
            }
            if !seen.insert(sh.index) {
                return Err(FractalMeshError::DuplicateShredIndex(sh.index));
            }
        }
        for sh in shreds {
            if !self.verify_shred_inclusion(sh, expected_da_root) {
                return Err(FractalMeshError::InvalidDaProof(
                    "shred Merkle inclusion proof failed against da_root",
                ));
            }
        }
        let (systematic_rows, out) = self.decode_internal(shreds)?;
        let cols = if systematic_rows.is_empty() {
            0
        } else {
            systematic_rows[0].len()
        };

        // Re-encode all `n` shreds and recompute the full SHA3-256 Merkle root.
        let mut leaves = Vec::with_capacity(self.n);
        for j in 0..self.k {
            leaves.push(hash_shred_leaf(j + 1, &systematic_rows[j]));
        }
        for (p_idx, basis) in self.parity_matrix.iter().enumerate() {
            let mut row = vec![0u128; cols];
            for c in 0..cols {
                let mut acc = 0u128;
                for j in 0..self.k {
                    acc = add_mod(acc, mul_mod(basis[j], systematic_rows[j][c]));
                }
                row[c] = acc;
            }
            leaves.push(hash_shred_leaf(self.k + 1 + p_idx, &row));
        }
        let (recomputed_root, _) = build_da_merkle_tree(&leaves);
        if !ct_eq_bytes(&recomputed_root, expected_da_root) {
            return Err(FractalMeshError::InvalidDaProof(
                "re-encoded codeword Merkle root does not match da_root (parity poisoning detected)",
            ));
        }
        Ok(out)
    }

    /// Calculate theoretical DAS withholding-evasion probability `(k / n)^num_samples`
    /// when a malicious committee hides more than `(n - k)` shreds (M-13: clamps exponent safely).
    pub fn das_evasion_probability(&self, num_samples: usize) -> f64 {
        let exp = num_samples.min(i32::MAX as usize) as i32;
        ((self.k as f64) / (self.n as f64)).powi(exp)
    }
}

/// Compact shard-delta fraud artifact emitted by an honest DAS watcher catching a fraudulent
/// shard checkpoint (supply inflation, non-canonical order, or bad delta bounds).
///
/// C-28: Supports BOTH full-delta small batches (`SDFP`, `<= 758` accounts) AND O(log N)
/// Merkle Sum Tree compact proofs (`SDFM`, `< 2 KB` for ANY `net_delta_count` including `1,024`
/// or `1,000,000` accounts!), always fitting strictly inside `MAX_COMPACT_SHARD_FRAUD_BYTES`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShardDeltaFraudProof {
    pub bad_header: ShardCheckpointHeader,
    pub claimed_supply_sum_mod_p: u128,
    pub sample_deltas: Vec<AccountNetDelta>,
    /// Compact O(log N) Merkle Sum Tree fraud witness for checkpoints of ANY size (C-28).
    pub merkle_sum_proof: Option<DeltaSumMerkleFraud>,
}

fn encode_merkle_path(path: &[(bool, DeltaSumNode)], out: &mut Vec<u8>) {
    out.extend_from_slice(&(path.len() as u16).to_le_bytes());
    for (is_right, node) in path {
        out.push(if *is_right { 1 } else { 0 });
        out.extend_from_slice(&node.to_bytes());
    }
}

fn decode_merkle_path(
    bytes: &[u8],
    off: &mut usize,
) -> Result<Vec<(bool, DeltaSumNode)>, FractalMeshError> {
    if *off + 2 > bytes.len() {
        return Err(FractalMeshError::InvalidCheckpointHeader(
            "truncated DeltaSumMerkleFraud path len",
        ));
    }
    let path_len = u16::from_le_bytes(bytes[*off..*off + 2].try_into().unwrap()) as usize;
    *off += 2;
    if path_len > 32 {
        return Err(FractalMeshError::InvalidCheckpointHeader(
            "DeltaSumMerkleFraud path depth exceeds 32",
        ));
    }
    let needed = path_len * (1 + DeltaSumNode::WIRE_LEN);
    if *off + needed > bytes.len() {
        return Err(FractalMeshError::InvalidCheckpointHeader(
            "truncated DeltaSumMerkleFraud path nodes",
        ));
    }
    let mut path = Vec::with_capacity(path_len);
    for _ in 0..path_len {
        let dir = bytes[*off];
        if dir > 1 {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "invalid DeltaSumMerkleFraud path direction bit",
            ));
        }
        *off += 1;
        let node = DeltaSumNode::from_bytes(&bytes[*off..*off + DeltaSumNode::WIRE_LEN])?;
        *off += DeltaSumNode::WIRE_LEN;
        path.push((dir == 1, node));
    }
    Ok(path)
}

fn walk_delta_sum_path(
    mut cur: DeltaSumNode,
    path: &[(bool, DeltaSumNode)],
) -> (DeltaSumNode, bool) {
    let mut overflowed = false;
    for &(is_right_sib, sib) in path {
        let (left, right) = if is_right_sib {
            (cur, sib)
        } else {
            (sib, cur)
        };
        if left.sum.checked_add(right.sum).is_none()
            || left.count.checked_add(right.count).is_none()
        {
            overflowed = true;
        }
        cur = combine_delta_sum_nodes(&left, &right);
    }
    (cur, overflowed)
}

impl ShardDeltaFraudProof {
    /// Construct an O(log N) `< 2 KB` compact Merkle Sum Tree fraud proof from a fraudulent
    /// `bad_header` and its full `deltas` list of ANY length (including `>= 759` accounts, C-28).
    pub fn build_compact_merkle_fraud_proof(
        bad_header: ShardCheckpointHeader,
        deltas: &[AccountNetDelta],
    ) -> Result<Self, FractalMeshError> {
        let digest = HomomorphicDeltaNetter::compute_deltas_digest(deltas);
        if !ct_eq_bytes(&digest, &bad_header.delta_cw_digest) {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "deltas do not match bad_header.delta_cw_digest",
            ));
        }
        if deltas.is_empty() {
            if bad_header.net_delta_count == 0 {
                return Err(FractalMeshError::InvalidCheckpointHeader(
                    "empty deltas with net_delta_count == 0 demonstrate no fraud",
                ));
            }
            return Ok(Self {
                bad_header,
                claimed_supply_sum_mod_p: 0,
                sample_deltas: Vec::new(),
                merkle_sum_proof: Some(DeltaSumMerkleFraud::EmptyCountMismatch),
            });
        }

        let levels = build_delta_sum_tree_levels(deltas);
        let root = levels.last().unwrap()[0];

        // 1. First check O(1) root-level violation (non-zero sum or count mismatch -> 261 bytes!).
        if root.sum != 0 || root.count != bad_header.net_delta_count {
            return Ok(Self {
                bad_header,
                claimed_supply_sum_mod_p: HomomorphicDeltaNetter::signed_to_field(root.sum),
                sample_deltas: Vec::new(),
                merkle_sum_proof: Some(DeltaSumMerkleFraud::RootViolation { root }),
            });
        }

        // 2. Check for any internal node with non-canonical account order OR metadata violation
        // (checked top-down so the highest violating node always has an honest ancestor path, C-06).
        for lvl in (0..levels.len().saturating_sub(1)).rev() {
            let level = &levels[lvl];
            let mut idx = 0usize;
            while idx + 1 < level.len() {
                let left = level[idx];
                let right = level[idx + 1];
                let parent_pos = idx / 2;
                let parent = levels[lvl + 1][parent_pos];
                let path = extract_delta_sum_merkle_path(&levels, lvl + 1, parent_pos);
                let bad_internal = left.sum.checked_add(right.sum) != Some(parent.sum)
                    || parent.min_acct != left.min_acct
                    || parent.max_acct != right.max_acct
                    || left.count.checked_add(right.count) != Some(parent.count)
                    || left.max_acct >= right.min_acct;
                if bad_internal {
                    return Ok(Self {
                        bad_header,
                        claimed_supply_sum_mod_p: 0,
                        sample_deltas: Vec::new(),
                        merkle_sum_proof: Some(DeltaSumMerkleFraud::InternalNodeViolation {
                            claimed_parent: parent,
                            left,
                            right,
                            path,
                        }),
                    });
                }
                idx += 2;
            }
        }

        // 3. Check for any invalid leaf (zero delta or out-of-bounds |net_delta| > MAX_ABS_NET_DELTA).
        for (i, d) in deltas.iter().enumerate() {
            if d.net_delta == 0
                || d.net_delta.unsigned_abs() > (MAX_ABS_NET_DELTA as u128)
                || d.net_delta.unsigned_abs() >= PRIME_P
            {
                let path = extract_delta_sum_merkle_path(&levels, 0, i);
                return Ok(Self {
                    bad_header,
                    claimed_supply_sum_mod_p: HomomorphicDeltaNetter::signed_to_field(d.net_delta),
                    sample_deltas: Vec::new(),
                    merkle_sum_proof: Some(DeltaSumMerkleFraud::LeafViolation {
                        leaf_index: i as u32,
                        leaf: *d,
                        claimed_leaf: levels[0][i],
                        path,
                    }),
                });
            }
        }

        Err(FractalMeshError::InvalidCheckpointHeader(
            "deltas satisfy exact conservation and canonical invariants; no fraud to prove",
        ))
    }

    /// Losslessly serialize into wire bytes up to `MAX_COMPACT_SHARD_FRAUD_BYTES` (`15,360 B`).
    /// Uses `"SDFM"` compact Merkle Sum Tree format whenever `merkle_sum_proof` is present (C-28),
    /// or `"SDFP"` full-delta format for small batches `<= 758`.
    pub fn try_to_compact_fraud_bytes(&self) -> Result<Vec<u8>, FractalMeshError> {
        if let Some(ref mp) = self.merkle_sum_proof {
            let mut out = Vec::with_capacity(512);
            out.extend_from_slice(b"SDFM"); // 4B magic for Merkle Sum Tree compact fraud proof
            out.extend_from_slice(&0u32.to_le_bytes()); // reserved flags
            out.extend_from_slice(&self.claimed_supply_sum_mod_p.to_le_bytes()); // 16B
            out.extend_from_slice(&self.bad_header.to_bytes()); // 176B
            match mp {
                DeltaSumMerkleFraud::RootViolation { root } => {
                    out.push(0);
                    out.extend_from_slice(&root.to_bytes());
                }
                DeltaSumMerkleFraud::LeafViolation {
                    leaf_index,
                    leaf,
                    claimed_leaf,
                    path,
                } => {
                    out.push(1);
                    out.extend_from_slice(&leaf_index.to_le_bytes());
                    out.extend_from_slice(&leaf.account_id.to_le_bytes());
                    out.extend_from_slice(&leaf.net_delta.to_le_bytes());
                    out.extend_from_slice(&claimed_leaf.to_bytes());
                    encode_merkle_path(path, &mut out);
                }
                DeltaSumMerkleFraud::OrderViolation { left, right, path } => {
                    out.push(2);
                    out.extend_from_slice(&left.to_bytes());
                    out.extend_from_slice(&right.to_bytes());
                    encode_merkle_path(path, &mut out);
                }
                DeltaSumMerkleFraud::InternalNodeViolation {
                    claimed_parent,
                    left,
                    right,
                    path,
                } => {
                    out.push(3);
                    out.extend_from_slice(&claimed_parent.to_bytes());
                    out.extend_from_slice(&left.to_bytes());
                    out.extend_from_slice(&right.to_bytes());
                    encode_merkle_path(path, &mut out);
                }
                DeltaSumMerkleFraud::EmptyCountMismatch => {
                    out.push(4);
                }
            }
            if out.len() > MAX_COMPACT_SHARD_FRAUD_BYTES {
                return Err(FractalMeshError::InvalidCheckpointHeader(
                    "ShardDeltaFraudProof exceeds MAX_COMPACT_SHARD_FRAUD_BYTES",
                ));
            }
            return Ok(out);
        }

        let count = self.sample_deltas.len();
        let total = SHARD_CHECKPOINT_HEADER_LEN
            .checked_add(24)
            .and_then(|v| v.checked_add(count.checked_mul(ACCOUNT_NET_DELTA_WIRE_LEN)?))
            .ok_or(FractalMeshError::InvalidCheckpointHeader("fraud proof length overflow"))?;
        if total > MAX_COMPACT_SHARD_FRAUD_BYTES {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "ShardDeltaFraudProof exceeds MAX_COMPACT_SHARD_FRAUD_BYTES (use build_compact_merkle_fraud_proof)",
            ));
        }
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(b"SDFP"); // 4B tag
        out.extend_from_slice(&(count as u32).to_le_bytes()); // 4B count
        out.extend_from_slice(&self.claimed_supply_sum_mod_p.to_le_bytes()); // 16B
        out.extend_from_slice(&self.bad_header.to_bytes()); // 176B
        for d in &self.sample_deltas {
            out.extend_from_slice(&d.account_id.to_le_bytes());
            out.extend_from_slice(&d.net_delta.to_le_bytes());
        }
        Ok(out)
    }

    /// Serialize into compact wire bytes strictly enforced `<= MAX_COMPACT_SHARD_FRAUD_BYTES` (H-10).
    pub fn to_compact_fraud_bytes(&self) -> Vec<u8> {
        self.try_to_compact_fraud_bytes().unwrap_or_default()
    }

    /// Decode a compact `ShardDeltaFraudProof` (`SDFM` Merkle Sum Tree or `SDFP` small-batch)
    /// from wire bytes.
    pub fn from_compact_fraud_bytes(bytes: &[u8]) -> Result<Self, FractalMeshError> {
        let min_len = 24 + SHARD_CHECKPOINT_HEADER_LEN;
        if bytes.len() < min_len || bytes.len() > MAX_COMPACT_SHARD_FRAUD_BYTES {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "invalid compact ShardDeltaFraudProof length",
            ));
        }
        let claimed_supply_sum_mod_p = u128::from_le_bytes(bytes[8..24].try_into().unwrap());
        let bad_header =
            ShardCheckpointHeader::from_bytes(&bytes[24..24 + SHARD_CHECKPOINT_HEADER_LEN])?;

        if &bytes[0..4] == b"SDFM" {
            let mut off = min_len;
            if off >= bytes.len() {
                return Err(FractalMeshError::InvalidCheckpointHeader(
                    "truncated SDFM variant tag",
                ));
            }
            let variant = bytes[off];
            off += 1;
            let mp = match variant {
                0 => {
                    if off + DeltaSumNode::WIRE_LEN != bytes.len() {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "invalid SDFM RootViolation length",
                        ));
                    }
                    let root = DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    DeltaSumMerkleFraud::RootViolation { root }
                }
                1 => {
                    if off + 24 + DeltaSumNode::WIRE_LEN > bytes.len() {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "truncated SDFM LeafViolation",
                        ));
                    }
                    let leaf_index = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
                    let account_id = u32::from_le_bytes(bytes[off + 4..off + 8].try_into().unwrap());
                    let net_delta = i128::from_le_bytes(bytes[off + 8..off + 24].try_into().unwrap());
                    off += 24;
                    let claimed_leaf =
                        DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    off += DeltaSumNode::WIRE_LEN;
                    let path = decode_merkle_path(bytes, &mut off)?;
                    if off != bytes.len() {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "trailing bytes in SDFM LeafViolation",
                        ));
                    }
                    DeltaSumMerkleFraud::LeafViolation {
                        leaf_index,
                        leaf: AccountNetDelta {
                            account_id,
                            net_delta,
                        },
                        claimed_leaf,
                        path,
                    }
                }
                2 => {
                    if off + DeltaSumNode::WIRE_LEN * 2 > bytes.len() {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "truncated SDFM OrderViolation",
                        ));
                    }
                    let left = DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    off += DeltaSumNode::WIRE_LEN;
                    let right = DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    off += DeltaSumNode::WIRE_LEN;
                    let path = decode_merkle_path(bytes, &mut off)?;
                    if off != bytes.len() {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "trailing bytes in SDFM OrderViolation",
                        ));
                    }
                    DeltaSumMerkleFraud::OrderViolation { left, right, path }
                }
                3 => {
                    if off + DeltaSumNode::WIRE_LEN * 3 > bytes.len() {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "truncated SDFM InternalNodeViolation",
                        ));
                    }
                    let claimed_parent =
                        DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    off += DeltaSumNode::WIRE_LEN;
                    let left = DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    off += DeltaSumNode::WIRE_LEN;
                    let right = DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    off += DeltaSumNode::WIRE_LEN;
                    let path = decode_merkle_path(bytes, &mut off)?;
                    if off != bytes.len() {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "trailing bytes in SDFM InternalNodeViolation",
                        ));
                    }
                    DeltaSumMerkleFraud::InternalNodeViolation {
                        claimed_parent,
                        left,
                        right,
                        path,
                    }
                }
                4 => {
                    if off != bytes.len() {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "trailing bytes in SDFM EmptyCountMismatch",
                        ));
                    }
                    DeltaSumMerkleFraud::EmptyCountMismatch
                }
                _ => {
                    return Err(FractalMeshError::InvalidCheckpointHeader(
                        "unknown SDFM variant tag",
                    ));
                }
            };
            return Ok(Self {
                bad_header,
                claimed_supply_sum_mod_p,
                sample_deltas: Vec::new(),
                merkle_sum_proof: Some(mp),
            });
        }

        if &bytes[0..4] != b"SDFP" {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "missing SDFP/SDFM magic",
            ));
        }
        // L-14: Checked usize conversion and multiplication to prevent 32-bit wrap -> OOM panic.
        let count = usize::try_from(u32::from_le_bytes(bytes[4..8].try_into().unwrap()))
            .map_err(|_| FractalMeshError::InvalidCheckpointHeader("count exceeds usize"))?;
        let payload_bytes = count
            .checked_mul(ACCOUNT_NET_DELTA_WIRE_LEN)
            .ok_or(FractalMeshError::InvalidCheckpointHeader("count overflow"))?;
        let expected_len = min_len
            .checked_add(payload_bytes)
            .ok_or(FractalMeshError::InvalidCheckpointHeader("count overflow"))?;
        if bytes.len() != expected_len {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "compact ShardDeltaFraudProof length mismatch",
            ));
        }
        let mut sample_deltas = Vec::with_capacity(count);
        let mut off = min_len;
        for _ in 0..count {
            let account_id = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
            let net_delta = i128::from_le_bytes(bytes[off + 4..off + 20].try_into().unwrap());
            sample_deltas.push(AccountNetDelta {
                account_id,
                net_delta,
            });
            off += ACCOUNT_NET_DELTA_WIRE_LEN;
        }
        Ok(Self {
            bad_header,
            claimed_supply_sum_mod_p,
            sample_deltas,
            merkle_sum_proof: None,
        })
    }

    /// Cryptographically verify that `bad_header` commits to fraudulent shard deltas via either:
    /// - O(log N) Merkle Sum Tree proof (`merkle_sum_proof: Some(_)`, works for ANY `net_delta_count`
    ///   including `>= 759`, C-28), OR
    /// - Full small-batch delta list (`sample_deltas`, `<= 758`).
    pub fn verify_fraud(&self, rlc_gamma: u128) -> Result<(), FractalMeshError> {
        let derived_gamma = derive_shard_rlc_gamma(&self.bad_header);
        let gamma = reduce(rlc_gamma);
        if gamma != derived_gamma {
            return Err(FractalMeshError::InvalidParameters(
                "rlc_gamma does not match deterministic committed header transcript",
            ));
        }

        if let Some(ref mp) = self.merkle_sum_proof {
            return match mp {
                DeltaSumMerkleFraud::RootViolation { root } => {
                    let digest = hash_delta_sum_root(root);
                    if !ct_eq_bytes(&digest, &self.bad_header.delta_cw_digest) {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM RootViolation does not match bad_header.delta_cw_digest",
                        ));
                    }
                    let expected_root_height = canonical_delta_tree_height(root.count);
                    if root.sum == 0
                        && root.count == self.bad_header.net_delta_count
                        && root.count > 0
                        && root.height == expected_root_height
                        && root.height <= 32
                    {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM RootViolation demonstrates no fraud",
                        ));
                    }
                    Ok(())
                }
                DeltaSumMerkleFraud::LeafViolation {
                    leaf_index,
                    leaf,
                    claimed_leaf,
                    path,
                } => {
                    let expected_leaf_hash =
                        hash_delta_sum_leaf(*leaf_index, leaf.account_id, leaf.net_delta);
                    if !ct_eq_bytes(&expected_leaf_hash, &claimed_leaf.hash) {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM LeafViolation claimed_leaf.hash mismatches leaf preimage",
                        ));
                    }
                    let (root, ovf) = walk_delta_sum_path(*claimed_leaf, path);
                    if ovf
                        || !ct_eq_bytes(&hash_delta_sum_root(&root), &self.bad_header.delta_cw_digest)
                    {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM LeafViolation Merkle path does not match bad_header.delta_cw_digest",
                        ));
                    }
                    let bad_leaf = leaf.net_delta == 0
                        || leaf.net_delta.unsigned_abs() > (MAX_ABS_NET_DELTA as u128)
                        || leaf.net_delta.unsigned_abs() >= PRIME_P;
                    let bad_metadata = claimed_leaf.sum != leaf.net_delta
                        || claimed_leaf.min_acct != leaf.account_id
                        || claimed_leaf.max_acct != leaf.account_id
                        || claimed_leaf.count != 1
                        || claimed_leaf.height != 0;
                    if !bad_leaf && !bad_metadata {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM LeafViolation leaf and metadata are valid; no fraud proven",
                        ));
                    }
                    Ok(())
                }
                DeltaSumMerkleFraud::OrderViolation { left, right, path } => {
                    if left.sum.checked_add(right.sum).is_none()
                        || left.count.checked_add(right.count).is_none()
                    {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM OrderViolation parent overflows (use InternalNodeViolation)",
                        ));
                    }
                    let parent = combine_delta_sum_nodes(left, right);
                    let (root, ovf) = walk_delta_sum_path(parent, path);
                    if ovf
                        || !ct_eq_bytes(&hash_delta_sum_root(&root), &self.bad_header.delta_cw_digest)
                    {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM OrderViolation Merkle path does not match bad_header.delta_cw_digest",
                        ));
                    }
                    if left.max_acct < right.min_acct {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM OrderViolation order is canonical; no fraud proven",
                        ));
                    }
                    Ok(())
                }
                DeltaSumMerkleFraud::InternalNodeViolation {
                    claimed_parent,
                    left,
                    right,
                    path,
                } => {
                    let expected_hash = hash_delta_sum_internal(left, right);
                    if !ct_eq_bytes(&expected_hash, &claimed_parent.hash) {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM InternalNodeViolation children do not match claimed_parent.hash",
                        ));
                    }
                    let (root, ovf) = walk_delta_sum_path(*claimed_parent, path);
                    if ovf
                        || !ct_eq_bytes(&hash_delta_sum_root(&root), &self.bad_header.delta_cw_digest)
                    {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM InternalNodeViolation path does not match bad_header.delta_cw_digest",
                        ));
                    }
                    let sum_bad = left.sum.checked_add(right.sum) != Some(claimed_parent.sum);
                    let range_bad = claimed_parent.min_acct != left.min_acct
                        || claimed_parent.max_acct != right.max_acct;
                    let count_bad =
                        left.count.checked_add(right.count) != Some(claimed_parent.count);
                    let order_bad = left.max_acct >= right.min_acct;
                    // H-12: Enforce canonical left-complete balance & exact height commitment so
                    // skewed depth->32 caterpillar trees are always provably slashable at depth <= 32!
                    let balance_bad = left.count == 0
                        || !left.count.is_power_of_two()
                        || right.count == 0
                        || right.count > left.count;
                    let height_bad = if !balance_bad {
                        let expected_left_h = left.count.trailing_zeros() as u8;
                        let expected_right_h = canonical_delta_tree_height(right.count);
                        left.height != expected_left_h
                            || right.height != expected_right_h
                            || claimed_parent.height != expected_left_h.saturating_add(1)
                            || claimed_parent.height > 32
                    } else {
                        true
                    };
                    if !sum_bad && !range_bad && !count_bad && !order_bad && !balance_bad && !height_bad {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM InternalNodeViolation metadata is honest; no fraud proven",
                        ));
                    }
                    Ok(())
                }
                DeltaSumMerkleFraud::EmptyCountMismatch => {
                    let empty_digest = sha3_256_domain(b"VRNM_DELTA_SUM_EMPTY_V3", &[]);
                    if !ct_eq_bytes(&empty_digest, &self.bad_header.delta_cw_digest)
                        || self.bad_header.net_delta_count == 0
                    {
                        return Err(FractalMeshError::InvalidCheckpointHeader(
                            "SDFM EmptyCountMismatch does not demonstrate fraud",
                        ));
                    }
                    Ok(())
                }
            };
        }

        if self.sample_deltas.len() != self.bad_header.net_delta_count as usize {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "fraud proof must supply all deltas committed by bad_header.net_delta_count",
            ));
        }
        let digest = HomomorphicDeltaNetter::compute_deltas_digest(&self.sample_deltas);
        if !ct_eq_bytes(&digest, &self.bad_header.delta_cw_digest) {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "fraud proof sample_deltas do not match bad_header.delta_cw_digest",
            ));
        }
        let mut exact_sum: i128 = 0;
        let mut overflowed = false;
        let mut out_of_bound = false;
        let mut supply_sum_f = 0u128;
        let mut prev_acct: Option<u32> = None;
        let mut non_canonical_order = false;
        for d in &self.sample_deltas {
            if let Some(prev) = prev_acct {
                if d.account_id <= prev {
                    non_canonical_order = true;
                }
            }
            prev_acct = Some(d.account_id);
            if d.net_delta == 0
                || d.net_delta.unsigned_abs() > (MAX_ABS_NET_DELTA as u128)
                || d.net_delta.unsigned_abs() >= PRIME_P
            {
                out_of_bound = true;
            }
            match exact_sum.checked_add(d.net_delta) {
                Some(v) => exact_sum = v,
                None => overflowed = true,
            }
            let df = HomomorphicDeltaNetter::signed_to_field(d.net_delta);
            supply_sum_f = add_mod(supply_sum_f, df);
        }
        if exact_sum == 0
            && !overflowed
            && !out_of_bound
            && !non_canonical_order
            && supply_sum_f == 0
        {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "deltas satisfy exact conservation; no shard fraud proven",
            ));
        }
        Ok(())
    }
}

// ============================================================================
// 3. Lock-Free 1-Hop Atomic Cross-Shard Teleportation (`AtomicShardTeleportNode`)
// ============================================================================

/// Compact authenticated 1-hop cross-shard coin / `OwnedObject` teleport receipt (C-11, M-13).
///
/// Replaces any shared cluster-wide symmetric secret with:
/// 1. Full 256-bit canonical SHA3-256 `nullifier` over all receipt fields (including `expiry_epoch`
///    and explicit `None` vs `Some(0)` encoding),
/// 2. SHA3-256 Merkle inclusion proof into `outbox_root`, cryptographically committed inside the
///    source shard's finalized `ShardCheckpointHeader.new_root` (`commit_state_and_outbox`), and
/// 3. Source-shard `>= 2f+1` validator quorum signatures (`source_quorum_sigs`) verified via
///    `ConsensusAuthVerifier`, so 1 (or up to `f`) compromised validators CANNOT mint coins!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TeleportReceipt {
    pub src_shard: u16,
    pub dst_shard: u16,
    pub src_epoch: u64,
    pub expiry_epoch: u64,
    pub nonce: u64,
    pub sender_id: u32,
    pub recipient_id: u32,
    pub amount: u64,
    pub owned_object_id: Option<u64>,
    pub nullifier: [u8; 32],
    pub leaf_index: usize,
    pub outbox_merkle_proof: Vec<[u8; 32]>,
    pub outbox_root: [u8; 32],
    pub state_commit: [u8; 32],
    pub source_quorum_sigs: Vec<(ValidatorId, ValidatorVoteSig)>,
}

impl TeleportReceipt {
    /// Canonical signing payload over which source-shard `>= quorum` validators attest to this
    /// receipt and its inclusion inside full 32-byte `cp_new_root` (H-16).
    pub fn quorum_signing_bytes(&self, cp_new_root: &[u8; 32]) -> Vec<u8> {
        let canon = AtomicShardTeleportNode::canonical_receipt_bytes(
            self.src_shard,
            self.dst_shard,
            self.src_epoch,
            self.expiry_epoch,
            self.nonce,
            self.sender_id,
            self.recipient_id,
            self.amount,
            self.owned_object_id,
        );
        let mut msg = Vec::with_capacity(32 + canon.len() + 32 + 32 + 32 + 8);
        msg.extend_from_slice(b"VRNM_TELEPORT_QUORUM_RECEIPT_V3!");
        msg.extend_from_slice(&canon);
        msg.extend_from_slice(&self.nullifier);
        msg.extend_from_slice(&self.outbox_root);
        msg.extend_from_slice(cp_new_root);
        msg.extend_from_slice(&(self.leaf_index as u64).to_le_bytes());
        msg
    }
}

/// Source-shard record of an outgoing teleport eligible for authenticated expiry reclaim (M-13).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PendingOutTeleport {
    pub sender_id: u32,
    pub dst_shard: u16,
    pub src_epoch: u64,
    pub expiry_epoch: u64,
    pub amount: u64,
    pub owned_object_id: Option<u64>,
}

fn hash_teleport_leaf(nullifier: &[u8; 32]) -> [u8; 32] {
    sha3_256_domain(b"VRNM_TELEPORT_OUTBOX_LEAF_V2", nullifier)
}

fn hash_teleport_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 64];
    buf[0..32].copy_from_slice(left);
    buf[32..64].copy_from_slice(right);
    sha3_256_domain(b"VRNM_TELEPORT_OUTBOX_NODE_V2", &buf)
}

fn empty_teleport_leaf() -> [u8; 32] {
    sha3_256_domain(b"VRNM_TELEPORT_OUTBOX_EMPTY_V2", &[])
}

fn build_teleport_merkle_tree(leaves: &[[u8; 32]]) -> ([u8; 32], Vec<Vec<[u8; 32]>>) {
    let n = leaves.len().max(1);
    let tree_size = n.next_power_of_two();
    let pad = empty_teleport_leaf();
    let mut levels: Vec<Vec<[u8; 32]>> = Vec::new();
    let mut current = vec![pad; tree_size];
    current[..leaves.len()].copy_from_slice(leaves);
    levels.push(current);

    while levels.last().unwrap().len() > 1 {
        let prev = levels.last().unwrap();
        let mut next = Vec::with_capacity(prev.len() / 2);
        for pair in prev.chunks_exact(2) {
            next.push(hash_teleport_node(&pair[0], &pair[1]));
        }
        levels.push(next);
    }

    let root = levels.last().unwrap()[0];
    let depth = levels.len() - 1;
    let mut proofs = Vec::with_capacity(leaves.len());
    for leaf_idx in 0..leaves.len() {
        let mut proof = Vec::with_capacity(depth);
        let mut idx = leaf_idx;
        for level in &levels[..depth] {
            let sibling = idx ^ 1;
            proof.push(level[sibling]);
            idx >>= 1;
        }
        proofs.push(proof);
    }
    (root, proofs)
}

fn verify_teleport_merkle_proof(
    leaf_idx: usize,
    leaf_hash: [u8; 32],
    proof: &[[u8; 32]],
    expected_root: &[u8; 32],
) -> bool {
    // M-14: Cap outbox_merkle_proof depth strictly to <= MAX_TELEPORT_MERKLE_DEPTH (32).
    if proof.len() > MAX_TELEPORT_MERKLE_DEPTH {
        return false;
    }
    let mut cur = leaf_hash;
    let mut idx = leaf_idx;
    for sib in proof {
        cur = if (idx & 1) == 0 {
            hash_teleport_node(&cur, sib)
        } else {
            hash_teleport_node(sib, &cur)
        };
        idx >>= 1;
    }
    idx == 0 && ct_eq_bytes(&cur, expected_root)
}

/// Autonomous shard state participating in 1-hop lock-free cross-shard teleportation (C-06, H-16, M-14).
pub struct AtomicShardTeleportNode {
    pub shard_id: u16,
    pub current_epoch: u64,
    pub min_accepted_epoch: u64,
    pub balances: BTreeMap<u32, u64>,
    pub owned_objects: BTreeMap<u64, u32>, // object_id -> owner_id
    pub trusted_checkpoints: BTreeMap<(u16, u64), ShardCheckpointHeader>,
    /// Map of `nullifier -> expiry_epoch` (NEVER `src_epoch`!) so claimed nullifiers are NEVER
    /// pruned before `min_epoch > expiry_epoch` (fixes C-06 cross-shard double-spend!).
    pub spent_nullifiers: BTreeMap<[u8; 32], u64>,
    used_out_nonces: HashSet<(u16, u64, u64)>, // (dst_shard, src_epoch, nonce)
    outbox_nullifiers: BTreeMap<u64, Vec<[u8; 32]>>, // src_epoch -> ordered emitted nullifiers
    /// Epochs whose outbox has been finalized and sealed against post-finalization mutation (M-14).
    finalized_outbox_epochs: BTreeSet<u64>,
    pub pending_out_teleports: BTreeMap<[u8; 32], PendingOutTeleport>,
}

impl AtomicShardTeleportNode {
    /// Create an autonomous shard teleport node with zero shared symmetric secrets (C-11).
    pub fn new(shard_id: u16) -> Self {
        Self {
            shard_id,
            current_epoch: 0,
            min_accepted_epoch: 0,
            balances: BTreeMap::new(),
            owned_objects: BTreeMap::new(),
            trusted_checkpoints: BTreeMap::new(),
            spent_nullifiers: BTreeMap::new(),
            used_out_nonces: HashSet::new(),
            outbox_nullifiers: BTreeMap::new(),
            finalized_outbox_epochs: BTreeSet::new(),
            pending_out_teleports: BTreeMap::new(),
        }
    }

    /// Deterministically bind a shard's 32-byte `state_commit` and teleport `outbox_root` into the
    /// full 32-byte `ShardCheckpointHeader.new_root` (H-16: eliminates 128-bit truncation!).
    pub fn commit_state_and_outbox(state_commit: &[u8; 32], outbox_root: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 64];
        buf[0..32].copy_from_slice(state_commit);
        buf[32..64].copy_from_slice(outbox_root);
        sha3_256_domain(b"VRNM_SHARD_STATE_OUTBOX_ROOT_V3", &buf)
    }

    /// Check whether this destination shard can safely attest non-claim for `(nullifier, expiry_epoch)`
    /// (C-06: refuses attestation if unexpired, already spent, or below the unpruned horizon!).
    pub fn can_attest_non_claim(&self, nullifier: &[u8; 32], expiry_epoch: u64) -> bool {
        self.current_epoch > expiry_epoch
            && expiry_epoch >= self.min_accepted_epoch
            && !self.spent_nullifiers.contains_key(nullifier)
    }

    /// Canonical injective byte encoding of receipt metadata (distinguishing `None` vs `Some(0)`
    /// and binding `expiry_epoch`).
    pub fn canonical_receipt_bytes(
        src_shard: u16,
        dst_shard: u16,
        src_epoch: u64,
        expiry_epoch: u64,
        nonce: u64,
        sender_id: u32,
        recipient_id: u32,
        amount: u64,
        owned_object_id: Option<u64>,
    ) -> [u8; 53] {
        let mut buf = [0u8; 53];
        buf[0..2].copy_from_slice(&src_shard.to_le_bytes());
        buf[2..4].copy_from_slice(&dst_shard.to_le_bytes());
        buf[4..12].copy_from_slice(&src_epoch.to_le_bytes());
        buf[12..20].copy_from_slice(&expiry_epoch.to_le_bytes());
        buf[20..28].copy_from_slice(&nonce.to_le_bytes());
        buf[28..32].copy_from_slice(&sender_id.to_le_bytes());
        buf[32..36].copy_from_slice(&recipient_id.to_le_bytes());
        buf[36..44].copy_from_slice(&amount.to_le_bytes());
        match owned_object_id {
            Some(oid) => {
                buf[44] = 1;
                buf[45..53].copy_from_slice(&oid.to_le_bytes());
            }
            None => {
                buf[44] = 0;
                buf[45..53].copy_from_slice(&0u64.to_le_bytes());
            }
        }
        buf
    }

    /// Compute the canonical 256-bit SHA3-256 nullifier for a teleport receipt.
    pub fn compute_nullifier(
        src_shard: u16,
        dst_shard: u16,
        src_epoch: u64,
        expiry_epoch: u64,
        nonce: u64,
        sender_id: u32,
        recipient_id: u32,
        amount: u64,
        owned_object_id: Option<u64>,
    ) -> [u8; 32] {
        let canon = Self::canonical_receipt_bytes(
            src_shard,
            dst_shard,
            src_epoch,
            expiry_epoch,
            nonce,
            sender_id,
            recipient_id,
            amount,
            owned_object_id,
        );
        sha3_256_domain(b"VRNM_TELEPORT_NULLIFIER_V3", &canon)
    }

    /// Canonical signing bytes for a destination-shard `>= 2f+1` non-claim expiry certificate
    /// authorizing the source shard to refund an expired unclaimed teleport (M-13).
    pub fn non_claim_expiry_signing_bytes(
        src_shard: u16,
        dst_shard: u16,
        nullifier: &[u8; 32],
        expiry_epoch: u64,
        dst_epoch: u64,
    ) -> Vec<u8> {
        let mut msg = Vec::with_capacity(80);
        msg.extend_from_slice(b"VRNM_TELEPORT_EXPIRED_NON_CLAIM!");
        msg.extend_from_slice(&src_shard.to_le_bytes());
        msg.extend_from_slice(&dst_shard.to_le_bytes());
        msg.extend_from_slice(nullifier);
        msg.extend_from_slice(&expiry_epoch.to_le_bytes());
        msg.extend_from_slice(&dst_epoch.to_le_bytes());
        msg
    }

    /// Hop 1 (Source Shard): Burn coins (and optionally lock/transfer `OwnedObject`) locally and
    /// record the teleport leaf in `src_epoch`'s outbox. Call [`Self::finalize_epoch_outbox`] after
    /// emitting all teleports for `src_epoch` to populate Merkle proofs, `outbox_root`, and
    /// `new_root` before collecting `>= 2f+1` source-shard quorum signatures!
    #[allow(clippy::too_many_arguments)]
    pub fn burn_and_emit_teleport(
        &mut self,
        dst_shard: u16,
        src_epoch: u64,
        expiry_epoch: u64,
        nonce: u64,
        sender_id: u32,
        recipient_id: u32,
        amount: u64,
        owned_object_id: Option<u64>,
    ) -> Result<TeleportReceipt, FractalMeshError> {
        if dst_shard == self.shard_id {
            return Err(FractalMeshError::InvalidParameters(
                "dst_shard must differ from src_shard",
            ));
        }
        if src_epoch < self.min_accepted_epoch {
            return Err(FractalMeshError::InvalidParameters(
                "src_epoch is below min_accepted_epoch",
            ));
        }
        // M-14: Refuse emitting new teleports into an already finalized epoch outbox!
        if self.finalized_outbox_epochs.contains(&src_epoch) {
            return Err(FractalMeshError::InvalidParameters(
                "src_epoch outbox is already finalized and sealed",
            ));
        }
        // C-06: Enforce bounded TTL `src_epoch <= expiry_epoch <= src_epoch + MAX_TELEPORT_TTL`.
        if expiry_epoch < src_epoch || expiry_epoch > src_epoch.saturating_add(MAX_TELEPORT_TTL) {
            return Err(FractalMeshError::InvalidParameters(
                "expiry_epoch must satisfy src_epoch <= expiry_epoch <= src_epoch + MAX_TELEPORT_TTL",
            ));
        }
        if amount == 0 && owned_object_id.is_none() {
            return Err(FractalMeshError::InvalidParameters(
                "teleport must transfer non-zero amount or an owned object",
            ));
        }
        let nonce_key = (dst_shard, src_epoch, nonce);
        if self.used_out_nonces.contains(&nonce_key) {
            return Err(FractalMeshError::InvalidParameters(
                "duplicate source teleport nonce",
            ));
        }

        // M-13: Read-only `.get()` balance check BEFORE mutating/inserting into `self.balances`!
        let cur_bal = self.balances.get(&sender_id).copied().unwrap_or(0);
        if cur_bal < amount {
            return Err(FractalMeshError::InsufficientBalance);
        }
        if let Some(oid) = owned_object_id {
            match self.owned_objects.get(&oid) {
                Some(&owner) if owner == sender_id => {}
                _ => return Err(FractalMeshError::InvalidTeleportProof),
            }
            self.owned_objects.remove(&oid);
        }
        if amount > 0 {
            let new_bal = cur_bal - amount;
            if new_bal == 0 {
                self.balances.remove(&sender_id);
            } else {
                self.balances.insert(sender_id, new_bal);
            }
        }
        self.used_out_nonces.insert(nonce_key);

        let nullifier = Self::compute_nullifier(
            self.shard_id,
            dst_shard,
            src_epoch,
            expiry_epoch,
            nonce,
            sender_id,
            recipient_id,
            amount,
            owned_object_id,
        );
        let outbox = self.outbox_nullifiers.entry(src_epoch).or_default();
        let leaf_index = outbox.len();
        outbox.push(nullifier);

        self.pending_out_teleports.insert(
            nullifier,
            PendingOutTeleport {
                sender_id,
                dst_shard,
                src_epoch,
                expiry_epoch,
                amount,
                owned_object_id,
            },
        );

        Ok(TeleportReceipt {
            src_shard: self.shard_id,
            dst_shard,
            src_epoch,
            expiry_epoch,
            nonce,
            sender_id,
            recipient_id,
            amount,
            owned_object_id,
            nullifier,
            leaf_index,
            outbox_merkle_proof: Vec::new(),
            outbox_root: [0u8; 32],
            state_commit: [0u8; 32],
            source_quorum_sigs: Vec::new(),
        })
    }

    /// Finalize and SEAL `src_epoch`'s outbox Merkle tree, bind `(state_commit, outbox_root)` into
    /// the full 32-byte checkpoint `new_root`, and populate Merkle inclusion proofs on all
    /// `receipts` emitted in `src_epoch` (C-11, H-16, M-14).
    pub fn finalize_epoch_outbox(
        &mut self,
        src_epoch: u64,
        state_commit: [u8; 32],
        receipts: &mut [TeleportReceipt],
    ) -> Result<([u8; 32], [u8; 32]), FractalMeshError> {
        let nullifiers = self
            .outbox_nullifiers
            .get(&src_epoch)
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        let leaves: Vec<[u8; 32]> = nullifiers.iter().map(hash_teleport_leaf).collect();
        let (outbox_root, proofs) = build_teleport_merkle_tree(&leaves);
        let new_root = Self::commit_state_and_outbox(&state_commit, &outbox_root);
        for r in receipts.iter_mut() {
            if r.src_shard != self.shard_id || r.src_epoch != src_epoch {
                return Err(FractalMeshError::InvalidParameters(
                    "receipt does not belong to finalized shard/epoch",
                ));
            }
            if r.leaf_index >= proofs.len() || nullifiers[r.leaf_index] != r.nullifier {
                return Err(FractalMeshError::InvalidTeleportProof);
            }
            r.outbox_merkle_proof = proofs[r.leaf_index].clone();
            r.outbox_root = outbox_root;
            r.state_commit = state_commit;
        }
        // M-14: Seal `src_epoch` so subsequent burns can never mutate this finalized outbox!
        self.finalized_outbox_epochs.insert(src_epoch);
        Ok((outbox_root, new_root))
    }

    /// Sync a global beacon checkpoint verified strictly by a `>= 2f+1` validator quorum signature
    /// set (C-11, H-06). Accepts checkpoints whose teleports can still be unexpired
    /// (`header.epoch + MAX_TELEPORT_TTL >= min_accepted_epoch`) so destination nodes syncing
    /// across an epoch boundary can still claim valid unexpired teleports. Rejects conflicting
    /// overwrites of an already synced `(shard_id, epoch)`.
    pub fn ingest_quorum_checkpoint(
        &mut self,
        header: ShardCheckpointHeader,
        votes: &[(ValidatorId, ValidatorVoteSig)],
        committee: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FractalMeshError> {
        if header.epoch.saturating_add(MAX_TELEPORT_TTL) < self.min_accepted_epoch {
            return Err(FractalMeshError::InvalidCheckpointHeader(
                "checkpoint epoch is past MAX_TELEPORT_TTL retention window",
            ));
        }
        HomomorphicDeltaNetter::verify_checkpoint_quorum(&header, votes, committee, verifier)?;
        let key = (header.shard_id, header.epoch);
        if let Some(existing) = self.trusted_checkpoints.get(&key) {
            if existing != &header {
                return Err(FractalMeshError::InvalidCheckpointHeader(
                    "conflicting quorum checkpoint overwrite rejected",
                ));
            }
            return Ok(());
        }
        self.trusted_checkpoints.insert(key, header);
        Ok(())
    }

    /// Hop 2 (Destination Shard): Verify `receipt` against:
    /// 1. Synced quorum-authenticated `ShardCheckpointHeader`,
    /// 2. `commit_state_and_outbox(state_commit, outbox_root) == cp.new_root`,
    /// 3. SHA3-256 Merkle inclusion proof into `outbox_root`,
    /// 4. Source-shard `>= 2f+1` unique validator quorum signatures (`source_quorum_sigs`),
    /// 5. Epoch freshness (`src_epoch >= min_accepted_epoch` and `current_epoch <= expiry_epoch`),
    /// 6. Atomic balance overflow & `OwnedObject` uniqueness checks before mutating state (C-11, M-13).
    pub fn claim_teleport(
        &mut self,
        receipt: &TeleportReceipt,
        src_committee: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FractalMeshError> {
        if receipt.dst_shard != self.shard_id || receipt.src_shard == self.shard_id {
            return Err(FractalMeshError::ShardOutOfRange(receipt.dst_shard));
        }
        if src_committee.len() < 4 {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        // C-06: Enforce bounded TTL & expiry-horizon freshness (allows claiming unexpired teleports
        // even when min_accepted_epoch > src_epoch while blocking expired/pruned receipts!).
        if receipt.expiry_epoch < receipt.src_epoch
            || receipt.expiry_epoch > receipt.src_epoch.saturating_add(MAX_TELEPORT_TTL)
            || receipt.expiry_epoch < self.min_accepted_epoch
            || self.current_epoch > receipt.expiry_epoch
        {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        if self.spent_nullifiers.contains_key(&receipt.nullifier) {
            return Err(FractalMeshError::TeleportNullifierReplayed(
                receipt.nullifier,
            ));
        }
        let Some(cp) = self
            .trusted_checkpoints
            .get(&(receipt.src_shard, receipt.src_epoch))
        else {
            return Err(FractalMeshError::InvalidTeleportProof);
        };

        // 1. Recompute canonical 256-bit nullifier.
        let exp_null = Self::compute_nullifier(
            receipt.src_shard,
            receipt.dst_shard,
            receipt.src_epoch,
            receipt.expiry_epoch,
            receipt.nonce,
            receipt.sender_id,
            receipt.recipient_id,
            receipt.amount,
            receipt.owned_object_id,
        );
        if !ct_eq_bytes(&exp_null, &receipt.nullifier) {
            return Err(FractalMeshError::InvalidTeleportProof);
        }

        // 2. Verify `outbox_root` is cryptographically bound into full 32-byte `cp.new_root` (H-16).
        let expected_new_root =
            Self::commit_state_and_outbox(&receipt.state_commit, &receipt.outbox_root);
        if !ct_eq_bytes(&expected_new_root, &cp.new_root) {
            return Err(FractalMeshError::InvalidTeleportProof);
        }

        // 3. Verify SHA3-256 Merkle inclusion proof into `outbox_root` (depth <= 32, M-14).
        let leaf = hash_teleport_leaf(&receipt.nullifier);
        if !verify_teleport_merkle_proof(
            receipt.leaf_index,
            leaf,
            &receipt.outbox_merkle_proof,
            &receipt.outbox_root,
        ) {
            return Err(FractalMeshError::InvalidTeleportProof);
        }

        // 4. Verify `>= quorum` distinct source-shard committee signatures over the receipt (M-16).
        let max_votes = src_committee.len().saturating_mul(2);
        if receipt.source_quorum_sigs.len() > max_votes {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        let quorum = crate::safety_finality::bft_quorum_size(src_committee.len());
        let q_msg = receipt.quorum_signing_bytes(&cp.new_root);
        let mut seen_vids: BTreeSet<ValidatorId> = BTreeSet::new();
        let mut valid_signers: BTreeSet<ValidatorId> = BTreeSet::new();
        for (vid, sig) in &receipt.source_quorum_sigs {
            if !src_committee.contains(vid) || !seen_vids.insert(*vid) {
                continue;
            }
            if verifier.verify_validator_vote(*vid, &q_msg, sig) {
                valid_signers.insert(*vid);
                if valid_signers.len() >= quorum {
                    break;
                }
            }
        }
        if valid_signers.len() < quorum {
            return Err(FractalMeshError::InvalidTeleportProof);
        }

        // 5. Check overflow and object non-existence BEFORE mutating state or burning nullifier!
        let cur_bal = self.balances.get(&receipt.recipient_id).copied().unwrap_or(0);
        let new_bal = cur_bal
            .checked_add(receipt.amount)
            .ok_or(FractalMeshError::ArithmeticOverflow("destination balance overflow"))?;
        if let Some(oid) = receipt.owned_object_id {
            if self.owned_objects.contains_key(&oid) {
                return Err(FractalMeshError::ObjectAlreadyExists(oid));
            }
        }

        // C-06: Key `spent_nullifiers` strictly by `receipt.expiry_epoch` (NEVER `src_epoch`!) so
        // pruning can NEVER evict a spent nullifier before `min_epoch > expiry_epoch`!
        self.spent_nullifiers
            .insert(receipt.nullifier, receipt.expiry_epoch);
        if new_bal > 0 {
            self.balances.insert(receipt.recipient_id, new_bal);
        }
        if let Some(oid) = receipt.owned_object_id {
            self.owned_objects.insert(oid, receipt.recipient_id);
        }
        Ok(())
    }

    /// Source-shard authenticated expiry/reclaim (M-13): refund an unclaimed outgoing teleport once
    /// a `>= quorum` destination-shard validator quorum attests that `dst_epoch > expiry_epoch` and
    /// `nullifier` was never claimed on `dst_shard`.
    pub fn reclaim_expired_teleport(
        &mut self,
        nullifier: [u8; 32],
        dst_epoch: u64,
        dst_non_claim_sigs: &[(ValidatorId, ValidatorVoteSig)],
        dst_committee: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FractalMeshError> {
        if dst_committee.len() < 4 {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        let Some(pending) = self.pending_out_teleports.get(&nullifier).copied() else {
            return Err(FractalMeshError::InvalidTeleportProof);
        };
        if dst_epoch <= pending.expiry_epoch {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        let msg = Self::non_claim_expiry_signing_bytes(
            self.shard_id,
            pending.dst_shard,
            &nullifier,
            pending.expiry_epoch,
            dst_epoch,
        );
        let max_votes = dst_committee.len().saturating_mul(2);
        if dst_non_claim_sigs.len() > max_votes {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        let quorum = crate::safety_finality::bft_quorum_size(dst_committee.len());
        let mut seen_vids: BTreeSet<ValidatorId> = BTreeSet::new();
        let mut valid_signers: BTreeSet<ValidatorId> = BTreeSet::new();
        for (vid, sig) in dst_non_claim_sigs {
            if !dst_committee.contains(vid) || !seen_vids.insert(*vid) {
                continue;
            }
            if verifier.verify_validator_vote(*vid, &msg, sig) {
                valid_signers.insert(*vid);
                if valid_signers.len() >= quorum {
                    break;
                }
            }
        }
        if valid_signers.len() < quorum {
            return Err(FractalMeshError::InvalidTeleportProof);
        }

        let cur_bal = self.balances.get(&pending.sender_id).copied().unwrap_or(0);
        let refunded = cur_bal
            .checked_add(pending.amount)
            .ok_or(FractalMeshError::ArithmeticOverflow("reclaim balance overflow"))?;
        if let Some(oid) = pending.owned_object_id {
            if self.owned_objects.contains_key(&oid) {
                return Err(FractalMeshError::ObjectAlreadyExists(oid));
            }
        }

        self.pending_out_teleports.remove(&nullifier);
        if refunded > 0 {
            self.balances.insert(pending.sender_id, refunded);
        }
        if let Some(oid) = pending.owned_object_id {
            self.owned_objects.insert(oid, pending.sender_id);
        }
        Ok(())
    }

    /// Canonical signing bytes for a destination-shard `>= 2f+1` claim settlement certificate
    /// allowing the source shard to immediately prune a settled `pending_out_teleports` entry (H-06).
    pub fn claim_settlement_signing_bytes(
        src_shard: u16,
        dst_shard: u16,
        nullifier: &[u8; 32],
        dst_claim_epoch: u64,
    ) -> Vec<u8> {
        let mut msg = Vec::with_capacity(72);
        msg.extend_from_slice(b"VRNM_TELEPORT_CLAIMED_SETTLED_V1");
        msg.extend_from_slice(&src_shard.to_le_bytes());
        msg.extend_from_slice(&dst_shard.to_le_bytes());
        msg.extend_from_slice(nullifier);
        msg.extend_from_slice(&dst_claim_epoch.to_le_bytes());
        msg
    }

    /// Source-shard settlement pruning (H-06): remove a `pending_out_teleports` entry once a
    /// `>= quorum` destination-shard validator quorum attests that `nullifier` was claimed on
    /// `dst_shard`.
    pub fn settle_claimed_out_teleport(
        &mut self,
        nullifier: [u8; 32],
        dst_claim_epoch: u64,
        dst_claim_sigs: &[(ValidatorId, ValidatorVoteSig)],
        dst_committee: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FractalMeshError> {
        if dst_committee.len() < 4 {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        let Some(pending) = self.pending_out_teleports.get(&nullifier).copied() else {
            return Err(FractalMeshError::InvalidTeleportProof);
        };
        if dst_claim_epoch < pending.src_epoch || dst_claim_epoch > pending.expiry_epoch {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        let msg = Self::claim_settlement_signing_bytes(
            self.shard_id,
            pending.dst_shard,
            &nullifier,
            dst_claim_epoch,
        );
        let max_votes = dst_committee.len().saturating_mul(2);
        if dst_claim_sigs.len() > max_votes {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        let quorum = crate::safety_finality::bft_quorum_size(dst_committee.len());
        let mut seen_vids: BTreeSet<ValidatorId> = BTreeSet::new();
        let mut valid_signers: BTreeSet<ValidatorId> = BTreeSet::new();
        for (vid, sig) in dst_claim_sigs {
            if !dst_committee.contains(vid) || !seen_vids.insert(*vid) {
                continue;
            }
            if verifier.verify_validator_vote(*vid, &msg, sig) {
                valid_signers.insert(*vid);
                if valid_signers.len() >= quorum {
                    break;
                }
            }
        }
        if valid_signers.len() < quorum {
            return Err(FractalMeshError::InvalidTeleportProof);
        }
        self.pending_out_teleports.remove(&nullifier);
        Ok(())
    }

    /// Advance `min_accepted_epoch` and safely prune ONLY expired nullifiers (`expiry_epoch < min_epoch`),
    /// outbound nonces, sealed outboxes, settled/past-grace `pending_out_teleports` (H-06), and
    /// expired checkpoints (`ep + MAX_TELEPORT_TTL < min_epoch`), eliminating both cross-shard
    /// double-spend, premature claim DoS, and unbounded outbound teleport memory growth (C-06, H-06).
    pub fn prune_before_epoch(&mut self, min_epoch: u64) {
        if min_epoch <= self.min_accepted_epoch {
            return;
        }
        self.min_accepted_epoch = min_epoch;
        // C-06: Retain spent nullifiers strictly until min_epoch > expiry_epoch!
        self.spent_nullifiers
            .retain(|_, expiry_ep| *expiry_ep >= min_epoch);
        self.used_out_nonces.retain(|&(_, ep, _)| ep >= min_epoch);
        // C-06: Retain trusted checkpoints while any teleport from `ep` could still be unexpired!
        self.trusted_checkpoints
            .retain(|&(_, ep), _| ep.saturating_add(MAX_TELEPORT_TTL) >= min_epoch);
        self.outbox_nullifiers.retain(|&ep, _| ep >= min_epoch);
        self.finalized_outbox_epochs.retain(|&ep| ep >= min_epoch);
        // H-06: Prune long-expired outbound pending entries once past expiry + MAX_TELEPORT_TTL
        // reclaim grace window so `pending_out_teleports` never leaks unbounded memory.
        self.pending_out_teleports
            .retain(|_, p| p.expiry_epoch.saturating_add(MAX_TELEPORT_TTL) >= min_epoch);
    }
}

// ============================================================================
// 4. `FractalShardMesh` - Linear Multi-Shard WAN Scaling Calculator
// ============================================================================

/// Physically grounded WAN scaling model for `M` autonomous geo-shards (`1..=1024+`).
///
/// NOTE: `projected_global_wan_tps` is a calculated linear extrapolation
/// (`measured_per_shard_tcp_tps * num_shards`), NOT a directly executed multi-shard benchmark.
#[derive(Debug, Clone)]
pub struct FractalWanScalingBudget {
    pub num_shards: usize,
    pub measured_per_shard_tcp_tps: f64,
    /// Calculated linear scaling extrapolation (`measured_per_shard_tcp_tps * num_shards`).
    pub projected_global_wan_tps: f64,
    /// Always `true`: explicitly marks `projected_global_wan_tps` as a linear calculation.
    pub is_calculated_linear_scaling: bool,
    pub wire_bytes_per_tx: f64,
    pub rs_overhead_factor: f64,
    pub per_validator_shard_mbps: f64,
    pub bft_fanout_and_tcp_overhead_mbps: f64,
    pub global_beacon_mbps_at_10hz: f64,
    pub das_sampling_mbps: f64,
    pub total_validator_nic_mbps: f64,
    pub fits_1gbps_commodity_vps: bool,
    pub fits_10gbps_datacenter_nic: bool,
}

/// Autonomous Fractal Geo-Shard Mesh planner computing honest NIC & WAN budgets.
pub struct FractalShardMesh {
    pub num_shards: usize,
    pub da_k: usize,
    pub da_n: usize,
    pub beacon_hz: f64,
}

impl FractalShardMesh {
    pub fn new(num_shards: usize, da_k: usize, da_n: usize) -> Result<Self, FractalMeshError> {
        if num_shards == 0 || num_shards > 65_535 {
            return Err(FractalMeshError::InvalidParameters(
                "num_shards must be in 1..=65535",
            ));
        }
        if da_k == 0 || da_n <= da_k || da_n > 256 {
            return Err(FractalMeshError::InvalidParameters(
                "require 1 <= da_k < da_n <= 256",
            ));
        }
        Ok(Self {
            num_shards,
            da_k,
            da_n,
            beacon_hz: 10.0,
        })
    }

    /// Compute honest per-validator NIC bandwidth & calculated linear multi-shard scaling
    /// from an empirically measured single-shard TCP TPS (`measured_per_shard_tcp_tps`) and
    /// full proposer-egress `wire_bytes_per_tx` (3x proposer fanout, B-01).
    ///
    /// Honestly accounts for:
    /// 1. Full proposer fanout + RS erasure overhead (`per_validator_shard_mbps`),
    /// 2. Client tx ingress + 16B per-sender auth tag + 10% BFT vote/TCP/IP control overhead
    ///    (`bft_fanout_and_tcp_overhead_mbps`),
    /// 3. Global beacon header sync (`num_shards * 176 B * beacon_hz`), and
    /// 4. Actual implemented `RsErasureDa` shred-leaf DAS sampling bandwidth (B-01): because
    ///    `RsErasureDa` hashes entire `cols * 16 B` shreds as Merkle leaves (not 512 B cells),
    ///    sampling `min(16, da_n)` shreds per shard across all `num_shards` shards at `beacon_hz`
    ///    costs `num_shards * samples * (cols * 16 + merkle_depth * 32) * beacon_hz * 8 / 1e6` Mbps.
    pub fn evaluate_wan_budget(
        &self,
        measured_per_shard_tcp_tps: f64,
        wire_bytes_per_tx: f64,
    ) -> FractalWanScalingBudget {
        let rs_overhead = (self.da_n as f64) / (self.da_k as f64);
        // wire_bytes_per_tx represents total proposer fanout egress bytes/tx (e.g. 3x per-link).
        // Enforce a 3x minimum fanout floor if caller passes single-link 16B/tx directly.
        let effective_proposer_bptx = wire_bytes_per_tx.max(48.0);
        let per_link_bptx = effective_proposer_bptx / 3.0;
        let per_validator_shard_mbps =
            (measured_per_shard_tcp_tps * effective_proposer_bptx * rs_overhead * 8.0) / 1e6;

        // Honest client ingress (per-link payload + 16 B per-sender auth) + 10% BFT/TCP control.
        let client_ingress_and_auth_mbps =
            (measured_per_shard_tcp_tps * (per_link_bptx + 16.0) * 8.0) / 1e6;
        let control_and_tcp_mbps =
            (per_validator_shard_mbps + client_ingress_and_auth_mbps) * 0.10;
        let bft_fanout_and_tcp_overhead_mbps = client_ingress_and_auth_mbps + control_and_tcp_mbps;

        // Global beacon sync: `num_shards * 176 B * beacon_hz * 8 bits`.
        let global_beacon_mbps_at_10hz =
            (self.num_shards as f64) * (SHARD_CHECKPOINT_HEADER_LEN as f64) * self.beacon_hz * 8.0
                / 1e6;

        // B-01: Compute DAS bytes directly from actual implemented `RsErasureDa` shred sizes!
        // Each epoch payload of `(measured_per_shard_tcp_tps / beacon_hz) * per_link_bptx` bytes
        // encodes into `cols = ceil((ceil(payload / 15) + 1) / da_k)` field elements (16 B each)
        // per shred leaf, plus `ceil(log2(da_n)) * 32 B` SHA3-256 Merkle inclusion proof.
        let das_samples_per_shard_per_epoch = 16.0_f64.min(self.da_n as f64);
        let epoch_payload_bytes =
            (measured_per_shard_tcp_tps / self.beacon_hz.max(1e-9)) * per_link_bptx;
        let total_symbols = (epoch_payload_bytes / 15.0).ceil() + 1.0;
        let cols_per_shred = (total_symbols / (self.da_k as f64)).ceil().max(1.0);
        let merkle_depth = (self.da_n.next_power_of_two().trailing_zeros() as f64).max(1.0);
        let actual_shred_bytes_with_proof = cols_per_shred * 16.0 + merkle_depth * 32.0;
        let das_sampling_mbps = (self.num_shards as f64)
            * das_samples_per_shard_per_epoch
            * actual_shred_bytes_with_proof
            * self.beacon_hz
            * 8.0
            / 1e6;

        let total_validator_nic_mbps = per_validator_shard_mbps
            + bft_fanout_and_tcp_overhead_mbps
            + global_beacon_mbps_at_10hz
            + das_sampling_mbps;

        FractalWanScalingBudget {
            num_shards: self.num_shards,
            measured_per_shard_tcp_tps,
            projected_global_wan_tps: measured_per_shard_tcp_tps * (self.num_shards as f64),
            is_calculated_linear_scaling: true,
            wire_bytes_per_tx: effective_proposer_bptx,
            rs_overhead_factor: rs_overhead,
            per_validator_shard_mbps,
            bft_fanout_and_tcp_overhead_mbps,
            global_beacon_mbps_at_10hz,
            das_sampling_mbps,
            total_validator_nic_mbps,
            fits_1gbps_commodity_vps: total_validator_nic_mbps < 1_000.0,
            fits_10gbps_datacenter_nic: total_validator_nic_mbps < 10_000.0,
        }
    }
}

// ============================================================================
// Tests (C-10, C-11, C-12, B-01, B-07 Regression Suite)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_homomorphic_delta_netter_128b_checkpoint_and_compression() {
        let n = 16_384usize;
        let senders: Vec<u32> = (0..n).map(|i| (i % 64) as u32).collect();
        let recipients: Vec<u32> = (0..n).map(|i| ((i + 1) % 64) as u32).collect();
        let amounts: Vec<u64> = (0..n).map(|i| 1 + (i as u64 % 5)).collect();
        let gamma = 0x1234_5678_9ABC_DEF0_1122_3344_5566_7789u128;

        let pkg = HomomorphicDeltaNetter::net_epoch_batch(
            7,
            42,
            [0x11u8; 32],
            8,
            12,
            [0x22u8; 32],
            &senders,
            &recipients,
            &amounts,
            gamma,
        )
        .unwrap();

        let bytes = pkg.header.to_bytes();
        assert_eq!(bytes.len(), SHARD_CHECKPOINT_HEADER_LEN);
        assert_eq!(ShardCheckpointHeader::from_bytes(&bytes).unwrap(), pkg.header);
        // Exact 20-byte AccountNetDelta accounting (B-07):
        assert_eq!(
            pkg.netted_delta_bytes,
            SHARD_CHECKPOINT_HEADER_LEN + pkg.deltas.len() * ACCOUNT_NET_DELTA_WIRE_LEN
        );
        assert!(
            pkg.compression_ratio > 150.0,
            "expected strong netting compression, got {}",
            pkg.compression_ratio
        );

        HomomorphicDeltaNetter::verify_netted_deltas(&pkg.header, &pkg.deltas, gamma).unwrap();
        HomomorphicDeltaNetter::verify_netted_deltas_with_raw_batch(
            &pkg.header,
            &pkg.deltas,
            &senders,
            &recipients,
            &amounts,
            gamma,
        )
        .unwrap();

        // C-05 Regression: Replacing negative delta -x with i128::MAX - x MUST NOT pass verify_fraud!
        if let Some(neg_idx) = pkg.deltas.iter().position(|d| d.net_delta < 0) {
            let mut equiv_deltas = pkg.deltas.clone();
            let x = equiv_deltas[neg_idx].net_delta.unsigned_abs();
            equiv_deltas[neg_idx].net_delta = (i128::MAX as u128 - x) as i128;
            let fake_fp = ShardDeltaFraudProof {
                bad_header: pkg.header,
                claimed_supply_sum_mod_p: 0,
                sample_deltas: equiv_deltas,
                merkle_sum_proof: None,
            };
            let derived_g = derive_shard_rlc_gamma(&pkg.header);
            assert!(
                fake_fp.verify_fraud(derived_g).is_err(),
                "C-05: i128::MAX == PRIME_P substitution MUST NOT forge fraud against honest header!"
            );
        }

        // C-10: Crafted zero-sum balance-stealing deltas with matching digest & rlc_proof_tag
        // MUST be rejected by verify_netted_deltas_with_raw_batch!
        let steal_deltas = vec![
            AccountNetDelta {
                account_id: 999,
                net_delta: 50_000,
            },
            AccountNetDelta {
                account_id: 1_000,
                net_delta: -50_000,
            },
        ];
        let steal_digest = HomomorphicDeltaNetter::compute_deltas_digest(&steal_deltas);
        let steal_state = HomomorphicDeltaNetter::compute_state_commit(&[0u8; 32], &steal_digest);
        let steal_new_root = AtomicShardTeleportNode::commit_state_and_outbox(
            &steal_state,
            &HomomorphicDeltaNetter::empty_outbox_root(),
        );
        let mut steal_hdr = ShardCheckpointHeader {
            shard_id: 7,
            flags: 1,
            tx_count: 1,
            epoch: 43,
            net_delta_count: 2,
            da_k: 8,
            da_n: 12,
            prev_root: [0u8; 32],
            new_root: steal_new_root,
            delta_cw_digest: steal_digest,
            rlc_proof_tag: [0u8; 16],
            da_root: [0u8; 32],
            supply_zero_tag: [0u8; 8],
        };
        let sg = derive_shard_rlc_gamma(&steal_hdr);
        let (pows, g8) = precompute_r_pows_8(sg);
        let raw_limbs = HomomorphicDeltaNetter::encode_raw_batch_limbs(&[1], &[2], &[100]);
        let raw_rlc = horner_stride8_batch_f127(&raw_limbs, &pows, g8);
        let digest_f = reduce(u128::from_le_bytes(steal_digest[0..16].try_into().unwrap()));
        let steal_rlc = add_mod(mul_mod(raw_rlc, sg), digest_f).to_le_bytes();
        steal_hdr.rlc_proof_tag = steal_rlc;
        steal_hdr.supply_zero_tag = HomomorphicDeltaNetter::compute_supply_zero_tag(
            &steal_new_root,
            &steal_rlc,
            2,
            1,
        );
        assert!(
            HomomorphicDeltaNetter::verify_netted_deltas_with_raw_batch(
                &steal_hdr,
                &steal_deltas,
                &[1],
                &[2],
                &[100],
                sg
            )
            .is_err(),
            "C-10: zero-sum balance-theft deltas MUST be rejected against raw batch"
        );

        // Injecting +1 vern inflation into netted deltas MUST be rejected.
        let mut inflated = pkg.deltas.clone();
        if let Some(first) = inflated.first_mut() {
            first.net_delta += 1;
        } else {
            inflated.push(AccountNetDelta {
                account_id: 0,
                net_delta: 1,
            });
        }
        assert!(HomomorphicDeltaNetter::verify_netted_deltas(&pkg.header, &inflated, gamma).is_err());

        // Compact fraud proof fits strictly inside MAX_COMPACT_SHARD_FRAUD_BYTES and round-trips cleanly.
        let fraud = ShardDeltaFraudProof {
            bad_header: pkg.header,
            claimed_supply_sum_mod_p: 1,
            sample_deltas: inflated,
            merkle_sum_proof: None,
        };
        let fraud_bytes = fraud.try_to_compact_fraud_bytes().unwrap();
        assert!(fraud_bytes.len() <= MAX_COMPACT_SHARD_FRAUD_BYTES);
        let decoded = ShardDeltaFraudProof::from_compact_fraud_bytes(&fraud_bytes).unwrap();
        assert_eq!(decoded, fraud);
    }

    #[test]
    fn test_c11_regression_mod_p_wraparound_and_64bit_amount_preservation() {
        let gamma = 0x1234_5678_9ABC_DEF0_1122_3344_5566_7789u128;

        // 1. Mod-P wraparound attack: positive deltas summing to PRIME_P = 2^127 - 1 (0 mod P)
        //    MUST be rejected!
        let malicious_deltas = vec![
            AccountNetDelta {
                account_id: 1,
                net_delta: 1i128 << 126,
            },
            AccountNetDelta {
                account_id: 2,
                net_delta: (1i128 << 126) - 1,
            },
        ];
        // Build matching SHA3-256 header digest for the malicious deltas so only conservation catches it.
        let digest = HomomorphicDeltaNetter::compute_deltas_digest(&malicious_deltas);
        let state_commit = HomomorphicDeltaNetter::compute_state_commit(&[0u8; 32], &digest);
        let new_root = AtomicShardTeleportNode::commit_state_and_outbox(
            &state_commit,
            &HomomorphicDeltaNetter::empty_outbox_root(),
        );
        let bad_header = ShardCheckpointHeader {
            shard_id: 0,
            flags: 1,
            tx_count: 2,
            epoch: 1,
            net_delta_count: 2,
            da_k: 8,
            da_n: 12,
            prev_root: [0u8; 32],
            new_root,
            delta_cw_digest: digest,
            rlc_proof_tag: [0u8; 16],
            da_root: [0u8; 32],
            supply_zero_tag: HomomorphicDeltaNetter::compute_supply_zero_tag(
                &new_root,
                &[0u8; 16],
                2,
                2,
            ),
        };
        assert!(matches!(
            HomomorphicDeltaNetter::verify_netted_deltas(&bad_header, &malicious_deltas, gamma),
            Err(FractalMeshError::SupplyConservationViolation { .. })
        ));
        // Fraud proof verifying the bad header + malicious deltas under derived gamma MUST succeed!
        let derived_g = derive_shard_rlc_gamma(&bad_header);
        let fp = ShardDeltaFraudProof {
            bad_header,
            claimed_supply_sum_mod_p: 0,
            sample_deltas: malicious_deltas,
            merkle_sum_proof: None,
        };
        fp.verify_fraud(derived_g).unwrap();

        // 2. Full 64-bit amount preservation: top 8 bits of amounts[i] MUST affect rlc_proof_tag.
        let pkg_a = HomomorphicDeltaNetter::net_epoch_batch(
            0,
            1,
            [0u8; 32],
            8,
            12,
            [0u8; 32],
            &[1],
            &[2],
            &[0x0100_0000_0000_0001u64],
            gamma,
        )
        .unwrap();
        let pkg_b = HomomorphicDeltaNetter::net_epoch_batch(
            0,
            1,
            [0u8; 32],
            8,
            12,
            [0u8; 32],
            &[1],
            &[2],
            &[0x0200_0000_0000_0001u64],
            gamma,
        )
        .unwrap();
        assert_ne!(
            pkg_a.header.rlc_proof_tag, pkg_b.header.rlc_proof_tag,
            "top 8 bits of amount must be authenticated in rlc_proof_tag"
        );
        // Tampering top 8 bits in raw batch verification MUST fail!
        assert!(HomomorphicDeltaNetter::verify_netted_deltas_with_raw_batch(
            &pkg_a.header,
            &pkg_a.deltas,
            &[1],
            &[2],
            &[0x0200_0000_0000_0001u64],
            gamma
        )
        .is_err());

        // 3. Duplicate account_ids MUST be rejected.
        let dup_deltas = vec![
            AccountNetDelta {
                account_id: 5,
                net_delta: 10,
            },
            AccountNetDelta {
                account_id: 5,
                net_delta: -10,
            },
        ];
        let mut h_dup = pkg_a.header;
        h_dup.net_delta_count = 2;
        assert!(HomomorphicDeltaNetter::verify_netted_deltas(&h_dup, &dup_deltas, gamma).is_err());
    }

    #[test]
    fn test_rs_erasure_da_systematic_encode_and_any_k_of_n_recovery() {
        let da = RsErasureDa::new(8, 12).unwrap();
        let payload: Vec<u8> = (0..4_096).map(|i| ((i * 73 + 19) & 0xFF) as u8).collect();
        let (shreds, da_root_32) = da.try_encode_bytes_merkle(&payload).unwrap();
        assert_eq!(shreds.len(), 12);
        assert_ne!(da_root_32, [0u8; 32]);

        for sh in &shreds {
            assert!(da.verify_shred_inclusion(sh, &da_root_32));
        }

        // Drop 4 systematic shreds and recover 100% EXACTLY with full Merkle + codeword verification!
        let surviving: Vec<RsDaShred> = vec![
            shreds[1].clone(),
            shreds[3].clone(),
            shreds[4].clone(),
            shreds[6].clone(),
            shreds[8].clone(),
            shreds[9].clone(),
            shreds[10].clone(),
            shreds[11].clone(),
        ];
        let recovered = da.decode_bytes_verified(&surviving, &da_root_32).unwrap();
        assert_eq!(recovered, payload);

        // Fewer than k=8 shreds must fail cleanly.
        assert!(matches!(
            da.decode_bytes(&surviving[..7]),
            Err(FractalMeshError::InsufficientDaShreds { have: 7, need: 8 })
        ));
        assert!(da.das_evasion_probability(30) < 1e-5);
    }

    #[test]
    fn test_c12_regression_rs_da_oom_guard_and_parity_poisoning_rejection() {
        let da = RsErasureDa::new(4, 6).unwrap();

        // 1. OOM attack: crafted shred setting symbols[0] = usize::MAX MUST return Err (never OOM!).
        let mut crafted: Vec<RsDaShred> = (1..=4)
            .map(|idx| RsDaShred {
                index: idx,
                symbols: vec![0u128; 2],
                merkle_proof: Vec::new(),
            })
            .collect();
        crafted[0].symbols[0] = (usize::MAX as u128).min(PRIME_P - 1);
        assert!(matches!(
            da.decode_bytes(&crafted),
            Err(FractalMeshError::InvalidDaProof(_))
        ));

        // 2. Parity poisoning attack: flip 1 parity shred and recompute fake Merkle tree ->
        //    decode_bytes_verified MUST catch parity disagreement when re-encoding all n shreds!
        let payload = b"honest shard block payload for RS-DA poisoning test";
        let (mut shreds, _) = da.try_encode_bytes_merkle(payload).unwrap();
        // Poison parity shred 5 (index 6):
        shreds[5].symbols[0] = add_mod(shreds[5].symbols[0], 1);
        // Recompute Merkle tree over the poisoned (inconsistent) codeword:
        let leaves: Vec<[u8; 32]> = shreds
            .iter()
            .map(|sh| hash_shred_leaf(sh.index, &sh.symbols))
            .collect();
        let (poisoned_root, proofs) = build_da_merkle_tree(&leaves);
        for (sh, p) in shreds.iter_mut().zip(proofs.into_iter()) {
            sh.merkle_proof = p;
        }
        // Decoding from systematic shreds 0..4 against poisoned_root MUST FAIL because
        // re-encoding shred 6 produces honest parity, which differs from poisoned_root!
        assert!(matches!(
            da.decode_bytes_verified(&shreds[0..4], &poisoned_root),
            Err(FractalMeshError::InvalidDaProof(_))
        ));
        // Decoding from shreds [0,1,2,5] also MUST FAIL against poisoned_root!
        let alt_subset = vec![
            shreds[0].clone(),
            shreds[1].clone(),
            shreds[2].clone(),
            shreds[5].clone(),
        ];
        assert!(matches!(
            da.decode_bytes_verified(&alt_subset, &poisoned_root),
            Err(FractalMeshError::InvalidDaProof(_))
        ));
        // Passing > k shreds including the poisoned shred also fails decode_bytes!
        assert!(matches!(
            da.decode_bytes(&shreds),
            Err(FractalMeshError::InvalidDaProof(_))
        ));
    }

    #[test]
    fn test_atomic_1hop_cross_shard_teleport_quorum_merkle_and_expiry_reclaim() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry};
        let mut auth = ValidatorAuthRegistry::new();
        let mut src_keys = BTreeMap::new();
        let mut src_committee = BTreeSet::new();
        for vid in 0u64..4 {
            let sk = HashOtsValidatorKey::from_seed_with_height(vid, [0x40 + vid as u8; 32], 4);
            auth.register_public_key(sk.public_key());
            src_keys.insert(vid, sk);
            src_committee.insert(vid);
        }
        let mut dst_keys = BTreeMap::new();
        let mut dst_committee = BTreeSet::new();
        for vid in 10u64..14 {
            let sk = HashOtsValidatorKey::from_seed_with_height(vid, [0x70 + vid as u8; 32], 4);
            auth.register_public_key(sk.public_key());
            dst_keys.insert(vid, sk);
            dst_committee.insert(vid);
        }

        let mut shard_a = AtomicShardTeleportNode::new(0);
        let mut shard_b = AtomicShardTeleportNode::new(1);
        shard_b.current_epoch = 1;

        shard_a.balances.insert(10, 5_000);
        shard_a.owned_objects.insert(777, 10);

        // M-13: Unfunded burn MUST NOT insert a zero-balance entry into `shard_a.balances`!
        assert!(matches!(
            shard_a.burn_and_emit_teleport(1, 1, 5, 99, 999, 20, 10, None),
            Err(FractalMeshError::InsufficientBalance)
        ));
        assert!(!shard_a.balances.contains_key(&999));

        // Hop 1: Burn 1,500 vern + OwnedObject #777 on Shard 0 (plus a 2nd teleport for expiry test).
        let r1 = shard_a
            .burn_and_emit_teleport(1, 1, 5, 1, 10, 20, 1_500, Some(777))
            .unwrap();
        let r_expire = shard_a
            .burn_and_emit_teleport(1, 1, 3, 2, 10, 21, 500, None)
            .unwrap();
        assert_eq!(shard_a.balances[&10], 3_000);
        assert!(!shard_a.owned_objects.contains_key(&777));

        let mut receipts = vec![r1, r_expire];
        let state_commit = [0xABu8; 32];
        let (_outbox_root, new_root) = shard_a
            .finalize_epoch_outbox(1, state_commit, &mut receipts)
            .unwrap();
        let mut receipt = receipts[0].clone();
        let expire_receipt = receipts[1].clone();

        let cp_a = ShardCheckpointHeader {
            shard_id: 0,
            flags: 1,
            tx_count: 100,
            epoch: 1,
            net_delta_count: 10,
            da_k: 8,
            da_n: 12,
            prev_root: [0u8; 32],
            new_root,
            delta_cw_digest: [0xCDu8; 32],
            rlc_proof_tag: [0xEFu8; 16],
            da_root: [0x12u8; 32],
            supply_zero_tag: [0u8; 8],
        };

        // C-11: A single compromised validator (1 < quorum=3) CANNOT certify checkpoint OR receipt!
        let cp_msg = cp_a.signing_bytes();
        let one_vote = vec![(0, src_keys.get_mut(&0).unwrap().sign_message(&cp_msg))];
        assert!(shard_b
            .ingest_quorum_checkpoint(cp_a, &one_vote, &src_committee, &auth)
            .is_err());

        // Honest 3-of-4 source-shard quorum certifies cp_a.
        let cp_votes: Vec<(ValidatorId, ValidatorVoteSig)> = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&cp_msg)))
            .collect();
        shard_b
            .ingest_quorum_checkpoint(cp_a, &cp_votes, &src_committee, &auth)
            .unwrap();

        // Conflicting overwrite of already-synced (shard_id, epoch) MUST be rejected!
        let mut fake_cp = cp_a;
        fake_cp.new_root[0] ^= 0xFF;
        let fake_msg = fake_cp.signing_bytes();
        let fake_votes: Vec<(ValidatorId, ValidatorVoteSig)> = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&fake_msg)))
            .collect();
        assert!(shard_b
            .ingest_quorum_checkpoint(fake_cp, &fake_votes, &src_committee, &auth)
            .is_err());

        // C-11: Receipt with only 1 validator signature MUST be rejected!
        let q_msg = receipt.quorum_signing_bytes(&cp_a.new_root);
        receipt.source_quorum_sigs = vec![(0, src_keys.get_mut(&0).unwrap().sign_message(&q_msg))];
        assert_eq!(
            shard_b.claim_teleport(&receipt, &src_committee, &auth),
            Err(FractalMeshError::InvalidTeleportProof)
        );

        // Attach 3-of-4 source-shard quorum signatures -> claim succeeds!
        receipt.source_quorum_sigs = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&q_msg)))
            .collect();
        shard_b.claim_teleport(&receipt, &src_committee, &auth).unwrap();
        assert_eq!(shard_b.balances[&20], 1_500);
        assert_eq!(shard_b.owned_objects[&777], 20);

        // Replaying the same TeleportReceipt MUST fail with TeleportNullifierReplayed!
        assert_eq!(
            shard_b.claim_teleport(&receipt, &src_committee, &auth),
            Err(FractalMeshError::TeleportNullifierReplayed(receipt.nullifier))
        );

        // M-13: Expiry + authenticated source reclaim!
        shard_b.current_epoch = 4;
        let mut exp_r = expire_receipt.clone();
        let exp_q_msg = exp_r.quorum_signing_bytes(&cp_a.new_root);
        exp_r.source_quorum_sigs = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&exp_q_msg)))
            .collect();
        assert_eq!(
            shard_b.claim_teleport(&exp_r, &src_committee, &auth),
            Err(FractalMeshError::InvalidTeleportProof)
        );

        // Destination 3-of-4 quorum signs non-claim expiry cert at dst_epoch = 4 > 3 -> source refunds 500!
        let nc_msg = AtomicShardTeleportNode::non_claim_expiry_signing_bytes(
            0,
            1,
            &exp_r.nullifier,
            exp_r.expiry_epoch,
            4,
        );
        let dst_sigs: Vec<(ValidatorId, ValidatorVoteSig)> = (10u64..13)
            .map(|v| (v, dst_keys.get_mut(&v).unwrap().sign_message(&nc_msg)))
            .collect();
        shard_a
            .reclaim_expired_teleport(exp_r.nullifier, 4, &dst_sigs, &dst_committee, &auth)
            .unwrap();
        assert_eq!(shard_a.balances[&10], 3_500);
        // Exact global supply conservation: 3,500 + 1,500 == 5,000!
        assert_eq!(shard_a.balances[&10] + shard_b.balances[&20], 5_000);

        // C-06 Regression: Pruning at min_epoch = 2 while receipt.expiry_epoch == 5 MUST RETAIN
        // `spent_nullifiers` so cross-shard double-spend / false non-claim reclaim is impossible!
        shard_b.prune_before_epoch(2);
        assert!(
            shard_b.spent_nullifiers.contains_key(&receipt.nullifier),
            "C-06: spent nullifier must remain until min_epoch > expiry_epoch"
        );
        assert!(!shard_b.can_attest_non_claim(&receipt.nullifier, receipt.expiry_epoch));
        // Only after min_epoch > expiry_epoch (e.g. 6 > 5) is the expired nullifier pruned!
        shard_b.prune_before_epoch(6);
        assert!(shard_b.spent_nullifiers.is_empty());
        assert_eq!(
            shard_b.claim_teleport(&receipt, &src_committee, &auth),
            Err(FractalMeshError::InvalidTeleportProof)
        );
        // M-14: Post-finalization burn into already finalized src_epoch == 1 MUST be rejected!
        assert!(shard_a
            .burn_and_emit_teleport(1, 1, 5, 999, 10, 20, 10, None)
            .is_err());
    }

    #[test]
    fn test_c10_regression_none_vs_some0_collision_and_overflow() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry};
        let mut auth = ValidatorAuthRegistry::new();
        let mut src_keys = BTreeMap::new();
        let mut src_committee = BTreeSet::new();
        for vid in 0u64..4 {
            let sk = HashOtsValidatorKey::from_seed_with_height(vid, [0x50 + vid as u8; 32], 4);
            auth.register_public_key(sk.public_key());
            src_keys.insert(vid, sk);
            src_committee.insert(vid);
        }

        let mut shard_a = AtomicShardTeleportNode::new(0);
        let mut shard_b = AtomicShardTeleportNode::new(1);
        shard_b.current_epoch = 1;
        shard_a.balances.insert(10, 10_000);
        shard_b.balances.insert(20, u64::MAX - 50);

        let r_none_raw = shard_a
            .burn_and_emit_teleport(1, 1, 10, 100, 10, 21, 100, None)
            .unwrap();
        let r_ovf_raw = shard_a
            .burn_and_emit_teleport(1, 1, 10, 103, 10, 20, 100, None)
            .unwrap();
        let mut batch = vec![r_none_raw, r_ovf_raw];
        let (_outbox_root, new_root) = shard_a
            .finalize_epoch_outbox(1, [0x33u8; 32], &mut batch)
            .unwrap();

        let cp_a = ShardCheckpointHeader {
            shard_id: 0,
            flags: 1,
            tx_count: 2,
            epoch: 1,
            net_delta_count: 2,
            da_k: 8,
            da_n: 12,
            prev_root: [0u8; 32],
            new_root,
            delta_cw_digest: [0u8; 32],
            rlc_proof_tag: [0u8; 16],
            da_root: [0u8; 32],
            supply_zero_tag: [0u8; 8],
        };
        let cp_msg = cp_a.signing_bytes();
        let cp_votes: Vec<(ValidatorId, ValidatorVoteSig)> = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&cp_msg)))
            .collect();
        shard_b
            .ingest_quorum_checkpoint(cp_a, &cp_votes, &src_committee, &auth)
            .unwrap();

        // 1. None vs Some(0) forgery MUST be rejected!
        let mut r_none = batch[0].clone();
        let q0 = r_none.quorum_signing_bytes(&cp_a.new_root);
        r_none.source_quorum_sigs = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&q0)))
            .collect();
        r_none.owned_object_id = Some(0);
        assert_eq!(
            shard_b.claim_teleport(&r_none, &src_committee, &auth),
            Err(FractalMeshError::InvalidTeleportProof)
        );

        // 2. Self-teleport and duplicate nonce MUST be rejected!
        assert!(shard_a
            .burn_and_emit_teleport(0, 1, 10, 101, 10, 21, 10, None)
            .is_err());
        assert!(shard_a
            .burn_and_emit_teleport(1, 1, 10, 100, 10, 21, 10, None)
            .is_err());

        // 3. High-bit recipient_id and high-bit object_id MUST produce distinct 256-bit nullifiers!
        let n1 = AtomicShardTeleportNode::compute_nullifier(
            0,
            1,
            1,
            10,
            1,
            10,
            (1u32 << 31) + 5,
            50,
            Some((1u64 << 63) + 7),
        );
        let n2 = AtomicShardTeleportNode::compute_nullifier(0, 1, 1, 10, 2, 10, 5, 51, Some(7));
        assert_ne!(n1, n2);

        // 4. Overflow on destination balance MUST fail atomically without burning nullifier!
        let mut r_ovf = batch[1].clone();
        let q1 = r_ovf.quorum_signing_bytes(&cp_a.new_root);
        r_ovf.source_quorum_sigs = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&q1)))
            .collect();
        assert!(matches!(
            shard_b.claim_teleport(&r_ovf, &src_committee, &auth),
            Err(FractalMeshError::ArithmeticOverflow(_))
        ));
        assert!(!shard_b.spent_nullifiers.contains_key(&r_ovf.nullifier));
        assert_eq!(shard_b.balances[&20], u64::MAX - 50);
    }

    #[test]
    fn test_fractal_wan_mesh_1024_shards_honest_nic_budget_at_1b_wan_tps() {
        let mesh = FractalShardMesh::new(1_024, 8, 12).unwrap();
        let budget = mesh.evaluate_wan_budget(1_000_000.0, 48.0);
        assert!(budget.is_calculated_linear_scaling);
        assert!(budget.projected_global_wan_tps >= 1_000_000_000.0);
        // B-01: 1,024 shards * 176 B * 10 Hz * 8 bits = 14.42 Mbps global beacon headers,
        // plus honest 3x proposer fanout, client ingress + auth, and ACTUAL RsErasureDa
        // shred-leaf DAS bandwidth (which exceeds both 1 Gbps and 10 Gbps NICs at 1,024 shards).
        assert!(budget.global_beacon_mbps_at_10hz > 14.0 && budget.global_beacon_mbps_at_10hz < 15.0);
        assert!(
            budget.das_sampling_mbps > 10_000.0,
            "B-01: actual RsErasureDa shred-leaf DAS across 1,024 shards must exceed 10 Gbps, got {:.1} Mbps",
            budget.das_sampling_mbps
        );
        assert!(
            !budget.fits_1gbps_commodity_vps,
            "B-01: honest 1B TPS / 1,024-shard WAN NIC budget exceeds 1 Gbps"
        );
        assert!(
            !budget.fits_10gbps_datacenter_nic,
            "B-01: full-shred DAS across 1,024 shards exceeds 10 Gbps datacenter NIC"
        );
    }

    #[test]
    fn test_c28_regression_large_checkpoint_1024_accounts_compact_merkle_fraud_proof() {
        // Construct a fraudulent checkpoint touching 1,024 accounts (> 758 legacy ceiling)
        // whose net supply sum is inflated by +1,000 vern.
        let mut inflated_deltas: Vec<AccountNetDelta> = (0u32..1_024)
            .map(|acct| AccountNetDelta {
                account_id: acct,
                net_delta: if acct % 2 == 0 { 10 } else { -10 },
            })
            .collect();
        inflated_deltas[512].net_delta += 1_000;

        let digest = HomomorphicDeltaNetter::compute_deltas_digest(&inflated_deltas);
        let state_commit = HomomorphicDeltaNetter::compute_state_commit(&[0x44u8; 32], &digest);
        let new_root = AtomicShardTeleportNode::commit_state_and_outbox(
            &state_commit,
            &HomomorphicDeltaNetter::empty_outbox_root(),
        );
        let bad_header = ShardCheckpointHeader {
            shard_id: 3,
            flags: 1,
            tx_count: 4_096,
            epoch: 9,
            net_delta_count: inflated_deltas.len() as u32,
            da_k: 8,
            da_n: 12,
            prev_root: [0x44u8; 32],
            new_root,
            delta_cw_digest: digest,
            rlc_proof_tag: [0u8; 16],
            da_root: [0u8; 32],
            supply_zero_tag: HomomorphicDeltaNetter::compute_supply_zero_tag(
                &new_root,
                &[0u8; 16],
                inflated_deltas.len() as u32,
                4_096,
            ),
        };

        // C-28: Compact Merkle Sum Tree fraud proof MUST succeed for >= 759 accounts,
        // fit well inside MAX_COMPACT_SHARD_FRAUD_BYTES (< 2 KB!), round-trip cleanly,
        // and verify against bad_header.
        let compact_fp =
            ShardDeltaFraudProof::build_compact_merkle_fraud_proof(bad_header, &inflated_deltas)
                .expect("C-28: 1,024-account inflation must produce a compact Merkle sum fraud proof");
        let wire = compact_fp.try_to_compact_fraud_bytes().unwrap();
        assert!(
            wire.len() < 2_048 && wire.len() <= MAX_COMPACT_SHARD_FRAUD_BYTES,
            "C-28: compact Merkle fraud proof must be O(log N) (< 2 KB), got {} B",
            wire.len()
        );
        let decoded = ShardDeltaFraudProof::from_compact_fraud_bytes(&wire).unwrap();
        assert_eq!(decoded, compact_fp);
        let derived_g = derive_shard_rlc_gamma(&bad_header);
        decoded.verify_fraud(derived_g).unwrap();

        // Honest 1,024-account zero-sum checkpoint MUST NOT produce a valid fraud proof!
        inflated_deltas[512].net_delta -= 1_000;
        let honest_digest = HomomorphicDeltaNetter::compute_deltas_digest(&inflated_deltas);
        let honest_state =
            HomomorphicDeltaNetter::compute_state_commit(&[0x44u8; 32], &honest_digest);
        let honest_root = AtomicShardTeleportNode::commit_state_and_outbox(
            &honest_state,
            &HomomorphicDeltaNetter::empty_outbox_root(),
        );
        let honest_header = ShardCheckpointHeader {
            new_root: honest_root,
            delta_cw_digest: honest_digest,
            supply_zero_tag: HomomorphicDeltaNetter::compute_supply_zero_tag(
                &honest_root,
                &[0u8; 16],
                inflated_deltas.len() as u32,
                4_096,
            ),
            ..bad_header
        };
        assert!(
            ShardDeltaFraudProof::build_compact_merkle_fraud_proof(honest_header, &inflated_deltas)
                .is_err(),
            "C-28: honest zero-sum 1,024-account checkpoint must not be provable as fraudulent"
        );
    }

    #[test]
    fn test_h06_regression_teleport_checkpoint_window_outbox_verify_and_pending_prune() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry};

        // 1. H-06: verify_netted_deltas_with_raw_batch_and_outbox must verify checkpoints
        //    carrying a non-empty outbox_root!
        let senders = vec![1u32, 2, 3];
        let recipients = vec![2u32, 3, 1];
        let amounts = vec![50u64, 25, 10];
        let pkg = HomomorphicDeltaNetter::net_epoch_batch(
            0,
            5,
            [0x11u8; 32],
            8,
            12,
            [0x22u8; 32],
            &senders,
            &recipients,
            &amounts,
            0,
        )
        .unwrap();
        let non_empty_outbox = [0x99u8; 32];
        let mut hdr_with_outbox = pkg.header;
        let state_commit =
            HomomorphicDeltaNetter::compute_state_commit(&hdr_with_outbox.prev_root, &hdr_with_outbox.delta_cw_digest);
        hdr_with_outbox.new_root =
            AtomicShardTeleportNode::commit_state_and_outbox(&state_commit, &non_empty_outbox);
        hdr_with_outbox.supply_zero_tag = HomomorphicDeltaNetter::compute_supply_zero_tag(
            &hdr_with_outbox.new_root,
            &hdr_with_outbox.rlc_proof_tag,
            hdr_with_outbox.net_delta_count,
            hdr_with_outbox.tx_count,
        );
        // Empty-outbox verifier fails, explicit-outbox verifier succeeds:
        assert!(HomomorphicDeltaNetter::verify_netted_deltas_with_raw_batch(
            &hdr_with_outbox,
            &pkg.deltas,
            &senders,
            &recipients,
            &amounts,
            0,
        )
        .is_err());
        HomomorphicDeltaNetter::verify_netted_deltas_with_raw_batch_and_outbox(
            &hdr_with_outbox,
            &pkg.deltas,
            &non_empty_outbox,
            &senders,
            &recipients,
            &amounts,
            0,
        )
        .unwrap();

        // 2. H-06: Destination node with min_accepted_epoch > src_epoch (but <= src_epoch + MAX_TELEPORT_TTL)
        //    MUST be able to sync source checkpoint and claim unexpired teleport; and source
        //    `pending_out_teleports` must prune via settlement and prune_before_epoch!
        let mut auth = ValidatorAuthRegistry::new();
        let mut src_keys = BTreeMap::new();
        let mut src_committee = BTreeSet::new();
        for vid in 0u64..4 {
            let sk = HashOtsValidatorKey::from_seed_with_height(vid, [0x20 + vid as u8; 32], 4);
            auth.register_public_key(sk.public_key());
            src_keys.insert(vid, sk);
            src_committee.insert(vid);
        }
        let mut dst_keys = BTreeMap::new();
        let mut dst_committee = BTreeSet::new();
        for vid in 10u64..14 {
            let sk = HashOtsValidatorKey::from_seed_with_height(vid, [0x60 + vid as u8; 32], 4);
            auth.register_public_key(sk.public_key());
            dst_keys.insert(vid, sk);
            dst_committee.insert(vid);
        }

        let mut shard_a = AtomicShardTeleportNode::new(0);
        let mut shard_b = AtomicShardTeleportNode::new(1);
        shard_a.balances.insert(1, 5_000);
        let r1 = shard_a
            .burn_and_emit_teleport(1, 10, 20, 1, 1, 2, 1_000, None)
            .unwrap();
        let r2 = shard_a
            .burn_and_emit_teleport(1, 10, 15, 2, 1, 3, 500, None)
            .unwrap();
        let mut batch = vec![r1, r2];
        let (_outbox_root, new_root) = shard_a
            .finalize_epoch_outbox(10, [0xAAu8; 32], &mut batch)
            .unwrap();

        let cp = ShardCheckpointHeader {
            shard_id: 0,
            flags: 1,
            tx_count: 2,
            epoch: 10,
            net_delta_count: 2,
            da_k: 8,
            da_n: 12,
            prev_root: [0u8; 32],
            new_root,
            delta_cw_digest: [0u8; 32],
            rlc_proof_tag: [0u8; 16],
            da_root: [0u8; 32],
            supply_zero_tag: [0u8; 8],
        };
        let cp_msg = cp.signing_bytes();
        let cp_votes: Vec<(ValidatorId, ValidatorVoteSig)> = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&cp_msg)))
            .collect();

        // Advance shard_b min_accepted_epoch to 15 (> src_epoch=10, <= 10 + MAX_TELEPORT_TTL).
        shard_b.current_epoch = 15;
        shard_b.prune_before_epoch(15);
        shard_b
            .ingest_quorum_checkpoint(cp, &cp_votes, &src_committee, &auth)
            .expect("H-06: unexpired checkpoint epoch 10 must be syncable when min_accepted_epoch=15");

        let mut claim_r = batch[0].clone();
        let q_msg = claim_r.quorum_signing_bytes(&cp.new_root);
        claim_r.source_quorum_sigs = (0u64..3)
            .map(|v| (v, src_keys.get_mut(&v).unwrap().sign_message(&q_msg)))
            .collect();
        shard_b
            .claim_teleport(&claim_r, &src_committee, &auth)
            .expect("H-06: claiming unexpired teleport after epoch-boundary sync must succeed");

        // Settle r1 on source shard_a with destination quorum proof -> removes from pending_out_teleports.
        assert_eq!(shard_a.pending_out_teleports.len(), 2);
        let settle_msg =
            AtomicShardTeleportNode::claim_settlement_signing_bytes(0, 1, &claim_r.nullifier, 15);
        let settle_sigs: Vec<(ValidatorId, ValidatorVoteSig)> = (10u64..13)
            .map(|v| (v, dst_keys.get_mut(&v).unwrap().sign_message(&settle_msg)))
            .collect();
        shard_a
            .settle_claimed_out_teleport(claim_r.nullifier, 15, &settle_sigs, &dst_committee, &auth)
            .unwrap();
        assert_eq!(shard_a.pending_out_teleports.len(), 1);

        // Pruning shard_a past r2.expiry_epoch + MAX_TELEPORT_TTL clears the remaining entry too.
        shard_a.prune_before_epoch(15 + MAX_TELEPORT_TTL + 1);
        assert!(shard_a.pending_out_teleports.is_empty());
    }

    #[test]
    fn test_m12_regression_rs_da_canonical_cols_and_oversized_err() {
        let da = RsErasureDa::new(4, 6).unwrap();
        let payload = b"canonical col check";
        let (mut shreds, _root) = da.try_encode_bytes_merkle(payload).unwrap();
        // Append 1 trailing zero column to every shred -> non-canonical bloat MUST be rejected!
        for sh in &mut shreds {
            sh.symbols.push(0);
        }
        assert!(
            matches!(
                da.decode_bytes(&shreds[..4]),
                Err(FractalMeshError::InvalidDaProof(_))
            ),
            "M-12: trailing zero-column padding must be rejected by decode_internal"
        );
    }

    #[test]
    fn test_c06_merkle_sum_tree_fraud_catches_metadata_lies_leaf_lies_and_empty_count_mismatch() {
        let make_hdr = |digest: [u8; 32], count: u32| ShardCheckpointHeader {
            shard_id: 7,
            epoch: 12,
            tx_count: 100,
            net_delta_count: count,
            da_k: 4,
            da_n: 6,
            flags: 0,
            prev_root: [0x11; 32],
            new_root: [0x22; 32],
            delta_cw_digest: digest,
            rlc_proof_tag: [0x33; 16],
            da_root: [0x44; 32],
            supply_zero_tag: [0u8; 8],
        };

        // Vector 1: Malicious proposer lies on root.min_acct = 999 while keeping root.sum = 0 & count = 2.
        let l0 = DeltaSumNode {
            hash: hash_delta_sum_leaf(0, 1, 1_000_000),
            sum: 0, // lied leaf sum!
            min_acct: 1,
            max_acct: 1,
            count: 1,
            height: 0,
        };
        let l1 = DeltaSumNode {
            hash: hash_delta_sum_leaf(1, 2, 0),
            sum: 0,
            min_acct: 2,
            max_acct: 2,
            count: 1,
            height: 0,
        };
        let bad_root = DeltaSumNode {
            hash: hash_delta_sum_internal(&l0, &l1),
            sum: 0,
            min_acct: 999, // lied min_acct!
            max_acct: 2,
            count: 2,
            height: 1,
        };
        let hdr1 = make_hdr(hash_delta_sum_root(&bad_root), 2);
        let gamma1 = derive_shard_rlc_gamma(&hdr1);
        let fp1 = ShardDeltaFraudProof {
            bad_header: hdr1,
            claimed_supply_sum_mod_p: 0,
            sample_deltas: Vec::new(),
            merkle_sum_proof: Some(DeltaSumMerkleFraud::InternalNodeViolation {
                claimed_parent: bad_root,
                left: l0,
                right: l1,
                path: Vec::new(),
            }),
        };
        let raw1 = fp1.try_to_compact_fraud_bytes().unwrap();
        let dec1 = ShardDeltaFraudProof::from_compact_fraud_bytes(&raw1).unwrap();
        assert!(dec1.verify_fraud(gamma1).is_ok(), "C-06: lied internal min_acct MUST be provable");

        // Vector 2: Honest ancestors + lied leaf metadata (hash commits +1_000_000, node claims sum = 0).
        let honest_root_v2 = combine_delta_sum_nodes(&l0, &l1);
        let hdr2 = make_hdr(hash_delta_sum_root(&honest_root_v2), 2);
        let gamma2 = derive_shard_rlc_gamma(&hdr2);
        let fp2 = ShardDeltaFraudProof {
            bad_header: hdr2,
            claimed_supply_sum_mod_p: 0,
            sample_deltas: Vec::new(),
            merkle_sum_proof: Some(DeltaSumMerkleFraud::LeafViolation {
                leaf_index: 0,
                leaf: AccountNetDelta {
                    account_id: 1,
                    net_delta: 1_000_000,
                },
                claimed_leaf: l0,
                path: vec![(true, l1)],
            }),
        };
        let raw2 = fp2.try_to_compact_fraud_bytes().unwrap();
        let dec2 = ShardDeltaFraudProof::from_compact_fraud_bytes(&raw2).unwrap();
        assert!(dec2.verify_fraud(gamma2).is_ok(), "C-06: lied leaf metadata sum=0 MUST be provable");

        // Vector 3: Empty-tree digest with net_delta_count > 0 -> EmptyCountMismatch!
        let empty_digest = sha3_256_domain(b"VRNM_DELTA_SUM_EMPTY_V3", &[]);
        let hdr3 = make_hdr(empty_digest, 5);
        let gamma3 = derive_shard_rlc_gamma(&hdr3);
        let fp3 = ShardDeltaFraudProof::build_compact_merkle_fraud_proof(hdr3, &[]).unwrap();
        let raw3 = fp3.try_to_compact_fraud_bytes().unwrap();
        let dec3 = ShardDeltaFraudProof::from_compact_fraud_bytes(&raw3).unwrap();
        assert!(dec3.verify_fraud(gamma3).is_ok(), "C-06: empty tree with net_delta_count > 0 MUST be provable");
    }

    #[test]
    fn test_r11_h12_caterpillar_tree_fraud_and_l28_da_n_bounds() {
        // L-28: da_n > 256 MUST fail closed instead of panicking in next_power_of_two()!
        assert!(FractalShardMesh::new(4, 1, 257).is_err());
        assert!(FractalShardMesh::new(4, 1, usize::MAX).is_err());
        assert!(FractalShardMesh::new(4, 4, 256).is_ok());

        // H-12: Build a depth-33 skewed caterpillar Merkle Sum Tree over 34 accounts where the
        // depth-33 leaf hides +1_000_000_000 supply inflation (claiming sum=0), while all 33
        // internal nodes satisfy exact sum=0, count, min/max, and ordering invariants!
        let make_hdr = |digest: [u8; 32], count: u32| ShardCheckpointHeader {
            shard_id: 7,
            epoch: 9,
            tx_count: 100,
            net_delta_count: count,
            da_k: 4,
            da_n: 6,
            flags: 0,
            prev_root: [0x11; 32],
            new_root: [0x22; 32],
            delta_cw_digest: digest,
            rlc_proof_tag: [0x33; 16],
            da_root: [0x44; 32],
            supply_zero_tag: [0u8; 8],
        };

        // Construct the skewed caterpillar bottom-up: leaf 0 (inflation) paired with leaf 1,
        // then paired one-by-one with leaves 2..=33 (33 levels deep!).
        let mut cur = DeltaSumNode {
            hash: hash_delta_sum_leaf(0, 1, 1_000_000_000),
            sum: 0, // forged leaf sum!
            min_acct: 1,
            max_acct: 1,
            count: 1,
            height: 0,
        };
        let mut last_left = cur;
        let mut last_right = cur;
        for idx in 1..=33u32 {
            let sib = DeltaSumNode {
                hash: hash_delta_sum_leaf(idx, idx + 1, 1),
                sum: if idx == 1 { 0 } else { 0 },
                min_acct: idx + 1,
                max_acct: idx + 1,
                count: 1,
                height: 0,
            };
            last_left = cur;
            last_right = sib;
            cur = combine_delta_sum_nodes(&cur, &sib);
        }
        // The caterpillar root has height = 33 (> 32) AND left.count = 33 (not a power of 2)!
        assert_eq!(cur.count, 34);
        assert_eq!(cur.height, 33);

        // Case 1: Proven directly at depth 0 via RootViolation (height 33 != canonical ceil(log2(34)) = 6)!
        let hdr_cat = make_hdr(hash_delta_sum_root(&cur), 34);
        let gamma_cat = derive_shard_rlc_gamma(&hdr_cat);
        let fp_root = ShardDeltaFraudProof {
            bad_header: hdr_cat,
            claimed_supply_sum_mod_p: 0,
            sample_deltas: Vec::new(),
            merkle_sum_proof: Some(DeltaSumMerkleFraud::RootViolation { root: cur }),
        };
        let wire_root = fp_root.try_to_compact_fraud_bytes().unwrap();
        let dec_root = ShardDeltaFraudProof::from_compact_fraud_bytes(&wire_root).unwrap();
        dec_root
            .verify_fraud(gamma_cat)
            .expect("H-12: caterpillar root with height=33 must be slashed by RootViolation");

        // Case 2: Even if attacker lies and claims root.height = 6 to dodge RootViolation,
        // depth-0 InternalNodeViolation IMMEDIATELY catches balance_bad (left.count=33 not pow2)
        // and height_bad in a compact wire proof (path len = 0 <= 32)!
        let mut lied_root = cur;
        lied_root.height = canonical_delta_tree_height(34);
        let hdr_lied = make_hdr(hash_delta_sum_root(&lied_root), 34);
        let gamma_lied = derive_shard_rlc_gamma(&hdr_lied);
        let fp_int = ShardDeltaFraudProof {
            bad_header: hdr_lied,
            claimed_supply_sum_mod_p: 0,
            sample_deltas: Vec::new(),
            merkle_sum_proof: Some(DeltaSumMerkleFraud::InternalNodeViolation {
                claimed_parent: lied_root,
                left: last_left,
                right: last_right,
                path: Vec::new(),
            }),
        };
        let wire_int = fp_int.try_to_compact_fraud_bytes().unwrap();
        let dec_int = ShardDeltaFraudProof::from_compact_fraud_bytes(&wire_int).unwrap();
        dec_int
            .verify_fraud(gamma_lied)
            .expect("H-12: skewed caterpillar with forged height=6 must be slashed by InternalNodeViolation at depth 0");
    }
}
