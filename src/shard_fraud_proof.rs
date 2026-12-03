#![forbid(unsafe_code)]
//! Compact Shard-Delta Checkpoint Fraud Proofs (`ShardDeltaFraudProof`) for Vernam (VRNM).
//!
//! Zero external crates (`std`-only Rust edition 2024).
//!
//! Provides the exact 176-byte [`ShardCheckpointHeader`], canonical ordered Merkle Sum Tree
//! commitments (`HomomorphicDeltaNetter::compute_deltas_digest`), deterministic post-commit
//! RLC challenge derivation (`derive_shard_rlc_gamma`), and compact `< 15,360 B` wire fraud
//! proofs (`SDFP` small-batch and O(log N) `SDFM` Merkle Sum Tree witnesses) consumed by
//! `glass_break` and `protocol_bridge`.

use std::fmt;

use crate::ct_hardening::ct_eq_bytes;
use crate::field::{PRIME_P, add_mod, reduce, sub_mod};
use crate::keccak::sha3_256_domain;

/// Exact wire size of a [`ShardCheckpointHeader`] (176 bytes with full 32-byte `prev_root`,
/// `new_root`, `delta_cw_digest`, and `da_root`, C-05, H-16).
pub const SHARD_CHECKPOINT_HEADER_LEN: usize = 176;

/// Exact wire size of one [`AccountNetDelta`] (`4 B account_id + 16 B i128 = 20 B`).
pub const ACCOUNT_NET_DELTA_WIRE_LEN: usize = 20;

/// Strict wire cap for compact shard-delta fraud proofs fitting inside `16,384 B` `UniversalFraudCert` (H-10).
pub const MAX_COMPACT_SHARD_FRAUD_BYTES: usize = 15_360;

/// Maximum permitted absolute net delta per account in one epoch (`< 2^100 << PRIME_P`).
pub const MAX_ABS_NET_DELTA: i128 = 1i128 << 100;

/// Errors returned by shard-delta checkpoint commitment and fraud-proof verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ShardFraudProofError {
    InvalidParameters(&'static str),
    SupplyConservationViolation { net_sum_mod_p: u128 },
    InvalidCheckpointHeader(&'static str),
}

impl fmt::Display for ShardFraudProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ShardFraudProofError {}

/// Compact 176-byte global beacon checkpoint emitted by an autonomous shard after netting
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
    pub fn from_bytes(b: &[u8]) -> Result<Self, ShardFraudProofError> {
        if b.len() != SHARD_CHECKPOINT_HEADER_LEN {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
/// committed [`ShardCheckpointHeader`] transcript (C-05: never trust an unbound attacker `gamma`).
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

/// Internal or leaf node of the canonical ordered Merkle Sum Tree committing to `AccountNetDelta`s
/// (C-28 / H-12: commits subtree `height` and canonical left-complete balance so skewed depth->32
/// caterpillar trees are provably slashable at depth `<= 32`).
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

    pub fn from_bytes(b: &[u8]) -> Result<Self, ShardFraudProofError> {
        if b.len() != Self::WIRE_LEN {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                path.push((true, level[pos + 1]));
            }
        } else {
            path.push((false, level[pos - 1]));
        }
        pos /= 2;
    }
    path
}

fn compute_deltas_merkle_sum_root(deltas: &[AccountNetDelta]) -> [u8; 32] {
    if deltas.is_empty() {
        return sha3_256_domain(b"VRNM_DELTA_SUM_EMPTY_V3", &[]);
    }
    let levels = build_delta_sum_tree_levels(deltas);
    let root = levels.last().unwrap()[0];
    hash_delta_sum_root(&root)
}

/// Compact O(log N) Merkle Sum Tree fraud witness proving a fraudulent `ShardCheckpointHeader`
/// of ANY `net_delta_count` (including `>= 759` accounts, e.g. `1,024` or `100,000`, C-28)
/// in `< 2 KB` (`<< MAX_COMPACT_SHARD_FRAUD_BYTES = 15_360`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeltaSumMerkleFraud {
    /// Root sum is non-zero (`root.sum != 0`) or committed count mismatches `net_delta_count`.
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
    /// An internal node's claimed metadata (`sum`, `min_acct`, `max_acct`, `count`, balance, height,
    /// or strict account ordering `left.max_acct < right.min_acct`) disagrees with `(left, right)` (C-06).
    InternalNodeViolation {
        claimed_parent: DeltaSumNode,
        left: DeltaSumNode,
        right: DeltaSumNode,
        path: Vec<(bool, DeltaSumNode)>,
    },
    /// Header commits to `VRNM_DELTA_SUM_EMPTY_V3` while claiming `net_delta_count != 0` (C-06).
    EmptyCountMismatch,
}

/// Homomorphic Algebraic State-Delta Commitment helpers over `F_(2^127 - 1)` and exact integer Z.
pub struct HomomorphicDeltaNetter;

impl HomomorphicDeltaNetter {
    /// Checked conversion of a signed `i128` delta into canonical `F_(2^127 - 1)` rejecting
    /// `|delta| >= PRIME_P` (C-05: eliminates `i128::MAX == PRIME_P` equivalence).
    #[inline]
    pub fn signed_to_field_checked(delta: i128) -> Result<u128, ShardFraudProofError> {
        if delta.unsigned_abs() >= PRIME_P {
            return Err(ShardFraudProofError::SupplyConservationViolation {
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
    /// `(account_id, net_delta)` encodings (C-05, C-28).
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
}

/// Compact shard-delta fraud artifact emitted by an honest watcher catching a fraudulent
/// shard checkpoint (supply inflation, non-canonical order, or bad delta bounds).
///
/// C-28: Supports BOTH full-delta small batches (`SDFP`, `<= 758` accounts) AND O(log N)
/// Merkle Sum Tree compact proofs (`SDFM`, `< 2 KB` for ANY `net_delta_count`), always fitting
/// strictly inside `MAX_COMPACT_SHARD_FRAUD_BYTES`.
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
) -> Result<Vec<(bool, DeltaSumNode)>, ShardFraudProofError> {
    if *off + 2 > bytes.len() {
        return Err(ShardFraudProofError::InvalidCheckpointHeader(
            "truncated DeltaSumMerkleFraud path len",
        ));
    }
    let path_len = u16::from_le_bytes(bytes[*off..*off + 2].try_into().unwrap()) as usize;
    *off += 2;
    if path_len > 32 {
        return Err(ShardFraudProofError::InvalidCheckpointHeader(
            "DeltaSumMerkleFraud path depth exceeds 32",
        ));
    }
    let needed = path_len * (1 + DeltaSumNode::WIRE_LEN);
    if *off + needed > bytes.len() {
        return Err(ShardFraudProofError::InvalidCheckpointHeader(
            "truncated DeltaSumMerkleFraud path nodes",
        ));
    }
    let mut path = Vec::with_capacity(path_len);
    for _ in 0..path_len {
        let dir = bytes[*off];
        if dir > 1 {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
        let (left, right) = if is_right_sib { (cur, sib) } else { (sib, cur) };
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
    /// `bad_header` and its full `deltas` list of ANY length (C-28).
    pub fn build_compact_merkle_fraud_proof(
        bad_header: ShardCheckpointHeader,
        deltas: &[AccountNetDelta],
    ) -> Result<Self, ShardFraudProofError> {
        let digest = HomomorphicDeltaNetter::compute_deltas_digest(deltas);
        if !ct_eq_bytes(&digest, &bad_header.delta_cw_digest) {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "deltas do not match bad_header.delta_cw_digest",
            ));
        }
        if deltas.is_empty() {
            if bad_header.net_delta_count == 0 {
                return Err(ShardFraudProofError::InvalidCheckpointHeader(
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

        if root.sum != 0 || root.count != bad_header.net_delta_count {
            return Ok(Self {
                bad_header,
                claimed_supply_sum_mod_p: HomomorphicDeltaNetter::signed_to_field(root.sum),
                sample_deltas: Vec::new(),
                merkle_sum_proof: Some(DeltaSumMerkleFraud::RootViolation { root }),
            });
        }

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

        Err(ShardFraudProofError::InvalidCheckpointHeader(
            "deltas satisfy exact conservation and canonical invariants; no fraud to prove",
        ))
    }

    /// Losslessly serialize into wire bytes up to `MAX_COMPACT_SHARD_FRAUD_BYTES` (`15,360 B`).
    pub fn try_to_compact_fraud_bytes(&self) -> Result<Vec<u8>, ShardFraudProofError> {
        if self.claimed_supply_sum_mod_p >= PRIME_P {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "claimed_supply_sum_mod_p must be canonical (< PRIME_P)",
            ));
        }
        if let Some(ref mp) = self.merkle_sum_proof {
            let mut out = Vec::with_capacity(512);
            out.extend_from_slice(b"SDFM");
            out.extend_from_slice(&0u32.to_le_bytes());
            out.extend_from_slice(&self.claimed_supply_sum_mod_p.to_le_bytes());
            out.extend_from_slice(&self.bad_header.to_bytes());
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
                return Err(ShardFraudProofError::InvalidCheckpointHeader(
                    "ShardDeltaFraudProof exceeds MAX_COMPACT_SHARD_FRAUD_BYTES",
                ));
            }
            return Ok(out);
        }

        let count = self.sample_deltas.len();
        let total = SHARD_CHECKPOINT_HEADER_LEN
            .checked_add(24)
            .and_then(|v| v.checked_add(count.checked_mul(ACCOUNT_NET_DELTA_WIRE_LEN)?))
            .ok_or(ShardFraudProofError::InvalidCheckpointHeader(
                "fraud proof length overflow",
            ))?;
        if total > MAX_COMPACT_SHARD_FRAUD_BYTES {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "ShardDeltaFraudProof exceeds MAX_COMPACT_SHARD_FRAUD_BYTES (use build_compact_merkle_fraud_proof)",
            ));
        }
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(b"SDFP");
        out.extend_from_slice(&(count as u32).to_le_bytes());
        out.extend_from_slice(&self.claimed_supply_sum_mod_p.to_le_bytes());
        out.extend_from_slice(&self.bad_header.to_bytes());
        for d in &self.sample_deltas {
            out.extend_from_slice(&d.account_id.to_le_bytes());
            out.extend_from_slice(&d.net_delta.to_le_bytes());
        }
        Ok(out)
    }

    /// Serialize into compact wire bytes strictly enforced `<= MAX_COMPACT_SHARD_FRAUD_BYTES` (H-10, L-01).
    ///
    /// Automatically upgrades oversized `SDFP` delta lists into an O(log N) `< 2 KB` `SDFM`
    /// Merkle Sum Tree proof instead of silently returning empty bytes. Prefer
    /// [`Self::try_to_compact_fraud_bytes`] for explicit fallible handling.
    pub fn to_compact_fraud_bytes(&self) -> Vec<u8> {
        match self.try_to_compact_fraud_bytes() {
            Ok(bytes) => bytes,
            Err(_) if self.merkle_sum_proof.is_none() && !self.sample_deltas.is_empty() => {
                Self::build_compact_merkle_fraud_proof(self.bad_header, &self.sample_deltas)
                    .and_then(|mp| mp.try_to_compact_fraud_bytes())
                    .unwrap_or_default()
            }
            Err(_) => Vec::new(),
        }
    }

    /// Decode a compact `ShardDeltaFraudProof` (`SDFM` Merkle Sum Tree or `SDFP` small-batch).
    pub fn from_compact_fraud_bytes(bytes: &[u8]) -> Result<Self, ShardFraudProofError> {
        let min_len = 24 + SHARD_CHECKPOINT_HEADER_LEN;
        if bytes.len() < min_len || bytes.len() > MAX_COMPACT_SHARD_FRAUD_BYTES {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "invalid compact ShardDeltaFraudProof length",
            ));
        }
        let claimed_supply_sum_mod_p = u128::from_le_bytes(bytes[8..24].try_into().unwrap());
        if claimed_supply_sum_mod_p >= PRIME_P {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "non-canonical claimed_supply_sum_mod_p (>= PRIME_P)",
            ));
        }
        let bad_header =
            ShardCheckpointHeader::from_bytes(&bytes[24..24 + SHARD_CHECKPOINT_HEADER_LEN])?;

        if &bytes[0..4] == b"SDFM" {
            // L-01: Strictly enforce reserved header field bytes[4..8] == 0 to eliminate malleability.
            if bytes[4..8] != [0u8; 4] {
                return Err(ShardFraudProofError::InvalidCheckpointHeader(
                    "non-zero reserved field in SDFM header",
                ));
            }
            let mut off = min_len;
            if off >= bytes.len() {
                return Err(ShardFraudProofError::InvalidCheckpointHeader(
                    "truncated SDFM variant tag",
                ));
            }
            let variant = bytes[off];
            off += 1;
            let mp = match variant {
                0 => {
                    if off + DeltaSumNode::WIRE_LEN != bytes.len() {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "invalid SDFM RootViolation length",
                        ));
                    }
                    let root = DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    DeltaSumMerkleFraud::RootViolation { root }
                }
                1 => {
                    if off + 24 + DeltaSumNode::WIRE_LEN > bytes.len() {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "truncated SDFM OrderViolation",
                        ));
                    }
                    let left = DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    off += DeltaSumNode::WIRE_LEN;
                    let right = DeltaSumNode::from_bytes(&bytes[off..off + DeltaSumNode::WIRE_LEN])?;
                    off += DeltaSumNode::WIRE_LEN;
                    let path = decode_merkle_path(bytes, &mut off)?;
                    if off != bytes.len() {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "trailing bytes in SDFM OrderViolation",
                        ));
                    }
                    DeltaSumMerkleFraud::OrderViolation { left, right, path }
                }
                3 => {
                    if off + DeltaSumNode::WIRE_LEN * 3 > bytes.len() {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "trailing bytes in SDFM EmptyCountMismatch",
                        ));
                    }
                    DeltaSumMerkleFraud::EmptyCountMismatch
                }
                _ => {
                    return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "missing SDFP/SDFM magic",
            ));
        }
        let count = usize::try_from(u32::from_le_bytes(bytes[4..8].try_into().unwrap()))
            .map_err(|_| ShardFraudProofError::InvalidCheckpointHeader("count exceeds usize"))?;
        let payload_bytes = count
            .checked_mul(ACCOUNT_NET_DELTA_WIRE_LEN)
            .ok_or(ShardFraudProofError::InvalidCheckpointHeader("count overflow"))?;
        let expected_len = min_len
            .checked_add(payload_bytes)
            .ok_or(ShardFraudProofError::InvalidCheckpointHeader("count overflow"))?;
        if bytes.len() != expected_len {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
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

    /// Cryptographically verify that `bad_header` commits to fraudulent shard deltas via either
    /// O(log N) Merkle Sum Tree proof (`SDFM`) or full small-batch delta list (`SDFP`).
    pub fn verify_fraud(&self, rlc_gamma: u128) -> Result<(), ShardFraudProofError> {
        let derived_gamma = derive_shard_rlc_gamma(&self.bad_header);
        let gamma = reduce(rlc_gamma);
        if gamma != derived_gamma {
            return Err(ShardFraudProofError::InvalidParameters(
                "rlc_gamma does not match deterministic committed header transcript",
            ));
        }
        // L-01: Enforce canonical claimed_supply_sum_mod_p (< PRIME_P) before branch verification.
        if self.claimed_supply_sum_mod_p >= PRIME_P {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "non-canonical claimed_supply_sum_mod_p (>= PRIME_P)",
            ));
        }

        if let Some(ref mp) = self.merkle_sum_proof {
            return match mp {
                DeltaSumMerkleFraud::RootViolation { root } => {
                    let expected_claimed = HomomorphicDeltaNetter::signed_to_field(root.sum);
                    if self.claimed_supply_sum_mod_p != expected_claimed {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM RootViolation claimed_supply_sum_mod_p mismatch",
                        ));
                    }
                    let digest = hash_delta_sum_root(root);
                    if !ct_eq_bytes(&digest, &self.bad_header.delta_cw_digest) {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                    let expected_claimed = HomomorphicDeltaNetter::signed_to_field(leaf.net_delta);
                    if self.claimed_supply_sum_mod_p != expected_claimed {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM LeafViolation claimed_supply_sum_mod_p mismatch",
                        ));
                    }
                    let expected_leaf_hash =
                        hash_delta_sum_leaf(*leaf_index, leaf.account_id, leaf.net_delta);
                    if !ct_eq_bytes(&expected_leaf_hash, &claimed_leaf.hash) {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM LeafViolation claimed_leaf.hash mismatches leaf preimage",
                        ));
                    }
                    let (root, ovf) = walk_delta_sum_path(*claimed_leaf, path);
                    if ovf
                        || !ct_eq_bytes(&hash_delta_sum_root(&root), &self.bad_header.delta_cw_digest)
                    {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM LeafViolation leaf and metadata are valid; no fraud proven",
                        ));
                    }
                    Ok(())
                }
                DeltaSumMerkleFraud::OrderViolation { left, right, path } => {
                    if self.claimed_supply_sum_mod_p != 0 {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM OrderViolation requires canonical claimed_supply_sum_mod_p == 0",
                        ));
                    }
                    if left.sum.checked_add(right.sum).is_none()
                        || left.count.checked_add(right.count).is_none()
                    {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM OrderViolation parent overflows (use InternalNodeViolation)",
                        ));
                    }
                    let parent = combine_delta_sum_nodes(left, right);
                    let (root, ovf) = walk_delta_sum_path(parent, path);
                    if ovf
                        || !ct_eq_bytes(&hash_delta_sum_root(&root), &self.bad_header.delta_cw_digest)
                    {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM OrderViolation Merkle path does not match bad_header.delta_cw_digest",
                        ));
                    }
                    if left.max_acct < right.min_acct {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
                    if self.claimed_supply_sum_mod_p != 0 {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM InternalNodeViolation requires canonical claimed_supply_sum_mod_p == 0",
                        ));
                    }
                    let expected_hash = hash_delta_sum_internal(left, right);
                    if !ct_eq_bytes(&expected_hash, &claimed_parent.hash) {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM InternalNodeViolation children do not match claimed_parent.hash",
                        ));
                    }
                    let (root, ovf) = walk_delta_sum_path(*claimed_parent, path);
                    if ovf
                        || !ct_eq_bytes(&hash_delta_sum_root(&root), &self.bad_header.delta_cw_digest)
                    {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM InternalNodeViolation path does not match bad_header.delta_cw_digest",
                        ));
                    }
                    let sum_bad = left.sum.checked_add(right.sum) != Some(claimed_parent.sum);
                    let range_bad = claimed_parent.min_acct != left.min_acct
                        || claimed_parent.max_acct != right.max_acct;
                    let count_bad =
                        left.count.checked_add(right.count) != Some(claimed_parent.count);
                    let order_bad = left.max_acct >= right.min_acct;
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
                    if !sum_bad && !range_bad && !count_bad && !order_bad && !balance_bad && !height_bad
                    {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM InternalNodeViolation metadata is honest; no fraud proven",
                        ));
                    }
                    Ok(())
                }
                DeltaSumMerkleFraud::EmptyCountMismatch => {
                    if self.claimed_supply_sum_mod_p != 0 {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM EmptyCountMismatch requires canonical claimed_supply_sum_mod_p == 0",
                        ));
                    }
                    let empty_digest = sha3_256_domain(b"VRNM_DELTA_SUM_EMPTY_V3", &[]);
                    if !ct_eq_bytes(&empty_digest, &self.bad_header.delta_cw_digest)
                        || self.bad_header.net_delta_count == 0
                    {
                        return Err(ShardFraudProofError::InvalidCheckpointHeader(
                            "SDFM EmptyCountMismatch does not demonstrate fraud",
                        ));
                    }
                    Ok(())
                }
            };
        }

        if self.sample_deltas.len() != self.bad_header.net_delta_count as usize {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "fraud proof must supply all deltas committed by bad_header.net_delta_count",
            ));
        }
        let digest = HomomorphicDeltaNetter::compute_deltas_digest(&self.sample_deltas);
        if !ct_eq_bytes(&digest, &self.bad_header.delta_cw_digest) {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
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
        if self.claimed_supply_sum_mod_p != supply_sum_f {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "SDFP claimed_supply_sum_mod_p does not match proven sample_deltas field sum",
            ));
        }
        if exact_sum == 0
            && !overflowed
            && !out_of_bound
            && !non_canonical_order
            && supply_sum_f == 0
        {
            return Err(ShardFraudProofError::InvalidCheckpointHeader(
                "deltas satisfy exact conservation; no shard fraud proven",
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_header(deltas: &[AccountNetDelta], net_delta_count: u32) -> ShardCheckpointHeader {
        let digest = HomomorphicDeltaNetter::compute_deltas_digest(deltas);
        let new_root = HomomorphicDeltaNetter::compute_state_commit(&[0x11; 32], &digest);
        ShardCheckpointHeader {
            shard_id: 3,
            flags: 0,
            tx_count: 100,
            epoch: 7,
            net_delta_count,
            da_k: 8,
            da_n: 12,
            prev_root: [0x11; 32],
            new_root,
            delta_cw_digest: digest,
            rlc_proof_tag: [0x22; 16],
            da_root: [0x33; 32],
            supply_zero_tag: [0x44; 8],
        }
    }

    #[test]
    fn test_checkpoint_header_wire_roundtrip_and_gamma() {
        let deltas = vec![
            AccountNetDelta {
                account_id: 1,
                net_delta: -500,
            },
            AccountNetDelta {
                account_id: 2,
                net_delta: 500,
            },
        ];
        let hdr = make_header(&deltas, 2);
        let raw = hdr.to_bytes();
        assert_eq!(raw.len(), SHARD_CHECKPOINT_HEADER_LEN);
        assert_eq!(ShardCheckpointHeader::from_bytes(&raw).unwrap(), hdr);
        assert!(ShardCheckpointHeader::from_bytes(&raw[..100]).is_err());

        let g1 = derive_shard_rlc_gamma(&hdr);
        let g2 = derive_shard_rlc_gamma(&hdr);
        assert_eq!(g1, g2);
        assert!(g1 >= 2 && g1 < PRIME_P);
    }

    #[test]
    fn test_sdfp_small_batch_inflation_and_honest_rejection() {
        let bad_deltas = vec![
            AccountNetDelta {
                account_id: 1,
                net_delta: -100,
            },
            AccountNetDelta {
                account_id: 2,
                net_delta: 200,
            },
        ];
        let bad_hdr = make_header(&bad_deltas, 2);
        let gamma = derive_shard_rlc_gamma(&bad_hdr);
        let fp = ShardDeltaFraudProof {
            bad_header: bad_hdr,
            claimed_supply_sum_mod_p: 100,
            sample_deltas: bad_deltas,
            merkle_sum_proof: None,
        };
        fp.verify_fraud(gamma).expect("inflated SDFP must verify");
        assert!(fp.verify_fraud(gamma ^ 1).is_err());

        let wire = fp.try_to_compact_fraud_bytes().unwrap();
        let decoded = ShardDeltaFraudProof::from_compact_fraud_bytes(&wire).unwrap();
        assert_eq!(decoded, fp);
        decoded.verify_fraud(gamma).unwrap();

        let honest_deltas = vec![
            AccountNetDelta {
                account_id: 1,
                net_delta: -100,
            },
            AccountNetDelta {
                account_id: 2,
                net_delta: 100,
            },
        ];
        let honest_hdr = make_header(&honest_deltas, 2);
        let honest_gamma = derive_shard_rlc_gamma(&honest_hdr);
        let bogus_fp = ShardDeltaFraudProof {
            bad_header: honest_hdr,
            claimed_supply_sum_mod_p: 0,
            sample_deltas: honest_deltas,
            merkle_sum_proof: None,
        };
        assert!(bogus_fp.verify_fraud(honest_gamma).is_err());
    }

    #[test]
    fn test_sdfm_compact_merkle_proof_for_large_batch_under_2kb() {
        // 1,024 accounts (> 758 full-batch cap) with a single +777 inflation at the last leaf.
        let mut deltas: Vec<AccountNetDelta> = (0..1_024u32)
            .map(|i| AccountNetDelta {
                account_id: i + 1,
                net_delta: if i % 2 == 0 { 10 } else { -10 },
            })
            .collect();
        deltas[1_023].net_delta += 777;
        let hdr = make_header(&deltas, 1_024);
        let gamma = derive_shard_rlc_gamma(&hdr);
        let proof = ShardDeltaFraudProof::build_compact_merkle_fraud_proof(hdr, &deltas).unwrap();
        let wire = proof.try_to_compact_fraud_bytes().unwrap();
        assert!(wire.len() < 2_048, "SDFM proof must stay compact (< 2 KB), got {}", wire.len());
        let decoded = ShardDeltaFraudProof::from_compact_fraud_bytes(&wire).unwrap();
        assert_eq!(decoded, proof);
        decoded.verify_fraud(gamma).unwrap();

        // Out-of-order pair in a zero-sum 1,024-account batch produces an InternalNodeViolation.
        let mut ooo_deltas: Vec<AccountNetDelta> = (0..1_024u32)
            .map(|i| AccountNetDelta {
                account_id: i + 1,
                net_delta: if i % 2 == 0 { 10 } else { -10 },
            })
            .collect();
        ooo_deltas.swap(500, 501);
        let ooo_hdr = make_header(&ooo_deltas, 1_024);
        let ooo_gamma = derive_shard_rlc_gamma(&ooo_hdr);
        let ooo_proof =
            ShardDeltaFraudProof::build_compact_merkle_fraud_proof(ooo_hdr, &ooo_deltas).unwrap();
        let ooo_wire = ooo_proof.try_to_compact_fraud_bytes().unwrap();
        assert!(ooo_wire.len() < 2_048);
        ShardDeltaFraudProof::from_compact_fraud_bytes(&ooo_wire)
            .unwrap()
            .verify_fraud(ooo_gamma)
            .unwrap();

        // Zero-delta leaf in a zero-sum batch produces a LeafViolation.
        let zero_deltas = vec![
            AccountNetDelta {
                account_id: 1,
                net_delta: 0,
            },
            AccountNetDelta {
                account_id: 2,
                net_delta: -5,
            },
            AccountNetDelta {
                account_id: 3,
                net_delta: 5,
            },
        ];
        let zero_hdr = make_header(&zero_deltas, 3);
        let zero_gamma = derive_shard_rlc_gamma(&zero_hdr);
        let zero_proof =
            ShardDeltaFraudProof::build_compact_merkle_fraud_proof(zero_hdr, &zero_deltas).unwrap();
        let zero_wire = zero_proof.try_to_compact_fraud_bytes().unwrap();
        ShardDeltaFraudProof::from_compact_fraud_bytes(&zero_wire)
            .unwrap()
            .verify_fraud(zero_gamma)
            .unwrap();
    }

    #[test]
    fn test_l01_sdfm_reserved_bytes_canonical_sum_and_oversized_auto_upgrade() {
        let mut deltas: Vec<AccountNetDelta> = (0..1_024u32)
            .map(|i| AccountNetDelta {
                account_id: i + 1,
                net_delta: if i % 2 == 0 { 10 } else { -10 },
            })
            .collect();
        deltas[1_023].net_delta += 555;
        let hdr = make_header(&deltas, 1_024);
        let gamma = derive_shard_rlc_gamma(&hdr);
        let proof = ShardDeltaFraudProof::build_compact_merkle_fraud_proof(hdr, &deltas).unwrap();
        let wire = proof.try_to_compact_fraud_bytes().unwrap();

        // 1. Non-zero reserved field bytes[4..8] in SDFM MUST be rejected at decode time.
        let mut malleable_reserved = wire.clone();
        malleable_reserved[4] = 1;
        assert!(ShardDeltaFraudProof::from_compact_fraud_bytes(&malleable_reserved).is_err());

        // 2. Non-canonical claimed_supply_sum_mod_p (>= PRIME_P) MUST be rejected at decode & verify.
        let mut non_canon_wire = wire.clone();
        non_canon_wire[8..24].copy_from_slice(&PRIME_P.to_le_bytes());
        assert!(ShardDeltaFraudProof::from_compact_fraud_bytes(&non_canon_wire).is_err());
        let mut non_canon_struct = proof.clone();
        non_canon_struct.claimed_supply_sum_mod_p = PRIME_P;
        assert!(non_canon_struct.try_to_compact_fraud_bytes().is_err());
        assert!(non_canon_struct.verify_fraud(gamma).is_err());

        // 3. Malleated canonical claimed_supply_sum_mod_p != actual root sum MUST fail verify_fraud!
        let mut wrong_sum = proof.clone();
        wrong_sum.claimed_supply_sum_mod_p = 999;
        assert!(wrong_sum.verify_fraud(gamma).is_err());

        // 4. SDFP with malleated claimed_supply_sum_mod_p MUST fail verify_fraud!
        let small_bad = vec![
            AccountNetDelta {
                account_id: 1,
                net_delta: -100,
            },
            AccountNetDelta {
                account_id: 2,
                net_delta: 200,
            },
        ];
        let small_hdr = make_header(&small_bad, 2);
        let small_gamma = derive_shard_rlc_gamma(&small_hdr);
        let malleated_sdfp = ShardDeltaFraudProof {
            bad_header: small_hdr,
            claimed_supply_sum_mod_p: 101, // actual sum mod P is 100
            sample_deltas: small_bad,
            merkle_sum_proof: None,
        };
        assert!(malleated_sdfp.verify_fraud(small_gamma).is_err());

        // 5. Oversized SDFP passed to to_compact_fraud_bytes() auto-upgrades to canonical < 2 KB SDFM.
        let oversized_sdfp = ShardDeltaFraudProof {
            bad_header: hdr,
            claimed_supply_sum_mod_p: 555,
            sample_deltas: deltas,
            merkle_sum_proof: None,
        };
        assert!(oversized_sdfp.try_to_compact_fraud_bytes().is_err());
        let upgraded = oversized_sdfp.to_compact_fraud_bytes();
        assert!(!upgraded.is_empty() && upgraded.len() < 2_048);
        assert_eq!(&upgraded[0..4], b"SDFM");
        ShardDeltaFraudProof::from_compact_fraud_bytes(&upgraded)
            .unwrap()
            .verify_fraud(gamma)
            .unwrap();
    }
}
