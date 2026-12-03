#![forbid(unsafe_code)]
//! Vernam v6.0 Hyperscale Core: Dual-Axis 2D Reed-Solomon Data Availability Sampling
//! (`TwoDimRsDas`), 3-Level Fractal Supply-Conservation Sum-Tree (`4,096 -> 64 -> 8 -> 1`),
//! Per-Shard Gross `Delta_out` Supply Turnstile, `TeleportNullifierBitmap`,
//! `GlobalCheckpointRoot`-Anchored Liveness-GlassBreak Verifier, and Audited 1 Gbps VPS
//! NIC Budget Calculator (`HyperscaleNicBudget`).
//!
//! Cryptographic & Security Invariants:
//! - Zero external crates (`std` + workspace-local `vernam-primitives` only).
//! - `#![forbid(unsafe_code)]`: strictly zero unsafe blocks.
//! - 100% pure RAW 256-bit WOTS+ & SHA3-256 + `F_(2^127 - 1)` field math (zero STARKs,
//!   zero elliptic curves, zero KZG pairings, zero lattices).
//! - All arithmetic checked (overflow-safe), all wire decoders strictly bounded,
//!   and all digest/tag comparisons executed in constant time.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use vernam_primitives::field::{
    PRIME_P, PublicField, add_mod, ct_eq_u128, inv_mod, is_canonical, mul_mod, sub_mod,
};
use vernam_primitives::supply::{VERN_PER_VRNM, max_cumulative_supply_at_epoch};

use crate::ct_hardening::ct_eq_bytes;
use crate::keccak::{Sha3_256, Shake256Xof, ct_eq_32};

// ============================================================================
// Protocol Constants (Blueprint v3)
// ============================================================================

/// Systematic 2D-RS dimension `r = 16` (data square is `16 x 16`).
pub const DAS_R: usize = 16;

/// Extended 2D-RS dimension `2r = 32` (extended square is `32 x 32 = 1,024` cells).
pub const DAS_2R: usize = 32;

/// Canonical `F_(2^127 - 1)` field elements per cell (`64 * 16 B = 1,024 B` wire).
pub const DAS_CELL_ELEMS: usize = 64;

/// Number of sub-cell symbol pairs per cell (`64 / 2 = 32`, Merkle depth `5`).
pub const DAS_CELL_PAIRS: usize = 32;

/// Merkle depth inside a cell (`log2(32) = 5`).
pub const DAS_CELL_PAIR_DEPTH: usize = 5;

/// Merkle depth along a single row or column (`log2(32) = 5`).
pub const DAS_ROW_COL_DEPTH: usize = 5;

/// Merkle depth for right-half parity cells (`log2(16) = 4`).
pub const DAS_HALF_DEPTH: usize = 4;

/// Merkle depth over all `64` axis roots (`32` row roots + `32` col roots; `log2(64) = 6`).
pub const DAS_AXIS_DEPTH: usize = 6;

/// Merkle depth over matrices in a wave (`log2(32) = 5`, covering up to `32` matrices/wave).
pub const DAS_MATRICES_DEPTH: usize = 5;

/// Maximum matrices per wave (`2^5 = 32`, covering V3-D's `25` matrices/wave).
pub const MAX_MATRICES_PER_WAVE: usize = 1 << DAS_MATRICES_DEPTH;

/// Number of cells in an orthogonal 2D stripe (`32 + 32 - 1 = 63` distinct cells).
pub const ORTHOGONAL_STRIPE_CELLS: usize = DAS_2R + DAS_2R - 1;

/// Raw payload bytes carried per `16 x 16` systematic matrix (`16 * 16 * 64 * 15 = 245,760 B`).
pub const DAS_MATRIX_RAW_BYTES: usize = DAS_R * DAS_R * DAS_CELL_ELEMS * 15;

/// Exact wire size of [`DasCellSample`]:
/// `meta (16 B) + symbols (1,024 B) + row_path (160 B) + row_axis (192 B)
/// + col_path (160 B) + col_axis (192 B) + wave_path (160 B) = 1,904 B`.
pub const DAS_CELL_SAMPLE_WIRE_BYTES: usize = 1_904;

/// Hard upper bound for any universal fraud certificate wire payload (`16 KiB`).
pub const MAX_UNIVERSAL_FRAUD_CERT_BYTES: usize = 16_384;

/// Domain tag for `DaCodingFraudProof` (Blueprint v3 section 2.2).
pub const DOMAIN_TAG_DA_CODING_FRAUD: u64 = 26;

/// Domain tag for `AxisMismatchFraudProof` (Blueprint v3 section 2.2).
pub const DOMAIN_TAG_DA_AXIS_MISMATCH_FRAUD: u64 = 28;

/// Domain tag for `NonCanonicalSymbolFraudProof` (Blueprint v3 section 2.2).
pub const DOMAIN_TAG_DA_NON_CANONICAL_FRAUD: u64 = 29;

/// Total shards in the 3-level Fractal Sum-Tree (`S = 4,096`).
pub const HYPERSCALE_SHARDS: usize = 4_096;

/// Level-1 buckets in the 3-level Fractal Sum-Tree (`B = 64`, `64` shards per bucket).
pub const HYPERSCALE_BUCKETS: usize = 64;

/// Shards per Level-1 bucket (`4,096 / 64 = 64`).
pub const SHARDS_PER_BUCKET: usize = HYPERSCALE_SHARDS / HYPERSCALE_BUCKETS;

/// Level-2 regions in the 3-level Fractal Sum-Tree (`R = 8`, `8` buckets per region).
pub const HYPERSCALE_REGIONS: usize = 8;

/// Buckets per Level-2 region (`64 / 8 = 8`).
pub const BUCKETS_PER_REGION: usize = HYPERSCALE_BUCKETS / HYPERSCALE_REGIONS;

/// Rotation epoch duration in seconds (`15 min = 900 s`, `16` cohorts = `4 hours` full turnover).
pub const ROTATION_EPOCH_SECS: u64 = 900;

/// Mandatory maturity delay before cross-shard teleport minting (`T_maturity = 64 s`).
pub const T_MATURITY_SECS: u64 = 64;

/// Maximum teleport claim TTL (`512 s < RECLAIM_DEADLINE_SECS`).
pub const MAX_TELEPORT_TTL_SECS: u64 = 512;

/// Reclaim/refund deadline strictly disjoint from claim TTL (`768 s`).
pub const RECLAIM_DEADLINE_SECS: u64 = 768;

/// Nullifier bitmap retention horizon (`1,024 s`, paused on GlassBreak).
pub const BITMAP_RETENTION_SECS: u64 = 1_024;

/// Hard upper bound on active `(src_shard_id, src_checkpoint_seq)` entries in `spent_nullifiers`
/// (`2^19 = 524,288 << 2^21`, covering all `4,096` shards across the `1,024 s` retention window
/// while preventing OOM and Merkle depth exhaustion, H-05).
pub const MAX_ACTIVE_SPENT_BITMAP_ENTRIES: usize = 1 << 19;

/// Minimum gross turnstile floor (`100 VRNM`, capped by `L_s / 10`).
pub const TURNSTILE_FLOOR_VERN: u128 = 100u128 * (VERN_PER_VRNM as u128);

/// Per-account sub-cap per checkpoint in basis points (`20% = 2,000 bps`).
pub const TURNSTILE_PER_ACCOUNT_SUBCAP_BPS: u128 = 2_000;

/// Basis-point denominator (`10,000 bps = 100%`).
pub const HYPERSCALE_BPS_DENOM: u128 = 10_000;

/// Maximum permitted bits in a [`TeleportNullifierBitmap`] (`200 KiB = 1,638,400` bits).
pub const MAX_TELEPORT_BITMAP_BITS: usize = 200 * 1024 * 8;

/// Commodity 1 Gbps VPS combined bidirectional ceiling (`600 Mbps`).
pub const COMMODITY_VPS_COMBINED_CEILING_BPS: u64 = 600_000_000;

/// Standard non-downgradable quorum numerator (`alpha = 0.70`, `q = floor(0.70 * m) + 1`).
pub const QUORUM_ALPHA_PCT: usize = 70;

/// Domain-separated Merkle prefixes (Blueprint v3 section 2.1).
const DAS_PAIR_DOMAIN: &[u8] = b"VRNM_DAS_PAIR_V2";
const DAS_NODE_DOMAIN: &[u8] = b"VRNM_DAS_NODE_V2";
const DAS_CUSTODY_DOMAIN: &[u8] = b"VRNM_DAS_CUSTODY_PIN_V3";
const DAS_SAMPLE_DOMAIN: &[u8] = b"VRNM_DAS_SAMPLE_V3";
const FRACTAL_LEAF_DOMAIN: &[u8] = b"VRNM_FRACTAL_SHARD_V3";
const FRACTAL_BUCKET_DOMAIN: &[u8] = b"VRNM_FRACTAL_BUCKET_V3";
const FRACTAL_REGION_DOMAIN: &[u8] = b"VRNM_FRACTAL_REGION_V3";
const FRACTAL_GLOBAL_DOMAIN: &[u8] = b"VRNM_FRACTAL_GLOBAL_V3";
const GLASS_BREAK_RECONST_DOMAIN: &[u8] = b"VRNM_LIVENESS_GLASSBREAK_V3";
const SHARD_STATE_ROOT_DOMAIN: &[u8] = b"VRNM_SHARD_STATE_ROOT_V3";
const SHARD_TELEPORT_STATE_DOMAIN: &[u8] = b"VRNM_SHARD_TELEPORT_STATE_V4";
const INBOUND_SUM_LEAF_DOMAIN: &[u8] = b"VRNM_INBOUND_SUM_LEAF_V4";
const INBOUND_SUM_NODE_DOMAIN: &[u8] = b"VRNM_INBOUND_SUM_NODE_V4";
const INBOUND_SUM_ROOT_DOMAIN: &[u8] = b"VRNM_INBOUND_SUM_ROOT_V4";
const INBOUND_SUM_EMPTY_DOMAIN: &[u8] = b"VRNM_INBOUND_SUM_EMPTY_V4";
const TELEPORT_OUTBOX_LEAF_DOMAIN: &[u8] = b"VRNM_TELEPORT_OUTBOX_LEAF_V3";
const TELEPORT_OUTBOX_ROOT_DOMAIN: &[u8] = b"VRNM_TELEPORT_OUTBOX_ROOT_V3";
const TELEPORT_NULLIFIER_DOMAIN: &[u8] = b"VRNM_TELEPORT_NULLIFIER_V3";
const BITMAP_WORD_LEAF_DOMAIN: &[u8] = b"VRNM_BITMAP_WORD_LEAF_V3";
const BITMAP_WORDS_ROOT_DOMAIN: &[u8] = b"VRNM_BITMAP_WORDS_ROOT_V3";
const SPENT_MAP_ENTRY_DOMAIN: &[u8] = b"VRNM_SPENT_MAP_ENTRY_V3";
const SPENT_MAP_ROOT_DOMAIN: &[u8] = b"VRNM_SPENT_MAP_ROOT_V3";

/// Maximum supported Merkle depth for teleport outbox / bitmap / spent-map proofs (`2^21 > MAX_TELEPORT_BITMAP_BITS`).
pub const MAX_TELEPORT_MERKLE_DEPTH: usize = 21;

// ============================================================================
// Errors
// ============================================================================

/// Errors produced by `hyperscale_das` operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HyperscaleDasError {
    InvalidDimension(&'static str),
    NonCanonicalSymbol {
        row: usize,
        col: usize,
        elem_idx: usize,
    },
    InvalidCoordinate {
        matrix_idx: u8,
        row: u8,
        col: u8,
    },
    MerkleProofMismatch(&'static str),
    AxisRootMismatch,
    CodingParityMismatch {
        axis: DaAxis,
        parity_idx: usize,
        elem_idx: usize,
    },
    InsufficientCellsForReconstruction {
        recovered: usize,
        required: usize,
    },
    InvalidFraudProof(&'static str),
    WireLengthMismatch {
        expected: usize,
        actual: usize,
    },
    WirePayloadTooLarge {
        max: usize,
        actual: usize,
    },
    InvalidStripeCustody(&'static str),
    InvalidSampleSet(&'static str),
    ShardOutOfRange(u16),
    ArithmeticOverflow(&'static str),
    LocalConservationViolation {
        shard_id: u16,
    },
    GlobalConservationViolation(&'static str),
    SupplyCapExceeded {
        minted: u128,
        cap: u128,
    },
    TurnstileCapExceeded {
        delta_out: u128,
        cap: u128,
    },
    AccountSubCapExceeded {
        account_out: u128,
        sub_cap: u128,
    },
    NonMonotonicCounter(&'static str),
    NonContiguousCheckpoint {
        expected: u64,
        actual: u64,
    },
    ShardFrozen(u16),
    TeleportNotMatured {
        now: u64,
        matures_at: u64,
    },
    TeleportExpired {
        now: u64,
        expired_at: u64,
    },
    RefundWindowNotOpen {
        now: u64,
        opens_at: u64,
    },
    BitmapRetentionExpired {
        now: u64,
        retention_end: u64,
    },
    TeleportNullifierReplayed(u64),
    ScopedTeleportNullifierReplayed {
        src_shard_id: u16,
        src_checkpoint_seq: u64,
        outbox_index: u64,
    },
    BitmapIndexOutOfRange {
        index: u64,
        capacity: usize,
    },
    InvalidGlassBreakProof(&'static str),
    StaleCheckpoint {
        required_min_seq: u64,
        required_min_ts: u64,
        actual_seq: u64,
        actual_ts: u64,
    },
    SelfTeleportForbidden(u16),
    WrongDestinationShard {
        expected: u16,
        actual: u16,
    },
    InvalidOutboxProof(&'static str),
    InvalidNonClaimProof(&'static str),
    RefundExceedsOutboundSupply {
        projected_refunded: u128,
        cum_out: u128,
    },
    TurnstileAccountingMismatch {
        field: &'static str,
        expected: u128,
        claimed: u128,
    },
}

impl fmt::Display for HyperscaleDasError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for HyperscaleDasError {}

// ============================================================================
// Strictly Separated Typed Protocol Clocks (Blueprint v3 section 3.1)
// ============================================================================

/// Intra-shard BFT finality height (`0.5 s` at `m = 384` or `1.0 s` at `m = 768`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WaveHeight(pub u64);

/// 3-level Fractal Sum-Tree checkpoint sequence (`16 s` for V3-A, `32 s` for V3-B/D).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckpointSeq(pub u64);

/// 16-cohort staggered rolling rotation epoch (`900 s = 15 min` per cohort).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RotationEpoch(pub u64);

impl RotationEpoch {
    /// Deterministically derive the canonical `RotationEpoch` from an L1 consensus timestamp.
    #[inline]
    pub const fn from_timestamp_secs(timestamp_secs: u64) -> Self {
        Self(timestamp_secs / ROTATION_EPOCH_SECS)
    }
}

/// Convenience helper deriving the canonical `RotationEpoch` from an L1 consensus timestamp.
#[inline]
pub const fn rotation_epoch_for_timestamp(timestamp_secs: u64) -> RotationEpoch {
    RotationEpoch::from_timestamp_secs(timestamp_secs)
}

/// Monetary emission schedule epoch (`600 s = 10 min`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EmissionEpoch(pub u64);

/// Mandatory external execution watchtower maturity window (`>= 64 s`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MaturityWindow {
    pub ckpt_interval_secs: u64,
    pub maturity_secs: u64,
}

impl MaturityWindow {
    /// Construct a validated [`MaturityWindow`] enforcing `maturity_secs >= T_MATURITY_SECS`.
    pub const fn new(
        ckpt_interval_secs: u64,
        maturity_secs: u64,
    ) -> Result<Self, HyperscaleDasError> {
        if ckpt_interval_secs == 0 || maturity_secs < T_MATURITY_SECS {
            return Err(HyperscaleDasError::InvalidDimension(
                "ckpt_interval_secs must be > 0 and maturity_secs >= 64 s",
            ));
        }
        Ok(Self {
            ckpt_interval_secs,
            maturity_secs,
        })
    }

    /// Number of full checkpoints required to cover `maturity_secs`.
    pub const fn required_checkpoints(&self) -> u64 {
        self.maturity_secs.div_ceil(self.ckpt_interval_secs)
    }
}

// ============================================================================
// 1. Dual-Axis 2D-RS-DAS Over GF(2^127 - 1)
// ============================================================================

/// Identifies either a row or column axis inside a `32 x 32` extended DA square.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DaAxis {
    Row(u8),
    Col(u8),
}

impl DaAxis {
    /// Axis index inside the `64`-leaf `da_root` Merkle tree:
    /// `0..32` for row roots, `32..64` for column roots.
    #[inline]
    pub const fn axis_tree_index(self) -> Result<usize, HyperscaleDasError> {
        match self {
            Self::Row(r) if (r as usize) < DAS_2R => Ok(r as usize),
            Self::Col(c) if (c as usize) < DAS_2R => Ok(DAS_2R + c as usize),
            _ => Err(HyperscaleDasError::InvalidDimension(
                "DA axis index out of range (must be < 32)",
            )),
        }
    }
}

/// Domain-separated SHA3-256 hash of a sub-cell symbol pair (`0x00` leaf prefix).
///
/// Takes raw 16-byte little-endian symbol encodings so that non-canonical symbols
/// (`>= PRIME_P`) committed by a malicious proposer can be hashed identically during
/// [`NonCanonicalSymbolFraudProof`] verification.
pub fn hash_das_pair_raw(pair_idx: u8, s_even_le: &[u8; 16], s_odd_le: &[u8; 16]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DAS_PAIR_DOMAIN);
    h.update(&[0x00u8]);
    h.update(&[pair_idx]);
    h.update(s_even_le);
    h.update(s_odd_le);
    h.finalize()
}

/// Domain-separated SHA3-256 hash of a canonical [`PublicField`] sub-cell pair.
#[inline]
pub fn hash_das_pair(pair_idx: u8, s_even: PublicField, s_odd: PublicField) -> [u8; 32] {
    hash_das_pair_raw(
        pair_idx,
        &s_even.as_u128().to_le_bytes(),
        &s_odd.as_u128().to_le_bytes(),
    )
}

/// Domain-separated SHA3-256 internal Merkle node hash (`0x01` internal prefix).
#[inline]
pub fn hash_das_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DAS_NODE_DOMAIN);
    h.update(&[0x01u8]);
    h.update(left);
    h.update(right);
    h.finalize()
}

/// Compute a Merkle root over a power-of-two slice of 32-byte leaves using [`hash_das_node`].
fn merkle_root_das(leaves: &[[u8; 32]]) -> Result<[u8; 32], HyperscaleDasError> {
    if leaves.is_empty() || !leaves.len().is_power_of_two() {
        return Err(HyperscaleDasError::InvalidDimension(
            "Merkle leaf count must be a non-zero power of two",
        ));
    }
    let mut level: Vec<[u8; 32]> = leaves.to_vec();
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            next.push(hash_das_node(&pair[0], &pair[1]));
        }
        level = next;
    }
    Ok(level[0])
}

/// Compute a Merkle inclusion path of fixed depth `D` for `index` inside `leaves` (`len == 1 << D`).
fn merkle_path_das<const D: usize>(
    leaves: &[[u8; 32]],
    mut index: usize,
) -> Result<[[u8; 32]; D], HyperscaleDasError> {
    let expected_len = 1usize << D;
    if leaves.len() != expected_len || index >= expected_len {
        return Err(HyperscaleDasError::InvalidDimension(
            "Merkle path leaves or index mismatch",
        ));
    }
    let mut path = [[0u8; 32]; D];
    let mut level: Vec<[u8; 32]> = leaves.to_vec();
    for slot in &mut path {
        let sibling = index ^ 1;
        *slot = level[sibling];
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            next.push(hash_das_node(&pair[0], &pair[1]));
        }
        level = next;
        index >>= 1;
    }
    Ok(path)
}

/// Fold a leaf upward through a fixed-depth Merkle path using [`hash_das_node`].
#[inline]
fn fold_merkle_path<const D: usize>(
    leaf: [u8; 32],
    mut index: usize,
    path: &[[u8; 32]; D],
) -> [u8; 32] {
    let mut cur = leaf;
    for sibling in path {
        cur = if (index & 1) == 0 {
            hash_das_node(&cur, sibling)
        } else {
            hash_das_node(sibling, &cur)
        };
        index >>= 1;
    }
    cur
}

/// Compute the 32 pair leaves and depth-5 `cell_root` for a canonical cell.
pub fn compute_cell_pair_leaves(cell: &[PublicField; DAS_CELL_ELEMS]) -> [[u8; 32]; DAS_CELL_PAIRS] {
    let mut leaves = [[0u8; 32]; DAS_CELL_PAIRS];
    for (u, slot) in leaves.iter_mut().enumerate() {
        *slot = hash_das_pair(u as u8, cell[2 * u], cell[2 * u + 1]);
    }
    leaves
}

/// Compute the depth-5 `cell_root` for a canonical cell.
pub fn compute_cell_root(cell: &[PublicField; DAS_CELL_ELEMS]) -> [u8; 32] {
    let leaves = compute_cell_pair_leaves(cell);
    merkle_root_das(&leaves).expect("DAS_CELL_PAIRS is 32 (power of two)")
}

/// Compute the 32 pair leaves and depth-5 `cell_root` for raw 16-byte LE symbols.
pub fn compute_raw_cell_pair_leaves(raw_cell: &[[u8; 16]; DAS_CELL_ELEMS]) -> [[u8; 32]; DAS_CELL_PAIRS] {
    let mut leaves = [[0u8; 32]; DAS_CELL_PAIRS];
    for (u, slot) in leaves.iter_mut().enumerate() {
        *slot = hash_das_pair_raw(u as u8, &raw_cell[2 * u], &raw_cell[2 * u + 1]);
    }
    leaves
}

/// Compute the depth-5 `cell_root` for a raw cell.
pub fn compute_raw_cell_root(raw_cell: &[[u8; 16]; DAS_CELL_ELEMS]) -> [u8; 32] {
    let leaves = compute_raw_cell_pair_leaves(raw_cell);
    merkle_root_das(&leaves).expect("DAS_CELL_PAIRS is 32 (power of two)")
}

/// Compute the wave-level depth-5 `da_matrices_root` from up to `32` per-matrix `da_root`s.
pub fn compute_da_matrices_root(da_roots: &[[u8; 32]]) -> Result<[u8; 32], HyperscaleDasError> {
    if da_roots.is_empty() || da_roots.len() > MAX_MATRICES_PER_WAVE {
        return Err(HyperscaleDasError::InvalidDimension(
            "da_roots count must be in 1..=32",
        ));
    }
    let mut padded = [[0u8; 32]; MAX_MATRICES_PER_WAVE];
    padded[..da_roots.len()].copy_from_slice(da_roots);
    merkle_root_das(&padded)
}

/// Compute the depth-5 `da_matrices_path` for `matrix_idx` inside a wave's `da_roots`.
pub fn compute_da_matrices_path(
    da_roots: &[[u8; 32]],
    matrix_idx: u8,
) -> Result<[[u8; 32]; DAS_MATRICES_DEPTH], HyperscaleDasError> {
    if da_roots.is_empty()
        || da_roots.len() > MAX_MATRICES_PER_WAVE
        || (matrix_idx as usize) >= da_roots.len()
    {
        return Err(HyperscaleDasError::InvalidDimension(
            "matrix_idx out of range for wave da_roots",
        ));
    }
    let mut padded = [[0u8; 32]; MAX_MATRICES_PER_WAVE];
    padded[..da_roots.len()].copy_from_slice(da_roots);
    merkle_path_das::<DAS_MATRICES_DEPTH>(&padded, matrix_idx as usize)
}

/// Precomputed systematic Cauchy/Lagrange 2D Reed-Solomon engine over `F_(2^127 - 1)`.
///
/// Evaluation domain is `x_j = j + 1` for `j in 0..32` (`1..=16` systematic, `17..=32` parity).
/// Every row `0..32` and every column `0..32` of an encoded square is a valid degree-`< 16`
/// Reed-Solomon codeword over `F_(2^127 - 1)`.
#[derive(Debug, Clone)]
pub struct TwoDimRsDas {
    /// Precomputed systematic parity matrix `parity_weights[p][i] = L_{16 + p, i}` for
    /// `p in 0..16`, `i in 0..16`, evaluating the unique degree-`< 16` polynomial at
    /// `x = 17 + p` from systematic samples at `x = 1..=16`.
    parity_weights: [[u128; DAS_R]; DAS_R],
}

impl Default for TwoDimRsDas {
    fn default() -> Self {
        Self::new()
    }
}

impl TwoDimRsDas {
    /// Build the canonical `16 x 16 -> 32 x 32` systematic 2D-RS engine over `F_(2^127 - 1)`.
    pub fn new() -> Self {
        let mut parity_weights = [[0u128; DAS_R]; DAS_R];
        for (p, row_weights) in parity_weights.iter_mut().enumerate() {
            let target_x = (DAS_R + p + 1) as u128;
            for (i, w) in row_weights.iter_mut().enumerate() {
                let xi = (i + 1) as u128;
                let mut num = 1u128;
                let mut den = 1u128;
                for m in 0..DAS_R {
                    if m != i {
                        let xm = (m + 1) as u128;
                        num = mul_mod(num, sub_mod(target_x, xm));
                        den = mul_mod(den, sub_mod(xi, xm));
                    }
                }
                let inv_den = inv_mod(den).expect("distinct evaluation points in F_(2^127 - 1)");
                *w = mul_mod(num, inv_den);
            }
        }
        Self { parity_weights }
    }

    /// Evaluate a single parity index `parity_idx in 16..32` from `16` systematic symbols.
    #[inline]
    pub fn eval_parity_symbol(
        &self,
        sys_symbols: &[PublicField; DAS_R],
        parity_idx: usize,
    ) -> Result<PublicField, HyperscaleDasError> {
        if !(DAS_R..DAS_2R).contains(&parity_idx) {
            return Err(HyperscaleDasError::InvalidDimension(
                "parity_idx must be in 16..32",
            ));
        }
        let weights = &self.parity_weights[parity_idx - DAS_R];
        let mut acc = 0u128;
        for i in 0..DAS_R {
            acc = add_mod(acc, mul_mod(weights[i], sys_symbols[i].as_u128()));
        }
        PublicField::new(acc).map_err(|_| HyperscaleDasError::InvalidDimension("reduced field"))
    }

    /// Encode a `16 x 16` systematic data square of canonical cells into a `32 x 32`
    /// extended 2D-RS square using row-then-column systematic encoding over `F_(2^127 - 1)`.
    pub fn encode_square(
        &self,
        shard_id: u16,
        wave_height: u64,
        matrix_idx: u8,
        data_cells: &[[[PublicField; DAS_CELL_ELEMS]; DAS_R]; DAS_R],
    ) -> Result<ExtendedDaSquare, HyperscaleDasError> {
        if (matrix_idx as usize) >= MAX_MATRICES_PER_WAVE {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx,
                row: 0,
                col: 0,
            });
        }
        let mut cells = vec![vec![[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_2R]; DAS_2R];

        // 1. Copy systematic quadrant [0..16][0..16] and check canonical invariants.
        for r in 0..DAS_R {
            for c in 0..DAS_R {
                for e in 0..DAS_CELL_ELEMS {
                    let v = data_cells[r][c][e];
                    if !is_canonical(v.as_u128()) {
                        return Err(HyperscaleDasError::NonCanonicalSymbol {
                            row: r,
                            col: c,
                            elem_idx: e,
                        });
                    }
                    cells[r][c][e] = v;
                }
            }
        }

        // 2. Row-extend rows 0..16 into parity columns 16..32.
        for row in cells.iter_mut().take(DAS_R) {
            for p in 0..DAS_R {
                let w = &self.parity_weights[p];
                let mut out_cell = [PublicField::ZERO; DAS_CELL_ELEMS];
                for e in 0..DAS_CELL_ELEMS {
                    let mut acc = 0u128;
                    for i in 0..DAS_R {
                        acc = add_mod(acc, mul_mod(w[i], row[i][e].as_u128()));
                    }
                    out_cell[e] = PublicField::new(acc)
                        .expect("add_mod output is strictly < PRIME_P");
                }
                row[DAS_R + p] = out_cell;
            }
        }

        // 3. Column-extend all 32 columns into parity rows 16..32.
        for c in 0..DAS_2R {
            for p in 0..DAS_R {
                let w = &self.parity_weights[p];
                let mut out_cell = [PublicField::ZERO; DAS_CELL_ELEMS];
                for e in 0..DAS_CELL_ELEMS {
                    let mut acc = 0u128;
                    for i in 0..DAS_R {
                        acc = add_mod(acc, mul_mod(w[i], cells[i][c][e].as_u128()));
                    }
                    out_cell[e] = PublicField::new(acc)
                        .expect("add_mod output is strictly < PRIME_P");
                }
                cells[DAS_R + p][c] = out_cell;
            }
        }

        // 4. Compute dual-axis row and column Merkle commitments.
        let commitment = DaSquareCommitment::from_cells(shard_id, wave_height, matrix_idx, &cells)?;
        Ok(ExtendedDaSquare { cells, commitment })
    }

    /// Encode raw `u128` input symbols, strictly rejecting any value `>= PRIME_P`.
    pub fn encode_raw_u128_square(
        &self,
        shard_id: u16,
        wave_height: u64,
        matrix_idx: u8,
        raw_data: &[[[u128; DAS_CELL_ELEMS]; DAS_R]; DAS_R],
    ) -> Result<ExtendedDaSquare, HyperscaleDasError> {
        let mut canonical = Box::new([[[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_R]; DAS_R]);
        for r in 0..DAS_R {
            for c in 0..DAS_R {
                for e in 0..DAS_CELL_ELEMS {
                    canonical[r][c][e] = PublicField::new(raw_data[r][c][e]).map_err(|_| {
                        HyperscaleDasError::NonCanonicalSymbol {
                            row: r,
                            col: c,
                            elem_idx: e,
                        }
                    })?;
                }
            }
        }
        self.encode_square(shard_id, wave_height, matrix_idx, &canonical)
    }

    /// Verify that a full 32-cell axis (row or column) satisfies degree-`< 16` RS parity.
    pub fn verify_axis_codeword(
        &self,
        axis: DaAxis,
        line: &[[PublicField; DAS_CELL_ELEMS]; DAS_2R],
    ) -> Result<(), HyperscaleDasError> {
        for p in 0..DAS_R {
            let w = &self.parity_weights[p];
            for e in 0..DAS_CELL_ELEMS {
                let mut expected = 0u128;
                for i in 0..DAS_R {
                    expected = add_mod(expected, mul_mod(w[i], line[i][e].as_u128()));
                }
                if !ct_eq_u128(expected, line[DAS_R + p][e].as_u128()) {
                    return Err(HyperscaleDasError::CodingParityMismatch {
                        axis,
                        parity_idx: DAS_R + p,
                        elem_idx: e,
                    });
                }
            }
        }
        Ok(())
    }

    /// Reconstruct a `32 x 32` square from partial cells via iterative row/column Lagrange
    /// interpolation over `F_(2^127 - 1)`. Verifies full codeword consistency on all recovered
    /// rows and columns.
    pub fn reconstruct_square(
        &self,
        shard_id: u16,
        wave_height: u64,
        matrix_idx: u8,
        partial: &[Vec<Option<[PublicField; DAS_CELL_ELEMS]>>],
    ) -> Result<ExtendedDaSquare, HyperscaleDasError> {
        if partial.len() != DAS_2R || partial.iter().any(|r| r.len() != DAS_2R) {
            return Err(HyperscaleDasError::InvalidDimension(
                "partial square must be 32 x 32",
            ));
        }
        let mut grid: Vec<Vec<Option<[PublicField; DAS_CELL_ELEMS]>>> = partial.to_vec();

        loop {
            let mut progressed = false;

            // Attempt row-wise recovery.
            for (r, row) in grid.iter_mut().enumerate() {
                let known: Vec<usize> = (0..DAS_2R).filter(|&c| row[c].is_some()).collect();
                if known.len() >= DAS_R && known.len() < DAS_2R {
                    let recovered = interpolate_line_cells(&known[..DAS_R], |idx| {
                        row[idx].expect("known index is Some")
                    })?;
                    for c in 0..DAS_2R {
                        if let Some(existing) = row[c] {
                            if existing != recovered[c] {
                                return Err(HyperscaleDasError::CodingParityMismatch {
                                    axis: DaAxis::Row(r as u8),
                                    parity_idx: c,
                                    elem_idx: 0,
                                });
                            }
                        } else {
                            row[c] = Some(recovered[c]);
                            progressed = true;
                        }
                    }
                }
            }

            // Attempt column-wise recovery.
            for c in 0..DAS_2R {
                let known: Vec<usize> = (0..DAS_2R).filter(|&r| grid[r][c].is_some()).collect();
                if known.len() >= DAS_R && known.len() < DAS_2R {
                    let recovered = interpolate_line_cells(&known[..DAS_R], |idx| {
                        grid[idx][c].expect("known index is Some")
                    })?;
                    for (r, rec_cell) in recovered.iter().enumerate() {
                        if let Some(existing) = grid[r][c] {
                            if existing != *rec_cell {
                                return Err(HyperscaleDasError::CodingParityMismatch {
                                    axis: DaAxis::Col(c as u8),
                                    parity_idx: r,
                                    elem_idx: 0,
                                });
                            }
                        } else {
                            grid[r][c] = Some(*rec_cell);
                            progressed = true;
                        }
                    }
                }
            }

            if !progressed {
                break;
            }
        }

        let mut recovered_count = 0usize;
        let mut cells = vec![vec![[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_2R]; DAS_2R];
        for r in 0..DAS_2R {
            for c in 0..DAS_2R {
                if let Some(cell) = grid[r][c] {
                    cells[r][c] = cell;
                    recovered_count += 1;
                }
            }
        }
        if recovered_count < DAS_2R * DAS_2R {
            return Err(HyperscaleDasError::InsufficientCellsForReconstruction {
                recovered: recovered_count,
                required: DAS_2R * DAS_2R,
            });
        }

        // Verify all 32 rows and all 32 columns satisfy exact RS degree-<16 parity.
        for (r, row) in cells.iter().enumerate() {
            let line: [[PublicField; DAS_CELL_ELEMS]; DAS_2R] = row
                .as_slice()
                .try_into()
                .map_err(|_| HyperscaleDasError::InvalidDimension("row len 32"))?;
            self.verify_axis_codeword(DaAxis::Row(r as u8), &line)?;
        }
        for c in 0..DAS_2R {
            let mut col = [[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_2R];
            for r in 0..DAS_2R {
                col[r] = cells[r][c];
            }
            self.verify_axis_codeword(DaAxis::Col(c as u8), &col)?;
        }

        let commitment = DaSquareCommitment::from_cells(shard_id, wave_height, matrix_idx, &cells)?;
        Ok(ExtendedDaSquare { cells, commitment })
    }
}

/// Interpolate all 32 cells along a 1D line from `16` distinct known indices using Lagrange
/// interpolation over `F_(2^127 - 1)` at evaluation points `x_idx = idx + 1`.
fn interpolate_line_cells<F>(
    known_indices: &[usize],
    get_cell: F,
) -> Result<[[PublicField; DAS_CELL_ELEMS]; DAS_2R], HyperscaleDasError>
where
    F: Fn(usize) -> [PublicField; DAS_CELL_ELEMS],
{
    if known_indices.len() != DAS_R {
        return Err(HyperscaleDasError::InvalidDimension(
            "interpolation requires exactly 16 known indices",
        ));
    }
    let known_cells: Vec<[PublicField; DAS_CELL_ELEMS]> =
        known_indices.iter().map(|&idx| get_cell(idx)).collect();
    let xs: [u128; DAS_R] = core::array::from_fn(|i| (known_indices[i] + 1) as u128);

    // Precompute denominators d_i = prod_{m != i} (x_i - x_m)^(-1).
    let mut inv_dens = [0u128; DAS_R];
    for i in 0..DAS_R {
        let mut den = 1u128;
        for m in 0..DAS_R {
            if m != i {
                den = mul_mod(den, sub_mod(xs[i], xs[m]));
            }
        }
        inv_dens[i] = inv_mod(den).ok_or(HyperscaleDasError::InvalidDimension(
            "duplicate evaluation coordinate in interpolation",
        ))?;
    }

    let mut out = [[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_2R];
    for (target_idx, out_cell) in out.iter_mut().enumerate() {
        if let Some(pos) = known_indices.iter().position(|&k| k == target_idx) {
            *out_cell = known_cells[pos];
            continue;
        }
        let tx = (target_idx + 1) as u128;
        let mut weights = [0u128; DAS_R];
        for i in 0..DAS_R {
            let mut num = 1u128;
            for m in 0..DAS_R {
                if m != i {
                    num = mul_mod(num, sub_mod(tx, xs[m]));
                }
            }
            weights[i] = mul_mod(num, inv_dens[i]);
        }
        for e in 0..DAS_CELL_ELEMS {
            let mut acc = 0u128;
            for i in 0..DAS_R {
                acc = add_mod(acc, mul_mod(weights[i], known_cells[i][e].as_u128()));
            }
            out_cell[e] = PublicField::new(acc).expect("add_mod is canonical");
        }
    }
    Ok(out)
}

/// Dual-axis row & column Merkle commitment for one `32 x 32` extended DA square.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DaSquareCommitment {
    pub shard_id: u16,
    pub wave_height: u64,
    pub matrix_idx: u8,
    pub row_roots: [[u8; 32]; DAS_2R],
    pub col_roots: [[u8; 32]; DAS_2R],
    pub da_root: [u8; 32],
}

impl DaSquareCommitment {
    /// Build independent row & column Merkle trees and combined depth-6 `da_root`.
    pub fn from_cells(
        shard_id: u16,
        wave_height: u64,
        matrix_idx: u8,
        cells: &[Vec<[PublicField; DAS_CELL_ELEMS]>],
    ) -> Result<Self, HyperscaleDasError> {
        if cells.len() != DAS_2R || cells.iter().any(|r| r.len() != DAS_2R) {
            return Err(HyperscaleDasError::InvalidDimension(
                "cells matrix must be 32 x 32",
            ));
        }
        let mut cell_roots = [[0u8; 32]; DAS_2R * DAS_2R];
        for r in 0..DAS_2R {
            for c in 0..DAS_2R {
                cell_roots[r * DAS_2R + c] = compute_cell_root(&cells[r][c]);
            }
        }
        Self::from_cell_roots(shard_id, wave_height, matrix_idx, &cell_roots)
    }

    /// Build commitment directly from `32 x 32` precomputed `cell_root` digests.
    pub fn from_cell_roots(
        shard_id: u16,
        wave_height: u64,
        matrix_idx: u8,
        cell_roots: &[[u8; 32]; DAS_2R * DAS_2R],
    ) -> Result<Self, HyperscaleDasError> {
        let mut row_roots = [[0u8; 32]; DAS_2R];
        let mut col_roots = [[0u8; 32]; DAS_2R];

        for r in 0..DAS_2R {
            let row_slice = &cell_roots[r * DAS_2R..(r + 1) * DAS_2R];
            row_roots[r] = merkle_root_das(row_slice)?;
        }
        for c in 0..DAS_2R {
            let mut col_leaves = [[0u8; 32]; DAS_2R];
            for r in 0..DAS_2R {
                col_leaves[r] = cell_roots[r * DAS_2R + c];
            }
            col_roots[c] = merkle_root_das(&col_leaves)?;
        }

        let da_root = Self::compute_da_root(&row_roots, &col_roots)?;
        Ok(Self {
            shard_id,
            wave_height,
            matrix_idx,
            row_roots,
            col_roots,
            da_root,
        })
    }

    /// Compute the depth-6 `da_root` over `[row_roots[0..32], col_roots[0..32]]`.
    pub fn compute_da_root(
        row_roots: &[[u8; 32]; DAS_2R],
        col_roots: &[[u8; 32]; DAS_2R],
    ) -> Result<[u8; 32], HyperscaleDasError> {
        let mut axis_leaves = [[0u8; 32]; DAS_2R * 2];
        axis_leaves[..DAS_2R].copy_from_slice(row_roots);
        axis_leaves[DAS_2R..].copy_from_slice(col_roots);
        merkle_root_das(&axis_leaves)
    }

    /// Compute the depth-6 Merkle path from `axis` (`Row(i)` or `Col(j)`) to `self.da_root`.
    pub fn axis_path(&self, axis: DaAxis) -> Result<[[u8; 32]; DAS_AXIS_DEPTH], HyperscaleDasError> {
        let idx = axis.axis_tree_index()?;
        let mut axis_leaves = [[0u8; 32]; DAS_2R * 2];
        axis_leaves[..DAS_2R].copy_from_slice(&self.row_roots);
        axis_leaves[DAS_2R..].copy_from_slice(&self.col_roots);
        merkle_path_das::<DAS_AXIS_DEPTH>(&axis_leaves, idx)
    }
}

/// Complete `32 x 32` extended 2D-RS DA square with its dual-axis [`DaSquareCommitment`].
#[derive(Debug, Clone)]
pub struct ExtendedDaSquare {
    pub cells: Vec<Vec<[PublicField; DAS_CELL_ELEMS]>>,
    pub commitment: DaSquareCommitment,
}

impl ExtendedDaSquare {
    /// Extract a dual-axis authenticated [`DasCellSample`] (`1,904 B` wire) for cell `(row, col)`.
    pub fn open_cell_sample(
        &self,
        row: u8,
        col: u8,
        da_matrices_path: [[u8; 32]; DAS_MATRICES_DEPTH],
    ) -> Result<DasCellSample, HyperscaleDasError> {
        let r = row as usize;
        let c = col as usize;
        if r >= DAS_2R || c >= DAS_2R {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx: self.commitment.matrix_idx,
                row,
                col,
            });
        }
        let mut row_leaves = [[0u8; 32]; DAS_2R];
        for j in 0..DAS_2R {
            row_leaves[j] = compute_cell_root(&self.cells[r][j]);
        }
        let mut col_leaves = [[0u8; 32]; DAS_2R];
        for i in 0..DAS_2R {
            col_leaves[i] = compute_cell_root(&self.cells[i][c]);
        }
        let row_merkle_path = merkle_path_das::<DAS_ROW_COL_DEPTH>(&row_leaves, c)?;
        let col_merkle_path = merkle_path_das::<DAS_ROW_COL_DEPTH>(&col_leaves, r)?;
        let row_axis_path = self.commitment.axis_path(DaAxis::Row(row))?;
        let col_axis_path = self.commitment.axis_path(DaAxis::Col(col))?;

        Ok(DasCellSample {
            shard_id: self.commitment.shard_id,
            wave_height: self.commitment.wave_height,
            matrix_idx: self.commitment.matrix_idx,
            row,
            col,
            symbols: self.cells[r][c],
            row_merkle_path,
            row_axis_path,
            col_merkle_path,
            col_axis_path,
            da_matrices_path,
        })
    }

    /// Open all `63` cells belonging to an orthogonal stripe `(pinned_row, pinned_col)`.
    pub fn open_orthogonal_stripe(
        &self,
        pinned_row: u8,
        pinned_col: u8,
        da_matrices_path: [[u8; 32]; DAS_MATRICES_DEPTH],
    ) -> Result<Vec<DasCellSample>, HyperscaleDasError> {
        if (pinned_row as usize) >= DAS_2R || (pinned_col as usize) >= DAS_2R {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx: self.commitment.matrix_idx,
                row: pinned_row,
                col: pinned_col,
            });
        }
        let mut out = Vec::with_capacity(ORTHOGONAL_STRIPE_CELLS);
        for c in 0..DAS_2R as u8 {
            out.push(self.open_cell_sample(pinned_row, c, da_matrices_path)?);
        }
        for r in 0..DAS_2R as u8 {
            if r != pinned_row {
                out.push(self.open_cell_sample(r, pinned_col, da_matrices_path)?);
            }
        }
        Ok(out)
    }
}

/// Mandatory dual-axis `1,904`-byte DAS cell sample (Blueprint v3 section 2.4).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DasCellSample {
    pub shard_id: u16,
    pub wave_height: u64,
    pub matrix_idx: u8,
    pub row: u8,
    pub col: u8,
    pub symbols: [PublicField; DAS_CELL_ELEMS],
    pub row_merkle_path: [[u8; 32]; DAS_ROW_COL_DEPTH],
    pub row_axis_path: [[u8; 32]; DAS_AXIS_DEPTH],
    pub col_merkle_path: [[u8; 32]; DAS_ROW_COL_DEPTH],
    pub col_axis_path: [[u8; 32]; DAS_AXIS_DEPTH],
    pub da_matrices_path: [[u8; 32]; DAS_MATRICES_DEPTH],
}

impl DasCellSample {
    /// Verify dual-axis row & column Merkle inclusion against `wave_header.da_matrices_root`
    /// using constant-time digest equality checks.
    pub fn verify_against_wave_root(
        &self,
        expected_da_matrices_root: &[u8; 32],
    ) -> Result<(), HyperscaleDasError> {
        if (self.shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(self.shard_id));
        }
        if (self.matrix_idx as usize) >= MAX_MATRICES_PER_WAVE
            || (self.row as usize) >= DAS_2R
            || (self.col as usize) >= DAS_2R
        {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx: self.matrix_idx,
                row: self.row,
                col: self.col,
            });
        }
        for (e, s) in self.symbols.iter().enumerate() {
            if !is_canonical(s.as_u128()) {
                return Err(HyperscaleDasError::NonCanonicalSymbol {
                    row: self.row as usize,
                    col: self.col as usize,
                    elem_idx: e,
                });
            }
        }

        let cell_root = compute_cell_root(&self.symbols);

        // Row branch: cell_root -> row_root[row] -> da_root.
        let row_root = fold_merkle_path(cell_root, self.col as usize, &self.row_merkle_path);
        let da_root_row = fold_merkle_path(row_root, self.row as usize, &self.row_axis_path);

        // Column branch: cell_root -> col_root[col] -> da_root.
        let col_root = fold_merkle_path(cell_root, self.row as usize, &self.col_merkle_path);
        let da_root_col =
            fold_merkle_path(col_root, DAS_2R + self.col as usize, &self.col_axis_path);

        if !ct_eq_32(&da_root_row, &da_root_col) {
            return Err(HyperscaleDasError::AxisRootMismatch);
        }

        let wave_root = fold_merkle_path(
            da_root_row,
            self.matrix_idx as usize,
            &self.da_matrices_path,
        );
        if !ct_eq_32(&wave_root, expected_da_matrices_root) {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "DasCellSample wave da_matrices_root mismatch",
            ));
        }
        Ok(())
    }

    /// Exact `1,904`-byte canonical little-endian wire serialization.
    pub fn to_wire_bytes(&self) -> [u8; DAS_CELL_SAMPLE_WIRE_BYTES] {
        let mut out = [0u8; DAS_CELL_SAMPLE_WIRE_BYTES];
        let mut off = 0usize;
        // 16-byte metadata header: shard_id(2) + wave_height(8) + matrix_idx(1) + row(1) + col(1) + reserved(3)
        out[off..off + 2].copy_from_slice(&self.shard_id.to_le_bytes());
        off += 2;
        out[off..off + 8].copy_from_slice(&self.wave_height.to_le_bytes());
        off += 8;
        out[off] = self.matrix_idx;
        out[off + 1] = self.row;
        out[off + 2] = self.col;
        // out[off + 3..off + 6] remain 0 (reserved)
        off += 6;

        // 1,024-byte symbols payload
        for s in &self.symbols {
            out[off..off + 16].copy_from_slice(&s.as_u128().to_le_bytes());
            off += 16;
        }
        for node in &self.row_merkle_path {
            out[off..off + 32].copy_from_slice(node);
            off += 32;
        }
        for node in &self.row_axis_path {
            out[off..off + 32].copy_from_slice(node);
            off += 32;
        }
        for node in &self.col_merkle_path {
            out[off..off + 32].copy_from_slice(node);
            off += 32;
        }
        for node in &self.col_axis_path {
            out[off..off + 32].copy_from_slice(node);
            off += 32;
        }
        for node in &self.da_matrices_path {
            out[off..off + 32].copy_from_slice(node);
            off += 32;
        }
        debug_assert_eq!(off, DAS_CELL_SAMPLE_WIRE_BYTES);
        out
    }

    /// Strictly bounded `1,904`-byte wire decoder rejecting non-canonical symbols or bad coordinates.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, HyperscaleDasError> {
        if bytes.len() != DAS_CELL_SAMPLE_WIRE_BYTES {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: DAS_CELL_SAMPLE_WIRE_BYTES,
                actual: bytes.len(),
            });
        }
        let shard_id = u16::from_le_bytes([bytes[0], bytes[1]]);
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        let wave_height = u64::from_le_bytes(bytes[2..10].try_into().expect("8 bytes"));
        let matrix_idx = bytes[10];
        let row = bytes[11];
        let col = bytes[12];
        if bytes[13] != 0 || bytes[14] != 0 || bytes[15] != 0 {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "non-zero reserved bytes in DasCellSample",
            ));
        }
        if (matrix_idx as usize) >= MAX_MATRICES_PER_WAVE
            || (row as usize) >= DAS_2R
            || (col as usize) >= DAS_2R
        {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx,
                row,
                col,
            });
        }

        let mut off = 16usize;
        let mut symbols = [PublicField::ZERO; DAS_CELL_ELEMS];
        for (e, slot) in symbols.iter_mut().enumerate() {
            let raw = u128::from_le_bytes(bytes[off..off + 16].try_into().expect("16 bytes"));
            *slot = PublicField::new(raw).map_err(|_| HyperscaleDasError::NonCanonicalSymbol {
                row: row as usize,
                col: col as usize,
                elem_idx: e,
            })?;
            off += 16;
        }

        let row_merkle_path = read_hash_array::<DAS_ROW_COL_DEPTH>(bytes, &mut off);
        let row_axis_path = read_hash_array::<DAS_AXIS_DEPTH>(bytes, &mut off);
        let col_merkle_path = read_hash_array::<DAS_ROW_COL_DEPTH>(bytes, &mut off);
        let col_axis_path = read_hash_array::<DAS_AXIS_DEPTH>(bytes, &mut off);
        let da_matrices_path = read_hash_array::<DAS_MATRICES_DEPTH>(bytes, &mut off);
        debug_assert_eq!(off, DAS_CELL_SAMPLE_WIRE_BYTES);

        Ok(Self {
            shard_id,
            wave_height,
            matrix_idx,
            row,
            col,
            symbols,
            row_merkle_path,
            row_axis_path,
            col_merkle_path,
            col_axis_path,
            da_matrices_path,
        })
    }
}

#[inline]
fn read_hash_array<const N: usize>(bytes: &[u8], off: &mut usize) -> [[u8; 32]; N] {
    let mut arr = [[0u8; 32]; N];
    for slot in &mut arr {
        slot.copy_from_slice(&bytes[*off..*off + 32]);
        *off += 32;
    }
    arr
}

// ============================================================================
// 2D Orthogonal Stripe Custody & Random DAS Sampler
// ============================================================================

/// External DA custodian's pinned `(row, col)` stripe assignment for an entire `RotationEpoch`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StripeCustodyAssignment {
    pub rotation_epoch: RotationEpoch,
    pub shard_id: u16,
    pub custodian_id: [u8; 32],
    pub pinned_row: u8,
    pub pinned_col: u8,
}

impl StripeCustodyAssignment {
    /// Deterministically pin `(r_c, k_c) in [0, 32) x [0, 32)` for an entire `RotationEpoch`.
    /// Never re-drawn per wave (preserves the 10-year `4,096 x 350,400` union bound).
    pub fn derive_pinned(
        beacon_seed: &[u8; 32],
        rotation_epoch: RotationEpoch,
        shard_id: u16,
        custodian_id: &[u8; 32],
    ) -> Result<Self, HyperscaleDasError> {
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        let mut h = Sha3_256::new();
        h.update(DAS_CUSTODY_DOMAIN);
        h.update(beacon_seed);
        h.update(&rotation_epoch.0.to_le_bytes());
        h.update(&shard_id.to_le_bytes());
        h.update(custodian_id);
        let digest = h.finalize();
        // 32 is a power of two, so `& 0x1F` has zero modulo bias.
        let pinned_row = digest[0] & 0x1F;
        let pinned_col = digest[1] & 0x1F;
        Ok(Self {
            rotation_epoch,
            shard_id,
            custodian_id: *custodian_id,
            pinned_row,
            pinned_col,
        })
    }

    /// Verify all `63` orthogonal stripe samples against `expected_da_matrices_root` AND
    /// verify full degree-`< 16` RS parity along both `pinned_row` and `pinned_col`.
    pub fn verify_orthogonal_stripe(
        &self,
        rs: &TwoDimRsDas,
        samples: &[DasCellSample],
        expected_da_matrices_root: &[u8; 32],
        expected_wave_height: u64,
        expected_matrix_idx: u8,
    ) -> Result<(), HyperscaleDasError> {
        if samples.len() != ORTHOGONAL_STRIPE_CELLS {
            return Err(HyperscaleDasError::InvalidStripeCustody(
                "orthogonal stripe must contain exactly 63 distinct cells",
            ));
        }
        let mut row_cells: [Option<[PublicField; DAS_CELL_ELEMS]>; DAS_2R] = [None; DAS_2R];
        let mut col_cells: [Option<[PublicField; DAS_CELL_ELEMS]>; DAS_2R] = [None; DAS_2R];
        let mut seen = BTreeSet::new();

        for sample in samples {
            if sample.shard_id != self.shard_id
                || sample.wave_height != expected_wave_height
                || sample.matrix_idx != expected_matrix_idx
            {
                return Err(HyperscaleDasError::InvalidStripeCustody(
                    "stripe sample metadata mismatch",
                ));
            }
            let on_row = sample.row == self.pinned_row;
            let on_col = sample.col == self.pinned_col;
            if !on_row && !on_col {
                return Err(HyperscaleDasError::InvalidStripeCustody(
                    "sample coordinate outside assigned orthogonal stripe",
                ));
            }
            if !seen.insert((sample.row, sample.col)) {
                return Err(HyperscaleDasError::InvalidStripeCustody(
                    "duplicate cell coordinate in orthogonal stripe",
                ));
            }
            sample.verify_against_wave_root(expected_da_matrices_root)?;
            if on_row {
                row_cells[sample.col as usize] = Some(sample.symbols);
            }
            if on_col {
                col_cells[sample.row as usize] = Some(sample.symbols);
            }
        }

        let mut full_row = [[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_2R];
        let mut full_col = [[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_2R];
        for i in 0..DAS_2R {
            full_row[i] = row_cells[i].ok_or(HyperscaleDasError::InvalidStripeCustody(
                "missing cell on pinned row",
            ))?;
            full_col[i] = col_cells[i].ok_or(HyperscaleDasError::InvalidStripeCustody(
                "missing cell on pinned column",
            ))?;
        }
        rs.verify_axis_codeword(DaAxis::Row(self.pinned_row), &full_row)?;
        rs.verify_axis_codeword(DaAxis::Col(self.pinned_col), &full_col)?;
        Ok(())
    }
}

/// Light-client random DAS sampler (without replacement over the `32 x 32 = 1,024` grid).
pub struct RandomDasSampler;

impl RandomDasSampler {
    /// Sample `count` distinct `(row, col)` coordinates without replacement from `seed`.
    /// `count = 80` gives `< 2^-40` failure; `count = 231` gives `< 2^-128` failure.
    pub fn sample_coordinates(
        seed: &[u8; 32],
        wave_height: u64,
        matrix_idx: u8,
        count: usize,
    ) -> Result<Vec<(u8, u8)>, HyperscaleDasError> {
        let total = DAS_2R * DAS_2R;
        if count == 0 || count > total {
            return Err(HyperscaleDasError::InvalidSampleSet(
                "sample count must be in 1..=1024",
            ));
        }
        let mut xof = Shake256Xof::new();
        xof.update(DAS_SAMPLE_DOMAIN);
        xof.update(seed);
        xof.update(&wave_height.to_le_bytes());
        xof.update(&[matrix_idx]);
        let mut reader = xof.finalize_xof();

        let mut pool: Vec<u16> = (0..total as u16).collect();
        let mut chosen = Vec::with_capacity(count);
        for i in 0..count {
            let remaining = (total - i) as u64;
            let pick = next_unbiased_u64(&mut reader, remaining) as usize;
            pool.swap(i, i + pick);
            let idx = pool[i] as usize;
            chosen.push(((idx / DAS_2R) as u8, (idx % DAS_2R) as u8));
        }
        Ok(chosen)
    }

    /// Verify a batch of [`DasCellSample`]s matches `expected_coords` exactly and passes
    /// dual-axis Merkle inclusion against `expected_da_matrices_root`.
    pub fn verify_samples(
        expected_coords: &[(u8, u8)],
        samples: &[DasCellSample],
        expected_da_matrices_root: &[u8; 32],
        expected_shard_id: u16,
        expected_wave_height: u64,
        expected_matrix_idx: u8,
    ) -> Result<(), HyperscaleDasError> {
        if expected_coords.is_empty() || samples.len() != expected_coords.len() {
            return Err(HyperscaleDasError::InvalidSampleSet(
                "sample batch size mismatch",
            ));
        }
        let expected_set: BTreeSet<(u8, u8)> = expected_coords.iter().copied().collect();
        if expected_set.len() != expected_coords.len() {
            return Err(HyperscaleDasError::InvalidSampleSet(
                "expected coordinates contain duplicates",
            ));
        }
        let mut seen = BTreeSet::new();
        for sample in samples {
            if sample.shard_id != expected_shard_id
                || sample.wave_height != expected_wave_height
                || sample.matrix_idx != expected_matrix_idx
            {
                return Err(HyperscaleDasError::InvalidSampleSet(
                    "sample metadata mismatch",
                ));
            }
            let coord = (sample.row, sample.col);
            if !expected_set.contains(&coord) || !seen.insert(coord) {
                return Err(HyperscaleDasError::InvalidSampleSet(
                    "unexpected or duplicate sampled coordinate",
                ));
            }
            sample.verify_against_wave_root(expected_da_matrices_root)?;
        }
        Ok(())
    }
}

/// Rejection-sampled uniform integer in `0..bound` from a `Shake256Reader` (zero modulo bias).
fn next_unbiased_u64(reader: &mut crate::keccak::Shake256Reader, bound: u64) -> u64 {
    debug_assert!(bound > 0);
    if bound == 1 {
        return 0;
    }
    let threshold = u64::MAX - (u64::MAX % bound);
    loop {
        let mut buf = [0u8; 8];
        reader.squeeze(&mut buf);
        let v = u64::from_le_bytes(buf);
        if v < threshold {
            return v % bound;
        }
    }
}

// ============================================================================
// 2. All Three Succinct DA Fraud Proofs (Blueprint v3 section 2.2)
// ============================================================================

/// Exact wire size of [`DaCodingFraudProof`] core witness + `da_matrices_path`:
/// `domain(8) + shard(2) + wave(8) + matrix(1) + axis_kind(1) + axis_idx(1) + parity_idx(1)
/// + pair_idx(1) + sys_pairs(16 * 32) + sys_pair_paths(16 * 160) + parity_pair(32)
/// + parity_pair_path(160) + parity_right_path(128) + axis_path(192) + wave_path(160) = 3,767 B`.
pub const DA_CODING_FRAUD_WIRE_BYTES: usize = 23 + (DAS_R * 32) + (DAS_R * 160) + 32 + 160 + 128 + 192 + 160;

/// Succinct proof (`DomainTag = 26`, `133` SHA3 hashes) proving that row or column `axis`
/// fails degree-`< 16` RS parity at sub-cell pair `pair_idx` against parity cell `parity_idx`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DaCodingFraudProof {
    pub shard_id: u16,
    pub wave_height: u64,
    pub matrix_idx: u8,
    pub axis: DaAxis,
    /// Faulty parity index along `axis` (`16..32`).
    pub parity_idx: u8,
    /// Sub-cell pair index (`0..32`) whose even or odd symbol violates RS parity.
    pub pair_idx: u8,
    /// Systematic cell pairs `(s_{2u}, s_{2u+1})` for indices `0..16`.
    pub sys_pairs: [(PublicField, PublicField); DAS_R],
    /// Depth-5 pair Merkle paths from each systematic pair to its `cell_root`.
    pub sys_pair_paths: [[[u8; 32]; DAS_CELL_PAIR_DEPTH]; DAS_R],
    /// Committed parity cell pair `(s_{2u}, s_{2u+1})` at `parity_idx`.
    pub parity_pair: (PublicField, PublicField),
    /// Depth-5 pair Merkle path from `parity_pair` to `parity_cell_root`.
    pub parity_pair_path: [[u8; 32]; DAS_CELL_PAIR_DEPTH],
    /// Depth-4 Merkle path from `parity_cell_root` (`index = parity_idx - 16`) to `right_half_root`.
    pub parity_right_path: [[u8; 32]; DAS_HALF_DEPTH],
    /// Depth-6 Merkle path from `axis_root` to `da_root`.
    pub axis_path: [[u8; 32]; DAS_AXIS_DEPTH],
    /// Depth-5 Merkle path from `da_root` to `wave_header.da_matrices_root`.
    pub da_matrices_path: [[u8; 32]; DAS_MATRICES_DEPTH],
}

impl DaCodingFraudProof {
    /// Construct a [`DaCodingFraudProof`] directly from a `32 x 32` cell grid whose parity cell
    /// at `(axis, parity_idx, pair_idx)` is inconsistent with degree-`< 16` RS encoding.
    #[allow(clippy::too_many_arguments)]
    pub fn build_from_grid(
        rs: &TwoDimRsDas,
        shard_id: u16,
        wave_height: u64,
        matrix_idx: u8,
        cells: &[Vec<[PublicField; DAS_CELL_ELEMS]>],
        commitment: &DaSquareCommitment,
        da_matrices_path: [[u8; 32]; DAS_MATRICES_DEPTH],
        axis: DaAxis,
        parity_idx: u8,
        pair_idx: u8,
    ) -> Result<Self, HyperscaleDasError> {
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        if (matrix_idx as usize) >= MAX_MATRICES_PER_WAVE {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "matrix_idx must be < MAX_MATRICES_PER_WAVE",
            ));
        }
        let _axis_idx = axis.axis_tree_index()?;
        if commitment.shard_id != shard_id
            || commitment.wave_height != wave_height
            || commitment.matrix_idx != matrix_idx
        {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "commitment metadata mismatch with build_from_grid parameters",
            ));
        }
        if cells.len() != DAS_2R || cells.iter().any(|r| r.len() != DAS_2R) {
            return Err(HyperscaleDasError::InvalidDimension("grid must be 32 x 32"));
        }
        if !(DAS_R..DAS_2R).contains(&(parity_idx as usize)) || (pair_idx as usize) >= DAS_CELL_PAIRS {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "parity_idx must be in 16..32 and pair_idx in 0..32",
            ));
        }

        let get_cell = |pos: usize| -> &[PublicField; DAS_CELL_ELEMS] {
            match axis {
                DaAxis::Row(r) => &cells[r as usize][pos],
                DaAxis::Col(c) => &cells[pos][c as usize],
            }
        };

        let u = pair_idx as usize;
        let mut sys_pairs = [(PublicField::ZERO, PublicField::ZERO); DAS_R];
        let mut sys_pair_paths = [[[0u8; 32]; DAS_CELL_PAIR_DEPTH]; DAS_R];
        for i in 0..DAS_R {
            let cell = get_cell(i);
            sys_pairs[i] = (cell[2 * u], cell[2 * u + 1]);
            let pair_leaves = compute_cell_pair_leaves(cell);
            sys_pair_paths[i] = merkle_path_das::<DAS_CELL_PAIR_DEPTH>(&pair_leaves, u)?;
        }

        let p_cell = get_cell(parity_idx as usize);
        let parity_pair = (p_cell[2 * u], p_cell[2 * u + 1]);
        let p_leaves = compute_cell_pair_leaves(p_cell);
        let parity_pair_path = merkle_path_das::<DAS_CELL_PAIR_DEPTH>(&p_leaves, u)?;

        let mut right_half_roots = [[0u8; 32]; DAS_R];
        for j in 0..DAS_R {
            right_half_roots[j] = compute_cell_root(get_cell(DAS_R + j));
        }
        let parity_right_path =
            merkle_path_das::<DAS_HALF_DEPTH>(&right_half_roots, (parity_idx as usize) - DAS_R)?;
        let axis_path = commitment.axis_path(axis)?;

        let proof = Self {
            shard_id,
            wave_height,
            matrix_idx,
            axis,
            parity_idx,
            pair_idx,
            sys_pairs,
            sys_pair_paths,
            parity_pair,
            parity_pair_path,
            parity_right_path,
            axis_path,
            da_matrices_path,
        };
        // Sanity verify before returning.
        let wave_root = fold_merkle_path(commitment.da_root, matrix_idx as usize, &da_matrices_path);
        proof.verify(rs, &wave_root)?;
        Ok(proof)
    }

    /// Verify this [`DaCodingFraudProof`] against `expected_da_matrices_root` (`133` SHA3 hashes).
    /// Returns `Ok(())` iff coding fraud is objectively proven.
    pub fn verify(
        &self,
        rs: &TwoDimRsDas,
        expected_da_matrices_root: &[u8; 32],
    ) -> Result<(), HyperscaleDasError> {
        if (self.shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(self.shard_id));
        }
        if (self.matrix_idx as usize) >= MAX_MATRICES_PER_WAVE
            || !(DAS_R..DAS_2R).contains(&(self.parity_idx as usize))
            || (self.pair_idx as usize) >= DAS_CELL_PAIRS
        {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "DaCodingFraudProof coordinates out of range",
            ));
        }
        let axis_tree_idx = self.axis.axis_tree_index()?;

        // 1. Recompute all 16 systematic cell_roots (16 * 6 = 96 SHA3 hashes) and fold into
        //    left_half_root (15 SHA3 hashes).
        let mut left_roots = [[0u8; 32]; DAS_R];
        let mut sys_even = [PublicField::ZERO; DAS_R];
        let mut sys_odd = [PublicField::ZERO; DAS_R];
        for i in 0..DAS_R {
            let (ev, od) = self.sys_pairs[i];
            if !is_canonical(ev.as_u128()) || !is_canonical(od.as_u128()) {
                return Err(HyperscaleDasError::InvalidFraudProof(
                    "systematic symbol non-canonical",
                ));
            }
            sys_even[i] = ev;
            sys_odd[i] = od;
            let leaf = hash_das_pair(self.pair_idx, ev, od);
            left_roots[i] = fold_merkle_path(leaf, self.pair_idx as usize, &self.sys_pair_paths[i]);
        }
        let left_half_root = merkle_root_das(&left_roots)?;

        // 2. Recompute faulty parity cell_root (6 SHA3 hashes) -> right_half_root (4 SHA3 hashes).
        let (p_even, p_odd) = self.parity_pair;
        if !is_canonical(p_even.as_u128()) || !is_canonical(p_odd.as_u128()) {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "parity symbol non-canonical",
            ));
        }
        let p_leaf = hash_das_pair(self.pair_idx, p_even, p_odd);
        let parity_cell_root =
            fold_merkle_path(p_leaf, self.pair_idx as usize, &self.parity_pair_path);
        let right_half_root = fold_merkle_path(
            parity_cell_root,
            (self.parity_idx as usize) - DAS_R,
            &self.parity_right_path,
        );

        // 3. axis_root (1 SHA3) -> da_root (6 SHA3) -> wave_root (5 SHA3). Total = 133 SHA3!
        let axis_root = hash_das_node(&left_half_root, &right_half_root);
        let da_root = fold_merkle_path(axis_root, axis_tree_idx, &self.axis_path);
        let wave_root = fold_merkle_path(da_root, self.matrix_idx as usize, &self.da_matrices_path);
        if !ct_eq_32(&wave_root, expected_da_matrices_root) {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "DaCodingFraudProof Merkle authentication failed",
            ));
        }

        // 4. Recompute expected RS parity at parity_idx for both symbols in the pair.
        let expected_even = rs.eval_parity_symbol(&sys_even, self.parity_idx as usize)?;
        let expected_odd = rs.eval_parity_symbol(&sys_odd, self.parity_idx as usize)?;
        let even_matches = ct_eq_u128(expected_even.as_u128(), p_even.as_u128());
        let odd_matches = ct_eq_u128(expected_odd.as_u128(), p_odd.as_u128());
        if even_matches && odd_matches {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "RS parity matches committed pair; no coding fraud present",
            ));
        }
        Ok(())
    }

    /// Bounded canonical wire serialization (guaranteed `<= MAX_UNIVERSAL_FRAUD_CERT_BYTES`).
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(DA_CODING_FRAUD_WIRE_BYTES);
        out.extend_from_slice(&DOMAIN_TAG_DA_CODING_FRAUD.to_le_bytes());
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.wave_height.to_le_bytes());
        out.push(self.matrix_idx);
        match self.axis {
            DaAxis::Row(r) => {
                out.push(0);
                out.push(r);
            }
            DaAxis::Col(c) => {
                out.push(1);
                out.push(c);
            }
        }
        out.push(self.parity_idx);
        out.push(self.pair_idx);
        for (ev, od) in &self.sys_pairs {
            out.extend_from_slice(&ev.as_u128().to_le_bytes());
            out.extend_from_slice(&od.as_u128().to_le_bytes());
        }
        for path in &self.sys_pair_paths {
            for node in path {
                out.extend_from_slice(node);
            }
        }
        out.extend_from_slice(&self.parity_pair.0.as_u128().to_le_bytes());
        out.extend_from_slice(&self.parity_pair.1.as_u128().to_le_bytes());
        for node in &self.parity_pair_path {
            out.extend_from_slice(node);
        }
        for node in &self.parity_right_path {
            out.extend_from_slice(node);
        }
        for node in &self.axis_path {
            out.extend_from_slice(node);
        }
        for node in &self.da_matrices_path {
            out.extend_from_slice(node);
        }
        debug_assert_eq!(out.len(), DA_CODING_FRAUD_WIRE_BYTES);
        out
    }

    /// Strictly bounded wire decoder for [`DaCodingFraudProof`].
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, HyperscaleDasError> {
        if bytes.len() > MAX_UNIVERSAL_FRAUD_CERT_BYTES {
            return Err(HyperscaleDasError::WirePayloadTooLarge {
                max: MAX_UNIVERSAL_FRAUD_CERT_BYTES,
                actual: bytes.len(),
            });
        }
        if bytes.len() != DA_CODING_FRAUD_WIRE_BYTES {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: DA_CODING_FRAUD_WIRE_BYTES,
                actual: bytes.len(),
            });
        }
        let domain = u64::from_le_bytes(bytes[0..8].try_into().expect("8 bytes"));
        if domain != DOMAIN_TAG_DA_CODING_FRAUD {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "wrong domain tag for DaCodingFraudProof",
            ));
        }
        let shard_id = u16::from_le_bytes([bytes[8], bytes[9]]);
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        let wave_height = u64::from_le_bytes(bytes[10..18].try_into().expect("8 bytes"));
        let matrix_idx = bytes[18];
        if (matrix_idx as usize) >= MAX_MATRICES_PER_WAVE {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "DaCodingFraudProof matrix_idx out of range",
            ));
        }
        let axis_kind = bytes[19];
        let axis_idx = bytes[20];
        let axis = match axis_kind {
            0 if (axis_idx as usize) < DAS_2R => DaAxis::Row(axis_idx),
            1 if (axis_idx as usize) < DAS_2R => DaAxis::Col(axis_idx),
            _ => {
                return Err(HyperscaleDasError::InvalidFraudProof(
                    "invalid axis discriminant or index",
                ));
            }
        };
        let parity_idx = bytes[21];
        let pair_idx = bytes[22];
        if !(DAS_R..DAS_2R).contains(&(parity_idx as usize)) || (pair_idx as usize) >= DAS_CELL_PAIRS
        {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "DaCodingFraudProof parity_idx or pair_idx out of range",
            ));
        }

        let mut off = 23usize;
        let mut sys_pairs = [(PublicField::ZERO, PublicField::ZERO); DAS_R];
        for pair in &mut sys_pairs {
            let ev_raw = u128::from_le_bytes(bytes[off..off + 16].try_into().expect("16 bytes"));
            off += 16;
            let od_raw = u128::from_le_bytes(bytes[off..off + 16].try_into().expect("16 bytes"));
            off += 16;
            let ev = PublicField::new(ev_raw).map_err(|_| {
                HyperscaleDasError::InvalidFraudProof("non-canonical systematic symbol")
            })?;
            let od = PublicField::new(od_raw).map_err(|_| {
                HyperscaleDasError::InvalidFraudProof("non-canonical systematic symbol")
            })?;
            *pair = (ev, od);
        }
        let mut sys_pair_paths = [[[0u8; 32]; DAS_CELL_PAIR_DEPTH]; DAS_R];
        for path in &mut sys_pair_paths {
            *path = read_hash_array::<DAS_CELL_PAIR_DEPTH>(bytes, &mut off);
        }
        let p_ev = PublicField::new(u128::from_le_bytes(
            bytes[off..off + 16].try_into().expect("16 bytes"),
        ))
        .map_err(|_| HyperscaleDasError::InvalidFraudProof("non-canonical parity symbol"))?;
        off += 16;
        let p_od = PublicField::new(u128::from_le_bytes(
            bytes[off..off + 16].try_into().expect("16 bytes"),
        ))
        .map_err(|_| HyperscaleDasError::InvalidFraudProof("non-canonical parity symbol"))?;
        off += 16;

        let parity_pair_path = read_hash_array::<DAS_CELL_PAIR_DEPTH>(bytes, &mut off);
        let parity_right_path = read_hash_array::<DAS_HALF_DEPTH>(bytes, &mut off);
        let axis_path = read_hash_array::<DAS_AXIS_DEPTH>(bytes, &mut off);
        let da_matrices_path = read_hash_array::<DAS_MATRICES_DEPTH>(bytes, &mut off);
        debug_assert_eq!(off, DA_CODING_FRAUD_WIRE_BYTES);

        Ok(Self {
            shard_id,
            wave_height,
            matrix_idx,
            axis,
            parity_idx,
            pair_idx,
            sys_pairs,
            sys_pair_paths,
            parity_pair: (p_ev, p_od),
            parity_pair_path,
            parity_right_path,
            axis_path,
            da_matrices_path,
        })
    }
}

/// Exact wire size of [`AxisMismatchFraudProof`]:
/// `domain(8) + shard(2) + wave(8) + matrix(1) + row(1) + col(1) + 2*cell_root(64)
/// + row_path(160) + row_axis(192) + col_path(160) + col_axis(192) + wave_path(160) = 949 B`.
pub const AXIS_MISMATCH_FRAUD_WIRE_BYTES: usize = 21 + 64 + 160 + 192 + 160 + 192 + 160;

/// Succinct proof (`DomainTag = 28`) proving that cell `(row, col)` has different committed
/// `cell_root` leaves in `row_root[row]` vs `col_root[col]` under the same `da_matrices_root`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxisMismatchFraudProof {
    pub shard_id: u16,
    pub wave_height: u64,
    pub matrix_idx: u8,
    pub row: u8,
    pub col: u8,
    pub row_cell_root: [u8; 32],
    pub row_merkle_path: [[u8; 32]; DAS_ROW_COL_DEPTH],
    pub row_axis_path: [[u8; 32]; DAS_AXIS_DEPTH],
    pub col_cell_root: [u8; 32],
    pub col_merkle_path: [[u8; 32]; DAS_ROW_COL_DEPTH],
    pub col_axis_path: [[u8; 32]; DAS_AXIS_DEPTH],
    pub da_matrices_path: [[u8; 32]; DAS_MATRICES_DEPTH],
}

impl AxisMismatchFraudProof {
    /// Verify that `row_cell_root != col_cell_root` while both authenticate to
    /// `expected_da_matrices_root`.
    pub fn verify(&self, expected_da_matrices_root: &[u8; 32]) -> Result<(), HyperscaleDasError> {
        if (self.shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(self.shard_id));
        }
        if (self.matrix_idx as usize) >= MAX_MATRICES_PER_WAVE
            || (self.row as usize) >= DAS_2R
            || (self.col as usize) >= DAS_2R
        {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx: self.matrix_idx,
                row: self.row,
                col: self.col,
            });
        }
        if ct_eq_32(&self.row_cell_root, &self.col_cell_root) {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "row_cell_root and col_cell_root are equal; no axis mismatch",
            ));
        }

        let row_root = fold_merkle_path(self.row_cell_root, self.col as usize, &self.row_merkle_path);
        let da_root_row = fold_merkle_path(row_root, self.row as usize, &self.row_axis_path);

        let col_root = fold_merkle_path(self.col_cell_root, self.row as usize, &self.col_merkle_path);
        let da_root_col =
            fold_merkle_path(col_root, DAS_2R + self.col as usize, &self.col_axis_path);

        if !ct_eq_32(&da_root_row, &da_root_col) {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "AxisMismatchFraudProof row and col branches do not share da_root",
            ));
        }
        let wave_root = fold_merkle_path(
            da_root_row,
            self.matrix_idx as usize,
            &self.da_matrices_path,
        );
        if !ct_eq_32(&wave_root, expected_da_matrices_root) {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "AxisMismatchFraudProof wave da_matrices_root mismatch",
            ));
        }
        Ok(())
    }

    /// Bounded canonical wire serialization.
    pub fn to_wire_bytes(&self) -> [u8; AXIS_MISMATCH_FRAUD_WIRE_BYTES] {
        let mut out = [0u8; AXIS_MISMATCH_FRAUD_WIRE_BYTES];
        let mut off = 0usize;
        out[off..off + 8].copy_from_slice(&DOMAIN_TAG_DA_AXIS_MISMATCH_FRAUD.to_le_bytes());
        off += 8;
        out[off..off + 2].copy_from_slice(&self.shard_id.to_le_bytes());
        off += 2;
        out[off..off + 8].copy_from_slice(&self.wave_height.to_le_bytes());
        off += 8;
        out[off] = self.matrix_idx;
        out[off + 1] = self.row;
        out[off + 2] = self.col;
        off += 3;
        out[off..off + 32].copy_from_slice(&self.row_cell_root);
        off += 32;
        for n in &self.row_merkle_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        for n in &self.row_axis_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        out[off..off + 32].copy_from_slice(&self.col_cell_root);
        off += 32;
        for n in &self.col_merkle_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        for n in &self.col_axis_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        for n in &self.da_matrices_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        debug_assert_eq!(off, AXIS_MISMATCH_FRAUD_WIRE_BYTES);
        out
    }

    /// Strictly bounded wire decoder for [`AxisMismatchFraudProof`].
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, HyperscaleDasError> {
        if bytes.len() != AXIS_MISMATCH_FRAUD_WIRE_BYTES {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: AXIS_MISMATCH_FRAUD_WIRE_BYTES,
                actual: bytes.len(),
            });
        }
        let domain = u64::from_le_bytes(bytes[0..8].try_into().expect("8 bytes"));
        if domain != DOMAIN_TAG_DA_AXIS_MISMATCH_FRAUD {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "wrong domain tag for AxisMismatchFraudProof",
            ));
        }
        let shard_id = u16::from_le_bytes([bytes[8], bytes[9]]);
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        let wave_height = u64::from_le_bytes(bytes[10..18].try_into().expect("8 bytes"));
        let matrix_idx = bytes[18];
        let row = bytes[19];
        let col = bytes[20];
        if (matrix_idx as usize) >= MAX_MATRICES_PER_WAVE
            || (row as usize) >= DAS_2R
            || (col as usize) >= DAS_2R
        {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx,
                row,
                col,
            });
        }
        let mut off = 21usize;
        let mut row_cell_root = [0u8; 32];
        row_cell_root.copy_from_slice(&bytes[off..off + 32]);
        off += 32;
        let row_merkle_path = read_hash_array::<DAS_ROW_COL_DEPTH>(bytes, &mut off);
        let row_axis_path = read_hash_array::<DAS_AXIS_DEPTH>(bytes, &mut off);
        let mut col_cell_root = [0u8; 32];
        col_cell_root.copy_from_slice(&bytes[off..off + 32]);
        off += 32;
        let col_merkle_path = read_hash_array::<DAS_ROW_COL_DEPTH>(bytes, &mut off);
        let col_axis_path = read_hash_array::<DAS_AXIS_DEPTH>(bytes, &mut off);
        let da_matrices_path = read_hash_array::<DAS_MATRICES_DEPTH>(bytes, &mut off);
        debug_assert_eq!(off, AXIS_MISMATCH_FRAUD_WIRE_BYTES);

        Ok(Self {
            shard_id,
            wave_height,
            matrix_idx,
            row,
            col,
            row_cell_root,
            row_merkle_path,
            row_axis_path,
            col_cell_root,
            col_merkle_path,
            col_axis_path,
            da_matrices_path,
        })
    }
}

/// Exact wire size of [`NonCanonicalSymbolFraudProof`]:
/// `domain(8) + shard(2) + wave(8) + matrix(1) + row(1) + col(1) + pair_idx(1) + use_col(1)
/// + pair_bytes(32) + pair_path(160) + cell_axis_path(160) + axis_root_path(192)
/// + wave_path(160) = 727 B`.
pub const NON_CANONICAL_FRAUD_WIRE_BYTES: usize = 23 + 32 + 160 + 160 + 192 + 160;

/// Succinct proof (`DomainTag = 29`) proving that a committed 16-byte symbol inside cell
/// `(row, col)` encodes an integer `>= PRIME_P`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonCanonicalSymbolFraudProof {
    pub shard_id: u16,
    pub wave_height: u64,
    pub matrix_idx: u8,
    pub row: u8,
    pub col: u8,
    pub pair_idx: u8,
    /// `false` verifies via `row_root[row]`, `true` verifies via `col_root[col]`.
    pub via_col_axis: bool,
    pub s_even_le: [u8; 16],
    pub s_odd_le: [u8; 16],
    pub pair_path: [[u8; 32]; DAS_CELL_PAIR_DEPTH],
    pub cell_axis_path: [[u8; 32]; DAS_ROW_COL_DEPTH],
    pub axis_root_path: [[u8; 32]; DAS_AXIS_DEPTH],
    pub da_matrices_path: [[u8; 32]; DAS_MATRICES_DEPTH],
}

impl NonCanonicalSymbolFraudProof {
    /// Verify that at least one of `(s_even_le, s_odd_le)` encodes `>= PRIME_P` and is
    /// Merkle-committed under `expected_da_matrices_root`.
    pub fn verify(&self, expected_da_matrices_root: &[u8; 32]) -> Result<(), HyperscaleDasError> {
        if (self.shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(self.shard_id));
        }
        if (self.matrix_idx as usize) >= MAX_MATRICES_PER_WAVE
            || (self.row as usize) >= DAS_2R
            || (self.col as usize) >= DAS_2R
            || (self.pair_idx as usize) >= DAS_CELL_PAIRS
        {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx: self.matrix_idx,
                row: self.row,
                col: self.col,
            });
        }
        let s_even = u128::from_le_bytes(self.s_even_le);
        let s_odd = u128::from_le_bytes(self.s_odd_le);
        if s_even < PRIME_P && s_odd < PRIME_P {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "both symbols in pair are strictly < PRIME_P; no non-canonical fraud",
            ));
        }

        let pair_leaf = hash_das_pair_raw(self.pair_idx, &self.s_even_le, &self.s_odd_le);
        let cell_root = fold_merkle_path(pair_leaf, self.pair_idx as usize, &self.pair_path);
        let (cell_idx_in_axis, axis_tree_idx) = if self.via_col_axis {
            (self.row as usize, DAS_2R + self.col as usize)
        } else {
            (self.col as usize, self.row as usize)
        };
        let axis_root = fold_merkle_path(cell_root, cell_idx_in_axis, &self.cell_axis_path);
        let da_root = fold_merkle_path(axis_root, axis_tree_idx, &self.axis_root_path);
        let wave_root = fold_merkle_path(da_root, self.matrix_idx as usize, &self.da_matrices_path);
        if !ct_eq_32(&wave_root, expected_da_matrices_root) {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "NonCanonicalSymbolFraudProof wave da_matrices_root mismatch",
            ));
        }
        Ok(())
    }

    /// Bounded canonical wire serialization.
    pub fn to_wire_bytes(&self) -> [u8; NON_CANONICAL_FRAUD_WIRE_BYTES] {
        let mut out = [0u8; NON_CANONICAL_FRAUD_WIRE_BYTES];
        let mut off = 0usize;
        out[off..off + 8].copy_from_slice(&DOMAIN_TAG_DA_NON_CANONICAL_FRAUD.to_le_bytes());
        off += 8;
        out[off..off + 2].copy_from_slice(&self.shard_id.to_le_bytes());
        off += 2;
        out[off..off + 8].copy_from_slice(&self.wave_height.to_le_bytes());
        off += 8;
        out[off] = self.matrix_idx;
        out[off + 1] = self.row;
        out[off + 2] = self.col;
        out[off + 3] = self.pair_idx;
        out[off + 4] = u8::from(self.via_col_axis);
        off += 5;
        out[off..off + 16].copy_from_slice(&self.s_even_le);
        off += 16;
        out[off..off + 16].copy_from_slice(&self.s_odd_le);
        off += 16;
        for n in &self.pair_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        for n in &self.cell_axis_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        for n in &self.axis_root_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        for n in &self.da_matrices_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        debug_assert_eq!(off, NON_CANONICAL_FRAUD_WIRE_BYTES);
        out
    }

    /// Strictly bounded wire decoder for [`NonCanonicalSymbolFraudProof`].
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, HyperscaleDasError> {
        if bytes.len() != NON_CANONICAL_FRAUD_WIRE_BYTES {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: NON_CANONICAL_FRAUD_WIRE_BYTES,
                actual: bytes.len(),
            });
        }
        let domain = u64::from_le_bytes(bytes[0..8].try_into().expect("8 bytes"));
        if domain != DOMAIN_TAG_DA_NON_CANONICAL_FRAUD {
            return Err(HyperscaleDasError::InvalidFraudProof(
                "wrong domain tag for NonCanonicalSymbolFraudProof",
            ));
        }
        let shard_id = u16::from_le_bytes([bytes[8], bytes[9]]);
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        let wave_height = u64::from_le_bytes(bytes[10..18].try_into().expect("8 bytes"));
        let matrix_idx = bytes[18];
        let row = bytes[19];
        let col = bytes[20];
        let pair_idx = bytes[21];
        if (matrix_idx as usize) >= MAX_MATRICES_PER_WAVE
            || (row as usize) >= DAS_2R
            || (col as usize) >= DAS_2R
            || (pair_idx as usize) >= DAS_CELL_PAIRS
        {
            return Err(HyperscaleDasError::InvalidCoordinate {
                matrix_idx,
                row,
                col,
            });
        }
        let via_col_axis = match bytes[22] {
            0 => false,
            1 => true,
            _ => {
                return Err(HyperscaleDasError::InvalidFraudProof(
                    "invalid via_col_axis boolean flag",
                ));
            }
        };
        let mut off = 23usize;
        let s_even_le: [u8; 16] = bytes[off..off + 16].try_into().expect("16 bytes");
        off += 16;
        let s_odd_le: [u8; 16] = bytes[off..off + 16].try_into().expect("16 bytes");
        off += 16;
        let pair_path = read_hash_array::<DAS_CELL_PAIR_DEPTH>(bytes, &mut off);
        let cell_axis_path = read_hash_array::<DAS_ROW_COL_DEPTH>(bytes, &mut off);
        let axis_root_path = read_hash_array::<DAS_AXIS_DEPTH>(bytes, &mut off);
        let da_matrices_path = read_hash_array::<DAS_MATRICES_DEPTH>(bytes, &mut off);
        debug_assert_eq!(off, NON_CANONICAL_FRAUD_WIRE_BYTES);

        Ok(Self {
            shard_id,
            wave_height,
            matrix_idx,
            row,
            col,
            pair_idx,
            via_col_axis,
            s_even_le,
            s_odd_le,
            pair_path,
            cell_axis_path,
            axis_root_path,
            da_matrices_path,
        })
    }
}

// ============================================================================
// 3. 3-Level Fractal Sum-Tree (S = 4,096 Shards, B = 64 Buckets, R = 8 Regions)
// ============================================================================

/// Deficit-free per-shard / aggregate supply vector (Blueprint v3 section 3.2).
///
/// Local conservation:
/// `express + shielded + bonded + burned + cum_out == minted + cum_in + cum_refunded`.
/// Global conservation (zero `+ deficit_s` escape hatch):
/// `cum_in + cum_refunded <= cum_out` and
/// `express + shielded + (cum_out - cum_in - cum_refunded) + bonded + burned == minted <= cap`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct FractalSupplyVectorV3 {
    pub express: u128,
    pub shielded: u128,
    pub bonded: u128,
    pub burned: u128,
    pub minted: u128,
    pub cum_out: u128,
    pub cum_in: u128,
    pub cum_refunded: u128,
}

impl FractalSupplyVectorV3 {
    /// Zero-initialized supply vector.
    pub const fn zero() -> Self {
        Self {
            express: 0,
            shielded: 0,
            bonded: 0,
            burned: 0,
            minted: 0,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        }
    }

    /// Checked component-wise vector addition for Fractal Sum-Tree rollups.
    pub fn checked_add(self, rhs: Self) -> Result<Self, HyperscaleDasError> {
        Ok(Self {
            express: self
                .express
                .checked_add(rhs.express)
                .ok_or(HyperscaleDasError::ArithmeticOverflow("express sum"))?,
            shielded: self
                .shielded
                .checked_add(rhs.shielded)
                .ok_or(HyperscaleDasError::ArithmeticOverflow("shielded sum"))?,
            bonded: self
                .bonded
                .checked_add(rhs.bonded)
                .ok_or(HyperscaleDasError::ArithmeticOverflow("bonded sum"))?,
            burned: self
                .burned
                .checked_add(rhs.burned)
                .ok_or(HyperscaleDasError::ArithmeticOverflow("burned sum"))?,
            minted: self
                .minted
                .checked_add(rhs.minted)
                .ok_or(HyperscaleDasError::ArithmeticOverflow("minted sum"))?,
            cum_out: self
                .cum_out
                .checked_add(rhs.cum_out)
                .ok_or(HyperscaleDasError::ArithmeticOverflow("cum_out sum"))?,
            cum_in: self
                .cum_in
                .checked_add(rhs.cum_in)
                .ok_or(HyperscaleDasError::ArithmeticOverflow("cum_in sum"))?,
            cum_refunded: self
                .cum_refunded
                .checked_add(rhs.cum_refunded)
                .ok_or(HyperscaleDasError::ArithmeticOverflow("cum_refunded sum"))?,
        })
    }

    /// Check exact deficit-free local shard conservation.
    pub fn check_local_conservation(&self, shard_id: u16) -> Result<(), HyperscaleDasError> {
        let lhs = self
            .express
            .checked_add(self.shielded)
            .and_then(|v| v.checked_add(self.bonded))
            .and_then(|v| v.checked_add(self.burned))
            .and_then(|v| v.checked_add(self.cum_out))
            .ok_or(HyperscaleDasError::ArithmeticOverflow("local lhs"))?;
        let rhs = self
            .minted
            .checked_add(self.cum_in)
            .and_then(|v| v.checked_add(self.cum_refunded))
            .ok_or(HyperscaleDasError::ArithmeticOverflow("local rhs"))?;
        if lhs != rhs {
            return Err(HyperscaleDasError::LocalConservationViolation { shard_id });
        }
        Ok(())
    }

    /// Check exact deficit-free global conservation and supply cap at `emission_epoch`.
    pub fn check_global_conservation(
        &self,
        emission_epoch: EmissionEpoch,
    ) -> Result<u128, HyperscaleDasError> {
        let claimed_and_refunded = self
            .cum_in
            .checked_add(self.cum_refunded)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("cum_in + cum_refunded"))?;
        if claimed_and_refunded > self.cum_out {
            return Err(HyperscaleDasError::GlobalConservationViolation(
                "global cum_in + cum_refunded exceeds cum_out (teleport inflation)",
            ));
        }
        let in_flight = self.cum_out - claimed_and_refunded;
        let total_accounted = self
            .express
            .checked_add(self.shielded)
            .and_then(|v| v.checked_add(in_flight))
            .and_then(|v| v.checked_add(self.bonded))
            .and_then(|v| v.checked_add(self.burned))
            .ok_or(HyperscaleDasError::ArithmeticOverflow("global accounted sum"))?;
        if total_accounted != self.minted {
            return Err(HyperscaleDasError::GlobalConservationViolation(
                "global accounted supply does not equal minted",
            ));
        }
        let cap = max_cumulative_supply_at_epoch(emission_epoch.0) as u128;
        if self.minted > cap {
            return Err(HyperscaleDasError::SupplyCapExceeded {
                minted: self.minted,
                cap,
            });
        }
        Ok(in_flight)
    }

    /// Canonical 128-byte little-endian encoding for Merkle commitments.
    pub fn to_canonical_bytes(&self) -> [u8; 128] {
        let mut out = [0u8; 128];
        out[0..16].copy_from_slice(&self.express.to_le_bytes());
        out[16..32].copy_from_slice(&self.shielded.to_le_bytes());
        out[32..48].copy_from_slice(&self.bonded.to_le_bytes());
        out[48..64].copy_from_slice(&self.burned.to_le_bytes());
        out[64..80].copy_from_slice(&self.minted.to_le_bytes());
        out[80..96].copy_from_slice(&self.cum_out.to_le_bytes());
        out[96..112].copy_from_slice(&self.cum_in.to_le_bytes());
        out[112..128].copy_from_slice(&self.cum_refunded.to_le_bytes());
        out
    }

    /// Decode canonical 128-byte little-endian supply vector.
    pub fn from_canonical_bytes(bytes: &[u8; 128]) -> Self {
        Self {
            express: u128::from_le_bytes(bytes[0..16].try_into().expect("16 bytes")),
            shielded: u128::from_le_bytes(bytes[16..32].try_into().expect("16 bytes")),
            bonded: u128::from_le_bytes(bytes[32..48].try_into().expect("16 bytes")),
            burned: u128::from_le_bytes(bytes[48..64].try_into().expect("16 bytes")),
            minted: u128::from_le_bytes(bytes[64..80].try_into().expect("16 bytes")),
            cum_out: u128::from_le_bytes(bytes[80..96].try_into().expect("16 bytes")),
            cum_in: u128::from_le_bytes(bytes[96..112].try_into().expect("16 bytes")),
            cum_refunded: u128::from_le_bytes(bytes[112..128].try_into().expect("16 bytes")),
        }
    }
}

/// Global Level-3 checkpoint root committing all `4,096` shards via `64` buckets and `8` regions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GlobalCheckpointRoot {
    pub checkpoint_seq: CheckpointSeq,
    pub timestamp_secs: u64,
    pub emission_epoch: EmissionEpoch,
    /// Cumulative GlassBreak freeze-pause duration in seconds committed into `global_root` (M-01).
    pub cumulative_freeze_paused_secs: u64,
    pub global_root: [u8; 32],
    pub global_supply: FractalSupplyVectorV3,
    pub frozen_shard_bitmap: [u64; HYPERSCALE_BUCKETS],
}

impl GlobalCheckpointRoot {
    /// Returns `true` iff `shard_id` is marked frozen in this global checkpoint.
    pub fn is_shard_frozen(&self, shard_id: u16) -> Result<bool, HyperscaleDasError> {
        let idx = shard_id as usize;
        if idx >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        Ok(((self.frozen_shard_bitmap[idx / 64] >> (idx % 64)) & 1) == 1)
    }

    /// Mark `shard_id` frozen in this checkpoint's bitmap.
    pub fn mark_shard_frozen(&mut self, shard_id: u16) -> Result<(), HyperscaleDasError> {
        let idx = shard_id as usize;
        if idx >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        self.frozen_shard_bitmap[idx / 64] |= 1u64 << (idx % 64);
        Ok(())
    }
}

/// Hash a Level-0 shard leaf `(shard_id, state_root, supply_vector)`.
pub fn hash_fractal_shard_leaf(
    shard_id: u16,
    state_root: &[u8; 32],
    supply: &FractalSupplyVectorV3,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(FRACTAL_LEAF_DOMAIN);
    h.update(&shard_id.to_le_bytes());
    h.update(state_root);
    h.update(&supply.to_canonical_bytes());
    h.finalize()
}

/// Hash a Level-1 bucket node `(bucket_id, merkle_root_of_64_shards, bucket_supply)`.
pub fn hash_fractal_bucket_node(
    bucket_id: u8,
    shards_merkle_root: &[u8; 32],
    bucket_supply: &FractalSupplyVectorV3,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(FRACTAL_BUCKET_DOMAIN);
    h.update(&[bucket_id]);
    h.update(shards_merkle_root);
    h.update(&bucket_supply.to_canonical_bytes());
    h.finalize()
}

/// Hash a Level-2 region node `(region_id, merkle_root_of_8_buckets, region_supply)`.
pub fn hash_fractal_region_node(
    region_id: u8,
    buckets_merkle_root: &[u8; 32],
    region_supply: &FractalSupplyVectorV3,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(FRACTAL_REGION_DOMAIN);
    h.update(&[region_id]);
    h.update(buckets_merkle_root);
    h.update(&region_supply.to_canonical_bytes());
    h.finalize()
}

/// Hash the Level-3 global commitment committing ALL header metadata (`checkpoint_seq`,
/// `timestamp_secs`, `emission_epoch`, `cumulative_freeze_paused_secs`), `regions_merkle_root`,
/// `global_supply`, AND `frozen_shard_bitmap` into `GlobalCheckpointRoot::global_root`.
pub fn hash_fractal_global_node(
    checkpoint_seq: CheckpointSeq,
    timestamp_secs: u64,
    emission_epoch: EmissionEpoch,
    cumulative_freeze_paused_secs: u64,
    regions_merkle_root: &[u8; 32],
    global_supply: &FractalSupplyVectorV3,
    frozen_shard_bitmap: &[u64; HYPERSCALE_BUCKETS],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(FRACTAL_GLOBAL_DOMAIN);
    h.update(&checkpoint_seq.0.to_le_bytes());
    h.update(&timestamp_secs.to_le_bytes());
    h.update(&emission_epoch.0.to_le_bytes());
    h.update(&cumulative_freeze_paused_secs.to_le_bytes());
    h.update(regions_merkle_root);
    h.update(&global_supply.to_canonical_bytes());
    for word in frozen_shard_bitmap {
        h.update(&word.to_le_bytes());
    }
    h.finalize()
}

/// 3-Level Fractal Sum-Tree (`4,096` shards -> `64` buckets -> `8` regions -> `1` global root).
#[derive(Debug, Clone)]
pub struct FractalSumTree {
    shards: Vec<FractalSupplyVectorV3>,
    shard_state_roots: Vec<[u8; 32]>,
    bucket_sums: [FractalSupplyVectorV3; HYPERSCALE_BUCKETS],
    bucket_merkle_roots: [[u8; 32]; HYPERSCALE_BUCKETS],
    bucket_nodes: [[u8; 32]; HYPERSCALE_BUCKETS],
    region_sums: [FractalSupplyVectorV3; HYPERSCALE_REGIONS],
    region_merkle_roots: [[u8; 32]; HYPERSCALE_REGIONS],
    region_nodes: [[u8; 32]; HYPERSCALE_REGIONS],
    global_sum: FractalSupplyVectorV3,
    global_regions_root: [u8; 32],
    global_root: [u8; 32],
    frozen_shard_bitmap: [u64; HYPERSCALE_BUCKETS],
    checkpoint_seq: CheckpointSeq,
    timestamp_secs: u64,
    emission_epoch: EmissionEpoch,
    cumulative_freeze_paused_secs: u64,
    frozen_during_interval: bool,
    has_finalized: bool,
}

impl Default for FractalSumTree {
    fn default() -> Self {
        Self::new()
    }
}

impl FractalSumTree {
    /// Construct a fresh zero-initialized 4,096-shard 3-level Fractal Sum-Tree.
    pub fn new() -> Self {
        let mut tree = Self {
            shards: vec![FractalSupplyVectorV3::zero(); HYPERSCALE_SHARDS],
            shard_state_roots: vec![[0u8; 32]; HYPERSCALE_SHARDS],
            bucket_sums: [FractalSupplyVectorV3::zero(); HYPERSCALE_BUCKETS],
            bucket_merkle_roots: [[0u8; 32]; HYPERSCALE_BUCKETS],
            bucket_nodes: [[0u8; 32]; HYPERSCALE_BUCKETS],
            region_sums: [FractalSupplyVectorV3::zero(); HYPERSCALE_REGIONS],
            region_merkle_roots: [[0u8; 32]; HYPERSCALE_REGIONS],
            region_nodes: [[0u8; 32]; HYPERSCALE_REGIONS],
            global_sum: FractalSupplyVectorV3::zero(),
            global_regions_root: [0u8; 32],
            global_root: [0u8; 32],
            frozen_shard_bitmap: [0u64; HYPERSCALE_BUCKETS],
            checkpoint_seq: CheckpointSeq(0),
            timestamp_secs: 0,
            emission_epoch: EmissionEpoch(0),
            cumulative_freeze_paused_secs: 0,
            frozen_during_interval: false,
            has_finalized: false,
        };
        tree.recompute_all().expect("zero tree never overflows");
        tree
    }

    fn recompute_bucket(&mut self, bucket_id: usize) -> Result<(), HyperscaleDasError> {
        let start = bucket_id * SHARDS_PER_BUCKET;
        let mut sum = FractalSupplyVectorV3::zero();
        let mut leaves = [[0u8; 32]; SHARDS_PER_BUCKET];
        for offset in 0..SHARDS_PER_BUCKET {
            let sid = start + offset;
            sum = sum.checked_add(self.shards[sid])?;
            leaves[offset] =
                hash_fractal_shard_leaf(sid as u16, &self.shard_state_roots[sid], &self.shards[sid]);
        }
        let mroot = merkle_root_das(&leaves)?;
        self.bucket_sums[bucket_id] = sum;
        self.bucket_merkle_roots[bucket_id] = mroot;
        self.bucket_nodes[bucket_id] = hash_fractal_bucket_node(bucket_id as u8, &mroot, &sum);
        Ok(())
    }

    fn recompute_region(&mut self, region_id: usize) -> Result<(), HyperscaleDasError> {
        let start = region_id * BUCKETS_PER_REGION;
        let mut sum = FractalSupplyVectorV3::zero();
        let mut leaves = [[0u8; 32]; BUCKETS_PER_REGION];
        for offset in 0..BUCKETS_PER_REGION {
            let bid = start + offset;
            sum = sum.checked_add(self.bucket_sums[bid])?;
            leaves[offset] = self.bucket_nodes[bid];
        }
        let mroot = merkle_root_das(&leaves)?;
        self.region_sums[region_id] = sum;
        self.region_merkle_roots[region_id] = mroot;
        self.region_nodes[region_id] = hash_fractal_region_node(region_id as u8, &mroot, &sum);
        Ok(())
    }

    fn recompute_global(&mut self) -> Result<(), HyperscaleDasError> {
        let mut sum = FractalSupplyVectorV3::zero();
        for r in 0..HYPERSCALE_REGIONS {
            sum = sum.checked_add(self.region_sums[r])?;
        }
        let mroot = merkle_root_das(&self.region_nodes)?;
        self.global_sum = sum;
        self.global_regions_root = mroot;
        self.global_root = hash_fractal_global_node(
            self.checkpoint_seq,
            self.timestamp_secs,
            self.emission_epoch,
            self.cumulative_freeze_paused_secs,
            &mroot,
            &sum,
            &self.frozen_shard_bitmap,
        );
        Ok(())
    }

    fn recompute_all(&mut self) -> Result<(), HyperscaleDasError> {
        for b in 0..HYPERSCALE_BUCKETS {
            self.recompute_bucket(b)?;
        }
        for r in 0..HYPERSCALE_REGIONS {
            self.recompute_region(r)?;
        }
        self.recompute_global()
    }

    /// Returns `true` iff `shard_id` is currently marked frozen in this tree.
    pub fn is_shard_frozen(&self, shard_id: u16) -> Result<bool, HyperscaleDasError> {
        let sid = shard_id as usize;
        if sid >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        Ok(((self.frozen_shard_bitmap[sid / 64] >> (sid % 64)) & 1) == 1)
    }

    /// Update shard `shard_id`'s state root and locally conserved supply vector, incrementally
    /// rolling up only its parent bucket, parent region, and global root.
    /// Rejects any update to a frozen shard (`HIGH-01`) and enforces counter monotonicity
    /// (`minted`, `burned`, `cum_out`, `cum_in`, `cum_refunded`) and `cum_refunded <= cum_out` (`H-03`).
    pub fn update_shard(
        &mut self,
        shard_id: u16,
        state_root: [u8; 32],
        supply: FractalSupplyVectorV3,
    ) -> Result<(), HyperscaleDasError> {
        let sid = shard_id as usize;
        if sid >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        if self.is_shard_frozen(shard_id)? {
            return Err(HyperscaleDasError::ShardFrozen(shard_id));
        }
        supply.check_local_conservation(shard_id)?;
        // H-03: Enforce refund <= outbound and strict counter monotonicity across shard updates.
        if supply.cum_refunded > supply.cum_out {
            return Err(HyperscaleDasError::RefundExceedsOutboundSupply {
                projected_refunded: supply.cum_refunded,
                cum_out: supply.cum_out,
            });
        }
        let prev_supply = self.shards[sid];
        if supply.minted < prev_supply.minted {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "minted decreased in FractalSumTree::update_shard",
            ));
        }
        if supply.burned < prev_supply.burned {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "burned decreased in FractalSumTree::update_shard",
            ));
        }
        if supply.cum_out < prev_supply.cum_out {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "cum_out decreased in FractalSumTree::update_shard",
            ));
        }
        if supply.cum_in < prev_supply.cum_in {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "cum_in decreased in FractalSumTree::update_shard",
            ));
        }
        if supply.cum_refunded < prev_supply.cum_refunded {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "cum_refunded decreased in FractalSumTree::update_shard",
            ));
        }
        let prev_root = self.shard_state_roots[sid];
        self.shards[sid] = supply;
        self.shard_state_roots[sid] = state_root;

        let bucket_id = sid / SHARDS_PER_BUCKET;
        let region_id = bucket_id / BUCKETS_PER_REGION;
        if let Err(err) = self
            .recompute_bucket(bucket_id)
            .and_then(|()| self.recompute_region(region_id))
            .and_then(|()| self.recompute_global())
        {
            self.shards[sid] = prev_supply;
            self.shard_state_roots[sid] = prev_root;
            let _ = self.recompute_bucket(bucket_id);
            let _ = self.recompute_region(region_id);
            let _ = self.recompute_global();
            return Err(err);
        }
        Ok(())
    }

    /// Mark a shard frozen (e.g., due to a verified watchtower challenge or stall) and
    /// immediately re-commit `frozen_shard_bitmap` into `self.global_root`.
    pub fn freeze_shard(&mut self, shard_id: u16) -> Result<(), HyperscaleDasError> {
        let idx = shard_id as usize;
        if idx >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        self.frozen_shard_bitmap[idx / 64] |= 1u64 << (idx % 64);
        self.frozen_during_interval = true;
        self.recompute_global()
    }

    /// Unfreeze a reconstituted shard after verified Liveness-GlassBreak recovery and
    /// re-commit `frozen_shard_bitmap` into `self.global_root` (M-01).
    pub fn unfreeze_shard(&mut self, shard_id: u16) -> Result<(), HyperscaleDasError> {
        let idx = shard_id as usize;
        if idx >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        self.frozen_shard_bitmap[idx / 64] &= !(1u64 << (idx % 64));
        self.recompute_global()
    }

    /// Return the cumulative GlassBreak freeze-pause duration committed in this tree.
    pub const fn cumulative_freeze_paused_secs(&self) -> u64 {
        self.cumulative_freeze_paused_secs
    }

    /// Verify exact global conservation at `emission_epoch`, bind `(checkpoint_seq,
    /// timestamp_secs, emission_epoch, cumulative_freeze_paused_secs, frozen_shard_bitmap)` into
    /// `global_root`, and emit a [`GlobalCheckpointRoot`].
    pub fn finalize_checkpoint(
        &mut self,
        checkpoint_seq: CheckpointSeq,
        timestamp_secs: u64,
        emission_epoch: EmissionEpoch,
    ) -> Result<GlobalCheckpointRoot, HyperscaleDasError> {
        let mut next_paused_secs = self.cumulative_freeze_paused_secs;
        if self.has_finalized {
            if checkpoint_seq.0 <= self.checkpoint_seq.0 {
                return Err(HyperscaleDasError::NonMonotonicCounter(
                    "checkpoint_seq must strictly increase across finalized checkpoints",
                ));
            }
            if timestamp_secs < self.timestamp_secs {
                return Err(HyperscaleDasError::NonMonotonicCounter(
                    "checkpoint timestamp_secs must not regress",
                ));
            }
            if emission_epoch.0 < self.emission_epoch.0 {
                return Err(HyperscaleDasError::NonMonotonicCounter(
                    "emission_epoch must not regress",
                ));
            }
            let any_frozen_now = self.frozen_shard_bitmap.iter().any(|&w| w != 0);
            if self.frozen_during_interval || any_frozen_now {
                let dt = timestamp_secs - self.timestamp_secs;
                next_paused_secs = next_paused_secs
                    .checked_add(dt)
                    .ok_or(HyperscaleDasError::ArithmeticOverflow(
                        "cumulative_freeze_paused_secs",
                    ))?;
            }
        }
        let _in_flight = self.global_sum.check_global_conservation(emission_epoch)?;
        let global_root = hash_fractal_global_node(
            checkpoint_seq,
            timestamp_secs,
            emission_epoch,
            next_paused_secs,
            &self.global_regions_root,
            &self.global_sum,
            &self.frozen_shard_bitmap,
        );
        self.checkpoint_seq = checkpoint_seq;
        self.timestamp_secs = timestamp_secs;
        self.emission_epoch = emission_epoch;
        self.cumulative_freeze_paused_secs = next_paused_secs;
        self.frozen_during_interval = self.frozen_shard_bitmap.iter().any(|&w| w != 0);
        self.global_root = global_root;
        self.has_finalized = true;
        Ok(GlobalCheckpointRoot {
            checkpoint_seq,
            timestamp_secs,
            emission_epoch,
            cumulative_freeze_paused_secs: next_paused_secs,
            global_root,
            global_supply: self.global_sum,
            frozen_shard_bitmap: self.frozen_shard_bitmap,
        })
    }

    /// Return current Level-1 bucket sum for `bucket_id in 0..64`.
    pub fn bucket_sum(&self, bucket_id: usize) -> Option<FractalSupplyVectorV3> {
        self.bucket_sums.get(bucket_id).copied()
    }

    /// Return current Level-2 region sum for `region_id in 0..8`.
    pub fn region_sum(&self, region_id: usize) -> Option<FractalSupplyVectorV3> {
        self.region_sums.get(region_id).copied()
    }

    /// Return current Level-3 global supply sum across all `4,096` shards.
    pub const fn global_sum(&self) -> FractalSupplyVectorV3 {
        self.global_sum
    }

    /// Return current Level-3 global commitment digest.
    pub const fn global_root(&self) -> [u8; 32] {
        self.global_root
    }

    /// Build a 3-level inclusion proof anchoring `shard_id` (and the full checkpoint metadata
    /// and `frozen_shard_bitmap`) into `self.global_root`.
    pub fn build_shard_inclusion_proof(
        &self,
        shard_id: u16,
    ) -> Result<FractalShardInclusionProof, HyperscaleDasError> {
        let sid = shard_id as usize;
        if sid >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        let bucket_id = sid / SHARDS_PER_BUCKET;
        let shard_in_bucket = sid % SHARDS_PER_BUCKET;
        let region_id = bucket_id / BUCKETS_PER_REGION;
        let bucket_in_region = bucket_id % BUCKETS_PER_REGION;

        let start_shard = bucket_id * SHARDS_PER_BUCKET;
        let mut shard_leaves = [[0u8; 32]; SHARDS_PER_BUCKET];
        for offset in 0..SHARDS_PER_BUCKET {
            let s = start_shard + offset;
            shard_leaves[offset] =
                hash_fractal_shard_leaf(s as u16, &self.shard_state_roots[s], &self.shards[s]);
        }
        let shard_in_bucket_path = merkle_path_das::<6>(&shard_leaves, shard_in_bucket)?;

        let start_bucket = region_id * BUCKETS_PER_REGION;
        let mut bucket_leaves = [[0u8; 32]; BUCKETS_PER_REGION];
        bucket_leaves.copy_from_slice(&self.bucket_nodes[start_bucket..start_bucket + BUCKETS_PER_REGION]);
        let bucket_in_region_path = merkle_path_das::<3>(&bucket_leaves, bucket_in_region)?;

        let region_in_global_path = merkle_path_das::<3>(&self.region_nodes, region_id)?;

        Ok(FractalShardInclusionProof {
            shard_id,
            checkpoint_seq: self.checkpoint_seq,
            timestamp_secs: self.timestamp_secs,
            emission_epoch: self.emission_epoch,
            cumulative_freeze_paused_secs: self.cumulative_freeze_paused_secs,
            frozen_shard_bitmap: self.frozen_shard_bitmap,
            shard_state_root: self.shard_state_roots[sid],
            shard_supply: self.shards[sid],
            shard_in_bucket_path,
            bucket_supply: self.bucket_sums[bucket_id],
            bucket_in_region_path,
            region_supply: self.region_sums[region_id],
            region_in_global_path,
            global_supply: self.global_sum,
        })
    }
}

/// Exact canonical wire size of [`FractalShardInclusionProof`]:
/// `shard(2) + ckpt_seq(8) + ts(8) + epoch(8) + paused_secs(8) + frozen_bitmap(512)
/// + state_root(32) + 4*supply(512) + 12*hash(384) = 1,474 B`.
pub const FRACTAL_SHARD_INCLUSION_WIRE_BYTES: usize =
    2 + 8 + 8 + 8 + 8 + (HYPERSCALE_BUCKETS * 8) + 32 + (4 * 128) + (12 * 32);

/// 3-level inclusion proof authenticating a shard leaf AND full checkpoint metadata +
/// `cumulative_freeze_paused_secs` + `frozen_shard_bitmap` up to [`GlobalCheckpointRoot::global_root`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FractalShardInclusionProof {
    pub shard_id: u16,
    pub checkpoint_seq: CheckpointSeq,
    pub timestamp_secs: u64,
    pub emission_epoch: EmissionEpoch,
    pub cumulative_freeze_paused_secs: u64,
    pub frozen_shard_bitmap: [u64; HYPERSCALE_BUCKETS],
    pub shard_state_root: [u8; 32],
    pub shard_supply: FractalSupplyVectorV3,
    pub shard_in_bucket_path: [[u8; 32]; 6],
    pub bucket_supply: FractalSupplyVectorV3,
    pub bucket_in_region_path: [[u8; 32]; 3],
    pub region_supply: FractalSupplyVectorV3,
    pub region_in_global_path: [[u8; 32]; 3],
    pub global_supply: FractalSupplyVectorV3,
}

impl FractalShardInclusionProof {
    /// Verify inclusion against `expected_global_root` in constant time, binding
    /// `checkpoint_seq`, `timestamp_secs`, `emission_epoch`, `cumulative_freeze_paused_secs`,
    /// `frozen_shard_bitmap`, `global_supply`, and the shard leaf into `expected_global_root`.
    pub fn verify(&self, expected_global_root: &[u8; 32]) -> Result<(), HyperscaleDasError> {
        let sid = self.shard_id as usize;
        if sid >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(self.shard_id));
        }
        let bucket_id = sid / SHARDS_PER_BUCKET;
        let shard_in_bucket = sid % SHARDS_PER_BUCKET;
        let region_id = bucket_id / BUCKETS_PER_REGION;
        let bucket_in_region = bucket_id % BUCKETS_PER_REGION;

        let leaf = hash_fractal_shard_leaf(self.shard_id, &self.shard_state_root, &self.shard_supply);
        let bucket_mroot = fold_merkle_path(leaf, shard_in_bucket, &self.shard_in_bucket_path);
        let bucket_node = hash_fractal_bucket_node(bucket_id as u8, &bucket_mroot, &self.bucket_supply);
        let region_mroot =
            fold_merkle_path(bucket_node, bucket_in_region, &self.bucket_in_region_path);
        let region_node = hash_fractal_region_node(region_id as u8, &region_mroot, &self.region_supply);
        let global_regions_root =
            fold_merkle_path(region_node, region_id, &self.region_in_global_path);
        let global_root = hash_fractal_global_node(
            self.checkpoint_seq,
            self.timestamp_secs,
            self.emission_epoch,
            self.cumulative_freeze_paused_secs,
            &global_regions_root,
            &self.global_supply,
            &self.frozen_shard_bitmap,
        );

        if !ct_eq_32(&global_root, expected_global_root) {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "FractalShardInclusionProof global_root mismatch",
            ));
        }
        Ok(())
    }

    /// Verify that BOTH `self` AND every metadata/bitmap/supply field of `ckpt` match the
    /// trusted `expected_global_root` in constant time.
    pub fn verify_against_checkpoint(
        &self,
        ckpt: &GlobalCheckpointRoot,
        expected_global_root: &[u8; 32],
    ) -> Result<(), HyperscaleDasError> {
        if !ct_eq_32(&ckpt.global_root, expected_global_root) {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "GlobalCheckpointRoot global_root does not match trusted root",
            ));
        }
        if self.checkpoint_seq != ckpt.checkpoint_seq
            || self.timestamp_secs != ckpt.timestamp_secs
            || self.emission_epoch != ckpt.emission_epoch
            || self.cumulative_freeze_paused_secs != ckpt.cumulative_freeze_paused_secs
            || self.global_supply != ckpt.global_supply
            || self.frozen_shard_bitmap != ckpt.frozen_shard_bitmap
        {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "FractalShardInclusionProof metadata or frozen_shard_bitmap disagrees with GlobalCheckpointRoot",
            ));
        }
        self.verify(expected_global_root)
    }

    /// Exact canonical wire serialization (`FRACTAL_SHARD_INCLUSION_WIRE_BYTES` bytes).
    pub fn to_wire_bytes(&self) -> [u8; FRACTAL_SHARD_INCLUSION_WIRE_BYTES] {
        let mut out = [0u8; FRACTAL_SHARD_INCLUSION_WIRE_BYTES];
        let mut off = 0usize;
        out[off..off + 2].copy_from_slice(&self.shard_id.to_le_bytes());
        off += 2;
        out[off..off + 8].copy_from_slice(&self.checkpoint_seq.0.to_le_bytes());
        off += 8;
        out[off..off + 8].copy_from_slice(&self.timestamp_secs.to_le_bytes());
        off += 8;
        out[off..off + 8].copy_from_slice(&self.emission_epoch.0.to_le_bytes());
        off += 8;
        out[off..off + 8].copy_from_slice(&self.cumulative_freeze_paused_secs.to_le_bytes());
        off += 8;
        for w in &self.frozen_shard_bitmap {
            out[off..off + 8].copy_from_slice(&w.to_le_bytes());
            off += 8;
        }
        out[off..off + 32].copy_from_slice(&self.shard_state_root);
        off += 32;
        out[off..off + 128].copy_from_slice(&self.shard_supply.to_canonical_bytes());
        off += 128;
        for n in &self.shard_in_bucket_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        out[off..off + 128].copy_from_slice(&self.bucket_supply.to_canonical_bytes());
        off += 128;
        for n in &self.bucket_in_region_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        out[off..off + 128].copy_from_slice(&self.region_supply.to_canonical_bytes());
        off += 128;
        for n in &self.region_in_global_path {
            out[off..off + 32].copy_from_slice(n);
            off += 32;
        }
        out[off..off + 128].copy_from_slice(&self.global_supply.to_canonical_bytes());
        off += 128;
        debug_assert_eq!(off, FRACTAL_SHARD_INCLUSION_WIRE_BYTES);
        out
    }

    /// Strictly bounded wire decoder validating `shard_id < HYPERSCALE_SHARDS`.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, HyperscaleDasError> {
        if bytes.len() != FRACTAL_SHARD_INCLUSION_WIRE_BYTES {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: FRACTAL_SHARD_INCLUSION_WIRE_BYTES,
                actual: bytes.len(),
            });
        }
        let mut off = 0usize;
        let shard_id = u16::from_le_bytes([bytes[off], bytes[off + 1]]);
        off += 2;
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        let checkpoint_seq =
            CheckpointSeq(u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes")));
        off += 8;
        let timestamp_secs = u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes"));
        off += 8;
        let emission_epoch =
            EmissionEpoch(u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes")));
        off += 8;
        let cumulative_freeze_paused_secs =
            u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes"));
        off += 8;
        let mut frozen_shard_bitmap = [0u64; HYPERSCALE_BUCKETS];
        for w in &mut frozen_shard_bitmap {
            *w = u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes"));
            off += 8;
        }
        let mut shard_state_root = [0u8; 32];
        shard_state_root.copy_from_slice(&bytes[off..off + 32]);
        off += 32;
        let shard_supply = FractalSupplyVectorV3::from_canonical_bytes(
            bytes[off..off + 128].try_into().expect("128 bytes"),
        );
        off += 128;
        let shard_in_bucket_path = read_hash_array::<6>(bytes, &mut off);
        let bucket_supply = FractalSupplyVectorV3::from_canonical_bytes(
            bytes[off..off + 128].try_into().expect("128 bytes"),
        );
        off += 128;
        let bucket_in_region_path = read_hash_array::<3>(bytes, &mut off);
        let region_supply = FractalSupplyVectorV3::from_canonical_bytes(
            bytes[off..off + 128].try_into().expect("128 bytes"),
        );
        off += 128;
        let region_in_global_path = read_hash_array::<3>(bytes, &mut off);
        let global_supply = FractalSupplyVectorV3::from_canonical_bytes(
            bytes[off..off + 128].try_into().expect("128 bytes"),
        );
        off += 128;
        debug_assert_eq!(off, FRACTAL_SHARD_INCLUSION_WIRE_BYTES);
        Ok(Self {
            shard_id,
            checkpoint_seq,
            timestamp_secs,
            emission_epoch,
            cumulative_freeze_paused_secs,
            frozen_shard_bitmap,
            shard_state_root,
            shard_supply,
            shard_in_bucket_path,
            bucket_supply,
            bucket_in_region_path,
            region_supply,
            region_in_global_path,
            global_supply,
        })
    }
}

// ============================================================================
// 4. Per-Shard Gross Delta_out Turnstile, TeleportNullifierBitmap & Liveness-GlassBreak
// ============================================================================

/// Bounded, persisted anti-replay bitmap (`<= 200 KiB`) for spent teleport claims and
/// refunded outbox slots.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TeleportNullifierBitmap {
    capacity_bits: usize,
    words: Vec<u64>,
    spent_count: u64,
}

impl TeleportNullifierBitmap {
    /// Allocate a bounded bitmap of `capacity_bits` (`1..=MAX_TELEPORT_BITMAP_BITS`).
    pub fn new(capacity_bits: usize) -> Result<Self, HyperscaleDasError> {
        if capacity_bits == 0 || capacity_bits > MAX_TELEPORT_BITMAP_BITS {
            return Err(HyperscaleDasError::InvalidDimension(
                "bitmap capacity_bits must be in 1..=1_638_400",
            ));
        }
        let num_words = capacity_bits.div_ceil(64);
        Ok(Self {
            capacity_bits,
            words: vec![0u64; num_words],
            spent_count: 0,
        })
    }

    /// Return whether `index` is already set.
    pub fn is_set(&self, index: u64) -> Result<bool, HyperscaleDasError> {
        let idx = usize::try_from(index).map_err(|_| HyperscaleDasError::BitmapIndexOutOfRange {
            index,
            capacity: self.capacity_bits,
        })?;
        if idx >= self.capacity_bits {
            return Err(HyperscaleDasError::BitmapIndexOutOfRange {
                index,
                capacity: self.capacity_bits,
            });
        }
        Ok(((self.words[idx / 64] >> (idx % 64)) & 1) == 1)
    }

    /// Atomically mark `index` as spent, rejecting any replay.
    pub fn mark_spent(&mut self, index: u64) -> Result<(), HyperscaleDasError> {
        let idx = usize::try_from(index).map_err(|_| HyperscaleDasError::BitmapIndexOutOfRange {
            index,
            capacity: self.capacity_bits,
        })?;
        if idx >= self.capacity_bits {
            return Err(HyperscaleDasError::BitmapIndexOutOfRange {
                index,
                capacity: self.capacity_bits,
            });
        }
        let word = &mut self.words[idx / 64];
        let mask = 1u64 << (idx % 64);
        if (*word & mask) != 0 {
            return Err(HyperscaleDasError::TeleportNullifierReplayed(index));
        }
        *word |= mask;
        self.spent_count = self
            .spent_count
            .checked_add(1)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("bitmap spent_count"))?;
        Ok(())
    }

    /// Total number of spent bits in this bitmap.
    pub const fn spent_count(&self) -> u64 {
        self.spent_count
    }

    /// Total bit capacity.
    pub const fn capacity_bits(&self) -> usize {
        self.capacity_bits
    }

    /// Domain-separated SHA3-256 commitment over the bitmap contents.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_TELEPORT_BITMAP_V3");
        h.update(&(self.capacity_bits as u64).to_le_bytes());
        h.update(&self.spent_count.to_le_bytes());
        for w in &self.words {
            h.update(&w.to_le_bytes());
        }
        h.finalize()
    }

    /// Compute the canonical word-level Merkle root committing every 64-bit word of this bitmap
    /// alongside `capacity_bits` for succinct non-claim proofs (`CRIT-01`).
    pub fn word_merkle_root(&self) -> Result<[u8; 32], HyperscaleDasError> {
        let mut leaves = Vec::with_capacity(self.words.len());
        for (word_idx, &word) in self.words.iter().enumerate() {
            leaves.push(hash_bitmap_word_leaf(word_idx as u64, word));
        }
        let tree_root = merkle_root_padded(&leaves)?;
        Ok(hash_bitmap_words_root(
            self.capacity_bits as u64,
            self.words.len() as u64,
            &tree_root,
        ))
    }

    /// Build a succinct Merkle proof that bit `index` is unset (`0`) in this bitmap.
    pub fn prove_bit_unset(&self, index: u64) -> Result<BitmapBitUnsetProof, HyperscaleDasError> {
        let idx = usize::try_from(index).map_err(|_| HyperscaleDasError::BitmapIndexOutOfRange {
            index,
            capacity: self.capacity_bits,
        })?;
        if idx >= self.capacity_bits {
            return Ok(BitmapBitUnsetProof::IndexOutOfCapacity {
                capacity_bits: self.capacity_bits as u64,
            });
        }
        let word_idx = idx / 64;
        let word = self.words[word_idx];
        if ((word >> (idx % 64)) & 1) != 0 {
            return Err(HyperscaleDasError::InvalidNonClaimProof(
                "bit is already set (claimed) in destination bitmap",
            ));
        }
        let mut leaves = Vec::with_capacity(self.words.len());
        for (wi, &w) in self.words.iter().enumerate() {
            leaves.push(hash_bitmap_word_leaf(wi as u64, w));
        }
        let word_merkle_path = merkle_path_padded(&leaves, word_idx)?;
        Ok(BitmapBitUnsetProof::WordProvenUnset {
            capacity_bits: self.capacity_bits as u64,
            num_words: self.words.len() as u64,
            word_index: word_idx as u64,
            word_value: word,
            word_merkle_path,
        })
    }

    /// Bounded wire serialization: `capacity_bits(u32) || words(le_u64...)`.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(4 + self.words.len() * 8);
        out.extend_from_slice(&(self.capacity_bits as u32).to_le_bytes());
        for w in &self.words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Strictly bounded wire decoder checking padding bits beyond `capacity_bits` are zero.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, HyperscaleDasError> {
        if bytes.len() < 4 {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: 4,
                actual: bytes.len(),
            });
        }
        let capacity_bits = u32::from_le_bytes(bytes[0..4].try_into().expect("4 bytes")) as usize;
        if capacity_bits == 0 || capacity_bits > MAX_TELEPORT_BITMAP_BITS {
            return Err(HyperscaleDasError::InvalidDimension(
                "decoded bitmap capacity_bits out of bounds",
            ));
        }
        let num_words = capacity_bits.div_ceil(64);
        let expected_len = 4 + num_words * 8;
        if bytes.len() != expected_len {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: expected_len,
                actual: bytes.len(),
            });
        }
        let mut words = Vec::with_capacity(num_words);
        let mut spent_count = 0u64;
        for i in 0..num_words {
            let off = 4 + i * 8;
            let w = u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes"));
            words.push(w);
            spent_count = spent_count.saturating_add(u64::from(w.count_ones()));
        }
        // Reject stray high bits beyond capacity_bits.
        let rem = capacity_bits % 64;
        if rem != 0 {
            let mask = !((1u64 << rem) - 1);
            if (words[num_words - 1] & mask) != 0 {
                return Err(HyperscaleDasError::InvalidDimension(
                    "non-zero padding bits in TeleportNullifierBitmap",
                ));
            }
        }
        Ok(Self {
            capacity_bits,
            words,
            spent_count,
        })
    }
}

/// Compose a shard's canonical `shard_state_root` from its accounts Merkle root,
/// outbound teleport outbox Merkle root, and third teleport/nullifier state root slot.
///
/// For unified 4-component production shard commitments binding BOTH `spent_nullifiers_root`
/// AND `inbound_claims_sum_root` (`C-03`), use [`compute_shard_state_root_v4`].
pub fn compute_shard_state_root(
    accounts_root: &[u8; 32],
    outbox_root: &[u8; 32],
    spent_nullifiers_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(SHARD_STATE_ROOT_DOMAIN);
    h.update(accounts_root);
    h.update(outbox_root);
    h.update(spent_nullifiers_root);
    h.finalize()
}

/// Combine a shard's destination `spent_nullifiers_root` (`VRNM_SPENT_MAP_ROOT_V3`) and
/// `inbound_claims_root` (`VRNM_INBOUND_SUM_ROOT_V4` / `VRNM_INBOUND_SUM_EMPTY_V4`) into a
/// single domain-separated sub-root (`C-03`), eliminating the 3rd-slot schema collision.
pub fn compute_nullifier_and_claims_root(
    spent_nullifiers_root: &[u8; 32],
    inbound_claims_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(SHARD_TELEPORT_STATE_DOMAIN);
    h.update(spent_nullifiers_root);
    h.update(inbound_claims_root);
    h.finalize()
}

/// Compose a shard's unified 4-component canonical `shard_state_root` binding:
/// 1. `accounts_root`,
/// 2. `outbox_root`,
/// 3. `spent_nullifiers_root` (required by `DestinationNonClaimProof`), AND
/// 4. `inbound_claims_root` (required by O(log N) `ForgedCumInMerkle`, `C-03`).
pub fn compute_shard_state_root_v4(
    accounts_root: &[u8; 32],
    outbox_root: &[u8; 32],
    spent_nullifiers_root: &[u8; 32],
    inbound_claims_root: &[u8; 32],
) -> [u8; 32] {
    let teleport_state_root =
        compute_nullifier_and_claims_root(spent_nullifiers_root, inbound_claims_root);
    compute_shard_state_root(accounts_root, outbox_root, &teleport_state_root)
}

/// Canonical root digest of an empty inbound-claims Merkle Sum Tree (`0` claims, `C-03`).
pub fn empty_inbound_claims_root() -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(INBOUND_SUM_EMPTY_DOMAIN);
    h.finalize()
}

/// Canonical left-complete Merkle Sum Tree height for `count` inbound claims (`0` if `count <= 1`).
#[inline]
pub const fn canonical_inbound_tree_height(count: u32) -> u8 {
    if count <= 1 {
        0
    } else {
        (64 - ((count as u64) - 1).leading_zeros()) as u8
    }
}

/// Leaf or internal node of a shard's canonical O(log N) inbound-claims Merkle Sum Tree (`C-03`).
///
/// Mirrors `DeltaSumNode` in `shard_fraud_proof.rs`, enabling `< 2.5 KB` fraud proofs for ANY
/// number of inbound teleport claims (`160,000+` per checkpoint at V3-B/V3-D throughput).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InboundClaimSumNode {
    pub hash: [u8; 32],
    pub sum: u128,
    pub count: u32,
    pub height: u8,
}

impl InboundClaimSumNode {
    /// Exact canonical wire length (`32 + 16 + 4 + 1 = 53 B`).
    pub const WIRE_LEN: usize = 53;

    pub fn to_bytes(&self) -> [u8; Self::WIRE_LEN] {
        let mut out = [0u8; Self::WIRE_LEN];
        out[0..32].copy_from_slice(&self.hash);
        out[32..48].copy_from_slice(&self.sum.to_le_bytes());
        out[48..52].copy_from_slice(&self.count.to_le_bytes());
        out[52] = self.height;
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, HyperscaleDasError> {
        if b.len() != Self::WIRE_LEN {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: Self::WIRE_LEN,
                actual: b.len(),
            });
        }
        let mut hash = [0u8; 32];
        hash.copy_from_slice(&b[0..32]);
        Ok(Self {
            hash,
            sum: u128::from_le_bytes(b[32..48].try_into().expect("16 bytes")),
            count: u32::from_le_bytes(b[48..52].try_into().expect("4 bytes")),
            height: b[52],
        })
    }
}

/// Canonical source-bound inbound teleport claim leaf committed in a destination shard's
/// `inbound_claims_root` Merkle Sum Tree (`R16-HIGH-11`).
///
/// Binds `(src_shard_id, src_checkpoint_seq, outbox_index, amount)` cryptographically into every
/// inbound claim leaf so a malicious destination shard cannot fabricate unbacked `cum_in` leaves.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InboundClaimLeaf {
    pub src_shard_id: u16,
    pub src_checkpoint_seq: u64,
    pub outbox_index: u64,
    pub amount: u128,
}

impl InboundClaimLeaf {
    pub const WIRE_LEN: usize = 2 + 8 + 8 + 16; // 34 bytes

    pub fn to_bytes(&self) -> [u8; Self::WIRE_LEN] {
        let mut out = [0u8; Self::WIRE_LEN];
        out[0..2].copy_from_slice(&self.src_shard_id.to_le_bytes());
        out[2..10].copy_from_slice(&self.src_checkpoint_seq.to_le_bytes());
        out[10..18].copy_from_slice(&self.outbox_index.to_le_bytes());
        out[18..34].copy_from_slice(&self.amount.to_le_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, HyperscaleDasError> {
        if b.len() != Self::WIRE_LEN {
            return Err(HyperscaleDasError::WireLengthMismatch {
                expected: Self::WIRE_LEN,
                actual: b.len(),
            });
        }
        Ok(Self {
            src_shard_id: u16::from_le_bytes([b[0], b[1]]),
            src_checkpoint_seq: u64::from_le_bytes(b[2..10].try_into().expect("8 bytes")),
            outbox_index: u64::from_le_bytes(b[10..18].try_into().expect("8 bytes")),
            amount: u128::from_le_bytes(b[18..34].try_into().expect("16 bytes")),
        })
    }
}

/// Domain-separated hash of source-bound inbound-claim leaf
/// `(leaf_index, src_shard_id, src_checkpoint_seq, outbox_index, amount)` (`R16-HIGH-11`).
pub fn hash_inbound_sum_leaf(leaf_index: u32, claim: &InboundClaimLeaf) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(INBOUND_SUM_LEAF_DOMAIN);
    h.update(&leaf_index.to_le_bytes());
    h.update(&claim.src_shard_id.to_le_bytes());
    h.update(&claim.src_checkpoint_seq.to_le_bytes());
    h.update(&claim.outbox_index.to_le_bytes());
    h.update(&claim.amount.to_le_bytes());
    h.finalize()
}

/// Domain-separated hash of an internal inbound-claims Merkle Sum Tree node.
pub fn hash_inbound_sum_internal(
    left: &InboundClaimSumNode,
    right: &InboundClaimSumNode,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(INBOUND_SUM_NODE_DOMAIN);
    h.update(&left.to_bytes());
    h.update(&right.to_bytes());
    h.finalize()
}

/// Domain-separated root hash of a non-empty inbound-claims Merkle Sum Tree.
pub fn hash_inbound_sum_root(root: &InboundClaimSumNode) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(INBOUND_SUM_ROOT_DOMAIN);
    h.update(&root.to_bytes());
    h.finalize()
}

/// Combine two child [`InboundClaimSumNode`]s into their canonical parent node.
pub fn combine_inbound_sum_nodes(
    left: &InboundClaimSumNode,
    right: &InboundClaimSumNode,
) -> InboundClaimSumNode {
    InboundClaimSumNode {
        hash: hash_inbound_sum_internal(left, right),
        sum: left.sum.wrapping_add(right.sum),
        count: left.count.saturating_add(right.count),
        height: left.height.max(right.height).saturating_add(1),
    }
}

/// Build all levels of the canonical left-complete source-bound inbound-claims Merkle Sum Tree (`R16-HIGH-11`).
pub fn build_inbound_sum_tree_levels(claims: &[InboundClaimLeaf]) -> Vec<Vec<InboundClaimSumNode>> {
    if claims.is_empty() {
        return Vec::new();
    }
    let mut levels: Vec<Vec<InboundClaimSumNode>> = Vec::new();
    let leaves: Vec<InboundClaimSumNode> = claims
        .iter()
        .enumerate()
        .map(|(i, claim)| InboundClaimSumNode {
            hash: hash_inbound_sum_leaf(i as u32, claim),
            sum: claim.amount,
            count: 1,
            height: 0,
        })
        .collect();
    levels.push(leaves);
    while levels.last().expect("non-empty").len() > 1 {
        let prev = levels.last().expect("non-empty");
        let mut next = Vec::with_capacity(prev.len().div_ceil(2));
        let mut idx = 0usize;
        while idx < prev.len() {
            if idx + 1 < prev.len() {
                next.push(combine_inbound_sum_nodes(&prev[idx], &prev[idx + 1]));
            } else {
                next.push(prev[idx]);
            }
            idx += 2;
        }
        levels.push(next);
    }
    levels
}

/// Extract a Merkle authentication path `(is_right_sibling, sibling_node)` from `levels`.
pub fn extract_inbound_sum_merkle_path(
    levels: &[Vec<InboundClaimSumNode>],
    start_level: usize,
    mut pos: usize,
) -> Vec<(bool, InboundClaimSumNode)> {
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

/// Walk an inbound-claims Merkle Sum Tree path from `cur` up to the root node, reporting overflow.
pub fn walk_inbound_sum_path(
    mut cur: InboundClaimSumNode,
    path: &[(bool, InboundClaimSumNode)],
) -> (InboundClaimSumNode, bool) {
    let mut overflowed = false;
    for &(is_right_sib, sib) in path {
        let (left, right) = if is_right_sib { (cur, sib) } else { (sib, cur) };
        if left.sum.checked_add(right.sum).is_none()
            || left.count.checked_add(right.count).is_none()
        {
            overflowed = true;
        }
        cur = combine_inbound_sum_nodes(&left, &right);
    }
    (cur, overflowed)
}

/// Compute the canonical O(log N) Merkle Sum Tree root over source-bound `claims` (`C-03`, `R16-HIGH-11`).
pub fn compute_inbound_claims_sum_root(claims: &[InboundClaimLeaf]) -> [u8; 32] {
    if claims.is_empty() {
        return empty_inbound_claims_root();
    }
    let levels = build_inbound_sum_tree_levels(claims);
    let root = levels.last().expect("non-empty")[0];
    hash_inbound_sum_root(&root)
}

/// Fold a variable-depth Merkle proof slice (`len <= MAX_TELEPORT_MERKLE_DEPTH`) using `hash_das_node`.
pub fn fold_merkle_path_slice(
    mut current: [u8; 32],
    mut index: usize,
    path: &[[u8; 32]],
) -> Result<[u8; 32], HyperscaleDasError> {
    if path.len() > MAX_TELEPORT_MERKLE_DEPTH {
        return Err(HyperscaleDasError::InvalidDimension(
            "merkle proof depth exceeds MAX_TELEPORT_MERKLE_DEPTH",
        ));
    }
    for sibling in path {
        current = if (index & 1) == 0 {
            hash_das_node(&current, sibling)
        } else {
            hash_das_node(sibling, &current)
        };
        index >>= 1;
    }
    if index != 0 {
        return Err(HyperscaleDasError::MerkleProofMismatch(
            "leaf index exceeds tree capacity for proof depth",
        ));
    }
    Ok(current)
}

/// Compute the expected binary Merkle depth for `count` leaves (`0` if `count <= 1`).
#[inline]
pub fn padded_merkle_depth(count: usize) -> Result<usize, HyperscaleDasError> {
    if count <= 1 {
        return Ok(0);
    }
    let pow2 = count
        .checked_next_power_of_two()
        .ok_or(HyperscaleDasError::ArithmeticOverflow("merkle next_power_of_two"))?;
    let depth = pow2.trailing_zeros() as usize;
    if depth > MAX_TELEPORT_MERKLE_DEPTH {
        return Err(HyperscaleDasError::InvalidDimension(
            "merkle leaf count exceeds 2^MAX_TELEPORT_MERKLE_DEPTH",
        ));
    }
    Ok(depth)
}

/// Compute a zero-padded power-of-two binary Merkle root over `leaves` (`leaves.len() >= 1`).
pub fn merkle_root_padded(leaves: &[[u8; 32]]) -> Result<[u8; 32], HyperscaleDasError> {
    if leaves.is_empty() {
        return Err(HyperscaleDasError::InvalidDimension(
            "merkle_root_padded requires at least one leaf",
        ));
    }
    let depth = padded_merkle_depth(leaves.len())?;
    let size = 1usize << depth;
    let mut level = vec![[0u8; 32]; size];
    level[..leaves.len()].copy_from_slice(leaves);
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            next.push(hash_das_node(&pair[0], &pair[1]));
        }
        level = next;
    }
    Ok(level[0])
}

/// Build a zero-padded power-of-two binary Merkle path for `index` in `leaves`.
pub fn merkle_path_padded(
    leaves: &[[u8; 32]],
    mut index: usize,
) -> Result<Vec<[u8; 32]>, HyperscaleDasError> {
    if leaves.is_empty() || index >= leaves.len() {
        return Err(HyperscaleDasError::InvalidDimension(
            "merkle_path_padded index out of range",
        ));
    }
    let depth = padded_merkle_depth(leaves.len())?;
    let size = 1usize << depth;
    let mut level = vec![[0u8; 32]; size];
    level[..leaves.len()].copy_from_slice(leaves);
    let mut path = Vec::with_capacity(depth);
    for _ in 0..depth {
        path.push(level[index ^ 1]);
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            next.push(hash_das_node(&pair[0], &pair[1]));
        }
        level = next;
        index >>= 1;
    }
    Ok(path)
}

pub fn hash_bitmap_word_leaf(word_idx: u64, word_value: u64) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(BITMAP_WORD_LEAF_DOMAIN);
    h.update(&word_idx.to_le_bytes());
    h.update(&word_value.to_le_bytes());
    h.finalize()
}

pub fn hash_bitmap_words_root(capacity_bits: u64, num_words: u64, tree_root: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(BITMAP_WORDS_ROOT_DOMAIN);
    h.update(&capacity_bits.to_le_bytes());
    h.update(&num_words.to_le_bytes());
    h.update(tree_root);
    h.finalize()
}

/// Cryptographic proof that a specific bit `index` is unset (`0`) inside a committed
/// [`TeleportNullifierBitmap::word_merkle_root`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BitmapBitUnsetProof {
    /// `index >= capacity_bits`, so the bitmap could never have marked `index` spent.
    IndexOutOfCapacity { capacity_bits: u64 },
    /// `index < capacity_bits` and the Merkle-authenticated 64-bit word has bit `index % 64 == 0`.
    WordProvenUnset {
        capacity_bits: u64,
        num_words: u64,
        word_index: u64,
        word_value: u64,
        word_merkle_path: Vec<[u8; 32]>,
    },
}

impl BitmapBitUnsetProof {
    /// Verify this bit-unset proof against `(expected_capacity_bits, expected_word_root)`.
    pub fn verify(
        &self,
        index: u64,
        expected_capacity_bits: u64,
        expected_word_root: &[u8; 32],
    ) -> Result<(), HyperscaleDasError> {
        if expected_capacity_bits == 0 || expected_capacity_bits > MAX_TELEPORT_BITMAP_BITS as u64 {
            return Err(HyperscaleDasError::InvalidNonClaimProof(
                "bitmap capacity_bits out of bounds",
            ));
        }
        match self {
            Self::IndexOutOfCapacity { capacity_bits } => {
                if *capacity_bits != expected_capacity_bits || index < expected_capacity_bits {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "IndexOutOfCapacity proof does not cover index",
                    ));
                }
                Ok(())
            }
            Self::WordProvenUnset {
                capacity_bits,
                num_words,
                word_index,
                word_value,
                word_merkle_path,
            } => {
                if *capacity_bits != expected_capacity_bits {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "bitmap capacity_bits mismatch",
                    ));
                }
                if index >= expected_capacity_bits {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "WordProvenUnset used for out-of-capacity index",
                    ));
                }
                let expected_num_words = expected_capacity_bits.div_ceil(64);
                if *num_words != expected_num_words {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "bitmap num_words mismatch",
                    ));
                }
                let expected_word_idx = index / 64;
                if *word_index != expected_word_idx {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "bitmap word_index mismatch",
                    ));
                }
                if ((*word_value >> (index % 64)) & 1) != 0 {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "destination bitmap bit is SET (teleport was already claimed)",
                    ));
                }
                let expected_depth = padded_merkle_depth(expected_num_words as usize)?;
                if word_merkle_path.len() != expected_depth {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "bitmap word_merkle_path depth mismatch",
                    ));
                }
                let leaf = hash_bitmap_word_leaf(*word_index, *word_value);
                let tree_root =
                    fold_merkle_path_slice(leaf, *word_index as usize, word_merkle_path)?;
                let computed = hash_bitmap_words_root(*capacity_bits, *num_words, &tree_root);
                if !ct_eq_32(&computed, expected_word_root) {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "bitmap word_merkle_root mismatch",
                    ));
                }
                Ok(())
            }
        }
    }
}

/// Canonical outbound teleport record committed inside a source shard's `outbox_root`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TeleportOutboxRecord {
    pub src_shard_id: u16,
    pub dst_shard_id: u16,
    pub src_checkpoint_seq: CheckpointSeq,
    pub src_timestamp_secs: u64,
    pub outbox_index: u64,
    pub sender: [u8; 32],
    pub recipient: [u8; 32],
    pub amount: u128,
}

impl TeleportOutboxRecord {
    /// Domain-separated SHA3-256 leaf digest for inclusion in `outbox_root`.
    pub fn hash_leaf(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(TELEPORT_OUTBOX_LEAF_DOMAIN);
        h.update(&self.src_shard_id.to_le_bytes());
        h.update(&self.dst_shard_id.to_le_bytes());
        h.update(&self.src_checkpoint_seq.0.to_le_bytes());
        h.update(&self.src_timestamp_secs.to_le_bytes());
        h.update(&self.outbox_index.to_le_bytes());
        h.update(&self.sender);
        h.update(&self.recipient);
        h.update(&self.amount.to_le_bytes());
        h.finalize()
    }

    /// Domain/shard/checkpoint/index-scoped canonical nullifier digest.
    pub fn nullifier_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(TELEPORT_NULLIFIER_DOMAIN);
        h.update(&self.src_shard_id.to_le_bytes());
        h.update(&self.dst_shard_id.to_le_bytes());
        h.update(&self.src_checkpoint_seq.0.to_le_bytes());
        h.update(&self.outbox_index.to_le_bytes());
        h.finalize()
    }

    /// Compute the canonical `outbox_root` directly from `(outbox_len, optional_tree_root)` (`R16-HIGH-11`).
    pub fn hash_outbox_root(outbox_len: u64, tree_root: Option<&[u8; 32]>) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(TELEPORT_OUTBOX_ROOT_DOMAIN);
        h.update(&outbox_len.to_le_bytes());
        if let Some(root) = tree_root {
            h.update(root);
        }
        h.finalize()
    }

    /// Compute the canonical `outbox_root` over a shard's ordered outbound teleport records.
    pub fn compute_outbox_root(records: &[Self]) -> Result<[u8; 32], HyperscaleDasError> {
        if records.is_empty() {
            return Ok(Self::hash_outbox_root(0, None));
        }
        let leaves: Vec<[u8; 32]> = records.iter().map(Self::hash_leaf).collect();
        let tree_root = merkle_root_padded(&leaves)?;
        Ok(Self::hash_outbox_root(records.len() as u64, Some(&tree_root)))
    }
}

/// Merkle inclusion proof authenticating a [`TeleportOutboxRecord`] inside a source shard's
/// `outbox_root` -> unified 4-component `shard_state_root` (`C-03`) -> [`GlobalCheckpointRoot::global_root`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TeleportOutboxInclusionProof {
    pub record: TeleportOutboxRecord,
    pub outbox_len: u64,
    pub outbox_merkle_path: Vec<[u8; 32]>,
    pub src_accounts_root: [u8; 32],
    pub src_spent_nullifiers_root: [u8; 32],
    pub src_inbound_claims_root: [u8; 32],
    pub src_shard_inclusion_proof: FractalShardInclusionProof,
}

impl TeleportOutboxInclusionProof {
    /// Construct an outbox inclusion proof for `records[record_pos]` anchored in a unified
    /// 4-component `compute_shard_state_root_v4` commitment (`C-03`).
    pub fn build(
        records: &[TeleportOutboxRecord],
        record_pos: usize,
        src_accounts_root: [u8; 32],
        src_spent_nullifiers_root: [u8; 32],
        src_inbound_claims_root: [u8; 32],
        src_shard_inclusion_proof: FractalShardInclusionProof,
    ) -> Result<Self, HyperscaleDasError> {
        let record = *records.get(record_pos).ok_or(
            HyperscaleDasError::InvalidOutboxProof("record_pos out of range"),
        )?;
        if record.outbox_index != record_pos as u64 {
            return Err(HyperscaleDasError::InvalidOutboxProof(
                "record.outbox_index must equal its positional index in outbox",
            ));
        }
        let leaves: Vec<[u8; 32]> = records.iter().map(TeleportOutboxRecord::hash_leaf).collect();
        let outbox_merkle_path = merkle_path_padded(&leaves, record_pos)?;
        Ok(Self {
            record,
            outbox_len: records.len() as u64,
            outbox_merkle_path,
            src_accounts_root,
            src_spent_nullifiers_root,
            src_inbound_claims_root,
            src_shard_inclusion_proof,
        })
    }

    /// Cryptographically verify that `self.record` is included in `src_global_ckpt` anchored
    /// at `expected_src_global_root`.
    pub fn verify(
        &self,
        src_global_ckpt: &GlobalCheckpointRoot,
        expected_src_global_root: &[u8; 32],
    ) -> Result<(), HyperscaleDasError> {
        if (self.record.src_shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(
                self.record.src_shard_id,
            ));
        }
        if (self.record.dst_shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(
                self.record.dst_shard_id,
            ));
        }
        if self.record.src_shard_id == self.record.dst_shard_id {
            return Err(HyperscaleDasError::SelfTeleportForbidden(
                self.record.src_shard_id,
            ));
        }
        if self.record.amount == 0 {
            return Err(HyperscaleDasError::InvalidOutboxProof(
                "teleport record amount must be > 0",
            ));
        }
        if self.outbox_len == 0 || self.record.outbox_index >= self.outbox_len {
            return Err(HyperscaleDasError::InvalidOutboxProof(
                "outbox_index out of bounds for outbox_len",
            ));
        }
        if self.src_shard_inclusion_proof.shard_id != self.record.src_shard_id {
            return Err(HyperscaleDasError::InvalidOutboxProof(
                "src_shard_inclusion_proof shard_id mismatch",
            ));
        }
        if self.record.src_checkpoint_seq != src_global_ckpt.checkpoint_seq
            || self.record.src_timestamp_secs != src_global_ckpt.timestamp_secs
        {
            return Err(HyperscaleDasError::InvalidOutboxProof(
                "teleport record checkpoint metadata disagrees with src_global_ckpt",
            ));
        }

        let expected_depth = padded_merkle_depth(self.outbox_len as usize)?;
        if self.outbox_merkle_path.len() != expected_depth {
            return Err(HyperscaleDasError::InvalidOutboxProof(
                "outbox_merkle_path depth mismatch",
            ));
        }
        let leaf = self.record.hash_leaf();
        let tree_root = fold_merkle_path_slice(
            leaf,
            self.record.outbox_index as usize,
            &self.outbox_merkle_path,
        )?;
        let mut h = Sha3_256::new();
        h.update(TELEPORT_OUTBOX_ROOT_DOMAIN);
        h.update(&self.outbox_len.to_le_bytes());
        h.update(&tree_root);
        let outbox_root = h.finalize();

        let expected_state_root = compute_shard_state_root_v4(
            &self.src_accounts_root,
            &outbox_root,
            &self.src_spent_nullifiers_root,
            &self.src_inbound_claims_root,
        );
        if !ct_eq_32(
            &expected_state_root,
            &self.src_shard_inclusion_proof.shard_state_root,
        ) {
            return Err(HyperscaleDasError::InvalidOutboxProof(
                "outbox_root does not match committed src shard_state_root",
            ));
        }

        self.src_shard_inclusion_proof
            .verify_against_checkpoint(src_global_ckpt, expected_src_global_root)
    }
}

/// One sorted entry in a destination shard's `spent_nullifiers` commitment tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpentBitmapMapEntry {
    pub src_shard_id: u16,
    pub src_checkpoint_seq: u64,
    pub capacity_bits: u64,
    pub word_merkle_root: [u8; 32],
}

impl SpentBitmapMapEntry {
    #[inline]
    pub const fn key(&self) -> (u16, u64) {
        (self.src_shard_id, self.src_checkpoint_seq)
    }

    pub fn hash_leaf(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(SPENT_MAP_ENTRY_DOMAIN);
        h.update(&self.src_shard_id.to_le_bytes());
        h.update(&self.src_checkpoint_seq.to_le_bytes());
        h.update(&self.capacity_bits.to_le_bytes());
        h.update(&self.word_merkle_root);
        h.finalize()
    }
}

pub fn hash_spent_map_root(len: u64, tree_root: Option<&[u8; 32]>) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(SPENT_MAP_ROOT_DOMAIN);
    h.update(&len.to_le_bytes());
    if let Some(root) = tree_root {
        h.update(root);
    }
    h.finalize()
}

/// Witness proving either key absence from a destination shard's sorted `spent_nullifiers` map
/// or bit `outbox_index == 0` in the matching bitmap entry (`CRIT-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DestinationNonClaimWitness {
    EmptySpentMap,
    KeyBeforeFirst {
        first_entry: SpentBitmapMapEntry,
        first_path: Vec<[u8; 32]>,
    },
    KeyAfterLast {
        last_entry: SpentBitmapMapEntry,
        last_path: Vec<[u8; 32]>,
    },
    KeyBetweenAdjacent {
        left_index: u64,
        left_entry: SpentBitmapMapEntry,
        left_path: Vec<[u8; 32]>,
        right_entry: SpentBitmapMapEntry,
        right_path: Vec<[u8; 32]>,
    },
    KeyPresentBitUnset {
        entry_index: u64,
        entry: SpentBitmapMapEntry,
        entry_path: Vec<[u8; 32]>,
        bit_unset_proof: BitmapBitUnsetProof,
    },
}

/// Complete cryptographic proof anchored in a post-TTL [`GlobalCheckpointRoot`] that
/// `(src_shard_id, src_checkpoint_seq, outbox_index)` was NEVER claimed on `dst_shard_id`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DestinationNonClaimProof {
    pub dst_shard_id: u16,
    pub spent_map_len: u64,
    pub witness: DestinationNonClaimWitness,
    pub dst_accounts_root: [u8; 32],
    pub dst_outbox_root: [u8; 32],
    pub dst_inbound_claims_root: [u8; 32],
    pub dst_shard_inclusion_proof: FractalShardInclusionProof,
}

impl DestinationNonClaimProof {
    /// Verify non-claim against `post_ttl_global_ckpt` anchored at `expected_post_ttl_global_root`.
    pub fn verify(
        &self,
        expected_dst_shard_id: u16,
        expected_src_shard_id: u16,
        expected_src_checkpoint_seq: CheckpointSeq,
        expected_outbox_index: u64,
        post_ttl_global_ckpt: &GlobalCheckpointRoot,
        expected_post_ttl_global_root: &[u8; 32],
    ) -> Result<(), HyperscaleDasError> {
        if self.dst_shard_id != expected_dst_shard_id {
            return Err(HyperscaleDasError::InvalidNonClaimProof(
                "non-claim proof dst_shard_id mismatch",
            ));
        }
        if self.dst_shard_inclusion_proof.shard_id != expected_dst_shard_id {
            return Err(HyperscaleDasError::InvalidNonClaimProof(
                "dst_shard_inclusion_proof shard_id mismatch",
            ));
        }
        let target_key = (expected_src_shard_id, expected_src_checkpoint_seq.0);

        let spent_nullifiers_root = match &self.witness {
            DestinationNonClaimWitness::EmptySpentMap => {
                if self.spent_map_len != 0 {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "EmptySpentMap requires spent_map_len == 0",
                    ));
                }
                hash_spent_map_root(0, None)
            }
            DestinationNonClaimWitness::KeyBeforeFirst {
                first_entry,
                first_path,
            } => {
                if self.spent_map_len == 0 || target_key >= first_entry.key() {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyBeforeFirst ordering violation",
                    ));
                }
                let expected_depth = padded_merkle_depth(self.spent_map_len as usize)?;
                if first_path.len() != expected_depth {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyBeforeFirst path depth mismatch",
                    ));
                }
                let tree_root = fold_merkle_path_slice(first_entry.hash_leaf(), 0, first_path)?;
                hash_spent_map_root(self.spent_map_len, Some(&tree_root))
            }
            DestinationNonClaimWitness::KeyAfterLast {
                last_entry,
                last_path,
            } => {
                if self.spent_map_len == 0 || target_key <= last_entry.key() {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyAfterLast ordering violation",
                    ));
                }
                let expected_depth = padded_merkle_depth(self.spent_map_len as usize)?;
                if last_path.len() != expected_depth {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyAfterLast path depth mismatch",
                    ));
                }
                let last_idx = (self.spent_map_len - 1) as usize;
                let tree_root =
                    fold_merkle_path_slice(last_entry.hash_leaf(), last_idx, last_path)?;
                hash_spent_map_root(self.spent_map_len, Some(&tree_root))
            }
            DestinationNonClaimWitness::KeyBetweenAdjacent {
                left_index,
                left_entry,
                left_path,
                right_entry,
                right_path,
            } => {
                let Some(right_index) = left_index.checked_add(1) else {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyBetweenAdjacent index overflow",
                    ));
                };
                if self.spent_map_len < 2 || right_index >= self.spent_map_len {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyBetweenAdjacent index out of bounds",
                    ));
                }
                if !(left_entry.key() < target_key && target_key < right_entry.key()) {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyBetweenAdjacent key ordering violation",
                    ));
                }
                let expected_depth = padded_merkle_depth(self.spent_map_len as usize)?;
                if left_path.len() != expected_depth || right_path.len() != expected_depth {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyBetweenAdjacent path depth mismatch",
                    ));
                }
                let root_left = fold_merkle_path_slice(
                    left_entry.hash_leaf(),
                    *left_index as usize,
                    left_path,
                )?;
                let root_right = fold_merkle_path_slice(
                    right_entry.hash_leaf(),
                    right_index as usize,
                    right_path,
                )?;
                if !ct_eq_32(&root_left, &root_right) {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyBetweenAdjacent roots do not match",
                    ));
                }
                hash_spent_map_root(self.spent_map_len, Some(&root_left))
            }
            DestinationNonClaimWitness::KeyPresentBitUnset {
                entry_index,
                entry,
                entry_path,
                bit_unset_proof,
            } => {
                if self.spent_map_len == 0 || *entry_index >= self.spent_map_len {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyPresentBitUnset entry_index out of bounds",
                    ));
                }
                if entry.key() != target_key {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyPresentBitUnset key mismatch",
                    ));
                }
                bit_unset_proof.verify(
                    expected_outbox_index,
                    entry.capacity_bits,
                    &entry.word_merkle_root,
                )?;
                let expected_depth = padded_merkle_depth(self.spent_map_len as usize)?;
                if entry_path.len() != expected_depth {
                    return Err(HyperscaleDasError::InvalidNonClaimProof(
                        "KeyPresentBitUnset path depth mismatch",
                    ));
                }
                let tree_root = fold_merkle_path_slice(
                    entry.hash_leaf(),
                    *entry_index as usize,
                    entry_path,
                )?;
                hash_spent_map_root(self.spent_map_len, Some(&tree_root))
            }
        };

        let expected_dst_state_root = compute_shard_state_root_v4(
            &self.dst_accounts_root,
            &self.dst_outbox_root,
            &spent_nullifiers_root,
            &self.dst_inbound_claims_root,
        );
        if !ct_eq_32(
            &expected_dst_state_root,
            &self.dst_shard_inclusion_proof.shard_state_root,
        ) {
            return Err(HyperscaleDasError::InvalidNonClaimProof(
                "spent_nullifiers_root does not match committed dst shard_state_root",
            ));
        }

        self.dst_shard_inclusion_proof
            .verify_against_checkpoint(post_ttl_global_ckpt, expected_post_ttl_global_root)
    }
}

/// Retention and incremental Merkle root cache metadata for one active spent-nullifier bitmap (H-05).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SpentBitmapMeta {
    src_timestamp_secs: u64,
    src_pause_secs: u64,
    cached_word_root: Option<[u8; 32]>,
}

/// Per-shard strictly GROSS `Delta_out` Supply Turnstile state (Blueprint v3 section 3.2).
///
/// Never subtracts self-reported `Delta_in`: `cum_out(C) - cum_out(C-1) <= TurnstileCap(s, C-1)`.
/// Enforces monotonic `minted`, `burned`, `cum_out`, `cum_in`, `cum_refunded`, exact staged
/// accounting reconciliation across checkpoint transitions, EIP-1559 exponential fee ramp above
/// 50% utilization, 20% per-account sub-cap, `T_maturity = 64 s` matured teleport windows,
/// domain/shard-scoped dynamically sized & pruned anti-replay bitmaps (H-05), pause-adjusted
/// GlassBreak refund retention (M-01), and unified 4-component inbound-claims sum-tree roots (C-03).
#[derive(Debug, Clone)]
pub struct ShardTurnstileState {
    pub shard_id: u16,
    pub prev_checkpoint_seq: CheckpointSeq,
    pub prev_supply: FractalSupplyVectorV3,
    pub shard_total_bond: u128,
    pub gross_out_this_ckpt: u128,
    pub staged_in_this_ckpt: u128,
    pub staged_refunded_this_ckpt: u128,
    pub per_account_out_this_ckpt: BTreeMap<[u8; 32], u128>,
    pub frozen: bool,
    /// Cumulative GlassBreak freeze-pause duration observed by this shard (M-01).
    pub cumulative_freeze_paused_secs: u64,
    bitmap_capacity_bits: usize,
    /// Domain/shard-scoped spent inbound teleport bitmaps keyed by `(src_shard_id, src_checkpoint_seq)`.
    pub spent_nullifiers: BTreeMap<(u16, u64), TeleportNullifierBitmap>,
    spent_nullifiers_meta: BTreeMap<(u16, u64), SpentBitmapMeta>,
    /// Checkpoint-scoped refunded outbound outbox bitmaps keyed by `src_checkpoint_seq`.
    pub refunded_outbox_bitmaps: BTreeMap<u64, TeleportNullifierBitmap>,
    refunded_outbox_meta: BTreeMap<u64, (u64, u64)>,
    /// Verified source-bound inbound teleport claims accumulated in the current checkpoint (`C-03`, `R16-HIGH-11`).
    pub inbound_claims_this_ckpt: Vec<InboundClaimLeaf>,
}

impl ShardTurnstileState {
    /// Initialize a shard turnstile anchored at `initial_ckpt` with bounded nullifier bitmaps.
    pub fn new(
        shard_id: u16,
        initial_ckpt: CheckpointSeq,
        initial_supply: FractalSupplyVectorV3,
        shard_total_bond: u128,
        bitmap_capacity_bits: usize,
    ) -> Result<Self, HyperscaleDasError> {
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        if bitmap_capacity_bits == 0 || bitmap_capacity_bits > MAX_TELEPORT_BITMAP_BITS {
            return Err(HyperscaleDasError::InvalidDimension(
                "bitmap capacity_bits must be in 1..=1_638_400",
            ));
        }
        initial_supply.check_local_conservation(shard_id)?;
        if initial_supply.cum_refunded > initial_supply.cum_out {
            return Err(HyperscaleDasError::RefundExceedsOutboundSupply {
                projected_refunded: initial_supply.cum_refunded,
                cum_out: initial_supply.cum_out,
            });
        }
        Ok(Self {
            shard_id,
            prev_checkpoint_seq: initial_ckpt,
            prev_supply: initial_supply,
            shard_total_bond,
            gross_out_this_ckpt: 0,
            staged_in_this_ckpt: 0,
            staged_refunded_this_ckpt: 0,
            per_account_out_this_ckpt: BTreeMap::new(),
            frozen: false,
            cumulative_freeze_paused_secs: 0,
            bitmap_capacity_bits,
            spent_nullifiers: BTreeMap::new(),
            spent_nullifiers_meta: BTreeMap::new(),
            refunded_outbox_bitmaps: BTreeMap::new(),
            refunded_outbox_meta: BTreeMap::new(),
            inbound_claims_this_ckpt: Vec::new(),
        })
    }

    /// Compute this shard's O(log N) Merkle Sum Tree root over source-bound `inbound_claims_this_ckpt` (`C-03`, `R16-HIGH-11`).
    pub fn inbound_claims_root(&self) -> [u8; 32] {
        compute_inbound_claims_sum_root(&self.inbound_claims_this_ckpt)
    }

    /// Compute this shard's unified 4-component canonical `shard_state_root` (`C-03`).
    pub fn compute_state_root(
        &self,
        accounts_root: &[u8; 32],
        outbox_root: &[u8; 32],
    ) -> Result<[u8; 32], HyperscaleDasError> {
        let spent_root = self.spent_nullifiers_root()?;
        let claims_root = self.inbound_claims_root();
        Ok(compute_shard_state_root_v4(
            accounts_root,
            outbox_root,
            &spent_root,
            &claims_root,
        ))
    }

    /// Prune spent-nullifier and refunded-outbox bitmaps whose pause-adjusted retention horizon
    /// (`src_timestamp_secs + BITMAP_RETENTION_SECS + pause_elapsed`) is strictly `< now_secs` (H-05, M-01).
    pub fn prune_expired_nullifiers(
        &mut self,
        now_secs: u64,
        current_freeze_paused_secs: u64,
    ) -> usize {
        if current_freeze_paused_secs > self.cumulative_freeze_paused_secs {
            self.cumulative_freeze_paused_secs = current_freeze_paused_secs;
        }
        let effective_pause = self.cumulative_freeze_paused_secs;
        let expired_spent: Vec<(u16, u64)> = self
            .spent_nullifiers_meta
            .iter()
            .filter_map(|(&k, meta)| {
                let pause_ext = effective_pause.saturating_sub(meta.src_pause_secs);
                let retention_end = meta
                    .src_timestamp_secs
                    .saturating_add(BITMAP_RETENTION_SECS)
                    .saturating_add(pause_ext);
                if now_secs > retention_end {
                    Some(k)
                } else {
                    None
                }
            })
            .collect();
        let mut pruned = 0usize;
        for k in expired_spent {
            self.spent_nullifiers_meta.remove(&k);
            if self.spent_nullifiers.remove(&k).is_some() {
                pruned += 1;
            }
        }
        let expired_refunds: Vec<u64> = self
            .refunded_outbox_meta
            .iter()
            .filter_map(|(&k, &(src_ts, src_pause))| {
                let pause_ext = effective_pause.saturating_sub(src_pause);
                let retention_end = src_ts
                    .saturating_add(BITMAP_RETENTION_SECS)
                    .saturating_add(pause_ext);
                if now_secs > retention_end {
                    Some(k)
                } else {
                    None
                }
            })
            .collect();
        for k in expired_refunds {
            self.refunded_outbox_meta.remove(&k);
            self.refunded_outbox_bitmaps.remove(&k);
        }
        pruned
    }

    /// Incrementally refresh cached per-bitmap `word_merkle_root`s ONLY for dirty entries (H-05)
    /// and return the current `spent_nullifiers_root`.
    pub fn refresh_spent_nullifiers_cache(&mut self) -> Result<[u8; 32], HyperscaleDasError> {
        for (&key, bm) in &self.spent_nullifiers {
            let needs_recompute = self
                .spent_nullifiers_meta
                .get(&key)
                .map_or(true, |m| m.cached_word_root.is_none());
            if needs_recompute {
                let root = bm.word_merkle_root()?;
                if let Some(meta) = self.spent_nullifiers_meta.get_mut(&key) {
                    meta.cached_word_root = Some(root);
                }
            }
        }
        self.spent_nullifiers_root()
    }

    /// Compute the sorted Merkle commitment root over this shard's `spent_nullifiers` map,
    /// reusing cached per-bitmap `word_merkle_root`s for all unmodified bitmaps (H-05).
    pub fn spent_nullifiers_root(&self) -> Result<[u8; 32], HyperscaleDasError> {
        if self.spent_nullifiers.is_empty() {
            return Ok(hash_spent_map_root(0, None));
        }
        if self.spent_nullifiers.len() > MAX_ACTIVE_SPENT_BITMAP_ENTRIES {
            return Err(HyperscaleDasError::InvalidDimension(
                "spent_nullifiers exceeds MAX_ACTIVE_SPENT_BITMAP_ENTRIES (prune expired bitmaps)",
            ));
        }
        let mut leaves = Vec::with_capacity(self.spent_nullifiers.len());
        for (&(src_shard_id, src_checkpoint_seq), bm) in &self.spent_nullifiers {
            let word_merkle_root = match self
                .spent_nullifiers_meta
                .get(&(src_shard_id, src_checkpoint_seq))
                .and_then(|m| m.cached_word_root)
            {
                Some(cached) => cached,
                None => bm.word_merkle_root()?,
            };
            let entry = SpentBitmapMapEntry {
                src_shard_id,
                src_checkpoint_seq,
                capacity_bits: bm.capacity_bits() as u64,
                word_merkle_root,
            };
            leaves.push(entry.hash_leaf());
        }
        let tree_root = merkle_root_padded(&leaves)?;
        Ok(hash_spent_map_root(
            self.spent_nullifiers.len() as u64,
            Some(&tree_root),
        ))
    }

    /// Build a [`DestinationNonClaimProof`] proving `(src_shard_id, src_checkpoint_seq, outbox_index)`
    /// has NOT been claimed on this destination shard (`self.shard_id`).
    pub fn build_non_claim_proof(
        &self,
        src_shard_id: u16,
        src_checkpoint_seq: CheckpointSeq,
        outbox_index: u64,
        dst_accounts_root: [u8; 32],
        dst_outbox_root: [u8; 32],
        dst_shard_inclusion_proof: FractalShardInclusionProof,
    ) -> Result<DestinationNonClaimProof, HyperscaleDasError> {
        let dst_inbound_claims_root = self.inbound_claims_root();
        let entries: Vec<SpentBitmapMapEntry> = self
            .spent_nullifiers
            .iter()
            .map(|(&(s, seq), bm)| {
                let word_merkle_root = match self
                    .spent_nullifiers_meta
                    .get(&(s, seq))
                    .and_then(|m| m.cached_word_root)
                {
                    Some(cached) => cached,
                    None => bm.word_merkle_root()?,
                };
                Ok(SpentBitmapMapEntry {
                    src_shard_id: s,
                    src_checkpoint_seq: seq,
                    capacity_bits: bm.capacity_bits() as u64,
                    word_merkle_root,
                })
            })
            .collect::<Result<_, HyperscaleDasError>>()?;
        let spent_map_len = entries.len() as u64;
        if entries.is_empty() {
            return Ok(DestinationNonClaimProof {
                dst_shard_id: self.shard_id,
                spent_map_len: 0,
                witness: DestinationNonClaimWitness::EmptySpentMap,
                dst_accounts_root,
                dst_outbox_root,
                dst_inbound_claims_root,
                dst_shard_inclusion_proof,
            });
        }

        let leaves: Vec<[u8; 32]> = entries.iter().map(SpentBitmapMapEntry::hash_leaf).collect();
        let target_key = (src_shard_id, src_checkpoint_seq.0);
        let witness = match entries.binary_search_by_key(&target_key, SpentBitmapMapEntry::key) {
            Ok(pos) => {
                let bm = self
                    .spent_nullifiers
                    .get(&target_key)
                    .expect("present in BTreeMap");
                let bit_unset_proof = bm.prove_bit_unset(outbox_index)?;
                let entry_path = merkle_path_padded(&leaves, pos)?;
                DestinationNonClaimWitness::KeyPresentBitUnset {
                    entry_index: pos as u64,
                    entry: entries[pos],
                    entry_path,
                    bit_unset_proof,
                }
            }
            Err(0) => DestinationNonClaimWitness::KeyBeforeFirst {
                first_entry: entries[0],
                first_path: merkle_path_padded(&leaves, 0)?,
            },
            Err(pos) if pos == entries.len() => DestinationNonClaimWitness::KeyAfterLast {
                last_entry: entries[entries.len() - 1],
                last_path: merkle_path_padded(&leaves, entries.len() - 1)?,
            },
            Err(pos) => DestinationNonClaimWitness::KeyBetweenAdjacent {
                left_index: (pos - 1) as u64,
                left_entry: entries[pos - 1],
                left_path: merkle_path_padded(&leaves, pos - 1)?,
                right_entry: entries[pos],
                right_path: merkle_path_padded(&leaves, pos)?,
            },
        };

        Ok(DestinationNonClaimProof {
            dst_shard_id: self.shard_id,
            spent_map_len,
            witness,
            dst_accounts_root,
            dst_outbox_root,
            dst_inbound_claims_root,
            dst_shard_inclusion_proof,
        })
    }

    /// Exact Blueprint v3 strictly GROSS outbound `TurnstileCap(s, C - 1)`:
    /// `min(L_s / 10, max(min(100 VRNM, L_s / 10), ShardTotalBond_s))`,
    /// where `L_s = express(C - 1) + shielded(C - 1)`.
    pub fn gross_turnstile_cap(&self) -> Result<u128, HyperscaleDasError> {
        let liquid = self
            .prev_supply
            .express
            .checked_add(self.prev_supply.shielded)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("liquid L_s"))?;
        let ten_pct = liquid / 10;
        let floor = TURNSTILE_FLOOR_VERN.min(ten_pct);
        let bond_or_floor = floor.max(self.shard_total_bond);
        Ok(ten_pct.min(bond_or_floor))
    }

    /// Per-account sub-cap per checkpoint (`20%` of [`Self::gross_turnstile_cap`]).
    pub fn per_account_sub_cap(&self) -> Result<u128, HyperscaleDasError> {
        let cap = self.gross_turnstile_cap()?;
        let sub = cap
            .checked_mul(TURNSTILE_PER_ACCOUNT_SUBCAP_BPS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("per_account_sub_cap"))?
            / HYPERSCALE_BPS_DENOM;
        Ok(if cap > 0 && sub == 0 { 1 } else { sub })
    }

    /// Compute the EIP-1559 exponential fee multiplier in basis points (`10_000` = `1.0x`)
    /// for a gross outflow `projected_gross_out` against `cap`:
    /// - `<= 50%` of cap: `10_000 bps` (`1x`)
    /// - Above `50%`: doubles every `~8.33%` slice up to `64x` (`640_000 bps`) at `100%`.
    pub fn fee_multiplier_bps(projected_gross_out: u128, cap: u128) -> u64 {
        if cap == 0 || projected_gross_out <= cap / 2 {
            return 10_000;
        }
        let excess = projected_gross_out.saturating_sub(cap / 2);
        let half = (cap / 2).max(1);
        // Scale excess / half into 0..=6 doublings (2^6 = 64x).
        let steps = ((excess.saturating_mul(6)) / half).min(6) as u32;
        10_000u64.saturating_mul(1u64 << steps)
    }

    /// Record an outbound teleport within the current checkpoint, enforcing strictly GROSS
    /// `TurnstileCap` and the 20% per-account sub-cap. Returns the EIP-1559 fee multiplier (bps).
    pub fn record_outbound_teleport(
        &mut self,
        sender: [u8; 32],
        amount: u128,
    ) -> Result<u64, HyperscaleDasError> {
        if self.frozen {
            return Err(HyperscaleDasError::ShardFrozen(self.shard_id));
        }
        if amount == 0 {
            return Err(HyperscaleDasError::InvalidDimension(
                "outbound teleport amount must be > 0",
            ));
        }
        let cap = self.gross_turnstile_cap()?;
        let next_gross = self
            .gross_out_this_ckpt
            .checked_add(amount)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("gross_out_this_ckpt"))?;
        if next_gross > cap {
            return Err(HyperscaleDasError::TurnstileCapExceeded {
                delta_out: next_gross,
                cap,
            });
        }

        let sub_cap = self.per_account_sub_cap()?;
        let cur_acct = self
            .per_account_out_this_ckpt
            .get(&sender)
            .copied()
            .unwrap_or(0);
        let next_acct = cur_acct
            .checked_add(amount)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("account_out"))?;
        if next_acct > sub_cap {
            return Err(HyperscaleDasError::AccountSubCapExceeded {
                account_out: next_acct,
                sub_cap,
            });
        }

        self.gross_out_this_ckpt = next_gross;
        self.per_account_out_this_ckpt.insert(sender, next_acct);
        Ok(Self::fee_multiplier_bps(next_gross, cap))
    }

    /// Validate and commit a checkpoint transition (`C - 1 -> C`) enforcing:
    /// 1. Contiguous `CheckpointSeq`,
    /// 2. Deficit-free local conservation,
    /// 3. Strictly monotonic `minted`, `burned`, `cum_out`, `cum_in`, and `cum_refunded` (`HIGH-01`),
    /// 4. Strictly GROSS `cum_out(C) - cum_out(C - 1) <= TurnstileCap(s, C - 1)` (ignoring `Delta_in`!),
    /// 5. Exact reconciliation with `gross_out_this_ckpt`, `staged_in_this_ckpt`, and
    ///    `staged_refunded_this_ckpt`, and `cum_refunded <= cum_out`.
    pub fn apply_checkpoint_transition(
        &mut self,
        next_ckpt: CheckpointSeq,
        next_supply: FractalSupplyVectorV3,
        next_bond: u128,
    ) -> Result<(), HyperscaleDasError> {
        if self.frozen {
            return Err(HyperscaleDasError::ShardFrozen(self.shard_id));
        }
        let expected_seq = self
            .prev_checkpoint_seq
            .0
            .checked_add(1)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("checkpoint_seq"))?;
        if next_ckpt.0 != expected_seq {
            return Err(HyperscaleDasError::NonContiguousCheckpoint {
                expected: expected_seq,
                actual: next_ckpt.0,
            });
        }
        next_supply.check_local_conservation(self.shard_id)?;

        if next_supply.minted < self.prev_supply.minted {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "minted decreased across checkpoints",
            ));
        }
        if next_supply.burned < self.prev_supply.burned {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "burned decreased across checkpoints",
            ));
        }
        if next_supply.cum_out < self.prev_supply.cum_out {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "cum_out decreased across checkpoints",
            ));
        }
        if next_supply.cum_in < self.prev_supply.cum_in {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "cum_in decreased across checkpoints",
            ));
        }
        if next_supply.cum_refunded < self.prev_supply.cum_refunded {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "cum_refunded decreased across checkpoints",
            ));
        }
        if next_supply.cum_refunded > next_supply.cum_out {
            return Err(HyperscaleDasError::RefundExceedsOutboundSupply {
                projected_refunded: next_supply.cum_refunded,
                cum_out: next_supply.cum_out,
            });
        }

        // R2-CRIT-02: Strictly GROSS Delta_out cap (NEVER subtract Delta_in!).
        let delta_out = next_supply.cum_out - self.prev_supply.cum_out;
        let cap = self.gross_turnstile_cap()?;
        if delta_out > cap {
            return Err(HyperscaleDasError::TurnstileCapExceeded { delta_out, cap });
        }
        if delta_out != self.gross_out_this_ckpt {
            return Err(HyperscaleDasError::TurnstileAccountingMismatch {
                field: "delta_out",
                expected: self.gross_out_this_ckpt,
                claimed: delta_out,
            });
        }
        let delta_in = next_supply.cum_in - self.prev_supply.cum_in;
        if delta_in != self.staged_in_this_ckpt {
            return Err(HyperscaleDasError::TurnstileAccountingMismatch {
                field: "delta_in",
                expected: self.staged_in_this_ckpt,
                claimed: delta_in,
            });
        }
        let delta_refunded = next_supply.cum_refunded - self.prev_supply.cum_refunded;
        if delta_refunded != self.staged_refunded_this_ckpt {
            return Err(HyperscaleDasError::TurnstileAccountingMismatch {
                field: "delta_refunded",
                expected: self.staged_refunded_this_ckpt,
                claimed: delta_refunded,
            });
        }

        self.prev_checkpoint_seq = next_ckpt;
        self.prev_supply = next_supply;
        self.shard_total_bond = next_bond;
        self.gross_out_this_ckpt = 0;
        self.staged_in_this_ckpt = 0;
        self.staged_refunded_this_ckpt = 0;
        self.per_account_out_this_ckpt.clear();
        self.inbound_claims_this_ckpt.clear();
        let _ = self.refresh_spent_nullifiers_cache();
        Ok(())
    }

    /// Claim an incoming matured teleport on destination shard `self.shard_id` (`CRIT-02`), enforcing:
    /// - `src_shard_id != self.shard_id` and `dst_shard_id == self.shard_id`,
    /// - `now >= src_timestamp_secs + T_MATURITY_SECS` (`64 s`) and `now <= src_timestamp_secs + MAX_TELEPORT_TTL_SECS` (`512 s`),
    /// - Authenticated `matured_global_ckpt` (verified against `expected_matured_global_root`) with
    ///   `matured_global_ckpt.timestamp_secs >= matures_at` and `checkpoint_seq >= self.prev_checkpoint_seq`,
    /// - Neither `src_shard_id` nor `self.shard_id` is frozen in `matured_global_ckpt` (or `src_global_ckpt`),
    /// - Real Merkle outbox inclusion proof authenticated against `expected_src_global_root`,
    /// - Domain/shard/checkpoint-scoped anti-replay nullifier `(src_shard_id, src_checkpoint_seq, outbox_index)`,
    /// - Atomic check-before-burn staging into `self.staged_in_this_ckpt` (never mutates `prev_supply`).
    #[allow(clippy::too_many_arguments)]
    pub fn claim_matured_teleport(
        &mut self,
        outbox_proof: &TeleportOutboxInclusionProof,
        src_global_ckpt: &GlobalCheckpointRoot,
        expected_src_global_root: &[u8; 32],
        matured_global_ckpt: &GlobalCheckpointRoot,
        matured_ckpt_proof: &FractalShardInclusionProof,
        expected_matured_global_root: &[u8; 32],
        now_secs: u64,
    ) -> Result<u128, HyperscaleDasError> {
        if self.frozen {
            return Err(HyperscaleDasError::ShardFrozen(self.shard_id));
        }
        let rec = outbox_proof.record;
        if rec.src_shard_id == self.shard_id {
            return Err(HyperscaleDasError::SelfTeleportForbidden(self.shard_id));
        }
        if rec.dst_shard_id != self.shard_id {
            return Err(HyperscaleDasError::WrongDestinationShard {
                expected: self.shard_id,
                actual: rec.dst_shard_id,
            });
        }
        if rec.amount == 0 {
            return Err(HyperscaleDasError::InvalidDimension(
                "claim amount must be > 0",
            ));
        }

        let matures_at = rec
            .src_timestamp_secs
            .checked_add(T_MATURITY_SECS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("matures_at"))?;
        if now_secs < matures_at {
            return Err(HyperscaleDasError::TeleportNotMatured {
                now: now_secs,
                matures_at,
            });
        }
        let expires_at = rec
            .src_timestamp_secs
            .checked_add(MAX_TELEPORT_TTL_SECS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("expires_at"))?;
        if now_secs > expires_at {
            return Err(HyperscaleDasError::TeleportExpired {
                now: now_secs,
                expired_at: expires_at,
            });
        }

        // CRIT-02: Authenticate matured_global_ckpt metadata + frozen_shard_bitmap against trusted root
        // and reject stale pre-freeze / pre-maturity checkpoints.
        matured_ckpt_proof
            .verify_against_checkpoint(matured_global_ckpt, expected_matured_global_root)?;
        if matured_global_ckpt.checkpoint_seq.0 < self.prev_checkpoint_seq.0
            || matured_global_ckpt.timestamp_secs < matures_at
        {
            return Err(HyperscaleDasError::StaleCheckpoint {
                required_min_seq: self.prev_checkpoint_seq.0,
                required_min_ts: matures_at,
                actual_seq: matured_global_ckpt.checkpoint_seq.0,
                actual_ts: matured_global_ckpt.timestamp_secs,
            });
        }
        if src_global_ckpt.checkpoint_seq.0 > matured_global_ckpt.checkpoint_seq.0
            || src_global_ckpt.timestamp_secs > matured_global_ckpt.timestamp_secs
        {
            return Err(HyperscaleDasError::StaleCheckpoint {
                required_min_seq: src_global_ckpt.checkpoint_seq.0,
                required_min_ts: src_global_ckpt.timestamp_secs,
                actual_seq: matured_global_ckpt.checkpoint_seq.0,
                actual_ts: matured_global_ckpt.timestamp_secs,
            });
        }
        // R15-HIGH-01: Reject future-dated checkpoints relative to `now_secs` so a future
        // checkpoint timestamp cannot prematurely prune active nullifier/refund bitmaps.
        if matured_global_ckpt.timestamp_secs > now_secs {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "matured_global_ckpt timestamp exceeds now_secs",
            ));
        }
        if matured_global_ckpt.is_shard_frozen(self.shard_id)? {
            return Err(HyperscaleDasError::ShardFrozen(self.shard_id));
        }
        if matured_global_ckpt.is_shard_frozen(rec.src_shard_id)?
            || src_global_ckpt.is_shard_frozen(rec.src_shard_id)?
        {
            return Err(HyperscaleDasError::ShardFrozen(rec.src_shard_id));
        }

        // Verify real Merkle outbox inclusion proof against expected_src_global_root.
        outbox_proof.verify(src_global_ckpt, expected_src_global_root)?;

        // H-05: Size new bitmaps dynamically to outbox_proof.outbox_len (never over-allocating
        // 200 KiB for 1-teleport checkpoints) while capping to self.bitmap_capacity_bits.
        let dynamic_cap = usize::try_from(outbox_proof.outbox_len).map_err(|_| {
            HyperscaleDasError::BitmapIndexOutOfRange {
                index: rec.outbox_index,
                capacity: self.bitmap_capacity_bits,
            }
        })?;
        if dynamic_cap == 0 || dynamic_cap > self.bitmap_capacity_bits {
            return Err(HyperscaleDasError::BitmapIndexOutOfRange {
                index: rec.outbox_index,
                capacity: self.bitmap_capacity_bits,
            });
        }

        // Complete all checked arithmetic BEFORE mutating any bitmap.
        let next_staged_in = self
            .staged_in_this_ckpt
            .checked_add(rec.amount)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("staged_in_this_ckpt"))?;
        let projected_cum_in = self
            .prev_supply
            .cum_in
            .checked_add(next_staged_in)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("projected cum_in"))?;

        let scope_key = (rec.src_shard_id, rec.src_checkpoint_seq.0);
        if let Some(bm) = self.spent_nullifiers.get(&scope_key) {
            if bm.is_set(rec.outbox_index)? {
                return Err(HyperscaleDasError::ScopedTeleportNullifierReplayed {
                    src_shard_id: rec.src_shard_id,
                    src_checkpoint_seq: rec.src_checkpoint_seq.0,
                    outbox_index: rec.outbox_index,
                });
            }
        } else if rec.outbox_index >= dynamic_cap as u64 {
            return Err(HyperscaleDasError::BitmapIndexOutOfRange {
                index: rec.outbox_index,
                capacity: dynamic_cap,
            });
        }

        // H-05 & R15-HIGH-01: Prune pause-adjusted expired bitmaps strictly up to
        // `now_secs.min(matured_global_ckpt.timestamp_secs)` before inserting any new entry,
        // and enforce the active entry cap (< 2^21) so spent_nullifiers_root() can never OOM or brick.
        let _ = self.prune_expired_nullifiers(
            now_secs.min(matured_global_ckpt.timestamp_secs),
            matured_global_ckpt.cumulative_freeze_paused_secs,
        );
        let inserting_new = !self.spent_nullifiers.contains_key(&scope_key);
        if inserting_new && self.spent_nullifiers.len() >= MAX_ACTIVE_SPENT_BITMAP_ENTRIES {
            return Err(HyperscaleDasError::InvalidDimension(
                "spent_nullifiers active retention cap reached",
            ));
        }

        // Atomic state mutation only after every check and arithmetic guard succeeds.
        let bm = match self.spent_nullifiers.get_mut(&scope_key) {
            Some(existing) => existing,
            None => {
                let fresh = TeleportNullifierBitmap::new(dynamic_cap)?;
                self.spent_nullifiers.entry(scope_key).or_insert(fresh)
            }
        };
        bm.mark_spent(rec.outbox_index).map_err(|e| match e {
            HyperscaleDasError::TeleportNullifierReplayed(idx) => {
                HyperscaleDasError::ScopedTeleportNullifierReplayed {
                    src_shard_id: rec.src_shard_id,
                    src_checkpoint_seq: rec.src_checkpoint_seq.0,
                    outbox_index: idx,
                }
            }
            other => other,
        })?;
        // Cache word_merkle_root incrementally for small bitmaps or invalidate for lazy batch refresh.
        let cached_word_root = if bm.capacity_bits() <= 4_096 {
            bm.word_merkle_root().ok()
        } else {
            None
        };
        self.spent_nullifiers_meta.insert(
            scope_key,
            SpentBitmapMeta {
                src_timestamp_secs: rec.src_timestamp_secs,
                src_pause_secs: src_global_ckpt.cumulative_freeze_paused_secs,
                cached_word_root,
            },
        );
        self.staged_in_this_ckpt = next_staged_in;
        self.inbound_claims_this_ckpt.push(InboundClaimLeaf {
            src_shard_id: rec.src_shard_id,
            src_checkpoint_seq: rec.src_checkpoint_seq.0,
            outbox_index: rec.outbox_index,
            amount: rec.amount,
        });
        Ok(projected_cum_in)
    }

    /// Reclaim an expired unspent outbound teleport on source shard `self.shard_id` (`CRIT-01`), enforcing:
    /// - `now >= src_timestamp_secs + RECLAIM_DEADLINE_SECS` (`768 s`, disjoint from `512 s` TTL),
    /// - `now <= src_timestamp_secs + BITMAP_RETENTION_SECS` (`1,024 s`),
    /// - Real Merkle outbox inclusion proof against `expected_src_global_root`,
    /// - Cryptographic destination non-claim proof anchored in `post_ttl_global_ckpt` with
    ///   `post_ttl_global_ckpt.timestamp_secs > src_timestamp_secs + MAX_TELEPORT_TTL_SECS` and
    ///   `post_ttl_global_ckpt.checkpoint_seq >= self.prev_checkpoint_seq`,
    /// - Source shard is NOT frozen (paused on GlassBreak),
    /// - `projected_cum_refunded <= self.prev_supply.cum_out` (never exceeds gross outbound),
    /// - Stages refund in `self.staged_refunded_this_ckpt` WITHOUT mutating `prev_supply` or
    ///   inflating `gross_turnstile_cap()`,
    /// - Completes all checked arithmetic strictly BEFORE burning `refunded_outbox_bitmaps`.
    #[allow(clippy::too_many_arguments)]
    pub fn refund_expired_outbound_teleport(
        &mut self,
        outbox_proof: &TeleportOutboxInclusionProof,
        src_global_ckpt: &GlobalCheckpointRoot,
        expected_src_global_root: &[u8; 32],
        non_claim_proof: &DestinationNonClaimProof,
        post_ttl_global_ckpt: &GlobalCheckpointRoot,
        expected_post_ttl_global_root: &[u8; 32],
        now_secs: u64,
    ) -> Result<u128, HyperscaleDasError> {
        if self.frozen {
            return Err(HyperscaleDasError::ShardFrozen(self.shard_id));
        }
        let rec = outbox_proof.record;
        if rec.src_shard_id != self.shard_id {
            return Err(HyperscaleDasError::InvalidOutboxProof(
                "refund record src_shard_id does not match this shard",
            ));
        }
        if rec.dst_shard_id == self.shard_id {
            return Err(HyperscaleDasError::SelfTeleportForbidden(self.shard_id));
        }
        if rec.amount == 0 {
            return Err(HyperscaleDasError::InvalidDimension(
                "refund amount must be > 0",
            ));
        }

        let opens_at = rec
            .src_timestamp_secs
            .checked_add(RECLAIM_DEADLINE_SECS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("reclaim opens_at"))?;
        if now_secs < opens_at {
            return Err(HyperscaleDasError::RefundWindowNotOpen {
                now: now_secs,
                opens_at,
            });
        }
        let ttl_end = rec
            .src_timestamp_secs
            .checked_add(MAX_TELEPORT_TTL_SECS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("ttl_end"))?;
        let min_post_ttl_ts = ttl_end
            .checked_add(1)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("min_post_ttl_ts"))?;

        // CRIT-01: Verify post-TTL destination non-claim proof against trusted root, which also
        // cryptographically authenticates post_ttl_global_ckpt.timestamp_secs,
        // cumulative_freeze_paused_secs (M-01), and frozen_shard_bitmap.
        if post_ttl_global_ckpt.checkpoint_seq.0 < self.prev_checkpoint_seq.0
            || post_ttl_global_ckpt.timestamp_secs < min_post_ttl_ts
        {
            return Err(HyperscaleDasError::StaleCheckpoint {
                required_min_seq: self.prev_checkpoint_seq.0,
                required_min_ts: min_post_ttl_ts,
                actual_seq: post_ttl_global_ckpt.checkpoint_seq.0,
                actual_ts: post_ttl_global_ckpt.timestamp_secs,
            });
        }
        if src_global_ckpt.checkpoint_seq.0 > self.prev_checkpoint_seq.0
            || src_global_ckpt.checkpoint_seq.0 > post_ttl_global_ckpt.checkpoint_seq.0
        {
            return Err(HyperscaleDasError::StaleCheckpoint {
                required_min_seq: src_global_ckpt.checkpoint_seq.0,
                required_min_ts: min_post_ttl_ts,
                actual_seq: post_ttl_global_ckpt.checkpoint_seq.0,
                actual_ts: post_ttl_global_ckpt.timestamp_secs,
            });
        }
        non_claim_proof.verify(
            rec.dst_shard_id,
            rec.src_shard_id,
            rec.src_checkpoint_seq,
            rec.outbox_index,
            post_ttl_global_ckpt,
            expected_post_ttl_global_root,
        )?;
        if post_ttl_global_ckpt.is_shard_frozen(self.shard_id)?
            || src_global_ckpt.is_shard_frozen(self.shard_id)?
        {
            return Err(HyperscaleDasError::ShardFrozen(self.shard_id));
        }

        // Verify source outbox Merkle inclusion proof (authenticates src_global_ckpt.cumulative_freeze_paused_secs).
        outbox_proof.verify(src_global_ckpt, expected_src_global_root)?;

        // M-01: Extend BITMAP_RETENTION_SECS by the consensus-anchored GlassBreak freeze pause
        // duration elapsed between src_global_ckpt and post_ttl_global_ckpt so GlassBreak pauses
        // never permanently lock unclaimed outbound teleports.
        let pause_extension = post_ttl_global_ckpt
            .cumulative_freeze_paused_secs
            .checked_sub(src_global_ckpt.cumulative_freeze_paused_secs)
            .ok_or(HyperscaleDasError::NonMonotonicCounter(
                "cumulative_freeze_paused_secs regressed between src and post_ttl checkpoints",
            ))?;
        let effective_retention = BITMAP_RETENTION_SECS
            .checked_add(pause_extension)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("effective_retention"))?;
        let retention_end = rec
            .src_timestamp_secs
            .checked_add(effective_retention)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("bitmap retention_end"))?;
        if now_secs > retention_end {
            return Err(HyperscaleDasError::BitmapRetentionExpired {
                now: now_secs,
                retention_end,
            });
        }
        // R15-HIGH-01: Enforce `post_ttl_global_ckpt.timestamp_secs <= retention_end` AND
        // `<= now_secs` so a destination checkpoint taken AFTER bitmap pruning (even under
        // shard-vs-beacon clock skew) can never forge a non-claim proof for an already-claimed
        // teleport, and a future checkpoint cannot prematurely prune active refund bitmaps.
        if post_ttl_global_ckpt.timestamp_secs > retention_end {
            return Err(HyperscaleDasError::BitmapRetentionExpired {
                now: post_ttl_global_ckpt.timestamp_secs,
                retention_end,
            });
        }
        if post_ttl_global_ckpt.timestamp_secs > now_secs {
            return Err(HyperscaleDasError::NonMonotonicCounter(
                "post_ttl_global_ckpt timestamp exceeds now_secs",
            ));
        }

        // H-05: Dynamically size refunded outbox bitmap to outbox_proof.outbox_len.
        let dynamic_cap = usize::try_from(outbox_proof.outbox_len).map_err(|_| {
            HyperscaleDasError::BitmapIndexOutOfRange {
                index: rec.outbox_index,
                capacity: self.bitmap_capacity_bits,
            }
        })?;
        if dynamic_cap == 0 || dynamic_cap > self.bitmap_capacity_bits {
            return Err(HyperscaleDasError::BitmapIndexOutOfRange {
                index: rec.outbox_index,
                capacity: self.bitmap_capacity_bits,
            });
        }

        // Complete ALL checked arithmetic and gross_out bounds BEFORE touching any bitmap.
        let next_staged_refunded = self
            .staged_refunded_this_ckpt
            .checked_add(rec.amount)
            .ok_or(HyperscaleDasError::ArithmeticOverflow(
                "staged_refunded_this_ckpt",
            ))?;
        let projected_cum_refunded = self
            .prev_supply
            .cum_refunded
            .checked_add(next_staged_refunded)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("cum_refunded"))?;
        if projected_cum_refunded > self.prev_supply.cum_out {
            return Err(HyperscaleDasError::RefundExceedsOutboundSupply {
                projected_refunded: projected_cum_refunded,
                cum_out: self.prev_supply.cum_out,
            });
        }
        let _check_express_no_overflow = self
            .prev_supply
            .express
            .checked_add(next_staged_refunded)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("express refund"))?;

        let ckpt_key = rec.src_checkpoint_seq.0;
        if let Some(bm) = self.refunded_outbox_bitmaps.get(&ckpt_key) {
            if bm.is_set(rec.outbox_index)? {
                return Err(HyperscaleDasError::ScopedTeleportNullifierReplayed {
                    src_shard_id: self.shard_id,
                    src_checkpoint_seq: ckpt_key,
                    outbox_index: rec.outbox_index,
                });
            }
        } else if rec.outbox_index >= dynamic_cap as u64 {
            return Err(HyperscaleDasError::BitmapIndexOutOfRange {
                index: rec.outbox_index,
                capacity: dynamic_cap,
            });
        }

        let _ = self.prune_expired_nullifiers(
            now_secs.min(post_ttl_global_ckpt.timestamp_secs),
            post_ttl_global_ckpt.cumulative_freeze_paused_secs,
        );

        // Atomic burn & stage (prev_supply untouched so gross_turnstile_cap stays anchored to C - 1!).
        let bm = match self.refunded_outbox_bitmaps.get_mut(&ckpt_key) {
            Some(existing) => existing,
            None => {
                let fresh = TeleportNullifierBitmap::new(dynamic_cap)?;
                self.refunded_outbox_bitmaps.entry(ckpt_key).or_insert(fresh)
            }
        };
        bm.mark_spent(rec.outbox_index).map_err(|e| match e {
            HyperscaleDasError::TeleportNullifierReplayed(idx) => {
                HyperscaleDasError::ScopedTeleportNullifierReplayed {
                    src_shard_id: self.shard_id,
                    src_checkpoint_seq: ckpt_key,
                    outbox_index: idx,
                }
            }
            other => other,
        })?;
        self.refunded_outbox_meta.insert(
            ckpt_key,
            (
                rec.src_timestamp_secs,
                src_global_ckpt.cumulative_freeze_paused_secs,
            ),
        );
        self.staged_refunded_this_ckpt = next_staged_refunded;
        Ok(projected_cum_refunded)
    }
}

/// Non-downgradable fixed `alpha = 0.70` quorum threshold: `floor(0.70 * m) + 1`.
#[inline]
pub const fn non_downgradable_quorum(committee_size: u16) -> u16 {
    (((committee_size as usize) * QUORUM_ALPHA_PCT) / 100 + 1) as u16
}

/// Derive the canonical reconstitution committee binding digest anchored to
/// `GlobalCheckpointRoot::global_root` (Blueprint v3 section 6.2).
pub fn derive_reconstitution_binding(
    beacon_randomness: &[u8; 32],
    reconstitution_epoch: RotationEpoch,
    stalled_shard_id: u16,
    anchored_global_root: &[u8; 32],
    anchored_shard_state_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(GLASS_BREAK_RECONST_DOMAIN);
    h.update(beacon_randomness);
    h.update(&reconstitution_epoch.0.to_le_bytes());
    h.update(&stalled_shard_id.to_le_bytes());
    h.update(anchored_global_root);
    h.update(anchored_shard_state_root);
    h.finalize()
}

/// `GlobalCheckpointRoot`-anchored Liveness-GlassBreak Reconstitution Proof (R2-CRIT-01 fix).
///
/// Replaces asynchronous `m -> 2m` committee expansion completely: a stalled shard freezes at
/// its last globally finalized `GlobalCheckpointRoot(C_last)` and reconstitutes strictly on the
/// next `RotationEpoch` with a fixed `alpha = 0.70` committee branching from `C_last`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivenessGlassBreakProof {
    pub stalled_shard_id: u16,
    pub anchored_global_ckpt: GlobalCheckpointRoot,
    pub shard_inclusion_proof: FractalShardInclusionProof,
    pub stalled_rotation_epoch: RotationEpoch,
    pub reconstitution_rotation_epoch: RotationEpoch,
    /// Must equal the shard's fixed committee size (`384` or `768`, never expanded `m -> 2m`).
    pub committee_size: u16,
    /// Must equal `floor(0.70 * committee_size) + 1` (never downgraded).
    pub quorum_size: u16,
    pub beacon_randomness: [u8; 32],
    pub new_committee_binding: [u8; 32],
}

impl LivenessGlassBreakProof {
    /// Verify that this Liveness-GlassBreak reconstitution proof satisfies all Blueprint v3
    /// section 6.2 safety invariants (`CRIT-03` + `H-04` hardened):
    /// 1. Strictly next `RotationEpoch` (`expected_reconstitution_epoch > expected_stalled_epoch`),
    ///    with BOTH `stalled_rotation_epoch` authenticated against `anchored_global_ckpt.timestamp_secs`
    ///    AND `reconstitution_rotation_epoch` authenticated against `expected_reconstitution_epoch`
    ///    (zero mid-epoch bypass and zero `new_committee_binding` grinding, `H-04`),
    /// 2. Fixed committee size (`committee_size == expected_fixed_m`, no `m -> 2m` expansion)
    ///    and non-downgradable `alpha = 0.70` quorum (`q == floor(0.70 * m) + 1`),
    /// 3. `beacon_randomness` matches trusted `expected_beacon_randomness`,
    /// 4. `anchored_global_ckpt` metadata (`checkpoint_seq`, `timestamp_secs`, `emission_epoch`,
    ///    `cumulative_freeze_paused_secs`), `global_supply`, `frozen_shard_bitmap`, and shard leaf
    ///    ALL authenticate directly into trusted `expected_global_root`,
    /// 5. Stalled shard is genuinely frozen in the committed `frozen_shard_bitmap`,
    /// 6. Global and local supply conservation hold,
    /// 7. New committee binding matches `(expected_beacon_randomness, expected_reconstitution_epoch, shard, expected_global_root)`.
    pub fn verify(
        &self,
        expected_fixed_m: u16,
        expected_global_root: &[u8; 32],
        expected_stalled_epoch: RotationEpoch,
        expected_reconstitution_epoch: RotationEpoch,
        expected_beacon_randomness: &[u8; 32],
    ) -> Result<(), HyperscaleDasError> {
        if expected_fixed_m != 384 && expected_fixed_m != 768 {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "fixed committee size must be 384 or 768",
            ));
        }
        if self.committee_size != expected_fixed_m {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "committee expansion (m -> 2m) or size change is forbidden",
            ));
        }
        let required_q = non_downgradable_quorum(self.committee_size);
        if self.quorum_size != required_q {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "quorum downgrade below alpha = 0.70 is forbidden",
            ));
        }
        // H-04: Authenticate both stalled_rotation_epoch and reconstitution_rotation_epoch against
        // trusted L1/beacon inputs AND the Merkle-committed anchored_global_ckpt timestamp!
        if expected_reconstitution_epoch.0 <= expected_stalled_epoch.0 {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "reconstitution must occur strictly on a subsequent RotationEpoch",
            ));
        }
        if self.stalled_rotation_epoch != expected_stalled_epoch {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "stalled_rotation_epoch does not match expected L1 stalled RotationEpoch",
            ));
        }
        if self.reconstitution_rotation_epoch != expected_reconstitution_epoch {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "reconstitution_rotation_epoch does not match expected beacon RotationEpoch",
            ));
        }
        let ckpt_stalled_epoch =
            rotation_epoch_for_timestamp(self.anchored_global_ckpt.timestamp_secs);
        if self.stalled_rotation_epoch != ckpt_stalled_epoch {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "stalled_rotation_epoch disagrees with anchored_global_ckpt.timestamp_secs",
            ));
        }
        if !ct_eq_32(&self.beacon_randomness, expected_beacon_randomness) {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "beacon_randomness does not match trusted expected_beacon_randomness",
            ));
        }
        if self.shard_inclusion_proof.shard_id != self.stalled_shard_id {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "inclusion proof shard_id mismatch",
            ));
        }
        if self.anchored_global_ckpt.global_supply != self.shard_inclusion_proof.global_supply {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "anchored_global_ckpt.global_supply disagrees with shard_inclusion_proof",
            ));
        }
        self.shard_inclusion_proof
            .verify_against_checkpoint(&self.anchored_global_ckpt, expected_global_root)?;
        if !self.anchored_global_ckpt.is_shard_frozen(self.stalled_shard_id)? {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "stalled shard is not frozen in anchored GlobalCheckpointRoot",
            ));
        }
        self.anchored_global_ckpt
            .global_supply
            .check_global_conservation(self.anchored_global_ckpt.emission_epoch)?;
        self.shard_inclusion_proof
            .shard_supply
            .check_local_conservation(self.stalled_shard_id)?;

        let expected_binding = derive_reconstitution_binding(
            expected_beacon_randomness,
            expected_reconstitution_epoch,
            self.stalled_shard_id,
            expected_global_root,
            &self.shard_inclusion_proof.shard_state_root,
        );
        if !ct_eq_32(&self.new_committee_binding, &expected_binding) {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "reconstitution committee binding mismatch",
            ));
        }
        Ok(())
    }
}

// ============================================================================
// 5. Honest Commodity 1 Gbps VPS NIC Budget Calculator (Blueprint v3 section 4.3)
// ============================================================================

/// Standardized Blueprint v3 pure RAW 256-bit WOTS+ deployment profiles (zero STARKs!).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HyperscaleProfile {
    /// V3-A: `62,500 TPS/shard`, `S = 4,096` (`256M` L1 TPS), `m = 384`, `2 Hz`, `ckpt = 16 s`.
    V3A,
    /// V3-B: `250,000 TPS/shard`, `S = 4,096` (`1.024B` L1 TPS), `m = 384`, `2 Hz`, `ckpt = 32 s`.
    V3B,
    /// V3-D: `250,000 TPS/shard`, `S = 4,096` (`1.024B` L1 TPS), `m = 768`, `1 Hz`, `ckpt = 32 s`.
    V3D,
}

/// Disjoint heavy validator secondary role (`RegAgg intersect Watchtower == empty`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DisjointValidatorRole {
    /// Regional/Global checkpoint aggregator (`[RegAgg]`).
    RegAgg,
    /// Incoming rotation cohort external full-execution watchtower (`[Watchtower]`).
    Watchtower,
}

/// Parameters defining a pure RAW 256-bit WOTS+ hyperscale network profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HyperscaleProfileParams {
    pub num_shards: u64,
    pub tps_per_shard: u64,
    pub committee_size: u64,
    pub quorum_size: u64,
    pub wave_hz: u64,
    pub ckpt_secs: u64,
    pub wots_vote_bytes: u64,
    pub teleport_bps: u64,
    pub watchtowers_per_shard: u64,
}

impl HyperscaleProfile {
    /// Exact Blueprint v3 profile parameters (100% RAW 256-bit WOTS+, zero STARKs).
    pub const fn params(self) -> HyperscaleProfileParams {
        match self {
            Self::V3A => HyperscaleProfileParams {
                num_shards: HYPERSCALE_SHARDS as u64,
                tps_per_shard: 62_500,
                committee_size: 384,
                quorum_size: 269,
                wave_hz: 2,
                ckpt_secs: 16,
                wots_vote_bytes: 3_108,
                teleport_bps: 200,
                watchtowers_per_shard: 48,
            },
            Self::V3B => HyperscaleProfileParams {
                num_shards: HYPERSCALE_SHARDS as u64,
                tps_per_shard: 250_000,
                committee_size: 384,
                quorum_size: 269,
                wave_hz: 2,
                ckpt_secs: 32,
                wots_vote_bytes: 3_108,
                teleport_bps: 200,
                watchtowers_per_shard: 48,
            },
            Self::V3D => HyperscaleProfileParams {
                num_shards: HYPERSCALE_SHARDS as u64,
                tps_per_shard: 250_000,
                committee_size: 768,
                quorum_size: 538,
                wave_hz: 1,
                ckpt_secs: 32,
                wots_vote_bytes: 3_140,
                teleport_bps: 200,
                watchtowers_per_shard: 48,
            },
        }
    }
}

/// One bidirectional row (`in_bps`, `out_bps` in bits per second) of the NIC budget table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NicFlowBps {
    pub in_bps: u64,
    pub out_bps: u64,
}

impl NicFlowBps {
    pub const fn new(in_bps: u64, out_bps: u64) -> Self {
        Self { in_bps, out_bps }
    }

    pub const fn combined_bps(self) -> u64 {
        self.in_bps.saturating_add(self.out_bps)
    }

    pub fn in_mbps(self) -> f64 {
        (self.in_bps as f64) / 1_000_000.0
    }

    pub fn out_mbps(self) -> f64 {
        (self.out_bps as f64) / 1_000_000.0
    }
}

/// Complete zero-omission commodity 1 Gbps VPS NIC budget breakdown matching Blueprint v3
/// section 4.3 (`[RegAgg]` and `[Watchtower]`, pure RAW 256-bit WOTS+, zero STARKs).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HyperscaleNicBudget {
    pub profile: HyperscaleProfile,
    pub role: DisjointValidatorRole,
    pub global_l1_tps: u64,
    pub matrices_per_wave: u64,
    pub matrices_per_sec: u64,
    pub uses_pure_raw_wots_only: bool,
    pub row1_client_tx_ingress: NicFlowBps,
    pub row2_home_shard_data: NicFlowBps,
    pub row3_wots_bft_votes: NicFlowBps,
    pub row4_ext_da_stripe_custody: NicFlowBps,
    pub row5_ckpt_control: NicFlowBps,
    pub row6_disjoint_role: NicFlowBps,
    pub row7_matured_teleports: NicFlowBps,
    pub row8_snapshot_and_beacon: NicFlowBps,
    pub row9_tcp_ip_overhead: NicFlowBps,
    pub total_in_bps: u64,
    pub total_out_bps: u64,
    pub combined_bps: u64,
}

impl HyperscaleNicBudget {
    /// Compute the exact first-principles bidirectional NIC budget in bits/sec for `profile`
    /// and `role` (`[RegAgg]` or `[Watchtower]`).
    pub fn compute(
        profile: HyperscaleProfile,
        role: DisjointValidatorRole,
    ) -> Result<Self, HyperscaleDasError> {
        let p = profile.params();
        let global_l1_tps = p
            .num_shards
            .checked_mul(p.tps_per_shard)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("global_l1_tps"))?;

        // Matrices per wave: ceil((tps_per_shard / wave_hz) * 24 B / 245,760 B).
        let raw_bytes_per_wave = (p.tps_per_shard / p.wave_hz)
            .checked_mul(24)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("raw_bytes_per_wave"))?;
        let matrices_per_wave = raw_bytes_per_wave.div_ceil(DAS_MATRIX_RAW_BYTES as u64);
        if matrices_per_wave > MAX_MATRICES_PER_WAVE as u64 {
            return Err(HyperscaleDasError::InvalidDimension(
                "matrices_per_wave exceeds DAS_MATRICES_DEPTH = 5 (max 32)",
            ));
        }
        let matrices_per_sec = matrices_per_wave
            .checked_mul(p.wave_hz)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("matrices_per_sec"))?;

        // Row 1: Client TX Ingress (40 B client tx envelope, 1/m, 2x fan-in, ingress only).
        let r1_in = p
            .tps_per_shard
            .checked_mul(40 * 8 * 2)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("row1"))?
            / p.committee_size;
        let row1_client_tx_ingress = NicFlowBps::new(r1_in, 0);

        // Row 2: Home Shard Data (24 B/tx * 1.5x RS = 36 B/tx, bidirectional).
        let r2 = p
            .tps_per_shard
            .checked_mul(36 * 8)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("row2"))?;
        let row2_home_shard_data = NicFlowBps::new(r2, r2);

        // Row 3: Full 256-bit WOTS+ BFT votes (h = 20, vote + 128 B header, 2 phases, 1.25x gossip).
        let vote_wire_bytes = p
            .wots_vote_bytes
            .checked_add(128)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("vote_wire_bytes"))?;
        // 2 phases * 1.25x * 8 bits = 20 bits per byte per vote per wave.
        let r3 = p
            .committee_size
            .checked_mul(vote_wire_bytes)
            .and_then(|v| v.checked_mul(p.wave_hz))
            .and_then(|v| v.checked_mul(20))
            .ok_or(HyperscaleDasError::ArithmeticOverflow("row3"))?;
        let row3_wots_bft_votes = NicFlowBps::new(r3, r3);

        // Row 4: External DA Stripe Custody (63 cells * 1,904 B/cell * 8 bits, 1:1).
        let r4 = matrices_per_sec
            .checked_mul(ORTHOGONAL_STRIPE_CELLS as u64)
            .and_then(|v| v.checked_mul(DAS_CELL_SAMPLE_WIRE_BYTES as u64))
            .and_then(|v| v.checked_mul(8))
            .ok_or(HyperscaleDasError::ArithmeticOverflow("row4"))?;
        let row4_ext_da_stripe_custody = NicFlowBps::new(r4, r4);

        // Row 5: Checkpoint Control (individual DA/Reg vote gossip + 129 headers + 2 QCs).
        // Base (all validators): 1-phase DA vote gossip (1.25x) + 2 QCs (1.25x) + 129 headers (160 B, 1.25x).
        // RegAgg additionally participates in 2-phase Regional vote gossip (1.25x).
        let da_votes_bps = p
            .committee_size
            .checked_mul(vote_wire_bytes)
            .and_then(|v| v.checked_mul(10)) // 1 phase * 1.25x * 8 bits = 10
            .ok_or(HyperscaleDasError::ArithmeticOverflow("row5 da_votes"))?
            / p.ckpt_secs;
        let two_qcs_bps = p
            .quorum_size
            .checked_mul(p.wots_vote_bytes)
            .and_then(|v| v.checked_mul(20)) // 2 QCs * 1.25x * 8 bits = 20
            .ok_or(HyperscaleDasError::ArithmeticOverflow("row5 qcs"))?
            / p.ckpt_secs;
        let hdrs_bps = (129u64 * 160 * 10) / p.ckpt_secs;
        let base_r5 = da_votes_bps
            .checked_add(two_qcs_bps)
            .and_then(|v| v.checked_add(hdrs_bps))
            .ok_or(HyperscaleDasError::ArithmeticOverflow("row5 base"))?;
        let r5 = match role {
            DisjointValidatorRole::Watchtower => base_r5,
            DisjointValidatorRole::RegAgg => {
                let reg_votes_bps = p
                    .committee_size
                    .checked_mul(vote_wire_bytes)
                    .and_then(|v| v.checked_mul(20)) // 2 phases * 1.25x * 8 bits = 20
                    .ok_or(HyperscaleDasError::ArithmeticOverflow("row5 reg_votes"))?
                    / p.ckpt_secs;
                base_r5
                    .checked_add(reg_votes_bps)
                    .ok_or(HyperscaleDasError::ArithmeticOverflow("row5 reg_total"))?
            }
        };
        let row5_ckpt_control = NicFlowBps::new(r5, r5);

        // Row 6: Disjoint Heavy Role ([RegAgg] OR [Watchtower]), plus 48/m watchtower custodian upload.
        let wt_systematic_in = p
            .tps_per_shard
            .checked_mul(24 * 8)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("wt_systematic"))?;
        let wt_teleports_in = (p
            .tps_per_shard
            .checked_mul(p.teleport_bps)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("wt_tp"))?
            / (HYPERSCALE_BPS_DENOM as u64))
            .checked_mul(800 * 8)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("wt_tp_bits"))?;
        let wt_total_in = wt_systematic_in
            .checked_add(wt_teleports_in)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("wt_total_in"))?;
        let custodian_wt_upload = wt_total_in
            .checked_mul(p.watchtowers_per_shard)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("custodian_wt_upload"))?
            / p.committee_size;

        let row6_disjoint_role = match role {
            DisjointValidatorRole::Watchtower => NicFlowBps::new(wt_total_in, custodian_wt_upload),
            DisjointValidatorRole::RegAgg => {
                // 64 shards * 2 QCs (ShardHeaderQC + DaAvailabilityQC) = 128 QCs * 1.25x gossip.
                let reg_qcs_in = 128u64
                    .checked_mul(p.quorum_size)
                    .and_then(|v| v.checked_mul(p.wots_vote_bytes))
                    .and_then(|v| v.checked_mul(10)) // 1.25x * 8 bits = 10
                    .ok_or(HyperscaleDasError::ArithmeticOverflow("reg_qcs_in"))?
                    / p.ckpt_secs;
                let reg_out = reg_qcs_in
                    .checked_add(custodian_wt_upload)
                    .ok_or(HyperscaleDasError::ArithmeticOverflow("reg_out"))?;
                NicFlowBps::new(reg_qcs_in, reg_out)
            }
        };

        // Row 7: Matured Teleports (2%, 800 B * 1.5x RS = 1,200 B/tp, bidirectional).
        let r7 = (p
            .tps_per_shard
            .checked_mul(p.teleport_bps)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("r7 tp"))?
            / (HYPERSCALE_BPS_DENOM as u64))
            .checked_mul(1_200 * 8)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("r7 bits"))?;
        let row7_matured_teleports = NicFlowBps::new(r7, r7);

        // Row 8: 512 MB / 3.5 hr Snapshot (~0.34 Mbps) + 10x256 Beacon (0.50 Mbps) = 0.84 Mbps.
        let r8 = 840_000u64;
        let row8_snapshot_and_beacon = NicFlowBps::new(r8, r8);

        let sub_in = row1_client_tx_ingress
            .in_bps
            .checked_add(row2_home_shard_data.in_bps)
            .and_then(|v| v.checked_add(row3_wots_bft_votes.in_bps))
            .and_then(|v| v.checked_add(row4_ext_da_stripe_custody.in_bps))
            .and_then(|v| v.checked_add(row5_ckpt_control.in_bps))
            .and_then(|v| v.checked_add(row6_disjoint_role.in_bps))
            .and_then(|v| v.checked_add(row7_matured_teleports.in_bps))
            .and_then(|v| v.checked_add(row8_snapshot_and_beacon.in_bps))
            .ok_or(HyperscaleDasError::ArithmeticOverflow("sub_in"))?;

        let sub_out = row1_client_tx_ingress
            .out_bps
            .checked_add(row2_home_shard_data.out_bps)
            .and_then(|v| v.checked_add(row3_wots_bft_votes.out_bps))
            .and_then(|v| v.checked_add(row4_ext_da_stripe_custody.out_bps))
            .and_then(|v| v.checked_add(row5_ckpt_control.out_bps))
            .and_then(|v| v.checked_add(row6_disjoint_role.out_bps))
            .and_then(|v| v.checked_add(row7_matured_teleports.out_bps))
            .and_then(|v| v.checked_add(row8_snapshot_and_beacon.out_bps))
            .ok_or(HyperscaleDasError::ArithmeticOverflow("sub_out"))?;

        // Row 9: 10% TCP/IP framing overhead.
        let row9_tcp_ip_overhead = NicFlowBps::new(sub_in / 10, sub_out / 10);

        let total_in_bps = sub_in
            .checked_add(row9_tcp_ip_overhead.in_bps)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("total_in"))?;
        let total_out_bps = sub_out
            .checked_add(row9_tcp_ip_overhead.out_bps)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("total_out"))?;
        let combined_bps = total_in_bps
            .checked_add(total_out_bps)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("combined"))?;

        Ok(Self {
            profile,
            role,
            global_l1_tps,
            matrices_per_wave,
            matrices_per_sec,
            uses_pure_raw_wots_only: true,
            row1_client_tx_ingress,
            row2_home_shard_data,
            row3_wots_bft_votes,
            row4_ext_da_stripe_custody,
            row5_ckpt_control,
            row6_disjoint_role,
            row7_matured_teleports,
            row8_snapshot_and_beacon,
            row9_tcp_ip_overhead,
            total_in_bps,
            total_out_bps,
            combined_bps,
        })
    }

    /// Returns `true` iff combined bidirectional traffic is strictly `< 600 Mbps`.
    pub const fn fits_commodity_1gbps_vps(&self) -> bool {
        self.combined_bps < COMMODITY_VPS_COMBINED_CEILING_BPS
    }

    /// Combined bidirectional throughput in Mbps.
    pub fn combined_mbps(&self) -> f64 {
        (self.combined_bps as f64) / 1_000_000.0
    }
}

/// Helper constant-time byte-slice comparison re-exported for callers verifying tags.
#[inline]
pub fn ct_eq_wire_bytes(a: &[u8], b: &[u8]) -> bool {
    ct_eq_bytes(a, b)
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn deterministic_data_square(seed: u64) -> Box<[[[PublicField; DAS_CELL_ELEMS]; DAS_R]; DAS_R]> {
        let mut grid = Box::new([[[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_R]; DAS_R]);
        for r in 0..DAS_R {
            for c in 0..DAS_R {
                for e in 0..DAS_CELL_ELEMS {
                    let v = (seed as u128)
                        .wrapping_mul(1_000_003)
                        .wrapping_add(((r * 1024 + c * 64 + e + 1) as u128) * 65_537)
                        % PRIME_P;
                    grid[r][c][e] = PublicField::new(v).unwrap();
                }
            }
        }
        grid
    }

    #[test]
    fn test_2d_rs_encode_reconstruct_and_dual_axis_sample_wire() {
        let rs = TwoDimRsDas::new();
        let data = deterministic_data_square(42);
        let sq = rs.encode_square(7, 100, 3, &data).unwrap();

        // Build a 25-matrix wave (covering V3-D's 25 matrices/wave inside DAS_MATRICES_DEPTH = 5).
        let mut da_roots = vec![[0x11u8; 32]; 25];
        da_roots[3] = sq.commitment.da_root;
        let wave_root = compute_da_matrices_root(&da_roots).unwrap();
        let wave_path = compute_da_matrices_path(&da_roots, 3).unwrap();

        // Verify dual-axis cell sample + exact 1,904 B wire roundtrip.
        let sample = sq.open_cell_sample(19, 27, wave_path).unwrap();
        sample.verify_against_wave_root(&wave_root).unwrap();
        let wire = sample.to_wire_bytes();
        assert_eq!(wire.len(), DAS_CELL_SAMPLE_WIRE_BYTES);
        let decoded = DasCellSample::from_wire_bytes(&wire).unwrap();
        assert_eq!(decoded, sample);
        decoded.verify_against_wave_root(&wave_root).unwrap();

        // Tampering a single symbol bit must fail dual-axis verification.
        let mut bad_sample = decoded;
        bad_sample.symbols[0] = bad_sample.symbols[0].add(PublicField::ONE);
        assert!(bad_sample.verify_against_wave_root(&wave_root).is_err());

        // Erase 75% of cells (leaving 16 rows x 16 arbitrary columns, then cross-repairing):
        // keep only rows 0..16 for cols 16..32 (top-right parity quadrant!), proving full
        // 32 x 32 square reconstructs from ANY 16 x 16 sub-block.
        let mut partial = vec![vec![None; DAS_2R]; DAS_2R];
        for r in 0..DAS_R {
            for c in DAS_R..DAS_2R {
                partial[r][c] = Some(sq.cells[r][c]);
            }
        }
        let recovered = rs.reconstruct_square(7, 100, 3, &partial).unwrap();
        assert_eq!(recovered.commitment.da_root, sq.commitment.da_root);
        assert_eq!(recovered.cells[0][0], sq.cells[0][0]);
        assert_eq!(recovered.cells[31][31], sq.cells[31][31]);

        // Adversarial erasure: withholding a 17 x 17 block (289 cells) leaves at most 15 cells
        // in each withheld row/col -> MUST fail reconstruction (Theorem 2.1).
        let mut unrecoverable = vec![vec![None; DAS_2R]; DAS_2R];
        for r in 0..DAS_2R {
            for c in 0..DAS_2R {
                if r < 15 || c < 15 {
                    unrecoverable[r][c] = Some(sq.cells[r][c]);
                }
            }
        }
        assert!(matches!(
            rs.reconstruct_square(7, 100, 3, &unrecoverable),
            Err(HyperscaleDasError::InsufficientCellsForReconstruction { .. })
        ));
    }

    #[test]
    fn test_orthogonal_stripe_custody_and_random_das_sampling() {
        let rs = TwoDimRsDas::new();
        let data = deterministic_data_square(99);
        let sq = rs.encode_square(42, 500, 0, &data).unwrap();
        let da_roots = [sq.commitment.da_root];
        let wave_root = compute_da_matrices_root(&da_roots).unwrap();
        let wave_path = compute_da_matrices_path(&da_roots, 0).unwrap();

        let beacon = [0xABu8; 32];
        let custodian = [0xCDu8; 32];
        let assign =
            StripeCustodyAssignment::derive_pinned(&beacon, RotationEpoch(12), 42, &custodian)
                .unwrap();
        // Pinned assignment is deterministic across waves in the same RotationEpoch.
        let assign_again =
            StripeCustodyAssignment::derive_pinned(&beacon, RotationEpoch(12), 42, &custodian)
                .unwrap();
        assert_eq!(assign, assign_again);

        let stripe = sq
            .open_orthogonal_stripe(assign.pinned_row, assign.pinned_col, wave_path)
            .unwrap();
        assert_eq!(stripe.len(), ORTHOGONAL_STRIPE_CELLS);
        assign
            .verify_orthogonal_stripe(&rs, &stripe, &wave_root, 500, 0)
            .unwrap();

        // Missing one cell in the 63-cell stripe MUST fail custody verification.
        assert!(
            assign
                .verify_orthogonal_stripe(&rs, &stripe[..62], &wave_root, 500, 0)
                .is_err()
        );

        // Light-client random DAS sampling (`k = 80` distinct cells without replacement).
        let coords = RandomDasSampler::sample_coordinates(&beacon, 500, 0, 80).unwrap();
        assert_eq!(coords.len(), 80);
        let samples: Vec<DasCellSample> = coords
            .iter()
            .map(|&(r, c)| sq.open_cell_sample(r, c, wave_path).unwrap())
            .collect();
        RandomDasSampler::verify_samples(&coords, &samples, &wave_root, 42, 500, 0).unwrap();

        // Duplicate sample replacing a distinct coordinate MUST be rejected.
        let mut dup_samples = samples.clone();
        dup_samples[79] = dup_samples[0];
        assert!(
            RandomDasSampler::verify_samples(&coords, &dup_samples, &wave_root, 42, 500, 0)
                .is_err()
        );
    }

    #[test]
    fn test_all_three_da_fraud_proofs_roundtrip_and_negative_checks() {
        let rs = TwoDimRsDas::new();
        let data = deterministic_data_square(777);
        let honest = rs.encode_square(5, 200, 2, &data).unwrap();

        // 1. DaCodingFraudProof (corrupt one parity symbol on row 3, parity col 21, pair 11).
        let mut bad_cells = honest.cells.clone();
        bad_cells[3][21][22] = bad_cells[3][21][22].add(PublicField::from_u64(1337));
        let bad_commit = DaSquareCommitment::from_cells(5, 200, 2, &bad_cells).unwrap();
        let mut da_roots = [[0u8; 32]; 4];
        da_roots[2] = bad_commit.da_root;
        let bad_wave_root = compute_da_matrices_root(&da_roots).unwrap();
        let bad_wave_path = compute_da_matrices_path(&da_roots, 2).unwrap();

        let coding_proof = DaCodingFraudProof::build_from_grid(
            &rs,
            5,
            200,
            2,
            &bad_cells,
            &bad_commit,
            bad_wave_path,
            DaAxis::Row(3),
            21,
            11,
        )
        .unwrap();
        coding_proof.verify(&rs, &bad_wave_root).unwrap();
        let coding_wire = coding_proof.to_wire_bytes();
        assert!(coding_wire.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
        let decoded_coding = DaCodingFraudProof::from_wire_bytes(&coding_wire).unwrap();
        assert_eq!(decoded_coding, coding_proof);
        decoded_coding.verify(&rs, &bad_wave_root).unwrap();

        // Honest parity pair MUST fail DaCodingFraudProof construction/verification.
        assert!(
            DaCodingFraudProof::build_from_grid(
                &rs,
                5,
                200,
                2,
                &bad_cells,
                &bad_commit,
                bad_wave_path,
                DaAxis::Row(3),
                21,
                10, // uncorrupted pair
            )
            .is_err()
        );

        // 2. AxisMismatchFraudProof (row tree commits cell_root_A, col tree commits cell_root_B).
        let mut row_cell_roots = [[0u8; 32]; DAS_2R * DAS_2R];
        for r in 0..DAS_2R {
            for c in 0..DAS_2R {
                row_cell_roots[r * DAS_2R + c] = compute_cell_root(&honest.cells[r][c]);
            }
        }
        let mut col_cell_roots = row_cell_roots;
        let mismatch_r = 9usize;
        let mismatch_c = 14usize;
        col_cell_roots[mismatch_r * DAS_2R + mismatch_c][0] ^= 0xFF;

        let mut row_roots = [[0u8; 32]; DAS_2R];
        let mut col_roots = [[0u8; 32]; DAS_2R];
        for r in 0..DAS_2R {
            row_roots[r] = merkle_root_das(&row_cell_roots[r * DAS_2R..(r + 1) * DAS_2R]).unwrap();
        }
        for c in 0..DAS_2R {
            let mut col_leaves = [[0u8; 32]; DAS_2R];
            for r in 0..DAS_2R {
                col_leaves[r] = col_cell_roots[r * DAS_2R + c];
            }
            col_roots[c] = merkle_root_das(&col_leaves).unwrap();
        }
        let mismatch_da_root = DaSquareCommitment::compute_da_root(&row_roots, &col_roots).unwrap();
        let mismatch_commit = DaSquareCommitment {
            shard_id: 5,
            wave_height: 200,
            matrix_idx: 2,
            row_roots,
            col_roots,
            da_root: mismatch_da_root,
        };
        da_roots[2] = mismatch_da_root;
        let mismatch_wave_root = compute_da_matrices_root(&da_roots).unwrap();
        let mismatch_wave_path = compute_da_matrices_path(&da_roots, 2).unwrap();

        let row_slice = &row_cell_roots[mismatch_r * DAS_2R..(mismatch_r + 1) * DAS_2R];
        let row_merkle_path = merkle_path_das::<DAS_ROW_COL_DEPTH>(row_slice, mismatch_c).unwrap();
        let mut col_slice = [[0u8; 32]; DAS_2R];
        for r in 0..DAS_2R {
            col_slice[r] = col_cell_roots[r * DAS_2R + mismatch_c];
        }
        let col_merkle_path = merkle_path_das::<DAS_ROW_COL_DEPTH>(&col_slice, mismatch_r).unwrap();

        let axis_proof = AxisMismatchFraudProof {
            shard_id: 5,
            wave_height: 200,
            matrix_idx: 2,
            row: mismatch_r as u8,
            col: mismatch_c as u8,
            row_cell_root: row_cell_roots[mismatch_r * DAS_2R + mismatch_c],
            row_merkle_path,
            row_axis_path: mismatch_commit
                .axis_path(DaAxis::Row(mismatch_r as u8))
                .unwrap(),
            col_cell_root: col_cell_roots[mismatch_r * DAS_2R + mismatch_c],
            col_merkle_path,
            col_axis_path: mismatch_commit
                .axis_path(DaAxis::Col(mismatch_c as u8))
                .unwrap(),
            da_matrices_path: mismatch_wave_path,
        };
        axis_proof.verify(&mismatch_wave_root).unwrap();
        let axis_wire = axis_proof.to_wire_bytes();
        assert!(axis_wire.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
        assert_eq!(
            AxisMismatchFraudProof::from_wire_bytes(&axis_wire).unwrap(),
            axis_proof
        );

        // Equal cell roots MUST fail AxisMismatchFraudProof verification.
        let mut fake_axis = axis_proof.clone();
        fake_axis.col_cell_root = fake_axis.row_cell_root;
        assert!(fake_axis.verify(&mismatch_wave_root).is_err());

        // 3. NonCanonicalSymbolFraudProof (commit PRIME_P inside raw cell (4, 12), pair 7).
        let nc_r = 4usize;
        let nc_c = 12usize;
        let nc_pair = 7usize;
        let mut raw_cell = [[0u8; 16]; DAS_CELL_ELEMS];
        for e in 0..DAS_CELL_ELEMS {
            raw_cell[e] = honest.cells[nc_r][nc_c][e].as_u128().to_le_bytes();
        }
        raw_cell[2 * nc_pair] = PRIME_P.to_le_bytes(); // Non-canonical == 2^127 - 1!
        let raw_pair_leaves = compute_raw_cell_pair_leaves(&raw_cell);
        let raw_cell_root = compute_raw_cell_root(&raw_cell);
        let pair_path = merkle_path_das::<DAS_CELL_PAIR_DEPTH>(&raw_pair_leaves, nc_pair).unwrap();

        let mut nc_cell_roots = row_cell_roots;
        nc_cell_roots[nc_r * DAS_2R + nc_c] = raw_cell_root;
        let nc_commit = DaSquareCommitment::from_cell_roots(5, 200, 2, &nc_cell_roots).unwrap();
        da_roots[2] = nc_commit.da_root;
        let nc_wave_root = compute_da_matrices_root(&da_roots).unwrap();
        let nc_wave_path = compute_da_matrices_path(&da_roots, 2).unwrap();
        let nc_row_slice = &nc_cell_roots[nc_r * DAS_2R..(nc_r + 1) * DAS_2R];
        let cell_axis_path = merkle_path_das::<DAS_ROW_COL_DEPTH>(nc_row_slice, nc_c).unwrap();

        let nc_proof = NonCanonicalSymbolFraudProof {
            shard_id: 5,
            wave_height: 200,
            matrix_idx: 2,
            row: nc_r as u8,
            col: nc_c as u8,
            pair_idx: nc_pair as u8,
            via_col_axis: false,
            s_even_le: raw_cell[2 * nc_pair],
            s_odd_le: raw_cell[2 * nc_pair + 1],
            pair_path,
            cell_axis_path,
            axis_root_path: nc_commit.axis_path(DaAxis::Row(nc_r as u8)).unwrap(),
            da_matrices_path: nc_wave_path,
        };
        nc_proof.verify(&nc_wave_root).unwrap();
        let nc_wire = nc_proof.to_wire_bytes();
        assert!(nc_wire.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
        assert_eq!(
            NonCanonicalSymbolFraudProof::from_wire_bytes(&nc_wire).unwrap(),
            nc_proof
        );

        // Encoding a canonical symbol (< PRIME_P) MUST fail NonCanonicalSymbolFraudProof.
        let mut fake_nc = nc_proof.clone();
        fake_nc.s_even_le = (PRIME_P - 1).to_le_bytes();
        assert!(fake_nc.verify(&nc_wave_root).is_err());

        // Encoding raw u128 square with a >= PRIME_P value MUST be rejected upfront by TwoDimRsDas.
        let mut raw_u128_grid = Box::new([[[0u128; DAS_CELL_ELEMS]; DAS_R]; DAS_R]);
        raw_u128_grid[2][3][5] = PRIME_P;
        assert!(matches!(
            rs.encode_raw_u128_square(5, 200, 2, &raw_u128_grid),
            Err(HyperscaleDasError::NonCanonicalSymbol {
                row: 2,
                col: 3,
                elem_idx: 5
            })
        ));
    }

    #[test]
    fn test_fractal_sum_tree_3_level_conservation_and_inclusion() {
        let mut tree = FractalSumTree::new();
        let vrnm = VERN_PER_VRNM as u128;

        // Populate shards across distinct buckets and regions.
        // Shard 0 (Bucket 0, Region 0): minted 1,000 VRNM, sent 200 VRNM outbound.
        let s0 = FractalSupplyVectorV3 {
            express: 700 * vrnm,
            shielded: 50 * vrnm,
            bonded: 40 * vrnm,
            burned: 10 * vrnm,
            minted: 1_000 * vrnm,
            cum_out: 200 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        tree.update_shard(0, [0x01u8; 32], s0).unwrap();

        // Shard 513 (Bucket 8, Region 1): minted 500 VRNM, received 120 VRNM inbound.
        let s513 = FractalSupplyVectorV3 {
            express: 600 * vrnm,
            shielded: 20 * vrnm,
            bonded: 0,
            burned: 0,
            minted: 500 * vrnm,
            cum_out: 0,
            cum_in: 120 * vrnm,
            cum_refunded: 0,
        };
        tree.update_shard(513, [0x02u8; 32], s513).unwrap();

        // Shard 4095 (Bucket 63, Region 7): minted 250 VRNM, sent 30 VRNM, refunded 10 VRNM.
        let s4095 = FractalSupplyVectorV3 {
            express: 230 * vrnm,
            shielded: 0,
            bonded: 0,
            burned: 0,
            minted: 250 * vrnm,
            cum_out: 30 * vrnm,
            cum_in: 0,
            cum_refunded: 10 * vrnm,
        };
        tree.update_shard(4095, [0xFFu8; 32], s4095).unwrap();

        // Verify 3-level rollup totals (shards -> 64 buckets -> 8 regions -> 1 global).
        assert_eq!(tree.bucket_sum(0).unwrap().minted, 1_000 * vrnm);
        assert_eq!(tree.region_sum(0).unwrap().minted, 1_000 * vrnm);
        assert_eq!(tree.region_sum(1).unwrap().cum_in, 120 * vrnm);
        assert_eq!(tree.region_sum(7).unwrap().cum_refunded, 10 * vrnm);

        let ckpt = tree
            .finalize_checkpoint(CheckpointSeq(1), 64, EmissionEpoch(0))
            .unwrap();
        assert_eq!(ckpt.global_supply.minted, 1_750 * vrnm);
        let in_flight = ckpt
            .global_supply
            .check_global_conservation(EmissionEpoch(0))
            .unwrap();
        assert_eq!(in_flight, (200 + 30 - 120 - 10) * vrnm);

        // Verify 3-level shard inclusion proof against GlobalCheckpointRoot.
        let proof = tree.build_shard_inclusion_proof(4095).unwrap();
        proof.verify(&ckpt.global_root).unwrap();

        // Adversarial fake cum_in (exceeding global cum_out) MUST fail global conservation!
        let bad_shard = FractalSupplyVectorV3 {
            express: 500 * vrnm,
            shielded: 0,
            bonded: 0,
            burned: 0,
            minted: 0,
            cum_out: 0,
            cum_in: 500 * vrnm, // 120 + 500 + 10 > 230 global cum_out!
            cum_refunded: 0,
        };
        tree.update_shard(42, [0x42u8; 32], bad_shard).unwrap();
        assert!(matches!(
            tree.finalize_checkpoint(CheckpointSeq(2), 96, EmissionEpoch(0)),
            Err(HyperscaleDasError::GlobalConservationViolation(_))
        ));
    }

    #[test]
    fn test_gross_delta_out_turnstile_cap_maturity_and_refund_monotonicity() {
        let vrnm = VERN_PER_VRNM as u128;
        let initial = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        // L_s = 10,000 VRNM -> L_s / 10 = 1,000 VRNM; bond = 500 VRNM -> cap = min(1,000, max(100, 500)) = 500 VRNM.
        let mut st =
            ShardTurnstileState::new(42, CheckpointSeq(10), initial, 500 * vrnm, 4_096).unwrap();
        assert_eq!(st.gross_turnstile_cap().unwrap(), 500 * vrnm);
        // 20% per-account sub-cap = 100 VRNM.
        assert_eq!(st.per_account_sub_cap().unwrap(), 100 * vrnm);

        // Single account exceeding 20% sub-cap (101 VRNM) MUST be rejected.
        assert!(matches!(
            st.record_outbound_teleport([1u8; 32], 101 * vrnm),
            Err(HyperscaleDasError::AccountSubCapExceeded { .. })
        ));

        // 5 distinct accounts sending 100 VRNM each saturate the 500 VRNM cap with EIP-1559 ramp.
        let m1 = st.record_outbound_teleport([1u8; 32], 100 * vrnm).unwrap();
        assert_eq!(m1, 10_000); // 20% util <= 50% -> 1.0x
        let m2 = st.record_outbound_teleport([2u8; 32], 100 * vrnm).unwrap();
        assert_eq!(m2, 10_000); // 40% util <= 50% -> 1.0x
        let m3 = st.record_outbound_teleport([3u8; 32], 100 * vrnm).unwrap();
        assert!(m3 > 10_000); // 60% util > 50% -> fee multiplier ramps!
        let _m4 = st.record_outbound_teleport([4u8; 32], 100 * vrnm).unwrap();
        let m5 = st.record_outbound_teleport([5u8; 32], 100 * vrnm).unwrap();
        assert_eq!(m5, 640_000); // 100% util -> 64x cap!

        // Any extra 1 vern exceeds gross cap!
        assert!(matches!(
            st.record_outbound_teleport([6u8; 32], 1),
            Err(HyperscaleDasError::TurnstileCapExceeded { .. })
        ));

        // R2-CRIT-02 adversarial test: malicious shard tries to bypass 500 VRNM cap by forging
        // cum_in = 800 VRNM alongside cum_out = 800 VRNM (so net_out == 0!).
        // Strictly GROSS TurnstileCap MUST REJECT because delta_out = 800 > 500!
        let forged_net_zero = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 800 * vrnm,
            cum_in: 800 * vrnm,
            cum_refunded: 0,
        };
        assert!(matches!(
            st.apply_checkpoint_transition(CheckpointSeq(11), forged_net_zero, 500 * vrnm),
            Err(HyperscaleDasError::TurnstileCapExceeded { .. })
        ));

        // Valid transition within gross cap succeeds (matches gross_out_this_ckpt == 500 VRNM).
        let valid_next = FractalSupplyVectorV3 {
            express: 9_500 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        st.apply_checkpoint_transition(CheckpointSeq(11), valid_next, 500 * vrnm)
            .unwrap();

        // Build real FractalSumTree + outbox commitments for Shard 7 (sender) and Shard 42 (receiver/sender).
        let mut tree = FractalSumTree::new();
        let s7_supply = FractalSupplyVectorV3 {
            express: 9_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_000 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let s9_supply = FractalSupplyVectorV3 {
            express: 9_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_000 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let s7_records = vec![
            TeleportOutboxRecord {
                src_shard_id: 7,
                dst_shard_id: 42,
                src_checkpoint_seq: CheckpointSeq(11),
                src_timestamp_secs: 1_000,
                outbox_index: 0,
                sender: [0x11u8; 32],
                recipient: [0x22u8; 32],
                amount: 10 * vrnm,
            },
            TeleportOutboxRecord {
                src_shard_id: 7,
                dst_shard_id: 42,
                src_checkpoint_seq: CheckpointSeq(11),
                src_timestamp_secs: 1_000,
                outbox_index: 1,
                sender: [0x12u8; 32],
                recipient: [0x23u8; 32],
                amount: 20 * vrnm,
            },
        ];
        let s9_records = vec![TeleportOutboxRecord {
            src_shard_id: 9,
            dst_shard_id: 42,
            src_checkpoint_seq: CheckpointSeq(11),
            src_timestamp_secs: 1_000,
            outbox_index: 0,
            sender: [0x19u8; 32],
            recipient: [0x29u8; 32],
            amount: 15 * vrnm,
        }];
        let s42_records = vec![TeleportOutboxRecord {
            src_shard_id: 42,
            dst_shard_id: 7,
            src_checkpoint_seq: CheckpointSeq(11),
            src_timestamp_secs: 1_000,
            outbox_index: 0,
            sender: [0x42u8; 32],
            recipient: [0x77u8; 32],
            amount: 10 * vrnm,
        }];
        let empty_spent = ShardTurnstileState::new(7, CheckpointSeq(11), s7_supply, 500 * vrnm, 4_096)
            .unwrap()
            .spent_nullifiers_root()
            .unwrap();
        let empty_claims = empty_inbound_claims_root();
        let s7_state_root = compute_shard_state_root_v4(
            &[0xA7u8; 32],
            &TeleportOutboxRecord::compute_outbox_root(&s7_records).unwrap(),
            &empty_spent,
            &empty_claims,
        );
        let s9_state_root = compute_shard_state_root_v4(
            &[0xA9u8; 32],
            &TeleportOutboxRecord::compute_outbox_root(&s9_records).unwrap(),
            &empty_spent,
            &empty_claims,
        );
        let s42_state_root = st
            .compute_state_root(
                &[0x42u8; 32],
                &TeleportOutboxRecord::compute_outbox_root(&s42_records).unwrap(),
            )
            .unwrap();
        tree.update_shard(7, s7_state_root, s7_supply).unwrap();
        tree.update_shard(9, s9_state_root, s9_supply).unwrap();
        tree.update_shard(42, s42_state_root, valid_next).unwrap();
        let src_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(11), 1_000, EmissionEpoch(0))
            .unwrap();
        let s7_incl = tree.build_shard_inclusion_proof(7).unwrap();
        let s9_incl = tree.build_shard_inclusion_proof(9).unwrap();
        let s42_incl = tree.build_shard_inclusion_proof(42).unwrap();

        let outbox_s7_0 = TeleportOutboxInclusionProof::build(
            &s7_records,
            0,
            [0xA7u8; 32],
            empty_spent,
            empty_claims,
            s7_incl.clone(),
        )
        .unwrap();
        let outbox_s7_1 = TeleportOutboxInclusionProof::build(
            &s7_records,
            1,
            [0xA7u8; 32],
            empty_spent,
            empty_claims,
            s7_incl,
        )
        .unwrap();
        let outbox_s9_0 = TeleportOutboxInclusionProof::build(
            &s9_records,
            0,
            [0xA9u8; 32],
            empty_spent,
            empty_claims,
            s9_incl,
        )
        .unwrap();
        let outbox_s42_0 = TeleportOutboxInclusionProof::build(
            &s42_records,
            0,
            [0x42u8; 32],
            st.spent_nullifiers_root().unwrap(),
            st.inbound_claims_root(),
            s42_incl,
        )
        .unwrap();

        // Advance global checkpoint past T_maturity (t = 1,064) and freeze Shard 9.
        tree.freeze_shard(9).unwrap();
        let matured_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(12), 1_064, EmissionEpoch(0))
            .unwrap();
        let matured_incl = tree.build_shard_inclusion_proof(42).unwrap();

        // Premature claim at +63 s MUST fail (`T_maturity = 64 s`).
        assert!(matches!(
            st.claim_matured_teleport(
                &outbox_s7_0,
                &src_ckpt,
                &src_ckpt.global_root,
                &matured_ckpt,
                &matured_incl,
                &matured_ckpt.global_root,
                1_063,
            ),
            Err(HyperscaleDasError::TeleportNotMatured { .. })
        ));
        // Claim at +64 s succeeds, and replay of same scoped nullifier MUST fail.
        let claimed = st
            .claim_matured_teleport(
                &outbox_s7_0,
                &src_ckpt,
                &src_ckpt.global_root,
                &matured_ckpt,
                &matured_incl,
                &matured_ckpt.global_root,
                1_064,
            )
            .unwrap();
        assert_eq!(claimed, 10 * vrnm);
        assert_eq!(
            st.claim_matured_teleport(
                &outbox_s7_0,
                &src_ckpt,
                &src_ckpt.global_root,
                &matured_ckpt,
                &matured_incl,
                &matured_ckpt.global_root,
                1_065,
            ),
            Err(HyperscaleDasError::ScopedTeleportNullifierReplayed {
                src_shard_id: 7,
                src_checkpoint_seq: 11,
                outbox_index: 0,
            })
        );
        // Claim from frozen source shard 9 MUST fail.
        assert_eq!(
            st.claim_matured_teleport(
                &outbox_s9_0,
                &src_ckpt,
                &src_ckpt.global_root,
                &matured_ckpt,
                &matured_incl,
                &matured_ckpt.global_root,
                1_064,
            ),
            Err(HyperscaleDasError::ShardFrozen(9))
        );
        // Expired claim at +513 s MUST fail.
        assert!(matches!(
            st.claim_matured_teleport(
                &outbox_s7_1,
                &src_ckpt,
                &src_ckpt.global_root,
                &matured_ckpt,
                &matured_incl,
                &matured_ckpt.global_root,
                1_513,
            ),
            Err(HyperscaleDasError::TeleportExpired { .. })
        ));

        // Build post-TTL checkpoint (t = 1,520 > 1,000 + 512) proving Shard 7 never claimed s42_records[0].
        let dst_s7_turnstile =
            ShardTurnstileState::new(7, CheckpointSeq(12), s7_supply, 500 * vrnm, 4_096).unwrap();
        let post_ttl_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(13), 1_520, EmissionEpoch(0))
            .unwrap();
        let dst_s7_post_incl = tree.build_shard_inclusion_proof(7).unwrap();
        let non_claim_proof = dst_s7_turnstile
            .build_non_claim_proof(
                42,
                CheckpointSeq(11),
                0,
                [0xA7u8; 32],
                TeleportOutboxRecord::compute_outbox_root(&s7_records).unwrap(),
                dst_s7_post_incl,
            )
            .unwrap();

        // Refund before 768 s MUST fail; at 768 s succeeds and stages refund without mutating prev_supply!
        let cap_before_refund = st.gross_turnstile_cap().unwrap();
        assert!(matches!(
            st.refund_expired_outbound_teleport(
                &outbox_s42_0,
                &src_ckpt,
                &src_ckpt.global_root,
                &non_claim_proof,
                &post_ttl_ckpt,
                &post_ttl_ckpt.global_root,
                1_767,
            ),
            Err(HyperscaleDasError::RefundWindowNotOpen { .. })
        ));
        let new_ref = st
            .refund_expired_outbound_teleport(
                &outbox_s42_0,
                &src_ckpt,
                &src_ckpt.global_root,
                &non_claim_proof,
                &post_ttl_ckpt,
                &post_ttl_ckpt.global_root,
                1_768,
            )
            .unwrap();
        assert_eq!(new_ref, 10 * vrnm);
        assert_eq!(st.gross_turnstile_cap().unwrap(), cap_before_refund);
        assert_eq!(st.prev_supply.cum_refunded, 0);
        assert_eq!(st.staged_refunded_this_ckpt, 10 * vrnm);
        // Replaying outbox refund index 0 MUST fail.
        assert_eq!(
            st.refund_expired_outbound_teleport(
                &outbox_s42_0,
                &src_ckpt,
                &src_ckpt.global_root,
                &non_claim_proof,
                &post_ttl_ckpt,
                &post_ttl_ckpt.global_root,
                1_770,
            ),
            Err(HyperscaleDasError::ScopedTeleportNullifierReplayed {
                src_shard_id: 42,
                src_checkpoint_seq: 11,
                outbox_index: 0,
            })
        );

        // Commit checkpoint 12 reconciling staged_in = 10 VRNM and staged_refunded = 10 VRNM.
        let ckpt12_supply = FractalSupplyVectorV3 {
            express: 9_520 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 10 * vrnm,
            cum_refunded: 10 * vrnm,
        };
        st.apply_checkpoint_transition(CheckpointSeq(12), ckpt12_supply, 500 * vrnm)
            .unwrap();

        // Decreasing cum_refunded on checkpoint 13 MUST be rejected (strict monotonicity).
        let regressing_refund = FractalSupplyVectorV3 {
            express: 9_515 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 10 * vrnm,
            cum_refunded: 5 * vrnm,
        };
        assert!(matches!(
            st.apply_checkpoint_transition(CheckpointSeq(13), regressing_refund, 500 * vrnm),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));
    }

    #[test]
    fn test_teleport_nullifier_bitmap_replay_and_bounded_wire() {
        let mut bm = TeleportNullifierBitmap::new(1_000).unwrap();
        assert!(!bm.is_set(777).unwrap());
        bm.mark_spent(777).unwrap();
        assert!(bm.is_set(777).unwrap());
        assert_eq!(bm.spent_count(), 1);
        assert_eq!(
            bm.mark_spent(777),
            Err(HyperscaleDasError::TeleportNullifierReplayed(777))
        );
        assert!(matches!(
            bm.mark_spent(1_000),
            Err(HyperscaleDasError::BitmapIndexOutOfRange { .. })
        ));

        let wire = bm.to_wire_bytes();
        let decoded = TeleportNullifierBitmap::from_wire_bytes(&wire).unwrap();
        assert_eq!(decoded, bm);
        assert!(ct_eq_32(&decoded.digest(), &bm.digest()));

        // Stray padding bit beyond capacity_bits MUST be rejected on wire decode.
        let mut bad_wire = wire.clone();
        let last = bad_wire.len() - 1;
        bad_wire[last] |= 0x80;
        assert!(TeleportNullifierBitmap::from_wire_bytes(&bad_wire).is_err());

        // Oversized capacity (> 200 KiB) MUST be rejected.
        assert!(TeleportNullifierBitmap::new(MAX_TELEPORT_BITMAP_BITS + 1).is_err());
    }

    #[test]
    fn test_liveness_glass_break_proof_verifier_forbids_expansion_and_downgrade() {
        let mut tree = FractalSumTree::new();
        let vrnm = VERN_PER_VRNM as u128;
        let vec_s42 = FractalSupplyVectorV3 {
            express: 100 * vrnm,
            shielded: 0,
            bonded: 0,
            burned: 0,
            minted: 100 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        tree.update_shard(42, [0x42u8; 32], vec_s42).unwrap();
        tree.freeze_shard(42).unwrap();
        let ckpt = tree
            .finalize_checkpoint(CheckpointSeq(50), 7 * ROTATION_EPOCH_SECS + 100, EmissionEpoch(2))
            .unwrap();
        let inclusion = tree.build_shard_inclusion_proof(42).unwrap();
        let beacon_rand = [0x99u8; 32];
        let binding = derive_reconstitution_binding(
            &beacon_rand,
            RotationEpoch(8),
            42,
            &ckpt.global_root,
            &inclusion.shard_state_root,
        );

        let proof = LivenessGlassBreakProof {
            stalled_shard_id: 42,
            anchored_global_ckpt: ckpt,
            shard_inclusion_proof: inclusion,
            stalled_rotation_epoch: RotationEpoch(7),
            reconstitution_rotation_epoch: RotationEpoch(8),
            committee_size: 768,
            quorum_size: 538, // floor(0.70 * 768) + 1
            beacon_randomness: beacon_rand,
            new_committee_binding: binding,
        };
        proof
            .verify(
                768,
                &ckpt.global_root,
                RotationEpoch(7),
                RotationEpoch(8),
                &beacon_rand,
            )
            .unwrap();

        // Mid-epoch reconstitution (same RotationEpoch) MUST fail!
        let mut mid_epoch = proof.clone();
        mid_epoch.reconstitution_rotation_epoch = RotationEpoch(7);
        assert!(
            mid_epoch
                .verify(
                    768,
                    &ckpt.global_root,
                    RotationEpoch(7),
                    RotationEpoch(7),
                    &beacon_rand,
                )
                .is_err()
        );

        // Legacy m -> 2m expansion MUST fail!
        let mut expanded = proof.clone();
        expanded.committee_size = 768;
        assert!(
            expanded
                .verify(
                    384,
                    &ckpt.global_root,
                    RotationEpoch(7),
                    RotationEpoch(8),
                    &beacon_rand,
                )
                .is_err()
        );

        // Quorum downgrade below alpha = 0.70 MUST fail!
        let mut downgraded = proof.clone();
        downgraded.quorum_size = 513;
        assert!(
            downgraded
                .verify(
                    768,
                    &ckpt.global_root,
                    RotationEpoch(7),
                    RotationEpoch(8),
                    &beacon_rand,
                )
                .is_err()
        );
    }

    #[test]
    fn test_hyperscale_nic_budget_strictly_under_600_mbps_for_all_profiles_and_roles() {
        for profile in [
            HyperscaleProfile::V3A,
            HyperscaleProfile::V3B,
            HyperscaleProfile::V3D,
        ] {
            for role in [
                DisjointValidatorRole::RegAgg,
                DisjointValidatorRole::Watchtower,
            ] {
                let budget = HyperscaleNicBudget::compute(profile, role).unwrap();
                assert!(budget.uses_pure_raw_wots_only);
                assert!(
                    budget.fits_commodity_1gbps_vps(),
                    "profile={profile:?} role={role:?} exceeded 600 Mbps: {:.2} Mbps",
                    budget.combined_mbps()
                );
                assert!(budget.combined_bps < COMMODITY_VPS_COMBINED_CEILING_BPS);
            }
        }

        // Exact 1.024B L1 TPS assertions for V3-B and V3-D.
        let v3b_ra =
            HyperscaleNicBudget::compute(HyperscaleProfile::V3B, DisjointValidatorRole::RegAgg)
                .unwrap();
        let v3b_wt =
            HyperscaleNicBudget::compute(HyperscaleProfile::V3B, DisjointValidatorRole::Watchtower)
                .unwrap();
        let v3d_ra =
            HyperscaleNicBudget::compute(HyperscaleProfile::V3D, DisjointValidatorRole::RegAgg)
                .unwrap();
        let v3d_wt =
            HyperscaleNicBudget::compute(HyperscaleProfile::V3D, DisjointValidatorRole::Watchtower)
                .unwrap();

        assert_eq!(v3b_ra.global_l1_tps, 1_024_000_000);
        assert_eq!(v3d_ra.global_l1_tps, 1_024_000_000);
        assert_eq!(v3d_ra.matrices_per_wave, 25);
        assert_eq!(v3b_ra.matrices_per_wave, 13);

        // Verify key row numbers match Blueprint v3 section 4.3.
        assert!((v3d_ra.row2_home_shard_data.in_mbps() - 72.0).abs() < 0.01);
        assert!((v3d_ra.row3_wots_bft_votes.in_mbps() - 50.20).abs() < 0.02);
        assert!((v3d_ra.row4_ext_da_stripe_custody.in_mbps() - 23.99).abs() < 0.02);
        assert!((v3d_ra.row6_disjoint_role.in_mbps() - 67.57).abs() < 0.02);
        assert!((v3d_ra.row6_disjoint_role.out_mbps() - 72.57).abs() < 0.02);
        assert!((v3d_wt.row6_disjoint_role.in_mbps() - 80.00).abs() < 0.01);
        assert!((v3d_wt.row6_disjoint_role.out_mbps() - 5.00).abs() < 0.01);
        assert!((v3b_wt.row6_disjoint_role.in_mbps() - 80.00).abs() < 0.01);
        assert!((v3b_wt.row6_disjoint_role.out_mbps() - 10.00).abs() < 0.01);

        // Strictly < 600 Mbps across all 1.024B profiles & both disjoint roles.
        assert!(v3b_ra.combined_mbps() < 600.0);
        assert!(v3b_wt.combined_mbps() < 600.0);
        assert!(v3d_ra.combined_mbps() < 600.0);
        assert!(v3d_wt.combined_mbps() < 600.0);
    }

    #[test]
    fn test_column_axis_coding_fraud_and_bounded_cell_sample_decoder() {
        let rs = TwoDimRsDas::new();
        let data = deterministic_data_square(2026);
        let honest = rs.encode_square(11, 333, 5, &data).unwrap();

        // Corrupt a parity row cell on column 19 (row 27, col 19, odd symbol of pair 4 -> elem 9).
        let mut bad_cells = honest.cells.clone();
        bad_cells[27][19][9] = bad_cells[27][19][9].add(PublicField::from_u64(42));
        let bad_commit = DaSquareCommitment::from_cells(11, 333, 5, &bad_cells).unwrap();
        let mut da_roots = [[0x22u8; 32]; 8];
        da_roots[5] = bad_commit.da_root;
        let wave_root = compute_da_matrices_root(&da_roots).unwrap();
        let wave_path = compute_da_matrices_path(&da_roots, 5).unwrap();

        let col_proof = DaCodingFraudProof::build_from_grid(
            &rs,
            11,
            333,
            5,
            &bad_cells,
            &bad_commit,
            wave_path,
            DaAxis::Col(19),
            27,
            4,
        )
        .unwrap();
        col_proof.verify(&rs, &wave_root).unwrap();
        let wire = col_proof.to_wire_bytes();
        assert_eq!(DaCodingFraudProof::from_wire_bytes(&wire).unwrap(), col_proof);

        // Bounded DasCellSample wire decoder rejects non-canonical symbol, bad length, bad coords.
        let sample = honest.open_cell_sample(2, 3, wave_path).unwrap();
        let mut sample_wire = sample.to_wire_bytes();
        // Inject PRIME_P at symbol 0 (offset 16..32).
        sample_wire[16..32].copy_from_slice(&PRIME_P.to_le_bytes());
        assert!(matches!(
            DasCellSample::from_wire_bytes(&sample_wire),
            Err(HyperscaleDasError::NonCanonicalSymbol { elem_idx: 0, .. })
        ));

        // Bad coordinate (matrix_idx = 32 out of bounds).
        let mut bad_coord_wire = sample.to_wire_bytes();
        bad_coord_wire[10] = 32;
        assert!(matches!(
            DasCellSample::from_wire_bytes(&bad_coord_wire),
            Err(HyperscaleDasError::InvalidCoordinate { matrix_idx: 32, .. })
        ));

        // Truncated wire length MUST fail cleanly.
        assert!(matches!(
            DasCellSample::from_wire_bytes(&sample_wire[..100]),
            Err(HyperscaleDasError::WireLengthMismatch { .. })
        ));
    }

    #[test]
    fn test_typed_maturity_window_and_col_non_canonical_fraud() {
        assert!(MaturityWindow::new(16, 63).is_err());
        assert!(MaturityWindow::new(0, 64).is_err());
        assert_eq!(MaturityWindow::new(16, 64).unwrap().required_checkpoints(), 4);
        assert_eq!(MaturityWindow::new(32, 64).unwrap().required_checkpoints(), 2);

        // NonCanonicalSymbolFraudProof verified along the column axis (`via_col_axis = true`).
        let rs = TwoDimRsDas::new();
        let data = deterministic_data_square(31415);
        let honest = rs.encode_square(8, 700, 1, &data).unwrap();
        let mut cell_roots = [[0u8; 32]; DAS_2R * DAS_2R];
        for r in 0..DAS_2R {
            for c in 0..DAS_2R {
                cell_roots[r * DAS_2R + c] = compute_cell_root(&honest.cells[r][c]);
            }
        }
        let nc_r = 25usize;
        let nc_c = 30usize;
        let nc_pair = 15usize;
        let mut raw_cell = [[0u8; 16]; DAS_CELL_ELEMS];
        for e in 0..DAS_CELL_ELEMS {
            raw_cell[e] = honest.cells[nc_r][nc_c][e].as_u128().to_le_bytes();
        }
        raw_cell[2 * nc_pair + 1] = u128::MAX.to_le_bytes();
        let raw_pair_leaves = compute_raw_cell_pair_leaves(&raw_cell);
        cell_roots[nc_r * DAS_2R + nc_c] = compute_raw_cell_root(&raw_cell);
        let commit = DaSquareCommitment::from_cell_roots(8, 700, 1, &cell_roots).unwrap();
        let da_roots = [[0u8; 32], commit.da_root];
        let wave_root = compute_da_matrices_root(&da_roots).unwrap();
        let wave_path = compute_da_matrices_path(&da_roots, 1).unwrap();

        let mut col_leaves = [[0u8; 32]; DAS_2R];
        for r in 0..DAS_2R {
            col_leaves[r] = cell_roots[r * DAS_2R + nc_c];
        }
        let nc_col_proof = NonCanonicalSymbolFraudProof {
            shard_id: 8,
            wave_height: 700,
            matrix_idx: 1,
            row: nc_r as u8,
            col: nc_c as u8,
            pair_idx: nc_pair as u8,
            via_col_axis: true,
            s_even_le: raw_cell[2 * nc_pair],
            s_odd_le: raw_cell[2 * nc_pair + 1],
            pair_path: merkle_path_das::<DAS_CELL_PAIR_DEPTH>(&raw_pair_leaves, nc_pair).unwrap(),
            cell_axis_path: merkle_path_das::<DAS_ROW_COL_DEPTH>(&col_leaves, nc_r).unwrap(),
            axis_root_path: commit.axis_path(DaAxis::Col(nc_c as u8)).unwrap(),
            da_matrices_path: wave_path,
        };
        nc_col_proof.verify(&wave_root).unwrap();
        let wire = nc_col_proof.to_wire_bytes();
        assert_eq!(
            NonCanonicalSymbolFraudProof::from_wire_bytes(&wire).unwrap(),
            nc_col_proof
        );
    }

    #[test]
    fn test_crit01_claim_then_refund_double_spend_turnstile_inflation_and_atomic_bitmap_blocked() {
        let vrnm = VERN_PER_VRNM as u128;
        let src_supply = FractalSupplyVectorV3 {
            express: 9_900 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 100 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let dst_supply = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let mut src_ts =
            ShardTurnstileState::new(10, CheckpointSeq(1), src_supply, 500 * vrnm, 1_024).unwrap();
        let mut dst_ts =
            ShardTurnstileState::new(20, CheckpointSeq(1), dst_supply, 500 * vrnm, 1_024).unwrap();

        let rec_claimed = TeleportOutboxRecord {
            src_shard_id: 10,
            dst_shard_id: 20,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 2_000,
            outbox_index: 0,
            sender: [0x10u8; 32],
            recipient: [0x20u8; 32],
            amount: 40 * vrnm,
        };
        let rec_unclaimed = TeleportOutboxRecord {
            src_shard_id: 10,
            dst_shard_id: 20,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 2_000,
            outbox_index: 1,
            sender: [0x11u8; 32],
            recipient: [0x21u8; 32],
            amount: 60 * vrnm,
        };
        let rec_over_cum_out = TeleportOutboxRecord {
            src_shard_id: 10,
            dst_shard_id: 20,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 2_000,
            outbox_index: 2,
            sender: [0x12u8; 32],
            recipient: [0x22u8; 32],
            amount: 200 * vrnm, // exceeds src_supply.cum_out = 100 VRNM!
        };
        let src_records = vec![rec_claimed, rec_unclaimed, rec_over_cum_out];
        let src_outbox_root = TeleportOutboxRecord::compute_outbox_root(&src_records).unwrap();
        let dst_empty_outbox = TeleportOutboxRecord::compute_outbox_root(&[]).unwrap();

        let mut tree = FractalSumTree::new();
        tree.update_shard(
            10,
            src_ts
                .compute_state_root(&[0x10u8; 32], &src_outbox_root)
                .unwrap(),
            src_supply,
        )
        .unwrap();
        tree.update_shard(
            20,
            dst_ts
                .compute_state_root(&[0x20u8; 32], &dst_empty_outbox)
                .unwrap(),
            dst_supply,
        )
        .unwrap();
        let src_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(1), 2_000, EmissionEpoch(0))
            .unwrap();
        let src_incl = tree.build_shard_inclusion_proof(10).unwrap();

        let outbox_p0 = TeleportOutboxInclusionProof::build(
            &src_records,
            0,
            [0x10u8; 32],
            src_ts.spent_nullifiers_root().unwrap(),
            src_ts.inbound_claims_root(),
            src_incl.clone(),
        )
        .unwrap();
        let outbox_p1 = TeleportOutboxInclusionProof::build(
            &src_records,
            1,
            [0x10u8; 32],
            src_ts.spent_nullifiers_root().unwrap(),
            src_ts.inbound_claims_root(),
            src_incl.clone(),
        )
        .unwrap();
        let outbox_p2 = TeleportOutboxInclusionProof::build(
            &src_records,
            2,
            [0x10u8; 32],
            src_ts.spent_nullifiers_root().unwrap(),
            src_ts.inbound_claims_root(),
            src_incl,
        )
        .unwrap();

        // Advance to matured checkpoint at t = 2,064 and claim outbox_index 0 on dst Shard 20.
        let mat_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(2), 2_064, EmissionEpoch(0))
            .unwrap();
        let mat_incl = tree.build_shard_inclusion_proof(20).unwrap();
        dst_ts
            .claim_matured_teleport(
                &outbox_p0,
                &src_ckpt,
                &src_ckpt.global_root,
                &mat_ckpt,
                &mat_incl,
                &mat_ckpt.global_root,
                2_064,
            )
            .unwrap();

        // Commit dst Shard 20's updated spent_nullifiers_root + inbound_claims_root into post-TTL checkpoint (t = 2,520 > 2,000 + 512).
        let dst_supply_after = FractalSupplyVectorV3 {
            express: 10_040 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 40 * vrnm,
            cum_refunded: 0,
        };
        tree.update_shard(
            20,
            dst_ts
                .compute_state_root(&[0x20u8; 32], &dst_empty_outbox)
                .unwrap(),
            dst_supply_after,
        )
        .unwrap();
        let post_ttl_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(3), 2_520, EmissionEpoch(0))
            .unwrap();
        let dst_post_incl = tree.build_shard_inclusion_proof(20).unwrap();

        // 1. CRIT-01: Claim-then-refund double-spend on outbox_index 0 MUST fail!
        assert!(matches!(
            dst_ts.build_non_claim_proof(
                10,
                CheckpointSeq(1),
                0,
                [0x20u8; 32],
                dst_empty_outbox,
                dst_post_incl.clone(),
            ),
            Err(HyperscaleDasError::InvalidNonClaimProof(_))
        ));
        // Even if attacker tries to pass stale pre-claim checkpoint (t = 2,000 <= 2,512) as post_ttl_ckpt:
        let stale_dst_ts =
            ShardTurnstileState::new(20, CheckpointSeq(1), dst_supply, 500 * vrnm, 1_024).unwrap();
        let stale_nc = stale_dst_ts
            .build_non_claim_proof(
                10,
                CheckpointSeq(1),
                0,
                [0x20u8; 32],
                dst_empty_outbox,
                tree.build_shard_inclusion_proof(20).unwrap(),
            )
            .unwrap();
        assert!(matches!(
            src_ts.refund_expired_outbound_teleport(
                &outbox_p0,
                &src_ckpt,
                &src_ckpt.global_root,
                &stale_nc,
                &src_ckpt,
                &src_ckpt.global_root,
                2_768,
            ),
            Err(HyperscaleDasError::StaleCheckpoint { .. })
        ));

        // 2. CRIT-01: Refund exceeding prev_supply.cum_out MUST fail WITHOUT burning bitmap bit 2!
        let nc_p2 = dst_ts
            .build_non_claim_proof(
                10,
                CheckpointSeq(1),
                2,
                [0x20u8; 32],
                dst_empty_outbox,
                dst_post_incl.clone(),
            )
            .unwrap();
        assert!(matches!(
            src_ts.refund_expired_outbound_teleport(
                &outbox_p2,
                &src_ckpt,
                &src_ckpt.global_root,
                &nc_p2,
                &post_ttl_ckpt,
                &post_ttl_ckpt.global_root,
                2_768,
            ),
            Err(HyperscaleDasError::RefundExceedsOutboundSupply { .. })
        ));
        // Atomic check: bit 2 was NOT burned on failed refund!
        assert!(
            src_ts
                .refunded_outbox_bitmaps
                .get(&1)
                .map_or(true, |bm| !bm.is_set(2).unwrap())
        );

        // 3. Valid unclaimed outbox_index 1 (KeyPresentBitUnset path!) succeeds and NEVER inflates TurnstileCap!
        let cap_before = src_ts.gross_turnstile_cap().unwrap();
        let nc_p1 = dst_ts
            .build_non_claim_proof(
                10,
                CheckpointSeq(1),
                1,
                [0x20u8; 32],
                dst_empty_outbox,
                dst_post_incl,
            )
            .unwrap();
        let proj = src_ts
            .refund_expired_outbound_teleport(
                &outbox_p1,
                &src_ckpt,
                &src_ckpt.global_root,
                &nc_p1,
                &post_ttl_ckpt,
                &post_ttl_ckpt.global_root,
                2_768,
            )
            .unwrap();
        assert_eq!(proj, 60 * vrnm);
        assert_eq!(src_ts.gross_turnstile_cap().unwrap(), cap_before);
        assert_eq!(src_ts.prev_supply.express, 9_900 * vrnm);
    }

    #[test]
    fn test_crit02_stale_ckpt_freeze_bypass_self_teleport_and_cross_shard_nullifier_isolation() {
        let vrnm = VERN_PER_VRNM as u128;
        let base_supply = FractalSupplyVectorV3 {
            express: 9_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_000 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let mut dst_ts =
            ShardTurnstileState::new(30, CheckpointSeq(1), base_supply, 500 * vrnm, 1_024).unwrap();
        let empty_spent = dst_ts.spent_nullifiers_root().unwrap();

        let rec_s1 = TeleportOutboxRecord {
            src_shard_id: 1,
            dst_shard_id: 30,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 5_000,
            outbox_index: 0,
            sender: [0x01u8; 32],
            recipient: [0x30u8; 32],
            amount: 50 * vrnm,
        };
        let rec_s2 = TeleportOutboxRecord {
            src_shard_id: 2,
            dst_shard_id: 30,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 5_000,
            outbox_index: 0, // Same outbox_index = 0 on DIFFERENT source shard!
            sender: [0x02u8; 32],
            recipient: [0x30u8; 32],
            amount: 50 * vrnm,
        };
        let rec_self = TeleportOutboxRecord {
            src_shard_id: 30,
            dst_shard_id: 30,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 5_000,
            outbox_index: 0,
            sender: [0x30u8; 32],
            recipient: [0x30u8; 32],
            amount: 50 * vrnm,
        };

        let mut tree = FractalSumTree::new();
        let empty_claims = empty_inbound_claims_root();
        for (sid, recs) in [(1u16, vec![rec_s1]), (2u16, vec![rec_s2]), (30u16, vec![rec_self])] {
            let root = compute_shard_state_root_v4(
                &[sid as u8; 32],
                &TeleportOutboxRecord::compute_outbox_root(&recs).unwrap(),
                &empty_spent,
                &empty_claims,
            );
            tree.update_shard(sid, root, base_supply).unwrap();
        }
        let ckpt1 = tree
            .finalize_checkpoint(CheckpointSeq(1), 5_000, EmissionEpoch(0))
            .unwrap();
        let incl1_s1 = tree.build_shard_inclusion_proof(1).unwrap();
        let incl1_s2 = tree.build_shard_inclusion_proof(2).unwrap();
        let incl1_s30 = tree.build_shard_inclusion_proof(30).unwrap();

        let p_s1 = TeleportOutboxInclusionProof::build(
            &[rec_s1],
            0,
            [1u8; 32],
            empty_spent,
            empty_claims,
            incl1_s1,
        )
        .unwrap();
        let p_s2 = TeleportOutboxInclusionProof::build(
            &[rec_s2],
            0,
            [2u8; 32],
            empty_spent,
            empty_claims,
            incl1_s2,
        )
        .unwrap();
        let p_self = TeleportOutboxInclusionProof::build(
            &[rec_self],
            0,
            [30u8; 32],
            empty_spent,
            empty_claims,
            incl1_s30.clone(),
        )
        .unwrap();

        // Watchtower freezes Shard 1 at t = 5,012 before T_maturity (5,064)!
        tree.freeze_shard(1).unwrap();
        let ckpt2 = tree
            .finalize_checkpoint(CheckpointSeq(2), 5_064, EmissionEpoch(0))
            .unwrap();
        let incl2_s30 = tree.build_shard_inclusion_proof(30).unwrap();

        // 1. CRIT-02: Passing stale pre-freeze ckpt1 (t = 5,000 < 5,064) as matured_global_ckpt MUST FAIL!
        assert!(matches!(
            dst_ts.claim_matured_teleport(
                &p_s1,
                &ckpt1,
                &ckpt1.global_root,
                &ckpt1,
                &incl1_s30,
                &ckpt1.global_root,
                5_064,
            ),
            Err(HyperscaleDasError::StaleCheckpoint { .. })
        ));

        // 2. CRIT-02: Passing matured ckpt2 rejects frozen Shard 1; clearing frozen bit fails Merkle check!
        assert_eq!(
            dst_ts.claim_matured_teleport(
                &p_s1,
                &ckpt1,
                &ckpt1.global_root,
                &ckpt2,
                &incl2_s30,
                &ckpt2.global_root,
                5_064,
            ),
            Err(HyperscaleDasError::ShardFrozen(1))
        );
        let mut tampered_ckpt2 = ckpt2;
        tampered_ckpt2.frozen_shard_bitmap = [0u64; HYPERSCALE_BUCKETS];
        assert!(matches!(
            dst_ts.claim_matured_teleport(
                &p_s1,
                &ckpt1,
                &ckpt1.global_root,
                &tampered_ckpt2,
                &incl2_s30,
                &ckpt2.global_root,
                5_064,
            ),
            Err(HyperscaleDasError::MerkleProofMismatch(_))
        ));

        // 3. CRIT-02: Self-teleport MUST be rejected!
        assert_eq!(
            dst_ts.claim_matured_teleport(
                &p_self,
                &ckpt1,
                &ckpt1.global_root,
                &ckpt2,
                &incl2_s30,
                &ckpt2.global_root,
                5_064,
            ),
            Err(HyperscaleDasError::SelfTeleportForbidden(30))
        );

        // 4. CRIT-02: Unfrozen Shard 2 outbox_index 0 succeeds cleanly (no collision with other shards!).
        assert_eq!(
            dst_ts
                .claim_matured_teleport(
                    &p_s2,
                    &ckpt1,
                    &ckpt1.global_root,
                    &ckpt2,
                    &incl2_s30,
                    &ckpt2.global_root,
                    5_064,
                )
                .unwrap(),
            50 * vrnm
        );
    }

    #[test]
    fn test_crit03_global_root_commits_frozen_bitmap_and_metadata_against_glass_break_hijack() {
        let mut tree = FractalSumTree::new();
        let vrnm = VERN_PER_VRNM as u128;
        let vec_s77 = FractalSupplyVectorV3 {
            express: 100 * vrnm,
            shielded: 0,
            bonded: 0,
            burned: 0,
            minted: 100 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        tree.update_shard(77, [0x77u8; 32], vec_s77).unwrap();
        // Shard 77 is LIVE (NOT frozen!).
        let live_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(5), ROTATION_EPOCH_SECS + 500, EmissionEpoch(1))
            .unwrap();
        let live_incl = tree.build_shard_inclusion_proof(77).unwrap();
        let trusted_root = live_ckpt.global_root;
        let trusted_beacon = [0xEEu8; 32];

        // Attacker flips Shard 77's frozen bit on anchored_global_ckpt (and even on inclusion proof!)
        // trying to hijack live Shard 77 against trusted_root!
        let mut forged_ckpt = live_ckpt;
        forged_ckpt.mark_shard_frozen(77).unwrap();
        let mut forged_incl = live_incl;
        forged_incl.frozen_shard_bitmap = forged_ckpt.frozen_shard_bitmap;
        let binding = derive_reconstitution_binding(
            &trusted_beacon,
            RotationEpoch(2),
            77,
            &trusted_root,
            &forged_incl.shard_state_root,
        );
        let hijack_proof = LivenessGlassBreakProof {
            stalled_shard_id: 77,
            anchored_global_ckpt: forged_ckpt,
            shard_inclusion_proof: forged_incl,
            stalled_rotation_epoch: RotationEpoch(1),
            reconstitution_rotation_epoch: RotationEpoch(2),
            committee_size: 384,
            quorum_size: non_downgradable_quorum(384),
            beacon_randomness: trusted_beacon,
            new_committee_binding: binding,
        };
        assert!(matches!(
            hijack_proof.verify(
                384,
                &trusted_root,
                RotationEpoch(1),
                RotationEpoch(2),
                &trusted_beacon,
            ),
            Err(HyperscaleDasError::MerkleProofMismatch(_))
        ));

        // Now legitimately freeze Shard 77 in the tree and finalize checkpoint 6 -> verify succeeds,
        // while spoofing beacon_randomness or emission_epoch MUST fail!
        tree.freeze_shard(77).unwrap();
        let frozen_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(6), ROTATION_EPOCH_SECS + 532, EmissionEpoch(1))
            .unwrap();
        let frozen_incl = tree.build_shard_inclusion_proof(77).unwrap();
        let valid_binding = derive_reconstitution_binding(
            &trusted_beacon,
            RotationEpoch(2),
            77,
            &frozen_ckpt.global_root,
            &frozen_incl.shard_state_root,
        );
        let valid_proof = LivenessGlassBreakProof {
            stalled_shard_id: 77,
            anchored_global_ckpt: frozen_ckpt,
            shard_inclusion_proof: frozen_incl,
            stalled_rotation_epoch: RotationEpoch(1),
            reconstitution_rotation_epoch: RotationEpoch(2),
            committee_size: 384,
            quorum_size: non_downgradable_quorum(384),
            beacon_randomness: trusted_beacon,
            new_committee_binding: valid_binding,
        };
        valid_proof
            .verify(
                384,
                &frozen_ckpt.global_root,
                RotationEpoch(1),
                RotationEpoch(2),
                &trusted_beacon,
            )
            .unwrap();

        // Wrong expected beacon randomness MUST fail!
        assert!(
            valid_proof
                .verify(
                    384,
                    &frozen_ckpt.global_root,
                    RotationEpoch(1),
                    RotationEpoch(2),
                    &[0x11u8; 32],
                )
                .is_err()
        );
        // Spoofed emission_epoch MUST fail!
        let mut spoofed_epoch = valid_proof;
        spoofed_epoch.anchored_global_ckpt.emission_epoch = EmissionEpoch(999);
        assert!(
            spoofed_epoch
                .verify(
                    384,
                    &frozen_ckpt.global_root,
                    RotationEpoch(1),
                    RotationEpoch(2),
                    &trusted_beacon,
                )
                .is_err()
        );
    }

    #[test]
    fn test_high01_turnstile_reconciliation_monotonic_minted_burned_and_frozen_tree_update_blocked() {
        let vrnm = VERN_PER_VRNM as u128;
        let initial = FractalSupplyVectorV3 {
            express: 9_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 500 * vrnm,
            minted: 10_000 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let mut ts =
            ShardTurnstileState::new(5, CheckpointSeq(1), initial, 500 * vrnm, 1_024).unwrap();

        // 1. HIGH-01: Claiming delta_out > 0 without matching record_outbound_teleport MUST fail!
        let bypassed_subcap = FractalSupplyVectorV3 {
            express: 8_900 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 500 * vrnm,
            minted: 10_000 * vrnm,
            cum_out: 100 * vrnm, // gross_out_this_ckpt == 0!
            cum_in: 0,
            cum_refunded: 0,
        };
        assert!(matches!(
            ts.apply_checkpoint_transition(CheckpointSeq(2), bypassed_subcap, 500 * vrnm),
            Err(HyperscaleDasError::TurnstileAccountingMismatch {
                field: "delta_out",
                ..
            })
        ));

        // 2. HIGH-01: Paired decrement of minted and burned (un-burning supply) MUST fail!
        let unburned = FractalSupplyVectorV3 {
            express: 9_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 400 * vrnm,  // decreased!
            minted: 9_900 * vrnm, // decreased!
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        assert!(matches!(
            ts.apply_checkpoint_transition(CheckpointSeq(2), unburned, 500 * vrnm),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // 3. HIGH-01: Decreasing burned alone (converting burned into express) MUST fail!
        let burned_regressed = FractalSupplyVectorV3 {
            express: 9_100 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 400 * vrnm,
            minted: 10_000 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        assert!(matches!(
            ts.apply_checkpoint_transition(CheckpointSeq(2), burned_regressed, 500 * vrnm),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // 4. HIGH-01: FractalSumTree::update_shard MUST reject updates on a frozen shard!
        let mut tree = FractalSumTree::new();
        tree.update_shard(5, [0x05u8; 32], initial).unwrap();
        tree.freeze_shard(5).unwrap();
        assert_eq!(
            tree.update_shard(5, [0x06u8; 32], initial),
            Err(HyperscaleDasError::ShardFrozen(5))
        );
    }

    #[test]
    fn test_med01_invalid_axis_no_panic_and_wire_decode_upfront_bounds() {
        let rs = TwoDimRsDas::new();
        let data = deterministic_data_square(55);
        let honest = rs.encode_square(5, 200, 2, &data).unwrap();
        let mut bad_cells = honest.cells.clone();
        bad_cells[3][21][22] = bad_cells[3][21][22].add(PublicField::from_u64(7));
        let bad_commit = DaSquareCommitment::from_cells(5, 200, 2, &bad_cells).unwrap();
        let da_roots = [[0u8; 32], [0u8; 32], bad_commit.da_root, [0u8; 32]];
        let wave_path = compute_da_matrices_path(&da_roots, 2).unwrap();

        // MED-01: Invalid DaAxis::Row(32) / DaAxis::Col(255) MUST return Err, NEVER panic!
        assert!(
            DaCodingFraudProof::build_from_grid(
                &rs,
                5,
                200,
                2,
                &bad_cells,
                &bad_commit,
                wave_path,
                DaAxis::Row(32),
                21,
                11,
            )
            .is_err()
        );
        assert!(
            DaCodingFraudProof::build_from_grid(
                &rs,
                5,
                200,
                2,
                &bad_cells,
                &bad_commit,
                wave_path,
                DaAxis::Col(255),
                21,
                11,
            )
            .is_err()
        );

        // MED-01: Valid wire bytes mutated to out-of-range shard_id / coordinates MUST fail at decode time!
        let coding = DaCodingFraudProof::build_from_grid(
            &rs,
            5,
            200,
            2,
            &bad_cells,
            &bad_commit,
            wave_path,
            DaAxis::Row(3),
            21,
            11,
        )
        .unwrap();
        let mut coding_wire = coding.to_wire_bytes();
        coding_wire[8..10].copy_from_slice(&4096u16.to_le_bytes());
        assert_eq!(
            DaCodingFraudProof::from_wire_bytes(&coding_wire),
            Err(HyperscaleDasError::ShardOutOfRange(4096))
        );
        let mut bad_parity = coding.to_wire_bytes();
        bad_parity[21] = 15; // parity_idx < 16
        assert!(DaCodingFraudProof::from_wire_bytes(&bad_parity).is_err());

        // AxisMismatchFraudProof upfront shard_id and row/col decode bounds.
        let mut axis_wire = [0u8; AXIS_MISMATCH_FRAUD_WIRE_BYTES];
        axis_wire[0..8].copy_from_slice(&DOMAIN_TAG_DA_AXIS_MISMATCH_FRAUD.to_le_bytes());
        axis_wire[8..10].copy_from_slice(&4096u16.to_le_bytes());
        assert_eq!(
            AxisMismatchFraudProof::from_wire_bytes(&axis_wire),
            Err(HyperscaleDasError::ShardOutOfRange(4096))
        );
        axis_wire[8..10].copy_from_slice(&1u16.to_le_bytes());
        axis_wire[19] = 32; // row >= 32
        assert!(matches!(
            AxisMismatchFraudProof::from_wire_bytes(&axis_wire),
            Err(HyperscaleDasError::InvalidCoordinate { row: 32, .. })
        ));

        // NonCanonicalSymbolFraudProof upfront shard_id and pair_idx decode bounds.
        let mut nc_wire = [0u8; NON_CANONICAL_FRAUD_WIRE_BYTES];
        nc_wire[0..8].copy_from_slice(&DOMAIN_TAG_DA_NON_CANONICAL_FRAUD.to_le_bytes());
        nc_wire[8..10].copy_from_slice(&4096u16.to_le_bytes());
        assert_eq!(
            NonCanonicalSymbolFraudProof::from_wire_bytes(&nc_wire),
            Err(HyperscaleDasError::ShardOutOfRange(4096))
        );
        nc_wire[8..10].copy_from_slice(&1u16.to_le_bytes());
        nc_wire[21] = 32; // pair_idx >= 32
        assert!(matches!(
            NonCanonicalSymbolFraudProof::from_wire_bytes(&nc_wire),
            Err(HyperscaleDasError::InvalidCoordinate { .. })
        ));
    }

    #[test]
    fn test_h03_fractal_sum_tree_monotonicity_and_refund_bound() {
        let vrnm = VERN_PER_VRNM as u128;
        let mut tree = FractalSumTree::new();
        let baseline = FractalSupplyVectorV3 {
            express: 8_000 * vrnm,
            shielded: 500 * vrnm,
            bonded: 500 * vrnm,
            burned: 500 * vrnm,
            minted: 10_000 * vrnm,
            cum_out: 600 * vrnm,
            cum_in: 50 * vrnm,
            cum_refunded: 50 * vrnm,
        };
        tree.update_shard(12, [0x12u8; 32], baseline).unwrap();

        // 1. Un-burning (burned regression compensated into express) MUST fail!
        let unburned = FractalSupplyVectorV3 {
            express: 8_500 * vrnm,
            burned: 0,
            ..baseline
        };
        assert!(matches!(
            tree.update_shard(12, [0x13u8; 32], unburned),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // 2. cum_out regression (teleport double-spend / cap bypass) MUST fail!
        let regressed_out = FractalSupplyVectorV3 {
            express: 8_500 * vrnm,
            cum_out: 100 * vrnm,
            ..baseline
        };
        assert!(matches!(
            tree.update_shard(12, [0x14u8; 32], regressed_out),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // 3. cum_in regression MUST fail!
        let regressed_in = FractalSupplyVectorV3 {
            express: 7_950 * vrnm,
            cum_in: 0,
            ..baseline
        };
        assert!(matches!(
            tree.update_shard(12, [0x15u8; 32], regressed_in),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // 4. minted regression MUST fail!
        let regressed_minted = FractalSupplyVectorV3 {
            express: 7_900 * vrnm,
            minted: 9_900 * vrnm,
            ..baseline
        };
        assert!(matches!(
            tree.update_shard(12, [0x16u8; 32], regressed_minted),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // 5. cum_refunded regression MUST fail!
        let regressed_refund = FractalSupplyVectorV3 {
            express: 7_950 * vrnm,
            cum_refunded: 0,
            ..baseline
        };
        assert!(matches!(
            tree.update_shard(12, [0x17u8; 32], regressed_refund),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // 6. cum_refunded > cum_out MUST fail even when locally conserved!
        let refund_gt_out = FractalSupplyVectorV3 {
            express: 8_650 * vrnm,
            cum_refunded: 700 * vrnm, // > cum_out = 600 VRNM!
            ..baseline
        };
        assert!(matches!(
            tree.update_shard(12, [0x18u8; 32], refund_gt_out),
            Err(HyperscaleDasError::RefundExceedsOutboundSupply { .. })
        ));
    }

    #[test]
    fn test_h04_liveness_glass_break_epoch_authentication_and_no_grinding() {
        let vrnm = VERN_PER_VRNM as u128;
        let mut tree = FractalSumTree::new();
        let sup = FractalSupplyVectorV3 {
            express: 100 * vrnm,
            shielded: 0,
            bonded: 0,
            burned: 0,
            minted: 100 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        tree.update_shard(55, [0x55u8; 32], sup).unwrap();
        tree.freeze_shard(55).unwrap();
        // Checkpoint timestamp lies in RotationEpoch(5) = [4500, 5400).
        let ckpt = tree
            .finalize_checkpoint(CheckpointSeq(10), 5 * ROTATION_EPOCH_SECS + 200, EmissionEpoch(1))
            .unwrap();
        let incl = tree.build_shard_inclusion_proof(55).unwrap();
        let beacon_rand = [0xAAu8; 32];

        // 1. Mid-epoch spoof: attacker sets stalled = 4, reconstitution = 5 on an epoch-5 checkpoint!
        let spoof_mid_binding = derive_reconstitution_binding(
            &beacon_rand,
            RotationEpoch(5),
            55,
            &ckpt.global_root,
            &incl.shard_state_root,
        );
        let spoof_mid = LivenessGlassBreakProof {
            stalled_shard_id: 55,
            anchored_global_ckpt: ckpt,
            shard_inclusion_proof: incl.clone(),
            stalled_rotation_epoch: RotationEpoch(4),
            reconstitution_rotation_epoch: RotationEpoch(5),
            committee_size: 384,
            quorum_size: non_downgradable_quorum(384),
            beacon_randomness: beacon_rand,
            new_committee_binding: spoof_mid_binding,
        };
        assert!(
            spoof_mid
                .verify(
                    384,
                    &ckpt.global_root,
                    RotationEpoch(4),
                    RotationEpoch(5),
                    &beacon_rand,
                )
                .is_err()
        );

        // 2. Grinding attack: attacker varies reconstitution_rotation_epoch = 99 while expected beacon is epoch 6!
        let grind_binding = derive_reconstitution_binding(
            &beacon_rand,
            RotationEpoch(99),
            55,
            &ckpt.global_root,
            &incl.shard_state_root,
        );
        let grind_proof = LivenessGlassBreakProof {
            stalled_shard_id: 55,
            anchored_global_ckpt: ckpt,
            shard_inclusion_proof: incl.clone(),
            stalled_rotation_epoch: RotationEpoch(5),
            reconstitution_rotation_epoch: RotationEpoch(99),
            committee_size: 384,
            quorum_size: non_downgradable_quorum(384),
            beacon_randomness: beacon_rand,
            new_committee_binding: grind_binding,
        };
        assert!(
            grind_proof
                .verify(
                    384,
                    &ckpt.global_root,
                    RotationEpoch(5),
                    RotationEpoch(6),
                    &beacon_rand,
                )
                .is_err()
        );

        // 3. Exact authenticated epochs (5 -> 6) succeed cleanly.
        let valid_binding = derive_reconstitution_binding(
            &beacon_rand,
            RotationEpoch(6),
            55,
            &ckpt.global_root,
            &incl.shard_state_root,
        );
        let valid_proof = LivenessGlassBreakProof {
            stalled_shard_id: 55,
            anchored_global_ckpt: ckpt,
            shard_inclusion_proof: incl,
            stalled_rotation_epoch: RotationEpoch(5),
            reconstitution_rotation_epoch: RotationEpoch(6),
            committee_size: 384,
            quorum_size: non_downgradable_quorum(384),
            beacon_randomness: beacon_rand,
            new_committee_binding: valid_binding,
        };
        valid_proof
            .verify(
                384,
                &ckpt.global_root,
                RotationEpoch(5),
                RotationEpoch(6),
                &beacon_rand,
            )
            .unwrap();
    }

    #[test]
    fn test_h05_dynamic_bitmap_sizing_pruning_and_cached_word_root() {
        let vrnm = VERN_PER_VRNM as u128;
        let base_supply = FractalSupplyVectorV3 {
            express: 9_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_000 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        // Max bitmap capacity configured at 200 KiB (1,638,400 bits), yet dust 1-teleport outbox
        // MUST allocate only 1 bit (1 u64 word = 8 bytes), never 200 KiB!
        let mut dst_ts = ShardTurnstileState::new(
            20,
            CheckpointSeq(1),
            base_supply,
            500 * vrnm,
            MAX_TELEPORT_BITMAP_BITS,
        )
        .unwrap();
        let empty_spent = dst_ts.spent_nullifiers_root().unwrap();
        let empty_claims = empty_inbound_claims_root();

        let dust_rec = TeleportOutboxRecord {
            src_shard_id: 10,
            dst_shard_id: 20,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 1_000,
            outbox_index: 0,
            sender: [0x10u8; 32],
            recipient: [0x20u8; 32],
            amount: 1,
        };
        let mut tree = FractalSumTree::new();
        let s10_root = compute_shard_state_root_v4(
            &[0x10u8; 32],
            &TeleportOutboxRecord::compute_outbox_root(&[dust_rec]).unwrap(),
            &empty_spent,
            &empty_claims,
        );
        tree.update_shard(10, s10_root, base_supply).unwrap();
        tree.update_shard(20, [0x20u8; 32], base_supply).unwrap();
        let ckpt1 = tree
            .finalize_checkpoint(CheckpointSeq(1), 1_000, EmissionEpoch(0))
            .unwrap();
        let incl10 = tree.build_shard_inclusion_proof(10).unwrap();
        let outbox_proof = TeleportOutboxInclusionProof::build(
            &[dust_rec],
            0,
            [0x10u8; 32],
            empty_spent,
            empty_claims,
            incl10,
        )
        .unwrap();
        let ckpt2 = tree
            .finalize_checkpoint(CheckpointSeq(2), 1_064, EmissionEpoch(0))
            .unwrap();
        let incl20 = tree.build_shard_inclusion_proof(20).unwrap();

        dst_ts
            .claim_matured_teleport(
                &outbox_proof,
                &ckpt1,
                &ckpt1.global_root,
                &ckpt2,
                &incl20,
                &ckpt2.global_root,
                1_064,
            )
            .unwrap();
        let bm = dst_ts.spent_nullifiers.get(&(10, 1)).unwrap();
        assert_eq!(bm.capacity_bits(), 1, "H-05: 1-teleport outbox must allocate 1 bit, not 200 KiB");

        // Cached word_merkle_root matches freshly recomputed root bit-for-bit.
        let root_before = dst_ts.spent_nullifiers_root().unwrap();
        let root_refreshed = dst_ts.refresh_spent_nullifiers_cache().unwrap();
        assert_eq!(root_before, root_refreshed);

        // Inside retention horizon (1_000 + 1_024 = 2_024): NOT pruned!
        assert_eq!(dst_ts.prune_expired_nullifiers(2_024, 0), 0);
        assert_eq!(dst_ts.spent_nullifiers.len(), 1);

        // With 500s freeze pause extension (horizon = 2_524): NOT pruned at 2_524!
        assert_eq!(dst_ts.prune_expired_nullifiers(2_524, 500), 0);
        assert_eq!(dst_ts.spent_nullifiers.len(), 1);

        // Strictly past pause-adjusted retention horizon (2_525 > 2_524): cleanly pruned!
        assert_eq!(dst_ts.prune_expired_nullifiers(2_525, 500), 1);
        assert!(dst_ts.spent_nullifiers.is_empty());
    }

    #[test]
    fn test_m01_glassbreak_freeze_pause_extends_refund_retention_window() {
        let vrnm = VERN_PER_VRNM as u128;
        let src_supply = FractalSupplyVectorV3 {
            express: 9_900 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 100 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let dst_supply = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let mut src_ts =
            ShardTurnstileState::new(10, CheckpointSeq(1), src_supply, 500 * vrnm, 1_024).unwrap();
        let dst_ts =
            ShardTurnstileState::new(20, CheckpointSeq(1), dst_supply, 500 * vrnm, 1_024).unwrap();

        let rec = TeleportOutboxRecord {
            src_shard_id: 10,
            dst_shard_id: 20,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 200,
            outbox_index: 0,
            sender: [0x10u8; 32],
            recipient: [0x20u8; 32],
            amount: 50 * vrnm,
        };
        let src_outbox_root = TeleportOutboxRecord::compute_outbox_root(&[rec]).unwrap();
        let dst_empty_outbox = TeleportOutboxRecord::compute_outbox_root(&[]).unwrap();

        let mut tree = FractalSumTree::new();
        tree.update_shard(
            10,
            src_ts
                .compute_state_root(&[0x10u8; 32], &src_outbox_root)
                .unwrap(),
            src_supply,
        )
        .unwrap();
        tree.update_shard(
            20,
            dst_ts
                .compute_state_root(&[0x20u8; 32], &dst_empty_outbox)
                .unwrap(),
            dst_supply,
        )
        .unwrap();
        let src_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(1), 200, EmissionEpoch(0))
            .unwrap();
        assert_eq!(src_ckpt.cumulative_freeze_paused_secs, 0);
        let src_incl = tree.build_shard_inclusion_proof(10).unwrap();
        let outbox_proof = TeleportOutboxInclusionProof::build(
            &[rec],
            0,
            [0x10u8; 32],
            src_ts.spent_nullifiers_root().unwrap(),
            src_ts.inbound_claims_root(),
            src_incl,
        )
        .unwrap();

        // Shard 10 freezes at t = 200 and waits an entire 900s RotationEpoch until reconstituting at t = 1,100!
        tree.freeze_shard(10).unwrap();
        let frozen_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(2), 1_100, EmissionEpoch(1))
            .unwrap();
        assert_eq!(frozen_ckpt.cumulative_freeze_paused_secs, 900);

        // Reconstitute (unfreeze) Shard 10 at t = 1,132 (total consensus freeze pause = 932 s).
        tree.unfreeze_shard(10).unwrap();
        let post_reconst_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(3), 1_132, EmissionEpoch(1))
            .unwrap();
        assert_eq!(post_reconst_ckpt.cumulative_freeze_paused_secs, 932);
        let dst_post_incl = tree.build_shard_inclusion_proof(20).unwrap();
        let nc_proof = dst_ts
            .build_non_claim_proof(
                10,
                CheckpointSeq(1),
                0,
                [0x20u8; 32],
                dst_empty_outbox,
                dst_post_incl,
            )
            .unwrap();

        // Tampering with cumulative_freeze_paused_secs on post_reconst_ckpt MUST fail Merkle check!
        let mut tampered_ckpt = post_reconst_ckpt;
        tampered_ckpt.cumulative_freeze_paused_secs = 9_999;
        assert!(matches!(
            src_ts.refund_expired_outbound_teleport(
                &outbox_proof,
                &src_ckpt,
                &src_ckpt.global_root,
                &nc_proof,
                &tampered_ckpt,
                &post_reconst_ckpt.global_root,
                1_300,
            ),
            Err(HyperscaleDasError::MerkleProofMismatch(_))
        ));

        // Past pause-adjusted retention (200 + 1_024 + 932 = 2_156) MUST still reject at t = 2_157!
        assert!(matches!(
            src_ts.refund_expired_outbound_teleport(
                &outbox_proof,
                &src_ckpt,
                &src_ckpt.global_root,
                &nc_proof,
                &post_reconst_ckpt,
                &post_reconst_ckpt.global_root,
                2_157,
            ),
            Err(HyperscaleDasError::BitmapRetentionExpired {
                now: 2_157,
                retention_end: 2_156
            })
        ));

        // M-01: At t = 1,300 (> unpaused 200 + 1,024 = 1,224, but <= paused 2,156), refund SUCCEEDS!
        let refunded = src_ts
            .refund_expired_outbound_teleport(
                &outbox_proof,
                &src_ckpt,
                &src_ckpt.global_root,
                &nc_proof,
                &post_reconst_ckpt,
                &post_reconst_ckpt.global_root,
                1_300,
            )
            .unwrap();
        assert_eq!(refunded, 50 * vrnm);
    }

    #[test]
    fn test_r15_high01_post_pruning_teleport_double_spend_and_future_ckpt_blocked() {
        let vrnm = VERN_PER_VRNM as u128;
        let src_supply = FractalSupplyVectorV3 {
            express: 9_950 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 50 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let dst_supply = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let mut src_ts =
            ShardTurnstileState::new(10, CheckpointSeq(1), src_supply, 500 * vrnm, 1_024).unwrap();
        let mut dst_ts =
            ShardTurnstileState::new(20, CheckpointSeq(1), dst_supply, 500 * vrnm, 1_024).unwrap();

        let rec = TeleportOutboxRecord {
            src_shard_id: 10,
            dst_shard_id: 20,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 1_000,
            outbox_index: 0,
            sender: [0x11u8; 32],
            recipient: [0x22u8; 32],
            amount: 50 * vrnm,
        };
        let outbox_root = TeleportOutboxRecord::compute_outbox_root(&[rec]).unwrap();
        let dst_empty_outbox = TeleportOutboxRecord::compute_outbox_root(&[]).unwrap();
        let mut tree = FractalSumTree::new();
        tree.update_shard(
            10,
            src_ts
                .compute_state_root(&[0x10u8; 32], &outbox_root)
                .unwrap(),
            src_supply,
        )
        .unwrap();
        tree.update_shard(
            20,
            dst_ts
                .compute_state_root(&[0x20u8; 32], &dst_empty_outbox)
                .unwrap(),
            dst_supply,
        )
        .unwrap();
        let src_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(1), 1_000, EmissionEpoch(0))
            .unwrap();
        let src_incl = tree.build_shard_inclusion_proof(10).unwrap();
        let outbox_proof = TeleportOutboxInclusionProof::build(
            &[rec],
            0,
            [0x10u8; 32],
            src_ts.spent_nullifiers_root().unwrap(),
            src_ts.inbound_claims_root(),
            src_incl,
        )
        .unwrap();

        // Future matured_global_ckpt (t = 1_100 > now_secs = 1_064) MUST be rejected!
        let future_mat_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(2), 1_100, EmissionEpoch(0))
            .unwrap();
        let future_mat_incl = tree.build_shard_inclusion_proof(20).unwrap();
        assert!(matches!(
            dst_ts.claim_matured_teleport(
                &outbox_proof,
                &src_ckpt,
                &src_ckpt.global_root,
                &future_mat_ckpt,
                &future_mat_incl,
                &future_mat_ckpt.global_root,
                1_064,
            ),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // Claim legitimately at now_secs = 1_100.
        let claimed = dst_ts
            .claim_matured_teleport(
                &outbox_proof,
                &src_ckpt,
                &src_ckpt.global_root,
                &future_mat_ckpt,
                &future_mat_incl,
                &future_mat_ckpt.global_root,
                1_100,
            )
            .unwrap();
        assert_eq!(claimed, 50 * vrnm);

        // Destination prunes expired bitmap at t = retention_end + 1 = 2_025 and commits checkpoint.
        assert_eq!(dst_ts.prune_expired_nullifiers(2_025, 0), 1);
        let dst_supply_after = FractalSupplyVectorV3 {
            express: 10_050 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 50 * vrnm,
            cum_refunded: 0,
        };
        tree.update_shard(
            20,
            dst_ts
                .compute_state_root(&[0x20u8; 32], &dst_empty_outbox)
                .unwrap(),
            dst_supply_after,
        )
        .unwrap();
        let post_prune_ckpt = tree
            .finalize_checkpoint(CheckpointSeq(3), 2_025, EmissionEpoch(0))
            .unwrap();
        let dst_post_prune_incl = tree.build_shard_inclusion_proof(20).unwrap();
        // Because dst pruned the bitmap, dst can build a KeyAbsent non-claim proof against post_prune_ckpt!
        let forged_nc = dst_ts
            .build_non_claim_proof(
                10,
                CheckpointSeq(1),
                0,
                [0x20u8; 32],
                dst_empty_outbox,
                dst_post_prune_incl,
            )
            .unwrap();

        // R15-HIGH-01: Even with 1 s clock skew (src now_secs = 2_024 <= retention_end = 2_024),
        // src MUST reject post_prune_ckpt (timestamp 2_025 > retention_end 2_024)!
        assert!(matches!(
            src_ts.refund_expired_outbound_teleport(
                &outbox_proof,
                &src_ckpt,
                &src_ckpt.global_root,
                &forged_nc,
                &post_prune_ckpt,
                &post_prune_ckpt.global_root,
                2_024,
            ),
            Err(HyperscaleDasError::BitmapRetentionExpired {
                now: 2_025,
                retention_end: 2_024,
            })
        ));

        // Also reject future post_ttl_global_ckpt (timestamp 1_900 > now_secs 1_800, even though <= retention_end).
        let mut tree_future = FractalSumTree::new();
        tree_future
            .update_shard(
                10,
                src_ts
                    .compute_state_root(&[0x10u8; 32], &outbox_root)
                    .unwrap(),
                src_supply,
            )
            .unwrap();
        tree_future
            .update_shard(
                20,
                dst_ts
                    .compute_state_root(&[0x20u8; 32], &dst_empty_outbox)
                    .unwrap(),
                dst_supply_after,
            )
            .unwrap();
        let future_post_ttl_ckpt = tree_future
            .finalize_checkpoint(CheckpointSeq(4), 1_900, EmissionEpoch(0))
            .unwrap();
        let dst_future_incl = tree_future.build_shard_inclusion_proof(20).unwrap();
        let future_nc = dst_ts
            .build_non_claim_proof(
                10,
                CheckpointSeq(1),
                0,
                [0x20u8; 32],
                dst_empty_outbox,
                dst_future_incl,
            )
            .unwrap();
        assert!(matches!(
            src_ts.refund_expired_outbound_teleport(
                &outbox_proof,
                &src_ckpt,
                &src_ckpt.global_root,
                &future_nc,
                &future_post_ttl_ckpt,
                &future_post_ttl_ckpt.global_root,
                1_800,
            ),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));
    }

    #[test]
    fn test_r16_high11_and_low04_inbound_leaf_source_binding_and_u64_max_no_overflow() {
        // 1. HIGH-11: Inbound claim leaves cryptographically bind (src_shard_id, src_checkpoint_seq, outbox_index, amount).
        let c1 = InboundClaimLeaf {
            src_shard_id: 1,
            src_checkpoint_seq: 10,
            outbox_index: 0,
            amount: 500,
        };
        let c2 = InboundClaimLeaf {
            src_shard_id: 2,
            src_checkpoint_seq: 10,
            outbox_index: 0,
            amount: 500,
        };
        let c3 = InboundClaimLeaf {
            src_shard_id: 1,
            src_checkpoint_seq: 11,
            outbox_index: 0,
            amount: 500,
        };
        let c4 = InboundClaimLeaf {
            src_shard_id: 1,
            src_checkpoint_seq: 10,
            outbox_index: 1,
            amount: 500,
        };
        let h1 = hash_inbound_sum_leaf(0, &c1);
        assert_ne!(h1, hash_inbound_sum_leaf(0, &c2));
        assert_ne!(h1, hash_inbound_sum_leaf(0, &c3));
        assert_ne!(h1, hash_inbound_sum_leaf(0, &c4));

        // 2. LOW-04: KeyBetweenAdjacent with left_index == u64::MAX MUST return Err cleanly without panic or wrap!
        let mut tree = FractalSumTree::new();
        let ckpt = tree
            .finalize_checkpoint(CheckpointSeq(1), 1_000, EmissionEpoch(0))
            .unwrap();
        let incl = tree.build_shard_inclusion_proof(0).unwrap();
        let dummy_entry = SpentBitmapMapEntry {
            src_shard_id: 1,
            src_checkpoint_seq: 1,
            capacity_bits: 64,
            word_merkle_root: [0u8; 32],
        };
        let bad_nc = DestinationNonClaimProof {
            dst_shard_id: 0,
            spent_map_len: 2,
            witness: DestinationNonClaimWitness::KeyBetweenAdjacent {
                left_index: u64::MAX,
                left_entry: dummy_entry,
                left_path: vec![[0u8; 32]],
                right_entry: dummy_entry,
                right_path: vec![[0u8; 32]],
            },
            dst_accounts_root: [0u8; 32],
            dst_outbox_root: [0u8; 32],
            dst_inbound_claims_root: [0u8; 32],
            dst_shard_inclusion_proof: incl,
        };
        assert!(matches!(
            bad_nc.verify(0, 1, CheckpointSeq(1), 0, &ckpt, &ckpt.global_root),
            Err(HyperscaleDasError::InvalidNonClaimProof(_))
        ));
    }
}
