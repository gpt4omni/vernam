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

/// Mandatory maturity delay before cross-shard teleport minting (`T_maturity = 64 s`).
pub const T_MATURITY_SECS: u64 = 64;

/// Maximum teleport claim TTL (`512 s < RECLAIM_DEADLINE_SECS`).
pub const MAX_TELEPORT_TTL_SECS: u64 = 512;

/// Reclaim/refund deadline strictly disjoint from claim TTL (`768 s`).
pub const RECLAIM_DEADLINE_SECS: u64 = 768;

/// Nullifier bitmap retention horizon (`1,024 s`, paused on GlassBreak).
pub const BITMAP_RETENTION_SECS: u64 = 1_024;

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
    BitmapIndexOutOfRange {
        index: u64,
        capacity: usize,
    },
    InvalidGlassBreakProof(&'static str),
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
        let wave_height = u64::from_le_bytes(bytes[10..18].try_into().expect("8 bytes"));
        let matrix_idx = bytes[18];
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
        let wave_height = u64::from_le_bytes(bytes[10..18].try_into().expect("8 bytes"));
        let matrix_idx = bytes[18];
        let row = bytes[19];
        let col = bytes[20];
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
        let wave_height = u64::from_le_bytes(bytes[10..18].try_into().expect("8 bytes"));
        let matrix_idx = bytes[18];
        let row = bytes[19];
        let col = bytes[20];
        let pair_idx = bytes[21];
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
}

/// Global Level-3 checkpoint root committing all `4,096` shards via `64` buckets and `8` regions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GlobalCheckpointRoot {
    pub checkpoint_seq: CheckpointSeq,
    pub timestamp_secs: u64,
    pub emission_epoch: EmissionEpoch,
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

/// Hash the Level-3 global commitment `(regions_merkle_root, global_supply)`.
pub fn hash_fractal_global_node(
    regions_merkle_root: &[u8; 32],
    global_supply: &FractalSupplyVectorV3,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(FRACTAL_GLOBAL_DOMAIN);
    h.update(regions_merkle_root);
    h.update(&global_supply.to_canonical_bytes());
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
        self.global_root = hash_fractal_global_node(&mroot, &sum);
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

    /// Update shard `shard_id`'s state root and locally conserved supply vector, incrementally
    /// rolling up only its parent bucket, parent region, and global root.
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
        supply.check_local_conservation(shard_id)?;
        let prev_supply = self.shards[sid];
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

    /// Mark a shard frozen (e.g., due to a verified watchtower challenge or stall).
    pub fn freeze_shard(&mut self, shard_id: u16) -> Result<(), HyperscaleDasError> {
        let idx = shard_id as usize;
        if idx >= HYPERSCALE_SHARDS {
            return Err(HyperscaleDasError::ShardOutOfRange(shard_id));
        }
        self.frozen_shard_bitmap[idx / 64] |= 1u64 << (idx % 64);
        Ok(())
    }

    /// Verify exact global conservation at `emission_epoch` and emit a [`GlobalCheckpointRoot`].
    pub fn finalize_checkpoint(
        &self,
        checkpoint_seq: CheckpointSeq,
        timestamp_secs: u64,
        emission_epoch: EmissionEpoch,
    ) -> Result<GlobalCheckpointRoot, HyperscaleDasError> {
        let _in_flight = self.global_sum.check_global_conservation(emission_epoch)?;
        Ok(GlobalCheckpointRoot {
            checkpoint_seq,
            timestamp_secs,
            emission_epoch,
            global_root: self.global_root,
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

    /// Build a 3-level inclusion proof anchoring `shard_id` into `self.global_root`.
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

/// 3-level inclusion proof authenticating a shard leaf up to [`GlobalCheckpointRoot::global_root`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FractalShardInclusionProof {
    pub shard_id: u16,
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
    /// Verify inclusion against `expected_global_root` in constant time.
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
        let global_root = hash_fractal_global_node(&global_regions_root, &self.global_supply);

        if !ct_eq_32(&global_root, expected_global_root) {
            return Err(HyperscaleDasError::MerkleProofMismatch(
                "FractalShardInclusionProof global_root mismatch",
            ));
        }
        Ok(())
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

/// Per-shard strictly GROSS `Delta_out` Supply Turnstile state (Blueprint v3 section 3.2).
///
/// Never subtracts self-reported `Delta_in`: `cum_out(C) - cum_out(C-1) <= TurnstileCap(s, C-1)`.
/// Enforces monotonic `cum_out`, `cum_in`, `cum_refunded`, EIP-1559 exponential fee ramp above
/// 50% utilization, 20% per-account sub-cap, and `T_maturity = 64 s` matured teleport windows.
#[derive(Debug, Clone)]
pub struct ShardTurnstileState {
    pub shard_id: u16,
    pub prev_checkpoint_seq: CheckpointSeq,
    pub prev_supply: FractalSupplyVectorV3,
    pub shard_total_bond: u128,
    pub gross_out_this_ckpt: u128,
    pub per_account_out_this_ckpt: BTreeMap<[u8; 32], u128>,
    pub frozen: bool,
    pub spent_teleport_bitmap: TeleportNullifierBitmap,
    pub refunded_outbox_bitmap: TeleportNullifierBitmap,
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
        initial_supply.check_local_conservation(shard_id)?;
        Ok(Self {
            shard_id,
            prev_checkpoint_seq: initial_ckpt,
            prev_supply: initial_supply,
            shard_total_bond,
            gross_out_this_ckpt: 0,
            per_account_out_this_ckpt: BTreeMap::new(),
            frozen: false,
            spent_teleport_bitmap: TeleportNullifierBitmap::new(bitmap_capacity_bits)?,
            refunded_outbox_bitmap: TeleportNullifierBitmap::new(bitmap_capacity_bits)?,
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
    /// 3. Strictly monotonic `cum_out`, `cum_in`, and `cum_refunded`,
    /// 4. Strictly GROSS `cum_out(C) - cum_out(C - 1) <= TurnstileCap(s, C - 1)` (ignoring `Delta_in`!).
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

        // R2-CRIT-02: Strictly GROSS Delta_out cap (NEVER subtract Delta_in!).
        let delta_out = next_supply.cum_out - self.prev_supply.cum_out;
        let cap = self.gross_turnstile_cap()?;
        if delta_out > cap {
            return Err(HyperscaleDasError::TurnstileCapExceeded { delta_out, cap });
        }

        self.prev_checkpoint_seq = next_ckpt;
        self.prev_supply = next_supply;
        self.shard_total_bond = next_bond;
        self.gross_out_this_ckpt = 0;
        self.per_account_out_this_ckpt.clear();
        Ok(())
    }

    /// Claim an incoming matured teleport on destination shard `self.shard_id`, enforcing:
    /// - `now >= src_timestamp_secs + T_MATURITY_SECS` (`64 s`),
    /// - `now <= src_timestamp_secs + MAX_TELEPORT_TTL_SECS` (`512 s`),
    /// - Source shard is NOT frozen in `matured_global_ckpt`,
    /// - Nullifier index has NOT been spent in `self.spent_teleport_bitmap`.
    pub fn claim_matured_teleport(
        &mut self,
        src_shard_id: u16,
        src_timestamp_secs: u64,
        now_secs: u64,
        nullifier_index: u64,
        matured_global_ckpt: &GlobalCheckpointRoot,
    ) -> Result<(), HyperscaleDasError> {
        if self.frozen {
            return Err(HyperscaleDasError::ShardFrozen(self.shard_id));
        }
        if matured_global_ckpt.is_shard_frozen(src_shard_id)? {
            return Err(HyperscaleDasError::ShardFrozen(src_shard_id));
        }
        let matures_at = src_timestamp_secs
            .checked_add(T_MATURITY_SECS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("matures_at"))?;
        if now_secs < matures_at {
            return Err(HyperscaleDasError::TeleportNotMatured {
                now: now_secs,
                matures_at,
            });
        }
        let expires_at = src_timestamp_secs
            .checked_add(MAX_TELEPORT_TTL_SECS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("expires_at"))?;
        if now_secs > expires_at {
            return Err(HyperscaleDasError::TeleportExpired {
                now: now_secs,
                expired_at: expires_at,
            });
        }
        self.spent_teleport_bitmap.mark_spent(nullifier_index)?;
        Ok(())
    }

    /// Reclaim an expired unspent outbound teleport on source shard `self.shard_id`, enforcing:
    /// - `now >= src_timestamp_secs + RECLAIM_DEADLINE_SECS` (`768 s`, disjoint from `512 s` TTL),
    /// - `now <= src_timestamp_secs + BITMAP_RETENTION_SECS` (`1,024 s`),
    /// - Source shard is NOT frozen (paused on GlassBreak),
    /// - Outbox slot not already refunded (`refunded_outbox_bitmap`),
    /// - Monotonic increment of `cum_refunded`.
    pub fn refund_expired_outbound_teleport(
        &mut self,
        src_timestamp_secs: u64,
        now_secs: u64,
        outbox_index: u64,
        amount: u128,
        global_ckpt: &GlobalCheckpointRoot,
    ) -> Result<u128, HyperscaleDasError> {
        if self.frozen || global_ckpt.is_shard_frozen(self.shard_id)? {
            return Err(HyperscaleDasError::ShardFrozen(self.shard_id));
        }
        if amount == 0 {
            return Err(HyperscaleDasError::InvalidDimension(
                "refund amount must be > 0",
            ));
        }
        let opens_at = src_timestamp_secs
            .checked_add(RECLAIM_DEADLINE_SECS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("reclaim opens_at"))?;
        if now_secs < opens_at {
            return Err(HyperscaleDasError::RefundWindowNotOpen {
                now: now_secs,
                opens_at,
            });
        }
        let retention_end = src_timestamp_secs
            .checked_add(BITMAP_RETENTION_SECS)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("bitmap retention_end"))?;
        if now_secs > retention_end {
            return Err(HyperscaleDasError::BitmapRetentionExpired {
                now: now_secs,
                retention_end,
            });
        }
        self.refunded_outbox_bitmap.mark_spent(outbox_index)?;
        let next_refunded = self
            .prev_supply
            .cum_refunded
            .checked_add(amount)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("cum_refunded"))?;
        let next_express = self
            .prev_supply
            .express
            .checked_add(amount)
            .ok_or(HyperscaleDasError::ArithmeticOverflow("express refund"))?;
        self.prev_supply.cum_refunded = next_refunded;
        self.prev_supply.express = next_express;
        self.prev_supply.check_local_conservation(self.shard_id)?;
        Ok(next_refunded)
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
    /// section 6.2 safety invariants:
    /// 1. Strictly next `RotationEpoch` (`reconstitution_epoch > stalled_epoch`, zero mid-epoch
    ///    asynchronous view-change split),
    /// 2. Fixed committee size (`committee_size == expected_fixed_m`, no `m -> 2m` expansion)
    ///    and non-downgradable `alpha = 0.70` quorum (`q == floor(0.70 * m) + 1`),
    /// 3. Stalled shard is marked frozen in `anchored_global_ckpt`,
    /// 4. 3-level Fractal Sum-Tree inclusion proof authenticates the shard's state root directly
    ///    into `anchored_global_ckpt.global_root`,
    /// 5. New committee binding matches `(beacon_randomness, reconstitution_epoch, shard, C_last)`.
    pub fn verify(&self, expected_fixed_m: u16) -> Result<(), HyperscaleDasError> {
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
        if self.reconstitution_rotation_epoch.0 <= self.stalled_rotation_epoch.0 {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "reconstitution must occur strictly on a subsequent RotationEpoch",
            ));
        }
        if self.shard_inclusion_proof.shard_id != self.stalled_shard_id {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "inclusion proof shard_id mismatch",
            ));
        }
        if !self.anchored_global_ckpt.is_shard_frozen(self.stalled_shard_id)? {
            return Err(HyperscaleDasError::InvalidGlassBreakProof(
                "stalled shard is not frozen in anchored GlobalCheckpointRoot",
            ));
        }
        self.anchored_global_ckpt
            .global_supply
            .check_global_conservation(self.anchored_global_ckpt.emission_epoch)?;
        self.shard_inclusion_proof
            .verify(&self.anchored_global_ckpt.global_root)?;

        let expected_binding = derive_reconstitution_binding(
            &self.beacon_randomness,
            self.reconstitution_rotation_epoch,
            self.stalled_shard_id,
            &self.anchored_global_ckpt.global_root,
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

        // Valid transition within gross cap succeeds.
        let valid_next = FractalSupplyVectorV3 {
            express: 9_600 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 100 * vrnm,
        };
        st.apply_checkpoint_transition(CheckpointSeq(11), valid_next, 500 * vrnm)
            .unwrap();

        // Decreasing cum_refunded on the next checkpoint MUST be rejected (strict monotonicity).
        let regressing_refund = FractalSupplyVectorV3 {
            express: 9_550 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 50 * vrnm, // < 100 VRNM!
        };
        assert!(matches!(
            st.apply_checkpoint_transition(CheckpointSeq(12), regressing_refund, 500 * vrnm),
            Err(HyperscaleDasError::NonMonotonicCounter(_))
        ));

        // Matured teleport window (`T_maturity = 64 s`, `TTL = 512 s`) and refund window (`768..=1024 s`).
        let mut global_ckpt = GlobalCheckpointRoot {
            checkpoint_seq: CheckpointSeq(11),
            timestamp_secs: 1_000,
            emission_epoch: EmissionEpoch(0),
            global_root: [0x55u8; 32],
            global_supply: FractalSupplyVectorV3::zero(),
            frozen_shard_bitmap: [0u64; HYPERSCALE_BUCKETS],
        };

        // Premature claim at +63 s MUST fail (`T_maturity = 64 s`).
        assert!(matches!(
            st.claim_matured_teleport(7, 1_000, 1_063, 99, &global_ckpt),
            Err(HyperscaleDasError::TeleportNotMatured { .. })
        ));
        // Claim at +64 s succeeds, and replay of same nullifier 99 MUST fail.
        st.claim_matured_teleport(7, 1_000, 1_064, 99, &global_ckpt)
            .unwrap();
        assert_eq!(
            st.claim_matured_teleport(7, 1_000, 1_065, 99, &global_ckpt),
            Err(HyperscaleDasError::TeleportNullifierReplayed(99))
        );
        // Claim from frozen source shard MUST fail.
        global_ckpt.mark_shard_frozen(9).unwrap();
        assert_eq!(
            st.claim_matured_teleport(9, 1_000, 1_064, 100, &global_ckpt),
            Err(HyperscaleDasError::ShardFrozen(9))
        );
        // Expired claim at +513 s MUST fail.
        assert!(matches!(
            st.claim_matured_teleport(7, 1_000, 1_513, 101, &global_ckpt),
            Err(HyperscaleDasError::TeleportExpired { .. })
        ));

        // Refund before 768 s MUST fail; at 768 s succeeds and monotonically increments cum_refunded.
        assert!(matches!(
            st.refund_expired_outbound_teleport(1_000, 1_767, 5, 10 * vrnm, &global_ckpt),
            Err(HyperscaleDasError::RefundWindowNotOpen { .. })
        ));
        let new_ref = st
            .refund_expired_outbound_teleport(1_000, 1_768, 5, 10 * vrnm, &global_ckpt)
            .unwrap();
        assert_eq!(new_ref, 110 * vrnm);
        // Replaying outbox refund index 5 MUST fail.
        assert_eq!(
            st.refund_expired_outbound_teleport(1_000, 1_770, 5, 10 * vrnm, &global_ckpt),
            Err(HyperscaleDasError::TeleportNullifierReplayed(5))
        );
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
            .finalize_checkpoint(CheckpointSeq(50), 1_600, EmissionEpoch(2))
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
        proof.verify(768).unwrap();

        // Mid-epoch reconstitution (same RotationEpoch) MUST fail!
        let mut mid_epoch = proof.clone();
        mid_epoch.reconstitution_rotation_epoch = RotationEpoch(7);
        assert!(mid_epoch.verify(768).is_err());

        // Legacy m -> 2m expansion MUST fail!
        let mut expanded = proof.clone();
        expanded.committee_size = 768;
        assert!(expanded.verify(384).is_err());

        // Quorum downgrade below alpha = 0.70 MUST fail!
        let mut downgraded = proof.clone();
        downgraded.quorum_size = 513;
        assert!(downgraded.verify(768).is_err());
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
}
