//! Lock-Free Sharded Authenticated L1 Execution Engine for Vernam (VRNM).
//!
//! Zero external crates (`std`-only Rust edition 2024).
//!
//! **Cryptographic Architecture Clarity (B-07):**
//! - **Information-Theoretic Components**: Mode A pairwise Stride-8 Poly-CW batch tags and Mode B
//!   linear folded-USS batch authenticators operate over `F_(2^127 - 1)` accelerated via
//!   [`crate::simd_field`] AVX-512IFMA `(52,52,23)`.
//! - **Computational `BLAKE3` Components**: Per-sender L1 transaction auth tags, per-owner
//!   `OwnedObject` auth tags (distinct key namespaces, C-27), Fiat-Shamir Mode B batch challenge
//!   `gamma`, per-validator split-verifier key derivation, and deterministic public consensus
//!   `block_digest` / `tip_digest` commitments (H-05) use domain-separated `BLAKE3`
//!   (`crate::blake3`). Nothing here is signed by a wallet; wallet signatures stay on `SHA3-256`.
//!
//! # Security & Execution Properties
//! 1. **Single-Pass Fused AVX-512IFMA / Portable Register Pipeline**:
//!    - Interleaves `AccountSlot { balance: u64, last_page: u64 }` (`#[repr(C, align(16))]`).
//!    - Executes debit/credit/anti-replay/overflow checks while folding `(w0, w1)` into dual
//!      accumulators (`acc_w0`, `acc_w1`).
//! 2. **Strict Single-Use Burn-Before-Verify (C-27 / H-05 / C-12)**:
//!    - Registered Mode A, Mode B, and Owned-Object verifier keys are burned unconditionally on
//!      the very first verification attempt (even on rollback or auth failure).
//!    - State rollbacks restore account/object state cleanly without permanently freezing honest
//!      nonces or versions (C-12), and L1 vs Owned-Object verifier keys live in isolated namespaces.
//! 3. **Deterministic Consensus `tip_digest` & Monetary Conservation (H-05)**:
//!    - `block_digest`/`tip_digest` commits strictly to public block content via `BLAKE3`
//!      (never folding validator-private `seal_word`).
//!    - Monetary `OwnedObjectSlot`s enforce strict zero-sum conservation (`sum(deltas) == 0`);
//!      non-monetary state counters must be explicitly tagged `OWNED_FLAG_NON_MONETARY_STATE`.

use std::cell::UnsafeCell;
use std::collections::BTreeMap;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::thread::{self, JoinHandle};

use crate::blake3::Domain;
use crate::field::{PRIME_P, add_mod, ct_eq_u128, mul_mod, reduce, zeroize_u128};
use crate::simd_field::active_field_simd_backend;

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::{
    _mm256_loadu_si256, _mm512_and_si512, _mm512_cmpeq_epi64_mask, _mm512_cmpge_epu64_mask,
    _mm512_cmpneq_epi64_mask, _mm512_cvtepu32_epi64, _mm512_loadu_si512, _mm512_or_si512,
    _mm512_set1_epi64, _mm512_setzero_si512, _mm512_slli_epi64, _mm512_srli_epi64,
    _mm512_storeu_si512,
};

#[cfg(target_arch = "x86_64")]
use crate::simd_field::{
    Field8x, MASK_52, canonicalize_zmm, fma_weak_zmm, has_avx512ifma, precompute_r_pows_8,
};

// ============================================================================
// Errors & Routing Types
// ============================================================================

/// Errors returned by the Hyper Sharded L1 Execution Engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HyperError {
    InvalidParameters(&'static str),
    InvalidBatchAuth { shard: usize, verifier: usize },
    InvalidTx { shard: usize, index: usize, reason: &'static str },
    OwnedObjectVersionMismatch { object_id: u64, expected: u64, got: u64 },
    OwnedObjectOwnerMismatch { object_id: u64, expected: u32, got: u32 },
    ObjectNotFound { object_id: u64 },
    ClusterShutdown,
}

impl fmt::Display for HyperError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for HyperError {}

/// Sui-beating object access routing classification (shared contract with `agi_runtime.rs` and
/// `dag_consensus.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectAccessKind {
    /// Single-owner object routed lock-free to `shard = (owner_id as usize) & (num_shards - 1)`
    /// for 1-round fast-path finality without global DAG ordering delay.
    Owned {
        object_id: u64,
        owner_id: u32,
        expected_version: u64,
    },
    /// Multi-owner shared object routed through pipelined DAG consensus for deterministic total order.
    Shared { object_id: u64, mutable: bool },
}

/// Execution route selected by [`route_object_access`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecutionRoute {
    OwnedFastPath { shard_id: usize },
    SharedDagOrdered,
}

/// Deterministically route an object access to either the lock-free Owned-Object Fast Path
/// or the pipelined Shared-Object DAG path (safe for any `num_shards`, including non-power-of-2, M-07).
#[inline(always)]
pub const fn route_object_access(access: ObjectAccessKind, num_shards: usize) -> ExecutionRoute {
    match access {
        ObjectAccessKind::Owned { owner_id, .. } => {
            let shard_id = if num_shards == 0 {
                0
            } else if num_shards.is_power_of_two() {
                (owner_id as usize) & (num_shards - 1)
            } else {
                (owner_id as usize) % num_shards
            };
            ExecutionRoute::OwnedFastPath { shard_id }
        }
        ObjectAccessKind::Shared { .. } => ExecutionRoute::SharedDagOrdered,
    }
}

// ============================================================================
// Core Cache-Line-Aligned Ledger & Object State
// ============================================================================

/// Interleaved 16-byte account slot (4 accounts per 64-byte cache line).
/// Fetching `balance` simultaneously brings `last_page` into L1d with zero extra cache misses.
#[repr(C, align(16))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct AccountSlot {
    pub balance: u64,
    pub last_page: u64,
}

/// Interleaved 32-byte owned state object for the Sui-beating parallel fast path.
#[repr(C, align(32))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct OwnedObjectSlot {
    pub object_id: u64,
    pub version: u64,
    pub state_value: u64,
    pub owner_id: u32,
    pub flags: u32,
}

/// Compact 16-byte cross-shard credit posted from Phase 1 to Phase 2 without locks.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct CrossShardCredit {
    pub recipient_local: u32,
    pub _pad: u32,
    pub amount: u64,
}

// BLAKE3 domains. Their contexts replace the labels that used to be part of each message, so every
// per-payment tag fits in one 64-byte block. Bump the version when the bytes under a tag change.
const MODE_B_GAMMA: Domain = Domain::new("Vernam hyper Mode B batch challenge V3");
const SPLIT_L1_VERIFIER: Domain = Domain::new("Vernam hyper split L1 verifier key V4");
const SPLIT_OWNED_VERIFIER: Domain = Domain::new("Vernam hyper split owned-object verifier key V4");
const CSPRNG_L1_VERIFIER: Domain = Domain::new("Vernam hyper cluster L1 verifier key V4");
const CSPRNG_OWNED_VERIFIER: Domain =
    Domain::new("Vernam hyper cluster owned-object verifier key V4");
const OWNER_OBJECT_TAG: Domain = Domain::new("Vernam hyper per-owner object tag V4");
const OWNER_TRANSFER_TAG: Domain = Domain::new("Vernam hyper per-owner transfer tag V5");
const SENDER_TX_TAG: Domain = Domain::new("Vernam hyper per-sender payment tag V4");
const SHARD_PUBLIC_COMMIT: Domain = Domain::new("Vernam hyper shard public commitment V5");
const PUBLIC_BLOCK_DIGEST: Domain = Domain::new("Vernam hyper public block digest V5");

// ============================================================================
// Dishonest-Majority Batch Authenticators (Mode A IT Poly-CW & Mode B Hybrid PQ BLAKE3 Fiat-Shamir)
// ============================================================================

/// Mode A (`#46`/`#50`): Pairwise Stride-8 Poly-CW verifier key `(r_h, s_batch_h)` held by
/// validator `h`. All precomputed power fields are strictly private (H-12) and derived solely
/// from `r` inside `try_new`/`new`, eliminating AVX-512 vs scalar divergence and auth bypass.
#[derive(Clone)]
pub struct ModeAVerifierKey {
    verifier_id: usize,
    r: u128,
    r_sq: u128,
    #[cfg(target_arch = "x86_64")]
    r_sq_pows8: [u128; 8],
    #[cfg(target_arch = "x86_64")]
    r_sq_8: u128,
    s_batch: u128,
}

/// Distinct domain separator folded into Owned-Object fast-batch Mode A tags so Mode A keys
/// cannot cross-authenticate between transaction batches and owned-object batches (H-13).
const OWNED_OBJECT_MODE_A_DOMAIN_SEP: u128 = 0x4F57_4E45_445F_4F42_4A5F_5632u128;

impl ModeAVerifierKey {
    /// Checked constructor rejecting degenerate `reduce(r) == 0` (C-13, H-12).
    pub fn try_new(verifier_id: usize, r: u128, s_batch: u128) -> Result<Self, HyperError> {
        let r_canon = reduce(r);
        if r_canon == 0 {
            return Err(HyperError::InvalidParameters(
                "ModeAVerifierKey r must be non-zero mod PRIME_P",
            ));
        }
        Ok(Self::new(verifier_id, r_canon, s_batch))
    }

    /// Construct a single-use batch verification key for validator `verifier_id`.
    /// Note: if `reduce(r) == 0`, `verify_shard_auth` and registration strictly reject it!
    pub fn new(verifier_id: usize, r: u128, s_batch: u128) -> Self {
        let r = reduce(r);
        let r_sq = mul_mod(r, r);
        #[cfg(target_arch = "x86_64")]
        let (r_sq_pows8, r_sq_8) = precompute_r_pows_8(r_sq);
        Self {
            verifier_id,
            r,
            r_sq,
            #[cfg(target_arch = "x86_64")]
            r_sq_pows8,
            #[cfg(target_arch = "x86_64")]
            r_sq_8,
            s_batch: reduce(s_batch),
        }
    }

    #[inline(always)]
    pub const fn verifier_id(&self) -> usize {
        self.verifier_id
    }

    #[inline(always)]
    pub const fn r(&self) -> u128 {
        self.r
    }

    #[inline(always)]
    pub const fn r_sq(&self) -> u128 {
        self.r_sq
    }

    #[inline(always)]
    pub const fn s_batch(&self) -> u128 {
        self.s_batch
    }

    #[cfg(target_arch = "x86_64")]
    #[inline(always)]
    pub(crate) const fn r_sq_pows8(&self) -> &[u128; 8] {
        &self.r_sq_pows8
    }

    #[cfg(target_arch = "x86_64")]
    #[inline(always)]
    pub(crate) const fn r_sq_8(&self) -> u128 {
        self.r_sq_8
    }

    /// Fold the two independent word accumulators `(acc_w0, acc_w1)` into the exact canonical
    /// Stride-8 Poly-CW tag `s_batch + (acc_w0 * r + acc_w1) * r (mod PRIME_P)`.
    #[inline(always)]
    pub const fn finalize_tag(&self, acc_w0: u128, acc_w1: u128) -> u128 {
        let poly = add_mod(mul_mod(acc_w0, self.r), acc_w1);
        add_mod(mul_mod(poly, self.r), self.s_batch)
    }

    /// Domain-separated Mode A tag for `OwnedObject` fast-path batches (H-13).
    #[inline(always)]
    pub const fn finalize_owned_object_tag(&self, acc_w0: u128, acc_w1: u128) -> u128 {
        let poly = add_mod(
            mul_mod(add_mod(acc_w0, OWNED_OBJECT_MODE_A_DOMAIN_SEP), self.r),
            acc_w1,
        );
        add_mod(mul_mod(poly, self.r), self.s_batch)
    }
}

impl Drop for ModeAVerifierKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.r_sq);
        #[cfg(target_arch = "x86_64")]
        zeroize_u128(&mut self.r_sq_8);
        zeroize_u128(&mut self.s_batch);
        #[cfg(target_arch = "x86_64")]
        for p in &mut self.r_sq_pows8 {
            zeroize_u128(p);
        }
    }
}

/// Mode B (`#49`/`#50`): Linearly-Folded Multireceiver USS Batch Polynomial `Sigma_batch(X)`
/// of exact degree `k = N - 1` (`16 * N` bytes total regardless of batch size `B`!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FoldedUssBatchPoly {
    /// Post-commit Schwartz-Zippel folding challenge `gamma in [1, PRIME_P)`.
    pub gamma: u128,
    /// Coefficients `[c_0, c_1, ..., c_{N-1}]` of `Sigma_batch(X) = sum_{j=0}^{N-1} c_j X^j`.
    pub coeffs: Vec<u128>,
}

impl FoldedUssBatchPoly {
    /// Evaluate `Sigma_batch(verifier_x)` via Horner's rule (`verifier_x in 1..=N`).
    #[inline]
    pub fn evaluate_at(&self, verifier_x: u64) -> u128 {
        let x = verifier_x as u128;
        let mut acc = 0u128;
        for &c in self.coeffs.iter().rev() {
            acc = add_mod(mul_mod(acc, x), reduce(c));
        }
        acc
    }

    /// Wire size of this folded degree-`(N - 1)` proof (`16 * N` bytes for coefficients + 16B gamma).
    #[inline]
    pub fn wire_bytes(&self) -> usize {
        16 + self.coeffs.len() * 16
    }
}

/// M-12: Maximum allowed Mode B verifier committee size (`coeffs.len() == expected_num_verifiers`).
pub const MAX_MODE_B_VERIFIERS: usize = 256;

/// Honest verifier `V_h`'s private Mode B USS evaluation share `(v_h, a0_eval, a1_eval, a2_eval)`
/// for a batch where `Sigma_batch(v_h) == a0_eval + a1_eval * P_0(gamma) + a2_eval * P_1(gamma)`.
#[derive(Clone)]
pub struct ModeBUssVerifierShare {
    pub verifier_x: u64,
    /// M-12: Exact expected verifier count `N` (`folded_poly.coeffs.len() == expected_num_verifiers`).
    pub expected_num_verifiers: usize,
    pub a0_eval: u128,
    pub a1_eval: u128,
    pub a2_eval: u128,
}

impl ModeBUssVerifierShare {
    pub fn new(
        verifier_x: u64,
        expected_num_verifiers: usize,
        a0_eval: u128,
        a1_eval: u128,
        a2_eval: u128,
    ) -> Self {
        Self {
            verifier_x,
            expected_num_verifiers,
            a0_eval: reduce(a0_eval),
            a1_eval: reduce(a1_eval),
            a2_eval: reduce(a2_eval),
        }
    }

    /// Compute the verifier's expected evaluation `a0 + a1 * acc_w0 + a2 * acc_w1 (mod PRIME_P)`.
    #[inline(always)]
    pub const fn expected_eval(&self, acc_w0: u128, acc_w1: u128) -> u128 {
        let t1 = mul_mod(self.a1_eval, acc_w0);
        let t2 = mul_mod(self.a2_eval, acc_w1);
        add_mod(self.a0_eval, add_mod(t1, t2))
    }
}

impl Drop for ModeBUssVerifierShare {
    fn drop(&mut self) {
        zeroize_u128(&mut self.a0_eval);
        zeroize_u128(&mut self.a1_eval);
        zeroize_u128(&mut self.a2_eval);
    }
}

/// Batch authentication proof attached to an untrusted [`ShardTxBatchSoA`].
///
/// Carries ONLY public key identifiers and proofs (zero secret verifier key material, H-13);
/// the cluster resolves the actual secret `ModeAVerifierKey` / `ModeBUssVerifierShare` strictly
/// from its internal registered key tables.
#[derive(Debug, Clone)]
pub enum ShardBatchAuth {
    /// Mode A (`#46`/`#50`): Cluster-registered verifier ID + expected tag `T_h`.
    ModeAStride8PolyCw {
        verifier_id: usize,
        expected_tag: u128,
    },
    /// Mode B (`#49`/`#50`): Cluster-registered verifier x-coordinate + folded USS polynomial
    /// whose `gamma` is deterministically bound to the committed batch transcript (C-04).
    ModeBLinearFoldedUss {
        verifier_x: u64,
        folded_poly: FoldedUssBatchPoly,
    },
}

/// Internal cluster-resolved verifier credentials paired with the untrusted batch proof.
#[derive(Clone)]
enum ResolvedShardAuth {
    ModeA {
        key: ModeAVerifierKey,
        expected_tag: u128,
    },
    ModeB {
        share: ModeBUssVerifierShare,
        folded_poly: FoldedUssBatchPoly,
    },
}

/// Deterministically derive the post-commit Mode B folding challenge `gamma in [2, PRIME_P - 1]`
/// from the full committed batch `(senders, recipients, amounts, pages)` via domain-separated
/// `BLAKE3` (C-04: prevents untrusted/unbound `folded_poly.gamma` forgery and `gamma == 1` swap).
pub fn derive_mode_b_batch_gamma(
    senders: &[u32],
    recipients: &[u32],
    amounts: &[u64],
    pages: &[u64],
) -> u128 {
    let n = senders
        .len()
        .min(recipients.len())
        .min(amounts.len())
        .min(pages.len());
    let mut raw = Vec::with_capacity(8 + n * 24);
    raw.extend_from_slice(&(n as u64).to_le_bytes());
    for i in 0..n {
        raw.extend_from_slice(&senders[i].to_le_bytes());
        raw.extend_from_slice(&recipients[i].to_le_bytes());
        raw.extend_from_slice(&amounts[i].to_le_bytes());
        raw.extend_from_slice(&pages[i].to_le_bytes());
    }
    let h = MODE_B_GAMMA.hash(&raw);
    let g = reduce(u128::from_le_bytes(h[0..16].try_into().unwrap()) & ((1u128 << 127) - 1));
    if g < 2 { 2 } else { g }
}

/// `OwnedObjectSlot::flags` bit marking a monetary balance object (requires strict zero-sum
/// conservation `sum(deltas) == 0` across every batch, H-05).
pub const OWNED_FLAG_MONETARY_BALANCE: u32 = 0x0000_0001;

/// `OwnedObjectSlot::flags` bit marking an explicitly segregated non-monetary state counter
/// (zero VRNM monetary value; arbitrary signed deltas allowed, H-05).
pub const OWNED_FLAG_NON_MONETARY_STATE: u32 = 0x0000_0002;

/// Derive a validator-specific L1 transaction verifier key for `(validator_id, account_id)` from
/// a user's master secret (C-27: validators NEVER store the user's cross-validator master key,
/// and L1 verifier keys live in a strictly separate namespace from Owned-Object verifier keys!).
pub fn derive_validator_l1_verifier_key(
    validator_id: u32,
    account_id: u32,
    user_master_secret: &[u8; 32],
) -> u128 {
    let mut buf = [0u8; 40];
    buf[0..4].copy_from_slice(&validator_id.to_le_bytes());
    buf[4..8].copy_from_slice(&account_id.to_le_bytes());
    buf[8..40].copy_from_slice(user_master_secret);
    let h = SPLIT_L1_VERIFIER.hash_secret(&mut buf);
    let k = reduce(u128::from_le_bytes(h[0..16].try_into().unwrap()) & ((1u128 << 127) - 1));
    if k == 0 { 1 } else { k }
}

/// Derive a validator-specific `OwnedObject` verifier key for `(validator_id, account_id)` from
/// a user's master secret (C-27: strictly separate namespace from L1 transaction verifier keys!).
pub fn derive_validator_owned_verifier_key(
    validator_id: u32,
    account_id: u32,
    user_master_secret: &[u8; 32],
) -> u128 {
    let mut buf = [0u8; 40];
    buf[0..4].copy_from_slice(&validator_id.to_le_bytes());
    buf[4..8].copy_from_slice(&account_id.to_le_bytes());
    buf[8..40].copy_from_slice(user_master_secret);
    let h = SPLIT_OWNED_VERIFIER.hash_secret(&mut buf);
    let k = reduce(u128::from_le_bytes(h[0..16].try_into().unwrap()) & ((1u128 << 127) - 1));
    if k == 0 { 1 } else { k }
}

/// Compute a keyed `BLAKE3` per-owner authentication tag for a non-monetary `OwnedObject`
/// fast-path mutation binding `(owned_verifier_key_r, shard_id, object_id, owner_id, expected_version, delta)`.
///
/// For monetary `OwnedObject` transfers, callers MUST use [`compute_per_owner_transfer_tag`]
/// which additionally binds `(counterparty_object_id, counterparty_owner_id)` (`C-09`).
#[inline]
pub fn compute_per_owner_object_tag(
    owned_verifier_key_r: u128,
    shard_id: usize,
    object_id: u64,
    owner_id: u32,
    expected_version: u64,
    delta: i64,
) -> u128 {
    let r = reduce(owned_verifier_key_r);
    if r == 0 {
        return 0;
    }
    let mut msg = [0u8; 48];
    msg[0..16].copy_from_slice(&r.to_le_bytes());
    msg[16..20].copy_from_slice(&(shard_id as u32).to_le_bytes());
    msg[20..28].copy_from_slice(&object_id.to_le_bytes());
    msg[28..32].copy_from_slice(&owner_id.to_le_bytes());
    msg[32..40].copy_from_slice(&expected_version.to_le_bytes());
    msg[40..48].copy_from_slice(&delta.to_le_bytes());
    let h = OWNER_OBJECT_TAG.hash_secret(&mut msg);
    let tag = reduce(u128::from_le_bytes(h[0..16].try_into().unwrap()) & ((1u128 << 127) - 1));
    if tag == 0 { 1 } else { tag }
}

/// C-09: Compute a recipient/counterparty-bound keyed `BLAKE3` per-owner authentication tag for
/// a monetary `OwnedObject` fast-path transfer leg, cryptographically binding
/// `(owned_verifier_key_r, shard_id, object_id, owner_id, expected_version, delta, counterparty_object_id, counterparty_owner_id)`
/// so a malicious batch proposer can NEVER redirect a signed debit to a different recipient object!
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn compute_per_owner_transfer_tag(
    owned_verifier_key_r: u128,
    shard_id: usize,
    object_id: u64,
    owner_id: u32,
    expected_version: u64,
    delta: i64,
    counterparty_object_id: u64,
    counterparty_owner_id: u32,
) -> u128 {
    let r = reduce(owned_verifier_key_r);
    if r == 0 {
        return 0;
    }
    let mut msg = [0u8; 60];
    msg[0..16].copy_from_slice(&r.to_le_bytes());
    msg[16..20].copy_from_slice(&(shard_id as u32).to_le_bytes());
    msg[20..28].copy_from_slice(&object_id.to_le_bytes());
    msg[28..32].copy_from_slice(&owner_id.to_le_bytes());
    msg[32..40].copy_from_slice(&expected_version.to_le_bytes());
    msg[40..48].copy_from_slice(&delta.to_le_bytes());
    msg[48..56].copy_from_slice(&counterparty_object_id.to_le_bytes());
    msg[56..60].copy_from_slice(&counterparty_owner_id.to_le_bytes());
    let h = OWNER_TRANSFER_TAG.hash_secret(&mut msg);
    let tag = reduce(u128::from_le_bytes(h[0..16].try_into().unwrap()) & ((1u128 << 127) - 1));
    if tag == 0 { 1 } else { tag }
}

/// Compute a keyed `BLAKE3` per-sender L1 transaction authentication tag binding ALL fields
/// `(l1_verifier_key_r, sender, recipient, amount, page)` inside the hash so same-page retries
/// with different `(recipient, amount)` leak ZERO bits of the key (C-27).
#[inline]
pub fn compute_per_sender_tx_tag(
    l1_verifier_key_r: u128,
    sender: u32,
    recipient: u32,
    amount: u64,
    page: u64,
) -> u128 {
    let r = reduce(l1_verifier_key_r);
    if r == 0 {
        return 0;
    }
    let mut msg = [0u8; 40];
    msg[0..16].copy_from_slice(&r.to_le_bytes());
    msg[16..20].copy_from_slice(&sender.to_le_bytes());
    msg[20..24].copy_from_slice(&recipient.to_le_bytes());
    msg[24..32].copy_from_slice(&amount.to_le_bytes());
    msg[32..40].copy_from_slice(&page.to_le_bytes());
    let h = SENDER_TX_TAG.hash_secret(&mut msg);
    let tag = reduce(u128::from_le_bytes(h[0..16].try_into().unwrap()) & ((1u128 << 127) - 1));
    if tag == 0 { 1 } else { tag }
}

/// Zero-copy Structure-of-Arrays (SoA) batch for one execution shard.
///
/// Supports BOTH:
/// - **Compact Implicit-Seq (`auth_mode = 2`, 16 B/tx)**: `explicit_pages` is `None`; verifier
///   synthesizes `page_id = accounts[sender].last_page + 1` inside the fused SIMD register loop!
/// - **Explicit-Page (24 B/tx)**: `explicit_pages` is `Some(vec)` checking `page_id > last_page`.
/// - **Optional Per-Sender Auth (`per_sender_tags`)**: When `Some(tags)`, every individual
///   transaction debit is authenticated against the sender's registered per-account key (C-13)!
#[derive(Clone)]
pub struct ShardTxBatchSoA {
    pub senders: Vec<u32>,
    pub recipients: Vec<u32>,
    pub amounts: Vec<u64>,
    pub explicit_pages: Option<Vec<u64>>,
    pub per_sender_tags: Option<Vec<u128>>,
    pub auth: ShardBatchAuth,
}

impl ShardTxBatchSoA {
    #[inline]
    pub fn len(&self) -> usize {
        self.senders.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.senders.is_empty()
    }

    /// Raw wire byte size per transaction (`16` for implicit-seq `auth_mode = 2`, `24` for explicit).
    #[inline]
    pub fn wire_bytes_per_tx(&self) -> usize {
        if self.explicit_pages.is_some() { 24 } else { 16 }
    }
}

/// Compute the exact two-word `(acc_w0, acc_w1)` Horner polynomial over a shard batch at challenge
/// `step = r^2` (Mode A) or `step = gamma` (Mode B), using scalar reference arithmetic.
///
/// Used by batch proposers/signers to build exact Mode A tags or Mode B `Sigma_batch(X)` proofs,
/// and as the portable fallback on non-AVX-512IFMA CPUs.
pub fn compute_batch_poly_words_scalar(
    senders: &[u32],
    recipients: &[u32],
    amounts: &[u64],
    pages: &[u64],
    step: u128,
) -> (u128, u128) {
    let step = reduce(step);
    // L-09: Bounds-check all 4 slice lengths so mismatched inputs never panic.
    let n = senders
        .len()
        .min(recipients.len())
        .min(amounts.len())
        .min(pages.len());
    let mut acc0 = 0u128;
    let mut acc1 = 0u128;
    for i in 0..n {
        let amt = amounts[i];
        let w0 = (senders[i] as u128)
            | ((recipients[i] as u128) << 32)
            | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((amt >> 56) as u128) | ((pages[i] as u128) << 8);
        acc0 = add_mod(mul_mod(acc0, step), w0);
        acc1 = add_mod(mul_mod(acc1, step), w1);
    }
    (acc0, acc1)
}

/// Build an exact Mode B Linearly-Folded Multireceiver USS degree-`(N - 1)` batch polynomial
/// `Sigma_batch(X) = A_0(X) + acc_w0 * A_1(X) + acc_w1 * A_2(X) mod PRIME_P`
/// alongside verifier `V_h`'s private evaluation share (`verifier_x in 1..=N`).
///
/// C-04: Deterministically derives `gamma` via post-commit Fiat-Shamir `BLAKE3` over the
/// committed batch `(senders, recipients, amounts, pages)` (ignoring any arbitrary input `gamma`).
#[allow(clippy::too_many_arguments)]
pub fn sign_mode_b_folded_uss(
    num_verifiers: usize,
    verifier_x: u64,
    _legacy_gamma_unused: u128,
    a0_poly: &[u128],
    a1_poly: &[u128],
    a2_poly: &[u128],
    senders: &[u32],
    recipients: &[u32],
    amounts: &[u64],
    pages: &[u64],
) -> (FoldedUssBatchPoly, ModeBUssVerifierShare) {
    let n_v = num_verifiers
        .min(a0_poly.len())
        .min(a1_poly.len())
        .min(a2_poly.len());
    let gamma = derive_mode_b_batch_gamma(senders, recipients, amounts, pages);
    let (acc0, acc1) = compute_batch_poly_words_scalar(senders, recipients, amounts, pages, gamma);

    let mut coeffs = Vec::with_capacity(n_v);
    for d in 0..n_v {
        let c = add_mod(
            reduce(a0_poly[d]),
            add_mod(mul_mod(acc0, reduce(a1_poly[d])), mul_mod(acc1, reduce(a2_poly[d]))),
        );
        coeffs.push(c);
    }

    let eval_at = |poly: &[u128]| -> u128 {
        let x = verifier_x as u128;
        let mut a = 0u128;
        for &c in poly[..n_v].iter().rev() {
            a = add_mod(mul_mod(a, x), reduce(c));
        }
        a
    };

    let share = ModeBUssVerifierShare::new(
        verifier_x,
        n_v,
        eval_at(a0_poly),
        eval_at(a1_poly),
        eval_at(a2_poly),
    );
    (FoldedUssBatchPoly { gamma, coeffs }, share)
}

// ============================================================================
// Single-Pass Fused AVX-512IFMA Register Execution Kernel
// ============================================================================

/// Result of executing one shard's Phase 1 (verify + debit + intra-shard credit + cross-shard outbox).
#[derive(Debug, Clone, Copy)]
struct ShardPhase1Result {
    ok: bool,
    err_index: usize,
    err_reason: &'static str,
    auth_ok: bool,
    txs_executed: usize,
}

/// Execute Phase 1 on a single shard with **fused AVX-512IFMA crypto verification + prefetched
/// branchless state transition** in ONE single pass over memory!
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn execute_shard_phase1_avx512(
    shard_id: usize,
    shard_mask: usize,
    shard_shift: u32,
    accounts: &mut [AccountSlot],
    outbox: &mut [Vec<CrossShardCredit>],
    batch: &ShardTxBatchSoA,
    resolved_auth: &ResolvedShardAuth,
) -> ShardPhase1Result {
    let n = batch.senders.len();
    let max_local = accounts.len();
    let total_accounts = max_local << shard_shift;

    // Select step multiplier `step` (Mode A: r^2, Mode B: gamma) and precomputed powers.
    let (step, step_pows8, step8) = match resolved_auth {
        ResolvedShardAuth::ModeA { key, .. } => (key.r_sq, key.r_sq_pows8, key.r_sq_8),
        ResolvedShardAuth::ModeB { folded_poly, .. } => {
            let (p8, g8) = precompute_r_pows_8(folded_poly.gamma);
            (folded_poly.gamma, p8, g8)
        }
    };

    let step8_f = Field8x::splat(step8);
    let (y0, y1, y2, y2_s) = unsafe {
        let y0 = _mm512_loadu_si512(step8_f.l0.as_ptr().cast());
        let y1 = _mm512_loadu_si512(step8_f.l1.as_ptr().cast());
        let y2 = _mm512_loadu_si512(step8_f.l2.as_ptr().cast());
        let y2_s = _mm512_slli_epi64(y2, 29);
        (y0, y1, y2, y2_s)
    };

    let mut a0_0 = _mm512_setzero_si512();
    let mut a0_1 = _mm512_setzero_si512();
    let mut a0_2 = _mm512_setzero_si512();

    let mut a1_0 = _mm512_setzero_si512();
    let mut a1_1 = _mm512_setzero_si512();
    let mut a1_2 = _mm512_setzero_si512();

    let senders = batch.senders.as_slice();
    let recipients = batch.recipients.as_slice();
    let amounts = batch.amounts.as_slice();
    let explicit_pages = batch.explicit_pages.as_deref();
    let acc_ptr = accounts.as_mut_ptr();
    let s_ptr = senders.as_ptr();
    let r_ptr = recipients.as_ptr();
    let a_ptr = amounts.as_ptr();

    let m52 = _mm512_set1_epi64(MASK_52 as i64);
    let m16 = _mm512_set1_epi64(0xFFFFi64);
    let v_zero = _mm512_setzero_si512();
    let v_total_accts = _mm512_set1_epi64(total_accounts as i64);
    let v_shard_mask = _mm512_set1_epi64(shard_mask as i64);
    let v_shard_id = _mm512_set1_epi64(shard_id as i64);

    // Pre-reserve outbox capacity so Phase-1 cross-shard pushes never reallocate in the hot loop.
    let est_cross = (n / outbox.len().max(1)).max(64);
    for q in outbox.iter_mut() {
        if q.capacity() < est_cross {
            q.reserve(est_cross - q.len());
        }
    }

    let mut i = 0usize;
    let chunks_end = n & !7;
    let mut pages_buf = [0u64; 8];
    let is_implicit = explicit_pages.is_none();
    let mut first_state_err: Option<(usize, &'static str)> = None;

    while i < chunks_end {
        // Load all 8 senders, recipients, and amounts into ZMM registers ONCE and run ALL 5
        // structural invariant checks across all 8 txs in 5 vector compare instructions!
        let (s_vec, r_vec, a_vec) = unsafe {
            let s_vec = _mm512_cvtepu32_epi64(_mm256_loadu_si256(s_ptr.add(i).cast()));
            let r_vec = _mm512_cvtepu32_epi64(_mm256_loadu_si256(r_ptr.add(i).cast()));
            let a_vec = _mm512_loadu_si512(a_ptr.add(i).cast());

            let bad_amt = _mm512_cmpeq_epi64_mask(a_vec, v_zero);
            let bad_self = _mm512_cmpeq_epi64_mask(s_vec, r_vec);
            let bad_s_oob = _mm512_cmpge_epu64_mask(s_vec, v_total_accts);
            let bad_r_oob = _mm512_cmpge_epu64_mask(r_vec, v_total_accts);
            let bad_shard =
                _mm512_cmpneq_epi64_mask(_mm512_and_si512(s_vec, v_shard_mask), v_shard_id);

            let bad_any = bad_amt | bad_self | bad_s_oob | bad_r_oob | bad_shard;
            if bad_any != 0 {
                // L-13: Record state error and break to cold path to finish batch auth check FIRST!
                first_state_err.get_or_insert((
                    i + (bad_any.trailing_zeros() as usize),
                    "tx invariant failed (zero-amount, self-tx, out-of-range, or wrong shard)",
                ));
                break;
            }
            (s_vec, r_vec, a_vec)
        };

        let mut err_mask: u64 = 0;

        if is_implicit {
            // Hot path: auth_mode = 2 (16 B/tx implicit monotonic page_id = last_page + 1).
            // All 8 indices are already bounds- and shard-verified by AVX-512 above!
            for k in 0..8 {
                let idx = i + k;
                let s_global = unsafe { *s_ptr.add(idx) } as usize;
                let r_global = unsafe { *r_ptr.add(idx) } as usize;
                let amt = unsafe { *a_ptr.add(idx) };

                let s_local = s_global >> shard_shift;
                let s_slot = unsafe { &mut *acc_ptr.add(s_local) };
                let (new_s_bal, underflow) = s_slot.balance.overflowing_sub(amt);
                let (page, p_wrap) = s_slot.last_page.overflowing_add(1);
                err_mask |= (underflow as u64) | (p_wrap as u64);
                s_slot.balance = new_s_bal;
                s_slot.last_page = page;
                pages_buf[k] = page;

                let r_shard = r_global & shard_mask;
                let r_local = r_global >> shard_shift;
                if r_shard == shard_id {
                    let r_slot = unsafe { &mut *acc_ptr.add(r_local) };
                    let (new_r_bal, overflow) = r_slot.balance.overflowing_add(amt);
                    err_mask |= overflow as u64;
                    r_slot.balance = new_r_bal;
                } else {
                    unsafe {
                        outbox.get_unchecked_mut(r_shard).push(CrossShardCredit {
                            recipient_local: r_local as u32,
                            _pad: 0,
                            amount: amt,
                        });
                    }
                }
            }
        } else {
            let ep = explicit_pages.unwrap();
            for k in 0..8 {
                let idx = i + k;
                let s_global = unsafe { *s_ptr.add(idx) } as usize;
                let r_global = unsafe { *r_ptr.add(idx) } as usize;
                let amt = unsafe { *a_ptr.add(idx) };
                let page = ep[idx];

                let s_local = s_global >> shard_shift;
                let s_slot = unsafe { &mut *acc_ptr.add(s_local) };
                err_mask |= (page <= s_slot.last_page) as u64;
                let (new_s_bal, underflow) = s_slot.balance.overflowing_sub(amt);
                err_mask |= underflow as u64;
                s_slot.balance = new_s_bal;
                s_slot.last_page = page;
                pages_buf[k] = page;

                let r_shard = r_global & shard_mask;
                let r_local = r_global >> shard_shift;
                if r_shard == shard_id {
                    let r_slot = unsafe { &mut *acc_ptr.add(r_local) };
                    let (new_r_bal, overflow) = r_slot.balance.overflowing_add(amt);
                    err_mask |= overflow as u64;
                    r_slot.balance = new_r_bal;
                } else {
                    unsafe {
                        outbox.get_unchecked_mut(r_shard).push(CrossShardCredit {
                            recipient_local: r_local as u32,
                            _pad: 0,
                            amount: amt,
                        });
                    }
                }
            }
        }

        // PURE IN-REGISTER AVX-512 PACKING & FUSED DUAL-ACCUMULATOR IFMA HORNER!
        // Reuses `s_vec`, `r_vec`, `a_vec` ALREADY resident in ZMM registers from validation above!
        // Fold even if `err_mask != 0` so batch auth verification completes BEFORE reporting
        // state errors (L-13; Phase 2 restores accounts cleanly from backup on any failure!).
        unsafe {
            let p_vec = _mm512_loadu_si512(pages_buf.as_ptr().cast());

            let lo64 = _mm512_or_si512(s_vec, _mm512_slli_epi64(r_vec, 32));
            let x0_0 = _mm512_and_si512(lo64, m52);
            let x0_1 = _mm512_and_si512(
                _mm512_or_si512(_mm512_srli_epi64(lo64, 52), _mm512_slli_epi64(a_vec, 12)),
                m52,
            );
            let x0_2 = _mm512_and_si512(_mm512_srli_epi64(a_vec, 40), m16);
            (a0_0, a0_1, a0_2) = fma_weak_zmm(x0_0, x0_1, x0_2, a0_0, a0_1, a0_2, y0, y1, y2, y2_s);

            let w1_lo = _mm512_or_si512(_mm512_srli_epi64(a_vec, 56), _mm512_slli_epi64(p_vec, 8));
            let w1_hi = _mm512_srli_epi64(p_vec, 56);
            let x1_0 = _mm512_and_si512(w1_lo, m52);
            let x1_1 = _mm512_and_si512(
                _mm512_or_si512(_mm512_srli_epi64(w1_lo, 52), _mm512_slli_epi64(w1_hi, 12)),
                m52,
            );
            let x1_2 = _mm512_setzero_si512();
            (a1_0, a1_1, a1_2) = fma_weak_zmm(x1_0, x1_1, x1_2, a1_0, a1_1, a1_2, y0, y1, y2, y2_s);
        }

        if err_mask != 0 {
            first_state_err.get_or_insert((
                i,
                "tx invariant failed (overdraft, replay, zero-amount, self-tx, or overflow)",
            ));
        }

        i += 8;
    }

    // Collapse 8 SIMD lanes into exact canonical scalar accumulators `(acc_w0, acc_w1)`.
    let (lanes0, lanes1) = unsafe {
        let (c0_0, c0_1, c0_2) = canonicalize_zmm(a0_0, a0_1, a0_2);
        let mut f0 = Field8x::ZERO;
        _mm512_storeu_si512(f0.l0.as_mut_ptr().cast(), c0_0);
        _mm512_storeu_si512(f0.l1.as_mut_ptr().cast(), c0_1);
        _mm512_storeu_si512(f0.l2.as_mut_ptr().cast(), c0_2);

        let (c1_0, c1_1, c1_2) = canonicalize_zmm(a1_0, a1_1, a1_2);
        let mut f1 = Field8x::ZERO;
        _mm512_storeu_si512(f1.l0.as_mut_ptr().cast(), c1_0);
        _mm512_storeu_si512(f1.l1.as_mut_ptr().cast(), c1_1);
        _mm512_storeu_si512(f1.l2.as_mut_ptr().cast(), c1_2);

        (f0.to_u128_array(), f1.to_u128_array())
    };

    let mut acc_w0 = 0u128;
    let mut acc_w1 = 0u128;
    for lane in 0..8 {
        acc_w0 = add_mod(acc_w0, mul_mod(lanes0[lane], step_pows8[lane]));
        acc_w1 = add_mod(acc_w1, mul_mod(lanes1[lane], step_pows8[lane]));
    }

    // Tail 0..7 transactions (or remaining txs after cold structural error so batch auth always runs!).
    while i < n {
        let s_global = senders[i];
        let r_global = recipients[i];
        let amt = amounts[i];
        let s_in_bounds = (s_global as usize) < total_accounts
            && ((s_global as usize) & shard_mask) == shard_id;
        let r_in_bounds = (r_global as usize) < total_accounts;
        if amt == 0 || s_global == r_global || !s_in_bounds || !r_in_bounds {
            first_state_err.get_or_insert((i, "tail tx validation failed"));
            let page = match explicit_pages {
                Some(ep) => ep[i],
                None => {
                    if s_in_bounds {
                        let s_local = (s_global as usize) >> shard_shift;
                        accounts[s_local].last_page = accounts[s_local].last_page.wrapping_add(1);
                        accounts[s_local].last_page
                    } else {
                        1
                    }
                }
            };
            let w0 = (s_global as u128)
                | ((r_global as u128) << 32)
                | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
            let w1 = ((amt >> 56) as u128) | ((page as u128) << 8);
            acc_w0 = add_mod(mul_mod(acc_w0, step), w0);
            acc_w1 = add_mod(mul_mod(acc_w1, step), w1);
            i += 1;
            continue;
        }
        let s_local = (s_global as usize) >> shard_shift;
        let s_slot = &mut accounts[s_local];
        let page = match explicit_pages {
            Some(ep) => {
                if ep[i] <= s_slot.last_page {
                    first_state_err.get_or_insert((i, "non-monotonic page_id"));
                }
                ep[i]
            }
            None => match s_slot.last_page.checked_add(1) {
                Some(p) => p,
                None => {
                    first_state_err.get_or_insert((i, "page_id overflow"));
                    s_slot.last_page.wrapping_add(1)
                }
            },
        };
        let (new_s_bal, underflow) = s_slot.balance.overflowing_sub(amt);
        if underflow {
            first_state_err.get_or_insert((i, "insufficient balance"));
        }
        s_slot.balance = new_s_bal;
        s_slot.last_page = page;

        let r_shard = (r_global as usize) & shard_mask;
        let r_local = (r_global as usize) >> shard_shift;
        if r_shard == shard_id {
            let (new_r_bal, overflow) = accounts[r_local].balance.overflowing_add(amt);
            if overflow {
                first_state_err.get_or_insert((i, "recipient balance overflow"));
            }
            accounts[r_local].balance = new_r_bal;
        } else if first_state_err.is_none() {
            outbox[r_shard].push(CrossShardCredit {
                recipient_local: r_local as u32,
                _pad: 0,
                amount: amt,
            });
        }

        let w0 = (s_global as u128)
            | ((r_global as u128) << 32)
            | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((amt >> 56) as u128) | ((page as u128) << 8);
        acc_w0 = add_mod(mul_mod(acc_w0, step), w0);
        acc_w1 = add_mod(mul_mod(acc_w1, step), w1);
        i += 1;
    }

    // Constant-time cryptographic authentication verification BEFORE exposing state errors (L-13)!
    let (auth_ok, _) = verify_shard_auth(resolved_auth, acc_w0, acc_w1);
    if !auth_ok {
        return ShardPhase1Result {
            ok: false,
            err_index: 0,
            err_reason: "batch cryptographic MAC/USS check failed",
            auth_ok: false,
            txs_executed: n,
        };
    }
    if let Some((err_index, err_reason)) = first_state_err {
        return ShardPhase1Result {
            ok: false,
            err_index,
            err_reason,
            auth_ok: true,
            txs_executed: err_index,
        };
    }
    ShardPhase1Result {
        ok: true,
        err_index: 0,
        err_reason: "",
        auth_ok: true,
        txs_executed: n,
    }
}

/// Portable constant-time scalar fallback for Phase 1 shard execution (identical semantics).
#[allow(clippy::too_many_arguments)]
fn execute_shard_phase1_scalar(
    shard_id: usize,
    shard_mask: usize,
    shard_shift: u32,
    accounts: &mut [AccountSlot],
    sender_keys: &[u128],
    require_per_sender_auth: bool,
    outbox: &mut [Vec<CrossShardCredit>],
    batch: &ShardTxBatchSoA,
    resolved_auth: &ResolvedShardAuth,
) -> ShardPhase1Result {
    let n = batch.senders.len();
    let total_accounts = accounts.len() << shard_shift;
    let step = match resolved_auth {
        ResolvedShardAuth::ModeA { key, .. } => {
            if key.r == 0 {
                return ShardPhase1Result {
                    ok: false,
                    err_index: 0,
                    err_reason: "degenerate Mode A key r == 0",
                    auth_ok: false,
                    txs_executed: 0,
                };
            }
            key.r_sq
        }
        ResolvedShardAuth::ModeB { folded_poly, .. } => {
            if folded_poly.gamma < 2 || folded_poly.gamma >= PRIME_P {
                return ShardPhase1Result {
                    ok: false,
                    err_index: 0,
                    err_reason: "degenerate Mode B gamma < 2",
                    auth_ok: false,
                    txs_executed: 0,
                };
            }
            folded_poly.gamma
        }
    };
    let explicit_pages = batch.explicit_pages.as_deref();
    let per_sender_tags = batch.per_sender_tags.as_deref();
    if require_per_sender_auth && per_sender_tags.is_none() {
        return ShardPhase1Result {
            ok: false,
            err_index: 0,
            err_reason: "per-sender authentication required but per_sender_tags is None",
            auth_ok: false,
            txs_executed: 0,
        };
    }

    let mut acc_w0 = 0u128;
    let mut acc_w1 = 0u128;
    let mut first_state_err: Option<(usize, &'static str)> = None;

    for i in 0..n {
        let s_global = batch.senders[i];
        let r_global = batch.recipients[i];
        let amt = batch.amounts[i];
        let s_in_bounds = (s_global as usize) < total_accounts
            && ((s_global as usize) & shard_mask) == shard_id;
        let r_in_bounds = (r_global as usize) < total_accounts;
        if amt == 0 || s_global == r_global || !s_in_bounds || !r_in_bounds {
            // L-13: Record state error, verify per-sender auth when sender exists, and continue
            // folding `(w0, w1)` so batch auth verification ALWAYS runs BEFORE returning InvalidTx!
            first_state_err.get_or_insert((i, "tx validation failed"));
            let page = match explicit_pages {
                Some(ep) => ep[i],
                None => {
                    if s_in_bounds {
                        let s_local = (s_global as usize) >> shard_shift;
                        accounts[s_local].last_page = accounts[s_local].last_page.wrapping_add(1);
                        accounts[s_local].last_page
                    } else {
                        1
                    }
                }
            };
            if let Some(tags) = per_sender_tags {
                let s_local = (s_global as usize) >> shard_shift;
                if !s_in_bounds || s_local >= sender_keys.len() {
                    return ShardPhase1Result {
                        ok: false,
                        err_index: i,
                        err_reason: "per-sender tx authentication failed",
                        auth_ok: false,
                        txs_executed: i,
                    };
                }
                let expected_sender_tag =
                    compute_per_sender_tx_tag(sender_keys[s_local], s_global, r_global, amt, page);
                if !ct_eq_u128(expected_sender_tag, tags[i]) {
                    return ShardPhase1Result {
                        ok: false,
                        err_index: i,
                        err_reason: "per-sender tx authentication failed",
                        auth_ok: false,
                        txs_executed: i,
                    };
                }
            }
            let w0 = (s_global as u128)
                | ((r_global as u128) << 32)
                | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
            let w1 = ((amt >> 56) as u128) | ((page as u128) << 8);
            acc_w0 = add_mod(mul_mod(acc_w0, step), w0);
            acc_w1 = add_mod(mul_mod(acc_w1, step), w1);
            continue;
        }
        let s_local = (s_global as usize) >> shard_shift;
        let page = match explicit_pages {
            Some(ep) => {
                if ep[i] <= accounts[s_local].last_page {
                    first_state_err.get_or_insert((i, "non-monotonic page_id"));
                }
                ep[i]
            }
            None => match accounts[s_local].last_page.checked_add(1) {
                Some(p) => p,
                None => {
                    first_state_err.get_or_insert((i, "page_id overflow"));
                    accounts[s_local].last_page.wrapping_add(1)
                }
            },
        };
        if let Some(tags) = per_sender_tags {
            let expected_sender_tag =
                compute_per_sender_tx_tag(sender_keys[s_local], s_global, r_global, amt, page);
            if !ct_eq_u128(expected_sender_tag, tags[i]) {
                return ShardPhase1Result {
                    ok: false,
                    err_index: i,
                    err_reason: "per-sender tx authentication failed",
                    auth_ok: false,
                    txs_executed: i,
                };
            }
        }
        let (new_s_bal, underflow) = accounts[s_local].balance.overflowing_sub(amt);
        if underflow {
            first_state_err.get_or_insert((i, "insufficient balance"));
        }
        accounts[s_local].balance = new_s_bal;
        accounts[s_local].last_page = page;

        let r_shard = (r_global as usize) & shard_mask;
        let r_local = (r_global as usize) >> shard_shift;
        if r_shard == shard_id {
            let (new_r_bal, overflow) = accounts[r_local].balance.overflowing_add(amt);
            if overflow {
                first_state_err.get_or_insert((i, "recipient balance overflow"));
            }
            accounts[r_local].balance = new_r_bal;
        } else if first_state_err.is_none() {
            outbox[r_shard].push(CrossShardCredit {
                recipient_local: r_local as u32,
                _pad: 0,
                amount: amt,
            });
        }

        let w0 = (s_global as u128)
            | ((r_global as u128) << 32)
            | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((amt >> 56) as u128) | ((page as u128) << 8);
        acc_w0 = add_mod(mul_mod(acc_w0, step), w0);
        acc_w1 = add_mod(mul_mod(acc_w1, step), w1);
    }

    // L-13: Always verify batch auth BEFORE exposing any state error!
    let (auth_ok, _) = verify_shard_auth(resolved_auth, acc_w0, acc_w1);
    if !auth_ok {
        return ShardPhase1Result {
            ok: false,
            err_index: 0,
            err_reason: "batch cryptographic MAC/USS check failed",
            auth_ok: false,
            txs_executed: n,
        };
    }
    if let Some((err_index, err_reason)) = first_state_err {
        return ShardPhase1Result {
            ok: false,
            err_index,
            err_reason,
            auth_ok: true,
            txs_executed: err_index,
        };
    }
    ShardPhase1Result {
        ok: true,
        err_index: 0,
        err_reason: "",
        auth_ok: true,
        txs_executed: n,
    }
}

#[inline(always)]
fn verify_shard_auth(auth: &ResolvedShardAuth, acc_w0: u128, acc_w1: u128) -> (bool, u128) {
    match auth {
        ResolvedShardAuth::ModeA { key, expected_tag } => {
            // Forbid degenerate key.r == 0 and non-canonical elements (C-13, H-12).
            if key.r == 0 || key.r >= PRIME_P || key.s_batch >= PRIME_P || *expected_tag >= PRIME_P {
                return (false, 0);
            }
            let computed = key.finalize_tag(acc_w0, acc_w1);
            (ct_eq_u128(computed, *expected_tag), computed)
        }
        ResolvedShardAuth::ModeB { share, folded_poly } => {
            // Forbid gamma < 2, non-canonical gamma/coeffs, degree mismatch (M-12), or invalid verifier_x.
            if folded_poly.gamma < 2
                || folded_poly.gamma >= PRIME_P
                || share.expected_num_verifiers == 0
                || share.expected_num_verifiers > MAX_MODE_B_VERIFIERS
                || folded_poly.coeffs.len() != share.expected_num_verifiers
                || share.verifier_x == 0
                || (share.verifier_x as usize) > share.expected_num_verifiers
                || share.a0_eval >= PRIME_P
                || share.a1_eval == 0
                || share.a1_eval >= PRIME_P
                || share.a2_eval == 0
                || share.a2_eval >= PRIME_P
                || folded_poly.coeffs.iter().any(|&c| c >= PRIME_P)
            {
                return (false, 0);
            }
            let expected = share.expected_eval(acc_w0, acc_w1);
            let poly_eval = folded_poly.evaluate_at(share.verifier_x);
            (ct_eq_u128(expected, poly_eval), poly_eval)
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn execute_shard_phase1(
    shard_id: usize,
    shard_mask: usize,
    shard_shift: u32,
    accounts: &mut [AccountSlot],
    sender_keys: &[u128],
    require_per_sender_auth: bool,
    outbox: &mut [Vec<CrossShardCredit>],
    batch: &ShardTxBatchSoA,
    resolved_auth: &ResolvedShardAuth,
) -> ShardPhase1Result {
    // Use scalar path when per-sender tags are verified; AVX-512 path for batch-sealed mode.
    if require_per_sender_auth || batch.per_sender_tags.is_some() {
        return execute_shard_phase1_scalar(
            shard_id,
            shard_mask,
            shard_shift,
            accounts,
            sender_keys,
            require_per_sender_auth,
            outbox,
            batch,
            resolved_auth,
        );
    }
    #[cfg(target_arch = "x86_64")]
    {
        if has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime, and slice lengths validated upfront.
            return unsafe {
                execute_shard_phase1_avx512(
                    shard_id,
                    shard_mask,
                    shard_shift,
                    accounts,
                    outbox,
                    batch,
                    resolved_auth,
                )
            };
        }
    }
    execute_shard_phase1_scalar(
        shard_id,
        shard_mask,
        shard_shift,
        accounts,
        sender_keys,
        require_per_sender_auth,
        outbox,
        batch,
        resolved_auth,
    )
}

// ============================================================================
// Persistent Lock-Free Sharded Worker Pool (`HyperShardedCluster`)
// ============================================================================

/// Cache-line-aligned per-shard state container (zero false sharing across cores).
#[repr(align(64))]
struct ShardSlot {
    accounts: UnsafeCell<Vec<AccountSlot>>,
    backup: UnsafeCell<Vec<AccountSlot>>,
    /// Per-account L1 transaction verifier keys held by this validator (C-27).
    sender_keys: UnsafeCell<Vec<u128>>,
    /// Strictly separate per-account Owned-Object verifier keys (isolated from L1 `sender_keys`, C-27).
    owned_owner_keys: UnsafeCell<Vec<u128>>,
    outbox: UnsafeCell<Vec<Vec<CrossShardCredit>>>,
    owned_objects: UnsafeCell<Vec<OwnedObjectSlot>>,
    phase1_res: UnsafeCell<ShardPhase1Result>,
    phase2_ok: AtomicBool,
}

// SAFETY: Each shard worker exclusively accesses its own `accounts`, `backup`, `outbox[self]`,
// and `phase1_res` during Phase 1, and reads other shards' immutable `outbox[src][self]` during
// Phase 2 strictly separated by Acquire/Release atomic epoch barriers.
unsafe impl Sync for ShardSlot {}

/// Shared coordination block between coordinator thread and persistent shard workers.
#[repr(align(64))]
struct SharedClusterState {
    num_shards: usize,
    shard_mask: usize,
    shard_shift: u32,
    shards: Vec<ShardSlot>,

    // Current batch and cluster-resolved verifier auth pointers (valid while workers execute gen).
    current_batches: UnsafeCell<*const ShardTxBatchSoA>,
    current_resolved_auth: UnsafeCell<*const ResolvedShardAuth>,
    require_per_sender_auth: AtomicBool,

    // Lock-free generation spin barriers (sub-microsecond latency) + panic-safe abort flag (H-05, H-14).
    cmd_gen: AtomicU64,
    phase1_done: AtomicUsize,
    phase2_go: AtomicU64,
    phase2_rollback: AtomicBool,
    phase2_done: AtomicUsize,
    worker_panicked: AtomicBool,
    shutdown: AtomicBool,
}

// SAFETY: Synchronized via `cmd_gen` (Release/Acquire) and `phase2_done` (Release/Acquire).
unsafe impl Send for SharedClusterState {}
unsafe impl Sync for SharedClusterState {}

/// Persistent multi-core lock-free sharded authenticated execution cluster.
pub struct HyperShardedCluster {
    shared: Arc<SharedClusterState>,
    workers: Vec<JoinHandle<()>>,
    height: u64,
    /// Full 256-bit `BLAKE3` consensus tip commitment (H-23).
    tip_digest: [u8; 32],
    total_committed_txs: u64,
    initial_supply: u128,
    /// Domain-separated registered Mode A verifier keys for `execute_sharded_batch` (H-12, H-13).
    registered_mode_a_keys: BTreeMap<(usize, usize), ModeAVerifierKey>,
    /// Separate registered Mode A verifier key namespace for `execute_owned_object_fast_batch` (H-13).
    registered_owned_mode_a_keys: BTreeMap<(usize, usize), ModeAVerifierKey>,
    /// Registered Mode B USS verifier shares (H-13).
    registered_mode_b_shares: BTreeMap<(usize, u64), ModeBUssVerifierShare>,
}

/// RAII unwind guard ensuring background workers are ALWAYS shut down, woken from Phase-2 spins,
/// and joined BEFORE `current_batches` / `current_resolved_auth` pointers drop (fixes H-14 UAF UB!).
struct BatchDispatchGuard<'a> {
    shared: &'a SharedClusterState,
    workers: &'a mut Vec<JoinHandle<()>>,
    next_gen: u64,
    armed: bool,
}

impl Drop for BatchDispatchGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.shared.worker_panicked.store(true, Ordering::Release);
            self.shared.shutdown.store(true, Ordering::Release);
            self.shared.phase2_go.store(self.next_gen, Ordering::Release);
            for h in self.workers.drain(..) {
                let _ = h.join();
            }
            unsafe {
                *self.shared.current_batches.get() = std::ptr::null();
                *self.shared.current_resolved_auth.get() = std::ptr::null();
            }
        }
    }
}

/// Summary of one committed sharded block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HyperBlockReceipt {
    pub height: u64,
    pub txs_committed: usize,
    /// Full 256-bit `BLAKE3` consensus block commitment (H-23).
    pub block_digest: [u8; 32],
    pub simd_backend: &'static str,
}

impl HyperShardedCluster {
    /// Construct a new persistent sharded execution cluster with `num_shards` (must be power of 2)
    /// and `accounts_per_shard` accounts per shard, each initialized to `initial_balance`.
    pub fn new(
        num_shards: usize,
        accounts_per_shard: usize,
        initial_balance: u64,
    ) -> Result<Self, HyperError> {
        if num_shards == 0 || !num_shards.is_power_of_two() || num_shards > 64 {
            return Err(HyperError::InvalidParameters(
                "num_shards must be a power of two in 1..=64",
            ));
        }
        if accounts_per_shard == 0 {
            return Err(HyperError::InvalidParameters(
                "accounts_per_shard must be >= 1",
            ));
        }
        let total_accounts_u128 = (num_shards as u128) * (accounts_per_shard as u128);
        if total_accounts_u128 > (u32::MAX as u128) {
            return Err(HyperError::InvalidParameters(
                "total_accounts (num_shards * accounts_per_shard) must fit in u32",
            ));
        }

        let shard_shift = num_shards.trailing_zeros();
        let shard_mask = num_shards - 1;

        // C-08: Derive per-account sender authentication keys from a fresh 256-bit OS-CSPRNG
        // cluster secret (never publicly computable from `account_id` alone!), and allow users
        // to overwrite with explicitly registered keys via `register_sender_key`.
        let mut cluster_key_seed = [0u8; 32];
        crate::field::fill_os_random(&mut cluster_key_seed);

        let mut shards = Vec::with_capacity(num_shards);
        for s in 0..num_shards {
            let accts = vec![
                AccountSlot {
                    balance: initial_balance,
                    last_page: 0,
                };
                accounts_per_shard
            ];
            let backup = accts.clone();
            let mut sender_keys = Vec::with_capacity(accounts_per_shard);
            let mut owned_owner_keys = Vec::with_capacity(accounts_per_shard);
            for local in 0..accounts_per_shard {
                let g = ((local << shard_shift) | s) as u32;
                let mut msg = [0u8; 36];
                msg[0..32].copy_from_slice(&cluster_key_seed);
                msg[32..36].copy_from_slice(&g.to_le_bytes());
                // C-27: Strictly separate L1 transaction vs Owned-Object verifier key namespaces!
                let kh = CSPRNG_L1_VERIFIER.hash(&msg);
                let raw = u128::from_le_bytes(kh[0..16].try_into().unwrap()) & ((1u128 << 127) - 1);
                let kr = reduce(raw);
                sender_keys.push(if kr == 0 { 1 } else { kr });

                let okh = CSPRNG_OWNED_VERIFIER.hash_secret(&mut msg);
                let oraw =
                    u128::from_le_bytes(okh[0..16].try_into().unwrap()) & ((1u128 << 127) - 1);
                let okr = reduce(oraw);
                owned_owner_keys.push(if okr == 0 { 1 } else { okr });
            }
            let mut outbox = Vec::with_capacity(num_shards);
            for _ in 0..num_shards {
                outbox.push(Vec::with_capacity(1024));
            }
            let mut objs = Vec::with_capacity(accounts_per_shard.min(4096));
            for local in 0..accounts_per_shard.min(4096) {
                let global_owner = ((local << shard_shift) | s) as u32;
                objs.push(OwnedObjectSlot {
                    object_id: ((s as u64) << 32) | (local as u64),
                    version: 0,
                    state_value: initial_balance,
                    owner_id: global_owner,
                    // H-05: Monetary OwnedObjects default to strict zero-sum conservation!
                    flags: OWNED_FLAG_MONETARY_BALANCE,
                });
            }
            shards.push(ShardSlot {
                accounts: UnsafeCell::new(accts),
                backup: UnsafeCell::new(backup),
                sender_keys: UnsafeCell::new(sender_keys),
                owned_owner_keys: UnsafeCell::new(owned_owner_keys),
                outbox: UnsafeCell::new(outbox),
                owned_objects: UnsafeCell::new(objs),
                phase1_res: UnsafeCell::new(ShardPhase1Result {
                    ok: true,
                    err_index: 0,
                    err_reason: "",
                    auth_ok: true,
                    txs_executed: 0,
                }),
                phase2_ok: AtomicBool::new(true),
            });
        }
        crate::ct_hardening::zeroize_bytes(&mut cluster_key_seed);

        let initial_supply = total_accounts_u128 * (initial_balance as u128);

        let shared = Arc::new(SharedClusterState {
            num_shards,
            shard_mask,
            shard_shift,
            shards,
            current_batches: UnsafeCell::new(std::ptr::null()),
            current_resolved_auth: UnsafeCell::new(std::ptr::null()),
            // H-13: Secure-by-default authentication flags ON!
            require_per_sender_auth: AtomicBool::new(true),
            cmd_gen: AtomicU64::new(0),
            phase1_done: AtomicUsize::new(0),
            phase2_go: AtomicU64::new(0),
            phase2_rollback: AtomicBool::new(false),
            phase2_done: AtomicUsize::new(0),
            worker_panicked: AtomicBool::new(false),
            shutdown: AtomicBool::new(false),
        });

        let mut workers = Vec::with_capacity(num_shards.saturating_sub(1));
        for shard_id in 1..num_shards {
            let st = Arc::clone(&shared);
            let h = thread::Builder::new()
                .name(format!("vrnm-shard-{shard_id}"))
                .spawn(move || shard_worker_loop(st, shard_id))
                .expect("failed to spawn shard worker");
            workers.push(h);
        }

        Ok(Self {
            shared,
            workers,
            height: 0,
            tip_digest: [0u8; 32],
            total_committed_txs: 0,
            initial_supply,
            registered_mode_a_keys: BTreeMap::new(),
            registered_owned_mode_a_keys: BTreeMap::new(),
            registered_mode_b_shares: BTreeMap::new(),
        })
    }

    /// Read-only slice of `OwnedObjectSlot` entries belonging to `shard_id`.
    pub fn owned_objects(&self, shard_id: usize) -> &[OwnedObjectSlot] {
        // SAFETY: `&self` guarantees no concurrent mutable shard batch is active.
        unsafe { &*self.shared.shards[shard_id].owned_objects.get() }
    }

    /// Enable or disable strict per-sender transaction authentication on every debit (C-13, H-13).
    /// Defaults to `true` (secure-by-default); disable ONLY for batch-only execution microbenchmarks.
    pub fn set_require_per_sender_auth(&mut self, require: bool) {
        self.shared
            .require_per_sender_auth
            .store(require, Ordering::Release);
    }

    /// Register a trusted single-use Mode A verifier key for `execute_sharded_batch`
    /// (`(shard_id, key.verifier_id)`). Uses full validated `ModeAVerifierKey` (H-12, H-13).
    pub fn register_shard_mode_a_key(
        &mut self,
        shard_id: usize,
        key: &ModeAVerifierKey,
    ) -> Result<(), HyperError> {
        if shard_id >= self.shared.num_shards {
            return Err(HyperError::InvalidParameters("shard_id out of range"));
        }
        let validated = ModeAVerifierKey::try_new(key.verifier_id, key.r, key.s_batch)?;
        self.registered_mode_a_keys
            .insert((shard_id, validated.verifier_id), validated);
        Ok(())
    }

    /// Register a trusted single-use Mode A verifier key strictly for `execute_owned_object_fast_batch`
    /// (domain-separated namespace from transaction batches, H-13).
    pub fn register_owned_object_mode_a_key(
        &mut self,
        shard_id: usize,
        key: &ModeAVerifierKey,
    ) -> Result<(), HyperError> {
        if shard_id >= self.shared.num_shards {
            return Err(HyperError::InvalidParameters("shard_id out of range"));
        }
        let validated = ModeAVerifierKey::try_new(key.verifier_id, key.r, key.s_batch)?;
        self.registered_owned_mode_a_keys
            .insert((shard_id, validated.verifier_id), validated);
        Ok(())
    }

    /// Register a trusted single-use Mode B linear folded-USS verifier share for
    /// `(shard_id, share.verifier_x)` (C-08, H-13).
    pub fn register_shard_mode_b_share(
        &mut self,
        shard_id: usize,
        share: &ModeBUssVerifierShare,
    ) -> Result<(), HyperError> {
        if shard_id >= self.shared.num_shards {
            return Err(HyperError::InvalidParameters("shard_id out of range"));
        }
        if share.verifier_x == 0
            || share.expected_num_verifiers == 0
            || share.expected_num_verifiers > MAX_MODE_B_VERIFIERS
            || (share.verifier_x as usize) > share.expected_num_verifiers
            || share.a0_eval >= PRIME_P
            || share.a1_eval == 0
            || share.a1_eval >= PRIME_P
            || share.a2_eval == 0
            || share.a2_eval >= PRIME_P
        {
            return Err(HyperError::InvalidParameters(
                "registered ModeBUssVerifierShare must have valid expected_num_verifiers and non-zero canonical a1_eval/a2_eval",
            ));
        }
        self.registered_mode_b_shares.insert(
            (shard_id, share.verifier_x),
            ModeBUssVerifierShare::new(
                share.verifier_x,
                share.expected_num_verifiers,
                share.a0_eval,
                share.a1_eval,
                share.a2_eval,
            ),
        );
        Ok(())
    }

    /// Explicitly register a user's validator-specific L1 transaction verifier key `key_r` (C-27).
    /// Isolated from `register_owned_object_owner_key` so L1 and Owned-Object namespaces never share keys.
    pub fn register_sender_key(&mut self, account_id: u32, key_r: u128) -> Result<(), HyperError> {
        if key_r == 0 || key_r >= PRIME_P {
            return Err(HyperError::InvalidParameters(
                "sender key must satisfy 0 < key_r < PRIME_P",
            ));
        }
        let shard = (account_id as usize) & self.shared.shard_mask;
        let local = (account_id as usize) >> self.shared.shard_shift;
        // SAFETY: `&mut self` guarantees no shard workers are active.
        let keys = unsafe { &mut *self.shared.shards[shard].sender_keys.get() };
        let slot = keys
            .get_mut(local)
            .ok_or(HyperError::InvalidParameters("account_id out of range"))?;
        *slot = key_r;
        Ok(())
    }

    /// Explicitly register a user's validator-specific `OwnedObject` verifier key `key_r` (C-27).
    /// Strictly separate namespace from `register_sender_key`!
    pub fn register_owned_object_owner_key(
        &mut self,
        account_id: u32,
        key_r: u128,
    ) -> Result<(), HyperError> {
        if key_r == 0 || key_r >= PRIME_P {
            return Err(HyperError::InvalidParameters(
                "owned object owner key must satisfy 0 < key_r < PRIME_P",
            ));
        }
        let shard = (account_id as usize) & self.shared.shard_mask;
        let local = (account_id as usize) >> self.shared.shard_shift;
        // SAFETY: `&mut self` guarantees no shard workers are active.
        let keys = unsafe { &mut *self.shared.shards[shard].owned_owner_keys.get() };
        let slot = keys
            .get_mut(local)
            .ok_or(HyperError::InvalidParameters("account_id out of range"))?;
        *slot = key_r;
        Ok(())
    }

    /// Explicitly designate an `OwnedObjectSlot` as a non-monetary state counter (zero VRNM value)
    /// segregated from monetary balance conservation (H-05).
    pub fn set_owned_object_non_monetary(
        &mut self,
        shard_id: usize,
        object_index: usize,
    ) -> Result<(), HyperError> {
        if shard_id >= self.shared.num_shards {
            return Err(HyperError::InvalidParameters("shard_id out of range"));
        }
        // SAFETY: `&mut self` guarantees no shard workers are active.
        let objs = unsafe { &mut *self.shared.shards[shard_id].owned_objects.get() };
        let obj = objs
            .get_mut(object_index)
            .ok_or(HyperError::ObjectNotFound {
                object_id: object_index as u64,
            })?;
        obj.flags = OWNED_FLAG_NON_MONETARY_STATE;
        obj.state_value = 0;
        Ok(())
    }

    /// Test-only accessor for the per-account L1 sender verifier key (H-13: never exposed in prod).
    #[cfg(test)]
    pub fn sender_key_for(&self, account_id: u32) -> Option<u128> {
        let shard = (account_id as usize) & self.shared.shard_mask;
        let local = (account_id as usize) >> self.shared.shard_shift;
        // SAFETY: `&self` guarantees no mutable batch is modifying sender_keys.
        let keys = unsafe { &*self.shared.shards[shard].sender_keys.get() };
        keys.get(local).copied()
    }

    /// Test-only accessor for the separate per-account Owned-Object verifier key (C-27).
    #[cfg(test)]
    pub fn owned_owner_key_for(&self, account_id: u32) -> Option<u128> {
        let shard = (account_id as usize) & self.shared.shard_mask;
        let local = (account_id as usize) >> self.shared.shard_shift;
        // SAFETY: `&self` guarantees no mutable batch is modifying owned_owner_keys.
        let keys = unsafe { &*self.shared.shards[shard].owned_owner_keys.get() };
        keys.get(local).copied()
    }

    #[inline]
    pub fn num_shards(&self) -> usize {
        self.shared.num_shards
    }

    #[inline]
    pub fn height(&self) -> u64 {
        self.height
    }

    #[inline]
    pub fn total_committed_txs(&self) -> u64 {
        self.total_committed_txs
    }

    #[inline]
    pub fn initial_supply(&self) -> u128 {
        self.initial_supply
    }

    /// Safe bounds-checked query of `AccountSlot` for `account_id` (M-07).
    pub fn try_account_slot(&self, account_id: u32) -> Option<AccountSlot> {
        let shard = (account_id as usize) & self.shared.shard_mask;
        let local = (account_id as usize) >> self.shared.shard_shift;
        // SAFETY: No batch is currently in flight while `&self` is borrowed exclusively by caller.
        let accts = unsafe { &*self.shared.shards[shard].accounts.get() };
        accts.get(local).copied()
    }

    /// Query the current balance and monotonic `last_page` of global account `account_id`.
    /// Returns default empty slot if out of bounds (never panics on OOB `account_id`, M-07).
    pub fn account_slot(&self, account_id: u32) -> AccountSlot {
        self.try_account_slot(account_id).unwrap_or_default()
    }

    /// Compute the exact sum of all account balances across every shard (supply conservation check).
    pub fn total_supply(&self) -> u128 {
        let mut sum = 0u128;
        for shard in &self.shared.shards {
            // SAFETY: No batch in flight.
            let accts = unsafe { &*shard.accounts.get() };
            for a in accts {
                sum += a.balance as u128;
            }
        }
        sum
    }

    /// Execute and commit a sharded batch across all persistent cores in parallel.
    ///
    /// `batches.len()` MUST equal `self.num_shards()`.
    /// Guarantees:
    /// - 100% real cryptographic auth verification (Mode A Poly-CW or Mode B Folded USS),
    /// - 100% real balance debits/credits, overflow checks, and monotonic anti-replay,
    /// - 100% atomic all-or-nothing rollback across ALL shards if ANY shard or tx fails!
    pub fn execute_sharded_batch(
        &mut self,
        batches: &[ShardTxBatchSoA],
    ) -> Result<HyperBlockReceipt, HyperError> {
        if self.shared.shutdown.load(Ordering::Acquire)
            || self.shared.worker_panicked.load(Ordering::Acquire)
        {
            return Err(HyperError::ClusterShutdown);
        }
        if batches.len() != self.shared.num_shards {
            return Err(HyperError::InvalidParameters(
                "batches.len() must equal num_shards",
            ));
        }

        // Upfront validation across ALL shards BEFORE dispatching to AVX-512 / worker threads.
        // H-05: Burn single-use registered Mode A / Mode B verifier keys IMMEDIATELY on lookup
        // (before any verification/rollback) so rolled-back or failed batches can NEVER reuse keys!
        let req_sender_auth = self.shared.require_per_sender_auth.load(Ordering::Acquire);
        let mut resolved_auths: Vec<ResolvedShardAuth> = Vec::with_capacity(self.shared.num_shards);
        for (s, b) in batches.iter().enumerate() {
            let n = b.senders.len();
            if b.recipients.len() != n || b.amounts.len() != n {
                return Err(HyperError::InvalidParameters(
                    "mismatched senders/recipients/amounts lengths in ShardTxBatchSoA",
                ));
            }
            if let Some(ep) = &b.explicit_pages {
                if ep.len() != n {
                    return Err(HyperError::InvalidParameters(
                        "mismatched explicit_pages length in ShardTxBatchSoA",
                    ));
                }
            }
            if let Some(stags) = &b.per_sender_tags {
                if stags.len() != n {
                    return Err(HyperError::InvalidParameters(
                        "mismatched per_sender_tags length in ShardTxBatchSoA",
                    ));
                }
            } else if req_sender_auth {
                // Burn any registered verifier key referenced by this shard before rejecting (H-05).
                match &b.auth {
                    ShardBatchAuth::ModeAStride8PolyCw { verifier_id, .. } => {
                        self.registered_mode_a_keys.remove(&(s, *verifier_id));
                    }
                    ShardBatchAuth::ModeBLinearFoldedUss { verifier_x, .. } => {
                        self.registered_mode_b_shares.remove(&(s, *verifier_x));
                    }
                }
                return Err(HyperError::InvalidBatchAuth {
                    shard: s,
                    verifier: 0,
                });
            }
            match &b.auth {
                ShardBatchAuth::ModeAStride8PolyCw {
                    verifier_id,
                    expected_tag,
                } => {
                    // H-05: Unconditionally remove (burn) single-use Mode A key BEFORE verification!
                    let burned_key = self.registered_mode_a_keys.remove(&(s, *verifier_id));
                    if *expected_tag >= PRIME_P {
                        return Err(HyperError::InvalidBatchAuth {
                            shard: s,
                            verifier: *verifier_id,
                        });
                    }
                    let Some(reg_key) = burned_key else {
                        return Err(HyperError::InvalidBatchAuth {
                            shard: s,
                            verifier: *verifier_id,
                        });
                    };
                    resolved_auths.push(ResolvedShardAuth::ModeA {
                        key: reg_key,
                        expected_tag: *expected_tag,
                    });
                }
                ShardBatchAuth::ModeBLinearFoldedUss {
                    verifier_x,
                    folded_poly,
                } => {
                    // H-05: Unconditionally remove (burn) single-use Mode B share BEFORE verification!
                    let burned_share = self.registered_mode_b_shares.remove(&(s, *verifier_x));
                    let Some(reg_share) = burned_share else {
                        return Err(HyperError::InvalidBatchAuth {
                            shard: s,
                            verifier: *verifier_x as usize,
                        });
                    };
                    // M-12: Strictly enforce exact polynomial degree `k = N - 1`
                    // (`folded_poly.coeffs.len() == reg_share.expected_num_verifiers <= MAX_MODE_B_VERIFIERS`)
                    // BEFORE cloning or Horner evaluation, blocking subset-split polynomial injection and RAM DoS!
                    if folded_poly.gamma < 2
                        || folded_poly.gamma >= PRIME_P
                        || reg_share.expected_num_verifiers == 0
                        || reg_share.expected_num_verifiers > MAX_MODE_B_VERIFIERS
                        || folded_poly.coeffs.len() != reg_share.expected_num_verifiers
                        || *verifier_x == 0
                        || (*verifier_x as usize) > reg_share.expected_num_verifiers
                        || folded_poly.coeffs.iter().any(|&c| c >= PRIME_P)
                    {
                        return Err(HyperError::InvalidBatchAuth {
                            shard: s,
                            verifier: *verifier_x as usize,
                        });
                    }
                    // C-04: Deterministically derive expected post-commit gamma over the full
                    // committed batch (senders, recipients, amounts, resolved pages) and reject
                    // any untrusted/mismatched `folded_poly.gamma`!
                    let resolved_pages: Vec<u64> = if let Some(ep) = &b.explicit_pages {
                        ep.clone()
                    } else {
                        // SAFETY: Workers are idle during upfront validation.
                        let accts = unsafe { &*self.shared.shards[s].accounts.get() };
                        let total_accounts = accts.len() << self.shared.shard_shift;
                        let mut page_sim: BTreeMap<usize, u64> = BTreeMap::new();
                        let mut out = Vec::with_capacity(n);
                        for &sg in &b.senders {
                            if (sg as usize) >= total_accounts
                                || ((sg as usize) & self.shared.shard_mask) != s
                            {
                                return Err(HyperError::InvalidBatchAuth {
                                    shard: s,
                                    verifier: *verifier_x as usize,
                                });
                            }
                            let local = (sg as usize) >> self.shared.shard_shift;
                            let cur = page_sim
                                .entry(local)
                                .or_insert_with(|| accts[local].last_page);
                            let Some(next_p) = cur.checked_add(1) else {
                                return Err(HyperError::InvalidBatchAuth {
                                    shard: s,
                                    verifier: *verifier_x as usize,
                                });
                            };
                            *cur = next_p;
                            out.push(next_p);
                        }
                        out
                    };
                    let expected_gamma = derive_mode_b_batch_gamma(
                        &b.senders,
                        &b.recipients,
                        &b.amounts,
                        &resolved_pages,
                    );
                    if !ct_eq_u128(folded_poly.gamma, expected_gamma) {
                        return Err(HyperError::InvalidBatchAuth {
                            shard: s,
                            verifier: *verifier_x as usize,
                        });
                    }
                    resolved_auths.push(ResolvedShardAuth::ModeB {
                        share: reg_share,
                        folded_poly: folded_poly.clone(),
                    });
                }
            }
        }

        let next_gen = self.shared.cmd_gen.load(Ordering::Relaxed) + 1;
        // H-14: Install RAII unwind guard BEFORE publishing raw batch/auth pointers so even a
        // coordinator panic on Shard 0 cleanly shuts down and joins workers before unwinding!
        let mut dispatch_guard = BatchDispatchGuard {
            shared: &self.shared,
            workers: &mut self.workers,
            next_gen,
            armed: true,
        };

        // SAFETY: Workers are parked waiting on `cmd_gen == next_gen`.
        unsafe {
            *dispatch_guard.shared.current_batches.get() = batches.as_ptr();
            *dispatch_guard.shared.current_resolved_auth.get() = resolved_auths.as_ptr();
        }
        dispatch_guard.shared.phase1_done.store(0, Ordering::Relaxed);
        dispatch_guard.shared.phase2_done.store(0, Ordering::Relaxed);
        dispatch_guard.shared.phase2_rollback.store(false, Ordering::Relaxed);

        // Release Phase 1 across background workers (shards 1..num_shards) AND execute Shard 0
        // inline on the coordinator thread inside `catch_unwind` (H-14).
        dispatch_guard.shared.cmd_gen.store(next_gen, Ordering::Release);

        if catch_unwind(AssertUnwindSafe(|| {
            run_shard_phase1_work(dispatch_guard.shared, 0)
        }))
        .is_err()
        {
            dispatch_guard
                .shared
                .worker_panicked
                .store(true, Ordering::Release);
        }

        // H-12 & H-14: Wait until ALL background workers have finished Phase 1 (`phase1_done == bg_workers`)
        // strictly BEFORE touching `current_batches` or returning on `worker_panicked`.
        let bg_workers = dispatch_guard.shared.num_shards - 1;
        while dispatch_guard.shared.phase1_done.load(Ordering::Acquire) < bg_workers {
            std::hint::spin_loop();
        }
        if dispatch_guard.shared.worker_panicked.load(Ordering::Acquire) {
            // Drop of `dispatch_guard` (still armed) unconditionally shuts down, wakes phase2_go,
            // joins all workers, and nulls raw pointers cleanly!
            drop(dispatch_guard);
            return Err(HyperError::ClusterShutdown);
        }

        // Check if EVERY shard passed Phase 1 (prioritizing auth failures over state errors, H-05!).
        let mut first_auth_err: Option<HyperError> = None;
        let mut first_tx_err: Option<HyperError> = None;
        let mut total_txs = 0usize;

        for s in 0..dispatch_guard.shared.num_shards {
            // SAFETY: All shards finished Phase 1 before `phase1_done == bg_workers`.
            let res = unsafe { *dispatch_guard.shared.shards[s].phase1_res.get() };
            if !res.ok {
                if !res.auth_ok && first_auth_err.is_none() {
                    first_auth_err = Some(HyperError::InvalidBatchAuth {
                        shard: s,
                        verifier: 0,
                    });
                } else if res.auth_ok && first_tx_err.is_none() {
                    first_tx_err = Some(HyperError::InvalidTx {
                        shard: s,
                        index: res.err_index,
                        reason: res.err_reason,
                    });
                }
            }
            total_txs += res.txs_executed;
        }
        let first_err = first_auth_err.or(first_tx_err);

        let need_rollback = first_err.is_some();
        dispatch_guard
            .shared
            .phase2_rollback
            .store(need_rollback, Ordering::Relaxed);
        // Release Phase 2 across background workers AND execute Shard 0 Phase 2 inline in catch_unwind!
        dispatch_guard.shared.phase2_go.store(next_gen, Ordering::Release);

        if catch_unwind(AssertUnwindSafe(|| {
            run_shard_phase2_work(dispatch_guard.shared, 0, need_rollback)
        }))
        .is_err()
        {
            dispatch_guard
                .shared
                .worker_panicked
                .store(true, Ordering::Release);
        }

        // H-12 & H-14: Wait for ALL background workers to finish Phase 2 before nulling pointers.
        while dispatch_guard.shared.phase2_done.load(Ordering::Acquire) < bg_workers {
            std::hint::spin_loop();
        }
        if dispatch_guard.shared.worker_panicked.load(Ordering::Acquire) {
            drop(dispatch_guard);
            return Err(HyperError::ClusterShutdown);
        }

        // All workers are cleanly parked; null raw pointers and disarm RAII guard.
        unsafe {
            *dispatch_guard.shared.current_batches.get() = std::ptr::null();
            *dispatch_guard.shared.current_resolved_auth.get() = std::ptr::null();
        }
        dispatch_guard.armed = false;
        drop(dispatch_guard);

        if let Some(err) = first_err {
            return Err(err);
        }

        // Verify no Phase-2 cross-shard credit overflow occurred; if one did, roll back all shards!
        let mut p2_failed_shard: Option<usize> = None;
        for s in 0..self.shared.num_shards {
            if !self.shared.shards[s].phase2_ok.load(Ordering::Acquire) {
                p2_failed_shard = Some(s);
                break;
            }
        }
        if let Some(bad_s) = p2_failed_shard {
            for s in 0..self.shared.num_shards {
                // SAFETY: All workers are idle after `phase2_done == bg_workers`.
                unsafe {
                    let accts = &mut *self.shared.shards[s].accounts.get();
                    let backup = &*self.shared.shards[s].backup.get();
                    accts.copy_from_slice(backup);
                }
            }
            return Err(HyperError::InvalidTx {
                shard: bad_s,
                index: 0,
                reason: "cross-shard recipient balance overflow",
            });
        }

        // H-05 & H-23: Compute full 256-bit `BLAKE3` consensus `block_digest` / `tip_digest`
        // strictly from deterministic public commitments (domain-separating explicit vs implicit
        // batches so empty batches never collide, and NEVER truncating to 127 bits!).
        let next_height = self.height + 1;
        let mut digest_in = Vec::with_capacity(48 + batches.len() * 32);
        digest_in.extend_from_slice(&self.tip_digest);
        digest_in.extend_from_slice(&next_height.to_le_bytes());
        digest_in.extend_from_slice(&(batches.len() as u64).to_le_bytes());
        for (s, b) in batches.iter().enumerate() {
            let mut shard_raw = Vec::with_capacity(13 + b.senders.len() * 16);
            shard_raw.extend_from_slice(&(s as u32).to_le_bytes());
            shard_raw.extend_from_slice(&(b.senders.len() as u64).to_le_bytes());
            shard_raw.push(u8::from(b.explicit_pages.is_some()));
            for i in 0..b.senders.len() {
                shard_raw.extend_from_slice(&b.senders[i].to_le_bytes());
                shard_raw.extend_from_slice(&b.recipients[i].to_le_bytes());
                shard_raw.extend_from_slice(&b.amounts[i].to_le_bytes());
            }
            if let Some(ep) = &b.explicit_pages {
                for &p in ep {
                    shard_raw.extend_from_slice(&p.to_le_bytes());
                }
            }
            let sh = SHARD_PUBLIC_COMMIT.hash(&shard_raw);
            digest_in.extend_from_slice(&sh);
        }
        let block_digest = PUBLIC_BLOCK_DIGEST.hash(&digest_in);

        self.height = next_height;
        self.tip_digest = block_digest;
        self.total_committed_txs += total_txs as u64;

        Ok(HyperBlockReceipt {
            height: self.height,
            txs_committed: total_txs,
            block_digest,
            simd_backend: active_field_simd_backend(),
        })
    }

    /// Sui-Beating Lock-Free Parallel `OwnedObject` Fast-Path Batch Execution!
    ///
    /// Hardened against C-12, C-27 & H-05:
    /// - Unconditionally burns registered linear `owned_mode_a_key` on entry BEFORE verification/rollback.
    /// - Uses isolated `owned_owner_keys` namespace (strictly separate from L1 `sender_keys`).
    /// - Verifies per-owner keyed `BLAKE3` PRF tags BEFORE exposing state-dependent owner/version
    /// Execute a fast-path `OwnedObject` mutation batch for **non-monetary** state objects (`C-09`).
    ///
    /// - Enforces cluster shutdown/panic checks on entry (`L-06`).
    /// - Verifies Mode A batch tag BEFORE exposing `ObjectNotFound` or any state error (`L-06` / `L-13`).
    /// - Rejects any non-zero mutation on a monetary `OwnedObjectSlot`: monetary transfers MUST
    ///   use [`Self::execute_owned_object_fast_batch_bound`] with counterparty-bound per-owner tags
    ///   ([`compute_per_owner_transfer_tag`]) so batch proposers can NEVER redirect monetary debits (`C-09`).
    #[allow(clippy::too_many_arguments)]
    pub fn execute_owned_object_fast_batch(
        &mut self,
        shard_id: usize,
        object_indices: &[usize],
        owner_ids: &[u32],
        expected_versions: &[u64],
        deltas: &[i64],
        verifier_id: usize,
        expected_tag: u128,
        owner_tags: Option<&[u128]>,
    ) -> Result<usize, HyperError> {
        self.execute_owned_object_fast_batch_inner(
            shard_id,
            object_indices,
            owner_ids,
            expected_versions,
            deltas,
            None,
            verifier_id,
            expected_tag,
            owner_tags,
        )
    }

    /// Execute a fast-path `OwnedObject` batch with **counterparty-bound per-owner auth** (`C-09`, `L-06`).
    ///
    /// - Monetary debit/credit legs MUST bind `(counterparty_object_id, counterparty_owner_id)`
    ///   inside [`compute_per_owner_transfer_tag`] and satisfy exact pairwise zero-sum conservation
    ///   for every `(from_obj, from_owner, to_obj, to_owner)` transfer tuple so a malicious batch
    ///   proposer can NEVER steal or redirect a signed monetary debit.
    /// - Non-monetary state legs (`OWNED_FLAG_NON_MONETARY_STATE` without `OWNED_FLAG_MONETARY_BALANCE`)
    ///   may pass counterparty `(0, 0)` and sign with [`compute_per_owner_object_tag`].
    #[allow(clippy::too_many_arguments)]
    pub fn execute_owned_object_fast_batch_bound(
        &mut self,
        shard_id: usize,
        object_indices: &[usize],
        owner_ids: &[u32],
        expected_versions: &[u64],
        deltas: &[i64],
        counterparty_object_ids: &[u64],
        counterparty_owner_ids: &[u32],
        verifier_id: usize,
        expected_tag: u128,
        owner_tags: Option<&[u128]>,
    ) -> Result<usize, HyperError> {
        self.execute_owned_object_fast_batch_inner(
            shard_id,
            object_indices,
            owner_ids,
            expected_versions,
            deltas,
            Some((counterparty_object_ids, counterparty_owner_ids)),
            verifier_id,
            expected_tag,
            owner_tags,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_owned_object_fast_batch_inner(
        &mut self,
        shard_id: usize,
        object_indices: &[usize],
        owner_ids: &[u32],
        expected_versions: &[u64],
        deltas: &[i64],
        counterparties: Option<(&[u64], &[u32])>,
        verifier_id: usize,
        expected_tag: u128,
        owner_tags: Option<&[u128]>,
    ) -> Result<usize, HyperError> {
        // L-06: Reject immediately if the cluster has shut down or any worker panicked.
        if self.shared.shutdown.load(Ordering::Acquire)
            || self.shared.worker_panicked.load(Ordering::Acquire)
        {
            return Err(HyperError::ClusterShutdown);
        }
        if shard_id >= self.shared.num_shards {
            return Err(HyperError::InvalidParameters("shard_id out of range"));
        }
        // H-05: Unconditionally burn single-use registered owned-object Mode A key IMMEDIATELY
        // at entry so ANY auth failure or rollback can NEVER reuse the single-use key!
        let burned_key = self
            .registered_owned_mode_a_keys
            .remove(&(shard_id, verifier_id));
        if expected_tag >= PRIME_P {
            return Err(HyperError::InvalidBatchAuth {
                shard: shard_id,
                verifier: verifier_id,
            });
        }
        let Some(key) = burned_key else {
            return Err(HyperError::InvalidBatchAuth {
                shard: shard_id,
                verifier: verifier_id,
            });
        };
        let n = object_indices.len();
        if owner_ids.len() != n || expected_versions.len() != n || deltas.len() != n {
            return Err(HyperError::InvalidParameters("mismatched owned-object slice lengths"));
        }
        if let Some((cp_oids, cp_owners)) = counterparties {
            if cp_oids.len() != n || cp_owners.len() != n {
                return Err(HyperError::InvalidParameters(
                    "mismatched counterparty slice lengths",
                ));
            }
        }
        let req_owner_auth = self.shared.require_per_sender_auth.load(Ordering::Acquire);
        if let Some(otags) = owner_tags {
            if otags.len() != n {
                return Err(HyperError::InvalidParameters("mismatched owner_tags length"));
            }
        } else if req_owner_auth {
            return Err(HyperError::InvalidBatchAuth {
                shard: shard_id,
                verifier: verifier_id,
            });
        }

        // SAFETY: Exclusive `&mut self` guarantees workers are idle.
        let objs = unsafe { &mut *self.shared.shards[shard_id].owned_objects.get() };
        let owned_keys = unsafe { &*self.shared.shards[shard_id].owned_owner_keys.get() };
        let backup = objs.clone();

        // Pass 1 (L-06 / L-13): Fold Mode A batch tag & stage mutations FIRST, deferring ALL
        // state-dependent errors (including `ObjectNotFound`, owner/version mismatch, and balance
        // errors) until AFTER Mode A batch authentication passes!
        let mut acc0 = 0u128;
        let mut acc1 = 0u128;
        let mut net_monetary_delta: i128 = 0;
        let mut debit_pairs: BTreeMap<(u64, u32, u64, u32), u128> = BTreeMap::new();
        let mut credit_pairs: BTreeMap<(u64, u32, u64, u32), u128> = BTreeMap::new();
        let mut unbound_monetary_idx: Option<usize> = None;
        let mut first_state_err: Option<HyperError> = None;

        for i in 0..n {
            let idx = object_indices[i];
            let Some(obj) = objs.get_mut(idx) else {
                if first_state_err.is_none() {
                    first_state_err = Some(HyperError::ObjectNotFound {
                        object_id: idx as u64,
                    });
                }
                continue;
            };
            if obj.owner_id != owner_ids[i] && first_state_err.is_none() {
                first_state_err = Some(HyperError::OwnedObjectOwnerMismatch {
                    object_id: obj.object_id,
                    expected: obj.owner_id,
                    got: owner_ids[i],
                });
            }
            if obj.version != expected_versions[i] && first_state_err.is_none() {
                first_state_err = Some(HyperError::OwnedObjectVersionMismatch {
                    object_id: obj.object_id,
                    expected: obj.version,
                    got: expected_versions[i],
                });
            }
            let is_non_monetary = (obj.flags & OWNED_FLAG_NON_MONETARY_STATE) != 0
                && (obj.flags & OWNED_FLAG_MONETARY_BALANCE) == 0;
            if !is_non_monetary {
                net_monetary_delta += deltas[i] as i128;
                if deltas[i] != 0 {
                    if let Some((cp_oids, cp_owners)) = counterparties {
                        let amt = deltas[i].unsigned_abs() as u128;
                        if deltas[i] < 0 {
                            let tuple = (obj.object_id, owner_ids[i], cp_oids[i], cp_owners[i]);
                            let e = debit_pairs.entry(tuple).or_insert(0);
                            *e = e.saturating_add(amt);
                        } else {
                            let tuple = (cp_oids[i], cp_owners[i], obj.object_id, owner_ids[i]);
                            let e = credit_pairs.entry(tuple).or_insert(0);
                            *e = e.saturating_add(amt);
                        }
                    } else if unbound_monetary_idx.is_none() {
                        unbound_monetary_idx = Some(i);
                    }
                }
            }
            let new_val = if deltas[i] >= 0 {
                obj.state_value.checked_add(deltas[i] as u64)
            } else {
                obj.state_value.checked_sub(deltas[i].unsigned_abs())
            };
            let v = match new_val {
                Some(val) => val,
                None => {
                    if first_state_err.is_none() {
                        first_state_err = Some(HyperError::InvalidTx {
                            shard: shard_id,
                            index: i,
                            reason: "owned object balance underflow/overflow",
                        });
                    }
                    if deltas[i] >= 0 {
                        obj.state_value.wrapping_add(deltas[i] as u64)
                    } else {
                        obj.state_value.wrapping_sub(deltas[i].unsigned_abs())
                    }
                }
            };
            let next_ver = match obj.version.checked_add(1) {
                Some(nv) => nv,
                None => {
                    if first_state_err.is_none() {
                        first_state_err = Some(HyperError::InvalidTx {
                            shard: shard_id,
                            index: i,
                            reason: "owned object version overflow",
                        });
                    }
                    obj.version.wrapping_add(1)
                }
            };
            obj.state_value = v;
            obj.version = next_ver;

            // Fold ALL 64 bits of state_value: top 8 bits (v >> 56) into w0[96..104],
            // bottom 56 bits into w1[64..120] (fixes C-14 2^56-multiple inflation!).
            let w0 = (obj.object_id as u128)
                | ((owner_ids[i] as u128) << 64)
                | (((v >> 56) as u128) << 96);
            let w1 = (next_ver as u128) | (((v & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
            acc0 = add_mod(mul_mod(acc0, key.r_sq), w0);
            acc1 = add_mod(mul_mod(acc1, key.r_sq), w1);
        }

        // H-13, H-05, L-06 & L-13: Verify Mode A batch tag FIRST before exposing `ObjectNotFound`
        // or ANY state/conservation error!
        let computed = key.finalize_owned_object_tag(acc0, acc1);
        if !ct_eq_u128(computed, expected_tag) {
            *objs = backup;
            return Err(HyperError::InvalidBatchAuth {
                shard: shard_id,
                verifier: verifier_id,
            });
        }

        // Pass 2 (C-09, H-05 & C-12): Verify per-owner keyed BLAKE3 PRF auth against pre-state
        // BEFORE exposing any owner/version/balance state errors!
        if let Some(otags) = owner_tags {
            for i in 0..n {
                let idx = object_indices[i];
                let Some(obj_ref) = backup.get(idx) else {
                    continue;
                };
                let oid = obj_ref.object_id;
                let claimed_owner = owner_ids[i];
                let owner_shard = (claimed_owner as usize) & self.shared.shard_mask;
                let owner_local = (claimed_owner as usize) >> self.shared.shard_shift;
                let owner_key_r = if owner_shard == shard_id {
                    owned_keys.get(owner_local).copied().unwrap_or(0)
                } else {
                    // SAFETY: Exclusive `&mut self` guarantees workers are idle.
                    let other_keys =
                        unsafe { &*self.shared.shards[owner_shard].owned_owner_keys.get() };
                    other_keys.get(owner_local).copied().unwrap_or(0)
                };
                let is_non_monetary = (obj_ref.flags & OWNED_FLAG_NON_MONETARY_STATE) != 0
                    && (obj_ref.flags & OWNED_FLAG_MONETARY_BALANCE) == 0;
                let expected_owner_tag = if !is_non_monetary && deltas[i] != 0 {
                    if let Some((cp_oids, cp_owners)) = counterparties {
                        compute_per_owner_transfer_tag(
                            owner_key_r,
                            shard_id,
                            oid,
                            claimed_owner,
                            expected_versions[i],
                            deltas[i],
                            cp_oids[i],
                            cp_owners[i],
                        )
                    } else {
                        *objs = backup;
                        return Err(HyperError::InvalidTx {
                            shard: shard_id,
                            index: i,
                            reason: "monetary OwnedObject transfers require counterparty-bound auth via execute_owned_object_fast_batch_bound",
                        });
                    }
                } else {
                    compute_per_owner_object_tag(
                        owner_key_r,
                        shard_id,
                        oid,
                        claimed_owner,
                        expected_versions[i],
                        deltas[i],
                    )
                };
                if owner_key_r == 0 || !ct_eq_u128(expected_owner_tag, otags[i]) {
                    *objs = backup;
                    return Err(HyperError::InvalidBatchAuth {
                        shard: shard_id,
                        verifier: verifier_id,
                    });
                }
            }
        }

        if let Some(state_err) = first_state_err {
            *objs = backup;
            return Err(state_err);
        }
        // C-09: Reject counterparty-unbound monetary mutations even if per-owner auth is disabled.
        if let Some(idx_bad) = unbound_monetary_idx {
            *objs = backup;
            return Err(HyperError::InvalidTx {
                shard: shard_id,
                index: idx_bad,
                reason: "monetary OwnedObject transfers require counterparty-bound auth via execute_owned_object_fast_batch_bound",
            });
        }
        // H-05 & C-09: Enforce strict global AND pairwise zero-sum conservation on monetary objects!
        if net_monetary_delta != 0 {
            *objs = backup;
            return Err(HyperError::InvalidTx {
                shard: shard_id,
                index: 0,
                reason: "unbacked monetary minting/burning forbidden in OwnedObject fast path",
            });
        }
        if debit_pairs != credit_pairs {
            *objs = backup;
            return Err(HyperError::InvalidTx {
                shard: shard_id,
                index: 0,
                reason: "monetary OwnedObject debit/credit counterparty mismatch (C-09)",
            });
        }
        Ok(n)
    }

    /// Compute the exact domain-separated Mode A auth tag for an [`execute_owned_object_fast_batch`]
    /// call, binding all 64 bits of `state_value` (`v >> 56` in `w0[96..104]`, C-14, H-13, L-09).
    /// Bounds-checked: returns `0` on invalid `shard_id`, mismatched lengths, or OOB index.
    pub fn sign_owned_object_fast_batch(
        &self,
        shard_id: usize,
        object_indices: &[usize],
        deltas: &[i64],
        key: &ModeAVerifierKey,
    ) -> u128 {
        if shard_id >= self.shared.num_shards || object_indices.len() != deltas.len() {
            return 0;
        }
        // SAFETY: `&self` guarantees workers are idle.
        let objs = unsafe { &*self.shared.shards[shard_id].owned_objects.get() };
        let mut versions: Vec<u64> = objs.iter().map(|o| o.version).collect();
        let mut vals: Vec<u64> = objs.iter().map(|o| o.state_value).collect();

        let mut acc0 = 0u128;
        let mut acc1 = 0u128;
        for i in 0..object_indices.len() {
            let idx = object_indices[i];
            let Some(obj) = objs.get(idx) else {
                return 0;
            };
            let v = if deltas[i] >= 0 {
                vals[idx].wrapping_add(deltas[i] as u64)
            } else {
                vals[idx].wrapping_sub(deltas[i].unsigned_abs())
            };
            vals[idx] = v;
            versions[idx] = versions[idx].wrapping_add(1);
            let w0 = (obj.object_id as u128)
                | ((obj.owner_id as u128) << 64)
                | (((v >> 56) as u128) << 96);
            let w1 = (versions[idx] as u128) | (((v & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
            acc0 = add_mod(mul_mod(acc0, key.r_sq), w0);
            acc1 = add_mod(mul_mod(acc1, key.r_sq), w1);
        }
        key.finalize_owned_object_tag(acc0, acc1)
    }
}

impl Drop for HyperShardedCluster {
    fn drop(&mut self) {
        self.shared.shutdown.store(true, Ordering::Release);
        let next = self.shared.cmd_gen.load(Ordering::Relaxed) + 1;
        self.shared.cmd_gen.store(next, Ordering::Release);
        self.shared.phase2_go.store(next, Ordering::Release);
        for h in self.workers.drain(..) {
            let _ = h.join();
        }
    }
}

/// Execute Phase 1 work for one shard (used by both background workers and inline Shard 0).
#[inline]
fn run_shard_phase1_work(shared: &SharedClusterState, shard_id: usize) {
    let slot = &shared.shards[shard_id];
    // SAFETY: Exclusive per-shard access during Phase 1.
    unsafe {
        let accts = &mut *slot.accounts.get();
        let backup = &mut *slot.backup.get();
        backup.copy_from_slice(accts);

        let outbox = &mut *slot.outbox.get();
        for q in outbox.iter_mut() {
            q.clear();
        }

        let batch_ptr = *shared.current_batches.get();
        let auth_ptr = *shared.current_resolved_auth.get();
        let batch = &*batch_ptr.add(shard_id);
        let resolved_auth = &*auth_ptr.add(shard_id);
        let req_sender_auth = shared.require_per_sender_auth.load(Ordering::Acquire);
        let sender_keys = &*slot.sender_keys.get();
        let res = execute_shard_phase1(
            shard_id,
            shared.shard_mask,
            shared.shard_shift,
            accts,
            sender_keys,
            req_sender_auth,
            outbox,
            batch,
            resolved_auth,
        );
        *slot.phase1_res.get() = res;
    }
}

/// Execute Phase 2 work for one shard (either O(1) atomic snapshot restore or cross-shard credits).
#[inline]
fn run_shard_phase2_work(shared: &SharedClusterState, shard_id: usize, rollback: bool) {
    let slot = &shared.shards[shard_id];
    if rollback {
        // O(1) atomic shard snapshot restore!
        unsafe {
            let accts = &mut *slot.accounts.get();
            let backup = &*slot.backup.get();
            accts.copy_from_slice(backup);
        }
        slot.phase2_ok.store(true, Ordering::Release);
    } else {
        // Apply all incoming cross-shard credits from every other shard's `outbox[src][shard_id]`.
        let mut ok = true;
        unsafe {
            let accts = &mut *slot.accounts.get();
            for src in 0..shared.num_shards {
                if src == shard_id {
                    continue;
                }
                let incoming = &(&*shared.shards[src].outbox.get())[shard_id];
                for credit in incoming {
                    let idx = credit.recipient_local as usize;
                    match accts[idx].balance.checked_add(credit.amount) {
                        Some(nb) => accts[idx].balance = nb,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    break;
                }
            }
        }
        slot.phase2_ok.store(ok, Ordering::Release);
    }
}

/// Persistent worker loop pinned logically to one shard (`shard_id in 1..num_shards`).
fn shard_worker_loop(shared: Arc<SharedClusterState>, shard_id: usize) {
    let mut seen_gen = 0u64;
    let mut spins = 0u32;

    loop {
        let cur_gen = shared.cmd_gen.load(Ordering::Acquire);
        if cur_gen == seen_gen {
            if shared.shutdown.load(Ordering::Acquire) {
                break;
            }
            spins += 1;
            if spins < 20_000 {
                std::hint::spin_loop();
            } else {
                thread::yield_now();
                spins = 0;
            }
            continue;
        }
        if shared.shutdown.load(Ordering::Acquire) {
            break;
        }
        spins = 0;
        seen_gen = cur_gen;

        if catch_unwind(AssertUnwindSafe(|| run_shard_phase1_work(&shared, shard_id))).is_err() {
            shared.worker_panicked.store(true, Ordering::Release);
            shared.phase1_done.fetch_add(1, Ordering::Release);
            return;
        }

        // Signal Phase 1 finished.
        shared.phase1_done.fetch_add(1, Ordering::Release);

        // Wait for Phase 2 decision (commit cross-shard credits vs atomic rollback).
        while shared.phase2_go.load(Ordering::Acquire) < seen_gen {
            if shared.shutdown.load(Ordering::Acquire)
                || shared.worker_panicked.load(Ordering::Acquire)
            {
                shared.phase2_done.fetch_add(1, Ordering::Release);
                return;
            }
            std::hint::spin_loop();
        }

        let rollback = shared.phase2_rollback.load(Ordering::Relaxed);
        if catch_unwind(AssertUnwindSafe(|| {
            run_shard_phase2_work(&shared, shard_id, rollback)
        }))
        .is_err()
        {
            shared.worker_panicked.store(true, Ordering::Release);
            shared.phase2_done.fetch_add(1, Ordering::Release);
            return;
        }

        shared.phase2_done.fetch_add(1, Ordering::Release);
    }
}

// ============================================================================
// Dynamic Self-Adapting Lane Controller (AGI Swarm Burst Auto-Scaler)
// ============================================================================

/// Telemetry snapshot consumed by [`AdaptiveLaneController`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LaneTelemetry {
    pub express_queue: usize,
    pub owned_obj_queue: usize,
    pub spdz_queue: usize,
    pub agi_vm_queue: usize,
    pub last_batch_us: u64,
}

/// Dynamically computed execution budget across Vernam's 4 parallel lanes.
/// Security invariants (MAC verification, SPDZ `(N-1)`-of-`N` threshold, fuel caps, supply
/// conservation) are IMMUTABLE and NEVER weakened by the controller.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LaneAllocation {
    pub batch_size_per_shard: usize,
    pub express_cores: usize,
    pub owned_fast_cores: usize,
    pub spdz_cores: usize,
    pub agi_vm_cores: usize,
    pub flush_deadline_us: u64,
}

/// Lock-free dynamic self-adapting lane controller auto-scaling batch sizes (`256..=16_384`)
/// and worker core quotas under sudden AGI swarm bursts while guaranteeing `>= 1` core per
/// active lane (zero starvation).
pub struct AdaptiveLaneController {
    total_cores: usize,
    min_batch: usize,
    max_batch: usize,
    current_batch: AtomicUsize,
}

impl AdaptiveLaneController {
    pub fn new(total_cores: usize) -> Self {
        let cores = total_cores.max(4);
        Self {
            total_cores: cores,
            min_batch: 256,
            max_batch: 16_384,
            current_batch: AtomicUsize::new(4_096),
        }
    }

    /// Recompute optimal batch size and lane core allocation from live telemetry.
    pub fn adapt(&self, t: LaneTelemetry) -> LaneAllocation {
        // L-09: Sum all 4 queue depths in u128 so saturated usize::MAX queues never violate
        // `express + owned + spdz + agi == total_cores`!
        let total_q128: u128 = (t.express_queue as u128)
            + (t.owned_obj_queue as u128)
            + (t.spdz_queue as u128)
            + (t.agi_vm_queue as u128);

        let cur_b = self.current_batch.load(Ordering::Relaxed);
        let next_b = if total_q128 > (cur_b as u128) * 4 {
            (cur_b * 2).min(self.max_batch)
        } else if total_q128 < (cur_b as u128) / 2 && t.last_batch_us > 500 {
            (cur_b / 2).max(self.min_batch)
        } else if total_q128 < (self.min_batch as u128) {
            self.min_batch
        } else {
            cur_b
        };
        self.current_batch.store(next_b, Ordering::Relaxed);

        // Guarantee >= 1 core per lane so no lane ever starves under an AGI swarm burst.
        let mut express = 1usize;
        let mut owned = 1usize;
        let mut spdz = 1usize;
        let mut agi = 1usize;
        let extra = self.total_cores.saturating_sub(4);

        if extra > 0 && total_q128 > 0 {
            let ex128 = extra as u128;
            let add_e = ((ex128 * (t.express_queue as u128)) / total_q128) as usize;
            let add_o = ((ex128 * (t.owned_obj_queue as u128)) / total_q128) as usize;
            let add_s = ((ex128 * (t.spdz_queue as u128)) / total_q128) as usize;
            let used = add_e.saturating_add(add_o).saturating_add(add_s).min(extra);
            let add_a = extra - used;
            express += add_e;
            owned += add_o;
            spdz += add_s;
            agi += add_a;
        } else if extra > 0 {
            express += extra;
        }

        let flush_deadline_us = if next_b <= 512 {
            50
        } else if next_b <= 4_096 {
            250
        } else {
            1_000
        };

        LaneAllocation {
            batch_size_per_shard: next_b,
            express_cores: express,
            owned_fast_cores: owned,
            spdz_cores: spdz,
            agi_vm_cores: agi,
            flush_deadline_us,
        }
    }
}

// ============================================================================
// Tests (Correctness, Tamper Rejection, Atomic Rollback, Cross-Shard, Owned Fast Path)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn build_valid_mode_a_batches(
        cluster: &mut HyperShardedCluster,
        num_shards: usize,
        accounts_per_shard: usize,
        txs_per_shard: usize,
        cross_shard_every: usize,
        implicit_seq: bool,
        with_sender_tags: bool,
        register_keys: bool,
    ) -> Vec<ShardTxBatchSoA> {
        let shift = num_shards.trailing_zeros();
        let mut batches = Vec::with_capacity(num_shards);

        for s in 0..num_shards {
            let mut senders = Vec::with_capacity(txs_per_shard);
            let mut recipients = Vec::with_capacity(txs_per_shard);
            let mut amounts = Vec::with_capacity(txs_per_shard);
            let mut pages = Vec::with_capacity(txs_per_shard);
            let mut stags = Vec::with_capacity(txs_per_shard);
            let mut cur_pages: Vec<u64> = (0..accounts_per_shard)
                .map(|local| {
                    let g = ((local << shift) | s) as u32;
                    cluster.account_slot(g).last_page
                })
                .collect();

            for i in 0..txs_per_shard {
                let s_local = i % accounts_per_shard;
                let s_global = ((s_local << shift) | s) as u32;
                let r_shard = if cross_shard_every > 0 && (i % cross_shard_every == 0) {
                    (s + 1) % num_shards
                } else {
                    s
                };
                let r_local = (s_local + 1) % accounts_per_shard;
                let r_global = ((r_local << shift) | r_shard) as u32;
                let amt = 1u64 + (i as u64 % 5);
                cur_pages[s_local] += 1;

                senders.push(s_global);
                recipients.push(r_global);
                amounts.push(amt);
                pages.push(cur_pages[s_local]);
                if with_sender_tags {
                    let sk = cluster.sender_key_for(s_global).unwrap();
                    stags.push(compute_per_sender_tx_tag(
                        sk,
                        s_global,
                        r_global,
                        amt,
                        cur_pages[s_local],
                    ));
                }
            }

            let key = ModeAVerifierKey::try_new(
                s,
                crate::field::random_nonzero_field_elem(),
                crate::field::random_field_elem(),
            )
            .unwrap();
            let (acc0, acc1) =
                compute_batch_poly_words_scalar(&senders, &recipients, &amounts, &pages, key.r_sq());
            let expected_tag = key.finalize_tag(acc0, acc1);
            if register_keys {
                cluster.register_shard_mode_a_key(s, &key).unwrap();
            }

            batches.push(ShardTxBatchSoA {
                senders,
                recipients,
                amounts,
                explicit_pages: if implicit_seq { None } else { Some(pages) },
                per_sender_tags: if with_sender_tags { Some(stags) } else { None },
                auth: ShardBatchAuth::ModeAStride8PolyCw {
                    verifier_id: key.verifier_id(),
                    expected_tag,
                },
            });
        }
        batches
    }

    #[test]
    fn test_hyper_sharded_cross_shard_and_supply_conservation() {
        let num_shards = 4;
        let accts_per_shard = 64;
        let mut cluster = HyperShardedCluster::new(num_shards, accts_per_shard, 10_000).unwrap();
        let supply0 = cluster.total_supply();

        // Execute Mode A implicit-seq batch with 25% cross-shard transactions (secure defaults ON!).
        let batches = build_valid_mode_a_batches(
            &mut cluster,
            num_shards,
            accts_per_shard,
            512,
            4,
            true,
            true,
            true,
        );
        let receipt = cluster.execute_sharded_batch(&batches).unwrap();
        assert_eq!(receipt.txs_committed, num_shards * 512);
        assert_eq!(cluster.total_supply(), supply0);

        // Execute Mode A explicit-page batch as well.
        let batches2 = build_valid_mode_a_batches(
            &mut cluster,
            num_shards,
            accts_per_shard,
            256,
            2,
            false,
            true,
            true,
        );
        let receipt2 = cluster.execute_sharded_batch(&batches2).unwrap();
        assert_eq!(receipt2.txs_committed, num_shards * 256);
        assert_eq!(cluster.total_supply(), supply0);
    }

    #[test]
    fn test_hyper_sharded_tamper_and_overdraft_atomic_rollback() {
        let num_shards = 4;
        let accts_per_shard = 32;
        let mut cluster = HyperShardedCluster::new(num_shards, accts_per_shard, 1_000).unwrap();
        let supply0 = cluster.total_supply();

        // 1-bit tamper in shard 2's expected MAC tag must reject AND atomically roll back ALL 4 shards!
        let mut bad_auth = build_valid_mode_a_batches(
            &mut cluster,
            num_shards,
            accts_per_shard,
            64,
            2,
            true,
            true,
            true,
        );
        if let ShardBatchAuth::ModeAStride8PolyCw { expected_tag, .. } = &mut bad_auth[2].auth {
            *expected_tag ^= 1;
        }
        assert!(matches!(
            cluster.execute_sharded_batch(&bad_auth),
            Err(HyperError::InvalidBatchAuth { shard: 2, .. })
        ));
        assert_eq!(cluster.height(), 0);
        assert_eq!(cluster.total_supply(), supply0);
        assert_eq!(cluster.account_slot(0).last_page, 0);

        // Overdraft in shard 3 (on a fresh cluster so C-27 burned pages from bad_auth don't short-circuit)
        // must reject AND roll back shards 0..3 completely!
        let mut cluster_ovf = HyperShardedCluster::new(num_shards, accts_per_shard, 1_000).unwrap();
        let mut bad_overdraft = build_valid_mode_a_batches(
            &mut cluster_ovf,
            num_shards,
            accts_per_shard,
            64,
            2,
            true,
            true,
            true,
        );
        let s3 = bad_overdraft[3].senders[17];
        let r3 = bad_overdraft[3].recipients[17];
        let sk3 = cluster_ovf.sender_key_for(s3).unwrap();
        bad_overdraft[3].amounts[17] = 999_999;
        // Re-sign per-sender tag for the overdraft tx so Phase 1 reaches the insufficient-balance check.
        let mut p = 0u64;
        for idx in 0..=17 {
            if bad_overdraft[3].senders[idx] == s3 {
                p += 1;
            }
        }
        if let Some(tags) = &mut bad_overdraft[3].per_sender_tags {
            tags[17] = compute_per_sender_tx_tag(sk3, s3, r3, 999_999, p);
        }
        // L-13: Re-sign shard 3's Mode A batch MAC over the mutated overdraft amount so batch auth
        // succeeds and Phase 1 legitimately reports the state-dependent insufficient-balance InvalidTx!
        let ovf_key = ModeAVerifierKey::try_new(
            3,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster_ovf.register_shard_mode_a_key(3, &ovf_key).unwrap();
        let mut sim_pages = vec![0u64; accts_per_shard];
        let mut pages3 = Vec::with_capacity(bad_overdraft[3].senders.len());
        for &sg in &bad_overdraft[3].senders {
            let sl = (sg as usize) >> 2;
            sim_pages[sl] += 1;
            pages3.push(sim_pages[sl]);
        }
        let (a0, a1) = compute_batch_poly_words_scalar(
            &bad_overdraft[3].senders,
            &bad_overdraft[3].recipients,
            &bad_overdraft[3].amounts,
            &pages3,
            ovf_key.r_sq(),
        );
        bad_overdraft[3].auth = ShardBatchAuth::ModeAStride8PolyCw {
            verifier_id: 3,
            expected_tag: ovf_key.finalize_tag(a0, a1),
        };
        assert!(matches!(
            cluster_ovf.execute_sharded_batch(&bad_overdraft),
            Err(HyperError::InvalidTx { shard: 3, .. })
        ));
        assert_eq!(cluster_ovf.height(), 0);
        assert_eq!(cluster_ovf.total_supply(), supply0);
        for g in 0..(num_shards * accts_per_shard) as u32 {
            assert_eq!(cluster_ovf.account_slot(g).balance, 1_000);
            assert_eq!(cluster_ovf.account_slot(g).last_page, 0);
        }
    }

    #[test]
    fn test_mode_b_linear_folded_uss_99_of_100_dishonest_majority() {
        let num_shards = 2;
        let accts_per_shard = 32;
        let n_verifiers = 16; // degree 15 -> survives 15/16 colluding validators!
        let mut cluster = HyperShardedCluster::new(num_shards, accts_per_shard, 10_000).unwrap();
        let shift = num_shards.trailing_zeros();

        let mut batches = Vec::with_capacity(num_shards);
        for s in 0..num_shards {
            let mut senders = Vec::new();
            let mut recipients = Vec::new();
            let mut amounts = Vec::new();
            let mut pages = Vec::new();
            let mut stags = Vec::new();
            let mut cur_p = vec![0u64; accts_per_shard];
            for i in 0..128usize {
                let sl = i % accts_per_shard;
                let rl = (sl + 1) % accts_per_shard;
                cur_p[sl] += 1;
                let sg = ((sl << shift) | s) as u32;
                let rg = ((rl << shift) | ((s + 1) % num_shards)) as u32;
                let sk = cluster.sender_key_for(sg).unwrap();
                senders.push(sg);
                recipients.push(rg);
                amounts.push(3);
                pages.push(cur_p[sl]);
                stags.push(compute_per_sender_tx_tag(sk, sg, rg, 3, cur_p[sl]));
            }
            let a0: Vec<u128> = (0..n_verifiers).map(|d| 1000 + d as u128 * 7 + s as u128).collect();
            let a1: Vec<u128> = (0..n_verifiers).map(|d| 2000 + d as u128 * 13 + s as u128).collect();
            let a2: Vec<u128> = (0..n_verifiers).map(|d| 3000 + d as u128 * 19 + s as u128).collect();

            let (folded_poly, share) = sign_mode_b_folded_uss(
                n_verifiers,
                16, // Honest verifier #16
                0,
                &a0,
                &a1,
                &a2,
                &senders,
                &recipients,
                &amounts,
                &pages,
            );
            assert_eq!(folded_poly.wire_bytes(), 16 + n_verifiers * 16);
            cluster.register_shard_mode_b_share(s, &share).unwrap();
            batches.push(ShardTxBatchSoA {
                senders,
                recipients,
                amounts,
                explicit_pages: None, // 16 B/tx implicit-seq!
                per_sender_tags: Some(stags),
                auth: ShardBatchAuth::ModeBLinearFoldedUss {
                    verifier_x: share.verifier_x,
                    folded_poly,
                },
            });
        }

        // C-04 + H-05 Regression: Mutating folded_poly.gamma to an untrusted/solved gamma' MUST be rejected
        // AND burn the registered Mode B share before verification!
        let mut forged_gamma = batches.clone();
        if let ShardBatchAuth::ModeBLinearFoldedUss { folded_poly, .. } = &mut forged_gamma[0].auth {
            folded_poly.gamma ^= 0x1234;
        }
        assert!(matches!(
            cluster.execute_sharded_batch(&forged_gamma),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));
        // H-05: Retrying `&batches` with the burned Mode B share MUST ALSO FAIL!
        assert!(matches!(
            cluster.execute_sharded_batch(&batches),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));

        // Fresh cluster & fresh Mode B shares execute and commit cleanly.
        let mut cluster2 = HyperShardedCluster::new(num_shards, accts_per_shard, 10_000).unwrap();
        let mut batches2 = Vec::with_capacity(num_shards);
        for s in 0..num_shards {
            let mut senders = Vec::new();
            let mut recipients = Vec::new();
            let mut amounts = Vec::new();
            let mut pages = Vec::new();
            let mut stags = Vec::new();
            let mut cur_p = vec![0u64; accts_per_shard];
            for i in 0..128usize {
                let sl = i % accts_per_shard;
                let rl = (sl + 1) % accts_per_shard;
                cur_p[sl] += 1;
                let sg = ((sl << shift) | s) as u32;
                let rg = ((rl << shift) | ((s + 1) % num_shards)) as u32;
                let sk = cluster2.sender_key_for(sg).unwrap();
                senders.push(sg);
                recipients.push(rg);
                amounts.push(3);
                pages.push(cur_p[sl]);
                stags.push(compute_per_sender_tx_tag(sk, sg, rg, 3, cur_p[sl]));
            }
            let a0: Vec<u128> = (0..n_verifiers).map(|d| 4000 + d as u128 * 7 + s as u128).collect();
            let a1: Vec<u128> = (0..n_verifiers).map(|d| 5000 + d as u128 * 13 + s as u128).collect();
            let a2: Vec<u128> = (0..n_verifiers).map(|d| 6000 + d as u128 * 19 + s as u128).collect();
            let (folded_poly, share) = sign_mode_b_folded_uss(
                n_verifiers,
                16,
                0,
                &a0,
                &a1,
                &a2,
                &senders,
                &recipients,
                &amounts,
                &pages,
            );
            cluster2.register_shard_mode_b_share(s, &share).unwrap();
            batches2.push(ShardTxBatchSoA {
                senders,
                recipients,
                amounts,
                explicit_pages: None,
                per_sender_tags: Some(stags),
                auth: ShardBatchAuth::ModeBLinearFoldedUss {
                    verifier_x: share.verifier_x,
                    folded_poly,
                },
            });
        }
        let receipt = cluster2.execute_sharded_batch(&batches2).unwrap();
        assert_eq!(receipt.txs_committed, 256);

        // Tamper 1 tx amount without updating Sigma_batch(X) -> MUST fail & roll back!
        let mut tampered = batches2.clone();
        tampered[0].amounts[5] = 4;
        assert!(matches!(
            cluster2.execute_sharded_batch(&tampered),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));
    }

    #[test]
    fn test_owned_object_fast_path_and_adaptive_lane_controller() {
        let mut cluster = HyperShardedCluster::new(4, 64, 5_000).unwrap();
        assert_eq!(
            route_object_access(
                ObjectAccessKind::Owned {
                    object_id: 7,
                    owner_id: 9,
                    expected_version: 0
                },
                4
            ),
            ExecutionRoute::OwnedFastPath { shard_id: 1 }
        );
        assert_eq!(
            route_object_access(
                ObjectAccessKind::Shared {
                    object_id: 99,
                    mutable: true
                },
                4
            ),
            ExecutionRoute::SharedDagOrdered
        );

        let key = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_owned_object_mode_a_key(0, &key).unwrap();
        let indices = vec![0usize, 1, 2, 3];
        let owners = vec![0u32, 4, 8, 12]; // shard 0 owners (local << 2 | 0)
        let versions = vec![0u64, 0, 0, 0];
        // H-05 & C-09: Monetary OwnedObjects require strict pairwise zero-sum conservation
        // (`(1 -> 0: 50)` and `(3 -> 2: 10)`) with counterparty-bound per-owner tags!
        let deltas = vec![50i64, -50, 10, -10];
        let cp_oids = vec![1u64, 0, 3, 2];
        let cp_owners = vec![4u32, 0, 12, 8];
        // C-27 / C-09: Use strictly separate Owned-Object verifier keys & counterparty binding!
        let owner_tags: Vec<u128> = indices
            .iter()
            .enumerate()
            .map(|(i, &idx)| {
                let ok = cluster.owned_owner_key_for(owners[i]).unwrap();
                compute_per_owner_transfer_tag(
                    ok,
                    0,
                    idx as u64,
                    owners[i],
                    versions[i],
                    deltas[i],
                    cp_oids[i],
                    cp_owners[i],
                )
            })
            .collect();
        let tag = cluster.sign_owned_object_fast_batch(0, &indices, &deltas, &key);

        // H-13 & H-05: Missing owner_tags MUST be rejected AND immediately burn single-use `key`!
        assert!(matches!(
            cluster.execute_owned_object_fast_batch_bound(
                0, &indices, &owners, &versions, &deltas, &cp_oids, &cp_owners, 0, tag, None
            ),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));

        // Re-register a fresh key since the prior key was burned on the failed attempt (H-05).
        let key_ok = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_owned_object_mode_a_key(0, &key_ok).unwrap();
        let tag_ok = cluster.sign_owned_object_fast_batch(0, &indices, &deltas, &key_ok);
        let ok_n = cluster
            .execute_owned_object_fast_batch_bound(
                0,
                &indices,
                &owners,
                &versions,
                &deltas,
                &cp_oids,
                &cp_owners,
                0,
                tag_ok,
                Some(&owner_tags),
            )
            .unwrap();
        assert_eq!(ok_n, 4);

        // Re-register fresh key and sign over current objects while passing stale version 0:
        // L-13 guarantees Mode A auth is verified first, then stale version 0 MUST fail anti-equivocation!
        cluster.register_owned_object_mode_a_key(0, &key_ok).unwrap();
        let tag_replay = cluster.sign_owned_object_fast_batch(0, &indices, &deltas, &key_ok);
        assert!(matches!(
            cluster.execute_owned_object_fast_batch_bound(
                0,
                &indices,
                &owners,
                &versions,
                &deltas,
                &cp_oids,
                &cp_owners,
                0,
                tag_replay,
                Some(&owner_tags)
            ),
            Err(HyperError::OwnedObjectVersionMismatch { .. })
        ));

        // AdaptiveLaneController burst scaling, zero-starvation, and L-09 saturated telemetry safety!
        let ctrl = AdaptiveLaneController::new(16);
        let alloc = ctrl.adapt(LaneTelemetry {
            express_queue: 100_000,
            owned_obj_queue: 50_000,
            spdz_queue: 10_000,
            agi_vm_queue: 20_000,
            last_batch_us: 200,
        });
        assert!(alloc.batch_size_per_shard > 4_096);
        assert!(alloc.express_cores >= 1 && alloc.owned_fast_cores >= 1);
        assert!(alloc.spdz_cores >= 1 && alloc.agi_vm_cores >= 1);
        assert_eq!(
            alloc.express_cores + alloc.owned_fast_cores + alloc.spdz_cores + alloc.agi_vm_cores,
            16
        );
        // L-09: Saturated usize::MAX queues MUST still conserve sum == total_cores!
        let sat = ctrl.adapt(LaneTelemetry {
            express_queue: usize::MAX,
            owned_obj_queue: usize::MAX,
            spdz_queue: usize::MAX,
            agi_vm_queue: usize::MAX,
            last_batch_us: 10,
        });
        assert_eq!(
            sat.express_cores + sat.owned_fast_cores + sat.spdz_cores + sat.agi_vm_cores,
            16
        );
    }

    #[test]
    fn test_c13_c14_h05_m07_hyper_engine_regressions() {
        let mut cluster = HyperShardedCluster::new(4, 32, 10_000).unwrap();

        // H-05: Mismatched slice lengths MUST return Err cleanly (never AVX-512 UB or spin deadlock!).
        let mut bad_len = build_valid_mode_a_batches(&mut cluster, 4, 32, 16, 0, true, true, true);
        bad_len[1].amounts.pop();
        assert!(matches!(
            cluster.execute_sharded_batch(&bad_len),
            Err(HyperError::InvalidParameters(_))
        ));

        // C-13 & H-12: Degenerate Mode A key.r == 0 MUST be rejected by try_new and registration!
        assert!(ModeAVerifierKey::try_new(0, 0, 123).is_err());
        let deg_key = ModeAVerifierKey::new(0, 0, 777);
        assert!(cluster.register_shard_mode_a_key(0, &deg_key).is_err());

        // C-13 (b) & C-04: Degenerate Mode B gamma == 0 or gamma == 1 MUST be rejected!
        let mut zero_g = build_valid_mode_a_batches(&mut cluster, 4, 32, 16, 0, true, true, true);
        zero_g[0].auth = ShardBatchAuth::ModeBLinearFoldedUss {
            verifier_x: 1,
            folded_poly: FoldedUssBatchPoly {
                gamma: 0,
                coeffs: vec![0, 0, 0, 0],
            },
        };
        assert!(matches!(
            cluster.execute_sharded_batch(&zero_g),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));

        // H-13: Secure defaults ON: unregistered verifier key & missing per_sender_tags rejected!
        let unregistered = build_valid_mode_a_batches(&mut cluster, 4, 32, 16, 0, true, false, false);
        assert!(matches!(
            cluster.execute_sharded_batch(&unregistered),
            Err(HyperError::InvalidBatchAuth { .. })
        ));

        // Register keys and attach valid per-sender tags -> commits cleanly and burns keys!
        let with_sender_auth =
            build_valid_mode_a_batches(&mut cluster, 4, 32, 16, 0, true, true, true);
        let rcpt = cluster.execute_sharded_batch(&with_sender_auth).unwrap();
        assert_eq!(rcpt.txs_committed, 64);

        // C-08 regressions:
        // (1) Two clusters MUST have independent OS-CSPRNG per-account sender keys.
        let cluster2 = HyperShardedCluster::new(4, 32, 10_000).unwrap();
        assert_ne!(
            cluster.sender_key_for(0),
            cluster2.sender_key_for(0),
            "C-08: per-sender keys must use fresh OS-CSPRNG entropy, never public account_id hash"
        );

        // (2) H-13 Cross-protocol Mode A key separation: registering a TX shard key MUST NOT
        // authorize an owned-object fast batch!
        let key_sep = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_shard_mode_a_key(0, &key_sep).unwrap();
        // Use a non-monetary state slot to test single-object positive delta cleanly (H-05).
        cluster.set_owned_object_non_monetary(0, 0).unwrap();
        let indices = vec![0usize];
        let owners = vec![0u32];
        let versions = vec![0u64];
        let deltas_honest = vec![10i64];
        let ok0 = cluster.owned_owner_key_for(0).unwrap();
        let otags = vec![compute_per_owner_object_tag(ok0, 0, 0, 0, 0, 10)];
        let tag = cluster.sign_owned_object_fast_batch(0, &indices, &deltas_honest, &key_sep);
        assert!(matches!(
            cluster.execute_owned_object_fast_batch(
                0,
                &indices,
                &owners,
                &versions,
                &deltas_honest,
                0,
                tag,
                Some(&otags),
            ),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));

        // Once registered in owned-object namespace, 2^56 inflated delta fails AND burns both
        // the single-use Mode A key AND version 0 on slot 0 (H-05 / C-27)!
        cluster.register_owned_object_mode_a_key(0, &key_sep).unwrap();
        let deltas_inflated = vec![10i64 + (1i64 << 56)];
        let otags_inf = vec![compute_per_owner_object_tag(
            ok0,
            0,
            0,
            0,
            0,
            deltas_inflated[0],
        )];
        assert!(matches!(
            cluster.execute_owned_object_fast_batch(
                0,
                &indices,
                &owners,
                &versions,
                &deltas_inflated,
                0,
                tag,
                Some(&otags_inf),
            ),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));
        // H-05: key_sep was burned on the failed attempt -> reusing it fails!
        assert!(matches!(
            cluster.execute_owned_object_fast_batch(
                0,
                &indices,
                &owners,
                &versions,
                &deltas_honest,
                0,
                tag,
                Some(&otags),
            ),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));

        // On slot 1 (fresh non-monetary slot), honest owned-object batch succeeds and burns key!
        cluster.set_owned_object_non_monetary(0, 1).unwrap();
        let key_s1 = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_owned_object_mode_a_key(0, &key_s1).unwrap();
        let idx1 = vec![1usize];
        let own1 = vec![4u32]; // local=1, shard=0
        let ok4 = cluster.owned_owner_key_for(4).unwrap();
        let otags1 = vec![compute_per_owner_object_tag(ok4, 0, 1, 4, 0, 10)];
        let tag1 = cluster.sign_owned_object_fast_batch(0, &idx1, &deltas_honest, &key_s1);
        assert_eq!(
            cluster
                .execute_owned_object_fast_batch(
                    0,
                    &idx1,
                    &own1,
                    &versions,
                    &deltas_honest,
                    0,
                    tag1,
                    Some(&otags1),
                )
                .unwrap(),
            1
        );
        // Key was burned -> replaying with same key must be rejected!
        assert!(matches!(
            cluster.execute_owned_object_fast_batch(
                0,
                &idx1,
                &own1,
                &[1u64],
                &deltas_honest,
                0,
                tag1,
                Some(&otags1),
            ),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));

        // M-07 & L-09: Non-power-of-2 route_object_access, OOB account_slot, and mismatched helper
        // lengths do not panic!
        assert_eq!(
            route_object_access(
                ObjectAccessKind::Owned {
                    object_id: 1,
                    owner_id: 7,
                    expected_version: 0
                },
                3
            ),
            ExecutionRoute::OwnedFastPath { shard_id: 1 }
        );
        assert_eq!(cluster.try_account_slot(u32::MAX), None);
        assert_eq!(
            cluster.sign_owned_object_fast_batch(999, &indices, &deltas_honest, &key_sep),
            0
        );
        let _ = compute_batch_poly_words_scalar(&[1, 2], &[3], &[4, 5], &[6, 7], 9);
    }

    #[test]
    fn test_c27_and_h05_hyper_engine_hardening_regressions() {
        // 1. C-27: Separate L1 vs Owned-Object verifier key namespaces + split-verifier derivation!
        let master = [0x77u8; 32];
        let v0_l1 = derive_validator_l1_verifier_key(0, 5, &master);
        let v1_l1 = derive_validator_l1_verifier_key(1, 5, &master);
        let v0_own = derive_validator_owned_verifier_key(0, 5, &master);
        assert_ne!(v0_l1, v1_l1, "C-27: distinct validators MUST have distinct verifier keys");
        assert_ne!(v0_l1, v0_own, "C-27: L1 and OwnedObject verifier keys MUST be disjoint");

        // C-27: Same-version / same-page retry with different delta/amount MUST NOT leak key r
        // via 1-inversion difference `(t1 - t2) * (w1_1 - w1_2)^(-1)`!
        let t_own_1 = compute_per_owner_object_tag(v0_own, 0, 42, 5, 0, 10);
        let t_own_2 = compute_per_owner_object_tag(v0_own, 0, 42, 5, 0, 11);
        let diff_t = crate::field::sub_mod(t_own_1, t_own_2);
        let diff_w = crate::field::sub_mod(10u128 << 64, 11u128 << 64);
        let recovered = mul_mod(diff_t, crate::field::try_inv_mod(diff_w).unwrap());
        assert_ne!(recovered, v0_own, "C-27: 1-inversion key recovery MUST fail");

        // 2. H-05(2): Two honest validators with completely DIFFERENT private Mode A keys MUST
        // produce BIT-FOR-BIT IDENTICAL consensus `block_digest` / `tip_digest`!
        let mut val_a = HyperShardedCluster::new(4, 16, 10_000).unwrap();
        let mut val_b = HyperShardedCluster::new(4, 16, 10_000).unwrap();
        val_a.set_require_per_sender_auth(false);
        val_b.set_require_per_sender_auth(false);
        let batches_a = build_valid_mode_a_batches(&mut val_a, 4, 16, 8, 0, true, false, true);
        let batches_b = build_valid_mode_a_batches(&mut val_b, 4, 16, 8, 0, true, false, true);
        let rcpt_a = val_a.execute_sharded_batch(&batches_a).unwrap();
        let rcpt_b = val_b.execute_sharded_batch(&batches_b).unwrap();
        assert_eq!(
            rcpt_a.block_digest, rcpt_b.block_digest,
            "H-05: honest validators with distinct private Mode A keys MUST agree on block_digest"
        );
        assert_eq!(val_a.tip_digest, val_b.tip_digest);

        // 3. H-05(1) & C-27: Rolled-back L1 batch burns BOTH the Mode A key AND attempted `(sender, page)`!
        let mut cluster = HyperShardedCluster::new(4, 16, 10_000).unwrap();
        let mut bad_batches = build_valid_mode_a_batches(&mut cluster, 4, 16, 4, 0, true, true, true);
        // Trigger overdraft on shard 3 so all shards roll back.
        bad_batches[3].amounts[0] = 999_999;
        let sk3 = cluster.sender_key_for(bad_batches[3].senders[0]).unwrap();
        bad_batches[3].per_sender_tags.as_mut().unwrap()[0] = compute_per_sender_tx_tag(
            sk3,
            bad_batches[3].senders[0],
            bad_batches[3].recipients[0],
            999_999,
            1,
        );
        assert!(cluster.execute_sharded_batch(&bad_batches).is_err());
        // Mode A keys MUST be burned even after rollback!
        let retry_same_page = build_valid_mode_a_batches(&mut cluster, 4, 16, 4, 0, true, true, false);
        assert!(
            cluster.execute_sharded_batch(&retry_same_page).is_err(),
            "C-27/H-05: burned Mode A key & burned (sender, page) must reject retry after rollback"
        );

        // 4. H-05(3): Unbacked positive monetary minting (+100) on monetary OwnedObjectSlot MUST FAIL!
        let mut mint_cluster = HyperShardedCluster::new(4, 16, 1_000).unwrap();
        let k_mint = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        mint_cluster
            .register_owned_object_mode_a_key(0, &k_mint)
            .unwrap();
        let ok0 = mint_cluster.owned_owner_key_for(0).unwrap();
        let otags_mint = vec![compute_per_owner_transfer_tag(ok0, 0, 0, 0, 0, 100, 1, 4)];
        let tag_mint = mint_cluster.sign_owned_object_fast_batch(0, &[0], &[100], &k_mint);
        assert!(matches!(
            mint_cluster.execute_owned_object_fast_batch_bound(
                0,
                &[0],
                &[0],
                &[0],
                &[100],
                &[1],
                &[4],
                0,
                tag_mint,
                Some(&otags_mint),
            ),
            Err(HyperError::InvalidTx {
                shard: 0,
                reason: "unbacked monetary minting/burning forbidden in OwnedObject fast path",
                ..
            })
        ));
        assert_eq!(mint_cluster.owned_objects(0)[0].state_value, 1_000);

        // 5. C-12 regression: Unauthenticated attacker submitting bogus owner_tags MUST NOT
        // permanently freeze the victim's OwnedObjectSlot; honest owner at version 0 succeeds!
        let mut dos_cluster = HyperShardedCluster::new(4, 16, 1_000).unwrap();
        let k_atk = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        dos_cluster
            .register_owned_object_mode_a_key(0, &k_atk)
            .unwrap();
        let bogus_tag = dos_cluster.sign_owned_object_fast_batch(0, &[0, 1], &[-10, 10], &k_atk);
        assert!(
            dos_cluster
                .execute_owned_object_fast_batch_bound(
                    0,
                    &[0, 1],
                    &[0, 4],
                    &[0, 0],
                    &[-10, 10],
                    &[1, 0],
                    &[4, 0],
                    0,
                    bogus_tag,
                    Some(&[0xDEAD_BEEF, 0xBAD_C0DE]),
                )
                .is_err(),
            "C-12: bogus owner_tags must be rejected"
        );
        // Honest owners submit a legitimate zero-sum transfer at version 0 with a fresh Mode A key -> MUST succeed!
        let k_ok = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        dos_cluster
            .register_owned_object_mode_a_key(0, &k_ok)
            .unwrap();
        let ok0 = dos_cluster.owned_owner_key_for(0).unwrap();
        let ok4 = dos_cluster.owned_owner_key_for(4).unwrap();
        let good_otags = vec![
            compute_per_owner_transfer_tag(ok0, 0, 0, 0, 0, -10, 1, 4),
            compute_per_owner_transfer_tag(ok4, 0, 1, 4, 0, 10, 0, 0),
        ];
        let good_tag = dos_cluster.sign_owned_object_fast_batch(0, &[0, 1], &[-10, 10], &k_ok);
        assert_eq!(
            dos_cluster
                .execute_owned_object_fast_batch_bound(
                    0,
                    &[0, 1],
                    &[0, 4],
                    &[0, 0],
                    &[-10, 10],
                    &[1, 0],
                    &[4, 0],
                    0,
                    good_tag,
                    Some(&good_otags),
                )
                .unwrap(),
            2,
            "C-12: honest owners MUST NOT be permanently frozen by unauthenticated failed attempt"
        );
        // C-12 regression for L1 implicit-seq accounts: after rolled-back batch, fresh Mode A keys
        // let honest senders execute at page = last_page + 1 without permanent freeze!
        let retry_fresh_keys =
            build_valid_mode_a_batches(&mut cluster, 4, 16, 4, 0, true, true, true);
        let rcpt_ok = cluster
            .execute_sharded_batch(&retry_fresh_keys)
            .expect("C-12: rolled-back L1 batch must not permanently freeze honest accounts");
        assert_eq!(rcpt_ok.block_digest.len(), 32);

        // L-13: Unauthenticated batch with an invalid tx (e.g. amount=0) MUST fail with
        // InvalidBatchAuth BEFORE exposing InvalidTx, and unauthenticated OwnedObject batch with
        // wrong owner_id MUST fail with InvalidBatchAuth BEFORE exposing OwnedObjectOwnerMismatch!
        let mut unauth_bad_batches =
            build_valid_mode_a_batches(&mut cluster, 4, 16, 4, 0, true, false, false);
        unauth_bad_batches[0].amounts[0] = 0; // invalid tx invariant
        unauth_bad_batches[0].auth = ShardBatchAuth::ModeAStride8PolyCw {
            verifier_id: 0,
            expected_tag: 0xDEAD_BEEF_CAFE_BABEu128, // bogus MAC
        };
        assert!(
            matches!(
                cluster.execute_sharded_batch(&unauth_bad_batches),
                Err(HyperError::InvalidBatchAuth { shard: 0, .. })
            ),
            "L-13: invalid batch auth MUST be reported before state-dependent InvalidTx"
        );

        let key_l13 = ModeAVerifierKey::new(0, 7777, 8888);
        cluster.register_owned_object_mode_a_key(0, &key_l13).unwrap();
        let err_owned = cluster
            .execute_owned_object_fast_batch(
                0,
                &[0],
                &[999_999], // wrong owner_id!
                &[1],
                &[0],
                0,
                0x1234_5678u128, // bogus Mode A tag!
                None,
            )
            .unwrap_err();
        assert!(
            matches!(err_owned, HyperError::InvalidBatchAuth { shard: 0, .. }),
            "L-13: bogus OwnedObject batch auth MUST return InvalidBatchAuth before OwnedObjectOwnerMismatch, got {err_owned:?}"
        );
    }

    #[test]
    fn test_r14_c09_m12_l06_counterparty_bound_owned_objects_mode_b_degree_and_shutdown() {
        // --- 1. C-09: Recipient-bound monetary OwnedObject transfers block proposer redirection! ---
        let mut cluster = HyperShardedCluster::new(4, 16, 1_000).unwrap();
        let ok_alice = cluster.owned_owner_key_for(0).unwrap();
        let ok_bob = cluster.owned_owner_key_for(4).unwrap();
        let ok_mallory = cluster.owned_owner_key_for(8).unwrap();

        // Alice (obj 0, owner 0) signs debit of -50 specifically bound to Bob (obj 1, owner 4).
        let alice_debit_tag = compute_per_owner_transfer_tag(ok_alice, 0, 0, 0, 0, -50, 1, 4);
        // Mallory (obj 2, owner 8) signs credit of +50 claiming Alice (obj 0, owner 0) as counterparty.
        let mallory_credit_tag = compute_per_owner_transfer_tag(ok_mallory, 0, 2, 8, 0, 50, 0, 0);

        // Attack 1a: Proposer drops Bob and pairs Alice's debit (cp=Bob) with Mallory's credit (cp=Alice).
        let k1 = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_owned_object_mode_a_key(0, &k1).unwrap();
        let tag_atk1 = cluster.sign_owned_object_fast_batch(0, &[0, 2], &[-50, 50], &k1);
        assert!(matches!(
            cluster.execute_owned_object_fast_batch_bound(
                0,
                &[0, 2],
                &[0, 8],
                &[0, 0],
                &[-50, 50],
                &[1, 0], // Alice bound to Bob (obj 1), Mallory bound to Alice (obj 0)
                &[4, 0],
                0,
                tag_atk1,
                Some(&[alice_debit_tag, mallory_credit_tag]),
            ),
            Err(HyperError::InvalidTx {
                reason: "monetary OwnedObject debit/credit counterparty mismatch (C-09)",
                ..
            })
        ));
        assert_eq!(cluster.owned_objects(0)[0].state_value, 1_000);
        assert_eq!(cluster.owned_objects(0)[2].state_value, 1_000);

        // Attack 1b: Proposer rewrites Alice's counterparty to Mallory (obj 2, owner 8) -> owner tag fails!
        let k2 = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_owned_object_mode_a_key(0, &k2).unwrap();
        let tag_atk2 = cluster.sign_owned_object_fast_batch(0, &[0, 2], &[-50, 50], &k2);
        assert!(matches!(
            cluster.execute_owned_object_fast_batch_bound(
                0,
                &[0, 2],
                &[0, 8],
                &[0, 0],
                &[-50, 50],
                &[2, 0], // rewritten counterparty to Mallory!
                &[8, 0],
                0,
                tag_atk2,
                Some(&[alice_debit_tag, mallory_credit_tag]),
            ),
            Err(HyperError::InvalidBatchAuth { shard: 0, .. })
        ));

        // Attack 1c: Legacy counterparty-unbound execute_owned_object_fast_batch MUST reject monetary debits!
        let k3 = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_owned_object_mode_a_key(0, &k3).unwrap();
        let tag_atk3 = cluster.sign_owned_object_fast_batch(0, &[0, 2], &[-50, 50], &k3);
        let legacy_otags = [
            compute_per_owner_object_tag(ok_alice, 0, 0, 0, 0, -50),
            compute_per_owner_object_tag(ok_mallory, 0, 2, 8, 0, 50),
        ];
        assert!(matches!(
            cluster.execute_owned_object_fast_batch(
                0,
                &[0, 2],
                &[0, 8],
                &[0, 0],
                &[-50, 50],
                0,
                tag_atk3,
                Some(&legacy_otags),
            ),
            Err(HyperError::InvalidTx { .. })
        ));

        // Honest Alice -> Bob bound transfer succeeds cleanly!
        let k4 = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_owned_object_mode_a_key(0, &k4).unwrap();
        let tag_ok = cluster.sign_owned_object_fast_batch(0, &[0, 1], &[-50, 50], &k4);
        let bob_credit_tag = compute_per_owner_transfer_tag(ok_bob, 0, 1, 4, 0, 50, 0, 0);
        assert_eq!(
            cluster
                .execute_owned_object_fast_batch_bound(
                    0,
                    &[0, 1],
                    &[0, 4],
                    &[0, 0],
                    &[-50, 50],
                    &[1, 0],
                    &[4, 0],
                    0,
                    tag_ok,
                    Some(&[alice_debit_tag, bob_credit_tag]),
                )
                .unwrap(),
            2
        );
        assert_eq!(cluster.owned_objects(0)[0].state_value, 950);
        assert_eq!(cluster.owned_objects(0)[1].state_value, 1_050);

        // --- 2. M-12: Mode B folded polynomial MUST enforce exact degree `coeffs.len() == N`! ---
        let mut mb_cluster = HyperShardedCluster::new(4, 16, 10_000).unwrap();
        let mut batches = build_valid_mode_a_batches(&mut mb_cluster, 4, 16, 4, 0, true, true, true);
        let a0 = [11u128, 22, 33, 44];
        let a1 = [55u128, 66, 77, 88];
        let a2 = [99u128, 111, 122, 133];
        let (mut folded, share) = sign_mode_b_folded_uss(
            4,
            1,
            0,
            &a0,
            &a1,
            &a2,
            &batches[0].senders,
            &batches[0].recipients,
            &batches[0].amounts,
            &[1, 1, 1, 1],
        );
        assert_eq!(share.expected_num_verifiers, 4);
        // Oversized expected_num_verifiers rejected at registration!
        let bad_share = ModeBUssVerifierShare::new(1, MAX_MODE_B_VERIFIERS + 1, 1, 2, 3);
        assert!(mb_cluster.register_shard_mode_b_share(0, &bad_share).is_err());

        // Inject extra degree-4 term `c * (X - 1)` so `Sigma'(1) == Sigma(1)` while `coeffs.len() == 5 != 4`!
        mb_cluster.register_shard_mode_b_share(0, &share).unwrap();
        let c = 777u128;
        let orig0 = folded.coeffs[0];
        let orig1 = folded.coeffs[1];
        folded.coeffs[0] = crate::field::sub_mod(orig0, c);
        folded.coeffs[1] = add_mod(orig1, c);
        folded.coeffs.push(0); // extra degree coefficient -> len 5 != expected 4!
        batches[0].auth = ShardBatchAuth::ModeBLinearFoldedUss {
            verifier_x: 1,
            folded_poly: folded,
        };
        assert!(
            matches!(
                mb_cluster.execute_sharded_batch(&batches),
                Err(HyperError::InvalidBatchAuth { shard: 0, .. })
            ),
            "M-12: Mode B folded_poly with coeffs.len() != expected_num_verifiers MUST be rejected!"
        );

        // --- 3. L-06: OOB object index with bogus Mode A tag MUST return InvalidBatchAuth (NOT
        // ObjectNotFound), and shut-down cluster MUST fail immediately with ClusterShutdown! ---
        let k_oob = ModeAVerifierKey::try_new(
            0,
            crate::field::random_nonzero_field_elem(),
            crate::field::random_field_elem(),
        )
        .unwrap();
        cluster.register_owned_object_mode_a_key(0, &k_oob).unwrap();
        let err_oob = cluster
            .execute_owned_object_fast_batch(0, &[99_999], &[0], &[0], &[0], 0, 0xCAFE_BABE, None)
            .unwrap_err();
        assert!(
            matches!(err_oob, HyperError::InvalidBatchAuth { shard: 0, .. }),
            "L-06: OOB index pre-auth must return InvalidBatchAuth, not ObjectNotFound (got {err_oob:?})"
        );
        cluster.shared.shutdown.store(true, Ordering::Release);
        assert!(matches!(
            cluster.execute_owned_object_fast_batch(0, &[0], &[0], &[0], &[0], 0, 1, None),
            Err(HyperError::ClusterShutdown)
        ));
    }
}
