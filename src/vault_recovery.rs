//! Strict Single-Share Crash-Safe Validator Vault, 4D Diversity Tracking, and
//! Herzberg Zero-Reconstruction Share Recovery over `F_(2^127 - 1)` for Vernam (`VRNM`).
//!
//! Zero external crates, zero computational cryptography (no SHA-256, RSA, ECDSA, or AES),
//! and zero `unsafe` code.
//!
//! # Security Guarantees
//! 1. **Strict Single-Share Disk Isolation (`SingleShareVault`)**:
//!    - Every persisted slot holds strictly ONE Shamir share scalar `share_i: u128` (`< PRIME_P`)
//!      for this validator's evaluation point `x_i`.
//!    - Backed by `CrashSafeChainStore` (rotating one-time additive-pad CW-MACs over `F_(2^127 - 1)`)
//!      and `WalPadBook` (WAL-first crash-safe one-time pad book for recovery/peer OTP envelopes).
//!    - Any on-disk slot containing `!= 1` share is rejected fail-closed with
//!      [`VaultRecoveryError::SingleShareInvariantViolation`].
//! 2. **4D Committee Diversity Tracking (`DiversityProfile`)**:
//!    - Tracks validator heterogeneity across OS kernel family, CPU architecture family,
//!      compiler lineage, and operational jurisdiction to detect correlated failure risk.
//! 3. **Herzberg Zero-Reconstruction Share Recovery (`F_(2^127 - 1)`)**:
//!    - Recovers a lost validator's share `P(x_r)` from `>= t` helper validators WITHOUT
//!      ever reconstructing `P(0)` or revealing any helper's share `P(x_j)`!
//!    - Helpers blind their shares with random degree-`(t - 1)` polynomials `delta(X)`
//!      strictly constrained to `delta(x_r) = 0`, shifting `P'(0) = P(0) + Delta(0)` uniformly
//!      over `F_(2^127 - 1)` while preserving `P'(x_r) = P(x_r)`.
//!    - Interpolates strictly at `target_x = x_r != 0` (NEVER at `0`), verifies degree-`(t - 1)`
//!      polynomial consistency across all helpers, and supports Byzantine helper filtering up to
//!      the exact Reed-Solomon unique-decoding radius `f <= floor((m - t) / 2)`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};

use crate::ct_hardening::ct_eq_bytes;
use crate::field::{
    PRIME_P, add_mod, mul_mod, random_field_elem, sub_mod, try_inv_mod, zeroize_u128,
};
use crate::keccak::sha3_256_domain;
use crate::otp::{FRAME_BYTES, OtpError, PadPage, WalPadBook};
use crate::storage::{
    CrashSafeChainStore, PersistedChainSnapshot, PersistedShieldedSlot, PersistedValidatorVault,
    SNAPSHOT_FORMAT_VERSION, StorageError, WalDeltaEvent,
};

/// Default number of WAL delta records before `SingleShareVault` auto-compacts its snapshot
/// (which also rotates the storage CW-MAC evaluation scalar `r`).
pub const DEFAULT_VAULT_COMPACT_THRESHOLD: usize = 64;

/// Maximum helper count accepted by combinatorial Byzantine subset filtering (DoS guard).
pub const MAX_RECOVERY_HELPERS: usize = 32;

/// Default encryption key byte length for `SingleShareVault`'s recovery `WalPadBook` pages.
pub const DEFAULT_RECOVERY_PAD_KEY_BYTES: usize = FRAME_BYTES;

const CHAIN_STORE_SUBDIR: &str = "chain_store";

/// R15 LOW-07: RAII guard ensuring temporary `WalDeltaEvent` copies holding plaintext `u128`
/// Shamir shares are volatile-zeroized on both normal exit and early `?` error returns.
struct ZeroizingWalEvent(WalDeltaEvent);

impl Drop for ZeroizingWalEvent {
    fn drop(&mut self) {
        if let WalDeltaEvent::ShieldedBucketUpdate { ref mut slots, .. } = self.0 {
            for s in slots {
                for sh in &mut s.shares {
                    zeroize_u128(sh);
                }
            }
        }
    }
}

/// R15 LOW-07: RAII guard ensuring temporary `PersistedChainSnapshot` copies holding plaintext
/// `u128` Shamir shares are volatile-zeroized on drop.
struct ZeroizingSnapshot(PersistedChainSnapshot);

impl Drop for ZeroizingSnapshot {
    fn drop(&mut self) {
        for s in &mut self.0.shielded_slots {
            for sh in &mut s.shares {
                zeroize_u128(sh);
            }
        }
    }
}
const RECOVERY_PADBOOK_FILENAME: &str = "recovery_pads.book";

// =============================================================================
// Error Types
// =============================================================================

/// Errors returned by single-share vault persistence and Herzberg share recovery operations.
#[derive(Debug)]
pub enum VaultRecoveryError {
    /// Underlying crash-safe chain storage error.
    Storage(StorageError),
    /// Underlying crash-safe WAL one-time pad book error.
    Otp(OtpError),
    /// A field scalar was non-canonical (`>= PRIME_P = 2^127 - 1`).
    NonCanonicalFieldElement,
    /// Invalid recovery or vault parameter.
    InvalidParameters(String),
    /// Attempted to use `target_x == 0` (which would reconstruct the secret `P(0)`, forbidden!).
    InvalidTargetX,
    /// Duplicate helper evaluation coordinate `x_j`.
    DuplicateEvaluationPoint(u64),
    /// Fewer than `threshold` helpers provided.
    InsufficientHelpers { available: usize, required: usize },
    /// Helper shares did not all lie on a single degree-`(threshold - 1)` polynomial.
    InconsistentShares {
        expected_degree: usize,
        helper_count: usize,
    },
    /// Too many Byzantine helpers to unambiguously identify an honest `threshold`-subset.
    ByzantineRecoveryFailed {
        total_helpers: usize,
        threshold: usize,
    },
    /// On-disk state violated strict single-share isolation or validator identity binding.
    SingleShareInvariantViolation(String),
    /// Requested `(bucket_id, slot_id)` was not found in the vault.
    SlotNotFound { bucket_id: u32, slot_id: u32 },
}

impl fmt::Display for VaultRecoveryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VaultRecoveryError::Storage(err) => write!(f, "vault storage error: {err}"),
            VaultRecoveryError::Otp(err) => write!(f, "vault OTP pad book error: {err}"),
            VaultRecoveryError::NonCanonicalFieldElement => {
                write!(f, "non-canonical F_(2^127 - 1) field element (>= PRIME_P)")
            }
            VaultRecoveryError::InvalidParameters(msg) => {
                write!(f, "invalid vault recovery parameters: {msg}")
            }
            VaultRecoveryError::InvalidTargetX => write!(
                f,
                "invalid recovery target_x == 0 (reconstructing P(0) is strictly forbidden)"
            ),
            VaultRecoveryError::DuplicateEvaluationPoint(x) => {
                write!(f, "duplicate helper evaluation coordinate x={x}")
            }
            VaultRecoveryError::InsufficientHelpers {
                available,
                required,
            } => write!(
                f,
                "insufficient recovery helpers: got {available}, need at least {required}"
            ),
            VaultRecoveryError::InconsistentShares {
                expected_degree,
                helper_count,
            } => write!(
                f,
                "inconsistent blinded helper shares across {helper_count} helpers (expected degree <= {expected_degree})"
            ),
            VaultRecoveryError::ByzantineRecoveryFailed {
                total_helpers,
                threshold,
            } => write!(
                f,
                "cannot uniquely identify honest subset among {total_helpers} helpers for threshold {threshold}"
            ),
            VaultRecoveryError::SingleShareInvariantViolation(msg) => {
                write!(f, "single-share vault invariant violation: {msg}")
            }
            VaultRecoveryError::SlotNotFound { bucket_id, slot_id } => {
                write!(f, "vault slot ({bucket_id}, {slot_id}) not found")
            }
        }
    }
}

impl std::error::Error for VaultRecoveryError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            VaultRecoveryError::Storage(err) => Some(err),
            VaultRecoveryError::Otp(err) => Some(err),
            _ => None,
        }
    }
}

impl From<StorageError> for VaultRecoveryError {
    fn from(err: StorageError) -> Self {
        VaultRecoveryError::Storage(err)
    }
}

impl From<OtpError> for VaultRecoveryError {
    fn from(err: OtpError) -> Self {
        VaultRecoveryError::Otp(err)
    }
}

// =============================================================================
// 4D Committee Diversity Tracking
// =============================================================================

/// Operating system kernel family (Diversity Dimension 1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OsKernelFamily {
    Linux,
    FreeBsd,
    OpenBsd,
    NetBsd,
    Illumos,
    MacOs,
    Other(u16),
}

impl OsKernelFamily {
    /// Detect the host's operating system kernel family using compile-time target constants.
    pub fn detect_host() -> Self {
        match std::env::consts::OS {
            "linux" => Self::Linux,
            "freebsd" => Self::FreeBsd,
            "openbsd" => Self::OpenBsd,
            "netbsd" => Self::NetBsd,
            "illumos" | "solaris" => Self::Illumos,
            "macos" => Self::MacOs,
            _ => Self::Other(0),
        }
    }
}

/// CPU instruction set architecture family (Diversity Dimension 2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CpuArchFamily {
    X86_64,
    Aarch64,
    RiscV64,
    PowerPc64,
    S390x,
    Other(u16),
}

impl CpuArchFamily {
    /// Detect the host's CPU architecture family using compile-time target constants.
    pub fn detect_host() -> Self {
        match std::env::consts::ARCH {
            "x86_64" => Self::X86_64,
            "aarch64" => Self::Aarch64,
            "riscv64" => Self::RiscV64,
            "powerpc64" => Self::PowerPc64,
            "s390x" => Self::S390x,
            _ => Self::Other(0),
        }
    }
}

/// Compiler / codegen backend lineage (Diversity Dimension 3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompilerLineage {
    RustcLlvm,
    RustcCranelift,
    RustcGcc,
    GccRs,
    Mrustc,
    Other(u16),
}

impl CompilerLineage {
    /// Default compiler lineage for standard `rustc` builds.
    pub const fn detect_host() -> Self {
        Self::RustcLlvm
    }
}

/// Canonicalize a jurisdiction identifier by trimming whitespace and ASCII case-folding (L-05).
#[inline]
fn normalize_jurisdiction(raw: &str) -> String {
    raw.trim().to_ascii_lowercase()
}

/// 4-Dimensional validator diversity profile (OS kernel, CPU architecture, compiler lineage,
/// and operational/geographic jurisdiction fault domain).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DiversityProfile {
    pub os_kernel: OsKernelFamily,
    pub cpu_arch: CpuArchFamily,
    pub compiler: CompilerLineage,
    /// Dimension 4: geographic / legal / cloud-provider fault domain identifier.
    pub jurisdiction: String,
}

impl DiversityProfile {
    /// Create a new 4D validator diversity profile.
    pub fn new(
        os_kernel: OsKernelFamily,
        cpu_arch: CpuArchFamily,
        compiler: CompilerLineage,
        jurisdiction: impl Into<String>,
    ) -> Self {
        Self {
            os_kernel,
            cpu_arch,
            compiler,
            jurisdiction: jurisdiction.into(),
        }
    }

    /// Detect local OS, CPU architecture, and compiler lineage for the given jurisdiction.
    pub fn detect_local(jurisdiction: impl Into<String>) -> Self {
        Self {
            os_kernel: OsKernelFamily::detect_host(),
            cpu_arch: CpuArchFamily::detect_host(),
            compiler: CompilerLineage::detect_host(),
            jurisdiction: jurisdiction.into(),
        }
    }

    /// Count how many of the 4 diversity dimensions differ between `self` and `other` (`0..=4`).
    pub fn distinct_dimensions_from(&self, other: &Self) -> usize {
        let mut diff = 0;
        if self.os_kernel != other.os_kernel {
            diff += 1;
        }
        if self.cpu_arch != other.cpu_arch {
            diff += 1;
        }
        if self.compiler != other.compiler {
            diff += 1;
        }
        if normalize_jurisdiction(&self.jurisdiction) != normalize_jurisdiction(&other.jurisdiction)
        {
            diff += 1;
        }
        diff
    }
}

/// Summary report evaluating whether a validator committee avoids single-monoculture
/// correlated compromises across all 4 diversity dimensions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommitteeDiversityReport {
    pub validator_count: usize,
    pub threshold: usize,
    pub distinct_os_kernels: usize,
    pub distinct_cpu_archs: usize,
    pub distinct_compilers: usize,
    pub distinct_jurisdictions: usize,
    pub max_os_concentration: usize,
    pub max_arch_concentration: usize,
    pub max_compiler_concentration: usize,
    pub max_jurisdiction_concentration: usize,
    /// True iff no single OS, CPU arch, compiler, or jurisdiction reaches `threshold` validators.
    pub resists_single_dimension_compromise: bool,
}

impl CommitteeDiversityReport {
    /// Evaluate a committee's 4D diversity against Shamir reconstruction `threshold`.
    ///
    /// Trims and ASCII-case-folds `jurisdiction` strings and rejects empty/whitespace-only
    /// jurisdictions so `"US-East"` vs `"us-east"` or blank strings cannot bypass monoculture
    /// concentration bounds (L-05).
    pub fn evaluate(profiles: &[DiversityProfile], threshold: usize) -> Self {
        let mut os_counts: BTreeMap<OsKernelFamily, usize> = BTreeMap::new();
        let mut arch_counts: BTreeMap<CpuArchFamily, usize> = BTreeMap::new();
        let mut comp_counts: BTreeMap<CompilerLineage, usize> = BTreeMap::new();
        let mut jur_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut has_empty_jurisdiction = false;

        for p in profiles {
            *os_counts.entry(p.os_kernel).or_insert(0) += 1;
            *arch_counts.entry(p.cpu_arch).or_insert(0) += 1;
            *comp_counts.entry(p.compiler).or_insert(0) += 1;
            let norm_jur = normalize_jurisdiction(&p.jurisdiction);
            if norm_jur.is_empty() {
                has_empty_jurisdiction = true;
            }
            *jur_counts.entry(norm_jur).or_insert(0) += 1;
        }

        let max_os = os_counts.values().copied().max().unwrap_or(0);
        let max_arch = arch_counts.values().copied().max().unwrap_or(0);
        let max_comp = comp_counts.values().copied().max().unwrap_or(0);
        let max_jur = jur_counts.values().copied().max().unwrap_or(0);

        let resists = !has_empty_jurisdiction
            && threshold > 0
            && profiles.len() >= threshold
            && max_os < threshold
            && max_arch < threshold
            && max_comp < threshold
            && max_jur < threshold;

        Self {
            validator_count: profiles.len(),
            threshold,
            distinct_os_kernels: os_counts.len(),
            distinct_cpu_archs: arch_counts.len(),
            distinct_compilers: comp_counts.len(),
            distinct_jurisdictions: jur_counts.len(),
            max_os_concentration: max_os,
            max_arch_concentration: max_arch,
            max_compiler_concentration: max_comp,
            max_jurisdiction_concentration: max_jur,
            resists_single_dimension_compromise: resists,
        }
    }
}

// =============================================================================
// Strict Single-Share Crash-Safe Validator Vault
// =============================================================================

/// Persisted single-share shielded slot belonging strictly to ONE validator `x_i`.
///
/// By struct layout, this type can store **only** a single canonical scalar `share_i < PRIME_P`
/// and is structurally incapable of holding peer validators' shares. Redacts `Debug` and
/// volatile-zeroizes `share_i` on `Drop` (L-08).
#[derive(Clone, PartialEq, Eq)]
pub struct PersistedSingleShareSlot {
    pub bucket_id: u32,
    pub slot_id: u32,
    pub share_i: u128,
}

impl fmt::Debug for PersistedSingleShareSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PersistedSingleShareSlot")
            .field("bucket_id", &self.bucket_id)
            .field("slot_id", &self.slot_id)
            .field("share_i", &"<redacted>")
            .finish()
    }
}

impl Drop for PersistedSingleShareSlot {
    fn drop(&mut self) {
        zeroize_u128(&mut self.share_i);
    }
}

impl PersistedSingleShareSlot {
    /// Construct a validated single-share slot, rejecting non-canonical scalars (`>= PRIME_P`).
    pub fn new(bucket_id: u32, slot_id: u32, share_i: u128) -> Result<Self, VaultRecoveryError> {
        if share_i >= PRIME_P {
            return Err(VaultRecoveryError::NonCanonicalFieldElement);
        }
        Ok(Self {
            bucket_id,
            slot_id,
            share_i,
        })
    }
}

/// Crash-safe, strictly single-share validator persistence vault.
///
/// Combines:
/// - [`CrashSafeChainStore`] (rotating one-time additive-pad CW-MAC snapshots + WAL) storing
///   ONLY single-share slots (`shares.len() == 1`, strictly enforced on both write and recovery),
/// - [`WalPadBook`] (crash-safe WAL-first OTP pad book) for one-time authenticated recovery
///   envelopes without any risk of two-time-pad reuse across power loss.
///
/// All in-memory shares are volatile-zeroized on `Drop`.
pub struct SingleShareVault {
    vault_dir: PathBuf,
    validator_x: u64,
    pss_epoch: u64,
    /// Per-bucket PSS epoch tracking so a single-bucket `put_slots_batch` never mislabels other
    /// buckets' Shamir shares or collapses mixed epochs into one snapshot (M-13).
    bucket_pss_epochs: BTreeMap<u32, u64>,
    diversity: DiversityProfile,
    chain_store: CrashSafeChainStore,
    pad_book: WalPadBook,
    slots: BTreeMap<(u32, u32), u128>,
    compact_threshold: usize,
}

impl SingleShareVault {
    /// Open an existing crash-safe single-share vault or initialize a new one in `vault_dir`.
    ///
    /// On reopen:
    /// - Replays `chain_store` snapshot + WAL with rotating CW-MAC verification.
    /// - Enforces that every persisted slot contains **strictly 1 canonical share** (`shares.len() == 1`).
    /// - Enforces validator evaluation coordinate `validator_x` consistency if a snapshot exists.
    /// - Recovers `recovery_pads.book` via `WalPadBook::open`, completing any interrupted pad burn.
    pub fn open_or_create(
        vault_dir: impl AsRef<Path>,
        validator_x: u64,
        initial_pad_pages: usize,
        pad_enc_key_bytes: usize,
        diversity: DiversityProfile,
    ) -> Result<Self, VaultRecoveryError> {
        if validator_x == 0 {
            return Err(VaultRecoveryError::InvalidTargetX);
        }
        if (validator_x as u128) >= PRIME_P {
            return Err(VaultRecoveryError::NonCanonicalFieldElement);
        }

        let vault_dir = vault_dir.as_ref().to_path_buf();
        let chain_dir = vault_dir.join(CHAIN_STORE_SUBDIR);
        let pad_path = vault_dir.join(RECOVERY_PADBOOK_FILENAME);

        let chain_store = CrashSafeChainStore::open(&chain_dir)?;

        let (snapshot_opt, wal_events) = chain_store.load_latest()?;
        let mut pss_epoch: u64 = 0;
        let mut bucket_pss_epochs: BTreeMap<u32, u64> = BTreeMap::new();
        // L-04: Guard loaded secret share map so any `?` early error path volatile-zeroizes all
        // already-loaded shares before unwinding.
        struct SlotsZeroizeGuard(BTreeMap<(u32, u32), u128>);
        impl Drop for SlotsZeroizeGuard {
            fn drop(&mut self) {
                for v in self.0.values_mut() {
                    zeroize_u128(v);
                }
                self.0.clear();
            }
        }
        let mut slots_guard = SlotsZeroizeGuard(BTreeMap::new());

        // H-21: Enforce strict pre-snapshot validator_x ownership binding.
        let mut needs_genesis_snapshot = false;
        if let Some(snap) = snapshot_opt {
            if snap.validators.len() != 1 || snap.validators[0].validator_id != validator_x {
                return Err(VaultRecoveryError::SingleShareInvariantViolation(format!(
                    "vault belongs to validator(s) {:?}, cannot open as validator_x={validator_x}",
                    snap.validators
                        .iter()
                        .map(|v| v.validator_id)
                        .collect::<Vec<_>>()
                )));
            }
            pss_epoch = snap.pss_epoch;
            for persisted in snap.shielded_slots {
                let single = extract_strict_single_share(&persisted)?;
                bucket_pss_epochs.entry(single.bucket_id).or_insert(snap.pss_epoch);
                slots_guard
                    .0
                    .insert((single.bucket_id, single.slot_id), single.share_i);
            }
        } else {
            if !wal_events.is_empty() {
                return Err(VaultRecoveryError::SingleShareInvariantViolation(
                    "vault has WAL events without genesis validator_x ownership snapshot".into(),
                ));
            }
            needs_genesis_snapshot = true;
        }

        for ev in wal_events {
            if let WalDeltaEvent::ShieldedBucketUpdate {
                bucket_id: ev_bucket,
                pss_epoch: ev_epoch,
                slots: ev_slots,
                ..
            } = ev
            {
                // M-07 / M-13 / M-09: Enforce monotonic PSS epoch per bucket_id so delayed
                // older-epoch batches can never overwrite a bucket AND empty-bucket vaults
                // reopened at `pss_epoch` can never regress below `pss_epoch`.
                let cur_bucket_epoch = match bucket_pss_epochs.get(&ev_bucket).copied() {
                    Some(ep) => ep,
                    None if bucket_pss_epochs.is_empty() => pss_epoch,
                    None => 0,
                };
                if ev_epoch < cur_bucket_epoch {
                    return Err(VaultRecoveryError::InvalidParameters(format!(
                        "stale WAL pss_epoch {ev_epoch} < current bucket {ev_bucket} pss_epoch {cur_bucket_epoch}"
                    )));
                }
                bucket_pss_epochs.insert(ev_bucket, ev_epoch);
                if ev_epoch > pss_epoch {
                    pss_epoch = ev_epoch;
                }
                for persisted in ev_slots {
                    let single = extract_strict_single_share(&persisted)?;
                    if single.bucket_id != ev_bucket {
                        return Err(VaultRecoveryError::SingleShareInvariantViolation(format!(
                            "WAL slot bucket_id {} does not match event bucket_id {ev_bucket}",
                            single.bucket_id
                        )));
                    }
                    if let Some(old) = slots_guard
                        .0
                        .insert((single.bucket_id, single.slot_id), single.share_i)
                    {
                        let mut old_mut = old;
                        zeroize_u128(&mut old_mut);
                    }
                }
            }
        }

        let pad_book = if pad_path.exists() {
            WalPadBook::open(&pad_path)?
        } else {
            let mut initial_pages = Vec::with_capacity(initial_pad_pages);
            for i in 0..initial_pad_pages {
                initial_pages.push(PadPage::generate(i as u64, pad_enc_key_bytes));
            }
            WalPadBook::create(&pad_path, pad_enc_key_bytes, initial_pages)?
        };

        let mut vault = Self {
            vault_dir,
            validator_x,
            pss_epoch,
            bucket_pss_epochs,
            diversity,
            chain_store,
            pad_book,
            slots: std::mem::take(&mut slots_guard.0),
            compact_threshold: DEFAULT_VAULT_COMPACT_THRESHOLD,
        };
        if needs_genesis_snapshot {
            vault.checkpoint()?;
        }
        Ok(vault)
    }

    /// Configure the WAL compaction threshold (minimum 1).
    pub fn set_compact_threshold(&mut self, threshold: usize) {
        self.compact_threshold = threshold.max(1);
    }

    /// Root directory of this single-share vault.
    #[inline]
    pub fn vault_dir(&self) -> &Path {
        &self.vault_dir
    }

    /// This validator's non-zero Shamir evaluation coordinate `x_i`.
    #[inline]
    pub fn validator_x(&self) -> u64 {
        self.validator_x
    }

    /// Current persisted Proactive Secret Sharing (PSS) epoch (highest across all buckets).
    #[inline]
    pub fn pss_epoch(&self) -> u64 {
        self.pss_epoch
    }

    /// Return the exact persisted PSS epoch for `bucket_id` (M-13).
    #[inline]
    pub fn bucket_pss_epoch(&self, bucket_id: u32) -> u64 {
        self.bucket_pss_epochs
            .get(&bucket_id)
            .copied()
            .unwrap_or(self.pss_epoch)
    }

    /// Returns `true` iff every populated bucket shares `self.pss_epoch` (M-13 / M-09).
    pub fn has_uniform_pss_epoch(&self) -> bool {
        self.bucket_pss_epochs
            .values()
            .all(|&ep| ep == self.pss_epoch)
    }

    /// This validator's 4D diversity profile.
    #[inline]
    pub fn diversity(&self) -> &DiversityProfile {
        &self.diversity
    }

    /// Number of single-share shielded slots persisted in this vault.
    #[inline]
    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }

    /// Borrow the underlying rotating-MAC [`CrashSafeChainStore`].
    #[inline]
    pub fn chain_store(&self) -> &CrashSafeChainStore {
        &self.chain_store
    }

    /// Borrow the underlying crash-safe recovery [`WalPadBook`].
    #[inline]
    pub fn pad_book(&self) -> &WalPadBook {
        &self.pad_book
    }

    /// Number of unused recovery OTP pad pages remaining in `pad_book`.
    #[inline]
    pub fn remaining_recovery_pads(&self) -> usize {
        self.pad_book.remaining()
    }

    /// Pop and crash-safely burn (WAL `fsync` + disk zero-wipe) the next recovery OTP pad page.
    pub fn pop_recovery_pad(&mut self) -> Result<PadPage, VaultRecoveryError> {
        Ok(self.pad_book.pop_next()?)
    }

    /// Append newly provisioned recovery OTP pad pages to `pad_book`.
    pub fn replenish_recovery_pads(&mut self, pages: Vec<PadPage>) -> Result<(), VaultRecoveryError> {
        Ok(self.pad_book.append_pages(pages)?)
    }

    /// Persist a single-share slot update durably to the WAL (`fsync`ed with a fresh CW-MAC pad)
    /// under that bucket's own tracked `pss_epoch` (M-13) and compact into a fresh snapshot if
    /// all buckets share a uniform epoch and the WAL threshold is reached.
    pub fn put_slot(&mut self, slot: PersistedSingleShareSlot) -> Result<(), VaultRecoveryError> {
        if slot.share_i >= PRIME_P {
            return Err(VaultRecoveryError::NonCanonicalFieldElement);
        }
        let bucket_epoch = self
            .bucket_pss_epochs
            .get(&slot.bucket_id)
            .copied()
            .unwrap_or(self.pss_epoch);

        let event = ZeroizingWalEvent(WalDeltaEvent::ShieldedBucketUpdate {
            bucket_id: slot.bucket_id,
            pss_epoch: bucket_epoch,
            slots: vec![PersistedShieldedSlot {
                bucket_id: slot.bucket_id,
                slot_id: slot.slot_id,
                shares: vec![slot.share_i],
            }],
            fee_burned: 0,
        });
        self.chain_store.append_wal(&event.0)?;
        drop(event);
        self.bucket_pss_epochs
            .entry(slot.bucket_id)
            .or_insert(bucket_epoch);
        if let Some(mut old_share) = self.slots.insert((slot.bucket_id, slot.slot_id), slot.share_i) {
            zeroize_u128(&mut old_share);
        }
        self.maybe_compact()?;
        Ok(())
    }

    /// Atomically persist a batch of single-share slots for `bucket_id` at `pss_epoch`.
    ///
    /// M-07 / M-13: Tracks `pss_epoch` strictly per `bucket_id` and rejects stale
    /// `pss_epoch < bucket_pss_epoch(bucket_id)` before WAL append so delayed older-epoch PSS
    /// batches can NEVER overwrite current-epoch shares AND unrelated buckets never get mislabeled.
    pub fn put_slots_batch(
        &mut self,
        bucket_id: u32,
        pss_epoch: u64,
        slots: &[PersistedSingleShareSlot],
    ) -> Result<(), VaultRecoveryError> {
        let cur_bucket_epoch = match self.bucket_pss_epochs.get(&bucket_id).copied() {
            Some(ep) => ep,
            None if self.bucket_pss_epochs.is_empty() => self.pss_epoch,
            None => 0,
        };
        if pss_epoch < cur_bucket_epoch {
            return Err(VaultRecoveryError::InvalidParameters(format!(
                "stale pss_epoch {pss_epoch} < current bucket {bucket_id} pss_epoch {cur_bucket_epoch}"
            )));
        }
        let mut persisted_slots: Vec<PersistedShieldedSlot> = Vec::with_capacity(slots.len());
        for s in slots {
            if s.bucket_id != bucket_id {
                for ps in &mut persisted_slots {
                    for sh in &mut ps.shares {
                        zeroize_u128(sh);
                    }
                }
                return Err(VaultRecoveryError::InvalidParameters(format!(
                    "slot bucket_id {} does not match batch bucket_id {bucket_id}",
                    s.bucket_id
                )));
            }
            if s.share_i >= PRIME_P {
                for ps in &mut persisted_slots {
                    for sh in &mut ps.shares {
                        zeroize_u128(sh);
                    }
                }
                return Err(VaultRecoveryError::NonCanonicalFieldElement);
            }
            persisted_slots.push(PersistedShieldedSlot {
                bucket_id: s.bucket_id,
                slot_id: s.slot_id,
                shares: vec![s.share_i],
            });
        }

        let event = ZeroizingWalEvent(WalDeltaEvent::ShieldedBucketUpdate {
            bucket_id,
            pss_epoch,
            slots: persisted_slots,
            fee_burned: 0,
        });
        self.chain_store.append_wal(&event.0)?;
        drop(event);
        self.bucket_pss_epochs.insert(bucket_id, pss_epoch);
        if pss_epoch > self.pss_epoch {
            self.pss_epoch = pss_epoch;
        }
        for s in slots {
            if let Some(mut old_share) = self.slots.insert((s.bucket_id, s.slot_id), s.share_i) {
                zeroize_u128(&mut old_share);
            }
        }
        self.maybe_compact()?;
        Ok(())
    }

    /// Retrieve a persisted single-share slot by `(bucket_id, slot_id)`.
    pub fn get_slot(&self, bucket_id: u32, slot_id: u32) -> Option<PersistedSingleShareSlot> {
        self.slots
            .get(&(bucket_id, slot_id))
            .map(|&share_i| PersistedSingleShareSlot {
                bucket_id,
                slot_id,
                share_i,
            })
    }

    /// Return all persisted single-share slots ordered deterministically by `(bucket_id, slot_id)`.
    pub fn all_slots(&self) -> Vec<PersistedSingleShareSlot> {
        self.slots
            .iter()
            .map(|(&(bucket_id, slot_id), &share_i)| PersistedSingleShareSlot {
                bucket_id,
                slot_id,
                share_i,
            })
            .collect()
    }

    /// Persist a Herzberg-recovered single share into `(bucket_id, slot_id)` at an explicit
    /// `pss_epoch`, rejecting stale `pss_epoch < self.bucket_pss_epoch(bucket_id)` (`M-07`).
    pub fn apply_recovered_slot(
        &mut self,
        bucket_id: u32,
        slot_id: u32,
        pss_epoch: u64,
        recovered_share: u128,
    ) -> Result<(), VaultRecoveryError> {
        let min_epoch = self.bucket_pss_epoch(bucket_id);
        if pss_epoch < min_epoch {
            return Err(VaultRecoveryError::InvalidParameters(format!(
                "stale recovered share pss_epoch {pss_epoch} < current bucket {bucket_id} epoch {min_epoch}"
            )));
        }
        let slot = PersistedSingleShareSlot::new(bucket_id, slot_id, recovered_share)?;
        self.put_slots_batch(bucket_id, pss_epoch, &[slot])
    }

    /// Force an atomic snapshot checkpoint (rotating the storage CW-MAC evaluation key `r`
    /// and resetting the WAL).
    ///
    /// M-13: Fails closed if populated buckets are at mixed PSS epochs so a single snapshot
    /// `pss_epoch` can NEVER collapse incompatible Shamir polynomials under one epoch label!
    pub fn checkpoint(&mut self) -> Result<(), VaultRecoveryError> {
        if !self.has_uniform_pss_epoch() {
            return Err(VaultRecoveryError::InvalidParameters(
                "cannot checkpoint SingleShareVault while buckets have mixed PSS epochs".into(),
            ));
        }
        let snap = ZeroizingSnapshot(self.build_snapshot());
        self.chain_store.save_snapshot(&snap.0)?;
        Ok(())
    }

    fn maybe_compact(&mut self) -> Result<(), VaultRecoveryError> {
        if self.has_uniform_pss_epoch()
            && (self.chain_store.wal_record_count() as usize) >= self.compact_threshold
        {
            let snap = ZeroizingSnapshot(self.build_snapshot());
            self.chain_store
                .compact_if_needed(&snap.0, self.compact_threshold)?;
        }
        Ok(())
    }

    fn build_snapshot(&self) -> PersistedChainSnapshot {
        let shielded_slots = self
            .slots
            .iter()
            .map(|(&(bucket_id, slot_id), &share_i)| PersistedShieldedSlot {
                bucket_id,
                slot_id,
                shares: vec![share_i],
            })
            .collect();

        PersistedChainSnapshot {
            version: SNAPSHOT_FORMAT_VERSION,
            pss_epoch: self.pss_epoch,
            shielded_slots,
            validators: vec![PersistedValidatorVault {
                validator_id: self.validator_x,
                bond: 0,
                reward_balance: 0,
                status_code: 1,
                missed_epochs: 0,
            }],
            ..PersistedChainSnapshot::default()
        }
    }
}

impl Drop for SingleShareVault {
    fn drop(&mut self) {
        for share in self.slots.values_mut() {
            zeroize_u128(share);
        }
        self.slots.clear();
    }
}

impl fmt::Debug for SingleShareVault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SingleShareVault")
            .field("vault_dir", &self.vault_dir)
            .field("validator_x", &self.validator_x)
            .field("pss_epoch", &self.pss_epoch)
            .field("diversity", &self.diversity)
            .field("slot_count", &self.slots.len())
            .field("remaining_recovery_pads", &self.pad_book.remaining())
            .field("slots", &"[REDACTED]")
            .finish()
    }
}

fn extract_strict_single_share(
    slot: &PersistedShieldedSlot,
) -> Result<PersistedSingleShareSlot, VaultRecoveryError> {
    if slot.shares.len() != 1 {
        return Err(VaultRecoveryError::SingleShareInvariantViolation(format!(
            "slot ({}, {}) contains {} shares (single-share vault strictly requires exactly 1)",
            slot.bucket_id,
            slot.slot_id,
            slot.shares.len()
        )));
    }
    PersistedSingleShareSlot::new(slot.bucket_id, slot.slot_id, slot.shares[0])
}

// =============================================================================
// Herzberg Zero-Reconstruction Share Recovery over F_(2^127 - 1)
// =============================================================================

/// Result of Byzantine-resilient Herzberg share recovery (redacts `recovered_share` in `Debug`
/// and volatile-zeroizes it on `Drop`, L-08).
#[derive(Clone, PartialEq, Eq)]
pub struct ByzantineRecoveryResult {
    /// Exact recovered share `P(target_x)` in `F_(2^127 - 1)` (0 bits of `P(0)` revealed).
    pub recovered_share: u128,
    /// Evaluation coordinates of all helpers consistent with the unique degree-`(t - 1)` polynomial.
    pub honest_helper_xs: Vec<u64>,
    /// Evaluation coordinates of helpers whose blinded shares were detected as corrupted/Byzantine.
    pub byzantine_helper_xs: Vec<u64>,
}

impl fmt::Debug for ByzantineRecoveryResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ByzantineRecoveryResult")
            .field("recovered_share", &"<redacted>")
            .field("honest_helper_xs", &self.honest_helper_xs)
            .field("byzantine_helper_xs", &self.byzantine_helper_xs)
            .finish()
    }
}

impl Drop for ByzantineRecoveryResult {
    fn drop(&mut self) {
        zeroize_u128(&mut self.recovered_share);
    }
}

/// Sample a random degree-`(threshold - 1)` blinding polynomial `delta(X)` over `F_(2^127 - 1)`
/// strictly constrained to `delta(target_x) = 0`, and evaluate it at every helper coordinate `x_j`.
///
/// One helper's verifiable bivariate Herzberg blinding row polynomial `f_{k,j}(X) = B_k(X, x_j)`
/// of degree `<= threshold - 1` satisfying `f_{k,j}(target_x) == 0` and pairwise symmetry
/// `f_{k,j}(x_i) == f_{k,i}(x_j)` (C-16).
///
/// Redacted in `Debug` and volatile-zeroized on `Drop`.
#[derive(Clone, PartialEq, Eq)]
pub struct BivariateBlindingRow {
    pub dealer_x: u64,
    pub recipient_x: u64,
    pub row_coeffs: Vec<u128>,
    /// Pairwise channel authentication tag keyed exclusively between `(dealer_x, recipient_x)`
    /// binding `(round_id, dealer_x, recipient_x, row_coeffs)` (closing H-04 unauthenticated row
    /// squatting).
    pub auth_tag: [u8; 32],
}

impl BivariateBlindingRow {
    /// Evaluate `f_{k,j}(x) mod PRIME_P`.
    #[inline]
    pub fn eval_at(&self, x: u128) -> u128 {
        eval_poly_horner(&self.row_coeffs, x)
    }

    /// Extract this helper's univariate blind `delta_k(x_j) = B_k(0, x_j) = f_{k,j}(0)`.
    #[inline]
    pub fn blind_at_zero(&self) -> u128 {
        self.row_coeffs.first().copied().unwrap_or(0)
    }

    fn compute_auth_tag(&self, pairwise_key: &[u8; 32], round_id: u64) -> [u8; 32] {
        let mut msg = Vec::with_capacity(32 + 8 * 4 + self.row_coeffs.len() * 16);
        msg.extend_from_slice(pairwise_key);
        msg.extend_from_slice(&round_id.to_le_bytes());
        msg.extend_from_slice(&self.dealer_x.to_le_bytes());
        msg.extend_from_slice(&self.recipient_x.to_le_bytes());
        msg.extend_from_slice(&(self.row_coeffs.len() as u64).to_le_bytes());
        for &c in &self.row_coeffs {
            msg.extend_from_slice(&c.to_le_bytes());
        }
        let tag = sha3_256_domain(b"VRNM_HERZBERG_ROW_V1", &msg);
        crate::field::zeroize_slice(&mut msg);
        tag
    }

    /// Authenticate this row under the pairwise secret key shared strictly between
    /// `(self.dealer_x, self.recipient_x)` for `round_id` (H-04).
    pub fn authenticate(&mut self, pairwise_key: &[u8; 32], round_id: u64) {
        self.auth_tag = self.compute_auth_tag(pairwise_key, round_id);
    }

    /// Verify sender authenticity of this row in constant time against the pairwise secret key
    /// shared strictly between `(self.dealer_x, self.recipient_x)` for `round_id` (H-04).
    pub fn verify_auth(&self, pairwise_key: &[u8; 32], round_id: u64) -> bool {
        let mut expected = self.compute_auth_tag(pairwise_key, round_id);
        let ok = ct_eq_bytes(&self.auth_tag, &expected);
        crate::field::zeroize_slice(&mut expected);
        ok
    }

    /// Structural polynomial equivalence ignoring pairwise transport `auth_tag`.
    #[inline]
    fn same_poly(&self, other: &Self) -> bool {
        self.dealer_x == other.dealer_x
            && self.recipient_x == other.recipient_x
            && self.row_coeffs == other.row_coeffs
    }
}

impl fmt::Debug for BivariateBlindingRow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BivariateBlindingRow")
            .field("dealer_x", &self.dealer_x)
            .field("recipient_x", &self.recipient_x)
            .field("degree", &self.row_coeffs.len().saturating_sub(1))
            .field("row_coeffs", &"[REDACTED]")
            .finish()
    }
}

impl Drop for BivariateBlindingRow {
    fn drop(&mut self) {
        for c in &mut self.row_coeffs {
            zeroize_u128(c);
        }
    }
}

/// Output of a verified bivariate Herzberg blinding round separating honest and Byzantine dealers.
#[derive(Debug)]
pub struct VerifiedBivariateBlinding {
    /// For each helper index `j`, the list of verified `BivariateBlindingRow`s from qualified dealers.
    pub per_helper_rows: Vec<Vec<BivariateBlindingRow>>,
    pub qualified_dealers: Vec<u64>,
    pub disqualified_dealers: Vec<u64>,
}

/// Verifiable bivariate Herzberg blinding generator (C-16):
///
/// Samples a uniform random symmetric bivariate polynomial `Q(X, Y)` of degree `<= threshold - 2`
/// in each variable, defines `B_k(X, Y) = (X - target_x) * (Y - target_x) * Q(X, Y)` (which is
/// identically symmetric, has degree `<= threshold - 1` in each variable, vanishes on `X = target_x`
/// and `Y = target_x`, and has uniform random `B_k(0, 0)`), and emits the row polynomial
/// `f_{k,j}(X) = B_k(X, x_j)` for every helper `x_j in helper_xs`.
pub fn prepare_recovery_blinding(
    dealer_x: u64,
    target_x: u64,
    helper_xs: &[u64],
    threshold: usize,
) -> Result<Vec<BivariateBlindingRow>, VaultRecoveryError> {
    validate_recovery_coordinates(target_x, helper_xs, threshold)?;
    if dealer_x == 0 || dealer_x == target_x {
        return Err(VaultRecoveryError::InvalidParameters(
            "dealer_x must be non-zero and distinct from target_x".into(),
        ));
    }

    // Build symmetric matrix Q[a][b] = Q[b][a] for 0 <= a, b < threshold - 1.
    let q_dim = threshold - 1;
    let mut q_mat = vec![vec![0u128; q_dim]; q_dim];
    for a in 0..q_dim {
        for b in a..q_dim {
            let v = random_field_elem();
            q_mat[a][b] = v;
            q_mat[b][a] = v;
        }
    }

    // Multiply by (X - target_x) * (Y - target_x) to form symmetric B[a][b] for 0 <= a, b < threshold.
    let xr = target_x as u128;
    let neg_xr = sub_mod(0, xr);
    let mut tmp = vec![vec![0u128; q_dim]; threshold];
    for a in 0..q_dim {
        for b in 0..q_dim {
            let qab = q_mat[a][b];
            tmp[a][b] = add_mod(tmp[a][b], mul_mod(neg_xr, qab));
            tmp[a + 1][b] = add_mod(tmp[a + 1][b], qab);
        }
    }
    let mut b_mat = vec![vec![0u128; threshold]; threshold];
    for a in 0..threshold {
        for b in 0..q_dim {
            let tab = tmp[a][b];
            b_mat[a][b] = add_mod(b_mat[a][b], mul_mod(neg_xr, tab));
            b_mat[a][b + 1] = add_mod(b_mat[a][b + 1], tab);
        }
    }

    // Evaluate row polynomial f_{k,j}(X) = B_k(X, x_j) for each helper x_j.
    let mut rows = Vec::with_capacity(helper_xs.len());
    for &xj in helper_xs {
        let mut row_coeffs = vec![0u128; threshold];
        for a in 0..threshold {
            row_coeffs[a] = eval_poly_horner(&b_mat[a], xj as u128);
        }
        let check_at_target = eval_poly_horner(&row_coeffs, xr);
        debug_assert_eq!(check_at_target, 0);
        if check_at_target != 0 {
            for row in &mut q_mat {
                for c in row {
                    zeroize_u128(c);
                }
            }
            for row in &mut tmp {
                for c in row {
                    zeroize_u128(c);
                }
            }
            for row in &mut b_mat {
                for c in row {
                    zeroize_u128(c);
                }
            }
            return Err(VaultRecoveryError::InvalidParameters(
                "internal bivariate blinding failed B(target_x, x_j) == 0 invariant".into(),
            ));
        }
        rows.push(BivariateBlindingRow {
            dealer_x,
            recipient_x: xj,
            row_coeffs,
            auth_tag: [0u8; 32],
        });
    }

    for row in &mut q_mat {
        for c in row {
            zeroize_u128(c);
        }
    }
    for row in &mut tmp {
        for c in row {
            zeroize_u128(c);
        }
    }
    for row in &mut b_mat {
        for c in row {
            zeroize_u128(c);
        }
    }

    Ok(rows)
}

/// Pairwise-authenticated bivariate Herzberg blinding generator (H-04 / C-03):
/// generates symmetric rows via [`prepare_recovery_blinding`] and authenticates each row
/// `(dealer_x -> recipient_x)` with the isolated pairwise key `dealer_pairwise_keys[&recipient_x]`.
pub fn prepare_authenticated_recovery_blinding(
    dealer_x: u64,
    target_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    dealer_pairwise_keys: &BTreeMap<u64, [u8; 32]>,
) -> Result<Vec<BivariateBlindingRow>, VaultRecoveryError> {
    let mut rows = prepare_recovery_blinding(dealer_x, target_x, helper_xs, threshold)?;
    for row in &mut rows {
        let Some(k) = dealer_pairwise_keys.get(&row.recipient_x) else {
            return Err(VaultRecoveryError::InvalidParameters(
                "missing pairwise channel key for blinding row recipient".into(),
            ));
        };
        row.authenticate(k, round_id);
    }
    Ok(rows)
}

/// Simulation/devnet-only centralized verifier for bivariate Herzberg blinding rows (C-16, M-09).
///
/// SECURITY (M-09): Calling this helper in production centralizes every helper's private blind
/// `f_{k,j}(0)` in one process, breaking Herzberg zero-reconstruction secrecy if invoked by a
/// coordinator or receiver. On `feature = "mainnet"`, this function fails closed; production
/// deployments MUST use the decentralized per-helper protocol
/// (`emit_authenticated_peer_cross_evaluations` + `emit_blinding_complaints` +
/// `answer_blinding_complaints` + `resolve_distributed_blinding_round`).
pub fn verify_bivariate_blinding_round(
    target_x: u64,
    helper_xs: &[u64],
    threshold: usize,
    dealer_rows: &[Vec<BivariateBlindingRow>],
) -> Result<VerifiedBivariateBlinding, VaultRecoveryError> {
    if cfg!(feature = "mainnet") {
        return Err(VaultRecoveryError::InvalidParameters(
            "verify_bivariate_blinding_round centralizes private helper blinds and is forbidden on mainnet; use distributed Herzberg blinding API (M-09)".into(),
        ));
    }
    validate_recovery_coordinates(target_x, helper_xs, threshold)?;
    let m = helper_xs.len();
    let xr = target_x as u128;

    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let mut seen_dealers: BTreeSet<u64> = BTreeSet::new();
    let mut per_helper_rows: Vec<Vec<BivariateBlindingRow>> =
        (0..m).map(|_| Vec::with_capacity(dealer_rows.len())).collect();
    let mut qualified_dealers = Vec::new();
    let mut disqualified_dealers = Vec::new();

    let mut disqualified_set: BTreeSet<u64> = BTreeSet::new();
    for rows in dealer_rows {
        let Some(first) = rows.first() else {
            continue;
        };
        let dealer_x = first.dealer_x;
        // H-11 / C-10: Validate the ENTIRE submission BEFORE inserting `dealer_x` into
        // `seen_dealers` so a spoofed 1-row malformed submission can NEVER squat on an honest
        // helper's `dealer_x` and DoS recovery!
        let eligible_dealer = dealer_x != 0
            && dealer_x != target_x
            && helper_set.contains(&dealer_x)
            && !seen_dealers.contains(&dealer_x);
        let mut valid = rows.len() == m && eligible_dealer;

        if valid {
            for (j, row) in rows.iter().enumerate() {
                if row.dealer_x != dealer_x
                    || row.recipient_x != helper_xs[j]
                    || row.row_coeffs.len() != threshold
                    || row.row_coeffs.iter().any(|&c| c >= PRIME_P)
                {
                    valid = false;
                    break;
                }
                if row.eval_at(xr) != 0 {
                    valid = false;
                    break;
                }
            }
        }
        if valid {
            'pair_check: for i in 0..m {
                for j in (i + 1)..m {
                    let lhs = rows[j].eval_at(helper_xs[i] as u128);
                    let rhs = rows[i].eval_at(helper_xs[j] as u128);
                    if lhs != rhs {
                        valid = false;
                        break 'pair_check;
                    }
                }
            }
        }

        if valid {
            seen_dealers.insert(dealer_x);
            disqualified_set.remove(&dealer_x);
            qualified_dealers.push(dealer_x);
            for (j, row) in rows.iter().enumerate() {
                per_helper_rows[j].push(row.clone());
            }
        } else if !seen_dealers.contains(&dealer_x) {
            disqualified_set.insert(dealer_x);
        }
    }
    disqualified_dealers.extend(disqualified_set);

    // C-10: Require at least `threshold` distinct qualified dealers so `< threshold` colluding
    // adversaries can NEVER know every blinding polynomial and subtract them to extract `P(0)`!
    if qualified_dealers.len() < threshold {
        return Err(VaultRecoveryError::ByzantineRecoveryFailed {
            total_helpers: m,
            threshold,
        });
    }

    Ok(VerifiedBivariateBlinding {
        per_helper_rows,
        qualified_dealers,
        disqualified_dealers,
    })
}

/// Single scalar peer cross-evaluation `f_{dealer_x, from_helper_x}(to_helper_x)` exchanged
/// directly between helper validators during distributed Herzberg bivariate blinding (`H-06`, `H-04`).
///
/// Sending ONLY the single intersection scalar `f_{k,i}(x_j)` to helper `j` leaks 0 bits of
/// helper `i`'s blinding polynomial `f_{k,i}(X)` or `f_{k,i}(0)` (because helper `j` already knows
/// `f_{k,j}(x_i) == f_{k,i}(x_j)` for any honest symmetric dealer `k`), eliminating the
/// centralized privacy-vs-integrity catch-22!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeerCrossEvaluation {
    pub dealer_x: u64,
    pub from_helper_x: u64,
    pub to_helper_x: u64,
    pub eval_value: u128,
    /// Sender-authenticated MAC binding `(round_id, dealer_x, from_helper_x, to_helper_x, eval_value)`.
    pub auth_tag: [u8; 32],
}

impl PeerCrossEvaluation {
    fn compute_auth_tag(&self, auth_key: &[u8; 32], round_id: u64) -> [u8; 32] {
        let mut msg = [0u8; 32 + 8 * 4 + 16];
        msg[0..32].copy_from_slice(auth_key);
        msg[32..40].copy_from_slice(&round_id.to_le_bytes());
        msg[40..48].copy_from_slice(&self.dealer_x.to_le_bytes());
        msg[48..56].copy_from_slice(&self.from_helper_x.to_le_bytes());
        msg[56..64].copy_from_slice(&self.to_helper_x.to_le_bytes());
        msg[64..80].copy_from_slice(&self.eval_value.to_le_bytes());
        let tag = sha3_256_domain(b"VRNM_HERZBERG_XEVAL_V1", &msg);
        crate::field::zeroize_slice(&mut msg);
        tag
    }

    /// Authenticate this cross-evaluation with `from_helper_x`'s key for `round_id` (H-04).
    pub fn authenticate(&mut self, auth_key: &[u8; 32], round_id: u64) {
        self.auth_tag = self.compute_auth_tag(auth_key, round_id);
    }

    /// Verify sender authenticity in constant time against `auth_key` and `round_id` (H-04).
    pub fn verify_auth(&self, auth_key: &[u8; 32], round_id: u64) -> bool {
        let mut expected = self.compute_auth_tag(auth_key, round_id);
        let ok = ct_eq_bytes(&self.auth_tag, &expected);
        crate::field::zeroize_slice(&mut expected);
        ok
    }
}

/// Non-repudiably signed broadcast complaint emitted by a helper during distributed Herzberg
/// blinding (C-03 / H-04). Signed with the accuser's private WOTS+ key so verifiers ONLY hold
/// public verification keys and a Byzantine helper can NEVER forge honest complaints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlindingComplaint {
    pub round_id: u64,
    pub dealer_x: u64,
    pub accuser_x: u64,
    /// `None` for malformed/missing row or `row(target_x) != 0`; `Some(peer_x)` for pairwise
    /// cross-evaluation disagreement against `peer_x`.
    pub peer_x: Option<u64>,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl BlindingComplaint {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut msg = Vec::with_capacity(28 + 8 * 3 + 1 + 8);
        msg.extend_from_slice(b"VRNM_HERZBERG_COMPLAINT_V2");
        msg.extend_from_slice(&self.round_id.to_le_bytes());
        msg.extend_from_slice(&self.dealer_x.to_le_bytes());
        msg.extend_from_slice(&self.accuser_x.to_le_bytes());
        if let Some(px) = self.peer_x {
            msg.push(1);
            msg.extend_from_slice(&px.to_le_bytes());
        } else {
            msg.push(0);
            msg.extend_from_slice(&0u64.to_le_bytes());
        }
        msg
    }

    pub fn new_signed(
        round_id: u64,
        dealer_x: u64,
        accuser_x: u64,
        peer_x: Option<u64>,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let mut c = Self {
            round_id,
            dealer_x,
            accuser_x,
            peer_x,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: accuser_x,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = c.sign_bytes();
        c.sig = signer.sign_message(&msg);
        c
    }

    pub fn verify_auth(
        &self,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> bool {
        if self.sig.validator_id != self.accuser_x {
            return false;
        }
        let msg = self.sign_bytes();
        verifier.verify_validator_vote_non_repudiable(self.accuser_x, &msg, &self.sig)
    }
}

/// Non-repudiably signed broadcast dealer resolution answering a [`BlindingComplaint`] (C-03 / H-04).
/// Signed with the dealer's private WOTS+ key so a Byzantine helper can NEVER forge invalid
/// resolutions in an honest dealer's name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlindingResolution {
    pub round_id: u64,
    pub dealer_x: u64,
    pub target_helper_x: u64,
    pub resolved_row: BivariateBlindingRow,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl BlindingResolution {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut msg = Vec::with_capacity(26 + 8 * 6 + self.resolved_row.row_coeffs.len() * 16);
        msg.extend_from_slice(b"VRNM_HERZBERG_RESOLVE_V2");
        msg.extend_from_slice(&self.round_id.to_le_bytes());
        msg.extend_from_slice(&self.dealer_x.to_le_bytes());
        msg.extend_from_slice(&self.target_helper_x.to_le_bytes());
        msg.extend_from_slice(&self.resolved_row.dealer_x.to_le_bytes());
        msg.extend_from_slice(&self.resolved_row.recipient_x.to_le_bytes());
        msg.extend_from_slice(&(self.resolved_row.row_coeffs.len() as u64).to_le_bytes());
        for &c in &self.resolved_row.row_coeffs {
            msg.extend_from_slice(&c.to_le_bytes());
        }
        msg
    }

    pub fn new_signed(
        round_id: u64,
        dealer_x: u64,
        target_helper_x: u64,
        mut resolved_row: BivariateBlindingRow,
        dealer_signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        // Strip pairwise transport MAC before public broadcast.
        resolved_row.auth_tag = [0u8; 32];
        let mut r = Self {
            round_id,
            dealer_x,
            target_helper_x,
            resolved_row,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: dealer_x,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = r.sign_bytes();
        r.sig = dealer_signer.sign_message(&msg);
        r
    }

    pub fn verify_auth(
        &self,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> bool {
        if self.sig.validator_id != self.dealer_x {
            return false;
        }
        let msg = self.sign_bytes();
        verifier.verify_validator_vote_non_repudiable(self.dealer_x, &msg, &self.sig)
    }

    /// Canonical domain-separated digest of `resolved_row` bound into second-round
    /// [`BlindingResolutionVote`]s (`C-06`).
    pub fn row_digest(&self) -> [u8; 32] {
        let mut msg = Vec::with_capacity(32 + 8 * 3 + self.resolved_row.row_coeffs.len() * 16);
        msg.extend_from_slice(b"VRNM_HERZBERG_RES_ROW_V1");
        msg.extend_from_slice(&self.round_id.to_le_bytes());
        msg.extend_from_slice(&self.dealer_x.to_le_bytes());
        msg.extend_from_slice(&self.target_helper_x.to_le_bytes());
        msg.extend_from_slice(&(self.resolved_row.row_coeffs.len() as u64).to_le_bytes());
        for &c in &self.resolved_row.row_coeffs {
            msg.extend_from_slice(&c.to_le_bytes());
        }
        sha3_256_domain(b"VRNM_HERZBERG_RES_ROW_DIGEST_V1", &msg)
    }
}

/// Second-round non-repudiably signed broadcast consensus vote cast by `voter_x` on a dealer's
/// [`BlindingResolution`] (`C-06`).
///
/// Prevents a single Byzantine dealer from broadcasting a partially-consistent resolution matching
/// only `t - 2` honest helpers and splitting the honest committee's qualified dealer set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlindingResolutionVote {
    pub round_id: u64,
    pub dealer_x: u64,
    pub target_helper_x: u64,
    pub row_digest: [u8; 32],
    pub voter_x: u64,
    pub approve: bool,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl BlindingResolutionVote {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut msg = Vec::with_capacity(32 + 8 * 4 + 32 + 1);
        msg.extend_from_slice(b"VRNM_HERZBERG_RES_VOTE_V1");
        msg.extend_from_slice(&self.round_id.to_le_bytes());
        msg.extend_from_slice(&self.dealer_x.to_le_bytes());
        msg.extend_from_slice(&self.target_helper_x.to_le_bytes());
        msg.extend_from_slice(&self.row_digest);
        msg.extend_from_slice(&self.voter_x.to_le_bytes());
        msg.push(u8::from(self.approve));
        msg
    }

    pub fn new_signed(
        round_id: u64,
        dealer_x: u64,
        target_helper_x: u64,
        row_digest: [u8; 32],
        voter_x: u64,
        approve: bool,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let mut v = Self {
            round_id,
            dealer_x,
            target_helper_x,
            row_digest,
            voter_x,
            approve,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: voter_x,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = v.sign_bytes();
        v.sig = signer.sign_message(&msg);
        v
    }

    pub fn verify_auth(
        &self,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> bool {
        if self.sig.validator_id != self.voter_x {
            return false;
        }
        let msg = self.sign_bytes();
        verifier.verify_validator_vote_non_repudiable(self.voter_x, &msg, &self.sig)
    }
}

/// Zero-leakage, dealer-signed cross-point resolution for a pairwise mismatch
/// [`BlindingComplaint`] (`peer_x == Some(px)`), revealing ONLY the single disputed scalar
/// `B_dealer(x_accuser, x_peer)` (0 bits of `delta_dealer(Y) = B_dealer(0, Y)` leaked; `H-08`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairwiseBlindingResolution {
    pub round_id: u64,
    pub dealer_x: u64,
    pub accuser_x: u64,
    pub peer_x: u64,
    pub cross_value: u128,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl PairwiseBlindingResolution {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut msg = Vec::with_capacity(32 + 8 * 4 + 16);
        msg.extend_from_slice(b"VRNM_HERZBERG_PW_RES_V1");
        msg.extend_from_slice(&self.round_id.to_le_bytes());
        msg.extend_from_slice(&self.dealer_x.to_le_bytes());
        msg.extend_from_slice(&self.accuser_x.to_le_bytes());
        msg.extend_from_slice(&self.peer_x.to_le_bytes());
        msg.extend_from_slice(&self.cross_value.to_le_bytes());
        msg
    }

    pub fn new_signed(
        round_id: u64,
        dealer_x: u64,
        accuser_x: u64,
        peer_x: u64,
        cross_value: u128,
        dealer_signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let mut r = Self {
            round_id,
            dealer_x,
            accuser_x,
            peer_x,
            cross_value,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: dealer_x,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = r.sign_bytes();
        r.sig = dealer_signer.sign_message(&msg);
        r
    }

    pub fn verify_auth(
        &self,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> bool {
        if self.sig.validator_id != self.dealer_x {
            return false;
        }
        let msg = self.sign_bytes();
        verifier.verify_validator_vote_non_repudiable(self.dealer_x, &msg, &self.sig)
    }
}

/// Non-repudiably signed confirmation vote cast by `accuser_x` or `peer_x` on a
/// [`PairwiseBlindingResolution`] (`H-08`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairwiseBlindingVote {
    pub round_id: u64,
    pub dealer_x: u64,
    pub accuser_x: u64,
    pub peer_x: u64,
    pub cross_value: u128,
    pub voter_x: u64,
    pub valid: bool,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl PairwiseBlindingVote {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut msg = Vec::with_capacity(32 + 8 * 5 + 16 + 1);
        msg.extend_from_slice(b"VRNM_HERZBERG_PW_VOTE_V1");
        msg.extend_from_slice(&self.round_id.to_le_bytes());
        msg.extend_from_slice(&self.dealer_x.to_le_bytes());
        msg.extend_from_slice(&self.accuser_x.to_le_bytes());
        msg.extend_from_slice(&self.peer_x.to_le_bytes());
        msg.extend_from_slice(&self.cross_value.to_le_bytes());
        msg.extend_from_slice(&self.voter_x.to_le_bytes());
        msg.push(u8::from(self.valid));
        msg
    }

    pub fn new_signed(
        round_id: u64,
        dealer_x: u64,
        accuser_x: u64,
        peer_x: u64,
        cross_value: u128,
        voter_x: u64,
        valid: bool,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let mut v = Self {
            round_id,
            dealer_x,
            accuser_x,
            peer_x,
            cross_value,
            voter_x,
            valid,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: voter_x,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = v.sign_bytes();
        v.sig = signer.sign_message(&msg);
        v
    }

    pub fn verify_auth(
        &self,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> bool {
        if self.sig.validator_id != self.voter_x {
            return false;
        }
        let msg = self.sign_bytes();
        verifier.verify_validator_vote_non_repudiable(self.voter_x, &msg, &self.sig)
    }
}

/// Emit per-peer scalar cross-evaluations `f_{k, own_x}(peer_x)` from helper `own_x`'s private
/// received blinding rows (`H-06`, `H-04`). Helper `own_x` NEVER exposes its full `row_coeffs` or
/// `f_{k, own_x}(0)` to any peer or coordinator.
///
/// H-04 hardening: Malformed or non-canonical individual rows (`recipient_x != own_x`, empty
/// coefficients, or any coefficient `>= PRIME_P`) are quarantined/skipped individually rather than
/// aborting cross-evaluation generation for all honest dealers.
pub fn emit_peer_cross_evaluations(
    own_x: u64,
    helper_xs: &[u64],
    incoming_rows: &[BivariateBlindingRow],
) -> Result<Vec<PeerCrossEvaluation>, VaultRecoveryError> {
    if own_x == 0 || !helper_xs.contains(&own_x) {
        return Err(VaultRecoveryError::InvalidParameters(
            "emit_peer_cross_evaluations requires non-zero own_x present in helper_xs".into(),
        ));
    }
    let mut out = Vec::with_capacity(incoming_rows.len().saturating_mul(helper_xs.len()));
    for row in incoming_rows {
        if row.recipient_x != own_x
            || row.row_coeffs.is_empty()
            || row.row_coeffs.iter().any(|&c| c >= PRIME_P)
        {
            continue;
        }
        for &peer_x in helper_xs {
            if peer_x == own_x {
                continue;
            }
            out.push(PeerCrossEvaluation {
                dealer_x: row.dealer_x,
                from_helper_x: own_x,
                to_helper_x: peer_x,
                eval_value: row.eval_at(peer_x as u128),
                auth_tag: [0u8; 32],
            });
        }
    }
    Ok(out)
}

/// Collect pairwise-authenticated incoming rows for `own_x`, rejecting unauthenticated spoofed
/// rows BEFORE insertion so a Byzantine/network attacker can NEVER squat on an honest dealer's
/// slot (H-04). If a dealer authenticates two conflicting rows for `own_x`, that dealer's slot
/// is quarantined (`None`).
fn collect_authenticated_incoming_rows<'a>(
    own_x: u64,
    round_id: u64,
    helper_set: &BTreeSet<u64>,
    incoming_rows: &'a [BivariateBlindingRow],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
) -> BTreeMap<u64, Option<&'a BivariateBlindingRow>> {
    let mut row_by_dealer: BTreeMap<u64, Option<&'a BivariateBlindingRow>> = BTreeMap::new();
    for row in incoming_rows {
        if !helper_set.contains(&row.dealer_x) || row.recipient_x != own_x {
            continue;
        }
        let Some(dk) = pairwise_peer_keys.get(&row.dealer_x) else {
            continue;
        };
        if !row.verify_auth(dk, round_id) {
            // H-04: Unauthenticated row is dropped without squatting on dealer_x!
            continue;
        }
        row_by_dealer
            .entry(row.dealer_x)
            .and_modify(|slot| {
                if let Some(prev) = *slot
                    && !prev.same_poly(row)
                {
                    *slot = None;
                }
            })
            .or_insert(Some(row));
    }
    row_by_dealer
}

/// Emit pairwise-authenticated per-peer scalar cross-evaluations bound to `round_id` (C-03 / H-04).
///
/// `pairwise_peer_keys` contains ONLY `own_x`'s private pairwise keys `peer_x -> K_{own_x, peer_x}`
/// (shared strictly between `own_x` and `peer_x`, never known to any third helper). Only
/// pairwise-authenticated, canonical incoming rows are evaluated, and each outgoing cross-eval
/// `(own_x -> peer_x)` is MACed under `pairwise_peer_keys[&peer_x]`.
pub fn emit_authenticated_peer_cross_evaluations(
    own_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    incoming_rows: &[BivariateBlindingRow],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
) -> Result<Vec<PeerCrossEvaluation>, VaultRecoveryError> {
    if own_x == 0 || !helper_xs.contains(&own_x) {
        return Err(VaultRecoveryError::InvalidParameters(
            "emit_authenticated_peer_cross_evaluations requires non-zero own_x present in helper_xs"
                .into(),
        ));
    }
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let authed_rows = collect_authenticated_incoming_rows(
        own_x,
        round_id,
        &helper_set,
        incoming_rows,
        pairwise_peer_keys,
    );
    let mut out = Vec::with_capacity(authed_rows.len().saturating_mul(helper_xs.len()));
    for row in authed_rows.values().flatten() {
        if row.row_coeffs.is_empty() || row.row_coeffs.iter().any(|&c| c >= PRIME_P) {
            continue;
        }
        for &peer_x in helper_xs {
            if peer_x == own_x {
                continue;
            }
            let Some(peer_key) = pairwise_peer_keys.get(&peer_x) else {
                continue;
            };
            let mut ev = PeerCrossEvaluation {
                dealer_x: row.dealer_x,
                from_helper_x: own_x,
                to_helper_x: peer_x,
                eval_value: row.eval_at(peer_x as u128),
                auth_tag: [0u8; 32],
            };
            ev.authenticate(peer_key, round_id);
            out.push(ev);
        }
    }
    Ok(out)
}

/// Build a quarantined per-sender cross-evaluation map for `own_x` without aborting globally on
/// non-canonical scalars or unknown senders (H-04).
fn collect_quarantined_cross_map(
    own_x: u64,
    helper_set: &BTreeSet<u64>,
    peer_cross_evals: &[PeerCrossEvaluation],
    auth_ctx: Option<(u64, &BTreeMap<u64, [u8; 32]>)>,
) -> BTreeMap<(u64, u64), Option<u128>> {
    let mut cross_map: BTreeMap<(u64, u64), Option<u128>> = BTreeMap::new();
    for ev in peer_cross_evals {
        if ev.to_helper_x != own_x
            || !helper_set.contains(&ev.from_helper_x)
            || !helper_set.contains(&ev.dealer_x)
            || ev.from_helper_x == own_x
        {
            continue;
        }
        if let Some((round_id, keys)) = auth_ctx {
            let Some(k) = keys.get(&ev.from_helper_x) else {
                continue;
            };
            if !ev.verify_auth(k, round_id) {
                // Unauthenticated/spoofed cross-eval is dropped without poisoning the sender slot.
                continue;
            }
        }
        if ev.eval_value >= PRIME_P {
            // Quarantine non-canonical sender value for this (dealer, sender) pair without
            // globally aborting honest dealers (H-04).
            cross_map.insert((ev.dealer_x, ev.from_helper_x), None);
            continue;
        }
        cross_map
            .entry((ev.dealer_x, ev.from_helper_x))
            .and_modify(|slot| {
                if *slot != Some(ev.eval_value) {
                    *slot = None;
                }
            })
            .or_insert(Some(ev.eval_value));
    }
    cross_map
}

/// Emit non-repudiably signed [`BlindingComplaint`]s for any dealer whose authenticated row to
/// `own_x` is missing, structurally invalid, fails `f(target_x) == 0`, or disagrees with a
/// pairwise-authenticated peer's cross-evaluation (C-03 / H-04).
#[allow(clippy::too_many_arguments)]
pub fn emit_blinding_complaints(
    own_x: u64,
    target_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    peer_cross_evals: &[PeerCrossEvaluation],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
    own_signer: &crate::safety_finality::HashOtsValidatorKey,
) -> Result<Vec<BlindingComplaint>, VaultRecoveryError> {
    validate_recovery_coordinates(target_x, helper_xs, threshold)?;
    if own_x == 0 || own_x == target_x || !helper_xs.contains(&own_x) {
        return Err(VaultRecoveryError::InvalidParameters(
            "own_x must be a valid helper coordinate distinct from 0 and target_x".into(),
        ));
    }
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let xr = target_x as u128;
    let cross_map = collect_quarantined_cross_map(
        own_x,
        &helper_set,
        peer_cross_evals,
        Some((round_id, pairwise_peer_keys)),
    );

    // H-04: Authenticate every incoming row under pairwise key `K_{dealer_x, own_x}` BEFORE
    // inserting into `row_by_dealer`, so unauthenticated spoofed rows can NEVER squat!
    let row_by_dealer = collect_authenticated_incoming_rows(
        own_x,
        round_id,
        &helper_set,
        incoming_rows,
        pairwise_peer_keys,
    );

    let m = helper_xs.len();
    let f_max = (m - threshold) / 2;
    let required_peer_matches = (m - 1).saturating_sub(f_max);
    let mut complaints = Vec::new();
    for &dx in helper_xs {
        let Some(Some(row)) = row_by_dealer.get(&dx) else {
            complaints.push(BlindingComplaint::new_signed(
                round_id,
                dx,
                own_x,
                None,
                own_signer,
            ));
            continue;
        };
        let row_ok = row.row_coeffs.len() == threshold
            && row.row_coeffs.iter().all(|&c| c < PRIME_P)
            && row.eval_at(xr) == 0;
        if !row_ok {
            complaints.push(BlindingComplaint::new_signed(
                round_id,
                dx,
                own_x,
                None,
                own_signer,
            ));
            continue;
        }
        let mut matches = 0usize;
        let mut first_mismatch: Option<u64> = None;
        for &peer_x in helper_xs {
            if peer_x == own_x {
                continue;
            }
            let expected = row.eval_at(peer_x as u128);
            match cross_map.get(&(dx, peer_x)).copied().flatten() {
                Some(peer_val) if peer_val == expected => matches += 1,
                _ => {
                    // H-19: Never assign `peer_x == dx` to `first_mismatch` (pairwise dispute
                    // with the dealer itself would be unresolvable; emit `peer_x: None` direct
                    // complaint if no non-dealer peer mismatched).
                    if first_mismatch.is_none() && peer_x != dx {
                        first_mismatch = Some(peer_x);
                    }
                }
            }
        }
        if matches < required_peer_matches {
            complaints.push(BlindingComplaint::new_signed(
                round_id,
                dx,
                own_x,
                first_mismatch,
                own_signer,
            ));
        }
    }
    Ok(complaints)
}

/// Maximum number of public complaint resolution rows a dealer may broadcast without leaking
/// its univariate blinding polynomial `delta_k(Y) = B_k(0, Y)` (C-04).
///
/// Since `delta_k(Y)` has degree `<= threshold - 1` and a publicly known root at `Y = target_x`,
/// it has only `threshold - 1` remaining degrees of freedom. Publicly revealing `threshold - 1`
/// rows would completely determine `delta_k(Y)` and let the recovering node alone reconstruct
/// `P(0)`. Capping public complaint broadcasts strictly at `min(f_max, threshold - 2)` guarantees
/// at least one full field element of uniform secrecy even against `threshold - 1` complainants.
#[inline]
pub fn max_public_blinding_complaints(helper_count: usize, threshold: usize) -> usize {
    let f_max = helper_count.saturating_sub(threshold) / 2;
    f_max.min(threshold.saturating_sub(2))
}

/// Returns `true` iff full-row public escalation (`BlindingResolution`) is forbidden under
/// Byzantine faults for `(helper_count, threshold)` (`H-08`, `HIGH-19`, `R16 HIGH-08`).
#[inline]
fn is_full_row_escalation_forbidden(helper_count: usize, threshold: usize) -> bool {
    let f_max = helper_count.saturating_sub(threshold) / 2;
    f_max > 0
        && (threshold < 3
            || f_max > threshold.saturating_sub(2)
            || helper_count < threshold + 2 * f_max + 1)
}

/// Sealed witness produced by [`resolve_distributed_blinding_round_verified`] proving that every
/// qualified row for `own_x` was authenticated (either via pairwise channel MAC or via a
/// non-repudiably WOTS+-signed [`BlindingResolution`]) and passed Byzantine-tolerant symmetry
/// verification (H-09). Private fields prevent forging unverified rows into
/// [`compute_blinded_helper_share_from_resolved`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedBlindingRound {
    own_x: u64,
    target_x: u64,
    round_id: u64,
    threshold: usize,
    qualified_rows: Vec<BivariateBlindingRow>,
    disqualified_dealers: Vec<u64>,
}

impl ResolvedBlindingRound {
    #[inline]
    pub fn own_x(&self) -> u64 {
        self.own_x
    }

    #[inline]
    pub fn target_x(&self) -> u64 {
        self.target_x
    }

    #[inline]
    pub fn round_id(&self) -> u64 {
        self.round_id
    }

    #[inline]
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    #[inline]
    pub fn qualified_rows(&self) -> &[BivariateBlindingRow] {
        &self.qualified_rows
    }

    #[inline]
    pub fn disqualified_dealers(&self) -> &[u64] {
        &self.disqualified_dealers
    }
}

/// Answer non-repudiably signed direct broadcast [`BlindingComplaint`]s (`peer_x == None`)
/// directed at `dealer_x` by broadcasting the complainant's row signed with `dealer_signer`
/// (strictly capped at `min(f_max, threshold - 2)` rows so `delta_k(Y) = B_k(0, Y)` never leaks,
/// closing C-04, C-06, and H-08).
///
/// Self-complaints (`accuser_x == dealer_x`) are ignored (`C-06`), and pairwise cross-evaluation
/// complaints (`peer_x == Some(px)`) are answered via zero-leakage
/// [`answer_pairwise_blinding_complaints`] (`H-08`).
#[allow(clippy::too_many_arguments)]
pub fn answer_blinding_complaints(
    dealer_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    dealer_rows: &[BivariateBlindingRow],
    complaints: &[BlindingComplaint],
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    dealer_signer: &crate::safety_finality::HashOtsValidatorKey,
) -> Result<Vec<BlindingResolution>, VaultRecoveryError> {
    // R16 HIGH-08: NEVER emit signed full-row `BlindingResolution`s in forbidden-escalation
    // regimes (`m < t + 2*f_max + 1` or `f_max > t - 2` or `t < 3`); emitting one would either
    // leak `delta_k(Y)` or cause honest dealers to self-disqualify on a single Byzantine spammer!
    if is_full_row_escalation_forbidden(helper_xs.len(), threshold) {
        return Ok(Vec::new());
    }
    let m = helper_xs.len();
    let f_max = m.saturating_sub(threshold) / 2;
    let max_public = max_public_blinding_complaints(m, threshold);
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();

    // R16 HIGH-08: Identify proven Byzantine escalators (`> f_max` distinct dealers targeted by
    // direct complaints in the broadcast transcript) BEFORE signing any full-row resolution!
    let mut direct_dealers_by_accuser: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    let mut complainants = BTreeSet::new();
    for c in complaints {
        if c.round_id != round_id
            || c.accuser_x == c.dealer_x
            || matches!(c.peer_x, Some(px) if px != c.dealer_x)
            || !helper_set.contains(&c.dealer_x)
            || !helper_set.contains(&c.accuser_x)
        {
            continue;
        }
        if !c.verify_auth(verifier) {
            continue;
        }
        direct_dealers_by_accuser
            .entry(c.accuser_x)
            .or_default()
            .insert(c.dealer_x);
        if c.dealer_x == dealer_x {
            complainants.insert(c.accuser_x);
        }
    }
    if f_max > 0 {
        complainants.retain(|acc| {
            direct_dealers_by_accuser
                .get(acc)
                .map_or(true, |ds| ds.len() <= f_max)
        });
    }
    // C-04: Never publicly reveal > min(f_max, threshold - 2) rows. If more helpers complain,
    // broadcasting would leak `delta_k(Y)` completely (or the dealer is already disqualified).
    if complainants.len() > max_public {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(complainants.len());
    for target_h in complainants {
        if let Some(row) = dealer_rows
            .iter()
            .find(|r| r.dealer_x == dealer_x && r.recipient_x == target_h)
        {
            out.push(BlindingResolution::new_signed(
                round_id,
                dealer_x,
                target_h,
                row.clone(),
                dealer_signer,
            ));
        }
    }
    Ok(out)
}

/// Answer non-repudiably signed pairwise mismatch [`BlindingComplaint`]s (`peer_x == Some(px)`)
/// directed at `dealer_x` by publishing ONLY the single disputed cross-evaluation scalar
/// `B_dealer(x_accuser, x_peer)` (`H-08`).
///
/// Reveals 0 bits of `delta_dealer(Y) = B_dealer(0, Y)` and imposes NO `threshold - 2` cap on
/// pairwise complaints, neutralizing unverified complaint griefing at `t = 2` and `m >= 3t - 2`.
#[allow(clippy::too_many_arguments)]
pub fn answer_pairwise_blinding_complaints(
    dealer_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    dealer_rows: &[BivariateBlindingRow],
    complaints: &[BlindingComplaint],
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    dealer_signer: &crate::safety_finality::HashOtsValidatorKey,
) -> Result<Vec<PairwiseBlindingResolution>, VaultRecoveryError> {
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let mut pairs = BTreeSet::new();
    for c in complaints {
        let Some(px) = c.peer_x else {
            continue;
        };
        if c.round_id != round_id
            || c.dealer_x != dealer_x
            || c.accuser_x == dealer_x
            || px == c.accuser_x
            || px == dealer_x
            || !helper_set.contains(&c.accuser_x)
            || !helper_set.contains(&px)
        {
            continue;
        }
        if c.verify_auth(verifier) {
            pairs.insert((c.accuser_x, px));
        }
    }
    let mut out = Vec::with_capacity(pairs.len());
    for (acc_x, px) in pairs {
        if let Some(row) = dealer_rows
            .iter()
            .find(|r| r.dealer_x == dealer_x && r.recipient_x == acc_x)
        {
            let cross_value = row.eval_at(px as u128);
            out.push(PairwiseBlindingResolution::new_signed(
                round_id,
                dealer_x,
                acc_x,
                px,
                cross_value,
                dealer_signer,
            ));
        }
    }
    Ok(out)
}

/// R15 HIGH-11: Answer BOTH direct complaints (`peer_x == None` or `Some(dealer_x)`) AND
/// pairwise cross-evaluation disputes whose [`PairwiseBlindingResolution`] was rejected or left
/// unconfirmed by one or both participants (`full_row_escalation_forbidden == false` regimes).
///
/// Uses the exact same order-independent join-semilattice vote projection as
/// [`resolve_distributed_blinding_round_verified`] and strictly enforces the `max_public =
/// min(f_max, threshold - 2)` full-row disclosure cap so `delta_dealer(Y)` NEVER leaks.
#[allow(clippy::too_many_arguments)]
pub fn answer_escalated_pairwise_blinding_complaints(
    dealer_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    dealer_rows: &[BivariateBlindingRow],
    complaints: &[BlindingComplaint],
    pairwise_resolutions: &[PairwiseBlindingResolution],
    pairwise_votes: &[PairwiseBlindingVote],
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    dealer_signer: &crate::safety_finality::HashOtsValidatorKey,
) -> Result<Vec<BlindingResolution>, VaultRecoveryError> {
    // R16 HIGH-08: NEVER emit full-row escalations when full-row escalation is forbidden!
    if is_full_row_escalation_forbidden(helper_xs.len(), threshold) {
        return Ok(Vec::new());
    }
    let m = helper_xs.len();
    let f_max = m.saturating_sub(threshold) / 2;
    let max_public = max_public_blinding_complaints(m, threshold);
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();

    // Compute per-dealer required full-row targets across ALL dealers so proven `byzantine_escalators`
    // (`cnt > f_max`) are stripped identically to `resolve_distributed_blinding_round_verified`
    // BEFORE signing any full-row resolution (R16 HIGH-08).
    let mut direct_by_dealer: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    let mut pw_disputes_by_dealer: BTreeMap<u64, BTreeSet<(u64, u64)>> = BTreeMap::new();
    for c in complaints {
        if c.round_id != round_id
            || c.accuser_x == c.dealer_x
            || !helper_set.contains(&c.dealer_x)
            || !helper_set.contains(&c.accuser_x)
        {
            continue;
        }
        if !c.verify_auth(verifier) {
            continue;
        }
        match c.peer_x {
            None => {
                direct_by_dealer
                    .entry(c.dealer_x)
                    .or_default()
                    .insert(c.accuser_x);
            }
            Some(px) if px == c.dealer_x => {
                direct_by_dealer
                    .entry(c.dealer_x)
                    .or_default()
                    .insert(c.accuser_x);
            }
            Some(px) if px != c.accuser_x && helper_set.contains(&px) => {
                pw_disputes_by_dealer
                    .entry(c.dealer_x)
                    .or_default()
                    .insert((c.accuser_x, px));
            }
            _ => {}
        }
    }

    // Collect authenticated dealer-signed pairwise resolutions across all dealers.
    let mut pw_res_value: BTreeMap<(u64, u64, u64), Option<u128>> = BTreeMap::new();
    for pr in pairwise_resolutions {
        if pr.round_id != round_id
            || pr.accuser_x == pr.dealer_x
            || pr.peer_x == pr.dealer_x
            || pr.accuser_x == pr.peer_x
            || !helper_set.contains(&pr.dealer_x)
            || !helper_set.contains(&pr.accuser_x)
            || !helper_set.contains(&pr.peer_x)
            || pr.cross_value >= PRIME_P
        {
            continue;
        }
        if !pr.verify_auth(verifier) {
            continue;
        }
        match pw_res_value.get(&(pr.dealer_x, pr.accuser_x, pr.peer_x)) {
            None => {
                pw_res_value.insert((pr.dealer_x, pr.accuser_x, pr.peer_x), Some(pr.cross_value));
            }
            Some(Some(prev)) if *prev == pr.cross_value => {}
            _ => {
                pw_res_value.insert((pr.dealer_x, pr.accuser_x, pr.peer_x), None);
            }
        }
    }

    // Order-independent join-semilattice `(saw_true, saw_false)` per participant.
    let mut pw_vote_lat: BTreeMap<(u64, u64, u64, u128), ((bool, bool), (bool, bool))> =
        BTreeMap::new();
    for pv in pairwise_votes {
        if pv.round_id != round_id
            || pv.accuser_x == pv.dealer_x
            || pv.peer_x == pv.dealer_x
            || pv.accuser_x == pv.peer_x
            || (pv.voter_x != pv.accuser_x && pv.voter_x != pv.peer_x)
            || !helper_set.contains(&pv.dealer_x)
            || !helper_set.contains(&pv.accuser_x)
            || !helper_set.contains(&pv.peer_x)
        {
            continue;
        }
        if !pv.verify_auth(verifier) {
            continue;
        }
        let entry = pw_vote_lat
            .entry((pv.dealer_x, pv.accuser_x, pv.peer_x, pv.cross_value))
            .or_insert(((false, false), (false, false)));
        if pv.voter_x == pv.accuser_x {
            if pv.valid {
                entry.0.0 = true;
            } else {
                entry.0.1 = true;
            }
        } else if pv.voter_x == pv.peer_x {
            if pv.valid {
                entry.1.0 = true;
            } else {
                entry.1.1 = true;
            }
        }
    }
    let project = |(saw_true, saw_false): (bool, bool)| -> Option<bool> {
        if saw_true {
            Some(true)
        } else if saw_false {
            Some(false)
        } else {
            None
        }
    };

    let mut per_dealer_targets: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    for &dx in helper_xs {
        let mut req = direct_by_dealer.remove(&dx).unwrap_or_default();
        if let Some(pw_disputes) = pw_disputes_by_dealer.remove(&dx) {
            for (acc_x, px) in pw_disputes {
                let Some(Some(cv)) = pw_res_value.get(&(dx, acc_x, px)) else {
                    req.insert(acc_x);
                    req.insert(px);
                    continue;
                };
                let proj = pw_vote_lat
                    .get(&(dx, acc_x, px, *cv))
                    .map(|&(a, p)| (project(a), project(p)));
                match proj {
                    Some((Some(true), Some(true))) => {}
                    Some((Some(true), Some(false))) | Some((Some(true), None)) => {
                        req.insert(px);
                    }
                    Some((Some(false), Some(true))) | Some((None, Some(true))) => {
                        req.insert(acc_x);
                    }
                    _ => {
                        req.insert(acc_x);
                        req.insert(px);
                    }
                }
            }
        }
        per_dealer_targets.insert(dx, req);
    }

    let mut targets = per_dealer_targets.get(&dealer_x).cloned().unwrap_or_default();
    if f_max > 0 {
        let mut demand_count_by_helper: BTreeMap<u64, usize> = BTreeMap::new();
        for tset in per_dealer_targets.values() {
            for &h in tset {
                *demand_count_by_helper.entry(h).or_insert(0) += 1;
            }
        }
        targets.retain(|h| demand_count_by_helper.get(h).copied().unwrap_or(0) <= f_max);
    }

    if targets.len() > max_public {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(targets.len());
    for target_h in targets {
        if let Some(row) = dealer_rows
            .iter()
            .find(|r| r.dealer_x == dealer_x && r.recipient_x == target_h)
        {
            out.push(BlindingResolution::new_signed(
                round_id,
                dealer_x,
                target_h,
                row.clone(),
                dealer_signer,
            ));
        }
    }
    Ok(out)
}

/// Emit non-repudiably signed confirmation votes on broadcast [`PairwiseBlindingResolution`]s
/// involving `own_x` (`own_x == accuser_x` or `own_x == peer_x`) (`H-08`).
#[allow(clippy::too_many_arguments)]
pub fn emit_pairwise_blinding_votes(
    own_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    incoming_rows: &[BivariateBlindingRow],
    pairwise_resolutions: &[PairwiseBlindingResolution],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    own_signer: &crate::safety_finality::HashOtsValidatorKey,
) -> Result<Vec<PairwiseBlindingVote>, VaultRecoveryError> {
    if own_x == 0 || !helper_xs.contains(&own_x) {
        return Err(VaultRecoveryError::InvalidParameters(
            "emit_pairwise_blinding_votes requires own_x in helper_xs".into(),
        ));
    }
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let local_rows = collect_authenticated_incoming_rows(
        own_x,
        round_id,
        &helper_set,
        incoming_rows,
        pairwise_peer_keys,
    );
    let mut seen = BTreeSet::new();
    let mut votes = Vec::new();
    for res in pairwise_resolutions {
        if res.round_id != round_id
            || res.accuser_x == res.dealer_x
            || res.accuser_x == res.peer_x
            || res.peer_x == res.dealer_x
            || !helper_set.contains(&res.dealer_x)
            || !helper_set.contains(&res.accuser_x)
            || !helper_set.contains(&res.peer_x)
            || (own_x != res.accuser_x && own_x != res.peer_x)
        {
            continue;
        }
        if !res.verify_auth(verifier) {
            continue;
        }
        if !seen.insert((res.dealer_x, res.accuser_x, res.peer_x, res.cross_value)) {
            continue;
        }
        let other_x = if own_x == res.accuser_x {
            res.peer_x
        } else {
            res.accuser_x
        };
        let valid = res.cross_value < PRIME_P
            && matches!(
                local_rows.get(&res.dealer_x),
                Some(Some(row)) if row.eval_at(other_x as u128) == res.cross_value
            );
        votes.push(PairwiseBlindingVote::new_signed(
            round_id,
            res.dealer_x,
            res.accuser_x,
            res.peer_x,
            res.cross_value,
            own_x,
            valid,
            own_signer,
        ));
    }
    Ok(votes)
}

/// Emit second-round non-repudiably signed broadcast [`BlindingResolutionVote`]s verifying each
/// dealer's [`BlindingResolution`] against `own_x`'s private authenticated row (`C-06`).
#[allow(clippy::too_many_arguments)]
pub fn emit_blinding_resolution_votes(
    own_x: u64,
    target_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    resolutions: &[BlindingResolution],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    own_signer: &crate::safety_finality::HashOtsValidatorKey,
) -> Result<Vec<BlindingResolutionVote>, VaultRecoveryError> {
    validate_recovery_coordinates(target_x, helper_xs, threshold)?;
    if own_x == 0 || own_x == target_x || !helper_xs.contains(&own_x) {
        return Err(VaultRecoveryError::InvalidParameters(
            "emit_blinding_resolution_votes requires own_x in helper_xs".into(),
        ));
    }
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let xr = target_x as u128;
    let local_rows = collect_authenticated_incoming_rows(
        own_x,
        round_id,
        &helper_set,
        incoming_rows,
        pairwise_peer_keys,
    );
    let mut seen = BTreeSet::new();
    let mut votes = Vec::new();
    for res in resolutions {
        if res.round_id != round_id
            || res.target_helper_x == res.dealer_x
            || res.target_helper_x == own_x
            || res.dealer_x == own_x
            || !helper_set.contains(&res.dealer_x)
            || !helper_set.contains(&res.target_helper_x)
        {
            continue;
        }
        if !res.verify_auth(verifier) {
            continue;
        }
        let digest = res.row_digest();
        if !seen.insert((res.dealer_x, res.target_helper_x, digest)) {
            continue;
        }
        // Only helpers holding a local authenticated row for `res.dealer_x` can vote on consistency.
        let Some(Some(local_row)) = local_rows.get(&res.dealer_x) else {
            continue;
        };
        let row = &res.resolved_row;
        let row_ok = row.dealer_x == res.dealer_x
            && row.recipient_x == res.target_helper_x
            && row.row_coeffs.len() == threshold
            && row.row_coeffs.iter().all(|&c| c < PRIME_P)
            && row.eval_at(xr) == 0;
        let approve =
            row_ok && local_row.eval_at(res.target_helper_x as u128) == row.eval_at(own_x as u128);
        votes.push(BlindingResolutionVote::new_signed(
            round_id,
            res.dealer_x,
            res.target_helper_x,
            digest,
            own_x,
            approve,
            own_signer,
        ));
    }
    Ok(votes)
}

/// Deterministic BGW/Herzberg distributed blinding round resolution returning a sealed
/// [`ResolvedBlindingRound`] witness consumable directly on mainnet by
/// [`compute_blinded_helper_share_from_resolved`] (`C-03`, `C-04`, `C-06`, `H-04`, `H-08`, `H-09`).
///
/// Enforces:
/// - Self-complaints (`accuser_x == dealer_x`) and self-resolutions are ignored (`C-06`).
/// - Pairwise mismatch complaints (`peer_x == Some(px)`) are resolved via zero-leakage
///   [`PairwiseBlindingResolution`] + [`PairwiseBlindingVote`] without counting against `max_public` (`H-08`).
/// - Full-row public escalation enforces `threshold >= 3` and `f_max <= threshold - 2` when `f_max > 0` (`H-08`).
/// - Every broadcast [`BlindingResolution`] requires a second-round BFT consensus quorum of
///   `>= m - f_max - 1` authenticated `approve = true` [`BlindingResolutionVote`]s (and `<= f_max`
///   rejections), preventing any single Byzantine dealer from splitting honest helpers (`C-06`).
#[allow(clippy::too_many_arguments)]
pub fn resolve_distributed_blinding_round_verified(
    own_x: u64,
    target_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    peer_cross_evals: &[PeerCrossEvaluation],
    complaints: &[BlindingComplaint],
    resolutions: &[BlindingResolution],
    resolution_votes: &[BlindingResolutionVote],
    pairwise_resolutions: &[PairwiseBlindingResolution],
    pairwise_votes: &[PairwiseBlindingVote],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
) -> Result<ResolvedBlindingRound, VaultRecoveryError> {
    validate_recovery_coordinates(target_x, helper_xs, threshold)?;
    if own_x == 0 || own_x == target_x || !helper_xs.contains(&own_x) {
        return Err(VaultRecoveryError::InvalidParameters(
            "own_x must be a valid helper coordinate distinct from 0 and target_x".into(),
        ));
    }
    let m = helper_xs.len();
    let f_max = (m - threshold) / 2;
    let max_public = max_public_blinding_complaints(m, threshold);
    let required_peer_matches = (m - 1).saturating_sub(f_max);
    // C-06 / HIGH-19: Ban dealer self-voting (`voter_x != dealer_x`) alongside target exclusion
    // (`voter_x != target_helper_x`), leaving `m - 2` eligible voters. Under `m >= threshold +
    // 2 * f_max + 1`, `resolution_vote_quorum = m - f_max - 2 >= threshold + f_max - 1` strictly
    // exceeds the maximum `(threshold - 1) + (f_max - 1) = threshold + f_max - 2` approvals any
    // split-brain Byzantine polynomial can muster, while remaining reachable by every honest
    // dealer even under `f_max` Byzantine abstentions.
    let resolution_vote_quorum = m.saturating_sub(f_max).saturating_sub(2);
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let xr = target_x as u128;

    let cross_map = collect_quarantined_cross_map(
        own_x,
        &helper_set,
        peer_cross_evals,
        Some((round_id, pairwise_peer_keys)),
    );

    // C-03 / C-06 / H-08 / LOW-05: Separate direct row complaints (`peer_x == None`) from
    // pairwise cross-evaluation disputes (`peer_x == Some(px)`), ignoring self-complaints and
    // unresolvable `peer_x == Some(dealer_x)` disputes!
    let mut direct_complainants: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    let mut pairwise_disputes: BTreeMap<u64, BTreeSet<(u64, u64)>> = BTreeMap::new();
    for c in complaints {
        if c.round_id != round_id
            || c.accuser_x == c.dealer_x
            || !helper_set.contains(&c.dealer_x)
            || !helper_set.contains(&c.accuser_x)
        {
            continue;
        }
        if !c.verify_auth(verifier) {
            continue;
        }
        match c.peer_x {
            None => {
                direct_complainants
                    .entry(c.dealer_x)
                    .or_default()
                    .insert(c.accuser_x);
            }
            Some(px) if px == c.dealer_x => {
                // H-19: Treat authenticated `peer_x == Some(dealer_x)` complaints as direct row
                // complaints against `dealer_x` (targeting `accuser_x`, NEVER `dealer_x`) instead
                // of silently dropping them and enabling Byzantine dealer split-brain!
                direct_complainants
                    .entry(c.dealer_x)
                    .or_default()
                    .insert(c.accuser_x);
            }
            Some(px) => {
                if px != c.accuser_x && helper_set.contains(&px) {
                    pairwise_disputes
                        .entry(c.dealer_x)
                        .or_default()
                        .insert((c.accuser_x, px));
                }
            }
        }
    }

    // H-20 / R16 HIGH-09: Record whether full-row public escalation is disallowed under Byzantine
    // faults. Under `f_max >= 2`, forbidden-escalation regimes (`threshold < f_max + 2` or
    // `m < threshold + 2 * f_max + 1`, e.g. `(7, 3, f=2)` or `(8, 4, f=2)`) suffer quadratic
    // `f_max^2` direct-complaint amplification where `f_max` Byzantine helpers each target `f_max`
    // disjoint honest dealers and withhold their own rows, disqualifying `f_max*(f_max + 1)`
    // dealers and aborting recovery. Reject `f_max >= 2` forbidden-escalation regimes fail-closed
    // upfront so Byzantine-resilient `f_max >= 2` rounds always have full-row escalation enabled!
    let full_row_escalation_forbidden = is_full_row_escalation_forbidden(m, threshold);
    if f_max >= 2 && full_row_escalation_forbidden {
        return Err(VaultRecoveryError::InvalidParameters(format!(
            "HIGH-09: Byzantine-resilient distributed blinding with f_max={f_max} >= 2 requires \
             m >= threshold + 2*f_max + 1 and threshold >= f_max + 2 (got m={m}, threshold={threshold})"
        )));
    }

    // H-08 / LOW-05: Collect authenticated dealer-signed pairwise cross-point resolutions & detect equivocation.
    let mut pw_signed_by_dealer: BTreeMap<(u64, u64, u64), BTreeSet<u128>> = BTreeMap::new();
    let mut pw_res_value: BTreeMap<(u64, u64, u64), Option<u128>> = BTreeMap::new();
    let mut equivocated_dealers: BTreeSet<u64> = BTreeSet::new();
    for pr in pairwise_resolutions {
        if pr.round_id != round_id
            || pr.accuser_x == pr.dealer_x
            || pr.accuser_x == pr.peer_x
            || pr.peer_x == pr.dealer_x
            || !helper_set.contains(&pr.dealer_x)
            || !helper_set.contains(&pr.accuser_x)
            || !helper_set.contains(&pr.peer_x)
        {
            continue;
        }
        if !pr.verify_auth(verifier) {
            continue;
        }
        if pr.cross_value >= PRIME_P {
            equivocated_dealers.insert(pr.dealer_x);
            continue;
        }
        let canon = (
            pr.dealer_x,
            pr.accuser_x.min(pr.peer_x),
            pr.accuser_x.max(pr.peer_x),
        );
        let s = pw_signed_by_dealer.entry(canon).or_default();
        s.insert(pr.cross_value);
        if s.len() > 1 {
            equivocated_dealers.insert(pr.dealer_x);
        }
        match pw_res_value.get(&(pr.dealer_x, pr.accuser_x, pr.peer_x)) {
            None => {
                pw_res_value.insert((pr.dealer_x, pr.accuser_x, pr.peer_x), Some(pr.cross_value));
            }
            Some(Some(prev)) if *prev == pr.cross_value => {}
            _ => {
                equivocated_dealers.insert(pr.dealer_x);
                pw_res_value.insert((pr.dealer_x, pr.accuser_x, pr.peer_x), None);
            }
        }
    }

    // R15 MED-07: Collect authenticated pairwise confirmation votes into an order-independent
    // join-semilattice `(saw_true, saw_false)` per participant (eliminating first-vote-wins
    // arrival-order forks under Byzantine voter equivocation!).
    let mut pw_vote_lat: BTreeMap<(u64, u64, u64, u128), ((bool, bool), (bool, bool))> =
        BTreeMap::new();
    for pv in pairwise_votes {
        if pv.round_id != round_id
            || pv.accuser_x == pv.dealer_x
            || pv.accuser_x == pv.peer_x
            || pv.peer_x == pv.dealer_x
            || (pv.voter_x != pv.accuser_x && pv.voter_x != pv.peer_x)
            || !helper_set.contains(&pv.dealer_x)
            || !helper_set.contains(&pv.accuser_x)
            || !helper_set.contains(&pv.peer_x)
        {
            continue;
        }
        if !pv.verify_auth(verifier) {
            continue;
        }
        let entry = pw_vote_lat
            .entry((pv.dealer_x, pv.accuser_x, pv.peer_x, pv.cross_value))
            .or_insert(((false, false), (false, false)));
        if pv.voter_x == pv.accuser_x {
            if pv.valid {
                entry.0.0 = true;
            } else {
                entry.0.1 = true;
            }
            if entry.0.0 && entry.0.1 {
                equivocated_dealers.insert(pv.voter_x);
            }
        } else if pv.voter_x == pv.peer_x {
            if pv.valid {
                entry.1.0 = true;
            } else {
                entry.1.1 = true;
            }
            if entry.1.0 && entry.1.1 {
                equivocated_dealers.insert(pv.voter_x);
            }
        }
    }
    let project_pw_vote = |(saw_true, saw_false): (bool, bool)| -> Option<bool> {
        if saw_true {
            Some(true)
        } else if saw_false {
            Some(false)
        } else {
            None
        }
    };
    let pw_vote_map: BTreeMap<(u64, u64, u64, u128), (Option<bool>, Option<bool>)> = pw_vote_lat
        .into_iter()
        .map(|(k, (a, p))| (k, (project_pw_vote(a), project_pw_vote(p))))
        .collect();

    // C-03 / C-04 / C-06: Collect non-repudiably signed full-row dealer resolutions; reject
    // self-resolutions, detect dealer equivocation, and track distinct resolved targets per dealer.
    let mut dealer_resolutions: BTreeMap<(u64, u64), Option<(BivariateBlindingRow, [u8; 32])>> =
        BTreeMap::new();
    let mut dealer_resolved_targets: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    for res in resolutions {
        if res.round_id != round_id
            || res.target_helper_x == res.dealer_x
            || !helper_set.contains(&res.dealer_x)
            || !helper_set.contains(&res.target_helper_x)
        {
            continue;
        }
        if !res.verify_auth(verifier) {
            continue;
        }
        dealer_resolved_targets
            .entry(res.dealer_x)
            .or_default()
            .insert(res.target_helper_x);
        let row = &res.resolved_row;
        let valid_row = row.dealer_x == res.dealer_x
            && row.recipient_x == res.target_helper_x
            && row.row_coeffs.len() == threshold
            && row.row_coeffs.iter().all(|&c| c < PRIME_P)
            && row.eval_at(xr) == 0;
        if !valid_row {
            equivocated_dealers.insert(res.dealer_x);
            continue;
        }
        let digest = res.row_digest();
        match dealer_resolutions.get(&(res.dealer_x, res.target_helper_x)) {
            None => {
                dealer_resolutions.insert(
                    (res.dealer_x, res.target_helper_x),
                    Some((row.clone(), digest)),
                );
            }
            Some(Some((prev, _))) if prev.same_poly(row) => {}
            _ => {
                equivocated_dealers.insert(res.dealer_x);
                dealer_resolutions.insert((res.dealer_x, res.target_helper_x), None);
            }
        }
    }

    // C-06 / R15 MED-07: Collect authenticated second-round `BlindingResolutionVote`s per
    // `(dealer, target, digest)` using order-independent set tracking. Any voter signing BOTH
    // `approve = true` and `approve = false` for the same `(dealer, target, digest)` is a proven
    // equivocator: disqualified as a dealer and stripped from BOTH tallies independent of order!
    let mut res_approve_voters: BTreeMap<(u64, u64, [u8; 32]), BTreeSet<u64>> = BTreeMap::new();
    let mut res_reject_voters: BTreeMap<(u64, u64, [u8; 32]), BTreeSet<u64>> = BTreeMap::new();
    for rv in resolution_votes {
        if rv.round_id != round_id
            || rv.target_helper_x == rv.dealer_x
            || rv.voter_x == rv.target_helper_x
            || rv.voter_x == rv.dealer_x
            || !helper_set.contains(&rv.dealer_x)
            || !helper_set.contains(&rv.target_helper_x)
            || !helper_set.contains(&rv.voter_x)
        {
            continue;
        }
        if !rv.verify_auth(verifier) {
            continue;
        }
        let rkey = (rv.dealer_x, rv.target_helper_x, rv.row_digest);
        if rv.approve {
            res_approve_voters.entry(rkey).or_default().insert(rv.voter_x);
        } else {
            res_reject_voters.entry(rkey).or_default().insert(rv.voter_x);
        }
    }
    for (rkey, app_set) in &mut res_approve_voters {
        if let Some(rej_set) = res_reject_voters.get_mut(rkey) {
            let equivs: Vec<u64> = app_set.intersection(rej_set).copied().collect();
            for ev in equivs {
                equivocated_dealers.insert(ev);
                app_set.remove(&ev);
                rej_set.remove(&ev);
            }
        }
    }

    // H-04: Authenticate incoming rows under pairwise keys BEFORE insertion (blocks row squatting!).
    let local_rows = collect_authenticated_incoming_rows(
        own_x,
        round_id,
        &helper_set,
        incoming_rows,
        pairwise_peer_keys,
    );

    // R15 HIGH-11: Precompute per-dealer `required_row_targets` from the public broadcast
    // transcript BEFORE per-dealer qualification. Under `<= f_max` Byzantine dealers, an honest
    // helper can demand full-row escalation from at most `f_max` distinct dealers; any helper
    // demanding full-row escalation from `> f_max` distinct dealers is deterministically proven
    // Byzantine from the public transcript alone, disqualified as a dealer, and stripped from
    // `required_row_targets` so a single Byzantine helper (`f = 1`) can NEVER disqualify all
    // honest dealers across ANY `f_max >= 1` regime!
    let mut per_dealer_required_targets: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    for &dx in helper_xs {
        let mut required_row_targets: BTreeSet<u64> = direct_complainants
            .get(&dx)
            .cloned()
            .unwrap_or_default();
        if let Some(pw_set) = pairwise_disputes.get(&dx) {
            for &(acc_x, px) in pw_set {
                let Some(Some(cv)) = pw_res_value.get(&(dx, acc_x, px)) else {
                    required_row_targets.insert(acc_x);
                    required_row_targets.insert(px);
                    continue;
                };
                match pw_vote_map.get(&(dx, acc_x, px, *cv)).copied() {
                    Some((Some(true), Some(true))) => {}
                    Some((Some(true), Some(false))) | Some((Some(true), None)) => {
                        required_row_targets.insert(px);
                    }
                    Some((Some(false), Some(true))) | Some((None, Some(true))) => {
                        required_row_targets.insert(acc_x);
                    }
                    _ => {
                        required_row_targets.insert(acc_x);
                        required_row_targets.insert(px);
                    }
                }
            }
        }
        per_dealer_required_targets.insert(dx, required_row_targets);
    }
    if f_max > 0 {
        let mut demand_count_by_helper: BTreeMap<u64, usize> = BTreeMap::new();
        for targets in per_dealer_required_targets.values() {
            for &h in targets {
                *demand_count_by_helper.entry(h).or_insert(0) += 1;
            }
        }
        let byzantine_escalators: BTreeSet<u64> = demand_count_by_helper
            .into_iter()
            .filter(|&(_, cnt)| cnt > f_max)
            .map(|(h, _)| h)
            .collect();
        if !byzantine_escalators.is_empty() {
            for &bad_h in &byzantine_escalators {
                equivocated_dealers.insert(bad_h);
            }
            for targets in per_dealer_required_targets.values_mut() {
                targets.retain(|h| !byzantine_escalators.contains(h));
            }
        }
    }

    let mut qualified = Vec::new();
    let mut disqualified = Vec::new();

    for &dx in helper_xs {
        if equivocated_dealers.contains(&dx) {
            disqualified.push(dx);
            continue;
        }

        let required_row_targets = per_dealer_required_targets
            .remove(&dx)
            .unwrap_or_default();

        let num_resolved_targets = dealer_resolved_targets
            .get(&dx)
            .map(BTreeSet::len)
            .unwrap_or(0);
        // C-04 / H-08: Cap full-row escalations strictly at `max_public`.
        if required_row_targets.len() > max_public || num_resolved_targets > max_public {
            disqualified.push(dx);
            continue;
        }
        // H-08 / HIGH-19 / H-20: If full-row public escalation is disallowed under this Byzantine
        // parameter regime, disqualify ONLY the dealer triggering forbidden escalation or emitting
        // a spurious self-signed resolution rather than aborting the entire recovery round!
        if full_row_escalation_forbidden
            && (!required_row_targets.is_empty() || num_resolved_targets > 0)
        {
            disqualified.push(dx);
            continue;
        }

        // C-06: Verify every required full-row target has a dealer-signed resolution APPROVED by
        // the second-round broadcast consensus quorum (`approve >= m - f_max - 1` and `reject <= f_max`).
        let mut resolved_for_dealer: Vec<BivariateBlindingRow> = Vec::new();
        let mut resolutions_ok = true;
        for &acc in &required_row_targets {
            match dealer_resolutions.get(&(dx, acc)).and_then(|o| o.as_ref()) {
                Some((r, digest)) => {
                    let rkey = (dx, acc, *digest);
                    let approves = res_approve_voters
                        .get(&rkey)
                        .map(BTreeSet::len)
                        .unwrap_or(0);
                    let rejects = res_reject_voters
                        .get(&rkey)
                        .map(BTreeSet::len)
                        .unwrap_or(0);
                    if approves < resolution_vote_quorum || rejects > f_max {
                        resolutions_ok = false;
                        break;
                    }
                    resolved_for_dealer.push(r.clone());
                }
                None => {
                    resolutions_ok = false;
                    break;
                }
            }
        }
        // Check mutual symmetry across adopted full-row resolutions AND dealer-signed pairwise cross-points.
        if resolutions_ok {
            'res_pair: for i in 0..resolved_for_dealer.len() {
                for j in (i + 1)..resolved_for_dealer.len() {
                    let lhs = resolved_for_dealer[i]
                        .eval_at(resolved_for_dealer[j].recipient_x as u128);
                    let rhs = resolved_for_dealer[j]
                        .eval_at(resolved_for_dealer[i].recipient_x as u128);
                    if lhs != rhs {
                        resolutions_ok = false;
                        break 'res_pair;
                    }
                }
                let ri = &resolved_for_dealer[i];
                for (&(d, lo, hi), cvs) in &pw_signed_by_dealer {
                    if d != dx {
                        continue;
                    }
                    for &cv in cvs {
                        if ri.recipient_x == lo && ri.eval_at(hi as u128) != cv {
                            resolutions_ok = false;
                            break 'res_pair;
                        }
                        if ri.recipient_x == hi && ri.eval_at(lo as u128) != cv {
                            resolutions_ok = false;
                            break 'res_pair;
                        }
                    }
                }
            }
        }
        if !resolutions_ok {
            disqualified.push(dx);
            continue;
        }

        // Select own_x's effective row: broadcast resolution overrides local row if own_x complained.
        let effective_row = if let Some(resolved_own) = resolved_for_dealer
            .iter()
            .find(|r| r.recipient_x == own_x)
        {
            resolved_own.clone()
        } else if let Some(Some(local)) = local_rows.get(&dx) {
            (*local).clone()
        } else {
            disqualified.push(dx);
            continue;
        };

        let structurally_ok = effective_row.dealer_x == dx
            && effective_row.recipient_x == own_x
            && effective_row.row_coeffs.len() == threshold
            && effective_row.row_coeffs.iter().all(|&c| c < PRIME_P)
            && effective_row.eval_at(xr) == 0;
        if !structurally_ok {
            disqualified.push(dx);
            continue;
        }

        // Check consistency of effective_row with every consensus-approved broadcast resolution.
        let consistent_with_resolutions = resolved_for_dealer.iter().all(|r| {
            r.recipient_x == own_x
                || effective_row.eval_at(r.recipient_x as u128) == r.eval_at(own_x as u128)
        });
        if !consistent_with_resolutions {
            disqualified.push(dx);
            continue;
        }

        // Verify >= m - 1 - f_max peers agree (either via authenticated cross-eval, confirmed
        // pairwise cross-point resolution, or consensus-approved full-row resolution).
        let mut matches = 0usize;
        for &peer_x in helper_xs {
            if peer_x == own_x {
                continue;
            }
            let expected = effective_row.eval_at(peer_x as u128);
            let matched_by_res = resolved_for_dealer
                .iter()
                .any(|r| r.recipient_x == peer_x && r.eval_at(own_x as u128) == expected);
            // MED-13: Require confirmed mutual `valid = true` votes in `pw_vote_map` (proving
            // remote peer confirmation) before crediting a pairwise resolution as a peer match.
            let pw_confirmed_by_peer = matches!(
                pw_vote_map.get(&(dx, own_x, peer_x, expected)).copied(),
                Some((Some(true), Some(true)))
            ) || matches!(
                pw_vote_map.get(&(dx, peer_x, own_x, expected)).copied(),
                Some((Some(true), Some(true)))
            );
            let matched_by_pw = pw_confirmed_by_peer
                && pw_signed_by_dealer
                    .get(&(dx, own_x.min(peer_x), own_x.max(peer_x)))
                    .is_some_and(|s| s.len() == 1 && s.contains(&expected));
            let matched_by_cross = matches!(
                cross_map.get(&(dx, peer_x)).copied().flatten(),
                Some(v) if v == expected
            );
            if matched_by_res || matched_by_pw || matched_by_cross {
                matches += 1;
            }
        }
        if matches >= required_peer_matches {
            qualified.push(effective_row);
        } else {
            disqualified.push(dx);
        }
    }

    if qualified.len() < threshold {
        return Err(VaultRecoveryError::ByzantineRecoveryFailed {
            total_helpers: m,
            threshold,
        });
    }
    Ok(ResolvedBlindingRound {
        own_x,
        target_x,
        round_id,
        threshold,
        qualified_rows: qualified,
        disqualified_dealers: disqualified,
    })
}

/// Deterministic BGW/Herzberg distributed blinding round resolution (`C-03`, `C-04`, `C-06`,
/// `H-04`, `H-08`, `H-09`).
#[allow(clippy::too_many_arguments)]
pub fn resolve_distributed_blinding_round(
    own_x: u64,
    target_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    peer_cross_evals: &[PeerCrossEvaluation],
    complaints: &[BlindingComplaint],
    resolutions: &[BlindingResolution],
    resolution_votes: &[BlindingResolutionVote],
    pairwise_resolutions: &[PairwiseBlindingResolution],
    pairwise_votes: &[PairwiseBlindingVote],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
) -> Result<(Vec<BivariateBlindingRow>, Vec<u64>), VaultRecoveryError> {
    let resolved = resolve_distributed_blinding_round_verified(
        own_x,
        target_x,
        round_id,
        helper_xs,
        threshold,
        incoming_rows,
        peer_cross_evals,
        complaints,
        resolutions,
        resolution_votes,
        pairwise_resolutions,
        pairwise_votes,
        pairwise_peer_keys,
        verifier,
    )?;
    Ok((resolved.qualified_rows, resolved.disqualified_dealers))
}

/// Combine helper `own_x`'s Shamir share `P(own_x)` with a sealed [`ResolvedBlindingRound`]
/// witness from [`resolve_distributed_blinding_round_verified`] (H-09).
///
/// Safe on mainnet: handles both pairwise-MAC rows and WOTS+-signed broadcast-resolved rows as
/// well as resolution-backed peer symmetry matches without rejecting `auth_tag == [0u8; 32]`.
pub fn compute_blinded_helper_share_from_resolved(
    own_share: u128,
    resolved: &ResolvedBlindingRound,
) -> Result<u128, VaultRecoveryError> {
    if own_share >= PRIME_P {
        return Err(VaultRecoveryError::NonCanonicalFieldElement);
    }
    if resolved.qualified_rows.len() < resolved.threshold {
        return Err(VaultRecoveryError::InvalidParameters(
            "compute_blinded_helper_share_from_resolved requires >= threshold qualified rows"
                .into(),
        ));
    }
    let mut acc = own_share;
    for row in &resolved.qualified_rows {
        acc = add_mod(acc, row.blind_at_zero());
    }
    Ok(acc)
}

/// Non-Byzantine / simulation-only local dealer filter (`H-09`): filters pairwise-authenticated
/// `incoming_rows` using ONLY helper `own_x`'s local rows and cross-evaluations WITHOUT broadcast
/// complaint consensus.
///
/// SECURITY (`H-09`): On `feature = "mainnet"`, this complaint-less helper FAILS CLOSED because a
/// single Byzantine dealer withholding from one honest helper can split local dealer sets.
/// Production callers MUST use [`resolve_distributed_blinding_round_verified`] with broadcast
/// complaints, resolutions, and second-round [`BlindingResolutionVote`] consensus.
#[allow(clippy::too_many_arguments)]
pub fn filter_verified_helper_rows(
    own_x: u64,
    target_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    peer_cross_evals: &[PeerCrossEvaluation],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
) -> Result<(Vec<BivariateBlindingRow>, Vec<u64>), VaultRecoveryError> {
    if cfg!(feature = "mainnet") {
        return Err(VaultRecoveryError::InvalidParameters(
            "H-09: complaint-less filter_verified_helper_rows is forbidden on mainnet; use resolve_distributed_blinding_round_verified".into(),
        ));
    }
    validate_recovery_coordinates(target_x, helper_xs, threshold)?;
    if own_x == 0 || own_x == target_x || !helper_xs.contains(&own_x) {
        return Err(VaultRecoveryError::InvalidParameters(
            "own_x must be a valid helper coordinate distinct from 0 and target_x".into(),
        ));
    }
    let m = helper_xs.len();
    let f_max = (m - threshold) / 2;
    let required_peer_matches = (m - 1).saturating_sub(f_max);
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let xr = target_x as u128;

    let cross_map = collect_quarantined_cross_map(
        own_x,
        &helper_set,
        peer_cross_evals,
        Some((round_id, pairwise_peer_keys)),
    );
    let authed_rows = collect_authenticated_incoming_rows(
        own_x,
        round_id,
        &helper_set,
        incoming_rows,
        pairwise_peer_keys,
    );

    let mut qualified = Vec::new();
    let mut disqualified = Vec::new();

    for &dx in helper_xs {
        let Some(Some(row)) = authed_rows.get(&dx) else {
            disqualified.push(dx);
            continue;
        };
        let structurally_ok = dx != 0
            && dx != target_x
            && row.recipient_x == own_x
            && row.row_coeffs.len() == threshold
            && row.row_coeffs.iter().all(|&c| c < PRIME_P)
            && row.eval_at(xr) == 0;

        let mut sym_ok = structurally_ok;
        if sym_ok {
            let mut matches = 0usize;
            for &peer_x in helper_xs {
                if peer_x == own_x {
                    continue;
                }
                let expected = row.eval_at(peer_x as u128);
                if matches!(
                    cross_map.get(&(dx, peer_x)).copied().flatten(),
                    Some(peer_val) if peer_val == expected
                ) {
                    matches += 1;
                }
            }
            sym_ok = matches >= required_peer_matches;
        }

        if sym_ok {
            qualified.push((*row).clone());
        } else {
            disqualified.push(dx);
        }
    }

    if qualified.len() < threshold {
        return Err(VaultRecoveryError::ByzantineRecoveryFailed {
            total_helpers: m,
            threshold,
        });
    }
    Ok((qualified, disqualified))
}

/// Non-Byzantine / simulation-only helper combining `P(own_x)` with locally filtered pairwise
/// blinding rows WITHOUT broadcast complaint consensus (`H-09`).
///
/// SECURITY (`H-09`): On `feature = "mainnet"`, this complaint-less entrypoint FAILS CLOSED;
/// production Byzantine deployments MUST use [`resolve_distributed_blinding_round_verified`] +
/// [`compute_blinded_helper_share_from_resolved`] or
/// [`compute_blinded_helper_share_authenticated_with_resolutions`].
#[allow(clippy::too_many_arguments)]
pub fn compute_blinded_helper_share_authenticated(
    own_x: u64,
    own_share: u128,
    target_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    peer_cross_evals: &[PeerCrossEvaluation],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
) -> Result<u128, VaultRecoveryError> {
    if cfg!(feature = "mainnet") {
        return Err(VaultRecoveryError::InvalidParameters(
            "H-09: complaint-less compute_blinded_helper_share_authenticated is forbidden on mainnet; use compute_blinded_helper_share_authenticated_with_resolutions".into(),
        ));
    }
    compute_blinded_helper_share_inner(
        own_x,
        own_share,
        target_x,
        helper_xs,
        threshold,
        incoming_rows,
        peer_cross_evals,
        Some((round_id, pairwise_peer_keys)),
    )
}

/// Resolution-aware mainnet-safe entry point combining helper `own_x`'s Shamir share `P(own_x)`
/// with broadcast-consensus-verified blinding rows (`C-04`, `C-06`, `H-08`, `H-09`).
#[allow(clippy::too_many_arguments)]
pub fn compute_blinded_helper_share_authenticated_with_resolutions(
    own_x: u64,
    own_share: u128,
    target_x: u64,
    round_id: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    peer_cross_evals: &[PeerCrossEvaluation],
    complaints: &[BlindingComplaint],
    resolutions: &[BlindingResolution],
    resolution_votes: &[BlindingResolutionVote],
    pairwise_resolutions: &[PairwiseBlindingResolution],
    pairwise_votes: &[PairwiseBlindingVote],
    pairwise_peer_keys: &BTreeMap<u64, [u8; 32]>,
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
) -> Result<u128, VaultRecoveryError> {
    let resolved = resolve_distributed_blinding_round_verified(
        own_x,
        target_x,
        round_id,
        helper_xs,
        threshold,
        incoming_rows,
        peer_cross_evals,
        complaints,
        resolutions,
        resolution_votes,
        pairwise_resolutions,
        pairwise_votes,
        pairwise_peer_keys,
        verifier,
    )?;
    compute_blinded_helper_share_from_resolved(own_share, &resolved)
}

/// Simulation/devnet-only legacy helper for combining `P(own_x)` with blinding rows.
///
/// SECURITY (`H-03`): On `feature = "mainnet"`, this unauthenticated legacy wrapper FAILS CLOSED;
/// production callers MUST use [`compute_blinded_helper_share_authenticated`] with pairwise peer
/// authentication keys.
pub fn compute_blinded_helper_share(
    own_x: u64,
    own_share: u128,
    target_x: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    peer_cross_evals: &[PeerCrossEvaluation],
) -> Result<u128, VaultRecoveryError> {
    if cfg!(feature = "mainnet") {
        return Err(VaultRecoveryError::InvalidParameters(
            "compute_blinded_helper_share without pairwise authentication is forbidden on mainnet; use compute_blinded_helper_share_authenticated (H-03)".into(),
        ));
    }
    compute_blinded_helper_share_inner(
        own_x,
        own_share,
        target_x,
        helper_xs,
        threshold,
        incoming_rows,
        peer_cross_evals,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn compute_blinded_helper_share_inner(
    own_x: u64,
    own_share: u128,
    target_x: u64,
    helper_xs: &[u64],
    threshold: usize,
    incoming_rows: &[BivariateBlindingRow],
    peer_cross_evals: &[PeerCrossEvaluation],
    auth_ctx: Option<(u64, &BTreeMap<u64, [u8; 32]>)>,
) -> Result<u128, VaultRecoveryError> {
    validate_recovery_coordinates(target_x, helper_xs, threshold)?;
    if own_x == 0 || own_x == target_x || !helper_xs.contains(&own_x) {
        return Err(VaultRecoveryError::InvalidParameters(
            "compute_blinded_helper_share requires own_x in helper_xs, own_x != 0, and own_x != target_x"
                .into(),
        ));
    }
    if own_share >= PRIME_P || (target_x as u128) >= PRIME_P || (own_x as u128) >= PRIME_P {
        return Err(VaultRecoveryError::NonCanonicalFieldElement);
    }
    if incoming_rows.len() < threshold {
        return Err(VaultRecoveryError::InvalidParameters(
            "compute_blinded_helper_share requires >= threshold distinct verified dealer rows"
                .into(),
        ));
    }

    let m = helper_xs.len();
    let f_max = (m - threshold) / 2;
    let required_peer_matches = (m - 1).saturating_sub(f_max);
    let helper_set: BTreeSet<u64> = helper_xs.iter().copied().collect();
    let cross_map = collect_quarantined_cross_map(own_x, &helper_set, peer_cross_evals, auth_ctx);

    let xr = target_x as u128;
    let mut seen_dealers: BTreeSet<u64> = BTreeSet::new();
    let mut acc = own_share;
    for row in incoming_rows {
        if row.dealer_x == 0
            || row.dealer_x == target_x
            || !helper_set.contains(&row.dealer_x)
            || !seen_dealers.insert(row.dealer_x)
        {
            return Err(VaultRecoveryError::InvalidParameters(
                "blinding row has invalid, non-helper, target_x, or duplicate dealer_x".into(),
            ));
        }
        if let Some((round_id, keys)) = auth_ctx {
            let Some(dk) = keys.get(&row.dealer_x) else {
                return Err(VaultRecoveryError::InvalidParameters(
                    "missing pairwise key for incoming blinding row dealer_x".into(),
                ));
            };
            if !row.verify_auth(dk, round_id) {
                return Err(VaultRecoveryError::InvalidParameters(
                    "incoming blinding row failed pairwise dealer authentication (H-04)".into(),
                ));
            }
        }
        if row.recipient_x != own_x || row.row_coeffs.len() != threshold {
            return Err(VaultRecoveryError::InvalidParameters(
                "blinding row recipient_x or degree mismatch".into(),
            ));
        }
        if row.row_coeffs.iter().any(|&c| c >= PRIME_P) {
            return Err(VaultRecoveryError::NonCanonicalFieldElement);
        }
        if row.eval_at(xr) != 0 {
            return Err(VaultRecoveryError::InconsistentShares {
                expected_degree: threshold - 1,
                helper_count: incoming_rows.len(),
            });
        }
        // H-03 / H-04 / H-06: Enforce f-tolerant pairwise symmetry f_{k,own}(peer_x) == f_{k,peer}(own_x).
        let mut matches = 0usize;
        for &peer_x in helper_xs {
            if peer_x == own_x {
                continue;
            }
            let local_val = row.eval_at(peer_x as u128);
            if matches!(
                cross_map.get(&(row.dealer_x, peer_x)).copied().flatten(),
                Some(peer_val) if peer_val == local_val
            ) {
                matches += 1;
            }
        }
        if matches < required_peer_matches {
            return Err(VaultRecoveryError::InconsistentShares {
                expected_degree: threshold - 1,
                helper_count: incoming_rows.len(),
            });
        }
        acc = add_mod(acc, row.blind_at_zero());
    }
    Ok(acc)
}

/// Recover the lost validator's single share `P(target_x)` from blinded helper shares over
/// `F_(2^127 - 1)` with strict degree-`(threshold - 1)` polynomial consistency verification.
///
/// # Zero-Reconstruction Guarantee
/// - Rejects `target_x == 0` with [`VaultRecoveryError::InvalidTargetX`].
/// - Evaluates Lagrange interpolation **strictly at `target_x`** (NEVER at `0`).
/// - When `blinded_helper_shares.len() > threshold`, verifies that EVERY additional helper share
///   lies on the unique degree-`(threshold - 1)` polynomial defined by the first `threshold`
///   helpers, catching and rejecting Byzantine corrupted helper shares with
///   [`VaultRecoveryError::InconsistentShares`].
pub fn recover_single_share_at_x(
    target_x: u64,
    blinded_helper_shares: &[(u64, u128)],
    threshold: usize,
) -> Result<u128, VaultRecoveryError> {
    validate_blinded_helper_shares(target_x, blinded_helper_shares, threshold)?;

    let basis = &blinded_helper_shares[..threshold];

    // Verify degree-(t - 1) polynomial consistency across all extra helpers.
    for &(xk, yk) in &blinded_helper_shares[threshold..] {
        let predicted = lagrange_eval_at(basis, xk as u128);
        if predicted != yk {
            return Err(VaultRecoveryError::InconsistentShares {
                expected_degree: threshold - 1,
                helper_count: blinded_helper_shares.len(),
            });
        }
    }

    // Interpolate strictly at target_x (NEVER at 0!).
    Ok(lagrange_eval_at(basis, target_x as u128))
}

/// Byzantine-resilient Herzberg share recovery identifying the unique honest `threshold`-subset
/// when up to `f <= floor((m - threshold) / 2)` helpers submit corrupted blinded shares.
///
/// # Uniqueness Proof (Reed-Solomon Decoding Radius)
/// Two distinct polynomials of degree `<= t - 1` can agree on at most `t - 1` evaluation points.
/// Therefore, any degree-`(t - 1)` polynomial agreeing with at least
/// `min_honest = max(t, floor((m + t - 1) / 2) + 1)` of the `m` helper shares is mathematically
/// guaranteed to be unique (`2 * min_honest - m >= t`), unambiguously separating all honest
/// helpers from up to `f` Byzantine helpers.
pub fn recover_with_byzantine_filtering(
    target_x: u64,
    blinded_helper_shares: &[(u64, u128)],
    threshold: usize,
) -> Result<ByzantineRecoveryResult, VaultRecoveryError> {
    validate_blinded_helper_shares(target_x, blinded_helper_shares, threshold)?;

    let m = blinded_helper_shares.len();
    if m > MAX_RECOVERY_HELPERS {
        return Err(VaultRecoveryError::InvalidParameters(format!(
            "helper count {m} exceeds maximum {MAX_RECOVERY_HELPERS}"
        )));
    }

    // Fast path: all m helpers are mutually consistent on a single degree-(t - 1) polynomial.
    if let Ok(recovered_share) = recover_single_share_at_x(target_x, blinded_helper_shares, threshold)
    {
        return Ok(ByzantineRecoveryResult {
            recovered_share,
            honest_helper_xs: blinded_helper_shares.iter().map(|&(x, _)| x).collect(),
            byzantine_helper_xs: Vec::new(),
        });
    }

    // Required strict-majority agreement for unambiguous Reed-Solomon decoding.
    let min_honest = ((m + threshold - 1) / 2 + 1).max(threshold);
    if min_honest >= m {
        // Without at least `m >= t + 2` helpers, 1 corrupted share is ambiguous.
        return Err(VaultRecoveryError::ByzantineRecoveryFailed {
            total_helpers: m,
            threshold,
        });
    }

    // H-21 / L-04: Polynomial-time O(m^3) Berlekamp-Welch Reed-Solomon decoding over F_(2^127 - 1)
    // with volatile zeroization of temporary polynomial coefficients `p_coeffs` on all paths.
    let max_errors = (m - threshold) / 2;
    if let Some(mut p_coeffs) = berlekamp_welch_decode(blinded_helper_shares, threshold, max_errors)
    {
        let mut honest_xs = Vec::with_capacity(m);
        let mut byzantine_xs = Vec::new();
        for &(xj, yj) in blinded_helper_shares {
            if eval_poly_horner(&p_coeffs, xj as u128) == yj {
                honest_xs.push(xj);
            } else {
                byzantine_xs.push(xj);
            }
        }
        if honest_xs.len() >= min_honest {
            let recovered_share = eval_poly_horner(&p_coeffs, target_x as u128);
            for c in &mut p_coeffs {
                zeroize_u128(c);
            }
            return Ok(ByzantineRecoveryResult {
                recovered_share,
                honest_helper_xs: honest_xs,
                byzantine_helper_xs: byzantine_xs,
            });
        }
        for c in &mut p_coeffs {
            zeroize_u128(c);
        }
    }

    Err(VaultRecoveryError::ByzantineRecoveryFailed {
        total_helpers: m,
        threshold,
    })
}

// =============================================================================
// Internal Field & Polynomial Helpers
// =============================================================================

fn validate_recovery_coordinates(
    target_x: u64,
    helper_xs: &[u64],
    threshold: usize,
) -> Result<(), VaultRecoveryError> {
    if target_x == 0 {
        return Err(VaultRecoveryError::InvalidTargetX);
    }
    if (target_x as u128) >= PRIME_P {
        return Err(VaultRecoveryError::NonCanonicalFieldElement);
    }
    if threshold < 2 {
        return Err(VaultRecoveryError::InvalidParameters(format!(
            "threshold must be >= 2 for zero-reconstruction blinding, got {threshold}"
        )));
    }
    if helper_xs.len() < threshold {
        return Err(VaultRecoveryError::InsufficientHelpers {
            available: helper_xs.len(),
            required: threshold,
        });
    }

    let mut seen = BTreeSet::new();
    for &xj in helper_xs {
        if xj == 0 {
            return Err(VaultRecoveryError::InvalidParameters(
                "helper coordinate x_j must be non-zero".into(),
            ));
        }
        if xj == target_x {
            return Err(VaultRecoveryError::InvalidParameters(format!(
                "helper coordinate x_j={xj} must differ from target_x={target_x}"
            )));
        }
        if (xj as u128) >= PRIME_P {
            return Err(VaultRecoveryError::NonCanonicalFieldElement);
        }
        if !seen.insert(xj) {
            return Err(VaultRecoveryError::DuplicateEvaluationPoint(xj));
        }
    }
    Ok(())
}

fn validate_blinded_helper_shares(
    target_x: u64,
    blinded_helper_shares: &[(u64, u128)],
    threshold: usize,
) -> Result<(), VaultRecoveryError> {
    if target_x == 0 {
        return Err(VaultRecoveryError::InvalidTargetX);
    }
    if (target_x as u128) >= PRIME_P {
        return Err(VaultRecoveryError::NonCanonicalFieldElement);
    }
    if threshold < 2 {
        return Err(VaultRecoveryError::InvalidParameters(format!(
            "threshold must be >= 2, got {threshold}"
        )));
    }
    if blinded_helper_shares.len() < threshold {
        return Err(VaultRecoveryError::InsufficientHelpers {
            available: blinded_helper_shares.len(),
            required: threshold,
        });
    }

    let mut seen = BTreeSet::new();
    for &(xj, yj) in blinded_helper_shares {
        if xj == 0 {
            return Err(VaultRecoveryError::InvalidParameters(
                "helper coordinate x_j must be non-zero".into(),
            ));
        }
        if xj == target_x {
            return Err(VaultRecoveryError::InvalidParameters(format!(
                "helper coordinate x_j={xj} must differ from target_x={target_x}"
            )));
        }
        if (xj as u128) >= PRIME_P || yj >= PRIME_P {
            return Err(VaultRecoveryError::NonCanonicalFieldElement);
        }
        if !seen.insert(xj) {
            return Err(VaultRecoveryError::DuplicateEvaluationPoint(xj));
        }
    }
    Ok(())
}

/// Evaluate polynomial `coeffs[0] + coeffs[1]*x + ... + coeffs[d]*x^d (mod PRIME_P)` via Horner's rule.
#[inline]
fn eval_poly_horner(coeffs: &[u128], x: u128) -> u128 {
    let mut acc: u128 = 0;
    for &c in coeffs.iter().rev() {
        acc = add_mod(mul_mod(acc, x), c);
    }
    acc
}

/// Evaluate the unique degree-`(points.len() - 1)` Lagrange interpolating polynomial through
/// `points` at an arbitrary field point `eval_x` over `F_(2^127 - 1)`.
///
/// Precondition: all `x_i` in `points` are pairwise distinct and `< PRIME_P`.
fn lagrange_eval_at(points: &[(u64, u128)], eval_x: u128) -> u128 {
    let mut acc: u128 = 0;
    for (i, &(xi_u64, yi)) in points.iter().enumerate() {
        let xi = xi_u64 as u128;
        if eval_x == xi {
            return yi;
        }
        let mut num: u128 = 1;
        let mut den: u128 = 1;
        for (j, &(xj_u64, _)) in points.iter().enumerate() {
            if i == j {
                continue;
            }
            let xj = xj_u64 as u128;
            num = mul_mod(num, sub_mod(eval_x, xj));
            den = mul_mod(den, sub_mod(xi, xj));
        }
        let inv_den = try_inv_mod(den).unwrap_or(0);
        let basis = mul_mod(num, inv_den);
        acc = add_mod(acc, mul_mod(yi, basis));
    }
    acc
}

/// Polynomial-time `O(m^3)` Berlekamp-Welch decoder over `F_(2^127 - 1)` (H-21).
///
/// Finds the unique polynomial `P(x)` of degree `<= k - 1` agreeing with at least `m - e` of the
/// `m` supplied `(x_i, y_i)` points where `e <= floor((m - k) / 2)`.
pub(crate) fn berlekamp_welch_decode(points: &[(u64, u128)], k: usize, e: usize) -> Option<Vec<u128>> {
    if e == 0 || k == 0 || points.len() < k + 2 * e {
        return None;
    }
    let m = points.len();
    let q_cols = k + e; // q_0 .. q_{k+e-1}
    let e_cols = e; // e_0 .. e_{e-1} (with monic e_e = 1)
    let num_vars = q_cols + e_cols;

    // Build augmented matrix [A | b] of size m x (num_vars + 1):
    // sum_{j=0}^{k+e-1} q_j * x_i^j - y_i * sum_{j=0}^{e-1} e_j * x_i^j = y_i * x_i^e (mod PRIME_P)
    let mut mat = vec![vec![0u128; num_vars + 1]; m];
    for (row_idx, &(xi_u64, yi)) in points.iter().enumerate() {
        let xi = xi_u64 as u128;
        let mut x_pow = 1u128;
        for j in 0..q_cols {
            mat[row_idx][j] = x_pow;
            x_pow = mul_mod(x_pow, xi);
        }
        let mut xe_pow = 1u128;
        for j in 0..e_cols {
            mat[row_idx][q_cols + j] = sub_mod(0, mul_mod(yi, xe_pow));
            xe_pow = mul_mod(xe_pow, xi);
        }
        // RHS = y_i * x_i^e
        mat[row_idx][num_vars] = mul_mod(yi, xe_pow);
    }

    // Gauss-Jordan elimination to RREF over F_(2^127 - 1).
    let mut pivot_cols: Vec<Option<usize>> = vec![None; m];
    let mut row = 0usize;
    for col in 0..num_vars {
        if row >= m {
            break;
        }
        let mut pivot_row = None;
        for r in row..m {
            if mat[r][col] != 0 {
                pivot_row = Some(r);
                break;
            }
        }
        let Some(pr) = pivot_row else {
            continue;
        };
        mat.swap(row, pr);
        let Some(inv_p) = try_inv_mod(mat[row][col]) else {
            continue;
        };
        for c in col..=num_vars {
            mat[row][c] = mul_mod(mat[row][c], inv_p);
        }
        for r in 0..m {
            if r == row || mat[r][col] == 0 {
                continue;
            }
            let factor = mat[r][col];
            for c in col..=num_vars {
                let prod = mul_mod(factor, mat[row][c]);
                mat[r][c] = sub_mod(mat[r][c], prod);
            }
        }
        pivot_cols[row] = Some(col);
        row += 1;
    }

    // Check consistency: any all-zero LHS row must have RHS == 0.
    // L-06: Zeroize RREF matrix before early None return.
    for r in row..m {
        if mat[r][num_vars] != 0 {
            for row_vec in &mut mat {
                for v in row_vec.iter_mut() {
                    zeroize_u128(v);
                }
            }
            return None;
        }
    }

    // Extract particular solution (free variables set to 0).
    let mut sol = vec![0u128; num_vars];
    for r in 0..row {
        if let Some(col) = pivot_cols[r] {
            sol[col] = mat[r][num_vars];
        }
    }

    let mut q_poly = sol[..q_cols].to_vec();
    let mut e_poly = Vec::with_capacity(e + 1);
    e_poly.extend_from_slice(&sol[q_cols..num_vars]);
    e_poly.push(1u128); // monic leading term x^e

    // L-08: Zeroize intermediate RREF matrix and solution vector holding secret share equations.
    for row_vec in &mut mat {
        for v in row_vec.iter_mut() {
            zeroize_u128(v);
        }
    }
    for v in &mut sol {
        zeroize_u128(v);
    }

    // Exact polynomial division Q(x) / E(x) -> (P(x), R(x)); require R(x) == 0.
    let div_res = poly_div_exact(&q_poly, &e_poly);
    for v in &mut q_poly {
        zeroize_u128(v);
    }
    for v in &mut e_poly {
        zeroize_u128(v);
    }
    let Some((mut p_poly, mut rem)) = div_res else {
        return None;
    };
    let rem_nonzero = rem.iter().any(|&c| c != 0);
    for v in &mut rem {
        zeroize_u128(v);
    }
    if rem_nonzero || p_poly.len() > k {
        for v in &mut p_poly {
            zeroize_u128(v);
        }
        return None;
    }
    p_poly.resize(k, 0);
    Some(p_poly)
}

/// Exact polynomial long division `num / den` over `F_(2^127 - 1)` returning `(quot, rem)`.
fn poly_div_exact(num: &[u128], den: &[u128]) -> Option<(Vec<u128>, Vec<u128>)> {
    let mut d_deg = den.len();
    while d_deg > 0 && den[d_deg - 1] == 0 {
        d_deg -= 1;
    }
    if d_deg == 0 {
        return None;
    }
    let den_lead_inv = try_inv_mod(den[d_deg - 1])?;
    let mut rem = num.to_vec();
    let mut r_deg = rem.len();
    while r_deg > 0 && rem[r_deg - 1] == 0 {
        r_deg -= 1;
    }
    if r_deg < d_deg {
        return Some((vec![0u128], rem));
    }
    let mut quot = vec![0u128; r_deg - d_deg + 1];
    while r_deg >= d_deg {
        let shift = r_deg - d_deg;
        let coeff = mul_mod(rem[r_deg - 1], den_lead_inv);
        quot[shift] = coeff;
        for i in 0..d_deg {
            let prod = mul_mod(coeff, den[i]);
            rem[shift + i] = sub_mod(rem[shift + i], prod);
        }
        while r_deg > 0 && rem[r_deg - 1] == 0 {
            r_deg -= 1;
        }
    }
    Some((quot, rem))
}

// =============================================================================
// Unit Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    static VAULT_TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

    struct TempVaultDir(PathBuf);

    impl TempVaultDir {
        fn new(label: &str) -> Self {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let pid = std::process::id();
            let seq = VAULT_TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "vernam_vault_recovery_{label}_{pid}_{nanos}_{seq}"
            ));
            Self(dir)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempVaultDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// Helper: create a random degree-(threshold - 1) Shamir polynomial P(X) with P(0) = secret
    /// and return its evaluations at `xs`.
    fn shamir_split(secret: u128, xs: &[u64], threshold: usize) -> Vec<(u64, u128)> {
        let mut coeffs = Vec::with_capacity(threshold);
        coeffs.push(secret);
        for _ in 1..threshold {
            coeffs.push(random_field_elem());
        }
        xs.iter()
            .map(|&x| (x, eval_poly_horner(&coeffs, x as u128)))
            .collect()
    }

    /// Run a complete multi-helper verifiable bivariate Herzberg recovery blinding round (C-16).
    fn run_full_herzberg_blinding(
        target_x: u64,
        helper_shares: &[(u64, u128)],
        threshold: usize,
    ) -> Vec<(u64, u128)> {
        let helper_xs: Vec<u64> = helper_shares.iter().map(|&(x, _)| x).collect();
        let m = helper_xs.len();

        let mut dealer_rows: Vec<Vec<BivariateBlindingRow>> = Vec::with_capacity(m);
        for &dealer_x in &helper_xs {
            let rows = prepare_recovery_blinding(dealer_x, target_x, &helper_xs, threshold).unwrap();
            assert_eq!(rows.len(), m);
            dealer_rows.push(rows);
        }
        let verified =
            verify_bivariate_blinding_round(target_x, &helper_xs, threshold, &dealer_rows).unwrap();
        assert_eq!(verified.qualified_dealers.len(), m);
        assert!(verified.disqualified_dealers.is_empty());

        let mut all_cross = Vec::new();
        for (j, &xj) in helper_xs.iter().enumerate() {
            all_cross.extend(
                emit_peer_cross_evaluations(xj, &helper_xs, &verified.per_helper_rows[j]).unwrap(),
            );
        }

        helper_shares
            .iter()
            .enumerate()
            .map(|(j, &(xj, own_share))| {
                let blinded = compute_blinded_helper_share(
                    xj,
                    own_share,
                    target_x,
                    &helper_xs,
                    threshold,
                    &verified.per_helper_rows[j],
                    &all_cross,
                )
                .unwrap();
                (xj, blinded)
            })
            .collect()
    }

    #[test]
    fn test_single_share_vault_persist_and_crash_reopen() {
        let dir = TempVaultDir::new("persist_crash_reopen");
        let diversity = DiversityProfile::new(
            OsKernelFamily::OpenBsd,
            CpuArchFamily::Aarch64,
            CompilerLineage::RustcCranelift,
            "CH-ZRH-1",
        );

        let slot_a = PersistedSingleShareSlot::new(0, 0, 123_456_789).unwrap();
        let slot_b = PersistedSingleShareSlot::new(0, 5, PRIME_P - 1).unwrap();
        let slot_c = PersistedSingleShareSlot::new(2, 11, 0).unwrap();
        let slot_a_updated = PersistedSingleShareSlot::new(0, 0, (1u128 << 120) + 42).unwrap();

        let burned_pad_id: u64;
        {
            let mut vault = SingleShareVault::open_or_create(
                dir.path(),
                3, // validator x_3
                8,
                DEFAULT_RECOVERY_PAD_KEY_BYTES,
                diversity.clone(),
            )
            .unwrap();
            vault.set_compact_threshold(10);

            vault.put_slot(slot_a.clone()).unwrap();
            vault.put_slot(slot_b.clone()).unwrap();
            vault.checkpoint().unwrap();

            // Write WAL updates after checkpoint and burn one recovery OTP pad.
            vault
                .put_slots_batch(2, 4, &[slot_c.clone()])
                .unwrap();
            vault.put_slot(slot_a_updated.clone()).unwrap();

            let pad = vault.pop_recovery_pad().unwrap();
            burned_pad_id = pad.page_id;
            assert_eq!(vault.remaining_recovery_pads(), 7);
            assert_eq!(vault.pss_epoch(), 4);
            // Drop abruptly to simulate crash.
        }

        // Reopen after crash: verify all single-share slots, PSS epoch, and burned OTP pad!
        let reopened = SingleShareVault::open_or_create(
            dir.path(),
            3,
            8,
            DEFAULT_RECOVERY_PAD_KEY_BYTES,
            diversity.clone(),
        )
        .unwrap();
        assert_eq!(reopened.validator_x(), 3);
        assert_eq!(reopened.pss_epoch(), 4);
        assert_eq!(reopened.slot_count(), 3);
        assert_eq!(reopened.get_slot(0, 0), Some(slot_a_updated.clone()));
        assert_eq!(reopened.get_slot(0, 5), Some(slot_b));
        assert_eq!(reopened.get_slot(2, 11), Some(slot_c));
        assert_eq!(reopened.remaining_recovery_pads(), 7);
        assert!(reopened.pad_book().is_burned(burned_pad_id));

        // Verify Debug redacts secret shares.
        let dbg = format!("{reopened:?}");
        assert!(dbg.contains("[REDACTED]"));
        assert!(!dbg.contains(&slot_a_updated.share_i.to_string()));
        // Release exclusive CrashSafeChainStore directory lock (HIGH-07) before testing wrong-x reopen.
        drop(reopened);

        // Reopening with the wrong validator_x MUST fail closed.
        let err = SingleShareVault::open_or_create(
            dir.path(),
            4,
            8,
            DEFAULT_RECOVERY_PAD_KEY_BYTES,
            diversity.clone(),
        )
        .unwrap_err();
        assert!(
            matches!(err, VaultRecoveryError::SingleShareInvariantViolation(_)),
            "expected SingleShareInvariantViolation on mismatched validator_x, got {err:?}"
        );

        // Non-canonical share rejected at construction.
        assert!(matches!(
            PersistedSingleShareSlot::new(0, 0, PRIME_P),
            Err(VaultRecoveryError::NonCanonicalFieldElement)
        ));
    }

    #[test]
    fn test_herzberg_zero_reconstruction_recovery_exact_and_zero_leakage() {
        // Test both (3, 4) and (5, 7) Shamir threshold committees!
        for &(threshold, n) in &[(3usize, 4usize), (5usize, 7usize)] {
            let secret: u128 = 987_654_321_012_345_678u128;
            let all_xs: Vec<u64> = (1..=(n as u64)).collect();
            let all_shares = shamir_split(secret, &all_xs, threshold);

            // Pick target validator V_r (e.g., last validator x_r = n) who lost its share.
            let (target_x, original_target_share) = all_shares[n - 1];
            let helper_shares = &all_shares[..n - 1];

            // Run 16 independent recovery rounds to verify exactness AND uniform secret blinding.
            let mut blinded_p0_values = BTreeSet::new();
            let mut blinded_helper0_values = BTreeSet::new();

            for _round in 0..16 {
                let blinded = run_full_herzberg_blinding(target_x, helper_shares, threshold);

                // 1) Recover P(target_x) strictly at target_x (NEVER at 0).
                let recovered = recover_single_share_at_x(target_x, &blinded, threshold).unwrap();
                assert_eq!(
                    recovered, original_target_share,
                    "({threshold},{n}) recovered share must exactly match original P({target_x})"
                );

                // 2) Verify zero-leakage property: if V_r tries to interpolate the blinded helper
                //    shares at x = 0, it gets P'(0) = P(0) + Delta(0) != P(0), uniformly random!
                let blinded_p0 = lagrange_eval_at(&blinded[..threshold], 0);
                assert_ne!(
                    blinded_p0, secret,
                    "blinded polynomial P'(0) must not reveal secret P(0)"
                );
                blinded_p0_values.insert(blinded_p0);

                // 3) Each blinded helper share P'(x_j) != P(x_j) and is freshly randomized each round.
                assert_ne!(blinded[0].1, helper_shares[0].1);
                blinded_helper0_values.insert(blinded[0].1);
            }

            // Across 16 independent rounds over F_(2^127 - 1), all 16 blinded P'(0) and P'(x_1)
            // values must be strictly distinct (overwhelmingly proving uniform randomness).
            assert_eq!(blinded_p0_values.len(), 16);
            assert_eq!(blinded_helper0_values.len(), 16);

            // 4) Explicitly verify target_x == 0 is ALWAYS rejected!
            let helper_xs: Vec<u64> = helper_shares.iter().map(|&(x, _)| x).collect();
            assert!(matches!(
                prepare_recovery_blinding(helper_xs[0], 0, &helper_xs, threshold),
                Err(VaultRecoveryError::InvalidTargetX)
            ));
            let blinded = run_full_herzberg_blinding(target_x, helper_shares, threshold);
            assert!(matches!(
                recover_single_share_at_x(0, &blinded, threshold),
                Err(VaultRecoveryError::InvalidTargetX)
            ));
        }
    }

    #[test]
    fn test_herzberg_recovery_catches_and_filters_byzantine_helper_share() {
        // Case 1: (3, 6) -> target_x = 6, 5 helpers {1,2,3,4,5}, f = 1 Byzantine helper (m = t + 2f = 5).
        {
            let secret = 42_000_000_000u128;
            let threshold = 3;
            let all_xs = [1u64, 2, 3, 4, 5, 6];
            let all_shares = shamir_split(secret, &all_xs, threshold);
            let (target_x, expected_share) = all_shares[5];
            let helper_shares = &all_shares[..5];

            let mut blinded = run_full_herzberg_blinding(target_x, helper_shares, threshold);

            // Corrupt helper at index 2 (x = 3) with a Byzantine delta.
            blinded[2].1 = add_mod(blinded[2].1, 999_999);

            // Strict recover_single_share_at_x MUST catch & reject the corrupted share!
            let err = recover_single_share_at_x(target_x, &blinded, threshold).unwrap_err();
            assert!(
                matches!(err, VaultRecoveryError::InconsistentShares { .. }),
                "expected InconsistentShares, got {err:?}"
            );

            // Byzantine filtering MUST identify x = 3 as Byzantine and recover exact P(6)!
            let res = recover_with_byzantine_filtering(target_x, &blinded, threshold).unwrap();
            assert_eq!(res.recovered_share, expected_share);
            assert_eq!(res.byzantine_helper_xs, vec![3]);
            assert_eq!(res.honest_helper_xs, vec![1, 2, 4, 5]);
        }

        // Case 2: (3, 8) -> target_x = 8, 7 helpers {1..=7}, f = 2 Byzantine helpers (m = t + 2f = 7).
        {
            let secret = 777_888_999_111u128;
            let threshold = 3;
            let all_xs = [1u64, 2, 3, 4, 5, 6, 7, 8];
            let all_shares = shamir_split(secret, &all_xs, threshold);
            let (target_x, expected_share) = all_shares[7];
            let helper_shares = &all_shares[..7];

            let mut blinded = run_full_herzberg_blinding(target_x, helper_shares, threshold);

            // Corrupt TWO helpers (x = 1 and x = 6).
            blinded[0].1 = add_mod(blinded[0].1, 13_371);
            blinded[5].1 = sub_mod(blinded[5].1, 55_555);

            assert!(matches!(
                recover_single_share_at_x(target_x, &blinded, threshold),
                Err(VaultRecoveryError::InconsistentShares { .. })
            ));

            let res = recover_with_byzantine_filtering(target_x, &blinded, threshold).unwrap();
            assert_eq!(res.recovered_share, expected_share);
            assert_eq!(res.byzantine_helper_xs, vec![1, 6]);
            assert_eq!(res.honest_helper_xs, vec![2, 3, 4, 5, 7]);
        }

        // Case 3: (5, 8) -> target_x = 8, 7 helpers {1..=7}, f = 1 Byzantine helper (m = t + 2f = 7).
        {
            let secret = PRIME_P - 12345;
            let threshold = 5;
            let all_xs = [1u64, 2, 3, 4, 5, 6, 7, 8];
            let all_shares = shamir_split(secret, &all_xs, threshold);
            let (target_x, expected_share) = all_shares[7];
            let helper_shares = &all_shares[..7];

            let mut blinded = run_full_herzberg_blinding(target_x, helper_shares, threshold);
            blinded[4].1 = add_mod(blinded[4].1, 1);

            let res = recover_with_byzantine_filtering(target_x, &blinded, threshold).unwrap();
            assert_eq!(res.recovered_share, expected_share);
            assert_eq!(res.byzantine_helper_xs, vec![5]);
            assert_eq!(res.honest_helper_xs, vec![1, 2, 3, 4, 6, 7]);
        }

        // Case 4: Ambiguous Byzantine count (m = 4, t = 3, f = 1 -> m < t + 2f) MUST fail closed!
        {
            let secret = 12345u128;
            let threshold = 3;
            let all_xs = [1u64, 2, 3, 4, 5];
            let all_shares = shamir_split(secret, &all_xs, threshold);
            let (target_x, _) = all_shares[4];
            let mut blinded = run_full_herzberg_blinding(target_x, &all_shares[..4], threshold);
            blinded[1].1 = add_mod(blinded[1].1, 77);

            let err = recover_with_byzantine_filtering(target_x, &blinded, threshold).unwrap_err();
            assert!(
                matches!(err, VaultRecoveryError::ByzantineRecoveryFailed { .. }),
                "ambiguous Byzantine case must fail closed, got {err:?}"
            );
        }
    }

    #[test]
    fn test_c16_and_h21_verifiable_bivariate_blinding_berlekamp_welch_32_and_pre_snapshot_binding() {
        // C-16 regression: 1 Byzantine helper injects constant offset C != 0 into its blinding
        // polynomial -> MUST be disqualified by verify_bivariate_blinding_round AND rejected by
        // compute_blinded_helper_share, leaving honest helpers recovering exact P(target_x)!
        let secret = 999_888_777u128;
        let threshold = 3;
        let all_xs = [1u64, 2, 3, 4, 5, 6];
        let all_shares = shamir_split(secret, &all_xs, threshold);
        let (target_x, expected_share) = all_shares[5];
        let helper_shares = &all_shares[..5];
        let helper_xs: Vec<u64> = helper_shares.iter().map(|&(x, _)| x).collect();

        let mut dealer_rows: Vec<Vec<BivariateBlindingRow>> = helper_xs
            .iter()
            .map(|&dx| prepare_recovery_blinding(dx, target_x, &helper_xs, threshold).unwrap())
            .collect();
        // Byzantine dealer x = 3 adds constant offset C = 777 to every helper's row!
        for row in &mut dealer_rows[2] {
            row.row_coeffs[0] = add_mod(row.row_coeffs[0], 777);
        }
        // Direct use of the poisoned row in compute_blinded_helper_share MUST fail closed!
        assert!(compute_blinded_helper_share(
            helper_xs[0],
            helper_shares[0].1,
            target_x,
            &helper_xs,
            threshold,
            &[dealer_rows[2][0].clone()],
            &[],
        )
        .is_err());

        // Round verification disqualifies Byzantine dealer x = 3 and preserves honest liveness!
        let verified =
            verify_bivariate_blinding_round(target_x, &helper_xs, threshold, &dealer_rows).unwrap();
        assert_eq!(verified.disqualified_dealers, vec![3]);
        assert_eq!(verified.qualified_dealers, vec![1, 2, 4, 5]);
        let mut all_cross = Vec::new();
        for (j, &xj) in helper_xs.iter().enumerate() {
            all_cross.extend(
                emit_peer_cross_evaluations(xj, &helper_xs, &verified.per_helper_rows[j]).unwrap(),
            );
        }
        let blinded: Vec<(u64, u128)> = helper_shares
            .iter()
            .enumerate()
            .map(|(j, &(xj, own_share))| {
                let b = compute_blinded_helper_share(
                    xj,
                    own_share,
                    target_x,
                    &helper_xs,
                    threshold,
                    &verified.per_helper_rows[j],
                    &all_cross,
                )
                .unwrap();
                (xj, b)
            })
            .collect();
        assert_eq!(
            recover_single_share_at_x(target_x, &blinded, threshold).unwrap(),
            expected_share
        );

        // H-21 regression #1: m = 32, t = 16 unrecoverable slot MUST finish in milliseconds
        // (Berlekamp-Welch O(m^3) instead of C(32, 16) = 601M exponential DoS!).
        let xs_32: Vec<u64> = (1..=32).collect();
        let shares_32 = shamir_split(123_456_789, &xs_32, 16);
        let mut corrupt_32 = shares_32.clone();
        // Corrupt 9 helpers (> e = (32 - 16)/2 = 8): unrecoverable, must return fast!
        for i in 0..9 {
            corrupt_32[i].1 = add_mod(corrupt_32[i].1, 42 + i as u128);
        }
        let t0 = std::time::Instant::now();
        let err_32 = recover_with_byzantine_filtering(99, &corrupt_32, 16).unwrap_err();
        assert!(matches!(err_32, VaultRecoveryError::ByzantineRecoveryFailed { .. }));
        assert!(
            t0.elapsed().as_millis() < 500,
            "H-21: Berlekamp-Welch decoding took {:?}, must be polynomial-time!",
            t0.elapsed()
        );
        // Corrupt 8 helpers (== e = 8): Berlekamp-Welch recovers exact P(99) fast!
        let mut recoverable_32 = shares_32;
        for i in 0..8 {
            recoverable_32[i].1 = add_mod(recoverable_32[i].1, 100 + i as u128);
        }
        let expected_99 = lagrange_eval_at(&recoverable_32[8..24], 99);
        let res_32 = recover_with_byzantine_filtering(99, &recoverable_32, 16).unwrap();
        assert_eq!(res_32.recovered_share, expected_99);
        assert_eq!(res_32.byzantine_helper_xs.len(), 8);

        // H-21 regression #2: Pre-snapshot SingleShareVault ownership binding (even after only 1 write!).
        let dir = TempVaultDir::new("h21_pre_snapshot_binding");
        let div = DiversityProfile::new(
            OsKernelFamily::Linux,
            CpuArchFamily::X86_64,
            CompilerLineage::RustcLlvm,
            "DE-FRA-1",
        );
        {
            let mut v = SingleShareVault::open_or_create(dir.path(), 7, 4, 32, div.clone()).unwrap();
            v.put_slot(PersistedSingleShareSlot::new(0, 0, 555).unwrap())
                .unwrap();
        }
        // Reopening with wrong validator_x = 8 BEFORE 64 writes MUST fail closed!
        assert!(matches!(
            SingleShareVault::open_or_create(dir.path(), 8, 4, 32, div),
            Err(VaultRecoveryError::SingleShareInvariantViolation(_))
        ));
    }

    #[test]
    fn test_4d_diversity_profile_and_single_share_invariant_rejection() {
        // 4D committee diversity evaluation across 4 validators with threshold t = 3.
        let diverse_committee = vec![
            DiversityProfile::new(
                OsKernelFamily::Linux,
                CpuArchFamily::X86_64,
                CompilerLineage::RustcLlvm,
                "DE-FRA",
            ),
            DiversityProfile::new(
                OsKernelFamily::OpenBsd,
                CpuArchFamily::Aarch64,
                CompilerLineage::RustcCranelift,
                "CH-ZRH",
            ),
            DiversityProfile::new(
                OsKernelFamily::FreeBsd,
                CpuArchFamily::RiscV64,
                CompilerLineage::RustcGcc,
                "JP-TYO",
            ),
            DiversityProfile::new(
                OsKernelFamily::Illumos,
                CpuArchFamily::PowerPc64,
                CompilerLineage::GccRs,
                "IS-RKV",
            ),
        ];
        assert_eq!(
            diverse_committee[0].distinct_dimensions_from(&diverse_committee[1]),
            4
        );
        let report = CommitteeDiversityReport::evaluate(&diverse_committee, 3);
        assert!(report.resists_single_dimension_compromise);
        assert_eq!(report.distinct_os_kernels, 4);
        assert_eq!(report.distinct_cpu_archs, 4);
        assert_eq!(report.distinct_compilers, 4);
        assert_eq!(report.distinct_jurisdictions, 4);

        // Monoculture committee (3 Linux nodes >= threshold 3) must flag correlated risk.
        let monoculture = vec![
            diverse_committee[0].clone(),
            DiversityProfile::new(
                OsKernelFamily::Linux,
                CpuArchFamily::Aarch64,
                CompilerLineage::RustcCranelift,
                "CH-ZRH",
            ),
            DiversityProfile::new(
                OsKernelFamily::Linux,
                CpuArchFamily::RiscV64,
                CompilerLineage::RustcGcc,
                "JP-TYO",
            ),
            diverse_committee[3].clone(),
        ];
        let mono_report = CommitteeDiversityReport::evaluate(&monoculture, 3);
        assert!(!mono_report.resists_single_dimension_compromise);
        assert_eq!(mono_report.max_os_concentration, 3);

        // Single-share vault MUST reject an underlying store polluted with 2 shares in one slot!
        let dir = TempVaultDir::new("multi_share_reject");
        {
            let mut raw_store =
                CrashSafeChainStore::open(dir.path().join(CHAIN_STORE_SUBDIR)).unwrap();
            raw_store
                .append_wal(&WalDeltaEvent::ShieldedBucketUpdate {
                    bucket_id: 0,
                    pss_epoch: 1,
                    slots: vec![PersistedShieldedSlot {
                        bucket_id: 0,
                        slot_id: 0,
                        shares: vec![111, 222], // VIOLATION: peer share stored!
                    }],
                    fee_burned: 0,
                })
                .unwrap();
        }
        let err = SingleShareVault::open_or_create(
            dir.path(),
            1,
            4,
            DEFAULT_RECOVERY_PAD_KEY_BYTES,
            diverse_committee[0].clone(),
        )
        .unwrap_err();
        assert!(
            matches!(err, VaultRecoveryError::SingleShareInvariantViolation(_)),
            "expected SingleShareInvariantViolation, got {err:?}"
        );
    }

    #[test]
    fn test_r5_c10_m07_bivariate_dealer_quorum_dedup_and_pss_epoch_monotonicity() {
        let target_x = 1u64;
        let helper_xs = [2u64, 3, 4, 5];
        let threshold = 3usize;

        // C-10 #1: Single adversarial dealer MUST fail verify_bivariate_blinding_round (< threshold).
        let d2 = prepare_recovery_blinding(2, target_x, &helper_xs, threshold).unwrap();
        assert!(matches!(
            verify_bivariate_blinding_round(target_x, &helper_xs, threshold, &[d2.clone()]),
            Err(VaultRecoveryError::ByzantineRecoveryFailed { .. })
        ));

        // C-10 #2: Duplicate dealer_x (3 copies of dealer 2) MUST be deduplicated and rejected!
        assert!(matches!(
            verify_bivariate_blinding_round(
                target_x,
                &helper_xs,
                threshold,
                &[d2.clone(), d2.clone(), d2.clone()]
            ),
            Err(VaultRecoveryError::ByzantineRecoveryFailed { .. })
        ));

        // C-10 #3: Non-helper dealer_x = 99 MUST be rejected!
        let d3 = prepare_recovery_blinding(3, target_x, &helper_xs, threshold).unwrap();
        let d99 = prepare_recovery_blinding(99, target_x, &helper_xs, threshold).unwrap();
        assert!(matches!(
            verify_bivariate_blinding_round(
                target_x,
                &helper_xs,
                threshold,
                &[d2.clone(), d3.clone(), d99]
            ),
            Err(VaultRecoveryError::ByzantineRecoveryFailed { .. })
        ));

        // C-10 #4: compute_blinded_helper_share rejects < threshold rows AND duplicate dealer_x!
        assert!(
            compute_blinded_helper_share(2, 12345, target_x, &helper_xs, threshold, &[d2[0].clone()], &[])
                .is_err()
        );
        assert!(
            compute_blinded_helper_share(
                2,
                12345,
                target_x,
                &helper_xs,
                threshold,
                &[d2[0].clone(), d2[0].clone(), d2[0].clone()],
                &[]
            )
            .is_err()
        );

        let d4 = prepare_recovery_blinding(4, target_x, &helper_xs, threshold).unwrap();
        let verified = verify_bivariate_blinding_round(
            target_x,
            &helper_xs,
            threshold,
            &[d2, d3, d4],
        )
        .unwrap();
        assert_eq!(verified.qualified_dealers.len(), 3);

        // M-07: SingleShareVault rejects stale pss_epoch < self.pss_epoch in put_slots_batch!
        let dir = TempVaultDir::new("r5_m07_pss_mono");
        let mut vault = SingleShareVault::open_or_create(
            dir.path(),
            2,
            4,
            DEFAULT_RECOVERY_PAD_KEY_BYTES,
            DiversityProfile::new(
                OsKernelFamily::Linux,
                CpuArchFamily::X86_64,
                CompilerLineage::RustcLlvm,
                "US-NYC",
            ),
        )
        .unwrap();
        vault
            .put_slots_batch(
                0,
                5,
                &[PersistedSingleShareSlot {
                    bucket_id: 0,
                    slot_id: 0,
                    share_i: 999,
                }],
            )
            .unwrap();
        assert_eq!(vault.pss_epoch(), 5);
        assert!(vault
            .put_slots_batch(
                0,
                4,
                &[PersistedSingleShareSlot {
                    bucket_id: 0,
                    slot_id: 0,
                    share_i: 111,
                }],
            )
            .is_err());
        assert_eq!(vault.get_slot(0, 0).unwrap().share_i, 999);

        // H-11 regression: 1-row spoofed dealer submission tagged with honest helper's dealer_x
        // MUST NOT squat in seen_dealers or DoS honest helper's valid rows arriving later!
        let spoofed_d2 = vec![BivariateBlindingRow {
            dealer_x: 2,
            recipient_x: 2,
            row_coeffs: vec![1, 2, 3],
            auth_tag: [0u8; 32],
        }];
        let honest_d2 = prepare_recovery_blinding(2, target_x, &helper_xs, threshold).unwrap();
        let honest_d3 = prepare_recovery_blinding(3, target_x, &helper_xs, threshold).unwrap();
        let honest_d4 = prepare_recovery_blinding(4, target_x, &helper_xs, threshold).unwrap();
        let verified_h11 = verify_bivariate_blinding_round(
            target_x,
            &helper_xs,
            threshold,
            &[spoofed_d2, honest_d2, honest_d3, honest_d4],
        )
        .expect("H-11: spoofed 1-row dealer submission must not squat honest dealer_x");
        assert_eq!(verified_h11.qualified_dealers, vec![2, 3, 4]);
        assert!(!verified_h11.disqualified_dealers.contains(&2));

        // M-12 regression: compute_blinded_helper_share rejects own_x == 0 and own_x == target_x!
        assert!(
            compute_blinded_helper_share(
                0,
                42,
                target_x,
                &helper_xs,
                threshold,
                &verified_h11.per_helper_rows[0],
                &[]
            )
            .is_err()
        );
        assert!(
            compute_blinded_helper_share(
                target_x,
                42,
                target_x,
                &helper_xs,
                threshold,
                &verified_h11.per_helper_rows[0],
                &[]
            )
            .is_err()
        );

        // M-13 regression: checkpoint fails closed when buckets have mixed PSS epochs!
        vault
            .put_slots_batch(
                1,
                7,
                &[PersistedSingleShareSlot {
                    bucket_id: 1,
                    slot_id: 0,
                    share_i: 222,
                }],
            )
            .unwrap();
        assert_eq!(vault.bucket_pss_epoch(0), 5);
        assert_eq!(vault.bucket_pss_epoch(1), 7);
        assert!(vault.checkpoint().is_err(), "M-13: mixed bucket PSS epochs must block checkpoint");
    }

    #[test]
    fn test_r7_h06_and_m07_distributed_bivariate_symmetry_and_vault_epoch_integrity() {
        // H-06: Distributed Byzantine constant-offset attack:
        // Dealer x=2 sends every helper j the degree-1 row f_{2,j}(X) = C - (C/target_x)*X
        // which passes local f_{2,j}(target_x) == 0 yet violates pairwise symmetry!
        let target_x = 1u64;
        let helper_xs = [2u64, 3, 4, 5];
        let threshold = 3usize;
        let secret = 888_888u128;
        let all_xs = [1u64, 2, 3, 4, 5];
        let all_shares = shamir_split(secret, &all_xs, threshold);
        let expected_share = all_shares[0].1;

        let round_id_h06 = 77u64;
        // Distinct isolated pairwise keys K_{min(a,b), max(a,b)} shared ONLY between pair {a, b}!
        let make_pairwise_map = |own: u64| -> BTreeMap<u64, [u8; 32]> {
            let mut m = BTreeMap::new();
            for &peer in &helper_xs {
                let lo = own.min(peer);
                let hi = own.max(peer);
                let mut pre = [0u8; 16];
                pre[0..8].copy_from_slice(&lo.to_le_bytes());
                pre[8..16].copy_from_slice(&hi.to_le_bytes());
                m.insert(peer, sha3_256_domain(b"TEST_PAIRWISE_VR_KEY", &pre));
            }
            m
        };
        let pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = helper_xs
            .iter()
            .map(|&hx| (hx, make_pairwise_map(hx)))
            .collect();

        let c_offset = 123_456u128;
        let slope = sub_mod(0, mul_mod(c_offset, try_inv_mod(target_x as u128).unwrap()));
        let evil_d2: Vec<BivariateBlindingRow> = helper_xs
            .iter()
            .map(|&hx| {
                let mut row = BivariateBlindingRow {
                    dealer_x: 2,
                    recipient_x: hx,
                    row_coeffs: vec![c_offset, slope, 0],
                    auth_tag: [0u8; 32],
                };
                row.authenticate(&pairwise_maps[&2][&hx], round_id_h06);
                row
            })
            .collect();
        // Confirm every helper's local check f(target_x) == 0 passes on the evil row!
        for row in &evil_d2 {
            assert_eq!(row.eval_at(target_x as u128), 0);
            assert_eq!(row.blind_at_zero(), c_offset);
        }

        let d3 = prepare_authenticated_recovery_blinding(
            3,
            target_x,
            round_id_h06,
            &helper_xs,
            threshold,
            &pairwise_maps[&3],
        )
        .unwrap();
        let d4 = prepare_authenticated_recovery_blinding(
            4,
            target_x,
            round_id_h06,
            &helper_xs,
            threshold,
            &pairwise_maps[&4],
        )
        .unwrap();
        let d5 = prepare_authenticated_recovery_blinding(
            5,
            target_x,
            round_id_h06,
            &helper_xs,
            threshold,
            &pairwise_maps[&5],
        )
        .unwrap();

        // Each helper j holds ONLY its own private incoming rows (never centralized!).
        let per_helper_raw: Vec<Vec<BivariateBlindingRow>> = (0..helper_xs.len())
            .map(|j| vec![evil_d2[j].clone(), d3[j].clone(), d4[j].clone(), d5[j].clone()])
            .collect();

        // Helpers exchange ONLY pairwise-authenticated scalar cross-evaluations f_{k,i}(x_j).
        let mut all_cross = Vec::new();
        for (j, &xj) in helper_xs.iter().enumerate() {
            all_cross.extend(
                emit_authenticated_peer_cross_evaluations(
                    xj,
                    round_id_h06,
                    &helper_xs,
                    &per_helper_raw[j],
                    &pairwise_maps[&xj],
                )
                .unwrap(),
            );
        }

        // Direct compute_blinded_helper_share_authenticated on unfiltered rows MUST FAIL CLOSED!
        assert!(matches!(
            compute_blinded_helper_share_authenticated(
                helper_xs[0],
                all_shares[1].1,
                target_x,
                round_id_h06,
                &helper_xs,
                threshold,
                &per_helper_raw[0],
                &all_cross,
                &pairwise_maps[&helper_xs[0]],
            ),
            Err(VaultRecoveryError::InconsistentShares { .. })
        ));

        // H-03: Injecting unauthenticated poisoned cross-evals MUST be ignored without DoS or bypass!
        let mut cross_with_forged = all_cross.clone();
        for &hx in &helper_xs {
            for &peer in &helper_xs {
                if hx == peer {
                    continue;
                }
                cross_with_forged.push(PeerCrossEvaluation {
                    dealer_x: 3,
                    from_helper_x: peer,
                    to_helper_x: hx,
                    eval_value: PRIME_P + 77,
                    auth_tag: [0xEEu8; 32],
                });
            }
        }

        // Distributed per-helper filter disqualifies evil dealer 2 and recovers EXACT P(target_x)!
        let mut blinded = Vec::new();
        for (j, &xj) in helper_xs.iter().enumerate() {
            let (verified_rows, disq) = filter_verified_helper_rows(
                xj,
                target_x,
                round_id_h06,
                &helper_xs,
                threshold,
                &per_helper_raw[j],
                &cross_with_forged,
                &pairwise_maps[&xj],
            )
            .unwrap();
            assert_eq!(disq, vec![2]);
            let bs = compute_blinded_helper_share_authenticated(
                xj,
                all_shares[j + 1].1,
                target_x,
                round_id_h06,
                &helper_xs,
                threshold,
                &verified_rows,
                &cross_with_forged,
                &pairwise_maps[&xj],
            )
            .unwrap();
            blinded.push((xj, bs));
        }
        assert_eq!(
            recover_single_share_at_x(target_x, &blinded, threshold).unwrap(),
            expected_share
        );

        // M-07: SingleShareVault::put_slot defaults unseen buckets to self.pss_epoch (NOT 0),
        // keeping uniform epoch so checkpoint() succeeds, and apply_recovered_slot rejects stale epoch!
        let dir = TempVaultDir::new("r7_m07_vault_epoch");
        let mut vault = SingleShareVault::open_or_create(
            dir.path(),
            1,
            4,
            DEFAULT_RECOVERY_PAD_KEY_BYTES,
            DiversityProfile::new(
                OsKernelFamily::Linux,
                CpuArchFamily::X86_64,
                CompilerLineage::RustcLlvm,
                "CH-ZRH",
            ),
        )
        .unwrap();
        vault
            .put_slots_batch(
                0,
                5,
                &[PersistedSingleShareSlot::new(0, 0, 100).unwrap()],
            )
            .unwrap();
        // Putting a slot into a brand-new bucket 2 must stamp bucket 2 with self.pss_epoch = 5!
        vault
            .put_slot(PersistedSingleShareSlot::new(2, 0, 200).unwrap())
            .unwrap();
        assert_eq!(vault.bucket_pss_epoch(2), 5);
        assert!(vault.has_uniform_pss_epoch());
        vault.checkpoint().expect("uniform epoch checkpoint must succeed");

        // Stale recovered share at epoch 4 MUST be rejected!
        assert!(vault.apply_recovered_slot(0, 0, 4, 999).is_err());
        assert_eq!(vault.get_slot(0, 0).unwrap().share_i, 100);
        // Current-epoch recovered share at epoch 5 succeeds!
        vault.apply_recovered_slot(0, 0, 5, 777).unwrap();
        assert_eq!(vault.get_slot(0, 0).unwrap().share_i, 777);
    }

    #[test]
    fn test_r9_h04_and_l05_byzantine_herzberg_resilience_and_jurisdiction_normalization() {
        // L-05: Case-folded / whitespace-padded jurisdictions cannot bypass monoculture cap,
        // and empty/whitespace jurisdictions fail closed.
        let spoofed_monoculture = vec![
            DiversityProfile::new(OsKernelFamily::Linux, CpuArchFamily::X86_64, CompilerLineage::RustcLlvm, "US-East"),
            DiversityProfile::new(OsKernelFamily::FreeBsd, CpuArchFamily::Aarch64, CompilerLineage::RustcCranelift, " us-east "),
            DiversityProfile::new(OsKernelFamily::OpenBsd, CpuArchFamily::RiscV64, CompilerLineage::GccRs, "US-EAST"),
            DiversityProfile::new(OsKernelFamily::MacOs, CpuArchFamily::Other(1), CompilerLineage::Other(1), "EU-Central"),
        ];
        let rep = CommitteeDiversityReport::evaluate(&spoofed_monoculture, 3);
        assert_eq!(rep.distinct_jurisdictions, 2);
        assert_eq!(rep.max_jurisdiction_concentration, 3);
        assert!(!rep.resists_single_dimension_compromise);
        assert_eq!(
            spoofed_monoculture[0].distinct_dimensions_from(&spoofed_monoculture[1]),
            3
        );

        let empty_jur = vec![
            DiversityProfile::new(OsKernelFamily::Linux, CpuArchFamily::X86_64, CompilerLineage::RustcLlvm, "   "),
            DiversityProfile::new(OsKernelFamily::FreeBsd, CpuArchFamily::Aarch64, CompilerLineage::RustcCranelift, "CH"),
            DiversityProfile::new(OsKernelFamily::OpenBsd, CpuArchFamily::RiscV64, CompilerLineage::GccRs, "SG"),
            DiversityProfile::new(OsKernelFamily::MacOs, CpuArchFamily::Other(1), CompilerLineage::Other(1), "JP"),
        ];
        let rep_empty = CommitteeDiversityReport::evaluate(&empty_jur, 3);
        assert!(!rep_empty.resists_single_dimension_compromise);

        // H-04 / HIGH-19: m = 6 helpers, t = 3 (f_max = 1, m == t + 2*f_max + 1). Byzantine helper x = 7 sends:
        // (a) non-canonical eval_value >= PRIME_P + bogus cross-evals for honest dealers, AND
        // (b) a valid row to helpers {2,3,4,6} but a CORRUPT row to honest helper 5 (desync attack!).
        let target_x = 1u64;
        let helper_xs = [2u64, 3, 4, 5, 6, 7];
        let threshold = 3usize;
        let round_id = 42u64;
        let secret = 0xCAFE_BABE_1234_5678u128;
        let c1 = 0x1111_2222u128;
        let c2 = 0x3333_4444u128;
        let eval_secret = |x: u64| {
            let xm = x as u128;
            add_mod(
                secret,
                add_mod(mul_mod(c1, xm), mul_mod(c2, mul_mod(xm, xm))),
            )
        };
        let expected_target = eval_secret(target_x);

        // C-03 / H-04: Distinct per-pair channel keys K_{min(a,b), max(a,b)} AND non-repudiable
        // per-helper asymmetric WOTS+ broadcast keys (NO helper ever holds another helper's
        // signing key or another pair's channel key!).
        let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
        let mut signers: BTreeMap<u64, crate::safety_finality::HashOtsValidatorKey> = BTreeMap::new();
        let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
        for &hx in &helper_xs {
            let mut m = BTreeMap::new();
            for &peer in &helper_xs {
                let lo = hx.min(peer);
                let hi = hx.max(peer);
                let mut pre = [0u8; 16];
                pre[0..8].copy_from_slice(&lo.to_le_bytes());
                pre[8..16].copy_from_slice(&hi.to_le_bytes());
                m.insert(peer, sha3_256_domain(b"TEST_VR_PAIRWISE_C03", &pre));
            }
            pairwise_maps.insert(hx, m);
            let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                hx,
                [0x40u8 + hx as u8; 32],
                5,
            );
            verifier.register_public_key(signer.public_key());
            signers.insert(hx, signer);
        }

        // Honest dealers 2, 3, 4, 5, 6 deal pairwise-authenticated symmetric bivariate rows.
        let mut honest_dealer_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
        for &dx in &[2u64, 3, 4, 5, 6] {
            honest_dealer_rows.insert(
                dx,
                prepare_authenticated_recovery_blinding(
                    dx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &pairwise_maps[&dx],
                )
                .unwrap(),
            );
        }
        // Byzantine dealer 7 deals a valid symmetric bivariate polynomial to 2, 3, 4, 6, 7,
        // then corrupts helper 5's row (index 3) and re-authenticates it with K_{7, 5}!
        let mut evil_d7 = prepare_authenticated_recovery_blinding(
            7,
            target_x,
            round_id,
            &helper_xs,
            threshold,
            &pairwise_maps[&7],
        )
        .unwrap();
        evil_d7[3].row_coeffs[0] = add_mod(evil_d7[3].row_coeffs[0], 777);
        evil_d7[3].authenticate(&pairwise_maps[&7][&5], round_id);

        // H-04 #1: Prepend an unauthenticated garbage row claiming dealer_x = 2 (row squatting
        // attack) AND a non-canonical row (>= PRIME_P) to every honest helper's incoming_rows!
        // Must NEVER abort emit_peer_cross_evaluations and must NEVER squat on honest dealer 2!
        let mut per_helper_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
        for (idx, &hx) in helper_xs.iter().enumerate() {
            let mut rows = vec![
                BivariateBlindingRow {
                    dealer_x: 2,
                    recipient_x: hx,
                    row_coeffs: vec![999, 888, 777],
                    auth_tag: [0xBAu8; 32],
                },
                BivariateBlindingRow {
                    dealer_x: 7,
                    recipient_x: hx,
                    row_coeffs: vec![PRIME_P + 9, 1, 2],
                    auth_tag: [0x00u8; 32],
                },
            ];
            for &dx in &[2u64, 3, 4, 5, 6] {
                rows.push(honest_dealer_rows[&dx][idx].clone());
            }
            rows.push(evil_d7[idx].clone());
            per_helper_rows.insert(hx, rows);
        }
        // Verify H-04 non-canonical skip on raw emit_peer_cross_evaluations too!
        assert!(
            !emit_peer_cross_evaluations(2, &helper_xs, &per_helper_rows[&2])
                .unwrap()
                .is_empty(),
            "H-04: single non-canonical row must not globally abort emit_peer_cross_evaluations"
        );

        // Emit pairwise-authenticated cross-evals from honest helpers 2, 3, 4, 5, 6.
        let mut all_cross = Vec::new();
        for &hx in &[2u64, 3, 4, 5, 6] {
            all_cross.extend(
                emit_authenticated_peer_cross_evaluations(
                    hx,
                    round_id,
                    &helper_xs,
                    &per_helper_rows[&hx],
                    &pairwise_maps[&hx],
                )
                .unwrap(),
            );
        }
        // Byzantine helper 7 injects non-canonical (>= PRIME_P) cross-evals on its own pairwise keys!
        for &honest_h in &[2u64, 3, 4, 5, 6] {
            let mut bad_nc = PeerCrossEvaluation {
                dealer_x: 2,
                from_helper_x: 7,
                to_helper_x: honest_h,
                eval_value: PRIME_P + 5,
                auth_tag: [0u8; 32],
            };
            bad_nc.authenticate(&pairwise_maps[&7][&honest_h], round_id);
            all_cross.push(bad_nc);
        }

        // Stage 1: Honest helpers emit non-repudiably signed complaints.
        let mut all_complaints = Vec::new();
        for &hx in &[2u64, 3, 4, 5, 6] {
            all_complaints.extend(
                emit_blinding_complaints(
                    hx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &all_cross,
                    &pairwise_maps[&hx],
                    &signers[&hx],
                )
                .unwrap(),
            );
        }

        // C-03 attack 1: Byzantine helper 7 tries to forge a BlindingComplaint claiming accuser_x = 2
        // (using helper 7's own signing key) to force honest dealer 3 to leak helper 2's row!
        let mut forged_complaint =
            BlindingComplaint::new_signed(round_id, 3, 2, None, &signers[&7]);
        forged_complaint.sig.validator_id = 2; // spoofed validator_id mismatch!
        assert!(!forged_complaint.verify_auth(&verifier));
        all_complaints.push(forged_complaint);

        // Stage 2: Honest dealers 2, 3, 4, 5, 6 answer complaints; Byzantine dealer 7 withholds!
        let mut all_resolutions = Vec::new();
        for &dx in &[2u64, 3, 4, 5, 6] {
            let res = answer_blinding_complaints(
                dx,
                round_id,
                &helper_xs,
                threshold,
                &honest_dealer_rows[&dx],
                &all_complaints,
                &verifier,
                &signers[&dx],
            )
            .unwrap();
            assert!(
                res.is_empty(),
                "C-03: forged complaint claiming honest helper 2 must NEVER leak honest dealer {dx}'s row"
            );
            all_resolutions.extend(res);
        }

        // C-03 attack 2: Byzantine helper 7 tries 1-message DoS by forging an invalid
        // BlindingResolution claiming dealer_x = 2! Must fail verification and NOT disqualify 2!
        let mut forged_res = BlindingResolution::new_signed(
            round_id,
            2,
            3,
            BivariateBlindingRow {
                dealer_x: 2,
                recipient_x: 3,
                row_coeffs: vec![999, 888, 777],
                auth_tag: [0u8; 32],
            },
            &signers[&7],
        );
        forged_res.sig.validator_id = 2;
        assert!(!forged_res.verify_auth(&verifier));
        all_resolutions.push(forged_res);

        // Stage 3: ALL 5 honest helpers deterministically synchronize on qualified dealers {2,3,4,5,6}
        // (disqualifying Byzantine dealer 7 identically!) and recover EXACT P(target_x)!
        let mut blinded_shares = Vec::new();
        for &hx in &[2u64, 3, 4, 5, 6] {
            let (q_rows, disq) = resolve_distributed_blinding_round(
                hx,
                target_x,
                round_id,
                &helper_xs,
                threshold,
                &per_helper_rows[&hx],
                &all_cross,
                &all_complaints,
                &all_resolutions,
                &[],
                &[],
                &[],
                &pairwise_maps[&hx],
                &verifier,
            )
            .unwrap();
            assert_eq!(disq, vec![7], "C-03/H-04: all honest helpers must identically disqualify dealer 7");
            let mut acc = eval_secret(hx);
            for r in &q_rows {
                acc = add_mod(acc, r.blind_at_zero());
            }
            blinded_shares.push((hx, acc));
        }
        // Byzantine helper 7 submits a garbage blinded share too; Berlekamp-Welch filters it out!
        blinded_shares.push((7, 0xDEAD_BEEFu128));

        let rec = recover_with_byzantine_filtering(target_x, &blinded_shares, threshold)
            .expect("H-04: distributed Herzberg recovery must succeed under f=1 Byzantine helper");
        assert_eq!(rec.recovered_share, expected_target);
        assert_eq!(rec.byzantine_helper_xs, vec![7]);
    }

    #[test]
    fn test_r11_c04_h09_m09_bivariate_complaint_cap_mainnet_resolution_and_vault_epoch() {
        // 1. C-04: When m >= 3*threshold - 2 (e.g., t=3, m=7, f_max=2 == t-1), publicly
        // broadcasting t-1=2 rows would leak delta_k(Y) = B_k(0, Y) completely because
        // delta_k(target_x) == 0 is publicly known. Honest dealers MUST refuse to broadcast
        // > min(f_max, t - 2) = 1 row, and resolve_distributed_blinding_round MUST disqualify
        // any dealer with > 1 complaint or > 1 broadcast resolution.
        {
            let target_x = 1u64;
            let helper_xs = [2u64, 3, 4, 5, 6, 7, 8];
            let threshold = 3usize;
            let round_id = 91u64;
            assert_eq!(max_public_blinding_complaints(helper_xs.len(), threshold), 1);
            assert_eq!(max_public_blinding_complaints(4, 2), 0);

            let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
            let mut signers: BTreeMap<u64, crate::safety_finality::HashOtsValidatorKey> =
                BTreeMap::new();
            let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
            for &hx in &helper_xs {
                let mut m = BTreeMap::new();
                for &peer in &helper_xs {
                    let lo = hx.min(peer);
                    let hi = hx.max(peer);
                    let mut pre = [0u8; 16];
                    pre[0..8].copy_from_slice(&lo.to_le_bytes());
                    pre[8..16].copy_from_slice(&hi.to_le_bytes());
                    m.insert(peer, sha3_256_domain(b"TEST_VR_C04", &pre));
                }
                pairwise_maps.insert(hx, m);
                let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    hx,
                    [0x50u8 + hx as u8; 32],
                    5,
                );
                verifier.register_public_key(signer.public_key());
                signers.insert(hx, signer);
            }

            let d2_rows = prepare_authenticated_recovery_blinding(
                2,
                target_x,
                round_id,
                &helper_xs,
                threshold,
                &pairwise_maps[&2],
            )
            .unwrap();
            // Two Byzantine complainants (7, 8) complain against honest dealer 2 (2 == t - 1).
            let complaints = vec![
                BlindingComplaint::new_signed(round_id, 2, 7, None, &signers[&7]),
                BlindingComplaint::new_signed(round_id, 2, 8, None, &signers[&8]),
            ];
            let answered = answer_blinding_complaints(
                2,
                round_id,
                &helper_xs,
                threshold,
                &d2_rows,
                &complaints,
                &verifier,
                &signers[&2],
            )
            .unwrap();
            assert!(
                answered.is_empty(),
                "C-04: honest dealer must NEVER broadcast t-1=2 rows that leak delta_k(Y)"
            );
        }

        // 2. H-09: Mainnet-safe complaint-resolved blinding recovery when Byzantine dealer B5
        // withholds H4's row (resolved via signed BlindingResolution with auth_tag == [0;32])
        // and omits B5's cross-eval to H1!
        {
            let target_x = 1u64;
            let helper_xs = [2u64, 3, 4, 5, 6, 7]; // m=6, t=3, f_max=1, m == t + 2*f_max + 1
            let threshold = 3usize;
            let round_id = 92u64;
            let secret = 0xDEAD_C0DE_1122_3344u128;
            let shares = shamir_split(secret, &[1, 2, 3, 4, 5, 6, 7], threshold);
            let expected_target = shares[0].1;

            let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
            let mut signers: BTreeMap<u64, crate::safety_finality::HashOtsValidatorKey> =
                BTreeMap::new();
            let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
            for &hx in &helper_xs {
                let mut m = BTreeMap::new();
                for &peer in &helper_xs {
                    let lo = hx.min(peer);
                    let hi = hx.max(peer);
                    let mut pre = [0u8; 16];
                    pre[0..8].copy_from_slice(&lo.to_le_bytes());
                    pre[8..16].copy_from_slice(&hi.to_le_bytes());
                    m.insert(peer, sha3_256_domain(b"TEST_VR_H09", &pre));
                }
                pairwise_maps.insert(hx, m);
                let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    hx,
                    [0x60u8 + hx as u8; 32],
                    5,
                );
                verifier.register_public_key(signer.public_key());
                signers.insert(hx, signer);
            }

            let mut dealer_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for &dx in &helper_xs {
                dealer_rows.insert(
                    dx,
                    prepare_authenticated_recovery_blinding(
                        dx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &pairwise_maps[&dx],
                    )
                    .unwrap(),
                );
            }

            // Byzantine dealer 7 withholds helper 5's row in point-to-point delivery.
            let mut per_helper_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for (idx, &hx) in helper_xs.iter().enumerate() {
                let mut rows = Vec::new();
                for &dx in &helper_xs {
                    if dx == 7 && hx == 5 {
                        continue;
                    }
                    rows.push(dealer_rows[&dx][idx].clone());
                }
                per_helper_rows.insert(hx, rows);
            }

            let mut all_cross = Vec::new();
            for &hx in &[2u64, 3, 4, 5, 6] {
                all_cross.extend(
                    emit_authenticated_peer_cross_evaluations(
                        hx,
                        round_id,
                        &helper_xs,
                        &per_helper_rows[&hx],
                        &pairwise_maps[&hx],
                    )
                    .unwrap(),
                );
            }
            for ev in emit_authenticated_peer_cross_evaluations(
                7,
                round_id,
                &helper_xs,
                &per_helper_rows[&7],
                &pairwise_maps[&7],
            )
            .unwrap()
            {
                if ev.to_helper_x == 2 && ev.dealer_x == 2 {
                    continue; // Byzantine 7 omits cross-eval to H1 (x=2) for honest dealer 2
                }
                all_cross.push(ev);
            }

            // Helper 5 complains against dealer 7; Byzantine 7 falsely complains against dealer 2.
            let mut complaints = Vec::new();
            for &hx in &[2u64, 3, 4, 5, 6] {
                complaints.extend(
                    emit_blinding_complaints(
                        hx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &per_helper_rows[&hx],
                        &all_cross,
                        &pairwise_maps[&hx],
                        &signers[&hx],
                    )
                    .unwrap(),
                );
            }
            complaints.push(BlindingComplaint::new_signed(
                round_id,
                2,
                7,
                None,
                &signers[&7],
            ));
            let mut resolutions = answer_blinding_complaints(
                7,
                round_id,
                &helper_xs,
                threshold,
                &dealer_rows[&7],
                &complaints,
                &verifier,
                &signers[&7],
            )
            .unwrap();
            assert_eq!(resolutions.len(), 1);
            assert_eq!(resolutions[0].resolved_row.auth_tag, [0u8; 32]);
            let res_d2 = answer_blinding_complaints(
                2,
                round_id,
                &helper_xs,
                threshold,
                &dealer_rows[&2],
                &complaints,
                &verifier,
                &signers[&2],
            )
            .unwrap();
            assert_eq!(res_d2.len(), 1);
            resolutions.extend(res_d2);

            // Second-round broadcast consensus votes from honest helpers on broadcast resolutions (C-06).
            let mut resolution_votes = Vec::new();
            for &hx in &[2u64, 3, 4, 5, 6] {
                resolution_votes.extend(
                    emit_blinding_resolution_votes(
                        hx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &per_helper_rows[&hx],
                        &resolutions,
                        &pairwise_maps[&hx],
                        &verifier,
                        &signers[&hx],
                    )
                    .unwrap(),
                );
            }

            // All 5 honest helpers MUST succeed via both mainnet-safe resolution APIs!
            let mut blinded_shares = Vec::new();
            for (idx, &hx) in [2u64, 3, 4, 5, 6].iter().enumerate() {
                let own_share = shares[idx + 1].1;
                let resolved = resolve_distributed_blinding_round_verified(
                    hx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &all_cross,
                    &complaints,
                    &resolutions,
                    &resolution_votes,
                    &[],
                    &[],
                    &pairwise_maps[&hx],
                    &verifier,
                )
                .unwrap();
                let b1 = compute_blinded_helper_share_from_resolved(own_share, &resolved).unwrap();
                let b2 = compute_blinded_helper_share_authenticated_with_resolutions(
                    hx,
                    own_share,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &all_cross,
                    &complaints,
                    &resolutions,
                    &resolution_votes,
                    &[],
                    &[],
                    &pairwise_maps[&hx],
                    &verifier,
                )
                .unwrap();
                assert_eq!(b1, b2);
                blinded_shares.push((hx, b1));
            }
            assert_eq!(
                recover_single_share_at_x(target_x, &blinded_shares, threshold).unwrap(),
                expected_target
            );
        }

        // 3. M-09: SingleShareVault must NOT mislabel lower-epoch bucket shares as self.pss_epoch!
        {
            let dir = TempVaultDir::new("r11_m09_epoch_uniformity");
            let div = DiversityProfile::new(
                OsKernelFamily::Linux,
                CpuArchFamily::X86_64,
                CompilerLineage::RustcLlvm,
                "CH-ZRH",
            );
            {
                let mut v = SingleShareVault::open_or_create(
                    dir.path(),
                    1,
                    4,
                    DEFAULT_RECOVERY_PAD_KEY_BYTES,
                    div.clone(),
                )
                .unwrap();
                // Advance pss_epoch to 5 via empty-slot batch on bucket 0, then checkpoint.
                v.put_slots_batch(0, 5, &[]).unwrap();
                v.checkpoint().unwrap();
            }
            // Reopen: pss_epoch = 5, bucket_pss_epochs is empty because no slots were stored.
            let mut v = SingleShareVault::open_or_create(
                dir.path(),
                1,
                4,
                DEFAULT_RECOVERY_PAD_KEY_BYTES,
                div,
            )
            .unwrap();
            assert_eq!(v.pss_epoch(), 5);
            // Attempting to write an epoch-2 share into bucket 1 on an empty-bucket epoch-5 vault
            // MUST be rejected (cannot regress below self.pss_epoch)!
            assert!(
                v.put_slots_batch(1, 2, &[PersistedSingleShareSlot::new(1, 0, 42).unwrap()])
                    .is_err(),
                "M-09: must reject epoch regression below vault pss_epoch when bucket_pss_epochs is empty"
            );
            // Writing epoch-5 to bucket 0 and epoch-2 to bucket 1 makes has_uniform_pss_epoch false
            // and blocks checkpointing!
            v.put_slots_batch(0, 5, &[PersistedSingleShareSlot::new(0, 0, 10).unwrap()])
                .unwrap();
            v.put_slots_batch(1, 2, &[PersistedSingleShareSlot::new(1, 0, 20).unwrap()])
                .unwrap();
            assert!(!v.has_uniform_pss_epoch());
            assert!(v.checkpoint().is_err());
            // Catching bucket 1 up to epoch 5 restores uniformity and allows checkpointing.
            v.put_slots_batch(1, 5, &[PersistedSingleShareSlot::new(1, 0, 21).unwrap()])
                .unwrap();
            assert!(v.has_uniform_pss_epoch());
            v.checkpoint().unwrap();
        }
    }

    #[test]
    fn test_r12_c06_h08_h09_partially_consistent_resolution_pairwise_griefing_and_consensus_flow() {
        // =====================================================================
        // 1. C-06 + H-09: Under (m = 5, t = 3, f_max = 1), Byzantine dealer 6
        //    deals valid symmetric B_6(X, Y) to honest {2, 3, 4}, omits honest 5,
        //    and broadcasts a crafted BlindingResolution r(X) matching ONLY t-2=1
        //    honest helper (x=2) while contradicting x=3 and x=4.
        //    Second-round BlindingResolutionVote consensus MUST disqualify dealer 6
        //    identically across ALL 4 honest helpers {2, 3, 4, 5} (ZERO split and
        //    ZERO framed honest helpers!), and self-complaints MUST be ignored!
        // =====================================================================
        {
            let target_x = 1u64;
            let helper_xs = [2u64, 3, 4, 5, 6, 7]; // m = 6, t = 3, f_max = 1 (m == t + 2*f_max + 1)
            let threshold = 3usize;
            let round_id = 1206u64;
            let secret = 0xCAFE_BABE_1234_5678u128;
            let shares = shamir_split(secret, &[1, 2, 3, 4, 5, 6, 7], threshold);
            let expected_target = shares[0].1;

            let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
            let mut signers: BTreeMap<u64, crate::safety_finality::HashOtsValidatorKey> =
                BTreeMap::new();
            let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
            for &hx in &helper_xs {
                let mut m = BTreeMap::new();
                for &peer in &helper_xs {
                    let lo = hx.min(peer);
                    let hi = hx.max(peer);
                    let mut pre = [0u8; 16];
                    pre[0..8].copy_from_slice(&lo.to_le_bytes());
                    pre[8..16].copy_from_slice(&hi.to_le_bytes());
                    m.insert(peer, sha3_256_domain(b"TEST_VR_C06", &pre));
                }
                pairwise_maps.insert(hx, m);
                let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    hx,
                    [0x70u8 + hx as u8; 32],
                    6,
                );
                verifier.register_public_key(signer.public_key());
                signers.insert(hx, signer);
            }

            let mut dealer_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for &dx in &helper_xs {
                dealer_rows.insert(
                    dx,
                    prepare_authenticated_recovery_blinding(
                        dx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &pairwise_maps[&dx],
                    )
                    .unwrap(),
                );
            }

            let mut per_helper_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for &hx in &helper_xs {
                let mut rows = Vec::new();
                for &dx in &helper_xs {
                    // Byzantine dealer 7 withholds from honest helper 5!
                    if dx == 7 && hx == 5 {
                        continue;
                    }
                    let row = dealer_rows[&dx]
                        .iter()
                        .find(|r| r.recipient_x == hx)
                        .unwrap()
                        .clone();
                    rows.push(row);
                }
                per_helper_rows.insert(hx, rows);
            }

            let mut all_cross = Vec::new();
            for &hx in &helper_xs {
                all_cross.extend(
                    emit_authenticated_peer_cross_evaluations(
                        hx,
                        round_id,
                        &helper_xs,
                        &per_helper_rows[&hx],
                        &pairwise_maps[&hx],
                    )
                    .unwrap(),
                );
            }

            let mut complaints = Vec::new();
            for &hx in &[2u64, 3, 4, 5, 6] {
                complaints.extend(
                    emit_blinding_complaints(
                        hx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &per_helper_rows[&hx],
                        &all_cross,
                        &pairwise_maps[&hx],
                        &signers[&hx],
                    )
                    .unwrap(),
                );
            }
            // C-06: Byzantine dealer 7 also injects a self-complaint (accuser_x == dealer_x == 7).
            complaints.push(BlindingComplaint::new_signed(
                round_id,
                7,
                7,
                None,
                &signers[&7],
            ));

            // Construct partially-consistent degree-2 polynomial r(X) vanishing at target_x = 1,
            // matching TWO honest helpers {2, 3} (`t - 1 = 2`!) and contradicting {4, 6}!
            let true_row_5 = dealer_rows[&7]
                .iter()
                .find(|r| r.recipient_x == 5)
                .unwrap();
            let y2 = true_row_5.eval_at(2);
            let y3_tampered = add_mod(true_row_5.eval_at(3), 1);
            let inv2 = (PRIME_P + 1) / 2;
            let a = mul_mod(sub_mod(y3_tampered, mul_mod(2, y2)), inv2);
            let c0 = sub_mod(mul_mod(2, a), y2);
            let c1 = sub_mod(y2, mul_mod(3, a));
            let c2 = a;
            let crafted_row = BivariateBlindingRow {
                dealer_x: 7,
                recipient_x: 5,
                row_coeffs: vec![c0, c1, c2],
                auth_tag: [0u8; 32],
            };
            assert_eq!(crafted_row.eval_at(1), 0);
            assert_eq!(crafted_row.eval_at(2), y2);
            assert_eq!(crafted_row.eval_at(3), y3_tampered);

            let res_b7 =
                BlindingResolution::new_signed(round_id, 7, 5, crafted_row, &signers[&7]);
            let resolutions = vec![res_b7.clone()];

            // Round-2 broadcast consensus votes: honest {2, 3, 4, 6} vote truthfully;
            // Byzantine dealer 7 tries to self-approve (MUST be ignored under HIGH-19!).
            let mut res_votes = Vec::new();
            for &hx in &[2u64, 3, 4, 5, 6] {
                res_votes.extend(
                    emit_blinding_resolution_votes(
                        hx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &per_helper_rows[&hx],
                        &resolutions,
                        &pairwise_maps[&hx],
                        &verifier,
                        &signers[&hx],
                    )
                    .unwrap(),
                );
            }
            res_votes.push(BlindingResolutionVote::new_signed(
                round_id,
                7,
                5,
                res_b7.row_digest(),
                7,
                true,
                &signers[&7],
            ));

            // ALL 5 honest helpers {2, 3, 4, 5, 6} MUST disqualify dealer 7 identically!
            let mut blinded_shares = Vec::new();
            for (idx, &hx) in [2u64, 3, 4, 5, 6].iter().enumerate() {
                let resolved = resolve_distributed_blinding_round_verified(
                    hx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &all_cross,
                    &complaints,
                    &resolutions,
                    &res_votes,
                    &[],
                    &[],
                    &pairwise_maps[&hx],
                    &verifier,
                )
                .unwrap();
                assert_eq!(
                    resolved.disqualified_dealers(),
                    &[7],
                    "C-06/HIGH-19: helper {hx} must agree with all honest peers to disqualify dealer 7"
                );
                let bs = compute_blinded_helper_share_from_resolved(shares[idx + 1].1, &resolved)
                    .unwrap();
                blinded_shares.push((hx, bs));
            }
            blinded_shares.push((7, 0xBAD0_0001u128));
            let rec = recover_with_byzantine_filtering(target_x, &blinded_shares, threshold)
                .expect("C-06/HIGH-19: recovery must succeed without splitting honest helpers");
            assert_eq!(rec.recovered_share, expected_target);
            assert_eq!(rec.byzantine_helper_xs, vec![7]);
        }

        // =====================================================================
        // 2. H-08 + R16 HIGH-09: Unverified pairwise complaint griefing at f = 2
        //    on valid Byzantine-resilient (m = 9, t = 4, f_max = 2) is resolved via
        //    zero-leakage PairwiseBlindingResolution + PairwiseBlindingVote (0 rows
        //    revealed!), while forbidden-escalation f_max >= 2 regime (m = 7, t = 3)
        //    is rejected fail-closed by HIGH-09!
        // =====================================================================
        {
            let target_x = 1u64;
            let helper_xs = [2u64, 3, 4, 5, 6, 7, 8, 9, 10]; // m = 9, t = 4, f_max = 2, m == t + 2*f_max + 1
            let threshold = 4usize;
            let round_id = 1208u64;
            let secret = 0x1337_C0DE_9988_7766u128;
            let shares = shamir_split(secret, &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10], threshold);
            let expected_target = shares[0].1;

            let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
            let mut signers: BTreeMap<u64, crate::safety_finality::HashOtsValidatorKey> =
                BTreeMap::new();
            let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
            for &hx in &helper_xs {
                let mut m = BTreeMap::new();
                for &peer in &helper_xs {
                    let lo = hx.min(peer);
                    let hi = hx.max(peer);
                    let mut pre = [0u8; 16];
                    pre[0..8].copy_from_slice(&lo.to_le_bytes());
                    pre[8..16].copy_from_slice(&hi.to_le_bytes());
                    m.insert(peer, sha3_256_domain(b"TEST_VR_H08", &pre));
                }
                pairwise_maps.insert(hx, m);
                let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    hx,
                    [0x80u8 + hx as u8; 32],
                    7,
                );
                verifier.register_public_key(signer.public_key());
                signers.insert(hx, signer);
            }

            let mut dealer_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for &dx in &helper_xs {
                dealer_rows.insert(
                    dx,
                    prepare_authenticated_recovery_blinding(
                        dx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &pairwise_maps[&dx],
                    )
                    .unwrap(),
                );
            }
            let mut per_helper_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for &hx in &helper_xs {
                let rows = helper_xs
                    .iter()
                    .map(|&dx| {
                        dealer_rows[&dx]
                            .iter()
                            .find(|r| r.recipient_x == hx)
                            .unwrap()
                            .clone()
                    })
                    .collect();
                per_helper_rows.insert(hx, rows);
            }
            let mut all_cross = Vec::new();
            for &hx in &helper_xs {
                all_cross.extend(
                    emit_authenticated_peer_cross_evaluations(
                        hx,
                        round_id,
                        &helper_xs,
                        &per_helper_rows[&hx],
                        &pairwise_maps[&hx],
                    )
                    .unwrap(),
                );
            }

            // f = 2 Byzantine helpers (9, 10) file 2 pairwise complaints against EVERY honest
            // dealer {2..=8} (zero full rows revealed!).
            let mut pw_complaints = Vec::new();
            for &dx in &[2u64, 3, 4, 5, 6, 7, 8] {
                for &byz in &[9u64, 10] {
                    let peer = if dx == 2 { 3 } else { 2 };
                    pw_complaints.push(BlindingComplaint::new_signed(
                        round_id,
                        dx,
                        byz,
                        Some(peer),
                        &signers[&byz],
                    ));
                }
            }
            // Honest dealers answer ONLY with single cross-point scalars (0 full rows revealed!).
            let mut pw_res = Vec::new();
            for &dx in &[2u64, 3, 4, 5, 6, 7, 8] {
                pw_res.extend(
                    answer_pairwise_blinding_complaints(
                        dx,
                        round_id,
                        &helper_xs,
                        &dealer_rows[&dx],
                        &pw_complaints,
                        &verifier,
                        &signers[&dx],
                    )
                    .unwrap(),
                );
            }
            // Confirming pairwise votes from both ends resolve all pairwise complaints with 0 rows!
            let mut pw_votes = Vec::new();
            for &hx in &helper_xs {
                pw_votes.extend(
                    emit_pairwise_blinding_votes(
                        hx,
                        round_id,
                        &helper_xs,
                        &per_helper_rows[&hx],
                        &pw_res,
                        &pairwise_maps[&hx],
                        &verifier,
                        &signers[&hx],
                    )
                    .unwrap(),
                );
            }

            let mut blinded_shares = Vec::new();
            for (idx, &hx) in [2u64, 3, 4, 5, 6, 7, 8].iter().enumerate() {
                let resolved = resolve_distributed_blinding_round_verified(
                    hx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &all_cross,
                    &pw_complaints,
                    &[],
                    &[],
                    &pw_res,
                    &pw_votes,
                    &pairwise_maps[&hx],
                    &verifier,
                )
                .unwrap();
                assert_eq!(resolved.qualified_rows().len(), 9);
                let bs = compute_blinded_helper_share_from_resolved(shares[idx + 1].1, &resolved)
                    .unwrap();
                blinded_shares.push((hx, bs));
            }
            assert_eq!(
                recover_single_share_at_x(target_x, &blinded_shares, threshold).unwrap(),
                expected_target
            );

            // R16 HIGH-09: Forbidden-escalation f_max >= 2 regime (m = 7, t = 3, f_max = 2)
            // MUST fail closed upfront with InvalidParameters to prevent quadratic f_max^2 DoS!
            let bad_7_3 = resolve_distributed_blinding_round_verified(
                2,
                target_x,
                round_id,
                &[2u64, 3, 4, 5, 6, 7, 8],
                3,
                &[],
                &[],
                &[],
                &[],
                &[],
                &[],
                &[],
                &pairwise_maps[&2],
                &verifier,
            );
            assert!(
                matches!(bad_7_3, Err(VaultRecoveryError::InvalidParameters(_))),
                "HIGH-09: (m=7, t=3, f_max=2) forbidden-escalation regime must be rejected upfront"
            );
        }
    }

    /// HIGH-19 + MED-13 + H-19 + H-20 adversarial regression test:
    /// 1. HIGH-19 / H-20: `m = threshold + 2*f_max` (`m = 5, t = 3, f_max = 1`) disqualifies any
    ///    dealer requiring forbidden full-row escalation (failing closed with ByzantineRecoveryFailed
    ///    if fewer than `threshold` dealers qualify) without aborting on unauthenticated resolutions.
    /// 2. MED-13: Unsolicited dealer-signed `PairwiseBlindingResolution`s WITHOUT peer
    ///    confirmation in `pw_vote_map` MUST NOT fabricate `matched_by_pw` peer symmetry matches.
    /// 3. H-19 / LOW-05: A pairwise complaint with `peer_x == Some(dealer_x)` is treated as a
    ///    direct complaint targeting `accuser_x` (never inserting `dealer_x` into `required_row_targets`
    ///    and never silently dropping the complaint).
    #[test]
    fn test_high19_med13_low05_quorum_self_vote_unsolicited_pw_and_dealer_peer_guard() {
        let target_x = 1u64;
        let round_id = 1913u64;
        let threshold = 3usize;

        // 1a. HIGH-19 / H-20: m = 5, t = 3 (m == t + 2*f_max) with no rows & forbidden full-row
        // escalation disqualifies all dealers and fails closed with ByzantineRecoveryFailed.
        {
            let helper_xs = [2u64, 3, 4, 5, 6];
            let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
            let mut signers = BTreeMap::new();
            let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
            for &hx in &helper_xs {
                let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    hx,
                    [0x80u8 + hx as u8; 32],
                    4,
                );
                verifier.register_public_key(signer.public_key());
                signers.insert(hx, signer);
                pairwise_maps.insert(hx, BTreeMap::new());
            }
            let direct = vec![BlindingComplaint::new_signed(
                round_id,
                6,
                5,
                None,
                &signers[&5],
            )];
            assert!(
                matches!(
                    resolve_distributed_blinding_round_verified(
                        2,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &[],
                        &[],
                        &direct,
                        &[],
                        &[],
                        &[],
                        &[],
                        &pairwise_maps[&2],
                        &verifier,
                    ),
                    Err(VaultRecoveryError::ByzantineRecoveryFailed { .. })
                ),
                "HIGH-19/H-20: m = t + 2*f_max (5 = 3 + 2) must disallow full-row escalation and fail closed when < threshold dealers remain"
            );
        }

        // 1b, 2, 3 on valid m = 6, t = 3, f_max = 1 (`m == t + 2*f_max + 1`).
        let helper_xs = [2u64, 3, 4, 5, 6, 7];
        let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
        let mut signers = BTreeMap::new();
        let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
        for &hx in &helper_xs {
            let mut m = BTreeMap::new();
            for &peer in &helper_xs {
                let lo = hx.min(peer);
                let hi = hx.max(peer);
                let mut pre = [0u8; 16];
                pre[0..8].copy_from_slice(&lo.to_le_bytes());
                pre[8..16].copy_from_slice(&hi.to_le_bytes());
                m.insert(peer, sha3_256_domain(b"TEST_VR_HIGH19", &pre));
            }
            pairwise_maps.insert(hx, m);
            let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                hx,
                [0x90u8 + hx as u8; 32],
                5,
            );
            verifier.register_public_key(signer.public_key());
            signers.insert(hx, signer);
        }

        let mut dealer_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
        for &dx in &helper_xs {
            dealer_rows.insert(
                dx,
                prepare_authenticated_recovery_blinding(
                    dx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &pairwise_maps[&dx],
                )
                .unwrap(),
            );
        }
        let mut per_helper_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
        for (idx, &hx) in helper_xs.iter().enumerate() {
            per_helper_rows.insert(
                hx,
                helper_xs.iter().map(|dx| dealer_rows[dx][idx].clone()).collect(),
            );
        }
        let mut all_cross = Vec::new();
        for &hx in &[2u64, 3, 4, 5, 6] {
            all_cross.extend(
                emit_authenticated_peer_cross_evaluations(
                    hx,
                    round_id,
                    &helper_xs,
                    &per_helper_rows[&hx],
                    &pairwise_maps[&hx],
                )
                .unwrap(),
            );
        }

        // H-19 + LOW-05: Helper 7 files complaint against honest dealer 2 with
        // `peer_x == Some(dealer_x = 2)`. Treated as a direct complaint targeting accuser 7 (NOT
        // dealer 2!): honest dealer 2 answers via `answer_blinding_complaints`, honest peers
        // approve, and dealer 2 stays qualified; without a resolution, dealer 2 is disqualified
        // (proving `peer_x == Some(dealer_x)` is NEVER silently dropped!).
        let low05_complaints = vec![BlindingComplaint::new_signed(
            round_id,
            2,
            7,
            Some(2),
            &signers[&7],
        )];
        let res_unanswered = resolve_distributed_blinding_round_verified(
            2,
            target_x,
            round_id,
            &helper_xs,
            threshold,
            &per_helper_rows[&2],
            &all_cross,
            &low05_complaints,
            &[],
            &[],
            &[],
            &[],
            &pairwise_maps[&2],
            &verifier,
        )
        .unwrap();
        assert!(
            res_unanswered.disqualified_dealers().contains(&2),
            "H-19: unanswered peer_x == Some(dealer_x) complaint must NOT be silently dropped"
        );
        let ans_d2 = answer_blinding_complaints(
            2,
            round_id,
            &helper_xs,
            threshold,
            &dealer_rows[&2],
            &low05_complaints,
            &verifier,
            &signers[&2],
        )
        .unwrap();
        assert_eq!(ans_d2.len(), 1);
        let mut ans_votes = Vec::new();
        for &hx in &[3u64, 4, 5, 6] {
            ans_votes.extend(
                emit_blinding_resolution_votes(
                    hx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &ans_d2,
                    &pairwise_maps[&hx],
                    &verifier,
                    &signers[&hx],
                )
                .unwrap(),
            );
        }
        let res_low05 = resolve_distributed_blinding_round_verified(
            2,
            target_x,
            round_id,
            &helper_xs,
            threshold,
            &per_helper_rows[&2],
            &all_cross,
            &low05_complaints,
            &ans_d2,
            &ans_votes,
            &[],
            &[],
            &pairwise_maps[&2],
            &verifier,
        )
        .unwrap();
        assert!(
            !res_low05.disqualified_dealers().contains(&2),
            "LOW-05/H-19: honest dealer 2 cleanly resolves peer_x == Some(2) direct complaint targeting accuser 7"
        );

        // MED-13: Remove all cross-evals for Byzantine dealer 7 and have dealer 7 emit
        // unsolicited `PairwiseBlindingResolution`s for helper 2 against every peer WITHOUT any
        // confirming `PairwiseBlindingVote`s -> helper 2 MUST disqualify dealer 7!
        let cross_without_d7: Vec<PeerCrossEvaluation> = all_cross
            .iter()
            .filter(|ev| ev.dealer_x != 7)
            .cloned()
            .collect();
        let row_d7_h2 = dealer_rows[&7]
            .iter()
            .find(|r| r.recipient_x == 2)
            .unwrap();
        let mut unsolicited_pw = Vec::new();
        for &peer in &[3u64, 4, 5, 6] {
            unsolicited_pw.push(PairwiseBlindingResolution::new_signed(
                round_id,
                7,
                2,
                peer,
                row_d7_h2.eval_at(peer as u128),
                &signers[&7],
            ));
        }
        let res_med13 = resolve_distributed_blinding_round_verified(
            2,
            target_x,
            round_id,
            &helper_xs,
            threshold,
            &per_helper_rows[&2],
            &cross_without_d7,
            &[],
            &[],
            &[],
            &unsolicited_pw,
            &[], // ZERO peer confirmation votes!
            &pairwise_maps[&2],
            &verifier,
        )
        .unwrap();
        assert!(
            res_med13.disqualified_dealers().contains(&7),
            "MED-13: unsolicited dealer-signed PairwiseBlindingResolutions without peer votes must NOT fabricate matched_by_pw"
        );
    }

    #[test]
    fn test_r14_h19_h20_dealer_peer_complaint_and_preauth_resolutions_hardening() {
        // --- Part 1 (H-19): Concrete mainnet BFT exploit (m = 6, t = 3, f_max = 1, helpers 1..=6, target = 7) ---
        let target_x = 7u64;
        let round_id = 1920u64;
        let helper_xs = [1u64, 2, 3, 4, 5, 6];
        let threshold = 3usize;
        let secret = 0x1234_5678_9ABC_DEF0u128;
        let coeff1 = 0x0102_0304_0506_0708u128;
        let coeff2 = 0x0A0B_0C0D_0E0F_1011u128;
        let shares: Vec<(u64, u128)> = (1u64..=7u64)
            .map(|x| {
                let xv = x as u128;
                let y = add_mod(
                    secret,
                    add_mod(mul_mod(coeff1, xv), mul_mod(coeff2, mul_mod(xv, xv))),
                );
                (x, y)
            })
            .collect();
        let expected_target = shares[6].1; // x = 7

        let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut signers = BTreeMap::new();
        let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
        for &hx in &helper_xs {
            let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                hx,
                [0xA0u8 + hx as u8; 32],
                5,
            );
            verifier.register_public_key(signer.public_key());
            signers.insert(hx, signer);
            pairwise_maps.insert(hx, BTreeMap::new());
        }
        for i in 0..helper_xs.len() {
            for j in i..helper_xs.len() {
                let a = helper_xs[i];
                let b = helper_xs[j];
                let mut k = [0u8; 32];
                k[0] = a as u8;
                k[1] = b as u8;
                k[2] = 0x55;
                pairwise_maps.get_mut(&a).unwrap().insert(b, k);
                pairwise_maps.get_mut(&b).unwrap().insert(a, k);
            }
        }

        // Honest dealers 2..=6 deal honest symmetric rows; Byzantine dealer 1 deals valid rows to
        // {1, 2, 3, 4, 5} and a CORRUPTED canonical degree-2 row (vanishing at target_x = 7) to honest helper 6!
        let mut per_helper_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
        for &hx in &helper_xs {
            per_helper_rows.insert(hx, Vec::new());
        }
        for &dx in &helper_xs {
            let mut rows = prepare_authenticated_recovery_blinding(
                dx,
                target_x,
                round_id,
                &helper_xs,
                threshold,
                &pairwise_maps[&dx],
            )
            .unwrap();
            if dx == 1 {
                let bad_rows = prepare_authenticated_recovery_blinding(
                    1,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &pairwise_maps[&1],
                )
                .unwrap();
                let bad_for_6 = bad_rows.into_iter().find(|r| r.recipient_x == 6).unwrap();
                for r in &mut rows {
                    if r.recipient_x == 6 {
                        *r = bad_for_6.clone();
                    }
                }
            }
            for r in rows {
                per_helper_rows.get_mut(&r.recipient_x).unwrap().push(r);
            }
        }
        let mut all_cross = Vec::new();
        for &hx in &helper_xs {
            all_cross.extend(
                emit_authenticated_peer_cross_evaluations(
                    hx,
                    round_id,
                    &helper_xs,
                    &per_helper_rows[&hx],
                    &pairwise_maps[&hx],
                )
                .unwrap(),
            );
        }

        // H-19: Helper 6 emits complaints -> MUST NEVER set `peer_x == Some(dealer_x = 1)`!
        let mut complaints = Vec::new();
        for &hx in &[2u64, 3, 4, 5, 6] {
            let emitted = emit_blinding_complaints(
                hx,
                target_x,
                round_id,
                &helper_xs,
                threshold,
                &per_helper_rows[&hx],
                &all_cross,
                &pairwise_maps[&hx],
                &signers[&hx],
            )
            .unwrap();
            for c in &emitted {
                assert_ne!(
                    c.peer_x,
                    Some(c.dealer_x),
                    "H-19: emit_blinding_complaints must never assign peer_x == Some(dealer_x)"
                );
            }
            complaints.extend(emitted);
        }
        assert!(
            complaints.iter().any(|c| c.dealer_x == 1 && c.accuser_x == 6),
            "H-19: helper 6 must complain against Byzantine dealer 1"
        );

        // All honest helpers {2, 3, 4, 5, 6} MUST unanimously disqualify dealer 1 and recover exact target!
        let mut blinded_shares = Vec::new();
        for &hx in &[2u64, 3, 4, 5, 6] {
            let resolved = resolve_distributed_blinding_round_verified(
                hx,
                target_x,
                round_id,
                &helper_xs,
                threshold,
                &per_helper_rows[&hx],
                &all_cross,
                &complaints,
                &[],
                &[],
                &[],
                &[],
                &pairwise_maps[&hx],
                &verifier,
            )
            .unwrap();
            assert_eq!(
                resolved.disqualified_dealers(),
                &[1],
                "H-19: honest helper {hx} must unanimously disqualify dealer 1"
            );
            let bs =
                compute_blinded_helper_share_from_resolved(shares[(hx - 1) as usize].1, &resolved)
                    .unwrap();
            blinded_shares.push((hx, bs));
        }
        blinded_shares.push((1, 0xBAD0_0001u128));
        let rec = recover_with_byzantine_filtering(target_x, &blinded_shares, threshold).unwrap();
        assert_eq!(rec.recovered_share, expected_target);
        assert_eq!(rec.byzantine_helper_xs, vec![1]);

        // --- Part 2 (H-20): Unauthenticated garbage BlindingResolution & spurious Byzantine self-resolution
        // on (m = 5, t = 3, f_max = 1) MUST NOT abort the honest recovery round! ---
        let helper_xs_5 = [1u64, 2, 3, 4, 5];
        let mut rows5: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
        for &hx in &helper_xs_5 {
            rows5.insert(hx, Vec::new());
        }
        let mut dealer1_row_for_2 = None;
        for &dx in &helper_xs_5 {
            let rows = prepare_authenticated_recovery_blinding(
                dx,
                target_x,
                round_id,
                &helper_xs_5,
                threshold,
                &pairwise_maps[&dx],
            )
            .unwrap();
            for r in rows {
                if dx == 1 && r.recipient_x == 2 {
                    dealer1_row_for_2 = Some(r.clone());
                }
                rows5.get_mut(&r.recipient_x).unwrap().push(r);
            }
        }
        let mut cross5 = Vec::new();
        for &hx in &helper_xs_5 {
            cross5.extend(
                emit_authenticated_peer_cross_evaluations(
                    hx,
                    round_id,
                    &helper_xs_5,
                    &rows5[&hx],
                    &pairwise_maps[&hx],
                )
                .unwrap(),
            );
        }
        // Unauthenticated forged BlindingResolution (signed with wrong signer key for dealer 2!):
        let forged_res = BlindingResolution::new_signed(
            round_id,
            2,
            3,
            dealer1_row_for_2.clone().unwrap(),
            &signers[&1], // wrong signer for dealer 2!
        );
        let ok_unauth = resolve_distributed_blinding_round_verified(
            2,
            target_x,
            round_id,
            &helper_xs_5,
            threshold,
            &rows5[&2],
            &cross5,
            &[],
            &[forged_res],
            &[],
            &[],
            &[],
            &pairwise_maps[&2],
            &verifier,
        )
        .expect("H-20: unauthenticated BlindingResolution must NEVER abort honest round");
        assert!(ok_unauth.disqualified_dealers().is_empty());
        assert_eq!(ok_unauth.qualified_rows().len(), 5);

        // Spurious dealer-signed BlindingResolution from Byzantine dealer 1 disqualifies ONLY dealer 1!
        let spurious_d1 = BlindingResolution::new_signed(
            round_id,
            1,
            2,
            dealer1_row_for_2.unwrap(),
            &signers[&1],
        );
        let ok_spurious = resolve_distributed_blinding_round_verified(
            2,
            target_x,
            round_id,
            &helper_xs_5,
            threshold,
            &rows5[&2],
            &cross5,
            &[],
            &[spurious_d1],
            &[],
            &[],
            &[],
            &pairwise_maps[&2],
            &verifier,
        )
        .expect("H-20: spurious dealer-signed BlindingResolution must disqualify ONLY offending dealer");
        assert_eq!(ok_spurious.disqualified_dealers(), &[1]);
        assert_eq!(ok_spurious.qualified_rows().len(), 4);
    }

    #[test]
    fn test_r15_high11_single_byzantine_cannot_dos_any_regime_and_med07_order_independent_votes() {
        let target_x = 1u64;

        // Helper closure to set up an authenticated blinding round for arbitrary (helper_xs, threshold).
        let setup_round = |round_id: u64, helper_xs: &[u64], threshold: usize| {
            let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
            let mut signers: BTreeMap<u64, crate::safety_finality::HashOtsValidatorKey> =
                BTreeMap::new();
            let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
            for &hx in helper_xs {
                let mut m = BTreeMap::new();
                for &peer in helper_xs {
                    let lo = hx.min(peer);
                    let hi = hx.max(peer);
                    let mut pre = [0u8; 24];
                    pre[0..8].copy_from_slice(&round_id.to_le_bytes());
                    pre[8..16].copy_from_slice(&lo.to_le_bytes());
                    pre[16..24].copy_from_slice(&hi.to_le_bytes());
                    m.insert(peer, sha3_256_domain(b"TEST_R15_HIGH11", &pre));
                }
                pairwise_maps.insert(hx, m);
                let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    hx,
                    [(round_id as u8).wrapping_add(hx as u8); 32],
                    5,
                );
                verifier.register_public_key(signer.public_key());
                signers.insert(hx, signer);
            }
            let mut dealer_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for &dx in helper_xs {
                dealer_rows.insert(
                    dx,
                    prepare_authenticated_recovery_blinding(
                        dx,
                        target_x,
                        round_id,
                        helper_xs,
                        threshold,
                        &pairwise_maps[&dx],
                    )
                    .unwrap(),
                );
            }
            let mut per_helper_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for (idx, &hx) in helper_xs.iter().enumerate() {
                per_helper_rows.insert(
                    hx,
                    helper_xs.iter().map(|dx| dealer_rows[dx][idx].clone()).collect(),
                );
            }
            let mut all_cross = Vec::new();
            for &hx in helper_xs {
                all_cross.extend(
                    emit_authenticated_peer_cross_evaluations(
                        hx,
                        round_id,
                        helper_xs,
                        &per_helper_rows[&hx],
                        &pairwise_maps[&hx],
                    )
                    .unwrap(),
                );
            }
            (pairwise_maps, signers, verifier, dealer_rows, per_helper_rows, all_cross)
        };

        // --- Part 1 (HIGH-11): `full_row_escalation_forbidden == true` (`f_max == 1`) regimes ---
        // Test (m=4, t=2, f_max=1), (m=5, t=3, f_max=1), AND (m=6, t=4, f_max=1)!
        // A single Byzantine helper B = last helper files direct complaints against ALL honest
        // dealers. Previously this disqualified 100% of honest dealers and aborted recovery!
        for (idx, (helper_xs, threshold)) in [
            (vec![2u64, 3, 4, 5], 2usize),
            (vec![2u64, 3, 4, 5, 6], 3usize),
            (vec![2u64, 3, 4, 5, 6, 7], 4usize),
        ]
        .into_iter()
        .enumerate()
        {
            let round_id = 7100 + idx as u64;
            let byz_x = *helper_xs.last().unwrap();
            let honest_xs: Vec<u64> = helper_xs.iter().copied().filter(|&x| x != byz_x).collect();
            let (pairwise_maps, signers, verifier, _dealer_rows, per_helper_rows, all_cross) =
                setup_round(round_id, &helper_xs, threshold);

            let spam_complaints: Vec<BlindingComplaint> = honest_xs
                .iter()
                .map(|&dx| {
                    BlindingComplaint::new_signed(round_id, dx, byz_x, None, &signers[&byz_x])
                })
                .collect();

            for &hx in &honest_xs {
                let resolved = resolve_distributed_blinding_round_verified(
                    hx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &all_cross,
                    &spam_complaints,
                    &[],
                    &[],
                    &[],
                    &[],
                    &pairwise_maps[&hx],
                    &verifier,
                )
                .expect("HIGH-11: single Byzantine helper spamming direct complaints must NEVER DoS recovery!");
                assert_eq!(resolved.disqualified_dealers(), &[byz_x]);
                assert_eq!(resolved.qualified_rows().len(), honest_xs.len());
            }
        }

        // --- Part 2 (HIGH-11): `full_row_escalation_forbidden == false` (m=6, t=3, f_max=1) ---
        // Single Byzantine helper B=7 files a pairwise complaint (dealer=2, accuser=7, peer=3)
        // and votes `valid = false` (staying <= f_max = 1 so escalation is required). Honest
        // dealer 2 answers via `answer_escalated_pairwise_blinding_complaints`, honest peers
        // approve, and dealer 2 stays qualified!
        {
            let helper_xs = [2u64, 3, 4, 5, 6, 7];
            let threshold = 3usize;
            let round_id = 7200u64;
            let (pairwise_maps, signers, verifier, dealer_rows, per_helper_rows, all_cross) =
                setup_round(round_id, &helper_xs, threshold);

            let pw_complaints = vec![BlindingComplaint::new_signed(
                round_id,
                2,
                7,
                Some(3),
                &signers[&7],
            )];
            let pw_res = answer_pairwise_blinding_complaints(
                2,
                round_id,
                &helper_xs,
                &dealer_rows[&2],
                &pw_complaints,
                &verifier,
                &signers[&2],
            )
            .unwrap();
            assert_eq!(pw_res.len(), 1);
            // Honest peer 3 votes valid = true; Byzantine accuser 7 votes valid = false.
            let mut pw_votes = emit_pairwise_blinding_votes(
                3,
                round_id,
                &helper_xs,
                &per_helper_rows[&3],
                &pw_res,
                &pairwise_maps[&3],
                &verifier,
                &signers[&3],
            )
            .unwrap();
            pw_votes.push(PairwiseBlindingVote::new_signed(
                round_id,
                2,
                7,
                3,
                pw_res[0].cross_value,
                7,
                false,
                &signers[&7],
            ));

            // Dealer 2 escalates the unconfirmed pairwise complaint to a full-row BlindingResolution!
            let esc_res = answer_escalated_pairwise_blinding_complaints(
                2,
                round_id,
                &helper_xs,
                threshold,
                &dealer_rows[&2],
                &pw_complaints,
                &pw_res,
                &pw_votes,
                &verifier,
                &signers[&2],
            )
            .unwrap();
            assert_eq!(esc_res.len(), 1);
            assert_eq!(esc_res[0].target_helper_x, 7);

            let mut res_votes = Vec::new();
            for &hx in &[3u64, 4, 5, 6] {
                res_votes.extend(
                    emit_blinding_resolution_votes(
                        hx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &per_helper_rows[&hx],
                        &esc_res,
                        &pairwise_maps[&hx],
                        &verifier,
                        &signers[&hx],
                    )
                    .unwrap(),
                );
            }

            // Also test MED-07: Byzantine helper 7 equivocates by signing BOTH valid=true AND
            // valid=false on pw_res[0] AND BOTH approve=true AND approve=false on esc_res[0]!
            // Deliver votes in forward order to helper 3 and REVERSED order to helper 4:
            // both MUST compute the EXACT same qualified/disqualified dealer sets!
            let mut pw_votes_eq = pw_votes.clone();
            pw_votes_eq.push(PairwiseBlindingVote::new_signed(
                round_id,
                2,
                7,
                3,
                pw_res[0].cross_value,
                7,
                true,
                &signers[&7],
            ));
            let mut pw_votes_eq_rev = pw_votes_eq.clone();
            pw_votes_eq_rev.reverse();

            let mut res_votes_eq = res_votes.clone();
            // Helper 6 equivocates on BlindingResolutionVote (approve=true AND approve=false).
            res_votes_eq.push(BlindingResolutionVote::new_signed(
                round_id,
                2,
                7,
                esc_res[0].row_digest(),
                6,
                false,
                &signers[&6],
            ));
            let mut res_votes_eq_rev = res_votes_eq.clone();
            res_votes_eq_rev.reverse();

            // First verify non-equivocating escalation path qualifies dealer 2:
            let r_clean = resolve_distributed_blinding_round_verified(
                3,
                target_x,
                round_id,
                &helper_xs,
                threshold,
                &per_helper_rows[&3],
                &all_cross,
                &pw_complaints,
                &esc_res,
                &res_votes,
                &pw_res,
                &pw_votes,
                &pairwise_maps[&3],
                &verifier,
            )
            .expect("HIGH-11: escalated pairwise full-row resolution must keep honest dealer 2 qualified");
            assert!(
                !r_clean.disqualified_dealers().contains(&2),
                "HIGH-11: dealer 2 must stay qualified after escalated pairwise resolution"
            );

            // Second verify MED-07 arrival-order independence under voter equivocation!
            let r_fwd = resolve_distributed_blinding_round_verified(
                3,
                target_x,
                round_id,
                &helper_xs,
                threshold,
                &per_helper_rows[&3],
                &all_cross,
                &pw_complaints,
                &esc_res,
                &res_votes_eq,
                &pw_res,
                &pw_votes_eq,
                &pairwise_maps[&3],
                &verifier,
            )
            .unwrap();
            let r_rev = resolve_distributed_blinding_round_verified(
                4,
                target_x,
                round_id,
                &helper_xs,
                threshold,
                &per_helper_rows[&4],
                &all_cross,
                &pw_complaints,
                &esc_res,
                &res_votes_eq_rev,
                &pw_res,
                &pw_votes_eq_rev,
                &pairwise_maps[&4],
                &verifier,
            )
            .unwrap();
            assert_eq!(
                r_fwd.disqualified_dealers(),
                r_rev.disqualified_dealers(),
                "MED-07: voter equivocation must produce identical disqualified dealers independent of arrival order"
            );
            assert!(r_fwd.disqualified_dealers().contains(&7));
            assert!(r_fwd.disqualified_dealers().contains(&6));
            assert!(!r_fwd.disqualified_dealers().contains(&2));
        }
    }

    #[test]
    fn test_r16_high08_high09_no_self_disqualification_and_no_quadratic_amplification() {
        let target_x = 1u64;

        let setup_round = |round_id: u64, helper_xs: &[u64], threshold: usize| {
            let mut pairwise_maps: BTreeMap<u64, BTreeMap<u64, [u8; 32]>> = BTreeMap::new();
            let mut signers: BTreeMap<u64, crate::safety_finality::HashOtsValidatorKey> =
                BTreeMap::new();
            let mut verifier = crate::safety_finality::ValidatorAuthRegistry::new();
            for &hx in helper_xs {
                let mut m = BTreeMap::new();
                for &peer in helper_xs {
                    let lo = hx.min(peer);
                    let hi = hx.max(peer);
                    let mut pre = [0u8; 16];
                    pre[0..8].copy_from_slice(&lo.to_le_bytes());
                    pre[8..16].copy_from_slice(&hi.to_le_bytes());
                    m.insert(peer, sha3_256_domain(b"TEST_VR_R16", &pre));
                }
                pairwise_maps.insert(hx, m);
                let signer = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    hx,
                    [0xC0u8.wrapping_add(hx as u8); 32],
                    7,
                );
                verifier.register_public_key(signer.public_key());
                signers.insert(hx, signer);
            }
            let mut dealer_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for &dx in helper_xs {
                dealer_rows.insert(
                    dx,
                    prepare_authenticated_recovery_blinding(
                        dx,
                        target_x,
                        round_id,
                        helper_xs,
                        threshold,
                        &pairwise_maps[&dx],
                    )
                    .unwrap(),
                );
            }
            let mut per_helper_rows: BTreeMap<u64, Vec<BivariateBlindingRow>> = BTreeMap::new();
            for (idx, &hx) in helper_xs.iter().enumerate() {
                per_helper_rows.insert(
                    hx,
                    helper_xs.iter().map(|dx| dealer_rows[dx][idx].clone()).collect(),
                );
            }
            let mut all_cross = Vec::new();
            for &hx in helper_xs {
                all_cross.extend(
                    emit_authenticated_peer_cross_evaluations(
                        hx,
                        round_id,
                        helper_xs,
                        &per_helper_rows[&hx],
                        &pairwise_maps[&hx],
                    )
                    .unwrap(),
                );
            }
            (pairwise_maps, signers, verifier, dealer_rows, per_helper_rows, all_cross)
        };

        // 1. HIGH-08: On forbidden-escalation regimes (5, 3) and (6, 4) where `max_public >= 1`,
        //    1 Byzantine helper spams direct complaints against all `m - 1` honest dealers.
        //    Honest dealers calling BOTH `answer_blinding_complaints` AND
        //    `answer_escalated_pairwise_blinding_complaints` MUST return empty `Vec` (never
        //    self-disqualify!), leaving 100% of honest dealers qualified!
        for (idx, (helper_xs, threshold)) in [
            (vec![2u64, 3, 4, 5, 6], 3usize),
            (vec![2u64, 3, 4, 5, 6, 7], 4usize),
        ]
        .into_iter()
        .enumerate()
        {
            let round_id = 8800 + idx as u64;
            let byz_x = *helper_xs.last().unwrap();
            let honest_xs: Vec<u64> = helper_xs.iter().copied().filter(|&x| x != byz_x).collect();
            let (pairwise_maps, signers, verifier, dealer_rows, per_helper_rows, all_cross) =
                setup_round(round_id, &helper_xs, threshold);

            let spam: Vec<BlindingComplaint> = honest_xs
                .iter()
                .map(|&dx| BlindingComplaint::new_signed(round_id, dx, byz_x, None, &signers[&byz_x]))
                .collect();

            let mut all_resolutions = Vec::new();
            for &dx in &honest_xs {
                let r1 = answer_blinding_complaints(
                    dx,
                    round_id,
                    &helper_xs,
                    threshold,
                    &dealer_rows[&dx],
                    &spam,
                    &verifier,
                    &signers[&dx],
                )
                .unwrap();
                assert!(
                    r1.is_empty(),
                    "HIGH-08: answer_blinding_complaints must return empty in forbidden-escalation regime"
                );
                let r2 = answer_escalated_pairwise_blinding_complaints(
                    dx,
                    round_id,
                    &helper_xs,
                    threshold,
                    &dealer_rows[&dx],
                    &spam,
                    &[],
                    &[],
                    &verifier,
                    &signers[&dx],
                )
                .unwrap();
                assert!(
                    r2.is_empty(),
                    "HIGH-08: answer_escalated_pairwise_blinding_complaints must return empty in forbidden-escalation regime"
                );
                all_resolutions.extend(r1);
                all_resolutions.extend(r2);
            }

            for &hx in &honest_xs {
                let resolved = resolve_distributed_blinding_round_verified(
                    hx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &all_cross,
                    &spam,
                    &all_resolutions,
                    &[],
                    &[],
                    &[],
                    &pairwise_maps[&hx],
                    &verifier,
                )
                .expect("HIGH-08: honest dealers must NEVER self-disqualify on Byzantine direct complaint spam");
                assert_eq!(resolved.disqualified_dealers(), &[byz_x]);
                assert_eq!(resolved.qualified_rows().len(), honest_xs.len());
            }
        }

        // 2. HIGH-09: Reject f_max >= 2 forbidden-escalation regimes `(7, 3)` and `(8, 4)` upfront,
        //    and prove quadratic f_max^2 = 4 disjoint direct complaints + 2 Byzantine dealer
        //    withholdings on valid `(m = 9, t = 4, f_max = 2)` keeps ALL 7 honest dealers qualified!
        for (bad_xs, bad_t) in [
            (vec![2u64, 3, 4, 5, 6, 7, 8], 3usize),
            (vec![2u64, 3, 4, 5, 6, 7, 8, 9], 4usize),
        ] {
            let verifier = crate::safety_finality::ValidatorAuthRegistry::new();
            let pm = BTreeMap::new();
            let err = resolve_distributed_blinding_round_verified(
                2,
                target_x,
                8900,
                &bad_xs,
                bad_t,
                &[],
                &[],
                &[],
                &[],
                &[],
                &[],
                &[],
                &pm,
                &verifier,
            );
            assert!(
                matches!(err, Err(VaultRecoveryError::InvalidParameters(_))),
                "HIGH-09: f_max >= 2 forbidden-escalation ({}, {bad_t}) must fail closed",
                bad_xs.len()
            );
        }

        {
            let helper_xs = [2u64, 3, 4, 5, 6, 7, 8, 9, 10]; // m = 9, t = 4, f_max = 2
            let threshold = 4usize;
            let round_id = 8901u64;
            let secret = 0x55AA_1234_9988_7766u128;
            let all_coords = [1u64, 2, 3, 4, 5, 6, 7, 8, 9, 10];
            let shares = shamir_split(secret, &all_coords, threshold);
            let expected_target = shares[0].1;

            let (pairwise_maps, signers, verifier, dealer_rows, mut per_helper_rows, _) =
                setup_round(round_id, &helper_xs, threshold);
            let honest_xs = [2u64, 3, 4, 5, 6, 7, 8];
            let byz_xs = [9u64, 10];
            // Byzantine dealers 9 and 10 withhold their rows from honest helpers!
            for &hx in &honest_xs {
                per_helper_rows
                    .get_mut(&hx)
                    .unwrap()
                    .retain(|r| !byz_xs.contains(&r.dealer_x));
            }
            let mut all_cross = Vec::new();
            for &hx in &honest_xs {
                all_cross.extend(
                    emit_authenticated_peer_cross_evaluations(
                        hx,
                        round_id,
                        &helper_xs,
                        &per_helper_rows[&hx],
                        &pairwise_maps[&hx],
                    )
                    .unwrap(),
                );
            }
            // Honest helpers complain against withholding Byzantine dealers 9 and 10.
            let mut complaints = Vec::new();
            for &hx in &honest_xs {
                complaints.extend(
                    emit_blinding_complaints(
                        hx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &per_helper_rows[&hx],
                        &all_cross,
                        &pairwise_maps[&hx],
                        &signers[&hx],
                    )
                    .unwrap(),
                );
            }
            // Quadratic f_max^2 = 4 disjoint direct complaints: B9 targets {2, 3}, B10 targets {4, 5}!
            complaints.push(BlindingComplaint::new_signed(round_id, 2, 9, None, &signers[&9]));
            complaints.push(BlindingComplaint::new_signed(round_id, 3, 9, None, &signers[&9]));
            complaints.push(BlindingComplaint::new_signed(round_id, 4, 10, None, &signers[&10]));
            complaints.push(BlindingComplaint::new_signed(round_id, 5, 10, None, &signers[&10]));

            // Targeted honest dealers answer via `answer_blinding_complaints` (1 row <= max_public=2)!
            let mut resolutions = Vec::new();
            for &dx in &honest_xs {
                resolutions.extend(
                    answer_blinding_complaints(
                        dx,
                        round_id,
                        &helper_xs,
                        threshold,
                        &dealer_rows[&dx],
                        &complaints,
                        &verifier,
                        &signers[&dx],
                    )
                    .unwrap(),
                );
            }
            assert_eq!(resolutions.len(), 4);
            let mut res_votes = Vec::new();
            for &hx in &honest_xs {
                res_votes.extend(
                    emit_blinding_resolution_votes(
                        hx,
                        target_x,
                        round_id,
                        &helper_xs,
                        threshold,
                        &per_helper_rows[&hx],
                        &resolutions,
                        &pairwise_maps[&hx],
                        &verifier,
                        &signers[&hx],
                    )
                    .unwrap(),
                );
            }
            let mut blinded_shares = Vec::new();
            for (idx, &hx) in honest_xs.iter().enumerate() {
                let resolved = resolve_distributed_blinding_round_verified(
                    hx,
                    target_x,
                    round_id,
                    &helper_xs,
                    threshold,
                    &per_helper_rows[&hx],
                    &all_cross,
                    &complaints,
                    &resolutions,
                    &res_votes,
                    &[],
                    &[],
                    &pairwise_maps[&hx],
                    &verifier,
                )
                .expect("HIGH-09: valid (9, 4, f=2) round must survive f_max^2 direct-complaint attack");
                assert_eq!(resolved.disqualified_dealers(), &[9, 10]);
                assert_eq!(resolved.qualified_rows().len(), honest_xs.len());
                let bs = compute_blinded_helper_share_from_resolved(shares[idx + 1].1, &resolved)
                    .unwrap();
                blinded_shares.push((hx, bs));
            }
            // Add 2 garbage blinded shares from Byzantine helpers 9 and 10 -> Berlekamp-Welch recovers exact share!
            blinded_shares.push((9, 0xDEADu128));
            blinded_shares.push((10, 0xBEEFu128));
            let rec = recover_with_byzantine_filtering(target_x, &blinded_shares, threshold)
                .expect("HIGH-09: exact target share recovery must succeed under f=2");
            assert_eq!(rec.recovered_share, expected_target);
            assert_eq!(rec.byzantine_helper_xs, vec![9, 10]);
        }
    }
}
