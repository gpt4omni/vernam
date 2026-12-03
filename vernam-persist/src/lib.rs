//! Ring 2 Sealed Atomic Persistence Layer (`#![forbid(unsafe_code)]`, zero external crates).
//!
//! Security boundary (`CRIT-R2-01`):
//! - Privately owns `vernam_kernel::KernelEngine` inside [`DurableKernel`].
//! - NEVER re-exports `vernam_kernel`, `KernelEngine`, `StagedKernelCommit`, or
//!   `finalize_staged_infallible`.
//! - Defines [`OneTimeOtsLeaf`] with a crate-private constructor minted ONLY by
//!   [`OtsWalStore::burn_leaf_and_fsync`] strictly after durable `sync_all()` + atomic
//!   POSIX `rename` + parent directory `sync_all()`.

#![forbid(unsafe_code)]

mod fs_guard;

pub mod durable_kernel;
pub mod ots_wal;

pub use durable_kernel::{BootSyncGate, DurableKernel, PersistError, RotatingManifestKey};
pub use ots_wal::{NEST_OTS_HWM_FILE, NEST_OTS_WAL_FILE, OneTimeOtsLeaf, OtsWalStore};

// Safe read-only / input DTO re-exports ONLY (NEVER KernelEngine or StagedKernelCommit!).
pub use vernam_kernel::commit_gate::{
    AuthenticatedShieldWithdraw, BondTx, BootMode, EpochBarrierAction, EpochPhase,
    KERNEL_HEADER_BYTES, KernelStateHeader, SafetyFreezeState, ShieldDepositTx, ShieldWithdrawTx,
    SovereignKernelCommitment, UnbondTx, WaveProposal, compute_header_hash_from_bytes,
    compute_wave_ops_root,
};
pub use vernam_kernel::shard_ledger::{AccountId, CreateAndFundAccount, ExpressTx};
pub use vernam_primitives::crypto_suite::{CryptoSuiteError, CryptoSuiteId, CryptoSuitePolicy};
pub use vernam_primitives::multi_asset_turnstile::{
    AssetPolicyRegistry, MultiSubnetTurnstileRouter,
};
