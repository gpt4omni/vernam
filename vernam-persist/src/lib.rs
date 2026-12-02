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

pub mod durable_kernel;
pub mod ots_wal;

pub use durable_kernel::{BootSyncGate, DurableKernel, PersistError, RotatingManifestKey};
pub use ots_wal::{OneTimeOtsLeaf, OtsWalStore};

// Safe read-only / input DTO re-exports ONLY (NEVER KernelEngine or StagedKernelCommit!).
pub use vernam_kernel::commit_gate::{
    BootMode, EpochBarrierAction, EpochPhase, KernelStateHeader, SafetyFreezeState, WaveProposal,
};
pub use vernam_kernel::shard_ledger::{AccountId, CreateAndFundAccount, ExpressTx};
