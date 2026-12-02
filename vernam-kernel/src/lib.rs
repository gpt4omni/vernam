//! Ring 2 `#![no_std]` (+ `extern crate alloc`) `#![forbid(unsafe_code)]` microkernel
//! state machine for The Vernam Nest.
//!
//! Security boundary:
//! - Depends ONLY on `vernam-primitives` and `vernam-mem` (zero external crates).
//! - Strictly a private dependency of `vernam-persist` ONLY (`CRIT-R2-01`).

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod commit_gate;
pub mod shard_ledger;
pub mod state_transition;
pub mod turnstile_registry;
