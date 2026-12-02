//! Ring 2 `#![no_std]` (+ `extern crate alloc`) `#![forbid(unsafe_code)]` microkernel
//! state machine for The Vernam Nest.
//!
//! Security boundary:
//! - Depends ONLY on `vernam-primitives` and `vernam-mem` (zero external crates).
//! - Designed to be a private dependency ONLY of `vernam-persist` in production.
//! - Retains backwards-compatible re-exports of Ring 0 primitive modules during Phase 1
//!   until Phase 2 wires `vernam-rs` directly to `vernam-primitives` + `vernam-persist`.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod commit_gate;
pub mod shard_ledger;
pub mod state_transition;
pub mod turnstile_registry;

// Backwards-compatible Ring 0 re-exports for vernam-rs until Phase 2 rewiring.
pub use vernam_primitives::{
    bft_sm, circuit, cw_mac, domains, field, keccak256, mpc_checks, otp_token, proof_tokens,
    randomness, shamir, spdz, supply, turnstile,
};
