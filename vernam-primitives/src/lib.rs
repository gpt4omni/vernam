//! Ring 0 `#![no_std]` `#![forbid(unsafe_code)]` cryptographic primitives, linear secret
//! tokens, domain-separated replay contexts, SPDZ taint latch, and certified randomness
//! for The Vernam Nest.
//!
//! Security boundary:
//! - Zero external crate dependencies (depends ONLY on `vernam-mem`).
//! - Zero `unsafe` code (`#![forbid(unsafe_code)]`).
//! - Zero heap allocations (`#![no_std]`, no `alloc`).
//! - Zero floating-point math.

#![no_std]
#![forbid(unsafe_code)]

pub mod bft_sm;
pub mod circuit;
pub mod crypto_suite;
pub mod cw_mac;
pub mod domains;
pub mod field;
pub mod keccak256;
pub mod mpc_checks;
pub mod multi_asset_turnstile;
pub mod otp_token;
pub mod ots_window;
pub mod proof_tokens;
pub mod randomness;
pub mod shamir;
pub mod spdz;
pub mod supply;
pub mod turnstile;

pub use field::ifma_model;
pub use vernam_mem::{SecretSlot, ZeroizeSlot};
