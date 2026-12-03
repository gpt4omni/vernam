//! Vernam (VRNM) v6.1 Honest Benchmark Suite & Multi-Node Localnet Chaos Harness.
//!
//! Zero external crates (`std`-only; depends strictly on workspace-local `vernam-rs`
//! and `vernam-primitives`, preserving CRIT-R2-01 Nest DAG sealing).

pub mod fuzzer;
pub mod hyper_bench;
pub mod localnet_harness;
