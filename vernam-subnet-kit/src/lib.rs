//! Vernam (VRNM) v6.1 Optional Sovereign Asset, Subnet, Micro-VM, x402/MCP Gateway,
//! Netted Stream Mesh, and Confidential DeFi Kit.
//!
//! Zero external crates (`std`-only; depends strictly on workspace-local `vernam-rs`,
//! `vernam-primitives`, and `vernam-mem`, preserving CRIT-R2-01 Nest DAG sealing).

pub mod blind_compute_escrow;
pub mod mpc_defi;
pub mod sovereign_assets;
pub mod sovereign_subnet;
pub mod sovereign_vm;
pub mod subnet_router;
#[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
pub mod trillion_stream_mesh;
pub mod x402_agent_gateway;
