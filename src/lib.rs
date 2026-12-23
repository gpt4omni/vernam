//! Vernam (VRNM) v6.2: Zero-dependency AVX-512IFMA sharded OTP ledger core,
//! dishonest-majority SPDZ IT-MPC, offline OTS/USS session wallet, Glass-Break accountable-safety
//! DAG, 2D-RS-DAS hyperscale DA, and Adaptive AGI Runtime.
//!
//! Zero external crates (`std`-only; links only workspace-local `vernam-primitives`,
//! `vernam-persist`, `vernam-mem`, `vernam-rdtsc`, and optional `vernam-simd`). Separates its
//! Pure Information-Theoretic (`P = NP`-proof) core over `F_(2^127 - 1)` from its explicitly
//! labeled Minicrypt post-quantum hash layer (`keccak` / `address` / `ots_sig`) for zero-setup
//! air-gapped offline keygen.
//!
//! Optional Sovereign Assets, 6-axis Subnets, Custom Micro-VM, x402/MCP Gateway, Netted Stream
//! Mesh, and Confidential DeFi modules live in workspace crate `vernam-subnet-kit` (`vernam-kit`).
//! Multi-track benchmarks and localnet chaos harnesses live in workspace crate `vernam-bench`.

pub use vernam_persist;
pub use vernam_primitives;
#[cfg(feature = "simd")]
pub use vernam_simd;

#[cfg(not(feature = "mainnet"))]
pub mod adaptive_tuner;
pub mod address;
pub mod agent_capability;
#[cfg(feature = "agi")]
pub mod agi_runtime;
pub mod bft;
pub mod blake3;
pub mod client_shield;
pub mod cold_wallet;
pub mod ct_hardening;
pub mod dag_consensus;
pub mod distributed_beaver;
pub mod distributed_mpc;
pub mod durable_session_l1;
pub mod dynamic_quorum;
pub mod entropy_beacon;
pub mod entropy_harvester;
pub mod epoch_ratchet;
#[cfg(not(feature = "mainnet"))]
pub mod explorer_ui;
#[cfg(feature = "mainnet")]
pub(crate) mod explorer_ui;
pub mod field;
#[cfg(not(feature = "mainnet"))]
pub mod geo_triangulation;
pub mod glass_break;
pub mod hardware_signer;
pub mod hw_entropy;
pub mod hyper_engine;
#[cfg(feature = "hyperscale")]
pub mod hyperscale_beacon;
#[cfg(feature = "hyperscale")]
pub mod hyperscale_das;
pub mod it_stream_channel;
pub mod keccak;
pub mod key_transport;
#[cfg(feature = "mpc-vm")]
pub mod mpc_bytecode;
pub mod oblivious_shuffle;
pub mod otp;
pub mod ots_session;
pub mod ots_sig;
pub mod ots_wal;
pub mod p2p_mesh;
pub mod p2p_node;
pub mod payment_lanes;
pub mod pipelined_tcp_cluster;
pub mod pop_mining;
pub mod privacy_mpc;
pub mod protocol_bridge;
pub mod qkd;
pub mod rpc_gateway;
pub mod safety_finality;
pub mod shard_fraud_proof;
pub mod simd_field;
pub mod spdz_mpc;
pub mod spdz_simd_batch;
pub mod state_validity;
pub mod storage;
#[cfg(all(feature = "testnet-http", not(feature = "mainnet")))]
pub mod testnet_server;
#[cfg(not(all(feature = "testnet-http", not(feature = "mainnet"))))]
#[allow(dead_code)]
pub(crate) mod testnet_server;

/// Production-safe wire/JSON/validator-key helpers exported in all builds (including
/// `--features mainnet`) without exposing `testnet_server`, `TestnetServer`, `TestnetState`,
/// `/faucet`, or devnet genesis validator keys (`H-13`).
pub mod wire_json {
    pub use crate::testnet_server::{
        compute_public_mining_challenge, compute_public_mining_pow_digest,
        format_validator_pubkeys_json, is_devnet_genesis_validator_pubkey, load_checkpoints_file,
        load_validator_pubkeys_file, parse_hex_16, parse_hex_32, parse_hex_u128, parse_json_str,
        parse_json_u64, parse_json_u64_array, pop_http_commit_sign_bytes,
        pop_http_submit_sign_bytes,
    };
}
pub mod tokenomics;
pub mod turbo_crypto;
pub mod turbo_spdz;
pub mod uss_it;
pub mod validator_daemon;
pub mod validator_registry;
pub mod vault_recovery;
pub mod wallet;
pub mod wire_transport;
