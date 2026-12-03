//! Vernam (VRNM) v4.4: Zero-dependency AVX-512IFMA sharded OTP ledger,
//! dishonest-majority SPDZ IT-MPC, offline OTS/USS session wallet, Glass-Break accountable-safety
//! DAG, Fractal WAN mesh, and Adaptive AGI Runtime.
//!
//! Zero external crates (`std`-only; links only workspace-local `vernam-primitives`,
//! `vernam-persist`, `vernam-mem`, `vernam-rdtsc`, and optional `vernam-simd`). Separates its
//! Pure Information-Theoretic (`P = NP`-proof) core over `F_(2^127 - 1)` from its explicitly
//! labeled Minicrypt post-quantum hash layer (`keccak` / `address` / `ots_sig`) for zero-setup
//! air-gapped offline keygen.

pub use vernam_persist;
pub use vernam_primitives;
#[cfg(feature = "simd")]
pub use vernam_simd;

pub mod adaptive_tuner;
pub mod address;
pub mod agent_capability;
#[cfg(feature = "agi")]
pub mod agi_runtime;
pub mod bft;
pub mod blind_compute_escrow;
pub mod client_shield;
pub mod cold_wallet;
pub mod ct_hardening;
pub mod dag_consensus;
pub mod distributed_mpc;
pub mod dynamic_quorum;
pub mod entropy_beacon;
pub mod entropy_harvester;
pub mod epoch_ratchet;
pub mod explorer_ui;
pub mod fast_engine;
pub mod field;
pub mod fractal_wan_mesh;
pub mod geo_triangulation;
pub mod glass_break;
pub mod hw_entropy;
#[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
pub mod hyper_bench;
pub mod hyper_engine;
pub mod hyperscale_beacon;
pub mod hyperscale_das;
pub mod it_stream_channel;
pub mod keccak;
pub mod key_transport;
#[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
pub mod localnet_harness;
#[cfg(feature = "mpc-vm")]
pub mod mpc_bytecode;
pub mod mpc_defi;
#[cfg(feature = "mpc-vm")]
pub mod mpc_vm;
pub mod oblivious_shuffle;
pub mod otp;
pub mod ots_session;
pub mod ots_sig;
pub mod ots_wal;
pub mod p2p_mesh;
pub mod p2p_node;
pub mod pipelined_tcp_cluster;
pub mod pop_mining;
pub mod privacy_mpc;
pub mod protocol_bridge;
pub mod qkd;
pub mod rpc_gateway;
pub mod safety_finality;
pub mod simd_field;
pub mod sovereign_assets;
pub mod sovereign_subnet;
pub mod sovereign_vm;
pub mod spdz_mpc;
pub mod spdz_simd_batch;
pub mod state_validity;
pub mod storage;
pub mod subnet_router;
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
        format_validator_pubkeys_json, is_devnet_genesis_validator_pubkey,
        load_checkpoints_file, load_validator_pubkeys_file, parse_hex_16, parse_hex_32,
        parse_hex_u128, parse_json_str, parse_json_u64, parse_json_u64_array,
        pop_http_commit_sign_bytes, pop_http_submit_sign_bytes,
    };
}
pub mod tokenomics;
#[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
pub mod trillion_stream_mesh;
pub mod turbo_crypto;
pub mod turbo_express;
pub mod turbo_spdz;
pub mod uss_it;
pub mod validator_daemon;
pub mod validator_registry;
pub mod vault_recovery;
pub mod wallet;
pub mod wire_transport;
pub mod x402_agent_gateway;
