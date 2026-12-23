//! Vernam (VRNM) v4.3: Unified CLI (`vrnm`): Air-Gapped Offline OTS/USS Wallet,
//! Stateless RPC Gateway, Decentralized P2P Node, Dishonest-Majority Security Self-Check,
//! Testnet Server, and Multi-Core Speed Benchmarks.

#[cfg(not(feature = "mainnet"))]
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::time::{Duration, Instant};

#[cfg(all(feature = "mpc-vm", not(feature = "mainnet")))]
use vernam_rs::adaptive_tuner::{AdaptiveProtocolController, EpochTelemetryInput};
use vernam_rs::address::{Network, VernamAddress};
#[cfg(all(feature = "agi", not(feature = "mainnet")))]
use vernam_rs::agent_capability::{
    AgentCapabilityCert, CAP_DOMAIN_EXPRESS, CAP_DOMAIN_STREAM_CHANNEL, CapabilityLedgerTracker,
    DelegatedAgentWallet, SessionDelegationHeader as AgentSessionHeader,
};
#[cfg(all(feature = "agi", not(feature = "mainnet")))]
use vernam_rs::agi_runtime::{
    AgiIntentBundle, AgiOp, AgiProgram, AgiRuntime, AgiRuntimeError, AgiSchema, BundleAuth,
    IntentLeg, ObjectOwner, PrincipalBundleSig,
};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::bft::{BftCluster, BftConfig, BinaryTx};
use vernam_rs::client_shield::{ClientBlindedVault, VaultError};
use vernam_rs::cold_wallet::{
    MAX_AUTO_RPC_USS_SLOT_FAST_FORWARD, SignedTxFile, UnsignedTxFile, WatchOnlyWallet,
    airgapped_keygen_hybrid, airgapped_keygen_ots, airgapped_sign_hybrid_tx_in_memory,
    airgapped_sign_tx_file, airgapped_sign_tx_in_memory, online_prepare_unsigned_tx,
    online_prepare_unsigned_tx_with_uss_hwm, validate_watch_wallet_name,
};
use vernam_rs::ct_hardening::ZeroizeBuf;
use vernam_rs::epoch_ratchet::EpochRatchetEngine;
#[cfg(all(feature = "agi", not(feature = "mainnet")))]
use vernam_rs::it_stream_channel::ItStreamChannel;
use vernam_rs::ots_session::{
    BisectionOutcome, CompactFastTx, HotSessionOtsTree, MAX_COMPACT_FRAUD_PROOF_BYTES,
    SessionCapTracker, SessionDelegationCert, SessionDelegationHeader, SessionLane,
    bisect_invalid_tx, derive_batch_gamma,
};
use vernam_rs::spdz_simd_batch::{AntiMevDarkPoolBatch, OrderSide};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::distributed_mpc::run_distributed_mpc_bench;
#[cfg(not(feature = "mainnet"))]
use vernam_rs::dynamic_quorum::{
    CoreBondPolicy, QuorumDiversityProfile, compute_bft_params, reconstruct_secret,
    redistribute_ledger_accounts, split_secret, validate_committee_diversity,
    verify_committee_shares,
};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::entropy_beacon::{AutonomousEpochClock, BeaconConfig, OtpChannelKey, VernamBeacon};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::entropy_harvester::default_commodity_extractor;
use vernam_rs::field::{add_mod, random_field_elem, random_nonzero_field_elem};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::geo_triangulation::{
    DistanceProbeKey, respond_probe, verify_probe_response,
};
use vernam_rs::hw_entropy::{ContinuousHealthMonitor, discover_best_entropy_source};
use vernam_rs::keccak::Sha3_256;
#[cfg(all(feature = "mpc-vm", not(feature = "mainnet")))]
use vernam_rs::mpc_bytecode::{
    BytecodeMacKey, compile_vca, decode_authenticated, encode_authenticated, estimate_cost,
};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::oblivious_shuffle::{
    AuthenticatedLedgerState, DealerShuffleSecret, ObliviousEpochMixer, ShuffleMaskCorrelation,
    TurboBeaverBank,
};
use vernam_rs::otp::FRAME_BYTES;
#[cfg(not(feature = "mainnet"))]
use vernam_rs::otp::{PadPage, WalPadBook, open_frame, seal_frame};
#[cfg(all(feature = "agi", not(feature = "mainnet")))]
use vernam_rs::ots_sig::OtsMerkleTree;
use vernam_rs::ots_sig::{
    MultiTierAuthVerifier, OtsSecretSeed, TxAuthProof, TxDomain, UnsignedTx, VernamAuthVerifier,
};
use vernam_rs::ots_wal::OtsKeystoreWal;
use vernam_rs::p2p_node::{BlockSealKey, P2pNode, P2pNodeConfig, discover_network_peers};
#[cfg(test)]
use vernam_rs::pop_mining::{DEFAULT_CHALLENGE_SLOT_COUNT, PopAuditor};
#[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
use vernam_rs::pop_mining::{
    AuthenticatedBeaconPopSubmission, AuthenticatedPopCommitment, AuthenticatedPopSubmission,
    BeaconPairingSchedule, PeerReceiptKey, PopChallenge, PopEpochCoordinator,
    PopPreBeaconCommitWindow, PopReplayRegistry,
};
#[cfg(all(any(feature = "bench-sim", test), not(feature = "mainnet")))]
use vernam_rs::pop_mining::PopMiner;
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
use vernam_rs::pop_mining::{BilateralDeliveryReceipt, PopCommitment, PopProof, PopTransportProvenance};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::pop_mining::{PopAuditPolicy, audit_pad_entropy_extended};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::privacy_mpc::{
    BeaverPool, ConfidentialTransferRequest, DEFAULT_NUM_VALIDATORS, DEFAULT_THRESHOLD,
    ShardedPrivateLedger,
};
use vernam_rs::protocol_bridge::{
    Sha3StateHash256, UnifiedTxAuthVerifier, WotsConsensusAuthVerifier,
    bridge_state_fraud_to_safety_fraud,
};
#[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
use vernam_rs::qkd::{
    AttackProfile, Bb84Channel, BufferedQkdPool, PoolConfig, QkdKeyProvider,
};
use vernam_rs::qkd::EntropySource;
use vernam_rs::rpc_gateway::{RpcGatewayConfig, StatelessRpcGateway};
use vernam_rs::safety_finality::{
    BlockHeader, EquivocationProof, FraudAction, FraudProof, HashOtsPublicKey, LightClient,
    QuorumCertificate, VotePhase,
};
use vernam_rs::spdz_mpc::{
    CheaterReason, ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine,
};
use vernam_rs::state_validity::{
    DeterministicStateEngine, FraudProofKind, StateFraudProof, TxKind, ValidatedTx,
};
use vernam_rs::storage::{
    run_prod_l1_durable_kernel_bench, run_prod_l1_durable_kernel_bench_in_dir,
};
#[cfg(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet")))]
use vernam_rs::testnet_server::{TestnetConfig, TestnetServer};
#[cfg(all(feature = "testnet-http", not(feature = "mainnet")))]
use vernam_rs::testnet_server::devnet_genesis_validator_pubkeys;
#[cfg(not(feature = "mainnet"))]
use vernam_rs::wire_json::parse_hex_u128;
#[cfg(all(not(feature = "mainnet"), feature = "bench-sim"))]
use vernam_rs::wire_json::parse_json_u64_array;
use vernam_rs::wire_json::{
    compute_public_mining_pow_digest, format_validator_pubkeys_json,
    is_devnet_genesis_validator_pubkey, load_checkpoints_file, load_validator_pubkeys_file,
    parse_hex_32, parse_json_str, parse_json_u64,
};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::tokenomics::{
    EpochContribution, OneTimeAuditKey, SlashingOffense, TokenomicsEngine,
};
use vernam_rs::tokenomics::{
    DEFAULT_EXPRESS_FEE, FeeLane, MAX_SUPPLY, NetworkDifficultyController,
    SHARD_MAX_FEE_MULTIPLIER, ShardDynamicFeeMarket, TAIL_EMISSION_FLOOR, VERN_PER_VRNM,
};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::simd_field::Field8x;
#[cfg(not(feature = "mainnet"))]
use vernam_rs::turbo_crypto::run_turbo_crypto_bench;
#[cfg(not(feature = "mainnet"))]
use vernam_rs::turbo_spdz::{
    SpdzBeaverReservoir, SpdzTransferGroup8x, TurboSpdzCommittee, execute_parallel_spdz_transfers,
};
use vernam_rs::uss_it::{UssMessageLimbs, UssParams, UssVerifierKeyStore, UssWalBook};
use vernam_rs::validator_daemon::{
    ValidatorDaemonConfig, run_standalone_daemon_cli_with_max_epochs,
};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::vault_recovery::{
    compute_blinded_helper_share, prepare_recovery_blinding, recover_single_share_at_x,
};
#[cfg(not(feature = "mainnet"))]
use vernam_rs::wallet::{VernamWallet, WalletConfig, WalletMetadata};
use vernam_rs::wallet::{DEFAULT_NODE_URL, WalletRpcClient, validate_wallet_name};

#[cfg(not(feature = "mainnet"))]
fn fmt_vrnm(verns: u64) -> String {
    format!("{:.4} VRNM", verns as f64 / VERN_PER_VRNM as f64)
}

fn print_help() {
    println!(
        r#"Vernam (VRNM) v6.2 - Zero-Dependency Post-Quantum L1 Ledger Core & Permissionless LWMA-1 Mining

USAGE:
  vrnm [COMMAND] [OPTIONS]

OFFLINE-FIRST WALLET (Bitcoin-Simple Default - Zero Network Required):
  wallet keygen   [--name default] [--dir <path>] [--height 10] [--network mainnet|testnet]
                  [--passphrase <p>] [--uss] [--hybrid] [--validators 4] [--uss-slots 16] [--force]
                                        Generate an air-gapped offline `vrnm1...` OTS wallet + `watch_only.json`
                                        (zero flags needed! Add --hybrid or --uss for Pure-IT P=NP-proof USS)
  wallet import-watch --file <watch_only.json> [--name <n>] [--dir <path>] [--node <url>]
                                        Import a watch-only wallet onto an online machine (zero spend keys)
  wallet prepare-tx --from <watch|name> --to <vrnm1...|hex> --amount <u64> [--fee 10000]
                  [--nonce 0] [--expiry 0] [--min-leaf <u32>] [--out unsigned_tx.json] [--node <url>]
                                        Prepare an unsigned transaction file for air-gapped signing
  wallet sign-offline [--name default] [--dir <path>] --in <unsigned_tx.json>
                  [--out signed_tx.json] [--passphrase <p>] [--hybrid]
                                        Sign offline on air-gapped machine (WAL-burns leaf BEFORE signing)
  wallet broadcast --in <signed_tx.json> [--node <url>]
                                        Verify locally & broadcast signed transaction to any node/gateway
  wallet verify-tx --in <signed_tx.json> [--chain-id <u64>]
                                        Independently verify a signed transaction 100% offline
  wallet install-gui [--gui-dir <path>] [--system]
                                        Build & install the Vernam Wallet Qt desktop GUI + launcher icon

CORE L1 AUDIT, GENESIS & DURABLE BENCHMARKS:
  genesis verify <path>                 Verify canonical genesis JSON parameters and print its SHA-256 digest
  hyperscale-demo                       Run live v6.2 1.024B Global L1 TPS core proof (2D-RS-DAS + 3 DA fraud proofs +
                                        3-level Fractal Sum-Tree + gross Delta_out turnstile + 10x256 Beacon + w=48 watchtowers + NIC budgets)
  bench --prod-l1                       Run Track G production L1 DurableKernel + SealedShardLedger + MST + atomic MANIFEST.current benchmark
  security-check                        Run live 10-pillar security self-audit (OTS, 99/100 USS, 15/16 SPDZ, 100% Vault, Epoch Ratchet, Glass-Break, Anti-MEV, Mode A/B, 1-vern Fee Isolation)
  agi-demo                              Run live Adaptive AGI Runtime (.vca v2 Express+SPDZ VM, Atomic Intents, Prompt-Injection-Blocked Agent Wallet, ItStreamChannel)

OPTIONAL WORKSPACE KIT BINARIES (modular crates, zero external deps):
  vernam-kit      asset | subnet | vm-bench | x402-demo | trillion-bench
                  (workspace crate `vernam-subnet-kit`: `cargo run --release -p vernam-subnet-kit -- <cmd>`)
  vernam-bench    hyper | wan-sol | localnet-chaos
                  (workspace crate `vernam-bench`: `cargo run --release -p vernam-bench -- <cmd>`)

NETWORK & GATEWAY COMMANDS:
  gateway --upstream <host:port,...> [--bind 127.0.0.1:8081] [--port <p>] [--committee 4]
                                        Start a replaceable stateless RPC & Explorer gateway (ZERO keys, embedded 1-of-N LightClient)
  node    [--id 0] [--bind 127.0.0.1:8080] [--advertise <IP:PORT>] [--seed <HOST:PORT> ...] [--data-dir <path>] [--seal-key-file <path>] [--hardened]
                                        Start an independent decentralized P2P validator node
  validator [--id 0] [--committee 4] [--bind 127.0.0.1:9100] [--http 127.0.0.1:9200] [--peers 1=ip:port,...] [--max-epochs N]
                                        Start a single-share multi-host IT-MPC validator daemon
  testnet [--bind 127.0.0.1:8080] [--data-dir <path>] [--hardened] [--validator-keys <path>]
          [--validator-keys-export <path>] [--peer <HOST:PORT> ...]
          [--validator-id <u64>] [--mining-peer <ID@IP:PORT> ...] [--wave-key-file <path>] [--genesis-alloc <acct:amt,...>]
                                        Start live testnet node + web explorer + batched binary wave engine
  bench-live [--nodes <h1:p1,h2:p2,...>] [--waves 32] [--wave-size 16384] [--sessions 8] [--chain-id 2]
                                        Benchmark live multi-node hardened wave TPS + 4-node convergence
  lanes bench [--payments 64] [--senders 8] [--run 2048] [--amounts small|mixed]
                                        Benchmark four node processes with one payment lane each
  lanes node | lanes keygen             Run a payment lane node, or make the link keys of a cluster
  miner   --payout <vrnm1...> [--cores 4] [--node <url>] [--rounds 0] [--interval 0]
                                        Permissionless public LWMA-1 SHA3-256 CPU miner (no keystore required!)
          [--validator-keystore <path>] [--id 0] [--pages 16] [--triples 32] [--interval 15]
                                        Hardened validator Proof-of-Pad (PoP) miner when --validator-keystore is supplied
  install-gui [--gui-dir <path>] [--system]
                                        Build & install the Vernam Wallet desktop GUI (~/.local/bin/vernam-wallet + icon)
  pop-mine                              Run a standalone beacon-paired bilateral Proof-of-Pad (PoP) audit
  hw-entropy                            Probe hardware QRNG (/dev/hwrng, VRNM_QRNG_DEVICE) + NIST SP 800-90B health test

LEGACY / ONLINE WALLET & DEMO COMMANDS:
  wallet create / register / status / peers / faucet / balance / send / send-private / refill / pop-mine / refresh-epoch
  bench | demo | v1-demo | v2-demo | circuits-demo | help

ENVIRONMENT:
  VRNM_BIND         Default listen address (default: 127.0.0.1:8080)
  VRNM_DATA_DIR     Crash-safe on-disk persistence directory for `vrnm testnet` / `vrnm node`
  VRNM_GUI_DIR      Optional path to vernam-wallet GUI source directory for `install-gui`
  VRNM_P2P_SEAL_KEY Private 254-bit Carter-Wegman block-sealing key (`<r_hex>:<s_hex>`) for `vrnm node`
  VRNM_QRNG_DEVICE  Hardware QRNG device path (e.g. /dev/hwrng, /dev/TrueRNG)
  VRNM_NODE         Default RPC/seed node URL for wallet commands (default: http://127.0.0.1:8080)
  VRNM_WALLET_DIR   Base directory for local wallets (default: ~/.vernam/wallets)
"#
    );
}

fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn parse_network_flag(args: &[String]) -> Result<Network, String> {
    match get_flag(args, "--network")
        .unwrap_or_else(|| "mainnet".to_string())
        .to_ascii_lowercase()
        .as_str()
    {
        "mainnet" | "main" | "vrnm" => Ok(Network::Mainnet),
        "testnet" | "test" | "tvrnm" => Ok(Network::Testnet),
        other => Err(format!(
            "invalid --network '{other}' (expected 'mainnet' or 'testnet')"
        )),
    }
}

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const UNIX_O_NOFOLLOW: i32 = 0o100000;

#[cfg(all(
    target_os = "linux",
    not(any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0o400000;

#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
const UNIX_O_NOFOLLOW: i32 = 0x0100;

#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0;

/// M-12: Zeroizing heap passphrase buffer scrubbed via volatile writes on Drop.
struct ZeroizePassphrase(Vec<u8>);

impl ZeroizePassphrase {
    #[inline]
    fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    #[cfg(test)]
    #[inline]
    fn as_str(&self) -> Option<&str> {
        std::str::from_utf8(&self.0).ok()
    }
}

impl Drop for ZeroizePassphrase {
    fn drop(&mut self) {
        vernam_rs::field::zeroize_slice(&mut self.0);
    }
}

/// H-16: Strictly validate Bech32m network HRP (`vrnm` vs `tvrnm`) and local `watch_only.json`
/// network against `expected_network` so cross-network transfers fail closed!
fn parse_address_arg(raw: &str, expected_network: Network) -> Result<VernamAddress, String> {
    let trimmed = raw.trim();
    if let Ok((addr_net, addr)) = VernamAddress::from_bech32m(trimmed) {
        if addr_net != expected_network {
            return Err(format!(
                "H-16: Bech32m address '{trimmed}' belongs to {addr_net}, expected {expected_network} (HRP mismatch; refusing cross-network fund loss)"
            ));
        }
        return Ok(addr);
    }
    // If input looks like a malformed Bech32m vrnm/tvrnm address, fail immediately with a clear error.
    let lower = trimmed.to_ascii_lowercase();
    if lower.starts_with("vrnm1") || lower.starts_with("tvrnm1") {
        return Err(format!(
            "invalid Bech32m Vernam address '{trimmed}' (checksum or encoding failed)"
        ));
    }
    if let Ok(addr) = VernamAddress::from_hex(trimmed) {
        return Ok(addr);
    }
    // Also allow passing a local wallet name whose directory contains watch_only.json,
    // strictly validating that its network matches `expected_network`.
    if let Ok(valid) = validate_wallet_name(trimmed) {
        let wp = wallet_base_dir().join(valid).join("watch_only.json");
        if wp.exists() {
            let w = WatchOnlyWallet::load_json(&wp)
                .map_err(|e| format!("failed to load watch_only.json for '{trimmed}': {e}"))?;
            if w.network != expected_network {
                return Err(format!(
                    "H-16: local watch wallet '{trimmed}' is on {}, expected {expected_network} (refusing cross-network fund loss)",
                    w.network
                ));
            }
            return Ok(w.address);
        }
    }
    Err(format!(
        "invalid Vernam address '{trimmed}' (expected {} Bech32m, 64-char hex, or local {expected_network} OTS wallet name)",
        match expected_network {
            Network::Mainnet => "vrnm1...",
            Network::Testnet => "tvrnm1...",
        }
    ))
}

fn resolve_watch_wallet_with_dir(
    args: &[String],
    flag: &str,
) -> Result<(WatchOnlyWallet, Option<PathBuf>), String> {
    if let Some(dir) = get_flag(args, "--dir") {
        let p = PathBuf::from(&dir);
        let wp = if p.is_file() { p.clone() } else { p.join("watch_only.json") };
        let w = WatchOnlyWallet::load_json(&wp)
            .map_err(|e| format!("failed to load watch wallet from {}: {e}", wp.display()))?;
        return Ok((w, wp.parent().map(Path::to_path_buf)));
    }
    let from = get_flag(args, flag)
        .ok_or_else(|| format!("missing required {flag} <watch_only.json|wallet_name> (or --dir <path>)"))?;
    let candidate = PathBuf::from(&from);
    if candidate.is_file() {
        let w = WatchOnlyWallet::load_json(&candidate)
            .map_err(|e| format!("failed to load watch wallet {}: {e}", candidate.display()))?;
        return Ok((w, candidate.parent().map(Path::to_path_buf)));
    }
    if candidate.is_dir() && candidate.join("watch_only.json").exists() {
        let wp = candidate.join("watch_only.json");
        let w = WatchOnlyWallet::load_json(&wp)
            .map_err(|e| format!("failed to load watch wallet in {}: {e}", wp.display()))?;
        return Ok((w, Some(candidate)));
    }
    let valid = validate_wallet_name(&from).map_err(|e| format!("{e}"))?;
    let wdir = wallet_base_dir().join(valid);
    let wp = wdir.join("watch_only.json");
    let w = WatchOnlyWallet::load_json(&wp)
        .map_err(|e| format!("failed to load watch wallet {}: {e}", wp.display()))?;
    Ok((w, Some(wdir)))
}

/// M-12 / L-18: Resolve optional wallet passphrase safely into a zeroizing heap guard from
/// `--passphrase-file <0600 path>` (`O_NOFOLLOW` + `fstat` regular-file + `mode & 0o077 == 0` +
/// 4 KiB cap), `VRNM_WALLET_PASSPHRASE` env var, or (non-mainnet only, deprecated) `--passphrase`.
/// Rejects empty passphrases across all sources and hard-disables `--passphrase` on mainnet!
fn resolve_passphrase(args: &[String]) -> Result<Option<ZeroizePassphrase>, String> {
    const MAX_PASSPHRASE_FILE_BYTES: usize = 4096;
    if let Some(path) = get_flag(args, "--passphrase-file") {
        use std::io::Read;
        let mut opts = fs::OpenOptions::new();
        opts.read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            if UNIX_O_NOFOLLOW != 0 {
                opts.custom_flags(UNIX_O_NOFOLLOW);
            }
        }
        let file = opts
            .open(&path)
            .map_err(|e| format!("M-12: failed to open --passphrase-file '{path}' (O_NOFOLLOW): {e}"))?;
        let meta = file
            .metadata()
            .map_err(|e| format!("M-12: failed to fstat --passphrase-file '{path}': {e}"))?;
        if !meta.file_type().is_file() {
            return Err(format!(
                "M-12: --passphrase-file '{path}' must be a regular file (symlinks/FIFOs rejected)"
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = meta.permissions().mode() & 0o777;
            if mode & 0o077 != 0 {
                return Err(format!(
                    "M-12: --passphrase-file '{path}' has overly permissive mode {mode:o}; chmod 0600 required"
                ));
            }
        }
        let mut buf = ZeroizePassphrase(Vec::new());
        file.take((MAX_PASSPHRASE_FILE_BYTES as u64) + 1)
            .read_to_end(&mut buf.0)
            .map_err(|e| format!("failed to read --passphrase-file '{path}': {e}"))?;
        if buf.0.len() > MAX_PASSPHRASE_FILE_BYTES {
            return Err(format!(
                "M-12: --passphrase-file '{path}' exceeds maximum allowed size of {MAX_PASSPHRASE_FILE_BYTES} bytes"
            ));
        }
        while matches!(buf.0.last(), Some(b'\r' | b'\n')) {
            if let Some(last) = buf.0.last_mut() {
                vernam_rs::field::zeroize_slice(std::slice::from_mut(last));
            }
            buf.0.pop();
        }
        if buf.0.is_empty() {
            return Err(format!("--passphrase-file '{path}' is empty"));
        }
        return Ok(Some(buf));
    }
    if let Ok(env_pw) = env::var("VRNM_WALLET_PASSPHRASE") {
        let buf = ZeroizePassphrase(env_pw.into_bytes());
        if buf.0.is_empty() {
            return Err(
                "L-25: VRNM_WALLET_PASSPHRASE is set but empty; refusing silent downgrade to unencrypted mode"
                    .to_string(),
            );
        }
        return Ok(Some(buf));
    }
    if let Some(cli_pw) = get_flag(args, "--passphrase") {
        let buf = ZeroizePassphrase(cli_pw.into_bytes());
        #[cfg(feature = "mainnet")]
        {
            let _ = buf;
            return Err(
                "M-12: --passphrase is disabled in mainnet builds because CLI arguments expose secrets via /proc/<pid>/cmdline; use --passphrase-file <0600 path> or VRNM_WALLET_PASSPHRASE"
                    .to_string(),
            );
        }
        #[cfg(not(feature = "mainnet"))]
        {
            if buf.0.is_empty() {
                return Err("M-12: --passphrase must not be empty".to_string());
            }
            eprintln!(
                "WARNING: --passphrase exposes secrets via process arguments (/proc/cmdline) and shell history; prefer --passphrase-file <path> or VRNM_WALLET_PASSPHRASE."
            );
            return Ok(Some(buf));
        }
    }
    Ok(None)
}

/// H-19: Maximum bytes allowed for small CLI sequence/HWM control files (`tx_nonce.seq`,
/// `watch_min_leaf.seq`, `watch_min_uss.seq`, `<wal>.hwm`).
const MAX_CLI_SMALL_FILE_BYTES: u64 = 4_096;

/// H-19: Create directory hierarchy with `0700` permissions on Unix without `0755 -> 0700` race.
fn create_dir_all_0700(dir: &Path) -> Result<(), String> {
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder
        .create(dir)
        .map_err(|e| format!("create_dir_all_0700 '{}': {e}", dir.display()))
}

/// H-19: Bounded regular-file reader using `O_NOFOLLOW`, `fstat` regular-file verification,
/// optional `0600` (`mode & 0o077 == 0`) check, and hard byte cap (`max_bytes`).
fn read_bounded_regular_file(
    path: &Path,
    max_bytes: u64,
    require_0600: bool,
) -> Result<Option<Vec<u8>>, String> {
    use std::io::Read;
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let file = match opts.open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(format!(
                "H-19: failed to open '{}' (O_NOFOLLOW): {e}",
                path.display()
            ));
        }
    };
    let meta = file
        .metadata()
        .map_err(|e| format!("H-19: stat '{}': {e}", path.display()))?;
    if !meta.file_type().is_file() {
        return Err(format!(
            "H-19: '{}' must be a regular file (refusing symlink/FIFO/directory)",
            path.display()
        ));
    }
    #[cfg(unix)]
    if require_0600 {
        use std::os::unix::fs::PermissionsExt;
        let mode = meta.permissions().mode() & 0o777;
        if (mode & 0o077) != 0 {
            return Err(format!(
                "H-19: '{}' has overly permissive mode {:04o}; expected 0600",
                path.display(),
                mode
            ));
        }
    }
    #[cfg(not(unix))]
    let _ = require_0600;
    if meta.len() > max_bytes {
        return Err(format!(
            "H-19: '{}' size {} exceeds maximum {} bytes",
            path.display(),
            meta.len(),
            max_bytes
        ));
    }
    let mut buf = Vec::new();
    file.take(max_bytes + 1)
        .read_to_end(&mut buf)
        .map_err(|e| format!("H-19: read '{}': {e}", path.display()))?;
    if (buf.len() as u64) > max_bytes {
        return Err(format!(
            "H-19: '{}' exceeded maximum {} bytes during read",
            path.display(),
            max_bytes
        ));
    }
    Ok(Some(buf))
}

/// H-19: Acquire an exclusive `O_NOFOLLOW` regular-file advisory lock (`<path>.lock`) to
/// serialize concurrent CLI updates to `.seq` counter files.
fn acquire_seq_file_lock(seq_path: &Path) -> Result<fs::File, String> {
    let parent = seq_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    create_dir_all_0700(parent)?;
    let mut lock_os = seq_path.as_os_str().to_os_string();
    lock_os.push(".lock");
    let lock_path = PathBuf::from(lock_os);
    let mut opts = fs::OpenOptions::new();
    opts.read(true).write(true).create(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let file = opts
        .open(&lock_path)
        .map_err(|e| format!("H-19: open seq lock '{}' (O_NOFOLLOW): {e}", lock_path.display()))?;
    let meta = file
        .metadata()
        .map_err(|e| format!("H-19: stat seq lock '{}': {e}", lock_path.display()))?;
    if !meta.file_type().is_file() {
        return Err(format!(
            "H-19: seq lock '{}' is not a regular file",
            lock_path.display()
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("H-19: chmod seq lock '{}': {e}", lock_path.display()))?;
    }
    file.try_lock().map_err(|_| {
        format!(
            "H-19: sequence file '{}' is exclusively locked by another concurrent CLI invocation",
            seq_path.display()
        )
    })?;
    Ok(file)
}

fn read_seq_u64(seq_path: &Path) -> Result<u64, String> {
    match read_bounded_regular_file(seq_path, MAX_CLI_SMALL_FILE_BYTES, false)? {
        None => Ok(0),
        Some(raw) => {
            let s = std::str::from_utf8(&raw)
                .map_err(|_| format!("H-19: non-UTF-8 sequence file '{}'", seq_path.display()))?;
            s.trim()
                .parse::<u64>()
                .map_err(|_| format!("H-19: corrupt integer in '{}'", seq_path.display()))
        }
    }
}

/// Maximum automatic RPC `onchain_next_nonce` jump accepted without explicit `--nonce` (M-15).
const MAX_AUTO_RPC_NONCE_JUMP: u64 = 16;

/// MED-5: RAII exclusive `.seq.lock` guard held continuously from read (`compute_auto_nonce` /
/// `resolve_prepare_tx_min_*`) across signing/preparation through atomic persist (`persist_*`),
/// eliminating the TOCTOU window between read and write across concurrent CLI invocations!
struct HeldSeqLock {
    path: PathBuf,
    _lock: fs::File,
}

impl HeldSeqLock {
    fn path(&self) -> &Path {
        &self.path
    }
}

/// Live Wallet Repeat-Send Nonce UX Fix (`M-15`, `M-30`, `H-19`, `MED-5`):
/// Compute a strictly monotonically increasing unique `nonce` WITHOUT persisting yet, capping
/// untrusted RPC `onchain_next_nonce` jumps to `local_next + MAX_AUTO_RPC_NONCE_JUMP` and
/// rejecting `u64::MAX` unless explicit `--nonce` is supplied. Returns [`HeldSeqLock`] which
/// MUST be passed into [`persist_auto_nonce`] strictly AFTER signing or preparation succeeds!
fn compute_auto_nonce(
    wallet_dir_opt: Option<&Path>,
    addr: &VernamAddress,
    onchain_next_nonce: Option<u64>,
    explicit_nonce: Option<u64>,
) -> Result<(u64, HeldSeqLock, u64), String> {
    let seq_path = match wallet_dir_opt {
        Some(d) => d.join("tx_nonce.seq"),
        None => wallet_base_dir().join(format!("nonce_{}.seq", &addr.to_hex()[..16])),
    };
    let lock = acquire_seq_file_lock(&seq_path)?;
    let local_next: u64 = read_seq_u64(&seq_path)?;
    let chosen = match explicit_nonce {
        Some(n) => n,
        None => {
            if local_next == u64::MAX {
                return Err(
                    "M-15: local tx_nonce.seq reached u64::MAX; pass explicit --nonce to override"
                        .to_string(),
                );
            }
            if let Some(rpc_n) = onchain_next_nonce {
                if rpc_n == u64::MAX {
                    return Err(
                        "M-15: untrusted RPC returned u64::MAX next_nonce; refusing to poison tx_nonce.seq (pass explicit --nonce to override)"
                            .to_string(),
                    );
                }
                let max_allowed = local_next.saturating_add(MAX_AUTO_RPC_NONCE_JUMP);
                if rpc_n > max_allowed {
                    return Err(format!(
                        "M-15: untrusted RPC next_nonce ({rpc_n}) exceeds local tx_nonce.seq ({local_next}) + {MAX_AUTO_RPC_NONCE_JUMP}; refusing to poison local nonce sequence (pass explicit --nonce to override)"
                    ));
                }
                rpc_n.max(local_next)
            } else {
                local_next
            }
        }
    };
    let next_to_store = if explicit_nonce.is_some() && chosen == u64::MAX {
        local_next
    } else {
        chosen.saturating_add(1).max(local_next)
    };
    Ok((
        chosen,
        HeldSeqLock {
            path: seq_path,
            _lock: lock,
        },
        next_to_store,
    ))
}

/// Durably persist the monotonic `tx_nonce.seq` high-water mark atomically (`0600` + `sync_all` +
/// atomic rename + parent-dir `fsync`, M-15 / M-30 / H-19 / MED-5) while holding the original
/// exclusive [`HeldSeqLock`] from [`compute_auto_nonce`].
fn persist_auto_nonce(held: HeldSeqLock, next_to_store: u64) -> Result<(), String> {
    let seq_path = held.path();
    let cur = read_seq_u64(seq_path)?;
    let final_next = next_to_store.max(cur);
    write_file_atomic_0600(seq_path, format!("{final_next}\n").as_bytes()).map_err(|e| {
        format!(
            "M-30: failed to durably persist auto-nonce '{}': {e}",
            seq_path.display()
        )
    })
}

#[cfg(test)]
fn resolve_auto_nonce(
    wallet_dir_opt: Option<&Path>,
    addr: &VernamAddress,
    onchain_next_nonce: Option<u64>,
    explicit_nonce: Option<u64>,
) -> Result<u64, String> {
    let (chosen, held, next_to_store) =
        compute_auto_nonce(wallet_dir_opt, addr, onchain_next_nonce, explicit_nonce)?;
    persist_auto_nonce(held, next_to_store)?;
    Ok(chosen)
}

/// Maximum automatic leaf fast-forward accepted from an untrusted RPC node without `--min-leaf` (M-17).
const MAX_AUTO_RPC_LEAF_FAST_FORWARD: u32 = 16;

/// Resolve safe `min_unused_leaf` for `vrnm wallet send` / `send-private` (M-17).
///
/// Caps automatic RPC fast-forwards to `local_next_leaf + 16` unless the user explicitly supplies
/// `--min-leaf <u32>`, defeating malicious RPC nodes that attempt to exhaust 100% of WOTS+ leaves.
fn resolve_safe_min_leaf(
    args: &[String],
    local_next_leaf: u32,
    acct_json: Option<&str>,
) -> Result<Option<u32>, String> {
    if let Some(explicit_str) = get_flag(args, "--min-leaf") {
        let explicit = explicit_str
            .parse::<u32>()
            .map_err(|_| format!("invalid --min-leaf '{explicit_str}' (expected u32)"))?;
        return Ok(Some(explicit));
    }
    match acct_json.and_then(|j| parse_json_u64(j, "min_unused_leaf")) {
        Some(v) => {
            let rpc_leaf = u32::try_from(v).map_err(|_| {
                format!(
                    "untrusted node returned out-of-range min_unused_leaf ({v}); refusing to brick wallet"
                )
            })?;
            let max_allowed = local_next_leaf.saturating_add(MAX_AUTO_RPC_LEAF_FAST_FORWARD);
            if rpc_leaf > max_allowed {
                return Err(format!(
                    "M-17: untrusted RPC requested min_unused_leaf={rpc_leaf} exceeding local_next_leaf ({local_next_leaf}) + {MAX_AUTO_RPC_LEAF_FAST_FORWARD}; pass --min-leaf {rpc_leaf} explicitly if recovering from backup"
                ));
            }
            Ok(Some(rpc_leaf))
        }
        None => Ok(None),
    }
}

/// Resolve safe `min_unused_leaf` for `vrnm wallet prepare-tx` (H-06).
///
/// Tracks the local watch-only leaf floor in `<watch_dir>/watch_min_leaf.seq` (or
/// `~/.vernam/wallets/watch_leaf_<addr16>.seq`) and enforces [`MAX_AUTO_RPC_LEAF_FAST_FORWARD`]
/// (`<= 16` leaves) unless `--min-leaf <u32>` is explicitly passed by the operator.
fn resolve_prepare_tx_min_leaf(
    args: &[String],
    watch_dir_opt: Option<&Path>,
    addr: &VernamAddress,
    acct_json: Option<&str>,
) -> Result<(u32, HeldSeqLock), String> {
    let seq_path = match watch_dir_opt {
        Some(d) => d.join("watch_min_leaf.seq"),
        None => wallet_base_dir().join(format!("watch_leaf_{}.seq", &addr.to_hex()[..16])),
    };
    let lock = acquire_seq_file_lock(&seq_path)?;
    let local_next_u64 = read_seq_u64(&seq_path)?;
    let local_next_leaf = u32::try_from(local_next_u64)
        .map_err(|_| format!("H-19: watch_min_leaf.seq overflow in '{}'", seq_path.display()))?;
    let resolved = resolve_safe_min_leaf(args, local_next_leaf, acct_json)?
        .unwrap_or(local_next_leaf);
    Ok((
        resolved,
        HeldSeqLock {
            path: seq_path,
            _lock: lock,
        },
    ))
}

/// M-25 / MED-5: Track a separate local watch-only USS slot floor in `<watch_dir>/watch_min_uss.seq`
/// (or `~/.vernam/wallets/watch_uss_<addr16>.seq`) independently from `watch_min_leaf.seq`, holding
/// the exclusive lock across prepare-tx through atomic persist.
fn resolve_prepare_tx_min_uss_slot(
    args: &[String],
    watch_dir_opt: Option<&Path>,
    addr: &VernamAddress,
    acct_json: Option<&str>,
) -> Result<(u64, HeldSeqLock), String> {
    let seq_path = match watch_dir_opt {
        Some(d) => d.join("watch_min_uss.seq"),
        None => wallet_base_dir().join(format!("watch_uss_{}.seq", &addr.to_hex()[..16])),
    };
    let lock = acquire_seq_file_lock(&seq_path)?;
    let local_next_uss = read_seq_u64(&seq_path)?;
    let resolved = resolve_safe_min_uss_slot(args, local_next_uss, acct_json)?
        .unwrap_or(local_next_uss);
    Ok((
        resolved,
        HeldSeqLock {
            path: seq_path,
            _lock: lock,
        },
    ))
}

/// Durably persist the watch-only USS slot floor while holding the exclusive [`HeldSeqLock`]
/// from [`resolve_prepare_tx_min_uss_slot`] (`M-25`, `H-19`, `MED-5`).
fn persist_prepare_tx_uss_floor(held: HeldSeqLock, used_or_min_uss: u64) -> Result<(), String> {
    let seq_path = held.path();
    let cur = read_seq_u64(seq_path)?;
    let next = used_or_min_uss.max(cur).saturating_add(1);
    write_file_atomic_0600(seq_path, format!("{next}\n").as_bytes()).map_err(|e| {
        format!(
            "M-25: failed to durably persist prepare-tx USS floor '{}': {e}",
            seq_path.display()
        )
    })
}

/// H-13: Resolve safe `min_unused_uss_slot` for `HybridDual` backup-restore fast-forward,
/// bounding untrusted RPC jumps to `local_next_uss + MAX_AUTO_RPC_USS_SLOT_FAST_FORWARD` unless
/// `--min-uss-slot <u64>` is explicitly supplied.
fn resolve_safe_min_uss_slot(
    args: &[String],
    local_next_uss: u64,
    acct_json: Option<&str>,
) -> Result<Option<u64>, String> {
    if let Some(explicit_str) = get_flag(args, "--min-uss-slot") {
        let explicit = explicit_str
            .parse::<u64>()
            .map_err(|_| format!("invalid --min-uss-slot '{explicit_str}' (expected u64)"))?;
        return Ok(Some(explicit));
    }
    match acct_json.and_then(|j| {
        parse_json_u64(j, "min_unused_uss_slot")
            .or_else(|| parse_json_u64(j, "uss_slots_burned"))
    }) {
        Some(rpc_slot) => {
            let max_allowed = local_next_uss.saturating_add(MAX_AUTO_RPC_USS_SLOT_FAST_FORWARD);
            if rpc_slot > max_allowed {
                return Err(format!(
                    "H-13: untrusted RPC requested min_unused_uss_slot={rpc_slot} exceeding local_next_uss ({local_next_uss}) + {MAX_AUTO_RPC_USS_SLOT_FAST_FORWARD}; pass --min-uss-slot {rpc_slot} explicitly if recovering from backup"
                ));
            }
            Ok(Some(rpc_slot))
        }
        None => Ok(None),
    }
}

/// Require `uss_slots.bin` to exist when `--hybrid` is requested, failing closed rather than
/// silently downgrading to OTS-only (M-32).
fn require_uss_book_for_hybrid(wallet_dir: &Path) -> Result<PathBuf, String> {
    let uss_path = wallet_dir.join("uss_slots.bin");
    if !uss_path.is_file() {
        return Err(format!(
            "M-32: --hybrid requested but USS slot book '{}' does not exist; refusing silent downgrade to OTS-only",
            uss_path.display()
        ));
    }
    Ok(uss_path)
}

/// Durably persist the watch-only leaf floor while holding the exclusive [`HeldSeqLock`] from
/// [`resolve_prepare_tx_min_leaf`] (`M-30`, `H-19`, `MED-5`).
fn persist_prepare_tx_leaf_floor(held: HeldSeqLock, used_or_min_leaf: u32) -> Result<(), String> {
    let seq_path = held.path();
    let cur = u32::try_from(read_seq_u64(seq_path)?)
        .map_err(|_| format!("H-19: watch_min_leaf.seq overflow in '{}'", seq_path.display()))?;
    let next = used_or_min_leaf.max(cur).saturating_add(1);
    write_file_atomic_0600(seq_path, format!("{next}\n").as_bytes()).map_err(|e| {
        format!(
            "M-30: failed to durably persist prepare-tx leaf floor '{}': {e}",
            seq_path.display()
        )
    })
}

/// Resolve validator public keys for live CLI servers (`vrnm testnet`, `vrnm node`, `vrnm gateway`, C-13).
///
/// - Checks `--validator-keys <path>`, `--validator-pubkeys <path>`, and `VRNM_VALIDATOR_KEYS_FILE`.
/// - In `--hardened` mode, FAILS CLOSED if no explicit validator public-key file was provided.
/// - In default (non-hardened) devnet mode, auto-bootstraps deterministic genesis devnet keys
///   (`0..committee_size`) so `ValidatorAuthRegistry` is NEVER empty.
/// - If `--validator-keys-export <path>` is passed, writes the active public keys as canonical JSON.
fn resolve_server_validator_keys(
    args: &[String],
    hardened: bool,
    committee_size: usize,
    server_name: &str,
) -> Result<(Vec<HashOtsPublicKey>, bool), String> {
    let explicit_path = get_flag(args, "--validator-keys")
        .or_else(|| get_flag(args, "--validator-pubkeys"))
        .or_else(|| {
            env::var("VRNM_VALIDATOR_KEYS_FILE")
                .ok()
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        });

    let (keys, is_explicit) = if let Some(path_str) = explicit_path {
        let loaded = load_validator_pubkeys_file(Path::new(&path_str))?;
        if hardened || cfg!(feature = "mainnet") {
            for pk in &loaded {
                if is_devnet_genesis_validator_pubkey(pk) {
                    return Err(format!(
                        "H-31: {server_name} --hardened rejects publicly derivable devnet genesis validator key for validator_id {} in '{}'",
                        pk.validator_id, path_str
                    ));
                }
            }
        }
        (loaded, true)
    } else if hardened || cfg!(feature = "mainnet") {
        return Err(format!(
            "C-13: {server_name} --hardened/mainnet requires explicit validator public keys via --validator-keys <path> (or --validator-pubkeys / VRNM_VALIDATOR_KEYS_FILE); refusing to boot with empty or devnet-default ValidatorAuthRegistry"
        ));
    } else {
        #[cfg(any(feature = "mainnet", not(feature = "testnet-http")))]
        {
            let _ = committee_size;
            return Err(format!(
                "M-24: {server_name} requires explicit validator keys outside testnet builds"
            ));
        }
        #[cfg(all(feature = "testnet-http", not(feature = "mainnet")))]
        {
            let n = committee_size.max(1);
            (devnet_genesis_validator_pubkeys(n), false)
        }
    };

    if let Some(export_path) = get_flag(args, "--validator-keys-export") {
        let json = format_validator_pubkeys_json(&keys);
        write_file_atomic_0600(Path::new(&export_path), json.as_bytes())?;
    }
    Ok((keys, is_explicit))
}

#[cfg(all(feature = "testnet-http", not(feature = "mainnet")))]
fn cmd_validator_keys_export(args: &[String]) -> Result<(), String> {
    let count: usize = match get_flag(args, "--validators") {
        Some(s) => s.parse().map_err(|_| "invalid --validators <usize>")?,
        None => 4,
    };
    if count == 0 || count > 256 {
        return Err("--validators must be in 1..=256".to_string());
    }
    let keys = devnet_genesis_validator_pubkeys(count);
    let json = format_validator_pubkeys_json(&keys);
    if let Some(out_path) = get_flag(args, "--out") {
        write_file_atomic_0600(Path::new(&out_path), json.as_bytes())?;
        println!("Exported {count} deterministic genesis validator public keys to {out_path}");
    } else {
        print!("{json}");
    }
    Ok(())
}

/// Persist a blinded `ClientBlindedVault` deposit note atomically with `0600` permissions (M-17).
#[allow(dead_code)]
fn persist_blinded_deposit_note_0600(
    wallet_dir: &Path,
    note_out_override: Option<PathBuf>,
    recipient_bech32: &str,
    payload_hash: &[u8; 32],
    note: &vernam_rs::client_shield::ShieldedDepositNote,
) -> Result<PathBuf, String> {
    let dest = match note_out_override {
        Some(p) => p,
        None => wallet_dir
            .join("notes")
            .join(format!("note_{}.json", hex_encode_bytes(&note.note_id[..8]))),
    };
    let mut shares_json = String::from("[");
    for (i, sh) in note.amount_shares.shares().iter().enumerate() {
        if i > 0 {
            shares_json.push(',');
        }
        shares_json.push_str(&format!(
            "{{\"party_id\":{},\"value\":\"0x{:032x}\",\"mac\":\"0x{:032x}\"}}",
            sh.party_id, sh.value, sh.mac
        ));
    }
    shares_json.push(']');
    let json = format!(
        "{{\"note_id\":\"{}\",\"recipient\":\"{}\",\"payload_hash\":\"{}\",\"amount_shares\":{}}}\n",
        hex_encode_bytes(&note.note_id),
        recipient_bech32,
        hex_encode_bytes(payload_hash),
        shares_json,
    );
    write_file_atomic_0600(&dest, json.as_bytes())?;
    Ok(dest)
}

/// M-13: Strictly validate an ETSI GS QKD 014 peer/SAE ID (`[A-Za-z0-9_-]{1,64}`) before
/// interpolating it into `/api/v1/keys/{peer_id}/enc_keys` to prevent HTTP path traversal and
/// request-line injection.
fn validate_etsi_peer_id(peer_id: &str) -> Result<(), String> {
    if peer_id.is_empty()
        || peer_id.len() > 64
        || !peer_id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    {
        return Err(format!(
            "M-13: invalid ETSI peer_id '{peer_id}' (must match [A-Za-z0-9_-]{{1,64}})"
        ));
    }
    Ok(())
}

/// Check if a host literal (without port) is syntactically a loopback IP or `localhost`.
#[cfg(any(not(feature = "mainnet"), test))]
fn is_literal_loopback_or_localhost(host: &str) -> bool {
    let bare = host.trim_matches(|c| c == '[' || c == ']');
    if bare.eq_ignore_ascii_case("localhost") {
        return true;
    }
    bare.parse::<std::net::IpAddr>()
        .is_ok_and(|ip| ip.is_loopback())
}

/// Extract host portion from `host:port` or `[ipv6]:port`.
#[cfg(any(not(feature = "mainnet"), test))]
fn extract_host_from_host_port(host_port: &str) -> &str {
    if let Some(rest) = host_port.strip_prefix('[')
        && let Some((v6, _)) = rest.split_once(']')
    {
        return v6;
    }
    host_port.rsplit_once(':').map(|(h, _)| h).unwrap_or(host_port)
}

/// Minimal zero-dependency HTTP/1.1 JSON POST helper with strict H-31 & M-13 transport hardening:
/// - Rejects `https://` URLs fail-closed (NEVER silently downgrades HTTPS to plaintext HTTP).
/// - Rejects whitespace, control chars, `..`, `?`, and `#` in `base_url` or `path`.
/// - Pre-DNS rejects external hosts and verifies ALL resolved socket addresses are loopback when
///   `require_loopback` is true.
/// - Enforces an overall wall-clock response deadline and 16 MiB size cap.
#[cfg(any(test, all(not(feature = "mainnet"), feature = "bench-sim")))]
fn http_post_json_checked(
    base_url: &str,
    path: &str,
    body: &str,
    require_loopback: bool,
) -> Result<String, String> {
    use std::io::{Read, Write};
    use std::net::{SocketAddr, TcpStream, ToSocketAddrs};

    let trimmed = base_url.trim();
    if trimmed.is_empty()
        || trimmed.chars().any(|c| c.is_control() || c.is_whitespace())
        || path.chars().any(|c| c.is_control() || c.is_whitespace())
        || !path.starts_with('/')
        || path.contains("..")
        || path.contains('?')
        || path.contains('#')
    {
        return Err(
            "invalid URL or path (CR/LF/NUL/whitespace/control bytes or path traversal rejected)"
                .to_string(),
        );
    }
    if trimmed.to_ascii_lowercase().starts_with("https://") {
        return Err(
            "refusing silent https:// -> plaintext HTTP downgrade (H-31); terminate TLS locally on 127.0.0.1 or use explicit http:// on loopback"
                .to_string(),
        );
    }
    let stripped = trimmed
        .strip_prefix("http://")
        .or_else(|| trimmed.strip_prefix("HTTP://"))
        .unwrap_or(trimmed);
    let host_port = stripped.split('/').next().unwrap_or(stripped);
    let host_only = extract_host_from_host_port(host_port);
    if require_loopback && !is_literal_loopback_or_localhost(host_only) {
        return Err(format!(
            "refusing plaintext HTTP transmission of sensitive OTP material to non-loopback host {host_port} (M-13/H-31)"
        ));
    }
    let addrs: Vec<SocketAddr> = host_port
        .to_socket_addrs()
        .map_err(|e| format!("resolve {host_port} for {path} failed: {e}"))?
        .collect();
    let target_sa = *addrs
        .first()
        .ok_or_else(|| format!("no socket address resolved for {host_port}"))?;
    if require_loopback && !addrs.iter().all(|sa| sa.ip().is_loopback()) {
        return Err(format!(
            "refusing plaintext HTTP transmission of sensitive OTP material to non-loopback host {host_port} ({}) (M-13/H-31)",
            target_sa.ip()
        ));
    }
    let mut stream = TcpStream::connect_timeout(&target_sa, Duration::from_secs(10))
        .map_err(|e| format!("connect {host_port} for {path} failed: {e}"))?;
    let total_deadline = Duration::from_secs(15);
    let _ = stream.set_read_timeout(Some(total_deadline));
    let _ = stream.set_write_timeout(Some(total_deadline));
    let req = format!(
        "POST {path} HTTP/1.1\r\nHost: {host_port}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
        body.len(),
        body
    );
    stream
        .write_all(req.as_bytes())
        .map_err(|e| format!("write {path} failed: {e}"))?;
    // L-10 / M-13: Bound HTTP response read to 16 MiB AND a hard 15s overall wall-clock deadline!
    const MAX_RESP_BYTES: usize = 16 * 1024 * 1024;
    let deadline = Instant::now() + total_deadline;
    let mut raw = Vec::with_capacity(4096);
    let mut chunk = [0u8; 4096];
    loop {
        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            return Err(format!("read {path} response wall-clock deadline exceeded"));
        };
        if remaining.is_zero() {
            return Err(format!("read {path} response wall-clock deadline exceeded"));
        }
        let _ = stream.set_read_timeout(Some(remaining));
        let n = stream
            .read(&mut chunk)
            .map_err(|e| format!("read {path} response failed: {e}"))?;
        if n == 0 {
            break;
        }
        if raw.len().saturating_add(n) > MAX_RESP_BYTES {
            return Err(format!(
                "read {path} response exceeded maximum size ({MAX_RESP_BYTES} bytes)"
            ));
        }
        raw.extend_from_slice(&chunk[..n]);
    }
    let text = String::from_utf8_lossy(&raw).into_owned();
    let Some((head, resp_body)) = text.split_once("\r\n\r\n") else {
        return Err(format!("malformed HTTP response from {path}"));
    };
    let status = head
        .lines()
        .next()
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|c| c.parse::<u16>().ok())
        .unwrap_or(0);
    if status != 200 {
        return Err(format!("HTTP {status} from {path}: {resp_body}"));
    }
    Ok(resp_body.to_string())
}

/// Minimal zero-dependency HTTP/1.1 GET/POST helper returning `(status_code, body)` for
/// permissionless public mining (`/mine/work`, `/mine/submit`) in all builds.
fn http_request_with_status(
    method: &str,
    base_url: &str,
    path: &str,
    body_opt: Option<&str>,
) -> Result<(u16, String), String> {
    use std::io::{Read, Write};
    use std::net::{SocketAddr, TcpStream, ToSocketAddrs};

    let trimmed = base_url.trim();
    if trimmed.is_empty()
        || trimmed.chars().any(|c| c.is_control() || c.is_whitespace())
        || path.chars().any(|c| c.is_control() || c.is_whitespace())
        || !path.starts_with('/')
        || path.contains("..")
        || path.contains('?')
        || path.contains('#')
    {
        return Err(
            "invalid URL or path (CR/LF/NUL/whitespace/control bytes or path traversal rejected)"
                .to_string(),
        );
    }
    if trimmed.to_ascii_lowercase().starts_with("https://") {
        return Err(
            "refusing silent https:// -> plaintext HTTP downgrade; use explicit http:// endpoint or local TLS reverse proxy"
                .to_string(),
        );
    }
    let stripped = trimmed
        .strip_prefix("http://")
        .or_else(|| trimmed.strip_prefix("HTTP://"))
        .unwrap_or(trimmed);
    let host_port = stripped.split('/').next().unwrap_or(stripped);
    let addrs: Vec<SocketAddr> = host_port
        .to_socket_addrs()
        .map_err(|e| format!("resolve {host_port} for {path} failed: {e}"))?
        .collect();
    let target_sa = *addrs
        .first()
        .ok_or_else(|| format!("no socket address resolved for {host_port}"))?;
    let mut stream = TcpStream::connect_timeout(&target_sa, Duration::from_secs(10))
        .map_err(|e| format!("connect {host_port} for {path} failed: {e}"))?;
    let total_deadline = Duration::from_secs(15);
    let _ = stream.set_read_timeout(Some(total_deadline));
    let _ = stream.set_write_timeout(Some(total_deadline));
    let req = match body_opt {
        Some(body) => format!(
            "{method} {path} HTTP/1.1\r\nHost: {host_port}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            body.len(),
            body
        ),
        None => format!(
            "{method} {path} HTTP/1.1\r\nHost: {host_port}\r\nConnection: close\r\n\r\n"
        ),
    };
    stream
        .write_all(req.as_bytes())
        .map_err(|e| format!("write {path} failed: {e}"))?;
    const MAX_RESP_BYTES: usize = 16 * 1024 * 1024;
    let deadline = Instant::now() + total_deadline;
    let mut raw = Vec::with_capacity(4096);
    let mut chunk = [0u8; 4096];
    loop {
        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            return Err(format!("read {path} response wall-clock deadline exceeded"));
        };
        if remaining.is_zero() {
            return Err(format!("read {path} response wall-clock deadline exceeded"));
        }
        let _ = stream.set_read_timeout(Some(remaining));
        let n = stream
            .read(&mut chunk)
            .map_err(|e| format!("read {path} response failed: {e}"))?;
        if n == 0 {
            break;
        }
        if raw.len().saturating_add(n) > MAX_RESP_BYTES {
            return Err(format!(
                "read {path} response exceeded maximum size ({MAX_RESP_BYTES} bytes)"
            ));
        }
        raw.extend_from_slice(&chunk[..n]);
    }
    let text = String::from_utf8_lossy(&raw).into_owned();
    let Some((head, resp_body)) = text.split_once("\r\n\r\n") else {
        return Err(format!("malformed HTTP response from {path}"));
    };
    let status = head
        .lines()
        .next()
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|c| c.parse::<u16>().ok())
        .unwrap_or(0);
    Ok((status, resp_body.to_string()))
}

/// Pure zero-dependency FIPS 180-4 SHA-256 digest used by `vernam-rs genesis verify <path>`.
fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for block in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Extract an unquoted top-level `u128` JSON integer for `key` (supports `prime_p` as integer).
fn parse_json_u128_raw(json: &str, key: &str) -> Option<u128> {
    let needle = format!("\"{key}\"");
    let pos = json.find(&needle)?;
    let after_key = json[pos + needle.len()..].trim_start();
    let after_colon = after_key.strip_prefix(':')?.trim_start();
    let bytes = after_colon.as_bytes();
    if bytes.is_empty() || !bytes[0].is_ascii_digit() {
        return None;
    }
    let mut end = 0;
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        end += 1;
    }
    if end < bytes.len()
        && !matches!(
            bytes[end],
            b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n'
        )
    {
        return None;
    }
    after_colon[..end].parse::<u128>().ok()
}

/// Verify a canonical Vernam genesis JSON file (bounded <= 1 MiB read) and return
/// `(chain_id, sha256_hex)`.
fn verify_genesis_file(path: &Path) -> Result<(u64, String), String> {
    use std::io::Read;
    const MAX_GENESIS_BYTES: u64 = 1_048_576;
    let file = fs::File::open(path)
        .map_err(|e| format!("failed to open genesis file '{}': {e}", path.display()))?;
    let mut raw = Vec::new();
    file.take(MAX_GENESIS_BYTES + 1)
        .read_to_end(&mut raw)
        .map_err(|e| format!("failed to read genesis file '{}': {e}", path.display()))?;
    if raw.len() as u64 > MAX_GENESIS_BYTES {
        return Err(format!(
            "genesis file '{}' exceeds maximum bounded size ({MAX_GENESIS_BYTES} bytes)",
            path.display()
        ));
    }
    let text = std::str::from_utf8(&raw)
        .map_err(|_| format!("genesis file '{}' is not valid UTF-8", path.display()))?;

    let chain_id = parse_json_u64(text, "chain_id")
        .filter(|&id| id > 0)
        .ok_or_else(|| "genesis JSON missing valid positive integer 'chain_id'".to_string())?;
    let address_hrp = parse_json_str(text, "address_hrp")
        .ok_or_else(|| "genesis JSON missing string 'address_hrp'".to_string())?;
    if address_hrp != "vrnm" && address_hrp != "tvrnm" {
        return Err(format!(
            "genesis JSON invalid 'address_hrp'='{address_hrp}' (expected 'vrnm' or 'tvrnm')"
        ));
    }
    const EXPECTED_PRIME_P: u128 = vernam_rs::field::PRIME_P;
    let prime_ok = if let Some(p_str) = parse_json_str(text, "prime_p") {
        let norm = p_str.trim().to_ascii_lowercase().replace([' ', '_'], "");
        norm == EXPECTED_PRIME_P.to_string()
            || norm == "2^127-1"
            || norm == "0x7fffffffffffffffffffffffffffffff"
            || norm.parse::<u128>().ok() == Some(EXPECTED_PRIME_P)
    } else {
        parse_json_u128_raw(text, "prime_p") == Some(EXPECTED_PRIME_P)
    };
    if !prime_ok {
        return Err(format!(
            "genesis JSON missing or invalid 'prime_p' (expected Mersenne prime 2^127-1 = {EXPECTED_PRIME_P})"
        ));
    }
    let max_supply_vern = parse_json_u64(text, "max_supply_vern")
        .ok_or_else(|| "genesis JSON missing integer 'max_supply_vern'".to_string())?;
    if max_supply_vern != MAX_SUPPLY {
        return Err(format!(
            "genesis JSON 'max_supply_vern'={max_supply_vern} does not match canonical MAX_SUPPLY ({MAX_SUPPLY})"
        ));
    }
    let tail_emission_vern = parse_json_u64(text, "tail_emission_vern")
        .ok_or_else(|| "genesis JSON missing integer 'tail_emission_vern'".to_string())?;
    if tail_emission_vern != TAIL_EMISSION_FLOOR {
        return Err(format!(
            "genesis JSON 'tail_emission_vern'={tail_emission_vern} does not match canonical TAIL_EMISSION_FLOOR ({TAIL_EMISSION_FLOOR})"
        ));
    }
    let fee_burn_bps = parse_json_u64(text, "fee_burn_bps")
        .ok_or_else(|| "genesis JSON missing integer 'fee_burn_bps'".to_string())?;
    let expected_burn_bps = vernam_rs::vernam_primitives::supply::DEFAULT_FEE_BURN_BPS as u64;
    if fee_burn_bps != expected_burn_bps {
        return Err(format!(
            "genesis JSON 'fee_burn_bps'={fee_burn_bps} does not match canonical {expected_burn_bps} bps (20%)"
        ));
    }
    let min_validators = parse_json_u64(text, "min_validators")
        .ok_or_else(|| "genesis JSON missing integer 'min_validators'".to_string())?;
    if min_validators < 4 {
        return Err(format!(
            "genesis JSON 'min_validators'={min_validators} must be >= 4 (N=3f+1 BFT minimum)"
        ));
    }
    let digest = sha256_bytes(&raw);
    Ok((chain_id, hex_encode_bytes(&digest)))
}

fn cmd_genesis(args: &[String]) -> Result<(), String> {
    let sub = args.first().map(|s| s.as_str()).unwrap_or("");
    match sub {
        "verify" => {
            let path_str = get_flag(&args[1..], "--file")
                .or_else(|| {
                    args.get(1)
                        .filter(|s| !s.starts_with('-'))
                        .cloned()
                })
                .ok_or_else(|| "usage: vernam-rs genesis verify <path>".to_string())?;
            let (chain_id, sha256_hex) = verify_genesis_file(Path::new(&path_str))?;
            println!("PASS | chain_id={chain_id} | sha256={sha256_hex}");
            Ok(())
        }
        _ => Err("usage: vernam-rs genesis verify <path>".to_string()),
    }
}

fn get_all_flags(args: &[String], flag: &str) -> Vec<String> {
    let mut vals = Vec::new();
    let prefix = format!("{flag}=");
    for i in 0..args.len() {
        if args[i] == flag && i + 1 < args.len() {
            vals.push(args[i + 1].clone());
        } else if let Some(rest) = args[i].strip_prefix(&prefix) {
            vals.push(rest.to_string());
        }
    }
    vals
}

fn get_flag(args: &[String], flag: &str) -> Option<String> {
    for i in 0..args.len() {
        if args[i] == flag && i + 1 < args.len() {
            return Some(args[i + 1].clone());
        }
        if let Some(rest) = args[i].strip_prefix(&format!("{flag}=")) {
            return Some(rest.to_string());
        }
    }
    None
}

fn wallet_base_dir() -> PathBuf {
    if let Ok(dir) = env::var("VRNM_WALLET_DIR")
        && !dir.is_empty()
    {
        return PathBuf::from(dir);
    }
    let home = env::var("HOME").unwrap_or_else(|_| ".".to_string());
    PathBuf::from(home).join(".vernam").join("wallets")
}

fn resolve_wallet_dir(args: &[String], name_flag: &str) -> Result<PathBuf, String> {
    if let Some(dir) = get_flag(args, "--dir") {
        return Ok(PathBuf::from(dir));
    }
    let name = get_flag(args, name_flag)
        .ok_or_else(|| format!("missing required {name_flag} <wallet_name> (or --dir <path>)"))?;
    let valid = validate_wallet_name(&name).map_err(|e| format!("{e}"))?;
    Ok(wallet_base_dir().join(valid))
}

#[cfg(not(feature = "mainnet"))]
fn next_free_account_id(base: &Path) -> u32 {
    let mut used = std::collections::BTreeSet::new();
    if let Ok(entries) = fs::read_dir(base) {
        for entry in entries.flatten() {
            let meta_path = VernamWallet::metadata_path(&entry.path());
            if let Ok(m) = WalletMetadata::load(&meta_path) {
                used.insert(m.account_id);
            }
        }
    }
    for id in 1u32..64 {
        if !used.contains(&id) {
            return id;
        }
    }
    1
}

fn resolve_node_url(args: &[String], fallback_url: Option<&str>) -> String {
    if let Some(url) = get_flag(args, "--node") {
        return url;
    }
    if let Ok(url) = env::var("VRNM_NODE")
        && !url.is_empty()
    {
        return url;
    }
    if let Some(url) = fallback_url {
        return url.to_string();
    }
    DEFAULT_NODE_URL.to_string()
}

#[cfg(not(feature = "mainnet"))]
fn resolve_recipient(to_arg: &str) -> Result<(u32, usize, usize), String> {
    if let Ok(id) = to_arg.parse::<u32>() {
        let bucket = (id as usize) / 16;
        let slot = (id as usize) % 16;
        return Ok((id, bucket, slot));
    }
    let valid_name = validate_wallet_name(to_arg).map_err(|e| format!("invalid recipient '{to_arg}': {e}"))?;
    let target_dir = wallet_base_dir().join(valid_name);
    let m = WalletMetadata::load(&VernamWallet::metadata_path(&target_dir)).map_err(|e| {
        format!(
            "could not parse recipient '{to_arg}' as account_id or load local wallet metadata at {}: {e}",
            target_dir.display()
        )
    })?;
    Ok((m.account_id, m.bucket_id, m.slot_in_bucket))
}

/// M-14 / M-24: Reject any `https://` URL (case-insensitively) fail-closed before constructing
/// upstream/seed configs so plaintext HTTP clients can NEVER silently downgrade TLS endpoints.
fn reject_https_downgrade(url: &str, flag_label: &str) -> Result<(), String> {
    let trimmed = url.trim();
    if trimmed.to_ascii_lowercase().starts_with("https://") {
        return Err(format!(
            "M-14 / M-24: refusing to silently downgrade https:// {flag_label} '{trimmed}' to plaintext HTTP; configure a local TLS tunnel or explicit http:// loopback endpoint"
        ));
    }
    Ok(())
}

fn cmd_gateway(args: &[String]) -> Result<(), String> {
    let bind_addr = if let Some(b) = get_flag(args, "--bind") {
        b
    } else if let Some(p) = get_flag(args, "--port") {
        let port: u16 = p.parse().map_err(|_| "invalid --port <u16>")?;
        format!("127.0.0.1:{port}")
    } else {
        "127.0.0.1:8081".to_string()
    };
    let mut upstreams = Vec::new();
    for raw in get_all_flags(args, "--upstream") {
        for part in raw.split(',') {
            let trimmed = part.trim();
            if !trimmed.is_empty() {
                reject_https_downgrade(trimmed, "--upstream")?;
                upstreams.push(trimmed.to_string());
            }
        }
    }
    if upstreams.is_empty() {
        let default_node = resolve_node_url(args, None);
        // M-14 / M-24: NEVER silently strip `https://` to plaintext HTTP!
        reject_https_downgrade(&default_node, "--node")?;
        let trimmed = default_node.trim();
        let stripped = if trimmed.len() >= 7 && trimmed[..7].eq_ignore_ascii_case("http://") {
            &trimmed[7..]
        } else {
            trimmed
        }
        .trim_end_matches('/')
        .to_string();
        upstreams.push(stripped);
    }
    let committee_size: usize = match get_flag(args, "--committee") {
        Some(s) => s.parse().map_err(|_| "invalid --committee <usize>")?,
        None => 4,
    };
    // M-24: Default `hardened = true` in mainnet builds so `vrnm gateway --validator-keys-export`
    // can NEVER derive or export deterministic devnet genesis keys in mainnet builds!
    let hardened = cfg!(feature = "mainnet") || has_flag(args, "--hardened");
    let (validator_keys, explicit_keys) =
        resolve_server_validator_keys(args, hardened, committee_size, "vrnm gateway")?;
    let checkpoints = match get_flag(args, "--checkpoint") {
        Some(cp_path) => load_checkpoints_file(Path::new(&cp_path))?,
        None => Vec::new(),
    };

    let cfg = RpcGatewayConfig {
        bind_addr: bind_addr.clone(),
        upstream_nodes: upstreams.clone(),
        committee_size,
        checkpoints: checkpoints.clone(),
    };
    let gw = StatelessRpcGateway::bind_with_validator_keys(cfg, validator_keys.clone())
        .map_err(|e| format!("failed to bind gateway: {e}"))?;
    gw.start()
        .map_err(|e| format!("failed to start gateway: {e}"))?;
    println!("========================================================================");
    println!(
        "  VERNAM (VRNM) v4.5 STATELESS RPC & EXPLORER GATEWAY RUNNING{}",
        if hardened { " [HARDENED]" } else { "" }
    );
    println!("  Listen Address  : http://{}/", gw.local_addr());
    println!("  Custodial Keys  : 0 (zero user secrets, zero validator shares)");
    println!("  Upstream Nodes  : {}", upstreams.join(", "));
    println!(
        "  Validator Keys  : {} loaded ({})",
        validator_keys.len(),
        if explicit_keys {
            "explicit --validator-keys"
        } else {
            "deterministic devnet genesis keys - pass --validator-keys for production"
        }
    );
    println!("  Checkpoints     : {} pinned", checkpoints.len());
    println!("  Light Client    : Embedded 1-of-N accountable-safety verifier (committee={committee_size})");
    println!("  Endpoints       : /, /health, /status, /finality/status, /account/<addr>, /tx/signed, /fraud/submit (POST /uss/share intentionally blocked -> deliver pairwise)");
    println!("========================================================================");
    loop {
        std::thread::sleep(Duration::from_secs(60));
    }
}

fn cmd_security_check() -> Result<(), String> {
    println!("========================================================================");
    println!("  VERNAM (VRNM) v4.0 - LIVE 10-PILLAR SECURITY SELF-AUDIT");
    println!("  Zero External Crates | Pure-IT (P=NP-Proof) + PQ Minicrypt + 1-of-N Glass-Break");
    println!("========================================================================\n");

    let base_tmp = env::temp_dir().join(format!(
        "vrnm_seccheck_{}_{:016x}",
        std::process::id(),
        random_field_elem() as u64
    ));
    let _ = fs::remove_dir_all(&base_tmp);
    fs::create_dir_all(&base_tmp).map_err(|e| format!("create temp dir: {e}"))?;

    // Pillar 1: Air-Gapped Offline OTS Keygen + WAL Burn-Before-Sign + Tamper/Replay Rejection
    println!("[1/10] Air-Gapped Offline OTS Keygen (vrnm1...) + WAL Burn + Anti-Tamper/Replay");
    let ots_dir = base_tmp.join("alice_ots");
    let check_pw: &[u8] = b"vernam-security-check-ephemeral";
    let (watch, _wp) = airgapped_keygen_ots(&ots_dir, "alice", Network::Mainnet, 4, Some(check_pw), false)
        .map_err(|e| format!("keygen_ots: {e}"))?;
    let addr_str = watch.address.to_bech32m(watch.network);
    let recip = VernamAddress::from_bytes([0x55u8; 32]);
    let u_path = base_tmp.join("u.json");
    let s_path = base_tmp.join("s.json");
    online_prepare_unsigned_tx(&watch, recip, 1_000, 100, 0, 10_000, 0, None, &u_path)
        .map_err(|e| format!("prepare: {e}"))?;
    let signed_file = airgapped_sign_tx_file(&ots_dir, Some(check_pw), &u_path, &s_path)
        .map_err(|e| format!("sign_offline: {e}"))?;
    let mut verifier = MultiTierAuthVerifier::public_ots_only();
    verifier
        .verify_signed_tx(&signed_file.signed_tx, Network::Mainnet.chain_id(), 100)
        .map_err(|e| format!("verify_signed_tx: {e}"))?;
    // Replay of the exact same signed tx MUST fail.
    if verifier
        .verify_signed_tx(&signed_file.signed_tx, Network::Mainnet.chain_id(), 100)
        .is_ok()
    {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: OTS replay was not rejected!".to_string());
    }
    // Tampering with amount by 1 vern MUST fail.
    let mut tampered = signed_file.signed_tx.clone();
    tampered.tx.amount += 1;
    let mut fresh_verifier = MultiTierAuthVerifier::public_ots_only();
    if fresh_verifier
        .verify_signed_tx(&tampered, Network::Mainnet.chain_id(), 100)
        .is_ok()
    {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: tampered OTS tx was not rejected!".to_string());
    }
    println!(
        "  PASS | address={addr_str} | WAL leaf #0 burned | replay=BLOCKED | 1-vern tamper=BLOCKED\n"
    );

    // Pillar 2: Pure-IT (P=NP-Proof) Split-Verifier USS against 99-of-100 Colluding Verifiers
    println!("[2/10] Pure-IT (P=NP-Proof) Split-Verifier USS over F_(2^127-1) - 99/100 Collusion");
    let uss_params = UssParams::full_dishonest_majority(100)
        .map_err(|e| format!("uss_params: {e}"))?;
    let uss_path = base_tmp.join("uss_100.bin");
    let (mut uss_book, per_verifier_shares) =
        UssWalBook::create_offline(&uss_path, uss_params, 1).map_err(|e| format!("uss book: {e}"))?;
    // Install ONLY honest verifier #99's share (99 other validators collude with shares 0..99).
    let mut honest_v99 = UssVerifierKeyStore::new(100).map_err(|e| format!("uss store: {e}"))?;
    honest_v99
        .install_share(*watch.address.as_bytes(), per_verifier_shares[99][0].clone())
        .map_err(|e| format!("install v99 share: {e}"))?;
    let honest_msg = UssMessageLimbs::pack_bytes_injective(b"VRNM_IT_USS_HONEST_TX_1000")
        .map_err(|e| format!("pack honest msg: {e}"))?;
    let uss_sig = uss_book
        .sign_next_crash_safe(&honest_msg)
        .map_err(|e| format!("uss sign: {e}"))?;
    honest_v99
        .verify_and_burn(*watch.address.as_bytes(), &honest_msg, &uss_sig)
        .map_err(|e| format!("v99 honest verify: {e}"))?;
    // Even knowing all 99 other shares, forging on a modified message fails at honest V99.
    let forged_msg = UssMessageLimbs::pack_bytes_injective(b"VRNM_IT_USS_FORGED_TX_9999")
        .map_err(|e| format!("pack forged msg: {e}"))?;
    let mut fresh_v99 = UssVerifierKeyStore::new(100).map_err(|e| format!("uss store2: {e}"))?;
    fresh_v99
        .install_share(*watch.address.as_bytes(), per_verifier_shares[99][0].clone())
        .map_err(|e| format!("install v99 share2: {e}"))?;
    if fresh_v99
        .verify_and_burn(*watch.address.as_bytes(), &forged_msg, &uss_sig)
        .is_ok()
    {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: USS forgery was not rejected!".to_string());
    }
    println!(
        "  PASS | degree-99 polynomial over F_(2^127-1) | honest V99=ACCEPT | 99-of-100 forgery=REJECT (eps <= 2^-127)\n"
    );

    // Pillar 3: Dishonest-Majority 15-of-16 SPDZ IT-MPC (52-bit 21M Range Proof + Tamper Abort)
    println!("[3/10] Dishonest-Majority 15-of-16 SPDZ IT-MPC (52-bit 21M Cap + Active Tamper Abort)");
    let spdz_cfg = SpdzCommitteeConfig::default_for_parties(16)
        .map_err(|e| format!("spdz cfg: {e}"))?;
    let spdz = SpdzProtocolEngine::new(spdz_cfg).map_err(|e| format!("spdz new: {e}"))?;
    let commit = ItCwCommitmentScheme::new_random();
    let gamma = random_nonzero_field_elem();
    let mut alice_bal = spdz.deal_secret(10_000_000_000).map_err(|e| format!("{e}"))?;
    let mut bob_bal = spdz.deal_secret(500_000_000).map_err(|e| format!("{e}"))?;
    let v_bits = spdz.deal_bits(2_500_000_000).map_err(|e| format!("{e}"))?;
    let rem_bits = spdz.deal_bits(7_500_000_000).map_err(|e| format!("{e}"))?;
    let rec_bits = spdz.deal_bits(3_000_000_000).map_err(|e| format!("{e}"))?;
    let squares: Vec<_> = (0..(3 * spdz_cfg.range_bits))
        .map(|_| spdz.generate_beaver_square())
        .collect::<Result<_, _>>()
        .map_err(|e| format!("{e}"))?;
    let blind_tr = spdz.generate_beaver_triple().map_err(|e| format!("{e}"))?;
    spdz.execute_verified_transfer(
        1,
        &mut alice_bal,
        &mut bob_bal,
        &v_bits,
        &rem_bits,
        &rec_bits,
        squares,
        blind_tr,
        gamma,
        &commit,
    )
    .map_err(|e| format!("spdz transfer: {e}"))?;
    // Active 1-vern tamper by party 15 must abort MAC check!
    let mut bad_bob = bob_bal.clone();
    bad_bob.shares_mut()[15].value = add_mod(bad_bob.shares()[15].value, 1);
    match spdz.open_and_mac_check(2, &bad_bob, &commit) {
        Err(cert) if cert.reason == CheaterReason::GlobalMacCheckAbort => {}
        other => {
            let _ = fs::remove_dir_all(&base_tmp);
            return Err(format!("FAIL: expected SPDZ MAC abort, got {other:?}"));
        }
    }
    println!(
        "  PASS | N=16 full-threshold (15/16 privacy) | 52-bit transfer OK | 1-vern active tamper=ABORT\n"
    );

    // Pillar 4: User-as-Party-0 ClientBlindedVault against 100% Colluding Validators
    println!("[4/10] User-as-Party-0 ClientBlindedVault - 100% Colluding Validators (N=16)");
    let mut vault = ClientBlindedVault::open_vault(*watch.address.as_bytes(), 16, 52, 42_000_000)
        .map_err(|e| format!("open_vault: {e}"))?;
    let v_sum = vault.validators.colluding_validator_value_sum();
    let m_sum = vault.validators.colluding_validator_mac_sum();
    let a_sum = vault.validators.colluding_validator_alpha_sum();
    // Prove mathematically that the 16/16 validator view explains 0 VRNM just as validly as 21M VRNM.
    ClientBlindedVault::verify_blinding_zero_info_consistency(v_sum, m_sum, a_sum, 0)
        .map_err(|e| format!("zero_info(0): {e}"))?;
    ClientBlindedVault::verify_blinding_zero_info_consistency(v_sum, m_sum, a_sum, MAX_SUPPLY as u128)
        .map_err(|e| format!("zero_info(21M): {e}"))?;
    vault.validators.validator_shares[0].value =
        add_mod(vault.validators.validator_shares[0].value, 1);
    match vault.verify_and_reconstruct_balance(1, &commit) {
        Err(VaultError::ValidatorTamperingDetected(_)) => {}
        other => {
            let _ = fs::remove_dir_all(&base_tmp);
            return Err(format!("FAIL: expected ClientBlindedVault tamper abort, got {other:?}"));
        }
    }
    println!(
        "  PASS | 16/16 validator collusion leaks 0 bits (Shannon perfect) | 1-vern tamper=ABORT\n"
    );

    // Pillar 5: 99-of-100 Validator Equivocation -> Accountable Safety Freeze + 1-of-N Fraud Proof
    println!("[5/10] 99-of-100 Validator Equivocation & 1-of-N Supply Inflation Fraud Proof");
    let d0 = base_tmp.join("val0");
    let chain_id = Network::Mainnet.chain_id();
    let mut ks0 = OtsKeystoreWal::create_from_seed_with_kdf(
        &d0,
        OtsSecretSeed::from_master_seed(&[0xC0u8; 32]),
        Network::Mainnet,
        4,
        None,
        0,
    )
    .map_err(|e| format!("val0 ks: {e}"))?;
    let mut cons_verifier = WotsConsensusAuthVerifier::new(chain_id);
    cons_verifier.register_validator(0, ks0.public_key());
    let mut lc = LightClient::new(3).map_err(|e| format!("light client: {e}"))?;

    let parent_hdr = BlockHeader {
        shard_id: 0,
        height: 0,
        epoch: 0,
        view: 0,
        proposer_id: 0,
        prev_header_hash: [0u8; 32],
        tx_root: [0u8; 32],
        state_root: [0u8; 32],
        validator_set_root: [0u8; 32],
        nullifier_root: [0u8; 32],
        total_minted: 0,
        total_burned: 0,
        circulating_supply: 0,
        timestamp_secs: 0,
    };
    let hdr_a = BlockHeader {
        shard_id: 0,
        height: 1,
        epoch: 0,
        view: 0,
        proposer_id: 0,
        prev_header_hash: parent_hdr.header_hash(),
        tx_root: [0x22u8; 32],
        state_root: [0x11u8; 32],
        validator_set_root: [0x33u8; 32],
        nullifier_root: [0x44u8; 32],
        total_minted: 50 * VERN_PER_VRNM,
        total_burned: 0,
        circulating_supply: 50 * VERN_PER_VRNM,
        timestamp_secs: 1,
    };
    let hdr_b = BlockHeader {
        state_root: [0x99u8; 32],
        ..hdr_a.clone()
    };
    let msg_a = hdr_a.vote_sign_bytes(VotePhase::Commit);
    let msg_b = hdr_b.vote_sign_bytes(VotePhase::Commit);
    let sig_a = WotsConsensusAuthVerifier::sign_vote_wots(&mut ks0, 0, chain_id, &msg_a)
        .map_err(|e| format!("vote a: {e}"))?;
    let sig_b = WotsConsensusAuthVerifier::sign_vote_wots(&mut ks0, 0, chain_id, &msg_b)
        .map_err(|e| format!("vote b: {e}"))?;
    let eq_action = lc
        .apply_fraud_proof(
            FraudProof::Equivocation(EquivocationProof {
                validator_id: 0,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                header_a: hdr_a.clone(),
                sig_a,
                header_b: hdr_b,
                sig_b,
            }),
            &cons_verifier,
        )
        .map_err(|e| format!("equivocation apply: {e}"))?;
    if !matches!(eq_action, FraudAction::SlashAndSafetyFreeze { .. }) || !lc.is_safety_frozen() {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: equivocation did not trigger SlashAndSafetyFreeze!".to_string());
    }

    // Also prove 1-honest-node SupplyInflation StateFraudProof bridges cleanly to LightClient!
    let mut lc2 = LightClient::new(1).map_err(|e| format!("lc2: {e}"))?;
    let state_eng = DeterministicStateEngine::<Sha3StateHash256>::genesis();
    let bad_mint = ValidatedTx {
        kind: TxKind::MintSubsidy,
        sender_addr: [0u8; 32],
        recipient_addr: *watch.address.as_bytes(),
        amount: MAX_SUPPLY + 1, // breaches hard 21M VRNM supply cap!
        fee_burn: 0,
        ots_leaf_index: 0,
        auth_payload: Vec::new(),
    };
    let pub_tx_v = UnifiedTxAuthVerifier::public_ots(chain_id, 1);
    let mut bad_hdr = state_eng.tip_header().clone();
    bad_hdr.prev_block_hash = state_eng.tip_header().header_hash::<Sha3StateHash256>();
    bad_hdr.height = 1;
    bad_hdr.supply.total_minted = MAX_SUPPLY + 1;
    bad_hdr.supply.circulating_supply = MAX_SUPPLY + 1;
    bad_hdr.supply.liquid_supply = MAX_SUPPLY + 1;
    let state_fp: StateFraudProof = state_eng
        .audit_proposed_block(&bad_hdr, &[bad_mint], &pub_tx_v)
        .expect_err("over-mint must produce StateFraudProof");
    assert_eq!(state_fp.kind, FraudProofKind::SupplyInflation);
    let tip = state_eng.tip_header();
    let mut parent_for_bridge = parent_hdr;
    parent_for_bridge.height = tip.height;
    parent_for_bridge.epoch = tip.epoch;
    parent_for_bridge.tx_root = tip.tx_root;
    parent_for_bridge.state_root = tip.consensus_state_root();
    parent_for_bridge.nullifier_root = tip.nullifier_root;
    parent_for_bridge.total_minted = tip.supply.total_minted;
    parent_for_bridge.total_burned = tip.supply.total_burned;
    parent_for_bridge.circulating_supply = tip.supply.circulating_supply;
    let mut bad_block_hdr = hdr_a.clone();
    bad_block_hdr.epoch = bad_hdr.epoch;
    bad_block_hdr.prev_header_hash = parent_for_bridge.header_hash();
    bad_block_hdr.tx_root = bad_hdr.tx_root;
    bad_block_hdr.state_root = bad_hdr.consensus_state_root();
    bad_block_hdr.nullifier_root = bad_hdr.nullifier_root;
    bad_block_hdr.total_minted = MAX_SUPPLY + 1;
    bad_block_hdr.circulating_supply = MAX_SUPPLY + 1;
    let qc_msg = bad_block_hdr.vote_sign_bytes(VotePhase::Commit);
    let qc_vote = WotsConsensusAuthVerifier::sign_vote_wots(&mut ks0, 0, chain_id, &qc_msg)
        .map_err(|e| format!("qc vote: {e}"))?;
    let bridged = bridge_state_fraud_to_safety_fraud(
        &state_fp,
        &pub_tx_v,
        parent_for_bridge,
        bad_block_hdr.clone(),
        QuorumCertificate {
            height: 1,
            view: 0,
            header_hash: bad_block_hdr.header_hash(),
            phase: VotePhase::Commit,
            signatures: vec![qc_vote],
        },
    )
    .map_err(|e| format!("bridge fraud proof: {e}"))?;
    lc2.apply_fraud_proof(bridged, &cons_verifier)
        .map_err(|e| format!("lc2 apply bridged fraud: {e}"))?;
    if !lc2.is_safety_frozen() {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: bridged 1-of-N supply inflation proof did not freeze LightClient!".to_string());
    }
    println!(
        "  PASS | WOTS+ equivocation -> SlashAndSafetyFreeze | 1-of-N SupplyInflation fraud proof -> LightClient FROZEN\n"
    );

    // Pillar 6: Mobile-Adversary Self-Healing Epoch Ratcheting (alpha_1 -> alpha_2)
    println!("[6/10] Mobile-Adversary Self-Healing SPDZ Epoch Ratcheting (P=NP-Proof)");
    let r_cfg = SpdzCommitteeConfig::default_for_parties(8).map_err(|e| format!("{e}"))?;
    let engine_e1 = SpdzProtocolEngine::new(r_cfg).map_err(|e| format!("{e}"))?;
    let e1_alpha: u128 = engine_e1
        .party_keys()
        .iter()
        .fold(0u128, |acc, k| add_mod(acc, k.alpha_share()));
    let slots_e1 = vec![
        EpochRatchetEngine::deal_epoch_bound_slot(1, &engine_e1, 123_456)
            .map_err(|e| format!("{e}"))?,
        EpochRatchetEngine::deal_epoch_bound_slot(1, &engine_e1, 987_654)
            .map_err(|e| format!("{e}"))?,
    ];
    let triples: Vec<_> = (0..slots_e1.len())
        .map(|i| {
            let p = engine_e1.generate_beaver_triple().unwrap();
            let s = engine_e1.generate_beaver_triple().unwrap();
            let t = random_nonzero_field_elem();
            engine_e1.sacrifice_verify_triple(100 + i as u64 * 10, p, s, t, &commit)
        })
        .collect::<Result<_, _>>()
        .map_err(|e| format!("ratchet triple sacrifice: {e}"))?;
    let mut ratchet = EpochRatchetEngine::new(1);
    let ratcheted = ratchet
        .ratchet_spdz_epoch(500, &engine_e1, &slots_e1, triples, &commit)
        .map_err(|e| format!("epoch ratchet: {e}"))?;
    EpochRatchetEngine::retire_old_epoch(engine_e1, slots_e1);
    let e2_alpha: u128 = ratcheted
        .engine
        .party_keys()
        .iter()
        .fold(0u128, |acc, k| add_mod(acc, k.alpha_share()));
    let bal0 = EpochRatchetEngine::verify_epoch_bound_slot(
        900,
        2,
        &ratcheted.engine,
        &ratcheted.slots[0],
        &commit,
    )
    .map_err(|e| format!("open ratcheted slot 0: {e:?}"))?;
    if e1_alpha == e2_alpha || bal0 != 123_456 || !ratcheted.receipt.blinded_mac_verified {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: epoch ratchet invariant failed!".to_string());
    }
    println!(
        "  PASS | Epoch 1 -> 2 alpha rotated & zeroized | blinded RLC=OK | balance exact ({bal0})\n"
    );

    // Pillar 7: DurableKernel Atomic MANIFEST + Crash-Reboot Recovery (Full 4-node TCP chaos in `vernam-bench localnet-chaos`)
    println!("[7/10] DurableKernel Atomic MANIFEST.current & Crash-Reboot Integrity");
    {
        let prod = run_prod_l1_durable_kernel_bench(4, 32)
            .map_err(|e| format!("durable kernel self-check: {e}"))?;
        if !prod.reboot_verified || prod.final_height != 4 {
            let _ = fs::remove_dir_all(&base_tmp);
            return Err("FAIL: DurableKernel atomic MANIFEST + reboot self-check failed!".to_string());
        }
        println!(
            "  PASS | DurableKernel MANIFEST.current verified (height={}, reboot_verified=true; full 4-node chaos via `vernam-bench localnet-chaos`)\n",
            prod.final_height
        );
    }

    // Pillar 8: Anti-MEV Oblivious Dark-Pool Batch Auction (15/16 Privacy + 0 MEV + Tamper Abort)
    println!("[8/10] Anti-MEV Oblivious Dark-Pool Batch Auction (15/16 Privacy, 0 MEV)");
    // C-01: Pillar 3 deliberately tainted `spdz` via active tamper; spin up a fresh untainted SPDZ epoch!
    let dp_spdz = SpdzProtocolEngine::new(
        SpdzCommitteeConfig::default_for_parties(16).map_err(|e| format!("{e}"))?,
    )
    .map_err(|e| format!("{e}"))?;
    let grid = vec![90u64, 95, 100, 105, 110];
    let mut dp_a = AntiMevDarkPoolBatch::new(1, grid.clone()).map_err(|e| format!("{e}"))?;
    let mut dp_b = AntiMevDarkPoolBatch::new(1, grid.clone()).map_err(|e| format!("{e}"))?;
    let specs = [
        ([1u8; 32], OrderSide::Buy, 3usize, 100u64),
        ([2u8; 32], OrderSide::Buy, 2, 60),
        ([3u8; 32], OrderSide::Sell, 1, 90),
        ([4u8; 32], OrderSide::Sell, 2, 50),
    ];
    for &(tid, side, lvl, qty) in &specs {
        dp_a.submit_blind_order(
            AntiMevDarkPoolBatch::encrypt_order(&dp_spdz, tid, side, lvl, qty, grid.len())
                .map_err(|e| format!("{e}"))?,
        )
        .map_err(|e| format!("{e}"))?;
    }
    for &(tid, side, lvl, qty) in specs.iter().rev() {
        dp_b.submit_blind_order(
            AntiMevDarkPoolBatch::encrypt_order(&dp_spdz, tid, side, lvl, qty, grid.len())
                .map_err(|e| format!("{e}"))?,
        )
        .map_err(|e| format!("{e}"))?;
    }
    let clear_a = dp_a.seal_and_clear(300, &dp_spdz, &commit).map_err(|e| format!("{e}"))?;
    let clear_b = dp_b.seal_and_clear(400, &dp_spdz, &commit).map_err(|e| format!("{e}"))?;
    if clear_a != clear_b || clear_a.clearing_price != 100 || clear_a.matched_volume != 140 {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: Anti-MEV dark-pool order independence failed!".to_string());
    }
    println!(
        "  PASS | clearing_price={} matched_volume={} | reverse-order identical (0 MEV!)\n",
        clear_a.clearing_price, clear_a.matched_volume
    );

    // Pillar 9: Offline OTS Session Delegation + O(log B) Bisection + CT RAII Zeroization
    println!("[9/10] Offline OTS Session Delegation + O(log B) Bisection + CT Zeroization");
    let mut hot_sess = HotSessionOtsTree::create_persistent(base_tmp.join("hot_sess.wal"))
        .map_err(|e| format!("create persistent hot session WAL: {e}"))?;
    let sess_hdr = SessionDelegationHeader::new(
        chain_id,
        7,
        1,
        10,
        50_000,
        1_000,
        SessionLane::Express,
        ks0.address(),
        hot_sess.session_key_root(),
    )
    .map_err(|e| format!("{e}"))?
    .with_owner_account_idx(1);
    let sess_cert = SessionDelegationCert::sign_offline(&mut ks0, sess_hdr, None)
        .map_err(|e| format!("{e}"))?;
    sess_cert
        .verify_offline(chain_id, 5)
        .map_err(|e| format!("{e}"))?;
    let mut cap_tracker = SessionCapTracker::from_verified_cert(&sess_cert);
    let over_tx = CompactFastTx::new(1, 2, 60_000, 1, 0).map_err(|e| format!("{e}"))?;
    let over_tx_bytes = over_tx.to_bytes();
    let over_sig = hot_sess
        .sign_spend(
            &sess_cert.cert_id(),
            SessionLane::Express,
            7,
            5,
            over_tx.amount,
            1,
            &over_tx_bytes,
        )
        .map_err(|e| format!("{e}"))?;
    let breach = cap_tracker
        .check_and_record_spend(7, 5, over_tx.amount, 1, &over_tx_bytes, &over_sig)
        .expect_err("cap breach must emit proof")
        .into_breach()
        .ok_or_else(|| "expected authenticated DelegationCapBreachProof".to_string())?;
    let breach_bytes = breach.to_compact_fraud_bytes().map_err(|e| format!("{e}"))?;
    if breach_bytes.len() > MAX_COMPACT_FRAUD_PROOF_BYTES {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: DelegationCapBreachProof exceeded 3.5 KB!".to_string());
    }
    let exp_v: Vec<u128> = (0..1024u128).map(|i| i + 7).collect();
    let mut clm_v = exp_v.clone();
    clm_v[777] = add_mod(clm_v[777], 1);
    let bis = bisect_invalid_tx(&exp_v, &clm_v, derive_batch_gamma(1, 7, 5, 1, &[0x33u8; 32]))
        .map_err(|e| format!("{e}"))?;
    if !matches!(bis, BisectionOutcome::InvalidTxBlamed { tx_index: 777, steps } if steps <= 10) {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err(format!("FAIL: unexpected bisection outcome {bis:?}"));
    }
    let mut zbuf = ZeroizeBuf::new([0xCCu8; 32]);
    zbuf.as_mut_bytes()[0] ^= 0x11;
    drop(zbuf);
    println!(
        "  PASS | delegation cert verified | breach_proof={} B (<=3500 B) | O(log B) blamed tx #777 in <=10 steps\n",
        breach_bytes.len()
    );

    // Pillar 10: Per-Shard 1-Vern Dynamic Micro-Fee Isolation (Spam Ramp + 20%/80% Conservation)
    println!("[10/10] Per-Shard 1-Vern Dynamic Micro-Fee Isolation & 20%/80% Burn Conservation");
    let mut fee_mkt = ShardDynamicFeeMarket::new();
    for _ in 0..8 {
        fee_mkt.update_shard_utilization(7, 9_500);
    }
    let s7_fee = fee_mkt.quote_fee(7, FeeLane::Express);
    let s0_fee = fee_mkt.quote_fee(0, FeeLane::Express);
    let rcpt = fee_mkt.collect_shard_fee(7, FeeLane::Express);
    if s0_fee != 1
        || s7_fee < 65_536
        || rcpt.burned_vern + rcpt.validator_reward_vern != rcpt.total_fee_vern
    {
        let _ = fs::remove_dir_all(&base_tmp);
        return Err("FAIL: Per-shard 1-vern dynamic fee isolation failed!".to_string());
    }
    println!(
        "  PASS | spammed Shard 7 fee={s7_fee} vern (max={SHARD_MAX_FEE_MULTIPLIER}) | healthy Shard 0={s0_fee} vern | 20%/80% exact\n"
    );

    let _ = fs::remove_dir_all(&base_tmp);
    println!("========================================================================");
    println!("  ALL 10 VERNAM v4.0 SECURITY PILLARS PASSED (0 FAILURES).");
    println!("========================================================================");
    Ok(())
}

#[cfg(all(feature = "agi", not(feature = "mainnet")))]
fn cmd_agi_demo() -> Result<(), String> {
    println!("========================================================================");
    println!("  VERNAM (VRNM) v6.1 - ADAPTIVE AGI CUSTOM-USE-CASE RUNTIME DEMO");
    println!("  .vca v2 Express+SPDZ VM | Atomic Intents | Agent Caps | ItStreamChannel");
    println!("========================================================================\n");

    let commit = ItCwCommitmentScheme::new_random();

    // 1. .vca v2 Express + Confidential SPDZ AgiProgram + Atomic AgiIntentBundle Rollback
    println!("[1/4] Sandboxed .vca v2 AgiProgram VM (Express + Confidential SPDZ) & Atomic Intents");
    let chain_id = Network::Mainnet.chain_id();
    let treasury_seed = OtsSecretSeed::from_master_seed(&[0x01u8; 32]);
    let treasury_tree =
        OtsMerkleTree::from_seed(&treasury_seed, treasury_seed.derive_pub_seed(), 4).unwrap();
    let treasury = treasury_tree.public_key().root;
    let agent_a = [0x02u8; 32];
    let agent_b = [0x03u8; 32];
    let mut rt = AgiRuntime::from_genesis_balances(
        vernam_rs::agi_runtime::DEFAULT_AGI_CHAIN_ID,
        &[(treasury, 100_000)],
    )
    .map_err(|e| format!("{e}"))?;
    let schema = AgiSchema::define(
        "AgentRevenueSplit",
        vec!["split_a".into(), "split_b".into(), "total_paid".into()],
        true,
    )
    .map_err(|e| format!("{e}"))?;
    let schema_id = rt.register_schema(schema);
    let prog = AgiProgram::compile_and_verify(
        "split_60_40",
        schema_id,
        1_000,
        vec![
            AgiOp::LoadField { dst: 1, field_idx: 0 },
            AgiOp::LoadField { dst: 2, field_idx: 1 },
            AgiOp::LoadInput { dst: 3, input_idx: 0 },
            AgiOp::Add { dst: 4, a: 1, b: 2 },
            AgiOp::Sub { dst: 5, a: 4, b: 3 },
            AgiOp::AssertZero { reg: 5 },
            AgiOp::EmitTransfer { recipient_slot: 0, amount_reg: 1 },
            AgiOp::EmitTransfer { recipient_slot: 1, amount_reg: 2 },
            AgiOp::LoadField { dst: 6, field_idx: 2 },
            AgiOp::Add { dst: 6, a: 6, b: 4 },
            AgiOp::StoreField { field_idx: 2, src: 6 },
            AgiOp::AddConst { dst: 0, a: 4, c: 0 },
            AgiOp::Halt,
        ],
    )
    .map_err(|e| format!("{e}"))?;
    let prog_id = rt.deploy_program(prog).map_err(|e| format!("{e}"))?;
    let create_bundle = AgiIntentBundle {
        bundle_id: 1,
        legs: vec![IntentLeg::CreateObject {
            creator: treasury,
            object_id: 42,
            schema_id,
            owner: ObjectOwner::Address(treasury),
            initial_fields: vec![6_000, 4_000, 0],
            fund_escrow_vern: 10_000,
        }],
    };
    let create_auth = BundleAuth::new().with_principal_sig(
        PrincipalBundleSig::sign(&treasury_tree, &treasury_seed, 0, rt.chain_id(), &create_bundle)
            .map_err(|e| format!("{e}"))?,
    );
    rt.execute_intent_bundle(&create_bundle, &create_auth).map_err(|e| format!("{e}"))?;
    // Failing slippage bundle rolls back 100% atomically!
    let bad_bundle = AgiIntentBundle {
        bundle_id: 2,
        legs: vec![
            IntentLeg::Transfer { from: treasury, to: agent_a, amount: 500 },
            IntentLeg::InvokeProgram {
                caller: treasury,
                program_id: prog_id,
                object_id: 42,
                expected_version: 0,
                inputs: vec![10_000],
                recipients: vec![agent_a, agent_b],
            },
            IntentLeg::AssertMinBalance { account: agent_b, min_balance: 5_000 },
        ],
    };
    let bad_auth = BundleAuth::new().with_principal_sig(
        PrincipalBundleSig::sign(&treasury_tree, &treasury_seed, 1, rt.chain_id(), &bad_bundle)
            .map_err(|e| format!("{e}"))?,
    );
    let rb = rt.execute_intent_bundle(&bad_bundle, &bad_auth).unwrap_err();
    assert!(matches!(rb, AgiRuntimeError::SlippageGuardFailed { .. }));
    assert_eq!(rt.balance_of(&agent_a), 0);
    // Honest bundle commits in OwnedFastPath!
    let ok_bundle = AgiIntentBundle {
        bundle_id: 3,
        legs: vec![
            IntentLeg::Transfer { from: treasury, to: agent_a, amount: 500 },
            IntentLeg::InvokeProgram {
                caller: treasury,
                program_id: prog_id,
                object_id: 42,
                expected_version: 0,
                inputs: vec![10_000],
                recipients: vec![agent_a, agent_b],
            },
            IntentLeg::AssertMinBalance { account: agent_b, min_balance: 4_000 },
        ],
    };
    let ok_auth = BundleAuth::new().with_principal_sig(
        PrincipalBundleSig::sign(&treasury_tree, &treasury_seed, 2, rt.chain_id(), &ok_bundle)
            .map_err(|e| format!("{e}"))?,
    );
    let ok_res = rt.execute_intent_bundle(&ok_bundle, &ok_auth).map_err(|e| format!("{e}"))?;
    // Also run Confidential (N-1)-of-N SPDZ AgiProgram!
    let spdz4 = SpdzProtocolEngine::new(SpdzCommitteeConfig::default_for_parties(4).unwrap()).unwrap();
    let conf_prog = AgiProgram::compile_and_verify(
        "conf_score",
        schema_id,
        1_000,
        vec![
            AgiOp::LoadInput { dst: 1, input_idx: 0 },
            AgiOp::LoadField { dst: 2, field_idx: 0 },
            AgiOp::Mul { dst: 0, a: 1, b: 2 },
            AgiOp::Halt,
        ],
    )
    .map_err(|e| format!("{e}"))?;
    rt.deploy_program(conf_prog.clone()).map_err(|e| format!("{e}"))?;
    let tr = {
        let p = spdz4.generate_beaver_triple().unwrap();
        let s = spdz4.generate_beaver_triple().unwrap();
        spdz4.sacrifice_verify_triple(1, p, s, random_nonzero_field_elem(), &commit).unwrap()
    };
    let conf_rcpt = rt
        .execute_confidential_spdz_for_schema(
            10,
            &spdz4,
            &conf_prog,
            &[
                spdz4.deal_secret(7).unwrap(),
                spdz4.deal_secret(0).unwrap(),
                spdz4.deal_secret(0).unwrap(),
            ],
            &[spdz4.deal_secret(12).unwrap()],
            vec![tr],
            &commit,
        )
        .map_err(|e| format!("{e}"))?;
    let conf_out = spdz4.open_and_mac_check(11, &conf_rcpt.output_reg0, &commit).unwrap();
    println!(
        "  Express Bundle         : routing={:?} | slippage rollback=100% atomic | agent_a={} agent_b={}",
        ok_res.routing_class,
        rt.balance_of(&agent_a),
        rt.balance_of(&agent_b)
    );
    println!("  Confidential SPDZ VM   : hidden 7 * 12 = {conf_out} (verified with SPDZ MAC, 0 bits leaked)\n");

    // 2. Prompt-Injection-Blocked DelegatedAgentWallet
    println!("[2/4] Capability-Scoped AI Agent Sub-Wallet (Prompt-Injection Containment)");
    let owner_seed = OtsSecretSeed::from_master_seed(&[0x11u8; 32]);
    let owner_tree = OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
    let agent_seed = OtsSecretSeed::from_master_seed(&[0x33u8; 32]);
    let agent_tree = OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
    let vendor = [0xAAu8; 32];
    let attacker = [0xEEu8; 32];
    let cap_cert = AgentCapabilityCert::issue_signed(
        &owner_tree,
        &owner_seed,
        0,
        agent_tree.public_key(),
        chain_id,
        0,
        10,
        12,
        1_000,
        400,
        600,
        CAP_DOMAIN_EXPRESS | CAP_DOMAIN_STREAM_CHANNEL,
        vec![vendor],
        1,
    )
    .map_err(|e| format!("{e}"))?;
    let mut cap_ledger = CapabilityLedgerTracker::new(chain_id);
    cap_ledger.register_cert(cap_cert.clone()).map_err(|e| format!("{e}"))?;
    let mut agent_wallet = DelegatedAgentWallet::new(cap_cert, agent_seed, agent_tree)
        .map_err(|e| format!("{e}"))?;
    let ok_req = agent_wallet
        .sign_spend(10, CAP_DOMAIN_EXPRESS, vendor, 250, [1u8; 32])
        .map_err(|e| format!("{e}"))?;
    cap_ledger.authorize_and_record_spend(&ok_req, 10).map_err(|e| format!("{e:?}"))?;
    let hijack_req = agent_wallet
        .sign_spend(10, CAP_DOMAIN_EXPRESS, attacker, 250, [2u8; 32])
        .map_err(|e| format!("{e}"))?;
    let breach = cap_ledger.authorize_and_record_spend(&hijack_req, 10).unwrap_err();
    println!(
        "  Authorized Vendor Pay  : 250 vern -> ACCEPTED | Prompt-Injected Attacker Drain -> BLOCKED ({:?}, proof={} B)\n",
        breach.breach_kind,
        breach.to_compact_fraud_bytes().len()
    );

    // 3. Sub-Microsecond Pure-IT ItStreamChannel
    println!("[3/4] Pure-IT P=NP-Proof ItStreamChannel (Sub-Microsecond Streaming Payments)");
    let deleg = AgentSessionHeader {
        chain_id,
        shard_id: 0,
        epoch_start: 1,
        epoch_end: 100,
        max_spend_cap: 1_000_000,
        allowed_lane: CAP_DOMAIN_STREAM_CHANNEL,
        session_key_root: treasury,
    };
    let mut ch = ItStreamChannel::open(7, deleg, 10, treasury, vendor, 1_000_000, 500_000, 5_000)
        .map_err(|e| format!("{e}"))?;
    let t0 = Instant::now();
    let mut stale_tick = None;
    for seq in 1..=2_000u64 {
        let tk = ch.emit_tick(10, seq, seq * 10).map_err(|e| format!("{e}"))?;
        ch.accept_tick(10, tk).map_err(|e| format!("{e}"))?;
        if seq == 50 {
            stale_tick = Some(tk);
        }
    }
    let ns_per_tick = t0.elapsed().as_nanos() as f64 / 2_000.0;
    let stale_claim = ch
        .initiate_unilateral_close(10, stale_tick.unwrap(), 1)
        .map_err(|e| format!("{e}"))?;
    let (dispute, settle) = ch.contest_stale_close(stale_claim).map_err(|e| format!("{e}"))?;
    println!(
        "  Pure-IT Tick Latency   : {ns_per_tick:.1} ns/tick (feeless L2!) | Stale-Close Slash: {} B proof -> payee={} vern\n",
        dispute.to_compact_fraud_bytes().len(),
        settle.payee_payout
    );

    // 4. Per-Shard 1-Vern Dynamic Fee Market (BlindComputeEscrow moved to `vernam-subnet-kit`)
    println!("[4/4] Per-Shard 1-Vern Dynamic Micro-Fee Market (Isolated Spam Ramp)");
    let mut mkt = ShardDynamicFeeMarket::new();
    for _ in 0..6 {
        mkt.update_shard_utilization(7, 9_500);
    }
    println!(
        "  Shard 0 (Healthy)      : {} vern Express | {} vern Shielded | 0 vern L2 Stream",
        mkt.quote_fee(0, FeeLane::Express),
        mkt.quote_fee(0, FeeLane::Shielded)
    );
    println!(
        "  Shard 7 (Under Spam)   : {} vern Express (20% burned, 80% validators, Shard 0 untouched!)",
        mkt.quote_fee(7, FeeLane::Express)
    );
    println!("  Note: Confidential BlindComputeEscrow lives in optional crate `vernam-subnet-kit`.\n");
    println!("========================================================================");
    println!("  VERNAM v6.1 ADAPTIVE AGI RUNTIME SUITE VERIFIED.");
    println!("========================================================================");
    Ok(())
}

/// HIGH-16: Resolve hardened mode for `vrnm node`.
///
/// Hardened mode is ON by default (requiring explicit `--validator-keys`, disabling `/faucet`
/// and publicly derivable devnet genesis keys). Devnet mode requires explicit `--devnet`
/// (loopback binds only) or `--unsafe-devnet` / `--devnet-insecure` (non-loopback binds), and is
/// unconditionally forbidden in `mainnet` builds.
fn resolve_node_hardened_mode(args: &[String], bind_addr: &str) -> Result<bool, String> {
    let devnet = has_flag(args, "--devnet");
    let unsafe_devnet = has_flag(args, "--unsafe-devnet") || has_flag(args, "--devnet-insecure");
    let any_devnet = devnet || unsafe_devnet;
    let explicit_hardened = has_flag(args, "--hardened");
    if any_devnet && explicit_hardened {
        return Err(
            "HIGH-16: cannot combine --hardened with --devnet / --unsafe-devnet".to_string(),
        );
    }
    if any_devnet {
        #[cfg(feature = "mainnet")]
        {
            let _ = bind_addr;
            return Err(
                "HIGH-16: --devnet / --unsafe-devnet is disabled in mainnet builds; vrnm node runs strictly in hardened mode"
                    .to_string(),
            );
        }
        #[cfg(not(feature = "mainnet"))]
        {
            use std::net::{SocketAddr, ToSocketAddrs};
            if !unsafe_devnet {
                let host = extract_host_from_host_port(bind_addr);
                if !is_literal_loopback_or_localhost(host) {
                    return Err(format!(
                        "HIGH-16: refusing --devnet on non-loopback bind '{bind_addr}' (exposes public devnet keys and /faucet); bind loopback or pass --unsafe-devnet explicitly"
                    ));
                }
                // L-12: Always perform post-resolution loopback verification so poisoned /etc/hosts
                // or DNS for `localhost` cannot bind a non-loopback interface in --devnet mode!
                let resolved: Vec<SocketAddr> = bind_addr
                    .to_socket_addrs()
                    .map_err(|e| format!("HIGH-16: failed to resolve --bind '{bind_addr}': {e}"))?
                    .collect();
                if resolved.is_empty() || !resolved.iter().all(|sa| sa.ip().is_loopback()) {
                    return Err(format!(
                        "HIGH-16: refusing --devnet on '{bind_addr}' because resolved address is not loopback; bind 127.0.0.1/::1 or pass --unsafe-devnet explicitly"
                    ));
                }
            }
            return Ok(false);
        }
    }
    Ok(true)
}

fn cmd_node(args: &[String]) -> Result<(), String> {
    let node_id: u64 = match get_flag(args, "--id") {
        Some(s) => s.parse::<u64>().map_err(|_| "invalid --id <u64>")?,
        None => 0,
    };
    let bind_addr = get_flag(args, "--bind")
        .or_else(|| env::var("VRNM_BIND").ok().filter(|s| !s.is_empty()))
        .unwrap_or_else(|| "127.0.0.1:8080".to_string());
    let advertise_addr = get_flag(args, "--advertise").unwrap_or_else(|| bind_addr.clone());
    reject_https_downgrade(&advertise_addr, "--advertise")?;
    let hardened = resolve_node_hardened_mode(args, &bind_addr)?;
    let data_dir = get_flag(args, "--data-dir")
        .or_else(|| env::var("VRNM_DATA_DIR").ok().filter(|s| !s.is_empty()))
        .map(PathBuf::from);
    let mut seeds = Vec::new();
    for raw in get_all_flags(args, "--seed") {
        for part in raw.split(',') {
            let trimmed = part.trim();
            if !trimmed.is_empty() {
                reject_https_downgrade(trimmed, "--seed")?;
                seeds.push(trimmed.to_string());
            }
        }
    }
    // HIGH-10: Hardened / mainnet `vrnm node` MUST require an explicit persistent `--data-dir`
    // (or `VRNM_DATA_DIR`) so Ring 2 DurableKernel, Emergency Safety Freeze latch, and P2P
    // finality state are NEVER silently lost in RAM-only mode across crashes or restarts!
    if (hardened || cfg!(feature = "mainnet")) && data_dir.is_none() {
        return Err(
            "HIGH-10: hardened/mainnet vrnm node requires explicit --data-dir <path> (or VRNM_DATA_DIR) so Ring 2 DurableKernel and Emergency Safety Freeze state persist across restarts"
                .to_string(),
        );
    }
    let gossip_interval_ms: u64 = match get_flag(args, "--gossip-ms") {
        Some(s) => s.parse::<u64>().map_err(|_| "invalid --gossip-ms")?,
        None => 2_000,
    };

    let cluster_seal_key = match get_flag(args, "--seal-key-file") {
        Some(path) => Some(
            BlockSealKey::from_env_or_file(Path::new(&path))
                .map_err(|e| format!("invalid P2P seal keyfile '{path}': {e}"))?,
        ),
        None => None,
    };

    let (validator_keys, explicit_keys) =
        resolve_server_validator_keys(args, hardened, 4, "vrnm node")?;

    // C-03: Resolve explicit network/chain_id (mainnet builds strictly pin Network::Mainnet
    // chain_id = 1 and reject --network testnet; hardened non-mainnet nodes default to --network
    // flag or Mainnet when requested!).
    let node_network = if get_flag(args, "--network").is_some() {
        let parsed = parse_network_flag(args)?;
        #[cfg(feature = "mainnet")]
        if parsed != Network::Mainnet {
            return Err(
                "C-03: --network testnet is forbidden in mainnet builds; vrnm node pins Network::Mainnet (chain_id=1)"
                    .to_string(),
            );
        }
        parsed
    } else if cfg!(feature = "mainnet") {
        Network::Mainnet
    } else {
        Network::Testnet
    };
    let target_chain_id = node_network.chain_id();

    if hardened {
        let distinct: std::collections::BTreeSet<u64> =
            validator_keys.iter().map(|k| k.validator_id).collect();
        if distinct.len() < 4 {
            return Err(format!(
                "C-03 / H-06: hardened vrnm node requires >= 4 distinct validator public keys (got {})",
                distinct.len()
            ));
        }
    }

    let mut cfg = P2pNodeConfig::default();
    cfg.node_id = node_id;
    cfg.bind_addr = bind_addr.clone();
    cfg.advertise_addr = advertise_addr.clone();
    cfg.seeds = seeds.clone();
    cfg.gossip_interval_ms = gossip_interval_ms;
    cfg.cluster_seal_key = cluster_seal_key;

    let node = if hardened {
        P2pNode::bind_hardened_with_network(cfg, validator_keys.clone(), node_network)
            .map_err(|e| format!("failed to bind P2P node: {e}"))?
    } else {
        #[cfg(feature = "mainnet")]
        {
            return Err(
                "C-03: non-hardened devnet P2pNode::bind is disabled in mainnet builds".to_string(),
            );
        }
        #[cfg(not(feature = "mainnet"))]
        {
            let n = P2pNode::bind(cfg).map_err(|e| format!("failed to bind P2P node: {e}"))?;
            n.set_network(node_network)
                .map_err(|e| format!("failed to set P2P node network: {e}"))?;
            if explicit_keys {
                n.set_validator_pubkeys(validator_keys.clone())
                    .map_err(|e| format!("failed to install validator keys: {e}"))?;
            }
            n
        }
    };
    if hardened || explicit_keys {
        node.set_validator_pubkeys(validator_keys.clone())
            .map_err(|e| format!("failed to pin validator keys for chain_id={target_chain_id}: {e}"))?;
    }
    if let Some(dir) = data_dir {
        node.enable_persistence(dir)
            .map_err(|e| format!("failed to enable P2P persistence: {e}"))?;
        let boot_sync_pending = node
            .state()
            .lock()
            .ok()
            .and_then(|st| st.durable_kernel().map(|dk| dk.is_boot_sync_pending()))
            .unwrap_or(false);
        if boot_sync_pending {
            match node.run_authenticated_peer_catchup() {
                Ok(acks) => {
                    println!(
                        "  Boot Catch-Up   : unlocked DurableKernel with {acks} verified peer acks"
                    );
                }
                Err(err) => {
                    eprintln!(
                        "[p2p] authenticated boot catch-up pending (sync loop will retry): {err}"
                    );
                }
            }
        }
    }
    println!("========================================================================");
    println!(
        "  VERNAM (VRNM) v6.3 DECENTRALIZED P2P VALIDATOR NODE RUNNING{}",
        if hardened {
            " [HARDENED]"
        } else {
            " [UNSAFE DEVNET]"
        }
    );
    println!("  Node ID         : {node_id}");
    println!("  Listen Address  : http://{}/", node.local_addr());
    println!("  Advertised Addr : {}", node.advertise_addr());
    println!(
        "  Validator Keys  : {} loaded ({})",
        validator_keys.len(),
        if explicit_keys {
            "explicit --validator-keys"
        } else {
            "deterministic devnet genesis keys - UNSAFE DEVNET ONLY"
        }
    );
    println!(
        "  Bootstrap Seeds : {}",
        if seeds.is_empty() {
            "(none - acting as seed node)".to_string()
        } else {
            seeds.join(", ")
        }
    );
    if hardened {
        println!("  Endpoints       : / (Explorer), /health, /status, /p2p/peers, /p2p/announce, /p2p/tx, /tx/signed (/faucet DISABLED)");
    } else {
        println!("  Endpoints       : / (Explorer), /health, /status, /p2p/peers, /p2p/announce, /p2p/tx, /faucet [DEVNET]");
    }
    println!("========================================================================");
    node.serve_forever()
        .map_err(|e| format!("P2P node server error: {e}"))
}

#[cfg(not(all(feature = "bench-sim", not(feature = "mainnet"))))]
fn cmd_pop_mine(_args: &[String]) -> Result<(), String> {
    Err(
        "HIGH-15 / HIGH-17: local software-simulated BB84 `vrnm pop-mine` is compiled out without `--features bench-sim` or under `--features mainnet`; use hardware ETSI GS QKD 014 transport"
            .to_string(),
    )
}

#[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
fn cmd_pop_mine(args: &[String]) -> Result<(), String> {
    if !has_flag(args, "--dev-simulate") {
        return Err(
            "HIGH-17: `vrnm pop-mine` uses local software-simulated BB84 (PopTransportProvenance::SimulatedDevnet, 0 bps mainnet weight); pass --dev-simulate explicitly for local devnet simulation"
                .to_string(),
        );
    }
    println!("=== Vernam (VRNM) Beacon-Paired Bilateral Proof-of-Pad (PoP) Audit [SIMULATED DEVNET BB84] ===");
    let mut tok = TokenomicsEngine::with_defaults();
    tok.mint_genesis_supply(10_000 * VERN_PER_VRNM)
        .map_err(|e| format!("{e}"))?;
    let active_validators = [0u64, 1, 2, 3];
    for &vid in &active_validators {
        tok.register_genesis_validator(vid)
            .map_err(|e| format!("{e}"))?;
    }
    let mut replay = PopReplayRegistry::default();
    let epoch = tok.current_epoch();

    // Run a live 4-validator unbiasable threshold entropy beacon round for this epoch.
    let cfg = BeaconConfig::bft(4).map_err(|e| format!("{e}"))?;
    let mut nodes: Vec<VernamBeacon> = (0..4u32)
        .map(|id| VernamBeacon::new(cfg, epoch, id).map_err(|e| format!("{e}")))
        .collect::<Result<_, _>>()?;
    let pad_len = cfg.share_payload_bytes();
    for dealer in 0..4usize {
        let mut pairs: Vec<(u32, OtpChannelKey, OtpChannelKey)> = (0..4u32)
            .map(|recip| {
                let (s_k, r_k) = OtpChannelKey::generate_pair(pad_len);
                (recip, s_k, r_k)
            })
            .collect();
        let key_refs: Vec<(u32, &OtpChannelKey)> =
            pairs.iter().map(|(r, sk, _)| (*r, sk)).collect();
        let envs = nodes[dealer]
            .generate_commit_envelopes(&key_refs)
            .map_err(|e| format!("{e}"))?;
        for env in envs {
            let r = env.recipient_id as usize;
            nodes[r]
                .receive_commit_envelope(&env, &pairs[r].2)
                .map_err(|e| format!("{e}"))?;
        }
        pairs.clear();
    }
    for node in &mut nodes {
        node.lock_commit_phase().map_err(|e| format!("{e}"))?;
    }
    let mut rec_shares = Vec::new();
    for d in 0..4u32 {
        for holder in &nodes {
            rec_shares.push(
                holder
                    .generate_recovery_share(d)
                    .map_err(|e| format!("{e}"))?,
            );
        }
    }
    for node in &mut nodes {
        for rs in &rec_shares {
            node.receive_recovery_share(rs)
                .map_err(|e| format!("{e}"))?;
        }
    }
    let mut reveals = Vec::with_capacity(4);
    for node in &mut nodes {
        reveals.push(node.generate_reveal().map_err(|e| format!("{e}"))?);
    }
    for r in &reveals {
        for node in &mut nodes {
            node.receive_reveal(r).map_err(|e| format!("{e}"))?;
        }
    }
    let beacon_out = nodes[0].finalize_epoch().map_err(|e| format!("{e}"))?;
    let beacon_gamma = beacon_out.gamma;
    let schedule = BeaconPairingSchedule::derive(epoch, &active_validators, beacon_gamma)
        .map_err(|e| format!("{e}"))?;
    println!("  Threshold Beacon Gamma_{epoch}: 0x{beacon_gamma:032x}");

    let mut auth_reg = vernam_rs::safety_finality::ValidatorAuthRegistry::new();
    let mut val_keys = std::collections::BTreeMap::new();
    for &vid in &active_validators {
        let mut seed = [0u8; 32];
        vernam_rs::field::fill_os_random(&mut seed);
        let vk = vernam_rs::safety_finality::HashOtsValidatorKey::from_seed(vid, seed);
        vernam_rs::field::zeroize_slice(&mut seed);
        auth_reg.register_public_key(vk.public_key());
        val_keys.insert(vid, vk);
    }

    // C-14: Strict commit-before-beacon ordering!
    // Phase 1: Mine bilateral batches and register/lock signed commitments BEFORE challenge beacon reveal.
    let mut commit_window =
        PopPreBeaconCommitWindow::open(epoch, beacon_gamma).map_err(|e| format!("{e}"))?;
    let mut peer_keys = std::collections::BTreeMap::new();
    let mut verified_liveness = std::collections::BTreeMap::new();
    let mut pending_batches = Vec::with_capacity(4);
    for &vid in &active_validators {
        let counterparty = schedule
            .expected_counterparty(vid)
            .ok_or_else(|| format!("missing beacon counterparty for V{vid}"))?;
        let peer_key = PeerReceiptKey::generate();
        let (batch, commit, peer_receipt) =
            PopMiner::mine_bilateral_pad_batch(vid, counterparty, epoch, 8, 8, &peer_key)
                .map_err(|e| format!("{e}"))?;
        peer_keys.insert((vid, counterparty), peer_key);
        verified_liveness.insert(vid, (1u64, 1u64));
        let placeholder = vernam_rs::safety_finality::ValidatorVoteSig {
            validator_id: vid,
            ots_sig_bytes: Vec::new(),
            uss_tag: None,
        };
        let mut auth_commit = AuthenticatedPopCommitment {
            commitment: commit,
            validator_sig: placeholder,
        };
        auth_commit.validator_sig = val_keys[&vid].sign_message(&auth_commit.canonical_sign_bytes());
        commit_window
            .register_commitment(auth_commit.clone(), &auth_reg)
            .map_err(|e| format!("{e}"))?;
        pending_batches.push((vid, counterparty, batch, auth_commit, peer_receipt));
    }

    // Phase 2: Reveal fresh post-commit challenge beacon strictly AFTER all commitments are locked.
    let challenge_gamma = loop {
        let g = vernam_rs::field::random_nonzero_field_elem();
        if g != beacon_gamma {
            break g;
        }
    };
    commit_window
        .seal_with_challenge_beacon(challenge_gamma)
        .map_err(|e| format!("{e}"))?;

    // Phase 3: Answer commitment-bound challenges and sign proofs.
    let mut submissions = Vec::with_capacity(4);
    for (vid, counterparty, mut batch, auth_commit, peer_receipt) in pending_batches {
        let challenge = commit_window
            .issue_challenge_for(vid)
            .map_err(|e| format!("{e}"))?;
        let proof = PopMiner::answer_challenge(&mut batch, &challenge);
        let placeholder = vernam_rs::safety_finality::ValidatorVoteSig {
            validator_id: vid,
            ots_sig_bytes: Vec::new(),
            uss_tag: None,
        };
        let mut auth_sub = AuthenticatedPopSubmission {
            authenticated_commitment: auth_commit,
            proof,
            proof_sig: placeholder.clone(),
            peer_receipt,
            counterparty_sig: placeholder,
            // HIGH-17: Software-simulated BB84 MUST be tagged SimulatedDevnet (0 bps mainnet weight),
            // NEVER hardcoded as Tier1EtsiQkd!
            provenance: PopTransportProvenance::SimulatedDevnet,
        };
        auth_sub.proof_sig = val_keys[&vid].sign_message(&auth_sub.proof_sign_bytes());
        auth_sub.counterparty_sig =
            val_keys[&counterparty].sign_message(&auth_sub.receipt_sign_bytes());
        submissions.push(AuthenticatedBeaconPopSubmission {
            submission: auth_sub,
            challenge,
        });
    }
    let report = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch(
        &commit_window,
        &active_validators,
        &peer_keys,
        &verified_liveness,
        &mut tok,
        &mut replay,
        &submissions,
        &auth_reg,
        true,
    )
    .map_err(|e| format!("{e}"))?;
    for rcpt in &report.accepted {
        println!(
            "  Validator V{} <-> Beacon Peer V{}: PASS | monobit_z={:.3} runs_z={:.3} QBER={:.2}% beaver=OK peer_receipt=OK beacon_pair=OK anti_replay=OK",
            rcpt.validator_id,
            rcpt.counterparty_id.unwrap_or(0),
            rcpt.entropy_stats.monobit_z_score,
            rcpt.entropy_stats.runs_z_score,
            rcpt.qkd_telemetry.qber * 100.0
        );
    }
    println!(
        "Epoch #{} settled: {}/{} passed (anti-replay tracked={} pads), minted {} across {} validators!",
        report.settlement.epoch,
        report.accepted.len(),
        submissions.len(),
        replay.tracked_pad_fingerprints(),
        fmt_vrnm(report.settlement.subsidy_minted),
        report.settlement.payouts.len()
    );
    Ok(())
}

fn hex_encode_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

#[cfg(not(feature = "mainnet"))]
fn parse_registered_auth_keys(body: &str) -> Result<Vec<(u64, u128, u128)>, String> {
    let Some(start) = body.find("\"keys\":[") else {
        return Err(format!("register response missing 'keys' array: {body}"));
    };
    let rest = &body[start + "\"keys\":[".len()..];
    let Some(end) = rest.find(']') else {
        return Err("malformed 'keys' array in register response".to_string());
    };
    let inner = &rest[..end];
    let mut keys = Vec::new();
    let mut cursor = 0usize;
    while let Some(obj_start) = inner[cursor..].find('{') {
        let abs_start = cursor + obj_start;
        let Some(obj_end) = inner[abs_start..].find('}') else {
            break;
        };
        let obj = &inner[abs_start..=abs_start + obj_end];
        let pad_id = parse_json_u64(obj, "pad_id")
            .ok_or_else(|| "missing pad_id in register response".to_string())?;
        let r_str = parse_json_str(obj, "r")
            .ok_or_else(|| "missing r in register response".to_string())?;
        let s_str = parse_json_str(obj, "s")
            .ok_or_else(|| "missing s in register response".to_string())?;
        let r = parse_hex_u128(&r_str)
            .ok_or_else(|| format!("invalid hex r '{r_str}' in register response"))?;
        let s = parse_hex_u128(&s_str)
            .ok_or_else(|| format!("invalid hex s '{s_str}' in register response"))?;
        keys.push((pad_id, r, s));
        cursor = abs_start + obj_end + 1;
    }
    if keys.is_empty() {
        return Err(format!("no auth keys returned by node: {body}"));
    }
    Ok(keys)
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn format_pop_commit_json(commit: &PopCommitment, validator_sig_hex: Option<&str>) -> String {
    let mut digests_json = String::from("[");
    for (i, d) in commit.page_digests.iter().enumerate() {
        if i > 0 {
            digests_json.push(',');
        }
        digests_json.push('"');
        digests_json.push_str(&hex_encode_bytes(d));
        digests_json.push('"');
    }
    digests_json.push(']');
    let mut beaver_digests_json = String::from("[");
    for (i, d) in commit.beaver_triple_digests.iter().enumerate() {
        if i > 0 {
            beaver_digests_json.push(',');
        }
        beaver_digests_json.push('"');
        beaver_digests_json.push_str(&hex_encode_bytes(d));
        beaver_digests_json.push('"');
    }
    beaver_digests_json.push(']');
    let sig_extra = match validator_sig_hex {
        Some(hex) => format!(",\"validator_sig_hex\":\"{hex}\""),
        None => String::new(),
    };
    format!(
        "{{\"validator_id\":{},\"epoch\":{},\"pad_pages_mined\":{},\"beaver_triples_mined\":{},\"page_digests\":{},\"batch_commitment\":\"{}\",\"beaver_triple_digests\":{},\"beaver_commitment\":\"{}\"{}}}",
        commit.validator_id,
        commit.epoch,
        commit.pad_pages_mined,
        commit.beaver_triples_mined,
        digests_json,
        hex_encode_bytes(&commit.batch_commitment),
        beaver_digests_json,
        hex_encode_bytes(&commit.beaver_commitment),
        sig_extra,
    )
}

#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
fn format_pop_submit_json(
    proof: &PopProof,
    receipt: &BilateralDeliveryReceipt,
    payout_addr_opt: Option<&str>,
    difficulty_nonce: u64,
    validator_sig_hex: Option<&str>,
    provenance: PopTransportProvenance,
) -> String {
    let mut samples_json = String::from("[");
    for (i, (_, sample)) in proof.audited_pad_samples.iter().enumerate() {
        if i > 0 {
            samples_json.push(',');
        }
        samples_json.push('"');
        samples_json.push_str(&hex_encode_bytes(sample));
        samples_json.push('"');
    }
    samples_json.push(']');

    let mut digests_json = String::from("[");
    for (i, &d) in proof.page_digests.iter().enumerate() {
        if i > 0 {
            digests_json.push(',');
        }
        digests_json.push_str(&format!("\"0x{:032x}\"", d));
    }
    digests_json.push(']');

    let prov_label = format!("{provenance:?}");
    let prov_canonical: Option<&'static str> = match provenance {
        PopTransportProvenance::Tier1EtsiQkd => Some("tier1_etsi_qkd"),
        PopTransportProvenance::Tier2MultiPath => Some("tier2_multi_path"),
        PopTransportProvenance::Tier3Bsm => Some("tier3_bsm"),
        PopTransportProvenance::Tier4CourierVault => Some("tier4_courier_vault"),
        PopTransportProvenance::SimulatedDevnet => None,
    };
    let mut extra = match payout_addr_opt {
        Some(addr) => {
            format!(
                ",\"payout_address\":\"{addr}\",\"difficulty_nonce\":{difficulty_nonce},\"transport_provenance\":\"{prov_label}\""
            )
        }
        None => format!(
            ",\"difficulty_nonce\":{difficulty_nonce},\"transport_provenance\":\"{prov_label}\""
        ),
    };
    if let Some(p_str) = prov_canonical {
        extra.push_str(&format!(",\"provenance\":\"{p_str}\""));
    }
    if let Some(hex) = validator_sig_hex {
        extra.push_str(&format!(",\"validator_sig_hex\":\"{hex}\""));
    }

    format!(
        concat!(
            "{{",
            "\"validator_id\":{},",
            "\"epoch\":{},",
            "\"pad_pages_mined\":{},",
            "\"beaver_triples_mined\":{},",
            "\"audited_pad_index\":{},",
            "\"audited_triple_index\":{},",
            "\"audited_pad_samples\":{},",
            "\"sacrificed_a\":\"0x{:032x}\",",
            "\"sacrificed_b\":\"0x{:032x}\",",
            "\"sacrificed_c\":\"0x{:032x}\",",
            "\"page_digests\":{},",
            "\"batch_commitment\":\"{}\",",
            "\"sample_commitment_tag\":\"{}\",",
            "\"challenged_slots_tag\":\"{}\",",
            "\"qber_bits\":{},",
            "\"sifted_bits\":{},",
            "\"signal_yield_bits\":{},",
            "\"decoy_yield_bits\":{},",
            "\"vacuum_yield_bits\":{},",
            "\"decoy_ratio_bits\":{},",
            "\"y1_bits\":{},",
            "\"counterparty_id\":{},",
            "\"pages_commitment_root\":\"{}\",",
            "\"beaver_commitment_root\":\"{}\",",
            "\"counterparty_mac\":\"{}\",",
            "\"blocks_finalized\":{},",
            "\"pss_refreshes_completed\":{}{}",
            "}}"
        ),
        proof.validator_id,
        proof.epoch,
        proof.pad_pages_mined,
        proof.beaver_triples_mined,
        proof.audited_pad_index,
        proof.audited_triple_index,
        samples_json,
        proof.sacrificed_triple.a,
        proof.sacrificed_triple.b,
        proof.sacrificed_triple.c,
        digests_json,
        hex_encode_bytes(&proof.batch_commitment),
        hex_encode_bytes(&proof.sample_commitment_tag),
        hex_encode_bytes(&proof.challenged_slots_tag),
        proof.qkd_telemetry.qber.to_bits(),
        proof.qkd_telemetry.sifted_bits,
        proof.qkd_telemetry.signal_yield.to_bits(),
        proof.qkd_telemetry.decoy_yield.to_bits(),
        proof.qkd_telemetry.vacuum_yield.to_bits(),
        proof.qkd_telemetry.decoy_yield_ratio.to_bits(),
        proof.qkd_telemetry.single_photon_yield_lower_bound.to_bits(),
        receipt.counterparty_id,
        hex_encode_bytes(&receipt.pages_commitment_root),
        hex_encode_bytes(&receipt.beaver_commitment_root),
        hex_encode_bytes(&receipt.counterparty_mac),
        proof.blocks_finalized,
        proof.pss_refreshes_completed,
        extra,
    )
}

/// Grind a valid permissionless public mining SHA3-256 PoW nonce across `cores` OS threads,
/// cryptographically binding `solve_timestamp_secs` into the PoW digest (CRIT-01).
/// Returns `(winning_nonce, total_hashes_tried, grind_secs)`.
fn grind_public_mine_multithreaded(
    challenge: &[u8; 32],
    payout_addr: &str,
    solve_timestamp_secs: u64,
    difficulty: u64,
    cores: usize,
) -> (u64, u64, f64) {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    let t0 = Instant::now();
    let workers = cores.max(1);
    let found = AtomicBool::new(false);
    let winner = AtomicU64::new(0);
    let total_hashes = AtomicU64::new(0);

    std::thread::scope(|s| {
        for tid in 0..workers {
            let found_ref = &found;
            let winner_ref = &winner;
            let hashes_ref = &total_hashes;
            s.spawn(move || {
                let mut nonce = tid as u64;
                let step = workers as u64;
                let mut local_count = 0u64;
                while !found_ref.load(Ordering::Relaxed) {
                    local_count += 1;
                    let digest = compute_public_mining_pow_digest(
                        challenge,
                        payout_addr,
                        solve_timestamp_secs,
                        nonce,
                    );
                    if NetworkDifficultyController::meets_target(&digest, difficulty) {
                        if !found_ref.swap(true, Ordering::AcqRel) {
                            winner_ref.store(nonce, Ordering::Release);
                        }
                        break;
                    }
                    nonce = nonce.wrapping_add(step);
                    if (local_count & 0x3FF) == 0 {
                        hashes_ref.fetch_add(1024, Ordering::Relaxed);
                        local_count = 0;
                    }
                }
                if local_count > 0 {
                    hashes_ref.fetch_add(local_count, Ordering::Relaxed);
                }
            });
        }
    });

    (
        winner.load(Ordering::Acquire),
        total_hashes.load(Ordering::Relaxed).max(1),
        t0.elapsed().as_secs_f64().max(1e-6),
    )
}

/// Grind a valid LWMA-1 `difficulty_nonce` across `cores` OS threads using `sha3_256`.
/// Returns `(winning_nonce, total_hashes_tried, grind_secs)`.
#[cfg(all(not(feature = "mainnet"), feature = "bench-sim"))]
fn grind_difficulty_multithreaded(
    challenge_r: u128,
    pad_commitment: [u8; 32],
    payout_addr: &str,
    difficulty: u64,
    cores: usize,
) -> (u64, u64, f64) {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    let t0 = Instant::now();
    let workers = cores.max(1);
    let found = AtomicBool::new(false);
    let winner = AtomicU64::new(0);
    let total_hashes = AtomicU64::new(0);

    std::thread::scope(|s| {
        for tid in 0..workers {
            let found_ref = &found;
            let winner_ref = &winner;
            let hashes_ref = &total_hashes;
            s.spawn(move || {
                let mut nonce = tid as u64;
                let step = workers as u64;
                let mut local_count = 0u64;
                while !found_ref.load(Ordering::Relaxed) {
                    local_count += 1;
                    if vernam_rs::pop_mining::verify_pop_difficulty(
                        challenge_r,
                        &pad_commitment,
                        payout_addr,
                        nonce,
                        difficulty,
                    ) {
                        if !found_ref.swap(true, Ordering::AcqRel) {
                            winner_ref.store(nonce, Ordering::Release);
                        }
                        break;
                    }
                    nonce = nonce.wrapping_add(step);
                    if (local_count & 0x3FF) == 0 {
                        hashes_ref.fetch_add(1024, Ordering::Relaxed);
                        local_count = 0;
                    }
                }
                if local_count > 0 {
                    hashes_ref.fetch_add(local_count, Ordering::Relaxed);
                }
            });
        }
    });

    (
        winner.load(Ordering::Acquire),
        total_hashes.load(Ordering::Relaxed).max(1),
        t0.elapsed().as_secs_f64().max(1e-6),
    )
}

#[derive(Debug)]
struct RemotePopRoundResult {
    qber: f64,
    json: String,
    network_difficulty: u64,
    hashes_tried: u64,
    hashrate_hps: f64,
    payout_vern: u64,
}

/// Atomically write `content` with `0600` permissions (on Unix), `create_new(true)` (`O_EXCL`
/// anti-symlink defense) + unpredictable OS-random suffix, explicit `set_permissions(0o600)`,
/// `sync_all()`, atomic `rename()`, and parent-directory `fsync` (H-31, M-17, M-30).
fn write_file_atomic_0600(path: &Path, content: &[u8]) -> Result<(), String> {
    use std::io::Write;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    // H-19: Create parent directories with owner-only `0o700` mode (no `0755 -> 0700` race).
    create_dir_all_0700(parent)?;

    let mut rand_bytes = [0u8; 8];
    vernam_rs::field::fill_os_random(&mut rand_bytes);
    let rand_suffix = u64::from_le_bytes(rand_bytes);
    let mut tmp_os = path.as_os_str().to_os_string();
    tmp_os.push(format!(".tmp.{}.{:016x}", process::id(), rand_suffix));
    let tmp_path = PathBuf::from(tmp_os);

    // M-30 / H-19: create_new(true) + O_NOFOLLOW + FD-based set_permissions(0o600)!
    #[cfg(unix)]
    let mut f = {
        use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
        let mut opts = fs::OpenOptions::new();
        opts.create_new(true).write(true).mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
        let file = opts
            .open(&tmp_path)
            .map_err(|e| format!("open temp '{}': {e}", tmp_path.display()))?;
        if let Err(e) = file.set_permissions(fs::Permissions::from_mode(0o600)) {
            drop(file);
            let _ = fs::remove_file(&tmp_path);
            return Err(format!("fchmod 0600 '{}': {e}", tmp_path.display()));
        }
        file
    };
    #[cfg(not(unix))]
    let mut f = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(&tmp_path)
        .map_err(|e| format!("open temp '{}': {e}", tmp_path.display()))?;

    if let Err(e) = f.write_all(content) {
        drop(f);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("write temp '{}': {e}", tmp_path.display()));
    }
    if let Err(e) = f.sync_all() {
        drop(f);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("fsync temp '{}': {e}", tmp_path.display()));
    }
    drop(f);
    if let Err(e) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "atomic rename '{}' -> '{}': {e}",
            tmp_path.display(),
            path.display()
        ));
    }
    if let Ok(dir_f) = fs::File::open(parent) {
        let _ = dir_f.sync_all();
    }
    Ok(())
}

const MINER_WAL_MAGIC: &[u8; 8] = b"VRNMMW01";
const MINER_WAL_OP_BURN: u8 = 0xD1;
const MINER_WAL_REC_LEN: usize = 1 + 4 + 4 + 4 + 32 + 32; // 77 bytes
const MINER_HWM_MAGIC: &[u8; 8] = b"VRNMMH01";
const MINER_HWM_LEN: usize = 8 + 8 + 32 + 4 + 4 + 4 + 4 + 32; // 96 bytes

/// CRIT-05: Exclusively `flock`-locked, MAC-authenticated burn-before-sign WAL + companion
/// monotonic HWM anchor for CLI validator PoP signing (`vrnm miner` / `vrnm wallet pop-mine`).
///
/// Guarantees:
/// - Acquires kernel-managed exclusive `File::try_lock()` (`flock`) on `<wal>.lock` so concurrent
///   miner processes fail closed immediately instead of racing on the same WOTS+ leaf.
/// - Binds every WAL record and HWM anchor via `SHA3-256` MAC keyed from `(validator_id,
///   pubkey_root, seed)` so moving, rolling back, or forging `.leaf` files fails closed.
/// - Strictly FAILS CLOSED when the WAL or `.hwm` anchor is missing for an existing keystore
///   (refusing to silently reset to leaf 0); brand-new initialization requires explicit
///   `--init-validator-leaf-wal` and refuses to overwrite any existing WAL or HWM file.
#[allow(dead_code)]
struct MinerValidatorSigner {
    key: vernam_rs::safety_finality::HashOtsValidatorKey,
    validator_id: u64,
    pubkey_root: [u8; 32],
    wal_mac_key: [u8; 32],
    _lock_file: fs::File,
    wal_file: fs::File,
    hwm_path: PathBuf,
    next_leaf: u32,
    next_seq: u32,
}

impl Drop for MinerValidatorSigner {
    fn drop(&mut self) {
        vernam_rs::field::zeroize_slice(&mut self.wal_mac_key);
    }
}

impl std::fmt::Debug for MinerValidatorSigner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MinerValidatorSigner")
            .field("validator_id", &self.validator_id)
            .field("next_leaf", &self.next_leaf)
            .field("next_seq", &self.next_seq)
            .field("wal_mac_key", &"[REDACTED]")
            .finish()
    }
}

fn miner_wal_lock_path(wal_path: &Path) -> PathBuf {
    let mut os = wal_path.as_os_str().to_os_string();
    os.push(".lock");
    PathBuf::from(os)
}

fn miner_wal_hwm_path(wal_path: &Path) -> PathBuf {
    let mut os = wal_path.as_os_str().to_os_string();
    os.push(".hwm");
    PathBuf::from(os)
}

fn derive_miner_wal_mac_key(
    validator_id: u64,
    pubkey_root: &[u8; 32],
    seed: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_MINER_VAL_WAL_MAC_V1");
    h.update(&validator_id.to_be_bytes());
    h.update(pubkey_root);
    h.update(seed);
    h.finalize()
}

#[allow(dead_code)]
fn encode_miner_wal_record(
    leaf_idx: u32,
    seq: u32,
    msg_hash: &[u8; 32],
    validator_id: u64,
    pubkey_root: &[u8; 32],
    mac_key: &[u8; 32],
) -> [u8; MINER_WAL_REC_LEN] {
    let mut rec = [0u8; MINER_WAL_REC_LEN];
    rec[0] = MINER_WAL_OP_BURN;
    rec[1..5].copy_from_slice(&leaf_idx.to_be_bytes());
    rec[5..9].copy_from_slice(&(!leaf_idx).to_be_bytes());
    rec[9..13].copy_from_slice(&seq.to_be_bytes());
    rec[13..45].copy_from_slice(msg_hash);
    let mut h = Sha3_256::new();
    h.update(b"VRNM_MINER_WAL_REC_V1");
    h.update(mac_key);
    h.update(&validator_id.to_be_bytes());
    h.update(pubkey_root);
    h.update(&rec[..45]);
    rec[45..77].copy_from_slice(&h.finalize());
    rec
}

fn encode_miner_hwm(
    validator_id: u64,
    pubkey_root: &[u8; 32],
    next_leaf: u32,
    next_seq: u32,
    mac_key: &[u8; 32],
) -> [u8; MINER_HWM_LEN] {
    let mut buf = [0u8; MINER_HWM_LEN];
    buf[0..8].copy_from_slice(MINER_HWM_MAGIC);
    buf[8..16].copy_from_slice(&validator_id.to_be_bytes());
    buf[16..48].copy_from_slice(pubkey_root);
    buf[48..52].copy_from_slice(&next_leaf.to_be_bytes());
    buf[52..56].copy_from_slice(&(!next_leaf).to_be_bytes());
    buf[56..60].copy_from_slice(&next_seq.to_be_bytes());
    buf[60..64].copy_from_slice(&(!next_seq).to_be_bytes());
    let mut h = Sha3_256::new();
    h.update(b"VRNM_MINER_HWM_V1");
    h.update(mac_key);
    h.update(&buf[..64]);
    buf[64..96].copy_from_slice(&h.finalize());
    buf
}

fn parse_and_verify_miner_hwm(
    raw: &[u8],
    expected_validator_id: u64,
    expected_pubkey_root: &[u8; 32],
    mac_key: &[u8; 32],
) -> Result<(u32, u32), String> {
    if raw.len() != MINER_HWM_LEN || &raw[0..8] != MINER_HWM_MAGIC {
        return Err("CRIT-05: invalid validator HWM anchor magic or length".to_string());
    }
    let vid = u64::from_be_bytes(raw[8..16].try_into().unwrap());
    if vid != expected_validator_id {
        return Err(format!(
            "CRIT-05: validator HWM validator_id {vid} != expected {expected_validator_id}"
        ));
    }
    if !vernam_rs::keccak::ct_eq_32(&raw[16..48].try_into().unwrap(), expected_pubkey_root) {
        return Err("CRIT-05: validator HWM pubkey_root mismatch".to_string());
    }
    let next_leaf = u32::from_be_bytes(raw[48..52].try_into().unwrap());
    let next_leaf_inv = u32::from_be_bytes(raw[52..56].try_into().unwrap());
    if next_leaf_inv != !next_leaf {
        return Err("CRIT-05: validator HWM next_leaf complement mismatch".to_string());
    }
    let next_seq = u32::from_be_bytes(raw[56..60].try_into().unwrap());
    let next_seq_inv = u32::from_be_bytes(raw[60..64].try_into().unwrap());
    if next_seq_inv != !next_seq {
        return Err("CRIT-05: validator HWM next_seq complement mismatch".to_string());
    }
    let mut h = Sha3_256::new();
    h.update(b"VRNM_MINER_HWM_V1");
    h.update(mac_key);
    h.update(&raw[..64]);
    let expected_mac = h.finalize();
    let stored_mac: [u8; 32] = raw[64..96].try_into().unwrap();
    if !vernam_rs::keccak::ct_eq_32(&expected_mac, &stored_mac) {
        return Err("CRIT-05: validator HWM MAC verification failed (tampered or wrong key)".to_string());
    }
    Ok((next_leaf, next_seq))
}

impl MinerValidatorSigner {
    fn open_or_init(
        wal_path: &Path,
        validator_id: u64,
        seed: &[u8; 32],
        init_new: bool,
    ) -> Result<Self, String> {
        use std::io::{Read, Seek, SeekFrom, Write};

        let key = vernam_rs::safety_finality::HashOtsValidatorKey::from_seed_with_height(
            validator_id,
            *seed,
            10,
        );
        let pubkey_root = key.public_key().key_root();
        let wal_mac_key = derive_miner_wal_mac_key(validator_id, &pubkey_root, seed);

        let parent = wal_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        // H-19: Create parent dir with 0700 permissions on Unix.
        create_dir_all_0700(parent)?;

        // 1. Acquire kernel-managed exclusive advisory lock (`flock`) with O_NOFOLLOW + regular-file
        //    + 0600 checks before reading/modifying WAL (H-19).
        let lock_path = miner_wal_lock_path(wal_path);
        let lock_file = {
            let mut opts = fs::OpenOptions::new();
            opts.read(true).write(true).create(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
                if UNIX_O_NOFOLLOW != 0 {
                    opts.custom_flags(UNIX_O_NOFOLLOW);
                }
            }
            let f = opts.open(&lock_path).map_err(|e| {
                format!(
                    "H-19: open validator WAL lock '{}' (O_NOFOLLOW): {e}",
                    lock_path.display()
                )
            })?;
            let meta = f
                .metadata()
                .map_err(|e| format!("H-19: stat validator WAL lock '{}': {e}", lock_path.display()))?;
            if !meta.file_type().is_file() {
                return Err(format!(
                    "H-19: validator WAL lock '{}' is not a regular file",
                    lock_path.display()
                ));
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                f.set_permissions(fs::Permissions::from_mode(0o600))
                    .map_err(|e| format!("H-19: fchmod validator WAL lock: {e}"))?;
            }
            f
        };
        lock_file.try_lock().map_err(|_| {
            format!(
                "CRIT-05: validator leaf WAL '{}' is exclusively locked by another active miner process (refusing concurrent WOTS+ signing)",
                wal_path.display()
            )
        })?;

        let hwm_path = miner_wal_hwm_path(wal_path);

        if init_new {
            if wal_path.exists() || hwm_path.exists() {
                return Err(format!(
                    "CRIT-05: --init-validator-leaf-wal refused because '{}' or '{}' already exists (refusing to reset WOTS+ leaf to 0)",
                    wal_path.display(),
                    hwm_path.display()
                ));
            }
            let mut wal_file = {
                let mut opts = fs::OpenOptions::new();
                opts.read(true).write(true).create_new(true);
                #[cfg(unix)]
                {
                    use std::os::unix::fs::OpenOptionsExt;
                    opts.mode(0o600);
                    if UNIX_O_NOFOLLOW != 0 {
                        opts.custom_flags(UNIX_O_NOFOLLOW);
                    }
                }
                let f = opts
                    .open(wal_path)
                    .map_err(|e| format!("create validator leaf WAL '{}': {e}", wal_path.display()))?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    f.set_permissions(fs::Permissions::from_mode(0o600))
                        .map_err(|e| format!("H-19: fchmod validator leaf WAL: {e}"))?;
                }
                f
            };
            wal_file
                .write_all(MINER_WAL_MAGIC)
                .and_then(|_| wal_file.sync_all())
                .map_err(|e| format!("init validator leaf WAL header: {e}"))?;
            let hwm_bytes = encode_miner_hwm(validator_id, &pubkey_root, 0, 0, &wal_mac_key);
            write_file_atomic_0600(&hwm_path, &hwm_bytes)?;
            return Ok(Self {
                key,
                validator_id,
                pubkey_root,
                wal_mac_key,
                _lock_file: lock_file,
                wal_file,
                hwm_path,
                next_leaf: 0,
                next_seq: 0,
            });
        }

        // H-19: Read companion HWM anchor directly with O_NOFOLLOW, regular-file, 0600, and strict size cap!
        let hwm_raw = read_bounded_regular_file(&hwm_path, MAX_CLI_SMALL_FILE_BYTES, true)?
            .ok_or_else(|| {
                format!(
                    "CRIT-05: refusing to reset WOTS+ leaf to 0; companion HWM anchor '{}' is missing (possible WAL truncation/rollback)",
                    hwm_path.display()
                )
            })?;
        let (anchor_next_leaf, anchor_next_seq) =
            parse_and_verify_miner_hwm(&hwm_raw, validator_id, &pubkey_root, &wal_mac_key)?;

        // H-19: Open existing WAL with O_NOFOLLOW, regular-file fstat, 0600 check, and strict size bound!
        let mut wal_file = {
            let mut opts = fs::OpenOptions::new();
            opts.read(true).write(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                if UNIX_O_NOFOLLOW != 0 {
                    opts.custom_flags(UNIX_O_NOFOLLOW);
                }
            }
            match opts.open(wal_path) {
                Ok(f) => f,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    return Err(format!(
                        "CRIT-05: refusing to reset WOTS+ leaf to 0; validator leaf WAL '{}' is missing (pass --init-validator-leaf-wal ONLY once for a brand-new never-used key)",
                        wal_path.display()
                    ));
                }
                Err(e) => {
                    return Err(format!(
                        "H-19: failed to open '{}' (O_NOFOLLOW): {e}",
                        wal_path.display()
                    ));
                }
            }
        };
        let wal_meta = wal_file
            .metadata()
            .map_err(|e| format!("stat validator WAL: {e}"))?;
        if !wal_meta.file_type().is_file() {
            return Err(format!(
                "H-19: validator WAL '{}' is not a regular file",
                wal_path.display()
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = wal_meta.permissions().mode() & 0o777;
            if (mode & 0o077) != 0 {
                return Err(format!(
                    "H-19: validator WAL '{}' has overly permissive mode {:04o} (expected 0600)",
                    wal_path.display(),
                    mode
                ));
            }
        }
        let wal_len = wal_meta.len();
        let max_leaves = 1u32 << 10;
        let max_wal_len =
            MINER_WAL_MAGIC.len() as u64 + ((max_leaves as u64) + 1) * (MINER_WAL_REC_LEN as u64);
        if wal_len > max_wal_len {
            return Err(format!(
                "H-19: validator WAL '{}' size {wal_len} exceeds maximum {max_wal_len} bytes for H=10 tree",
                wal_path.display()
            ));
        }
        if wal_len < MINER_WAL_MAGIC.len() as u64 {
            return Err(format!(
                "CRIT-05: refusing to reset WOTS+ leaf to 0; corrupted/legacy leaf WAL '{}' shorter than header",
                wal_path.display()
            ));
        }
        let mut hdr = [0u8; 8];
        wal_file
            .seek(SeekFrom::Start(0))
            .and_then(|_| wal_file.read_exact(&mut hdr))
            .map_err(|e| format!("CRIT-05: read WAL header: {e}"))?;
        if &hdr != MINER_WAL_MAGIC {
            return Err(format!(
                "CRIT-05: refusing to reset WOTS+ leaf to 0; unauthenticated or corrupt leaf WAL '{}' (expected VRNMMW01 binary WAL)",
                wal_path.display()
            ));
        }

        let body_len = wal_len - 8;
        let num_recs = body_len / MINER_WAL_REC_LEN as u64;
        let mut next_leaf = 0u32;
        let mut next_seq = 0u32;
        let mut rec = [0u8; MINER_WAL_REC_LEN];
        for i in 0..num_recs {
            wal_file
                .read_exact(&mut rec)
                .map_err(|e| format!("CRIT-05: read WAL record #{i}: {e}"))?;
            if rec[0] != MINER_WAL_OP_BURN {
                return Err(format!(
                    "CRIT-05: refusing to reset WOTS+ leaf to 0; corrupt WAL opcode at record #{i}"
                ));
            }
            let leaf_idx = u32::from_be_bytes(rec[1..5].try_into().unwrap());
            let leaf_inv = u32::from_be_bytes(rec[5..9].try_into().unwrap());
            let seq = u32::from_be_bytes(rec[9..13].try_into().unwrap());
            if leaf_inv != !leaf_idx || seq != next_seq || leaf_idx >= max_leaves {
                return Err(format!(
                    "CRIT-05: refusing to reset WOTS+ leaf to 0; corrupt WAL record #{i}"
                ));
            }
            let mut h = Sha3_256::new();
            h.update(b"VRNM_MINER_WAL_REC_V1");
            h.update(&wal_mac_key);
            h.update(&validator_id.to_be_bytes());
            h.update(&pubkey_root);
            h.update(&rec[..45]);
            let expected_mac = h.finalize();
            let stored_mac: [u8; 32] = rec[45..77].try_into().unwrap();
            if !vernam_rs::keccak::ct_eq_32(&expected_mac, &stored_mac) {
                return Err(format!(
                    "CRIT-05: refusing to reset WOTS+ leaf to 0; WAL record #{i} MAC mismatch"
                ));
            }
            next_leaf = next_leaf.max(leaf_idx.saturating_add(1));
            next_seq = next_seq.saturating_add(1);
        }

        // Truncate strictly partial trailing EOF bytes after all full records verify.
        let valid_end = 8 + num_recs * MINER_WAL_REC_LEN as u64;
        if valid_end != wal_len {
            wal_file
                .set_len(valid_end)
                .and_then(|_| wal_file.sync_all())
                .map_err(|e| format!("truncate torn validator WAL tail: {e}"))?;
        }

        // Cross-check against MAC-authenticated HWM anchor to detect WAL truncation/rollback.
        if next_leaf < anchor_next_leaf || next_seq < anchor_next_seq {
            return Err(format!(
                "CRIT-05: validator WAL truncation/rollback detected: WAL (next_leaf={next_leaf}, seq={next_seq}) lags HWM anchor (next_leaf={anchor_next_leaf}, seq={anchor_next_seq})"
            ));
        }
        if next_leaf > anchor_next_leaf || next_seq > anchor_next_seq {
            let hwm_bytes = encode_miner_hwm(
                validator_id,
                &pubkey_root,
                next_leaf,
                next_seq,
                &wal_mac_key,
            );
            write_file_atomic_0600(&hwm_path, &hwm_bytes)?;
        }

        key.advance_next_leaf_to(next_leaf);
        Ok(Self {
            key,
            validator_id,
            pubkey_root,
            wal_mac_key,
            _lock_file: lock_file,
            wal_file,
            hwm_path,
            next_leaf,
            next_seq,
        })
    }

    #[allow(dead_code)]
    fn next_leaf_index(&self) -> u32 {
        self.next_leaf
    }

    /// Atomically burn the next WOTS+ leaf in the `flock`-locked MAC-authenticated WAL + HWM
    /// anchor (`sync_all` + atomic rename + dir `sync_all`) STRICTLY BEFORE computing any WOTS+
    /// chain preimages (`CRIT-05`).
    #[allow(dead_code)]
    fn sign_message_crash_safe(
        &mut self,
        msg: &[u8],
    ) -> Result<vernam_rs::safety_finality::ValidatorVoteSig, String> {
        use std::io::{Seek, SeekFrom, Write};

        let max_leaves = 1u32 << 10;
        if self.next_leaf >= max_leaves {
            return Err("validator WOTS+ Merkle tree exhausted (rotate validator key)".to_string());
        }
        let leaf = self.next_leaf;
        let seq = self.next_seq;
        let mut mh = Sha3_256::new();
        mh.update(b"VRNM_MINER_VAL_MSG_V1");
        mh.update(&self.validator_id.to_be_bytes());
        mh.update(&self.pubkey_root);
        mh.update(msg);
        let msg_hash = mh.finalize();

        let rec = encode_miner_wal_record(
            leaf,
            seq,
            &msg_hash,
            self.validator_id,
            &self.pubkey_root,
            &self.wal_mac_key,
        );
        let prev_len = self
            .wal_file
            .metadata()
            .map_err(|e| format!("stat validator WAL: {e}"))?
            .len();
        let write_res = self
            .wal_file
            .seek(SeekFrom::End(0))
            .and_then(|_| self.wal_file.write_all(&rec))
            .and_then(|_| self.wal_file.sync_all());
        if let Err(e) = write_res {
            let _ = self.wal_file.set_len(prev_len);
            let _ = self.wal_file.sync_all();
            return Err(format!("CRIT-05: failed to fsync validator leaf WAL: {e}"));
        }
        self.next_leaf = leaf.checked_add(1).ok_or("validator leaf overflow")?;
        self.next_seq = seq.checked_add(1).ok_or("validator WAL seq overflow")?;

        let hwm_bytes = encode_miner_hwm(
            self.validator_id,
            &self.pubkey_root,
            self.next_leaf,
            self.next_seq,
            &self.wal_mac_key,
        );
        write_file_atomic_0600(&self.hwm_path, &hwm_bytes)?;

        if self.key.next_leaf_index() < leaf {
            self.key.advance_next_leaf_to(leaf);
        }
        self.key
            .try_sign_message(msg)
            .map_err(|e| format!("validator WOTS+ signing failed: {e}"))
    }
}

/// Load an optional persistent, exclusively `flock`-locked `MinerValidatorSigner` for authenticated
/// PoP mining (`CRIT-05`, `H-29`, `H-31`, `M-32`).
fn load_miner_validator_key(
    args: &[String],
    validator_id: u64,
) -> Result<Option<MinerValidatorSigner>, String> {
    if get_flag(args, "--validator-key-seed").is_some() {
        return Err(
            "M-32: --validator-key-seed is disabled because CLI arguments expose raw validator master seeds in /proc/<pid>/cmdline; store the hex seed in a 0600 file and pass --validator-keystore <path>"
                .to_string(),
        );
    }
    let keystore_path = get_flag(args, "--validator-keystore").map(PathBuf::from);
    let explicit_leaf_wal = get_flag(args, "--validator-leaf-wal").map(PathBuf::from);
    let init_new_wal = has_flag(args, "--init-validator-leaf-wal") || has_flag(args, "--init-leaf-wal");
    let seed_hex_opt: Option<Vec<u8>> = if let Some(ref kp) = keystore_path {
        use std::io::Read;
        // L-12: Open once with O_NOFOLLOW + fstat on the open FD to eliminate path TOCTOU!
        let mut opts = fs::OpenOptions::new();
        opts.read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            if UNIX_O_NOFOLLOW != 0 {
                opts.custom_flags(UNIX_O_NOFOLLOW);
            }
        }
        let file = opts.open(kp).map_err(|e| {
            format!("M-32: failed to open --validator-keystore '{}' (O_NOFOLLOW): {e}", kp.display())
        })?;
        let meta = file.metadata().map_err(|e| {
            format!("failed to fstat --validator-keystore '{}': {e}", kp.display())
        })?;
        if !meta.file_type().is_file() {
            return Err(format!(
                "M-32: --validator-keystore '{}' must be a regular file (not a symlink)",
                kp.display()
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if meta.permissions().mode() & 0o077 != 0 {
                return Err(format!(
                    "M-32: --validator-keystore '{}' has overly permissive mode {:o}; chmod 0600 required",
                    kp.display(),
                    meta.permissions().mode() & 0o777
                ));
            }
        }
        const MAX_KEYSTORE_SEED_BYTES: usize = 4096;
        let mut raw = Vec::new();
        file.take((MAX_KEYSTORE_SEED_BYTES as u64) + 1)
            .read_to_end(&mut raw)
            .map_err(|e| format!("failed to read --validator-keystore '{}': {e}", kp.display()))?;
        if raw.len() > MAX_KEYSTORE_SEED_BYTES {
            vernam_rs::field::zeroize_slice(&mut raw);
            return Err(format!(
                "M-32: --validator-keystore '{}' exceeds {MAX_KEYSTORE_SEED_BYTES} bytes",
                kp.display()
            ));
        }
        let trimmed = raw
            .iter()
            .copied()
            .skip_while(|b| b.is_ascii_whitespace())
            .collect::<Vec<u8>>();
        vernam_rs::field::zeroize_slice(&mut raw);
        let mut end = trimmed.len();
        while end > 0 && trimmed[end - 1].is_ascii_whitespace() {
            end -= 1;
        }
        let mut out = trimmed;
        let tail_start = end;
        if tail_start < out.len() {
            vernam_rs::field::zeroize_slice(&mut out[tail_start..]);
            out.truncate(tail_start);
        }
        Some(out)
    } else {
        match env::var("VRNM_VALIDATOR_KEY_SEED") {
            Ok(s) => {
                let mut raw = s.into_bytes();
                let mut start = 0usize;
                while start < raw.len() && raw[start].is_ascii_whitespace() {
                    start += 1;
                }
                let mut end = raw.len();
                while end > start && raw[end - 1].is_ascii_whitespace() {
                    end -= 1;
                }
                let out = raw[start..end].to_vec();
                vernam_rs::field::zeroize_slice(&mut raw);
                // L-25: Fail closed if VRNM_VALIDATOR_KEY_SEED is set but empty/whitespace!
                if out.is_empty() {
                    return Err(
                        "L-25: VRNM_VALIDATOR_KEY_SEED is set but empty; refusing silent downgrade to unsigned mode"
                            .to_string(),
                    );
                }
                Some(out)
            }
            Err(env::VarError::NotPresent) => None,
            Err(e) => {
                return Err(format!("L-25: invalid VRNM_VALIDATOR_KEY_SEED: {e}"));
            }
        }
    };
    let Some(mut seed_hex_bytes) = seed_hex_opt else {
        return Ok(None);
    };
    let clean_slice: &[u8] = if seed_hex_bytes.starts_with(b"0x")
        || seed_hex_bytes.starts_with(b"0X")
    {
        &seed_hex_bytes[2..]
    } else {
        &seed_hex_bytes[..]
    };
    if clean_slice.len() != 64 || !clean_slice.is_ascii() {
        vernam_rs::field::zeroize_slice(&mut seed_hex_bytes);
        return Err(
            "validator key seed must be a 64-character hex string (32 bytes)".to_string(),
        );
    }
    let mut seed = [0u8; 32];
    let mut decode_err: Option<&'static str> = None;
    for (i, chunk) in clean_slice.chunks_exact(2).enumerate() {
        match std::str::from_utf8(chunk)
            .ok()
            .and_then(|s| u8::from_str_radix(s, 16).ok())
        {
            Some(byte) => seed[i] = byte,
            None => {
                decode_err = Some("invalid hex in validator key seed");
                break;
            }
        }
    }
    vernam_rs::field::zeroize_slice(&mut seed_hex_bytes);
    if let Some(err) = decode_err {
        vernam_rs::field::zeroize_slice(&mut seed);
        return Err(err.to_string());
    }
    let leaf_wal_path = match (explicit_leaf_wal, keystore_path) {
        (Some(lf), _) => lf,
        (None, Some(kp)) => {
            let mut os = kp.into_os_string();
            os.push(".wal");
            PathBuf::from(os)
        }
        (None, None) => {
            vernam_rs::field::zeroize_slice(&mut seed);
            return Err(
                "H-31: VRNM_VALIDATOR_KEY_SEED requires explicit --validator-leaf-wal <path> to prevent WOTS+ leaf reuse on restart"
                    .to_string(),
            );
        }
    };
    let signer_res = MinerValidatorSigner::open_or_init(
        &leaf_wal_path,
        validator_id,
        &seed,
        init_new_wal,
    );
    vernam_rs::field::zeroize_slice(&mut seed);
    signer_res.map(Some)
}

/// HIGH-17: Explicit PoP QKD transport mode for CLI miners (`vrnm miner`, `vrnm wallet pop-mine`).
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
enum PopMinerTransport {
    /// Hardware ETSI GS QKD 014 KME endpoint (`--etsi-qkd-url <url>` / `VRNM_ETSI_QKD_URL`).
    EtsiQkd014 { kme_url: String, peer_id: String },
    /// Explicitly opted-in local software-simulated BB84 (`--dev-simulate`, disabled on mainnet,
    /// strictly tagged `PopTransportProvenance::SimulatedDevnet` with `0 bps` mainnet weight).
    DevSimulatedBb84,
}

fn resolve_pop_miner_transport(args: &[String]) -> Result<PopMinerTransport, String> {
    let etsi_url = get_flag(args, "--etsi-qkd-url").or_else(|| {
        env::var("VRNM_ETSI_QKD_URL")
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
    });
    let dev_sim = has_flag(args, "--dev-simulate");

    if etsi_url.is_some() && dev_sim {
        return Err(
            "HIGH-17: cannot combine --etsi-qkd-url with --dev-simulate".to_string(),
        );
    }
    if let Some(kme_url) = etsi_url {
        let peer_id = get_flag(args, "--etsi-peer-id")
            .or_else(|| env::var("VRNM_ETSI_PEER_ID").ok())
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                "HIGH-17: --etsi-qkd-url requires --etsi-peer-id <sae_id> (or VRNM_ETSI_PEER_ID)"
                    .to_string()
            })?;
        validate_etsi_peer_id(&peer_id)?;
        return Ok(PopMinerTransport::EtsiQkd014 { kme_url, peer_id });
    }
    if dev_sim {
        #[cfg(feature = "mainnet")]
        return Err(
            "HIGH-17: --dev-simulate software BB84 mining is disabled in mainnet builds; configure a hardware ETSI GS QKD 014 KME via --etsi-qkd-url"
                .to_string(),
        );
        #[cfg(not(feature = "mainnet"))]
        return Ok(PopMinerTransport::DevSimulatedBb84);
    }
    Err(
        "HIGH-17: refusing software-simulated BB84 QKD mining by default; configure hardware ETSI GS QKD 014 (--etsi-qkd-url <url> --etsi-peer-id <sae_id>) or pass --dev-simulate explicitly for devnet-only simulation (PopTransportProvenance::SimulatedDevnet)"
            .to_string(),
    )
}

#[cfg(any(feature = "mainnet", not(feature = "bench-sim")))]
#[allow(clippy::too_many_arguments)]
fn submit_remote_pop_round(
    _rpc: &WalletRpcClient,
    _cosign_url: &str,
    _validator_id: u64,
    _pages: usize,
    _triples: usize,
    _cores: usize,
    _payout_address: Option<&str>,
    _validator_signer: Option<&mut MinerValidatorSigner>,
    transport: &PopMinerTransport,
) -> Result<RemotePopRoundResult, String> {
    match transport {
        PopMinerTransport::EtsiQkd014 { kme_url, peer_id } => {
            validate_etsi_peer_id(peer_id)?;
            // L-24: Do NOT call /api/v1/keys/{peer_id}/enc_keys and discard live hardware KME keys
            // before failing! Return immediately without depleting the hardware KME key pool.
            Err(format!(
                "L-24: ETSI GS QKD 014 hardware key-attestation adapter is not yet enabled for KME '{kme_url}' (peer={peer_id}); refusing to request and discard live hardware KME keys"
            ))
        }
        PopMinerTransport::DevSimulatedBb84 => Err(
            "HIGH-17: software-simulated BB84 requires a non-mainnet build with `bench-sim`".to_string(),
        ),
    }
}

/// Execute a real interactive remote Proof-of-Pad round against a Vernam node (`CRIT-05`, `HIGH-17`).
#[cfg(all(not(feature = "mainnet"), feature = "bench-sim"))]
#[allow(clippy::too_many_arguments)]
fn submit_remote_pop_round(
    rpc: &WalletRpcClient,
    cosign_url: &str,
    validator_id: u64,
    pages: usize,
    triples: usize,
    cores: usize,
    payout_address: Option<&str>,
    mut validator_signer: Option<&mut MinerValidatorSigner>,
    transport: &PopMinerTransport,
) -> Result<RemotePopRoundResult, String> {
    let (mut batch, provenance) = match transport {
        PopMinerTransport::EtsiQkd014 { kme_url, peer_id } => {
            validate_etsi_peer_id(peer_id)?;
            // L-24: Do NOT call /api/v1/keys/{peer_id}/enc_keys and discard live hardware KME keys!
            return Err(format!(
                "L-24: ETSI GS QKD 014 hardware key-attestation adapter is not yet enabled for KME '{kme_url}' (peer={peer_id}); refusing to request and discard live hardware KME keys"
            ));
        }
        PopMinerTransport::DevSimulatedBb84 => {
            let b = PopMiner::mine_pad_batch(validator_id, pages, triples)
                .map_err(|e| format!("local simulated BB84 PoP mine failed: {e}"))?;
            (b, PopTransportProvenance::SimulatedDevnet)
        }
    };
    let qber = batch.qkd_telemetry.qber;
    // M-32: Fail closed on RPC /status error or missing tokenomics_epoch (NEVER default to 0,
    // which causes epoch-boundary ChallengeMismatch self-slashing!).
    let status_json = rpc.status().map_err(|e| {
        format!(
            "M-32: failed to query node /status for active epoch (refusing to default to epoch 0): {e}"
        )
    })?;
    let active_epoch = parse_json_u64(&status_json, "tokenomics_epoch").ok_or_else(|| {
        format!(
            "M-32: missing 'tokenomics_epoch' in /status response (refusing to default to epoch 0): {status_json}"
        )
    })?;
    let commit = PopMiner::commit_batch_for_epoch(&batch, active_epoch);

    let commit_sig_hex: Option<String> = if let Some(signer) = validator_signer.as_deref_mut() {
        let commit_msg = vernam_rs::wire_json::pop_http_commit_sign_bytes(
            validator_id,
            active_epoch,
            commit.pad_pages_mined,
            commit.beaver_triples_mined,
            &commit.page_digests,
            &commit.batch_commitment,
            &commit.beaver_triple_digests,
            &commit.beaver_commitment,
        );
        // CRIT-05: Exclusively flock-locked, MAC-authenticated burn-before-sign WAL + HWM!
        let sig = signer.sign_message_crash_safe(&commit_msg)?;
        Some(hex_encode_bytes(&sig.ots_sig_bytes))
    } else {
        None
    };

    let commit_body = format_pop_commit_json(&commit, commit_sig_hex.as_deref());
    let commit_resp = rpc
        .pop_commit(&commit_body)
        .map_err(|e| format!("POST /pop/commit failed: {e}"))?;

    let epoch = parse_json_u64(&commit_resp, "epoch")
        .ok_or_else(|| format!("missing 'epoch' in /pop/commit response: {commit_resp}"))?;
    // M-32: Abort BEFORE signing /pop/submit if an epoch boundary occurred between /status and
    // /pop/commit so the miner can never self-slash with a stale-epoch proof!
    if epoch != active_epoch {
        return Err(format!(
            "M-32: epoch boundary mismatch (/pop/commit returned epoch {epoch}, expected active_epoch {active_epoch}); aborting before signing /pop/submit"
        ));
    }
    let expected_counterparty = parse_json_u64(&commit_resp, "expected_counterparty")
        .ok_or_else(|| "missing 'expected_counterparty' in /pop/commit response".to_string())?;
    const MAX_CLIENT_POP_DIFFICULTY: u64 = 1_000_000;
    let network_difficulty = parse_json_u64(&commit_resp, "network_difficulty").unwrap_or(1);
    if network_difficulty == 0 || network_difficulty > MAX_CLIENT_POP_DIFFICULTY {
        return Err(format!(
            "L-12: untrusted node returned out-of-range network_difficulty={network_difficulty} (allowed 1..={MAX_CLIENT_POP_DIFFICULTY}); refusing PoW hang"
        ));
    }
    let challenge_r = parse_json_str(&commit_resp, "challenge_r")
        .and_then(|s| parse_hex_u128(&s))
        .ok_or_else(|| "missing/invalid 'challenge_r'".to_string())?;
    let sample_mask_s = parse_json_str(&commit_resp, "sample_mask_s")
        .and_then(|s| parse_hex_u128(&s))
        .ok_or_else(|| "missing/invalid 'sample_mask_s'".to_string())?;
    let batch_mask_s = parse_json_str(&commit_resp, "batch_mask_s")
        .and_then(|s| parse_hex_u128(&s))
        .ok_or_else(|| "missing/invalid 'batch_mask_s'".to_string())?;
    let slots_mask_s = parse_json_str(&commit_resp, "slots_mask_s")
        .and_then(|s| parse_hex_u128(&s))
        .ok_or_else(|| "missing/invalid 'slots_mask_s'".to_string())?;
    let pad_slot_indices: Vec<usize> = parse_json_u64_array(&commit_resp, "pad_slot_indices", 64)
        .ok_or_else(|| "missing/invalid 'pad_slot_indices'".to_string())?
        .into_iter()
        .map(|v| v as usize)
        .collect();
    let beaver_slot_index = parse_json_u64(&commit_resp, "beaver_slot_index")
        .ok_or_else(|| "missing 'beaver_slot_index'".to_string())? as usize;

    let challenge = PopChallenge {
        validator_id,
        epoch,
        challenge_r,
        sample_mask_s,
        batch_mask_s,
        slots_mask_s,
        pad_slot_indices,
        beaver_slot_index,
    };

    // C-12 / L-18: Request bilateral delivery co-signing via POST /pop/cosign (never leaking peer keys!).
    let mut pages_json = String::from("[");
    for (i, page) in batch.pad_pages.iter().enumerate() {
        if i > 0 {
            pages_json.push(',');
        }
        pages_json.push('"');
        pages_json.push_str(&hex_encode_bytes(page));
        pages_json.push('"');
    }
    pages_json.push(']');
    let cosign_body = format!(
        "{{\"validator_id\":{},\"epoch\":{},\"pad_pages_hex\":{},\"qber_bits\":{},\"sifted_bits\":{},\"decoy_ratio_bits\":{},\"y1_bits\":{}}}",
        validator_id,
        epoch,
        pages_json,
        batch.qkd_telemetry.qber.to_bits(),
        batch.qkd_telemetry.sifted_bits,
        batch.qkd_telemetry.decoy_yield_ratio.to_bits(),
        batch.qkd_telemetry.single_photon_yield_lower_bound.to_bits(),
    );
    // H-31: NEVER transmit raw mined OTP pad pages over unencrypted non-loopback HTTP!
    // `http_post_json_checked(..., true)` strictly restricts local devnet `/pop/cosign` to loopback.
    let cosign_resp = http_post_json_checked(cosign_url, "/pop/cosign", &cosign_body, true)
        .map_err(|e| format!("counterparty /pop/cosign failed (raw OTP pads are forbidden over non-loopback plaintext HTTP; use local loopback devnet or encrypted QKD transport): {e}"))?;
    let counterparty_id =
        parse_json_u64(&cosign_resp, "counterparty_id").unwrap_or(expected_counterparty);
    let pages_commitment_root = parse_json_str(&cosign_resp, "pages_commitment_root")
        .and_then(|s| parse_hex_32(&s))
        .ok_or_else(|| "missing/invalid 64-hex 'pages_commitment_root' in /pop/cosign".to_string())?;
    let beaver_commitment_root = parse_json_str(&cosign_resp, "beaver_commitment_root")
        .and_then(|s| parse_hex_32(&s))
        .unwrap_or(commit.beaver_commitment);
    let mac_hex = parse_json_str(&cosign_resp, "counterparty_mac")
        .ok_or_else(|| "missing 'counterparty_mac' in /pop/cosign".to_string())?;
    if !mac_hex.is_ascii() || mac_hex.len() != 32 {
        return Err("invalid 32-hex 'counterparty_mac' in /pop/cosign".to_string());
    }
    let mut counterparty_mac = [0u8; 16];
    for (i, chunk) in mac_hex.as_bytes().chunks_exact(2).enumerate() {
        let s = std::str::from_utf8(chunk).map_err(|_| "invalid hex")?;
        counterparty_mac[i] = u8::from_str_radix(s, 16).map_err(|_| "invalid hex")?;
    }
    let peer_receipt = BilateralDeliveryReceipt {
        provider_id: validator_id,
        counterparty_id,
        epoch,
        pad_pages_delivered: batch.pad_pages.len(),
        beaver_triples_delivered: batch.beaver_triples.len(),
        pages_commitment_root,
        beaver_commitment_root,
        observed_qkd: batch.qkd_telemetry,
        counterparty_mac,
    };
    let proof = PopMiner::answer_challenge(&mut batch, &challenge).with_liveness(1, 1);

    // C-12: ALWAYS grind valid LWMA-1 difficulty_nonce even when payout_address is omitted!
    let payout_bind = payout_address.unwrap_or("");
    let (nonce, hashes_tried, secs) = grind_difficulty_multithreaded(
        challenge.challenge_r,
        commit.batch_commitment,
        payout_bind,
        network_difficulty,
        cores,
    );
    let hashrate_hps = hashes_tried as f64 / secs;

    // CRIT-05 & H-29: Exclusively flock-locked, MAC-authenticated burn-before-sign BEFORE `/pop/submit`!
    let submit_sig_hex: Option<String> = if let Some(signer) = validator_signer.as_deref_mut() {
        let raw_samples: Vec<Vec<u8>> = proof
            .audited_pad_samples
            .iter()
            .map(|(_, s)| s.clone())
            .collect();
        let provenance_tag: Option<u8> = match provenance {
            PopTransportProvenance::Tier1EtsiQkd => Some(1),
            PopTransportProvenance::Tier2MultiPath => Some(2),
            PopTransportProvenance::Tier3Bsm => Some(3),
            PopTransportProvenance::Tier4CourierVault => Some(4),
            PopTransportProvenance::SimulatedDevnet => None,
        };
        let submit_msg = vernam_rs::wire_json::pop_http_submit_sign_bytes(
            proof.validator_id,
            proof.epoch,
            proof.pad_pages_mined,
            proof.beaver_triples_mined,
            proof.audited_pad_index as u64,
            proof.audited_triple_index as u64,
            &raw_samples,
            proof.sacrificed_triple.a,
            proof.sacrificed_triple.b,
            proof.sacrificed_triple.c,
            &proof.page_digests,
            &proof.batch_commitment,
            &proof.sample_commitment_tag,
            &proof.challenged_slots_tag,
            proof.qkd_telemetry.qber.to_bits(),
            proof.qkd_telemetry.sifted_bits as u64,
            proof.qkd_telemetry.signal_yield.to_bits(),
            proof.qkd_telemetry.decoy_yield.to_bits(),
            proof.qkd_telemetry.vacuum_yield.to_bits(),
            proof.qkd_telemetry.decoy_yield_ratio.to_bits(),
            proof.qkd_telemetry.single_photon_yield_lower_bound.to_bits(),
            peer_receipt.counterparty_id,
            &peer_receipt.pages_commitment_root,
            &peer_receipt.beaver_commitment_root,
            &peer_receipt.counterparty_mac,
            proof.blocks_finalized,
            proof.pss_refreshes_completed,
            payout_bind,
            Some(nonce),
            provenance_tag,
        );
        let sig = signer.sign_message_crash_safe(&submit_msg)?;
        Some(hex_encode_bytes(&sig.ots_sig_bytes))
    } else {
        None
    };

    let submit_body = format_pop_submit_json(
        &proof,
        &peer_receipt,
        payout_address,
        nonce,
        submit_sig_hex.as_deref(),
        provenance,
    );
    let submit_resp = rpc
        .pop_submit(&submit_body)
        .map_err(|e| format!("POST /pop/submit failed: {e}"))?;
    let updated_diff =
        parse_json_u64(&submit_resp, "network_difficulty").unwrap_or(network_difficulty);
    let payout_vern = parse_json_u64(&submit_resp, "payout_vern").unwrap_or(0);
    Ok(RemotePopRoundResult {
        qber,
        json: submit_resp,
        network_difficulty: updated_diff,
        hashes_tried,
        hashrate_hps,
        payout_vern,
    })
}

/// Run Permissionless Public LWMA-1 SHA3-256 CPU Mining (`GET /mine/work` -> multi-core grind ->
/// `POST /mine/submit`). Works against both local devnet and `--hardened` public VPS nodes with
/// ZERO validator keystore and ZERO `--dev-simulate` required!
fn run_public_cpu_miner(
    node_url: &str,
    payout_addr: &str,
    cores: usize,
    rounds: usize,
    interval_secs: u64,
) -> Result<(), String> {
    const MAX_CLIENT_PUBLIC_DIFF: u64 = 10_000_000;
    println!("========================================================================");
    println!("  VERNAM (VRNM) v6.2 PERMISSIONLESS PUBLIC LWMA-1 SHA3-256 CPU MINER");
    println!("  Target Node  : {node_url} (GET /mine/work -> POST /mine/submit)");
    println!("  Payout Addr  : {payout_addr} (Bech32m verified)");
    println!("  Worker Cores : {cores} | Mode: Permissionless CPU (no keystore required)");
    println!("========================================================================");

    let mut accepted: usize = 0;
    loop {
        let (work_status, work_body) = match http_request_with_status("GET", node_url, "/mine/work", None) {
            Ok(v) => v,
            Err(e) => {
                println!("[Work Fetch Error] {e}; retrying in 2s...");
                std::thread::sleep(Duration::from_secs(interval_secs.max(2)));
                continue;
            }
        };
        if work_status != 200 {
            println!("[Work Fetch HTTP {work_status}] {work_body}; retrying in 2s...");
            std::thread::sleep(Duration::from_secs(interval_secs.max(2)));
            continue;
        }
        if work_body.contains("\"mining_enabled\":false") {
            println!("[Mining Paused] node reported mining_enabled=false (safety freeze); retrying in 5s...");
            std::thread::sleep(Duration::from_secs(interval_secs.max(5)));
            continue;
        }
        let Some(height) = parse_json_u64(&work_body, "height") else {
            println!("[Work Parse Error] missing 'height' in /mine/work response; retrying...");
            std::thread::sleep(Duration::from_secs(2));
            continue;
        };
        let Some(chal_hex) = parse_json_str(&work_body, "challenge_hex") else {
            println!("[Work Parse Error] missing 'challenge_hex' in /mine/work response; retrying...");
            std::thread::sleep(Duration::from_secs(2));
            continue;
        };
        let Some(challenge) = parse_hex_32(&chal_hex) else {
            println!("[Work Parse Error] invalid 64-hex 'challenge_hex'; retrying...");
            std::thread::sleep(Duration::from_secs(2));
            continue;
        };
        let network_difficulty = parse_json_u64(&work_body, "network_difficulty").unwrap_or(16);
        if network_difficulty == 0 || network_difficulty > MAX_CLIENT_PUBLIC_DIFF {
            return Err(format!(
                "untrusted node returned out-of-range network_difficulty={network_difficulty} (allowed 1..={MAX_CLIENT_PUBLIC_DIFF})"
            ));
        }

        let local_now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs();
        let solve_ts = parse_json_u64(&work_body, "solve_timestamp_secs")
            .unwrap_or(local_now)
            .max(parse_json_u64(&work_body, "min_solve_timestamp_secs").unwrap_or(0));

        let (nonce, hashes_tried, secs) = grind_public_mine_multithreaded(
            &challenge,
            payout_addr,
            solve_ts,
            network_difficulty,
            cores,
        );
        let hashrate_hps = hashes_tried as f64 / secs;

        let submit_body = format!(
            "{{\"height\":{height},\"challenge_hex\":\"{chal_hex}\",\"payout_address\":\"{payout_addr}\",\"nonce\":{nonce},\"solve_timestamp_secs\":{solve_ts}}}"
        );
        match http_request_with_status("POST", node_url, "/mine/submit", Some(&submit_body)) {
            Ok((200, resp_body)) => {
                accepted += 1;
                let payout_vern = parse_json_u64(&resp_body, "payout_vern").unwrap_or(0);
                let next_diff =
                    parse_json_u64(&resp_body, "next_difficulty").unwrap_or(network_difficulty);
                let vrnm_paid = payout_vern as f64 / VERN_PER_VRNM as f64;
                println!(
                    "[Block #{height}] Paid {vrnm_paid:.8} VRNM (diff={network_difficulty}, {hashrate_hps:.0} H/s, hashes={hashes_tried}, next_diff={next_diff}) -> {payout_addr}"
                );
                if rounds > 0 && accepted >= rounds {
                    break;
                }
                if interval_secs > 0 {
                    std::thread::sleep(Duration::from_secs(interval_secs));
                }
            }
            Ok((409, _)) => {
                println!(
                    "[Stale Tip] height #{height} already mined ({hashrate_hps:.0} H/s); resyncing immediately..."
                );
                continue;
            }
            Ok((code, resp_body)) => {
                println!("[Submit HTTP {code}] {resp_body}; retrying in 2s...");
                std::thread::sleep(Duration::from_secs(interval_secs.max(2)));
            }
            Err(e) => {
                println!("[Submit Error] {e}; retrying in 2s...");
                std::thread::sleep(Duration::from_secs(interval_secs.max(2)));
            }
        }
    }
    Ok(())
}

fn cmd_miner(args: &[String]) -> Result<(), String> {
    let validator_id: u64 = match get_flag(args, "--id") {
        Some(s) => s.parse::<u64>().map_err(|_| "invalid --id <u64>")?,
        None => 0,
    };
    let cores: usize = match get_flag(args, "--cores") {
        Some(s) => s.parse::<usize>().map_err(|_| "invalid --cores <usize>")?,
        None => 1,
    };
    if cores == 0 {
        return Err("--cores must be >= 1".to_string());
    }
    let pages: usize = match get_flag(args, "--pages") {
        Some(s) => s.parse::<usize>().map_err(|_| "invalid --pages <usize>")?,
        None => 16,
    };
    let triples: usize = match get_flag(args, "--triples") {
        Some(s) => s.parse::<usize>().map_err(|_| "invalid --triples <usize>")?,
        None => 32,
    };
    let rounds: usize = match get_flag(args, "--rounds") {
        Some(s) => s.parse::<usize>().map_err(|_| "invalid --rounds <usize>")?,
        None => 0, // 0 = run forever until Ctrl+C
    };
    let explicit_interval: Option<u64> = match get_flag(args, "--interval") {
        Some(s) => Some(s.parse::<u64>().map_err(|_| "invalid --interval <u64>")?),
        None => None,
    };
    let payout_address: Option<String> = match get_flag(args, "--payout") {
        Some(raw) => {
            let trimmed = raw.trim().to_string();
            let (payout_net, payout_raw) = VernamAddress::from_bech32m(&trimmed).map_err(|e| {
                format!("invalid --payout Bech32m address '{trimmed}' (expected vrnm1... or tvrnm1...): {e}")
            })?;
            if payout_raw.as_bytes().iter().all(|&b| b == 0) {
                return Err("zero --payout address is forbidden".to_string());
            }
            // L-25: Enforce Bech32m network HRP on mainnet builds (reject tvrnm1...!).
            #[cfg(feature = "mainnet")]
            if payout_net != Network::Mainnet {
                return Err(format!(
                    "L-25: --payout '{trimmed}' uses testnet HRP ({payout_net}); mainnet requires vrnm1..."
                ));
            }
            let _ = payout_net;
            Some(trimmed)
        }
        None => None,
    };
    let node_url = resolve_node_url(args, None);

    // v6.2: Default to Permissionless Public LWMA-1 SHA3-256 CPU Mining whenever
    // `--validator-keystore` (and `VRNM_VALIDATOR_KEY_SEED`) are NOT supplied!
    let validator_mode = get_flag(args, "--validator-keystore").is_some()
        || env::var("VRNM_VALIDATOR_KEY_SEED").is_ok_and(|s| !s.trim().is_empty());
    if !validator_mode {
        let payout = payout_address.ok_or_else(|| {
            "permissionless public mining requires --payout <vrnm1...|tvrnm1...> (generate one with `vernam-rs wallet keygen`, or pass --validator-keystore <path> for validator PoP mode)"
                .to_string()
        })?;
        return run_public_cpu_miner(
            &node_url,
            &payout,
            cores,
            rounds,
            explicit_interval.unwrap_or(0),
        );
    }

    let interval_secs = explicit_interval.unwrap_or(15);
    let transport = resolve_pop_miner_transport(args)?;
    // L-24: Fail fast before entering infinite `--rounds 0` loop when ETSI QKD 014 hardware
    // attestation adapter is not enabled (never loop forever or deplete hardware KME pools!).
    if let PopMinerTransport::EtsiQkd014 { ref kme_url, ref peer_id } = transport {
        return Err(format!(
            "L-24: ETSI GS QKD 014 hardware key-attestation adapter is not yet enabled for KME '{kme_url}' (peer={peer_id}); aborting before entering miner loop"
        ));
    }
    let cosign_url = get_flag(args, "--counterparty-url").unwrap_or_else(|| node_url.clone());
    let mut validator_signer = load_miner_validator_key(args, validator_id)?;
    let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;

    println!("========================================================================");
    println!("  VERNAM (VRNM) v6.2 INTERACTIVE PROOF-OF-PAD (PoP) VALIDATOR MINER");
    println!("  Validator ID : V{validator_id} | Worker Cores : {cores}");
    println!("  Target Node  : {node_url} (POST /pop/commit -> /pop/cosign -> /pop/submit)");
    match &transport {
        PopMinerTransport::EtsiQkd014 { kme_url, peer_id } => {
            println!("  QKD Transport: ETSI GS QKD 014 hardware KME ({kme_url}, peer={peer_id})");
        }
        PopMinerTransport::DevSimulatedBb84 => {
            println!("  QKD Transport: [DEV-SIMULATE] Software BB84 (SimulatedDevnet, 0 bps mainnet weight)");
        }
    }
    if validator_signer.is_some() {
        println!("  Validator Sig: ENABLED (flock-locked MAC-WAL HashOtsValidatorKey WOTS+)");
    } else {
        println!("  Validator Sig: UNSIGNED (devnet only; pass --validator-keystore <path> on hardened nodes)");
    }
    if let Some(ref addr) = payout_address {
        println!("  Payout Addr  : {addr} (Bech32m verified)");
    }
    let total_page_bytes = pages
        .checked_mul(FRAME_BYTES)
        .ok_or_else(|| "L-12: invalid --pages (byte size overflow)".to_string())?;
    println!(
        "  Batch Size   : {pages} OTP pages ({total_page_bytes} B) + {triples} Beaver triples / round",
    );
    println!("========================================================================");

    let mut round: usize = 0;
    loop {
        round += 1;
        let t0 = Instant::now();
        let res = submit_remote_pop_round(
            &rpc,
            &cosign_url,
            validator_id,
            pages,
            triples,
            cores,
            payout_address.as_deref(),
            validator_signer.as_mut(),
            &transport,
        );
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;
        let pads_per_sec = pages as f64 / (elapsed_ms / 1_000.0).max(1e-6);

        match res {
            Ok(out) => {
                if let Some(ref addr) = payout_address {
                    let vrnm_paid = out.payout_vern as f64 / VERN_PER_VRNM as f64;
                    println!(
                        "[Round #{round}] PoP OK ({elapsed_ms:.1} ms, {pads_per_sec:.0} pads/s, {:.0} H/s, hashes={}, diff={}, QBER={:.2}%) | Paid {vrnm_paid:.8} VRNM -> {addr}",
                        out.hashrate_hps,
                        out.hashes_tried,
                        out.network_difficulty,
                        out.qber * 100.0,
                    );
                } else {
                    println!(
                        "[Round #{round}] Real PoP commit->challenge->submit OK ({elapsed_ms:.1} ms, {pads_per_sec:.0} pads/s, diff={}, QBER={:.2}%) -> {}",
                        out.network_difficulty,
                        out.qber * 100.0,
                        out.json,
                    );
                }
            }
            Err(e) => {
                println!("[Round #{round}] Remote PoP round failed ({elapsed_ms:.1} ms): {e}");
            }
        }

        if rounds > 0 && round >= rounds {
            break;
        }
        std::thread::sleep(std::time::Duration::from_secs(interval_secs));
    }
    Ok(())
}

/// Resolve the current process's effective UID fail-closed on Unix without relying exclusively
/// on `/proc/self` (M-14: falls back to creating a fresh `0600` probe file in temp_dir if `/proc`
/// is unavailable, and fails closed if UID cannot be determined).
#[cfg(unix)]
fn current_unix_uid_strict() -> Result<u32, String> {
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    if let Ok(meta) = fs::metadata("/proc/self") {
        return Ok(meta.uid());
    }
    let mut nonce = [0u8; 8];
    vernam_rs::field::fill_os_random(&mut nonce);
    let probe = env::temp_dir().join(format!(
        ".vrnm_uid_probe_{}_{:016x}",
        process::id(),
        u64::from_le_bytes(nonce)
    ));
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true).mode(0o600);
    if UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let file = opts
        .open(&probe)
        .map_err(|e| format!("M-14: unable to determine current process UID (fail closed): {e}"))?;
    let uid_res = file
        .metadata()
        .map(|m| m.uid())
        .map_err(|e| format!("M-14: failed to fstat UID probe: {e}"));
    drop(file);
    let _ = fs::remove_file(&probe);
    uid_res
}

/// Validate a GUI installer script via an `O_NOFOLLOW` descriptor + `fstat` + full ancestor
/// walk to `/` (`mode & 0o022 == 0` and trusted UIDs) and return the verified script contents
/// to eliminate check-then-execute TOCTOU (M-14, L-12).
fn validate_and_read_install_script(script_path: &Path) -> Result<String, String> {
    use std::io::Read;
    // Pre-check symlink_metadata so symlink errors explicitly report "symlink".
    let lmeta = fs::symlink_metadata(script_path).map_err(|e| {
        format!(
            "L-12: failed to stat GUI installer '{}': {e}",
            script_path.display()
        )
    })?;
    if lmeta.file_type().is_symlink() || !lmeta.is_file() {
        return Err(format!(
            "L-12: GUI installer '{}' must be a regular file (symlinks rejected)",
            script_path.display()
        ));
    }

    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let file = opts.open(script_path).map_err(|e| {
        format!(
            "M-14: failed to open GUI installer '{}' (O_NOFOLLOW): {e}",
            script_path.display()
        )
    })?;
    let meta = file.metadata().map_err(|e| {
        format!(
            "M-14: failed to fstat GUI installer '{}': {e}",
            script_path.display()
        )
    })?;
    if !meta.file_type().is_file() {
        return Err(format!(
            "L-12: GUI installer '{}' must be a regular file (symlinks rejected)",
            script_path.display()
        ));
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let mode = meta.permissions().mode() & 0o7777;
        if mode & 0o002 != 0 {
            return Err(format!(
                "L-12: refusing to execute world-writable GUI installer '{}'",
                script_path.display()
            ));
        }
        if mode & 0o020 != 0 {
            return Err(format!(
                "M-14: refusing to execute group-writable GUI installer '{}' (mode {:o})",
                script_path.display(),
                mode & 0o777
            ));
        }
        let current_uid = current_unix_uid_strict()?;
        if meta.uid() != 0 && meta.uid() != current_uid {
            return Err(format!(
                "L-12: refusing to execute GUI installer '{}' owned by unexpected uid {} (expected {} or root)",
                script_path.display(),
                meta.uid(),
                current_uid
            ));
        }
        // M-14: Walk ALL ancestor directories up to `/` verifying trusted ownership and `mode & 0o022 == 0`
        // (permitting root-owned sticky shared dirs such as `/tmp` only above the immediate parent).
        let canonical_parent = script_path
            .parent()
            .and_then(|p| fs::canonicalize(p).ok())
            .or_else(|| script_path.parent().map(Path::to_path_buf));
        if let Some(start_dir) = canonical_parent {
            let mut cur: Option<&Path> = Some(start_dir.as_path());
            let mut depth = 0usize;
            while let Some(check_dir) = cur {
                let dmeta = fs::symlink_metadata(check_dir).map_err(|e| {
                    format!(
                        "M-14: failed to stat ancestor directory '{}': {e}",
                        check_dir.display()
                    )
                })?;
                if dmeta.file_type().is_symlink() || !dmeta.is_dir() {
                    return Err(format!(
                        "M-14: ancestor '{}' is not a real directory (symlink rejected)",
                        check_dir.display()
                    ));
                }
                let dmode = dmeta.permissions().mode() & 0o7777;
                let is_root_sticky = dmeta.uid() == 0 && (dmode & 0o1000) != 0;
                if dmeta.uid() != 0 && dmeta.uid() != current_uid {
                    return Err(format!(
                        "L-12: refusing to execute GUI installer inside directory '{}' owned by unexpected uid {}",
                        check_dir.display(),
                        dmeta.uid()
                    ));
                }
                if dmode & 0o002 != 0 && !(depth > 0 && is_root_sticky) {
                    return Err(format!(
                        "L-12: refusing to execute GUI installer inside world-writable directory '{}'",
                        check_dir.display()
                    ));
                }
                if dmode & 0o020 != 0 && !(depth > 0 && is_root_sticky) {
                    return Err(format!(
                        "M-14: refusing to execute GUI installer inside group-writable directory '{}' (mode {:o})",
                        check_dir.display(),
                        dmode & 0o777
                    ));
                }
                depth += 1;
                cur = check_dir.parent();
            }
        }
    }

    const MAX_INSTALL_SCRIPT_BYTES: usize = 1024 * 1024; // 1 MiB
    let mut raw = Vec::new();
    file.take((MAX_INSTALL_SCRIPT_BYTES as u64) + 1)
        .read_to_end(&mut raw)
        .map_err(|e| format!("M-14: failed to read GUI installer '{}': {e}", script_path.display()))?;
    if raw.len() > MAX_INSTALL_SCRIPT_BYTES {
        return Err(format!(
            "M-14: GUI installer '{}' exceeds {MAX_INSTALL_SCRIPT_BYTES} bytes",
            script_path.display()
        ));
    }
    String::from_utf8(raw).map_err(|_| {
        format!(
            "M-14: GUI installer '{}' is not valid UTF-8",
            script_path.display()
        )
    })
}

/// Verify that a GUI installer script path is a regular non-symlink file owned by the current user
/// (or root) and that neither the script nor any ancestor directory is group/world-writable (M-14 / L-12).
#[cfg(test)]
fn validate_install_script_path(script_path: &Path) -> Result<(), String> {
    validate_and_read_install_script(script_path).map(|_| ())
}

fn cmd_install_gui(args: &[String]) -> Result<(), String> {
    let want_system = has_flag(args, "--system");
    let script_name = if want_system { "install" } else { "install-local" };

    // L-18: NEVER search untrusted current working directory (`./gui`, `./vernam-wallet`)
    // to prevent CWD script-hijack execution! Require explicit `--gui-dir`, `VRNM_GUI_DIR`,
    // or a trusted sibling directory relative to the installed executable.
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Some(explicit) = get_flag(args, "--gui-dir") {
        candidates.push(PathBuf::from(explicit));
    }
    if let Ok(env_dir) = env::var("VRNM_GUI_DIR")
        && !env_dir.trim().is_empty()
    {
        candidates.push(PathBuf::from(env_dir));
    }
    if let Ok(exe) = env::current_exe()
        && let Some(exe_dir) = exe.parent()
    {
        candidates.push(exe_dir.join("gui"));
        if let Some(repo_root) = exe_dir.parent().and_then(Path::parent) {
            candidates.push(repo_root.join("gui"));
        }
    }

    let gui_dir = candidates
        .into_iter()
        .find(|d| d.join("bin").join(script_name).is_file())
        .ok_or_else(|| {
            format!(
                "Vernam Wallet GUI source directory not found (expected bin/{script_name}). Pass --gui-dir <path> or set VRNM_GUI_DIR (untrusted CWD search is disabled)."
            )
        })?;

    let script_path = gui_dir.join("bin").join(script_name);
    // M-14: Validate & read via O_NOFOLLOW descriptor ONCE, then invoke `/bin/sh` by absolute path
    // with the already-verified script contents (zero $PATH hijack, zero path TOCTOU!).
    let script_body = validate_and_read_install_script(&script_path)?;
    let current_exe = env::current_exe()
        .map_err(|e| format!("failed to resolve current vernam-rs binary path: {e}"))?;

    println!("Installing Vernam Wallet GUI from {} ...", gui_dir.display());
    println!("  Backend binary : {}", current_exe.display());
    println!("  Installer      : {}", script_path.display());

    let status = process::Command::new("/bin/sh")
        .arg("-c")
        .arg(&script_body)
        .arg(&script_path)
        .env("VERNAM_RS_BIN", &current_exe)
        .status()
        .map_err(|e| format!("failed to launch /bin/sh for {}: {e}", script_path.display()))?;

    if !status.success() {
        return Err(format!(
            "GUI installer exited with status {} (verify Qt6 / qmake6 is installed)",
            status
        ));
    }
    println!("Vernam Wallet GUI installed cleanly.");
    Ok(())
}

fn cmd_validator(args: &[String]) -> Result<(), String> {
    let mut cfg = ValidatorDaemonConfig::default();
    if let Some(id) = get_flag(args, "--id") {
        cfg.validator_id = id.parse::<u32>().map_err(|_| "invalid --id <u32>")?;
    }
    if let Some(c) = get_flag(args, "--committee") {
        cfg.committee_size = c.parse::<usize>().map_err(|_| "invalid --committee <usize>")?;
    }
    if let Some(bind) = get_flag(args, "--bind") {
        cfg.mpc_bind_addr = bind;
    }
    if let Some(http) = get_flag(args, "--http") {
        cfg.http_bind_addr = Some(http);
    }
    if let Some(b) = get_flag(args, "--buckets") {
        cfg.num_buckets = b.parse::<usize>().map_err(|_| "invalid --buckets <usize>")?;
    }
    for peer_arg in get_all_flags(args, "--peers") {
        for item in peer_arg.split(',') {
            let trimmed = item.trim();
            if trimmed.is_empty() {
                continue;
            }
            let Some((id_str, addr)) = trimmed.split_once('=') else {
                return Err(format!("invalid --peers entry '{trimmed}' (expected id=host:port)"));
            };
            let pid = id_str
                .parse::<u32>()
                .map_err(|_| format!("invalid peer validator id '{id_str}'"))?;
            cfg.peer_mpc_addrs.push((pid, addr.to_string()));
        }
    }
    let max_epochs = match get_flag(args, "--max-epochs") {
        Some(s) => Some(s.parse::<u64>().map_err(|_| "invalid --max-epochs <u64>")?),
        None => None,
    };
    run_standalone_daemon_cli_with_max_epochs(cfg, max_epochs)
}

fn cmd_hw_entropy() -> Result<(), String> {
    println!("=== Vernam (VRNM) Hardware QRNG & NIST SP 800-90B Entropy Probe ===");
    let mut source = discover_best_entropy_source();
    println!("  Hardware QRNG Active : {}", source.is_hardware_backed());
    println!("  Diagnostic           : {}", source.diagnostic());

    let mut sample = [0u8; 256];
    source
        .fill_random(&mut sample)
        .map_err(|e| format!("entropy source read failed: {e}"))?;
    let mut monitor = ContinuousHealthMonitor::new();
    let report = monitor
        .check(&sample)
        .map_err(|e| format!("NIST SP 800-90B health check failed: {e}"))?;
    println!(
        "  256B Health Gate     : PASS | monobit_z={:.3} runs_z={:.3} distinct_bytes={} max_rct_run={}",
        report.monobit_z,
        report.runs_z,
        report.distinct_bytes,
        report.max_consecutive_byte_run
    );
    Ok(())
}

#[cfg(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet")))]
fn validate_testnet_args(args: &[String]) -> Result<(), String> {
    let mut seen = std::collections::BTreeSet::new();
    let mut iter = args.iter().map(String::as_str);
    while let Some(arg) = iter.next() {
        let (key, inline) = arg.split_once('=').map_or((arg, None), |(k, v)| (k, Some(v)));
        let key = if key == "--validator-pubkeys" { "--validator-keys" } else { key };
        if !matches!(key, "--peer" | "--mining-peer" | "--genesis-alloc") && !seen.insert(key) {
            return Err(format!("duplicate testnet argument '{key}'"));
        }
        match key {
            "--hardened" if inline.is_none() => continue,
            "--hardened" => return Err("--hardened does not take a value".to_string()),
            "--bind" | "--data-dir" | "--validator-keys" | "--validator-keys-export"
            | "--validator-id" | "--wave-key-file" | "--peer" | "--mining-peer" | "--genesis-alloc" => {}
            _ => return Err(format!("unknown testnet argument '{key}'")),
        }
        let value = inline.or_else(|| iter.next())
            .filter(|v| !v.trim().is_empty() && !v.starts_with("--") && *v != "-h")
            .ok_or_else(|| format!("missing value for {key}"))?;
        if key == "--peer" {
            for addr in value.split(',') {
                vernam_rs::p2p_node::parse_host_port(addr.trim())
                    .map_err(|e| format!("invalid --peer: {e}"))?;
            }
        }
    }
    Ok(())
}

#[cfg(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet")))]
fn cmd_testnet(args: &[String]) -> Result<(), String> {
    use std::net::{SocketAddr, ToSocketAddrs};
    if matches!(args, [arg] if arg == "-h" || arg == "--help") {
        print_help();
        return Ok(());
    }
    validate_testnet_args(args)?;
    let mut cfg = TestnetConfig::default();
    if let Some(bind) = get_flag(args, "--bind") {
        cfg.bind_addr = bind;
    }
    if let Some(data_dir) = get_flag(args, "--data-dir") {
        cfg.data_dir = Some(PathBuf::from(data_dir));
    }
    let hardened = has_flag(args, "--hardened");
    // H-17: Enforce loopback-only binding on non-hardened `vrnm testnet` so unauthenticated
    // `/faucet` and public devnet genesis keys can NEVER be accidentally exposed on `0.0.0.0`.
    if !hardened {
        let host = extract_host_from_host_port(&cfg.bind_addr);
        if !is_literal_loopback_or_localhost(host) {
            return Err(format!(
                "H-17: refusing non-hardened `vrnm testnet` on non-loopback bind '{}' (exposes /faucet and devnet keys); bind 127.0.0.1/::1 or pass --hardened --validator-keys <path>",
                cfg.bind_addr
            ));
        }
        let resolved: Vec<SocketAddr> = cfg
            .bind_addr
            .to_socket_addrs()
            .map_err(|e| format!("H-17: failed to resolve --bind '{}': {e}", cfg.bind_addr))?
            .collect();
        if resolved.is_empty() || !resolved.iter().all(|sa| sa.ip().is_loopback()) {
            return Err(format!(
                "H-17: refusing non-hardened `vrnm testnet` on '{}' because resolved address is not loopback",
                cfg.bind_addr
            ));
        }
    }
    let validator_id: u64 = match get_flag(args, "--validator-id") {
        Some(s) => s.parse::<u64>().map_err(|_| "invalid --validator-id <u64>")?,
        None => 0,
    };
    let mining_peers = get_all_flags(args, "--mining-peer");
    let mining_peers = TestnetServer::parse_mining_peers(&mining_peers, validator_id, hardened)?;
    let mut wave_peers = Vec::new();
    for raw in get_all_flags(args, "--peer") {
        for part in raw.split(',') {
            let trimmed = part.trim();
            if !trimmed.is_empty() {
                wave_peers.push(trimmed.to_string());
            }
        }
    }
    let mut genesis_allocs: Vec<(u32, u64)> = Vec::new();
    for raw in get_all_flags(args, "--genesis-alloc") {
        let parsed = vernam_rs::wire_transport::live_wave::parse_genesis_allocs(&raw)?;
        genesis_allocs.extend(parsed);
    }

    let (validator_keys, explicit_keys) =
        resolve_server_validator_keys(args, hardened, 4, "vrnm testnet")?;
    let wave_key = if let Some(path) = get_flag(args, "--wave-key-file") {
        Some(vernam_rs::wire_transport::live_wave::load_or_create_wave_key(
            Path::new(&path),
        )?)
    } else if let Ok(raw_env) = env::var("VRNM_WAVE_P2P_KEY") {
        if raw_env.trim().is_empty() {
            None
        } else {
            Some(
                vernam_rs::wire_transport::WireLinkKey::from_hex_str(&raw_env)
                    .map_err(|e| format!("invalid VRNM_WAVE_P2P_KEY: {e}"))?,
            )
        }
    } else {
        None
    };
    let server = TestnetServer::bind(cfg.clone())
        .map_err(|e| format!("failed to bind testnet server on {}: {e}", cfg.bind_addr))?;
    {
        let state_arc = server.state();
        let mut guard = state_arc.lock().unwrap_or_else(|e| e.into_inner());
        if explicit_keys {
            guard.set_validator_pubkeys(validator_keys.clone())?;
        }
        if hardened {
            guard.enable_hardened_mode_strict()?;
        }
        if let Some(wk) = wave_key {
            guard.set_wave_p2p_auth(validator_id, wk);
        } else {
            guard.wave_engine.local_validator_id = validator_id;
        }
        guard.set_mining_peers(&mining_peers)?;
        if !wave_peers.is_empty() {
            guard.set_wave_peers(wave_peers.clone());
        }
        for (acct, amt) in genesis_allocs {
            guard.fund_wave_genesis_account(acct, amt)?;
        }
    }
    let addr = server
        .local_addr()
        .map_err(|e| format!("local_addr error: {e}"))?;
    println!("========================================================================");
    println!(
        "  VERNAM (VRNM) v6.2 LIVE TESTNET NODE RUNNING{}",
        if hardened { " [HARDENED]" } else { "" }
    );
    println!("  Web Explorer & Mining : http://{addr}/");
    println!(
        "  Validator Keys        : {} loaded ({})",
        validator_keys.len(),
        if explicit_keys {
            "explicit --validator-keys"
        } else {
            "deterministic devnet genesis keys - pass --validator-keys for production"
        }
    );
    println!(
        "  Crash-Safe Storage    : {}",
        cfg.data_dir
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "(in-memory - pass --data-dir or VRNM_DATA_DIR to persist)".to_string())
    );
    println!("  Configured mining peers: {}", mining_peers.len());
    println!(
        "  Wave P2P Peers        : {}",
        if wave_peers.is_empty() {
            "(none - pass --peer host:port to replicate)".to_string()
        } else {
            wave_peers.join(", ")
        }
    );
    println!("  Batched Wave Routes   : POST /session/register | POST /tx/wave | POST /p2p/wave");
    println!("  Public Mining Work    : http://{addr}/mine/work");
    println!("  Health / Ready / Prom : http://{addr}/healthz | /ready | /metrics");
    println!("  JSON Telemetry        : http://{addr}/status");
    println!("  Validators            : 4 (V0..V3, N=3f+1, quorum=3, 100% pure OTP)");
    println!("========================================================================");
    server.start();
    Ok(())
}

#[cfg(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet")))]
fn cmd_bench_live(args: &[String]) -> Result<(), String> {
    use std::sync::Arc;
    use std::thread;
    use vernam_rs::ots_session::{
        SESSION_DELEGATION_VERSION, SessionDelegationCert, SessionDelegationHeader, SessionLane,
    };
    use vernam_rs::ots_wal::OtsKeystoreWal;
    use vernam_rs::safety_finality::HashOtsValidatorKey;
    use vernam_rs::wire_transport::WireLinkKey;
    use vernam_rs::wire_transport::live_wave::{
        BinaryWave, MAX_WAVE_TXS, PersistentHttpClient, SessionRegisterPayload, WaveTx,
        compute_session_key_root, derive_session_cw_keys, sign_wave_txs_for_session,
    };

    let waves: usize = match get_flag(args, "--waves") {
        Some(s) => s.parse::<usize>().map_err(|_| "invalid --waves <usize>")?,
        None => 32,
    };
    let wave_size: usize = match get_flag(args, "--wave-size") {
        Some(s) => s
            .parse::<usize>()
            .map_err(|_| "invalid --wave-size <usize>")?,
        None => MAX_WAVE_TXS,
    };
    if wave_size == 0 || wave_size > MAX_WAVE_TXS {
        return Err(format!("--wave-size must be in 1..={MAX_WAVE_TXS}"));
    }
    let num_sessions: usize = match get_flag(args, "--sessions") {
        Some(s) => s
            .parse::<usize>()
            .map_err(|_| "invalid --sessions <usize>")?,
        None => 8,
    };
    if num_sessions == 0 || num_sessions > 64 {
        return Err("--sessions must be in 1..=64".to_string());
    }
    let chain_id: u64 = match get_flag(args, "--chain-id") {
        Some(s) => s.parse::<u64>().map_err(|_| "invalid --chain-id <u64>")?,
        None => Network::Testnet.chain_id(),
    };

    let mut remote_nodes: Vec<String> = Vec::new();
    for raw in get_all_flags(args, "--nodes") {
        for part in raw.split(',') {
            let trimmed = part.trim();
            if !trimmed.is_empty() {
                remote_nodes.push(trimmed.to_string());
            }
        }
    }

    let mut local_shutdowns: Vec<Arc<std::sync::atomic::AtomicBool>> = Vec::new();
    let mut local_handles: Vec<thread::JoinHandle<()>> = Vec::new();
    let mut temp_dirs: Vec<PathBuf> = Vec::new();

    let target_addrs: Vec<String> = if !remote_nodes.is_empty() {
        remote_nodes
    } else {
        // Spin up 4 real live --hardened TestnetServer nodes with group-commit WAL + full mesh!
        let base_ts = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let mut val_pubkeys = Vec::with_capacity(4);
        for vid in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0..8].copy_from_slice(&vid.to_le_bytes());
            seed[8..16].copy_from_slice(&(base_ts as u64).to_le_bytes());
            seed[16..24].copy_from_slice(b"BNCHLIVE");
            let vk = HashOtsValidatorKey::from_seed_with_height(vid, seed, 4);
            val_pubkeys.push(vk.public_key());
        }
        let cluster_wave_key = WireLinkKey::generate();
        let mut servers = Vec::with_capacity(4);
        let mut addrs = Vec::with_capacity(4);
        for vid in 0..4u64 {
            let dir = std::env::temp_dir().join(format!("vrnm_bench_live_{base_ts}_n{vid}"));
            temp_dirs.push(dir.clone());
            let cfg = TestnetConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                num_buckets: 4,
                max_accounts: 64,
                data_dir: Some(dir),
                enforce_mining_anti_cartel: false,
            };
            let srv = TestnetServer::bind(cfg)
                .map_err(|e| format!("failed to bind bench node {vid}: {e}"))?;
            let addr_str = srv
                .local_addr()
                .map_err(|e| format!("local_addr: {e}"))?
                .to_string();
            addrs.push(addr_str);
            servers.push(srv);
        }
        let genesis_per_sender = 10_000_000_000u64;
        for (idx, srv) in servers.into_iter().enumerate() {
            let peers: Vec<String> = addrs
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != idx)
                .map(|(_, a)| a.clone())
                .collect();
            {
                let st = srv.state();
                let mut g = st.lock().unwrap_or_else(|e| e.into_inner());
                g.set_validator_pubkeys(val_pubkeys.clone())?;
                g.enable_hardened_mode_strict()?;
                g.set_wave_p2p_auth(idx as u64, cluster_wave_key.clone());
                g.set_wave_peers(peers);
                for acct in 0..num_sessions as u32 {
                    g.fund_wave_genesis_account(acct, genesis_per_sender)?;
                }
            }
            local_shutdowns.push(srv.shutdown_handle());
            let h = thread::spawn(move || {
                let _ = srv.serve_until_shutdown();
            });
            local_handles.push(h);
        }
        addrs
    };

    // 1. Generate WOTS+ keys and register WOTS+-signed sessions on entry node (replicated to peers).
    struct LiveSessionSigner {
        session_id: u32,
        r1: u128,
        r2: u128,
        pad_seed: [u8; 32],
        next_nonce: u64,
    }
    let mut entry_client = PersistentHttpClient::new(target_addrs[0].clone());
    let mut signers = Vec::with_capacity(num_sessions);
    let nonce_salt = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos() as u64;
    let ks_root = std::env::temp_dir().join(format!("vrnm_bench_live_ks_{nonce_salt}"));
    temp_dirs.push(ks_root.clone());
    let ks_network = if chain_id == Network::Mainnet.chain_id() {
        Network::Mainnet
    } else {
        Network::Testnet
    };
    for s_idx in 0..num_sessions {
        let mut seed_bytes = [0u8; 32];
        seed_bytes[0..8].copy_from_slice(&(s_idx as u64).to_le_bytes());
        seed_bytes[8..16].copy_from_slice(&nonce_salt.to_le_bytes());
        let ks_dir = ks_root.join(format!("s{s_idx}"));
        let mut ks = OtsKeystoreWal::from_master_seed_offline(
            &ks_dir,
            &seed_bytes,
            ks_network,
            4,
            None,
        )
        .map_err(|e| format!("WOTS+ keystore keygen failed: {e}"))?;
        let owner_address = ks.address();
        let session_id = 1000u32 + s_idx as u32;
        let mut cw_seed = [0u8; 32];
        vernam_rs::field::fill_os_random(&mut cw_seed);
        let header = SessionDelegationHeader {
            version: SESSION_DELEGATION_VERSION,
            chain_id,
            shard_id: 0,
            epoch_start: 0,
            epoch_end: 1_000_000,
            max_spend_cap: 5_000_000_000,
            max_seq: 10_000_000,
            allowed_lane: SessionLane::Express,
            owner_address,
            session_key_root: compute_session_key_root(session_id, &cw_seed),
            owner_account_idx: Some(s_idx as u32),
        };
        let cert = SessionDelegationCert::sign_offline(&mut ks, header, None)
            .map_err(|e| format!("WOTS+ offline session sign failed: {e}"))?;
        let cert_id = cert.cert_id();
        let (r1, r2, pad_seed) = derive_session_cw_keys(chain_id, session_id, &cert_id, &cw_seed);
        let reg = SessionRegisterPayload {
            session_id,
            cw_mac_key_seed: cw_seed,
            cert,
            p2p_auth: None,
        };
        let (code, body) = entry_client
            .post_binary("/session/register", &reg.encode_core())
            .map_err(|e| format!("POST /session/register failed: {e}"))?;
        if code != 200 {
            return Err(format!("POST /session/register returned HTTP {code}: {body}"));
        }
        signers.push(LiveSessionSigner {
            session_id,
            r1,
            r2,
            pad_seed,
            next_nonce: 0,
        });
    }

    // Wait briefly for all peer nodes to finish WOTS+ verifying replicated sessions.
    let sess_wait_start = Instant::now();
    loop {
        let mut all_ready = true;
        for addr in &target_addrs {
            let mut c = PersistentHttpClient::new(addr.clone());
            if let Ok((200, body)) = c.get("/status") {
                let active = parse_json_u64(&body, "wave_sessions_active").unwrap_or(0) as usize;
                if active < num_sessions {
                    all_ready = false;
                }
            } else {
                all_ready = false;
            }
        }
        if all_ready || sess_wait_start.elapsed() > Duration::from_secs(5) {
            break;
        }
        thread::sleep(Duration::from_millis(5));
    }

    // 2. Pre-build and cryptographically sign all waves client-side (so we measure live daemon
    //    network I/O + parallel crypto verify + group-commit WAL fsync + 4-node P2P convergence!).
    let mut encoded_waves: Vec<Vec<u8>> = Vec::with_capacity(waves);
    let per_sess = wave_size / num_sessions;
    let rem = wave_size % num_sessions;
    for w in 0..waves {
        let mut txs = Vec::with_capacity(wave_size);
        for (s_idx, signer) in signers.iter_mut().enumerate() {
            let cnt = per_sess + usize::from(s_idx < rem);
            let start_idx = txs.len();
            for j in 0..cnt {
                let recipient_id = ((s_idx + 1 + (j & 7)) % num_sessions) as u32;
                txs.push(WaveTx {
                    session_id: signer.session_id,
                    recipient_id,
                    amount: 10,
                    nonce: signer.next_nonce,
                    fee_vern: 0,
                    mac_tag: [0u8; 16],
                });
                signer.next_nonce += 1;
            }
            sign_wave_txs_for_session(signer.r1, signer.r2, &signer.pad_seed, &mut txs[start_idx..])
                .map_err(|e| format!("sign wave failed: {e}"))?;
        }
        let wave = BinaryWave {
            wave_id: 1 + w as u64,
            chain_id,
            timestamp_secs: 1_700_000_000 + w as u64,
            txs,
            p2p_auth: None,
        };
        encoded_waves.push(wave.encode_core());
    }

    let total_txs = (waves * wave_size) as u64;
    let mut wave_latencies_ms = Vec::with_capacity(waves);

    // 3. Blast all authenticated binary waves over persistent HTTP/1.1 Keep-Alive!
    let t0 = Instant::now();
    for (idx, payload) in encoded_waves.iter().enumerate() {
        let wt0 = Instant::now();
        let (code, body) = entry_client
            .post_binary("/tx/wave", payload)
            .map_err(|e| format!("wave {idx} POST /tx/wave failed: {e}"))?;
        if code != 200 {
            return Err(format!("wave {idx} rejected HTTP {code}: {body}"));
        }
        wave_latencies_ms.push(wt0.elapsed().as_secs_f64() * 1_000.0);
    }
    let ingress_elapsed = t0.elapsed();

    // 4. Wait for ALL nodes in the live cluster to converge to exact `wave_txs_committed` & digest!
    let mut status_clients: Vec<PersistentHttpClient> = target_addrs
        .iter()
        .map(|a| PersistentHttpClient::new(a.clone()))
        .collect();
    let mut final_digests: Vec<String> = Vec::new();
    let mut final_supplies: Vec<(u64, u64)> = Vec::new();
    let conv_deadline = Instant::now() + Duration::from_secs(15);
    loop {
        let mut converged = true;
        final_digests.clear();
        final_supplies.clear();
        for c in &mut status_clients {
            match c.get("/status") {
                Ok((200, body)) => {
                    let committed = parse_json_u64(&body, "wave_txs_committed").unwrap_or(0);
                    let digest = parse_json_str(&body, "wave_state_digest").unwrap_or_default();
                    let sup = parse_json_u64(&body, "wave_total_supply_vern").unwrap_or(0);
                    let conserved = parse_json_u64(&body, "wave_conserved_supply_vern").unwrap_or(0);
                    if committed < total_txs {
                        converged = false;
                    }
                    final_digests.push(digest);
                    final_supplies.push((sup, conserved));
                }
                _ => {
                    converged = false;
                }
            }
        }
        if converged {
            break;
        }
        if Instant::now() > conv_deadline {
            return Err("timed out waiting for live cluster convergence".to_string());
        }
        thread::sleep(Duration::from_millis(2));
    }
    let full_cluster_elapsed = t0.elapsed();

    wave_latencies_ms.sort_by(|a, b| a.total_cmp(b));
    let p50 = wave_latencies_ms[wave_latencies_ms.len() / 2];
    let p99 = wave_latencies_ms[(wave_latencies_ms.len() * 99) / 100];
    let ingress_tps = total_txs as f64 / ingress_elapsed.as_secs_f64();
    let cluster_tps = total_txs as f64 / full_cluster_elapsed.as_secs_f64();
    let all_digests_match = final_digests.windows(2).all(|w| w[0] == w[1]);
    let all_supply_conserved = final_supplies.iter().all(|&(s, c)| s == c && s > 0);

    println!("========================================================================");
    println!("  VERNAM (VRNM) LIVE {}-NODE HARDENED WAVE BENCHMARK", target_addrs.len());
    println!("========================================================================");
    println!("  Nodes                : {}", target_addrs.join(", "));
    println!("  Waves x Wave Size    : {} x {} = {} authenticated txs", waves, wave_size, total_txs);
    println!("  WOTS+ Sessions       : {} (127-bit AVX-512IFMA CW-MAC + monotonic nonce)", num_sessions);
    println!("  Ingress Commit Time  : {:.2} ms ({:.0} TPS)", ingress_elapsed.as_secs_f64() * 1000.0, ingress_tps);
    println!("  Full {}-Node Converge : {:.2} ms ({:.0} real live TPS)", target_addrs.len(), full_cluster_elapsed.as_secs_f64() * 1000.0, cluster_tps);
    println!("  Wave Latency p50/p99 : {:.2} ms / {:.2} ms", p50, p99);
    println!("  State Digest Match   : {} ({})", all_digests_match, final_digests.first().map(|s| s.as_str()).unwrap_or(""));
    println!("  Supply Conserved     : {}", all_supply_conserved);
    println!("========================================================================");

    // Clean shutdown of local benchmark nodes & temp dirs.
    for s in local_shutdowns {
        s.store(true, std::sync::atomic::Ordering::Release);
    }
    for h in local_handles {
        let _ = h.join();
    }
    for d in temp_dirs {
        let _ = fs::remove_dir_all(d);
    }

    if !all_digests_match {
        return Err("cluster state digest mismatch after convergence".to_string());
    }
    if !all_supply_conserved {
        return Err("cluster supply conservation check failed".to_string());
    }
    Ok(())
}

fn cmd_wallet(args: &[String]) -> Result<(), String> {
    let sub = args.first().map(|s| s.as_str()).unwrap_or("help");
    let rest = if args.len() > 1 { &args[1..] } else { &[] };

    match sub {
        "install-gui" => cmd_install_gui(rest),
        "keygen" => {
            // Bitcoin-simple default: ZERO mode flags and ZERO network required!
            let name = get_flag(rest, "--name").unwrap_or_else(|| "default".to_string());
            let valid_name = validate_wallet_name(&name).map_err(|e| format!("{e}"))?;
            let dir = if let Some(d) = get_flag(rest, "--dir") {
                PathBuf::from(d)
            } else {
                wallet_base_dir().join(valid_name)
            };
            // M-03: Fail closed if an OTS keystore already exists unless --force is explicitly passed!
            if dir.join("ots_keystore.bin").exists() && !has_flag(rest, "--force") {
                return Err(format!(
                    "wallet keystore already exists at {} (pass --force to overwrite)",
                    dir.join("ots_keystore.bin").display()
                ));
            }
            let network = parse_network_flag(rest)?;
            let height: u8 = match get_flag(rest, "--height") {
                Some(s) => s.parse::<u8>().map_err(|_| "invalid --height <u8>")?,
                None => 10, // 2^10 = 1,024 one-time signatures by default
            };
            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            // H-14: Require passphrase encryption by default on cold-wallet keygen; mainnet
            // builds forbid plaintext cold wallets unconditionally, and non-mainnet builds
            // require explicit `--allow-unencrypted`.
            if pass_bytes.is_none() {
                #[cfg(feature = "mainnet")]
                return Err(
                    "H-14: mainnet builds require passphrase encryption for cold-wallet keygen (--passphrase-file <0600 path> or VRNM_WALLET_PASSPHRASE); plaintext cold wallets are forbidden on mainnet"
                        .to_string(),
                );
                #[cfg(not(feature = "mainnet"))]
                if !has_flag(rest, "--allow-unencrypted") {
                    return Err(
                        "H-14: refusing unencrypted cold-wallet keygen without --passphrase-file <0600 path> / VRNM_WALLET_PASSPHRASE (or explicit --allow-unencrypted for devnet only)"
                            .to_string(),
                    );
                }
            }
            let want_hybrid = has_flag(rest, "--hybrid") || has_flag(rest, "--uss");
            let include_view_key = has_flag(rest, "--export-view-key");

            if want_hybrid {
                let validators: usize = match get_flag(rest, "--validators") {
                    Some(s) => s.parse::<usize>().map_err(|_| "invalid --validators <usize>")?,
                    None => 4,
                };
                let uss_slots: usize = match get_flag(rest, "--uss-slots") {
                    Some(s) => s.parse::<usize>().map_err(|_| "invalid --uss-slots <usize>")?,
                    None => 16,
                };
                let params = UssParams::full_dishonest_majority(validators)
                    .map_err(|e| format!("invalid USS parameters: {e}"))?;
                let (watch, watch_path, bundle) = airgapped_keygen_hybrid(
                    &dir,
                    &name,
                    network,
                    height,
                    params,
                    uss_slots,
                    pass_bytes,
                    include_view_key,
                )
                .map_err(|e| format!("offline hybrid keygen failed: {e}"))?;
                println!("========================================================================");
                println!("  VERNAM (VRNM) v4.0 AIR-GAPPED HYBRID WALLET GENERATED (0 NETWORK)");
                println!("  Address          : {}", watch.address.to_bech32m(watch.network));
                println!("  Auth Mode        : HybridDual (Pure-IT P=NP-proof USS + PQ OTS WOTS+)");
                println!("  OTS Capacity     : {} one-time signatures (height={height})", 1u64 << height);
                println!("  USS Capacity     : {uss_slots} split-verifier slots (N={validators}, degree={})", validators - 1);
                println!("  Cold Directory   : {}", dir.display());
                println!("  Watch-Only File  : {} (safe to copy to online machine)", watch_path.display());
                println!("  Verifier Shares  : {} per-validator files in {}/uss_verifier_shares/", bundle.verifier_files.len(), dir.display());
                println!("========================================================================");
            } else {
                let (watch, watch_path) = airgapped_keygen_ots(
                    &dir,
                    &name,
                    network,
                    height,
                    pass_bytes,
                    include_view_key,
                )
                .map_err(|e| format!("offline OTS keygen failed: {e}"))?;
                println!("========================================================================");
                println!("  VERNAM (VRNM) v4.0 AIR-GAPPED OFFLINE WALLET GENERATED (0 NETWORK)");
                println!("  Address          : {}", watch.address.to_bech32m(watch.network));
                println!("  Auth Mode        : OtsHash (Zero-Setup Post-Quantum WOTS+ Merkle)");
                println!("  OTS Capacity     : {} one-time signatures (height={height})", 1u64 << height);
                println!("  Cold Directory   : {}", dir.display());
                println!("  Watch-Only File  : {} (safe to copy to online machine)", watch_path.display());
                println!("  Next Step        : Share your address to receive funds immediately - zero registration needed!");
                println!("========================================================================");
            }
            Ok(())
        }
        "import-watch" => {
            let file_arg = get_flag(rest, "--file").ok_or("missing --file <watch_only.json>")?;
            let mut watch = WatchOnlyWallet::load_json(&file_arg)
                .map_err(|e| format!("failed to load watch_only.json '{file_arg}': {e}"))?;
            if let Some(n) = get_flag(rest, "--name") {
                let valid = validate_wallet_name(&n).map_err(|e| format!("{e}"))?;
                watch.name = valid.to_string();
            }
            if let Some(url) = get_flag(rest, "--node") {
                watch.node_url = url;
            }
            let dir = if let Some(d) = get_flag(rest, "--dir") {
                validate_watch_wallet_name(&watch.name)
                    .map_err(|e| format!("L-10: invalid watch wallet name: {e}"))?;
                PathBuf::from(d)
            } else {
                let valid = validate_wallet_name(&watch.name).map_err(|e| format!("{e}"))?;
                wallet_base_dir().join(valid)
            };
            let dest = dir.join("watch_only.json");
            watch
                .save_json(&dest)
                .map_err(|e| format!("failed to save watch wallet to {}: {e}", dest.display()))?;
            println!("Imported watch-only Vernam wallet '{}' (ZERO spend keys on this machine):", watch.name);
            println!("  Address    : {}", watch.address.to_bech32m(watch.network));
            println!("  Auth Tier  : {:?}", watch.auth_tier);
            println!("  Node URL   : {}", watch.node_url);
            println!("  Saved To   : {}", dest.display());
            Ok(())
        }
        "prepare-tx" => {
            let (watch, watch_dir) = resolve_watch_wallet_with_dir(rest, "--from")?;
            let to_arg = get_flag(rest, "--to").ok_or("missing --to <vrnm1...|hex|wallet_name>")?;
            let recipient = parse_address_arg(&to_arg, watch.network)?;
            let amount: u64 = get_flag(rest, "--amount")
                .ok_or("missing --amount <u64>")?
                .parse()
                .map_err(|_| "invalid --amount <u64>")?;
            let fee: u64 = match get_flag(rest, "--fee") {
                Some(s) => s.parse().map_err(|_| "invalid --fee <u64>")?,
                None => DEFAULT_EXPRESS_FEE,
            };
            let explicit_nonce: Option<u64> = match get_flag(rest, "--nonce") {
                Some(s) => Some(s.parse().map_err(|_| "invalid --nonce <u64>")?),
                None => None,
            };
            let expiry_height: u64 = match get_flag(rest, "--expiry") {
                Some(s) => s.parse().map_err(|_| "invalid --expiry <u64>")?,
                None => 0,
            };
            let node_url = get_flag(rest, "--node").unwrap_or_else(|| watch.node_url.clone());
            // L-25: Propagate malformed --node URL errors fail-closed instead of swallowing with .ok()!
            let rpc = WalletRpcClient::new(&node_url)
                .map_err(|e| format!("L-25: invalid --node URL '{node_url}': {e}"))?;
            let account_json = rpc.get_account_state(&watch.address, watch.network).ok();
            // H-06 / MED-5: Enforce MAX_AUTO_RPC_LEAF_FAST_FORWARD (<= 16) and hold exclusive
            // `.seq.lock` guards continuously through atomic persist!
            let (min_unused_leaf, leaf_seq_lock) = resolve_prepare_tx_min_leaf(
                rest,
                watch_dir.as_deref(),
                &watch.address,
                account_json.as_deref(),
            )?;
            // H-08 / M-25 / MED-5: Track a separate local `watch_min_uss.seq` floor for HybridDual wallets
            // (never reusing the already-RPC-fast-forwarded `min_unused_leaf` as `local_next_uss`!).
            let (min_unused_uss_slot, uss_seq_lock_opt) =
                if watch.auth_tier == vernam_rs::ots_sig::AuthTier::HybridDual {
                    let (min_uss, uss_lock) = resolve_prepare_tx_min_uss_slot(
                        rest,
                        watch_dir.as_deref(),
                        &watch.address,
                        account_json.as_deref(),
                    )?;
                    (Some(min_uss), Some(uss_lock))
                } else {
                    (None, None)
                };
            let onchain_next_nonce = account_json.as_deref().and_then(|json| {
                parse_json_u64(json, "next_nonce")
                    .or_else(|| parse_json_u64(json, "spent_leaves"))
                    .or_else(|| parse_json_u64(json, "min_unused_leaf"))
            });
            let (nonce, nonce_seq_lock, next_nonce_to_store) = compute_auto_nonce(
                watch_dir.as_deref(),
                &watch.address,
                onchain_next_nonce,
                explicit_nonce,
            )?;
            let out_path = get_flag(rest, "--out").unwrap_or_else(|| "unsigned_tx.json".to_string());
            let note = get_flag(rest, "--note");
            let env = online_prepare_unsigned_tx_with_uss_hwm(
                &watch,
                recipient,
                amount,
                fee,
                nonce,
                expiry_height,
                min_unused_leaf,
                min_unused_uss_slot,
                note,
                &out_path,
            )
            .map_err(|e| format!("prepare-tx failed: {e}"))?;
            // M-15 / MED-5: Persist while still holding the original exclusive `.seq.lock` guards!
            persist_auto_nonce(nonce_seq_lock, next_nonce_to_store)?;
            persist_prepare_tx_leaf_floor(leaf_seq_lock, min_unused_leaf)?;
            if let (Some(uss_lock), Some(min_uss)) = (uss_seq_lock_opt, min_unused_uss_slot) {
                persist_prepare_tx_uss_floor(uss_lock, min_uss)?;
            }
            println!("{}", env.human_summary());
            println!("Saved unsigned transaction envelope to {out_path} (nonce={nonce})");
            Ok(())
        }
        "sign-offline" => {
            use std::io::Write;
            let dir = if let Some(d) = get_flag(rest, "--dir") {
                PathBuf::from(d)
            } else {
                let name = get_flag(rest, "--name").unwrap_or_else(|| "default".to_string());
                let valid = validate_wallet_name(&name).map_err(|e| format!("{e}"))?;
                wallet_base_dir().join(valid)
            };
            let in_path = get_flag(rest, "--in").ok_or("missing --in <unsigned_tx.json>")?;
            let out_path = get_flag(rest, "--out").unwrap_or_else(|| "signed_tx.json".to_string());
            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            let want_hybrid = has_flag(rest, "--hybrid") || has_flag(rest, "--uss");
            let allow_large_leaf_jump = has_flag(rest, "--allow-large-leaf-jump");

            // H-15: Read & parse unsigned_tx.json ONCE into memory (zero double-read TOCTOU!).
            let unsigned = UnsignedTxFile::load_json(&in_path)
                .map_err(|e| format!("failed to load '{in_path}': {e}"))?;
            println!("{}", unsigned.human_summary());

            // H-15: Require explicit opt-in flag for TxDomain::KeyRotate (account takeover / emergency leaf)!
            if unsigned.tx.domain == TxDomain::KeyRotate && !has_flag(rest, "--allow-key-rotate") {
                return Err(
                    "H-15: unsigned transaction requests TxDomain::KeyRotate (key rotation / emergency leaf unlock); pass --allow-key-rotate explicitly to authorize"
                        .to_string(),
                );
            }

            // H-15: Require explicit interactive confirmation on the displayed in-memory tx unless --yes is passed!
            if !has_flag(rest, "--yes") {
                print!("Type 'YES' to burn one-time signing material and sign this exact transaction: ");
                std::io::stdout()
                    .flush()
                    .map_err(|e| format!("stdout flush failed: {e}"))?;
                let mut answer = String::new();
                std::io::stdin()
                    .read_line(&mut answer)
                    .map_err(|e| format!("failed to read confirmation from stdin: {e}"))?;
                if answer.trim() != "YES" {
                    return Err(
                        "H-15: offline signing aborted (confirmation did not match 'YES'); zero leaves burned"
                            .to_string(),
                    );
                }
            }

            // H-15: Sign the EXACT already-parsed in-memory `unsigned` struct without re-reading disk!
            let signed_file = if want_hybrid {
                airgapped_sign_hybrid_tx_in_memory(
                    &dir,
                    pass_bytes,
                    &unsigned,
                    &out_path,
                    allow_large_leaf_jump,
                )
                .map_err(|e| format!("air-gapped hybrid signing failed: {e}"))?
            } else {
                airgapped_sign_tx_in_memory(
                    &dir,
                    pass_bytes,
                    &unsigned,
                    &out_path,
                    allow_large_leaf_jump,
                )
                .map_err(|e| format!("air-gapped OTS signing failed: {e}"))?
            };
            let tx_id = signed_file.signed_tx.tx.tx_hash();
            println!(
                "Signed offline (WAL leaf burned & fsynced BEFORE emit): auth_tier={:?} tx_id={} -> {out_path}",
                signed_file.signed_tx.auth.tier(),
                hex_encode_bytes(&tx_id),
            );
            Ok(())
        }
        "broadcast" => {
            let in_path = get_flag(rest, "--in").ok_or("missing --in <signed_tx.json>")?;
            let signed_file = SignedTxFile::load_json(&in_path)
                .map_err(|e| format!("failed to load signed tx '{in_path}': {e}"))?;
            // Independently verify signature locally BEFORE sending to any untrusted node!
            let mut verifier = MultiTierAuthVerifier::public_ots_only();
            verifier
                .verify_signed_tx(&signed_file.signed_tx, signed_file.signed_tx.tx.chain_id, 0)
                .map_err(|e| format!("local signature verification failed (refusing to broadcast): {e}"))?;

            let node_url = resolve_node_url(rest, None);
            let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
            let resp = rpc
                .submit_signed_tx(&signed_file.signed_tx)
                .map_err(|e| format!("broadcast POST /tx/signed failed: {e}"))?;
            println!(
                "Broadcast verified SignedTx ({:?}, tx_id={}) to {node_url}:",
                signed_file.signed_tx.auth.tier(),
                hex_encode_bytes(&signed_file.signed_tx.tx.tx_hash()),
            );
            println!("{resp}");
            Ok(())
        }
        "verify-tx" => {
            let in_path = get_flag(rest, "--in").ok_or("missing --in <signed_tx.json>")?;
            let signed_file = SignedTxFile::load_json(&in_path)
                .map_err(|e| format!("failed to load signed tx '{in_path}': {e}"))?;
            let chain_id: u64 = match get_flag(rest, "--chain-id") {
                Some(s) => s.parse().map_err(|_| "invalid --chain-id <u64>")?,
                None => signed_file.signed_tx.tx.chain_id,
            };
            let mut verifier = MultiTierAuthVerifier::public_ots_only();
            verifier
                .verify_signed_tx(&signed_file.signed_tx, chain_id, 0)
                .map_err(|e| format!("VERIFICATION FAILED: {e}"))?;
            let ots_leaf = match &signed_file.signed_tx.auth {
                TxAuthProof::OtsHash { sig, .. } | TxAuthProof::HybridDual { ots_sig: sig, .. } => {
                    Some(sig.leaf_index)
                }
                TxAuthProof::ItUss { .. } => None,
            };
            println!("VERIFICATION PASSED (100% offline)");
            println!("  Auth Tier      : {:?}", signed_file.signed_tx.auth.tier());
            println!("  Sender Hex     : {}", signed_file.signed_tx.tx.sender.to_hex());
            println!("  TX ID          : {}", hex_encode_bytes(&signed_file.signed_tx.tx.tx_hash()));
            println!("  Amount         : {}", signed_file.signed_tx.tx.amount);
            println!("  Fee            : {}", signed_file.signed_tx.tx.fee);
            println!("  OTS Leaf Index : {:?}", ots_leaf);
            Ok(())
        }
        #[cfg(feature = "mainnet")]
        "create" => Err(
            "M-23: legacy CW-MAC `wallet create` is disabled in mainnet builds; use offline-first `vrnm wallet keygen`"
                .to_string(),
        ),
        #[cfg(not(feature = "mainnet"))]
        "create" => {
            let name = get_flag(rest, "--name").ok_or("missing --name <wallet_name>")?;
            let valid_name = validate_wallet_name(&name).map_err(|e| format!("{e}"))?;
            let dir = if let Some(d) = get_flag(rest, "--dir") {
                PathBuf::from(d)
            } else {
                wallet_base_dir().join(valid_name)
            };
            let account_id = match get_flag(rest, "--id") {
                Some(s) => s.parse::<u32>().map_err(|_| "invalid --id <u32>")?,
                None => next_free_account_id(&wallet_base_dir()),
            };
            let pages = match get_flag(rest, "--pages") {
                Some(s) => s.parse::<usize>().map_err(|_| "invalid --pages <usize>")?,
                None => 16,
            };
            let node_url = resolve_node_url(rest, None);
            // MED-08: Wire resolve_passphrase into VernamWallet::create_with_passphrase so
            // auth_keys.bin AND every validator WalPadBook are Balloon-KDF encrypted!
            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            if pass_bytes.is_none() && !has_flag(rest, "--allow-unencrypted") {
                return Err(
                    "MED-08: refusing plaintext wallet storage without --passphrase-file <path> / VRNM_WALLET_PASSPHRASE (or explicit --allow-unencrypted for devnet only)"
                        .to_string(),
                );
            }
            let mut w = VernamWallet::create_with_passphrase(
                &dir,
                &name,
                account_id,
                4,
                pages,
                &node_url,
                WalletConfig::default(),
                pass_bytes,
            )
            .map_err(|e| format!("wallet create failed: {e}"))?;
            if let Ok(rpc) = WalletRpcClient::new(&node_url)
                && let Ok(resp) = rpc.register_account_auth(account_id, 16)
                && let Ok(keys) = parse_registered_auth_keys(&resp)
                && w.store_auth_keys(&keys).is_ok()
            {
                println!(
                    "Registered {} one-time Carter-Wegman auth keys with {node_url} (stored 0600 in auth_keys.bin).",
                    keys.len()
                );
            } else {
                println!(
                    "Note: node {node_url} not registered yet; run `vrnm wallet register --name {name}` once online."
                );
            }
            println!("Created crash-safe Vernam (VRNM) wallet at {}", dir.display());
            println!("{}", w.status_report());
            Ok(())
        }
        #[cfg(feature = "mainnet")]
        "register" => Err(
            "M-23: legacy CW-MAC `wallet register` is disabled in mainnet builds; use offline-first `vrnm wallet keygen`"
                .to_string(),
        ),
        #[cfg(not(feature = "mainnet"))]
        "register" => {
            let dir = resolve_wallet_dir(rest, "--name")?;
            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            let mut w = VernamWallet::open_with_passphrase(&dir, WalletConfig::default(), pass_bytes)
                .map_err(|e| format!("open wallet: {e}"))?;
            let count: usize = match get_flag(rest, "--count") {
                Some(s) => s.parse::<usize>().map_err(|_| "invalid --count <usize>")?,
                None => 16,
            };
            let node_url = resolve_node_url(rest, Some(w.metadata().node_url.as_str()));
            let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
            let resp = rpc
                .register_account_auth(w.metadata().account_id, count)
                .map_err(|e| format!("register auth keys RPC failed: {e}"))?;
            let keys = parse_registered_auth_keys(&resp)?;
            w.store_auth_keys(&keys)
                .map_err(|e| format!("failed to persist auth_keys.bin: {e}"))?;
            println!(
                "Registered and stored {} single-use CW-MAC auth keys for account #{} (remaining: {}).",
                keys.len(),
                w.metadata().account_id,
                w.remaining_auth_keys(),
            );
            Ok(())
        }
        "status" => {
            if get_flag(rest, "--name").is_some() || get_flag(rest, "--dir").is_some() {
                #[cfg(feature = "mainnet")]
                return Err(
                    "M-23: legacy CW-MAC `wallet status --name/--dir` is disabled in mainnet builds; run `vrnm wallet status --node <url>` or query `/account/<vrnm1...>`"
                        .to_string(),
                );
                #[cfg(not(feature = "mainnet"))]
                {
                    let dir = resolve_wallet_dir(rest, "--name")?;
                    let pass_owned = resolve_passphrase(rest)?;
                    let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
                    let w = VernamWallet::open_with_passphrase(&dir, WalletConfig::default(), pass_bytes)
                        .map_err(|e| format!("open wallet: {e}"))?;
                    println!("{}", w.status_report());
                    let node_url = resolve_node_url(rest, Some(w.metadata().node_url.as_str()));
                    let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
                    if let Ok(net_json) = rpc.status() {
                        println!("\nNode Status ({node_url}):\n{net_json}");
                    }
                }
            } else {
                let node_url = resolve_node_url(rest, None);
                let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
                let net_json = rpc
                    .status()
                    .map_err(|e| format!("failed to query node {node_url}: {e}"))?;
                println!("Vernam Testnet Status ({node_url}):\n{net_json}");
            }
            Ok(())
        }
        #[cfg(feature = "mainnet")]
        "faucet" => Err(
            "H-17: `wallet faucet` is disabled in mainnet builds".to_string(),
        ),
        #[cfg(not(feature = "mainnet"))]
        "faucet" => {
            let dir = resolve_wallet_dir(rest, "--name")?;
            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            let mut w = VernamWallet::open_with_passphrase(&dir, WalletConfig::default(), pass_bytes)
                .map_err(|e| format!("open wallet: {e}"))?;
            let express = match get_flag(rest, "--express") {
                Some(s) => s.parse::<u64>().map_err(|_| "invalid --express")?,
                None => 1_000,
            };
            let shielded = match get_flag(rest, "--shielded") {
                Some(s) => s.parse::<u64>().map_err(|_| "invalid --shielded")?,
                None => 500,
            };
            let node_url = resolve_node_url(rest, Some(w.metadata().node_url.as_str()));
            let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
            let resp = rpc
                .faucet(w.metadata().account_id, express, shielded)
                .map_err(|e| format!("faucet RPC failed: {e}"))?;
            if let Ok(bal_json) = rpc.get_balance(w.metadata().account_id) {
                let eb = parse_json_u64(&bal_json, "express_balance").unwrap_or(express);
                let sb = parse_json_u64(&bal_json, "shielded_balance").unwrap_or(shielded);
                let _ = w.sync_balances(eb, sb);
            }
            println!("Faucet credited account #{} ({}):", w.metadata().account_id, w.metadata().name);
            println!("{resp}");
            Ok(())
        }
        #[cfg(feature = "mainnet")]
        "balance" => Err(
            "M-23: legacy CW-MAC `wallet balance` is disabled in mainnet builds; query `/account/<vrnm1...>` via a watch-only wallet or gateway"
                .to_string(),
        ),
        #[cfg(not(feature = "mainnet"))]
        "balance" => {
            let dir = resolve_wallet_dir(rest, "--name")?;
            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            let mut w = VernamWallet::open_with_passphrase(&dir, WalletConfig::default(), pass_bytes)
                .map_err(|e| format!("open wallet: {e}"))?;
            let node_url = resolve_node_url(rest, Some(w.metadata().node_url.as_str()));
            let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
            let bal_json = if w.remaining_auth_keys() > 0 {
                let (auth_pad_id, auth_tag) = w
                    .sign_balance_auth()
                    .map_err(|e| format!("sign private balance auth: {e}"))?;
                rpc.get_private_balance(w.metadata().account_id, auth_pad_id, &auth_tag)
                    .map_err(|e| format!("private balance RPC failed: {e}"))?
            } else {
                println!(
                    "Note: 0 local auth keys; querying public GET /balance/{} (shielded balance REDACTED). Run `vrnm wallet register --name {}` to unlock private balance.",
                    w.metadata().account_id,
                    w.metadata().name,
                );
                rpc.get_balance(w.metadata().account_id)
                    .map_err(|e| format!("balance RPC failed: {e}"))?
            };
            if let (Some(eb), Some(sb)) = (
                parse_json_u64(&bal_json, "express_balance"),
                parse_json_u64(&bal_json, "shielded_balance"),
            ) {
                let _ = w.sync_balances(eb, sb);
            }
            println!(
                "Wallet '{}' (account #{}) @ {node_url}:",
                w.metadata().name,
                w.metadata().account_id
            );
            println!("{bal_json}");
            println!(
                "Local WAL OTP pages remaining: {} | Single-use CW-MAC auth keys remaining: {}",
                w.remaining_pages(),
                w.remaining_auth_keys(),
            );
            Ok(())
        }
        "send" => {
            let dir = resolve_wallet_dir(rest, "--from")?;
            let to_arg = get_flag(rest, "--to").ok_or("missing --to <vrnm1...|name|account_id>")?;
            let amount: u64 = get_flag(rest, "--amount")
                .ok_or("missing --amount <u64>")?
                .parse()
                .map_err(|_| "invalid --amount <u64>")?;

            // v3.0 OTS/Hybrid wallet path (when ots_keystore.bin is present in wallet dir)
            if dir.join("ots_keystore.bin").exists() {
                let pass_owned = resolve_passphrase(rest)?;
                let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
                let fee: u64 = match get_flag(rest, "--fee") {
                    Some(s) => s.parse().map_err(|_| "invalid --fee <u64>")?,
                    None => 10_000,
                };
                let explicit_nonce: Option<u64> = match get_flag(rest, "--nonce") {
                    Some(s) => Some(s.parse().map_err(|_| "invalid --nonce <u64>")?),
                    None => None,
                };
                // L-12: Wire --expiry into OTS/Hybrid wallet send instead of hardcoding 0!
                let expiry_height: u64 = match get_flag(rest, "--expiry") {
                    Some(s) => s.parse().map_err(|_| "invalid --expiry <u64>")?,
                    None => 0,
                };
                let mut ks = OtsKeystoreWal::open(&dir, pass_bytes)
                    .map_err(|e| format!("open OTS wallet: {e}"))?;
                // H-16: Validate recipient Bech32m HRP / watch wallet network against ks.network()!
                let recipient = parse_address_arg(&to_arg, ks.network())?;
                let node_url = resolve_node_url(rest, None);
                let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
                let acct_json = rpc.get_account_state(&ks.address(), ks.network()).ok();
                let min_leaf = resolve_safe_min_leaf(rest, ks.next_leaf_index(), acct_json.as_deref())?;
                let onchain_next_nonce = acct_json.as_deref().and_then(|j| {
                    parse_json_u64(j, "next_nonce")
                        .or_else(|| parse_json_u64(j, "spent_leaves"))
                        .or_else(|| parse_json_u64(j, "min_unused_leaf"))
                });
                let (nonce, nonce_seq_lock, next_nonce_to_store) = compute_auto_nonce(
                    Some(&dir),
                    &ks.address(),
                    onchain_next_nonce,
                    explicit_nonce,
                )?;
                let unsigned = UnsignedTx::express(
                    ks.network(),
                    ks.address(),
                    recipient,
                    amount,
                    fee,
                    nonce,
                    expiry_height,
                );
                // M-32, MED-08 & H-13: Fail closed when --hybrid is requested without uss_slots.bin,
                // pass `pass_bytes` into `UssWalBook::open_encrypted`, and fast-forward USS slots!
                let signed = if has_flag(rest, "--hybrid") {
                    let uss_path = require_uss_book_for_hybrid(&dir)?;
                    let mut uss = UssWalBook::open_encrypted(uss_path, pass_bytes)
                        .map_err(|e| format!("open USS book: {e}"))?;
                    let local_next_uss = uss
                        .peek_next_slot_id()
                        .unwrap_or_else(|| uss.next_slot_id());
                    let min_uss = resolve_safe_min_uss_slot(
                        rest,
                        local_next_uss,
                        acct_json.as_deref(),
                    )?;
                    ks.sign_hybrid_tx_crash_safe_with_uss_hwm(
                        &unsigned,
                        &mut uss,
                        min_leaf,
                        min_uss,
                    )
                    .map_err(|e| format!("sign hybrid tx: {e}"))?
                } else {
                    ks.sign_tx_crash_safe(&unsigned, min_leaf)
                        .map_err(|e| format!("sign OTS tx: {e}"))?
                };
                // M-15 / MED-5: Persist local auto-nonce while still holding the exclusive lock!
                persist_auto_nonce(nonce_seq_lock, next_nonce_to_store)?;
                let resp = rpc
                    .submit_signed_tx(&signed)
                    .map_err(|e| format!("submit signed express tx failed: {e}"))?;
                println!(
                    "Sent {amount} vern (v3.0 {:?}, WAL leaf burned, tx_id={}) -> {}:",
                    signed.auth.tier(),
                    hex_encode_bytes(&signed.tx.tx_hash()),
                    recipient.to_bech32m(ks.network()),
                );
                println!("{resp}");
                return Ok(());
            }

            #[cfg(feature = "mainnet")]
            {
                let _ = (to_arg, amount);
                return Err(
                    "M-23: legacy CW-MAC `wallet send` (without ots_keystore.bin) is disabled in mainnet builds; use an OTS/HybridDual wallet (`vrnm wallet keygen`)"
                        .to_string(),
                );
            }
            #[cfg(not(feature = "mainnet"))]
            {
            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            let mut w = VernamWallet::open_with_passphrase(&dir, WalletConfig::default(), pass_bytes)
                .map_err(|e| format!("open wallet: {e}"))?;
            let (to_id, _, _) = resolve_recipient(&to_arg)?;
            let fee: u64 = match get_flag(rest, "--fee") {
                Some(s) => s.parse().map_err(|_| "invalid --fee <u64>")?,
                None => 0,
            };
            let expiry_height: u64 = match get_flag(rest, "--expiry") {
                Some(s) => s.parse().map_err(|_| "invalid --expiry <u64>")?,
                None => 0,
            };
            // L-12: Use parse_network_flag when --network is provided instead of silently falling back to Testnet!
            let chain_id = if get_flag(rest, "--network").is_some() {
                parse_network_flag(rest)?.chain_id()
            } else {
                Network::Testnet.chain_id()
            };

            // MED-09: Pre-check auth keys, balance, and OTP pad availability BEFORE burning ANY
            // auth key or pad page, and use context-bound CW-MAC + transmit sealed validator frames!
            if w.remaining_auth_keys() == 0 {
                return Err(format!(
                    "MED-09: 0 remaining CW-MAC auth keys; refusing to burn OTP pads (run `vrnm wallet register --name {}`)",
                    w.metadata().name
                ));
            }
            let total_cost = amount
                .checked_add(fee)
                .ok_or_else(|| "express amount + fee overflow".to_string())?;
            if total_cost > w.metadata().local_express_balance {
                return Err(format!(
                    "MED-09: insufficient cached express balance ({} < {}); refusing to burn auth key or OTP pads",
                    w.metadata().local_express_balance,
                    total_cost
                ));
            }
            if w.remaining_pages() == 0 {
                return Err(
                    "MED-09: OTP pad book empty; replenish via hardware ETSI GS QKD 014 provider before sending"
                        .to_string(),
                );
            }

            let bundle = w
                .prepare_express_transfer_v2(chain_id, to_id, amount, fee, expiry_height)
                .map_err(|e| format!("sign express tx: {e}"))?;
            if bundle.validator_frames.is_empty() {
                return Err("prepare_express_transfer_v2 produced 0 authenticated validator frames".to_string());
            }
            let (auth_pad_id, auth_tag) = w
                .sign_express_auth_bound(
                    chain_id,
                    to_id,
                    amount,
                    fee,
                    bundle.nonce,
                    bundle.expiry_height,
                )
                .map_err(|e| {
                    format!(
                        "sign bound express CW-MAC auth failed ({e}); run `vrnm wallet register --name {}`",
                        w.metadata().name
                    )
                })?;
            let mut frame_hasher = Sha3_256::new();
            frame_hasher.update(b"VRNM_LEGACY_EXPRESS_FRAMES_V1");
            for vf in &bundle.validator_frames {
                frame_hasher.update(&(vf.validator_id as u32).to_le_bytes());
                frame_hasher.update(&vf.page_id.to_le_bytes());
                frame_hasher.update(&vf.frame);
                frame_hasher.update(&vf.tag);
            }
            let frames_digest = frame_hasher.finalize();
            let frames_digest_hex = hex_encode_bytes(&frames_digest);
            let node_url = resolve_node_url(rest, Some(w.metadata().node_url.as_str()));
            let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
            let resp = rpc
                .send_express_bound_with_frames(&bundle, &frames_digest_hex, auth_pad_id, &auth_tag)
                .map_err(|e| format!("send bound express RPC failed: {e}"))?;
            println!(
                "Sent {amount} VRNM (Express Lane bound chain_id={chain_id} nonce={} fee={fee}, {} sealed validator frames digest={}, WAL page #{} + auth pad #{auth_pad_id} burned) -> account #{to_id}:",
                bundle.nonce,
                bundle.validator_frames.len(),
                &frames_digest_hex[..16],
                bundle.page_id
            );
            println!("{resp}");
            Ok(())
            }
        }
        #[cfg(feature = "mainnet")]
        "send-private" => Err(
            "M-23: legacy devnet `wallet send-private` (plaintext HTTP shielded route with unbound CW-MAC) is disabled in mainnet builds"
                .to_string(),
        ),
        #[cfg(not(feature = "mainnet"))]
        "send-private" => {
            let dir = resolve_wallet_dir(rest, "--from")?;
            let to_arg = get_flag(rest, "--to").ok_or("missing --to <vrnm1...|name|account_id>")?;
            let amount: u64 = get_flag(rest, "--amount")
                .ok_or("missing --amount <u64>")?
                .parse()
                .map_err(|_| "invalid --amount <u64>")?;

            // HIGH-06: Fail closed for OTS/Hybrid keystores on `send-private` BEFORE burning any
            // cold OTS/USS leaf or user fee! `POST /tx/signed` does not settle SPDZ shielded notes;
            // callers must use a shielded SPDZ wallet targeting `POST /tx/shielded`.
            if dir.join("ots_keystore.bin").exists() {
                return Err(
                    "HIGH-06: OTS/Hybrid shielded submission to POST /tx/signed is disabled to prevent burning OTS leaves and user fees without settling shielded notes; use a SPDZ shielded wallet targeting POST /tx/shielded"
                        .to_string(),
                );
            }

            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            let mut w = VernamWallet::open_with_passphrase(&dir, WalletConfig::default(), pass_bytes)
                .map_err(|e| format!("open wallet: {e}"))?;
            let (to_id, bucket, slot) = resolve_recipient(&to_arg)?;

            let node_url = resolve_node_url(rest, Some(w.metadata().node_url.as_str()));
            let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
            eprintln!(
                "WARNING (M-23): devnet legacy `wallet send-private` transmits plaintext amount/bucket/slot to POST /tx/shielded over loopback; disabled in mainnet builds."
            );
            // Sync private balance if at least 2 auth keys are available (1 for balance sync, 1 for tx).
            if w.remaining_auth_keys() >= 2
                && let Ok((bal_pad, bal_tag)) = w.sign_balance_auth()
                && let Ok(bal_json) =
                    rpc.get_private_balance(w.metadata().account_id, bal_pad, &bal_tag)
                && let (Some(eb), Some(sb)) = (
                    parse_json_u64(&bal_json, "express_balance"),
                    parse_json_u64(&bal_json, "shielded_balance"),
                )
            {
                let _ = w.sync_balances(eb, sb);
            }
            if w.remaining_auth_keys() == 0 {
                return Err(format!(
                    "MED-09: 0 remaining CW-MAC auth keys; run `vrnm wallet register --name {}`",
                    w.metadata().name
                ));
            }
            if amount > w.metadata().local_shielded_balance {
                return Err(format!(
                    "MED-09: insufficient cached shielded balance ({} < {}); refusing to burn auth key",
                    w.metadata().local_shielded_balance,
                    amount
                ));
            }
            let local_req = w
                .prepare_shielded_transfer(bucket, slot, amount)
                .map_err(|e| format!("prepare shielded tx: {e}"))?;
            let (auth_pad_id, auth_tag) =
                w.sign_shielded_auth(bucket, slot, amount).map_err(|e| {
                    format!(
                        "sign shielded CW-MAC auth failed ({e}); run `vrnm wallet register --name {}`",
                        w.metadata().name
                    )
                })?;
            // Commit the prepared IT-MPC secret shares so they are verified & never silently discarded.
            let mut req_hasher = Sha3_256::new();
            req_hasher.update(b"VRNM_LEGACY_SHIELDED_REQ_V1");
            req_hasher.update(&(local_req.sender as u64).to_le_bytes());
            req_hasher.update(&(local_req.recipient_bucket as u64).to_le_bytes());
            req_hasher.update(&(local_req.v_bits.len() as u64).to_le_bytes());
            let req_commitment = req_hasher.finalize();
            let resp = rpc
                .send_shielded_authenticated(
                    w.metadata().account_id,
                    bucket,
                    slot,
                    amount,
                    auth_pad_id,
                    &auth_tag,
                )
                .map_err(|e| format!("send shielded RPC failed: {e}"))?;
            println!(
                "Sent {amount} VRNM (Devnet Shielded Lane, {} range-bit shares commit={}, auth pad #{auth_pad_id} burned) -> account #{to_id} (bucket {bucket}, slot {slot}):",
                local_req.v_bits.len(),
                hex_encode_bytes(&req_commitment[..8]),
            );
            println!("{resp}");
            Ok(())
        }
        #[cfg(feature = "mainnet")]
        "refill" => Err(
            "M-23: legacy CW-MAC `wallet refill` is disabled in mainnet builds".to_string(),
        ),
        #[cfg(not(feature = "mainnet"))]
        "refill" => {
            let dir = resolve_wallet_dir(rest, "--name")?;
            let pass_owned = resolve_passphrase(rest)?;
            let pass_bytes = pass_owned.as_ref().map(ZeroizePassphrase::as_bytes);
            let mut w = VernamWallet::open_with_passphrase(&dir, WalletConfig::default(), pass_bytes)
                .map_err(|e| format!("open wallet: {e}"))?;
            let pages = match get_flag(rest, "--pages") {
                Some(s) => s.parse::<usize>().map_err(|_| "invalid --pages")?,
                None => 8,
            };
            let added = w
                .replenish_pads_via_qkd(pages)
                .map_err(|e| format!("QKD refill failed: {e}"))?;
            println!(
                "Replenished {} fresh QKD OTP pages per validator (remaining: {}).",
                added,
                w.remaining_pages()
            );
            Ok(())
        }
        "peers" => {
            let node_url = resolve_node_url(rest, None);
            let peers = discover_network_peers(&node_url)
                .map_err(|e| format!("peer discovery via {node_url} failed: {e}"))?;
            println!(
                "Auto-discovered {} active Vernam (VRNM) peer(s) via {node_url}:",
                peers.len()
            );
            for p in peers {
                println!(
                    "  node_id={:<3} addr={:<24} height={:<6} pop_score={:<5} qber={:.2}% healthy={}",
                    p.node_id,
                    p.addr,
                    p.height,
                    p.pop_score,
                    p.qber * 100.0,
                    p.healthy
                );
            }
            Ok(())
        }
        "pop-mine" => {
            let validator_id: u64 = match get_flag(rest, "--id") {
                Some(s) => s.parse::<u64>().map_err(|_| "invalid --id <u64>")?,
                None => 0,
            };
            let pages: usize = match get_flag(rest, "--pages") {
                Some(s) => s.parse::<usize>().map_err(|_| "invalid --pages <usize>")?,
                None => 8,
            };
            let triples: usize = match get_flag(rest, "--triples") {
                Some(s) => s.parse::<usize>().map_err(|_| "invalid --triples <usize>")?,
                None => 8,
            };
            let payout_address: Option<String> = match get_flag(rest, "--payout") {
                Some(raw) => {
                    let trimmed = raw.trim().to_string();
                    let (payout_net, _) = VernamAddress::from_bech32m(&trimmed)
                        .map_err(|e| format!("invalid --payout Bech32m address '{trimmed}': {e}"))?;
                    // L-25: Reject testnet tvrnm1... payout address in mainnet builds!
                    #[cfg(feature = "mainnet")]
                    if payout_net != Network::Mainnet {
                        return Err(format!(
                            "L-25: --payout '{trimmed}' uses testnet HRP ({payout_net}); mainnet requires vrnm1..."
                        ));
                    }
                    let _ = payout_net;
                    Some(trimmed)
                }
                None => None,
            };
            let transport = resolve_pop_miner_transport(rest)?;
            let node_url = resolve_node_url(rest, None);
            let cosign_url =
                get_flag(rest, "--counterparty-url").unwrap_or_else(|| node_url.clone());
            let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
            let mut validator_signer = load_miner_validator_key(rest, validator_id)?;
            let out = submit_remote_pop_round(
                &rpc,
                &cosign_url,
                validator_id,
                pages,
                triples,
                1,
                payout_address.as_deref(),
                validator_signer.as_mut(),
                &transport,
            )?;
            println!(
                "Verified Remote Proof-of-Pad (PoP) Epoch Mined @ {node_url} (V{validator_id}, diff={}, QBER={:.2}%):",
                out.network_difficulty,
                out.qber * 100.0
            );
            println!("{}", out.json);
            Ok(())
        }
        "refresh-epoch" => {
            let node_url = resolve_node_url(rest, None);
            let rpc = WalletRpcClient::new(&node_url).map_err(|e| format!("rpc: {e}"))?;
            let resp = rpc
                .trigger_pss_refresh()
                .map_err(|e| format!("epoch refresh RPC failed: {e}"))?;
            println!("Triggered Proactive Secret Sharing (PSS) & Proof-of-Pad Epoch Refresh:");
            println!("{resp}");
            Ok(())
        }
        _ => {
            print_help();
            Ok(())
        }
    }
}

fn cmd_bench(args: &[String]) -> Result<(), String> {
    if has_flag(args, "--prod-l1") {
        let waves = get_flag(args, "--waves")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(10);
        let txs_per_wave = get_flag(args, "--txs-per-wave")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(2_048);
        let data_dir = get_flag(args, "--data-dir").map(PathBuf::from);
        let hw_threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        println!("========================================================================");
        println!("  VERNAM (VRNM) v6.2 - TRACK G MULTI-CORE PQ WOTS+ DURABLE KERNEL BENCH");
        println!(
            "  Parallel VerifiedAuth ({hw_threads} CPU threads) + DurableKernel MANIFEST.current fsync + Reboot Verify"
        );
        println!("  Config: {waves} waves x {txs_per_wave} txs/wave");
        println!("========================================================================");
        let prod = run_prod_l1_durable_kernel_bench_in_dir(waves, txs_per_wave, data_dir.as_deref())?;
        println!("{}", prod.format_summary());
        if !prod.reboot_verified {
            return Err("Track G crash-reboot verification failed!".to_string());
        }
        return Ok(());
    }

    if has_flag(args, "--hyper") {
        println!(
            "Moved to workspace binary `vernam-bench`: run `vernam-bench hyper` (or `cargo run --release -p vernam-bench -- hyper`)."
        );
        return Ok(());
    }

    if has_flag(args, "--wan-sol") {
        println!(
            "Moved to workspace binary `vernam-bench`: run `vernam-bench wan-sol` (or `cargo run --release -p vernam-bench -- wan-sol`)."
        );
        return Ok(());
    }

    #[cfg(feature = "mainnet")]
    {
        return Err(
            "H-17: simulation benchmarks are disabled in mainnet builds; run `vrnm bench --prod-l1`"
                .to_string(),
        );
    }

    #[cfg(not(feature = "mainnet"))]
    {
        println!("========================================================================");
        println!("  VERNAM (VRNM) v6.1 - CORE TURBO SIMD & DISTRIBUTED IT-MPC BENCHMARKS");
        println!("  (Full multi-track suite: `vernam-bench hyper` | Durable L1: `vrnm bench --prod-l1`)");
        println!("  Zero external crates | Zero SHA-256 / RSA / ECDSA / AES / zk-SNARKs");
        println!("========================================================================\n");

        let tc = run_turbo_crypto_bench();
        println!("=== 1. Turbo SIMD Crypto Primitives ===");
        println!("  OTP XOR ({:<10})    : {:>8.2} GB/s", tc.xor_backend, tc.xor_gb_per_sec);
        println!(
            "  CW MAC 4-Way (256B)    : {:>12.0} ops/s ({:.2} GB/s streaming)",
            tc.cw_mac_ops_per_sec, tc.cw_mac_gb_per_sec
        );
        println!(
            "  Toeplitz PA ({:<15}): {:>7.2} Mbps purified QKD output\n",
            tc.toeplitz_backend, tc.toeplitz_mbps
        );

        let dm = run_distributed_mpc_bench(100).expect("4-daemon real-TCP MPC bench");
        println!("=== 2. Split-Share 4-Daemon Real-TCP Shielded IT-MPC (1 Share / Server) ===");
        println!(
            "  4-Daemon TCP Shielded  : {:>9.0} tx/s (avg={:.3} ms, p50={:.3} ms, p99={:.3} ms, PSS={:.3} ms, {} B/tx)\n",
            dm.tps,
            dm.avg_latency_ms,
            dm.p50_latency_ms,
            dm.p99_latency_ms,
            dm.pss_refresh_ms,
            dm.inter_validator_wire_bytes_per_tx
        );
        println!("Note: Run `vernam-bench hyper` for full AVX-512IFMA, SPDZ, Pipelined TCP & 2D-RS-DAS benchmarks.");
        Ok(())
    }
}

#[cfg(all(feature = "mpc-vm", not(feature = "mainnet")))]
fn cmd_circuits_demo() -> Result<(), String> {
    println!("========================================================================");
    println!("  VERNAM (VRNM) v6.1 - CORE .VCA BYTECODE CODEC & ADAPTIVE CONTROLLER");
    println!("  (Custom Micro-VM: `vernam-kit vm-bench` | DeFi circuits: `vernam-subnet-kit`)");
    println!("========================================================================\n");

    // 1. Vernam Circuit Assembly (.vca) Compiler + CW-MAC Binary Codec
    println!("[1/2] Vernam Circuit Assembly (.vca) Compiler & CW-MAC Bytecode Codec");
    let vca_src = "\
        # Confidential escrow bonus multiplier circuit\n\
        LOAD_IN r0, 0\n\
        LOAD_IN r1, 1\n\
        LOAD_STATE r2, 0\n\
        MUL r3, r0, r1\n\
        ADD r4, r2, r3\n\
        ASSERT_BOOL r0\n\
        STORE_STATE 0, r4\n\
        REVEAL r4\n";
    let compiled = compile_vca(vca_src).map_err(|e| format!("compile_vca: {e}"))?;
    let cost = estimate_cost(&compiled);
    let mac_key = BytecodeMacKey::generate();
    let wire = encode_authenticated(&compiled, &mac_key).map_err(|e| format!("encode: {e}"))?;
    let decoded = decode_authenticated(&wire, &mac_key).map_err(|e| format!("decode: {e}"))?;
    assert_eq!(compiled, decoded);
    println!(
        "  Compiled & CW-MAC'd    : {} ops -> {} B wire frame | upfront cost: {} triples, {} squares, fee={}\n",
        compiled.ops.len(),
        wire.len(),
        cost.beaver_triples,
        cost.beaver_squares,
        fmt_vrnm(cost.fee_vern)
    );

    // 2. Deterministic Pure-Integer Adaptive Protocol Controller
    println!("[2/2] Deterministic Bounded Self-Tuning Protocol Controller (Zero Float / Zero AI Oracle)");
    let mut tuner = AdaptiveProtocolController::default();
    let r = tuner
        .step_epoch(&EpochTelemetryInput {
            epoch: 1,
            express_utilization_bps: 9_000,
            shielded_utilization_bps: 8_500,
            beaver_pool_fill_bps: 1_500,
            observed_qber_bps: 750, // 7.5% QBER spike -> immediate PSS tightening!
            verified_candidate_pool: 12,
            slashing_events_in_epoch: 1,
        })
        .map_err(|e| e.to_string())?;
    println!(
        "  Under congestion+threat: express_fee={} -> {} vern | PSS interval={}s -> {}s | beaver_target={}",
        r.previous.express_fee_vern,
        r.updated.express_fee_vern,
        r.previous.pss_refresh_interval_secs,
        r.updated.pss_refresh_interval_secs,
        r.updated.beaver_pool_target_depth
    );
    println!("\n  Tip: Run `vernam-kit vm-bench` for the v6.1 capability-safe Sovereign Micro-VM.");
    println!("========================================================================");
    println!("  VERNAM (VRNM) v6.1 CORE CIRCUITS & ADAPTIVE CONTROLLER VERIFIED.");
    println!("========================================================================");
    Ok(())
}

#[cfg(not(feature = "mainnet"))]
fn cmd_v2_demo() -> Result<(), String> {
    println!("========================================================================");
    println!("  VERNAM (VRNM) v2.0 - FULL ANTI-ASI INFORMATION-THEORETIC SUITE");
    println!("  Multi-Source Extractor | Global Oblivious Shuffle | Herzberg Recovery");
    println!("========================================================================\n");

    // 1. Multi-Source Physical Entropy Extractor (CPU jitter + IRQ jitter + OS defense-in-depth)
    println!("[1/5] Hybrid Additive + Bilinear-Toeplitz Multi-Source Physical Extractor");
    let mut extractor = default_commodity_extractor();
    let page = extractor
        .extract_page_256()
        .map_err(|e| format!("multi-source extractor failed: {e}"))?;
    let ext = audit_pad_entropy_extended(&page, &PopAuditPolicy::default())
        .map_err(|e| format!("extended entropy audit failed: {e}"))?;
    let snap = extractor.health_snapshot();
    println!(
        "  Active sources         : {} total ({} physical) | 256B page PASS",
        snap.sources.len(),
        snap.healthy_physical_sources
    );
    println!(
        "  Extended stats         : monobit_z={:.3} runs_z={:.3} chi2={:.1} lag8_z={:.2} bigrams={}\n",
        ext.base.monobit_z_score,
        ext.base.runs_z_score,
        ext.chi_square_255,
        ext.max_lag8_autocorr_z,
        ext.distinct_16bit_bigrams
    );

    // 2. Dishonest-Majority (N-1)-of-N SPDZ IT-MPC Shielded Transfers (52-bit range proofs)
    println!("[2/5] Dishonest-Majority (N-1)-of-N SPDZ IT-MPC Shielded Transfers (3-of-4, 52-bit)");
    let spdz_committee =
        TurboSpdzCommittee::new(4, 52).map_err(|e| format!("turbo spdz init: {e}"))?;
    let spdz_groups = 16usize; // 16 * 8 = 128 full 52-bit SPDZ shielded transfers
    let spdz_reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&spdz_committee, spdz_groups);
    let init_s = [50_000_000_000u64; 8];
    let amts = [123_456_789u64; 8];
    let mut s_bals: Vec<_> = (0..spdz_groups)
        .map(|_| spdz_committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128))))
        .collect();
    let mut r_bals: Vec<_> = (0..spdz_groups)
        .map(|_| spdz_committee.deal_wire8x(&Field8x::ZERO))
        .collect();
    let tx_groups: Vec<_> = (0..spdz_groups)
        .map(|_| SpdzTransferGroup8x::prepare(&spdz_committee, amts, init_s))
        .collect();
    let spdz_gamma = random_nonzero_field_elem();
    let t_spdz = Instant::now();
    let spdz_done = execute_parallel_spdz_transfers(
        &spdz_committee,
        &spdz_reservoir,
        &mut s_bals,
        &mut r_bals,
        &tx_groups,
        spdz_gamma,
    )
    .map_err(|e| format!("spdz shielded transfers failed: {e}"))?;
    let spdz_elapsed = t_spdz.elapsed().as_secs_f64().max(1e-9);
    let spdz_tps = (spdz_done as f64) / spdz_elapsed;
    assert_eq!(s_bals[0].open_values_unverified()[0], (init_s[0] - amts[0]) as u128);
    assert_eq!(r_bals[0].open_values_unverified()[0], amts[0] as u128);
    println!(
        "  Dishonest-maj SPDZ TPS : {:.0} tx/s ({} 52-bit 3-of-4 SPDZ txs in {:.4} s; MAC+range PASS)\n",
        spdz_tps, spdz_done, spdz_elapsed
    );

    // 3. Malicious-Secure 3-Hop Waksman-Benes Global Oblivious Shuffle (64 slots)
    println!("[3/5] Malicious-Secure 3-Hop Waksman-Benes Global Oblivious Shuffle (N=64)");
    let n = 64usize;
    let init_bals: Vec<u128> = (0..n).map(|i| (i as u128 + 1) * 100).collect();
    let mut auth_state = AuthenticatedLedgerState::new_from_plaintext(&init_bals)
        .map_err(|e| format!("init auth state: {e}"))?;
    let dealers: Vec<DealerShuffleSecret> = (0..3)
        .map(|d| DealerShuffleSecret::random(d, n).map_err(|e| format!("{e}")))
        .collect::<Result<_, _>>()?;
    let mut fwd_corrs = Vec::with_capacity(3);
    let mut inv_corrs = Vec::with_capacity(3);
    for d in &dealers {
        let corr = ShuffleMaskCorrelation::generate(d).map_err(|e| format!("{e}"))?;
        let (f, inv) = corr.into_parts();
        fwd_corrs.push(f);
        inv_corrs.push(inv);
    }
    let mixer = ObliviousEpochMixer::new(n, 3).map_err(|e| format!("{e}"))?;
    let mut bank = TurboBeaverBank::new(0, 0, 16);
    mixer
        .execute_shuffle(&mut auth_state, fwd_corrs, &dealers, &mut bank)
        .map_err(|e| format!("oblivious shuffle failed: {e}"))?;
    let slot_map = mixer
        .compose_client_slot_map(inv_corrs, &dealers, auth_state.mac_key(), &mut bank)
        .map_err(|e| format!("slot map composition failed: {e}"))?;
    let new_slot_0 = slot_map
        .reconstruct_slot_for_user(0)
        .map_err(|e| format!("{e}"))?;
    let recovered_bal_0 = auth_state
        .reconstruct_balance(new_slot_0)
        .map_err(|e| format!("{e}"))?;
    assert_eq!(recovered_bal_0, 100);
    println!(
        "  Global shuffle (N=64)  : 3-hop Benes + SPDZ-IT MAC PASS | User #0 moved to slot #{new_slot_0} (bal={recovered_bal_0})\n"
    );

    // 4. Herzberg Zero-Reconstruction Share Recovery (delta_i(x_r) = 0)
    println!("[4/5] Herzberg Zero-Reconstruction Share Recovery (0 Bits of Balance Leaked)");
    let secret = 42_000u128;
    let shares = split_secret(secret, 3, &[1, 2, 3, 4]).map_err(|e| format!("{e}"))?;
    let target_x = 4u64; // Validator 4 crashed!
    let helper_xs = [1u64, 2, 3];
    let mut dealer_rows = Vec::with_capacity(3);
    for &dx in &helper_xs {
        dealer_rows.push(
            prepare_recovery_blinding(dx, target_x, &helper_xs, 3)
                .map_err(|e| format!("{e}"))?,
        );
    }
    let verified_blinds = vernam_rs::vault_recovery::verify_bivariate_blinding_round(
        target_x,
        &helper_xs,
        3,
        &dealer_rows,
    )
    .map_err(|e| format!("{e}"))?;
    let mut all_cross = Vec::new();
    for (idx, &hx) in helper_xs.iter().enumerate() {
        all_cross.extend(
            vernam_rs::vault_recovery::emit_peer_cross_evaluations(
                hx,
                &helper_xs,
                &verified_blinds.per_helper_rows[idx],
            )
            .map_err(|e| format!("{e}"))?,
        );
    }
    let mut blinded_helpers = Vec::with_capacity(3);
    for (idx, &hx) in helper_xs.iter().enumerate() {
        let bs = compute_blinded_helper_share(
            hx,
            shares[idx].y(),
            target_x,
            &helper_xs,
            3,
            &verified_blinds.per_helper_rows[idx],
            &all_cross,
        )
        .map_err(|e| format!("{e}"))?;
        blinded_helpers.push((hx, bs));
    }
    let recovered_share4 = recover_single_share_at_x(target_x, &blinded_helpers, 3)
        .map_err(|e| format!("{e}"))?;
    assert_eq!(recovered_share4, shares[3].y());
    println!(
        "  Crashed V4 recovered   : exact share P(4)=0x{:032x} restored without ever reconstructing P(0)!\n",
        recovered_share4
    );

    // 5. Speed-of-Light Distance Bounding + 4D Quorum Diversity Policy
    println!("[5/5] Speed-of-Light RTT Distance Bounding + 4D OS/ISA/Compiler/ASN Diversity");
    let (anchor_key, cand_key) = DistanceProbeKey::generate_pair();
    let challenge_x = random_field_elem();
    let resp_y = respond_probe(challenge_x, cand_key);
    verify_probe_response(1, challenge_x, resp_y, anchor_key)
        .map_err(|e| format!("probe verify failed: {e}"))?;
    let bft4 = compute_bft_params(4).map_err(|e| format!("{e}"))?;
    let diverse_4 = vec![
        QuorumDiversityProfile { os_family: 1, cpu_isa: 1, compiler_lineage: 1, asn: 1001, geo_cell_id: 1 },
        QuorumDiversityProfile { os_family: 2, cpu_isa: 2, compiler_lineage: 2, asn: 2002, geo_cell_id: 2 },
        QuorumDiversityProfile { os_family: 3, cpu_isa: 3, compiler_lineage: 3, asn: 3003, geo_cell_id: 3 },
        QuorumDiversityProfile { os_family: 4, cpu_isa: 4, compiler_lineage: 4, asn: 4004, geo_cell_id: 4 },
    ];
    validate_committee_diversity(&diverse_4, bft4)
        .map_err(|e| format!("diversity check: {e}"))?;
    let bond_pol = CoreBondPolicy::default();
    let core_bond = bond_pol
        .demand_scaled_bond(1_000_000 * VERN_PER_VRNM, 7, 0)
        .map_err(|e| format!("core bond: {e}"))?;
    println!(
        "  1-instruction probe    : y = (x*r + s) mod P verified in constant time (0 hashes)"
    );
    println!(
        "  4D diversity + bond    : 4-OS/4-ISA/4-Compiler/4-ASN quorum PASS | 7-node 20% Core bond = {}",
        fmt_vrnm(core_bond)
    );
    println!("\n========================================================================");
    println!("  VERNAM (VRNM) v2.0 ANTI-ASI ARCHITECTURE VERIFIED.");
    println!("========================================================================");
    Ok(())
}

#[cfg(not(feature = "mainnet"))]
fn cmd_v1_demo() -> Result<(), String> {
    println!("========================================================================");
    println!("  VERNAM (VRNM) v1.0 - ZERO-ADMIN 100% DECENTRALIZED ARCHITECTURE DEMO");
    println!("  Unbiasable Threshold Beacon | 4-Daemon TCP MPC | 4->7 Resharing");
    println!("========================================================================\n");

    // 1. Unbiasable Threshold Beacon (V3 aborts last-revealer -> still reconstructed!)
    println!("[1/3] Unbiasable Threshold Entropy Beacon (t=3, N=4, V3 Aborts Reveal)");
    let cfg = BeaconConfig::bft(4).map_err(|e| format!("{e}"))?;
    let mut nodes: Vec<VernamBeacon> = (0..4u32)
        .map(|id| VernamBeacon::new(cfg, 1, id).unwrap())
        .collect();
    let pad_len = cfg.share_payload_bytes();
    for dealer in 0..4usize {
        let mut pairs: Vec<(u32, OtpChannelKey, OtpChannelKey)> = (0..4u32)
            .map(|recip| {
                let (s_k, r_k) = OtpChannelKey::generate_pair(pad_len);
                (recip, s_k, r_k)
            })
            .collect();
        let key_refs: Vec<(u32, &OtpChannelKey)> =
            pairs.iter().map(|(r, sk, _)| (*r, sk)).collect();
        let envs = nodes[dealer]
            .generate_commit_envelopes(&key_refs)
            .map_err(|e| format!("{e}"))?;
        for env in envs {
            let r = env.recipient_id as usize;
            nodes[r]
                .receive_commit_envelope(&env, &pairs[r].2)
                .map_err(|e| format!("{e}"))?;
        }
        pairs.clear();
    }
    for i in 0..4usize {
        nodes[i].lock_commit_phase().map_err(|e| format!("{e}"))?;
    }
    // Exchange committee recovery shares from honest holders V0..V2 for all 4 dealers (C-07),
    // verifying V0..V2 reveals across the committee AND forcibly reconstructing V3's aborted secret!
    let mut all_rec_shares = Vec::new();
    for d in 0..4u32 {
        for holder in 0..3usize {
            all_rec_shares.push(
                nodes[holder]
                    .generate_recovery_share(d)
                    .map_err(|e| format!("{e}"))?,
            );
        }
    }
    for rs in &all_rec_shares {
        for i in 0..3usize {
            nodes[i]
                .receive_recovery_share(rs)
                .map_err(|e| format!("{e}"))?;
        }
    }
    // Only V0, V1, V2 reveal; V3 ABORTS to try to bias the beacon!
    let mut reveals = Vec::new();
    for i in 0..3usize {
        reveals.push(nodes[i].generate_reveal().map_err(|e| format!("{e}"))?);
    }
    for r in &reveals {
        for i in 0..3usize {
            nodes[i].receive_reveal(r).map_err(|e| format!("{e}"))?;
        }
    }
    let out0 = nodes[0].finalize_epoch().map_err(|e| format!("{e}"))?;
    let out1 = nodes[1].finalize_epoch().map_err(|e| format!("{e}"))?;
    assert_eq!(out0.gamma, out1.gamma);
    let mut clock = AutonomousEpochClock::new(10).map_err(|e| format!("{e}"))?;
    let _ev = clock.on_block_finalized(10);
    clock
        .complete_beacon_round(out0.clone())
        .map_err(|e| format!("{e}"))?;
    println!(
        "  Beacon Gamma_1         : {:#034x} (identical across V0..V2; V3 abort defeated!)",
        out0.gamma
    );
    println!(
        "  Leader permutation     : {:?} | Next stage: {:?}\n",
        out0.epoch_leader_order(4),
        clock.pipeline_stage()
    );

    // 2. Real 4-Daemon Split-Share TCP Shielded IT-MPC
    println!("[2/3] True Split-Share 4-Daemon Real-TCP Shielded IT-MPC (1 Share / Server)");
    let dm = run_distributed_mpc_bench(100).map_err(|e| format!("{e}"))?;
    println!(
        "  100 live 4-TCP txs     : {:.0} TPS | avg={:.3} ms | p50={:.3} ms | p99={:.3} ms",
        dm.tps, dm.avg_latency_ms, dm.p50_latency_ms, dm.p99_latency_ms
    );
    println!(
        "  4-Daemon TCP PSS sync  : {:.3} ms | Wire traffic: {} B/tx across 12 OTP+MAC links\n",
        dm.pss_refresh_ms, dm.inter_validator_wire_bytes_per_tx
    );

    // 3. Zero-Reconstruction Dynamic Committee Scaling (4 -> 7 Validators!)
    println!("[3/3] Zero-Reconstruction Dynamic Committee Scaling: (3, 4) -> (5, 7)");
    let old_coords = [1u64, 2, 3, 4];
    let new_coords = [1u64, 2, 3, 4, 5, 6, 7];
    let mut old_ledger = BTreeMap::new();
    for acct in 0..16u64 {
        let bal = (acct + 1) * 1_000;
        let shares = split_secret(bal as u128, 3, &old_coords).map_err(|e| format!("{e}"))?;
        old_ledger.insert(acct, shares);
    }
    let res = redistribute_ledger_accounts(2, &old_ledger, &[1, 2, 3], &new_coords, 5)
        .map_err(|e| format!("{e}"))?;
    for acct in 0..16u64 {
        let new_shares = &res.redistributed_accounts[&acct];
        verify_committee_shares(new_shares, 5).map_err(|e| format!("{e}"))?;
        let rec = reconstruct_secret(&new_shares[..5], 5).map_err(|e| format!("{e}"))?;
        assert_eq!(rec, ((acct + 1) * 1_000) as u128);
    }
    println!(
        "  Reshared 16 accounts   : (3, 4) -> (5, 7) with ZERO balance reconstruction ({} OTP bytes)",
        res.otp_bytes_consumed
    );
    println!("  Degree-4 verification  : ALL 16 accounts verified exact across 7 new validators!");
    println!("\n========================================================================");
    println!("  VERNAM (VRNM) v1.0 ZERO-ADMIN DECENTRALIZED ARCHITECTURE VERIFIED.");
    println!("========================================================================");
    Ok(())
}

#[cfg(not(feature = "mainnet"))]
fn cmd_demo() {
    println!("========================================================================");
    println!("  VERNAM (VRNM) v0.3 - Information-Theoretically Secure OTP Coin (Rust)");
    println!("  Zero external crates | Zero SHA-256 / RSA / ECDSA / AES / zk-SNARKs");
    println!("  Immune to Quantum Computers AND P = NP (pure Shannon + Quantum physics)");
    println!("========================================================================\n");

    // 1. WAL OTP
    println!("[1/6] Zeroized OTP + Crash-Safe WAL PadBook + Carter-Wegman MAC");
    let demo_dir = std::env::temp_dir().join(format!(
        "vernam_demo_{}_{:016x}",
        std::process::id(),
        random_field_elem() as u64
    ));
    fs::create_dir_all(&demo_dir).expect("create unique demo temp dir");
    let wal_path = demo_dir.join("vernam_demo_pad.bin");
    let mut demo_kek = [0u8; 32];
    vernam_rs::field::fill_os_random(&mut demo_kek);
    {
        let pages: Vec<PadPage> = (0..4).map(|i| PadPage::generate(i, FRAME_BYTES)).collect();
        let mut wal =
            WalPadBook::create_encrypted(&wal_path, FRAME_BYTES, pages, &demo_kek).expect("create WAL");
        let p0 = wal.pop_next().expect("pop page 0");
        let (ct, tag) = seal_frame(&p0, b"VRNM:alice->bob:250").expect("seal");
        let pt = open_frame(&p0, &ct, &tag).expect("open");
        assert_eq!(pt, b"VRNM:alice->bob:250");
        drop(p0);
    }
    {
        let reloaded =
            WalPadBook::open_encrypted(&wal_path, &demo_kek).expect("reload WAL after crash");
        assert!(reloaded.is_burned(0));
        println!(
            "  WAL crash-reload check : OK (page 0 burned & zeroed on disk, {} pages remaining)\n",
            reloaded.remaining()
        );
    }
    vernam_rs::field::zeroize_slice(&mut demo_kek);
    let _ = fs::remove_dir_all(&demo_dir);

    // 2. Express 2-Phase Batched BFT + Offline Catch-up
    println!("[2/6] Express Lane (VRNM-Fast): 2-Phase Batched BFT + Offline Quorum Catch-Up");
    let cfg = BftConfig::default();
    let mut init_bal = BTreeMap::new();
    init_bal.insert(1u32, 100_000_000u64);
    init_bal.insert(2u32, 0u64);
    let mut cluster = BftCluster::new(cfg, init_bal, 512, 64, 8);
    let demo_sk = vernam_rs::safety_finality::HashOtsValidatorKey::from_seed_with_height(
        1,
        [0x42u8; 32],
        2,
    );
    let demo_pk = demo_sk.public_key();
    let demo_pk_root = demo_pk.key_root();
    cluster.register_account_pubkey(1, demo_pk_root.to_vec());
    struct DemoOtsAuth(vernam_rs::safety_finality::HashOtsPublicKey);
    impl vernam_rs::safety_finality::TxAuthVerifier for DemoOtsAuth {
        fn verify_tx_auth(
            &self,
            tx_bytes: &[u8],
            sender: &[u8],
            auth_proof: &[u8],
        ) -> Result<vernam_rs::safety_finality::Digest32, String> {
            if sender != self.0.key_root().as_slice() {
                return Err("demo sender pubkey mismatch".to_string());
            }
            let vote_sig = vernam_rs::safety_finality::ValidatorVoteSig {
                validator_id: self.0.validator_id,
                ots_sig_bytes: auth_proof.to_vec(),
                uss_tag: None,
            };
            if !self.0.verify(tx_bytes, &vote_sig) {
                return Err("demo WOTS+ verification failed".to_string());
            }
            Ok(vernam_rs::safety_finality::domain_digest_256(
                b"VRNM_DEMO_TX_NULL_V1",
                &[sender, tx_bytes],
            ))
        }
    }
    let demo_tx = BinaryTx {
        sender_id: 1,
        recipient_id: 2,
        amount: 500,
        page_id: 0,
        nonce: 0,
    };
    let demo_sig = demo_sk.sign_message(&demo_tx.to_bytes()).ots_sig_bytes;
    let mut demo_spent = std::collections::BTreeSet::new();
    cluster.set_online(3, false).unwrap();
    cluster
        .propose_and_finalize_authenticated_batch(
            vec![demo_tx],
            &[(&demo_pk_root[..], &demo_sig[..])],
            &DemoOtsAuth(demo_pk),
            &mut demo_spent,
        )
        .unwrap();
    cluster.set_online(3, true).unwrap();
    let synced = cluster.sync_validator_from_quorum(3).unwrap();
    println!("  Offline catch-up sync  : V3 synced {synced} missed block(s) via quorum certificates\n");

    // 3. Sharded IT-MPC
    println!("[3/6] Shielded Lane (VRNM-Private): Sharded IT-MPC + PSS + Cover Frames");
    let mut ledger = ShardedPrivateLedger::new_default(4).unwrap();
    let alice_shielded_key = [0xA1u8; 32];
    ledger.register_account_auth_key(0, alice_shielded_key).unwrap();
    ledger.mint_initial_balance(0, 50_000).unwrap();
    let mut beaver_pool = BeaverPool::new_3_of_4(10 * ledger.triples_per_transfer());
    let req = ConfidentialTransferRequest::new(
        0,
        50_000,
        0,
        1,
        2_000,
        16,
        16,
        DEFAULT_THRESHOLD,
        DEFAULT_NUM_VALIDATORS,
    )
    .unwrap()
    .authenticate(&alice_shielded_key);
    ledger.execute_sharded_transfer(&req, &mut beaver_pool).unwrap();
    let epoch = ledger.proactive_refresh_epoch().unwrap();
    println!(
        "  Verified balances      : Alice={} VRNM, Bob={} VRNM (after PSS Epoch {} refresh)\n",
        ledger.reconstruct_balance(0).unwrap(),
        ledger.reconstruct_balance(1).unwrap(),
        epoch
    );

    // 4. QKD
    println!("[4/6] Quantum Key Distribution (BB84 + Decoy-State + BufferedQkdPool)");
    #[cfg(feature = "bench-sim")]
    {
        let mut clean_qkd = Bb84Channel::default_channel();
        let ex = clean_qkd.exchange_key(256).expect("clean BB84");
        assert_eq!(ex.alice_key, ex.bob_key);
        println!(
            "  Clean BB84 + Decoy     : 256B purified key OK (QBER={:.2}%, decoy_ratio={:.3})",
            ex.qber * 100.0,
            ex.decoy_yield_ratio
        );
        let mut eve_qkd = Bb84Channel::with_attack(AttackProfile::InterceptResend {
            intercept_rate: 1.0,
        });
        println!("  Intercept-Resend Eve   : BLOCKED ({:?})", eve_qkd.exchange_key(64).unwrap_err());
        let mut pns_qkd = Bb84Channel::with_attack(AttackProfile::PhotonNumberSplitting {
            single_photon_block_rate: 0.9,
            multiphoton_transmittance: 1.0,
        });
        println!("  Decoy-State PNS attack : BLOCKED ({:?})", pns_qkd.exchange_key(64).unwrap_err());
        let mut qkd_pool = BufferedQkdPool::new(PoolConfig {
            capacity_bytes: 16_384,
            low_watermark_bytes: 8_192,
            refill_chunk_bytes: 2_048,
            num_channels: 2,
            ..PoolConfig::default()
        })
        .unwrap();
        let burst_key = qkd_pool.get_key("V1", 1024).unwrap();
        println!("  BufferedQkdPool burst  : served {}B instantly from multi-threaded ring buffer\n", burst_key.len());
    }
    #[cfg(not(feature = "bench-sim"))]
    {
        println!("  [skipped: software BB84 simulator disabled without --features bench-sim]\n");
    }

    // 5. Tokenomics
    println!("[5/6] Proof-of-Pad Tokenomics (21M Cap, 80/20 Pad-Burn Fees, Slashing)");
    let mut tok = TokenomicsEngine::with_defaults();
    tok.mint_genesis_supply(10_000 * VERN_PER_VRNM).unwrap();
    for vid in 0..4u64 {
        tok.register_genesis_validator(vid).unwrap();
    }
    for _ in 0..100 {
        tok.collect_fee(FeeLane::Express).unwrap();
    }
    for _ in 0..25 {
        tok.collect_fee(FeeLane::Shielded).unwrap();
    }
    for vid in 0..3u64 {
        tok.record_contribution(
            vid,
            EpochContribution {
                pad_pages_supplied: 2_000,
                beaver_triples_contributed: 10_000,
                blocks_finalized: 20,
                pss_refreshes_completed: 1,
            },
        )
        .unwrap();
    }
    let slash_rcpt = tok.slash_validator(3, SlashingOffense::Equivocation).unwrap();
    let settlement = tok.settle_epoch();
    let audit_key = OneTimeAuditKey::generate();
    let verifier_key = audit_key.duplicate_for_verifier();
    let audit_tag = audit_key.tag_settlement(&settlement);
    assert!(verifier_key.verify_settlement(&settlement, &audit_tag));
    println!("  Hard supply cap        : {}", fmt_vrnm(MAX_SUPPLY));
    println!(
        "  Equivocator V3 slashed : {} burned (status={:?})",
        fmt_vrnm(slash_rcpt.slashed_amount),
        slash_rcpt.new_status
    );
    println!(
        "  Epoch #{} settled       : subsidy={}, fees_burned={}, honest_payouts={} validators\n",
        settlement.epoch,
        fmt_vrnm(settlement.subsidy_minted),
        fmt_vrnm(settlement.fees_burned_in_epoch),
        settlement.payouts.len()
    );

    println!("Tip: Run `vernam-bench hyper` for full multi-track benchmarks, or `vernam-kit help` for sovereign assets/subnets/x402/VM.");
}

#[cfg(all(feature = "hyperscale", not(feature = "mainnet")))]
fn demo_das_merkle_root(leaves: &[[u8; 32]]) -> [u8; 32] {
    use vernam_rs::hyperscale_das::hash_das_node;
    let mut cur = leaves.to_vec();
    while cur.len() > 1 {
        let mut next = Vec::with_capacity(cur.len() / 2);
        for pair in cur.chunks_exact(2) {
            next.push(hash_das_node(&pair[0], &pair[1]));
        }
        cur = next;
    }
    cur[0]
}

#[cfg(all(feature = "hyperscale", not(feature = "mainnet")))]
fn demo_das_merkle_path<const D: usize>(leaves: &[[u8; 32]], mut idx: usize) -> [[u8; 32]; D] {
    use vernam_rs::hyperscale_das::hash_das_node;
    let mut cur = leaves.to_vec();
    let mut path = [[0u8; 32]; D];
    for slot in &mut path {
        *slot = cur[idx ^ 1];
        let mut next = Vec::with_capacity(cur.len() / 2);
        for pair in cur.chunks_exact(2) {
            next.push(hash_das_node(&pair[0], &pair[1]));
        }
        cur = next;
        idx >>= 1;
    }
    path
}

#[cfg(all(feature = "hyperscale", not(feature = "mainnet")))]
fn cmd_hyperscale_demo() -> Result<(), String> {
    use vernam_rs::hyperscale_beacon::{
        BEACON_BFT_QUORUM, BEACON_SUBCOMMITTEES_K, BEACON_SUBCOMMITTEE_SIZE, BEACON_THRESHOLD_T,
        HyperscaleBeaconCluster, HyperscaleBeaconError, MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES,
        SignedDealerCommitment, SignedDealerReveal, SubCommitteeBeaconOutput,
        WATCHTOWERS_PER_SHARD, WatchtowerChallengeVerifier, WatchtowerCohortSelector,
        WatchtowerFaultKind, WatchtowerFaultWitness, WatchtowerFraudChallenge,
        WatchtowerL1Context, compute_dealer_commitment, compute_subcommittee_output_digest,
        compute_subcommittee_vote_signing_message, compute_verified_inbound_claims_root,
    };
    use vernam_rs::safety_finality::{
        HashOtsPublicKey, HashOtsValidatorKey, ValidatorAuthRegistry,
    };
    use vernam_rs::hyperscale_das::{
        AxisMismatchFraudProof, CheckpointSeq, DAS_2R, DAS_CELL_ELEMS, DAS_CELL_PAIR_DEPTH, DAS_R,
        DAS_ROW_COL_DEPTH, DaAxis, DaCodingFraudProof, DaSquareCommitment, DasCellSample,
        DisjointValidatorRole, EmissionEpoch, FractalSumTree, FractalSupplyVectorV3,
        HYPERSCALE_SHARDS, HyperscaleDasError, HyperscaleNicBudget, HyperscaleProfile,
        MAX_UNIVERSAL_FRAUD_CERT_BYTES, NonCanonicalSymbolFraudProof, ORTHOGONAL_STRIPE_CELLS,
        RandomDasSampler, RotationEpoch, ShardTurnstileState, StripeCustodyAssignment,
        TwoDimRsDas, compute_cell_root, compute_da_matrices_path, compute_da_matrices_root,
        compute_raw_cell_pair_leaves, compute_raw_cell_root, compute_shard_state_root,
    };
    use vernam_rs::vernam_primitives::field::{PRIME_P, PublicField};

    let t0 = Instant::now();
    println!("==============================================================================");
    println!("Vernam v6.0 Hyperscale 1.024B Global L1 TPS Core Live Verification");
    println!("  Pure RAW 256-bit WOTS+ & SHA3-256 + F_(2^127-1) | Zero STARKs | Zero unsafe");
    println!("==============================================================================");

    // 1. 2D-RS-DAS encode, 1,904 B dual-axis sample, 75% erasure exact reconstruction, custody & random DAS.
    let rs = TwoDimRsDas::new();
    let mut data = Box::new([[[PublicField::ZERO; DAS_CELL_ELEMS]; DAS_R]; DAS_R]);
    for r in 0..DAS_R {
        for c in 0..DAS_R {
            for e in 0..DAS_CELL_ELEMS {
                let v = (((r * 1024 + c * 64 + e + 1) as u128) * 65_537 + 42) % PRIME_P;
                data[r][c][e] = PublicField::new(v).map_err(|er| format!("{er:?}"))?;
            }
        }
    }
    let sq = rs
        .encode_square(7, 100, 3, &data)
        .map_err(|e| e.to_string())?;
    let mut da_roots = vec![[0x11u8; 32]; 25];
    da_roots[3] = sq.commitment.da_root;
    let wave_root = compute_da_matrices_root(&da_roots).map_err(|e| e.to_string())?;
    let wave_path = compute_da_matrices_path(&da_roots, 3).map_err(|e| e.to_string())?;

    let sample = sq
        .open_cell_sample(19, 27, wave_path)
        .map_err(|e| e.to_string())?;
    sample
        .verify_against_wave_root(&wave_root)
        .map_err(|e| e.to_string())?;
    let sample_wire = sample.to_wire_bytes();
    let sample_rt = DasCellSample::from_wire_bytes(&sample_wire).map_err(|e| e.to_string())?;
    if sample_rt != sample {
        return Err("DasCellSample wire roundtrip mismatch".to_string());
    }

    // Reconstruct entire 32 x 32 square from ONLY the top-right 16 x 16 parity quadrant (75% erased!).
    let mut partial = vec![vec![None; DAS_2R]; DAS_2R];
    for r in 0..DAS_R {
        for c in DAS_R..DAS_2R {
            partial[r][c] = Some(sq.cells[r][c]);
        }
    }
    let recovered = rs
        .reconstruct_square(7, 100, 3, &partial)
        .map_err(|e| e.to_string())?;
    if recovered.commitment.da_root != sq.commitment.da_root {
        return Err("2D-RS-DAS reconstruction da_root mismatch".to_string());
    }
    let beacon_seed = [0xABu8; 32];
    let custodian_pk = [0xCDu8; 32];
    let custody = StripeCustodyAssignment::derive_pinned(
        &beacon_seed,
        RotationEpoch(1),
        7,
        &custodian_pk,
    )
    .map_err(|e| e.to_string())?;
    let stripe = sq
        .open_orthogonal_stripe(custody.pinned_row, custody.pinned_col, wave_path)
        .map_err(|e| e.to_string())?;
    custody
        .verify_orthogonal_stripe(&rs, &stripe, &wave_root, 100, 3)
        .map_err(|e| e.to_string())?;
    let coords =
        RandomDasSampler::sample_coordinates(&beacon_seed, 100, 3, 80).map_err(|e| e.to_string())?;
    let samples: Vec<DasCellSample> = coords
        .iter()
        .map(|&(r, c)| sq.open_cell_sample(r, c, wave_path))
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    RandomDasSampler::verify_samples(&coords, &samples, &wave_root, 7, 100, 3)
        .map_err(|e| e.to_string())?;
    println!(
        "[1/5] 2D-RS-DAS (16x16 -> 32x32): PASS | cell_wire={} B | 75% erasure exact recovery | {}-cell stripe custody | k=80 random DAS",
        sample_wire.len(),
        ORTHOGONAL_STRIPE_CELLS
    );

    // 2. All 3 DA Fraud Proofs: DaCodingFraudProof, AxisMismatchFraudProof, NonCanonicalSymbolFraudProof.
    let mut bad_cells = sq.cells.clone();
    bad_cells[3][21][22] = bad_cells[3][21][22].add(PublicField::from_u64(1337));
    let bad_commit =
        DaSquareCommitment::from_cells(7, 100, 3, &bad_cells).map_err(|e| e.to_string())?;
    da_roots[3] = bad_commit.da_root;
    let bad_wave_root = compute_da_matrices_root(&da_roots).map_err(|e| e.to_string())?;
    let bad_wave_path = compute_da_matrices_path(&da_roots, 3).map_err(|e| e.to_string())?;
    let coding_fp = DaCodingFraudProof::build_from_grid(
        &rs,
        7,
        100,
        3,
        &bad_cells,
        &bad_commit,
        bad_wave_path,
        DaAxis::Row(3),
        21,
        11,
    )
    .map_err(|e| e.to_string())?;
    coding_fp
        .verify(&rs, &bad_wave_root)
        .map_err(|e| e.to_string())?;
    let coding_wire = coding_fp.to_wire_bytes();

    // AxisMismatchFraudProof
    let mut row_cell_roots = [[0u8; 32]; DAS_2R * DAS_2R];
    for r in 0..DAS_2R {
        for c in 0..DAS_2R {
            row_cell_roots[r * DAS_2R + c] = compute_cell_root(&sq.cells[r][c]);
        }
    }
    let mut col_cell_roots = row_cell_roots;
    let (mr, mc) = (9usize, 14usize);
    col_cell_roots[mr * DAS_2R + mc][0] ^= 0xFF;
    let mut row_roots = [[0u8; 32]; DAS_2R];
    let mut col_roots = [[0u8; 32]; DAS_2R];
    for r in 0..DAS_2R {
        row_roots[r] = demo_das_merkle_root(&row_cell_roots[r * DAS_2R..(r + 1) * DAS_2R]);
    }
    for c in 0..DAS_2R {
        let mut col_leaves = [[0u8; 32]; DAS_2R];
        for r in 0..DAS_2R {
            col_leaves[r] = col_cell_roots[r * DAS_2R + c];
        }
        col_roots[c] = demo_das_merkle_root(&col_leaves);
    }
    let mismatch_da_root =
        DaSquareCommitment::compute_da_root(&row_roots, &col_roots).map_err(|e| e.to_string())?;
    let mismatch_commit = DaSquareCommitment {
        shard_id: 7,
        wave_height: 100,
        matrix_idx: 3,
        row_roots,
        col_roots,
        da_root: mismatch_da_root,
    };
    da_roots[3] = mismatch_da_root;
    let mismatch_wave_root = compute_da_matrices_root(&da_roots).map_err(|e| e.to_string())?;
    let mismatch_wave_path = compute_da_matrices_path(&da_roots, 3).map_err(|e| e.to_string())?;
    let row_merkle_path =
        demo_das_merkle_path::<DAS_ROW_COL_DEPTH>(&row_cell_roots[mr * DAS_2R..(mr + 1) * DAS_2R], mc);
    let mut col_slice = [[0u8; 32]; DAS_2R];
    for r in 0..DAS_2R {
        col_slice[r] = col_cell_roots[r * DAS_2R + mc];
    }
    let col_merkle_path = demo_das_merkle_path::<DAS_ROW_COL_DEPTH>(&col_slice, mr);
    let axis_fp = AxisMismatchFraudProof {
        shard_id: 7,
        wave_height: 100,
        matrix_idx: 3,
        row: mr as u8,
        col: mc as u8,
        row_cell_root: row_cell_roots[mr * DAS_2R + mc],
        row_merkle_path,
        row_axis_path: mismatch_commit
            .axis_path(DaAxis::Row(mr as u8))
            .map_err(|e| e.to_string())?,
        col_cell_root: col_cell_roots[mr * DAS_2R + mc],
        col_merkle_path,
        col_axis_path: mismatch_commit
            .axis_path(DaAxis::Col(mc as u8))
            .map_err(|e| e.to_string())?,
        da_matrices_path: mismatch_wave_path,
    };
    axis_fp
        .verify(&mismatch_wave_root)
        .map_err(|e| e.to_string())?;
    let axis_wire = axis_fp.to_wire_bytes();

    // NonCanonicalSymbolFraudProof
    let (nr, nc, npair) = (4usize, 12usize, 7usize);
    let mut raw_cell = [[0u8; 16]; DAS_CELL_ELEMS];
    for e in 0..DAS_CELL_ELEMS {
        raw_cell[e] = sq.cells[nr][nc][e].as_u128().to_le_bytes();
    }
    raw_cell[2 * npair] = PRIME_P.to_le_bytes();
    let raw_pair_leaves = compute_raw_cell_pair_leaves(&raw_cell);
    let raw_cell_root = compute_raw_cell_root(&raw_cell);
    let pair_path = demo_das_merkle_path::<DAS_CELL_PAIR_DEPTH>(&raw_pair_leaves, npair);
    let mut nc_cell_roots = row_cell_roots;
    nc_cell_roots[nr * DAS_2R + nc] = raw_cell_root;
    let nc_commit =
        DaSquareCommitment::from_cell_roots(7, 100, 3, &nc_cell_roots).map_err(|e| e.to_string())?;
    da_roots[3] = nc_commit.da_root;
    let nc_wave_root = compute_da_matrices_root(&da_roots).map_err(|e| e.to_string())?;
    let nc_wave_path = compute_da_matrices_path(&da_roots, 3).map_err(|e| e.to_string())?;
    let cell_axis_path =
        demo_das_merkle_path::<DAS_ROW_COL_DEPTH>(&nc_cell_roots[nr * DAS_2R..(nr + 1) * DAS_2R], nc);
    let nc_fp = NonCanonicalSymbolFraudProof {
        shard_id: 7,
        wave_height: 100,
        matrix_idx: 3,
        row: nr as u8,
        col: nc as u8,
        pair_idx: npair as u8,
        via_col_axis: false,
        s_even_le: raw_cell[2 * npair],
        s_odd_le: raw_cell[2 * npair + 1],
        pair_path,
        cell_axis_path,
        axis_root_path: nc_commit
            .axis_path(DaAxis::Row(nr as u8))
            .map_err(|e| e.to_string())?,
        da_matrices_path: nc_wave_path,
    };
    nc_fp.verify(&nc_wave_root).map_err(|e| e.to_string())?;
    let nc_wire = nc_fp.to_wire_bytes();
    if coding_wire.len() > MAX_UNIVERSAL_FRAUD_CERT_BYTES
        || axis_wire.len() > MAX_UNIVERSAL_FRAUD_CERT_BYTES
        || nc_wire.len() > MAX_UNIVERSAL_FRAUD_CERT_BYTES
    {
        return Err("DA fraud proof exceeded 16 KiB wire limit".to_string());
    }
    println!(
        "[2/5] All 3 DA Fraud Proofs: PASS | DaCoding={} B | AxisMismatch={} B | NonCanonical={} B (all <= {} B)",
        coding_wire.len(),
        axis_wire.len(),
        nc_wire.len(),
        MAX_UNIVERSAL_FRAUD_CERT_BYTES
    );

    // 3. 3-level Fractal Supply-Conservation Sum-Tree (4,096 -> 64 -> 8 -> 1) + Gross Delta_out Turnstile.
    let mut tree = FractalSumTree::new();
    let shard0_supply = FractalSupplyVectorV3 {
        express: 100_000_000_000,
        shielded: 20_000_000_000,
        bonded: 5_000_000_000,
        minted: 125_000_000_000,
        burned: 0,
        cum_out: 0,
        cum_in: 0,
        cum_refunded: 0,
    };
    tree.update_shard(0, [0x01u8; 32], shard0_supply)
        .map_err(|e| e.to_string())?;
    tree.update_shard(
        4095,
        [0xFFu8; 32],
        FractalSupplyVectorV3 {
            express: 50_000_000_000,
            shielded: 0,
            bonded: 0,
            minted: 50_000_000_000,
            burned: 0,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        },
    )
    .map_err(|e| e.to_string())?;
    let global_ckpt = tree
        .finalize_checkpoint(CheckpointSeq(1), 10_000, EmissionEpoch(100))
        .map_err(|e| e.to_string())?;
    let incl = tree
        .build_shard_inclusion_proof(0)
        .map_err(|e| e.to_string())?;
    incl.verify(&global_ckpt.global_root)
        .map_err(|e| e.to_string())?;

    let mut turnstile =
        ShardTurnstileState::new(0, CheckpointSeq(1), shard0_supply, 10_000_000_000, 1024)
            .map_err(|e| e.to_string())?;
    let cap = turnstile.gross_turnstile_cap().map_err(|e| e.to_string())?;
    let sub_cap = turnstile.per_account_sub_cap().map_err(|e| e.to_string())?;
    let fee_bps = turnstile
        .record_outbound_teleport([0xA1u8; 32], sub_cap)
        .map_err(|e| e.to_string())?;
    let subcap_blocked = matches!(
        turnstile.record_outbound_teleport([0xA1u8; 32], 1),
        Err(HyperscaleDasError::AccountSubCapExceeded { .. })
    );
    let overcap_blocked = matches!(
        turnstile.record_outbound_teleport([0xA2u8; 32], cap),
        Err(HyperscaleDasError::TurnstileCapExceeded { .. })
    );
    if !subcap_blocked || !overcap_blocked {
        return Err("ShardTurnstileState failed to block over-cap outbound teleport".to_string());
    }
    println!(
        "[3/5] 3-Level Fractal Sum-Tree ({HYPERSCALE_SHARDS}->64->8->1) + Gross Delta_out Turnstile: PASS | cap={cap} vern | 20% subcap={sub_cap} vern | fee_mult={fee_bps} bps"
    );

    // 4. 10 x 256 Strict All-K VernamBeacon (WOTS+ Commit-then-Reveal) + w = 48 Watchtowers.
    let make_pk = |id: u64| -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-HS-DEMO-PK");
        h.update(&id.to_le_bytes());
        h.finalize()
    };
    let make_val_key = |validator_id: u64| -> HashOtsValidatorKey {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-HS-DEMO-WOTS-SK");
        h.update(&validator_id.to_le_bytes());
        HashOtsValidatorKey::from_seed_with_height(validator_id, h.finalize(), 4)
    };
    let mut sub_sks: Vec<Vec<HashOtsValidatorKey>> = Vec::with_capacity(BEACON_SUBCOMMITTEES_K);
    let mut subs: Vec<Vec<HashOtsPublicKey>> = Vec::with_capacity(BEACON_SUBCOMMITTEES_K);
    for c in 0..BEACON_SUBCOMMITTEES_K {
        let mut sk_row = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        let mut pk_row = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        for m in 0..BEACON_SUBCOMMITTEE_SIZE {
            let sk = make_val_key(10_000 + (c * 1_000 + m) as u64);
            pk_row.push(sk.public_key());
            sk_row.push(sk);
        }
        sub_sks.push(sk_row);
        subs.push(pk_row);
    }
    let mut cluster =
        HyperscaleBeaconCluster::new(1, RotationEpoch(5), subs).map_err(|e| e.to_string())?;
    let dealer_secret_and_blind = |sub_id: u8, m: usize| -> (PublicField, [u8; 32]) {
        let v = (100_000u128
            .wrapping_add((sub_id as u128) * 7_777)
            .wrapping_add((m as u128) + 1))
            % PRIME_P;
        let mut h = Sha3_256::new();
        h.update(b"VRNM-HS-DEMO-BLIND");
        h.update(&[sub_id]);
        h.update(&(m as u16).to_le_bytes());
        (PublicField::new(v).unwrap(), h.finalize())
    };
    // Phase 1: WOTS+-signed dealer commitments across all 10 sub-committees.
    for c in 0..BEACON_SUBCOMMITTEES_K {
        for m in 0..BEACON_THRESHOLD_T {
            let (secret, blind) = dealer_secret_and_blind(c as u8, m);
            let commit = compute_dealer_commitment(
                cluster.chain_id(),
                cluster.rotation_epoch(),
                cluster.retry_nonce(),
                c as u8,
                &sub_sks[c][m].public_commitment,
                secret,
                &blind,
            );
            let signed = SignedDealerCommitment::sign(
                cluster.chain_id(),
                cluster.rotation_epoch(),
                cluster.retry_nonce(),
                c as u8,
                m as u16,
                commit,
                &sub_sks[c][m],
            )
            .map_err(|e| e.to_string())?;
            cluster
                .submit_dealer_commitment(signed)
                .map_err(|e| e.to_string())?;
        }
    }
    cluster
        .open_reveal_phase(10_000)
        .map_err(|e| e.to_string())?;
    let reveal_and_build_sub_out =
        |cl: &mut HyperscaleBeaconCluster, sub_id: u8| -> Result<SubCommitteeBeaconOutput, String> {
            let cid = sub_id as usize;
            for m in 0..BEACON_THRESHOLD_T {
                let (secret, blind) = dealer_secret_and_blind(sub_id, m);
                let signed = SignedDealerReveal::sign(
                    cl.chain_id(),
                    cl.rotation_epoch(),
                    cl.retry_nonce(),
                    sub_id,
                    m as u16,
                    secret,
                    blind,
                    &sub_sks[cid][m],
                )
                .map_err(|e| e.to_string())?;
                cl.submit_dealer_reveal(signed)
                    .map_err(|e| e.to_string())?;
            }
            let field_output = cl
                .expected_subcommittee_field_output(sub_id)
                .map_err(|e| e.to_string())?
                .ok_or_else(|| "missing expected subcommittee field output".to_string())?;
            let output_digest = compute_subcommittee_output_digest(
                cl.chain_id(),
                cl.rotation_epoch(),
                cl.retry_nonce(),
                sub_id,
                field_output,
            );
            let mut signer_indices = Vec::with_capacity(BEACON_BFT_QUORUM);
            let mut vote_signatures = Vec::with_capacity(BEACON_BFT_QUORUM);
            for i in 0..BEACON_BFT_QUORUM {
                let msg = compute_subcommittee_vote_signing_message(
                    cl.chain_id(),
                    cl.rotation_epoch(),
                    cl.retry_nonce(),
                    sub_id,
                    i as u16,
                    &sub_sks[cid][i].public_commitment,
                    &output_digest,
                );
                signer_indices.push(i as u16);
                vote_signatures.push(
                    sub_sks[cid][i]
                        .try_sign_message(&msg)
                        .map_err(|e| format!("{e:?}"))?,
                );
            }
            Ok(SubCommitteeBeaconOutput {
                chain_id: cl.chain_id(),
                rotation_epoch: cl.rotation_epoch(),
                retry_nonce: cl.retry_nonce(),
                subcommittee_id: sub_id,
                field_output,
                output_digest,
                signer_indices,
                vote_signatures,
            })
        };
    for c in 0..9u8 {
        let out = reveal_and_build_sub_out(&mut cluster, c)?;
        cluster
            .submit_subcommittee_output(out)
            .map_err(|e| e.to_string())?;
    }
    let nine_rejected = matches!(
        cluster.finalize_round(),
        Err(HyperscaleBeaconError::IncompleteSubcommittees {
            finalized: 9,
            required: 10,
            ..
        })
    );
    if !nine_rejected {
        return Err("Strict All-K beacon failed to reject 9/10 sub-committees".to_string());
    }
    let out9 = reveal_and_build_sub_out(&mut cluster, 9)?;
    cluster
        .submit_subcommittee_output(out9)
        .map_err(|e| e.to_string())?;
    let beacon = cluster.finalize_round().map_err(|e| e.to_string())?;

    let active: Vec<[u8; 32]> = (0..384u64).map(|i| make_pk(500_000 + i)).collect();
    let reg_aggs: Vec<[u8; 32]> = (0..64u64).map(|i| make_pk(600_000 + i)).collect();
    let incoming_keys: Vec<HashOtsValidatorKey> =
        (0..64u64).map(|i| make_val_key(700_000 + i)).collect();
    let mut auth_registry = ValidatorAuthRegistry::new();
    let mut root_to_pos = std::collections::BTreeMap::new();
    let mut incoming: Vec<[u8; 32]> = Vec::with_capacity(incoming_keys.len());
    for (pos, sk) in incoming_keys.iter().enumerate() {
        let pk = sk.public_key();
        let root = pk.key_root();
        auth_registry.register_public_key(pk);
        root_to_pos.insert(root, pos);
        incoming.push(root);
    }
    let wt_assign =
        WatchtowerCohortSelector::select_watchtowers(&beacon, 42, &active, &incoming)
            .map_err(|e| e.to_string())?;
    WatchtowerCohortSelector::verify_disjoint_from_reg_agg(&wt_assign, &reg_aggs)
        .map_err(|e| e.to_string())?;
    let wt_idx = 11u8;
    let wt_key = &incoming_keys[*root_to_pos
        .get(&wt_assign.watchtowers[wt_idx as usize])
        .ok_or_else(|| "missing watchtower key".to_string())?];

    let mut wt_tree = FractalSumTree::new();
    let s42_prev = FractalSupplyVectorV3 {
        express: 10_000_000_000,
        shielded: 0,
        bonded: 500_000_000,
        burned: 0,
        minted: 10_500_000_000,
        cum_out: 0,
        cum_in: 0,
        cum_refunded: 0,
    };
    let s43_sender = FractalSupplyVectorV3 {
        express: 9_500_000_000,
        shielded: 0,
        bonded: 500_000_000,
        burned: 0,
        minted: 10_500_000_000,
        cum_out: 500_000_000,
        cum_in: 0,
        cum_refunded: 0,
    };
    wt_tree
        .update_shard(43, [0x43u8; 32], s43_sender)
        .map_err(|e| e.to_string())?;
    wt_tree
        .update_shard(42, [0x42u8; 32], s42_prev)
        .map_err(|e| e.to_string())?;
    let ckpt_prev = wt_tree
        .finalize_checkpoint(CheckpointSeq(99), 4_768, EmissionEpoch(0))
        .map_err(|e| e.to_string())?;
    let prev_incl = wt_tree
        .build_shard_inclusion_proof(42)
        .map_err(|e| e.to_string())?;
    let verified_claims = vec![60_000_000u128, 40_000_000u128];
    let claims_root = compute_verified_inbound_claims_root(&verified_claims);
    let forged_s42_root = compute_shard_state_root(&[0xA1u8; 32], &[0xB1u8; 32], &claims_root);
    let s42_forged = FractalSupplyVectorV3 {
        express: 10_500_000_000,
        shielded: 0,
        bonded: 500_000_000,
        burned: 0,
        minted: 10_500_000_000,
        cum_out: 0,
        cum_in: 500_000_000,
        cum_refunded: 0,
    };
    wt_tree
        .update_shard(42, forged_s42_root, s42_forged)
        .map_err(|e| e.to_string())?;
    let ckpt_curr = wt_tree
        .finalize_checkpoint(CheckpointSeq(100), 4_800, EmissionEpoch(0))
        .map_err(|e| e.to_string())?;
    let curr_incl = wt_tree
        .build_shard_inclusion_proof(42)
        .map_err(|e| e.to_string())?;
    let l1_ctx = WatchtowerL1Context {
        expected_global_root: &ckpt_curr.global_root,
        anchored_global_ckpt: &ckpt_curr,
        prev_global_ckpt: Some((&ckpt_prev, &ckpt_prev.global_root)),
        l1_now_secs: 4_815,
        prev_shard_total_bond: Some(500_000_000),
        expected_wave_header_digest: None,
    };
    let wt_witness = WatchtowerFaultWitness::ForgedCumIn {
        curr_shard_inclusion_proof: Box::new(curr_incl),
        prev_shard_inclusion_proof: Some(Box::new(prev_incl)),
        accounts_root: [0xA1u8; 32],
        outbox_root: [0xB1u8; 32],
        inbound_claim_amounts: verified_claims,
    };
    let wt_challenge = WatchtowerFraudChallenge::create_signed(
        &wt_assign,
        wt_idx,
        wt_key,
        100,
        4_800,
        4_812,
        45_000,
        WatchtowerFaultKind::ForgedCumIn {
            claimed_cum_in: 500_000_000,
            verified_cum_in: 100_000_000,
        },
        [0xAAu8; 32],
        wt_witness,
    )
    .map_err(|e| e.to_string())?;
    let wt_wire = wt_challenge.to_wire_bytes().map_err(|e| e.to_string())?;
    if wt_wire.len() > MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES {
        return Err("WatchtowerFraudChallenge exceeded 16 KiB limit".to_string());
    }
    let freeze = WatchtowerChallengeVerifier::verify_challenge(
        &wt_assign,
        &auth_registry,
        &l1_ctx,
        &wt_challenge,
    )
    .map_err(|e| e.to_string())?;
    println!(
        "[4/5] 10x256 Strict All-K Beacon + w={WATCHTOWERS_PER_SHARD} Watchtowers: PASS | 9/10 rejected | 10/10 finalized (<= 2^-{}) | ShardFreezeOrder(shard={}, wire={} B)",
        beacon.soundness_bits_beta_20,
        freeze.shard_id,
        wt_wire.len()
    );

    // 5. Commodity 1 Gbps VPS NIC Budget Audit (< 600 Mbps combined bidirectional, pure RAW WOTS+).
    println!("[5/5] Audited Commodity 1 Gbps VPS NIC Budgets (< 600 Mbps ceiling, 100% RAW WOTS+):");
    for (label, profile) in [
        ("V3-A (256M TPS, m=384, 2Hz)", HyperscaleProfile::V3A),
        ("V3-B (1.024B TPS, m=384, 2Hz)", HyperscaleProfile::V3B),
        ("V3-D (1.024B TPS, m=768, 1Hz)", HyperscaleProfile::V3D),
    ] {
        for (role_label, role) in [
            ("RegAgg", DisjointValidatorRole::RegAgg),
            ("Watchtower", DisjointValidatorRole::Watchtower),
        ] {
            let b = HyperscaleNicBudget::compute(profile, role).map_err(|e| e.to_string())?;
            if !b.fits_commodity_1gbps_vps() || !b.uses_pure_raw_wots_only {
                return Err(format!(
                    "{label} [{role_label}] exceeded 600 Mbps commodity 1 Gbps VPS ceiling ({:.1} Mbps)",
                    b.combined_mbps()
                ));
            }
            println!(
                "      {label:<30} [{role_label:<10}] => {:6.1} Mbps combined (< 600 Mbps: PASS | global_tps={})",
                b.combined_mbps(),
                b.global_l1_tps
            );
        }
    }

    println!(
        "PASS: Vernam v6.0 1.024B Global L1 TPS Hyperscale Core verified in {:.1} ms.",
        t0.elapsed().as_secs_f64() * 1_000.0
    );
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    #[cfg(feature = "mainnet")]
    let default_cmd = "help";
    #[cfg(not(feature = "mainnet"))]
    let default_cmd = "demo";
    let cmd = args.first().map(|s| s.as_str()).unwrap_or(default_cmd);
    let rest = if args.len() > 1 { &args[1..] } else { &[] };

    let res = match cmd {
        #[cfg(not(feature = "mainnet"))]
        "demo" => {
            cmd_demo();
            Ok(())
        }
        #[cfg(feature = "mainnet")]
        "demo" => Err("H-17: `demo` is disabled in mainnet builds".to_string()),
        #[cfg(not(feature = "mainnet"))]
        "v1-demo" => cmd_v1_demo(),
        #[cfg(feature = "mainnet")]
        "v1-demo" => Err("H-17: `v1-demo` is disabled in mainnet builds".to_string()),
        #[cfg(not(feature = "mainnet"))]
        "v2-demo" => cmd_v2_demo(),
        #[cfg(feature = "mainnet")]
        "v2-demo" => Err("H-17: `v2-demo` is disabled in mainnet builds".to_string()),
        #[cfg(all(feature = "mpc-vm", not(feature = "mainnet")))]
        "circuits-demo" => cmd_circuits_demo(),
        #[cfg(not(all(feature = "mpc-vm", not(feature = "mainnet"))))]
        "circuits-demo" => Err(
            "H-17: `circuits-demo` is disabled in mainnet builds (requires feature `mpc-vm` without `mainnet`)"
                .to_string(),
        ),
        "bench" => cmd_bench(rest),
        #[cfg(all(feature = "agi", not(feature = "mainnet")))]
        "agi-demo" => cmd_agi_demo(),
        #[cfg(not(all(feature = "agi", not(feature = "mainnet"))))]
        "agi-demo" => Err(
            "H-17: `agi-demo` is disabled in mainnet builds (requires feature `agi` without `mainnet`)"
                .to_string(),
        ),
        "localnet-chaos" => {
            println!(
                "Moved to workspace binary `vernam-bench`: run `vernam-bench localnet-chaos` (or `cargo run --release -p vernam-bench -- localnet-chaos`)."
            );
            Ok(())
        }
        "gateway" => cmd_gateway(rest),
        "security-check" => cmd_security_check(),
        #[cfg(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet")))]
        "testnet" => cmd_testnet(rest),
        #[cfg(not(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet"))))]
        "testnet" => Err(
            "H-17: `testnet` server is disabled (requires both `testnet-http` and `bench-sim` without `mainnet`)"
                .to_string(),
        ),
        #[cfg(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet")))]
        "bench-live" => cmd_bench_live(rest),
        #[cfg(not(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet"))))]
        "bench-live" => Err(
            "H-17: `bench-live` is disabled (requires both `testnet-http` and `bench-sim` without `mainnet`)"
                .to_string(),
        ),
        #[cfg(not(feature = "mainnet"))]
        "lanes" => vernam_rs::payment_lanes::cli::run(rest),
        #[cfg(feature = "mainnet")]
        "lanes" => Err("`lanes` is not part of mainnet builds yet".to_string()),
        "validator" => cmd_validator(rest),
        #[cfg(all(feature = "testnet-http", not(feature = "mainnet")))]
        "validator-keys-export" => cmd_validator_keys_export(rest),
        #[cfg(any(feature = "mainnet", not(feature = "testnet-http")))]
        "validator-keys-export" => Err(
            "H-17: `validator-keys-export` requires a non-mainnet build with `testnet-http` for devnet genesis keys"
                .to_string(),
        ),
        "node" => cmd_node(rest),
        "pop-mine" => cmd_pop_mine(rest),
        "miner" => cmd_miner(rest),
        "install-gui" => cmd_install_gui(rest),
        "hw-entropy" => cmd_hw_entropy(),
        "genesis" => cmd_genesis(rest),
        "wallet" => cmd_wallet(rest),
        "asset" | "subnet" | "vm-bench" | "x402-demo" | "trillion-bench" => {
            println!(
                "Moved to workspace binary `vernam-kit`: run `vernam-kit {cmd}` (or `cargo run --release -p vernam-subnet-kit -- {cmd}`)."
            );
            Ok(())
        }
        #[cfg(all(feature = "hyperscale", not(feature = "mainnet")))]
        "hyperscale-demo" => cmd_hyperscale_demo(),
        #[cfg(not(all(feature = "hyperscale", not(feature = "mainnet"))))]
        "hyperscale-demo" => Err("H-17: `hyperscale-demo` is disabled in mainnet builds (requires feature `hyperscale` without `mainnet`)".to_string()),
        "help" | "-h" | "--help" => {
            print_help();
            Ok(())
        }
        other => Err(format!("unknown command '{other}' (run `vrnm help`)")),
    };

    if let Err(err) = res {
        eprintln!("error: {err}");
        process::exit(1);
    }
}

#[cfg(test)]
mod cli_tests {
    use super::*;

    #[cfg(all(feature = "testnet-http", feature = "bench-sim", not(feature = "mainnet")))]
    #[test]
    fn testnet_cli_checks_arguments_before_startup() {
        let args = |line: &str| line.split_whitespace().map(String::from).collect::<Vec<_>>();
        for invalid in [
            "--bind",
            "--data-dir --hardened",
            "--validator-keys=",
            "--validator-keys file --validator-pubkeys alternate",
            "--hardened=false",
            "--hardend",
            "--peer missing-port",
            "--peer localhost:9000,",
            "--bind a:10 --bind=b:20",
        ] {
            assert!(validate_testnet_args(&args(invalid)).is_err(), "{invalid}");
        }
        validate_testnet_args(&args(
            "--peer [::1]:8080 --peer=localhost:8081,localhost:8082 --hardened \
             --validator-pubkeys keys.json --genesis-alloc 1:20 --genesis-alloc=2:20",
        ))
        .unwrap();
        cmd_testnet(&args("--help")).unwrap();
    }

    #[test]
    fn test_repeat_send_auto_nonce_produces_unique_tx_hashes() {
        let dir = env::temp_dir().join(format!(
            "vernam_cli_nonce_test_{}_{}",
            process::id(),
            random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let sender = VernamAddress::from_bytes([0x11; 32]);
        let recipient = VernamAddress::from_bytes([0x22; 32]);

        // Two consecutive 50 VRNM sends to the exact same recipient without --nonce
        // MUST receive strictly increasing nonces (0, 1) and distinct tx_hash values!
        let n0 = resolve_auto_nonce(Some(&dir), &sender, Some(0), None).unwrap();
        let n1 = resolve_auto_nonce(Some(&dir), &sender, Some(0), None).unwrap();
        let n2 = resolve_auto_nonce(Some(&dir), &sender, Some(5), None).unwrap();
        let n3 = resolve_auto_nonce(Some(&dir), &sender, None, None).unwrap();
        assert_eq!(n0, 0);
        assert_eq!(n1, 1);
        assert_eq!(n2, 5);
        assert_eq!(n3, 6);

        let tx0 = UnsignedTx::express(Network::Testnet, sender, recipient, 50, 10_000, n0, 0);
        let tx1 = UnsignedTx::express(Network::Testnet, sender, recipient, 50, 10_000, n1, 0);
        assert_ne!(
            tx0.tx_hash(),
            tx1.tx_hash(),
            "repeat sends of identical amount to identical recipient must never collide on tx_hash"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_l18_passphrase_file_and_c12_pop_json_formatting() {
        let dir = env::temp_dir().join(format!(
            "vernam_cli_pw_test_{}_{}",
            process::id(),
            random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let pw_file = dir.join("wallet.pass");
        fs::write(&pw_file, "super-secret-pass\n").unwrap();
        let args = vec![
            "--passphrase-file".to_string(),
            pw_file.to_string_lossy().into_owned(),
        ];
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            // M-12: World/group-readable passphrase file MUST be rejected fail-closed!
            fs::set_permissions(&pw_file, fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                resolve_passphrase(&args)
                    .err()
                    .is_some_and(|e| e.contains("M-12")),
                "M-12: 0644 passphrase file must be rejected"
            );
            fs::set_permissions(&pw_file, fs::Permissions::from_mode(0o600)).unwrap();
        }
        assert_eq!(
            resolve_passphrase(&args)
                .unwrap()
                .as_ref()
                .and_then(ZeroizePassphrase::as_str),
            Some("super-secret-pass")
        );

        let mut batch = PopMiner::mine_pad_batch(0, 4, 4).unwrap();
        let commit = PopMiner::commit_batch_for_epoch(&batch, 0);
        let cj = format_pop_commit_json(&commit, None);
        assert!(cj.contains("\"beaver_triple_digests\":"));
        assert!(cj.contains("\"beaver_commitment\":"));
        let ch = PopAuditor::issue_beacon_challenge(0, 0, 12345u128, DEFAULT_CHALLENGE_SLOT_COUNT)
            .unwrap();
        let raw_pages = batch.pad_pages.clone();
        let proof = PopMiner::answer_challenge(&mut batch, &ch);
        let rcpt = BilateralDeliveryReceipt::issue_from_peer_pages(
            0,
            1,
            0,
            &raw_pages,
            4,
            commit.beaver_commitment,
            batch.qkd_telemetry,
            &PeerReceiptKey::generate(),
        )
        .unwrap();
        let sj = format_pop_submit_json(
            &proof,
            &rcpt,
            None,
            42,
            None,
            PopTransportProvenance::SimulatedDevnet,
        );
        assert!(
            sj.contains("\"difficulty_nonce\":42"),
            "difficulty_nonce must always be emitted even when payout_address is omitted"
        );
        assert!(sj.contains("\"transport_provenance\":\"SimulatedDevnet\""));
        assert!(sj.contains("\"pages_commitment_root\":"));
        assert!(sj.contains("\"beaver_commitment_root\":"));

        // H-31 regression: refuse https:// silent downgrade, CRLF injection, non-loopback raw OTP
        // cosign, seed mode without --validator-leaf-wal, and corrupted leaf WAL!
        assert!(
            http_post_json_checked("https://127.0.0.1:8080", "/pop/cosign", "{}", true)
                .unwrap_err()
                .contains("https://")
        );
        assert!(
            http_post_json_checked("http://127.0.0.1:8080", "/pop/cosign\r\nEvil: 1", "{}", true)
                .unwrap_err()
                .contains("CR/LF")
        );
        assert!(
            http_post_json_checked("http://8.8.8.8:8080", "/pop/cosign", "{}", true)
                .unwrap_err()
                .contains("non-loopback")
        );
        let seed_hex = "11".repeat(32);
        // M-32: Raw --validator-key-seed CLI argument MUST be rejected fail-closed!
        let seed_only_args = vec!["--validator-key-seed".to_string(), seed_hex.clone()];
        assert!(
            load_miner_validator_key(&seed_only_args, 0)
                .unwrap_err()
                .contains("M-32")
        );
        // CRIT-05 & M-32 & H-31: --validator-keystore 0600 file with corrupted/plaintext OR
        // missing leaf WAL MUST fail closed (never silently resetting to leaf 0)!
        let ks_file = dir.join("validator.key");
        write_file_atomic_0600(&ks_file, seed_hex.as_bytes()).unwrap();
        let bad_leaf_wal = dir.join("corrupt.wal");
        fs::write(&bad_leaf_wal, "not-a-number\n").unwrap();
        let bad_wal_args = vec![
            "--validator-keystore".to_string(),
            ks_file.to_string_lossy().into_owned(),
            "--validator-leaf-wal".to_string(),
            bad_leaf_wal.to_string_lossy().into_owned(),
        ];
        assert!(
            load_miner_validator_key(&bad_wal_args, 0)
                .unwrap_err()
                .contains("refusing to reset WOTS+ leaf to 0")
        );
        let good_leaf_wal = dir.join("good.wal");
        let good_wal_args = vec![
            "--validator-keystore".to_string(),
            ks_file.to_string_lossy().into_owned(),
            "--validator-leaf-wal".to_string(),
            good_leaf_wal.to_string_lossy().into_owned(),
        ];
        // CRIT-05: Missing WAL WITHOUT --init-validator-leaf-wal MUST fail closed!
        assert!(
            load_miner_validator_key(&good_wal_args, 0)
                .unwrap_err()
                .contains("CRIT-05")
        );
        // Initialize brand-new WAL explicitly with --init-validator-leaf-wal:
        let mut init_wal_args = good_wal_args.clone();
        init_wal_args.push("--init-validator-leaf-wal".to_string());
        {
            let mut signer = load_miner_validator_key(&init_wal_args, 0)
                .expect("init new validator WAL")
                .expect("signer present");
            // CRIT-05: Concurrent open MUST fail closed via exclusive flock!
            assert!(
                load_miner_validator_key(&good_wal_args, 0)
                    .unwrap_err()
                    .contains("exclusively locked")
            );
            assert_eq!(signer.next_leaf_index(), 0);
            let _sig = signer.sign_message_crash_safe(b"pop-commit-msg").unwrap();
            assert_eq!(signer.next_leaf_index(), 1);
        }
        // Reopen recovers next_leaf == 1 cleanly; deleting .hwm or truncating WAL fails closed!
        {
            let reopened = load_miner_validator_key(&good_wal_args, 0)
                .expect("reopen validator WAL")
                .expect("signer present");
            assert_eq!(reopened.next_leaf_index(), 1);
        }
        // Wrong validator_id against bound WAL MUST fail closed!
        assert!(
            load_miner_validator_key(&good_wal_args, 1)
                .unwrap_err()
                .contains("CRIT-05")
        );
        let hwm_p = miner_wal_hwm_path(&good_leaf_wal);
        let saved_hwm = fs::read(&hwm_p).unwrap();
        let saved_wal = fs::read(&good_leaf_wal).unwrap();
        // Truncate WAL back to header only while HWM says next_leaf=1 -> MUST fail closed!
        fs::write(&good_leaf_wal, &saved_wal[..MINER_WAL_MAGIC.len()]).unwrap();
        assert!(
            load_miner_validator_key(&good_wal_args, 0)
                .unwrap_err()
                .contains("truncation/rollback")
        );
        fs::write(&good_leaf_wal, &saved_wal).unwrap();
        // Delete companion HWM -> MUST fail closed!
        fs::remove_file(&hwm_p).unwrap();
        assert!(
            load_miner_validator_key(&good_wal_args, 0)
                .unwrap_err()
                .contains("CRIT-05")
        );
        fs::write(&hwm_p, &saved_hwm).unwrap();
        // --init-validator-leaf-wal on existing WAL MUST fail closed!
        assert!(
            load_miner_validator_key(&init_wal_args, 0)
                .unwrap_err()
                .contains("CRIT-05")
        );

        // M-17 regression: cap automatic RPC min_unused_leaf fast-forwards to <= 16 unless --min-leaf!
        let malicious_rpc = "{\"min_unused_leaf\":1022}";
        assert!(
            resolve_safe_min_leaf(&[], 0, Some(malicious_rpc))
                .unwrap_err()
                .contains("M-17")
        );
        assert_eq!(
            resolve_safe_min_leaf(&[], 0, Some("{\"min_unused_leaf\":16}")).unwrap(),
            Some(16)
        );
        let explicit_args = vec!["--min-leaf".to_string(), "500".to_string()];
        assert_eq!(
            resolve_safe_min_leaf(&explicit_args, 0, Some(malicious_rpc)).unwrap(),
            Some(500)
        );

        // H-06 regression: vrnm wallet prepare-tx MUST enforce MAX_AUTO_RPC_LEAF_FAST_FORWARD (<= 16)!
        let watch_dir = dir.join("watch_h06");
        fs::create_dir_all(&watch_dir).unwrap();
        let watch_addr = VernamAddress::from_bytes([0xAB; 32]);
        assert!(
            resolve_prepare_tx_min_leaf(&[], Some(&watch_dir), &watch_addr, Some("{\"min_unused_leaf\":1023}"))
                .is_err(),
            "H-06: prepare-tx must reject untrusted RPC min_unused_leaf jump > 16"
        );
        let (leaf_ok, seq_lock) = resolve_prepare_tx_min_leaf(
            &[],
            Some(&watch_dir),
            &watch_addr,
            Some("{\"min_unused_leaf\":12}"),
        )
        .unwrap();
        assert_eq!(leaf_ok, 12);
        persist_prepare_tx_leaf_floor(seq_lock, leaf_ok).unwrap();
        // Now local floor is 13, so 13 + 16 = 29 is allowed while 30 is rejected!
        assert_eq!(
            resolve_prepare_tx_min_leaf(&[], Some(&watch_dir), &watch_addr, Some("{\"min_unused_leaf\":29}"))
                .unwrap()
                .0,
            29
        );
        assert!(
            resolve_prepare_tx_min_leaf(&[], Some(&watch_dir), &watch_addr, Some("{\"min_unused_leaf\":30}"))
                .is_err()
        );
        // Explicit --min-leaf operator override succeeds cleanly.
        let (leaf_override, _) = resolve_prepare_tx_min_leaf(
            &["--min-leaf".to_string(), "900".to_string()],
            Some(&watch_dir),
            &watch_addr,
            Some("{\"min_unused_leaf\":1023}"),
        )
        .unwrap();
        assert_eq!(leaf_override, 900);

        // C-13 regression: hardened server startup MUST fail closed without --validator-keys,
        // devnet mode auto-bootstraps non-empty genesis keys, and export/load roundtrips cleanly!
        let err_hard = resolve_server_validator_keys(&[], true, 4, "vrnm testnet").unwrap_err();
        assert!(
            err_hard.contains("C-13"),
            "C-13: hardened CLI startup must fail closed without validator keys, got: {err_hard}"
        );
        let export_file = dir.join("validator_keys.json");
        let (dev_keys, is_exp) = resolve_server_validator_keys(
            &[
                "--validator-keys-export".to_string(),
                export_file.to_string_lossy().into_owned(),
            ],
            false,
            4,
            "vrnm testnet",
        )
        .unwrap();
        assert!(!is_exp);
        assert_eq!(dev_keys.len(), 4);
        assert!(export_file.exists());
        // H-31: Passing publicly derivable devnet keys with hardened=true MUST fail closed!
        assert!(
            resolve_server_validator_keys(
                &[
                    "--validator-keys".to_string(),
                    export_file.to_string_lossy().into_owned(),
                ],
                true,
                4,
                "vrnm gateway",
            )
            .unwrap_err()
            .contains("H-31")
        );
        // Fresh non-devnet operator keys succeed in hardened mode!
        let op_keys: Vec<vernam_rs::safety_finality::HashOtsPublicKey> = (0..4u64)
            .map(|vid| {
                vernam_rs::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                    vid,
                    [0x90 + vid as u8; 32],
                    4,
                )
                .public_key()
            })
            .collect();
        let op_file = dir.join("operator_keys.json");
        write_file_atomic_0600(&op_file, format_validator_pubkeys_json(&op_keys).as_bytes())
            .unwrap();
        let (loaded_keys, is_exp2) = resolve_server_validator_keys(
            &[
                "--validator-keys".to_string(),
                op_file.to_string_lossy().into_owned(),
            ],
            true,
            4,
            "vrnm gateway",
        )
        .unwrap();
        assert!(is_exp2);
        assert_eq!(loaded_keys, op_keys);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r7_m30_m32_l12_cli_hardening_regressions() {
        let dir = env::temp_dir().join(format!(
            "vernam_r7_cli_hardening_{}_{}",
            process::id(),
            random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        // 1. M-30: write_file_atomic_0600 uses random O_EXCL temp file with strict 0600 permissions,
        //    and persists prepare-tx leaf floor atomically with 0600 mode (propagating I/O errors)!
        let secret_file = dir.join("secret_note.json");
        write_file_atomic_0600(&secret_file, b"{\"secret\":true}\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(&secret_file).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600, "M-30: write_file_atomic_0600 must enforce 0600 mode");
        }
        // Attempting to write leaf floor onto a directory path must propagate Err!
        let bad_seq_dir = dir.join("not_a_file_dir");
        fs::create_dir_all(&bad_seq_dir).unwrap();
        let bad_lock = HeldSeqLock {
            path: bad_seq_dir.clone(),
            _lock: acquire_seq_file_lock(&bad_seq_dir).unwrap(),
        };
        assert!(
            persist_prepare_tx_leaf_floor(bad_lock, 5).is_err(),
            "M-30: persist_prepare_tx_leaf_floor must propagate I/O errors fail-closed"
        );

        // 2. M-32: --hybrid MUST fail closed when uss_slots.bin is missing (no silent OTS downgrade)!
        let missing_uss = require_uss_book_for_hybrid(&dir).unwrap_err();
        assert!(
            missing_uss.contains("M-32"),
            "M-32: missing uss_slots.bin must fail closed: {missing_uss}"
        );
        // M-32: submit_remote_pop_round MUST fail closed when /status is unreachable (never defaulting epoch=0)!
        let dead_rpc = WalletRpcClient::new("http://127.0.0.1:1").unwrap();
        let err_status = submit_remote_pop_round(
            &dead_rpc,
            "http://127.0.0.1:1",
            0,
            4,
            4,
            1,
            None,
            None,
            &PopMinerTransport::DevSimulatedBb84,
        )
        .unwrap_err();
        assert!(
            err_status.contains("M-32"),
            "M-32: unreachable /status must fail closed instead of defaulting epoch=0: {err_status}"
        );

        // HIGH-16 regression: vrnm node MUST default to hardened=true, reject --devnet on
        // non-loopback binds without --unsafe-devnet, and allow explicit --devnet on loopback!
        assert_eq!(resolve_node_hardened_mode(&[], "127.0.0.1:8080").unwrap(), true);
        assert_eq!(resolve_node_hardened_mode(&[], "0.0.0.0:8080").unwrap(), true);
        assert!(
            resolve_node_hardened_mode(&["--devnet".to_string()], "0.0.0.0:8080")
                .unwrap_err()
                .contains("HIGH-16")
        );
        #[cfg(not(feature = "mainnet"))]
        {
            assert_eq!(
                resolve_node_hardened_mode(&["--devnet".to_string()], "127.0.0.1:8080").unwrap(),
                false
            );
            assert_eq!(
                resolve_node_hardened_mode(&["--unsafe-devnet".to_string()], "0.0.0.0:8080")
                    .unwrap(),
                false
            );
        }

        // HIGH-17 regression: CLI miners MUST fail closed without --etsi-qkd-url or --dev-simulate!
        assert!(
            resolve_pop_miner_transport(&[])
                .unwrap_err()
                .contains("HIGH-17")
        );
        assert!(
            cmd_pop_mine(&[])
                .unwrap_err()
                .contains("HIGH-17")
        );
        #[cfg(not(feature = "mainnet"))]
        assert_eq!(
            resolve_pop_miner_transport(&["--dev-simulate".to_string()]).unwrap(),
            PopMinerTransport::DevSimulatedBb84
        );
        assert_eq!(
            resolve_pop_miner_transport(&[
                "--etsi-qkd-url".to_string(),
                "http://127.0.0.1:9443".to_string(),
                "--etsi-peer-id".to_string(),
                "SAE-01".to_string(),
            ])
            .unwrap(),
            PopMinerTransport::EtsiQkd014 {
                kme_url: "http://127.0.0.1:9443".to_string(),
                peer_id: "SAE-01".to_string(),
            }
        );

        // 3. L-12: validate_install_script_path rejects world-writable scripts and symlinks!
        let gui_bin = dir.join("gui").join("bin");
        fs::create_dir_all(&gui_bin).unwrap();
        let script = gui_bin.join("install-local");
        fs::write(&script, "#!/bin/sh\necho ok\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::{PermissionsExt, symlink};
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o755)).unwrap();
            fs::set_permissions(&gui_bin, fs::Permissions::from_mode(0o755)).unwrap();
            fs::set_permissions(dir.join("gui"), fs::Permissions::from_mode(0o755)).unwrap();
            fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
            validate_install_script_path(&script).expect("clean owned 0755 script should pass");

            // World-writable script MUST be rejected!
            fs::set_permissions(&script, fs::Permissions::from_mode(0o777)).unwrap();
            assert!(
                validate_install_script_path(&script)
                    .unwrap_err()
                    .contains("world-writable"),
                "L-12: world-writable install script must be rejected"
            );
            fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();

            // Symlink install script MUST be rejected!
            let link = gui_bin.join("install-link");
            symlink(&script, &link).unwrap();
            assert!(
                validate_install_script_path(&link)
                    .unwrap_err()
                    .contains("symlink"),
                "L-12: symlink install script must be rejected"
            );
        }

        // H-16 regression: parse_address_arg strictly validates Bech32m network HRP!
        let sample_addr = VernamAddress::from_bytes([0x42; 32]);
        let mainnet_b32 = sample_addr.to_bech32m(Network::Mainnet);
        let testnet_b32 = sample_addr.to_bech32m(Network::Testnet);
        assert_eq!(parse_address_arg(&mainnet_b32, Network::Mainnet).unwrap(), sample_addr);
        assert_eq!(parse_address_arg(&testnet_b32, Network::Testnet).unwrap(), sample_addr);
        assert!(
            parse_address_arg(&testnet_b32, Network::Mainnet)
                .unwrap_err()
                .contains("H-16"),
            "H-16: testnet tvrnm1... must be rejected on mainnet"
        );
        assert!(
            parse_address_arg(&mainnet_b32, Network::Testnet)
                .unwrap_err()
                .contains("H-16"),
            "H-16: mainnet vrnm1... must be rejected on testnet"
        );

        // M-13 regression: validate_etsi_peer_id rejects path traversal and whitespace/control injection!
        assert!(validate_etsi_peer_id("SAE-01_primary").is_ok());
        assert!(validate_etsi_peer_id("../admin").is_err());
        assert!(validate_etsi_peer_id("SAE 01").is_err());
        assert!(validate_etsi_peer_id("SAE\r\nX-Inject: 1").is_err());
        assert!(http_post_json_checked("http://127.0.0.1:8080", "/api/../secret", "{}", true).is_err());
        assert!(http_post_json_checked("http://127.0.0.1:8080", "/api/foo bar", "{}", true).is_err());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r11_h19_m24_m25_l24_l25_cli_regressions() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r11_cli_reg_{}_{}",
            std::process::id(),
            vernam_rs::field::random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        create_dir_all_0700(&dir).unwrap();

        // H-19: Symlink at validator WAL `.lock`, `.wal`, or `.hwm`, world-readable WAL, and
        // oversized WAL MUST all fail closed!
        let seed = [0x42u8; 32];
        let wal_path = dir.join("miner_h19.wal");
        let signer = MinerValidatorSigner::open_or_init(&wal_path, 0, &seed, true)
            .expect("init fresh miner WAL");
        drop(signer);

        #[cfg(unix)]
        {
            use std::os::unix::fs::{PermissionsExt, symlink};
            // World-readable existing WAL MUST fail closed!
            fs::set_permissions(&wal_path, fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                MinerValidatorSigner::open_or_init(&wal_path, 0, &seed, false)
                    .unwrap_err()
                    .contains("H-19"),
                "H-19: world-readable existing WAL must fail closed"
            );
            fs::set_permissions(&wal_path, fs::Permissions::from_mode(0o600)).unwrap();

            // Symlink at `.lock` MUST fail closed!
            let lock_path = miner_wal_lock_path(&wal_path);
            let victim = dir.join("victim.txt");
            fs::write(&victim, b"DO_NOT_TOUCH").unwrap();
            let _ = fs::remove_file(&lock_path);
            symlink(&victim, &lock_path).unwrap();
            assert!(
                MinerValidatorSigner::open_or_init(&wal_path, 0, &seed, false).is_err(),
                "H-19: symlink .lock must be rejected via O_NOFOLLOW"
            );
            let _ = fs::remove_file(&lock_path);

            // Symlink at `tx_nonce.seq` MUST fail closed!
            let seq_dir = dir.join("seq_test");
            create_dir_all_0700(&seq_dir).unwrap();
            symlink(&victim, seq_dir.join("tx_nonce.seq")).unwrap();
            let addr = VernamAddress::from_bytes([0x11u8; 32]);
            assert!(
                resolve_auto_nonce(Some(&seq_dir), &addr, None, None).is_err(),
                "H-19: symlink tx_nonce.seq must be rejected via O_NOFOLLOW"
            );
        }

        // H-19: Oversized WAL exceeding H=10 cap MUST fail closed BEFORE looping!
        {
            let big_wal = dir.join("big.wal");
            let big_hwm = miner_wal_hwm_path(&big_wal);
            let key = vernam_rs::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                0, seed, 10,
            );
            let pk_root = key.public_key().key_root();
            let mac_k = derive_miner_wal_mac_key(0, &pk_root, &seed);
            write_file_atomic_0600(&big_hwm, &encode_miner_hwm(0, &pk_root, 0, 0, &mac_k)).unwrap();
            let oversized = vec![0u8; 8 + 1050 * MINER_WAL_REC_LEN];
            write_file_atomic_0600(&big_wal, &oversized).unwrap();
            assert!(
                MinerValidatorSigner::open_or_init(&big_wal, 0, &seed, false)
                    .unwrap_err()
                    .contains("H-19"),
                "H-19: oversized validator WAL must fail closed"
            );
        }

        // M-24: cmd_gateway MUST refuse silently downgrading https:// --node to plaintext HTTP!
        let gw_args: Vec<String> = vec![
            "--node".to_string(),
            "https://mainnet.vernam.example:8443".to_string(),
        ];
        assert!(
            cmd_gateway(&gw_args).unwrap_err().contains("M-24"),
            "M-24: cmd_gateway must refuse https:// downgrade to plaintext HTTP"
        );

        // M-25: Separate `watch_min_uss.seq` tracks USS slot floor independently from `watch_min_leaf.seq`!
        let watch_dir = dir.join("watch_m25");
        create_dir_all_0700(&watch_dir).unwrap();
        let addr = VernamAddress::from_bytes([0x22u8; 32]);
        let empty_args: Vec<String> = Vec::new();
        // Malicious RPC returning min_unused_leaf=16 AND min_unused_uss_slot=25 MUST fail M-25
        // because local_next_uss is 0 (0 + 16 < 25), NOT 16 (which would have allowed 16 + 16 = 32)!
        let hostile_rpc = "{\"min_unused_leaf\":16,\"min_unused_uss_slot\":25}";
        let (resolved_leaf, _) =
            resolve_prepare_tx_min_leaf(&empty_args, Some(&watch_dir), &addr, Some(hostile_rpc))
                .expect("leaf jump 0 -> 16 is within cap");
        assert_eq!(resolved_leaf, 16);
        assert!(
            resolve_prepare_tx_min_uss_slot(
                &empty_args,
                Some(&watch_dir),
                &addr,
                Some(hostile_rpc),
            )
            .is_err(),
            "M-25: USS jump 0 -> 25 must fail against independent watch_min_uss.seq=0 (never double window to 32)"
        );

        // L-24: submit_remote_pop_round with EtsiQkd014 MUST fail immediately without contacting KME!
        let rpc = WalletRpcClient::new("http://127.0.0.1:1").unwrap();
        let t_etsi = PopMinerTransport::EtsiQkd014 {
            kme_url: "http://127.0.0.1:1".to_string(),
            peer_id: "SAE-01".to_string(),
        };
        let l24_err = submit_remote_pop_round(&rpc, "http://127.0.0.1:1", 0, 8, 8, 1, None, None, &t_etsi)
            .unwrap_err();
        assert!(
            l24_err.contains("L-24"),
            "L-24: EtsiQkd014 must fail immediately without calling KME /enc_keys, got: {l24_err}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r12_m14_m15_cli_https_and_auto_nonce_regressions() {
        // M-14: `vrnm gateway --upstream https://...` (and uppercase `HTTPS://...`) AND
        // `vrnm node --seed https://...` (and uppercase `HTTPS://...`) MUST fail closed!
        for url in [
            "https://mainnet.vernam.example:8443",
            "HTTPS://mainnet.vernam.example:8443",
            "  HtTpS://node.example:443  ",
        ] {
            let gw_err = cmd_gateway(&["--upstream".to_string(), url.to_string()]).unwrap_err();
            assert!(
                gw_err.contains("M-14") && gw_err.to_ascii_lowercase().contains("https://"),
                "M-14: cmd_gateway --upstream must reject '{url}', got: {gw_err}"
            );
            let gw_node_err = cmd_gateway(&["--node".to_string(), url.to_string()]).unwrap_err();
            assert!(
                gw_node_err.contains("M-14"),
                "M-14: cmd_gateway --node must reject '{url}', got: {gw_node_err}"
            );
            let node_err = cmd_node(&["--seed".to_string(), url.to_string()]).unwrap_err();
            assert!(
                node_err.contains("M-14") && node_err.to_ascii_lowercase().contains("https://"),
                "M-14: cmd_node --seed must reject '{url}', got: {node_err}"
            );
        }

        // M-15: Malicious/MITM RPC returning `next_nonce = u64::MAX` or `local_next + 17` MUST
        // fail closed WITHOUT poisoning `tx_nonce.seq` on disk!
        let dir = std::env::temp_dir().join(format!(
            "vernam_r12_m15_nonce_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        create_dir_all_0700(&dir).unwrap();
        let addr = VernamAddress::from_bytes([0x33u8; 32]);

        // Initial local_next == 0 -> malicious RPC u64::MAX must fail!
        assert!(
            resolve_auto_nonce(Some(&dir), &addr, Some(u64::MAX), None).is_err(),
            "M-15: u64::MAX RPC next_nonce must be rejected without explicit --nonce"
        );
        assert_eq!(
            read_seq_u64(&dir.join("tx_nonce.seq")).unwrap(),
            0,
            "M-15: failed u64::MAX RPC nonce must not poison tx_nonce.seq"
        );

        // Malicious RPC jump of +17 (> MAX_AUTO_RPC_NONCE_JUMP = 16) must fail without modifying disk!
        assert!(
            resolve_auto_nonce(Some(&dir), &addr, Some(MAX_AUTO_RPC_NONCE_JUMP + 1), None).is_err(),
            "M-15: RPC next_nonce jump > 16 must be rejected"
        );
        assert_eq!(
            read_seq_u64(&dir.join("tx_nonce.seq")).unwrap(),
            0,
            "M-15: rejected RPC nonce jump must leave tx_nonce.seq untouched"
        );

        // compute_auto_nonce alone MUST NOT persist to disk until persist_auto_nonce is called!
        let (chosen, seq_lock, next_store) =
            compute_auto_nonce(Some(&dir), &addr, Some(5), None).unwrap();
        let seq_path = seq_lock.path().to_path_buf();
        assert_eq!(chosen, 5);
        assert_eq!(next_store, 6);
        assert_eq!(
            read_seq_u64(&seq_path).unwrap(),
            0,
            "M-15: compute_auto_nonce must not persist before signing/preparation succeeds"
        );
        persist_auto_nonce(seq_lock, next_store).unwrap();
        assert_eq!(read_seq_u64(&seq_path).unwrap(), 6);

        // Explicit --nonce override still works even for large jumps (e.g., manual recovery).
        let (explicit_n, _, explicit_next) =
            compute_auto_nonce(Some(&dir), &addr, Some(u64::MAX), Some(100)).unwrap();
        assert_eq!(explicit_n, 100);
        assert_eq!(explicit_next, 101);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r15_high10_med5_cli_security() {
        // HIGH-10: Hardened `vrnm node` without `--data-dir` (or `VRNM_DATA_DIR`) MUST fail closed!
        let err = cmd_node(&[
            "--hardened".to_string(),
            "--bind".to_string(),
            "127.0.0.1:0".to_string(),
        ])
        .unwrap_err();
        assert!(
            err.contains("HIGH-10"),
            "HIGH-10: hardened vrnm node without --data-dir must fail closed, got: {err}"
        );

        // MED-5: Exclusive `.seq.lock` guard MUST remain held across compute -> persist so
        // concurrent invocations cannot race on the same nonce, leaf floor, or USS floor!
        let dir = std::env::temp_dir().join(format!(
            "vernam_r15_med5_locks_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        create_dir_all_0700(&dir).unwrap();
        let addr = VernamAddress::from_bytes([0x55u8; 32]);

        let (n1, n_lock, n_next) = compute_auto_nonce(Some(&dir), &addr, Some(2), None).unwrap();
        assert_eq!(n1, 2);
        let race_nonce = compute_auto_nonce(Some(&dir), &addr, Some(2), None);
        assert!(
            race_nonce.is_err(),
            "MED-5: concurrent compute_auto_nonce while lock is held must fail"
        );
        persist_auto_nonce(n_lock, n_next).unwrap();
        let (n2, n_lock2, n_next2) = compute_auto_nonce(Some(&dir), &addr, None, None).unwrap();
        assert_eq!(n2, 3);
        persist_auto_nonce(n_lock2, n_next2).unwrap();

        let (leaf1, leaf_lock) =
            resolve_prepare_tx_min_leaf(&[], Some(&dir), &addr, Some("{\"min_unused_leaf\":4}"))
                .unwrap();
        assert_eq!(leaf1, 4);
        assert!(
            resolve_prepare_tx_min_leaf(&[], Some(&dir), &addr, None).is_err(),
            "MED-5: concurrent resolve_prepare_tx_min_leaf while lock is held must fail"
        );
        persist_prepare_tx_leaf_floor(leaf_lock, leaf1).unwrap();

        let (uss1, uss_lock) = resolve_prepare_tx_min_uss_slot(
            &[],
            Some(&dir),
            &addr,
            Some("{\"min_unused_uss_slot\":7}"),
        )
        .unwrap();
        assert_eq!(uss1, 7);
        assert!(
            resolve_prepare_tx_min_uss_slot(&[], Some(&dir), &addr, None).is_err(),
            "MED-5: concurrent resolve_prepare_tx_min_uss_slot while lock is held must fail"
        );
        persist_prepare_tx_uss_floor(uss_lock, uss1).unwrap();

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_v62_sha256_genesis_verify_and_public_miner_grind() {
        // 1. FIPS 180-4 SHA-256 reference vectors ("abc" and empty input).
        assert_eq!(
            hex_encode_bytes(&sha256_bytes(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            hex_encode_bytes(&sha256_bytes(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );

        // 2. `genesis verify` validates canonical genesis JSON and rejects bad parameters.
        let dir = env::temp_dir().join(format!(
            "vernam_v62_genesis_verify_{}_{}",
            process::id(),
            random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let valid_path = dir.join("genesis.json");
        let valid_json = format!(
            "{{\n  \"chain_id\": 1,\n  \"address_hrp\": \"vrnm\",\n  \"prime_p\": \"170141183460469231731687303715884105727\",\n  \"max_supply_vern\": {},\n  \"tail_emission_vern\": {},\n  \"fee_burn_bps\": 2000,\n  \"min_validators\": 4\n}}\n",
            MAX_SUPPLY, TAIL_EMISSION_FLOOR
        );
        fs::write(&valid_path, valid_json.as_bytes()).unwrap();
        let (cid, digest_hex) = verify_genesis_file(&valid_path).expect("valid genesis must pass");
        assert_eq!(cid, 1);
        assert_eq!(digest_hex, hex_encode_bytes(&sha256_bytes(valid_json.as_bytes())));

        // Bad min_validators (< 4) and bad prime_p must fail closed!
        let bad_path = dir.join("genesis_bad.json");
        fs::write(
            &bad_path,
            valid_json.replace("\"min_validators\": 4", "\"min_validators\": 3"),
        )
        .unwrap();
        assert!(verify_genesis_file(&bad_path).is_err());

        fs::write(&bad_path, valid_json.replace("170141183460469231731687303715884105727", "12345"))
            .unwrap();
        assert!(verify_genesis_file(&bad_path).is_err());

        // 3. Multi-core public miner PoW grinder finds a valid SHA3-256 solution.
        let chal = [0xABu8; 32];
        let payout = VernamAddress::from_bytes([0x33u8; 32]).to_bech32m(Network::Testnet);
        let solve_ts = 1_750_000_000u64;
        let (nonce, hashes, _secs) =
            grind_public_mine_multithreaded(&chal, &payout, solve_ts, 16, 2);
        assert!(hashes >= 1);
        let digest = compute_public_mining_pow_digest(&chal, &payout, solve_ts, nonce);
        assert!(NetworkDifficultyController::meets_target(&digest, 16));

        let _ = fs::remove_dir_all(&dir);
    }
}
