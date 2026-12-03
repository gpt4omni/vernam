//! Vernam (VRNM) v6.1 Optional Kit CLI (`vernam-kit`).
//!
//! Hosts sovereign asset manifests, 6-axis subnet initialization/verification,
//! capability-safe custom Micro-VM benchmarks, live x402 V2 + MCP agent payment demos,
//! and multi-core netted stream mesh benchmarks outside the core `vernam-rs` L1 binary.

use std::env;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::path::Path;
use std::process;
#[cfg(not(feature = "mainnet"))]
use std::time::Instant;

use vernam_rs::address::{Network, VernamAddress};
use vernam_rs::field::random_field_elem;
use vernam_rs::keccak::Sha3_256;

fn print_help() {
    println!(
        r#"Vernam (VRNM) v6.1 Sovereign Subnet & Agent Kit CLI (`vernam-kit`)

USAGE:
  vernam-kit [COMMAND] [OPTIONS]

COMMANDS:
  asset create    [--symbol SYM] [--name NAME] [--supply N] [--decimals 8]
                  [--policy fixed|fixed-cap|mintable|tail] [--burn-bps BPS]
                  [--privacy express|vault|spdz] [--creator <vrnm1...|hex>]
                  [--nonce 0] [--network mainnet|testnet] [--out path.json]
                                        Generate & validate a deterministic post-quantum VernamAsset manifest
  asset verify    <manifest.json>       Parse & validate a VernamAsset JSON manifest offline
  subnet init     [--preset ai-agent-swarm|private-stablecoin|compute-market|institutional-bft|minimal-cash]
                  [--name NAME] [--x402] [--mcp] [--custom-stf <cmd>]
                  [--network mainnet|testnet] [--creator <vrnm1...|hex>]
                  [--nonce 0] [--out subnet.json]
                                        Generate & validate a 6-axis VernamSubnetManifest JSON preset
  subnet verify   <manifest.json>       Parse & validate a VernamSubnetManifest JSON file offline
  vm-bench                              Benchmark v6.1 ASI-speed capability-safe custom-code Micro-VM
  x402-demo                             Run live localhost TCP x402 V2 HTTP 402 + MCP JSON-RPC 2.0 paid-tool demo
  trillion-bench                        Run honest multi-core lock-free L1+L2 netted stream mesh benchmark
  help                                  Show this help message
"#
    );
}

fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn get_flag(args: &[String], flag: &str) -> Option<String> {
    for i in 0..args.len() {
        if args[i] == flag {
            return args.get(i + 1).cloned();
        }
        if let Some(v) = args[i].strip_prefix(&format!("{flag}=")) {
            return Some(v.to_string());
        }
    }
    None
}

fn parse_network_flag(args: &[String]) -> Result<Network, String> {
    match get_flag(args, "--network")
        .unwrap_or_else(|| "mainnet".to_string())
        .to_ascii_lowercase()
        .as_str()
    {
        "mainnet" | "main" => Ok(Network::Mainnet),
        "testnet" | "test" | "devnet" => Ok(Network::Testnet),
        other => Err(format!(
            "invalid --network '{other}' (expected 'mainnet' or 'testnet')"
        )),
    }
}

/// Per-OS and per-architecture `O_NOFOLLOW` flag matching `src/main.rs` (`M-01`).
#[cfg(unix)]
const UNIX_O_NOFOLLOW: i32 = {
    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "arm",
            target_arch = "aarch64",
            target_arch = "powerpc",
            target_arch = "powerpc64"
        )
    ))]
    {
        0o100000
    }
    #[cfg(all(
        target_os = "linux",
        not(any(
            target_arch = "arm",
            target_arch = "aarch64",
            target_arch = "powerpc",
            target_arch = "powerpc64"
        ))
    ))]
    {
        0o400000
    }
    #[cfg(any(
        target_os = "macos",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd",
        target_os = "dragonfly"
    ))]
    {
        0x0100
    }
    #[cfg(not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd",
        target_os = "dragonfly"
    )))]
    {
        0
    }
};

fn parse_address_arg(raw: &str, expected_network: Network) -> Result<VernamAddress, String> {
    let trimmed = raw.trim();
    if trimmed.starts_with("vrnm1") || trimmed.starts_with("tvrnm1") {
        let (net, addr) =
            VernamAddress::from_bech32m(trimmed).map_err(|e| format!("invalid address: {e}"))?;
        if net != expected_network {
            return Err(format!(
                "H-16: address '{trimmed}' belongs to {:?}, expected {:?}",
                net, expected_network
            ));
        }
        if addr == VernamAddress::ZERO {
            return Err("L-02: all-zero address (VernamAddress::ZERO) is forbidden".to_string());
        }
        return Ok(addr);
    }
    let hex_str = trimmed.strip_prefix("0x").unwrap_or(trimmed);
    if hex_str.len() != 64 {
        return Err(format!(
            "invalid address '{trimmed}' (expected vrnm1.../tvrnm1... or 64-char hex)"
        ));
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&hex_str[2 * i..2 * i + 2], 16)
            .map_err(|_| format!("invalid hex byte in address '{trimmed}'"))?;
    }
    let addr = VernamAddress::from_bytes(out);
    if addr == VernamAddress::ZERO {
        return Err("L-02: all-zero address (VernamAddress::ZERO) is forbidden".to_string());
    }
    Ok(addr)
}

fn resolve_creator_arg(
    rest: &[String],
    network: Network,
    testnet_domain: &[u8],
    testnet_label: &str,
) -> Result<VernamAddress, String> {
    match get_flag(rest, "--creator") {
        Some(raw) => parse_address_arg(&raw, network),
        None if network == Network::Mainnet => Err(
            "L-02: --creator <vrnm1...|hex> is required on mainnet (refusing to derive an unspendable deterministic address; pass --creator or --network testnet)"
                .to_string(),
        ),
        None => Ok(derive_deterministic_cli_addr(testnet_domain, testnet_label)),
    }
}

fn cli_hex_32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

fn derive_deterministic_cli_addr(domain: &[u8], label: &str) -> VernamAddress {
    let mut h = Sha3_256::new();
    h.update(domain);
    h.update(label.as_bytes());
    let mut bytes = h.finalize();
    if bytes == [0u8; 32] {
        bytes[0] = 1;
    }
    VernamAddress::from_bytes(bytes)
}

fn read_bounded_regular_file(path: &Path, max_bytes: u64) -> Result<Option<Vec<u8>>, String> {
    let meta = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("failed to stat '{}': {e}", path.display())),
    };
    if meta.file_type().is_symlink() {
        return Err(format!(
            "L-01: refusing to read symlink '{}'",
            path.display()
        ));
    }
    if !meta.file_type().is_file() {
        return Err(format!("'{}' is not a regular file", path.display()));
    }
    if meta.len() > max_bytes {
        return Err(format!(
            "'{}' exceeds max allowed size ({} > {} bytes)",
            path.display(),
            meta.len(),
            max_bytes
        ));
    }
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let mut f = opts
        .open(path)
        .map_err(|e| format!("failed to open '{}': {e}", path.display()))?;
    // M-01: Verify post-open fstat metadata matches pre-open regular file (dev, ino, is_file).
    let fmeta = f
        .metadata()
        .map_err(|e| format!("failed to fstat '{}': {e}", path.display()))?;
    if !fmeta.file_type().is_file() {
        return Err(format!("'{}' is not a regular file after open", path.display()));
    }
    if fmeta.len() > max_bytes {
        return Err(format!(
            "'{}' exceeds max allowed size ({} > {} bytes)",
            path.display(),
            fmeta.len(),
            max_bytes
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if fmeta.dev() != meta.dev() || fmeta.ino() != meta.ino() {
            return Err(format!(
                "M-01: file '{}' changed concurrently between stat and open (TOCTOU rejected)",
                path.display()
            ));
        }
    }
    let mut buf = Vec::with_capacity(fmeta.len() as usize);
    let mut limited = std::io::Read::by_ref(&mut f).take(max_bytes + 1);
    limited
        .read_to_end(&mut buf)
        .map_err(|e| format!("failed to read '{}': {e}", path.display()))?;
    if (buf.len() as u64) > max_bytes {
        return Err(format!(
            "'{}' grew past max allowed size ({max_bytes} bytes)",
            path.display()
        ));
    }
    Ok(Some(buf))
}

fn write_file_atomic_0600(path: &Path, content: &[u8]) -> Result<(), String> {
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return Err(format!(
                "L-01: refusing to overwrite symlink '{}'",
                path.display()
            ));
        }
    }
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir '{}': {e}", parent.display()))?;
        }
    }
    let nonce = random_field_elem() as u64;
    let tmp_name = format!(
        ".{}.tmp.{}.{:016x}",
        path.file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("vernam_kit"),
        process::id(),
        nonce
    );
    let tmp_path = path.with_file_name(tmp_name);
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut file = opts
        .open(&tmp_path)
        .map_err(|e| format!("failed to create temp file '{}': {e}", tmp_path.display()))?;
    if let Err(e) = file.write_all(content).and_then(|_| file.sync_all()) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("failed to write '{}': {e}", tmp_path.display()));
    }
    drop(file);
    fs::rename(&tmp_path, path).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        format!("failed to rename temp file to '{}': {e}", path.display())
    })
}

fn cmd_asset(args: &[String]) -> Result<(), String> {
    use vernam_subnet_kit::sovereign_assets::{
        ASSET_MANIFEST_VERSION, AssetControls, AssetManifest, AssetPrivacyMode, AssetSupplyPolicy,
        MAX_ASSET_JSON_BYTES, MAX_BURN_BPS,
    };

    let sub = args.first().map(|s| s.as_str()).unwrap_or("help");
    let rest = if args.len() > 1 { &args[1..] } else { &[] };

    match sub {
        "create" => {
            let network = parse_network_flag(rest)?;
            let symbol = get_flag(rest, "--symbol")
                .unwrap_or_else(|| "VRNMT".to_string())
                .to_ascii_uppercase();
            let name = get_flag(rest, "--name")
                .unwrap_or_else(|| format!("{symbol} Sovereign Asset"));
            let supply: u64 = match get_flag(rest, "--supply") {
                Some(s) => s
                    .parse()
                    .map_err(|_| format!("invalid --supply '{s}' (expected positive u64)"))?,
                None => 1_000_000_000,
            };
            let decimals: u8 = match get_flag(rest, "--decimals") {
                Some(s) => s
                    .parse()
                    .map_err(|_| format!("invalid --decimals '{s}' (expected 0..=18)"))?,
                None => 8,
            };
            let burn_bps: u16 = match get_flag(rest, "--burn-bps") {
                Some(s) => s
                    .parse()
                    .map_err(|_| format!("invalid --burn-bps '{s}' (expected 0..={MAX_BURN_BPS})"))?,
                None => 0,
            };
            let creator_nonce: u64 = match get_flag(rest, "--nonce") {
                Some(s) => s
                    .parse()
                    .map_err(|_| format!("invalid --nonce '{s}' (expected u64)"))?,
                None => 0,
            };
            let creator = resolve_creator_arg(rest, network, b"VRNM-CLI-ASSET-CREATOR-V1", &symbol)?;
            let policy_str = get_flag(rest, "--policy")
                .unwrap_or_else(|| "fixed".to_string())
                .to_ascii_lowercase();
            let supply_policy = match policy_str.as_str() {
                "fixed" | "fixed-cap" => AssetSupplyPolicy::FixedCap {
                    initial_supply: supply,
                },
                "mintable" | "capped-mintable" => AssetSupplyPolicy::CappedMintable {
                    max_supply: supply,
                    minter: creator,
                },
                "tail" | "tail-emission" => AssetSupplyPolicy::TailEmission {
                    initial_supply: supply,
                    epoch_tail: (supply / 1_000).max(1),
                    max_pre_tail: supply,
                },
                other => {
                    return Err(format!(
                        "invalid --policy '{other}' (expected 'fixed', 'fixed-cap', 'mintable', or 'tail')"
                    ));
                }
            };
            let privacy_str = get_flag(rest, "--privacy")
                .unwrap_or_else(|| "express".to_string())
                .to_ascii_lowercase();
            let privacy_mode = match privacy_str.as_str() {
                "express" => AssetPrivacyMode::ExpressPublic,
                "vault" => AssetPrivacyMode::ClientBlindedVault,
                "spdz" => AssetPrivacyMode::SpdzShielded,
                other => {
                    return Err(format!(
                        "invalid --privacy '{other}' (expected 'express', 'vault', or 'spdz')"
                    ));
                }
            };

            let mut meta_h = Sha3_256::new();
            meta_h.update(b"VRNM-CLI-ASSET-META-V1");
            meta_h.update(symbol.as_bytes());
            meta_h.update(name.as_bytes());
            let metadata_hash = meta_h.finalize();

            let manifest = AssetManifest {
                version: ASSET_MANIFEST_VERSION,
                symbol,
                name,
                decimals,
                creator,
                creator_nonce,
                supply_policy,
                privacy_mode,
                controls: AssetControls::trustless_immutable(burn_bps),
                metadata_hash,
            };
            manifest.validate().map_err(|e| e.to_string())?;
            let asset_id = manifest.derive_asset_id().map_err(|e| e.to_string())?;
            let manifest_hash = manifest.manifest_hash().map_err(|e| e.to_string())?;
            let canonical_bytes = manifest.to_canonical_bytes().map_err(|e| e.to_string())?;
            let json = manifest.to_json().map_err(|e| e.to_string())?;
            let reparsed = AssetManifest::from_json(&json).map_err(|e| e.to_string())?;
            if reparsed != manifest {
                return Err("internal error: AssetManifest JSON roundtrip mismatch".to_string());
            }

            if let Some(out_path) = get_flag(rest, "--out") {
                let out_p = Path::new(&out_path);
                write_file_atomic_0600(out_p, format!("{json}\n").as_bytes())
                    .map_err(|e| format!("failed to write asset manifest to '{out_path}': {e}"))?;
            }

            println!("VernamAsset v6.1 Manifest Created (Post-Quantum SHA3-256 WOTS+ Native Token)");
            println!("  AssetId:           {asset_id}");
            println!("  ManifestHash:      {}", cli_hex_32(&manifest_hash));
            println!("  Symbol / Name:     {} ({})", manifest.symbol, manifest.name);
            println!("  Decimals:          {}", manifest.decimals);
            println!("  SupplyPolicy:      {:?}", manifest.supply_policy);
            println!("  PrivacyMode:       {}", manifest.privacy_mode.as_str());
            println!("  TransferBurnBps:   {}", manifest.controls.burn_bps);
            println!(
                "  ControlsImmutable: {} (can_pause={}, allowlist_only={}, controller=none)",
                manifest.controls.is_trustless_immutable(),
                manifest.controls.can_pause,
                manifest.controls.allowlist_only
            );
            println!(
                "  100% Trustless:    {} (no pause, no allowlist, no discretionary minter)",
                manifest.is_100pct_trustless()
            );
            println!("  CanonicalWire:     {} bytes", canonical_bytes.len());
            if let Some(out_path) = get_flag(rest, "--out") {
                println!("  WrittenTo:         {out_path}");
            }
            println!("  CanonicalJSON:");
            println!("{json}");
            Ok(())
        }
        "verify" => {
            let file_path = get_flag(rest, "--file")
                .or_else(|| rest.first().cloned())
                .ok_or_else(|| "usage: vernam-kit asset verify <manifest.json>".to_string())?;
            let bytes =
                read_bounded_regular_file(Path::new(&file_path), MAX_ASSET_JSON_BYTES as u64)?
                    .ok_or_else(|| format!("failed to read '{file_path}': file not found"))?;
            let raw = String::from_utf8(bytes)
                .map_err(|e| format!("failed to decode '{file_path}' as UTF-8: {e}"))?;
            let manifest = AssetManifest::from_json(&raw).map_err(|e| e.to_string())?;
            manifest.validate().map_err(|e| e.to_string())?;
            let asset_id = manifest.derive_asset_id().map_err(|e| e.to_string())?;
            let wire = manifest.to_canonical_bytes().map_err(|e| e.to_string())?;
            let decoded = AssetManifest::from_canonical_bytes(&wire).map_err(|e| e.to_string())?;
            if decoded != manifest {
                return Err("canonical binary roundtrip mismatch".to_string());
            }
            println!("VernamAsset Manifest VERIFIED");
            println!("  File:              {file_path}");
            println!("  AssetId:           {asset_id}");
            println!("  Symbol / Name:     {} ({})", manifest.symbol, manifest.name);
            println!("  SupplyPolicy:      {:?}", manifest.supply_policy);
            println!("  PrivacyMode:       {}", manifest.privacy_mode.as_str());
            println!("  100% Trustless:    {}", manifest.is_100pct_trustless());
            println!("  CanonicalWire:     {} bytes", wire.len());
            Ok(())
        }
        _ => {
            println!("Usage:");
            println!("  vernam-kit asset create [--symbol SYM] [--name NAME] [--supply N] [--decimals 8]");
            println!("                          [--policy fixed|fixed-cap|mintable|tail] [--burn-bps BPS]");
            println!("                          [--privacy express|vault|spdz] [--creator <addr>] [--out path.json]");
            println!("  vernam-kit asset verify <manifest.json>");
            Ok(())
        }
    }
}

fn cmd_subnet(args: &[String]) -> Result<(), String> {
    use vernam_subnet_kit::sovereign_subnet::{
        ExecutionEngine, MAX_ADAPTER_ID_LEN, MAX_SUBNET_JSON_BYTES, SubnetPreset,
        VernamSubnetManifest,
    };

    let sub = args.first().map(|s| s.as_str()).unwrap_or("help");
    let rest = if args.len() > 1 { &args[1..] } else { &[] };

    match sub {
        "init" => {
            let network = parse_network_flag(rest)?;
            let preset_str = get_flag(rest, "--preset")
                .unwrap_or_else(|| "ai-agent-swarm".to_string())
                .to_ascii_lowercase();
            let (preset, default_name) = match preset_str.as_str() {
                "ai-agent-swarm" => (SubnetPreset::AiAgentSwarm, "vernam-ai-agent-swarm"),
                "private-stablecoin" => {
                    (SubnetPreset::PrivateStablecoin, "vernam-private-stablecoin")
                }
                "compute-market" => (SubnetPreset::ComputeMarket, "vernam-compute-market"),
                "institutional-bft" => (SubnetPreset::InstitutionalBft, "vernam-institutional-bft"),
                "minimal-cash" => (SubnetPreset::MinimalCash, "vernam-minimal-cash"),
                other => {
                    return Err(format!(
                        "invalid --preset '{other}' (expected ai-agent-swarm, private-stablecoin, compute-market, institutional-bft, or minimal-cash)"
                    ));
                }
            };
            let name = get_flag(rest, "--name").unwrap_or_else(|| default_name.to_string());
            let creator_nonce: u64 = match get_flag(rest, "--nonce") {
                Some(s) => s
                    .parse()
                    .map_err(|_| format!("invalid --nonce '{s}' (expected u64)"))?,
                None => 0,
            };
            let creator = resolve_creator_arg(rest, network, b"VRNM-CLI-SUBNET-CREATOR-V1", &name)?;

            let mut manifest =
                preset.build_manifest(&name, network.chain_id(), creator, creator_nonce);
            if has_flag(rest, "--x402") {
                manifest.agent_connectors.x402_enabled = true;
            }
            if has_flag(rest, "--mcp") {
                manifest.agent_connectors.mcp_tool_server = true;
            }
            if let Some(custom_cmd) = get_flag(rest, "--custom-stf") {
                let trimmed = custom_cmd.trim();
                if trimmed.is_empty() {
                    return Err("--custom-stf command cannot be empty".to_string());
                }
                let mut stf_h = Sha3_256::new();
                stf_h.update(b"VRNM-CLI-CUSTOM-STF-V1");
                stf_h.update(trimmed.as_bytes());
                let deterministic_hash = stf_h.finalize();
                let adapter_id: String = trimmed
                    .chars()
                    .filter(|c| (0x20..=0x7E).contains(&(*c as u32)))
                    .take(MAX_ADAPTER_ID_LEN)
                    .collect();
                if adapter_id.is_empty() {
                    return Err("--custom-stf must contain printable ASCII characters".to_string());
                }
                manifest = manifest.with_execution(ExecutionEngine::CustomStfAdapter {
                    adapter_id,
                    max_step_ms: 5_000,
                    max_payload_bytes: 65_536,
                    deterministic_hash,
                });
            }

            manifest.validate().map_err(|e| e.to_string())?;
            let subnet_id = manifest.derive_subnet_id().map_err(|e| e.to_string())?;
            let manifest_hash = manifest.manifest_hash().map_err(|e| e.to_string())?;
            let canonical_bytes = manifest.to_canonical_bytes().map_err(|e| e.to_string())?;
            let json = manifest.to_json().map_err(|e| e.to_string())?;
            let reparsed = VernamSubnetManifest::from_json(&json).map_err(|e| e.to_string())?;
            if reparsed != manifest {
                return Err(
                    "internal error: VernamSubnetManifest JSON roundtrip mismatch".to_string(),
                );
            }

            if let Some(out_path) = get_flag(rest, "--out") {
                let out_p = Path::new(&out_path);
                write_file_atomic_0600(out_p, format!("{json}\n").as_bytes())
                    .map_err(|e| format!("failed to write subnet manifest to '{out_path}': {e}"))?;
            }

            println!("VernamSubnetManifest v6.1 Initialized (6-Axis Sovereign Subnet)");
            println!("  SubnetId:          {subnet_id}");
            println!("  ManifestHash:      {}", cli_hex_32(&manifest_hash));
            println!("  Preset / Name:     {preset_str} / {}", manifest.name);
            println!("  Axis 1 Consensus:  {:?}", manifest.consensus);
            println!("  Axis 2 Crypto:     {:?}", manifest.crypto_suite);
            println!("  Axis 3 Privacy:    {:?}", manifest.privacy);
            println!("  Axis 4 Fees:       {:?}", manifest.fee_model);
            println!("  Axis 5 Execution:  {:?}", manifest.execution);
            println!(
                "  Axis 6 Connectors: x402={}, mcp={}, it_stream_hub={}, a2a={}, max_tps={}",
                manifest.agent_connectors.x402_enabled,
                manifest.agent_connectors.mcp_tool_server,
                manifest.agent_connectors.it_stream_hub,
                manifest.agent_connectors.a2a_discovery,
                manifest.agent_connectors.max_tps_target
            );
            println!(
                "  Turnstile Safety:  HARD GROSS Delta_out <= deposited escrow, T_maturity={} s, nullifier replay lock, 1-of-N fraud freeze",
                manifest.exit_maturity_secs
            );
            println!("  CanonicalWire:     {} bytes", canonical_bytes.len());
            if let Some(out_path) = get_flag(rest, "--out") {
                println!("  WrittenTo:         {out_path}");
            }
            println!("  CanonicalJSON:");
            println!("{json}");
            Ok(())
        }
        "verify" => {
            let file_path = get_flag(rest, "--file")
                .or_else(|| rest.first().cloned())
                .ok_or_else(|| "usage: vernam-kit subnet verify <manifest.json>".to_string())?;
            let bytes =
                read_bounded_regular_file(Path::new(&file_path), MAX_SUBNET_JSON_BYTES as u64)?
                    .ok_or_else(|| format!("failed to read '{file_path}': file not found"))?;
            let raw = String::from_utf8(bytes)
                .map_err(|e| format!("failed to decode '{file_path}' as UTF-8: {e}"))?;
            let manifest = VernamSubnetManifest::from_json(&raw).map_err(|e| e.to_string())?;
            manifest.validate().map_err(|e| e.to_string())?;
            let subnet_id = manifest.derive_subnet_id().map_err(|e| e.to_string())?;
            let manifest_hash = manifest.manifest_hash().map_err(|e| e.to_string())?;
            let wire = manifest.to_canonical_bytes().map_err(|e| e.to_string())?;
            let decoded =
                VernamSubnetManifest::from_canonical_bytes(&wire).map_err(|e| e.to_string())?;
            if decoded != manifest {
                return Err("canonical binary roundtrip mismatch".to_string());
            }

            println!("VernamSubnetManifest VERIFIED");
            println!("  File:              {file_path}");
            println!("  SubnetId:          {subnet_id}");
            println!("  ManifestHash:      {}", cli_hex_32(&manifest_hash));
            println!(
                "  Name / ChainId:    {} (chain_id={})",
                manifest.name, manifest.chain_id
            );
            println!("  Axis 1 Consensus:  {:?}", manifest.consensus);
            println!("  Axis 2 Crypto:     {:?}", manifest.crypto_suite);
            println!("  Axis 3 Privacy:    {:?}", manifest.privacy);
            println!("  Axis 4 Fees:       {:?}", manifest.fee_model);
            println!("  Axis 5 Execution:  {:?}", manifest.execution);
            println!(
                "  Axis 6 Connectors: x402={}, mcp={}, it_stream_hub={}, a2a={}, max_tps={}",
                manifest.agent_connectors.x402_enabled,
                manifest.agent_connectors.mcp_tool_server,
                manifest.agent_connectors.it_stream_hub,
                manifest.agent_connectors.a2a_discovery,
                manifest.agent_connectors.max_tps_target
            );
            println!(
                "  Turnstile Safety:  HARD GROSS Delta_out <= deposited escrow, T_maturity={} s, nullifier replay lock",
                manifest.exit_maturity_secs
            );
            println!("  CanonicalWire:     {} bytes", wire.len());
            Ok(())
        }
        _ => {
            println!("Usage:");
            println!("  vernam-kit subnet init [--preset ai-agent-swarm|private-stablecoin|compute-market|institutional-bft|minimal-cash]");
            println!("                         [--name NAME] [--x402] [--mcp] [--custom-stf <cmd>] [--out subnet.json]");
            println!("  vernam-kit subnet verify <manifest.json>");
            Ok(())
        }
    }
}

#[cfg(not(feature = "mainnet"))]
fn cmd_x402_demo() -> Result<(), String> {
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Arc, Mutex};
    use vernam_rs::agent_capability::{
        AgentCapabilityCert, CAP_DOMAIN_EXPRESS, CAP_DOMAIN_STREAM_CHANNEL,
    };
    use vernam_rs::ct_hardening::ZeroizeU128Vec;
    use vernam_rs::field::PRIME_P;
    use vernam_rs::it_stream_channel::ItStreamChannel;
    use vernam_rs::ots_sig::{OtsMerkleTree, OtsSecretSeed};
    use vernam_subnet_kit::x402_agent_gateway::{
        DetachedPayeeChannel, X402AgentClient, X402Error, X402McpServer, X402ServerConfig,
    };

    let t0 = Instant::now();
    println!("==============================================================================");
    println!("Vernam v6.1 Live x402 V2 (HTTP 402) + MCP JSON-RPC 2.0 Paid-Tool Agent Demo");
    println!("==============================================================================");

    let network = Network::Testnet;
    let chain_id = network.chain_id();
    let current_epoch = 7u64;

    let owner_seed = OtsSecretSeed::from_parts([0x11u8; 32], [0x22u8; 32]);
    let owner_tree = OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4)
        .map_err(|e| e.to_string())?;
    let agent_seed = OtsSecretSeed::from_parts([0x33u8; 32], [0x44u8; 32]);
    let agent_tree = OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4)
        .map_err(|e| e.to_string())?;
    let server_recipient = derive_deterministic_cli_addr(b"VRNM-X402-DEMO-SERVER", "mcp-gateway");

    let cert = AgentCapabilityCert::issue_signed(
        &owner_tree,
        &owner_seed,
        0,
        agent_tree.public_key(),
        chain_id,
        4,
        1,
        100,
        5_000,
        500,
        2_000,
        CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
        vec![*server_recipient.as_bytes()],
        1,
    )
    .map_err(|e| format!("failed to issue AgentCapabilityCert: {e}"))?;

    println!(
        "[1/5] Cold-signed AgentCapabilityCert issued (cert_id={}.., max_per_tx=500 vern, max_per_epoch=2,000 vern, cap=5,000 vern)",
        &cli_hex_32(&cert.cert_id)[..16]
    );

    let pads: Vec<u128> = (1u128..=32)
        .map(|i| (i.wrapping_mul(0x1234_5678_9ABC_DEF1)) % PRIME_P)
        .collect();
    let payer_ch = ItStreamChannel::open_with_pre_shared_pads(
        6001,
        cert.header,
        current_epoch,
        cert.header.session_key_root,
        *server_recipient.as_bytes(),
        5_000,
        2_000,
        ZeroizeU128Vec::new(pads.clone()),
    )
    .map_err(|e| format!("failed to open ItStreamChannel: {e}"))?;
    let detached_payee = DetachedPayeeChannel::new(
        payer_ch.channel_id,
        payer_ch.delegation,
        payer_ch.payer_addr,
        payer_ch.payee_addr,
        payer_ch.deposit,
        payer_ch.payer_hash_anchor,
        payer_ch.cw_r(),
        ZeroizeU128Vec::new(pads),
    )
    .map_err(|e| format!("failed to init DetachedPayeeChannel: {e}"))?;

    let mut cfg = X402ServerConfig::new("vernam-v6-x402-mcp-demo", network, server_recipient);
    cfg.current_epoch = current_epoch;
    let server = X402McpServer::new(cfg);
    server
        .register_detached_stream_channel(detached_payee, cert.clone())
        .map_err(|e| e.to_string())?;

    let drain_execs = Arc::new(AtomicU64::new(0));
    let drain_ref = Arc::clone(&drain_execs);
    server
        .register_tool(
            "quote_oracle",
            "Signed post-quantum price quote (100 vern)",
            100,
            Arc::new(|args| Ok(format!("quote_ok:{args}"))),
        )
        .map_err(|e| e.to_string())?;
    server
        .register_tool(
            "verify_proof",
            "Verify compact fraud/DAS proof (250 vern)",
            250,
            Arc::new(|args| Ok(format!("proof_verified:{args}"))),
        )
        .map_err(|e| e.to_string())?;
    server
        .register_tool(
            "drain_treasury",
            "Adversarial over-cap prompt-injection bait (5,000 vern > max_per_tx=500)",
            5_000,
            Arc::new(move |_| {
                drain_ref.fetch_add(1, Ordering::Relaxed);
                Ok("SHOULD_NEVER_EXECUTE".to_string())
            }),
        )
        .map_err(|e| e.to_string())?;

    let handle = server
        .bind_and_spawn("127.0.0.1:0")
        .map_err(|e| format!("failed to bind x402 localhost TCP server: {e}"))?;
    let addr_str = handle.local_addr().to_string();
    println!(
        "[2/5] Live X402McpServer listening on tcp://{addr_str} (0 shared Rust memory with agent)"
    );

    let mut client = X402AgentClient::new(network, cert, agent_seed, agent_tree, current_epoch)
        .map_err(|e| e.to_string())?;
    client
        .attach_stream_channel(Arc::new(Mutex::new(payer_ch)))
        .map_err(|e| e.to_string())?;

    let init_resp = client
        .call_mcp_initialize(&addr_str, 1)
        .map_err(|e| e.to_string())?;
    let list_resp = client
        .call_mcp_tools_list(&addr_str, 2)
        .map_err(|e| e.to_string())?;
    if !init_resp.contains("vernam-v6-x402-mcp-demo") || !list_resp.contains("quote_oracle") {
        handle.shutdown();
        return Err("MCP initialize / tools/list handshake failed".to_string());
    }
    println!(
        "[3/5] MCP JSON-RPC 2.0 handshake OK (`initialize` + `tools/list` discovered 3 paid tools)"
    );

    let calls = [
        (3u64, "quote_oracle", "{\"pair\":\"VRNM/USD\"}", 100u64),
        (4u64, "verify_proof", "{\"shard\":42}", 250u64),
        (5u64, "quote_oracle", "{\"pair\":\"BTC/VRNM\"}", 100u64),
    ];
    let mut expected_remaining = 5_000u64;
    for (rpc_id, tool, tool_args, price) in calls {
        let out = client
            .call_mcp_tool(&addr_str, rpc_id, tool, tool_args)
            .map_err(|e| format!("paid MCP tool '{tool}' failed: {e}"))?;
        let receipt = out
            .receipt
            .ok_or_else(|| format!("missing X-PAYMENT-RESPONSE receipt for '{tool}'"))?;
        if out.status != 200 || !server.verify_receipt(&receipt) {
            handle.shutdown();
            return Err(format!(
                "invalid HTTP 200 / receipt verification for '{tool}'"
            ));
        }
        expected_remaining -= price;
        if receipt.remaining_channel_balance != expected_remaining {
            handle.shutdown();
            return Err("stream channel balance mismatch".to_string());
        }
        println!(
            "      -> HTTP 402 -> ItStreamChannel micro-tick ({price} vern, 0 L1 fee) -> HTTP 200 `{tool}` | remaining={expected_remaining} vern | receipt=VERIFIED"
        );
    }
    let (settled_count, settled_vern) = server.settlement_stats();
    println!(
        "[4/5] Settled {settled_count} paid MCP calls ({settled_vern} vern total) via Pure-IT CW-MAC + WOTS+ checkpoints"
    );

    let attack_res = client.call_mcp_tool(&addr_str, 6, "drain_treasury", "{\"steal\":true}");
    match attack_res {
        Err(X402Error::PerTxCapExceeded { price, max_per_tx }) => {
            if drain_execs.load(Ordering::Relaxed) != 0 {
                handle.shutdown();
                return Err("drain_treasury executed despite PerTxCapExceeded!".to_string());
            }
            let (after_count, after_vern) = server.settlement_stats();
            if after_count != settled_count || after_vern != settled_vern {
                handle.shutdown();
                return Err(
                    "ticks or settlement mutated during blocked prompt injection!".to_string(),
                );
            }
            println!(
                "[5/5] Prompt-injection over-cap spend BLOCKED BEFORE SIGNING: PerTxCapExceeded {{ price: {price}, max_per_tx: {max_per_tx} }} | server_execs=0 | extra_ticks=0"
            );
        }
        other => {
            handle.shutdown();
            return Err(format!(
                "expected PerTxCapExceeded on prompt-injection attack, got: {other:?}"
            ));
        }
    }

    handle.shutdown();
    println!(
        "PASS: x402 V2 + MCP Agent Payment Gateway demo verified end-to-end in {:.1} ms.",
        t0.elapsed().as_secs_f64() * 1_000.0
    );
    Ok(())
}

#[cfg(not(feature = "mainnet"))]
fn cmd_vm_bench() -> Result<(), String> {
    use std::hint::black_box;
    use vernam_subnet_kit::sovereign_vm::{
        VernamCustomVm, VmAssetCapability, VmExecutionContext, VmKvStore, VmOp, VmScratchpad,
        VmSubnetEngine,
    };

    println!("=== Vernam (VRNM) v6.1 ASI-Speed Capability-Safe Custom-Code Micro-VM ===");
    if VmOp::has_external_call_opcode() {
        return Err("ISA violation: external call opcode present".to_string());
    }
    let script = r#"
        LOAD_ARG r0, 0
        LOAD_ARG r1, 1
        KV_GET r2, 10
        ADD r2, r2, r0
        FIELD_MUL r3, r2, r1
        KV_PUT 10, r2
        MOV r0, r3
        HALT
    "#;

    let mut engine = VmSubnetEngine::new("asi-speed-vm", 100_000).map_err(|e| format!("{e}"))?;
    let compile_iters: u128 = 500;
    let t0 = Instant::now();
    let mut last_id = [0u8; 32];
    for _ in 0..compile_iters {
        last_id = engine
            .deploy_program_fast(black_box(script))
            .map_err(|e| format!("fast deploy failed: {e}"))?;
    }
    let compile_ns = t0.elapsed().as_nanos().max(1);
    let avg_deploy_us = (compile_ns as f64) / (compile_iters as f64 * 1_000.0);
    black_box(last_id);

    let prog = engine
        .registry()
        .get(&last_id)
        .ok_or_else(|| "deployed program missing".to_string())?
        .clone();
    let mut kv = VmKvStore::new();
    kv.put(10, 1).map_err(|e| format!("{e}"))?;
    let mut scratch = VmScratchpad::new();
    let ctx = VmExecutionContext {
        sender_id: 1,
        timestamp_secs: 1_700_000_000,
        block_height: 1,
        gas_limit: 500,
        args: vec![3, 7],
        capabilities: vec![],
    };

    let exec_iters: u128 = 200_000;
    let t1 = Instant::now();
    let mut acc: u128 = 0;
    for _ in 0..exec_iters {
        let summary = VernamCustomVm::execute_with_scratch(
            black_box(&prog),
            black_box(&ctx),
            &mut kv,
            &mut scratch,
        )
        .map_err(|e| format!("exec failed: {e}"))?;
        acc = acc.wrapping_add(summary.return_value);
    }
    let exec_secs = t1.elapsed().as_secs_f64().max(1e-9);
    let execs_per_sec = (exec_iters as f64) / exec_secs;
    let ns_per_exec = (exec_secs * 1e9) / (exec_iters as f64);
    black_box(acc);

    let cap_script = r#"
        LOAD_ARG r0, 0
        LOAD_ARG r1, 1
        KV_PUT 99, r1
        EMIT_TRANSFER 0, r0, r1
        HALT
    "#;
    let cap_id = engine
        .deploy_program_fast(cap_script)
        .map_err(|e| format!("{e}"))?;
    let cap_prog = engine
        .registry()
        .get(&cap_id)
        .ok_or_else(|| "cap prog missing".to_string())?
        .clone();
    let mut kv_cap = VmKvStore::new();
    let breach_ctx = VmExecutionContext {
        sender_id: 1,
        timestamp_secs: 1_700_000_000,
        block_height: 2,
        gas_limit: 500,
        args: vec![42, 1_000],
        capabilities: vec![VmAssetCapability {
            asset_id: [0u8; 32],
            max_amount: 500,
            allowed_recipients: vec![42],
            allow_any_recipient: false,
        }],
    };
    let breach_res = VernamCustomVm::execute(&cap_prog, &breach_ctx, &mut kv_cap);
    if breach_res.is_ok() || kv_cap.get(99).is_some() {
        return Err("capability cap breach failed to roll back KV state atomically".to_string());
    }

    println!("  Zero-Reentrancy ISA  : PASS (has_external_call_opcode=false, 0 floats, #![forbid(unsafe_code)])");
    println!(
        "  Compile+Deploy Speed : {:.2} us/op ({} iters, single-pass text -> verified bytecode + SHA3-256 id)",
        avg_deploy_us, compile_iters
    );
    println!(
        "  Single-Core Exec TPS : {:.0} execs/sec ({:.1} ns/exec, {} iters, zero-alloc VmScratchpad)",
        execs_per_sec, ns_per_exec, exec_iters
    );
    println!("  Capability Rollback  : PASS (over-cap 1000 > 500 rejected, KV key 99 rolled back cleanly)");
    Ok(())
}

#[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
fn cmd_trillion_bench() -> Result<(), String> {
    use vernam_subnet_kit::trillion_stream_mesh::{MultiCoreMeshConfig, MultiCoreStreamMesh};

    println!("=== Vernam (VRNM) v6.1 Multi-Core Lock-Free L1+L2 Netted Stream Mesh ===");
    let cfg = MultiCoreMeshConfig {
        num_workers: 0,
        channels_per_worker: 1,
        ticks_per_channel: 65_536,
        unit_amount_per_tick: 10,
        cheater_bond_per_channel: 50_000,
        fast_cw_checkpoint_interval: 32_768,
        target_netting_ratio: 1_000_000,
        ..MultiCoreMeshConfig::default()
    };
    let mesh = MultiCoreStreamMesh::new(cfg).map_err(|e| format!("{e}"))?;
    let dual = mesh.run_dual_lane_benchmark().map_err(|e| format!("{e}"))?;

    for (label, rep) in [
        (
            "Pure-IT FastCwStreamLane (CW-MAC + pad burn + WOTS+ ckpt)",
            &dual.fast_cw_lane,
        ),
        (
            "Full ItStreamChannel (SHA3 chain + CW-MAC + pad burn + WOTS+)",
            &dual.full_it_channel,
        ),
    ] {
        if !rep.conservation_verified {
            return Err(format!("{label}: balance conservation check failed"));
        }
        println!("[Lane] {label}");
        println!(
            "  Full-Lifecycle E2E   : {} ticks/sec (incl. OTP pad gen + WOTS+ keygen {:.3}s + exec {:.3}s + L1 settle {:.3}s = {:.3}s total | {} workers, {} ticks, {} WOTS+ ckpts)",
            rep.measured_end_to_end_tps,
            rep.setup_secs,
            rep.execution_secs,
            rep.settlement_secs,
            rep.total_wall_secs,
            rep.num_workers,
            rep.total_ticks,
            rep.total_wots_checkpoints
        );
        println!(
            "  Steady-State Ticks   : {} ticks/sec (pre-provisioned pads tick-only | measured L1 settle={} dual-WOTS+ L1 tx/sec)",
            rep.measured_local_tps,
            rep.measured_l1_settlement_tps
        );
        println!(
            "  1 Trillion TPS Fleet : {} machines (honest full-lifecycle E2E; steady-state tick-only={}) | L1 open+close (2 tx/ch) @ {}:1 = {} L1 TPS ({:.3}%) | @ 1,000,000:1 = {} L1 TPS ({:.3}% of ref 1.024B L1 target)",
            rep.machines_for_1t_tps,
            rep.machines_for_1t_tps_steady_state,
            rep.measured_netting_compression_ratio,
            rep.required_l1_settlement_tps_at_measured_netting,
            rep.l1_capacity_utilization_pct_at_measured_netting,
            rep.required_l1_settlement_tps,
            rep.l1_capacity_utilization_pct
        );
        println!(
            "  Conservation & Anti-DCE : {} == {} (PASS) | checksum=0x{:032x}",
            rep.initial_deposits_sum, rep.final_balances_sum, rep.anti_dce_checksum
        );
        println!("  Scope Note           : {}", rep.honest_disclosure);
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let cmd = args.first().map(|s| s.as_str()).unwrap_or("help");
    let rest = if args.len() > 1 { &args[1..] } else { &[] };

    let res = match cmd {
        "asset" => cmd_asset(rest),
        "subnet" => cmd_subnet(rest),
        #[cfg(not(feature = "mainnet"))]
        "vm-bench" => cmd_vm_bench(),
        #[cfg(feature = "mainnet")]
        "vm-bench" => Err("H-17: `vm-bench` is disabled in mainnet builds".to_string()),
        #[cfg(not(feature = "mainnet"))]
        "x402-demo" => cmd_x402_demo(),
        #[cfg(feature = "mainnet")]
        "x402-demo" => Err("H-17: `x402-demo` is disabled in mainnet builds".to_string()),
        #[cfg(all(feature = "bench-sim", not(feature = "mainnet")))]
        "trillion-bench" => cmd_trillion_bench(),
        #[cfg(not(all(feature = "bench-sim", not(feature = "mainnet"))))]
        "trillion-bench" => Err(
            "H-17: `trillion-bench` is disabled in mainnet builds (requires feature `bench-sim` without `mainnet`)"
                .to_string(),
        ),
        "help" | "-h" | "--help" => {
            print_help();
            Ok(())
        }
        other => Err(format!(
            "unknown vernam-kit command '{other}' (run `vernam-kit help`)"
        )),
    };

    if let Err(err) = res {
        eprintln!("error: {err}");
        process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_r14_l02_zero_address_and_mainnet_missing_creator_rejected() {
        // Reject all-zero hex address (with or without 0x prefix).
        let zero_hex = "00".repeat(32);
        assert!(parse_address_arg(&zero_hex, Network::Mainnet).is_err());
        assert!(parse_address_arg(&format!("0x{zero_hex}"), Network::Testnet).is_err());

        // Reject all-zero Bech32m address.
        let zero_bech = VernamAddress::ZERO.to_bech32m(Network::Mainnet);
        assert!(parse_address_arg(&zero_bech, Network::Mainnet).is_err());

        // Valid non-zero hex address passes.
        let non_zero_hex = "11".repeat(32);
        let parsed = parse_address_arg(&non_zero_hex, Network::Mainnet).unwrap();
        assert_eq!(parsed, VernamAddress::from_bytes([0x11u8; 32]));

        // Mainnet without --creator fails closed (refuses unspendable deterministic fallback).
        let empty: Vec<String> = Vec::new();
        assert!(resolve_creator_arg(&empty, Network::Mainnet, b"DOM", "TEST").is_err());

        // Testnet without --creator succeeds deterministically with non-zero address.
        let dev_creator = resolve_creator_arg(&empty, Network::Testnet, b"DOM", "TEST").unwrap();
        assert_ne!(dev_creator, VernamAddress::ZERO);

        // Mainnet with explicit valid --creator succeeds.
        let args = vec!["--creator".to_string(), non_zero_hex];
        let main_creator = resolve_creator_arg(&args, Network::Mainnet, b"DOM", "TEST").unwrap();
        assert_eq!(main_creator, VernamAddress::from_bytes([0x11u8; 32]));
    }

    #[cfg(unix)]
    #[test]
    fn test_r14_m01_bounded_regular_file_uses_arch_o_nofollow_and_rejects_symlinks() {
        use std::os::unix::fs::symlink;

        let dir = env::temp_dir().join(format!("vernam_kit_m01_test_{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let target = dir.join("manifest.json");
        let link = dir.join("manifest_link.json");
        fs::write(&target, b"{\"ok\":true}").unwrap();
        symlink(&target, &link).unwrap();

        // Regular file succeeds.
        let data = read_bounded_regular_file(&target, 1024).unwrap().unwrap();
        assert_eq!(data, b"{\"ok\":true}");

        // Symlink MUST be rejected.
        assert!(read_bounded_regular_file(&link, 1024).is_err());

        let _ = fs::remove_dir_all(&dir);
    }
}
