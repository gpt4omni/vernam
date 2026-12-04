//! Vernam (VRNM) v6.1 Benchmark & Localnet Chaos CLI (`vernam-bench`).
//!
//! Hosts the multi-track honest benchmark suite (`hyper`), 100ms delay-pipe TCP proof
//! (`wan-sol`), and 4-node TCP fault-injection chaos + adversarial parser fuzz suite
//! (`localnet-chaos`) outside the core `vernam-rs` L1 binary.

use std::env;
use std::path::PathBuf;
use std::process;
use std::time::Instant;

use vernam_bench::fuzzer::{FuzzConfig, run_continuous_fuzzer};
use vernam_bench::hyper_bench::{run_hyper_benchmark, run_wan_sol_benchmark};
use vernam_bench::localnet_harness::{
    LocalnetController, run_adversarial_parser_fuzz_suite, run_wan_sol_tcp_proof,
};
use vernam_rs::address::Network;
use vernam_rs::agent_capability::{CAP_DOMAIN_STREAM_CHANNEL, SessionDelegationHeader};
use vernam_rs::durable_session_l1::{Durable100xConfig, run_durable_100x_bench_in_dir};
use vernam_rs::field::random_nonzero_field_elem;
use vernam_rs::it_stream_channel::{
    ItStreamChannel, STREAM_CHECKPOINT_INTERVAL, benchmark_l2_stream_ticks_per_sec_detailed,
};
use vernam_rs::spdz_mpc::{ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine};
use vernam_rs::spdz_simd_batch::{SoaSpdzBatch, SpdzSimdBatchVerifier, active_simd_backend};
use vernam_rs::storage::run_prod_l1_durable_kernel_bench;
use vernam_rs::tokenomics::VERN_PER_VRNM;

fn fmt_vrnm(verns: u64) -> String {
    format!("{:.4} VRNM", verns as f64 / VERN_PER_VRNM as f64)
}

fn print_help() {
    println!(
        r#"Vernam (VRNM) v6.1 Honest Benchmark & Localnet Chaos CLI (`vernam-bench`)

USAGE:
  vernam-bench [COMMAND]

COMMANDS:
  hyper           Run honest multi-track benchmark suite (L1 SIMD, SPDZ, TCP, 2D-RS-DAS, L2 Streams, Track G Durable L1)
  durable-100x    Run Track H multi-shard SessionDelegatedDurableL1 benchmark (tmpfs + real NVMe btrfs fsync + cold reboot verify)
                  Options: [--shards S] [--waves W] [--txs-per-wave N] [--sessions K] (alias: durable-1000x)
  wan-sol         Run empirical 100ms cross-continent delay-pipe pipelined TCP proof
  localnet-chaos  Run live 4-node TCP fault-injection chaos + Glass-Break recovery + 2,000-iter parser fuzz suite
  fuzz            Run zero-dependency multi-core continuous mutation fuzzer across all 7 critical Vernam targets
                  Options: [--seconds N] [--threads T] [--seed S] [--corpus DIR]
  help            Show this help message
"#
    );
}

fn cmd_hyper() -> Result<(), String> {
    let report = run_hyper_benchmark();
    println!("{}", report.format_summary());

    let spdz_cfg = SpdzCommitteeConfig::default_for_parties(4).map_err(|e| format!("{e}"))?;
    let spdz_eng = SpdzProtocolEngine::new(spdz_cfg).map_err(|e| format!("{e}"))?;
    let commit = ItCwCommitmentScheme::new_random();
    let batch_n = 16_384usize;
    let auth_vals: Vec<_> = (0..batch_n)
        .map(|i| spdz_eng.deal_secret((i as u128) + 1).unwrap())
        .collect();
    let t_pack = Instant::now();
    let soa_batch = SoaSpdzBatch::from_auth_values(&auth_vals)
        .map_err(|e| format!("pack SoaSpdzBatch: {e}"))?;
    let spdz_pack_secs = t_pack.elapsed().as_secs_f64().max(1e-9);
    let verifier = SpdzSimdBatchVerifier::from_engine(&spdz_eng);
    let gamma = random_nonzero_field_elem();
    let t_spdz = Instant::now();
    verifier
        .verify_soa_batch(9001, &soa_batch, gamma, &commit)
        .map_err(|e| format!("SPDZ SIMD batch verify: {e:?}"))?;
    let spdz_verify_secs = t_spdz.elapsed().as_secs_f64().max(1e-9);
    let spdz_simd_cps = (batch_n as f64) / spdz_verify_secs;
    let spdz_pack_and_verify_cps = (batch_n as f64) / (spdz_pack_secs + spdz_verify_secs);

    let deleg = SessionDelegationHeader {
        chain_id: Network::Mainnet.chain_id(),
        shard_id: 0,
        epoch_start: 1,
        epoch_end: 100,
        max_spend_cap: 100_000_000,
        allowed_lane: CAP_DOMAIN_STREAM_CHANNEL,
        session_key_root: [0x11u8; 32],
    };
    let t_open = Instant::now();
    let mut ch = ItStreamChannel::open(
        1,
        deleg,
        10,
        [0x11u8; 32],
        [2u8; 32],
        10_000_000,
        1_000_000,
        10_000,
    )
    .map_err(|e| format!("{e}"))?;
    let channel_open_us = t_open.elapsed().as_secs_f64() * 1e6;
    let t_tick = Instant::now();
    for seq in 1..=10_000u64 {
        let tk = ch.emit_tick(10, seq, seq * 10).map_err(|e| format!("{e}"))?;
        ch.accept_tick(10, tk).map_err(|e| format!("{e}"))?;
    }
    let tick_ns = t_tick.elapsed().as_nanos() as f64 / 10_000.0;
    let full_tick_tps = 1e9 / tick_ns.max(1.0);
    // B-05: Execute 65,536 real ticks/thread (262,144 total ticks across 4 threads), genuinely
    // crossing the 32,768 WOTS+ checkpoint cadence without any silent 20,000 clamp!
    let l2_stream_4t = benchmark_l2_stream_ticks_per_sec_detailed(4, 65_536);

    println!("[F] AVX-512IFMA SPDZ SIMD Batch & Pure-IT L2 Streaming Payment Channels (In-Memory, 0 Network RTTs):");
    println!(
        "    SPDZ SIMD Batch ({:<18}): {:>12.2}M checks/s verify-only | {:>8.2}M checks/s pack+verify (1-core in-memory, 0 RTT; SoA pack {:.3} ms)",
        active_simd_backend(),
        spdz_simd_cps / 1e6,
        spdz_pack_and_verify_cps / 1e6,
        spdz_pack_secs * 1e3
    );
    println!(
        "    ItStreamChannel Setup (10k ticks)    : {:>12.1} us (one-time channel open + pad allocation)",
        channel_open_us
    );
    println!(
        "    ItStreamChannel 1T Full Tick         : {:>12.1} ns/tick ({:.2}M ticks/s; real SHA3-256 + CW-MAC + pad burn)",
        tick_ns,
        full_tick_tps / 1e6
    );
    println!(
        "    ItStreamChannel 4T Full Emit+Accept  : {:>12.2}M ticks/s ({} ticks x {}T = {} total ticks; {} WOTS+ checkpoints/thread at {}-tick cadence)",
        l2_stream_4t.tps / 1e6,
        l2_stream_4t.ticks_per_thread,
        l2_stream_4t.num_threads,
        l2_stream_4t.total_ticks,
        l2_stream_4t.checkpoints_per_thread,
        STREAM_CHECKPOINT_INTERVAL
    );

    let prod_l1 = run_prod_l1_durable_kernel_bench(20, 500)?;
    println!("{}", prod_l1.format_summary());
    if !prod_l1.reboot_verified {
        return Err("Track G crash-reboot verification failed!".to_string());
    }
    Ok(())
}

fn cmd_wan_sol() -> Result<(), String> {
    println!("========================================================================");
    println!("  VERNAM (VRNM) v6.1 - EMPIRICAL 100ms DELAY-PIPE TCP BENCHMARK");
    println!("  Zero External Crates | VRM3 Binary Wire | Sliding-Window Pipelined TCP");
    println!("========================================================================\n");

    let dag_wan = run_wan_sol_tcp_proof()?;
    println!("[1/2] Emulated Loopback Delay-Queue Star-Relay 2-Phase TCP DAG Microbench (UNSIGNED 16 B/tx Folded Payloads + Per-Validator WOTS+ Headers/Votes; 0 ms vs 100 ms):");
    println!(
        "  Loopback (0 ms RTT)   : {:>12.0} TPS | {:.2} B/tx per-link ({:.2} B/tx total 4-link fanout incl. inbound votes/ACKs; unsigned 16B payload) | avg wave={:.3} ms",
        dag_wan.local_0ms_bench.real_tcp_tps,
        dag_wan.local_0ms_bench.bytes_per_tx_wire,
        (dag_wan.local_0ms_bench.total_wire_bytes as f64)
            / (dag_wan.local_0ms_bench.total_txs.max(1) as f64),
        dag_wan.local_0ms_bench.avg_wave_latency_ms
    );
    println!(
        "  Delay Pipe (100 ms)   : {:>12.0} TPS | {:.2} B/tx per-link ({:.2} B/tx total 4-link fanout; unsigned 16B payload) | analytical 1,024-shard calc={:.2}B TPS ({:.1} Mbps/shard 3x+RS(8,12), {:.2} Mbps 176B beacon)",
        dag_wan.wan_100ms_bench.real_tcp_tps,
        dag_wan.per_link_bytes_per_tx,
        dag_wan.total_fanout_bytes_per_tx,
        dag_wan.projected_1024_shard_wan_tps / 1e9,
        dag_wan.per_shard_1m_tps_raw_mbps,
        dag_wan.global_1024_shard_beacon_mbps
    );
    println!("  Scope                 : {}\n", dag_wan.scope_disclaimer);

    let (lb, wan) = run_wan_sol_benchmark();
    println!("[2/2] 4-Validator (13-Thread) Single-Process Multi-Socket 2-Phase BFT Pipelined TCP (32 B/tx Per-Sender Symmetric PRF Auth, No Disk/fsync):");
    println!(
        "  Loopback (0 ms RTT)   : {:>12.0} TPS | p50={:.3} ms | {:.2} B/tx 3x fanout ({:.2} B/tx link) | {:.1} Mbps agg",
        lb.wall_tps, lb.p50_finality_ms, lb.wire_bytes_per_tx, lb.per_link_bytes_per_tx, lb.wire_mbps
    );
    println!(
        "  Delay Pipe (100 ms)   : {:>12.0} TPS (wall-clock) | RTT={} ms | W={} | {:.1} Mbps agg",
        wan.wall_tps, wan.wan_rtt_ms, wan.pipeline_window, wan.wire_mbps
    );
    Ok(())
}

fn cmd_localnet_chaos() -> Result<(), String> {
    println!("========================================================================");
    println!("  VERNAM (VRNM) v6.1 - LIVE MULTI-NODE TCP CHAOS & ADVERSARIAL FUZZING");
    println!("  Zero External Crates | VRM3 Binary Wire | Glass-Break Recovery");
    println!("========================================================================\n");

    println!("[1/2] Live 4-Node TCP Fault-Injection Chaos & Glass-Break Cartel Recovery");
    let chaos = LocalnetController::run_chaos_fault_injection()?;
    println!(
        "  <= f Crash Liveness        : {} waves committed uninterrupted",
        chaos.liveness_waves_under_f_crash
    );
    println!(
        "  Corrupted VRM3 Frame       : caught={} (16-byte single-use CW-MAC rejected)",
        chaos.corrupted_tcp_frames_rejected
    );
    println!(
        "  UniversalFraudCert Size    : {} B (hard cap <= 4,096 B)",
        chaos.fraud_cert_bytes
    );
    println!(
        "  Offending Cartel Slashed   : {} (100% bond burn)",
        fmt_vrnm(chaos.cartel_bonds_burned_vern)
    );
    println!(
        "  Reconstituted Committee    : {:?}",
        chaos.reconstituted_committee
    );
    println!(
        "  Recovery Fork Choice Won   : {} | Coins Lost/Inflated: {}\n",
        chaos.recovery_fork_choice_won, chaos.coins_lost_or_inflated
    );

    println!("[2/2] Deterministic Adversarial Parser Fuzz Suite (2,000 Iterations)");
    let fuzz = run_adversarial_parser_fuzz_suite(2_000);
    println!(
        "  Total Malformed Inputs     : {} | Panics: {} | Forged/Trunc Accepted: {} | Wire Rejected: {} | DAG Rejected: {} | Fraud Rejected: {} | JSON Bombs Survived: {}\n",
        fuzz.iterations,
        fuzz.panics,
        fuzz.forged_or_truncated_accepted,
        fuzz.wire_frames_rejected,
        fuzz.dag_batches_rejected + fuzz.dag_headers_rejected,
        fuzz.fraud_certs_rejected,
        fuzz.json_bombs_survived
    );
    if fuzz.panics != 0
        || fuzz.forged_or_truncated_accepted != 0
        || chaos.coins_lost_or_inflated != 0
        || !chaos.recovery_fork_choice_won
    {
        return Err("localnet-chaos invariant failed!".to_string());
    }
    println!("========================================================================");
    println!("  VERNAM v6.1 LOCALNET CHAOS & PARSER FUZZ SUITE PASSED (0 PANICS, 0 COINS LOST).");
    println!("========================================================================");
    Ok(())
}

fn parse_u64_seed(raw: &str) -> Result<u64, String> {
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex seed '{raw}': {e}"))
    } else {
        raw.parse::<u64>()
            .map_err(|e| format!("invalid integer seed '{raw}': {e}"))
    }
}

fn cmd_fuzz(args: &[String]) -> Result<(), String> {
    let mut cfg = FuzzConfig::default();
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--seconds" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "missing value for --seconds".to_string())?;
                cfg.seconds = v
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --seconds '{v}': {e}"))?;
                if cfg.seconds == 0 {
                    return Err("--seconds must be >= 1".to_string());
                }
            }
            "--threads" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "missing value for --threads".to_string())?;
                cfg.threads = v
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --threads '{v}': {e}"))?;
                if cfg.threads == 0 {
                    return Err("--threads must be >= 1".to_string());
                }
            }
            "--seed" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "missing value for --seed".to_string())?;
                cfg.seed = parse_u64_seed(v)?;
            }
            "--corpus" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "missing value for --corpus".to_string())?;
                cfg.corpus_dir = Some(PathBuf::from(v));
            }
            other => {
                return Err(format!(
                    "unknown fuzz option '{other}' (expected --seconds, --threads, --seed, --corpus)"
                ));
            }
        }
        i += 1;
    }

    let report = run_continuous_fuzzer(&cfg)?;
    println!("{}", report.format_summary());
    if !report.crashes.is_empty() {
        return Err(format!(
            "continuous fuzzer caught {} crash(es) / invariant breach(es)",
            report.crashes.len()
        ));
    }
    Ok(())
}

fn cmd_durable_100x(args: &[String]) -> Result<(), String> {
    let mut cfg = Durable100xConfig::default();
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--shards" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "missing value for --shards".to_string())?;
                cfg.num_shards = v
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --shards '{v}': {e}"))?;
            }
            "--waves" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "missing value for --waves".to_string())?;
                cfg.waves = v
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --waves '{v}': {e}"))?;
            }
            "--txs-per-wave" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "missing value for --txs-per-wave".to_string())?;
                cfg.txs_per_wave_per_shard = v
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --txs-per-wave '{v}': {e}"))?;
            }
            "--sessions" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "missing value for --sessions".to_string())?;
                cfg.sessions_per_shard = v
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --sessions '{v}': {e}"))?;
            }
            other => {
                return Err(format!(
                    "unknown durable-100x option '{other}' (expected --shards, --waves, --txs-per-wave, --sessions)"
                ));
            }
        }
        i += 1;
    }

    println!("========================================================================");
    println!("  VERNAM (VRNM) v6.2 - TRACK H MULTI-SHARD DURABLE KERNEL L1 BENCHMARK");
    println!("  Cold WOTS+ Delegation | AVX-512IFMA CW-MAC | Real DurableKernel fsync");
    println!("========================================================================\n");

    // 1. Run on tmpfs (/dev/shm or /tmp)
    let tmpfs_base = if std::path::Path::new("/dev/shm").is_dir() {
        PathBuf::from("/dev/shm")
    } else {
        std::env::temp_dir()
    };
    let tmpfs_report = run_durable_100x_bench_in_dir("Track H tmpfs Durable L1", &tmpfs_base, cfg)?;
    println!("{}\n", tmpfs_report.format_summary());
    if !tmpfs_report.reboot_verified {
        return Err("Track H tmpfs cold-reboot verification failed!".to_string());
    }

    // 2. Run on real non-volatile disk (NVMe btrfs under $HOME/.cache/vernam-bench-tmp)
    let home = env::var("HOME").unwrap_or_else(|_| "/home/areq".to_string());
    let nvme_base = PathBuf::from(home).join(".cache").join("vernam-bench-tmp");
    std::fs::create_dir_all(&nvme_base)
        .map_err(|e| format!("create NVMe bench dir {}: {e}", nvme_base.display()))?;
    let nvme_report =
        run_durable_100x_bench_in_dir("Track H Real NVMe fsync Durable L1", &nvme_base, cfg)?;
    let _ = std::fs::remove_dir(&nvme_base);
    println!("{}\n", nvme_report.format_summary());
    if !nvme_report.reboot_verified {
        return Err("Track H NVMe cold-reboot verification failed!".to_string());
    }

    println!("========================================================================");
    println!(
        "  TRACK H SUMMARY: tmpfs = {:.0} TPS ({:.1}x vs 14,304) | NVMe fsync = {:.0} TPS ({:.1}x vs 12,584)",
        tmpfs_report.durable_tps,
        tmpfs_report.durable_tps / 14_304.0,
        nvme_report.durable_tps,
        nvme_report.durable_tps / 12_584.0
    );
    println!("========================================================================");
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let cmd = args.first().map(|s| s.as_str()).unwrap_or("help");

    let res = match cmd {
        "hyper" | "--hyper" => cmd_hyper(),
        "durable-100x" | "durable-1000x" => cmd_durable_100x(&args[1..]),
        "wan-sol" | "--wan-sol" => cmd_wan_sol(),
        "localnet-chaos" => cmd_localnet_chaos(),
        "fuzz" => cmd_fuzz(&args[1..]),
        "help" | "-h" | "--help" => {
            print_help();
            Ok(())
        }
        other => Err(format!(
            "unknown vernam-bench command '{other}' (run `vernam-bench help`)"
        )),
    };

    if let Err(err) = res {
        eprintln!("error: {err}");
        process::exit(1);
    }
}
