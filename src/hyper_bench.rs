//! Unified Honest High-Throughput Benchmark Suite for Vernam (VRNM) (`vrnm bench --hyper`).
//!
//! Strictly separates every execution domain and reports honest wall-clock measurements without
//! inflating throughput, hiding setup costs, or conflating extrapolations with live runs:
//! - **(A1) Per-Sender Authenticated L1 Execution (In-Process Microbenchmark)**:
//!   Every transaction verifies an individual per-sender Carter-Wegman tag + batch Mode A MAC +
//!   real balance debit/credit + monotonic anti-replay + cross-shard scatter-gather. Clearly
//!   distinguished from proposer-batch-sealed throughput and explicitly notes in-memory execution
//!   (no disk persistence, no networking, no Merkle tree updates).
//! - **(A2) Proposer-Batch-Sealed L1 Execution (In-Process Microbenchmark)**:
//!   Batch-level Mode A Poly-CW authentication only (no per-sender signatures), reporting both
//!   execution time and upfront batch-generation/signing time.
//! - **(B) Dishonest-Majority `(N - 1)`-of-`N` SPDZ Shielded Throughput (52-Bit Production Range)**:
//!   Production 52-bit Beaver Square range proofs + blinded `[rho * Z]` checks + Global SPDZ MAC
//!   checks in shared memory (zero network RTTs), reporting both offline Beaver preprocessing time
//!   and online transfer throughput.
//! - **(C1/C2) 4-Daemon Multi-Socket Pipelined TCP Consensus (Loopback + 100 ms User-Space Delay Queue)**:
//!   Honest wall-clock Little's Law TPS (`total_txs / total_wall_secs`, never subtracting fill
//!   latency while counting pre-sent waves). Explicitly labels the 100 ms pipe as a user-space
//!   FIFO delay queue over loopback `127.0.0.1` (not real WAN TCP congestion control).
//! - **(D) Parallel `OwnedObject` Fast Path (Distinct Per-Shard Single-Use Keys, Full 64-Bit Auth)**:
//!   Each shard uses its own distinct single-use `ModeAVerifierKey` (never reusing keys across
//!   clones) with full 64-bit `state_value` authentication.
//! - **(E) Fractal Geo-Shard Mesh (Realistic Netting + RS-DA Encode/Decode + Calculated Linear Scaling)**:
//!   Realistic 1,024-account netting with exact 20-byte `AccountNetDelta` wire accounting, timed
//!   RS(8,12) Merkle encode AND full verified decode, and 1,024-shard global WAN TPS explicitly
//!   labeled as a **CALCULATED LINEAR SCALING EXTRAPOLATION (NOT MEASURED)**.

use std::time::Instant;

use crate::field::{random_field_elem, random_nonzero_field_elem};
use crate::fractal_wan_mesh::{
    FractalShardMesh, FractalWanScalingBudget, HomomorphicDeltaNetter, RsErasureDa,
};
use crate::hyper_engine::{
    HyperShardedCluster, ModeAVerifierKey, ShardBatchAuth, ShardTxBatchSoA,
    compute_batch_poly_words_scalar, compute_per_owner_object_tag, compute_per_sender_tx_tag,
};
use crate::pipelined_tcp_cluster::{
    PipelinedTcpConfig, PipelinedTcpReport, run_pipelined_tcp_consensus,
};
use crate::simd_field::{Field8x, active_field_simd_backend};
use crate::turbo_spdz::{
    SpdzBeaverReservoir, SpdzTransferGroup8x, TurboSpdzCommittee, execute_parallel_spdz_transfers,
    verify_spdz_wave_macs_soa,
};

/// Complete honest multi-track report returned by [`run_hyper_benchmark`].
#[derive(Debug, Clone)]
pub struct HyperBenchmarkReport {
    pub simd_backend: &'static str,
    pub host_threads: usize,

    // (A1) Per-Sender Authenticated L1 Execution (In-Process)
    pub l1_per_sender_shards: usize,
    pub l1_per_sender_total_txs: usize,
    pub l1_per_sender_prep_secs: f64,
    pub l1_per_sender_elapsed_secs: f64,
    pub l1_per_sender_tps: f64,

    // (A2) Proposer-Batch-Sealed L1 Execution (In-Process; batch-level MAC only)
    pub l1_sharded_shards: usize,
    pub l1_sharded_total_txs: usize,
    pub l1_sharded_prep_secs: f64,
    pub l1_sharded_elapsed_secs: f64,
    pub l1_sharded_tps: f64,

    // (B) Dishonest-Majority (N-1)-of-N SPDZ Shielded Throughput (52-bit range, in-process)
    pub spdz_num_parties: usize,
    pub spdz_range_bits: usize,
    pub spdz_offline_prep_secs: f64,
    pub spdz_full_transfer_tps: f64,
    pub spdz_wave_mac_checks_per_sec: f64,

    // (C) Real Multi-Socket Pipelined TCP Consensus (Loopback + 100 ms User-Space Delay Pipe)
    pub tcp_loopback: PipelinedTcpReport,
    pub tcp_wan_100ms: PipelinedTcpReport,

    // (D) Parallel Owned-Object Fast Path (Distinct Registered Per-Shard Keys, Full 64-Bit Auth)
    pub owned_fast_tps: f64,
    pub owned_fast_sign_us: f64,
    pub owned_fast_batch_us: f64,

    // (E) Fractal WAN Mesh Scaling (Realistic Netting + RS-DA Encode/Decode + Calculated Extrapolation)
    pub homomorphic_netting_ratio: f64,
    pub rs_da_encode_mb_per_sec: f64,
    pub rs_da_decode_verify_mb_per_sec: f64,
    pub fractal_1024_wan_budget: FractalWanScalingBudget,
}

impl HyperBenchmarkReport {
    /// Format a clear, strictly honest multi-domain benchmark summary (zero em/en dashes).
    pub fn format_summary(&self) -> String {
        let a1_combined_tps = (self.l1_per_sender_total_txs as f64)
            / (self.l1_per_sender_elapsed_secs + self.l1_per_sender_prep_secs).max(1e-9);
        let a2_combined_tps = (self.l1_sharded_total_txs as f64)
            / (self.l1_sharded_elapsed_secs + self.l1_sharded_prep_secs).max(1e-9);
        format!(
            "=== VERNAM (VRNM) v4.3 HONEST BENCHMARK (0 External Crates | SIMD: {} | {} Threads) ===\n\
             [A1] L1 Per-Sender Symmetric CW Execution (In-Memory Microbench, {} Shards, OS-CSPRNG Per-Tx CW Tag + Registered Batch MAC; NOT WOTS+/USS):\n\
             \x20    Per-Sender TPS  : {:>15.0} TPS exec | {:>12.0} TPS end-to-end ({} txs in {:.4} s; prep/sign: {:.4} s; no network/disk/Merkle)\n\
             [A2] L1 Proposer-Batch-Sealed Execution (In-Memory Microbench, {} Shards, Registered OS-CSPRNG Batch MAC Only):\n\
             \x20    Batch-Sealed TPS: {:>15.0} TPS exec | {:>12.0} TPS end-to-end ({} txs in {:.4} s; prep/sign: {:.4} s; no per-sender sigs)\n\
             [B]  L1 Shielded Dishonest-Majority ({}-of-{}) SPDZ IT-MPC (In-Process Shared-Mem, {}-bit Range):\n\
             \x20    Online Transfer : {:>15.0} TPS (offline Beaver prep: {:.4} s; 0 network RTTs)\n\
             \x20    SPDZ MAC Checks : {:>15.0} checks/s (L1/L2-cached repeated wave MAC loop, not fresh wire stream)\n\
             [C1] 4-Thread Single-Process Multi-Socket 1-Hop Pipelined TCP Replication (127.0.0.1, Online Framing+MAC; NOT 2-Phase BFT):\n\
             \x20    Honest Wall TPS : {:>15.0} TPS | p50 ack: {:.3} ms | {:.2} B/tx 3x fanout ({:.2} B/tx per-link) | {:.1} Mbps agg\n\
             [C2] 4-Thread Single-Process TCP + 100ms User-Space Delay Queue (W={}, {} waves >= 4*W, 1-Hop Replication, Not Real WAN TCP):\n\
             \x20    Honest Wall TPS : {:>15.0} TPS | delay RTT: {} ms | p50 ack: {:.2} ms | {:.1} Mbps agg\n\
             [D]  Parallel Owned-Object Fast Path (In-Process, OS-CSPRNG Registered Per-Shard + Per-Owner Auth, Full 64-Bit State):\n\
             \x20    Fast-Path TPS   : {:>15.0} TPS | exec latency: {:.1} us (pre-sign: {:.1} us)\n\
             [E]  Fractal Geo-Shard Mesh (1,024-Acct Netting + RS(8,12) Merkle DA + CALCULATED Extrapolation):\n\
             \x20    Homomorphic Net : {:.1}x wire compression (176B header + exact 20B/delta)\n\
             \x20    RS(8,12) DA     : encode {:.1} MB/s | verified decode+re-encode {:.1} MB/s\n\
             \x20    CALCULATED Linear Scaling (NOT MEASURED, {} shards x {:.0} single-shard 1-hop TCP TPS):\n\
             \x20      Extrapolated  : {:>15.0} TPS\n\
             \x20      Validator NIC : {:.1} Mbps total (3x fanout+ingress shard {:.1} + BFT/TCP {:.1} + 10Hz beacon {:.2} + {}-shard DAS {:.1}) [1Gbps VPS: {}]",
            self.simd_backend,
            self.host_threads,
            self.l1_per_sender_shards,
            self.l1_per_sender_tps,
            a1_combined_tps,
            self.l1_per_sender_total_txs,
            self.l1_per_sender_elapsed_secs,
            self.l1_per_sender_prep_secs,
            self.l1_sharded_shards,
            self.l1_sharded_tps,
            a2_combined_tps,
            self.l1_sharded_total_txs,
            self.l1_sharded_elapsed_secs,
            self.l1_sharded_prep_secs,
            self.spdz_num_parties - 1,
            self.spdz_num_parties,
            self.spdz_range_bits,
            self.spdz_full_transfer_tps,
            self.spdz_offline_prep_secs,
            self.spdz_wave_mac_checks_per_sec,
            self.tcp_loopback.wall_tps,
            self.tcp_loopback.p50_finality_ms,
            self.tcp_loopback.wire_bytes_per_tx,
            self.tcp_loopback.per_link_bytes_per_tx,
            self.tcp_loopback.wire_mbps,
            self.tcp_wan_100ms.pipeline_window,
            self.tcp_wan_100ms.total_waves_committed,
            self.tcp_wan_100ms.wall_tps,
            self.tcp_wan_100ms.wan_rtt_ms,
            self.tcp_wan_100ms.p50_finality_ms,
            self.tcp_wan_100ms.wire_mbps,
            self.owned_fast_tps,
            self.owned_fast_batch_us,
            self.owned_fast_sign_us,
            self.homomorphic_netting_ratio,
            self.rs_da_encode_mb_per_sec,
            self.rs_da_decode_verify_mb_per_sec,
            self.fractal_1024_wan_budget.num_shards,
            self.fractal_1024_wan_budget.measured_per_shard_tcp_tps,
            self.fractal_1024_wan_budget.projected_global_wan_tps,
            self.fractal_1024_wan_budget.total_validator_nic_mbps,
            self.fractal_1024_wan_budget.per_validator_shard_mbps,
            self.fractal_1024_wan_budget.bft_fanout_and_tcp_overhead_mbps,
            self.fractal_1024_wan_budget.global_beacon_mbps_at_10hz,
            self.fractal_1024_wan_budget.num_shards,
            self.fractal_1024_wan_budget.das_sampling_mbps,
            self.fractal_1024_wan_budget.fits_1gbps_commodity_vps,
        )
    }
}

/// Measure Track (A1): Per-Sender Authenticated L1 Execution (every tx verifies a per-sender
/// single-use CSPRNG CW tag + registered single-use batch Mode A MAC + balance debit/credit + anti-replay).
pub fn bench_l1_per_sender_authenticated(
    num_shards: usize,
    txs_per_shard_per_round: usize,
    rounds: usize,
) -> (usize, f64, f64, f64) {
    let accts_per_shard = 2_048usize;
    let shift = num_shards.trailing_zeros();
    let mut cluster = HyperShardedCluster::new(num_shards, accts_per_shard, 100_000_000)
        .expect("HyperShardedCluster init");
    cluster.set_require_per_sender_auth(true);
    cluster.set_require_registered_verifier_keys(true);
    let supply0 = cluster.total_supply();

    let t_prep = Instant::now();
    // B-03: Provision distinct OS-CSPRNG per-sender keys explicitly (no hardcoded arithmetic keys).
    let mut sender_keys = vec![vec![0u128; accts_per_shard]; num_shards];
    for (s, row) in sender_keys.iter_mut().enumerate() {
        for (sl, slot) in row.iter_mut().enumerate() {
            let sg = ((sl << shift) | s) as u32;
            let sk = random_nonzero_field_elem();
            cluster.register_sender_key(sg, sk).unwrap();
            *slot = sk;
        }
    }
    let mut sim_pages = vec![vec![0u64; accts_per_shard]; num_shards];
    let mut round_batches: Vec<Vec<ShardTxBatchSoA>> = Vec::with_capacity(rounds);

    for r in 0..rounds {
        let mut batches = Vec::with_capacity(num_shards);
        for s in 0..num_shards {
            let mut senders = Vec::with_capacity(txs_per_shard_per_round);
            let mut recipients = Vec::with_capacity(txs_per_shard_per_round);
            let mut amounts = Vec::with_capacity(txs_per_shard_per_round);
            let mut pages = Vec::with_capacity(txs_per_shard_per_round);
            let mut sender_tags = Vec::with_capacity(txs_per_shard_per_round);
            for i in 0..txs_per_shard_per_round {
                let sl = (i + r * 17) & (accts_per_shard - 1);
                let rl = (sl + 1) & (accts_per_shard - 1);
                let r_shard = if (i & 7) == 0 {
                    (s + 1) & (num_shards - 1)
                } else {
                    s
                };
                let sg = ((sl << shift) | s) as u32;
                let rg = ((rl << shift) | r_shard) as u32;
                let amt = 1 + (((i + r) as u64) & 3);
                sim_pages[s][sl] += 1;
                let pg = sim_pages[s][sl];
                let sk = sender_keys[s][sl];
                sender_tags.push(compute_per_sender_tx_tag(sk, sg, rg, amt, pg));
                senders.push(sg);
                recipients.push(rg);
                amounts.push(amt);
                pages.push(pg);
            }
            // B-03: Real OS-CSPRNG verifier keys registered internally (never passed in untrusted batch).
            let key = ModeAVerifierKey::new(
                r * num_shards + s,
                random_nonzero_field_elem(),
                random_field_elem(),
            );
            let verifier_id = key.verifier_id();
            cluster.register_shard_mode_a_key(s, &key).unwrap();
            let (acc0, acc1) =
                compute_batch_poly_words_scalar(&senders, &recipients, &amounts, &pages, key.r_sq());
            let expected_tag = key.finalize_tag(acc0, acc1);
            batches.push(ShardTxBatchSoA {
                senders,
                recipients,
                amounts,
                explicit_pages: None,
                per_sender_tags: Some(sender_tags),
                auth: ShardBatchAuth::ModeAStride8PolyCw {
                    verifier_id,
                    expected_tag,
                },
            });
        }
        round_batches.push(batches);
    }
    let prep_secs = t_prep.elapsed().as_secs_f64();

    if let Some(first) = round_batches.first() {
        cluster
            .execute_sharded_batch(first)
            .expect("warmup per-sender batch must succeed");
    }

    let t0 = Instant::now();
    let mut committed = 0usize;
    for batches in round_batches.iter().skip(1) {
        let rcpt = cluster
            .execute_sharded_batch(batches)
            .expect("timed per-sender sharded batch must verify and commit");
        committed += rcpt.txs_committed;
    }
    let elapsed = t0.elapsed().as_secs_f64().max(1e-9);
    assert_eq!(cluster.total_supply(), supply0, "total supply must be strictly conserved");
    let tps = (committed as f64) / elapsed;
    (committed, prep_secs, elapsed, tps)
}

/// Measure Track (A2): Proposer-Batch-Sealed L1 Execution (in-memory microbenchmark;
/// registered batch-level Mode A MAC only, reporting both prep/sign time and execution time).
pub fn bench_l1_sharded_authenticated(
    num_shards: usize,
    txs_per_shard_per_round: usize,
    rounds: usize,
) -> (usize, f64, f64, f64) {
    let accts_per_shard = 2_048usize;
    let shift = num_shards.trailing_zeros();
    let mut cluster = HyperShardedCluster::new(num_shards, accts_per_shard, 100_000_000)
        .expect("HyperShardedCluster init");
    // Track A2 explicitly benchmarks proposer-batch-sealed mode (no per-sender tags),
    // while still enforcing registered OS-CSPRNG verifier keys!
    cluster.set_require_per_sender_auth(false);
    cluster.set_require_registered_verifier_keys(true);
    let supply0 = cluster.total_supply();

    let t_prep = Instant::now();
    let mut sim_pages = vec![vec![0u64; accts_per_shard]; num_shards];
    let mut round_batches: Vec<Vec<ShardTxBatchSoA>> = Vec::with_capacity(rounds);

    let mut base_senders = vec![Vec::with_capacity(txs_per_shard_per_round); num_shards];
    let mut base_recipients = vec![Vec::with_capacity(txs_per_shard_per_round); num_shards];
    let mut base_amounts = vec![Vec::with_capacity(txs_per_shard_per_round); num_shards];
    for s in 0..num_shards {
        for i in 0..txs_per_shard_per_round {
            let sl = i & (accts_per_shard - 1);
            let rl = (sl + 1) & (accts_per_shard - 1);
            let r_shard = if (i & 7) == 0 {
                (s + 1) & (num_shards - 1)
            } else {
                s
            };
            base_senders[s].push(((sl << shift) | s) as u32);
            base_recipients[s].push(((rl << shift) | r_shard) as u32);
            base_amounts[s].push(1 + ((i as u64) & 3));
        }
    }

    for r in 0..rounds {
        let mut batches = Vec::with_capacity(num_shards);
        for s in 0..num_shards {
            let mut pages = Vec::with_capacity(txs_per_shard_per_round);
            for i in 0..txs_per_shard_per_round {
                let sl = i & (accts_per_shard - 1);
                sim_pages[s][sl] += 1;
                pages.push(sim_pages[s][sl]);
            }
            // B-03: Real OS-CSPRNG single-use batch key per shard per round.
            let key = ModeAVerifierKey::new(
                r * num_shards + s,
                random_nonzero_field_elem(),
                random_field_elem(),
            );
            let verifier_id = key.verifier_id();
            cluster.register_shard_mode_a_key(s, &key).unwrap();
            let (acc0, acc1) = compute_batch_poly_words_scalar(
                &base_senders[s],
                &base_recipients[s],
                &base_amounts[s],
                &pages,
                key.r_sq(),
            );
            let expected_tag = key.finalize_tag(acc0, acc1);
            batches.push(ShardTxBatchSoA {
                senders: base_senders[s].clone(),
                recipients: base_recipients[s].clone(),
                amounts: base_amounts[s].clone(),
                explicit_pages: None,
                per_sender_tags: None,
                auth: ShardBatchAuth::ModeAStride8PolyCw {
                    verifier_id,
                    expected_tag,
                },
            });
        }
        round_batches.push(batches);
    }
    let prep_secs = t_prep.elapsed().as_secs_f64();

    if let Some(first) = round_batches.first() {
        cluster
            .execute_sharded_batch(first)
            .expect("warmup batch must succeed");
    }

    let t0 = Instant::now();
    let mut committed = 0usize;
    for batches in round_batches.iter().skip(1) {
        let rcpt = cluster
            .execute_sharded_batch(batches)
            .expect("timed sharded batch must verify and commit");
        committed += rcpt.txs_committed;
    }
    let elapsed = t0.elapsed().as_secs_f64().max(1e-9);
    assert_eq!(cluster.total_supply(), supply0, "total supply must be strictly conserved");
    let tps = (committed as f64) / elapsed;
    (committed, prep_secs, elapsed, tps)
}

/// Measure Track (B): Dishonest-Majority `(N - 1)`-of-`N` SPDZ Shielded Throughput using
/// production 52-bit range proofs (B-06), reporting `(offline_prep_secs, transfer_tps, mac_checks_per_sec)`.
pub fn bench_spdz_dishonest_majority(num_parties: usize, range_bits: usize) -> (f64, f64, f64) {
    let committee = TurboSpdzCommittee::new(num_parties, range_bits).unwrap();
    let num_groups = 256usize; // 256 * 8 = 2,048 full 52-bit shielded transfers
    let t_prep = Instant::now();
    let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, num_groups);

    let init_s = [50_000_000_000u64; 8];
    let amts = [123_456_789u64; 8];
    let mut s_bals: Vec<_> = (0..num_groups)
        .map(|_| committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128))))
        .collect();
    let mut r_bals: Vec<_> = (0..num_groups)
        .map(|_| committee.deal_wire8x(&Field8x::ZERO))
        .collect();
    let groups: Vec<_> = (0..num_groups)
        .map(|_| SpdzTransferGroup8x::prepare(&committee, amts, init_s))
        .collect();
    let offline_prep_secs = t_prep.elapsed().as_secs_f64();
    let gamma = random_nonzero_field_elem();

    let t0 = Instant::now();
    let done = execute_parallel_spdz_transfers(
        &committee,
        &reservoir,
        &mut s_bals,
        &mut r_bals,
        &groups,
        gamma,
    )
    .expect("parallel 52-bit SPDZ transfers must verify");
    let elapsed_tx = t0.elapsed().as_secs_f64().max(1e-9);
    let transfer_tps = (done as f64) / elapsed_tx;

    let wave_groups = 1_024usize;
    let mut vals = Vec::with_capacity(wave_groups);
    let mut party_macs: Vec<Vec<Field8x>> = (0..num_parties)
        .map(|_| Vec::with_capacity(wave_groups))
        .collect();
    for i in 0..wave_groups {
        let v = Field8x::splat(1000 + i as u128);
        let w = committee.deal_wire8x(&v);
        vals.push(v);
        for p in 0..num_parties {
            party_macs[p].push(w.mac[p]);
        }
    }

    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(16);
    let iters = 16usize;
    let t1 = Instant::now();
    let total_checks: usize = std::thread::scope(|sc| {
        let mut hs = Vec::with_capacity(threads);
        for _ in 0..threads {
            hs.push(sc.spawn(|| {
                let mut acc = 0usize;
                for _ in 0..iters {
                    acc += verify_spdz_wave_macs_soa(&committee, &vals, &party_macs, gamma).unwrap();
                }
                acc
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).sum()
    });
    let elapsed_mac = t1.elapsed().as_secs_f64().max(1e-9);
    let mac_checks_per_sec = (total_checks as f64) / elapsed_mac;

    (offline_prep_secs, transfer_tps, mac_checks_per_sec)
}

/// Run the honest 4-daemon pipelined TCP benchmark (`0 ms` loopback + `100 ms` user-space delay queue).
pub fn run_wan_sol_benchmark() -> (PipelinedTcpReport, PipelinedTcpReport) {
    let loopback = run_pipelined_tcp_consensus(PipelinedTcpConfig {
        batch_size: 4_096,
        total_waves: 32,
        pipeline_window: 4,
        wan_one_way_ms: 0,
        num_accounts: 2_048,
    })
    .expect("loopback pipelined TCP benchmark failed");

    // B-01: Run 128 waves with pipeline_window=32 (`total_waves >= 4 * pipeline_window`)
    // so Track C2 sustains genuine multi-window pipelining across multiple 100 ms RTTs!
    let wan_100ms = run_pipelined_tcp_consensus(PipelinedTcpConfig {
        batch_size: 16_384,
        total_waves: 128,
        pipeline_window: 32,
        wan_one_way_ms: 50,
        num_accounts: 2_048,
    })
    .expect("100ms delay-pipe TCP benchmark failed");

    (loopback, wan_100ms)
}

/// Run the complete unified honest Vernam v4.3 Benchmark Suite (`vrnm bench --hyper`).
pub fn run_hyper_benchmark() -> HyperBenchmarkReport {
    let host_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let shards = (host_threads / 2).next_power_of_two().min(8).max(4);

    // (A1) Per-Sender Authenticated L1 Execution (multi-round realistic duration, B-03)
    let (ps_txs, ps_prep_secs, ps_secs, ps_tps) = bench_l1_per_sender_authenticated(shards, 8_192, 9);

    // (A2) Proposer-Batch-Sealed L1 Execution (distinctly labeled from per-sender auth!)
    let (l1_txs, l1_prep_secs, l1_secs, l1_tps) = bench_l1_sharded_authenticated(shards, 16_384, 13);

    // (B) Dishonest-Majority (3-of-4) SPDZ Shielded with HONEST 52-bit range proofs (B-06)!
    let (spdz_prep_secs, spdz_tx_tps, spdz_mac_tps) = bench_spdz_dishonest_majority(4, 52);

    // (C) Real Multi-Socket 1-Hop Pipelined TCP Replication (Loopback + 100 ms User-Space Delay Queue)
    let (tcp_loopback, tcp_wan_100ms) = run_wan_sol_benchmark();

    // (D) Parallel Owned-Object Fast Path with DISTINCT REGISTERED OS-CSPRNG per-shard & per-owner keys (H-13, B-03)!
    let batch_n = 2_048usize;
    let indices: Vec<usize> = (0..batch_n).collect();
    let owners: Vec<u32> = (0..batch_n).map(|i| (i << 2) as u32).collect();
    let versions = vec![0u64; batch_n];
    let deltas = vec![10i64; batch_n];
    let mut owned_clusters: Vec<HyperShardedCluster> = Vec::with_capacity(8);
    let mut owned_owner_keys: Vec<Vec<u128>> = Vec::with_capacity(8);
    for _ in 0..8 {
        let mut c = HyperShardedCluster::new(4, 2_048, 100_000).unwrap();
        let mut okeys = Vec::with_capacity(batch_n);
        for &owner in &owners {
            let sk = random_nonzero_field_elem();
            c.register_sender_key(owner, sk).unwrap();
            okeys.push(sk);
        }
        owned_clusters.push(c);
        owned_owner_keys.push(okeys);
    }
    let per_shard_keys: Vec<ModeAVerifierKey> = (0..8usize)
        .map(|s| {
            ModeAVerifierKey::try_new(s, random_nonzero_field_elem(), random_field_elem()).unwrap()
        })
        .collect();
    for (c, k) in owned_clusters.iter_mut().zip(per_shard_keys.iter()) {
        c.register_owned_object_mode_a_key(0, k).unwrap();
    }
    let t_own_sign = Instant::now();
    let per_shard_tags: Vec<u128> = owned_clusters
        .iter()
        .zip(per_shard_keys.iter())
        .map(|(c, k)| c.sign_owned_object_fast_batch(0, &indices, &deltas, k))
        .collect();
    let per_shard_owner_tags: Vec<Vec<u128>> = owned_clusters
        .iter()
        .zip(owned_owner_keys.iter())
        .map(|(c, okeys)| {
            let objects = c.owned_objects(0);
            indices
                .iter()
                .enumerate()
                .map(|(i, &idx)| {
                    compute_per_owner_object_tag(
                        okeys[i],
                        0,
                        objects[idx].object_id,
                        owners[i],
                        versions[i],
                        deltas[i],
                    )
                })
                .collect()
        })
        .collect();
    let owned_fast_sign_us = t_own_sign.elapsed().as_secs_f64() * 1e6;

    let t_own = Instant::now();
    std::thread::scope(|sc| {
        for (((c, k), &tag), otags) in owned_clusters
            .iter_mut()
            .zip(per_shard_keys.iter())
            .zip(per_shard_tags.iter())
            .zip(per_shard_owner_tags.iter())
        {
            let ind = &indices;
            let own = &owners;
            let ver = &versions;
            let del = &deltas;
            let vid = k.verifier_id();
            sc.spawn(move || {
                c.execute_owned_object_fast_batch(0, ind, own, ver, del, vid, tag, Some(otags))
                    .unwrap();
            });
        }
    });
    let own_secs = t_own.elapsed().as_secs_f64().max(1e-9);
    let owned_fast_tps = ((batch_n * owned_clusters.len()) as f64) / own_secs;
    let owned_fast_batch_us = own_secs * 1e6;

    // (E) Realistic 1,024-account netting (176B header + exact 20B/delta, C-05/H-16) + RS-DA encode AND verified decode!
    let net_n = 16_384usize;
    let ns: Vec<u32> = (0..net_n).map(|i| (i % 1_024) as u32).collect();
    let nr: Vec<u32> = (0..net_n).map(|i| ((i * 7 + 13) % 1_024) as u32).collect();
    let na: Vec<u64> = (0..net_n).map(|i| 1 + (i as u64 % 50)).collect();
    let net_pkg = HomomorphicDeltaNetter::net_epoch_batch(
        0,
        1,
        [0u8; 32],
        8,
        12,
        [0u8; 32],
        &ns,
        &nr,
        &na,
        0,
    )
    .unwrap();

    let da = RsErasureDa::new(8, 12).unwrap();
    let da_buf: Vec<u8> = (0..(256 * 1024))
        .map(|i| ((i * 131 + 17) & 0xFF) as u8)
        .collect();
    let t_da_enc = Instant::now();
    let (shreds, da_root_32) = da.encode_bytes_merkle(&da_buf);
    let da_enc_secs = t_da_enc.elapsed().as_secs_f64().max(1e-9);
    let rs_da_encode_mb_per_sec = (da_buf.len() as f64) / (da_enc_secs * 1e6);

    // Time full verified decode + Merkle check + codeword re-encoding from k=8 surviving shreds!
    let surviving = vec![
        shreds[0].clone(),
        shreds[2].clone(),
        shreds[4].clone(),
        shreds[6].clone(),
        shreds[8].clone(),
        shreds[9].clone(),
        shreds[10].clone(),
        shreds[11].clone(),
    ];
    let t_da_dec = Instant::now();
    let recovered = da.decode_bytes_verified(&surviving, &da_root_32).unwrap();
    let da_dec_secs = t_da_dec.elapsed().as_secs_f64().max(1e-9);
    assert_eq!(recovered, da_buf);
    let rs_da_decode_verify_mb_per_sec = (da_buf.len() as f64) / (da_dec_secs * 1e6);

    // B-02: Pass true 3x proposer fanout (`wire_bytes_per_tx`) + full 1,024-shard DAS accounting!
    let mesh = FractalShardMesh::new(1_024, 8, 12).unwrap();
    let measured_shard_tps = tcp_wan_100ms.wall_tps;
    let fractal_1024_wan_budget =
        mesh.evaluate_wan_budget(measured_shard_tps, tcp_loopback.wire_bytes_per_tx);

    HyperBenchmarkReport {
        simd_backend: active_field_simd_backend(),
        host_threads,
        l1_per_sender_shards: shards,
        l1_per_sender_total_txs: ps_txs,
        l1_per_sender_prep_secs: ps_prep_secs,
        l1_per_sender_elapsed_secs: ps_secs,
        l1_per_sender_tps: ps_tps,
        l1_sharded_shards: shards,
        l1_sharded_total_txs: l1_txs,
        l1_sharded_prep_secs: l1_prep_secs,
        l1_sharded_elapsed_secs: l1_secs,
        l1_sharded_tps: l1_tps,
        spdz_num_parties: 4,
        spdz_range_bits: 52,
        spdz_offline_prep_secs: spdz_prep_secs,
        spdz_full_transfer_tps: spdz_tx_tps,
        spdz_wave_mac_checks_per_sec: spdz_mac_tps,
        tcp_loopback,
        tcp_wan_100ms,
        owned_fast_tps,
        owned_fast_sign_us,
        owned_fast_batch_us,
        homomorphic_netting_ratio: net_pkg.compression_ratio,
        rs_da_encode_mb_per_sec,
        rs_da_decode_verify_mb_per_sec,
        fractal_1024_wan_budget,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hyper_benchmark_all_tracks_honest_verification() {
        let rep = run_hyper_benchmark();
        let summary = rep.format_summary();
        println!("\n{summary}\n");
        assert!(rep.l1_per_sender_tps > 0.0);
        assert!(rep.l1_sharded_tps > 0.0);
        assert_eq!(rep.spdz_range_bits, 52);
        assert!(rep.spdz_full_transfer_tps > 0.0);
        assert!(rep.spdz_wave_mac_checks_per_sec > 0.0);
        assert!(rep.tcp_loopback.wall_tps > 0.0);
        assert!((rep.tcp_wan_100ms.steady_state_tps - rep.tcp_wan_100ms.wall_tps).abs() < 1e-6);
        assert!(rep.rs_da_decode_verify_mb_per_sec > 0.0);
        assert!(rep.fractal_1024_wan_budget.is_calculated_linear_scaling);
        assert!(summary.contains("CALCULATED Linear Scaling (NOT MEASURED"));
        assert!(!summary.contains('\u{2014}') && !summary.contains('\u{2013}'));
    }
}
