<p align="center">
  <img src="assets/logo.svg" alt="Vernam (VRNM)" width="112" />
</p>

<h1 align="center">Vernam (<code>VRNM</code>) v6.2.0</h1>

<p align="center">
  Zero-dependency post-quantum Rust ledger built on information theory over F<sub>2<sup>127</sup>-1</sub>.<br/>
  <code>0 external crates</code> · <code>111 audited Lean 4 theorems</code> · <code>41 locked kernel digests</code> · <code>reproducible builds</code> · <code>0.5 VRNM</code> tail emission + <code>20%</code> fee burn · <code>MIT</code>
</p>

---

## Core Design (`v6.2.0`)

- **The Vernam Nest microkernel (`~15k` LOC core):** Cargo-graph sealed 6-crate core (`vernam-mem`, `vernam-rdtsc`, `vernam-simd`, `vernam-primitives`, `vernam-kernel`, `vernam-persist`) isolating state-transition, supply conservation, multi-asset turnstiles, crypto-suite domain separation, and crash-safe persistence invariants away from the application layer. `41` locked kernel and formal SHA-256 digests (`./formal/scripts/check_kernel_digests.sh --verify`).
- **Lean 4 specification model + conformance vectors:** `formal/VernamKernel` contains `111` audited public Lean 4 theorems (`100%` public theorem coverage via `lake build --wfail` and `./formal/scripts/verify_axioms.sh`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms). Lean verifies the specification model, which is cross-checked against Rust via `10,014` executable conformance vectors (`tests/lean_conformance.rs`) rather than a Rust MIR refinement proof.
- **Lean L1 core + opt-in workspace crates (`10` workspace crates, `0` external crates):**
  - `vernam-mainnet-node` (`target/release/vernam-node`, `694 KiB` release binary, `23,838` total compiled LOC): Ultra-minimal `#![forbid(unsafe_code)]` mainnet node linking only the sealed microkernel + `vernam-persist` (`0` R&D modules, byte-for-byte reproducible via `./scripts/reproducible-build.sh --minimal --verify-determinism`), exposing `/healthz`, `/ready`, `/status`, `/metrics`, `genesis verify`, and `audit-surface`.
  - `vernam-rs` (`target/release/vernam-rs`): Full L1 node, hardened validator daemon, offline `vrnm1...` WOTS+ Merkle wallet, air-gapped external hardware signer boundary (`src/hardware_signer.rs`), trustless N-party distributed Beaver triple preprocessing (`src/distributed_beaver.rs`), BFT/DAG consensus, Glass-Break recovery, permissionless LWMA-1 CPU mining with anti-cartel guard, and `1.024B` Global L1 TPS `2D-RS-DAS` + `10 x 256` Strict All-K WOTS+ commit-reveal + Shamir IT-VSS `VernamBeacon` + `w = 48` watchtowers (`src/hyperscale_das.rs`, `src/hyperscale_beacon.rs`).
  - `vernam-subnet-kit` (`target/release/vernam-kit`): Optional zero-dependency crate for permissionless post-quantum `VernamAsset` tokens (`sovereign_assets`), 6-axis `VernamSubnetManifest` subnets + 1-of-N optimistic rollups (`sovereign_subnet`), capability-safe zero-reentrancy micro-VM (`sovereign_vm`, measured `~1.04-1.25 us` compile+deploy and `~18.5-24.2M` single-core execs/sec), cross-subnet packet router + crypto-suite registry + atomic escrow (`subnet_router`), native HTTP `402` (`x402-v2`) + MCP paid-tool agent gateway (`x402_agent_gateway`), lock-free multi-core L1+L2 netted stream mesh (`trillion_stream_mesh`), confidential MPC DeFi (`mpc_defi`), and blind compute escrow (`blind_compute_escrow`).
  - `vernam-bench` (`target/release/vernam-bench`): Optional zero-dependency benchmark, localnet chaos harness, and multi-core continuous mutation fuzzer (`hyper_bench`, `localnet_harness`, `fuzzer`: measured `122k-131k` execs/sec across 7 targets with `0` crashes).
- **Information-theoretic & hash-based crypto:** One-time pads, Carter-Wegman MACs, split-verifier USS, trustless N-party distributed Beaver triple preprocessing (`src/distributed_beaver.rs`), and full-threshold `(N-1)`-of-`N` SPDZ MPC over `F_{2^127-1}`, plus asymmetric SHA3-256 WOTS+ Merkle signatures (`0` elliptic curves, `0` structured lattices). Cross-checked by NIST FIPS 202 vectors, Python 3 KATs (`tests/crypto_kat_python.rs`), and exhaustive Rust refinement + crash-matrix suites (`vernam-primitives`, `vernam-kernel`, `vernam-persist`).
- **Offline wallets & dishonest-majority safety:** Air-gapped `vrnm1...` key generation with burn-before-sign WOTS+ Merkle WAL, external hardware-signer protocol (`src/hardware_signer.rs`, zero blind-signing), client-blinded vaults (0-bit leakage for same-vault notes), verified fraud proofs, and deterministic Glass-Break committee recovery.
- **Mainnet operations & observability (`v6.2.0`):** Canonical SHA-256-locked genesis files (`genesis/mainnet.json`, `genesis/testnet.json`, verified via `vernam-rs genesis verify`), byte-for-byte reproducible offline builds (`./scripts/reproducible-build.sh --verify-determinism`), pure-Rust Prometheus metrics (`GET /metrics`), Kubernetes liveness/readiness probes (`GET /healthz`, `GET /ready`), Alertmanager rules (`deploy/prometheus-alerts.yml`), permissionless LWMA-1 SHA3-256 CPU mining (`GET /mine/work`, `POST /mine/submit`, cross-node mined block gossip, anti-cartel guard), multi-core continuous mutation fuzzer (`vernam-bench fuzz`), [SECURITY.md](SECURITY.md), [docs/MAINNET_RUNBOOK.md](docs/MAINNET_RUNBOOK.md), and [docs/ASI_THREAT_MODEL.md](docs/ASI_THREAT_MODEL.md).
- **Zero dependencies:** Pure `std` Rust (`0` external crates.io dependencies across all `10` workspace crates). Builds offline.

---

## Benchmarks (`v6.2.0` Empirical Measurements)

Intel i9-11900 (8 AVX-512IFMA cores / 16 threads, `./target/release/vernam-bench hyper` and `./target/release/vernam-rs bench --prod-l1`). Every row reports real wall-clock measurements with exact scope and prep costs.

| Layer | Result | Exact Scope |
| :--- | :--- | :--- |
| L1 per-sender keyed SHA3-256 auth | **5.15M TPS exec** / **1.19M TPS prep+exec** (`prep 0.34 s`) | In-memory 8 shards (`32 KiB/shard` L1d-hot), per-tx keyed SHA3-256 + batch MAC (not WOTS+/USS, no network/disk) |
| L1 proposer-batch-sealed | **13.02M TPS exec** / **9.66M TPS prep+exec** (`prep 0.04 s`) | In-memory 8 shards (`32 KiB/shard` L1d-hot), registered batch MAC only (no per-sender sigs) |
| 4-validator 2-phase BFT TCP | **383.7k TPS** (`13.7 ms` p50 finality) | Single-process `127.0.0.1` sockets, `B=8192, W=16, 64 waves`, per-sender auth + Prepare/Commit QC + follower ACK (`96.35 B/tx`) |
| 4-validator 2-phase BFT TCP (`100 ms` delay) | **315.1k TPS** (`314.2 ms` p50 finality) | Matched config (`B=8192, W=16, 64 waves`) + 100 ms user-space FIFO delay queue + follower ACK (not real WAN TCP/`tc netem`) |
| Shielded `(3-of-4)` SPDZ (52-bit) | **19.8k TPS online** / **912 TPS prep+online** (`prep 2.14 s`) | In-process shared-mem, 52-bit amount-only privacy (no sender auth/recipient bucket), simulated dealer triples |
| Owned-object fast path | **7.44M TPS exec** / **1.68M TPS pre-sign+exec** | 8 independent single-node non-consensus clusters, counterparty-bound zero-sum transfers, per-round keygen timed in pre-sign |
| L2 streaming channels (full tick) | **1,280 ns/tick** (`780k ticks/s` 1T, `238 ms` setup) | Feeless off-chain real SHA3-256 + CW-MAC + pad burn + full 256-bit PQ WOTS+ height-8 checkpointing |
| Production `DurableKernel` L1 (Track G, 16T raw WOTS+) | **14,304 TPS** (tmpfs) / **12,584 TPS** (real NVMe `btrfs` `fsync`) | Single-shard `10 x 2,048` waves: parallel 16T full asymmetric SHA3-256 WOTS+ `VerifiedAuth` + atomic `MANIFEST.current` commit + `fsync` + full reboot verify (`142-159 ms` p50 wave) |
| Production `DurableKernel` L1 (Track H, 16 shards, WOTS+ sessions + CW-MAC) | **25.03M TPS** (tmpfs) / **16.06M TPS** (real NVMe `btrfs` `fsync`; **14.91M TPS** amortized incl. 512 WOTS+ certs) | 16 shards x 16T, `8,388,608` txs: cold WOTS+ `SessionDelegationCert` + live SHAKE256 pads + AVX-512IFMA 127-bit CW-MAC + 3-of-4 BFT WOTS+ QC + atomic `DurableKernel` `fsync` + cold reboot verify (`vernam-bench durable-1000x`) |
| Live 4-node hardened daemon (`vernam-rs testnet --hardened`) | **1.39M TPS** 4-node converged (**1.58M TPS** Node-0 ingress, `10.50 ms` p50) | 4 real OS processes on localhost TCP (`524,288` txs, `VRWV` binary waves): WOTS+ sessions + AVX-512IFMA CW-MAC re-verified independently on all 4 nodes + append-only `waves.wal` `fdatasync` + persistent keep-alive P2P replication (`vernam-rs bench-live`) |

---

## Build & Run

Requires Rust `>= 1.94`:

```bash
git clone https://github.com/gpt4omni/vernam.git
cd vernam
cargo build --workspace --release --offline
```

`v6.1.0` Sovereign Assets, Subnets, Micro-VM, `x402`/MCP & Hyperscale CLI commands:

```bash
./target/release/vernam-kit asset create --network testnet --name "AgentUSD" --symbol AUSD --decimals 6 --supply 1000000000 --policy fixed-cap --out ausd.json
./target/release/vernam-kit asset verify ausd.json
./target/release/vernam-kit subnet init --network testnet --name "ai-swarm" --preset ai-agent-swarm --x402 --mcp --out swarm.json
./target/release/vernam-kit subnet verify swarm.json
./target/release/vernam-kit x402-demo
./target/release/vernam-kit vm-bench
cargo run --release --offline -p vernam-subnet-kit --features bench-sim -- trillion-bench
./target/release/vernam-rs hyperscale-demo
```

Verify, fuzz, benchmark, and run full test, reproducible-build & formal gates:

```bash
./target/release/vernam-rs security-check
./target/release/vernam-rs genesis verify genesis/mainnet.json
./target/release/vernam-bench fuzz --seconds 15 --threads 8
./target/release/vernam-bench hyper
./target/release/vernam-bench wan-sol
./target/release/vernam-bench localnet-chaos
./target/release/vernam-rs agi-demo
./target/release/vernam-rs install-gui
./scripts/reproducible-build.sh --verify-determinism
./formal/scripts/check_kernel_digests.sh --verify
(cd formal && lake build --wfail && ./scripts/verify_axioms.sh)
RUSTFLAGS="-D warnings" VRNM_STRICT_SPEC_CONSTANTS=1 VRNM_STRICT_DASHES=1 cargo test --workspace --release
```

Air-gapped offline wallet & permissionless public CPU mining with payout (works against local nodes and public hardened nodes):

```bash
./target/release/vernam-rs wallet keygen --name alice
./target/release/vernam-rs wallet sign-offline --name alice --in unsigned.json --out signed.json
./target/release/vernam-rs miner --cores 4 --node http://127.0.0.1:8080 --payout vrnm1...
```

---

## Notes & Limits

- **No external third-party human security audit yet.** MIT licensed ([LICENSE](LICENSE)). Internal automated/AI review loops have caught and fixed bugs, but they are NOT a substitute for an independent external human audit. Do not use for real value. `VRNM` is not for sale.
- **Formal verification scope:** Lean 4 (`formal/VernamKernel`) proves invariants of the specification model (`111` audited public theorems at `100%` coverage, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms). The Rust microkernel is linked to that model via `10,014` executable conformance vectors (`tests/lean_conformance.rs`), not a machine-checked Rust MIR refinement proof.
- **Hyperscale scope:** The `1.024B` Global L1 TPS core (`hyperscale_das`, `hyperscale_beacon`, `vernam-rs hyperscale-demo`) implements and unit-verifies the exact `2D-RS-DAS`, fraud proof, Fractal Sum-Tree, gross `Delta_out` turnstile, `10 x 256` Strict All-K WOTS+ commit-reveal Beacon, watchtower, and `< 600 Mbps` NIC budget mechanics in Rust. It has NOT been deployed as a live 4,096-shard global WAN cluster.
- **Simulated components:** The BB84 QKD channel (`src/qkd.rs`) and in-process offline Beaver triple dealing (`src/distributed_mpc.rs` / benchmarks) are currently simulated. Production QKD requires physical ETSI GS QKD 014 hardware HSM endpoints, and trustless distributed offline Beaver preprocessing is future work.
- **Hardened mainnet/testnet defaults:** `--features mainnet` strictly excludes `testnet-http`, `bench-sim`, and dev/demo routes (`hyperscale-demo`, `agi-demo`), and `vernam-subnet-kit --features mainnet` disables `SubprocessStfAdapter`. Deployment configs (`deploy/`) default to `--hardened` with explicit `--validator-keys`. Non-hardened `vernam-rs testnet` refuses non-loopback binds (`127.0.0.1`/`::1` only).
- **Crypto model:** SPDZ arithmetic MACs (`spdz_mpc`), client-blinded vaults, split-verifier USS, and L2 CW-MAC ticks are information-theoretically secure given physical entropy/QKD and distributed offline Beaver preprocessing. Zero-contact offline `vrnm1...` OTS addresses, L2 channel amount checkpoints, `turbo_spdz` commit-then-reveal challenges, fast/hyper per-sender auth tags, and LWMA-1 PoP difficulty rely on `SHA3-256` (post-quantum hash-based).
- **Consensus limit:** Under a `> 1/3` Byzantine cartel, no protocol guarantees automatic liveness. Vernam halts finality safely, slashes offenders via verified proofs, and recovers via deterministic Glass-Break fork choice.

Architecture notes: [VERNAM_V1_ARCHITECTURE.md](VERNAM_V1_ARCHITECTURE.md)
