<p align="center">
  <img src="assets/logo.svg" alt="Vernam (VRNM) Logo" width="140" />
</p>

# Vernam (`VRNM`) v3.0.0

**Vernam (`VRNM`)** is an open-source, **zero-dependency Rust (`std`-only — `0` external crates in `Cargo.toml` and `vernam-kernel/Cargo.toml`)** research ledger combining:

1. **100% Air-Gapped Offline Key Generation & One-Time Signatures (`vrnm1...` Bech32m):**
   * **Zero-Setup Post-Quantum `OtsHash` (`src/ots_sig.rs`, `src/ots_wal.rs`, `src/keccak.rs`, `src/address.rs`):** RFC 8391-style WOTS+ Merkle signatures over pure-Rust NIST FIPS 202 `SHA3-256` with crash-safe burn-before-sign WAL (`0600`, atomic lock, `fsync` before emit, backup-restore `min_unused_leaf` guard). Receive funds immediately on an offline-generated `vrnm1...` address with **zero prior network registration**.
   * **Pure Information-Theoretic (`P = NP`-Proof) Split-Verifier `ItUss` (`src/uss_it.rs`):** Chaum–Roijakkers / Hanaoka–Shikata–Zheng–Imai degree-$(N-1)$ polynomial Unconditionally Secure Signatures over $\mathbb{F}_{2^{127}-1}$ with exact forgery bound $\le 1 / (2^{127}-1)$ even if $N-1$ of $N$ validators collude with unbounded compute.
   * **Defense-in-Depth `HybridDual` (`AuthTier::HybridDual`):** Binds BOTH `ItUss` (`P = NP`-proof) and `OtsHash` (zero-setup post-quantum) over the exact same canonical `UnsignedTx`.
2. **Dishonest-Majority $(N-1)$-of-$N$ SPDZ IT-MPC & User-as-Party-0 Client-Blinded Vault (`src/spdz_mpc.rs`, `src/client_shield.rs`):**
   * Full-threshold additive sharing over $\mathbb{F}_{2^{127}-1}$ with global SPDZ MACs + BDOZ pairwise IT-MAC cheater blame (`BlameCertificate`), malicious-dealer Beaver triple sacrifice verification, authenticated PSS refresh, and 52-bit range proofs covering the entire `21,000,000 VRNM` supply cap.
   * **`ClientBlindedVault` (Party 0 = User's Device):** Even if **100% of network validators (`N` of `N`) collude**, they learn strictly **0 bits** of a user's shielded balance and any active 1-vern tamper aborts with probability $1 - 1/(2^{127}-1)$.
3. **Decentralized 1-of-N Accountable Safety, Anti-Eclipse P2P & Stateless RPC Gateway (`src/safety_finality.rs`, `src/state_validity.rs`, `src/p2p_mesh.rs`, `src/validator_registry.rs`, `src/rpc_gateway.rs`, `src/protocol_bridge.rs`):**
   * Even if **99.9% of validators** collude and double-sign or attempt to mint above the 21M cap, **1 honest node** can produce a succinct `StateFraudProof` or WOTS+ `EquivocationProof` that permanently slashes offenders (`100%`) and triggers an automatic **Emergency Safety Freeze** inside every `LightClient` and replaceable `StatelessRpcGateway` (which holds **zero keys**).
   * Anti-eclipse Kademlia XOR peer table with strict IPv4 `/16` outbound and `/24` inbound diversity caps, dial-back verification, ban scoring, and a dedicated highest-priority fraud-proof gossip lane.

> **MIT Licensed Open-Source Research Software:** [LICENSE](LICENSE)  
> **Technical Architecture Spec:** [VERNAM_V1_ARCHITECTURE.md](VERNAM_V1_ARCHITECTURE.md)

---

## Honest v3.0 Threat Model & Cryptographic Assumptions

> **IMPORTANT — Read Before Running or Evaluating:**
> **Experimental Research Software (MIT License):** Vernam (`VRNM`) is an experimental, unaudited open-source research ledger released under the [MIT License](LICENSE). **Do NOT use it to store real financial value. `VRNM` is NOT for sale.**

Vernam v3.0 strictly separates **Pure Information-Theoretic (`P = NP`-proof)** guarantees from **Minicrypt Post-Quantum Hash-Based** guarantees, and states **FLP / Byzantine consensus limits** honestly:

| Threat Scenario | What Vernam v3.0 Guarantees | Cryptographic Layer & Exact Assumptions | Honest Limits (What No Protocol Can Guarantee) |
| :--- | :--- | :--- | :--- |
| **100% Malicious Validators (Custody & Theft)** | **Zero unauthorized spends** of user funds; offline-generated `vrnm1...` keys never touch any node or RPC server. | **Minicrypt PQ (`OtsHash`)**: SHA3-256 second-preimage resistance + crash-safe WAL burn-before-sign (`src/ots_sig.rs`, `src/ots_wal.rs`). *Not* `P = NP`-proof (hash-based). | A user who manually clones a keystore and signs two messages with the *same* OTS leaf compromises that leaf (defended by WAL lock + `min_unused_leaf` guard). |
| **100% Colluding Validators (Shielded Balance Privacy)** | **0 bits leaked** about user shielded balance + active 1-vern tamper aborts (`1 - 2⁻¹²⁷`). | **Pure-IT (`P = NP`-proof)**: User-as-Party-0 `ClientBlindedVault` over $\mathbb{F}_{2^{127}-1}$ (`src/client_shield.rs`). | User must keep Party-0 share locally safe; offline deposits use claimable deposit notes (`ShieldedDepositNote`) until absorbed. |
| **99.9% (`N - 1` of `N`) Colluding Validators (MPC & Signatures)** | **0-bit MPC privacy** + identifiable cheater blame; **`ItUss` forgery prob $\le 2^{-127}$** against `N - 1` colluders with unbounded compute. | **Pure-IT (`P = NP`-proof)**: Full-threshold SPDZ IT-MPC (`src/spdz_mpc.rs`) & degree-$(N-1)$ split-verifier `ItUss` (`src/uss_it.rs`). | Pure-IT `ItUss` requires delivering each verifier's independent `vk_j` share pairwise/out-of-band before spending; zero-contact keygen uses `OtsHash` or `HybridDual`. |
| **99.9% Malicious Validators (Consensus & Double-Sign / Inflation)** | **1-of-N State Validity & 21M Supply Cap**: 1 honest node detects inflation or invalid spends and emits a succinct `StateFraudProof`. **Accountable Safety**: WOTS+ `EquivocationProof` triggers 100% slashing + **Emergency Safety Freeze**; subjective checkpoints block deep reorgs even under 100% corrupt signatures. | **Minicrypt (`SHA3-256` Merkle fraud proofs & WOTS+ votes)** + optional **Pure-IT CW state digests** (`src/state_validity.rs`, `src/safety_finality.rs`, `src/protocol_bridge.rs`). | **Honest FLP / Byzantine Liveness Limit:** Under a 99.9% Byzantine majority, **no consensus protocol can guarantee liveness or prevent censorship/halting**. Vernam prioritizes **safety over liveness** — freezing rather than accepting forged supply or silent forks. |
| **Network Eclipse & Single-Server RPC Centralization** | Outbound slots & pinned anchors cannot be evicted by `/16` or `/24` Sybil floods (`AntiEclipsePeerTable`); `StatelessRpcGateway` holds **zero keys** and multi-broadcasts to multiple upstream P2P nodes. | Deterministic `/16` outbound & `/24` inbound caps + Kademlia XOR routing (`src/p2p_mesh.rs`, `src/rpc_gateway.rs`). | Built-in HTTP binds plain HTTP locally; production public endpoints **must** terminate TLS via a reverse proxy (e.g., [`deploy/Caddyfile`](deploy/Caddyfile)). |
| **Entropy & QKD Hardware vs. Software Mode** | Supports `/dev/hwrng`, `VRNM_QRNG_DEVICE`, NIST SP 800-90B continuous health tests, and ETSI GS QKD 014 KME (`src/hw_entropy.rs`, `src/key_transport.rs`). | Pure-IT guarantees against unbounded adversaries require real physical entropy / QKD. | Software-only OS CSPRNG mode inherits the host OS CSPRNG's security assumptions; BB84 in `src/qkd.rs` is software-simulated unless paired with hardware QKD. |

---

## Quick Start (Zero External Crates — Offline Build)

Requires **Rust `>= 1.85`** (edition 2024). Because both `Cargo.toml` and `vernam-kernel/Cargo.toml` have **0 external crates**, Vernam builds 100% offline directly from source:

```bash
git clone https://github.com/gpt4omni/vernam.git
cd vernam
cargo build --release --offline
```

The compiled binary is `./target/release/vernam-rs`.

### 1. Run the Live 5-Pillar v3.0 Security Self-Audit

Verify offline OTS keygen/WAL burn, 99-of-100 Pure-IT `ItUss`, 15-of-16 SPDZ IT-MPC, 100%-collusion `ClientBlindedVault`, and 99-of-100 equivocation + 1-of-N supply-inflation Emergency Safety Freeze in one command:

```bash
./target/release/vernam-rs security-check
```

### 2. Bitcoin-Simple Air-Gapped Offline Wallet (Zero Network Required)

Default `wallet keygen` requires **zero mode flags** and **zero network access** — just like generating a cold Bitcoin wallet:

```bash
# Step 1 (Air-Gapped Machine — 0 network): Generate offline vrnm1... OTS wallet + watch_only.json
# (Optional: add --hybrid for Pure-IT P=NP-proof split-verifier USS + PQ OTS dual signatures!)
./target/release/vernam-rs wallet keygen --name alice

# Step 2 (Online Machine — 0 spend keys): Import watch_only.json & prepare an unsigned tx
./target/release/vernam-rs wallet import-watch --file ~/.vernam/wallets/alice/watch_only.json --name alice-watch
./target/release/vernam-rs wallet prepare-tx \
  --from alice-watch \
  --to vrnm1... \
  --amount 1000000 \
  --out unsigned_tx.json

# Step 3 (Air-Gapped Machine — 0 network): Review summary, WAL-burn leaf BEFORE signing, emit signed_tx.json
./target/release/vernam-rs wallet sign-offline \
  --name alice \
  --in unsigned_tx.json \
  --out signed_tx.json

# Step 4 (Any Machine): Verify 100% offline or broadcast through any untrusted node / Stateless RPC Gateway
./target/release/vernam-rs wallet verify-tx --in signed_tx.json
./target/release/vernam-rs wallet broadcast --in signed_tx.json --node http://127.0.0.1:8081
```

### 3. Run Decentralized P2P Nodes & Replaceable Stateless RPC Gateway

```bash
# Terminal 1: Independent decentralized P2P validator node
./target/release/vernam-rs node --id 0 --bind 127.0.0.1:8080 --advertise 127.0.0.1:8080

# Terminal 2: Replaceable Stateless RPC & Explorer Gateway (ZERO user/validator keys, embedded 1-of-N LightClient)
./target/release/vernam-rs gateway --bind 127.0.0.1:8081 --upstream 127.0.0.1:8080 --committee 4

# Terminal 3: Run full release test suite (unit + cross-subsystem v3 integration tests)
cargo test --workspace --release
```

---

## Measured Benchmarks (Networked First, In-Process Kernel Second)

Measured with `cargo run --release -- bench` (`opt-level = 3`, `lto = true`, `codegen-units = 1`, zero external crates):

### 1. Real Networked Multi-Daemon TCP Throughput (Primary Metric)

| Deployment / Path | Measured Throughput | Latency / Notes |
| :--- | :--- | :--- |
| **4-Daemon Split-Share Real-TCP Shielded MPC (Local Workstation)** | **`~9,571 TPS`** | `~91 µs` p50 across 4 independent TCP validator daemons (1 share per process, pairwise OTP+MAC sockets, `0.04 ms` distributed PSS refresh) |
| **4-Daemon Split-Share Real-TCP Shielded MPC (1-vCore ARM64 VPS)** | **`~1,191 TPS`** | 4 independent TCP validator daemons on 1 ARM64 vCore |
| **Live Cross-Atlantic HTTP/1.1 Shielded Finality** | Network-RTT bound | `~340 ms` WAN RTT (`+1.3 ms` server-side IT-MPC execution) |

### 2. Single-Machine In-Process Kernel Benchmarks (No Network / No Disk I/O)

| Kernel Subsystem | Local Workstation (i9-11900, 16T, AVX-512) | 1-vCore ARM64 VPS | Notes |
| :--- | :--- | :--- | :--- |
| **Express Lane (`VRNM-Fast`) 4-Val In-Process BFT** | **77.6M – 85.7M TPS** (`0.117 ms/block`) | **5.29M TPS** | 4 persistent threads, 2-phase BFT + 24 OTP/CW votes/block + 4-way pipelined CW block seals |
| **Shielded Lane (`VRNM-Private`) In-Process IT-MPC** | **690k – 1.46M TPS** (up to 1.66M peak) | **166k TPS** | Beaver Square Pairs + Shared-Factor Beaver Stars + blinded $[\rho]\cdot[Z]$ Schwartz–Zippel RLC (`< 2⁻¹²¹` soundness) |
| **SIMD OTP XOR** | **51.0 – 61.29 GB/s** (`AVX-512F`) | **22.10 GB/s** (`ARM64 NEON`) | Runtime-dispatched SIMD / portable word XOR |
| **4-Way Fused Carter–Wegman MAC** ($\mathbb{F}_{2^{127}-1}$) | **13.6M – 15.9M ops/s** (`6.09 GB/s`) | Portable 128-bit | Runtime `BMI2`/`ADX` dispatch |
| **Toeplitz QKD Privacy Amplification** | **177 – 260 Mbps** (`VPOPCNTDQ`) | Portable GF(2) | 2-universal GF(2) Toeplitz hashing |

---

## Architecture & Module Map (43 Library Modules + CLI, Zero External Crates)

| Layer | Modules | Security Tier |
| :--- | :--- | :--- |
| **Core IT Primitives & Storage** | `field.rs`, `otp.rs`, `turbo_crypto.rs`, `storage.rs` | Pure-IT (`P = NP`-proof) |
| **v3.0 Pure-IT Unconditionally Secure Signatures** | `uss_it.rs` | Pure-IT (`P = NP`-proof, degree $N-1$) |
| **v3.0 Offline Keygen, Bech32m, WOTS+ OTS & Cold Wallet** | `keccak.rs`, `address.rs`, `ots_sig.rs`, `ots_wal.rs`, `cold_wallet.rs` | Minicrypt PQ (`SHA3-256` / WOTS+) + `HybridDual` |
| **v3.0 Dishonest-Majority SPDZ IT-MPC & Client-Blinded Vault** | `spdz_mpc.rs`, `client_shield.rs` | Pure-IT (`P = NP`-proof, $(N-1)/N$ & $N/(N+1)$) |
| **v3.0 1-of-N State Validity, Accountable Safety & Bridge** | `state_validity.rs`, `safety_finality.rs`, `protocol_bridge.rs`, `validator_registry.rs` | Minicrypt Merkle/WOTS+ + Optional Pure-IT CW digests |
| **v3.0 Anti-Eclipse P2P Mesh & Stateless RPC Gateway** | `p2p_mesh.rs`, `rpc_gateway.rs`, `p2p_node.rs` | Zero-Custody Stateless Relay + `/16` & `/24` Sybil Caps |
| **Express BFT Lane & Classic Shielded MPC Daemons** | `bft.rs`, `fast_engine.rs`, `turbo_express.rs`, `privacy_mpc.rs`, `turbo_shielded.rs`, `distributed_mpc.rs`, `validator_daemon.rs`, `dynamic_quorum.rs`, `oblivious_shuffle.rs`, `vault_recovery.rs` | Pure-IT Core |
| **Confidential Circuits VM & DeFi** | `mpc_vm.rs`, `mpc_bytecode.rs`, `mpc_defi.rs`, `adaptive_tuner.rs` | Pure-IT Arithmetic Circuits |
| **PoP Mining, Beacon, QKD & Entropy** | `entropy_beacon.rs`, `pop_mining.rs`, `qkd.rs`, `hw_entropy.rs`, `entropy_harvester.rs`, `key_transport.rs`, `geo_triangulation.rs`, `tokenomics.rs` | Pure-IT + Physical Entropy / QKD |
| **Dev Testnet, Web Explorer, Wallet & CLI** | `testnet_server.rs`, `explorer_ui.rs`, `wallet.rs`, `main.rs` | Self-Contained Zero-CDN UI & CLI |

---

## CLI Command Reference

| Command | Description |
| :--- | :--- |
| `vrnm security-check` | Live 5-pillar v3.0 security self-audit (OTS, 99/100 `ItUss`, 15/16 SPDZ, 100% `ClientBlindedVault`, 99/100 Equivocation + Inflation Freeze) |
| `vrnm wallet keygen [--name default] [--hybrid]` | 100% offline air-gapped `vrnm1...` OTS/Hybrid wallet + `watch_only.json` (zero flags & zero network required) |
| `vrnm wallet import-watch --file <watch_only.json>` | Import watch-only wallet onto an online machine (zero spend keys) |
| `vrnm wallet prepare-tx --from <w> --to <vrnm1...> --amount <u64>` | Create portable `unsigned_tx.json` with on-chain `min_unused_leaf` safety guard |
| `vrnm wallet sign-offline --name <w> --in unsigned_tx.json` | Air-gapped signing (WAL-burns leaf with `fsync` before emitting `signed_tx.json`) |
| `vrnm wallet verify-tx --in signed_tx.json` | Standalone 100% offline signature & format verification |
| `vrnm wallet broadcast --in signed_tx.json --node <url>` | Local verify + broadcast to any P2P node or `StatelessRpcGateway` |
| `vrnm gateway --upstream <host:port,...> [--bind 127.0.0.1:8081]` | Start a replaceable stateless RPC & Explorer gateway (zero keys, embedded 1-of-N `LightClient`) |
| `vrnm node [--id N] [--bind ADDR] [--seed HOST:PORT]` | Start an independent decentralized P2P validator node |
| `vrnm validator [--id 0] [--committee 4] [--bind ...]` | Start a single-share multi-host IT-MPC validator daemon |
| `vrnm testnet [--bind 127.0.0.1:8080] [--data-dir <path>]` | Start local dev 4-validator HTTP testnet + zero-CDN Web Explorer |
| `vrnm miner \| pop-mine \| hw-entropy \| bench \| demo \| v1-demo \| v2-demo \| circuits-demo` | Proof-of-Pad miner, hardware QRNG health probe, benchmarks, and subsystem showcases |

---

## Multi-Node Docker & Reverse-Proxy Deployment

Spin up a 4-container decentralized P2P mesh locally with Docker Compose:

```bash
docker compose -f deploy/docker-compose.multi-node.yml up -d --build
```

In production, terminate TLS in front of `:8080` / `:8081` using [`deploy/Caddyfile`](deploy/Caddyfile). See [deploy/DEPLOY_VPS.md](deploy/DEPLOY_VPS.md) and [deploy/JOIN_TESTNET.md](deploy/JOIN_TESTNET.md) for full operator documentation.

---

## License

Released under the [MIT License](LICENSE). Copyright (c) 2026 Vernam (VRNM) Contributors.
