<p align="center">
  <img src="assets/logo.svg" alt="Vernam (VRNM)" width="112" />
</p>

<h1 align="center">Vernam (<code>VRNM</code>)</h1>

<p align="center">
  Zero-dependency Rust ledger built on information theory over F<sub>2<sup>127</sup>-1</sub>.<br/>
  <code>0 external crates</code> · <code>0.5 VRNM</code> tail emission + <code>20%</code> fee burn · <code>10,000 vern</code> L1 Express fee · <code>MIT</code>
</p>

---

## Core Design

- **Information-theoretic core:** One-time pads, Carter-Wegman MACs, split-verifier USS, and full-threshold `(N-1)`-of-`N` SPDZ MPC over `F_{2^127-1}`. No elliptic curves.
- **Offline wallets:** Air-gapped `vrnm1...` key generation and burn-before-sign WOTS+ Merkle one-time signatures with zero server registration.
- **Dishonest-majority safety:** User-blinded vaults leak 0 bits even if all validators collude (for same-vault notes). Any single honest node can emit a cryptographically verified fraud proof to slash a malicious cartel and trigger deterministic Glass-Break committee recovery.
- **Monetary policy & mining:** Smooth continuous integer decay from `50 VRNM` to a permanent `0.5 VRNM` tail emission floor, offset by `20%` permanent fee burn. Monotonic LWMA-1 network difficulty with SHA3-256 Proof-of-Pad payouts (`--payout <vrnm1...>`).
- **Programmable agent primitives:** Sandboxed `.vca` v2 VM (express and private SPDZ modes), spending-capped delegated agent wallets, private compute escrow, and feeless L2 streaming payment channels with payer-signed WOTS+ Merkle checkpoints.
- **Zero dependencies:** Pure `std` Rust (`0` external crates; links only workspace-local `vernam-kernel`). Builds offline.

---

## Benchmarks (`v4.6.0`)

Intel i9-11900 (8 AVX-512IFMA cores, `cargo run --release -- bench --hyper`). Every row reports real wall-clock measurements with exact scope and prep costs.

| Layer | Result (`v4.6.0`) | Exact Scope |
| :--- | :--- | :--- |
| L1 per-sender keyed SHA3-256 auth | **4.51M TPS exec** / **978k TPS prep+exec** (`prep 0.42 s`) | In-memory 8 shards (`32 KiB/shard` L1d-hot), per-tx keyed SHA3-256 + batch MAC (not WOTS+/USS, no network/disk) |
| L1 proposer-batch-sealed | **10.5M TPS exec** / **8.33M TPS prep+exec** (`prep 0.04 s`) | In-memory 8 shards (`32 KiB/shard` L1d-hot), registered batch MAC only (no per-sender sigs) |
| 4-thread 2-phase BFT TCP | **371k TPS** (`14.1 ms` p50 finality) | Single-process `127.0.0.1` sockets, `B=8192, W=16, 64 waves`, per-sender auth + Prepare/Commit QC + follower ACK (`96.35 B/tx`) |
| 4-thread 2-phase BFT TCP (`100 ms` delay) | **310k TPS** (`314.3 ms` p50 finality) | Matched config (`B=8192, W=16, 64 waves`) + 100 ms user-space FIFO delay queue + follower ACK (not real WAN TCP/`tc netem`) |
| Shielded `(3-of-4)` SPDZ (52-bit) | **113k TPS online** / **1,471 TPS prep+online** (`prep 1.37 s`) | In-process shared-mem, 52-bit amount-only privacy (no sender auth/recipient bucket), simulated dealer triples |
| Owned-object fast path | **2.62M TPS exec** / **701k TPS pre-sign+exec** | 8 independent single-node non-consensus clusters, multi-round zero-sum transfers, per-round keygen timed in pre-sign |
| L2 streaming channels (full tick) | **1,083 ns/tick** (`924k ticks/s` 1T, `63.5 ms` setup) | Feeless off-chain real SHA3-256 + CW-MAC + pad burn + WOTS+ checkpointing |

---

## Build & Run

Requires Rust `>= 1.85`:

```bash
git clone https://github.com/gpt4omni/vernam.git
cd vernam
cargo build --release --offline
```

Verify, benchmark, and install the desktop GUI wallet:

```bash
./target/release/vernam-rs security-check
./target/release/vernam-rs bench --hyper
./target/release/vernam-rs bench --wan-sol
./target/release/vernam-rs agi-demo
./target/release/vernam-rs localnet-chaos
./target/release/vernam-rs install-gui
RUSTFLAGS="-D warnings" cargo test --workspace --release
```

Air-gapped offline wallet & CPU mining with payout:

```bash
./target/release/vernam-rs wallet keygen --name alice
./target/release/vernam-rs wallet sign-offline --name alice --in unsigned.json --out signed.json
./target/release/vernam-rs miner --id 0 --cores 4 --node http://127.0.0.1:8080 --payout vrnm1...
```

---

## Notes & Limits

- **Unaudited research testnet.** MIT licensed ([LICENSE](LICENSE)). Do not use for real value. `VRNM` is not for sale.
- **Crypto model:** SPDZ arithmetic MACs (`spdz_mpc`), client-blinded vaults, split-verifier USS, and L2 CW-MAC ticks are information-theoretically secure given physical entropy/QKD and distributed offline Beaver preprocessing (local benchmarks simulate offline triple dealing in-process). Zero-contact offline `vrnm1...` OTS addresses, L2 channel amount checkpoints, `turbo_spdz` commit-then-reveal challenges, fast/hyper per-sender auth tags, and LWMA-1 PoP difficulty rely on `SHA3-256` (post-quantum hash-based).
- **Consensus limit:** Under a `> 1/3` Byzantine cartel, no protocol guarantees automatic liveness. Vernam halts finality safely, slashes offenders via verified proofs, and recovers via deterministic Glass-Break fork choice.

Architecture notes: [VERNAM_V1_ARCHITECTURE.md](VERNAM_V1_ARCHITECTURE.md)
