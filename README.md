<p align="center">
  <img src="assets/logo.svg" alt="Vernam (VRNM)" width="112" />
</p>

<h1 align="center">Vernam (<code>VRNM</code>)</h1>

<p align="center">
  Zero-dependency Rust ledger built on information theory over F<sub>2<sup>127</sup>-1</sub>.<br/>
  <code>0 external crates</code> · <code>0.5 VRNM</code> tail emission + <code>20%</code> fee burn · <code>1 vern</code> min fee · <code>MIT</code>
</p>

---

## Core Design

- **Information-theoretic core:** One-time pads, Carter-Wegman MACs, split-verifier USS, and full-threshold `(N-1)`-of-`N` SPDZ MPC over `F_{2^127-1}`. No elliptic curves.
- **Offline wallets:** Air-gapped `vrnm1...` key generation and burn-before-sign WOTS+ Merkle one-time signatures with zero server registration.
- **Dishonest-majority safety:** User-blinded vaults leak 0 bits even if all validators collude. Any single honest node can emit a `< 4 KB` verified fraud proof to slash a malicious cartel and trigger deterministic Glass-Break committee recovery.
- **Monetary policy & mining:** Smooth continuous integer decay from `50 VRNM` to a permanent `0.5 VRNM` tail emission floor, offset by `20%` permanent fee burn. Clamped LWMA-1 network difficulty with SHA3-256 Proof-of-Pad payouts (`--payout <vrnm1...>`).
- **Programmable agent primitives:** Sandboxed `.vca` v2 VM (express and private SPDZ modes), spending-capped delegated agent wallets, private compute escrow, and feeless L2 streaming payment channels.
- **Zero dependencies:** Pure `std` Rust (`0` crates in `Cargo.toml`). Builds offline.

---

## Benchmarks (`v4.1.0`)

Intel i9-11900 (8 AVX-512IFMA cores, `cargo run --release -- bench --hyper`). All numbers report real wall-clock execution with honest scope labels.

| Layer | Result (`v4.1.0`) | Scope |
| :--- | :--- | :--- |
| L1 per-sender auth execution | **8.80M TPS** | In-process (8 shards, per-tx CW tag + batch MAC) |
| L1 proposer-batch-sealed execution | **1.23B TPS** | In-process (8 shards, batch MAC only, no per-sender sigs) |
| 4-daemon TCP consensus (loopback) | **91.69M TPS** (`0.13 ms` p50) | Real TCP sockets over `127.0.0.1` (`16.02 B/tx`, batch-sealed) |
| 4-daemon TCP (`100 ms` delay queue) | **4.99M TPS** | Real TCP over loopback + 100 ms user-space delay queue |
| Shielded `(N-1)`-of-`N` SPDZ (52-bit) | **322k TPS** (`722M/s` MACs) | In-process shared-mem full 52-bit range proofs |
| Owned-object fast path | **41.15M TPS** (`398 us`) | In-process distinct per-shard keys, 64-bit auth |
| L2 streaming channels | **448 ns/tick** (`475M ticks/s`) | Feeless off-chain SHAKE256 + CW streams |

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
- **Crypto model:** SPDZ MPC, client-blinded vaults, split-verifier USS, and L2 streams are information-theoretically secure given physical entropy/QKD. Zero-contact offline `vrnm1...` OTS addresses and LWMA-1 PoP difficulty rely on `SHA3-256` (post-quantum hash-based).
- **Consensus limit:** Under a `> 1/3` Byzantine cartel, no protocol guarantees automatic liveness. Vernam halts finality safely, slashes offenders via `< 4 KB` verified proofs, and recovers via deterministic Glass-Break fork choice.

Architecture notes: [VERNAM_V1_ARCHITECTURE.md](VERNAM_V1_ARCHITECTURE.md)
