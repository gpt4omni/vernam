<p align="center">
  <img src="assets/logo.svg" alt="Vernam (VRNM)" width="112" />
</p>

<h1 align="center">Vernam (<code>VRNM</code>)</h1>

<p align="center">
  Zero-dependency Rust ledger built on information theory over F<sub>2<sup>127</sup>-1</sub>.<br/>
  <code>0 external crates</code> · <code>21M cap</code> · <code>1 vern</code> min fee · <code>MIT</code>
</p>

---

## Core Design

- **Information-theoretic core:** One-time pads, Carter-Wegman MACs, split-verifier USS, and full-threshold `(N-1)`-of-`N` SPDZ MPC over `F_{2^127-1}`. No elliptic curves.
- **Offline wallets:** Air-gapped `vrnm1...` key generation and burn-before-sign WOTS+ Merkle one-time signatures with zero server registration.
- **Dishonest-majority safety:** User-blinded vaults leak 0 bits even if all validators collude. Any single honest node can emit a `< 4 KB` fraud proof to slash a malicious cartel and trigger deterministic Glass-Break committee recovery.
- **Programmable agent primitives:** Sandboxed `.vca` v2 VM (express and private SPDZ modes), spending-capped delegated agent wallets, private compute escrow, and feeless L2 streaming payment channels.
- **Zero dependencies:** Pure `std` Rust (`0` crates in `Cargo.toml`). Builds offline.

---

## Benchmarks

Intel i9-11900 (8 AVX-512IFMA cores, `cargo run --release -- bench --hyper`). Every transaction runs real authentication, state updates, and replay checks.

| Layer | Result (`v4.0.0`) | Scope |
| :--- | :--- | :--- |
| L1 sharded execution | **2.05B TPS** | In-process (8 AVX-512 shards) |
| 4-daemon TCP consensus | **101.1M TPS** (`0.11 ms` p50) | Real TCP sockets (loopback) |
| 4-daemon TCP (`100 ms` WAN) | **7.52M TPS** (`16 B/tx`) | Real TCP + 100 ms delay (`1.024B` across 1,024 shards at `225 Mbps`/node) |
| Shielded `(N-1)`-of-`N` SPDZ | **1.99M TPS** (`1.76B/s` MACs) | In-process private transfers |
| Owned-object fast path | **19M to 79M TPS** | Lock-free 1-round execution |
| L2 streaming channels | **43 ns/tick** (`461M ticks/s`) | Feeless off-chain CW streams |

---

## Build & Run

Requires Rust `>= 1.85`:

```bash
git clone https://github.com/gpt4omni/vernam.git
cd vernam
cargo build --release --offline
```

Verify and benchmark:

```bash
./target/release/vernam-rs security-check
./target/release/vernam-rs bench --hyper
./target/release/vernam-rs bench --wan-sol
./target/release/vernam-rs agi-demo
./target/release/vernam-rs localnet-chaos
RUSTFLAGS="-D warnings" cargo test --workspace --release
```

Air-gapped offline wallet:

```bash
./target/release/vernam-rs wallet keygen --name alice
./target/release/vernam-rs wallet sign-offline --name alice --in unsigned.json --out signed.json
```

---

## Notes & Limits

- **Unaudited research testnet.** MIT licensed ([LICENSE](LICENSE)). Do not use for real value. `VRNM` is not for sale.
- **Crypto model:** SPDZ MPC, client-blinded vaults, split-verifier USS, and L2 streams are information-theoretically secure given physical entropy/QKD. Zero-contact offline `vrnm1...` OTS addresses rely on `SHA3-256` (post-quantum hash-based).
- **Consensus limit:** Under a `> 1/3` Byzantine cartel, no protocol guarantees automatic liveness. Vernam halts finality safely, slashes offenders via `< 4 KB` proofs, and recovers via deterministic Glass-Break fork choice.

Architecture notes: [VERNAM_V1_ARCHITECTURE.md](VERNAM_V1_ARCHITECTURE.md)
