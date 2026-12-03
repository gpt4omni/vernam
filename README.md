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

- **The Vernam Nest microkernel (`~15k` LOC core):** Cargo-graph sealed 6-crate workspace (`vernam-mem`, `vernam-rdtsc`, `vernam-simd`, `vernam-primitives`, `vernam-kernel`, `vernam-persist`) isolating state-transition, supply conservation, and crash-safe persistence invariants away from the larger application/demo surface (`src/`).
- **Lean 4 specification model + conformance vectors:** `formal/VernamKernel` contains `98` theorem/lemma declarations (`76` audited in `verify_axioms.sh`, `lake build --wfail`, `0` `sorryAx`, `0` `Lean.ofReduceBool`). Lean verifies the specification model, which is cross-checked against Rust via `10,003+` executable conformance vectors (`tests/lean_conformance.rs`) rather than a Rust MIR refinement proof.
- **Information-theoretic & hash-based crypto:** One-time pads, Carter-Wegman MACs, split-verifier USS, and full-threshold `(N-1)`-of-`N` SPDZ MPC over `F_{2^127-1}`, plus asymmetric SHA3-256 WOTS+ Merkle signatures (`0` elliptic curves, `0` structured lattices). Cross-checked by NIST FIPS 202 vectors and an independent Python 3 KAT suite (`tests/crypto_kat_python.rs` covering `SHA3-256`, `SHAKE256`, `GF(2^127-1)`, and WOTS+ Merkle chains).
- **Offline wallets:** Air-gapped `vrnm1...` key generation and burn-before-sign WOTS+ Merkle one-time signatures with zero server registration.
- **Dishonest-majority safety:** User-blinded vaults leak 0 bits even if all validators collude (for same-vault notes). Any single honest node can emit a cryptographically verified fraud proof to slash a malicious cartel and trigger deterministic Glass-Break committee recovery.
- **Monetary policy & mining:** Smooth continuous integer decay from `50 VRNM` to a permanent `0.5 VRNM` tail emission floor, offset by `20%` permanent fee burn. Monotonic LWMA-1 network difficulty with SHA3-256 Proof-of-Pad payouts (`--payout <vrnm1...>`).
- **Programmable agent primitives:** Feature-gated (excluded from `--features mainnet`) `.vca` v2 VM, spending-capped delegated agent wallets, private compute escrow, and feeless L2 streaming payment channels with payer-signed WOTS+ Merkle checkpoints.
- **Zero dependencies:** Pure `std` Rust (`0` external crates.io dependencies across all 7 workspace crates). Builds offline.

---

## Benchmarks (`v5.3.0`)

Intel i9-11900 (8 AVX-512IFMA cores, `./target/release/vernam-rs bench --hyper`, measured at host load average `18.3`). Every row reports real wall-clock measurements with exact scope and prep costs.

| Layer | Result (`v5.3.0`) | Exact Scope |
| :--- | :--- | :--- |
| L1 per-sender keyed SHA3-256 auth | **5.12M TPS exec** / **1.07M TPS prep+exec** (`prep 0.39 s`) | In-memory 8 shards (`32 KiB/shard` L1d-hot), per-tx keyed SHA3-256 + batch MAC (not WOTS+/USS, no network/disk) |
| L1 proposer-batch-sealed | **15.41M TPS exec** / **11.18M TPS prep+exec** (`prep 0.04 s`) | In-memory 8 shards (`32 KiB/shard` L1d-hot), registered batch MAC only (no per-sender sigs) |
| 4-thread 2-phase BFT TCP | **272k TPS** (`20.2 ms` p50 finality) | Single-process `127.0.0.1` sockets, `B=8192, W=16, 64 waves`, per-sender auth + Prepare/Commit QC + follower ACK (`96.35 B/tx`) |
| 4-thread 2-phase BFT TCP (`100 ms` delay) | **251k TPS** (`321.9 ms` p50 finality) | Matched config (`B=8192, W=16, 64 waves`) + 100 ms user-space FIFO delay queue + follower ACK (not real WAN TCP/`tc netem`) |
| Shielded `(3-of-4)` SPDZ (52-bit) | **15.2k TPS online** / **941 TPS prep+online** (`prep 2.04 s`) | In-process shared-mem, 52-bit amount-only privacy (no sender auth/recipient bucket), simulated dealer triples |
| Owned-object fast path | **3.18M TPS exec** / **1.09M TPS pre-sign+exec** | 8 independent single-node non-consensus clusters, multi-round zero-sum transfers, per-round keygen timed in pre-sign |
| L2 streaming channels (full tick) | **1,305 ns/tick** (`767k ticks/s` 1T, `95.1 ms` setup) | Feeless off-chain real SHA3-256 + CW-MAC + pad burn + WOTS+ checkpointing |
| Production `DurableKernel` L1 (Track G) | **2,140 TPS** (`231.8 ms` p50 wave finality) | Single-node full asymmetric SHA3-256 WOTS+ `VerifiedAuth` + atomic `MANIFEST.current` commit + reboot verify (tmpfs) |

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

- **No external third-party human security audit yet.** MIT licensed ([LICENSE](LICENSE)). Internal automated/AI review loops have caught and fixed bugs, but they are NOT a substitute for an independent external human audit. Do not use for real value. `VRNM` is not for sale.
- **Formal verification scope:** Lean 4 (`formal/VernamKernel`) proves invariants of the specification model (`98` theorems/lemmas, `76` audited, `0` `sorryAx`/custom axioms). The Rust microkernel is linked to that model via executable conformance vectors (`tests/lean_conformance.rs`), not a machine-checked Rust MIR refinement proof.
- **Simulated components:** The BB84 QKD channel (`src/qkd.rs`) and in-process offline Beaver triple dealing (`src/distributed_mpc.rs` / benchmarks) are currently simulated. Production QKD requires physical ETSI GS QKD 014 hardware HSM endpoints, and trustless distributed offline Beaver preprocessing is future work.
- **Hardened testnet defaults:** Deployment configs (`deploy/`) default to `--hardened` with explicit `--validator-keys`. Non-hardened `vrnm testnet` refuses non-loopback binds (`127.0.0.1`/`::1` only). Hardened `POST /tx/signed` rejects unilateral unsigned settlement (`403`) and requires a verified `2f+1` validator-signed `bft_qc_hex` `QuorumCertificate` (or multi-node `vrnm node` BFT quorum).
- **Crypto model:** SPDZ arithmetic MACs (`spdz_mpc`), client-blinded vaults, split-verifier USS, and L2 CW-MAC ticks are information-theoretically secure given physical entropy/QKD and distributed offline Beaver preprocessing. Zero-contact offline `vrnm1...` OTS addresses, L2 channel amount checkpoints, `turbo_spdz` commit-then-reveal challenges, fast/hyper per-sender auth tags, and LWMA-1 PoP difficulty rely on `SHA3-256` (post-quantum hash-based).
- **Consensus limit:** Under a `> 1/3` Byzantine cartel, no protocol guarantees automatic liveness. Vernam halts finality safely, slashes offenders via verified proofs, and recovers via deterministic Glass-Break fork choice.

Architecture notes: [VERNAM_V1_ARCHITECTURE.md](VERNAM_V1_ARCHITECTURE.md)
