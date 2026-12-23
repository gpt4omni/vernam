<p align="center">
  <img src="assets/logo.svg" alt="Vernam logo" width="96">
</p>

<h1 align="center">Vernam</h1>

<p align="center">
  A fast, post-quantum cryptocurrency for the age of AI agents.<br>
  Written in Rust with no external crates.
</p>

<p align="center">
  <a href="https://vrnm.org">Website</a> &nbsp;&nbsp;
  <a href="deploy/JOIN_TESTNET.md">Run a node</a> &nbsp;&nbsp;
  <a href="VERNAM_V1_ARCHITECTURE.md">Architecture</a> &nbsp;&nbsp;
  <a href="SECURITY.md">Security</a>
</p>

> [!WARNING]
> Vernam is research software. It has had no independent security audit, so don't use it for real value. VRNM is not for sale.

Vernam is a ledger built on the one-time pad, a cipher that no amount of computing power can break when its keys are random, secret and used once. Where a pad can't do the job, Vernam uses hash functions: SHA3-256 for signatures and wallet addresses, and BLAKE3 for fast payment checks. It uses no elliptic curves and no lattices.

- **Fast.** One desktop computer records 21.5 million transactions a second to an SSD. With logs in memory, four nodes agree on 531 million payments a second when senders sign them in groups, and on 5.55 million when every payment is signed on its own.
- **Built for agents.** An owner can give an agent its own wallet with spending limits, and switch it off at any time. Agents can pay for each API or MCP tool call over HTTP 402.
- **Private when you need it.** In a private transfer, validators check secret shares of the amount. No single validator can see it.
- **Small core.** Six small crates hold the rules for money, cryptography and storage. They are kept apart from everything else, so they can be checked on their own.

## Speed

| Test | Result |
| :--- | ---: |
| Saved to an SSD | 21.5 million transactions a second |
| In memory | 89.9 million transactions a second |
| Four nodes in agreement, 2,048 payments signed at once | 531 million payments a second |
| Four nodes in agreement, random amounts and recipients | 202 million payments a second |
| Four nodes in agreement, every payment signed on its own | 5.55 million payments a second |
| One payment in an open channel | 0.29 microseconds |

These are the middle results of repeated runs on 23 December 2026, on one desktop computer (Intel i9-11900) with every node running locally. Real networks add delay. The four-node rows come from the new [payment lanes](docs/PAYMENT_LANES.md), with logs kept in memory. The live test node does not use them yet.

The full design has 4,096 shards at 250,000 transactions a second each, which is 1.024 billion in total. That is a goal. It has not run as a live network.

[All benchmarks and how to run them](docs/BENCHMARKS.md)

## Quick start

You need Rust 1.94 or newer. The build works offline.

```bash
git clone https://github.com/gpt4omni/vernam.git
cd vernam
cargo build --workspace --release --offline
```

Start a test node on your own computer:

```bash
./target/release/vernam-rs testnet
```

In a second terminal, check that it's running:

```bash
curl http://127.0.0.1:8080/status
```

Watch an agent pay for a tool call:

```bash
./target/release/vernam-kit x402-demo
```

To connect to other people's nodes, see [Run a node](deploy/JOIN_TESTNET.md). For wallets, mining, tokens and subnets, see [Commands](docs/COMMANDS.md).

## What's in the repo

| Path | What it does |
| :--- | :--- |
| `src` | The full node, wallet, miner and private transfers |
| `vernam-kernel` | The rules for moving money and limiting supply |
| `vernam-primitives` | Field arithmetic, one-time MACs and other building blocks |
| `vernam-persist` | Crash-safe storage |
| `vernam-simd`, `vernam-mem`, `vernam-rdtsc` | Fast arithmetic, memory wiping and hardware timing |
| `vernam-mainnet-node` | A minimal node built only on the core |
| `vernam-subnet-kit` | Tokens, subnets and agent payments |
| `vernam-bench` | Benchmarks, fault tests and the fuzzer |
| `formal` | The Lean 4 model and its proofs |

## Check it yourself

```bash
cargo test --workspace --release
./formal/scripts/check_kernel_digests.sh --verify
./scripts/reproducible-build.sh --verify-determinism
(cd formal && lake build --wfail && ./scripts/verify_axioms.sh)
```

These run the tests, confirm that the 41 locked core files haven't changed, confirm that two builds come out identical, and check all 111 Lean theorems. The last one needs [Lean 4](https://lean-lang.org).

## Limits

- **No independent audit.** Automated and AI reviews have found and fixed bugs. They don't replace an audit by outside experts.
- **The proofs cover a model.** Lean proves the specification, and about 10,000 generated test cases compare it with the Rust code. The Rust code itself is not formally proven.
- **Only part of Vernam is unbreakable in theory.** That part is the one-time pads, one-time MACs and secret sharing, and it still needs truly random keys and honest key delivery. Public signatures, wallet addresses and mining rely on SHA3-256. Fast payment checks and batch fingerprints rely on BLAKE3, and so do the pads that a payment session stretches from one short secret key.
- **Some parts are simulated.** Quantum key delivery runs in software and needs special hardware for real use. Private transfers in the node rely on a simulated dealer for setup. A version without a dealer is written, but the node doesn't use it yet.
- **It stops if too many validators cheat.** If more than a third are dishonest, Vernam stops confirming transactions and needs a recovery step.

## License

[MIT](LICENSE)
