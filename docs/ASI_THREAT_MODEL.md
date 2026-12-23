# Vernam ASI Threat Model (AI 2027)

This document defines the adversarial model assumed by Vernam (`VRNM`) against automated, superhuman, and quantum-capable attackers (the "AI 2027 / ASI" threat regime). It maps each threat class to the exact code and formal defenses in this repository, and states the physical and social assumptions that software alone cannot enforce.

## Scope and Design Premise

Most blockchains assume attackers are compute-bounded, find software bugs at human speed, and respect probabilistic algebraic hardness (ECDSA, BLS, lattices, SNARKs). Under an ASI adversary, those assumptions weaken at the same time:

1. Automated cryptanalysis accelerates breaks in structured algebraic assumptions and quantum algorithms.
2. Machine-pace auditing and fuzzing discover parser, state-machine, and dependency bugs faster than human patch cycles.
3. Autonomous AI agents that hold hot keys can be hijacked through indirect prompt injection.
4. Concentrated compute clusters can monopolize permissionless mining, oscillate difficulty, or buy stake-weighted governance.
5. Superhuman social engineering targets maintainers, multisig signers, and validator operators to inject backdoors or override consensus rules.

Vernam shrinks the trusted computing base (TCB) to a zero-dependency Rust microkernel backed by information-theoretic authentication where possible, hash-based cryptography where public verifiability is required, and zero privileged admin keys.

## Threat-to-Defense Matrix

| Threat Class | Attack Vector | Code and Formal Defense |
| :--- | :--- | :--- |
| Automated cryptanalysis | Breaking elliptic curves, lattices, or hash preimages | `HybridDual` (`WOTS+` SHA3-256 + `IT-USS`), `F_(2^127-1)` Carter-Wegman MACs, SPDZ IT-MPC, `CryptoSuiteId` anti-downgrade agility |
| Machine-pace zero-day discovery | Supply-chain crates, parser bugs, consensus divergence | `0` external crates, `vernam-mainnet-node` minimal binary, `#![no_std]` / `#![forbid(unsafe_code)]` Nest kernel, `111/111` Lean 4 theorems + Rust conformance suites + continuous fuzzing |
| Indirect prompt injection | Malicious data hijacking an AI agent wallet | `AgentCapabilityCert` root-signed spend caps, domain bitmasks, expiry heights, instant revocation, `hardware_signer` air-gapped root boundary |
| Sybil and compute cartels | Mining monopolization, LWMA-1 oscillation, stake plutocracy | Hardened `POST /mine/submit` 8/16 (50%) sliding-window cap and 2s per-address cooldown, `vernam_public_mining_unique_miners_window`, flat equal validator bonds (`1 seat = 1 vote`), `PopRewardPolicy` entropy score caps |
| Social engineering and governance capture | Admin backdoors, covert inflation, forced upgrades | Zero admin/mint/pause keys, deterministic `TokenomicsEngine::audit_emission_invariants`, fraud-proof `Emergency Safety Freeze`, reproducible builds + locked SHA-256 kernel digests |

## 1. Automated Cryptanalysis

**Threat:** An ASI discovers sub-exponential breaks in structured public-key assumptions (elliptic curves, pairings, module lattices) or deploys fault-tolerant quantum computers against public keys and ciphertexts.

**Defenses in code:**
- **Zero structured public-key cryptography:** Vernam uses zero RSA, ECDSA, Ed25519, BLS, or lattice signatures.
- **Information-theoretic core primitives:** Link authentication, settlement tags, and shielded transactions use Carter-Wegman polynomial MACs over the Mersenne prime field `F_(2^127 - 1)` (`vernam-primitives`, `src/field.rs`) and SPDZ IT-MPC (`src/spdz_mpc.rs`, `src/privacy_mpc.rs`). Confidentiality and MAC unforgeability do not depend on `P != NP` when backed by real one-time pad entropy.
- **`HybridDual` transaction authentication:** Cold wallets (`src/cold_wallet.rs`, `src/ots_sig.rs`, `src/uss_it.rs`) support `AuthTier::HybridDual`, binding hash-based stateful `WOTS+` over `SHA3-256` together with split-verifier information-theoretic Universal Signature Scheme (`IT-USS`) shares. Forging a spend requires breaking both `SHA3-256` and the split-verifier IT-USS threshold simultaneously.
- **Versioned crypto-agility (`CryptoSuiteId`):** `vernam-primitives/src/crypto_suite.rs` defines non-zero versioned suite IDs (`WotsSha3_256 = 1`, `HybridWotsUss = 2`) with monotonic `security_rank` checks (`validate_no_downgrade`). If `SHA3-256` ever shows structural weakness, a replacement hash suite can be activated at a new ID without renumbering or permitting downgrade attacks.
- **Separate hash for fast payments:** Payments inside an open session or channel, batch fingerprints, and private-transfer commitments use `BLAKE3` (`src/blake3.rs`), which is several times faster than `SHA3-256` but has a smaller safety margin. Wallet signatures, addresses, session approvals, and mining stay on `SHA3-256`. If `BLAKE3` were broken, an attacker could threaten payments up to the spending cap of open sessions, and the fingerprints nodes agree on, but could not forge a wallet signature.
- **Zero-dealer Beaver preprocessing (`distributed_beaver`):** Offline Beaver multiplication triples for the shielded IT-MPC lane are designed around distributed zero-dealer generation (`distributed_beaver` / `src/distributed_mpc.rs`) so no single trusted dealer ever observes plaintext triple correlations.

## 2. Machine-Pace Zero-Day Discovery

**Threat:** Automated vulnerability scanners find memory-corruption bugs, third-party crate backdoors, integer overflows, or consensus split bugs across node implementations in minutes.

**Defenses in code:**
- **Zero external dependencies:** All workspace crates build with `0` third-party crates (`cargo build --workspace --release --offline --locked`), verified by `tests/nest_architecture_gate.rs`. There is no external dependency tree to poison.
- **Minimal mainnet binary (`vernam-mainnet-node`):** Production builds compile with `--no-default-features --features mainnet,simd`, excluding `testnet-http`, `bench-sim`, explorer UI, dev faucets, and non-consensus routes so the exposed attack surface is minimal.
- **Cargo-sealed microkernel ("The Vernam Nest"):** Consensus-critical math and state transitions live in `#![no_std]` and `#![forbid(unsafe_code)]` crates (`vernam-primitives`, `vernam-kernel`) sealed behind `vernam-persist` (`DurableKernel`, monotonic burn-before-sign `OtsWalStore`). `tests/nest_architecture_gate.rs` fails if upper layers bypass `vernam-persist`, introduce `unsafe`, or call `mem::forget` inside Ring 0 or Ring 2.
- **Lean 4 formal verification and Rust refinement suites:** `formal/VernamKernel` proves `111/111` public theorems covering `F_(2^127 - 1)` arithmetic, SPDZ MAC soundness, BFT/BGW safety, commit-gate invariants, supply conservation, and turnstile bounds (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms). `./formal/scripts/check_kernel_digests.sh --verify` locks `41/41` SHA-256 digests of the kernel and formal files. Executable conformance suites (`tests/lean_conformance.rs`, `tests/nest_diff_oracle.rs`) and continuous mutation fuzzing (`tests/nest_fuzz_*.rs`, `vernam-bench fuzz`) cross-check the Rust implementation against the Lean specification model.

## 3. Indirect Prompt Injection and Agent Hijacking

**Threat:** Users and operators delegate payments or node tasks to autonomous AI agents. An attacker embeds adversarial instructions inside a memo, webpage, or API response to hijack the agent and drain funds.

**Defenses in code:**
- **Capability-scoped agent delegation (`AgentCapabilityCert`):** In `src/agent_capability.rs` and `src/agi_runtime.rs`, root keys never live inside an agent runtime. The owner signs an `AgentCapabilityCert` offline that enforces hard on-chain bounds: per-transaction and cumulative spend caps, `allowed_domains` bitmasks, explicit expiration height, and single-use leaf tracking.
- **Instant owner revocation:** Root owners can revoke any delegated `AgentCapabilityCert` on-chain via `CapabilityRevocation`, cutting off a compromised agent immediately regardless of agent state.
- **Air-gapped root signing boundary (`hardware_signer` / `cold_wallet`):** Root key generation and high-value signing stay behind an air-gapped `hardware_signer` and offline `cold_wallet` flow (`prepare-tx` online, `sign-offline` air-gapped, `broadcast` online) backed by monotonic burn-before-sign OTS WAL persistence (`OtsWalStore`). Even total compromise of an online agent host or watch node yields zero root key material.

## 4. Sybil and Compute Cartels

**Threat:** An ASI controlling massive hashpower or capital attempts to mine 100% of public blocks, whip LWMA-1 difficulty up and down with bursty solves, or buy supermajority voting power in validator consensus.

**Defenses in code:**
- **Public mining anti-cartel guard (`src/testnet_server.rs`):** In hardened mode (`--hardened`), `POST /mine/submit` tracks a bounded sliding window (`recent_public_miners`, `WINDOW = 16` blocks) normalized on canonical lowercase Bech32m addresses:
  1. **50% dominance cap:** Any single payout address is capped at `<= 8` wins in the recent 16-block window (returning `429 Too Many Requests` if accepting the block would exceed 50%), leaving open slots for independent miners without deadlocking a 2-miner network.
  2. **Per-address burst cooldown:** A minimum `2` second cooldown per payout address prevents sub-second difficulty-oscillation bursts from a single cluster.
  3. **Gossip sync preservation:** Valid cross-node blocks arriving via `POST /p2p/mined_block` are recorded in the window for accounting but are never rejected by local rate limits, so nodes remain in sync.
  4. **Observability:** `GET /metrics` exports `vernam_public_mining_unique_miners_window` so operators can alert on miner concentration.
  5. **Local devnet usability:** Non-hardened local devnet nodes (`hardened_mode == false`) do not throttle a solo local miner.
- **Anti-plutocracy validator consensus (`src/tokenomics.rs`, `src/bft.rs`):** Every active validator posts the exact same flat bond (`DEFAULT_REQUIRED_BOND`, `1 seat = 1 vote`). Larger balances cannot purchase extra BFT voting weight. `PopRewardPolicy` splits epoch rewards primarily equally (`70%` equal honest participation) and caps per-validator entropy availability scores (`max_entropy_score_cap`) so a single datacenter cannot capture unbounded reward share. Equivocation triggers `100%` bond burn and permanent ejection.

## 5. Superhuman Social Engineering and Governance Capture

**Threat:** An ASI manipulates maintainers, foundation signers, or node operators into inserting an inflation backdoor, censoring addresses, or accepting a rogue chain fork.

**Defenses in code:**
- **Zero admin keys:** There is no protocol admin key, no privileged minting key, no upgrade multisig, and no discretionary chain-pause key anywhere in the ledger or kernel.
- **Deterministic supply and emission invariants (`src/tokenomics.rs`):** Monetary rules are fixed in code: smooth decay from `50 VRNM` down to perpetual `0.5 VRNM` (`TAIL_EMISSION_PER_EPOCH`), `20%` permanent fee burn (`DEFAULT_FEE_BURN_BPS = 2000`), and exact conservation (`circulating + burned == total_minted`). `TokenomicsEngine::audit_emission_invariants()` verifies exact conservation, cumulative supply bounds, sub-ledger accounting, burn basis points, and the tail emission floor from genesis through `u64::MAX`.
- **Objective fraud-proof safety freeze (`src/safety_finality.rs`, `src/glass_break.rs`):** Consensus halts only on cryptographically verifiable equivocation or invalid state-transition evidence (`UniversalFraudCert`), persisting `SafetyFreezeState::Frozen` to `MANIFEST.current`. Recovery requires deterministic slashing of provable offenders and out-of-band operator agreement on a `RecoveryGenesisHeader`.
- **Reproducible builds and locked kernel digests:** Operators can independently rebuild binaries offline (`./scripts/reproducible-build.sh --verify-determinism`) and verify kernel digests (`./formal/scripts/check_kernel_digests.sh --verify`) and genesis checksums (`genesis/GENESIS_SHA256SUMS.txt`) rather than trusting prebuilt binaries or social channels.

## Physical and External Assumptions Code Cannot Replace

Software and formal proofs bound logic bugs, not physics or human operations. Vernam's security claims strictly depend on the following external requirements that code alone cannot provide:

1. **Physical RNG and QKD hardware:** Information-theoretic confidentiality in production requires audited physical hardware QRNGs and physical ETSI GS QKD 014 key-distribution links. Software PRNGs and simulated BB84 channels (`src/qkd.rs`) do not provide physical information-theoretic secrecy.
2. **Independent human security audits and bug bounties:** Lean 4 proves properties of the specification model in `formal/VernamKernel`, not the Rust compiler (`rustc`), LLVM backend, CPU microcode, or OS kernel. Automated review and fuzzing do not substitute for independent third-party audits by human cryptography and systems engineers, nor a funded public bug bounty.
3. **Diverse, independent validator operators:** BFT safety (`< 1/3` Byzantine) and liveness depend on validators being run by genuinely independent human operators across diverse jurisdictions, hardware, and networks. If an ASI or state actor coerces, bribes, or socially engineers `>= 1/3` of operators (or if operators run cloned cloud images from one provider), protocol safety degrades to Emergency Safety Freeze and out-of-band human recovery.
4. **Physical air-gap and non-rollback discipline:** Stateful hash signatures (`WOTS+`) and one-time pads (`Carter-Wegman` / `OTP`) fail catastrophically on state reuse. Operators must protect physical hardware signers against side-channel and supply-chain tampering, and must never restore VM snapshots or old backups of `nest_ots_wal.bin`, `nest_ots_hwm.bin`, `ots_state.wal`, or `WalPadBook` files.
5. **Sybil identity limits on permissionless mining:** The `POST /mine/submit` per-address 50% cap and 2-second cooldown block naive single-address monopolization and bursty LWMA-1 oscillation, but an ASI with unbounded compute can split hashpower across multiple fresh Bech32m payout addresses. Long-term Sybil resistance in consensus therefore rests on Proof-of-Pad flat bonds, physical QKD/QRNG bilateral receipts, and independent validator admission rather than address-level HTTP rate limits alone.
