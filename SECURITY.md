# Security Policy

## Architecture and Verification Scope

Vernam (`VRNM`) isolates consensus-critical state transitions inside a 6-crate Cargo-sealed microkernel ("The Vernam Nest"):

- `vernam-mem`: volatile zeroization primitives (0 dependencies).
- `vernam-rdtsc`: hardware cycle counter and RDSEED helpers (0 dependencies).
- `vernam-simd`: AVX-512IFMA field arithmetic kernels.
- `vernam-primitives`: `#![no_std]`, `#![forbid(unsafe_code)]` field arithmetic over `F_{2^127-1}`, Carter-Wegman MACs, SPDZ checks, supply bounds, and turnstiles.
- `vernam-kernel`: `#![no_std]`, `#![forbid(unsafe_code)]` state transition, commit gate, shard ledger, and turnstile registry.
- `vernam-persist`: `#![forbid(unsafe_code)]` atomic manifest persistence (`DurableKernel`) and monotonic burn-before-sign OTS WAL (`OtsWalStore`). Only `vernam-persist` may depend on `vernam-kernel`.

Repository-wide properties enforced by automated gates (`tests/nest_architecture_gate.rs` and `formal/`):

- `0` external crates across all `9` workspace crates (`cargo build --workspace --release --offline --locked`).
- `111/111` audited public Lean 4 theorems in `formal/VernamKernel` (`lake build --wfail` and `./formal/scripts/verify_axioms.sh`: `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
- `41/41` locked SHA-256 kernel and formal specification digests (`./formal/scripts/check_kernel_digests.sh --verify`).
- `10,014` executable conformance vectors linking the Lean 4 specification model to the Rust microkernel (`tests/lean_conformance.rs`).
- Multi-core continuous mutation fuzzer (`vernam-bench fuzz`) covering wire transport, consensus/fraud codecs, OTS/capability certs, `.vca` bytecode, `VSW2`/`VSW3` decoders, JSON/HTTP wire parsers, `FinalityGuard`/`LightClient`, and `DurableKernel`/`OtsWalStore` disk-fault recovery.

## Honest Status of External-Only Requirements

Do not use this software to secure real financial value until the external gates below are completed:

1. **Independent third-party human security audit: NOT COMPLETED.** Internal automated and AI-assisted review loops have caught and fixed bugs, but they are not a substitute for an independent human audit by cryptography and systems engineers.
2. **Public bug bounty program: NOT LAUNCHED.** No funded public bounty program is active yet.
3. **Physical QKD HSM and distributed Beaver preprocessing: NOT DEPLOYED.** The BB84 QKD channel (`src/qkd.rs`) and offline Beaver triple dealing (`src/distributed_mpc.rs`) are currently simulated in software. Information-theoretic confidentiality in production requires physical ETSI GS QKD 014 hardware HSM endpoints and trustless distributed offline Beaver triple generation.
4. **Formal proof boundary:** Lean 4 verifies the specification model in `formal/VernamKernel`, cross-checked against Rust via executable conformance vectors. There is no machine-checked Rust MIR refinement proof.

## Responsible Disclosure

If you find a vulnerability in the microkernel, consensus, cryptography, persistence, networking, or wallet tooling:

1. Do not open a public GitHub issue or test exploits against live public peers.
2. Report privately through GitHub Security Advisories on the repository, or contact the maintainer directly using an encrypted channel listed in the repository profile.
3. Include the commit hash, affected crate or file, minimal steps or test case to reproduce, and expected vs. observed behavior.

We aim to acknowledge private reports within 48 hours and coordinate a fix and regression test before public disclosure.
