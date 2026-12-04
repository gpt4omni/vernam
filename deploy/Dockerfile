# Vernam (VRNM) - Hardened Multi-Stage Dockerfile (L-29)
# Zero external crate dependencies: builds completely offline from Cargo.toml, src/, and workspace crates.
#
# Production mainnet build (default, excludes devnet/faucet/bench-sim):
#   docker build -f deploy/Dockerfile -t vernam-node:latest .
#
# Reproducible digest-pinned build (recommended for production):
#   docker build -f deploy/Dockerfile \
#     --build-arg RUST_IMAGE=rust:1.94.0-slim-bookworm@sha256:<VERIFIED_DIGEST> \
#     --build-arg RUNTIME_IMAGE=debian:bookworm-20250407-slim@sha256:<VERIFIED_DIGEST> \
#     -t vernam-node:latest .
#
# Optional testnet / local private-bridge multi-node Compose build (L-12):
# Hardened `mainnet,simd` builds block RFC1918 private-IP P2P seeds for SSRF defense;
# local Docker bridge clusters (deploy/docker-compose.multi-node.yml) use `simd,testnet-http,bench-sim`:
#   docker build -f deploy/Dockerfile --build-arg CARGO_FEATURES="simd,testnet-http,bench-sim" -t vernam-node:local-mesh .

# Minimum verified Rust toolchain is 1.94.0 (AVX-512IFMA intrinsics stabilized in 1.89.0;
# safe core::arch::x86_64::{__cpuid, __cpuid_count} in vernam-simd/vernam-rdtsc stabilized in 1.94.0).
# Pinning -slim-bookworm keeps builder glibc aligned with RUNTIME_IMAGE (debian:bookworm).
ARG RUST_IMAGE=rust:1.94.0-slim-bookworm
ARG RUNTIME_IMAGE=debian:bookworm-20250407-slim

# -----------------------------------------------------------------------------
# Stage 1: Offline Rust Release Builder
# -----------------------------------------------------------------------------
FROM ${RUST_IMAGE} AS builder

ARG CARGO_FEATURES="mainnet,simd"

WORKDIR /build

# Copy manifest, root source, and all 9 workspace crates (zero external crates; no network fetch needed)
COPY Cargo.toml Cargo.lock* ./
COPY src ./src
COPY vernam-mem ./vernam-mem
COPY vernam-rdtsc ./vernam-rdtsc
COPY vernam-simd ./vernam-simd
COPY vernam-primitives ./vernam-primitives
COPY vernam-kernel ./vernam-kernel
COPY vernam-persist ./vernam-persist
COPY vernam-mainnet-node ./vernam-mainnet-node
COPY vernam-subnet-kit ./vernam-subnet-kit
COPY vernam-bench ./vernam-bench

# Build hardened release binary offline and normalize name to `vrnm`
RUN cargo build --release --offline --no-default-features --features "${CARGO_FEATURES}" && \
    if [ -f target/release/vernam-rs ]; then \
        cp target/release/vernam-rs /tmp/vrnm; \
    else \
        cp target/release/vrnm /tmp/vrnm; \
    fi && \
    (command -v strip >/dev/null 2>&1 && strip /tmp/vrnm || true)

# -----------------------------------------------------------------------------
# Stage 2: Minimal Hardened Runtime Image
# -----------------------------------------------------------------------------
FROM ${RUNTIME_IMAGE} AS runtime

RUN apt-get update && \
    apt-get install -y --no-install-recommends ca-certificates curl && \
    rm -rf /var/lib/apt/lists/* && \
    groupadd --system --gid 10001 vernam && \
    useradd --system --uid 10001 --gid vernam \
        --home-dir /var/lib/vernam \
        --shell /usr/sbin/nologin \
        --no-create-home vernam && \
    mkdir -p /var/lib/vernam /etc/vernam && \
    chown vernam:vernam /var/lib/vernam && \
    chmod 0700 /var/lib/vernam

COPY --from=builder --chmod=0755 /tmp/vrnm /usr/local/bin/vrnm
RUN ln -s /usr/local/bin/vrnm /usr/local/bin/vernam-rs

ENV VRNM_BIND=0.0.0.0:8080 \
    VRNM_DATA_DIR=/var/lib/vernam \
    HOME=/var/lib/vernam

USER vernam:vernam
WORKDIR /var/lib/vernam

VOLUME ["/var/lib/vernam"]

EXPOSE 8080

HEALTHCHECK --interval=15s --timeout=3s --start-period=5s --retries=3 \
    CMD curl -fsS http://127.0.0.1:8080/health >/dev/null || exit 1

ENTRYPOINT ["/usr/local/bin/vrnm"]
# Hardened mainnet node is the default; mount operator validator keys at /etc/vernam/validators.json.
CMD ["node", "--validator-keys", "/etc/vernam/validators.json", "--bind", "0.0.0.0:8080"]
