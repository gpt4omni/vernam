#!/usr/bin/env bash
set -euo pipefail

# Deterministic Reproducible Build Script for Vernam (VRNM) mainnet binary.
#
# Usage:
#   ./scripts/reproducible-build.sh
#   ./scripts/reproducible-build.sh --verify-determinism
#   ./scripts/reproducible-build.sh --minimal [--verify-determinism]

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

VERIFY_DETERMINISM=0
MINIMAL_NODE=0
for arg in "$@"; do
    case "$arg" in
        --verify-determinism)
            VERIFY_DETERMINISM=1
            ;;
        --minimal)
            MINIMAL_NODE=1
            ;;
        -h|--help)
            echo "Usage: $0 [--minimal] [--verify-determinism]"
            echo "  Default: builds vernam-rs with deterministic flags (--offline --locked --no-default-features --features mainnet,simd)."
            echo "  --minimal             Build ultra-minimal vernam-mainnet-node binary (vernam-node) instead of vernam-rs."
            echo "  --verify-determinism  Build twice into two isolated target dirs and assert identical SHA-256."
            exit 0
            ;;
        *)
            echo "error: unknown argument '$arg'" >&2
            exit 2
            ;;
    esac
done

if [[ "$MINIMAL_NODE" -eq 1 ]]; then
    BIN_NAME="vernam-node"
else
    BIN_NAME="vernam-rs"
fi

build_into() {
    local target_dir="$1"
    if [[ "$MINIMAL_NODE" -eq 1 ]]; then
        CARGO_INCREMENTAL=0 \
        SOURCE_DATE_EPOCH=1700000000 \
        TZ=UTC \
        LC_ALL=C \
        RUSTFLAGS="--remap-path-prefix=$PWD=/vernam-src --remap-path-prefix=$HOME=/home/builder --remap-path-prefix=$target_dir=/vernam-target -C lto=yes -C codegen-units=1" \
        cargo build \
            --release \
            --offline \
            --locked \
            -p vernam-mainnet-node \
            --bin vernam-node \
            --target-dir "$target_dir"
    else
        CARGO_INCREMENTAL=0 \
        SOURCE_DATE_EPOCH=1700000000 \
        TZ=UTC \
        LC_ALL=C \
        RUSTFLAGS="--remap-path-prefix=$PWD=/vernam-src --remap-path-prefix=$HOME=/home/builder --remap-path-prefix=$target_dir=/vernam-target -C lto=yes -C codegen-units=1" \
        cargo build \
            --release \
            --offline \
            --locked \
            --no-default-features \
            --features mainnet,simd \
            --target-dir "$target_dir"
    fi
}

if [[ "$VERIFY_DETERMINISM" -eq 1 ]]; then
    TMP_A="$(mktemp -d "${TMPDIR:-/tmp}/vernam-repro-a.XXXXXX")"
    TMP_B="$(mktemp -d "${TMPDIR:-/tmp}/vernam-repro-b.XXXXXX")"
    cleanup() {
        rm -rf "$TMP_A" "$TMP_B"
    }
    trap cleanup EXIT

    echo "[repro] Build A -> $TMP_A"
    build_into "$TMP_A"
    echo "[repro] Build B -> $TMP_B"
    build_into "$TMP_B"

    BIN_A="$TMP_A/release/$BIN_NAME"
    BIN_B="$TMP_B/release/$BIN_NAME"
    if [[ ! -f "$BIN_A" || ! -f "$BIN_B" ]]; then
        echo "error: expected release binary $BIN_NAME not found in target dirs" >&2
        exit 1
    fi

    HASH_A="$(sha256sum "$BIN_A" | awk '{print $1}')"
    HASH_B="$(sha256sum "$BIN_B" | awk '{print $1}')"
    echo "[repro] SHA-256 (Build A): $HASH_A"
    echo "[repro] SHA-256 (Build B): $HASH_B"

    if [[ "$HASH_A" != "$HASH_B" ]] || ! cmp -s "$BIN_A" "$BIN_B"; then
        echo "FAIL: non-deterministic build detected (Build A != Build B)" >&2
        exit 1
    fi

    echo "PASS: byte-for-byte reproducible build verified (SHA-256: $HASH_A)"
else
    TARGET_DIR="${CARGO_TARGET_DIR:-$REPO_ROOT/target}"
    build_into "$TARGET_DIR"
    BIN="$TARGET_DIR/release/$BIN_NAME"
    sha256sum "$BIN"
fi
