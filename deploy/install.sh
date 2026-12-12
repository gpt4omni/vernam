#!/usr/bin/env bash
# Vernam (VRNM) v6.1.0 - User-Space Zero-Dependency Installer (No sudo)
#
# Recommended inspect-first usage:
#   git clone https://github.com/gpt4omni/vernam.git
#   cd vernam
#   less deploy/install.sh
#   bash deploy/install.sh
#
# Installs strictly in user-space to ~/.local/bin/vrnm and NEVER invokes sudo.
# For root VPS systemd provisioning, inspect and run deploy/vps-setup.sh instead.
#
# Optional environment overrides:
#   VRNM_REPO_URL     (default: https://github.com/gpt4omni/vernam.git)
#   VRNM_BRANCH       (default: main)
#   VRNM_SRC_DIR      (default: ~/.local/src/vernam)
#   VRNM_INSTALL_DIR  (default: ~/.local/bin)
#   VRNM_BUILD_DEVNET (default: 0; set to 1 to opt in to devnet/bench features)

set -euo pipefail

VRNM_REPO_URL="${VRNM_REPO_URL:-https://github.com/gpt4omni/vernam.git}"
VRNM_BRANCH="${VRNM_BRANCH:-main}"
VRNM_SRC_DIR="${VRNM_SRC_DIR:-${HOME}/.local/src/vernam}"
VRNM_INSTALL_DIR="${VRNM_INSTALL_DIR:-${HOME}/.local/bin}"
VRNM_BUILD_DEVNET="${VRNM_BUILD_DEVNET:-0}"
VRNM_TESTNET_SEED="${VRNM_TESTNET_SEED:-127.0.0.1:8080}"
VRNM_TESTNET_URL="http://${VRNM_TESTNET_SEED}"

log()  { printf '\033[1;32m[vernam]\033[0m %s\n' "$*"; }
warn() { printf '\033[1;33m[vernam]\033[0m %s\n' "$*" >&2; }
err()  { printf '\033[1;31m[vernam]\033[0m %s\n' "$*" >&2; exit 1; }

validate_git_config() {
    # L-03: Enforce https:// allowlist and reject leading '-' or traversal tokens.
    if [[ ! "${VRNM_REPO_URL}" =~ ^https://[A-Za-z0-9._:/-]+$ ]] || [[ "${VRNM_REPO_URL}" == *".."* ]]; then
        err "Invalid VRNM_REPO_URL='${VRNM_REPO_URL}': must be an https:// URL without '..' or metacharacters."
    fi
    if [[ ! "${VRNM_BRANCH}" =~ ^[A-Za-z0-9._/-]+$ ]] || [[ "${VRNM_BRANCH}" == -* ]] || [[ "${VRNM_BRANCH}" == *".."* ]]; then
        err "Invalid VRNM_BRANCH='${VRNM_BRANCH}': must match ^[A-Za-z0-9._/-]+$ and not start with '-' or contain '..'."
    fi
}

check_non_root() {
    if [[ "${EUID}" -eq 0 ]]; then
        err "Refusing to run deploy/install.sh as root. This script installs strictly in user-space (~/.local/bin/vrnm) without root privileges. For VPS systemd provisioning, inspect and run deploy/vps-setup.sh."
    fi
}

check_rust() {
    if [[ -f "${HOME}/.cargo/env" ]]; then
        # shellcheck disable=SC1091
        source "${HOME}/.cargo/env"
    fi

    if ! command -v cargo >/dev/null 2>&1 || ! command -v rustc >/dev/null 2>&1; then
        warn "Rust / Cargo toolchain not found in PATH."
        cat >&2 <<'EOF'

Vernam (edition 2024) requires Rust >= 1.94.
Install Rust via your OS package manager or the official installer at https://rustup.rs,
then ensure cargo is on your PATH and re-run:

  bash deploy/install.sh
EOF
        exit 1
    fi

    local rustc_ver major_ver minor_ver
    rustc_ver="$(rustc --version | awk '{print $2}')"
    major_ver="$(printf '%s' "${rustc_ver}" | cut -d. -f1)"
    minor_ver="$(printf '%s' "${rustc_ver}" | cut -d. -f2)"

    if [[ "${major_ver}" =~ ^[0-9]+$ ]] && [[ "${minor_ver}" =~ ^[0-9]+$ ]]; then
        if (( major_ver < 1 || (major_ver == 1 && minor_ver < 94) )); then
            err "Rust ${rustc_ver} detected, but Vernam (edition 2024) requires Rust >= 1.94. Run: rustup update stable"
        fi
    fi

    log "Toolchain verified: $(rustc --version) | $(cargo --version)"
}

resolve_source() {
    # 1. Reuse current working directory if already inside a Vernam checkout.
    if [[ -f "${PWD}/Cargo.toml" ]] && grep -q 'name = "vernam-rs"' "${PWD}/Cargo.toml" 2>/dev/null; then
        BUILD_DIR="${PWD}"
        log "Using local Vernam repository at ${BUILD_DIR}"
        return
    fi

    # 2. Reuse parent directory when invoked directly from deploy/install.sh.
    if [[ -n "${BASH_SOURCE[0]:-}" ]] && [[ -f "${BASH_SOURCE[0]}" ]]; then
        local script_dir parent_dir
        script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
        parent_dir="$(cd "${script_dir}/.." && pwd)"
        if [[ -f "${parent_dir}/Cargo.toml" ]] && grep -q 'name = "vernam-rs"' "${parent_dir}/Cargo.toml" 2>/dev/null; then
            BUILD_DIR="${parent_dir}"
            log "Using local Vernam repository at ${BUILD_DIR}"
            return
        fi
    fi

    # 3. Clone or update from GitHub into user-space VRNM_SRC_DIR.
    if ! command -v git >/dev/null 2>&1; then
        err "'git' is required to clone ${VRNM_REPO_URL}. Please install git and retry."
    fi

    validate_git_config

    if [[ -d "${VRNM_SRC_DIR}/.git" ]]; then
        log "Updating existing checkout in ${VRNM_SRC_DIR}..."
        git -C "${VRNM_SRC_DIR}" fetch --depth 1 -- origin "${VRNM_BRANCH}"
        git -C "${VRNM_SRC_DIR}" checkout -B "${VRNM_BRANCH}" "origin/${VRNM_BRANCH}" --
    else
        log "Cloning ${VRNM_REPO_URL} (branch: ${VRNM_BRANCH}) into ${VRNM_SRC_DIR}..."
        mkdir -p "$(dirname "${VRNM_SRC_DIR}")"
        git clone --depth 1 --branch "${VRNM_BRANCH}" -- "${VRNM_REPO_URL}" "${VRNM_SRC_DIR}"
    fi

    if [[ -f "${VRNM_SRC_DIR}/Cargo.toml" ]]; then
        BUILD_DIR="${VRNM_SRC_DIR}"
    elif [[ -f "${VRNM_SRC_DIR}/vernam-rs/Cargo.toml" ]]; then
        BUILD_DIR="${VRNM_SRC_DIR}/vernam-rs"
    else
        err "Could not find Cargo.toml inside ${VRNM_SRC_DIR}"
    fi
}

build_and_install() {
    # L-02: Default to the hardened mainnet+simd feature profile; allow explicit opt-in for devnet.
    local cargo_feature_args=(--no-default-features --features mainnet,simd)
    if [[ "${VRNM_BUILD_DEVNET}" == "1" ]]; then
        warn "VRNM_BUILD_DEVNET=1 set: building devnet/bench default feature profile."
        cargo_feature_args=()
    fi

    log "Building zero-dependency release binary (cargo build --release --offline ${cargo_feature_args[*]:-default})..."
    (
        cd "${BUILD_DIR}"
        if ! cargo build --release --offline ${cargo_feature_args[@]+"${cargo_feature_args[@]}"}; then
            warn "Offline build fallback: retrying with cargo build --release ${cargo_feature_args[*]:-default} (0 external crates)..."
            cargo build --release ${cargo_feature_args[@]+"${cargo_feature_args[@]}"}
        fi
    )

    local built_bin=""
    if [[ -x "${BUILD_DIR}/target/release/vernam-rs" ]]; then
        built_bin="${BUILD_DIR}/target/release/vernam-rs"
    elif [[ -x "${BUILD_DIR}/target/release/vrnm" ]]; then
        built_bin="${BUILD_DIR}/target/release/vrnm"
    else
        err "Release binary not found in ${BUILD_DIR}/target/release/"
    fi

    mkdir -p "${VRNM_INSTALL_DIR}"
    cp -f "${built_bin}" "${VRNM_INSTALL_DIR}/vrnm"
    chmod 0755 "${VRNM_INSTALL_DIR}/vrnm"
    log "Installed user-space binary -> ${VRNM_INSTALL_DIR}/vrnm"
}

print_quickstart() {
    local path_note=""
    case ":${PATH}:" in
        *":${VRNM_INSTALL_DIR}:"*) ;;
        *)
            path_note="
NOTE: ${VRNM_INSTALL_DIR} is not currently in your PATH. Add it with:
  export PATH=\"${VRNM_INSTALL_DIR}:\$PATH\"
"
            ;;
    esac

    cat <<EOF
${path_note}
========================================================================
  Vernam (VRNM) v3.0.0 installed in user-space!
  MIT License | Experimental Research Software | Zero External Crates
  Default Local Node    : ${VRNM_TESTNET_URL}/
========================================================================

Quick-Start Commands:

  1. Run the live 5-pillar v3.0 security self-audit:
     vrnm security-check

  2. Generate an air-gapped offline vrnm1... OTS wallet (zero network required!):
     vrnm wallet keygen --name alice
     vrnm wallet prepare-tx --from alice --to <vrnm1...> --amount 100000 --out unsigned.json
     vrnm wallet sign-offline --name alice --in unsigned.json --out signed.json
     vrnm wallet verify-tx --in signed.json

  3. Start an independent P2P validator node & replaceable Stateless RPC Gateway:
     vrnm node --id 0 --bind 127.0.0.1:8080 --advertise 127.0.0.1:8080
     vrnm gateway --bind 127.0.0.1:8081 --upstream 127.0.0.1:8080 --committee 4

  4. Run an interactive Proof-of-Pad miner (POST /pop/commit -> POST /pop/submit):
     vrnm miner --cores 1 --node "${VRNM_TESTNET_URL}"

  5. Explore local standalone testnet, Confidential Circuits VM & benchmarks:
     vrnm testnet --bind 127.0.0.1:8080
     vrnm circuits-demo
     vrnm v1-demo
     vrnm bench
     vrnm help
EOF
}

main() {
    check_non_root
    check_rust
    resolve_source
    build_and_install
    print_quickstart
}

main "$@"
