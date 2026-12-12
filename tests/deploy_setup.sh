#!/usr/bin/env bash
# Run the installer checks without installing packages or changing systemd.
set -euo pipefail
cd "$(dirname "$0")/.."
unset VRNM_BIND VRNM_REPO_URL VRNM_BRANCH VRNM_DATA_DIR VRNM_SRC_DIR VRNM_USER VRNM_VALIDATOR_KEYS
source deploy/vps-setup.sh
validate_config
[[ "$(probe_url)" == http://127.0.0.1:8080 ]]

check_bind() (
    VRNM_BIND=$1
    VRNM_PORT=${1##*:}
    validate_config
    [[ "$(probe_url)" == "$2" ]]
)
check_bind 'localhost:9000' 'http://localhost:9000'
check_bind '0.0.0.0:9001' 'http://127.0.0.1:9001'
check_bind '192.0.2.1:8081' 'http://192.0.2.1:8081'
check_bind '[::1]:65535' 'http://[::1]:65535'
check_bind '[::]:9002' 'http://[::1]:9002'
for bind in '127.0.0.1:0' 'host:65536' ':80' '::1:80' 'a/b:80' 'a b:80' 'host:80;id' 'localhost'; do
    if ( VRNM_BIND=$bind; VRNM_PORT=${bind##*:}; validate_config ) 2>/dev/null; then
        echo "accepted invalid bind $bind" >&2
        exit 1
    fi
done

# Exercise the installed command with an isolated HOME and a simulated toolchain.
HOME=$(mktemp -d)
trap 'rm -rf "$HOME"' EXIT
rustc() { echo "rustc $version"; }
cargo() { echo "cargo $version"; }
version=1.93.0
if ( ensure_rust ) 2>/dev/null; then
    echo "accepted unsupported Rust version" >&2
    exit 1
fi
version=1.94.0
ensure_rust
