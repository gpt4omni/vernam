#!/usr/bin/env bash
set -euo pipefail

# Deterministic SHA-256 digest generator and verifier for the Vernam Nest
# kernel crates and Lean 4 formal specification.
#
# Usage:
#   formal/scripts/check_kernel_digests.sh --update [--file <PATH>]
#   formal/scripts/check_kernel_digests.sh --verify [--file <PATH>]

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FORMAL_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${FORMAL_DIR}/.." && pwd)"
DIGEST_FILE="${FORMAL_DIR}/KERNEL_DIGESTS.sha256"
MODE=""

usage() {
  cat <<'EOF' >&2
Usage:
  check_kernel_digests.sh --update [--file <PATH>]
  check_kernel_digests.sh --verify [--file <PATH>]
EOF
  exit 2
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --update)
      [[ -z "${MODE}" ]] || usage
      MODE="update"
      shift
      ;;
    --verify)
      [[ -z "${MODE}" ]] || usage
      MODE="verify"
      shift
      ;;
    --file)
      [[ $# -ge 2 ]] || usage
      DIGEST_FILE="$2"
      shift 2
      ;;
    -h|--help)
      usage
      ;;
    *)
      echo "Unknown argument: $1" >&2
      usage
      ;;
  esac
done

[[ -n "${MODE}" ]] || usage

cd "${REPO_ROOT}"

collect_targets() {
  local files=()
  shopt -s nullglob
  files+=(
    vernam-mem/src/*.rs
    vernam-rdtsc/src/*.rs
    vernam-simd/src/*.rs
    vernam-primitives/src/*.rs
    vernam-kernel/src/*.rs
    vernam-persist/src/*.rs
    formal/VernamKernel/*.lean
    formal/spec_constants.json
  )
  shopt -u nullglob

  if [[ ${#files[@]} -eq 0 ]]; then
    echo "FAIL: no kernel or formal files matched target globs" >&2
    exit 1
  fi

  printf '%s\n' "${files[@]}" | LC_ALL=C sort -u
}

if [[ "${MODE}" == "update" ]]; then
  TMP_FILE="$(mktemp)"
  trap 'rm -f "${TMP_FILE}"' EXIT
  mapfile -t TARGETS < <(collect_targets)
  sha256sum "${TARGETS[@]}" > "${TMP_FILE}"
  mkdir -p "$(dirname "${DIGEST_FILE}")"
  mv "${TMP_FILE}" "${DIGEST_FILE}"
  trap - EXIT
  echo "[kernel-digests] Updated ${DIGEST_FILE} (${#TARGETS[@]} files)."
  exit 0
fi

if [[ ! -f "${DIGEST_FILE}" ]]; then
  echo "FAIL: digest manifest not found: ${DIGEST_FILE}" >&2
  echo "Run: formal/scripts/check_kernel_digests.sh --update" >&2
  exit 1
fi

TMP_EXPECTED="$(mktemp)"
TMP_ACTUAL="$(mktemp)"
trap 'rm -f "${TMP_EXPECTED}" "${TMP_ACTUAL}"' EXIT

collect_targets > "${TMP_ACTUAL}"
awk '{print $2}' "${DIGEST_FILE}" | LC_ALL=C sort -u > "${TMP_EXPECTED}"

if ! diff -u "${TMP_EXPECTED}" "${TMP_ACTUAL}" >&2; then
  echo "FAIL: tracked kernel/formal file set changed; run --update to refresh ${DIGEST_FILE}" >&2
  exit 1
fi

sha256sum -c --quiet "${DIGEST_FILE}"
COUNT="$(wc -l < "${DIGEST_FILE}" | tr -d ' ')"
echo "[kernel-digests] PASS: verified ${COUNT} kernel/formal SHA-256 digests against ${DIGEST_FILE}."
