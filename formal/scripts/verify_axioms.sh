#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FORMAL_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
cd "${FORMAL_DIR}"

echo "[axiom-audit] Running lake env lean VernamKernel/AxiomAudit.lean ..."
OUTPUT="$(lake env lean VernamKernel/AxiomAudit.lean 2>&1)"
echo "${OUTPUT}"

python3 - "${OUTPUT}" <<'PY'
import re
import sys

output = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
forbidden = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

# Unwrap Lean pretty-printed multiline axiom lists
records = []
for raw in output.splitlines():
    ln = raw.strip()
    if not ln:
        continue
    if ln.startswith("'"):
        records.append(ln)
    elif records:
        records[-1] = records[-1] + " " + ln
    else:
        records.append(ln)

audited = 0
bad = []

for ln in records:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
    if m_none:
        audited += 1
        continue
    m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
    if m_dep:
        audited += 1
        thm = m_dep.group(1)
        axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
        for ax in axs:
            if ax in forbidden or ax not in allowed:
                bad.append((thm, ax))
        continue
    bad.append(("UNEXPECTED_LINE", ln))

if audited < 50:
    print(f"FAIL: expected >= 50 audited theorems, found {audited}", file=sys.stderr)
    sys.exit(1)

if bad:
    print("FAIL: forbidden or unexpected axioms detected:", file=sys.stderr)
    for item in bad:
        print(f"  {item}", file=sys.stderr)
    sys.exit(1)

print(f"PASS: {audited} theorems audited; 0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler, 0 custom axioms.")
PY
