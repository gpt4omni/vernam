#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FORMAL_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
cd "${FORMAL_DIR}"

echo "[axiom-audit] Running lake env lean VernamKernel/AxiomAudit.lean ..."
OUTPUT="$(lake env lean VernamKernel/AxiomAudit.lean 2>&1)"
echo "${OUTPUT}"

python3 - "${OUTPUT}" "${FORMAL_DIR}" <<'PY'
import glob
import os
import re
import sys

output = sys.argv[1]
formal_dir = sys.argv[2]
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

audited_names = set()
audited = 0
bad = []

for ln in records:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
    if m_none:
        audited += 1
        audited_names.add(m_none.group(1))
        continue
    m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
    if m_dep:
        audited += 1
        thm = m_dep.group(1)
        audited_names.add(thm)
        axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
        for ax in axs:
            if ax in forbidden or ax not in allowed:
                bad.append((thm, ax))
        continue
    bad.append(("UNEXPECTED_LINE", ln))

# SLICE-A-07: Enforce 100% completeness against every public (non-private) theorem in VernamKernel/*.lean.
declared_public = set()
for path in sorted(glob.glob(os.path.join(formal_dir, "VernamKernel", "*.lean"))):
    base = os.path.basename(path)
    if base in ("AxiomAudit.lean", "Conformance.lean"):
        continue
    ns = ""
    with open(path, "r", encoding="utf-8") as fh:
        for line in fh:
            m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
            if m_ns:
                ns = m_ns.group(1)
            m_thm = re.match(
                r"^(?!\s*private\b)\s*(?:@\[[^\]]+\]\s*)*theorem\s+([A-Za-z0-9_']+)",
                line,
            )
            if m_thm:
                full = f"{ns}.{m_thm.group(1)}" if ns else m_thm.group(1)
                declared_public.add(full)

missing_from_audit = sorted(declared_public - audited_names)
if missing_from_audit:
    print("FAIL: public theorems omitted from AxiomAudit.lean:", file=sys.stderr)
    for thm in missing_from_audit:
        print(f"  {thm}", file=sys.stderr)
    sys.exit(1)

if audited < 100:
    print(f"FAIL: expected >= 100 audited theorems, found {audited}", file=sys.stderr)
    sys.exit(1)

if bad:
    print("FAIL: forbidden or unexpected axioms detected:", file=sys.stderr)
    for item in bad:
        print(f"  {item}", file=sys.stderr)
    sys.exit(1)

print(
    f"PASS: {audited}/{len(declared_public)} public theorems audited (100% coverage); "
    "0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler, 0 custom axioms."
)
PY
