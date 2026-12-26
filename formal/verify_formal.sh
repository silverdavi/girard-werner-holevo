#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1

lean -j 1 -M 4096 --version | grep -F 'version 4.36.0,'
lean -j 1 -M 4096 -o GirardAllOdd.olean GirardAllOdd.lean > lean.log 2>&1 || { cat lean.log; exit 1; }
if [ -s lean.log ]; then
  echo "ERROR: non-empty Lean compiler output (warnings/errors):" >&2
  cat lean.log >&2
  exit 1
fi
LEAN_PATH=. lean -j 1 -M 4096 CheckAxioms.lean > axioms.log 2>&1 || { cat axioms.log; exit 1; }
python3 -B ../analysis/audit.py axioms axioms.log
echo "Formal verification OK (Lean 4.36.0, 0 errors, 0 warnings, standard axioms only)."
