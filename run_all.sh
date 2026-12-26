#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1

echo "==> [1/7] Static AST, JSON, and Lean cross-check audit"
python3 -B analysis/audit.py

echo "==> [2/7] Exact block, base-tile, and cycle-splicing verification"
python3 -B analysis/verify_blocks_and_tiles.py

echo "==> [3/7] Small odd dimensions (d = 3 exact; d = 5, 7, 9, 11, 13 zero-float Krawczyk)"
python3 -B analysis/verify_small_d.py

echo "==> [4/7] Explicit schedules (d = 15..1001) and cyclotomic matrices (d = 15, 17, 19, 21)"
python3 -B analysis/verify_schedules.py

echo "==> [5/7] Negative tamper test suite (36 corruptions including radius inflation)"
python3 -B analysis/tamper.py

echo "==> [6/7] Standalone Lean 4.36.0 kernel proof and axiom audit (66 theorems)"
bash formal/verify_formal.sh

echo "==> [7/7] Export metrics, LaTeX macros/tables, figures, and manuscript audit"
python3 -B analysis/export_metrics_and_tex.py

if python3 -c "import matplotlib" >/dev/null 2>&1; then
  python3 -B analysis/plot_figures.py
else
  echo "Note: matplotlib not installed in current Python environment; keeping existing figures/."
fi

python3 -B analysis/audit_manuscript.py

if command -v latexmk >/dev/null 2>&1; then
  (
    cd paper_source
    latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex >/dev/null
    latexmk -pdf -interaction=nonstopmode -halt-on-error main_anon.tex >/dev/null
    latexmk -pdf -interaction=nonstopmode -halt-on-error cover_letter.tex >/dev/null
  )
  python3 -B analysis/audit_manuscript.py --check-pdf
else
  echo "Note: latexmk not installed in current environment; skipping LaTeX rebuild."
fi

echo "All verification checks passed."
