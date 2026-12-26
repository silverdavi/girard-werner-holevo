# Explicit orthogonal unitary bases of symmetric matrices in every dimension

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25665803.svg)](https://doi.org/10.5281/zenodo.25665803)

Companion code, exact integer certificates, standalone Lean 4.36.0 formalization, and manuscript source for **"Explicit orthogonal unitary bases of symmetric matrices and the mixed-unitary rank of Werner--Holevo channels in every dimension"** by David H. Silver.

- GitHub repository: https://github.com/silverdavi/girard-werner-holevo
- Zenodo archive (concept DOI): https://doi.org/10.5281/zenodo.25665803

## Theorem

For every integer `d >= 1`, the space `Sym_d(C)` of `d x d` complex symmetric matrices has a Hilbert--Schmidt orthogonal basis of `d(d+1)/2` unitary matrices, so the symmetric Werner--Holevo channel `X -> (Tr(X) I_d + X^T) / (d + 1)` has mixed-unitary rank equal to its Choi rank `d(d+1)/2`.

- Even dimensions `d >= 2` were settled by Girard, Leung, Levick, Li, Paulsen, Poon, and Watrous (*Commun. Math. Phys.* 394, 2022, Theorem 21); `d = 1` is trivial.
- Every odd dimension `d >= 3` is proved explicitly here with zero asymptotic cutoff and no appeal to external graph-decomposition existence theorems (such as Glock, Joos, Kim, Kuhn, and Osthus, *JEMS* 2021).

## One-command reproduction

```bash
./run_all.sh
```

The core verification suite uses only the Python 3.12+ standard library (zero floats, zero NumPy/SciPy) and standalone Lean 4.36.0 (zero Mathlib imports). Optional figure regeneration uses `matplotlib` (pinned in `requirements.txt`), and optional PDF compilation uses `latexmk` + `pdflatex`.

Running `./run_all.sh` executes:
1. `analysis/audit.py`: AST scan of all 5 verification scripts (rejecting floats, complex literals, true division, negative/dynamic exponents including `**=`, and non-stdlib imports; validated against 11 negative AST controls), strict integer JSON parsing, Lean banned-token scan, and verbatim Lean-vs-JSON cross-check of all 18 blocks across all 7 base tiles.
2. `analysis/verify_blocks_and_tiles.py`: exact algebraic check of blocks `B_3, B_4, B_5, C_3[2K_1]..C_20[2K_1]` over `Z[sqrt(2), sqrt(-3), sqrt(-7), i]`, all 7 base tiles, splicing Lemmas A (`+2`) and B (`+4`), and tile concatenation.
3. `analysis/verify_small_d.py`: exact closed-form verification of `d = 3` over `Z[omega, sqrt(2), sqrt(3), sqrt(-5)]` and zero-float minimal-polynomial root isolation (`S_0 = 2^80`) plus exact integer Banach--Krawczyk contraction (`S = 2^50`, `R = 2^20`, radius `r = 2^-30`, including the full second-order Hessian remainder `S * R * err_lip`) for `d in {5, 7, 9, 11, 13}`.
4. `analysis/verify_schedules.py`: full `d`-vertex edge/loop partition and `(a, b)` phase-label verification for all 494 consecutive odd dimensions `d = 15..1001`, plus complete exact cyclotomic matrix materialization modulo `Phi_d(X)` for `d in {15, 17, 19, 21}` (one representative of every odd residue class modulo 8).
5. `analysis/tamper.py`: 36 fail-closed negative tamper tests across tiles, blocks (`B_3, B_5, C_5`), `d = 3`, chirped certificates, radius inflation (`r = 2^-5` at `d = 5`), and vertex schedules.
6. `formal/verify_formal.sh`: standalone Lean 4.36.0 compilation of `formal/GirardAllOdd.lean` (`lean -j 1 -M 4096`, zero errors, zero warnings) and full 66-theorem axiom check via `formal/CheckAxioms.lean`.
7. `analysis/export_metrics_and_tex.py`, `analysis/plot_figures.py`, and `analysis/audit_manuscript.py`: regenerates `data/metrics.json`, `paper_source/numbers.tex`, `paper_source/tables/*.tex`, `figures/*.pdf/.png`, and checks manuscript source and compiled PDFs.

## Certified small-dimension Krawczyk bounds (`d = 5, 7, 9, 11, 13`)

Every value below is computed in exact integer arithmetic by `analysis/verify_small_d.py` (with full Hessian remainder `S * R * err_lip` at `S_0 = 2^80`, `S = 2^50`, `R = 2^20`) and recorded in `data/metrics.json`.

| Dimension `d` | Real vars `N` | `deg P_d` | Residual bound `eta` | Contraction bound `kappa` | Floor `1/kappa` | Inclusion margin `M` | `log_2 M` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 12 | 2 | `<= 2^-51` | `<= 2^-23` | 15,274,044 | 1,952,399 | 20.90 |
| 7 | 24 | 3 | `<= 2^-51` | `<= 2^-22` | 7,357,495 | 1,841,295 | 20.81 |
| 9 | 40 | 3 | `<= 2^-51` | `<= 2^-19` | 988,461 | 678,407 | 19.37 |
| 11 | 60 | 5 | `<= 2^-51` | `<= 2^-21` | 2,490,887 | 1,160,494 | 20.15 |
| 13 | 84 | 6 | `<= 2^-51` | `<= 2^-19` | 678,613 | 514,025 | 18.97 |

Every certificate clears the verifier's 100x threshold (`kappa < 1/100`, `M > 100`) by a factor of at least `5,140`.

## Verification boundary

| Component | Lean 4.36.0 (`formal/GirardAllOdd.lean`, 66 theorems) | Zero-float Python verifier | Paper proof |
|---|---|---|---|
| Werner--Holevo equivalence | Not formalized | Checked via OUB assembly | Girard et al. (2022, Theorem 19) |
| Round engine & blocks `B_3, B_4, B_5, C_m[2K_1]` | Scalar `[CommRing R]` identities (`diagonal_congruence`, `block_B3..block_Cm_identities`) | Exact matrix verification over `Z[sqrt(2), sqrt(-3), sqrt(-7), i]` through `C_20` | General `m >= 3` block-matrix proof |
| 7 base tiles & splicing Lemmas A, B | All 7 tiles (`decide`) + universal local tag lemmas (`splice_plus2/4_delta1/2`) | All 7 tiles + spliced growth and concatenation | Inductive tile preservation |
| Graceful paths `W, P(q), Q(q)` & zigzags | Full inductive proofs (`walecki_spec`, `pathP_spec`, `pathQ_spec`, `zigzag_*`) | Concrete generation for `d = 15..1001` | Inductive construction |
| 4 infinite classes & 6 finite schedules | Modular index-set decompositions (`class1_orbits..class4_orbits`), 6 finite schedules (`decide`), `all_odd_d_ge_3_covered` | Full `d`-vertex partition and labels for all 494 odd `d in [15, 1001]`; full cyclotomic matrices for `d in {15, 17, 19, 21}` | Cycle gluing, `Z_m`-orbit bijection on `K_N`, and blow-up to `K_d` |
| Dimension `d = 3` | Algebraic identities (`d3_unitarity_and_orthogonality`) | All 6 matrices & 21 inner products over `Z[omega, sqrt(2), sqrt(3), sqrt(-5)]` | Explicit 6-matrix basis |
| Dimensions `d in {5, 7, 9, 11, 13}` | Coordinate bijection & cyclotomic identities `P_5..P_13` | Root isolation & exact integer Krawczyk contraction (`kappa <= 2^-19`, `M >= 514,025`) | Intermediate Value & Banach Fixed-Point theorems over `R` |

`formal/GirardAllOdd.lean` uses zero external imports (no Mathlib) and only subsets of `{propext, Classical.choice, Quot.sound}` (2 of 66 theorems depend on zero axioms).

## Repository layout

- `analysis/`: zero-float verification scripts, AST/tamper/manuscript audits, table/macro exporter, and plotting scripts.
- `data/`: immutable exact integer certificates (`base_tiles.json`, `chirped_certs.json`) and generated `metrics.json`.
- `formal/`: standalone Lean 4.36.0 proof (`GirardAllOdd.lean`), axiom checker (`CheckAxioms.lean`), `lean-toolchain`, and `verify_formal.sh`.
- `figures/`: generated vector PDFs, 300-dpi PNGs, and `FIGURE_GUIDE.md`.
- `paper_source/`: modular LaTeX manuscript (`main.tex`, `main_anon.tex`, `cover_letter.tex`, `sections/`, `tables/`, `references.bib`) and compiled PDFs.

## Citation and AI assistance disclosure

Cite using `CITATION.cff` or the following BibTeX entry:

```bibtex
@misc{Silver2026GirardAllOdd,
  author  = {Silver, David H.},
  title   = {Explicit orthogonal unitary bases of symmetric matrices and the mixed-unitary rank of {W}erner--{H}olevo channels in every dimension},
  year    = {2026},
  version = {1.0.0},
  doi     = {10.5281/zenodo.25665803},
  url     = {https://github.com/silverdavi/girard-werner-holevo},
  license = {MIT}
}
```

Exploratory search for the integer seeds in `data/base_tiles.json` and `data/chirped_certs.json`, verification code drafting, and Lean tactic assistance used large language models alongside standard numerical libraries. All claims are established independently by the paper proofs, the Lean 4.36.0 kernel, and the zero-float standard-library Python verifiers.

## License

MIT License. Copyright (c) 2026 David H. Silver. See [LICENSE](LICENSE).
