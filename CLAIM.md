# Paper claim and verification ledger

## Load-bearing claim

For every odd integer `d >= 3`, the space `Sym_d(C)` of `d x d` complex symmetric matrices admits an explicit Hilbert--Schmidt orthogonal basis of `d(d+1)/2` unitary matrices, with zero asymptotic cutoff and no appeal to external graph-decomposition existence theorems. Combined with `d = 1` (trivial) and even `d >= 2` (Girard et al., *Commun. Math. Phys.* 394, 2022, Theorem 21), the symmetric Werner--Holevo channel on `M_d(C)` has mixed-unitary rank equal to its Choi rank `d(d+1)/2` in every dimension `d >= 1`.

## Construction partition

1. `d = 1`: scalar basis `{1}`.
2. `d = 3`: explicit closed-form six-matrix basis over `Q(omega, sqrt(2), sqrt(3), sqrt(-5))`.
3. `d in {5, 7, 9, 11, 13}`: chirped circulants certified by zero-float integer root isolation (`S_0 = 2^80`) and exact integer Banach--Krawczyk contraction (`S = 2^50`, `R = 2^20`, radius `r = 2^-30`, full second-order Hessian remainder `S * R * err_lip`), achieving contraction constant `kappa <= 2^-19` and inclusion margin `M >= 514,025` (`2^18.97` at `d = 13`).
4. `d in {15, 19, 21, 23, 27, 35}`: six finite explicit quotient/block schedules tiled from 7 finite integer base tiles.
5. All remaining odd `d >= 15`: four closed-form cyclic two-layer quotient classes modulo 8 (`8q+7` for `q >= 3`, `8q+3` for `q >= 5`, `8t+9` for `t >= 1`, `8t+5` for `t >= 3`; `d = 27` also fits Class 2 at `q = 3` and is kernel-checked among the six finite schedules) built from Walecki paths, two recursive graceful paths `P(q)` and `Q(q)`, two bipartite zigzags, blown-up cycle blocks `C_m[2K_1]`, 7 finite base tiles, and two algebraic cycle-splicing lemmas (`+2` and `+4` parts).

## Figure slate (one claim per figure)

1. `figures/fig1_coverage_roadmap`: partitions all odd `d >= 1` across closed forms, five Krawczyk certificates, six finite schedules, and four infinite quotient classes with zero cutoff. (`fig1_cover` is the compact 1:1 cover-letter version.)
2. `figures/fig2_block_and_splicing`: displays the blown-up cycle block `C_m[2K_1]` (`U^2 = I_{2m}`) and local `+2`-part cycle splicing (Lemma A, before and after).
3. `figures/fig3_krawczyk_margins`: displays exact zero-float proved upper bounds on `kappa` (`<= 2^-19`, annotated by rounded power-of-two bounds) and lower bounds on inclusion margin `M` (`>= 514,025`) for `d in {5, 7, 9, 11, 13}`, read directly from `data/metrics.json`.

## Formalization boundary

`formal/GirardAllOdd.lean` (Lean 4.36.0, 66 theorems, zero imports, axioms strictly within `{propext, Classical.choice, Quot.sound}`) kernel-verifies:
- full inductive specifications `walecki_spec`, `pathP_spec` (`q >= 3`), `pathQ_spec` (`q >= 5`), `zigzag_equal_cross_diffs`, and `zigzag_unequal_cross_diffs`;
- all 7 base tiles (`decide`), universal local tag identities for Lemmas A and B, and all 6 finite schedules (`decide`);
- scalar `[CommRing R]` round-engine, block, `d = 3`, and cyclotomic identities `P_5..P_13`;
- modular index-set decompositions `class1_orbits..class4_orbits` and exhaustive branch classification `all_odd_d_ge_3_covered`.

Cycle gluing, quotient edge-orbit bijections on `K_N`, list-level splicing induction, matrix assembly over `C`, and the small-`d` Krawczyk root-isolation and contraction checks live in the manuscript proofs and zero-float Python verifiers (verified on all 494 odd dimensions `d = 15..1001`, materialized in exact cyclotomic arithmetic for `d in {15, 17, 19, 21}`, and audited with 11 AST controls and 36 negative tamper tests).
