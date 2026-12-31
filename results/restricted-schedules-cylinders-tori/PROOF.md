# Proof Map — *Restricted Pebbling Schedules on Cylinders, Odd Tori, and Sparse Products*

This guide maps every theorem, proposition, lemma, and corollary in [main.tex](main.tex) ([main.pdf](main.pdf)) to its Lean 4.37.1 + Mathlib v4.37.1 declaration, written proof, or standalone Python check in [package/verify.py](package/verify.py).

## Toolchain and audit layout

All Lean sources in `package/src/` are pinned to Lean `4.37.1` and Mathlib `v4.37.1` (`package/lean-toolchain`, `package/lakefile.toml`, `package/lake-manifest.json`), with SHA-256 digests pinned in `package/SOURCES.sha256`. Every module uses minimal targeted Mathlib imports (never `import Mathlib`), with zero `sorry`, zero custom axioms, and zero `native_decide` / `Lean.ofReduceBool`.

## Theorem-to-evidence map

| Manuscript item | Lean 4.37.1 module and declaration | Written proof / Python check |
|---|---|---|
| **Proposition 1** (Stage-word weak-homomorphism monotonicity) | `StageWord.lean` · `PaperN2.StageWord.stage_word_mono` | Section 2 |
| **Theorem 2** (Universal $\mathrm{HVH}$-alone closure on $\{P_3(0), C_4(0), K_{1,r}(\mathrm{leaf})\}$) | `StageWord.lean` · `hvh_c4_closure_budget`, `hvh_star_leaf_budget`, `hvh_p3_budget` | Section 2 (graph-to-budget reduction written) |
| **Corollary 3** (Level-$2$ pair-feature margin $+2$ on $G\square C_4(0)$) | `StageWord.lean` · `PaperN2.StageWord.hvh_c4_margin_two` | Section 2 |
| **Lemma 4** (Split-at-$k$ delivery, $\Phi$-potential bound, Regime-$2$ exactness, $L_{C_{2k}}/W_{C_{2k}}$, $4N_H$-Push) | `Cylinder.lean` · `fSplit_le_phiUpper`, `phi_potential_harvest_bound`, `regime2_exact` | Section 3; `verify.py` (`1,134` boards on $C_4, C_6$) |
| **Theorem 5** (Universal three-stage cylinders $P_m(0)\square C_{2k}(0)$, $m=2$, $m=3$, $m\ge 4$) | `Cylinder.lean` · `binary_skip_cost`, `c2k_k2_barrier_margin`, `cylinder_m_ge4_cost_lt_p`, `cylinder_m3_boundary_eq` *(scalar arithmetic checks only)* | Section 3 (complete written proofs for $m=2$, $m\ge 4$, and $m=3, W_{\mathrm{col}}=3$) |
| **Theorem 6** (Sharp $m=3$ apex-donor obstruction family $C^{(k)}$, $k\ge 3$) | `Cylinder.lean` · `PaperN2.Cylinder.m3_apex_obstruction_exact` *(mass, split, conditional potential, and column-count inequalities for integers `y, ab` only)* | Section 3 (graph-to-arithmetic implication written); `verify.py` ($k=3,4,5$; exact $C_6$ BFS at $k=3$) |
| **Remark 8** (Conjectured $\operatorname{ecc}\le 2$ distance-graded linear barrier; open) | — | Section 4 (open conjecture; no Lean or complete proof; $C_5$ boards $(1,1,1,1,1)$, $(0,2,1,1,1)$, $(0,0,4,3,0)$ satisfy the inequality with values $14,13,14\le 17$) |
| **Theorem 9** (Closed-form 3-side linear barriers on $P_d^2$ for $d=2, d\ge 4$ and cylinders) | `Cylinder.lean` · `grid_3side_margin_d2`, `grid_3side_margin_ge4`, `cylinder_3side_margin_m6`, `cylinder_3side_margin_ge7` | Section 4 (positivity of algebraic margins in Lean; cone bounds, $P_d^2$ slice, and cylinder $4N_H$-Push written); `verify.py` |
| **Lemma 10** (Fixed-order threshold and cycle-first corollary) | `OddTori.lean` · `three_mul_oddCyclePrice_even`, `three_mul_oddCyclePrice_odd`, `cycle_first_sufficient` | Section 5 |
| **Theorem 11** (Consolidated schedule classification for all odd tori) | `OddTori.lean` · `oddCyclePrice_ge_linear`, `odd_torus_long_two_stage`, `c3_c9_fixed_order`, `c3_odd2pp_sweep`, `five_small_odd_torus_thresholds`, `c5_c11_swap_check` | Section 5 + Herscovici–Hester–Hurlbert (2011) + Paper N (37 small odd-torus certs) + Paper M (odd-2PP for $k\le 4$) |
| **Corollary 13** ($C_5\square C_{2\ell}$ for $\ell\ge 6$) | `OddTori.lean` · `c5_even_long_two_stage` | Section 5; `verify.py` ($\ell=6,\dots,19$) |
| **Theorem 14** (Reach-$\mathrm{O2PP}$, reach-losing, and reach-$k$-PP) | `OddTwoPP.lean` · `reach_losing`, `reach_o2pp`, `reach_two_pp` | Section 6 (general $k\ge 3$ induction written) |
| **Theorem 15** (Universal-root products and exact $\mathrm{O2PP}$ preservation) | `OddTwoPP.lean` · `k2_prism_o2pp`, `univ_root_o2pp` | Section 6 (full `SimpleGraph` formalization of $\mathrm{O2PP}(g\beta)$) |
| **Corollary 16** (Hypercubes, Hamming graphs, and spanning supergraphs) | `OddTwoPP.lean` · `univ_root_o2pp`, `odd2pp_mono_graph` | Section 6 (iteration written) |
| **Theorem 17** (Universal leaf-peeling and $2$-connected complete multipartite products) | `OddTwoPP.lean` · `o2pp_leaf_peel_arith` | Section 6 (full proof written); `verify.py` ($1,518$ iterations / $1,206$ distinct stocks / $559$ losing iterations / $413$ distinct losers) |
| **Theorem 18** (Independent-far-set graphs against arbitrary rooted odd-2PP) | `OddTwoPP.lean` · `star_petal_cost_le`, `c4_petal_cost_le` | Section 6 (wedge decomposition written) |
| **Theorem 19** ($C_5$ mass law, higher-multiplicity odd-2PP, root-column capacity) | `C5Capacity.lean` · `c5_mass_law`, `c5_higher_odd2pp`, `c5_odd2pp_sharp`, `c5_root_column_capacity` | Section 7 (integer-weight $(4,2,1,1,2)$ upper obstruction and fixed-root attainment written); `verify.py` ($1,287$ boards mass $\le 8$, sharpness $t=1,2$) |
| **Theorem 20** (Exact $11$-element minimal winning antichain $W_0(C_5)$) | `C5Capacity.lean` · `w0_c5_properties`, `w0_c5_covers_all_mass5`, `not_w0_c5_implies_losing_bounds` | Section 7; `verify.py` (exact minimality & completeness through mass $8$) |
| **Theorem 21** (Sharp general-$k$ missing-spoke clipping & component-max) | `Clipping.lean` · `mSharp_component_sum`, `bk_sharp_bound`, `self_covered_cutoff_eq_two`, `near_full_type_cutoff_le_five`, `comp_max_le_sum`, `sharp_bounds_table` | Section 7 (graph reduction written); `verify.py` ($M_k$ through $k=8$, $K_k$ two-part splits through $k=6$) |

## Scope boundaries

- No blanket three-stage theorem for all even tori is claimed, and $C_6(0)\square C_6(0)$ lies outside the results proved here.
- No combined closure of the rooted $(3,2)$ or $(3,3)$ nonneighbor layers is claimed here.
- Five small odd tori $(5,7)$, $(5,9)$, $(7,7)$, $(7,9)$, and $(9,9)$ and the base pair $C_5\square C_5$ are cited from published companion Paper N (not duplicated here).
