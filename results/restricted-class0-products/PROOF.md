# Paper T2 — Proof & Verification Map

**Title:** Restricted Product Bounds for Class 0 Factors  
**Author:** Sulaiman Appozai (`appozai@proton.me`)  
**Toolchain:** Lean `4.37.1` + Mathlib `v4.37.1` (pinned in `package/lean-toolchain` and `package/lake-manifest.json`), targeted submodule imports only (no wholesale `import Mathlib`).

## Scope & Open Status

- **Unrestricted Class 0 multiplication is FALSE:** Paper H disproves Graham's inequality even on Cartesian squares of Class 0 graphs. Paper T2 establishes *configuration-level* sufficient conditions for trapped stocks $|C|\le |N_X[D]|$ (and admissible-price criteria), building on Paper T's exact firing-component packing identity without re-proving it.
- **Explicit hypotheses preserved:**
  - *Axis avoidance* $N_X[D]\cap (V(G)\times\{b\})=\varnothing$ (or symmetric target fibre) on Theorem 6 (all-order Class 0 factor rectangles).
  - *2-connectivity* of both factors on Theorem 12 (complete all-depth two-stack theorem).
  - *No guard can attain two* on Theorem 20 (guarded-block theorem).
  - *Admissible price-4 premise* on Theorem 24 (`(\alpha+1)(\beta+1)\ge 9`) and Theorem 25 (16 cheap neighbors).
- **Sharpness & non-claims:** Naive local Hall perfect matching in the restricted distance-2 resource graph fails on a Class 0 depth-two product; Example 23 ($Q_4\cart K_3$) certifies this failure explicitly and is formalized in Lean. Unrestricted terminal-block closure, excess $\ge 9$ depth-two layers, and finite four-far root-wedge gluing case tables are outside the scope of this paper.

## Theorem-to-Lean Audit Map

| Paper T2 Result | Status | Lean Module / Declaration |
|---|---|---|
| First-departure, padding & reachable-set lower bound | Lean 4.37.1 + Mathlib | `PebblingProduct`: `first_departure_principle`, `trapped_reachSet_subset_closedNhd`, `pad_trapped_avoider`, `mass_le_reachSet_add_surplus` |
| Rectangle boundary & single-fibre guards | Lean 4.37.1 + Mathlib | `PebblingProduct`: `closedNhd_factor_rect`, `bdry_rect_mem_or`, `card_bdry_rect`, `rect_guard_neighbors_single_fibre` |
| Lemma 1 (Rectangle & private guards) | Written proof | Self-contained Menger fan + block proof in Section 2.1 |
| Lemma 2 (Two-vertex separators of a rectangle) | Written proof | Self-contained proof in Section 2.1 |
| Theorem 3 (All-depth positive trapped bound) | Written proof | Self-contained proof in Section 2.1 |
| Proposition 4 (3-connected positive subgraph with holes) | Written proof | Self-contained proof in Section 2.1 |
| Theorem 5 (Universal $r$-quad laws & $K_{1,3r+1}$ sharpness) | Lean (sharpness & min) + written outline | `TrappedAndRect`: `star_sharpness_exact_r_quads`, `r_quad_min_bound_mono` |
| Theorem 6 (All-order Class 0 axis-avoiding rectangles) | Lean 4.37.1 + Mathlib + written | `TrappedAndRect`: `trapped_zero_target_row_bound`, `factor_rect_axis_avoiding_bound` |
| Remark 7 (Sharpness of axis avoidance — limitation of slice argument) | Written remark | Section 2.3 |
| Theorem 8 (Rigidity parts (1)–(4), edge-criticality) | Lean ((1)–(2), (3)–(4) arith.) + written | `TrappedAndRect`: `global_unreachable_bound`, `pile_drop_reaches_all_nonroot`, `subpile_hole_reach_lb_arith`, `geodesic_interval_pile_cap_arith`, `edge_critical_strict` |
| Theorem 9 (One occupied fibre, arbitrary depth) | Lean (family/weighted) + written | `FibreAndHoles`: `one_fibre_family_bound`, `one_fibre_class0_zero_excess`, `one_fibre_weighted_budget` |
| Theorem 10 (One stack + one singleton, arbitrary depth) | Lean (packing/trunc.) + written | `FibreAndHoles`: `product_ball_index_bound`, `stack_plus_singleton_packing_arith`, `strict_truncation_extra_site` |
| Lemma 11 (Antipode slack, geodesic & strict mass gap; `q₂'≥1` in (3)) | Lean (mass-gap arith) + written | `FibreAndHoles`: `strict_mass_gap_sum` |
| Theorem 12 (All-depth two-stack theorem — conditional on Case I/II lifting) | Lean (Cases I.b & II.4 arith) + written outline | `FibreAndHoles`: `two_stack_case_Ib_nonneg`, `two_stack_double_same_antipode_wins` |
| Theorem 13 (Intact row groups & all holes in one fibre; singleton guard `(2,b)`) | Lean (acct.) + written (`k=1` cond. on Thm. 21) | `FibreAndHoles`: `intact_row_groups_bound`, `all_holes_one_fibre_bound` |
| Theorem 14 (Clique factors: weak-link, $K_3$ 3-hole [`k≤2` cond. on Thm. 21, `k=3` outline], $K_m$ $(m-1)$-hole) | Lean (acct.) + written + Python | `FibreAndHoles`: `clique_m_minus_one_holes_arith`; `verify.py` checks $K_3\cart C_4$, $K_4\cart C_4$ |
| Theorem 15 (Unbounded scattered holes, dist $\ge 3$; conditional on single guarded block per component) | Written (conditional guarded-block reduction) | Section 3.3 |
| Theorem 16 (Full single-edge depth-two bound) | Written outline ($M=2\dots10$ payment table pending) | Section 4.1 |
| Theorem 17 (Separated deep matching, dist $\ge 7$; $B_2(z)$ bypass) | Written outline (two-deletion bypass noted) | Section 4.1 |
| Theorem 18 (Simultaneous deep-pile credit inequality; Table 1 outline) | Written proof (ineq.); outline (Table 1) | Section 4.1 (simultaneous pile-size 2–7 charging table pending) |
| Theorem 19 (Connectivity sufficiency $\kappa\ge 105 / 58$) | Lean (arith. only) + written | `DepthTwoAndSharpness`: `depth2_conn_const_105`, `depth2_conn_const_105_attained`, `depth2_conn_const_58`, `depth2_conn_const_58_attained`, `depth2_connectivity_sufficiency` (graph separator/prefix inequalities are written) |
| Theorem 20 (Guarded block, *no guard attains 2*; $E\le q_0+k$) | Written proof | Self-contained proof in Section 4.3 |
| Theorem 21 (Unrestricted two-deletion closure) | Written outline (case reductions summarized) | Section 4.3 |
| Theorem 22 (Depth-two excess-7/8 closure & excess-9 frontier) | Lean (conditional frontier acct.) + written outline | `DepthTwoAndSharpness`: `depth2_excess_layers_frontier` |
| Example 23 ($Q_4\cart K_3$ Hall-deficit witness) | Lean 4.37.1 + Mathlib + Python | `DepthTwoAndSharpness`: `q4k3_sharpness_witness`; `verify.py` checks geometry, trapping, and unique guard `(12,0)` |
| Theorem 24 (Two-target-fibre & price-4 product bound) | Lean 4.37.1 + Mathlib + written | `DepthTwoAndSharpness`: `product_two_fibres_no_failure`, `price4_product_suff`, `prism_price_suff` |
| Theorem 25 (Deficit counting & price-4 16-cheap-neighbor gluing) | Lean 4.37.1 + Mathlib + written | `DepthTwoAndSharpness`: `price4_arm_miss_cap`, `price4_sixteen_cheap_neighbors_gluing` |

## Reproduction

```bash
# 1. Standalone Python verification (passes without -O, rejects -O)
python3 package/verify.py
python3 -O package/verify.py   # exits non-zero

# 2. Lean 4.37.1 + Mathlib v4.37.1 compilation & kernel check (inside package/)
cd package
lake build PaperT2Audit
lake env leanchecker PaperT2Audit

# 3. Portable PDF build (inside a temporary directory with main.tex and references.bib)
pdflatex -no-shell-escape -interaction=nonstopmode main.tex
bibtex main
pdflatex -no-shell-escape -interaction=nonstopmode main.tex
pdflatex -no-shell-escape -interaction=nonstopmode main.tex
```
