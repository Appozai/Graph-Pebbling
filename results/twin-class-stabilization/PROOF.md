# Proof and Verification Guide — Paper R3

**Title:** *Twin-Class Stabilization and Finite Verification Principles for Product Pebbling*  
**Author:** Sulaiman Appozai  
**Manuscript:** `main.tex` / `main.pdf` (19 pages)

This guide maps every numbered statement in Paper R3 to its proof location, its formalization status in Lean 4.37.1 + Mathlib v4.37.1 (over `SimpleGraph`), and the independent finite checks performed by `package/verify.py`.

## Complete Numbered-Statement Map

| Label | Paper statement | Proof status | Lean declaration(s) / location |
|---|---|---|---|
| **Theorem 1** | True-twin deletion reduction ($P_G \le P_{G^+} \le P_G + 1$, $P_{G \square H} \le P_{G^+ \square H}$, equivalence with cost-one descent via high-connectivity endpoint; Paper B refutes (descent)) | One-addition, product-monotonicity, and collapse bounds in Lean 4.37.1; CHKT endpoint and Paper B cited (Section 2) | `PaperR3.true_twin_rooted_mono`, `PaperR3.true_twin_global_mono`, `PaperR3.true_twin_product_mono`, `PaperR3.true_twin_global_le_add_one` (`TwinReduction.lean`) |
| **Lemma 2** | Frozen-site obstruction ($1 \le e \le P_H - f_v(C)$) and exact row-capacity hitting-set formula $b_{v,r}(C)$ | Hitting-set upper/attainment formula in Lean 4.37.1; full frozen-site and product identity written (Section 2) | `PaperR3.row_capacity_upper_and_attained` (`TwinReduction.lean`) + `verify.py` |
| **Theorem 3** | True-twin edge redundancy $\pi(G - uv, r) = \pi(G, r)$ for connected $\|V(G)\| \ge 4$ (move-level invariance for $r \notin \{u, v\}$, sharpness at $K_3$) | Non-root flow-level rerouting in Lean 4.37.1; $r \in \{u, v\}$ cases written (Section 2) | `PaperR3.true_twin_edge_redundancy_flow` (`TwinReduction.lean`) + `verify.py` |
| **Lemma 4** | Short plays from few pairs: $m(s, \ell) = s + \ell s(s+1)/2$ moves | Recurrence in Lean 4.37.1; trajectory-shortening proof written (Section 3) | `PaperR3.shortPlayBound_succ` (`TwinStabilization.lean`) |
| **Lemma 5** | Uniform pair ($S$), exceptional-row ($E = 3S + 1$), and induced-path ($\ell$) bounds | Empty-cell and exceptional-vertex bounds in Lean 4.37.1; product pair and path bounds written (Section 3) | `PaperR3.emptyCount_le_two_pair_add_one`, `PaperR3.non_one_count_le_three_pair_add_one` (`TwinStabilization.lean`) |
| **Theorem 6** | Single-factor exact twin-class cutoff $L(F, H) = E + 2m(S, \ell) + 1$ and shift identity $\pi(F[\mathbf{n}] \square H) = \pi(F[\bar{\mathbf{n}}] \square H) + h \sum_i (n_i - \bar{n}_i)$ | Graph-level row-deletion avoidance and exact mass shift in Lean 4.37.1; row-injection lower bound written (Section 3) | `PaperR3.template_row_deletion_avoids` (`TwinStabilization.lean`) + `verify.py` |
| **Corollary 7** | Ordinary-Graham excess shift $-(Q - h)\sum_i(n_i - \bar{n}_i)$ and equivalence with two local descent targets | Exact excess-shift algebra in Lean 4.37.1; descent reduction written (Section 3) | `PaperR3.ordinary_excess_cutoff_shift` (`TwinStabilization.lean`) |
| **Lemma 8** | Concentration of pairs forces holes ($e \ge \lvert T_i\rvert\max(0, b/A - A)$) and uniform bound $s \le S_* = 6U^2 A^2$ | Concentration and $S_*$ inequalities in Lean 4.37.1; graph argument written (Section 4) | `PaperR3.concentration_forces_holes_bound`, `PaperR3.simultaneous_pair_bound` (`TwinStabilization.lean`) |
| **Lemma 9** | Bounded relay support $B = K_{2s+w}$ via residual shortest-path orbits | Orbit recurrence monotonicity in Lean 4.37.1; flow-network proof written (Section 4) | `PaperR3.relaySupportBound_mono` (`TwinStabilization.lean`) |
| **Theorem 10** | Simultaneous two-factor stabilization $P_{G \square H} - \lvert G\rvert\lvert H\rvert = P_{\bar{G} \square \bar{H}} - \lvert\bar{G}\rvert\lvert\bar{H}\rvert$ | Shift-identity step in Lean 4.37.1; full proof written (Section 4) | `PaperR3.simultaneous_cutoff_identity` (`TwinStabilization.lean`) |
| **Corollary 11** | Smaller finite box $L_0 = \max(L_F, L_J, 3S_* + 1)$ for ordinary Graham | Row-deletion budget step in Lean 4.37.1; full proof written (Section 4) | `PaperR3.finite_box_row_deletion_step` (`TwinStabilization.lean`) |
| **Proposition 12** | Sharpness of the clique hypothesis for the uniform pair bound (Lemma 8) via $K_{1,k} \square K_{1,k}$ | Written proof with matching upper bound (Section 4) | Self-contained in `main.tex` |
| **Theorem 13** | Dominating-set product bound $p_{G \square H}(a, b) \le Nh + 2\sum_{z \in Z}(\pi_{2^{d_G(z,a)}}(H, b) - 1)$ | Fibre-aggregation upper bound in Lean 4.37.1; sweep step written (Section 5) | `PaperR3.dominating_set_product_bound` (`DominatingProducts.lean`) |
| **Corollary 14** | Eventual diameter-$\le 2$ product theorem against a **fixed** non-Class-0 partner $H$ ($h < Q$) | Domination $\gamma^2 \le N(1+\ln N)$, threshold theorem (fixed $H$ first!), and uniform $(8/\eta)^2$ bound in Lean 4.37.1 | `PaperR3.diam_two_dom_sqrt_bound`, `PaperR3.eventual_diam_two_product`, `PaperR3.uniform_rel_excess_threshold` (`DominatingProducts.lean`) |
| **Lemma 15** | Sweeping onto a connected dominating set: $p_{G \square H}(a, b) \le (N - k)h + 2p_{J \square H}(a, b) - 1$ | Mass-identity bound in Lean 4.37.1; sweep argument written (Section 5) | `PaperR3.dominating_set_sweep_bound` (`DominatingProducts.lean`) |
| **Corollary 16** | Dominating-edge bound and order-$48$ parity-exception family ($h = 30, Q \ge 32, N \ge 48$) | $K_2$-product, dominating-edge, and order-$48$ bounds in Lean 4.37.1 | `PaperR3.dominating_edge_k2_bound`, `PaperR3.dominating_edge_product_bound`, `PaperR3.order_48_parity_exception_bound` (`DominatingProducts.lean`) + `verify.py` |
| **Theorem 17** | Fixed-order two-stage upper bound and exact threshold when $\pi_m(G, a) = p + (m - 1)d$ | Upper-bound aggregation in Lean 4.37.1; exact sharpness written (Section 5) | `PaperR3.fixed_order_two_stage_upper` (`DominatingProducts.lean`) |
| **Corollary 18** | Every odd cycle $C_{2\ell+1}$ against every connected $H$ with $P_H \ge 4\lvert H\rvert - 3$ (two stages, cycle first) | Exact inequality in Lean 4.37.1 | `PaperR3.odd_cycle_partner_threshold` (`DominatingProducts.lean`) + `verify.py` |
| **Theorem 19** | Effective finite rooted tests at fixed missing-neighbor counts $(k, \ell)$ | Near-order $L^1$ discrepancy and matching-injection row bound in Lean 4.37.1; one-factor formula & reduction written (Section 6) | `PaperR3.near_order_l1_bound`, `PaperR3.minimal_violation_matching_count` (`FiniteTestsAndObstructions.lean`) |
| **Proposition 20** | Minimum-parent-set depth-$2$ BFS tree formula $p(T, a) = \lvert V(T)\rvert + c_{\min}(G, a)$ | **Both lower and upper bounds** fully formalized on `SimpleGraph` in Lean 4.37.1 | `PaperR3.depth_two_tree_lower_bound`, `PaperR3.depth_two_tree_upper_bound` (`FiniteTestsAndObstructions.lean`) + `verify.py` |
| **Theorem 21** | Rooted $K_{2,m}$ and $D_m$ against any rooted odd-2PP partner in three stages | Self-contained written proof (Section 6) | Self-contained in `main.tex` |
| **Corollary 22** | Two-nonneighbor roots against $C_4$-bouquets $W_s$ (incl. $p_{D_4 \square D_4}(a, a) = 64$, $p_{D_4 \square W_2}(a, o) \le 56$) | Direct written bouquet proof (not Lean; cites Paper M for rooted odd-2PP at $\le 2$ missing neighbors) | Self-contained in `main.tex` |
| **Theorem 23** | Exact confined-set packing formula for $p_X(r) - \lvert X\rvert$ and $P_X - \lvert X\rvert$ | Mass-identity and boundary-degree nonpositivity in Lean 4.37.1; full equivalence & restriction written (Section 7) | `PaperR3.boundary_degree_two_nonpos`, `PaperR3.confined_packing_mass_formula` (`FiniteTestsAndObstructions.lean`) |
| **Theorem 24** | No sharp tree-product weak cover onto $(D_4 \square D_4, (a, a))$ | Rank-$1$ cardinality gap and non-surjectivity in Lean 4.37.1; full distance-rigidity proof written (Section 7) | `PaperR3.tree_product_weak_map_obstruction`, `PaperR3.d_square_rank1_surjectivity_obstruction` (`FiniteTestsAndObstructions.lean`) + `verify.py` |
| **Theorem 25** | Donor-fibre lower bound $(5/4)^m / (2(m+1))$ on $Q_m \square Q_m$ | Binomial sum, max-layer pigeonhole, and line-count inequality in Lean 4.37.1; exact values at $m = 24, 64$ in `verify.py` | `PaperR3.hypercube_five_pow_sum`, `PaperR3.hypercube_max_layer_bound`, `PaperR3.hypercube_donor_fibre_lower` (`FiniteTestsAndObstructions.lean`) + `verify.py` |

## Scope Boundaries

- Companion Papers R and R2 are cited without duplicating R2's local safe-clone equivalences or pyramid weak-cover excess blowups.
- In Corollary 14, the non-Class-0 partner $H$ ($h < Q$) is fixed **before** choosing the order threshold on $G$.
- All Lean proofs use Lean `4.37.1` + Mathlib `v4.37.1` with minimal targeted imports, zero `sorry`, zero custom `axiom`, zero `native_decide`, and axioms strictly within `{propext, Classical.choice, Quot.sound}` (reproducible via `lake build PaperR3Audit && lake env leanchecker PaperR3Audit`).

## Package Contents (`package/`)

- `lean-toolchain` — pinned to `leanprover/lean4:v4.37.1`
- `lakefile.toml` / `lake-manifest.json` — pinned to Mathlib `v4.37.1`
- `src/PebblingBase.lean` — stocks, legal moves, flows, Cartesian product, weak homomorphisms, monotonicity
- `src/TwinReduction.lean` — true-twin graphs, collapse maps, one-addition bounds, product monotonicity, non-root edge-redundancy flow rerouting, exact row-capacity hitting-set formula
- `src/TwinStabilization.lean` — template graphs, short-play bounds, empty/exceptional-row bounds, row-deletion avoidance and mass shift, excess shift, hole concentration, uniform pair bound, relay-support monotonicity, simultaneous cutoff identity, finite-box deletion
- `src/DominatingProducts.lean` — dominating-set product bound, probabilistic domination bound, eventual diameter-$\le 2$ theorem against fixed non-Class-0 partner, uniform relative-excess threshold, dominating-set sweeping, dominating-edge & order-$48$ bounds, fixed-order two-stage bound, odd-cycle threshold
- `src/FiniteTestsAndObstructions.lean` — near-order $L^1$ and matching bounds, full graph-level lower and upper bounds for the minimum-parent-set depth-$2$ tree formula, boundary-degree nonpositivity, packing mass formula, tree-product weak-map obstruction, hypercube donor-fibre lower bound
- `src/PaperR3Audit.lean` — `#print axioms` audit of all 39 headline declarations
- `verify.py` — standalone read-only Python verifier (rejects `python3 -O`)
- `SOURCES.sha256` — SHA-256 manifest of all pinned package files

## Reproducing the Checks

```sh
python3 package/verify.py        # passes all finite & manifest checks
python3 -O package/verify.py     # rejected with exit code 1
```
