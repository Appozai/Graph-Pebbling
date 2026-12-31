# Proof Map — Paper Y2: Exact Pebbling Capacities on Bicliques and Biclique Block Trees

This document maps each theorem and lemma in `main.tex` to its standalone Lean 4.37.1 formalization (with Mathlib v4.37.1 over `SimpleGraph`) and its verification check in `package/verify.py`.

## Toolchain & Verification Pin

- **Lean toolchain:** `leanprover/lean4:v4.37.1` (`package/lean-toolchain`)
- **Mathlib pin:** `rev = "v4.37.1"` (`package/lakefile.toml`, `package/lake-manifest.json`)
- **Allowed axioms:** strictly `{propext, Classical.choice, Quot.sound}` (checked by `package/src/PaperY2Audit.lean` via `lake build PaperY2Audit`)
- **Forbidden:** `sorry`, custom `axiom`, `native_decide`, `Lean.ofReduceBool`
- **Independent verifier:** `package/verify.py` (enforces `if not __debug__: raise SystemExit(...)`)

## Theorem-by-Theorem Map

| Paper result | Lean module & declaration | Status | `verify.py` check |
|---|---|---|---|
| Lemma 1 (`lem:balance`): Edge-supported integer-balance equivalence | `PebblingCore.lean`: `PaperY2.steps_iff_edgeSupported_integerBalance` | Formalized in Lean 4.37.1 | Indirect (via BFS checks) |
| Lemma 2 (`lem:transport`): Bounded allocation & exact transportation | `PebblingCore.lean`: `PaperY2.exists_bounded_allocation_on`, `PaperY2.exists_full_transport` | Formalized in Lean 4.37.1 | Indirect (via BFS checks) |
| Lemma 3 (`lem:crossing`): Reduced crossing-count algebra | `CompleteBipartiteExact.lean`: `PaperY2.CompleteBipartiteExact.countFeasible_iff_aggregateCriterion` | Formalized in Lean 4.37.1 | `check_six_aggregate` (137 cases) |
| Lemma 4 (`lem:side-supply`): One-bank odd-credit supply | `CompleteBipartiteExact.lean`: `PaperY2.CompleteBipartiteExact.side_supply` | Formalized in Lean 4.37.1 | `check_six_aggregate` (137 cases) |
| Theorem 5 (`thm:six-agg`): Six-aggregate characterization on $K_{a,b}$ ($a,b\ge 1$) | `CompleteBipartiteExact.lean`: `PaperY2.CompleteBipartiteExact.selected_steps_iff_aggregateCriterion` | Formalized in Lean 4.37.1 | `check_six_aggregate` (137 cases incl. tight neg-$A$ & neg-$B$) |
| Lemma 7 (`lem:carry`): Properties of $\carry(K,O)$ | `GuardedBiclique.lean`: `carry_profile`, `carry_mono_left`, `carry_lipschitz_left`, `carry_le_iff` | Formalized in Lean 4.37.1 | `check_guarded_responses` |
| Theorem 9 (`thm:sat-rad2`): Exact guarded response on saturated radius-$2$ graphs | `GuardedBiclique.lean`: `satRad2_guardedReach_upper`, `satRad2_guardedReach_attained`, `satRad2_guardedReach_iff` | Formalized in Lean 4.37.1 | `check_guarded_responses` (79 cases) |
| Corollary 10 (`cor:guarded-biclique`): Guarded & unguarded $K_{a,b}$ response | `GuardedBiclique.lean`: `guardedReach_upper`, `guardedReach_attained`, `guardedReach_iff`, `canReachK_iff` | Formalized in Lean 4.37.1 | `check_guarded_responses` (79 cases) |
| Theorem 11 (`thm:fan-cap`): Sharp positive $K_{2,m}$ guarded fan capacities | `GuardedBiclique.lean`: `fan_guarded_losing_upper`, `fan_guarded_losing_sharp` | Formalized in Lean 4.37.1 | `check_fan_capacity` (126 cases) |
| Theorem 14 (`thm:bt-exact`, upper): Block-tree guarded response upper bound | `BicliqueBlockTree.lean`: `incTree_flow_upper`, `incTree_guardedReach_upper` | Formalized in Lean 4.37.1 | `check_block_trees` (39 BFS cases) |
| Theorem 14 (`thm:bt-exact`, lower): Block-tree guarded response attainment | `main.tex` Section 5 (full written proof) | Written | `check_block_trees` (39 BFS cases) |
| Lemma 15 (`lem:pullback`): Complete finite pullback bounds | `BicliqueBlockTree.lean`: `vertex_pullback_bounds`, `block_pullback_bounds`, `child_stock_pullback_bounds` | Formalized in Lean 4.37.1 | `check_block_trees` (8 DP checks: 3 direct assertions + 5 `tree_response` comparisons) |
| Theorem 16 (`thm:blocktree-dp`(c)): $\none$ at $T_0=0$ | `BicliqueBlockTree.lean`: `losingCapacity_target_zero` | Formalized in Lean 4.37.1 | `check_block_trees` (8 DP checks) |
| Theorem 16 (`thm:blocktree-dp`(a)--(b)): Full mutual `Option` DP exactness | `main.tex` Section 5.1 (full written proof) | Written | `check_block_trees` (8 DP checks) |
| Proposition 17 (`prop:none-vs-zero`): $\some\,0$ vs.\ $\none$ on $K_{1,1}$ | `BicliqueBlockTree.lean`: `k11_losingCapacity_some_zero`, `k11_losingCapacity_none_pos_target`, `some_zero_ne_none` | Formalized in Lean 4.37.1 | `check_block_trees` (8 DP checks) |
| Theorem 18 (`thm:spanning-upper`): Spanning biclique block-tree upper bound | `main.tex` Section 5.1 (written monotonicity deduction) | Written | Immediate from `Steps.mono_graph` (proper supergraph not tested in `verify.py`) |

## Explicit Scope Guardrails

- Both parts of $K_{a,b}$ are nonempty ($a,b\ge 1$), and arrival stock $I$ is already present in initial stock $C+I$.
- Base constraints, final guard constraints, and allowed-excess predicates are retained explicitly in all losing-capacity formulas.
- `none` (no admissible losing stock exists) is strictly distinct from `some 0` (maximum losing excess equals `0`).
- Additional ambient edges outside supplied blocks give only an upper bound on losing capacity, not exactness.
- Arbitrary multi-target block trees and polynomial-time block-tree recognition algorithms lie outside the proved theorems.
