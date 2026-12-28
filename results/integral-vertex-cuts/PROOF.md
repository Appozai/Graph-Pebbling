# Proof Map — *Exact Integral Vertex Cuts and Real-to-Integer Pebbling*

This guide maps every theorem, proposition, lemma, and corollary in [main.tex](main.tex) ([main.pdf](main.pdf)) to its Lean 4.34.1 declaration or written proof and to the independent read-only checker [verify.py](verify.py).

## Toolchain and modular verification layout

All Lean sources in `lean/` are zero-Mathlib Core Lean 4.34.1 (80 `.lean` files total, pinned in the root `SOURCES.sha256`). Two strictly separated audit entry points are provided:

1. **`lean/PaperQCoreAudit.lean`** (74 existing verified Core Lean source modules + audit entry = 75 files): Part I core results, completely independent of the new extension modules.
2. **`lean/PaperQExtAudit.lean`** (4 newly written Core Lean extension modules + audit entry = 5 files): core lemmas for Parts II and III (`RealGapC7.lean`, `RealEqualityCore.lean`, `UnitExcessStar.lean`, `AntichainCut.lean`).

Reproduction commands (from this paper directory):

```sh
python3 -B verify.py
python3 ../../verify.py --paper Q   # Full Core + Extension audits (80 modules)
```

> **Replay status:** Fresh Core Lean 4.34.1 compilation, axiom inspection, and `leanchecker --fresh` kernel replay **PASSED** for both `PaperQCoreAudit` (75 modules, 83 `#print axioms` targets) and `PaperQExtAudit` (5 modules, 22 `#print axioms` targets), with every audited declaration strictly within `{propext, Classical.choice, Quot.sound}`.

## Theorem-to-evidence map

| Manuscript item | Lean module & declaration | Audit entry | Written proof / Python check |
|---|---|---|---|
| **Theorem 1** (Outside-boundary cut criterion) | `VertexFree.lean` · `Prepub.VertexCut.iff_test`, `trim`, `realize`, `defeat` | `PaperQCoreAudit` | Section 2 |
| **Remark 2** (Comparison with Paper D) | Cites Paper D `coversDist_iff_flowCovers` | Baseline | Section 2 |
| **Theorem 3** (Inside-boundary zero-loss transfer) | `TransferExact.lean` · `Prepub.CrossingCut.exact_test`, `exact_zero`, `optimum` | `PaperQCoreAudit` | Section 3 |
| **Corollary 4** (Zero-loss receiver test) | `TransferExact.lean` · `Prepub.CrossingCut.receiver` | `PaperQCoreAudit` | Section 3 |
| **Theorem 5** (Rounding discrepancy, nearest-multiple, balanced proper cut) | `VertexRound.lean` · `discrepancy`, `shortage`, `double_loss`; `BalancedRound.lean` · `nearest_round_covers`, `scale_two_one_odd`, `balanced_proper_cut` | `PaperQCoreAudit` | Section 4 |
| **Proposition 6** (Scaled budget equivalences) | `VertexTasks.lean` · `target`, `ordinary`, `at_demand_scale`; `VertexProducts.lean` · `cartesian`, `strong`, `prism`; `VertexRadius.lean` · `class_zero_test`, `group_bound`, `two_price_test` | `PaperQCoreAudit` | Section 4 |
| **Theorem 7** (Zero-loss cascade, boundary exclusivity, κ+1 forcing, P₃ sharpness, product connectivity) | `ZeroCascade.lean` · `occWalk_pair_solves`, `occComp_no_external_delivery`, `occComp_dist_tariff`, `boundary_zero_unique_pair_neighbor`, `k_connected_zero_lower`, `k_connected_order_pair_lower`, `cart_k_connected`, `strong_k_connected`; `CascadeSharp.lean` · `Prepub.Returned.path_three` | `PaperQCoreAudit` | Section 5; `verify.py` (`P_3` sharpness) |
| **Proposition 8** (Free-site weight bound) | `FreeSites.lean` · `Prepub.FreeSites.price`, `gap` | `PaperQCoreAudit` | Section 5 |
| **Proposition 9** (Charged-set formula & C₇ integrality gap) | `RealGapC7.lean` · `C7_charged_bound`, `C7_charged_attained`, `realFlow2_constraints`, `solves_implies_reduced_flow`, `C7_five_five_fails`, `C7_pi_ge_eleven` | `PaperQExtAudit` | Section 6; `verify.py` (C₇ gap + n=2..4 equivalence) |
| **Lemma 10** (Exact tightness identity) | `RealEqualityCore.lean` · `dyadic_tightness_identity` | `PaperQExtAudit` | Section 7 (full written proof) |
| **Lemma 11** (Slice deletion, uniqueness, extra rectangle count) | Builds on Paper A Appendix B `thm:rho-product` and `lem:packing` | Written | Section 7 |
| **Theorem 12** (Positive-surplus equality win, α+β>0) | Core split classification: `RealEqualityCore.lean` · `positive_surplus_split_cases` | `PaperQExtAudit` | Section 8 (full written proof) |
| **Lemma 13** (Zero-surplus cut-freeness) | `RealEqualityCore.lean` · `zero_surplus_cut_free` | `PaperQExtAudit` | Section 9; `verify.py` (C₄, C₅, K₂,₃) |
| **Theorem 14** (Zero-surplus equality win, α=β=0) | Core double-split exclusion (`j=2`; `i=1` symmetric in Section 9): `RealEqualityCore.lean` · `zero_double_split_forces_K3` | `PaperQExtAudit` | Section 9 (full written proof) |
| **Theorem 15 & Remark 16** (H=K₂ three necessary donor forms) | Core arithmetic (`s - α + 1 ≤ g` holds via `A + 1 ≤ g`): `RealEqualityCore.lean` · `edge_target_top_forces_K2_alpha0`, `edge_forms_Q_and_push` | `PaperQExtAudit` | Section 10 (full written proof) |
| **Theorem 17** (Unit-excess S1 without S0 & tree corollary) | Core lemmas: `UnitExcessStar.lean` · `unit_leaf_reduction`, `unit_residual_excess_gt_D`, `unit_path_distance_eq`, `unit_neighbor_helpers_fit` | `PaperQExtAudit` | Section 11 (full written proof) |
| **Theorem 18** (Off-path antichain bounds) | `AntichainCut.lean` · `offpath_antichain_le_surplus` (part (a)) | `PaperQExtAudit` | Section 12 (full written proof for (a) and (b)) |
| **Theorem 19** (Interior/terminal integer loss cuts) | — | Written | Section 12 (full written proof) |

## Independent Python verification summary (`verify.py`)

- `lean/` inventory: 80/80 files present; SHA-256 digests pinned in root `SOURCES.sha256`.
- `C_7` integrality gap: `rho_charged(C_7, 0) = rho_marked(C_7, 0) = 9`, explicit scaled-by-2 real-move flow on `5e_3 + 5e_4` satisfies both constraints with `a_0 = 1`, exact integral BFS confirms `5e_3 + 5e_4` fails to solve `0` (`pi(C_7, 0) >= 11`).
- `P_3` cascade sharpness: `kappa = 1`, mass `3`, `2 * pairSum = 2` (sharp at `kappa + 1`, refutes `kappa + 2`).
- Charged-set vs. marked-set `rho(P, 0)` equivalence: 43/43 connected labeled graphs of orders `2..4` match identically.
- Zero-surplus cut-freeness: `C_4, C_5, K_{2,3}` remain connected to root `0` after deleting any single non-root vertex.
