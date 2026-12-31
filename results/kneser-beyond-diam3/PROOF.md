# Paper J2 — Proof Guide & Theorem-to-Source Map

**Manuscript:** *Class 0 Kneser Graphs Beyond Diameter Three* (`main.tex`, `main.pdf`).  
**Formal sources:** `package/src/` (7 Lean 4.37.1 + Mathlib v4.37.1 modules over `SimpleGraph`; 48 audited declarations in `PaperJ2Audit.lean`; zero `sorry`, zero custom axioms, zero `native_decide`), plus `package/verify.py` for independent arithmetic and link-incidence verification.

## Theorem-to-Lean Map

| Manuscript Result | Source File (`package/src/`) | Exact Declaration(s) |
|---|---|---|
| **Lemma 4** (Outside-size walk recurrence & diameter bounds) | `PebblingBasic.lean` | `PaperJ2.kneserV_card`, `PaperJ2.kneser_outside_step`, `PaperJ2.kneser_walk_outside_bound`, `PaperJ2.kneser_diam_gt_4_of_ge`, `PaperJ2.kneser_unbounded_dist`, `PaperJ2.singleton_misses`, `PaperJ2.mass_decomp_of_miss` |
| **Lemma 5** (One-step legal rounding) | `BatchRounding.lean` | `PaperJ2.Batching.rounding`, `PaperJ2.Batching.legal_rounding` |
| **Lemma 6** (Level telescoping & global mass bound) | `BatchRounding.lean` | `PaperJ2.Batching.aggregate`, `PaperJ2.Batching.unfold_levels`, `PaperJ2.Batching.level_bound`, `PaperJ2.Batching.order_control`, `PaperJ2.Batching.order_control_weighted` |
| **Lemma 7** (Gate groups, local bound, intermediate bridge & double counting) | `KneserShells.lean` | `PaperJ2.Shells.partners_card`, `PaperJ2.Shells.two_DCount_le_dCount`, `PaperJ2.Shells.group_local_bound`, `PaperJ2.Shells.inter_bridge`, `PaperJ2.Shells.group_compare_bound`, `PaperJ2.Shells.inter_multiplicity`, `PaperJ2.Shells.sum_links_stock`, `PaperJ2.Shells.sum_groups_eq`, `PaperJ2.Shells.sum_links_even_inter` |
| **Theorem 1** (General shell-routing criterion & `s ≥ 3` uniform range `2s+2 ≤ k ≤ 2s(s+1)+1`) | `LayerRouting.lean`, `ParameterRanges.lean` | `PaperJ2.Routing.low_dest_binom_ge`, `PaperJ2.Routing.high_dest_binom_ge`, `PaperJ2.Routing.table_classify`, `PaperJ2.Routing.eligToward_disjoint`, `PaperJ2.Routing.isInter_not_elig`, `PaperJ2.Routing.elig_both_sides_count`, `PaperJ2.Routing.elig_direct_both_sides_ge`, `PaperJ2.Routing.recipient_multiplicity`, `PaperJ2.Routing.low_enough_dests`, `PaperJ2.Routing.high_enough_dests`, `PaperJ2.Routing.level0_to_group`, `PaperJ2.Routing.layer_route_class_zero`, `PaperJ2.Ranges.two_pow_choose_le`, `PaperJ2.Ranges.pow_le_choose_mul_succ`, `PaperJ2.Ranges.condOne_of_s_ge_3`, `PaperJ2.Ranges.kneser_class_zero_s3_main` |
| **Theorem 2** (`s = 2`, `k ∈ {6, 7, 8, 9}` two-schedule extension) | Written proof + `verify.py` (analogous to `order_control_weighted`) | Written proof in `main.tex` §4 (direct `2:1` blend with `2D = 12` and `c ∈ {d, 4d/3}`, `c + 12 ≤ 2d`); exhaustive ordered-link enumeration in `package/verify.py` |
| **Corollary 3** (All connected `diam ≤ 4` Kneser graphs + unbounded diameter) | Combines Theorem 1, Theorem 2, and Papers G & J | `PaperJ2.kneser_diam_gt_4_of_ge`, `PaperJ2.kneser_unbounded_dist`, `PaperJ2.Ranges.kneser_class_zero_s3_main` |
| **Propositions 8–9** (Conditional odd-graph `k ≥ 128` lower bounds) | `OddGraphBarriers.lean` | `PaperJ2.OddBarriers.central_binom_sq`, `PaperJ2.OddBarriers.spare_bin`, `PaperJ2.OddBarriers.central_fee`, `PaperJ2.OddBarriers.orbit_fee`, `PaperJ2.OddBarriers.odd_graph_thin`, `PaperJ2.OddBarriers.odd_graph_degree`, `PaperJ2.OddBarriers.odd_many_pairs_of_orbit`, `PaperJ2.OddBarriers.odd_select_gate_and_two_pairs`, `PaperJ2.OddBarriers.odd_clean_channel_exists` |

## Reproducible Verification

- Run the standalone Python verifier (rejects `python3 -O`):
  ```sh
  python3 package/verify.py
  ```
- Compile and kernel-check the Lean 4.37.1 + Mathlib v4.37.1 modules inside `package/`:
  ```sh
  lake build PaperJ2Audit
  ```
