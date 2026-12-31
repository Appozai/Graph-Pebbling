# Proof Map for Paper Q2

**Title:** Tree Attachments, Gale Polymatroids, and Exact Zero-Loss Delivery Capacities  
**Author:** Sulaiman Appozai (`appozai@proton.me`)  
**Toolchain:** Lean 4.37.1 + Mathlib v4.37.1 (`SimpleGraph`, zero `sorry`, zero custom `axiom`, zero `native_decide`).

## Theorem-by-theorem mapping

| Manuscript result | Lean 4.37.1 theorem(s) | Written / Python scope |
|---|---|---|
| **Thm 1** (`thm:attach-price`): Exact pendant-tree attachment price formula & bidirectional compression | `TreeAttachments.forward_move_harvest_eq`, `reverse_move_harvest_le`, `forward_move_wmass_le`, `TStock.fullOne_harvest`, `TStock.mass_le_descK_add_wt_mul_harvest`, `pendant_tree_price_upper`, `pendant_tree_price_exact`, `singleton_attachment_recovers_core` | Full graph move-sequence lifting across core + trees; `verify.py` checks 6 attachment instances on 3 cores (price consistency; no board-by-board compression check) |
| **Prop 2** (`prop:deepest-del`): Deepest-level tree deletion identity | `TreeAttachments.deepest_level_deletion_identity` | Height bijection for trimmed tree and ancestor subtree; `verify.py` checks 5 rooted trees |
| **Lem 3** (`lem:s1-sub`): Multi-hit `S1` induction, strictness, subtree bound | `TreeAttachments.s1_multi_hit_induction`, `odd2pp_multi_hit_from_zero` | High-harvest strictness (part (b)) and subtree induction (part (c)) |
| **Thm 4** (`thm:s1-finite`): Finite pendant-tree reduction under `S1` | (uses `TreeAttachments` height/weight lemmas) | Full written proof of bottom-star shortening, gap-based height bound `D`, and branching bound `(q+1)p2^D` |
| **Prop 5** (`prop:s0s1-glue`): Finiteness, anomaly reduction, root-gluing closure | (cites Paper Q for unit-excess star theorem and `S0+S1 => all trees`) | Full written proof of finite domains, width bounds, and wedge gluing |
| **Thm 6** (`thm:odd-lift`): Odd-2PP attachment lifting & preservation of `(O)` | `TreeAttachments.extension_property_weighted_identity`, `odd2pp_excess_step`, `odd2pp_product_lifting`, `odd2pp_preserved_under_attachments` | Full graph compression lifting |
| **Rem 7** (`rem:ext-sharp`): Three-gate sharpness counterexample to dropping `(E)` | `TreeAttachments.extension_failure_three_gate_gap` | `verify.py` verifies `p=5`, `M(W)=6`, `M(W-1)=3`, gap `=1` |
| **Thm 8** (`thm:bip-rows`) & **Cor 9** (`cor:bip-prod`): Bipartite `ecc ≤ 2` row bounds, products, dual tree attachments | `StripsAndSlices.bipartite_eq14`, `bipartite_eq12_from_excess`, `bipartite_eq15` | Full written proof of packet redistribution, gate splitting, degree-1 duplication, and dual attachments |
| **Thm 10** (`thm:tree-strip`): Unrestricted-length tree-strip weighted matching | `StripsAndSlices.weighted_inter_lower_bound`, `tree_strip_matching_induction`, `tree_strip_matching_wins`, `first_threshold_deficit_budget`, `root_wedge_strip_transfer` | Full graph normalization and wedge transfer |
| **Prop 11** (`prop:strip-equiv`): 1D strip equivalence & `C_4` online-packet obstruction | `StripsAndSlices.strip_equivalence_padding`, `c4_online_packet_obstruction` | `verify.py` checks all 6 endings win at mass 14 and all 5 maximal packets fail |
| **Thm 12** (`thm:slice`): General slice inequalities for real relaxation | `StripsAndSlices.slice_surplus_decomp`, `slice_endpoint_shift`, `slice_length_bound`, `slice_packing_bound` | Full path/column charge count (citing Paper A Appendix B and Paper Q) |
| **Thm 13** (`thm:dag`): Multi-gate DAG weights (`D_r`, `B_r`, `E_r^ant`) | `StripsAndSlices.diamond_dag_all_r`, `diamond_dag_sharp_r2`, `bridged_dag_bound`, `twin_antipode_bound` | `verify.py` checks exact `D_2` maxima (7, 14), 3D facet span of `6g+3u_1+3u_2+2z≤14`, and `π(B_0, a) ≤ 8`; base prices `π(B_2,a)=8`, `π(E_0^ant,a)=9` noted as assumptions |
| **Thm 14** (`thm:gale`): Gale polymatroid base polytope, raw-`f_X` counterexamples, BFS potential | `GalePolymatroid.insideOddBdry_submodular`, `rawGaleCut_submodular`, `rawGaleCut_univ`, `rawGaleCut_empty`, `galeRank_le_of_superset`, `galeRank_le_raw`, `exists_galeRank_attainer`, `galeRank_mono`, `galeRank_submodular`, `galeRank_univ`, `base_polytope_eq_raw`, `zlFlow_mem_basePolytope`, `rawGaleCut_not_monotone_K2`, `rawGaleCut_greedy_fails_P3`, `fixed_level_potential_bound`, `unrestricted_chain_collapses` | Converse max-flow/min-cut cites Paper Q; `verify.py` checks exact BFS equality and Edmonds' greedy on 6 benchmark graphs |
| **Thm 15** (`thm:donors`): Single-donor demand cut, multi-donor combining, `P_3` obstruction | `GalePolymatroid.rawGaleCut_disjoint_no_edges`, `FactorDemandAndSigned.p3_two_crossing_not_polymatroid` | Full network flow proof; `verify.py` checks `P_3` two-crossing obstruction |
| **Prop 16** (`prop:nested-rescue`): Uniform nested rescue on `N_D^{clq,3}` | (written proof) | Outer-layer support and one-inner-pebble case analysis |
| **Thm 17** (`thm:factor-cap`): Exact factor-demand capacity identity | `FactorDemandAndSigned.factor_demand_capacity_iff`, `k2_sq_k2_capacity_eq_three` | `verify.py` checks `K_2 □ K_2` exact capacity `= 3` |
| **Thm 18** (`thm:signed`): Signed-transfer monoid, exact `VH`, cut-fiber gluing, `+2` barrier margin | `FactorDemandAndSigned.lean` · `signed_transfer_product_iff`, `signed_vh_exact_iff`, `signed_cut_fiber_gluing`, `universal_root_barrier_margin`, `universal_root_pair_margin_two` | Pointwise identities for fixed offsets in Lean; restriction to common cut-fiber cells and cycle elimination (citing Paper D) written; Graham deduction uses `GraphPebbling.Core.piRooted_add_two_gap` in `Splitting.lean` (Paper L, `\cite{paperL}`); `verify.py` checks `+2` margin for `2 ≤ g, m ≤ 7` |

## Companion citations (not duplicated)

- **Paper A, Appendix B**: worst-case real-move relaxation `ρ(G □ H, (a,b)) ≤ ρ(G,a) ρ(H,b)`.
- **Paper D**: undirected integer-flow equivalence and cycle elimination.
- **Paper L**: strict rooted two-pebbling increment `π_2(G,a) ≥ π(G,a) + 2` for connected graphs of order `≥ 2` (`GraphPebbling.Core.piRooted_add_two_gap` in `Splitting.lean`).
- **Paper Q**: outside- and inside-boundary integral vertex-cut criteria, `C_7` integrality gap, equality-case real-to-integer delivery, unit-excess star theorem (reducing all rooted trees to centered-star Graham), off-path antichain cut, and interior/terminal integer loss-cut theorem.
- **Paper Y**: complementary Hall-inequality, shell-kernel, and local geometric bounds.
