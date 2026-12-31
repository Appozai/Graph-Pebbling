# Paper U Verification Map

**Title:** *Counterexamples to Proof Strategies and Surviving Statements in Graph Pebbling*  
**Author:** Sulaiman Appozai (`appozai@proton.me`)  
**Toolchain:** Lean `4.37.1` + Mathlib `v4.37.1` (`SimpleGraph`, zero `sorry`, zero custom axioms, zero `native_decide`).  
**Axioms permitted:** `{propext, Classical.choice, Quot.sound}` (reproducible via `lake build PaperUAudit && lake env leanchecker PaperUAudit`).

## Module-to-Theorem Map

| Manuscript Result | Lean Module & Declarations | Python Verifier Group |
|---|---|---|
| Core framework (`SimpleGraph` moves, traces, Lyapunov, balance) | `PebblingCore`: `execTrace_reach`, `covers_of_trace`, `solves_of_trace`, `covers_pile_of_trace`, `potential_nonincreasing`, `potential_no_covers`, `mass_fireMove`, `reach_implies_balance`, `covers_implies_balance` | Used throughout `verify.py` |
| Theorem 1 ($K_2\square K_2$ fixed-word reserve cancellation) | `Barrier1_OrdersAndStages`: `k2_reserve_le`, `k2_orig_coversHV`, `k2_reduced_coversVH`, `k2_reduced_not_coversHV` | `B1.1` |
| Theorem 2 ($P_3^2, C_4^2$ two-stage failure at mass 16) | `Barrier1_OrdersAndStages`: `p3Sq_not_coversHV`, `p3Sq_not_coversVH`, `p3Sq_covers_unrestricted`, `c4Sq_not_coversHV`, `c4Sq_not_coversVH`, `c4Sq_covers_unrestricted` | `B1.2` |
| Theorem 3 ($C_6\square C_4$ even-torus positive `HV`/`VH` vs. restricted deficit) | `Barrier1_OrdersAndStages`: `c32_coversHV`, `c32_coversVH`, `restricted_single_row_deficit` | `B1.3` |
| Theorem 4(a) ($P_{d+1}^2$ reserve disposal) | `Barrier1_OrdersAndStages`: `pdSq_reserve_discard_deficit` | `B1.4` |
| Theorem 4(b) ($C_4$ pre-chosen relay packets) | `Barrier1_OrdersAndStages`: `c4_all_five_packets_fail_chosen_endings`, `c4_end1_max_packet_bound` | `B1.5` |
| Theorem 4(c) ($P_3^2$ one-way nonnegative 1-cut gluing) | `Barrier1_OrdersAndStages`: `p3Cut_B1_not_solves`, `p3Cut_full_solves` | `B1.6` |
| Theorem 5 ($P_3\cup_{\{2\}} C_3$ cut-vertex credit `9 > 6`) | `Barrier2_StructureAndMonotonicity`: `p3uC3_mass8_loses`, `p3uC3_mass9_wins`, `p3uC3_naive_vs_exact` | `B2.1` |
| Theorem 6 ($T\subset L_{13}$ 2PP edge-addition non-monotonicity) | `Barrier2_StructureAndMonotonicity`: `T_L13_le_L13`, `l13SL_mass_supp`, `l13SL_solves_one`, `l13SL_not_covers_two` | `B2.2` |
| Theorem 7 (Non-tree Lipschitz jump $2^{d-1}$: $C_4$, `deg2D3`, $\Theta$) | `Barrier2_StructureAndMonotonicity`: `c4_lipschitz_jump_2`, `deg2D3_lipschitz_jump_3`, `theta_lipschitz_jump_value` | `B2.3` |
| Theorem 8 ($Q_k\square Q_k$ two-team gate imbalance $\delta_{\min}\ge k$) | `Barrier2_StructureAndMonotonicity`: `qk_two_team_imbalance_lb` | `B2.4` |
| Theorem 9(a) (Odd cycles $C_7, C_9$) | `Barrier2_StructureAndMonotonicity`: `c7_mass10_loses`, `c7_mass11_wins` | `B2.5` ($C_7$ & $C_9$) |
| Theorem 9(b)--(c) ($C_5$ superadditivity; $C_4$ & $T_{4,1}$ spanning-tree collapse) | `Barrier2_StructureAndMonotonicity`: `c5_helper_superadd_witness`, `panT41_spanning_tree_collapse` | `B2.6` |
| Theorem 10 (Direct gate dominance, inseparability, $N_{\mathrm{FP}}(k)$) | `Barrier3_WeightsAndLPs`: `gate_delivery_potential_noninc`, `primal_deadlocks_in_conv_Y2`, `nFP_values` | `B3.1` |
| Theorem 11 ($P_3\square K_2$ affine LP; 15-vertex $D_2\square P_3$ naive tensor transfer) | `Barrier3_WeightsAndLPs`: `p3k2_mass8_wins`, `p3k2_mass_eq_8`, `naive_tensor_transfer_all_ones_obstruction`, `d2p3_tensor_transfer_fails` | `B3.2`, `B3.3` (incl. `M_w(1)=7` & 12-pebble zero-`0`-fibre losing check) |
| Theorem 12 (Tree-LP / DAG non-submult.: $Q_3, C_5\square K_2, P_4^2, Q_d$) | `Barrier3_WeightsAndLPs`: `q3_tree_lp_witness_wins`, `c5k2_witness_wins`, `p4Sq_63_loses`, `hypercube_wfl_split_ratio` | `B3.4` |
| Theorem 13 (One-surplus WFL layer barrier) | `Barrier3_WeightsAndLPs`: `one_surplus_wfl_layer_barrier` | `B3.5` |
| Theorem 14 (Single-edge labelled-delivery submodularity failure) | `Barrier4_SubmodAndDeficiency`: `single_edge_not_submodular`, `single_edge_physical_submod_fail` | `B4.1` |
| Theorem 15 ($[0,1]^4$ scalar integer-deficiency incompleteness) | `Barrier4_SubmodAndDeficiency`: `bool4_no_scalar_deficiency_cert`, `bool4_all_mass2_covered` | `B4.2` |
| Theorem 16 (4-vertex star pointwise multiconverter failure) | `Barrier4_SubmodAndDeficiency`: `star4_multiconverter_obstruction` | `B4.3` |
| Theorem 17 ($P_3$ joint demand & polymatroid exchange failures) | `Barrier4_SubmodAndDeficiency`: `p3_joint_demand_failure`, `p3_output_not_polymatroid_exchange` | `B4.4` |
| Theorem 18 ($C_4\square K_3$ convex separation & barycenter collision) | `Barrier4_SubmodAndDeficiency`: `c4k3_barycenter_collision`, `c4k3_h1_not_hv_but_vh` | `B4.5` |
| Theorem 19 ($Q_4\square K_3$ Hall-deficit obstruction) | `Barrier4_SubmodAndDeficiency`: `pair_count_drop_on_empty_guard`, `q4k3_hall_deficit_counts` (arithmetic only; graph witness in Paper T2, Ex. 23) | `B4.6` |
| Theorem 20 (Exponential minimal-point-core lower bound) | `Barrier5_CatalogueAndBlackBox`: `leafStock_hubPotential`, `leafStock_strict_sub_lt`, `no_shared_core_for_distinct_q_stocks`, `point_core_exponential_lb` | `B5.1` |
| Theorem 21 ($K_{3,2}$ relay and merger scalar-potential failures) | `Barrier5_CatalogueAndBlackBox`: `k32_price_5_and_scalar_violations` | `B5.2` |
| Theorem 22 (Black-box odd-2PP oracle $f$ & infinite even-$q$ gaps) | `Barrier5_CatalogueAndBlackBox`: `oracleF_satisfies_all_six_axioms`, `cbb_row1_never_reaches_root0`, `cbb_initial_oracle_stage2_loses`, `blackbox_vhv_even_q_mass_gaps` | `B5.3` |

## Explicit Verification Boundary

* **Kernel-proved in Lean 4.37.1 (`PaperUAudit`):** The exact formal statements named in the table above, with axioms strictly inside `{propext, Classical.choice, Quot.sound}`. Note that `Barrier3` proves the winning traces (`P_3□K_2`, `Q_3`, `C_5□K_2`), the `P_4^2` `63e_{(3,3)}` loss, and the arithmetic `hypercube_wfl_split_ratio`; `Barrier4` proves the arithmetic counts for `Q_4□K_3` (the graph-level trapping witness is in Paper T2, Example 23); and `Barrier5` proves the `K_{3,2}` price-5 witness, numeric comparisons, and even-`q` mass gaps.
* **Independently checked in Python (`package/verify.py`):** Exact replay of the displayed winning traces (with an equivalent 12-move witness in `B1.2`), BFS verification of losing boards (including all 4 mass-8 losers and 715 mass-9 winners on $P_3\cup_{\{2\}}C_3$, all 6,435 mass-8 boards on $L_{13}$ (3,003 root-empty), and $C_9$), brute-force enumeration of $N_{\mathrm{FP}}(1..5)$, $C_4\square K_3$ all-6-matrix stage checks, $C_6\square C_4$ full `HV`/`VH` checks, arithmetic identities for `B1.4`, `B2.4`, and `B3.5`, $Q_4\square K_3$ unique distance-2 guard check, exact $\mathbb{Q}$ primal/dual certificates for the 7-row $P_3\square K_2$ affine LP (`B3.2`), primitive tree-LPs for $K_2, C_4, C_5, Q_3$ (294 rows), $C_5\square K_2$ (1,526 rows) and all 4 embedded rooted-$D_2$ hull restrictions over all 54 losing boards (`B3.4`), exhaustive $K_{3,2}$ relay and merger values over all 126 price-5 boards and 126 terminal stocks per family (`B5.2`), full $9\times 892$ Stage-1 check of $C_{\mathrm{bb}}$ on $C_5(0)$ (`B5.3`), and backward closure plus explicit Farkas-type dual weights for all 11 ($C_5(0)$) and 17 ($H_7(2)$) minimal winning demands under $g_q$ (`B5.4`).
* **Written proofs / external reliance (explicitly flagged in `main.tex`):** The hemisphere potential proof in Theorem 8 (`Barrier2`), the exact mass-9 potential proof for $P_3\cup_{\{2\}}C_3$, the two-line ceiling bound $\rho_1(P_4,0)=5$ in Theorem 12(c) (where $\rho_1(G,r)=1+\max_{C\text{ losing }r}\sum_v\lceil C(v)/2\rceil$), any $Q_d$ odd-split theorem beyond the arithmetic lemma in Theorem 12(d), and the graph-level trapping witness for Theorem 19 (formalized in Paper T2, Example 23, `q4k3_sharpness_witness`).
