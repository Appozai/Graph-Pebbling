# Proof Map — Source Elimination and Neighborhood-Supported Pebbling (Paper L3)

This document maps every mathematical claim in `main.tex` to its standalone Lean 4.37.1 + Mathlib v4.37.1 formalization under `package/src/` and its exact verification check in `package/verify.py`.

## Toolchain & Package Pins
- Lean toolchain: `leanprover/lean4:v4.37.1`
- Mathlib revision: `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- Library modules: `PaperL3.Basic`, `PaperL3.Acyclic`, `PaperL3.Provenance`, `PaperL3.Cost`, `PaperL3.Outpost`, `PaperL3.ConditionE`, `PaperL3.Corollaries`
- Audit module: `PaperL3Audit` (checks `#print axioms` for all headline declarations; strictly `{propext, Classical.choice, Quot.sound}`, zero `sorry`, zero custom axioms, zero `native_decide`)

## Exact Definition Correspondence
| Paper concept | Lean declaration | File |
|---|---|---|
| Configuration $C\colon V\to\mathbb{Z}_{\ge 0}$ | `PaperL3.Config` | `Basic.lean` |
| Legal move & finite execution | `PaperL3.PebblingStep`, `PaperL3.Steps`, `PaperL3.MoveTrace` | `Basic.lean` |
| Reachability $C\leadsto_G r$ | `PaperL3.Reachable` / `PaperL3.CanReachK` | `Basic.lean` |
| Source-deleted graph $G-E(z)$ (all edges incident to $z$ deleted, all vertices incl. $r$ retained) | `PaperL3.sourceDeletedGraph`, `sourceDeletedGraph_adj_iff` | `Basic.lean` |
| Closed-neighborhood initial stock $\operatorname{supp}(C)\subseteq N[z]$ | `PaperL3.SupportedOnClosedNbhd` | `Basic.lean` |
| Helper restriction to $N(z)$ | `PaperL3.helperStock`, `helperStock_coordinate`, `supported_stock_decomposition` | `Basic.lean` |
| Componentwise-minimal winning demand | `PaperL3.IsMinimalDemand`, `unitDemand_is_minimal`, `exists_minimal_demand_below` | `Basic.lean` |

## Theorem-to-Lean Map
| Paper result | Lean declaration(s) | File |
|---|---|---|
| Lemma 2 (Acyclic count witness) | `exists_acyclic_subprogram`, `realize_acyclic_program`, `Steps.exists_acyclic_count_witness` | `Acyclic.lean` |
| Lemma 3(a) (Cherry lemma) | `exists_cherry_or_leaf`, `cherry_stock_lower_bound`, `exists_supported_cherry` | `Provenance.lean` |
| Lemma 3(b) (Acyclic target-tree extraction) | `Reachable.exists_acyclic_targetTree` | `Provenance.lean` |
| Lemma 3(c) (Tree executability) | `tokenTree_reachable` | `Provenance.lean` |
| Equation (2) (Source conservation) | `treeStock_sourceLeafCount`, `source_tree_count_balance` | `ConditionE.lean` |
| Lemma 4 (Tree cutting + disjoint arrival credits) | `no_sourceDispatch_in_acyclic_tree`, `sourceArrivalCount_eq_one_of_acyclic_root_fire`, `exists_supported_arrival_cherry`, `exists_cutTree_with_arrivalCredits` | `ConditionE.lean` |
| Lemma 5 (Separable integer minimization) | `localCost_lower`, `localCost_at_capacity`, `localCost_minimum`, `sum_minimum_le_sum_cost`, `sum_minimum_attained`, `minimumValue_eq_conditionE_term`, `conditionE_integer_from_star_schedule`, `conditionE_nat_iff_int` | `Cost.lean` |
| Exposed cut budget | `ordinary_winner_cut_budget` | `ConditionE.lean` |
| **Theorem 1 (Condition E, `ℕ` & `ℤ` forms)** | `ordinary_winner_minimal_neighborhood_conditionE`, `ordinary_winner_iff_minimal_neighborhood_conditionE`, `ordinary_winner_iff_minimal_neighborhood_conditionE_int` | `ConditionE.lean` |
| Corollary 6(a) (Unconditional sufficiency) | `donor_collect_finset`, `deficit_dispatch_finset`, `conditionE_sufficiency_unrestricted` | `Outpost.lean` |
| Corollary 6(b) (Non-minimal variant) | `ordinary_winner_iff_sourceDeleted_demand_conditionE` | `Corollaries.lean` |
| Corollary 6(c) (Surplus-free & odd-surplus rules) | `conditionE_no_surplus_budget`, `surplus_credit_even_plus_one` | `Corollaries.lean` |
| Corollary 7(a) (Adjacent target $r\in N(z)$ sufficiency) | `adjacent_target_unitDemand_minimal`, `adjacent_target_unitDemand_sufficient` | `Corollaries.lean` |
| Corollary 7(b) (Pendant neighbor exact iff) | `pendant_adjacent_target_iff` | `Corollaries.lean` |
| Corollary 7(c) (Non-pendant $K_3$ witness) | `triangle_adjacent_other_minimal_demand` | `Corollaries.lean` |
| Proposition 8(a) ($P_4$ minimal counterexample) | `p4_counterexample_outside_closed_nbhd` | `Corollaries.lean` |
| Proposition 8(b) ($P_4$ synergistic counterexample) | `p4_synergistic_counterexample` | `Corollaries.lean` |
| Proposition 8(c) ($P_3$ adjacent counterexample) | `p3_adjacent_counterexample_outside_closed_nbhd` | `Corollaries.lean` |
| Multi-neighbor separation ($C_4$) | `c4_multi_neighbor_example` | `Corollaries.lean` |

## Scope Guardrails
1. $\operatorname{supp}(C)\subseteq N[z]$ restricts **only the initial stock**; arbitrary legal plays may freely visit vertices in $V\setminus N[z]$.
2. Configurations with positive initial stock outside $N[z]$ are strictly outside the equivalence (necessity fails on $P_4$ and $P_3$, while sufficiency persists unconditionally via reserve monotonicity).
3. Adjacent targets $r\in N(z)$ are handled uniformly under `sourceDeletedGraph G z`, which removes all edges incident to $z$ while retaining vertex $r$.
4. Exhaustive exact BFS vs. Condition E verification (`package/verify.py`, guarded against `python3 -O`) checks 986 closed-neighborhood configurations across 13 graph/source/target instances (including the genuine pendant $P_3(1,0)$ and the cooperative 5-vertex banner graph with minimal demand $2e_1+2e_3$) with 0 mismatches.
