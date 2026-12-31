import PaperL3.Basic
import PaperL3.Acyclic
import PaperL3.Provenance
import PaperL3.Cost
import PaperL3.Outpost
import PaperL3.ConditionE
import PaperL3.Corollaries

/-!
# Axiom audit for Paper L3

Prints the exact axiom dependencies of every headline definition and theorem.
All results must depend only on `{propext, Classical.choice, Quot.sound}`.
-/

#print axioms PaperL3.sourceDeletedGraph
#print axioms PaperL3.sourceDeletedGraph_adj_iff
#print axioms PaperL3.helperStock_eq_of_adj
#print axioms PaperL3.helperStock_eq_zero_of_not_adj
#print axioms PaperL3.helperStock_coordinate
#print axioms PaperL3.supported_stock_decomposition
#print axioms PaperL3.unitDemand_is_minimal
#print axioms PaperL3.exists_minimal_demand_below

#print axioms PaperL3.Acyclic.exists_acyclic_subprogram
#print axioms PaperL3.Acyclic.realize_acyclic_program
#print axioms PaperL3.Acyclic.Steps.exists_acyclic_count_witness

#print axioms PaperL3.Provenance.exists_supported_cherry
#print axioms PaperL3.Provenance.origin_transGen_of_noninitial
#print axioms PaperL3.Provenance.source_dispatch_in_acyclic_root_tree_impossible
#print axioms PaperL3.Provenance.tokenTree_reachable
#print axioms PaperL3.Provenance.Reachable.exists_acyclic_targetTree

#print axioms PaperL3.Cost.localCost_lower
#print axioms PaperL3.Cost.localCost_at_capacity
#print axioms PaperL3.Cost.localCost_minimum
#print axioms PaperL3.Cost.sum_minimum_le_sum_cost
#print axioms PaperL3.Cost.sum_minimum_attained
#print axioms PaperL3.Cost.minimumValue_eq_conditionE_term
#print axioms PaperL3.Cost.conditionE_integer_from_star_schedule
#print axioms PaperL3.Cost.conditionE_nat_iff_int

#print axioms PaperL3.Outpost.donor_collect_finset
#print axioms PaperL3.Outpost.deficit_dispatch_finset
#print axioms PaperL3.Outpost.conditionE_sufficiency_unrestricted

#print axioms PaperL3.ConditionE.treeStock_sourceLeafCount
#print axioms PaperL3.ConditionE.source_tree_count_balance
#print axioms PaperL3.ConditionE.no_sourceDispatch_in_acyclic_tree
#print axioms PaperL3.ConditionE.sourceArrivalCount_eq_one_of_acyclic_root_fire
#print axioms PaperL3.ConditionE.exists_supported_arrival_cherry
#print axioms PaperL3.ConditionE.exists_cutTree_with_arrivalCredits
#print axioms PaperL3.ConditionE.ordinary_winner_cut_budget
#print axioms PaperL3.ConditionE.ordinary_winner_minimal_neighborhood_conditionE
#print axioms PaperL3.ConditionE.ordinary_winner_iff_minimal_neighborhood_conditionE
#print axioms PaperL3.ConditionE.ordinary_winner_iff_minimal_neighborhood_conditionE_int

#print axioms PaperL3.Corollaries.ordinary_winner_iff_sourceDeleted_demand_conditionE
#print axioms PaperL3.Corollaries.conditionE_no_surplus_budget
#print axioms PaperL3.Corollaries.surplus_credit_even_plus_one
#print axioms PaperL3.Corollaries.adjacent_target_unitDemand_minimal
#print axioms PaperL3.Corollaries.adjacent_target_unitDemand_sufficient
#print axioms PaperL3.Corollaries.pendant_adjacent_target_iff
#print axioms PaperL3.Corollaries.reachable_potential_lower
#print axioms PaperL3.Corollaries.triangle_adjacent_other_minimal_demand
#print axioms PaperL3.Corollaries.p3_adjacent_counterexample_outside_closed_nbhd
#print axioms PaperL3.Corollaries.p4_counterexample_outside_closed_nbhd
#print axioms PaperL3.Corollaries.p4_synergistic_counterexample
#print axioms PaperL3.Corollaries.c4_multi_neighbor_example
