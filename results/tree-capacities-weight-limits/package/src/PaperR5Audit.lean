import PaperR5.Basic
import PaperR5.DyadicGap
import PaperR5.FundedCapacity
import PaperR5.TwoRowPrices
import PaperR5.CheapestSubstock

/-!
# Paper R5 Axiom Audit

Prints the exact axiom dependencies of every headline theorem in Paper R5.
All theorems must depend strictly on `{propext, Classical.choice, Quot.sound}`.
-/

-- Operational semantics, reserve cancellation, and rooted trees
#print axioms PaperR5.covers_iff_exists_balanced
#print axioms PaperR5.reserve_cancellation
#print axioms PaperR5.funded_reserve_cancellation
#print axioms PaperR5.covers_mono_graph
#print axioms PaperR5.RootedTree.toSimpleGraph_isTree
#print axioms PaperR5.RootedTree.dist_root_eq_depth
#print axioms PaperR5.RootedTree.covers_root_iff_harvest

-- Theorem 5: Sharp extremal gap of all dyadic tree weight cuts
#print axioms PaperR5.RootedTree.dyadic_cuts_iff_F_eq_zero
#print axioms PaperR5.RootedTree.output_sub_contExcess_le
#print axioms PaperR5.RootedTree.dyadic_gap_upper_bound
#print axioms PaperR5.sharp_dyadic_gap
#print axioms PaperR5.fork_four_vertex_example

-- Theorems 7 & 9: Sharp funded losing capacities and all-root messages
#print axioms PaperR5.RootedTree.subtree_excess_le
#print axioms PaperR5.RootedTree.subtree_excess_attained
#print axioms PaperR5.RootedTree.funded_capacity_winning_baseline
#print axioms PaperR5.RootedTree.funded_capacity_exact
#print axioms PaperR5.RootedTree.total_demand_reconciliation
#print axioms PaperR5.RootedTree.treeM_of_binary
#print axioms PaperR5.RootedTree.treeK_of_binary
#print axioms PaperR5.RootedTree.empty_X_treeW_treeK
#print axioms PaperR5.RootedTree.single_vertex_values
#print axioms PaperR5.RootedTree.exclude_one_sum
#print axioms PaperR5.RootedTree.exclude_one_sup
#print axioms PaperR5.RootedTree.edgeMessages_match_rootedTree

-- Theorem 12: Correlated reserve-tree prices and exact two-row optimization
#print axioms PaperR5.RootedTree.dyadic_harvest_lower_bound
#print axioms PaperR5.RootedTree.reserve_tree_dyadic_ineq
#print axioms PaperR5.RootedTree.ambient_tree_capacity_bound
#print axioms PaperR5.combine_two_rows
#print axioms PaperR5.two_row_optimizer_exact
#print axioms PaperR5.two_row_floor_optimizer_exact
#print axioms PaperR5.two_row_le_single_rows
#print axioms PaperR5.two_row_crossing_strictly_beats_single

-- Theorems 13 & 14: Cheapest winning substock and binary run-length compression
#print axioms PaperR5.prefixSum_sortedMerge_opt
#print axioms PaperR5.exists_split_prefixSum_sortedMerge
#print axioms PaperR5.RootedTree.total_list_length_le_two_mass
#print axioms PaperR5.RootedTree.cheapest_substock_exact
#print axioms PaperR5.expandRuns_runPair
#print axioms PaperR5.RootedTree.exceptional_count_le
#print axioms PaperR5.RootedTree.distinct_values_le
