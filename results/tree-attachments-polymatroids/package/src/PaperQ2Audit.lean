import TreeAttachments
import StripsAndSlices
import GalePolymatroid
import FactorDemandAndSigned

-- Paper Q2 Formal Audit Entry Point
-- All theorems strictly use standard Lean axioms {propext, Classical.choice, Quot.sound}.

-- Module 1: TreeAttachments
#print axioms PaperQ2.TreeAttachments.RTree.wt_parent_ge_two_child
#print axioms PaperQ2.TreeAttachments.TStock.fullOne_harvest
#print axioms PaperQ2.TreeAttachments.forward_move_harvest_eq
#print axioms PaperQ2.TreeAttachments.reverse_move_harvest_le
#print axioms PaperQ2.TreeAttachments.forward_move_wmass_le
#print axioms PaperQ2.TreeAttachments.TStock.mass_le_descK_add_wt_mul_harvest
#print axioms PaperQ2.TreeAttachments.pendant_tree_price_upper
#print axioms PaperQ2.TreeAttachments.pendant_tree_price_exact
#print axioms PaperQ2.TreeAttachments.singleton_attachment_recovers_core
#print axioms PaperQ2.TreeAttachments.deepest_level_deletion_identity
#print axioms PaperQ2.TreeAttachments.s1_multi_hit_induction
#print axioms PaperQ2.TreeAttachments.odd2pp_multi_hit_from_zero
#print axioms PaperQ2.TreeAttachments.extension_property_weighted_identity
#print axioms PaperQ2.TreeAttachments.extension_failure_three_gate_gap
#print axioms PaperQ2.TreeAttachments.odd2pp_excess_step
#print axioms PaperQ2.TreeAttachments.odd2pp_product_lifting
#print axioms PaperQ2.TreeAttachments.odd2pp_preserved_under_attachments

-- Module 2: StripsAndSlices
#print axioms PaperQ2.StripsAndSlices.weighted_inter_lower_bound
#print axioms PaperQ2.StripsAndSlices.tree_strip_matching_induction
#print axioms PaperQ2.StripsAndSlices.tree_strip_matching_wins
#print axioms PaperQ2.StripsAndSlices.first_threshold_deficit_budget
#print axioms PaperQ2.StripsAndSlices.root_wedge_strip_transfer
#print axioms PaperQ2.StripsAndSlices.strip_equivalence_padding
#print axioms PaperQ2.StripsAndSlices.c4_online_packet_obstruction
#print axioms PaperQ2.StripsAndSlices.slice_surplus_decomp
#print axioms PaperQ2.StripsAndSlices.slice_endpoint_shift
#print axioms PaperQ2.StripsAndSlices.slice_length_bound
#print axioms PaperQ2.StripsAndSlices.slice_packing_bound
#print axioms PaperQ2.StripsAndSlices.bipartite_eq14
#print axioms PaperQ2.StripsAndSlices.bipartite_eq12_from_excess
#print axioms PaperQ2.StripsAndSlices.bipartite_eq15
#print axioms PaperQ2.StripsAndSlices.diamond_dag_all_r
#print axioms PaperQ2.StripsAndSlices.diamond_dag_sharp_r2
#print axioms PaperQ2.StripsAndSlices.bridged_dag_bound
#print axioms PaperQ2.StripsAndSlices.twin_antipode_bound

-- Module 3: GalePolymatroid
#print axioms PaperQ2.GalePolymatroid.insideOddBdry_submodular
#print axioms PaperQ2.GalePolymatroid.rawGaleCut_submodular
#print axioms PaperQ2.GalePolymatroid.rawGaleCut_univ
#print axioms PaperQ2.GalePolymatroid.rawGaleCut_empty
#print axioms PaperQ2.GalePolymatroid.galeRank_le_of_superset
#print axioms PaperQ2.GalePolymatroid.galeRank_le_raw
#print axioms PaperQ2.GalePolymatroid.exists_galeRank_attainer
#print axioms PaperQ2.GalePolymatroid.galeRank_mono
#print axioms PaperQ2.GalePolymatroid.galeRank_submodular
#print axioms PaperQ2.GalePolymatroid.galeRank_univ
#print axioms PaperQ2.GalePolymatroid.base_polytope_eq_raw
#print axioms PaperQ2.GalePolymatroid.zlFlow_mem_basePolytope
#print axioms PaperQ2.GalePolymatroid.rawGaleCut_disjoint_no_edges
#print axioms PaperQ2.GalePolymatroid.rawGaleCut_not_monotone_K2
#print axioms PaperQ2.GalePolymatroid.rawGaleCut_greedy_fails_P3
#print axioms PaperQ2.GalePolymatroid.fixed_level_potential_bound
#print axioms PaperQ2.GalePolymatroid.unrestricted_chain_collapses

-- Module 4: FactorDemandAndSigned
#print axioms PaperQ2.FactorDemandAndSigned.p3_two_crossing_not_polymatroid
#print axioms PaperQ2.FactorDemandAndSigned.factor_demand_capacity_iff
#print axioms PaperQ2.FactorDemandAndSigned.k2_sq_k2_capacity_eq_three
#print axioms PaperQ2.FactorDemandAndSigned.signed_transfer_product_iff
#print axioms PaperQ2.FactorDemandAndSigned.signed_vh_exact_iff
#print axioms PaperQ2.FactorDemandAndSigned.signed_cut_fiber_gluing
#print axioms PaperQ2.FactorDemandAndSigned.universal_root_barrier_margin
#print axioms PaperQ2.FactorDemandAndSigned.universal_root_pair_margin_two
