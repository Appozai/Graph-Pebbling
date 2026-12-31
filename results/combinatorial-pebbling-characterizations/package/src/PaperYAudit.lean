import PebblingCore
import GlobalAndFlow
import ShellsAndFans
import StructureAndBounds

/-!
# PaperYAudit: Axiom Audit for All Flagship Theorems in Paper Y

Every theorem below must depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero custom axioms,
zero `Lean.ofReduceBool` / `native_decide`.
-/

-- PebblingCore
#print axioms PaperY.digraph_deficit_reachability
#print axioms PaperY.digraph_common_reserve_cancel
#print axioms PaperY.exists_acyclic_paying_table
#print axioms PaperY.ball_complement_losing_board

-- GlobalAndFlow
#print axioms PaperY.bipartite_alloc_iff
#print axioms PaperY.bipartite_ecap_alloc_iff
#print axioms PaperY.covers_iff_hall_ineq
#print axioms PaperY.unit_source_parity
#print axioms PaperY.clipped_response_mono
#print axioms PaperY.cor_SC1_singleton_iff
#print axioms PaperY.thm_SC_cut_iff
#print axioms PaperY.joint_cut_iff

-- ShellsAndFans
#print axioms PaperY.fan_two_facet_iff
#print axioms PaperY.path_extra_stock_exact
#print axioms PaperY.weightedSum_ofFn
#print axioms PaperY.backward_demand_iff
#print axioms PaperY.backProg_append
#print axioms PaperY.ancestry_extract_sound
#print axioms PaperY.clipped_shell_potential_step_le
#print axioms PaperY.clipped_shell_potential_necessary
#print axioms PaperY.ordPot_necessary
#print axioms PaperY.payload_class_quotient_max

-- StructureAndBounds
#print axioms PaperY.universal_neighbor_gather_bound
#print axioms PaperY.universal_pile_box
#print axioms PaperY.weak_hom_pushforward_solves
#print axioms PaperY.false_twin_monotone_hull_iff
#print axioms PaperY.weak_comp_count
#print axioms PaperY.false_twin_multiplicity_stars_bars
#print axioms PaperY.dyadic_mass_identity_general
#print axioms PaperY.dyadic_mass_identity_63
#print axioms PaperY.seed_free_mass_bound
#print axioms PaperY.geodesic_rect_22_le_46
#print axioms PaperY.geodesic_rect_22_witness
#print axioms PaperY.geodesic_rect_44_le_26
#print axioms PaperY.geodesic_rect_44_witness
#print axioms PaperY.geodesic_rect_42_le_31
#print axioms PaperY.geodesic_rect_42_witness
#print axioms PaperY.geodesic_rect_24_le_31
#print axioms PaperY.geodesic_rect_24_witness
#print axioms PaperY.p4_grid_two_word_bound
#print axioms PaperY.p4_grid_cap45_le_62
#print axioms PaperY.p4_grid_cap47_le_63
#print axioms PaperY.p4_witness_62_misses_both
#print axioms PaperY.sparse_layer_extra_arcs_bound
#print axioms PaperY.binary_ancestry_layer_le
