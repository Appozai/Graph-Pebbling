import ParameterRanges
import OddGraphBarriers

/-! ### Axiom Audit for Paper J2: Class 0 Kneser Graphs Beyond Diameter Three -/

-- Foundation & Kneser diameter bounds (PebblingBasic)
#print axioms PaperJ2.kneserV_card
#print axioms PaperJ2.kneser_outside_step
#print axioms PaperJ2.kneser_walk_outside_bound
#print axioms PaperJ2.kneser_diam_gt_4_of_ge
#print axioms PaperJ2.kneser_unbounded_dist
#print axioms PaperJ2.singleton_misses
#print axioms PaperJ2.mass_decomp_of_miss

-- Discrete rounding & telescoping (BatchRounding)
#print axioms PaperJ2.Batching.rounding
#print axioms PaperJ2.Batching.legal_rounding
#print axioms PaperJ2.Batching.aggregate
#print axioms PaperJ2.Batching.unfold_levels
#print axioms PaperJ2.Batching.level_bound
#print axioms PaperJ2.Batching.order_control
#print axioms PaperJ2.Batching.order_control_weighted

-- Gate groups, local bound, intermediate bridge & double counting (KneserShells)
#print axioms PaperJ2.Shells.partners_card
#print axioms PaperJ2.Shells.two_DCount_le_dCount
#print axioms PaperJ2.Shells.group_local_bound
#print axioms PaperJ2.Shells.inter_bridge
#print axioms PaperJ2.Shells.group_compare_bound
#print axioms PaperJ2.Shells.inter_multiplicity
#print axioms PaperJ2.Shells.sum_links_stock
#print axioms PaperJ2.Shells.sum_groups_eq
#print axioms PaperJ2.Shells.sum_links_even_inter

-- Multilevel shell routing theorem (LayerRouting)
#print axioms PaperJ2.Routing.low_dest_binom_ge
#print axioms PaperJ2.Routing.high_dest_binom_ge
#print axioms PaperJ2.Routing.table_classify
#print axioms PaperJ2.Routing.eligToward_disjoint
#print axioms PaperJ2.Routing.isInter_not_elig
#print axioms PaperJ2.Routing.elig_both_sides_count
#print axioms PaperJ2.Routing.elig_direct_both_sides_ge
#print axioms PaperJ2.Routing.recipient_multiplicity
#print axioms PaperJ2.Routing.low_enough_dests
#print axioms PaperJ2.Routing.high_enough_dests
#print axioms PaperJ2.Routing.level0_to_group
#print axioms PaperJ2.Routing.layer_route_class_zero

-- Uniform s ≥ 3 parameter range (ParameterRanges)
#print axioms PaperJ2.Ranges.two_pow_choose_le
#print axioms PaperJ2.Ranges.pow_le_choose_mul_succ
#print axioms PaperJ2.Ranges.condOne_of_s_ge_3
#print axioms PaperJ2.Ranges.kneser_class_zero_s3_main

-- Odd-graph unconditional & conditional barriers (OddGraphBarriers)
#print axioms PaperJ2.OddBarriers.central_binom_sq
#print axioms PaperJ2.OddBarriers.spare_bin
#print axioms PaperJ2.OddBarriers.central_fee
#print axioms PaperJ2.OddBarriers.orbit_fee
#print axioms PaperJ2.OddBarriers.odd_graph_thin
#print axioms PaperJ2.OddBarriers.odd_graph_degree
#print axioms PaperJ2.OddBarriers.odd_many_pairs_of_orbit
#print axioms PaperJ2.OddBarriers.odd_select_gate_and_two_pairs
#print axioms PaperJ2.OddBarriers.odd_clean_channel_exists
