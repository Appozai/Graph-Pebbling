import PebblingCore
import Barrier1_OrdersAndStages
import Barrier2_StructureAndMonotonicity
import Barrier3_WeightsAndLPs
import Barrier4_SubmodAndDeficiency
import Barrier5_CatalogueAndBlackBox

/-!
# Paper U Axiom Audit

Prints the exact axiom dependencies of every main theorem in Paper U.
Every theorem must rely solely on `{propext, Classical.choice, Quot.sound}`
with zero `sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool`.
-/

-- Core infrastructure
#print axioms PaperU.execTrace_reach
#print axioms PaperU.covers_of_trace
#print axioms PaperU.potential_nonincreasing
#print axioms PaperU.potential_no_covers
#print axioms PaperU.mass_fireMove
#print axioms PaperU.reach_implies_balance
#print axioms PaperU.covers_implies_balance

-- Barrier Class 1: Move-Order, Reserve-Disposal & Stage-Schedule
#print axioms PaperU.Barrier1.k2_reserve_le
#print axioms PaperU.Barrier1.k2_orig_coversHV
#print axioms PaperU.Barrier1.k2_reduced_coversVH
#print axioms PaperU.Barrier1.k2_reduced_not_coversHV
#print axioms PaperU.Barrier1.p3Sq_not_coversHV
#print axioms PaperU.Barrier1.p3Sq_not_coversVH
#print axioms PaperU.Barrier1.p3Sq_covers_unrestricted
#print axioms PaperU.Barrier1.c4Sq_not_coversHV
#print axioms PaperU.Barrier1.c4Sq_not_coversVH
#print axioms PaperU.Barrier1.c4Sq_covers_unrestricted
#print axioms PaperU.Barrier1.c32_coversHV
#print axioms PaperU.Barrier1.c32_coversVH
#print axioms PaperU.Barrier1.restricted_single_row_deficit
#print axioms PaperU.Barrier1.pdSq_reserve_discard_deficit
#print axioms PaperU.Barrier1.c4_all_five_packets_fail_chosen_endings
#print axioms PaperU.Barrier1.c4_end1_max_packet_bound
#print axioms PaperU.Barrier1.p3Cut_B1_not_solves
#print axioms PaperU.Barrier1.p3Cut_full_solves

-- Barrier Class 2: Structural, Monotonicity & Cut-Vertex Credit
#print axioms PaperU.Barrier2.p3uC3_mass8_loses
#print axioms PaperU.Barrier2.p3uC3_mass9_wins
#print axioms PaperU.Barrier2.p3uC3_naive_vs_exact
#print axioms PaperU.Barrier2.T_L13_le_L13
#print axioms PaperU.Barrier2.l13SL_mass_supp
#print axioms PaperU.Barrier2.l13SL_solves_one
#print axioms PaperU.Barrier2.l13SL_not_covers_two
#print axioms PaperU.Barrier2.c4_lipschitz_jump_2
#print axioms PaperU.Barrier2.deg2D3_lipschitz_jump_3
#print axioms PaperU.Barrier2.theta_lipschitz_jump_value
#print axioms PaperU.Barrier2.qk_two_team_imbalance_lb
#print axioms PaperU.Barrier2.c7_mass10_loses
#print axioms PaperU.Barrier2.c7_mass11_wins
#print axioms PaperU.Barrier2.c5_helper_superadd_witness
#print axioms PaperU.Barrier2.panT41_spanning_tree_collapse

-- Barrier Class 3: Weight-Function, Tree-LP & Linear/Affine Relaxation
#print axioms PaperU.Barrier3.gate_delivery_potential_noninc
#print axioms PaperU.Barrier3.primal_deadlocks_in_conv_Y2
#print axioms PaperU.Barrier3.nFP_values
#print axioms PaperU.Barrier3.p3k2_mass8_wins
#print axioms PaperU.Barrier3.p3k2_mass_eq_8
#print axioms PaperU.Barrier3.naive_tensor_transfer_all_ones_obstruction
#print axioms PaperU.Barrier3.d2p3_tensor_transfer_fails
#print axioms PaperU.Barrier3.q3_tree_lp_witness_wins
#print axioms PaperU.Barrier3.c5k2_witness_wins
#print axioms PaperU.Barrier3.p4Sq_63_loses
#print axioms PaperU.Barrier3.hypercube_wfl_split_ratio
#print axioms PaperU.Barrier3.one_surplus_wfl_layer_barrier

-- Barrier Class 4: Submodularity, Polymatroid & Additive-Deficiency
#print axioms PaperU.Barrier4.single_edge_not_submodular
#print axioms PaperU.Barrier4.single_edge_physical_submod_fail
#print axioms PaperU.Barrier4.bool4_no_scalar_deficiency_cert
#print axioms PaperU.Barrier4.bool4_all_mass2_covered
#print axioms PaperU.Barrier4.star4_multiconverter_obstruction
#print axioms PaperU.Barrier4.p3_joint_demand_failure
#print axioms PaperU.Barrier4.p3_output_not_polymatroid_exchange
#print axioms PaperU.Barrier4.c4k3_barycenter_collision
#print axioms PaperU.Barrier4.c4k3_h1_not_hv_but_vh
#print axioms PaperU.Barrier4.pair_count_drop_on_empty_guard
#print axioms PaperU.Barrier4.q4k3_hall_deficit_counts

-- Barrier Class 5: Catalogue-Complexity & Black-Box Transfer
#print axioms PaperU.Barrier5.leafStock_hubPotential
#print axioms PaperU.Barrier5.leafStock_strict_sub_lt
#print axioms PaperU.Barrier5.no_shared_core_for_distinct_q_stocks
#print axioms PaperU.Barrier5.point_core_exponential_lb
#print axioms PaperU.Barrier5.k32_price_5_and_scalar_violations
#print axioms PaperU.Barrier5.oracleF_satisfies_all_six_axioms
#print axioms PaperU.Barrier5.cbb_row1_never_reaches_root0
#print axioms PaperU.Barrier5.cbb_initial_oracle_stage2_loses
#print axioms PaperU.Barrier5.blackbox_vhv_even_q_mass_gaps
