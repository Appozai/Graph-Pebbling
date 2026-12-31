import N2Base
import StageWord
import OddTori
import Cylinder
import OddTwoPP
import C5Capacity
import Clipping

/-!
# Audit entry point for Paper N2

Imports all seven Lean 4.37.1 + Mathlib v4.37.1 modules and prints the axiom
footprint of every headline theorem. Every declaration must stay strictly within
`{propext, Classical.choice, Quot.sound}` with zero `sorry`, zero custom axioms,
and zero `native_decide`.
-/

#print axioms PaperN2.StageWord.stage_word_mono
#print axioms PaperN2.StageWord.hvh_c4_margin_two
#print axioms PaperN2.StageWord.hvh_c4_closure_budget
#print axioms PaperN2.StageWord.hvh_star_leaf_budget
#print axioms PaperN2.StageWord.hvh_p3_budget

#print axioms PaperN2.OddTori.three_mul_oddCyclePrice_even
#print axioms PaperN2.OddTori.three_mul_oddCyclePrice_odd
#print axioms PaperN2.OddTori.cycle_first_sufficient
#print axioms PaperN2.OddTori.oddCyclePrice_ge_linear
#print axioms PaperN2.OddTori.odd_torus_long_two_stage
#print axioms PaperN2.OddTori.c5_c11_swap_check
#print axioms PaperN2.OddTori.c5_even_long_two_stage
#print axioms PaperN2.OddTori.c3_c9_fixed_order
#print axioms PaperN2.OddTori.c3_odd2pp_sweep
#print axioms PaperN2.OddTori.five_small_odd_torus_thresholds

#print axioms PaperN2.Cylinder.regime2_exact
#print axioms PaperN2.Cylinder.fSplit_le_phiUpper
#print axioms PaperN2.Cylinder.phi_potential_harvest_bound
#print axioms PaperN2.Cylinder.binary_skip_cost
#print axioms PaperN2.Cylinder.m3_apex_obstruction_exact
#print axioms PaperN2.Cylinder.c2k_k2_barrier_margin
#print axioms PaperN2.Cylinder.cylinder_m_ge4_cost_lt_p
#print axioms PaperN2.Cylinder.cylinder_3side_margin_m6
#print axioms PaperN2.Cylinder.cylinder_3side_margin_ge7
#print axioms PaperN2.Cylinder.grid_3side_margin_d2
#print axioms PaperN2.Cylinder.grid_3side_margin_ge4

#print axioms PaperN2.OddTwoPP.reach_o2pp
#print axioms PaperN2.OddTwoPP.reach_losing
#print axioms PaperN2.OddTwoPP.reach_two_pp
#print axioms PaperN2.OddTwoPP.k2_prism_o2pp
#print axioms PaperN2.OddTwoPP.univ_root_o2pp
#print axioms PaperN2.OddTwoPP.o2pp_leaf_peel_arith
#print axioms PaperN2.OddTwoPP.star_petal_cost_le
#print axioms PaperN2.OddTwoPP.c4_petal_cost_le
#print axioms PaperN2.OddTwoPP.odd2pp_mono_graph

#print axioms PaperN2.C5Capacity.c5_mass_law
#print axioms PaperN2.C5Capacity.c5_higher_odd2pp
#print axioms PaperN2.C5Capacity.c5_odd2pp_sharp
#print axioms PaperN2.C5Capacity.c5_root_column_capacity
#print axioms PaperN2.C5Capacity.w0_c5_properties
#print axioms PaperN2.C5Capacity.w0_c5_covers_all_mass5
#print axioms PaperN2.C5Capacity.not_w0_c5_implies_losing_bounds

#print axioms PaperN2.Clipping.mSharp_component_sum
#print axioms PaperN2.Clipping.bk_sharp_bound
#print axioms PaperN2.Clipping.self_covered_cutoff_eq_two
#print axioms PaperN2.Clipping.near_full_type_cutoff_le_five
#print axioms PaperN2.Clipping.comp_max_le_sum
#print axioms PaperN2.Clipping.sharp_bounds_table
