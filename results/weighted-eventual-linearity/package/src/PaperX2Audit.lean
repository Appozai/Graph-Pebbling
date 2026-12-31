import WeightedOnset
import PaperX2Examples

/-!
# Audit Manifest for Paper X2

This module prints the axiom dependencies of every main theorem and
supporting result claimed in "Explicit Eventual Linearity in Edge-Weighted
Graph Pebbling". Every declaration must depend strictly on the standard
Lean kernel axioms `{propext, Classical.choice, Quot.sound}`.
-/

#print axioms WeightedPebbling.delivers_sub_one_of_add_unit
#print axioms WeightedPebbling.delivers_cost
#print axioms WeightedPebbling.sum_div_cost_le_mu
#print axioms WeightedPebbling.mass_le_R_root_mul_mu_add
#print axioms WeightedPebbling.delivers_of_mass_ge
#print axioms WeightedPebbling.not_delivers_pile
#print axioms WeightedPebbling.piRoot_ge_mul_R_root
#print axioms WeightedPebbling.piRoot_le_window
#print axioms WeightedPebbling.piGlob_ge_mul_R_glob

#print axioms WeightedPebbling.exists_acyclic_table
#print axioms WeightedPebbling.solves_of_acyclic_pays
#print axioms WeightedPebbling.ceilDiv_ceilDiv
#print axioms WeightedPebbling.mu_add_cost_eq
#print axioms WeightedPebbling.mu_add_mul_cost_eq

#print axioms WeightedPebbling.reduceBoard_isResidual
#print axioms WeightedPebbling.mu_eq_mu_reduceBoard_add
#print axioms WeightedPebbling.mu_lt_Aparam_of_isResidual
#print axioms WeightedPebbling.piRoot_eq_finite_residual
#print axioms WeightedPebbling.rooted_eventual_linear
#print axioms WeightedPebbling.rooted_persistent_witness
#print axioms WeightedPebbling.global_eventual_linear
#print axioms WeightedPebbling.global_persistent_witness
#print axioms WeightedPebbling.one_vertex_price

#print axioms WeightedPebbling.Examples.K1_summary
#print axioms WeightedPebbling.Examples.K2_R_glob
#print axioms WeightedPebbling.Examples.K2_piRoot_exact
#print axioms WeightedPebbling.Examples.K2_piGlob_exact
#print axioms WeightedPebbling.Examples.K3Shortcut_cost_0_2
#print axioms WeightedPebbling.Examples.P3_23_R_roots
