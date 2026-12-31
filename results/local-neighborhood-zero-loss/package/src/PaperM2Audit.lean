import PebblingDefs
import AffineAndSupport
import PhiAndBallLift
import TreeAndModular
import Ecc2PrismsAndPi2

/-!
# Audit File for Paper M2

This module imports all headline Lean 4.37.1 + Mathlib v4.37.1 modules for
Paper M2 ("Local Neighborhoods, All-Multiplicity Bounds, and Zero-Loss Transfers")
and reports `#print axioms` for every main theorem.
-/

#print axioms PaperM2.optimal_affine_loss
#print axioms PaperM2.affine_bound_of_cheapFree_mass_le
#print axioms PaperM2.twoPP_implies_tPP
#print axioms PaperM2.twoPP_implies_tPP_ceilMass
#print axioms PaperM2.universal_piece_excess
#print axioms PaperM2.all_odd_extraction_iff
#print axioms PaperM2.phi_conservation_law
#print axioms PaperM2.nested_cut_loss_ge_two_pow
#print axioms PaperM2.ball_complement_lower_bound
#print axioms PaperM2.exact_losing_two_split_iff
#print axioms PaperM2.exists_ancTree_of_canDeliver
#print axioms PaperM2.modular_ball_lift
#print axioms PaperM2.modular_ball_lift_iff
#print axioms PaperM2.five_to_seven_lift
#print axioms PaperM2.tree_mass_surplus_le_two
#print axioms PaperM2.path_mass_surplus_all_h
#print axioms PaperM2.ecc2_pi2_bound
#print axioms PaperM2.ecc2_unique_gate_affine
#print axioms PaperM2.five_nonneighbors_ecc2_affine
#print axioms PaperM2.prism_le_two_pi_of_odd2PP
