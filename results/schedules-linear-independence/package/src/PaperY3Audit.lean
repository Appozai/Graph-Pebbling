import PaperY3.Basic
import PaperY3.Interface
import PaperY3.JumpOperators
import PaperY3.GrowthUpper
import PaperY3.PolynomialGrowth
import PaperY3.Witnesses

/-!
# Audit Entry Point for Paper Y3

Imports every module of Paper Y3 and prints the exact axiom dependencies of
every headline theorem, corollary, lemma, and concrete witness.
-/

#print axioms PaperY3.execMoves_some_iff_prefixRequirement
#print axioms PaperY3.execMoves_eq_some_iff
#print axioms PaperY3.programSucceeds_iff_leastTraceRequirement
#print axioms PaperY3.prefixRequirement_unique_minimal
#print axioms PaperY3.scheduleInterface_append
#print axioms PaperY3.scheduleInterface_associative
#print axioms PaperY3.repeatedEdge_interface
#print axioms PaperY3.execMoves_add_reserve
#print axioms PaperY3.safe_schedule_replacement
#print axioms PaperY3.observational_equivalence_iff_interface_eq
#print axioms PaperY3.leastTraceRequirement_eq_backwardDemand
#print axioms PaperY3.prefixRequirement_eq_backwardDemand_zero

#print axioms PaperY3.basisVec_zero_ne_zero
#print axioms PaperY3.compJumpOp_append
#print axioms PaperY3.compJumpOp_execMoves_some
#print axioms PaperY3.compJumpOp_execMoves_none
#print axioms PaperY3.compJumpOp_eq_interfaceOp
#print axioms PaperY3.interfaceOp_linearIndependent
#print axioms PaperY3.interfaceSum_eq_iff
#print axioms PaperY3.first_cutoff_linearComb
#print axioms PaperY3.sharp_two_schedule_cutoff
#print axioms PaperY3.reconCoeff_eq
#print axioms PaperY3.schedAlgebra_eq_span_schedules

#print axioms PaperY3.edgeless_growthCount_zero
#print axioms PaperY3.edgeless_growthCount_pos
#print axioms PaperY3.edgeless_finrank_schedAlgebra
#print axioms PaperY3.growthCount_le_poly
#print axioms PaperY3.finrank_schedAlgebra_le_poly
#print axioms PaperY3.altPad_residual_le_one
#print axioms PaperY3.altPad_padding_injective
#print axioms PaperY3.growthCount_lower_bound
#print axioms PaperY3.finrank_schedAlgebra_lower_bound

#print axioms PaperY3.sameIf_ne
#print axioms PaperY3.sameIf_interface_eq
#print axioms PaperY3.sameIf_obs_eq
#print axioms PaperY3.sameShift_delta_eq
#print axioms PaperY3.sameShift_interface_ne
#print axioms PaperY3.sameShift_vanish_at_3
#print axioms PaperY3.sameShift_separated_at_4
#print axioms PaperY3.nonedge_move_fails
#print axioms PaperY3.fixed_stage_reserve_cancellation_counterexample
