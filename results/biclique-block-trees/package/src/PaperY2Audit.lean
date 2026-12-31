import PebblingCore
import CompleteBipartiteExact
import GuardedBiclique
import BicliqueBlockTree

/-! Axiom audit for Paper Y2: every main theorem must depend strictly on the
standard Lean axioms `{propext, Classical.choice, Quot.sound}`. -/

#print axioms PaperY2.steps_iff_edgeSupported_integerBalance
#print axioms PaperY2.steps_imply_edgeSupported_balance
#print axioms PaperY2.edgeSupported_balance_imply_steps
#print axioms PaperY2.exists_bounded_allocation_on
#print axioms PaperY2.exists_full_transport

#print axioms PaperY2.CompleteBipartiteExact.countFeasible_iff_aggregateCriterion
#print axioms PaperY2.CompleteBipartiteExact.side_supply
#print axioms PaperY2.CompleteBipartiteExact.selected_steps_imply_aggregateCriterion
#print axioms PaperY2.CompleteBipartiteExact.steps_of_A_bank
#print axioms PaperY2.CompleteBipartiteExact.steps_of_nonnegative_or_negativeA
#print axioms PaperY2.CompleteBipartiteExact.steps_of_nonnegative_or_negativeB
#print axioms PaperY2.CompleteBipartiteExact.selected_steps_iff_aggregateCriterion

#print axioms PaperY2.GuardedBiclique.carry_profile
#print axioms PaperY2.GuardedBiclique.carry_mono_left
#print axioms PaperY2.GuardedBiclique.carry_lipschitz_left
#print axioms PaperY2.GuardedBiclique.carry_le_iff
#print axioms PaperY2.GuardedBiclique.satRad2_guardedReach_upper
#print axioms PaperY2.GuardedBiclique.satRad2_guardedReach_attained
#print axioms PaperY2.GuardedBiclique.satRad2_guardedReach_iff
#print axioms PaperY2.GuardedBiclique.guardedReach_upper
#print axioms PaperY2.GuardedBiclique.guardedReach_attained
#print axioms PaperY2.GuardedBiclique.guardedReach_iff
#print axioms PaperY2.GuardedBiclique.canReachK_iff
#print axioms PaperY2.GuardedBiclique.fan_guarded_losing_upper
#print axioms PaperY2.GuardedBiclique.fan_guarded_losing_sharp

#print axioms PaperY2.BicliqueBlockTree.finiteOptionMax_none_iff
#print axioms PaperY2.BicliqueBlockTree.finiteOptionMax_upper
#print axioms PaperY2.BicliqueBlockTree.finiteOptionMax_attains
#print axioms PaperY2.BicliqueBlockTree.optMaxRange_none_iff
#print axioms PaperY2.BicliqueBlockTree.optMaxRange_some_iff
#print axioms PaperY2.BicliqueBlockTree.vertex_pullback_bounds
#print axioms PaperY2.BicliqueBlockTree.block_pullback_bounds
#print axioms PaperY2.BicliqueBlockTree.child_stock_pullback_bounds
#print axioms PaperY2.BicliqueBlockTree.incTree_flow_upper
#print axioms PaperY2.BicliqueBlockTree.incTree_guardedReach_upper
#print axioms PaperY2.BicliqueBlockTree.losingCapacity_target_zero
#print axioms PaperY2.BicliqueBlockTree.k11Tree_valid
#print axioms PaperY2.BicliqueBlockTree.k11_losingCapacity_some_zero
#print axioms PaperY2.BicliqueBlockTree.k11_losingCapacity_none_pos_target
#print axioms PaperY2.BicliqueBlockTree.some_zero_ne_none
