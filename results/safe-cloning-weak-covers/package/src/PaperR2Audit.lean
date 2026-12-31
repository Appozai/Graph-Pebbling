import PebblingBase
import SafeClone
import Pyramids
import DiamTwo
import WeakCoverBlowups

/-! # Paper R2 Axiom Audit

Every headline theorem proved in Lean 4.37.1 + Mathlib v4.37.1 is audited below.
All axioms must lie strictly within `{propext, Classical.choice, Quot.sound}`.
-/

#print axioms PaperR2.WeakHom.pebbling_le
#print axioms PaperR2.false_twin_flow_equiv
#print axioms PaperR2.liftRegionAvoid_avoids
#print axioms PaperR2.hitting_set_lower_bound
#print axioms PaperR2.root_region_killing
#print axioms PaperR2.reachable_excess_bound
#print axioms PaperR2.lp_reach_class0_collapse
#print axioms PaperR2.pairwise_comp_inter
#print axioms PaperR2.antipode_singleton_fibre
#print axioms PaperR2.single_pyramid_cap
#print axioms PaperR2.single_pyramid_extremal_safe
#print axioms PaperR2.g13_avoiders_structural
#print axioms PaperR2.g13_prime_cov_ge_15
#print axioms PaperR2.pyramid_matching_upper_bound
#print axioms PaperR2.factor_critical_covers_all
#print axioms PaperR2.diam_two_pile_bound
#print axioms PaperR2.diam_two_counting_bound
#print axioms PaperR2.diam_two_three_pile_common_nbr
#print axioms PaperR2.spider_extremal_safe
#print axioms PaperR2.pg2q_min_line_avg
#print axioms PaperR2.pg2q_multi_block_excess_lower
#print axioms PaperR2.pg2q_ratio_formula
#print axioms PaperR2.pyr_blowup_refutes_A
#print axioms PaperR2.pyr_blowup_cert_refutes_A
#print axioms PaperR2.fano_blowup_refutes_A
