import PaperX3.Basic
import PaperX3.Reduction
import PaperX3.Counting
import PaperX3.EventualPoly
import PaperX3.GenFunc
import PaperX3.SharpBounds
import PaperX3.RootedTrees
import PaperX3.RootedTreeCount
import PaperX3.FixedSource
import PaperX3.EnumerationAndMaxMass

/-! Axiom audit for every headline theorem in Paper X3. -/

#print axioms PaperX3.harvest_add_unit_le
#print axioms PaperX3.harvest_add_target
#print axioms PaperX3.harvest_ge_sum_div
#print axioms PaperX3.harvest_potential_le
#print axioms PaperX3.purePrice_ordinary

#print axioms PaperX3.traceTokenAncestry
#print axioms PaperX3.minDemand_pure_or_mixed
#print axioms PaperX3.canReachK_iff_packing
#print axioms PaperX3.mixed_pigeonhole_reduce
#print axioms PaperX3.exists_short_splitPacking
#print axioms PaperX3.elemCutoff_target
#print axioms PaperX3.elemCutoff_valid
#print axioms PaperX3.validCutoffs_add_sum

#print axioms PaperX3.card_exactComp
#print axioms PaperX3.card_leComp
#print axioms PaperX3.card_fullyActive
#print axioms PaperX3.harvest_rebuild
#print axioms PaperX3.harvest_rebuild_add_unit
#print axioms PaperX3.isMaximalLoser_iff_eq_and_critical
#print axioms PaperX3.isMaximalLoser_rebuild_iff
#print axioms PaperX3.totalLosers_eq
#print axioms PaperX3.maximalLosers_eq

#print axioms PaperX3.totalLosers_eventually_poly
#print axioms PaperX3.maximalLosers_eventually_poly
#print axioms PaperX3.totalLosersEventualPoly_degree_and_leading
#print axioms PaperX3.maximalLosersEventualPoly_degree_and_leading
#print axioms PaperX3.critActiveCount_indep

#print axioms PaperX3.one_sub_mul_geomSeries
#print axioms PaperX3.maximalLosersGF_eq
#print axioms PaperX3.totalLosersGF_eq

#print axioms PaperX3.critActiveCount_pos
#print axioms PaperX3.critActiveCount_le_div
#print axioms PaperX3.critActiveCount_bounds
#print axioms PaperX3.starGraph_harvest
#print axioms PaperX3.starGraph_critActiveCount
#print axioms PaperX3.k2mGraph_harvest_of_ge
#print axioms PaperX3.k2mGraph_critActiveCount
#print axioms PaperX3.tree_harvest_eq
#print axioms PaperX3.tree_isCritical_iff_odd
#print axioms PaperX3.tree_critActiveCount

#print axioms PaperX3.beta_le_iff
#print axioms PaperX3.beta_empty_helpers
#print axioms PaperX3.beta_remove_target
#print axioms PaperX3.beta_succ_isLeast
#print axioms PaperX3.harvest_source_envelope_isGreatest
#print axioms PaperX3.harvest_source_period_sufficient
#print axioms PaperX3.harvest_source_eq_maxGain_iff
#print axioms PaperX3.exactOnset_isLeast
#print axioms PaperX3.beta_eq_profile_min
#print axioms PaperX3.c4_onset_zero_counterexample

#print axioms PaperX3.card_quotientCandidates
#print axioms PaperX3.quotient_enumeration_iff
#print axioms PaperX3.isMaxMassLoser_isMaximalLoser
#print axioms PaperX3.mass_rebuild_eq_baseMaxMass_iff
#print axioms PaperX3.maxMassLosers_eq
#print axioms PaperX3.maxMassLosers_eventually_poly
