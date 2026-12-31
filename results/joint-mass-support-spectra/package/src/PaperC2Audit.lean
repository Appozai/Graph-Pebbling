import PaperC2.Basic
import PaperC2.Orthants
import PaperC2.RectangleMass
import PaperC2.Spectrum
import PaperC2.Factorization
import PaperC2.Certificates
import PaperC2.Examples

/-!
Axiom audit module for Paper C2: every headline theorem must depend strictly
on `{propext, Classical.choice, Quot.sound}` with zero `sorry`, zero custom
axioms, and zero `native_decide` / `Lean.ofReduceBool`.
-/

-- Basic & backward demand pullback
#print axioms PaperC2.excess_clipping
#print axioms PaperC2.checkReachable_sound
#print axioms PaperC2.backwardProg_append
#print axioms PaperC2.execMoves_ge_iff_backwardProg
#print axioms PaperC2.extractAncestry_exact
#print axioms PaperC2.extractAncestry_le
#print axioms PaperC2.extractAncestry_replays

-- Orthants & cofactors
#print axioms PaperC2.Demands.covered_erase_dominated
#print axioms PaperC2.Demands.avoids_clipUpper
#print axioms PaperC2.Demands.avoids_lowerFamily
#print axioms PaperC2.Demands.avoids_cofactor
#print axioms PaperC2.Demands.singleton_demand_cap

-- Stock rectangles & mass intervals
#print axioms PaperC2.Demands.exists_intermediate_mass
#print axioms PaperC2.Demands.rectangleAvoiders_mass_interval
#print axioms PaperC2.Demands.massSlice_covered_iff

-- Joint mass-support spectrum
#print axioms PaperC2.Demands.spectrum_cofactor_recurrence
#print axioms PaperC2.Demands.spectrum_cofactor_or_shift
#print axioms PaperC2.Demands.spectrum_skipped_var
#print axioms PaperC2.Demands.truncation_sound_within_caps
#print axioms PaperC2.Demands.truncated_spectrum_cofactor_or_shift
#print axioms PaperC2.Demands.queryTruncated_absent_iff
#print axioms PaperC2.Demands.queryTruncated_out_of_caps
#print axioms PaperC2.Demands.empty_demand_spectrum
#print axioms PaperC2.Demands.empty_demand_spectrum_or_shift
#print axioms PaperC2.Demands.zero_demand_finite_spectrum_empty
#print axioms PaperC2.Demands.empty_vertex_spectrum
#print axioms PaperC2.Demands.spectrumZero_iff_covered
#print axioms PaperC2.Demands.spectrumZero_portfolio_wins
#print axioms PaperC2.Demands.present_pair_can_still_win

-- Factorization, positive-cover bound, knapsack retirement
#print axioms PaperC2.Demands.spectrum_disjoint_block_factor
#print axioms PaperC2.Demands.zero_demand_annihilates_factor
#print axioms PaperC2.Demands.shared_coord_breaks_naive_factorization
#print axioms PaperC2.Demands.positive_cover_capacity_upper_bound
#print axioms PaperC2.Demands.knapsack_retirement_sound
#print axioms PaperC2.Demands.knapsack_retirement_guardrails

-- Source bands, budget clipping, one-hot cuts, rational trees, helper intervals
#print axioms PaperC2.Certificates.walk_delivery
#print axioms PaperC2.Certificates.geodesic_delivery
#print axioms PaperC2.Certificates.source_reserve_delivery
#print axioms PaperC2.Certificates.source_band_additive_cap
#print axioms PaperC2.Certificates.nonwinner_mem_sourceBandBox
#print axioms PaperC2.Certificates.source_band_lifting
#print axioms PaperC2.Certificates.satAdd_assoc
#print axioms PaperC2.Certificates.budget_clip_sound
#print axioms PaperC2.Certificates.budget_clip_q_zero
#print axioms PaperC2.Certificates.one_hot_exclusion_sound
#print axioms PaperC2.Certificates.combineRows_holds
#print axioms PaperC2.Certificates.CofactorTree.valid_sound
#print axioms PaperC2.Certificates.helper_mass_interval_sound
#print axioms PaperC2.Certificates.scalar_threshold_obstruction

-- Concrete small-graph certificates
#print axioms PaperC2.Examples.p3_all_mass_ge_4_win
#print axioms PaperC2.Examples.p3_incomplete_present_gap_still_wins
#print axioms PaperC2.Examples.k3_all_mass_ge_3_win
#print axioms PaperC2.Examples.c4_all_mass_ge_4_win
#print axioms PaperC2.Examples.c5_gap_stock_wins
#print axioms PaperC2.Examples.toy_rational_tree_refutes
