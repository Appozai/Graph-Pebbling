import PebblingCore
import FiringPacking
import RootWedgeSurplus
import FibreDeliveryAndGluing
import BoundedInterfaces
import FibreDeliveryExact

/-! ### Paper T Axiom Audit
All exported theorems across the 6 modules must depend strictly on
`{propext, Classical.choice, Quot.sound}` with zero `sorry`, zero custom axioms,
and zero `native_decide` / `Lean.ofReduceBool`. -/

-- Module 1: PebblingCore
#print axioms PaperT.first_departure_principle
#print axioms PaperT.avoider_of_first_departure
#print axioms PaperT.outside_padding_avoider
#print axioms PaperT.outside_padding_avoider_le_one
#print axioms PaperT.pad_unreachable_avoider
#print axioms PaperT.mass_add_unreachable_le
#print axioms PaperT.card_le_rooted_pebbling

-- Module 2: FiringPacking
#print axioms PaperT.Packing.packing_upper_bound
#print axioms PaperT.Packing.packing_lower_bound
#print axioms PaperT.Packing.exact_packing_formula
#print axioms PaperT.Packing.class0_iff_firing_packing
#print axioms PaperT.Packing.product_surplus_identity

-- Module 3: RootWedgeSurplus
#print axioms PaperT.Surplus.extraction_admissible
#print axioms PaperT.Surplus.self_price_admissible
#print axioms PaperT.Surplus.directional_product_arith
#print axioms PaperT.Surplus.boxed_implies_directional
#print axioms PaperT.Surplus.directional_product_bound
#print axioms PaperT.Surplus.wedge_surplus_sum
#print axioms PaperT.Surplus.wedge_price_admissible
#print axioms PaperT.Surplus.equal_price_arm_count_gluing
#print axioms PaperT.Surplus.arbitrary_price_arm_gluing
#print axioms PaperT.Surplus.board_specific_refinement
#print axioms PaperT.Surplus.pyramid_bounds_cor6_1

-- Module 4: FibreDeliveryAndGluing
#print axioms PaperT.FibreDelivery.indispensable_arm_general_single
#print axioms PaperT.FibreDelivery.indispensable_arms_general_sum
#print axioms PaperT.FibreDelivery.gluing_threshold_general
#print axioms PaperT.FibreDelivery.indispensable_arm_mindeg2_single
#print axioms PaperT.FibreDelivery.indispensable_arms_mindeg2_sum
#print axioms PaperT.FibreDelivery.gluing_threshold_mindeg2
#print axioms PaperT.FibreDelivery.sparse_target_fibre_bound
#print axioms PaperT.FibreDelivery.cycle_threshold_arith
#print axioms PaperT.FibreDelivery.cycle_seven_threshold
#print axioms PaperT.FibreDelivery.cycle_seven_avoider_mass8
#print axioms PaperT.FibreDelivery.empty_row_slack_identity
#print axioms PaperT.FibreDelivery.allocated_row_identity
#print axioms PaperT.FibreDelivery.universal_root_gluing_bound
#print axioms PaperT.FibreDelivery.geodesic_pooling_threshold
#print axioms PaperT.FibreDelivery.pooling_parity_lift

-- Module 5: BoundedInterfaces
#print axioms PaperT.Interfaces.p3_nonneg_iff
#print axioms PaperT.Interfaces.witness_mass
#print axioms PaperT.Interfaces.witness_avoids_root
#print axioms PaperT.Interfaces.scalar_credit_obstruction_arith
#print axioms PaperT.Interfaces.first_gate_size_bound
#print axioms PaperT.Interfaces.minimal_gate_at_most_two
#print axioms PaperT.Interfaces.forest_gluing_binary
#print axioms PaperT.Interfaces.forest_gluing_multi
#print axioms PaperT.Interfaces.cyclic_gluing_bound
#print axioms PaperT.Interfaces.one_far_forces_tight
#print axioms PaperT.Interfaces.one_far_excludes_three_arms
#print axioms PaperT.Interfaces.one_far_deg_cost_bound
#print axioms PaperT.Interfaces.c4_residual_profile
#print axioms PaperT.Interfaces.uncolored_excess_gt_product
#print axioms PaperT.Interfaces.overweight_structure_bound

-- Module 6: FibreDeliveryExact
#print axioms PaperT.FibreExact.fibre_delivery_alternative
