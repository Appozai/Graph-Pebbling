import Core
import MetricAndDelivery
import SingleHelper
import CartesianAndCube
import GraphFAndPowers

/-!
Standalone axiom audit module for Paper R4.
Every headline theorem and key supporting lemma is printed via `#print axioms`.
-/

-- Section 2: Core metric & delivery
#print axioms PaperR4.Metric.metricPotential_canReachK
#print axioms PaperR4.Metric.purePile_reach_lower_bound
#print axioms PaperR4.Metric.walk_delivery
#print axioms PaperR4.Metric.geodesic_delivery

-- Sections 2–3: Exact single-helper threshold & geodesic-interval rigidity
#print axioms PaperR4.SingleHelper.treeStock_leaf_counts
#print axioms PaperR4.SingleHelper.treeStock_reaches_root
#print axioms PaperR4.SingleHelper.oneHelper_tree_has_trail
#print axioms PaperR4.SingleHelper.actual_trace_has_bounded_tree
#print axioms PaperR4.SingleHelper.singleHelper_source_lower_bound
#print axioms PaperR4.SingleHelper.singleHelper_geodesic_interval_sufficient
#print axioms PaperR4.SingleHelper.singleHelper_direct_sufficient
#print axioms PaperR4.SingleHelper.singleHelperThreshold
#print axioms PaperR4.SingleHelper.singleHelperThreshold_exact
#print axioms PaperR4.SingleHelper.singleHelperThreshold_helper_at_root
#print axioms PaperR4.SingleHelper.singleHelper_off_geodesic_obstruction
#print axioms PaperR4.SingleHelper.universal_mass_power_forces_interval
#print axioms PaperR4.SingleHelper.rooted_universal_power_forces_all_farthest_intervals
#print axioms PaperR4.SingleHelper.diameter_universal_power_forces_all_diametral_intervals

-- Section 3: Non-converse witness K_{2,2,2}
#print axioms PaperR4.SingleHelper.octahedron_connected
#print axioms PaperR4.SingleHelper.octahedron_diam
#print axioms PaperR4.SingleHelper.octahedron_interval_property
#print axioms PaperR4.SingleHelper.octahedron_not_universal_at_five
#print axioms PaperR4.SingleHelper.octahedron_not_universal_at_four
#print axioms PaperR4.SingleHelper.octahedron_universal_at_six

-- Section 4: Pushforward, Cartesian powers, and Chung's hypercube theorem
#print axioms PaperR4.Cartesian.pushConfig_canReachK
#print axioms PaperR4.Cartesian.universalAtMass_of_surjective
#print axioms PaperR4.Cartesian.cartesianPower_universalAtMass
#print axioms PaperR4.Cartesian.productWeight_canReachK
#print axioms PaperR4.Cartesian.universalAtMass_flatten
#print axioms PaperR4.Cartesian.universalAtMass_coordinateReindex
#print axioms PaperR4.Cartesian.cube_harvest_simultaneous
#print axioms PaperR4.Cartesian.cube_universalAtMass
#print axioms PaperR4.Cartesian.finTwoCube_universalAtMass

-- Section 4: Graph F = P₃ □ P₃ - corner and exact powers π(F^{□k}) = 16^k
#print axioms PaperR4.GraphF.grid_section
#print axioms PaperR4.GraphF.graphF_grid_identification
#print axioms PaperR4.GraphF.grid_retract_edge
#print axioms PaperR4.GraphF.edges_length
#print axioms PaperR4.GraphF.edges_nodup
#print axioms PaperR4.GraphF.graphF_edge_card
#print axioms PaperR4.GraphF.graphF_connected
#print axioms PaperR4.GraphF.graphF_dist_eq
#print axioms PaperR4.GraphF.graphF_diam
#print axioms PaperR4.GraphF.graphF_interval_property
#print axioms PaperR4.GraphF.cube_F_edge
#print axioms PaperR4.GraphF.cube_F_section
#print axioms PaperR4.GraphF.cube_F_surjective
#print axioms PaperR4.GraphF.power_bound_transfer
#print axioms PaperR4.GraphF.weightF_edge
#print axioms PaperR4.GraphF.weightF_eq_metric
#print axioms PaperR4.GraphF.power_pile_lower_bound
#print axioms PaperR4.GraphF.not_universal_below_power
#print axioms PaperR4.GraphF.cube_power_cardinal
#print axioms PaperR4.GraphF.exact_power_threshold_of_physical_cube_bound
#print axioms PaperR4.GraphF.fin_F_power_exact_threshold
#print axioms PaperR4.GraphF.F_zero_power_exact_1
#print axioms PaperR4.GraphF.F_one_global_16
#print axioms PaperR4.GraphF.F_square_global_256
#print axioms PaperR4.GraphF.F_root_3_exact_16
#print axioms PaperR4.GraphF.F_root_5_exact_16
#print axioms PaperR4.GraphF.F_root_4_not_at_7
