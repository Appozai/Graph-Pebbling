import Gate126
import BridgeDiameter
import BatchLevels
import RegularDiameter
import WeightFunctionBarrier

-- K(9,4) exact pebbling number (126, Class 0 at every root)
#print axioms Prepub.K94.masks_complete
#print axioms Prepub.K94.masks_distinct
#print axioms Prepub.K94.graph_order
#print axioms Prepub.K94.transitive
#print axioms Prepub.K94.connected
#print axioms Prepub.Weight.normalize
#print axioms Prepub.Weight.realize
#print axioms Prepub.K94.Packing.side_bound
#print axioms Prepub.K94.Packing.conservation
#print axioms Prepub.K94.Packing.pivot_top
#print axioms Prepub.K94.Packing.floor_five
#print axioms Prepub.K94.Packing.quiet126
#print axioms Prepub.K94.Packing.rank_bound
#print axioms Prepub.K94.Packing.profile
#print axioms Prepub.K94.Packing.off_profile
#print axioms Prepub.K94.Packing.allowance
#print axioms Prepub.K94.Packing.tiny
#print axioms Prepub.K94.Packing.residual
#print axioms Prepub.K94.Packing.charge_paths
#print axioms Prepub.K94.Packing.pressure
#print axioms Prepub.K94.Packing.one_forbidden
#print axioms Prepub.K94.Packing.limited
#print axioms Prepub.K94.Packing.upper127
#print axioms Prepub.K94.Packing.trim
#print axioms Prepub.K94.Packing.two_holes
#print axioms Prepub.K94.Packing.terminal
#print axioms Prepub.K94.Packing.local126
#print axioms Prepub.K94.Packing.upper126
#print axioms Prepub.K94.Packing.exact126
#print axioms Prepub.K94.Packing.every_root
#print axioms Prepub.K94.Packing.exact_price
#print axioms Prepub.K94.Packing.at_every_root
#print axioms Prepub.K94.Packing.class_zero

-- Radius <= 3 and 5k <= 2n+1 Kneser Class 0 (incl. Paper G isomorphism)
#print axioms GraphPebbling.PaperG.K73_upper_35
#print axioms Prepub.Paired.bridge_price
#print axioms Prepub.Paired.boundary_upper
#print axioms Prepub.Paired.transport_zero
#print axioms Prepub.Paired.triple_model
#print axioms Prepub.Paired.kneser_three
#print axioms Prepub.Paired.step_interval
#print axioms Prepub.Paired.short_walk
#print axioms Prepub.Paired.shell
#print axioms Prepub.Paired.radius_bound
#print axioms Prepub.Paired.radius_three
#print axioms Prepub.Paired.diameter_three

-- Regular and vertex-transitive diameter <= 2 Class 0
#print axioms Prepub.Charge.first_degree
#print axioms Prepub.Charge.second_degree
#print axioms Prepub.Charge.regular_win
#print axioms Prepub.Charge.regular_price
#print axioms Prepub.Charge.transitive_price

-- Batch rounding and multi-level arithmetic
#print axioms Prepub.Batching.rounding
#print axioms Prepub.Batching.legal_rounding
#print axioms Prepub.Batching.aggregate
#print axioms Prepub.Batching.unfold_levels
#print axioms Prepub.Batching.level_bound
#print axioms Prepub.Batching.order_control

-- Binomial and quadratic Kneser Class 0 ranges (arbitrary diameter)
#print axioms Prepub.KneserClassZero.weakStrategy_bound
#print axioms Prepub.KneserClassZero.class_zero_of_constant_sum
#print axioms Prepub.KneserClassZero.kneser_gate_overlap_count
#print axioms Prepub.KneserClassZero.quad_implies_binom
#print axioms Prepub.KneserClassZero.kneserWeight_valid
#print axioms Prepub.KneserClassZero.kneserWeight_sum_const
#print axioms Prepub.KneserClassZero.kneser_connected_of_weight
#print axioms Prepub.KneserClassZero.kneser_class_zero_binom
#print axioms Prepub.KneserClassZero.kneser_class_zero_quadratic

-- Kneser t-pebbling and < 3/2 product bounds (3 <= s <= k)
#print axioms Prepub.KneserProd.weakStrategy_single_gate_t_bound
#print axioms Prepub.KneserProd.kneser_deg_eq
#print axioms Prepub.KneserProd.kneser_order_eq
#print axioms Prepub.KneserProd.kneser_t_pebbling_bound
#print axioms Prepub.KneserProd.kneser_cartesian_product_bound
#print axioms Prepub.KneserProd.kneser_cartesian_exact_of_slack
#print axioms Prepub.KneserProd.kneser_deg_quarter_order
#print axioms Prepub.KneserProd.kneser_products_3_2

-- Exponential certificate barriers (WeakCert and GateRow.Certificate)
#print axioms Prepub.WeightBarrier.piRooted_le_of_weakCert
#print axioms Prepub.WeightBarrier.weakCert_of_constant_sum
#print axioms Prepub.WeightBarrier.weakStrategy_gate_decay
#print axioms Prepub.WeightBarrier.weakCert_gate_distance_sum
#print axioms Prepub.WeightBarrier.weakCert_ecc_price_lower
#print axioms Prepub.WeightBarrier.no_class_zero_weakCert_of_deg_lt_pow
#print axioms Prepub.WeightBarrier.gateStrategy_hub_decay
#print axioms Prepub.WeightBarrier.gateCert_ecc_price_lower
#print axioms Prepub.WeightBarrier.no_class_zero_gateCert_of_deg_lt_pow
#print axioms Prepub.WeightBarrier.kneser_edge_overlap_bounds
#print axioms Prepub.WeightBarrier.kneser_walk_overlap_bounds
#print axioms Prepub.WeightBarrier.exists_kneser_overlap
#print axioms Prepub.WeightBarrier.odd_graph_exists_dist_ge_k
#print axioms Prepub.WeightBarrier.odd_graph_weakCert_price_lower
#print axioms Prepub.WeightBarrier.odd_graph_no_class_zero_weakCert
#print axioms Prepub.WeightBarrier.odd_graph_k3_no_const_weakCert
#print axioms Prepub.WeightBarrier.odd_graph_gateCert_price_lower
#print axioms Prepub.WeightBarrier.odd_graph_no_class_zero_gateCert
#print axioms Prepub.WeightBarrier.kneser_exists_dist_ge
#print axioms Prepub.WeightBarrier.kneser_sparse_weakCert_price_lower
#print axioms Prepub.WeightBarrier.kneser_sparse_no_class_zero_weakCert
