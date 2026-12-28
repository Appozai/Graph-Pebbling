import StrongPrice
import TreePrice
import TreeGap
import FibrePrice
import DiagonalLimit
import GateCoverSharp
import StrongDomination
import StrongProductSharp
import G10Complete
import WeightFunctionBarrier

-- AHK Conjecture 4.4 counterexample and exact price (5)
#print axioms Prepub.broom_upper
#print axioms Prepub.edge_upper
#print axioms Prepub.loss
#print axioms Prepub.refutes_AHK44
#print axioms Prepub.Twin.exact_twenty

-- Exact rooted tree x K_2 formula and quota certificates (5)
#print axioms Prepub.Tree.certificate_iff
#print axioms Prepub.Tree.ordinary_iff
#print axioms Prepub.Tree.to_plain
#print axioms Prepub.Tree.exact
#print axioms Prepub.Tree.increments

-- Spider family unbounded additive excess (4)
#print axioms Prepub.Tree.Spider.price_lower
#print axioms Prepub.Tree.Spider.product_lower
#print axioms Prepub.Tree.Spider.arbitrary_gap
#print axioms Prepub.Tree.Spider.beyond_conjecture

-- General fibre projection and clique strong products (5)
#print axioms Prepub.Fibre.upper
#print axioms Prepub.Fibre.strong_bound
#print axioms Prepub.Fibre.clique_all
#print axioms Prepub.Fibre.clique_product
#print axioms Prepub.Fibre.class_zero

-- Triple-intersection and both-diameter-<=2 strong products (9)
#print axioms Prepub.Diagonal.rooted
#print axioms Prepub.Diagonal.rooted_product
#print axioms Prepub.Diagonal.product
#print axioms Prepub.Diagonal.weak
#print axioms Prepub.Diagonal.class_zero
#print axioms Prepub.Diagonal.stacked
#print axioms Prepub.Diagonal.global_stacked
#print axioms Prepub.Diagonal.small_diameter
#print axioms Prepub.Diagonal.necessary

-- One-short-factor bound and GateRow certificate theory (10)
#print axioms Prepub.GateRow.price
#print axioms Prepub.GateRow.one_side
#print axioms Prepub.GateRow.rooted
#print axioms Prepub.GateRow.global_order
#print axioms Prepub.GateRow.product
#print axioms Prepub.GateRow.necessary
#print axioms Prepub.GateRow.strategy_price
#print axioms Prepub.GateRow.strategy_product
#print axioms Prepub.GateRow.exclusions
#print axioms Prepub.GateRow.limit_cost

-- Eccentricity-3 weighted gate covers and double-gate criterion (9)
#print axioms Prepub.GateSharp.ecc_three_weighted_cover
#print axioms Prepub.GateSharp.ecc_three_strong_product_order_5_3
#print axioms Prepub.GateSharp.ecc_three_strong_product_5_3
#print axioms Prepub.GateSharp.ecc_three_strong_product_high_ratio
#print axioms Prepub.GateSharp.diam_three_strong_product_global_5_3
#print axioms Prepub.GateSharp.diam_three_strong_product_global_high_ratio
#print axioms Prepub.GateSharp.double_gate_ecc_three_cert
#print axioms Prepub.GateSharp.double_gate_ecc_three_strong_product
#print axioms Prepub.GateSharp.double_gate_diam_three_global

-- Star-forest diagonal compression and diameter-free ratios (9)
#print axioms Prepub.StrongDom.exists_dominating_forest
#print axioms Prepub.StrongDom.strong_star_affine_bound
#print axioms Prepub.StrongDom.strong_domination_rooted
#print axioms Prepub.StrongDom.strong_non_class0_7_4
#print axioms Prepub.StrongDom.strong_both_non_class0_11_8
#print axioms Prepub.StrongDom.strong_high_ratio_5_3
#print axioms Prepub.StrongDom.strong_exact_of_affine_slack
#print axioms Prepub.StrongDom.strong_global_non_class0_7_4
#print axioms Prepub.StrongDom.strong_global_exact_of_affine_slack

-- Affine envelopes: 5/4, 3/2, 7/4, 39/20, and Shared (12)
#print axioms Prepub.StrongSharp.diam_three_strong_product_5_4_rooted
#print axioms Prepub.StrongSharp.diam_three_strong_product_5_4_global
#print axioms Prepub.StrongSharp.diam_three_strong_product_exact_5_4_rooted
#print axioms Prepub.StrongSharp.diam_three_strong_product_exact_5_4_global
#print axioms Prepub.StrongSharp.diam_three_strong_product_3_2
#print axioms Prepub.StrongSharp.diam_three_strong_product_7_4
#print axioms Prepub.StrongSharp.diam_three_strong_product_uniform_39_20
#print axioms Prepub.StrongSharp.ecc_three_two_conn_strong_rooted
#print axioms Prepub.StrongSharp.ecc_three_two_conn_strong_exact
#print axioms Prepub.StrongSharp.ecc_three_two_conn_strong_7_4
#print axioms Prepub.StrongSharp.strong_shared_exact
#print axioms Prepub.StrongSharp.strong_shared_linear

-- G10 diameter-3 graph: exact price 12 and GateRow barrier >= 13 (8)
#print axioms Prepub.GateSharp.G10_diam3_two_connected
#print axioms Prepub.GateSharp.G10_diam3_diam_three
#print axioms Prepub.GateSharp.G10_diam3_dual
#print axioms Prepub.GateSharp.G10_diam3_cert_ge_13
#print axioms Prepub.GateSharp.G10_diam3_no_cert_of_le_12
#print axioms Prepub.Returned.g10_all
#print axioms Prepub.Returned.g10_exact
#print axioms Prepub.Returned.g10_gap

-- Universal GateRow eccentricity-degree barriers (4)
#print axioms Prepub.WeightBarrier.gateCert_ecc_price_lower
#print axioms Prepub.WeightBarrier.no_class_zero_gateCert_of_deg_lt_pow
#print axioms Prepub.WeightBarrier.odd_graph_gateCert_price_lower
#print axioms Prepub.WeightBarrier.odd_graph_no_class_zero_gateCert
