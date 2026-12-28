import CartesianFactor
import SpanningProductBound
import ProductRatioSharp
import BallVolumeBarrier
import PrismThreeBound
import KneserProducts
import PairWeight
import LastCompare
import PrismObstruction

-- Section 2: Universal and structural Cartesian upper bounds
#print axioms Prepub.Cartesian.affine
#print axioms Prepub.Cartesian.bound_both
#print axioms Prepub.Cartesian.linear
#print axioms Prepub.Cartesian.finite_orders
#print axioms Prepub.Cartesian.four
#print axioms Prepub.Cartesian.shared_partner
#print axioms Prepub.Cartesian.ratio_shared
#print axioms Prepub.Cartesian.universal_envelope
#print axioms Prepub.Cartesian.shared_uniform
#print axioms Prepub.Cartesian.shared_large

-- Section 3: Spanning bipartite sweep and all-even 7/4 bound
#print axioms Prepub.Product.cartesian_bipartite_bound
#print axioms Prepub.Product.cartesian_odd_forcing
#print axioms Prepub.Product.cartesian_even_7_4
#print axioms Prepub.Product.strong_bipartite_bound
#print axioms Prepub.Product.strong_even_7_4

-- Section 4: Order-gap ratios and eccentricity-two 7/4 bound
#print axioms Prepub.Product.cartesian_rich_poor_bound
#print axioms Prepub.Product.cartesian_order_ratio_bound
#print axioms Prepub.Product.strong_order_ratio_bound
#print axioms Prepub.Product.cartesian_ratio_of_order_gap
#print axioms Prepub.Product.strong_ratio_of_order_gap
#print axioms Prepub.Product.cartesian_corner_concentration
#print axioms Prepub.Product.affine_stack_product_bound
#print axioms Prepub.Product.ecc_two_affine_stack
#print axioms Prepub.Product.ecc_two_product_bound
#print axioms Prepub.Product.ecc_two_ratio_7_4

-- Section 5: Ball-volume tariff and disjoint-rich 9/5 bound
#print axioms Prepub.Barrier.ball_volume_tariff
#print axioms Prepub.Barrier.ball_volume_lower
#print axioms Prepub.Barrier.class_zero_ball_growth
#print axioms Prepub.Barrier.class_zero_nonneighbor_deg_two
#print axioms Prepub.Barrier.class_zero_dist_three_ball_two
#print axioms Prepub.Barrier.outer_sphere_stacked_lower
#print axioms Prepub.Barrier.ecc_three_level3_lower
#print axioms Prepub.Barrier.cartesian_rich_count_gap
#print axioms Prepub.Barrier.cartesian_corner_mass_forcing
#print axioms Prepub.Barrier.cartesian_disjoint_rich_9_5

-- Section 6: Explicit prism bounds and diameter-3 x arbitrary factor
#print axioms PrismRatio.both_sweeps
#print axioms PrismRatio.loss_budget
#print axioms PrismRatio.connected_budget
#print axioms PrismRatio.price_bound
#print axioms PrismRatio.any_root
#print axioms PrismRatio.involution
#print axioms PrismRatio.global
#print axioms PrismRatio.test
#print axioms PrismRatio.within_three
#print axioms PrismRatio.diameter_three
#print axioms PrismRatio.unrestricted_partner
#print axioms PrismRatio.order_ratio
#print axioms PrismRatio.uniform_ratio
#print axioms Prepub.KneserProd.diam_three_prism_9_4_rooted
#print axioms Prepub.KneserProd.diam_three_prism_9_4_global
#print axioms Prepub.KneserProd.ecc_three_two_conn_prism_plus_4

-- Section 7: Lower bounds and sharp square-vs-rectangle comparison
#print axioms PairWeight.mono
#print axioms PairWeight.replicated
#print axioms PairWeight.product_lower
#print axioms LastSites.lower_price
#print axioms LastSites.square_bonus
#print axioms LastSites.class_zero_bonus
#print axioms LastSites.one_bonus
#print axioms LastSites.first_pair
#print axioms LastSites.size_small
#print axioms LastSites.exponent_jump
#print axioms LastSites.order_gap
#print axioms LastSites.partner
#print axioms LastSites.beats_all_later

-- Section 8: Sole-pile parity barrier and general prism obstruction (Core Lean)
#print axioms SolePile.last_entry
#print axioms SolePile.step_from_two
#print axioms SolePile.cost
#print axioms SolePile.inert
#print axioms SolePile.even_payment
#print axioms SolePile.bonus
#print axioms PrismObstruction.edge_connected
#print axioms PrismObstruction.receive
#print axioms PrismObstruction.cross
#print axioms PrismObstruction.blocked
#print axioms PrismObstruction.Blocked.no_pzl
#print axioms PrismObstruction.consequences
