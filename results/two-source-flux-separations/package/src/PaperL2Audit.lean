import Core
import Crossing
import TwoPiles
import Flux
import Adaptive
import Separations

/-! # Paper L2 — Selected-Declaration Axiom Audit

89 selected declarations across `Core`, `Crossing`, `TwoPiles`, `Flux`, `Adaptive`,
and `Separations` are audited below. All axiom sets must lie strictly within
`{propext, Classical.choice, Quot.sound}`.
-/

-- Core foundations & free-singleton / common-remainder theorems
#print axioms PaperL2.coversDist_split
#print axioms PaperL2.delivers_split
#print axioms PaperL2.tariff
#print axioms PaperL2.piRooted_ge_pow
#print axioms PaperL2.stack_floor
#print axioms PaperL2.piRooted_ge_n_add_2t_sub_2
#print axioms PaperL2.free_sites_price
#print axioms PaperL2.free_sites_gap
#print axioms PaperL2.exact_one
#print axioms PaperL2.exact_two
#print axioms PaperL2.exact_mixed
#print axioms PaperL2.remainder_miss
#print axioms PaperL2.residue_loss
#print axioms PaperL2.pair_loss
#print axioms PaperL2.common_far
#print axioms PaperL2.hit_count_load
#print axioms PaperL2.redirect_real
#print axioms PaperL2.redirect_unit

-- Crossing construction (4t+2 vertices, fixed-stock simultaneous delivery refutation)
#print axioms PaperL2.Crossing.sources_tight
#print axioms PaperL2.Crossing.tight_eq
#print axioms PaperL2.Crossing.card_point
#print axioms PaperL2.Crossing.crossing_connected
#print axioms PaperL2.Crossing.crossing_stock_mass
#print axioms PaperL2.Crossing.crossing_separately
#print axioms PaperL2.Crossing.crossing_no_split
#print axioms PaperL2.Crossing.crossing_price_gap

-- 15-vertex two-source counterexample (32t+13 exact price, (24,46) vs (24,14))
#print axioms PaperL2.TwoPiles.G15_exact
#print axioms PaperL2.TwoPiles.G15_connected
#print axioms PaperL2.TwoPiles.G15_both_distances
#print axioms PaperL2.TwoPiles.G15_extract_fails
#print axioms PaperL2.TwoPiles.G15_exact_all
#print axioms PaperL2.TwoPiles.G15_lower_global
#print axioms PaperL2.TwoPiles.G15_exchange_cost

-- Flux balance, geodesic cones, first meeting, sharp interchange, and G12
#print axioms PaperL2.Flux.cut_track
#print axioms PaperL2.Flux.sandwich
#print axioms PaperL2.Flux.two_sources
#print axioms PaperL2.Flux.first_meet
#print axioms PaperL2.Flux.exact_split
#print axioms PaperL2.Flux.gap_mod
#print axioms PaperL2.Flux.shape
#print axioms PaperL2.Flux.earliest
#print axioms PaperL2.Flux.latest
#print axioms PaperL2.Flux.exact_interchange
#print axioms PaperL2.Flux.near_exact_interchange
#print axioms PaperL2.Flux.pair_strong_target
#print axioms PaperL2.Flux.pair_strong_global
#print axioms PaperL2.Flux.pair_strong_failure
#print axioms PaperL2.Flux.G12_exact
#print axioms PaperL2.Flux.G12_connected
#print axioms PaperL2.Flux.delta_two_sharp

-- Adaptive weights, dyadic exchange, opposite-set bound, half-blocks, and power-of-two residue
#print axioms PaperL2.Adaptive.outside
#print axioms PaperL2.Adaptive.shield_hit
#print axioms PaperL2.Adaptive.shield_joint
#print axioms PaperL2.Adaptive.escape
#print axioms PaperL2.Adaptive.route
#print axioms PaperL2.Adaptive.exchange
#print axioms PaperL2.Adaptive.marked
#print axioms PaperL2.Adaptive.force
#print axioms PaperL2.Adaptive.shortest_relay_solves
#print axioms PaperL2.Adaptive.interval
#print axioms PaperL2.Adaptive.single_source_strong_target
#print axioms PaperL2.Adaptive.separated_price
#print axioms PaperL2.Adaptive.close_pair
#print axioms PaperL2.Adaptive.single_halves
#print axioms PaperL2.Adaptive.marked_meeting
#print axioms PaperL2.Adaptive.halves
#print axioms PaperL2.Adaptive.allocate
#print axioms PaperL2.Adaptive.half_test
#print axioms PaperL2.Adaptive.rescue
#print axioms PaperL2.Adaptive.power_tail

-- G19 exact separations, G19 positive Strong Target, and abstract menu theorems
#print axioms PaperL2.Separations.G19_exact
#print axioms PaperL2.Separations.G19_connected
#print axioms PaperL2.Separations.G19_diam_and_sources
#print axioms PaperL2.Separations.G19_double_sided_replay
#print axioms PaperL2.Separations.G19_price_one_exact
#print axioms PaperL2.Separations.G19_price_comparison_false
#print axioms PaperL2.Separations.G19_global_lower
#print axioms PaperL2.Separations.G19_redirect
#print axioms PaperL2.Separations.G19_stack_distributes
#print axioms PaperL2.Separations.G19_pair_strong
#print axioms PaperL2.Separations.abstract_Q8
#print axioms PaperL2.Separations.near16
#print axioms PaperL2.Separations.prices16
#print axioms PaperL2.Separations.impossible16
#print axioms PaperL2.Separations.rules32
#print axioms PaperL2.Separations.flux32
#print axioms PaperL2.Separations.near32
#print axioms PaperL2.Separations.prices32
#print axioms PaperL2.Separations.impossible32
