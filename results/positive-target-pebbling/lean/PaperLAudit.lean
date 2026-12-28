import TargetSparse
import TargetFirst
import TargetCore
import DyadicTarget
import TargetTriangle
import TargetObstruction
import KneserTargets
import StackExact
import ReserveDistinct
import PairStrong
import PairFour
import PairIncidence
import PairGrowth
import VicinalCopy
import CloneGap
import PrivateTest
import TargetDiameterSharp

-- Headline universal large-demand Strong Target bounds (TargetSparse, SparseWalk, SparseRemoval, StackStable)
#print axioms Prepub.Table.sparse
#print axioms Prepub.Table.strip_large
#print axioms Prepub.Table.rooted_tail
#print axioms Prepub.Table.global_tail
#print axioms Prepub.Demand.redirect_sparse
#print axioms Prepub.Demand.sparse_heavy_bound
#print axioms Prepub.Demand.sparse_heavy_strong
#print axioms Prepub.Demand.sparse_large

-- Exact finite-test and disjoint-support reductions (TargetFirst, TargetCore, DyadicTarget, PrivateTest)
#print axioms Prepub.Demand.stock_cover
#print axioms Prepub.Demand.strong_stock_iff
#print axioms Prepub.Demand.target_stock_iff
#print axioms Prepub.Demand.strong_core_iff
#print axioms Prepub.Demand.target_core_iff
#print axioms Prepub.Demand.dyadic_heavy_bound
#print axioms Prepub.Demand.dyadic_heavy_strong
#print axioms Prepub.Demand.dyadic_strong_large
#print axioms Prepub.Demand.dyadic_target_large
#print axioms Prepub.Demand.dyadic_strong_finite
#print axioms Prepub.Demand.dyadic_target_finite
#print axioms Prepub.Demand.dyadic_eventual_all
#print axioms Prepub.Vicinal.ordinary_iff

-- Universal support saving and minimal counterexample obstructions (UniversalSaving, TargetTriangle, TargetObstruction)
#print axioms TargetSaving.first_hit
#print axioms TargetSaving.hit_count
#print axioms TargetSaving.triangular
#print axioms TargetSaving.strong_of_deficit
#print axioms TargetSaving.strong_of_linear
#print axioms TargetSaving.strong_obstruction
#print axioms TargetSaving.ordinary_obstruction
#print axioms TargetSaving.class_zero_strong
#print axioms TargetSaving.word_strong
#print axioms TargetSaving.strong_squares

-- Common neighbors, positive families, and exact stacked prices (StrongTarget, TwoPebbling, KneserTargets, StackExact)
#print axioms Prepub.sep_root
#print axioms Prepub.sep_lower
#print axioms Prepub.strong_target
#print axioms Prepub.cones
#print axioms Prepub.shared_two
#print axioms Prepub.dense_shared
#print axioms Prepub.dense_two
#print axioms Prepub.kneser_shared
#print axioms Prepub.kneser_targets
#print axioms Prepub.kneser_two
#print axioms Prepub.four_global_large
#print axioms Prepub.Stack.universal_lower
#print axioms Prepub.Stack.connected_upper
#print axioms Prepub.Stack.exact_stack
#print axioms Prepub.Stack.all_stacks
#print axioms Prepub.Stack.complete_price
#print axioms Prepub.Stack.rooted_exact
#print axioms Prepub.Stack.exact_demand_bound

-- Reserve / C4-free complement, gate conditions, and pair growth (ReserveDistinct, PairGates, PairStrong, PairFour, PairIncidence, PairGrowth)
#print axioms Prepub.Reserve.distinct_price
#print axioms Prepub.Reserve.strong_distinct
#print axioms Prepub.Reserve.strong_unique
#print axioms Prepub.Reserve.target_distinct
#print axioms Prepub.Payment.target_three
#print axioms Prepub.Payment.dense_target
#print axioms Prepub.Payment.strong_three
#print axioms Prepub.Payment.dense_strong
#print axioms Prepub.Payment.target_four
#print axioms Prepub.Payment.dense_target_four
#print axioms Prepub.Payment.incidence_target
#print axioms Prepub.Payment.dense_allowance
#print axioms Prepub.Payment.spread_dense_target
#print axioms Prepub.Payment.amplify
#print axioms Prepub.Payment.price_floor
#print axioms Prepub.Payment.large_one

-- Vicinal chains, true-twin exactness, vertex duplication, and clone doubling (VicinalChain, VicinalExact, VicinalCopy, ClonePrice, CloneDemand, CloneTest, CloneGap)
#print axioms Prepub.Vicinal.chain_price
#print axioms Prepub.Vicinal.strong_chain
#print axioms Prepub.Vicinal.ignore_one
#print axioms Prepub.Vicinal.exact_twins
#print axioms Prepub.Vicinal.copy_price
#print axioms Prepub.Vicinal.copy_global
#print axioms Prepub.Vicinal.split_price
#print axioms Prepub.Clone.price
#print axioms Prepub.Clone.distinct_realization
#print axioms Prepub.Clone.unit_iff
#print axioms Prepub.Clone.exact_test
#print axioms Prepub.Clone.double_iff

-- High-support and diameter-chunk target bounds (TargetDiameterSharp)
#print axioms Prepub.TargetDiam.diam_chunk_target_bound
#print axioms Prepub.TargetDiam.near_full_support_ordinary_target
#print axioms Prepub.TargetDiam.full_support_strong_target_of_order_le_pow
#print axioms Prepub.TargetDiam.high_support_ordinary_target
#print axioms Prepub.TargetDiam.class_zero_high_support_ordinary_target
#print axioms Prepub.TargetDiam.missing_two_ordinary_target
#print axioms Prepub.TargetDiam.min_ordinary_counterexample_margin
#print axioms Prepub.TargetDiam.min_strong_counterexample_margin
