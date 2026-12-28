import IntervalExact
import StackStable
import MixedOffset

/-!
# Paper X Audit (`PaperXAudit.lean`)

Exports `#print axioms` checks for the core declarations cited in
Paper X: *Eventual Linearity with an Explicit Threshold and Products of Fixed Graphs*.
Note: `MixedOffset` transitively imports `MixedTail`, `MixedLift`, `MixedShift`,
`MixedCosts`, `MixedExchange`, `StackStable`, `DemandProduct`, `DemandLinear`,
`DemandMetric`, and `DemandBudget`; `IntervalExact` imports `FixedProducts`,
`IntervalTail`, `IntervalRows`, `IntervalFund`, `IntervalPrice`, and `DemandProduct`.
-/

-- Section: Fixed-factor Cartesian product theorem & interval equality characterization
#print axioms Prepub.Demand.ignore_one
#print axioms Prepub.Demand.interval_necessary
#print axioms Prepub.Demand.size_price
#print axioms Prepub.Demand.fund
#print axioms Prepub.Demand.interval_pile
#print axioms Prepub.Demand.shortcut
#print axioms Prepub.Demand.interval_tail
#print axioms Prepub.Demand.full_window
#print axioms Prepub.Demand.eventually_left
#print axioms Prepub.Demand.swap_price
#print axioms Prepub.Demand.finite_rectangle
#print axioms Prepub.Demand.eventual_cartesian
#print axioms Prepub.Demand.no_fixed_witness
#print axioms Prepub.Demand.interval_sufficient
#print axioms Prepub.Demand.tight_iff
#print axioms Prepub.Demand.eventually_tight_iff
#print axioms Prepub.Demand.product_intervals
#print axioms Prepub.Demand.product_tight_iff

-- Section: Explicit stacked eventual linearity (onset t >= 3n^2)
#print axioms Prepub.Table.record
#print axioms Prepub.Table.execute
#print axioms Prepub.Table.light_table
#print axioms Prepub.Table.optimal
#print axioms Prepub.Table.sparse
#print axioms Prepub.Table.drop_one
#print axioms Prepub.Table.strip_large
#print axioms Prepub.Table.strip_distant
#print axioms Prepub.Table.drop_distant
#print axioms Prepub.Table.near_hit
#print axioms Prepub.Table.large_pile
#print axioms Prepub.Table.repeat_loss
#print axioms Prepub.Table.fixed_source
#print axioms Prepub.Table.later_upper
#print axioms Prepub.Table.rooted_tail
#print axioms Prepub.Table.global_witness
#print axioms Prepub.Table.global_tail

-- Section: Uniform mixed-pattern linearity, exchange, and offset invariance
#print axioms Prepub.Demand.block_size
#print axioms Prepub.Demand.drop_units
#print axioms Prepub.Demand.drop_block
#print axioms Prepub.Demand.exchange_stack
#print axioms Prepub.Demand.exchange_list
#print axioms Prepub.Demand.escape
#print axioms Prepub.Demand.maximal_pile
#print axioms Prepub.Demand.no_discount
#print axioms Prepub.Demand.same_costs
#print axioms Prepub.Demand.reverse_block
#print axioms Prepub.Demand.reverse_unit
#print axioms Prepub.Demand.extend_any
#print axioms Prepub.Demand.uniform_size
#print axioms Prepub.Demand.uniform_pile
#print axioms Prepub.Demand.uniform_witness
#print axioms Prepub.Demand.uniform_upper
#print axioms Prepub.Demand.uniform_ray
#print axioms Prepub.Demand.supporting_site
#print axioms Prepub.Demand.correction_eq

-- Section: Demand price window, exact linear tails, and tensor product slopes
#print axioms Prepub.Demand.allocate
#print axioms Prepub.Demand.budget_upper
#print axioms Prepub.Demand.window
#print axioms Prepub.Demand.from_pile
#print axioms Prepub.Demand.add_large
#print axioms Prepub.Demand.linear_tail
#print axioms Prepub.Demand.distribution_tail
#print axioms Prepub.Demand.stack_floor
#print axioms Prepub.Demand.stack_window
#print axioms Prepub.Demand.stack_tail
#print axioms Prepub.Demand.cart_dist
#print axioms Prepub.Demand.cart_diam
#print axioms Prepub.Demand.tensor_mass
#print axioms Prepub.Demand.tensor_bill
#print axioms Prepub.Demand.tensor_slope
#print axioms Prepub.Demand.product_tail
#print axioms Prepub.Demand.stack_product_tail
