import OrderComplete
import HarvestSmall
import GrowthWindow

-- Exact theorem types for Paper K headline results
#check @ThreeOrder.order_bound
#check @ThreeOrder.diameter_three
#check @ThreeOrder.rooted_order_bound
#check @ThreeOrder.every_board
#check @ThreeOrder.simultaneous_hits

#check @TriGrowth.diameter
#check @TriGrowth.Small.improved
#check @TriGrowth.lower
#check @TriGrowth.Small.witness34
#check @TriGrowth.Small.gap_family
#check @TriGrowth.concrete
#check @TriGrowth.unbounded
#check @TriGrowth.refutes_increment
#check @TriGrowth.refutes_affine

#check @Prepub.cheap3
#check @Prepub.increment3
#check @Prepub.stack_lower
#check @Prepub.large_increment
#check @Prepub.growth_window
#check @Prepub.small_order_growth
#check @Prepub.all_t_bound

-- Axiom audits (must contain only propext, Classical.choice, Quot.sound)
#print axioms ThreeOrder.order_bound
#print axioms ThreeOrder.diameter_three
#print axioms ThreeOrder.rooted_order_bound
#print axioms ThreeOrder.every_board
#print axioms ThreeOrder.simultaneous_hits
#print axioms ThreeOrder.records
#print axioms ThreeOrder.Shape.classification
#print axioms ThreeOrder.settle_batch
#print axioms ThreeOrder.five_paths

#print axioms TriGrowth.diameter
#print axioms TriGrowth.step
#print axioms TriGrowth.bounded
#print axioms TriGrowth.lower
#print axioms TriGrowth.upper
#print axioms TriGrowth.Small.all_roots
#print axioms TriGrowth.Small.improved
#print axioms TriGrowth.Small.witness34
#print axioms TriGrowth.Small.gap_family
#print axioms TriGrowth.concrete
#print axioms TriGrowth.unbounded
#print axioms TriGrowth.refutes_increment
#print axioms TriGrowth.refutes_affine

#print axioms Prepub.cheap3
#print axioms Prepub.increment3
#print axioms Prepub.stack_lower
#print axioms Prepub.large_increment
#print axioms Prepub.growth_window
#print axioms Prepub.small_order_growth
#print axioms Prepub.all_t_bound
