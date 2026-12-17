import PebblingCore
import PaperG_K73

/-!
# Paper G Exact-Type Signature and Strict Axiom Verification Gate (`CheckAllG.lean`)
-/

open GraphPebbling.Core GraphPebbling.PaperG

example : K73Graph.order = 35 := @K73Graph_order

example : ∀ t : Triple7, (allTriple7.filter (fun u => t.disjoint u)).length = 4 :=
  @K73Graph_four_regular

example : Connected K73Graph ∧ HasDiam K73Graph 3 :=
  @K73Graph_connected_and_diam3

example : ∀ R : Triple7, ∃ e : GraphIso K73Graph K73Graph, e.toFun R = R0 :=
  @K73_vertex_transitive

example :
    ∀ {C : Board Triple7}, mass K73Graph C = 35 → ¬ Solves K73Graph C R0 →
      C R0 = 0 ∧ 2 * gMass C + 2 * zXCount C + eXCount C + 2 * zYCount C ≤ 2 :=
  @K73_key_inequality

example : HasUpperPrice K73Graph 35 := @K73_upper_35

example : mass K73Graph singletonBoard34 = 34 := @singletonBoard34_mass

example : ¬ Solves K73Graph singletonBoard34 R0 := @singletonBoard34_not_solves

example : HasExactPrice K73Graph 35 := @K73_exact_pebbling_number

example : piK K73Graph K73Graph_connected_and_diam3.1 1 = 35 := @K73_pi_eq_35

#print axioms GraphPebbling.PaperG.K73Graph_order
#print axioms GraphPebbling.PaperG.K73Graph_four_regular
#print axioms GraphPebbling.PaperG.K73Graph_connected_and_diam3
#print axioms GraphPebbling.PaperG.K73_vertex_transitive
#print axioms GraphPebbling.PaperG.single_tree_inequality
#print axioms GraphPebbling.PaperG.K73_key_inequality
#print axioms GraphPebbling.PaperG.K73_rooted_upper_35
#print axioms GraphPebbling.PaperG.K73_upper_35
#print axioms GraphPebbling.PaperG.singletonBoard34_mass
#print axioms GraphPebbling.PaperG.singletonBoard34_not_solves
#print axioms GraphPebbling.PaperG.K73_exact_pebbling_number
#print axioms GraphPebbling.PaperG.K73_pi_eq_35
