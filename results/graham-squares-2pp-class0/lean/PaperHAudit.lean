import TwoPPSquare
import ClassZeroSquare
import PortPrice
import LastRatio
import SilentLevel
import TargetObstruction

/-!
# Paper H Axiom Audit

Prints the axiom dependencies of every theorem cited in Paper H:
- Global-2PP bipartite squares (`WordBridge`, `BipartiteSquare`)
- Class-0 clique-tower squares and chain sweeps (`Tower`, `CliqueLift`, `LayerMoves`)
- Final-arrival silent-level sharpening (`FinalFlow`, `LastSites`)
- Strong Target obstruction (`TargetSaving`)

Expected axioms only: `propext`, `Classical.choice`, `Quot.sound`.
-/

-- Family 1: Global-2PP bipartite squares
#print axioms BipartiteSquare.word_reverse
#print axioms BipartiteSquare.word_forward
#print axioms BipartiteSquare.inside_solve
#print axioms BipartiteSquare.path_reserve
#print axioms BipartiteSquare.word_all_demands
#print axioms WordBridge.exact_global
#print axioms WordBridge.exact_one
#print axioms WordBridge.standard
#print axioms WordBridge.global_two
#print axioms WordBridge.exact_square
#print axioms WordBridge.simultaneous
#print axioms WordBridge.unbounded
#print axioms WordBridge.refutes_graham_for_global_two

-- Family 2: Class-0 clique-tower squares and layer sweeps
#print axioms CliqueLift.cover
#print axioms CliqueLift.connected
#print axioms CliqueLift.lift_play
#print axioms LayerMoves.legal_sweep
#print axioms LayerMoves.Wide.fit_step
#print axioms LayerMoves.endpoint_obstruction
#print axioms LayerMoves.spine_target
#print axioms LayerMoves.side_target
#print axioms LayerMoves.Chain.Layout.ports
#print axioms LayerMoves.Chain.Layout.upper
#print axioms LayerMoves.Chain.Layout.chain_class_zero
#print axioms Tower.fits
#print axioms Tower.order
#print axioms Tower.arrangement
#print axioms Tower.extremes
#print axioms Tower.upper
#print axioms Tower.class_zero
#print axioms Tower.all_k
#print axioms Tower.unbounded
#print axioms Tower.simultaneous
#print axioms Tower.refutes_graham_for_class_zero

-- Sharpened final-arrival and silent-level bounds
#print axioms FinalFlow.stacked
#print axioms FinalFlow.silent
#print axioms LastSites.necessary_one
#print axioms LastSites.failure
#print axioms LastSites.lower_price
#print axioms LastSites.square_bonus
#print axioms LastSites.class_zero_bonus
#print axioms LastSites.first_pair

-- Strong Target obstruction
#print axioms TargetSaving.triangular
#print axioms TargetSaving.strong_of_linear
#print axioms TargetSaving.strong_obstruction
#print axioms TargetSaving.ordinary_obstruction
#print axioms TargetSaving.class_zero_strong
#print axioms TargetSaving.word_strong
#print axioms TargetSaving.strong_squares
