import Thin
import Sparse
import Few
import OrbitMain

/-!
# Axiom and statement audit for the vertex-transitive two-pebbling package

Checks the exact types and axioms of every headline theorem cited in the paper.
Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

#print Cut.Target
#print NineOut.Left
#print Steep.Left
#print Thin.Left
#print Thin.Narrow
#print Sparse.Class
#print Sparse.Thin

#check @NineOut.three
#check @NineOut.board
#check @NineOut.frontier
#check @Hop.degree_nine
#check @Hop.nine
#check @Thin.closed
#check @Thin.closed_every
#check @Thin.three
#check @Thin.every
#check @Thin.frontier
#check @Wall.board
#check @Shell.flow
#check @Steep.large
#check @Steep.steep
#check @Steep.frontier
#check @Swell.large
#check @Sparse.deg_four
#check @Sparse.deg_seven
#check @Sparse.one
#check @Sparse.two
#check @Sparse.small_case
#check @Sparse.many
#check @Sparse.leaf_four
#check @Sparse.leaf_seven
#check @Few.piles
#check @Few.three
#check @Inward.half
#check @Inward.half_degree
#check @Inward.by_half
#check @Inward.crowded_root
#check @Inward.dear_graph
#check @Law.price_window
#check @Law.few_holes
#check @Law.degree
#check @Orbit.wide
#check @Cut.menger

#print axioms NineOut.three
#print axioms NineOut.board
#print axioms NineOut.frontier
#print axioms Hop.degree_nine
#print axioms Hop.nine
#print axioms Thin.closed
#print axioms Thin.closed_every
#print axioms Thin.three
#print axioms Thin.every
#print axioms Thin.frontier
#print axioms Wall.board
#print axioms Shell.flow
#print axioms Steep.large
#print axioms Steep.steep
#print axioms Steep.frontier
#print axioms Swell.large
#print axioms Sparse.deg_four
#print axioms Sparse.deg_seven
#print axioms Sparse.one
#print axioms Sparse.two
#print axioms Sparse.small_case
#print axioms Sparse.many
#print axioms Sparse.leaf_four
#print axioms Sparse.leaf_seven
#print axioms Few.piles
#print axioms Few.three
#print axioms Inward.half
#print axioms Inward.half_degree
#print axioms Inward.by_half
#print axioms Inward.crowded_root
#print axioms Inward.dear_graph
#print axioms Law.price_window
#print axioms Law.few_holes
#print axioms Law.degree
#print axioms Orbit.wide
#print axioms Cut.menger
