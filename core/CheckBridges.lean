import PebblingCore
import Bridges

/-!
# Semantic Bridges Expected-Type & Axiom Verification Gate (`CheckBridges.lean`)
-/

example :
    ∀ {V : Type} (G : BipartiteSquare.Graph V) (B : GraphPebbling.Core.Board V),
      BipartiteSquare.mass G B = GraphPebbling.Core.mass (GraphPebbling.Bridges.ofBipartiteSquare G) B :=
  @GraphPebbling.Bridges.paperA_mass_iff

example :
    ∀ {V : Type} (G : BipartiteSquare.Graph V) (B : GraphPebbling.Core.Board V) (t : V),
      BipartiteSquare.Solves G B t ↔ GraphPebbling.Core.Solves (GraphPebbling.Bridges.ofBipartiteSquare G) B t :=
  @GraphPebbling.Bridges.paperA_solves_iff

example :
    ∀ {V W : Type} (G : BipartiteSquare.Graph V) (H : BipartiteSquare.Graph W)
      (B : GraphPebbling.Core.Board (V × W)) (t : V × W),
      BipartiteSquare.Solves (BipartiteSquare.Cart G H) B t ↔
        GraphPebbling.Core.Solves (GraphPebbling.Core.Cart (GraphPebbling.Bridges.ofBipartiteSquare G) (GraphPebbling.Bridges.ofBipartiteSquare H)) B t :=
  @GraphPebbling.Bridges.paperA_cart_solves_iff

example :
    ∀ (F : IncidenceSquare.FactorSystem) (C : F.FConfig) (t : F.JVert),
      F.FSolvable C t ↔ GraphPebbling.Core.Solves (GraphPebbling.Bridges.toCoreFactor F) C t :=
  @GraphPebbling.Bridges.paperB_factor_solves_iff

example :
    ∀ (F : IncidenceSquare.FactorSystem) (C : F.Config) (t : F.SqVert),
      F.Solvable C t ↔
        GraphPebbling.Core.Solves (GraphPebbling.Core.Cart (GraphPebbling.Bridges.toCoreFactor F) (GraphPebbling.Bridges.toCoreFactor F)) C t :=
  @GraphPebbling.Bridges.paperB_square_solves_iff

#print axioms GraphPebbling.Bridges.paperA_mass_iff
#print axioms GraphPebbling.Bridges.paperA_step_iff
#print axioms GraphPebbling.Bridges.paperA_reach_iff
#print axioms GraphPebbling.Bridges.paperA_solves_iff
#print axioms GraphPebbling.Bridges.paperA_connected_iff
#print axioms GraphPebbling.Bridges.paperA_cart_mass_eq
#print axioms GraphPebbling.Bridges.paperA_cart_solves_iff
#print axioms GraphPebbling.Bridges.paperB_factor_mass_eq
#print axioms GraphPebbling.Bridges.paperB_factor_step_iff
#print axioms GraphPebbling.Bridges.paperB_factor_reach_iff
#print axioms GraphPebbling.Bridges.paperB_factor_solves_iff
#print axioms GraphPebbling.Bridges.paperB_square_mass_eq
#print axioms GraphPebbling.Bridges.paperB_square_step_iff
#print axioms GraphPebbling.Bridges.paperB_square_reach_iff
#print axioms GraphPebbling.Bridges.paperB_square_solves_iff
