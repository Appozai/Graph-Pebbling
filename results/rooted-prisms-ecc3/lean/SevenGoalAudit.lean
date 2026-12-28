import SevenSixGoal

/-! # Audit: Rooted Prism Theorem (`Seven.Goal`)

    `goal_unfolded` states the result with every name of this project spelled out down to `piRooted`, `Cart` and `K2Graph`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven

/-- For every finite simple graph `G` that is connected and 2-vertex-connected, and every root `r` with all vertices at distance at
    most 3: the rooted pebbling number of `G □ K₂` at `(r,0)` is at most twice the rooted pebbling number of `G` at `r`. -/
theorem goal_unfolded (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V) (d : Within G r) (k : IsKConnected G 2) :
    piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r, 0) 1 ≤ 2 * piRooted G c r 1 := goal_holds V G c r d k

end Seven
#print Seven.Goal
#print Prepub.Prism.Within
#print GraphPebbling.PaperD.IsKConnected
#print GraphPebbling.Core.Graph
#print axioms Seven.goal_unfolded
#print axioms Seven.goal_holds
#print axioms Seven.sixFull_holds
#print axioms Seven.FFFs.delivers_two
#print axioms Seven.FFHH.delivers_two
#print axioms Seven.Sext.All.closed
