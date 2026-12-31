import Near
import Fixed
/- The exact leftover set after the crowding law. Bookkeeping of the closures, not progress by itself. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Law
namespace Inward
set_option autoImplicit false

/-- Leftover graphs also fail the three tests of `Near`. -/
def Left {V : Type} [DecidableEq V] (G : Graph V) (c : Connected G) : Prop := Pile.Left G c ∧
  ∀ (r : V) (D : Nat), (∀ x y, dst c x y ≤ D) → 1 ≤ D →
    2 * TenAtoms.width G r + 5 < 3 * 4 ^ D ∧
    (IsKConnected G 1 → 2 ^ D ≤ piK G c 1 - G.order + 2 → 2 * (piK G c 1 - G.order) + 2 < near c D r) ∧
    ∀ k, IsKConnected G k → k + (piK G c 1 - G.order) + 1 < 4 ^ D

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G c → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t => Pile.frontier.mpr fun V _ G c tr l => ?_⟩
  apply Classical.byContradiction; intro no
  exact no (t V G c tr ⟨l, fun r D le D1 => ⟨Nat.lt_of_not_le fun h => no (half_degree c (tr r) le D1 h),
    fun conn x1 => Nat.lt_of_not_le fun h => no (dear_graph c (tr r) le D1 conn x1 h),
    fun _ conn => Nat.lt_of_not_le fun h => no (by_half c (tr r) le conn h)⟩⟩)
end Inward
#print axioms Inward.frontier
