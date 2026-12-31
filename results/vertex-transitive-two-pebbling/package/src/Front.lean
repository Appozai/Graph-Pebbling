import Frontier
import LawMain
/- Summary of the remaining cases after the averaging law, as one equivalence. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven
namespace Front
set_option autoImplicit false

/-- The leftover graphs. Ratio, connectivity and price must fail the averaging test, on top of the earlier conditions. -/
def Left {V : Type} [DecidableEq V] (G : Graph V) (c : Connected G) : Prop := Frontier.Left G ∧
  ∀ (r : V) (D : Nat), (∀ x y, Law.dst c x y ≤ D) →
    TenAtoms.width G r + 2 < 3 * 4 ^ D ∧ piK G c 1 ≤ G.order + 4 ^ D ∧
    ∀ R k, Law.Ratio c D r R → IsKConnected G k → k + 2 * (piK G c 1 - G.order) + 1 < 2 * R

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G c → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t => Frontier.frontier.mpr fun V _ G c tr l => ?_⟩
  apply Classical.byContradiction; intro no
  refine no (t V G c tr ⟨l, fun r D le => ⟨?_, (Law.price_window c tr le r).2, fun R k ra conn => ?_⟩⟩)
  · have three := (l r D fun x y => ⟨_, le x y, (Prepub.Demand.metric c x y).1⟩).1
    exact Nat.lt_of_not_le fun h => no (Law.degree c (tr r) le (by omega) h)
  · exact Nat.lt_of_not_le fun h => no (Law.by_ratio c (tr r) le ra conn h)
end Front
#print axioms Front.frontier
