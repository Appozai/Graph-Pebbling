import Order
import Front
import BridgeBudget
/- What a losing board must pay for its first pebble, and the exact leftover set after the crowded-board theorem. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven
namespace Cheap
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B W : Board V}

/-- **First pebble is dear.** On a losing threshold board every part that puts one pebble on the root uses at least
(empty sites) + (price - order) + 2 pebbles. -/
theorem dear (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (le : leBoard W B) (win : Solves G W r) : zeroCount G B + (piK G c 1 - G.order) + 2 ≤ mass G W := by
  have a := TenBridge.shortfall c bad le win
  have b := piRooted_le_piK G c r 1
  have s := support_zero_sum G B
  have o := Chain.order_le G c r
  omega

/-- So a pile large enough to walk to the root alone is far away: `2^distance` is at least that amount. -/
theorem pile (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    {v : V} (big : 2 ^ Law.dst c v r ≤ B v) : zeroCount G B + (piK G c 1 - G.order) + 2 ≤ 2 ^ Law.dst c v r := by
  have a := dear c sc bad (W := single v (2 ^ Law.dst c v r)) (fun x => by
    by_cases k : x = v
    · subst k; simpa [single] using big
    · simp [single, k]) (delivers_of_walkLen G (Prepub.Demand.metric c v r).1 (by simp [single]))
  rwa [mass_single] at a

/-- The leftover graphs now also fail the crowded test at every scale, and have bounded order. -/
def Left (G : Graph V) (c : Connected G) : Prop := Front.Left G c ∧
  ∀ (r : V) (D : Nat), (∀ x y, Law.dst c x y ≤ D) →
    (∀ k, 16 * ((D+1) * 4 ^ D) ≤ Grow.ball c k r → sites G (G.adj r) < Grow.gate D k) ∧
    ∀ s, D ≤ s * s → s ≤ D → G.order ≤ 2 ^ ((4 * s + 10) * D)

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G c → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t => Front.frontier.mpr fun V _ G c tr l => ?_⟩
  apply Classical.byContradiction; intro no
  refine no (t V G c tr ⟨l, fun r D le => ?_⟩)
  have three := (l.1 r D fun x y => ⟨_, le x y, (Prepub.Demand.metric c x y).1⟩).1
  exact ⟨fun k big => Nat.lt_of_not_le fun h => no (Grow.crowd c (tr r) le (by omega) big h),
    fun s a b => Nat.le_of_not_lt fun h => no (Grow.large c (tr r) le a b (by omega) h)⟩
end Cheap
#print axioms Cheap.dear
#print axioms Cheap.pile
#print axioms Cheap.frontier
