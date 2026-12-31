import Steep
/- **Failing boards with a dear first pebble have many piles.** Every pile that could walk to the root alone would be too cheap. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Law Sym
namespace Few
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} {B : Board V}

/-- On a failing board with `z + x + 2 > 2^dist`, the pile at that site is smaller than `2^dist`. -/
theorem small_pile (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    {v : V} (dear : 2 ^ dst c v r < zeroCount G B + (piK G c 1 - G.order) + 2) : B v + 1 ≤ 2 ^ dst c v r :=
  Nat.lt_of_not_le fun big => Nat.not_le_of_lt dear (Cheap.pile c sc bad big)

/-- **Pile count.** With `z` empty sites, `x = price - order`, and `z + x + 2 > 2^D`, a failing board satisfies
`2 (z + x) + 1 ≤ (number of piles) * (2^D - 2)`. -/
theorem piles (c : Connected G) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (dear : 2 ^ D < zeroCount G B + (piK G c 1 - G.order) + 2) :
    2 * (zeroCount G B + (piK G c 1 - G.order)) + 1 ≤ sites G (fun v => 2 ≤ B v) * (2 ^ D - 2) := by
  classical
  have two : 2 ≤ 2 ^ D := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) D1)
  have each : ∀ v, B v ≤ (if B v = 0 then 0 else 1) + (if 2 ≤ B v then 1 else 0) * (2 ^ D - 2) := fun v => by
    have a := small_pile c sc bad (v := v) (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (le v r)) dear)
    have b : 2 ^ dst c v r ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (le v r)
    by_cases k : 2 ≤ B v
    · rw [ite_eq_left k, ite_eq_right (by omega)]; omega
    · rw [ite_eq_right k]; split <;> omega
  have t := total_le_total (xs := G.verts) fun v _ => each v
  rw [total_add, scale_right] at t
  have s := support_zero_sum G B
  have o := Chain.order_le G c r
  have u : (total G.verts fun v => if B v = 0 then 0 else 1) + zeroCount G B = G.order := by
    rw [Cut.zeros, ← Seven.total_one (G := G)]; unfold sites
    rw [← total_add]; exact total_congr fun v _ => by split <;> rfl
  have m : mass G B = total G.verts B := rfl
  have e : sites G (fun v => 2 ≤ B v) = total G.verts fun v => if 2 ≤ B v then 1 else 0 := by
    unfold sites; exact total_congr fun v _ => by by_cases k : 2 ≤ B v <;> simp [k]
  rw [e]; omega

/-- **P2′ when `z + x ≥ 2^D - 1`.** A failing board there has at least three piles. Any connected graph. -/
theorem three (c : Connected G) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (dear : 2 ^ D < zeroCount G B + (piK G c 1 - G.order) + 2) : 3 ≤ sites G (fun v => 2 ≤ B v) := by
  have a := piles c le D1 sc bad dear
  have two : 2 ≤ 2 ^ D := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) D1)
  apply Nat.le_of_not_lt; intro few
  have b := Nat.mul_le_mul_right (2 ^ D - 2) (show sites G (fun v => 2 ≤ B v) ≤ 2 by omega)
  omega
end Few
#print axioms Few.piles
#print axioms Few.three
