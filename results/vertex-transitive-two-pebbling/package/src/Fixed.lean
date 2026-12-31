import Compact
/- Leaf B1 with a fixed constant: order at least 2^(176 D) and degree at least a fixed polynomial in D. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Law Grow
namespace Pile
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat}

/-- The degree bound: `(192 (D+1)^3)^2 = 36864 (D+1)^6`. -/
def need (D : Nat) : Nat := 192 * ((D+1) * (D+1) * (D+1)) * (192 * ((D+1) * (D+1) * (D+1)))

theorem need_eq (D : Nat) : need D = 36864 * (D+1) ^ 6 := by
  unfold need
  rw [show 36864 = 192 * 192 from rfl, show (D+1) ^ 6 = (D+1) * (D+1) * (D+1) * ((D+1) * (D+1) * (D+1)) by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl]
  ac_rfl

/-- **B1 with a fixed constant.** Diameter at most `D`, at least `2^(176 D)` vertices and degree at least
`36864 (D+1)^6` force two-pebbling. -/
theorem fixed (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (size : 2 ^ (176 * D) ≤ G.order) (deg : need D ≤ sites G (G.adj r)) : HasGlobal2PP G c := by
  refine compact c tr le D1 fun j j1 j2 => ?_
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 192 * ((D+1) * (D+1) * (D+1)) := ⟨_, rfl⟩
  have deg' : Y * Y ≤ sites G (G.adj r) := by rw [hY]; exact deg
  rw [← hY]
  by_cases big : 2 ^ (44 * j) ≤ Y
  · refine Nat.le_trans (Nat.mul_le_mul_left Y big) (Nat.le_trans deg' (sites_mono fun u e => ?_))
    exact Nat.le_trans ((Prepub.Demand.metric c r u).2 1 (.step e (.refl _))) j1
  · apply Nat.le_of_not_lt; intro small
    have s2 : ball c j r < 2 ^ (88 * j) := by
      refine Nat.lt_of_lt_of_le small ?_
      rw [show 88 * j = 44 * j + 44 * j by omega, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨a, a1, a2, a0⟩ : ∃ a, D ≤ j * a ∧ j * a ≤ 2 * D ∧ a ≠ 0 := by
      by_cases i : j ≤ D
      · have p := Nat.div_add_mod (D + j - 1) j
        have q := Nat.mod_lt (D + j - 1) (show 0 < j by omega)
        refine ⟨(D + j - 1) / j, by omega, by omega, fun e => ?_⟩
        rw [e] at p; omega
      · exact ⟨1, by omega, by omega, by decide⟩
    have n1 := order_le_pow c tr le a1
    have n2 := Nat.pow_lt_pow_left s2 a0
    rw [← Nat.pow_mul] at n2
    have n3 : 2 ^ (88 * j * a) ≤ 2 ^ (176 * D) := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; omega)
    omega

/-- The same with the order alone. -/
theorem by_size (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D)
    (size : 2 ^ (176 * D) ≤ G.order) (more : need D ^ D < G.order) : HasGlobal2PP G c := by
  refine fixed c tr le D1 size (Nat.le_of_not_lt fun s => ?_)
  have := order_le_pow c tr le (k := 1) (a := D) (by omega)
  have := Nat.le_trans this (Nat.pow_le_pow_left (Nat.le_trans (ball_one c r) s) D)
  omega

/-- **Order alone, one constant, every diameter below `2^26`.** No degree is assumed. -/
theorem plain (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D) (DM : D < 2 ^ 26)
    (size : 2 ^ (176 * D) ≤ G.order) : HasGlobal2PP G c := by
  refine by_size c tr le D1 size (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left ?_ (by omega)) (by rw [Nat.pow_mul] at size; exact size))
  rw [need_eq]
  have a : (D+1) ^ 6 ≤ (2 ^ 26) ^ 6 := Nat.pow_le_pow_left DM 6
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 36864 a) (by decide)

/-- The leftover graphs: at order `2^(176 D)` and above only diameters from `2^26` with degree below `36864 (D+1)^6` remain. -/
def Left (G : Graph V) (c : Connected G) : Prop := Cheap.Left G c ∧
  ∀ (r : V) (D : Nat), (∀ x y, dst c x y ≤ D) → 2 ^ (176 * D) ≤ G.order →
    2 ^ 26 ≤ D ∧ sites G (G.adj r) < need D ∧ G.order ≤ need D ^ D

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G c → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t => Cheap.frontier.mpr fun V _ G c tr l => ?_⟩
  apply Classical.byContradiction; intro no
  refine no (t V G c tr ⟨l, fun r D le size => ?_⟩)
  have three := (l.1.1 r D fun x y => ⟨_, le x y, (Prepub.Demand.metric c x y).1⟩).1
  exact ⟨Nat.le_of_not_lt fun h => no (plain c (tr r) le (by omega) h size), Nat.lt_of_not_le fun h => no (fixed c (tr r) le (by omega) size h),
    Nat.le_of_not_lt fun h => no (by_size c (tr r) le (by omega) size h)⟩
end Pile
#print axioms Pile.compact
#print axioms Pile.fixed
#print axioms Pile.by_size
#print axioms Pile.plain
#print axioms Pile.need_eq
#print axioms Pile.frontier
