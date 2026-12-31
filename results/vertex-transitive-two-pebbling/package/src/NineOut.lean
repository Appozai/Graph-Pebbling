import Close
import Steep
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace NineOut
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- **What is left at diameter three.** Degree at most eight, order at most 457, and connectivity plus excess at most eight. -/
theorem three (c : Connected G) (tr : TransitiveAt G r) (d : Within G r) (no : ¬ HasGlobal2PP G c) :
    TenAtoms.width G r ≤ 9 ∧ G.order ≤ 457 ∧ ∀ k, IsKConnected G k → k + (piK G c 1 - G.order) ≤ 8 := by
  have cap : TenAtoms.width G r ≤ 9 := Nat.le_of_not_lt fun l => no (Hop.degree_nine c tr d l)
  refine ⟨cap, ?_, fun k conn => Nat.le_of_not_lt fun l => no (Hop.nine c tr d conn l)⟩
  have lo : 1 ≤ TenAtoms.width G r := by
    have := sites_drop (G := G) (p := N G r) (a := r) (.inl rfl)
    change 1 ≤ sites G (N G r); omega
  let k := TenAtoms.width G r - 1
  have deg : k + 1 = TenAtoms.width G r := by unfold k; omega
  have out := outer_count tr deg d
  have sum := layer_sum G r
  have a := middle tr deg
  have j : k ≤ 8 := by omega
  have bd := Nat.mul_le_mul (show k - 1 ≤ 7 by omega) j
  have ub := Nat.mul_le_mul_right (sites G (Mid G r)) (show k - 1 ≤ 7 by omega)
  omega

/-- **Any degree.** On a vertex-transitive graph of diameter at most three, a packed failing board has
empty sites plus excess at most nine. No connectivity is assumed. -/
theorem board {B : Board V} (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) (pk : Packed G B) :
    zeroCount G B + (piK G c 1 - G.order) ≤ 9 := by
  apply Nat.le_of_not_lt; intro big
  have diam := all_centers tr d
  have a1 := piRooted_le_piK G c r 1
  have a2 := piRooted_ge_order G c r
  have a3 := support_zero_sum G B
  have root := root_empty c sc bad
  have pos : 1 ≤ G.order := by
    have a := sites_drop (G := G) (p := N G r) (a := r) (.inl rfl)
    have b := width_le_order G r
    change sites G (N G r) ≤ G.order at b; omega
  have conn : IsKConnected G 0 := ⟨by omega, fun S len => absurd len (Nat.not_lt_zero _)⟩
  obtain ⟨a, t, b, _⟩ := TenBridge.three c diam conn sc bad pk
  have := t.positive
  have hh : High G r B := fun W l w => by have := cheap_forbidden c bad W l w; omega
  obtain ⟨F⟩ := exists_frame d
  obtain ⟨v, v1, v2, v3⟩ := outside_empty c tr d sc bad pk (by omega)
  exact bad (Hop.closed_case hh pk diam (by omega) F root (by omega) ⟨v, v1, v2, v3⟩)

/-- The leftover graphs. -/
def Left (G : Graph V) (c : Connected G) : Prop := Steep.Left G c ∧
  ∀ r, Within G r → TenAtoms.width G r ≤ 9 ∧ G.order ≤ 457 ∧ ∀ k, IsKConnected G k → k + (piK G c 1 - G.order) ≤ 8

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G c → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t => Steep.frontier.mpr fun V _ G c tr l => ?_⟩
  apply Classical.byContradiction; intro no
  exact no (t V G c tr ⟨l, fun r d => three c (tr r) d no⟩)
end NineOut
#print axioms NineOut.board
#print axioms NineOut.three
#print axioms NineOut.frontier
