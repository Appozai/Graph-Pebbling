import SevenWideShape
import SevenE1

/-! # The bounded half: seven pairs with surplus one, or six pairs with surplus two -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A failing board with positive surplus has at least three even sites, the root included. -/
theorem evens_ge_three (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {C : Board V}
    (half : piRooted G c r 1 + 1 ≤ oddCount G C + pairSum G C) (no : ¬ Delivers G C r 2) :
    3 ≤ evenCount G C := by
  obtain ⟨E,m,w,f,o,ff⟩ := fill (G := G) C
  have h := fill_free_evenCount_ge_3 c d k ff (by omega) (fails_after w no)
  have a := evenCount_add_oddCount G C
  have b := evenCount_add_oddCount G E
  omega

/-- Intermediate branch predicate: The bounded half in exact form. At most five nonroot sites are not odd. -/
def LeanTwo : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → ∀ C : Board V,
      (pairSum G C = 7 ∧ oddCount G C + pairSum G C = piRooted G c r 1 + 1 ∧
        piRooted G c r 1 ≤ G.order + 3) ∨
      (pairSum G C = 6 ∧ oddCount G C + pairSum G C = piRooted G c r 1 + 2 ∧
        piRooted G c r 1 ≤ G.order + 1) →
      3 ≤ evenCount G C → evenCount G C ≤ 6 → Delivers G C r 2

theorem small_iff_two : LeanSmall ↔ LeanTwo := by
  constructor
  · intro h V _ G c r d k C shape _ _
    have e := mass_eq_two_pairSum_add_odd G C
    exact h V G c r d k C (by omega) (by omega) (by omega) (by omega)
  · intro h V _ G c r d k C m half f hi
    apply Classical.byContradiction
    intro no
    have e := mass_eq_two_pairSum_add_odd G C
    have ev := evens_ge_three c d k half no
    have s := evenCount_add_oddCount G C
    have n := piRooted_ge_order G c r
    exact no (h V G c r d k C (by omega) ev (by omega))

/-- **Intermediate reduction of `Wide`**, as an equivalence for the one-copy law. -/
theorem lean_iff_two_and_piles : LeanDense ↔ LeanTwo ∧ LeanPiles := by
  rw [lean_iff_small_and_piles,small_iff_two]

theorem wide_of_two_and_piles (two : LeanTwo) (piles : LeanPiles) : Wide :=
  wide_of_small_and_piles (small_iff_two.2 two) piles

theorem goal_of_two_piles_core5 (two : LeanTwo) (piles : LeanPiles) (core : Core5) : Goal :=
  goal_of_wide_and_core5 (wide_of_two_and_piles two piles) core
end Seven
#print axioms Seven.evens_ge_three
#print axioms Seven.lean_iff_two_and_piles
#print axioms Seven.wide_of_two_and_piles
#print axioms Seven.goal_of_two_piles_core5
