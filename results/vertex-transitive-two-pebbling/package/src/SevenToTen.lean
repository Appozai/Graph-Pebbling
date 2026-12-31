import SevenGoalAudit

/-! A scope check for the recommended next work. This is a necessary condition on an
ordinary two-pebbling failure in the 2-connected eccentricity-at-most-3 class. -/
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Prism
namespace SevenToTen
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

/-- At least seven pairs force two deliveries at the rooted odd threshold. -/
theorem odd_seven (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    (pairs : 7 ≤ pairSum G B)
    (score : 2 * piRooted G c r 1 + 1 ≤ mass G B + oddCount G B) :
    Delivers G B r 2 := by
  apply Classical.byContradiction
  intro bad
  have m := mass_eq_two_pairSum_add_odd G B
  have n := piRooted_ge_order G c r
  have e := Seven.evenCount_add_oddCount G B
  have six := Seven.leafSix_of_sixFull Seven.sixFull_holds
  obtain ⟨L, loses, lower⟩ := Seven.law_one six c d k pairs (by omega) bad
  exact loses ((piRooted_spec G c r 1).1 L (by omega))

/-- An ordinary global failure with seven or more pairs needs enough strictly
positive even piles to make up the entire deficit in the odd score. -/
theorem failure (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    (score : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) :
    pairSum G B ≤ 6 ∨
      (pairSum G B + oddCount G B ≤ piRooted G c r 1 ∧
       2 * (piK G c 1 - (pairSum G B + oddCount G B)) + 1 ≤ evenPileCount G B) := by
  by_cases small : pairSum G B ≤ 6
  · exact .inl small
  have loss : ¬ 2 * piRooted G c r 1 + 1 ≤ mass G B + oddCount G B :=
    fun h => bad (odd_seven c d k (by omega) h)
  have := piRooted_le_piK G c r 1
  have m := mass_eq_two_pairSum_add_odd G B
  have s := support_zero_sum G B
  have o := odd_zero_evenPile_sum G B
  exact .inr (by constructor <;> omega)
end SevenToTen
#check SevenToTen.odd_seven
#check SevenToTen.failure
#print axioms SevenToTen.odd_seven
#print axioms SevenToTen.failure
