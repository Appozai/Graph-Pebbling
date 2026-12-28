import SevenWideSix

/-! # The remaining statement without the price
    `LeanOne` says exactly this: a board with seven or more pairs that fails two is dominated by a
    losing board of mass at least `oddCount + pairSum - 1`. The price does not occur. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Intermediate branch predicate: The price-free form. -/
def LossLaw : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, 7 ≤ pairSum G C → ¬ Delivers G C r 2 →
      ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1

/-- With seven or more pairs, surplus one or more delivers two. -/
theorem twice_of_seven (one : LeanOne) (c : Connected G) (d : Within G r) (k : IsKConnected G 2) :
    ∀ t, ∀ C : Board V, 7 ≤ pairSum G C →
      oddCount G C + pairSum G C = piRooted G c r 1 + 1 + t → Delivers G C r 2 := by
  intro t
  induction t with
  | zero =>
    intro C f q
    apply Classical.byContradiction
    intro no
    have e := mass_eq_two_pairSum_add_odd G C
    refine no (one V G c r d k ?_ C f q)
    apply Classical.byContradiction
    intro z
    exact no (twice_of_heavy c d (by omega) (by omega))
  | succ t ih =>
    intro C f q
    apply Classical.byContradiction
    intro no
    have lt := pairs_lt (piRooted_spec G c r 1).1 no
    have ex : ∃ x, C x % 2 = 1 := by
      apply Classical.byContradiction
      intro z
      have : oddCount G C = 0 := by
        unfold oddCount
        rw [filter_len_eq_total_prop]
        exact total_zero_of_all_zero fun x _ => if_neg fun q => z ⟨x,q⟩
      omega
    obtain ⟨x,od⟩ := ex
    have a := pair_less_odd (G := G) od
    have b := mass_less (G := G) (X := C) (x := x) (by omega)
    have e := mass_eq_two_pairSum_add_odd G C
    have e' := mass_eq_two_pairSum_add_odd G (less C x 1)
    exact no (delivers_mono G less_le (ih (less C x 1) (by omega) (by omega)))

/-- **The price can be removed.** -/
theorem one_iff_lossLaw : LeanOne ↔ LossLaw := by
  constructor
  · intro one V _ G r c d k C f no
    by_cases q : oddCount G C + pairSum G C ≤ piRooted G c r 1
    · have n := piRooted_ge_order G c r
      have o := evenCount_add_oddCount G C
      obtain ⟨L,m,bad⟩ := (piRooted_spec G c r 1).2 (by omega)
      exact ⟨L,bad,by omega⟩
    · exact absurd (twice_of_seven one c d k
        (oddCount G C + pairSum G C - (piRooted G c r 1 + 1)) C f (by omega)) no
  · intro law V _ G c r d k _ C f q
    apply Classical.byContradiction
    intro no
    obtain ⟨L,bad,m⟩ := law V G r c d k C f no
    exact bad ((piRooted_spec G c r 1).1 L (by omega))

/-- **`Wide` from the price-free statement alone.** -/
theorem wide_of_lossLaw (law : LossLaw) : Wide := wide_of_leanOne (one_iff_lossLaw.2 law)

theorem goal_of_lossLaw (law : LossLaw) (core : Core5) : Goal :=
  goal_of_leanOne (one_iff_lossLaw.2 law) core
end Seven
#print axioms Seven.twice_of_seven
#print axioms Seven.one_iff_lossLaw
#print axioms Seven.wide_of_lossLaw
#print axioms Seven.goal_of_lossLaw
