import SevenWideFree

/-! # The last statement for `Wide`, with every reduction applied at once
    A counterexample with the fewest pairs stays one when edges are added, so it may be taken
    edge-maximal and rigid together. The price does not occur. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Intermediate branch predicate: No edge-maximal board with seven or more pairs fails two while every board of mass at
    least `oddCount + pairSum - 1` wins. With eight or more pairs the board is also rigid. -/
def LossCore : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, 7 ≤ pairSum G C → C r = 0 →
      (∀ L : Board V, oddCount G C + pairSum G C ≤ mass G L + 1 → Solves G L r) →
      (∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W) →
      (pairSum G C = 7 ∨ (8 ≤ pairSum G C ∧ FillFree G C ∧ PileShape G r C)) →
      ¬ EdgeMaximal (fun H => Delivers H C r 2) G

theorem lossLaw_iff_core : LossLaw ↔ LossCore := by
  constructor
  · intro law V _ G r c d k C f _ all _ _ sat
    obtain ⟨L,bad,m⟩ := law V G r c d k C f sat.1
    exact bad (all L m)
  · intro core V _ G r c d k C f no
    have main : ∀ m, ∀ (G : Graph V), Connected G → Within G r → IsKConnected G 2 →
        ∀ C : Board V, pairSum G C = m → 7 ≤ m → ¬ Delivers G C r 2 →
          ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro G c d k C f big no
        apply Classical.byContradiction
        intro none
        obtain ⟨H,x,sat⟩ := exists_edgeMaximal (fun H => Delivers H C r 2) G no
        have cH := x.connected c
        have dH := x.within d
        have kH := x.kConnected k
        have fH : pairSum H C = m := (x.pairSum C).trans f
        have oH := x.oddCount C
        have all : ∀ L : Board V, oddCount H C + pairSum H C ≤ mass H L + 1 → Solves H L r := by
          intro L le
          apply Classical.byContradiction
          intro bad
          rw [x.mass L] at le
          exact none ⟨L,fun w => bad (x.solves w),by omega⟩
        have up : HasRootedUpper H r 1 (oddCount H C + pairSum H C - 1) := by
          intro L le
          exact all L (by omega)
        have e := mass_eq_two_pairSum_add_odd H C
        have cost : ∀ W, leBoard W C → Solves H W r → pairSum H C + 2 ≤ mass H W := by
          intro W le win
          have := light up le win sat.1
          omega
        have co : Costly H r C := fun W le win => by have := cost W le win; omega
        refine core V H r cH dH kH C (by omega) (costly_root co) all cost ?_ sat
        by_cases seven : m = 7
        · exact Or.inl (by omega)
        · have less_f : ∀ D : Board V, ¬ Delivers H D r 2 → pairSum H D + 1 = pairSum H C →
              oddCount H D + pairSum H D = oddCount H C + pairSum H C → False := by
            intro D nD a b
            obtain ⟨L,bad,l⟩ := ih (pairSum H D) (by omega) H cH dH kH D rfl (by omega) nD
            exact bad (all L (by omega))
          have odd : ∀ v, C v = 0 ∨ C v % 2 = 1 := by
            intro v
            apply Classical.byContradiction
            intro z
            have a := pair_less_even (G := H) (C := C) (x := v) (by omega) (by omega)
            have b := mass_less (G := H) (X := C) (x := v) (by omega)
            have t := mass_eq_two_pairSum_add_odd H (less C v 1)
            exact less_f (less C v 1) (fun h => sat.1 (delivers_mono H less_le h)) a (by omega)
          have ff : ∀ u v, 2 ≤ C u → H.adj u v → C v % 2 = 1 := by
            intro u v p a
            apply Classical.byContradiction
            intro z
            obtain ⟨E,w,g,o⟩ := fill_one a p (by omega)
            exact less_f E (fails_after w sat.1) g (by omega)
          exact Or.inr ⟨by omega,⟨odd,ff⟩,pile_shape dH co ⟨odd,ff⟩⟩
    exact main _ G c d k C rfl f no

/-- **`Wide` from the last statement.** -/
theorem wide_of_lossCore (core : LossCore) : Wide := wide_of_lossLaw (lossLaw_iff_core.2 core)

/-- **Intermediate reduction target for the rooted prism theorem.** -/
theorem goal_of_lossCore (core : LossCore) (five : Core5) : Goal :=
  goal_of_wide_and_core5 (wide_of_lossCore core) five
end Seven
#print axioms Seven.lossLaw_iff_core
#print axioms Seven.wide_of_lossCore
#print axioms Seven.goal_of_lossCore
