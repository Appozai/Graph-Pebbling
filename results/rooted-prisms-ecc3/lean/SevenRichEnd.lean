import SevenRich
import SevenSidesEnd

/-! # One statement for `LeafFive` and `TightNarrow`
    Put the pairs of the root layer into the donor layer: `up A B`. In the range of `Wide` this board is costly, so the count of rich doors
    applies, with no use of the seven-pair leaf.
    `loss_rich`: every loss in the range of `Wide` has at least `(p - n) + s + 1` rich doors, so at least two.
    `RichLeft`: no edge-maximal loss in that range has that many rich doors.
    `wide_iff_rich`: `Wide` and `RichLeft` are the same statement.
    `goal_iff_rich`: `Goal ↔ RichLeft ∧ SixSides`. So `LeafFive` and `TightNarrow` are replaced by one statement, and both open statements
    are now necessary as well as sufficient. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false

section
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

theorem loss_rich (c : Connected G) (d : Within G r) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (wide : 8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1))
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    Costly G r (addBoard B (halfFloor A)) ∧
      oddCount G B + pairSum G B + 1 ≤ G.order + sites G (Rich G r (addBoard B (halfFloor A))) := by
  have up := (piRooted_spec G c r 1).1
  have gap := gap_pos up bad big
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  have h := halves_mono (G := G) le
  have ev := evenCount_add_oddCount G (addBoard B (halfFloor A))
  have co : Costly G r (addBoard B (halfFloor A)) := costly_of_big up (by omega) (drop_fails bad)
  have k := rich_doors d co (costly_root co)
  exact ⟨co,by omega⟩
end

/-- Intermediate branch predicate: In the range of `Wide`: no edge-maximal loss with `(p - n) + s + 1` rich doors. -/
def RichLeft : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
      piRooted G c r 1 + 1 ≤ oddCount G B + pairSum G B →
      8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) →
      oddCount G B + pairSum G B ≤ G.order + 2 →
      Costly G r (addBoard B (halfFloor A)) →
      oddCount G B + pairSum G B + 1 ≤ G.order + sites G (Rich G r (addBoard B (halfFloor A))) →
      (∃ w w', w ≠ w' ∧ Rich G r (addBoard B (halfFloor A)) w ∧ Rich G r (addBoard B (halfFloor A)) w') →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem two_of_sites {V : Type} [DecidableEq V] {G : Graph V} {P : V → Prop} (h : 2 ≤ sites G P) : ∃ w w', w ≠ w' ∧ P w ∧ P w' := by
  obtain ⟨w,p⟩ := sites_some (by omega : 1 ≤ sites G P)
  have k := sites_drop (G:=G) p
  obtain ⟨w',p',ne⟩ := sites_some (by omega : 1 ≤ sites G (fun v => P v ∧ v ≠ w))
  exact ⟨w,w',ne.symm,p,p'⟩

/-- **`Wide` is exactly `RichLeft`.** -/
theorem wide_iff_rich : Wide ↔ RichLeft := by
  constructor
  · intro h V _ G c r d k below A B big a b s _ _ _
    exact h V G c r d k below A B big a b (by have := piRooted_ge_order G c r; omega)
  · intro h V _ G c r d k below A B big a b _ sat
    obtain ⟨co,n⟩ := loss_rich c d big b sat.1
    have pn := piRooted_ge_order G c r
    exact h V G c r d k below A B big a b (loss_slack c d k big b sat.1) co n (two_of_sites (G:=G) (P:=Rich G r (addBoard B (halfFloor A))) (by omega)) sat

/-- **Two reduced statements, both necessary.** -/
theorem goal_iff_rich : Goal ↔ RichLeft ∧ SixSides :=
  goal_iff_wide_and_coreSix.trans (and_congr wide_iff_rich
    (coreSix_iff_left.trans (stack_iff_left.symm.trans (two_iff_stack.symm.trans sides_iff_two.symm))))

/-- Reduction of `RichLeft` to `LeafFive` and `TightNarrow`. -/
theorem rich_of_old (five : LeafFive) (tight : TightNarrow) : RichLeft :=
  wide_iff_rich.1 (wide_of_five five (tight_iff_left.2 (tight_narrow_iff.1 tight)))
end Seven
#print axioms Seven.loss_rich
#print axioms Seven.wide_iff_rich
#print axioms Seven.goal_iff_rich
#print axioms Seven.rich_of_old
