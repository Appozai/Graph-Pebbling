import SevenTwoHoles
import SevenCentral

/-! # Intermediate reduction of `SixLeft`
    `SixNarrow` is `SixLeft` with one more hypothesis on plain boards with two centres: some site other than the root has
    `A = 1` and `B = 0`, and there are at least three holes (`A = 0`, `B = 1`). It is equivalent to `SixLeft`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

/-- Intermediate branch predicate: `SixLeft` without the plain boards that `four_lines` settles. -/
def SixNarrow : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → ∀ A B : Board V, SixLoss G c r A B →
      ((∃ e f, TwoCentres G r B e f ∧ ¬ (Plain A B ∧ Doored G r B e ∧ Doored G r B f) ∧
          (Plain A B → (∃ g, g ≠ r ∧ A g = 1 ∧ B g = 0) ∧ 3 ≤ sites G (fun v => A v = 0 ∧ B v = 1))) ∨
        (∃ e x0, OneCentre G r B e x0 ∧ ∃ x, x ≠ x0 ∧ B x % 2 = 1 ∧ (5 ≤ B x ∨ (3 ≤ B x ∧ A x = 0)))) →
      (∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem narrow_iff_left : SixNarrow ↔ SixLeft := by
  constructor
  · intro h V _ G c r d k below A B L shape far
    refine h V G c r d k below A B L (shape.imp ?_ id) far
    rintro ⟨e,f,C,n⟩
    refine ⟨e,f,C,n,fun pl => ⟨no_plain_empty L pl C,?_⟩⟩
    apply Classical.byContradiction; intro no
    exact plain_two_holes L pl C (by omega)
  · intro h V _ G c r d k below A B L shape far
    exact h V G c r d k below A B L (shape.imp (fun ⟨e,f,C,n,_⟩ => ⟨e,f,C,n⟩) id) far

/-- The root theorem from the remaining cases. -/
theorem goal_of_narrow (five : LeafFive) (tight : TightLeft) (six : SixNarrow) : Goal :=
  goal_of_left five tight (narrow_iff_left.1 six)
end Seven
#print axioms Seven.narrow_iff_left
#print axioms Seven.goal_of_narrow
