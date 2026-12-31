import SevenKnotEnd
import SevenSixStack

/-! # Intermediate reduction of the six-pair case: two centres
    `no_one_centre` removes every board with one centre. `SixTwo` is what stays. The statements are equivalent. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

/-- Intermediate branch predicate: The six-pair losses: two centres, not all pairs plain, and no single centre. -/
def SixTwo : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → ∀ A B : Board V, SixLoss G c r A B → ¬ Plain A B →
      (∃ e f, TwoCentres G r B e f) → (¬ ∃ e x0, OneCentre G r B e x0) →
      (∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem two_iff_stack : SixTwo ↔ SixStack := by
  constructor
  · intro h V _ G c r d k below A B L np shape far
    have no : ¬ ∃ e x0, OneCentre G r B e x0 := fun ⟨_,_,O⟩ => no_one_centre L d O far
    rcases shape with C | ⟨e,x0,O,_⟩
    · exact h V G c r d k below A B L np C no far
    · exact (no ⟨e,x0,O⟩).elim
  · intro h V _ G c r d k below A B L np C _ far
    exact h V G c r d k below A B L np (.inl C) far

/-- **The root theorem without T1 and without the boards with one centre.** -/
theorem goal_of_six_two (five : LeafFive) (tight : TightNarrow) (six : SixTwo) : Goal :=
  goal_of_stack five tight (two_iff_stack.1 six)
end Seven
#print axioms Seven.two_iff_stack
#print axioms Seven.goal_of_six_two
