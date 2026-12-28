import SevenSixPlain
import SevenTightNarrow

/-! # T1 closed: remaining subcases of the six-pair case
    `SixStack` is `SixLeft` without the plain boards. With `six_plain` no plain board with two centres is a loss, and
    `SixLoss.no_crown` already excludes plain boards with one centre. The two statements are equivalent. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

/-- Intermediate branch predicate: The six-pair losses with a stack or with a pair that has no pebble of `A` under it. -/
def SixStack : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → ∀ A B : Board V, SixLoss G c r A B → ¬ Plain A B →
      ((∃ e f, TwoCentres G r B e f) ∨
        (∃ e x0, OneCentre G r B e x0 ∧ ∃ x, x ≠ x0 ∧ B x % 2 = 1 ∧ (5 ≤ B x ∨ (3 ≤ B x ∧ A x = 0)))) →
      (∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem stack_iff_left : SixStack ↔ SixLeft := by
  constructor
  · intro h V _ G c r d k below A B L shape far
    refine h V G c r d k below A B L (fun pl => ?_) (shape.imp (fun ⟨e,f,C,_⟩ => ⟨e,f,C⟩) id) far
    rcases shape with ⟨e,f,C,_⟩ | ⟨e,x0,O,x,_,o,q⟩
    · exact six_plain L d pl C
    · have := pl x (by omega); omega
  · intro h V _ G c r d k below A B L np shape far
    exact h V G c r d k below A B L (shape.imp (fun ⟨e,f,C⟩ => ⟨e,f,C,fun q => np q.1⟩) id) far

/-- **The root theorem without T1.** -/
theorem goal_of_stack (five : LeafFive) (tight : TightNarrow) (six : SixStack) : Goal :=
  goal_of_left five (tight_narrow_iff.1 tight) (stack_iff_left.1 six)
end Seven
#print axioms Seven.stack_iff_left
#print axioms Seven.goal_of_stack
