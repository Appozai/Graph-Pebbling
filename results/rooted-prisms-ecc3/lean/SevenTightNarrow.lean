import SevenSpreadCount

/-! # Remaining cases, incorporating the count bound
    `TightNarrow` is `TightLeft` where a board with seven or more donor pairs, all of them single pairs of three pebbles, must
    contain a fork, a far even neighbour of a pair, or a concentrated set. It is equivalent to `TightLeft`.
    `goal_of_narrows` is the root theorem from the remaining cases. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

/-- A fork, a far even neighbour, or a concentrated set. -/
def Pattern {V : Type} [DecidableEq V] (G : Graph V) (r : V) (B : Board V) : Prop :=
  Forked G r B ∨ (∃ x e, 2 ≤ B x ∧ G.adj x e ∧ B e % 2 = 0 ∧ ¬ Close G r e) ∨
    ∃ E : V → Prop, (∀ e, E e → e ≠ r ∧ B e % 2 = 0) ∧ 2 * sites G E + 1 ≤ sites G (TiedIn G r B E)

/-- Intermediate branch predicate: `TightLeft` without the spread-out boards. -/
def TightNarrow : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → piRooted G c r 1 = G.order →
    ∀ A B : Board V, mass G A + mass G B = 2 * G.order →
      oddCount G B + pairSum G B = G.order + 1 → 7 ≤ pairSum G B + pairSum G A →
      (¬ ∃ e x0, Central G r A B e x0) →
      (7 ≤ pairSum G B → (∀ x, 2 ≤ B x → B x = 3) → Pattern G r B) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem tight_narrow_iff : TightNarrow ↔ TightLeft := by
  constructor
  · intro h V _ G c r d k below pn A B tot s f cen sat
    refine h V G c r d k below pn A B tot s f cen (fun seven three => ?_) sat
    have S := short_of_loss c (by omega) sat.1 (by omega)
    have up : HasRootedUpper G r 1 G.order := pn ▸ (piRooted_spec G c r 1).1
    exact spread_split d up S.br sat.1 s seven three
  · intro h V _ G c r d k below pn A B tot s f cen _
    exact h V G c r d k below pn A B tot s f cen

/-- **The root theorem from the remaining cases.** -/
theorem goal_of_narrows (five : LeafFive) (tight : TightNarrow) (six : SixNarrow) : Goal :=
  goal_of_narrow five (tight_narrow_iff.1 tight) six
end Seven
#print axioms Seven.tight_narrow_iff
#print axioms Seven.goal_of_narrows
