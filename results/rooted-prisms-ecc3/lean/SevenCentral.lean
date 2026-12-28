import SevenOneCentre
import SevenSplitLeaf

/-! # `WideTight` without the boards that have one centre
    `Central`: no pile in the root layer, and all donor pairs but at most one sit plainly around one even site `e` that is
    their only even neighbour. `central_wins`: such a board of `WideTight` wins, for every number of pairs and every order.
    `TightLeft` is `WideTight` without these boards; `tight_iff_left`: the two statements are equivalent. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- All donor pairs but the one at `x0` sit plainly around the centre `e`. -/
structure Central (G : Graph V) (r : V) (A B : Board V) (e x0 : V) : Prop where
  one : ∀ v, A v ≤ 1
  er : e ≠ r
  ee : B e % 2 = 0
  pair : B x0 ≤ 3
  plain : PlainOff A B x0
  near : ∀ x, x ≠ x0 → 2 ≤ B x → G.adj x e
  only : ∀ x w, x ≠ x0 → 2 ≤ B x → G.adj x w → B w % 2 = 0 → w = e

/-- **A board of `WideTight` with one centre wins.** -/
theorem central_wins (c : Connected G) (d : Within G r) {A B : Board V} (pn : piRooted G c r 1 = G.order)
    (tot : mass G A + mass G B = 2 * G.order) (s : oddCount G B + pairSum G B = G.order + 1)
    (seven : 7 ≤ pairSum G B + pairSum G A) {e x0 : V} (O : Central G r A B e x0) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  classical
  apply Classical.byContradiction
  intro bad
  have S := short_of_loss c (by omega) bad (by omega)
  have br := S.br
  have none : pairSum G A = 0 := total_zero_of_all_zero (fun v _ => by have := O.one v; omega)
  have eB := mass_eq_two_pairSum_add_odd G B
  have fail : ¬ Delivers G B r 2 := fun q => bad (solves1 q)
  have five : pairSum G B ≤ sites G (fun x => x ≠ x0 ∧ 2 ≤ B x) + 1 := by
    have le : pairSum G B ≤ sites G (fun x => x ≠ x0 ∧ 2 ≤ B x) + sites G (fun x => x = x0) := by
      unfold sites pairSum
      rw [← total_add]
      refine total_le_total fun v _ => ?_
      by_cases e : v = x0
      · subst e; have := O.pair; simp; omega
      · by_cases h : 2 ≤ B v
        · have := (O.plain v e h).1; simp [e,this]
        · simp [e,h]; omega
    rw [sites_eq] at le; exact le
  have load : ∀ x, x ≠ x0 ∧ 2 ≤ B x → Pump G r A B e x := fun x h => by
    have p := O.plain x h.1 h.2
    exact ⟨by omega,by omega,O.near x h.1 h.2,fun q => by rw [q,br] at h; omega⟩
  have z := sites_empty (G:=G) r O.one
  refine Crown.false (G:=G) (r:=r) (A:=A) (B:=B) (e:=e) (X:=fun x => x ≠ x0 ∧ 2 ≤ B x) (k:=pairSum G B - 1)
    ⟨bad,S.ar,br,O.er,load,fun x h a => pair_off_root S.up (by omega) fail h.2 a,by omega,by omega,
      fun x w h a => ?_,O.ee,d,by omega,fun q => by omega⟩
  by_cases o : B w % 2 = 0
  · exact .inl (O.only x w h.1 h.2 a o)
  · exact .inr (by omega)

/-- Intermediate branch predicate: `WideTight` without the boards that have one centre. -/
def TightLeft : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → piRooted G c r 1 = G.order →
    ∀ A B : Board V, mass G A + mass G B = 2 * G.order →
      oddCount G B + pairSum G B = G.order + 1 → 7 ≤ pairSum G B + pairSum G A →
      (¬ ∃ e x0, Central G r A B e x0) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem tight_iff_left : WideTight ↔ TightLeft := by
  constructor
  · intro h V _ G c r d k below pn A B tot s f _
    exact h V G c r d k below pn A B tot s f
  · intro h V _ G c r d k below pn A B tot s f sat
    refine h V G c r d k below pn A B tot s f ?_ sat
    rintro ⟨e,x0,O⟩
    exact sat.1 (central_wins c d pn tot s f O)

/-- **Intermediate reduction target for the rooted prism theorem.** -/
theorem goal_of_left (five : LeafFive) (tight : TightLeft) (six : SixLeft) : Goal :=
  goal_of_five five (tight_iff_left.2 tight) (coreSix_iff_left.2 six)

/-- The last two are necessary. -/
theorem left_of_goal (goal : Goal) : TightLeft ∧ SixLeft :=
  ⟨tight_iff_left.1 (tight_of_goal goal),coreSix_iff_left.1 (goal_iff_wide_and_coreSix.1 goal).2⟩
end Seven
#print axioms Seven.central_wins
#print axioms Seven.tight_iff_left
#print axioms Seven.goal_of_left
#print axioms Seven.left_of_goal
