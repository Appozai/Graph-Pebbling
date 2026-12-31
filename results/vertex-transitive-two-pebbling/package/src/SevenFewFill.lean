import SevenLeast

/-! # The induction hypothesis as a tool
    `few_fill`: in a least counterexample any donor pair can be traded for two root-layer pebbles on two different sites with an even number of them.
    The new board wins, because it has as many pebbles and one pair fewer. First lemma that uses `FewWin`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

theorem few_fill {V : Type} [DecidableEq V] {G : Graph V} {c : Connected G} {r : V} {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B) {x u v : V} (px : 2 ≤ B x) (uv : u ≠ v)
    (hu : A u % 2 = 0) (hv : A v % 2 = 0) :
    Solves (Cart G K2Graph) (two (fun z => A z + (if z = u then 1 else 0) + if z = v then 1 else 0) (fun z => if z = x then B z - 2 else B z)) (r,0) := by
  have a : mass G (fun z => A z + (if z = u then 1 else 0) + if z = v then 1 else 0) = mass G A + 2 := by
    have h : (fun z => A z + (if z = u then 1 else 0) + if z = v then 1 else 0) = addBoard (addBoard A (single u 1)) (single v 1) := by
      funext z; simp only [addBoard,single]
    rw [h,mass_add,mass_add,mass_single,mass_single]
  have b : mass G (fun z => if z = x then B z - 2 else B z) + 2 = mass G B := by
    have h : B = addBoard (fun z => if z = x then B z - 2 else B z) (single x 2) := by
      funext z; simp only [addBoard,single]
      by_cases e : z = x
      · subst e; rw [if_pos rfl,if_pos rfl]; omega
      · rw [if_neg e,if_neg e]; omega
    have k := congrArg (mass G) h
    rw [mass_add,mass_single] at k; omega
  have pa : pairSum G (fun z => A z + (if z = u then 1 else 0) + if z = v then 1 else 0) = pairSum G A := by
    refine total_congr fun z _ => ?_
    show (A z + (if z = u then 1 else 0) + if z = v then 1 else 0) / 2 = A z / 2
    by_cases e : z = u
    · subst e; rw [if_pos rfl,if_neg uv]; omega
    · rw [if_neg e]
      by_cases e' : z = v
      · subst e'; rw [if_pos rfl]; omega
      · rw [if_neg e']; omega
  have pb : pairSum G (fun z => if z = x then B z - 2 else B z) + 1 = pairSum G B := by
    have one : total G.verts (fun z => if z = x then 1 else 0) = 1 := mass_single G x 1
    have h : total G.verts (fun z => (if z = x then B z - 2 else B z) / 2 + if z = x then 1 else 0) = total G.verts (fun z => B z / 2) :=
      total_congr fun z _ => by
        by_cases e : z = x
        · subst e; rw [if_pos rfl,if_pos rfl]; omega
        · rw [if_neg e,if_neg e]; omega
    rw [total_add,one] at h
    exact h
  exact few _ _ (by omega) (by omega)
end Seven
#print axioms Seven.few_fill
