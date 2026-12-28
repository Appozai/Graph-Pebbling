import SevenTwoLast
import SevenManyDouble

/-! # `FarLeft 2` closed, and the remaining cases of `Goal`
    `far_W2_false`: two units away from the near centre are no loss. The cases: `e` not joined to the root by odd sites (`two_unjoined`), or joined (`jo_false`).
    `farLeft_two`: the part of weight two exactly as stated in `SevenParts`. The price of the board, the few-pebble wins and edge-maximality are not used.
    `goal_iff_two`, `goal_iff_two_sharp`: `Goal` is equivalent to the other two parts (`ManyDouble` is closed in `SevenManyDouble`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedVariables false
set_option autoImplicit false

open Classical in
theorem FarCtx.far_W2_false {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {c : Connected G} {e f g h : V} (ctx : FarCtx G c r A B e f g h)
    (w2 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) = 2) : False := by
  obtain ⟨⟨x1,x2,y,T⟩,w4⟩ := ctx.two_away w2
  by_cases weR : Way G (Ov B) r e
  · exact ctx.jo_false T w4 (ctx.two_jo T w4 weR)
  · exact ctx.two_unjoined T w4 weR

theorem farLeft_two : FarLeft 2 := by
  intro V _ G c r A B m few e f g h ctx w sat
  exact ctx.far_W2_false (Eq.trans (total_congr fun x _ => FarCtx.ite_any (P:=2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e) _ _ _ _) w)

theorem goal_iff_two : Goal ↔ NearLeft ∧ ManyTight := by
  rw [goal_iff_three]
  exact ⟨fun ⟨a,_,d⟩ => ⟨a,d⟩,fun ⟨a,d⟩ => ⟨a,farLeft_two,d⟩⟩

theorem goal_iff_two_sharp : Goal ↔ NearSharp ∧ ManySharp := by
  rw [goal_iff_two,nearLeft_iff,manyTight_iff]
end Seven
#print axioms Seven.farLeft_two
#print axioms Seven.goal_iff_two
#print axioms Seven.goal_iff_two_sharp
