import SevenOneEnd
import SevenFarZero

/-! # `FarLeft 1` closed, and the remaining cases of `Goal`
    `far_W1_false`: one unit away from the near centre is no loss. The cases: `e` joined to the root by odd sites (`one_joined`); not joined and
    `f` full (`one_big_f`); not joined and `f` empty (`one_empty`).
    `farLeft_one`: the part of weight one exactly as stated in `SevenParts`. The price of the board, the few-pebble wins and edge-maximality are not used.
    `goal_iff_four`, `goal_iff_four_sharp`: `Goal` is equivalent to the other four parts. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedVariables false
set_option autoImplicit false

open Classical in
theorem FarCtx.far_W1_false {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {c : Connected G} {e f g h : V} (ctx : FarCtx G c r A B e f g h)
    (w1 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) = 1) : False := by
  obtain ⟨⟨x0,y,O⟩,w5⟩ := ctx.one_setup w1
  by_cases weR : Way G (fun v => B v % 2 = 1) r e
  · exact ctx.one_joined O w5 weR
  · by_cases bf : 2 ≤ B f
    · exact ctx.one_big_f O w5 weR bf
    · exact ctx.one_empty O w5 weR (by have := ctx.C.ef; omega)

theorem farLeft_one : FarLeft 1 := by
  intro V _ G c r A B m few e f g h ctx w sat
  exact ctx.far_W1_false (Eq.trans (total_congr fun x _ => FarCtx.ite_any (P:=2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e) _ _ _ _) w)

theorem goal_iff_four : Goal ↔ NearLeft ∧ FarLeft 2 ∧ ManyTight ∧ ManyDouble := by
  rw [goal_iff_five]
  exact ⟨fun ⟨a,_,c,d,e⟩ => ⟨a,c,d,e⟩,fun ⟨a,c,d,e⟩ => ⟨a,farLeft_one,c,d,e⟩⟩

theorem goal_iff_four_sharp : Goal ↔ NearSharp ∧ FarLeft 2 ∧ ManySharp ∧ ManyDouble := by
  rw [goal_iff_four,nearLeft_iff,manyTight_iff]
end Seven
#print axioms Seven.farLeft_one
#print axioms Seven.goal_iff_four
#print axioms Seven.goal_iff_four_sharp
