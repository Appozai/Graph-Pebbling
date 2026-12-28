import SevenFarRepair
import SevenRaised

/-! # `FarLeft 0` from the far-centre proof, and the remaining cases of `Goal`
    `farLeft_zero`: `FarCtx.far_W0_false` holds for every graph, so the part of weight zero is closed as stated in `SevenParts`, with every
    hypothesis of that statement (some of them are not used).
    `goal_iff_five`: `Goal` is equivalent to the other five parts. `goal_iff_five_sharp`: the same with the sharper near and tight parts. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedVariables false
set_option autoImplicit false

theorem farLeft_zero : FarLeft 0 := by
  intro V _ G c r A B m few e f g h ctx w sat
  exact ctx.far_W0_false (Eq.trans (total_congr fun x _ => FarCtx.ite_any (P:=2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e) _ _ _ _) w)

theorem goal_iff_five : Goal ↔ NearLeft ∧ FarLeft 1 ∧ FarLeft 2 ∧ ManyTight ∧ ManyDouble := by
  rw [goal_iff_parts]
  exact ⟨fun ⟨a,_,c,d,e,f⟩ => ⟨a,c,d,e,f⟩,fun ⟨a,c,d,e,f⟩ => ⟨a,farLeft_zero,c,d,e,f⟩⟩

theorem goal_iff_five_sharp : Goal ↔ NearSharp ∧ FarLeft 1 ∧ FarLeft 2 ∧ ManySharp ∧ ManyDouble := by
  rw [goal_iff_five,nearLeft_iff,manyTight_iff]
end Seven
#print axioms Seven.farLeft_zero
#print axioms Seven.goal_iff_five
#print axioms Seven.goal_iff_five_sharp
