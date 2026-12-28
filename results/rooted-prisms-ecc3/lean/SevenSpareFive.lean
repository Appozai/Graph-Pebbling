import SevenSparePair

/-! # 6-NF-A follows from a statement about five pairs

    `FiveDoors`: a fill-free board with five pairs and three empty doors puts two pebbles on `r`. CLOSED: `fiveDoors_holds` in `SevenQuintDone`.
    `sixSpare_of_five`: `FiveDoors` closes 6-NF-A. The sixth pair is not needed.
    `FiveDoors` is sufficient; it is not shown to be necessary. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option autoImplicit false

/-- Five pairs, three empty doors, no fill step left. Proved: `fiveDoors_holds` in `SevenQuintDone`. -/
def FiveDoors : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Within G r → IsKConnected G 2 → UpN G r →
    ∀ C E : Board V, Filled G r C E → FillFree G E → pairSum G E = 5 → evenCount G E = 4 → Delivers G E r 2

/-- A win below a fill step is a win above it. -/
theorem FillStep.up {V : Type} [DecidableEq V] {G : Graph V} {D E : Board V} {r : V} {k : Nat}
    (st : FillStep G D E) (h : Delivers G E r k) : Delivers G D r k := by
  rcases st with ⟨s, _, _, e⟩ | ⟨_, p, s, two, ps, _, e⟩
  · exact Can.deliver.1 ((Can.deliver.2 h).more fun v => by rw [e]; dsimp only; split <;> omega)
  · obtain ⟨B, a, b⟩ := h
    exact ⟨B, reach_trans (reach_step (hop_step ps two)) (e ▸ a), b⟩

theorem sixSpare_of_five (five : FiveDoors) : SixSpare := by
  intro V _ G r d k up C D E _ _ _ _ FE ff p e st
  exact st.up (five V G r d k up C E FE ff p e)

theorem goal_of_fiveDoors (full : SixFull) (five : FiveDoors) : Goal := goal_of_six full (sixSpare_of_five five)

end Seven
#print axioms Seven.goal_of_fiveDoors
