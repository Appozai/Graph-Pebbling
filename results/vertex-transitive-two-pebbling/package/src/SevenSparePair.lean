import SevenLeafSixSeven
import SevenLeafSixFive
import SevenNearClosed

/-! # The case 6-NF-A: six pairs, one fill step left

    `SixFull`: the case 6-FF (six pairs, nothing left to fill). Closed in the `SevenLeafSix*` and `SevenSixGoal` modules.
    `SixSpare`: the case 6-NF-A (six pairs, one explicit fill step above a fill-free board with five pairs). CLOSED: `sixSpare_holds` in `SevenQuintDone`.
    `leafSix_of_six`, `goal_of_six`: these two cases are all that is left of `LeafSix`, and so of `Goal`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option autoImplicit false

/-- `E` is one explicit fill step below `D`: an even pile gives up one pebble, or a pair steps onto an empty neighbour. -/
def FillStep {V : Type} [DecidableEq V] (G : Graph V) (D E : Board V) : Prop :=
  (∃ s, D s % 2 = 0 ∧ 2 ≤ D s ∧ E = fun v => if v = s then D v - 1 else D v) ∨
  ((∀ v, D v = 0 ∨ D v % 2 = 1) ∧ ∃ p s, 2 ≤ D p ∧ G.adj p s ∧ D s = 0 ∧ E = hop D p s)

/-- Intermediate branch predicate: The case 6-FF. -/
def SixFull : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Within G r → IsKConnected G 2 → UpN G r →
    ∀ C D : Board V, Filled G r C D → FillFree G D → pairSum G D = 6 → evenCount G D = 5 → Delivers G D r 2

/-- The case 6-NF-A. Proved: `sixSpare_holds` in `SevenQuintDone`. -/
def SixSpare : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Within G r → IsKConnected G 2 → UpN G r →
    ∀ C D E : Board V, Filled G r C D → pairSum G D = 6 → evenCount G D = 5 → ¬ FillFree G D →
      Filled G r C E → FillFree G E → pairSum G E = 5 → evenCount G E = 4 → FillStep G D E → Delivers G D r 2

/-- The cases 6-FF and 6-NF-A close `LeafSix`. -/
theorem leafSix_of_six (full : SixFull) (spare : SixSpare) : LeafSix := by
  intro V _ G r c d k C seven root all co six sat
  have up : UpN G r := upN_of_priced all (by omega)
  have F := Filled.start root co
  apply sat.1
  rcases F.finish65 d seven six with h | ⟨D,FD,ff,p,e⟩ | ⟨D,E,FD,p,e,nf,FE,ffE,pE,eE,st⟩ | ⟨E,D₀,FE,_,_,_,F₀,ff₀,p,e,st⟩
  · exact leafSix_seven d k seven root all co six h
  · exact FD.up (full V G r d k up C D FD ff p e)
  · exact FD.up (spare V G r d k up C D E FD p e nf FE ffE pE eE st)
  · exact FE.up (leafSix_fiveB up k d FE F₀ ff₀ p e st)

/-- The cases 6-FF and 6-NF-A close `Goal`. -/
theorem goal_of_six (full : SixFull) (spare : SixSpare) : Goal :=
  goal_iff_tight.2 (manyTight_of_leafSix (leafSix_of_six full spare))

end Seven
#print axioms Seven.goal_of_six
