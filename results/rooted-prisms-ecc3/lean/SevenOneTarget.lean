import SevenRest
import SevenCoreShape1

/-! # Shape 1 of `Core5` and the remaining cases of `Core5`

Wraps `core6_shape1` from `SevenCoreShape1.lean` into `shape_one_wins`, and reduces `Core5` and `Core6` to the case of six donor pairs (`CoreSix`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- **Shape 1.** Closes the five-pair branch of `Core5`; `GoalBelow` and edge-maximality are not used. -/
theorem shape_one_wins {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} (c : Connected G)
    (d : Within G r) (k : IsKConnected G 2) (_below : GoalBelow G.order) (L : Left G c r A B)
    (five : pairSum G B = 5) : Solves (Cart G K2Graph) (two A B) (r,0) :=
  Classical.byContradiction fun bad => core6_shape1 c d k L five bad

/-- `Core6` with six donor pairs only (then `A` has no pair and `B` has five even sites). -/
def CoreSix : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, Left G c r A B → pairSum G B = 6 → pairSum G A = 0 → evenCount G B = 5 →
      (∀ x, ∃ v, 2 ≤ B v ∧ v ≠ x) →
      (∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem core6_iff_coreSix : Core6 ↔ CoreSix := by
  constructor
  · intro h V _ G c r d k below A B L six _ _ a b
    exact h V G c r d k below A B L (fun _ => a) (fun _ => b)
  · intro h V _ G c r d k below A B L a b sat
    rcases L.split with ⟨five,_,_⟩ | ⟨six,j,e⟩
    · exact sat.1 (shape_one_wins c d k below L five)
    · exact h V G c r d k below A B L six j e (a six) (b six) sat

theorem core5_iff_coreSix : Core5 ↔ CoreSix := core5_iff_core6.trans core6_iff_coreSix

/-- **The rooted prism theorem now follows from `LossCore` and the case of six donor pairs.** -/
theorem goal_of_lossCore_and_coreSix (core : LossCore) (six : CoreSix) : Goal :=
  goal_of_lossCore_and_core6 core (core6_iff_coreSix.2 six)
end Seven
#print axioms Seven.shape_one_wins
#print axioms Seven.core6_iff_coreSix
#print axioms Seven.core5_iff_coreSix
#print axioms Seven.goal_of_lossCore_and_coreSix
