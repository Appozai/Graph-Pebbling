import SevenRound

/-! # The exact gap of the rooted prism theorem

`Wide` and `Core5` together are equivalent to `Goal`, so nothing is lost by proving them instead. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven

/-- Intermediate branch predicate: No edge-maximal loss with `f + j + s ≥ 8`. By `prism_loss_lean` only `2(p-n) + 3s ≤ 9` is
    left, that is seven pairs `(p-n, s)`. The number of donor pairs is not bounded. -/
def Wide : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
      piRooted G c r 1 + 1 ≤ oddCount G B + pairSum G B →
      8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) →
      3 * (oddCount G B + pairSum G B) ≤ 2 * G.order + piRooted G c r 1 + 9 →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem goal_of_wide_and_core5 (wide : Wide) (core : Core5) : Goal := by
  apply goal_of_saturated
  intro V _ G c r d k below A B big sat
  have gap := gap_pos (piRooted_spec G c r 1).1 sat.1 big
  by_cases small : pairSum G B + pairSum G A +
      (oddCount G B + pairSum G B - piRooted G c r 1) ≤ 7
  · obtain ⟨a,b,e,f,g,h⟩ := core_of_defect c d k big sat.1 small
    exact (core_iff_core3.2 (core3_iff_core5.2 core)) V G c r d k below A B big a b e f g h sat
  · exact wide V G c r d k below A B big (by omega) (by omega)
      (prism_loss_lean c d big sat.1 (by omega)) sat

/-- **The gap is exact.** -/
theorem goal_iff_wide_and_core5 : Goal ↔ Wide ∧ Core5 :=
  ⟨fun goal => ⟨fun _ _ G c r d k _ A B big _ _ _ sat =>
    sat.1 ((piRooted_spec (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1).1 _ (by
      rw [mass_layers]; exact Nat.le_trans (goal _ G c r d k) big)),
    core5_of_goal goal⟩,fun h => goal_of_wide_and_core5 h.1 h.2⟩
end Seven
#print axioms Seven.goal_iff_wide_and_core5
