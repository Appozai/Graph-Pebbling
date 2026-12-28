import SevenRichEnd

/-! # One statement for everything that is left
    `goal_of_measure`: a counterexample to `Goal` may be taken least in **any** measure of two-layer boards that only depends on the sites, on
    top of least order and most edges. So every board with `2p` pebbles and a smaller measure may be assumed to win.
    `FewWin`: every board with `2p` pebbles and fewer pairs (both layers together) wins.
    `LeastLeft`: no edge-maximal loss with `FewWin` that is a six-pair loss (`SixLoss`), or lies in the range of `Wide` and has
    `(p - n) + s + 1` rich doors.
    `goal_iff_least`: `Goal ↔ LeastLeft`. This is one statement in place of `LeafFive`, `TightNarrow` and `SixSides`, and it comes with an
    induction hypothesis that none of them had. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false

/-- **Least counterexamples, for any measure.** -/
theorem goal_of_measure (μ : ∀ (V : Type) [DecidableEq V], Graph V → Board V → Board V → Nat)
    (inv : ∀ (V : Type) [DecidableEq V] (G H : Graph V), Extends G H → ∀ A B, μ V H A B = μ V G A B)
    (hstep : ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
      Within G r → IsKConnected G 2 → GoalBelow G.order →
      ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
        (∀ A' B' : Board V, 2 * piRooted G c r 1 ≤ mass G A' + mass G B' → μ V G A' B' < μ V G A B →
          Solves (Cart G K2Graph) (two A' B') (r,0)) →
        ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G) : Goal := by
  apply goal_of_minimal
  intro V _ G c r d k below A B big
  have main : ∀ m, ∀ (G : Graph V) (c : Connected G), Within G r → IsKConnected G 2 → GoalBelow G.order →
      ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B → μ V G A B = m → Solves (Cart G K2Graph) (two A B) (r,0) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro G c d k below A B big e
      apply Classical.byContradiction; intro bad
      obtain ⟨H,x,s⟩ := exists_edgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G bad
      have below' : GoalBelow H.order := by rw [x.order]; exact below
      have big' : 2 * piRooted H (x.connected c) r 1 ≤ mass H A + mass H B := by
        rw [x.mass,x.mass]; exact Nat.le_trans (Nat.mul_le_mul_left 2 (x.price c (x.connected c) 1)) big
      exact hstep V H (x.connected c) r (x.within d) (x.kConnected k) below' A B big'
        (fun A' B' b l => ih _ (by rw [inv V G H x A B,e] at l; exact l) H (x.connected c) (x.within d) (x.kConnected k) below' A' B' b rfl) s
  exact main _ G c d k below A B big rfl

/-- Every board with `2p` pebbles and fewer pairs wins. -/
def FewWin {V : Type} [DecidableEq V] (G : Graph V) (c : Connected G) (r : V) (A B : Board V) : Prop :=
  ∀ A' B' : Board V, 2 * piRooted G c r 1 ≤ mass G A' + mass G B' → pairSum G B' + pairSum G A' < pairSum G B + pairSum G A →
    Solves (Cart G K2Graph) (two A' B') (r,0)

/-- Intermediate six-pair target, closed in `SevenSixGoal`. -/
def LeastLeft : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B → FewWin G c r A B →
      (SixLoss G c r A B ∨
        (piRooted G c r 1 + 1 ≤ oddCount G B + pairSum G B ∧ oddCount G B + pairSum G B ≤ G.order + 2 ∧
          8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ∧
          Costly G r (addBoard B (halfFloor A)) ∧
          oddCount G B + pairSum G B + 1 ≤ G.order + sites G (Rich G r (addBoard B (halfFloor A))))) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

/-- **The gap of the rooted prism theorem is one statement.** -/
theorem goal_iff_least : Goal ↔ LeastLeft := by
  constructor
  · intro goal V _ G c r d k _ A B big _ _ sat
    exact sat.1 ((piRooted_spec (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1).1 _ (by
      rw [mass_layers]; exact Nat.le_trans (goal _ G c r d k) big))
  · intro h
    refine goal_of_measure (fun V _ G A B => pairSum G B + pairSum G A) (fun V _ G H x A B => by rw [x.pairSum,x.pairSum]) ?_
    intro V _ G c r d k below A B big few sat
    refine h V G c r d k below A B big few ?_ sat
    have gap := gap_pos (piRooted_spec G c r 1).1 sat.1 big
    by_cases small : pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ≤ 7
    · obtain ⟨a1,a2,a3,a4,a5,a6⟩ := core_of_defect c d k big sat.1 small
      have L := left_of_loss c d k below big sat.1 a1 a2 a3 a4
      rcases L.split with ⟨five,_,_⟩ | ⟨six,none,five⟩
      · exact (core6_shape1 c d k L five sat.1).elim
      · refine .inl (sixLoss_of_left c L six none five (fun x => ?_) sat.1)
        apply Classical.byContradiction; intro no
        exact six_needs_two_piles (x:=x) d k below L sat.1 six (fun v q => Classical.byContradiction fun ne => no ⟨v,q,ne⟩)
    · obtain ⟨co,n⟩ := loss_rich c d big (by omega) sat.1
      exact .inr ⟨gap,loss_slack c d k big (by omega) sat.1,by omega,co,n⟩
end Seven
#print axioms Seven.goal_of_measure
#print axioms Seven.goal_iff_least
