import SevenFewClosure
import SevenNearHoles
import SevenFarShut
import SevenRichShut
import SevenSplitLeaf

/-! # Six-part decomposition of the rooted prism goal (`Goal`)
    Each branch predicate records the previously excluded conditions:
    `NearLeft`: six pairs, both centres near; `FarLeft k` (`k = 0, 1, 2`): six pairs,
    one far centre with weight `k` away from the near centre;
    `ManyTight`: many pairs, `p = n`, surplus one; `ManyDouble`: many pairs, `odd + pairs = n + 2`.
    `goal_iff_parts` proves `Goal` is equivalent to their conjunction (all six branches
    are closed in downstream modules culminating in `SevenSixGoal`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedVariables false
set_option autoImplicit false

/-- Intermediate branch predicate (closed downstream). -/
def NearLeft : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, mass G A + mass G B = 2 * piRooted G c r 1 → FewWin G c r A B → SixLoss G c r A B →
      ∀ e f w w', TwoCentres G r B e f → Close G r e → Close G r f → Heavy G B e → Heavy G B f → ¬ G.adj e r → ¬ G.adj f r →
        G.adj e w → G.adj w r → B w = 0 → G.adj f w' → G.adj w' r → B w' = 0 →
        ¬ (A w = 1 ∧ A w' = 1) → (w = w' → B e = 0 ∧ B f = 0 ∧ A w = 0) →
        (w ≠ w' → ∀ x q, 2 ≤ B x → B x % 2 = 1 → x ≠ q → (A w = 1 ∨ 4 ≤ remWeight G A B e w x) →
          (A w' = 1 ∨ 4 ≤ remWeight G A B f w' x) →
          (∀ v, B v % 2 = 1 → A v = 0 → (G.adj v r ∨ G.adj v w ∨ G.adj v w') → v = q) →
          ¬ (¬ G.adj q r ∨ ¬ ∃ u, (B u % 2 = 1 ∧ u ≠ q) ∧ (u = x ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ q) u x) ∧ G.adj u q)) →
        ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

open Classical in
/-- Branch predicate for `k = 0, 1, 2` (closed downstream). -/
def FarLeft (k : Nat) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), ∀ A B : Board V,
    mass G A + mass G B = 2 * piRooted G c r 1 → FewWin G c r A B → ∀ e f g h, FarCtx G c r A B e f g h →
      total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) = k →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

/-- Intermediate branch predicate (closed downstream). -/
def ManyTight : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, piRooted G c r 1 = G.order → mass G A + mass G B = 2 * G.order → FewWin G c r A B →
      oddCount G B + pairSum G B = G.order + 1 → 7 ≤ pairSum G B + pairSum G A → Costly G r (addBoard B (halfFloor A)) →
      2 ≤ sites G (Rich G r (addBoard B (halfFloor A))) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

/-- Intermediate branch predicate (closed downstream). -/
def ManyDouble : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, piRooted G c r 1 ≤ G.order + 1 → mass G A + mass G B = 2 * piRooted G c r 1 → FewWin G c r A B →
      oddCount G B + pairSum G B = G.order + 2 →
      8 ≤ pairSum G B + pairSum G A + (G.order + 2 - piRooted G c r 1) → Costly G r (addBoard B (halfFloor A)) →
      3 ≤ sites G (Rich G r (addBoard B (halfFloor A))) → (∀ x, A x ≤ 3) → (∀ x, 2 ≤ A x → B x % 2 = 1) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

open Classical in
/-- The six-pair branch is exactly the near part and the three far parts. -/
theorem six_of_parts (near : NearLeft) (f0 : FarLeft 0) (f1 : FarLeft 1) (f2 : FarLeft 2)
    {V : Type} [DecidableEq V] {G : Graph V} {c : Connected G} {r : V} (d : Within G r) (k : IsKConnected G 2) (below : GoalBelow G.order)
    {A B : Board V} (m : mass G A + mass G B = 2 * piRooted G c r 1) (few : FewWin G c r A B) (L : SixLoss G c r A B) :
    ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G := fun sat => by
  have none := six_no_one_centre d k below L
  obtain ⟨e,f,C,ce,h⟩ := sixLoss_to_both_near_or_far d k below L
  rcases h with cf | ⟨_,g,h,ctx⟩
  · obtain ⟨he,hf⟩ := near_both_heavy L C none ce cf
    obtain ⟨er,fr,w,w',ew,wr,bw,fw',wr',bw'⟩ := near_doors_exist d k below L C none ce cf
    refine near V G c r d k below A B m few L e f w w' C ce cf he hf er fr ew wr bw fw' wr' bw' (fun q =>
      near_two_csite_doors_false d k below L C none ce cf ew wr fw' wr' bw bw' q.1 q.2) (fun q => ?_)
      (fun ne x q px ox xq re rf one safe => near_shut_holes d k below L C ew wr fw' wr' bw bw' ne er fr px ox xq re rf one safe) sat
    subst q
    obtain ⟨a,b⟩ := shared_door_no_even_pile L C ew fw' wr
    exact ⟨a,b,shared_door_not_csite d k below L C ew fw' wr bw⟩
  · have le := ctx.w_away_le
    generalize hw : total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) = W at le
    rcases (by omega : W = 0 ∨ W = 1 ∨ W = 2) with q | q | q <;> subst q
    · exact f0 V G c r A B m few e f g h ctx hw sat
    · exact f1 V G c r A B m few e f g h ctx hw sat
    · exact f2 V G c r A B m few e f g h ctx hw sat

/-- **The parts add up to `Goal`.** -/
theorem goal_of_parts (near : NearLeft) (f0 : FarLeft 0) (f1 : FarLeft 1) (f2 : FarLeft 2) (tight : ManyTight) (double : ManyDouble) : Goal := by
  refine goal_of_exact_least fun V _ G c r d k below A B m few h => ?_
  rcases h with L | ⟨gap,slack,wide,co,rich⟩
  · exact six_of_parts near f0 f1 f2 d k below m few L
  · intro sat
    have n := piRooted_ge_order G c r
    by_cases t : oddCount G B + pairSum G B = G.order + 2
    · obtain ⟨a,b⟩ := tight_slack_A_le_three c d k (Nat.le_of_eq m.symm) wide t sat.1
      exact double V G c r d k below A B (by omega) m few t (by rw [← t]; exact wide) co (tight_slack_rich_doors_ge_three t rich) a b sat
    · have e : piRooted G c r 1 = G.order := by omega
      exact tight V G c r d k below A B e (by rw [m,e]) few (by omega) (by omega) co (by omega) sat

/-- **`LeafFive` may replace `ManyDouble`.** -/
theorem goal_of_leaf (near : NearLeft) (f0 : FarLeft 0) (f1 : FarLeft 1) (f2 : FarLeft 2) (tight : ManyTight) (five : LeafFive) : Goal := by
  refine goal_of_exact_least fun V _ G c r d k below A B m few h => ?_
  rcases h with L | ⟨gap,slack,wide,co,rich⟩
  · exact six_of_parts near f0 f1 f2 d k below m few L
  · intro sat
    have n := piRooted_ge_order G c r
    have t := loss_tight five c d k (Nat.le_of_eq m.symm) wide sat.1
    have e : piRooted G c r 1 = G.order := by omega
    exact tight V G c r d k below A B e (by rw [m,e]) few (by omega) (by omega) co (by omega) sat

/-- **Every part is necessary.** -/
theorem parts_of_goal (goal : Goal) : NearLeft ∧ (∀ k, FarLeft k) ∧ ManyTight ∧ ManyDouble := by
  have wins : ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), Within G r → IsKConnected G 2 → ∀ A B : Board V,
      2 * piRooted G c r 1 ≤ mass G A + mass G B → Solves (Cart G K2Graph) (two A B) (r,0) := fun V _ G c r d k A B m =>
    (piRooted_spec (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1).1 _ (by
      rw [mass_layers]; exact Nat.le_trans (goal _ G c r d k) m)
  refine ⟨?_,?_,?_,?_⟩
  · intro V _ G c r d k _ A B m _ _ e f w w' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sat
    exact sat.1 (wins V G c r d k A B (Nat.le_of_eq m.symm))
  · intro j V _ G c r A B m _ e f g h ctx _ sat
    exact sat.1 (wins V G c r ctx.d ctx.hk A B (Nat.le_of_eq m.symm))
  · intro V _ G c r d k _ A B e m _ _ _ _ _ sat
    exact sat.1 (wins V G c r d k A B (by omega))
  · intro V _ G c r d k _ A B _ m _ _ _ _ _ _ _ sat
    exact sat.1 (wins V G c r d k A B (by omega))

theorem goal_iff_parts : Goal ↔ NearLeft ∧ FarLeft 0 ∧ FarLeft 1 ∧ FarLeft 2 ∧ ManyTight ∧ ManyDouble :=
  ⟨fun g => have h := parts_of_goal g; ⟨h.1,h.2.1 0,h.2.1 1,h.2.1 2,h.2.2.1,h.2.2.2⟩,
    fun ⟨a,b,c,d,e,f⟩ => goal_of_parts a b c d e f⟩
end Seven
#print axioms Seven.goal_iff_parts
#print axioms Seven.goal_of_leaf
