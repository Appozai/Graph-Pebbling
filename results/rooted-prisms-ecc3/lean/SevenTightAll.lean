import SevenNarrow

/-! # One statement for all boards with six or more pairs, and the limit of `Loan`
    `TightAll` is one statement that contains `TightLeft` and `SixLeft`. With `LeafFive` it is equivalent to `Goal`.
    `Loan.concentrated`: a `Loan` that has the price uses a set `E` of even sites with at least `2|E| + 1` odd pairs whose
    even neighbours all lie in `E`. `no_loan_of_spread`: so if every set of even sites has at most twice as many such pairs,
    `four_lines` does not apply, whatever debts and reserves are chosen. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

/-- Intermediate branch predicate: Six or more pairs, price equal to the order, `2n` pebbles, two even sites fewer than pairs. -/
def TightAll : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → piRooted G c r 1 = G.order →
    ∀ A B : Board V, mass G A + mass G B = 2 * G.order →
      oddCount G B + pairSum G B = G.order + 1 → 6 ≤ pairSum G B + pairSum G A →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem left_of_tightAll (h : TightAll) : TightLeft ∧ SixLeft := by
  constructor
  · intro V _ G c r d k below pn A B tot s f _
    exact h V G c r d k below pn A B tot s (by omega)
  · intro V _ G c r d k below A B L _ _
    have := L.massA; have := L.massB; have := L.six; have := L.five
    have := evenCount_add_oddCount G B
    exact h V G c r d k below L.price A B (by omega) (by omega) (by omega)

theorem goal_of_tightAll (five : LeafFive) (h : TightAll) : Goal :=
  goal_of_left five (left_of_tightAll h).1 (left_of_tightAll h).2

theorem tightAll_of_goal (goal : Goal) : TightAll := by
  intro V _ G c r d k below pn A B tot s f sat
  have big : 2 * piRooted G c r 1 ≤ mass G A + mass G B := by omega
  exact sat.1 ((piRooted_spec (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1).1 _ (by
    rw [mass_layers]; exact Nat.le_trans (goal _ G c r d k) big))

/-- With `LeafFive` the three parts are together exactly `TightAll`. -/
theorem tightAll_iff (five : LeafFive) : TightAll ↔ TightLeft ∧ SixLeft :=
  ⟨left_of_tightAll,fun h => tightAll_of_goal (goal_of_left five h.1 h.2)⟩

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B X : Board V} {Q S E : V → Prop} {z : V → V}

/-- An odd pair whose even neighbours all lie in `E`. -/
def TiedIn (G : Graph V) (r : V) (B : Board V) (E : V → Prop) (x : V) : Prop :=
  3 ≤ B x ∧ B x % 2 = 1 ∧ ∀ w, G.adj x w → w ≠ r ∧ (B w % 2 = 1 ∨ E w)

theorem Loan.concentrated (K : Loan G r A B X Q S E z) (price : mass G A + pairSum G B + 1 ≤ mass G X) :
    2 * sites G E + 1 ≤ sites G (TiedIn G r B E) := by
  classical
  let R : V → Prop := fun v => ∃ b, E b ∧ v = z b
  have inj : sites G E ≤ sites G R := sites_inj z (fun b h => ⟨b,h,rfl⟩) K.inj
  have sum : mass G X + sites G R ≤ mass G A + pairSum G B + sites G Q := by
    unfold mass pairSum sites
    rw [← total_add,← total_add,← total_add]
    refine total_le_total fun v _ => ?_
    by_cases q : Q v
    · have nr : ¬ R v := fun ⟨b,h,e⟩ => (K.res b h).2.1 (e ▸ q)
      have := K.debt v q
      simp only [if_pos q,if_neg nr]; omega
    · by_cases h : R v
      · obtain ⟨b,hb,e⟩ := id h
        have := K.res b hb; rw [← e] at this
        simp only [if_neg q,if_pos h]; omega
      · simp only [if_neg q,if_neg h]
        by_cases vr : v = r
        · rw [vr,K.xr]; omega
        · have := K.keep v vr q; omega
  have apart := sites_apart (G:=G) (p:=Q) (q:=R) fun v q ⟨b,h,e⟩ => (K.res b h).2.1 (e ▸ q)
  have le : sites G (fun v => Q v ∨ R v) ≤ sites G (TiedIn G r B E) := sites_mono fun v h => by
    refine ⟨?_,?_,fun w a => K.to v w h a⟩
    · rcases h with q | ⟨b,hb,e⟩
      · exact (K.debt v q).2.2.2.2.1
      · rw [e]; exact (K.res b hb).2.2.2.2.1
    · rcases h with q | ⟨b,hb,e⟩
      · exact (K.debt v q).2.2.2.2.2
      · rw [e]; exact (K.res b hb).2.2.2.1
  omega

/-- **Where `four_lines` stops.** -/
theorem no_loan_of_spread (spread : ∀ E : V → Prop, sites G (TiedIn G r B E) ≤ 2 * sites G E)
    (price : mass G A + pairSum G B + 1 ≤ mass G X) : ¬ Loan G r A B X Q S E z := fun K => by
  have := K.concentrated price; have := spread E; omega
end Seven
#print axioms Seven.goal_of_tightAll
#print axioms Seven.tightAll_iff
#print axioms Seven.no_loan_of_spread
