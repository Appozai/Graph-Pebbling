import VertexRound
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.VertexCut
open Prepub.Table
variable {V : Type} [DecidableEq V] {G : Graph V} {B D X : Board V} {F : Moves V}
set_option maxHeartbeats 1500000

open Prepub.Demand
omit [DecidableEq V] in
theorem outgoing (a : Legal G F) (p : Pays G F B D) : Test G B D (out G F) := by

  intro c
  have u : part G (inner c) (addBoard D (out G F)) + part G (inner c) (out G F) ≤
      part G (inner c) B + part G (inner c) (inp G F) := by
    unfold part mass
    rw [← total_add,← total_add]
    apply total_le_total
    intro i _
    have w := p i
    cases e : inner c i <;> simp [addBoard] <;> omega
  have v : part G (outside G c) (out G F) ≤
      part G (inner c) (out G F) + part G (mid G c) (out G F) := by
    unfold part mass
    rw [← total_add]
    apply total_le_total
    intro i _
    cases e : c.a i <;> cases f : c.b i <;> simp [outside,mid,inner,e,f]
  have := count_in a c
  omega


variable {m : Nat} {H E : Board V}

/-- A scaled play on a losing board forces rounding error on one cut.
    All unused final pebbles in the interior count against this error. -/
theorem scaled_loss (loss : ¬ CoversDist G B D) (p : 0 < m)
    (a : Legal G F) (q : Pays G F (scale m B) (addBoard (scale m D) H)) :
    ∃ c : Cut G, m + part G (inner c) H + part G (mid G c) (error m (out G F)) ≤
      part G (inner c) (error m (out G F)) :=
  shortage loss (outgoing a q) _ _ (round_eq p _)

theorem odd_cut (loss : ¬ CoversDist G B D)
    (a : Legal G F) (q : Pays G F (scale 2 B) (addBoard (scale 2 D) H)) :
    ∃ c : Cut G, 2 + part G (mid G c) (odds (out G F)) ≤
      part G (inner c) (exposed (out G F) H) :=
  double_loss loss (outgoing a q)

def Obstruction (G : Graph V) (B D : Board V) (m : Nat) :=
  CoversDist G (scale m B) (scale m D) ∧
  ∀ F : Moves V, ∀ H, Legal G F → Pays G F (scale m B) (addBoard (scale m D) H) →
    ∃ c : Cut G, m + part G (inner c) H + part G (mid G c) (error m (out G F)) ≤
      part G (inner c) (error m (out G F))

/-- The obstruction is exact whenever scaled solvability is known. -/
theorem obstruction_iff (p : 0 < m) (win : CoversDist G (scale m B) (scale m D)) :
    Obstruction G B D m ↔ ¬ CoversDist G B D := by
  refine ⟨?_,fun loss => ⟨win,fun _ _ a q => scaled_loss loss p a q⟩⟩
  rintro ⟨_,all⟩ ⟨Y,r,l⟩
  obtain ⟨F,a,b⟩ := record r
  let R := fun i j => m * F i j
  have o : out G R = scale m (out G F) := by
    funext i; exact total_scale_left _ _ _
  have g : inp G R = scale m (inp G F) := by
    funext i; exact total_scale_left _ _ _
  have u : Legal G R := by
    intro i j h
    exact a i j (Nat.pos_of_mul_pos_left h)
  have q : Pays G R (scale m B) (addBoard (scale m D) (fun _ => 0)) := by
    intro i
    rw [o,g]
    have v := Nat.mul_le_mul_left m (show 2 * out G F i + D i ≤ B i + inp G F i by
      have := b i; have := l i; omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm m 2] at v
    exact v
  obtain ⟨c,bad⟩ := all _ _ u q
  have e : error m (out G R) = fun _ => 0 := by
    funext i; simp [o,error,scale]
  have z : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
  simp [e,part,z] at bad
  omega

end Prepub.VertexCut
