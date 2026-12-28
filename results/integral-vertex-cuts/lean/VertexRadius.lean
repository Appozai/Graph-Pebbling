import VertexProducts
import VertexTasks
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.VertexCut
open Prepub.Table
variable {V : Type} [DecidableEq V] {G : Graph V} {B D X : Board V} {F : Moves V}
set_option maxHeartbeats 1500000

open Prepub.Demand TargetSaving
variable {r : V} {e : Nat}

/-- Collect an integer number of payments from each source. -/
theorem gather (h : Connected G) (C : Board V)
    (cash : ∀ i, C i * 2^d h r i ≤ B i) : Delivers G B r (mass G C) := by
  induction hn : mass G C using Nat.strongRecOn generalizing C B with
  | ind n ih =>
    by_cases z : n=0
    · exact ⟨_,.refl _,by omega⟩
    obtain ⟨x,l⟩ := positive_site (G:=G) (B:=C) (by omega)
    obtain ⟨R,f,_,w⟩ := take_pile G (a:=1) l
    have q := cash x
    have cost : 2^d h r x ≤ B x := Nat.le_trans (Nat.le_mul_of_pos_left _ l) q
    obtain ⟨A,t,_,_⟩ := take_pile G cost
    have u : ∀ i, R i * 2^d h r i ≤ A i := by
      intro i
      have m := cash i
      rw [f,t] at m
      by_cases a : i=x <;> simp [addBoard,single,a,Nat.add_mul] at m ⊢ <;> omega
    have k := ih _ (show mass G R < n by omega) R u rfl
    rw [show n = mass G R + 1 by omega]
    apply (delivers_split G _ r _ _).mpr
    exact ⟨A,single x (2^d h r x),by rw [← t]; exact leBoard_refl _,k,
      delivers_of_walkLen G (walkLen_symm (metric h r x).1) (by simp [single])⟩

theorem class_zero_test (h : Connected G) (near : ∀ x, d h r x ≤ e)
    (order : 2^e ≤ G.order) (cash : G.order ≤ mass G B) :
    Obstruction G B (single r 1) (2^e) ↔ ¬ Solves G B r := by
  apply root_test (show 0 < 2^e from Nat.one_le_two_pow)
  have k (x : V) : B x * 2^d h r x ≤ scale (2^e) B x := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (near x))
  obtain ⟨Y,a,b⟩ := gather h B k
  exact ⟨_,a,by omega⟩

noncomputable def groups (h : Connected G) (r : V) (e : Nat) (B : Board V) :=
  fun i => if d h r i = e then B i / 2 else B i

/-- An all-graph 2PP score pays for 2^(e+1) groups when the root has
    eccentricity e+1. Pairs suffice on the last sphere and single units
    count everywhere closer. -/
theorem group_bound (h : Connected G) (far : ∃ y, d h r y = e+1)
    (near : ∀ x, d h r x ≤ e+1)
    (cash : 2 * piRooted G h r 1 + 1 ≤ mass G B + supportSize G B) :
    2^(e+1) ≤ mass G (groups h r (e+1) B) := by
  obtain ⟨y,hy⟩ := far
  let A : Board V := fun i => if d h r i = e+1 ∧ i ≠ y ∧ i ≠ r then 1 else 0
  have l := far_stack h r y hy near (t:=1) (by decide) A
    (by intro i; unfold A; split <;> omega)
    (by intro i q; unfold A at q; split at q
        · assumption
        · omega)
  have u : leBoard (addBoard B (marks B))
      (addBoard (scale 2 (groups h r (e+1) B)) (addBoard (scale 2 A) (single y 2))) := by
    intro i
    have zz : d h r r = 0 := dist_eq h ⟨.refl _,fun _ _ => Nat.zero_le _⟩
    by_cases g : d h r i = e+1
    · have j : i ≠ r := by intro u; subst i; omega
      by_cases q : i=y <;> simp [addBoard,scale,groups,marks,A,single,g,q,j] <;>
        (try split) <;> omega
    simp only [addBoard,scale,groups,marks,A,single,g,↓reduceIte]
    split <;> (try split) <;> omega
  have v := mass_mono G u
  rw [mass_add,mass_add,mass_add,marks_count,scale_mass,scale_mass,mass_single] at v
  omega

theorem two_price_test (h : Connected G) (far : ∃ y, d h r y = e+1)
    (near : ∀ x, d h r x ≤ e+1)
    (cash : 2 * piRooted G h r 1 + 1 ≤ mass G B + supportSize G B) :
    Obstruction G B (single r 2) (2^e) ↔ ¬ Delivers G B r 2 := by
  have bound := group_bound h far near cash
  have u (i : V) : groups h r (e+1) B i * 2^d h r i ≤ scale (2^e) B i := by
    unfold groups scale
    split
    · next j =>
        rw [j,Nat.pow_succ,Nat.mul_comm (2^e) 2,← Nat.mul_assoc,Nat.mul_comm (2^e) (B i)]
        exact Nat.mul_le_mul_right _ (by omega)
    · next j =>
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := near i; omega))
  obtain ⟨Y,a,b⟩ := gather h _ u
  rw [Nat.pow_succ] at bound
  have w : Delivers G (scale (2^e) B) r (2^e*2) := ⟨Y,a,by omega⟩
  have eq : scale (2^e) (single r 2) = single r (2^e*2) := by
    funext i; by_cases j : i=r <;> simp [scale,single,j]
  have t : CoversDist G (scale (2^e) B) (scale (2^e) (single r 2)) := by
    rw [eq]; exact delivers_iff_coversDist_single.mp w
  rw [obstruction_iff (show 0 < 2^e from Nat.one_le_two_pow) t,← delivers_iff_coversDist_single]

end Prepub.VertexCut
