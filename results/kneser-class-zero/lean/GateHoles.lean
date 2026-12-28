import GatePivot
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 30000000
set_option maxRecDepth 6000
variable {C : Board Pt} {i j : Idx}

theorem five_mono {f g : Idx → Nat} (h : ∀ i, f i ≤ g i) : sumFive f ≤ sumFive g := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
  unfold sumFive; omega

theorem five_total (f : Idx → Board Pt) :
    sumFive (fun i => mass graph (f i)) = mass graph (fun x => sumFive (fun i => f i x)) := by
  unfold sumFive mass; simp only [total_add]

theorem five_single (i : Idx) : sumFive (single i 1)=1 := by
  revert i; decide

def meets (i j : Idx) (C : Board Pt) (x : Pt) :=
  if i ≠ j ∧ chart i x=4 ∧ chart j x=4 then voids C x else 0
def degree (C : Board Pt) (i : Idx) := sumFive (fun j => mass graph (meets i j C))

theorem degree_bound (C : Board Pt) : sumFive (degree C) ≤ 2*holesAll C := by
  have small : ∀ x, sumFive (fun i => sumFive (fun j =>
      if i ≠ j ∧ chart i x=4 ∧ chart j x=4 then 1 else 0)) ≤ 2 := by decide
  have eq (i : Idx) : degree C i = mass graph (fun x => sumFive (fun j => meets i j C x)) :=
    five_total (fun j => meets i j C)
  rw [show degree C = fun i => mass graph (fun x => sumFive (fun j => meets i j C x)) from funext eq]
  have m := five_total (fun i x => sumFive (fun j => meets i j C x))
  rw [m]
  unfold holesAll mass; rw [←total_scale_left]
  apply total_le_total; intro x _
  by_cases z : voids C x=0
  · simp [meets,z,sumFive]
  have v : voids C x=1 := by unfold voids at z ⊢; split <;> rename_i h <;> simp [h] at z ⊢ <;> omega
  simp only [meets,v,Nat.mul_one]
  exact small x

theorem meet_pos (q : Meeting C i j) (n : i ≠ j) : 1 ≤ mass graph (meets i j C) := by
  obtain ⟨x,a,b,p⟩ := q
  have v := le_total_of_mem (f:=meets i j C) (graph.complete x)
  have w : meets i j C x=1 := by simp [meets,n,a,b,voids,middle_at x i a,p]
  rw [w] at v; exact v

theorem rare (f : Idx → Nat) (many : sumFive f < 4) :
    ∃ i j, i ≠ j ∧ f i=0 ∧ f j=0 := by
  by_cases b : ∃ i, f i=0
  · obtain ⟨i,q⟩ := b
    apply Classical.byContradiction; intro no
    have a := five_mono (f:=fun _ => 1) (g:=fun j => f j+single i 1 j) (by
      intro j; by_cases e : j=i
      · simp [single,e]
      have n : f j ≠ 0 := fun w => no ⟨i,j,Ne.symm e,q,w⟩
      omega)
    have v := five_single i
    simp only [sumFive] at *; omega
  have a := five_mono (f:=fun _ => 1) (g:=f) (by
    intro j; have n : f j ≠ 0 := fun w => b ⟨j,w⟩; omega)
  simp only [sumFive] at *; omega

theorem degree_need (h : Losing C) (i : Idx) :
    3 ≤ degree C i + sumFive (slack C) + 3*slack C i := by
  by_cases r : slack C i=0
  · let f j := mass graph (meets i j C)+slack C j+single i 1 j
    have a : 4 ≤ sumFive f := by
      apply Nat.le_of_not_gt; intro n
      obtain ⟨j,k,jk,u,v⟩ := rare f n
      unfold f at u v
      have ij : i ≠ j := by rintro rfl; simp [single] at u
      have ik : i ≠ k := by rintro rfl; simp [single] at v
      exact pivot_top h r (j:=j) (k:=k) (by omega) (by omega) ij ik jk
        (fun e => by have := meet_pos e ij; omega)
        (fun e => by have := meet_pos e ik; omega)
    have t := five_single i
    unfold f at a
    simp only [degree,sumFive] at *
    omega
  omega

theorem few_holes (h : Losing C) (b : sumFive (slack C) + holesAll C ≤ 4) : holesAll C ≤ 2 := by
  have k := five_mono (f:=fun _ => 3) (g:=fun i => degree C i + sumFive (slack C) + 3*slack C i)
    (degree_need h)
  have l := degree_bound C
  simp only [sumFive] at *
  omega
end Prepub.K94.Packing
