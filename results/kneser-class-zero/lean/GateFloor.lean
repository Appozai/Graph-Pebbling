import GateEscape
import GatePaths0
import GatePaths1
import GatePaths2
import GatePaths3
import GatePaths4
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 30000000
set_option maxRecDepth 6000
variable {C : Board Pt} {i j : Idx} {x : Pt}
theorem plans (e : eligible i x) : ∃ rs, check i x rs=true := by
  match i with
  | 0 => exact ⟨_,routes0 x e⟩
  | 1 => exact ⟨_,routes1 x e⟩
  | 2 => exact ⟨_,routes2 x e⟩
  | 3 => exact ⟨_,routes3 x e⟩
  | 4 => exact ⟨_,routes4 x e⟩

theorem plan_length {rs : List Road} (ok : check i x rs=true) :
    rs.length = if net x=7 then 4 else 3 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2.2.2

theorem low_tags : ∀ x, tagged x=true → ∀ i, chart i x ≤ 4 := by decide
theorem low_far : ∀ x, net x=7 → ∀ i, chart i x=1 ∨ chart i x=2 := by decide

theorem drain (h : Losing C) (holes : holesAll C ≤ 2) (full : sideScore i C=6)
    (e : eligible i x) : C x ≤ 1 := by
  obtain ⟨rs,q⟩ := plans e
  have len := plan_length q
  apply Nat.le_of_not_gt; intro b
  have := one_exit h e b q (by split at len <;> omega)
  omega

theorem short_score (h : Losing C) (holes : holesAll C ≤ 2) (full : sideScore i C=6)
    (ne : j ≠ i) : sideScore j C ≤ 4+2*C (hub j) := by
  let xs (v : Pt) := if chart j v=8 then 1 else 0
  have eq : mass graph xs=4 := four j
  have a : leBoard (fun v => pts (chart j v) (C v)) (addBoard xs (single (hub j) (C (hub j)))) := by
    intro v
    unfold pts addBoard xs
    rcases ((sizes j).2 v).1 with t|t|t|⟨t,rfl⟩
    · simp [show chart j v ≠ 4 by omega,show chart j v ≠ 8 by omega,show chart j v ≠ 16 by omega]
    · have g := middle_at v j t
      have := drain h holes full (x:=v) ⟨low_tags v g i,.inl g⟩
      simp [t]; omega
    · have := drain h holes full (x:=v) ⟨by rw [(cross j i ne v t).1]; decide,.inr ⟨j,t⟩⟩
      simp [t]; omega
    simp [t,single]
  have m := mass_mono graph a
  rw [mass_add,mass_single,eq,←projected_total] at m
  unfold sideScore; omega

theorem floor_five (h : Losing C) : 5 ≤ sumFive (slack C) + holesAll C := by
  apply Nat.le_of_not_gt; intro small
  have holes := few_holes h (by omega)
  have sat : ∃ i, slack C i=0 := by
    apply Classical.byContradiction; intro k
    have a := five_mono (f:=fun _ => 1) (g:=slack C) (by
      intro i; have u : slack C i ≠ 0 := fun t => k ⟨i,t⟩; omega)
    change 5 ≤ _ at a; omega
  obtain ⟨i,t⟩ := sat
  have lim := (side_bound i h).1
  unfold slack at t
  have f : sideScore i C=6 := by omega
  have other : ∃ j, j ≠ i ∧ sideScore j C=6 := by
    apply Classical.byContradiction; intro k
    have a := five_mono (f:=fun _ => 2) (g:=fun j => slack C j+2*single i 1 j) (by
      intro j
      by_cases q : j=i
      · simp [q,single]
      have u : sideScore j C ≠ 6 := fun t => k ⟨j,q,t⟩
      have := short_score h holes f q
      have := (side_bound j h).1
      unfold slack; omega)
    have v := five_single i
    simp only [sumFive] at *; omega
  obtain ⟨j,n,g⟩ := other
  apply even_end h f (by omega)
  · intro v a
    have z := middle_at v i a
    exact drain h holes f ⟨low_tags v z i,.inl z⟩
  intro v a
  have := drain h holes g (x:=v) ⟨by rw [(cross i j (Ne.symm n) v a).1]; decide,.inr ⟨i,a⟩⟩
  omega

theorem quiet126 (h : Quiet C) (m : 126 ≤ mass graph C) : Solves graph C 0 := by
  apply Classical.byContradiction; intro no
  have := conservation no; have := floor_five no; have := pairless h; omega

theorem scarce (h : Losing C) {x : Pt} (a : net x=7) (b : 2 ≤ C x)
    (lo : holesAll C ≤ 3) : 5 ≤ sumFive (slack C) ∧ (holesAll C ≤ 2 → 10 ≤ sumFive (slack C)) := by
  have l (i : Idx) : 1 ≤ slack C i ∧ (holesAll C ≤ 2 → 2 ≤ slack C i) := by
    have v := low_far x a i
    have e : eligible i x := ⟨by omega,.inl (by simp [tagged,a])⟩
    obtain ⟨rs,q⟩ := plans e
    have len := plan_length q
    rw [ite_eq_left a] at len
    have := one_exit h e b q (by omega)
    unfold slack
    refine ⟨by omega,fun w => ?_⟩
    have := two_exits h e b q (by omega) (by omega)
    omega
  exact ⟨five_mono (f:=fun _ => 1) (fun i => (l i).1),fun w =>
    five_mono (f:=fun _ => 2) (fun i => (l i).2 w)⟩
end Prepub.K94.Packing
