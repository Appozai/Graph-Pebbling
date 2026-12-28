import GatePeaks
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {C : Board Pt}
theorem tiny (h : Losing C) (m : 126 ≤ mass graph C) : ∀ x, net x=7 → C x<6 := by
  have p := profile C
  have o := off_profile C
  have a := allowance h
  have sm : ∀ x, net x=7 → C x<8 := by
    intro x g
    apply Nat.lt_of_not_ge; intro b
    have := peak_limit h; have := pair_cap h
    have := positive g (show 2 ≤ C x by omega)
    have := bonus_big h g b
    by_cases v : U C ≤ 2
    · have := o.2.1 v;omega
    omega
  intro x g
  apply Nat.lt_of_not_ge; intro b
  have := bonus_six h g b
  have := positive g (show 2 ≤ C x by omega)
  have := bounded 3 sm
  omega

abbrev PairsZ (C : Board Pt) := mass graph (zPairs C)
abbrev Em (C : Board Pt) := mass graph (zEven C)
theorem status (h : Losing C) (m : 126 ≤ mass graph C) :
    1 ≤ count C ∧ count C ≤ PairsZ C ∧ PairsZ C ≤ 2*count C ∧
      (count C < PairsZ C → 8 ≤ J C) := by
  have a : ∃ x, net x=7 ∧ 2 ≤ C x := by
    apply Classical.byContradiction; intro k
    exact h (quiet126 (fun x g => Nat.le_of_not_gt (fun v => k ⟨x,g,v⟩)) m)
  obtain ⟨x,g,b⟩ := a
  have v : count C ≤ PairsZ C := by
    unfold PairsZ; rw [pairs]; apply total_le_total; intro y _; unfold busy; split <;> omega
  refine ⟨positive g b,v,bounded 2 (tiny h m),?_⟩
  intro r
  by_cases t : ∃ y, net y=7 ∧ 4 ≤ C y
  · obtain ⟨y,t,u⟩ := t; exact (bonus_four h t u).1
  have n := bounded (C:=C) 1 (fun y i => Nat.lt_of_not_ge (fun l => t ⟨y,i,l⟩))
  unfold PairsZ at *; omega

theorem residual (h : Losing C) (m : 126 ≤ mass graph C) :
    (count C=1 ∧ (PairsZ C=1 ∨ PairsZ C=2 ∧ Em C ≤ 3)) ∨
    (count C=2 ∧ (PairsZ C=2 ∧ Em C ≤ 2 ∨ PairsZ C=3 ∧ Em C=0 ∨ PairsZ C=4 ∧ Em C ≤ 1)) ∨
    (count C=3 ∧ (PairsZ C=3 ∧ Em C ≤ 1 ∨ 5 ≤ PairsZ C ∧ PairsZ C ≤ 6 ∧ Em C=0)) := by
  have p := profile C; have o := off_profile C; have a := allowance h
  have z := status h m
  unfold PairsZ Em at *
  by_cases v : U C ≤ 2
  · have := o.2.1 v; omega
  by_cases w : U C=3
  · have := o.2.2 w; omega
  omega

theorem residual127 (h : Losing C) (m : 127 ≤ mass graph C) :
    PairsZ C=1 ∨ (PairsZ C=2 ∧ Em C ≤ 1) := by
  have k : 126 ≤ mass graph C := by omega
  have p := profile C; have o := off_profile C; have a := allowance h
  have z := status h k
  unfold PairsZ Em at *
  by_cases v : U C ≤ 2
  · have := o.2.1 v;omega
  omega
end Prepub.K94.Packing
