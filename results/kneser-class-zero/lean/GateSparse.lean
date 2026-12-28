import GateReach
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {C : Board Pt} {x : Pt} {i : Idx}

theorem bookY (h : Losing C) :
    sumFive (slack C) + Y C + Em C + mass graph C = 130 + 2*PairsZ C := by
  have m := conservation h; rw [(ycount C).2] at m; unfold PairsZ;omega

theorem degreeY (C : Board Pt) : sumFive (degree C) ≤ 2*Y C := by
  have q (i : Idx) : degree C i ≤ costY C i := by
    unfold degree costY
    rw [five_total (fun j => meets i j C)]
    apply total_le_total; intro y _
    by_cases v : chart i y=4
    · have t := middle_at y i v
      have a : ∃ k, ∀ j, i ≠ j → chart j y=4 → j=k := by
        by_cases z : ∃ k, i ≠ k ∧ chart k y=4
        · obtain ⟨k,s,b⟩ := z
          refine ⟨k,?_⟩
          intro j l r; apply Classical.byContradiction; intro n
          have := no_three y i v k s b j l (Ne.symm n); omega
        exact ⟨i,fun j l r => False.elim (z ⟨j,l,r⟩)⟩
      obtain ⟨k,a⟩ := a
      have z := five_mono (f:=fun j => meets i j C y)
        (g:=fun j => single k 1 j * (1-C y%2)) (by
          intro j; unfold meets; split
          · rename_i h; simp [single,a j h.1 h.2.2,voids,t]
          exact Nat.zero_le _)
      have eq : sumFive (fun j => single k 1 j * (1-C y%2)) = 1-C y%2 := by
        rw [show sumFive (fun j => single k 1 j * (1-C y%2)) = sumFive (single k 1)*(1-C y%2)
          by simp only [sumFive,Nat.add_mul],five_single,Nat.one_mul]
      rw [eq] at z; simp only [yLoss,v,↓reduceIte];exact z
    simp [meets,v,sumFive]
  have := five_mono q; rw [(ycount C).1] at this;exact this

theorem degrees (h : Losing C) : 15 ≤ 2*Y C + 8*sumFive (slack C) := by
  have t := five_mono (f:=fun _ => 3) (g:=fun i => degree C i + sumFive (slack C) + 3*slack C i)
    (degree_need h)
  have := degreeY C; simp only [sumFive] at *; omega

theorem source (p : 1 ≤ PairsZ C) : ∃ x, net x=7 ∧ 2 ≤ C x := by
  apply Classical.byContradiction; intro k
  have t := pairless (C:=C) (fun y i => Nat.le_of_not_gt (fun l => k ⟨y,i,l⟩))
  unfold PairsZ at p; omega

theorem one_forbidden (h : Losing C) (m : 126 ≤ mass graph C) (p : PairsZ C=1) : False := by
  obtain ⟨x,g,b⟩ := source (C:=C) (by omega)
  have a := bookY h
  by_cases q : Em C ≤ 2
  · have := pressure h g b 1 (by omega); omega
  have y := (ycount C).2
  have s : sumFive (slack C) ≤ 2 := by
    by_cases r : holesAll C ≤ 3
    · have := (scarce h g b r).1;omega
    omega
  have t := five_mono (f:=fun _ => 1) (g:=fun i => degree C i + slack C i) (by
    intro i;have := degree_need h i;omega)
  have := degrees h; have := degreeY C; simp only [sumFive] at *; omega

theorem into_bound (h : Losing C) (g : net x=7) (b : 4 ≤ C x) (i : Idx) :
    need C i ≤ costY C i := by
  have t {B : Board Pt} {z : Pt} (l : Losing B) (on : chart i z=2) (a : 2 ≤ B z) :
      need B i ≤ costY B i := by
    have r := arms i z on
    have n : parent i z ≠ sister i z := fun e => r.2.2.2.2 (congrArg (parent i) e)
    exact Nat.le_trans (branches l a on) (submass (yLoss B i) (by simp [into,n]))
  rcases low_far x g i with off|on
  · obtain ⟨y,_,_,e,_,z,_⟩ := (ok i).strategy.choice x off
    have s : net y=7 := ((sizes i).2 y).2 (by omega) (by omega)
    obtain ⟨D,d,l,q,r⟩ := step h e (by omega)
    obtain ⟨A,u,_,v,w⟩ := step d e (by omega)
    have a := t u z (by omega)
    have f := outside i g s C r
    have k := outside i g s D w
    unfold need costY at *
    rwa [k.1,k.2,f.1,f.2] at a
  exact t h on (by omega)

theorem double_cost (h : Losing C) (g : net x=7) (b : 4 ≤ C x) :
    6 ≤ sumFive (slack C) + Y C := by
  have a := five_mono (f:=fun _ => 2) (g:=fun i => slack C i + costY C i) (by
    intro i
    have u := into_bound h g b i
    unfold need at u; unfold slack;omega)
  have := degrees h
  have := (ycount C).1
  simp only [sumFive] at *; omega

theorem limited (h : Losing C) (m : 126 ≤ mass graph C) :
    (3 ≤ PairsZ C ∧ PairsZ C ≤ 4 ∧ Em C ≤ 1) ∨
    (5 ≤ PairsZ C ∧ PairsZ C ≤ 6 ∧ Em C=0) := by
  have r := residual h m;have u := bookY h
  have p : PairsZ C ≠ 1 := one_forbidden h m
  have q : PairsZ C ≠ 2 := by
    intro e
    obtain ⟨x,a,b⟩ := source (C:=C) (by omega)
    by_cases z : Em C ≤ 2
    · have := pressure h a b 1 (by omega);omega
    have t : ∃ y, net y=7 ∧ 4 ≤ C y := by
      apply Classical.byContradiction; intro k
      have s := bounded (C:=C) 1 (fun y i => Nat.lt_of_not_ge (fun l => k ⟨y,i,l⟩))
      change PairsZ C ≤ _ at s; omega
    obtain ⟨y,g,v⟩ := t
    have := double_cost h g v;omega
  omega

theorem local127 (C : Board Pt) (m : 127 ≤ mass graph C) : Solves graph C 0 := by
  apply Classical.byContradiction; intro h
  have := residual127 h m;have := limited h (by omega);omega

theorem upper127 : HasUpperPrice graph 127 := transport 127 local127
end Prepub.K94.Packing
