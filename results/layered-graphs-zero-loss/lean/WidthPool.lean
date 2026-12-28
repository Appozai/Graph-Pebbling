import WidthRows
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Width
set_option maxHeartbeats 2000000

def debit {Y : Type} (B F : Board Y) : Board Y := fun v => B v/2 - F v/2

theorem debit_cap {Y : Type} [DecidableEq Y] {J : Graph Y}
    {B F : Board Y} {n : Nat} (p : ZeroLossReachN J n B F) :
    mass J (debit B F) ≤ n := by
  induction p with
  | zero => exact Nat.le_of_eq (total_zero_of_all_zero (by simp [debit]))
  | @succ n A C D q step ih =>
    obtain ⟨x,y,e,_,_,a,b,c⟩ := step
    have le : leBoard (debit A D) (addBoard (debit A C) (single x 1)) := by
      intro v
      by_cases i : v=x
      · subst v; simp [debit,addBoard,single]; omega
      by_cases k : v=y
      · subst v; simp [debit,addBoard,single,i]; omega
      simp [debit,addBoard,single,i,c v i k]
    have := mass_mono J le
    rw [mass_add,mass_single] at this; omega

variable {D m l : Nat} {s : Fin (D-3) → Nat}
abbrev totalGroup (B : Board (V s m l)) (j : Fin (m+l)) := total (groupVerts j) B

theorem group_pool (B F A : Board (V s m l)) (j : Fin (m+l)) :
    grpPairs B j ≤ 2*grpPairs (R A F) j + totalGroup (debit B F) j +
      (groupVerts (s:=s) j).length := by
  have le := total_le_total (xs:=groupVerts (s:=s) j)
    (f:=fun x => B x/2) (g:=fun x => 2*(R A F x/2)+debit B F x+1)
    (by intro x _; simp only [R,addBoard,halfFloor,debit]; omega)
  rw [total_add,total_add,total_scale_left,total_const,Nat.mul_one] at le
  exact le

theorem row_pool (B F A : Board (V s m l)) (i : Fin m) :
    together m l (grpPairs B) i + 4*clean (row B i) ≤
    2*together m l (grpPairs (R A F)) i + together m l (totalGroup (debit B F)) i + 4 := by
  have a := group_pool B F A (left l i)
  have al : (groupVerts (D:=D) (s:=s) (r3:=m) (r1:=l) (left l i)).length=3 := by
    unfold groupVerts; rw [dite_eq_left i.isLt]; simp
  rw [al] at a
  by_cases e : i.val < l
  · let j : Fin l := ⟨i.val,e⟩
    have b := group_pool B F A (right m j)
    have bl : (groupVerts (D:=D) (s:=s) (r3:=m) (r1:=l) (right m j)).length=1 := by
      unfold groupVerts; rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]; rfl
    rw [bl] at b
    simp only [together,e,↓reduceDIte,clean]
    split
    · rename_i q
      have c := q.1; have d := q.2.1
      simp only [row,sing,e,↓reduceDIte,topHalf] at c d
      omega
    unfold j at b; omega
  simp only [together,e,↓reduceDIte,clean]
  split
  · rename_i q
    have c := q.1
    simp only [row,topHalf] at c
    omega
  omega

theorem pool_after (hl : l ≤ m) (A : Board (V s m l))
    {B F : Board (V s m l)} {n : Nat} (p : ZeroLossReachN (G s m l) n B F) :
    botPool B + 4*total (rows B) clean ≤ 2*botPool (R A F) + 4*m + 1 + n := by
  have v := total_le_total (xs:=ids m) (fun i _ => row_pool B F A i)
  rw [total_add,total_scale_left,total_add,total_add,total_scale_left,total_const,
    ← pack hl,← pack hl,← pack hl] at v
  have h := debit_cap p
  rw [raw] at h
  have a : B .vx / 2 ≤ 2*(R A F .vx/2)+debit B F .vx+1 := by
    simp only [R,addBoard,halfFloor,debit]; omega
  unfold rows
  rw [sum_map]
  unfold ids totalGroup at *
  rw [List.length_finRange] at v
  unfold botPool
  omega
end Width
