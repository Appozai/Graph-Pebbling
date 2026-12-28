import WidthReceiver
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Width
set_option maxHeartbeats 1600000
variable {D m l : Nat} {s : Fin (D-3) → Nat}

theorem load_pool (B F A : Board (V s m l)) (i : Fin m) :
    together m l (grpPairs B) i ≤ 2*together m l (grpPairs (R A F)) i +
      together m l (totalGroup (debit B F)) i + load (row B i) := by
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
    unfold j at b
    simp [together,load,row,sing,topHalf,e]; omega
  simp [together,load,row,sing,topHalf,e]; omega

theorem compressed (hl : l ≤ m) (A : Board (V s m l))
    {B F : Board (V s m l)} {n : Nat} (p : ZeroLossReachN (G s m l) n B F) :
    botPool B ≤ 2*botPool (R A F) + total (rows B) load + 1 + n := by
  have v := total_le_total (xs:=ids m) (fun i _ => load_pool B F A i)
  rw [total_add,total_add,total_scale_left,← pack hl,← pack hl,← pack hl] at v
  have h := debit_cap p
  rw [raw] at h
  have a : B .vx / 2 ≤ 2*(R A F .vx/2)+debit B F .vx+1 := by
    simp only [R,addBoard,halfFloor,debit]; omega
  unfold rows
  rw [sum_map]
  unfold ids totalGroup at *
  unfold botPool
  omega
end Width
