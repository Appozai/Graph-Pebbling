import OccupiedRows
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Width
namespace Occupied
set_option maxHeartbeats 1800000
variable {D m l : Nat} {s : Fin (D-3) → Nat}

theorem numS (hl : l ≤ m) (B : Board (V s m l)) :
    total (ids m) (fun i => (row B i).hasSingle) = l := by
  have e := Donor.extend_sum hl (fun _ => 1)
  simpa [Row.hasSingle,row,total_const,ids] using e

theorem select (B : Board (V s m l)) (hl : l ≤ m) (u : Nat) (h : u+midPairs B ≤ m) :
    ∃ ys : List (Fin m), ys.Nodup ∧ ys.length = u ∧ ∀ i ∈ ys, B (.mid (left l i)) < 2 := by
  let xs := (ids m).filter (fun i => decide (B (.mid (left l i)) < 2))
  have enough : u ≤ xs.length := by
    have v := total_le_total (xs:=ids m) (f:=fun _ => 1)
      (g:=fun i => (if B (.mid (left l i)) < 2 then 1 else 0) + together m l (halfMid B) i)
      (by intro i _; unfold together halfMid; split <;> omega)
    rw [total_const,Nat.mul_one,total_add,← pack hl,← filter_len_eq_total_prop] at v
    change (ids m).length ≤ xs.length + midPairs B at v
    rw [show (ids m).length=m from List.length_finRange] at v
    omega
  have n : xs.Nodup := (List.nodup_finRange _).filter _
  refine ⟨xs.take u,take_nd n _,by simp [Nat.min_eq_left enough],?_⟩
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hi)).2

theorem charge_selected (B : Board (V s m l)) (i : Fin m) (ys : List (Fin m))
    (good : i ∈ ys → B (.mid (left l i)) < 2) :
    (row B i).odd+together m l (sites B) i+2*pick B ys i ≤
    8+4*(row B i).hasSingle+2*mark ys i := by
  have a := (row B i).cheap_bound
  have b := (row B i).caps
  have c := (row_sites B i).1
  by_cases e : i.val < l
  · have h : (row B i).hasSingle = 1 := by simp [Row.hasSingle,row,e]
    by_cases p : i ∈ ys <;> simp only [pick,mark,p,↓reduceIte] <;> omega
  have al : (groupVerts (D:=D) (s:=s) (r3:=m) (r1:=l) (left l i)).length=3 := by
    unfold groupVerts; rw [dite_eq_left i.isLt]; simp
  have d := group_sites B (left l i)
  rw [al] at d
  have z := (row B i).hw
  have w := (row B i).ho
  have t := (row B i).ht
  have q : 2*(row B i).w+(row B i).o+min (row B i).t 3+2*(row B i).first ≤ 10 := by
    unfold Row.first need; omega
  by_cases p : i ∈ ys
  · have g : halfMid B (left l i) = 0 := by specialize good p; unfold halfMid; omega
    rw [g] at d
    simp [pick,mark,p,together,Row.cheap,Row.hasSingle,Row.odd,row,e,sing] at q ⊢
    omega
  simp [pick,mark,p,together,Row.hasSingle,Row.odd,row,e,sing] at z w ⊢
  omega

theorem partial_plan (B : Board (V s m l)) (hl : l ≤ m) (u : Nat) (h : u+midPairs B ≤ m) :
    ∃ f : Fin (m+l) → Nat, total (ids (m+l)) f = u ∧
      total (rows B) Row.odd + total (ids (m+l)) (sites B) +
        2*total (ids (m+l)) (fun j => fee B j (f j)) ≤ 8*m+4*l+2*u := by
  obtain ⟨ys,n,len,g⟩ := select B hl u h
  obtain ⟨f,hf,c⟩ := chosen B hl ys n
  refine ⟨f,hf.trans len,?_⟩
  have a := total_le_total (xs:=ids m) (fun i _ => charge_selected B i ys (g i))
  rw [total_add,total_add,← pack hl,total_scale_left,total_add,total_add,total_const,
    total_scale_left,numS hl B,total_scale_left,sum_mark n,len,show (ids m).length=m from List.length_finRange] at a
  unfold rows; rw [sum_map,c]; omega
end Occupied
