import OccupiedUpper
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Width
namespace Occupied
set_option maxHeartbeats 2000000
variable {D m l : Nat} {s : Fin (D-3) → Nat}

def touch (x : Row) :=
  x.w + min x.t 3 + x.v + (if x.paired then min x.u 1 else 0)

theorem charges (x : Row) :
    x.odd+touch x+2*x.first ≤ 12+2*x.hasSingle ∧
    x.odd+touch x+2*two x ≤ 16+2*x.hasSingle := by
  have := x.hw
  have := x.hv
  have := x.hb
  have := x.ho
  have := x.ht
  have := x.hu
  have t : 2*x.w+x.o+min x.t 3+2*need x.w x.t ≤ 10 ∧
      2*x.w+x.o+min x.t 3+2*twice x.w x.t ≤ 16 := by
    unfold need twice; omega
  have k : 2*x.v+x.b+min x.u 1+2*need x.v x.u ≤ 8 := by unfold need; omega
  cases p : x.paired
  · obtain ⟨v,b⟩ := x.absent p
    simp only [Row.odd,touch,two,Row.hasSingle,p,v,b,↓reduceIte,Bool.false_eq_true,Row.first,Row.full]
    omega
  simp only [Row.odd,touch,two,Row.hasSingle,p,↓reduceIte,Row.full,Row.first]
  omega

def sites (B : Board (V s m l)) (j : Fin (m+l)) := occ B (.mid j) + total (groupVerts j) (occ B)
def halfMid (B : Board (V s m l)) (j : Fin (m+l)) := B (.mid j)/2

theorem group_sites (B : Board (V s m l)) (j : Fin (m+l)) :
    sites B j ≤ 1+(groupVerts (s:=s) j).length ∧
    sites B j ≤ halfMid B j + bit B j + min (topHalf B j) (groupVerts (s:=s) j).length := by
  have a := total_le_total (xs:=groupVerts j) (f:=occ B) (g:=fun _ => 1) (fun x _ => (site B x).1)
  rw [total_const,Nat.mul_one] at a
  have b := total_le_total (xs:=groupVerts j) (f:=occ B) (g:=fun x => B x/2+B x%2)
    (fun x _ => (site B x).2.2)
  rw [total_add] at b
  have t : total (groupVerts j) (occ B) ≤ topHalf B j := b
  have := site B (.mid j)
  unfold sites bit halfMid
  omega

theorem row_sites (B : Board (V s m l)) (i : Fin m) :
    together m l (sites B) i ≤ 6 ∧
    together m l (sites B) i ≤ together m l (halfMid B) i + touch (row B i) := by
  have a := group_sites B (left l i)
  have al : (groupVerts (D:=D) (s:=s) (r3:=m) (r1:=l) (left l i)).length=3 := by
    unfold groupVerts; rw [dite_eq_left i.isLt]; simp
  rw [al] at a
  by_cases e : i.val < l
  · let j : Fin l := ⟨i.val,e⟩
    have b := group_sites B (right m j)
    have bl : (groupVerts (D:=D) (s:=s) (r3:=m) (r1:=l) (right m j)).length=1 := by
      unfold groupVerts; rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]; rfl
    rw [bl] at b
    simp [together,touch,row,sing,e]
    unfold j at b; omega
  simp [together,touch,row,sing,e]; omega

theorem coverage (B : Board (V s m l)) (hl : l ≤ m) :
    total (ids (m+l)) (sites B) ≤ 6*m ∧
    total (ids (m+l)) (sites B) ≤ midPairs B + total (rows B) touch := by
  have a := total_le_total (xs:=ids m) (g:=fun _ => 6) (fun i _ => (row_sites B i).1)
  have b := total_le_total (xs:=ids m) (fun i _ => (row_sites B i).2)
  rw [total_const,← pack hl] at a
  rw [← pack hl,total_add,← pack hl] at b
  change total (ids (m+l)) (sites B) ≤ _ ∧ _ ≤ total (ids (m+l)) (halfMid B) + _
  unfold rows
  rw [sum_map]
  have len : (ids m).length=m := List.length_finRange
  omega

-- Use the same legal plan as Width.donor_cost with the occupied-site charge.
theorem plan (B : Board (V s m l)) (hl : l ≤ m) (u : Nat) (a : m ≤ u) (b : u ≤ 2*m) :
    ∃ f : Fin (m+l) → Nat, total (ids (m+l)) f = u ∧
      total (rows B) Row.odd + total (rows B) touch +
        2*total (ids (m+l)) (fun j => fee B j (f j)) ≤ 8*m+2*l+4*u := by
  let ys := (ids m).take (u-m)
  have num : total (ids m) (mark ys) = u-m := by
    rw [sum_mark (take_nd (List.nodup_finRange _) _)]
    simp [Nat.min_eq_left (show u-m ≤ m by omega)]
  let n i := 1+mark ys i
  let c i := if i ∈ ys then two (row B i) else (row B i).first
  have ok (i : Fin m) : ∃ j k, j+k=n i ∧ ((row B i).paired=false → k=0) ∧
      charge (row B i).w (row B i).t j + charge (row B i).v (row B i).u k = c i := by
    by_cases e : i ∈ ys
    · by_cases z : (row B i).full < twice (row B i).w (row B i).t
      · have p : (row B i).paired=true := by
          unfold Row.full at z; split at z <;> first | assumption | omega
        refine ⟨1,1,by simp [n,mark,e],by simp [p],?_⟩
        simp only [c,e,↓reduceIte,two,Nat.min_eq_left (Nat.le_of_lt z)]
        simp [charge,Row.full,p,Row.first,need]
      refine ⟨2,0,by simp [n,mark,e],by simp,?_⟩
      simp only [c,e,↓reduceIte,two,Nat.min_eq_right (Nat.le_of_not_gt z)]
      simp [twice,charge]
    exact ⟨1,0,by simp [n,mark,e],by simp,by simp [c,e,charge,Row.first,need]⟩
  obtain ⟨f,q,h⟩ := place B hl n c ok
  have v := total_le_total (xs:=ids m)
    (f:=fun i => (row B i).odd+touch (row B i)+2*c i)
    (g:=fun i => 12+2*(row B i).hasSingle+4*mark ys i)
    (by
      intro i _
      have := charges (row B i)
      by_cases e : i ∈ ys <;> simp only [c,mark,e,↓reduceIte] <;> omega)
  have len : (ids m).length=m := List.length_finRange
  simp only [total_add,total_scale_left,total_const,len,num] at v
  have numS : total (ids m) (fun i => (row B i).hasSingle) = l := by
    have e := Donor.extend_sum hl (fun _ => 1)
    simpa [Row.hasSingle,row,total_const,ids] using e
  refine ⟨f,?_,?_⟩
  · rw [q]; unfold n; rw [total_add,total_const,len,num]; omega
  unfold rows; simp only [h,sum_map]; omega

end Occupied
