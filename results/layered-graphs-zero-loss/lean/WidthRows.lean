import ParityLower
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Width
set_option maxHeartbeats 1800000

def clean (x : Row) := if x.t=x.o ∧ x.u=x.b ∧ x.odd ≤ 4 then 1 else 0
def two (x : Row) := min x.full (twice x.w x.t)

theorem local_cap (x : Row) :
    x.odd+two x ≤ 8+clean x ∧ x.odd + 2*clean x ≤ 6 ∧
    x.first+1 ≤ two x := by
  have s := x.caps
  have := x.hw
  have := x.hv
  have := x.hb
  have := x.ho
  have := x.ht
  have := x.hu
  have pos := cost_pos (t:=x.t) x.hw
  have pos2 := cost_pos (t:=x.u) x.hv
  refine ⟨?_,?_,?_⟩
  · by_cases c : x.bonus=0
    · unfold two; omega
    have p : x.paired = true := by
      cases e : x.paired
      · simp [Row.bonus,e] at c
      rfl
    have e : x.o=3 := by
      unfold Row.bonus good at c
      split at c <;> first | contradiction | (split at c <;> first | assumption | contradiction)
    simp only [two,Row.full,p,↓reduceIte,Row.first,clean,Row.odd,need,twice,e]
    split <;> omega
  · unfold clean; split <;> omega
  unfold two Row.full
  split <;> unfold Row.first <;> omega

def mark {m : Nat} (ys : List (Fin m)) (i : Fin m) := if i ∈ ys then 1 else 0

theorem sum_mark {m : Nat} {ys : List (Fin m)} (nd : ys.Nodup) : total (ids m) (mark ys) = ys.length := by
  induction ys with
  | nil => exact total_zero_of_all_zero (by simp [mark])
  | cons i ys ih =>
    obtain ⟨no,q⟩ := List.nodup_cons.mp nd
    have eq : mark (i::ys) = fun v => single i 1 v + mark ys v := by
      funext v; by_cases e : v=i
      · simp [mark,single,e,no]
      simp [mark,single,e]
    rw [eq,total_add,ih q]
    unfold single ids
    rw [total_ite_eq (List.nodup_finRange _) (by simp)]
    simp [Nat.add_comm]

variable {D m l : Nat} {s : Fin (D-3) → Nat}

theorem donor_cost (B : Board (V s m l)) (hl : l ≤ m) (u : Nat) (a : m ≤ u) (b : u ≤ 2*m) :
    ∃ f : Fin (m+l) → Nat, total (ids (m+l)) f = u ∧
      total (ids (m+l)) (fun j => fee B j (f j)) + total (rows B) Row.odd + (2*m-u)
        ≤ 8*m+total (rows B) clean ∧
      total (ids (m+l)) (fun j => fee B j (f j)) + total (rows B) Row.odd + (2*m-u)
        ≤ total (rows B) two + total (rows B) Row.odd := by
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
    (f:=fun i => c i+(row B i).odd+1) (g:=fun i => 8+clean (row B i)+mark ys i)
    (by
      intro i _
      have := local_cap (row B i)
      by_cases e : i ∈ ys <;> simp only [c,mark,e,↓reduceIte] <;> omega)
  have len : (ids m).length=m := List.length_finRange
  simp only [total_add,total_const,len,num] at v
  refine ⟨f,?_,?_⟩
  · rw [q]; unfold n; rw [total_add,total_const,len,num]; omega
  have w := total_le_total (xs:=ids m)
    (f:=fun i => c i+1) (g:=fun i => two (row B i)+mark ys i)
    (by
      intro i _
      have := local_cap (row B i)
      by_cases e : i ∈ ys <;> simp only [c,mark,e,↓reduceIte] <;> omega)
  rw [total_add,total_const,len,total_add,num] at w
  unfold rows; simp only [h,sum_map]; omega

theorem clean_odd (xs : List Row) : total xs Row.odd + 2*total xs clean ≤ 6*xs.length := by
  have h := total_le_total (xs:=xs) (f:=fun x => x.odd+2*clean x) (g:=fun _ => 6)
    (fun x _ => (local_cap x).2.1)
  rw [total_add,total_scale_left,total_const] at h; omega

/-- Upper bound on the number of bottom sites containing pairs. -/
def load (x : Row) := min (x.t-x.o) 3 + (if x.paired then min (x.u-x.b) 1 else 0)

theorem trade (x : Row) :
    x.odd + load x + 6*(two x + x.odd) ≤ 54+4*x.hasSingle := by
  have k := local_cap x
  have := x.ht
  have := x.hw; have := x.hv; have := x.ho; have := x.hb
  cases p : x.paired
  · obtain ⟨v,b⟩ := x.absent p
    simp only [Row.odd,load,two,Row.hasSingle,p,v,b,↓reduceIte,twice,Row.full,Bool.false_eq_true] at *
    omega
  simp only [load,Row.hasSingle,p,↓reduceIte]
  unfold clean at k; split at k <;> omega

theorem aggregate (hl : l ≤ m) (B : Board (V s m l)) :
    total (rows B) Row.odd + total (rows B) load +
      6*(total (rows B) two + total (rows B) Row.odd) ≤ 54*m+4*l := by
  have q : total (rows B) Row.hasSingle = l := by
    unfold rows
    rw [sum_map]
    have e := Donor.extend_sum hl (fun _ => 1)
    simpa [Row.hasSingle,row,total_const,ids] using e
  have z := total_le_total (xs:=rows B) (fun x _ => trade x)
  simp only [total_add,total_scale_left,total_const,length_rows,q] at z
  omega

theorem donor_clean (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (B : Board (X s l)) (fail : ¬ Delivers (H s l) B .v0 2)
    (bank : Nat) (bill : ∀ f : Fin (M D+l) → Nat,
      reqTwo B (D-3) (Nat.le_refl _) ≤ midPairs B + total (ids (M D+l)) f + bank →
      botPool B < total (ids (M D+l)) (fun j => fee B j (f j)))
    (E : Nat) (pos : 1 ≤ E) (above : price s < ceilHalfMass (H s l) B + bank)
    (eq : 8*M D+E ≤ ceilHalfMass (H s l) B + bank) :
    E ≤ total (rows B) clean ∧ M D+4*E ≤ botPool B+1 ∧
    M D+8*E+total (rows B) load ≤ botPool B+1+4*l := by
  have root : B .v0 < 2 := Nat.lt_of_not_ge fun ge => fail ⟨B,.refl _,ge⟩
  obtain ⟨_,r,hp,_⟩ := delivery_two hD hs B fail _ (Nat.le_refl _)
  have up := upper_ceiling star B hp
  let u := reqTwo B (D-3) (Nat.le_refl _) - (midPairs B + bank)
  have lt : midPairs B + bank < reqTwo B (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := bill (fun _ => 0) (by omega)
    simp [fee,charge,total_const] at no
  have hm : 2 ≤ M D := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ D-3 by omega)
  have bound : u ≤ 2*M D := Nat.le_trans (Nat.sub_le _ _) r
  have loss : ∀ ks, legal (rows B) ks → total ks id = u → botPool B < expense (rows B) ks := by
    intro ks ok e
    obtain ⟨f,hf,z⟩ := multB B hl ks ok
    rw [←z]
    apply bill
    unfold u at e; omega
  have cut (j : Nat) (hj : 1 ≤ j)
      (h : 6*M D+u+j ≤ botPool B+total (rows B) Row.odd+B .vx%2) : M D+j ≤ u := by
    have a := (donor (rows B) u (botPool B) (B .vx%2) j
      (by simpa using hm) (by omega) hj (by simpa using bound) (by simpa using h) loss).2.1
    rw [length_rows] at a; exact a
  rw [ceil_eq B hl] at above eq
  have high := Sharp.sparse B (by
    have a := cut 1 (by decide) (by unfold price u ids at *; omega)
    unfold u at a; omega)
  have sc : 6*M D+u+E ≤ botPool B+total (rows B) Row.odd+B .vx%2 := by unfold u; omega
  have k := cut E pos sc
  obtain ⟨f,hf,b⟩ := donor_cost B hl u (by omega) bound
  have no := bill f (by unfold u at hf; omega)
  have := aggregate hl B
  have h := clean_odd (rows B)
  rw [length_rows] at h; omega
end Width
