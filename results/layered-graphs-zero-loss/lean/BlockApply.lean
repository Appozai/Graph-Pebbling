import BlockRows
open GraphPebbling.Core GraphPebbling.PaperD BlockCost
namespace Blocks
set_option maxHeartbeats 1200000
variable {D m l : Nat} {s : Fin (D-3) → Nat}

def charge (w t k : Nat) := (2*k-w) + (2*k-w-t)
def fee (B : Board (V s m l)) (j : Fin (m+l)) (k : Nat) :=
  charge (bit B j) (topHalf B j) k

theorem payB (B : Board (V s m l)) (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (fail : ¬ Delivers (G s m l) B .v0 2) (f : Fin (m+l) → Nat)
    (enough : reqTwo B (D-3) (Nat.le_refl _) ≤ midPairs B+total (ids (m+l)) f) :
    botPool B < total (ids (m+l)) (fun j => fee B j (f j)) := by
  simpa only [fee,charge,bit,topHalf,Nat.sub_sub,Nat.add_assoc] using insufficient hD hs B fail f enough

theorem payC (B : Board (V s m l)) (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (fail : ¬ Delivers (G s m l) B .v0 1) (f : Fin (m+l) → Nat)
    (enough : upperReq B (D-3) (Nat.le_refl _) ≤ midPairs B+total (ids (m+l)) f) :
    botPool B < total (ids (m+l)) (fun j => fee B j (f j)) := by
  simpa only [fee,charge,bit,topHalf,Nat.sub_sub,Nat.add_assoc] using insufficient_one hD hs B fail f enough

theorem place (B : Board (V s m l)) (hl : l ≤ m)
    (n c : Fin m → Nat)
    (loc : ∀ i, ∃ a b, a+b=n i ∧ ((row B i).paired=false → b=0) ∧
      charge (row B i).w (row B i).t a + charge (row B i).v (row B i).u b = c i) :
    ∃ f : Fin (m+l) → Nat, total (ids (m+l)) f = total (ids m) n ∧
      total (ids (m+l)) (fun j => fee B j (f j)) = total (ids m) c := by
  let a i := Classical.choose (loc i)
  let b i := Classical.choose (Classical.choose_spec (loc i))
  have eq (i) : a i+b i=n i ∧ ((row B i).paired=false → b i=0) ∧
      charge (row B i).w (row B i).t (a i) + charge (row B i).v (row B i).u (b i) = c i :=
    Classical.choose_spec (Classical.choose_spec (loc i))
  let f := fun j : Fin (m+l) => if h : j.val < m then a ⟨j.val,h⟩ else b ⟨j.val-m,by omega⟩
  have lef (i : Fin m) : f (left l i) = a i := by simp [f,left,i.isLt]
  have rig (i : Fin m) (h : i.val<l) : f (right m ⟨i.val,h⟩) = b i := by
    simp [f,right]; intro; omega
  refine ⟨f,?_,?_⟩ <;> rw [pack hl] <;> apply total_congr <;> intro i _
  · rw [←(eq i).1]
    by_cases h : i.val < l
    · simp [together,lef,h,rig i h]
    have q := (eq i).2.1 (by simp [row,h])
    simp [together,lef,h,q]
  · rw [←(eq i).2.2]
    by_cases h : i.val < l
    · simp [together,lef,h,rig i h,row,sing,fee]
    have q := (eq i).2.1 (by simp [row,h])
    simp [together,lef,h,q,row,sing,fee,charge]

theorem index_plan {Y : Type} [DecidableEq Y] (r : Y → Row)
    (ys : List Y) (nd : ys.Nodup) (ks : List Nat) (ok : legal (ys.map r) ks) :
    ∃ n : Y → Nat, (∀ i, n i ≤ 2) ∧ total ys n = total ks id ∧
      total ys (fun i => (r i).charge (n i)) = expense (ys.map r) ks := by
  induction ys generalizing ks with
  | nil =>
    cases ks with
    | nil => exact ⟨fun _ => 0,fun _ => Nat.zero_le _,rfl,rfl⟩
    | cons => exact False.elim ok
  | cons x xs ih =>
    cases ks with
    | nil => exact False.elim ok
    | cons k ks =>
      rw [List.nodup_cons] at nd
      obtain ⟨n,h,a,b⟩ := ih nd.2 ks ok.2
      let f := fun y => if y=x then k else n y
      have same (y) (hy : y ∈ xs) : f y = n y := by
        have ne : y ≠ x := fun e => nd.1 (e ▸ hy)
        simp [f,ne]
      have le : k ≤ 2 := ok.1
      have t : total xs (fun i => (r i).charge (f i)) = expense (xs.map r) ks := by
        rw [←b]; apply total_congr; intro i hi; rw [same i hi]
      refine ⟨f,fun i => by unfold f; split; exact le; exact h i,?_,?_⟩
      · rw [total_cons,total_congr same,a]; simp [f]
      · rw [total_cons,t]; simp [f,expense]

theorem multB (B : Board (V s m l)) (hl : l ≤ m) (ks : List Nat) (ok : legal (rows B) ks) :
    ∃ f : Fin (m+l) → Nat, total (ids (m+l)) f = total ks id ∧
      total (ids (m+l)) (fun j => fee B j (f j)) = expense (rows B) ks := by
  obtain ⟨n,h,a,b⟩ := index_plan (row B) (ids m) (List.nodup_finRange _) ks ok
  unfold rows at *
  rw [←a,←b]
  apply place B hl
  intro i
  generalize er : row B i = x
  have hi : n i = 0 ∨ n i = 1 ∨ n i = 2 := by have := h i; omega
  rcases hi with e | e | e
  · exact ⟨0,0,by simp [e,charge,Row.charge]⟩
  · exact ⟨1,0,by simp [e,charge,Row.charge,Row.first,need]⟩
  cases p : x.paired
  · exact ⟨2,0,by simp [e,charge,Row.charge,Row.full,p,twice]⟩
  · exact ⟨1,1,by simp [e,charge,Row.charge,Row.full,p,Row.first,need]⟩

theorem multC (B : Board (V s m l)) (hl : l ≤ m) (r : Nat) (hr : r ≤ m) :
    ∃ f : Fin (m+l) → Nat, total (ids (m+l)) f = r ∧
      total (ids (m+l)) (fun j => fee B j (f j)) = total ((rows B).take r) Row.cheap := by
  let ys := (ids m).take r
  let n := fun i => if i ∈ ys then 1 else 0
  let c := fun i => if i ∈ ys then (row B i).cheap else 0
  have nd : (ids m).Nodup := List.nodup_finRange _
  have ye (F : Fin m → Nat) :
      total (ids m) (fun i => if i ∈ ys then F i else 0) = total ys F := by
    have dj := List.nodup_append.mp (show (ys ++ (ids m).drop r).Nodup by simpa [ys] using nd)
    conv => lhs; rw [← List.take_append_drop r (ids m),total_append]
    have t : total ((ids m).drop r) (fun i => if i ∈ ys then F i else 0) = 0 := by
      apply total_zero_of_all_zero; intro i hi
      have ne : i ∉ ys := fun hy => dj.2.2 i hy i hi rfl
      simp [ne]
    rw [t,Nat.add_zero]
    apply total_congr; intro i hi
    simp [show i ∈ ys from hi]
  have a : total (ids m) n = r := by
    unfold n; rw [ye (fun _ => 1),total_const]; simp [ys,ids,Nat.min_eq_left hr]
  have b : total (ids m) c = total ((rows B).take r) Row.cheap := by
    unfold c rows; rw [ye (fun i => (row B i).cheap),←List.map_take,sum_map]
  rw [←b,←a]
  apply place B hl
  intro i
  by_cases hi : i ∈ ys
  · simp only [n,c,hi,↓reduceIte]
    generalize row B i = x
    cases p : x.paired
    · exact ⟨1,0,by simp [charge,p,Row.cheap,Row.first,need]⟩
    by_cases e : x.first ≤ need x.v x.u
    · refine ⟨1,0,by decide,by simp,?_⟩
      simp only [Row.cheap,p,↓reduceIte,Nat.min_eq_left e]
      simp [charge,Row.first,need]
    · refine ⟨0,1,by decide,by simp,?_⟩
      simp only [Row.cheap,p,↓reduceIte,Nat.min_eq_right (Nat.le_of_not_ge e)]
      simp [charge,need]
  exact ⟨0,0,by simp [n,c,hi,charge]⟩
end Blocks
