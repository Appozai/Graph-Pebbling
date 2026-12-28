import WidthPool
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Width
set_option maxHeartbeats 1600000
variable {D m l : Nat} {s : Fin (D-3) → Nat}

def pick (C : Board (V s m l)) (ys : List (Fin m)) (i : Fin m) :=
  if i ∈ ys then (row C i).cheap else 0

theorem chosen (C : Board (V s m l)) (hl : l ≤ m)
    (ys : List (Fin m)) (nd : ys.Nodup) :
    ∃ f : Fin (m+l) → Nat, total (ids (m+l)) f = ys.length ∧
      total (ids (m+l)) (fun j => fee C j (f j)) = total (ids m) (pick C ys) := by
  rw [←sum_mark nd]
  apply place C hl
  intro i
  by_cases hi : i ∈ ys
  · simp only [mark,pick,hi,↓reduceIte]
    generalize row C i = x
    cases p : x.paired
    · exact ⟨1,0,by simp [charge,p,Row.cheap,Row.first,need]⟩
    by_cases e : x.first ≤ need x.v x.u
    · refine ⟨1,0,by decide,by simp,?_⟩
      simp only [Row.cheap,p,↓reduceIte,Nat.min_eq_left e]
      simp [charge,Row.first,need]
    · refine ⟨0,1,by decide,by simp,?_⟩
      simp only [Row.cheap,p,↓reduceIte,Nat.min_eq_right (Nat.le_of_not_ge e)]
      simp [charge,need]
  exact ⟨0,0,by simp [mark,pick,hi,charge]⟩

theorem twice_test (hl : l ≤ m)
    (C : Board (V s m l)) (bank : Nat)
    (bill : ∀ f : Fin (m+l) → Nat,
      upperReq C (D-3) (Nat.le_refl _) ≤ midPairs C + total (ids (m+l)) f + bank →
      botPool C < total (ids (m+l)) (fun j => fee C j (f j)))
    (u : Nat) (small : 2*u ≤ m)
    (enough : upperReq C (D-3) (Nat.le_refl _) ≤ midPairs C + bank + u) :
    2*botPool C + 2 + m ≤ total (rows C) Row.cheap + 2*u := by
  let xs := (ids m).take u
  let ys := ((ids m).drop u).take u
  have nd : (xs ++ (ids m).drop u).Nodup := by simpa [xs,ids] using List.nodup_finRange m
  obtain ⟨a,b,c⟩ := List.nodup_append.mp nd
  have k : ys.Nodup := take_nd b u
  have ax : xs.length=u := by simp [xs,ids]; omega
  have bys : ys.length=u := by simp [ys,ids]; omega
  have over (zs : List (Fin m)) (d : zs.Nodup) (e : zs.length=u) :
      botPool C < total (ids m) (pick C zs) := by
    obtain ⟨f,fs,cost⟩ := chosen C hl zs d
    rw [←cost]; exact bill f (by omega)
  have x := over _ a ax
  have y := over _ k bys
  have le := total_le_total (xs:=ids m)
    (f:=fun i => pick C xs i + pick C ys i + 1)
    (g:=fun i => (row C i).cheap + mark xs i + mark ys i)
    (by
      intro i _
      have h := (row C i).cheap_bound.1
      have no : i ∈ xs → i ∉ ys := fun w v => c _ w _ (List.mem_of_mem_take v) rfl
      by_cases w : i ∈ xs
      · simp [pick,mark,w,no w]
      by_cases v : i ∈ ys <;> simp [pick,mark,w,v,h])
  rw [total_add,total_add,total_const,total_add,total_add,sum_mark a,sum_mark k,ax,bys,
    show (ids m).length=m from List.length_finRange] at le
  unfold rows; rw [sum_map]; omega

/-- If more than half of the maximal requirement survives, every step in
the upper recurrence uses the doubling term. This removes all width slack. -/
theorem sparse (C : Board (X s l)) (high : M D < 2*upperReq C (D-3) (Nat.le_refl _)) :
    total (ids (D-3)) (upMass C) + upperReq C (D-3) (Nat.le_refl _) ≤ M D := by
  have aux (k : Nat) (hk : k ≤ D-3) :
      let xs := (List.finRange k).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3)))
      upperReq C k hk ≤ 2^k ∧
      (2^k < 2*upperReq C k hk → total xs (upMass C) + upperReq C k hk ≤ 2^k) := by
    induction k with
    | zero => simp [upperReq]
    | succ k ih =>
      let j : Fin (D-3) := ⟨k,hk⟩
      obtain ⟨a,b⟩ := ih (by omega)
      have split :
          (List.finRange (k+1)).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3))) =
          (List.finRange k).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3))) ++ [j] := by
        rw [List.finRange_succ_last,List.map_append,List.map_map]; rfl
      have e : upperReq C (k+1) hk =
          max (upperReq C k (by omega) - upPairs C j) (2*upperReq C k (by omega) - upMass C j) := rfl
      dsimp only
      rw [split,total_append,total_cons,total_nil,Nat.pow_succ,e]
      constructor
      · omega
      intro gt; specialize b (by omega); omega
  have a := (aux _ (Nat.le_refl _)).2 high
  have e : (fun x : Fin (D-3) => (⟨x.val,x.isLt⟩ : Fin (D-3))) = id := by funext x; rfl
  rw [e,List.map_id] at a
  exact a

theorem dichotomy (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (C : Board (X s l)) (fail : ¬ Solves (H s l) C .v0)
    (bank : Nat)
    (bill : ∀ f : Fin (M D+l) → Nat,
      upperReq C (D-3) (Nat.le_refl _) ≤ midPairs C + total (ids (M D+l)) f + bank →
      botPool C < total (ids (M D+l)) (fun j => fee C j (f j)))
    (d q : Nat) (eq : price s ≤ mass (H s l) C + 2*bank + d) (wide : price s = 8*M D+q) :
    2*botPool C + 3 ≤ M D+d ∨ total (rows C) Row.improved + q < d := by
  have root : C .v0 = 0 := Nat.eq_zero_of_not_pos fun ge => fail ⟨C,.refl _,ge⟩
  obtain ⟨_,r,hp,_⟩ := lemma_2_1_delivery hD hs C fail _ (Nat.le_refl _)
  have up := lemma_2_1_telescoping star C hp
  let u := upperReq C (D-3) (Nat.le_refl _) - (midPairs C + bank)
  have lt : midPairs C + bank < upperReq C (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := bill (fun _ => 0) (by omega)
    simp [fee,charge,total_const] at no
  have cap : u ≤ M D := Nat.le_trans (Nat.sub_le _ _) r
  rw [mass_eq C hl,root,Nat.zero_add] at eq
  unfold price at eq wide
  by_cases small : 2*u ≤ M D
  · left
    have a := twice_test hl C bank bill u small (by unfold u;omega)
    have b := total_le_total (xs:=rows C) (g:=fun _ => 8)
      (f:=fun x => x.odd+2*x.cheap+x.improved) (fun x _ => x.cheap_bound.2)
    rw [total_add,total_add,total_scale_left,total_const,length_rows] at b
    unfold u ids at *; omega
  right
  have a := sparse C (by unfold u at small; omega)
  obtain ⟨f,hf,t⟩ := multC C hl u cap
  have no := bill f (by unfold u at hf; omega)
  rw [t] at no
  have c := cheapest (rows C) u (by simpa using cap)
  rw [length_rows] at c
  unfold u ids at *; omega
end Width
