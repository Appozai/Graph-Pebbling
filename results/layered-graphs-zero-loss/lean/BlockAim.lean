import BlockPool
open GraphPebbling.Core GraphPebbling.PaperD BlockCost
namespace Blocks
set_option maxHeartbeats 1400000
variable {D m l : Nat} {s : Fin (D-3) → Nat}
variable (B : Board (V s m l)) (i : Fin m)

abbrev tri (i : Fin m) (t : Fin 3) : V s m l := .bot3 i t
theorem odd_tri :
    (row B i).o = B (tri i 0)%2 + B (tri i 1)%2 + B (tri i 2)%2 := by
  change grpOdds B (left l i) = _
  unfold grpOdds groupVerts
  rw [dite_eq_left i.isLt,show List.finRange 3 = [0,1,2] by rfl]
  simp [total,tri,Nat.add_assoc]

theorem ceil_tri :
    (row B i).t = (B (tri i 0)+1)/2 + (B (tri i 1)+1)/2 + (B (tri i 2)+1)/2 := by
  change grpPairs B (left l i) + (row B i).o = _
  rw [odd_tri]
  unfold grpPairs groupVerts
  rw [dite_eq_left i.isLt,show List.finRange 3 = [0,1,2] by rfl]
  simp [total,tri]; omega

theorem eligible (h : (row B i).bonus = 1) :
    i.val < l ∧ ∀ t, B (tri i t)%2 = 1 := by
  unfold Row.bonus at h
  split at h
  · rename_i p
    have a : i.val < l := by simpa [row] using p
    refine ⟨a,?_⟩
    intro t
    unfold good at h
    rw [odd_tri] at h
    have : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases this with rfl | rfl | rfl <;> split at h <;> omega
  contradiction

theorem score_down (hi : i.val < l) (ho : (row B i).o ≤ 2) (ht : 2 ≤ (row B i).t) :
    (row B i).improved = 1 := by
  have p : (row B i).paired = true := by simp [row,hi]
  let x := row B i
  have b := (gamma x.hw x.hv x.ho x.hb x.ht x.hu).2.1 ht ho
  exact ite_eq_left ⟨p,b⟩

def aim (i : Fin m) : Fin 3 :=
  if B (tri i 0)%2=0 ∧ B (tri i 1)%2=0 ∧ B (tri i 2)%2=1 then 2 else 1

theorem nz (j : Fin m) : aim B j ≠ 0 := by unfold aim; split <;> decide

def dest (xs : List (Fin m)) : List (V s m l) :=
  xs.map (fun i => tri i 0) ++ xs.map (fun i => tri i (aim B i))

theorem dest_nd {xs : List (Fin m)} (nd : xs.Nodup) : (dest B xs).Nodup := by
  rw [dest,List.nodup_append]
  refine ⟨map_nd nd (by intro i j e; exact (LambdaVert.bot3.inj e).1),
    map_nd nd (by intro i j e; exact (LambdaVert.bot3.inj e).1),?_⟩
  intro x hx y hy e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact nz B j (LambdaVert.bot3.inj e.symm).2

theorem hit (xs : List (Fin m)) (nd : xs.Nodup) (h : i ∈ xs)
    (hi : i.val < l) (C : Board (V s m l))
    (eq : ∀ x, C x = B x + (dest B xs).count x) : (row C i).improved = 1 := by
  have k (t : Fin 3) : (dest B xs).count (tri i t) =
      if t=0 ∨ t=aim B i then 1 else 0 := by
    have iff : tri (s:=s) (l:=l) i t ∈ dest B xs ↔ t=0 ∨ t=aim B i := by
      simp [dest,tri]
      constructor
      · rintro (⟨_,_,rfl,e⟩|⟨_,_,rfl,e⟩)
        · exact .inl e.symm
        exact .inr e.symm
      rintro (a|a)
      · exact .inl ⟨i,h,rfl,a.symm⟩
      exact .inr ⟨i,h,rfl,a.symm⟩
    split
    · rename_i p
      have a := List.count_pos_iff.mpr (iff.mpr p)
      have b := distinct_counts _ (dest_nd B nd) (tri i t); omega
    exact List.count_eq_zero.mpr fun e => by have := iff.mp e; contradiction
  have e (t) : C (tri i t) = B (tri i t) + (if t=0 ∨ t=aim B i then 1 else 0) := by rw [eq,k]
  apply score_down C i hi
  · rw [odd_tri,e,e,e]
    unfold aim
    split <;> simp <;> omega
  · rw [ceil_tri,e,e,e]
    unfold aim
    split <;> simp <;> omega

theorem aligned {α β : Type} (f : α → Option (Fin m)) (g : β → Option (Fin m))
    (xs : List α) (ys : List β) (z : List (Option (Fin m) × α))
    (hx : z.map Prod.snd = xs) (hy : z.map Prod.fst = ys.map g)
    (ok : ∀ a ∈ z, a.1 ≠ f a.2) :
    ∀ e ∈ xs.zip ys, g e.2 ≠ f e.1 := by
  subst xs
  induction z generalizing ys with
  | nil => simp
  | cons p z ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hy
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · have a := ok p (.head _)
        exact hy.1 ▸ a
      exact ih _ hy.2 (fun a ha => ok a (.tail _ ha)) e h
end Blocks
