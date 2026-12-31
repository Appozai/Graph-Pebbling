import GateCopies
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE Prepub.Far
namespace Prepub.TwoFar
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y : V}

omit [DecidableEq V] in
theorem distinct_list (p : Pair G r x y) (L : List V) (n : L.Nodup)
    (l : ∀ i ∈ L, G.adj i r) : (r::x::y::L).Nodup := by
  have a : r ∉ L := fun k => G.irrefl _ (l _ k)
  have b : x ∉ L := fun k => p.first.2 (l _ k)
  have c : y ∉ L := fun k => p.second.2 (l _ k)
  simp [a,b,c,n,Ne.symm p.first.1,Ne.symm p.second.1,p.distinct]

theorem leaf (p : Pair G r x y) (e : G.adj x y) (pos : 0 < A G r y x) :
    Fits G r (G.order + max 1 (5 - A G r y x)) := by
  classical
  let L := selected G (solo G r y x)
  have len : L.length = A G r y x := count_sel _ _
  have test (i) : i ∈ L ↔ solo G r y x i := mem_sel _ _ _
  obtain ⟨g,t⟩ := (positive _ (solo G r y x)).mp pos
  let m := max 2 L.length
  let a : Fin (m+3) := ⟨0,by omega⟩
  let u : Fin (m+3) := ⟨1,by omega⟩
  let v : Fin (m+3) := ⟨2,by omega⟩
  let gate (i : Nat) := if h : i < L.length then L[i] else g
  have valid (i : Nat) : solo G r y x (gate i) := by
    unfold gate; split
    · exact (test _).mp (List.getElem_mem _)
    exact t
  let f (i : Fin (m+3)) :=
    if i.val=0 then r else if i.val=1 then y else if i.val=2 then x else gate (i.val-3)
  have fa : f a = r := rfl
  have fu : f u = y := rfl
  have fv : f v = x := rfl
  have hit (i : V) (k : i ∈ L) : ∃ j, f j = i := by
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem k
    refine ⟨⟨j+3,by unfold m; omega⟩,?_⟩
    simp [f,gate,hj]
  have link {i j : Fin (m+3)} (s : i.val<2) (h : 3≤j.val) : G.adj (f i) (f j) := by
    have l : f j = gate (j.val-3) := by simp only [f,(show j.val≠0 by omega),(show j.val≠1 by omega),(show j.val≠2 by omega),↓reduceIte]
    rw [l]
    rcases valid (j.val-3) with ⟨h1,h2,_⟩
    by_cases b : i.val=0
    · rw [show i=a from Fin.ext b,fa]; exact G.symm h1
    rw [show i=u from Fin.ext (show i.val=1 by omega),fu]; exact h2
  have hom {i j} (h : (DmGraph m).adj i j) : G.adj (f i) (f j) := by
    rcases h with ⟨s,d⟩|⟨s,d⟩|⟨s,d⟩|⟨s,d⟩
    · rw [show i=u from Fin.ext s,show j=v from Fin.ext d,fu,fv]; exact G.symm e
    · rw [show i=v from Fin.ext s,show j=u from Fin.ext d,fv,fu]; exact e
    · exact link s d
    exact G.symm (link s d)
  have cov (i) (h : ∀ j, f j ≠ i) : G.adj i (f a) := by
    rw [fa]
    apply Classical.byContradiction; intro bad
    rcases p.full i ⟨fun t => h a (fa.trans t.symm),bad⟩ with d|d
    · exact h v (fv.trans d.symm)
    exact h u (fu.trans d.symm)
  have size (B : List V) (l : ∀ i, f i ∈ B) :
      max 8 (m+4) ≤ B.length + max 1 (5-A G r y x) := by
    have d := distinct_list p L (G.nodup.filter _) (fun i h => ((test i).mp h).1)
    have low : (r::x::y::L).length ≤ B.length := by
      apply nodup_sub_length_le d
      intro i h; simp only [List.mem_cons] at h
      rcases h with rfl|rfl|rfl|h
      · exact fa ▸ l a
      · exact fv ▸ l v
      · exact fu ▸ l u
      obtain ⟨j,d⟩ := hit i h; exact d ▸ l j
    simp only [List.length_cons] at low
    unfold m; omega
  intro W _ H b q h
  have w : HasRootedUpper (Cart (DmGraph m) H) (a,b) 1 (max 8 (m+4)*q) :=
    thm_Dm_odd2pp m (by unfold m; omega) H h.con b q h.up h.odd
  exact extend h.odd w f hom cov size

#print axioms leaf
end Prepub.TwoFar
