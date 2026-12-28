import GateRoutes
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {i : Idx} {C : Board Pt} {x : Pt} {rs : List Road}

theorem submass (B : Board Pt) {xs : List Pt} (n : xs.Nodup) :
    total xs B ≤ mass graph B := by
  let m z := decide (z ∈ xs)
  have e : total xs B = total (graph.verts.filter m) B :=
    total_nodup_perm_eq _ _ n (graph.nodup.filter _) (by intro z; simp [m,graph.complete]) _
  rw [e]; unfold mass; rw [total_filter_split graph.verts m B]; omega

theorem paths_cost (C : Board Pt) (n : (rs.flatMap visits).Nodup) :
    total rs (fun r => total (visits r) (voids C)) ≤ holesAll C := by
  apply Nat.le_trans _ (submass (voids C) n)
  clear n
  induction rs with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    rw [List.flatMap_cons,total_append,total_cons]; exact Nat.add_le_add_left ih _

theorem road_open (h : Losing C) (e : eligible i x) (b : 2 ≤ C x)
    (ok : check i x rs=true) (r : Road) (a : r ∈ rs) (z : total (visits r) (voids C)=0) :
    chart i (parent i r.1)=8 ∧ (chart i x=4 → parent i x ≠ parent i r.1) ∧
    ∃ D, Losing D ∧ Delta i C D x r.1 (outgoing i x) 1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have q := ok.1 r a
  simp only [usable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
  have n : (x::visits r).Nodup := by
    have tail := List.nodup_cons.mp ok.2.1
    have u : (visits r).Nodup := by
      suffices ∀ t : List Road, (t.flatMap visits).Nodup → r ∈ t → (visits r).Nodup from this _ tail.2 a
      intro t; induction t with
      | nil => simp
      | cons y ys ih =>
        rw [List.flatMap_cons,List.nodup_append,List.mem_cons]
        rintro ⟨k,l,_⟩ (rfl|m)
        · exact k
        exact ih l m
    exact List.nodup_cons.mpr ⟨fun v => tail.1 (List.mem_flatMap.mpr ⟨r,a,v⟩),u⟩
  refine ⟨((levels i r.1).1 q.1.2.1).2,q.1.2.2,ride h e.1 q.1.2.1 _ q.1.1 b n ?_⟩
  intro y m
  have k := total_eq_zero_iff.mp z y m
  unfold voids at k
  simp only [q.2 y m,↓reduceIte] at k; omega

theorem one_exit (h : Losing C) (e : eligible i x) (b : 2 ≤ C x)
    (ok : check i x rs=true) (s : holesAll C < rs.length) : sideScore i C < 6 := by
  have nd := (List.nodup_cons.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).1).2
  have live : ∃ r ∈ rs, total (visits r) (voids C)=0 := by
    apply Classical.byContradiction; intro no
    have k := total_le_total (xs:=rs) (f:=fun _ => 1) (g:=fun r => total (visits r) (voids C))
      (by intro r a; have l : total (visits r) (voids C) ≠ 0 := fun z => no ⟨r,a,z⟩; omega)
    rw [total_const,Nat.mul_one] at k
    have := paths_cost C nd; omega
  obtain ⟨r,a,z⟩ := live
  obtain ⟨p,v,D,d,q,m⟩ := road_open h e b ok r a z
  obtain ⟨l,k⟩ := side_bound i h
  obtain ⟨l',k'⟩ := side_bound i d
  apply Nat.lt_of_not_ge; intro ge
  have f : outgoing i x = 1 := by unfold outgoing at q ⊢; split at q <;> rename_i hx <;> simp [hx] <;> omega
  have t : chart i x=4 := by unfold outgoing at f; split at f <;> omega
  have t1 := k (by omega) _ p
  have t2 := k' (by omega) _ p
  have u := m (parent i r.1)
  simp [single,Ne.symm (v t)] at u
  omega

theorem roads_map (xs : List Road) (t : Road → Pt) (f : Board Pt) :
    total (xs.map t) f = total xs (fun a => f (t a)) := by
  induction xs <;> simp_all

theorem two_exits (h : Losing C) (e : eligible i x) (b : 2 ≤ C x)
    (ok : check i x rs=true) (s : holesAll C + 1 < rs.length) (off : chart i x ≠ 4) :
    sideScore i C ≤ 4 := by
  have price := one_exit h e b ok (by omega)
  apply Nat.le_of_not_gt; intro high
  let target := fun r : Road => parent i r.1
  have g : ∀ r ∈ rs, total (visits r) (voids C)=0 →
      ∃ D, Losing D ∧ sideScore i D=6 ∧ ∀ y, view i D y=view i C y + single (target r) 1 y := by
    intro r a z
    obtain ⟨_,_,D,d,q,m⟩ := road_open h e b ok r a z
    rw [show outgoing i x=0 by simp [outgoing,off]] at q m
    exact ⟨D,d,by omega,fun y => by have := m y; simpa [single,target] using this⟩
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have u := paths_cost C (List.nodup_cons.mp nd.1).2
  have live : ∃ r ∈ rs, total (visits r) (voids C)=0 := by
    apply Classical.byContradiction; intro no
    have k := total_le_total (xs:=rs) (f:=fun _ => 1) (g:=fun r => total (visits r) (voids C))
      (by intro r a; have l : total (visits r) (voids C) ≠ 0 := fun z => no ⟨r,a,z⟩; omega)
    rw [total_const,Nat.mul_one] at k; omega
  obtain ⟨r,a,z⟩ := live
  obtain ⟨D,d,p,m⟩ := g r a z
  have on := (road_open h e b ok r a z).1
  have t := (side_bound i d).2 p _ on
  rw [m] at t
  change (view i C (target r)+single (target r) 1 (target r))%2=1 at t
  simp [single] at t
  have k := total_le_total (xs:=rs) (f:=fun _ => 1)
    (g:=fun q => total (visits q) (voids C)+single (target r) 1 (target q)) (by
      intro q j
      by_cases eq : target q=target r
      · simp [single,eq]
      by_cases v : total (visits q) (voids C)=0
      · obtain ⟨E,f,k,w⟩ := g q j v
        have a := (side_bound i f).2 k _ on
        change view i E (target r)%2=1 at a
        rw [w] at a; simp [single,Ne.symm eq] at a
        omega
      omega)
  have one : total rs (fun q => single (target r) 1 (target q))=1 := by
    rw [← roads_map rs target (single (target r) 1)]
    unfold single
    exact total_ite_eq nd.2.1 (List.mem_map.mpr ⟨r,a,rfl⟩) _
  rw [total_const,Nat.mul_one,total_add,one] at k; omega
end Prepub.K94.Packing
