import GateJoin
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {w C : Board Pt}
structure Frame (w : Board Pt) (lo hi : List Block) : Prop where
  off : ∀ t ∈ lo, healthy w 1 t
  on : ∀ t ∈ hi, healthy w 2 t
  nodup : (lo.flatMap sites ++ hi.flatMap sites).Nodup
  ld : (lo.flatMap ends).Nodup
  hd : (hi.flatMap ends).Nodup
  perm : ∀ x, net x=7 ↔ x ∈ lo.flatMap sites ++ hi.flatMap sites

def score (C : Board Pt) (lo hi : List Block) := 2*rankOf C lo + 4*rankOf C hi
variable {lo hi : List Block}

theorem assemble (p : Frame w lo hi) (C : Board Pt) :
    ∃ es, ready w es=true ∧ (es.map Prod.fst).Nodup ∧
      score C lo hi = 2*total (es.map Prod.fst) (value w C) := by
  obtain ⟨s,t,k⟩ := List.nodup_append.mp p.nodup
  obtain ⟨a,q,n,l,u⟩ := pack_all C _ p.off s p.ld
  obtain ⟨b,r,m,z,v⟩ := pack_all C _ p.on t p.hd
  have sep := merge_ready q r (by
    intro e x f y
    have := (u e x).2.1
    have := (v f y).2.1
    have info : ∀ es, ready w es=true → ∀ e ∈ es, clean w e := by
      intro es; induction es with
      | nil => simp
      | cons e es ih =>
        simp only [ready,Bool.and_eq_true,decide_eq_true_eq]
        rintro ⟨⟨h,_⟩,g⟩ i j
        exact (List.mem_cons.mp j).elim (fun t => t.symm ▸ h) (ih g i)
    obtain ⟨_,_,_,_,_,i,_⟩ := info a q e x
    obtain ⟨_,_,_,_,_,j,h⟩ := info b r f y
    exact ⟨by omega,by intro eq;rw [eq] at i;omega,by intro eq;rw [eq] at i;omega⟩)
  refine ⟨a++b,sep,?_,?_⟩
  · rw [List.map_append,List.nodup_append]
    refine ⟨n,m,?_⟩
    intro x e y f
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp e
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp f
    exact k _ (u i t).2.2.1 _ (v j b).2.2.1
  rw [List.map_append,total_append,raw_map,raw_map]
  have a1 : total a (fun i => value w C i.1) = a.length*1 := by
    rw [← total_const]; apply total_congr; intro i j; simp [value,(u i j).1,(u i j).2.1]
  have b2 : total b (fun i => value w C i.1) = b.length*2 := by
    rw [← total_const]; apply total_congr; intro i j; simp [value,(v i j).1,(v i j).2.1]
  rw [a1,b2,l,z]; unfold score; omega

theorem reserve (p : Frame w lo hi) (B : Board Pt) {x : Pt} {loss : Nat}
    (diff : ∀ y, value w C y ≤ value w B y + single x loss y) :
    ∃ fs, Valid w B fs ∧ (∀ f ∈ fs, w f.left ≤ 4) ∧ score C lo hi ≤ gain w fs + 2*loss := by
  obtain ⟨es,q,n,s⟩ := assemble p C
  obtain ⟨o,l,v⟩ := selected _ q B
  refine ⟨_,⟨o,paid _ n B⟩,l,?_⟩
  have u := total_le_total (xs:=es.map Prod.fst) (fun y _ => diff y)
  rw [total_add] at u
  have a := submass (single x loss) n
  rw [mass_single] at a; omega

theorem rank_bound (p : Frame w lo hi) (s : Certified w) (h : Losing C) :
    tally w C + score C lo hi ≤ 196 := by
  obtain ⟨es,q,n,j⟩ := assemble p C
  obtain ⟨o,l,v⟩ := selected _ q C
  have := gate_loss s h (fs:=pick C es) ⟨o,paid _ n C⟩
  omega

theorem extra_rank (p : Frame w lo hi) (s : Certified w) (h : Losing C)
    {x : Pt} {loss : Nat} {g : Fork Pt} (use : Usable graph w g) (top : w g.left=8)
    (afford : leBoard g.reserve C)
    (diff : ∀ y, value w C y ≤ value w (fun u => C u - g.reserve u) y + single x loss y) :
    tally w C + score C lo hi + 8 ≤ 196 + 2*loss := by
  obtain ⟨fs,⟨o,paid⟩,lim,e⟩ := reserve p _ diff
  have f : Valid w C (fs++[g]) := by
    refine ⟨last o lim g use top,?_⟩
    intro y
    have l := paid y; have := afford y
    unfold funds at *
    rw [total_append,total_cons,total_nil]; dsimp only at l; omega
  have v := gate_loss s h f
  unfold gain at v e
  rw [total_append,total_cons,total_nil,top] at v; omega

theorem rank_upgrade (p : Frame w lo hi) (s : Certified w) (h : Losing C)
    {x u v : Pt} {d loss : Nat} (nd : u ≠ v) (a : w u=8) (b : w v=8)
    (pa : WalkLen graph x u d) (pb : WalkLen graph x v d)
    (pos : 0<d) (rate : w x * 2^d=8) (size : 2^d ≤ C x)
    (fee : C x < 2^d+2 → w x ≤ loss) :
    tally w C + score C lo hi + 8 ≤ 196 + 2*loss := by
  let g : Fork Pt := ⟨u,v,single x (2^d)⟩
  have good : Usable graph w g := fork_walk nd (by omega) (by omega) (by omega) pos pa pb
  apply extra_rank p s h (x:=x) good a
  · intro y; simp [g,single]; split <;> subst_vars <;> omega
  intro y
  by_cases t : y=x
  · subst y
    simp only [value,g,single,↓reduceIte]
    split <;> split <;> omega
  simp [g,single,t,value]
end Prepub.K94.Packing
