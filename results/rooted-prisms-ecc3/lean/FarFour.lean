import FarPaths
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Far
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {c : Connected G}
  {x y z g u : V}

theorem remove {l : List V} (nd : l.Nodup) (m : x ∈ l) (f : Board V) :
    total l f=f x + total (l.erase x) f := by
  apply total_nodup_perm_eq l (x::l.erase x) nd
  · exact List.nodup_cons.mpr
      ⟨fun q => ((List.Nodup.mem_erase_iff nd).mp q).1 rfl,nd.erase _⟩
  intro v
  rw [List.mem_cons,List.Nodup.mem_erase_iff nd]
  by_cases t : v=x <;> simp [t,m]

theorem except_total {l : List V} (nd : l.Nodup) (m : x ∈ l)
    (f : Board V) (k : Nat) (h : ∀ v ∈ l, v ≠ x → f v ≤ k) :
    total l f + k ≤ f x + l.length*k := by
  rw [remove nd m]
  have t : total (l.erase x) f ≤ (l.erase x).length*k := by
    rw [← total_const]; apply total_le_total
    intro v b; have q := (List.Nodup.mem_erase_iff nd).mp b
    exact h _ q.2 q.1
  rw [List.length_erase_of_mem m,Nat.sub_mul,Nat.one_mul] at t
  have := Nat.le_mul_of_pos_left k (List.length_pos_of_mem m)
  omega

omit [DecidableEq V] in
theorem next_far (a : Away G r x) (e : G.adj x y) (n : ¬Exit G r x) : Away G r y :=
  ⟨fun q => a.2 (q ▸ e),fun q => n ⟨_,e,q⟩⟩

theorem empty_bound (a : Away G r x) (B : Board V) (b : B x=0) :
    S G r B+1 ≤ (far G r).length := by
  have t := except_total (nodup G r) ((mem x).2 a) (occ B) 1
    (fun v _ _ => by unfold occ; split <;> omega)
  unfold S; simpa [occ,b] using t

theorem all_four (h : (far G r).length ≤ 4) (s : S G r B=4)
    (a : Away G r x) : 1 ≤ B x := by
  by_cases k : B x=0
  · have := empty_bound a B k; omega
  omega

theorem full (h : (far G r).length ≤ 4) (s : S G r B=3) (a : Away G r z)
    (b : B z=0) (i : Away G r x) (n : x ≠ z) : 1 ≤ B x := by
  by_cases k : B x=0
  · have m := (mem _).2 a
    have l := (List.Nodup.mem_erase_iff (nodup G r)).mpr ⟨n,(mem _).2 i⟩
    have t := except_total ((nodup G r).erase z) l (occ B) 1
      (fun v _ _ => by unfold occ; split <;> omega)
    unfold S at s; rw [remove (nodup G r) m] at s
    rw [List.length_erase_of_mem m] at t
    simp only [occ,k,b,↓reduceIte,Nat.mul_one] at s t
    omega
  omega

/-- A vertex on the only possible route to a filled gate must be empty. -/
theorem no_far_fast (d : Minimal G c r B) {x y : V}
    (p : 2 ≤ B x) (tight : P G B+S G r B=9) (m : 5 ≤ P G B)
    (ay : Away G r y) (by' : 1 ≤ B y) : ¬Fast G r B y := by
  classical
  intro fy
  have ax := deep d p
  have n : y ≠ x := by
    rintro rfl; obtain ⟨g,e,h,_⟩ := fy; exact ax.2 ⟨_,e,h⟩
  have xy : ¬G.adj x y := fun e => cap2 d p e fy
  have step : ∀ u, G.adj x u → ¬G.adj u y := by
    intro u e q
    have := cap4 d p e q fy m; omega
  let A := addBoard (addBoard (gates G r B) (single x 7)) (single y 1)
  have z : A r=0 := by
    simp [A,gates,G.irrefl,addBoard,single,Ne.symm ax.1.1,Ne.symm ay.1]
  have f : ¬Solves G A r := by
    apply blocked z
    intro g e
    let k := if B g=1 then 8 else 4
    let w (v : V) := if v=x then lin 1 else if G.adj x v then lin 2 else
      if v=y then round 4 else lin 4
    apply guard_stack A ax.1 e k w
    · intro u v _ _ l
      by_cases i : u=x
      · subst u; simp [w,l,rate,lin]; split <;> decide
      by_cases j : G.adj x u
      · have t : v≠y := fun q => step u j (q ▸ l)
        simp [w,i,j,t,rate,lin]; split <;> (try split) <;> decide
      have lo : (w u).w=4 := by simp [w,i,j]; split <;> rfl
      rw [lo]; unfold w; split <;> (try split) <;> (try split) <;> decide
    · intro v _ u
      have vx : v ≠ x := fun eq => ax.2 ⟨_,eq ▸ u,e⟩
      by_cases h : G.adj x v
      · have b : B g≠1 := fun l => cap2 d p h ⟨_,u,e,l⟩
        simp [w,vx,k,h,b,lin]
      simp [w,k,vx,h]; split <;> split <;> decide
    · intro v av vx
      by_cases vy : v=y
      · subst v; simp [w,A,addBoard,single,n,gates,ay.2,xy,energy,round]
      simp [A,addBoard,single,vy,vx,gates,av.2,energy]
    have i : x≠g := fun h => ax.1.2 (h ▸ e)
    have j : y≠g := fun h => ay.2 (h ▸ e)
    have := gate d e
    simp [A,addBoard,single,gates,e,w,Ne.symm i,Ne.symm j,Ne.symm n,ax.1.2,energy,lin]
    by_cases b : B g=1
    · simp [k,b]
    simp [k,show B g=0 by omega]
  have v := piRooted_gt_of_fail G c r 1 f
  unfold A at v; rw [mass_add,mass_add,mass_single,mass_single] at v
  have := budget d; have := score d; omega

theorem four_list {l : List V} (_nd : l.Nodup) (h : l.length ≤ 4)
    (ax : x ∈ l) (ay : y ∈ l) (az : z ∈ l) (at' : u ∈ l)
    (xy : x ≠ y) (xz : x ≠ z) (xu : x ≠ u) (yz : y ≠ z) (yu : y ≠ u) (zu : z ≠ u) :
    ∀ v, v ∈ l ↔ v=x ∨ v=y ∨ v=z ∨ v=u := by
  intro v; constructor
  · intro m; apply Classical.byContradiction; intro no
    have n : [v,x,y,z,u].Nodup := by
      simp [xy,xz,xu,yz,yu,zu]; simp at no; exact no
    have t : [v,x,y,z,u].length ≤ l.length := by
      apply nodup_sub_length_le n; intro i b; simp at b
      rcases b with rfl|rfl|rfl|rfl|rfl <;> assumption
    simp at t; omega
  rintro (rfl|rfl|rfl|rfl) <;> assumption

theorem fourth (len : (far G r).length=4) (_a : Away G r x) (_b : Away G r y)
    (_q : Away G r z) (_xy : x ≠ y) (_xz : x ≠ z) (_yz : y ≠ z) :
    ∃ u, Away G r u ∧ x ≠ u ∧ y ≠ u ∧ z ≠ u := by
  apply Classical.byContradiction; intro no
  have n : (far G r).length ≤ [x,y,z].length := by
    apply nodup_sub_length_le (nodup G r)
    intro v i; simp
    by_cases j : v=x
    · exact .inl j
    by_cases k : v=y
    · exact .inr (.inl k)
    by_cases e : v=z
    · exact .inr (.inr e)
    exact False.elim (no ⟨v,(mem _).1 i,Ne.symm j,Ne.symm k,Ne.symm e⟩)
  simp at n; omega
end Prepub.Far
