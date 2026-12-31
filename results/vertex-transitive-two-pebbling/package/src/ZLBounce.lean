import ZLBalance
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
open Prepub.TwoFar (mark count positive count_sel mem_sel selected two_sel)
namespace Prepub.Zero
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v g : V} {Q : V → Board V} {T U : V → Prop}

def touches (G : Graph V) (Q : V → Board V) (u y : V) :=
  ∃ x, 0<Q u x ∧ G.adj x y ∧ y≠u

theorem Quiet.bounce (h : Quiet L B) (p : 10≤P G B) (a : Assignment L B Q)
    (j : pureGroup G B Q u) (i : 0<Q u x) (e : G.adj x y) (T : Board V)
    (m : mass G T=2) (link : ∀ z, 0<T z → G.adj z y)
    (ok : ∀ z, 2*(T z+Q u z)≤B z) : False := by
  have l := collect (G:=G) (u:=u) (Q u) (fun z t => (a.legal _ _ t).2.2)
  have q := collect (G:=G) (u:=y) T link
  have b : mass G (Q u)=3 := j.1
  rw [b] at l; rw [m] at q
  have k := a.legal u x i
  have t := meet l (via (send q (G.symm e) (k:=1) (by decide)) k.2.2 1 1 (by decide))
  apply h.ban _ (by rw [mass_add,mass_add,double_m,double_m,mass_single,b,m]; omega) (four k.1 t)
  intro z; have := ok z
  by_cases s : z=x
  · subst z; have := j.2 x i; simp [addBoard,single,twice]; omega
  simp [addBoard,single,twice,s]; omega

theorem Quiet.three_groups (h : Quiet L B) (p : 10≤P G B) (a : Assignment L B Q)
    (y : V) : count G (fun u => pureGroup G B Q u ∧ touches G Q u y)≤2 := by
  apply Nat.le_of_not_gt; intro n
  obtain ⟨u,v,w,uv,uw,vw,⟨i,x,s,e,_⟩,⟨j,z,t,f,_⟩,k,g,b,d,_⟩ := three G n
  have zg : z≠g := fun c => by subst g; exact vw (h.exclusive a j.1 t b)
  apply h.bounce p a i s e (addBoard (single z 1) (single g 1))
    (by rw [mass_add,mass_single,mass_single])
  · intro l m
    by_cases r : l=z
    · exact r ▸ f
    by_cases o : l=g
    · exact o ▸ d
    simp [addBoard,single,r,o] at m
  intro l
  by_cases r : l=z
  · subst l; have := a.two uv z; simp [addBoard,single,zg]; omega
  by_cases o : l=g
  · subst l; have := a.two uw g; simp [addBoard,single,r]; omega
  simpa [addBoard,single,r,o] using a.one u l

theorem Quiet.alternate (h : Quiet L B) (a : Best L B Q) (j : pureGroup G B Q u)
    (s : touches G Q u y) : spare L B Q y ∨ (load G Q y=2 ∧ P G B≤9) := by
  obtain ⟨x,i,e,n⟩ := s
  have d := (a.legal u x i).2.1
  have dy := h.lip _ _ e
  have l := L.bound y
  have b : B y=0 := by
    have := h.still _ _ (by have := a.toAssignment.one u x; omega) e
    have := j.2 x i
    have m : B y<2 := Nat.lt_of_not_ge (fun t => by have := h.still y x t (G.symm e); omega)
    omega
  by_cases z : L.d y=3
  · exact Or.inl ⟨b,Or.inr z⟩
  have q : L.d y=2 := by omega
  by_cases c : load G Q y=0
  · exact Or.inl ⟨b,Or.inl ⟨q,c⟩⟩
  have t := a.shift j.1 i e q b
  have m := h.limit (h.six a.toAssignment) a.toAssignment q
  have v : load G Q y≠3 := by
    intro k
    have := h.full (h.six a.toAssignment) a.toAssignment k d e
    have := a.toAssignment.two n x; omega
  have k : load G Q y=2 := by omega
  right; refine ⟨k,?_⟩
  apply Nat.le_of_not_gt; intro p
  exact h.bounce p a.toAssignment j i e (Q y) k
    (fun _ j => (a.legal _ _ j).2.2) (a.toAssignment.two n)

theorem Quiet.two_alternates (h : Quiet L B) (a : Assignment L B Q)
    (j : pureGroup G B Q u) : ∃ y z, y≠z ∧ touches G Q u y ∧ touches G Q u z := by
  obtain ⟨x,i⟩ := pos (G:=G) (A:=Q u) (show 0<load G Q u by rw [j.1]; decide)
  have l := h.neighbors (a.legal u x i).2.1 (by have := a.one u x; omega)
  obtain ⟨b,c,d,bc,bd,cd,s,t,w⟩ := three G l.1
  by_cases k : b=u
  · subst b; exact ⟨c,d,cd,⟨x,i,t,Ne.symm bc⟩,x,i,w,Ne.symm bd⟩
  by_cases m : c=u
  · subst c; exact ⟨b,d,bd,⟨x,i,s,k⟩,x,i,w,Ne.symm cd⟩
  exact ⟨b,c,bc,⟨x,i,s,k⟩,x,i,t,m⟩
end Prepub.Zero
