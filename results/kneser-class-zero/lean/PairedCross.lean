import PairedQuota
open GraphPebbling.Core Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 1900000
variable {V : Type} [DecidableEq V] {G : Graph V} {r g h x y : V} {C D : Board V}
variable (L : Rooms G r)

theorem extreme (bad : Miss G C r) (a : G.adj r g) (t : quota L g < score L C g) :
    score L C g = quota L g+1 ∧ stock L C g=quota L g+1 ∧ C g=0 ∧
      ∀ v, L.site g v → C v%2=1 := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases act : ∃ x, sends L g x ∧ 2 ≤ C x
    · obtain ⟨x,e,k⟩ := act
      have one (z) (p : G.adj x z) (q : inside L g z) :
          ∃ D : Board V, D z=C z+1 ∧ (∀ w, w ≠ x → w ≠ z → D w=C w) ∧
            D g=0 ∧ ∀ v, L.site g v → D v%2=1 := by
        obtain ⟨D,d,b,s,u,w⟩ := serve L bad e k p q
        have m := ih _ (show mass G D < n by omega) d (by omega) rfl
        exact ⟨D,u,w,m.2.2⟩
      rcases e.2.2 with p|⟨u,v,j,l,m,b,c⟩
      · obtain ⟨_,q,_,w,_⟩ := one g p (.inl ⟨a,rfl⟩);omega
      obtain ⟨D,u1,_,_,o⟩ := one u b (.inr l)
      obtain ⟨E,_,v1,_,p⟩ := one v c (.inr m)
      have := v1 u (by rintro rfl;exact G.irrefl _ b) j
      have := o u l; have := p u l;omega
    have s := dry_score L (C:=C) (g:=g) (fun x e => Nat.le_of_not_gt (fun p => act ⟨x,e,p⟩))
    obtain ⟨k,l⟩ := normal L bad a
    obtain ⟨z,v,_⟩ := l (by omega)
    exact ⟨by omega,by omega,z,v⟩

def Linked (g h : V) :=
  g ≠ h ∧ (∀ x, L.site g x → ∃ y, L.site h y ∧ G.adj x y) ∧
    ∀ y, L.site h y → ∃ x, L.site g x ∧ G.adj y x

omit [DecidableEq V] in
theorem linked_symm (l : Linked L g h) : Linked L h g := ⟨Ne.symm l.1,l.2.2,l.2.1⟩

theorem enter_full (bad : Miss G C r) (a : G.adj r g) (f : stock L C g = quota L g+1)
    (b : L.site g x) (p : ¬inside L g y) (e : G.adj y x) (k : 2 ≤ C y) : False := by
  obtain ⟨D,d,_,j,m⟩ := move bad e k
  have eq : (fun z => if inside L g z then D z else 0) =
      addBoard (fun z => if inside L g z then C z else 0) (single x 1) := by
    funext z
    by_cases q : z=x
    · subst z;simp [addBoard,single,j,show inside L g x from .inr b]
    by_cases l : z=y
    · subst z;simp [addBoard,single,q,p]
    simp [addBoard,single,q,m z l q]
  have := (normal L d a).1
  unfold stock at *
  rw [eq,mass_add,mass_single] at this;omega

theorem opposite (bad : Miss G C r) (a : G.adj r g) (b : G.adj r h) (l : Linked L g h)
    (f : stock L C g=quota L g+1) : score L C h < quota L h := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases act : ∃ x, sends L h x ∧ 2 ≤ C x
    · obtain ⟨x,e,k⟩ := act
      have choice : ∃ y, G.adj x y ∧ inside L h y := by
        rcases e.2.2 with p | ⟨u,v,_,s,_,t,_⟩
        · exact ⟨h,p,.inl ⟨b,rfl⟩⟩
        exact ⟨u,t,.inr s⟩
      obtain ⟨y,t,u⟩ := choice
      obtain ⟨D,d,m,q,_,o⟩ := serve L bad e k t u
      have w := (constant_stock L e u l.1 o).trans f
      have := ih _ (show mass G D < n by omega) d w rfl;omega
    rw [dry_score L (C:=C) (g:=h) (fun x j => Nat.le_of_not_gt (fun p => act ⟨x,j,p⟩))]
    have low (y) (s : L.site h y) : C y ≤ 1 := by
      obtain ⟨x,u,v⟩ := l.2.2 y s
      exact Nat.le_of_not_gt (enter_full L bad a f u (fun n => l.1 (only L n (.inr s))) v)
    have le : leBoard (fun z => if inside L h z then C z else 0)
        (fun z => if inside L h z then 1 else 0) := by
      intro z; dsimp only; split
      · rename_i s
        rcases s with ⟨_,rfl⟩|s
        · exact Nat.le_of_not_gt (fun q => (far bad q).2 (G.symm b))
        exact low _ s
      exact Nat.le_refl _
    apply Nat.lt_of_not_ge;intro ge
    have eq := total_tight (G:=G) le ge
    have singles (z : V) (u : inside L h z) : C z=1 := by simpa [u] using eq z
    obtain ⟨_,_,x,s,k⟩ := (normal L bad a).2 f
    obtain ⟨y,t,u⟩ := l.2.1 x s
    obtain ⟨D,d,_,j,m⟩ := move bad u (by omega)
    have c := singles y (.inr t)
    have z := root_block d (y:=y) (by omega) (show Common G r y h from ⟨b,(L.valid t).2.1⟩)
    have hx : h ≠ x := by rintro rfl;exact (L.valid s).2.2.2 b
    have hy : h ≠ y := by rintro rfl;exact G.irrefl _ (L.valid t).2.1
    have := m h hx hy;have := singles h (.inl ⟨b,rfl⟩);omega

theorem cross_bound (bad : Miss G C r) (a : G.adj r g) (b : G.adj r h) (l : Linked L g h) :
    score L C g + score L C h ≤ quota L g + quota L h := by
  by_cases f : quota L g < score L C g
  · obtain ⟨p,q,_⟩ := extreme L bad a f;have := opposite L bad a b l q;omega
  by_cases t : quota L h < score L C h
  · obtain ⟨p,q,_⟩ := extreme L bad b t;have := opposite L bad b a (linked_symm L l) q;omega
  omega
end Prepub.Paired
