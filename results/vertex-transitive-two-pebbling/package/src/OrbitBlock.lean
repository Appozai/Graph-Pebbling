import CrossLimit
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

set_option maxHeartbeats 2500000

theorem shift (tr : TransitiveAt G r) (x y : V) : ∃ e : GraphIso G G, e.toFun x = y := by
  obtain ⟨g,l⟩ := tr x
  obtain ⟨f,h⟩ := tr y
  let e : GraphIso G G := {
    toFun := fun p => f.invFun (g.toFun p)
    invFun := fun p => g.invFun (f.toFun p)
    left_inv := fun p => by rw [f.right_inv,g.left_inv]
    right_inv := fun p => by rw [g.right_inv,f.left_inv]
    map_adj := fun j => f.inv_adj (g.map_adj j)
    inv_adj := fun j => g.inv_adj (f.map_adj j) }
  exact ⟨e,by change f.invFun (g.toFun x) = y; rw [l,← h,f.left_inv]⟩

theorem Same.map (s : Same G m a x y) (e : GraphIso G G) :
    Same G m a (e.toFun x) (e.toFun y) := fun _ _ t => s _ _ (transport t e)
theorem same_iff (e : GraphIso G G) :
    Same G m a (e.toFun x) (e.toFun y) ↔ Same G m a x y := by
  refine ⟨fun h => ?_,fun h => h.map e⟩
  have u : Same G m a (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) := h.map e.symm
  rwa [e.left_inv,e.left_inv] at u
theorem Same.replace (h : Same G m a x y) : Same G m a x = Same G m a y :=
  funext fun _ => propext ⟨h.flip.then',h.then'⟩
theorem Link.map (l : Link G m a x y) (e : GraphIso G G) :
    Link G m a (e.toFun x) (e.toFun y) := by
  obtain ⟨u,v,f,g,h⟩ := l
  exact ⟨_,_,f.map e,g.map e,h.imp (congrArg _) e.map_adj⟩
theorem Link.left (l : Link G m a x y) (s : Same G m a x u) : Link G m a u y :=
  (l.flip.last s).flip

theorem Cells.divides (f : Cells G m a k) (T : V → Prop)
    (closed : ∀ u v, T u → Same G m a u v → T v) : a ∣ sites G T := by
  classical
  induction hn : sites G T using Nat.strongRecOn generalizing T with
  | ind n ih =>
    by_cases h : n=0
    · rw [h]; exact Nat.dvd_zero _
    obtain ⟨x,t⟩ := sites_some (G:=G) (p:=T) (by omega)
    let U := fun v => T v ∧ ¬ Same G m a x v
    have eq : a + sites G U = n := by
      rw [← f.group x,sites_apart (fun _ i j => j.2 i),← hn]
      congr 1
      funext v; apply propext
      refine ⟨fun j => j.elim (closed x v t) And.left,fun j => ?_⟩
      by_cases l : Same G m a x v
      · exact .inl l
      exact .inr ⟨j,l⟩
    have := f.pos
    have d : a ∣ sites G U := ih _ (by show sites G U < n; omega) U
      (fun v w h s => ⟨closed v w h.1 s,fun z => h.2 (z.then' s.flip)⟩) rfl
    rw [← eq]; exact (Nat.dvd_add_iff_right (Nat.dvd_refl _)).mp d

theorem separator_divides (c : Connected G) (tr : TransitiveAt G r)
    (f : Best G m a) (s : Atom G m a A C) : a ∣ G.order-m := by
  have eq : G.order - m = sites G (gap A C) := by have := size_gap s.toSep; have := s.sum; omega
  rw [eq]
  apply (cells c tr f s).divides
  intro u v hu j
  obtain ⟨X,Y,t,tu⟩ := through tr s u
  exact TenAtoms.block f t s tu hu v ((j X Y t).mp tu)

def Side (G : Graph V) (m a : Nat) (x y : V) := Link G m a x y ∧ ¬ Same G m a x y
theorem Side.map (b : Side G m a x y) (e : GraphIso G G) :
    Side G m a (e.toFun x) (e.toFun y) :=
  ⟨b.1.map e,fun t => b.2 ((same_iff e).mp t)⟩
theorem Side.left (b : Side G m a x y) (h : Same G m a x z) : Side G m a z y :=
  ⟨b.1.left h,fun j => b.2 (h.then' j)⟩

theorem Cells.two (f : Cells G m a k) (few : k < 3*a)
    (i : Side G m a x y) (j : Side G m a x z) (d : ¬ Same G m a y z)
    (l : Side G m a x w) : Same G m a y w ∨ Same G m a z w := by
  by_cases one : Same G m a y w
  · exact .inl one
  right
  apply Classical.byContradiction
  intro two
  have eq : sites G (fun v => Same G m a x v ∨ Same G m a y v ∨ Same G m a z v ∨ Same G m a w v)
      = a + (a + (a + a)) := by
    rw [← sites_apart,← sites_apart,← sites_apart,f.group,f.group,f.group,f.group]
    · exact fun _ s t => two (s.then' t.flip)
    · rintro _ s (t|t)
      · exact d (s.then' t.flip)
      exact one (s.then' t.flip)
    rintro _ s (t|t|t)
    · exact i.2 (s.then' t.flip)
    · exact j.2 (s.then' t.flip)
    exact l.2 (s.then' t.flip)
  have ub : a + (a + (a + a)) ≤ sites G (Link G m a x) := by
    rw [← eq]
    apply sites_mono
    rintro v (h|h|h|h)
    · exact h.link
    · exact i.1.last h
    · exact j.1.last h
    exact l.1.last h
  have := f.cloud x
  omega
end TenCross
#print axioms TenCross.separator_divides
#print axioms TenCross.Cells.two
