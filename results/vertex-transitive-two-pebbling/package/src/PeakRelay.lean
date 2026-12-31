import PeakGate
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenPeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross TenBridge
variable {m a k n : Nat} {A C : V → Prop}

variable {b i j l t s : V}

theorem separate {R : Board V} (bx : 3 ≤ R x) (bz : 3 ≤ R z) (xz : x≠z)
    (xu : G.adj x u) (zu : G.adj z u) (ul : G.adj u l) (one : R u=1)
    (no : ∀ W, leBoard W R → mass G W ≤ 6 → Delivers G W l 2 → False)
    (xt : N G t x) (lt : N G t l) (bt : 1 ≤ R t) : t=u := by
  have ux := Ne.symm (diff xu)
  have uz := Ne.symm (diff zu)
  have direct : ¬ G.adj x l := by
    intro e
    apply no (addBoard (single x 2) (TenCross.toll z u)) _ _
      (delivers_plus (i:=1) (j:=1) (move_one (k:=1) e (lone x 2)) (relay zu ul))
    · intro v
      by_cases vx : v=x
      · subst v; simp [TenCross.toll,addBoard,single,xz,diff xu]; omega
      by_cases vz : v=z
      · subst v; simp [TenCross.toll,addBoard,single,vx,diff zu]; omega
      by_cases vu : v=u
      · subst v; simp [TenCross.toll,addBoard,single,vx,vz,one]
      simp [TenCross.toll,addBoard,single,vx,vz,vu]
    rw [TenCross.toll,mass_add,mass_add,mass_single,mass_single,mass_single]; decide
  have neq : x≠l := by
    intro eq
    apply no (single x 2) _ (by rw [mass_single]; decide) (eq ▸ lone x 2)
    intro v; by_cases e : v=x <;> simp [single,e] <;> omega
  have tx := xt.resolve_left (fun e => by subst t; exact direct (lt.resolve_left neq.symm))
  have tl := lt.resolve_left (fun e => by subst t; exact direct (G.symm tx))
  apply Classical.byContradiction; intro tu
  apply no (addBoard (TenCross.toll x t) (TenCross.toll z u)) _ _
    (delivers_plus (i:=1) (j:=1) (relay (G.symm tx) tl) (relay zu ul))
  · intro v
    by_cases vx : v=x
    · subst v; simp [TenCross.toll,addBoard,single,Ne.symm (diff tx),xz,diff xu]; omega
    by_cases vz : v=z
    · subst v; simp [TenCross.toll,addBoard,single,vx,diff zu]; split <;> omega
    by_cases vu : v=u
    · subst v; simp [TenCross.toll,addBoard,single,vx,vz,Ne.symm tu,one]
    by_cases vt : v=t
    · subst v
      simp [TenCross.toll,addBoard,single,vx,vz,vu,bt]
    simp [TenCross.toll,addBoard,single,vx,vz,vu,vt]
  unfold TenCross.toll; rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single]; decide

structure Pin (G : Graph V) (l x z u : V) : Prop where
  xl : G.adj u l
  xx : G.adj u x
  xz : G.adj u z
  left : ∀ t, N G t x → N G t l → t=u
  right : ∀ t, N G t z → N G t l → t=u

theorem common (h : High G r B) (p : Packed G B) (full : Full G r B)
    (diam : ∀ v, Within G v) (a : Hot F B y)
    (d : Donor F B y i x) (e : Donor F B y j z) (ij : i ≠ j) :
    ∃ l u, Lost F B y l ∧ Pin G l x z u ∧ Lost F B i x := by
  obtain ⟨l,k,q⟩ := spend h p full diam a d
  obtain ⟨l',k',q'⟩ := spend h p full diam a e
  have eq := lost_one h.exp p a k k'
  subst l'
  have xz : x≠z := fun f => ij (d.feed.2.symm.trans (by rw [f]; exact e.feed.2))
  have no : ∀ W, leBoard W (rem F B y) → mass G W ≤ 6 → Delivers G W l 2 → False :=
    fun _ l m t => drain h p a l m (move_one (k:=1) k.1.edge t)
  have zero : rem F B y l=0 := by rw [spent a.1 k.1,k.2.2]
  rcases joint_or xz (d.free a) (e.free a) zero q q' with ⟨W,l,m,v⟩|⟨u,xu,zu,ul,one⟩
  · exact (no W l m v).elim
  have clean {v t : V} (g : Donor F B y i v) (vt : G.adj v t) :
      rem F B y t = B t := by
    have b := g.free a
    have ny : t ≠ y := fun f => first (AtGate.wall h.exp p a) (by decide) (by omega : 2 ≤ rem F B y v) (f ▸ vt)
    have nf : ¬ Feed F y t := fun f => AtGate.separated h.exp p g a (.inr ⟨t,vt,f.edge,p v g.large t vt⟩)
    exact off ny nf
  have bu : B u = 1 := (clean d xu).symm.trans one
  have four : Lost F B i x := by
    refine ⟨d.feed,by have := d.large; omega,?_⟩
    apply Classical.byContradiction; intro low
    have := d.large
    exact AtGate.apart h.exp p d.hot d.feed e.feed (Ne.symm ij) e.large (by omega) zu (G.symm xu) bu
  refine ⟨l,u,k,⟨ul,G.symm xu,G.symm zu,?_,?_⟩,four⟩
  · intro t tx tl
    apply separate (d.free a) (e.free a) xz xu zu ul one no tx tl
    rcases tx with eq | edge
    · subst t; have := d.free a; omega
    rw [clean d (G.symm edge)]
    exact p x d.large t (G.symm edge)
  intro t tz tl
  apply separate (e.free a) (d.free a) (Ne.symm xz) zu xu ul one no tz tl
  rcases tz with eq | edge
  · subst t; have := e.free a; omega
  have b := e.free a
  have ny : t ≠ y := fun f => first (AtGate.wall h.exp p a) (by decide) (by omega : 2 ≤ rem F B y z) (f ▸ G.symm edge)
  have nf : ¬ Feed F y t := fun f => AtGate.separated h.exp p e a (.inr ⟨t,G.symm edge,f.edge,p z e.large t (G.symm edge)⟩)
  rw [off ny nf]
  exact p z e.large t (G.symm edge)

end TenPeak
#print axioms TenPeak.common
