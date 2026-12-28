import PairBlock
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

def ReachTwo (G : Graph V) (y : V) : Prop :=
  ∀ x, ¬ Near G x y → ∃ u, G.adj x u ∧ G.adj u y

omit [DecidableEq V] in
theorem Three.two (q : Three G y) : ReachTwo G y := by
  intro x n
  have t : Together G y x x := by
    rcases q x x x n n n with a|a|a <;> exact a
  obtain ⟨u,j,k,_⟩ := t
  exact ⟨u,k,G.symm j⟩

def stock (B S : Board V) (x z : V) :=
  addBoard (scale 2 (addBoard (addBoard B (single z 1)) (single x 1))) S

theorem reverse_stock (B S : Board V) (x z : V) :
    stock B S x z = stock B S z x := by
  funext i; simp only [stock,addBoard,scale]; omega

omit [DecidableEq V] in
theorem valid_more (val : Valid G B S E f) (sub : leBoard E D) :
    Valid G B S D f := by
  intro d
  have := part_sub G d.b sub
  have q := val d
  unfold cap at *; omega

theorem Balance.blocked (p : Balance h C D c f)
    (val : Valid G B (spare C) E f) (es : leBoard E D) (count : mass G E = f+1)
    (xs : leBoard (addBoard B (single x 1)) (pairs C))
    (zs : leBoard (addBoard B (single z 1)) (pairs C))
    (miss : ∀ d, cap G B (spare C) E d = f → d.b y = false)
    (bad : ¬ CoversDist G (stock B (spare C) x z) E)
    (xu : G.adj x u) (uy : G.adj u y) : Block G B (spare C) D c f z u := by
  have sub : leBoard B (pairs C) := fun i => Nat.le_trans (Nat.le_add_right ..) (xs i)
  obtain ⟨base,eq,a⟩ := same_side sub es p.orig val
  have ax := live_source a xs
  have az := live_source a zs
  have fail : ¬ Valid G (addBoard B (single z 1))
      (addBoard (spare C) (single u 1)) E (f+1) :=
    fun win => bad (step_then_route xu count win)
  obtain ⟨d,dd,dz,du,_,inc⟩ := double_block val base az miss uy uy fail fail
  refine ⟨gate_middle ax (miss _ base) xu uy,d,?_,dz,du⟩
  have := same_sub es eq inc
  have := part_sub G d.b es
  unfold cap at *; omega

omit [DecidableEq V] in
theorem not_near (a : c.a x = true) (b : c.b y = false) : ¬ Near G x y := by
  intro h; have := c.closed _ _ a h; simp [b] at this

theorem pair_rescue (p : Balance h C D c f) (pos : 0 < f)
    (two : ∀ i, 0 < D i → ReachTwo G i)
    (val : Valid G B (spare C) E f) (es : leBoard E D) (count : mass G E = f+1)
    (xs : leBoard (addBoard B (single x 1)) (pairs C))
    (zs : leBoard (addBoard B (single z 1)) (pairs C)) :
    CoversDist G (stock B (spare C) x z) E := by
  have sub : leBoard B (pairs C) := fun i => Nat.le_trans (Nat.le_add_right ..) (xs i)
  obtain ⟨base,_,a⟩ := same_side sub es p.orig val
  obtain ⟨y,m,miss⟩ := fixed_missing count val base
  have g := two y (Nat.lt_of_lt_of_le m (es y))
  obtain ⟨u,xu,uy⟩ := g x (not_near (live_source a xs) (miss _ base))
  obtain ⟨v,zv,vy⟩ := g z (not_near (live_source a zs) (miss _ base))
  apply Classical.byContradiction; intro bad
  have l := p.blocked val es count xs zs miss bad xu uy
  rw [reverse_stock] at bad
  have r := p.blocked val es count zs xs miss bad zv vy
  have := p.positive pos l r
  subst v
  obtain ⟨_,d,_,dz,du⟩ := l
  have := d.closed _ _ dz (.inr zv)
  simp [du] at this

end Prepub.Payment
