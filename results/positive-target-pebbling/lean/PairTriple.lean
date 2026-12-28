import PairStrong
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

theorem stop_at (orig : cap G (pairs C) (spare C) D c = f)
    (val : Valid G B (spare C) E f) (es : leBoard E D) (count : mass G E = f+1)
    (xs : leBoard (addBoard B (single x 1)) (pairs C))
    (zs : leBoard (addBoard B (single z 1)) (pairs C))
    (miss : ∀ d, cap G B (spare C) E d = f → d.b y = false)
    (bad : ¬ CoversDist G (stock B (spare C) x z) E)
    (xu : G.adj x u) (uy : G.adj u y) : Block G B (spare C) D c f z u := by
  have sub : leBoard B (pairs C) := fun i => Nat.le_trans (Nat.le_add_right ..) (xs i)
  obtain ⟨base,eq,a⟩ := same_side sub es orig val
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

theorem marked_two (h : Connected G) (pos : 0 < mass G D)
    (empty : ∀ i, 0 < D i → C i = 0)
    (bound : piK G h (mass G D) + 4 ≤ 4*mass G D + mass G (spare C) + supportSize G D)
    (one : Block G B (spare C) D c 2 x u) :
    1 ≤ spare C u + D u := by
  obtain ⟨_,d,l,a,b⟩ := one
  have t := count_out d C D empty
  have := sep_lower h _ a b pos
  unfold cap at l
  apply Nat.le_of_not_gt; intro no
  suffices r : mass G (spare C) + supportSize G D + 1 ≤
      mass G (outer d) + part G (mid G d) (spare C) + part G d.b D by omega
  rw [←mass_single G u 1,support_count]
  unfold part mass
  simp only [←total_add]
  apply total_le_total
  intro i _
  by_cases e : i = u
  · subst i
    simp [outer,mid,b,single,show D u = 0 by omega,show spare C u = 0 by omega]
  by_cases q : 0 < D i
  · cases a : d.a i <;> cases b : d.b i <;>
      simp [spare,outer,mid,q,empty i q,a,b,single,e] <;> omega
  cases a : d.a i <;> cases b : d.b i <;> simp [spare,outer,mid,q,a,b,single,e] <;> omega

variable {a b l : V}

theorem three_charges (m : mid G c u = true) (n : mid G c v = true)
    (r : mid G c w = true)
    (p : 1 ≤ S u + D u) (q : 1 ≤ S v + D v) (k : 1 ≤ S w + D w)
    (uv : u ≠ v) (vw : v ≠ w) (wu : w ≠ u) :
    3 ≤ cap G B S D c := by
  let T := addBoard (tokens u v) (single w 1)
  have j : mass G T = 3 := by unfold T tokens; rw [mass_add,mass_add,mass_single,mass_single,mass_single]
  have ub : c.b u = true := by simp [mid] at m; exact m.1
  have vb : c.b v = true := by simp [mid] at n; exact n.1
  have wb : c.b w = true := by simp [mid] at r; exact r.1
  suffices g : mass G T ≤ part G (mid G c) S + part G c.b D by unfold cap; omega
  unfold part mass
  rw [←total_add]
  apply total_le_total; intro i _
  by_cases e : i=u
  · subst i; simp [T,tokens,addBoard,single,uv,Ne.symm wu,m,ub,p]
  by_cases d : i=v
  · subst i; simp [T,tokens,addBoard,single,e,vw,n,vb,q]
  by_cases o : i=w
  · subst i; simp [T,tokens,addBoard,single,e,d,r,wb,k]
  simp [T,tokens,addBoard,single,e,d,o]

omit [DecidableEq V] in
theorem Block.different (p : Block G B S D c f x u) (xv : G.adj x v) : u ≠ v := by
  rintro rfl
  obtain ⟨_,d,_,a,b⟩ := p
  have := d.closed _ _ a (.inr xv); simp [b] at this

theorem save_three (h : Connected G) (pos : 0 < mass G D)
    (empty : ∀ i, 0 < D i → C i = 0)
    (bound : piK G h (mass G D) + 4 ≤ 4*mass G D + mass G (spare C) + supportSize G D)
    (orig : cap G (pairs C) (spare C) D c = 2)
    (two : ∀ i, 0 < D i → ReachTwo G i)
    (val : Valid G B (spare C) E 2) (es : leBoard E D) (count : mass G E = 3)
    (sub : leBoard (addBoard B (addBoard (tokens x z) (single a 1))) (pairs C)) :
    CoversDist G (addBoard (scale 2 (addBoard B (addBoard (tokens x z) (single a 1))))
      (spare C)) E := by
  have s : leBoard B (pairs C) := fun i => Nat.le_trans (Nat.le_add_right ..) (sub i)
  have xs : leBoard (addBoard B (single x 1)) (pairs C) := by
    intro i; have := sub i; simp only [tokens,addBoard] at *; omega
  have zs : leBoard (addBoard B (single z 1)) (pairs C) := by
    intro i; have := sub i; simp only [tokens,addBoard] at *; omega
  have as' : leBoard (addBoard B (single a 1)) (pairs C) := by
    intro i; have := sub i; simp only [tokens,addBoard] at *; omega
  obtain ⟨base,_,eq⟩ := same_side s es orig val
  obtain ⟨y,m,miss⟩ := fixed_missing count val base
  have g := two y (Nat.lt_of_lt_of_le m (es y))
  obtain ⟨u,xu,uy⟩ := g x (not_near (live_source eq xs) (miss _ base))
  obtain ⟨v,zv,vy⟩ := g z (not_near (live_source eq zs) (miss _ base))
  obtain ⟨w,aw,wy⟩ := g a (not_near (live_source eq as') (miss _ base))
  apply Classical.byContradiction; intro bad
  have p := stop_at orig val es count xs zs miss (fun k => bad (coversDist_mono G
    (by intro i; simp only [tokens,stock,addBoard,scale]; omega) k)) xu uy
  have q := stop_at orig val es count zs as' miss (fun k => bad (coversDist_mono G
    (by intro i; simp only [tokens,stock,addBoard,scale]; omega) k)) zv vy
  have r := stop_at orig val es count as' xs miss (fun k => bad (coversDist_mono G
    (by intro i; simp only [tokens,stock,addBoard,scale]; omega) k)) aw wy
  have := three_charges (B:=pairs C) p.1 q.1 r.1
    (marked_two h pos empty bound p) (marked_two h pos empty bound q) (marked_two h pos empty bound r) (p.different zv) (q.different aw) (r.different xu)
  omega

end Prepub.Payment
