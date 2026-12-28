import PairRescue
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

def tokens (x z : V) := addBoard (single x 1) (single z 1)
def Pays (G : Graph V) (S : Board V) (x z y : V) :=
  CoversDist G (addBoard (scale 2 (tokens x z)) S) (single y 1)

structure Zone (h : Connected G) (C D : Board V) (c : Cut G) : Prop extends
    Balance h C D c 0 where
  three : ∀ i, 0 < D i → Three G i

theorem Zone.far (p : Zone h C D c) (hx : 0 < pairs C x) (hy : 0 < D y) :
    ¬ Near G x y := by
  have a : c.a x = true := by
    have s : leBoard (addBoard (fun _ => 0) (single x 1)) (pairs C) := by
      intro i; by_cases e : i=x <;> simp [addBoard,single,e] <;> omega
    have sub : leBoard (fun _ => 0) (pairs C) := fun _ => Nat.zero_le _
    exact live_source (same_side sub (leBoard_refl D) p.orig (fun _ => Nat.zero_le _)).2.2 s
  apply not_near a
  cases q : c.b y
  · rfl
  have b : D y ≤ part G c.b D :=
    Nat.le_trans (by simp [q]) (le_total_of_mem (G.complete y))
  have := p.orig
  unfold cap at this; omega

theorem Zone.denied (p : Zone h C D c) (hx : 0 < pairs C x) (hz : 0 < pairs C z)
    (hy : 0 < D y) (fail : ¬ Pays G (spare C) x z y) (xu : G.adj x u) (uy : G.adj u y) :
    Block G (fun _ => 0) (spare C) D c 0 z u := by
  have src (i : V) (k : 0 < pairs C i) :
      leBoard (addBoard (fun _ => 0) (single i 1)) (pairs C) := by
    intro j; by_cases q : j=i <;> simp [addBoard,single,q] <;> omega
  have s : leBoard (single y 1) D := by
    intro i; by_cases q : i=y <;> simp [single,q] <;> omega
  apply p.blocked (E:=single y 1) (fun _ => Nat.zero_le _) s (mass_single G y 1)
    (src x hx) (src z hz) _ _ xu uy
  · intro d k
    cases q : d.b y
    · rfl
    have b : 1 ≤ part G d.b (single y 1) :=
      Nat.le_trans (by simp [q,single]) (le_total_of_mem (G.complete y))
    unfold cap at k; omega
  intro win
  apply fail
  rw [show stock (fun _ => 0) (spare C) x z = addBoard (scale 2 (tokens x z)) (spare C)
    by funext i; simp only [stock,scale,tokens,addBoard]; omega] at win
  exact win

theorem flip_pay (p : Pays G S x z y) : Pays G S z x y := by
  unfold Pays at *
  rw [show tokens z x = tokens x z by funext i; simp [tokens,addBoard,Nat.add_comm]]
  exact p

theorem direct (q : Together G y x z) :
    CoversDist G (scale 2 (tokens x z)) (single y 1) :=
  delivers_iff_coversDist_single.mp (pair_gate (.inr (.inr q)))

/-- If a fixed partner x cannot pay with z at y or with a at w,
    then every gate available to z at y is also adjacent to w. -/
theorem Zone.transfer {a : V} (p : Zone h C D c)
    (hx : 0 < pairs C x) (hz : 0 < pairs C z) (ha : 0 < pairs C a)
    (hy : 0 < D y) (hw : 0 < D w)
    (fail : ¬ Pays G (spare C) x z y) (fail' : ¬ Pays G (spare C) x a w)
    (zv : G.adj z v) (vy : G.adj v y) : G.adj v w := by
  obtain ⟨g,ag,gw⟩ := (p.three w hw).two _ (p.far ha hw)
  have m := p.denied hz hx hy (fun k => fail (flip_pay k)) zv vy
  have n := p.denied ha hx hw (fun k => fail' (flip_pay k)) ag gw
  have := p.unique (fun _ => Nat.zero_le _) m n
  exact this.symm ▸ gw

variable {a b : V}

def four (S : Board V) (x z a b : V) :=
  addBoard (scale 2 (addBoard (tokens x z) (tokens a b))) S

theorem Zone.aligned (p : Zone h C D c)
    (hx : 0 < pairs C x) (hz : 0 < pairs C z) (ha : 0 < pairs C a)
    (hy : 0 < D y) (hw : 0 < D w)
    (fail : ¬ Pays G (spare C) x z y)
    (xa : Together G y x a) (zb : Together G y z b) :
    CoversDist G (four (spare C) x z a b) (addBoard (single y 1) (single w 1)) := by
  by_cases t : Pays G (spare C) x a w
  · have j := coversDist_add G (direct zb) t
    refine coversDist_mono G ?_ j
    intro i; simp only [four,scale,addBoard,tokens]; omega
  obtain ⟨v,yv,zv,bv⟩ := zb
  have vw := p.transfer hx hz ha hy hw fail t zv (G.symm yv)
  have s : Together G w z b := ⟨v,G.symm vw,zv,bv⟩
  have j := coversDist_add G (direct xa) (direct s)
  refine coversDist_mono G ?_ j
  intro i; simp only [four,scale,addBoard,tokens]; omega

end Prepub.Payment
