import SevenLanes

/-! # Two separate triples always win
    Rooted price at most the order. Layer `A` holds the root, layer `B` is the donor. `T` and `T'` are two disjoint
    sets with at least three pair sites each, `T` next to `e`, `T'` next to `f`; `e` is next to the root neighbour `w`,
    `f` to the root neighbour `w'`. Every site other than the root, `e`, `f`, `w`, `w'` and two holes `h`, `h'` holds a
    pebble of `A` and an odd number of donor pebbles; the holes hold an odd number of donor pebbles.
    `Duel.false`: such a board wins. Every order; no distance, connectivity or edge-maximality hypothesis.

    `Cast` names the sites, `Duel` is the losing board. "`x` reaches `z`" means: along full sites. In a loss
    no pair reaches the root, `w` or `w'`; no pair reaches a hole that reaches the root. `five_zeros`, applied
    to all special sites but one hole, then leaves only cases in which two pebbles meet on a hole, on `w` or on `w'`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A walk avoids the sites from which one cannot come back to its start. -/
theorem Way.dodge {S N : V → Prop} {a b : V} (w : Way G S b a) (no : ∀ c, S c → N c → ¬ Way G S c a) :
    Way G (fun c => S c ∧ ¬ N c) b a := by
  rcases w.meet (P:=fun c => S c ∧ N c) with q | ⟨y,⟨sy,ny⟩,q⟩
  · exact q.mono fun c h => ⟨h.1,fun n => h.2 ⟨h.1,n⟩⟩
  · exact absurd (q.mono fun c h => h.1) (no y sy ny)

/-- Every inner site keeps its own walk from the start. -/
theorem Way.keep2 {S : V → Prop} {a b : V} (w : Way G S b a) : Way G (fun c => S c ∧ Way G S a c) b a :=
  w.rev.keep.rev

/-- Names of the special sites. -/
structure Cast (V : Type) where
  T : V → Prop
  T' : V → Prop
  e : V
  f : V
  w : V
  w' : V
  h : V
  h' : V

namespace Cast
/-- Full sites. -/
def F (K : Cast V) (r v : V) : Prop :=
  v ≠ r ∧ v ≠ K.e ∧ v ≠ K.f ∧ v ≠ K.w ∧ v ≠ K.w' ∧ v ≠ K.h ∧ v ≠ K.h'
/-- Pair sites. -/
def U (K : Cast V) (v : V) : Prop := K.T v ∨ K.T' v
/-- Full sites that are not pair sites. -/
def M (K : Cast V) (r v : V) : Prop := K.F r v ∧ ¬ K.T v ∧ ¬ K.T' v
/-- `x` reaches `z` along full sites. -/
def To (K : Cast V) (G : Graph V) (r z x : V) : Prop := Way G (K.F r) z x
def swap (K : Cast V) : Cast V := ⟨K.T',K.T,K.f,K.e,K.w',K.w,K.h,K.h'⟩
def flip (K : Cast V) : Cast V := ⟨K.T,K.T',K.e,K.f,K.w,K.w',K.h',K.h⟩
theorem swap_F (K : Cast V) (r v : V) : K.swap.F r v ↔ K.F r v := by simp only [F,swap]; grind
theorem flip_F (K : Cast V) (r v : V) : K.flip.F r v ↔ K.F r v := by simp only [F,flip]; grind
theorem swap_To (K : Cast V) (z x : V) : K.swap.To G r z x ↔ K.To G r z x :=
  ⟨fun h => h.mono fun v => (K.swap_F r v).1,fun h => h.mono fun v => (K.swap_F r v).2⟩
theorem flip_To (K : Cast V) (z x : V) : K.flip.To G r z x ↔ K.To G r z x :=
  ⟨fun h => h.mono fun v => (K.flip_F r v).1,fun h => h.mono fun v => (K.flip_F r v).2⟩
end Cast

/-- A losing board with two separate triples. -/
structure Duel (G : Graph V) (r : V) (A B : Board V) (K : Cast V) : Prop where
  up : HasRootedUpper G r 1 G.order
  bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)
  wr : G.adj K.w r
  wr' : G.adj K.w' r
  ew : G.adj K.e K.w
  fw : G.adj K.f K.w'
  ee : B K.e % 2 = 0
  ef : B K.f % 2 = 0
  oh : B K.h % 2 = 1
  oh' : B K.h' % 2 = 1
  ow : B K.w % 2 = 0
  ow' : B K.w' % 2 = 0
  er : K.e ≠ r
  fr : K.f ≠ r
  hr : K.h ≠ r
  hr' : K.h' ≠ r
  ne : K.e ≠ K.f
  nw : K.w ≠ K.w'
  nh : K.h ≠ K.h'
  ew' : K.e ≠ K.w'
  fw' : K.f ≠ K.w
  full : ∀ v, K.F r v → 1 ≤ A v ∧ B v % 2 = 1
  t : ∀ y, K.T y → K.F r y ∧ G.adj y K.e ∧ 2 ≤ B y
  t' : ∀ y, K.T' y → K.F r y ∧ G.adj y K.f ∧ 2 ≤ B y
  dis : ∀ y, K.T y → ¬ K.T' y
  three : ∀ q, ∃ a b, K.T a ∧ K.T b ∧ a ≠ b ∧ a ≠ q ∧ b ≠ q
  three' : ∀ q, ∃ a b, K.T' a ∧ K.T' b ∧ a ≠ b ∧ a ≠ q ∧ b ≠ q

namespace Duel
variable {A B : Board V} {K : Cast V}

theorem swap (D : Duel G r A B K) : Duel G r A B K.swap where
  up := D.up
  bad := D.bad
  wr := D.wr'
  wr' := D.wr
  ew := D.fw
  fw := D.ew
  ee := D.ef
  ef := D.ee
  oh := D.oh
  oh' := D.oh'
  ow := D.ow'
  ow' := D.ow
  er := D.fr
  fr := D.er
  hr := D.hr
  hr' := D.hr'
  ne := D.ne.symm
  nw := D.nw.symm
  nh := D.nh
  ew' := D.fw'
  fw' := D.ew'
  full := fun v h => D.full v ((K.swap_F r v).1 h)
  t := fun y h => ⟨(K.swap_F r y).2 (D.t' y h).1,(D.t' y h).2⟩
  t' := fun y h => ⟨(K.swap_F r y).2 (D.t y h).1,(D.t y h).2⟩
  dis := fun y h h' => D.dis y h' h
  three := D.three'
  three' := D.three

theorem flip (D : Duel G r A B K) : Duel G r A B K.flip where
  up := D.up
  bad := D.bad
  wr := D.wr
  wr' := D.wr'
  ew := D.ew
  fw := D.fw
  ee := D.ee
  ef := D.ef
  oh := D.oh'
  oh' := D.oh
  ow := D.ow
  ow' := D.ow'
  er := D.er
  fr := D.fr
  hr := D.hr'
  hr' := D.hr
  ne := D.ne
  nw := D.nw
  nh := D.nh.symm
  ew' := D.ew'
  fw' := D.fw'
  full := fun v h => D.full v ((K.flip_F r v).1 h)
  t := fun y h => ⟨(K.flip_F r y).2 (D.t y h).1,(D.t y h).2⟩
  t' := fun y h => ⟨(K.flip_F r y).2 (D.t' y h).1,(D.t' y h).2⟩
  dis := D.dis
  three := D.three
  three' := D.three'

theorem uf (D : Duel G r A B K) {x : V} (u : K.U x) : K.F r x ∧ 2 ≤ B x :=
  u.elim (fun h => ⟨(D.t x h).1,(D.t x h).2.2⟩) (fun h => ⟨(D.t' x h).1,(D.t' x h).2.2⟩)

/-- The last pair site on a walk. -/
theorem trim {z a : V} (w : K.To G r z a) :
    Way G (K.M r) z a ∨ ∃ q, K.U q ∧ Way G (K.M r) z q ∧ K.To G r q a := by
  classical
  unfold Cast.To at w
  induction w with
  | edge h => exact .inl (.edge h)
  | @step a c h fc w ih =>
    rcases ih with q | ⟨q,uq,p,t⟩
    · by_cases u : K.U c
      · exact .inr ⟨c,u,q,.edge h⟩
      · exact .inl (.step h ⟨fc,fun t => u (.inl t),fun t => u (.inr t)⟩ q)
    · exact .inr ⟨q,uq,p,.step h fc t⟩

/-- From a pair site the last pair site always exists. -/
theorem trimU {z x : V} (u : K.U x) (w : K.To G r z x) :
    ∃ q, K.U q ∧ Way G (K.M r) z q ∧ (q = x ∨ K.To G r q x) := by
  rcases trim w with q | ⟨q,uq,p,t⟩
  · exact ⟨x,u,q,.inl rfl⟩
  · exact ⟨q,uq,p,.inr t⟩

theorem to_of_M {z x : V} (w : Way G (K.M r) z x) : K.To G r z x := w.mono fun _ h => h.1

theorem link {a b c : V} (f : K.F r c) (p : K.To G r a c) (q : K.To G r b c) : K.To G r b a :=
  (p.rev.append f q).mono fun _ h => h.elim id id

/-- No pair reaches the root. -/
theorem root (D : Duel G r A B K) {x : V} (u : K.U x) : ¬ K.To G r r x := by
  intro w
  obtain ⟨q,uq,p,_⟩ := trimU u w
  have fq := D.uf uq
  have nr : q ≠ r := fq.1.1
  refine D.bad (lanes_win (L0:=[(q,r,K.M r)]) (L1:=[]) (.cons p nr nr (fun h => h.1.1 rfl) .nil) .nil
    (fun v => B v / 2) (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_)
  have := D.full v
  have := D.uf (x:=v)
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  simp only [Cast.M,Cast.U] at *
  grind (splits := 24)

/-- No pair reaches `w`: the first triple keeps two pairs to bring the second pebble. -/
theorem toW (D : Duel G r A B K) {x : V} (u : K.U x) : ¬ K.To G r K.w x := by
  intro w
  obtain ⟨q,uq,p,_⟩ := trimU u w
  have fq := D.uf uq
  obtain ⟨a,b,ta,tb,ab,aq,bq⟩ := D.three q
  have ha := D.t a ta
  have hb := D.t b tb
  have wr := (adj_ne D.wr)
  refine D.bad (lanes_win (L0:=[(q,K.w,K.M r),(a,K.e,fun _ => False),(b,K.e,fun _ => False),
      (K.e,K.w,fun _ => False),(K.w,r,fun _ => False)]) (L1:=[])
    (.cons p fq.1.2.2.2.1 fq.1.1 (fun h => h.1.1 rfl) <| .move ha.2.1 ha.1.1 <| .move hb.2.1 hb.1.1 <|
      .move D.ew D.er <| .move D.wr (adj_ne D.wr) .nil) .nil
    (fun v => B v / 2) (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_)
  have := D.full v
  have := D.uf (x:=v)
  have := adj_ne D.ew
  have := D.dis v
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  simp only [Cast.M,Cast.U,Cast.F] at *
  grind (splits := 24)

theorem toW' (D : Duel G r A B K) {x : V} (u : K.U x) : ¬ K.To G r K.w' x := fun w =>
  D.swap.toW (x:=x) (u.elim .inr .inl) ((K.swap_To _ _).2 w)

/-- The centre `e` does not reach the root. -/
theorem outE (D : Duel G r A B K) : ¬ K.To G r r K.e := by
  intro w
  rcases trim w with p | ⟨q,uq,p,_⟩
  · obtain ⟨a,b,ta,tb,ab,_,_⟩ := D.three r
    have ha := D.t a ta
    have hb := D.t b tb
    refine D.bad (lanes_win (L0:=[(a,K.e,fun _ => False),(b,K.e,fun _ => False),(K.e,r,K.M r)]) (L1:=[])
      (.move ha.2.1 ha.1.1 <| .move hb.2.1 hb.1.1 <| .cons p D.er D.er (fun h => h.1.1 rfl) .nil) .nil
      (fun v => B v / 2) (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_)
    have := D.full v
    have := D.uf (x:=v)
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    simp only [Cast.M,Cast.U,Cast.F] at *
    grind (splits := 24)
  · exact D.root uq (to_of_M p)

theorem outF (D : Duel G r A B K) : ¬ K.To G r r K.f := fun w => D.swap.outE ((K.swap_To _ _).2 w)

/-- A hole of the cast. -/
theorem hole (D : Duel G r A B K) {z : V} (hz : z = K.h ∨ z = K.h') :
    z ≠ r ∧ z ≠ K.e ∧ z ≠ K.f ∧ z ≠ K.w ∧ z ≠ K.w' ∧ B z % 2 = 1 ∧ ¬ K.F r z := by
  have := D.oh; have := D.oh'; have := D.ee; have := D.ef; have := D.ow; have := D.ow'
  have := D.hr; have := D.hr'
  have nf : ¬ K.F r z := by unfold Cast.F; grind
  have od : B z % 2 = 1 := by grind
  have rr : z ≠ r := by grind
  exact ⟨rr,fun q => by rw [q] at od; omega,fun q => by rw [q] at od; omega,fun q => by rw [q] at od; omega,
    fun q => by rw [q] at od; omega,od,nf⟩

/-- **A pebble through `e` and a ferried pair meet on a hole that reaches the root.** -/
theorem meetA (D : Duel G r A B K) {z x a b : V} {P : V → Prop} (hz : z = K.h ∨ z = K.h')
    (out : Way G (K.M r) r z) (ux : K.U x)
    (lane : Way G (fun c => B c % 2 = 1 ∧ c ≠ r) z x)
    (ta : K.T a) (tb : K.T b) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (p : Way G P z K.e) (hP : ∀ c, P c → K.F r c ∧ c ≠ a ∧ c ≠ b) : False := by
  have p' := p.dodge (N:=fun c => K.To G r r c) fun c sc n q => D.outE
    (((q.mono (T:=K.F r) fun c h => (hP c h).1).append (hP c sc).1 n).mono fun _ h => h.elim id id)
  have q := out.keep
  have hx := D.uf ux
  have ha := D.t a ta
  have hb := D.t b tb
  have zz := D.hole hz
  have xz : x ≠ z := fun q => zz.2.2.2.2.2.2 (q ▸ hx.1)
  refine D.bad (lanes_win
    (L0:=[(a,K.e,fun _ => False),(b,K.e,fun _ => False),(K.e,z,fun c => P c ∧ ¬ K.To G r r c),
      (z,r,fun c => K.M r c ∧ Way G (K.M r) r c)])
    (L1:=[(x,z,fun c => B c % 2 = 1 ∧ c ≠ r)])
    (.move ha.2.1 ha.1.1 <| .move hb.2.1 hb.1.1 <|
      .cons p' zz.2.1.symm D.er (fun h => (hP r h.1).1.1 rfl) <| .cons q zz.1 zz.1 (fun h => h.1.1.1 rfl) .nil)
    (.cons lane xz hx.1.1 (fun h => h.2 rfl) .nil)
    (fun v => if v = x then B v / 2 - 1 else if v = z then (B v + 1) / 2 else B v / 2) (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_)
  have := D.full v
  have := D.uf (x:=v)
  have := hP v
  have := to_of_M (G:=G) (r:=r) (K:=K) (z:=r) (x:=v)
  have := D.ee
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  simp only [Cast.M,Cast.U,Cast.F] at *
  grind (splits := 24)

theorem outM (D : Duel G r A B K) {z : V} (o : K.To G r r z) : Way G (K.M r) r z := by
  rcases trim o with p | ⟨q,uq,p,_⟩
  · exact p
  · exact absurd (to_of_M p) (D.root uq)

theorem oddM (D : Duel G r A B K) {c : V} (h : K.F r c) : B c % 2 = 1 ∧ c ≠ r := ⟨(D.full c h).2,h.1⟩

theorem touchT (D : Duel G r A B K) {z q : V} (hz : z = K.h ∨ z = K.h') (o : K.To G r r z) (tq : K.T q)
    (p : Way G (K.M r) z q) : False := by
  obtain ⟨a,b,ta,tb,ab,aq,bq⟩ := D.three q
  have hq := D.t q tq
  refine D.meetA (P:=fun c => K.M r c ∨ c = q) hz (D.outM o) (.inl tq) (p.mono fun c h => D.oddM h.1) ta tb ab aq bq
    (.step (G.symm hq.2.1) (.inr rfl) (p.mono fun _ => .inl)) fun c h => ?_
  rcases h with h | h
  · exact ⟨h.1,fun e => h.2.1 (e ▸ ta),fun e => h.2.1 (e ▸ tb)⟩
  · subst h; exact ⟨hq.1,aq.symm,bq.symm⟩

theorem swap_M (v : V) : K.swap.M r v ↔ K.M r v := by
  have := K.swap_F r v
  simp only [Cast.M,this]
  simp only [Cast.swap]
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

/-- **No pair reaches a hole that reaches the root.** -/
theorem touch (D : Duel G r A B K) {z x : V} (hz : z = K.h ∨ z = K.h') (o : K.To G r r z) (u : K.U x) :
    ¬ K.To G r z x := by
  intro w
  obtain ⟨q,uq,p,_⟩ := trimU u w
  rcases uq with t | t
  · exact D.touchT hz o t p
  · exact D.swap.touchT (z:=z) (q:=q) hz ((K.swap_To _ _).2 o) t (p.mono fun c => (swap_M c).2)

/-- A site other than a pair site reaches such a hole without passing pair sites. -/
theorem clean (D : Duel G r A B K) {z a : V} (hz : z = K.h ∨ z = K.h') (o : K.To G r r z) (w : K.To G r z a) :
    Way G (K.M r) z a := by
  rcases trim w with p | ⟨q,uq,p,_⟩
  · exact p
  · exact absurd (to_of_M p) (D.touch hz o uq)

/-- A ferry to the hole and `e` together win. -/
theorem meetK (D : Duel G r A B K) {z x : V} (hz : z = K.h ∨ z = K.h') (o : K.To G r r z) (we : K.To G r z K.e)
    (u : K.U x) : ¬ Way G (fun c => B c % 2 = 1 ∧ c ≠ r) z x := by
  intro lane
  obtain ⟨a,b,ta,tb,ab,ax,bx⟩ := D.three x
  exact D.meetA (P:=K.M r) hz (D.outM o) u lane ta tb ab ax bx (D.clean hz o we)
    fun c h => ⟨h.1,fun e => h.2.1 (e ▸ ta),fun e => h.2.1 (e ▸ tb)⟩

/-- Three different pair sites. -/
theorem trip (D : Duel G r A B K) : ∃ a b c, K.T a ∧ K.T b ∧ K.T c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,b,ta,tb,ab,_,_⟩ := D.three r
  obtain ⟨c,d,tc,td,cd,ca,da⟩ := D.three a
  by_cases e : c = b
  · exact ⟨a,b,d,ta,tb,td,ab,da.symm,fun q => cd (e.trans q)⟩
  · exact ⟨a,b,c,ta,tb,tc,ab,ca.symm,fun q => e q.symm⟩

/-- **Two pebbles through centres, one in each layer, meet on a hole that reaches the root.** -/
theorem duo (D : Duel G r A B K) {z a b k y y' : V} (hz : z = K.h ∨ z = K.h') (o : K.To G r r z)
    (we : K.To G r z K.e) (hk : k = K.e ∨ k = K.f) (wk : K.To G r z k) (ua : K.U a) (ub : K.U b) (ab : a ≠ b)
    (ak : G.adj a k) (bk : K.To G r k b) (ty : K.T y) (ty' : K.T y') (yy : y ≠ y')
    (ya : y ≠ a) (yb : y ≠ b) (ya' : y' ≠ a) (yb' : y' ≠ b) : False := by
  have ways := bk.dodge (N:=fun c => K.To G r z c) fun c sc n q => D.touch hz o ub
    ((q.append sc n).mono fun _ h => h.elim id id)
  have wayP := (D.clean hz o wk).keep
  have p' := (D.clean hz o we).dodge (N:=fun c => K.To G r r c) fun c sc n q => D.outE
    (((q.mono fun c h => h.1).append sc.1 n).mono fun _ h => h.elim id id)
  have q := (D.outM o).keep
  have ha := D.uf ua
  have hb := D.uf ub
  have hy := D.t y ty
  have hy' := D.t y' ty'
  have zz := D.hole hz
  have kr : k ≠ r := by have := D.er; have := D.fr; grind
  have kz : k ≠ z := by grind
  have ke : B k % 2 = 0 := by have := D.ee; have := D.ef; grind
  have bk' : b ≠ k := by have := hb.1; unfold Cast.F at this; grind
  refine D.bad (lanes_win
    (L0:=[(y,K.e,fun _ => False),(y',K.e,fun _ => False),(K.e,z,fun c => K.M r c ∧ ¬ K.To G r r c),
      (z,r,fun c => K.M r c ∧ Way G (K.M r) r c)])
    (L1:=[(a,k,fun _ => False),(b,k,fun c => K.F r c ∧ ¬ K.To G r z c),(k,z,fun c => K.M r c ∧ Way G (K.M r) z c)])
    (.move hy.2.1 hy.1.1 <| .move hy'.2.1 hy'.1.1 <|
      .cons p' zz.2.1.symm D.er (fun h => h.1.1.1 rfl) <| .cons q zz.1 zz.1 (fun h => h.1.1.1 rfl) .nil)
    (.move ak ha.1.1 <| .cons ways bk' hb.1.1 (fun h => h.1.1 rfl) <| .cons wayP kz kr (fun h => h.1.1.1 rfl) .nil)
    (fun v => if v = a ∨ v = b then B v / 2 - 1 else if v = z then (B v + 1) / 2 else B v / 2)
    (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_)
  have := D.full v
  have := D.uf (x:=v)
  have := to_of_M (G:=G) (r:=r) (K:=K) (z:=r) (x:=v)
  have := to_of_M (G:=G) (r:=r) (K:=K) (z:=z) (x:=v)
  have := D.ee
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  simp only [Cast.M,Cast.U,Cast.F] at *
  grind (splits := 30)

/-- If `e` reaches the good hole then no pair of the second triple reaches `e`. -/
theorem duoE (D : Duel G r A B K) {z x : V} (hz : z = K.h ∨ z = K.h') (o : K.To G r r z)
    (we : K.To G r z K.e) (tx : K.T' x) : ¬ K.To G r K.e x := by
  intro w
  obtain ⟨a,b,c,ta,tb,tc,ab,ac,bc⟩ := D.trip
  exact D.duo hz o we (.inl rfl) we (.inl ta) (.inr tx) (fun e => D.dis a ta (e ▸ tx)) (D.t a ta).2.1 w tb tc bc
    ab.symm (fun e => D.dis b tb (e ▸ tx)) ac.symm (fun e => D.dis c tc (e ▸ tx))

/-- Not both centres reach the good hole. -/
theorem duoF (D : Duel G r A B K) {z : V} (hz : z = K.h ∨ z = K.h') (o : K.To G r r z)
    (we : K.To G r z K.e) : ¬ K.To G r z K.f := by
  intro w
  obtain ⟨a,b,ta,tb,ab,_,_⟩ := D.three' r
  obtain ⟨y,y',ty,ty',yy,_,_⟩ := D.three r
  exact D.duo hz o we (.inr rfl) w (.inr ta) (.inr tb) ab (D.t' a ta).2.1 (.edge (D.t' b tb).2.1) ty ty' yy
    (fun e => D.dis y ty (e ▸ ta)) (fun e => D.dis y ty (e ▸ tb))
    (fun e => D.dis y' ty' (e ▸ ta)) (fun e => D.dis y' ty' (e ▸ tb))

/-- The two sites are the same or reach each other. -/
def Con (K : Cast V) (G : Graph V) (r x y : V) : Prop := x = y ∨ K.To G r y x

theorem Con.symm {x y : V} (c : Con K G r x y) : Con K G r y x := c.elim (fun e => .inl e.symm) (fun w => .inr w.rev)

theorem Con.trans {x y z : V} (f : K.F r y) (c : Con K G r x y) (d : Con K G r y z) : Con K G r x z := by
  rcases c with e | c
  · subst e; exact d
  rcases d with e | d
  · subst e; exact .inr c
  · exact .inr ((c.append f d).mono fun _ h => h.elim id id)

theorem Con.to {x y z : V} (f : K.F r y) (c : Con K G r x y) (w : K.To G r z y) : K.To G r z x := by
  rcases c with e | c
  · subst e; exact w
  · exact (c.append f w).mono fun _ h => h.elim id id

/-- **Two pairs from different components and a third, ferried one use two holes in a row.** -/
theorem conn (D : Duel G r A B K) {z z' x y : V} (hz : z = K.h ∨ z = K.h') (hz' : z' = K.h ∨ z' = K.h')
    (ne : z ≠ z') (o : K.To G r r z') (zz' : K.To G r z' z) (all : ∀ x, K.U x → K.To G r z x)
    (ux : K.U x) (uy : K.U y) : Con K G r x y := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨q,uq,p,cq⟩ := trimU ux (all x ux)
  obtain ⟨s,us,p',cs⟩ := trimU uy (all y uy)
  have cq : Con K G r x q := cq.elim (fun e => .inl e.symm) .inr
  have cs : Con K G r y s := cs.elim (fun e => .inl e.symm) .inr
  have fq := D.uf uq
  have fs := D.uf us
  have nqs : ¬ Con K G r q s := fun c => no (cq.trans fq.1 (c.trans fs.1 cs.symm))
  have qs : q ≠ s := fun e => nqs (.inl e)
  have out0 : ¬ K.To G r r z := fun w => D.touch hz w ux (all x ux)
  obtain ⟨t,ut,tq,ts⟩ : ∃ t, K.U t ∧ t ≠ q ∧ t ≠ s := by
    obtain ⟨a,b,ta,tb,ab,aq,bq⟩ := D.three q
    by_cases e : a = s
    · exact ⟨b,.inl tb,bq,fun f => ab (e.trans f.symm)⟩
    · exact ⟨a,.inl ta,aq,e⟩
  have ft := D.uf ut
  have h1 := D.hole hz
  have h2 := D.hole hz'
  have qz : q ≠ z := fun e => h1.2.2.2.2.2.2 (e ▸ fq.1)
  have sz : s ≠ z := fun e => h1.2.2.2.2.2.2 (e ▸ fs.1)
  have tz : t ≠ z' := fun e => h2.2.2.2.2.2.2 (e ▸ ft.1)
  have lane : Way G (fun c => B c % 2 = 1 ∧ c ≠ r) z' t :=
    ((all t ut).append (T:=fun c => c = z ∨ K.F r c) (.inl rfl) (zz'.mono fun _ => .inr)).mono fun c h => by
      rcases h with h | h | h
      · exact D.oddM h
      · subst h; exact ⟨h1.2.2.2.2.2.1,h1.1⟩
      · exact D.oddM h
  have m := (D.clean hz' o zz').dodge (N:=fun c => K.To G r r c) fun c sc n q => out0
    (((q.mono fun c h => h.1).append sc.1 n).mono fun _ h => h.elim id id)
  refine D.bad (lanes_win
    (L0:=[(q,z,fun c => K.M r c ∧ Way G (K.M r) q c),(s,z,fun c => K.M r c ∧ Way G (K.M r) s c),
      (z,z',fun c => (K.M r c ∧ ¬ K.To G r r c) ∧ Way G (fun c => K.M r c ∧ ¬ K.To G r r c) z' c),
      (z',r,fun c => K.M r c ∧ Way G (K.M r) r c)])
    (L1:=[(t,z',fun c => B c % 2 = 1 ∧ c ≠ r)])
    (.cons p.keep2 qz fq.1.1 (fun h => h.1.1.1 rfl) <| .cons p'.keep2 sz fs.1.1 (fun h => h.1.1.1 rfl) <|
      .cons m.keep ne h1.1 (fun h => h.1.1.1.1 rfl) <| .cons (D.outM o).keep h2.1 h2.1 (fun h => h.1.1.1 rfl) .nil)
    (.cons lane tz ft.1.1 (fun h => h.2 rfl) .nil)
    (fun v => if v = t then B v / 2 - 1 else if v = z' then (B v + 1) / 2 else B v / 2)
    (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_)
  have c1 : K.M r v → Way G (K.M r) q v → ¬ Way G (K.M r) s v := fun f a b =>
    nqs (.inr (link f.1 (to_of_M b) (to_of_M a)).rev)
  have c2 : K.M r v → Way G (K.M r) q v → ¬ Way G (fun c => K.M r c ∧ ¬ K.To G r r c) z' v := fun f a b =>
    D.touch hz' o uq (link f.1 (to_of_M a) (b.mono fun c h => h.1.1))
  have c3 : K.M r v → Way G (K.M r) s v → ¬ Way G (fun c => K.M r c ∧ ¬ K.To G r r c) z' v := fun f a b =>
    D.touch hz' o us (link f.1 (to_of_M a) (b.mono fun c h => h.1.1))
  have c4 : K.M r v → Way G (K.M r) q v → ¬ Way G (K.M r) r v := fun f a b =>
    D.root uq (link f.1 (to_of_M a) (to_of_M b))
  have c5 : K.M r v → Way G (K.M r) s v → ¬ Way G (K.M r) r v := fun f a b =>
    D.root us (link f.1 (to_of_M a) (to_of_M b))
  have c6 := to_of_M (G:=G) (r:=r) (K:=K) (z:=r) (x:=v)
  have := D.full v
  have := D.uf (x:=v)
  clear m lane zz' all p p' cq cs no nqs out0
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  simp only [Cast.M,Cast.U,Cast.F] at *
  grind (splits := 30)

/-- **Two pairs of the second triple in the component of a pair of the first one win.** -/
theorem crowd (D : Duel G r A B K) {y x x' : V} (ty : K.T y) (tx : K.T' x) (tx' : K.T' x') (ne : x ≠ x')
    (c : Con K G r x y) (c' : Con K G r x' y) : False := by
  classical
  have fx := (D.t' x tx).1
  have fx' := (D.t' x' tx').1
  have xy : K.To G r y x := c.elim (fun e => absurd tx (D.dis x (e ▸ ty))) id
  -- the first pair site of the first triple on the walk from `x`
  obtain ⟨t,tt,p⟩ : ∃ t, K.T t ∧ Way G (fun c => K.F r c ∧ ¬ K.T c) t x := by
    rcases xy.meet (P:=fun c => K.T c) with q | ⟨t,tt,q⟩
    · exact ⟨y,ty,q⟩
    · exact ⟨t,tt,q⟩
  have ft := D.t t tt
  -- the last pair site of the second triple on it
  have last : ∀ {a}, Way G (fun c => K.F r c ∧ ¬ K.T c) t a → Way G (K.M r) t a ∨ ∃ q, K.T' q ∧ Way G (K.M r) t q := by
    intro a w
    induction w with
    | edge h => exact .inl (.edge h)
    | @step a c h sc w ih =>
      rcases ih with q | q
      · by_cases u : K.T' c
        · exact .inr ⟨c,u,q⟩
        · exact .inl (.step h ⟨sc.1,sc.2,u⟩ q)
      · exact .inr q
  obtain ⟨q,tq,m⟩ : ∃ q, K.T' q ∧ Way G (K.M r) t q := (last p).elim (fun m => ⟨x,tx,m⟩) id
  have fq := D.t' q tq
  have xt : K.To G r t x := p.mono fun _ h => h.1
  obtain ⟨s,ts,sq,st⟩ : ∃ s, K.T' s ∧ s ≠ q ∧ K.To G r t s := by
    by_cases e : x = q
    · refine ⟨x',tx',fun f => ne (e.trans f.symm),?_⟩
      exact (c'.trans (D.t y ty).1 c.symm).to fx xt
    · exact ⟨x,tx,e,xt⟩
  have fs := D.t' s ts
  obtain ⟨a,b,ta,tb,ab,at',bt⟩ := D.three t
  have ha := D.t a ta
  have hb := D.t b tb
  have qt : q ≠ t := fun e => D.dis t tt (e ▸ tq)
  have s't : s ≠ t := fun e => D.dis t tt (e ▸ ts)
  have er := D.er
  have wr := adj_ne D.wr
  have ew := adj_ne D.ew
  refine D.bad (lanes_win
    (L0:=[(q,t,K.M r),(t,K.e,fun _ => False),(t,K.e,fun _ => False),(a,K.e,fun _ => False),(b,K.e,fun _ => False),
      (K.e,K.w,fun _ => False),(K.e,K.w,fun _ => False),(K.w,r,fun _ => False)])
    (L1:=[(s,t,K.F r)])
    (.cons m qt fq.1.1 (fun h => h.1.1 rfl) <| .move ft.2.1 ft.1.1 <| .move ft.2.1 ft.1.1 <|
      .move ha.2.1 ha.1.1 <| .move hb.2.1 hb.1.1 <| .move D.ew er <| .move D.ew er <| .move D.wr wr .nil)
    (.cons st s't fs.1.1 (fun h => h.1 rfl) .nil)
    (fun v => if v = s then B v / 2 - 1 else if v = t then (B v + 1) / 2 else B v / 2)
    (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_)
  have := D.full v
  have := D.uf (x:=v)
  have := D.dis v
  have := D.full t ft.1
  clear last p xt st m c c' xy
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  simp only [Cast.M,Cast.U,Cast.F] at *
  grind (splits := 30)

/-- **A hole that all pairs reach does not reach `w`.** -/
theorem meetW (D : Duel G r A B K) {z : V} (hz : z = K.h ∨ z = K.h') (all : ∀ x, K.U x → K.To G r z x) :
    ¬ K.To G r K.w z := by
  intro w
  obtain ⟨x,_,tx,_⟩ := D.three r
  obtain ⟨q,uq,p,_⟩ := trimU (.inl tx) (all x (.inl tx))
  have fq := D.uf uq
  obtain ⟨s,_,ts,_,_,sq,_⟩ := D.three' q
  have fs := D.t' s ts
  obtain ⟨a,b,ta,tb,ab,aq,bq⟩ := D.three q
  have ha := D.t a ta
  have hb := D.t b tb
  have m : Way G (K.M r) K.w z := by
    rcases trim w with p | ⟨q,uq,p,_⟩
    · exact p
    · exact absurd (to_of_M p) (D.toW uq)
  have p' := p.dodge (N:=fun c => K.To G r K.w c) fun c sc n q => D.toW uq
    (((q.mono fun c h => h.1).append sc.1 n).mono fun _ h => h.elim id id)
  have zz := D.hole hz
  have qz : q ≠ z := fun e => zz.2.2.2.2.2.2 (e ▸ fq.1)
  have sz : s ≠ z := fun e => zz.2.2.2.2.2.2 (e ▸ fs.1)
  have sa : s ≠ a := fun e => D.dis a ta (e ▸ ts)
  have sb : s ≠ b := fun e => D.dis b tb (e ▸ ts)
  have er := D.er
  have wr := adj_ne D.wr
  have ew := adj_ne D.ew
  refine D.bad (lanes_win
    (L0:=[(q,z,fun c => K.M r c ∧ ¬ K.To G r K.w c),(z,K.w,fun c => K.M r c ∧ Way G (K.M r) K.w c),
      (a,K.e,fun _ => False),(b,K.e,fun _ => False),(K.e,K.w,fun _ => False),(K.w,r,fun _ => False)])
    (L1:=[(s,z,K.F r)])
    (.cons p' qz fq.1.1 (fun h => h.1.1.1 rfl) <| .cons m.keep zz.2.2.2.1 zz.1 (fun h => h.1.1.1 rfl) <|
      .move ha.2.1 ha.1.1 <| .move hb.2.1 hb.1.1 <| .move D.ew er <| .move D.wr wr .nil)
    (.cons (all s (.inr ts)) sz fs.1.1 (fun h => h.1 rfl) .nil)
    (fun v => if v = s then B v / 2 - 1 else if v = z then (B v + 1) / 2 else B v / 2)
    (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_)
  have c6 := to_of_M (G:=G) (r:=r) (K:=K) (z:=K.w) (x:=v)
  have := D.full v
  have := D.uf (x:=v)
  clear p p' m all w
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  simp only [Cast.M,Cast.U,Cast.F] at *
  grind (splits := 30)

/-- A walk that may also use the hole `h`. -/
theorem through {S : V → Prop} (hS : ∀ v, ¬ S v → v = r ∨ K.F r v ∨ v = K.h) {t a : V}
    (w : Way G (fun c => ¬ S c) t a) :
    K.To G r t a ∨ K.To G r r a ∨ (K.To G r K.h a ∧ (K.To G r t K.h ∨ K.To G r r K.h)) := by
  induction w with
  | edge h => exact .inl (.edge h)
  | @step a c h sc _ ih =>
    rcases hS c sc with e | f | e
    · subst e; exact .inr (.inl (.edge h))
    · rcases ih with q | q | ⟨q,q'⟩
      · exact .inl (.step h f q)
      · exact .inr (.inl (.step h f q))
      · exact .inr (.inr ⟨.step h f q,q'⟩)
    · subst e
      refine .inr (.inr ⟨.edge h,?_⟩)
      rcases ih with q | q | ⟨_,q⟩
      · exact .inl q
      · exact .inr q
      · exact q

/-- **What the price says about one pair and one hole.** -/
theorem five (D : Duel G r A B K) {x : V} (u : K.U x) :
    (K.To G r r K.h ∧ ∃ z, (z = K.e ∨ z = K.f ∨ z = K.h') ∧ K.To G r z x ∧ K.To G r K.h z) ∨
    (K.To G r K.h x ∧ ∃ z, (z = K.w ∨ z = K.w' ∨ z = K.h') ∧ K.To G r z K.h ∧ K.To G r r z) := by
  let S : V → Prop := fun v => (v = K.e ∨ v = K.f) ∨ (v = K.w ∨ v = K.w') ∨ v = K.h'
  have hS : ∀ v, ¬ S v → v = r ∨ K.F r v ∨ v = K.h := by
    intro v h; simp only [S] at h; unfold Cast.F; grind
  have few : sites G S ≤ 5 := by
    have a := sites_or (G:=G) (fun v => v = K.e ∨ v = K.f) (fun v => (v = K.w ∨ v = K.w') ∨ v = K.h')
    have b := sites_or (G:=G) (fun v => v = K.e) (fun v => v = K.f)
    have c := sites_or (G:=G) (fun v => v = K.w ∨ v = K.w') (fun v => v = K.h')
    have d := sites_or (G:=G) (fun v => v = K.w) (fun v => v = K.w')
    have := sites_eq (G:=G) K.e; have := sites_eq (G:=G) K.f; have := sites_eq (G:=G) K.w
    have := sites_eq (G:=G) K.w'; have := sites_eq (G:=G) K.h'
    show sites G (fun v => (v = K.e ∨ v = K.f) ∨ (v = K.w ∨ v = K.w') ∨ v = K.h') ≤ 5
    omega
  have fx := (D.uf u).1
  have sr : ¬ S r := by
    have := D.er; have := D.fr; have := adj_ne D.wr; have := adj_ne D.wr'; have := D.hr'
    simp only [S]; grind
  have xs : ¬ S x := by unfold Cast.F at fx; simp only [S]; grind
  have rx := D.root u
  have hx : K.To G r r K.h → ¬ K.To G r K.h x := fun o => D.touch (.inl rfl) o u
  have hx' : K.To G r r K.h' → ¬ K.To G r K.h' x := fun o => D.touch (.inr rfl) o u
  have wx := D.toW u
  have wx' := D.toW' u
  have eo := D.outE
  have fo := D.outF
  rcases five_zeros D.up sr few xs fx.1 with w | ⟨z,⟨sz,v,a,fv⟩,w⟩
  · rcases through hS w with q | q | ⟨q,q'⟩
    · exact absurd q rx
    · exact absurd q rx
    · exact absurd q (hx (q'.elim id id))
  · have wz : Way G (fun c => ¬ S c) r z := by
      rcases fv with e | ⟨sv,q⟩
      · subst e; exact .edge a
      · exact .step a sv q
    have t1 := through hS w
    have t2 := through hS wz
    simp only [S] at sz
    clear hS few sr xs w wz fv a
    grind

/-- **Two separate triples never lose.** -/
theorem false (D : Duel G r A B K) : False := by
  classical
  -- a hole that reaches the root
  have open_h : ∀ {K : Cast V}, Duel G r A B K → K.To G r r K.h → False := by
    intro K D o
    have nt : ∀ {x}, K.U x → ¬ K.To G r K.h x := fun u => D.touch (.inl rfl) o u
    have get : ∀ {x}, K.U x → ∃ z, (z = K.e ∨ z = K.f ∨ z = K.h') ∧ K.To G r z x ∧ K.To G r K.h z := fun u =>
      (D.five u).elim (fun h => h.2) (fun h => absurd h.1 (nt u))
    -- one centre reaches it
    have centre : ∀ {K : Cast V}, Duel G r A B K → K.To G r r K.h → K.To G r K.h K.e →
        (∀ x, K.U x → ∃ z, (z = K.e ∨ z = K.f ∨ z = K.h') ∧ K.To G r z x ∧ K.To G r K.h z) → False := by
      intro K D o we get
      obtain ⟨x,_,tx,_⟩ := D.three' r
      obtain ⟨z,hz,zx,hhz⟩ := get x (.inr tx)
      rcases hz with e | e | e
      · subst e; exact D.duoE (.inl rfl) o we tx zx
      · subst e; exact D.duoF (.inl rfl) o we hhz
      · subst e
        have h' := D.hole (z:=K.h') (.inr rfl)
        refine D.meetK (.inl rfl) o we (.inr tx) ?_
        refine (zx.append (T:=fun c => c = K.h' ∨ K.F r c) (.inl rfl) (hhz.mono fun _ => .inr)).mono fun c h => ?_
        rcases h with h | h | h
        · exact D.oddM h
        · subst h; exact ⟨h'.2.2.2.2.2.1,h'.1⟩
        · exact D.oddM h
    by_cases we : K.To G r K.h K.e
    · exact centre D o we fun x u => get u
    by_cases wf : K.To G r K.h K.f
    · refine centre D.swap ((K.swap_To _ _).2 o) ((K.swap_To _ _).2 wf) fun x u => ?_
      obtain ⟨z,hz,a,b⟩ := get (x:=x) (u.elim .inr .inl)
      exact ⟨z,by simp only [Cast.swap]; grind,(K.swap_To _ _).2 a,(K.swap_To _ _).2 b⟩
    have all : ∀ x, K.U x → K.To G r K.h' x ∧ K.To G r K.h K.h' := fun x u => by
      obtain ⟨z,hz,a,b⟩ := get u
      rcases hz with e | e | e
      · subst e; exact absurd b we
      · subst e; exact absurd b wf
      · subst e; exact ⟨a,b⟩
    obtain ⟨y,_,ty,_⟩ := D.three r
    obtain ⟨x,x',tx,tx',ne,_⟩ := D.three' r
    have c : ∀ {x}, K.T' x → Con K G r x y := fun tx =>
      D.conn (.inr rfl) (.inl rfl) D.nh.symm o (all y (.inl ty)).2 (fun x u => (all x u).1) (.inr tx) (.inl ty)
    exact D.crowd ty tx tx' ne (c tx) (c tx')
  by_cases o : K.To G r r K.h
  · exact open_h D o
  by_cases o' : K.To G r r K.h'
  · exact open_h D.flip ((K.flip_To _ _).2 o')
  have get : ∀ x, K.U x → K.To G r K.h x ∧ (K.To G r K.w K.h ∨ K.To G r K.w' K.h) := fun x u => by
    rcases D.five u with h | ⟨hx,z,hz,a,b⟩
    · exact absurd h.1 o
    · rcases hz with e | e | e
      · subst e; exact ⟨hx,.inl a⟩
      · subst e; exact ⟨hx,.inr a⟩
      · subst e; exact absurd b o'
  obtain ⟨y,_,ty,_⟩ := D.three r
  rcases (get y (.inl ty)).2 with w | w
  · exact D.meetW (.inl rfl) (fun x u => (get x u).1) w
  · exact D.swap.meetW (z:=K.h) (.inl rfl) (fun x u => (K.swap_To _ _).2 (get x (u.elim .inr .inl)).1)
      ((K.swap_To _ _).2 w)
end Duel
end Seven
#print axioms Seven.Duel.conn
#print axioms Seven.Duel.crowd
#print axioms Seven.Duel.five
#print axioms Seven.Duel.false
