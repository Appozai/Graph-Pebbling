import SevenTwoTriples

/-! # Six pairs: two centres with doors at the root
    `SixLoss.no_doors`: a six-pair loss of `CoreSix` does not have two centres `e`, `f`, each next to an even neighbour
    of the root, if all pairs are *plain* (three donor pebbles and one pebble of the root layer on each pair site).
    So the two-centre shape is left only with a pair on an unoccupied site, a stack, an even pile, or a centre
    without an even door. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- Every pair site holds three donor pebbles and one pebble of the root layer. -/
def Plain (A B : Board V) : Prop := ∀ x, 2 ≤ B x → B x = 3 ∧ A x = 1

/-- **Counting at one door.** `k` plain pairs next to an even site `e` and two walks to a neighbour of the root. -/
theorem door_win {e w : V} (br : B r = 0) (pl : Plain A B) (ee : B e % 2 = 0) (er : e ≠ r)
    (ew : G.adj e w) (wr : G.adj w r) (ow : B w % 2 = 0) {a b : V} (ab : a ≠ b)
    (ha : 2 ≤ B a ∧ G.adj a e) (hb : 2 ≤ B b ∧ G.adj b e)
    (more : 1 ≤ A w ∨ (1 ≤ A e ∧ ∃ c, c ≠ a ∧ c ≠ b ∧ 2 ≤ B c ∧ G.adj c e) ∨
      (∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧ 2 ≤ B c ∧ 2 ≤ B d ∧ G.adj c e ∧ G.adj d e) ∨
      (∃ f c d, f ≠ e ∧ B f % 2 = 0 ∧ f ≠ r ∧ G.adj f w ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
        2 ≤ B c ∧ 2 ≤ B d ∧ G.adj c f ∧ G.adj d f)) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have pa := pl a ha.1
  have pb := pl b hb.1
  have ar : a ≠ r := fun q => by rw [q,br] at ha; omega
  have bR : b ≠ r := fun q => by rw [q,br] at hb; omega
  have wr' := adj_ne wr
  have ew' := adj_ne ew
  have ae := adj_ne ha.2
  have be := adj_ne hb.2
  rcases more with m | ⟨m,c,ca,cb,pc,hc⟩ | ⟨c,d,ca,cb,da,db,cd,pc,pd,hc,hd⟩ | ⟨f,c,d,fe,of,fr,fw,ca,cb,da,db,cd,pc,pd,hc,hd⟩
  · refine lanes_win (L0:=[(a,e,fun _ => False),(b,e,fun _ => False),(e,w,fun _ => False),(w,r,fun _ => False)])
      (L1:=[]) (.move ha.2 ar <| .move hb.2 bR <| .move ew er <| .move wr wr' .nil) .nil (fun v => B v / 2)
      (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind (splits := 24)
  · have p := pl c pc
    have cr : c ≠ r := fun q => by rw [q,br] at pc; omega
    refine lanes_win (L0:=[(a,e,fun _ => False),(b,e,fun _ => False),(c,e,fun _ => False),(e,w,fun _ => False),
        (e,w,fun _ => False),(w,r,fun _ => False)])
      (L1:=[]) (.move ha.2 ar <| .move hb.2 bR <| .move hc cr <| .move ew er <| .move ew er <| .move wr wr' .nil)
      .nil (fun v => B v / 2) (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind (splits := 24)
  · have p := pl c pc
    have p' := pl d pd
    have cr : c ≠ r := fun q => by rw [q,br] at pc; omega
    have dr : d ≠ r := fun q => by rw [q,br] at pd; omega
    refine lanes_win (L0:=[(a,e,fun _ => False),(b,e,fun _ => False),(c,e,fun _ => False),(d,e,fun _ => False),
        (e,w,fun _ => False),(e,w,fun _ => False),(w,r,fun _ => False)])
      (L1:=[]) (.move ha.2 ar <| .move hb.2 bR <| .move hc cr <| .move hd dr <| .move ew er <| .move ew er <|
        .move wr wr' .nil)
      .nil (fun v => B v / 2) (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind (splits := 24)
  · have p := pl c pc
    have p' := pl d pd
    have cr : c ≠ r := fun q => by rw [q,br] at pc; omega
    have dr : d ≠ r := fun q => by rw [q,br] at pd; omega
    refine lanes_win (L0:=[(a,e,fun _ => False),(b,e,fun _ => False),(c,f,fun _ => False),(d,f,fun _ => False),
        (e,w,fun _ => False),(f,w,fun _ => False),(w,r,fun _ => False)])
      (L1:=[]) (.move ha.2 ar <| .move hb.2 bR <| .move hc cr <| .move hd dr <| .move ew er <| .move fw fr <|
        .move wr wr' .nil)
      .nil (fun v => B v / 2) (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_
    have := adj_ne fw
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind (splits := 24)

/-- Two plain pairs next to a centre that is next to the root. -/
theorem near_win {e : V} (br : B r = 0) (pl : Plain A B) (ee : B e % 2 = 0) (er : G.adj e r) {a b : V} (ab : a ≠ b)
    (ha : 2 ≤ B a ∧ G.adj a e) (hb : 2 ≤ B b ∧ G.adj b e) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  have pa := pl a ha.1
  have pb := pl b hb.1
  have ar : a ≠ r := fun q => by rw [q,br] at ha; omega
  have bR : b ≠ r := fun q => by rw [q,br] at hb; omega
  have e' := adj_ne er
  refine lanes_win (L0:=[(a,e,fun _ => False),(b,e,fun _ => False),(e,r,fun _ => False)])
    (L1:=[]) (.move ha.2 ar <| .move hb.2 bR <| .move er e' .nil) .nil (fun v => B v / 2)
    (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun v vr => ?_
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  grind (splits := 24)

/-- Pick two members away from a given site. -/
theorem pick_two {S : V → Prop} (h : 3 ≤ sites G S) (q : V) : ∃ a b, S a ∧ S b ∧ a ≠ b ∧ a ≠ q ∧ b ≠ q := by
  obtain ⟨a,sa,aq⟩ := sites_two (G:=G) (p:=S) (by omega) q
  have d := sites_drop (G:=G) sa
  obtain ⟨b,⟨sb,ba⟩,bq⟩ := sites_two (G:=G) (p:=fun v => S v ∧ v ≠ a) (by omega) q
  exact ⟨a,b,sa,sb,ba.symm,aq,bq⟩

/-- Pick four members. -/
theorem pick_four {S : V → Prop} (h : 4 ≤ sites G S) : ∃ a b c d, S a ∧ S b ∧ S c ∧ S d ∧ a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
    d ≠ a ∧ d ≠ b ∧ c ≠ d := by
  obtain ⟨a,sa⟩ := sites_some (G:=G) (p:=S) (by omega)
  have d := sites_drop (G:=G) sa
  obtain ⟨b,⟨sb,ba⟩⟩ := sites_some (G:=G) (p:=fun v => S v ∧ v ≠ a) (by omega)
  have d' := sites_drop (G:=G) (p:=fun v => S v ∧ v ≠ a) (a:=b) ⟨sb,ba⟩
  obtain ⟨c,⟨⟨sc,ca⟩,cb⟩⟩ := sites_some (G:=G) (p:=fun v => (S v ∧ v ≠ a) ∧ v ≠ b) (by omega)
  have d'' := sites_drop (G:=G) (p:=fun v => (S v ∧ v ≠ a) ∧ v ≠ b) (a:=c) ⟨⟨sc,ca⟩,cb⟩
  obtain ⟨x,⟨⟨⟨sx,xa⟩,xb⟩,xc⟩⟩ := sites_some (G:=G) (p:=fun v => ((S v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) (by omega)
  exact ⟨a,b,c,x,sa,sb,sc,sx,ba.symm,ca,cb,xa,xb,xc.symm⟩

theorem sites_evens (B : Board V) : sites G (fun v => B v % 2 = 0) = evenCount G B := by
  classical
  unfold sites evenCount
  exact total_congr fun u _ => by by_cases h : B u % 2 = 0 <;> simp [h]

/-- With at most one pebble a site, mass and empty sites add up to the order. -/
theorem sites_empty (r : V) {A : Board V} (one : ∀ v, A v ≤ 1) : mass G A + sites G (fun v => A v = 0) = G.order := by
  classical
  have e : addBoard A (fun v => if A v = 0 then 1 else 0) = addBoard (ones r) (single r 1) := by
    funext v; have := one v; simp only [addBoard,ones,single]; split <;> split <;> omega
  have a := mass_add G A (fun v => if A v = 0 then 1 else 0)
  have b := mass_add G (ones r) (single r 1)
  rw [e,b,mass_single] at a
  have c : sites G (fun v => A v = 0) = mass G (fun v => if A v = 0 then 1 else 0) := by
    unfold sites mass; exact total_congr fun v _ => by by_cases h : A v = 0 <;> simp [h]
  have := mass_ones (G:=G) (r:=r)
  omega

/-- Plain pairs are counted by their sites. -/
theorem sites_pairs (pl : Plain A B) : sites G (fun v => 2 ≤ B v) = pairSum G B := by
  classical
  unfold sites pairSum
  refine total_congr fun v _ => ?_
  by_cases h : 2 ≤ B v
  · have := (pl v h).1; simp [h,this]
  · simp [h]; omega

/-- **Two centres with even doors do not lose.** -/
theorem SixLoss.no_doors {c : Connected G} (L : SixLoss G c r A B) (pl : Plain A B) {e f w w' : V}
    (C : TwoCentres G r B e f) (ew : G.adj e w) (wr : G.adj w r) (ow : B w % 2 = 0)
    (fw : G.adj f w') (wr' : G.adj w' r) (ow' : B w' % 2 = 0) : False := by
  classical
  have br := L.s.br
  have ar := L.s.ar
  have bad := L.s.bad
  let P : V → Prop := fun v => 2 ≤ B v
  let S : V → Prop := fun v => 2 ≤ B v ∧ G.adj v e
  let S' : V → Prop := fun v => 2 ≤ B v ∧ G.adj v f
  have six : sites G P = 6 := (sites_pairs pl).trans L.six
  have near : ∀ v, P v → S v ∨ S' v := by
    intro v h
    obtain ⟨y,a,ey⟩ := fill_needed L.s.up L.s.bad L.s.size h
    rcases C.only v y h a ey with q | q
    · subst q; exact .inl ⟨h,a⟩
    · subst q; exact .inr ⟨h,a⟩
  have le : sites G S ≤ 3 := by
    apply Classical.byContradiction; intro no
    obtain ⟨a,b,x,y,sa,sb,sx,sy,ab,xa,xb,ya,yb,xy⟩ := pick_four (G:=G) (S:=S) (by omega)
    exact bad (door_win br pl C.ee C.er ew wr ow ab sa sb
      (.inr (.inr (.inl ⟨x,y,xa,xb,ya,yb,xy,sx.1,sy.1,sx.2,sy.2⟩))))
  have le' : sites G S' ≤ 3 := by
    apply Classical.byContradiction; intro no
    obtain ⟨a,b,x,y,sa,sb,sx,sy,ab,xa,xb,ya,yb,xy⟩ := pick_four (G:=G) (S:=S') (by omega)
    exact bad (door_win br pl C.ef C.fr fw wr' ow' ab sa sb
      (.inr (.inr (.inl ⟨x,y,xa,xb,ya,yb,xy,sx.1,sy.1,sx.2,sy.2⟩))))
  have both := sites_mono (G:=G) (p:=P) (q:=fun v => S v ∨ S' v) near
  have sum := sites_or (G:=G) S S'
  have dis : ∀ y, S y → ¬ S' y := by
    intro y sy sy'
    have d := sites_drop (G:=G) (p:=S') (a:=y) sy'
    have m := sites_mono (G:=G) (p:=P) (q:=fun v => S v ∨ (S' v ∧ v ≠ y)) fun v h => by
      by_cases q : v = y
      · subst q; exact .inl sy
      · exact (near v h).elim .inl fun g => .inr ⟨g,q⟩
    have := sites_or (G:=G) S (fun v => S' v ∧ v ≠ y)
    omega
  have three : ∀ q, ∃ a b, S a ∧ S b ∧ a ≠ b ∧ a ≠ q ∧ b ≠ q := pick_two (G:=G) (by omega)
  have three' : ∀ q, ∃ a b, S' a ∧ S' b ∧ a ≠ b ∧ a ≠ q ∧ b ≠ q := pick_two (G:=G) (by omega)
  obtain ⟨a,b,sa,sb,ab,_,_⟩ := three r
  obtain ⟨a',b',sa',sb',ab',_,_⟩ := three' r
  have en : ¬ G.adj e r := fun q => bad (near_win br pl C.ee q ab sa sb)
  have fn : ¬ G.adj f r := fun q => bad (near_win br pl C.ef q ab' sa' sb')
  have ew' : e ≠ w' := fun q => en (q ▸ wr')
  have fw' : f ≠ w := fun q => fn (q ▸ wr)
  have ew0 := adj_ne ew
  have fw0 := adj_ne fw
  have wr0 := adj_ne wr
  have wr0' := adj_ne wr'
  have nw : w ≠ w' := by
    intro q; subst q
    exact bad (door_win br pl C.ee C.er ew wr ow ab sa sb (.inr (.inr (.inr
      ⟨f,a',b',C.ne.symm,C.ef,C.fr,fw,fun q => dis a sa (q ▸ sa'),fun q => dis b sb (q ▸ sa'),
        fun q => dis a sa (q ▸ sb'),fun q => dis b sb (q ▸ sb'),ab',sa'.1,sb'.1,sa'.2,sb'.2⟩))))
  -- the four even sites are empty in the root layer
  have third : ∀ {S : V → Prop} {a b : V}, 3 ≤ sites G S → S a → S b → a ≠ b → ∃ x, S x ∧ x ≠ a ∧ x ≠ b := by
    intro S a b h sa sb ab
    have d := sites_drop (G:=G) sa
    have d' := sites_drop (G:=G) (p:=fun v => S v ∧ v ≠ a) (a:=b) ⟨sb,ab.symm⟩
    obtain ⟨x,⟨sx,xa⟩,xb⟩ := sites_some (G:=G) (p:=fun v => (S v ∧ v ≠ a) ∧ v ≠ b) (by omega)
    exact ⟨x,sx,xa,xb⟩
  have aw : A w = 0 := Nat.eq_zero_of_not_pos fun q => bad (door_win br pl C.ee C.er ew wr ow ab sa sb (.inl q))
  have aw' : A w' = 0 := Nat.eq_zero_of_not_pos fun q =>
    bad (door_win br pl C.ef C.fr fw wr' ow' ab' sa' sb' (.inl q))
  have ae : A e = 0 := Nat.eq_zero_of_not_pos fun q => by
    obtain ⟨x,sx,xa,xb⟩ := third (S:=S) (by omega) sa sb ab
    exact bad (door_win br pl C.ee C.er ew wr ow ab sa sb (.inr (.inl ⟨q,x,xa,xb,sx.1,sx.2⟩)))
  have af : A f = 0 := Nat.eq_zero_of_not_pos fun q => by
    obtain ⟨x,sx,xa,xb⟩ := third (S:=S') (by omega) sa' sb' ab'
    exact bad (door_win br pl C.ef C.fr fw wr' ow' ab' sa' sb' (.inr (.inl ⟨q,x,xa,xb,sx.1,sx.2⟩)))
  -- the even sites are the root and these four
  have five : sites G (fun v => B v % 2 = 0) = 5 := (sites_evens B).trans L.five
  have rest : ∀ {Q : V → Prop} (n : Nat), sites G Q = n + 5 → Q r → Q e → Q f → Q w → Q w' →
      sites G (fun v => ((((Q v ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) ∧ v ≠ w') = n := by
    intro Q n h qr qe qf qw qw'
    have d1 := sites_drop (G:=G) qr
    have d2 := sites_drop (G:=G) (p:=fun v => Q v ∧ v ≠ r) (a:=e) ⟨qe,C.er⟩
    have d3 := sites_drop (G:=G) (p:=fun v => (Q v ∧ v ≠ r) ∧ v ≠ e) (a:=f) ⟨⟨qf,C.fr⟩,C.ne.symm⟩
    have d4 := sites_drop (G:=G) (p:=fun v => ((Q v ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) (a:=w)
      ⟨⟨⟨qw,wr0⟩,ew0.symm⟩,fw'.symm⟩
    have d5 := sites_drop (G:=G) (p:=fun v => (((Q v ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) (a:=w')
      ⟨⟨⟨⟨qw',wr0'⟩,ew'.symm⟩,fw0.symm⟩,nw.symm⟩
    omega
  have evens : ∀ v, B v % 2 = 0 → v = r ∨ v = e ∨ v = f ∨ v = w ∨ v = w' := by
    intro v h
    apply Classical.byContradiction; intro no
    have z := rest (Q:=fun v => B v % 2 = 0) 0 (by omega) (by show B r % 2 = 0; rw [br]) C.ee C.ef ow ow'
    have d := sites_drop (G:=G)
      (p:=fun v => ((((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) ∧ v ≠ w') (a:=v) (by grind)
    omega
  -- two holes are left
  have zeros : sites G (fun v => A v = 0) = 7 := by
    have := sites_empty (G:=G) r L.one; have := L.massA; omega
  have two := rest (Q:=fun v => A v = 0) 2 (by omega) ar ae af aw aw'
  obtain ⟨h,hh⟩ := sites_some (G:=G) (p:=_) (show 1 ≤ sites G _ from by rw [two]; omega)
  obtain ⟨h',hh',ne⟩ := sites_two (G:=G) (p:=_) (show 2 ≤ sites G _ from by rw [two]; omega) h
  have only : ∀ v, A v = 0 → v = r ∨ v = e ∨ v = f ∨ v = w ∨ v = w' ∨ v = h ∨ v = h' := by
    intro v z
    apply Classical.byContradiction; intro no
    have d := sites_drop (G:=G) (p:=fun v => ((((A v = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) ∧ v ≠ w') (a:=h) hh
    have d' := sites_drop (G:=G) (p:=fun v => (((((A v = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) ∧ v ≠ w') ∧ v ≠ h)
      (a:=h') ⟨hh',ne⟩
    have d'' := sites_drop (G:=G)
      (p:=fun v => ((((((A v = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) ∧ v ≠ w) ∧ v ≠ w') ∧ v ≠ h) ∧ v ≠ h') (a:=v) (by grind)
    omega
  have oh : B h % 2 = 1 := by have := evens h; grind
  have oh' : B h' % 2 = 1 := by have := evens h'; grind
  have full : ∀ v, v ≠ r → v ≠ e → v ≠ f → v ≠ w → v ≠ w' → v ≠ h → v ≠ h' → 1 ≤ A v ∧ B v % 2 = 1 := by
    intro v a1 a2 a3 a4 a5 a6 a7
    have := evens v; have := only v
    constructor <;> grind
  have ofPair : ∀ v, 2 ≤ B v → v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ w ∧ v ≠ w' ∧ v ≠ h ∧ v ≠ h' := by
    intro v pv
    have q := pl v pv
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro z <;> subst z
    · omega
    · have := C.ee; omega
    · have := C.ef; omega
    · omega
    · omega
    · have := hh; grind
    · have := hh'; grind
  have up : HasRootedUpper G r 1 G.order := by have := L.s.up; rwa [L.price] at this
  exact Duel.false (G:=G) (r:=r) (A:=A) (B:=B) (K:=⟨S,S',e,f,w,w',h,h'⟩)
    { up := up, bad := bad, wr := wr, wr' := wr', ew := ew, fw := fw, ee := C.ee, ef := C.ef, oh := oh, oh' := oh'
      ow := ow, ow' := ow', er := C.er, fr := C.fr, hr := by grind, hr' := by grind, ne := C.ne, nw := nw
      nh := ne.symm, ew' := ew', fw' := fw'
      full := fun v q => full v q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
      t := fun y q => ⟨ofPair y q.1,q.2,q.1⟩
      t' := fun y q => ⟨ofPair y q.1,q.2,q.1⟩
      dis := dis, three := three, three' := three' }
end Seven
#print axioms Seven.SixLoss.no_doors
