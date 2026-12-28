import SevenOneShape

/-! # The end of weight one: a few pushes in the forced shape
    `end_door`: `A h = 1`. One root-layer pebble `t0 → f → x0` overloads `y`.
    `end_two_ways`: `x0` reaches `h` without `y`. `end_f_way`: `f` reaches `h` without `y`, and all near pairs are bare.
    `end_open`: `x0` reaches `g` without `tb`. `end_block`: `tb` lies on every odd walk from `x0` to `g`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- One root-layer pebble goes `t0 → f → x0`; the pair `t0` pays with what it has. -/
theorem feed_root (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {t0 f x0 : V} (tf : G.adj t0 f) (fx : G.adj f x0) (tx : t0 ≠ x0)
    (at1 : A t0 ≤ 1) (af : 1 ≤ A f) (cap : 2 ≤ A t0 + B t0 / 2) :
    ∃ A' B' : Board V, ¬ Solves (Cart G K2Graph) (two A' B') (r,0) ∧ A' x0 = A x0 + 1 ∧ (∀ v, v ≠ t0 → v ≠ f → v ≠ x0 → A' v = A v) ∧
      (∀ v, v ≠ t0 → B' v = B v) ∧ B t0 + 2 * A t0 ≤ B' t0 + 4 ∧ ∀ v, B' v % 2 = B v % 2 := by
  have tf' : t0 ≠ f := adj_ne tf
  have fx' : f ≠ x0 := adj_ne fx
  obtain ⟨A1,B1,l1,a1,o1,b1,o2,p1⟩ : ∃ A1 B1 : Board V, ¬ Solves (Cart G K2Graph) (two A1 B1) (r,0) ∧ 2 ≤ A1 t0 ∧ (∀ v, v ≠ t0 → A1 v = A v) ∧
      B t0 + 2 * A t0 ≤ B1 t0 + 4 ∧ (∀ v, v ≠ t0 → B1 v = B v) ∧ ∀ v, B1 v % 2 = B v % 2 := by
    by_cases a : A t0 = 1
    · refine ⟨addBoard A (single t0 1),less B t0 2,fun s => bad (lift1 (by omega) s),?_,fun v n => ?_,?_,fun v n => ?_,fun v => ?_⟩
      · simp only [addBoard,single,if_true]; omega
      · simp only [addBoard,single,if_neg n,Nat.add_zero]
      · simp only [less,if_true]; omega
      · simp only [less,if_neg n]
      · by_cases n : v = t0
        · subst n; simp only [less,if_true]; omega
        · simp only [less,if_neg n]
    · refine ⟨addBoard (addBoard A (single t0 1)) (single t0 1),less (less B t0 2) t0 2,
        fun s => bad (lift1 (by omega) (lift1 (by simp only [less,if_true]; omega) s)),?_,fun v n => ?_,?_,fun v n => ?_,fun v => ?_⟩
      · simp only [addBoard,single,if_true]; omega
      · simp only [addBoard,single,if_neg n,Nat.add_zero]
      · simp only [less,if_true]; omega
      · simp only [less,if_neg n]
      · by_cases n : v = t0
        · subst n; simp only [less,if_true]; omega
        · simp only [less,if_neg n]
  have a2 : 2 ≤ hop A1 t0 f f := by simp only [hop,if_neg tf'.symm,if_true]; rw [o1 f tf'.symm]; omega
  refine ⟨hop (hop A1 t0 f) f x0,B1,fun s => l1 (hop0 tf a1 (hop0 fx a2 s)),?_,fun v n1 n2 n3 => ?_,o2,b1,p1⟩
  · simp only [hop,if_neg fx'.symm,if_neg tx.symm,if_true]; rw [o1 x0 tx.symm]
  · simp only [hop,if_neg n1,if_neg n2,if_neg n3]; exact o1 v n1

/-- The first site next to `g` on a walk to `g`. -/
theorem first_entry {S : V → Prop} {g : V} : ∀ {x}, ¬ G.adj x g → Way G S g x → ∃ q, G.adj q g ∧ S q ∧ Way G (fun v => S v ∧ ¬ G.adj v g) q x := by
  intro x nx w
  induction w with
  | edge h => exact (nx h).elim
  | @step a b h sb _ ih =>
    by_cases bg : G.adj b g
    · exact ⟨b,bg,sb,.edge h⟩
    · obtain ⟨q,qg,sq,w⟩ := ih bg
      exact ⟨q,qg,sq,.step h ⟨sb,bg⟩ w⟩

/-- Two sites with a common cut are joined through it. -/
theorem common_site {S : V → Prop} {a b g z : V} (wa : Way G S g a) (wb : Way G S g b) (na : ¬ Way G (fun v => S v ∧ v ≠ z) g a)
    (nb : ¬ Way G (fun v => S v ∧ v ≠ z) g b) : Way G S b a := by
  have sz : S z := Classical.byContradiction fun n => na (wa.mono fun v k => ⟨k,fun q => n (q ▸ k)⟩)
  have za : Way G S z a := (FarCtx.meet_at z wa).elim (fun q => (na q).elim) fun q => q.mono fun _ k => k.1
  have zb : Way G S z b := (FarCtx.meet_at z wb).elim (fun q => (nb q).elim) fun q => q.mono fun _ k => k.1
  exact way_join za sz zb.rev

theorem near_one {y h x : V} (px : 2 ≤ B x) (xy : G.adj x y) (xh : x ≠ h) : A x + B x / 2 ≤ nearby G A B y h := by
  classical
  unfold nearby
  have k := le_total_of_mem (f:=fun t => if 2 ≤ B t ∧ G.adj t y ∧ t ≠ h then A t + B t / 2 else 0) (G.complete x)
  rw [if_pos ⟨px,xy,xh⟩] at k
  exact Nat.le_trans k (Nat.le_of_eq (total_congr fun t _ => FarCtx.ite_any _ _ _ _))

namespace FarCtx
variable {c : Connected G} {e f g h : V}

/-- What the end steps use about the sites. -/
structure Sites (B : Board V) (r e f g h x0 y t0 : V) : Prop where
  yx : y ≠ x0
  yf : y ≠ f
  yt : y ≠ t0
  yh : y ≠ h
  yr : y ≠ r
  yg : y ≠ g
  hx : h ≠ x0
  hf : h ≠ f
  ht : h ≠ t0
  rx : r ≠ x0
  rt : r ≠ t0
  xf : x0 ≠ f
  xg : x0 ≠ g

theorem sites_of (ctx : FarCtx G c r A B e f g h) {x0 y t0 : V} (O : One G r B e f h x0 y) (nt : Ne G B e t0) : Sites B r e f g h x0 y t0 := by
  have off : ∀ {x z : V}, B x ≠ B z → x ≠ z := fun k q => k (q ▸ rfl)
  have b0 := O.b0; have b1 := O.by1; have bh := ctx.bh0; have bg := ctx.bg0; have br := ctx.L.s.br; have t2 := nt.1
  exact ⟨off (by omega),fun q => by have := ctx.C.ef; rw [← q] at this; omega,off (by omega),off (by omega),off (by omega),off (by omega),off (by omega),ctx.hf_ne,off (by omega),
    off (by omega),off (by omega),adj_ne O.xf,off (by omega)⟩

theorem x0_solid (ctx : FarCtx G c r A B e f g h) {x0 y t0 tb q1 q2 : V} (O : One G r B e f h x0 y) (S : OneShape G r A B e f g h x0 y t0 tb q1 q2) : 1 ≤ A x0 := by
  have b0 := O.b0
  have np : ∀ {q}, G.adj q g → x0 ≠ q := fun qg k => ctx.no_pair_g x0 (by omega) (k ▸ qg)
  exact S.solid x0 (by omega) (np S.g1) (np S.g2) (fun k => O.a0.2.1 (k ▸ S.nb.2)) fun k => by have := O.by1; rw [k] at b0; omega

theorem end_door (ctx : FarCtx G c r A B e f g h) {x0 y t0 tb q1 q2 : V} (O : One G r B e f h x0 y) (nt : Ne G B e t0) (tf : G.adj t0 f)
    (S : OneShape G r A B e f g h x0 y t0 tb q1 q2) (ah : A h = 1) : False := by
  have N := ctx.sites_of O nt
  have b0 := O.b0
  have ax := ctx.x0_solid O S
  obtain ⟨A',B',l,ax',ao,bo,_,_⟩ := feed_root ctx.L.s.bad tf (G.symm O.xf) (fun k => O.a0.2.1 (k ▸ nt.2)) (ctx.L.one t0) (by rw [S.af]; exact Nat.le_refl _) S.feed
  have xt : x0 ≠ t0 := fun k => O.a0.2.1 (k ▸ nt.2)
  have law := load_law l (by rw [bo r N.rt]; exact ctx.L.s.br) N.yr O.yh O.hr
  have near := near_one (G:=G) (A:=A') (B:=B') (y:=y) (h:=h) (x:=x0) (by rw [bo x0 xt]; omega) O.xy N.hx.symm
  rw [ao h N.ht N.hf N.hx,bo y N.yt,O.by1,ah] at law
  rw [ax',bo x0 xt] at near
  omega

open Classical in
/-- `x0` reaches `h` without `y`. -/
theorem end_two_ways (ctx : FarCtx G c r A B e f g h) {x0 y t0 tb q1 q2 : V} (O : One G r B e f h x0 y) (nt : Ne G B e t0) (tf : G.adj t0 f)
    (S : OneShape G r A B e f g h x0 y t0 tb q1 q2) (ah : A h = 0) (w : Way G (fun v => B v % 2 = 1 ∧ v ≠ y) h x0) : False := by
  have N := ctx.sites_of O nt
  have b0 := O.b0
  have ax := ctx.x0_solid O S
  have ay := S.solidy ah
  have xt : x0 ≠ t0 := fun k => O.a0.2.1 (k ▸ nt.2)
  obtain ⟨A',B',l,ax',ao,bo,_,par⟩ := feed_root ctx.L.s.bad tf (G.symm O.xf) xt.symm (ctx.L.one t0) (by rw [S.af]; exact Nat.le_refl _) S.feed
  obtain ⟨q,qh,hq⟩ := way_last_adj w
  rcases hq with hq | ⟨⟨oq,qy⟩,wq⟩
  · exact ctx.no_pair_h x0 (by omega) (hq ▸ qh)
  · have np : ∀ {t}, 2 ≤ B t → q ≠ t := fun {t} pt k => ctx.no_pair_h t pt (k ▸ qh)
    have aq := S.solid q oq (fun k => S.low1 (k ▸ qh)) (fun k => S.low2 (k ▸ qh)) (np S.nb.1) qy
    have qx := np (t:=x0) (by omega)
    have qt := np nt.1
    have qf : q ≠ f := fun k => ctx.nfh_of_hr O.hr (k ▸ qh)
    have qh' := adj_ne qh
    have qr : q ≠ r := fun k => by rw [k,ctx.L.s.br] at oq; omega
    have nr : ¬ (B r % 2 = 1 ∧ r ≠ y) := fun k => by have := k.1; rw [ctx.L.s.br] at this; omega
    obtain ⟨P,hP,l1⟩ := push1 l (fun v k => by have := par v; have := k.1; omega) nr qx.symm N.rx.symm (by rw [bo x0 xt]; omega) wq
    have bq : 2 ≤ sent B' x0 q P q := by simp only [sent,if_neg qx,if_true]; rw [bo q qt]; omega
    have l2 : ¬ Solves (Cart G K2Graph) (two (addBoard A' (single q 1)) (less (sent B' x0 q P) q 2)) (r,0) := fun s => l1 (lift1 bq s)
    have a2 : 2 ≤ addBoard A' (single q 1) q := by simp only [addBoard,single,if_true]; rw [ao q qt qf qx]; omega
    have l3 := fun s => l2 (hop0 qh a2 s)
    have a3 : 2 ≤ hop (addBoard A' (single q 1)) q h x0 := by simp only [hop,if_neg qx.symm,if_neg N.hx.symm,addBoard,single]; omega
    have l4 := fun s => l3 (hop0 O.xy a3 s)
    have ny : ¬ P y := fun k => (hP y k).1.2 rfl
    have nPr : ¬ P r := fun k => nr (hP r k).1
    have law := load_law l4 (by
      simp only [less,if_neg qr.symm,sent,if_neg N.rx,if_neg nPr]; rw [bo r N.rt]; exact ctx.L.s.br) N.yr O.yh O.hr
    have e1 : hop (hop (addBoard A' (single q 1)) q h) x0 y y = A y + 1 := by
      simp only [hop,if_neg N.yx,if_true,if_neg qy.symm,if_neg N.yh,addBoard,single]; rw [ao y N.yt N.yf N.yx]
    have e2 : 1 ≤ hop (hop (addBoard A' (single q 1)) q h) x0 y h := by
      simp only [hop,if_neg N.hx,if_neg N.yh.symm,if_neg qh'.symm,if_true]; omega
    have e3 : less (sent B' x0 q P) q 2 y = 1 := by simp only [less,if_neg qy.symm,sent,if_neg N.yx,if_neg ny]; rw [bo y N.yt]; exact O.by1
    rw [e1,e3] at law
    omega

open Classical in
/-- `f` reaches `h` without `y`, and the near pair next to `f` can pay two units. -/
theorem end_f_way (ctx : FarCtx G c r A B e f g h) {x0 y t0 tb q1 q2 : V} (O : One G r B e f h x0 y) (nt : Ne G B e t0) (tf : G.adj t0 f) (bf0 : B f = 0)
    (S : OneShape G r A B e f g h x0 y t0 tb q1 q2) (big : 4 ≤ B t0) (ah : A h = 0) (w : Way G (fun v => B v % 2 = 1 ∧ v ≠ y) h f) : False := by
  have N := ctx.sites_of O nt
  have b0 := O.b0
  have ax := ctx.x0_solid O S
  have ay := S.solidy ah
  have xt : x0 ≠ t0 := fun k => O.a0.2.1 (k ▸ nt.2)
  have tf' : t0 ≠ f := adj_ne tf
  have ot := ctx.near_odd bf0 nt
  let C : Board V := hop (hop B t0 f) t0 f
  have Cf : C f = 2 := by simp only [C,hop,if_neg tf'.symm,if_true]; omega
  have Ct : C t0 = B t0 - 4 := by simp only [C,hop,if_true]; omega
  have Co : ∀ v, v ≠ t0 → v ≠ f → C v = B v := fun v a b => by simp only [C,hop,if_neg a,if_neg b]
  have l : ¬ Solves (Cart G K2Graph) (two A C) (r,0) := fun s => ctx.L.s.bad (hop1 tf nt.1 (hop1 tf (by simp only [hop,if_true]; omega) s))
  obtain ⟨q,qh,hq⟩ := way_last_adj w
  rcases hq with hq | ⟨⟨oq,qy⟩,wq⟩
  · exact ctx.nfh_of_hr O.hr (hq ▸ qh)
  · have np : ∀ {t}, 2 ≤ B t → q ≠ t := fun {t} pt k => ctx.no_pair_h t pt (k ▸ qh)
    have aq := S.solid q oq (fun k => S.low1 (k ▸ qh)) (fun k => S.low2 (k ▸ qh)) (np S.nb.1) qy
    have qx := np (t:=x0) (by omega)
    have qt := np nt.1
    have qf : q ≠ f := fun k => ctx.nfh_of_hr O.hr (k ▸ qh)
    have qh' := adj_ne qh
    have qr : q ≠ r := fun k => by rw [k,ctx.L.s.br] at oq; omega
    have nr : ¬ (B r % 2 = 1 ∧ r ≠ y) := fun k => by have := k.1; rw [ctx.L.s.br] at this; omega
    obtain ⟨P,hP,l1⟩ := push1 l (fun v k => by
      by_cases vt : v = t0
      · rw [vt,Ct]; omega
      · have := k.1; rw [Co v vt fun i => by rw [i,bf0] at this; omega]; omega) nr qf.symm ctx.C.fr (by rw [Cf]; exact Nat.le_refl _) wq
    have bq : 2 ≤ sent C f q P q := by simp only [sent,if_neg qf,if_true]; rw [Co q qt qf]; omega
    have l2 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single q 1)) (less (sent C f q P) q 2)) (r,0) := fun s => l1 (lift1 bq s)
    have a2 : 2 ≤ addBoard A (single q 1) q := by simp only [addBoard,single,if_true]; omega
    have l3 := fun s => l2 (hop0 qh a2 s)
    have ny : ¬ P y := fun k => (hP y k).1.2 rfl
    have nPr : ¬ P r := fun k => nr (hP r k).1
    have law := load_law l3 (by
      simp only [less,if_neg qr.symm,sent,if_neg ctx.C.fr.symm,if_neg nPr]; rw [Co r N.rt ctx.C.fr.symm]; exact ctx.L.s.br) N.yr O.yh O.hr
    have e1 : hop (addBoard A (single q 1)) q h y = A y := by
      simp only [hop,if_neg qy.symm,if_neg N.yh,addBoard,single,Nat.add_zero]
    have e2 : 1 ≤ hop (addBoard A (single q 1)) q h h := by simp only [hop,if_neg qh'.symm,if_true]; omega
    have e3 : less (sent C f q P) q 2 y = 1 := by simp only [less,if_neg qy.symm,sent,if_neg N.yf,if_neg ny]; rw [Co y N.yt N.yf]; exact O.by1
    have e4 : 2 ≤ less (sent C f q P) q 2 x0 := by
      simp only [less,if_neg qx.symm,sent,if_neg N.xf]; rw [Co x0 xt N.xf]; split <;> omega
    have e5 : hop (addBoard A (single q 1)) q h x0 = A x0 := by simp only [hop,if_neg qx.symm,if_neg N.hx.symm,addBoard,single,Nat.add_zero]
    have near := near_one (G:=G) (A:=hop (addBoard A (single q 1)) q h) (B:=less (sent C f q P) q 2) (y:=y) (h:=h) (x:=x0) e4 O.xy N.hx.symm
    rw [e5] at near
    rw [e1,e3] at law
    omega

open Classical in
/-- `x0` reaches `g` without `tb`: both layers meet at the entry, and four units are left. -/
theorem end_open (ctx : FarCtx G c r A B e f g h) {x0 y t0 tb q1 q2 : V} (O : One G r B e f h x0 y) (nt : Ne G B e t0) (bf0 : B f = 0)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e)
    (S : OneShape G r A B e f g h x0 y t0 tb q1 q2) (ah : A h = 0) (w : Way G (fun v => B v % 2 = 1 ∧ v ≠ tb) g x0) : False := by
  have N := ctx.sites_of O nt
  have b0 := O.b0
  have br := ctx.L.s.br
  have ax := ctx.x0_solid O S
  have nb := S.nb
  have xb : x0 ≠ tb := fun k => O.a0.2.1 (k ▸ nb.2)
  have w0 : Way G (fun v => B v % 2 = 1) g x0 := w.mono fun _ k => k.1
  obtain ⟨_,_,_,wb'⟩ := ctx.near_to_g O bf0 w5 noe nb
  have wb : Way G (fun v => B v % 2 = 1) g tb := wb'.mono fun _ k => k.1
  have nz : ∀ {v w}, Ne G B e v → B w = 0 → v ≠ w := fun {v w} hv hw q => by have := hv.1; rw [q,hw] at this; omega
  have drop := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (W:=single tb 1) (x:=tb) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  -- `x0` and `tb` are joined by odd sites
  have join : Way G (fun v => B v % 2 = 1) x0 tb := by
    have rem4 : 4 ≤ total G.verts (fun v => if Ne G B e v then B v / 2 - addBoard (single x0 1) (single tb 1) v else 0) := by
      have k' : total G.verts (fun v => if Ne G B e v then B v / 2 - single tb 1 v else 0) =
          total G.verts (fun v => if Ne G B e v then B v / 2 - addBoard (single x0 1) (single tb 1) v else 0) := tot_eq _ _ fun v hv => by
        have vx : v ≠ x0 := fun q => O.a0.2.1 (q ▸ hv.2)
        simp only [addBoard,single,if_neg vx,Nat.zero_add]
      omega
    obtain ⟨z,z0,zb⟩ := ctx.door_cut (w:=g) (.inl rfl) xb O.a0.1 nb.1 rem4
    have zb' : z ≠ tb := fun q => z0 (fun i => xb (i.symm.trans q)) (q ▸ w)
    by_cases zx : z = x0
    · subst zx
      exact (meet_at z wb).elim (fun q => (zb zb' q).elim) fun q => q.mono fun _ k => k.1
    · exact (common_site w0 wb (z0 zx) (zb zb')).rev
  obtain ⟨q,qg,⟨oq,qb⟩,wq⟩ := first_entry (ctx.no_pair_g x0 (by omega)) w
  have qx : q ≠ x0 := fun k => ctx.no_pair_g x0 (by omega) (k ▸ qg)
  have qr : q ≠ r := fun k => by rw [k,br] at oq; omega
  have qg' := adj_ne qg
  have qe : q ≠ e := fun k => by rw [k,ctx.be0] at oq; omega
  -- root layer: `x0` to `q`
  have l0 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single x0 1)) (less B x0 2)) (r,0) := fun s => ctx.L.s.bad (lift1 (by omega) s)
  obtain ⟨P,hP,l1⟩ := push0 l0 (fun v k => by
    have := S.solid v k.1.1 (fun i => k.2 (i ▸ S.g1)) (fun i => k.2 (i ▸ S.g2)) k.1.2
    have a1 : 1 ≤ A v := by
      by_cases vy : v = y
      · rw [vy]; exact S.solidy ah
      · exact this vy
    simp only [addBoard]; omega) (fun k => by have := k.1.1; rw [br] at this; omega) qx.symm N.rx.symm (by simp only [addBoard,single,if_true]; omega) wq
  -- donor layer: `tb` to `q`
  have wqb : Way G (fun v => B v % 2 = 1) q tb := way_join join (by omega) (wq.mono fun _ k => k.1.1)
  obtain ⟨P1,hP1,l2⟩ := push1 l1 (S:=fun v => B v % 2 = 1) (fun v k => by
    by_cases vx : v = x0
    · subst vx; simp only [less,if_true]; omega
    · simp only [less,if_neg vx]; omega) (fun k => by rw [br] at k; omega) qb.symm (nz nb br) (by simp only [less,if_neg xb.symm]; exact nb.1) wqb
  have bq : 2 ≤ sent (less B x0 2) tb q P1 q := by simp only [sent,if_neg qb,if_true,less,if_neg qx]; omega
  have l3 := fun s => l2 (lift1 bq s)
  have a3 : 2 ≤ addBoard (sent (addBoard A (single x0 1)) x0 q P) (single q 1) q := by simp only [addBoard,sent,single,if_neg qx,if_true]; omega
  have l4 := fun s => l3 (hop0 qg a3 s)
  have nPr : ¬ P1 r := fun k => by have := (hP1 r k).1; rw [br] at this; omega
  have law := load_law l4 (by simp only [less,if_neg qr.symm,sent,if_neg (nz nb br).symm,if_neg nPr,if_neg N.rx]; exact br) ctx.C.er ctx.eg ctx.gr
  have g1 : 1 ≤ hop (addBoard (sent (addBoard A (single x0 1)) x0 q P) (single q 1)) q g g := by simp only [hop,if_neg qg'.symm,if_true]; omega
  have near : 4 ≤ nearby G (hop (addBoard (sent (addBoard A (single x0 1)) x0 q P) (single q 1)) q g) (less (sent (less B x0 2) tb q P1) q 2) e g := by
    refine Nat.le_trans (by omega : 4 ≤ total G.verts (fun v => if Ne G B e v then B v / 2 - single tb 1 v else 0)) ?_
    unfold nearby
    refine total_le_total fun v _ => ?_
    by_cases hv : Ne G B e v
    · rw [if_pos hv]
      have vq : v ≠ q := fun k => ctx.no_pair_g v hv.1 (k ▸ qg)
      have vx : v ≠ x0 := fun k => O.a0.2.1 (k ▸ hv.2)
      have ov := ctx.near_odd bf0 hv
      have p2 := hv.1
      have low : B v / 2 - single tb 1 v ≤ less (sent (less B x0 2) tb q P1) q 2 v / 2 := by
        by_cases vb : v = tb
        · simp only [less,if_neg vq,sent,if_pos vb,if_neg vx,single]; omega
        · simp only [less,if_neg vq,sent,if_neg vb,if_neg vx,single]; split <;> omega
      by_cases big : 2 ≤ less (sent (less B x0 2) tb q P1) q 2 v
      · rw [if_pos ⟨big,hv.2,nz hv ctx.bg0⟩]; omega
      · omega
    · rw [if_neg hv]; exact Nat.zero_le _
  omega

open Classical in
/-- `tb` lies on every odd walk from `x0` to `g`. -/
theorem end_block (ctx : FarCtx G c r A B e f g h) {x0 y t0 tb q1 q2 : V} (O : One G r B e f h x0 y) (nt : Ne G B e t0) (tf : G.adj t0 f) (bf0 : B f = 0)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e)
    (S : OneShape G r A B e f g h x0 y t0 tb q1 q2) (ah : A h = 0) (no : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ tb) g x0)
    (w : Way G (fun v => B v % 2 = 1 ∧ v ≠ y) g x0) : False := by
  have N := ctx.sites_of O nt
  have b0 := O.b0
  have br := ctx.L.s.br
  have ax := ctx.x0_solid O S
  have ay := S.solidy ah
  have nb := S.nb
  have xb : x0 ≠ tb := fun k => O.a0.2.1 (k ▸ nb.2)
  have xt : x0 ≠ t0 := fun k => O.a0.2.1 (k ▸ nt.2)
  have nz : ∀ {v w}, Ne G B e v → B w = 0 → v ≠ w := fun {v w} hv hw q => by have := hv.1; rw [q,hw] at this; omega
  have yb : y ≠ tb := fun k => by have := nb.1; rw [← k,O.by1] at this; omega
  -- a walk of solid sites between `x0` and `tb`
  let U : V → Prop := fun v => ((B v % 2 = 1 ∧ v ≠ y) ∧ ¬ G.adj v g) ∧ ¬ v = tb
  have wU : Way G U x0 tb := by
    obtain ⟨q,qg,⟨oq,qy⟩,wq⟩ := first_entry (ctx.no_pair_g x0 (by omega)) w
    have qb : q ≠ tb := fun k => ctx.no_pair_g tb nb.1 (k ▸ qg)
    rcases meet_at tb wq with k | k
    · exact (no (way_join (k.mono fun _ j => ⟨j.1.1.1,j.2⟩) ⟨oq,qb⟩ (.edge qg))).elim
    · exact k.rev
  have solidU : ∀ v, U v → 1 ≤ A v := fun v k => S.solid v k.1.1.1 (fun i => k.1.2 (i ▸ S.g1)) (fun i => k.1.2 (i ▸ S.g2)) k.2 k.1.1.2
  have nUr : ¬ U r := fun k => by have := k.1.1.1; rw [br] at this; omega
  obtain ⟨A',B',l,ax',ao,bo,pay,par⟩ := feed_root ctx.L.s.bad tf (G.symm O.xf) xt.symm (ctx.L.one t0) (by rw [S.af]; exact Nat.le_refl _) S.feed
  have only : t0 = tb → 5 ≤ B tb / 2 := fun k => by
    have same : total G.verts (fun v => if Ne G B e v then B v / 2 else 0) ≤ total G.verts (fun v => if v = tb then B tb / 2 else 0) :=
      total_le_total fun v _ => by
        by_cases hv : Ne G B e v
        · by_cases vb : v = tb
          · rw [if_pos hv,if_pos vb,vb]; exact Nat.le_refl _
          · exact (vb ((S.others v hv vb).1.trans k)).elim
        · rw [if_neg hv]; exact Nat.zero_le _
    rw [total_ite_eq G.nodup (G.complete tb)] at same; omega
  by_cases tt : t0 = tb
  · -- one near pair: two root-layer pebbles and one donor pebble reach `x0`
    have five := only tt
    have ab := S.ab
    rw [tt] at pay ao bo
    rw [ab] at pay
    have m1 : 2 ≤ B' tb := by omega
    have l1 := fun s => l (lift1 (v:=tb) m1 s)
    have m2 : 2 ≤ less B' tb 2 tb := by simp only [less,if_true]; omega
    have l2 := fun s => l1 (lift1 m2 s)
    let A2 : Board V := addBoard (addBoard A' (single tb 1)) (single tb 1)
    let B2 : Board V := less (less B' tb 2) tb 2
    have l2' : ¬ Solves (Cart G K2Graph) (two A2 B2) (r,0) := l2
    have A2o : ∀ v, v ≠ tb → A2 v = A' v := fun v k => by simp only [A2,addBoard,single,if_neg k,Nat.add_zero]
    have B2o : ∀ v, v ≠ tb → B2 v = B v := fun v k => by simp only [B2,less,if_neg k]; exact bo v k
    have uf : ∀ v, U v → v ≠ f := fun v k q => by have := k.1.1.1; rw [q,bf0] at this; omega
    obtain ⟨P,hP,l3⟩ := push0 l2' (S:=U) (fun v k => by
      rw [A2o v k.2]
      by_cases vx : v = x0
      · rw [vx,ax']; omega
      · rw [ao v k.2 (uf v k) vx]; exact solidU v k) nUr xb.symm (nz nb br) (by simp only [A2,addBoard,single,if_true]; omega) wU
    obtain ⟨P1,hP1,l4⟩ := push1 l3 (S:=U) (fun v k => by rw [B2o v k.2]; have := k.1.1.1; omega) nUr xb.symm (nz nb br)
      (by simp only [B2,less,if_true]; omega) wU
    have nPr : ¬ P1 r := fun k => nUr (hP1 r k).1
    have law := load_law l4 (by simp only [sent,if_neg (nz nb br).symm,if_neg N.rx,if_neg nPr]; rw [B2o r (nz nb br).symm]; exact br) N.yr O.yh O.hr
    have ny : ¬ P y := fun k => (hP y k).1.1.1.2 rfl
    have ny1 : ¬ P1 y := fun k => (hP1 y k).1.1.1.2 rfl
    have e1 : sent A2 tb x0 P y = A y := by simp only [sent,if_neg yb,if_neg N.yx,if_neg ny]; rw [A2o y yb,ao y yb N.yf N.yx]
    have e2 : sent B2 tb x0 P1 y = 1 := by simp only [sent,if_neg yb,if_neg N.yx,if_neg ny1]; rw [B2o y yb]; exact O.by1
    have e3 : sent A2 tb x0 P x0 = A x0 + 2 := by simp only [sent,if_neg xb,if_true]; rw [A2o x0 xb,ax']
    have e4 : sent B2 tb x0 P1 x0 = 4 := by simp only [sent,if_neg xb,if_true]; rw [B2o x0 xb,b0]
    have near := near_one (G:=G) (A:=sent A2 tb x0 P) (B:=sent B2 tb x0 P1) (y:=y) (h:=h) (x:=x0) (by rw [e4]; omega) O.xy N.hx.symm
    rw [e3,e4] at near
    rw [e1,e2] at law
    omega
  · -- two near pairs: `y` sends two donor pebbles to `h`, and `tb` sends one straight to `g`
    have four : 4 ≤ B tb / 2 := by
      obtain ⟨_,b3,_⟩ := S.others t0 nt tt
      have same : total G.verts (fun v => if Ne G B e v then B v / 2 else 0) ≤
          total G.verts (fun v => (if v = tb then B tb / 2 else 0) + if v = t0 then 1 else 0) := total_le_total fun v _ => by
        by_cases hv : Ne G B e v
        · by_cases vb : v = tb
          · rw [if_pos hv,if_pos vb,vb]; omega
          · have k := (S.others v hv vb).1
            rw [if_pos hv,if_neg vb,if_pos k,k,b3]; omega
        · rw [if_neg hv]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete tb),total_ite_eq G.nodup (G.complete t0)] at same; omega
    have bt : tb ≠ t0 := fun k => tt k.symm
    have pos : ∀ v, B v % 2 = 1 → 1 ≤ B' v := fun v k => by have := par v; omega
    -- the walk `x0 … tb`, with every site joined to `x0`
    have wU' := wU.keep
    obtain ⟨P,hP,l1⟩ := push1 l (S:=fun v => U v ∧ Way G U x0 v) (fun v k => pos v k.1.1.1.1) (fun k => nUr k.1) xb.symm (nz nb br)
      (by rw [bo tb bt]; omega) wU'
    -- the walk `tb … g` stays away from them
    let T : V → Prop := fun v => (B v % 2 = 1 ∧ v ≠ tb) ∧ ¬ (v = x0 ∨ Way G (fun u => B u % 2 = 1 ∧ u ≠ tb) v x0)
    have wT : Way G T g tb := by
      obtain ⟨_,_,_,wb'⟩ := ctx.near_to_g O bf0 w5 noe nb
      have wb : Way G (fun v => B v % 2 = 1) g tb := wb'.mono fun _ k => k.1
      refine wb.simple.keep.mono fun v k => ⟨k.1,fun q => ?_⟩
      rcases q with q | q
      · exact no (q ▸ k.2)
      · exact no (way_join q k.1 k.2)
    have Tx : ¬ T x0 := fun k => k.2 (.inl rfl)
    have Ty : ¬ T y := fun k => k.2 (.inr (.edge O.xy))
    have TP : ∀ v, T v → ¬ P v := fun v k p => k.2 (.inr ((hP v p).1.2.rev.mono fun _ j => ⟨j.1.1.1,j.2⟩))
    have nTr : ¬ T r := fun k => by have := k.1.1; rw [br] at this; omega
    have gb : tb ≠ g := nz nb ctx.bg0
    obtain ⟨P1,hP1,l2⟩ := push1 l1 (S:=T) (fun v k => by
      have vx : v ≠ x0 := fun i => Tx (i ▸ k)
      simp only [sent,if_neg k.1.2,if_neg vx,if_neg (TP v k)]; exact pos v k.1.1) nTr gb (nz nb br)
      (by simp only [sent,if_true]; rw [bo tb bt]; omega) wT
    have nPy : ¬ P y := fun k => (hP y k).1.1.1.1.2 rfl
    have n1 : ∀ {v}, ¬ T v → ¬ P1 v := fun n k => n (hP1 _ k).1
    let C : Board V := sent (sent B' tb x0 P) tb g P1
    have Cx : C x0 = 4 := by simp only [C,sent,if_neg xb,if_neg N.xg,if_neg (n1 Tx),if_true]; rw [bo x0 xt,b0]
    have Cy : C y = 1 := by simp only [C,sent,if_neg yb,if_neg N.yg,if_neg (n1 Ty),if_neg N.yx,if_neg nPy]; rw [bo y N.yt]; exact O.by1
    have Cg : 1 ≤ C g := by simp only [C,sent,if_neg gb.symm,if_true]; omega
    have Cb : 4 ≤ C tb := by simp only [C,sent,if_true]; rw [bo tb bt]; omega
    -- the hops at `x0`, `y`, `h`
    have a1 : 2 ≤ A' x0 := by omega
    have l3 := fun s => l2 (hop0 O.xy a1 s)
    have l4 := fun s => l3 (hop1 O.xy (B:=C) (by omega) s)
    have m5 : 2 ≤ hop C x0 y x0 := by simp only [hop,if_true]; omega
    have l5 := fun s => l4 (hop1 O.xy m5 s)
    have a6 : 2 ≤ hop A' x0 y y := by simp only [hop,if_neg N.yx,if_true]; rw [ao y N.yt N.yf N.yx]; omega
    have l6 := fun s => l5 (cross_down a6 s)
    let E : Board V := addBoard (hop (hop C x0 y) x0 y) (single y 1)
    have Ey : E y = 4 := by simp only [E,addBoard,hop,single,if_neg N.yx,if_true]; omega
    have l7 := fun s => l6 (hop1 O.yh (B:=E) (by omega) s)
    have m8 : 2 ≤ hop E y h y := by simp only [hop,if_true]; omega
    have l8 := fun s => l7 (hop1 O.yh m8 s)
    have bh : tb ≠ h := nz nb ctx.bh0
    have Eo : ∀ v, v ≠ x0 → v ≠ y → v ≠ h → hop (hop E y h) y h v = C v := fun v i j k => by
      simp only [E,addBoard,hop,single,if_neg i,if_neg j,if_neg k,Nat.add_zero]
    refine finish_two l8 ctx.C.er ctx.eg ctx.gr O.hr ctx.he_ne.symm ctx.hg_ne.symm (F:=fun v => v = tb)
      (fun v k => by subst k; exact ⟨nb.2,gb,nz nb br,bh⟩) ?_ (by rw [Eo g N.xg.symm N.yg.symm ctx.hg_ne.symm]; exact Cg)
      (by simp only [hop,if_neg N.yh.symm,if_true]; omega)
    refine Nat.le_trans ?_ (le_total_of_mem (G.complete tb))
    rw [if_pos rfl,Eo tb xb.symm yb.symm bh]; omega

open Classical in
/-- **Weight one with `f` empty and `e` not joined to the root is no loss.** -/
theorem one_empty (ctx : FarCtx G c r A B e f g h) {x0 y : V} (O : One G r B e f h x0 y)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e) (bf0 : B f = 0) : False := by
  obtain ⟨t0,D,L⟩ := ctx.fill_exists O bf0
  have x0f : x0 ≠ f := adj_ne O.xf
  have yf : y ≠ f := fun q => by have := O.by1; rw [q,bf0] at this; omega
  have ox : B x0 % 2 = 1 := by rw [O.b0]
  have oy : B y % 2 = 1 := by rw [O.by1]
  have xy' : x0 ≠ y := adj_ne O.xy
  by_cases hy : Way G (fun v => B v % 2 = 1 ∧ v ≠ y) h f
  · by_cases hx : Way G (fun v => B v % 2 = 1 ∧ v ≠ x0) h f
    · have free : ∀ z, z ≠ f → Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h f := fun z zf => by
        by_cases z1 : z = x0
        · exact z1 ▸ hx
        · by_cases z2 : z = y
          · exact z2 ▸ hy
          · exact .step (G.symm O.xf) ⟨ox,fun q => z1 q.symm⟩ (.step O.xy ⟨oy,fun q => z2 q.symm⟩ (.edge O.yh))
      by_cases ex : ∃ t, Ne G B e t ∧ 2 ≤ D t ∧ Way G (fun v => B v % 2 = 1) h t
      · obtain ⟨t,nt,pt,th⟩ := ex
        exact ctx.one_high O bf0 L w5 noe free nt pt th
      · obtain ⟨⟨tb,q1,q2,S,db⟩,bare⟩ := ctx.shape_low O bf0 L w5 noe fun t nt pt th => ex ⟨t,nt,pt,th⟩
        have ah := ctx.L.one h
        by_cases a1 : A h = 1
        · exact ctx.end_door O L.tn L.tf S a1
        · have t1 : t0 = tb := Classical.byContradiction fun k => by have := (S.others t0 L.tn k).2.2; have := bare t0 L.tn; omega
          refine ctx.end_f_way O L.tn L.tf bf0 S ?_ (by omega) hy
          have := L.dt; rw [← t1] at db; omega
    · obtain ⟨tb,q1,q2,S,db⟩ := ctx.shape_cut O bf0 L w5 noe x0f hx
      have ah := ctx.L.one h
      by_cases a1 : A h = 1
      · exact ctx.end_door O L.tn L.tf S a1
      · refine ctx.end_two_ways O L.tn L.tf S (by omega) ?_
        rcases meet_at x0 hy.rev with q | q
        · exact (hx (q.rev.mono fun _ k => ⟨k.1.1,k.2⟩)).elim
        · exact q.rev.mono fun _ k => k.1
  · obtain ⟨tb,q1,q2,S,db⟩ := ctx.shape_cut O bf0 L w5 noe yf hy
    have ah := ctx.L.one h
    by_cases a1 : A h = 1
    · exact ctx.end_door O L.tn L.tf S a1
    · have a0 : A h = 0 := by omega
      by_cases op : Way G (fun v => B v % 2 = 1 ∧ v ≠ tb) g x0
      · exact ctx.end_open O L.tn bf0 w5 noe S a0 op
      · refine ctx.end_block O L.tn L.tf bf0 w5 noe S a0 op ?_
        exact (ctx.gate_t noe ox (ctx.one_nr w5 O.a0.1 ox) xy'.symm x0f).resolve_right fun q => hy (.step (G.symm O.xf) ⟨ox,xy'⟩ q)
end FarCtx
end Seven
#print axioms Seven.FarCtx.end_door
#print axioms Seven.FarCtx.end_two_ways
#print axioms Seven.FarCtx.end_f_way
#print axioms Seven.FarCtx.end_open
#print axioms Seven.FarCtx.end_block
#print axioms Seven.FarCtx.one_empty
