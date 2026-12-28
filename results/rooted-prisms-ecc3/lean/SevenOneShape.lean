import SevenOneFill

/-! # The shape that counting forces, when `f` is empty and `e` is not joined to the root
    `OneShape`: `A e = 0`, `A f = 1`, one bare near pair `tb`, two free holes `q1`, `q2` next to `g`; every other odd site is solid
    (only `y` may be free, and only if `A h = 1`); any other near pair is `t0 = (1,3)`.
    `shape_cut`: forced if `x0` or `y` cuts `f` from `h`. `shape_low`: forced if no near pair with a unit left reaches `h`; then all near pairs are bare. -/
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

open Classical in
theorem sites_less {P : V → Prop} {a : V} (pa : P a) : sites G P = sites G (fun v => P v ∧ v ≠ a) + 1 := by
  have h := sites_apart (G:=G) (p:=fun v => P v ∧ v ≠ a) (q:=fun v => v = a) fun v k => k.2
  rw [sites_eq a] at h
  rw [h]
  refine total_congr fun v _ => ?_
  by_cases pv : P v
  · rw [if_pos pv,if_pos (Classical.byContradiction fun n => n (.inl ⟨pv,fun q => n (.inr q)⟩))]
  · rw [if_neg pv,if_neg fun q => pv (q.elim (fun k => k.1) fun k => k ▸ pa)]

open Classical in
theorem sum_keep {F : V → Prop} {u : V → Nat} {t : V} (ft : F t) (ut : 1 ≤ u t) :
    total G.verts (fun v => if F v then u v else 0) + A t ≤ total G.verts (fun v => if F v then (if 1 ≤ u v then A v + u v else 0) else 0) := by
  have one : total G.verts (fun v => if v = t then A t else 0) = A t := total_ite_eq G.nodup (G.complete t) (A t)
  rw [← one,← total_add]
  refine total_le_total fun v _ => ?_
  by_cases fv : F v
  · rw [if_pos fv,if_pos fv]
    by_cases vt : v = t
    · rw [if_pos vt,vt,if_pos ut]; omega
    · rw [if_neg vt]
      by_cases uv : 1 ≤ u v
      · rw [if_pos uv]; omega
      · rw [if_neg uv]; omega
  · rw [if_neg fv,if_neg fv,if_neg fun q : v = t => fv (q.symm ▸ ft)]; exact Nat.le_refl _

namespace FarCtx
variable {c : Connected G} {e f g h : V}

structure OneShape (G : Graph V) (r : V) (A B : Board V) (e f g h x0 y t0 tb q1 q2 : V) : Prop where
  ae : A e = 0
  af : A f = 1
  nb : Ne G B e tb
  ab : A tb = 0
  apart : q1 ≠ q2
  g1 : G.adj q1 g
  g2 : G.adj q2 g
  low1 : ¬ G.adj q1 h
  low2 : ¬ G.adj q2 h
  solid : ∀ v, B v % 2 = 1 → v ≠ q1 → v ≠ q2 → v ≠ tb → v ≠ y → 1 ≤ A v
  solidy : A h = 0 → 1 ≤ A y
  others : ∀ t, Ne G B e t → t ≠ tb → t = t0 ∧ B t = 3 ∧ 1 ≤ A t
  feed : 2 ≤ A t0 + B t0 / 2

open Classical in
theorem shape_of (ctx : FarCtx G c r A B e f g h) {x0 y t0 : V} {D : Board V} (O : One G r B e f h x0 y) (bf0 : B f = 0) (L : Fill G r A B e f x0 t0 D)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (ae : A e = 0) (bare : ∀ t, Ne G B e t → 2 ≤ D t → A t = 0)
    {q1 q2 : V} (apart : q1 ≠ q2) (g1 : G.adj q1 g) (g2 : G.adj q2 g) (o1 : B q1 % 2 = 1) (o2 : B q2 % 2 = 1) (a1 : A q1 = 0) (a2 : A q2 = 0)
    (low1 : ¬ G.adj q1 h) (low2 : ¬ G.adj q2 h) : ∃ tb, OneShape G r A B e f g h x0 y t0 tb q1 q2 ∧ 2 ≤ D tb := by
  have D4 := ctx.fill_four O bf0 L w5
  obtain ⟨tb,nb,pb⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun t => D t / 2) (by omega)
  have db : 2 ≤ D tb := by omega
  have ab := bare tb nb db
  have eq := ctx.hole_eq
  rw [ae] at eq
  have ah := ctx.L.one h
  have af := ctx.L.one f
  have pg : ∀ {t q}, Ne G B e t → G.adj q g → q ≠ t := fun {t q} nt qg k => ctx.no_pair_g t nt.1 (k ▸ qg)
  have ty : ∀ {t}, Ne G B e t → t ≠ y := fun {t} nt k => by have := nt.1; rw [k,O.by1] at this; omega
  have oy : B y % 2 = 1 := by rw [O.by1]
  have h1 : Hole A B q1 := ⟨by rw [a1],o1⟩
  have h2 : Hole A B q2 := ⟨by rw [a2],o2⟩
  have hb : Hole A B tb := ⟨by rw [ab],ctx.near_odd bf0 nb⟩
  have y1 : q1 ≠ y := fun k => low1 (k ▸ O.yh)
  have y2 : q2 ≠ y := fun k => low2 (k ▸ O.yh)
  have b1 := pg nb g1
  have b2 := pg nb g2
  have yb := (ty nb).symm
  have hy : A h = 1 → Hole A B y := fun k => ⟨by rw [(ctx.csite_free O.hr k (O.yh) oy).1],oy⟩
  have af1 : A f = 1 := by
    by_cases k : A h = 1
    · have := sites_ge_four (G:=G) apart b1 y1 b2 y2 yb.symm h1 h2 hb (hy k); omega
    · have := sites_ge_three (G:=G) apart b1 b2 h1 h2 hb; omega
  have nohole : ∀ v, B v % 2 = 1 → v ≠ q1 → v ≠ q2 → v ≠ tb → (v ≠ y ∨ A h = 0) → 1 ≤ A v := fun v ov n1 n2 n3 n4 =>
    Classical.byContradiction fun no => by
      have hv : Hole A B v := ⟨by omega,ov⟩
      by_cases k : A h = 1
      · have vy : v ≠ y := n4.resolve_right (by omega)
        have five := sites_less (G:=G) (P:=Hole A B) hv
        have := sites_ge_four (G:=G) (P:=fun u => Hole A B u ∧ u ≠ v) apart b1 y1 b2 y2 yb.symm ⟨h1,n1.symm⟩ ⟨h2,n2.symm⟩ ⟨hb,n3.symm⟩ ⟨hy k,vy.symm⟩
        omega
      · have := sites_ge_four (G:=G) apart b1 n1.symm b2 n2.symm n3.symm h1 h2 hb hv; omega
  have others : ∀ t, Ne G B e t → t ≠ tb → t = t0 ∧ B t = 3 ∧ 1 ≤ A t := fun t nt nb' => by
    have ot := ctx.near_odd bf0 nt
    have s := nohole t ot (pg nt g1).symm (pg nt g2).symm nb' (.inl (ty nt))
    have nd : ¬ 2 ≤ D t := fun k => by have := bare t nt k; omega
    have t1 : t = t0 := Classical.byContradiction fun n => nd (by
      rw [L.rest t (fun q => O.a0.2.1 (q ▸ nt.2)) (fun q => by have := nt.1; rw [q,bf0] at this; omega) n]; exact nt.1)
    refine ⟨t1,?_,s⟩
    have := nt.1; have := L.dt; rw [← t1] at this; omega
  refine ⟨tb,⟨ae,af1,nb,ab,apart,g1,g2,low1,low2,fun v ov n1 n2 n3 n4 => nohole v ov n1 n2 n3 (.inl n4),
    fun k => nohole y oy y1.symm y2.symm yb (.inr k),others,?_⟩,db⟩
  by_cases k : t0 = tb
  · have := L.dt; rw [k] at this ⊢; omega
  · obtain ⟨_,b3,a3⟩ := others t0 L.tn k; omega

open Classical in
theorem near_after (ctx : FarCtx G c r A B e f g h) {D : Board V} {t t' : V} (d4 : 4 ≤ total G.verts (fun v => if Ne G B e v then D v / 2 else 0)) :
    2 ≤ total G.verts (fun v => if Ne G B e v then D v / 2 - single t 1 v - single t' 1 v else 0) := by
  have k := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => D v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  have k' := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => D v / 2 - single t 1 v) (W:=single t' 1) (x:=t') (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  omega

open Classical in
/-- With a cut `z` between `f` and `h`, `f` and a near pair pay two units into `g`; so `A e = 0` and every near pair with a unit left is bare. -/
theorem cut_bare (ctx : FarCtx G c r A B e f g h) {x0 y t0 : V} {D : Board V} (O : One G r B e f h x0 y) (bf0 : B f = 0) (L : Fill G r A B e f x0 t0 D)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e)
    (reach : ∀ k, k ≠ f → Way G (fun v => B v % 2 = 1 ∧ v ≠ k) g f) {s : V} (ns : Ne G B e s) (ps : 2 ≤ D s) : A e = 0 ∧ A s = 0 := by
  have D4 := ctx.fill_four O bf0 L w5
  have nz : ∀ {v w}, Ne G B e v → B w = 0 → v ≠ w := fun {v w} hv hw q => by have := hv.1; rw [q,hw] at this; omega
  have k1 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => D v / 2) (W:=single s 1) (x:=s) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  obtain ⟨t,nt,pt⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => D v / 2 - single s 1 v) (by omega)
  have k2 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => D v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  have tf : t ≠ f := nz nt bf0
  apply Classical.byContradiction; intro no
  obtain ⟨k,kf,kt⟩ := cut_of_no_flow (G:=G) (S:=fun v => B v % 2 = 1) (w:=g) tf.symm ctx.gf.symm (nz nt ctx.bg0) fun m madj mstop mhit mbal => by
    have law := door_load L.loss (L.zero r ctx.C.fr.symm ctx.L.s.br) ctx.C.er ctx.eg ctx.gr (F:=Ne G B e) (fun v hv => ⟨hv.2,nz hv ctx.bg0⟩)
      (sup:=addBoard (single f 1) (single t 1)) (Pass:=fun v => B v % 2 = 1 ∧ v ≠ f ∧ v ≠ t) (fun v => by
        by_cases vf : v = f
        · rw [vf,L.df]; simp only [addBoard,single,if_true,if_neg tf.symm]; omega
        · by_cases vt : v = t
          · simp only [addBoard,single,if_neg vf,if_pos vt]; rw [vt]; omega
          · simp only [addBoard,single,if_neg vf,if_neg vt]; omega) (fun v k => by rw [L.odd v]; exact k.1) madj mstop mhit mbal
    have keep := sum_keep (G:=G) (A:=A) (F:=Ne G B e) (u:=fun v => D v / 2 - addBoard (single f 1) (single t 1) v) (t:=s) ns (by
      simp only [addBoard,single,if_neg (nz ns bf0)]
      by_cases st : s = t
      · rw [if_pos st]; simp only [single,if_pos st.symm] at pt; rw [st]; omega
      · rw [if_neg st]; omega)
    have same : total G.verts (fun v => if Ne G B e v then D v / 2 - single t 1 v else 0) =
        total G.verts (fun v => if Ne G B e v then D v / 2 - addBoard (single f 1) (single t 1) v else 0) := tot_eq _ _ fun v hv => by
      simp only [addBoard,single,if_neg (nz hv bf0),Nat.zero_add]
    exact no ⟨by omega,by omega⟩
  by_cases q : k = f
  · obtain ⟨z,_,_,w⟩ := ctx.near_to_g O bf0 w5 noe nt
    exact kt (fun p => tf (p.symm.trans q)) (w.mono fun v j => ⟨j.1,fun p => by have := j.1; rw [p,q,bf0] at this; omega⟩)
  · exact kf q (reach k q)

open Classical in
/-- **A cut between `f` and `h` forces the shape.** -/
theorem shape_cut (ctx : FarCtx G c r A B e f g h) {x0 y t0 z : V} {D : Board V} (O : One G r B e f h x0 y) (bf0 : B f = 0) (L : Fill G r A B e f x0 t0 D)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e)
    (zf : z ≠ f) (cut : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h f) :
    ∃ tb q1 q2, OneShape G r A B e f g h x0 y t0 tb q1 q2 ∧ 2 ≤ D tb := by
  have br := ctx.L.s.br
  have D4 := ctx.fill_four O bf0 L w5
  have reach : ∀ k, k ≠ f → Way G (fun v => B v % 2 = 1 ∧ v ≠ z ∧ v ≠ k) g f := fun k kf =>
    (ctx.gate_f noe zf kf).resolve_right fun w => cut (w.mono fun _ j => ⟨j.1,j.2.1⟩)
  have entry : ∀ k, k ≠ f → ∃ q, G.adj q g ∧ B q % 2 = 1 ∧ q ≠ k ∧ A q = 0 ∧ ¬ G.adj q h := fun k kf => by
    obtain ⟨q,qg,hq⟩ := way_last_adj (reach k kf)
    rcases hq with hq | ⟨⟨oq,qz,qk⟩,w⟩
    · exact (ctx.nfg (hq ▸ qg)).elim
    · refine ⟨q,qg,oq,qk,Nat.eq_zero_of_not_pos fun aq => ?_,fun qh => cut (way_join (w.mono fun _ j => ⟨j.1,j.2.1⟩) ⟨oq,qz⟩ (.edge qh))⟩
      have qf : f ≠ q := fun j => by rw [← j,bf0] at oq; omega
      have qe : q ≠ e := fun j => by rw [j,ctx.be0] at oq; omega
      refine unit_to_hub_door L.loss (L.zero r ctx.C.fr.symm br) ctx.C.er ctx.eg ctx.gr qg aq (by rw [L.odd q]; exact oq) qe qf (by rw [L.df]; exact Nat.le_refl _) ctx.C.ne.symm
        (w.mono fun v j => ⟨by rw [L.odd v]; exact j.1,fun i => by have := j.1; rw [i,ctx.be0] at this; omega⟩) (F:=fun t => Ne G B e t ∧ 2 ≤ D t)
        (fun t ht => ⟨ht.2,ht.1.2,fun i => by have := ht.1.1; rw [i,ctx.bg0] at this; omega,fun i => ctx.no_pair_g t ht.1.1 (i ▸ qg),
          fun i => by have := ht.1.1; rw [i,bf0] at this; omega⟩) ?_
      refine Nat.le_trans D4 (Nat.le_trans (total_le_total fun t _ => ?_) (Nat.le_add_left _ _))
      by_cases ht : Ne G B e t
      · have tf : t ≠ f := fun i => by have := ht.1; rw [i,bf0] at this; omega
        rw [if_pos ht]
        by_cases d : 2 ≤ D t
        · rw [if_pos ⟨ht,d⟩,if_neg tf]; omega
        · omega
      · rw [if_neg ht]; exact Nat.zero_le _
  have bare : ∀ s, Ne G B e s → 2 ≤ D s → A e = 0 ∧ A s = 0 := fun s ns ps =>
    ctx.cut_bare O bf0 L w5 noe (fun k kf => (reach k kf).mono fun _ j => ⟨j.1,j.2.2⟩) ns ps
  obtain ⟨s,ns,ps⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun t => D t / 2) (by omega)
  obtain ⟨q1,g1,o1,_,a1,l1⟩ := entry e ctx.C.ne
  have q1f : q1 ≠ f := fun j => by rw [j,bf0] at o1; omega
  obtain ⟨q2,g2,o2,n2,a2,l2⟩ := entry q1 q1f
  obtain ⟨tb,S⟩ := ctx.shape_of O bf0 L w5 (bare s ns (by omega)).1 (fun t nt pt => (bare t nt pt).2) n2.symm g1 g2 o1 o2 a1 a2 l1 l2
  exact ⟨tb,q1,q2,S⟩

open Classical in
/-- **If no near pair with a unit left reaches `h`, the shape is forced too, and every near pair is bare.** -/
theorem shape_low (ctx : FarCtx G c r A B e f g h) {x0 y t0 : V} {D : Board V} (O : One G r B e f h x0 y) (bf0 : B f = 0) (L : Fill G r A B e f x0 t0 D)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e)
    (low : ∀ t, Ne G B e t → 2 ≤ D t → ¬ Way G (fun v => B v % 2 = 1) h t) :
    (∃ tb q1 q2, OneShape G r A B e f g h x0 y t0 tb q1 q2 ∧ 2 ≤ D tb) ∧ ∀ t, Ne G B e t → A t = 0 := by
  have br := ctx.L.s.br
  have D4 := ctx.fill_four O bf0 L w5
  have nz : ∀ {v w}, Ne G B e v → B w = 0 → v ≠ w := fun {v w} hv hw q => by have := hv.1; rw [q,hw] at this; omega
  have reach : ∀ {t}, Ne G B e t → 2 ≤ D t → ∀ k, k ≠ t → Way G (fun v => B v % 2 = 1 ∧ v ≠ k) g t := fun {t} nt pt k kt =>
    (ctx.gate_t noe (ctx.near_odd bf0 nt) (ctx.one_nr w5 nt.1 (ctx.near_odd bf0 nt)) kt (nz nt bf0)).resolve_right
      fun w => low t nt pt (w.mono fun _ j => j.1)
  have DB : ∀ t, Ne G B e t → D t ≤ B t := fun t nt => by
    by_cases t1 : t = t0
    · rw [t1,L.dt]; omega
    · rw [L.rest t (fun q => O.a0.2.1 (q ▸ nt.2)) (nz nt bf0) t1]; exact Nat.le_refl _
  have bare : ∀ s, Ne G B e s → A e = 0 ∧ A s = 0 := fun s ns => by
    have k1 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => D v / 2) (W:=single s 1) (x:=s) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
    obtain ⟨t,nt,pt⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => D v / 2 - single s 1 v) (by omega)
    have k2 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => D v / 2 - single s 1 v) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
    obtain ⟨t',nt',pt'⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => D v / 2 - single s 1 v - single t 1 v) (by omega)
    let sup : V → Nat := addBoard (single t 1) (single t' 1)
    have hsup : ∀ v, sup v ≤ B v / 2 := fun v => by
      by_cases v1 : v = t
      · by_cases v2 : v = t'
        · simp only [sup,addBoard,single,if_pos v1,if_pos v2]
          simp only [single,if_pos (v2.symm.trans v1)] at pt'; have := DB t' nt'; rw [v2]; omega
        · simp only [sup,addBoard,single,if_pos v1,if_neg v2]; have := nt.1; rw [v1]; omega
      · by_cases v2 : v = t'
        · simp only [sup,addBoard,single,if_neg v1,if_pos v2]; have := nt'.1; rw [v2]; omega
        · simp only [sup,addBoard,single,if_neg v1,if_neg v2]; omega
    apply Classical.byContradiction; intro no
    rcases vertex_menger_supply (G:=G) sup (fun v => B v % 2 = 1) (fun v => v = g) 2
        (fun v hv => by simp only [sup,addBoard,single]; rw [hv,if_neg (nz nt ctx.bg0).symm,if_neg (nz nt' ctx.bg0).symm]) with ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRw,hRnw,hlt⟩
    · have inw : into G m g = 2 := by
        have eq : total G.verts (fun v => if v = g then into G m g else 0) = 2 := by
          rw [← mhit]; exact total_congr fun v _ => by by_cases h : v = g <;> simp [h]
        rwa [total_ite_eq G.nodup (G.complete g)] at eq
      have law := door_load ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr (F:=Ne G B e) (fun v hv => ⟨hv.2,nz hv ctx.bg0⟩) hsup (fun _ k => k) madj (mstop g rfl) inw mbal
      have keep := sum_keep (G:=G) (A:=A) (F:=Ne G B e) (u:=fun v => B v / 2 - sup v) (t:=s) ns (by
        have := DB s ns; have := ns.1
        by_cases s1 : s = t
        · simp only [single,if_pos s1.symm] at pt
          by_cases s2 : s = t'
          · simp only [single,if_pos s2.symm,if_pos (s2.symm.trans s1)] at pt'
            simp only [sup,addBoard,single,if_pos s1,if_pos s2]; rw [← s2] at pt'; omega
          · simp only [sup,addBoard,single,if_pos s1,if_neg s2]; rw [← s1] at pt; omega
        · by_cases s2 : s = t'
          · simp only [single,if_pos s2.symm] at pt'
            simp only [sup,addBoard,single,if_neg s1,if_pos s2]; rw [← s2] at pt'; omega
          · simp only [sup,addBoard,single,if_neg s1,if_neg s2]; omega)
      have j1 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
      have j2 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2 - single t 1 v) (W:=single t' 1) (x:=t') (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
      have same : total G.verts (fun v => if Ne G B e v then B v / 2 - single t 1 v - single t' 1 v else 0) =
          total G.verts (fun v => if Ne G B e v then B v / 2 - sup v else 0) := tot_eq _ _ fun v hv => by simp only [sup,addBoard]; omega
      exact no ⟨by omega,by omega⟩
    · let q : V → Nat := fun a => total G.verts (fun v => if ¬ R v then single a 1 v else 0)
      have q1 : ∀ a, ¬ R a → 1 ≤ q a := fun a ha => by
        have := le_total_of_mem (f:=fun v => if ¬ R v then single a 1 v else 0) (G.complete a)
        rw [if_pos ha] at this
        have s1 : single a 1 a = 1 := if_pos rfl
        rw [s1] at this; exact this
      have qs : total G.verts (fun v => if ¬ R v then sup v else 0) = q t + q t' := by
        simp only [q]; rw [← total_add]
        refine total_congr fun v _ => ?_
        by_cases rv : R v
        · simp only [rv,not_true_eq_false,if_false]
        · simp only [rv,not_false_eq_true,if_true]; rfl
      rw [qs] at hlt
      have Rg : ¬ R g := fun k => hRw g k rfl
      have out : ∀ {u k}, Ne G B e u → 2 ≤ D u → R u → k ≠ u → ∃ z, (¬ R z ∧ B z % 2 = 1 ∧ ∃ v, R v ∧ G.adj v z) ∧ z ≠ k := fun {u k} nu pu ru ku => by
        obtain ⟨z,a,b,v,rv,vz⟩ := way_exit Rg ru (reach nu pu k ku)
        rcases b with b | b
        · exact (hRnw v z rv vz b).elim
        · exact ⟨z,⟨a,b.1,v,rv,vz⟩,b.2⟩
      by_cases rt : R t
      · obtain ⟨z1,h1,_⟩ := out nt (by omega) rt (nz nt ctx.be0).symm
        obtain ⟨z2,h2,n2⟩ := out nt (by omega) rt fun k : z1 = t => h1.1 (k ▸ rt)
        have := card_two (G:=G) (A:=fun w => ¬ R w ∧ B w % 2 = 1 ∧ ∃ u, R u ∧ G.adj u w) n2.symm h1 h2; omega
      · have := q1 t rt
        by_cases rt' : R t'
        · obtain ⟨z1,h1,_⟩ := out nt' (by omega) rt' (nz nt' ctx.be0).symm
          have := card_one (G:=G) (A:=fun w => ¬ R w ∧ B w % 2 = 1 ∧ ∃ u, R u ∧ G.adj u w) h1; omega
        · have := q1 t' rt'; omega
  obtain ⟨s,ns,ps⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun t => D t / 2) (by omega)
  have ps2 : 2 ≤ D s := by omega
  have os := ctx.near_odd bf0 ns
  have entry : ∀ k, k ≠ s → ∃ q, G.adj q g ∧ B q % 2 = 1 ∧ q ≠ k ∧ A q = 0 ∧ ¬ G.adj q h ∧ q ≠ s := fun k ks => by
    obtain ⟨q,qg,hq⟩ := way_last_adj (reach ns ps2 k ks)
    have qs : q ≠ s := fun j => ctx.no_pair_g s ns.1 (j ▸ qg)
    rcases hq with hq | ⟨⟨oq,qk⟩,w⟩
    · exact (qs hq).elim
    · have w' := w.mono (T:=fun v => B v % 2 = 1) fun _ j => j.1
      refine ⟨q,qg,oq,qk,Nat.eq_zero_of_not_pos fun aq => ?_,fun qh => low s ns ps2 (way_join w' oq (.edge qh)),qs⟩
      refine ctx.no_solid_g_way ns.1 os qg aq oq ?_ w'
      have j1 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (W:=single s 1) (x:=s) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
      refine Nat.le_trans (by omega : 4 ≤ total G.verts (fun v => if Ne G B e v then B v / 2 - single s 1 v else 0)) (total_le_total fun v _ => ?_)
      by_cases hv : Ne G B e v
      · rw [if_pos hv,if_pos (show 2 ≤ B v ∧ G.adj v e from hv)]
        by_cases vs : v = s
        · simp only [single,if_pos vs]; omega
        · simp only [single,if_neg vs]; omega
      · rw [if_neg hv]; exact Nat.zero_le _
  obtain ⟨q1,g1,o1,_,a1,l1,s1⟩ := entry e (nz ns ctx.be0).symm
  obtain ⟨q2,g2,o2,n2,a2,l2,_⟩ := entry q1 s1
  obtain ⟨tb,S⟩ := ctx.shape_of O bf0 L w5 (bare s ns).1 (fun t nt _ => (bare t nt).2) n2.symm g1 g2 o1 o2 a1 a2 l1 l2
  exact ⟨⟨tb,q1,q2,S⟩,fun t nt => (bare t nt).2⟩
end FarCtx
end Seven
#print axioms Seven.FarCtx.shape_of
#print axioms Seven.FarCtx.shape_cut
#print axioms Seven.FarCtx.shape_low
