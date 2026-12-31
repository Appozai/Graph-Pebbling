import SevenTwoJoined
import SevenCan

/-! # Weight two, `e` joined to the root: hole count, cuts and gate counts
    `jo_few`: at most `2 + A e` holes are joined to the root.
    `near_cut`: one site cuts each pair next to `e` off the root, `g` and `h`.
    `gate_one`, `gate_two`: what the six gates say about such a cut. -/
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

/-- Holes joined to the root. -/
abbrev Jh (G : Graph V) (r : V) (A B : Board V) : V → Prop := fun v => (B v % 2 = 1 ∧ Way G (Ov B) r v) ∧ A v = 0

/-- Three sites that share two units. -/
theorem at_three {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {d : ∀ v : V, Decidable (v = a ∨ v = b ∨ v = c)} {i : V → Nat} {k : Nat}
    (sum : total G.verts (fun v => @ite Nat (v = a ∨ v = b ∨ v = c) (d v) (i v) 0) = k) : i a + i b + i c = k := by
  have s : total G.verts (fun v => ((if v = a then i a else 0) + if v = b then i b else 0) + if v = c then i c else 0) = k := by
    refine Eq.trans (total_congr fun v _ => ?_) sum
    by_cases va : v = a
    · subst va; simp only [true_or,if_true,if_neg ab,if_neg ac]; omega
    · by_cases vb : v = b
      · subst vb; simp only [true_or,or_true,if_true,if_neg va,if_neg bc]; omega
      · by_cases vc : v = c
        · subst vc; simp only [or_true,if_true,if_neg va,if_neg vb]; omega
        · simp only [va,vb,vc,or_self,if_false]
  rw [total_add,total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b),total_ite_eq G.nodup (G.complete c)] at s
  exact s

/-- The first odd neighbour of the root on a walk to the root. -/
theorem first_q {S : V → Prop} {a : V} (w : Way G S r a) (na : ¬ G.adj a r) : ∃ q, S q ∧ G.adj q r ∧ Way G (fun v => S v ∧ ¬ G.adj v r) q a := by
  rcases first_hole (Z:=fun v => G.adj v r) w with p | ⟨q,sq,qr,p,_⟩
  · obtain ⟨u,ur,hu⟩ := way_last_adj p
    rcases hu with hu | ⟨su,_⟩
    · exact (na (hu ▸ ur)).elim
    · exact (su.2 ur).elim
  · exact ⟨q,sq,qr,p⟩

namespace FarCtx
variable {c : Connected G} {e f g h x1 x2 y : V}

/-- Both away units at `x1`. -/
theorem pair_up (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) :
    ∃ B1 : Board V, ¬ Solves (Cart G K2Graph) (two A B1) (r,0) ∧ 4 ≤ B1 x1 ∧ ∀ v, v ≠ x1 → v ≠ x2 → v ≠ y → B1 v = B v := by
  rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
  · exact ⟨B,ctx.L.s.bad,by omega,fun _ _ _ _ => rfl⟩
  · obtain ⟨B1,l1,_,d1,_,s1⟩ := push_unit ctx.L.s.bad (S:=fun v => v = y) (fun v k => by rw [k,T.by1]) ctx.L.s.br n.symm T.a2.1 (.step T.y2 rfl (.edge (G.symm T.y1)))
    exact ⟨B1,l1,by omega,fun v a b c => s1 v b a c⟩

open Classical in
/-- **If `f` holds a root-layer pebble, a hole other than `y` lies apart from the root.** Otherwise one unit of `x1` and one of `e` meet at `h` in the root layer. -/
theorem extra_hole (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (J : Jo G r B e f g h x1 y) (af : A f = 1) : ∃ v, B v % 2 = 1 ∧ ¬ Way G (Ov B) r v ∧ A v = 0 ∧ (A h = 1 → v ≠ y) := by
  apply Classical.byContradiction; intro no
  have sol : ∀ v, B v % 2 = 1 → ¬ Way G (Ov B) r v → (A h = 1 → v ≠ y) → 1 ≤ A v := fun v o n k =>
    Nat.pos_of_ne_zero fun z => no ⟨v,o,n,z,k⟩
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have L1 := ctx.lane_sites T.odd1
  have L2 := ctx.lane_sites T.odd2
  have n1 := ctx.away_nr T w4
  have ny := ctx.y_nr T w4
  have ar := ctx.L.s.ar
  have ah1 := ctx.L.one h
  have a1 : 1 ≤ A x1 := sol x1 T.odd1 n1 fun _ => yx1.symm
  have Fh : Way G (fun v => (Md B y v ∧ Way G (Md B y) h v) ∧ Way G (Md B y) f v) h f := (Way.keep2 J.fh.keep).mono fun v k => ⟨k.1,k.2.mono fun _ j => j.1⟩
  have nFr : ∀ {v}, B v % 2 = 1 → Way G (Md B y) f v → ¬ Way G (Ov B) r v := fun o q w => ctx.no_f_R (jn_join (fun _ m => m.1) w o q)
  by_cases ah : A h = 1
  · have p1 := T.a1.1
    have e1 : single x1 1 x1 = 1 := if_pos rfl
    refine win_rooted ctx.L.s.bad (w:=single x1 1) (fun v => ?_) (s:=x1) (by omega) L1.2.2.2.2 (S:=fun v => 1 ≤ A v) (fun v k => by omega) (by omega)
      (way_join (way_join (.edge T.f1) (by omega) (Fh.mono fun v k => sol v k.1.1.1 (nFr k.1.1.1 k.2) fun _ => k.1.1.2)) (by omega) (.edge T.hr))
    by_cases v1 : v = x1
    · rw [v1,e1]; omega
    · have : single x1 1 v = 0 := if_neg v1
      omega
  · have ah0 : A h = 0 := by omega
    obtain ⟨B1,l1,b1,o1⟩ := ctx.pair_up T
    have near1 : 4 ≤ total G.verts (fun t => if Ne G B e t then B1 t / 2 else 0) :=
      Nat.le_trans (Nat.le_of_eq w4.symm) (near_left0 fun v k => by rw [o1 v (NN k).2.1 (NN k).2.2.1 (NN k).1]; exact Nat.le_refl _)
    obtain ⟨B2,l2,b2,_,s2,_⟩ := near_to_e (r:=r) (fun t (k : Ne G B e t) => k.2) 4 l1 near1
    have x2b : 4 ≤ B2 x1 := by rw [s2 x1 L1.1 fun k => T.a1.2.1 k.2]; exact b1
    let w : V → Nat := fun v => single x1 2 v + single e 2 v
    have w1 : w x1 = 2 := by simp only [w,single,if_true,if_neg L1.1]
    have we : w e = 2 := by simp only [w,single,if_true,if_neg L1.1.symm]
    have w0 : ∀ v, v ≠ x1 → v ≠ e → w v = 0 := fun v a b => by simp only [w,single,if_neg a,if_neg b]
    have l3 := lifts l2 (w:=w) fun v => by
      by_cases v1 : v = x1
      · rw [v1,w1]; omega
      · by_cases ve : v = e
        · rw [ve,we]; omega
        · rw [w0 v v1 ve]; omega
    let P : V → Prop := fun v => (B v % 2 = 1 ∧ ¬ Way G (Ov B) r v) ∨ v = f
    have Pe : ∀ {v}, P v → v ≠ e := fun {v} k => k.elim (fun k => (ctx.lane_sites k.1).1) fun k q => ctx.C.ne (q.symm.trans k)
    have Px : P x1 := .inl ⟨T.odd1,n1⟩
    have Py : P y := .inl ⟨by rw [T.by1],ny⟩
    have PA : ∀ {v}, P v → 1 ≤ A v := fun {v} k => k.elim (fun k => sol v k.1 k.2 fun q => (ah q).elim) fun k => by rw [k]; omega
    have hy1 : ∀ {z}, y ≠ z → Way G (fun v => P v ∧ v ≠ z) h x1 := fun n => .step T.y1 ⟨Py,n⟩ (.edge T.yh)
    -- `e` reaches the region of `x1`
    have entry : ∃ u, G.adj e u ∧ P u ∧ Way G P x1 u := by
      let X : V → Prop := fun v => P v ∧ (v = x1 ∨ Way G P v x1)
      have Xadd : ∀ {u v}, X u → G.adj u v → Way G P v x1 := fun {u v} k a => by
        rcases k.2 with q | q
        · exact .edge (q ▸ a)
        · exact way_join q k.1 (.edge a)
      have Xr : ∀ {u}, X u → ¬ G.adj u r := fun {u} k a => k.1.elim (fun k => k.2 (.edge a)) fun q => ctx.nfr (q ▸ a)
      obtain ⟨u,v,xu,nv,uv,vh,_⟩ := cutless_of_two (r:=r) ctx.hk X h ctx.hr_ne ⟨x1,Px,.inl rfl⟩
        (fun k => k.1.elim (fun k => (ctx.lane_sites k.1).2.2.2.2 rfl) fun q => ctx.C.fr q.symm) (fun _ _ k => k)
      by_cases ov : B v % 2 = 1
      · by_cases jv : Way G (Ov B) r v
        · exact (xu.1.elim (fun k => k.2 (jn_edge jv ov (G.symm uv))) fun q => ctx.no_f_R (jn_edge jv ov (q ▸ G.symm uv))).elim
        · exact (nv ⟨.inl ⟨ov,jv⟩,.inr (Xadd xu uv)⟩).elim
      · rcases ctx.even_cases v (by omega) with k | k | k | k | k
        · exact (Xr xu (k ▸ uv)).elim
        · have eu : G.adj e u := G.symm (k ▸ uv)
          refine ⟨u,eu,xu.1,(xu.2.resolve_left fun q => T.a1.2.1 (q ▸ G.symm eu)).rev⟩
        · exact (nv ⟨.inr k,.inr (Xadd xu uv)⟩).elim
        · have w := Xadd xu uv
          rw [k] at w
          rcases split_f (B:=B) (f:=f) (P:=fun _ => True) (w.mono fun v k => ⟨k.imp (fun k => k.1) id,trivial⟩) with q | q
          · exact (J.xg (q.mono fun _ k => k.1)).elim
          · exact (J.fg (q.2.mono fun _ k => k.1)).elim
        · exact (vh k).elim
    obtain ⟨u,eu,pu,wu⟩ := entry
    have x1e := L1.1
    have w1' : ∀ v, v ≠ x1 → single x1 1 v = 0 := fun v a => if_neg a
    have w2' : ∀ v, v ≠ e → single e 1 v = 0 := fun v a => if_neg a
    have e1 : single x1 1 x1 = 1 := if_pos rfl
    have e2 : single e 1 e = 1 := if_pos rfl
    obtain ⟨A',i,l4,_,k4,sum⟩ := flow_up l3 (a:=x1) (b:=e) (Pass:=P) (Sink:=fun v => v = h) (cs:=fun _ => 2)
      (fun v => by
        show _ ≤ A v + w v
        by_cases v1 : v = x1
        · rw [v1,w1,e1,w2' x1 x1e]; omega
        · by_cases ve : v = e
          · rw [ve,we,e2,w1' e x1e.symm]; omega
          · rw [w1' v v1,w2' v ve]; omega)
      (fun v k => by
        show _ ≤ A v + w v
        have := PA k
        rw [w2' v (Pe k)]
        by_cases v1 : v = x1
        · rw [v1,w1,e1]; omega
        · rw [w1' v v1]; omega)
      (fun v k => by subst k; exact ⟨L1.2.2.2.1.symm,ctx.he_ne,by omega⟩) (by show A r + w r = 0; rw [w0 r L1.2.2.2.2.symm ctx.C.er.symm]; omega)
      ⟨h,rfl,.step T.y1 Py (.edge T.yh)⟩
      (fun z zx big => ⟨h,rfl,fun q => big ⟨q.symm,Nat.le_refl _⟩,by
        by_cases zy : y = z
        · refine .step T.f1 ⟨.inr rfl,fun q => yf (zy.trans q.symm)⟩ (Fh.mono fun v k => ⟨.inl ⟨k.1.1.1,nFr k.1.1.1 k.2⟩,fun q => k.1.1.2 (q.trans zy.symm)⟩)
        · exact hy1 zy⟩)
      ⟨h,rfl,.step eu pu (way_join wu Px (.step T.y1 Py (.edge T.yh)))⟩
    have h2 : A' h = 2 := by
      rw [(k4 h rfl).2,at_one sum]; show A h + w h + 2 = 2; rw [w0 h L1.2.2.2.1.symm ctx.he_ne]; omega
    exact l4 (hop0 T.hr (by omega) (done0 (by simp only [hop,if_neg ctx.hr_ne.symm,if_true]; omega)))

open Classical in
/-- **At most `2 + A e` holes are joined to the root.** -/
theorem jo_few (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (J : Jo G r B e f g h x1 y) : sites G (Jh G r A B) ≤ 2 + A e := by
  have hole := ctx.hole_eq
  have a1 := ctx.L.one h; have a2 := ctx.L.one f
  have ny := ctx.y_nr T w4
  have sub : ∀ v, Jh G r A B v → Hole A B v := fun v k => ⟨by rw [k.2],k.1.1⟩
  have dy : A h = 1 → Hole A B y := fun q => by
    have hy := ctx.csite_free T.hr q T.yh (by rw [T.by1])
    exact ⟨by rw [hy.1],by rw [hy.2]⟩
  by_cases af : A f = 1
  · obtain ⟨u,ou,nu,au,uy⟩ := ctx.extra_hole T w4 J af
    have hu : Hole A B u := ⟨by rw [au],ou⟩
    by_cases ah : A h = 1
    · have d := sites_drop (G:=G) (p:=Hole A B) (a:=y) (dy ah)
      have d' := sites_drop (G:=G) (p:=fun v => Hole A B v ∧ v ≠ y) (a:=u) ⟨hu,uy ah⟩
      have m := sites_mono (G:=G) (p:=Jh G r A B) (q:=fun v => (Hole A B v ∧ v ≠ y) ∧ v ≠ u) fun v k =>
        ⟨⟨sub v k,fun q => ny (q ▸ k.1.2)⟩,fun q => nu (q ▸ k.1.2)⟩
      omega
    · have d := sites_drop (G:=G) (p:=Hole A B) (a:=u) hu
      have m := sites_mono (G:=G) (p:=Jh G r A B) (q:=fun v => Hole A B v ∧ v ≠ u) fun v k => ⟨sub v k,fun q => nu (q ▸ k.1.2)⟩
      omega
  · by_cases ah : A h = 1
    · have d := sites_drop (G:=G) (p:=Hole A B) (a:=y) (dy ah)
      have m := sites_mono (G:=G) (p:=Jh G r A B) (q:=fun v => Hole A B v ∧ v ≠ y) fun v k => ⟨sub v k,fun q => ny (q ▸ k.1.2)⟩
      omega
    · have m := sites_mono (G:=G) (p:=Jh G r A B) (q:=Hole A B) sub
      omega

open Classical in
/-- **One site cuts a pair next to `e` off the root, `g` and `h`.** -/
theorem near_cut (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (J : Jo G r B e f g h x1 y) {t : V} (nt : Ne G B e t) :
    ∃ z, z ≠ t ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) r t ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) g t ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h t := by
  apply Classical.byContradiction; intro no
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have L1 := ctx.lane_sites T.odd1
  have n1 := ctx.away_nr T w4
  have ny := ctx.y_nr T w4
  have od : ∀ {t}, Ne G B e t → B t % 2 = 1 := fun k => ctx.near_odd J.bf k
  obtain ⟨t',nt',un⟩ := other_unit (k:=2) w4 nt
  have L := ctx.lane_sites (od nt); have L' := ctx.lane_sites (od nt')
  have conv : ∀ {z s}, Way G (fun v => B v % 2 = 1 ∧ v ≠ z) s t → Way G (fun v => (B v % 2 = 1 ∧ Way G (Ov B) r v) ∧ v ≠ z) s t := fun w =>
    (Way.keep2 w).mono fun v k => ⟨⟨k.1.1,way_join (k.2.mono fun _ j => j.1) (od nt) (J.all t nt)⟩,k.1.2⟩
  have all' : ∀ {z}, B z % 2 = 0 → Way G (fun v => B v % 2 = 1 ∧ v ≠ z) r t := fun ez => (J.all t nt).mono fun v k => ⟨k,fun q => by have : B v % 2 = 1 := k; rw [q] at this; omega⟩
  obtain ⟨B1,i,l1,u1,s1,k1,sum⟩ := flow_root ctx.L.s.bad (a:=t) (b:=t') (Pass:=fun v => B v % 2 = 1 ∧ Way G (Ov B) r v) (Sink:=fun v => v = r ∨ v = g ∨ v = h)
    (cs:=fun v => if v = r then 2 else 1) un (fun v k => k.1) (fun v k => by
      refine ⟨?_,?_,by by_cases q : v = r <;> simp [q]⟩
      · rcases k with k | k | k
        · rw [k]; exact L.2.2.2.2.symm
        · rw [k]; exact L.2.2.1.symm
        · rw [k]; exact L.2.2.2.1.symm
      · rcases k with k | k | k
        · rw [k]; exact L'.2.2.2.2.symm
        · rw [k]; exact L'.2.2.1.symm
        · rw [k]; exact L'.2.2.2.1.symm) br ⟨r,.inl rfl,(J.all t nt).keep⟩
    (fun z zt big => by
      apply Classical.byContradiction; intro none
      have zr : r ≠ z := fun q => big ⟨.inl q.symm,by rw [if_pos q.symm]; exact Nat.le_refl _⟩
      have nr : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) r t := fun w => none ⟨r,.inl rfl,zr,conv w⟩
      have oz : B z % 2 = 1 := Classical.byContradiction fun ev => nr (all' (by omega))
      have Lz := ctx.lane_sites oz
      exact no ⟨z,zt,nr,fun w => none ⟨g,.inr (.inl rfl),Lz.2.2.1.symm,conv w⟩,fun w => none ⟨h,.inr (.inr rfl),Lz.2.2.2.1.symm,conv w⟩⟩)
    ⟨r,.inl rfl,(J.all t' nt').keep⟩
  have three := at_three ctx.gr'.symm ctx.hr_ne.symm ctx.hg_ne.symm sum
  have kr := k1 r (.inl rfl); have kg := k1 g (.inr (.inl rfl)); have kh := k1 h (.inr (.inr rfl))
  rw [if_pos rfl] at kr; rw [if_neg ctx.gr'] at kg; rw [if_neg ctx.hr_ne] at kh
  rw [br] at kr; rw [ctx.bg0] at kg; rw [ctx.bh0] at kh
  have ns : ∀ {v}, B v % 2 = 1 → ¬ (v = r ∨ v = g ∨ v = h) := fun o k => by
    have M := ctx.lane_sites o
    exact k.elim M.2.2.2.2 fun k => k.elim M.2.2.1 M.2.2.2.1
  have near : 2 ≤ total G.verts (fun t => if Ne G B e t then B1 t / 2 else 0) := by
    have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B1 v / 2) (a:=t) (b:=t') fun v k => u1 v (ns (od k))
    omega
  by_cases r2 : i r = 2
  · exact l1 (done1 (by omega))
  have oy : B y % 2 = 1 := by rw [T.by1]
  have y1 : B1 y = 1 := by rw [s1 y (fun k => ny k.2) (ns oy) (NN nt).1.symm (NN nt').1.symm]; exact T.by1
  have x1' : B1 x1 = B x1 := s1 x1 (fun k => n1 k.2) (ns T.odd1) (NN nt).2.1.symm (NN nt').2.1.symm
  have p1 := T.a1.1
  by_cases g1 : i g = 1
  · by_cases r1 : i r = 1
    · exact finish_rg l1 ctx.C.er ctx.eg ctx.gr (F:=Ne G B e) (fun v k => ⟨k.2,(NN k).2.2.2.2.2.1,(NN k).2.2.2.2.1⟩) near (by omega) (by omega)
    · have r0 : B1 r = 0 := by omega
      obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => v = y) (fun v k => by rw [k,y1]) r0 L1.2.2.2.1 (by omega) (.step T.y1 rfl (.edge T.yh))
      refine finish_two l2 ctx.C.er ctx.eg ctx.gr T.hr ctx.he_ne.symm ctx.hg_ne.symm (F:=Ne G B e) (fun v k => ⟨k.2,(NN k).2.2.2.2.2.1,(NN k).2.2.2.2.1,(NN k).2.2.2.1⟩)
        (Nat.le_trans near (near_left0 fun v k => u2 v (NN k).2.1)) (by rw [s2 g L1.2.2.1.symm ctx.hg_ne.symm yg.symm]; omega) (by omega)
  · obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_any l1 (S:=fun v => v = y) (fun v k => by rw [k,y1]) yr.symm L1.2.2.2.2 L1.2.2.2.1 (by omega) (.step T.y1 rfl (.edge T.yh))
    refine l2 (hop1 T.hr (by omega) (done1 ?_))
    simp only [hop,if_neg ctx.hr_ne.symm,if_true]
    rw [s2 r L1.2.2.2.2.symm ctx.hr_ne.symm yr.symm]; omega

/-- Sites on a walk to a joined site are joined, and their even neighbours are few. -/
theorem even_next (ctx : FarCtx G c r A B e f g h) {v u : V} (ev : ¬ B v % 2 = 1) (vr : v ≠ r) (ou : B u % 2 = 1) (ju : Way G (Ov B) r u) (uv : G.adj u v) :
    v = e ∨ v = g ∨ v = h := by
  rcases ctx.even_cases v (by omega) with k | k | k | k | k
  · exact (vr k).elim
  · exact .inl k
  · exact (ctx.no_f_R (jn_edge ju ou (k ▸ uv))).elim
  · exact .inr (.inl k)
  · exact .inr (.inr k)

open Classical in
/-- **A cut that does not touch the root leaves the root two odd neighbours.** -/
theorem gate_one (ctx : FarCtx G c r A B e f g h) (J : Jo G r B e f g h x1 y) {t z : V} (nt : Ne G B e t) (zt : z ≠ t)
    (cr : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) r t) (cg : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) g t) (ch : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h t)
    (zr : ¬ G.adj z r) : ∃ q q', q ≠ q' ∧ (B q % 2 = 1 ∧ G.adj q r) ∧ B q' % 2 = 1 ∧ G.adj q' r := by
  apply Classical.byContradiction; intro no
  have ot := ctx.near_odd J.bf nt
  obtain ⟨q0,hq0⟩ : ∃ q0, ∀ q, B q % 2 = 1 → G.adj q r → q = q0 := by
    by_cases k : ∃ q, B q % 2 = 1 ∧ G.adj q r
    · obtain ⟨q,hq⟩ := k
      exact ⟨q,fun q' a b => Classical.byContradiction fun n => no ⟨q',q,n,⟨a,b⟩,hq⟩⟩
    · exact ⟨e,fun q a b => (k ⟨q,a,b⟩).elim⟩
  let K : V → Prop := fun v => B v % 2 = 1 ∧ v ≠ z
  have jn : ∀ {u}, K u → (u = t ∨ Way G K u t) → Way G (Ov B) r u := fun {u} k w => by
    rcases w with w | w
    · rw [w]; exact J.all t nt
    · exact jn_join (fun _ m => m.1) (J.all t nt) ot w
  have ad : ∀ {u v}, K u → (u = t ∨ Way G K u t) → G.adj u v → Way G K v t := fun {u v} k w a => by
    rcases w with w | w
    · exact .edge (w ▸ a)
    · exact way_join w k (.edge a)
  have six := ctx.six_two_layer K (fun _ => False) (fun k => (ctx.lane_sites k.1).2.2.2.2 rfl) (fun _ k => k.elim) (x:=t) ⟨ot,zt.symm⟩
    (fun u k w a => cr (ad k w a)) (fun v w nv vr ⟨u,ku,wu,uv⟩ hw a => by
      rcases hw with hw | hw
      · rw [hw] at a
        by_cases ov : B v % 2 = 1
        · exact zr ((Classical.byContradiction fun n => nv ⟨ov,n⟩ : v = z) ▸ a)
        · rcases ctx.even_next ov vr ku.1 (jn ku wu) uv with k | k | k
          · exact ctx.ner (k ▸ a)
          · exact cg (k ▸ ad ku wu uv)
          · exact ch (k ▸ ad ku wu uv)
      · exact hw.1)
  have five := sites_le_five (G:=G) (a:=z) (b:=e) (c:=g) (d:=h) (e:=q0) (P:=fun v =>
      (¬ K v ∧ v ≠ r ∧ ∃ u, K u ∧ (u = t ∨ Way G K u t) ∧ G.adj u v) ∨
      (¬ False ∧ v ≠ r ∧ ¬ (K v ∧ (v = t ∨ Way G K v t)) ∧ ∃ w, (w = r ∨ (False ∧ Way G (fun _ => False) r w)) ∧ G.adj v w)) fun v k => by
    rcases k with ⟨nv,vr,u,ku,wu,uv⟩ | ⟨_,vr,_,w,hw,a⟩
    · by_cases ov : B v % 2 = 1
      · exact .inl (Classical.byContradiction fun n => nv ⟨ov,n⟩)
      · rcases ctx.even_next ov vr ku.1 (jn ku wu) uv with k | k | k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl k))
        · exact .inr (.inr (.inr (.inl k)))
    · have wr : w = r := hw.elim id fun k => k.1.elim
      rw [wr] at a
      by_cases ov : B v % 2 = 1
      · exact .inr (.inr (.inr (.inr (hq0 v ov a))))
      · rcases ctx.even_cases v (by omega) with k | k | k | k | k
        · exact (vr k).elim
        · exact .inr (.inl k)
        · exact (ctx.nfr (k ▸ a)).elim
        · exact .inr (.inr (.inl k))
        · exact .inr (.inr (.inr (.inl k)))
  omega

open Classical in
/-- **If `p` cuts `t` off the root, `g` and `h`, and cuts `e` off the root, then no other site cuts `t` off `p`.** -/
theorem gate_two (ctx : FarCtx G c r A B e f g h) (J : Jo G r B e f g h x1 y) {t p k : V} (nt : Ne G B e t) (pt : p ≠ t)
    (cr : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r t) (cg : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) g t) (ch : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) h t)
    (ce : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r e) (kt : k ≠ t) (kp : k ≠ p) : Way G (fun v => B v % 2 = 1 ∧ v ≠ k) p t := by
  apply Classical.byContradiction; intro no
  have ot := ctx.near_odd J.bf nt
  let K : V → Prop := fun v => B v % 2 = 1 ∧ v ≠ k
  let O' : V → Prop := fun v => B v % 2 = 1 ∧ v ≠ p
  let R : V → Prop := fun v => K v ∧ v ≠ p
  have red : ∀ {u}, (u = t ∨ Way G K u t) → u ≠ p ∧ (u = t ∨ Way G O' u t) := fun {u} w => by
    rcases w with w | w
    · exact ⟨fun q => pt (q.symm.trans w),.inl w⟩
    · refine ⟨fun q => no (q ▸ w),.inr ?_⟩
      rcases meet_at p w with q | q
      · exact q.mono fun _ j => ⟨j.1.1,j.2⟩
      · exact (no (q.mono fun _ j => j.1)).elim
  have jn : ∀ {u}, K u → (u = t ∨ Way G K u t) → Way G (Ov B) r u := fun {u} ku w => by
    rcases w with w | w
    · rw [w]; exact J.all t nt
    · exact jn_join (fun _ m => m.1) (J.all t nt) ot w
  have ad : ∀ {u v}, K u → (u = t ∨ Way G K u t) → G.adj u v → Way G O' v t := fun {u v} ku w a => by
    obtain ⟨up,w'⟩ := red w
    rcases w' with w' | w'
    · exact .edge (w' ▸ a)
    · exact way_join w' ⟨ku.1,up⟩ (.edge a)
  have RO : ∀ {v}, R v → O' v := fun j => ⟨j.1.1,j.2⟩
  have six := ctx.six_two_layer K R (fun j => (ctx.lane_sites j.1).2.2.2.2 rfl) (fun _ j => j.1) (x:=t) ⟨ot,kt.symm⟩
    (fun u ku w a => cr (ad ku w a)) (fun v w nv vr ⟨u,ku,wu,uv⟩ hw a => by
      have vt := ad ku wu uv
      by_cases ov : B v % 2 = 1
      · have vk : v = k := Classical.byContradiction fun n => nv ⟨ov,n⟩
        have sv : O' v := ⟨ov,fun q => kp (vk.symm.trans q)⟩
        rcases hw with hw | ⟨rw',w'⟩
        · exact cr (way_join vt sv (.edge (hw ▸ a)))
        · exact cr (way_join (way_join vt sv (.edge a)) (RO rw') (w'.mono fun _ j => RO j))
      · rcases ctx.even_next ov vr ku.1 (jn ku wu) uv with q | q | q
        · rcases hw with hw | ⟨rw',w'⟩
          · exact ctx.ner (by rw [← q,← hw]; exact a)
          · exact ce (.step (q ▸ a) (RO rw') (w'.mono fun _ j => RO j))
        · exact cg (q ▸ vt)
        · exact ch (q ▸ vt))
  have five := sites_le_five (G:=G) (a:=k) (b:=e) (c:=g) (d:=h) (e:=p) (P:=fun v =>
      (¬ K v ∧ v ≠ r ∧ ∃ u, K u ∧ (u = t ∨ Way G K u t) ∧ G.adj u v) ∨
      (¬ R v ∧ v ≠ r ∧ ¬ (K v ∧ (v = t ∨ Way G K v t)) ∧ ∃ w, (w = r ∨ (R w ∧ Way G R r w)) ∧ G.adj v w)) fun v q => by
    have fin : ∀ {u}, ¬ B v % 2 = 1 → v ≠ r → B u % 2 = 1 → Way G (Ov B) r u → G.adj u v → v = k ∨ v = e ∨ v = g ∨ v = h ∨ v = p := fun ev vr ou ju uv => by
      rcases ctx.even_next ev vr ou ju uv with q | q | q
      · exact .inr (.inl q)
      · exact .inr (.inr (.inl q))
      · exact .inr (.inr (.inr (.inl q)))
    rcases q with ⟨nv,vr,u,ku,wu,uv⟩ | ⟨nv,vr,_,w,hw,a⟩
    · by_cases ov : B v % 2 = 1
      · exact .inl (Classical.byContradiction fun n => nv ⟨ov,n⟩)
      · exact fin ov vr ku.1 (jn ku wu) uv
    · by_cases ov : B v % 2 = 1
      · by_cases vk : v = k
        · exact .inl vk
        · exact .inr (.inr (.inr (.inr (Classical.byContradiction fun n => nv ⟨⟨ov,vk⟩,n⟩))))
      · rcases hw with hw | ⟨rw',w'⟩
        · rw [hw] at a
          rcases ctx.even_cases v (by omega) with q | q | q | q | q
          · exact (vr q).elim
          · exact .inr (.inl q)
          · exact (ctx.nfr (q ▸ a)).elim
          · exact .inr (.inr (.inl q))
          · exact .inr (.inr (.inr (.inl q)))
        · exact fin ov vr rw'.1.1 (w'.mono fun _ j => j.1.1) (G.symm a)
  omega
end FarCtx
end Seven
#print axioms Seven.FarCtx.jo_few
#print axioms Seven.FarCtx.near_cut
#print axioms Seven.FarCtx.gate_one
#print axioms Seven.FarCtx.gate_two
