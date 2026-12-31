import SevenTwoFlow

/-! # Weight two, `e` joined to the root: reduction
    `Jo`: `f` holds nothing, reaches `h` around `y`, neither `f` nor the away units reach `g`, and every pair next to `e` is joined to the root.
    `two_jo` proves it from the joined case. -/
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

theorem jn_edge {u v : V} (w : Way G (Ov B) r u) (ou : B u % 2 = 1) (uv : G.adj u v) : Way G (Ov B) r v := .step (G.symm uv) ou w

/-- Two walks from one site. -/
theorem jn_join {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1) {u v : V} (w : Way G (Ov B) r v) (ov : B v % 2 = 1) (q : Way G S u v) : Way G (Ov B) r u :=
  way_join (q.rev.mono fun v k => hS v k) ov w

namespace FarCtx
variable {c : Connected G} {e f g h x1 x2 y : V}

/-- What the joined case leaves. -/
structure Jo (G : Graph V) (r : V) (B : Board V) (e f g h x1 y : V) : Prop where
  eR : Way G (Ov B) r e
  fh : Way G (Md B y) h f
  bf : B f = 0
  fg : ¬ Way G (Ov B) g f
  xg : ¬ Way G (Ov B) g x1
  all : ∀ t, Ne G B e t → Way G (Ov B) r t

/-- Both away units go to `f`. -/
theorem fill_f (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) :
    ∃ D : Board V, ¬ Solves (Cart G K2Graph) (two A D) (r,0) ∧ D f = B f + 2 ∧ (∀ v, v ≠ x1 → v ≠ x2 → v ≠ f → D v = B v) ∧ ∀ v, D v % 2 = B v % 2 := by
  have x1f := adj_ne T.f1; have x2f := adj_ne T.f2
  have p1 := T.a1.1; have p2 := T.a2.1
  have px2 : 2 ≤ hop B x1 f x2 := by
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · rw [← q]; simp only [hop,if_true]; omega
    · simp only [hop,if_neg n.symm,if_neg x2f]; omega
  have Do : ∀ v, v ≠ x1 → v ≠ x2 → v ≠ f → hop (hop B x1 f) x2 f v = B v := fun v a b d => by simp only [hop,if_neg a,if_neg b,if_neg d]
  have Df : hop (hop B x1 f) x2 f f = B f + 2 := by simp only [hop,if_neg x2f.symm,if_neg x1f.symm,if_true]
  refine ⟨hop (hop B x1 f) x2 f,fun q => ctx.L.s.bad (hop1 T.f1 p1 (hop1 T.f2 px2 q)),Df,Do,fun v => ?_⟩
  by_cases vf : v = f
  · rw [vf,Df]; omega
  by_cases v2 : v = x2
  · rw [v2]
    have : hop (hop B x1 f) x2 f x2 = hop B x1 f x2 - 2 := by simp only [hop,if_true]
    rw [this]
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · rw [← q]; simp only [hop,if_true]; omega
    · simp only [hop,if_neg n.symm,if_neg x2f]; omega
  by_cases v1 : v = x1
  · have : hop (hop B x1 f) x2 f x1 = B x1 - 2 := by simp only [hop,if_neg (v1 ▸ v2 : x1 ≠ x2),if_neg x1f,if_true]
    rw [v1,this]; omega
  · rw [Do v v1 v2 vf]

open Classical in
/-- `y` is not joined to the root. -/
theorem y_nr (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4) :
    ¬ Way G (Ov B) r y := fun w => ctx.away_nr T w4 (jn_edge w (by rw [T.by1]) (G.symm T.y1))

/-- Sites joined to the root are odd sites off the special ones. -/
theorem lane_sites (ctx : FarCtx G c r A B e f g h) {v : V} (o : B v % 2 = 1) : v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ v ≠ h ∧ v ≠ r := by
  have := ctx.be0; have := ctx.C.ef; have := ctx.bg0; have := ctx.bh0; have := ctx.L.s.br
  exact ⟨fun q => by rw [q] at o; omega,fun q => by rw [q] at o; omega,fun q => by rw [q] at o; omega,fun q => by rw [q] at o; omega,fun q => by rw [q] at o; omega⟩

open Classical in
/-- **`f` does not reach `g`.** -/
theorem no_fg (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (weR : Way G (Ov B) r e) : ¬ Way G (Ov B) g f := fun w => by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  obtain ⟨D,l,Df,Do,Dodd⟩ := ctx.fill_f T
  have br := ctx.L.s.br
  have n1 := ctx.away_nr T w4
  have n2 := ctx.away_nr T.symm w4
  have r1 : r ≠ x1 := (ctx.lane_sites T.odd1).2.2.2.2.symm
  have r2 : r ≠ x2 := (ctx.lane_sites T.odd2).2.2.2.2.symm
  have Dr : D r = 0 := by rw [Do r r1 r2 ctx.C.fr.symm]; exact br
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit l (S:=fun v => Ov B v ∧ ¬ Way G (Ov B) r v) (fun v k => by rw [Dodd]; exact k.1) Dr ctx.gf.symm (by rw [Df]; omega)
    ((snor (P:=fun _ => True) ctx.no_f_R (w.mono fun _ k => ⟨k,trivial⟩)).mono fun _ k => k.1)
  refine lane_g l1 (by rw [s1 r ctx.C.fr.symm ctx.gr'.symm fun k => (ctx.lane_sites k.1).2.2.2.2 rfl]; exact Dr) ctx.C.er ctx.eg ctx.gr (F:=Ne G B e)
    (fun v k => ⟨k.2,(NN k).2.2.2.2.2.1,(NN k).2.2.2.2.1⟩) (Nat.le_trans (Nat.le_of_eq w4.symm) (near_left0 fun v k => ?_))
    (S:=fun v => Ov B v ∧ Way G (Ov B) r v) (fun v k => ?_) weR.keep (by omega)
  · by_cases vf : v = f
    · rw [vf,c1,Df]; omega
    · have := u1 v vf; rw [Do v (NN k).2.1 (NN k).2.2.1 vf] at this; exact this
  · have L := ctx.lane_sites k.1
    exact ⟨by rw [s1 v L.2.1 L.2.2.1 fun j => j.2 k.2,Dodd]; exact k.1,L.1,L.2.2.1⟩

open Classical in
/-- The away units do not reach `g`. -/
theorem no_xg (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (weR : Way G (Ov B) r e) : ¬ Way G (Ov B) g x1 := fun w => by
  have L := ctx.lane_sites T.odd1
  refine ctx.no_e_R_and_pair_g T.a1.1 L.1 L.2.2.1 L.2.2.2.2 (Nat.le_trans (Nat.le_of_eq w4.symm) (Nat.le_of_eq (tot_eq _ _ fun t ht => ?_))) (ctx.away_nr T w4) w weR
  have tx : t ≠ x1 := fun q => T.a1.2.1 (q ▸ ht.2)
  rw [if_neg tx]

open Classical in
/-- One site cuts `e` off the root. -/
theorem lane_cut (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4) :
    ∃ cR, ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ cR) r e := by
  have NN := @(ctx.sites2 T).2.2.2.2.2.2
  obtain ⟨cR,cRe,cRr,nR⟩ := e_single_root_cut ctx.L.s.bad ctx.L.s.br ctx.C.er ctx.be0 (F:=Ne G B e) (fun t ht => ⟨ht.2,(NN ht).2.2.2.2.1⟩)
    (Nat.le_trans (Nat.le_of_eq w4.symm) (Nat.le_of_eq (tot_eq _ _ fun _ _ => rfl)))
  exact ⟨cR,fun w => nR (w.mono fun v k => ⟨k.1,(ctx.lane_sites k.1).2.2.2.2,k.2⟩)⟩

open Classical in
/-- **`f` reaches `h` around `y`.** -/
theorem f_to_h (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (weR : Way G (Ov B) r e) : Way G (Md B y) h f := by
  apply Classical.byContradiction; intro no
  obtain ⟨cR,nR⟩ := ctx.lane_cut T w4
  refine ctx.one_gate nR (.inl T.odd1) (ctx.away_nr T w4) (ctx.sites2 T).1 (fun p => ?_) fun p => ?_
  · rcases split_f (P:=fun v => v ≠ y) p with q | q
    · exact ctx.no_xg T w4 weR (q.mono fun _ k => k.1)
    · exact ctx.no_fg T w4 weR (q.2.mono fun _ k => k.1)
  · rcases split_f (P:=fun v => v ≠ y) p with q | q
    · exact T.cut1 q
    · exact no q.2

open Classical in
/-- **A pair next to `e` that is not joined to the root does not reach `h` around `y`.** -/
theorem lane_h (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (weR : Way G (Ov B) r e) {s : V} (ns : Ne G B e s) (nr : ¬ Way G (Ov B) r s) (w : Way G (Md B y) h s) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have L1 := ctx.lane_sites T.odd1
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=fun v => v = y) (fun v k => by rw [k,T.by1]) br L1.2.2.2.1 T.a1.1 (.step T.y1 rfl (.edge T.yh))
  have o1 : ∀ v, v ≠ y → v ≠ h → B1 v % 2 = B v % 2 := fun v vy vh => by
    have p1 := T.a1.1
    by_cases q : v = x1
    · rw [q,c1]; omega
    · rw [s1 v q vh vy]
  have r1 : B1 r = 0 := by rw [s1 r L1.2.2.2.2.symm ctx.hr_ne.symm yr.symm]; exact br
  have S := NN ns
  obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => Md B y v ∧ Way G (Md B y) s v) (fun v k => by rw [o1 v k.1.2 (ctx.lane_sites k.1.1).2.2.2.1]; exact k.1.1) r1
    S.2.2.2.1 (by rw [s1 s S.2.1 S.2.2.2.1 S.1]; exact ns.1) (Way.keep2 w)
  refine lane_finish l2 (by rw [s2 r S.2.2.2.2.1.symm ctx.hr_ne.symm fun k => (ctx.lane_sites k.1.1).2.2.2.2 rfl]; exact r1) ctx.C.er T.hr ctx.he_ne.symm (F:=Ne G B e)
    (fun v k => ⟨k.2,(NN k).2.2.2.1,(NN k).2.2.2.2.1⟩) ?_ (S:=fun v => Ov B v ∧ Way G (Ov B) r v) (fun v k => ?_) weR.keep (by rw [d2,d1]; omega)
  · have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B2 v / 2) (a:=s) fun v k => by
      have a1 := u1 v (NN k).2.1
      by_cases vs : v = s
      · have : B2 v = B1 v - 2 := by rw [vs]; exact c2
        have e1 : single s 1 v = 1 := if_pos vs
        rw [e1]; omega
      · have := u2 v vs; omega
    omega
  · have L := ctx.lane_sites k.1
    have v1 : v ≠ x1 := fun q => ctx.away_nr T w4 (q ▸ k.2)
    have vy : v ≠ y := fun q => ctx.y_nr T w4 (q ▸ k.2)
    exact ⟨by rw [s2 v (fun q => nr (q ▸ k.2)) L.2.2.2.1 fun j => nr (jn_join (fun _ m => m.1) k.2 k.1 j.2),o1 v vy L.2.2.2.1]; exact k.1,L.1,L.2.2.2.1⟩

open Classical in
/-- A pair next to `e` that is not joined to the root reaches neither `f` nor `h`. -/
theorem near_apart (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (weR : Way G (Ov B) r e) (bf0 : B f = 0) {t : V} (nt : Ne G B e t) (nr : ¬ Way G (Ov B) r t) :
    ¬ Way G (Ov B) f t ∧ ¬ Way G (Ov B) h t := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have fh := ctx.f_to_h T w4 weR
  have ot := ctx.near_odd bf0 nt
  have Lt := ctx.lane_sites ot
  have L1 := ctx.lane_sites T.odd1; have L2 := ctx.lane_sites T.odd2
  have N := NN nt
  have oy : B y % 2 = 1 := by rw [T.by1]
  have nfN : ¬ Ne G B e f := fun k => by have := k.1; omega
  have th : ¬ Way G (Md B y) h t := fun w => ctx.lane_h T w4 weR nt nr w
  have ny := ctx.y_nr T w4
  have n1 := ctx.away_nr T w4; have n2 := ctx.away_nr T.symm w4
  -- the walk of `f` to `h`
  have Fh : Way G (fun v => (Md B y v ∧ Way G (Md B y) h v) ∧ Way G (Md B y) f v) h f := (Way.keep2 fh.keep).mono fun v k => ⟨k.1,k.2.mono fun _ j => j.1⟩
  have nFr : ∀ {v}, B v % 2 = 1 → Way G (Ov B) r v → ¬ Way G (Md B y) f v := fun o w q => ctx.no_f_R (jn_join (fun _ m => m.1) w o q)
  -- `t` does not reach `f` around `y`
  have tf : ¬ Way G (Md B y) f t := fun w => by
    obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=fun v => v = y) (fun v k => by rw [k,T.by1]) br L1.2.2.2.1 T.a1.1 (.step T.y1 rfl (.edge T.yh))
    have p1 := T.a1.1; have p2 := T.a2.1
    have x2f := adj_ne T.f2
    have o1 : ∀ v, v ≠ y → v ≠ h → B1 v % 2 = B v % 2 := fun v vy vh => by
      by_cases q : v = x1
      · rw [q,c1]; omega
      · rw [s1 v q vh vy]
    have px2 : 2 ≤ B1 x2 := by
      rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
      · rw [← q,c1]; omega
      · rw [s1 x2 n.symm L2.2.2.2.1 yx2.symm]; omega
    have l2 : ¬ Solves (Cart G K2Graph) (two A (hop B1 x2 f)) (r,0) := fun q => l1 (hop1 T.f2 px2 q)
    have f1 : B1 f = 0 := by rw [s1 f L1.2.1.symm ctx.hf_ne.symm yf.symm]; exact bf0
    have h2 : ∀ v, v ≠ x2 → v ≠ f → hop B1 x2 f v = B1 v := fun v a b => by simp only [hop,if_neg a,if_neg b]
    have h2f : hop B1 x2 f f = 1 := by simp only [hop,if_neg x2f.symm,if_true]; omega
    have o2 : ∀ v, v ≠ y → v ≠ h → v ≠ f → hop B1 x2 f v % 2 = B v % 2 := fun v vy vh vf => by
      by_cases q : v = x2
      · rw [q]; have : hop B1 x2 f x2 = B1 x2 - 2 := by simp only [hop,if_true]
        rw [this]; have := o1 x2 yx2.symm L2.2.2.2.1; omega
      · rw [h2 v q vf]; exact o1 v vy vh
    have r2 : hop B1 x2 f r = 0 := by rw [h2 r L2.2.2.2.2.symm ctx.C.fr.symm,s1 r L1.2.2.2.2.symm ctx.hr_ne.symm yr.symm]; exact br
    have t2 : hop B1 x2 f t = B t := by rw [h2 t N.2.2.1 Lt.2.1,s1 t N.2.1 N.2.2.2.1 N.1]
    obtain ⟨B3,l3,c3,d3,u3,s3⟩ := push_unit l2 (S:=fun v => Md B y v ∧ Way G (Md B y) t v)
      (fun v k => by rw [o2 v k.1.2 (ctx.lane_sites k.1.1).2.2.2.1 (ctx.lane_sites k.1.1).2.1]; exact k.1.1) r2 Lt.2.1 (by rw [t2]; exact nt.1) (Way.keep2 w)
    have r3 : B3 r = 0 := by rw [s3 r Lt.2.2.2.2.symm ctx.C.fr.symm fun k => (ctx.lane_sites k.1.1).2.2.2.2 rfl]; exact r2
    have nS3 : ∀ {v}, Md B y v → Way G (Md B y) h v → v ≠ t ∧ ¬ (Md B y v ∧ Way G (Md B y) t v) := fun {v} m w =>
      ⟨fun q => th (q ▸ w),fun k => th (way_join k.2.rev m w)⟩
    obtain ⟨B4,l4,c4,d4,u4,s4⟩ := push_unit l3 (S:=fun v => (Md B y v ∧ Way G (Md B y) h v) ∧ Way G (Md B y) f v) (fun v k => by
      have L := ctx.lane_sites k.1.1.1
      rw [s3 v (nS3 k.1.1 k.1.2).1 L.2.1 (nS3 k.1.1 k.1.2).2,o2 v k.1.1.2 L.2.2.2.1 L.2.1]; exact k.1.1.1) r3 ctx.hf_ne.symm (by omega) Fh
    have h4 : 2 ≤ B4 h := by
      rw [d4,s3 h Lt.2.2.2.1.symm ctx.hf_ne fun k => (ctx.lane_sites k.1.1).2.2.2.1 rfl,h2 h L2.2.2.2.1.symm ctx.hf_ne,d1]; omega
    refine lane_finish l4 (by rw [s4 r ctx.C.fr.symm ctx.hr_ne.symm fun k => (ctx.lane_sites k.1.1.1).2.2.2.2 rfl]; exact r3) ctx.C.er T.hr ctx.he_ne.symm (F:=Ne G B e)
      (fun v k => ⟨k.2,(NN k).2.2.2.1,(NN k).2.2.2.2.1⟩) ?_ (S:=fun v => Ov B v ∧ Way G (Ov B) r v) (fun v k => ?_) weR.keep h4
    · have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B4 v / 2) (a:=t) fun v k => by
        have vf : v ≠ f := fun q => nfN (q ▸ k)
        have a0 : hop B1 x2 f v = B v := by rw [h2 v (NN k).2.2.1 vf,s1 v (NN k).2.1 (NN k).2.2.2.1 (NN k).1]
        have a4 := u4 v vf
        by_cases vs : v = t
        · have : B3 v = B v - 2 := by rw [← a0,vs]; exact c3
          have e1 : single t 1 v = 1 := if_pos vs
          rw [e1]; omega
        · have := u3 v vs; omega
      omega
    · have L := ctx.lane_sites k.1
      have v2 : v ≠ x2 := fun q => n2 (q ▸ k.2)
      have vy : v ≠ y := fun q => ny (q ▸ k.2)
      exact ⟨by rw [s4 v L.2.1 L.2.2.2.1 fun j => nFr k.1 k.2 j.2,s3 v (fun q => nr (q ▸ k.2)) L.2.1 fun j => nr (jn_join (fun _ m => m.1) k.2 k.1 j.2),
        o2 v vy L.2.2.2.1 L.2.1]; exact k.1,L.1,L.2.2.2.1⟩
  -- `t` does not reach `y`
  have ty : ¬ Way G (Ov B) y t := fun w => by
    have wy : Way G (Md B y) y t := (meet_at y w).elim id id
    obtain ⟨D,l,Df,Do,Dodd⟩ := ctx.fill_f T
    have Dr : D r = 0 := by rw [Do r L1.2.2.2.2.symm L2.2.2.2.2.symm ctx.C.fr.symm]; exact br
    obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit l (S:=fun v => (Md B y v ∧ Way G (Md B y) h v) ∧ Way G (Md B y) f v) (fun v k => by rw [Dodd]; exact k.1.1.1) Dr
      ctx.hf_ne.symm (by rw [Df]; omega) Fh
    have r1 : B1 r = 0 := by rw [s1 r ctx.C.fr.symm ctx.hr_ne.symm fun k => (ctx.lane_sites k.1.1.1).2.2.2.2 rfl]; exact Dr
    have t1 : B1 t = B t := by rw [s1 t Lt.2.1 Lt.2.2.2.1 fun k => th k.1.2,Do t N.2.1 N.2.2.1 Lt.2.1]
    have way : Way G (fun v => (Md B y v ∧ Way G (Md B y) t v) ∨ v = y) h t := way_join ((Way.keep2 wy).mono fun _ k => .inl k) (.inr rfl) (.edge T.yh)
    obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => (Md B y v ∧ Way G (Md B y) t v) ∨ v = y) (fun v k => by
      rcases k with k | k
      · have L := ctx.lane_sites k.1.1
        rw [s1 v L.2.1 L.2.2.2.1 fun j => th (way_join k.2.rev k.1 j.1.2),Dodd]; exact k.1.1
      · rw [k,s1 y yf yh fun j => j.1.1.2 rfl,Dodd]; exact oy) r1 Lt.2.2.2.1 (by rw [t1]; exact nt.1) way
    have hS : ¬ ((Md B y h ∧ Way G (Md B y) t h) ∨ h = y) := fun k => k.elim (fun k => (ctx.lane_sites k.1.1).2.2.2.1 rfl) yh.symm
    have rS : ¬ ((Md B y r ∧ Way G (Md B y) t r) ∨ r = y) := fun k => k.elim (fun k => (ctx.lane_sites k.1.1).2.2.2.2 rfl) yr.symm
    refine lane_finish l2 (by rw [s2 r Lt.2.2.2.2.symm ctx.hr_ne.symm rS]; exact r1) ctx.C.er T.hr ctx.he_ne.symm (F:=Ne G B e)
      (fun v k => ⟨k.2,(NN k).2.2.2.1,(NN k).2.2.2.2.1⟩) ?_ (S:=fun v => Ov B v ∧ Way G (Ov B) r v) (fun v k => ?_) weR.keep (by rw [d2,d1]; omega)
    · have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B2 v / 2) (a:=t) fun v k => by
        have vf : v ≠ f := fun q => nfN (q ▸ k)
        have a1 := u1 v vf
        rw [Do v (NN k).2.1 (NN k).2.2.1 vf] at a1
        by_cases vs : v = t
        · have : B2 v = B1 v - 2 := by rw [vs]; exact c2
          have e1 : single t 1 v = 1 := if_pos vs
          rw [e1]; omega
        · have := u2 v vs; omega
      omega
    · have L := ctx.lane_sites k.1
      have vy : v ≠ y := fun q => ny (q ▸ k.2)
      refine ⟨?_,L.1,L.2.2.2.1⟩
      rw [s2 v (fun q => nr (q ▸ k.2)) L.2.2.2.1 fun j => j.elim (fun j => nr (jn_join (fun _ m => m.1) k.2 k.1 j.2)) vy,
        s1 v L.2.1 L.2.2.2.1 fun j => nFr k.1 k.2 j.2,Dodd]; exact k.1
  exact ⟨fun q => (meet_at y q).elim tf fun q => ty (q.mono fun _ k => k.1),fun q => (meet_at y q).elim th fun q => ty (q.mono fun _ k => k.1)⟩

open Classical in
/-- **Every pair next to `e` is joined to the root.** -/
theorem near_joined (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (weR : Way G (Ov B) r e) (bf0 : B f = 0) {t : V} (nt : Ne G B e t) : Way G (Ov B) r t := by
  apply Classical.byContradiction; intro nr
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have Lt := ctx.lane_sites (ctx.near_odd bf0 nt)
  -- around any site, `t` reaches `g`
  obtain ⟨cR,nR⟩ := ctx.lane_cut T w4
  have free : ∀ {t}, Ne G B e t → ¬ Way G (Ov B) r t → ¬ Way G (Ov B) f t → ¬ Way G (Ov B) h t → ∀ z, z ≠ t → Way G (fun v => B v % 2 = 1 ∧ v ≠ z) g t :=
    fun {t} nt nr nf nh z zt => by
      apply Classical.byContradiction; intro no
      refine ctx.one_gate nR (.inl (ctx.near_odd bf0 nt)) nr zt (fun p => ?_) fun p => ?_
      · rcases to_f (P:=fun v => v ≠ z) p with q | q
        · exact no q
        · exact nf (q.mono fun _ k => k.1)
      · rcases to_f (P:=fun v => v ≠ z) p with q | q
        · exact nh (q.mono fun _ k => k.1)
        · exact nf (q.mono fun _ k => k.1)
  have tG := free nt nr (ctx.near_apart T w4 weR bf0 nt nr).1 (ctx.near_apart T w4 weR bf0 nt nr).2
  have offN : ∀ {t v}, ¬ Way G (Ov B) r t → Way G (Ov B) t v → B v % 2 = 1 → ¬ Way G (Ov B) r v := fun nr q o w => nr (jn_join (fun _ m => m) w o q)
  obtain ⟨t',nt',un⟩ := other_unit (k:=2) w4 nt
  by_cases jt : Way G (Ov B) r t'
  · -- one unit to `g`, one to the root
    have L' := ctx.lane_sites (ctx.near_odd bf0 nt')
    have tt : t ≠ t' := fun q => nr (q ▸ jt)
    obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=fun v => Ov B v ∧ Way G (Ov B) t v) (fun v k => k.1) br Lt.2.2.1 nt.1
      (Way.keep2 ((tG e Lt.1.symm).mono fun _ k => k.1))
    have r1 : B1 r = 0 := by rw [s1 r Lt.2.2.2.2.symm ctx.gr'.symm fun k => (ctx.lane_sites k.1).2.2.2.2 rfl]; exact br
    have J : ∀ v, Ov B v ∧ Way G (Ov B) r v → B1 v = B v := fun v k =>
      s1 v (fun q => nr (q ▸ k.2)) (ctx.lane_sites k.1).2.2.1 fun j => offN nr j.2 k.1 k.2
    obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => Ov B v ∧ Way G (Ov B) r v) (fun v k => by rw [J v k]; exact k.1) r1 L'.2.2.2.2
      (by rw [J t' ⟨ctx.near_odd bf0 nt',jt⟩]; exact nt'.1) jt.keep
    refine finish_rg l2 ctx.C.er ctx.eg ctx.gr (F:=Ne G B e) (fun v k => ⟨k.2,(NN k).2.2.2.2.2.1,(NN k).2.2.2.2.1⟩) ?_ (by omega)
      (by rw [s2 g L'.2.2.1.symm ctx.gr' fun k => (ctx.lane_sites k.1).2.2.1 rfl]; omega)
    have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B2 v / 2) (a:=t) (b:=t') fun v k => by
      by_cases v1 : v = t
      · have a2 := u2 v (fun q => tt (v1.symm.trans q))
        have : B1 v = B v - 2 := by rw [v1]; exact c1
        have e1 : single t 1 v = 1 := if_pos v1
        rw [e1]; omega
      · have a1 := u1 v v1
        by_cases v2 : v = t'
        · have : B2 v = B1 v - 2 := by rw [v2]; exact c2
          have e1 : single t' 1 v = 1 := if_pos v2
          rw [e1]; omega
        · have := u2 v v2; omega
    omega
  · -- two units to `g`
    have ot' := ctx.near_odd bf0 nt'
    have Lt' := ctx.lane_sites ot'
    have ap := ctx.near_apart T w4 weR bf0 nt' jt
    have g' : Way G (Ov B) g t' := (free nt' jt ap.1 ap.2 e Lt'.1.symm).mono fun _ k => k.1
    have sn : ∀ {t z}, ¬ Way G (Ov B) r t → Way G (fun v => B v % 2 = 1 ∧ v ≠ z) g t → Way G (fun v => (Ov B v ∧ ¬ Way G (Ov B) r v) ∧ v ≠ z) g t := fun n w => snor n w
    obtain ⟨B1,i,l1,u1,s1,k1,sum⟩ := flow_two ctx.L.s.bad (a:=t) (b:=t') (Pass:=fun v => Ov B v ∧ ¬ Way G (Ov B) r v) (Sink:=fun v => v = g) (cs:=fun _ => 2)
      un (fun v k => k.1) (fun v k => by subst k; exact ⟨Lt.2.2.1.symm,Lt'.2.2.1.symm,ctx.gr',by omega⟩) br
      (fun z zt big => ⟨g,rfl,fun q => big ⟨q.symm,Nat.le_refl _⟩,sn nr (tG z zt)⟩) ⟨g,rfl,(sn (z:=e) jt (g'.mono fun _ k => ⟨k,(ctx.lane_sites k).1⟩)).mono fun _ k => k.1⟩
    refine lane_finish l1 (by rw [s1 r (fun k => (ctx.lane_sites k.1).2.2.2.2 rfl) ctx.gr'.symm Lt.2.2.2.2.symm Lt'.2.2.2.2.symm]; exact br) ctx.C.er ctx.gr (adj_ne ctx.eg)
      (F:=Ne G B e) (fun v k => ⟨k.2,(NN k).2.2.2.2.2.1,(NN k).2.2.2.2.1⟩) ?_ (S:=fun v => Ov B v ∧ Way G (Ov B) r v) (fun v k => ?_) weR.keep
      (by rw [(k1 g rfl).2,at_one sum]; omega)
    · have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B1 v / 2) (a:=t) (b:=t') fun v k => u1 v (NN k).2.2.2.2.2.1
      omega
    · have L := ctx.lane_sites k.1
      exact ⟨by rw [s1 v (fun j => j.2 k.2) L.2.2.1 (fun q => nr (q ▸ k.2)) fun q => jt (q ▸ k.2)]; exact k.1,L.1,L.2.2.1⟩

open Classical in
/-- The joined case reduces to `Jo`. -/
theorem two_jo (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (weR : Way G (Ov B) r e) : Jo G r B e f g h x1 y := by
  have fh := ctx.f_to_h T w4 weR
  have bf0 : B f = 0 := by
    have := ctx.C.ef
    exact Classical.byContradiction fun k => ctx.lane_h T w4 weR (ctx.f_near (by omega)) ctx.no_f_R fh
  exact ⟨weR,fh,bf0,ctx.no_fg T w4 weR,ctx.no_xg T w4 weR,fun t nt => ctx.near_joined T w4 weR bf0 nt⟩
end FarCtx
end Seven
#print axioms Seven.FarCtx.f_to_h
#print axioms Seven.FarCtx.lane_h
#print axioms Seven.FarCtx.near_joined
#print axioms Seven.FarCtx.two_jo
