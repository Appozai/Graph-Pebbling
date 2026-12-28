import SevenTwoAway

/-! # Weight two, `e` not joined to the root: hole count and winning patterns
    `two_bare`: `A e = 0` and the pairs next to `e` are bare. `two_few`: at most `2 + A f` holes apart from `y`.
    The patterns `win_…`: a root-layer pebble gets to `g` along a walk whose sites hold a pebble in the root layer or buy one with a unit. -/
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

/-- Odd sites without `y` that hold a root-layer pebble. -/
abbrev Sd (A B : Board V) (y : V) : V → Prop := fun v => Md B y v ∧ ¬ A v = 0
/-- The same with `f`, if `f` holds a root-layer pebble. -/
abbrev Aw (A B : Board V) (y f : V) : V → Prop := fun v => Sd A B y v ∨ (v = f ∧ 1 ≤ A f)

/-- A sum over one site, for any decision procedure. -/
theorem at_one {g : V} {d : ∀ v : V, Decidable (v = g)} {i : V → Nat} {k : Nat} (sum : total G.verts (fun v => @ite Nat (v = g) (d v) (i v) 0) = k) : i g = k := by
  refine Eq.trans (total_ite_eq (c:=i g) G.nodup (G.complete g)).symm (Eq.trans (total_congr fun v _ => ?_) sum)
  by_cases vg : v = g
  · rw [if_pos vg,if_pos vg,vg]
  · rw [if_neg vg,if_neg vg]

open Classical in
/-- Two donor pebbles at `g`: the load of `e` is at most three. -/
theorem g_load (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {e g : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) {F : V → Prop}
    (hF : ∀ t, F t → G.adj t e ∧ t ≠ g) (Bg : 2 ≤ B g) :
    2 * A e + total G.verts (fun t => if F t then (if 1 ≤ B t / 2 then A t + B t / 2 else 0) else 0) ≤ 3 := by
  have law := load_law (A:=addBoard A (single g 1)) (B:=less B g 2) (fun s => bad (lift1 Bg s)) (by simp only [less,if_neg (adj_ne gr).symm]; exact br) er eg gr
  have a1 : addBoard A (single g 1) g = A g + 1 := by simp only [addBoard,single,if_true]
  have a2 : addBoard A (single g 1) e = A e := by simp only [addBoard,single,if_neg (adj_ne eg)]; rfl
  have near : total G.verts (fun t => if F t then (if 1 ≤ B t / 2 then A t + B t / 2 else 0) else 0) ≤ nearby G (addBoard A (single g 1)) (less B g 2) e g := by
    unfold nearby
    refine total_le_total fun t _ => ?_
    by_cases ft : F t
    · rw [if_pos ft]
      by_cases u : 1 ≤ B t / 2
      · have tg := (hF t ft).2
        have e1 : less B g 2 t = B t := by simp only [less,if_neg tg]
        have e2 : addBoard A (single g 1) t = A t := by simp only [addBoard,single,if_neg tg]; rfl
        rw [if_pos u,if_pos ⟨by rw [e1]; omega,(hF t ft).1,tg⟩,e1,e2]; exact Nat.le_refl _
      · rw [if_neg u]; exact Nat.zero_le _
    · rw [if_neg ft]; exact Nat.zero_le _
  rw [a1,a2] at law
  omega

open Classical in
theorem load_bare (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {e g : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) {F : V → Prop}
    (hF : ∀ t, F t → G.adj t e ∧ t ≠ g) (Bg : 2 ≤ B g) (three : 3 ≤ total G.verts (fun t => if F t then B t / 2 else 0)) :
    A e = 0 ∧ ∀ t, F t → 1 ≤ B t / 2 → A t = 0 := by
  have law := g_load bad br er eg gr hF Bg
  have le := near_left0 (G:=G) (F:=F) (u:=fun t => B t / 2) (v:=fun t => if 1 ≤ B t / 2 then A t + B t / 2 else 0) fun t _ => by
    by_cases u : 1 ≤ B t / 2
    · rw [if_pos u]; omega
    · omega
  refine ⟨by omega,fun t ft u => ?_⟩
  have k := total_le_total (xs:=G.verts) (f:=fun v => (if F v then B v / 2 else 0) + if v = t then A t else 0)
    (g:=fun v => if F v then (if 1 ≤ B v / 2 then A v + B v / 2 else 0) else 0) fun v _ => by
      by_cases vt : v = t
      · subst vt; rw [if_pos ft,if_pos rfl,if_pos ft,if_pos u]; omega
      · rw [if_neg vt]
        by_cases fv : F v
        · rw [if_pos fv,if_pos fv]
          by_cases w : 1 ≤ B v / 2
          · rw [if_pos w]; omega
          · omega
        · rw [if_neg fv]; exact Nat.zero_le _
  rw [total_add,total_ite_eq G.nodup (G.complete t)] at k
  omega

/-- A site that cuts `x` off `g` reaches both, and no other site cuts it off both. -/
theorem both_ways {M : V → Prop} {x g t : V} (mg : ¬ M g) (xg : x ≠ g) (w : Way G M g x) (cut : ¬ Way G (fun v => M v ∧ v ≠ t) g x) (z : V) :
    ∃ s, (s = x ∨ s = g) ∧ s ≠ z ∧ Way G (fun v => M v ∧ v ≠ z) s t := by
  have w1 : Way G (fun v => M v ∧ v ≠ t) g t := ((FarCtx.meet_at t w.rev).resolve_left fun q => cut q.rev).rev
  have w2 : Way G (fun v => M v ∧ v ≠ t) x t := ((FarCtx.meet_at t w).resolve_left fun q => cut q).rev
  have dr : ∀ {s a}, Way G (fun v => (M v ∧ v ≠ t) ∧ ¬ v = z) s a → Way G (fun v => M v ∧ v ≠ z) s a := fun q => q.mono fun _ k => ⟨k.1.1,k.2⟩
  have dl : ∀ {s a}, Way G (fun v => (M v ∧ v ≠ t) ∧ ¬ v = z) s a → Way G (fun v => M v ∧ v ≠ t) s a := fun q => q.mono fun _ k => k.1
  by_cases zg : z = g
  · exact ⟨x,.inl rfl,fun q => xg (q.trans zg),w2.mono fun v k => ⟨k.1,fun q => mg (zg ▸ q ▸ k.1)⟩⟩
  · by_cases zx : z = x
    · subst zx
      rcases FarCtx.meet_at z w1.rev with q | q
      · exact ⟨g,.inr rfl,xg.symm,dr q.rev⟩
      · exact (cut (dl q).rev).elim
    · rcases FarCtx.meet_at z w1.rev with q | q
      · exact ⟨g,.inr rfl,fun k => zg k.symm,dr q.rev⟩
      · rcases FarCtx.meet_at z w2.rev with p | p
        · exact ⟨x,.inl rfl,fun k => zx k.symm,dr p.rev⟩
        · by_cases mz : M z ∧ z ≠ t
          · exact (cut (way_join (dl p) mz (dl q).rev)).elim
          · exact ⟨g,.inr rfl,fun k => zg k.symm,w1.mono fun v k => ⟨k.1,fun q => mz (q ▸ k)⟩⟩

namespace FarCtx
variable {c : Connected G} {e f g h x1 x2 y : V}

open Classical in
/-- `f` is not cut off `g` by one site. -/
theorem f_free (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) : ∀ z, z ≠ f → Way G (fun v => Md B y v ∧ v ≠ z) g f := fun z zf => by
  have N := ctx.sites2 T
  rcases ctx.gate_f noe N.2.2.1 zf with q | q
  · exact q.mono fun _ k => ⟨⟨k.1,k.2.1⟩,k.2.2⟩
  · exact (ctx.two_high T w4 noe (q.mono fun _ k => ⟨k.1,k.2.1⟩)).elim
open Classical in
/-- Every pair next to `e` reaches `g` around `y`. -/
theorem near_g (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) {t : V} (nt : Ne G B e t) : Way G (Md B y) g t := by
  by_cases tf : t = f
  · subst tf; exact (ctx.f_free T w4 noe e ctx.C.ne).mono fun _ k => k.1
  · have N := ctx.sites2 T
    have p := nt.1
    have ot : B t % 2 = 1 := Classical.byContradiction fun ev => by
      have := (N.2.2.2.2.2.2 nt)
      rcases ctx.even_cases t (by omega) with k | k | k | k | k
      · exact this.2.2.2.2.1 k
      · exact this.2.2.2.2.2.2 k
      · exact tf k
      · exact this.2.2.2.2.2.1 k
      · exact this.2.2.2.1 k
    rcases ctx.gate_t noe ot (near_nr noe nt ot) (N.2.2.2.2.2.2 nt).1.symm tf with q | q
    · exact q
    · exact (ctx.no_near_high T w4 noe nt q).elim

/-- Odd or `f`. -/
theorem near_or_f (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) {t : V} (nt : Ne G B e t) (tf : t ≠ f) : B t % 2 = 1 :=
  Classical.byContradiction fun ev => by
    have := (ctx.sites2 T).2.2.2.2.2.2 nt
    rcases ctx.even_cases t (by omega) with k | k | k | k | k
    · exact this.2.2.2.2.1 k
    · exact this.2.2.2.2.2.2 k
    · exact tf k
    · exact this.2.2.2.2.2.1 k
    · exact this.2.2.2.1 k

open Classical in
/-- **`A e = 0`, and the pairs next to `e` are bare** (`f` too, if it holds two units). -/
theorem two_bare (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) : A e = 0 ∧ ∀ t, Ne G B e t → (t ≠ f ∨ 4 ≤ B f) → A t = 0 := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have ef := ctx.C.ef
  have free := ctx.f_free T w4 noe
  have hF : ∀ t, Ne G B e t → G.adj t e ∧ t ≠ g := fun t k => ⟨k.2,(NN k).2.2.2.2.2.1⟩
  have strong : ∀ z, z ≠ f → ¬ (z = g ∧ 2 ≤ 2) → ∃ s, s = g ∧ s ≠ z ∧ Way G (fun v => Md B y v ∧ v ≠ z) s f := fun z zf big =>
    ⟨g,rfl,fun q => big ⟨q.symm,Nat.le_refl _⟩,free z zf⟩
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r ∧ v ≠ f := fun {v} o =>
    ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega,fun q => by rw [q] at o; omega⟩
  by_cases bf : 2 ≤ B f
  · have x1f := (oh T.odd1).2.2
    have p1 := T.a1.1
    obtain ⟨B',i,l,u,s,k,sum⟩ := flow_two ctx.L.s.bad (a:=f) (b:=x1) (Pass:=Md B y) (Sink:=fun v => v = g) (cs:=fun _ => 2)
      (fun v => by
        by_cases vf : v = f
        · have v1 : v ≠ x1 := fun q => x1f (q.symm.trans vf)
          simp only [single,if_pos vf,if_neg v1]; rw [vf]; omega
        · by_cases v1 : v = x1
          · simp only [single,if_neg vf,if_pos v1]; rw [v1]; omega
          · simp only [single,if_neg vf,if_neg v1]; omega) (fun v k => k.1)
      (fun v k => by subst k; exact ⟨ctx.gf,(oh T.odd1).1.symm,ctx.gr',by omega⟩) br strong ⟨g,rfl,ctx.x_to_g T w4 noe⟩
    have r1 : B' r = 0 := by rw [s r (fun k => (oh k.1).2.1 rfl) ctx.gr'.symm ctx.C.fr.symm (oh T.odd1).2.1.symm]; exact br
    have un : ∀ v, Ne G B e v → B v / 2 ≤ B' v / 2 + single f 1 v := fun v nv => by
      have := u v (NN nv).2.2.2.2.2.1
      simp only [single,if_neg (NN nv).2.1] at this ⊢; omega
    have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B' v / 2) (a:=f) un
    obtain ⟨a,b⟩ := load_bare l r1 ctx.C.er ctx.eg ctx.gr hF (by rw [(k g rfl).2,at_one sum]; omega) (by omega)
    refine ⟨a,fun t nt tf => b t nt ?_⟩
    have a1 := un t nt
    have a2 := nt.1
    by_cases q : t = f
    · have a3 := tf.resolve_left (fun n => n q)
      simp only [single,if_pos q] at a1
      rw [q] at a1 ⊢; omega
    · simp only [single,if_neg q] at a1; omega
  · have bf0 : B f = 0 := by omega
    have nf : ∀ {t}, Ne G B e t → t ≠ f := fun nt q => by have := nt.1; rw [q] at this; omega
    have x1f := adj_ne T.f1; have x2f := adj_ne T.f2
    have p1 := T.a1.1; have p2 := T.a2.1
    let D : Board V := hop (hop B x1 f) x2 f
    have px2 : 2 ≤ hop B x1 f x2 := by
      rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
      · rw [← q]; simp only [hop,if_true]; omega
      · simp only [hop,if_neg n.symm,if_neg x2f]; omega
    have lD : ¬ Solves (Cart G K2Graph) (two A D) (r,0) := fun q => ctx.L.s.bad (hop1 T.f1 p1 (hop1 T.f2 px2 q))
    have Df : D f = 2 := by simp only [D,hop,if_neg x2f.symm,if_neg x1f.symm,if_true]; omega
    have Do : ∀ v, v ≠ x1 → v ≠ x2 → v ≠ f → D v = B v := fun v a b d => by simp only [D,hop,if_neg a,if_neg b,if_neg d]
    have Dodd : ∀ v, Md B y v → D v % 2 = 1 := fun v m => by
      have vf := (oh m.1).2.2
      have o1 := T.odd1; have o2 := T.odd2
      by_cases v2 : v = x2
      · rw [v2]
        have : D x2 = hop B x1 f x2 - 2 := by simp only [D,hop,if_true]
        rw [this]
        rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
        · rw [← q]; simp only [hop,if_true]; omega
        · simp only [hop,if_neg n.symm,if_neg x2f]; omega
      · by_cases v1 : v = x1
        · have : D x1 = B x1 - 2 := by simp only [D,hop,if_neg (v1 ▸ v2 : x1 ≠ x2),if_neg x1f,if_true]
          rw [v1,this]; omega
        · rw [Do v v1 v2 vf]; exact m.1
    have Dr : D r = 0 := by rw [Do r (oh T.odd1).2.1.symm (oh T.odd2).2.1.symm ctx.C.fr.symm]; exact br
    have key : ∀ t, Ne G B e t → A e = 0 ∧ A t = 0 := fun t nt => by
      obtain ⟨t',nt',un⟩ := other_unit (k:=2) w4 nt
      obtain ⟨B',i,l,u,s,k,sum⟩ := flow_two lD (a:=f) (b:=t') (Pass:=Md B y) (Sink:=fun v => v = g) (cs:=fun _ => 2)
        (fun v => by
          by_cases vf : v = f
          · have v1 : v ≠ t' := fun q => nf nt' (q.symm.trans vf)
            simp only [single,if_pos vf,if_neg v1]; rw [vf,Df]; omega
          · by_cases v1 : v = t'
            · simp only [single,if_neg vf,if_pos v1]; rw [v1,Do t' (NN nt').2.1 (NN nt').2.2.1 (nf nt')]; have := nt'.1; omega
            · simp only [single,if_neg vf,if_neg v1]; omega) Dodd
        (fun v k => by subst k; exact ⟨ctx.gf,(NN nt').2.2.2.2.2.1.symm,ctx.gr',by omega⟩) Dr strong ⟨g,rfl,ctx.near_g T w4 noe nt'⟩
      have r1 : B' r = 0 := by rw [s r (fun k => (oh k.1).2.1 rfl) ctx.gr'.symm ctx.C.fr.symm (NN nt').2.2.2.2.1.symm]; exact Dr
      have un' : ∀ v, Ne G B e v → B v / 2 ≤ B' v / 2 + single t' 1 v := fun v nv => by
        have := u v (NN nv).2.2.2.2.2.1
        rw [Do v (NN nv).2.1 (NN nv).2.2.1 (nf nv)] at this
        simp only [single,if_neg (nf nv)] at this ⊢; omega
      have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B' v / 2) (a:=t') un'
      obtain ⟨a,b⟩ := load_bare l r1 ctx.C.er ctx.eg ctx.gr hF (by rw [(k g rfl).2,at_one sum]; omega) (by omega)
      refine ⟨a,b t nt ?_⟩
      have a1 := un' t nt; have a2 := un t
      simp only [single,if_true] at a1 a2; omega
    obtain ⟨t,nt,_⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => B v / 2) (by omega)
    exact ⟨(key t nt).1,fun t nt _ => (key t nt).2⟩

/-- **At most `2 + A f` holes apart from `y`.** -/
theorem two_few (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (ae : A e = 0) : sites G (fun v => Md B y v ∧ A v = 0) ≤ 2 + A f := by
  have hole := ctx.hole_eq
  have one := ctx.L.one h
  have sub : ∀ v, Md B y v ∧ A v = 0 → Hole A B v := fun v k => ⟨by rw [k.2],k.1.1⟩
  by_cases a1 : A h = 1
  · have hy := ctx.csite_free T.hr a1 T.yh (by rw [T.by1])
    have d := sites_drop (G:=G) (p:=Hole A B) (a:=y) ⟨by rw [hy.1],by rw [hy.2]⟩
    have m := sites_mono (G:=G) (p:=fun v => Md B y v ∧ A v = 0) (q:=fun v => Hole A B v ∧ v ≠ y) fun v k => ⟨sub v k,k.1.2⟩
    omega
  · have m := sites_mono (G:=G) (p:=fun v => Md B y v ∧ A v = 0) (q:=Hole A B) sub
    omega

/-- Odd walks between the two away units. -/
theorem link12 (T : TwoAway G r B e f h x1 x2 y) {z : V} (w : Way G (Ov B) z x1) : z = x2 ∨ Way G (Ov B) z x2 := by
  rcases T.count with ⟨q,_⟩ | ⟨n,_⟩
  · exact .inr (q ▸ w)
  · exact .inr (way_join (.step T.y2 (by show B y % 2 = 1; rw [T.by1]) (.edge (G.symm T.y1))) T.odd1 w)

open Classical in
/-- `finish_path` at `g`, for the pairs next to `e`. -/
theorem finish_near (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) {A' B' : Board V} (l : ¬ Solves (Cart G K2Graph) (two A' B') (r,0))
    (r0 : B' r = 0) (ar : A' r = 0) {w : V → Nat} (lift : ∀ v, 2 * w v ≤ B' v) (wg : w g = 0) {s : V} (start : 2 ≤ A' s + w s) (sg : s ≠ g) (sr : s ≠ r)
    (way : Way G (fun v => 1 ≤ A' v + w v) g s) {k : Nat} (near : k ≤ total G.verts (fun t => if Ne G B e t then B' t / 2 - w t else 0))
    (enough : 4 ≤ 2 * B' g + k) : False := by
  have N := ctx.sites2 T
  have wr : w r = 0 := by have := lift r; omega
  exact finish_path l r0 lift ctx.C.er ctx.eg ctx.gr wg (F:=Ne G B e) (fun t nt => ⟨nt.2,(N.2.2.2.2.2.2 nt).2.2.2.2.2.1⟩) start sg sr
    (S:=fun v => 1 ≤ A' v + w v) (fun v k => k) (by omega) way (by omega)

open Classical in
/-- **A walk without holes from `x1` to `g`.** Both away units go into the root layer at `x1`; four units stay. -/
theorem win_solid (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (way : Way G (Aw A B y f) g x1) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have p1 := T.a1.1
  have x1r : x1 ≠ r := fun q => by rw [q,br] at p1; omega
  have x1g : x1 ≠ g := fun q => by rw [q,ctx.bg0] at p1; omega
  obtain ⟨B1,l1,b1,o1⟩ : ∃ B1 : Board V, ¬ Solves (Cart G K2Graph) (two A B1) (r,0) ∧ 4 ≤ B1 x1 ∧ ∀ v, v ≠ x1 → v ≠ x2 → v ≠ y → B1 v = B v := by
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · exact ⟨B,ctx.L.s.bad,by omega,fun _ _ _ _ => rfl⟩
    · obtain ⟨B1,l1,_,d1,_,s1⟩ := push_unit ctx.L.s.bad (S:=fun v => v = y) (fun v k => by rw [k,T.by1]) br n.symm T.a2.1 (.step T.y2 rfl (.edge (G.symm T.y1)))
      exact ⟨B1,l1,by omega,fun v a b c => s1 v b a c⟩
  have x2r : r ≠ x2 := fun q => by have := T.a2.1; rw [← q,br] at this; omega
  refine ctx.finish_near T l1 (by rw [o1 r x1r.symm x2r yr.symm]; exact br) ctx.L.s.ar (w:=single x1 2) (fun v => ?_) (if_neg x1g.symm) (s:=x1)
    (by simp only [single,if_true]; omega) x1g x1r (way.mono fun v k => ?_) (k:=4) ?_ (by omega)
  · by_cases v1 : v = x1
    · simp only [single,if_pos v1]; rw [v1]; omega
    · simp only [single,if_neg v1]; omega
  · rcases k with k | ⟨k,a⟩
    · have := k.2; omega
    · rw [k]; omega
  · refine Nat.le_trans (Nat.le_of_eq w4.symm) (near_left0 fun t nt => ?_)
    rw [o1 t (NN nt).2.1 (NN nt).2.2.1 (NN nt).1]; simp only [single,if_neg (NN nt).2.1]; omega

open Classical in
/-- **One hole `z`, `x1` solid, and the other away unit reaches `z`.** -/
theorem win_hole (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (a1 : 1 ≤ A x1) {z : V} (mz : Md B y z) (az : A z = 0) (wa : Way G (Aw A B y f) z x1) (wg : Way G (Aw A B y f) g z)
    (wb : z = x2 ∨ Way G (Ov B) z x2) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have p1 := T.a1.1; have p2 := T.a2.1
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega⟩
  have zx1 : z ≠ x1 := fun q => by rw [q] at az; omega
  let w : V → Nat := fun v => single x1 1 v + single z 1 v
  have w1 : w x1 = 1 := by simp only [w,single,if_true,if_neg zx1.symm]
  have wz : w z = 1 := by simp only [w,single,if_true,if_neg zx1]
  have w0 : ∀ v, v ≠ x1 → v ≠ z → w v = 0 := fun v a b => by simp only [w,single,if_neg a,if_neg b]
  have path : Way G (fun v => 1 ≤ A v + w v) g x1 := by
    have conv : ∀ {a b}, Way G (Aw A B y f) a b → Way G (fun v => 1 ≤ A v + w v) a b := fun q => q.mono fun v k => by
      rcases k with k | ⟨k,a⟩
      · have := k.2; omega
      · rw [k]; omega
    exact way_join (conv wa) (by show 1 ≤ A z + w z; omega) (conv wg)
  obtain ⟨B1,l1,b1,bz,br1,near⟩ : ∃ B1 : Board V, ¬ Solves (Cart G K2Graph) (two A B1) (r,0) ∧ 2 ≤ B1 x1 ∧ 2 ≤ B1 z ∧ B1 r = 0 ∧
      ∀ t, Ne G B e t → B t / 2 ≤ B1 t / 2 - w t := by
    by_cases zx2 : z = x2
    · refine ⟨B,ctx.L.s.bad,p1,by rw [zx2]; exact p2,br,fun t nt => ?_⟩
      rw [w0 t (NN nt).2.1 (by rw [zx2]; exact (NN nt).2.2.1)]; omega
    · obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=Ov B) (fun v k => k) br (Ne.symm zx2) p2 (wb.resolve_left zx2)
      have oz := mz.1
      refine ⟨B1,l1,?_,by omega,?_,fun t nt => ?_⟩
      · rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
        · rw [q,c1,← q]; omega
        · have := u1 x1 n; omega
      · rw [s1 r (oh T.odd2).2.symm (oh oz).2.symm fun k => (oh k).2 rfl]; exact br
      · by_cases tz : t = z
        · rw [tz,wz,d1]; omega
        · rw [w0 t (NN nt).2.1 tz]; have := u1 t (NN nt).2.2.1; omega
  refine ctx.finish_near T l1 br1 ctx.L.s.ar (w:=w) (fun v => ?_) (w0 g (oh T.odd1).1.symm (oh mz.1).1.symm) (s:=x1) (by omega) (oh T.odd1).1 (oh T.odd1).2 path
    (k:=4) (Nat.le_trans (Nat.le_of_eq w4.symm) (near_left0 near)) (by omega)
  by_cases v1 : v = x1
  · rw [v1,w1]; omega
  · by_cases vz : v = z
    · rw [vz,wz]; omega
    · rw [w0 v v1 vz]; omega

open Classical in
/-- **A unit next to `e` lifts itself at `q`, one away unit lifts at `x1`, the other goes to `g`.** -/
theorem win_near (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (a1 : 1 ≤ A x1) {q : V} (nq : Ne G B e q) (way : Way G (fun v => 1 ≤ A v + (single x1 1 v + single q 1 v)) g x1) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have p1 := T.a1.1; have p2 := T.a2.1; have pq := nq.1
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega⟩
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=Md B y) (fun v k => k.1) br (oh T.odd2).1 p2 (ctx.x_to_g T.symm w4 noe)
  have bx : 2 ≤ B1 x1 := by
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · rw [q,c1,← q]; omega
    · have := u1 x1 n; omega
  have bq := u1 q (NN nq).2.2.1
  have qx1 := (NN nq).2.1
  refine ctx.finish_near T l1 (by rw [s1 r (oh T.odd2).2.symm ctx.gr'.symm fun k => (oh k.1).2 rfl]; exact br) ctx.L.s.ar (w:=fun v => single x1 1 v + single q 1 v)
    (fun v => ?_) (by simp only [single,if_neg (oh T.odd1).1.symm,if_neg (NN nq).2.2.2.2.2.1.symm]) (s:=x1) (by simp only [single,if_true]; omega) (oh T.odd1).1
    (oh T.odd1).2 way (k:=3) ?_ (by omega)
  · by_cases v1 : v = x1
    · have : v ≠ q := fun k => qx1 (k.symm.trans v1)
      simp only [single,if_pos v1,if_neg this]; rw [v1]; omega
    · by_cases vq : v = q
      · simp only [single,if_neg v1,if_pos vq]; rw [vq]; omega
      · simp only [single,if_neg v1,if_neg vq]; omega
  · have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B1 v / 2 - (single x1 1 v + single q 1 v)) (a:=q) fun v nv => by
      have := u1 v (NN nv).2.2.1
      have e1 : single x1 1 v = 0 := if_neg (NN nv).2.1
      omega
    omega

open Classical in
/-- **One site with both away units, and a unit next to `e` on the walk; another such unit goes to `g`.** -/
theorem win_bare (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (b5 : B x1 = 5) {q : V} (nq : Ne G B e q) (way : Way G (fun v => 1 ≤ A v + (single x1 2 v + single q 1 v)) g x1) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have pq := nq.1
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega⟩
  obtain ⟨t,nt,un⟩ := other_unit (k:=2) w4 nq
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=Md B y) (fun v k => k.1) br (NN nt).2.2.2.2.2.1 nt.1 (ctx.near_g T w4 noe nt)
  have bx := u1 x1 (NN nt).2.1.symm
  have qx1 := (NN nq).2.1
  have near : ∀ v, B v / 2 ≤ B1 v / 2 + single t 1 v := fun v => by
    by_cases vt : v = t
    · rw [vt,c1]; simp only [single,if_true]; omega
    · have := u1 v vt; omega
  have uq := un q; have nq1 := near q
  have e1 : single q 1 q = 1 := if_pos rfl
  rw [e1] at uq
  refine ctx.finish_near T l1 (by rw [s1 r (NN nt).2.2.2.2.1.symm ctx.gr'.symm fun k => (oh k.1).2 rfl]; exact br) ctx.L.s.ar (w:=fun v => single x1 2 v + single q 1 v)
    (fun v => ?_) (by simp only [single,if_neg (oh T.odd1).1.symm,if_neg (NN nq).2.2.2.2.2.1.symm]) (s:=x1) (by simp only [single,if_true]; omega) (oh T.odd1).1
    (oh T.odd1).2 way (k:=2) ?_ (by omega)
  · by_cases v1 : v = x1
    · have : v ≠ q := fun k => qx1 (k.symm.trans v1)
      simp only [single,if_pos v1,if_neg this]; rw [v1]; omega
    · by_cases vq : v = q
      · simp only [single,if_neg v1,if_pos vq]; rw [vq]; omega
      · simp only [single,if_neg v1,if_neg vq]; omega
  · have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B1 v / 2 - (single x1 2 v + single q 1 v)) (a:=q) (b:=t) fun v nv => by
      have := near v
      have e1 : single x1 2 v = 0 := if_neg (NN nv).2.1
      omega
    omega

open Classical in
/-- **`f` lifts two units of its own.** -/
theorem win_stack (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (b4 : 4 ≤ B f) (way : Way G (Sd A B y) g f) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have ef := ctx.C.ef
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r ∧ v ≠ f := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega,
    fun q => by rw [q] at o; omega⟩
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=Md B y) (fun v k => k.1) br (oh T.odd1).1 T.a1.1 (ctx.x_to_g T w4 noe)
  have bf : B1 f = B f := s1 f (oh T.odd1).2.2.symm ctx.gf.symm fun k => (oh k.1).2.2 rfl
  refine ctx.finish_near T l1 (by rw [s1 r (oh T.odd1).2.1.symm ctx.gr'.symm fun k => (oh k.1).2.1 rfl]; exact br) ctx.L.s.ar (w:=single f 2)
    (fun v => ?_) (if_neg ctx.gf) (s:=f) (by simp only [single,if_true]; omega) ctx.gf.symm ctx.C.fr (way.mono fun v k => by have := k.2; omega) (k:=2) ?_ (by omega)
  · by_cases v1 : v = f
    · simp only [single,if_pos v1]; rw [v1]; omega
    · simp only [single,if_neg v1]; omega
  · have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B1 v / 2 - single f 2 v) (a:=f) (b:=f) fun v nv => by
      have := u1 v (NN nv).2.1
      by_cases vf : v = f
      · simp only [single,if_pos vf]; omega
      · simp only [single,if_neg vf]; omega
    omega

open Classical in
/-- **A unit `s` next to `e` goes to the hole `q`, which the away units do not reach.** -/
theorem win_unit (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (noe : ¬ Way G (Ov B) r e) (a1 : 1 ≤ A x1) {q s : V} (mq : Md B y q) (ns : Ne G B e s) (sq : s ≠ q) (ws : Way G (Md B y) q s) (nx : ¬ Way G (Ov B) q x2) (q2 : q ≠ x2)
    (q1 : q ≠ x1) (way : Way G (fun v => 1 ≤ A v + (single x1 1 v + single q 1 v)) g x1) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have p1 := T.a1.1; have p2 := T.a2.1
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ g ∧ v ≠ r := fun {v} o => ⟨fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega⟩
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=fun v => Md B y v ∧ Way G (Md B y) q v) (fun v k => k.1.1) br sq ns.1 ws.keep
  have ap : ∀ {v}, Way G (Md B y) x2 v → Md B y v → ¬ Way G (Md B y) q v := fun a m b => nx (way_join (a.rev.mono fun _ k => k.1) m.1 (b.mono fun _ k => k.1))
  have o1 : ∀ v, Md B y v → Way G (Md B y) x2 v → B1 v = B v := fun v m w =>
    s1 v (fun k => ap w m (by rw [k]; exact ws)) (fun k => by rw [k] at w; exact nx (w.rev.mono fun _ k => k.1)) fun k => ap w m k.2
  have b2 : B1 x2 = B x2 := s1 x2 (NN ns).2.2.1.symm (Ne.symm q2) fun k => nx (k.2.mono fun _ k => k.1)
  have r1 : B1 r = 0 := by rw [s1 r (NN ns).2.2.2.2.1.symm (oh mq.1).2.symm fun k => (oh k.1.1).2 rfl]; exact br
  obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => Md B y v ∧ Way G (Md B y) x2 v) (fun v k => by rw [o1 v k.1 k.2]; exact k.1.1) r1 (oh T.odd2).1
    (by rw [b2]; exact p2) (Way.keep2 (ctx.x_to_g T.symm w4 noe))
  have bq : B2 q = B1 q := s2 q q2 (oh mq.1).1 fun k => nx (k.2.rev.mono fun _ k => k.1)
  have bx : 2 ≤ B2 x1 := by
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · have : B2 x1 = B2 x2 := by rw [q]
      rw [this,c2,b2,← q]; omega
    · have := u2 x1 n; have := u1 x1 (NN ns).2.1.symm; omega
  have oq := mq.1
  refine ctx.finish_near T l2 (by rw [s2 r (oh T.odd2).2.symm ctx.gr'.symm fun k => (oh k.1.1).2 rfl]; exact r1) ctx.L.s.ar (w:=fun v => single x1 1 v + single q 1 v)
    (fun v => ?_) (by simp only [single,if_neg (oh T.odd1).1.symm,if_neg (oh mq.1).1.symm]) (s:=x1) (by simp only [single,if_true]; omega) (oh T.odd1).1
    (oh T.odd1).2 way (k:=3) ?_ (by omega)
  · by_cases v1 : v = x1
    · have : v ≠ q := fun k => q1 (k.symm.trans v1)
      simp only [single,if_pos v1,if_neg this]; rw [v1]; omega
    · by_cases vq : v = q
      · simp only [single,if_neg v1,if_pos vq]; rw [vq]; omega
      · simp only [single,if_neg v1,if_neg vq]; omega
  · have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B2 v / 2 - (single x1 1 v + single q 1 v)) (a:=s) fun v nv => by
      have e1 : single x1 1 v = 0 := if_neg (NN nv).2.1
      have a2 := u2 v (NN nv).2.2.1
      by_cases vq : v = q
      · have e2 : single q 1 v = 1 := if_pos vq
        have e3 : B2 v = B v + 1 := by rw [vq,bq,d1]
        have o : B v % 2 = 1 := by rw [vq]; exact oq
        omega
      · have e2 : single q 1 v = 0 := if_neg vq
        by_cases vs : v = s
        · have : B1 v = B v - 2 := by rw [vs]; exact c1
          have e3 : single s 1 v = 1 := if_pos vs
          omega
        · have := u1 v vs; omega
    omega
end FarCtx
end Seven
#print axioms Seven.FarCtx.two_bare
#print axioms Seven.FarCtx.two_few
#print axioms Seven.FarCtx.win_solid
#print axioms Seven.FarCtx.win_hole
#print axioms Seven.FarCtx.win_near
#print axioms Seven.FarCtx.win_bare
#print axioms Seven.FarCtx.win_stack
#print axioms Seven.FarCtx.win_unit
