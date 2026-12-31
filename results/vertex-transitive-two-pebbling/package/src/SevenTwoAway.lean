import SevenTwoTools

/-! # Two units away from the near centre (`FarLeft 2`): setup and the case where `f` reaches `h` around `y`
    `two_away`: two away units at `x1`, `x2` (one site with five pebbles, or two sites with three). They touch `f` and one site `y` with one pebble next
    to `h`, and `y` cuts both off `h`. Four units stay next to `e`.
    `no_near_high`: if `e` is not joined to the root, no pair next to `e` reaches `h` around `y`.
    `two_high`: if moreover `f` reaches `h` around `y`, the board wins. -/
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

/-- Odd sites. -/
abbrev Ov (B : Board V) : V → Prop := fun v => B v % 2 = 1
/-- Odd sites without `y`. -/
abbrev Md (B : Board V) (y : V) : V → Prop := fun v => B v % 2 = 1 ∧ v ≠ y

open Classical in
theorem near_left {F : V → Prop} {u v : V → Nat} {a b : V} (h : ∀ t, F t → u t ≤ v t + single a 1 t + single b 1 t) :
    total G.verts (fun t => if F t then u t else 0) ≤ total G.verts (fun t => if F t then v t else 0) + 2 := by
  have k := total_le_total (xs:=G.verts) (f:=fun t => if F t then u t else 0)
    (g:=fun t => ((if F t then v t else 0) + if t = a then 1 else 0) + if t = b then 1 else 0) fun t _ => by
      by_cases ft : F t
      · have := h t ft
        simp only [single] at this
        rw [if_pos ft,if_pos ft]; exact this
      · rw [if_neg ft]; exact Nat.zero_le _
  rw [total_add,total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at k
  exact k

open Classical in
theorem near_left1 {F : V → Prop} {u v : V → Nat} {a : V} (h : ∀ t, F t → u t ≤ v t + single a 1 t) :
    total G.verts (fun t => if F t then u t else 0) ≤ total G.verts (fun t => if F t then v t else 0) + 1 := by
  have k := total_le_total (xs:=G.verts) (f:=fun t => if F t then u t else 0)
    (g:=fun t => (if F t then v t else 0) + if t = a then 1 else 0) fun t _ => by
      by_cases ft : F t
      · have := h t ft
        simp only [single] at this
        rw [if_pos ft,if_pos ft]; exact this
      · rw [if_neg ft]; exact Nat.zero_le _
  rw [total_add,total_ite_eq G.nodup (G.complete a)] at k
  exact k

open Classical in
theorem near_left0 {F : V → Prop} {u v : V → Nat} (h : ∀ t, F t → u t ≤ v t) :
    total G.verts (fun t => if F t then u t else 0) ≤ total G.verts (fun t => if F t then v t else 0) := total_le_total fun t _ => by
  by_cases ft : F t
  · rw [if_pos ft,if_pos ft]; exact h t ft
  · rw [if_neg ft]; exact Nat.zero_le _

open Classical in
/-- Three donor pebbles at `g` and two units next to `e`: a win. -/
theorem finish_g (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {e g : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) {F : V → Prop}
    (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r) (two' : 2 ≤ total G.verts (fun t => if F t then B t / 2 else 0)) (Bg : 3 ≤ B g) : False := by
  have eg' : e ≠ g := adj_ne eg
  have gr' : g ≠ r := adj_ne gr
  obtain ⟨t,ft,pt⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun t => B t / 2) (by omega)
  obtain ⟨te,tg,tr⟩ := hF t ft
  have te' : t ≠ e := adj_ne te
  have l1 : ¬ Solves (Cart G K2Graph) (two A (hop B t e)) (r,0) := fun q => bad (hop1 te (by omega) q)
  have k := drop_one (G:=G) (F:=F) (u:=fun v => B v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  obtain ⟨t',ft',pt'⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun v => B v / 2 - single t 1 v) (by omega)
  obtain ⟨te1,tg1,tr1⟩ := hF t' ft'
  have te1' : t' ≠ e := adj_ne te1
  have p' : 2 ≤ hop B t e t' := by
    by_cases q : t' = t
    · simp only [hop,if_pos q]; simp only [single,if_pos q] at pt'; rw [q] at pt' ⊢; omega
    · simp only [hop,if_neg q,if_neg te1']; omega
  have l2 := fun q => l1 (hop1 te1 p' q)
  have e2 : 2 ≤ hop (hop B t e) t' e e := by simp only [hop,if_neg te1'.symm,if_neg te'.symm,if_true]; omega
  have l3 := fun q => l2 (hop1 eg e2 q)
  have g4 : 4 ≤ hop (hop (hop B t e) t' e) e g g := by simp only [hop,if_neg eg'.symm,if_neg tg1.symm,if_neg tg.symm,if_true]; omega
  have l4 := fun q => l3 (hop1 gr (by omega) q)
  refine l4 (hop1 gr (by simp only [hop,if_true] at g4 ⊢; omega) (done1 ?_))
  simp only [hop,if_neg gr'.symm,if_true]; omega

namespace FarCtx
variable {c : Connected G} {e f g h : V}

/-- What weight two gives. -/
structure TwoAway (G : Graph V) (r : V) (B : Board V) (e f h x1 x2 y : V) : Prop where
  a1 : Away G B e x1
  a2 : Away G B e x2
  count : (x1 = x2 ∧ B x1 = 5) ∨ (x1 ≠ x2 ∧ B x1 = 3 ∧ B x2 = 3)
  f1 : G.adj x1 f
  f2 : G.adj x2 f
  hr : G.adj h r
  neh : ¬ G.adj e h
  by1 : B y = 1
  y1 : G.adj x1 y
  y2 : G.adj x2 y
  yh : G.adj y h
  sole : ∀ v, Away G B e v → v = x1 ∨ v = x2
  cut1 : ¬ Way G (Md B y) h x1
  cut2 : ¬ Way G (Md B y) h x2

theorem TwoAway.symm {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y) : TwoAway G r B e f h x2 x1 y :=
  ⟨T.a2,T.a1,T.count.imp (fun q => ⟨q.1.symm,by rw [← q.1]; exact q.2⟩) fun q => ⟨q.1.symm,q.2.2,q.2.1⟩,T.f2,T.f1,T.hr,T.neh,T.by1,T.y2,T.y1,T.yh,
    fun v a => (T.sole v a).symm,T.cut2,T.cut1⟩

theorem TwoAway.odd1 {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y) : B x1 % 2 = 1 := by rcases T.count with q | q <;> omega
theorem TwoAway.odd2 {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y) : B x2 % 2 = 1 := T.symm.odd1

theorem TwoAway.units {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y) : ∀ v, single x1 1 v + single x2 1 v ≤ B v / 2 := fun v => by
  rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
  · subst q
    by_cases v1 : v = x1
    · simp only [single,if_pos v1]; rw [v1]; omega
    · simp only [single,if_neg v1]; omega
  · by_cases v1 : v = x1
    · have v2 : v ≠ x2 := fun q => n (v1.symm.trans q)
      simp only [single,if_pos v1,if_neg v2]; rw [v1]; omega
    · by_cases v2 : v = x2
      · simp only [single,if_neg v1,if_pos v2]; rw [v2]; omega
      · simp only [single,if_neg v1,if_neg v2]; omega

open Classical in
theorem two_away (ctx : FarCtx G c r A B e f g h) (w2 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) = 2) :
    (∃ x1 x2 y, TwoAway G r B e f h x1 x2 y) ∧ total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4 := by
  have w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4 := by
    have := ctx.w_e_eq
    have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
        total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) := total_congr fun t _ => ite_any _ _ _ _
    have eq2 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) =
        total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) := total_congr fun t _ => ite_any _ _ _ _
    omega
  refine ⟨?_,w4⟩
  have br := ctx.L.s.br
  have off : ∀ {x z : V}, 2 ≤ B x → B z = 0 → x ≠ z := fun px z q => by rw [q,z] at px; omega
  have nea : ∀ {x t : V}, Away G B e x → Ne G B e t → t ≠ x := fun a n q => a.2.1 (q ▸ n.2)
  let k : V → Nat := fun x => if Away G B e x then B x / 2 else 0
  have kk : ∀ {x}, Away G B e x → k x = B x / 2 := fun a => if_pos a
  have one : ∀ x, k x ≤ total G.verts k := fun x => le_total_of_mem (f:=k) (G.complete x)
  have w2' : total G.verts k = 2 := w2
  obtain ⟨x1,ax1,_⟩ := exists_of_total_pos (G:=G) (P:=Away G B e) (f:=fun x => B x / 2) (by omega)
  obtain ⟨ox1,_,f1,hr,neh,y,by1,y1,yh⟩ := ctx.away_facts ax1.1 ax1.2.1 ax1.2.2
  have p1 := ax1.1
  have b1 := one x1; rw [kk ax1] at b1
  have oh : ∀ {v}, B v % 2 = 1 → v ≠ e ∧ v ≠ g ∧ v ≠ r ∧ v ≠ h := fun {v} o =>
    ⟨fun q => by rw [q,ctx.be0] at o; omega,fun q => by rw [q,ctx.bg0] at o; omega,fun q => by rw [q,br] at o; omega,fun q => by rw [q,ctx.bh0] at o; omega⟩
  by_cases big : 4 ≤ B x1
  · have b5 : B x1 = 5 := by omega
    obtain ⟨z,zx,nz⟩ := menger_B_stack_cut (w:=h) (x:=x1) ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr ctx.hr_ne big (off p1 ctx.bh0) (off p1 ctx.be0) (off p1 ctx.bg0)
      (off p1 br) (F:=Ne G B e) (fun t ht => ⟨ht.2,off ht.1 ctx.bg0,off ht.1 br,off ht.1 ctx.bh0⟩)
      (Nat.le_trans (Nat.le_of_eq w4.symm) (Nat.le_of_eq (tot_eq _ _ fun t ht => by simp only [single,if_neg (nea ax1 ht)]; omega)))
      (S:=fun v => B v % 2 = 1 ∧ v ≠ x1) (fun v hv => ⟨hv.1,(oh hv.1).1,(oh hv.1).2.1,(oh hv.1).2.2.1,(oh hv.1).2.2.2⟩) (.inr (.inl hr))
    have zy : z = y := Classical.byContradiction fun n => nz (.step y1 ⟨⟨by omega,(adj_ne y1).symm⟩,fun q => n q.symm⟩ (.edge yh))
    have cut : ¬ Way G (Md B y) h x1 := fun p => by
      refine nz ?_
      have conv : Way G (fun v => Md B y v ∧ ¬ v = x1) h x1 → Way G (fun v => (B v % 2 = 1 ∧ v ≠ x1) ∧ v ≠ z) h x1 :=
        fun q => q.mono fun _ k => ⟨⟨k.1.1,k.2⟩,zy ▸ k.1.2⟩
      rcases meet_at x1 p.rev with q | q
      · exact conv q.rev
      · exact conv q.rev
    refine ⟨x1,x1,y,ax1,ax1,.inl ⟨rfl,b5⟩,f1,f1,hr,neh,by1,y1,y1,yh,fun v av => .inl (Classical.byContradiction fun ne => ?_),cut,cut⟩
    have := pay_two (G:=G) (k:=k) ne; rw [kk av,kk ax1] at this; have := av.1; omega
  · have b3 : B x1 = 3 := by omega
    have drop := drop_one (G:=G) (F:=Away G B e) (u:=fun v => B v / 2) (W:=single x1 1) (x:=x1) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
    obtain ⟨x2,ax2,pos⟩ := exists_of_total_pos (G:=G) (P:=Away G B e) (f:=fun v => B v / 2 - single x1 1 v) (by omega)
    have n12 : x1 ≠ x2 := fun q => by rw [← q] at pos; simp only [single,if_true] at pos; omega
    obtain ⟨ox2,_,f2,_,_,y',by1',y2',yh'⟩ := ctx.away_facts ax2.1 ax2.2.1 ax2.2.2
    have two2 := pay_two (G:=G) (k:=k) n12; rw [kk ax1,kk ax2] at two2
    have p2 := ax2.1
    have b3' : B x2 = 3 := by omega
    obtain ⟨z,z1,z2⟩ := ctx.door_cut (w:=h) (.inr ⟨rfl,hr⟩) n12 p1 p2
      (Nat.le_trans (Nat.le_of_eq w4.symm) (Nat.le_of_eq (tot_eq _ _ fun t ht => by simp only [addBoard,single,if_neg (nea ax1 ht),if_neg (nea ax2 ht)]; omega)))
    have go1 : z ≠ x1 → z = y := fun n => Classical.byContradiction fun k => z1 n (.step y1 ⟨by omega,fun q => k q.symm⟩ (.edge yh))
    have go2 : z ≠ x2 → z = y' := fun n => Classical.byContradiction fun k => z2 n (.step y2' ⟨by omega,fun q => k q.symm⟩ (.edge yh'))
    have zx1 : z ≠ x1 := fun q => by have := go2 (q ▸ n12); rw [q] at this; rw [this] at b3; omega
    have zx2 : z ≠ x2 := fun q => by have := go1 (q ▸ n12.symm); rw [q] at this; rw [this] at b3'; omega
    have e1 := go1 zx1
    have e2 := go2 zx2
    subst e1; subst e2
    refine ⟨x1,x2,z,ax1,ax2,.inr ⟨n12,b3,b3'⟩,f1,f2,hr,neh,by1,y1,y2',yh,fun v av => Classical.byContradiction fun no => ?_,z1 zx1,z2 zx2⟩
    have h3 := pay_three (G:=G) (k:=k) (fun q : v = x1 => no (.inl q)) (fun q : v = x2 => no (.inr q)) n12
    rw [kk av,kk ax1,kk ax2] at h3; have := av.1; omega

/-- A walk in `H` ends in `H` without `f`, or reaches `f` first. -/
theorem to_f {P : V → Prop} {w x : V} (p : Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ P v) w x) :
    Way G (fun v => B v % 2 = 1 ∧ P v) w x ∨ Way G (fun v => B v % 2 = 1 ∧ P v) f x := by
  rcases first_hole (Z:=fun v => v = f) p with q | ⟨z,_,zf,q,_⟩
  · exact .inl (q.mono fun _ k => ⟨k.1.1.resolve_right k.2,k.1.2⟩)
  · exact .inr (zf ▸ q.mono fun _ k => ⟨k.1.1.resolve_right k.2,k.1.2⟩)

open Classical in
/-- A second unit next to `e`. -/
theorem other_unit {k : Nat} (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = k + 2) {t : V} (nt : Ne G B e t) :
    ∃ t', Ne G B e t' ∧ ∀ v, single t 1 v + single t' 1 v ≤ B v / 2 := by
  have drop := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  obtain ⟨t',nt',pos⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => B v / 2 - single t 1 v) (by omega)
  refine ⟨t',nt',fun v => ?_⟩
  have p := nt.1; have p' := nt'.1
  by_cases v' : v = t'
  · rw [v']; simp only [single,if_true] at pos ⊢; omega
  · by_cases v1 : v = t
    · simp only [single,if_neg v',if_pos v1]; rw [v1]; omega
    · simp only [single,if_neg v',if_neg v1]; omega

open Classical in
theorem away_nr (ctx : FarCtx G c r A B e f g h) {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y)
    (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4) : ¬ Way G (Ov B) r x1 := by
  refine ctx.no_root_way T.a1.1 T.odd1 (Nat.le_trans (Nat.le_of_eq w4.symm) (Nat.le_of_eq (tot_eq _ _ fun t ht => ?_)))
  have tx : t ≠ x1 := fun q => T.a1.2.1 (q ▸ ht.2)
  rw [if_neg tx]

/-- A pair next to `e` that is joined to the root joins `e`. -/
theorem near_nr (noe : ¬ Way G (Ov B) r e) {t : V} (nt : Ne G B e t) (ot : B t % 2 = 1) : ¬ Way G (Ov B) r t := fun w => noe (.step (G.symm nt.2) ot w)

/-- What `x1` and the sites of a pair next to `e` are not. -/
theorem sites2 (ctx : FarCtx G c r A B e f g h) {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y) :
    y ≠ x1 ∧ y ≠ x2 ∧ y ≠ f ∧ y ≠ h ∧ y ≠ r ∧ y ≠ g ∧ (∀ {t}, Ne G B e t → t ≠ y ∧ t ≠ x1 ∧ t ≠ x2 ∧ t ≠ h ∧ t ≠ r ∧ t ≠ g ∧ t ≠ e) := by
  have b := T.by1; have p1 := T.a1.1; have p2 := T.a2.1
  have bh := ctx.bh0; have bg := ctx.bg0; have br := ctx.L.s.br; have be := ctx.be0; have ef := ctx.C.ef
  have off : ∀ {x z : V}, B x ≠ B z → x ≠ z := fun k q => k (q ▸ rfl)
  refine ⟨off (by omega),off (by omega),off (by omega),off (by omega),off (by omega),off (by omega),fun {t} nt => ?_⟩
  have := nt.1
  exact ⟨off (by omega),fun q => T.a1.2.1 (q ▸ nt.2),fun q => T.a2.2.1 (q ▸ nt.2),off (by omega),off (by omega),off (by omega),off (by omega)⟩

open Classical in
theorem x_to_g (ctx : FarCtx G c r A B e f g h) {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y)
    (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4) (noe : ¬ Way G (Ov B) r e) : Way G (Md B y) g x1 := by
  have N := ctx.sites2 T
  rcases ctx.gate_t noe T.odd1 (ctx.away_nr T w4) N.1 (adj_ne T.f1) with q | q
  · exact q
  · exact (T.cut1 q).elim

open Classical in
/-- No pair next to `e` reaches `h` around `y`. -/
theorem no_near_high (ctx : FarCtx G c r A B e f g h) {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y)
    (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4) (noe : ¬ Way G (Ov B) r e) {t : V} (nt : Ne G B e t) : ¬ Way G (Md B y) h t := fun wt => by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  obtain ⟨ty,tx1,tx2,th,tr,tg,te⟩ := NN nt
  have br := ctx.L.s.br
  have p1 := T.a1.1
  have bh := ctx.bh0
  have mh : ∀ {v}, B v % 2 = 1 → v ≠ h ∧ v ≠ g := fun {v} o => ⟨fun q => by rw [q,bh] at o; omega,fun q => by rw [q,ctx.bg0] at o; omega⟩
  have x1h := (mh T.odd1).1
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=fun v => v = y) (fun v k => by rw [k,T.by1]) br x1h p1 (.step T.y1 rfl (.edge T.yh))
  have o1 : ∀ v, v ≠ y → v ≠ h → B1 v % 2 = B v % 2 := fun v vy vh => by
    by_cases q : v = x1
    · rw [q,c1]; omega
    · rw [s1 v q vh vy]
  have r1 : B1 r = 0 := by rw [s1 r (fun q => by rw [← q,br] at p1; omega) ctx.hr_ne.symm yr.symm]; exact br
  obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => Md B y v ∧ Way G (Md B y) h v) (fun v k => by rw [o1 v k.1.2 (mh k.1.1).1]; exact k.1.1) r1 th
    (by rw [s1 t tx1 th ty]; exact nt.1) wt.keep
  have wx := ctx.x_to_g T.symm w4 noe
  have apart : ∀ {v}, Md B y v → Way G (Md B y) h v → Way G (Md B y) x2 v → False := fun m a b => T.cut2 (way_join b.rev m a)
  have nS2 : ¬ (Md B y x2 ∧ Way G (Md B y) h x2) := fun k => T.cut2 k.2
  have x2h := (mh T.odd2).1
  have px2 : 2 ≤ B2 x2 := by
    rw [s2 x2 tx2.symm x2h nS2]
    rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
    · rw [← q,c1]; omega
    · rw [s1 x2 n.symm x2h yx2.symm]; omega
  have r2 : B2 r = 0 := by rw [s2 r tr.symm ctx.hr_ne.symm fun k => by have := k.1.1; rw [br] at this; omega]; exact r1
  obtain ⟨B3,l3,c3,d3,u3,s3⟩ := push_unit l2 (S:=fun v => Md B y v ∧ Way G (Md B y) x2 v) (fun v k => by
      have vt : v ≠ t := fun q => apart k.1 (by rw [q]; exact wt) k.2
      rw [s2 v vt (mh k.1.1).1 fun j => apart k.1 j.2 k.2,o1 v k.1.2 (mh k.1.1).1]; exact k.1.1) r2 (mh T.odd2).2 px2 (Way.keep2 wx)
  have hg := ctx.hg_ne
  refine finish_two l3 ctx.C.er ctx.eg ctx.gr T.hr ctx.he_ne.symm hg.symm (F:=Ne G B e) (fun v k => ⟨k.2,(NN k).2.2.2.2.2.1,(NN k).2.2.2.2.1,(NN k).2.2.2.1⟩) ?_
    (by rw [d3]; omega) (by rw [s3 h x2h.symm hg fun k => (mh k.1.1).1 rfl,d2,d1]; omega)
  have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B3 v / 2) (a:=t) fun v k => by
    obtain ⟨vy,vx1,vx2,vh,_⟩ := NN k
    have a1 := u1 v vx1; have a3 := u3 v vx2
    by_cases vt : v = t
    · have : B2 v = B1 v - 2 := by rw [vt]; exact c2
      have e1 : single t 1 v = 1 := if_pos vt
      rw [e1]; omega
    · have := u2 v vt; omega
  have same : total G.verts (fun t => if Ne G B e t then B3 t / 2 else 0) = total G.verts (fun t => if Ne G B e t then B3 t / 2 else 0) := rfl
  omega

/-- A full `f` is next to `e`. -/
theorem f_near (ctx : FarCtx G c r A B e f g h) (bf : 2 ≤ B f) : Ne G B e f :=
  ⟨bf,Classical.byContradiction fun n => (ctx.away_facts bf n ctx.C.ne.symm).2.1 rfl⟩

open Classical in
/-- **`f` does not reach `h` around `y`.** -/
theorem two_high (ctx : FarCtx G c r A B e f g h) {x1 x2 y : V} (T : TwoAway G r B e f h x1 x2 y)
    (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4) (noe : ¬ Way G (Ov B) r e) : ¬ Way G (Md B y) h f := fun wf => by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have bh := ctx.bh0
  have ef := ctx.C.ef
  by_cases bf : 2 ≤ B f
  · exact ctx.no_near_high T w4 noe (ctx.f_near bf) wf
  have bf0 : B f = 0 := by omega
  have mh : ∀ {v}, B v % 2 = 1 → v ≠ h ∧ v ≠ g ∧ v ≠ f ∧ v ≠ r := fun {v} o => ⟨fun q => by rw [q,bh] at o; omega,fun q => by rw [q,ctx.bg0] at o; omega,
    fun q => by rw [q] at o; omega,fun q => by rw [q,br] at o; omega⟩
  have hg := ctx.hg_ne
  have nf : ∀ {t}, Ne G B e t → t ≠ f := fun nt q => by have := nt.1; rw [q] at this; omega
  have m1 : Md B y x1 := ⟨T.odd1,yx1.symm⟩
  have m2 : Md B y x2 := ⟨T.odd2,yx2.symm⟩
  -- a unit next to `e`: around `y` and any other site it reaches `g` or `f`
  have gt : ∀ {t}, Ne G B e t → ∀ z, z ≠ t → Way G (fun v => B v % 2 = 1 ∧ v ≠ y ∧ v ≠ z) g t ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ y ∧ v ≠ z) f t := fun {t} nt z zt => by
    apply Classical.byContradiction; intro no
    have ot := ctx.near_odd bf0 nt
    refine ctx.two_gate noe (.inl ot) (near_nr noe nt ot) (NN nt).1.symm zt (fun p => ?_) fun p => ?_
    · exact no (to_f (P:=fun v => v ≠ y ∧ v ≠ z) p)
    · rcases to_f (P:=fun v => v ≠ y ∧ v ≠ z) p with q | q
      · exact ctx.no_near_high T w4 noe nt (q.mono fun _ k => ⟨k.1,k.2.1⟩)
      · exact no (.inr q)
  have gg : ∀ {t}, Ne G B e t → Way G (Md B y) g t := fun {t} nt => by
    rcases ctx.gate_t noe (ctx.near_odd bf0 nt) (near_nr noe nt (ctx.near_odd bf0 nt)) (NN nt).1.symm (nf nt) with q | q
    · exact q
    · exact (ctx.no_near_high T w4 noe nt q).elim
  have hx1 := (mh T.odd1).1
  by_cases some : ∃ t, Ne G B e t ∧ Way G (Md B y) f t
  · -- one unit at `f`, one at `g`, from the pairs next to `e`
    obtain ⟨t,nt,tf⟩ := some
    obtain ⟨t',nt',un⟩ := other_unit (k:=2) w4 nt
    have keep : ∀ {t z s}, Ne G B e t → Way G (fun v => Md B y v ∧ v ≠ z) s t → Way G (fun v => (Md B y v ∧ ¬ Way G (Md B y) h v) ∧ v ≠ z) s t := fun {t z s} nt w =>
      (Way.keep2 w).mono fun v k => ⟨⟨k.1.1,fun q => ctx.no_near_high T w4 noe nt (way_join (k.2.rev.mono fun _ j => j.1) k.1.1 q)⟩,k.1.2⟩
    have keep' : ∀ {t s}, Ne G B e t → Way G (Md B y) s t → Way G (fun v => Md B y v ∧ ¬ Way G (Md B y) h v) s t := fun {t s} nt w =>
      (Way.keep2 w).mono fun v k => ⟨k.1,fun q => ctx.no_near_high T w4 noe nt (way_join k.2.rev k.1 q)⟩
    obtain ⟨B1,i,l1,u1,s1,k1,sum⟩ := flow_two ctx.L.s.bad (a:=t) (b:=t') (Pass:=fun v => Md B y v ∧ ¬ Way G (Md B y) h v) (Sink:=fun v => v = f ∨ v = g) (cs:=fun _ => 1)
      un (fun v k => k.1.1) (fun v k => by
        rcases k with k | k
        · subst k; exact ⟨(nf nt).symm,(nf nt').symm,ctx.C.fr,Nat.le_refl _⟩
        · subst k; exact ⟨(NN nt).2.2.2.2.2.1.symm,(NN nt').2.2.2.2.2.1.symm,ctx.gr',Nat.le_refl _⟩) br
      (fun z zt _ => by
        by_cases zg : z = g
        · exact ⟨f,.inl rfl,fun q => ctx.gf (zg.symm.trans q.symm),keep nt (tf.mono fun v k => ⟨k,fun q => (mh k.1).2.1 (q.trans zg)⟩)⟩
        · by_cases zf : z = f
          · exact ⟨g,.inr rfl,fun q => zg q.symm,keep nt ((gg nt).mono fun v k => ⟨k,fun q => (mh k.1).2.2.1 (q.trans zf)⟩)⟩
          · rcases gt nt z zt with q | q
            · exact ⟨g,.inr rfl,fun q => zg q.symm,keep nt (q.mono fun _ k => ⟨⟨k.1,k.2.1⟩,k.2.2⟩)⟩
            · exact ⟨f,.inl rfl,fun q => zf q.symm,keep nt (q.mono fun _ k => ⟨⟨k.1,k.2.1⟩,k.2.2⟩)⟩)
      ⟨g,.inr rfl,keep' nt' (gg nt')⟩
    have both : i f = 1 ∧ i g = 1 := by
      have a := (k1 f (.inl rfl)).1; have b := (k1 g (.inr rfl)).1
      have fg : f ≠ g := ctx.gf.symm
      have s : total G.verts (fun v => (if v = f then i f else 0) + if v = g then i g else 0) = 2 := by
        refine Eq.trans (total_congr fun v _ => ?_) sum
        by_cases vf : v = f
        · subst vf; simp only [true_or,if_true,if_neg fg]; omega
        · by_cases vg : v = g
          · subst vg; simp only [or_true,if_true,if_neg vf]; omega
          · simp only [vf,vg,or_self,if_false]
      rw [total_add,total_ite_eq G.nodup (G.complete f),total_ite_eq G.nodup (G.complete g)] at s
      omega
    have f1 : B1 f = 1 := by rw [(k1 f (.inl rfl)).2,both.1,bf0]
    have g1 : B1 g = 1 := by rw [(k1 g (.inr rfl)).2,both.2,ctx.bg0]
    have ns : ∀ {v}, v ≠ f → v ≠ g → ¬ (v = f ∨ v = g) := fun a b q => q.elim a b
    have off0 : ∀ {v}, B v % 2 = 0 → v ≠ f → v ≠ g → B1 v = B v := fun {v} z vf vg =>
      s1 v (fun k => by have := k.1.1; omega) (ns vf vg) (fun q => by have := ctx.near_odd bf0 nt; rw [← q] at this; omega) fun q => by have := ctx.near_odd bf0 nt'; rw [← q] at this; omega
    have y1 : B1 y = 1 := by rw [s1 y (fun k => k.1.2 rfl) (ns yf yg) (NN nt).1.symm (NN nt').1.symm]; exact T.by1
    have h1 : B1 h = 0 := by rw [off0 (by rw [bh]) ctx.hf_ne hg]; exact bh
    have r1 : B1 r = 0 := by rw [off0 (by rw [br]) ctx.C.fr.symm ctx.gr'.symm]; exact br
    have ux : ∀ {v}, v ≠ f → v ≠ g → v ≠ t → v ≠ t' → B v / 2 ≤ B1 v / 2 := fun {v} a b d d' => by
      have := u1 v (ns a b); simp only [single,if_neg d,if_neg d'] at this; omega
    have x1u := ux (mh T.odd1).2.2.1 (mh T.odd1).2.1 (NN nt).2.1.symm (NN nt').2.1.symm
    have x2u := ux (mh T.odd2).2.2.1 (mh T.odd2).2.1 (NN nt).2.2.1.symm (NN nt').2.2.1.symm
    have px1 := T.a1.1; have px2 := T.a2.1
    -- `x1 - y - h`
    obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => v = y) (fun v k => by rw [k,y1]) r1 hx1 (by omega) (.step T.y1 rfl (.edge T.yh))
    have x2' : 2 ≤ B2 x2 := by
      rcases T.count with ⟨q,b⟩ | ⟨n,b,b'⟩
      · rw [← q,c2]; omega
      · rw [s2 x2 n.symm (mh T.odd2).1 yx2.symm]; omega
    have f2 : B2 f = 1 := by rw [s2 f (adj_ne T.f1).symm ctx.hf_ne.symm yf.symm]; exact f1
    have l3 : ¬ Solves (Cart G K2Graph) (two A (hop B2 x2 f)) (r,0) := fun q => l2 (hop1 T.f2 x2' q)
    have o3 : ∀ v, v ≠ x2 → v ≠ f → hop B2 x2 f v = B2 v := fun v a b => by simp only [hop,if_neg a,if_neg b]
    have f3 : hop B2 x2 f f = 2 := by simp only [hop,if_neg (adj_ne T.f2).symm,if_true]; omega
    have r3 : hop B2 x2 f r = 0 := by
      rw [o3 r (mh T.odd2).2.2.2.symm ctx.C.fr.symm,s2 r (mh T.odd1).2.2.2.symm ctx.hr_ne.symm yr.symm]; exact r1
    obtain ⟨B4,l4,c4,d4,u4,s4⟩ := push_unit l3 (S:=fun v => Md B y v ∧ Way G (Md B y) h v) (fun v k => by
      have v1 : v ≠ x1 := fun q => T.cut1 (q ▸ k.2)
      have v2 : v ≠ x2 := fun q => T.cut2 (q ▸ k.2)
      have vt : v ≠ t := fun q => ctx.no_near_high T w4 noe nt (q ▸ k.2)
      have vt' : v ≠ t' := fun q => ctx.no_near_high T w4 noe nt' (q ▸ k.2)
      have m := mh k.1.1
      rw [o3 v v2 m.2.2.1,s2 v v1 m.1 k.1.2,s1 v (fun j => j.2 k.2) (ns m.2.2.1 m.2.1) vt vt']; exact k.1.1) r3 ctx.hf_ne.symm (by omega) wf.keep
    refine finish_two l4 ctx.C.er ctx.eg ctx.gr T.hr ctx.he_ne.symm hg.symm (F:=Ne G B e) (fun v k => ⟨k.2,(NN k).2.2.2.2.2.1,(NN k).2.2.2.2.1,(NN k).2.2.2.1⟩) ?_
      (by
        rw [s4 g ctx.gf hg.symm fun k => (mh k.1.1).2.1 rfl,o3 g (mh T.odd2).2.1.symm ctx.gf,s2 g (mh T.odd1).2.1.symm hg.symm yg.symm]; omega)
      (by rw [d4,o3 h (mh T.odd2).1.symm ctx.hf_ne,d2]; omega)
    have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B4 v / 2) (a:=t) (b:=t') fun v k => by
      obtain ⟨vy,vx1,vx2,vh,vr,vg,ve⟩ := NN k
      have a1 := u1 v (ns (nf k) vg); have a2 := u2 v vx1; have a4 := u4 v (nf k)
      rw [o3 v vx2 (nf k)] at a4; omega
    omega
  · -- the pairs next to `e` are apart from `f`: three units at `g`
    have nof : ∀ {t}, Ne G B e t → ¬ Way G (Md B y) f t := fun nt w => some ⟨_,nt,w⟩
    obtain ⟨t,nt,_⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => B v / 2) (by omega)
    obtain ⟨t',nt',un⟩ := other_unit (k:=2) w4 nt
    have keep : ∀ {t z s}, Ne G B e t → Way G (fun v => Md B y v ∧ v ≠ z) s t → Way G (fun v => (Md B y v ∧ ¬ Way G (Md B y) f v) ∧ v ≠ z) s t := fun {t z s} nt w =>
      (Way.keep2 w).mono fun v k => ⟨⟨k.1.1,fun q => nof nt (way_join (k.2.rev.mono fun _ j => j.1) k.1.1 q)⟩,k.1.2⟩
    have keep' : ∀ {t s}, Ne G B e t → Way G (Md B y) s t → Way G (fun v => Md B y v ∧ ¬ Way G (Md B y) f v) s t := fun {t s} nt w =>
      (Way.keep2 w).mono fun v k => ⟨k.1,fun q => nof nt (way_join k.2.rev k.1 q)⟩
    obtain ⟨B1,i,l1,u1,s1,k1,sum⟩ := flow_two ctx.L.s.bad (a:=t) (b:=t') (Pass:=fun v => Md B y v ∧ ¬ Way G (Md B y) f v) (Sink:=fun v => v = g) (cs:=fun _ => 2)
      un (fun v k => k.1.1) (fun v k => by subst k; exact ⟨(NN nt).2.2.2.2.2.1.symm,(NN nt').2.2.2.2.2.1.symm,ctx.gr',by omega⟩) br
      (fun z zt big => by
        have zg : z ≠ g := fun q => big ⟨q,Nat.le_refl _⟩
        rcases gt nt z zt with q | q
        · exact ⟨g,rfl,zg.symm,keep nt (q.mono fun _ k => ⟨⟨k.1,k.2.1⟩,k.2.2⟩)⟩
        · exact (nof nt (q.mono fun _ k => ⟨k.1,k.2.1⟩)).elim)
      ⟨g,rfl,keep' nt' (gg nt')⟩
    have sum' : total G.verts (fun v => if v = g then i g else 0) = 2 := Eq.trans (total_congr fun v _ => by
      by_cases vg : v = g
      · rw [if_pos vg,if_pos vg,vg]
      · rw [if_neg vg,if_neg vg]) sum
    rw [total_ite_eq G.nodup (G.complete g)] at sum'
    have g1 : B1 g = 2 := by rw [(k1 g rfl).2,sum',ctx.bg0]
    have r1 : B1 r = 0 := by
      rw [s1 r (fun k => (mh k.1.1).2.2.2 rfl) ctx.gr'.symm (NN nt).2.2.2.2.1.symm (NN nt').2.2.2.2.1.symm]; exact br
    have toF : ∀ {v}, Way G (Md B y) x1 v → Way G (Md B y) f v := fun w => w.snoc m1 T.f1
    have same : ∀ {v}, Md B y v → Way G (Md B y) f v → B1 v = B v := fun {v} m w =>
      s1 v (fun k => k.2 w) (mh m.1).2.1 (fun q => nof nt (q ▸ w)) fun q => nof nt' (q ▸ w)
    have x1s := same m1 (.edge T.f1)
    have wx := ctx.x_to_g T w4 noe
    obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => Md B y v ∧ Way G (Md B y) x1 v) (fun v k => by rw [same k.1 (toF k.2)]; exact k.1.1) r1 (mh T.odd1).2.1
      (by rw [x1s]; exact T.a1.1) (Way.keep2 wx)
    refine finish_g l2 ctx.C.er ctx.eg ctx.gr (F:=Ne G B e) (fun v k => ⟨k.2,(NN k).2.2.2.2.2.1,(NN k).2.2.2.2.1⟩) ?_ (by omega)
    have le := near_left (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B2 v / 2) (a:=t) (b:=t') fun v k => by
      obtain ⟨vy,vx1,vx2,vh,vr,vg,ve⟩ := NN k
      have a1 := u1 v vg; have a2 := u2 v vx1; omega
    omega
end FarCtx
end Seven
#print axioms Seven.FarCtx.two_away
#print axioms Seven.FarCtx.no_near_high
#print axioms Seven.FarCtx.two_high
