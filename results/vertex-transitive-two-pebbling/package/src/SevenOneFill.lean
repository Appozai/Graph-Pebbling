import SevenPush

/-! # Filling `f`, and what two units at a door leave
    `Fill`: the losing board after `x0` and a near pair `t0` each put one pebble on the empty centre `f`. Four units stay next to `e`.
    `door_load`: if a flow brings two units to `g`, then `2 A e` plus the units left at the near pairs (root-layer pebbles counted) is at most 3.
    `one_high`: if no single site cuts `f` from `h`, and a near pair reaches `h`, the donor layer alone wins. -/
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

/-- A walk out of `R` meets a first site outside. -/
theorem way_exit {S R : V → Prop} {w : V} (nw : ¬ R w) : ∀ {x}, R x → Way G S w x → ∃ z, ¬ R z ∧ (z = w ∨ S z) ∧ ∃ u, R u ∧ G.adj u z := by
  intro x rx p
  induction p with
  | edge h => exact ⟨w,nw,.inl rfl,_,rx,h⟩
  | @step a b h sb _ ih =>
    by_cases rb : R b
    · exact ih rb
    · exact ⟨b,rb,.inr sb,a,rx,h⟩

open Classical in
theorem drop_one {F : V → Prop} {u W : V → Nat} {x : V} (off : ∀ t, t ≠ x → W t = 0) (at1 : W x ≤ 1) :
    total G.verts (fun t => if F t then u t else 0) ≤ total G.verts (fun t => if F t then u t - W t else 0) + 1 := by
  have one : total G.verts (fun t => if t = x then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete x) 1
  refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.le_of_eq one) _)
  rw [← total_add]
  refine total_le_total fun t _ => ?_
  by_cases ht : F t
  · rw [if_pos ht,if_pos ht]
    by_cases tx : t = x
    · rw [if_pos tx]; rw [tx]; omega
    · rw [if_neg tx,off t tx]; omega
  · rw [if_neg ht,if_neg ht]; exact Nat.zero_le _

theorem pay_two {k : V → Nat} {a b : V} (ab : a ≠ b) : k a + k b ≤ total G.verts k := by
  have h := total_le_total (xs:=G.verts) (f:=fun v => (if v = a then k a else 0) + if v = b then k b else 0) (g:=k) fun v _ => by
    by_cases va : v = a
    · subst va; rw [if_pos rfl,if_neg ab]; omega
    · by_cases vb : v = b
      · subst vb; rw [if_neg va,if_pos rfl]; omega
      · rw [if_neg va,if_neg vb]; omega
  rwa [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at h

theorem pay_three {k : V → Nat} {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : k a + k b + k c ≤ total G.verts k := by
  have h := total_le_total (xs:=G.verts) (f:=fun v => ((if v = a then k a else 0) + if v = b then k b else 0) + if v = c then k c else 0) (g:=k) fun v _ => by
    by_cases va : v = a
    · subst va; rw [if_pos rfl,if_neg ab,if_neg ac]; omega
    · by_cases vb : v = b
      · subst vb; rw [if_neg va,if_pos rfl,if_neg bc]; omega
      · by_cases vc : v = c
        · subst vc; rw [if_neg va,if_neg vb,if_pos rfl]; omega
        · rw [if_neg va,if_neg vb,if_neg vc]; omega
  rwa [total_add,total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b),total_ite_eq G.nodup (G.complete c)] at h

open Classical in
/-- **The door law.** What two units at `g` leave to the near centre. -/
theorem door_load {D : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A D) (r,0)) (dr : D r = 0) {e g : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g) {sup : V → Nat} {Pass : V → Prop} (hsup : ∀ v, sup v ≤ D v / 2) (hPass : ∀ v, Pass v → D v % 2 = 1)
    {m : Arcs V} (madj : ∀ a b, 0 < m a b → G.adj a b) (mstop : ∀ b, m g b = 0) (mhit : into G m g = 2)
    (mbal : ∀ v, v ≠ g → outOf G m v ≤ sup v + into G m v ∧ (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)) :
    2 * A e + total G.verts (fun t => if F t then (if 1 ≤ D t / 2 - sup t then A t + (D t / 2 - sup t) else 0) else 0) ≤ 3 := by
  have gr' : g ≠ r := adj_ne gr
  have og : outOf G m g = 0 := total_zero_of_all_zero fun b _ => mstop b
  have mr : outOf G m r = 0 := by
    have b := mbal r gr'.symm
    have := b.1; have := b.2.2 (fun p => by have := hPass r p; omega); have := hsup r
    omega
  let E : Board V := fun v => D v + into G m v - 2 * outOf G m v
  have hE : ∀ v, 2 * outOf G m v ≤ D v + into G m v := fun v => by
    by_cases vg : v = g
    · rw [vg,og]; omega
    · obtain ⟨b1,b2,b3⟩ := mbal v vg
      have := hsup v
      by_cases p : Pass v
      · have := b2 p; have := hPass v p; omega
      · have := b3 p; omega
  have l1 : ¬ Solves (Cart G K2Graph) (two A E) (r,0) := flow_loss (l0:=fun _ _ => 0) bad (fun _ _ h => absurd h (Nat.lt_irrefl 0)) madj (fun _ => rfl)
    (fun b => by have := le_out (G:=G) m r b; omega) (fun v => by rw [out_blank,into_blank]; omega) (fun v => by have := hE v; simp only [E]; omega)
  have Eg : 2 ≤ E g := by simp only [E,og,mhit]; omega
  have l2 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single g 1)) (less E g 2)) (r,0) := fun s => l1 (lift1 Eg s)
  have law := load_law l2 (by
    have : less E g 2 r = E r := by simp only [less,if_neg gr'.symm]
    rw [this]; simp only [E]
    have b := mbal r gr'.symm
    have := b.2.2 (fun p => by have := hPass r p; omega); omega) er eg gr
  have a1 : addBoard A (single g 1) g = A g + 1 := by simp only [addBoard,single,if_true]
  have a2 : addBoard A (single g 1) e = A e := by simp only [addBoard,single,if_neg (adj_ne eg)]; rfl
  have near : total G.verts (fun t => if F t then (if 1 ≤ D t / 2 - sup t then A t + (D t / 2 - sup t) else 0) else 0) ≤
      nearby G (addBoard A (single g 1)) (less E g 2) e g := by
    unfold nearby
    refine total_le_total fun t _ => ?_
    by_cases ft : F t
    · rw [if_pos ft]
      by_cases u : 1 ≤ D t / 2 - sup t
      · have tg := (hF t ft).2
        have e1 : less E g 2 t = E t := by simp only [less,if_neg tg]
        have e2 : addBoard A (single g 1) t = A t := by simp only [addBoard,single,if_neg tg]; rfl
        have low : D t / 2 - sup t ≤ E t / 2 := by
          obtain ⟨b1,b2,b3⟩ := mbal t tg
          simp only [E]
          by_cases p : Pass t
          · have := b2 p; have := hPass t p; omega
          · have := b3 p; omega
        rw [if_pos u,if_pos ⟨by rw [e1]; omega,(hF t ft).1,tg⟩,e1,e2]; omega
      · rw [if_neg u]; exact Nat.zero_le _
    · rw [if_neg ft]; exact Nat.zero_le _
  rw [a1,a2] at law
  omega

open Classical in
/-- Two units left at `e`, one donor pebble at `g`, two at `h`: a win. -/
theorem finish_two {E : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A E) (r,0)) {e g h : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) (hr : G.adj h r)
    (eh : e ≠ h) (gh : g ≠ h) {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r ∧ t ≠ h) (two' : 2 ≤ total G.verts (fun t => if F t then E t / 2 else 0))
    (Eg : 1 ≤ E g) (Eh : 2 ≤ E h) : False := by
  have eg' : e ≠ g := adj_ne eg
  have gr' : g ≠ r := adj_ne gr
  have hr' : h ≠ r := adj_ne hr
  obtain ⟨t,ft,pt⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun t => E t / 2) (by omega)
  obtain ⟨te,tg,tr,th⟩ := hF t ft
  have te' : t ≠ e := adj_ne te
  have l1 : ¬ Solves (Cart G K2Graph) (two A (hop E t e)) (r,0) := fun s => bad (hop1 te (by omega) s)
  have k := drop_one (G:=G) (F:=F) (u:=fun v => E v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  have k' : total G.verts (fun v => if F v then E v / 2 - single t 1 v else 0) ≤ total G.verts (fun v => if F v then hop E t e v / 2 else 0) :=
    total_le_total fun v _ => by
      by_cases fv : F v
      · have ve : v ≠ e := adj_ne (hF v fv).1
        rw [if_pos fv,if_pos fv]
        by_cases vt : v = t
        · simp only [single,hop,if_pos vt]; omega
        · simp only [single,hop,if_neg vt,if_neg ve]; omega
      · rw [if_neg fv,if_neg fv]; exact Nat.le_refl _
  obtain ⟨u,fu,pu⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun v => hop E t e v / 2) (by omega)
  obtain ⟨ue,ug,ur,uh⟩ := hF u fu
  have ue' : u ≠ e := adj_ne ue
  have l2 : ¬ Solves (Cart G K2Graph) (two A (hop (hop E t e) u e)) (r,0) := fun s => l1 (hop1 ue (by omega) s)
  have e2 : 2 ≤ hop (hop E t e) u e e := by simp only [hop,if_neg ue'.symm,if_neg te'.symm,if_true]; omega
  have l3 : ¬ Solves (Cart G K2Graph) (two A (hop (hop (hop E t e) u e) e g)) (r,0) := fun s => l2 (hop1 eg e2 s)
  have g3 : 2 ≤ hop (hop (hop E t e) u e) e g g := by simp only [hop,if_neg eg'.symm,if_neg ug.symm,if_neg tg.symm,if_true]; omega
  have l4 : ¬ Solves (Cart G K2Graph) (two A (hop (hop (hop (hop E t e) u e) e g) g r)) (r,0) := fun s => l3 (hop1 gr g3 s)
  have h4 : 2 ≤ hop (hop (hop (hop E t e) u e) e g) g r h := by
    simp only [hop,if_neg gh.symm,if_neg hr',if_neg eh.symm,if_neg uh.symm,if_neg th.symm]; exact Eh
  refine l4 (hop1 hr h4 (done1 ?_))
  simp only [hop,if_neg hr'.symm,if_neg gr'.symm,if_true]; omega

namespace FarCtx
variable {c : Connected G} {e f g h : V}

/-- The board after `f` was filled by one unit of `x0` and one of the near pair `t0`. -/
structure Fill (G : Graph V) (r : V) (A B : Board V) (e f x0 t0 : V) (D : Board V) : Prop where
  loss : ¬ Solves (Cart G K2Graph) (two A D) (r,0)
  tn : Ne G B e t0
  tf : G.adj t0 f
  tx : t0 ≠ x0
  df : D f = 2
  dx : D x0 = 1
  dt : D t0 = B t0 - 2
  rest : ∀ v, v ≠ x0 → v ≠ f → v ≠ t0 → D v = B v
  odd : ∀ v, D v % 2 = B v % 2
  zero : ∀ v, v ≠ f → B v = 0 → D v = 0

open Classical in
theorem fill_exists (ctx : FarCtx G c r A B e f g h) {x0 y : V} (O : One G r B e f h x0 y) (bf0 : B f = 0) :
    ∃ t0 D, Fill G r A B e f x0 t0 D := by
  have x0f : x0 ≠ f := adj_ne O.xf
  have nx0 : ¬ Ne G B e x0 := fun k => O.a0.2.1 k.2
  obtain ⟨t0,n0,t0f⟩ := ctx.second_feeder O bf0
  have t0x : t0 ≠ x0 := fun q => nx0 (q ▸ n0)
  have t0f' : t0 ≠ f := adj_ne t0f
  let C : Board V := hop B x0 f
  have Cf : C f = 1 := by simp only [C,hop,if_neg x0f.symm,if_true,bf0]
  have Cx : C x0 = 1 := by simp only [C,hop,if_true,O.b0]
  have Co : ∀ v, v ≠ x0 → v ≠ f → C v = B v := fun v a b => by simp only [C,hop,if_neg a,if_neg b]
  let D : Board V := hop C t0 f
  have Df : D f = 2 := by simp only [D,hop,if_neg t0f'.symm,if_true,Cf]
  have Dt : D t0 = B t0 - 2 := by simp only [D,hop,if_true]; rw [Co t0 t0x t0f']
  have Dx : D x0 = 1 := by simp only [D,hop,if_neg t0x.symm,if_neg x0f,Cx]
  have Do : ∀ v, v ≠ x0 → v ≠ f → v ≠ t0 → D v = B v := fun v a b d => by
    simp only [D,hop,if_neg d,if_neg b]; exact Co v a b
  refine ⟨t0,D,⟨fun s => ctx.L.s.bad (hop1 O.xf O.a0.1 (hop1 t0f (by show 2 ≤ C t0; rw [Co t0 t0x t0f']; exact n0.1) s)),n0,t0f,t0x,Df,Dx,Dt,Do,
    fun v => ?_,fun v vf z => ?_⟩⟩
  · by_cases a : v = x0
    · rw [a,Dx,O.b0]
    · by_cases b : v = f
      · rw [b,Df,bf0]
      · by_cases d : v = t0
        · rw [d,Dt]; have := n0.1; omega
        · rw [Do v a b d]
  · by_cases a : v = x0
    · rw [a,O.b0] at z; omega
    · by_cases d : v = t0
      · rw [d] at z; have := n0.1; omega
      · rw [Do v a vf d]; exact z

open Classical in
theorem fill_four (ctx : FarCtx G c r A B e f g h) {x0 y t0 : V} {D : Board V} (O : One G r B e f h x0 y) (bf0 : B f = 0) (L : Fill G r A B e f x0 t0 D)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) : 4 ≤ total G.verts (fun t => if Ne G B e t then D t / 2 else 0) := by
  have k := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (W:=single t0 1) (x:=t0) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  have k' : total G.verts (fun v => if Ne G B e v then B v / 2 - single t0 1 v else 0) = total G.verts (fun v => if Ne G B e v then D v / 2 else 0) :=
    tot_eq _ _ fun t ht => by
      have tx : t ≠ x0 := fun q => O.a0.2.1 (q ▸ ht.2)
      have tf : t ≠ f := fun q => by have := ht.1; rw [q,bf0] at this; omega
      by_cases t1 : t = t0
      · rw [t1,L.dt]; simp only [single,if_true]; omega
      · rw [L.rest t tx tf t1]; simp only [single,if_neg t1]; omega
  omega

theorem near_odd (ctx : FarCtx G c r A B e f g h) (bf0 : B f = 0) {t : V} (nt : Ne G B e t) : B t % 2 = 1 := Classical.byContradiction fun ev => by
  have := nt.1
  rcases ctx.even_cases t (by omega) with k | k | k | k | k
  · rw [k,ctx.L.s.br] at this; omega
  · rw [k,ctx.be0] at this; omega
  · rw [k,bf0] at this; omega
  · rw [k,ctx.bg0] at this; omega
  · rw [k,ctx.bh0] at this; omega

theorem gate_f (ctx : FarCtx G c r A B e f g h) (noe : ¬ Way G (fun v => B v % 2 = 1) r e) {c1 c2 : V} (n1 : c1 ≠ f) (n2 : c2 ≠ f) :
    Way G (fun v => B v % 2 = 1 ∧ v ≠ c1 ∧ v ≠ c2) g f ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ c1 ∧ v ≠ c2) h f := by
  apply Classical.byContradiction; intro no
  refine ctx.two_gate noe (.inr rfl) ctx.no_f_R n1 n2 (fun p => ?_) fun p => ?_
  · rcases split_f (P:=fun v => v ≠ c1 ∧ v ≠ c2) p with q | q
    · exact no (.inl q)
    · exact no (.inl q.2)
  · rcases split_f (P:=fun v => v ≠ c1 ∧ v ≠ c2) p with q | q
    · exact no (.inr q)
    · exact no (.inr q.2)

/-- One site besides `f` does not cut a pair off both doors. -/
theorem gate_t (ctx : FarCtx G c r A B e f g h) (noe : ¬ Way G (fun v => B v % 2 = 1) r e) {t c1 : V} (ot : B t % 2 = 1)
    (nr : ¬ Way G (fun v => B v % 2 = 1) r t) (n1 : c1 ≠ t) (tf : t ≠ f) :
    Way G (fun v => B v % 2 = 1 ∧ v ≠ c1) g t ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ c1) h t := by
  apply Classical.byContradiction; intro no
  refine ctx.two_gate noe (.inl ot) nr n1 tf.symm (fun p => ?_) fun p => ?_
  · rcases split_f (P:=fun v => v ≠ c1 ∧ v ≠ f) p with q | q
    · exact no (.inl (q.mono fun _ k => ⟨k.1,k.2.1⟩))
    · exact q.1.2 rfl
  · rcases split_f (P:=fun v => v ≠ c1 ∧ v ≠ f) p with q | q
    · exact no (.inr (q.mono fun _ k => ⟨k.1,k.2.1⟩))
    · exact q.1.2 rfl

open Classical in
/-- `x0` or `y` cuts every near pair off `h`; so the pair reaches `g` without that site. -/
theorem near_to_g (ctx : FarCtx G c r A B e f g h) {x0 y : V} (O : One G r B e f h x0 y) (bf0 : B f = 0)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e) {t : V} (nt : Ne G B e t) :
    ∃ z, (z = x0 ∨ z = y) ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h t ∧ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) g t := by
  have tx : t ≠ x0 := fun q => O.a0.2.1 (q ▸ nt.2)
  have tf : t ≠ f := fun q => by have := nt.1; rw [q,bf0] at this; omega
  have ty : t ≠ y := fun q => by have := nt.1; rw [q,O.by1] at this; omega
  have rem4 : 4 ≤ total G.verts (fun v => if Ne G B e v then B v / 2 - addBoard (single x0 1) (single t 1) v else 0) := by
    have k := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
    have k' : total G.verts (fun v => if Ne G B e v then B v / 2 - single t 1 v else 0) =
        total G.verts (fun v => if Ne G B e v then B v / 2 - addBoard (single x0 1) (single t 1) v else 0) := tot_eq _ _ fun v hv => by
      have vx : v ≠ x0 := fun q => O.a0.2.1 (q ▸ hv.2)
      simp only [addBoard,single,if_neg vx,Nat.zero_add]
    omega
  obtain ⟨z,z0,zt⟩ := ctx.door_cut (w:=h) (.inr ⟨rfl,O.hr⟩) tx.symm O.a0.1 nt.1 rem4
  have hz : z = x0 ∨ z = y := by
    apply Classical.byContradiction; intro no
    exact z0 (fun q => no (.inl q)) (.step O.xy ⟨by rw [O.by1],fun q => no (.inr q.symm)⟩ (.edge O.yh))
  have zt' : z ≠ t := hz.elim (fun q => q ▸ tx.symm) fun q => q ▸ ty.symm
  have nh := zt zt'
  exact ⟨z,hz,nh,(ctx.gate_t noe (ctx.near_odd bf0 nt) (ctx.one_nr w5 nt.1 (ctx.near_odd bf0 nt)) zt' tf).resolve_right nh⟩

open Classical in
/-- **No cut between `f` and `h`, and a near pair reaches `h`: no loss.** -/
theorem one_high (ctx : FarCtx G c r A B e f g h) {x0 y t0 : V} {D : Board V} (O : One G r B e f h x0 y) (bf0 : B f = 0) (L : Fill G r A B e f x0 t0 D)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e)
    (free : ∀ z, z ≠ f → Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h f) {t : V} (nt : Ne G B e t) (pt : 2 ≤ D t) (th : Way G (fun v => B v % 2 = 1) h t) : False := by
  have br := ctx.L.s.br
  have gh : g ≠ h := ctx.hg_ne.symm
  have D4 := ctx.fill_four O bf0 L w5
  have drop1 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => D v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  obtain ⟨t',nt',pt'⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => D v / 2 - single t 1 v) (by omega)
  have drop2 := drop_one (G:=G) (F:=Ne G B e) (u:=fun v => D v / 2 - single t 1 v) (W:=single t' 1) (x:=t') (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  have nz : ∀ {v w}, Ne G B e v → B w = 0 → v ≠ w := fun {v w} hv hw q => by have := hv.1; rw [q,hw] at this; omega
  have even0 : ∀ {v}, B v = 0 → ¬ B v % 2 = 1 := fun {v} z => by rw [z]; omega
  let sup : V → Nat := addBoard (single f 1) (addBoard (single t 1) (single t' 1))
  have sg : sup g = 0 := by simp only [sup,addBoard,single,if_neg ctx.gf,if_neg (nz nt ctx.bg0).symm,if_neg (nz nt' ctx.bg0).symm]
  have sh : sup h = 0 := by simp only [sup,addBoard,single,if_neg ctx.hf_ne,if_neg (nz nt ctx.bh0).symm,if_neg (nz nt' ctx.bh0).symm]
  have hsup : ∀ v, sup v ≤ D v / 2 := fun v => by
    by_cases vf : v = f
    · rw [vf,L.df]; simp only [sup,addBoard,single,if_true,if_neg (nz nt bf0).symm,if_neg (nz nt' bf0).symm]; omega
    · by_cases v1 : v = t
      · by_cases v2 : v = t'
        · simp only [sup,addBoard,single,if_neg vf,if_pos v1,if_pos v2]
          simp only [single,if_pos (v2.symm.trans v1)] at pt'; rw [v2]; omega
        · simp only [sup,addBoard,single,if_neg vf,if_pos v1,if_neg v2]; rw [v1]; omega
      · by_cases v2 : v = t'
        · simp only [sup,addBoard,single,if_neg vf,if_neg v1,if_pos v2]; rw [v2]; omega
        · simp only [sup,addBoard,single,if_neg vf,if_neg v1,if_neg v2]; omega
  rcases menger_cap (G:=G) sup (fun v => if v = h then 2 else 1) (fun v => B v % 2 = 1) (fun v => v = g ∨ v = h) 3
      (fun v hv => by rcases hv with q | q <;> rw [q] <;> assumption) with ⟨m,madj,mstop,mhit,mcap,mbal⟩ | ⟨R,hR,hlt⟩
  · -- the flow: two units at `h`, one at `g`
    have sum : total G.verts (fun v => (if v = g then into G m g else 0) + if v = h then into G m h else 0) = 3 := by
      refine Eq.trans (total_congr fun v _ => ?_) mhit
      by_cases a : v = g
      · subst a; simp only [true_or,if_true,if_neg gh]; omega
      · by_cases b : v = h
        · subst b; simp only [or_true,if_true,if_neg a]; omega
        · simp only [a,b,or_self,if_false]
    rw [total_add,total_ite_eq G.nodup (G.complete g),total_ite_eq G.nodup (G.complete h)] at sum
    have cg := mcap g (.inl rfl)
    have ch := mcap h (.inr rfl)
    simp only [if_neg gh] at cg
    simp only [if_true] at ch
    have og : outOf G m g = 0 := total_zero_of_all_zero fun b _ => mstop g (.inl rfl) b
    have oh : outOf G m h = 0 := total_zero_of_all_zero fun b _ => mstop h (.inr rfl) b
    have rs : ¬ (r = g ∨ r = h) := fun q => q.elim (fun q => ctx.gr' q.symm) fun q => ctx.hr_ne q.symm
    let E : Board V := fun v => D v + into G m v - 2 * outOf G m v
    have hE : ∀ v, 2 * outOf G m v ≤ D v + into G m v := fun v => by
      by_cases q : v = g ∨ v = h
      · rcases q with q | q
        · rw [q,og]; omega
        · rw [q,oh]; omega
      · obtain ⟨b1,b2,b3⟩ := mbal v q
        have := hsup v; have := L.odd v
        by_cases p : B v % 2 = 1
        · have := b2 p; omega
        · have := b3 p; omega
    have l1 : ¬ Solves (Cart G K2Graph) (two A E) (r,0) := flow_loss (l0:=fun _ _ => 0) L.loss (fun _ _ h => absurd h (Nat.lt_irrefl 0)) madj (fun _ => rfl)
      (fun b => by
        have b0 := mbal r rs
        have := b0.1; have := b0.2.2 (even0 br); have := hsup r; have := L.zero r ctx.C.fr.symm br; have := le_out (G:=G) m r b; omega)
      (fun v => by rw [out_blank,into_blank]; omega) (fun v => by have := hE v; simp only [E]; omega)
    refine finish_two l1 ctx.C.er ctx.eg ctx.gr O.hr ctx.he_ne.symm gh (F:=Ne G B e)
      (fun v hv => ⟨hv.2,nz hv ctx.bg0,nz hv br,nz hv ctx.bh0⟩) ?_ (by simp only [E,og]; omega) (by simp only [E,oh]; omega)
    refine Nat.le_trans (by omega : 2 ≤ total G.verts (fun v => if Ne G B e v then D v / 2 - single t 1 v - single t' 1 v else 0)) (total_le_total fun v _ => ?_)
    by_cases hv : Ne G B e v
    · rw [if_pos hv,if_pos hv]
      have vf : v ≠ f := nz hv bf0
      have sv : sup v = single t 1 v + single t' 1 v := by simp only [sup,addBoard]; rw [show single f 1 v = 0 from if_neg vf]; omega
      obtain ⟨b1,b2,b3⟩ := mbal v fun q => q.elim (nz hv ctx.bg0) (nz hv ctx.bh0)
      have ov := ctx.near_odd bf0 hv
      have := b2 ov; have := L.odd v
      simp only [E]; omega
    · rw [if_neg hv,if_neg hv]; exact Nat.le_refl _
  · -- the cut
    exfalso
    let Bd : V → Prop := fun w => ¬ R w ∧ ∃ u, R u ∧ G.adj u w
    let k : V → Nat := fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if w = g ∨ w = h then (if w = h then 2 else 1) else if B w % 2 = 1 then 1 else 0) else 0
    have kh : Bd h → k h = 2 := fun q => by simp only [k]; rw [if_pos q]; simp only [or_true,if_true]
    have k1 : ∀ z, Bd z → (z = g ∨ z = h ∨ B z % 2 = 1) → 1 ≤ k z := fun z q w => by
      simp only [k]; rw [if_pos q]
      by_cases s : z = g ∨ z = h
      · rw [if_pos s]; split <;> omega
      · rw [if_neg s]
        rw [if_pos (by rcases w with w | w | w; exact (s (.inl w)).elim; exact (s (.inr w)).elim; exact w)]; exact Nat.le_refl _
    let q : V → Nat := fun a => total G.verts (fun v => if ¬ R v then single a 1 v else 0)
    have q1 : ∀ a, ¬ R a → 1 ≤ q a := fun a ha => by
      have := le_total_of_mem (f:=fun v => if ¬ R v then single a 1 v else 0) (G.complete a)
      rw [if_pos ha] at this
      have s1 : single a 1 a = 1 := if_pos rfl
      rw [s1] at this; exact this
    have qs : total G.verts (fun v => if ¬ R v then sup v else 0) = q f + (q t + q t') := by
      simp only [q]; rw [← total_add,← total_add]
      refine total_congr fun v _ => ?_
      by_cases rv : R v
      · simp only [rv,not_true_eq_false,if_false]
      · simp only [rv,not_false_eq_true,if_true]; rfl
    have lt3 : q f + (q t + q t') + total G.verts k < 3 := by
      refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) hlt
      rw [← qs]
      refine congr (congrArg _ (total_congr fun v _ => ite_any _ _ _ _)) (total_congr fun w _ => ?_)
      simp only [k]
      by_cases a : ¬ R w ∧ ∃ u, R u ∧ G.adj u w
      · rw [if_pos a,if_pos a]
        by_cases b : w = g ∨ w = h
        · rw [if_pos b,if_pos b]
        · rw [if_neg b,if_neg b]; exact ite_any _ _ _ _
      · rw [if_neg a,if_neg a]
    have Rg : ¬ R g := fun q => hR g q (.inl rfl)
    have Rh : ¬ R h := fun q => hR h q (.inr rfl)
    have one : ∀ z, k z ≤ total G.verts k := fun z => le_total_of_mem (f:=k) (G.complete z)
    have ot := ctx.near_odd bf0 nt
    have toG : ∀ {s}, Ne G B e s → R s → ∃ z, Bd z ∧ (z = g ∨ B z % 2 = 1) := fun {s} hs rs => by
      obtain ⟨_,_,_,w⟩ := ctx.near_to_g O bf0 w5 noe hs
      obtain ⟨z,a,b,c⟩ := way_exit Rg rs w
      exact ⟨z,⟨a,c⟩,b.imp id fun q => q.1⟩
    have ogh : ∀ {z}, B z % 2 = 1 → z ≠ g ∧ z ≠ h := fun {z} oz =>
      ⟨fun q => by rw [q] at oz; exact even0 ctx.bg0 oz,fun q => by rw [q] at oz; exact even0 ctx.bh0 oz⟩
    by_cases rf : R f
    · have nh : ¬ Bd h := fun bh => by
        have := kh bh
        by_cases rt : R t
        · obtain ⟨z,bz,w⟩ := toG nt rt
          have zh : z ≠ h := w.elim (fun q => q ▸ gh) fun q => (ogh q).2
          have := k1 z bz (w.elim .inl fun q => .inr (.inr q))
          have := pay_two (G:=G) (k:=k) zh; omega
        · have := q1 t rt; have := one h; omega
      have step : ∀ z, z ≠ f → ∃ u, Bd u ∧ B u % 2 = 1 ∧ u ≠ z := fun z zf => by
        obtain ⟨u,a,b,c⟩ := way_exit Rh rf (free z zf)
        rcases b with b | b
        · exact (nh (b ▸ ⟨a,c⟩)).elim
        · exact ⟨u,⟨a,c⟩,b.1,b.2⟩
      obtain ⟨z1,b1,o1,_⟩ := step e ctx.C.ne
      have z1f : z1 ≠ f := fun q => b1.1 (q ▸ rf)
      obtain ⟨z2,b2,o2,n2⟩ := step z1 z1f
      have z2f : z2 ≠ f := fun q => b2.1 (q ▸ rf)
      obtain ⟨z3,b3,o3,n31,n32⟩ : ∃ u, Bd u ∧ (u = g ∨ B u % 2 = 1) ∧ u ≠ z1 ∧ u ≠ z2 := by
        rcases ctx.gate_f noe z1f z2f with w | w
        · obtain ⟨u,a,b,c⟩ := way_exit Rg rf w
          rcases b with b | b
          · exact ⟨u,⟨a,c⟩,.inl b,b ▸ (ogh o1).1.symm,b ▸ (ogh o2).1.symm⟩
          · exact ⟨u,⟨a,c⟩,.inr b.1,b.2.1,b.2.2⟩
        · obtain ⟨u,a,b,c⟩ := way_exit Rh rf w
          rcases b with b | b
          · exact (nh (b ▸ ⟨a,c⟩)).elim
          · exact ⟨u,⟨a,c⟩,.inr b.1,b.2.1,b.2.2⟩
      have := k1 z1 b1 (.inr (.inr o1)); have := k1 z2 b2 (.inr (.inr o2))
      have := k1 z3 b3 (o3.elim .inl fun q => .inr (.inr q))
      have := pay_three (G:=G) (k:=k) n2.symm n31.symm n32.symm
      omega
    · have := q1 f rf
      by_cases rt : R t
      · obtain ⟨z1,a,b,c⟩ := way_exit Rh rt th
        rcases b with b | o1
        · have := kh (b ▸ ⟨a,c⟩); have := one h; omega
        · have z1t : z1 ≠ t := fun q => a (q ▸ rt)
          obtain ⟨z2,b2,o2,n2⟩ : ∃ u, Bd u ∧ (u = g ∨ u = h ∨ B u % 2 = 1) ∧ u ≠ z1 := by
            rcases ctx.gate_t noe ot (ctx.one_nr w5 nt.1 ot) z1t (nz nt bf0) with w | w
            · obtain ⟨u,a,b,c⟩ := way_exit Rg rt w
              rcases b with b | b
              · exact ⟨u,⟨a,c⟩,.inl b,b ▸ (ogh o1).1.symm⟩
              · exact ⟨u,⟨a,c⟩,.inr (.inr b.1),b.2⟩
            · obtain ⟨u,a,b,c⟩ := way_exit Rh rt w
              rcases b with b | b
              · exact ⟨u,⟨a,c⟩,.inr (.inl b),b ▸ (ogh o1).2.symm⟩
              · exact ⟨u,⟨a,c⟩,.inr (.inr b.1),b.2⟩
          have := k1 z1 ⟨a,c⟩ (.inr (.inr o1)); have := k1 z2 b2 o2
          have := pay_two (G:=G) (k:=k) n2; omega
      · have := q1 t rt
        by_cases rt' : R t'
        · obtain ⟨z,bz,w⟩ := toG nt' rt'
          have := k1 z bz (w.elim .inl fun q => .inr (.inr q)); have := one z; omega
        · have := q1 t' rt'; omega
end FarCtx
end Seven
#print axioms Seven.door_load
#print axioms Seven.finish_two
#print axioms Seven.FarCtx.fill_exists
#print axioms Seven.FarCtx.near_to_g
#print axioms Seven.FarCtx.one_high
