import SevenTwoRoot

/-! # Weight two, `e` joined to the root: closed
    `clean_win`, `lobe_win`, `to_g_win`, `to_h_win`, `one_hole_win`, `two_up_win`: winning walks of a pair next to `e`.
    `jo_false`: the joined case is impossible. -/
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
theorem split_sum {F : V → Prop} {u w : V → Nat} :
    total G.verts (fun t => if F t then u t else 0) ≤ total G.verts (fun t => if F t then u t - w t else 0) + total G.verts (fun t => if F t then w t else 0) := by
  rw [← total_add]
  refine total_le_total fun t _ => ?_
  by_cases f : F t
  · rw [if_pos f,if_pos f,if_pos f]; omega
  · rw [if_neg f]; exact Nat.zero_le _

/-- Units a pair next to `e` spends on its own site: two at the start `t`, less its pebble, and one at a bare site. -/
def liftN (A : Board V) (t v : V) : Nat := if v = t then 2 - A t else if A v = 0 then 1 else 0

open Classical in
theorem lift_sum {F : V → Prop} {t : V} :
    total G.verts (fun v => if F v then liftN A t v else 0) ≤ (2 - A t) + sites G (fun v => F v ∧ A v = 0 ∧ v ≠ t) := by
  have k := total_le_total (xs:=G.verts) (f:=fun v => if F v then liftN A t v else 0)
    (g:=fun v => (if v = t then 2 - A t else 0) + if F v ∧ A v = 0 ∧ v ≠ t then 1 else 0) fun v _ => by
      by_cases f : F v
      · by_cases vt : v = t
        · simp only [liftN,if_pos f,if_pos vt]; omega
        · by_cases a : A v = 0
          · rw [if_pos f,if_neg vt,if_pos ⟨f,a,vt⟩]; simp only [liftN,if_neg vt,if_pos a]; omega
          · simp only [liftN,if_pos f,if_neg vt,if_neg a]; exact Nat.zero_le _
      · rw [if_neg f]; exact Nat.zero_le _
  rw [total_add,total_ite_eq G.nodup (G.complete t)] at k
  exact Nat.le_trans k (Nat.add_le_add_left (Nat.le_of_eq (total_congr fun v _ => FarCtx.ite_any _ _ _ _)) _)

namespace FarCtx
variable {c : Connected G} {e f g h x1 x2 y : V}

open Classical in
/-- **A walk from a pair `t` next to `e` to an odd neighbour `q` of the root, bare at `q` and at pairs next to `e` only.** -/
theorem clean_win (ctx : FarCtx G c r A B e f g h) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (J : Jo G r B e f g h x1 y) {t q t1 : V} (nt : Ne G B e t) (qr : G.adj q r) (oq : B q % 2 = 1) {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∨ Ne G B e v) (Sr : ¬ S r)
    (W : Way G S q t) (cap : 2 ≤ A t + B t / 2) (sum : total G.verts (fun v => if Ne G B e v then liftN A t v else 0) ≤ 3) (nt1 : Ne G B e t1)
    (tq : Way G (Ov B) q t1) : False := by
  have br := ctx.L.s.br
  have od : ∀ {t}, Ne G B e t → B t % 2 = 1 := fun k => ctx.near_odd J.bf k
  have qB := (ctx.d1_free qr oq).2
  have nq : ¬ Ne G B e q := fun k => by have := k.1; omega
  have Lq := ctx.lane_sites oq
  have sp := split_sum (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (w:=liftN A t)
  obtain ⟨s,ns,ps⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => B v / 2 - liftN A t v) (by omega)
  have Ls := ctx.lane_sites (od ns)
  have sq : s ≠ q := fun k => nq (k ▸ ns)
  have ps' := ns.1
  by_cases sw : Way G (Ov B) q s
  · obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=Ov B) (fun v k => k) br sq ps' sw
    let w : V → Nat := fun v => if v = q then 1 else if Ne G B e v then liftN A t v else 0
    have wq : w q = 1 := if_pos rfl
    have wn : ∀ {v}, Ne G B e v → w v = liftN A t v := fun {v} k => by simp only [w,if_neg (fun q => nq (q ▸ k) : v ≠ q),if_pos k]
    have w0 : ∀ {v}, v ≠ q → ¬ Ne G B e v → w v = 0 := fun a b => by simp only [w,if_neg a,if_neg b]
    have wt : w t = 2 - A t := by rw [wn nt]; exact if_pos rfl
    have wr : w r = 0 := w0 Lq.2.2.2.2.symm fun k => by have := k.1; omega
    have ar := ctx.L.s.ar
    refine win_rooted l1 (w:=w) (fun v => ?_) (s:=t) (by omega) (ctx.lane_sites (od nt)).2.2.2.2 (S:=fun v => S v ∨ v = q) (fun v k => ?_)
      (fun k => k.elim Sr Lq.2.2.2.2.symm) (way_join (W.mono fun _ k => .inl k) (.inr rfl) (.edge qr))
    · by_cases vq : v = q
      · rw [vq,wq]; omega
      · by_cases nv : Ne G B e v
        · rw [wn nv]
          have b := nv.1
          have cv : liftN A t v ≤ B v / 2 := by
            unfold liftN
            by_cases vt : v = t
            · rw [if_pos vt,vt]; omega
            · rw [if_neg vt]; split <;> omega
          by_cases vs : v = s
          · rw [vs,c1]; omega
          · have := u1 v vs; omega
        · rw [w0 vq nv]; omega
    · by_cases vq : v = q
      · rw [vq,wq]; omega
      · have k' := k.resolve_right vq
        by_cases av : A v = 0
        · have nv := (hS v k').resolve_left (by omega)
          rw [wn nv]; unfold liftN
          by_cases vt : v = t
          · rw [if_pos vt,← vt]; omega
          · rw [if_neg vt,if_pos av]; omega
        · omega
  · -- `s` and `t1` reach the root on different sides
    have s1' : t1 ≠ s := fun k => sw (k ▸ tq)
    have L1 := ctx.lane_sites (od nt1)
    obtain ⟨B1,l1,c1,d1,u1,o1⟩ := push_unit ctx.L.s.bad (S:=fun v => B v % 2 = 1 ∧ (v = q ∨ Way G (Ov B) q v)) (fun v k => k.1) br L1.2.2.2.2 nt1.1
      (way_join (tq.keep.mono fun _ k => ⟨k.1,.inr k.2⟩) ⟨oq,.inl rfl⟩ (.edge qr))
    have same : ∀ v, B v % 2 = 1 → (v = s ∨ Way G (Ov B) s v) → B1 v = B v := fun v ov k => by
      have nv : ¬ Way G (Ov B) q v := fun j => by
        rcases k with k | k
        · exact sw (k ▸ j)
        · exact sw (way_join k.rev ov j)
      refine o1 v (fun j => nv (j ▸ tq)) (ctx.lane_sites ov).2.2.2.2 fun j => j.2.elim (fun j => ?_) nv
      rcases k with k | k
      · exact sq (k.symm.trans j)
      · exact sw (j ▸ k.rev)
    obtain ⟨B2,l2,c2,d2,u2,o2⟩ := push_any l1 (S:=fun v => Ov B v ∧ Way G (Ov B) s v) (fun v k => by rw [same v k.1 (.inr k.2)]; exact k.1)
      (fun k => (ctx.lane_sites k.1).2.2.2.2 rfl) Ls.2.2.2.2 Ls.2.2.2.2 (by rw [same s (od ns) (.inl rfl)]; exact ps') (Way.keep2 (J.all s ns))
    exact l2 (done1 (by omega))

open Classical in
/-- **`e` reaches the root on a side that `t` does not reach.** -/
theorem lobe_win (ctx : FarCtx G c r A B e f g h) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (J : Jo G r B e f g h x1 y) {t q : V} (nt : Ne G B e t) (qr : G.adj q r) (oq : B q % 2 = 1) (W : Way G (Ov B) q e) (nq : ¬ Way G (Ov B) q t) (qt : q ≠ t) : False := by
  have br := ctx.L.s.br
  have od : ∀ {t}, Ne G B e t → B t % 2 = 1 := fun k => ctx.near_odd J.bf k
  have Lt := ctx.lane_sites (od nt)
  obtain ⟨B1,l1,c1,d1,u1,o1⟩ := push_unit ctx.L.s.bad (S:=fun v => Ov B v ∧ Way G (Ov B) t v) (fun v k => k.1) br Lt.2.2.2.2 nt.1 (Way.keep2 (J.all t nt))
  have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => B1 v / 2) (a:=t) fun v k => by
    by_cases vt : v = t
    · have : single t 1 v = 1 := if_pos vt
      rw [this,vt,c1]; omega
    · have := u1 v vt; omega
  obtain ⟨B2,l2,b2,p2,o2,_⟩ := near_to_e (r:=r) (fun t (k : Ne G B e t) => k.2) 2 l1 (by omega)
  have r2 : B2 r = 1 := by rw [o2 r ctx.C.er.symm fun k => by have := k.1; omega]; omega
  obtain ⟨B3,l3,c3,d3,u3,o3⟩ := push_any l2 (S:=fun v => B v % 2 = 1 ∧ (v = q ∨ Way G (Ov B) q v)) (fun v k => by
      have L := ctx.lane_sites k.1
      have nv : ¬ Way G (Ov B) t v ∧ v ≠ t := by
        refine ⟨fun j => ?_,fun j => ?_⟩
        · rcases k.2 with k2 | k2
          · exact nq (k2 ▸ j.rev)
          · exact nq (way_join j.rev k.1 k2)
        · rcases k.2 with k2 | k2
          · exact qt (k2.symm.trans j)
          · exact nq (j ▸ k2)
      rw [p2 v L.1,o1 v nv.2 L.2.2.2.2 fun j => nv.1 j.2]; exact k.1)
    (fun k => (ctx.lane_sites k.1).2.2.2.2 rfl) ctx.C.er ctx.C.er (by omega) (way_join (W.keep.mono fun _ k => ⟨k.1,.inr k.2⟩) ⟨oq,.inl rfl⟩ (.edge qr))
  exact l3 (done1 (by omega))

open Classical in
/-- **A solid walk to `h`.** One unit of `t` and one of `x1` buy the pebble at `h`. -/
theorem to_h_win (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) {t : V} (ot : B t % 2 = 1) (tx : t ≠ x1) (ty : t ≠ y) (a1 : 1 ≤ A t) (b4 : 4 ≤ B t)
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ 1 ≤ A v ∧ v ≠ y ∧ v ≠ x1) (W : Way G S h t) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have br := ctx.L.s.br
  have ar := ctx.L.s.ar
  have L1 := ctx.lane_sites T.odd1
  have Lt := ctx.lane_sites ot
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=S) (fun v k => (hS v k).1) br Lt.2.2.2.1 (by omega) W
  have r1 : B1 r = 0 := by rw [s1 r Lt.2.2.2.2.symm ctx.hr_ne.symm fun k => (ctx.lane_sites (hS r k).1).2.2.2.2 rfl]; exact br
  have y1 : B1 y = 1 := by rw [s1 y ty.symm yh fun k => (hS y k).2.2.1 rfl]; exact T.by1
  have x1' : B1 x1 = B x1 := s1 x1 tx.symm L1.2.2.2.1 fun k => (hS x1 k).2.2.2 rfl
  obtain ⟨B2,l2,c2,d2,u2,s2⟩ := push_unit l1 (S:=fun v => v = y) (fun v k => by rw [k,y1]) r1 L1.2.2.2.1 (by rw [x1']; exact T.a1.1) (.step T.y1 rfl (.edge T.yh))
  have t2 := u2 t tx
  have e1 : single t 1 t = 1 := if_pos rfl
  have e2 : single h 1 h = 1 := if_pos rfl
  have th : t ≠ h := Lt.2.2.2.1
  refine win_rooted l2 (w:=fun v => single t 1 v + single h 1 v) (fun v => ?_) (s:=t) (by show 2 ≤ A t + (single t 1 t + single h 1 t); omega) Lt.2.2.2.2
    (S:=fun v => S v ∨ v = h) (fun v k => ?_) (fun k => k.elim (fun k => (ctx.lane_sites (hS r k).1).2.2.2.2 rfl) ctx.hr_ne.symm)
    (way_join (W.mono fun _ k => .inl k) (.inr rfl) (.edge T.hr))
  · by_cases vt : v = t
    · have : single h 1 v = 0 := if_neg fun q => th (vt.symm.trans q)
      show 2 * (single t 1 v + single h 1 v) ≤ B2 v
      rw [this,vt,e1]; omega
    · have e3 : single t 1 v = 0 := if_neg vt
      by_cases vh : v = h
      · show 2 * (single t 1 v + single h 1 v) ≤ B2 v
        rw [e3,vh,e2]; omega
      · have : single h 1 v = 0 := if_neg vh
        show 2 * (single t 1 v + single h 1 v) ≤ B2 v
        rw [e3,this]; omega
  · show 1 ≤ A v + (single t 1 v + single h 1 v)
    rcases k with k | k
    · have := (hS v k).2.1; omega
    · rw [k,e2]; omega

open Classical in
/-- **A solid walk to `g`, when `e` holds a root-layer pebble.** -/
theorem to_g_win (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (ae : 1 ≤ A e) {t : V} (nt : Ne G B e t) (a1 : 1 ≤ A t) {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ 1 ≤ A v) (W : Way G S g t) : False := by
  have NN := @(ctx.sites2 T).2.2.2.2.2.2
  have br := ctx.L.s.br
  have pt := nt.1
  have e1 : single t 1 t = 1 := if_pos rfl
  have w0 : ∀ v, v ≠ t → single t 1 v = 0 := fun v a => if_neg a
  have l1 := lifts ctx.L.s.bad (w:=single t 1) fun v => by
    by_cases vt : v = t
    · rw [vt,e1]; omega
    · rw [w0 v vt]; omega
  have tg := (NN nt).2.2.2.2.2.1
  obtain ⟨P,hP,l2⟩ := push0 l1 (S:=S) (fun v k => by have := (hS v k).2; omega) (fun k => (ctx.lane_sites (hS r k).1).2.2.2.2 rfl) tg (NN nt).2.2.2.2.1 (by omega) W
  have law := load_law l2 (by show B r - 2 * single t 1 r = 0; rw [br]; omega) ctx.C.er ctx.eg ctx.gr
  have ge : g ≠ e := (adj_ne ctx.eg).symm
  have eS : ¬ P e := fun k => (ctx.lane_sites (hS e (hP e k).1).1).1 rfl
  have g1 : 1 ≤ sent (fun v => A v + single t 1 v) t g P g := by simp only [sent,if_neg tg.symm,if_true]; omega
  have e2 : 1 ≤ sent (fun v => A v + single t 1 v) t g P e := by simp only [sent,if_neg (NN nt).2.2.2.2.2.2.symm,if_neg ge.symm,if_neg eS]; omega
  have near : total G.verts (fun v => if Ne G B e v then (B v - 2 * single t 1 v) / 2 else 0) ≤ nearby G (sent (fun v => A v + single t 1 v) t g P) (fun v => B v - 2 * single t 1 v) e g := by
    unfold nearby
    refine total_le_total fun v _ => ?_
    by_cases nv : Ne G B e v
    · rw [if_pos nv]
      by_cases b2 : 2 ≤ B v - 2 * single t 1 v
      · rw [if_pos ⟨b2,nv.2,(NN nv).2.2.2.2.2.1⟩]; exact Nat.le_add_left _ _
      · omega
    · rw [if_neg nv]; exact Nat.zero_le _
  have le := near_left1 (G:=G) (F:=Ne G B e) (u:=fun v => B v / 2) (v:=fun v => (B v - 2 * single t 1 v) / 2) (a:=t) fun v _ => by omega
  omega

open Classical in
/-- **A walk with one hole `p` between `t` and `q`, and no single site that cuts `t` off `q`.** -/
theorem one_hole_win (ctx : FarCtx G c r A B e f g h) {t p q : V} (ot : B t % 2 = 1) (a1 : 1 ≤ A t) (b8 : 8 ≤ B t) (op : B p % 2 = 1) (ap : A p = 0) (oq : B q % 2 = 1) (qr : G.adj q r)
    (pq : p ≠ q) (free : ∀ z, z ≠ t → z ≠ q → Way G (fun v => B v % 2 = 1 ∧ v ≠ z) q t) (tp : Way G (fun v => B v % 2 = 1 ∧ 1 ≤ A v) p t)
    (wq : Way G (fun v => B v % 2 = 1 ∧ 1 ≤ A v) q p) : False := by
  have br := ctx.L.s.br
  have ar := ctx.L.s.ar
  have aq := (ctx.d1_free qr oq).1
  have Lt := ctx.lane_sites ot; have Lp := ctx.lane_sites op; have Lq := ctx.lane_sites oq
  have pt : p ≠ t := fun k => by rw [k] at ap; omega
  have qt : q ≠ t := fun k => by rw [k] at aq; omega
  have strong : ∀ z, z ≠ t → ∃ s, (s = p ∨ s = q) ∧ s ≠ z ∧ Way G (fun v => Ov B v ∧ v ≠ z) s t := fun z zt => by
    by_cases zq : z = q
    · exact ⟨p,.inl rfl,fun k => pq (k.trans zq),tp.mono fun v k => ⟨k.1,fun j => by have := k.2; rw [j,zq,aq] at this; omega⟩⟩
    · exact ⟨q,.inr rfl,fun k => zq k.symm,free z zt zq⟩
  have wk : ∃ s, (s = p ∨ s = q) ∧ Way G (Ov B) s t := ⟨p,.inl rfl,tp.mono fun _ k => k.1⟩
  obtain ⟨B1,i,l1,u1,s1,k1,sum⟩ := flow_root ctx.L.s.bad (a:=t) (b:=t) (Pass:=Ov B) (Sink:=fun v => v = p ∨ v = q) (cs:=fun _ => 1)
    (fun v => by
      by_cases vt : v = t
      · simp only [single,if_pos vt]; rw [vt]; omega
      · simp only [single,if_neg vt]; omega) (fun v k => k)
    (fun v k => k.elim (fun k => ⟨fun j => pt (k.symm.trans j),fun j => pt (k.symm.trans j),Nat.le_refl _⟩) fun k => ⟨fun j => qt (k.symm.trans j),fun j => qt (k.symm.trans j),Nat.le_refl _⟩)
    br wk (fun z zt _ => strong z zt) wk
  obtain ⟨i1,i2⟩ := at_two pq (k1 p (.inl rfl)).1 (k1 q (.inr rfl)).1 sum
  have bp : 2 ≤ B1 p := by rw [(k1 p (.inl rfl)).2,i1]; omega
  have bq : 2 ≤ B1 q := by rw [(k1 q (.inr rfl)).2,i2]; omega
  have bt : 4 ≤ B1 t := by
    have := u1 t (fun k => k.elim pt.symm qt.symm)
    simp only [single,if_true] at this; omega
  let w : V → Nat := fun v => single t 1 v + (single p 1 v + single q 1 v)
  have wt : w t = 1 := by simp only [w,single,if_true,if_neg pt.symm,if_neg qt.symm]
  have wp : w p = 1 := by simp only [w,single,if_true,if_neg pt,if_neg pq]
  have wq' : w q = 1 := by simp only [w,single,if_true,if_neg qt,if_neg pq.symm]
  have w0 : ∀ v, v ≠ t → v ≠ p → v ≠ q → w v = 0 := fun v a b d => by simp only [w,single,if_neg a,if_neg b,if_neg d]
  have cv : ∀ {a b}, Way G (fun v => B v % 2 = 1 ∧ 1 ≤ A v) a b → Way G (fun v => 1 ≤ A v + w v) a b := fun k => k.mono fun v k => by have := k.2; omega
  refine win_rooted l1 (w:=w) (fun v => ?_) (s:=t) (by omega) Lt.2.2.2.2 (S:=fun v => 1 ≤ A v + w v) (fun v k => k)
    (fun k => by rw [ar,w0 r Lt.2.2.2.2.symm Lp.2.2.2.2.symm Lq.2.2.2.2.symm] at k; omega) (way_join (way_join (cv tp) (by omega) (cv wq)) (by omega) (.edge qr))
  by_cases vt : v = t
  · rw [vt,wt]; omega
  · by_cases vp : v = p
    · rw [vp,wp]; omega
    · by_cases vq : v = q
      · rw [vq,wq']; omega
      · rw [w0 v vt vp vq]; omega

open Classical in
/-- **`p` cuts `t` off the root, and nothing else cuts `t` off `p`: two root-layer units go from `t` to `p`, one donor unit to `q`.** -/
theorem two_up_win (ctx : FarCtx G c r A B e f g h) {t p : V} (ot : B t % 2 = 1) (a1 : 1 ≤ A t) (b8 : 8 ≤ B t) (op : B p % 2 = 1) (pr : ¬ G.adj p r) (pt : p ≠ t)
    (jt : Way G (Ov B) r t) (cut : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r t)
    (sol : ∀ v, B v % 2 = 1 → Way G (Ov B) r v → v ≠ p → ¬ G.adj v r → 1 ≤ A v)
    (free : ∀ k, k ≠ t → k ≠ p → Way G (fun v => B v % 2 = 1 ∧ v ≠ k) p t) : False := by
  have br := ctx.L.s.br
  have ar := ctx.L.s.ar
  have Lt := ctx.lane_sites ot; have Lp := ctx.lane_sites op
  have b9 : 9 ≤ B t := by omega
  have rp : Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r p := by
    rcases meet_at p jt.rev with k | k
    · exact (cut k.rev).elim
    · exact k.rev
  obtain ⟨q,⟨⟨oq,qp⟩,_⟩,qr,W⟩ := first_q rp.keep pr
  have Lq := ctx.lane_sites oq
  -- sites that `t` reaches around `p`
  have tr : ∀ {v}, B v % 2 = 1 ∧ v ≠ p → Way G (fun v => B v % 2 = 1 ∧ v ≠ p) t v → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r v := fun o a b =>
    cut (way_join a.rev o b)
  have qt : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) t q := fun k => tr ⟨oq,qp⟩ k (.edge qr)
  have tq : q ≠ t := fun k => cut (.edge (k ▸ qr))
  have pt' := free e Lt.1.symm Lp.1.symm
  obtain ⟨B1,l1,c1,d1,u1,s1⟩ := push_unit ctx.L.s.bad (S:=Ov B) (fun v k => k) br tq.symm (by omega) (way_join (pt'.mono fun _ k => k.1) op (W.mono fun _ k => k.1.1.1) : Way G (Ov B) q t)
  let w : V → Nat := fun v => single t 3 v + single q 1 v
  have wt : w t = 3 := by simp only [w,single,if_true,if_neg tq.symm]
  have wq : w q = 1 := by simp only [w,single,if_true,if_neg tq]
  have w0 : ∀ v, v ≠ t → v ≠ q → w v = 0 := fun v a b => by simp only [w,single,if_neg a,if_neg b]
  have l2 := lifts l1 (w:=w) fun v => by
    by_cases vt : v = t
    · rw [vt,wt]; omega
    · by_cases vq : v = q
      · rw [vq,wq]; omega
      · rw [w0 v vt vq]; omega
  have strong : ∀ z, z ≠ t → z ≠ p → Way G (fun v => ((B v % 2 = 1 ∧ v ≠ p ∧ v ≠ t) ∧ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) t v) ∧ v ≠ z) p t := fun z zt zp => by
    have w1 : Way G (fun v => (B v % 2 = 1 ∧ v ≠ z) ∧ ¬ v = p) p t := (meet_at p (free z zt zp)).elim id id
    exact (Way.keep2 (way_off_end w1)).mono fun v k => ⟨⟨⟨k.1.1.1.1,k.1.1.2,k.1.2⟩,k.2.mono fun _ j => ⟨j.1.1.1,j.1.2⟩⟩,k.1.1.1.2⟩
  have any := (strong e Lt.1.symm Lp.1.symm).mono fun _ k => k.1
  obtain ⟨A',i,l3,s3,k3,sum⟩ := flow_up l2 (a:=t) (b:=t) (Pass:=fun v => (B v % 2 = 1 ∧ v ≠ p ∧ v ≠ t) ∧ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) t v) (Sink:=fun v => v = p)
    (cs:=fun _ => 2)
    (fun v => by
      show _ ≤ A v + w v
      by_cases vt : v = t
      · simp only [single,if_pos vt]; rw [vt,wt]; omega
      · simp only [single,if_neg vt]; omega)
    (fun v k => by
      show _ ≤ A v + w v
      have : single t 1 v = 0 := if_neg k.1.2.2
      have := sol v k.1.1 (jn_join (fun _ m => m.1) jt ot k.2.rev) k.1.2.1 fun a => tr ⟨k.1.1,k.1.2.1⟩ k.2 (.edge a)
      omega)
    (fun v k => by subst k; exact ⟨pt,pt,by omega⟩) (by show A r + w r = 0; rw [w0 r Lt.2.2.2.2.symm Lq.2.2.2.2.symm]; omega)
    ⟨p,rfl,any⟩ (fun z zt big => ⟨p,rfl,fun k => big ⟨k.symm,Nat.le_refl _⟩,strong z zt fun k => big ⟨k,Nat.le_refl _⟩⟩) ⟨p,rfl,any⟩
  have p2 : 2 ≤ A' p := by rw [(k3 p rfl).2,at_one sum]; omega
  have ar' : A' r = 0 := by
    rw [s3 r (fun k => (ctx.lane_sites k.1.1).2.2.2.2 rfl) Lp.2.2.2.2.symm Lt.2.2.2.2.symm Lt.2.2.2.2.symm]; show A r + w r = 0; rw [w0 r Lt.2.2.2.2.symm Lq.2.2.2.2.symm]; omega
  have same : ∀ v, B v % 2 = 1 ∧ v ≠ p → Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r v → A' v = A v + w v := fun v o k =>
    s3 v (fun j => tr o j.2 k) o.2 (fun j => cut (j ▸ k)) fun j => cut (j ▸ k)
  refine win_rooted l3 (w:=fun _ => 0) (fun v => Nat.zero_le _) (s:=p) (by omega) Lp.2.2.2.2 (S:=fun v => 1 ≤ A' v) (fun v k => k) (by omega)
    (way_join (W.mono fun v k => ?_) ?_ (.edge qr))
  · rw [same v k.1.1 k.1.2]
    have := sol v k.1.1.1 (k.1.2.mono fun _ j => j.1) k.1.1.2 k.2
    omega
  · show 1 ≤ A' q
    rw [same q ⟨oq,qp⟩ (.edge qr),wq]; omega

end FarCtx
end Seven
#print axioms Seven.FarCtx.clean_win
#print axioms Seven.FarCtx.lobe_win
#print axioms Seven.FarCtx.to_h_win
#print axioms Seven.FarCtx.to_g_win
#print axioms Seven.FarCtx.one_hole_win
#print axioms Seven.FarCtx.two_up_win
