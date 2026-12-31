import SevenFarOneClosed

/-! # Tools for the far centre with two units away (`FarLeft 2`)
    `lifts`: crossing any pairs at once keeps a losing board losing. `push_unit`: one unit along an odd walk, with what it changes.
    `finish_path`: a root-layer walk to `g` from a site with two pebbles, and enough units next to `e`: a win.
    `lane_finish`: two units next to `e`, an odd walk from `e` to the root, two pebbles on a neighbour of the root: a win.
    `flow_two`: two units, one of them not cut off by a single site, reach the sinks. `level_one`, `level_two`: if no single site cuts `a` off `b` and
    there are few holes, some walk from `a` to `b` has at most one hole. -/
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

theorem lifts (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {w : V → Nat} (h : ∀ v, 2 * w v ≤ B v) :
    ¬ Solves (Cart G K2Graph) (two (fun v => A v + w v) (fun v => B v - 2 * w v)) (r,0) := fun win => bad (by
  obtain ⟨m0,m1,F⟩ := biFlow_iff.1 win
  refine solves_of_biFlow (m0:=m0) (m1:=m1) ⟨F.adj0,F.adj1,F.stop0,F.stop1,?_,fun v vr => ?_,fun v vr => ?_⟩
  · have := F.hit; have := h r; omega
  · have := F.bal0 v vr; have := h v; omega
  · have := F.bal1 v vr; have := h v; omega)

open Classical in
/-- One unit goes from `x` to `w` along odd sites. No other site loses a unit; sites off the walk do not change. -/
theorem push_unit (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {S : V → Prop} (odd : ∀ v, S v → B v % 2 = 1) (br : B r = 0) {x w : V}
    (xw : x ≠ w) (px : 2 ≤ B x) (way : Way G S w x) :
    ∃ B' : Board V, ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧ B' x = B x - 2 ∧ B' w = B w + 1 ∧ (∀ v, v ≠ x → B v / 2 ≤ B' v / 2) ∧
      (∀ v, v ≠ x → v ≠ w → ¬ S v → B' v = B v) := by
  have xr : x ≠ r := fun q => by rw [q,br] at px; omega
  have nr : ¬ S r := fun k => by have := odd r k; rw [br] at this; omega
  obtain ⟨P,hP,l⟩ := push1 bad (fun v k => by have := odd v k; omega) nr xw xr px way
  refine ⟨_,l,by simp only [sent,if_true],by simp only [sent,if_neg xw.symm,if_true],fun v vx => ?_,fun v vx vw ns => ?_⟩
  · simp only [sent,if_neg vx]
    by_cases vw : v = w
    · rw [if_pos vw]; omega
    · rw [if_neg vw]
      by_cases p : P v
      · have := odd v (hP v p).1; rw [if_pos p]; omega
      · rw [if_neg p]; exact Nat.le_refl _
  · simp only [sent,if_neg vx,if_neg vw,if_neg fun p => ns (hP v p).1]

open Classical in
/-- **A root-layer pebble at `g`.** -/
theorem finish_path (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {w : V → Nat} (lift : ∀ v, 2 * w v ≤ B v) {s e g : V} (er : e ≠ r)
    (eg : G.adj e g) (gr : G.adj g r) (wg : w g = 0) {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g) (start : 2 ≤ A s + w s) (sg : s ≠ g) (sr : s ≠ r)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v + w v) (nr : ¬ S r) (way : Way G S g s)
    (near : 4 ≤ 2 * B g + total G.verts (fun t => if F t then B t / 2 - w t else 0)) : False := by
  have l1 := lifts bad lift
  obtain ⟨P,hP,l2⟩ := push0 l1 (S:=S) (fun v k => hS v k) nr sg sr start way
  have gr' : g ≠ r := adj_ne gr
  have eg' : e ≠ g := adj_ne eg
  have ag : 1 ≤ sent (fun v => A v + w v) s g P g := by simp only [sent,if_neg sg.symm,if_true]; omega
  have bg : B g - 2 * w g = B g := by rw [wg]; omega
  have fin : ∀ {A' B' : Board V}, ¬ Solves (Cart G K2Graph) (two A' B') (r,0) → 1 ≤ A' g → 2 ≤ B' g → False := fun {A' B'} l a b => by
    refine l (lift1 b (hop0 gr (by simp only [addBoard,single,if_true]; omega) (done0 ?_)))
    simp only [hop,if_neg gr'.symm,if_true]; omega
  by_cases g2 : 2 ≤ B g
  · exact fin l2 ag (by show 2 ≤ B g - 2 * w g; omega)
  · by_cases g1 : B g = 1
    · -- two units through `e`
      have near2 : 2 ≤ total G.verts (fun t => if F t then B t / 2 - w t else 0) := by omega
      obtain ⟨t,ft,pt⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun t => B t / 2 - w t) (by omega)
      obtain ⟨te,tg⟩ := hF t ft
      have te' : t ≠ e := adj_ne te
      let C : Board V := fun v => B v - 2 * w v
      have Cg : C g = 1 := by show B g - 2 * w g = 1; omega
      have Ct : 2 ≤ C t := by show 2 ≤ B t - 2 * w t; omega
      have l3 : ¬ Solves (Cart G K2Graph) (two (sent (fun v => A v + w v) s g P) (hop C t e)) (r,0) := fun q => l2 (hop1 te Ct q)
      have k := drop_one (G:=G) (F:=F) (u:=fun v => B v / 2 - w v) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
      obtain ⟨t',ft',pt'⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun v => B v / 2 - w v - single t 1 v) (by omega)
      obtain ⟨te1,tg1⟩ := hF t' ft'
      have te1' : t' ≠ e := adj_ne te1
      have Ct' : 2 ≤ hop C t e t' := by
        by_cases q : t' = t
        · simp only [hop,if_pos q,C]; simp only [single,if_pos q] at pt'; omega
        · simp only [hop,if_neg q,if_neg te1',C]; omega
      have l4 := fun q => l3 (hop1 te1 Ct' q)
      have e2 : 2 ≤ hop (hop C t e) t' e e := by simp only [hop,if_neg te1'.symm,if_neg te'.symm,if_true]; omega
      have l5 := fun q => l4 (hop1 eg e2 q)
      refine fin l5 ag ?_
      simp only [hop,if_neg eg'.symm,if_neg tg1.symm,if_neg tg.symm,if_true]; omega
    · have law := load_law l2 (by show B r - 2 * w r = 0; omega) er eg gr
      have le : total G.verts (fun t => if F t then B t / 2 - w t else 0) ≤ nearby G (sent (fun v => A v + w v) s g P) (fun v => B v - 2 * w v) e g := by
        unfold nearby
        refine total_le_total fun t _ => ?_
        by_cases ft : F t
        · rw [if_pos ft]
          by_cases p : 2 ≤ B t - 2 * w t
          · have e1 : (fun v => B v - 2 * w v) t = B t - 2 * w t := rfl
            rw [if_pos ⟨p,(hF t ft).1,(hF t ft).2⟩,e1]; omega
          · omega
        · rw [if_neg ft]; exact Nat.zero_le _
      omega

open Classical in
/-- **A root lane from `e`.** -/
theorem lane_finish (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {e d : V} (er : e ≠ r) (dr : G.adj d r) (ed : e ≠ d) {F : V → Prop}
    (hF : ∀ t, F t → G.adj t e ∧ t ≠ d ∧ t ≠ r) (two' : 2 ≤ total G.verts (fun t => if F t then B t / 2 else 0)) {S : V → Prop}
    (odd : ∀ v, S v → B v % 2 = 1 ∧ v ≠ e ∧ v ≠ d) (way : Way G S r e) (Bd : 2 ≤ B d) : False := by
  have dr' : d ≠ r := adj_ne dr
  obtain ⟨t,ft,pt⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun t => B t / 2) (by omega)
  obtain ⟨te,td,tr⟩ := hF t ft
  have te' : t ≠ e := adj_ne te
  have l1 : ¬ Solves (Cart G K2Graph) (two A (hop B t e)) (r,0) := fun q => bad (hop1 te (by omega) q)
  have k := drop_one (G:=G) (F:=F) (u:=fun v => B v / 2) (W:=single t 1) (x:=t) (fun v q => if_neg q) (Nat.le_of_eq (if_pos rfl))
  obtain ⟨t',ft',pt'⟩ := exists_of_total_pos (G:=G) (P:=F) (f:=fun v => B v / 2 - single t 1 v) (by omega)
  obtain ⟨te1,td1,tr1⟩ := hF t' ft'
  have te1' : t' ≠ e := adj_ne te1
  have p' : 2 ≤ hop B t e t' := by
    by_cases q : t' = t
    · simp only [hop,if_pos q]; simp only [single,if_pos q] at pt'; rw [q] at pt' ⊢; omega
    · simp only [hop,if_neg q,if_neg te1']; omega
  have l2 : ¬ Solves (Cart G K2Graph) (two A (hop (hop B t e) t' e)) (r,0) := fun q => l1 (hop1 te1 p' q)
  have par : ∀ v, v ≠ e → hop (hop B t e) t' e v % 2 = B v % 2 := fun v ve => by
    have a : hop B t e v % 2 = B v % 2 := by
      simp only [hop,if_neg ve]
      by_cases q : v = t
      · rw [if_pos q]; rw [q]; omega
      · rw [if_neg q]
    by_cases q : v = t'
    · have : hop (hop B t e) t' e v = hop B t e t' - 2 := by rw [q]; simp only [hop,if_true]
      rw [this]; rw [q] at a; rw [q]; omega
    · have : hop (hop B t e) t' e v = hop B t e v := by simp only [hop,if_neg q,if_neg ve]
      rw [this]; exact a
  have e2 : 2 ≤ hop (hop B t e) t' e e := by simp only [hop,if_neg te1'.symm,if_neg te'.symm,if_true]; omega
  have r0 : hop (hop B t e) t' e r = 0 := by simp only [hop,if_neg tr1.symm,if_neg er.symm,if_neg tr.symm]; exact br
  have d2 : 2 ≤ hop (hop B t e) t' e d := by simp only [hop,if_neg td1.symm,if_neg ed.symm,if_neg td.symm]; exact Bd
  obtain ⟨B',l3,_,b2,_,b4⟩ := push_unit l2 (S:=S) (fun v k => by rw [par v (odd v k).2.1]; exact (odd v k).1) r0 er e2 way
  refine l3 (hop1 dr (by rw [b4 d ed.symm dr' fun k => (odd d k).2.2 rfl]; exact d2) (done1 ?_))
  simp only [hop,if_neg dr'.symm,if_true]; omega

open Classical in
/-- **Two units reach the sinks**, if no single site cuts the first off them. -/
theorem flow_two (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {a b : V} {Pass Sink : V → Prop} {cs : V → Nat}
    (units : ∀ v, single a 1 v + single b 1 v ≤ B v / 2) (hP : ∀ v, Pass v → B v % 2 = 1) (hs : ∀ v, Sink v → v ≠ a ∧ v ≠ b ∧ v ≠ r ∧ 1 ≤ cs v)
    (br : B r = 0) (strong : ∀ z, z ≠ a → ¬ (Sink z ∧ 2 ≤ cs z) → ∃ s, Sink s ∧ s ≠ z ∧ Way G (fun v => Pass v ∧ v ≠ z) s a)
    (weak : ∃ s, Sink s ∧ Way G Pass s b) :
    ∃ (B' : Board V) (i : V → Nat), ¬ Solves (Cart G K2Graph) (two A B') (r,0) ∧ (∀ v, ¬ Sink v → B v / 2 ≤ B' v / 2 + single a 1 v + single b 1 v) ∧
      (∀ v, ¬ Pass v → ¬ Sink v → v ≠ a → v ≠ b → B' v = B v) ∧ (∀ v, Sink v → i v ≤ cs v ∧ B' v = B v + i v) ∧
      total G.verts (fun v => if Sink v then i v else 0) = 2 := by
  have ar : a ≠ r := fun q => by have := units r; rw [← q] at this; simp only [single,if_true] at this; rw [q,br] at this; omega
  rcases menger_cap (G:=G) (fun v => single a 1 v + single b 1 v) cs Pass Sink 2 (fun v k => by
      simp only [single,if_neg (hs v k).1,if_neg (hs v k).2.1]) with ⟨m,madj,mstop,mhit,mcap,mbal⟩ | ⟨R,hR,hlt⟩
  · have os : ∀ v, Sink v → outOf G m v = 0 := fun v k => total_zero_of_all_zero fun b _ => mstop v k b
    have hE : ∀ v, 2 * outOf G m v ≤ B v + into G m v := fun v => by
      by_cases k : Sink v
      · rw [os v k]; omega
      · obtain ⟨b1,b2,b3⟩ := mbal v k
        have := units v
        by_cases p : Pass v
        · have := b2 p; have := hP v p; omega
        · have := b3 p; omega
    refine ⟨fun v => B v + into G m v - 2 * outOf G m v,fun v => into G m v,?_,fun v k => ?_,fun v p k va vb => ?_,fun v k => ⟨mcap v k,?_⟩,mhit⟩
    · refine flow_loss (l0:=fun _ _ => 0) bad (fun _ _ h => absurd h (Nat.lt_irrefl 0)) madj (fun _ => rfl) (fun b => ?_)
        (fun v => by rw [out_blank,into_blank]; omega) (fun v => by have := hE v; omega)
      have rs : ¬ Sink r := fun k => (hs r k).2.2.1 rfl
      have b0 := mbal r rs
      have := b0.1; have := b0.2.2 (fun p => by have := hP r p; rw [br] at this; omega); have := units r; have := le_out (G:=G) m r b
      omega
    · obtain ⟨b1,b2,b3⟩ := mbal v k
      dsimp only
      by_cases p : Pass v
      · have := b2 p; have := hP v p; omega
      · have := b3 p; omega
    · obtain ⟨b1,b2,b3⟩ := mbal v k
      have := b3 p
      simp only [single,if_neg va,if_neg vb] at b1
      dsimp only; omega
    · dsimp only; rw [os v k]; omega
  · exfalso
    let k : V → Nat := fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sink w then cs w else if Pass w then 1 else 0) else 0
    have kk : ∀ {z}, ¬ R z → (∃ u, R u ∧ G.adj u z) → (Sink z ∨ Pass z) → 1 ≤ k z := fun {z} nz ez w => by
      simp only [k]; rw [if_pos ⟨nz,ez⟩]
      by_cases s : Sink z
      · rw [if_pos s]; exact (hs z s).2.2.2
      · rw [if_neg s,if_pos (w.resolve_left s)]; exact Nat.le_refl _
    have one : ∀ z, k z ≤ total G.verts k := fun z => le_total_of_mem (f:=k) (G.complete z)
    have same : total G.verts k = total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sink w then cs w else if Pass w then 1 else 0) else 0) := rfl
    have supA : ¬ R a → 1 + (if a = b then 1 else 0) ≤ total G.verts (fun v => if ¬ R v then single a 1 v + single b 1 v else 0) := fun ra => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then single a 1 v + single b 1 v else 0) (G.complete a)
      rw [if_pos ra] at h
      simp only [single,if_true] at h ⊢; exact h
    by_cases ra : R a
    · have exit : ∀ {z}, z ≠ a → ¬ (Sink z ∧ 2 ≤ cs z) → ∃ z', ¬ R z' ∧ (∃ u, R u ∧ G.adj u z') ∧ (Sink z' ∨ Pass z') ∧ z' ≠ z := fun {z} za big => by
        obtain ⟨s,ss,sz,w⟩ := strong z za big
        obtain ⟨z',n,h,ex⟩ := way_exit (fun q => hR s q ss) ra w
        rcases h with h | h
        · exact ⟨z',n,ex,.inl (h ▸ ss),h ▸ sz⟩
        · exact ⟨z',n,ex,.inr h.1,h.2⟩
      obtain ⟨z1,n1,x1,c1,_⟩ := exit ar.symm fun q => (hs r q.1).2.2.1 rfl
      have k1 := kk n1 x1 c1
      by_cases big : Sink z1 ∧ 2 ≤ cs z1
      · have : 2 ≤ k z1 := by simp only [k]; rw [if_pos ⟨n1,x1⟩,if_pos big.1]; exact big.2
        have := one z1; omega
      · obtain ⟨z2,n2,x2,c2,n21⟩ := exit (fun q => n1 (by rw [q]; exact ra)) big
        have := kk n2 x2 c2
        have := pay_two (G:=G) (k:=k) n21
        omega
    · have sa := supA ra
      by_cases rb : R b
      · obtain ⟨s,ss,w⟩ := weak
        obtain ⟨z',n,h,ex⟩ := way_exit (fun q => hR s q ss) rb w
        have := kk n ex (h.imp (fun q : z' = s => (q ▸ ss : Sink z')) id)
        have := one z'
        omega
      · by_cases ab : a = b
        · rw [if_pos ab] at sa; omega
        · have h := total_le_total (xs:=G.verts) (f:=fun v => (if v = a then 1 else 0) + if v = b then 1 else 0)
            (g:=fun v => if ¬ R v then single a 1 v + single b 1 v else 0) fun v _ => by
              by_cases va : v = a
              · subst va; rw [if_pos ra]; exact Nat.le_refl _
              · by_cases vb : v = b
                · subst vb; rw [if_pos rb]; exact Nat.le_refl _
                · rw [if_neg va,if_neg vb]; exact Nat.zero_le _
          rw [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at h
          omega

/-- The first hole on a walk. -/
theorem first_hole {M Z : V → Prop} {a b : V} (w : Way G M b a) :
    Way G (fun v => M v ∧ ¬ Z v) b a ∨ ∃ z, M z ∧ Z z ∧ Way G (fun v => M v ∧ ¬ Z v) z a ∧ Way G M b z := by
  induction w with
  | edge h => exact .inl (.edge h)
  | @step a c h sc w ih =>
    by_cases k : Z c
    · exact .inr ⟨c,sc,k,.edge h,w⟩
    · rcases ih with q | ⟨z,m,zz,q,p⟩
      · exact .inl (.step h ⟨sc,k⟩ q)
      · exact .inr ⟨z,m,zz,.step h ⟨sc,k⟩ q,p⟩

/-- The last hole on a walk. -/
theorem last_hole {M Z : V → Prop} {a b : V} (w : Way G M b a) :
    Way G (fun v => M v ∧ ¬ Z v) b a ∨ ∃ z, M z ∧ Z z ∧ Way G (fun v => M v ∧ ¬ Z v) b z ∧ Way G M z a := by
  rcases first_hole (Z:=Z) w.rev with q | ⟨z,m,zz,q,p⟩
  · exact .inl q.rev
  · exact .inr ⟨z,m,zz,q.rev,p.rev⟩

/-- **At most three holes and no single cut: some walk has at most one hole.** -/
theorem level_one {M Z : V → Prop} {a b : V} (ba : b ≠ a) (free : ∀ z, z ≠ a → Way G (fun v => M v ∧ v ≠ z) b a) (na : ¬ M a) (few : sites G (fun v => M v ∧ Z v) ≤ 3) :
    Way G (fun v => M v ∧ ¬ Z v) b a ∨ ∃ q, M q ∧ Z q ∧ Way G (fun v => M v ∧ ¬ Z v) q a ∧ Way G (fun v => M v ∧ ¬ Z v) b q := by
  apply Classical.byContradiction; intro no
  have no1 : ¬ Way G (fun v => M v ∧ ¬ Z v) b a := fun w => no (.inl w)
  have cut : ∀ {z}, Way G (fun v => (M v ∧ v ≠ z) ∧ ¬ Z v) b a → Way G (fun v => M v ∧ ¬ Z v) b a := fun w => w.mono fun _ k => ⟨k.1.1,k.2⟩
  have F : ∀ z, z ≠ a → ∃ q, (M q ∧ Z q) ∧ q ≠ z ∧ Way G (fun v => M v ∧ ¬ Z v) q a := fun z za => by
    rcases first_hole (Z:=Z) (free z za) with w | ⟨q,m,zq,w,_⟩
    · exact (no1 (cut w)).elim
    · exact ⟨q,⟨m.1,zq⟩,m.2,w.mono fun _ k => ⟨k.1.1,k.2⟩⟩
  have L : ∀ z, z ≠ a → ∃ q, (M q ∧ Z q) ∧ q ≠ z ∧ Way G (fun v => M v ∧ ¬ Z v) b q := fun z za => by
    rcases last_hole (Z:=Z) (free z za) with w | ⟨q,m,zq,w,_⟩
    · exact (no1 (cut w)).elim
    · exact ⟨q,⟨m.1,zq⟩,m.2,w.mono fun _ k => ⟨k.1.1,k.2⟩⟩
  have off : ∀ {q}, M q ∧ Z q → q ≠ a := fun k q => na (q ▸ k.1)
  have apart : ∀ {q q'}, M q ∧ Z q → Way G (fun v => M v ∧ ¬ Z v) q a → Way G (fun v => M v ∧ ¬ Z v) b q' → q ≠ q' := fun k w w' e => no (.inr ⟨_,k.1,k.2,w,e ▸ w'⟩)
  obtain ⟨q1,h1,_,w1⟩ := F b ba
  obtain ⟨q2,h2,n2,w2⟩ := F q1 (off h1)
  obtain ⟨p1,k1,_,v1⟩ := L b ba
  obtain ⟨p2,k2,m2,v2⟩ := L p1 (off k1)
  have := sites_ge_four (G:=G) (P:=fun v => M v ∧ Z v) n2.symm (apart h1 w1 v1) (apart h1 w1 v2) (apart h2 w2 v1) (apart h2 w2 v2) m2.symm h1 h2 k1 k2
  omega

/-- **At most two holes and no single cut: a walk without holes, or every hole is the last one on some walk.** -/
theorem level_two {M Z : V → Prop} {a b : V} (ba : b ≠ a) (free : ∀ z, z ≠ a → Way G (fun v => M v ∧ v ≠ z) b a) (na : ¬ M a)
    (few : sites G (fun v => M v ∧ Z v) ≤ 2) :
    Way G (fun v => M v ∧ ¬ Z v) b a ∨ ∀ q, M q → Z q → Way G (fun v => M v ∧ ¬ Z v) b q := by
  apply Classical.byContradiction; intro no
  have no1 : ¬ Way G (fun v => M v ∧ ¬ Z v) b a := fun w => no (.inl w)
  have L : ∀ z, z ≠ a → ∃ q, (M q ∧ Z q) ∧ q ≠ z ∧ Way G (fun v => M v ∧ ¬ Z v) b q := fun z za => by
    rcases last_hole (Z:=Z) (free z za) with w | ⟨q,m,zq,w,_⟩
    · exact (no1 (w.mono fun _ k => ⟨k.1.1,k.2⟩)).elim
    · exact ⟨q,⟨m.1,zq⟩,m.2,w.mono fun _ k => ⟨k.1.1,k.2⟩⟩
  have off : ∀ {q}, M q ∧ Z q → q ≠ a := fun k q => na (q ▸ k.1)
  refine no (.inr fun q mq zq => Classical.byContradiction fun nq => ?_)
  obtain ⟨p1,k1,_,v1⟩ := L b ba
  obtain ⟨p2,k2,m2,v2⟩ := L p1 (off k1)
  have n1 : q ≠ p1 := fun e => nq (e ▸ v1)
  have n2 : q ≠ p2 := fun e => nq (e ▸ v2)
  have := sites_ge_three (G:=G) (P:=fun v => M v ∧ Z v) n1 n2 m2.symm ⟨mq,zq⟩ k1 k2
  omega
end Seven
#print axioms Seven.lifts
#print axioms Seven.push_unit
#print axioms Seven.finish_path
#print axioms Seven.lane_finish
#print axioms Seven.flow_two
#print axioms Seven.level_one
#print axioms Seven.level_two
