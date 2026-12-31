import SevenTwoEnd

/-! # Weight two: the joined case is impossible
    `jo_false`: count the holes joined to the root. Either a pair next to `e` has a walk to the root that wins, or one site cuts it off and the gates are too few. -/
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
namespace FarCtx
variable {c : Connected G} {e f g h x1 x2 y : V}

open Classical in
/-- **The joined case is impossible.** -/
theorem jo_false (ctx : FarCtx G c r A B e f g h) (T : TwoAway G r B e f h x1 x2 y) (w4 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 4)
    (J : Jo G r B e f g h x1 y) : False := by
  obtain ⟨yx1,yx2,yf,yh,yr,yg,NN⟩ := ctx.sites2 T
  have few := ctx.jo_few T w4 J
  have ae1 := ctx.L.one e
  have od : ∀ {t}, Ne G B e t → B t % 2 = 1 := fun k => ctx.near_odd J.bf k
  have hN : ∀ {t}, Ne G B e t → A t = 0 → Jh G r A B t := fun {t} k a => ⟨⟨od k,J.all t k⟩,a⟩
  have hQ : ∀ {q}, B q % 2 = 1 → G.adj q r → Jh G r A B q := fun o a => ⟨⟨o,.edge a⟩,(ctx.d1_free a o).1⟩
  have Qn : ∀ {q}, B q % 2 = 1 → G.adj q r → ¬ Ne G B e q := fun o a k => by have := (ctx.d1_free a o).2; have := k.1; omega
  have nr : ∀ {t}, Ne G B e t → ¬ G.adj t r := fun k a => Qn (od k) a k
  -- walks bare at pairs next to `e` only
  have clean : ∀ {t p}, Ne G B e t → (∀ v, Jh G r A B v → ¬ Ne G B e v → ¬ G.adj v r → v = p) → Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r t →
      ∃ q, (B q % 2 = 1 ∧ G.adj q r) ∧ Way G (fun v => B v % 2 = 1 ∧ (1 ≤ A v ∨ Ne G B e v)) q t := fun {t p} nt only w => by
    obtain ⟨q,⟨⟨oq,_⟩,_⟩,qr,W⟩ := first_q w.keep (nr nt)
    refine ⟨q,⟨oq,qr⟩,W.mono fun v k => ⟨k.1.1.1,Classical.byContradiction fun no => ?_⟩⟩
    exact k.1.1.2 (only v ⟨⟨k.1.1.1,k.1.2.mono fun _ j => j.1⟩,Classical.byContradiction fun a => no (.inl (by omega))⟩ (fun n => no (.inr n)) k.2)
  have fin : ∀ {t q}, Ne G B e t → (B q % 2 = 1 ∧ G.adj q r) → Way G (fun v => B v % 2 = 1 ∧ (1 ≤ A v ∨ Ne G B e v)) q t → 2 ≤ A t + B t / 2 →
      (2 - A t) + sites G (fun v => Ne G B e v ∧ A v = 0 ∧ v ≠ t) ≤ 3 → False := fun {t q} nt hq W cap sum =>
    ctx.clean_win w4 J nt hq.2 hq.1 (S:=fun v => B v % 2 = 1 ∧ (1 ≤ A v ∨ Ne G B e v)) (fun v k => k.2) (fun k => (ctx.lane_sites k.1).2.2.2.2 rfl) W cap
      (Nat.le_trans lift_sum sum) nt (W.mono fun _ k => k.1)
  obtain ⟨t0,nt0,_⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun v => B v / 2) (by omega)
  -- bare pairs next to `e`
  have bareN : sites G (fun v => Ne G B e v ∧ A v = 0) ≤ 1 + A e := by
    obtain ⟨q,oq,qr,_⟩ := first_q (J.all t0 nt0) (nr nt0)
    have d := sites_drop (G:=G) (p:=Jh G r A B) (a:=q) (hQ oq qr)
    have m := sites_mono (G:=G) (p:=fun v => Ne G B e v ∧ A v = 0) (q:=fun v => Jh G r A B v ∧ v ≠ q) fun v k => ⟨hN k.1 k.2,fun j => Qn oq qr (j ▸ k.1)⟩
    omega
  have less : ∀ t, sites G (fun v => Ne G B e v ∧ A v = 0 ∧ v ≠ t) ≤ sites G (fun v => Ne G B e v ∧ A v = 0) := fun t => sites_mono fun v k => ⟨k.1,k.2.1⟩
  by_cases allc : ∀ t, Ne G B e t → ∃ q, (B q % 2 = 1 ∧ G.adj q r) ∧ Way G (fun v => B v % 2 = 1 ∧ (1 ≤ A v ∨ Ne G B e v)) q t
  · by_cases s : ∃ t, Ne G B e t ∧ 1 ≤ A t
    · obtain ⟨t,nt,a⟩ := s
      obtain ⟨q,hq,W⟩ := allc t nt
      have := less t; have := nt.1
      exact fin nt hq W (by omega) (by omega)
    · have bare : ∀ t, Ne G B e t → A t = 0 := fun t nt => Classical.byContradiction fun a => s ⟨t,nt,by omega⟩
      by_cases b : ∃ t, Ne G B e t ∧ 4 ≤ B t
      · obtain ⟨t,nt,b⟩ := b
        obtain ⟨q,hq,W⟩ := allc t nt
        have d := sites_drop (G:=G) (p:=fun v => Ne G B e v ∧ A v = 0) (a:=t) ⟨nt,bare t nt⟩
        have m := sites_mono (G:=G) (p:=fun v => Ne G B e v ∧ A v = 0 ∧ v ≠ t) (q:=fun v => (Ne G B e v ∧ A v = 0) ∧ v ≠ t) fun v k => ⟨⟨k.1,k.2.1⟩,k.2.2⟩
        have := bare t nt
        exact fin nt hq W (by omega) (by omega)
      · have k := total_le_total (xs:=G.verts) (f:=fun t => if Ne G B e t then B t / 2 else 0) (g:=fun t => if Ne G B e t ∧ A t = 0 then 1 else 0) fun t _ => by
          by_cases nt : Ne G B e t
          · rw [if_pos nt,if_pos ⟨nt,bare t nt⟩]
            have : ¬ 4 ≤ B t := fun j => b ⟨t,nt,j⟩
            omega
          · rw [if_neg nt]; exact Nat.zero_le _
        have eq : total G.verts (fun t => if Ne G B e t ∧ A t = 0 then 1 else 0) = sites G (fun v => Ne G B e v ∧ A v = 0) := total_congr fun v _ => FarCtx.ite_any _ _ _ _
        omega
  -- a pair `ts` without such a walk
  obtain ⟨ts,nts,nc⟩ : ∃ t, Ne G B e t ∧ ¬ ∃ q, (B q % 2 = 1 ∧ G.adj q r) ∧ Way G (fun v => B v % 2 = 1 ∧ (1 ≤ A v ∨ Ne G B e v)) q t :=
    Classical.byContradiction fun no => allc fun t nt => Classical.byContradiction fun k => no ⟨t,nt,k⟩
  have ot := od nts
  have Lt := ctx.lane_sites ot
  have jt := J.all ts nts
  obtain ⟨p,hp,np,pr⟩ : ∃ p, Jh G r A B p ∧ ¬ Ne G B e p ∧ ¬ G.adj p r := Classical.byContradiction fun no =>
    nc (clean (p:=e) nts (fun v a b d => (no ⟨v,a,b,d⟩).elim) (jt.mono fun v k => ⟨k,(ctx.lane_sites k).1⟩))
  obtain ⟨q0,oq0,qr0,_⟩ := first_q jt (nr nts)
  have hq0 := hQ oq0 qr0
  have pq : p ≠ q0 := fun k => pr (k ▸ qr0)
  have pts : p ≠ ts := fun k => np (k ▸ nts)
  have q0ts : q0 ≠ ts := fun k => Qn oq0 qr0 (k ▸ nts)
  have oddc : ∀ {z}, ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) r ts → B z % 2 = 1 := fun {z} no => Classical.byContradiction fun ev =>
    no (jt.mono fun v k => ⟨k,fun q => ev (q ▸ k)⟩)
  obtain ⟨z,zt,zcr,zcg,zch⟩ := ctx.near_cut T w4 J nts
  -- with three other holes there is one pair, with all four units
  have lone : A e = 1 → (∀ v, Ne G B e v → 1 ≤ A v) → 8 ≤ B ts := fun ae sol => by
    have se := ctx.se_le
    have e1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) := total_congr fun t _ => FarCtx.ite_any _ _ _ _
    have e2 : total G.verts (fun t => if Ne G B e t then A t else 0) = total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then A t else 0) := total_congr fun t _ => FarCtx.ite_any _ _ _ _
    have one : ∀ v, Ne G B e v → v = ts := fun v nv => Classical.byContradiction fun n => by
      have k := pay_two (G:=G) (k:=fun t => if Ne G B e t then A t else 0) n
      simp only [if_pos nv,if_pos nts] at k
      have := sol v nv; have := sol ts nts; omega
    have k := total_le_total (xs:=G.verts) (f:=fun t => if Ne G B e t then B t / 2 else 0) (g:=fun t => if t = ts then B ts / 2 else 0) fun t _ => by
      by_cases nt : Ne G B e t
      · rw [if_pos nt,if_pos (one t nt),one t nt]; exact Nat.le_refl _
      · rw [if_neg nt]; exact Nat.zero_le _
    rw [total_ite_eq G.nodup (G.complete ts)] at k
    omega
  -- with one odd neighbour of the root, that neighbour is the cut
  have zq : (∀ q, B q % 2 = 1 → G.adj q r → q = q0) → z = q0 := fun oneq => by
    refine oneq z (oddc zcr) (Classical.byContradiction fun zr => ?_)
    obtain ⟨q,q',n,a,b⟩ := ctx.gate_one J nts zt zcr zcg zch zr
    exact n ((oneq q a.1 a.2).trans (oneq q' b.1 b.2).symm)
  by_cases uniq : ∀ v, Jh G r A B v → ¬ Ne G B e v → ¬ G.adj v r → v = p
  · have cutp : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r ts := fun w => nc (clean nts uniq w)
    by_cases two : ∃ q', (B q' % 2 = 1 ∧ G.adj q' r) ∧ q' ≠ q0
    · obtain ⟨q',⟨oq',qr'⟩,nq'⟩ := two
      have pq' : p ≠ q' := fun k => pr (k ▸ qr')
      have three := sites_ge_three (G:=G) (P:=Jh G r A B) pq pq' nq'.symm hp hq0 (hQ oq' qr')
      have mem := sites_mem_of_le_three (G:=G) (P:=Jh G r A B) pq pq' nq'.symm hp hq0 (hQ oq' qr') (by omega)
      have solN : ∀ v, Ne G B e v → 1 ≤ A v := fun v nv => Nat.pos_of_ne_zero fun a => by
        rcases mem v (hN nv a) with k | k | k
        · exact np (k ▸ nv)
        · exact Qn oq0 qr0 (k ▸ nv)
        · exact Qn oq' qr' (k ▸ nv)
      have ae : A e = 1 := by omega
      have b8 := lone ae solN
      have ats := solN ts nts
      have sol : ∀ v, B v % 2 = 1 → Way G (Ov B) r v → v ≠ p → ¬ G.adj v r → 1 ≤ A v := fun v o w n a => Nat.pos_of_ne_zero fun q => by
        by_cases nv : Ne G B e v
        · have := solN v nv; omega
        · exact n (uniq v ⟨⟨o,w⟩,q⟩ nv a)
      have sol2 : ∀ {v}, (B v % 2 = 1 ∧ v ≠ p) → Way G (fun v => B v % 2 = 1 ∧ v ≠ p) ts v → 1 ≤ A v := fun {v} o w =>
        sol v o.1 (jn_join (fun _ m => m.1) jt ot w.rev) o.2 fun a => cutp (way_join w.rev o (.edge a))
      have cg : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) g ts := fun w =>
        ctx.to_g_win T w4 (by omega) nts ats (S:=fun v => (B v % 2 = 1 ∧ v ≠ p) ∧ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) ts v) (fun v k => ⟨k.1.1,sol2 k.1 k.2⟩) (Way.keep2 w)
      have ch : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) h ts := fun w =>
        ctx.to_h_win T ot (NN nts).2.1 (NN nts).1 ats (by omega) (S:=fun v => (B v % 2 = 1 ∧ v ≠ p) ∧ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) ts v) (fun v k => by
          have jv : Way G (Ov B) r v := jn_join (fun _ m => m.1) jt ot k.2.rev
          exact ⟨k.1.1,sol2 k.1 k.2,fun q => ctx.y_nr T w4 (q ▸ jv),fun q => ctx.away_nr T w4 (q ▸ jv)⟩) (Way.keep2 w)
      have ce : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) r e := fun w => by
        obtain ⟨q1,⟨⟨oq1,_⟩,_⟩,qr1,W⟩ := first_q w.keep ctx.ner
        by_cases j : Way G (Ov B) q1 ts
        · have := less ts
          refine ctx.clean_win w4 J nts qr1 oq1 (S:=fun v => (B v % 2 = 1 ∧ 1 ≤ A v) ∨ v = e) (fun v k => .inl (k.elim (fun k => k.2) fun k => by rw [k]; omega))
            (fun k => k.elim (fun k => (ctx.lane_sites k.1).2.2.2.2 rfl) ctx.C.er.symm)
            (.step nts.2 (.inr rfl) (W.mono fun v k => .inl ⟨k.1.1.1,sol v k.1.1.1 (k.1.2.mono fun _ j => j.1) k.1.1.2 k.2⟩)) (by omega)
            (Nat.le_trans lift_sum (by omega)) nts j
        · exact ctx.lobe_win w4 J nts qr1 oq1 (W.mono fun _ k => k.1.1.1) j fun k => nr nts (k ▸ qr1)
      exact ctx.two_up_win ot ats b8 hp.1.1 pr pts jt cutp sol fun k kt kp => ctx.gate_two J nts pts cutp cg ch ce kt kp
    · have oneq : ∀ q, B q % 2 = 1 → G.adj q r → q = q0 := fun q o a => Classical.byContradiction fun n => two ⟨q,⟨o,a⟩,n⟩
      have zq0 := zq oneq
      have gp : ∀ {w}, ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) w ts → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ p) w ts := fun no k => by
        rcases meet_at q0 k with k | k
        · exact no (k.mono fun v j => ⟨j.1.1,fun q => j.2 (q.trans zq0)⟩)
        · exact cutp (way_join (k.mono fun _ j => j.1) ⟨oq0,pq.symm⟩ (.edge qr0))
      obtain ⟨q,q',n,a,b⟩ := ctx.gate_one J nts pts cutp (gp zcg) (gp zch) pr
      exact n ((oneq q a.1 a.2).trans (oneq q' b.1 b.2).symm)
  · obtain ⟨p',hp',np',pr',pp'⟩ : ∃ v, Jh G r A B v ∧ ¬ Ne G B e v ∧ ¬ G.adj v r ∧ v ≠ p := Classical.byContradiction fun no =>
      uniq fun v a b d => Classical.byContradiction fun n => no ⟨v,a,b,d,n⟩
    have p'q : p' ≠ q0 := fun k => pr' (k ▸ qr0)
    have three := sites_ge_three (G:=G) (P:=Jh G r A B) pp'.symm pq p'q hp hp' hq0
    have mem := sites_mem_of_le_three (G:=G) (P:=Jh G r A B) pp'.symm pq p'q hp hp' hq0 (by omega)
    have solN : ∀ v, Ne G B e v → 1 ≤ A v := fun v nv => Nat.pos_of_ne_zero fun a => by
      rcases mem v (hN nv a) with k | k | k
      · exact np (k ▸ nv)
      · exact np' (k ▸ nv)
      · exact Qn oq0 qr0 (k ▸ nv)
    have b8 := lone (by omega) solN
    have ats := solN ts nts
    have oneq : ∀ q, B q % 2 = 1 → G.adj q r → q = q0 := fun q o a => by
      rcases mem q (hQ o a) with k | k | k
      · exact (pr (k ▸ a)).elim
      · exact (pr' (k ▸ a)).elim
      · exact k
    have zq0 := zq oneq
    have free : ∀ k, k ≠ ts → k ≠ q0 → Way G (fun v => B v % 2 = 1 ∧ v ≠ k) q0 ts := fun k kt kq => by
      apply Classical.byContradiction; intro n
      have cr : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ k) r ts := fun w => by
        obtain ⟨q,⟨oq,_⟩,qr,W⟩ := first_q w (nr nts)
        exact n ((oneq q oq qr) ▸ W.mono fun _ j => j.1)
      have gp : ∀ {w}, ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) w ts → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ k) w ts := fun no m => by
        rcases meet_at q0 m with m | m
        · exact no (m.mono fun v j => ⟨j.1.1,fun q => j.2 (q.trans zq0)⟩)
        · exact n (m.mono fun _ j => j.1)
      obtain ⟨q,q',ne,a,b⟩ := ctx.gate_one J nts kt cr (gp zcg) (gp zch) fun a => kq (oneq k (oddc cr) a)
      exact ne ((oneq q a.1 a.2).trans (oneq q' b.1 b.2).symm)
    let M : V → Prop := fun v => (B v % 2 = 1 ∧ Way G (Ov B) r v) ∧ v ≠ ts ∧ v ≠ q0
    have base : ∀ k, k ≠ ts → k ≠ q0 → Way G (fun v => M v ∧ v ≠ k) q0 ts := fun k kt kq => by
      have w1 : Way G (fun v => (B v % 2 = 1 ∧ v ≠ k) ∧ ¬ v = q0) q0 ts := (meet_at q0 (free k kt kq)).elim id id
      exact (Way.keep2 (way_off_end w1)).mono fun v j =>
        ⟨⟨⟨j.1.1.1.1,way_join (j.2.mono fun _ m => m.1.1.1) ot jt⟩,j.1.2,j.1.1.2⟩,j.1.1.1.2⟩
    have be := base e Lt.1.symm (ctx.lane_sites oq0).1.symm
    have few2 : sites G (fun v => M v ∧ A v = 0) ≤ 2 := by
      have d := sites_drop (G:=G) (p:=Jh G r A B) (a:=q0) hq0
      have m := sites_mono (G:=G) (p:=fun v => M v ∧ A v = 0) (q:=fun v => Jh G r A B v ∧ v ≠ q0) fun v k => ⟨⟨k.1.1,k.2⟩,k.1.2.2⟩
      omega
    have Mp : M p := ⟨hp.1,pts,pq⟩
    have solid : ∀ {a b}, Way G (fun v => M v ∧ ¬ A v = 0) a b → Way G (fun v => B v % 2 = 1 ∧ 1 ≤ A v) a b := fun w => w.mono fun v k => ⟨k.1.1.1,by have := k.2; omega⟩
    rcases level_two (M:=M) (Z:=fun v => A v = 0) (a:=ts) (b:=q0) q0ts (fun z zt => by
        by_cases zq : z = q0
        · exact be.mono fun v k => ⟨k.1,fun j => k.1.2.2 (j.trans zq)⟩
        · exact base z zt zq) (fun k => k.2.1 rfl) few2 with W | R1
    · exact nc ⟨q0,⟨oq0,qr0⟩,(solid W).mono fun _ k => ⟨k.1,.inl k.2⟩⟩
    rcases level_two (M:=M) (Z:=fun v => A v = 0) (a:=q0) (b:=ts) q0ts.symm (fun z zq => by
        by_cases zt : z = ts
        · exact be.rev.mono fun v k => ⟨k.1,fun j => k.1.2.1 (j.trans zt)⟩
        · exact (base z zt zq).rev) (fun k => k.2.2 rfl) few2 with W | R2
    · exact nc ⟨q0,⟨oq0,qr0⟩,(solid W.rev).mono fun _ k => ⟨k.1,.inl k.2⟩⟩
    exact ctx.one_hole_win ot ats b8 hp.1.1 hp.2 oq0 qr0 pq free (solid (R2 p Mp hp.2).rev) (solid (R1 p Mp hp.2))
end FarCtx
end Seven
#print axioms Seven.FarCtx.jo_false
