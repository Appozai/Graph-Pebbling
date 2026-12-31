import SevenPassage

/-! # Two units at a door when `e` is joined to the root by odd sites
    Then two units at `e` already put a donor pebble on the root, so a door needs only two units left at the near centre, not four.
    `door_flow_eR`: no flow brings `2 - k` units to the door `w` if `2 + 2k` units stay next to `e` (`k` of them go `e -> w`).
    `cut_of_no_flow`, `no_way_of_no_flow`: the cut forms, for any reason why the flow is impossible. -/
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
/-- **One site cuts both units off the door**, whenever no flow brings both there. -/
theorem cut_of_no_flow {S : V → Prop} {w x1 x2 : V} (n12 : x1 ≠ x2) (x1w : x1 ≠ w) (x2w : x2 ≠ w)
    (nof : ∀ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) → (∀ b, m w b = 0) → into G m w = 2 →
      (∀ v, v ≠ w → outOf G m v ≤ addBoard (single x1 1) (single x2 1) v + into G m v ∧
        ((S v ∧ v ≠ x1 ∧ v ≠ x2) → into G m v ≤ 1) ∧ (¬ (S v ∧ v ≠ x1 ∧ v ≠ x2) → into G m v = 0)) → False) :
    ∃ c, (c ≠ x1 → ¬ Way G (fun v => S v ∧ v ≠ c) w x1) ∧ (c ≠ x2 → ¬ Way G (fun v => S v ∧ v ≠ c) w x2) := by
  let sup : V → Nat := addBoard (single x1 1) (single x2 1)
  let Pass : V → Prop := fun v => S v ∧ v ≠ x1 ∧ v ≠ x2
  rcases vertex_menger_supply (G:=G) sup Pass (fun v => v = w) 2
      (fun v hv => by subst hv; simp [sup,addBoard,single,x1w.symm,x2w.symm]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRw,hRnw,hlt⟩
  · exfalso
    have inw : into G m w = 2 := by
      have eq : total G.verts (fun v => if v = w then into G m w else 0) = 2 := by
        rw [← mhit]; exact total_congr fun v _ => by by_cases h : v = w <;> simp [h]
      rwa [total_ite_eq G.nodup (G.complete w)] at eq
    exact nof m madj (fun b => mstop w rfl b) inw mbal
  · let C_cut : V → Prop := fun u => ¬ R u ∧ Pass u ∧ ∃ v, R v ∧ G.adj v u
    have hcut_eq : card G C_cut = card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) := rfl
    have sup_at : ∀ z, ¬ R z → 1 ≤ sup z → 1 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun z nrz hz => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete z)
      rw [if_pos nrz] at h; omega
    have sup_both : ¬ R x1 → ¬ R x2 → 2 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nr1 nr2 => by
      have le : total G.verts (fun v => (if v = x1 then 1 else 0) + if v = x2 then 1 else 0) ≤
          total G.verts (fun v => if ¬ R v then sup v else 0) := total_le_total fun v _ => by
        by_cases e1 : v = x1
        · subst e1; simp only [if_pos nr1,if_true,if_neg n12,sup,addBoard,single]; omega
        · by_cases e2 : v = x2
          · subst e2; simp only [if_pos nr2,if_true,if_neg e1,sup,addBoard,single]; omega
          · rw [if_neg e1,if_neg e2]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete x1) 1,total_ite_eq G.nodup (G.complete x2) 1] at le
      exact le
    by_cases r1 : R x1
    · by_cases r2 : R x2
      · have hcard : card G C_cut ≤ 1 := by omega
        by_cases some : ∃ c, C_cut c
        · obtain ⟨c,hc⟩ := some
          have both : ∀ x, R x → ¬ Way G (fun v => S v ∧ v ≠ c) w x := fun x rx p => by
            obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
            have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,fun q => nru (q ▸ r1),fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
            omega
          exact ⟨c,fun _ => both x1 r1,fun _ => both x2 r2⟩
        · have both : ∀ x, R x → ¬ Way G (fun v => S v ∧ v ≠ w) w x := fun x rx p => by
            obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
            exact some ⟨u,nru,⟨su,fun q => nru (q ▸ r1),fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
          exact ⟨w,fun _ => both x1 r1,fun _ => both x2 r2⟩
      · have ge1 := sup_at x2 r2 (by simp [sup,addBoard,single])
        refine ⟨x2,fun _ p => ?_,fun q => (q rfl).elim⟩
        obtain ⟨u,nru,⟨su,u2⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r1 p
        have := card_one (G:=G) (A:=C_cut) ⟨nru,⟨su,fun q => nru (q ▸ r1),u2⟩,v,rv,vu⟩
        omega
    · have r2 : R x2 := Classical.byContradiction fun nr2 => by have := sup_both r1 nr2; omega
      have ge1 := sup_at x1 r1 (by simp [sup,addBoard,single])
      refine ⟨x1,fun q => (q rfl).elim,fun _ p => ?_⟩
      obtain ⟨u,nru,⟨su,u1⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r2 p
      have := card_one (G:=G) (A:=C_cut) ⟨nru,⟨su,u1,fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
      omega

open Classical in
/-- **No walk**, whenever no flow brings the one unit there. -/
theorem no_way_of_no_flow {S : V → Prop} {w x : V} (xw : x ≠ w)
    (nof : ∀ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) → (∀ b, m w b = 0) → into G m w = 1 →
      (∀ v, v ≠ w → outOf G m v ≤ single x 1 v + into G m v ∧
        ((S v ∧ v ≠ x) → into G m v ≤ 1) ∧ (¬ (S v ∧ v ≠ x) → into G m v = 0)) → False) : ¬ Way G S w x := fun p => by
  rcases vertex_menger_supply (G:=G) (single x 1) (fun v => S v ∧ v ≠ x) (fun v => v = w) 1
      (fun v hv => by subst hv; exact if_neg xw.symm) with ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRw,hRnw,hlt⟩
  · have inw : into G m w = 1 := by
      have eq : total G.verts (fun v => if v = w then into G m w else 0) = 1 := by
        rw [← mhit]; exact total_congr fun v _ => by by_cases h : v = w <;> simp [h]
      rwa [total_ite_eq G.nodup (G.complete w)] at eq
    exact nof m madj (fun b => mstop w rfl b) inw mbal
  · have rx : R x := Classical.byContradiction fun nr => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then single x 1 v else 0) (G.complete x)
      rw [if_pos nr] at h
      have : single x 1 x = 1 := if_pos rfl
      omega
    obtain ⟨u,nru,su,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
    have := card_one (G:=G) (A:=fun w => ¬ R w ∧ (S w ∧ w ≠ x) ∧ ∃ u, R u ∧ G.adj u w) ⟨nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩
    omega

open Classical in
/-- **The door with a root lane from `e`.** -/
theorem door_flow_eR (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e w : V} (er : e ≠ r) (ner : ¬ G.adj e r) (wr : G.adj w r) (be0 : B e = 0) (bw0 : B w = 0) (ew : e ≠ w)
    (weR : Way G (fun v => B v % 2 = 1) r e) {k : Nat} (kw : k = 0 ∨ G.adj e w)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ w ∧ t ≠ r ∧ ¬ Way G (fun v => B v % 2 = 1) r t)
    {sup : V → Nat} {Pass : V → Prop} (hsup : ∀ v, sup v ≤ B v / 2) (hsupR : ∀ v, 0 < sup v → ¬ Way G (fun v => B v % 2 = 1) r v)
    (hPass : ∀ v, Pass v → B v % 2 = 1 ∧ sup v = 0 ∧ ¬ Way G (fun v => B v % 2 = 1) r v)
    (rem : 2 + 2 * k ≤ total G.verts (fun t => if F t then B t / 2 - sup t else 0))
    {m : Arcs V} (madj : ∀ a b, 0 < m a b → G.adj a b) (mstop : ∀ b, m w b = 0) (mhit : into G m w + k = 2)
    (mbal : ∀ v, v ≠ w → outOf G m v ≤ sup v + into G m v ∧ (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)) : False := by
  have wr' : w ≠ r := adj_ne wr
  have s0 : ∀ {v}, B v = 0 → sup v = 0 := fun {v} q => by have := hsup v; rw [q] at this; omega
  have np0 : ∀ {v}, B v = 0 → ¬ Pass v := fun {v} q p => by have := (hPass v p).1; rw [q] at this; omega
  obtain ⟨v0,ev0,rest⟩ := way_first_adj weR
  rcases rest with rfl | ⟨ov0,wv0⟩
  · exact ner ev0
  · have v0e : v0 ≠ e := (adj_ne ev0).symm
    have v0r : v0 ≠ r := fun q => by rw [q,br] at ov0; omega
    have v0w : v0 ≠ w := fun q => by rw [q,bw0] at ov0; omega
    let P : V → Prop := fun u => B u % 2 = 1 ∧ Way G (fun v => B v % 2 = 1) r u
    have wR : Way G P r v0 := wv0.keep.mono fun u hu => ⟨hu.1,hu.2⟩
    obtain ⟨l,L⟩ := wR.lane v0r
    have nFv0 : ¬ F v0 := fun fu => (hF v0 fu).2.2.2 wv0
    let mF : Arcs V := fun a b => if F a ∧ b = e then B a / 2 - sup a else 0
    let m1 : Arcs V := addArcs m (addArcs mF (addArcs (copies k e w) (addArcs (copies 1 w r) (addArcs (copies 1 e v0) l))))
    have outF : ∀ v, outOf G mF v = if F v then B v / 2 - sup v else 0 := fun v => by
      by_cases q : F v
      · rw [if_pos q]
        have eq : (fun b => mF v b) = fun b => if b = e then B v / 2 - sup v else 0 := by funext b; simp [mF,q]
        unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
      · rw [if_neg q]; exact total_zero_of_all_zero fun b _ => by simp [mF,q]
    have inFe : into G mF e = total G.verts (fun t => if F t then B t / 2 - sup t else 0) :=
      total_congr fun t _ => by by_cases q : F t <;> simp [mF,q]
    have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
      total_zero_of_all_zero fun a _ => by simp [mF,ve]
    have Fe : ¬ F e := fun q => G.irrefl e (hF e q).1
    have Fw : ¬ F w := fun q => (hF w q).2.1 rfl
    have Fr : ¬ F r := fun q => (hF r q).2.2.1 rfl
    have lstop_r : ∀ b, l r b = 0 := fun b => by
      have := le_out (G:=G) l r b; have := L.stop; omega
    have loff : ∀ v, v ≠ v0 → v ≠ r → ¬ P v → outOf G l v = 0 ∧ into G l v = 0 := fun v nv0 nr q => L.off nv0 nr q
    have mr : outOf G m r = 0 ∧ into G m r = 0 := by
      have hb := mbal r wr'.symm
      have := hb.1; have := hb.2.2 (np0 br); have := s0 br
      exact ⟨by omega,by omega⟩
    have mR : ∀ v, v ≠ w → P v → outOf G m v = 0 ∧ into G m v = 0 := fun v vw pv => by
      have hb := mbal v vw
      have np : ¬ Pass v := fun q => (hPass v q).2.2 pv.2
      have s : sup v = 0 := Nat.eq_zero_of_not_pos fun q => hsupR v q pv.2
      have := hb.1; have := hb.2.2 np
      exact ⟨by omega,by omega⟩
    have mw0 : outOf G m w = 0 := total_zero_of_all_zero fun b _ => mstop b
    have nP0 : ∀ {v}, B v = 0 → ¬ P v := fun {v} q p => by have := p.1; rw [q] at this; omega
    refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),
      fun a b h => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q0 : 0 < m a b
      · exact madj a b q0
      · by_cases q1 : 0 < mF a b
        · have : F a ∧ b = e := by simp only [mF] at q1; split at q1 <;> first | assumption | omega
          rw [this.2]; exact (hF a this.1).1
        · by_cases q2 : 0 < copies k e w a b
          · rcases kw with z | adj
            · rw [z] at q2; exfalso; simp [copies] at q2
            · exact copies_adj adj q2
          · by_cases q3 : 0 < copies 1 w r a b
            · exact copies_adj wr q3
            · by_cases q4 : 0 < copies 1 e v0 a b
              · exact copies_adj ev0 q4
              · refine L.adj a b ?_; simp only [m1,addArcs] at h; omega
    · have zF : mF r b = 0 := by simp [mF,Fr]
      have zm : m r b = 0 := by have := le_out (G:=G) m r b; have := mr.1; omega
      simp only [m1,addArcs,zm,zF,copies_stop er,copies_stop wr',lstop_r b]
    · have ilr : into G l r = 1 := by
        have hbal := L.bal r; have hst := L.stop; rw [if_pos rfl,if_neg v0r.symm] at hbal; omega
      simp only [into_blank,m1,into_addArcs,into_copies,if_true,ilr]; omega
    all_goals
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
      by_cases ve : v = e
      · subst ve
        have hl := loff v v0e.symm vr (nP0 be0)
        have hb := mbal v ew
        have h1 := hb.1; have h2 := hb.2.2 (np0 be0); have h3 := s0 be0
        simp only [inFe,if_neg Fe,if_neg ew,if_neg vr,if_neg v0e.symm,hl.1,hl.2,if_true]; omega
      · by_cases vw : v = w
        · subst vw
          have hl := loff v v0w.symm vr (nP0 bw0)
          simp only [mw0,inFne v ve,if_neg Fw,if_neg ve,if_neg vr,if_neg v0w.symm,hl.1,hl.2,if_true]; omega
        · simp only [inFne v ve,if_neg ve,if_neg vw,if_neg vr]
          by_cases pv : P v
          · have hm := mR v vw pv
            have nF : ¬ F v := fun q => (hF v q).2.2.2 pv.2
            have ov := pv.1
            rw [hm.1,hm.2,if_neg nF]
            have lb := L.bal v; have lo1 := L.one v; have ls := L.start
            by_cases vv0 : v = v0
            · rw [if_neg vr,if_pos vv0] at lb
              simp only [if_pos vv0]; omega
            · rw [if_neg vr,if_neg vv0] at lb
              simp only [if_neg vv0]; omega
          · have vv0 : v ≠ v0 := fun q => pv ⟨q ▸ ov0,q ▸ wv0⟩
            have hl := loff v vv0 vr pv
            simp only [if_neg vv0,hl.1,hl.2]
            obtain ⟨b1,b2,b3⟩ := mbal v vw
            have hs := hsup v
            by_cases pa : Pass v
            · have in1 := b2 pa; have hp := hPass v pa
              by_cases fv : F v
              · rw [if_pos fv]; omega
              · rw [if_neg fv]; omega
            · have in0 := b3 pa
              by_cases fv : F v
              · rw [if_pos fv]; omega
              · rw [if_neg fv]; omega
end Seven
#print axioms Seven.cut_of_no_flow
#print axioms Seven.no_way_of_no_flow
#print axioms Seven.door_flow_eR
