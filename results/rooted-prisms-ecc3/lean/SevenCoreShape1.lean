import SevenCutFlow

/-! # Universal proof of `Core6` — Shape 1

Every losing prism board with `p = n`, `pairSum B = 5`, `pairSum A = 1`, `evenCount B = 4`,
and `Star G r B y` (under `Within G r` and `IsKConnected G 2`) is impossible.
In fact, the one-copy dropped board `D = B + halfFloor A` already delivers two pebbles to `r`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## Part 1: Universal weight conservation, deletion, and flow-splicing tools -/

/-- General weight conservation for any arc multiset stopping at `r`. -/
theorem weigh_gen {m : Arcs V} (w ex : V → Nat) (stop : ∀ b, m r b = 0)
    (h : ∀ a, a ≠ r → total G.verts (fun b => m a b * w b) ≤ into G m a * w a + ex a) :
    into G m r * w r ≤ total G.verts (fun a => if a ≠ r then ex a else 0) := by
  have e1 : total G.verts (fun b => into G m b * w b) =
      total G.verts (fun a => total G.verts (fun b => m a b * w b)) := by
    rw [swap_total]
    refine total_congr fun b _ => ?_
    unfold into
    generalize G.verts = l
    induction l with
    | nil => simp only [total_nil,Nat.zero_mul]
    | cons a l ih => simp only [total_cons,Nat.add_mul,ih]
  have e2 : total G.verts (fun a => total G.verts (fun b => m a b * w b)) +
      total G.verts (fun a => if a = r then into G m r * w r else 0) ≤
      total G.verts (fun b => into G m b * w b) +
      total G.verts (fun a => if a ≠ r then ex a else 0) := by
    rw [← total_add,← total_add]
    refine total_le_total fun a _ => ?_
    by_cases ar : a = r
    · subst ar
      have z : total G.verts (fun b => m a b * w b) = 0 :=
        total_zero_of_all_zero fun b _ => by rw [stop b,Nat.zero_mul]
      simp [z]
    · rw [if_neg ar,if_pos ar]; exact h a ar
  have e3 := total_ite_eq G.nodup (G.complete r) (into G m r * w r)
  omega

/-- Board-level weight bound: if `w` at most doubles across zeros of `E` and never increases across
    occupied sites of `E`, then any win of `E` forces `w r ≤ ∑_{v ≠ r} (E v / 2) * w v`. -/
theorem weigh_board {E : Board V} (r0 : E r = 0) (win : Solves G E r) (w : V → Nat)
    (h0 : ∀ u v, u ≠ r → E u = 0 → G.adj u v → w v ≤ 2 * w u)
    (h1 : ∀ u v, u ≠ r → 1 ≤ E u → G.adj u v → w v ≤ w u) :
    w r ≤ total G.verts (fun v => if v ≠ r then (E v / 2) * w v else 0) := by
  obtain ⟨m,f,_⟩ := sourced_flow win
  have hit : 1 ≤ into G m r := by have := f.hit; rw [r0] at this; omega
  have main := weigh_gen (G := G) (m := m) w (fun v => (E v / 2) * w v) f.stop fun a ar => by
    have bal := f.bal a ar
    by_cases e0 : E a = 0
    · have le := weigh_le (G := G) (m := m) (w := w) (a := a) (k := 2 * w a)
        fun b pos => h0 a b ar e0 (f.adj a b pos)
      have hmul : outOf G m a * (2 * w a) = (2 * outOf G m a) * w a := by
        rw [Nat.mul_left_comm,Nat.mul_assoc]
      have hle : (2 * outOf G m a) * w a ≤ into G m a * w a := Nat.mul_le_mul_right _ (by omega)
      omega
    · have pos : 1 ≤ E a := by omega
      have le := weigh_le (G := G) (m := m) (w := w) (a := a) (k := w a)
        fun b pos' => h1 a b ar pos (f.adj a b pos')
      have hle : outOf G m a * w a ≤ (E a / 2 + into G m a) * w a :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at hle
      omega
  have : 1 * w r ≤ into G m r * w r := Nat.mul_le_mul_right _ hit
  omega

/-- **Universal cut-barrier weight theorem (`weigh_cut_loses`).**
    If `E` has `E r = 0`, at most 3 pairs, all pairs inside `R` (`¬ R r`, no `R-r` edge), and every
    outside neighbour `u ∉ R` of `R` has `E u = 0` and no direct edge to `r` or to any occupied site
    outside `R` with an occupied walk outside `R` to `r`, then `¬ Solves G E r`. -/
theorem weigh_cut_loses {E : Board V} {R : V → Prop} (r0 : E r = 0)
    (hR0 : ¬ R r) (hRadj : ∀ a, R a → ¬ G.adj a r)
    (hp3 : pairSum G E ≤ 3) (hnoOut : ∀ v, ¬ R v → E v ≤ 1)
    (hbd0 : ∀ a u, R a → G.adj a u → ¬ R u → E u = 0)
    (hbd_far : ∀ a u, R a → G.adj a u → ¬ R u →
      ¬ (G.adj u r ∨ ∃ t, 1 ≤ E t ∧ ¬ R t ∧ G.adj u t ∧ Way G (fun s => 1 ≤ E s ∧ ¬ R s) r t)) :
    ¬ Solves G E r := by
  classical
  intro win
  let OutOcc : V → Prop := fun s => 1 ≤ E s ∧ ¬ R s
  let Top : V → Prop := fun u => u = r ∨ (OutOcc u ∧ Way G OutOcc r u)
  let NearTop : V → Prop := fun z => ¬ R z ∧ E z = 0 ∧ (G.adj z r ∨ ∃ t, OutOcc t ∧ G.adj z t ∧ Way G OutOcc r t)
  let Mid : V → Prop := fun u => NearTop u ∨ (OutOcc u ∧ ∃ z, NearTop z ∧ Way G OutOcc z u)
  let w : V → Nat := fun u => if Top u then 4 else if Mid u then 2 else 1
  have hR_not_top : ∀ u, R u → ¬ Top u := by
    rintro u hu (rfl | ⟨⟨_,nr⟩,_⟩)
    · exact hR0 hu
    · exact nr hu
  have hR_not_mid : ∀ u, R u → ¬ Mid u := by
    rintro u hu (⟨nr,_,_⟩ | ⟨⟨_,nr⟩,_⟩)
    · exact nr hu
    · exact nr hu
  have hR_nbr_low : ∀ a v, R a → G.adj a v → w v = 1 := by
    intro a v ha av
    by_cases rv : R v
    · simp only [w,if_neg (hR_not_top v rv),if_neg (hR_not_mid v rv)]
    · have ev0 : E v = 0 := hbd0 a v ha av rv
      have nt : ¬ Top v := by
        rintro (rfl | ⟨⟨ev1,_⟩,_⟩)
        · exact hRadj a ha av
        · omega
      have nm : ¬ Mid v := by
        rintro (⟨_,_,ht⟩ | ⟨⟨ev1,_⟩,_⟩)
        · exact hbd_far a v ha av rv (ht.imp id fun ⟨t,⟨et,nt⟩,vt,wt⟩ => ⟨t,et,nt,vt,wt⟩)
        · omega
      simp only [w,if_neg nt,if_neg nm]
  have hb := weigh_board (G := G) r0 win w
    (fun u v ur e0 adj => by
      by_cases ru : R u
      · rw [hR_nbr_low u v ru adj]; have : 1 ≤ w u := by simp only [w]; split <;> (try split) <;> omega
        omega
      · by_cases tv : Top v
        · have mu : Mid u := Or.inl ⟨ru,e0,by
            rcases tv with rfl | ⟨ov,wv⟩
            · exact Or.inl adj
            · exact Or.inr ⟨v,ov,adj,wv⟩⟩
          have : 2 ≤ w u := by simp only [w]; split <;> (try split) <;> first | omega | contradiction
          have : w v ≤ 4 := by simp only [w]; split <;> (try split) <;> omega
          omega
        · have : w v ≤ 2 := by simp only [w,if_neg tv]; split <;> omega
          have : 1 ≤ w u := by simp only [w]; split <;> (try split) <;> omega
          omega)
    (fun u v ur e1 adj => by
      by_cases ru : R u
      · rw [hR_nbr_low u v ru adj]; have : 1 ≤ w u := by simp only [w]; split <;> (try split) <;> omega
        omega
      · have ou : OutOcc u := ⟨e1,ru⟩
        by_cases tv : Top v
        · have tu : Top u := Or.inr ⟨ou,by
            rcases tv with rfl | ⟨ov,wv⟩
            · exact .edge adj
            · exact .step adj ov wv⟩
          have : w u = 4 := if_pos tu
          have : w v ≤ 4 := by simp only [w]; split <;> (try split) <;> omega
          omega
        · by_cases mv : Mid v
          · have mu : Mid u := Or.inr ⟨ou,by
              rcases mv with nz | ⟨ov,z,nz,wv⟩
              · exact ⟨v,nz,.edge adj⟩
              · exact ⟨z,nz,.step adj ov wv⟩⟩
            have : 2 ≤ w u := by simp only [w]; split <;> (try split) <;> first | omega | contradiction
            have : w v ≤ 2 := by simp only [w,if_neg tv]; split <;> omega
            omega
          · have : w v = 1 := by simp only [w,if_neg tv,if_neg mv]
            have : 1 ≤ w u := by simp only [w]; split <;> (try split) <;> omega
            omega)
  have hle : total G.verts (fun v => if v ≠ r then (E v / 2) * w v else 0) ≤ pairSum G E := by
    refine total_le_total fun v _ => ?_
    by_cases vr : v = r
    · simp [vr]
    · rw [if_pos vr]
      by_cases rv : R v
      · have w1 : w v = 1 := by simp only [w,if_neg (hR_not_top v rv),if_neg (hR_not_mid v rv)]
        rw [w1]; omega
      · have := hnoOut v rv; have : E v / 2 = 0 := by omega
        rw [this]; omega
  have hwr : w r = 4 := if_pos (Or.inl rfl)
  rw [hwr] at hb; omega

/-- **Two pairs behind one empty `y` and one single `q` lose (`4 ≤ 2 + 1 = 3`).** -/
theorem two_pairs_behind_zero_one {E : Board V} {R : V → Prop} {y q : V}
    (r0 : E r = 0) (yr : y ≠ r) (qr : q ≠ r) (hR0 : ¬ R r) (hRadj : ∀ a, R a → ¬ G.adj a r)
    (hp2 : pairSum G E ≤ 2) (hnoOut : ∀ v, ¬ R v → E v ≤ 1)
    (hy0 : E y = 0) (hyR : ¬ R y) (hqR : ¬ R q)
    (hbd : ∀ a u, R a → G.adj a u → ¬ R u → u = y ∨ u = q)
    (hy_noTop : ¬ (G.adj y r ∨ ∃ t, 1 ≤ E t ∧ ¬ R t ∧ t ≠ q ∧ G.adj y t ∧ Way G (fun s => 1 ≤ E s ∧ ¬ R s ∧ s ≠ q) r t))
    (hq_noTop : ¬ (G.adj q r ∨ ∃ t, 1 ≤ E t ∧ ¬ R t ∧ t ≠ q ∧ G.adj q t ∧ Way G (fun s => 1 ≤ E s ∧ ¬ R s ∧ s ≠ q) r t)) :
    ¬ Solves G E r := by
  classical
  intro win
  obtain ⟨m,f,_⟩ := sourced_flow win
  have hit : 1 ≤ into G m r := by have := f.hit; rw [r0] at this; omega
  let OutOcc : V → Prop := fun s => 1 ≤ E s ∧ ¬ R s ∧ s ≠ q
  let Top : V → Prop := fun u => u = r ∨ (OutOcc u ∧ Way G OutOcc r u)
  let Low : V → Prop := fun u => R u ∨ u = y ∨ u = q
  let w : V → Nat := fun u => if Top u then 4 else if Low u then 1 else 2
  have hLow_not_top : ∀ u, Low u → ¬ Top u := by
    rintro u (ru | rfl | rfl) (rfl | ⟨⟨e1,nr,nq⟩,_⟩)
    · exact hR0 ru
    · exact nr ru
    · exact yr rfl
    · omega
    · exact qr rfl
    · exact nq rfl
  have hLow_w : ∀ u, Low u → w u = 1 := fun u hu => by simp only [w,if_neg (hLow_not_top u hu),if_pos hu]
  have hTop_w : ∀ u, Top u → w u = 4 := fun u hu => if_pos hu
  have hMid_w : ∀ u, ¬ Top u → ¬ Low u → w u = 2 := fun u ht hl => by simp only [w,if_neg ht,if_neg hl]
  let ex : V → Nat := fun u => if R u then E u / 2 else if u = q then 1 else 0
  have hgen := weigh_gen (G := G) (m := m) w ex f.stop fun a ar => by
    have bal := f.bal a ar
    by_cases ta : Top a
    · rw [hTop_w a ta]
      have ea1 : E a ≤ 1 := by
        rcases ta with rfl | ⟨⟨_,nr,_⟩,_⟩
        · exact absurd rfl ar
        · exact hnoOut a nr
      have le := weigh_le (G := G) (m := m) (w := w) (a := a) (k := 4)
        fun b _ => by simp only [w]; split <;> (try split) <;> omega
      have : outOf G m a * 4 ≤ into G m a * 4 := Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases ra : R a
    · rw [hLow_w a (Or.inl ra)]
      have nbr1 : ∀ b, 0 < m a b → w b ≤ 1 := fun b pb => by
        have ab := f.adj a b pb
        by_cases rb : R b
        · rw [hLow_w b (Or.inl rb)]; omega
        · rcases hbd a b ra ab rb with rfl | rfl
          · rw [hLow_w b (Or.inr (Or.inl rfl))]; omega
          · rw [hLow_w b (Or.inr (Or.inr rfl))]; omega
      have le := weigh_le (G := G) (m := m) (w := w) (a := a) (k := 1) nbr1
      simp only [ex,if_pos ra]; omega
    by_cases ay : a = y
    · subst ay; rw [hLow_w a (Or.inr (Or.inl rfl))]
      have nbr2 : ∀ b, 0 < m a b → w b ≤ 2 := fun b pb => by
        have ab := f.adj a b pb
        have ntb : ¬ Top b := by
          rintro (rfl | ⟨⟨e1,nr,nq⟩,wb⟩)
          · exact hy_noTop (Or.inl ab)
          · exact hy_noTop (Or.inr ⟨b,e1,nr,nq,ab,wb⟩)
        simp only [w,if_neg ntb]; split <;> omega
      have le := weigh_le (G := G) (m := m) (w := w) (a := a) (k := 2) nbr2
      omega
    by_cases aq : a = q
    · subst aq; rw [hLow_w a (Or.inr (Or.inr rfl))]
      have nbr2 : ∀ b, 0 < m a b → w b ≤ 2 := fun b pb => by
        have ab := f.adj a b pb
        have ntb : ¬ Top b := by
          rintro (rfl | ⟨⟨e1,nr,nq⟩,wb⟩)
          · exact hq_noTop (Or.inl ab)
          · exact hq_noTop (Or.inr ⟨b,e1,nr,nq,ab,wb⟩)
        simp only [w,if_neg ntb]; split <;> omega
      have le := weigh_le (G := G) (m := m) (w := w) (a := a) (k := 2) nbr2
      have eq1 := hnoOut a hqR
      have hmul : outOf G m a * 2 = 2 * outOf G m a := Nat.mul_comm _ _
      have hmul1 : into G m a * 1 = into G m a := Nat.mul_one _
      have : outOf G m a * 2 ≤ into G m a * 1 + 1 := by omega
      dsimp only [ex]; rw [if_neg hqR,if_pos rfl]; omega
    · -- `¬ Top a ∧ ¬ Low a` (`w a = 2`)
      have nla : ¬ Low a := by rintro (h | h | h); exact ra h; exact ay h; exact aq h
      rw [hMid_w a ta nla]
      by_cases ea0 : E a = 0
      · have le := weigh_le (G := G) (m := m) (w := w) (a := a) (k := 4)
          fun b _ => by simp only [w]; split <;> (try split) <;> omega
        have : outOf G m a * 4 = (2 * outOf G m a) * 2 := by omega
        have : (2 * outOf G m a) * 2 ≤ into G m a * 2 := Nat.mul_le_mul_right _ (by omega)
        omega
      · have oa : OutOcc a := ⟨by omega,ra,aq⟩
        have ea1 := hnoOut a ra
        have nbr2 : ∀ b, 0 < m a b → w b ≤ 2 := fun b pb => by
          have ab := f.adj a b pb
          have ntb : ¬ Top b := fun tb => ta (Or.inr ⟨oa,by
            rcases tb with rfl | ⟨ob,wb⟩
            · exact .edge ab
            · exact .step ab ob wb⟩)
          simp only [w,if_neg ntb]; split <;> omega
        have le := weigh_le (G := G) (m := m) (w := w) (a := a) (k := 2) nbr2
        have : outOf G m a * 2 ≤ into G m a * 2 := Nat.mul_le_mul_right _ (by omega)
        omega
  have hwr : w r = 4 := hTop_w r (Or.inl rfl)
  have hsum : total G.verts (fun a => if a ≠ r then ex a else 0) ≤ pairSum G E + 1 := by
    have one := total_ite_eq G.nodup (G.complete q) 1
    rw [← one]; unfold pairSum; rw [← total_add]
    refine total_le_total fun a _ => ?_
    by_cases ar : a = r
    · simp [ar]
    · rw [if_pos ar]; unfold ex
      by_cases ra : R a
      · simp [ra]
      · by_cases aq : a = q
        · subst aq; simp [ra]
        · simp [ra,aq]
  have : 4 ≤ into G m r * w r := by rw [hwr]; omega
  omega

open Classical in
/-- Constructive deletion of `k` pairs from `B` (prioritizing outside `R`, so no pairs remain outside `R`)
    and emptying a set `Q` of unit sites (`B q = 1`). -/
theorem delete_pairs_singles (B : Board V) (R Q : V → Prop) (k : Nat)
    (hk1 : total G.verts (fun v => if ¬ R v then B v / 2 else 0) ≤ k)
    (hk2 : k ≤ pairSum G B) (hQ : ∀ v, Q v → B v = 1) :
    ∃ E : Board V, leBoard E B ∧
      mass G B ≤ mass G E + 2 * k + card G Q ∧
      pairSum G E + k = pairSum G B ∧
      (∀ v, ¬ R v → E v ≤ 1) ∧
      (∀ v, Q v → E v = 0) ∧
      (∀ v, ¬ Q v → E v % 2 = B v % 2) ∧
      (∀ v, B v = 0 → E v = 0) := by
  -- Step 1: drop `k - t` pairs inside `R` greedily along `G.verts`, and all pairs outside `R`.
  let t := total G.verts (fun v => if ¬ R v then B v / 2 else 0)
  have pick : ∀ (l : List V) (m : Nat), l.Nodup → m ≤ total l (fun v => if R v then B v / 2 else 0) →
      ∃ d : V → Nat, (∀ v, d v ≤ if R v then B v / 2 else 0) ∧
        (∀ v, v ∉ l → d v = 0) ∧ total l d = m := by
    intro l
    induction l with
    | nil =>
      intro m _ hm
      simp only [total_nil] at hm
      exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ => rfl,by simp only [total_nil]; omega⟩
    | cons x l ih =>
      intro m nd hm
      obtain ⟨nx,nl⟩ := List.nodup_cons.1 nd
      simp only [total_cons] at hm
      let take := min m (if R x then B x / 2 else 0)
      obtain ⟨d,hd,h0,htot⟩ := ih (m - take) nl (by omega)
      refine ⟨fun v => if v = x then take else d v,fun v => ?_,fun v nv => ?_,?_⟩
      · dsimp only; by_cases vx : v = x
        · subst vx; rw [if_pos rfl]; exact Nat.min_le_right _ _
        · rw [if_neg vx]; exact hd v
      · dsimp only
        have vx : v ≠ x := fun e => nv (e ▸ List.mem_cons_self)
        have vl : v ∉ l := fun h => nv (List.mem_cons_of_mem _ h)
        rw [if_neg vx]; exact h0 v vl
      · rw [total_cons,if_pos rfl]
        have eq : total l (fun v => if v = x then take else d v) = total l d :=
          total_congr fun v hv => if_neg (fun (e : v = x) => nx (e ▸ hv))
        have htk : take ≤ m := Nat.min_le_left _ _
        rw [eq,htot]; omega
  have split_p : total G.verts (fun v => if R v then B v / 2 else 0) + t = pairSum G B := by
    unfold pairSum; rw [← total_add]
    refine total_congr fun v _ => by by_cases h : R v <;> simp [h]
  obtain ⟨d,hd,_,hdtot⟩ := pick G.verts (k - t) G.nodup (by omega)
  let drop : V → Nat := fun v => if R v then d v else B v / 2
  have hdrop_le : ∀ v, drop v ≤ B v / 2 := fun v => by
    unfold drop; by_cases h : R v
    · rw [if_pos h]; have := hd v; rw [if_pos h] at this; exact this
    · rw [if_neg h]; exact Nat.le_refl _
  have hdrop_tot : total G.verts drop = k := by
    have e1 : total G.verts drop = total G.verts (fun v => if R v then d v else 0) + t := by
      rw [← total_add]; refine total_congr fun v _ => by by_cases h : R v <;> simp [drop,h]
    have e2 : total G.verts (fun v => if R v then d v else 0) = total G.verts d := by
      refine total_congr fun v _ => ?_
      by_cases h : R v
      · simp [h]
      · have := hd v; rw [if_neg h] at this; simp [h]; omega
    omega
  let E : Board V := fun v => if Q v then 0 else B v - 2 * drop v
  have hdrop_Q : ∀ v, Q v → drop v = 0 := fun v qv => by
    have := hdrop_le v; have := hQ v qv; omega
  refine ⟨E,fun v => by unfold E; split <;> omega,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · -- mass bound
    have hsum : mass G B = mass G E + 2 * total G.verts drop + card G Q := by
      unfold mass card
      rw [← total_scale_left,← total_add,← total_add]
      refine total_congr fun v _ => ?_
      have := hdrop_le v
      by_cases qv : Q v
      · have b1 := hQ v qv; have d0 := hdrop_Q v qv
        simp [E,qv,b1,d0]
      · simp [E,qv]; omega
    rw [hdrop_tot] at hsum; omega
  · -- pairSum E + k = pairSum B
    unfold pairSum
    rw [← hdrop_tot,← total_add]
    refine total_congr fun v _ => ?_
    have := hdrop_le v
    by_cases qv : Q v
    · have b1 := hQ v qv; have d0 := hdrop_Q v qv
      simp [E,qv,b1,d0]
    · simp [E,qv]; omega
  · intro v nr
    by_cases qv : Q v
    · simp [E,qv]
    · simp only [E,if_neg qv,drop,if_neg nr]; omega
  · intro v qv; simp [E,qv]
  · intro v nq
    have := hdrop_le v
    simp only [E,if_neg nq]; omega
  · intro v z
    by_cases qv : Q v
    · simp [E,qv]
    · simp [E,qv,z]

open Classical in
/-- Clean Menger flow structure: valid, acyclic (`Sourced`), and dead-end-free. -/
structure CleanMenger (G : Graph V) (sup : V → Nat) (Pass Sink : V → Prop) (k : Nat) (m : Arcs V) : Prop where
  adj : ∀ a b, 0 < m a b → G.adj a b
  stop : ∀ u, Sink u → ∀ w, m u w = 0
  val : total G.verts (fun v => if Sink v then into G m v else 0) = k
  bal : ∀ v, ¬ Sink v → outOf G m v ≤ sup v + into G m v
  pass : ∀ v, ¬ Sink v → Pass v → into G m v ≤ 1
  nopass : ∀ v, ¬ Sink v → ¬ Pass v → into G m v = 0
  src : Sourced G m
  live : ∀ v, ¬ Sink v → 0 < into G m v → 0 < outOf G m v

open Classical in
/-- Any flow from `vertex_menger_supply` can be minimized in total arc count to become
    `Sourced` (acyclic) and dead-end-free (`live`). -/
theorem clean_menger {sup : V → Nat} {Pass Sink : V → Prop} {k : Nat}
    (ex : ∃ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) ∧
      (∀ u, Sink u → ∀ w, m u w = 0) ∧
      total G.verts (fun v => if Sink v then into G m v else 0) = k ∧
      ∀ v, ¬ Sink v → outOf G m v ≤ sup v + into G m v ∧
        (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)) :
    ∃ m : Arcs V, CleanMenger G sup Pass Sink k m := by
  let Ok : Arcs V → Prop := fun m =>
    (∀ a b, 0 < m a b → G.adj a b) ∧ (∀ u, Sink u → ∀ w, m u w = 0) ∧
    total G.verts (fun v => if Sink v then into G m v else 0) = k ∧
    ∀ v, ¬ Sink v → outOf G m v ≤ sup v + into G m v ∧
      (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)
  have exMin : ∃ m, Ok m ∧ ∀ m', Ok m' → size G m ≤ size G m' := by
    have aux : ∀ n, (∃ m, Ok m ∧ size G m = n) → ∃ m, Ok m ∧ ∀ m', Ok m' → size G m ≤ size G m' := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rintro ⟨m,hm,hsz⟩
        by_cases best : ∀ m', Ok m' → n ≤ size G m'
        · exact ⟨m,hm,fun m' hm' => hsz ▸ best m' hm'⟩
        · have ex' : ∃ m', Ok m' ∧ size G m' < n := by
            apply Classical.byContradiction; intro no
            exact best fun m' hm' => Nat.le_of_not_lt fun lt => no ⟨m',hm',lt⟩
          obtain ⟨m',hm',lt⟩ := ex'
          exact ih _ lt ⟨m',hm',rfl⟩
    obtain ⟨m,hm⟩ := ex; exact aux _ ⟨m,hm,rfl⟩
  obtain ⟨m,⟨hadj,hstop,hval,hbal⟩,hmin⟩ := exMin
  have hlive : ∀ v, ¬ Sink v → 0 < into G m v → 0 < outOf G m v := by
    intro v hv hin
    apply Classical.byContradiction; intro no
    have ho : outOf G m v = 0 := by omega
    obtain ⟨u,hu⟩ := of_into (G := G) hin
    let m' := minus m (arc u v 1)
    have hle := arc_le (k := 1) hu
    have hok' : Ok m' := by
      refine ⟨fun a b pos => hadj a b (by unfold m' minus at pos; omega),
        fun x hx w => by have := hstop x hx w; unfold m' minus; omega, ?_, fun x hx => ?_⟩
      · rw [← hval]
        refine total_congr fun x _ => ?_
        by_cases hx : Sink x
        · have xv : x ≠ v := fun e => hv (e ▸ hx)
          have hi := into_minus (G := G) hle x
          rw [into_arc,if_neg xv] at hi
          simp [hx]; omega
        · simp [hx]
      · have hi : into G m' x + (if x = v then 1 else 0) = into G m x := by
          simpa [m',into_arc] using into_minus (G := G) hle x
        have ho' : outOf G m' x + (if x = u then 1 else 0) = outOf G m x := by
          simpa [m',out_arc] using out_minus (G := G) hle x
        have hole : outOf G m' x ≤ outOf G m x := by split at ho' <;> omega
        obtain ⟨b1,b2,b3⟩ := hbal x hx
        by_cases xv : x = v
        · subst x
          have ho0 : outOf G m' v = 0 := by omega
          simp only [if_pos rfl] at hi
          refine ⟨by omega,fun hp => by have := b2 hp; omega,fun hp => by have := b3 hp; omega⟩
        · rw [if_neg xv] at hi
          refine ⟨by omega,fun hp => by have := b2 hp; omega,fun hp => by have := b3 hp; omega⟩
    have hsz : size G m' < size G m := by
      unfold size
      have eq : total G.verts (fun x => outOf G m' x + outOf G (arc u v 1) x) = total G.verts (outOf G m) :=
        total_congr fun x _ => out_minus hle x
      rw [total_add] at eq
      have pos1 : 1 ≤ total G.verts (outOf G (arc u v 1)) := by
        have := le_total_of_mem (f := outOf G (arc u v 1)) (G.complete u)
        rw [out_arc,if_pos rfl] at this; exact this
      omega
    have := hmin m' hok'; omega
  have hsrc : Sourced G m := by
    apply Classical.byContradiction; intro bad
    have exC : ∃ c : Arcs V, (∀ a b, c a b ≤ m a b) ∧ (∃ a b, 0 < c a b) ∧
        ∀ a b, 0 < c a b → 0 < into G c a := by
      apply Classical.byContradiction; intro no
      apply bad
      intro c le some
      apply Classical.byContradiction; intro none
      exact no ⟨c,le,some,fun a b h => Nat.pos_of_ne_zero fun z => none ⟨a,b,h,z⟩⟩
    obtain ⟨c,le,⟨a0,b0,pos⟩,back⟩ := exC
    have pred : ∀ v, ∃ u, 0 < outOf G c v → 0 < c u v := by
      intro v
      by_cases h : 0 < outOf G c v
      · obtain ⟨b,hb⟩ := of_out h
        obtain ⟨u,hu⟩ := of_into (back v b hb)
        exact ⟨u,fun _ => hu⟩
      · exact ⟨v,fun q => absurd q h⟩
    let g : V → V := fun v => Classical.choose (pred v)
    have hg : ∀ v, 0 < outOf G c v → 0 < c (g v) v := fun v => Classical.choose_spec (pred v)
    let L := G.verts.filter (fun v => decide (0 < outOf G c v))
    have mem : ∀ v, v ∈ L ↔ 0 < outOf G c v := fun v => by simp [L,List.mem_filter,G.complete v]
    have start : a0 ∈ L := (mem _).mpr (Nat.lt_of_lt_of_le pos (le_out c a0 b0))
    obtain ⟨D,ne,closed,onto,sub⟩ := core g L.length L rfl (List.ne_nil_of_mem start) (fun v hv =>
      (mem _).mpr (Nat.lt_of_lt_of_le (hg v ((mem v).mp hv)) (le_out c _ _)))
    have arcD : ∀ v ∈ D, 0 < m (g v) v := fun v hv =>
      Nat.lt_of_lt_of_le (hg v ((mem v).mp (sub v hv))) (le _ _)
    have sinkD : ∀ v, Sink v → v ∉ D := fun v sv h => by
      obtain ⟨b,hb⟩ := of_out ((mem v).mp (sub v h))
      have := le v b; have := hstop v sv b; omega
    let m' : Arcs V := fun a b => m a b - if b ∈ D ∧ a = g b then 1 else 0
    have nm : ∀ a b, m' a b ≤ m a b := fun a b => Nat.sub_le _ _
    have hin : ∀ v, into G m v = into G m' v + if v ∈ D then 1 else 0 := by
      intro v
      by_cases h : v ∈ D
      · have e : m = put (take m (g v) v) (g v) v := (put_take (arcD v h)).symm
        have same : into G m' v = into G (take m (g v) v) v := by
          unfold into; congr 1; funext u; simp [m',take,h]
        have := congrArg (fun q => into G q v) e
        simp only [into_put,if_true] at this
        rw [if_pos h,same]; exact this
      · rw [if_neg h]; unfold into; congr 1; funext u; simp [m',h]
    have hout : ∀ v, v ∈ D → outOf G m' v < outOf G m v := by
      intro v h
      obtain ⟨u,hu,e⟩ := onto v h
      refine total_lt (fun b _ => nm v b) (G.complete u) ?_
      have := arcD u hu; rw [e] at this
      simp only [m',hu,e,true_and]; simp; omega
    have hle_out : ∀ v, outOf G m' v ≤ outOf G m v := fun v => total_le_total (fun b _ => nm v b)
    have hok' : Ok m' := by
      refine ⟨fun a b h => hadj a b (Nat.lt_of_lt_of_le h (nm a b)),
        fun u hu w => by have := hstop u hu w; have := nm u w; omega, ?_, fun x hx => ?_⟩
      · rw [← hval]; refine total_congr fun x _ => ?_
        by_cases sx : Sink x
        · have := hin x; rw [if_neg (sinkD x sx)] at this; simp [sx]; omega
        · simp [sx]
      · obtain ⟨b1,b2,b3⟩ := hbal x hx
        have hi := hin x
        by_cases hD : x ∈ D
        · rw [if_pos hD] at hi; have ho := hout x hD
          refine ⟨by omega,fun hp => by have := b2 hp; omega,fun hp => by have := b3 hp; omega⟩
        · rw [if_neg hD] at hi; have ho := hle_out x
          refine ⟨by omega,fun hp => by have := b2 hp; omega,fun hp => by have := b3 hp; omega⟩
    have hsz : size G m' < size G m := by
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil D ne
      exact total_lt (fun x _ => hle_out x) (G.complete v) (hout v hv)
    have := hmin m' hok'; omega
  exact ⟨m,hadj,hstop,hval,fun v hv => (hbal v hv).1,fun v hv => (hbal v hv).2.1,
    fun v hv => (hbal v hv).2.2,hsrc,hlive⟩

open Classical in
/-- Total net supply used by a `CleanMenger` flow equals its value `k`. -/
theorem CleanMenger.used_sum {sup : V → Nat} {Pass Sink : V → Prop} {k : Nat} {m : Arcs V}
    (M : CleanMenger G sup Pass Sink k m) :
    total G.verts (fun v => if ¬ Sink v then outOf G m v - into G m v else 0) = k := by
  classical
  have h1 : total G.verts (outOf G m) = total G.verts (into G m) := by
    unfold outOf into; exact swap_total G.verts G.verts m
  have h2 : total G.verts (outOf G m) =
      total G.verts (fun v => if ¬ Sink v then outOf G m v else 0) :=
    total_congr fun v _ => by
      by_cases h : Sink v
      · simp [h,no_out (M.stop v h)]
      · simp [h]
  have h3 : total G.verts (into G m) =
      total G.verts (fun v => if ¬ Sink v then into G m v else 0) + k := by
    rw [← M.val,← total_add]
    refine total_congr fun v _ => by by_cases h : Sink v <;> simp [h]
  have h4 : ∀ v, ¬ Sink v → into G m v ≤ outOf G m v := by
    intro v hv
    by_cases z : into G m v = 0
    · omega
    · have hl := M.live v hv (by omega)
      by_cases hp : Pass v
      · have := M.pass v hv hp; omega
      · have := M.nopass v hv hp; omega
  have h5 : total G.verts (fun v => if ¬ Sink v then outOf G m v else 0) =
      total G.verts (fun v => if ¬ Sink v then outOf G m v - into G m v else 0) +
      total G.verts (fun v => if ¬ Sink v then into G m v else 0) := by
    rw [← total_add]
    refine total_congr fun v _ => by
      by_cases h : Sink v
      · simp [h]
      · simp only [if_pos h,not_false_eq_true]; have := h4 v h; omega
  omega

/-- Every positive arc of a `CleanMenger` flow starts at a vertex reachable from a source (`sup > 0`). -/
theorem CleanMenger.reaches_source {sup : V → Nat} {Pass Sink : V → Prop} {k : Nat} {m : Arcs V}
    (M : CleanMenger G sup Pass Sink k m) {v : V} (hv : 0 < into G m v) :
    ∃ x, 0 < sup x ∧ ¬ Sink x ∧ (x = v ∨ PathTo m x v) ∧
      (∀ u, u = x ∨ (PathTo m x u ∧ PathTo m u v) → ¬ Sink u) := by
  obtain ⟨x,px,zx⟩ := source_of_into M.src hv
  have ox := px.out_pos (G := G)
  have nsx : ¬ Sink x := fun h => by rw [no_out (M.stop x h)] at ox; omega
  have bs := M.bal x nsx
  refine ⟨x,by omega,nsx,Or.inr px,?_⟩
  rintro u (rfl | ⟨_,puv⟩)
  · exact nsx
  · have ou := puv.out_pos (G := G)
    exact fun h => by rw [no_out (M.stop u h)] at ou; omega

/-- Every `PathTo m x v` in a `CleanMenger` flow yields a `Way G (fun u => ¬ Sink u ∧ Pass u) v x`. -/
theorem CleanMenger.path_to_way {sup : V → Nat} {Pass Sink : V → Prop} {k : Nat} {m : Arcs V}
    (M : CleanMenger G sup Pass Sink k m) {x v : V} (p : PathTo m x v) :
    Way G (fun u => ¬ Sink u ∧ Pass u) v x := by
  induction p with
  | edge h => exact .edge (M.adj _ _ h)
  | @step a c b h p ih =>
    have hc : 0 < into G m c := Nat.lt_of_lt_of_le h (le_into (G := G) m a c)
    have oc := p.out_pos (G := G)
    have nsc : ¬ Sink c := fun hs => by rw [no_out (M.stop c hs)] at oc; omega
    have pc : Pass c := Classical.byContradiction fun np => by have := M.nopass c nsc np; omega
    exact .step (M.adj _ _ h) ⟨nsc,pc⟩ ih

/-- Decrement one unit path ending at `t` (`into m t > 0`) from a `CleanMenger` flow. -/
theorem CleanMenger.dec_at {sup : V → Nat} {Pass Sink : V → Prop} {k : Nat} {m : Arcs V}
    (M : CleanMenger G sup Pass Sink k m) {t : V} (ht : Sink t) (hpos : 0 < into G m t) :
    ∃ m' : Arcs V, CleanMenger G sup Pass Sink (k - 1) m' ∧
      (∀ v, Sink v → into G m' v + (if v = t then 1 else 0) = into G m v) ∧
      (∀ a b, m' a b ≤ m a b) := by
  classical
  obtain ⟨x,px,zx⟩ := source_of_into M.src hpos
  obtain ⟨l,L,hle⟩ := lane_of_path M.src M.adj px
  let m1 := minus m l
  have hok : (∀ a b, 0 < m1 a b → G.adj a b) ∧ (∀ u, Sink u → ∀ w, m1 u w = 0) ∧
      total G.verts (fun v => if Sink v then into G m1 v else 0) = k - 1 ∧
      ∀ v, ¬ Sink v → outOf G m1 v ≤ sup v + into G m1 v ∧
        (Pass v → into G m1 v ≤ 1) ∧ (¬ Pass v → into G m1 v = 0) := by
    have hin : ∀ v, into G m1 v + into G l v = into G m v := into_minus hle
    have hout : ∀ v, outOf G m1 v + outOf G l v = outOf G m v := out_minus hle
    have hxt : x ≠ t := fun e => by
      have ox := px.out_pos (G := G); rw [e,no_out (M.stop t ht)] at ox; omega
    have hsink : ∀ v, Sink v → into G l v = if v = t then 1 else 0 := by
      intro v hv
      have lov : outOf G l v = 0 := no_out fun w => by have := hle v w; have := M.stop v hv w; omega
      have vx : v ≠ x := fun e => by
        have ox := px.out_pos (G := G); rw [← e,no_out (M.stop v hv)] at ox; omega
      have lb := L.bal v; rw [lov,if_neg vx] at lb; omega
    refine ⟨fun a b p => M.adj a b (by unfold m1 minus at p; omega),
      fun u hu w => by have := M.stop u hu w; unfold m1 minus; omega, ?_, fun v hv => ?_⟩
    · have eq : total G.verts (fun v => if Sink v then into G m1 v else 0) + 1 =
          total G.verts (fun v => if Sink v then into G m v else 0) := by
        have one := total_ite_eq G.nodup (G.complete t) 1
        rw [← one,← total_add]
        refine total_congr fun v _ => ?_
        by_cases sv : Sink v
        · have hi := hin v; have hs := hsink v sv
          by_cases vt : v = t
          · subst vt; simp [sv] at hs ⊢; omega
          · simp [sv,vt] at hs ⊢; omega
        · have vt : v ≠ t := fun e => sv (e ▸ ht)
          simp [sv,vt]
      rw [M.val] at eq; omega
    · have hi := hin v; have ho := hout v; have lb := L.bal v
      have vt : v ≠ t := fun e => hv (e ▸ ht)
      rw [if_neg vt] at lb
      have b1 := M.bal v hv
      refine ⟨by omega,fun hp => by have := M.pass v hv hp; omega,fun hp => by have := M.nopass v hv hp; omega⟩
  -- Notice clean_menger only removes cycles and dead ends off Sink, so into on Sink is UNCHANGED!)
  -- Even simpler: prove directly that m1 minus dead ends gives CleanMenger with same Sink inflows!
  -- Actually, in our proof we only need `into G m' t = into G m t - 1` and `m' ≤ m`!
  -- Make m1 `live` by stripping dead ends off Sink without touching Sink inflows.
  have stripDead : ∀ n, ∀ f : Arcs V, size G f = n →
      (∀ a b, f a b ≤ m a b) →
      (∀ v, Sink v → into G f v + (if v = t then 1 else 0) = into G m v) →
      (∀ v, ¬ Sink v → outOf G f v ≤ sup v + into G f v ∧
        (Pass v → into G f v ≤ 1) ∧ (¬ Pass v → into G f v = 0)) →
      ∃ m', CleanMenger G sup Pass Sink (k - 1) m' ∧
        (∀ v, Sink v → into G m' v + (if v = t then 1 else 0) = into G m v) ∧
        (∀ a b, m' a b ≤ m a b) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro f hsz hle_f hsink_f hbal_f
      have hadj_f : ∀ a b, 0 < f a b → G.adj a b := fun a b p => M.adj a b (Nat.lt_of_lt_of_le p (hle_f a b))
      have hstop_f : ∀ u, Sink u → ∀ w, f u w = 0 := fun u hu w => by have := hle_f u w; have := M.stop u hu w; omega
      have hsrc_f : Sourced G f := fun c le_c some => M.src c (fun a b => Nat.le_trans (le_c a b) (hle_f a b)) some
      have hval_f : total G.verts (fun v => if Sink v then into G f v else 0) = k - 1 := by
        have eq : total G.verts (fun v => if Sink v then into G f v else 0) + 1 =
            total G.verts (fun v => if Sink v then into G m v else 0) := by
          have one := total_ite_eq G.nodup (G.complete t) 1
          rw [← one,← total_add]
          refine total_congr fun v _ => ?_
          by_cases sv : Sink v
          · have hsf := hsink_f v sv
            by_cases vt : v = t
            · subst vt; simp [sv] at hsf ⊢; omega
            · simp [sv,vt] at hsf ⊢; omega
          · have vt : v ≠ t := fun e => sv (e ▸ ht)
            simp [sv,vt]
        rw [M.val] at eq; omega
      by_cases live : ∀ v, ¬ Sink v → 0 < into G f v → 0 < outOf G f v
      · exact ⟨f,⟨hadj_f,hstop_f,hval_f,fun v hv => (hbal_f v hv).1,
          fun v hv => (hbal_f v hv).2.1,fun v hv => (hbal_f v hv).2.2,hsrc_f,live⟩,hsink_f,hle_f⟩
      · have exD : ∃ v, ¬ Sink v ∧ 0 < into G f v ∧ outOf G f v = 0 := by
          apply Classical.byContradiction; intro no
          exact live fun v hv hi => Nat.pos_of_ne_zero fun z => no ⟨v,hv,hi,z⟩
        obtain ⟨v,hv,hin,ho⟩ := exD
        obtain ⟨u,hu⟩ := of_into (G := G) hin
        let f' := minus f (arc u v 1)
        have hle1 := arc_le (k := 1) hu
        have hsz' : size G f' < n := by
          rw [← hsz]; unfold size
          have eq : total G.verts (fun x => outOf G f' x + outOf G (arc u v 1) x) = total G.verts (outOf G f) :=
            total_congr fun x _ => out_minus hle1 x
          rw [total_add] at eq
          have pos1 : 1 ≤ total G.verts (outOf G (arc u v 1)) := by
            have := le_total_of_mem (f := outOf G (arc u v 1)) (G.complete u)
            rw [out_arc,if_pos rfl] at this; exact this
          omega
        refine ih (size G f') hsz' f' rfl (fun a b => Nat.le_trans (Nat.sub_le _ _) (hle_f a b))
          (fun x hx => ?_) (fun x hx => ?_)
        · have xv : x ≠ v := fun e => hv (e ▸ hx)
          have hi : into G f' x + (if x = v then 1 else 0) = into G f x := by
            simpa [f',into_arc] using into_minus (G := G) hle1 x
          rw [if_neg xv] at hi
          have := hsink_f x hx; omega
        · have hi : into G f' x + (if x = v then 1 else 0) = into G f x := by
            simpa [f',into_arc] using into_minus (G := G) hle1 x
          have ho' : outOf G f' x + (if x = u then 1 else 0) = outOf G f x := by
            simpa [f',out_arc] using out_minus (G := G) hle1 x
          have hole : outOf G f' x ≤ outOf G f x := by split at ho' <;> omega
          obtain ⟨b1,b2,b3⟩ := hbal_f x hx
          by_cases xv : x = v
          · subst x
            have ho0 : outOf G f' v = 0 := by omega
            simp only [if_pos rfl] at hi
            refine ⟨by omega,fun hp => by have := b2 hp; omega,fun hp => by have := b3 hp; omega⟩
          · rw [if_neg xv] at hi
            refine ⟨by omega,fun hp => by have := b2 hp; omega,fun hp => by have := b3 hp; omega⟩
  exact stripDead (size G m1) m1 rfl (fun a b => Nat.sub_le _ _)
    (fun v hv => by
      have hi : into G m1 v + into G l v = into G m v := into_minus (G := G) hle v
      have lov : outOf G l v = 0 := no_out fun w => by have := hle v w; have := M.stop v hv w; omega
      have vx : v ≠ x := fun e => by
        have ox := px.out_pos (G := G); rw [← e,no_out (M.stop v hv)] at ox; omega
      have lb := L.bal v; rw [lov,if_neg vx] at lb
      by_cases vt : v = t
      · subst v; simp at lb ⊢; omega
      · simp [vt] at lb ⊢; omega)
    hok.2.2.2

/-- Adding `starArcs` sending `rem v` from every `B`-pile to `y` (`Star G r B y`). -/
def starArcs (_G : Graph V) (y : V) (rem : V → Nat) : Arcs V :=
  fun u v => if v = y then rem u else 0

theorem outOf_starArcs (y : V) (rem : V → Nat) (u : V) :
    outOf G (starArcs G y rem) u = rem u := by
  unfold outOf starArcs
  exact total_ite_eq G.nodup (G.complete y) (rem u)

theorem into_starArcs (y : V) (rem : V → Nat) (v : V) :
    into G (starArcs G y rem) v = if v = y then total G.verts rem else 0 := by
  unfold into starArcs
  by_cases h : v = y
  · subst h; simp
  · simp [h,total_zero_of_all_zero fun _ _ => rfl]

/-- Extract a subset `rem ≤ avail` summing to `s` (`s ≤ total avail`). -/
theorem pick_sub (avail : V → Nat) (s : Nat) (hs : s ≤ total G.verts avail) :
    ∃ rem : V → Nat, (∀ v, rem v ≤ avail v) ∧ total G.verts rem = s := by
  have aux : ∀ (l : List V) (m : Nat), l.Nodup → m ≤ total l avail →
      ∃ rem : V → Nat, (∀ v, rem v ≤ avail v) ∧ (∀ v, v ∉ l → rem v = 0) ∧ total l rem = m := by
    intro l
    induction l with
    | nil =>
      intro m _ hm; simp only [total_nil] at hm
      exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ => rfl,by simp only [total_nil]; omega⟩
    | cons x l ih =>
      intro m nd hm
      obtain ⟨nx,nl⟩ := List.nodup_cons.1 nd
      simp only [total_cons] at hm
      let tk := min m (avail x)
      obtain ⟨rem,hle,h0,htot⟩ := ih (m - tk) nl (by omega)
      refine ⟨fun v => if v = x then tk else rem v,fun v => ?_,fun v nv => ?_,?_⟩
      · dsimp only; by_cases vx : v = x
        · subst vx; rw [if_pos rfl]; exact Nat.min_le_right _ _
        · rw [if_neg vx]; exact hle v
      · dsimp only
        have vx : v ≠ x := fun e => nv (e ▸ List.mem_cons_self)
        have vl : v ∉ l := fun h => nv (List.mem_cons_of_mem _ h)
        rw [if_neg vx]; exact h0 v vl
      · rw [total_cons,if_pos rfl]
        have eq : total l (fun v => if v = x then tk else rem v) = total l rem :=
          total_congr fun v hv => if_neg (fun (e : v = x) => nx (e ▸ hv))
        have htk : tk ≤ m := Nat.min_le_left _ _
        rw [eq,htot]; omega
  obtain ⟨rem,hle,_,htot⟩ := aux G.verts s G.nodup hs
  exact ⟨rem,hle,htot⟩

/-- Turn a flow `m` on `C` (plus leftover pairs `rem` sent to `y → w → r`, plus an optional
    `z → r` lane) into `Delivers G C r 2`. -/
theorem delivers_of_menger_star {C : Board V} {y w z : V}
    (r0 : C r = 0) (y0 : C y = 0) (w0 : C w = 0) (wy : w ≠ y) (wr : G.adj w r) (yw : G.adj y w) (yr : y ≠ r)
    (hz : z = w ∨ (z ≠ r ∧ z ≠ y ∧ z ≠ w ∧ C z = 0 ∧ Way G (fun v => C v % 2 = 1) r z))
    (allOdd : ∀ v, v ≠ r → v ≠ y → v ≠ w → v ≠ z → C v % 2 = 1)
    {Sink : V → Prop}
    (hSink_r : Sink r) (hSink_w : Sink w) (hSink_z : Sink z) (hSink_no_y : ¬ Sink y)
    (hSink_reach : ∀ v, Sink v → v ≠ r → v ≠ w → v ≠ z → Way G (fun u => C u % 2 = 1) r v)
    (hSink_all_reach : ∀ v, C v % 2 = 1 → Way G (fun u => C u % 2 = 1) r v → Sink v)
    (no_pile_r : ∀ x, 2 ≤ C x → ¬ Way G (fun u => C u % 2 = 1) r x)
    (near_y : ∀ x, 2 ≤ C x → G.adj x y)
    {m : Arcs V} {k : Nat}
    (M : CleanMenger G (fun v => C v / 2) (fun v => C v % 2 = 1) Sink k m)
    (hstar : (3 ≤ into G m w ∧ k + 2 ≤ pairSum G C) ∨
      (1 ≤ into G m w ∧ 2 ≤ into G m z ∧ z ≠ w ∧ k + 2 ≤ pairSum G C) ∨
      (2 ≤ into G m w ∧ k + 4 ≤ pairSum G C) ∨
      (2 ≤ into G m z ∧ z ≠ w ∧ k + 4 ≤ pairSum G C)) :
    Delivers G C r 2 := by
  classical
  have wr_ne : w ≠ r := adj_ne wr
  have zero_other : ∀ v, Sink v → v ≠ w → v ≠ z → into G m v = 0 := by
    intro v hv vw vz
    apply Nat.eq_zero_of_not_pos; intro pos
    obtain ⟨x,supx,nsx,hx,_⟩ := M.reaches_source pos
    have px : 2 ≤ C x := by omega
    rcases hx with rfl | p
    · exact nsx hv
    · have wxv : Way G (fun u => C u % 2 = 1) v x := (M.path_to_way p).mono fun _ h => h.2
      by_cases vr : v = r
      · subst vr; exact no_pile_r x px wxv
      · have wvr := hSink_reach v hv vr vw vz
        have ov : C v % 2 = 1 := allOdd v vr (fun e => hSink_no_y (e ▸ hv)) vw vz
        exact no_pile_r x px ((wxv.append ov wvr).mono fun _ h => h.elim id id)
  have no_pile_sink : ∀ v, Sink v → C v / 2 = 0 := by
    intro v hv
    apply Nat.eq_zero_of_not_pos; intro hp
    have pv : 2 ≤ C v := by omega
    by_cases vr : v = r
    · rw [vr,r0] at pv; omega
    · by_cases vw : v = w
      · rw [vw,w0] at pv; omega
      · by_cases vz : v = z
        · rcases hz with rfl | ⟨_,_,_,z0,_⟩
          · exact vw vz
          · rw [vz,z0] at pv; omega
        · exact no_pile_r v pv (hSink_reach v hv vr vw vz)
  have makeRem : ∀ s, k + s ≤ pairSum G C →
      ∃ rem : V → Nat, (∀ v, rem v ≤ if ¬ Sink v then C v / 2 - (outOf G m v - into G m v) else 0) ∧
        total G.verts rem = s := by
    intro s hs
    have hused := M.used_sum
    have hsum : total G.verts (fun v => if ¬ Sink v then C v / 2 - (outOf G m v - into G m v) else 0) + k =
        pairSum G C := by
      rw [← hused,← total_add]
      unfold pairSum
      refine total_congr fun v _ => ?_
      by_cases sv : Sink v
      · simp [sv,no_pile_sink v sv]
      · have b := M.bal v sv; simp [sv]; omega
    exact pick_sub _ s (by omega)
  have star_adj : ∀ rem : V → Nat, (∀ v, rem v ≤ if ¬ Sink v then C v / 2 - (outOf G m v - into G m v) else 0) →
      ∀ a b, 0 < starArcs G y rem a b → G.adj a b := by
    intro rem hrem a b pos
    unfold starArcs at pos
    by_cases by' : b = y
    · subst by'; rw [if_pos rfl] at pos
      have := hrem a
      by_cases sa : Sink a
      · rw [if_neg (Classical.not_not.2 sa)] at this; omega
      · rw [if_pos sa] at this; exact near_y a (by omega)
    · rw [if_neg by'] at pos; omega
  have star_stop : ∀ rem : V → Nat, (∀ v, rem v ≤ if ¬ Sink v then C v / 2 - (outOf G m v - into G m v) else 0) →
      ∀ b, starArcs G y rem r b = 0 := by
    intro rem hrem b
    have hr : rem r = 0 := by have := hrem r; simp [hSink_r] at this; exact this
    unfold starArcs; simp [hr]
  have m_stop_r : ∀ b, m r b = 0 := M.stop r hSink_r
  have m_y_zero : outOf G m y = 0 ∧ into G m y = 0 := by
    have ny : ¬ (C y % 2 = 1) := by omega
    have iy : into G m y = 0 := M.nopass y hSink_no_y ny
    have by' := M.bal y hSink_no_y
    exact ⟨by omega,iy⟩
  -- Helper: check balance at any `v ≠ r, y, w` when adding `starArcs` to `m`
  have m_star_bal : ∀ rem : V → Nat,
      (∀ v, rem v ≤ if ¬ Sink v then C v / 2 - (outOf G m v - into G m v) else 0) →
      ∀ v, v ≠ r → v ≠ y → v ≠ w → v ≠ z →
        2 * (outOf G m v + rem v) ≤ C v + into G m v := by
    intro rem hrem v vr vy vw vz
    have ov : C v % 2 = 1 := allOdd v vr vy vw vz
    by_cases sv : Sink v
    · have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
      have o0 : outOf G m v = 0 := no_out (M.stop v sv)
      omega
    · have hr := hrem v; rw [if_pos sv] at hr
      have bp := M.pass v sv ov
      have bm := M.bal v sv
      omega
  rcases hstar with ⟨hw3,hrem2⟩ | ⟨hw1,hz2,zw,hrem2⟩ | ⟨hw2,hrem4⟩ | ⟨hz2,zw,hrem4⟩
  · -- Case 1: 3 into w + 2 pairs via y → w → r
    obtain ⟨rem,hrem,hsum⟩ := makeRem 2 hrem2
    let f := addArcs (addArcs (addArcs m (starArcs G y rem)) (arc y w 1)) (arc w r 2)
    refine delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩
    · intro a b pos
      unfold f addArcs at pos
      by_cases h1 : 0 < m a b
      · exact M.adj a b h1
      by_cases h2 : 0 < starArcs G y rem a b
      · exact star_adj rem hrem a b h2
      by_cases h3 : 0 < arc y w 1 a b
      · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
      · obtain ⟨e1,e2⟩ := arc_pos (show 0 < arc w r 2 a b by omega); rw [e1,e2]; exact wr
    · intro b; unfold f addArcs arc
      rw [m_stop_r b,star_stop rem hrem b,if_neg (fun h => yr h.1.symm),if_neg (fun h => wr_ne h.1.symm)]
    · simp [f,into_addArcs,into_starArcs,into_arc]; omega
    · intro v vr
      simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc]
      by_cases vy : v = y
      · subst v; have ry : rem y = 0 := by have := hrem y; simp [hSink_no_y,y0] at this; exact this
        simp [vr,wy.symm,ry,m_y_zero.1,m_y_zero.2,hsum]
      by_cases vw : v = w
      · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [hSink_w] at this; exact this
        have ow0 : outOf G m w = 0 := no_out (M.stop w hSink_w)
        simp [vr,wy,rw0,ow0]; omega
      by_cases vz : v = z
      · subst v; have rz0 : rem z = 0 := by have := hrem z; simp [hSink_z] at this; exact this
        have oz0 : outOf G m z = 0 := no_out (M.stop z hSink_z)
        simp [vr,vy,vw,rz0,oz0]
      · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
        exact m_star_bal rem hrem v vr vy vw vz
  · -- Case 2: 1 into w, 2 into z (z ≠ w) + 2 pairs via y → w → r + z → r lane
    rcases hz with rfl | ⟨zr,zy,_,z0,wzr⟩
    · exact absurd rfl zw
    obtain ⟨lz,Lz⟩ := wzr.keep.lane zr
    obtain ⟨rem,hrem,hsum⟩ := makeRem 2 hrem2
    -- Every vertex with positive outOf lz (≠ z) is in Sink \ {r, y, w, z}, hence m = 0 and rem = 0 there!
    have lz_disj : ∀ v, v ≠ z → 0 < outOf G lz v → Sink v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ C v % 2 = 1 := by
      intro v vz pos
      have hv := Lz.on v pos
      rcases hv with rfl | ⟨ov,wvr⟩
      · exact absurd rfl vz
      · have vr : v ≠ r := fun e => by rw [e,r0] at ov; omega
        have vy : v ≠ y := fun e => by rw [e,y0] at ov; omega
        have vw : v ≠ w := fun e => by rw [e,w0] at ov; omega
        exact ⟨hSink_all_reach v ov wvr,vr,vy,vw,ov⟩
    have lz_r_out : outOf G lz r = 0 := Lz.stop
    have lz_r_in : into G lz r = 1 := by have := Lz.bal r; rw [lz_r_out,if_pos rfl,if_neg zr.symm] at this; omega
    let f := addArcs (addArcs (addArcs (addArcs m (starArcs G y rem)) (arc y w 1)) (arc w r 1)) lz
    refine delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩
    · intro a b pos; unfold f addArcs at pos
      by_cases h1 : 0 < m a b; · exact M.adj a b h1
      by_cases h2 : 0 < starArcs G y rem a b; · exact star_adj rem hrem a b h2
      by_cases h3 : 0 < arc y w 1 a b; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
      by_cases h4 : 0 < arc w r 1 a b; · obtain ⟨e1,e2⟩ := arc_pos h4; rw [e1,e2]; exact wr
      · exact Lz.adj a b (by omega)
    · intro b; unfold f addArcs arc
      have zr' : lz r b = 0 := by have := le_out (G := G) lz r b; rw [lz_r_out] at this; omega
      rw [m_stop_r b,star_stop rem hrem b,if_neg (fun h => yr h.1.symm),if_neg (fun h => wr_ne h.1.symm),zr']
    · simp [f,into_addArcs,into_starArcs,into_arc,lz_r_in]; omega
    · intro v vr
      simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc]
      by_cases vy : v = y
      · subst v; have ry : rem y = 0 := by have := hrem y; simp [hSink_no_y,y0] at this; exact this
        have o0 : outOf G lz y = 0 := by
          apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj y zy.symm p).2.2.1 rfl
        simp [vr,wy.symm,ry,m_y_zero.1,m_y_zero.2,hsum,o0]; omega
      by_cases vw : v = w
      · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [hSink_w] at this; exact this
        have ow0 : outOf G m w = 0 := no_out (M.stop w hSink_w)
        have ol0 : outOf G lz w = 0 := by
          apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj w zw.symm p).2.2.2.1 rfl
        simp [vr,wy,rw0,ow0,ol0]; omega
      by_cases vz : v = z
      · subst v; have rz0 : rem z = 0 := by have := hrem z; simp [hSink_z] at this; exact this
        have oz0 : outOf G m z = 0 := no_out (M.stop z hSink_z)
        have olz : outOf G lz z = 1 := by have := Lz.bal z; rw [Lz.start,if_pos rfl,if_neg zr] at this; omega
        simp [vr,vy,vw,rz0,oz0,olz]; omega
      · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
        by_cases ol : 0 < outOf G lz v
        · obtain ⟨sv,_,_,_,ov⟩ := lz_disj v vz ol
          have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
          have o0 : outOf G m v = 0 := no_out (M.stop v sv)
          have lb := Lz.bal v; rw [if_neg vr,if_neg vz] at lb
          have l1 := Lz.one v; omega
        · have l0 : outOf G lz v = 0 := by omega
          have mb := m_star_bal rem hrem v vr vy vw vz; omega
  · -- Case 3: 2 into w + 4 pairs via y → w → r
    obtain ⟨rem,hrem,hsum⟩ := makeRem 4 hrem4
    let f := addArcs (addArcs (addArcs m (starArcs G y rem)) (arc y w 2)) (arc w r 2)
    refine delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩
    · intro a b pos; unfold f addArcs at pos
      by_cases h1 : 0 < m a b; · exact M.adj a b h1
      by_cases h2 : 0 < starArcs G y rem a b; · exact star_adj rem hrem a b h2
      by_cases h3 : 0 < arc y w 2 a b; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
      · obtain ⟨e1,e2⟩ := arc_pos (show 0 < arc w r 2 a b by omega); rw [e1,e2]; exact wr
    · intro b; unfold f addArcs arc
      rw [m_stop_r b,star_stop rem hrem b,if_neg (fun h => yr h.1.symm),if_neg (fun h => wr_ne h.1.symm)]
    · simp [f,into_addArcs,into_starArcs,into_arc]; omega
    · intro v vr
      simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc]
      by_cases vy : v = y
      · subst v; have ry : rem y = 0 := by have := hrem y; simp [hSink_no_y,y0] at this; exact this
        simp [vr,wy.symm,ry,m_y_zero.1,m_y_zero.2,hsum]
      by_cases vw : v = w
      · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [hSink_w] at this; exact this
        have ow0 : outOf G m w = 0 := no_out (M.stop w hSink_w)
        simp [vr,wy,rw0,ow0]; omega
      by_cases vz : v = z
      · subst v; have rz0 : rem z = 0 := by have := hrem z; simp [hSink_z] at this; exact this
        have oz0 : outOf G m z = 0 := no_out (M.stop z hSink_z)
        simp [vr,vy,vw,rz0,oz0]
      · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
        exact m_star_bal rem hrem v vr vy vw vz
  · -- Case 4: 2 into z (z ≠ w) + 4 pairs via y → w → r + z → r lane
    rcases hz with rfl | ⟨zr,zy,_,z0,wzr⟩
    · exact absurd rfl zw
    obtain ⟨lz,Lz⟩ := wzr.keep.lane zr
    obtain ⟨rem,hrem,hsum⟩ := makeRem 4 hrem4
    have lz_disj : ∀ v, v ≠ z → 0 < outOf G lz v → Sink v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ C v % 2 = 1 := by
      intro v vz pos
      rcases Lz.on v pos with rfl | ⟨ov,wvr⟩
      · exact absurd rfl vz
      · have vr : v ≠ r := fun e => by rw [e,r0] at ov; omega
        have vy : v ≠ y := fun e => by rw [e,y0] at ov; omega
        have vw : v ≠ w := fun e => by rw [e,w0] at ov; omega
        exact ⟨hSink_all_reach v ov wvr,vr,vy,vw,ov⟩
    have lz_r_out : outOf G lz r = 0 := Lz.stop
    have lz_r_in : into G lz r = 1 := by have := Lz.bal r; rw [lz_r_out,if_pos rfl,if_neg zr.symm] at this; omega
    let f := addArcs (addArcs (addArcs (addArcs m (starArcs G y rem)) (arc y w 2)) (arc w r 1)) lz
    refine delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩
    · intro a b pos; unfold f addArcs at pos
      by_cases h1 : 0 < m a b; · exact M.adj a b h1
      by_cases h2 : 0 < starArcs G y rem a b; · exact star_adj rem hrem a b h2
      by_cases h3 : 0 < arc y w 2 a b; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
      by_cases h4 : 0 < arc w r 1 a b; · obtain ⟨e1,e2⟩ := arc_pos h4; rw [e1,e2]; exact wr
      · exact Lz.adj a b (by omega)
    · intro b; unfold f addArcs arc
      have zr' : lz r b = 0 := by have := le_out (G := G) lz r b; rw [lz_r_out] at this; omega
      rw [m_stop_r b,star_stop rem hrem b,if_neg (fun h => yr h.1.symm),if_neg (fun h => wr_ne h.1.symm),zr']
    · simp [f,into_addArcs,into_starArcs,into_arc,lz_r_in]; omega
    · intro v vr
      simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc]
      by_cases vy : v = y
      · subst v; have ry : rem y = 0 := by have := hrem y; simp [hSink_no_y,y0] at this; exact this
        have o0 : outOf G lz y = 0 := by
          apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj y zy.symm p).2.2.1 rfl
        simp [vr,wy.symm,ry,m_y_zero.1,m_y_zero.2,hsum,o0]; omega
      by_cases vw : v = w
      · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [hSink_w] at this; exact this
        have ow0 : outOf G m w = 0 := no_out (M.stop w hSink_w)
        have ol0 : outOf G lz w = 0 := by
          apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj w zw.symm p).2.2.2.1 rfl
        simp [vr,wy,rw0,ow0,ol0]; omega
      by_cases vz : v = z
      · subst v; have rz0 : rem z = 0 := by have := hrem z; simp [hSink_z] at this; exact this
        have oz0 : outOf G m z = 0 := no_out (M.stop z hSink_z)
        have olz : outOf G lz z = 1 := by have := Lz.bal z; rw [Lz.start,if_pos rfl,if_neg zr] at this; omega
        simp [vr,vy,vw,rz0,oz0,olz]; omega
      · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
        by_cases ol : 0 < outOf G lz v
        · obtain ⟨sv,_,_,_,ov⟩ := lz_disj v vz ol
          have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
          have o0 : outOf G m v = 0 := no_out (M.stop v sv)
          have lb := Lz.bal v; rw [if_neg vr,if_neg vz] at lb
          have l1 := Lz.one v; omega
        · have l0 : outOf G lz v = 0 := by omega
          have mb := m_star_bal rem hrem v vr vy vw vz; omega

/-- **Universal splicing lemma:**
    If `m` is a `CleanMenger` flow of value `2` on `B` (`pairSum B = 5`) into `t ∈ {w, z}`,
    and `a` has `B a = 1` with `Way G (Od B) t a`, then `D = B + single a 1` delivers `2` to `r`! -/
theorem splice_a_into_target {B : Board V} {y w z a t : V}
    (r0 : B r = 0) (y0 : B y = 0) (w0 : B w = 0) (z0 : B z = 0)
    (yr : y ≠ r) (wr : G.adj w r) (yw : G.adj y w) (wy : w ≠ y)
    (zr : z ≠ r) (zy : z ≠ y) (zw : z ≠ w) (wzr : Way G (Od B) r z)
    (allOdd : ∀ v, v ≠ r → v ≠ y → v ≠ w → v ≠ z → Od B v)
    (f5 : pairSum G B = 5) (near_y : ∀ x, 2 ≤ B x → G.adj x y)
    (ba1 : B a = 1) (no_a_r : ¬ Way G (Od B) r a)
    (no_pile_r : ∀ x, 2 ≤ B x → ¬ Way G (Od B) r x)
    (ht : t = w ∨ t = z)
    {Sink : V → Prop}
    (hSink_def : ∀ v, Sink v ↔ v = r ∨ v = w ∨ v = z ∨ (Od B v ∧ Way G (Od B) r v))
    {m : Arcs V} (M : CleanMenger G (fun v => B v / 2) (Od B) Sink 2 m)
    (hit_t : into G m t = 2) (way_a : Way G (Od B) t a) :
    Delivers G (addBoard B (single a 1)) r 2 := by
  classical
  let D := addBoard B (single a 1)
  have wr_ne : w ≠ r := adj_ne wr
  have ar : a ≠ r := fun e => by rw [e,r0] at ba1; omega
  have ay : a ≠ y := fun e => by rw [e,y0] at ba1; omega
  have aw : a ≠ w := fun e => by rw [e,w0] at ba1; omega
  have az : a ≠ z := fun e => by rw [e,z0] at ba1; omega
  have tr : t ≠ r := ht.elim (fun e => e ▸ wr_ne) (fun e => e ▸ zr)
  have ty : t ≠ y := ht.elim (fun e => e ▸ wy) (fun e => e ▸ zy)
  have bt0 : B t = 0 := ht.elim (fun e => e ▸ w0) (fun e => e ▸ z0)
  have hSink_t : Sink t := (hSink_def t).2 (ht.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr (Or.inl e))))
  have hSink_no_a : ¬ Sink a := by
    rw [hSink_def]; rintro (h | h | h | ⟨_,h⟩)
    · exact ar h
    · exact aw h
    · exact az h
    · exact no_a_r h
  have hSink_no_y : ¬ Sink y := by
    rw [hSink_def]; rintro (h | h | h | ⟨h,_⟩)
    · exact yr h
    · exact wy h.symm
    · exact zy h.symm
    · unfold Od at h; omega
  have at_ne : a ≠ t := ht.elim (fun e => e ▸ aw) (fun e => e ▸ az)
  -- Helper: finish once we have `m'` with `into m' t = 2`, `out m' v ≤ B v / 2 + in m' v` for `v ≠ a, ¬ Sink v`,
  -- `in m' v ≤ 1` for `v ≠ a, ¬ Sink v`, `m' = 0` on `Sink`, `m' y = 0`, `out m' a ≤ 1`, `in m' a = 0`,
  -- and `total_{v ≠ a, ¬ Sink v} (out m' v - in m' v) ≤ 1`!
  have finish : ∀ m' : Arcs V,
      (∀ u v, 0 < m' u v → G.adj u v) →
      (∀ u, Sink u → ∀ v, m' u v = 0) →
      (∀ u, Sink u → u ≠ w → u ≠ z → into G m' u = 0) →
      into G m' t = 2 →
      outOf G m' y = 0 ∧ into G m' y = 0 →
      outOf G m' a ≤ 1 ∧ into G m' a = 0 →
      (∀ v, ¬ Sink v → v ≠ a → outOf G m' v ≤ B v / 2 + into G m' v ∧ into G m' v ≤ 1) →
      total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G m' v - into G m' v else 0) ≤ 1 →
      Delivers G D r 2 := by
    intro m' hadj' hstop' hz_oth hit2' hy0' ha' hbal' hused1
    have no_pile_sink : ∀ v, Sink v → B v / 2 = 0 := by
      intro v hv
      apply Nat.eq_zero_of_not_pos; intro hp
      have pv : 2 ≤ B v := by omega
      rw [hSink_def] at hv
      rcases hv with rfl | rfl | rfl | ⟨_,h⟩
      · omega
      · omega
      · omega
      · exact no_pile_r v pv h
    have hsum_avail : 4 ≤ total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then B v / 2 - (outOf G m' v - into G m' v) else 0) := by
      have htot : total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then B v / 2 else 0) = 5 := by
        rw [← f5]; unfold pairSum
        refine total_congr fun v _ => ?_
        by_cases h : ¬ Sink v ∧ v ≠ a
        · simp [h]
        · rw [if_neg h]
          by_cases va : v = a
          · subst va; omega
          · have sv : Sink v := Classical.byContradiction fun ns => h ⟨ns,va⟩
            exact (no_pile_sink v sv).symm
      have hadd : total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then B v / 2 - (outOf G m' v - into G m' v) else 0) +
          total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G m' v - into G m' v else 0) = 5 := by
        rw [← total_add,← htot]
        refine total_congr fun v _ => ?_
        by_cases h : ¬ Sink v ∧ v ≠ a
        · have := (hbal' v h.1 h.2).1; simp [h]; omega
        · simp [h]
      omega
    obtain ⟨rem,hrem,hrem_sum⟩ := pick_sub _ 4 hsum_avail
    have star_adj' : ∀ u v, 0 < starArcs G y rem u v → G.adj u v := by
      intro u v pos; unfold starArcs at pos
      by_cases vy : v = y
      · subst vy; rw [if_pos rfl] at pos
        have hr := hrem u
        by_cases h : ¬ Sink u ∧ u ≠ a
        · rw [if_pos h] at hr; exact near_y u (by omega)
        · rw [if_neg h] at hr; omega
      · rw [if_neg vy] at pos; omega
    have rem_sink : ∀ v, Sink v → rem v = 0 := fun v sv => by have := hrem v; simp [sv] at this; exact this
    have rem_a : rem a = 0 := by have := hrem a; simp at this; exact this
    have rem_y : rem y = 0 := by have := hrem y; simp [hSink_no_y,ay.symm,y0] at this; exact this
    have hD : ∀ v, D v = B v + if v = a then 1 else 0 := fun v => by simp [D,addBoard,single]
    rcases ht with htw | htz
    · -- t = w: add 4 pairs via y → w → r
      subst t
      let f := addArcs (addArcs (addArcs m' (starArcs G y rem)) (arc y w 2)) (arc w r 2)
      refine delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩
      · intro u v pos; unfold f addArcs at pos
        by_cases h1 : 0 < m' u v; · exact hadj' u v h1
        by_cases h2 : 0 < starArcs G y rem u v; · exact star_adj' u v h2
        by_cases h3 : 0 < arc y w 2 u v; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
        · obtain ⟨e1,e2⟩ := arc_pos (show 0 < arc w r 2 u v by omega); rw [e1,e2]; exact wr
      · intro b; unfold f addArcs arc
        have sr : starArcs G y rem r b = 0 := by unfold starArcs; simp [rem_sink r ((hSink_def r).2 (Or.inl rfl))]
        rw [hstop' r ((hSink_def r).2 (Or.inl rfl)) b,sr,if_neg (fun h => yr h.1.symm),if_neg (fun h => wr_ne h.1.symm)]
      · simp [f,into_addArcs,into_starArcs,into_arc]; omega
      · intro v vr
        simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc,hD]
        by_cases vy : v = y
        · subst v; simp [vr,wy.symm,ay.symm,rem_y,hy0'.1,hy0'.2,hrem_sum]
        by_cases vw : v = w
        · subst v; have ow : outOf G m' w = 0 := no_out (hstop' w ((hSink_def w).2 (Or.inr (Or.inl rfl))))
          simp [vr,wy,aw.symm,rem_sink w ((hSink_def w).2 (Or.inr (Or.inl rfl))),ow]; omega
        by_cases vz : v = z
        · subst v; have oz : outOf G m' z = 0 := no_out (hstop' z ((hSink_def z).2 (Or.inr (Or.inr (Or.inl rfl)))))
          simp [vr,vy,vw,az.symm,rem_sink z ((hSink_def z).2 (Or.inr (Or.inr (Or.inl rfl)))),oz]
        by_cases va : v = a
        · subst v; simp [vr,vy,vw,rem_a,ba1]; omega
        · simp only [if_neg vr,if_neg vy,if_neg vw,if_neg va,Nat.add_zero]
          by_cases sv : Sink v
          · have ov : outOf G m' v = 0 := no_out (hstop' v sv)
            rw [ov,rem_sink v sv]; omega
          · have ov := allOdd v vr vy vw vz; unfold Od at ov
            have hr := hrem v; rw [if_pos ⟨sv,va⟩] at hr
            obtain ⟨b1,b2⟩ := hbal' v sv va; omega
    · -- t = z: add 4 pairs via y → w → r + z → r lane
      subst t
      obtain ⟨lz,Lz⟩ := wzr.keep.lane zr
      have lz_disj : ∀ v, v ≠ z → 0 < outOf G lz v → Sink v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ v ≠ a ∧ Od B v := by
        intro v vz pos
        rcases Lz.on v pos with rfl | ⟨ov,wvr⟩
        · exact absurd rfl vz
        · have vr' : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
          have vy' : v ≠ y := fun e => by unfold Od at ov; rw [e,y0] at ov; omega
          have vw' : v ≠ w := fun e => by unfold Od at ov; rw [e,w0] at ov; omega
          have va' : v ≠ a := fun e => no_a_r (e ▸ wvr)
          exact ⟨(hSink_def v).2 (Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩))),vr',vy',vw',va',ov⟩
      have lz_r_out : outOf G lz r = 0 := Lz.stop
      have lz_r_in : into G lz r = 1 := by have := Lz.bal r; rw [lz_r_out,if_pos rfl,if_neg zr.symm] at this; omega
      let f := addArcs (addArcs (addArcs (addArcs m' (starArcs G y rem)) (arc y w 2)) (arc w r 1)) lz
      refine delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩
      · intro u v pos; unfold f addArcs at pos
        by_cases h1 : 0 < m' u v; · exact hadj' u v h1
        by_cases h2 : 0 < starArcs G y rem u v; · exact star_adj' u v h2
        by_cases h3 : 0 < arc y w 2 u v; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
        by_cases h4 : 0 < arc w r 1 u v; · obtain ⟨e1,e2⟩ := arc_pos h4; rw [e1,e2]; exact wr
        · exact Lz.adj u v (by omega)
      · intro b; unfold f addArcs arc
        have sr : starArcs G y rem r b = 0 := by unfold starArcs; simp [rem_sink r ((hSink_def r).2 (Or.inl rfl))]
        have lr : lz r b = 0 := by have := le_out (G := G) lz r b; rw [lz_r_out] at this; omega
        rw [hstop' r ((hSink_def r).2 (Or.inl rfl)) b,sr,if_neg (fun h => yr h.1.symm),if_neg (fun h => wr_ne h.1.symm),lr]
      · simp [f,into_addArcs,into_starArcs,into_arc,lz_r_in]; omega
      · intro v vr
        simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc,hD]
        by_cases vy : v = y
        · subst v
          have ol0 : outOf G lz y = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj y zy.symm p).2.2.1 rfl
          simp [vr,wy.symm,ay.symm,rem_y,hy0'.1,hy0'.2,hrem_sum,ol0]; omega
        by_cases vw : v = w
        · subst v; have ow : outOf G m' w = 0 := no_out (hstop' w ((hSink_def w).2 (Or.inr (Or.inl rfl))))
          have ol0 : outOf G lz w = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj w zw.symm p).2.2.2.1 rfl
          simp [vr,wy,aw.symm,rem_sink w ((hSink_def w).2 (Or.inr (Or.inl rfl))),ow,ol0]; omega
        by_cases vz : v = z
        · subst v; have oz : outOf G m' z = 0 := no_out (hstop' z ((hSink_def z).2 (Or.inr (Or.inr (Or.inl rfl)))))
          have olz : outOf G lz z = 1 := by have := Lz.bal z; rw [Lz.start,if_pos rfl,if_neg zr] at this; omega
          simp [vr,vy,vw,az.symm,rem_sink z ((hSink_def z).2 (Or.inr (Or.inr (Or.inl rfl)))),oz,olz]; omega
        by_cases va : v = a
        · subst v
          have ol0 : outOf G lz a = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj a az p).2.2.2.2.1 rfl
          simp [vr,vy,vw,rem_a,ba1,ol0]; omega
        · simp only [if_neg vr,if_neg vy,if_neg vw,if_neg va,Nat.add_zero]
          by_cases ol : 0 < outOf G lz v
          · obtain ⟨sv,_,_,_,_,ov⟩ := lz_disj v vz ol
            have o0 : outOf G m' v = 0 := no_out (hstop' v sv)
            have lb := Lz.bal v; rw [if_neg vr,if_neg vz] at lb
            have l1 := Lz.one v; unfold Od at ov
            rw [o0,rem_sink v sv]; omega
          · have l0 : outOf G lz v = 0 := by omega
            by_cases sv : Sink v
            · have ov : outOf G m' v = 0 := no_out (hstop' v sv)
              rw [ov,rem_sink v sv,l0]; omega
            · have ov := allOdd v vr vy vw vz; unfold Od at ov
              have hr := hrem v; rw [if_pos ⟨sv,va⟩] at hr
              obtain ⟨b1,b2⟩ := hbal' v sv va; omega
  -- Helper: `m` has `y` untouched and `Sink \ {w, z}` untouched
  have hm_y : outOf G m y = 0 ∧ into G m y = 0 := by
    have iy := M.nopass y hSink_no_y (by unfold Od; omega)
    have by' := M.bal y hSink_no_y
    exact ⟨by omega,iy⟩
  have hm_other : ∀ v, Sink v → v ≠ w → v ≠ z → into G m v = 0 := by
    intro v hv vw vz
    apply Nat.eq_zero_of_not_pos; intro pos
    obtain ⟨x,supx,nsx,hx,_⟩ := M.reaches_source pos
    have px : 2 ≤ B x := by omega
    rcases hx with rfl | p
    · exact nsx hv
    · have wxv : Way G (Od B) v x := (M.path_to_way p).mono fun _ h => h.2
      rw [hSink_def] at hv
      rcases hv with rfl | h | h | ⟨ov,wvr⟩
      · exact no_pile_r x px wxv
      · exact absurd h vw
      · exact absurd h vz
      · exact no_pile_r x px ((wxv.append ov wvr).mono fun _ h => h.elim id id)
  have hused_m : total G.verts (fun v => if ¬ Sink v then outOf G m v - into G m v else 0) = 2 := M.used_sum
  -- Now split on whether `0 < outOf G m a`!
  let Pos : V → Prop := fun v => 0 < outOf G m v
  by_cases pa : Pos a
  · -- `a` is already on a path of `m`! Decrement prefix `x → a` from `m`.
    have ba_m := M.bal a hSink_no_a
    have hia : 0 < into G m a := by omega
    obtain ⟨x,px,zx⟩ := source_of_into M.src hia
    obtain ⟨l,L,hle⟩ := lane_of_path M.src M.adj px
    have ox : 0 < outOf G m x := px.out_pos (G := G)
    have nsx : ¬ Sink x := fun h => by rw [no_out (M.stop x h)] at ox; omega
    have xa : x ≠ a := fun e => PathTo.irrefl M.src (e ▸ px)
    let m' := minus m l
    have hin : ∀ v, into G m' v + into G l v = into G m v := into_minus hle
    have hout : ∀ v, outOf G m' v + outOf G l v = outOf G m v := out_minus hle
    have hsink_l : ∀ v, Sink v → outOf G l v = 0 ∧ into G l v = 0 := by
      intro v hv
      have o0 : outOf G l v = 0 := no_out fun u => by have := hle v u; have := M.stop v hv u; omega
      have vx : v ≠ x := fun e => nsx (e ▸ hv)
      have va : v ≠ a := fun e => hSink_no_a (e ▸ hv)
      have lb := L.bal v; rw [o0,if_neg va,if_neg vx] at lb; exact ⟨o0,by omega⟩
    have h_ia : into G m' a = 0 := by
      have hi := hin a; have lb := L.bal a; rw [L.stop,if_pos rfl,if_neg xa.symm] at lb
      have p1 := M.pass a hSink_no_a (by unfold Od; omega); omega
    have h_oa : outOf G m' a ≤ 1 := by
      have ho := hout a; have p1 := M.pass a hSink_no_a (by unfold Od; omega); omega
    refine finish m' (fun u v p => M.adj u v (by unfold m' minus at p; omega))
      (fun u hu v => by have := M.stop u hu v; unfold m' minus; omega)
      (fun u hu uw uz => by have := hm_other u hu uw uz; have := hin u; omega)
      (by have := hin t; have := (hsink_l t hSink_t).2; omega)
      ⟨by have := hout y; omega,by have := hin y; omega⟩
      ⟨h_oa,h_ia⟩
      (fun v hv va => by
        have hi := hin v; have ho := hout v; have lb := L.bal v; rw [if_neg va] at lb
        have b1 := M.bal v hv
        refine ⟨by omega,?_⟩
        by_cases ov : Od B v
        · have := M.pass v hv ov; omega
        · have := M.nopass v hv ov; omega) ?_
    -- Used sum dropped by 1 at `x`!
    have drop1 : total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G m' v - into G m' v else 0) + 1 =
        total G.verts (fun v => if ¬ Sink v then outOf G m v - into G m v else 0) := by
      have one := total_ite_eq G.nodup (G.complete x) 1
      rw [← one,← total_add]
      refine total_congr fun v _ => ?_
      by_cases sv : Sink v
      · have vx : v ≠ x := fun e => nsx (e ▸ sv)
        simp [sv,vx]
      · by_cases va : v = a
        · subst v; have p1 := M.pass a hSink_no_a (by unfold Od; omega)
          simp [sv,xa.symm]; omega
        · have hi := hin v; have ho := hout v; have lb := L.bal v; rw [if_neg va] at lb
          by_cases vx : v = x
          · subst vx; rw [if_pos rfl] at lb; rw [L.start] at lb
            have ox' := px.out_pos (G := G)
            simp [sv,va,zx]; omega
          · rw [if_neg vx] at lb
            simp [sv,va,vx]; omega
    omega
  · -- `¬ Pos a`, so `outOf m a = 0` and `into m a = 0`!
    have hoa0 : outOf G m a = 0 := by omega
    have hia0 : into G m a = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hi; exact pa (M.live a hSink_no_a hi)
    -- Every inner vertex of `way_a` is off `Sink` (else `a` reaches `r` along `Od B`)!
    have way_ns : Way G (fun u => Od B u ∧ ¬ Sink u) t a := by
      refine way_a.rev.keep.rev.mono fun u hu => ⟨hu.1,?_⟩
      rw [hSink_def]; rintro (rfl | rfl | rfl | ⟨_,wur⟩)
      · unfold Od at hu; omega
      · unfold Od at hu; omega
      · unfold Od at hu; omega
      · exact no_a_r ((hu.2.rev.append hu.1 wur).mono fun _ h => h.elim id id)
    rcases way_ns.meet (P := Pos) with q | ⟨v0,hv0_pos,q⟩
    · -- Branch 1: `q` avoids `Pos` all the way to `t`!
      obtain ⟨la,La⟩ := q.lane at_ne
      obtain ⟨m1,M1,hsink1,hle1⟩ := M.dec_at hSink_t (by omega)
      have m1_off_la : ∀ v, v ≠ t → 0 < outOf G la v → outOf G m1 v = 0 ∧ into G m1 v = 0 := by
        intro v vt pos
        have hv := La.on v pos
        have npos : ¬ Pos v := by
          rcases hv with rfl | ⟨⟨_,_⟩,np⟩
          · exact pa
          · exact np
        have o0 : outOf G m v = 0 := by omega
        have o1 : outOf G m1 v = 0 := by
          have : outOf G m1 v ≤ outOf G m v := total_le_total fun w _ => hle1 v w
          omega
        have i1 : into G m1 v = 0 := by
          apply Nat.eq_zero_of_not_pos; intro hi
          have nsv : ¬ Sink v := by
            rcases hv with rfl | ⟨⟨_,ns⟩,_⟩
            · exact hSink_no_a
            · exact ns
          have := M1.live v nsv hi; omega
        exact ⟨o1,i1⟩
      have la_sink_out : ∀ u, Sink u → ∀ v, la u v = 0 := by
        intro u hu v
        apply Nat.eq_zero_of_not_pos; intro pos
        have op : 0 < outOf G la u := Nat.lt_of_lt_of_le pos (le_out (G := G) la u v)
        rcases La.on u op with rfl | ⟨⟨_,ns⟩,_⟩
        · exact hSink_no_a hu
        · exact ns hu
      have la_sink_in : ∀ u, Sink u → into G la u = if u = t then 1 else 0 := by
        intro u hu
        have o0 : outOf G la u = 0 := no_out (la_sink_out u hu)
        have ua : u ≠ a := fun e => hSink_no_a (e ▸ hu)
        have lb := La.bal u; rw [o0,if_neg ua] at lb; omega
      have la_y : outOf G la y = 0 ∧ into G la y = 0 := by
        have oy : outOf G la y = 0 := by
          apply Nat.eq_zero_of_not_pos; intro pos
          rcases La.on y pos with e | ⟨⟨oy,_⟩,_⟩
          · exact ay.symm e
          · unfold Od at oy; omega
        have lb := La.bal y; rw [oy,if_neg ty.symm,if_neg ay.symm] at lb; exact ⟨oy,by omega⟩
      have m1_y : outOf G m1 y = 0 ∧ into G m1 y = 0 := by
        have o1 : outOf G m1 y ≤ outOf G m y := total_le_total fun w _ => hle1 y w
        have i1 : into G m1 y ≤ into G m y := total_le_total fun w _ => hle1 w y
        omega
      refine finish (addArcs m1 la)
        (fun u v p => by unfold addArcs at p; exact if h : 0 < m1 u v then M1.adj u v h else La.adj u v (by omega))
        (fun u hu v => by unfold addArcs; rw [M1.stop u hu v,la_sink_out u hu v])
        (fun u hu uw uz => by
          rw [into_addArcs,la_sink_in u hu]
          have ut : u ≠ t := ht.elim (fun e => e ▸ uw) (fun e => e ▸ uz)
          rw [if_neg ut]
          have := hsink1 u hu; rw [if_neg ut] at this
          have := hm_other u hu uw uz; omega)
        (by rw [into_addArcs,la_sink_in t hSink_t,if_pos rfl]
            have := hsink1 t hSink_t; rw [if_pos rfl] at this; omega)
        ⟨by rw [outOf_addArcs,m1_y.1,la_y.1],by rw [into_addArcs,m1_y.2,la_y.2]⟩
        ⟨by rw [outOf_addArcs]; have := La.one a
            have o1 : outOf G m1 a ≤ outOf G m a := total_le_total fun w _ => hle1 a w; omega,
         by rw [into_addArcs,La.start]
            have i1 : into G m1 a ≤ into G m a := total_le_total fun w _ => hle1 w a; omega⟩
        (fun v hv va => by
          rw [outOf_addArcs,into_addArcs]
          have vt : v ≠ t := fun e => hv (e ▸ hSink_t)
          have lb := La.bal v; rw [if_neg vt,if_neg va] at lb
          by_cases ol : 0 < outOf G la v
          · obtain ⟨o1,i1⟩ := m1_off_la v vt ol
            have l1 := La.one v; omega
          · have l0 : outOf G la v = 0 := by omega
            have li0 : into G la v = 0 := by omega
            have b1 := M1.bal v hv
            refine ⟨by omega,?_⟩
            by_cases ov : Od B v
            · have := M1.pass v hv ov; omega
            · have := M1.nopass v hv ov; omega) ?_
      have hused1 := M1.used_sum
      have le_u : total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G (addArcs m1 la) v - into G (addArcs m1 la) v else 0) ≤
          total G.verts (fun v => if ¬ Sink v then outOf G m1 v - into G m1 v else 0) := by
        refine total_le_total fun v _ => ?_
        by_cases h : ¬ Sink v ∧ v ≠ a
        · rw [if_pos h,if_pos h.1,outOf_addArcs,into_addArcs]
          have vt : v ≠ t := fun e => h.1 (e.symm ▸ hSink_t)
          have lb := La.bal v; rw [if_neg vt,if_neg h.2] at lb; omega
        · rw [if_neg h]; omega
      omega
    · -- Branch 2: `q` hits `v0` with `0 < outOf G m v0`!
      have nsv0 : ¬ Sink v0 := fun hs => by have := no_out (G := G) (M.stop v0 hs); unfold Pos at hv0_pos; omega
      have av0 : a ≠ v0 := fun e => pa (e ▸ hv0_pos)
      have v0t : v0 ≠ t := fun e => nsv0 (e ▸ hSink_t)
      have v0y : v0 ≠ y := fun e => by rw [e] at hv0_pos; unfold Pos at hv0_pos; omega
      obtain ⟨la,La⟩ := q.lane av0
      have m_off_la : ∀ v, v ≠ v0 → 0 < outOf G la v → outOf G m v = 0 ∧ into G m v = 0 := by
        intro v vv0 pos
        rcases La.on v pos with rfl | ⟨⟨_,ns⟩,np⟩
        · exact ⟨hoa0,hia0⟩
        · have o0 : outOf G m v = 0 := by omega
          have i0 : into G m v = 0 := by
            apply Nat.eq_zero_of_not_pos; intro hi; exact np (M.live v ns hi)
          exact ⟨o0,i0⟩
      have la_sink : ∀ u, Sink u → (∀ v, la u v = 0) ∧ into G la u = 0 := by
        intro u hu
        have out0 : ∀ v, la u v = 0 := by
          intro v; apply Nat.eq_zero_of_not_pos; intro pos
          have op : 0 < outOf G la u := Nat.lt_of_lt_of_le pos (le_out (G := G) la u v)
          rcases La.on u op with rfl | ⟨⟨_,ns⟩,_⟩
          · exact hSink_no_a hu
          · exact ns hu
        have o0 : outOf G la u = 0 := no_out out0
        have uv0 : u ≠ v0 := fun e => nsv0 (e ▸ hu)
        have ua : u ≠ a := fun e => hSink_no_a (e ▸ hu)
        have lb := La.bal u; rw [o0,if_neg uv0,if_neg ua] at lb
        exact ⟨out0,by omega⟩
      have la_y : outOf G la y = 0 ∧ into G la y = 0 := by
        have oy : outOf G la y = 0 := by
          apply Nat.eq_zero_of_not_pos; intro pos
          rcases La.on y pos with e | ⟨⟨oy,_⟩,_⟩
          · exact ay.symm e
          · unfold Od at oy; omega
        have lb := La.bal y; rw [oy,if_neg v0y.symm,if_neg ay.symm] at lb; exact ⟨oy,by omega⟩
      have la_v0 : outOf G la v0 = 0 ∧ into G la v0 = 1 := by
        have lb := La.bal v0; rw [La.stop,if_pos rfl,if_neg av0.symm] at lb; exact ⟨La.stop,by omega⟩
      by_cases z0 : into G m v0 = 0
      · -- Subcase 2a: `v0` is a source of `m`! Add `la` directly to `m`.
        refine finish (addArcs m la)
          (fun u v p => by unfold addArcs at p; exact if h : 0 < m u v then M.adj u v h else La.adj u v (by omega))
          (fun u hu v => by unfold addArcs; rw [M.stop u hu v,(la_sink u hu).1 v])
          (fun u hu uw uz => by rw [into_addArcs,(la_sink u hu).2,hm_other u hu uw uz])
          (by rw [into_addArcs,(la_sink t hSink_t).2,hit_t])
          ⟨by rw [outOf_addArcs,hm_y.1,la_y.1],by rw [into_addArcs,hm_y.2,la_y.2]⟩
          ⟨by rw [outOf_addArcs,hoa0]; have := La.one a; omega,by rw [into_addArcs,hia0,La.start]⟩
          (fun v hv va => by
            rw [outOf_addArcs,into_addArcs]
            by_cases vv0 : v = v0
            · subst v; rw [la_v0.1,la_v0.2,z0]; have := M.bal v0 nsv0; omega
            · have lb := La.bal v; rw [if_neg vv0,if_neg va] at lb
              by_cases ol : 0 < outOf G la v
              · obtain ⟨o0,i0⟩ := m_off_la v vv0 ol; have l1 := La.one v; omega
              · have l0 : outOf G la v = 0 := by omega
                have li0 : into G la v = 0 := by omega
                have b1 := M.bal v hv
                refine ⟨by omega,?_⟩
                by_cases ov : Od B v
                · have := M.pass v hv ov; omega
                · have := M.nopass v hv ov; omega) ?_
        have drop1 : total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G (addArcs m la) v - into G (addArcs m la) v else 0) + 1 =
            total G.verts (fun v => if ¬ Sink v then outOf G m v - into G m v else 0) := by
          have one := total_ite_eq G.nodup (G.complete v0) 1
          rw [← one,← total_add]
          refine total_congr fun v _ => ?_
          by_cases sv : Sink v
          · have vv0 : v ≠ v0 := fun e => nsv0 (e ▸ sv)
            simp [sv,vv0]
          · by_cases va : v = a
            · subst v; simp [sv,av0,hoa0,hia0]
            · rw [if_pos ⟨sv,va⟩,if_pos sv,outOf_addArcs,into_addArcs]
              by_cases vv0 : v = v0
              · subst vv0; rw [if_pos rfl,la_v0.1,la_v0.2,z0]; unfold Pos at hv0_pos; omega
              · rw [if_neg vv0]
                have lb := La.bal v; rw [if_neg vv0,if_neg va] at lb; omega
        omega
      · -- Subcase 2b: `0 < into G m v0`! Subtract a path `x → v0` from `m`, and add `la`!
        obtain ⟨x,px,zx⟩ := source_of_into M.src (by omega : 0 < into G m v0)
        obtain ⟨l,L,hle⟩ := lane_of_path M.src M.adj px
        have ox : 0 < outOf G m x := px.out_pos (G := G)
        have nsx : ¬ Sink x := fun h => by rw [no_out (M.stop x h)] at ox; omega
        have xv0 : x ≠ v0 := fun e => PathTo.irrefl M.src (e ▸ px)
        have xa : x ≠ a := fun e => pa (e ▸ ox)
        let m1 := minus m l
        have hin : ∀ v, into G m1 v + into G l v = into G m v := into_minus hle
        have hout : ∀ v, outOf G m1 v + outOf G l v = outOf G m v := out_minus hle
        have hsink_l : ∀ v, Sink v → outOf G l v = 0 ∧ into G l v = 0 := by
          intro v hv
          have o0 : outOf G l v = 0 := no_out fun u => by have := hle v u; have := M.stop v hv u; omega
          have vx : v ≠ x := fun e => nsx (e ▸ hv)
          have vv0 : v ≠ v0 := fun e => nsv0 (e ▸ hv)
          have lb := L.bal v; rw [o0,if_neg vv0,if_neg vx] at lb; exact ⟨o0,by omega⟩
        have l_v0 : outOf G l v0 = 0 ∧ into G l v0 = 1 := by
          have lb := L.bal v0; rw [L.stop,if_pos rfl,if_neg xv0.symm] at lb; exact ⟨L.stop,by omega⟩
        have m1_v0_in : into G m1 v0 = 0 := by
          have hi := hin v0
          have p1 : into G m v0 ≤ 1 := by
            by_cases ov : Od B v0
            · exact M.pass v0 nsv0 ov
            · have := M.nopass v0 nsv0 ov; omega
          omega
        refine finish (addArcs m1 la)
          (fun u v p => by
            unfold addArcs at p
            by_cases h : 0 < m1 u v
            · exact M.adj u v (by unfold m1 minus at h; omega)
            · exact La.adj u v (by omega))
          (fun u hu v => by unfold addArcs m1 minus; rw [M.stop u hu v,(la_sink u hu).1 v]; omega)
          (fun u hu uw uz => by
            rw [into_addArcs,(la_sink u hu).2]
            have := hin u; have := hm_other u hu uw uz; omega)
          (by rw [into_addArcs,(la_sink t hSink_t).2]
              have := hin t; have := (hsink_l t hSink_t).2; omega)
          ⟨by rw [outOf_addArcs,la_y.1]; have := hout y; omega,
           by rw [into_addArcs,la_y.2]; have := hin y; omega⟩
          ⟨by rw [outOf_addArcs]; have := hout a; have := La.one a; omega,
           by rw [into_addArcs,La.start]; have := hin a; omega⟩
          (fun v hv va => by
            rw [outOf_addArcs,into_addArcs]
            by_cases vv0 : v = v0
            · subst v; rw [la_v0.1,la_v0.2,m1_v0_in]
              have ho := hout v0; rw [l_v0.1] at ho
              have hi := hin v0; rw [l_v0.2,m1_v0_in] at hi
              have b1 := M.bal v0 hv; omega
            · have lb := La.bal v; rw [if_neg vv0,if_neg va] at lb
              have lb2 := L.bal v; rw [if_neg vv0] at lb2
              have ho := hout v; have hi := hin v
              by_cases ol : 0 < outOf G la v
              · obtain ⟨o0,i0⟩ := m_off_la v vv0 ol; have l1 := La.one v; omega
              · have l0 : outOf G la v = 0 := by omega
                have li0 : into G la v = 0 := by omega
                have b1 := M.bal v hv
                refine ⟨by omega,?_⟩
                by_cases ov : Od B v
                · have := M.pass v hv ov; omega
                · have := M.nopass v hv ov; omega) ?_
        have drop1 : total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G (addArcs m1 la) v - into G (addArcs m1 la) v else 0) + 1 =
            total G.verts (fun v => if ¬ Sink v then outOf G m v - into G m v else 0) := by
          have one := total_ite_eq G.nodup (G.complete x) 1
          rw [← one,← total_add]
          refine total_congr fun v _ => ?_
          by_cases sv : Sink v
          · have vx : v ≠ x := fun e => nsx (e ▸ sv)
            simp [sv,vx]
          · by_cases va : v = a
            · subst v; simp [sv,xa.symm,hoa0,hia0]
            · rw [if_pos ⟨sv,va⟩,if_pos sv,outOf_addArcs,into_addArcs]
              have ho := hout v; have hi := hin v
              by_cases vv0 : v = v0
              · subst v; rw [l_v0.1] at ho; rw [l_v0.2] at hi
                rw [if_neg xv0.symm,la_v0.1,la_v0.2,m1_v0_in]; omega
              · have lb := La.bal v; rw [if_neg vv0,if_neg va] at lb
                have lb2 := L.bal v; rw [if_neg vv0] at lb2
                by_cases vx : v = x
                · subst v; simp [L.start] at lb2 ⊢; omega
                · rw [if_neg vx] at lb2 ⊢; omega
        omega

/-! ## Part 2: Complete proof of `Core6` — Shape 1 -/

/-- Step 1: In Shape 1 (`p = n, f = 5, j = 1, evenCount B = 4`), the receiver-pair site `a` is `B`-odd. -/
theorem shape1_B_a_odd (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (pn : piRooted G c r 1 = G.order) (f5 : pairSum G B = 5)
    (j1 : pairSum G A = 1) (ev4 : evenCount G B = 4)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {a : V} (ha : 2 ≤ A a) : B a % 2 = 1 := by
  have noD : ¬ Delivers G (addBoard B (halfFloor A)) r 2 := drop_fails bad
  have hhalf : halfFloor A = single a 1 := by
    have ha1 : 1 ≤ A a / 2 := by omega
    have hle := le_total_of_mem (f := fun v => A v / 2) (G.complete a)
    have ha_eq : A a / 2 = 1 := by unfold pairSum at j1; omega
    funext v
    by_cases va : v = a
    · subst va; simp [halfFloor,single,ha_eq]
    · simp only [halfFloor,single,if_neg va]
      apply Nat.eq_zero_of_not_pos; intro hv
      have h2 : total G.verts (fun u => if u = a then 1 else if u = v then 1 else 0) ≤ pairSum G A := by
        refine total_le_total fun u _ => ?_
        by_cases ua : u = a
        · subst ua; simp [ha_eq]
        · by_cases uv : u = v
          · subst uv; simp [va]; omega
          · simp [ua,uv]
      have hsum : total G.verts (fun u => if u = a then 1 else if u = v then 1 else 0) = 2 := by
        have o1 := total_ite_eq G.nodup (G.complete a) 1
        have o2 := total_ite_eq G.nodup (G.complete v) 1
        have eq : total G.verts (fun u => if u = a then 1 else if u = v then 1 else 0) =
            total G.verts (fun u => (if u = a then 1 else 0) + (if u = v then 1 else 0)) :=
          total_congr fun u _ => by by_cases ua : u = a <;> by_cases uv : u = v <;> simp [ua,uv,va,Ne.symm va] at *
        rw [eq,total_add,o1,o2]
      omega
  rw [hhalf] at noD
  apply Classical.byContradiction; intro no
  have bev : B a % 2 = 0 := by omega
  let D := addBoard B (single a 1)
  have hoddD : oddCount G D = oddCount G B + 1 := by
    have a1 := evenCount_add_oddCount G B
    have a2 := evenCount_add_oddCount G D
    have hevD : evenCount G D + 1 = evenCount G B := by
      have o1 := total_ite_eq G.nodup (G.complete a) 1
      rw [← o1]; unfold evenCount; rw [← total_add]
      refine total_congr fun v _ => ?_
      by_cases va : v = a
      · subst v; have hodd : (B a + 1) % 2 = 1 := by omega
        simp [D,addBoard,single,bev,hodd]
      · simp [D,addBoard,single,va]
    omega
  have hpD : pairSum G D = 5 := by
    have mD : mass G D = mass G B + 1 := by simpa [D,mass_single] using mass_add G B (single a 1)
    have e1 := mass_eq_two_pairSum_add_odd G B
    have e2 := mass_eq_two_pairSum_add_odd G D
    omega
  have evB := evenCount_add_oddCount G B
  obtain ⟨E,m,w,fE,oE,ffE⟩ := fill (G := G) D
  have noE := fails_after w noD
  have evE := even_ge_three c d hk w noD (by omega)
  have sE := evenCount_add_oddCount G E
  have := fill_free_pairs c d (s := 2) ffE (by omega) (by omega) noE
  omega

/-- Helper: 4 `B`-pairs adjacent to `y`, with `y - w - r`, deliver 1 pebble to `r` via `{y, w}`
    using `0` odd singles outside the `B`-piles! More generally, any `k` pairs (`2k` pebbles) on
    neighbours of `y` put `k` pebbles on `y`. -/
theorem star_deliver_y {C : Board V} {y : V} (near_y : ∀ x, 2 ≤ C x → G.adj x y) :
    Delivers G C y (pairSum G C) := by
  classical
  -- Use FlowK? Even simpler: direct `haul` along `G.verts`!
  have aux : ∀ l : List V, l.Nodup → ∀ B : Board V, (∀ x, x ∈ l → 2 ≤ B x → G.adj x y) →
      (∀ x, x ∈ l → x ≠ y) →
      ∃ E, Reach G B E ∧ B y + total l (fun x => B x / 2) ≤ E y := by
    intro l
    induction l with
    | nil => intro _ B _ _; exact ⟨B,.refl _,by simp⟩
    | cons x l ih =>
      intro nd B hadj hne
      obtain ⟨nx,nl⟩ := List.nodup_cons.1 nd
      have xy := hne x List.mem_cons_self
      by_cases px : 2 ≤ B x
      · have adj := hadj x List.mem_cons_self px
        let B1 : Board V := fun w => if w = x then B x - 2 * (B x / 2) else if w = y then B y + B x / 2 else B w
        have w1 : Reach G B B1 := haul adj (B x / 2) B (by omega)
        have hB1 : ∀ u, u ∈ l → B1 u = B u := fun u hu => by
          have ux : u ≠ x := fun e => nx (e ▸ hu)
          have uy : u ≠ y := hne u (List.mem_cons_of_mem _ hu)
          simp [B1,ux,uy]
        obtain ⟨E,w2,hE⟩ := ih nl B1 (fun u hu pu => by rw [hB1 u hu] at pu; exact hadj u (List.mem_cons_of_mem _ hu) pu)
          (fun u hu => hne u (List.mem_cons_of_mem _ hu))
        have hBy : B1 y = B y + B x / 2 := by simp [B1,xy.symm]
        have htot : total l (fun u => B1 u / 2) = total l (fun u => B u / 2) :=
          total_congr fun u hu => by rw [hB1 u hu]
        refine ⟨E,reach_trans w1 w2,?_⟩
        simp only [total_cons]; omega
      · obtain ⟨E,w2,hE⟩ := ih nl B (fun u hu => hadj u (List.mem_cons_of_mem _ hu))
          (fun u hu => hne u (List.mem_cons_of_mem _ hu))
        refine ⟨E,w2,?_⟩
        simp only [total_cons]; omega
  -- Note `y` has `C y / 2 = 0` or `C y < 2` if `near_y`: actually `G.irrefl y` forces `C y < 2`!
  have cy1 : C y < 2 := Classical.byContradiction fun h => G.irrefl y (near_y y (by omega))
  let l := G.verts.filter (fun x => decide (x ≠ y))
  have nd : l.Nodup := G.nodup.filter _
  obtain ⟨E,w,hE⟩ := aux l nd C (fun x _ px => near_y x px) (fun x hx => by simp [l] at hx; exact hx.2)
  have htot : total l (fun x => C x / 2) = pairSum G C := by
    unfold pairSum l
    have gen : ∀ xs : List V, total (xs.filter fun x => decide (x ≠ y)) (fun x => C x / 2) =
        total xs (fun x => if x ≠ y then C x / 2 else 0) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        by_cases h : a ≠ y
        · rw [List.filter_cons_of_pos (by simpa using h)]; simp only [total_cons,if_pos h,ih]
        · rw [List.filter_cons_of_neg (by simpa using h)]; simp only [total_cons,if_neg h,ih]; omega
    rw [gen]
    refine total_congr fun x _ => ?_
    by_cases xy : x = y
    · subst xy; simp; omega
    · simp [xy]
  exact ⟨E,w,by omega⟩

/-- Step 2: `y` is at distance 2 (`∃ w, y - w - r`) and `B w = 0`. -/
theorem shape1_mid_y (d : Within G r) {B D : Board V} {y : V}
    (r0 : B r = 0) (f5 : pairSum G B = 5) (ev4 : evenCount G B = 4)
    (st : Star G r B y) (leBD : leBoard B D) (noB : ¬ Delivers G B r 2)
    (dearD : ∀ W, leBoard W D → Solves G W r → 8 ≤ mass G W) :
    ∃ w, G.adj y w ∧ G.adj w r ∧ B w = 0 := by
  classical
  have hyr : ¬ G.adj y r := by
    intro yr
    have h4 : 4 ≤ pairSum G B := by omega
    have del := delivers_of_ge (star_deliver_y (G := G) st.near) h4
    exact noB (move_one (k := 2) yr del)
  -- First show `Mid G r y`
  have hmid : Mid G r y := by
    refine ⟨st.yr,hyr,?_⟩
    apply Classical.byContradiction; intro nomid
    -- Every B-pile x must be at distance 3: x - u - v - r with B u odd and B v even (v ≠ r, v ≠ y)
    have hpath : ∀ x, 2 ≤ B x → ∃ u v, G.adj x u ∧ G.adj u v ∧ G.adj v r ∧
        B u % 2 = 1 ∧ B v % 2 = 0 ∧ v ≠ r ∧ v ≠ y := by
      intro x px
      have xr : x ≠ r := fun e => by rw [e,r0] at px; omega
      have nxr : ¬ G.adj x r := fun a => by
        have w := dearD (single x 2) (fun v => by by_cases e : v = x <;> simp [single,e]; have := leBD x; omega)
          (near_two a (lone x 2))
        rw [mass_single] at w; omega
      have nod2 : ∀ u, G.adj x u → ¬ G.adj u r := fun u xu ur => by
        have uy : u ≠ y := fun e => hyr (e ▸ ur)
        have ou : B u % 2 = 1 := Classical.byContradiction fun e => uy (st.only x u px xu (by omega))
        have ux : u ≠ x := (adj_ne xu).symm
        let W := addBoard (single x 2) (single u 1)
        have wW : Solves G W r := near_two ur (delivers_plus (move_one (k := 1) xu (lone x 2)) (lone u 1))
        have leW : leBoard W D := fun v => by
          have := leBD v; simp only [W,addBoard,single]
          by_cases vx : v = x
          · subst vx; simp [ux.symm]; omega
          · by_cases vu : v = u
            · subst vu; simp [vx]; omega
            · simp [vx,vu]
        have := dearD W leW wW
        rw [mass_add,mass_single,mass_single] at this; omega
      obtain ⟨k,le3,wk⟩ := d x
      cases wk with
      | refl => exact absurd rfl xr
      | step xu wk1 =>
        cases wk1 with
        | refl => exact absurd xu nxr
        | step uv wk2 =>
          cases wk2 with
          | refl => exact absurd uv (nod2 _ xu)
          | step vr wk3 =>
            cases wk3 with
            | step _ _ => omega
            | refl =>
              rename_i u v
              have uy : u ≠ y := fun e => nomid ⟨v,e ▸ uv,vr⟩
              have ou : B u % 2 = 1 := Classical.byContradiction fun e => uy (st.only x u px xu (by omega))
              have vr' : v ≠ r := adj_ne vr
              have vy' : v ≠ y := fun e => hyr (e ▸ vr)
              have ev : B v % 2 = 0 := by
                apply Classical.byContradiction; intro ov
                have ux : u ≠ x := (adj_ne xu).symm
                have vx : v ≠ x := fun e => nxr (e ▸ vr)
                have vu : v ≠ u := (adj_ne uv).symm
                let W := addBoard (addBoard (single x 2) (single u 1)) (single v 1)
                have w1 : Delivers G (addBoard (single x 2) (single u 1)) v 1 :=
                  move_one (k := 1) uv (delivers_of_ge (delivers_plus (move_one (k := 1) xu (lone x 2)) (lone u 1)) (by omega))
                have wW : Solves G W r := near_two vr (delivers_plus w1 (lone v 1))
                have leW : leBoard W D := fun z => by
                  have := leBD z; simp only [W,addBoard,single]
                  by_cases zx : z = x
                  · subst zx; simp [ux.symm,vx.symm]; omega
                  · by_cases zu : z = u
                    · subst zu; simp [zx,vu.symm]; omega
                    · by_cases zv : z = v
                      · subst zv; simp [zx,zu]; omega
                      · simp [zx,zu,zv]
                have := dearD W leW wW
                simp only [W,mass_add,mass_single] at this; omega
              exact ⟨u,v,xu,uv,vr,ou,ev,vr',vy'⟩
    -- Choose (u x, v x) for each B-pile x
    let uf : V → V := fun x => if h : 2 ≤ B x then Classical.choose (hpath x h) else x
    let vf : V → V := fun x => if h : 2 ≤ B x then Classical.choose (Classical.choose_spec (hpath x h)) else x
    have hspec : ∀ x, 2 ≤ B x → G.adj x (uf x) ∧ G.adj (uf x) (vf x) ∧ G.adj (vf x) r ∧
        B (uf x) % 2 = 1 ∧ B (vf x) % 2 = 0 ∧ vf x ≠ r ∧ vf x ≠ y := fun x px => by
      simp only [uf,vf,dif_pos px]; exact Classical.choose_spec (Classical.choose_spec (hpath x px))
    -- Sum of B x / 2 pushed to vf x over {v : B v % 2 = 0 ∧ v ≠ r ∧ v ≠ y} equals 5,
    -- while that set has cardinality ≤ 2! So some v0 receives ≥ 3 pairs!
    have hcard : card G (fun v => B v % 2 = 0 ∧ v ≠ r ∧ v ≠ y) ≤ 2 := by
      have o1 := total_ite_eq G.nodup (G.complete r) 1
      have o2 := total_ite_eq G.nodup (G.complete y) 1
      have hsum : card G (fun v => B v % 2 = 0 ∧ v ≠ r ∧ v ≠ y) + (1 + 1) = evenCount G B := by
        have h12 : (1 : Nat) + 1 = total G.verts (fun v => if v = r then 1 else 0) +
            total G.verts (fun v => if v = y then 1 else 0) := by rw [o1,o2]
        rw [h12]; unfold card evenCount; rw [← Nat.add_assoc,← total_add,← total_add]
        refine total_congr fun v _ => ?_
        by_cases vr : v = r
        · subst v; simp [r0,st.yr.symm]
        · by_cases vy : v = y
          · subst v; simp [st.y0,st.yr]
          · by_cases ev : B v % 2 = 0 <;> simp [vr,vy,ev]
      omega
    have hex_v0 : ∃ v0, (B v0 % 2 = 0 ∧ v0 ≠ r ∧ v0 ≠ y) ∧
        3 ≤ total G.verts (fun x => if 2 ≤ B x ∧ vf x = v0 then B x / 2 else 0) := by
      apply Classical.byContradiction; intro no
      have hpush := push (G := G) G.verts vf (fun x => 2 ≤ B x) (fun x => B x / 2)
      have hlhs : total G.verts (fun x => if 2 ≤ B x then B x / 2 else 0) = 5 := by
        rw [← f5]; unfold pairSum
        refine total_congr fun x _ => by by_cases px : 2 ≤ B x <;> simp [px]; omega
      have hle : total G.verts (fun v => total G.verts (fun x => if 2 ≤ B x ∧ vf x = v then B x / 2 else 0)) ≤
          2 * card G (fun v => B v % 2 = 0 ∧ v ≠ r ∧ v ≠ y) := by
        unfold card; rw [← total_scale_left]
        refine total_le_total fun v _ => ?_
        by_cases hv : B v % 2 = 0 ∧ v ≠ r ∧ v ≠ y
        · rw [if_pos hv]
          have : ¬ 3 ≤ total G.verts (fun x => if 2 ≤ B x ∧ vf x = v then B x / 2 else 0) := fun h => no ⟨v,hv,h⟩
          omega
        · rw [if_neg hv,Nat.mul_zero]
          have z : total G.verts (fun x => if 2 ≤ B x ∧ vf x = v then B x / 2 else 0) = 0 :=
            total_zero_of_all_zero fun x _ => if_neg fun (h : 2 ≤ B x ∧ vf x = v) => hv (h.2 ▸ ⟨(hspec x h.1).2.2.2.2.1,(hspec x h.1).2.2.2.2.2.1,(hspec x h.1).2.2.2.2.2.2⟩)
          omega
      omega
    obtain ⟨v0,⟨ev0,v0r,v0y⟩,hv0⟩ := hex_v0
    -- Case 1: two piles with vf = v0 have distinct uf values → win of mass 6 < 8!
    by_cases two_u : ∃ x1 x2, 2 ≤ B x1 ∧ vf x1 = v0 ∧ 2 ≤ B x2 ∧ vf x2 = v0 ∧ uf x1 ≠ uf x2
    · obtain ⟨x1,x2,px1,vx1,px2,vx2,ne_u⟩ := two_u
      have x12 : x1 ≠ x2 := fun e => ne_u (e ▸ rfl)
      obtain ⟨xu1,uv1,v0r',ou1,_,_,_⟩ := vx1 ▸ hspec x1 px1
      obtain ⟨xu2,uv2,_,ou2,_,_,_⟩ := vx2 ▸ hspec x2 px2
      -- Check all 4 vertices x1, x2, uf x1, uf x2 are pairwise distinct!
      have not_adj_v0 : ∀ x, 2 ≤ B x → ¬ G.adj x v0 := fun x px a => v0y (st.only x v0 px a ev0)
      have x1_u1 : x1 ≠ uf x1 := adj_ne xu1
      have x2_u2 : x2 ≠ uf x2 := adj_ne xu2
      have x1_u2 : x1 ≠ uf x2 := fun e => not_adj_v0 x1 px1 (e ▸ uv2)
      have x2_u1 : x2 ≠ uf x1 := fun e => not_adj_v0 x2 px2 (e ▸ uv1)
      let W := addBoard (addBoard (single x1 2) (single (uf x1) 1)) (addBoard (single x2 2) (single (uf x2) 1))
      have w1 : Delivers G (addBoard (single x1 2) (single (uf x1) 1)) v0 1 :=
        move_one (k := 1) uv1 (delivers_of_ge (delivers_plus (move_one (k := 1) xu1 (lone x1 2)) (lone (uf x1) 1)) (by omega))
      have w2 : Delivers G (addBoard (single x2 2) (single (uf x2) 1)) v0 1 :=
        move_one (k := 1) uv2 (delivers_of_ge (delivers_plus (move_one (k := 1) xu2 (lone x2 2)) (lone (uf x2) 1)) (by omega))
      have wW : Solves G W r := near_two v0r' (delivers_plus w1 w2)
      have leW : leBoard W D := fun z => by
        have := leBD z; simp only [W,addBoard,single]
        by_cases z1 : z = x1
        · subst z1; simp [x12,x1_u1,x1_u2]; omega
        by_cases z2 : z = x2
        · subst z2; simp [z1,x2_u1,x2_u2]; omega
        by_cases z3 : z = uf x1
        · subst z3; simp [z1,z2,ne_u]; omega
        by_cases z4 : z = uf x2
        · subst z4; simp [z1,z2,z3]; omega
        simp [z1,z2,z3,z4]
      have := dearD W leW wW
      simp only [W,mass_add,mass_single] at this; omega
    · -- Case 2: all piles with vf = v0 share ONE u0 → win of mass 7 < 8!
      have hex_x : ∃ x0, 2 ≤ B x0 ∧ vf x0 = v0 := by
        apply Classical.byContradiction; intro no
        have z : total G.verts (fun x => if 2 ≤ B x ∧ vf x = v0 then B x / 2 else 0) = 0 :=
          total_zero_of_all_zero fun x _ => if_neg fun h => no ⟨x,h⟩
        omega
      obtain ⟨x0,px0,vx0⟩ := hex_x
      let u0 := uf x0
      obtain ⟨_,uv0,v0r',ou0,_,_,_⟩ := vx0 ▸ hspec x0 px0
      have same_u : ∀ x, 2 ≤ B x → vf x = v0 → uf x = u0 := fun x px vx =>
        Classical.byContradiction fun ne => two_u ⟨x,x0,px,vx,px0,vx0,ne⟩
      have not_adj_v0 : ∀ x, 2 ≤ B x → ¬ G.adj x v0 := fun x px a => v0y (st.only x v0 px a ev0)
      have u0_not_pile : ¬ 2 ≤ B u0 := fun pu => not_adj_v0 u0 pu uv0
      obtain ⟨rem,hrem,hsum⟩ := pick_sub (G := G) (fun x => if 2 ≤ B x ∧ vf x = v0 then B x / 2 else 0) 3 hv0
      let W : Board V := fun z => if z = u0 then 1 else 2 * rem z
      have hrem_u0 : rem u0 = 0 := by
        have := hrem u0; simp [u0_not_pile] at this; exact this
      have leW : leBoard W D := fun z => by
        have := leBD z; unfold W
        by_cases zu : z = u0
        · subst z; have hou : B u0 % 2 = 1 := ou0; simp; omega
        · simp only [if_neg zu]; have := hrem z; split at this <;> omega
      have mW : mass G W = 7 := by
        unfold mass W
        have o1 := total_ite_eq G.nodup (G.complete u0) 1
        have eq : total G.verts (fun z => if z = u0 then 1 else 2 * rem z) =
            total G.verts (fun z => (if z = u0 then 1 else 0) + 2 * rem z) :=
          total_congr fun z _ => by by_cases zu : z = u0 <;> simp [zu,hrem_u0]
        rw [eq,total_add,o1,total_scale_left,hsum]
      -- W delivers 4 pebbles to u0 (1 already at u0 + 3 from rem), hence 2 to v0, hence 1 to r!
      have del_u0 : Delivers G W u0 4 := by
        let W' : Board V := fun z => 2 * rem z
        have w_split : addBoard (single u0 1) W' = W := by
          funext z; by_cases zu : z = u0 <;> simp [addBoard,single,W',W,zu,hrem_u0]
        have near_u0 : ∀ x, 2 ≤ W' x → G.adj x u0 := by
          intro x px; unfold W' at px
          have hr := hrem x
          by_cases h : 2 ≤ B x ∧ vf x = v0
          · rw [← same_u x h.1 h.2]; exact (hspec x h.1).1
          · rw [if_neg h] at hr; omega
        have pW' : pairSum G W' = 3 := by
          unfold pairSum W'
          have eq : total G.verts (fun z => 2 * rem z / 2) = total G.verts rem :=
            total_congr fun z _ => by omega
          rw [eq,hsum]
        have d3 := star_deliver_y (G := G) (C := W') (y := u0) near_u0
        rw [pW'] at d3
        rw [← w_split]
        exact delivers_plus (lone u0 1) d3
      have wW : Solves G W r := near_two v0r' (move_one (k := 2) uv0 del_u0)
      have := dearD W leW wW; omega
  obtain ⟨w,yw,wr⟩ := hmid.2.2
  refine ⟨w,yw,wr,?_⟩
  apply Classical.byContradiction; intro bw0
  -- 2 pairs of B (4 pebbles) + 1 at w (total 5 < 8) wins!
  obtain ⟨rem,hrem,hsum⟩ := pick_sub (G := G) (fun x => B x / 2) 2 (by unfold pairSum at f5; omega)
  have hw_not_pile : ¬ 2 ≤ B w := fun pw => by
    have := dearD (single w 2) (fun v => by by_cases e : v = w <;> simp [single,e]; have := leBD w; omega)
      (near_two wr (lone w 2))
    rw [mass_single] at this; omega
  have hrem_w : rem w = 0 := by have := hrem w; omega
  let W' : Board V := fun z => 2 * rem z
  let W := addBoard (single w 1) W'
  have leW : leBoard W D := fun z => by
    have := leBD z; have := hrem z; simp only [W,W',addBoard,single]
    by_cases zw : z = w
    · subst zw; simp [hrem_w]; omega
    · simp [zw]; omega
  have mW : mass G W = 5 := by
    rw [mass_add,mass_single]; unfold mass W'; rw [total_scale_left,hsum]
  have d2 : Delivers G W' y 2 := by
    have pW' : pairSum G W' = 2 := by
      unfold pairSum W'
      rw [total_congr (fun z _ => (by omega : 2 * rem z / 2 = rem z)),hsum]
    rw [← pW']
    exact star_deliver_y (G := G) fun x px => st.near x (by unfold W' at px; have := hrem x; omega)
  have wW : Solves G W r := near_two wr (delivers_plus (lone w 1) (move_one (k := 1) yw d2))
  have := dearD W leW wW; omega

/-- Step 3: Neither any `B`-pile nor `a` has an `Od B`-walk to `r`. -/
theorem shape1_no_odd_way_pile {B : Board V} {y w : V}
    (r0 : B r = 0) (y0 : B y = 0) (w0 : B w = 0) (yr : y ≠ r) (wy : w ≠ y)
    (yw : G.adj y w) (wr : G.adj w r) (f5 : pairSum G B = 5)
    (st : Star G r B y) (noB : ¬ Delivers G B r 2)
    {x : V} (px : 2 ≤ B x) : ¬ Way G (Od B) r x := by
  classical
  intro way
  have xr : x ≠ r := fun e => by rw [e,r0] at px; omega
  obtain ⟨l,L⟩ := way.lane xr
  -- 1 pair at x walks along l to r, and 4 remaining B-pairs walk via y → w → r!
  have avail : 4 ≤ total G.verts (fun v => B v / 2 - if v = x then 1 else 0) := by
    have one := total_ite_eq G.nodup (G.complete x) 1
    have eq : total G.verts (fun v => B v / 2 - if v = x then 1 else 0) + 1 = pairSum G B := by
      rw [← one,← total_add]; unfold pairSum
      refine total_congr fun v _ => by by_cases vx : v = x <;> simp [vx]; omega
    omega
  obtain ⟨rem,hrem,hsum⟩ := pick_sub _ 4 avail
  have wr_ne : w ≠ r := adj_ne wr
  have lr_out : outOf G l r = 0 := L.stop
  have lr_in : into G l r = 1 := by have := L.bal r; rw [lr_out,if_pos rfl,if_neg xr.symm] at this; omega
  have l_off : ∀ v, B v = 0 → v ≠ r → outOf G l v = 0 ∧ into G l v = 0 := by
    intro v bv vr
    have o0 : outOf G l v = 0 := by
      apply Nat.eq_zero_of_not_pos; intro p
      rcases L.on v p with rfl | ov
      · omega
      · unfold Od at ov; omega
    have vx : v ≠ x := fun e => by rw [e] at bv; omega
    have lb := L.bal v; rw [o0,if_neg vr,if_neg vx] at lb; exact ⟨o0,by omega⟩
  let f := addArcs (addArcs (addArcs l (starArcs G y rem)) (arc y w 2)) (arc w r 1)
  refine noB (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
  · intro u v pos; unfold f addArcs at pos
    by_cases h1 : 0 < l u v; · exact L.adj u v h1
    by_cases h2 : 0 < starArcs G y rem u v
    · unfold starArcs at h2; split at h2
      · rename_i e; subst e; have := hrem u; exact st.near u (by omega)
      · omega
    by_cases h3 : 0 < arc y w 2 u v; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
    · obtain ⟨e1,e2⟩ := arc_pos (show 0 < arc w r 1 u v by omega); rw [e1,e2]; exact wr
  · intro b; unfold f addArcs arc starArcs
    have lrb : l r b = 0 := by have := le_out (G := G) l r b; rw [lr_out] at this; omega
    have rr : rem r = 0 := by have := hrem r; simp [r0] at this; exact this
    rw [lrb]; simp [rr,yr.symm,wr_ne.symm]
  · simp [f,into_addArcs,into_starArcs,into_arc,lr_in]; omega
  · intro v vr
    simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc]
    by_cases vy : v = y
    · subst v; have ry : rem y = 0 := by have := hrem y; simp [y0] at this; exact this
      obtain ⟨ol,il⟩ := l_off y y0 yr; simp [vr,wy.symm,ry,ol,il,hsum]
    by_cases vw : v = w
    · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [w0] at this; exact this
      obtain ⟨ol,il⟩ := l_off w w0 wr_ne; simp [vr,wy,rw0,ol,il]
    · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
      have lb := L.bal v; rw [if_neg vr] at lb
      have hr := hrem v
      by_cases vx : v = x
      · subst vx; rw [if_pos rfl] at lb hr; rw [L.start] at lb; omega
      · rw [if_neg vx] at lb hr
        by_cases ol : 0 < outOf G l v
        · rcases L.on v ol with rfl | ov
          · exact absurd rfl vx
          · have l1 := L.one v; unfold Od at ov; omega
        · omega

theorem shape1_no_odd_way_a {B : Board V} {y w a : V}
    (r0 : B r = 0) (y0 : B y = 0) (w0 : B w = 0) (yr : y ≠ r) (wy : w ≠ y)
    (yw : G.adj y w) (wr : G.adj w r) (f5 : pairSum G B = 5)
    (st : Star G r B y) (ba : B a % 2 = 1) (noD : ¬ Delivers G (addBoard B (single a 1)) r 2) :
    ¬ Way G (Od B) r a := by
  classical
  intro way
  have noB : ¬ Delivers G B r 2 := fun h => noD (delivers_mono G (fun v => by simp [addBoard]) h)
  by_cases pa : 2 ≤ B a
  · exact shape1_no_odd_way_pile r0 y0 w0 yr wy yw wr f5 st noB pa way
  have ba1 : B a = 1 := by omega
  have ar : a ≠ r := fun e => by rw [e,r0] at ba1; omega
  obtain ⟨l,L⟩ := way.lane ar
  obtain ⟨rem,hrem,hsum⟩ := pick_sub (G := G) (fun v => B v / 2) 4 (by unfold pairSum at f5; omega)
  have wr_ne : w ≠ r := adj_ne wr
  have lr_out : outOf G l r = 0 := L.stop
  have lr_in : into G l r = 1 := by have := L.bal r; rw [lr_out,if_pos rfl,if_neg ar.symm] at this; omega
  have l_off : ∀ v, B v = 0 → v ≠ r → outOf G l v = 0 ∧ into G l v = 0 := by
    intro v bv vr
    have o0 : outOf G l v = 0 := by
      apply Nat.eq_zero_of_not_pos; intro p
      rcases L.on v p with rfl | ov
      · omega
      · unfold Od at ov; omega
    have va : v ≠ a := fun e => by rw [e] at bv; omega
    have lb := L.bal v; rw [o0,if_neg vr,if_neg va] at lb; exact ⟨o0,by omega⟩
  let f := addArcs (addArcs (addArcs l (starArcs G y rem)) (arc y w 2)) (arc w r 1)
  refine noD (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
  · intro u v pos; unfold f addArcs at pos
    by_cases h1 : 0 < l u v; · exact L.adj u v h1
    by_cases h2 : 0 < starArcs G y rem u v
    · unfold starArcs at h2; split at h2
      · rename_i e; subst e; have := hrem u; exact st.near u (by omega)
      · omega
    by_cases h3 : 0 < arc y w 2 u v; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
    · obtain ⟨e1,e2⟩ := arc_pos (show 0 < arc w r 1 u v by omega); rw [e1,e2]; exact wr
  · intro b; unfold f addArcs arc starArcs
    have lrb : l r b = 0 := by have := le_out (G := G) l r b; rw [lr_out] at this; omega
    have rr : rem r = 0 := by have := hrem r; simp [r0] at this; exact this
    rw [lrb]; simp [rr,yr.symm,wr_ne.symm]
  · simp [f,into_addArcs,into_starArcs,into_arc,lr_in]; omega
  · intro v vr
    simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc,addBoard,single]
    by_cases vy : v = y
    · subst v; have ry : rem y = 0 := by have := hrem y; simp [y0] at this; exact this
      obtain ⟨ol,il⟩ := l_off y y0 yr; simp [vr,wy.symm,ry,ol,il,hsum]
    by_cases vw : v = w
    · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [w0] at this; exact this
      obtain ⟨ol,il⟩ := l_off w w0 wr_ne; simp [vr,wy,rw0,ol,il]
    · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
      have lb := L.bal v; rw [if_neg vr] at lb
      have hr := hrem v
      by_cases va : v = a
      · subst va; rw [if_pos rfl] at lb ⊢; rw [L.start] at lb; omega
      · rw [if_neg va] at lb ⊢
        by_cases ol : 0 < outOf G l v
        · rcases L.on v ol with rfl | ov
          · exact absurd rfl va
          · have l1 := L.one v; unfold Od at ov; omega
        · omega

/-- Step 4: `¬ Way G (Od B) r y`. -/
theorem shape1_no_odd_way_y {B : Board V} {y w : V}
    (up : HasRootedUpper G r 1 G.order) (r0 : B r = 0) (y0 : B y = 0) (w0 : B w = 0)
    (yw : G.adj y w) (wr : G.adj w r) (f5 : pairSum G B = 5) (ev4 : evenCount G B = 4)
    (st : Star G r B y) (noB : ¬ Delivers G B r 2) :
    ¬ Way G (Od B) r y := by
  classical
  intro wy_r
  have yr := st.yr
  have wr_ne : w ≠ r := adj_ne wr
  have wy_ne : w ≠ y := (adj_ne yw).symm
  have mB : mass G B = G.order + 6 := by
    have e1 := evenCount_add_oddCount G B
    have e2 := mass_eq_two_pairSum_add_odd G B; omega
  have no_pile_r : ∀ x, 2 ≤ B x → ¬ Way G (Od B) r x := fun x px =>
    shape1_no_odd_way_pile r0 y0 w0 yr wy_ne yw wr f5 st noB px
  -- First, there cannot be 2 vertex-disjoint Od B paths from y to r!
  have ex_cut_y : ∃ q, Od B q ∧ q ≠ r ∧ q ≠ y ∧ q ≠ w ∧ ¬ Way G (fun u => Od B u ∧ u ≠ q) r y := by
    let SinkR : V → Prop := fun v => v = r
    rcases vertex_menger_supply (G := G) (sup := single y 2) (Pass := Od B) (Sink := SinkR) 2
      (fun v hv => by change v = r at hv; subst hv; simp [single,yr.symm]) with fl | ⟨R,hR0,hRadj,hcut⟩
    · -- Flow of value 2 from y to r through Od B → 4 pairs to y deliver 2 to r!
      obtain ⟨m,M⟩ := clean_menger fl
      obtain ⟨rem,hrem,hsum⟩ := pick_sub (G := G) (fun v => B v / 2) 4 (by unfold pairSum at f5; omega)
      have m_in_y : into G m y = 0 := M.nopass y yr (by unfold Od; omega)
      have m_out_y : outOf G m y ≤ 2 := by have := M.bal y yr; simp [single] at this; omega
      have m_in_r : into G m r = 2 := by
        rw [← M.val,← total_ite_eq G.nodup (G.complete r) (into G m r)]
        refine total_congr fun v _ => by by_cases h : v = r <;> simp [SinkR,h]
      let f := addArcs m (starArcs G y rem)
      exfalso; refine noB (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
      · intro u v pos; unfold f addArcs at pos
        by_cases h1 : 0 < m u v; · exact M.adj u v h1
        · unfold starArcs at pos; split at pos
          · rename_i e; subst e; have := hrem u; exact st.near u (by omega)
          · omega
      · intro b; unfold f addArcs starArcs
        have rr : rem r = 0 := by have := hrem r; simp [r0] at this; exact this
        rw [M.stop r rfl b]; simp [rr]
      · simp only [f,into_addArcs,into_starArcs,if_neg yr.symm,m_in_r]; omega
      · intro v vr
        simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs]
        by_cases vy : v = y
        · subst v; have ry : rem y = 0 := by have := hrem y; simp [y0] at this; exact this
          simp [ry,hsum,m_in_y]; omega
        · rw [if_neg vy,Nat.add_zero]
          have hr := hrem v
          have bm := M.bal v vr; simp [single,vy] at bm
          by_cases ov : Od B v
          · have p1 := M.pass v vr ov; unfold Od at ov; omega
          · have p0 := M.nopass v vr ov; omega
    · -- Cut R with `sup(V \ R) + |∂R ∩ Od B| < 2`!
      have hyR : R y := by
        apply Classical.byContradiction; intro ny
        have le : 2 ≤ total G.verts (fun v => if ¬ R v then single y 2 v else 0) := by
          have := le_total_of_mem (f := fun v => if ¬ R v then single y 2 v else 0) (G.complete y)
          rw [if_pos ny] at this; simp only [single,if_pos rfl] at this; exact this
        have hlt : total G.verts (fun v => if ¬ R v then single y 2 v else 0) < 2 := by
          have h1 : total G.verts (fun v => if ¬ R v then single y 2 v else 0) ≤
              total G.verts (fun v => if ¬ R v then single y 2 v else 0) +
              card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) := Nat.le_add_right _ _
          have h2 : total G.verts (fun v => if ¬ R v then single y 2 v else 0) =
              total G.verts (fun v => @ite _ (¬ R v) (Classical.propDecidable _) (single y 2 v) 0) :=
            total_congr fun v _ => by by_cases h : R v <;> simp [h]
          omega
        omega
      have hcard_le1 : card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) ≤ 1 := by omega
      have hex_q : ∃ q, ¬ R q ∧ Od B q ∧ ∃ a, R a ∧ G.adj a q := by
        apply Classical.byContradiction; intro no
        -- If no boundary vertex in Od B, wy_r must stay inside R, impossible since ¬ R r and no R-r edge!
        have stay : ∀ u, Way G (Od B) r u → R u → False := by
          intro u wu
          induction wu with
          | edge a => intro hu; exact hRadj _ r hu a rfl
          | @step a c e oc _ ih =>
            intro ha
            by_cases rc : R c
            · exact ih rc
            · exact no ⟨c,rc,oc,a,ha,e⟩
        exact stay y wy_r hyR
      obtain ⟨q,nq,oq,a,ha,aq⟩ := hex_q
      have uniq_q : ∀ u, ¬ R u → Od B u → (∃ a, R a ∧ G.adj a u) → u = q := by
        intro u nu ou exu
        apply Classical.byContradiction; intro uq
        have le2 : total G.verts (fun v => (if v = q then 1 else 0) + (if v = u then 1 else 0)) ≤
            card G (fun v => ¬ R v ∧ Od B v ∧ ∃ a, R a ∧ G.adj a v) := by
          unfold card; refine total_le_total fun v _ => ?_
          by_cases vq : v = q
          · subst v; simp [Ne.symm uq,nq,oq,show ∃ a, R a ∧ G.adj a q from ⟨a,ha,aq⟩]
          · by_cases vu : v = u
            · subst v; simp [vq,nu,ou,exu]
            · simp [vq,vu]
        rw [total_add,total_ite_eq G.nodup (G.complete q) 1,total_ite_eq G.nodup (G.complete u) 1] at le2
        omega
      have qr : q ≠ r := fun e => by unfold Od at oq; rw [e,r0] at oq; omega
      have qy : q ≠ y := fun e => by unfold Od at oq; rw [e,y0] at oq; omega
      have qw : q ≠ w := fun e => by unfold Od at oq; rw [e,w0] at oq; omega
      refine ⟨q,oq,qr,qy,qw,?_⟩
      intro wno
      have stay : ∀ u, Way G (fun v => Od B v ∧ v ≠ q) r u → R u → False := by
        intro u wu
        induction wu with
        | edge e => intro hu; exact hRadj _ r hu e rfl
        | @step u c e sc _ ih =>
          intro hu
          by_cases rc : R c
          · exact ih rc
          · exact sc.2 (uniq_q c rc sc.1 ⟨u,hu,e⟩)
      exact stay y wno hyR
  obtain ⟨q,oq,qr,qy,qw,hno_y_q⟩ := ex_cut_y
  -- It must lie on `wy_r` (since `wy_r` does not avoid `q`); prove `Way G (Od B) r q`.
  have hqr : Way G (Od B) r q := by
    have aux : ∀ u, Way G (Od B) r u → ¬ Way G (fun v => Od B v ∧ v ≠ q) r u → Way G (Od B) r q := by
      intro u wu
      induction wu with
      | edge e => intro no; exact absurd (.edge e) no
      | @step u c e oc w' ih =>
        intro no
        by_cases cq : c = q
        · subst cq; exact w'
        · exact ih fun w2 => no (.step e ⟨oc,cq⟩ w2)
    exact aux y wy_r hno_y_q
  have bq1 : B q = 1 := by
    have np : ¬ 2 ≤ B q := fun pq => no_pile_r q pq hqr
    unfold Od at oq; omega
  -- First, NO `B`-pile can even reach `w` along `Od B`! (1 pair → w, 4 pairs → y → (1 to w, 1 via P_y to r)!)
  have no_pile_w : ∀ x, 2 ≤ B x → ¬ Way G (Od B) w x := by
    intro x px wxw
    have xw : x ≠ w := fun e => by rw [e,w0] at px; omega
    have xr : x ≠ r := fun e => by rw [e,r0] at px; omega
    obtain ⟨lw,Lw⟩ := wxw.rev.keep.rev.lane xw
    obtain ⟨ly,Ly⟩ := wy_r.keep.lane yr
    have avail : 4 ≤ total G.verts (fun v => B v / 2 - if v = x then 1 else 0) := by
      have one := total_ite_eq G.nodup (G.complete x) 1
      have eq : total G.verts (fun v => B v / 2 - if v = x then 1 else 0) + 1 = pairSum G B := by
        rw [← one,← total_add]; unfold pairSum
        refine total_congr fun v _ => by by_cases vx : v = x <;> simp [vx]; omega
      omega
    obtain ⟨rem,hrem,hsum⟩ := pick_sub _ 4 avail
    -- `lw` and `ly` are completely disjoint! Every `v` with `out lw v > 0` reaches `x` along `Od B`,
    -- while every `v ≠ y` with `out ly v > 0` reaches `r` along `Od B` (else `Way (Od B) r x`!).
    have disj_wy : ∀ v, v ≠ y → 0 < outOf G ly v → outOf G lw v = 0 ∧ into G lw v = 0 ∧ v ≠ x ∧ v ≠ r ∧ v ≠ w ∧ Od B v := by
      intro v vy ply
      rcases Ly.on v ply with rfl | ⟨ov,wvr⟩
      · exact absurd rfl vy
      · have vr : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
        have vw : v ≠ w := fun e => by unfold Od at ov; rw [e,w0] at ov; omega
        have vx : v ≠ x := fun e => no_pile_r x px (e ▸ wvr)
        have ow0 : outOf G lw v = 0 := by
          apply Nat.eq_zero_of_not_pos; intro plw
          rcases Lw.on v plw with rfl | ⟨_,wvx⟩
          · exact vx rfl
          · exact no_pile_r x px ((wvx.rev.append ov wvr).mono fun _ h => h.elim id id)
        have lb := Lw.bal v; rw [ow0,if_neg vw,if_neg vx] at lb
        exact ⟨ow0,by omega,vx,vr,vw,ov⟩
    have lw_y : outOf G lw y = 0 ∧ into G lw y = 0 := by
      have oy : outOf G lw y = 0 := by
        apply Nat.eq_zero_of_not_pos; intro p
        rcases Lw.on y p with rfl | ⟨oy,_⟩
        · omega
        · unfold Od at oy; omega
      have xy : x ≠ y := fun e => by rw [e,y0] at px; omega
      have lb := Lw.bal y; rw [oy,if_neg wy_ne.symm,if_neg xy.symm] at lb; exact ⟨oy,by omega⟩
    have lw_r : outOf G lw r = 0 ∧ into G lw r = 0 := by
      have or0 : outOf G lw r = 0 := by
        apply Nat.eq_zero_of_not_pos; intro p
        rcases Lw.on r p with rfl | ⟨or',_⟩
        · exact xr rfl
        · unfold Od at or'; omega
      have lb := Lw.bal r; rw [or0,if_neg wr_ne.symm,if_neg xr.symm] at lb; exact ⟨or0,by omega⟩
    have lw_w_in : into G lw w = 1 := by have := Lw.bal w; rw [Lw.stop,if_pos rfl,if_neg xw.symm] at this; omega
    have ly_r_in : into G ly r = 1 := by have := Ly.bal r; rw [Ly.stop,if_pos rfl,if_neg yr.symm] at this; omega
    have ly_y_out : outOf G ly y = 1 := by have := Ly.bal y; rw [Ly.start,if_pos rfl,if_neg yr] at this; omega
    let f := addArcs (addArcs (addArcs (addArcs (addArcs lw ly) (starArcs G y rem)) (arc y w 1)) (arc w r 1)) none2
    refine noB (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
    · intro u v pos; unfold f addArcs none2 at pos
      by_cases h1 : 0 < lw u v; · exact Lw.adj u v h1
      by_cases h2 : 0 < ly u v; · exact Ly.adj u v h2
      by_cases h3 : 0 < starArcs G y rem u v
      · unfold starArcs at h3; split at h3
        · rename_i e; subst e; have := hrem u; exact st.near u (by omega)
        · omega
      by_cases h4 : 0 < arc y w 1 u v; · obtain ⟨e1,e2⟩ := arc_pos h4; rw [e1,e2]; exact yw
      · obtain ⟨e1,e2⟩ := arc_pos (show 0 < arc w r 1 u v by omega); rw [e1,e2]; exact wr
    · intro b; unfold f addArcs arc starArcs none2
      have lwb : lw r b = 0 := by have := le_out (G := G) lw r b; rw [lw_r.1] at this; omega
      have lyb : ly r b = 0 := by have := le_out (G := G) ly r b; rw [Ly.stop] at this; omega
      have rr : rem r = 0 := by have := hrem r; simp [r0] at this; exact this
      rw [lwb,lyb]; simp [rr,yr.symm,wr_ne.symm]
    · simp [f,into_addArcs,into_starArcs,into_arc,into_none,ly_r_in,lw_r.2]
      omega
    · intro v vr
      simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc,out_none,into_none]
      by_cases vy : v = y
      · subst v; have ry : rem y = 0 := by have := hrem y; simp [y0] at this; exact this
        simp [vr,wy_ne.symm,ry,lw_y.1,lw_y.2,ly_y_out,Ly.start,hsum]
      by_cases vw : v = w
      · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [w0] at this; exact this
        have oly : outOf G ly w = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (disj_wy w wy_ne p).2.2.2.2.1 rfl
        simp [vr,vy,rw0,Lw.stop,lw_w_in,oly]; omega
      · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
        by_cases ply : 0 < outOf G ly v
        · obtain ⟨ow0,iw0,vx,_,_,ov⟩ := disj_wy v vy ply
          have r0' : rem v = 0 := by
            have := hrem v; rw [if_neg vx] at this
            have np : ¬ 2 ≤ B v := fun pv => by
              rcases Ly.on v ply with rfl | ⟨_,wvr⟩
              · exact vy rfl
              · exact no_pile_r v pv wvr
            omega
          have lb := Ly.bal v; rw [if_neg vr,if_neg vy] at lb
          have l1 := Ly.one v; unfold Od at ov; omega
        · have ly0 : outOf G ly v = 0 := by omega
          have hr := hrem v
          have lb := Lw.bal v; rw [if_neg vw] at lb
          by_cases vx : v = x
          · subst vx; rw [if_pos rfl] at lb hr; rw [Lw.start] at lb; omega
          · rw [if_neg vx] at lb hr
            by_cases plw : 0 < outOf G lw v
            · rcases Lw.on v plw with rfl | ⟨ov,_⟩
              · exact absurd rfl vx
              · have l1 := Lw.one v; unfold Od at ov; omega
            · omega
  -- Now consider `z` (the 4th even site, if it has `B z = 0` and avoids `q`)!
  -- Define `ReachPile v := (Od B v ∨ 2 ≤ B v) ∧ ∃ x, 2 ≤ B x ∧ (v = x ∨ Way G (Od B) v x)`.
  let ReachPile : V → Prop := fun v => (Od B v ∨ 2 ≤ B v) ∧ ∃ x, 2 ≤ B x ∧ (v = x ∨ Way G (Od B) v x)
  have hRP_nr : ∀ v, ReachPile v → v ≠ r ∧ ¬ G.adj v r ∧ v ≠ w ∧ ¬ G.adj v w := by
    rintro v ⟨hvo,x,px,vx | wvx⟩
    · subst v
      refine ⟨fun e => by rw [e,r0] at px; omega,fun a => no_pile_r x px (.edge a),
        fun e => by rw [e,w0] at px; omega,fun a => no_pile_w x px (.edge a)⟩
    · have ov : Od B v ∨ 2 ≤ B v := hvo
      rcases ov with ov | pv
      · refine ⟨fun e => by unfold Od at ov; rw [e,r0] at ov; omega,
          fun a => no_pile_r x px (wvx.snoc ov a),
          fun e => by unfold Od at ov; rw [e,w0] at ov; omega,
          fun a => no_pile_w x px (wvx.snoc ov a)⟩
      · refine ⟨fun e => by rw [e,r0] at pv; omega,fun a => no_pile_r v pv (.edge a),
          fun e => by rw [e,w0] at pv; omega,fun a => no_pile_w v pv (.edge a)⟩
  have hRP_closed : ∀ a u, ReachPile a → G.adj a u → Od B u → ReachPile u := by
    rintro a u ⟨hao,x,px,ax | wax⟩ au ou
    · subst a; exact ⟨Or.inl ou,x,px,Or.inr (.edge au)⟩
    · rcases hao with oa | pa
      · exact ⟨Or.inl ou,x,px,Or.inr (wax.snoc oa au)⟩
      · exact ⟨Or.inl ou,a,pa,Or.inr (.edge au)⟩
  -- Helper: given a cut `q0` (with `B q0 = 1`, `¬ Way (Od B \ {q0}) r y`), a set `R ⊆ ReachPile`
  -- with `pairs(V \ R) + |∂R ∩ Od B| ≤ 1`, and knowing that EVERY `u ∉ R` with `B u = 0` adjacent to `R`
  -- has `¬ Way (Od B \ {q0}) r u`: contradiction via `weigh_cut_loses`!
  have kill_with_cut : ∀ (q0 : V) (bq0 : B q0 = 1) (R : V → Prop),
      (∀ v, R v → ReachPile v) →
      total G.verts (fun v => if ¬ R v then B v / 2 else 0) +
        card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) ≤ 1 →
      (∀ a u, R a → G.adj a u → ¬ R u → B u = 0 → ¬ Way G (fun s => Od B s ∧ s ≠ q0) r u) →
      False := by
    intro q0 bq0 R hsub hcut hbd_ev
    let Qr : V → Prop := fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u
    let Q : V → Prop := fun u => u = q0 ∨ Qr u
    have hQ1 : ∀ u, Q u → B u = 1 := by
      rintro u (rfl | ⟨nru,ou,a,ha,au⟩)
      · exact bq0
      · have np : ¬ 2 ≤ B u := fun pu => by
          have l1 := le_total_of_mem (f := fun v => if ¬ R v then B v / 2 else 0) (G.complete u)
          rw [if_pos nru] at l1
          have l2 : 1 ≤ card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) := by
            unfold card
            refine Nat.le_trans ?_ (le_total_of_mem (G.complete u))
            rw [if_pos ⟨nru,ou,a,ha,au⟩]; exact Nat.le_refl 1
          omega
        unfold Od at ou; omega
    have hQcard : card G Q ≤ card G Qr + 1 := by
      have one := total_ite_eq G.nodup (G.complete q0) 1
      rw [← one]; unfold card; rw [← total_add]
      refine total_le_total fun u _ => by by_cases uq : u = q0 <;> by_cases h : Qr u <;> simp [Q,uq,h]
    have hQr_le : card G Qr ≤ 1 := by
      change card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) ≤ 1; omega
    obtain ⟨E,leEB,hmE,hpE,hnR,hEQ,hEmod,hE0⟩ := delete_pairs_singles (G := G) B R Q 2 (by omega) (by omega) hQ1
    have hwin : Solves G E r := up E (by omega)
    have hR0 : ¬ R r := fun h => (hRP_nr r (hsub r h)).1 rfl
    have hRadj : ∀ a, R a → ¬ G.adj a r := fun a h => (hRP_nr a (hsub a h)).2.1
    have hOutOd : ∀ s, 1 ≤ E s → ¬ R s → Od B s ∧ s ≠ q0 := by
      intro s es nr
      have nq : ¬ Q s := fun h => by have := hEQ s h; omega
      have es1 := hnR s nr
      have em := hEmod s nq
      exact ⟨by unfold Od; omega,fun e => nq (Or.inl e)⟩
    refine weigh_cut_loses (G := G) (E := E) (R := R) (hE0 r r0) hR0 hRadj (by omega) hnR ?_ ?_ hwin
    · intro a u ha au nu
      by_cases ou : Od B u
      · exact hEQ u (Or.inr ⟨nu,ou,a,ha,au⟩)
      · have eu1 := hnR u nu
        by_cases qu : Q u
        · exact hEQ u qu
        · have em := hEmod u qu; unfold Od at ou; omega
    · intro a u ha au nu htop
      have hwu : Way G (fun s => Od B s ∧ s ≠ q0) r u := by
        rcases htop with ur | ⟨t,et,nt,ut,wt⟩
        · exact .edge ur
        · exact .step ut (hOutOd t et nt) (wt.mono fun s hs => hOutOd s hs.1 hs.2)
      by_cases ou : Od B u
      · have hRPa := hsub a ha
        have hRPu : ReachPile u := hRP_closed a u hRPa au ou
        rcases hRPu.2 with ⟨x,px,rfl | wux⟩
        · exact no_pile_r u px (hwu.mono fun _ h => h.1)
        · exact no_pile_r x px ((wux.append ou (hwu.mono fun _ h => h.1)).mono fun _ (h : _ ∨ _) => h.elim id id)
      · have bu0 : B u = 0 := by
          by_cases pu : 2 ≤ B u
          · exact absurd (hwu.mono fun _ h => h.1) (no_pile_r u pu)
          · unfold Od at ou; omega
        exact hbd_ev a u ha au nu bu0 hwu
  -- Check whether there is a 4th even site `z` with `B z = 0` and `Way G (Od B \ {q}) r z`!
  by_cases hz_ex : ∃ z, z ≠ r ∧ z ≠ y ∧ z ≠ w ∧ B z = 0 ∧ Way G (fun u => Od B u ∧ u ≠ q) r z
  · obtain ⟨z,zr,zy,zw,z0,wz_nq⟩ := hz_ex
    by_cases hboth : ∃ q', Od B q' ∧ q' ≠ r ∧ q' ≠ y ∧ q' ≠ w ∧ q' ≠ z ∧
        ¬ Way G (fun u => Od B u ∧ u ≠ q') r y ∧ ¬ Way G (fun u => Od B u ∧ u ≠ q') r z
    · -- Some `q'` blocks BOTH `y` and `z` → `ReachPile` itself has ZERO outside pairs and ZERO `Od B` boundary!
      obtain ⟨q',oq',q'r,q'y,q'w,q'z,hny,hnz⟩ := hboth
      have hq'r : Way G (Od B) r q' := by
        have aux : ∀ u, Way G (Od B) r u → ¬ Way G (fun v => Od B v ∧ v ≠ q') r u → Way G (Od B) r q' := by
          intro u wu
          induction wu with
          | edge e => intro no; exact absurd (.edge e) no
          | @step u c e oc w' ih =>
            intro no; by_cases cq : c = q'
            · subst cq; exact w'
            · exact ih fun w2 => no (.step e ⟨oc,cq⟩ w2)
        exact aux y wy_r hny
      have bq'1 : B q' = 1 := by
        have np : ¬ 2 ≤ B q' := fun pq => no_pile_r q' pq hq'r
        unfold Od at oq'; omega
      refine kill_with_cut q' bq'1 ReachPile (fun _ h => h) ?_ ?_
      · refine Nat.le_trans (Nat.add_le_add (Nat.le_of_eq (total_zero_of_all_zero fun v _ => ?_))
          (Nat.le_of_eq (total_zero_of_all_zero fun u _ => ?_))) (Nat.zero_le 1)
        · by_cases pv : 2 ≤ B v
          · have rp : ReachPile v := ⟨Or.inr pv,v,pv,Or.inl rfl⟩; simp [rp]
          · split <;> omega
        · exact if_neg fun ⟨nu,ou,a,ha,au⟩ => nu (hRP_closed a u ha au ou)
      · intro a u ha au nu bu0 hwu
        have ur : u ≠ r := fun e => (hRP_nr a ha).2.1 (e ▸ au)
        have uw : u ≠ w := fun e => (hRP_nr a ha).2.2.2 (e ▸ au)
        by_cases uy : u = y
        · exact hny (uy ▸ hwu)
        · by_cases uz : u = z
          · exact hnz (uz ▸ hwu)
          · rcases evens (G := G) (B := B) (by omega) (by omega) yr (by omega) ur uy (by omega)
              wr_ne wy_ne (by omega) zr zy (by omega) with e | e | e
            · exact absurd e uw
            · exact absurd e uz
            · exact absurd e zw.symm
    · -- No single odd site blocks both `y` and `z` → `fork` gives disjoint `P_y, Q_z`!
      have hf : Fork G (Od B) y z r := by
        refine fork (by unfold Od; omega) (by unfold Od; omega) yr.symm zr.symm fun q' q'r => ?_
        by_cases oq' : Od B q'
        · have q'y : q' ≠ y := fun e => by unfold Od at oq'; rw [e,y0] at oq'; omega
          have q'z : q' ≠ z := fun e => by unfold Od at oq'; rw [e,z0] at oq'; omega
          have q'w : q' ≠ w := fun e => by unfold Od at oq'; rw [e,w0] at oq'; omega
          by_cases wy' : Way G (fun u => Od B u ∧ u ≠ q') r y
          · exact Or.inl ⟨q'y.symm,wy'.rev⟩
          · have wz' : Way G (fun u => Od B u ∧ u ≠ q') r z :=
              Classical.byContradiction fun hnz => hboth ⟨q',oq',q'r,q'y,q'w,q'z,wy',hnz⟩
            exact Or.inr ⟨q'z.symm,wz'.rev⟩
        · by_cases qy' : q' = y
          · exact Or.inr ⟨fun e => zy (e.trans qy'),wz_nq.rev.mono fun u hu => ⟨hu.1,fun e => oq' (e ▸ hu.1)⟩⟩
          · exact Or.inl ⟨Ne.symm qy',wy_r.rev.mono fun u hu => ⟨hu,fun e => oq' (e ▸ hu)⟩⟩
      obtain ⟨Py,Qz,wPy,wQz,hdisj,hPyOd,hQzOd,_,_⟩ := hf
      -- Check `Max-Flow` into `SinkZ = {r, z} ∪ {v : Od B v ∧ Way (Od B) r v}` with `k = 2`!
      let SinkZ : V → Prop := fun v => v = r ∨ v = z ∨ (Od B v ∧ Way G (Od B) r v)
      have hsz_r : SinkZ r := Or.inl rfl
      have hsz_z : SinkZ z := Or.inr (Or.inl rfl)
      have hsz_y : ¬ SinkZ y := by
        rintro (h | h | ⟨h,_⟩)
        · exact yr h
        · exact zy h.symm
        · unfold Od at h; omega
      have hsz_no_pile : ∀ v, SinkZ v → B v / 2 = 0 := fun v hv => by
        apply Nat.eq_zero_of_not_pos; intro hp
        rcases hv with rfl | rfl | ⟨_,wvr⟩
        · omega
        · omega
        · exact no_pile_r v (by omega) wvr
      rcases vertex_menger_supply (G := G) (sup := fun v => B v / 2) (Pass := Od B) (Sink := SinkZ) 2
        hsz_no_pile with fl | ⟨Rz,hRz0,hRzAdj,hcutZ⟩
      · -- Flow of value 2 into `z` + `Q_z` + 2 pairs via `y → P_y → r` delivers 2 in `B`!
        obtain ⟨m,M⟩ := clean_menger fl
        have zero_oth : ∀ v, SinkZ v → v ≠ z → into G m v = 0 := by
          intro v hv vz
          apply Nat.eq_zero_of_not_pos; intro pos
          obtain ⟨x,supx,nsx,hx,_⟩ := M.reaches_source pos
          rcases hx with rfl | p
          · exact nsx hv
          · have wxv : Way G (Od B) v x := (M.path_to_way p).mono fun _ h => h.2
            rcases hv with rfl | h | ⟨ov,wvr⟩
            · exact no_pile_r x (by omega) wxv
            · exact absurd h vz
            · exact no_pile_r x (by omega) ((wxv.append ov wvr).mono fun _ h => h.elim id id)
        have hit_z : into G m z = 2 := by
          rw [← M.val,← total_ite_eq G.nodup (G.complete z) (into G m z)]
          refine total_congr fun v _ => ?_
          by_cases vz : v = z
          · subst v; simp [hsz_z]
          · by_cases sv : SinkZ v
            · simp [sv,vz,zero_oth v sv vz]
            · simp [sv,vz]
        obtain ⟨ly,Ly⟩ := wPy.rev.keep.lane yr
        obtain ⟨lz,Lz⟩ := wQz.rev.keep.lane zr
        have hused := M.used_sum
        have hsum_av : total G.verts (fun v => if ¬ SinkZ v then B v / 2 - (outOf G m v - into G m v) else 0) = 3 := by
          have eq : total G.verts (fun v => if ¬ SinkZ v then B v / 2 - (outOf G m v - into G m v) else 0) +
              total G.verts (fun v => if ¬ SinkZ v then outOf G m v - into G m v else 0) = 5 := by
            rw [← f5,← total_add]; unfold pairSum
            refine total_congr fun v _ => ?_
            by_cases sv : SinkZ v
            · simp [sv,hsz_no_pile v sv]
            · have := M.bal v sv; simp [sv]; omega
          have hu : total G.verts (fun v => if ¬ SinkZ v then outOf G m v - into G m v else 0) = 2 := by
            rw [← hused]; exact total_congr fun v _ => by by_cases sv : SinkZ v <;> simp [sv]
          omega
        obtain ⟨rem,hrem,hrem_sum⟩ := pick_sub _ 2 (by rw [hsum_av]; omega)
        have ly_in_sz : ∀ v, v ≠ y → 0 < outOf G ly v → SinkZ v ∧ Py v ∧ v ≠ r ∧ v ≠ z ∧ Od B v := by
          intro v vy p
          rcases Ly.on v p with rfl | ⟨pv,wvr⟩
          · exact absurd rfl vy
          · have ov := hPyOd v pv
            have vr : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
            have vz : v ≠ z := fun e => by unfold Od at ov; rw [e,z0] at ov; omega
            exact ⟨Or.inr (Or.inr ⟨ov,wvr.mono hPyOd⟩),pv,vr,vz,ov⟩
        have lz_in_sz : ∀ v, v ≠ z → 0 < outOf G lz v → SinkZ v ∧ Qz v ∧ v ≠ r ∧ v ≠ y ∧ Od B v := by
          intro v vz p
          rcases Lz.on v p with rfl | ⟨qv,wvr⟩
          · exact absurd rfl vz
          · have ov := hQzOd v qv
            have vr : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
            have vy : v ≠ y := fun e => by unfold Od at ov; rw [e,y0] at ov; omega
            exact ⟨Or.inr (Or.inr ⟨ov,wvr.mono hQzOd⟩),qv,vr,vy,ov⟩
        have m_y : outOf G m y = 0 ∧ into G m y = 0 := by
          have iy := M.nopass y hsz_y (by unfold Od; omega); have by' := M.bal y hsz_y; exact ⟨by omega,iy⟩
        have ly_r_in : into G ly r = 1 := by have := Ly.bal r; rw [Ly.stop,if_pos rfl,if_neg yr.symm] at this; omega
        have lz_r_in : into G lz r = 1 := by have := Lz.bal r; rw [Lz.stop,if_pos rfl,if_neg zr.symm] at this; omega
        have ly_y_out : outOf G ly y = 1 := by have := Ly.bal y; rw [Ly.start,if_pos rfl,if_neg yr] at this; omega
        have lz_z_out : outOf G lz z = 1 := by have := Lz.bal z; rw [Lz.start,if_pos rfl,if_neg zr] at this; omega
        let f := addArcs (addArcs (addArcs m (starArcs G y rem)) ly) lz
        refine noB (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
        · intro u v pos; unfold f addArcs at pos
          by_cases h1 : 0 < m u v; · exact M.adj u v h1
          by_cases h2 : 0 < starArcs G y rem u v
          · unfold starArcs at h2; split at h2
            · rename_i e; subst e; have := hrem u; by_cases su : SinkZ u
              · rw [if_neg (Classical.not_not.2 su)] at this; omega
              · rw [if_pos su] at this; exact st.near u (by omega)
            · omega
          by_cases h3 : 0 < ly u v; · exact Ly.adj u v h3
          · exact Lz.adj u v (by omega)
        · intro b; unfold f addArcs starArcs
          have rr : rem r = 0 := by have := hrem r; simp [hsz_r] at this; exact this
          have lyb : ly r b = 0 := by have := le_out (G := G) ly r b; rw [Ly.stop] at this; omega
          have lzb : lz r b = 0 := by have := le_out (G := G) lz r b; rw [Lz.stop] at this; omega
          rw [M.stop r hsz_r b,lyb,lzb]; simp [rr]
        · simp only [f,into_addArcs,into_starArcs,if_neg yr.symm,ly_r_in,lz_r_in]; omega
        · intro v vr
          simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs]
          by_cases vy : v = y
          · subst v; have ry : rem y = 0 := by have := hrem y; simp [hsz_y,y0] at this; exact this
            have olz : outOf G lz y = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_in_sz y zy.symm p).2.2.2.1 rfl
            simp [ry,m_y.1,m_y.2,hrem_sum,ly_y_out,Ly.start,olz]; omega
          by_cases vz : v = z
          · subst v; have rz : rem z = 0 := by have := hrem z; simp [hsz_z] at this; exact this
            have omz : outOf G m z = 0 := no_out (M.stop z hsz_z)
            have oly : outOf G ly z = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (ly_in_sz z zy p).2.2.2.1 rfl
            simp [vy,rz,omz,hit_z,oly,lz_z_out,Lz.start]; omega
          · simp only [if_neg vy,Nat.add_zero]
            by_cases ply : 0 < outOf G ly v
            · obtain ⟨sv,pv,_,_,ov⟩ := ly_in_sz v vy ply
              have olz : outOf G lz v = 0 := by
                apply Nat.eq_zero_of_not_pos; intro p; exact hdisj v pv (lz_in_sz v vz p).2.1
              have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
              have o0 : outOf G m v = 0 := no_out (M.stop v sv)
              have lb := Ly.bal v; rw [if_neg vr,if_neg vy] at lb
              have l1 := Ly.one v; unfold Od at ov; omega
            · have ly0 : outOf G ly v = 0 := by omega
              by_cases plz : 0 < outOf G lz v
              · obtain ⟨sv,_,_,_,ov⟩ := lz_in_sz v vz plz
                have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
                have o0 : outOf G m v = 0 := no_out (M.stop v sv)
                have lb := Lz.bal v; rw [if_neg vr,if_neg vz] at lb
                have l1 := Lz.one v; unfold Od at ov; omega
              · have lz0 : outOf G lz v = 0 := by omega
                by_cases sv : SinkZ v
                · have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
                  have o0 : outOf G m v = 0 := no_out (M.stop v sv)
                  rw [o0,r0',ly0,lz0]; omega
                · have hr := hrem v; rw [if_pos sv] at hr
                  have bm := M.bal v sv
                  by_cases ov : Od B v
                  · have p1 := M.pass v sv ov; unfold Od at ov; omega
                  · have p0 := M.nopass v sv ov; omega
      · -- Cut `Rz` with `tz + |Qz| ≤ 1`: intersect with `ReachPile` so `R := Rz ∩ ReachPile`!
        obtain ⟨R,hR⟩ : ∃ R : V → Prop, ∀ v, R v ↔ Rz v ∧ ReachPile v := ⟨_,fun _ => Iff.rfl⟩
        have hcutR : total G.verts (fun v => if ¬ R v then B v / 2 else 0) +
            card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) ≤ 1 := by
          have l1 : total G.verts (fun v => if ¬ R v then B v / 2 else 0) ≤
              total G.verts (fun v => if ¬ Rz v then B v / 2 else 0) :=
            total_le_total fun v _ => by
              by_cases rz : Rz v
              · by_cases pv : 2 ≤ B v
                · have rp : ReachPile v := ⟨Or.inr pv,v,pv,Or.inl rfl⟩
                  have rv : R v := (hR v).2 ⟨rz,rp⟩
                  simp [rz,rv]
                · split <;> omega
              · have nrv : ¬ R v := fun h => rz ((hR v).1 h).1
                simp [rz,nrv]
          have l2 : card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) ≤
              card G (fun u => ¬ Rz u ∧ Od B u ∧ ∃ a, Rz a ∧ G.adj a u) := by
            unfold card; refine total_le_total fun u _ => ?_
            by_cases h : ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u
            · obtain ⟨nru,ou,a,ra,au⟩ := h
              have ⟨rza,rpa⟩ := (hR a).1 ra
              have rpu : ReachPile u := hRP_closed a u rpa au ou
              have nrz : ¬ Rz u := fun rzu => nru ((hR u).2 ⟨rzu,rpu⟩)
              rw [if_pos ⟨nru,ou,a,ra,au⟩,if_pos ⟨nrz,ou,a,rza,au⟩]; exact Nat.le_refl 1
            · rw [if_neg h]; omega
          have e1 : total G.verts (fun v => if ¬ Rz v then B v / 2 else 0) =
              total G.verts (fun v => @ite _ (¬ Rz v) (Classical.propDecidable _) (B v / 2) 0) :=
            total_congr fun v _ => by by_cases h : Rz v <;> simp [h]
          omega
        refine kill_with_cut q bq1 R (fun v h => ((hR v).1 h).2) hcutR fun a u ha au nu bu0 hwu => ?_
        have ur : u ≠ r := fun e => (hRP_nr a ((hR a).1 ha).2).2.1 (e ▸ au)
        have uw : u ≠ w := fun e => (hRP_nr a ((hR a).1 ha).2).2.2.2 (e ▸ au)
        have uz : u ≠ z := fun e => hRzAdj a u ((hR a).1 ha).1 au (e ▸ hsz_z)
        by_cases uy : u = y
        · exact hno_y_q (uy ▸ hwu)
        · rcases evens (G := G) (B := B) (by omega) (by omega) yr (by omega) ur uy (by omega)
            wr_ne wy_ne (by omega) zr zy (by omega) with e | e | e
          · exact absurd e uw
          · exact absurd e uz
          · exact absurd e zw.symm
  · -- Case 1: NO `z ≠ r, y, w` has `B z = 0 ∧ Way G (Od B \ {q}) r z`!
    -- `ReachPile` has `0` outside pairs and `0` `Od B` boundary!
    refine kill_with_cut q bq1 ReachPile (fun _ h => h) ?_ ?_
    · refine Nat.le_trans (Nat.add_le_add (Nat.le_of_eq (total_zero_of_all_zero fun v _ => ?_))
        (Nat.le_of_eq (total_zero_of_all_zero fun u _ => ?_))) (Nat.zero_le 1)
      · by_cases pv : 2 ≤ B v
        · have rp : ReachPile v := ⟨Or.inr pv,v,pv,Or.inl rfl⟩; simp [rp]
        · split <;> omega
      · exact if_neg fun ⟨nu,ou,a,ha,au⟩ => nu (hRP_closed a u ha au ou)
    · intro a u ha au nu bu0 hwu
      have ur : u ≠ r := fun e => (hRP_nr a ha).2.1 (e ▸ au)
      have uw : u ≠ w := fun e => (hRP_nr a ha).2.2.2 (e ▸ au)
      by_cases uy : u = y
      · exact hno_y_q (uy ▸ hwu)
      · exact hz_ex ⟨u,ur,uy,uw,bu0,hwu⟩

/-- Step 5: There exists a 4th even site `z ≠ r, y, w` with `B z = 0` and `Way G (Od B) r z`,
    so `r, y, w, z` are ALL 4 even sites of `B` (and every `B`-pile is `B`-odd). -/
theorem shape1_z_exit {B : Board V} {y w : V}
    (up : HasRootedUpper G r 1 G.order) (r0 : B r = 0) (y0 : B y = 0) (w0 : B w = 0)
    (yw : G.adj y w) (wr : G.adj w r) (f5 : pairSum G B = 5) (ev4 : evenCount G B = 4)
    (st : Star G r B y) (noB : ¬ Delivers G B r 2) (noy : ¬ Way G (Od B) r y) :
    ∃ z, z ≠ r ∧ z ≠ y ∧ z ≠ w ∧ B z = 0 ∧ Way G (Od B) r z := by
  classical
  apply Classical.byContradiction; intro noz
  have yr := st.yr
  have wr_ne : w ≠ r := adj_ne wr
  have wy_ne : w ≠ y := (adj_ne yw).symm
  have mB : mass G B = G.order + 6 := by
    have e1 := evenCount_add_oddCount G B
    have e2 := mass_eq_two_pairSum_add_odd G B; omega
  have no_pile_r : ∀ x, 2 ≤ B x → ¬ Way G (Od B) r x := fun x px =>
    shape1_no_odd_way_pile r0 y0 w0 yr wy_ne yw wr f5 st noB px
  let SinkW : V → Prop := fun v => v = r ∨ v = w ∨ (Od B v ∧ Way G (Od B) r v)
  have hsw_no_pile : ∀ v, SinkW v → B v / 2 = 0 := fun v hv => by
    apply Nat.eq_zero_of_not_pos; intro hp
    rcases hv with rfl | rfl | ⟨_,wvr⟩
    · omega
    · omega
    · exact no_pile_r v (by omega) wvr
  rcases vertex_menger_supply (G := G) (sup := fun v => B v / 2) (Pass := Od B) (Sink := SinkW) 3
    hsw_no_pile with fl | ⟨R,hR0,hRadj,hcut⟩
  · -- Flow of value 3 into `w` + 2 pairs via `y → w → r` delivers 2 in `B`!
    obtain ⟨m,M⟩ := clean_menger fl
    -- Even better: for `in_m(w) = 3`, we only need `B v % 2 = 1` whenever `0 < into G m v` (from `M.nopass`!)!
    have zero_oth : ∀ v, SinkW v → v ≠ w → into G m v = 0 := by
      intro v hv vw
      apply Nat.eq_zero_of_not_pos; intro pos
      obtain ⟨x,supx,nsx,hx,_⟩ := M.reaches_source pos
      rcases hx with rfl | p
      · exact nsx hv
      · have wxv : Way G (Od B) v x := (M.path_to_way p).mono fun _ h => h.2
        rcases hv with rfl | h | ⟨ov,wvr⟩
        · exact no_pile_r x (by omega) wxv
        · exact absurd h vw
        · exact no_pile_r x (by omega) ((wxv.append ov wvr).mono fun _ h => h.elim id id)
    have hit_w : into G m w = 3 := by
      rw [← M.val,← total_ite_eq G.nodup (G.complete w) (into G m w)]
      refine total_congr fun v _ => ?_
      by_cases vw : v = w
      · subst v; simp [SinkW]
      · by_cases sv : SinkW v
        · simp [sv,vw,zero_oth v sv vw]
        · simp [sv,vw]
    have hused := M.used_sum
    have hsum_av : total G.verts (fun v => if ¬ SinkW v then B v / 2 - (outOf G m v - into G m v) else 0) = 2 := by
      have eq : total G.verts (fun v => if ¬ SinkW v then B v / 2 - (outOf G m v - into G m v) else 0) +
          total G.verts (fun v => if ¬ SinkW v then outOf G m v - into G m v else 0) = 5 := by
        rw [← f5,← total_add]; unfold pairSum
        refine total_congr fun v _ => ?_
        by_cases sv : SinkW v
        · simp [sv,hsw_no_pile v sv]
        · have := M.bal v sv; simp [sv]; omega
      have hu : total G.verts (fun v => if ¬ SinkW v then outOf G m v - into G m v else 0) = 3 := by
        rw [← hused]; exact total_congr fun v _ => by by_cases sv : SinkW v <;> simp [sv]
      omega
    obtain ⟨rem,hrem,hrem_sum⟩ := pick_sub _ 2 (by rw [hsum_av]; omega)
    have hsw_y : ¬ SinkW y := by
      rintro (h | h | ⟨h,_⟩)
      · exact yr h
      · exact wy_ne h.symm
      · unfold Od at h; omega
    have m_y : outOf G m y = 0 ∧ into G m y = 0 := by
      have iy := M.nopass y hsw_y (by unfold Od; omega); have by' := M.bal y hsw_y; exact ⟨by omega,iy⟩
    let f := addArcs (addArcs (addArcs m (starArcs G y rem)) (arc y w 1)) (arc w r 2)
    refine noB (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
    · intro u v pos; unfold f addArcs at pos
      by_cases h1 : 0 < m u v; · exact M.adj u v h1
      by_cases h2 : 0 < starArcs G y rem u v
      · unfold starArcs at h2; split at h2
        · rename_i e; subst e; have := hrem u; by_cases su : SinkW u
          · rw [if_neg (Classical.not_not.2 su)] at this; omega
          · rw [if_pos su] at this; exact st.near u (by omega)
        · omega
      by_cases h3 : 0 < arc y w 1 u v; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
      · obtain ⟨e1,e2⟩ := arc_pos (show 0 < arc w r 2 u v by omega); rw [e1,e2]; exact wr
    · intro b; unfold f addArcs arc starArcs
      have rr : rem r = 0 := by have := hrem r; simp [SinkW] at this; exact this
      rw [M.stop r (Or.inl rfl) b]; simp [rr,yr.symm,wr_ne.symm]
    · simp [f,into_addArcs,into_starArcs,into_arc]; omega
    · intro v vr
      simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc]
      by_cases vy : v = y
      · subst v; have ry : rem y = 0 := by have := hrem y; simp [hsw_y,y0] at this; exact this
        simp [vr,wy_ne.symm,ry,m_y.1,m_y.2,hrem_sum]
      by_cases vw : v = w
      · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [SinkW] at this; exact this
        have ow0 : outOf G m w = 0 := no_out (M.stop w (Or.inr (Or.inl rfl)))
        simp [vr,vy,rw0,ow0,hit_w]
      · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
        by_cases sv : SinkW v
        · have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
          have o0 : outOf G m v = 0 := no_out (M.stop v sv)
          rw [o0,r0']; omega
        · have hr := hrem v; rw [if_pos sv] at hr
          have bm := M.bal v sv
          by_cases ov : Od B v
          · have p1 := M.pass v sv ov; unfold Od at ov; omega
          · have p0 := M.nopass v sv ov; omega
  · -- Cut `R` with `t + |Q| ≤ 2`: delete `Q` (unit sites!) and `2` pairs (`≤ 6` pebbles!) → `weigh_cut_loses`!
    -- If `u ∈ Q` has `2 ≤ B u`, since `u ∉ R`, `B u / 2` ALREADY contributes `≥ 1` to `t`, AND `u` contributes `+1` to `|Q|`!
    -- Instead, define `Q := {u : ¬ R u ∧ Od B u ∧ B u = 1 ∧ ∃ a, R a ∧ G.adj a u}` AND note if `u ∈ ∂R ∩ Od B` has `2 ≤ B u`,
    -- we can ALSO empty `u` AFTER dropping its `B u / 2` pairs (`1` extra pebble from `B u` = `2 * (B u / 2) + 1`)!
    -- Check the total pebbles dropped when `Q' := {u : ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u}`:
    -- Even if `u ∈ Q'` has `2 ≤ B u` (`B u = 2k + 1`), dropping `k` pairs (counted in `t`) PLUS `1` single (counted in `|Q'|`)
    -- drops `2k + 1 = B u` pebbles, leaving `E u = 0`!
    -- Total pebbles dropped = `2 * 2 + |Q'| ≤ 4 + (2 - t) ≤ 6`!
    -- Note: `delete_pairs_singles` assumed `hQ : ∀ v, Q v → B v = 1`;
    -- generalize cleanly right here by first dropping `2` pairs (`Q = ∅`), then zeroing `Q'` (`1` pebble each since `hnR` gives `E1 u = 1` on `Q'`.)!
    let Q' : V → Prop := fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u
    obtain ⟨E1,le1,hm1,hp1,hnR1,_,hmod1,hE01⟩ := delete_pairs_singles (G := G) B R (fun _ => False) 2
      (by omega) (by omega) (fun _ h => h.elim)
    have hcard0 : card G (fun _ : V => False) = 0 := total_zero_of_all_zero fun _ _ => if_neg id
    let E : Board V := fun v => if Q' v then 0 else E1 v
    have hE1_on_Q' : ∀ v, Q' v → E1 v = 1 := fun v hv => by
      have le := hnR1 v hv.1; have em := hmod1 v id; have ov := hv.2.1; unfold Od at ov; omega
    have hmE : mass G E + card G Q' = mass G E1 := by
      unfold mass card; rw [← total_add]
      refine total_congr fun v _ => by
        by_cases qv : Q' v
        · simp [E,qv,hE1_on_Q' v qv]
        · simp [E,qv]
    have hpE : pairSum G E ≤ 3 := by
      have : pairSum G E ≤ pairSum G E1 := total_le_total fun v _ => by unfold E; split <;> omega
      omega
    have hQ'le : card G Q' ≤ 2 := by
      change card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) ≤ 2; omega
    have hwin : Solves G E r := up E (by omega)
    have hEr0 : E r = 0 := by simp [E,hE01 r r0]
    have hR0' : ¬ R r := fun h => hR0 r h (Or.inl rfl)
    have hRadj' : ∀ a, R a → ¬ G.adj a r := fun a h e => hRadj a r h e (Or.inl rfl)
    have hOutOd : ∀ s, 1 ≤ E s → ¬ R s → Od B s := fun s es nr => by
      have nq : ¬ Q' s := fun h => by simp [E,h] at es
      have e1 : E s = E1 s := if_neg nq
      have le := hnR1 s nr; have em := hmod1 s id; unfold Od; omega
    refine weigh_cut_loses (G := G) (E := E) (R := R) hEr0 hR0' hRadj' hpE
      (fun v nr => by unfold E; by_cases h : Q' v; (rw [if_pos h]; omega); (rw [if_neg h]; exact hnR1 v nr)) ?_ ?_ hwin
    · intro a u ha au nu
      by_cases ou : Od B u
      · simp [E,show Q' u from ⟨nu,ou,a,ha,au⟩]
      · by_cases qu : Q' u
        · simp [E,qu]
        · simp only [E,if_neg qu]; have := hnR1 u nu; have := hmod1 u id; unfold Od at ou; omega
    · intro a u ha au nu htop
      have hwu : Way G (Od B) r u := by
        rcases htop with ur | ⟨t,et,nt,ut,wt⟩
        · exact .edge ur
        · exact .step ut (hOutOd t et nt) (wt.mono fun s hs => hOutOd s hs.1 hs.2)
      have nsu : ¬ SinkW u := hRadj a u ha au
      by_cases ou : Od B u
      · exact nsu (Or.inr (Or.inr ⟨ou,hwu⟩))
      · have ur : u ≠ r := fun e => nsu (Or.inl e)
        have uw : u ≠ w := fun e => nsu (Or.inr (Or.inl e))
        by_cases uy : u = y
        · exact noy (uy ▸ hwu)
        · have bu0 : B u = 0 := by
            by_cases pu : 2 ≤ B u
            · exact absurd hwu (no_pile_r u pu)
            · unfold Od at ou; omega
          exact noz ⟨u,ur,uy,uw,bu0,hwu⟩

/-- **Universal impossibility of `Core6` — Shape 1.** -/
theorem shape1_impossible (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (pn : piRooted G c r 1 = G.order) (f5 : pairSum G B = 5)
    (j1 : pairSum G A = 1) (ev4 : evenCount G B = 4)
    (st : Star G r B y) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) : False := by
  classical
  have up : HasRootedUpper G r 1 G.order := pn ▸ (piRooted_spec G c r 1).1
  have noD0 : ¬ Delivers G (addBoard B (halfFloor A)) r 2 := drop_fails bad
  have noB : ¬ Delivers G B r 2 := fun h => noD0 (delivers_mono G (fun v => by simp [addBoard]) h)
  -- Extract the unique receiver-pair site `a`
  have ex_a : ∃ a, 2 ≤ A a := by
    apply Classical.byContradiction; intro no
    have z : pairSum G A = 0 := total_zero_of_all_zero fun v _ => by
      have : ¬ 2 ≤ A v := fun h => no ⟨v,h⟩; omega
    omega
  obtain ⟨a,ha⟩ := ex_a
  have hhalf : halfFloor A = single a 1 := by
    have ha1 : 1 ≤ A a / 2 := by omega
    have hle := le_total_of_mem (f := fun v => A v / 2) (G.complete a)
    have ha_eq : A a / 2 = 1 := by unfold pairSum at j1; omega
    funext v
    by_cases va : v = a
    · subst va; simp [halfFloor,single,ha_eq]
    · simp only [halfFloor,single,if_neg va]
      apply Nat.eq_zero_of_not_pos; intro hv
      have h2 : total G.verts (fun u => (if u = a then 1 else 0) + (if u = v then 1 else 0)) ≤ pairSum G A := by
        refine total_le_total fun u _ => ?_
        by_cases ua : u = a
        · subst u; simp [Ne.symm va,ha_eq]
        · by_cases uv : u = v
          · subst uv; simp [ua]; omega
          · simp [ua,uv]
      rw [total_add,total_ite_eq G.nodup (G.complete a) 1,total_ite_eq G.nodup (G.complete v) 1] at h2
      omega
  rw [hhalf] at noD0
  let D := addBoard B (single a 1)
  have noD : ¬ Delivers G D r 2 := noD0
  have ba_odd : B a % 2 = 1 := shape1_B_a_odd c d hk pn f5 j1 ev4 bad ha
  have mB : mass G B = G.order + 6 := by
    have e1 := evenCount_add_oddCount G B
    have e2 := mass_eq_two_pairSum_add_odd G B; omega
  have mD : mass G D = G.order + 7 := by
    have := mass_add G B (single a 1); rw [mass_single] at this
    change mass G D = mass G B + 1 at this; omega
  have dearD : ∀ W, leBoard W D → Solves G W r → 8 ≤ mass G W := fun W leW wW => by
    have := light up leW wW noD; omega
  have r0 : B r = 0 := by
    apply Classical.byContradiction; intro h
    have := dearD (single r 1) (fun v => by by_cases e : v = r <;> simp [D,addBoard,single,e]; omega) (lone r 1)
    rw [mass_single] at this; omega
  have y0 := st.y0; have yr := st.yr
  obtain ⟨w,yw,wr,w0⟩ := shape1_mid_y d r0 f5 ev4 st (fun v => by simp [D,addBoard]) noB dearD
  have wr_ne : w ≠ r := adj_ne wr
  have wy_ne : w ≠ y := (adj_ne yw).symm
  have no_pile_r : ∀ x, 2 ≤ B x → ¬ Way G (Od B) r x := fun x px =>
    shape1_no_odd_way_pile r0 y0 w0 yr wy_ne yw wr f5 st noB px
  have no_a_r : ¬ Way G (Od B) r a :=
    shape1_no_odd_way_a r0 y0 w0 yr wy_ne yw wr f5 st ba_odd noD
  have noy : ¬ Way G (Od B) r y := shape1_no_odd_way_y up r0 y0 w0 yw wr f5 ev4 st noB
  obtain ⟨z,zr,zy,zw,z0,wzr⟩ := shape1_z_exit up r0 y0 w0 yw wr f5 ev4 st noB noy
  -- All 4 even sites are `{r, y, w, z}`, so every other site is `Od B`!
  have allOdd : ∀ v, v ≠ r → v ≠ y → v ≠ w → v ≠ z → Od B v := fun v vr vy vw vz => by
    apply Classical.byContradiction; intro no
    rcases evens (G := G) (B := B) (by omega) (by omega) yr (by omega) vr vy (by unfold Od at no; omega)
      wr_ne wy_ne (by omega) zr zy (by omega) with e | e | e
    · exact vw e
    · exact vz e
    · exact zw.symm e
  -- Step 6: `Max-Flow` from `B` into `Sink = {r, w, z} ∪ ReachR` has value `3`!
  let Sink : V → Prop := fun v => v = r ∨ v = w ∨ v = z ∨ (Od B v ∧ Way G (Od B) r v)
  have hSink_def : ∀ v, Sink v ↔ v = r ∨ v = w ∨ v = z ∨ (Od B v ∧ Way G (Od B) r v) := fun _ => Iff.rfl
  have hSink_r : Sink r := Or.inl rfl
  have hSink_w : Sink w := Or.inr (Or.inl rfl)
  have hSink_z : Sink z := Or.inr (Or.inr (Or.inl rfl))
  have hSink_no_y : ¬ Sink y := by
    rintro (h | h | h | ⟨h,_⟩)
    · exact yr h
    · exact wy_ne h.symm
    · exact zy h.symm
    · unfold Od at h; omega
  have hSink_no_pile : ∀ v, Sink v → B v / 2 = 0 := fun v hv => by
    apply Nat.eq_zero_of_not_pos; intro hp
    rcases hv with rfl | rfl | rfl | ⟨_,wvr⟩
    · omega
    · omega
    · omega
    · exact no_pile_r v (by omega) wvr
  have fl3 : ∃ m : Arcs V, CleanMenger G (fun v => B v / 2) (Od B) Sink 3 m := by
    rcases vertex_menger_supply (G := G) (sup := fun v => B v / 2) (Pass := Od B) (Sink := Sink) 3
      hSink_no_pile with fl | ⟨R,hR0,hRadj,hcut⟩
    · exact clean_menger fl
    · -- Cut `R` with `t + |Q'| ≤ 2` → delete 2 pairs and `Q'` (`≤ 6` pebbles!) → `weigh_cut_loses`!
      let Q' : V → Prop := fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u
      obtain ⟨E1,le1,hm1,hp1,hnR1,_,hmod1,hE01⟩ := delete_pairs_singles (G := G) B R (fun _ => False) 2
        (by omega) (by omega) (fun _ h => h.elim)
      have hcard0 : card G (fun _ : V => False) = 0 := total_zero_of_all_zero fun _ _ => if_neg id
      let E : Board V := fun v => if Q' v then 0 else E1 v
      have hE1_on_Q' : ∀ v, Q' v → E1 v = 1 := fun v hv => by
        have le := hnR1 v hv.1; have em := hmod1 v id; have ov := hv.2.1; unfold Od at ov; omega
      have hmE : mass G E + card G Q' = mass G E1 := by
        unfold mass card; rw [← total_add]
        refine total_congr fun v _ => by
          by_cases qv : Q' v
          · simp [E,qv,hE1_on_Q' v qv]
          · simp [E,qv]
      have hpE : pairSum G E ≤ 3 := by
        have : pairSum G E ≤ pairSum G E1 := total_le_total fun v _ => by unfold E; split <;> omega
        omega
      have hQ'le : card G Q' ≤ 2 := by
        change card G (fun u => ¬ R u ∧ Od B u ∧ ∃ a, R a ∧ G.adj a u) ≤ 2; omega
      have hwin : Solves G E r := up E (by omega)
      have hOutOd : ∀ s, 1 ≤ E s → ¬ R s → Od B s := fun s es nr => by
        have nq : ¬ Q' s := fun h => by simp [E,h] at es
        have e1 : E s = E1 s := if_neg nq
        have le := hnR1 s nr; have em := hmod1 s id; unfold Od; omega
      exfalso
      refine weigh_cut_loses (G := G) (E := E) (R := R) (by simp [E,hE01 r r0])
        (fun h => hR0 r h hSink_r) (fun a h e => hRadj a r h e hSink_r) hpE
        (fun v nr => by unfold E; by_cases h : Q' v; (rw [if_pos h]; omega); (rw [if_neg h]; exact hnR1 v nr)) ?_ ?_ hwin
      · intro a u ha au nu
        by_cases ou : Od B u
        · simp [E,show Q' u from ⟨nu,ou,a,ha,au⟩]
        · by_cases qu : Q' u
          · simp [E,qu]
          · simp only [E,if_neg qu]; have := hnR1 u nu; have := hmod1 u id; unfold Od at ou; omega
      · intro a u ha au nu htop
        have hwu : Way G (Od B) r u := by
          rcases htop with ur | ⟨t,et,nt,ut,wt⟩
          · exact .edge ur
          · exact .step ut (hOutOd t et nt) (wt.mono fun s hs => hOutOd s hs.1 hs.2)
        have nsu : ¬ Sink u := hRadj a u ha au
        by_cases ou : Od B u
        · exact nsu (Or.inr (Or.inr (Or.inr ⟨ou,hwu⟩)))
        · have ur : u ≠ r := fun e => nsu (Or.inl e)
          have uw : u ≠ w := fun e => nsu (Or.inr (Or.inl e))
          have uz : u ≠ z := fun e => nsu (Or.inr (Or.inr (Or.inl e)))
          by_cases uy : u = y
          · exact noy (uy ▸ hwu)
          · exact ou (allOdd u ur uy uw uz)
  obtain ⟨m,M⟩ := fl3
  -- `m` sends flow ONLY into `w` and `z`!
  have zero_oth : ∀ v, Sink v → v ≠ w → v ≠ z → into G m v = 0 := by
    intro v hv vw vz
    apply Nat.eq_zero_of_not_pos; intro pos
    obtain ⟨x,supx,nsx,hx,_⟩ := M.reaches_source pos
    rcases hx with rfl | p
    · exact nsx hv
    · have wxv : Way G (Od B) v x := (M.path_to_way p).mono fun _ h => h.2
      rcases hv with rfl | h | h | ⟨ov,wvr⟩
      · exact no_pile_r x (by omega) wxv
      · exact absurd h vw
      · exact absurd h vz
      · exact no_pile_r x (by omega) ((wxv.append ov wvr).mono fun _ h => h.elim id id)
  have hwz_sum : into G m w + into G m z = 3 := by
    rw [← M.val,← total_ite_eq G.nodup (G.complete w) (into G m w),
        ← total_ite_eq G.nodup (G.complete z) (into G m z),← total_add]
    refine total_congr fun v _ => ?_
    by_cases vw : v = w
    · subst v; simp [hSink_w,zw.symm]
    · by_cases vz : v = z
      · subst v; simp [hSink_z,vw]
      · by_cases sv : Sink v
        · simp [sv,vw,vz,zero_oth v sv vw vz]
        · simp [sv,vw,vz]
  -- Neither `into m w ≥ 3` nor `into m w ≥ 1 ∧ into m z ≥ 2` is possible (else `B` delivers 2)!
  have hnw3 : ¬ 3 ≤ into G m w := fun h => noB (delivers_of_menger_star r0 y0 w0 wy_ne wr yw yr
    (Or.inr ⟨zr,zy,zw,z0,wzr⟩) allOdd hSink_r hSink_w hSink_z hSink_no_y
    (fun v hv vr vw vz => by rcases hv with h | h | h | ⟨_,h⟩; exact absurd h vr; exact absurd h vw; exact absurd h vz; exact h)
    (fun v ov wvr => Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩))) no_pile_r st.near M (Or.inl ⟨h,by omega⟩))
  have hnwz : ¬ (1 ≤ into G m w ∧ 2 ≤ into G m z) := fun ⟨h1,h2⟩ =>
    noB (delivers_of_menger_star r0 y0 w0 wy_ne wr yw yr
      (Or.inr ⟨zr,zy,zw,z0,wzr⟩) allOdd hSink_r hSink_w hSink_z hSink_no_y
      (fun v hv vr vw vz => by rcases hv with h | h | h | ⟨_,h⟩; exact absurd h vr; exact absurd h vw; exact absurd h vz; exact h)
      (fun v ov wvr => Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩))) no_pile_r st.near M (Or.inr (Or.inl ⟨h1,h2,zw,by omega⟩)))
  -- So either `(into m w = 0, into m z = 3)` OR `(into m w = 2, into m z = 1)`!
  -- First rule out the case `2 ≤ B a` (`a` is a `B`-pile, so `D` has 6 pairs all adjacent to `y`):
  by_cases pa : 2 ≤ B a
  · -- Decrement 1 path of `m` to get a flow `m2` of value 2 into `w` or `z`, then use `4` leftover `D`-pairs via `y → w → r`!
    have hD_pairs : pairSum G D = 6 := by
      have eq : halfFloor D = addBoard (halfFloor B) (single a 1) := by
        funext v; simp only [D,halfFloor,addBoard,single]
        by_cases va : v = a
        · subst v; simp; omega
        · simp [va]
      change mass G (halfFloor D) = 6
      rw [eq,mass_add,mass_single]; change pairSum G B + 1 = 6; omega
    have hD_near : ∀ x, 2 ≤ D x → G.adj x y := fun x px => by
      by_cases xa : x = a
      · subst x; exact st.near a pa
      · exact st.near x (by simp [D,addBoard,single,xa] at px; omega)
    have hB_le_D : ∀ v, B v / 2 ≤ D v / 2 := fun v => by simp [D,addBoard,single]; split <;> omega
    -- Extract a 2-unit clean Menger flow `m2` into `w` or `z` by decrementing `m` at `z`.
    -- If `0 < into m2 a`, splicing out the prefix into `a` drops `into m2 a` to `0` and leaves at least 4 unused pairs in `D`.
    have h2 : ∃ (t : V) (m2 : Arcs V), (t = w ∨ t = z) ∧
        CleanMenger G (fun v => B v / 2) (Od B) Sink 2 m2 ∧ into G m2 t = 2 := by
      by_cases hw0 : into G m w = 0
      · obtain ⟨m2,M2,hs2,_⟩ := M.dec_at hSink_z (by omega)
        exact ⟨z,m2,Or.inr rfl,M2,by have := hs2 z hSink_z; simp at this; omega⟩
      · obtain ⟨m2,M2,hs2,_⟩ := M.dec_at hSink_z (by omega)
        exact ⟨w,m2,Or.inl rfl,M2,by have := hs2 w hSink_w; simp [zw.symm] at this; omega⟩
    obtain ⟨t,m2,ht,M2,hit_t⟩ := h2
    have hSink_no_a : ¬ Sink a := fun h => by have := hSink_no_pile a h; omega
    have hSink_t : Sink t := ht.elim (fun e => e ▸ hSink_w) (fun e => e ▸ hSink_z)
    have hm2_other : ∀ v, Sink v → v ≠ w → v ≠ z → into G m2 v = 0 := by
      intro v hv vw vz
      apply Nat.eq_zero_of_not_pos; intro pos
      obtain ⟨x,supx,nsx,hx,_⟩ := M2.reaches_source pos
      rcases hx with rfl | p
      · exact nsx hv
      · have wxv : Way G (Od B) v x := (M2.path_to_way p).mono fun _ h => h.2
        rcases hv with rfl | h | h | ⟨ov,wvr⟩
        · exact no_pile_r x (by omega) wxv
        · exact absurd h vw
        · exact absurd h vz
        · exact no_pile_r x (by omega) ((wxv.append ov wvr).mono fun _ h => h.elim id id)
    -- Reduce `m2` so `into m' a = 0` (if `0 < into m2 a`, subtract a lane `x → a`!)
    have ex_m' : ∃ m' : Arcs V,
        (∀ u v, 0 < m' u v → G.adj u v) ∧ (∀ u, Sink u → ∀ v, m' u v = 0) ∧
        (∀ u, Sink u → u ≠ w → u ≠ z → into G m' u = 0) ∧
        into G m' t = 2 ∧ outOf G m' y = 0 ∧ into G m' y = 0 ∧
        into G m' a = 0 ∧ outOf G m' a ≤ B a / 2 + 1 ∧
        (∀ v, ¬ Sink v → v ≠ a → outOf G m' v ≤ B v / 2 + into G m' v ∧ into G m' v ≤ 1) ∧
        outOf G m' a + total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G m' v - into G m' v else 0) ≤ 2 := by
      have hm2_y : outOf G m2 y = 0 ∧ into G m2 y = 0 := by
        have iy := M2.nopass y hSink_no_y (by unfold Od; omega); have by' := M2.bal y hSink_no_y; exact ⟨by omega,iy⟩
      have hu2 : total G.verts (fun v => if ¬ Sink v then outOf G m2 v - into G m2 v else 0) = 2 := by
        rw [← M2.used_sum]; exact total_congr fun v _ => by by_cases sv : Sink v <;> simp [sv]
      by_cases hia : into G m2 a = 0
      · refine ⟨m2,M2.adj,M2.stop,hm2_other,hit_t,hm2_y.1,hm2_y.2,hia,by have := M2.bal a hSink_no_a; omega,
          fun v hv va => ⟨M2.bal v hv,by by_cases ov : Od B v; exact M2.pass v hv ov; have := M2.nopass v hv ov; omega⟩,?_⟩
        have split_a : outOf G m2 a + total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G m2 v - into G m2 v else 0) =
            total G.verts (fun v => if ¬ Sink v then outOf G m2 v - into G m2 v else 0) := by
          have o := total_ite_eq G.nodup (G.complete a) (outOf G m2 a)
          rw [← o,← total_add]
          refine total_congr fun v _ => by
            by_cases va : v = a
            · subst v; simp [hSink_no_a,hia]
            · by_cases sv : Sink v <;> simp [va,sv]
        omega
      · obtain ⟨x,px,zx⟩ := source_of_into M2.src (by omega : 0 < into G m2 a)
        obtain ⟨l,L,hle⟩ := lane_of_path M2.src M2.adj px
        have ox : 0 < outOf G m2 x := px.out_pos (G := G)
        have nsx : ¬ Sink x := fun h => by rw [no_out (M2.stop x h)] at ox; omega
        have xa : x ≠ a := fun e => PathTo.irrefl M2.src (e ▸ px)
        let m' := minus m2 l
        have hin : ∀ v, into G m' v + into G l v = into G m2 v := into_minus (G := G) hle
        have hout : ∀ v, outOf G m' v + outOf G l v = outOf G m2 v := out_minus (G := G) hle
        have hsink_l : ∀ v, Sink v → outOf G l v = 0 ∧ into G l v = 0 := fun v hv => by
          have o0 : outOf G l v = 0 := no_out fun u => by have := hle v u; have := M2.stop v hv u; omega
          have vx : v ≠ x := fun e => nsx (e ▸ hv)
          have va : v ≠ a := fun e => hSink_no_a (e ▸ hv)
          have lb := L.bal v; rw [o0,if_neg va,if_neg vx] at lb; exact ⟨o0,by omega⟩
        have h_ia : into G m' a = 0 := by
          have hi := hin a; have lb := L.bal a; rw [L.stop,if_pos rfl,if_neg xa.symm] at lb
          have p1 := M2.pass a hSink_no_a (by unfold Od; omega); omega
        have h_oa : outOf G m' a ≤ B a / 2 + 1 := by
          have ho := hout a; have b1 := M2.bal a hSink_no_a
          have p1 := M2.pass a hSink_no_a (by unfold Od; omega); omega
        refine ⟨m',fun u v p => M2.adj u v (by unfold m' minus at p; omega),
          fun u hu v => by have := M2.stop u hu v; unfold m' minus; omega,
          fun u hu uw uz => by have := hm2_other u hu uw uz; have := hin u; omega,
          by have := hin t; have := (hsink_l t hSink_t).2; omega,
          by have := hout y; omega,by have := hin y; omega,h_ia,h_oa,
          fun v hv va => by
            have hi := hin v; have ho := hout v; have lb := L.bal v; rw [if_neg va] at lb
            have b1 := M2.bal v hv
            refine ⟨by omega,by by_cases ov : Od B v; have := M2.pass v hv ov; omega; have := M2.nopass v hv ov; omega⟩,?_⟩
        have eq_s : outOf G m' a + total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G m' v - into G m' v else 0) =
            total G.verts (fun v => if ¬ Sink v then outOf G m2 v - into G m2 v else 0) := by
          have o1 := total_ite_eq G.nodup (G.complete a) (outOf G m' a)
          have o2 := total_ite_eq G.nodup (G.complete a) 1
          have o3 := total_ite_eq G.nodup (G.complete x) 1
          have hstep : total G.verts (fun v => if v = a then outOf G m' a else 0) +
              total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G m' v - into G m' v else 0) +
              total G.verts (fun v => if v = x then 1 else 0) =
              total G.verts (fun v => if ¬ Sink v then outOf G m2 v - into G m2 v else 0) +
              total G.verts (fun v => if v = a then 1 else 0) := by
            rw [← total_add,← total_add,← total_add]
            refine total_congr fun v _ => ?_
            have hi := hin v; have ho := hout v; have lb := L.bal v
            by_cases sv : Sink v
            · have vx : v ≠ x := fun e => nsx (e ▸ sv)
              have va : v ≠ a := fun e => hSink_no_a (e ▸ sv)
              simp [sv,vx,va]
            · by_cases va : v = a
              · subst v; rw [if_pos rfl,if_neg xa.symm,L.stop] at lb
                have p1 := M2.pass a hSink_no_a (by unfold Od; omega)
                have oa_pos : 0 < outOf G m2 a := M2.live a hSink_no_a (by omega)
                have lstop := L.stop
                simp [sv,xa.symm]; omega
              · rw [if_neg va] at lb
                by_cases vx : v = x
                · subst vx; rw [if_pos rfl,L.start] at lb
                  simp [sv,va,zx]; omega
                · rw [if_neg vx] at lb; simp [sv,va,vx]; omega
          rw [o1,o2,o3] at hstep; omega
        omega
    obtain ⟨m',hadj',hstop',hz_oth,hit2',hyo',hyi',hia',hoa',hbal',hused2⟩ := ex_m'
    -- Now pick 4 pairs from `D / 2` minus `m'`!
    let avail : V → Nat := fun v =>
      if v = a then (B a / 2 + 1) - outOf G m' a
      else if ¬ Sink v then B v / 2 - (outOf G m' v - into G m' v) else 0
    have hav_sum : 4 ≤ total G.verts avail := by
      have htot : total G.verts (fun v => if v = a then B a / 2 + 1 else if ¬ Sink v then B v / 2 else 0) = 6 := by
        have o := total_ite_eq G.nodup (G.complete a) 1
        have eq : total G.verts (fun v => if v = a then B a / 2 + 1 else if ¬ Sink v then B v / 2 else 0) =
            pairSum G B + total G.verts (fun v => if v = a then 1 else 0) := by
          unfold pairSum; rw [← total_add]
          refine total_congr fun v _ => ?_
          by_cases va : v = a
          · subst v; simp
          · by_cases sv : Sink v
            · simp [va,sv,hSink_no_pile v sv]
            · simp [va,sv]
        rw [o] at eq; omega
      have hadd : total G.verts avail +
          (outOf G m' a + total G.verts (fun v => if ¬ Sink v ∧ v ≠ a then outOf G m' v - into G m' v else 0)) = 6 := by
        have o := total_ite_eq G.nodup (G.complete a) (outOf G m' a)
        rw [← o,← total_add,← total_add,← htot]
        refine total_congr fun v _ => ?_
        by_cases va : v = a
        · subst v; simp [avail,hSink_no_a]; omega
        · by_cases sv : Sink v
          · simp [avail,va,sv]
          · have := (hbal' v sv va).1; simp [avail,va,sv]; omega
      omega
    obtain ⟨rem,hrem,hrem_sum⟩ := pick_sub avail 4 hav_sum
    have star_adj' : ∀ u v, 0 < starArcs G y rem u v → G.adj u v := by
      intro u v pos; unfold starArcs at pos
      by_cases vy : v = y
      · subst v; rw [if_pos rfl] at pos
        have hr := hrem u; unfold avail at hr
        by_cases ua : u = a
        · subst u; exact st.near a pa
        · rw [if_neg ua] at hr
          by_cases su : Sink u
          · rw [if_neg (Classical.not_not.2 su)] at hr; omega
          · rw [if_pos su] at hr; exact st.near u (by omega)
      · rw [if_neg vy] at pos; omega
    have rem_sink : ∀ v, Sink v → rem v = 0 := fun v sv => by
      have := hrem v; unfold avail at this
      have va : v ≠ a := fun e => hSink_no_a (e ▸ sv)
      simp [va,sv] at this; exact this
    have rem_y : rem y = 0 := by
      have := hrem y; unfold avail at this
      have ya : y ≠ a := fun e => by rw [← e,y0] at pa; omega
      simp [ya,hSink_no_y,y0] at this; exact this
    have hD_val : ∀ v, D v = B v + if v = a then 1 else 0 := fun v => by simp [D,addBoard,single]
    rcases ht with htw | htz
    · subst t
      let f := addArcs (addArcs (addArcs m' (starArcs G y rem)) (arc y w 2)) (arc w r 2)
      refine noD (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
      · intro u v pos; unfold f addArcs at pos
        by_cases h1 : 0 < m' u v; · exact hadj' u v h1
        by_cases h2 : 0 < starArcs G y rem u v; · exact star_adj' u v h2
        by_cases h3 : 0 < arc y w 2 u v; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
        · obtain ⟨e1,e2⟩ := arc_pos (show 0 < arc w r 2 u v by omega); rw [e1,e2]; exact wr
      · intro b; unfold f addArcs arc starArcs
        rw [hstop' r hSink_r b]; simp [rem_sink r hSink_r,yr.symm,wr_ne.symm]
      · simp [f,into_addArcs,into_starArcs,into_arc]; omega
      · intro v vr
        simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc,hD_val]
        by_cases vy : v = y
        · subst v; have ya : y ≠ a := fun e => by rw [← e,y0] at pa; omega
          simp [vr,wy_ne.symm,ya,rem_y,hyo',hyi',hrem_sum]
        by_cases vw : v = w
        · subst v; have wa : w ≠ a := fun e => by rw [← e,w0] at pa; omega
          have ow : outOf G m' w = 0 := no_out (hstop' w hSink_w)
          simp [vr,wy_ne,wa,rem_sink w hSink_w,ow,hit2']
        by_cases vz : v = z
        · subst v; have za : z ≠ a := fun e => by rw [← e,z0] at pa; omega
          have oz : outOf G m' z = 0 := no_out (hstop' z hSink_z)
          simp [vr,vy,vw,za,rem_sink z hSink_z,oz]
        by_cases va : v = a
        · subst v; have hr := hrem a; simp [avail] at hr
          simp [vr,vy,vw,hia']; omega
        · simp only [if_neg vr,if_neg vy,if_neg vw,if_neg va,Nat.add_zero]
          by_cases sv : Sink v
          · have ov : outOf G m' v = 0 := no_out (hstop' v sv)
            rw [ov,rem_sink v sv]; omega
          · have ov := allOdd v vr vy vw vz; unfold Od at ov
            have hr := hrem v; simp [avail,va,sv] at hr
            obtain ⟨b1,b2⟩ := hbal' v sv va; omega
    · subst t
      obtain ⟨lz,Lz⟩ := wzr.keep.lane zr
      have lz_disj : ∀ v, v ≠ z → 0 < outOf G lz v → Sink v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ v ≠ a ∧ Od B v := by
        intro v vz pos
        rcases Lz.on v pos with rfl | ⟨ov,wvr⟩
        · exact absurd rfl vz
        · have vr' : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
          have vy' : v ≠ y := fun e => by unfold Od at ov; rw [e,y0] at ov; omega
          have vw' : v ≠ w := fun e => by unfold Od at ov; rw [e,w0] at ov; omega
          have va' : v ≠ a := fun e => no_a_r (e ▸ wvr)
          exact ⟨Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩)),vr',vy',vw',va',ov⟩
      have lz_r_in : into G lz r = 1 := by have := Lz.bal r; rw [Lz.stop,if_pos rfl,if_neg zr.symm] at this; omega
      have lz_z_out : outOf G lz z = 1 := by have := Lz.bal z; rw [Lz.start,if_pos rfl,if_neg zr] at this; omega
      let f := addArcs (addArcs (addArcs (addArcs m' (starArcs G y rem)) (arc y w 2)) (arc w r 1)) lz
      refine noD (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
      · intro u v pos; unfold f addArcs at pos
        by_cases h1 : 0 < m' u v; · exact hadj' u v h1
        by_cases h2 : 0 < starArcs G y rem u v; · exact star_adj' u v h2
        by_cases h3 : 0 < arc y w 2 u v; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact yw
        by_cases h4 : 0 < arc w r 1 u v; · obtain ⟨e1,e2⟩ := arc_pos h4; rw [e1,e2]; exact wr
        · exact Lz.adj u v (by omega)
      · intro b; unfold f addArcs arc starArcs
        have lrb : lz r b = 0 := by have := le_out (G := G) lz r b; rw [Lz.stop] at this; omega
        rw [hstop' r hSink_r b,lrb]; simp [rem_sink r hSink_r,yr.symm,wr_ne.symm]
      · simp [f,into_addArcs,into_starArcs,into_arc,lz_r_in]; omega
      · intro v vr
        simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc,hD_val]
        by_cases vy : v = y
        · subst v; have ya : y ≠ a := fun e => by rw [← e,y0] at pa; omega
          have olz : outOf G lz y = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj y zy.symm p).2.2.1 rfl
          simp [vr,wy_ne.symm,ya,rem_y,hyo',hyi',hrem_sum,olz]; omega
        by_cases vw : v = w
        · subst v; have wa : w ≠ a := fun e => by rw [← e,w0] at pa; omega
          have ow : outOf G m' w = 0 := no_out (hstop' w hSink_w)
          have olz : outOf G lz w = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj w zw.symm p).2.2.2.1 rfl
          simp [vr,wy_ne,wa,rem_sink w hSink_w,ow,olz]; omega
        by_cases vz : v = z
        · subst v; have za : z ≠ a := fun e => by rw [← e,z0] at pa; omega
          have oz : outOf G m' z = 0 := no_out (hstop' z hSink_z)
          simp [vr,vy,vw,za,rem_sink z hSink_z,oz,hit2',lz_z_out,Lz.start]
        by_cases va : v = a
        · subst v; have hr := hrem a; simp [avail] at hr
          have olz : outOf G lz a = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj a vz p).2.2.2.2.1 rfl
          simp [vr,vy,vw,hia',olz]; omega
        · simp only [if_neg vr,if_neg vy,if_neg vw,if_neg va,Nat.add_zero]
          by_cases ol : 0 < outOf G lz v
          · obtain ⟨sv,_,_,_,_,ov⟩ := lz_disj v vz ol
            have ov0 : outOf G m' v = 0 := no_out (hstop' v sv)
            have lb := Lz.bal v; rw [if_neg vr,if_neg vz] at lb
            have l1 := Lz.one v; unfold Od at ov; rw [ov0,rem_sink v sv]; omega
          · have lz0 : outOf G lz v = 0 := by omega
            by_cases sv : Sink v
            · have ov0 : outOf G m' v = 0 := no_out (hstop' v sv)
              rw [ov0,rem_sink v sv,lz0]; omega
            · have ov := allOdd v vr vy vw vz; unfold Od at ov
              have hr := hrem v; simp [avail,va,sv] at hr
              obtain ⟨b1,b2⟩ := hbal' v sv va; omega
  -- Now `B a = 1`!
  have ba1 : B a = 1 := by omega
  have ar : a ≠ r := fun e => by rw [e,r0] at ba1; omega
  have ay : a ≠ y := fun e => by rw [e,y0] at ba1; omega
  have aw : a ≠ w := fun e => by rw [e,w0] at ba1; omega
  have az : a ≠ z := fun e => by rw [e,z0] at ba1; omega
  -- By 2-connectivity (`IsKConnected G 2`), `a` has an `Od B`-walk to `w` or `z`!
  have ha_exit : Way G (Od B) w a ∨ Way G (Od B) z a := by
    -- In `G - y`, there is a path from `a` to `r`! Take the FIRST vertex off `Od B` on that path!
    have wr_ay := hk.2 [y] (by simp) a r (by simpa using ay) (by simpa using yr.symm)
    have aux : ∀ u w0, WalkAvoid G [y] u w0 → w0 = r → Od B u → u ≠ r → u ≠ y →
        Way G (Od B) r u ∨ Way G (Od B) w u ∨ Way G (Od B) z u := by
      intro u w0 hu
      induction hu with
      | refl _ => intro e _ ur _; exact absurd e ur
      | @step u v w0 _ uv rest ih =>
        intro e ou ur uy
        subst w0
        by_cases vr : v = r
        · exact Or.inl (.edge (vr ▸ uv))
        by_cases vw : v = w
        · exact Or.inr (Or.inl (.edge (vw ▸ uv)))
        by_cases vz : v = z
        · exact Or.inr (Or.inr (.edge (vz ▸ uv)))
        · have vy : v ≠ y := by
            cases rest with
            | refl h => simpa using h
            | step h _ _ => simpa using h
          have ov := allOdd v vr vy vw vz
          rcases ih rfl ov vr vy with q | q | q
          · exact Or.inl (.step uv ov q)
          · exact Or.inr (Or.inl (.step uv ov q))
          · exact Or.inr (Or.inr (.step uv ov q))
    rcases aux a r wr_ay rfl (by unfold Od; omega) ar ay with q | q | q
    · exact absurd q no_a_r
    · exact Or.inl q
    · exact Or.inr q
  -- Now split on the ONLY two possibilities for `(into m w, into m z)`:
  -- (I) `into m w = 0, into m z = 3`, or (II) `into m w = 2, into m z = 1`!
  by_cases hcase1 : into G m w = 0
  · -- POSSIBILITY I: `into m w = 0, into m z = 3`!
    obtain ⟨m2,M2,hs2,_⟩ := M.dec_at hSink_z (by omega)
    have hit_z2 : into G m2 z = 2 := by have := hs2 z hSink_z; simp at this; omega
    by_cases waz : Way G (Od B) z a
    · exact noD (splice_a_into_target r0 y0 w0 z0 yr wr yw wy_ne zr zy zw wzr allOdd f5 st.near
        ba1 no_a_r no_pile_r (Or.inr rfl) hSink_def M2 hit_z2 waz)
    · -- `¬ Way (Od B) z a`, so `Way (Od B) w a`, completely disjoint from `m2` (every `v` of `m2` reaches `z`)!
      have waw : Way G (Od B) w a := ha_exit.resolve_right waz
      obtain ⟨la,La⟩ := waw.rev.keep.rev.lane aw
      -- Every vertex `v` with `0 < outOf la v` reaches `a` along `Od B`, hence `¬ Way (Od B) z v` and `¬ Sink v`!
      have la_disj : ∀ v, 0 < outOf G la v → ¬ Sink v ∧ outOf G m2 v = 0 ∧ into G m2 v = 0 ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ v ≠ z ∧ Od B v := by
        intro v pl
        have hav : v = a ∨ (Od B v ∧ Way G (Od B) a v) := La.on v pl
        have ov : Od B v := hav.elim (fun e => e ▸ (by unfold Od; omega)) (fun h => h.1)
        have vr : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
        have vy : v ≠ y := fun e => by unfold Od at ov; rw [e,y0] at ov; omega
        have vw : v ≠ w := fun e => by unfold Od at ov; rw [e,w0] at ov; omega
        have vz : v ≠ z := fun e => by unfold Od at ov; rw [e,z0] at ov; omega
        have no_vr : ¬ Way G (Od B) r v := fun wvr => by
          rcases hav with rfl | ⟨_,wva⟩
          · exact no_a_r wvr
          · exact no_a_r ((wva.rev.append ov wvr).mono fun _ h => h.elim id id)
        have no_vz : ¬ Way G (Od B) z v := fun wvz => by
          rcases hav with rfl | ⟨_,wva⟩
          · exact waz wvz
          · exact waz ((wva.rev.append ov wvz).mono fun _ h => h.elim id id)
        have nsv : ¬ Sink v := by
          rintro (h | h | h | ⟨_,h⟩)
          · exact vr h
          · exact vw h
          · exact vz h
          · exact no_vr h
        have om2 : outOf G m2 v = 0 := by
          apply Nat.eq_zero_of_not_pos; intro om
          -- Follow a path from `v` in `m2` to `Sink` (using `M2.live` + acyclicity, i.e., `Way` to `z`)!
          have reaches_sink : ∀ n, ∀ u, ¬ Sink u → 0 < outOf G m2 u →
              card G (fun s => PathTo m2 u s) ≤ n →
              ∃ s, Sink s ∧ PathTo m2 u s := by
            intro n
            induction n using Nat.strongRecOn with
            | ind n ih =>
              intro u nsu ou hle_n
              obtain ⟨b,hb⟩ := of_out (G := G) ou
              by_cases sb : Sink b
              · exact ⟨b,sb,.edge hb⟩
              · have ib : 0 < into G m2 b := Nat.lt_of_lt_of_le hb (le_into (G := G) m2 u b)
                have ob : 0 < outOf G m2 b := M2.live b sb ib
                have hlt : card G (fun s => PathTo m2 b s) + 1 ≤ card G (fun s => PathTo m2 u s) :=
                  card_lt (fun s hs => .step hb hs) (.edge hb) (fun h => PathTo.irrefl M2.src h)
                obtain ⟨s,ss,pbs⟩ := ih (card G (fun s => PathTo m2 b s)) (by omega) b sb ob (Nat.le_refl _)
                exact ⟨s,ss,.step hb pbs⟩
          obtain ⟨s,ss,pvs⟩ := reaches_sink (card G (fun s => PathTo m2 v s)) v nsv om (Nat.le_refl _)
          have wvs : Way G (Od B) s v := (M2.path_to_way pvs).mono fun _ h => h.2
          have is0 : 0 < into G m2 s := by
            cases pvs with
            | edge h => exact Nat.lt_of_lt_of_le h (le_into (G := G) m2 _ _)
            | step _ p' =>
              have aux_in : ∀ {x y}, PathTo m2 x y → 0 < into G m2 y := by
                intro x y q; induction q with
                | edge h => exact Nat.lt_of_lt_of_le h (le_into (G := G) m2 _ _)
                | step _ _ ih => exact ih
              exact aux_in p'
          have s_eq_z : s = z := by
            apply Classical.byContradiction; intro sz
            have := hs2 s ss; rw [if_neg sz] at this
            by_cases sw : s = w
            · subst s; rw [hcase1] at this; omega
            · have := zero_oth s ss sw sz; omega
          exact no_vz (s_eq_z ▸ wvs)
        have im2 : into G m2 v = 0 := by
          apply Nat.eq_zero_of_not_pos; intro im; have := M2.live v nsv im; omega
        exact ⟨nsv,om2,im2,vr,vy,vw,vz,ov⟩
      -- Send 2 pairs of `B` via `m2` to `z → r`, 2 pairs of `B` via `y → w`, and `a` via `la` to `w` (`2` on `w → r`)!
      have hused2 := M2.used_sum
      have hsum_av : total G.verts (fun v => if ¬ Sink v then B v / 2 - (outOf G m2 v - into G m2 v) else 0) = 3 := by
        have eq : total G.verts (fun v => if ¬ Sink v then B v / 2 - (outOf G m2 v - into G m2 v) else 0) +
            total G.verts (fun v => if ¬ Sink v then outOf G m2 v - into G m2 v else 0) = 5 := by
          rw [← f5,← total_add]; unfold pairSum
          refine total_congr fun v _ => ?_
          by_cases sv : Sink v
          · simp [sv,hSink_no_pile v sv]
          · have := M2.bal v sv; simp [sv]; omega
        have hu : total G.verts (fun v => if ¬ Sink v then outOf G m2 v - into G m2 v else 0) = 3 - 1 := by
          rw [← hused2]; exact total_congr fun v _ => by by_cases sv : Sink v <;> simp [sv]
        omega
      obtain ⟨rem,hrem,hrem_sum⟩ := pick_sub _ 2 (by rw [hsum_av]; omega)
      obtain ⟨lz,Lz⟩ := wzr.keep.lane zr
      have lz_disj : ∀ v, v ≠ z → 0 < outOf G lz v → Sink v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ v ≠ a ∧ Od B v := by
        intro v vz pos
        rcases Lz.on v pos with rfl | ⟨ov,wvr⟩
        · exact absurd rfl vz
        · have vr' : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
          have vy' : v ≠ y := fun e => by unfold Od at ov; rw [e,y0] at ov; omega
          have vw' : v ≠ w := fun e => by unfold Od at ov; rw [e,w0] at ov; omega
          have va' : v ≠ a := fun e => no_a_r (e ▸ wvr)
          exact ⟨Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩)),vr',vy',vw',va',ov⟩
      have m2_y : outOf G m2 y = 0 ∧ into G m2 y = 0 := by
        have iy := M2.nopass y hSink_no_y (by unfold Od; omega); have by' := M2.bal y hSink_no_y; exact ⟨by omega,iy⟩
      have la_w_in : into G la w = 1 := by have := La.bal w; rw [La.stop,if_pos rfl,if_neg aw.symm] at this; omega
      have la_a_out : outOf G la a = 1 := by have := La.bal a; rw [La.start,if_pos rfl,if_neg aw] at this; omega
      have lz_r_in : into G lz r = 1 := by have := Lz.bal r; rw [Lz.stop,if_pos rfl,if_neg zr.symm] at this; omega
      have lz_z_out : outOf G lz z = 1 := by have := Lz.bal z; rw [Lz.start,if_pos rfl,if_neg zr] at this; omega
      have la_off : ∀ v, (v = r ∨ v = y ∨ v = z) → outOf G la v = 0 ∧ into G la v = 0 := by
        intro v hv
        have o0 : outOf G la v = 0 := by
          apply Nat.eq_zero_of_not_pos; intro p; have d := la_disj v p
          rcases hv with rfl | rfl | rfl
          · exact d.2.2.2.1 rfl
          · exact d.2.2.2.2.1 rfl
          · exact d.2.2.2.2.2.2.1 rfl
        have vw : v ≠ w := by rcases hv with rfl | rfl | rfl; exact wr_ne.symm; exact wy_ne.symm; exact zw
        have va : v ≠ a := by rcases hv with rfl | rfl | rfl; exact ar.symm; exact ay.symm; exact az.symm
        have lb := La.bal v; rw [o0,if_neg vw,if_neg va] at lb; exact ⟨o0,by omega⟩
      have hD_val : ∀ v, D v = B v + if v = a then 1 else 0 := fun v => by simp [D,addBoard,single]
      let f := addArcs (addArcs (addArcs (addArcs (addArcs m2 la) (starArcs G y rem)) (arc y w 1)) (arc w r 1)) lz
      refine noD (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
      · intro u v pos; unfold f addArcs at pos
        by_cases h1 : 0 < m2 u v; · exact M2.adj u v h1
        by_cases h2 : 0 < la u v; · exact La.adj u v h2
        by_cases h3 : 0 < starArcs G y rem u v
        · unfold starArcs at h3; split at h3
          · rename_i e; subst e; have := hrem u; by_cases su : Sink u
            · rw [if_neg (Classical.not_not.2 su)] at this; omega
            · rw [if_pos su] at this; exact st.near u (by omega)
          · omega
        by_cases h4 : 0 < arc y w 1 u v; · obtain ⟨e1,e2⟩ := arc_pos h4; rw [e1,e2]; exact yw
        by_cases h5 : 0 < arc w r 1 u v; · obtain ⟨e1,e2⟩ := arc_pos h5; rw [e1,e2]; exact wr
        · exact Lz.adj u v (by omega)
      · intro b; unfold f addArcs arc starArcs
        have rr : rem r = 0 := by have := hrem r; simp [hSink_r] at this; exact this
        have lab : la r b = 0 := by have := le_out (G := G) la r b; rw [(la_off r (Or.inl rfl)).1] at this; omega
        have lzb : lz r b = 0 := by have := le_out (G := G) lz r b; rw [Lz.stop] at this; omega
        rw [M2.stop r hSink_r b,lab,lzb]; simp [rr,yr.symm,wr_ne.symm]
      · simp [f,into_addArcs,into_starArcs,into_arc,lz_r_in]; omega
      · intro v vr
        simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc,hD_val]
        by_cases vy : v = y
        · subst v; have ry : rem y = 0 := by have := hrem y; simp [hSink_no_y,y0] at this; exact this
          have olz : outOf G lz y = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj y zy.symm p).2.2.1 rfl
          obtain ⟨ola,ila⟩ := la_off y (Or.inr (Or.inl rfl))
          simp [vr,wy_ne.symm,ay.symm,ry,m2_y.1,m2_y.2,ola,ila,hrem_sum,olz]; omega
        by_cases vw : v = w
        · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [hSink_w] at this; exact this
          have ow0 : outOf G m2 w = 0 := no_out (M2.stop w hSink_w)
          have olz : outOf G lz w = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj w zw.symm p).2.2.2.1 rfl
          simp [vr,wy_ne,aw.symm,rw0,ow0,La.stop,la_w_in,olz]; omega
        by_cases vz : v = z
        · subst v; have rz0 : rem z = 0 := by have := hrem z; simp [hSink_z] at this; exact this
          have oz0 : outOf G m2 z = 0 := no_out (M2.stop z hSink_z)
          obtain ⟨ola,ila⟩ := la_off z (Or.inr (Or.inr rfl))
          simp [vr,vy,vw,az.symm,rz0,oz0,ola,ila,hit_z2,lz_z_out,Lz.start]
        by_cases va : v = a
        · subst v; have ra0 : rem a = 0 := by have := hrem a; simp [ba1] at this; exact this
          have olz : outOf G lz a = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj a az p).2.2.2.2.1 rfl
          obtain ⟨_,om2,im2,_,_,_,_,_⟩ := la_disj a (by omega)
          simp [vr,vy,vw,ra0,om2,im2,la_a_out,La.start,olz,ba1]
        · simp only [if_neg vr,if_neg vy,if_neg vw,if_neg va,Nat.add_zero]
          by_cases olz : 0 < outOf G lz v
          · obtain ⟨sv,_,_,_,_,ov⟩ := lz_disj v vz olz
            have ola : outOf G la v = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (la_disj v p).1 sv
            have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
            have o0 : outOf G m2 v = 0 := no_out (M2.stop v sv)
            have lb := Lz.bal v; rw [if_neg vr,if_neg vz] at lb
            have l1 := Lz.one v; unfold Od at ov; rw [o0,ola,r0']; omega
          · have lz0 : outOf G lz v = 0 := by omega
            by_cases ola : 0 < outOf G la v
            · obtain ⟨nsv,om2,im2,_,_,_,_,ov⟩ := la_disj v ola
              have hr := hrem v; rw [if_pos nsv] at hr
              have lb := La.bal v; rw [if_neg vw,if_neg va] at lb
              have l1 := La.one v; unfold Od at ov; omega
            · have la0 : outOf G la v = 0 := by omega
              by_cases sv : Sink v
              · have o0 : outOf G m2 v = 0 := no_out (M2.stop v sv)
                have r0' : rem v = 0 := by have := hrem v; simp [sv] at this; exact this
                rw [o0,la0,r0',lz0]; omega
              · have ov := allOdd v vr vy vw vz; unfold Od at ov
                have hr := hrem v; rw [if_pos sv] at hr
                have bm := M2.bal v sv; have p1 := M2.pass v sv ov; omega
  · -- POSSIBILITY II: `into m w = 2, into m z = 1`!
    have hmw2 : into G m w = 2 := by omega
    have hmz1 : into G m z = 1 := by omega
    obtain ⟨m2,M2,hs2,_⟩ := M.dec_at hSink_z (by omega)
    have hit_w2 : into G m2 w = 2 := by have := hs2 w hSink_w; simp [zw.symm] at this; omega
    by_cases waw : Way G (Od B) w a
    · exact noD (splice_a_into_target r0 y0 w0 z0 yr wr yw wy_ne zr zy zw wzr allOdd f5 st.near
        ba1 no_a_r no_pile_r (Or.inl rfl) hSink_def M2 hit_w2 waw)
    · -- `¬ Way (Od B) w a`, so `Way (Od B) z a`!
      have waz : Way G (Od B) z a := ha_exit.resolve_left waw
      -- Define `Ca`: the `Od B`-component of `a`!
      let Ca : V → Prop := fun v => Od B v ∧ (v = a ∨ Way G (Od B) a v)
      have hCa_a : Ca a := ⟨by unfold Od; omega,Or.inl rfl⟩
      have hCa_closed : ∀ u v, Ca u → G.adj u v → Od B v → Ca v := fun u v ⟨ou,hu⟩ uv ov =>
        ⟨ov,Or.inr (hu.elim (fun e => .edge (e ▸ G.symm uv)) fun wua => .step (G.symm uv) ou wua)⟩
      have hCa_no_r : ∀ u, Ca u → ¬ G.adj u r := fun u ⟨ou,hu⟩ ur =>
        no_a_r (hu.elim (fun e => e ▸ .edge ur) fun wua => (wua.rev.snoc ou ur))
      have hCa_no_w : ∀ u, Ca u → ¬ G.adj u w := fun u ⟨ou,hu⟩ uw =>
        waw (hu.elim (fun e => e ▸ .edge uw) fun wua => (wua.rev.snoc ou uw))
      have hCa_ns : ∀ u, Ca u → ¬ Sink u := fun u hu => by
        rintro (rfl | rfl | rfl | ⟨_,wur⟩)
        · have := hu.1; unfold Od at this; omega
        · have := hu.1; unfold Od at this; omega
        · have := hu.1; unfold Od at this; omega
        · exact no_a_r (hu.2.elim (fun e => e ▸ wur) fun wua => (wua.rev.append hu.1 wur).mono fun _ h => h.elim id id)
      -- First: NO `B`-pile outside `Ca` can reach `z` along `Od B` (else 1 from `x` off `Ca` + 1 from `a` in `Ca` → 2 on `z`, + 4 via `y → w → r`!)
      have no_out_z : ∀ x, 2 ≤ B x → ¬ Ca x → ¬ Way G (Od B) z x := by
        intro x px nca wxz
        have xz : x ≠ z := fun e => by rw [e,z0] at px; omega
        obtain ⟨lx,Lx⟩ := wxz.rev.keep.rev.lane xz
        obtain ⟨la,La⟩ := waz.rev.keep.rev.lane az
        obtain ⟨lz,Lz⟩ := wzr.keep.lane zr
        have avail : 4 ≤ total G.verts (fun v => B v / 2 - if v = x then 1 else 0) := by
          have one := total_ite_eq G.nodup (G.complete x) 1
          have eq : total G.verts (fun v => B v / 2 - if v = x then 1 else 0) + 1 = 5 := by
            rw [← one,← f5,← total_add]; unfold pairSum
            refine total_congr fun v _ => by by_cases vx : v = x <;> simp [vx]; omega
          omega
        obtain ⟨rem,hrem,hrem_sum⟩ := pick_sub _ 4 avail
        -- `la` stays in `Ca`, `lx` stays outside `Ca` (and outside `Sink`), `lz` stays in `Sink`!
        have la_in_Ca : ∀ v, 0 < outOf G la v → Ca v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ v ≠ z := by
          intro v p
          have cv : Ca v := by
            rcases La.on v p with rfl | ⟨ov,wva⟩
            · exact hCa_a
            · exact ⟨ov,Or.inr wva⟩
          have ov := cv.1; unfold Od at ov
          exact ⟨cv,fun e => by rw [e,r0] at ov; omega,fun e => by rw [e,y0] at ov; omega,
            fun e => by rw [e,w0] at ov; omega,fun e => by rw [e,z0] at ov; omega⟩
        have lx_out_Ca : ∀ v, 0 < outOf G lx v → ¬ Ca v ∧ ¬ Sink v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ v ≠ z ∧ Od B v := by
          intro v p
          have hv := Lx.on v p
          have ox : Od B x := allOdd x (fun h => by rw [h,r0] at px; omega)
            (fun h => by rw [h,y0] at px; omega) (fun h => by rw [h,w0] at px; omega) xz
          have ov : Od B v := by rcases hv with rfl | h; exact ox; exact h.1
          have ncv : ¬ Ca v := fun cv => nca (by
            rcases hv with rfl | ⟨_,wvx⟩
            · exact cv
            · have aux : ∀ u, Way G (Od B) x u → Ca u → Ca x := by
                intro u wux; induction wux with
                | @edge u ux => intro cu; exact hCa_closed u x cu ux ox
                | @step u c uc oc _ ih => intro cu; exact ih (hCa_closed u c cu uc oc)
              exact aux v wvx cv)
          have vr : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
          have vy : v ≠ y := fun e => by unfold Od at ov; rw [e,y0] at ov; omega
          have vw : v ≠ w := fun e => by unfold Od at ov; rw [e,w0] at ov; omega
          have vz : v ≠ z := fun e => by unfold Od at ov; rw [e,z0] at ov; omega
          have nsv : ¬ Sink v := by
            rintro (h | h | h | ⟨_,wvr⟩)
            · exact vr h
            · exact vw h
            · exact vz h
            · rcases hv with vx | ⟨_,wvx⟩
              · subst v; exact no_pile_r x px wvr
              · exact no_pile_r x px ((wvx.rev.append ov wvr).mono fun _ (h : _ ∨ _) => h.elim id id)
          exact ⟨ncv,nsv,vr,vy,vw,vz,ov⟩
        have lz_in_S : ∀ v, v ≠ z → 0 < outOf G lz v → Sink v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ v ≠ a ∧ v ≠ x ∧ Od B v := by
          intro v vz p
          rcases Lz.on v p with rfl | ⟨ov,wvr⟩
          · exact absurd rfl vz
          · have vr' : v ≠ r := fun e => by unfold Od at ov; rw [e,r0] at ov; omega
            have vy' : v ≠ y := fun e => by unfold Od at ov; rw [e,y0] at ov; omega
            have vw' : v ≠ w := fun e => by unfold Od at ov; rw [e,w0] at ov; omega
            have va' : v ≠ a := fun e => no_a_r (e ▸ wvr)
            have vx' : v ≠ x := fun e => no_pile_r x px (e ▸ wvr)
            exact ⟨Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩)),vr',vy',vw',va',vx',ov⟩
        have la_z_in : into G la z = 1 := by have := La.bal z; rw [La.stop,if_pos rfl,if_neg az.symm] at this; omega
        have lx_z_in : into G lx z = 1 := by have := Lx.bal z; rw [Lx.stop,if_pos rfl,if_neg xz.symm] at this; omega
        have lz_r_in : into G lz r = 1 := by have := Lz.bal r; rw [Lz.stop,if_pos rfl,if_neg zr.symm] at this; omega
        have lz_z_out : outOf G lz z = 1 := by have := Lz.bal z; rw [Lz.start,if_pos rfl,if_neg zr] at this; omega
        have la_off : ∀ v, (v = r ∨ v = y ∨ v = w) → outOf G la v = 0 ∧ into G la v = 0 := fun v hv => by
          have o0 : outOf G la v = 0 := by
            apply Nat.eq_zero_of_not_pos; intro p; have d := la_in_Ca v p
            rcases hv with rfl | rfl | rfl; exact d.2.1 rfl; exact d.2.2.1 rfl; exact d.2.2.2.1 rfl
          have vz : v ≠ z := by rcases hv with rfl | rfl | rfl; exact zr.symm; exact zy.symm; exact zw.symm
          have va : v ≠ a := by rcases hv with rfl | rfl | rfl; exact ar.symm; exact ay.symm; exact aw.symm
          have lb := La.bal v; rw [o0,if_neg vz,if_neg va] at lb; exact ⟨o0,by omega⟩
        have lx_off : ∀ v, (v = r ∨ v = y ∨ v = w) → outOf G lx v = 0 ∧ into G lx v = 0 := fun v hv => by
          have o0 : outOf G lx v = 0 := by
            apply Nat.eq_zero_of_not_pos; intro p; have d := lx_out_Ca v p
            rcases hv with rfl | rfl | rfl; exact d.2.2.1 rfl; exact d.2.2.2.1 rfl; exact d.2.2.2.2.1 rfl
          have vz : v ≠ z := by rcases hv with rfl | rfl | rfl; exact zr.symm; exact zy.symm; exact zw.symm
          have vx : v ≠ x := by rcases hv with rfl | rfl | rfl <;> (intro e; rw [← e] at px; omega)
          have lb := Lx.bal v; rw [o0,if_neg vz,if_neg vx] at lb; exact ⟨o0,by omega⟩
        have hD_val : ∀ v, D v = B v + if v = a then 1 else 0 := fun v => by simp [D,addBoard,single]
        let f := addArcs (addArcs (addArcs (addArcs (addArcs lx la) (starArcs G y rem)) (arc y w 2)) (arc w r 1)) lz
        refine noD (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
        · intro u v pos; unfold f addArcs at pos
          by_cases h1 : 0 < lx u v; · exact Lx.adj u v h1
          by_cases h2 : 0 < la u v; · exact La.adj u v h2
          by_cases h3 : 0 < starArcs G y rem u v
          · unfold starArcs at h3; split at h3
            · rename_i e; subst e; have := hrem u; exact st.near u (by omega)
            · omega
          by_cases h4 : 0 < arc y w 2 u v; · obtain ⟨e1,e2⟩ := arc_pos h4; rw [e1,e2]; exact yw
          by_cases h5 : 0 < arc w r 1 u v; · obtain ⟨e1,e2⟩ := arc_pos h5; rw [e1,e2]; exact wr
          · exact Lz.adj u v (by omega)
        · intro b; unfold f addArcs arc starArcs
          have rr : rem r = 0 := by have := hrem r; simp [r0] at this; exact this
          have lxb : lx r b = 0 := by have := le_out (G := G) lx r b; rw [(lx_off r (Or.inl rfl)).1] at this; omega
          have lab : la r b = 0 := by have := le_out (G := G) la r b; rw [(la_off r (Or.inl rfl)).1] at this; omega
          have lzb : lz r b = 0 := by have := le_out (G := G) lz r b; rw [Lz.stop] at this; omega
          rw [lxb,lab,lzb]; simp [rr,yr.symm,wr_ne.symm]
        · simp [f,into_addArcs,into_starArcs,into_arc,lz_r_in]; omega
        · intro v vr
          simp only [f,outOf_addArcs,into_addArcs,outOf_starArcs,into_starArcs,out_arc,into_arc,hD_val]
          by_cases vy : v = y
          · subst v; have ry : rem y = 0 := by have := hrem y; simp [y0] at this; exact this
            have olz : outOf G lz y = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_in_S y zy.symm p).2.2.1 rfl
            obtain ⟨ox,ix⟩ := lx_off y (Or.inr (Or.inl rfl)); obtain ⟨oa,ia⟩ := la_off y (Or.inr (Or.inl rfl))
            simp [vr,wy_ne.symm,ay.symm,ry,ox,ix,oa,ia,hrem_sum,olz]; omega
          by_cases vw : v = w
          · subst v; have rw0 : rem w = 0 := by have := hrem w; simp [w0] at this; exact this
            have olz : outOf G lz w = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_in_S w zw.symm p).2.2.2.1 rfl
            obtain ⟨ox,ix⟩ := lx_off w (Or.inr (Or.inr rfl)); obtain ⟨oa,ia⟩ := la_off w (Or.inr (Or.inr rfl))
            simp [vr,wy_ne,aw.symm,rw0,ox,ix,oa,ia,olz]; omega
          by_cases vz : v = z
          · subst v; have rz0 : rem z = 0 := by have := hrem z; simp [z0] at this; exact this
            simp [vr,vy,vw,az.symm,rz0,Lx.stop,lx_z_in,La.stop,la_z_in,lz_z_out,Lz.start]
          · simp only [if_neg vr,if_neg vy,if_neg vw,Nat.add_zero]
            have hr := hrem v
            by_cases va : v = a
            · subst v; have ra0 : rem a = 0 := by simp [ba1] at hr; exact hr
              have olx : outOf G lx a = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lx_out_Ca a p).1 hCa_a
              have olz : outOf G lz a = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_in_S a az p).2.2.2.2.1 rfl
              have oa1 := La.one a; simp [ra0,olx,olz,ba1]; omega
            · rw [if_neg va,Nat.add_zero]
              by_cases vx : v = x
              · subst v; rw [if_pos rfl] at hr
                have ola : outOf G la x = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact nca (la_in_Ca x p).1
                have olz : outOf G lz x = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_in_S x xz p).2.2.2.2.2.1 rfl
                have ox1 := Lx.one x; omega
              · rw [if_neg vx] at hr
                by_cases olz : 0 < outOf G lz v
                · obtain ⟨sv,_,_,_,_,_,ov⟩ := lz_in_S v vz olz
                  have olx : outOf G lx v = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lx_out_Ca v p).2.1 sv
                  have ola : outOf G la v = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact hCa_ns v (la_in_Ca v p).1 sv
                  have r0' : rem v = 0 := by have := hSink_no_pile v sv; omega
                  have lb := Lz.bal v; rw [if_neg vr,if_neg vz] at lb; have l1 := Lz.one v; unfold Od at ov; omega
                · have lz0 : outOf G lz v = 0 := by omega
                  by_cases olx : 0 < outOf G lx v
                  · obtain ⟨ncv,_,_,_,_,_,ov⟩ := lx_out_Ca v olx
                    have ola : outOf G la v = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact ncv (la_in_Ca v p).1
                    have lb := Lx.bal v; rw [if_neg vz,if_neg vx] at lb; have l1 := Lx.one v; unfold Od at ov; omega
                  · have lx0 : outOf G lx v = 0 := by omega
                    by_cases ola : 0 < outOf G la v
                    · have ov := (la_in_Ca v ola).1.1; unfold Od at ov
                      have lb := La.bal v; rw [if_neg vz,if_neg va] at lb; have l1 := La.one v; omega
                    · omega
      -- Now count `K = pairsOn B Ca`!
      let K := total G.verts (fun v => if Ca v then B v / 2 else 0)
      have hU_pairs : K + total G.verts (fun v => if ¬ Ca v then B v / 2 else 0) = 5 := by
        rw [← f5]; unfold pairSum; rw [← total_add]
        refine total_congr fun v _ => by by_cases h : Ca v <;> simp [h]
      -- First: `1 ≤ K` (the 1 path of `m` into `z` MUST start in `Ca` by `no_out_z`!)
      have hK1 : 1 ≤ K := by
        obtain ⟨x,supx,nsx,hx,_⟩ := M.reaches_source (by omega : 0 < into G m z)
        have px : 2 ≤ B x := by omega
        have cx : Ca x := Classical.byContradiction fun nca => by
          rcases hx with rfl | p
          · exact nsx hSink_z
          · exact no_out_z x px nca ((M.path_to_way p).mono fun _ h => h.2)
        have le := le_total_of_mem (f := fun v => if Ca v then B v / 2 else 0) (G.complete x)
        rw [if_pos cx] at le; omega
      -- Second: `2 ≤ 5 - K` (so `K ≤ 3`!), because `m2` delivers 2 to `w` starting outside `Ca`!
      have hK3 : K ≤ 3 := by
        -- No vertex of `Ca` can have positive outOf in `m2` (since every path in `m2` ends at `w`, while `¬ Way (Od B) w a`!)
        have m2_no_Ca : ∀ v, Ca v → outOf G m2 v = 0 := fun v cv => by
          apply Nat.eq_zero_of_not_pos; intro om
          have reaches_sink : ∀ n, ∀ u, ¬ Sink u → 0 < outOf G m2 u →
              card G (fun s => PathTo m2 u s) ≤ n → ∃ s, Sink s ∧ PathTo m2 u s := by
            intro n; induction n using Nat.strongRecOn with
            | ind n ih =>
              intro u nsu ou hle_n
              obtain ⟨b,hb⟩ := of_out (G := G) ou
              by_cases sb : Sink b
              · exact ⟨b,sb,.edge hb⟩
              · have ob := M2.live b sb (Nat.lt_of_lt_of_le hb (le_into (G := G) m2 u b))
                have hlt : card G (fun s => PathTo m2 b s) + 1 ≤ card G (fun s => PathTo m2 u s) :=
                  card_lt (fun s hs => .step hb hs) (.edge hb) (fun h => PathTo.irrefl M2.src h)
                obtain ⟨s,ss,pbs⟩ := ih (card G (fun s => PathTo m2 b s)) (by omega) b sb ob (Nat.le_refl _)
                exact ⟨s,ss,.step hb pbs⟩
          obtain ⟨s,ss,pvs⟩ := reaches_sink (card G (fun s => PathTo m2 v s)) v (hCa_ns v cv) om (Nat.le_refl _)
          have is0 : 0 < into G m2 s := by
            have aux_in : ∀ {x y}, PathTo m2 x y → 0 < into G m2 y := by
              intro x y q; induction q with
              | edge h => exact Nat.lt_of_lt_of_le h (le_into (G := G) m2 _ _)
              | step _ _ ih => exact ih
            exact aux_in pvs
          have s_eq_w : s = w := by
            apply Classical.byContradiction; intro sw
            have := hs2 s ss
            by_cases sz : s = z
            · subst sz; rw [if_pos rfl] at this; omega
            · rw [if_neg sz] at this; have := zero_oth s ss sw sz; omega
          have wvw : Way G (Od B) w v := s_eq_w ▸ ((M2.path_to_way pvs).mono fun _ h => h.2)
          exact waw (cv.2.elim (fun e => e ▸ wvw) fun wva => (wva.rev.append cv.1 wvw).mono fun _ h => h.elim id id)
        have hle : total G.verts (fun v => if ¬ Sink v then outOf G m2 v - into G m2 v else 0) ≤
            total G.verts (fun v => if ¬ Ca v then B v / 2 else 0) :=
          total_le_total fun v _ => by
            by_cases sv : Sink v
            · simp [sv]
            · by_cases cv : Ca v
              · simp [sv,cv,m2_no_Ca v cv]
              · have := M2.bal v sv; simp [sv,cv]; omega
        have hu2 : total G.verts (fun v => if ¬ Sink v then outOf G m2 v - into G m2 v else 0) = 3 - 1 := by
          rw [← M2.used_sum]; exact total_congr fun v _ => by by_cases sv : Sink v <;> simp [sv]
        omega
      -- Third: Max-Flow from `Ca` into `z` is `≤ 1` (else 2 from `Ca` to `z` + `m2` [2 from `U` to `w`] = 2 wins in `B`!)
      let supCa : V → Nat := fun v => if Ca v then B v / 2 else 0
      let PassCa : V → Prop := fun v => Ca v
      rcases vertex_menger_supply (G := G) (sup := supCa) (Pass := PassCa) (Sink := Sink) 2
        (fun v hv => by unfold supCa; by_cases cv : Ca v; (exact absurd hv (hCa_ns v cv)); (simp [cv]))
        with flc | ⟨Ra0,hRa0,hRaAdj,hcutA0⟩
      · obtain ⟨mc,Mc⟩ := clean_menger flc
        have mc_in_Ca : ∀ v, ¬ Ca v → outOf G mc v = 0 ∧ (¬ Sink v → into G mc v = 0) := fun v ncv => by
          by_cases sv : Sink v
          · exact ⟨no_out (Mc.stop v sv),fun h => absurd sv h⟩
          · have i0 := Mc.nopass v sv ncv; have b := Mc.bal v sv; simp [supCa,ncv] at b
            exact ⟨by omega,fun _ => i0⟩
        have m2_out_Ca : ∀ v, Ca v → outOf G m2 v = 0 ∧ into G m2 v = 0 := fun v cv => by
          have o0 : outOf G m2 v = 0 := by
            apply Nat.eq_zero_of_not_pos; intro om
            have reaches_sink : ∀ n, ∀ u, ¬ Sink u → 0 < outOf G m2 u →
                card G (fun s => PathTo m2 u s) ≤ n → ∃ s, Sink s ∧ PathTo m2 u s := by
              intro n; induction n using Nat.strongRecOn with
              | ind n ih =>
                intro u nsu ou hle_n
                obtain ⟨b,hb⟩ := of_out (G := G) ou
                by_cases sb : Sink b
                · exact ⟨b,sb,.edge hb⟩
                · have ob := M2.live b sb (Nat.lt_of_lt_of_le hb (le_into (G := G) m2 u b))
                  have hlt : card G (fun s => PathTo m2 b s) + 1 ≤ card G (fun s => PathTo m2 u s) :=
                    card_lt (fun s hs => .step hb hs) (.edge hb) (fun h => PathTo.irrefl M2.src h)
                  obtain ⟨s,ss,pbs⟩ := ih (card G (fun s => PathTo m2 b s)) (by omega) b sb ob (Nat.le_refl _)
                  exact ⟨s,ss,.step hb pbs⟩
            obtain ⟨s,ss,pvs⟩ := reaches_sink (card G (fun s => PathTo m2 v s)) v (hCa_ns v cv) om (Nat.le_refl _)
            have is0 : 0 < into G m2 s := by
              have aux_in : ∀ {x y}, PathTo m2 x y → 0 < into G m2 y := by
                intro x y q; induction q with
                | edge h => exact Nat.lt_of_lt_of_le h (le_into (G := G) m2 _ _)
                | step _ _ ih => exact ih
              exact aux_in pvs
            have s_eq_w : s = w := by
              apply Classical.byContradiction; intro sw
              have := hs2 s ss
              by_cases sz : s = z
              · subst sz; rw [if_pos rfl] at this; omega
              · rw [if_neg sz] at this; have := zero_oth s ss sw sz; omega
            have wvw : Way G (Od B) w v := s_eq_w ▸ ((M2.path_to_way pvs).mono fun _ h => h.2)
            exact waw (cv.2.elim (fun e => e ▸ wvw) fun wva => (wva.rev.append cv.1 wvw).mono fun _ h => h.elim id id)
          exact ⟨o0,by apply Nat.eq_zero_of_not_pos; intro im; have := M2.live v (hCa_ns v cv) im; omega⟩
        have mc_hit_z : into G mc z = 2 := by
          have z_oth : ∀ v, Sink v → v ≠ z → into G mc v = 0 := fun v sv vz => by
            apply Nat.eq_zero_of_not_pos; intro pos
            obtain ⟨u,hu⟩ := of_into (G := G) pos
            have cu : Ca u := Classical.byContradiction fun nu => by
              have := (mc_in_Ca u nu).1; have := le_out (G := G) mc u v; omega
            have uv := Mc.adj u v hu
            rcases sv with rfl | rfl | h | ⟨ov,wvr⟩
            · exact hCa_no_r u cu uv
            · exact hCa_no_w u cu uv
            · exact vz h
            · exact hCa_ns v (hCa_closed u v cu uv ov) (Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩)))
          rw [← Mc.val,← total_ite_eq G.nodup (G.complete z) (into G mc z)]
          refine total_congr fun v _ => ?_
          by_cases vz : v = z
          · subst v; simp [hSink_z]
          · by_cases sv : Sink v
            · simp [sv,vz,z_oth v sv vz]
            · simp [sv,vz]
        obtain ⟨lz,Lz⟩ := wzr.keep.lane zr
        have lz_disj : ∀ v, v ≠ z → 0 < outOf G lz v → Sink v ∧ v ≠ r ∧ v ≠ y ∧ v ≠ w ∧ Od B v := by
          intro v vz pos
          rcases Lz.on v pos with rfl | ⟨ov,wvr⟩
          · exact absurd rfl vz
          · exact ⟨Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩)),fun e => by unfold Od at ov; rw [e,r0] at ov; omega,
              fun e => by unfold Od at ov; rw [e,y0] at ov; omega,fun e => by unfold Od at ov; rw [e,w0] at ov; omega,ov⟩
        have lz_r_in : into G lz r = 1 := by have := Lz.bal r; rw [Lz.stop,if_pos rfl,if_neg zr.symm] at this; omega
        have lz_z_out : outOf G lz z = 1 := by have := Lz.bal z; rw [Lz.start,if_pos rfl,if_neg zr] at this; omega
        let f := addArcs (addArcs (addArcs m2 mc) (arc w r 1)) lz
        refine noB (delivers_of_flowK (m := f) ⟨?_,?_,?_,?_⟩)
        · intro u v pos; unfold f addArcs at pos
          by_cases h1 : 0 < m2 u v; · exact M2.adj u v h1
          by_cases h2 : 0 < mc u v; · exact Mc.adj u v h2
          by_cases h3 : 0 < arc w r 1 u v; · obtain ⟨e1,e2⟩ := arc_pos h3; rw [e1,e2]; exact wr
          · exact Lz.adj u v (by omega)
        · intro b; unfold f addArcs arc
          have lzb : lz r b = 0 := by have := le_out (G := G) lz r b; rw [Lz.stop] at this; omega
          rw [M2.stop r hSink_r b,Mc.stop r hSink_r b,if_neg (fun h => wr_ne h.1.symm),lzb]
        · simp [f,into_addArcs,into_arc,lz_r_in]; omega
        · intro v vr
          simp only [f,outOf_addArcs,into_addArcs,out_arc,into_arc]
          by_cases vw : v = w
          · subst v; have om2 : outOf G m2 w = 0 := no_out (M2.stop w hSink_w)
            have omc : outOf G mc w = 0 := no_out (Mc.stop w hSink_w)
            have olz : outOf G lz w = 0 := by apply Nat.eq_zero_of_not_pos; intro p; exact (lz_disj w zw.symm p).2.2.2.1 rfl
            simp [vr,om2,omc,olz,hit_w2]; omega
          by_cases vz : v = z
          · subst v; have om2 : outOf G m2 z = 0 := no_out (M2.stop z hSink_z)
            have omc : outOf G mc z = 0 := no_out (Mc.stop z hSink_z)
            simp [vr,vw,om2,omc,mc_hit_z,lz_z_out,Lz.start]; omega
          · simp only [if_neg vr,if_neg vw,Nat.add_zero]
            by_cases olz : 0 < outOf G lz v
            · obtain ⟨sv,_,_,_,ov⟩ := lz_disj v vz olz
              have om2 : outOf G m2 v = 0 := no_out (M2.stop v sv)
              have omc : outOf G mc v = 0 := no_out (Mc.stop v sv)
              have lb := Lz.bal v; rw [if_neg vr,if_neg vz] at lb
              have l1 := Lz.one v; unfold Od at ov; omega
            · have lz0 : outOf G lz v = 0 := by omega
              by_cases sv : Sink v
              · have om2 : outOf G m2 v = 0 := no_out (M2.stop v sv)
                have omc : outOf G mc v = 0 := no_out (Mc.stop v sv)
                rw [om2,omc,lz0]; omega
              · by_cases cv : Ca v
                · obtain ⟨o2,i2⟩ := m2_out_Ca v cv
                  have bm := Mc.bal v sv; simp [supCa,cv] at bm
                  have p1 := Mc.pass v sv cv; have ov := cv.1; unfold Od at ov; omega
                · obtain ⟨oc,ic⟩ := mc_in_Ca v cv
                  have bm := M2.bal v sv
                  by_cases ov : Od B v
                  · have p1 := M2.pass v sv ov; unfold Od at ov; omega
                  · have p0 := M2.nopass v sv ov; omega
      -- Restrict `Ra := Ra0 ∩ Ca`!
      let Ra : V → Prop := fun v => Ra0 v ∧ Ca v
      have hcutA : total G.verts (fun v => if ¬ Ra v then supCa v else 0) +
          card G (fun u => ¬ Ra u ∧ Ca u ∧ ∃ a, Ra a ∧ G.adj a u) ≤ 1 := by
        have l1 : total G.verts (fun v => if ¬ Ra v then supCa v else 0) ≤
            total G.verts (fun v => if ¬ Ra0 v then supCa v else 0) :=
          total_le_total fun v _ => by
            by_cases cv : Ca v
            · by_cases r0' : Ra0 v <;> simp [Ra,cv,r0']
            · simp [supCa,cv]
        have l2 : card G (fun u => ¬ Ra u ∧ Ca u ∧ ∃ a, Ra a ∧ G.adj a u) ≤
            card G (fun u => ¬ Ra0 u ∧ PassCa u ∧ ∃ a, Ra0 a ∧ G.adj a u) := by
          unfold card; refine total_le_total fun u _ => ?_
          by_cases h : ¬ Ra u ∧ Ca u ∧ ∃ a, Ra a ∧ G.adj a u
          · obtain ⟨nru,cu,a,⟨ra0,ca⟩,au⟩ := h
            have nr0 : ¬ Ra0 u := fun r => nru ⟨r,cu⟩
            rw [if_pos ⟨nru,cu,a,⟨ra0,ca⟩,au⟩,if_pos ⟨nr0,cu,a,ra0,au⟩]; exact Nat.le_refl 1
          · rw [if_neg h]; omega
        have e0 : total G.verts (fun v => if ¬ Ra0 v then supCa v else 0) =
            total G.verts (fun v => @ite _ (¬ Ra0 v) (Classical.propDecidable _) (supCa v) 0) :=
          total_congr fun v _ => by by_cases h : Ra0 v <;> simp [h]
        omega
      -- Finish all three cases `K = 1, 2, 3`.
      by_cases hK_eq1 : K = 1
      · -- `K = 1`: apply `vertex_menger_supply` to `U = ¬ Ca` into `Sink` with `k = 3`!
        let supU : V → Nat := fun v => if ¬ Ca v then B v / 2 else 0
        let PassU : V → Prop := fun v => Od B v ∧ ¬ Ca v
        rcases vertex_menger_supply (G := G) (sup := supU) (Pass := PassU) (Sink := Sink) 3
          (fun v hv => by unfold supU; simp [hSink_no_pile v hv]) with flu | ⟨Ru0,hRu0,hRuAdj,hcutU0⟩
        · -- Flow of value 3 from `U` into `Sink`: EVERY path ends at `w` (by `no_out_z`!), so `3` into `w` + `2` via `y → w` = 2 wins in `B`!
          obtain ⟨mu,Mu⟩ := clean_menger flu
          have hit_w3 : into G mu w = 3 := by
            have z_oth : ∀ v, Sink v → v ≠ w → into G mu v = 0 := fun v sv vw => by
              apply Nat.eq_zero_of_not_pos; intro pos
              obtain ⟨x,supx,nsx,hx,_⟩ := Mu.reaches_source pos
              have ncx : ¬ Ca x := by unfold supU at supx; by_cases h : Ca x <;> simp [h] at supx; exact h
              have px : 2 ≤ B x := by unfold supU at supx; simp [ncx] at supx; omega
              rcases hx with rfl | p
              · exact nsx sv
              · have wxv : Way G (Od B) v x := (Mu.path_to_way p).mono fun _ h => h.2.1
                rcases sv with rfl | h | rfl | ⟨ov,wvr⟩
                · exact no_pile_r x px wxv
                · exact vw h
                · exact no_out_z x px ncx wxv
                · exact no_pile_r x px ((wxv.append ov wvr).mono fun _ h => h.elim id id)
            rw [← Mu.val,← total_ite_eq G.nodup (G.complete w) (into G mu w)]
            refine total_congr fun v _ => ?_
            by_cases vw : v = w
            · subst v; simp [hSink_w]
            · by_cases sv : Sink v
              · simp [sv,vw,z_oth v sv vw]
              · simp [sv,vw]
          have M_lift : CleanMenger G (fun v => B v / 2) (Od B) Sink 3 mu :=
            ⟨Mu.adj,Mu.stop,Mu.val,fun v hv => by have := Mu.bal v hv; unfold supU at this; split at this <;> omega,
             fun v hv ov => by
               by_cases cv : Ca v
               · have := Mu.nopass v hv (fun h => h.2 cv); omega
               · exact Mu.pass v hv ⟨ov,cv⟩,
             fun v hv nov => Mu.nopass v hv (fun h => nov h.1),Mu.src,Mu.live⟩
          exact noB (delivers_of_menger_star r0 y0 w0 wy_ne wr yw yr
            (Or.inr ⟨zr,zy,zw,z0,wzr⟩) allOdd hSink_r hSink_w hSink_z hSink_no_y
            (fun v hv vr vw vz => by rcases hv with h | h | h | ⟨_,h⟩; exact absurd h vr; exact absurd h vw; exact absurd h vz; exact h)
            (fun v ov wvr => Or.inr (Or.inr (Or.inr ⟨ov,wvr⟩))) no_pile_r st.near M_lift (Or.inl ⟨by omega,by omega⟩))
        · -- Cut `Ru := Ru0 ∩ ¬ Ca` with `tU + |QU| ≤ 2`: delete `tU + K` pairs outside `Ru` (at most 3 pairs)
          -- Check carefully: `tU = pairs(U \ Ru)`, `K = 1 = pairs(Ca)`, so `pairs(V \ Ru) = tU + 1`!
          -- Case `tU ≤ 1`: `pairs(V \ Ru) = tU + 1 ≤ 2`, and `|QU| ≤ 2 - tU ≤ 2`!
          --   Delete `2` pairs (`tU + 1` outside `Ru`, `1 - tU` inside `Ru`) and `QU` (`≤ 2` singles):
          --   Total deleted = `4 + |QU| ≤ 6` pebbles! Leaving `3` pairs ALL inside `Ru`, `QU` emptied → `weigh_cut_loses`!
          -- Case `tU = 2`: `|QU| = 0`! `pairs(V \ Ru) = 3`!
          --   Delete `3` pairs (`tU + 1 = 3` outside `Ru`, `0` inside `Ru`, `0` singles = `6` pebbles!)
          --   Leaving `2 ≤ 3` pairs ALL inside `Ru`, `QU = ∅` → `weigh_cut_loses`!
          -- Cleanly use `Ru' := fun v => Ru0 v ∧ Od B v ∧ ¬ Ca v` right below!
          let Ru' : V → Prop := fun v => Ru0 v ∧ Od B v ∧ ¬ Ca v
          let Qu' : V → Prop := fun u => ¬ Ru' u ∧ Od B u ∧ ∃ a, Ru' a ∧ G.adj a u
          have hQu'_le : card G Qu' ≤ card G (fun u => ¬ Ru0 u ∧ PassU u ∧ ∃ a, Ru0 a ∧ G.adj a u) := by
            unfold card; refine total_le_total fun u _ => ?_
            by_cases h : Qu' u
            · obtain ⟨nru,ou,a,⟨ra0,oa,nca⟩,au⟩ := h
              have ncu : ¬ Ca u := fun cu => nca (hCa_closed u a cu (G.symm au) oa)
              have nr0 : ¬ Ru0 u := fun r => nru ⟨r,ou,ncu⟩
              rw [if_pos ⟨nru,ou,a,⟨ra0,oa,nca⟩,au⟩,if_pos ⟨nr0,⟨ou,ncu⟩,a,ra0,au⟩]; exact Nat.le_refl 1
            · rw [if_neg h]; omega
          have htU_eq : total G.verts (fun v => if ¬ Ru' v then B v / 2 else 0) =
              total G.verts (fun v => if ¬ Ru0 v then supU v else 0) + 1 := by
            rw [← hK_eq1]; unfold K supU; rw [← total_add]
            refine total_congr fun v _ => ?_
            by_cases cv : Ca v
            · have nru : ¬ Ru' v := fun h => h.2.2 cv
              simp [cv,nru]
            · by_cases r0' : Ru0 v
              · by_cases ov : Od B v
                · simp [Ru',cv,r0',ov]
                · have bp0 : B v / 2 = 0 := by
                    by_cases vr : v = r; · rw [vr,r0]
                    by_cases vy : v = y; · rw [vy,y0]
                    by_cases vw : v = w; · rw [vw,w0]
                    by_cases vz : v = z; · rw [vz,z0]
                    exact absurd (allOdd v vr vy vw vz) ov
                  simp [Ru',cv,r0',ov,bp0]
              · simp [Ru',cv,r0']
          have eU0 : total G.verts (fun v => if ¬ Ru0 v then supU v else 0) =
              total G.verts (fun v => @ite _ (¬ Ru0 v) (Classical.propDecidable _) (supU v) 0) :=
            total_congr fun v _ => by by_cases h : Ru0 v <;> simp [h]
          let kdrop := max 2 (total G.verts (fun v => if ¬ Ru' v then B v / 2 else 0))
          have hk_bound : 2 * kdrop + card G Qu' ≤ 6 := by omega
          obtain ⟨E1,le1,hm1,hp1,hnR1,_,hmod1,hE01⟩ := delete_pairs_singles (G := G) B Ru' (fun _ => False) kdrop
            (Nat.le_trans (Nat.le_of_eq (total_congr (g := fun v => if ¬ Ru' v then B v / 2 else 0) fun v _ => by by_cases h : Ru' v <;> simp [h])) (by omega))
            (by omega) (fun _ h => h.elim)
          have hcard0 : card G (fun _ : V => False) = 0 := total_zero_of_all_zero fun _ _ => if_neg id
          let E : Board V := fun v => if Qu' v then 0 else E1 v
          have hE1_on_Q' : ∀ v, Qu' v → E1 v = 1 := fun v hv => by
            have le := hnR1 v hv.1; have em := hmod1 v id; have ov := hv.2.1; unfold Od at ov; omega
          have hmE : mass G E + card G Qu' = mass G E1 := by
            unfold mass card; rw [← total_add]
            refine total_congr fun v _ => by
              by_cases qv : Qu' v
              · simp [E,qv,hE1_on_Q' v qv]
              · simp [E,qv]
          have hpE : pairSum G E ≤ 3 := by
            have : pairSum G E ≤ pairSum G E1 := total_le_total fun v _ => by unfold E; split <;> omega
            omega
          have hwin : Solves G E r := up E (by omega)
          have hOutOd : ∀ s, 1 ≤ E s → ¬ Ru' s → Od B s := fun s es nr => by
            have nq : ¬ Qu' s := fun h => by simp [E,h] at es
            have e1 : E s = E1 s := if_neg nq
            have le := hnR1 s nr; have em := hmod1 s id; unfold Od; omega
          refine weigh_cut_loses (G := G) (E := E) (R := Ru') (by simp [E,hE01 r r0])
            (fun h => hRu0 r h.1 hSink_r) (fun a h e => hRuAdj a r h.1 e hSink_r) hpE
            (fun v nr => by unfold E; by_cases h : Qu' v; (rw [if_pos h]; omega); (rw [if_neg h]; exact hnR1 v nr)) ?_ ?_ hwin
          · intro a u ha au nu
            by_cases ou : Od B u
            · simp [E,show Qu' u from ⟨nu,ou,a,ha,au⟩]
            · by_cases qu : Qu' u
              · simp [E,qu]
              · simp only [E,if_neg qu]; have := hnR1 u nu; have := hmod1 u id; unfold Od at ou; omega
          · intro a u ha au nu htop
            have hwu : Way G (Od B) r u := by
              rcases htop with ur | ⟨t,et,nt,ut,wt⟩
              · exact .edge ur
              · exact .step ut (hOutOd t et nt) (wt.mono fun s hs => hOutOd s hs.1 hs.2)
            have nsu : ¬ Sink u := hRuAdj a u ha.1 au
            by_cases ou : Od B u
            · exact nsu (Or.inr (Or.inr (Or.inr ⟨ou,hwu⟩)))
            · have ur : u ≠ r := fun e => nsu (Or.inl e)
              have uw : u ≠ w := fun e => nsu (Or.inr (Or.inl e))
              have uz : u ≠ z := fun e => nsu (Or.inr (Or.inr (Or.inl e)))
              by_cases uy : u = y
              · exact noy (uy ▸ hwu)
              · exact ou (allOdd u ur uy uw uz)
      · by_cases hK_eq2 : K = 2
        · -- `K = 2` (`pairs(¬ Ca) = 3`): delete ALL `3` pairs outside `Ca` (`6` pebbles, `0` singles!)
          -- In `Ra ⊆ Ca`, `tA + |QA| ≤ 1`:
          --   - If `tA = 0` and `|QA| = 0`: `Ra` has no odd boundary, `∂Ra ⊆ {y}` (`Ra` can't touch `w, z, r`!), so `weigh_cut_loses`!
          --   - If `tA = 0` and `|QA| = 1` (say `QA = {q0}`): `∂Ra ⊆ {y, q0}` → `two_pairs_behind_zero_one` (`4 ≤ 2 + 1 = 3`)!
          --   - If `tA = 1` and `|QA| = 0`: `Ra` is a proper subset of `Ca` with `∂Ra ∩ Ca = ∅` — impossible since `Ca` is connected!
          have htA0 : total G.verts (fun v => if ¬ Ra v then supCa v else 0) = 0 := by
            apply Nat.eq_zero_of_not_pos; intro hpos
            have hqa0 : card G (fun u => ¬ Ra u ∧ Ca u ∧ ∃ a, Ra a ∧ G.adj a u) = 0 := by omega
            -- Every `v ∈ Ca` is connected to `a` in `Ca`, so `Ra` must be `∅` or `Ca`!
            have hstep : ∀ u v, Ca u → Ca v → G.adj u v → Ra u → Ra v := fun u v cu cv uv ru => by
              apply Classical.byContradiction; intro nrv
              have le : 1 ≤ card G (fun x => ¬ Ra x ∧ Ca x ∧ ∃ b, Ra b ∧ G.adj b x) := by
                unfold card; refine Nat.le_trans ?_ (le_total_of_mem (G.complete v))
                rw [if_pos ⟨nrv,cv,u,ru,uv⟩]; exact Nat.le_refl 1
              omega
            have hconn : ∀ u v, Ca u → Ca v → Ra u → Ra v := by
              -- Both `u` and `v` reach `a` in `Ca`! Actually prove `Ra a ↔ Ra u` for all `u ∈ Ca`:
              have to_a : ∀ u, Ca u → (Ra u ↔ Ra a) := by
                intro u ⟨ou,hu⟩
                rcases hu with rfl | wua
                · exact Iff.rfl
                · -- Induction along `wua : Way G (Od B) a u`
                  have aux : ∀ s, Way G (Od B) a s → Ca s → (Ra s ↔ Ra a) := by
                    intro s wsa
                    induction wsa with
                    | @edge s sa =>
                      intro cs
                      exact ⟨fun rs => hstep s a cs hCa_a sa rs,fun ra => hstep a s hCa_a cs (G.symm sa) ra⟩
                    | @step s t st ot wta ih =>
                      intro cs
                      have ct : Ca t := hCa_closed s t cs st ot
                      have h1 := ih ct
                      exact ⟨fun rs => h1.1 (hstep s t cs ct st rs),fun ra => hstep t s ct cs (G.symm st) (h1.2 ra)⟩
                  exact aux u wua ⟨ou,Or.inr wua⟩
              intro u v cu cv ru; exact (to_a v cv).2 ((to_a u cu).1 ru)
            by_cases exRa : ∃ u, Ra u
            · obtain ⟨u,ru⟩ := exRa
              have hall : ∀ v, Ca v → Ra v := fun v cv => hconn u v ru.2 cv ru
              have z : total G.verts (fun v => if ¬ Ra v then supCa v else 0) = 0 :=
                total_zero_of_all_zero fun v _ => by
                  by_cases cv : Ca v
                  · simp [hall v cv]
                  · simp [supCa,cv]
              omega
            · have eqK : total G.verts (fun v => if ¬ Ra v then supCa v else 0) = K :=
                total_congr fun v _ => by
                  have nr : ¬ Ra v := fun h => exRa ⟨v,h⟩
                  simp [nr,supCa]
              omega
          -- So `tA = 0` and `|QA| ≤ 1`! Delete all 3 pairs outside `Ra` (`6` pebbles, `0` singles)!
          have hpair_out : total G.verts (fun v => if ¬ Ra v then B v / 2 else 0) = 3 := by
            have eq : total G.verts (fun v => if ¬ Ra v then B v / 2 else 0) =
                total G.verts (fun v => if ¬ Ra v then supCa v else 0) +
                total G.verts (fun v => if ¬ Ca v then B v / 2 else 0) := by
              rw [← total_add]
              refine total_congr fun v _ => by
                by_cases cv : Ca v
                · by_cases rv : Ra v <;> simp [cv,rv,supCa]
                · have nrv : ¬ Ra v := fun h => cv h.2
                  simp [cv,nrv,supCa]
            omega
          obtain ⟨E,leEB,hmE,hpE,hnR,_,hEmod,hE0⟩ := delete_pairs_singles (G := G) B Ra (fun _ => False) 3
            (Nat.le_trans (Nat.le_of_eq (total_congr (g := fun v => if ¬ Ra v then B v / 2 else 0) fun v _ => by by_cases h : Ra v <;> simp [h])) (by omega))
            (by omega) (fun _ h => h.elim)
          have hcard0 : card G (fun _ : V => False) = 0 := total_zero_of_all_zero fun _ _ => if_neg id
          have hwin : Solves G E r := up E (by omega)
          have hRa_nr : ¬ Ra r := fun h => hRa0 r h.1 hSink_r
          have hRa_adjr : ∀ u, Ra u → ¬ G.adj u r := fun u h => hCa_no_r u h.2
          have hOutOd : ∀ s, 1 ≤ E s → ¬ Ra s → Od B s := fun s es nr => by
            have le := hnR s nr; have em := hEmod s id; unfold Od; omega
          by_cases exQ : ∃ q0, ¬ Ra q0 ∧ Ca q0 ∧ ∃ a, Ra a ∧ G.adj a q0
          · obtain ⟨q0,nq0,cq0,a0,ra0,a0q0⟩ := exQ
            have uniq_q0 : ∀ u, ¬ Ra u → Ca u → (∃ a, Ra a ∧ G.adj a u) → u = q0 := fun u nu cu exu => by
              apply Classical.byContradiction; intro uq
              have le2 : total G.verts (fun v => (if v = q0 then 1 else 0) + (if v = u then 1 else 0)) ≤
                  card G (fun v => ¬ Ra v ∧ Ca v ∧ ∃ a, Ra a ∧ G.adj a v) := by
                unfold card; refine total_le_total fun v _ => ?_
                by_cases vq : v = q0
                · subst v; simp [Ne.symm uq,nq0,cq0,show ∃ a, Ra a ∧ G.adj a q0 from ⟨a0,ra0,a0q0⟩]
                · by_cases vu : v = u
                  · subst v; simp [vq,nu,cu,exu]
                  · simp [vq,vu]
              rw [total_add,total_ite_eq G.nodup (G.complete q0) 1,total_ite_eq G.nodup (G.complete u) 1] at le2
              omega
            have q0r : q0 ≠ r := fun e => by have := cq0.1; unfold Od at this; rw [e,r0] at this; omega
            refine two_pairs_behind_zero_one (G := G) (E := E) (R := Ra) (y := y) (q := q0)
              (hE0 r r0) yr q0r hRa_nr hRa_adjr (by omega) hnR (hE0 y y0)
              (fun h => by have := h.2.1; unfold Od at this; omega) nq0 ?_ ?_ ?_ hwin
            · intro a u ha au nu
              by_cases ou : Od B u
              · exact Or.inr (uniq_q0 u nu (hCa_closed a u ha.2 au ou) ⟨a,ha,au⟩)
              · have ur : u ≠ r := fun e => hRa_adjr a ha (e ▸ au)
                have uw : u ≠ w := fun e => hCa_no_w a ha.2 (e ▸ au)
                have uz : u ≠ z := fun e => hRaAdj a u ha.1 au (e ▸ hSink_z)
                by_cases uy : u = y
                · exact Or.inl uy
                · exact absurd (allOdd u ur uy uw uz) ou
            · rintro (hyr | ⟨t,et,nt,_,yt,wt⟩)
              · exact noy (.edge hyr)
              · exact noy (.step yt (hOutOd t et nt) (wt.mono fun s hs => hOutOd s hs.1 hs.2.1))
            · rintro (hqr | ⟨t,et,nt,_,qt,wt⟩)
              · exact hCa_no_r q0 cq0 hqr
              · exact hCa_ns q0 cq0 (Or.inr (Or.inr (Or.inr ⟨cq0.1,.step qt (hOutOd t et nt) (wt.mono fun s hs => hOutOd s hs.1 hs.2.1)⟩)))
          · -- No `q0` at all → `∂Ra ⊆ {y}` → `weigh_cut_loses`!
            refine weigh_cut_loses (G := G) (E := E) (R := Ra) (hE0 r r0) hRa_nr hRa_adjr (by omega) hnR ?_ ?_ hwin
            · intro a u ha au nu
              by_cases ou : Od B u
              · exact absurd ⟨u,nu,hCa_closed a u ha.2 au ou,a,ha,au⟩ exQ
              · have := hnR u nu; have := hEmod u id; unfold Od at ou; omega
            · intro a u ha au nu htop
              have hwu : Way G (Od B) r u := by
                rcases htop with ur | ⟨t,et,nt,ut,wt⟩
                · exact .edge ur
                · exact .step ut (hOutOd t et nt) (wt.mono fun s hs => hOutOd s hs.1 hs.2)
              by_cases ou : Od B u
              · exact absurd ⟨u,nu,hCa_closed a u ha.2 au ou,a,ha,au⟩ exQ
              · have ur : u ≠ r := fun e => hRa_adjr a ha (e ▸ au)
                have uw : u ≠ w := fun e => hCa_no_w a ha.2 (e ▸ au)
                have uz : u ≠ z := fun e => hRaAdj a u ha.1 au (e ▸ hSink_z)
                by_cases uy : u = y
                · exact noy (uy ▸ hwu)
                · exact ou (allOdd u ur uy uw uz)
        · -- `K = 3` (`pairs(¬ Ca) = 2`): delete `2` pairs outside `Ca` + `tA` pairs in `Ca \ Ra` + `QA` (`≤ 5` pebbles!) → `weigh_cut_loses`!
          have hK_eq3 : K = 3 := by omega
          let Qa : V → Prop := fun u => ¬ Ra u ∧ Ca u ∧ ∃ a, Ra a ∧ G.adj a u
          have hpair_out : total G.verts (fun v => if ¬ Ra v then B v / 2 else 0) =
              total G.verts (fun v => if ¬ Ra v then supCa v else 0) + 2 := by
            have eq : total G.verts (fun v => if ¬ Ra v then B v / 2 else 0) =
                total G.verts (fun v => if ¬ Ra v then supCa v else 0) +
                total G.verts (fun v => if ¬ Ca v then B v / 2 else 0) := by
              rw [← total_add]
              refine total_congr fun v _ => by
                by_cases cv : Ca v
                · by_cases rv : Ra v <;> simp [cv,rv,supCa]
                · have nrv : ¬ Ra v := fun h => cv h.2
                  simp [cv,nrv,supCa]
            omega
          let kdrop := total G.verts (fun v => if ¬ Ra v then B v / 2 else 0)
          have hQa_eq : card G Qa = card G (fun u => ¬ Ra u ∧ Ca u ∧ ∃ a, Ra a ∧ G.adj a u) := rfl
          have hk_bound : 2 * kdrop + card G Qa ≤ 6 := by omega
          obtain ⟨E1,le1,hm1,hp1,hnR1,_,hmod1,hE01⟩ := delete_pairs_singles (G := G) B Ra (fun _ => False) kdrop
            (Nat.le_trans (Nat.le_of_eq (total_congr fun v _ => by by_cases h : Ra v <;> simp [h])) (Nat.le_refl _))
            (by omega) (fun _ h => h.elim)
          have hcard0 : card G (fun _ : V => False) = 0 := total_zero_of_all_zero fun _ _ => if_neg id
          let E : Board V := fun v => if Qa v then 0 else E1 v
          have hE1_on_Qa : ∀ v, Qa v → E1 v = 1 := fun v hv => by
            have le := hnR1 v hv.1; have em := hmod1 v id; have ov := hv.2.1.1; unfold Od at ov; omega
          have hmE : mass G E + card G Qa = mass G E1 := by
            unfold mass card; rw [← total_add]
            refine total_congr fun v _ => by
              by_cases qv : Qa v
              · simp [E,qv,hE1_on_Qa v qv]
              · simp [E,qv]
          have hpE : pairSum G E ≤ 3 := by
            have : pairSum G E ≤ pairSum G E1 := total_le_total fun v _ => by unfold E; split <;> omega
            omega
          have hwin : Solves G E r := up E (by omega)
          have hOutOd : ∀ s, 1 ≤ E s → ¬ Ra s → Od B s := fun s es nr => by
            have nq : ¬ Qa s := fun h => by simp [E,h] at es
            have e1 : E s = E1 s := if_neg nq
            have le := hnR1 s nr; have em := hmod1 s id; unfold Od; omega
          refine weigh_cut_loses (G := G) (E := E) (R := Ra) (by simp [E,hE01 r r0])
            (fun h => hRa0 r h.1 hSink_r) (fun a h => hCa_no_r a h.2) hpE
            (fun v nr => by unfold E; by_cases h : Qa v; (rw [if_pos h]; omega); (rw [if_neg h]; exact hnR1 v nr)) ?_ ?_ hwin
          · intro a u ha au nu
            by_cases ou : Od B u
            · simp [E,show Qa u from ⟨nu,hCa_closed a u ha.2 au ou,a,ha,au⟩]
            · by_cases qu : Qa u
              · simp [E,qu]
              · simp only [E,if_neg qu]; have := hnR1 u nu; have := hmod1 u id; unfold Od at ou; omega
          · intro a u ha au nu htop
            have hwu : Way G (Od B) r u := by
              rcases htop with ur | ⟨t,et,nt,ut,wt⟩
              · exact .edge ur
              · exact .step ut (hOutOd t et nt) (wt.mono fun s hs => hOutOd s hs.1 hs.2)
            by_cases ou : Od B u
            · exact hCa_ns u (hCa_closed a u ha.2 au ou) (Or.inr (Or.inr (Or.inr ⟨ou,hwu⟩)))
            · have ur : u ≠ r := fun e => hCa_no_r a ha.2 (e ▸ au)
              have uw : u ≠ w := fun e => hCa_no_w a ha.2 (e ▸ au)
              have uz : u ≠ z := fun e => hRaAdj a u ha.1 au (e ▸ hSink_z)
              by_cases uy : u = y
              · exact noy (uy ▸ hwu)
              · exact ou (allOdd u ur uy uw uz)

/-- **Shape 1 of `Core6` (directly from `Left`).** -/
theorem core6_shape1 (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (L : Left G c r A B) (f5 : pairSum G B = 5)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) : False := by
  obtain ⟨y,st⟩ := L.star f5
  rcases L.split with ⟨_,j1,ev4⟩ | ⟨f6,_,_⟩
  · exact shape1_impossible c d hk L.price f5 j1 ev4 st bad
  · omega
end Seven
#print axioms Seven.weigh_cut_loses
#print axioms Seven.two_pairs_behind_zero_one
#print axioms Seven.shape1_impossible
#print axioms Seven.core6_shape1