import SevenSixClosedB
import SevenLeafSixSixA6
import SevenSpareAudit

/-! # The case 6-FF and the goal

    `leafSix_six`   : a filled board with six pairs, five even sites and nothing left to fill has four empty sites beside the
                      root, each with at most two pairs. So the loads are `2,2,1,1` (shape 6A, `FFHH.delivers_two`) or `2,2,2,0`
                      (shape 6B, `FFFs.delivers_two`).
    `sixFull_holds` : `SixFull`.
    `goal_holds`    : `Goal`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- **The case 6-FF.** -/
theorem leafSix_six {C D : Board V} (d : Within G r) (conn : IsKConnected G 2) (up : UpN G r) (F : Filled G r C D) (ff : FillFree G D)
    (h6 : pairSum G D = 6) (hev : evenCount G D = 5) : Delivers G D r 2 := by
  classical
  obtain ⟨q, H, can⟩ := F.shape_canon ff d
  let hb : V → V := fun w => if h : ∃ x, 2 ≤ D x ∧ (q x).2 = w then (q (Classical.choose h)).1 else w
  have hub_eq : ∀ w x, 2 ≤ D x → (q x).2 = w → (q x).1 = hb w := fun w x cx xw => by
    have h : ∃ x, 2 ≤ D x ∧ (q x).2 = w := ⟨x, cx, xw⟩
    have cs := Classical.choose_spec h
    simp only [hb, dif_pos h]
    exact F.same H cx cs.1 (xw.trans cs.2.symm)
  have some_load : ∀ w, 1 ≤ mass G (load D q w) → ∃ x, 2 ≤ D x ∧ (q x).2 = w := fun w h => by
    obtain ⟨x, hx⟩ := some_site h
    obtain ⟨xw, cx⟩ := load_at hx; exact ⟨x, cx, xw⟩
  have full_of : ∀ w, mass G (load D q w) = 2 → FullAt G r D (fun v => 2 * load D q w v) (hb w) w := fun w fw => by
    obtain ⟨x, cx, xw⟩ := some_load w (by omega)
    rw [← hub_eq w x cx xw]; exact F.full_at H fw cx xw
  have half_of : ∀ w, mass G (load D q w) = 1 → ∃ x, 2 ≤ D x ∧ (q x).2 = w ∧ G.adj x (hb w) ∧ D (hb w) = 1 ∧ G.adj (hb w) w ∧ Exit G r D w ∧
      ∀ v, single x 2 v = 2 * load D q w v := fun w hw1 => by
    obtain ⟨x, hx⟩ := some_site (G := G) (U := load D q w) (by omega)
    obtain ⟨xw, cx⟩ := load_at hx
    have hqx : load D q w x = 1 := by
      have le1 : load D q w x ≤ mass G (load D q w) := le_total_of_mem (G.complete x)
      omega
    have hq_other : ∀ v, v ≠ x → load D q w v = 0 := fun v vx => by
      apply Classical.byContradiction; intro nz
      have hge := total_le_total (xs := G.verts)
        (f := fun y => (if y = x then 1 else 0) + (if y = v then 1 else 0)) (g := load D q w) (fun y _ => by
          by_cases yx : y = x
          · subst y; simp [vx.symm]; omega
          · by_cases yv : y = v
            · subst y; simp [yx]; omega
            · simp [yx, yv])
      rw [total_add, total_ite_eq G.nodup (G.complete x), total_ite_eq G.nodup (G.complete v)] at hge
      unfold mass at hw1; omega
    have h1 := H.pick x cx
    have hhb := hub_eq w x cx xw
    refine ⟨x, cx, xw, hhb ▸ h1.1, hhb ▸ h1.2.1, hhb ▸ xw ▸ h1.2.2.1, xw ▸ h1.2.2.2, fun v => ?_⟩
    by_cases vx : v = x
    · subst v; simp [single, hqx]
    · simp [single, vx, hq_other v vx]
  have hub_ne : ∀ {w w' x x' : V}, 2 ≤ D x → (q x).2 = w → 2 ≤ D x' → (q x').2 = w' → w ≠ w' → hb w ≠ hb w' := by
    intro w w' x x' cx xw cx' xw' ww' e
    exact ww' (xw.symm.trans (can x x' cx cx' ((hub_eq w x cx xw).trans (e.trans (hub_eq w' x' cx' xw').symm)) |>.trans xw'))
  have hub_nw : ∀ {w w' x x' : V}, 2 ≤ D x → (q x).2 = w → 2 ≤ D x' → (q x').2 = w' → w ≠ w' → ¬ G.adj (hb w) w' := by
    intro w w' x x' cx xw cx' xw' ww'
    have h1 := H.pick x cx; have h2 := H.pick x' cx'
    have e1 := hub_eq w x cx xw; have e2 := hub_eq w' x' cx' xw'
    have hh : hb w ≠ hb w' := hub_ne cx xw cx' xw' ww'
    have xx' : x ≠ x' := fun e => ww' (xw.symm.trans (e ▸ xw'))
    exact F.hub_not_adj_other_door cx (e1 ▸ h1.1) (e1 ▸ h1.2.1) cx' (e2 ▸ h2.1) (e2 ▸ h2.2.1)
      (e2 ▸ xw' ▸ h2.2.2.1) (xw' ▸ h2.2.2.2.1) hh xx'
  have hub_nr : ∀ {w x : V}, 2 ≤ D x → (q x).2 = w → ¬ G.adj (hb w) r := by
    intro w x cx xw
    have h1 := H.pick x cx; have e1 := hub_eq w x cx xw
    exact F.hub_not_adj_r cx (e1 ▸ h1.1) (by rw [← e1]; omega)
  -- the four empty sites beside the root
  have he4 : sites G (fun v => v ≠ r ∧ D v = 0) = 4 := by have := even_empty (G := G) F.root ff.1; omega
  obtain ⟨a, b, c, e, pa, pb, pc, pe, ab, ac, ae, bc, be, ce, only⟩ := LeafFiveProof.four_sites he4
  have val : ∀ w v, load D q w v = if (q v).2 = w then D v / 2 else 0 := fun w v => rfl
  have cover : ∀ w₁ w₂ w₃ w₄ : V, w₁ ≠ w₂ → w₁ ≠ w₃ → w₁ ≠ w₄ → w₂ ≠ w₃ → w₂ ≠ w₄ → w₃ ≠ w₄ → ∀ v,
      onSet (fun x => D x % 2 = 1) v + 2 * load D q w₁ v + 2 * load D q w₂ v + 2 * load D q w₃ v + 2 * load D q w₄ v ≤ D v := by
    intro w₁ w₂ w₃ w₄ d12 d13 d14 d23 d24 d34 v
    simp only [val, onSet]
    by_cases e1 : (q v).2 = w₁
    · simp only [e1, if_true, if_neg d12, if_neg d13, if_neg d14]; split <;> omega
    · by_cases e2 : (q v).2 = w₂
      · simp only [e2, if_true, if_neg d12.symm, if_neg d23, if_neg d24]; split <;> omega
      · by_cases e3 : (q v).2 = w₃
        · simp only [e3, if_true, if_neg d13.symm, if_neg d23.symm, if_neg d34]; split <;> omega
        · by_cases e4 : (q v).2 = w₄
          · simp only [e4, if_true, if_neg d14.symm, if_neg d24.symm, if_neg d34.symm]; split <;> omega
          · simp only [if_neg e1, if_neg e2, if_neg e3, if_neg e4]; split <;> omega
  have sum : mass G (load D q a) + mass G (load D q b) + mass G (load D q c) + mass G (load D q e) = 6 := by
    have eq_ps : total G.verts (fun x => D x / 2) = total G.verts (fun x => load D q a x + load D q b x + load D q c x + load D q e x) := by
      refine total_congr fun x _ => ?_
      by_cases cx : 2 ≤ D x
      · obtain ⟨_, _, _, dr, cd⟩ := H.pick x cx
        have qnr : (q x).2 ≠ r := fun e => G.irrefl _ (e ▸ dr)
        simp only [val]
        rcases only (q x).2 ⟨qnr, cd⟩ with h | h | h | h
        · simp only [h, if_true, if_neg ab, if_neg ac, if_neg ae]; omega
        · simp only [h, if_true, if_neg ab.symm, if_neg bc, if_neg be]; omega
        · simp only [h, if_true, if_neg ac.symm, if_neg bc.symm, if_neg ce]; omega
        · simp only [h, if_true, if_neg ae.symm, if_neg be.symm, if_neg ce.symm]; omega
      · have z : D x / 2 = 0 := by omega
        simp [load, z]
    unfold mass; rw [← total_add, ← total_add, ← total_add, ← eq_ps]; exact h6
  have ma := F.few H a
  have mb := F.few H b
  have mc := F.few H c
  have me := F.few H e
  -- three full doors and one door without pairs
  have shapeB : ∀ w₁ w₂ w₃ z : V, (z ≠ r ∧ D z = 0) → w₁ ≠ w₂ → w₁ ≠ w₃ → w₁ ≠ z → w₂ ≠ w₃ → w₂ ≠ z → w₃ ≠ z →
      (∀ v, v ≠ r ∧ D v = 0 → v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = z) →
      mass G (load D q w₁) = 2 → mass G (load D q w₂) = 2 → mass G (load D q w₃) = 2 → Delivers G D r 2 := by
    intro w₁ w₂ w₃ z pz d12 d13 d1z d23 d2z d3z on m1 m2 m3
    obtain ⟨x₁, c1, e1⟩ := some_load w₁ (by omega)
    obtain ⟨x₂, c2, e2⟩ := some_load w₂ (by omega)
    obtain ⟨x₃, c3, e3⟩ := some_load w₃ (by omega)
    exact FFFs.delivers_two
      { up := up, conn := conn, root := F.root, ff := ff, w₁ := w₁, w₂ := w₂, w₃ := w₃, z := z, h₁ := hb w₁, h₂ := hb w₂, h₃ := hb w₃
        P₁ := fun v => 2 * load D q w₁ v, P₂ := fun v => 2 * load D q w₂ v, P₃ := fun v => 2 * load D q w₃ v
        f₁ := full_of w₁ m1, f₂ := full_of w₂ m2, f₃ := full_of w₃ m3, cz := pz.2, zr := pz.1
        dw₁₂ := d12, dw₁₃ := d13, dw₂₃ := d23, dz₁ := d1z.symm, dz₂ := d2z.symm, dz₃ := d3z.symm
        dh₁₂ := hub_ne c1 e1 c2 e2 d12, dh₁₃ := hub_ne c1 e1 c3 e3 d13, dh₂₃ := hub_ne c2 e2 c3 e3 d23
        h₁_nr := hub_nr c1 e1, h₂_nr := hub_nr c2 e2, h₃_nr := hub_nr c3 e3
        h₁_nw₂ := hub_nw c1 e1 c2 e2 d12, h₁_nw₃ := hub_nw c1 e1 c3 e3 d13, h₂_nw₁ := hub_nw c2 e2 c1 e1 d12.symm
        h₂_nw₃ := hub_nw c2 e2 c3 e3 d23, h₃_nw₁ := hub_nw c3 e3 c1 e1 d13.symm, h₃_nw₂ := hub_nw c3 e3 c2 e2 d23.symm
        only_zero := fun v hv => by
          by_cases vr : v = r
          · exact .inl vr
          · exact .inr (on v ⟨vr, hv⟩)
        cover := fun v => by have := cover w₁ w₂ w₃ z d12 d13 d1z d23 d2z d3z v; omega }
  -- two full doors and two doors with one pair
  have shapeA : ∀ w₁ w₂ w₃ w₄ : V, w₁ ≠ w₂ → w₁ ≠ w₃ → w₁ ≠ w₄ → w₂ ≠ w₃ → w₂ ≠ w₄ → w₃ ≠ w₄ →
      (∀ v, v ≠ r ∧ D v = 0 → v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) →
      mass G (load D q w₁) = 2 → mass G (load D q w₂) = 2 → mass G (load D q w₃) = 1 → mass G (load D q w₄) = 1 → Delivers G D r 2 := by
    intro w₁ w₂ w₃ w₄ d12 d13 d14 d23 d24 d34 on m1 m2 m3 m4
    obtain ⟨x₁, c1, e1⟩ := some_load w₁ (by omega)
    obtain ⟨x₂, c2, e2⟩ := some_load w₂ (by omega)
    obtain ⟨x₃, c3, e3, x3h, ch3, h3w, door3, eq3⟩ := half_of w₃ m3
    obtain ⟨x₄, c4, e4, x4h, ch4, h4w, door4, eq4⟩ := half_of w₄ m4
    exact FFHH.delivers_two
      { up := up, conn := conn, root := F.root, ff := ff, w₁ := w₁, w₂ := w₂, w₃ := w₃, w₄ := w₄
        h₁ := hb w₁, h₂ := hb w₂, h₃ := hb w₃, h₄ := hb w₄
        P₁ := fun v => 2 * load D q w₁ v, P₂ := fun v => 2 * load D q w₂ v, x₃ := x₃, x₄ := x₄
        f₁ := full_of w₁ m1, f₂ := full_of w₂ m2
        disjP12 := fun v hv => by
          have h : (q v).2 = w₁ := (load_at (C := D) (q := q) (w := w₁) (x := v) (by have : 1 ≤ 2 * load D q w₁ v := hv; omega)).1
          show 2 * load D q w₂ v = 0
          rw [val, h, if_neg d12]
        x₃h₃ := x3h, h₃w₃ := h3w, ch₃ := ch3, door₃ := door3, x₄h₄ := x4h, h₄w₄ := h4w, ch₄ := ch4, door₄ := door4
        dw₁₂ := d12, dw₁₃ := d13, dw₁₄ := d14, dw₂₃ := d23, dw₂₄ := d24, dw₃₄ := d34
        dh₁₂ := hub_ne c1 e1 c2 e2 d12, dh₁₃ := hub_ne c1 e1 c3 e3 d13, dh₁₄ := hub_ne c1 e1 c4 e4 d14
        dh₂₃ := hub_ne c2 e2 c3 e3 d23, dh₂₄ := hub_ne c2 e2 c4 e4 d24, dh₃₄ := hub_ne c3 e3 c4 e4 d34
        dx₃₄ := fun e => d34 (e3.symm.trans (e ▸ e4))
        h₁_nr := hub_nr c1 e1, h₂_nr := hub_nr c2 e2, h₃_nr := hub_nr c3 e3, h₄_nr := hub_nr c4 e4
        h₁_nw := fun w hw => by
          rcases hw with h | h | h <;> subst h
          · exact hub_nw c1 e1 c2 e2 d12
          · exact hub_nw c1 e1 c3 e3 d13
          · exact hub_nw c1 e1 c4 e4 d14
        h₂_nw := fun w hw => by
          rcases hw with h | h | h <;> subst h
          · exact hub_nw c2 e2 c1 e1 d12.symm
          · exact hub_nw c2 e2 c3 e3 d23
          · exact hub_nw c2 e2 c4 e4 d24
        h₃_nw := fun w hw => by
          rcases hw with h | h | h <;> subst h
          · exact hub_nw c3 e3 c1 e1 d13.symm
          · exact hub_nw c3 e3 c2 e2 d23.symm
          · exact hub_nw c3 e3 c4 e4 d34
        h₄_nw := fun w hw => by
          rcases hw with h | h | h <;> subst h
          · exact hub_nw c4 e4 c1 e1 d14.symm
          · exact hub_nw c4 e4 c2 e2 d24.symm
          · exact hub_nw c4 e4 c3 e3 d34.symm
        only_zero := fun v hv => by
          by_cases vr : v = r
          · exact .inl vr
          · exact .inr (on v ⟨vr, hv⟩)
        cover := fun v => by have := cover w₁ w₂ w₃ w₄ d12 d13 d14 d23 d24 d34 v; rw [eq3 v, eq4 v]; exact this }
  have on' : ∀ {w₁ w₂ w₃ w₄ : V}, (∀ v, (v = a ∨ v = b ∨ v = c ∨ v = e) → (v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄)) →
      ∀ v, v ≠ r ∧ D v = 0 → v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ := fun h v hv => h v (only v hv)
  by_cases a0 : mass G (load D q a) = 0
  · exact shapeB b c e a pa bc be ab.symm ce ac.symm ae.symm (on' fun v h => by grind) (by omega) (by omega) (by omega)
  by_cases b0 : mass G (load D q b) = 0
  · exact shapeB a c e b pb ac ae ab ce bc.symm be.symm (on' fun v h => by grind) (by omega) (by omega) (by omega)
  by_cases c0 : mass G (load D q c) = 0
  · exact shapeB a b e c pc ab ae ac be bc ce.symm (on' fun v h => by grind) (by omega) (by omega) (by omega)
  by_cases e0 : mass G (load D q e) = 0
  · exact shapeB a b c e pe ab ac ae bc be ce (on' fun v h => h) (by omega) (by omega) (by omega)
  by_cases a1 : mass G (load D q a) = 1
  · by_cases b1 : mass G (load D q b) = 1
    · exact shapeA c e a b ce ac.symm bc.symm ae.symm be.symm ab (on' fun v h => by grind) (by omega) (by omega) a1 b1
    by_cases c1 : mass G (load D q c) = 1
    · exact shapeA b e a c be ab.symm bc ae.symm ce.symm ac (on' fun v h => by grind) (by omega) (by omega) a1 c1
    · exact shapeA b c a e bc ab.symm be ac.symm ce ae (on' fun v h => by grind) (by omega) (by omega) a1 (by omega)
  by_cases b1 : mass G (load D q b) = 1
  · by_cases c1 : mass G (load D q c) = 1
    · exact shapeA a e b c ae ab ac be.symm ce.symm bc (on' fun v h => by grind) (by omega) (by omega) b1 c1
    · exact shapeA a c b e ac ab ae bc.symm ce be (on' fun v h => by grind) (by omega) (by omega) b1 (by omega)
  · exact shapeA a b c e ab ac ae bc be ce (on' fun v h => h) (by omega) (by omega) (by omega) (by omega)

/-- **The case 6-FF holds.** -/
theorem sixFull_holds : SixFull := fun V _ G r d conn up C D F ff h6 hev => leafSix_six d conn up F ff h6 hev

/-- **The goal holds.** -/
theorem goal_holds : Goal := goal_of_sixFull sixFull_holds
end Seven
#print axioms Seven.FFHH.delivers_two
#print axioms Seven.FFFs.delivers_two
#print axioms Seven.leafSix_six
#print axioms Seven.sixFull_holds
#print axioms Seven.goal_holds
#check @Seven.goal_holds
