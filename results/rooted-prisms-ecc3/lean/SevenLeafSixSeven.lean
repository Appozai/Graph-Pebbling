import SevenLeafSixSevenB2
import SevenRigid

/-! # Closure of Shape `7B` (`FFFHs`), Part 3 (`case_7B3`) + Complete `7-FF` Dispatcher (`leafSix_seven`)

    1. Section 1: `GoodCut7B3`, `rest_wins_one_K23_no_w1`, `close_c1_and_z2_K23`.
    2. Section 2: `FFFHs.case_7B3` (`K h₃ ∧ ¬ K h₄`) and `FFFHs.delivers_two`.
    3. Section 3: `leafSix_seven` — canonical dispatcher for ALL `7-FF` (`pairSum = 7, evenCount = 6, FillFree`)
       via `hub_door_canon`, `Stage.none (k := 0)`, `five_sites`, `FFHHH.delivers_two`, and `FFFHs.delivers_two`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

namespace FFFHs
variable {C : Board V}

/-! ## Section 1: `GoodCut7B3`, `rest_wins_one_K23_no_w1`, and `close_c1_and_z2_K23` -/

/-- A 1-vertex cut `c` inside `K` separating `P₁` from `{r, w₂, w₃}`. -/
structure GoodCut7B3 (D : FFFHs G r C) (R : V → Prop) (c : V) : Prop where
  sub : ∀ v, R v → D.K v
  has1 : ∀ v, 1 ≤ D.P₁ v → R v
  cK : D.K c
  nc : ¬ R c
  exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c
  noR : ∀ u, R u → ¬ G.adj u r
  no2 : ∀ u, R u → ¬ G.adj u D.w₂
  no3 : ∀ u, R u → ¬ G.adj u D.w₃

theorem goodCut7B3_or_win (D : FFFHs G r C) (jh₃ : D.K D.h₃) :
    Delivers G C r 2 ∨ ∃ R c, GoodCut7B3 D R c := by
  classical
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₂ ∨ v = D.w₃
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := fun v => D.P₁ v / 2
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have cv : C v = 0 := by
      rcases hs with rfl | rfl | rfl
      · exact D.root
      · exact D.f₂.door.2
      · exact D.f₃.door.2
    have c := D.cover v; simp only [sup]; omega
  rcases menger_cap (G := G) sup cs D.K Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨Rm, hR0, hcut⟩
  · left
    have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₂ ∨ v = D.w₃ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₂ ∨ v = D.w₃ <;> simp [Sink, h]).trans mhit
    refine LeafFiveProof.flow2_wins D.f₂ D.f₃ D.dw₂₃ D.dh₂₃ D.root sup D.K (fun v => ?_) m madj mstop mhit' mcap mbal
    have cov := D.cover v; have e1 := D.f₁.even v; simp only [sup]
    by_cases hv : D.K v
    · have ov := hv.last; simp only [O] at ov; simp only [onSet, if_pos ov] at cov; rw [if_pos hv]; omega
    · rw [if_neg hv]; omega
  · right
    let U : V → Prop := fun v => Rm v ∧ D.K v
    have sup_in_K : ∀ v, 1 ≤ sup v → D.K v := fun v hv => D.sP₁_K v (by simp only [sup] at hv; omega)
    have cutU : total G.verts (fun v => if ¬ U v then sup v else 0) +
        sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) +
        (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) ≤ 1 := by
      have s1 : total G.verts (fun v => if ¬ U v then sup v else 0) =
          total G.verts (fun v => if ¬ Rm v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases hv : 1 ≤ sup v
          · have kv := sup_in_K v hv; by_cases rv : Rm v <;> simp [U, rv, kv]
          · have z : sup v = 0 := by omega
            simp [z]
      have eq_lhs : sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) +
          (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
          (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) +
          (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) =
          total G.verts (fun w =>
            (if ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, U u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) else 0) +
            (if w = D.w₃ then (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_add,
          total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₂),
          total_ite_eq G.nodup (G.complete D.w₃)]
        unfold sites; congr 3
        exact total_congr fun w _ => by by_cases h : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w <;> simp [h]
      have s2 : total G.verts (fun w =>
            (if ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, U u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) else 0) +
            (if w = D.w₃ then (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (D.K w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        have nr_K : ¬ D.K r := fun k => by have := k.last; simp [O, D.root] at this
        have nw2_K : ¬ D.K D.w₂ := fun k => by have := k.last; have := D.f₂.door.2; unfold O at this; omega
        have nw3_K : ¬ D.K D.w₃ := fun k => by have := k.last; have := D.f₃.door.2; unfold O at this; omega
        by_cases wr : w = r
        · subst w; have hnr : ¬ Rm r := fun hr => hR0 r hr (.inl rfl)
          simp only [nr_K, D.w_ne_r.2.1.symm, D.w_ne_r.2.2.1.symm, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ u, U u ∧ G.adj u r
          · obtain ⟨u, hu, ur⟩ := ex
            have h1 : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩
            have h2 : ¬ Rm r ∧ ∃ u, Rm u ∧ G.adj u r := ⟨hnr, u, hu.1, ur⟩
            have hs : Sink r := .inl rfl
            simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_pos rfl]; omega
          · simp only [if_neg ex]; omega
        · by_cases ww2 : w = D.w₂
          · subst w; have hnw : ¬ Rm D.w₂ := fun hr => hR0 D.w₂ hr (.inr (.inl rfl))
            simp only [nw2_K, D.w_ne_r.2.1, D.dw₂₃, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, U u ∧ G.adj u D.w₂
            · obtain ⟨u, hu, uw⟩ := ex
              have h1 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩
              have h2 : ¬ Rm D.w₂ ∧ ∃ u, Rm u ∧ G.adj u D.w₂ := ⟨hnw, u, hu.1, uw⟩
              have hs : Sink D.w₂ := .inr (.inl rfl)
              simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww3 : w = D.w₃
            · subst w; have hnw : ¬ Rm D.w₃ := fun hr => hR0 D.w₃ hr (.inr (.inr rfl))
              simp only [nw3_K, D.w_ne_r.2.2.1, D.dw₂₃.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, U u ∧ G.adj u D.w₃
              · obtain ⟨u, hu, uw⟩ := ex
                have h1 : ∃ u, U u ∧ G.adj u D.w₃ := ⟨u, hu, uw⟩
                have h2 : ¬ Rm D.w₃ ∧ ∃ u, Rm u ∧ G.adj u D.w₃ := ⟨hnw, u, hu.1, uw⟩
                have hs : Sink D.w₃ := .inr (.inr rfl)
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.2.1]; omega
              · simp only [if_neg ex]; omega
            · simp only [wr, ww2, ww3, if_false]
              by_cases hw : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w
              · obtain ⟨nuw, kw, u, hu, uw⟩ := hw
                have h1 : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w := ⟨nuw, kw, u, hu, uw⟩
                have nrw : ¬ Rm w := fun hr => nuw ⟨hr, kw⟩
                have h2 : ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w := ⟨nrw, u, hu.1, uw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww2 ww3)
                simp only [if_pos h1, if_pos h2, if_neg ns, if_pos kw]; omega
              · simp only [if_neg hw]; omega
      omega
    have tot_sup : total G.verts sup = 2 := half_four D.f₁.four D.f₁.even
    have u_some : ∃ x, U x := by
      apply Classical.byContradiction; intro no
      have e : total G.verts (fun v => if ¬ U v then sup v else 0) = total G.verts sup :=
        total_congr fun v _ => by simp [show ¬ U v from fun h => no ⟨v, h⟩]
      omega
    have not_both_23 : ¬ (U D.h₂ ∧ U D.h₃) := fun ⟨h2U, h3U⟩ => by
      have t2 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨D.h₂, h2U, D.f₂.hw⟩
      have t3 : ∃ u, U u ∧ G.adj u D.w₃ := ⟨D.h₃, h3U, D.f₃.hw⟩
      rw [if_pos t2, if_pos t3] at cutU; omega
    obtain ⟨y, hyK, nyU⟩ : ∃ y, D.K y ∧ ¬ U y := by
      by_cases h2 : U D.h₂
      · exact ⟨D.h₃, jh₃, fun h3 => not_both_23 ⟨h2, h3⟩⟩
      · exact ⟨D.h₂, D.K_h₂, h2⟩
    obtain ⟨x₀, hx₀⟩ := u_some
    obtain ⟨u₀, c, _, u0U, cK, ncU, u0c⟩ := (D.K_conn x₀ y hx₀.2 hyK).cross hx₀ nyU
    have c_in_bd : ¬ U c ∧ D.K c ∧ ∃ u, U u ∧ G.adj u c := ⟨ncU, cK, u₀, u0U, u0c⟩
    have bd_ge1 : 1 ≤ sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) := by
      have := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) c_in_bd; omega
    have sup_zero : ∀ v, ¬ U v → sup v = 0 := fun v nv => by
      have := le_total_of_mem (f := fun v => if ¬ U v then sup v else 0) (G.complete v)
      rw [if_pos nv] at this; omega
    refine ⟨U, c, fun v hv => hv.2, fun v hv => ?_, cK, ncU, ?_, ?_, ?_, ?_⟩
    · apply Classical.byContradiction; intro nv
      have hs := sup_zero v nv; have := D.f₁.even v; simp only [sup] at hs; omega
    · intro u v hu uv kv nv
      apply Classical.byContradiction; intro vc
      have h1 := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) c_in_bd
      have h2 := sites_drop (G := G)
        (p := fun w => (¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) ∧ w ≠ c) (a := v) ⟨⟨nv, kv, u, hu, uv⟩, vc⟩
      omega
    · intro u hu ur; have h : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩; rw [if_pos h] at cutU; omega
    · intro u hu uw; have h : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩; rw [if_pos h] at cutU; omega
    · intro u hu uw; have h : ∃ u, U u ∧ G.adj u D.w₃ := ⟨u, hu, uw⟩; rw [if_pos h] at cutU; omega

theorem exists_max_goodCut7B3 (D : FFFHs G r C) (ex : ∃ R c, GoodCut7B3 D R c) :
    ∃ R c, GoodCut7B3 D R c ∧ ∀ R' c', GoodCut7B3 D R' c' → sites G R' ≤ sites G R := by
  classical
  have aux : ∀ k, ∀ R c, GoodCut7B3 D R c → G.order - sites G R ≤ k →
      ∃ R' c', GoodCut7B3 D R' c' ∧ ∀ R'' c'', GoodCut7B3 D R'' c'' → sites G R'' ≤ sites G R' := by
    intro k
    induction k with
    | zero =>
      intro R c g hk
      refine ⟨R, c, g, fun R' c' _ => ?_⟩
      have b1 : sites G R' ≤ G.order := by
        have := total_le_total (xs := G.verts) (f := fun v => if R' v then 1 else 0) (g := fun _ => 1)
          (fun _ _ => by split <;> omega)
        have o := LeafFiveProof.FFFH.total_ones_eq_order (G := G)
        unfold sites; omega
      omega
    | succ k ih =>
      intro R c g hk
      by_cases best : ∀ R' c', GoodCut7B3 D R' c' → sites G R' ≤ sites G R
      · exact ⟨R, c, g, best⟩
      · have ex' : ∃ R' c', GoodCut7B3 D R' c' ∧ sites G R < sites G R' := by
          apply Classical.byContradiction; intro no
          exact best fun R' c' g' => Nat.le_of_not_lt fun lt => no ⟨R', c', g', lt⟩
        obtain ⟨R', c', g', lt⟩ := ex'
        exact ih R' c' g' (by omega)
  obtain ⟨R, c, g⟩ := ex
  exact aux (G.order - sites G R) R c g (Nat.le_refl _)

theorem hbig_of_max7B3 (D : FFFHs G r C) {R₁ : V → Prop} {c₁ : V}
    (g₁ : GoodCut7B3 D R₁ c₁) (hmax : ∀ R' c', GoodCut7B3 D R' c' → sites G R' ≤ sites G R₁) :
    ∀ (M_s : V → Prop) (ys : V),
      (∀ v, M_s v → D.K v ∧ ¬ R₁ v) → M_s c₁ → (D.K ys ∧ ¬ R₁ ys) → ¬ M_s ys →
      (∀ a b, M_s a → G.adj a b → (D.K b ∧ ¬ R₁ b) → ¬ M_s b → b = ys) →
      (∀ a, M_s a → ¬ G.adj a r) → (∀ a, M_s a → ¬ G.adj a D.w₂) → (∀ a, M_s a → ¬ G.adj a D.w₃) → False := by
  classical
  intro M_s ys subM c1M ysOut nysM shM noR no2 no3
  let U' : V → Prop := fun v => R₁ v ∨ M_s v
  have g' : GoodCut7B3 D U' ys := by
    refine ⟨fun v hv => hv.elim (g₁.sub v) (fun h => (subM v h).1),
      fun v hv => .inl (g₁.has1 v hv), ysOut.1, fun h => h.elim ysOut.2 nysM, ?_, ?_, ?_, ?_⟩
    · intro a b ha ab kb nb
      have nb1 : ¬ R₁ b := fun h => nb (.inl h)
      have nbm : ¬ M_s b := fun h => nb (.inr h)
      rcases ha with ha1 | ham
      · exact absurd ((g₁.exitK a b ha1 ab kb nb1) ▸ c1M) nbm
      · exact shM a b ham ab ⟨kb, nb1⟩ nbm
    · intro a ha ar; exact ha.elim (fun h => g₁.noR a h ar) (fun h => noR a h ar)
    · intro a ha aw; exact ha.elim (fun h => g₁.no2 a h aw) (fun h => no2 a h aw)
    · intro a ha aw; exact ha.elim (fun h => g₁.no3 a h aw) (fun h => no3 a h aw)
  have strict : sites G R₁ < sites G U' := by
    have d := sites_drop (G := G) (p := U') (a := c₁) (.inr c1M)
    have le : sites G R₁ ≤ sites G (fun v => U' v ∧ v ≠ c₁) :=
      sites_mono fun v hv => ⟨.inl hv, fun e => g₁.nc (e ▸ hv)⟩
    omega
  have := hmax U' ys g'; omega

/-- If `K_rest := K \ (R ∪ {c})` misses `w₁`, then `onSet K_rest ⊞ P₂ ⊞ P₃ → r (1)` WITHOUT `E c`
    (even if `K_rest` touches `z`!), via `rot231.pigeon_two_comps_5`! -/
theorem rest_wins_one_K23_no_w1 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R : V → Prop} {c : V}
    (cK : D.K c) (nc : ¬ R c)
    (exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c)
    (no2 : ∀ u, R u → ¬ G.adj u D.w₂) (no3 : ∀ u, R u → ¬ G.adj u D.w₃)
    (now1 : ∀ u, D.K u → ¬ R u → u ≠ c → ¬ G.adj u D.w₁) :
    Can G (onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) ⊞ D.P₂ ⊞ D.P₃) (single r 1) := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_rest : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  have h2nR : ¬ R D.h₂ := fun h => no2 D.h₂ h D.f₂.hw
  have h3nR : ¬ R D.h₃ := fun h => no3 D.h₃ h D.f₃.hw
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn exitK ha.1 ha.2 hb.1 hb.2
  by_cases ch2 : c = D.h₂
  · subst ch2
    obtain ⟨z₃, h2z₃, jz₃⟩ := (hKout_conn D.h₂ D.h₃ ⟨cK, nc⟩ ⟨jh₃, h3nR⟩).leave_last D.dh₂₃
    exact ((((Can.deliver.2 D.f₂.two).trans (Can.move h2z₃)).left (onSet K_rest ⊞ D.P₃)).trans
      ((LeafFiveProof.full_win_with_extra D.f₃ (jz₃.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
        simp only [addBoard]; omega)).more fun v => by dsimp only [K_rest]; simp only [addBoard]; omega
  by_cases ch3 : c = D.h₃
  · subst ch3
    obtain ⟨z₂, h3z₂, jz₂⟩ := (hKout_conn D.h₃ D.h₂ ⟨cK, nc⟩ ⟨D.K_h₂, h2nR⟩).leave_last D.dh₂₃.symm
    exact ((((Can.deliver.2 D.f₃.two).trans (Can.move h3z₂)).left (onSet K_rest ⊞ D.P₂)).trans
      ((LeafFiveProof.full_win_with_extra D.f₂ (jz₂.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
        simp only [addBoard]; omega)).more fun v => by dsimp only [K_rest]; simp only [addBoard]; omega
  by_cases p2c : 1 ≤ D.P₂ c
  · have p2c2 : 2 ≤ D.P₂ c := by have := D.f₂.even c; omega
    obtain ⟨z₃, cz₃, jz₃⟩ := (hKout_conn c D.h₃ ⟨cK, nc⟩ ⟨jh₃, h3nR⟩).leave_last ch3
    exact (((Can.move cz₃).left (onSet K_rest ⊞ D.P₃)).trans
      ((LeafFiveProof.full_win_with_extra D.f₃ (jz₃.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
        simp only [addBoard]; omega)).more fun v => by
      dsimp only [K_rest]; by_cases e : v = c
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  by_cases p3c : 1 ≤ D.P₃ c
  · have p3c2 : 2 ≤ D.P₃ c := by have := D.f₃.even c; omega
    obtain ⟨z₂, cz₂, jz₂⟩ := (hKout_conn c D.h₂ ⟨cK, nc⟩ ⟨D.K_h₂, h2nR⟩).leave_last ch2
    exact (((Can.move cz₂).left (onSet K_rest ⊞ D.P₂)).trans
      ((LeafFiveProof.full_win_with_extra D.f₂ (jz₂.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
        simp only [addBoard]; omega)).more fun v => by
      dsimp only [K_rest]; by_cases e : v = c
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  have h2Kr : K_rest D.h₂ := ⟨D.K_h₂, h2nR, Ne.symm ch2⟩
  have h3Kr : K_rest D.h₃ := ⟨jh₃, h3nR, Ne.symm ch3⟩
  have sP2 : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv =>
    ⟨D.sP₂_K v hv, fun rv => ch2 (exitK v D.h₂ rv (D.f₂.near v hv) D.K_h₂ h2nR).symm, fun e => p2c (e ▸ hv)⟩
  have sP3 : ∀ v, 1 ≤ D.P₃ v → K_rest v := fun v hv =>
    ⟨D.sP₃_K jh₃ v hv, fun rv => ch3 (exitK v D.h₃ rv (D.f₃.near v hv) jh₃ h3nR).symm, fun e => p3c (e ▸ hv)⟩
  by_cases hj23 : Join G K_rest D.h₂ D.h₃
  · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
    exact (LeafFiveProof.full_win_with_extra D.f₃ (((Join.refl (sP2 x₂ (by omega))).tail x₂h₂ h2Kr).trans hj23)).more fun v => by
      dsimp only [K_rest]; by_cases e : v = x₂
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  let K₂ : V → Prop := Join G K_rest D.h₂
  let K₃ : V → Prop := Join G K_rest D.h₃
  have disj23 : ∀ v, K₂ v → ¬ K₃ v := fun v a b => hj23 (a.trans b.symm)
  obtain ⟨z₂, jz₂, z₂c⟩ := (hKout_conn D.h₂ c ⟨D.K_h₂, h2nR⟩ ⟨cK, nc⟩).hit_first (Ne.symm ch2)
  obtain ⟨z₃, cz₃, jz₃⟩ := (hKout_conn c D.h₃ ⟨cK, nc⟩ ⟨jh₃, h3nR⟩).leave_last ch3
  have cr : c ≠ r := fun e => by have := cK.last; rw [e] at this; simp [O, D.root] at this
  have ex_rot : ∀ (Ki : V → Prop), (∀ v, Ki v → K_rest v) → (∀ u v, Ki u → G.adj u v → K_rest v → Ki v) →
      ∀ u v, Ki u → G.adj u v → Ki v ∨ v = c ∨ v = r ∨ (D.rot231 jh₃).AllE5 v := fun Ki subK cl u v hu uv => by
    have hku := subK u hu
    by_cases kv : D.K v
    · by_cases vc : v = c
      · exact .inr (.inl vc)
      · by_cases rv : R v
        · exact absurd (exitK v u rv (G.symm uv) hku.1 hku.2.1) hku.2.2
        · exact .inl (cl u v hu uv ⟨kv, rv, vc⟩)
    · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hku.1.tail uv ov)
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
  rcases (D.rot231 jh₃).pigeon_two_comps_5 (K₁ := K₂) (K₂ := K₃) (y := c)
      (fun v j => D.j12.symm.trans j.last.1) (fun v j => D.j12.symm.trans j.last.1)
      disj23 (fun j => j.last.2.2 rfl) (fun j => j.last.2.2 rfl) cr (.refl h2Kr) (.refl h3Kr)
      (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
      (fun v hv => (Join.refl h2Kr).tail (G.symm (D.f₂.near v hv)) (sP2 v hv))
      (fun v hv => (Join.refl h3Kr).tail (G.symm (D.f₃.near v hv)) (sP3 v hv))
      (ex_rot K₂ (fun _ j => j.last) (fun _ _ j uv kv => j.tail uv kv))
      (ex_rot K₃ (fun _ j => j.last) (fun _ _ j uv kv => j.tail uv kv))
      ⟨z₂, jz₂.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩, G.symm z₂c⟩
      ⟨z₃, (jz₃.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm, cz₃⟩ with
    hwin | ⟨⟨u, hu, uw1⟩, _⟩ | ⟨⟨u, hu, uw1⟩, _⟩
  · refine hwin.more fun v => ?_
    have hon : onSet K₂ v + onSet K₃ v ≤ onSet K_rest v := by
      by_cases a : K₂ v
      · simp [onSet, a, disj23 v a, a.last]
      · by_cases b : K₃ v
        · simp [onSet, a, b, b.last]
        · simp [onSet, a, b]
    dsimp only [K_rest] at hon
    have hP1 : (D.rot231 jh₃).P₁ v = D.P₂ v := rfl
    have hP2 : (D.rot231 jh₃).P₂ v = D.P₃ v := rfl
    simp only [addBoard]; omega
  · exact absurd uw1 (now1 u hu.last.1 hu.last.2.1 hu.last.2.2)
  · exact absurd uw1 (now1 u hu.last.1 hu.last.2.1 hu.last.2.2)

/-- Reusable `hrest_close` helper for `close_c2_target_K23` whenever `Kr_sub` misses `w₁` (using `pigeon_two_comps_5`)! -/
theorem rest_sub_wins_no_w1 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R Kr_sub : V → Prop} {c : V}
    (cK : D.K c) (exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c)
    (subK : ∀ v, Kr_sub v → D.K v ∧ ¬ R v ∧ v ≠ c)
    (h2K : Kr_sub D.h₂) (h3K : Kr_sub D.h₃)
    (sP2 : ∀ v, 1 ≤ D.P₂ v → Kr_sub v) (sP3 : ∀ v, 1 ≤ D.P₃ v → Kr_sub v)
    (closed : ∀ u v, Kr_sub u → G.adj u v → D.K v → ¬ R v → v ≠ c → Kr_sub v)
    (c2 : ∃ u, Join G Kr_sub D.h₂ u ∧ G.adj u c) (c3 : ∃ u, Join G Kr_sub D.h₃ u ∧ G.adj u c)
    (now1 : ¬ ∃ u, Kr_sub u ∧ G.adj u D.w₁) :
    Can G (onSet Kr_sub ⊞ D.P₂ ⊞ D.P₃) (single r 1) := by
  classical
  by_cases hj23 : Join G Kr_sub D.h₂ D.h₃
  · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
    exact (LeafFiveProof.full_win_with_extra D.f₃ (((Join.refl (sP2 x₂ (by omega))).tail x₂h₂ h2K).trans hj23)).more fun v => by
      by_cases e : v = x₂
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  let K₂ : V → Prop := Join G Kr_sub D.h₂
  let K₃ : V → Prop := Join G Kr_sub D.h₃
  have disj23 : ∀ v, K₂ v → ¬ K₃ v := fun v a b => hj23 (a.trans b.symm)
  obtain ⟨z₂, jz₂, z₂c⟩ := c2; obtain ⟨z₃, jz₃, z₃c⟩ := c3
  have cr : c ≠ r := fun e => by have := cK.last; rw [e] at this; simp [O, D.root] at this
  have ex_rot : ∀ (Ki : V → Prop), (∀ v, Ki v → Kr_sub v) → (∀ u v, Ki u → G.adj u v → Kr_sub v → Ki v) →
      ∀ u v, Ki u → G.adj u v → Ki v ∨ v = c ∨ v = r ∨ (D.rot231 jh₃).AllE5 v := fun Ki subI cl u v hu uv => by
    have hku := subK u (subI u hu)
    by_cases kv : D.K v
    · by_cases vc : v = c
      · exact .inr (.inl vc)
      · by_cases rv : R v
        · exact absurd (exitK v u rv (G.symm uv) hku.1 hku.2.1) hku.2.2
        · exact .inl (cl u v hu uv (closed u v (subI u hu) uv kv rv vc))
    · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hku.1.tail uv ov)
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
  rcases (D.rot231 jh₃).pigeon_two_comps_5 (K₁ := K₂) (K₂ := K₃) (y := c)
      (fun v j => D.j12.symm.trans (subK v j.last).1) (fun v j => D.j12.symm.trans (subK v j.last).1)
      disj23 (fun j => (subK c j.last).2.2 rfl) (fun j => (subK c j.last).2.2 rfl) cr (.refl h2K) (.refl h3K)
      (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
      (fun v hv => (Join.refl h2K).tail (G.symm (D.f₂.near v hv)) (sP2 v hv))
      (fun v hv => (Join.refl h3K).tail (G.symm (D.f₃.near v hv)) (sP3 v hv))
      (ex_rot K₂ (fun _ j => j.last) (fun _ _ j uv kv => j.tail uv kv))
      (ex_rot K₃ (fun _ j => j.last) (fun _ _ j uv kv => j.tail uv kv))
      ⟨z₂, jz₂, G.symm z₂c⟩ ⟨z₃, jz₃, G.symm z₃c⟩ with
    hwin | ⟨⟨u, hu, uw1⟩, _⟩ | ⟨⟨u, hu, uw1⟩, _⟩
  · refine hwin.more fun v => ?_
    have hon : onSet K₂ v + onSet K₃ v ≤ onSet Kr_sub v := by
      by_cases a : K₂ v
      · simp [onSet, a, disj23 v a, a.last]
      · by_cases b : K₃ v
        · simp [onSet, a, b, b.last]
        · simp [onSet, a, b]
    have hP1 : (D.rot231 jh₃).P₁ v = D.P₂ v := rfl
    have hP2 : (D.rot231 jh₃).P₂ v = D.P₃ v := rfl
    simp only [addBoard]; omega
  · exact absurd ⟨u, hu.last, uw1⟩ now1
  · exact absurd ⟨u, hu.last, uw1⟩ now1

/-- **Reusable `(c 1, z 2)`-to-`K_rest` closer (`close_c1_and_z2_K23`):**
    Given a maximal `GoodCut7B3 D R₁ c₁`, boards `A_c → single c₁ 1` and `A_z → single z 2` disjoint from
    `onSet K_out ⊞ P₂ ⊞ P₃`, AND `u ∈ K_rest_1` with `z ~ u`, delivers `2` to `r`! -/
theorem close_c1_and_z2_K23 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R₁ : V → Prop} {c₁ : V}
    (g₁ : GoodCut7B3 D R₁ c₁) (hmax : ∀ R' c', GoodCut7B3 D R' c' → sites G R' ≤ sites G R₁)
    {A_c A_z : Board V} (hAc : Can G A_c (single c₁ 1)) (hAz : Can G A_z (single D.z 2))
    (hcov : ∀ v, A_c v + A_z v + onSet (fun v => D.K v ∧ ¬ R₁ v) v + D.P₂ v + D.P₃ v ≤ C v)
    {u : V} (hu : D.K u ∧ ¬ R₁ u ∧ u ≠ c₁) (zu : G.adj D.z u) : Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R₁ v
  have h2_nR1 : ¬ R₁ D.h₂ := fun h => g₁.no2 D.h₂ h D.f₂.hw
  have h3_nR1 : ¬ R₁ D.h₃ := fun h => g₁.no3 D.h₃ h D.f₃.hw
  have hbig := D.hbig_of_max7B3 g₁ hmax
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn g₁.exitK ha.1 ha.2 hb.1 hb.2
  have close_z_h2 : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : D'.K = D.K)
      (no2' : ∀ v, R₁ v → ¬ G.adj v D'.w₂) (no3' : ∀ v, R₁ v → ¬ G.adj v D'.w₃)
      (hbig' : ∀ (M_s : V → Prop) (ys : V),
        (∀ v, M_s v → D'.K v ∧ ¬ R₁ v) → M_s c₁ → (D'.K ys ∧ ¬ R₁ ys) → ¬ M_s ys →
        (∀ a b, M_s a → G.adj a b → (D'.K b ∧ ¬ R₁ b) → ¬ M_s b → b = ys) →
        (∀ a, M_s a → ¬ G.adj a r) → (∀ a, M_s a → ¬ G.adj a D'.w₂) → (∀ a, M_s a → ¬ G.adj a D'.w₃) → False)
      (h2_rest' : D'.K D'.h₂ ∧ ¬ R₁ D'.h₂ ∧ D'.h₂ ≠ c₁) (zh2 : G.adj D.z D'.h₂)
      (cov' : ∀ v, A_c v + A_z v + onSet (fun v => D'.K v ∧ ¬ R₁ v) v + D'.P₂ v + D'.P₃ v ≤ C v),
      Delivers G C r 2 := by
    intro D' jh3' eqK no2' no3' hbig' h2_rest' zh2 cov'
    let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R₁ v
    let Knh2 : V → Prop := fun v => Kout' v ∧ v ≠ D'.h₂
    have h3nR1' : ¬ R₁ D'.h₃ := fun h => no3' D'.h₃ h D'.f₃.hw
    have c1_Knh2 : Knh2 c₁ := ⟨⟨eqK ▸ g₁.cK, g₁.nc⟩, h2_rest'.2.2.symm⟩
    have h3_Knh2 : Knh2 D'.h₃ := ⟨⟨jh3', h3nR1'⟩, D'.dh₂₃.symm⟩
    have h2_four : Can G (A_z ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single D'.h₂ 4) :=
      ((((hAz.trans (Can.move zh2)).add (Can.deliver.2 D'.f₂.two)).left (single D'.h₂ 1)).less fun v => by
        by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega)
    have h2_wins1 : Can G (A_z ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single r 1) :=
      h2_four.trans (Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1))
    have hcov_split : ∀ v, A_c v + A_z v + single D'.h₂ 1 v + onSet Knh2 v + D'.P₂ v + D'.P₃ v ≤ C v := fun v => by
      have c := cov' v
      have hon : single D'.h₂ 1 v + onSet Knh2 v ≤ onSet Kout' v := by
        by_cases vh : v = D'.h₂
        · subst v; simp [onSet, single, Knh2, Kout', h2_rest'.1, h2_rest'.2.1]
        · by_cases ko : Kout' v <;> simp [onSet, single, Knh2, vh, ko]
      dsimp only [Kout'] at hon; omega
    let M_c : V → Prop := Join G Knh2 c₁
    by_cases hjc3 : M_c D'.h₃
    · have w2 : Can G (A_c ⊞ onSet Knh2 ⊞ D'.P₃) (single r 1) :=
        ((hAc.left (onSet Knh2 ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D'.f₃ (hjc3.mono fun _ h => h)).more fun v => by
            simp only [addBoard]; omega)
      exact D.deliver_of_can h2_wins1 w2 fun v => by have := hcov_split v; simp only [addBoard]; omega
    by_cases hMc_r : ∃ a, M_c a ∧ G.adj a r
    · obtain ⟨a, ja, ar⟩ := hMc_r
      have nrM : ¬ M_c r := fun h => by have := (eqK ▸ h.last.1.1).last; simp [O, D.root] at this
      have w2 : Can G (A_c ⊞ onSet M_c) (single r 1) :=
        ((hAc.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp ja (.refl c1_Knh2)) ar nrM).more fun v => by simp only [addBoard, M_c]; omega)
      refine D.deliver_of_can h2_wins1 w2 fun v => ?_
      have hc := hcov_split v
      have hm : onSet M_c v ≤ onSet Knh2 v := by
        by_cases hm_v : M_c v
        · simp [onSet, hm_v, hm_v.last]
        · simp [onSet, hm_v]
      simp only [addBoard]; omega
    by_cases hMc_w3 : ∃ a, M_c a ∧ G.adj a D'.w₃
    · obtain ⟨a, ja, aw3⟩ := hMc_w3
      have nw3M : ¬ M_c D'.w₃ := fun h => by have := (eqK ▸ h.last.1.1).last; have := D'.f₃.door.2; unfold O at this; omega
      have c_w3 : Can G (A_c ⊞ onSet M_c) (single D'.w₃ 1) :=
        ((hAc.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp ja (.refl c1_Knh2)) aw3 nw3M).more fun v => by simp only [addBoard, M_c]; omega)
      obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D'.f₃
      have c3_w3 : Can G (D'.P₃ ⊞ single D'.h₃ 1) (single D'.w₃ 1) :=
        (LeafFiveProof.can_half_door x₃h₃ D'.f₃.hw).more fun v => by
          by_cases e : v = x₃
          · subst v; simp [addBoard, single]; omega
          · simp [addBoard, single, e]
      refine D.deliver_of_can h2_wins1 (LeafFiveProof.can_join_door D'.f₃.door.1 c_w3 c3_w3) fun v => ?_
      have hc := hcov_split v
      have hm : onSet M_c v + single D'.h₃ 1 v ≤ onSet Knh2 v := by
        by_cases e : v = D'.h₃
        · subst v; simp [onSet, single, hjc3, h3_Knh2]
        · by_cases hm_v : M_c v
          · simp [onSet, single, e, hm_v, hm_v.last]
          · simp [onSet, single, e, hm_v]
      simp only [addBoard]; omega
    by_cases hMc_w2 : ∃ a, M_c a ∧ G.adj a D'.w₂
    · obtain ⟨a, ja, aw2⟩ := hMc_w2
      have nw2M : ¬ M_c D'.w₂ := fun h => by have := (eqK ▸ h.last.1.1).last; have := D'.f₂.door.2; unfold O at this; omega
      have c_w2 : Can G (A_c ⊞ onSet M_c) (single D'.w₂ 1) :=
        ((hAc.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp ja (.refl c1_Knh2)) aw2 nw2M).more fun v => by simp only [addBoard, M_c]; omega)
      let K₃_m : V → Prop := Join G Knh2 D'.h₃
      have disj_M3 : ∀ v, M_c v → ¬ K₃_m v := fun v a b => hjc3 (a.trans b.symm)
      have hKout'_conn : ∀ x y, Kout' x → Kout' y → Join G Kout' x y := fun x y hx hy =>
        comp_compl_of_shell_one D'.K_conn (fun a b ha ab kb nb => g₁.exitK a b ha ab (eqK ▸ kb) nb) hx.1 hx.2 hy.1 hy.2
      obtain ⟨z₃, h2z₃, jz₃⟩ := (hKout'_conn D'.h₂ D'.h₃ ⟨h2_rest'.1, h2_rest'.2.1⟩ ⟨jh3', h3nR1'⟩).leave_last D'.dh₂₃
      have z3K3 : K₃_m z₃ := (jz₃.mono fun _ h => ⟨h.1, h.2⟩).symm
      have hsplit : Can G (single D'.h₂ 4) (single D'.h₂ 2 ⊞ single D'.h₂ 2) :=
        Can.of_le fun v => by by_cases e : v = D'.h₂ <;> simp [addBoard, single, e]
      have w1_h2 : Can G (single D'.h₂ 2 ⊞ (A_c ⊞ onSet M_c)) (single r 1) :=
        LeafFiveProof.can_join_door D'.f₂.door.1 (Can.move D'.f₂.hw) c_w2
      have w2_h3 : Can G (single D'.h₂ 2 ⊞ (onSet K₃_m ⊞ D'.P₃)) (single r 1) :=
        (((Can.move h2z₃).left (onSet K₃_m ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp z3K3.symm z3K3)).more fun v => by
            simp only [addBoard, K₃_m]; omega)
      have wall : Can G ((A_z ⊞ D'.P₂ ⊞ single D'.h₂ 1) ⊞ (A_c ⊞ onSet M_c) ⊞ (onSet K₃_m ⊞ D'.P₃)) (single r 2) :=
        (((h2_four.trans hsplit).left ((A_c ⊞ onSet M_c) ⊞ (onSet K₃_m ⊞ D'.P₃))).more fun v => by
          simp only [addBoard]; omega).trans
          (((w1_h2.add w2_h3).more fun v => by simp only [addBoard]; omega).less fun v => by
            by_cases e : v = r <;> simp [addBoard, single, e])
      refine Can.deliver.1 (wall.more fun v => ?_)
      have hc := hcov_split v
      have hm : onSet M_c v + onSet K₃_m v ≤ onSet Knh2 v := by
        by_cases hm_v : M_c v
        · simp [onSet, hm_v, disj_M3 v hm_v, hm_v.last]
        · by_cases h3_v : K₃_m v
          · simp [onSet, hm_v, h3_v, h3_v.last]
          · simp [onSet, hm_v, h3_v]
      simp only [addBoard]; omega
    exfalso
    exact hbig' M_c D'.h₂ (fun _ j => j.last.1) (.refl c1_Knh2) ⟨h2_rest'.1, h2_rest'.2.1⟩ (fun j => j.last.2 rfl)
      (fun a b ha ab kb nb => Classical.byContradiction fun bh2 => nb (ha.tail ab ⟨kb, bh2⟩))
      (fun a ha ar => hMc_r ⟨a, ha, ar⟩) (fun a ha aw => hMc_w2 ⟨a, ha, aw⟩) (fun a ha aw => hMc_w3 ⟨a, ha, aw⟩)
  by_cases uh2 : u = D.h₂
  · subst u; exact close_z_h2 D jh₃ rfl g₁.no2 g₁.no3 hbig hu zu hcov
  by_cases uh3 : u = D.h₃
  · subst u; exact close_z_h2 (D.swap23 jh₃) D.K_h₂ rfl g₁.no3 g₁.no2
      (fun M_s ys s1 s2 s3 s4 s5 s6 s7 s8 => hbig M_s ys s1 s2 s3 s4 s5 s6 s8 s7)
      hu zu fun v => by have := hcov v; change A_c v + A_z v + onSet (fun v => D.K v ∧ ¬ R₁ v) v + D.P₃ v + D.P₂ v ≤ C v; omega
  let Pass : V → Prop := fun v => K_out v ∧ v ≠ c₁ ∧ v ≠ u
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₂ ∨ v = D.w₃
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := single c₁ 1 ⊞ single u 1
  have nc_sink : ¬ Sink c₁ := fun hs => by
    have oc := g₁.cK.last
    rcases hs with rfl | rfl | rfl
    · simp [O, D.root] at oc
    · have := D.f₂.door.2; unfold O at oc; omega
    · have := D.f₃.door.2; unfold O at oc; omega
  have nu_sink : ¬ Sink u := fun hs => by
    have ou := hu.1.last
    rcases hs with rfl | rfl | rfl
    · simp [O, D.root] at ou
    · have := D.f₂.door.2; unfold O at ou; omega
    · have := D.f₃.door.2; unfold O at ou; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have vc : v ≠ c₁ := fun e => nc_sink (e ▸ hs)
    have vu : v ≠ u := fun e => nu_sink (e ▸ hs)
    simp [sup, addBoard, single, vc, vu]
  rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨Rm, hR0, hcut⟩
  · have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₂ ∨ v = D.w₃ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₂ ∨ v = D.w₃ <;> simp [Sink, h]).trans mhit
    have hflow : Delivers G (single c₁ 2 ⊞ single u 2 ⊞ onSet Pass ⊞ D.P₂ ⊞ D.P₃) r 2 := by
      refine LeafFiveProof.flow2_wins D.f₂ D.f₃ D.dw₂₃ D.dh₂₃ D.root sup Pass (fun v => ?_) m madj mstop mhit' mcap mbal
      have h2sup : 2 * sup v = single c₁ 2 v + single u 2 v := by
        simp only [sup, addBoard, Nat.mul_add, two_mul_single_7b]
      simp only [addBoard]
      by_cases hp : Pass v <;> simp only [onSet, hp, if_true, if_false] <;> omega
    have hput_c1 : Can G (A_c ⊞ single c₁ 1) (single c₁ 2) :=
      (hAc.left (single c₁ 1)).less fun v => by by_cases e : v = c₁ <;> simp [addBoard, single, e]
    have hput_u : Can G (A_z ⊞ single u 1) (single u 2) :=
      ((hAz.trans (Can.move zu)).left (single u 1)).less fun v => by by_cases e : v = u <;> simp [addBoard, single, e]
    have tot := ((hput_c1.add hput_u).left (onSet Pass ⊞ D.P₂ ⊞ D.P₃)).trans
      ((Can.deliver.2 hflow).more fun v => by simp only [addBoard]; omega)
    refine Can.deliver.1 (tot.more fun v => ?_)
    have hc := hcov v
    have hon : single c₁ 1 v + single u 1 v + onSet Pass v ≤ onSet K_out v := by
      by_cases vc : v = c₁
      · subst v; simp [onSet, single, Pass, K_out, g₁.cK, g₁.nc, hu.2.2.symm]
      · by_cases vu : v = u
        · subst v; simp [onSet, single, Pass, K_out, hu.1, hu.2.1, vc]
        · by_cases ko : K_out v <;> simp [onSet, single, Pass, vc, vu, ko]
    dsimp only [K_out] at hon; simp only [addBoard]; omega
  · exfalso
    let R' : V → Prop := fun v => Rm v ∧ K_out v
    let bf : V → Nat := fun w => if ¬ Rm w ∧ ∃ a, Rm a ∧ G.adj a w then
      (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0
    let B : Nat := total G.verts bf
    have hB_le : total G.verts (fun v => if ¬ Rm v then sup v else 0) + B ≤ 1 := by
      have : total G.verts (fun v => if ¬ Rm v then sup v else 0) + B < 2 := hcut; omega
    have hB_no_sink : B = 0 → (∀ a, R' a → ¬ G.adj a r) ∧ (∀ a, R' a → ¬ G.adj a D.w₂) ∧
        (∀ a, R' a → ¬ G.adj a D.w₃) ∧ (∀ a b, R' a → G.adj a b → Pass b → ¬ Rm b → False) := fun hB0 => by
      refine ⟨fun a ha ar => ?_, fun a ha aw => ?_, fun a ha aw => ?_, fun a b ha ab pb nrb => ?_⟩
      · have hnr : ¬ Rm r := fun h => hR0 r h (.inl rfl)
        have hle := le_total_of_mem (f := bf) (G.complete r)
        have h1 : ¬ Rm r ∧ ∃ a, Rm a ∧ G.adj a r := ⟨hnr, a, ha.1, ar⟩
        have hs : Sink r := .inl rfl
        have hv : bf r = 2 := by simp [bf, h1, hs, cs]
        dsimp only [B] at hB0; omega
      · have hnw : ¬ Rm D.w₂ := fun h => hR0 D.w₂ h (.inr (.inl rfl))
        have hle := le_total_of_mem (f := bf) (G.complete D.w₂)
        have h1 : ¬ Rm D.w₂ ∧ ∃ a, Rm a ∧ G.adj a D.w₂ := ⟨hnw, a, ha.1, aw⟩
        have hs : Sink D.w₂ := .inr (.inl rfl)
        have hv : bf D.w₂ = 1 := by simp only [bf, if_pos h1, if_pos hs, cs, if_neg D.w_ne_r.2.1]
        dsimp only [B] at hB0; omega
      · have hnw : ¬ Rm D.w₃ := fun h => hR0 D.w₃ h (.inr (.inr rfl))
        have hle := le_total_of_mem (f := bf) (G.complete D.w₃)
        have h1 : ¬ Rm D.w₃ ∧ ∃ a, Rm a ∧ G.adj a D.w₃ := ⟨hnw, a, ha.1, aw⟩
        have hs : Sink D.w₃ := .inr (.inr rfl)
        have hv : bf D.w₃ = 1 := by simp only [bf, if_pos h1, if_pos hs, cs, if_neg D.w_ne_r.2.2.1]
        dsimp only [B] at hB0; omega
      · have ns : ¬ Sink b := fun hs => by
          have ob := pb.1.1.last
          rcases hs with rfl | rfl | rfl
          · simp [O, D.root] at ob
          · have := D.f₂.door.2; unfold O at ob; omega
          · have := D.f₃.door.2; unfold O at ob; omega
        have hle := le_total_of_mem (f := bf) (G.complete b)
        have h1 : ¬ Rm b ∧ ∃ a, Rm a ∧ G.adj a b := ⟨nrb, a, ha.1, ab⟩
        have hv : bf b = 1 := by simp only [bf, if_pos h1, if_neg ns, if_pos pb]
        dsimp only [B] at hB0; omega
    by_cases hc1 : Rm c₁
    · by_cases huR : Rm u
      · have cutR' : sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w) +
            (if ∃ a, R' a ∧ G.adj a r then 2 else 0) +
            (if ∃ a, R' a ∧ G.adj a D.w₂ then 1 else 0) +
            (if ∃ a, R' a ∧ G.adj a D.w₃ then 1 else 0) ≤ 1 := by
          have eq_lhs : sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w) +
              (if ∃ a, R' a ∧ G.adj a r then 2 else 0) +
              (if ∃ a, R' a ∧ G.adj a D.w₂ then 1 else 0) +
              (if ∃ a, R' a ∧ G.adj a D.w₃ then 1 else 0) =
              total G.verts (fun w =>
                (if ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w then 1 else 0) +
                (if w = r then (if ∃ a, R' a ∧ G.adj a r then 2 else 0) else 0) +
                (if w = D.w₂ then (if ∃ a, R' a ∧ G.adj a D.w₂ then 1 else 0) else 0) +
                (if w = D.w₃ then (if ∃ a, R' a ∧ G.adj a D.w₃ then 1 else 0) else 0)) := by
            rw [total_add, total_add, total_add,
              total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₂),
              total_ite_eq G.nodup (G.complete D.w₃)]
            unfold sites; congr 3
            exact total_congr fun w _ => by by_cases h : ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w <;> simp [h]
          have le_B : total G.verts (fun w =>
                (if ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w then 1 else 0) +
                (if w = r then (if ∃ a, R' a ∧ G.adj a r then 2 else 0) else 0) +
                (if w = D.w₂ then (if ∃ a, R' a ∧ G.adj a D.w₂ then 1 else 0) else 0) +
                (if w = D.w₃ then (if ∃ a, R' a ∧ G.adj a D.w₃ then 1 else 0) else 0)) ≤ B := by
            refine total_le_total fun w _ => ?_
            have nr_K : ¬ K_out r := fun k => by have := k.1.last; simp [O, D.root] at this
            have nw2_K : ¬ K_out D.w₂ := fun k => by have := k.1.last; have := D.f₂.door.2; unfold O at this; omega
            have nw3_K : ¬ K_out D.w₃ := fun k => by have := k.1.last; have := D.f₃.door.2; unfold O at this; omega
            by_cases wr : w = r
            · subst w; have hnr : ¬ Rm r := fun h => hR0 r h (.inl rfl)
              simp only [bf, nr_K, D.w_ne_r.2.1.symm, D.w_ne_r.2.2.1.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ a, R' a ∧ G.adj a r
              · obtain ⟨a, ha, ar⟩ := ex
                have h1 : ∃ a, R' a ∧ G.adj a r := ⟨a, ha, ar⟩
                have h2 : ¬ Rm r ∧ ∃ a, Rm a ∧ G.adj a r := ⟨hnr, a, ha.1, ar⟩
                have hs : Sink r := .inl rfl
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, ite_true]; omega
              · simp only [if_neg ex]; omega
            · by_cases ww2 : w = D.w₂
              · subst w; have hnw : ¬ Rm D.w₂ := fun h => hR0 D.w₂ h (.inr (.inl rfl))
                simp only [bf, nw2_K, D.w_ne_r.2.1, D.dw₂₃, false_and, and_false, if_false, ite_true]
                by_cases ex : ∃ a, R' a ∧ G.adj a D.w₂
                · obtain ⟨a, ha, aw⟩ := ex
                  have h1 : ∃ a, R' a ∧ G.adj a D.w₂ := ⟨a, ha, aw⟩
                  have h2 : ¬ Rm D.w₂ ∧ ∃ a, Rm a ∧ G.adj a D.w₂ := ⟨hnw, a, ha.1, aw⟩
                  have hs : Sink D.w₂ := .inr (.inl rfl)
                  simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
                · simp only [if_neg ex]; omega
              · by_cases ww3 : w = D.w₃
                · subst w; have hnw : ¬ Rm D.w₃ := fun h => hR0 D.w₃ h (.inr (.inr rfl))
                  simp only [bf, nw3_K, D.w_ne_r.2.2.1, D.dw₂₃.symm, false_and, and_false, if_false, ite_true]
                  by_cases ex : ∃ a, R' a ∧ G.adj a D.w₃
                  · obtain ⟨a, ha, aw⟩ := ex
                    have h1 : ∃ a, R' a ∧ G.adj a D.w₃ := ⟨a, ha, aw⟩
                    have h2 : ¬ Rm D.w₃ ∧ ∃ a, Rm a ∧ G.adj a D.w₃ := ⟨hnw, a, ha.1, aw⟩
                    have hs : Sink D.w₃ := .inr (.inr rfl)
                    simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.2.1]; omega
                  · simp only [if_neg ex]; omega
                · simp only [bf, wr, ww2, ww3, if_false]
                  by_cases hw : ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w
                  · obtain ⟨nr'w, kw, a, ha, aw⟩ := hw
                    have h1 : ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w := ⟨nr'w, kw, a, ha, aw⟩
                    have nrw : ¬ Rm w := fun hr => nr'w ⟨hr, kw⟩
                    have wc : w ≠ c₁ := fun e => nrw (e ▸ hc1)
                    have wu : w ≠ u := fun e => nrw (e ▸ huR)
                    have h2 : ¬ Rm w ∧ ∃ a, Rm a ∧ G.adj a w := ⟨nrw, a, ha.1, aw⟩
                    have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww2 ww3)
                    have hp : Pass w := ⟨kw, wc, wu⟩
                    simp only [if_pos h1, if_pos h2, if_neg ns, if_pos hp]; omega
                  · simp only [if_neg hw]; omega
          omega
        have not_both : ¬ (R' D.h₂ ∧ R' D.h₃) := fun ⟨a, b⟩ => by
          have t2 : ∃ a, R' a ∧ G.adj a D.w₂ := ⟨D.h₂, a, D.f₂.hw⟩
          have t3 : ∃ a, R' a ∧ G.adj a D.w₃ := ⟨D.h₃, b, D.f₃.hw⟩
          rw [if_pos t2, if_pos t3] at cutR'; omega
        obtain ⟨y, hyK, nyR'⟩ : ∃ y, K_out y ∧ ¬ R' y := by
          by_cases h2 : R' D.h₂
          · exact ⟨D.h₃, ⟨jh₃, h3_nR1⟩, fun h3 => not_both ⟨h2, h3⟩⟩
          · exact ⟨D.h₂, ⟨D.K_h₂, h2_nR1⟩, h2⟩
        obtain ⟨u₀, c', _, u0R', c'out, nc'R', u0c'⟩ := (hKout_conn c₁ y ⟨g₁.cK, g₁.nc⟩ hyK).cross ⟨hc1, g₁.cK, g₁.nc⟩ nyR'
        have c'_bd : ¬ R' c' ∧ K_out c' ∧ ∃ a, R' a ∧ G.adj a c' := ⟨nc'R', c'out, u₀, u0R', u0c'⟩
        have bd1 : 1 ≤ sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w) := by
          have := sites_drop (G := G) (p := fun w => ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w) c'_bd; omega
        refine hbig R' c' (fun _ h => h.2) ⟨hc1, g₁.cK, g₁.nc⟩ c'out nc'R' ?_ ?_ ?_ ?_
        · intro a b ha ab kb nb
          apply Classical.byContradiction; intro bc
          have h1 := sites_drop (G := G) (p := fun w => ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w) c'_bd
          have h2 := sites_drop (G := G)
            (p := fun w => (¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w) ∧ w ≠ c') (a := b) ⟨⟨nb, kb, a, ha, ab⟩, bc⟩
          omega
        · intro a ha ar; have h : ∃ a, R' a ∧ G.adj a r := ⟨a, ha, ar⟩; rw [if_pos h] at cutR'; omega
        · intro a ha aw; have h : ∃ a, R' a ∧ G.adj a D.w₂ := ⟨a, ha, aw⟩; rw [if_pos h] at cutR'; omega
        · intro a ha aw; have h : ∃ a, R' a ∧ G.adj a D.w₃ := ⟨a, ha, aw⟩; rw [if_pos h] at cutR'; omega
      · have h1 := le_total_of_mem (f := fun v => if ¬ Rm v then sup v else 0) (G.complete u)
        have h2 : (if ¬ Rm u then sup u else 0) = 1 := by simp [huR, sup, addBoard, single, hu.2.2]
        have hB0 : B = 0 := by omega
        obtain ⟨noR', no2', no3', noPass⟩ := hB_no_sink hB0
        exact hbig R' u (fun _ h => h.2) ⟨hc1, g₁.cK, g₁.nc⟩ ⟨hu.1, hu.2.1⟩ (fun h => huR h.1)
          (fun a b ha ab kb nb => Classical.byContradiction fun bu =>
            noPass a b ha ab ⟨kb, fun e => nb ⟨e ▸ hc1, kb⟩, bu⟩ (fun hr => nb ⟨hr, kb⟩))
          noR' no2' no3'
    · by_cases huR : Rm u
      · have h1 := le_total_of_mem (f := fun v => if ¬ Rm v then sup v else 0) (G.complete c₁)
        have h2 : (if ¬ Rm c₁ then sup c₁ else 0) = 1 := by simp [hc1, sup, addBoard, single, hu.2.2.symm]
        have hB0 : B = 0 := by omega
        obtain ⟨noR', no2', no3', noPass⟩ := hB_no_sink hB0
        let U' : V → Prop := fun v => R₁ v ∨ R' v
        have g' : GoodCut7B3 D U' c₁ := by
          refine ⟨fun v hv => hv.elim (g₁.sub v) (fun h => h.2.1),
            fun v hv => .inl (g₁.has1 v hv), g₁.cK, fun h => h.elim g₁.nc (fun h => hc1 h.1),
            ?_, fun a ha ar => ha.elim (fun h => g₁.noR a h ar) (fun h => noR' a h ar),
            fun a ha aw => ha.elim (fun h => g₁.no2 a h aw) (fun h => no2' a h aw),
            fun a ha aw => ha.elim (fun h => g₁.no3 a h aw) (fun h => no3' a h aw)⟩
          intro a b ha ab kb nb
          have nb1 : ¬ R₁ b := fun h => nb (.inl h)
          have nbr : ¬ Rm b := fun h => nb (.inr ⟨h, kb, nb1⟩)
          rcases ha with ha1 | har
          · exact g₁.exitK a b ha1 ab kb nb1
          · apply Classical.byContradiction; intro bc
            exact noPass a b har ab ⟨⟨kb, nb1⟩, bc, fun e => nbr (e ▸ huR)⟩ nbr
        have strict : sites G R₁ < sites G U' := by
          have d := sites_drop (G := G) (p := U') (a := u) (.inr ⟨huR, hu.1, hu.2.1⟩)
          have le : sites G R₁ ≤ sites G (fun v => U' v ∧ v ≠ u) :=
            sites_mono fun v hv => ⟨.inl hv, fun e => hu.2.1 (e ▸ hv)⟩
          omega
        have := hmax U' c₁ g'; omega
      · have ge2 : 2 ≤ total G.verts (fun v => if ¬ Rm v then sup v else 0) := by
          have hle := total_le_total (xs := G.verts)
            (f := fun v => (if v = c₁ then 1 else 0) + (if v = u then 1 else 0))
            (g := fun v => if ¬ Rm v then sup v else 0) (fun v _ => by
              by_cases vc : v = c₁
              · subst v; simp [hc1, sup, addBoard, single, hu.2.2.symm]
              · by_cases vu : v = u
                · subst v; simp [huR, sup, addBoard, single, vc]
                · simp [vc, vu])
          rw [total_add, total_ite_eq G.nodup (G.complete c₁), total_ite_eq G.nodup (G.complete u)] at hle; omega
        omega

/-- Split `P₁` into two pairs `(a₁, b₁)` (`a₁ = b₁` allowed for a stack) inside `K`. -/
theorem split_full_pairs (D : FFFHs G r C) {P : Board V} {h w : V} (fg : FullAt G r C P h w) :
    ∃ a b, (∀ v, single a 2 v + single b 2 v ≤ P v) ∧ G.adj a h ∧ G.adj b h := by
  classical
  obtain ⟨a, b, hab⟩ := two_units (G := G) (U := fun v => P v / 2) (half_four fg.four fg.even)
  have ha1 : 1 ≤ P a := by have := hab a; simp [single] at this; omega
  have hb1 : 1 ≤ P b := by have := hab b; simp [single] at this; omega
  refine ⟨a, b, fun v => ?_, fg.near a ha1, fg.near b hb1⟩
  have hv := hab v; have ev := fg.even v
  by_cases va : v = a
  · by_cases vb : v = b
    · simp only [single, if_pos va, if_pos vb] at hv ⊢; omega
    · simp only [single, if_pos va, if_neg vb] at hv ⊢; omega
  · by_cases vb : v = b
    · simp only [single, if_neg va, if_pos vb] at hv ⊢; omega
    · simp only [single, if_neg va, if_neg vb] at hv ⊢; omega

/-- For any two cuts `(U₁, c₁), (U₂, c₂)` in `K` missing `h₃`, `U₁` and `U₂` are disjoint AND `¬ U₂ c₁ ∧ ¬ U₁ c₂`! -/
theorem disj_and_c_out (D : FFFHs G r C) (jh₃ : D.K D.h₃) {U₁ U₂ : V → Prop} {c₁ c₂ : V}
    (sub1 : ∀ v, U₁ v → D.K v) (sub2 : ∀ v, U₂ v → D.K v)
    (h1U : U₁ D.h₁) (h2U : U₂ D.h₂) (nh1_2 : ¬ U₂ D.h₁) (nh2_1 : ¬ U₁ D.h₂)
    (nh3_1 : ¬ U₁ D.h₃) (nh3_2 : ¬ U₂ D.h₃)
    (conn1 : ∀ v, U₁ v → Join G U₁ D.h₁ v) (conn2 : ∀ v, U₂ v → Join G U₂ D.h₂ v)
    (ex1 : ∀ u v, U₁ u → G.adj u v → D.K v → ¬ U₁ v → v = c₁)
    (ex2 : ∀ u v, U₂ u → G.adj u v → D.K v → ¬ U₂ v → v = c₂) :
    (∀ v, U₁ v → ¬ U₂ v) ∧ ¬ U₂ c₁ ∧ ¬ U₁ c₂ := by
  have nboth : ¬ (U₂ c₁ ∧ U₁ c₂) := fun ⟨h21, h12⟩ => by
    obtain ⟨u, v, _, hu, kv, nv, uv⟩ := Join.cross (U := fun x => U₁ x ∨ U₂ x)
      (D.K_conn D.h₁ D.h₃ D.K_h₁ jh₃) (.inl h1U) (fun h => h.elim nh3_1 nh3_2)
    rcases hu with hu1 | hu2
    · exact nv (.inr ((ex1 u v hu1 uv kv fun h => nv (.inl h)) ▸ h21))
    · exact nv (.inl ((ex2 u v hu2 uv kv fun h => nv (.inr h)) ▸ h12))
  have disj : ∀ v, U₁ v → ¬ U₂ v := fun v v1 v2 => by
    obtain ⟨a, b, _, ha, hb1, nb2, ab⟩ := Join.cross (U := U₂) (conn1 v v1).symm v2 nh1_2
    have c2_in_1 : U₁ c₂ := (ex2 a b ha ab (sub1 b hb1) nb2) ▸ hb1
    obtain ⟨a', b', _, ha', hb2, nb1, ab'⟩ := Join.cross (U := U₁) (conn2 v v2).symm v1 nh2_1
    have c1_in_2 : U₂ c₁ := (ex1 a' b' ha' ab' (sub2 b' hb2) nb1) ▸ hb2
    exact nboth ⟨c1_in_2, c2_in_1⟩
  have nc1_2 : ¬ U₂ c₁ := fun h21 => by
    obtain ⟨u, v, _, hu, kv, nv, uv⟩ := Join.cross (U := U₁) (D.K_conn D.h₁ D.h₂ D.K_h₁ D.K_h₂) h1U nh2_1
    have vc1 : v = c₁ := ex1 u v hu uv kv nv
    have u_eq_c2 : u = c₂ := ex2 c₁ u h21 (vc1 ▸ G.symm uv) (sub1 u hu) (disj u hu)
    exact nboth ⟨h21, u_eq_c2 ▸ hu⟩
  have nc2_1 : ¬ U₁ c₂ := fun h12 => by
    obtain ⟨u, v, _, hu, kv, nv, uv⟩ := Join.cross (U := U₂) (D.K_conn D.h₂ D.h₁ D.K_h₂ D.K_h₁) h2U nh1_2
    have vc2 : v = c₂ := ex2 u v hu uv kv nv
    have u_eq_c1 : u = c₁ := ex1 c₂ u h12 (vc2 ▸ G.symm uv) (sub2 u hu) (fun h1 => disj u h1 hu)
    exact nboth ⟨u_eq_c1 ▸ hu, h12⟩
  exact ⟨disj, nc1_2, nc2_1⟩

/-- Helper: in a maximal `GoodCut7B3 D R₁ c₁`, if `z` misses `K`, `c₁ = h₁` delivers `2`. -/
theorem close_ci_eq_hi_noz (D : FFFHs G r C) (jh₃ : D.K D.h₃) (nh₄ : ¬ D.K D.h₄)
    {R₁ : V → Prop} {c₁ : V} (g₁ : GoodCut7B3 D R₁ c₁) (hc1 : c₁ = D.h₁)
    (noz : ∀ u, D.K u → ¬ G.adj u D.z) : Delivers G C r 2 := by
  classical
  let K₄ : V → Prop := Join G D.O D.h₄
  have disjK4 : ∀ v, D.K v → ¬ K₄ v := fun v a b => nh₄ (a.trans b.symm)
  obtain ⟨a₁, b₁, hle1, a₁h₁, b₁h₁⟩ := D.split_full_pairs D.f₁
  have ha1 : R₁ a₁ := g₁.has1 a₁ (by have := hle1 a₁; simp [single] at this; omega)
  let M_a : V → Prop := Join G R₁ a₁
  have h1r : D.h₁ ≠ r := fun e => by have := D.f₁.hub; rw [e, D.root] at this; omega
  have nrMa : ¬ M_a r := fun h => by have := (g₁.sub r h.last).last; simp [O, D.root] at this
  obtain ⟨u, t, hu, nt, ut, th1, _⟩ := cutless_of_two D.conn M_a D.h₁ h1r ⟨a₁, .refl ha1⟩ nrMa (fun _ _ => id)
  have hntR : ¬ R₁ t := fun rt => nt (hu.tail ut rt)
  have hntK : ¬ D.K t := fun kt => th1 ((g₁.exitK u t hu.last ut kt hntR).trans hc1)
  have ct : C t = 0 := (D.not_O_iff_zero t).1 fun ot => hntK ((g₁.sub u hu.last).tail ut ot)
  have nw1M : ¬ M_a D.w₁ := fun h => by have := (g₁.sub D.w₁ h.last).last; have := D.f₁.door.2; unfold O at this; omega
  have nw4M : ¬ M_a D.w₄ := fun h => by have := (g₁.sub D.w₄ h.last).last; have := D.door₄.2; unfold O at this; omega
  rcases D.only_zero t ct with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd ut (g₁.noR u hu.last)
  · have ca : Can G (onSet M_a ⊞ single a₁ 2) (single D.w₁ 1) :=
      (go (Join.in_comp hu (.refl ha1)) ut nw1M).more fun v => by
        by_cases e : v = a₁
        · subst v; simp [addBoard, onSet, single, M_a, Join.refl ha1]
        · simp [addBoard, single, e, M_a]
    have cb : Can G (single b₁ 2 ⊞ single D.h₁ 1) (single D.w₁ 1) := LeafFiveProof.can_half_door b₁h₁ D.f₁.hw
    have w1 : Can G (onSet M_a ⊞ D.P₁ ⊞ single D.h₁ 1) (single r 1) :=
      (LeafFiveProof.can_join_door D.f₁.door.1 ca cb).more fun v => by
        have hp := hle1 v; simp only [addBoard]; omega
    have w2 := D.rest_wins_one_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 (fun v kv _ _ => noz v kv)
    refine D.deliver_of_can w1 w2 fun v => ?_
    have cov := D.cover v
    by_cases vh : v = D.h₁
    · subst v
      have nm : ¬ M_a D.h₁ := fun h => g₁.nc (hc1.symm ▸ h.last)
      have nk : ¬ (D.K D.h₁ ∧ ¬ R₁ D.h₁ ∧ D.h₁ ≠ c₁) := fun h => h.2.2 hc1.symm
      have oh := D.O_h₁; simp only [O] at oh
      simp only [addBoard, onSet, single, ite_true, if_neg nm, if_neg nk, if_pos oh] at cov ⊢; omega
    · by_cases hm : M_a v
      · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 hm.last
        have ov := (g₁.sub v hm.last).last; simp only [O] at ov
        simp only [addBoard, onSet, single, if_neg vh, if_pos hm, if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
        · have ov := hk.1.last; simp only [O] at ov
          simp only [addBoard, onSet, single, if_neg vh, if_neg hm, if_pos hk, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, single, if_neg vh, if_neg hm, if_neg hk] at cov ⊢; omega
  · exact absurd ut (g₁.no2 u hu.last)
  · exact absurd ut (g₁.no3 u hu.last)
  · have ca : Can G (onSet M_a ⊞ single a₁ 2) (single D.w₄ 1) :=
      (go (Join.in_comp hu (.refl ha1)) ut nw4M).more fun v => by
        by_cases e : v = a₁
        · subst v; simp [addBoard, onSet, single, M_a, Join.refl ha1]
        · simp [addBoard, single, e, M_a]
    have w1 : Can G (onSet M_a ⊞ D.P₁ ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
      (LeafFiveProof.can_join_door D.door₄.1 ca (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)).more fun v => by
        have hp := hle1 v; simp only [addBoard]; omega
    have w2 := D.out_wins_one_K23 jh₃ g₁.exitK g₁.no2 g₁.no3
    refine D.deliver_of_can w1 w2 fun v => ?_
    have cov := D.cover v
    by_cases vh : v = D.h₄
    · subst v
      have nm : ¬ M_a D.h₄ := fun h => nh₄ (g₁.sub D.h₄ h.last)
      have nk : ¬ (D.K D.h₄ ∧ ¬ R₁ D.h₄) := fun h => nh₄ h.1
      have oh := D.O_h₄; simp only [O] at oh
      simp only [addBoard, onSet, single, ite_true, if_neg nm, if_neg nk, if_pos oh] at cov ⊢; omega
    · by_cases hm : M_a v
      · have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => h.2 hm.last
        have ov := (g₁.sub v hm.last).last; simp only [O] at ov
        simp only [addBoard, onSet, single, if_neg vh, if_pos hm, if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hk : D.K v ∧ ¬ R₁ v
        · have ov := hk.1.last; simp only [O] at ov
          simp only [addBoard, onSet, single, if_neg vh, if_neg hm, if_pos hk, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, single, if_neg vh, if_neg hm, if_neg hk] at cov ⊢; omega
  · exact absurd ut (noz u (g₁.sub u hu.last))

/-- Helper: if `N(K) ⊆ {w₁, w₂, w₃}` (`K` misses `r, w₄, z`), delivers `2` to `r` via `GoodCut7B3` + 3-coding `L3`! -/
theorem close_K_only_w123 (D : FFFHs G r C) (jh₃ : D.K D.h₃) (nh₄ : ¬ D.K D.h₄)
    (K_nr : ∀ u, D.K u → ¬ G.adj u r)
    (K_nw4 : ∀ u, D.K u → ¬ G.adj u D.w₄)
    (K_nz : ∀ u, D.K u → ¬ G.adj u D.z) : Delivers G C r 2 := by
  classical
  -- Extract maximal `GoodCut7B3` for all three rotations!
  rcases D.goodCut7B3_or_win jh₃ with w | ex1; · exact w
  obtain ⟨R₁, c₁, g₁, max1⟩ := D.exists_max_goodCut7B3 ex1
  have j23 : D.swap12.K D.swap12.h₃ := D.j12.symm.trans jh₃
  have nh4_2 : ¬ D.swap12.K D.swap12.h₄ := fun h => nh₄ (D.j12.trans h)
  rcases D.swap12.goodCut7B3_or_win j23 with w | ex2; · exact w
  obtain ⟨R₂, c₂, g₂, max2⟩ := D.swap12.exists_max_goodCut7B3 ex2
  have j32 : (D.swap13 jh₃).K (D.swap13 jh₃).h₃ := jh₃.symm.trans D.j12
  have nh4_3 : ¬ (D.swap13 jh₃).K (D.swap13 jh₃).h₄ := fun h => nh₄ (jh₃.trans h)
  rcases (D.swap13 jh₃).goodCut7B3_or_win j32 with w | ex3; · exact w
  obtain ⟨R₃, c₃, g₃, max3⟩ := (D.swap13 jh₃).exists_max_goodCut7B3 ex3
  -- Clear `c_i = h_i` for `i = 1, 2, 3`!
  by_cases hc1 : c₁ = D.h₁; · exact D.close_ci_eq_hi_noz jh₃ nh₄ g₁ hc1 K_nz
  by_cases hc2 : c₂ = D.h₂; · exact D.swap12.close_ci_eq_hi_noz j23 nh4_2 g₂ hc2 (fun u hu => K_nz u (D.j12.trans hu))
  by_cases hc3 : c₃ = D.h₃; · exact (D.swap13 jh₃).close_ci_eq_hi_noz j32 nh4_3 g₃ hc3 (fun u hu => K_nz u (jh₃.trans hu))
  -- Reusable per-rotation normalizer: extracts `Far_i` with `N(Far_i) ⊆ Far_i ∪ {h_i, w_i}`,
  -- `K \ (Far_i ∪ {h_i})` missing `w_i`, and `a_i ∈ U_i \ (Far_i ∪ {h_i})`!
  have norm_rot : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : ∀ v, D'.K v ↔ D.K v)
      (eqw4 : D'.w₄ = D.w₄) (eqz : D'.z = D.z)
      {R : V → Prop} {c : V} (g : GoodCut7B3 D' R c)
      (hmax : ∀ R' c', GoodCut7B3 D' R' c' → sites G R' ≤ sites G R) (hch : c ≠ D'.h₁),
      Delivers G C r 2 ∨
      ∃ (U Far : V → Prop) (a : V),
        (∀ v, U v → R v) ∧ U D'.h₁ ∧ (∀ v, U v → Join G U D'.h₁ v) ∧
        (∀ u v, U u → G.adj u v → D'.K v → ¬ U v → v = c) ∧
        (∀ v, Far v → U v ∧ v ≠ D'.h₁) ∧
        (U a ∧ a ≠ D'.h₁ ∧ ¬ Far a) ∧
        (∀ u v, Far u → G.adj u v → Far v ∨ v = D'.h₁ ∨ v = D'.w₁) ∧
        (∀ u, D'.K u → ¬ Far u → u ≠ D'.h₁ → ¬ G.adj u D'.w₁) := by
    intro D' jh3' eqK eqw4 eqz R c g hmax hch
    obtain ⟨a, b, hle, ah, bh⟩ := D'.split_full_pairs D'.f₁
    have haR : R a := g.has1 a (by have := hle a; simp [single] at this; omega)
    have hbR : R b := g.has1 b (by have := hle b; simp [single] at this; omega)
    have hhR : R D'.h₁ := Classical.byContradiction fun n => hch (g.exitK a D'.h₁ haR ah D'.K_h₁ n).symm
    let U : V → Prop := Join G R D'.h₁
    have haU : U a := (Join.refl hhR).tail (G.symm ah) haR
    have hbU : U b := (Join.refl hhR).tail (G.symm bh) hbR
    have ah_ne : a ≠ D'.h₁ := fun e => G.irrefl _ (e ▸ ah)
    have bh_ne : b ≠ D'.h₁ := fun e => G.irrefl _ (e ▸ bh)
    have U_exitK : ∀ u v, U u → G.adj u v → D'.K v → ¬ U v → v = c := fun u v hu uv kv nv =>
      g.exitK u v hu.last uv kv fun rv => nv (hu.tail uv rv)
    let U_nh : V → Prop := fun v => U v ∧ v ≠ D'.h₁
    let Far : V → Prop := fun v => U_nh v ∧ ∃ u, Join G U_nh v u ∧ G.adj u D'.w₁
    let Y : V → Prop := fun v => U_nh v ∧ ¬ Far v
    have out_win' := D'.out_wins_one_K23 jh3' g.exitK g.no2 g.no3
    have rest_win' := D'.rest_wins_one_K23 jh3' g.cK g.nc g.exitK g.no2 g.no3
      (fun u ku _ _ => eqz.symm ▸ K_nz u ((eqK u).1 ku))
    -- 1. Clear `a ∈ Far` or `b ∈ Far` (`U ⊞ P₁ → r (1)` + `out_win'`!)
    have clear_in_Far : ∀ {x y : V}, (∀ v, single x 2 v + single y 2 v ≤ D'.P₁ v) →
        G.adj y D'.h₁ → Far x → Delivers G C r 2 := fun {x y} hxy yh ⟨hxnh, u, ju, uw1⟩ => by
      have nw1U : ¬ U_nh D'.w₁ := fun h => by have := (g.sub D'.w₁ h.1.last).last; have := D'.f₁.door.2; unfold O at this; omega
      have sx : Can G (onSet U_nh ⊞ single x 2) (single D'.w₁ 1) :=
        (go ju uw1 nw1U).more fun v => by
          by_cases e : v = x
          · subst v; simp [addBoard, onSet, single, hxnh]
          · simp [addBoard, single, e]
      have sy : Can G (single y 2 ⊞ single D'.h₁ 1) (single D'.w₁ 1) := LeafFiveProof.can_half_door yh D'.f₁.hw
      have w1 : Can G (onSet U ⊞ D'.P₁) (single r 1) :=
        (LeafFiveProof.can_join_door D'.f₁.door.1 sx sy).more fun v => by
          have hp := hxy v
          have hon : onSet U_nh v + single D'.h₁ 1 v ≤ onSet U v := by
            by_cases vh : v = D'.h₁
            · subst v; simp [onSet, single, U_nh, U, Join.refl hhR]
            · by_cases hv : U v <;> simp [onSet, single, U_nh, vh, hv]
          simp only [addBoard]; omega
      refine D'.deliver_of_can w1 out_win' fun v => ?_
      have cov := D'.cover v
      by_cases hu : U v
      · have no : ¬ (D'.K v ∧ ¬ R v) := fun h => h.2 hu.last
        have ov := (g.sub v hu.last).last; simp only [O] at ov
        simp only [addBoard, onSet, if_pos hu, if_neg no, if_pos ov] at cov ⊢; omega
      · by_cases ho : D'.K v ∧ ¬ R v
        · have ov := ho.1.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg hu, if_pos ho, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, if_neg hu, if_neg ho] at cov ⊢; omega
    by_cases haF : Far a; · exact .inl (clear_in_Far hle bh haF)
    by_cases hbF : Far b; · exact .inl (clear_in_Far (fun v => by have := hle v; omega) ah hbF)
    -- 2. By 2-connectivity (`cutless_of_two`), `Join G Y a` MUST touch `c`!
    let Ya : V → Prop := Join G Y a
    have haY : Y a := ⟨⟨haU, ah_ne⟩, haF⟩
    have h1r' : D'.h₁ ≠ r := fun e => by have := D'.f₁.hub; rw [e, D'.root] at this; omega
    have nrYa : ¬ Ya r := fun h => by have := (g.sub r h.last.1.1.last).last; simp [O, D'.root] at this
    obtain ⟨ua, t, jua, nt, uat, th1, _⟩ := cutless_of_two D'.conn Ya D'.h₁ h1r' ⟨a, .refl haY⟩ nrYa (fun _ _ => id)
    have t_eq_c : t = c := by
      have nY : ¬ Y t := fun yt => nt (jua.tail uat yt)
      by_cases kt : D'.K t
      · by_cases ut : U t
        · exfalso
          have tnh : U_nh t := ⟨ut, th1⟩
          have tF : Far t := Classical.byContradiction fun nf => nY ⟨tnh, nf⟩
          exact jua.last.2 ⟨jua.last.1, tF.2.choose, (Join.refl jua.last.1).tail uat tnh |>.trans tF.2.choose_spec.1,
            tF.2.choose_spec.2⟩
        · exact U_exitK ua t jua.last.1.1 uat kt ut
      · exfalso
        have ct : C t = 0 := (D'.not_O_iff_zero t).1 fun ot => kt ((g.sub ua jua.last.1.1.last).tail uat ot)
        rcases D'.only_zero t ct with rfl | rfl | rfl | rfl | rfl | rfl
        · exact g.noR ua jua.last.1.1.last uat
        · exact jua.last.2 ⟨jua.last.1, ua, .refl jua.last.1, uat⟩
        · exact g.no2 ua jua.last.1.1.last uat
        · exact g.no3 ua jua.last.1.1.last uat
        · exact K_nw4 ua ((eqK ua).1 (g.sub ua jua.last.1.1.last)) (eqw4 ▸ uat)
        · exact K_nz ua ((eqK ua).1 (g.sub ua jua.last.1.1.last)) (eqz ▸ uat)
    subst t
    have ncYa : ¬ Ya c := fun h => g.nc h.last.1.1.last
    -- `Y ⊞ single h₁ 1 ⊞ P₁ ⊞ single c 1 → single c 2 ⊞ single w₁ 1` (leaves `Far` & `K_rest` untouched!)
    have hfork : Can G (onSet Y ⊞ single D'.h₁ 1 ⊞ D'.P₁ ⊞ single c 1) (single c 2 ⊞ single D'.w₁ 1) := by
      have sa : Can G (onSet Y ⊞ single a 2) (single c 1) :=
        (go (Join.in_comp jua (.refl haY)) uat ncYa).more fun v => by
          by_cases e : v = a
          · subst v; simp [addBoard, onSet, single, Ya, Join.refl haY, haY]
          · by_cases hy : Ya v
            · simp [addBoard, onSet, single, e, Ya, hy, hy.last]
            · simp [addBoard, onSet, single, e, Ya, hy]
      have sb : Can G (single b 2 ⊞ single D'.h₁ 1) (single D'.w₁ 1) := LeafFiveProof.can_half_door bh D'.f₁.hw
      exact (((sa.left (single c 1)).less fun v => by by_cases e : v = c <;> simp [addBoard, single, e]).add sb).more fun v => by
        have hp := hle v; simp only [addBoard]; omega
    -- 3. Clear `c` touching `Far` (`hfork` sends `c 2 → Far → w₁` + `w₁ 1` = first delivery, + `rest_win'` = second delivery!)
    have join_in_Far : ∀ {x y : V}, Join G U_nh x y → Far y → Join G Far x y := by
      intro x y j hy
      induction j with
      | refl _ => exact .refl hy
      | tail j' xy _ ih =>
        have hx : Far _ := ⟨j'.last, hy.2.choose, ((Join.refl j'.last).tail xy hy.1).trans hy.2.choose_spec.1, hy.2.choose_spec.2⟩
        exact (ih hx).tail xy hy
    by_cases hcF : ∃ v, Far v ∧ G.adj c v
    · obtain ⟨vf, ⟨vfnh, uf, juf, ufw1⟩, cvf⟩ := hcF
      have nw1U : ¬ U_nh D'.w₁ := fun h => by have := (g.sub D'.w₁ h.1.last).last; have := D'.f₁.door.2; unfold O at this; omega
      have hufF : Far uf := ⟨juf.last, uf, .refl juf.last, ufw1⟩
      have f_w1 : Can G (single c 2 ⊞ onSet Far) (single D'.w₁ 1) :=
        (((Can.move cvf).left (onSet Far)).more fun v => by simp only [addBoard]; omega).trans
          ((go (join_in_Far juf hufF) ufw1 (fun h => nw1U h.1)).more fun v => by simp only [addBoard]; omega)
      have w1 : Can G ((onSet Y ⊞ single D'.h₁ 1 ⊞ D'.P₁ ⊞ single c 1) ⊞ onSet Far) (single r 1) :=
        ((hfork.left (onSet Far)).more fun v => by simp only [addBoard]; omega).trans
          (((f_w1.left (single D'.w₁ 1)).more fun v => by simp only [addBoard]; omega).trans
            (LeafFiveProof.can_join_door D'.f₁.door.1 (Can.refl _) (Can.refl _)))
      refine .inl (D'.deliver_of_can w1 rest_win' fun v => ?_)
      have cov := D'.cover v
      by_cases vc : v = c
      · subst v
        have ny : ¬ Y c := fun h => g.nc h.1.1.last
        have nf : ¬ Far c := fun h => g.nc h.1.1.last
        have nk : ¬ (D'.K c ∧ ¬ R c ∧ c ≠ c) := fun h => h.2.2 rfl
        have oc := g.cK.last; simp only [O] at oc
        simp only [addBoard, onSet, single, ite_true, if_neg ny, if_neg hch, if_neg nf, if_neg nk, if_pos oc] at cov ⊢; omega
      · by_cases vh : v = D'.h₁
        · subst v
          have ny : ¬ Y D'.h₁ := fun h => h.1.2 rfl
          have nf : ¬ Far D'.h₁ := fun h => h.1.2 rfl
          have nk : ¬ (D'.K D'.h₁ ∧ ¬ R D'.h₁ ∧ D'.h₁ ≠ c) := fun h => h.2.1 hhR
          have oh := D'.O_h₁; simp only [O] at oh
          simp only [addBoard, onSet, single, ite_true, if_neg vc, if_neg ny, if_neg nf, if_neg nk, if_pos oh] at cov ⊢; omega
        · by_cases hy : Y v
          · have nf : ¬ Far v := hy.2
            have nk : ¬ (D'.K v ∧ ¬ R v ∧ v ≠ c) := fun h => h.2.1 hy.1.1.last
            have ov := (g.sub v hy.1.1.last).last; simp only [O] at ov
            simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_pos hy, if_neg nf, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases hf : Far v
            · have nk : ¬ (D'.K v ∧ ¬ R v ∧ v ≠ c) := fun h => h.2.1 hf.1.1.last
              have ov := (g.sub v hf.1.1.last).last; simp only [O] at ov
              simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_pos hf, if_neg nk, if_pos ov] at cov ⊢; omega
            · by_cases hk : D'.K v ∧ ¬ R v ∧ v ≠ c
              · have ov := hk.1.last; simp only [O] at ov
                simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_neg hf, if_pos hk, if_pos ov] at cov ⊢; omega
              · simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_neg hf, if_neg hk] at cov ⊢; omega
    -- 4. Clear `K_out` touching `w₁` (`close_c2_target_K23` with `t = w₁`, `T_ext = single w₁ 1`, `hrest_close = rest_sub_wins_no_w1`!)
    have hbig' := D'.hbig_of_max7B3 g hmax
    have hcov_fork : ∀ v, (onSet Y ⊞ single D'.h₁ 1 ⊞ D'.P₁ ⊞ single c 1) v +
        onSet (fun v => D'.K v ∧ ¬ R v ∧ v ≠ c) v + D'.P₂ v + D'.P₃ v ≤ C v := fun v => by
      have cov := D'.cover v
      by_cases vc : v = c
      · subst v
        have ny : ¬ Y c := fun h => g.nc h.1.1.last
        have nk : ¬ (D'.K c ∧ ¬ R c ∧ c ≠ c) := fun h => h.2.2 rfl
        have oc := g.cK.last; simp only [O] at oc
        simp only [addBoard, onSet, single, ite_true, if_neg ny, if_neg hch, if_neg nk, if_pos oc] at cov ⊢; omega
      · by_cases vh : v = D'.h₁
        · subst v
          have ny : ¬ Y D'.h₁ := fun h => h.1.2 rfl
          have nk : ¬ (D'.K D'.h₁ ∧ ¬ R D'.h₁ ∧ D'.h₁ ≠ c) := fun h => h.2.1 hhR
          have oh := D'.O_h₁; simp only [O] at oh
          simp only [addBoard, onSet, single, ite_true, if_neg vc, if_neg ny, if_neg nk, if_pos oh] at cov ⊢; omega
        · by_cases hy : Y v
          · have nk : ¬ (D'.K v ∧ ¬ R v ∧ v ≠ c) := fun h => h.2.1 hy.1.1.last
            have ov := (g.sub v hy.1.1.last).last; simp only [O] at ov
            simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_pos hy, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases hk : D'.K v ∧ ¬ R v ∧ v ≠ c
            · have ov := hk.1.last; simp only [O] at ov
              simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_pos hk, if_pos ov] at cov ⊢; omega
            · simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_neg hk] at cov ⊢; omega
    by_cases hkout_w1 : ∃ u, (D'.K u ∧ ¬ R u) ∧ G.adj u D'.w₁
    · obtain ⟨u, hu, uw1⟩ := hkout_w1
      refine .inl (D'.close_c2_target_K23 jh3' g.cK g.nc g.exitK g.no2 g.no3 hbig'
        (A_in := onSet Y ⊞ single D'.h₁ 1 ⊞ D'.P₁ ⊞ single c 1) (T_ext := single D'.w₁ 1) (t := D'.w₁)
        (.inr (.inl rfl)) hfork
        (LeafFiveProof.can_join_door D'.f₁.door.1 (Can.refl _) (Can.refl _))
        (fun h => absurd h D'.w_ne_r.1) hcov_fork
        (fun subK h2K h3K sP2 sP3 closed c2 c3 now1 w1 hsum =>
          D'.deliver_of_can w1 (D'.rest_sub_wins_no_w1 jh3' g.cK g.exitK subK h2K h3K sP2 sP3 closed c2 c3 now1)
            fun v => by have hcf := hcov_fork v; have hs := hsum v; simp only [addBoard] at hcf hs ⊢; omega)
        hu uw1)
    -- 5. Clear `R \ U` touching `w₁` (`C_u := Join G R u` touches `c`, disjoint from `U` → `hfork` + `rest_win'`!)
    by_cases hRU_w1 : ∃ u, R u ∧ ¬ U u ∧ G.adj u D'.w₁
    · obtain ⟨u, huR, huU, uw1⟩ := hRU_w1
      let Cu : V → Prop := Join G R u
      have disj_CuU : ∀ v, Cu v → ¬ U v := fun v a b => huU (b.trans a.symm)
      have h2_nR : ¬ R D'.h₂ := fun h => g.no2 D'.h₂ h D'.f₂.hw
      obtain ⟨uc, vc, _, juc, kvc, nvc, ucvc⟩ := Join.cross (U := Cu) (D'.K_conn u D'.h₂ (g.sub u huR) D'.K_h₂)
        (.refl huR) (fun j => h2_nR j.last)
      have nvcR : ¬ R vc := fun rv => nvc (juc.tail ucvc rv)
      have vc_eq : vc = c := g.exitK uc vc juc.last ucvc kvc nvcR
      have nw1Cu : ¬ Cu D'.w₁ := fun h => by have := (g.sub D'.w₁ h.last).last; have := D'.f₁.door.2; unfold O at this; omega
      have c_to_w1 : Can G (single c 2 ⊞ onSet Cu) (single D'.w₁ 1) :=
        (((Can.move (vc_eq ▸ G.symm ucvc)).left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp juc.symm juc) uw1 nw1Cu).more fun v => by simp only [addBoard, Cu]; omega)
      have w1 : Can G ((onSet Y ⊞ single D'.h₁ 1 ⊞ D'.P₁ ⊞ single c 1) ⊞ onSet Cu) (single r 1) :=
        ((hfork.left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
          (((c_to_w1.left (single D'.w₁ 1)).more fun v => by simp only [addBoard]; omega).trans
            (LeafFiveProof.can_join_door D'.f₁.door.1 (Can.refl _) (Can.refl _)))
      refine .inl (D'.deliver_of_can w1 rest_win' fun v => ?_)
      have cov := D'.cover v
      by_cases hc : Cu v
      · have ny : ¬ Y v := fun y => disj_CuU v hc y.1.1
        have vh : v ≠ D'.h₁ := fun e => disj_CuU v hc (e ▸ .refl hhR)
        have vc' : v ≠ c := fun e => g.nc (e ▸ hc.last)
        have nk : ¬ (D'.K v ∧ ¬ R v ∧ v ≠ c) := fun k => k.2.1 hc.last
        have ov := (g.sub v hc.last).last; simp only [O] at ov
        simp only [addBoard, onSet, single, if_pos hc, if_neg ny, if_neg vh, if_neg vc', if_neg nk, if_pos ov] at cov ⊢; omega
      · have hcf := hcov_fork v
        simp only [addBoard, onSet, if_neg hc] at hcf ⊢; omega
    -- Done! Assemble `norm_rot`!
    right
    refine ⟨U, Far, a, fun _ j => j.last, .refl hhR, fun _ j => Join.in_comp j (.refl hhR),
      U_exitK, fun _ h => h.1, ⟨haU, ah_ne, haF⟩, ?_, ?_⟩
    · intro u v hu uv
      by_cases kv : D'.K v
      · by_cases vh : v = D'.h₁
        · exact .inr (.inl vh)
        · by_cases uv' : U v
          · exact .inl ⟨⟨uv', vh⟩, hu.2.choose, (Join.refl ⟨uv', vh⟩).tail (G.symm uv) hu.1 |>.trans hu.2.choose_spec.1,
              hu.2.choose_spec.2⟩
          · exact absurd ⟨u, hu, (U_exitK u v hu.1.1 uv kv uv') ▸ G.symm uv⟩ hcF
      · have cv : C v = 0 := (D'.not_O_iff_zero v).1 fun ov => kv ((g.sub u hu.1.1.last).tail uv ov)
        rcases D'.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd uv (g.noR u hu.1.1.last)
        · exact .inr (.inr rfl)
        · exact absurd uv (g.no2 u hu.1.1.last)
        · exact absurd uv (g.no3 u hu.1.1.last)
        · exact absurd (eqw4 ▸ uv) (K_nw4 u ((eqK u).1 (g.sub u hu.1.1.last)))
        · exact absurd (eqz ▸ uv) (K_nz u ((eqK u).1 (g.sub u hu.1.1.last)))
    · intro u ku nF uh uw1
      by_cases ru : R u
      · by_cases uu : U u
        · exact nF ⟨⟨uu, uh⟩, u, .refl ⟨uu, uh⟩, uw1⟩
        · exact hRU_w1 ⟨u, ru, uu, uw1⟩
      · exact hkout_w1 ⟨u, ⟨ku, ru⟩, uw1⟩
  rcases norm_rot D jh₃ (fun _ => Iff.rfl) rfl rfl g₁ max1 hc1 with w | ⟨U₁, Far₁, a₁, sub1, h1U1, conn1, exU1, subF1, ha1, exF1, nw1⟩
  · exact w
  rcases norm_rot D.swap12 j23 (fun _ => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩) rfl rfl g₂ max2 hc2 with
    w | ⟨U₂, Far₂, a₂, sub2, h2U2, conn2, exU2, subF2, ha2, exF2, nw2⟩
  · exact w
  rcases norm_rot (D.swap13 jh₃) j32 (fun _ => ⟨fun j => jh₃.trans j, fun j => jh₃.symm.trans j⟩) rfl rfl g₃ max3 hc3 with
    w | ⟨U₃, Far₃, a₃, sub3, h3U3, conn3, exU3, subF3, ha3, exF3, nw3⟩
  · exact w
  -- Pairwise disjointness & `c₁ ∉ U₂, U₃` via `disj_and_c_out`!
  have ⟨disj12, nc1_U2, nc2_U1⟩ := D.disj_and_c_out jh₃ (fun v hv => g₁.sub v (sub1 v hv))
    (fun v hv => D.j12.trans (g₂.sub v (sub2 v hv))) h1U1 h2U2
    (fun h => g₂.no2 D.h₁ (sub2 D.h₁ h) D.f₁.hw) (fun h => g₁.no2 D.h₂ (sub1 D.h₂ h) D.f₂.hw)
    (fun h => g₁.no3 D.h₃ (sub1 D.h₃ h) D.f₃.hw) (fun h => g₂.no3 D.h₃ (sub2 D.h₃ h) D.f₃.hw)
    conn1 conn2 exU1 (fun u v hu uv kv nv => exU2 u v hu uv (D.j12.symm.trans kv) nv)
  have ⟨disj13, nc1_U3, nc3_U1⟩ := (D.swap23 jh₃).disj_and_c_out D.K_h₂ (fun v hv => g₁.sub v (sub1 v hv))
    (fun v hv => jh₃.trans (g₃.sub v (sub3 v hv))) h1U1 h3U3
    (fun h => g₃.no2 D.h₁ (sub3 D.h₁ h) D.f₁.hw) (fun h => g₁.no3 D.h₃ (sub1 D.h₃ h) D.f₃.hw)
    (fun h => g₁.no2 D.h₂ (sub1 D.h₂ h) D.f₂.hw) (fun h => g₃.no3 D.h₂ (sub3 D.h₂ h) D.f₂.hw)
    conn1 conn3 exU1 (fun u v hu uv kv nv => exU3 u v hu uv (jh₃.symm.trans kv) nv)
  -- **3-coding `L3` at `x := a₁, Z := {w₁, w₂, w₃, h₁}, W := K`!**
  exfalso
  let Z : V → Prop := fun v => v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.h₁
  have zr : ¬ Z r := fun h => h.elim D.w_ne_r.1.symm (fun h => h.elim D.w_ne_r.2.1.symm
    (fun h => h.elim D.w_ne_r.2.2.1.symm (fun e => by have := D.f₁.hub; rw [← e, D.root] at this; omega)))
  have fewZ : sites G Z ≤ 5 := by
    have s1 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.h₁)
    have s2 := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₃ ∨ v = D.h₁)
    have s3 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.h₁)
    have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) D.w₂
    have := sites_eq_one_7b (G := G) D.w₃; have := sites_eq_one_7b (G := G) D.h₁
    dsimp only [Z]; omega
  have K_ex3 : ∀ u v, D.K u → G.adj u v → D.K v ∨ v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ := fun u v ku uv => by
    by_cases kv : D.K v
    · exact .inl kv
    · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (ku.tail uv ov)
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd uv (K_nr u ku)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
      · exact absurd uv (K_nw4 u ku)
      · exact absurd uv (K_nz u ku)
  have a1K : D.K a₁ := g₁.sub a₁ (sub1 a₁ ha1.1)
  have nrK : ¬ D.K r := fun h => by have := h.last; simp [O, D.root] at this
  let code1 : GuardCode G r Z D.K a₁ := GuardCode.typeA
    (fun v => D.K v ∧ ¬ Far₁ v ∧ v ≠ D.h₁) (fun v => v = D.h₁ ∨ v = D.w₂ ∨ v = D.w₃) Far₁ (fun v => v = D.w₁)
    ⟨a1K, ha1.2.2, ha1.2.1⟩
    (fun _ h => h.elim (fun e => .inr (.inr (.inr e))) (fun h => h.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr (.inl e)))))
    (fun _ h => .inl h)
    (fun u ku => by
      by_cases vh : u = D.h₁; · exact .inr (.inl (.inl vh))
      by_cases hf : Far₁ u; · exact .inr (.inr hf)
      exact .inl ⟨ku, hf, vh⟩)
    (fun u v _ ⟨ku, nfu, uh1⟩ uv => by
      rcases K_ex3 u v ku uv with kv | rfl | rfl | rfl
      · by_cases vh : v = D.h₁; · exact .inr (.inl vh)
        by_cases hf : Far₁ v
        · rcases exF1 v u hf (G.symm uv) with fu | rfl | rfl
          · exact absurd fu nfu
          · exact absurd rfl uh1
          · have := ku.last; have := D.f₁.door.2; unfold O at this; omega
        · exact .inl ⟨kv, hf, vh⟩
      · exact absurd uv (nw1 u ku nfu uh1)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl)))
    (fun u v ku _ uv => by
      rcases K_ex3 u v ku uv with kv | rfl | rfl | rfl
      · by_cases vh : v = D.h₁; · exact .inr (.inl (.inl vh))
        by_cases hf : Far₁ v; · exact .inr (.inr (.inl hf))
        exact .inl ⟨kv, hf, vh⟩
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inl (.inr (.inl rfl)))
      · exact .inr (.inl (.inr (.inr rfl))))
  -- Reusable Type B builder for `w_j` (`j = 2` or `3`):
  let mk_codeB : ∀ (wj wk hj : V) (Fj : V → Prop) (wj_Z : Z wj) (wk_Z : Z wk) (cwj : C wj = 0)
      (nF_c1 : ¬ Fj c₁) (nF_h1 : ¬ Fj D.h₁) (hj_ne_c1 : c₁ ≠ hj) (hj_ne_h1 : D.h₁ ≠ hj)
      (exFj : ∀ u v, Fj u → G.adj u v → Fj v ∨ v = hj ∨ v = wj)
      (nwj : ∀ u, D.K u → ¬ Fj u → u ≠ hj → ¬ G.adj u wj)
      (w_split : ∀ v, v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ → v = D.w₁ ∨ v = wj ∨ v = wk),
      GuardCode G r Z D.K a₁ := by
    intro wj wk hj Fj wj_Z wk_Z cwj nF_c1 nF_h1 hj_ne_c1 hj_ne_h1 exFj nwj w_split
    exact GuardCode.typeB
      (fun v => U₁ v ∧ ¬ Far₁ v ∧ v ≠ D.h₁) c₁ (fun v => v = D.h₁)
      (fun v => D.K v ∧ ¬ (U₁ v ∧ ¬ Far₁ v ∧ v ≠ D.h₁) ∧ v ≠ c₁ ∧ v ≠ D.h₁ ∧ ¬ Fj v ∧ v ≠ hj)
      hj (fun v => v = D.w₁ ∨ v = wk) Fj (fun v => v = wj)
      ⟨ha1.1, ha1.2.2, ha1.2.1⟩
      (fun _ e => .inr (.inr (.inr e))) (fun _ h => h.elim .inl (fun e => e ▸ wk_Z))
      (fun _ e => e ▸ wj_Z)
      (fun u ku => by
        by_cases x : U₁ u ∧ ¬ Far₁ u ∧ u ≠ D.h₁; · exact .inl x
        by_cases qc : u = c₁; · exact .inr (.inl qc)
        by_cases h1 : u = D.h₁; · exact .inr (.inr (.inl h1))
        by_cases h2 : u = hj; · exact .inr (.inr (.inr (.inr (.inl h2))))
        by_cases f2 : Fj u; · exact .inr (.inr (.inr (.inr (.inr (.inr f2)))))
        exact .inr (.inr (.inr (.inl ⟨ku, x, qc, h1, f2, h2⟩))))
      (fun u v ku ⟨uu, nfu, uh1⟩ uv => by
        rcases K_ex3 u v ku uv with kv | rfl | rfl | rfl
        · by_cases vh : v = D.h₁; · exact .inr (.inr vh)
          by_cases uv' : U₁ v
          · by_cases hf : Far₁ v
            · rcases exF1 v u hf (G.symm uv) with fu | rfl | rfl
              · exact absurd fu nfu
              · exact absurd rfl uh1
              · have := ku.last; have := D.f₁.door.2; unfold O at this; omega
            · exact .inl ⟨uv', hf, vh⟩
          · exact .inr (.inl (exU1 u v uu uv kv uv'))
        · exact absurd uv (nw1 u ku nfu uh1)
        · exact absurd uv (g₁.no2 u (sub1 u uu))
        · exact absurd uv (g₁.no3 u (sub1 u uu)))
      (fun u v ku h23 uv => by
        have hu_nF : ¬ Fj u := h23.elim (fun e => e ▸ nF_c1) (fun h => h.elim (fun e => e ▸ nF_h1) (fun m => m.2.2.2.2.1))
        have hu_nh : u ≠ hj := h23.elim (fun e => e ▸ hj_ne_c1) (fun h => h.elim (fun e => e ▸ hj_ne_h1) (fun m => m.2.2.2.2.2))
        rcases K_ex3 u v ku uv with kv | h123 | h123 | h123
        · by_cases x : U₁ v ∧ ¬ Far₁ v ∧ v ≠ D.h₁; · exact .inl x
          by_cases qc : v = c₁; · exact .inr (.inl qc)
          by_cases h1 : v = D.h₁; · exact .inr (.inr (.inl h1))
          by_cases h2 : v = hj; · exact .inr (.inr (.inr (.inr (.inl h2))))
          by_cases f2 : Fj v
          · rcases exFj v u f2 (G.symm uv) with fu | rfl | hwu
            · exact absurd fu hu_nF
            · exact absurd rfl hu_nh
            · have := ku.last; rw [hwu] at this; unfold O at this; omega
          exact .inr (.inr (.inr (.inl ⟨kv, x, qc, h1, f2, h2⟩)))
        all_goals
          rcases w_split v (by simp [h123]) with rfl | rfl | rfl
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact absurd uv (nwj u ku hu_nF hu_nh)
          · exact .inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      (fun u v ku _ uv => by
        rcases K_ex3 u v ku uv with kv | h123 | h123 | h123
        · by_cases x : U₁ v ∧ ¬ Far₁ v ∧ v ≠ D.h₁; · exact .inl x
          by_cases qc : v = c₁; · exact .inr (.inl qc)
          by_cases h1 : v = D.h₁; · exact .inr (.inr (.inl h1))
          by_cases h2 : v = hj; · exact .inr (.inr (.inr (.inr (.inl h2))))
          by_cases f2 : Fj v; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl f2))))))
          exact .inr (.inr (.inr (.inl ⟨kv, x, qc, h1, f2, h2⟩)))
        all_goals
          rcases w_split v (by simp [h123]) with rfl | rfl | rfl
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr rfl)))))))
  let code2 : GuardCode G r Z D.K a₁ := mk_codeB D.w₂ D.w₃ D.h₂ Far₂ (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))
    D.f₂.door.2 (fun h => nc1_U2 (subF2 c₁ h).1) (fun h => disj12 D.h₁ h1U1 (subF2 D.h₁ h).1)
    (fun e => nc1_U2 (e ▸ h2U2)) D.dh₁₂ exF2 (fun u ku => nw2 u (D.j12.symm.trans ku))
    (fun _ h => h.elim .inl (fun h => h.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr e))))
  let code3 : GuardCode G r Z D.K a₁ := mk_codeB D.w₃ D.w₂ D.h₃ Far₃ (.inr (.inr (.inl rfl))) (.inr (.inl rfl))
    D.f₃.door.2 (fun h => nc1_U3 (subF3 c₁ h).1) (fun h => disj13 D.h₁ h1U1 (subF3 D.h₁ h).1)
    (fun e => nc1_U3 (e ▸ h3U3)) D.dh₁₃ exF3 (fun u ku => nw3 u (jh₃.symm.trans ku))
    (fun _ h => h.elim .inl (fun h => h.elim (fun e => .inr (.inr e)) (fun e => .inr (.inl e))))
  refine GuardCode.run (ι := Fin 3) D.up zr fewZ a1K nrK (fun i => match i with | 0 => code1 | 1 => code2 | 2 => code3) ?_
  intro u v ku uv nkv
  rcases K_ex3 u v ku uv with kv | rfl | rfl | rfl
  · exact absurd kv nkv
  · refine ⟨D.w_ne_r.1, 0, ?_⟩
    change code1.N < wo (code1.k D.w₁) 2
    exact GuardCode.typeA_blocks rfl (fun h => nkv h.1)
      (fun h => h.elim (fun e => by have := D.f₁.hub; rw [← e, D.f₁.door.2] at this; omega)
        (fun h => h.elim D.dw₁₂ D.dw₁₃))
      (fun h => nkv (g₁.sub D.w₁ (sub1 D.w₁ (subF1 D.w₁ h).1)))
  · refine ⟨D.w_ne_r.2.1, 1, ?_⟩
    change code2.N < wo (code2.k D.w₂) 2
    exact GuardCode.typeB_blocks rfl
      (fun h => nkv (g₁.sub D.w₂ (sub1 D.w₂ h.1)))
      (fun e => nkv (e ▸ g₁.cK))
      (fun e => by have := D.f₁.hub; rw [← e, D.f₂.door.2] at this; omega)
      (fun h => nkv h.1)
      (fun e => by have := D.f₂.hub; rw [← e, D.f₂.door.2] at this; omega)
      (fun h => h.elim D.dw₁₂.symm D.dw₂₃)
      (fun h => nkv (D.j12.trans (g₂.sub D.w₂ (sub2 D.w₂ (subF2 D.w₂ h).1))))
  · refine ⟨D.w_ne_r.2.2.1, 2, ?_⟩
    change code3.N < wo (code3.k D.w₃) 2
    exact GuardCode.typeB_blocks rfl
      (fun h => nkv (g₁.sub D.w₃ (sub1 D.w₃ h.1)))
      (fun e => nkv (e ▸ g₁.cK))
      (fun e => by have := D.f₁.hub; rw [← e, D.f₃.door.2] at this; omega)
      (fun h => nkv h.1)
      (fun e => by have := D.f₃.hub; rw [← e, D.f₃.door.2] at this; omega)
      (fun h => h.elim D.dw₁₃.symm D.dw₂₃.symm)
      (fun h => nkv (jh₃.trans (g₃.sub D.w₃ (sub3 D.w₃ (subF3 D.w₃ h).1))))

/-! ## Section 2: Case `7B-3` (`K h₃ ∧ ¬ K h₄`) and `FFFHs.delivers_two` -/

/-- Helper for `case_7B3` Step 5b: when `Y₁ := U₁ \ (Far₁ ∪ {h₁})` misses `c₁`, `u ∈ K_rest_1` touches `z`,
    and `K₄ → z (1)`, delivers `2` to `r` via `menger_cap (sup = single h₁ 1 ⊞ single u 1)` on `K \ Y₁`! -/
theorem close_Y1_miss_c1 (D : FFFHs G r C) (jh₃ : D.K D.h₃) (nh₄ : ¬ D.K D.h₄)
    {R₁ U₁ Y₁ : V → Prop} {c₁ a₁ b₁ : V}
    (g₁ : GoodCut7B3 D R₁ c₁) (hmax : ∀ R' c', GoodCut7B3 D R' c' → sites G R' ≤ sites G R₁)
    (hch : c₁ ≠ D.h₁) (hsubU : ∀ v, U₁ v → R₁ v) (hU_eq : ∀ v, U₁ v ↔ Join G R₁ D.h₁ v)
    (hsubY : ∀ v, Y₁ v → U₁ v ∧ v ≠ D.h₁)
    (hY_exK : ∀ u v, Y₁ u → G.adj u v → D.K v → Y₁ v ∨ v = D.h₁)
    (hle1 : ∀ v, single a₁ 2 v + single b₁ 2 v ≤ D.P₁ v) (a₁h₁ : G.adj a₁ D.h₁) (b₁h₁ : G.adj b₁ D.h₁)
    (haY : Y₁ a₁)
    (hMa_z : Can G (onSet Y₁ ⊞ single a₁ 2) (single D.z 1))
    (k4_to_z : Can G (onSet (Join G D.O D.h₄) ⊞ single D.x₄ 2) (single D.z 1))
    {u : V} (hu : D.K u ∧ ¬ R₁ u ∧ u ≠ c₁) (zu : G.adj D.z u) : Delivers G C r 2 := by
  classical
  let K₄ : V → Prop := Join G D.O D.h₄
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R₁ v
  let K_Y : V → Prop := fun v => D.K v ∧ ¬ Y₁ v
  have disjK4 : ∀ v, D.K v → ¬ K₄ v := fun v a b => nh₄ (a.trans b.symm)
  have h2_nR1 : ¬ R₁ D.h₂ := fun h => g₁.no2 D.h₂ h D.f₂.hw
  have h3_nR1 : ¬ R₁ D.h₃ := fun h => g₁.no3 D.h₃ h D.f₃.hw
  have hKout_conn : ∀ x y, K_out x → K_out y → Join G K_out x y := fun x y hx hy =>
    comp_compl_of_shell_one D.K_conn g₁.exitK hx.1 hx.2 hy.1 hy.2
  have hKY_conn : ∀ x y, K_Y x → K_Y y → Join G K_Y x y := fun x y hx hy =>
    comp_compl_of_shell_one D.K_conn (fun a b ha ab kb nb => (hY_exK a b ha ab kb).resolve_left nb) hx.1 hx.2 hy.1 hy.2
  have h1_KY : K_Y D.h₁ := ⟨D.K_h₁, fun y => (hsubY D.h₁ y).2 rfl⟩
  have h2_KY : K_Y D.h₂ := ⟨D.K_h₂, fun y => h2_nR1 (hsubU D.h₂ (hsubY D.h₂ y).1)⟩
  have h3_KY : K_Y D.h₃ := ⟨jh₃, fun y => h3_nR1 (hsubU D.h₃ (hsubY D.h₃ y).1)⟩
  have c1_KY : K_Y c₁ := ⟨g₁.cK, fun y => g₁.nc (hsubU c₁ (hsubY c₁ y).1)⟩
  have u_KY : K_Y u := ⟨hu.1, fun y => hu.2.1 (hsubU u (hsubY u y).1)⟩
  -- Key path lemma: `h₁` reaches `c₁` inside `(R₁ ∩ K_Y) ∪ {c₁}`!
  have j_h1_c1_in_R1 : Join G (fun v => (R₁ v ∧ K_Y v) ∨ v = c₁) D.h₁ c₁ := by
    have h1R : R₁ D.h₁ := Classical.byContradiction fun n =>
      hch (g₁.exitK a₁ D.h₁ (hsubU a₁ (hsubY a₁ haY).1) a₁h₁ D.K_h₁ n).symm
    have h1U : U₁ D.h₁ := (hU_eq D.h₁).2 (.refl h1R)
    obtain ⟨w, v, _, hwU, kv, nvU, wv⟩ := Join.cross (U := U₁) (D.K_conn D.h₁ D.h₂ D.K_h₁ D.K_h₂)
      h1U (fun h => h2_nR1 (hsubU D.h₂ h))
    have vc1 : v = c₁ := g₁.exitK w v (hsubU w hwU) wv kv (fun rv => nvU ((hU_eq v).2 (((hU_eq w).1 hwU).tail wv rv)))
    have nwY : ¬ Y₁ w := fun yw => by
      rcases hY_exK w v yw wv kv with yv | vh
      · exact nvU (hsubY v yv).1
      · exact hch (vc1.symm.trans vh)
    have jw : Join G U₁ D.h₁ w := Join.in_comp ((hU_eq w).1 hwU) (.refl (hsubU D.h₁ h1U)) |>.mono fun _ j => (hU_eq _).2 j
    rcases jw.suffix_out (P := Y₁) nwY with ⟨_, jnY⟩ | ⟨p, z, _, hp, pz, jz⟩
    · exact (jnY.mono (Q := fun x => (R₁ x ∧ K_Y x) ∨ x = c₁) fun x ⟨xu, nx⟩ => .inl ⟨hsubU x xu, g₁.sub x (hsubU x xu), nx⟩).tail
        (vc1 ▸ wv) (.inr rfl)
    · have z_eq_h1 : z = D.h₁ := (hY_exK p z hp pz (g₁.sub z (hsubU z jz.first.1))).resolve_left jz.first.2
      exact ((z_eq_h1 ▸ jz).mono (Q := fun x => (R₁ x ∧ K_Y x) ∨ x = c₁) fun x ⟨xu, nx⟩ =>
        .inl ⟨hsubU x xu, g₁.sub x (hsubU x xu), nx⟩).tail (vc1 ▸ wv) (.inr rfl)
  let A_z : Board V := onSet Y₁ ⊞ single a₁ 2 ⊞ onSet K₄ ⊞ single D.x₄ 2
  have hAz : Can G A_z (single D.z 2) :=
    ((hMa_z.add k4_to_z).more fun v => by simp only [A_z, K₄, addBoard]; omega).less fun v => by
      by_cases e : v = D.z <;> simp [addBoard, single, e]
  have hAc : Can G (single b₁ 2) (single D.h₁ 1) := Can.move b₁h₁
  have hcov_Y : ∀ v, single b₁ 2 v + A_z v + onSet K_Y v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
    have cov := D.cover v; have hp := hle1 v
    by_cases hy : Y₁ v
    · have nk4 : ¬ K₄ v := disjK4 v (g₁.sub v (hsubU v (hsubY v hy).1))
      have nky : ¬ K_Y v := fun h => h.2 hy
      have ov := (g₁.sub v (hsubU v (hsubY v hy).1)).last; simp only [O] at ov
      simp only [A_z, addBoard, onSet, if_pos hy, if_neg nk4, if_neg nky, if_pos ov] at cov ⊢; omega
    · by_cases hk4 : K₄ v
      · have nky : ¬ K_Y v := fun h => disjK4 v h.1 hk4
        have ov := hk4.last; simp only [O] at ov
        simp only [A_z, addBoard, onSet, if_neg hy, if_pos hk4, if_neg nky, if_pos ov] at cov ⊢; omega
      · by_cases hky : K_Y v
        · have ov := hky.1.last; simp only [O] at ov
          simp only [A_z, addBoard, onSet, if_neg hy, if_neg hk4, if_pos hky, if_pos ov] at cov ⊢; omega
        · simp only [A_z, addBoard, onSet, if_neg hy, if_neg hk4, if_neg hky] at cov ⊢; omega
  -- Helper for `u = h₂` (and `u = h₃` via `swap23`):
  have close_z_h2_Y : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : D'.K = D.K)
      (hpair_w : (D'.w₂ = D.w₂ ∧ D'.w₃ = D.w₃) ∨ (D'.w₂ = D.w₃ ∧ D'.w₃ = D.w₂))
      (h2_KY' : K_Y D'.h₂) (h3_KY' : K_Y D'.h₃) (h2_nR1' : ¬ R₁ D'.h₂) (h2_ne_c1' : D'.h₂ ≠ c₁)
      (zh2 : G.adj D.z D'.h₂)
      (cov' : ∀ v, single b₁ 2 v + A_z v + onSet K_Y v + D'.P₂ v + D'.P₃ v ≤ C v),
      Delivers G C r 2 := by
    intro D' jh3' eqK hpair_w h2_KY' h3_KY' h2_nR1' h2_ne_c1' zh2 cov'
    let Knh2 : V → Prop := fun v => K_Y v ∧ v ≠ D'.h₂
    have h1_R1 : R₁ D.h₁ := Classical.byContradiction fun n =>
      hch (g₁.exitK a₁ D.h₁ (hsubU a₁ (hsubY a₁ haY).1) a₁h₁ D.K_h₁ n).symm
    have h1_Knh2 : Knh2 D.h₁ := ⟨h1_KY, fun e => h2_nR1' (e ▸ h1_R1)⟩
    have h3_Knh2 : Knh2 D'.h₃ := ⟨h3_KY', D'.dh₂₃.symm⟩
    have h2_four : Can G (A_z ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single D'.h₂ 4) :=
      ((((hAz.trans (Can.move zh2)).add (Can.deliver.2 D'.f₂.two)).left (single D'.h₂ 1)).less fun v => by
        by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega)
    have h2_wins1 : Can G (A_z ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single r 1) :=
      h2_four.trans (Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1))
    have hcov_split : ∀ v, single b₁ 2 v + A_z v + single D'.h₂ 1 v + onSet Knh2 v + D'.P₂ v + D'.P₃ v ≤ C v := fun v => by
      have c := cov' v
      have hon : single D'.h₂ 1 v + onSet Knh2 v ≤ onSet K_Y v := by
        by_cases vh : v = D'.h₂
        · subst v; simp [onSet, single, Knh2, h2_KY']
        · by_cases ky : K_Y v <;> simp [onSet, single, Knh2, vh, ky]
      omega
    let M_c : V → Prop := Join G Knh2 D.h₁
    by_cases hjc3 : M_c D'.h₃
    · have w2 : Can G (single b₁ 2 ⊞ onSet Knh2 ⊞ D'.P₃) (single r 1) :=
        ((hAc.left (onSet Knh2 ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D'.f₃ (hjc3.mono fun _ h => h)).more fun v => by
            simp only [addBoard]; omega)
      exact D.deliver_of_can h2_wins1 w2 fun v => by have := hcov_split v; simp only [addBoard]; omega
    by_cases hMc_r : ∃ a, M_c a ∧ G.adj a r
    · obtain ⟨a, ja, ar⟩ := hMc_r
      have nrM : ¬ M_c r := fun h => by have := h.last.1.1.last; simp [O, D.root] at this
      have w2 : Can G (single b₁ 2 ⊞ onSet M_c) (single r 1) :=
        ((hAc.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp ja (.refl h1_Knh2)) ar nrM).more fun v => by simp only [addBoard, M_c]; omega)
      refine D.deliver_of_can h2_wins1 w2 fun v => ?_
      have hc := hcov_split v
      have hm : onSet M_c v ≤ onSet Knh2 v := by
        by_cases hm_v : M_c v
        · simp [onSet, hm_v, hm_v.last]
        · simp [onSet, hm_v]
      simp only [addBoard]; omega
    by_cases hMc_w3 : ∃ a, M_c a ∧ G.adj a D'.w₃
    · obtain ⟨a, ja, aw3⟩ := hMc_w3
      have nw3M : ¬ M_c D'.w₃ := fun h => by have := h.last.1.1.last; have := D'.f₃.door.2; unfold O at this; omega
      have c_w3 : Can G (single b₁ 2 ⊞ onSet M_c) (single D'.w₃ 1) :=
        ((hAc.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp ja (.refl h1_Knh2)) aw3 nw3M).more fun v => by simp only [addBoard, M_c]; omega)
      obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D'.f₃
      have c3_w3 : Can G (D'.P₃ ⊞ single D'.h₃ 1) (single D'.w₃ 1) :=
        (LeafFiveProof.can_half_door x₃h₃ D'.f₃.hw).more fun v => by
          by_cases e : v = x₃
          · subst v; simp [addBoard, single]; omega
          · simp [addBoard, single, e]
      refine D.deliver_of_can h2_wins1 (LeafFiveProof.can_join_door D'.f₃.door.1 c_w3 c3_w3) fun v => ?_
      have hc := hcov_split v
      have hm : onSet M_c v + single D'.h₃ 1 v ≤ onSet Knh2 v := by
        by_cases e : v = D'.h₃
        · subst v; simp [onSet, single, hjc3, h3_Knh2]
        · by_cases hm_v : M_c v
          · simp [onSet, single, e, hm_v, hm_v.last]
          · simp [onSet, single, e, hm_v]
      simp only [addBoard]; omega
    by_cases hMc_w2 : ∃ a, M_c a ∧ G.adj a D'.w₂
    · obtain ⟨a, ja, aw2⟩ := hMc_w2
      have nw2M : ¬ M_c D'.w₂ := fun h => by have := h.last.1.1.last; have := D'.f₂.door.2; unfold O at this; omega
      have c_w2 : Can G (single b₁ 2 ⊞ onSet M_c) (single D'.w₂ 1) :=
        ((hAc.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp ja (.refl h1_Knh2)) aw2 nw2M).more fun v => by simp only [addBoard, M_c]; omega)
      let K₃_m : V → Prop := Join G Knh2 D'.h₃
      have disj_M3 : ∀ v, M_c v → ¬ K₃_m v := fun v a b => hjc3 (a.trans b.symm)
      obtain ⟨z₃, h2z₃, jz₃⟩ := (hKY_conn D'.h₂ D'.h₃ h2_KY' h3_KY').leave_last D'.dh₂₃
      have z3K3 : K₃_m z₃ := (jz₃.mono (Q := Knh2) fun _ h => ⟨h.1, h.2⟩).symm
      have hsplit : Can G (single D'.h₂ 4) (single D'.h₂ 2 ⊞ single D'.h₂ 2) :=
        Can.of_le fun v => by by_cases e : v = D'.h₂ <;> simp [addBoard, single, e]
      have w1_h2 : Can G (single D'.h₂ 2 ⊞ (single b₁ 2 ⊞ onSet M_c)) (single r 1) :=
        LeafFiveProof.can_join_door D'.f₂.door.1 (Can.move D'.f₂.hw) c_w2
      have w2_h3 : Can G (single D'.h₂ 2 ⊞ (onSet K₃_m ⊞ D'.P₃)) (single r 1) :=
        (((Can.move h2z₃).left (onSet K₃_m ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp z3K3.symm z3K3)).more fun v => by
            simp only [addBoard, K₃_m]; omega)
      have wall : Can G ((A_z ⊞ D'.P₂ ⊞ single D'.h₂ 1) ⊞ (single b₁ 2 ⊞ onSet M_c) ⊞ (onSet K₃_m ⊞ D'.P₃)) (single r 2) :=
        (((h2_four.trans hsplit).left ((single b₁ 2 ⊞ onSet M_c) ⊞ (onSet K₃_m ⊞ D'.P₃))).more fun v => by
          simp only [addBoard]; omega).trans
          (((w1_h2.add w2_h3).more fun v => by simp only [addBoard]; omega).less fun v => by
            by_cases e : v = r <;> simp [addBoard, single, e])
      refine Can.deliver.1 (wall.more fun v => ?_)
      have hc := hcov_split v
      have hm : onSet M_c v + onSet K₃_m v ≤ onSet Knh2 v := by
        by_cases hm_v : M_c v
        · simp [onSet, hm_v, disj_M3 v hm_v, hm_v.last]
        · by_cases h3_v : K₃_m v
          · simp [onSet, hm_v, h3_v, h3_v.last]
          · simp [onSet, hm_v, h3_v]
      simp only [addBoard]; omega
    exfalso
    have c1_Mc : M_c c₁ := j_h1_c1_in_R1.mono (Q := Knh2) fun x hx =>
      hx.elim (fun ⟨rx, kyx⟩ => ⟨kyx, fun e => h2_nR1' (e ▸ rx)⟩) (fun e => ⟨e ▸ c1_KY, e ▸ h2_ne_c1'.symm⟩)
    let U' : V → Prop := fun v => R₁ v ∨ M_c v
    have g' : GoodCut7B3 D U' D'.h₂ := by
      refine ⟨fun v hv => hv.elim (g₁.sub v) (fun j => j.last.1.1), fun v hv => .inl (g₁.has1 v hv),
        eqK ▸ D'.K_h₂, fun h => h.elim h2_nR1' (fun j => j.last.2 rfl), ?_,
        fun a ha ar => ha.elim (fun h => g₁.noR a h ar) (fun h => hMc_r ⟨a, h, ar⟩), ?_, ?_⟩
      · intro a b ha ab kb nb
        have nb1 : ¬ R₁ b := fun h => nb (.inl h)
        have nbm : ¬ M_c b := fun h => nb (.inr h)
        rcases ha with ha1 | ham
        · exact absurd ((g₁.exitK a b ha1 ab kb nb1) ▸ c1_Mc) nbm
        · apply Classical.byContradiction; intro bh2
          exact nbm (ham.tail ab ⟨⟨kb, fun yb => nb1 (hsubU b (hsubY b yb).1)⟩, bh2⟩)
      · intro a ha aw
        rcases ha with ha1 | ham
        · exact g₁.no2 a ha1 aw
        · rcases hpair_w with ⟨e2, _⟩ | ⟨_, e3⟩
          · exact hMc_w2 ⟨a, ham, e2.symm ▸ aw⟩
          · exact hMc_w3 ⟨a, ham, e3.symm ▸ aw⟩
      · intro a ha aw
        rcases ha with ha1 | ham
        · exact g₁.no3 a ha1 aw
        · rcases hpair_w with ⟨_, e3⟩ | ⟨e2, _⟩
          · exact hMc_w3 ⟨a, ham, e3.symm ▸ aw⟩
          · exact hMc_w2 ⟨a, ham, e2.symm ▸ aw⟩
    have strict : sites G R₁ < sites G U' := by
      have d := sites_drop (G := G) (p := U') (a := c₁) (.inr c1_Mc)
      have le : sites G R₁ ≤ sites G (fun v => U' v ∧ v ≠ c₁) :=
        sites_mono fun v hv => ⟨.inl hv, fun e => g₁.nc (e ▸ hv)⟩
      omega
    have := hmax U' D'.h₂ g'; omega
  by_cases uh2 : u = D.h₂
  · subst u; exact close_z_h2_Y D jh₃ rfl (.inl ⟨rfl, rfl⟩) h2_KY h3_KY h2_nR1 hu.2.2 zu hcov_Y
  by_cases uh3 : u = D.h₃
  · subst u; exact close_z_h2_Y (D.swap23 jh₃) D.K_h₂ rfl (.inr ⟨rfl, rfl⟩) h3_KY h2_KY h3_nR1 hu.2.2 zu
      fun v => by have := hcov_Y v; change single b₁ 2 v + A_z v + onSet K_Y v + D.P₃ v + D.P₂ v ≤ C v; omega
  have h1_R1 : R₁ D.h₁ := Classical.byContradiction fun n =>
    hch (g₁.exitK a₁ D.h₁ (hsubU a₁ (hsubY a₁ haY).1) a₁h₁ D.K_h₁ n).symm
  have uh1 : u ≠ D.h₁ := fun e => hu.2.1 (e ▸ h1_R1)
  let Pass : V → Prop := fun v => K_Y v ∧ v ≠ D.h₁ ∧ v ≠ u
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₂ ∨ v = D.w₃
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := single D.h₁ 1 ⊞ single u 1
  have nh1_sink : ¬ Sink D.h₁ := fun hs => by
    have o1 := D.O_h₁
    rcases hs with h | h | h
    · rw [h] at o1; simp [O, D.root] at o1
    · rw [h] at o1; have := D.f₂.door.2; unfold O at o1; omega
    · rw [h] at o1; have := D.f₃.door.2; unfold O at o1; omega
  have nu_sink : ¬ Sink u := fun hs => by
    have ou := hu.1.last
    rcases hs with h | h | h
    · rw [h] at ou; simp [O, D.root] at ou
    · rw [h] at ou; have := D.f₂.door.2; unfold O at ou; omega
    · rw [h] at ou; have := D.f₃.door.2; unfold O at ou; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have v1 : v ≠ D.h₁ := fun e => nh1_sink (e ▸ hs)
    have vu : v ≠ u := fun e => nu_sink (e ▸ hs)
    simp [sup, addBoard, single, v1, vu]
  rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨Rm, hR0, hcut⟩
  · have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₂ ∨ v = D.w₃ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₂ ∨ v = D.w₃ <;> simp [Sink, h]).trans mhit
    have hflow : Delivers G (single D.h₁ 2 ⊞ single u 2 ⊞ onSet Pass ⊞ D.P₂ ⊞ D.P₃) r 2 := by
      refine LeafFiveProof.flow2_wins D.f₂ D.f₃ D.dw₂₃ D.dh₂₃ D.root sup Pass (fun v => ?_) m madj mstop mhit' mcap mbal
      have h2sup : 2 * sup v = single D.h₁ 2 v + single u 2 v := by
        simp only [sup, addBoard, Nat.mul_add, two_mul_single_7b]
      simp only [addBoard]
      by_cases hp : Pass v <;> simp only [onSet, hp, if_true, if_false] <;> omega
    have hput_h1 : Can G (single b₁ 2 ⊞ single D.h₁ 1) (single D.h₁ 2) :=
      (hAc.left (single D.h₁ 1)).less fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]
    have hput_u : Can G (A_z ⊞ single u 1) (single u 2) :=
      ((hAz.trans (Can.move zu)).left (single u 1)).less fun v => by by_cases e : v = u <;> simp [addBoard, single, e]
    have tot := ((hput_h1.add hput_u).left (onSet Pass ⊞ D.P₂ ⊞ D.P₃)).trans
      ((Can.deliver.2 hflow).more fun v => by simp only [addBoard]; omega)
    refine Can.deliver.1 (tot.more fun v => ?_)
    have hc := hcov_Y v
    have hon : single D.h₁ 1 v + single u 1 v + onSet Pass v ≤ onSet K_Y v := by
      by_cases vh : v = D.h₁
      · subst v; simp [onSet, single, Pass, h1_KY, uh1.symm]
      · by_cases vu : v = u
        · subst v; simp [onSet, single, Pass, u_KY, vh]
        · by_cases ky : K_Y v <;> simp [onSet, single, Pass, vh, vu, ky]
    simp only [addBoard]; omega
  · -- Cut `Rm` (`< 2`) on `K_Y`: ALL 4 cases of `(Rm h₁, Rm u)` contradict `max1`!
    exfalso
    let R' : V → Prop := fun v => Rm v ∧ K_Y v
    let bf : V → Nat := fun w => if ¬ Rm w ∧ ∃ a, Rm a ∧ G.adj a w then
      (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0
    let B : Nat := total G.verts bf
    have hB_le : total G.verts (fun v => if ¬ Rm v then sup v else 0) + B ≤ 1 := by
      have : total G.verts (fun v => if ¬ Rm v then sup v else 0) + B < 2 := hcut; omega
    have hB_no_sink : B = 0 → (∀ a, R' a → ¬ G.adj a r) ∧ (∀ a, R' a → ¬ G.adj a D.w₂) ∧
        (∀ a, R' a → ¬ G.adj a D.w₃) ∧ (∀ a b, R' a → G.adj a b → Pass b → ¬ Rm b → False) := fun hB0 => by
      refine ⟨fun a ha ar => ?_, fun a ha aw => ?_, fun a ha aw => ?_, fun a b ha ab pb nrb => ?_⟩
      · have hnr : ¬ Rm r := fun h => hR0 r h (.inl rfl)
        have hle := le_total_of_mem (f := bf) (G.complete r)
        have h1 : ¬ Rm r ∧ ∃ a, Rm a ∧ G.adj a r := ⟨hnr, a, ha.1, ar⟩
        have hs : Sink r := .inl rfl
        have hv : bf r = 2 := by simp [bf, h1, hs, cs]
        dsimp only [B] at hB0; omega
      · have hnw : ¬ Rm D.w₂ := fun h => hR0 D.w₂ h (.inr (.inl rfl))
        have hle := le_total_of_mem (f := bf) (G.complete D.w₂)
        have h1 : ¬ Rm D.w₂ ∧ ∃ a, Rm a ∧ G.adj a D.w₂ := ⟨hnw, a, ha.1, aw⟩
        have hs : Sink D.w₂ := .inr (.inl rfl)
        have hv : bf D.w₂ = 1 := by simp only [bf, if_pos h1, if_pos hs, cs, if_neg D.w_ne_r.2.1]
        dsimp only [B] at hB0; omega
      · have hnw : ¬ Rm D.w₃ := fun h => hR0 D.w₃ h (.inr (.inr rfl))
        have hle := le_total_of_mem (f := bf) (G.complete D.w₃)
        have h1 : ¬ Rm D.w₃ ∧ ∃ a, Rm a ∧ G.adj a D.w₃ := ⟨hnw, a, ha.1, aw⟩
        have hs : Sink D.w₃ := .inr (.inr rfl)
        have hv : bf D.w₃ = 1 := by simp only [bf, if_pos h1, if_pos hs, cs, if_neg D.w_ne_r.2.2.1]
        dsimp only [B] at hB0; omega
      · have ns : ¬ Sink b := fun hs => by
          have ob := pb.1.1.last
          rcases hs with rfl | rfl | rfl
          · simp [O, D.root] at ob
          · have := D.f₂.door.2; unfold O at ob; omega
          · have := D.f₃.door.2; unfold O at ob; omega
        have hle := le_total_of_mem (f := bf) (G.complete b)
        have h1 : ¬ Rm b ∧ ∃ a, Rm a ∧ G.adj a b := ⟨nrb, a, ha.1, ab⟩
        have hv : bf b = 1 := by simp only [bf, if_pos h1, if_neg ns, if_pos pb]
        dsimp only [B] at hB0; omega
    by_cases hh1R : Rm D.h₁
    · by_cases huR : Rm u
      · -- Both `h₁, u ∈ R'`: `|Shell(K_Y, R')| ≤ 1`, `R'` misses `{r, w₂, w₃}`!
        have cutR' : sites G (fun w => ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w) +
            (if ∃ a, R' a ∧ G.adj a r then 2 else 0) +
            (if ∃ a, R' a ∧ G.adj a D.w₂ then 1 else 0) +
            (if ∃ a, R' a ∧ G.adj a D.w₃ then 1 else 0) ≤ 1 := by
          have eq_lhs : sites G (fun w => ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w) +
              (if ∃ a, R' a ∧ G.adj a r then 2 else 0) +
              (if ∃ a, R' a ∧ G.adj a D.w₂ then 1 else 0) +
              (if ∃ a, R' a ∧ G.adj a D.w₃ then 1 else 0) =
              total G.verts (fun w =>
                (if ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w then 1 else 0) +
                (if w = r then (if ∃ a, R' a ∧ G.adj a r then 2 else 0) else 0) +
                (if w = D.w₂ then (if ∃ a, R' a ∧ G.adj a D.w₂ then 1 else 0) else 0) +
                (if w = D.w₃ then (if ∃ a, R' a ∧ G.adj a D.w₃ then 1 else 0) else 0)) := by
            rw [total_add, total_add, total_add,
              total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₂),
              total_ite_eq G.nodup (G.complete D.w₃)]
            unfold sites; congr 3
            exact total_congr fun w _ => by by_cases h : ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w <;> simp [h]
          have le_B : total G.verts (fun w =>
                (if ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w then 1 else 0) +
                (if w = r then (if ∃ a, R' a ∧ G.adj a r then 2 else 0) else 0) +
                (if w = D.w₂ then (if ∃ a, R' a ∧ G.adj a D.w₂ then 1 else 0) else 0) +
                (if w = D.w₃ then (if ∃ a, R' a ∧ G.adj a D.w₃ then 1 else 0) else 0)) ≤ B := by
            refine total_le_total fun w _ => ?_
            have nr_K : ¬ K_Y r := fun k => by have := k.1.last; simp [O, D.root] at this
            have nw2_K : ¬ K_Y D.w₂ := fun k => by have := k.1.last; have := D.f₂.door.2; unfold O at this; omega
            have nw3_K : ¬ K_Y D.w₃ := fun k => by have := k.1.last; have := D.f₃.door.2; unfold O at this; omega
            by_cases wr : w = r
            · subst w; have hnr : ¬ Rm r := fun h => hR0 r h (.inl rfl)
              simp only [bf, nr_K, D.w_ne_r.2.1.symm, D.w_ne_r.2.2.1.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ a, R' a ∧ G.adj a r
              · obtain ⟨a, ha, ar⟩ := ex
                have h1 : ∃ a, R' a ∧ G.adj a r := ⟨a, ha, ar⟩
                have h2 : ¬ Rm r ∧ ∃ a, Rm a ∧ G.adj a r := ⟨hnr, a, ha.1, ar⟩
                have hs : Sink r := .inl rfl
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, ite_true]; omega
              · simp only [if_neg ex]; omega
            · by_cases ww2 : w = D.w₂
              · subst w; have hnw : ¬ Rm D.w₂ := fun h => hR0 D.w₂ h (.inr (.inl rfl))
                simp only [bf, nw2_K, D.w_ne_r.2.1, D.dw₂₃, false_and, and_false, if_false, ite_true]
                by_cases ex : ∃ a, R' a ∧ G.adj a D.w₂
                · obtain ⟨a, ha, aw⟩ := ex
                  have h1 : ∃ a, R' a ∧ G.adj a D.w₂ := ⟨a, ha, aw⟩
                  have h2 : ¬ Rm D.w₂ ∧ ∃ a, Rm a ∧ G.adj a D.w₂ := ⟨hnw, a, ha.1, aw⟩
                  have hs : Sink D.w₂ := .inr (.inl rfl)
                  simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
                · simp only [if_neg ex]; omega
              · by_cases ww3 : w = D.w₃
                · subst w; have hnw : ¬ Rm D.w₃ := fun h => hR0 D.w₃ h (.inr (.inr rfl))
                  simp only [bf, nw3_K, D.w_ne_r.2.2.1, D.dw₂₃.symm, false_and, and_false, if_false, ite_true]
                  by_cases ex : ∃ a, R' a ∧ G.adj a D.w₃
                  · obtain ⟨a, ha, aw⟩ := ex
                    have h1 : ∃ a, R' a ∧ G.adj a D.w₃ := ⟨a, ha, aw⟩
                    have h2 : ¬ Rm D.w₃ ∧ ∃ a, Rm a ∧ G.adj a D.w₃ := ⟨hnw, a, ha.1, aw⟩
                    have hs : Sink D.w₃ := .inr (.inr rfl)
                    simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.2.1]; omega
                  · simp only [if_neg ex]; omega
                · simp only [bf, wr, ww2, ww3, if_false]
                  by_cases hw : ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w
                  · obtain ⟨nr'w, kw, a, ha, aw⟩ := hw
                    have h1 : ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w := ⟨nr'w, kw, a, ha, aw⟩
                    have nrw : ¬ Rm w := fun hr => nr'w ⟨hr, kw⟩
                    have wh1 : w ≠ D.h₁ := fun e => nrw (e ▸ hh1R)
                    have wu : w ≠ u := fun e => nrw (e ▸ huR)
                    have h2 : ¬ Rm w ∧ ∃ a, Rm a ∧ G.adj a w := ⟨nrw, a, ha.1, aw⟩
                    have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww2 ww3)
                    have hp : Pass w := ⟨kw, wh1, wu⟩
                    simp only [if_pos h1, if_pos h2, if_neg ns, if_pos hp]; omega
                  · simp only [if_neg hw]; omega
          omega
        have not_both : ¬ (R' D.h₂ ∧ R' D.h₃) := fun ⟨a, b⟩ => by
          have t2 : ∃ a, R' a ∧ G.adj a D.w₂ := ⟨D.h₂, a, D.f₂.hw⟩
          have t3 : ∃ a, R' a ∧ G.adj a D.w₃ := ⟨D.h₃, b, D.f₃.hw⟩
          rw [if_pos t2, if_pos t3] at cutR'; omega
        obtain ⟨y, hyK, nyR'⟩ : ∃ y, K_out y ∧ ¬ R' y := by
          by_cases h2 : R' D.h₂
          · exact ⟨D.h₃, ⟨jh₃, h3_nR1⟩, fun h3 => not_both ⟨h2, h3⟩⟩
          · exact ⟨D.h₂, ⟨D.K_h₂, h2_nR1⟩, h2⟩
        obtain ⟨u_b, c', _, ubR', c'out, nc'R', ubc'⟩ := (hKout_conn u y ⟨hu.1, hu.2.1⟩ hyK).cross ⟨huR, u_KY⟩ nyR'
        have c'_KY : K_Y c' := ⟨c'out.1, fun yc => c'out.2 (hsubU c' (hsubY c' yc).1)⟩
        have c'_bd : ¬ R' c' ∧ K_Y c' ∧ ∃ a, R' a ∧ G.adj a c' := ⟨nc'R', c'_KY, u_b, ubR', ubc'⟩
        have bd1 : 1 ≤ sites G (fun w => ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w) := by
          have := sites_drop (G := G) (p := fun w => ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w) c'_bd; omega
        have uniq_sh : ∀ a b, R' a → G.adj a b → K_Y b → ¬ R' b → b = c' := fun a b ha ab kb nb => by
          apply Classical.byContradiction; intro bc
          have h1 := sites_drop (G := G) (p := fun w => ¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w) c'_bd
          have h2 := sites_drop (G := G)
            (p := fun w => (¬ R' w ∧ K_Y w ∧ ∃ a, R' a ∧ G.adj a w) ∧ w ≠ c') (a := b) ⟨⟨nb, kb, a, ha, ab⟩, bc⟩
          omega
        have noR' : ∀ a, R' a → ¬ G.adj a r := fun a ha ar => by
          have h : ∃ a, R' a ∧ G.adj a r := ⟨a, ha, ar⟩; rw [if_pos h] at cutR'; omega
        have no2' : ∀ a, R' a → ¬ G.adj a D.w₂ := fun a ha aw => by
          have h : ∃ a, R' a ∧ G.adj a D.w₂ := ⟨a, ha, aw⟩; rw [if_pos h] at cutR'; omega
        have no3' : ∀ a, R' a → ¬ G.adj a D.w₃ := fun a ha aw => by
          have h : ∃ a, R' a ∧ G.adj a D.w₃ := ⟨a, ha, aw⟩; rw [if_pos h] at cutR'; omega
        by_cases hc1R : R' c₁
        · -- `c₁ ∈ R'` ⇒ `R₁ ∪ R'` is a strictly larger `GoodCut7B3` at `c'`!
          let U' : V → Prop := fun v => R₁ v ∨ R' v
          have g' : GoodCut7B3 D U' c' := by
            refine ⟨fun v hv => hv.elim (g₁.sub v) (fun h => h.2.1), fun v hv => .inl (g₁.has1 v hv),
              c'out.1, fun h => h.elim c'out.2 nc'R', ?_,
              fun a ha ar => ha.elim (fun h => g₁.noR a h ar) (fun h => noR' a h ar),
              fun a ha aw => ha.elim (fun h => g₁.no2 a h aw) (fun h => no2' a h aw),
              fun a ha aw => ha.elim (fun h => g₁.no3 a h aw) (fun h => no3' a h aw)⟩
            intro a b ha ab kb nb
            have nb1 : ¬ R₁ b := fun h => nb (.inl h)
            have nbr : ¬ R' b := fun h => nb (.inr h)
            rcases ha with ha1 | har
            · exact absurd ((g₁.exitK a b ha1 ab kb nb1) ▸ hc1R) nbr
            · exact uniq_sh a b har ab ⟨kb, fun yb => nb1 (hsubU b (hsubY b yb).1)⟩ nbr
          have strict : sites G R₁ < sites G U' := by
            have d := sites_drop (G := G) (p := U') (a := c₁) (.inr hc1R)
            have le : sites G R₁ ≤ sites G (fun v => U' v ∧ v ≠ c₁) :=
              sites_mono fun v hv => ⟨.inl hv, fun e => g₁.nc (e ▸ hv)⟩
            omega
          have := hmax U' c' g'; omega
        · -- `c₁ ∉ R'` ⇒ `j_h1_c1_in_R1` crosses `R'` inside `(R₁ ∩ K_Y) ∪ {c₁}`, forcing `c' = c₁`!
          obtain ⟨a_c, b_c, _, ha_c, hb_c, nb_c, ab_c⟩ := Join.cross (U := R') j_h1_c1_in_R1 ⟨hh1R, h1_KY⟩ hc1R
          have b_KY : K_Y b_c := hb_c.elim (fun h => h.2) (fun e => e ▸ c1_KY)
          have bc_eq : b_c = c' := uniq_sh a_c b_c ha_c ab_c b_KY nb_c
          have c'_eq_c1 : c' = c₁ := by
            rcases hb_c with ⟨rb, _⟩ | rfl
            · exact absurd (bc_eq ▸ rb) c'out.2
            · exact bc_eq.symm
          let U' : V → Prop := fun v => R₁ v ∨ (R' v ∧ K_out v ∧ v ≠ c₁)
          have g' : GoodCut7B3 D U' c₁ := by
            refine ⟨fun v hv => hv.elim (g₁.sub v) (fun h => h.1.2.1), fun v hv => .inl (g₁.has1 v hv),
              g₁.cK, fun h => h.elim g₁.nc (fun h => h.2.2 rfl), ?_,
              fun a ha ar => ha.elim (fun h => g₁.noR a h ar) (fun h => noR' a h.1 ar),
              fun a ha aw => ha.elim (fun h => g₁.no2 a h aw) (fun h => no2' a h.1 aw),
              fun a ha aw => ha.elim (fun h => g₁.no3 a h aw) (fun h => no3' a h.1 aw)⟩
            intro a b ha ab kb nb
            have nb1 : ¬ R₁ b := fun h => nb (.inl h)
            rcases ha with ha1 | har
            · exact g₁.exitK a b ha1 ab kb nb1
            · by_cases bc : b = c₁; · exact bc
              have nbr : ¬ R' b := fun hr => nb (.inr ⟨hr, ⟨kb, nb1⟩, bc⟩)
              exact (uniq_sh a b har.1 ab ⟨kb, fun yb => nb1 (hsubU b (hsubY b yb).1)⟩ nbr).trans c'_eq_c1
          have strict : sites G R₁ < sites G U' := by
            have d := sites_drop (G := G) (p := U') (a := u) (.inr ⟨⟨huR, u_KY⟩, ⟨hu.1, hu.2.1⟩, hu.2.2⟩)
            have le : sites G R₁ ≤ sites G (fun v => U' v ∧ v ≠ u) :=
              sites_mono fun v hv => ⟨.inl hv, fun e => hu.2.1 (e ▸ hv)⟩
            omega
          have := hmax U' c₁ g'; omega
      · -- `Rm h₁ ∧ ¬ Rm u`: `B = 0`, `c₁ ∈ R'` (via `j_h1_c1_in_R1`), `R₁ ∪ R'` strictly larger at `u`!
        have h1 := le_total_of_mem (f := fun v => if ¬ Rm v then sup v else 0) (G.complete u)
        have h2 : (if ¬ Rm u then sup u else 0) = 1 := by simp [huR, sup, addBoard, single, uh1]
        have hB0 : B = 0 := by omega
        obtain ⟨noR', no2', no3', noPass⟩ := hB_no_sink hB0
        have c1_in_R' : R' c₁ := by
          apply Classical.byContradiction; intro nc1
          obtain ⟨a_c, b_c, _, ha_c, hb_c, nb_c, ab_c⟩ := Join.cross (U := R') j_h1_c1_in_R1 ⟨hh1R, h1_KY⟩ nc1
          have b_KY : K_Y b_c := hb_c.elim (fun h => h.2) (fun e => e ▸ c1_KY)
          have bu : b_c ≠ u := fun e => hb_c.elim (fun h => hu.2.1 (e ▸ h.1)) (fun e' => hu.2.2 (e.symm.trans e'))
          exact noPass a_c b_c ha_c ab_c ⟨b_KY, fun e => nb_c ⟨e ▸ hh1R, b_KY⟩, bu⟩ (fun hr => nb_c ⟨hr, b_KY⟩)
        let U' : V → Prop := fun v => R₁ v ∨ R' v
        have g' : GoodCut7B3 D U' u := by
          refine ⟨fun v hv => hv.elim (g₁.sub v) (fun h => h.2.1), fun v hv => .inl (g₁.has1 v hv),
            hu.1, fun h => h.elim hu.2.1 (fun hr => huR hr.1), ?_,
            fun a ha ar => ha.elim (fun h => g₁.noR a h ar) (fun h => noR' a h ar),
            fun a ha aw => ha.elim (fun h => g₁.no2 a h aw) (fun h => no2' a h aw),
            fun a ha aw => ha.elim (fun h => g₁.no3 a h aw) (fun h => no3' a h aw)⟩
          intro a b ha ab kb nb
          have nb1 : ¬ R₁ b := fun h => nb (.inl h)
          have nbr : ¬ R' b := fun h => nb (.inr h)
          rcases ha with ha1 | har
          · exact absurd ((g₁.exitK a b ha1 ab kb nb1) ▸ c1_in_R') nbr
          · apply Classical.byContradiction; intro bu
            have b_KY : K_Y b := ⟨kb, fun yb => nb1 (hsubU b (hsubY b yb).1)⟩
            exact noPass a b har ab ⟨b_KY, fun e => nbr ⟨e ▸ hh1R, b_KY⟩, bu⟩ (fun hr => nbr ⟨hr, b_KY⟩)
        have strict : sites G R₁ < sites G U' := by
          have d := sites_drop (G := G) (p := U') (a := c₁) (.inr c1_in_R')
          have le : sites G R₁ ≤ sites G (fun v => U' v ∧ v ≠ c₁) :=
            sites_mono fun v hv => ⟨.inl hv, fun e => g₁.nc (e ▸ hv)⟩
          omega
        have := hmax U' u g'; omega
    · by_cases huR : Rm u
      · -- `¬ Rm h₁ ∧ Rm u`: `B = 0`, walk `u → h₂` in `K_out` forces `h₂ ∈ R'`, contradicting `no2'`!
        have h1 := le_total_of_mem (f := fun v => if ¬ Rm v then sup v else 0) (G.complete D.h₁)
        have h2 : (if ¬ Rm D.h₁ then sup D.h₁ else 0) = 1 := by simp [hh1R, sup, addBoard, single, uh1.symm]
        have hB0 : B = 0 := by omega
        obtain ⟨_, no2', _, noPass⟩ := hB_no_sink hB0
        have nh2_R' : ¬ R' D.h₂ := fun h => no2' D.h₂ h D.f₂.hw
        obtain ⟨a_c, b_c, _, ha_c, hb_out, nb_c, ab_c⟩ := Join.cross (U := R')
          (hKout_conn u D.h₂ ⟨hu.1, hu.2.1⟩ ⟨D.K_h₂, h2_nR1⟩) ⟨huR, u_KY⟩ nh2_R'
        have b_KY : K_Y b_c := ⟨hb_out.1, fun yb => hb_out.2 (hsubU b_c (hsubY b_c yb).1)⟩
        have bh1 : b_c ≠ D.h₁ := fun e => hb_out.2 (e ▸ h1_R1)
        exact noPass a_c b_c ha_c ab_c ⟨b_KY, bh1, fun e => nb_c ⟨e ▸ huR, b_KY⟩⟩ (fun hr => nb_c ⟨hr, b_KY⟩)
      · -- `¬ Rm h₁ ∧ ¬ Rm u`: `total (¬ Rm) sup ≥ 2`, contradicting `hB_le`!
        have ge2 : 2 ≤ total G.verts (fun v => if ¬ Rm v then sup v else 0) := by
          have hle := total_le_total (xs := G.verts)
            (f := fun v => (if v = D.h₁ then 1 else 0) + (if v = u then 1 else 0))
            (g := fun v => if ¬ Rm v then sup v else 0) (fun v _ => by
              by_cases vh : v = D.h₁
              · subst v; simp [hh1R, sup, addBoard, single, uh1.symm]
              · by_cases vu : v = u
                · subst v; simp [huR, sup, addBoard, single, vh]
                · simp [vh, vu])
          rw [total_add, total_ite_eq G.nodup (G.complete D.h₁), total_ite_eq G.nodup (G.complete u)] at hle; omega
        omega

/-- **Per-rotation normalizer for `7B-3` Step 5:**
    Given `z, ExtZ` missing `r`, `N(K₄) ⊆ {w₄, z}`, `K₄ → z (1)`, a maximal `GoodCut7B3 D R c`,
    and `u_z ∈ K_rest` touching `z`, EITHER delivers `2` to `r` OR produces `(U, Far, Y, a)` with:
    `c ≠ h₁`, `U = Join G R h₁`, `Far ⊆ U \ {h₁}`, `Y = U \ (Far ∪ {h₁})`, `a ∈ Y`,
    `hfork : onSet Y ⊞ single h₁ 1 ⊞ P₁ ⊞ single c 1 → single c 2 ⊞ single w₁ 1`,
    `N(Far) ⊆ Far ∪ {h₁, w₁}`, `K \ (Far ∪ {h₁})` misses `w₁`, `z, ExtZ` miss `w₁`, and `U` misses `w₄`! -/
theorem norm_rot_7B3 (D : FFFHs G r C) (jh₃ : D.K D.h₃) (nh₄ : ¬ D.K D.h₄)
    (k4_to_z : Can G (onSet (Join G D.O D.h₄) ⊞ single D.x₄ 2) (single D.z 1))
    (z_nr : ¬ G.adj D.z r)
    (ext_nr : ¬ ∃ u, (∃ z₁, G.adj D.z z₁ ∧ Join G (fun x => D.O x ∧ ¬ D.K x ∧ ¬ Join G D.O D.h₄ x) z₁ u) ∧ G.adj u r)
    {R : V → Prop} {c : V} (g : GoodCut7B3 D R c)
    (hmax : ∀ R' c', GoodCut7B3 D R' c' → sites G R' ≤ sites G R)
    {u_z : V} (huz : D.K u_z ∧ ¬ R u_z ∧ u_z ≠ c) (zuz : G.adj D.z u_z) :
    Delivers G C r 2 ∨
    ∃ (U Far Y : V → Prop) (a : V),
      c ≠ D.h₁ ∧ (∀ v, U v → R v) ∧ (∀ v, U v ↔ Join G R D.h₁ v) ∧ U D.h₁ ∧
      (∀ v, U v → Join G U D.h₁ v) ∧
      (∀ u v, U u → G.adj u v → D.K v → ¬ U v → v = c) ∧
      (∀ v, Far v → U v ∧ v ≠ D.h₁) ∧
      (∀ v, Y v ↔ U v ∧ v ≠ D.h₁ ∧ ¬ Far v) ∧
      Y a ∧ 1 ≤ D.P₁ a ∧
      Can G (onSet Y ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c 1) (single c 2 ⊞ single D.w₁ 1) ∧
      (∀ u, U u → ¬ G.adj u D.w₄) ∧
      (∀ u v, Far u → G.adj u v → Far v ∨ v = D.h₁ ∨ v = D.w₁) ∧
      (∀ u, D.K u → ¬ Far u → u ≠ D.h₁ → ¬ G.adj u D.w₁) ∧
      ¬ G.adj D.z D.w₁ ∧
      (∀ u, (∃ z₁, G.adj D.z z₁ ∧ Join G (fun x => D.O x ∧ ¬ D.K x ∧ ¬ Join G D.O D.h₄ x) z₁ u) → ¬ G.adj u D.w₁) := by
  classical
  let K₄ : V → Prop := Join G D.O D.h₄
  let ExtO : V → Prop := fun x => D.O x ∧ ¬ D.K x ∧ ¬ K₄ x
  let ExtZ : V → Prop := fun v => ∃ z₁, G.adj D.z z₁ ∧ Join G ExtO z₁ v
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_rest : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  have disjK4 : ∀ v, D.K v → ¬ K₄ v := fun v a b => nh₄ (a.trans b.symm)
  have h2_nR : ¬ R D.h₂ := fun h => g.no2 D.h₂ h D.f₂.hw
  have h3_nR : ¬ R D.h₃ := fun h => g.no3 D.h₃ h D.f₃.hw
  have hKout_conn : ∀ x y, K_out x → K_out y → Join G K_out x y := fun x y hx hy =>
    comp_compl_of_shell_one D.K_conn g.exitK hx.1 hx.2 hy.1 hy.2
  have out_win := D.out_wins_one_K23 jh₃ g.exitK g.no2 g.no3
  have hbig := D.hbig_of_max7B3 g hmax
  obtain ⟨a, b, hle, ah, bh⟩ := D.split_full_pairs D.f₁
  have haR : R a := g.has1 a (by have := hle a; simp [single] at this; omega)
  have hbR : R b := g.has1 b (by have := hle b; simp [single] at this; omega)
  -- **Step 1: Clear `c = h₁`!**
  by_cases hch : c = D.h₁
  · left
    let M_a : V → Prop := Join G R a
    have h1r : D.h₁ ≠ r := fun e => by have := D.f₁.hub; rw [e, D.root] at this; omega
    have nrMa : ¬ M_a r := fun h => by have := (g.sub r h.last).last; simp [O, D.root] at this
    obtain ⟨u, t, hu, nt, ut, th1, _⟩ := cutless_of_two D.conn M_a D.h₁ h1r ⟨a, .refl haR⟩ nrMa (fun _ _ => id)
    have hntR : ¬ R t := fun rt => nt (hu.tail ut rt)
    have hntK : ¬ D.K t := fun kt => th1 ((g.exitK u t hu.last ut kt hntR).trans hch)
    have ct : C t = 0 := (D.not_O_iff_zero t).1 fun ot => hntK ((g.sub u hu.last).tail ut ot)
    have nMa_zero : ∀ w, C w = 0 → ¬ M_a w := fun w cw h => by have := (g.sub w h.last).last; unfold O at this; omega
    rcases D.only_zero t ct with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ut (g.noR u hu.last)
    · -- `M_a ~ w₁`: use `rot231.pigeon_two_comps_5` on `K_rest`!
      have ca : Can G (onSet M_a ⊞ single a 2) (single D.w₁ 1) :=
        (go (Join.in_comp hu (.refl haR)) ut (nMa_zero D.w₁ D.f₁.door.2)).more fun v => by
          by_cases e : v = a
          · subst v; simp [addBoard, onSet, single, M_a, Join.refl haR]
          · simp [addBoard, single, e, M_a]
      have cb : Can G (single b 2 ⊞ single D.h₁ 1) (single D.w₁ 1) := LeafFiveProof.can_half_door bh D.f₁.hw
      have w1_full : Can G (onSet M_a ⊞ D.P₁ ⊞ single D.h₁ 1) (single r 1) :=
        (LeafFiveProof.can_join_door D.f₁.door.1 ca cb).more fun v => by have := hle v; simp only [addBoard]; omega
      have hcov_h1 : ∀ v, onSet M_a v + single D.h₁ 1 v + onSet K_rest v + D.P₁ v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
        have cov := D.cover v
        by_cases vh : v = D.h₁
        · subst v
          have nm : ¬ M_a D.h₁ := fun h => g.nc (hch.symm ▸ h.last)
          have nk : ¬ K_rest D.h₁ := fun h => h.2.2 hch.symm
          have oh := D.O_h₁; simp only [O] at oh
          simp only [onSet, single, ite_true, if_neg nm, if_neg nk, if_pos oh] at cov ⊢; omega
        · by_cases hm : M_a v
          · have nk : ¬ K_rest v := fun h => h.2.1 hm.last
            have ov := (g.sub v hm.last).last; simp only [O] at ov
            simp only [onSet, single, if_neg vh, if_pos hm, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases hk : K_rest v
            · have ov := hk.1.last; simp only [O] at ov
              simp only [onSet, single, if_neg vh, if_neg hm, if_pos hk, if_pos ov] at cov ⊢; omega
            · simp only [onSet, single, if_neg vh, if_neg hm, if_neg hk] at cov ⊢; omega
      have h2Kr : K_rest D.h₂ := ⟨D.K_h₂, h2_nR, hch ▸ D.dh₁₂.symm⟩
      have h3Kr : K_rest D.h₃ := ⟨jh₃, h3_nR, hch ▸ D.dh₁₃.symm⟩
      have sP2 : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv =>
        ⟨D.sP₂_K v hv, fun rv => D.dh₁₂.symm ((g.exitK v D.h₂ rv (D.f₂.near v hv) D.K_h₂ h2_nR).trans hch),
         fun e => by have := D.f₂.le D.h₁; have := D.f₂.even D.h₁; have := D.f₁.hub; rw [e, hch] at hv; omega⟩
      have sP3 : ∀ v, 1 ≤ D.P₃ v → K_rest v := fun v hv =>
        ⟨D.sP₃_K jh₃ v hv, fun rv => D.dh₁₃.symm ((g.exitK v D.h₃ rv (D.f₃.near v hv) jh₃ h3_nR).trans hch),
         fun e => by have := D.f₃.le D.h₁; have := D.f₃.even D.h₁; have := D.f₁.hub; rw [e, hch] at hv; omega⟩
      by_cases hj23 : Join G K_rest D.h₂ D.h₃
      · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
        have w2 : Can G (onSet K_rest ⊞ D.P₂ ⊞ D.P₃) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₃ (((Join.refl (sP2 x₂ (by omega))).tail x₂h₂ h2Kr).trans hj23)).more fun v => by
            by_cases e : v = x₂
            · subst v; simp [addBoard, single]; omega
            · simp [addBoard, single, e]
        exact D.deliver_of_can w1_full w2 fun v => by have := hcov_h1 v; simp only [addBoard]; omega
      let K₂ : V → Prop := Join G K_rest D.h₂
      let K₃ : V → Prop := Join G K_rest D.h₃
      have disj23 : ∀ v, K₂ v → ¬ K₃ v := fun v a b => hj23 (a.trans b.symm)
      obtain ⟨z₂, jz₂, z₂c⟩ := (hKout_conn D.h₂ c ⟨D.K_h₂, h2_nR⟩ ⟨g.cK, g.nc⟩).hit_first (hch ▸ D.dh₁₂.symm)
      obtain ⟨z₃, cz₃, jz₃⟩ := (hKout_conn c D.h₃ ⟨g.cK, g.nc⟩ ⟨jh₃, h3_nR⟩).leave_last (hch ▸ D.dh₁₃)
      have z2K2 : K₂ z₂ := jz₂.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩
      have z3K3 : K₃ z₃ := (jz₃.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
      have ex_rot : ∀ (Ki : V → Prop), (∀ v, Ki v → K_rest v) → (∀ x y, Ki x → G.adj x y → K_rest y → Ki y) →
          ∀ x y, Ki x → G.adj x y → Ki y ∨ y = c ∨ y = r ∨ (D.rot231 jh₃).AllE5 y := fun Ki subK cl x y hx xy => by
        have hkx := subK x hx
        by_cases ky : D.K y
        · by_cases yc : y = c; · exact .inr (.inl yc)
          by_cases ry : R y; · exact absurd (g.exitK y x ry (G.symm xy) hkx.1 hkx.2.1) hkx.2.2
          exact .inl (cl x y hx xy ⟨ky, ry, yc⟩)
        · have cy : C y = 0 := (D.not_O_iff_zero y).1 fun oy => ky (hkx.1.tail xy oy)
          rcases D.only_zero y cy with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      have hhon : ∀ v, onSet K₂ v + onSet K₃ v ≤ onSet K_rest v := fun v => by
        by_cases a : K₂ v
        · simp [onSet, a, disj23 v a, a.last]
        · by_cases b : K₃ v
          · simp [onSet, a, b, b.last]
          · simp [onSet, a, b]
      rcases (D.rot231 jh₃).pigeon_two_comps_5 (K₁ := K₂) (K₂ := K₃) (y := c)
          (fun _ j => D.j12.symm.trans j.last.1) (fun _ j => D.j12.symm.trans j.last.1)
          disj23 (fun j => j.last.2.2 rfl) (fun j => j.last.2.2 rfl) (hch ▸ h1r) (.refl h2Kr) (.refl h3Kr)
          (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
          (fun v hv => (Join.refl h2Kr).tail (G.symm (D.f₂.near v hv)) (sP2 v hv))
          (fun v hv => (Join.refl h3Kr).tail (G.symm (D.f₃.near v hv)) (sP3 v hv))
          (ex_rot K₂ (fun _ j => j.last) (fun _ _ j xy ky => j.tail xy ky))
          (ex_rot K₃ (fun _ j => j.last) (fun _ _ j xy ky => j.tail xy ky))
          ⟨z₂, z2K2, G.symm z₂c⟩ ⟨z₃, z3K3, cz₃⟩ with
        hwin | ⟨⟨v₂, hv₂, v₂w1⟩, _⟩ | ⟨⟨v₃, hv₃, v₃w1⟩, _⟩
      · exact D.deliver_of_can w1_full hwin fun v => by
          have := hcov_h1 v; have := hhon v
          have hP1 : (D.rot231 jh₃).P₁ v = D.P₂ v := rfl
          have hP2 : (D.rot231 jh₃).P₂ v = D.P₃ v := rfl
          simp only [addBoard]; omega
      · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
        have x2K2 : K₂ x₂ := (Join.refl h2Kr).tail (G.symm x₂h₂) (sP2 x₂ (by omega))
        have s2 : Can G (onSet K₂ ⊞ D.P₂) (single D.w₁ 1) :=
          LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans hv₂) x2K2) v₂w1
            (fun h => by have := h.last.1.last; have := D.f₁.door.2; unfold O at this; omega)
        have w1 := LeafFiveProof.can_join_door D.f₁.door.1 ca s2
        have b_h1 : Can G (single b 2 ⊞ single D.h₁ 1) (single D.h₁ 2) :=
          ((Can.move bh).left (single D.h₁ 1)).less fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]
        have w2 : Can G (single b 2 ⊞ single D.h₁ 1 ⊞ onSet K₃ ⊞ D.P₃) (single r 1) :=
          (((b_h1.trans (Can.move (hch ▸ cz₃))).left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₃ (Join.in_comp z3K3.symm z3K3)).more fun v => by
              simp only [addBoard, K₃]; omega)
        exact D.deliver_of_can w1 w2 fun v => by
          have := hcov_h1 v; have := hhon v; have := hle v; simp only [addBoard]; omega
      · obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D.f₃
        have x3K3 : K₃ x₃ := (Join.refl h3Kr).tail (G.symm x₃h₃) (sP3 x₃ (by omega))
        have s3 : Can G (onSet K₃ ⊞ D.P₃) (single D.w₁ 1) :=
          LeafFiveProof.FFFH.comp_send_rim D.P₃ px₃ (Join.in_comp (x3K3.symm.trans hv₃) x3K3) v₃w1
            (fun h => by have := h.last.1.last; have := D.f₁.door.2; unfold O at this; omega)
        have w1 := LeafFiveProof.can_join_door D.f₁.door.1 ca s3
        have b_h1 : Can G (single b 2 ⊞ single D.h₁ 1) (single D.h₁ 2) :=
          ((Can.move bh).left (single D.h₁ 1)).less fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]
        have w2 : Can G (single b 2 ⊞ single D.h₁ 1 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
          (((b_h1.trans (Can.move (hch ▸ G.symm z₂c))).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
              simp only [addBoard, K₂]; omega)
        exact D.deliver_of_can w1 w2 fun v => by
          have := hcov_h1 v; have := hhon v; have := hle v; simp only [addBoard]; omega
    · exact absurd ut (g.no2 u hu.last)
    · exact absurd ut (g.no3 u hu.last)
    · have ca : Can G (onSet M_a ⊞ single a 2) (single D.w₄ 1) :=
        (go (Join.in_comp hu (.refl haR)) ut (nMa_zero D.w₄ D.door₄.2)).more fun v => by
          by_cases e : v = a
          · subst v; simp [addBoard, onSet, single, M_a, Join.refl haR]
          · simp [addBoard, single, e, M_a]
      have w1 : Can G (onSet M_a ⊞ D.P₁ ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        (LeafFiveProof.can_join_door D.door₄.1 ca (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)).more fun v => by
          have := hle v; simp only [addBoard]; omega
      refine D.deliver_of_can w1 out_win fun v => ?_
      have cov := D.cover v
      by_cases vh : v = D.h₄
      · subst v
        have nm : ¬ M_a D.h₄ := fun h => nh₄ (g.sub D.h₄ h.last)
        have nk : ¬ (D.K D.h₄ ∧ ¬ R D.h₄) := fun h => nh₄ h.1
        have oh := D.O_h₄; simp only [O] at oh
        simp only [addBoard, onSet, single, ite_true, if_neg nm, if_neg nk, if_pos oh] at cov ⊢; omega
      · by_cases hm : M_a v
        · have nk : ¬ (D.K v ∧ ¬ R v) := fun h => h.2 hm.last
          have ov := (g.sub v hm.last).last; simp only [O] at ov
          simp only [addBoard, onSet, single, if_neg vh, if_pos hm, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hk : D.K v ∧ ¬ R v
          · have ov := hk.1.last; simp only [O] at ov
            simp only [addBoard, onSet, single, if_neg vh, if_neg hm, if_pos hk, if_pos ov] at cov ⊢; omega
          · simp only [addBoard, onSet, single, if_neg vh, if_neg hm, if_neg hk] at cov ⊢; omega
    · -- `M_a ~ z` → `M_a + K₄ → z (2)` + `single b 2 → h₁ (= c) (1)` → `close_c1_and_z2_K23`!
      have ca : Can G (onSet M_a ⊞ single a 2) (single D.z 1) :=
        (go (Join.in_comp hu (.refl haR)) ut (nMa_zero D.z D.cz)).more fun v => by
          by_cases e : v = a
          · subst v; simp [addBoard, onSet, single, M_a, Join.refl haR]
          · simp [addBoard, single, e, M_a]
      have hAz : Can G (onSet M_a ⊞ single a 2 ⊞ onSet K₄ ⊞ single D.x₄ 2) (single D.z 2) :=
        ((ca.add k4_to_z).more fun v => by simp only [K₄, addBoard]; omega).less fun v => by
          by_cases e : v = D.z <;> simp [addBoard, single, e]
      refine D.close_c1_and_z2_K23 jh₃ g hmax (A_c := single b 2)
        (A_z := onSet M_a ⊞ single a 2 ⊞ onSet K₄ ⊞ single D.x₄ 2)
        (Can.move (hch.symm ▸ bh)) hAz (fun v => ?_) huz zuz
      have cov := D.cover v; have hp := hle v
      by_cases hm : M_a v
      · have nk4 : ¬ K₄ v := disjK4 v (g.sub v hm.last)
        have nko : ¬ (D.K v ∧ ¬ R v) := fun h => h.2 hm.last
        have ov := (g.sub v hm.last).last; simp only [O] at ov
        simp only [addBoard, onSet, if_pos hm, if_neg nk4, if_neg nko, if_pos ov] at cov ⊢; omega
      · by_cases hk4 : K₄ v
        · have nko : ¬ (D.K v ∧ ¬ R v) := fun h => disjK4 v h.1 hk4
          have ov := hk4.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg hm, if_pos hk4, if_neg nko, if_pos ov] at cov ⊢; omega
        · by_cases hko : D.K v ∧ ¬ R v
          · have ov := hko.1.last; simp only [O] at ov
            simp only [addBoard, onSet, if_neg hm, if_neg hk4, if_pos hko, if_pos ov] at cov ⊢; omega
          · simp only [addBoard, onSet, if_neg hm, if_neg hk4, if_neg hko] at cov ⊢; omega
  -- **Step 2: Now `c ≠ h₁`, so `h₁ ∈ R`! Define `U, Far, Y`!**
  have hhR : R D.h₁ := Classical.byContradiction fun n => hch (g.exitK a D.h₁ haR ah D.K_h₁ n).symm
  let U : V → Prop := Join G R D.h₁
  have haU : U a := (Join.refl hhR).tail (G.symm ah) haR
  have hbU : U b := (Join.refl hhR).tail (G.symm bh) hbR
  have ah_ne : a ≠ D.h₁ := fun e => G.irrefl _ (e ▸ ah)
  have bh_ne : b ≠ D.h₁ := fun e => G.irrefl _ (e ▸ bh)
  have U_exitK : ∀ u v, U u → G.adj u v → D.K v → ¬ U v → v = c := fun u v hu uv kv nv =>
    g.exitK u v hu.last uv kv fun rv => nv (hu.tail uv rv)
  -- Clear `U ~ w₄`!
  by_cases hUw4 : ∃ u, U u ∧ G.adj u D.w₄
  · left; obtain ⟨u, hu, uw4⟩ := hUw4
    have nw4U : ¬ U D.w₄ := fun h => by have := (g.sub D.w₄ h.last).last; have := D.door₄.2; unfold O at this; omega
    have sU : Can G (onSet U ⊞ D.P₁) (single D.w₄ 1) :=
      LeafFiveProof.FFFH.comp_send_rim D.P₁ (by have := hle a; simp [single] at this; omega)
        (Join.in_comp (haU.symm.trans hu) haU) uw4 nw4U
    have w1 := LeafFiveProof.can_join_door D.door₄.1 sU (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
    refine D.deliver_of_can w1 out_win fun v => ?_
    have cov := D.cover v
    by_cases vh : v = D.h₄
    · subst v
      have nu : ¬ U D.h₄ := fun h => nh₄ (g.sub D.h₄ h.last)
      have nk : ¬ (D.K D.h₄ ∧ ¬ R D.h₄) := fun h => nh₄ h.1
      have oh := D.O_h₄; simp only [O] at oh
      simp only [addBoard, onSet, single, ite_true, if_neg nu, if_neg nk, if_pos oh] at cov ⊢; omega
    · by_cases hu' : U v
      · have nk : ¬ (D.K v ∧ ¬ R v) := fun h => h.2 hu'.last
        have ov := (g.sub v hu'.last).last; simp only [O] at ov
        simp only [addBoard, onSet, single, if_neg vh, if_pos hu', if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hk : D.K v ∧ ¬ R v
        · have ov := hk.1.last; simp only [O] at ov
          simp only [addBoard, onSet, single, if_neg vh, if_neg hu', if_pos hk, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, single, if_neg vh, if_neg hu', if_neg hk] at cov ⊢; omega
  let U_nh : V → Prop := fun v => U v ∧ v ≠ D.h₁
  let Far : V → Prop := fun v => U_nh v ∧ ∃ u, Join G U_nh v u ∧ G.adj u D.w₁
  let Y : V → Prop := fun v => U_nh v ∧ ¬ Far v
  have clear_in_Far : ∀ {x y : V}, (∀ v, single x 2 v + single y 2 v ≤ D.P₁ v) →
      G.adj y D.h₁ → Far x → Delivers G C r 2 := fun {x y} hxy yh ⟨hxnh, u, ju, uw1⟩ => by
    have nw1U : ¬ U_nh D.w₁ := fun h => by have := (g.sub D.w₁ h.1.last).last; have := D.f₁.door.2; unfold O at this; omega
    have sx : Can G (onSet U_nh ⊞ single x 2) (single D.w₁ 1) :=
      (go ju uw1 nw1U).more fun v => by
        by_cases e : v = x
        · subst v; simp [addBoard, onSet, single, hxnh]
        · simp [addBoard, single, e]
    have sy : Can G (single y 2 ⊞ single D.h₁ 1) (single D.w₁ 1) := LeafFiveProof.can_half_door yh D.f₁.hw
    have w1 : Can G (onSet U ⊞ D.P₁) (single r 1) :=
      (LeafFiveProof.can_join_door D.f₁.door.1 sx sy).more fun v => by
        have hp := hxy v
        have hon : onSet U_nh v + single D.h₁ 1 v ≤ onSet U v := by
          by_cases vh : v = D.h₁
          · subst v; simp [onSet, single, U_nh, U, Join.refl hhR]
          · by_cases hv : U v <;> simp [onSet, single, U_nh, vh, hv]
        simp only [addBoard]; omega
    refine D.deliver_of_can w1 out_win fun v => ?_
    have cov := D.cover v
    by_cases hu : U v
    · have no : ¬ (D.K v ∧ ¬ R v) := fun h => h.2 hu.last
      have ov := (g.sub v hu.last).last; simp only [O] at ov
      simp only [addBoard, onSet, if_pos hu, if_neg no, if_pos ov] at cov ⊢; omega
    · by_cases ho : D.K v ∧ ¬ R v
      · have ov := ho.1.last; simp only [O] at ov
        simp only [addBoard, onSet, if_neg hu, if_pos ho, if_pos ov] at cov ⊢; omega
      · simp only [addBoard, onSet, if_neg hu, if_neg ho] at cov ⊢; omega
  by_cases haF : Far a; · exact .inl (clear_in_Far hle bh haF)
  by_cases hbF : Far b; · exact .inl (clear_in_Far (fun v => by have := hle v; omega) ah hbF)
  have haY : Y a := ⟨⟨haU, ah_ne⟩, haF⟩
  -- **Step 3: Check whether `Join G Y a` touches `c`! If NOT, `close_Y1_miss_c1` closes it!**
  let Ya : V → Prop := Join G Y a
  by_cases hYa_c : ∃ u, Ya u ∧ G.adj u c
  · obtain ⟨ua, jua, uat⟩ := hYa_c
    have ncYa : ¬ Ya c := fun h => g.nc h.last.1.1.last
    have hfork : Can G (onSet Y ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c 1) (single c 2 ⊞ single D.w₁ 1) := by
      have sa : Can G (onSet Y ⊞ single a 2) (single c 1) :=
        (go (Join.in_comp jua (.refl haY)) uat ncYa).more fun v => by
          by_cases e : v = a
          · subst v; simp [addBoard, onSet, single, Ya, Join.refl haY, haY]
          · by_cases hy : Ya v
            · simp [addBoard, onSet, single, e, Ya, hy, hy.last]
            · simp [addBoard, onSet, single, e, Ya, hy]
      have sb : Can G (single b 2 ⊞ single D.h₁ 1) (single D.w₁ 1) := LeafFiveProof.can_half_door bh D.f₁.hw
      exact (((sa.left (single c 1)).less fun v => by by_cases e : v = c <;> simp [addBoard, single, e]).add sb).more fun v => by
        have hp := hle v; simp only [addBoard]; omega
    have hcov_fork : ∀ v, (onSet Y ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c 1) v +
        onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
      have cov := D.cover v
      by_cases vc : v = c
      · subst v
        have ny : ¬ Y c := fun h => g.nc h.1.1.last
        have nk : ¬ (D.K c ∧ ¬ R c ∧ c ≠ c) := fun h => h.2.2 rfl
        have oc := g.cK.last; simp only [O] at oc
        simp only [addBoard, onSet, single, ite_true, if_neg ny, if_neg hch, if_neg nk, if_pos oc] at cov ⊢; omega
      · by_cases vh : v = D.h₁
        · subst v
          have ny : ¬ Y D.h₁ := fun h => h.1.2 rfl
          have nk : ¬ (D.K D.h₁ ∧ ¬ R D.h₁ ∧ D.h₁ ≠ c) := fun h => h.2.1 hhR
          have oh := D.O_h₁; simp only [O] at oh
          simp only [addBoard, onSet, single, ite_true, if_neg vc, if_neg ny, if_neg nk, if_pos oh] at cov ⊢; omega
        · by_cases hy : Y v
          · have nk : ¬ (D.K v ∧ ¬ R v ∧ v ≠ c) := fun h => h.2.1 hy.1.1.last
            have ov := (g.sub v hy.1.1.last).last; simp only [O] at ov
            simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_pos hy, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases hk : D.K v ∧ ¬ R v ∧ v ≠ c
            · have ov := hk.1.last; simp only [O] at ov
              simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_pos hk, if_pos ov] at cov ⊢; omega
            · simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_neg hk] at cov ⊢; omega
    -- **Step 4: Clear `K_out ~ w₁` via `close_c2_target_K23` + `rest_sub_wins_no_w1`!**
    by_cases hkout_w1 : ∃ u, (D.K u ∧ ¬ R u) ∧ G.adj u D.w₁
    · obtain ⟨u, hu, uw1⟩ := hkout_w1
      refine .inl (D.close_c2_target_K23 jh₃ g.cK g.nc g.exitK g.no2 g.no3 hbig
        (A_in := onSet Y ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c 1) (T_ext := single D.w₁ 1) (t := D.w₁)
        (.inr (.inl rfl)) hfork
        (LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (Can.refl _))
        (fun h => absurd h D.w_ne_r.1) hcov_fork
        (fun subK h2K h3K sP2 sP3 closed c2 c3 now1 w1 hsum =>
          D.deliver_of_can w1 (D.rest_sub_wins_no_w1 jh₃ g.cK g.exitK subK h2K h3K sP2 sP3 closed c2 c3 now1)
            fun v => by have hcf := hcov_fork v; have hs := hsum v; simp only [addBoard] at hcf hs ⊢; omega)
        hu uw1)
    have rest_win_now1 := D.rest_wins_one_K23_no_w1 jh₃ g.cK g.nc g.exitK g.no2 g.no3
      (fun u ku nru _ => fun uw1 => hkout_w1 ⟨u, ⟨ku, nru⟩, uw1⟩)
    -- **Step 5: Clear `z ~ w₁` and `ExtZ ~ w₁` via `close_c2_target_K23 (t = z)` + `u_z ∈ K_rest`!**
    have close_z_or_ext_w1 : Can G (single D.z 2 ⊞ onSet ExtO) (single D.w₁ 1) → Delivers G C r 2 := fun hzw1 => by
      let A_in_z : Board V := onSet Y ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c 1 ⊞ onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO
      let T_ext_z : Board V := single D.w₁ 1 ⊞ onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO
      have hAc2_z : Can G A_in_z (single c 2 ⊞ T_ext_z) :=
        (hfork.left (onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO)).more (fun v => by simp only [A_in_z, addBoard]; omega) |>.less
          (fun v => by simp only [T_ext_z, addBoard]; omega)
      have hzz : Can G (single D.z 1 ⊞ (onSet K₄ ⊞ single D.x₄ 2)) (single D.z 2) :=
        ((Can.refl (G := G) (single D.z 1)).add k4_to_z).less fun v => by
          by_cases e : v = D.z <;> simp [addBoard, single, e]
      have ht_one_z : Can G (single D.z 1 ⊞ T_ext_z) (single r 1) :=
        ((hzz.left (onSet ExtO ⊞ single D.w₁ 1)).trans
          (((hzw1.left (single D.w₁ 1)).more fun v => by simp only [addBoard]; omega).trans
            (LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (Can.refl _)))).more fun v => by
              simp only [T_ext_z, addBoard]; omega
      have hcov_z : ∀ v, A_in_z v + onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
        have cov := D.cover v
        by_cases hk4 : K₄ v
        · have ny : ¬ Y v := fun h => disjK4 v (g.sub v h.1.1.last) hk4
          have vh : v ≠ D.h₁ := fun e => disjK4 v (e ▸ D.K_h₁) hk4
          have vc : v ≠ c := fun e => disjK4 v (e ▸ g.cK) hk4
          have ne : ¬ ExtO v := fun h => h.2.2 hk4
          have nk : ¬ (D.K v ∧ ¬ R v ∧ v ≠ c) := fun h => disjK4 v h.1 hk4
          have ov := hk4.last; simp only [O] at ov
          simp only [A_in_z, addBoard, onSet, single, if_neg ny, if_neg vh, if_neg vc, if_pos hk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases he : ExtO v
          · have ny : ¬ Y v := fun h => he.2.1 (g.sub v h.1.1.last)
            have vh : v ≠ D.h₁ := fun e => he.2.1 (e ▸ D.K_h₁)
            have vc : v ≠ c := fun e => he.2.1 (e ▸ g.cK)
            have nk : ¬ (D.K v ∧ ¬ R v ∧ v ≠ c) := fun h => he.2.1 h.1
            have ov := he.1; simp only [O] at ov
            simp only [A_in_z, addBoard, onSet, single, if_neg ny, if_neg vh, if_neg vc, if_neg hk4, if_pos he, if_neg nk, if_pos ov] at cov ⊢; omega
          · have hcf := hcov_fork v
            have vx4 : v ≠ D.x₄ := fun e => hk4 (e ▸ (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄)
            simp only [A_in_z, addBoard, onSet, single, if_neg hk4, if_neg he, if_neg vx4] at hcf ⊢; omega
      exact D.close_c2_target_K23 jh₃ g.cK g.nc g.exitK g.no2 g.no3 hbig
        (A_in := A_in_z) (T_ext := T_ext_z) (t := D.z) (.inr (.inr (.inr rfl)))
        hAc2_z ht_one_z (fun h => absurd h D.zr) hcov_z
        (fun subK h2K h3K sP2 sP3 closed c2 c3 _ w1 hsum =>
          D.deliver_of_can w1 (D.rest_sub_wins_no_w1 jh₃ g.cK g.exitK subK h2K h3K sP2 sP3 closed c2 c3
            (fun ⟨u, hu, uw1⟩ => hkout_w1 ⟨u, ⟨(subK u hu).1, (subK u hu).2.1⟩, uw1⟩))
            fun v => by have := hcov_z v; have := hsum v; simp only [addBoard]; omega)
        ⟨huz.1, huz.2.1⟩ (G.symm zuz)
    by_cases hzw1 : G.adj D.z D.w₁
    · exact .inl (close_z_or_ext_w1 ((Can.move hzw1).more fun v => by simp only [addBoard]; omega))
    by_cases hextw1 : ∃ u, ExtZ u ∧ G.adj u D.w₁
    · obtain ⟨u, ⟨z₁, zz₁, jz₁⟩, uw1⟩ := hextw1
      have nw1E : ¬ ExtO D.w₁ := fun h => by have := h.1; have := D.f₁.door.2; unfold O at this; omega
      exact .inl (close_z_or_ext_w1 ((((Can.move zz₁).left (onSet ExtO)).more fun v => by simp only [addBoard]; omega).trans
        ((go jz₁ uw1 nw1E).more fun v => by simp only [addBoard]; omega)))
    -- **Step 6: Clear `c ~ Far`, `Far ~ z`, and `R \ U ~ w₁`!**
    have join_in_Far : ∀ {x y : V}, Join G U_nh x y → Far y → Join G Far x y := by
      intro x y j hy
      induction j with
      | refl _ => exact .refl hy
      | tail j' xy _ ih =>
        have hx : Far _ := ⟨j'.last, hy.2.choose, ((Join.refl j'.last).tail xy hy.1).trans hy.2.choose_spec.1, hy.2.choose_spec.2⟩
        exact (ih hx).tail xy hy
    by_cases hcF : ∃ v, Far v ∧ G.adj c v
    · obtain ⟨vf, ⟨vfnh, uf, juf, ufw1⟩, cvf⟩ := hcF
      have nw1U : ¬ U_nh D.w₁ := fun h => by have := (g.sub D.w₁ h.1.last).last; have := D.f₁.door.2; unfold O at this; omega
      have hufF : Far uf := ⟨juf.last, uf, .refl juf.last, ufw1⟩
      have f_w1 : Can G (single c 2 ⊞ onSet Far) (single D.w₁ 1) :=
        (((Can.move cvf).left (onSet Far)).more fun v => by simp only [addBoard]; omega).trans
          ((go (join_in_Far juf hufF) ufw1 (fun h => nw1U h.1)).more fun v => by simp only [addBoard]; omega)
      have w1 : Can G ((onSet Y ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c 1) ⊞ onSet Far) (single r 1) :=
        ((hfork.left (onSet Far)).more fun v => by simp only [addBoard]; omega).trans
          (((f_w1.left (single D.w₁ 1)).more fun v => by simp only [addBoard]; omega).trans
            (LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (Can.refl _)))
      refine .inl (D.deliver_of_can w1 rest_win_now1 fun v => ?_)
      have cov := D.cover v
      by_cases hf : Far v
      · have vc : v ≠ c := fun e => g.nc (e ▸ hf.1.1.last)
        have vh : v ≠ D.h₁ := hf.1.2
        have ny : ¬ Y v := fun y => y.2 hf
        have nk : ¬ (D.K v ∧ ¬ R v ∧ v ≠ c) := fun k => k.2.1 hf.1.1.last
        have ov := (g.sub v hf.1.1.last).last; simp only [O] at ov
        simp only [addBoard, onSet, single, if_pos hf, if_neg vc, if_neg vh, if_neg ny, if_neg nk, if_pos ov] at cov ⊢; omega
      · have hcf := hcov_fork v
        simp only [addBoard, onSet, if_neg hf] at hcf ⊢; omega
    by_cases hFz : ∃ v, Far v ∧ G.adj D.z v
    · obtain ⟨vf, ⟨vfnh, uf, juf, ufw1⟩, zvf⟩ := hFz
      have nw1U : ¬ U_nh D.w₁ := fun h => by have := (g.sub D.w₁ h.1.last).last; have := D.f₁.door.2; unfold O at this; omega
      have hufF : Far uf := ⟨juf.last, uf, .refl juf.last, ufw1⟩
      have f_w1 : Can G (single D.z 2 ⊞ onSet Far) (single D.w₁ 1) :=
        (((Can.move zvf).left (onSet Far)).more fun v => by simp only [addBoard]; omega).trans
          ((go (join_in_Far juf hufF) ufw1 (fun h => nw1U h.1)).more fun v => by simp only [addBoard]; omega)
      let A_in_f : Board V := onSet Y ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c 1 ⊞ onSet Far ⊞ onSet K₄ ⊞ single D.x₄ 2
      let T_ext_f : Board V := single D.w₁ 1 ⊞ onSet Far ⊞ onSet K₄ ⊞ single D.x₄ 2
      have hAc2_f : Can G A_in_f (single c 2 ⊞ T_ext_f) :=
        (hfork.left (onSet Far ⊞ onSet K₄ ⊞ single D.x₄ 2)).more (fun v => by simp only [A_in_f, addBoard]; omega) |>.less
          (fun v => by simp only [T_ext_f, addBoard]; omega)
      have hzz : Can G (single D.z 1 ⊞ (onSet K₄ ⊞ single D.x₄ 2)) (single D.z 2) :=
        ((Can.refl (G := G) (single D.z 1)).add k4_to_z).less fun v => by
          by_cases e : v = D.z <;> simp [addBoard, single, e]
      have ht_one_f : Can G (single D.z 1 ⊞ T_ext_f) (single r 1) :=
        ((hzz.left (onSet Far ⊞ single D.w₁ 1)).trans
          (((f_w1.left (single D.w₁ 1)).more fun v => by simp only [addBoard]; omega).trans
            (LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (Can.refl _)))).more fun v => by
              simp only [T_ext_f, addBoard]; omega
      have hcov_f : ∀ v, A_in_f v + onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
        have cov := D.cover v
        by_cases hf : Far v
        · have vc : v ≠ c := fun e => g.nc (e ▸ hf.1.1.last)
          have vh : v ≠ D.h₁ := hf.1.2
          have ny : ¬ Y v := fun y => y.2 hf
          have nk4 : ¬ K₄ v := disjK4 v (g.sub v hf.1.1.last)
          have nk : ¬ (D.K v ∧ ¬ R v ∧ v ≠ c) := fun k => k.2.1 hf.1.1.last
          have ov := (g.sub v hf.1.1.last).last; simp only [O] at ov
          simp only [A_in_f, addBoard, onSet, single, if_pos hf, if_neg vc, if_neg vh, if_neg ny, if_neg nk4, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hk4 : K₄ v
          · have ny : ¬ Y v := fun h => disjK4 v (g.sub v h.1.1.last) hk4
            have vh : v ≠ D.h₁ := fun e => disjK4 v (e ▸ D.K_h₁) hk4
            have vc : v ≠ c := fun e => disjK4 v (e ▸ g.cK) hk4
            have nk : ¬ (D.K v ∧ ¬ R v ∧ v ≠ c) := fun h => disjK4 v h.1 hk4
            have ov := hk4.last; simp only [O] at ov
            simp only [A_in_f, addBoard, onSet, single, if_neg hf, if_neg ny, if_neg vh, if_neg vc, if_pos hk4, if_neg nk, if_pos ov] at cov ⊢; omega
          · have hcf := hcov_fork v
            have vx4 : v ≠ D.x₄ := fun e => hk4 (e ▸ (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄)
            simp only [A_in_f, addBoard, onSet, single, if_neg hf, if_neg hk4, if_neg vx4] at hcf ⊢; omega
      refine .inl (D.close_c2_target_K23 jh₃ g.cK g.nc g.exitK g.no2 g.no3 hbig
        (A_in := A_in_f) (T_ext := T_ext_f) (t := D.z) (.inr (.inr (.inr rfl)))
        hAc2_f ht_one_f (fun h => absurd h D.zr) hcov_f
        (fun subK h2K h3K sP2 sP3 closed c2 c3 _ w1 hsum =>
          D.deliver_of_can w1 (D.rest_sub_wins_no_w1 jh₃ g.cK g.exitK subK h2K h3K sP2 sP3 closed c2 c3
            (fun ⟨u, hu, uw1⟩ => hkout_w1 ⟨u, ⟨(subK u hu).1, (subK u hu).2.1⟩, uw1⟩))
            fun v => by have := hcov_f v; have := hsum v; simp only [addBoard]; omega)
        ⟨huz.1, huz.2.1⟩ (G.symm zuz))
    by_cases hRU_w1 : ∃ u, R u ∧ ¬ U u ∧ G.adj u D.w₁
    · obtain ⟨u, huR, huU, uw1⟩ := hRU_w1
      let Cu : V → Prop := Join G R u
      have disj_CuU : ∀ v, Cu v → ¬ U v := fun v a b => huU (b.trans a.symm)
      obtain ⟨uc, vc, _, juc, kvc, nvc, ucvc⟩ := Join.cross (U := Cu) (D.K_conn u D.h₂ (g.sub u huR) D.K_h₂)
        (.refl huR) (fun j => h2_nR j.last)
      have nvcR : ¬ R vc := fun rv => nvc (juc.tail ucvc rv)
      have vc_eq : vc = c := g.exitK uc vc juc.last ucvc kvc nvcR
      have nw1Cu : ¬ Cu D.w₁ := fun h => by have := (g.sub D.w₁ h.last).last; have := D.f₁.door.2; unfold O at this; omega
      have c_to_w1 : Can G (single c 2 ⊞ onSet Cu) (single D.w₁ 1) :=
        (((Can.move (vc_eq ▸ G.symm ucvc)).left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp juc.symm juc) uw1 nw1Cu).more fun v => by simp only [addBoard, Cu]; omega)
      have w1 : Can G ((onSet Y ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c 1) ⊞ onSet Cu) (single r 1) :=
        ((hfork.left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
          (((c_to_w1.left (single D.w₁ 1)).more fun v => by simp only [addBoard]; omega).trans
            (LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (Can.refl _)))
      refine .inl (D.deliver_of_can w1 rest_win_now1 fun v => ?_)
      have cov := D.cover v
      by_cases hc : Cu v
      · have ny : ¬ Y v := fun y => disj_CuU v hc y.1.1
        have vh : v ≠ D.h₁ := fun e => disj_CuU v hc (e ▸ .refl hhR)
        have vc' : v ≠ c := fun e => g.nc (e ▸ hc.last)
        have nk : ¬ (D.K v ∧ ¬ R v ∧ v ≠ c) := fun k => k.2.1 hc.last
        have ov := (g.sub v hc.last).last; simp only [O] at ov
        simp only [addBoard, onSet, single, if_pos hc, if_neg ny, if_neg vh, if_neg vc', if_neg nk, if_pos ov] at cov ⊢; omega
      · have hcf := hcov_fork v
        simp only [addBoard, onSet, if_neg hc] at hcf ⊢; omega
    -- **Step 7: Package normalized rotation!**
    right
    refine ⟨U, Far, Y, a, hch, fun _ j => j.last, fun _ => Iff.rfl, .refl hhR,
      fun _ j => Join.in_comp j (.refl hhR), U_exitK, fun _ h => h.1,
      fun _ => ⟨fun ⟨⟨u, nh⟩, nf⟩ => ⟨u, nh, nf⟩, fun ⟨u, nh, nf⟩ => ⟨⟨u, nh⟩, nf⟩⟩,
      haY, by have := hle a; simp [single] at this; omega, hfork, fun u hu uw4 => hUw4 ⟨u, hu, uw4⟩, ?_, ?_, hzw1, fun u hu uw1 => hextw1 ⟨u, hu, uw1⟩⟩
    · intro u v hu uv
      by_cases kv : D.K v
      · by_cases vh : v = D.h₁; · exact .inr (.inl vh)
        by_cases uv' : U v
        · exact .inl ⟨⟨uv', vh⟩, hu.2.choose, (Join.refl ⟨uv', vh⟩).tail (G.symm uv) hu.1 |>.trans hu.2.choose_spec.1,
            hu.2.choose_spec.2⟩
        · exact absurd ⟨u, hu, (U_exitK u v hu.1.1 uv kv uv') ▸ G.symm uv⟩ hcF
      · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv ((g.sub u hu.1.1.last).tail uv ov)
        rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd uv (g.noR u hu.1.1.last)
        · exact .inr (.inr rfl)
        · exact absurd uv (g.no2 u hu.1.1.last)
        · exact absurd uv (g.no3 u hu.1.1.last)
        · exact absurd ⟨u, hu.1.1, uv⟩ hUw4
        · exact absurd ⟨u, hu, G.symm uv⟩ hFz
    · intro u ku nF uh uw1
      by_cases ru : R u
      · by_cases uu : U u
        · exact nF ⟨⟨uu, uh⟩, u, .refl ⟨uu, uh⟩, uw1⟩
        · exact hRU_w1 ⟨u, ru, uu, uw1⟩
      · exact hkout_w1 ⟨u, ⟨ku, ru⟩, uw1⟩
  · -- `¬ (∃ u, Ya u ∧ G.adj u c)` → `close_Y1_miss_c1`!
    left
    have h1r : D.h₁ ≠ r := fun e => by have := D.f₁.hub; rw [e, D.root] at this; omega
    have nrYa : ¬ Ya r := fun h' => by have := (g.sub r h'.last.1.1.last).last; simp [O, D.root] at this
    obtain ⟨ua, t, jua, nt, uat, th1, _⟩ := cutless_of_two D.conn Ya D.h₁ h1r ⟨a, .refl haY⟩ nrYa (fun _ _ => id)
    have t_eq_z : t = D.z := by
      have nY : ¬ Y t := fun yt => nt (jua.tail uat yt)
      by_cases kt : D.K t
      · by_cases ut : U t
        · exfalso
          have tnh : U_nh t := ⟨ut, th1⟩
          have tF : Far t := Classical.byContradiction fun nf => nY ⟨tnh, nf⟩
          exact jua.last.2 ⟨jua.last.1, tF.2.choose, (Join.refl jua.last.1).tail uat tnh |>.trans tF.2.choose_spec.1,
            tF.2.choose_spec.2⟩
        · exact absurd ⟨ua, jua, (U_exitK ua t jua.last.1.1 uat kt ut) ▸ uat⟩ hYa_c
      · have ct : C t = 0 := (D.not_O_iff_zero t).1 fun ot => kt ((g.sub ua jua.last.1.1.last).tail uat ot)
        rcases D.only_zero t ct with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd uat (g.noR ua jua.last.1.1.last)
        · exact absurd ⟨jua.last.1, ua, .refl jua.last.1, uat⟩ jua.last.2
        · exact absurd uat (g.no2 ua jua.last.1.1.last)
        · exact absurd uat (g.no3 ua jua.last.1.1.last)
        · exact absurd ⟨ua, jua.last.1.1, uat⟩ hUw4
        · rfl
    subst t_eq_z
    have nzYa : ¬ Ya D.z := fun h' => by have := (g.sub D.z h'.last.1.1.last).last; simp [O, D.cz] at this
    have hMa_z : Can G (onSet Ya ⊞ single a 2) (single D.z 1) :=
      (go (Join.in_comp jua (.refl haY)) uat nzYa).more fun v => by
        by_cases e : v = a
        · subst v; simp [addBoard, onSet, single, Ya, Join.refl haY]
        · simp [addBoard, single, e, Ya]
    exact D.close_Y1_miss_c1 jh₃ nh₄ g hmax hch (fun _ j => j.last) (fun _ => Iff.rfl)
      (fun _ j => j.last.1) (fun x y hx xy ky => by
        by_cases yh : y = D.h₁; · exact .inr yh
        by_cases uy : U y
        · by_cases fy : Far y
          · exfalso; exact hx.last.2 ⟨hx.last.1, fy.2.choose,
              ((Join.refl hx.last.1).tail xy ⟨uy, yh⟩).trans fy.2.choose_spec.1, fy.2.choose_spec.2⟩
          · exact .inl (hx.tail xy ⟨⟨uy, yh⟩, fy⟩)
        · exact absurd ⟨x, hx, (U_exitK x y hx.last.1.1 xy ky uy) ▸ xy⟩ hYa_c)
      hle ah bh (.refl haY) hMa_z k4_to_z huz zuz

/-- **Case `7B-3` (`K h₃ ∧ ¬ K h₄`):** Three full hubs in `K`, half hub `h₄` in separate component `K₄`. -/
theorem case_7B3 (D : FFFHs G r C) (jh₃ : D.K D.h₃) (nh₄ : ¬ D.K D.h₄) : Delivers G C r 2 := by
  classical
  let K₄ : V → Prop := Join G D.O D.h₄
  let ExtO : V → Prop := fun x => D.O x ∧ ¬ D.K x ∧ ¬ K₄ x
  let ExtZ : V → Prop := fun v => ∃ z₁, G.adj D.z z₁ ∧ Join G ExtO z₁ v
  have disjK4 : ∀ v, D.K v → ¬ K₄ v := fun v a b => nh₄ (a.trans b.symm)
  have x4K4 : K₄ D.x₄ := (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄
  have cov_K_K4 : ∀ v, onSet D.K v + onSet K₄ v + D.P₁ v + D.P₂ v + D.P₃ v + single D.x₄ 2 v ≤ C v := fun v => by
    have cov := D.cover v
    by_cases hk : D.K v
    · have ov := hk.last; simp only [O] at ov
      simp only [onSet, if_pos hk, if_neg (disjK4 v hk), if_pos ov] at cov ⊢; omega
    · by_cases hk4 : K₄ v
      · have ov := hk4.last; simp only [O] at ov
        simp only [onSet, if_neg hk, if_pos hk4, if_pos ov] at cov ⊢; omega
      · simp only [onSet, if_neg hk, if_neg hk4] at cov ⊢; omega
  -- **Step 0: Normalize `K₄` (`N(K₄) ⊆ {w₄, z}`, `k4_to_z`)!**
  by_cases k4_r : ∃ u, K₄ u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := k4_r
    have nrK4 : ¬ K₄ r := fun h => by have := h.last; simp [O, D.root] at this
    have w4 : Can G (onSet K₄ ⊞ single D.x₄ 2) (single r 1) :=
      (go (Join.in_comp (x4K4.symm.trans hu) x4K4) ur nrK4).more fun v => by
        by_cases e : v = D.x₄
        · subst v; simp [addBoard, onSet, single, K₄, x4K4]
        · simp [addBoard, single, e, K₄]
    exact D.deliver_of_can D.K_joined_win w4 fun v => by have := cov_K_K4 v; simp only [addBoard]; omega
  have clear_K4_wi : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : D'.K = D.K)
      (cov' : ∀ v, onSet D.K v + onSet K₄ v + D'.P₁ v + D'.P₂ v + D'.P₃ v + single D.x₄ 2 v ≤ C v),
      (∃ u, K₄ u ∧ G.adj u D'.w₁) → Delivers G C r 2 := by
    intro D' jh3' eqK cov' ⟨u, hu, uw1⟩
    have nw1K4 : ¬ K₄ D'.w₁ := fun h => by have := h.last; have := D'.f₁.door.2; unfold O at this; omega
    have s4 : Can G (onSet K₄ ⊞ single D.x₄ 2) (single D'.w₁ 1) :=
      (go (Join.in_comp (x4K4.symm.trans hu) x4K4) uw1 nw1K4).more fun v => by
        by_cases e : v = D.x₄
        · subst v; simp [addBoard, onSet, single, K₄, x4K4]
        · simp [addBoard, single, e, K₄]
    have h1K : D.K D'.h₁ := eqK ▸ D'.K_h₁
    have neu : Can G (D'.P₁ ⊞ single D'.h₁ 1) (single D'.h₁ 1 ⊞ single D'.w₁ 1) := LeafFiveProof.full_neutral D'.f₁
    have w1 : Can G (single D'.w₁ 1 ⊞ single D'.w₁ 1) (single r 1) :=
      LeafFiveProof.can_join_door D'.f₁.door.1 (Can.refl _) (Can.refl _)
    have w2 : Can G (onSet D.K ⊞ D'.P₂ ⊞ D'.P₃) (single r 1) :=
      ((D'.rot231 jh3').K_joined_win).more fun v => by
        have keq : (D'.rot231 jh3').K v ↔ D.K v :=
          ⟨fun j => eqK ▸ (D'.j12.trans j), fun j => D'.j12.symm.trans (by change D'.K v; rw [eqK]; exact j)⟩
        have hP1 : (D'.rot231 jh3').P₁ v = D'.P₂ v := rfl
        have hP2 : (D'.rot231 jh3').P₂ v = D'.P₃ v := rfl
        by_cases kv : D.K v <;> simp [addBoard, onSet, kv, keq, hP1, hP2]
    have tot : Can G ((onSet K₄ ⊞ single D.x₄ 2) ⊞ (D'.P₁ ⊞ single D'.h₁ 1) ⊞
        (onSet (fun v => D.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ D'.P₃)) (single r 2) :=
      (((s4.add neu).left (onSet (fun v => D.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ D'.P₃)).more fun v => by
        simp only [addBoard]; omega).trans (((w1.add w2).more fun v => by
          have hon : onSet D.K v ≤ single D'.h₁ 1 v + onSet (fun v => D.K v ∧ v ≠ D'.h₁) v := by
            by_cases e : v = D'.h₁
            · subst v; simp [onSet, single, h1K]
            · by_cases kv : D.K v <;> simp [onSet, single, e, kv]
          simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e])
    refine Can.deliver.1 (tot.more fun v => ?_)
    have hc := cov' v
    have hon : single D'.h₁ 1 v + onSet (fun v => D.K v ∧ v ≠ D'.h₁) v ≤ onSet D.K v := by
      by_cases e : v = D'.h₁
      · subst v; simp [onSet, single, h1K]
      · by_cases kv : D.K v <;> simp [onSet, single, e, kv]
    simp only [addBoard]; omega
  have j23 : D.swap12.K D.swap12.h₃ := D.j12.symm.trans jh₃
  have j32 : (D.swap13 jh₃).K (D.swap13 jh₃).h₃ := jh₃.symm.trans D.j12
  have eqK12 : D.swap12.K = D.K := funext fun v => propext ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
  have eqK13 : (D.swap13 jh₃).K = D.K := funext fun v => propext ⟨fun j => jh₃.trans j, fun j => jh₃.symm.trans j⟩
  by_cases k4_w1 : ∃ u, K₄ u ∧ G.adj u D.w₁
  · exact clear_K4_wi D jh₃ rfl cov_K_K4 k4_w1
  by_cases k4_w2 : ∃ u, K₄ u ∧ G.adj u D.w₂
  · exact clear_K4_wi D.swap12 j23 eqK12 (fun v => by have := cov_K_K4 v; change onSet D.K v + onSet K₄ v + D.P₂ v + D.P₁ v + D.P₃ v + single D.x₄ 2 v ≤ C v; omega) k4_w2
  by_cases k4_w3 : ∃ u, K₄ u ∧ G.adj u D.w₃
  · exact clear_K4_wi (D.swap13 jh₃) j32 eqK13 (fun v => by have := cov_K_K4 v; change onSet D.K v + onSet K₄ v + D.P₃ v + D.P₁ v + D.P₂ v + single D.x₄ 2 v ≤ C v; omega) k4_w3
  have k4_ex : ∀ u v, K₄ u → G.adj u v → K₄ v ∨ v = D.w₄ ∨ v = D.z := fun u v hu uv => by
    by_cases kv : K₄ v; · exact .inl kv
    have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hu.tail uv ov)
    rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ⟨u, hu, uv⟩ k4_r
    · exact absurd ⟨u, hu, uv⟩ k4_w1
    · exact absurd ⟨u, hu, uv⟩ k4_w2
    · exact absurd ⟨u, hu, uv⟩ k4_w3
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have nrK4 : ¬ K₄ r := fun h => by have := h.last; simp [O, D.root] at this
  have nzK4 : ¬ K₄ D.z := fun h => by have := h.last; simp [O, D.cz] at this
  obtain ⟨u4z, ju4z, u4zz⟩ := reach_exit (cutless_of_two D.conn)
    (fun u v hu uv nv _ => (k4_ex u v hu uv).resolve_left nv) D.w_ne_r.2.2.2 nrK4 (fun _ _ => id) x4K4
  have k4_to_z : Can G (onSet K₄ ⊞ single D.x₄ 2) (single D.z 1) :=
    (go ju4z u4zz nzK4).more fun v => by
      by_cases e : v = D.x₄
      · subst v; simp [addBoard, onSet, single, x4K4]
      · simp [addBoard, single, e]
  -- **Step 1: Obtain maximal `GoodCut7B3` `(R₁, c₁), (R₂, c₂), (R₃, c₃)` for all 3 rotations!**
  rcases D.goodCut7B3_or_win jh₃ with w | ex1; · exact w
  obtain ⟨R₁, c₁, g₁, max1⟩ := D.exists_max_goodCut7B3 ex1
  rcases D.swap12.goodCut7B3_or_win j23 with w | ex2; · exact w
  obtain ⟨R₂, c₂, g₂, max2⟩ := D.swap12.exists_max_goodCut7B3 ex2
  rcases (D.swap13 jh₃).goodCut7B3_or_win j32 with w | ex3; · exact w
  obtain ⟨R₃, c₃, g₃, max3⟩ := (D.swap13 jh₃).exists_max_goodCut7B3 ex3
  have hbig1 := D.hbig_of_max7B3 g₁ max1
  have out_win1 := D.out_wins_one_K23 jh₃ g₁.exitK g₁.no2 g₁.no3
  -- **Step 2: If `z` misses ALL of `K`, clear `K ~ r` and `K ~ w₄` → `close_K_only_w123`!**
  by_cases hKz : ∃ u, D.K u ∧ G.adj u D.z
  rotate_left
  · have K_nz : ∀ u, D.K u → ¬ G.adj u D.z := fun u ku uz => hKz ⟨u, ku, uz⟩
    obtain ⟨a₁, b₁, hle1, _, _⟩ := D.split_full_pairs D.f₁
    have ha1 : R₁ a₁ := g₁.has1 a₁ (by have := hle1 a₁; simp [single] at this; omega)
    have hb1 : R₁ b₁ := g₁.has1 b₁ (by have := hle1 b₁; simp [single] at this; omega)
    let A₁ : V → Prop := fun v => Join G R₁ a₁ v ∨ Join G R₁ b₁ v
    have subA1 : ∀ v, A₁ v → R₁ v := fun _ h => h.elim (fun j => j.last) (fun j => j.last)
    have A1_w4_win : (∃ u, A₁ u ∧ G.adj u D.w₄) → Delivers G C r 2 := fun ⟨u, hu, uw4⟩ => by
      have nw4R : ∀ (M : V → Prop), (∀ v, M v → R₁ v) → ¬ M D.w₄ := fun M s h => by
        have := (g₁.sub D.w₄ (s D.w₄ h)).last; have := D.door₄.2; unfold O at this; omega
      have sA : Can G (onSet A₁ ⊞ D.P₁) (single D.w₄ 1) := by
        rcases hu with j | j
        · exact (go (Join.in_comp j (.refl ha1)) uw4 (nw4R _ fun _ x => x.last)).more fun v => by
            have hp := hle1 v; by_cases e : v = a₁
            · subst v; simp only [addBoard, onSet, single, A₁, if_pos (Or.inl (Join.refl ha1)), if_pos (Join.refl ha1), if_true] at hp ⊢; omega
            · by_cases ja : Join G R₁ a₁ v
              · simp only [addBoard, onSet, single, A₁, if_neg e, if_pos ja, if_pos (Or.inl ja)]; omega
              · simp only [addBoard, onSet, single, A₁, if_neg e, if_neg ja]; omega
        · exact (go (Join.in_comp j (.refl hb1)) uw4 (nw4R _ fun _ x => x.last)).more fun v => by
            have hp := hle1 v; by_cases e : v = b₁
            · subst v; simp only [addBoard, onSet, single, A₁, if_pos (Or.inr (Join.refl hb1)), if_pos (Join.refl hb1), if_true] at hp ⊢; omega
            · by_cases jb : Join G R₁ b₁ v
              · simp only [addBoard, onSet, single, A₁, if_neg e, if_pos jb, if_pos (Or.inr jb)]; omega
              · simp only [addBoard, onSet, single, A₁, if_neg e, if_neg jb]; omega
      have w1 := LeafFiveProof.can_join_door D.door₄.1 sA (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      refine D.deliver_of_can w1 out_win1 fun v => ?_
      have cov := D.cover v
      by_cases vh : v = D.h₄
      · subst v
        have na : ¬ A₁ D.h₄ := fun h => nh₄ (g₁.sub D.h₄ (subA1 D.h₄ h))
        have nk : ¬ (D.K D.h₄ ∧ ¬ R₁ D.h₄) := fun h => nh₄ h.1
        have oh := D.O_h₄; simp only [O] at oh
        simp only [addBoard, onSet, single, ite_true, if_neg na, if_neg nk, if_pos oh] at cov ⊢; omega
      · by_cases ha : A₁ v
        · have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => h.2 (subA1 v ha)
          have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
          simp only [addBoard, onSet, single, if_neg vh, if_pos ha, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hk : D.K v ∧ ¬ R₁ v
          · have ov := hk.1.last; simp only [O] at ov
            simp only [addBoard, onSet, single, if_neg vh, if_neg ha, if_pos hk, if_pos ov] at cov ⊢; omega
          · simp only [addBoard, onSet, single, if_neg vh, if_neg ha, if_neg hk] at cov ⊢; omega
    by_cases hA1w4 : ∃ u, A₁ u ∧ G.adj u D.w₄; · exact A1_w4_win hA1w4
    -- `N(A₁) ⊆ {w₁, c₁}` → `L1` gives `A₁ ⊞ P₁ → single c₁ 2` (since `w₁ (2)` wins immediately)!
    let D2 : V → Prop := fun v => v = D.w₁ ∨ v = c₁
    have c1r : c₁ ≠ r := fun e => by have := g₁.cK.last; rw [e] at this; simp [O, D.root] at this
    have nrA1 : ¬ A₁ r := fun h => by have := (g₁.sub r (subA1 r h)).last; simp [O, D.root] at this
    have nrD2 : ¬ D2 r := fun h => h.elim D.w_ne_r.1.symm c1r.symm
    have disjA1 : ∀ v, A₁ v → ¬ D2 v := fun v hv hd => hd.elim
      (fun e => by have h1 := (g₁.sub v (subA1 v hv)).last; have h2 := D.f₁.door.2; rw [e] at h1; unfold O at h1; omega)
      (fun e => g₁.nc (e ▸ subA1 v hv))
    have exA1 : ∀ u v, A₁ u → G.adj u v → A₁ v ∨ D2 v := fun u v hu uv => by
      by_cases kv : D.K v
      · by_cases rv : R₁ v
        · exact .inl (hu.elim (fun j => .inl (j.tail uv rv)) (fun j => .inr (j.tail uv rv)))
        · exact .inr (.inr (g₁.exitK u v (subA1 u hu) uv kv rv))
      · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv ((g₁.sub u (subA1 u hu)).tail uv ov)
        rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd uv (g₁.noR u (subA1 u hu))
        · exact .inr (.inl rfl)
        · exact absurd uv (g₁.no2 u (subA1 u hu))
        · exact absurd uv (g₁.no3 u (subA1 u hu))
        · exact absurd ⟨u, hu, uv⟩ hA1w4
        · exact absurd uv (K_nz u (g₁.sub u (subA1 u hu)))
    have sP1_A1 : ∀ v, 1 ≤ D.P₁ v / 2 → A₁ v := fun v hv => by
      have hp := hle1 v; have ev := D.f₁.even v
      have := half_four D.f₁.four D.f₁.even
      -- Actually `1 ≤ D.P₁ v → v = a₁ ∨ v = b₁`! Prove via `mass G (P₁ - single a₁ 2 - single b₁ 2) = 0`!
      have vab : v = a₁ ∨ v = b₁ := by
        apply Classical.byContradiction; intro nab
        have va : v ≠ a₁ := fun e => nab (.inl e)
        have vb : v ≠ b₁ := fun e => nab (.inr e)
        have hsum : total G.verts (fun x => single a₁ 2 x + single b₁ 2 x) = 4 := by
          have m1 : total G.verts (single a₁ 2) = 2 := mass_single (G := G) a₁ 2
          have m2 : total G.verts (single b₁ 2) = 2 := mass_single (G := G) b₁ 2
          rw [total_add, m1, m2]
        have hlt := total_le_total (xs := G.verts)
          (f := fun x => single a₁ 2 x + single b₁ 2 x + if x = v then 2 else 0) (g := D.P₁) (fun x _ => by
            by_cases ex : x = v
            · subst x; simp [single, va, vb]; omega
            · have := hle1 x; simp [ex]; omega)
        rw [total_add, hsum, total_ite_eq G.nodup (G.complete v) 2] at hlt
        have := D.f₁.four; unfold mass at this; omega
      exact vab.elim (fun e => .inl (e.symm ▸ .refl ha1)) (fun e => .inr (e.symm ▸ .refl hb1))
    have fewD2 : sites G D2 ≤ 3 := by
      have := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = c₁)
      have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) c₁; dsimp only [D2]; omega
    obtain ⟨d, hd, hdelA⟩ := upN_region_two_pairs (U := fun v => D.P₁ v / 2) D.up nrA1 nrD2 disjA1 exA1 sP1_A1
      (by have := half_four D.f₁.four D.f₁.even; unfold mass; omega) fewD2
    have hA_d : Can G (onSet A₁ ⊞ D.P₁) (single d 2) := (Can.deliver.2 hdelA).more fun v => by
      have ev := D.f₁.even v; simp only [addBoard]; omega
    rcases hd with hd_eq | hd_eq
    · subst d
      refine D.deliver_of_can (hA_d.trans (Can.move D.f₁.door.1)) out_win1 fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁ v
      · have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => h.2 (subA1 v ha)
        have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
        simp only [addBoard, onSet, if_pos ha, if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hk : D.K v ∧ ¬ R₁ v
        · have ov := hk.1.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg ha, if_pos hk, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, if_neg ha, if_neg hk] at cov ⊢; omega
    subst d
    -- Now `A₁ ⊞ P₁ → single c₁ 2`! Clear `K_out ~ r`, `K_out ~ w₄`, `R₁ \ A₁ ~ w₄`!
    have hcov_A1 : ∀ v, (onSet A₁ ⊞ D.P₁) v + onSet (fun v => D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
      have cov := D.cover v
      by_cases ha : A₁ v
      · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 (subA1 v ha)
        have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
        simp only [addBoard, onSet, if_pos ha, if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
        · have ov := hk.1.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg ha, if_pos hk, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, if_neg ha, if_neg hk] at cov ⊢; omega
    have hrest_noz : ∀ {A_x : Board V} (hcov_x : ∀ v, A_x v + onSet (fun v => D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) v + D.P₂ v + D.P₃ v ≤ C v),
        ∀ {C_t Kr_sub : V → Prop},
          (∀ v, Kr_sub v → D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) → Kr_sub D.h₂ → Kr_sub D.h₃ →
          (∀ v, 1 ≤ D.P₂ v → Kr_sub v) → (∀ v, 1 ≤ D.P₃ v → Kr_sub v) →
          (∀ u v, Kr_sub u → G.adj u v → D.K v → ¬ R₁ v → v ≠ c₁ → Kr_sub v) →
          (∃ u, Join G Kr_sub D.h₂ u ∧ G.adj u c₁) → (∃ u, Join G Kr_sub D.h₃ u ∧ G.adj u c₁) →
          Can G (A_x ⊞ onSet C_t) (single r 1) →
          (∀ v, onSet C_t v + onSet Kr_sub v ≤ onSet (fun v => D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) v) →
          Delivers G C r 2 := by
      intro A_x hcov_x C_t Kr_sub subK h2K h3K sP2 sP3 closed ⟨u₂, ju₂, u₂c⟩ ⟨u₃, ju₃, u₃c⟩ w1 hsum
      have w2 : Can G (onSet Kr_sub ⊞ D.P₂ ⊞ D.P₃) (single r 1) :=
        (D.rot231 jh₃).two_full_win_rest_4 (K_rest := Kr_sub) (c := c₁)
          (fun v hv => D.j12.symm.trans (subK v hv).1) (fun h => (subK c₁ h).2.2 rfl) c1r h2K h3K sP2 sP3
          (fun u v hu uv => by
            have hku := subK u hu
            by_cases kv : D.K v
            · by_cases vc : v = c₁; · exact .inr (.inl vc)
              by_cases rv : R₁ v; · exact absurd (g₁.exitK v u rv (G.symm uv) hku.1 hku.2.1) hku.2.2
              exact .inl (closed u v hu uv kv rv vc)
            · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hku.1.tail uv ov)
              rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
              · exact .inr (.inr (.inr (.inl rfl)))
              · exact .inr (.inr (.inr (.inr (.inl rfl))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
              · exact absurd uv (K_nz u hku.1))
          ⟨u₂, ju₂, u₂c⟩ ⟨u₃, ju₃, G.symm u₃c⟩
      exact D.deliver_of_can w1 w2 fun v => by have := hcov_x v; have := hsum v; simp only [addBoard]; omega
    by_cases hkout_r : ∃ u, (D.K u ∧ ¬ R₁ u) ∧ G.adj u r
    · obtain ⟨u, hu, ur⟩ := hkout_r
      exact D.close_c2_target_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 hbig1
        (A_in := onSet A₁ ⊞ D.P₁) (T_ext := fun _ => 0) (t := r) (.inl rfl)
        (hA_d.less fun v => by simp [addBoard])
        ((Can.refl (G := G) (single r 1)).more fun v => by simp [addBoard])
        (fun _ => (Can.refl (G := G) (single r 2)).more fun v => by simp [addBoard])
        hcov_A1 (fun subK h2K h3K sP2 sP3 cl c2 c3 _ w1 hs => hrest_noz hcov_A1 subK h2K h3K sP2 sP3 cl c2 c3 w1 hs)
        hu ur
    by_cases hkout_w4 : ∃ u, (D.K u ∧ ¬ R₁ u) ∧ G.adj u D.w₄
    · obtain ⟨u, hu, uw4⟩ := hkout_w4
      let A_in4 : Board V := onSet A₁ ⊞ D.P₁ ⊞ single D.x₄ 2 ⊞ single D.h₄ 1
      let T_ext4 : Board V := single D.x₄ 2 ⊞ single D.h₄ 1
      have hcov4 : ∀ v, A_in4 v + onSet (fun v => D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
        have cov := D.cover v
        by_cases vh : v = D.h₄
        · subst v
          have na : ¬ A₁ D.h₄ := fun h => nh₄ (g₁.sub D.h₄ (subA1 D.h₄ h))
          have nk : ¬ (D.K D.h₄ ∧ ¬ R₁ D.h₄ ∧ D.h₄ ≠ c₁) := fun h => nh₄ h.1
          have oh := D.O_h₄; simp only [O] at oh
          simp only [A_in4, addBoard, onSet, single, ite_true, if_neg na, if_neg nk, if_pos oh] at cov ⊢; omega
        · by_cases ha : A₁ v
          · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 (subA1 v ha)
            have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
            simp only [A_in4, addBoard, onSet, single, if_neg vh, if_pos ha, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
            · have ov := hk.1.last; simp only [O] at ov
              simp only [A_in4, addBoard, onSet, single, if_neg vh, if_neg ha, if_pos hk, if_pos ov] at cov ⊢; omega
            · simp only [A_in4, addBoard, onSet, single, if_neg vh, if_neg ha, if_neg hk] at cov ⊢; omega
      exact D.close_c2_target_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 hbig1
        (A_in := A_in4) (T_ext := T_ext4) (t := D.w₄) (.inr (.inr (.inl rfl)))
        ((hA_d.left T_ext4).more (fun v => by simp only [A_in4, T_ext4, addBoard]; omega) |>.less
          (fun v => by simp only [T_ext4, addBoard]; omega))
        (LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄))
        (fun h => absurd h D.w_ne_r.2.2.2) hcov4
        (fun subK h2K h3K sP2 sP3 cl c2 c3 _ w1 hs => hrest_noz hcov4 subK h2K h3K sP2 sP3 cl c2 c3 w1 hs)
        hu uw4
    by_cases hRA_w4 : ∃ u, R₁ u ∧ ¬ A₁ u ∧ G.adj u D.w₄
    · obtain ⟨u, huR, huA, uw4⟩ := hRA_w4
      let Cu : V → Prop := Join G R₁ u
      have disj_CuA : ∀ v, Cu v → ¬ A₁ v := fun v hc ha => huA (ha.elim (fun j => .inl (j.trans hc.symm)) (fun j => .inr (j.trans hc.symm)))
      have h2_nR : ¬ R₁ D.h₂ := fun h => g₁.no2 D.h₂ h D.f₂.hw
      obtain ⟨uc, vc, _, juc, kvc, nvc, ucvc⟩ := Join.cross (U := Cu) (D.K_conn u D.h₂ (g₁.sub u huR) D.K_h₂)
        (.refl huR) (fun j => h2_nR j.last)
      have nvcR : ¬ R₁ vc := fun rv => nvc (juc.tail ucvc rv)
      have vc_eq : vc = c₁ := g₁.exitK uc vc juc.last ucvc kvc nvcR
      have nw4Cu : ¬ Cu D.w₄ := fun h => by have := (g₁.sub D.w₄ h.last).last; have := D.door₄.2; unfold O at this; omega
      have c_to_w4 : Can G (onSet A₁ ⊞ D.P₁ ⊞ onSet Cu) (single D.w₄ 1) :=
        ((hA_d.left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
          ((((Can.move (vc_eq ▸ G.symm ucvc)).left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp juc.symm juc) uw4 nw4Cu).more fun v => by simp only [addBoard, Cu]; omega))
      have w1 := LeafFiveProof.can_join_door D.door₄.1 c_to_w4 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      have w2 := D.rest_wins_one_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 (fun x kx _ _ => K_nz x kx)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have cov := D.cover v
      by_cases vh : v = D.h₄
      · subst v
        have na : ¬ A₁ D.h₄ := fun h => nh₄ (g₁.sub D.h₄ (subA1 D.h₄ h))
        have nc : ¬ Cu D.h₄ := fun h => nh₄ (g₁.sub D.h₄ h.last)
        have nk : ¬ (D.K D.h₄ ∧ ¬ R₁ D.h₄ ∧ D.h₄ ≠ c₁) := fun h => nh₄ h.1
        have oh := D.O_h₄; simp only [O] at oh
        simp only [addBoard, onSet, single, ite_true, if_neg na, if_neg nc, if_neg nk, if_pos oh] at cov ⊢; omega
      · by_cases ha : A₁ v
        · have nc : ¬ Cu v := fun hc => disj_CuA v hc ha
          have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 (subA1 v ha)
          have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
          simp only [addBoard, onSet, single, if_neg vh, if_pos ha, if_neg nc, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hc : Cu v
          · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 hc.last
            have ov := (g₁.sub v hc.last).last; simp only [O] at ov
            simp only [addBoard, onSet, single, if_neg vh, if_neg ha, if_pos hc, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
            · have ov := hk.1.last; simp only [O] at ov
              simp only [addBoard, onSet, single, if_neg vh, if_neg ha, if_neg hc, if_pos hk, if_pos ov] at cov ⊢; omega
            · simp only [addBoard, onSet, single, if_neg vh, if_neg ha, if_neg hc, if_neg hk] at cov ⊢; omega
    exact D.close_K_only_w123 jh₃ nh₄
      (fun u ku ur => if ru : R₁ u then g₁.noR u ru ur else hkout_r ⟨u, ⟨ku, ru⟩, ur⟩)
      (fun u ku uw4 =>
        if ru : R₁ u then
          if au : A₁ u then hA1w4 ⟨u, au, uw4⟩ else hRA_w4 ⟨u, ru, au, uw4⟩
        else hkout_w4 ⟨u, ⟨ku, ru⟩, uw4⟩)
      K_nz
  -- **Step 3: Now `z` touches `K`! Clear `(z ~ r ∨ ExtZ ~ r)`!**
  by_cases hz_or_ext_r : G.adj D.z r ∨ ∃ u, ExtZ u ∧ G.adj u r
  · have h_z2_r : Can G (single D.z 2 ⊞ onSet ExtO) (single r 1) := by
      rcases hz_or_ext_r with zr | ⟨u, ⟨z₁, zz₁, jz₁⟩, ur⟩
      · exact (Can.move zr).more fun v => by simp only [addBoard]; omega
      · have nrE : ¬ ExtO r := fun h => by have := h.1; simp [O, D.root] at this
        exact (((Can.move zz₁).left (onSet ExtO)).more fun v => by simp only [addBoard]; omega).trans
          ((go jz₁ ur nrE).more fun v => by simp only [addBoard]; omega)
    obtain ⟨a₁, b₁, hle1, _, _⟩ := D.split_full_pairs D.f₁
    have ha1 : R₁ a₁ := g₁.has1 a₁ (by have := hle1 a₁; simp [single] at this; omega)
    have hb1 : R₁ b₁ := g₁.has1 b₁ (by have := hle1 b₁; simp [single] at this; omega)
    let A₁ : V → Prop := fun v => Join G R₁ a₁ v ∨ Join G R₁ b₁ v
    have subA1 : ∀ v, A₁ v → R₁ v := fun _ h => h.elim (fun j => j.last) (fun j => j.last)
    -- Clear `A₁ ~ z` and `A₁ ~ w₄`!
    have A1_send : ∀ {t : V}, (∃ u, A₁ u ∧ G.adj u t) → C t = 0 → Can G (onSet A₁ ⊞ D.P₁) (single t 1) :=
      fun {t} ⟨u, hu, ut⟩ ct => by
        have nt : ∀ (M : V → Prop), (∀ v, M v → R₁ v) → ¬ M t := fun M s h => by
          have := (g₁.sub t (s t h)).last; unfold O at this; omega
        rcases hu with j | j
        · exact (go (Join.in_comp j (.refl ha1)) ut (nt _ fun _ x => x.last)).more fun v => by
            have hp := hle1 v; by_cases e : v = a₁
            · subst v; simp only [addBoard, onSet, single, A₁, if_pos (Or.inl (Join.refl ha1)), if_pos (Join.refl ha1), if_true] at hp ⊢; omega
            · by_cases ja : Join G R₁ a₁ v
              · simp only [addBoard, onSet, single, A₁, if_neg e, if_pos ja, if_pos (Or.inl ja)]; omega
              · simp only [addBoard, onSet, single, A₁, if_neg e, if_neg ja]; omega
        · exact (go (Join.in_comp j (.refl hb1)) ut (nt _ fun _ x => x.last)).more fun v => by
            have hp := hle1 v; by_cases e : v = b₁
            · subst v; simp only [addBoard, onSet, single, A₁, if_pos (Or.inr (Join.refl hb1)), if_pos (Join.refl hb1), if_true] at hp ⊢; omega
            · by_cases jb : Join G R₁ b₁ v
              · simp only [addBoard, onSet, single, A₁, if_neg e, if_pos jb, if_pos (Or.inr jb)]; omega
              · simp only [addBoard, onSet, single, A₁, if_neg e, if_neg jb]; omega
    by_cases hA1z : ∃ u, A₁ u ∧ G.adj u D.z
    · have hzz : Can G ((onSet A₁ ⊞ D.P₁) ⊞ (onSet K₄ ⊞ single D.x₄ 2)) (single D.z 2) :=
        ((A1_send hA1z D.cz).add k4_to_z).less fun v => by by_cases e : v = D.z <;> simp [addBoard, single, e]
      have w1 : Can G (onSet A₁ ⊞ D.P₁ ⊞ onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO) (single r 1) :=
        ((hzz.left (onSet ExtO)).trans (h_z2_r.more fun v => by simp only [addBoard]; omega)).more fun v => by
          simp only [K₄, addBoard]; omega
      refine D.deliver_of_can w1 out_win1 fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁ v
      · have nk4 : ¬ K₄ v := disjK4 v (g₁.sub v (subA1 v ha))
        have ne : ¬ ExtO v := fun h => h.2.1 (g₁.sub v (subA1 v ha))
        have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => h.2 (subA1 v ha)
        have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
        simp only [addBoard, onSet, if_pos ha, if_neg nk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hk4 : K₄ v
        · have ne : ¬ ExtO v := fun h => h.2.2 hk4
          have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => disjK4 v h.1 hk4
          have ov := hk4.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg ha, if_pos hk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases he : ExtO v
          · have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => he.2.1 h.1
            have ov := he.1; simp only [O] at ov
            simp only [addBoard, onSet, if_neg ha, if_neg hk4, if_pos he, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases hk : D.K v ∧ ¬ R₁ v
            · have ov := hk.1.last; simp only [O] at ov
              simp only [addBoard, onSet, if_neg ha, if_neg hk4, if_neg he, if_pos hk, if_pos ov] at cov ⊢; omega
            · simp only [addBoard, onSet, if_neg ha, if_neg hk4, if_neg he, if_neg hk] at cov ⊢; omega
    by_cases hA1w4 : ∃ u, A₁ u ∧ G.adj u D.w₄
    · have w1 := LeafFiveProof.can_join_door D.door₄.1 (A1_send hA1w4 D.door₄.2) (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      refine D.deliver_of_can w1 out_win1 fun v => ?_
      have cov := D.cover v
      by_cases vh : v = D.h₄
      · subst v
        have na : ¬ A₁ D.h₄ := fun h => nh₄ (g₁.sub D.h₄ (subA1 D.h₄ h))
        have nk : ¬ (D.K D.h₄ ∧ ¬ R₁ D.h₄) := fun h => nh₄ h.1
        have oh := D.O_h₄; simp only [O] at oh
        simp only [addBoard, onSet, single, ite_true, if_neg na, if_neg nk, if_pos oh] at cov ⊢; omega
      · by_cases ha : A₁ v
        · have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => h.2 (subA1 v ha)
          have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
          simp only [addBoard, onSet, single, if_neg vh, if_pos ha, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hk : D.K v ∧ ¬ R₁ v
          · have ov := hk.1.last; simp only [O] at ov
            simp only [addBoard, onSet, single, if_neg vh, if_neg ha, if_pos hk, if_pos ov] at cov ⊢; omega
          · simp only [addBoard, onSet, single, if_neg vh, if_neg ha, if_neg hk] at cov ⊢; omega
    -- `N(A₁) ⊆ {w₁, c₁}` → `L1` gives `A₁ ⊞ P₁ → single c₁ 2`!
    let D2 : V → Prop := fun v => v = D.w₁ ∨ v = c₁
    have c1r : c₁ ≠ r := fun e => by have := g₁.cK.last; rw [e] at this; simp [O, D.root] at this
    have nrA1 : ¬ A₁ r := fun h => by have := (g₁.sub r (subA1 r h)).last; simp [O, D.root] at this
    have nrD2 : ¬ D2 r := fun h => h.elim D.w_ne_r.1.symm c1r.symm
    have disjA1 : ∀ v, A₁ v → ¬ D2 v := fun v hv hd => hd.elim
      (fun e => by have h1 := (g₁.sub v (subA1 v hv)).last; have h2 := D.f₁.door.2; rw [e] at h1; unfold O at h1; omega)
      (fun e => g₁.nc (e ▸ subA1 v hv))
    have exA1 : ∀ u v, A₁ u → G.adj u v → A₁ v ∨ D2 v := fun u v hu uv => by
      by_cases kv : D.K v
      · by_cases rv : R₁ v
        · exact .inl (hu.elim (fun j => .inl (j.tail uv rv)) (fun j => .inr (j.tail uv rv)))
        · exact .inr (.inr (g₁.exitK u v (subA1 u hu) uv kv rv))
      · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv ((g₁.sub u (subA1 u hu)).tail uv ov)
        rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd uv (g₁.noR u (subA1 u hu))
        · exact .inr (.inl rfl)
        · exact absurd uv (g₁.no2 u (subA1 u hu))
        · exact absurd uv (g₁.no3 u (subA1 u hu))
        · exact absurd ⟨u, hu, uv⟩ hA1w4
        · exact absurd ⟨u, hu, uv⟩ hA1z
    have sP1_A1 : ∀ v, 1 ≤ D.P₁ v / 2 → A₁ v := fun v hv => by
      have ev := D.f₁.even v
      have vab : v = a₁ ∨ v = b₁ := by
        apply Classical.byContradiction; intro nab
        have va : v ≠ a₁ := fun e => nab (.inl e)
        have vb : v ≠ b₁ := fun e => nab (.inr e)
        have hsum : total G.verts (fun x => single a₁ 2 x + single b₁ 2 x) = 4 := by
          have m1 : total G.verts (single a₁ 2) = 2 := mass_single (G := G) a₁ 2
          have m2 : total G.verts (single b₁ 2) = 2 := mass_single (G := G) b₁ 2
          rw [total_add, m1, m2]
        have hlt := total_le_total (xs := G.verts)
          (f := fun x => single a₁ 2 x + single b₁ 2 x + if x = v then 2 else 0) (g := D.P₁) (fun x _ => by
            by_cases ex : x = v
            · subst x; simp [single, va, vb]; omega
            · have := hle1 x; simp [ex]; omega)
        rw [total_add, hsum, total_ite_eq G.nodup (G.complete v) 2] at hlt
        have := D.f₁.four; unfold mass at this; omega
      exact vab.elim (fun e => .inl (e.symm ▸ .refl ha1)) (fun e => .inr (e.symm ▸ .refl hb1))
    have fewD2 : sites G D2 ≤ 3 := by
      have := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = c₁)
      have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) c₁; dsimp only [D2]; omega
    obtain ⟨d, hd, hdelA⟩ := upN_region_two_pairs (U := fun v => D.P₁ v / 2) D.up nrA1 nrD2 disjA1 exA1 sP1_A1
      (by have := half_four D.f₁.four D.f₁.even; unfold mass; omega) fewD2
    have hA_d : Can G (onSet A₁ ⊞ D.P₁) (single d 2) := (Can.deliver.2 hdelA).more fun v => by
      have ev := D.f₁.even v; simp only [addBoard]; omega
    rcases hd with hd_eq | hd_eq
    · subst d
      refine D.deliver_of_can (hA_d.trans (Can.move D.f₁.door.1)) out_win1 fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁ v
      · have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => h.2 (subA1 v ha)
        have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
        simp only [addBoard, onSet, if_pos ha, if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hk : D.K v ∧ ¬ R₁ v
        · have ov := hk.1.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg ha, if_pos hk, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, if_neg ha, if_neg hk] at cov ⊢; omega
    subst d
    -- If `K_out ~ z`, call `close_c2_target_K23 (t = z)`; else `z` hits `R₁ \ A₁` and `K_rest` misses `z`!
    by_cases hkout_z : ∃ u, (D.K u ∧ ¬ R₁ u) ∧ G.adj u D.z
    · obtain ⟨u, hu, uz⟩ := hkout_z
      let A_in_z : Board V := onSet A₁ ⊞ D.P₁ ⊞ onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO
      let T_ext_z : Board V := onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO
      have hcov_z : ∀ v, A_in_z v + onSet (fun v => D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
        have cov := D.cover v
        by_cases ha : A₁ v
        · have nk4 : ¬ K₄ v := disjK4 v (g₁.sub v (subA1 v ha))
          have ne : ¬ ExtO v := fun h => h.2.1 (g₁.sub v (subA1 v ha))
          have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 (subA1 v ha)
          have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
          simp only [A_in_z, addBoard, onSet, if_pos ha, if_neg nk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hk4 : K₄ v
          · have ne : ¬ ExtO v := fun h => h.2.2 hk4
            have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => disjK4 v h.1 hk4
            have ov := hk4.last; simp only [O] at ov
            simp only [A_in_z, addBoard, onSet, if_neg ha, if_pos hk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases he : ExtO v
            · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => he.2.1 h.1
              have ov := he.1; simp only [O] at ov
              simp only [A_in_z, addBoard, onSet, if_neg ha, if_neg hk4, if_pos he, if_neg nk, if_pos ov] at cov ⊢; omega
            · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
              · have ov := hk.1.last; simp only [O] at ov
                simp only [A_in_z, addBoard, onSet, if_neg ha, if_neg hk4, if_neg he, if_pos hk, if_pos ov] at cov ⊢; omega
              · simp only [A_in_z, addBoard, onSet, if_neg ha, if_neg hk4, if_neg he, if_neg hk] at cov ⊢; omega
      have hzz : Can G (single D.z 1 ⊞ (onSet K₄ ⊞ single D.x₄ 2)) (single D.z 2) :=
        ((Can.refl (G := G) (single D.z 1)).add k4_to_z).less fun v => by by_cases e : v = D.z <;> simp [addBoard, single, e]
      exact D.close_c2_target_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 hbig1
        (A_in := A_in_z) (T_ext := T_ext_z) (t := D.z) (.inr (.inr (.inr rfl)))
        ((hA_d.left T_ext_z).more (fun v => by simp only [A_in_z, T_ext_z, addBoard]; omega) |>.less
          (fun v => by simp only [T_ext_z, addBoard]; omega))
        (((hzz.left (onSet ExtO)).trans (h_z2_r.more fun v => by simp only [addBoard]; omega)).more fun v => by
          simp only [T_ext_z, K₄, addBoard]; omega)
        (fun h => absurd h D.zr) hcov_z
        (fun subK h2K h3K sP2 sP3 closed ⟨u₂, ju₂, u₂c⟩ ⟨u₃, ju₃, u₃c⟩ nozK w1 hsum =>
          D.deliver_of_can w1 ((D.rot231 jh₃).two_full_win_rest_4 (c := c₁)
            (fun v hv => D.j12.symm.trans (subK v hv).1) (fun h => (subK c₁ h).2.2 rfl) c1r h2K h3K sP2 sP3
            (fun a b ha ab => by
              have hka := subK a ha
              by_cases kb : D.K b
              · by_cases bc : b = c₁; · exact .inr (.inl bc)
                by_cases rb : R₁ b; · exact absurd (g₁.exitK b a rb (G.symm ab) hka.1 hka.2.1) hka.2.2
                exact .inl (closed a b ha ab kb rb bc)
              · have cb : C b = 0 := (D.not_O_iff_zero b).1 fun ob => kb (hka.1.tail ab ob)
                rcases D.only_zero b cb with rfl | rfl | rfl | rfl | rfl | rfl
                · exact .inr (.inr (.inl rfl))
                · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
                · exact .inr (.inr (.inr (.inl rfl)))
                · exact .inr (.inr (.inr (.inr (.inl rfl))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
                · exact absurd ⟨a, ha, ab⟩ nozK)
            ⟨u₂, ju₂, u₂c⟩ ⟨u₃, ju₃, G.symm u₃c⟩)
            fun v => by
              have hcz := hcov_z v; have hs := hsum v
              have hP1 : (D.rot231 jh₃).P₁ v = D.P₂ v := rfl
              have hP2 : (D.rot231 jh₃).P₂ v = D.P₃ v := rfl
              simp only [addBoard] at hcz hs ⊢; omega)
        hu uz
    · -- `z` misses `K_out` (`K_rest`), so `hKz` gives `u ∈ R₁ \ A₁` with `u ~ z`!
      obtain ⟨u, ku, uz⟩ := hKz
      have huR : R₁ u := Classical.byContradiction fun n => hkout_z ⟨u, ⟨ku, n⟩, uz⟩
      have huA : ¬ A₁ u := fun h => hA1z ⟨u, h, uz⟩
      let Cu : V → Prop := Join G R₁ u
      have disj_CuA : ∀ v, Cu v → ¬ A₁ v := fun v hc ha => huA (ha.elim (fun j => .inl (j.trans hc.symm)) (fun j => .inr (j.trans hc.symm)))
      have h2_nR : ¬ R₁ D.h₂ := fun h => g₁.no2 D.h₂ h D.f₂.hw
      obtain ⟨uc, vc, _, juc, kvc, nvc, ucvc⟩ := Join.cross (U := Cu) (D.K_conn u D.h₂ ku D.K_h₂)
        (.refl huR) (fun j => h2_nR j.last)
      have nvcR : ¬ R₁ vc := fun rv => nvc (juc.tail ucvc rv)
      have vc_eq : vc = c₁ := g₁.exitK uc vc juc.last ucvc kvc nvcR
      have nzCu : ¬ Cu D.z := fun h => by have := (g₁.sub D.z h.last).last; simp [O, D.cz] at this
      have c_to_z : Can G (onSet A₁ ⊞ D.P₁ ⊞ onSet Cu) (single D.z 1) :=
        ((hA_d.left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
          ((((Can.move (vc_eq ▸ G.symm ucvc)).left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp juc.symm juc) uz nzCu).more fun v => by simp only [addBoard, Cu]; omega))
      have hzz : Can G ((onSet A₁ ⊞ D.P₁ ⊞ onSet Cu) ⊞ (onSet K₄ ⊞ single D.x₄ 2)) (single D.z 2) :=
        (c_to_z.add k4_to_z).less fun v => by by_cases e : v = D.z <;> simp [addBoard, single, e]
      have w1 : Can G (onSet A₁ ⊞ D.P₁ ⊞ onSet Cu ⊞ onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO) (single r 1) :=
        ((hzz.left (onSet ExtO)).trans (h_z2_r.more fun v => by simp only [addBoard]; omega)).more fun v => by
          simp only [K₄, addBoard]; omega
      have w2 := D.rest_wins_one_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3
        (fun x kx nrx _ xz => hkout_z ⟨x, ⟨kx, nrx⟩, xz⟩)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁ v
      · have nc : ¬ Cu v := fun hc => disj_CuA v hc ha
        have nk4 : ¬ K₄ v := disjK4 v (g₁.sub v (subA1 v ha))
        have ne : ¬ ExtO v := fun h => h.2.1 (g₁.sub v (subA1 v ha))
        have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 (subA1 v ha)
        have ov := (g₁.sub v (subA1 v ha)).last; simp only [O] at ov
        simp only [addBoard, onSet, if_pos ha, if_neg nc, if_neg nk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hc : Cu v
        · have nk4 : ¬ K₄ v := disjK4 v (g₁.sub v hc.last)
          have ne : ¬ ExtO v := fun h => h.2.1 (g₁.sub v hc.last)
          have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 hc.last
          have ov := (g₁.sub v hc.last).last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg ha, if_pos hc, if_neg nk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hk4 : K₄ v
          · have ne : ¬ ExtO v := fun h => h.2.2 hk4
            have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => disjK4 v h.1 hk4
            have ov := hk4.last; simp only [O] at ov
            simp only [addBoard, onSet, if_neg ha, if_neg hc, if_pos hk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases he : ExtO v
            · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => he.2.1 h.1
              have ov := he.1; simp only [O] at ov
              simp only [addBoard, onSet, if_neg ha, if_neg hc, if_neg hk4, if_pos he, if_neg nk, if_pos ov] at cov ⊢; omega
            · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
              · have ov := hk.1.last; simp only [O] at ov
                simp only [addBoard, onSet, if_neg ha, if_neg hc, if_neg hk4, if_neg he, if_pos hk, if_pos ov] at cov ⊢; omega
              · simp only [addBoard, onSet, if_neg ha, if_neg hc, if_neg hk4, if_neg he, if_neg hk] at cov ⊢; omega
  have z_nr : ¬ G.adj D.z r := fun h => hz_or_ext_r (.inl h)
  have ext_nr : ¬ ∃ u, ExtZ u ∧ G.adj u r := fun h => hz_or_ext_r (.inr h)
  -- **Step 4: If `z` misses `K_rest_i` for ANY `i ∈ {1, 2, 3}`, ONE call to `close_L2_K23` closes it!**
  have close_miss_rest : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : D'.K = D.K)
      (eqh4 : D'.h₄ = D.h₄) (eqx4 : D'.x₄ = D.x₄) (eqw4 : D'.w₄ = D.w₄) (eqz : D'.z = D.z)
      {R' : V → Prop} {c' : V} (g' : GoodCut7B3 D' R' c')
      (hmax' : ∀ R'' c'', GoodCut7B3 D' R'' c'' → sites G R'' ≤ sites G R')
      (hnoz : ∀ u, D'.K u → ¬ R' u → u ≠ c' → ¬ G.adj D.z u), Delivers G C r 2 := by
    intro D' jh3' eqK eqh4 eqx4 eqw4 eqz R' c' g' hmax' hnoz
    have nh4' : ¬ D'.K D'.h₄ := by rw [eqK, eqh4]; exact nh₄
    let S_in : V → Prop := fun v => R' v ∨ v = D.z ∨ K₄ v ∨ ExtZ v
    have extZ_O : ∀ v, ExtZ v → ExtO v := fun _ ⟨_, _, j⟩ => j.last
    refine D'.close_L2_K23 jh3' g'.cK g'.nc g'.exitK g'.no2 g'.no3 (D'.hbig_of_max7B3 g' hmax') (S_in := S_in)
      (fun _ h => .inl h) (.inr (.inl eqz))
      (fun h => h.elim (fun h1 => by have := (g'.sub r h1).last; simp [O, D.root] at this)
        (fun h => h.elim D.zr.symm (fun h => h.elim nrK4 (fun he => by have := (extZ_O r he).1; simp [O, D.root] at this))))
      (fun h => h.elim g'.nc (fun h => h.elim (fun e => by have := g'.cK.last; rw [e] at this; unfold O at this; have := D.cz; omega)
        (fun h => h.elim (fun h4 => disjK4 c' (eqK ▸ g'.cK) h4) (fun he => (extZ_O c' he).2.1 (eqK ▸ g'.cK)))))
      (fun v hv hd => hv.elim (fun h1 => by have := (g'.sub v h1).last; have := D'.allD4_zero hd; unfold O at this; omega)
        (fun h => h.elim (fun e => by
            subst v
            rcases hd with h | h | h | h
            · exact D'.dz₁ (eqz.symm ▸ h)
            · exact D'.dz₂ (eqz.symm ▸ h)
            · exact D'.dz₃ (eqz.symm ▸ h)
            · exact D'.dz₄ (eqz.symm ▸ h))
          (fun h => h.elim (fun h4 => by have := h4.last; have := D'.allD4_zero hd; unfold O at this; omega)
            (fun he => by have := (extZ_O v he).1; have := D'.allD4_zero hd; unfold O at this; omega))))
      (fun v hv ko => hv.elim ko.2 (fun h => h.elim
        (fun e => by have := ko.1.last; rw [e] at this; unfold O at this; have := D.cz; omega)
        (fun h => h.elim (fun h4 => disjK4 v (eqK ▸ ko.1) h4) (fun he => (extZ_O v he).2.1 (eqK ▸ ko.1)))))
      (fun a b ha ab => ?_) (fun v hv => .inl (g'.has1 v hv)) (.inr (.inr (.inl (eqx4.symm ▸ x4K4)))) (fun v => ?_)
    · rcases ha with ha1 | rfl | ha4 | ⟨z₁, zz₁, jz₁⟩
      · by_cases kb : D'.K b
        · by_cases b1 : R' b; · exact .inl (.inl b1)
          exact .inr (.inl (g'.exitK a b ha1 ab kb b1))
        · have cb : C b = 0 := (D'.not_O_iff_zero b).1 fun ob => kb ((g'.sub a ha1).tail ab ob)
          rcases D'.only_zero b cb with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd ab (g'.noR a ha1)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr rfl))))
          · exact .inl (.inr (.inl eqz))
      · by_cases kb : D'.K b
        · by_cases b1 : R' b; · exact .inl (.inl b1)
          by_cases bc : b = c'; · exact .inr (.inl bc)
          exact absurd ab (hnoz b kb b1 bc)
        · by_cases kb4 : K₄ b; · exact .inl (.inr (.inr (.inl kb4)))
          by_cases ob : D.O b; · exact .inl (.inr (.inr (.inr ⟨b, ab, .refl ⟨ob, eqK ▸ kb, kb4⟩⟩)))
          have cb : C b = 0 := (D'.not_O_iff_zero b).1 ob
          rcases D'.only_zero b cb with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd ab z_nr
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr rfl))))
          · exact absurd (eqz ▸ ab) (G.irrefl _)
      · rcases k4_ex a b ha4 ab with kb4 | rfl | rfl
        · exact .inl (.inr (.inr (.inl kb4)))
        · exact .inr (.inr (.inr (.inr (.inr eqw4.symm))))
        · exact .inl (.inr (.inl rfl))
      · by_cases kb : D.K b
        · exact absurd (kb.tail (G.symm ab) jz₁.last.1) jz₁.last.2.1
        · by_cases kb4 : K₄ b
          · exact absurd (kb4.tail (G.symm ab) jz₁.last.1) jz₁.last.2.2
          · by_cases ob : D.O b
            · exact .inl (.inr (.inr (.inr ⟨z₁, zz₁, jz₁.tail ab ⟨ob, kb, kb4⟩⟩)))
            · have cb : C b = 0 := (D'.not_O_iff_zero b).1 ob
              rcases D'.only_zero b cb with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd ⟨a, ⟨z₁, zz₁, jz₁⟩, ab⟩ ext_nr
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr (.inl rfl)))
              · exact .inr (.inr (.inr (.inr (.inl rfl))))
              · exact .inr (.inr (.inr (.inr (.inr rfl))))
              · exact .inl (.inr (.inl eqz))
    · have cov := D'.cover v
      by_cases hs : S_in v ∧ v ≠ D'.z
      · have ov : D.O v := hs.1.elim (fun h1 => (g'.sub v h1).last)
          (fun h => h.elim (fun e => absurd (e.trans eqz.symm) hs.2)
            (fun h => h.elim (fun h4 => h4.last) (fun he => (extZ_O v he).1)))
        simp only [O] at ov
        have nkr : ¬ (D'.K v ∧ ¬ R' v ∧ v ≠ c') := fun kr => hs.1.elim kr.2.1
          (fun h => h.elim (fun e => hs.2 (e.trans eqz.symm))
            (fun h => h.elim (fun h4 => disjK4 v (eqK ▸ kr.1) h4) (fun he => (extZ_O v he).2.1 (eqK ▸ kr.1))))
        simp only [addBoard, onSet, if_pos hs, if_neg nkr, if_pos ov] at cov ⊢; omega
      · by_cases hk : D'.K v ∧ ¬ R' v ∧ v ≠ c'
        · have ov := hk.1.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg hs, if_pos hk, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, if_neg hs, if_neg hk] at cov ⊢; omega
  by_cases hz_r1 : ∃ u, D.K u ∧ ¬ R₁ u ∧ u ≠ c₁ ∧ G.adj D.z u
  rotate_left; · exact close_miss_rest D jh₃ rfl rfl rfl rfl rfl g₁ max1 fun u ku nru uc zu => hz_r1 ⟨u, ku, nru, uc, zu⟩
  by_cases hz_r2 : ∃ u, D.swap12.K u ∧ ¬ R₂ u ∧ u ≠ c₂ ∧ G.adj D.z u
  rotate_left; · exact close_miss_rest D.swap12 j23 eqK12 rfl rfl rfl rfl g₂ max2 fun u ku nru uc zu => hz_r2 ⟨u, ku, nru, uc, zu⟩
  by_cases hz_r3 : ∃ u, (D.swap13 jh₃).K u ∧ ¬ R₃ u ∧ u ≠ c₃ ∧ G.adj D.z u
  rotate_left; · exact close_miss_rest (D.swap13 jh₃) j32 eqK13 rfl rfl rfl rfl g₃ max3 fun u ku nru uc zu => hz_r3 ⟨u, ku, nru, uc, zu⟩
  -- **Step 5: Normalize ALL 3 rotations via `norm_rot_7B3`!**
  obtain ⟨uz1, huz1_1, huz1_2, huz1_3, zuz1⟩ := hz_r1
  obtain ⟨uz2, huz2_1, huz2_2, huz2_3, zuz2⟩ := hz_r2
  obtain ⟨uz3, huz3_1, huz3_2, huz3_3, zuz3⟩ := hz_r3
  have extO_12 : ∀ x, (D.swap12.O x ∧ ¬ D.swap12.K x ∧ ¬ Join G D.swap12.O D.swap12.h₄ x) ↔ ExtO x := fun x => by
    rw [eqK12]; rfl
  have extO_13 : ∀ x, ((D.swap13 jh₃).O x ∧ ¬ (D.swap13 jh₃).K x ∧ ¬ Join G (D.swap13 jh₃).O (D.swap13 jh₃).h₄ x) ↔ ExtO x := fun x => by
    rw [eqK13]; rfl
  have ext_nr_12 : ¬ ∃ u, (∃ z₁, G.adj D.swap12.z z₁ ∧
      Join G (fun x => D.swap12.O x ∧ ¬ D.swap12.K x ∧ ¬ Join G D.swap12.O D.swap12.h₄ x) z₁ u) ∧ G.adj u r :=
    fun ⟨u, ⟨z₁, zz₁, j⟩, ur⟩ => ext_nr ⟨u, ⟨z₁, zz₁, j.mono fun x hx => (extO_12 x).1 hx⟩, ur⟩
  have ext_nr_13 : ¬ ∃ u, (∃ z₁, G.adj (D.swap13 jh₃).z z₁ ∧
      Join G (fun x => (D.swap13 jh₃).O x ∧ ¬ (D.swap13 jh₃).K x ∧ ¬ Join G (D.swap13 jh₃).O (D.swap13 jh₃).h₄ x) z₁ u) ∧ G.adj u r :=
    fun ⟨u, ⟨z₁, zz₁, j⟩, ur⟩ => ext_nr ⟨u, ⟨z₁, zz₁, j.mono fun x hx => (extO_13 x).1 hx⟩, ur⟩
  rcases D.norm_rot_7B3 jh₃ nh₄ k4_to_z z_nr ext_nr g₁ max1 ⟨huz1_1, huz1_2, huz1_3⟩ zuz1 with
    w | ⟨U₁, Far₁, Y₁, a₁, hc1, subU1, eqU1, h1U1, conn1, exU1, subF1, eqY1, ha1Y, ha1P, hfork1, U1_nw4, exF1, nw1, z_nw1, ext_nw1⟩
  · exact w
  rcases D.swap12.norm_rot_7B3 j23 (eqK12.symm ▸ nh₄) k4_to_z z_nr ext_nr_12 g₂ max2 ⟨huz2_1, huz2_2, huz2_3⟩ zuz2 with
    w | ⟨U₂, Far₂, Y₂, a₂, hc2, subU2, eqU2, h2U2, conn2, exU2, subF2, eqY2, ha2Y, ha2P, hfork2, U2_nw4, exF2, nw2, z_nw2, ext_nw2⟩
  · exact w
  rcases (D.swap13 jh₃).norm_rot_7B3 j32 (eqK13.symm ▸ nh₄) k4_to_z z_nr ext_nr_13 g₃ max3 ⟨huz3_1, huz3_2, huz3_3⟩ zuz3 with
    w | ⟨U₃, Far₃, Y₃, a₃, hc3, subU3, eqU3, h3U3, conn3, exU3, subF3, eqY3, ha3Y, ha3P, hfork3, U3_nw4, exF3, nw3, z_nw3, ext_nw3⟩
  · exact w
  -- Pairwise disjointness & `c_i ∉ U_j`!
  have ⟨disj12, nc1_U2, nc2_U1⟩ := D.disj_and_c_out jh₃ (fun v hv => g₁.sub v (subU1 v hv))
    (fun v hv => D.j12.trans (g₂.sub v (subU2 v hv))) h1U1 h2U2
    (fun h => g₂.no2 D.h₁ (subU2 D.h₁ h) D.f₁.hw) (fun h => g₁.no2 D.h₂ (subU1 D.h₂ h) D.f₂.hw)
    (fun h => g₁.no3 D.h₃ (subU1 D.h₃ h) D.f₃.hw) (fun h => g₂.no3 D.h₃ (subU2 D.h₃ h) D.f₃.hw)
    conn1 conn2 exU1 (fun u v hu uv kv nv => exU2 u v hu uv (D.j12.symm.trans kv) nv)
  have ⟨disj13, nc1_U3, nc3_U1⟩ := (D.swap23 jh₃).disj_and_c_out D.K_h₂ (fun v hv => g₁.sub v (subU1 v hv))
    (fun v hv => jh₃.trans (g₃.sub v (subU3 v hv))) h1U1 h3U3
    (fun h => g₃.no2 D.h₁ (subU3 D.h₁ h) D.f₁.hw) (fun h => g₁.no3 D.h₃ (subU1 D.h₃ h) D.f₃.hw)
    (fun h => g₁.no2 D.h₂ (subU1 D.h₂ h) D.f₂.hw) (fun h => g₃.no3 D.h₂ (subU3 D.h₂ h) D.f₂.hw)
    conn1 conn3 exU1 (fun u v hu uv kv nv => exU3 u v hu uv (jh₃.symm.trans kv) nv)
  have ⟨disj23, nc2_U3, nc3_U2⟩ := (D.rot231 jh₃).disj_and_c_out D.j12.symm
    (fun v hv => D.j12.symm.trans (D.j12.trans (g₂.sub v (subU2 v hv))))
    (fun v hv => D.j12.symm.trans (jh₃.trans (g₃.sub v (subU3 v hv)))) h2U2 h3U3
    (fun h => g₃.no3 D.h₂ (subU3 D.h₂ h) D.f₂.hw) (fun h => g₂.no3 D.h₃ (subU2 D.h₃ h) D.f₃.hw)
    (fun h => g₂.no2 D.h₁ (subU2 D.h₁ h) D.f₁.hw) (fun h => g₃.no2 D.h₁ (subU3 D.h₁ h) D.f₁.hw)
    conn2 conn3 (fun u v hu uv kv nv => exU2 u v hu uv kv nv)
    (fun u v hu uv kv nv => exU3 u v hu uv (jh₃.symm.trans (D.j12.trans kv)) nv)
  -- **Step 6: Clear `K_out_1 ~ r`, `K_out_1 ~ w₄`, `R₁ \ U₁ ~ w₄` so `K` completely misses `r` and `w₄`!**
  have hcov_fork1 : ∀ v, (onSet Y₁ ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c₁ 1) v +
      onSet (fun v => D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
    have cov := D.cover v
    by_cases vc : v = c₁
    · subst v
      have ny : ¬ Y₁ c₁ := fun h => g₁.nc (subU1 c₁ ((eqY1 c₁).1 h).1)
      have nk : ¬ (D.K c₁ ∧ ¬ R₁ c₁ ∧ c₁ ≠ c₁) := fun h => h.2.2 rfl
      have oc := g₁.cK.last; simp only [O] at oc
      simp only [addBoard, onSet, single, ite_true, if_neg ny, if_neg hc1, if_neg nk, if_pos oc] at cov ⊢; omega
    · by_cases vh : v = D.h₁
      · subst v
        have ny : ¬ Y₁ D.h₁ := fun h => ((eqY1 D.h₁).1 h).2.1 rfl
        have nk : ¬ (D.K D.h₁ ∧ ¬ R₁ D.h₁ ∧ D.h₁ ≠ c₁) := fun h => h.2.1 (subU1 D.h₁ h1U1)
        have oh := D.O_h₁; simp only [O] at oh
        simp only [addBoard, onSet, single, ite_true, if_neg vc, if_neg ny, if_neg nk, if_pos oh] at cov ⊢; omega
      · by_cases hy : Y₁ v
        · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 (subU1 v ((eqY1 v).1 hy).1)
          have ov := (g₁.sub v (subU1 v ((eqY1 v).1 hy).1)).last; simp only [O] at ov
          simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_pos hy, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
          · have ov := hk.1.last; simp only [O] at ov
            simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_pos hk, if_pos ov] at cov ⊢; omega
          · simp only [addBoard, onSet, single, if_neg vc, if_neg vh, if_neg hy, if_neg hk] at cov ⊢; omega
  have hkout_nw1 : ∀ u, D.K u → ¬ R₁ u → ¬ G.adj u D.w₁ := fun u ku nru uw1 =>
    nw1 u ku (fun hf => nru (subU1 u (subF1 u hf).1)) (fun e => nru (e ▸ subU1 D.h₁ h1U1)) uw1
  by_cases hkout_r : ∃ u, (D.K u ∧ ¬ R₁ u) ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := hkout_r
    exact D.close_c2_target_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 hbig1
      (A_in := onSet Y₁ ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c₁ 1) (T_ext := fun _ => 0) (t := r) (.inl rfl)
      (hfork1.less fun v => by simp [addBoard])
      ((Can.refl (G := G) (single r 1)).more fun v => by simp [addBoard])
      (fun _ => (Can.refl (G := G) (single r 2)).more fun v => by simp [addBoard])
      hcov_fork1
      (fun subK h2K h3K sP2 sP3 closed c2 c3 _ w1 hsum =>
        D.deliver_of_can w1 (D.rest_sub_wins_no_w1 jh₃ g₁.cK g₁.exitK subK h2K h3K sP2 sP3 closed c2 c3
          (fun ⟨x, hx, xw1⟩ => hkout_nw1 x (subK x hx).1 (subK x hx).2.1 xw1))
          fun v => by have hcf := hcov_fork1 v; have hs := hsum v; simp only [addBoard] at hcf hs ⊢; omega)
      hu ur
  by_cases hkout_w4 : ∃ u, (D.K u ∧ ¬ R₁ u) ∧ G.adj u D.w₄
  · obtain ⟨u, hu, uw4⟩ := hkout_w4
    let A_in4 : Board V := onSet Y₁ ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c₁ 1 ⊞ single D.x₄ 2 ⊞ single D.h₄ 1
    let T_ext4 : Board V := single D.x₄ 2 ⊞ single D.h₄ 1
    have hcov4 : ∀ v, A_in4 v + onSet (fun v => D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
      have cov := D.cover v
      by_cases vh : v = D.h₄
      · subst v
        have ny : ¬ Y₁ D.h₄ := fun h => nh₄ (g₁.sub D.h₄ (subU1 D.h₄ ((eqY1 D.h₄).1 h).1))
        have vc : D.h₄ ≠ c₁ := fun e => nh₄ (e ▸ g₁.cK)
        have nk : ¬ (D.K D.h₄ ∧ ¬ R₁ D.h₄ ∧ D.h₄ ≠ c₁) := fun h => nh₄ h.1
        have oh := D.O_h₄; simp only [O] at oh
        simp only [A_in4, addBoard, onSet, single, ite_true, if_neg ny, if_neg D.dh₁₄.symm, if_neg vc, if_neg nk, if_pos oh] at cov ⊢; omega
      · by_cases vc : v = c₁
        · subst v
          have ny : ¬ Y₁ c₁ := fun h => g₁.nc (subU1 c₁ ((eqY1 c₁).1 h).1)
          have nk : ¬ (D.K c₁ ∧ ¬ R₁ c₁ ∧ c₁ ≠ c₁) := fun h => h.2.2 rfl
          have oc := g₁.cK.last; simp only [O] at oc
          simp only [A_in4, addBoard, onSet, single, ite_true, if_neg ny, if_neg hc1, if_neg vh, if_neg nk, if_pos oc] at cov ⊢; omega
        · by_cases vh1 : v = D.h₁
          · subst v
            have ny : ¬ Y₁ D.h₁ := fun h => ((eqY1 D.h₁).1 h).2.1 rfl
            have nk : ¬ (D.K D.h₁ ∧ ¬ R₁ D.h₁ ∧ D.h₁ ≠ c₁) := fun h => h.2.1 (subU1 D.h₁ h1U1)
            have oh := D.O_h₁; simp only [O] at oh
            simp only [A_in4, addBoard, onSet, single, ite_true, if_neg ny, if_neg vc, if_neg vh, if_neg nk, if_pos oh] at cov ⊢; omega
          · by_cases hy : Y₁ v
            · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 (subU1 v ((eqY1 v).1 hy).1)
              have ov := (g₁.sub v (subU1 v ((eqY1 v).1 hy).1)).last; simp only [O] at ov
              simp only [A_in4, addBoard, onSet, single, if_pos hy, if_neg vc, if_neg vh1, if_neg vh, if_neg nk, if_pos ov] at cov ⊢; omega
            · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
              · have ov := hk.1.last; simp only [O] at ov
                simp only [A_in4, addBoard, onSet, single, if_neg hy, if_neg vc, if_neg vh1, if_neg vh, if_pos hk, if_pos ov] at cov ⊢; omega
              · simp only [A_in4, addBoard, onSet, single, if_neg hy, if_neg vc, if_neg vh1, if_neg vh, if_neg hk] at cov ⊢; omega
    have hfc1 : Can G (onSet Y₁ ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c₁ 1) (single c₁ 2) :=
      hfork1.less fun v => by simp [addBoard]
    exact D.close_c2_target_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 hbig1
      (A_in := A_in4) (T_ext := T_ext4) (t := D.w₄) (.inr (.inr (.inl rfl)))
      ((hfc1.left T_ext4).more (fun v => by simp only [A_in4, T_ext4, addBoard]; omega) |>.less
        (fun v => by simp only [T_ext4, addBoard]; omega))
      (LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄))
      (fun h => absurd h D.w_ne_r.2.2.2) hcov4
      (fun subK h2K h3K sP2 sP3 closed c2 c3 _ w1 hsum =>
        D.deliver_of_can w1 (D.rest_sub_wins_no_w1 jh₃ g₁.cK g₁.exitK subK h2K h3K sP2 sP3 closed c2 c3
          (fun ⟨x, hx, xw1⟩ => hkout_nw1 x (subK x hx).1 (subK x hx).2.1 xw1))
          fun v => by have h4 := hcov4 v; have hs := hsum v; simp only [addBoard] at h4 hs ⊢; omega)
      hu uw4
  by_cases hRU_w4 : ∃ u, R₁ u ∧ ¬ U₁ u ∧ G.adj u D.w₄
  · obtain ⟨u, huR, huU, uw4⟩ := hRU_w4
    let Cu : V → Prop := Join G R₁ u
    have disj_CuU : ∀ v, Cu v → ¬ U₁ v := fun v a b => huU ((eqU1 u).2 (((eqU1 v).1 b).trans a.symm))
    have h2_nR : ¬ R₁ D.h₂ := fun h => g₁.no2 D.h₂ h D.f₂.hw
    obtain ⟨uc, vc, _, juc, kvc, nvc, ucvc⟩ := Join.cross (U := Cu) (D.K_conn u D.h₂ (g₁.sub u huR) D.K_h₂)
      (.refl huR) (fun j => h2_nR j.last)
    have nvcR : ¬ R₁ vc := fun rv => nvc (juc.tail ucvc rv)
    have vc_eq : vc = c₁ := g₁.exitK uc vc juc.last ucvc kvc nvcR
    have nw4Cu : ¬ Cu D.w₄ := fun h => by have := (g₁.sub D.w₄ h.last).last; have := D.door₄.2; unfold O at this; omega
    have hfc1 : Can G (onSet Y₁ ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c₁ 1) (single c₁ 2) :=
      hfork1.less fun v => by simp [addBoard]
    have c_to_w4 : Can G ((onSet Y₁ ⊞ single D.h₁ 1 ⊞ D.P₁ ⊞ single c₁ 1) ⊞ onSet Cu) (single D.w₄ 1) :=
      ((hfc1.left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
        ((((Can.move (vc_eq ▸ G.symm ucvc)).left (onSet Cu)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp juc.symm juc) uw4 nw4Cu).more fun v => by simp only [addBoard, Cu]; omega))
    have w1 := LeafFiveProof.can_join_door D.door₄.1 c_to_w4 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
    have w2 := D.rest_wins_one_K23_no_w1 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 (fun x kx nrx _ => hkout_nw1 x kx nrx)
    refine D.deliver_of_can w1 w2 fun v => ?_
    have cov := D.cover v
    by_cases vh : v = D.h₄
    · subst v
      have ny : ¬ Y₁ D.h₄ := fun h => nh₄ (g₁.sub D.h₄ (subU1 D.h₄ ((eqY1 D.h₄).1 h).1))
      have vc : D.h₄ ≠ c₁ := fun e => nh₄ (e ▸ g₁.cK)
      have nc : ¬ Cu D.h₄ := fun h => nh₄ (g₁.sub D.h₄ h.last)
      have nk : ¬ (D.K D.h₄ ∧ ¬ R₁ D.h₄ ∧ D.h₄ ≠ c₁) := fun h => nh₄ h.1
      have oh := D.O_h₄; simp only [O] at oh
      simp only [addBoard, onSet, single, ite_true, if_neg ny, if_neg D.dh₁₄.symm, if_neg vc, if_neg nc, if_neg nk, if_pos oh] at cov ⊢; omega
    · by_cases hc : Cu v
      · have ny : ¬ Y₁ v := fun y => disj_CuU v hc ((eqY1 v).1 y).1
        have vh1 : v ≠ D.h₁ := fun e => disj_CuU v hc (e ▸ h1U1)
        have vc' : v ≠ c₁ := fun e => g₁.nc (e ▸ hc.last)
        have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun k => k.2.1 hc.last
        have ov := (g₁.sub v hc.last).last; simp only [O] at ov
        simp only [addBoard, onSet, single, if_neg vh, if_pos hc, if_neg ny, if_neg vh1, if_neg vc', if_neg nk, if_pos ov] at cov ⊢; omega
      · have hcf := hcov_fork1 v
        by_cases vc : v = c₁
        · subst v
          have ny : ¬ Y₁ c₁ := fun h => g₁.nc (subU1 c₁ ((eqY1 c₁).1 h).1)
          have nk : ¬ (D.K c₁ ∧ ¬ R₁ c₁ ∧ c₁ ≠ c₁) := fun h => h.2.2 rfl
          have oc := g₁.cK.last; simp only [O] at oc
          simp only [addBoard, onSet, single, ite_true, if_neg vh, if_neg hc, if_neg ny, if_neg hc1, if_neg nk, if_pos oc] at cov ⊢; omega
        · by_cases vh1 : v = D.h₁
          · subst v
            have ny : ¬ Y₁ D.h₁ := fun h => ((eqY1 D.h₁).1 h).2.1 rfl
            have nk : ¬ (D.K D.h₁ ∧ ¬ R₁ D.h₁ ∧ D.h₁ ≠ c₁) := fun h => h.2.1 (subU1 D.h₁ h1U1)
            have oh := D.O_h₁; simp only [O] at oh
            simp only [addBoard, onSet, single, ite_true, if_neg vh, if_neg hc, if_neg ny, if_neg vc, if_neg nk, if_pos oh] at cov ⊢; omega
          · by_cases hy : Y₁ v
            · have nk : ¬ (D.K v ∧ ¬ R₁ v ∧ v ≠ c₁) := fun h => h.2.1 (subU1 v ((eqY1 v).1 hy).1)
              have ov := (g₁.sub v (subU1 v ((eqY1 v).1 hy).1)).last; simp only [O] at ov
              simp only [addBoard, onSet, single, if_neg vh, if_neg hc, if_pos hy, if_neg vc, if_neg vh1, if_neg nk, if_pos ov] at cov ⊢; omega
            · by_cases hk : D.K v ∧ ¬ R₁ v ∧ v ≠ c₁
              · have ov := hk.1.last; simp only [O] at ov
                simp only [addBoard, onSet, single, if_neg vh, if_neg hc, if_neg hy, if_neg vc, if_neg vh1, if_pos hk, if_pos ov] at cov ⊢; omega
              · simp only [addBoard, onSet, single, if_neg vh, if_neg hc, if_neg hy, if_neg vc, if_neg vh1, if_neg hk] at cov ⊢; omega
  have K_nr : ∀ u, D.K u → ¬ G.adj u r := fun u ku ur =>
    if ru : R₁ u then g₁.noR u ru ur else hkout_r ⟨u, ⟨ku, ru⟩, ur⟩
  have K_nw4 : ∀ u, D.K u → ¬ G.adj u D.w₄ := fun u ku uw4 =>
    if ru : R₁ u then
      if uu : U₁ u then U1_nw4 u uu uw4 else hRU_w4 ⟨u, ru, uu, uw4⟩
    else hkout_w4 ⟨u, ⟨ku, ru⟩, uw4⟩
  -- **Step 7: Global guarded region `W := K ∪ {z} ∪ K₄ ∪ ExtZ`!**
  let W : V → Prop := fun v => D.K v ∨ v = D.z ∨ K₄ v ∨ ExtZ v
  have W_ex : ∀ u v, W u → G.adj u v → W v ∨ D.AllD4 v := fun u v hu uv => by
    rcases hu with ku | rfl | k4u | ⟨z₁, zz₁, jz₁⟩
    · by_cases kv : D.K v; · exact .inl (.inl kv)
      have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (ku.tail uv ov)
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd uv (K_nr u ku)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact absurd uv (K_nw4 u ku)
      · exact .inl (.inr (.inl rfl))
    · by_cases kv : D.K v; · exact .inl (.inl kv)
      by_cases k4v : K₄ v; · exact .inl (.inr (.inr (.inl k4v)))
      by_cases ov : D.O v; · exact .inl (.inr (.inr (.inr ⟨v, uv, .refl ⟨ov, kv, k4v⟩⟩)))
      have cv : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd uv z_nr
      · exact absurd uv z_nw1
      · exact absurd uv z_nw2
      · exact absurd uv z_nw3
      · exact .inr (.inr (.inr (.inr rfl)))
      · exact absurd uv (G.irrefl _)
    · rcases k4_ex u v k4u uv with k4v | rfl | rfl
      · exact .inl (.inr (.inr (.inl k4v)))
      · exact .inr (.inr (.inr (.inr rfl)))
      · exact .inl (.inr (.inl rfl))
    · by_cases kv : D.K v; · exact absurd (kv.tail (G.symm uv) jz₁.last.1) jz₁.last.2.1
      by_cases k4v : K₄ v; · exact absurd (k4v.tail (G.symm uv) jz₁.last.1) jz₁.last.2.2
      by_cases ov : D.O v; · exact .inl (.inr (.inr (.inr ⟨z₁, zz₁, jz₁.tail uv ⟨ov, kv, k4v⟩⟩)))
      have cv : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u, ⟨z₁, zz₁, jz₁⟩, uv⟩ ext_nr
      · exact absurd uv (ext_nw1 u ⟨z₁, zz₁, jz₁⟩)
      · exact absurd uv (ext_nw2 u ⟨z₁, zz₁, jz₁.mono fun x hx => (extO_12 x).2 hx⟩)
      · exact absurd uv (ext_nw3 u ⟨z₁, zz₁, jz₁.mono fun x hx => (extO_13 x).2 hx⟩)
      · exact .inr (.inr (.inr (.inr rfl)))
      · exact .inl (.inr (.inl rfl))
  have nrW : ¬ W r := fun h => h.elim (fun k => by have := k.last; simp [O, D.root] at this)
    (fun h => h.elim D.zr.symm (fun h => h.elim nrK4 (fun ⟨_, _, j⟩ => by have := j.last.1; simp [O, D.root] at this)))
  have nW_allD4 : ∀ d, D.AllD4 d → ¬ W d := fun d hd h => h.elim
    (fun k => by have := k.last; have := D.allD4_zero hd; unfold O at this; omega)
    (fun h => h.elim (fun e => by subst d; rcases hd with h | h | h | h; exact D.dz₁ h; exact D.dz₂ h; exact D.dz₃ h; exact D.dz₄ h)
      (fun h => h.elim (fun k4 => by have := k4.last; have := D.allD4_zero hd; unfold O at this; omega)
        (fun ⟨_, _, j⟩ => by have := j.last.1; have := D.allD4_zero hd; unfold O at this; omega)))
  -- Reusable 4-coding `L3` refutation for Outcome A (`menger_cap` cut `Q_i ⊆ U_i`, works for `i = 1` AND `i = 2`!):
  have run_cut_L3 : ∀ (hi hj hk wi wj wk : V) (Ui Fi Fj Fk Yi : V → Prop) (ai qi : V)
      (hU_sub : ∀ v, Ui v → D.K v) (hY_sub : ∀ v, Yi v → Ui v ∧ v ≠ hi ∧ ¬ Fi v)
      (hFi_sub : ∀ v, Fi v → Ui v) (hFj_sub : ∀ v, Fj v → D.K v) (hFk_sub : ∀ v, Fk v → D.K v)
      (hai : Yi ai) (hi_K : D.K hi) (qi_K : D.K qi) (nFj_q : ¬ Fj qi) (nFk_q : ¬ Fk qi)
      (nFj_hi : ¬ Fj hi) (nFk_hi : ¬ Fk hi) (q_ne_hj : qi ≠ hj) (q_ne_hk : qi ≠ hk)
      (hi_ne_hj : hi ≠ hj) (hi_ne_hk : hi ≠ hk)
      (hi_hub : C hi = 1) (hj_hub : C hj = 1) (hk_hub : C hk = 1)
      (cwi : C wi = 0) (cwj : C wj = 0) (cwk : C wk = 0)
      (d_ij : wi ≠ wj) (d_ik : wi ≠ wk) (d_i4 : wi ≠ D.w₄) (d_jk : wj ≠ wk) (d_j4 : wj ≠ D.w₄) (d_k4 : wk ≠ D.w₄)
      (w_perm : ∀ v, D.AllD4 v ↔ v = wi ∨ v = wj ∨ v = wk ∨ v = D.w₄)
      (exFi : ∀ u v, Fi u → G.adj u v → Fi v ∨ v = hi ∨ v = wi)
      (exFj : ∀ u v, Fj u → G.adj u v → Fj v ∨ v = hj ∨ v = wj)
      (exFk : ∀ u v, Fk u → G.adj u v → Fk v ∨ v = hk ∨ v = wk)
      (nwi_W : ∀ u, W u → ¬ Fi u → u ≠ hi → ¬ G.adj u wi)
      (nwj_W : ∀ u, W u → ¬ Fj u → u ≠ hj → ¬ G.adj u wj)
      (nwk_W : ∀ u, W u → ¬ Fk u → u ≠ hk → ¬ G.adj u wk)
      (X_set : V → Prop) (hX_a : X_set ai) (hX_sub : ∀ v, X_set v → Yi v)
      (hX_ex : ∀ u v, X_set u → G.adj u v → X_set v ∨ v = qi ∨ v = hi), False := by
    intro hi hj hk wi wj wk Ui Fi Fj Fk Yi ai qi hU_sub hY_sub hFi_sub hFj_sub hFk_sub hai hi_K qi_K
      nFj_q nFk_q nFj_hi nFk_hi q_ne_hj q_ne_hk hi_ne_hj hi_ne_hk hi_hub hj_hub hk_hub cwi cwj cwk
      d_ij d_ik d_i4 d_jk d_j4 d_k4 w_perm exFi exFj exFk nwi_W nwj_W nwk_W X_set hX_a hX_sub hX_ex
    let Z : V → Prop := fun v => v = wi ∨ v = wj ∨ v = wk ∨ v = D.w₄ ∨ v = hi
    have wr_all : ∀ d, D.AllD4 d → d ≠ r := fun d hd e => D.allD4_nr (e ▸ hd)
    have zr : ¬ Z r := fun h => h.elim (fun e => wr_all wi ((w_perm wi).2 (.inl rfl)) e.symm)
      (fun h => h.elim (fun e => wr_all wj ((w_perm wj).2 (.inr (.inl rfl))) e.symm)
        (fun h => h.elim (fun e => wr_all wk ((w_perm wk).2 (.inr (.inr (.inl rfl)))) e.symm)
          (fun h => h.elim D.w_ne_r.2.2.2.symm (fun e => by rw [← e, D.root] at hi_hub; omega))))
    have fewZ : sites G Z ≤ 5 := by
      have s1 := sites_or (G := G) (fun v => v = wi) (fun v => v = wj ∨ v = wk ∨ v = D.w₄ ∨ v = hi)
      have s2 := sites_or (G := G) (fun v => v = wj) (fun v => v = wk ∨ v = D.w₄ ∨ v = hi)
      have s3 := sites_or (G := G) (fun v => v = wk) (fun v => v = D.w₄ ∨ v = hi)
      have s4 := sites_or (G := G) (fun v => v = D.w₄) (fun v => v = hi)
      have := sites_eq_one_7b (G := G) wi; have := sites_eq_one_7b (G := G) wj
      have := sites_eq_one_7b (G := G) wk; have := sites_eq_one_7b (G := G) D.w₄; have := sites_eq_one_7b (G := G) hi
      dsimp only [Z]; omega
    have aiW : W ai := .inl (hU_sub ai (hY_sub ai hai).1)
    have hX_K : ∀ v, X_set v → D.K v := fun v hv => hU_sub v (hY_sub v (hX_sub v hv)).1
    let code1 : GuardCode G r Z W ai := GuardCode.typeA
      (fun v => W v ∧ ¬ Fi v ∧ v ≠ hi) (fun v => v = hi ∨ v = wj ∨ v = wk ∨ v = D.w₄) Fi (fun v => v = wi)
      ⟨aiW, (hY_sub ai hai).2.2, (hY_sub ai hai).2.1⟩
      (fun _ h => h.elim (fun e => .inr (.inr (.inr (.inr e)))) (fun h => h.elim (fun e => .inr (.inl e))
        (fun h => h.elim (fun e => .inr (.inr (.inl e))) (fun e => .inr (.inr (.inr (.inl e)))))))
      (fun _ e => .inl e)
      (fun u hu => by
        by_cases vh : u = hi; · exact .inr (.inl (.inl vh))
        by_cases hf : Fi u; · exact .inr (.inr hf)
        exact .inl ⟨hu, hf, vh⟩)
      (fun u v _ ⟨wu, nfu, uhi⟩ uv => by
        rcases W_ex u v wu uv with wv | hd
        · by_cases vh : v = hi; · exact .inr (.inl vh)
          by_cases hf : Fi v
          · rcases exFi v u hf (G.symm uv) with fu | e | e
            · exact absurd fu nfu
            · exact absurd e uhi
            · exact absurd wu (e ▸ nW_allD4 wi ((w_perm wi).2 (.inl rfl)))
          · exact .inl ⟨wv, hf, vh⟩
        · rcases (w_perm v).1 hd with e | e | e | e
          · subst v; exact absurd uv (nwi_W u wu nfu uhi)
          · exact .inr (.inr (.inl e))
          · exact .inr (.inr (.inr (.inl e)))
          · exact .inr (.inr (.inr (.inr e))))
      (fun u v wu _ uv => by
        rcases W_ex u v wu uv with wv | hd
        · by_cases vh : v = hi; · exact .inr (.inl (.inl vh))
          by_cases hf : Fi v; · exact .inr (.inr (.inl hf))
          exact .inl ⟨wv, hf, vh⟩
        · rcases (w_perm v).1 hd with e | e | e | e
          · exact .inr (.inr (.inr e))
          · exact .inr (.inl (.inr (.inl e)))
          · exact .inr (.inl (.inr (.inr (.inl e))))
          · exact .inr (.inl (.inr (.inr (.inr e)))))
    let mk_B_door : ∀ (wt wo ht : V) (Ft : V → Prop) (wt_Z : Z wt) (wo_Z : Z wo) (wt_D4 : D.AllD4 wt)
        (nFt_q : ¬ Ft qi) (nFt_hi : ¬ Ft hi) (q_ne_ht : qi ≠ ht) (hi_ne_ht : hi ≠ ht)
        (exFt : ∀ u v, Ft u → G.adj u v → Ft v ∨ v = ht ∨ v = wt)
        (nwt_W : ∀ u, W u → ¬ Ft u → u ≠ ht → ¬ G.adj u wt)
        (w_sp : ∀ v, D.AllD4 v → v = wi ∨ v = wt ∨ v = wo ∨ v = D.w₄), GuardCode G r Z W ai := by
      intro wt wo ht Ft wt_Z wo_Z wt_D4 nFt_q nFt_hi q_ne_ht hi_ne_ht exFt nwt_W w_sp
      exact GuardCode.typeB X_set qi (fun v => v = hi)
        (fun v => W v ∧ ¬ X_set v ∧ v ≠ qi ∧ v ≠ hi ∧ ¬ Ft v ∧ v ≠ ht)
        ht (fun v => v = wi ∨ v = wo ∨ v = D.w₄) Ft (fun v => v = wt) hX_a
        (fun _ e => .inr (.inr (.inr (.inr e))))
        (fun _ h => h.elim .inl (fun h => h.elim (fun e => e ▸ wo_Z) (fun e => .inr (.inr (.inr (.inl e))))))
        (fun _ e => e ▸ wt_Z)
        (fun u hu => by
          by_cases x : X_set u; · exact .inl x
          by_cases qc : u = qi; · exact .inr (.inl qc)
          by_cases h1 : u = hi; · exact .inr (.inr (.inl h1))
          by_cases h2 : u = ht; · exact .inr (.inr (.inr (.inr (.inl h2))))
          by_cases ft : Ft u; · exact .inr (.inr (.inr (.inr (.inr (.inr ft)))))
          exact .inr (.inr (.inr (.inl ⟨hu, x, qc, h1, ft, h2⟩))))
        (fun u v _ xu uv => hX_ex u v xu uv)
        (fun u v wu h23 uv => by
          have hu_nF : ¬ Ft u := h23.elim (fun e => e ▸ nFt_q) (fun h => h.elim (fun e => e ▸ nFt_hi) (fun m => m.2.2.2.2.1))
          have hu_nh : u ≠ ht := h23.elim (fun e => e ▸ q_ne_ht) (fun h => h.elim (fun e => e ▸ hi_ne_ht) (fun m => m.2.2.2.2.2))
          rcases W_ex u v wu uv with wv | hd
          · by_cases x : X_set v; · exact .inl x
            by_cases qc : v = qi; · exact .inr (.inl qc)
            by_cases h1 : v = hi; · exact .inr (.inr (.inl h1))
            by_cases h2 : v = ht; · exact .inr (.inr (.inr (.inr (.inl h2))))
            by_cases ft : Ft v
            · rcases exFt v u ft (G.symm uv) with fu | e | e
              · exact absurd fu hu_nF
              · exact absurd e hu_nh
              · exact absurd wu (e ▸ nW_allD4 wt wt_D4)
            · exact .inr (.inr (.inr (.inl ⟨wv, x, qc, h1, ft, h2⟩)))
          · rcases w_sp v hd with e | e | e | e
            · exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
            · subst v; exact absurd uv (nwt_W u wu hu_nF hu_nh)
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr e)))))))
        (fun u v wu _ uv => by
          rcases W_ex u v wu uv with wv | hd
          · by_cases x : X_set v; · exact .inl x
            by_cases qc : v = qi; · exact .inr (.inl qc)
            by_cases h1 : v = hi; · exact .inr (.inr (.inl h1))
            by_cases h2 : v = ht; · exact .inr (.inr (.inr (.inr (.inl h2))))
            by_cases ft : Ft v; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ft))))))
            exact .inr (.inr (.inr (.inl ⟨wv, x, qc, h1, ft, h2⟩)))
          · rcases w_sp v hd with e | e | e | e
            · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl e))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr e))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl e)))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr e))))))))
    let code2 : GuardCode G r Z W ai := mk_B_door wj wk hj Fj
      (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) ((w_perm wj).2 (.inr (.inl rfl)))
      nFj_q nFj_hi q_ne_hj hi_ne_hj exFj nwj_W (fun v hd => (w_perm v).1 hd)
    let code3 : GuardCode G r Z W ai := mk_B_door wk wj hk Fk
      (.inr (.inr (.inl rfl))) (.inr (.inl rfl)) ((w_perm wk).2 (.inr (.inr (.inl rfl))))
      nFk_q nFk_hi q_ne_hk hi_ne_hk exFk nwk_W
      (fun v hd => by rcases (w_perm v).1 hd with h | h | h | h <;> simp [h])
    let code4 : GuardCode G r Z W ai := GuardCode.typeB X_set qi (fun v => v = hi)
      (fun v => D.K v ∧ ¬ X_set v ∧ v ≠ qi ∧ v ≠ hi) D.z (fun v => v = wi ∨ v = wj ∨ v = wk)
      (fun v => K₄ v ∨ ExtZ v) (fun v => v = D.w₄) hX_a
      (fun _ e => .inr (.inr (.inr (.inr e))))
      (fun _ h => h.elim .inl (fun h => h.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr (.inl e)))))
      (fun _ e => .inr (.inr (.inr (.inl e))))
      (fun u hu => by
        by_cases x : X_set u; · exact .inl x
        by_cases qc : u = qi; · exact .inr (.inl qc)
        by_cases h1 : u = hi; · exact .inr (.inr (.inl h1))
        rcases hu with ku | rfl | k4u | heu
        · exact .inr (.inr (.inr (.inl ⟨ku, x, qc, h1⟩)))
        · exact .inr (.inr (.inr (.inr (.inl rfl))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl k4u))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr heu)))))))
      (fun u v _ xu uv => hX_ex u v xu uv)
      (fun u v _ h23 uv => by
        have ku : D.K u := h23.elim (fun e => e ▸ qi_K) (fun h => h.elim (fun e => e ▸ hi_K) (fun m => m.1))
        by_cases kv : D.K v
        · by_cases x : X_set v; · exact .inl x
          by_cases qc : v = qi; · exact .inr (.inl qc)
          by_cases h1 : v = hi; · exact .inr (.inr (.inl h1))
          exact .inr (.inr (.inr (.inl ⟨kv, x, qc, h1⟩)))
        · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (ku.tail uv ov)
          rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd uv (K_nr u ku)
          · rcases (w_perm D.w₁).1 (.inl rfl) with e | e | e | e
            · exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr e))))))
            · exact absurd e D.dw₁₄
          · rcases (w_perm D.w₂).1 (.inr (.inl rfl)) with e | e | e | e
            · exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr e))))))
            · exact absurd e D.dw₂₄
          · rcases (w_perm D.w₃).1 (.inr (.inr (.inl rfl))) with e | e | e | e
            · exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr e))))))
            · exact absurd e D.dw₃₄
          · exact absurd uv (K_nw4 u ku)
          · exact .inr (.inr (.inr (.inr (.inl rfl)))))
      (fun u v wu _ uv => by
        rcases W_ex u v wu uv with wv | hd
        · by_cases x : X_set v; · exact .inl x
          by_cases qc : v = qi; · exact .inr (.inl qc)
          by_cases h1 : v = hi; · exact .inr (.inr (.inl h1))
          rcases wv with kv | rfl | k4v | hev
          · exact .inr (.inr (.inr (.inl ⟨kv, x, qc, h1⟩)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl k4v)))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr hev)))))))
        · rcases (w_perm v).1 hd with rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl rfl)))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr rfl)))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
    refine GuardCode.run (ι := Fin 4) D.up zr fewZ aiW nrW (fun i => match i with
      | 0 => code1 | 1 => code2 | 2 => code3 | 3 => code4) ?_
    intro u v wu uv nwv
    have hd : D.AllD4 v := (W_ex u v wu uv).resolve_left nwv
    refine ⟨wr_all v hd, ?_⟩
    rcases (w_perm v).1 hd with e | e | e | e
    · subst v; refine ⟨0, ?_⟩
      change code1.N < wo (code1.k wi) 2
      exact GuardCode.typeA_blocks rfl (fun h => nwv h.1)
        (fun h => h.elim (fun e => by rw [← e, cwi] at hi_hub; omega)
          (fun h => h.elim d_ij (fun h => h.elim d_ik d_i4)))
        (fun h => nwv (.inl (hU_sub wi (hFi_sub wi h))))
    · subst v; refine ⟨1, ?_⟩
      change code2.N < wo (code2.k wj) 2
      exact GuardCode.typeB_blocks rfl (fun h => nwv (.inl (hX_K wj h)))
        (fun e => nwv (.inl (e ▸ qi_K))) (fun e => by rw [← e, cwj] at hi_hub; omega)
        (fun h => nwv h.1)
        (fun e => by rw [← e, cwj] at hj_hub; omega)
        (fun h => h.elim d_ij.symm (fun h => h.elim d_jk d_j4))
        (fun h => nwv (.inl (hFj_sub wj h)))
    · subst v; refine ⟨2, ?_⟩
      change code3.N < wo (code3.k wk) 2
      exact GuardCode.typeB_blocks rfl (fun h => nwv (.inl (hX_K wk h)))
        (fun e => nwv (.inl (e ▸ qi_K))) (fun e => by rw [← e, cwk] at hi_hub; omega)
        (fun h => nwv h.1)
        (fun e => by rw [← e, cwk] at hk_hub; omega)
        (fun h => h.elim d_ik.symm (fun h => h.elim d_jk.symm d_k4))
        (fun h => nwv (.inl (hFk_sub wk h)))
    · subst v; refine ⟨3, ?_⟩
      change code4.N < wo (code4.k D.w₄) 2
      exact GuardCode.typeB_blocks rfl (fun h => nwv (.inl (hX_K D.w₄ h)))
        (fun e => nwv (.inl (e ▸ qi_K))) (fun e => by rw [← e, D.door₄.2] at hi_hub; omega)
        (fun h => nwv (.inl h.1))
        D.dz₄.symm
        (fun h => h.elim d_i4.symm (fun h => h.elim d_j4.symm d_k4.symm))
        (fun h => nwv (h.elim (fun h4 => .inr (.inr (.inl h4))) (fun he => .inr (.inr (.inr he)))))
  have nw1_W : ∀ u, W u → ¬ Far₁ u → u ≠ D.h₁ → ¬ G.adj u D.w₁ := fun u wu nF uh uw1 =>
    wu.elim (fun ku => nw1 u ku nF uh uw1) (fun h => h.elim (fun e => z_nw1 (e ▸ uw1))
      (fun h => h.elim (fun k4 => k4_w1 ⟨u, k4, uw1⟩) (fun he => ext_nw1 u he uw1)))
  have nw2_W : ∀ u, W u → ¬ Far₂ u → u ≠ D.h₂ → ¬ G.adj u D.w₂ := fun u wu nF uh uw2 =>
    wu.elim (fun ku => nw2 u (D.j12.symm.trans ku) nF uh uw2) (fun h => h.elim (fun e => z_nw2 (e ▸ uw2))
      (fun h => h.elim (fun k4 => k4_w2 ⟨u, k4, uw2⟩)
        (fun ⟨z₁, zz₁, j⟩ => ext_nw2 u ⟨z₁, zz₁, j.mono fun x hx => (extO_12 x).2 hx⟩ uw2)))
  have nw3_W : ∀ u, W u → ¬ Far₃ u → u ≠ D.h₃ → ¬ G.adj u D.w₃ := fun u wu nF uh uw3 =>
    wu.elim (fun ku => nw3 u (jh₃.symm.trans ku) nF uh uw3) (fun h => h.elim (fun e => z_nw3 (e ▸ uw3))
      (fun h => h.elim (fun k4 => k4_w3 ⟨u, k4, uw3⟩)
        (fun ⟨z₁, zz₁, j⟩ => ext_nw3 u ⟨z₁, zz₁, j.mono fun x hx => (extO_13 x).2 hx⟩ uw3)))
  -- **Step 8: `menger_cap` helper on `U_i` (`sup = P_i / 2`, `Pass = U_i`, `Sink = {c_i (1), z (2)}`, `k = 2`)!**
  have split_Ui : ∀ (Pi : Board V) (hi wi ci ai : V) (Ui Fi Yi : V → Prop)
      (fi : FullAt G r C Pi hi wi) (hU_sub : ∀ v, Ui v → D.K v) (hci_K : D.K ci) (nci : ¬ Ui ci)
      (hU_exK : ∀ u v, Ui u → G.adj u v → D.K v → ¬ Ui v → v = ci)
      (hU_conn : ∀ v, Ui v → Join G Ui hi v) (hP_U : ∀ v, 1 ≤ Pi v → Ui v)
      (hY_iff : ∀ v, Yi v ↔ Ui v ∧ v ≠ hi ∧ ¬ Fi v) (hai : Yi ai) (haP : 1 ≤ Pi ai)
      (exFi : ∀ u v, Fi u → G.adj u v → Fi v ∨ v = hi ∨ v = wi)
      (hY_nD4 : ∀ u, Yi u → ∀ d, D.AllD4 d → ¬ G.adj u d),
      Can G (onSet Ui ⊞ Pi) (single D.z 2) ∨
      Can G (onSet Ui ⊞ Pi) (single ci 1 ⊞ single D.z 1) ∨
      ∃ (X_set : V → Prop) (qi : V),
        X_set ai ∧ (∀ v, X_set v → Yi v) ∧ (Ui qi ∨ qi = ci) ∧
        (∀ u v, X_set u → G.adj u v → X_set v ∨ v = qi ∨ v = hi) := by
    intro Pi hi wi ci ai Ui Fi Yi fi hU_sub hci_K nci hU_exK hU_conn hP_U hY_iff hai haP exFi hY_nD4
    have hY_sub : ∀ v, Yi v → Ui v ∧ v ≠ hi ∧ ¬ Fi v := fun v hv => (hY_iff v).1 hv
    let Sink : V → Prop := fun v => v = ci ∨ v = D.z
    let cs : V → Nat := fun v => if v = D.z then 2 else 1
    let sup : V → Nat := fun v => Pi v / 2
    have ci_nz : ci ≠ D.z := fun e => by have := hci_K.last; rw [e] at this; unfold O at this; have := D.cz; omega
    have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
      rcases hs with h | h
      · subst v
        have : Pi ci = 0 := Classical.byContradiction fun h => nci (hP_U ci (by omega))
        simp [sup, this]
      · subst v; have := fi.le D.z; have := D.cz; simp [sup]; omega
    rcases menger_cap (G := G) sup cs Ui Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨Rm, hR0, hcut⟩
    · have hB : ∀ v, ¬ Sink v → (if Ui v then 1 else 0) + 2 * sup v ≤ (onSet Ui ⊞ Pi) v := fun v _ => by
        have ev := fi.even v; simp only [addBoard, onSet, sup]; split <;> omega
      have hcan := can_of_menger_cap adj stop bal hB
      have hsum : into G m ci + into G m D.z = 2 := by
        have h1 : total G.verts (fun v => (if v = ci then into G m ci else 0) + (if v = D.z then into G m D.z else 0)) = 2 :=
          (total_congr fun v _ => by
            by_cases vc : v = ci
            · subst v; simp [Sink, ci_nz]
            · by_cases vz : v = D.z
              · subst v; simp [Sink, vc]
              · simp [Sink, vc, vz]).trans hit
        rw [total_add, total_ite_eq G.nodup (G.complete ci) (into G m ci),
          total_ite_eq G.nodup (G.complete D.z) (into G m D.z)] at h1
        exact h1
      have c1 : into G m ci ≤ 1 := by have := cap ci (.inl rfl); simp [cs, ci_nz] at this; exact this
      have c2 : into G m D.z ≤ 2 := by have := cap D.z (.inr rfl); simp [cs] at this; exact this
      by_cases hz2 : into G m D.z = 2
      · left; exact hcan.less fun v => by
          by_cases vz : v = D.z
          · subst v; simp [single, Sink, hz2]
          · simp [single, vz]
      · right; left
        have hz1 : into G m D.z = 1 := by omega
        have hc1' : into G m ci = 1 := by omega
        exact hcan.less fun v => by
          by_cases vc : v = ci
          · subst v; simp [addBoard, single, Sink, ci_nz, hc1']
          · by_cases vz : v = D.z
            · subst v; simp [addBoard, single, Sink, vc, hz1]
            · simp [addBoard, single, vc, vz]
    · right; right
      let Q : V → Prop := fun v => Rm v ∧ Ui v
      have sup_in_U : ∀ v, 1 ≤ sup v → Ui v := fun v hv => hP_U v (by simp only [sup] at hv; omega)
      have cutQ : total G.verts (fun v => if ¬ Q v then sup v else 0) +
          sites G (fun w => ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w) +
          (if ∃ u, Q u ∧ G.adj u ci then 1 else 0) +
          (if ∃ u, Q u ∧ G.adj u D.z then 2 else 0) ≤ 1 := by
        have s1 : total G.verts (fun v => if ¬ Q v then sup v else 0) =
            total G.verts (fun v => if ¬ Rm v then sup v else 0) :=
          total_congr fun v _ => by
            by_cases hv : 1 ≤ sup v
            · have uv := sup_in_U v hv; by_cases rv : Rm v <;> simp [Q, rv, uv]
            · have z : sup v = 0 := by omega
              simp [z]
        have eq_lhs : sites G (fun w => ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w) +
            (if ∃ u, Q u ∧ G.adj u ci then 1 else 0) + (if ∃ u, Q u ∧ G.adj u D.z then 2 else 0) =
            total G.verts (fun w =>
              (if ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w then 1 else 0) +
              (if w = ci then (if ∃ u, Q u ∧ G.adj u ci then 1 else 0) else 0) +
              (if w = D.z then (if ∃ u, Q u ∧ G.adj u D.z then 2 else 0) else 0)) := by
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete ci), total_ite_eq G.nodup (G.complete D.z)]
          unfold sites; congr 2
          exact total_congr fun w _ => by by_cases h : ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w <;> simp [h]
        have s2 : total G.verts (fun w =>
              (if ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w then 1 else 0) +
              (if w = ci then (if ∃ u, Q u ∧ G.adj u ci then 1 else 0) else 0) +
              (if w = D.z then (if ∃ u, Q u ∧ G.adj u D.z then 2 else 0) else 0)) ≤
            total G.verts (fun w => if ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w then
              (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Ui w) (Classical.propDecidable _) 1 0)) else 0) := by
          refine total_le_total fun w _ => ?_
          have nzU : ¬ Ui D.z := fun h => by have := (hU_sub D.z h).last; unfold O at this; have := D.cz; omega
          by_cases wc : w = ci
          · subst w; have hnc : ¬ Rm ci := fun h => hR0 ci h (.inl rfl)
            simp only [nci, ci_nz, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, Q u ∧ G.adj u ci
            · obtain ⟨u, hu, uc⟩ := ex
              have h1 : ∃ u, Q u ∧ G.adj u ci := ⟨u, hu, uc⟩
              have h2 : ¬ Rm ci ∧ ∃ u, Rm u ∧ G.adj u ci := ⟨hnc, u, hu.1, uc⟩
              have hs : Sink ci := .inl rfl
              simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg ci_nz]; omega
            · simp only [if_neg ex]; omega
          · by_cases wz : w = D.z
            · subst w; have hnz : ¬ Rm D.z := fun h => hR0 D.z h (.inr rfl)
              simp only [nzU, ci_nz.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, Q u ∧ G.adj u D.z
              · obtain ⟨u, hu, uz⟩ := ex
                have h1 : ∃ u, Q u ∧ G.adj u D.z := ⟨u, hu, uz⟩
                have h2 : ¬ Rm D.z ∧ ∃ u, Rm u ∧ G.adj u D.z := ⟨hnz, u, hu.1, uz⟩
                have hs : Sink D.z := .inr rfl
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, ite_true]; omega
              · simp only [if_neg ex]; omega
            · simp only [wc, wz, if_false]
              by_cases hw : ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w
              · obtain ⟨nqw, uw, u, hu, uw'⟩ := hw
                have h1 : ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w := ⟨nqw, uw, u, hu, uw'⟩
                have nrw : ¬ Rm w := fun h => nqw ⟨h, uw⟩
                have h2 : ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w := ⟨nrw, u, hu.1, uw'⟩
                have ns : ¬ Sink w := fun hs => hs.elim wc wz
                simp only [if_pos h1, if_pos h2, if_neg ns, if_pos uw]; omega
              · simp only [if_neg hw]; omega
        omega
      have q_no_z : ∀ u, Q u → ¬ G.adj u D.z := fun u hu uz => by
        have h : ∃ u, Q u ∧ G.adj u D.z := ⟨u, hu, uz⟩; rw [if_pos h] at cutQ; omega
      have tot_sup : total G.verts sup = 2 := half_four fi.four fi.even
      -- Could `¬ Q ai`? If `¬ Q ai`, then `sup ai ≥ 1` (`2 ≤ Pi ai`) pays `1`, so `cutQ` has `0` boundary in `Ui` and `0` to `ci`!
      have q_some : ∃ x, Q x := by
        apply Classical.byContradiction; intro no
        have e : total G.verts (fun v => if ¬ Q v then sup v else 0) = total G.verts sup :=
          total_congr fun v _ => by simp [show ¬ Q v from fun h => no ⟨v, h⟩]
        omega
      have hQ_ai : Q ai := by
        apply Classical.byContradiction; intro na
        have ev := fi.even ai
        have h1 := le_total_of_mem (f := fun v => if ¬ Q v then sup v else 0) (G.complete ai)
        have h2 : 1 ≤ (if ¬ Q ai then sup ai else 0) := by simp [na, sup]; omega
        obtain ⟨x₀, hx₀⟩ := q_some
        obtain ⟨u₀, w₀, _, hu₀, uw₀, nw₀, edge₀⟩ := Join.cross (U := Q) ((hU_conn x₀ hx₀.2).symm.trans (hU_conn ai (hY_sub ai hai).1)) hx₀ na
        have hbd := sites_drop (G := G) (p := fun w => ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w) ⟨nw₀, uw₀, u₀, hu₀, edge₀⟩
        omega
      let X_set : V → Prop := fun v => Q v ∧ Yi v
      have hX_a : X_set ai := ⟨hQ_ai, hai⟩
      have hX_out_nz : ∀ u v, X_set u → G.adj u v → D.K v := fun u v ⟨qu, yu⟩ uv => by
        by_cases kv : D.K v; · exact kv
        exfalso
        have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv ((hU_sub u qu.2).tail uv ov)
        rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact K_nr u (hU_sub u qu.2) uv
        · exact hY_nD4 u yu D.w₁ (.inl rfl) uv
        · exact hY_nD4 u yu D.w₂ (.inr (.inl rfl)) uv
        · exact hY_nD4 u yu D.w₃ (.inr (.inr (.inl rfl))) uv
        · exact hY_nD4 u yu D.w₄ (.inr (.inr (.inr rfl))) uv
        · exact q_no_z u qu uv
      by_cases hQ_all : ∀ v, Ui v → Q v
      · refine ⟨X_set, ci, hX_a, fun _ h => h.2, .inr rfl, fun u v hu uv => ?_⟩
        have kv : D.K v := hX_out_nz u v hu uv
        by_cases vh : v = hi; · exact .inr (.inr vh)
        by_cases uv' : Ui v
        · by_cases fv : Fi v
          · rcases exFi v u fv (G.symm uv) with fu | rfl | rfl
            · exact absurd fu (hY_sub u hu.2).2.2
            · exact absurd rfl (hY_sub u hu.2).2.1
            · exact absurd (hU_sub u hu.1.2) fun k => by have := k.last; have := fi.door.2; unfold O at this; omega
          · exact .inl ⟨hQ_all v uv', (hY_iff v).2 ⟨uv', vh, fv⟩⟩
        · exact .inr (.inl (hU_exK u v hu.1.2 uv kv uv'))
      · obtain ⟨y, hyU, nyQ⟩ : ∃ y, Ui y ∧ ¬ Q y := by
          apply Classical.byContradiction; intro no
          exact hQ_all fun v hv => Classical.byContradiction fun nq => no ⟨v, hv, nq⟩
        obtain ⟨u₀, q₀, _, hu₀, uq₀, nq₀, edge₀⟩ :=
          Join.cross (U := Q) ((hU_conn ai (hY_sub ai hai).1).symm.trans (hU_conn y hyU)) hQ_ai nyQ
        have q0_bd : ¬ Q q₀ ∧ Ui q₀ ∧ ∃ u, Q u ∧ G.adj u q₀ := ⟨nq₀, uq₀, u₀, hu₀, edge₀⟩
        have bd1 : 1 ≤ sites G (fun w => ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w) := by
          have := sites_drop (G := G) (p := fun w => ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w) q0_bd; omega
        have q_no_ci : ∀ u, Q u → ¬ G.adj u ci := fun u hu uc => by
          have h : ∃ u, Q u ∧ G.adj u ci := ⟨u, hu, uc⟩; rw [if_pos h] at cutQ; omega
        refine ⟨X_set, q₀, hX_a, fun _ h => h.2, .inl uq₀, fun u v hu uv => ?_⟩
        have kv : D.K v := hX_out_nz u v hu uv
        by_cases vh : v = hi; · exact .inr (.inr vh)
        by_cases uv' : Ui v
        · by_cases qv : Q v
          · by_cases fv : Fi v
            · rcases exFi v u fv (G.symm uv) with fu | rfl | rfl
              · exact absurd fu (hY_sub u hu.2).2.2
              · exact absurd rfl (hY_sub u hu.2).2.1
              · exact absurd (hU_sub u hu.1.2) fun k => by have := k.last; have := fi.door.2; unfold O at this; omega
            · exact .inl ⟨qv, (hY_iff v).2 ⟨uv', vh, fv⟩⟩
          · refine .inr (.inl (Classical.byContradiction fun vq => ?_))
            have h1 := sites_drop (G := G) (p := fun w => ¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w) q0_bd
            have h2 := sites_drop (G := G)
              (p := fun w => (¬ Q w ∧ Ui w ∧ ∃ u, Q u ∧ G.adj u w) ∧ w ≠ q₀) (a := v) ⟨⟨qv, uv', u, hu.1, uv⟩, vq⟩
            omega
        · exact absurd ((hU_exK u v hu.1.2 uv kv uv') ▸ uv) (q_no_ci u hu.1)
  have hP1_U1 : ∀ v, 1 ≤ D.P₁ v → U₁ v := fun v hv =>
    (eqU1 v).2 ((Join.refl (subU1 D.h₁ h1U1)).tail (G.symm (D.f₁.near v hv)) (g₁.has1 v hv))
  have hP2_U2 : ∀ v, 1 ≤ D.P₂ v → U₂ v := fun v hv =>
    (eqU2 v).2 ((Join.refl (subU2 D.h₂ h2U2)).tail (G.symm (D.f₂.near v hv)) (g₂.has1 v hv))
  have hY1_nD4 : ∀ u, Y₁ u → ∀ d, D.AllD4 d → ¬ G.adj u d := fun u hu d hd ud => by
    have y1 := (eqY1 u).1 hu
    rcases hd with rfl | rfl | rfl | rfl
    · exact nw1 u (g₁.sub u (subU1 u y1.1)) y1.2.2 y1.2.1 ud
    · exact g₁.no2 u (subU1 u y1.1) ud
    · exact g₁.no3 u (subU1 u y1.1) ud
    · exact U1_nw4 u y1.1 ud
  have hY2_nD4 : ∀ u, Y₂ u → ∀ d, D.AllD4 d → ¬ G.adj u d := fun u hu d hd ud => by
    have y2 := (eqY2 u).1 hu
    rcases hd with rfl | rfl | rfl | rfl
    · exact g₂.no2 u (subU2 u y2.1) ud
    · exact nw2 u (g₂.sub u (subU2 u y2.1)) y2.2.2 y2.2.1 ud
    · exact g₂.no3 u (subU2 u y2.1) ud
    · exact U2_nw4 u y2.1 ud
  -- **Step 9: Run `split_Ui` on `U₁` (and `U₂` if needed) to obtain `h_z2_wins`!**
  have h_z2_wins : Can G (single D.z 2 ⊞ onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO) (single r 1) → Delivers G C r 2 := by
    intro hz2_win
    rcases split_Ui D.P₁ D.h₁ D.w₁ c₁ a₁ U₁ Far₁ Y₁ D.f₁ (fun v hv => g₁.sub v (subU1 v hv)) g₁.cK
        (fun h => g₁.nc (subU1 c₁ h)) exU1 conn1 hP1_U1 eqY1 ha1Y ha1P exF1 hY1_nD4 with
      hU1_z2 | hU1_cz | ⟨X₁, q₁, hX1_a, hX1_sub, hq1, hX1_ex⟩
    · -- `U₁ ⊞ P₁ → single z 2` + `hz2_win` (first delivery) + `out_win1` (second delivery)!
      have w1 : Can G (onSet U₁ ⊞ D.P₁ ⊞ onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO) (single r 1) :=
        ((hU1_z2.left (onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO)).more fun v => by simp only [addBoard]; omega).trans
          (hz2_win.more fun v => by simp only [addBoard]; omega)
      refine D.deliver_of_can w1 out_win1 fun v => ?_
      have cov := D.cover v
      by_cases hu : U₁ v
      · have nk4 : ¬ K₄ v := disjK4 v (g₁.sub v (subU1 v hu))
        have ne : ¬ ExtO v := fun h => h.2.1 (g₁.sub v (subU1 v hu))
        have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => h.2 (subU1 v hu)
        have ov := (g₁.sub v (subU1 v hu)).last; simp only [O] at ov
        simp only [addBoard, onSet, if_pos hu, if_neg nk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
      · by_cases hk4 : K₄ v
        · have ne : ¬ ExtO v := fun h => h.2.2 hk4
          have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => disjK4 v h.1 hk4
          have ov := hk4.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg hu, if_pos hk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases he : ExtO v
          · have nk : ¬ (D.K v ∧ ¬ R₁ v) := fun h => he.2.1 h.1
            have ov := he.1; simp only [O] at ov
            simp only [addBoard, onSet, if_neg hu, if_neg hk4, if_pos he, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases hk : D.K v ∧ ¬ R₁ v
            · have ov := hk.1.last; simp only [O] at ov
              simp only [addBoard, onSet, if_neg hu, if_neg hk4, if_neg he, if_pos hk, if_pos ov] at cov ⊢; omega
            · simp only [addBoard, onSet, if_neg hu, if_neg hk4, if_neg he, if_neg hk] at cov ⊢; omega
    · rcases split_Ui D.P₂ D.h₂ D.w₂ c₂ a₂ U₂ Far₂ Y₂ D.f₂ (fun v hv => D.j12.trans (g₂.sub v (subU2 v hv)))
          (D.j12.trans g₂.cK) (fun h => g₂.nc (subU2 c₂ h))
          (fun u v hu uv kv nv => exU2 u v hu uv (D.j12.symm.trans kv) nv) conn2 hP2_U2 eqY2 ha2Y ha2P exF2 hY2_nD4 with
        hU2_z2 | hU2_cz | ⟨X₂, q₂, hX2_a, hX2_sub, hq2, hX2_ex⟩
      · -- `U₂ ⊞ P₂ → single z 2` + `hz2_win` + `out_win2`!
        have out_win2 := D.swap12.out_wins_one_K23 j23 g₂.exitK g₂.no2 g₂.no3
        have w1 : Can G (onSet U₂ ⊞ D.P₂ ⊞ onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO) (single r 1) :=
          ((hU2_z2.left (onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO)).more fun v => by simp only [addBoard]; omega).trans
            (hz2_win.more fun v => by simp only [addBoard]; omega)
        refine D.deliver_of_can w1 out_win2 fun v => ?_
        have cov := D.cover v
        have hP2 : D.swap12.P₂ v = D.P₁ v := rfl
        have hP3 : D.swap12.P₃ v = D.P₃ v := rfl
        by_cases hu : U₂ v
        · have nk4 : ¬ K₄ v := disjK4 v (D.j12.trans (g₂.sub v (subU2 v hu)))
          have ne : ¬ ExtO v := fun h => h.2.1 (D.j12.trans (g₂.sub v (subU2 v hu)))
          have nk : ¬ (D.swap12.K v ∧ ¬ R₂ v) := fun h => h.2 (subU2 v hu)
          have ov := (g₂.sub v (subU2 v hu)).last; simp only [O] at ov
          simp only [addBoard, onSet, hP2, hP3, if_pos hu, if_neg nk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
        · by_cases hk4 : K₄ v
          · have ne : ¬ ExtO v := fun h => h.2.2 hk4
            have nk : ¬ (D.swap12.K v ∧ ¬ R₂ v) := fun h => disjK4 v (D.j12.trans h.1) hk4
            have ov := hk4.last; simp only [O] at ov
            simp only [addBoard, onSet, hP2, hP3, if_neg hu, if_pos hk4, if_neg ne, if_neg nk, if_pos ov] at cov ⊢; omega
          · by_cases he : ExtO v
            · have nk : ¬ (D.swap12.K v ∧ ¬ R₂ v) := fun h => he.2.1 (D.j12.trans h.1)
              have ov := he.1; simp only [O] at ov
              simp only [addBoard, onSet, hP2, hP3, if_neg hu, if_neg hk4, if_pos he, if_neg nk, if_pos ov] at cov ⊢; omega
            · by_cases hk : D.swap12.K v ∧ ¬ R₂ v
              · have ov := hk.1.last; simp only [O] at ov
                simp only [addBoard, onSet, hP2, hP3, if_neg hu, if_neg hk4, if_neg he, if_pos hk, if_pos ov] at cov ⊢; omega
              · simp only [addBoard, onSet, hP2, hP3, if_neg hu, if_neg hk4, if_neg he, if_neg hk] at cov ⊢; omega
      · -- `U₁ → c₁ (1) ⊞ z (1)` AND `U₂ → z (1)` (disjoint!) ⇒ `z (2)` (first delivery) + `c₁ (1) ⊞ (K \ (U₁ ∪ U₂)) ⊞ P₃` (second delivery)!
        let K_n1 : V → Prop := fun v => D.K v ∧ ¬ U₁ v
        let K_n12 : V → Prop := fun v => D.K v ∧ ¬ U₁ v ∧ ¬ U₂ v
        have hKn1_conn : ∀ x y, K_n1 x → K_n1 y → Join G K_n1 x y := fun x y hx hy =>
          comp_compl_of_shell_one D.K_conn exU1 hx.1 hx.2 hy.1 hy.2
        have hKn12_conn : ∀ x y, K_n12 x → K_n12 y → Join G K_n12 x y := fun x y hx hy =>
          (comp_compl_of_shell_one (M := U₂) (y := c₂) hKn1_conn
            (fun a b ha ab kb nb => exU2 a b ha ab (D.j12.symm.trans kb.1) nb)
            ⟨hx.1, hx.2.1⟩ hx.2.2 ⟨hy.1, hy.2.1⟩ hy.2.2).mono fun _ ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩
        have c1_n12 : K_n12 c₁ := ⟨g₁.cK, fun h => g₁.nc (subU1 c₁ h), nc1_U2⟩
        have h3_n12 : K_n12 D.h₃ := ⟨jh₃, fun h => g₁.no3 D.h₃ (subU1 D.h₃ h) D.f₃.hw,
          fun h => g₂.no3 D.h₃ (subU2 D.h₃ h) D.f₃.hw⟩
        have hU2_z : Can G (onSet U₂ ⊞ D.P₂) (single D.z 1) := hU2_cz.less fun v => by simp [addBoard]
        have h12 : Can G ((onSet U₁ ⊞ D.P₁) ⊞ (onSet U₂ ⊞ D.P₂)) (single c₁ 1 ⊞ single D.z 2) :=
          (hU1_cz.add hU2_z).less fun v => by
            by_cases vc : v = c₁
            · subst v; have cz : c₁ ≠ D.z := fun e => by have := g₁.cK.last; rw [e] at this; unfold O at this; have := D.cz; omega
              simp [addBoard, single, cz]
            · by_cases vz : v = D.z <;> simp [addBoard, single, vc, vz]
        have w2_c1 : Can G (onSet K_n12 ⊞ D.P₃ ⊞ single c₁ 1) (single r 1) :=
          LeafFiveProof.full_win_with_extra D.f₃ (hKn12_conn c₁ D.h₃ c1_n12 h3_n12)
        have wall : Can G (((onSet U₁ ⊞ D.P₁) ⊞ (onSet U₂ ⊞ D.P₂)) ⊞
            (onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO) ⊞ (onSet K_n12 ⊞ D.P₃)) (single r 2) :=
          ((h12.left ((onSet K₄ ⊞ single D.x₄ 2 ⊞ onSet ExtO) ⊞ (onSet K_n12 ⊞ D.P₃))).more fun v => by
            simp only [addBoard]; omega).trans
            (((hz2_win.add w2_c1).more fun v => by simp only [addBoard]; omega).less fun v => by
              by_cases e : v = r <;> simp [addBoard, single, e])
        refine Can.deliver.1 (wall.more fun v => ?_)
        have cov := D.cover v
        by_cases hu1 : U₁ v
        · have nu2 : ¬ U₂ v := disj12 v hu1
          have nk4 : ¬ K₄ v := disjK4 v (g₁.sub v (subU1 v hu1))
          have ne : ¬ ExtO v := fun h => h.2.1 (g₁.sub v (subU1 v hu1))
          have nn : ¬ K_n12 v := fun h => h.2.1 hu1
          have ov := (g₁.sub v (subU1 v hu1)).last; simp only [O] at ov
          simp only [addBoard, onSet, if_pos hu1, if_neg nu2, if_neg nk4, if_neg ne, if_neg nn, if_pos ov] at cov ⊢; omega
        · by_cases hu2 : U₂ v
          · have nk4 : ¬ K₄ v := disjK4 v (D.j12.trans (g₂.sub v (subU2 v hu2)))
            have ne : ¬ ExtO v := fun h => h.2.1 (D.j12.trans (g₂.sub v (subU2 v hu2)))
            have nn : ¬ K_n12 v := fun h => h.2.2 hu2
            have ov := (g₂.sub v (subU2 v hu2)).last; simp only [O] at ov
            simp only [addBoard, onSet, if_neg hu1, if_pos hu2, if_neg nk4, if_neg ne, if_neg nn, if_pos ov] at cov ⊢; omega
          · by_cases hk4 : K₄ v
            · have ne : ¬ ExtO v := fun h => h.2.2 hk4
              have nn : ¬ K_n12 v := fun h => disjK4 v h.1 hk4
              have ov := hk4.last; simp only [O] at ov
              simp only [addBoard, onSet, if_neg hu1, if_neg hu2, if_pos hk4, if_neg ne, if_neg nn, if_pos ov] at cov ⊢; omega
            · by_cases he : ExtO v
              · have nn : ¬ K_n12 v := fun h => he.2.1 h.1
                have ov := he.1; simp only [O] at ov
                simp only [addBoard, onSet, if_neg hu1, if_neg hu2, if_neg hk4, if_pos he, if_neg nn, if_pos ov] at cov ⊢; omega
              · by_cases hn : K_n12 v
                · have ov := hn.1.last; simp only [O] at ov
                  simp only [addBoard, onSet, if_neg hu1, if_neg hu2, if_neg hk4, if_neg he, if_pos hn, if_pos ov] at cov ⊢; omega
                · simp only [addBoard, onSet, if_neg hu1, if_neg hu2, if_neg hk4, if_neg he, if_neg hn] at cov ⊢; omega
      · -- Cut `(X₂, q₂)` on `U₂` → `run_cut_L3` at `a₂`!
        exfalso
        refine run_cut_L3 D.h₂ D.h₁ D.h₃ D.w₂ D.w₁ D.w₃ U₂ Far₂ Far₁ Far₃ Y₂ a₂ q₂
          (fun v hv => D.j12.trans (g₂.sub v (subU2 v hv))) (fun v hv => (eqY2 v).1 hv)
          (fun v hv => (subF2 v hv).1) (fun v hv => g₁.sub v (subU1 v (subF1 v hv).1))
          (fun v hv => jh₃.trans (g₃.sub v (subU3 v (subF3 v hv).1)))
          ha2Y D.K_h₂ (hq2.elim (fun h => D.j12.trans (g₂.sub q₂ (subU2 q₂ h))) (fun e => e ▸ D.j12.trans g₂.cK))
          (fun hf => hq2.elim (fun h => disj12 q₂ (subF1 q₂ hf).1 h) (fun e => nc2_U1 (e ▸ (subF1 q₂ hf).1)))
          (fun hf => hq2.elim (fun h => disj23 q₂ h (subF3 q₂ hf).1) (fun e => nc2_U3 (e ▸ (subF3 q₂ hf).1)))
          (fun hf => disj12 D.h₂ (subF1 D.h₂ hf).1 h2U2) (fun hf => disj23 D.h₂ h2U2 (subF3 D.h₂ hf).1)
          (fun e => hq2.elim (fun h => disj12 D.h₁ h1U1 (e ▸ h)) (fun e' => nc2_U1 (e'.symm.trans e ▸ h1U1)))
          (fun e => hq2.elim (fun h => disj23 D.h₃ (e ▸ h) h3U3) (fun e' => nc2_U3 (e'.symm.trans e ▸ h3U3)))
          D.dh₁₂.symm D.dh₂₃ D.f₂.hub D.f₁.hub D.f₃.hub D.f₂.door.2 D.f₁.door.2 D.f₃.door.2
          D.dw₁₂.symm D.dw₂₃ D.dw₂₄ D.dw₁₃ D.dw₁₄ D.dw₃₄
          (fun v => ⟨fun h => by rcases h with h | h | h | h <;> simp [FFFHs.AllD4, h],
            fun h => by rcases h with h | h | h | h <;> simp [FFFHs.AllD4, h]⟩)
          exF2 exF1 exF3 nw2_W nw1_W nw3_W X₂ hX2_a hX2_sub hX2_ex
    · -- Cut `(X₁, q₁)` on `U₁` → `run_cut_L3` at `a₁`!
      exfalso
      refine run_cut_L3 D.h₁ D.h₂ D.h₃ D.w₁ D.w₂ D.w₃ U₁ Far₁ Far₂ Far₃ Y₁ a₁ q₁
        (fun v hv => g₁.sub v (subU1 v hv)) (fun v hv => (eqY1 v).1 hv)
        (fun v hv => (subF1 v hv).1) (fun v hv => D.j12.trans (g₂.sub v (subU2 v (subF2 v hv).1)))
        (fun v hv => jh₃.trans (g₃.sub v (subU3 v (subF3 v hv).1)))
        ha1Y D.K_h₁ (hq1.elim (fun h => g₁.sub q₁ (subU1 q₁ h)) (fun e => e ▸ g₁.cK))
        (fun hf => hq1.elim (fun h => disj12 q₁ h (subF2 q₁ hf).1) (fun e => nc1_U2 (e ▸ (subF2 q₁ hf).1)))
        (fun hf => hq1.elim (fun h => disj13 q₁ h (subF3 q₁ hf).1) (fun e => nc1_U3 (e ▸ (subF3 q₁ hf).1)))
        (fun hf => disj12 D.h₁ h1U1 (subF2 D.h₁ hf).1) (fun hf => disj13 D.h₁ h1U1 (subF3 D.h₁ hf).1)
        (fun e => hq1.elim (fun h => disj12 D.h₂ (e ▸ h) h2U2) (fun e' => nc1_U2 (e'.symm.trans e ▸ h2U2)))
        (fun e => hq1.elim (fun h => disj13 D.h₃ (e ▸ h) h3U3) (fun e' => nc1_U3 (e'.symm.trans e ▸ h3U3)))
        D.dh₁₂ D.dh₁₃ D.f₁.hub D.f₂.hub D.f₃.hub D.f₁.door.2 D.f₂.door.2 D.f₃.door.2
        D.dw₁₂ D.dw₁₃ D.dw₁₄ D.dw₂₃ D.dw₂₄ D.dw₃₄ (fun _ => Iff.rfl)
        exF1 exF2 exF3 nw1_W nw2_W nw3_W X₁ hX1_a hX1_sub hX1_ex
  -- **Step 10: Finale from `h_z2_wins` → clear `z, ExtZ, R₄ ~ w₄`, `Far₄ ~ z` → 4-coding `L3` at `x₄`!**
  by_cases hzw4 : G.adj D.z D.w₄
  · refine h_z2_wins ((LeafFiveProof.can_join_door D.door₄.1 (Can.move hzw4)
      (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)).more fun v => ?_)
    by_cases vh : v = D.h₄
    · subst v; simp only [addBoard, onSet, single, K₄, if_pos (Join.refl D.O_h₄), if_true]; omega
    · simp only [addBoard, onSet, single, if_neg vh]; omega
  by_cases hextw4 : ∃ u, ExtZ u ∧ G.adj u D.w₄
  · obtain ⟨u, ⟨z₁, zz₁, jz₁⟩, uw4⟩ := hextw4
    have nw4E : ¬ ExtO D.w₄ := fun h => by have := h.1; have := D.door₄.2; unfold O at this; omega
    have sz : Can G (single D.z 2 ⊞ onSet ExtO) (single D.w₄ 1) :=
      (((Can.move zz₁).left (onSet ExtO)).more fun v => by simp only [addBoard]; omega).trans
        ((go jz₁ uw4 nw4E).more fun v => by simp only [addBoard]; omega)
    refine h_z2_wins ((LeafFiveProof.can_join_door D.door₄.1 sz (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)).more fun v => ?_)
    by_cases vh : v = D.h₄
    · subst v; simp only [addBoard, onSet, single, K₄, if_pos (Join.refl D.O_h₄), if_true]; omega
    · simp only [addBoard, onSet, single, if_neg vh]; omega
  let K₄' : V → Prop := fun v => K₄ v ∧ v ≠ D.h₄
  let R₄ : V → Prop := Join G K₄' D.x₄
  let Far₄ : V → Prop := fun v => K₄' v ∧ ∃ u, Join G K₄' v u ∧ G.adj u D.w₄
  have x4_ne_h4 : D.x₄ ≠ D.h₄ := fun e => G.irrefl _ (e ▸ D.x₄h₄)
  have x4K4' : K₄' D.x₄ := ⟨x4K4, x4_ne_h4⟩
  have nw4K4' : ¬ K₄' D.w₄ := fun h => by have := h.1.last; have := D.door₄.2; unfold O at this; omega
  have join_in_Far4 : ∀ {x y : V}, Join G K₄' x y → Far₄ y → Join G Far₄ x y := by
    intro x y j hy
    induction j with
    | refl _ => exact .refl hy
    | tail j' xy _ ih =>
      have hx : Far₄ _ := ⟨j'.last, hy.2.choose, ((Join.refl j'.last).tail xy hy.1).trans hy.2.choose_spec.1, hy.2.choose_spec.2⟩
      exact (ih hx).tail xy hy
  -- Clear `Far₄ ~ z` (`single z 2 ⊞ onSet Far₄ → w₄ (1)` + `single x₄ 2 ⊞ single h₄ 1 → w₄ (1)`)!
  by_cases hF4z : ∃ v, Far₄ v ∧ G.adj D.z v
  · obtain ⟨vf, ⟨_, uf, juf, ufw4⟩, zvf⟩ := hF4z
    have hufF : Far₄ uf := ⟨juf.last, uf, .refl juf.last, ufw4⟩
    have sz : Can G (single D.z 2 ⊞ onSet Far₄) (single D.w₄ 1) :=
      (((Can.move zvf).left (onSet Far₄)).more fun v => by simp only [addBoard]; omega).trans
        ((go (join_in_Far4 juf hufF) ufw4 (fun h => nw4K4' h.1)).more fun v => by simp only [addBoard]; omega)
    refine h_z2_wins ((LeafFiveProof.can_join_door D.door₄.1 sz (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)).more fun v => ?_)
    have hon : onSet Far₄ v + single D.h₄ 1 v ≤ onSet K₄ v := by
      by_cases vh : v = D.h₄
      · subst v; have nf : ¬ Far₄ D.h₄ := fun h => h.1.2 rfl
        simp [onSet, single, nf, K₄, Join.refl D.O_h₄]
      · by_cases hf : Far₄ v
        · simp [onSet, single, vh, hf, hf.1.1]
        · simp [onSet, single, vh, hf]
    simp only [addBoard]; omega
  -- Clear `R₄ ~ w₄` (`x₄ ∈ Far₄`): `R₄` MUST touch `z` (`cutless_of_two` avoiding `h₄`? No, if `R₄ ~ w₄`,
  -- then `R₄ ⊆ Far₄`! If `R₄ ~ z`, contradicts `hF4z`; else `z` hits `K₄ \ R₄`, so `z → K₄ \ R₄ → h₄ → w₄` + `R₄ → w₄`!)
  by_cases hR4w4 : ∃ u, R₄ u ∧ G.adj u D.w₄
  · obtain ⟨uw, juw, uww4⟩ := hR4w4
    have hR4_in_F4 : ∀ v, R₄ v → Far₄ v := fun v jv => ⟨jv.last, uw, jv.symm.trans juw, uww4⟩
    have nR4_z : ∀ v, R₄ v → ¬ G.adj D.z v := fun v jv zv => hF4z ⟨v, hR4_in_F4 v jv, zv⟩
    have u4z_nR4 : ¬ R₄ u4z := fun h => nR4_z u4z h (G.symm u4zz)
    let K4_out : V → Prop := fun v => K₄ v ∧ ¬ R₄ v
    have h4_nR4 : ¬ R₄ D.h₄ := fun h => h.last.2 rfl
    have hK4out_conn : ∀ a b, K4_out a → K4_out b → Join G K4_out a b := fun a b ha hb =>
      comp_compl_of_shell_one (fun x y hx hy => Join.in_comp (hx.symm.trans hy) hx)
        (fun x y hx xy ky ny => Classical.byContradiction fun yh4 => ny (hx.tail xy ⟨ky, yh4⟩)) ha.1 ha.2 hb.1 hb.2
    have hsz : Can G (single D.z 2 ⊞ onSet K4_out) (single D.w₄ 1) := by
      have j_to_h4 := hK4out_conn u4z D.h₄ ⟨ju4z.last, u4z_nR4⟩ ⟨.refl D.O_h₄, h4_nR4⟩
      have nh4_w4 : ¬ K4_out D.w₄ := fun h => by have := h.1.last; have := D.door₄.2; unfold O at this; omega
      exact (((Can.move (G.symm u4zz)).left (onSet K4_out)).more fun v => by simp only [addBoard]; omega).trans
        ((go j_to_h4 D.h₄w₄ nh4_w4).more fun v => by simp only [addBoard]; omega)
    have sx4 : Can G (onSet R₄ ⊞ single D.x₄ 2) (single D.w₄ 1) :=
      (go (Join.in_comp juw (.refl x4K4')) uww4 (fun h => nw4K4' h.last)).more fun v => by
        by_cases e : v = D.x₄
        · subst v; simp [addBoard, onSet, single, R₄, Join.refl x4K4']
        · simp [addBoard, single, e, R₄]
    refine h_z2_wins ((LeafFiveProof.can_join_door D.door₄.1 hsz sx4).more fun v => ?_)
    have hon : onSet K4_out v + onSet R₄ v ≤ onSet K₄ v := by
      by_cases hr : R₄ v
      · have no : ¬ K4_out v := fun h => h.2 hr
        simp [onSet, hr, no, hr.last.1]
      · by_cases hk : K₄ v <;> simp [onSet, hr, K4_out, hk]
    simp only [addBoard]; omega
  -- **4-coding `L3` at `x := x₄, Z := {w₁, w₂, w₃, w₄, h₄}, W := K ∪ {z} ∪ K₄ ∪ ExtZ`!**
  exfalso
  let Z₄ : V → Prop := fun v => v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄ ∨ v = D.h₄
  have zr4 : ¬ Z₄ r := fun h => h.elim D.w_ne_r.1.symm (fun h => h.elim D.w_ne_r.2.1.symm
    (fun h => h.elim D.w_ne_r.2.2.1.symm (fun h => h.elim D.w_ne_r.2.2.2.symm
      (fun e => by have := D.ch₄; rw [← e, D.root] at this; omega))))
  have fewZ4 : sites G Z₄ ≤ 5 := by
    have s1 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄ ∨ v = D.h₄)
    have s2 := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₃ ∨ v = D.w₄ ∨ v = D.h₄)
    have s3 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄ ∨ v = D.h₄)
    have s4 := sites_or (G := G) (fun v => v = D.w₄) (fun v => v = D.h₄)
    have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) D.w₂
    have := sites_eq_one_7b (G := G) D.w₃; have := sites_eq_one_7b (G := G) D.w₄; have := sites_eq_one_7b (G := G) D.h₄
    dsimp only [Z₄]; omega
  have x4W : W D.x₄ := .inr (.inr (.inl x4K4))
  have x4_nF4 : ¬ Far₄ D.x₄ := fun ⟨_, uw, j, uw4⟩ => hR4w4 ⟨uw, j, uw4⟩
  have exF4 : ∀ u v, Far₄ u → G.adj u v → Far₄ v ∨ v = D.h₄ ∨ v = D.w₄ := fun u v hu uv => by
    rcases k4_ex u v hu.1.1 uv with kv | rfl | rfl
    · by_cases vh : v = D.h₄; · exact .inr (.inl vh)
      exact .inl ⟨⟨kv, vh⟩, hu.2.choose, ((Join.refl ⟨kv, vh⟩).tail (G.symm uv) hu.1).trans hu.2.choose_spec.1,
        hu.2.choose_spec.2⟩
    · exact .inr (.inr rfl)
    · exact absurd ⟨u, hu, G.symm uv⟩ hF4z
  have nw4_W : ∀ u, W u → ¬ Far₄ u → u ≠ D.h₄ → ¬ G.adj u D.w₄ := fun u wu nF uh uw4 =>
    wu.elim (fun ku => K_nw4 u ku uw4) (fun h => h.elim (fun e => hzw4 (e ▸ uw4))
      (fun h => h.elim (fun k4 => nF ⟨⟨k4, uh⟩, u, .refl ⟨k4, uh⟩, uw4⟩) (fun he => hextw4 ⟨u, he, uw4⟩)))
  have exR4 : ∀ u v, R₄ u → G.adj u v → R₄ v ∨ v = D.z ∨ v = D.h₄ := fun u v hu uv => by
    rcases k4_ex u v hu.last.1 uv with kv | rfl | rfl
    · by_cases vh : v = D.h₄; · exact .inr (.inr vh)
      exact .inl (hu.tail uv ⟨kv, vh⟩)
    · exact absurd ⟨u, hu, uv⟩ hR4w4
    · exact .inr (.inl rfl)
  let c4_w4 : GuardCode G r Z₄ W D.x₄ := GuardCode.typeA
    (fun v => W v ∧ ¬ Far₄ v ∧ v ≠ D.h₄) (fun v => v = D.h₄ ∨ v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃) Far₄ (fun v => v = D.w₄)
    ⟨x4W, x4_nF4, x4_ne_h4⟩
    (fun _ h => h.elim (fun e => .inr (.inr (.inr (.inr e)))) (fun h => h.elim .inl
      (fun h => h.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr (.inl e))))))
    (fun _ e => .inr (.inr (.inr (.inl e))))
    (fun u hu => by
      by_cases vh : u = D.h₄; · exact .inr (.inl (.inl vh))
      by_cases hf : Far₄ u; · exact .inr (.inr hf)
      exact .inl ⟨hu, hf, vh⟩)
    (fun u v _ ⟨wu, nfu, uh4⟩ uv => by
      rcases W_ex u v wu uv with wv | hd
      · by_cases vh : v = D.h₄; · exact .inr (.inl vh)
        by_cases hf : Far₄ v
        · rcases exF4 v u hf (G.symm uv) with fu | rfl | rfl
          · exact absurd fu nfu
          · exact absurd rfl uh4
          · exact absurd wu (nW_allD4 D.w₄ (.inr (.inr (.inr rfl))))
        · exact .inl ⟨wv, hf, vh⟩
      · rcases hd with rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr rfl)))
        · exact absurd uv (nw4_W u wu nfu uh4))
    (fun u v wu _ uv => by
      rcases W_ex u v wu uv with wv | hd
      · by_cases vh : v = D.h₄; · exact .inr (.inl (.inl vh))
        by_cases hf : Far₄ v; · exact .inr (.inr (.inl hf))
        exact .inl ⟨wv, hf, vh⟩
      · rcases hd with rfl | rfl | rfl | rfl
        · exact .inr (.inl (.inr (.inl rfl)))
        · exact .inr (.inl (.inr (.inr (.inl rfl))))
        · exact .inr (.inl (.inr (.inr (.inr rfl))))
        · exact .inr (.inr (.inr rfl)))
  let mk_B4 : ∀ (wt wo1 wo2 ht : V) (Ft : V → Prop) (ht_K : D.K ht) (hFt_K : ∀ v, Ft v → D.K v)
      (wt_Z : Z₄ wt) (wo1_Z : Z₄ wo1) (wo2_Z : Z₄ wo2) (wt_D4 : D.AllD4 wt)
      (ht_ne_h4 : D.h₄ ≠ ht) (exFt : ∀ u v, Ft u → G.adj u v → Ft v ∨ v = ht ∨ v = wt)
      (nwt_W : ∀ u, W u → ¬ Ft u → u ≠ ht → ¬ G.adj u wt)
      (w_sp : ∀ v, D.AllD4 v → v = wt ∨ v = wo1 ∨ v = wo2 ∨ v = D.w₄), GuardCode G r Z₄ W D.x₄ := by
    intro wt wo1 wo2 ht Ft ht_K hFt_K wt_Z wo1_Z wo2_Z wt_D4 ht_ne_h4 exFt nwt_W w_sp
    have nFt_z : ¬ Ft D.z := fun h => by have := (hFt_K D.z h).last; unfold O at this; have := D.cz; omega
    have nFt_h4 : ¬ Ft D.h₄ := fun h => nh₄ (hFt_K D.h₄ h)
    have z_ne_ht : D.z ≠ ht := fun e => by have := ht_K.last; rw [← e] at this; unfold O at this; have := D.cz; omega
    exact GuardCode.typeB R₄ D.z (fun v => v = D.h₄)
      (fun v => W v ∧ ¬ R₄ v ∧ v ≠ D.z ∧ v ≠ D.h₄ ∧ ¬ Ft v ∧ v ≠ ht)
      ht (fun v => v = wo1 ∨ v = wo2 ∨ v = D.w₄) Ft (fun v => v = wt) (.refl x4K4')
      (fun _ e => .inr (.inr (.inr (.inr e))))
      (fun _ h => h.elim (fun e => e ▸ wo1_Z) (fun h => h.elim (fun e => e ▸ wo2_Z) (fun e => .inr (.inr (.inr (.inl e))))))
      (fun _ e => e ▸ wt_Z)
      (fun u hu => by
        by_cases x : R₄ u; · exact .inl x
        by_cases qz : u = D.z; · exact .inr (.inl qz)
        by_cases h4 : u = D.h₄; · exact .inr (.inr (.inl h4))
        by_cases h2 : u = ht; · exact .inr (.inr (.inr (.inr (.inl h2))))
        by_cases ft : Ft u; · exact .inr (.inr (.inr (.inr (.inr (.inr ft)))))
        exact .inr (.inr (.inr (.inl ⟨hu, x, qz, h4, ft, h2⟩))))
      (fun u v _ xu uv => exR4 u v xu uv)
      (fun u v wu h23 uv => by
        have hu_nF : ¬ Ft u := h23.elim (fun e => e ▸ nFt_z) (fun h => h.elim (fun e => e ▸ nFt_h4) (fun m => m.2.2.2.2.1))
        have hu_nh : u ≠ ht := h23.elim (fun e => e ▸ z_ne_ht) (fun h => h.elim (fun e => e ▸ ht_ne_h4) (fun m => m.2.2.2.2.2))
        rcases W_ex u v wu uv with wv | hd
        · by_cases x : R₄ v; · exact .inl x
          by_cases qz : v = D.z; · exact .inr (.inl qz)
          by_cases h4 : v = D.h₄; · exact .inr (.inr (.inl h4))
          by_cases h2 : v = ht; · exact .inr (.inr (.inr (.inr (.inl h2))))
          by_cases ft : Ft v
          · rcases exFt v u ft (G.symm uv) with fu | e | e
            · exact absurd fu hu_nF
            · exact absurd e hu_nh
            · exact absurd wu (e ▸ nW_allD4 wt wt_D4)
          · exact .inr (.inr (.inr (.inl ⟨wv, x, qz, h4, ft, h2⟩)))
        · rcases w_sp v hd with e | e | e | e
          · subst v; exact absurd uv (nwt_W u wu hu_nF hu_nh)
          · exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr e)))))))
      (fun u v wu _ uv => by
        rcases W_ex u v wu uv with wv | hd
        · by_cases x : R₄ v; · exact .inl x
          by_cases qz : v = D.z; · exact .inr (.inl qz)
          by_cases h4 : v = D.h₄; · exact .inr (.inr (.inl h4))
          by_cases h2 : v = ht; · exact .inr (.inr (.inr (.inr (.inl h2))))
          by_cases ft : Ft v; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ft))))))
          exact .inr (.inr (.inr (.inl ⟨wv, x, qz, h4, ft, h2⟩)))
        · rcases w_sp v hd with e | e | e | e
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr e))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl e))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl e)))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr e))))))))
  let c4_w1 := mk_B4 D.w₁ D.w₂ D.w₃ D.h₁ Far₁ (.refl D.O_h₁) (fun v hv => g₁.sub v (subU1 v (subF1 v hv).1))
    (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) (.inl rfl) D.dh₁₄.symm exF1 nw1_W (fun _ h => h)
  let c4_w2 := mk_B4 D.w₂ D.w₁ D.w₃ D.h₂ Far₂ D.j12 (fun v hv => D.j12.trans (g₂.sub v (subU2 v (subF2 v hv).1)))
    (.inr (.inl rfl)) (.inl rfl) (.inr (.inr (.inl rfl))) (.inr (.inl rfl)) D.dh₂₄.symm exF2 nw2_W
    (fun _ h => by rcases h with h | h | h | h <;> simp [h])
  let c4_w3 := mk_B4 D.w₃ D.w₁ D.w₂ D.h₃ Far₃ jh₃ (fun v hv => jh₃.trans (g₃.sub v (subU3 v (subF3 v hv).1)))
    (.inr (.inr (.inl rfl))) (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) D.dh₃₄.symm exF3 nw3_W
    (fun _ h => by rcases h with h | h | h | h <;> simp [h])
  refine GuardCode.run (ι := Fin 4) D.up zr4 fewZ4 x4W nrW (fun i => match i with
    | 0 => c4_w4 | 1 => c4_w1 | 2 => c4_w2 | 3 => c4_w3) ?_
  intro u v wu uv nwv
  have hd : D.AllD4 v := (W_ex u v wu uv).resolve_left nwv
  refine ⟨fun e => D.allD4_nr (e ▸ hd), ?_⟩
  rcases hd with rfl | rfl | rfl | rfl
  · refine ⟨1, ?_⟩
    change c4_w1.N < wo (c4_w1.k D.w₁) 2
    exact GuardCode.typeB_blocks rfl (fun h => nwv (.inr (.inr (.inl h.last.1))))
      D.dz₁.symm (fun e => by have := D.ch₄; rw [← e, D.f₁.door.2] at this; omega)
      (fun h => nwv h.1)
      (fun e => by have := D.f₁.hub; rw [← e, D.f₁.door.2] at this; omega)
      (fun h => h.elim D.dw₁₂ (fun h => h.elim D.dw₁₃ D.dw₁₄))
      (fun h => nwv (.inl (g₁.sub D.w₁ (subU1 D.w₁ (subF1 D.w₁ h).1))))
  · refine ⟨2, ?_⟩
    change c4_w2.N < wo (c4_w2.k D.w₂) 2
    exact GuardCode.typeB_blocks rfl (fun h => nwv (.inr (.inr (.inl h.last.1))))
      D.dz₂.symm (fun e => by have := D.ch₄; rw [← e, D.f₂.door.2] at this; omega)
      (fun h => nwv h.1)
      (fun e => by have := D.f₂.hub; rw [← e, D.f₂.door.2] at this; omega)
      (fun h => h.elim D.dw₁₂.symm (fun h => h.elim D.dw₂₃ D.dw₂₄))
      (fun h => nwv (.inl (D.j12.trans (g₂.sub D.w₂ (subU2 D.w₂ (subF2 D.w₂ h).1)))))
  · refine ⟨3, ?_⟩
    change c4_w3.N < wo (c4_w3.k D.w₃) 2
    exact GuardCode.typeB_blocks rfl (fun h => nwv (.inr (.inr (.inl h.last.1))))
      D.dz₃.symm (fun e => by have := D.ch₄; rw [← e, D.f₃.door.2] at this; omega)
      (fun h => nwv h.1)
      (fun e => by have := D.f₃.hub; rw [← e, D.f₃.door.2] at this; omega)
      (fun h => h.elim D.dw₁₃.symm (fun h => h.elim D.dw₂₃.symm D.dw₃₄))
      (fun h => nwv (.inl (jh₃.trans (g₃.sub D.w₃ (subU3 D.w₃ (subF3 D.w₃ h).1)))))
  · refine ⟨0, ?_⟩
    change c4_w4.N < wo (c4_w4.k D.w₄) 2
    exact GuardCode.typeA_blocks rfl (fun h => nwv h.1)
      (fun h => h.elim (fun e => by have := D.ch₄; rw [← e, D.door₄.2] at this; omega)
        (fun h => h.elim D.dw₁₄.symm (fun h => h.elim D.dw₂₄.symm D.dw₃₄.symm)))
      (fun h => nwv (.inr (.inr (.inl h.1.1))))

/-- **Complete closure of Shape `7B` (`FFFHs`):** always delivers `2` to `r`! -/
theorem delivers_two (D : FFFHs G r C) : Delivers G C r 2 := by
  classical
  by_cases jh₃ : D.K D.h₃
  · by_cases jh₄ : D.K D.h₄
    · exact D.case_7B4 jh₃ jh₄
    · exact D.case_7B3 jh₃ jh₄
  · by_cases jh₄ : D.K D.h₄
    · exact D.case_7B2 jh₃ jh₄
    · exact D.case_7B1 jh₃ jh₄

end FFFHs

/-! ## Section 3: Complete `7-FF` Canonical Dispatcher (`leafSix_seven`) -/

/-- **Complete closure of `7-FF` (`pairSum = 7`, `evenCount = 6`, `FillFree`):** always delivers `2` to `r`! -/
theorem leafSix_seven {C : Board V} (d : Within G r) (conn : IsKConnected G 2)
    (h7 : pairSum G C = 7) (root : C r = 0) (all : Priced G r C) (co : Costly G r C)
    (hev6 : evenCount G C = 6) (ff : FillFree G C) : Delivers G C r 2 := by
  classical
  apply Classical.byContradiction; intro fail
  have up : UpN G r := upN_of_priced all (by omega)
  have FC : Filled G r C C := Filled.start root co
  obtain ⟨q, H, can⟩ := hub_door_canon d (pile_shape d co ff)
  let hb : V → V := fun w => if h : ∃ x, 2 ≤ C x ∧ (q x).2 = w then (q (Classical.choose h)).1 else w
  have hub_eq : ∀ w x, 2 ≤ C x → (q x).2 = w → (q x).1 = hb w := fun w x cx xw => by
    have h : ∃ x, 2 ≤ C x ∧ (q x).2 = w := ⟨x, cx, xw⟩
    have cs := Classical.choose_spec h
    simp only [hb, dif_pos h]
    exact H.same co cx cs.1 (xw.trans cs.2.symm)
  have full_of : ∀ w, Fu G C q w → FullAt G r C (fun v => 2 * load C q w v) (hb w) w := fun w fw => by
    obtain ⟨x, hx⟩ := some_site (G := G) (U := load C q w) (by show 1 ≤ mass G (load C q w); rw [fw]; omega)
    obtain ⟨xw, cx⟩ := load_at hx
    rw [← hub_eq w x cx xw]; exact H.full_at co fw cx xw
  -- By `Stage.none (k := 0)`, two distinct full doors MUST have joined hubs!
  have exists_joined : ∃ a b, Fu G C q a ∧ Fu G C q b ∧ a ≠ b ∧ Comp G C (hb a) (hb b) := by
    apply Classical.byContradiction; intro no
    have s : Stage G r C q hb := ⟨all, root, ff.1, fail, H, can, H.few co, full_of, fun w x _ => hub_eq w x,
      fun a b fa fb ne comp => no ⟨a, b, fa, fb, ne, comp⟩⟩
    have he := even_empty (G := G) root ff.1
    exact s.none (k := 0) (by omega) (by omega) (by omega) conn d
  obtain ⟨a, b, fa, fb, ab_ne, comp_ab⟩ := exists_joined
  have comp_to_join : ∀ {u t : V}, Comp G C u t → Join G (fun x => C x % 2 = 1) u t := by
    intro u t hc
    induction hc with
    | @refl u hx => exact .refl (by have := ff.1 u; omega)
    | @step u v _ hx xy _ ih => exact ((Join.refl (by have := ff.1 u; omega)).tail xy ih.first).trans ih
  have j_ab : Join G (fun x => C x % 2 = 1) (hb a) (hb b) := comp_to_join comp_ab
  -- Extract the 5 non-root empty sites `{w₁, w₂, w₃, w₄, w₅}`!
  have he5 : sites G (fun v => v ≠ r ∧ C v = 0) = 5 := by have := even_empty (G := G) root ff.1; omega
  have a_empty : a ≠ r ∧ C a = 0 := by
    have f := full_of a fa; exact ⟨fun e => G.irrefl _ (e ▸ f.door.1), f.door.2⟩
  have b_empty : b ≠ r ∧ C b = 0 := by
    have f := full_of b fb; exact ⟨fun e => G.irrefl _ (e ▸ f.door.1), f.door.2⟩
  have hdrop1 := sites_drop (G := G) (p := fun v => v ≠ r ∧ C v = 0) a_empty
  have hdrop2 := sites_drop (G := G) (p := fun v => (v ≠ r ∧ C v = 0) ∧ v ≠ a) ⟨b_empty, ab_ne.symm⟩
  -- Extract the remaining 3 non-root empty sites `u₁, u₂, u₃`!
  let Rem : V → Prop := fun v => ((v ≠ r ∧ C v = 0) ∧ v ≠ a) ∧ v ≠ b
  have hrem3 : sites G Rem = 3 := by dsimp only [Rem]; omega
  obtain ⟨u₁, hu1⟩ := site_of (G := G) (p := Rem) (by omega)
  have hd3 := sites_drop (G := G) (p := Rem) hu1
  obtain ⟨u₂, hu2⟩ := site_of (G := G) (p := fun v => Rem v ∧ v ≠ u₁) (by omega)
  have hd4 := sites_drop (G := G) (p := fun v => Rem v ∧ v ≠ u₁) hu2
  obtain ⟨u₃, hu3⟩ := site_of (G := G) (p := fun v => (Rem v ∧ v ≠ u₁) ∧ v ≠ u₂) (by omega)
  have hd5 := sites_drop (G := G) (p := fun v => (Rem v ∧ v ≠ u₁) ∧ v ≠ u₂) hu3
  have only5 : ∀ v, C v = 0 → v = r ∨ v = a ∨ v = b ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ := fun v cv => by
    by_cases vr : v = r; · exact .inl vr
    by_cases va : v = a; · exact .inr (.inl va)
    by_cases vb : v = b; · exact .inr (.inr (.inl vb))
    by_cases v1 : v = u₁; · exact .inr (.inr (.inr (.inl v1)))
    by_cases v2 : v = u₂; · exact .inr (.inr (.inr (.inr (.inl v2))))
    by_cases v3 : v = u₃; · exact .inr (.inr (.inr (.inr (.inr v3))))
    exfalso
    have h6 := sites_drop (G := G) (p := fun x => ((Rem x ∧ x ≠ u₁) ∧ x ≠ u₂) ∧ x ≠ u₃)
      (a := v) ⟨⟨⟨⟨⟨⟨vr, cv⟩, va⟩, vb⟩, v1⟩, v2⟩, v3⟩
    omega
  -- Partition `pairSum = 7` across `{a, b, u₁, u₂, u₃}`!
  have sum5 : mass G (load C q a) + mass G (load C q b) + mass G (load C q u₁) +
      mass G (load C q u₂) + mass G (load C q u₃) = 7 := by
    have eq_ps : total G.verts (fun x => C x / 2) =
        total G.verts (fun x => load C q a x + load C q b x + load C q u₁ x + load C q u₂ x + load C q u₃ x) := by
      refine total_congr fun x _ => ?_
      by_cases cx : 2 ≤ C x
      · obtain ⟨_, _, _, dr, cd⟩ := H.pick x cx
        have qnr : (q x).2 ≠ r := fun e => G.irrefl _ (e ▸ dr)
        rcases only5 (q x).2 cd with e | e | e | e | e | e
        · exact absurd e qnr
        · simp [load, e, ab_ne, hu1.1.2.symm, hu2.1.1.2.symm, hu3.1.1.1.2.symm]
        · simp [load, e, ab_ne.symm, hu1.2.symm, hu2.1.2.symm, hu3.1.1.2.symm]
        · simp [load, e, hu1.1.2, hu1.2, hu2.2.symm, hu3.1.2.symm]
        · simp [load, e, hu2.1.1.2, hu2.1.2, hu2.2, hu3.2.symm]
        · simp [load, e, hu3.1.1.1.2, hu3.1.1.2, hu3.1.2, hu3.2]
      · have z : C x / 2 = 0 := by omega
        simp [load, z]
    unfold mass; rw [← total_add, ← total_add, ← total_add, ← total_add, ← eq_ps]; exact h7
  have hma : mass G (load C q a) = 2 := fa
  have hmb : mass G (load C q b) = 2 := fb
  have hm1 : mass G (load C q u₁) ≤ 2 := H.few co u₁
  have hm2 : mass G (load C q u₂) ≤ 2 := H.few co u₂
  have hm3 : mass G (load C q u₃) ≤ 2 := H.few co u₃
  -- Extract half-group witness for any door `w` with `mass G (load C q w) = 1`:
  have half_of : ∀ w, mass G (load C q w) = 1 →
      ∃ x, 2 ≤ C x ∧ (q x).2 = w ∧ (q x).1 = hb w ∧
        G.adj x (hb w) ∧ C (hb w) = 1 ∧ G.adj (hb w) w ∧ Exit G r C w ∧
        ∀ v, single x 2 v = 2 * load C q w v := fun w hw1 => by
    obtain ⟨x, hx⟩ := some_site (G := G) (U := load C q w) (by omega)
    obtain ⟨xw, cx⟩ := load_at hx
    have hqx : load C q w x = 1 := by
      have le1 : load C q w x ≤ mass G (load C q w) := le_total_of_mem (G.complete x)
      omega
    have hq_other : ∀ v, v ≠ x → load C q w v = 0 := fun v vx => by
      apply Classical.byContradiction; intro nz
      have hge := total_le_total (xs := G.verts)
        (f := fun y => (if y = x then 1 else 0) + (if y = v then 1 else 0)) (g := load C q w) (fun y _ => by
          by_cases yx : y = x
          · subst y; simp [vx.symm]; omega
          · by_cases yv : y = v
            · subst y; simp [yx]; omega
            · simp [yx, yv])
      rw [total_add, total_ite_eq G.nodup (G.complete x), total_ite_eq G.nodup (G.complete v)] at hge
      unfold mass at hw1; omega
    have h1 := H.pick x cx
    have hhb := hub_eq w x cx xw
    refine ⟨x, cx, xw, hhb, hhb ▸ h1.1, hhb ▸ h1.2.1, hhb ▸ xw ▸ h1.2.2.1, xw ▸ h1.2.2.2, fun v => ?_⟩
    by_cases vx : v = x
    · subst v; simp [single, hqx]
    · simp [single, vx, hq_other v vx]
  have hcover_5 : ∀ (w₁ w₂ w₃ w₄ w₅ : V),
      w₁ ≠ w₂ → w₁ ≠ w₃ → w₁ ≠ w₄ → w₁ ≠ w₅ → w₂ ≠ w₃ → w₂ ≠ w₄ → w₂ ≠ w₅ →
      w₃ ≠ w₄ → w₃ ≠ w₅ → w₄ ≠ w₅ →
      ∀ v, onSet (fun x => C x % 2 = 1) v + 2 * load C q w₁ v + 2 * load C q w₂ v +
        2 * load C q w₃ v + 2 * load C q w₄ v + 2 * load C q w₅ v ≤ C v := by
    intro w₁ w₂ w₃ w₄ w₅ d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 v
    have h1 : ∀ w, load C q w v = if (q v).2 = w then C v / 2 else 0 := fun w => by
      unfold load; by_cases h : (q v).2 = w <;> by_cases h2 : 2 ≤ C v <;> simp [h, h2] <;> omega
    simp only [h1, onSet]
    by_cases e1 : (q v).2 = w₁
    · simp only [e1, if_true, if_neg d12, if_neg d13, if_neg d14, if_neg d15]; split <;> omega
    · by_cases e2 : (q v).2 = w₂
      · simp only [e2, if_true, if_neg d12.symm, if_neg d23, if_neg d24, if_neg d25]; split <;> omega
      · by_cases e3 : (q v).2 = w₃
        · simp only [e3, if_true, if_neg d13.symm, if_neg d23.symm, if_neg d34, if_neg d35]; split <;> omega
        · by_cases e4 : (q v).2 = w₄
          · simp only [e4, if_true, if_neg d14.symm, if_neg d24.symm, if_neg d34.symm, if_neg d45]; split <;> omega
          · by_cases e5 : (q v).2 = w₅
            · simp only [e5, if_true, if_neg d15.symm, if_neg d25.symm, if_neg d35.symm, if_neg d45.symm]; split <;> omega
            · simp only [if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5]; split <;> omega
  -- Helper: distinct loaded doors have distinct hubs, and `hub_not_adj_r` / `hub_not_adj_other_door`!
  have hub_ne : ∀ {w w' x x' : V}, 2 ≤ C x → (q x).2 = w → 2 ≤ C x' → (q x').2 = w' → w ≠ w' → hb w ≠ hb w' := by
    intro w w' x x' cx xw cx' xw' ww' e
    exact ww' (xw.symm.trans (can x x' cx cx' ((hub_eq w x cx xw).trans (e.trans (hub_eq w' x' cx' xw').symm)) |>.trans xw'))
  have hub_nw : ∀ {w w' x x' : V}, 2 ≤ C x → (q x).2 = w → 2 ≤ C x' → (q x').2 = w' → w ≠ w' → ¬ G.adj (hb w) w' := by
    intro w w' x x' cx xw cx' xw' ww'
    have h1 := H.pick x cx; have h2 := H.pick x' cx'
    have e1 := hub_eq w x cx xw; have e2 := hub_eq w' x' cx' xw'
    have hh : hb w ≠ hb w' := hub_ne cx xw cx' xw' ww'
    have xx' : x ≠ x' := fun e => ww' (xw.symm.trans (e ▸ xw'))
    exact FC.hub_not_adj_other_door cx (e1 ▸ h1.1) (e1 ▸ h1.2.1) cx' (e2 ▸ h2.1) (e2 ▸ h2.2.1)
      (e2 ▸ xw' ▸ h2.2.2.1) (xw' ▸ h2.2.2.2.1) hh xx'
  have hub_nr : ∀ {w x : V}, 2 ≤ C x → (q x).2 = w → ¬ G.adj (hb w) r := by
    intro w x cx xw
    have h1 := H.pick x cx; have e1 := hub_eq w x cx xw
    exact FC.hub_not_adj_r cx (e1 ▸ h1.1) (by rw [← e1]; omega)
  obtain ⟨xa, hxa⟩ := some_site (G := G) (U := load C q a) (by omega)
  obtain ⟨xaw, cxa⟩ := load_at hxa
  obtain ⟨xb, hxb⟩ := some_site (G := G) (U := load C q b) (by omega)
  obtain ⟨xbw, cxb⟩ := load_at hxb
  -- Helper for Shape `7B` (`FFFHs`) given `(c_full, c_half, z_empty)` a permutation of `(u₁, u₂, u₃)`!
  have close_7B : ∀ (w₃ w₄ z : V),
      mass G (load C q w₃) = 2 → mass G (load C q w₄) = 1 → mass G (load C q z) = 0 →
      C z = 0 → z ≠ r →
      a ≠ w₃ → a ≠ w₄ → b ≠ w₃ → b ≠ w₄ → w₃ ≠ w₄ →
      z ≠ a → z ≠ b → z ≠ w₃ → z ≠ w₄ →
      (∀ v, C v = 0 → v = r ∨ v = a ∨ v = b ∨ v = w₃ ∨ v = w₄ ∨ v = z) → False := by
    intro w₃ w₄ z m3 m4 m5 cz zr da3 da4 db3 db4 d34 dza dzb dz3 dz4 oz5
    obtain ⟨xc, hxc⟩ := some_site (G := G) (U := load C q w₃) (by omega)
    obtain ⟨xcw, cxc⟩ := load_at hxc
    obtain ⟨x₄, cx4, x4w, x4h, x4h4, ch4, h4w4, door4, hx4_eq⟩ := half_of w₄ m4
    have hload_z : ∀ v, load C q z v = 0 := fun v => by
      have := le_total_of_mem (f := load C q z) (G.complete v); unfold mass at m5; omega
    have hcov : ∀ v, onSet (fun x => C x % 2 = 1) v + (2 * load C q a v) + (2 * load C q b v) +
        (2 * load C q w₃ v) + single x₄ 2 v ≤ C v := fun v => by
      have h5 := hcover_5 a b w₃ w₄ z ab_ne da3 da4 dza.symm db3 db4 dzb.symm d34 dz3.symm dz4.symm v
      rw [← hx4_eq v, hload_z v] at h5; omega
    exact fail (FFFHs.delivers_two ⟨up, conn, root, all, co, h7, hev6, ff,
      a, b, w₃, w₄, z, hb a, hb b, hb w₃, hb w₄,
      fun v => 2 * load C q a v, fun v => 2 * load C q b v, fun v => 2 * load C q w₃ v, x₄,
      full_of a fa, full_of b fb, full_of w₃ m3, x4h4, h4w4, ch4, door4, cz, zr,
      ab_ne, da3, da4, db3, db4, d34, dza, dzb, dz3, dz4,
      hub_ne cxa xaw cxb xbw ab_ne, hub_ne cxa xaw cxc xcw da3, hub_ne cxa xaw cx4 x4w da4,
      hub_ne cxb xbw cxc xcw db3, hub_ne cxb xbw cx4 x4w db4, hub_ne cxc xcw cx4 x4w d34,
      hub_nr cxa xaw, hub_nr cxb xbw, hub_nr cxc xcw, hub_nr cx4 x4w,
      fun w hw => hw.elim (fun e => e ▸ hub_nw cxa xaw cxb xbw ab_ne) (fun hw => hw.elim
        (fun e => e ▸ hub_nw cxa xaw cxc xcw da3) (fun e => e ▸ hub_nw cxa xaw cx4 x4w da4)),
      fun w hw => hw.elim (fun e => e ▸ hub_nw cxb xbw cxa xaw ab_ne.symm) (fun hw => hw.elim
        (fun e => e ▸ hub_nw cxb xbw cxc xcw db3) (fun e => e ▸ hub_nw cxb xbw cx4 x4w db4)),
      fun w hw => hw.elim (fun e => e ▸ hub_nw cxc xcw cxa xaw da3.symm) (fun hw => hw.elim
        (fun e => e ▸ hub_nw cxc xcw cxb xbw db3.symm) (fun e => e ▸ hub_nw cxc xcw cx4 x4w d34)),
      fun w hw => hw.elim (fun e => e ▸ hub_nw cx4 x4w cxa xaw da4.symm) (fun hw => hw.elim
        (fun e => e ▸ hub_nw cx4 x4w cxb xbw db4.symm) (fun e => e ▸ hub_nw cx4 x4w cxc xcw d34.symm)),
      oz5, hcov,
      by simp [load, x4w, da4.symm], by simp [load, x4w, db4.symm], by simp [load, x4w, d34.symm], j_ab⟩)
  -- Split on the partition of `m₁ + m₂ + m₃ = 3` (`m_i ≤ 2`)!
  by_cases c1 : mass G (load C q u₁) = 2
  · by_cases c2 : mass G (load C q u₂) = 1
    · exact close_7B u₁ u₂ u₃ c1 c2 (by omega) hu3.1.1.1.1.2 hu3.1.1.1.1.1
        hu1.1.2.symm hu2.1.1.2.symm hu1.2.symm hu2.1.2.symm hu2.2.symm
        hu3.1.1.1.2 hu3.1.1.2 hu3.1.2 hu3.2 only5
    · exact close_7B u₁ u₃ u₂ c1 (by omega) (by omega) hu2.1.1.1.2 hu2.1.1.1.1
        hu1.1.2.symm hu3.1.1.1.2.symm hu1.2.symm hu3.1.1.2.symm hu3.1.2.symm
        hu2.1.1.2 hu2.1.2 hu2.2 hu3.2.symm fun v hv => by rcases only5 v hv with h | h | h | h | h | h <;> simp [h]
  by_cases c2 : mass G (load C q u₂) = 2
  · by_cases c1' : mass G (load C q u₁) = 1
    · exact close_7B u₂ u₁ u₃ c2 c1' (by omega) hu3.1.1.1.1.2 hu3.1.1.1.1.1
        hu2.1.1.2.symm hu1.1.2.symm hu2.1.2.symm hu1.2.symm hu2.2
        hu3.1.1.1.2 hu3.1.1.2 hu3.2 hu3.1.2 fun v hv => by rcases only5 v hv with h | h | h | h | h | h <;> simp [h]
    · exact close_7B u₂ u₃ u₁ c2 (by omega) (by omega) hu1.1.1.2 hu1.1.1.1
        hu2.1.1.2.symm hu3.1.1.1.2.symm hu2.1.2.symm hu3.1.1.2.symm hu3.2.symm
        hu1.1.2 hu1.2 hu2.2.symm hu3.1.2.symm fun v hv => by rcases only5 v hv with h | h | h | h | h | h <;> simp [h]
  by_cases c3 : mass G (load C q u₃) = 2
  · by_cases c1' : mass G (load C q u₁) = 1
    · exact close_7B u₃ u₁ u₂ c3 c1' (by omega) hu2.1.1.1.2 hu2.1.1.1.1
        hu3.1.1.1.2.symm hu1.1.2.symm hu3.1.1.2.symm hu1.2.symm hu3.1.2
        hu2.1.1.2 hu2.1.2 hu3.2.symm hu2.2 fun v hv => by rcases only5 v hv with h | h | h | h | h | h <;> simp [h]
    · exact close_7B u₃ u₂ u₁ c3 (by omega) (by omega) hu1.1.1.2 hu1.1.1.1
        hu3.1.1.1.2.symm hu2.1.1.2.symm hu3.1.1.2.symm hu2.1.2.symm hu3.2
        hu1.1.2 hu1.2 hu3.1.2.symm hu2.2.symm fun v hv => by rcases only5 v hv with h | h | h | h | h | h <;> simp [h]
  -- Otherwise `m₁ = m₂ = m₃ = 1` → Shape `7A` (`FFHHH`)!
  obtain ⟨x₃, cx3, x3w, _, x3h3, ch3, h3w3, door3, hx3_eq⟩ := half_of u₁ (by omega)
  obtain ⟨x₄, cx4, x4w, _, x4h4, ch4, h4w4, door4, hx4_eq⟩ := half_of u₂ (by omega)
  obtain ⟨x₅, cx5, x5w, _, x5h5, ch5, h5w5, door5, hx5_eq⟩ := half_of u₃ (by omega)
  have hcovA : ∀ v, onSet (fun x => C x % 2 = 1) v + (2 * load C q a v) + (2 * load C q b v) +
      single x₃ 2 v + single x₄ 2 v + single x₅ 2 v ≤ C v := fun v => by
    have h5 := hcover_5 a b u₁ u₂ u₃ ab_ne hu1.1.2.symm hu2.1.1.2.symm hu3.1.1.1.2.symm
      hu1.2.symm hu2.1.2.symm hu3.1.1.2.symm hu2.2.symm hu3.1.2.symm hu3.2.symm v
    rw [hx3_eq v, hx4_eq v, hx5_eq v]; exact h5
  exact fail (FFHHH.delivers_two ⟨up, conn, root, all, co, h7, hev6, ff,
    a, b, u₁, u₂, u₃, hb a, hb b, hb u₁, hb u₂, hb u₃,
    fun v => 2 * load C q a v, fun v => 2 * load C q b v, x₃, x₄, x₅,
    full_of a fa, full_of b fb, x3h3, h3w3, ch3, door3, x4h4, h4w4, ch4, door4, x5h5, h5w5, ch5, door5,
    ab_ne, hu1.1.2.symm, hu2.1.1.2.symm, hu3.1.1.1.2.symm,
    hu1.2.symm, hu2.1.2.symm, hu3.1.1.2.symm, hu2.2.symm, hu3.1.2.symm, hu3.2.symm,
    hub_ne cxa xaw cxb xbw ab_ne, hub_ne cxa xaw cx3 x3w hu1.1.2.symm, hub_ne cxa xaw cx4 x4w hu2.1.1.2.symm,
    hub_ne cxa xaw cx5 x5w hu3.1.1.1.2.symm, hub_ne cxb xbw cx3 x3w hu1.2.symm,
    hub_ne cxb xbw cx4 x4w hu2.1.2.symm, hub_ne cxb xbw cx5 x5w hu3.1.1.2.symm,
    hub_ne cx3 x3w cx4 x4w hu2.2.symm, hub_ne cx3 x3w cx5 x5w hu3.1.2.symm, hub_ne cx4 x4w cx5 x5w hu3.2.symm,
    fun e => hu2.2.symm (x3w.symm.trans (e ▸ x4w)), fun e => hu3.1.2.symm (x3w.symm.trans (e ▸ x5w)),
    fun e => hu3.2.symm (x4w.symm.trans (e ▸ x5w)),
    hub_nr cxa xaw, hub_nr cxb xbw,
    fun w hw => hw.elim (fun e => e ▸ hub_nw cxa xaw cxb xbw ab_ne) (fun hw => hw.elim
      (fun e => e ▸ hub_nw cxa xaw cx3 x3w hu1.1.2.symm) (fun hw => hw.elim
        (fun e => e ▸ hub_nw cxa xaw cx4 x4w hu2.1.1.2.symm) (fun e => e ▸ hub_nw cxa xaw cx5 x5w hu3.1.1.1.2.symm))),
    fun w hw => hw.elim (fun e => e ▸ hub_nw cxb xbw cxa xaw ab_ne.symm) (fun hw => hw.elim
      (fun e => e ▸ hub_nw cxb xbw cx3 x3w hu1.2.symm) (fun hw => hw.elim
        (fun e => e ▸ hub_nw cxb xbw cx4 x4w hu2.1.2.symm) (fun e => e ▸ hub_nw cxb xbw cx5 x5w hu3.1.1.2.symm))),
    only5, hcovA, j_ab⟩)

end Seven
#print axioms Seven.FFFHs.case_7B3
#print axioms Seven.FFFHs.delivers_two
#print axioms Seven.leafSix_seven