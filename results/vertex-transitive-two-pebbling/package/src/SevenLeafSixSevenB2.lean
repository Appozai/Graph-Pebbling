import SevenLeafSixSevenB1

/-! # Closure of Shape `7B` (`FFFHs`), Part 2: Shared `K23` Cut Engine + Case `7B-4` (`h₃, h₄ ∈ K`)

    Provides the reusable `(R, c)` cut-maximality toolkit (`out_wins_one_K23`, `max_cut_delivers_K23`,
    `close_w2_or_w3_K23`, `close_c2_target_K23`, `close_L2_K23`) shared by `case_7B4` and `case_7B3`,
    and proves `FFFHs.case_7B4` (`K h₃ ∧ K h₄`, all 4 hubs in `K`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

namespace FFFHs
variable {C : Board V}

theorem sP₃_K (D : FFFHs G r C) (jh₃ : D.K D.h₃) : ∀ v, 1 ≤ D.P₃ v → D.K v := fun v hv =>
  jh₃.tail (G.symm (D.f₃.near v hv)) (by have := D.f₃.le v; have := D.ff.1 v; simp [O]; omega)

/-! ## Section 1: Shared `K23` Cut Engine (reused by `case_7B4` and `case_7B3`) -/

/-- Any cut `(R, c)` in `K` missing `r, w₂, w₃` has `onSet (K \ R) ⊞ P₂ ⊞ P₃ → r (1)`. -/
theorem out_wins_one_K23 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R : V → Prop} {c : V}
    (exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c)
    (no2 : ∀ u, R u → ¬ G.adj u D.w₂) (no3 : ∀ u, R u → ¬ G.adj u D.w₃) :
    Can G (onSet (fun v => D.K v ∧ ¬ R v) ⊞ D.P₂ ⊞ D.P₃) (single r 1) := by
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  have h2_out : K_out D.h₂ := ⟨D.K_h₂, fun h => no2 D.h₂ h D.f₂.hw⟩
  have h3_out : K_out D.h₃ := ⟨jh₃, fun h => no3 D.h₃ h D.f₃.hw⟩
  have hconn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn exitK ha.1 ha.2 hb.1 hb.2
  by_cases h2c : D.h₂ = c
  · have h3c : D.h₃ ≠ c := fun e => D.dh₂₃ (h2c.trans e.symm)
    obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D.f₃
    have x3_out : K_out x₃ := ⟨D.sP₃_K jh₃ x₃ (by omega), fun hu => h3c (exitK x₃ D.h₃ hu x₃h₃ jh₃ h3_out.2)⟩
    exact (LeafFiveProof.full_win_with_extra D.f₂ (hconn x₃ D.h₂ x3_out h2_out)).more fun v => by
      dsimp only [K_out]
      by_cases e : v = x₃
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
    have x2_out : K_out x₂ := ⟨D.sP₂_K x₂ (by omega), fun hu => h2c (exitK x₂ D.h₂ hu x₂h₂ D.K_h₂ h2_out.2)⟩
    exact (LeafFiveProof.full_win_with_extra D.f₃ (hconn x₂ D.h₃ x2_out h3_out)).more fun v => by
      dsimp only [K_out]
      by_cases e : v = x₂
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]

/-- **Maximality delivery for `K23`:** if no non-empty single-shell `R' ⊆ K \ R` containing `c`
    misses `r, w₂, w₃`, then `single c 4 ⊞ onSet (K \ (R ∪ {c})) ⊞ P₂ ⊞ P₃` delivers `2` to `r`! -/
theorem max_cut_delivers_K23 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R : V → Prop} {c : V}
    (cK : D.K c) (nc : ¬ R c)
    (exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c)
    (no2 : ∀ u, R u → ¬ G.adj u D.w₂) (no3 : ∀ u, R u → ¬ G.adj u D.w₃)
    (hbig : ∀ (R' : V → Prop) (c' : V),
      (∀ v, R' v → D.K v ∧ ¬ R v) → R' c → (D.K c' ∧ ¬ R c') → ¬ R' c' →
      (∀ u v, R' u → G.adj u v → (D.K v ∧ ¬ R v) → ¬ R' v → v = c') →
      (∀ u, R' u → ¬ G.adj u r) → (∀ u, R' u → ¬ G.adj u D.w₂) → (∀ u, R' u → ¬ G.adj u D.w₃) → False) :
    Delivers G (single c 4 ⊞ onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) ⊞ D.P₂ ⊞ D.P₃) r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let Pass : V → Prop := fun v => K_out v ∧ v ≠ c
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₂ ∨ v = D.w₃
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := single c 2
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn exitK ha.1 ha.2 hb.1 hb.2
  have nc_sink : ¬ Sink c := fun hs => by
    have oc := cK.last
    rcases hs with rfl | rfl | rfl
    · simp [O, D.root] at oc
    · have := D.f₂.door.2; unfold O at oc; omega
    · have := D.f₃.door.2; unfold O at oc; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have vc : v ≠ c := fun e => nc_sink (e ▸ hs)
    simp [sup, single, vc]
  rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨Rm, hR0, hcut⟩
  · have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₂ ∨ v = D.w₃ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₂ ∨ v = D.w₃ <;> simp [Sink, h]).trans mhit
    refine LeafFiveProof.flow2_wins D.f₂ D.f₃ D.dw₂₃ D.dh₂₃ D.root sup Pass (fun v => ?_) m madj mstop mhit' mcap mbal
    by_cases vc : v = c
    · subst vc; simp [addBoard, onSet, sup, single, Pass, K_out]
    · by_cases hp : Pass v
      · simp only [addBoard, onSet, sup, single, if_neg vc, if_pos hp]
        have hp' : D.K v ∧ ¬ R v ∧ v ≠ c := ⟨hp.1.1, hp.1.2, hp.2⟩
        rw [if_pos hp']; omega
      · simp only [addBoard, onSet, sup, single, if_neg vc, if_neg hp]; omega
  · exfalso
    have cR : Rm c := by
      apply Classical.byContradiction; intro hnc
      have h1 := le_total_of_mem (f := fun v => if ¬ Rm v then sup v else 0) (G.complete c)
      have h2 : (if ¬ Rm c then sup c else 0) = 2 := by simp [hnc, sup, single]
      omega
    let R' : V → Prop := fun v => Rm v ∧ K_out v
    have cR' : R' c := ⟨cR, cK, nc⟩
    have cutR' : sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) +
        (if ∃ u, R' u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, R' u ∧ G.adj u D.w₂ then 1 else 0) +
        (if ∃ u, R' u ∧ G.adj u D.w₃ then 1 else 0) ≤ 1 := by
      have eq_lhs : sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) +
          (if ∃ u, R' u ∧ G.adj u r then 2 else 0) +
          (if ∃ u, R' u ∧ G.adj u D.w₂ then 1 else 0) +
          (if ∃ u, R' u ∧ G.adj u D.w₃ then 1 else 0) =
          total G.verts (fun w =>
            (if ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, R' u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, R' u ∧ G.adj u D.w₂ then 1 else 0) else 0) +
            (if w = D.w₃ then (if ∃ u, R' u ∧ G.adj u D.w₃ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_add,
          total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₂),
          total_ite_eq G.nodup (G.complete D.w₃)]
        unfold sites; congr 3
        exact total_congr fun w _ => by by_cases h : ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w <;> simp [h]
      have le_cut : total G.verts (fun w =>
            (if ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, R' u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, R' u ∧ G.adj u D.w₂ then 1 else 0) else 0) +
            (if w = D.w₃ then (if ∃ u, R' u ∧ G.adj u D.w₃ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        have nr_K : ¬ K_out r := fun k => by have := k.1.last; simp [O, D.root] at this
        have nw2_K : ¬ K_out D.w₂ := fun k => by have := k.1.last; have := D.f₂.door.2; unfold O at this; omega
        have nw3_K : ¬ K_out D.w₃ := fun k => by have := k.1.last; have := D.f₃.door.2; unfold O at this; omega
        by_cases wr : w = r
        · subst w; have hnr : ¬ Rm r := fun hr => hR0 r hr (.inl rfl)
          simp only [nr_K, D.w_ne_r.2.1.symm, D.w_ne_r.2.2.1.symm, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ u, R' u ∧ G.adj u r
          · obtain ⟨u, hu, ur⟩ := ex
            have h1 : ∃ u, R' u ∧ G.adj u r := ⟨u, hu, ur⟩
            have h2 : ¬ Rm r ∧ ∃ u, Rm u ∧ G.adj u r := ⟨hnr, u, hu.1, ur⟩
            have hs : Sink r := .inl rfl
            simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_pos rfl]; omega
          · simp only [if_neg ex]; omega
        · by_cases ww2 : w = D.w₂
          · subst w; have hnw : ¬ Rm D.w₂ := fun hr => hR0 D.w₂ hr (.inr (.inl rfl))
            simp only [nw2_K, D.w_ne_r.2.1, D.dw₂₃, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, R' u ∧ G.adj u D.w₂
            · obtain ⟨u, hu, uw⟩ := ex
              have h1 : ∃ u, R' u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩
              have h2 : ¬ Rm D.w₂ ∧ ∃ u, Rm u ∧ G.adj u D.w₂ := ⟨hnw, u, hu.1, uw⟩
              have hs : Sink D.w₂ := .inr (.inl rfl)
              simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww3 : w = D.w₃
            · subst w; have hnw : ¬ Rm D.w₃ := fun hr => hR0 D.w₃ hr (.inr (.inr rfl))
              simp only [nw3_K, D.w_ne_r.2.2.1, D.dw₂₃.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, R' u ∧ G.adj u D.w₃
              · obtain ⟨u, hu, uw⟩ := ex
                have h1 : ∃ u, R' u ∧ G.adj u D.w₃ := ⟨u, hu, uw⟩
                have h2 : ¬ Rm D.w₃ ∧ ∃ u, Rm u ∧ G.adj u D.w₃ := ⟨hnw, u, hu.1, uw⟩
                have hs : Sink D.w₃ := .inr (.inr rfl)
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.2.1]; omega
              · simp only [if_neg ex]; omega
            · simp only [wr, ww2, ww3, if_false]
              by_cases hw : ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w
              · obtain ⟨nr'w, kw, u, hu, uw⟩ := hw
                have h1 : ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w := ⟨nr'w, kw, u, hu, uw⟩
                have nrw : ¬ Rm w := fun hr => nr'w ⟨hr, kw⟩
                have wne : w ≠ c := fun e => nrw (e ▸ cR)
                have h2 : ¬ Rm w ∧ ∃ u, Rm u ∧ G.adj u w := ⟨nrw, u, hu.1, uw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww2 ww3)
                have hp : Pass w := ⟨kw, wne⟩
                simp only [if_pos h1, if_pos h2, if_neg ns, if_pos hp]; omega
              · simp only [if_neg hw]; omega
      omega
    have h2_nR : ¬ R D.h₂ := fun h => no2 D.h₂ h D.f₂.hw
    have h3_nR : ¬ R D.h₃ := fun h => no3 D.h₃ h D.f₃.hw
    have not_both : ¬ (R' D.h₂ ∧ R' D.h₃) := fun ⟨a, b⟩ => by
      have t2 : ∃ u, R' u ∧ G.adj u D.w₂ := ⟨D.h₂, a, D.f₂.hw⟩
      have t3 : ∃ u, R' u ∧ G.adj u D.w₃ := ⟨D.h₃, b, D.f₃.hw⟩
      rw [if_pos t2, if_pos t3] at cutR'; omega
    obtain ⟨y, hyK, nyR'⟩ : ∃ y, K_out y ∧ ¬ R' y := by
      by_cases h2 : R' D.h₂
      · exact ⟨D.h₃, ⟨jh₃, h3_nR⟩, fun h3 => not_both ⟨h2, h3⟩⟩
      · exact ⟨D.h₂, ⟨D.K_h₂, h2_nR⟩, h2⟩
    obtain ⟨u₀, c', _, u0R', c'out, nc'R', u0c'⟩ := (hKout_conn c y ⟨cK, nc⟩ hyK).cross cR' nyR'
    have c'_bd : ¬ R' c' ∧ K_out c' ∧ ∃ u, R' u ∧ G.adj u c' := ⟨nc'R', c'out, u₀, u0R', u0c'⟩
    have bd1 : 1 ≤ sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) := by
      have := sites_drop (G := G) (p := fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) c'_bd; omega
    refine hbig R' c' (fun _ h => h.2) cR' c'out nc'R' ?_ ?_ ?_ ?_
    · intro u v hu uv kv nv
      apply Classical.byContradiction; intro vc
      have h1 := sites_drop (G := G) (p := fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) c'_bd
      have h2 := sites_drop (G := G)
        (p := fun w => (¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) ∧ w ≠ c') (a := v) ⟨⟨nv, kv, u, hu, uv⟩, vc⟩
      omega
    · intro u hu ur; have h : ∃ u, R' u ∧ G.adj u r := ⟨u, hu, ur⟩; rw [if_pos h] at cutR'; omega
    · intro u hu uw; have h : ∃ u, R' u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩; rw [if_pos h] at cutR'; omega
    · intro u hu uw; have h : ∃ u, R' u ∧ G.adj u D.w₃ := ⟨u, hu, uw⟩; rw [if_pos h] at cutR'; omega

/-- **Door-2/3 neutral helper for `K23`:** if `A_in → single c 2 ⊞ single w₂ 1` with `A_in` disjoint from
    `K_rest := K \ (R ∪ {c})`, delivers `2` to `r` via `P₂` neutral + `single c 2 → P₃`! -/
theorem close_w2_K23 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R : V → Prop} {c : V} {A_in : Board V}
    (cK : D.K c) (nc : ¬ R c)
    (exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c)
    (no2 : ∀ u, R u → ¬ G.adj u D.w₂) (no3 : ∀ u, R u → ¬ G.adj u D.w₃)
    (hAcw : Can G A_in (single c 2 ⊞ single D.w₂ 1))
    (hcov : ∀ v, A_in v + onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₃ v ≤ C v) :
    Delivers G C r 2 := by
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let Kr : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  have h2nR : ¬ R D.h₂ := fun h => no2 D.h₂ h D.f₂.hw
  have h3nR : ¬ R D.h₃ := fun h => no3 D.h₃ h D.f₃.hw
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn exitK ha.1 ha.2 hb.1 hb.2
  by_cases ch2 : c = D.h₂
  · subst ch2
    obtain ⟨z₃, h2z₃, jz₃⟩ := (hKout_conn D.h₂ D.h₃ ⟨D.K_h₂, h2nR⟩ ⟨jh₃, h3nR⟩).leave_last D.dh₂₃
    have jz₃' : Join G Kr z₃ D.h₃ := jz₃.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
    have h41 : Can G (A_in ⊞ D.P₂) (single D.h₂ 2 ⊞ (single D.h₂ 2 ⊞ single D.w₂ 1)) :=
      ((hAcw.add (Can.deliver.2 D.f₂.two)).more fun v => by simp only [addBoard]; omega).less fun v => by
        by_cases e : v = D.h₂ <;> simp [addBoard, single, e] <;> omega
    have w1 : Can G (single D.h₂ 2 ⊞ single D.w₂ 1) (single r 1) :=
      LeafFiveProof.can_join_door D.f₂.door.1 (Can.move D.f₂.hw) (Can.refl _)
    have w2 : Can G (onSet Kr ⊞ D.P₃ ⊞ single D.h₂ 2) (single r 1) :=
      (((Can.move h2z₃).left (onSet Kr ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
        ((LeafFiveProof.full_win_with_extra D.f₃ jz₃').more fun v => by simp only [addBoard]; omega)
    have wall : Can G ((A_in ⊞ D.P₂) ⊞ (onSet Kr ⊞ D.P₃)) (single r 2) :=
      ((h41.left (onSet Kr ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
        (((w1.add w2).more fun v => by simp only [addBoard]; omega).less fun v => by
          by_cases e : v = r <;> simp [addBoard, single, e])
    exact Can.deliver.1 (wall.more fun v => by have := hcov v; dsimp only [Kr]; simp only [addBoard]; omega)
  · have h2Kr : Kr D.h₂ := ⟨D.K_h₂, h2nR, Ne.symm ch2⟩
    have w1 : Can G (single D.w₂ 1 ⊞ single D.w₂ 1) (single r 1) :=
      LeafFiveProof.can_join_door D.f₂.door.1 (Can.refl _) (Can.refl _)
    have w2 : Can G (onSet Kr ⊞ D.P₃ ⊞ single c 2) (single r 1) := by
      by_cases ch3 : c = D.h₃
      · subst ch3
        exact (((Can.refl (G := G) (single D.h₃ 2)).add (Can.deliver.2 D.f₃.two)).less fun v => by
          by_cases e : v = D.h₃ <;> simp [addBoard, single, e]).trans
          (Can.deliver.2 (hub_four_delivers D.f₃.hw D.f₃.door.1)) |>.more fun v => by simp only [addBoard]; omega
      · obtain ⟨z₃, cz₃, jz₃⟩ := (hKout_conn c D.h₃ ⟨cK, nc⟩ ⟨jh₃, h3nR⟩).leave_last ch3
        have jz₃' : Join G Kr z₃ D.h₃ := jz₃.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
        exact (((Can.move cz₃).left (onSet Kr ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₃ jz₃').more fun v => by simp only [addBoard]; omega)
    have step1 := (LeafFiveProof.full_neutral D.f₂).add hAcw
    have step2 : Can G ((D.P₂ ⊞ single D.h₂ 1) ⊞ A_in ⊞ (onSet (fun v => Kr v ∧ v ≠ D.h₂) ⊞ D.P₃)) (single r 2) :=
      ((step1.left (onSet (fun v => Kr v ∧ v ≠ D.h₂) ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
        (((w1.add w2).more fun v => by
          have hon : onSet Kr v ≤ single D.h₂ 1 v + onSet (fun v => Kr v ∧ v ≠ D.h₂) v := by
            by_cases e : v = D.h₂
            · subst v; simp [onSet, single, h2Kr]
            · by_cases kv : Kr v <;> simp [onSet, single, e, kv]
          simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e])
    refine Can.deliver.1 (step2.more fun v => ?_)
    have hc := hcov v
    have hon : single D.h₂ 1 v + onSet (fun v => Kr v ∧ v ≠ D.h₂) v ≤ onSet Kr v := by
      by_cases e : v = D.h₂
      · subst v; simp [onSet, single, h2Kr]
      · by_cases kv : Kr v <;> simp [onSet, single, e, kv]
    dsimp only [Kr] at hon ⊢; simp only [addBoard]; omega

/-- **Universal `K23` `L4` + maximality closer (`close_c2_target_K23`):**
    Given a maximal cut `(R, c)` in `K`, `A_in → single c 2 ⊞ T_ext`, and `u_t ∈ K \ R` touching
    `t ∈ {r, w₁, w₄, z}`, delivers `2` to `r`!
    Handles `u_t = c`, `h₂/h₃ ~ t` (for `t = z`), `c = h₂/h₃`, `1 ≤ P₂/P₃ c`, `L4` + maximality `hbig`,
    and delegates ONLY the disconnected `¬ Join G K_rest h₂ h₃, u_t ∉ K₂ ∪ K₃` remainder via `hrest_close`. -/
theorem close_c2_target_K23 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R : V → Prop} {c : V}
    (cK : D.K c) (nc : ¬ R c)
    (exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c)
    (no2 : ∀ u, R u → ¬ G.adj u D.w₂) (no3 : ∀ u, R u → ¬ G.adj u D.w₃)
    (hbig : ∀ (M_s : V → Prop) (ys : V),
      (∀ v, M_s v → D.K v ∧ ¬ R v) → M_s c → (D.K ys ∧ ¬ R ys) → ¬ M_s ys →
      (∀ a b, M_s a → G.adj a b → (D.K b ∧ ¬ R b) → ¬ M_s b → b = ys) →
      (∀ a, M_s a → ¬ G.adj a r) → (∀ a, M_s a → ¬ G.adj a D.w₂) → (∀ a, M_s a → ¬ G.adj a D.w₃) → False)
    {A_in T_ext : Board V} {t : V} (ht_kind : t = r ∨ t = D.w₁ ∨ t = D.w₄ ∨ t = D.z)
    (hAc2 : Can G A_in (single c 2 ⊞ T_ext))
    (ht_one : Can G (single t 1 ⊞ T_ext) (single r 1))
    (ht_two : t = r → Can G (single t 2 ⊞ T_ext) (single r 2))
    (hcov : ∀ v, A_in v + onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₃ v ≤ C v)
    (hrest_close : ∀ {C_t Kr_sub : V → Prop},
      (∀ v, Kr_sub v → D.K v ∧ ¬ R v ∧ v ≠ c) → Kr_sub D.h₂ → Kr_sub D.h₃ →
      (∀ v, 1 ≤ D.P₂ v → Kr_sub v) → (∀ v, 1 ≤ D.P₃ v → Kr_sub v) →
      (∀ u v, Kr_sub u → G.adj u v → D.K v → ¬ R v → v ≠ c → Kr_sub v) →
      (∃ u, Join G Kr_sub D.h₂ u ∧ G.adj u c) → (∃ u, Join G Kr_sub D.h₃ u ∧ G.adj u c) →
      (¬ ∃ u, Kr_sub u ∧ G.adj u t) →
      Can G (A_in ⊞ onSet C_t) (single r 1) →
      (∀ v, onSet C_t v + onSet Kr_sub v ≤ onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v) →
      Delivers G C r 2)
    {u_t : V} (hu_t : D.K u_t ∧ ¬ R u_t) (u_t_t : G.adj u_t t) : Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_rest : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  have h2_nR : ¬ R D.h₂ := fun h => no2 D.h₂ h D.f₂.hw
  have h3_nR : ¬ R D.h₃ := fun h => no3 D.h₃ h D.f₃.hw
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn exitK ha.1 ha.2 hb.1 hb.2
  have nt_Kout : ¬ K_out t := fun h => by
    have ov := h.1.last
    rcases ht_kind with rfl | rfl | rfl | rfl
    · simp [O, D.root] at ov
    · have := D.f₁.door.2; unfold O at ov; omega
    · have := D.door₄.2; unfold O at ov; omega
    · have := D.cz; unfold O at ov; omega
  have nt_Kr : ¬ K_rest t := fun h => nt_Kout ⟨h.1, h.2.1⟩
  -- FIRST handle `G.adj D.h₂ t` and `G.adj D.h₃ t` (which can only happen when `t = z`)!
  have close_h2_adj_t : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : D'.K = D.K)
      (no2' : ∀ u, R u → ¬ G.adj u D'.w₂) (no3' : ∀ u, R u → ¬ G.adj u D'.w₃)
      (hcov' : ∀ v, A_in v + onSet (fun v => D'.K v ∧ ¬ R v ∧ v ≠ c) v + D'.P₂ v + D'.P₃ v ≤ C v),
      G.adj D'.h₂ t → Delivers G C r 2 := by
    intro D' jh3' eqK no2' no3' hcov' h2t
    let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R v
    let Kr' : V → Prop := fun v => D'.K v ∧ ¬ R v ∧ v ≠ c
    have h2nR' : ¬ R D'.h₂ := fun h => no2' D'.h₂ h D'.f₂.hw
    have h3nR' : ¬ R D'.h₃ := fun h => no3' D'.h₃ h D'.f₃.hw
    have hKout'_conn : ∀ a b, Kout' a → Kout' b → Join G Kout' a b := fun a b ha hb =>
      comp_compl_of_shell_one D'.K_conn (fun u v hu uv kv nv => exitK u v hu uv (eqK ▸ kv) nv) ha.1 ha.2 hb.1 hb.2
    have w1_ext : Can G (A_in ⊞ D'.P₂) (single c 2 ⊞ single r 1) :=
      ((hAc2.add ((Can.deliver.2 D'.f₂.two).trans (Can.move h2t))).more fun v => by simp only [addBoard]; omega).trans
        (((Can.refl (G := G) (single c 2)).add ht_one).more fun v => by simp only [addBoard]; omega)
    have w2 : Can G (single c 2 ⊞ onSet Kr' ⊞ D'.P₃) (single r 1) := by
      by_cases ch3' : c = D'.h₃
      · subst ch3'
        exact (((Can.refl (G := G) (single D'.h₃ 2)).add (Can.deliver.2 D'.f₃.two)).less fun v => by
          by_cases e : v = D'.h₃ <;> simp [addBoard, single, e]).trans
          (Can.deliver.2 (hub_four_delivers D'.f₃.hw D'.f₃.door.1)) |>.more fun v => by simp only [addBoard]; omega
      · obtain ⟨z₃, cz₃, jz₃⟩ := (hKout'_conn c D'.h₃ ⟨eqK ▸ cK, nc⟩ ⟨jh3', h3nR'⟩).leave_last ch3'
        exact (((Can.move cz₃).left (onSet Kr' ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D'.f₃ (jz₃.mono (Q := Kr') fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
            simp only [addBoard]; omega)
    have wall : Can G ((A_in ⊞ D'.P₂) ⊞ (onSet Kr' ⊞ D'.P₃)) (single r 2) :=
      ((w1_ext.left (onSet Kr' ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
        (((w2.add (Can.refl (G := G) (single r 1))).more fun v => by simp only [addBoard]; omega).less fun v => by
          by_cases e : v = r <;> simp [addBoard, single, e])
    exact Can.deliver.1 (wall.more fun v => by have := hcov' v; dsimp only [Kr']; simp only [addBoard]; omega)
  by_cases h2t : G.adj D.h₂ t
  · exact close_h2_adj_t D jh₃ rfl no2 no3 hcov h2t
  by_cases h3t : G.adj D.h₃ t
  · exact close_h2_adj_t (D.swap23 jh₃) D.K_h₂ rfl no3 no2 (fun v => by
      have := hcov v; change A_in v + onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₃ v + D.P₂ v ≤ C v; omega) h3t
  -- Helper for `c = h₂` (and `c = h₃` via `swap23`): works BOTH for `u_t = c` and `u_t ≠ c`!
  have close_c_eq_h2 : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : D'.K = D.K)
      (no2' : ∀ u, R u → ¬ G.adj u D'.w₂) (no3' : ∀ u, R u → ¬ G.adj u D'.w₃)
      (ceqh : c = D'.h₂)
      (hcov' : ∀ v, A_in v + onSet (fun v => D'.K v ∧ ¬ R v ∧ v ≠ c) v + D'.P₂ v + D'.P₃ v ≤ C v),
      Delivers G C r 2 := by
    intro D' jh3' eqK no2' no3' ceqh hcov'
    subst ceqh
    let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R v
    let Kr' : V → Prop := fun v => D'.K v ∧ ¬ R v ∧ v ≠ D'.h₂
    have h3nR' : ¬ R D'.h₃ := fun h => no3' D'.h₃ h D'.f₃.hw
    have h3Kr : Kr' D'.h₃ := ⟨jh3', h3nR', D'.dh₂₃.symm⟩
    have hKout'_conn : ∀ a b, Kout' a → Kout' b → Join G Kout' a b := fun a b ha hb =>
      comp_compl_of_shell_one D'.K_conn (fun u v hu uv kv nv => exitK u v hu uv (eqK ▸ kv) nv) ha.1 ha.2 hb.1 hb.2
    have sP3_Kr : ∀ v, 1 ≤ D'.P₃ v → Kr' v := fun v hv =>
      ⟨D'.sP₃_K jh3' v hv, fun rv => D'.dh₂₃ (exitK v D'.h₃ rv (D'.f₃.near v hv) (eqK ▸ jh3') h3nR').symm,
       fun e => by have := D'.f₃.le D'.h₂; have := D'.f₃.even D'.h₂; have := D'.f₂.hub; rw [e] at hv; omega⟩
    have nt_Kr' : ¬ Kr' t := fun h => nt_Kout ⟨eqK ▸ h.1, h.2.1⟩
    have h4_ext : Can G (A_in ⊞ D'.P₂) (single D'.h₂ 4 ⊞ T_ext) :=
      ((hAc2.add (Can.deliver.2 D'.f₂.two)).more fun v => by simp only [addBoard]; omega).less fun v => by
        by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega
    by_cases ut_h2 : u_t = D'.h₂
    · subst ut_h2
      obtain ⟨z₃, h2z₃, jz₃⟩ := (hKout'_conn D'.h₂ D'.h₃ ⟨eqK ▸ cK, nc⟩ ⟨jh3', h3nR'⟩).leave_last D'.dh₂₃
      have hsplit : Can G (single D'.h₂ 4 ⊞ T_ext) (single D'.h₂ 2 ⊞ (single D'.h₂ 2 ⊞ T_ext)) :=
        Can.of_le fun v => by by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega
      have w1 : Can G (single D'.h₂ 2 ⊞ T_ext) (single r 1) := ((Can.move u_t_t).left T_ext).trans ht_one
      have w2 : Can G (onSet Kr' ⊞ D'.P₃ ⊞ single D'.h₂ 2) (single r 1) :=
        (((Can.move h2z₃).left (onSet Kr' ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D'.f₃ (jz₃.mono (Q := Kr') fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
            simp only [addBoard]; omega)
      have wall : Can G ((A_in ⊞ D'.P₂) ⊞ (onSet Kr' ⊞ D'.P₃)) (single r 2) :=
        (((h4_ext.trans hsplit).left (onSet Kr' ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
          (((w2.add w1).more fun v => by simp only [addBoard]; omega).less fun v => by
            by_cases e : v = r <;> simp [addBoard, single, e])
      exact Can.deliver.1 (wall.more fun v => by have := hcov' v; dsimp only [Kr']; simp only [addBoard]; omega)
    · have hut' : Kr' u_t := ⟨eqK ▸ hu_t.1, hu_t.2, ut_h2⟩
      by_cases hj3t : Join G Kr' D'.h₃ u_t
      · obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D'.f₃
        have c_t : Can G (onSet Kr' ⊞ D'.P₃) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D'.P₃ px₃ (((Join.refl (sP3_Kr x₃ (by omega))).tail x₃h₃ h3Kr).trans hj3t) u_t_t nt_Kr'
        have wall : Can G ((A_in ⊞ D'.P₂) ⊞ (onSet Kr' ⊞ D'.P₃)) (single r 2) :=
          ((h4_ext.add c_t).trans (((Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        exact Can.deliver.1 (wall.more fun v => by have := hcov' v; dsimp only [Kr']; simp only [addBoard]; omega)
      · let C₃ : V → Prop := Join G Kr' D'.h₃
        let C_t : V → Prop := Join G Kr' u_t
        have disj3t : ∀ v, C₃ v → ¬ C_t v := fun v a b => hj3t (a.trans b.symm)
        obtain ⟨z₃, h2z₃, jz₃⟩ := (hKout'_conn D'.h₂ D'.h₃ ⟨eqK ▸ cK, nc⟩ ⟨jh3', h3nR'⟩).leave_last D'.dh₂₃
        obtain ⟨z_t, h2zt, jzt⟩ := (hKout'_conn D'.h₂ u_t ⟨eqK ▸ cK, nc⟩ ⟨hut'.1, hut'.2.1⟩).leave_last (Ne.symm ut_h2)
        have z3C3 : C₃ z₃ := (jz₃.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
        have ztCt : C_t z_t := (jzt.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
        have hsplit : Can G (single D'.h₂ 4 ⊞ T_ext) (single D'.h₂ 2 ⊞ (single D'.h₂ 2 ⊞ T_ext)) :=
          Can.of_le fun v => by by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega
        have w1_c3 : Can G (onSet C₃ ⊞ D'.P₃ ⊞ single D'.h₂ 2) (single r 1) :=
          (((Can.move h2z₃).left (onSet C₃ ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp z3C3.symm z3C3)).more fun v => by
              simp only [addBoard, C₃]; omega)
        have w2_ct : Can G (onSet C_t ⊞ single D'.h₂ 2 ⊞ T_ext) (single r 1) :=
          (((((Can.move h2zt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => nt_Kr' h.last)).more fun v => by
              simp only [addBoard, C_t]; omega)).left T_ext).trans ht_one
        have wall : Can G ((A_in ⊞ D'.P₂) ⊞ (onSet C₃ ⊞ D'.P₃) ⊞ onSet C_t) (single r 2) :=
          (((h4_ext.trans hsplit).left ((onSet C₃ ⊞ D'.P₃) ⊞ onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            (((w1_c3.add w2_ct).more fun v => by simp only [addBoard]; omega).less fun v => by
              by_cases e : v = r <;> simp [addBoard, single, e])
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hon : onSet C₃ v + onSet C_t v ≤ onSet Kr' v := by
          by_cases a : C₃ v
          · simp [onSet, a, disj3t v a, a.last]
          · by_cases b : C_t v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        have := hcov' v; dsimp only [Kr'] at hon; simp only [addBoard]; omega
  by_cases ch2 : c = D.h₂
  · exact close_c_eq_h2 D jh₃ rfl no2 no3 ch2 hcov
  by_cases ch3 : c = D.h₃
  · exact close_c_eq_h2 (D.swap23 jh₃) D.K_h₂ rfl no3 no2 ch3 fun v => by
      have := hcov v; change A_in v + onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₃ v + D.P₂ v ≤ C v; omega
  -- Helper for `1 ≤ P₂ c` (and `1 ≤ P₃ c` via `swap23`): works for BOTH `u_t = c` and `u_t ≠ c`!
  have close_c_in_P2 : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : D'.K = D.K)
      (no2' : ∀ u, R u → ¬ G.adj u D'.w₂) (no3' : ∀ u, R u → ¬ G.adj u D'.w₃)
      (cnh2 : c ≠ D'.h₂) (cnh3 : c ≠ D'.h₃) (p2c : 1 ≤ D'.P₂ c) (nh2t : ¬ G.adj D'.h₂ t)
      (hcov' : ∀ v, A_in v + onSet (fun v => D'.K v ∧ ¬ R v ∧ v ≠ c) v + D'.P₂ v + D'.P₃ v ≤ C v),
      Delivers G C r 2 := by
    intro D' jh3' eqK no2' no3' cnh2 cnh3 p2c nh2t hcov'
    let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R v
    let Kr : V → Prop := fun v => D'.K v ∧ ¬ R v ∧ v ≠ c
    let Kr' : V → Prop := fun v => Kr v ∧ v ≠ D'.h₂
    have h2nR' : ¬ R D'.h₂ := fun h => no2' D'.h₂ h D'.f₂.hw
    have h3nR' : ¬ R D'.h₃ := fun h => no3' D'.h₃ h D'.f₃.hw
    have hKout'_conn : ∀ a b, Kout' a → Kout' b → Join G Kout' a b := fun a b ha hb =>
      comp_compl_of_shell_one D'.K_conn (fun u v hu uv kv nv => exitK u v hu uv (eqK ▸ kv) nv) ha.1 ha.2 hb.1 hb.2
    have h2Kr : Kr D'.h₂ := ⟨D'.K_h₂, h2nR', cnh2.symm⟩
    have h3Kr' : Kr' D'.h₃ := ⟨⟨jh3', h3nR', cnh3.symm⟩, D'.dh₂₃.symm⟩
    have ch2_adj : G.adj c D'.h₂ := D'.f₂.near c p2c
    have p2c2 : 2 ≤ D'.P₂ c := by have := D'.f₂.even c; omega
    have nt_Kr' : ¬ Kr' t := fun h => nt_Kout ⟨eqK ▸ h.1.1, h.1.2.1⟩
    by_cases ut_c : u_t = c
    · subst u_t
      obtain ⟨z₃, cz₃, jz₃⟩ := (hKout'_conn c D'.h₃ ⟨eqK ▸ cK, nc⟩ ⟨jh3', h3nR'⟩).leave_last cnh3
      have w1 : Can G A_in (single r 1) := hAc2.trans (((Can.move u_t_t).left T_ext).trans ht_one)
      have w2 : Can G (D'.P₂ ⊞ onSet Kr ⊞ D'.P₃) (single r 1) :=
        (((Can.move cz₃).left (onSet Kr ⊞ D'.P₃)).more fun v => by
          by_cases e : v = c
          · subst v; simp [addBoard, single]; omega
          · simp [addBoard, single, e]).trans
          ((LeafFiveProof.full_win_with_extra D'.f₃ (jz₃.mono (Q := Kr) fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
            simp only [addBoard]; omega)
      exact D'.deliver_of_can w1 w2 fun v => by have := hcov' v; dsimp only [Kr]; simp only [addBoard]; omega
    have hut' : Kr u_t := ⟨eqK ▸ hu_t.1, hu_t.2, ut_c⟩
    have utKr' : Kr' u_t := ⟨hut', fun e => nh2t (e ▸ u_t_t)⟩
    by_cases p3c : 1 ≤ D'.P₃ c
    · have ch3_adj : G.adj c D'.h₃ := D'.f₃.near c p3c
      have p3c2 : 2 ≤ D'.P₃ c := by have := D'.f₃.even c; omega
      let C_t : V → Prop := Join G Kr' u_t
      have nt_Ct : ¬ C_t t := fun h => nt_Kr' h.last
      by_cases hCt_c : ∃ z, C_t z ∧ G.adj c z
      · obtain ⟨z_t, hz_t, czt⟩ := hCt_c
        have step_t : Can G (single c 2 ⊞ onSet C_t) (single t 1) :=
          (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp hz_t.symm hz_t) u_t_t nt_Ct).more fun v => by simp only [addBoard, C_t]; omega)
        have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
          ((hAc2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
        have w2 : Can G (D'.P₂ ⊞ D'.P₃ ⊞ single D'.h₂ 1) (single r 1) :=
          ((((Can.deliver.2 D'.f₂.two).add (Can.move ch2_adj)).add (Can.refl (G := G) (single D'.h₂ 1))).more fun v => by
            by_cases e : v = c
            · subst v; simp [addBoard, single]; omega
            · simp [addBoard, single, e]).less (fun v => by
              by_cases e : v = D'.h₂ <;> simp [addBoard, single, e]) |>.trans
            (Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1))
        refine D'.deliver_of_can w1 w2 fun v => ?_
        have hon : onSet C_t v + single D'.h₂ 1 v ≤ onSet Kr v := by
          by_cases a : C_t v
          · simp [onSet, single, a, a.last.2, a.last.1]
          · by_cases eh : v = D'.h₂
            · subst v; simp [onSet, single, a, h2Kr]
            · simp [onSet, single, a, eh]
        have := hcov' v; dsimp only [Kr] at hon; simp only [addBoard]; omega
      · have nh3_Ct : ¬ C_t D'.h₃ := fun h => hCt_c ⟨D'.h₃, h, ch3_adj⟩
        have hCt_h2 : ∃ z, C_t z ∧ G.adj D'.h₂ z := by
          rcases (hKout'_conn c u_t ⟨eqK ▸ cK, nc⟩ ⟨hut'.1, hut'.2.1⟩).suffix_out (P := fun v => v = c ∨ v = D'.h₂)
              (fun h => h.elim hut'.2.2 utKr'.2) with ⟨hnc, _⟩ | ⟨p, z, _, hp, pz, jz⟩
          · exact absurd (.inl rfl) hnc
          · have jz' : C_t z := (jz.mono fun _ h => ⟨⟨h.1.1, h.1.2, fun e => h.2 (.inl e)⟩, fun e => h.2 (.inr e)⟩).symm
            rcases hp with rfl | rfl
            · exact absurd ⟨z, jz', pz⟩ hCt_c
            · exact ⟨z, jz', pz⟩
        obtain ⟨z_t, hz_t, h2zt⟩ := hCt_h2
        have w1_ext : Can G (A_in ⊞ D'.P₃ ⊞ single D'.h₃ 1) (single r 1 ⊞ T_ext) :=
          ((hAc2.add ((Can.deliver.2 D'.f₃.two).add (Can.refl (G := G) (single D'.h₃ 1)))).more fun v => by
            simp only [addBoard]; omega).trans
            (((((Can.move ch3_adj).add (Can.refl (G := G) (single D'.h₃ 3))).less fun v => by
              by_cases e : v = D'.h₃ <;> simp [addBoard, single, e]).trans
              (Can.deliver.2 (hub_four_delivers D'.f₃.hw D'.f₃.door.1))).left T_ext |>.more fun v => by
                by_cases e : v = D'.h₃ <;> simp [addBoard, single, e] <;> omega)
        have w2_t : Can G (onSet C_t ⊞ D'.P₂) (single t 1) :=
          (((Can.deliver.2 D'.f₂.two).trans (Can.move h2zt)).left (onSet C_t)).trans
            ((go (Join.in_comp hz_t.symm hz_t) u_t_t nt_Ct).more fun v => by simp only [addBoard, C_t]; omega) |>.more fun v => by
              simp only [addBoard]; omega
        have wall : Can G ((A_in ⊞ D'.P₃ ⊞ single D'.h₃ 1) ⊞ (onSet C_t ⊞ D'.P₂)) (single r 2) :=
          ((w1_ext.add w2_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hon : single D'.h₃ 1 v + onSet C_t v ≤ onSet Kr v := by
          by_cases eh : v = D'.h₃
          · subst v; simp [onSet, single, nh3_Ct, h3Kr'.1]
          · by_cases a : C_t v
            · simp [onSet, single, eh, a, a.last.1]
            · simp [onSet, single, eh, a]
        have := hcov' v; dsimp only [Kr] at hon; simp only [addBoard]; omega
    have sP3Kr' : ∀ v, 1 ≤ D'.P₃ v → Kr' v := fun v hv =>
      ⟨⟨D'.sP₃_K jh3' v hv, fun rv => cnh3 (exitK v D'.h₃ rv (D'.f₃.near v hv) (eqK ▸ jh3') h3nR').symm,
        fun e => p3c (e ▸ hv)⟩,
       fun e => by have := D'.f₃.le D'.h₂; have := D'.f₃.even D'.h₂; have := D'.f₂.hub; rw [e] at hv; omega⟩
    have h2_4_ext : Can G (A_in ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single D'.h₂ 4 ⊞ T_ext) :=
      ((hAc2.add ((Can.deliver.2 D'.f₂.two).add (Can.refl (G := G) (single D'.h₂ 1)))).more fun v => by
        simp only [addBoard]; omega).trans
        ((((Can.move ch2_adj).add (Can.refl (G := G) (single D'.h₂ 3))).less fun v => by
          by_cases e : v = D'.h₂ <;> simp [addBoard, single, e]).left T_ext |>.more fun v => by
            by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega)
    by_cases hj3t : Join G Kr' D'.h₃ u_t
    · obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D'.f₃
      have c_t : Can G (onSet Kr' ⊞ D'.P₃) (single t 1) :=
        LeafFiveProof.FFFH.comp_send_rim D'.P₃ px₃ (((Join.refl (sP3Kr' x₃ (by omega))).tail x₃h₃ h3Kr').trans hj3t) u_t_t nt_Kr'
      have wall : Can G ((A_in ⊞ D'.P₂ ⊞ single D'.h₂ 1) ⊞ (onSet Kr' ⊞ D'.P₃)) (single r 2) :=
        ((h2_4_ext.add c_t).trans (((Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1)).add ht_one).more fun v => by
          simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
      refine Can.deliver.1 (wall.more fun v => ?_)
      have hon : single D'.h₂ 1 v + onSet Kr' v ≤ onSet Kr v := by
        by_cases e : v = D'.h₂
        · subst v; simp [onSet, single, Kr', h2Kr]
        · by_cases kv : Kr v <;> simp [onSet, single, Kr', e, kv]
      have := hcov' v; dsimp only [Kr] at hon; simp only [addBoard]; omega
    · let C₃ : V → Prop := Join G Kr' D'.h₃
      let C_t : V → Prop := Join G Kr' u_t
      have disj3t : ∀ v, C₃ v → ¬ C_t v := fun v a b => hj3t (a.trans b.symm)
      have touch_c_or_h2 : ∀ {x : V}, Kr' x → (∃ z, Join G Kr' x z ∧ G.adj c z) ∨ (∃ z, Join G Kr' x z ∧ G.adj D'.h₂ z) := by
        intro x hx
        rcases (hKout'_conn c x ⟨eqK ▸ cK, nc⟩ ⟨hx.1.1, hx.1.2.1⟩).suffix_out (P := fun v => v = c ∨ v = D'.h₂)
            (fun h => h.elim hx.1.2.2 hx.2) with ⟨hnc, _⟩ | ⟨p, z, _, hp, pz, jz⟩
        · exact absurd (.inl rfl) hnc
        · have jz' : Join G Kr' x z := (jz.mono fun _ h => ⟨⟨h.1.1, h.1.2, fun e => h.2 (.inl e)⟩, fun e => h.2 (.inr e)⟩).symm
          rcases hp with rfl | rfl
          · exact .inl ⟨z, jz', pz⟩
          · exact .inr ⟨z, jz', pz⟩
      have hhon : ∀ v, single D'.h₂ 1 v + onSet C₃ v + onSet C_t v ≤ onSet Kr v := fun v => by
        by_cases e : v = D'.h₂
        · subst v; have n3 : ¬ C₃ D'.h₂ := fun h => h.last.2 rfl
          have nt' : ¬ C_t D'.h₂ := fun h => h.last.2 rfl
          simp [onSet, single, n3, nt', h2Kr]
        · by_cases a : C₃ v
          · simp [onSet, single, e, a, disj3t v a, a.last.1]
          · by_cases b : C_t v
            · simp [onSet, single, e, a, b, b.last.1]
            · simp [onSet, single, e, a, b]
      rcases touch_c_or_h2 utKr' with ⟨z_t, hz_t, czt⟩ | ⟨z_t, hz_t, h2zt⟩
      · have step_t : Can G (single c 2 ⊞ onSet C_t) (single t 1) :=
          (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp hz_t.symm hz_t) u_t_t (fun h => nt_Kr' h.last)).more fun v => by
              simp only [addBoard, C_t]; omega)
        have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
          ((hAc2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
        have w2 : Can G (onSet C₃ ⊞ D'.P₂ ⊞ D'.P₃) (single r 1) := by
          rcases touch_c_or_h2 h3Kr' with ⟨z₃, hz₃, cz₃⟩ | ⟨z₃, hz₃, h2z₃⟩
          · exact (((Can.move cz₃).left (onSet C₃ ⊞ D'.P₃)).more fun v => by
              by_cases e : v = c
              · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]).trans
              ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp hz₃.symm hz₃)).more fun v => by
                simp only [addBoard, C₃]; omega)
          · exact (((Can.deliver.2 D'.f₂.two).trans (Can.move h2z₃)).left (onSet C₃ ⊞ D'.P₃)).trans
              ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp hz₃.symm hz₃)).more fun v => by
                simp only [addBoard, C₃]; omega) |>.more fun v => by simp only [addBoard]; omega
        exact D'.deliver_of_can w1 w2 fun v => by
          have := hcov' v; have hh := hhon v; dsimp only [Kr] at hh; simp only [addBoard]; omega
      · rcases touch_c_or_h2 h3Kr' with ⟨z₃, hz₃, cz₃⟩ | ⟨z₃, hz₃, h2z₃⟩
        · have step_3 : Can G (single c 2 ⊞ onSet C₃ ⊞ D'.P₃) (single r 1) :=
            (((Can.move cz₃).left (onSet C₃ ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp hz₃.symm hz₃)).more fun v => by
                simp only [addBoard, C₃]; omega)
          have w1_ext : Can G (A_in ⊞ onSet C₃ ⊞ D'.P₃) (single r 1 ⊞ T_ext) :=
            ((hAc2.left (onSet C₃ ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
              ((step_3.left T_ext).more fun v => by simp only [addBoard]; omega)
          have w2_t : Can G (onSet C_t ⊞ D'.P₂) (single t 1) :=
            (((Can.deliver.2 D'.f₂.two).trans (Can.move h2zt)).left (onSet C_t)).trans
              ((go (Join.in_comp hz_t.symm hz_t) u_t_t (fun h => nt_Kr' h.last)).more fun v => by
                simp only [addBoard, C_t]; omega) |>.more fun v => by simp only [addBoard]; omega
          have wall : Can G ((A_in ⊞ onSet C₃ ⊞ D'.P₃) ⊞ (onSet C_t ⊞ D'.P₂)) (single r 2) :=
            ((w1_ext.add w2_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
              simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
          exact Can.deliver.1 (wall.more fun v => by
            have := hcov' v; have hh := hhon v; dsimp only [Kr] at hh; simp only [addBoard]; omega)
        · have hsplit4 : Can G (single D'.h₂ 4 ⊞ T_ext) (single D'.h₂ 2 ⊞ (single D'.h₂ 2 ⊞ T_ext)) :=
            Can.of_le fun v => by by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega
          have w1_c3 : Can G (onSet C₃ ⊞ D'.P₃ ⊞ single D'.h₂ 2) (single r 1) :=
            (((Can.move h2z₃).left (onSet C₃ ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp hz₃.symm hz₃)).more fun v => by
                simp only [addBoard, C₃]; omega)
          have w2_ct : Can G (onSet C_t ⊞ single D'.h₂ 2 ⊞ T_ext) (single r 1) :=
            (((((Can.move h2zt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp hz_t.symm hz_t) u_t_t (fun h => nt_Kr' h.last)).more fun v => by
                simp only [addBoard, C_t]; omega)).left T_ext).trans ht_one
          have wall : Can G ((A_in ⊞ D'.P₂ ⊞ single D'.h₂ 1) ⊞ (onSet C₃ ⊞ D'.P₃) ⊞ onSet C_t) (single r 2) :=
            (((h2_4_ext.trans hsplit4).left ((onSet C₃ ⊞ D'.P₃) ⊞ onSet C_t)).more fun v => by
              simp only [addBoard]; omega).trans
              (((w1_c3.add w2_ct).more fun v => by simp only [addBoard]; omega).less fun v => by
                by_cases e : v = r <;> simp [addBoard, single, e])
          exact Can.deliver.1 (wall.more fun v => by
            have := hcov' v; have hh := hhon v; dsimp only [Kr] at hh; simp only [addBoard]; omega)
  by_cases p2c : 1 ≤ D.P₂ c
  · exact close_c_in_P2 D jh₃ rfl no2 no3 ch2 ch3 p2c h2t hcov
  by_cases p3c : 1 ≤ D.P₃ c
  · exact close_c_in_P2 (D.swap23 jh₃) D.K_h₂ rfl no3 no2 ch3 ch2 p3c h3t fun v => by
      have := hcov v; change A_in v + onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₃ v + D.P₂ v ≤ C v; omega
  -- Now `c ≠ h₂, h₃` and `P₂ c = P₃ c = 0`, so `h₂, h₃, supp P₂, supp P₃ ⊆ K_rest`!
  have h2Kr : K_rest D.h₂ := ⟨D.K_h₂, h2_nR, Ne.symm ch2⟩
  have h3Kr : K_rest D.h₃ := ⟨jh₃, h3_nR, Ne.symm ch3⟩
  have sP2_r : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv =>
    ⟨D.sP₂_K v hv, fun rv => ch2 (exitK v D.h₂ rv (D.f₂.near v hv) D.K_h₂ h2_nR).symm, fun e => p2c (e ▸ hv)⟩
  have sP3_r : ∀ v, 1 ≤ D.P₃ v → K_rest v := fun v hv =>
    ⟨D.sP₃_K jh₃ v hv, fun rv => ch3 (exitK v D.h₃ rv (D.f₃.near v hv) jh₃ h3_nR).symm, fun e => p3c (e ▸ hv)⟩
  -- Handle `u_t = c` cleanly via `Join G K_rest h₂ h₃` vs `hrest_close`!
  by_cases ut_c : u_t = c
  · subst u_t
    have w1 : Can G (A_in ⊞ onSet (fun _ => False)) (single r 1) :=
      (hAc2.trans (((Can.move u_t_t).left T_ext).trans ht_one)).more fun v => by simp only [addBoard]; omega
    by_cases hj23_r : Join G K_rest D.h₂ D.h₃
    · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
      have w2 : Can G (onSet K_rest ⊞ D.P₂ ⊞ D.P₃) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D.f₃ (((Join.refl (sP2_r x₂ (by omega))).tail x₂h₂ h2Kr).trans hj23_r)).more fun v => by
          by_cases e : v = x₂
          · subst v; simp [addBoard, single]; omega
          · simp [addBoard, single, e]
      exact D.deliver_of_can (hAc2.trans (((Can.move u_t_t).left T_ext).trans ht_one)) w2 fun v => by
        have := hcov v; dsimp only [K_rest]; simp only [addBoard]; omega
    · -- `c` separates `K₂ := Join G K_rest h₂` and `K₃ := Join G K_rest h₃`!
      -- If `K₂ ~ t` or `K₃ ~ t`, win directly; else `hrest_close` with `C_t = False, Kr_sub = K₂ ∪ K₃`!
      let K₂ : V → Prop := Join G K_rest D.h₂
      let K₃ : V → Prop := Join G K_rest D.h₃
      have disj23 : ∀ v, K₂ v → ¬ K₃ v := fun v a b => hj23_r (a.trans b.symm)
      obtain ⟨z₂, jz₂, z₂c⟩ := (hKout_conn D.h₂ c ⟨D.K_h₂, h2_nR⟩ ⟨cK, nc⟩).hit_first (Ne.symm ch2)
      obtain ⟨z₃, cz₃, jz₃⟩ := (hKout_conn c D.h₃ ⟨cK, nc⟩ ⟨jh₃, h3_nR⟩).leave_last ch3
      have z2K2 : K₂ z₂ := jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
      have z3K3 : K₃ z₃ := (jz₃.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
      by_cases k2t : ∃ u, K₂ u ∧ G.adj u t
      · obtain ⟨u, hu, ut⟩ := k2t
        obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
        have x2K2 : K₂ x₂ := (Join.refl h2Kr).tail (G.symm x₂h₂) (sP2_r x₂ (by omega))
        have c_t : Can G (onSet K₂ ⊞ D.P₂) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans hu) x2K2) ut (fun h => nt_Kr h.last)
        have step_3 : Can G (single c 2 ⊞ onSet K₃ ⊞ D.P₃) (single r 1) :=
          (((Can.move cz₃).left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₃ (Join.in_comp z3K3.symm z3K3)).more fun v => by
              simp only [addBoard, K₃]; omega)
        have w3_ext : Can G (A_in ⊞ onSet K₃ ⊞ D.P₃) (single r 1 ⊞ T_ext) :=
          ((hAc2.left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
            ((step_3.left T_ext).more fun v => by simp only [addBoard]; omega)
        have wall : Can G ((A_in ⊞ onSet K₃ ⊞ D.P₃) ⊞ (onSet K₂ ⊞ D.P₂)) (single r 2) :=
          ((w3_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hon : onSet K₃ v + onSet K₂ v ≤ onSet K_rest v := by
          by_cases a : K₂ v
          · simp [onSet, a, disj23 v a, a.last]
          · by_cases b : K₃ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        have := hcov v; dsimp only [K_rest] at hon; simp only [addBoard]; omega
      by_cases k3t : ∃ u, K₃ u ∧ G.adj u t
      · obtain ⟨u, hu, ut⟩ := k3t
        obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D.f₃
        have x3K3 : K₃ x₃ := (Join.refl h3Kr).tail (G.symm x₃h₃) (sP3_r x₃ (by omega))
        have c_t : Can G (onSet K₃ ⊞ D.P₃) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D.P₃ px₃ (Join.in_comp (x3K3.symm.trans hu) x3K3) ut (fun h => nt_Kr h.last)
        have step_2 : Can G (single c 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
          (((Can.move (G.symm z₂c)).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
              simp only [addBoard, K₂]; omega)
        have w2_ext : Can G (A_in ⊞ onSet K₂ ⊞ D.P₂) (single r 1 ⊞ T_ext) :=
          ((hAc2.left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((step_2.left T_ext).more fun v => by simp only [addBoard]; omega)
        have wall : Can G ((A_in ⊞ onSet K₂ ⊞ D.P₂) ⊞ (onSet K₃ ⊞ D.P₃)) (single r 2) :=
          ((w2_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hon : onSet K₂ v + onSet K₃ v ≤ onSet K_rest v := by
          by_cases a : K₂ v
          · simp [onSet, a, disj23 v a, a.last]
          · by_cases b : K₃ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        have := hcov v; dsimp only [K_rest] at hon; simp only [addBoard]; omega
      let K23 : V → Prop := fun v => K₂ v ∨ K₃ v
      refine hrest_close (C_t := fun _ => False) (Kr_sub := K23)
        (fun _ h => h.elim (fun j => j.last) (fun j => j.last))
        (.inl (.refl h2Kr)) (.inr (.refl h3Kr))
        (fun v hv => .inl ((Join.refl h2Kr).tail (G.symm (D.f₂.near v hv)) (sP2_r v hv)))
        (fun v hv => .inr ((Join.refl h3Kr).tail (G.symm (D.f₃.near v hv)) (sP3_r v hv)))
        (fun u v hu uv kv nrv vc => hu.elim (fun j => .inl (j.tail uv ⟨kv, nrv, vc⟩)) (fun j => .inr (j.tail uv ⟨kv, nrv, vc⟩)))
        ⟨z₂, (Join.in_comp z2K2 (.refl h2Kr)).mono fun _ h => .inl h, z₂c⟩
        ⟨z₃, (Join.in_comp z3K3 (.refl h3Kr)).mono fun _ h => .inr h, G.symm cz₃⟩
        (fun ⟨u, hu, ut⟩ => hu.elim (fun j => k2t ⟨u, j, ut⟩) (fun j => k3t ⟨u, j, ut⟩))
        w1 fun v => by
          by_cases a : K23 v
          · have hv : D.K v ∧ ¬ R v ∧ v ≠ c := a.elim (fun j => j.last) (fun j => j.last)
            simp [onSet, a, hv]
          · simp [onSet, a]
  -- Now `u_t ≠ c` (`u_t ∈ K_rest`)!
  by_cases hj23_r : Join G K_rest D.h₂ D.h₃
  · -- **`L4` (`menger_hub_exit_four`) on `K_out` with `u = c, t = t` + maximality `hbig`!**
    have h23_nc : Join G (fun v => K_out v ∧ v ≠ c) D.h₂ D.h₃ := hj23_r.mono fun _ ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩
    let cap_t : Nat := if t = r then 2 else 1
    have hcap : cap_t = 1 ∨ cap_t = 2 := by dsimp only [cap_t]; split <;> simp
    have hfeed : ∀ {T_out : Board V}, Can G (onSet K_out ⊞ D.P₂ ⊞ D.P₃ ⊞ single c 1) T_out →
        Can G (A_in ⊞ onSet K_rest ⊞ D.P₂ ⊞ D.P₃) (T_out ⊞ T_ext) := fun hcan =>
      ((hAc2.left (onSet K_rest ⊞ D.P₂ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
        ((hcan.left T_ext).more fun v => by
          have hon : onSet K_out v + single c 1 v ≤ single c 2 v + onSet K_rest v := by
            by_cases vc : v = c
            · subst v; simp [onSet, single, K_out, K_rest, cK, nc]
            · by_cases ko : K_out v
              · simp [onSet, single, vc, ko, K_rest, ko.1, ko.2]
              · simp [onSet, single, vc, ko, K_rest]
          simp only [addBoard]; omega)
    rcases menger_hub_exit_four hKout_conn D.f₂ D.f₃ D.dh₂₃ ⟨D.K_h₂, h2_nR⟩ ⟨jh₃, h3_nR⟩
        (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩) (fun v hv => ⟨(sP3_r v hv).1, (sP3_r v hv).2.1⟩)
        ⟨cK, nc⟩ ch2 ch3 h23_nc nt_Kout ⟨u_t, hu_t, u_t_t⟩ h2t h3t cap_t hcap with
      w_rt | ⟨hc2, w_t2⟩ | ⟨M, M', y, y', hM_sub, hM_nh2, _, hM_nP2, hM_h3, hM_P3, hM_c, hM_nt,
          hKy, hMy, _, _, hshM, hM_nc3,
          hM'_sub, hM'_nh3, _, hM'_nP3, hM'_h2, hM'_P2, hM'_c, hM'_nt,
          hKy', hM'y', _, _, hshM', hM'_nc2, hnest⟩
    · have wall : Can G (A_in ⊞ onSet K_rest ⊞ D.P₂ ⊞ D.P₃) (single r 2) :=
        ((hfeed w_rt).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
          simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
      exact Can.deliver.1 (wall.more fun v => by have := hcov v; simp only [addBoard]; omega)
    · have htr : t = r := by by_cases h : t = r <;> simp [cap_t, h] at hc2; exact h
      exact Can.deliver.1 (((hfeed w_t2).trans (ht_two htr)).more fun v => by have := hcov v; simp only [addBoard]; omega)
    · have close_Mc_hit : ∀ (D' : FFFHs G r C) (M0 : V → Prop) (y0 : V)
          (sub0 : ∀ v, M0 v → K_out v) (nP20 : ∀ v, 1 ≤ D'.P₂ v → ¬ M0 v)
          (h30 : M0 D'.h₃) (c0 : M0 c) (nt0 : ∀ a, M0 a → ¬ G.adj a t)
          (sh0 : ∀ a b, M0 a → G.adj a b → K_out b → ¬ M0 b → b = y0)
          (nc30 : ¬ Join G M0 c D'.h₃)
          (sP20 : ∀ v, 1 ≤ D'.P₂ v → K_out v)
          (hcov0 : ∀ v, A_in v + onSet K_rest v + D'.P₂ v + D'.P₃ v ≤ C v),
          ((∃ a, Join G M0 c a ∧ G.adj a r) ∨ (∃ a, Join G M0 c a ∧ G.adj a D'.w₃)) → Delivers G C r 2 := by
        intro D' M0 y0 sub0 nP20 h30 c0 nt0 sh0 nc30 sP20 hcov0 hhit
        let Mc : V → Prop := Join G M0 c
        let M3 : V → Prop := Join G M0 D'.h₃
        let K_compl : V → Prop := fun v => K_out v ∧ ¬ M0 v
        have disj_c3 : ∀ v, Mc v → ¬ M3 v := fun v a b => nc30 (a.trans b.symm)
        have hKc_conn : ∀ a b, K_compl a → K_compl b → Join G K_compl a b := fun a b ha hb =>
          comp_compl_of_shell_one hKout_conn sh0 ha.1 ha.2 hb.1 hb.2
        obtain ⟨x₂, px₂, _⟩ := LeafFiveProof.full_some_pair D'.f₂
        have x2Kc : K_compl x₂ := ⟨sP20 x₂ (by omega), nP20 x₂ (by omega)⟩
        have utKc : K_compl u_t := ⟨hu_t, fun m => nt0 u_t m u_t_t⟩
        have c_t : Can G (onSet K_compl ⊞ D'.P₂) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂ (hKc_conn x₂ u_t x2Kc utKc) u_t_t (fun h => nt_Kout h.1)
        have w1_ext : Can G (A_in ⊞ onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M3 ⊞ D'.P₃) (single r 1 ⊞ T_ext) := by
          rcases hhit with ⟨a, ja, ar⟩ | ⟨a, ja, aw3⟩
          · have nrMc : ¬ Mc r := fun h => by have := (sub0 r h.last).1.last; simp [O, D.root] at this
            have c_r : Can G (onSet Mc ⊞ single c 1) (single r 1) := go (Join.in_comp ja (.refl c0)) ar nrMc
            exact ((hAc2.left (onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M3 ⊞ D'.P₃)).more fun v => by
              simp only [addBoard]; omega).trans ((c_r.left T_ext).more fun v => by
                have hon : onSet Mc v + single c 1 v ≤ single c 2 v + onSet (fun v => Mc v ∧ v ≠ c) v := by
                  by_cases vc : v = c
                  · subst v; simp [onSet, single, Mc, Join.refl c0]
                  · by_cases mc : Mc v <;> simp [onSet, single, vc, mc]
                simp only [addBoard]; omega)
          · have nw3Mc : ¬ Mc D'.w₃ := fun h => by have := (sub0 D'.w₃ h.last).1.last; have := D'.f₃.door.2; unfold O at this; omega
            have c_w3 : Can G (onSet Mc ⊞ single c 1) (single D'.w₃ 1) := go (Join.in_comp ja (.refl c0)) aw3 nw3Mc
            obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D'.f₃
            have c3_w3 : Can G (onSet M3 ⊞ D'.P₃) (single D'.w₃ 1) :=
              (LeafFiveProof.can_half_door x₃h₃ D'.f₃.hw).more fun v => by
                have xh_ne : x₃ ≠ D'.h₃ := fun e => G.irrefl _ (e ▸ x₃h₃)
                by_cases vx : v = x₃
                · subst v; simp [addBoard, single, xh_ne]; omega
                · by_cases vh : v = D'.h₃
                  · subst v; simp [addBoard, onSet, single, M3, Join.refl h30, xh_ne.symm]
                  · simp [addBoard, single, vx, vh]
            have c_r := LeafFiveProof.can_join_door D'.f₃.door.1 c_w3 c3_w3
            exact ((hAc2.left (onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M3 ⊞ D'.P₃)).more fun v => by
              simp only [addBoard]; omega).trans ((c_r.left T_ext).more fun v => by
                have hon : onSet Mc v + single c 1 v ≤ single c 2 v + onSet (fun v => Mc v ∧ v ≠ c) v := by
                  by_cases vc : v = c
                  · subst v; simp [onSet, single, Mc, Join.refl c0]
                  · by_cases mc : Mc v <;> simp [onSet, single, vc, mc]
                simp only [addBoard]; omega)
        have wall : Can G ((A_in ⊞ onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M3 ⊞ D'.P₃) ⊞ (onSet K_compl ⊞ D'.P₂)) (single r 2) :=
          ((w1_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hon : onSet (fun v => Mc v ∧ v ≠ c) v + onSet M3 v + onSet K_compl v ≤ onSet K_rest v := by
          by_cases a : Mc v ∧ v ≠ c
          · have n3 : ¬ M3 v := disj_c3 v a.1
            have nk : ¬ K_compl v := fun k => k.2 a.1.last
            have ko := sub0 v a.1.last
            simp [onSet, a, n3, nk, K_rest, ko.1, ko.2]
          · by_cases b : M3 v
            · have nk : ¬ K_compl v := fun k => k.2 b.last
              have nmc : ¬ Mc v := fun h => disj_c3 v h b
              have vc : v ≠ c := fun e => disj_c3 c (.refl c0) (e ▸ b)
              have ko := sub0 v b.last
              simp [onSet, a, b, nk, nmc, K_rest, ko.1, ko.2, vc]
            · by_cases k : K_compl v
              · have nmc : ¬ Mc v := fun h => k.2 h.last
                have vc : v ≠ c := fun e => k.2 (e ▸ c0)
                simp [onSet, a, b, k, nmc, K_rest, k.1.1, k.1.2, vc]
              · simp [onSet, a, b, k]
        have := hcov0 v; simp only [addBoard]; omega
      let Mc : V → Prop := Join G M c
      let Mc' : V → Prop := Join G M' c
      by_cases hMc_r : ∃ a, Mc a ∧ G.adj a r
      · exact close_Mc_hit D M y hM_sub hM_nP2 hM_h3 hM_c hM_nt hshM hM_nc3
          (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩) hcov (.inl hMc_r)
      by_cases hMc_w3 : ∃ a, Mc a ∧ G.adj a D.w₃
      · exact close_Mc_hit D M y hM_sub hM_nP2 hM_h3 hM_c hM_nt hshM hM_nc3
          (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩) hcov (.inr hMc_w3)
      by_cases hMc'_r : ∃ a, Mc' a ∧ G.adj a r
      · exact close_Mc_hit (D.swap23 jh₃) M' y' hM'_sub hM'_nP3 hM'_h2 hM'_c hM'_nt hshM' hM'_nc2
          (fun v hv => ⟨(sP3_r v hv).1, (sP3_r v hv).2.1⟩) (fun v => by
            have := hcov v; dsimp only [K_rest, swap23]; omega) (.inl hMc'_r)
      by_cases hMc'_w2 : ∃ a, Mc' a ∧ G.adj a D.w₂
      · exact close_Mc_hit (D.swap23 jh₃) M' y' hM'_sub hM'_nP3 hM'_h2 hM'_c hM'_nt hshM' hM'_nc2
          (fun v hv => ⟨(sP3_r v hv).1, (sP3_r v hv).2.1⟩) (fun v => by
            have := hcov v; dsimp only [K_rest, swap23]; omega) (.inr hMc'_w2)
      exfalso
      rcases hnest with sub23 | sub32
      · exact hbig Mc y (fun v j => hM_sub v j.last) (.refl hM_c) hKy (fun j => hMy j.last)
          (fun a b ha ab kb nb => hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb))
          (fun a ha ar => hMc_r ⟨a, ha, ar⟩)
          (fun a ha aw2 => hMc'_w2 ⟨a, sub23 a ha, aw2⟩)
          (fun a ha aw3 => hMc_w3 ⟨a, ha, aw3⟩)
      · exact hbig Mc' y' (fun v j => hM'_sub v j.last) (.refl hM'_c) hKy' (fun j => hM'y' j.last)
          (fun a b ha ab kb nb => hshM' a b ha.last ab kb fun mb => nb (ha.tail ab mb))
          (fun a ha ar => hMc'_r ⟨a, ha, ar⟩)
          (fun a ha aw2 => hMc'_w2 ⟨a, ha, aw2⟩)
          (fun a ha aw3 => hMc_w3 ⟨a, sub32 a ha, aw3⟩)
  · -- `¬ Join G K_rest h₂ h₃`: split `K₂, K₃` and `C_t`!
    let K₂ : V → Prop := Join G K_rest D.h₂
    let K₃ : V → Prop := Join G K_rest D.h₃
    have disj23 : ∀ v, K₂ v → ¬ K₃ v := fun v a b => hj23_r (a.trans b.symm)
    obtain ⟨z₂, jz₂, z₂c⟩ := (hKout_conn D.h₂ c ⟨D.K_h₂, h2_nR⟩ ⟨cK, nc⟩).hit_first (Ne.symm ch2)
    obtain ⟨z₃, cz₃, jz₃⟩ := (hKout_conn c D.h₃ ⟨cK, nc⟩ ⟨jh₃, h3_nR⟩).leave_last ch3
    have z2K2 : K₂ z₂ := jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
    have z3K3 : K₃ z₃ := (jz₃.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
    by_cases ut2 : K₂ u_t
    · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
      have x2K2 : K₂ x₂ := (Join.refl h2Kr).tail (G.symm x₂h₂) (sP2_r x₂ (by omega))
      have c_t : Can G (onSet K₂ ⊞ D.P₂) (single t 1) :=
        LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans ut2) x2K2) u_t_t (fun h => nt_Kr h.last)
      have step_3 : Can G (single c 2 ⊞ onSet K₃ ⊞ D.P₃) (single r 1) :=
        (((Can.move cz₃).left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₃ (Join.in_comp z3K3.symm z3K3)).more fun v => by
            simp only [addBoard, K₃]; omega)
      have w3_ext : Can G (A_in ⊞ onSet K₃ ⊞ D.P₃) (single r 1 ⊞ T_ext) :=
        ((hAc2.left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((step_3.left T_ext).more fun v => by simp only [addBoard]; omega)
      have wall : Can G ((A_in ⊞ onSet K₃ ⊞ D.P₃) ⊞ (onSet K₂ ⊞ D.P₂)) (single r 2) :=
        ((w3_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
          simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
      refine Can.deliver.1 (wall.more fun v => ?_)
      have hon : onSet K₃ v + onSet K₂ v ≤ onSet K_rest v := by
        by_cases a : K₂ v
        · simp [onSet, a, disj23 v a, a.last]
        · by_cases b : K₃ v
          · simp [onSet, a, b, b.last]
          · simp [onSet, a, b]
      have := hcov v; dsimp only [K_rest] at hon; simp only [addBoard]; omega
    by_cases ut3 : K₃ u_t
    · obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D.f₃
      have x3K3 : K₃ x₃ := (Join.refl h3Kr).tail (G.symm x₃h₃) (sP3_r x₃ (by omega))
      have c_t : Can G (onSet K₃ ⊞ D.P₃) (single t 1) :=
        LeafFiveProof.FFFH.comp_send_rim D.P₃ px₃ (Join.in_comp (x3K3.symm.trans ut3) x3K3) u_t_t (fun h => nt_Kr h.last)
      have step_2 : Can G (single c 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
        (((Can.move (G.symm z₂c)).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
            simp only [addBoard, K₂]; omega)
      have w2_ext : Can G (A_in ⊞ onSet K₂ ⊞ D.P₂) (single r 1 ⊞ T_ext) :=
        ((hAc2.left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((step_2.left T_ext).more fun v => by simp only [addBoard]; omega)
      have wall : Can G ((A_in ⊞ onSet K₂ ⊞ D.P₂) ⊞ (onSet K₃ ⊞ D.P₃)) (single r 2) :=
        ((w2_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
          simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
      refine Can.deliver.1 (wall.more fun v => ?_)
      have hon : onSet K₂ v + onSet K₃ v ≤ onSet K_rest v := by
        by_cases a : K₂ v
        · simp [onSet, a, disj23 v a, a.last]
        · by_cases b : K₃ v
          · simp [onSet, a, b, b.last]
          · simp [onSet, a, b]
      have := hcov v; dsimp only [K_rest] at hon; simp only [addBoard]; omega
    -- Also check if `K₂ ~ t` or `K₃ ~ t` (so `Kr_sub := K₂ ∪ K₃` truly misses `t`!)
    by_cases k2t : ∃ u, K₂ u ∧ G.adj u t
    · obtain ⟨u, hu, ut⟩ := k2t
      obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
      have x2K2 : K₂ x₂ := (Join.refl h2Kr).tail (G.symm x₂h₂) (sP2_r x₂ (by omega))
      have c_t : Can G (onSet K₂ ⊞ D.P₂) (single t 1) :=
        LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans hu) x2K2) ut (fun h => nt_Kr h.last)
      have step_3 : Can G (single c 2 ⊞ onSet K₃ ⊞ D.P₃) (single r 1) :=
        (((Can.move cz₃).left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₃ (Join.in_comp z3K3.symm z3K3)).more fun v => by
            simp only [addBoard, K₃]; omega)
      have w3_ext : Can G (A_in ⊞ onSet K₃ ⊞ D.P₃) (single r 1 ⊞ T_ext) :=
        ((hAc2.left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((step_3.left T_ext).more fun v => by simp only [addBoard]; omega)
      have wall : Can G ((A_in ⊞ onSet K₃ ⊞ D.P₃) ⊞ (onSet K₂ ⊞ D.P₂)) (single r 2) :=
        ((w3_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
          simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
      refine Can.deliver.1 (wall.more fun v => ?_)
      have hon : onSet K₃ v + onSet K₂ v ≤ onSet K_rest v := by
        by_cases a : K₂ v
        · simp [onSet, a, disj23 v a, a.last]
        · by_cases b : K₃ v
          · simp [onSet, a, b, b.last]
          · simp [onSet, a, b]
      have := hcov v; dsimp only [K_rest] at hon; simp only [addBoard]; omega
    by_cases k3t : ∃ u, K₃ u ∧ G.adj u t
    · obtain ⟨u, hu, ut⟩ := k3t
      obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D.f₃
      have x3K3 : K₃ x₃ := (Join.refl h3Kr).tail (G.symm x₃h₃) (sP3_r x₃ (by omega))
      have c_t : Can G (onSet K₃ ⊞ D.P₃) (single t 1) :=
        LeafFiveProof.FFFH.comp_send_rim D.P₃ px₃ (Join.in_comp (x3K3.symm.trans hu) x3K3) ut (fun h => nt_Kr h.last)
      have step_2 : Can G (single c 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
        (((Can.move (G.symm z₂c)).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
            simp only [addBoard, K₂]; omega)
      have w2_ext : Can G (A_in ⊞ onSet K₂ ⊞ D.P₂) (single r 1 ⊞ T_ext) :=
        ((hAc2.left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((step_2.left T_ext).more fun v => by simp only [addBoard]; omega)
      have wall : Can G ((A_in ⊞ onSet K₂ ⊞ D.P₂) ⊞ (onSet K₃ ⊞ D.P₃)) (single r 2) :=
        ((w2_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
          simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
      refine Can.deliver.1 (wall.more fun v => ?_)
      have hon : onSet K₂ v + onSet K₃ v ≤ onSet K_rest v := by
        by_cases a : K₂ v
        · simp [onSet, a, disj23 v a, a.last]
        · by_cases b : K₃ v
          · simp [onSet, a, b, b.last]
          · simp [onSet, a, b]
      have := hcov v; dsimp only [K_rest] at hon; simp only [addBoard]; omega
    let C_t : V → Prop := Join G K_rest u_t
    let K23 : V → Prop := fun v => K₂ v ∨ K₃ v
    have disj_t2 : ∀ v, C_t v → ¬ K₂ v := fun v a b => ut2 (b.trans a.symm)
    have disj_t3 : ∀ v, C_t v → ¬ K₃ v := fun v a b => ut3 (b.trans a.symm)
    obtain ⟨z_t, czt, jzt⟩ := (hKout_conn c u_t ⟨cK, nc⟩ hu_t).leave_last (Ne.symm ut_c)
    have ztCt : C_t z_t := (jzt.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
    have step_t : Can G (single c 2 ⊞ onSet C_t) (single t 1) :=
      (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
        ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => nt_Kr h.last)).more fun v => by
          simp only [addBoard, C_t]; omega)
    have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
      ((hAc2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
        (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
    refine hrest_close (C_t := C_t) (Kr_sub := K23)
      (fun _ h => h.elim (fun j => j.last) (fun j => j.last))
      (.inl (.refl h2Kr)) (.inr (.refl h3Kr))
      (fun v hv => .inl ((Join.refl h2Kr).tail (G.symm (D.f₂.near v hv)) (sP2_r v hv)))
      (fun v hv => .inr ((Join.refl h3Kr).tail (G.symm (D.f₃.near v hv)) (sP3_r v hv)))
      (fun u v hu uv kv nrv vc => hu.elim (fun j => .inl (j.tail uv ⟨kv, nrv, vc⟩)) (fun j => .inr (j.tail uv ⟨kv, nrv, vc⟩)))
      ⟨z₂, (Join.in_comp z2K2 (.refl h2Kr)).mono fun _ h => .inl h, z₂c⟩
      ⟨z₃, (Join.in_comp z3K3 (.refl h3Kr)).mono fun _ h => .inr h, G.symm cz₃⟩
      (fun ⟨u, hu, ut⟩ => hu.elim (fun j => k2t ⟨u, j, ut⟩) (fun j => k3t ⟨u, j, ut⟩))
      w1 fun v => by
        by_cases a : C_t v
        · have n23 : ¬ K23 v := fun h => h.elim (disj_t2 v a) (disj_t3 v a)
          have hv : D.K v ∧ ¬ R v ∧ v ≠ c := a.last
          simp [onSet, a, n23, hv]
        · by_cases b : K23 v
          · have hv : D.K v ∧ ¬ R v ∧ v ≠ c := b.elim (fun j => j.last) (fun j => j.last)
            simp [onSet, a, b, hv]
          · simp [onSet, a, b]

/-- Reindexing `(P₁, P₂, P₃) ↦ (P₂, P₃, P₁)` for applying `two_full_win_rest_4` to `(P₂, P₃)`. -/
def rot231 (D : FFFHs G r C) (jh₃ : D.K D.h₃) : FFFHs G r C :=
  D.swap12.swap23 (D.j12.symm.trans jh₃)

/-- If `K_rest := K \ (R ∪ {c})` misses `z`, then `onSet K_rest ⊞ P₂ ⊞ P₃ → r (1)` WITHOUT using `E c`! -/
theorem rest_wins_one_K23 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R : V → Prop} {c : V}
    (cK : D.K c) (nc : ¬ R c)
    (exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c)
    (no2 : ∀ u, R u → ¬ G.adj u D.w₂) (no3 : ∀ u, R u → ¬ G.adj u D.w₃)
    (noz : ∀ u, D.K u → ¬ R u → u ≠ c → ¬ G.adj u D.z) :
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
      dsimp only [K_rest]
      by_cases e : v = c
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  by_cases p3c : 1 ≤ D.P₃ c
  · have p3c2 : 2 ≤ D.P₃ c := by have := D.f₃.even c; omega
    obtain ⟨z₂, cz₂, jz₂⟩ := (hKout_conn c D.h₂ ⟨cK, nc⟩ ⟨D.K_h₂, h2nR⟩).leave_last ch2
    exact (((Can.move cz₂).left (onSet K_rest ⊞ D.P₂)).trans
      ((LeafFiveProof.full_win_with_extra D.f₂ (jz₂.mono (Q := K_rest) fun _ h => ⟨h.1.1, h.1.2, h.2⟩)).more fun v => by
        simp only [addBoard]; omega)).more fun v => by
      dsimp only [K_rest]
      by_cases e : v = c
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  have h2Kr : K_rest D.h₂ := ⟨D.K_h₂, h2nR, Ne.symm ch2⟩
  have h3Kr : K_rest D.h₃ := ⟨jh₃, h3nR, Ne.symm ch3⟩
  have sP2 : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv =>
    ⟨D.sP₂_K v hv, fun rv => ch2 (exitK v D.h₂ rv (D.f₂.near v hv) D.K_h₂ h2nR).symm, fun e => p2c (e ▸ hv)⟩
  have sP3 : ∀ v, 1 ≤ D.P₃ v → K_rest v := fun v hv =>
    ⟨D.sP₃_K jh₃ v hv, fun rv => ch3 (exitK v D.h₃ rv (D.f₃.near v hv) jh₃ h3nR).symm, fun e => p3c (e ▸ hv)⟩
  obtain ⟨z₂, jz₂, z₂c⟩ := (hKout_conn D.h₂ c ⟨D.K_h₂, h2nR⟩ ⟨cK, nc⟩).hit_first (Ne.symm ch2)
  obtain ⟨z₃, cz₃, jz₃⟩ := (hKout_conn c D.h₃ ⟨cK, nc⟩ ⟨jh₃, h3nR⟩).leave_last ch3
  have cr : c ≠ r := fun e => by have := cK.last; rw [e] at this; simp [O, D.root] at this
  exact (D.rot231 jh₃).two_full_win_rest_4 (K_rest := K_rest) (c := c)
    (fun v hv => D.j12.symm.trans hv.1) (fun h => h.2.2 rfl) cr h2Kr h3Kr sP2 sP3
    (fun u v hu uv => by
      by_cases kv : D.K v
      · by_cases vc : v = c
        · exact .inr (.inl vc)
        · by_cases rv : R v
          · exact absurd (exitK v u rv (G.symm uv) hu.1 hu.2.1) hu.2.2
          · exact .inl ⟨kv, rv, vc⟩
      · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hu.1.tail uv ov)
        rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr (.inl rfl))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
        · exact absurd uv (noz u hu.1 hu.2.1 hu.2.2))
    ⟨z₂, jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩, z₂c⟩
    ⟨z₃, (jz₃.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm, cz₃⟩

/-- **Universal `L2` closer at cut vertex `c` for `K23`:**
    Given a maximal cut `(R, c)` in `K`, and `S_in ⊇ R ∪ {z}` (disjoint from `K \ R`) holding `P₁, x₄`
    (`r, c, AllD4 ∉ S_in`, `ex : S_in → S_in ∨ c ∨ AllD4`), delivers `2` to `r` via `L2` + `max_cut_delivers_K23`
    + `close_w2_K23` + `close_c2_target_K23`! -/
theorem close_L2_K23 (D : FFFHs G r C) (jh₃ : D.K D.h₃) {R S_in : V → Prop} {c : V}
    (cK : D.K c) (nc : ¬ R c)
    (exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c)
    (no2 : ∀ u, R u → ¬ G.adj u D.w₂) (no3 : ∀ u, R u → ¬ G.adj u D.w₃)
    (hbig : ∀ (M_s : V → Prop) (ys : V),
      (∀ v, M_s v → D.K v ∧ ¬ R v) → M_s c → (D.K ys ∧ ¬ R ys) → ¬ M_s ys →
      (∀ a b, M_s a → G.adj a b → (D.K b ∧ ¬ R b) → ¬ M_s b → b = ys) →
      (∀ a, M_s a → ¬ G.adj a r) → (∀ a, M_s a → ¬ G.adj a D.w₂) → (∀ a, M_s a → ¬ G.adj a D.w₃) → False)
    (subR : ∀ v, R v → S_in v) (hz_in : S_in D.z)
    (nrS : ¬ S_in r) (ncS : ¬ S_in c) (disjS : ∀ v, S_in v → ¬ D.AllD4 v)
    (disj_S_out : ∀ v, S_in v → ¬ (D.K v ∧ ¬ R v))
    (exS : ∀ u v, S_in u → G.adj u v → S_in v ∨ v = c ∨ D.AllD4 v)
    (sP1 : ∀ v, 1 ≤ D.P₁ v → S_in v) (x4S : S_in D.x₄)
    (hcov_in : ∀ v, (onSet (fun x => S_in x ∧ x ≠ D.z) ⊞ D.P₁ ⊞ single D.x₄ 2) v +
      onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₃ v ≤ C v) :
    Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_rest : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  let S_in_O : V → Prop := fun x => S_in x ∧ x ≠ D.z
  let A_in : Board V := onSet S_in_O ⊞ D.P₁ ⊞ single D.x₄ 2 ⊞ single c 1
  have cr : c ≠ r := fun e => by have := cK.last; rw [e] at this; simp [O, D.root] at this
  have dc : ¬ D.AllD4 c := fun h => by have := cK.last; have := D.allD4_zero h; unfold O at this; omega
  have hcov_A_Krest : ∀ v, A_in v + onSet K_rest v + D.P₂ v + D.P₃ v ≤ C v := fun v => by
    have hc := hcov_in v
    by_cases vc : v = c
    · subst v
      have nS : ¬ S_in_O c := fun h => ncS h.1
      have nKr : ¬ K_rest c := fun h => h.2.2 rfl
      have hP1c : D.P₁ c = 0 := Classical.byContradiction fun h => ncS (sP1 c (by omega))
      have cx4 : c ≠ D.x₄ := fun e => ncS (e ▸ x4S)
      have hCovC := D.cover c; have oC := cK.last
      simp only [A_in, addBoard, onSet, single, if_neg nS, hP1c, if_neg cx4, if_true, if_neg nKr] at hc ⊢
      simp only [onSet, if_pos oC, hP1c, single, if_neg cx4] at hCovC; omega
    · simp only [A_in, addBoard, single, if_neg vc] at hc ⊢; omega
  have hsuppA : ∀ v, 1 ≤ A_in v → S_in v ∨ v = c ∨ D.AllD4 v := fun v hv => by
    by_cases sv : S_in v; · exact .inl sv
    by_cases vc : v = c; · exact .inr (.inl vc)
    exfalso
    have nS : ¬ S_in_O v := fun h => sv h.1
    have np1 : D.P₁ v = 0 := Classical.byContradiction fun h => sv (sP1 v (by omega))
    have nx4 : v ≠ D.x₄ := fun e => sv (e ▸ x4S)
    simp [A_in, addBoard, onSet, single, nS, np1, nx4, vc] at hv
  have hsol : Solves G (A_in ⊞ onSet (fun v => v ≠ r ∧ ¬ S_in v ∧ v ≠ c ∧ ¬ D.AllD4 v)) r := by
    let U : Board V := (fun v => D.P₁ v / 2) ⊞ single D.x₄ 1
    have hbar := upN_barrier D.up U D.AllE5 D.allE5_nr (by
      have mU : mass G U = 3 := by
        simp only [U, mass_add, mass_single]
        show total G.verts (fun v => D.P₁ v / 2) + 1 = 3
        rw [half_four D.f₁.four D.f₁.even]
      have := D.sites_allE5; omega)
    refine delivers_mono (G := G) (fun v => ?_) hbar
    have h2U : 2 * U v = D.P₁ v + single D.x₄ 2 v := by
      have ev := D.f₁.even v; simp only [U, addBoard, Nat.mul_add, two_mul_single_7b]; omega
    rw [h2U]
    by_cases re5 : v = r ∨ D.AllE5 v
    · simp only [A_in, addBoard, if_pos re5]; omega
    · have vr : v ≠ r := fun e => re5 (.inl e)
      have vz : v ≠ D.z := fun e => re5 (.inr (.inr (.inr (.inr (.inr e)))))
      have nd4 : ¬ D.AllD4 v := fun d => re5 (.inr (d.elim .inl (fun d => d.elim (fun e => .inr (.inl e))
        (fun d => d.elim (fun e => .inr (.inr (.inl e))) (fun e => .inr (.inr (.inr (.inl e))))))))
      by_cases sv : S_in v
      · have hso : S_in_O v := ⟨sv, vz⟩
        simp only [A_in, addBoard, onSet, if_neg re5, if_pos hso]; omega
      · by_cases vc : v = c
        · subst v; simp only [A_in, addBoard, single, if_neg re5, if_true]; omega
        · have so : v ≠ r ∧ ¬ S_in v ∧ v ≠ c ∧ ¬ D.AllD4 v := ⟨vr, sv, vc, nd4⟩
          simp only [A_in, addBoard, onSet, if_neg re5, if_pos so]; omega
  have noz_Krest : ∀ u, D.K u → ¬ R u → u ≠ c → ¬ G.adj u D.z := fun u ku nru uc uz => by
    rcases exS D.z u hz_in (G.symm uz) with su | rfl | hd
    · exact disj_S_out u su ⟨ku, nru⟩
    · exact uc rfl
    · have := ku.last; have := D.allD4_zero hd; unfold O at this; omega
  let OutC : V → Prop := fun v => v = c ∨ (v ≠ r ∧ ¬ S_in v ∧ v ≠ c ∧ ¬ D.AllD4 v)
  have outC_in_Kout : ∀ {u}, Join G OutC c u → K_out u := by
    intro u ju
    induction ju with
    | refl _ => exact ⟨cK, nc⟩
    | @tail a b _ xy hy ih =>
      rcases hy with bc | ⟨br, nSb, _, nDb⟩
      · exact bc ▸ ⟨cK, nc⟩
      · have ob : D.O b := Classical.byContradiction fun no => by
          have cb : C b = 0 := (D.not_O_iff_zero b).1 no
          rcases D.only_zero b cb with rfl | rfl | rfl | rfl | rfl | rfl
          · exact br rfl
          · exact nDb (.inl rfl)
          · exact nDb (.inr (.inl rfl))
          · exact nDb (.inr (.inr (.inl rfl)))
          · exact nDb (.inr (.inr (.inr rfl)))
          · exact nSb hz_in
        exact ⟨ih.1.tail xy ob, fun rb => nSb (subR b rb)⟩
  have hrest_close_common : ∀ {C_t Kr_sub : V → Prop},
      (∀ v, Kr_sub v → D.K v ∧ ¬ R v ∧ v ≠ c) → Kr_sub D.h₂ → Kr_sub D.h₃ →
      (∀ v, 1 ≤ D.P₂ v → Kr_sub v) → (∀ v, 1 ≤ D.P₃ v → Kr_sub v) →
      (∀ u v, Kr_sub u → G.adj u v → D.K v → ¬ R v → v ≠ c → Kr_sub v) →
      (∃ u, Join G Kr_sub D.h₂ u ∧ G.adj u c) → (∃ u, Join G Kr_sub D.h₃ u ∧ G.adj u c) →
      Can G (A_in ⊞ onSet C_t) (single r 1) →
      (∀ v, onSet C_t v + onSet Kr_sub v ≤ onSet K_rest v) →
      Delivers G C r 2 := by
    intro C_t Kr_sub subK h2K h3K sP2 sP3 closed ⟨u₂, ju₂, u₂c⟩ ⟨u₃, ju₃, u₃c⟩ w1 hsum
    have w2 : Can G (onSet Kr_sub ⊞ D.P₂ ⊞ D.P₃) (single r 1) :=
      (D.rot231 jh₃).two_full_win_rest_4 (K_rest := Kr_sub) (c := c)
        (fun v hv => D.j12.symm.trans (subK v hv).1) (fun h => (subK c h).2.2 rfl) cr h2K h3K sP2 sP3
        (fun u v hu uv => by
          have hku := subK u hu
          by_cases kv : D.K v
          · by_cases vc : v = c
            · exact .inr (.inl vc)
            · by_cases rv : R v
              · exact absurd (exitK v u rv (G.symm uv) hku.1 hku.2.1) hku.2.2
              · exact .inl (closed u v hu uv kv rv vc)
          · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hku.1.tail uv ov)
            rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
            · exact absurd uv (noz_Krest u hku.1 hku.2.1 hku.2.2))
        ⟨u₂, ju₂, u₂c⟩ ⟨u₃, ju₃, G.symm u₃c⟩
    exact D.deliver_of_can w1 w2 fun v => by
      have := hcov_A_Krest v; have := hsum v; simp only [addBoard]; omega
  rcases split_cut_vertex_reach nrS D.allD4_nr cr ncS dc disjS exS hsuppA hsol with
    ⟨w, hw, hAw2⟩ | hAc4 | ⟨hAc2, ⟨u_r, ju_r, u_rr⟩⟩ | ⟨w, hw, hAcw, ⟨u_w, ju_w, u_ww⟩⟩
  · -- Outcome 1: `A_in → single w 2 → r (1)` + `rest_wins_one_K23`!
    have w1 : Can G A_in (single r 1) := hAw2.trans (Can.move (D.allD4_adj_r hw))
    have w2 : Can G (onSet K_rest ⊞ D.P₂ ⊞ D.P₃) (single r 1) :=
      D.rest_wins_one_K23 jh₃ cK nc exitK no2 no3 noz_Krest
    exact D.deliver_of_can w1 w2 fun v => by have := hcov_A_Krest v; simp only [addBoard]; omega
  · -- Outcome 2: `A_in → single c 4` + `max_cut_delivers_K23`!
    have hdel := D.max_cut_delivers_K23 jh₃ cK nc exitK no2 no3 hbig
    have tot := (hAc4.left (onSet K_rest ⊞ D.P₂ ⊞ D.P₃)).trans
      ((Can.deliver.2 hdel).more fun v => by dsimp only [K_rest]; simp only [addBoard]; omega)
    exact Can.deliver.1 (tot.more fun v => by have := hcov_A_Krest v; simp only [addBoard]; omega)
  · -- Outcome 3: `A_in → single c 2` and `u_r ∈ K_out` touches `r`!
    refine D.close_c2_target_K23 jh₃ cK nc exitK no2 no3 hbig (A_in := A_in) (T_ext := fun _ => 0) (t := r)
      (.inl rfl)
      (hAc2.less fun v => by simp [addBoard])
      ((Can.refl (G := G) (single r 1)).more fun v => by simp [addBoard])
      (fun _ => (Can.refl (G := G) (single r 2)).more fun v => by simp [addBoard])
      hcov_A_Krest
      (fun subK h2K h3K sP2 sP3 closed c2 c3 _ w1 hsum =>
        hrest_close_common subK h2K h3K sP2 sP3 closed c2 c3 w1 hsum)
      (outC_in_Kout ju_r) u_rr
  · -- Outcome 4: `A_in → single c 2 ⊞ single w 1` and `u_w ∈ K_out` touches `w ∈ AllD4`!
    have hu_w : K_out u_w := outC_in_Kout ju_w
    rcases hw with rfl | rfl | rfl | rfl
    · exact D.close_c2_target_K23 jh₃ cK nc exitK no2 no3 hbig (A_in := A_in) (T_ext := single D.w₁ 1) (t := D.w₁)
        (.inr (.inl rfl)) hAcw
        (LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (Can.refl _))
        (fun h => absurd h D.w_ne_r.1)
        hcov_A_Krest
        (fun subK h2K h3K sP2 sP3 closed c2 c3 _ w1 hsum =>
          hrest_close_common subK h2K h3K sP2 sP3 closed c2 c3 w1 hsum)
        hu_w u_ww
    · exact D.close_w2_K23 jh₃ cK nc exitK no2 no3 hAcw hcov_A_Krest
    · exact (D.swap23 jh₃).close_w2_K23 D.K_h₂ cK nc exitK no3 no2 hAcw fun v => by
        have := hcov_A_Krest v; change A_in v + onSet K_rest v + D.P₃ v + D.P₂ v ≤ C v; omega
    · exact D.close_c2_target_K23 jh₃ cK nc exitK no2 no3 hbig (A_in := A_in) (T_ext := single D.w₄ 1) (t := D.w₄)
        (.inr (.inr (.inl rfl))) hAcw
        (LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) (Can.refl _))
        (fun h => absurd h D.w_ne_r.2.2.2)
        hcov_A_Krest
        (fun subK h2K h3K sP2 sP3 closed c2 c3 _ w1 hsum =>
          hrest_close_common subK h2K h3K sP2 sP3 closed c2 c3 w1 hsum)
        hu_w u_ww

/-! ## Section 2: Case `7B-4` (`K h₃ ∧ K h₄`, all 4 hubs in `K`) -/

/-- A 1-vertex cut `c` inside `K` separating `P₁ ⊞ single x₄ 2` from `{r, w₂, w₃}`. -/
structure GoodCut7B4 (D : FFFHs G r C) (U : V → Prop) (c : V) : Prop where
  sub : ∀ v, U v → D.K v
  has1 : ∀ v, 1 ≤ D.P₁ v → U v
  has4 : U D.x₄
  cK : D.K c
  nc : ¬ U c
  exitK : ∀ u v, U u → G.adj u v → D.K v → ¬ U v → v = c
  noR : ∀ u, U u → ¬ G.adj u r
  no2 : ∀ u, U u → ¬ G.adj u D.w₂
  no3 : ∀ u, U u → ¬ G.adj u D.w₃

theorem goodCut7B4_or_win (D : FFFHs G r C) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄) :
    Delivers G C r 2 ∨ ∃ U c, GoodCut7B4 D U c := by
  classical
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₂ ∨ v = D.w₃
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := fun v => D.P₁ v / 2 + single D.x₄ 1 v
  have x4K : D.K D.x₄ := jh₄.tail (G.symm D.x₄h₄) D.O_x₄
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have cv : C v = 0 := by
      rcases hs with rfl | rfl | rfl
      · exact D.root
      · exact D.f₂.door.2
      · exact D.f₃.door.2
    have c := D.cover v
    by_cases vx : v = D.x₄
    · subst v; simp [single] at c; omega
    · simp [sup, single, vx]; omega
  rcases menger_cap (G := G) sup cs D.K Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨R, hR0, hcut⟩
  · left
    have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₂ ∨ v = D.w₃ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₂ ∨ v = D.w₃ <;> simp [Sink, h]).trans mhit
    refine LeafFiveProof.flow2_wins D.f₂ D.f₃ D.dw₂₃ D.dh₂₃ D.root sup D.K (fun v => ?_) m madj mstop mhit' mcap mbal
    have cov := D.cover v; have e1 := D.f₁.even v
    have h2x : 2 * single D.x₄ 1 v = single D.x₄ 2 v := two_mul_single_7b D.x₄ v
    simp only [sup]
    by_cases hv : D.K v
    · have ov := hv.last; simp only [O] at ov; simp only [onSet, if_pos ov] at cov; rw [if_pos hv]; omega
    · rw [if_neg hv]; omega
  · right
    let U : V → Prop := fun v => R v ∧ D.K v
    have sup_in_K : ∀ v, 1 ≤ sup v → D.K v := fun v hv => by
      simp only [sup] at hv
      by_cases h1 : 1 ≤ D.P₁ v
      · exact D.sP₁_K v h1
      · by_cases vx : v = D.x₄
        · subst v; exact x4K
        · simp [single, vx] at hv; omega
    have cutU : total G.verts (fun v => if ¬ U v then sup v else 0) +
        sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) +
        (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) ≤ 1 := by
      have s1 : total G.verts (fun v => if ¬ U v then sup v else 0) =
          total G.verts (fun v => if ¬ R v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases hv : 1 ≤ sup v
          · have kv := sup_in_K v hv
            by_cases rv : R v <;> simp [U, rv, kv]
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
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (D.K w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        have nr_K : ¬ D.K r := fun k => by have := k.last; simp [O, D.root] at this
        have nw2_K : ¬ D.K D.w₂ := fun k => by have := k.last; have := D.f₂.door.2; unfold O at this; omega
        have nw3_K : ¬ D.K D.w₃ := fun k => by have := k.last; have := D.f₃.door.2; unfold O at this; omega
        by_cases wr : w = r
        · subst w; have hnr : ¬ R r := fun hr => hR0 r hr (.inl rfl)
          simp only [nr_K, D.w_ne_r.2.1.symm, D.w_ne_r.2.2.1.symm, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ u, U u ∧ G.adj u r
          · obtain ⟨u, hu, ur⟩ := ex
            have h1 : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩
            have h2 : ¬ R r ∧ ∃ u, R u ∧ G.adj u r := ⟨hnr, u, hu.1, ur⟩
            have hs : Sink r := .inl rfl
            simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_pos rfl]; omega
          · simp only [if_neg ex]; omega
        · by_cases ww2 : w = D.w₂
          · subst w; have hnw : ¬ R D.w₂ := fun hr => hR0 D.w₂ hr (.inr (.inl rfl))
            simp only [nw2_K, D.w_ne_r.2.1, D.dw₂₃, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, U u ∧ G.adj u D.w₂
            · obtain ⟨u, hu, uw⟩ := ex
              have h1 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩
              have h2 : ¬ R D.w₂ ∧ ∃ u, R u ∧ G.adj u D.w₂ := ⟨hnw, u, hu.1, uw⟩
              have hs : Sink D.w₂ := .inr (.inl rfl)
              simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww3 : w = D.w₃
            · subst w; have hnw : ¬ R D.w₃ := fun hr => hR0 D.w₃ hr (.inr (.inr rfl))
              simp only [nw3_K, D.w_ne_r.2.2.1, D.dw₂₃.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, U u ∧ G.adj u D.w₃
              · obtain ⟨u, hu, uw⟩ := ex
                have h1 : ∃ u, U u ∧ G.adj u D.w₃ := ⟨u, hu, uw⟩
                have h2 : ¬ R D.w₃ ∧ ∃ u, R u ∧ G.adj u D.w₃ := ⟨hnw, u, hu.1, uw⟩
                have hs : Sink D.w₃ := .inr (.inr rfl)
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.2.1]; omega
              · simp only [if_neg ex]; omega
            · simp only [wr, ww2, ww3, if_false]
              by_cases hw : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w
              · obtain ⟨nuw, kw, u, hu, uw⟩ := hw
                have h1 : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w := ⟨nuw, kw, u, hu, uw⟩
                have nrw : ¬ R w := fun hr => nuw ⟨hr, kw⟩
                have h2 : ¬ R w ∧ ∃ u, R u ∧ G.adj u w := ⟨nrw, u, hu.1, uw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww2 ww3)
                simp only [if_pos h1, if_pos h2, if_neg ns, if_pos kw]; omega
              · simp only [if_neg hw]; omega
      omega
    have tot_sup : total G.verts sup = 3 := by
      show total G.verts (fun v => D.P₁ v / 2 + single D.x₄ 1 v) = 3
      rw [total_add, half_four D.f₁.four D.f₁.even]
      have ms : total G.verts (single D.x₄ 1) = 1 := mass_single (G := G) D.x₄ 1
      omega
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
    refine ⟨U, c, fun v hv => hv.2, fun v hv => ?_, ?_, cK, ncU, ?_, ?_, ?_, ?_⟩
    · apply Classical.byContradiction; intro nv
      have hs := sup_zero v nv; have := D.f₁.even v; simp only [sup] at hs; omega
    · apply Classical.byContradiction; intro nv
      have hs := sup_zero D.x₄ nv; simp [sup, single] at hs
    · intro u v hu uv kv nv
      apply Classical.byContradiction; intro vc
      have h1 := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) c_in_bd
      have h2 := sites_drop (G := G)
        (p := fun w => (¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) ∧ w ≠ c) (a := v) ⟨⟨nv, kv, u, hu, uv⟩, vc⟩
      omega
    · intro u hu ur; have h : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩; rw [if_pos h] at cutU; omega
    · intro u hu uw; have h : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩; rw [if_pos h] at cutU; omega
    · intro u hu uw; have h : ∃ u, U u ∧ G.adj u D.w₃ := ⟨u, hu, uw⟩; rw [if_pos h] at cutU; omega

theorem exists_max_goodCut7B4 (D : FFFHs G r C) (ex : ∃ U c, GoodCut7B4 D U c) :
    ∃ U c, GoodCut7B4 D U c ∧ ∀ U' c', GoodCut7B4 D U' c' → sites G U' ≤ sites G U := by
  classical
  have aux : ∀ k, ∀ U c, GoodCut7B4 D U c → G.order - sites G U ≤ k →
      ∃ U' c', GoodCut7B4 D U' c' ∧ ∀ U'' c'', GoodCut7B4 D U'' c'' → sites G U'' ≤ sites G U' := by
    intro k
    induction k with
    | zero =>
      intro U c g hk
      refine ⟨U, c, g, fun U' c' _ => ?_⟩
      have b1 : sites G U' ≤ G.order := by
        have := total_le_total (xs := G.verts) (f := fun v => if U' v then 1 else 0) (g := fun _ => 1)
          (fun _ _ => by split <;> omega)
        have o := LeafFiveProof.FFFH.total_ones_eq_order (G := G)
        unfold sites; omega
      omega
    | succ k ih =>
      intro U c g hk
      by_cases best : ∀ U' c', GoodCut7B4 D U' c' → sites G U' ≤ sites G U
      · exact ⟨U, c, g, best⟩
      · have ex' : ∃ U' c', GoodCut7B4 D U' c' ∧ sites G U < sites G U' := by
          apply Classical.byContradiction; intro no
          exact best fun U' c' g' => Nat.le_of_not_lt fun lt => no ⟨U', c', g', lt⟩
        obtain ⟨U', c', g', lt⟩ := ex'
        exact ih U' c' g' (by omega)
  obtain ⟨U, c, g⟩ := ex
  exact aux (G.order - sites G U) U c g (Nat.le_refl _)

theorem hbig_of_max7B4 (D : FFFHs G r C) {U₁ : V → Prop} {c₁ : V}
    (g₁ : GoodCut7B4 D U₁ c₁) (hmax : ∀ U' c', GoodCut7B4 D U' c' → sites G U' ≤ sites G U₁) :
    ∀ (M_s : V → Prop) (ys : V),
      (∀ v, M_s v → D.K v ∧ ¬ U₁ v) → M_s c₁ → (D.K ys ∧ ¬ U₁ ys) → ¬ M_s ys →
      (∀ a b, M_s a → G.adj a b → (D.K b ∧ ¬ U₁ b) → ¬ M_s b → b = ys) →
      (∀ a, M_s a → ¬ G.adj a r) → (∀ a, M_s a → ¬ G.adj a D.w₂) → (∀ a, M_s a → ¬ G.adj a D.w₃) → False := by
  classical
  intro M_s ys subM c1M ysOut nysM shM noR no2 no3
  let U' : V → Prop := fun v => U₁ v ∨ M_s v
  have g' : GoodCut7B4 D U' ys := by
    refine ⟨fun v hv => hv.elim (g₁.sub v) (fun h => (subM v h).1),
      fun v hv => .inl (g₁.has1 v hv), .inl g₁.has4, ysOut.1, fun h => h.elim ysOut.2 nysM, ?_, ?_, ?_, ?_⟩
    · intro a b ha ab kb nb
      have nb1 : ¬ U₁ b := fun h => nb (.inl h)
      have nbm : ¬ M_s b := fun h => nb (.inr h)
      rcases ha with ha1 | ham
      · exact absurd ((g₁.exitK a b ha1 ab kb nb1) ▸ c1M) nbm
      · exact shM a b ham ab ⟨kb, nb1⟩ nbm
    · intro a ha ar; exact ha.elim (fun h => g₁.noR a h ar) (fun h => noR a h ar)
    · intro a ha aw; exact ha.elim (fun h => g₁.no2 a h aw) (fun h => no2 a h aw)
    · intro a ha aw; exact ha.elim (fun h => g₁.no3 a h aw) (fun h => no3 a h aw)
  have strict : sites G U₁ < sites G U' := by
    have d := sites_drop (G := G) (p := U') (a := c₁) (.inr c1M)
    have le : sites G U₁ ≤ sites G (fun v => U' v ∧ v ≠ c₁) :=
      sites_mono fun v hv => ⟨.inl hv, fun e => g₁.nc (e ▸ hv)⟩
    omega
  have := hmax U' ys g'; omega

/-- **Key Cut Case for `7B-4` (`cut_case_7B4`):**
    Given a maximal `GoodCut7B4 D U₁ c₁` and `GoodCut7B4 D.swap12 U₂ c₂` with `(U₂ c₁ ∨ c₁ = c₂)`
    and `¬ U₁ c₂`, proves `Delivers G C r 2`! -/
theorem cut_case_7B4 (D : FFFHs G r C) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {U₁ U₂ : V → Prop} {c₁ c₂ : V}
    (g₁ : GoodCut7B4 D U₁ c₁) (hmax : ∀ U' c', GoodCut7B4 D U' c' → sites G U' ≤ sites G U₁)
    (g₂ : GoodCut7B4 D.swap12 U₂ c₂)
    (hrel : U₂ c₁ ∨ c₁ = c₂) (nc₂U₁ : ¬ U₁ c₂) :
    Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ U₁ v
  let K_rest : V → Prop := fun v => D.K v ∧ ¬ U₁ v ∧ v ≠ c₁
  have K0_eq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
  have x4_in_U1 : U₁ D.x₄ := g₁.has4
  have x4_in_U2 : U₂ D.x₄ := g₂.has4
  have x4K : D.K D.x₄ := jh₄.tail (G.symm D.x₄h₄) D.O_x₄
  let B₁ : V → Prop := fun v => U₁ v ∧ U₂ v
  let A₁ : V → Prop := fun v => U₁ v ∧ ¬ U₂ v
  have h2_nU1 : ¬ U₁ D.h₂ := fun h => g₁.no2 D.h₂ h D.f₂.hw
  have h3_nU1 : ¬ U₁ D.h₃ := fun h => g₁.no3 D.h₃ h D.f₃.hw
  have nc1B : ¬ B₁ c₁ := fun h => g₁.nc h.1
  have hbig := D.hbig_of_max7B4 g₁ hmax
  -- `B₁ ⊞ single x₄ 2 → single c₁ 1` in 7 lines directly via `Join.cross` on `Join G K x₄ h₃`!
  have B_to_c1 : Can G (onSet B₁ ⊞ single D.x₄ 2) (single c₁ 1) := by
    let B₁' : V → Prop := Join G B₁ D.x₄
    obtain ⟨u, v, _, hu, kv, nv, uv⟩ :=
      Join.cross (U := B₁') (D.K_conn D.x₄ D.h₃ x4K jh₃) (.refl ⟨x4_in_U1, x4_in_U2⟩) (fun h => h3_nU1 h.last.1)
    have nvB : ¬ B₁ v := fun hv => nv (hu.tail uv hv)
    have vc1 : v = c₁ := by
      by_cases v1 : U₁ v
      · have v2 : ¬ U₂ v := fun h2 => nvB ⟨v1, h2⟩
        have vc2 : v = c₂ := g₂.exitK u v hu.last.2 uv ((K0_eq v).2 kv) v2
        exact absurd (vc2 ▸ v1) nc₂U₁
      · exact g₁.exitK u v hu.last.1 uv kv v1
    exact (go hu (vc1 ▸ uv) nc1B).more fun x => by
      by_cases hx : x = D.x₄
      · subst x; simp [addBoard, onSet, single, B₁, x4_in_U1, x4_in_U2]
      · simp [addBoard, single, hx]
  have c1_four_wins := D.max_cut_delivers_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 hbig
  have out_win := D.out_wins_one_K23 jh₃ g₁.exitK g₁.no2 g₁.no3
  -- **Subcase 1: `h₁ = c₁`!**
  by_cases h1c : D.h₁ = c₁
  · have p1_c1 : Can G D.P₁ (single c₁ 2) := h1c ▸ Can.deliver.2 D.f₁.two
    have put4 : Can G (onSet B₁ ⊞ single D.x₄ 2 ⊞ D.P₁ ⊞ single c₁ 1) (single c₁ 4) :=
      ((B_to_c1.add p1_c1).left (single c₁ 1)).less fun v => by by_cases vc : v = c₁ <;> simp [addBoard, single, vc]
    have tot := (put4.left (onSet K_rest ⊞ D.P₂ ⊞ D.P₃)).trans
      ((Can.deliver.2 c1_four_wins).more fun v => by dsimp only [K_rest]; simp only [addBoard]; omega)
    refine Can.deliver.1 (tot.more fun v => ?_)
    have cov := D.cover v
    by_cases vc : v = c₁
    · subst v
      have oc := g₁.cK.last; simp only [O] at oc
      have no : ¬ K_rest c₁ := fun h => h.2.2 rfl
      simp only [addBoard, onSet, single, ite_true, if_pos oc, if_neg nc1B, if_neg no] at cov ⊢; omega
    · by_cases hb : B₁ v
      · have ok := (g₁.sub v hb.1).last; simp only [O] at ok
        have no : ¬ K_rest v := fun h => h.2.1 hb.1
        simp only [addBoard, onSet, single, if_neg vc, if_pos hb, if_pos ok, if_neg no] at cov ⊢; omega
      · by_cases ho : K_rest v
        · have ok := ho.1.last; simp only [O] at ok
          simp only [addBoard, onSet, single, if_neg vc, if_neg hb, if_pos ok, if_pos ho] at cov ⊢; omega
        · simp only [addBoard, onSet, single, if_neg vc, if_neg hb, if_neg ho] at cov ⊢; omega
  -- **Subcase 2: `h₁ ≠ c₁`!**
  obtain ⟨x₁, px1, x1h1⟩ := LeafFiveProof.full_some_pair D.f₁
  have x1_in_U1 : U₁ x₁ := g₁.has1 x₁ (by omega)
  have h1_in_U1 : U₁ D.h₁ := Classical.byContradiction fun n =>
    h1c (g₁.exitK x₁ D.h₁ x1_in_U1 x1h1 D.K_h₁ n)
  have h1_nU2 : ¬ U₂ D.h₁ := fun h => g₂.no2 D.h₁ h D.f₁.hw
  have h1A : A₁ D.h₁ := ⟨h1_in_U1, h1_nU2⟩
  have h1_ne_c2 : D.h₁ ≠ c₂ := fun e => nc₂U₁ (e ▸ h1_in_U1)
  have p1_in_A1 : ∀ v, 1 ≤ D.P₁ v → A₁ v := fun v hv =>
    ⟨g₁.has1 v hv, fun h2 => h1_ne_c2 (g₂.exitK v D.h₁ h2 (D.f₁.near v hv) ((K0_eq D.h₁).2 D.K_h₁) h1_nU2)⟩
  let A₁' : V → Prop := Join G A₁ D.h₁
  have h1A' : A₁' D.h₁ := .refl h1A
  have p1_in_A1' : ∀ v, 1 ≤ D.P₁ v → A₁' v := fun v hv => h1A'.tail (G.symm (D.f₁.near v hv)) (p1_in_A1 v hv)
  have exitA' : ∀ u v, A₁' u → G.adj u v → A₁' v ∨ v = D.w₁ ∨ v = D.w₄ ∨ v = c₁ ∨ v = D.z := by
    intro u v hu uv
    by_cases kv : D.K v
    · by_cases v1 : U₁ v
      · by_cases v2 : U₂ v
        · have uc2 : u = c₂ := g₂.exitK v u v2 (G.symm uv) ((K0_eq u).2 (g₁.sub u hu.last.1)) hu.last.2
          exact absurd (uc2 ▸ hu.last.1) nc₂U₁
        · exact .inl (hu.tail uv ⟨v1, v2⟩)
      · exact .inr (.inr (.inr (.inl (g₁.exitK u v hu.last.1 uv kv v1))))
    · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv ((g₁.sub u hu.last.1).tail uv ov)
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd uv (g₁.noR u hu.last.1)
      · exact .inr (.inl rfl)
      · exact absurd uv (g₁.no2 u hu.last.1)
      · exact absurd uv (g₁.no3 u hu.last.1)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inr rfl)))
  -- **Subcase 2a: `A₁'` touches `w₄`!**
  by_cases touch_w4 : ∃ u, A₁' u ∧ G.adj u D.w₄
  · obtain ⟨u₄, hu4, u4w4⟩ := touch_w4
    have nw4A' : ¬ A₁' D.w₄ := fun h => by
      have := (g₁.sub D.w₄ h.last.1).last; have := D.door₄.2; unfold O at this; omega
    have x1A' : A₁' x₁ := p1_in_A1' x₁ (by omega)
    have A'_to_w4 : Can G (onSet A₁' ⊞ D.P₁) (single D.w₄ 1) :=
      LeafFiveProof.FFFH.comp_send_rim D.P₁ px1 (Join.in_comp (x1A'.symm.trans hu4) x1A') u4w4 nw4A'
    by_cases h4c : D.h₄ = c₁
    · -- **`h₄ = c₁`!**
      have win1_u1 : Can G (onSet A₁' ⊞ D.P₁ ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 A'_to_w4 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      have h2_rest : K_rest D.h₂ := ⟨D.K_h₂, h2_nU1, h4c ▸ D.dh₂₄⟩
      have h3_rest : K_rest D.h₃ := ⟨jh₃, h3_nU1, h4c ▸ D.dh₃₄⟩
      have p2_rest : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv =>
        ⟨D.sP₂_K v hv, fun hu => D.dh₂₄ ((g₁.exitK v D.h₂ hu (D.f₂.near v hv) D.K_h₂ h2_nU1).trans h4c.symm),
         fun e => by
           have := D.cover D.h₄; rw [D.ch₄] at this; rw [e, ← h4c] at hv
           simp only [onSet, if_pos D.O_h₄] at this; omega⟩
      have p3_rest : ∀ v, 1 ≤ D.P₃ v → K_rest v := fun v hv =>
        ⟨D.sP₃_K jh₃ v hv, fun hu => D.dh₃₄ ((g₁.exitK v D.h₃ hu (D.f₃.near v hv) jh₃ h3_nU1).trans h4c.symm),
         fun e => by
           have := D.cover D.h₄; rw [D.ch₄] at this; rw [e, ← h4c] at hv
           simp only [onSet, if_pos D.O_h₄] at this; omega⟩
      have cov_split : ∀ v, onSet A₁' v + single D.h₄ 1 v + onSet K_rest v +
          D.P₁ v + D.P₂ v + D.P₃ v + single D.x₄ 2 v ≤ C v := fun v => by
        have cov := D.cover v
        by_cases vh : v = D.h₄
        · subst v
          have na : ¬ A₁' D.h₄ := fun h => g₁.nc (h4c ▸ h.last.1)
          have nr : ¬ K_rest D.h₄ := fun h => h.2.2 h4c
          simp only [onSet, single, ite_true, if_neg na, if_neg nr, if_pos D.O_h₄] at cov ⊢; omega
        · by_cases ha : A₁' v
          · have ok := (g₁.sub v ha.last.1).last
            have nr : ¬ K_rest v := fun h => h.2.1 ha.last.1
            simp only [onSet, single, if_neg vh, if_pos ha, if_neg nr, if_pos ok] at cov ⊢; omega
          · by_cases hr : K_rest v
            · have ok := hr.1.last
              simp only [onSet, single, if_neg vh, if_neg ha, if_pos hr, if_pos ok] at cov ⊢; omega
            · simp only [onSet, single, if_neg vh, if_neg ha, if_neg hr] at cov ⊢; omega
      by_cases j23 : Join G K_rest D.h₂ D.h₃
      · obtain ⟨x₃, px3, x3h3⟩ := LeafFiveProof.full_some_pair D.f₃
        have w2 : Can G (onSet K_rest ⊞ D.P₂ ⊞ D.P₃) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₂ (((Join.refl (p3_rest x₃ (by omega))).tail x3h3 h3_rest).trans j23.symm)).more fun v => by
            by_cases e : v = x₃
            · subst v; simp [addBoard, single]; omega
            · simp [addBoard, single, e]
        exact D.deliver_of_can win1_u1 w2 fun v => by have := cov_split v; simp only [addBoard]; omega
      let K₂ : V → Prop := Join G K_rest D.h₂
      let K₃ : V → Prop := Join G K_rest D.h₃
      have dis23 : ∀ v, K₂ v → ¬ K₃ v := fun v a b => j23 (a.trans b.symm)
      have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
        comp_compl_of_shell_one D.K_conn g₁.exitK ha.1 ha.2 hb.1 hb.2
      obtain ⟨z₂, h4z2, jz2⟩ := (hKout_conn D.h₄ D.h₂ ⟨jh₄, h4c.symm ▸ g₁.nc⟩ ⟨D.K_h₂, h2_nU1⟩).leave_last D.dh₂₄.symm
      obtain ⟨z₃, h4z3, jz3⟩ := (hKout_conn D.h₄ D.h₃ ⟨jh₄, h4c.symm ▸ g₁.nc⟩ ⟨jh₃, h3_nU1⟩).leave_last D.dh₃₄.symm
      have z2K2 : K₂ z₂ := (jz2.mono fun _ h => ⟨h.1.1, h.1.2, h4c ▸ h.2⟩).symm
      have z3K3 : K₃ z₃ := (jz3.mono fun _ h => ⟨h.1.1, h.1.2, h4c ▸ h.2⟩).symm
      have h4_via_K2 : Can G (single D.h₄ 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
        (((Can.move h4z2).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
            simp only [addBoard, K₂]; omega)
      have h4_via_K3 : Can G (single D.h₄ 2 ⊞ onSet K₃ ⊞ D.P₃) (single r 1) :=
        (((Can.move h4z3).left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₃ (Join.in_comp z3K3.symm z3K3)).more fun v => by
            simp only [addBoard, K₃]; omega)
      have p4_h4 : Can G (single D.x₄ 2 ⊞ single D.h₄ 1) (single D.h₄ 2) :=
        ((Can.move D.x₄h₄).left (single D.h₄ 1)).less fun v => by by_cases vh : v = D.h₄ <;> simp [addBoard, single, vh]
      have p4_via_K2 : Can G (single D.x₄ 2 ⊞ single D.h₄ 1 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
        ((p4_h4.left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          (h4_via_K2.more fun v => by simp only [addBoard]; omega)
      have p4_via_K3 : Can G (single D.x₄ 2 ⊞ single D.h₄ 1 ⊞ onSet K₃ ⊞ D.P₃) (single r 1) :=
        ((p4_h4.left (onSet K₃ ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
          (h4_via_K3.more fun v => by simp only [addBoard]; omega)
      have cov_23 : ∀ v, onSet A₁' v + single D.h₄ 1 v + onSet K₂ v + onSet K₃ v +
          D.P₁ v + D.P₂ v + D.P₃ v + single D.x₄ 2 v ≤ C v := fun v => by
        have cs := cov_split v
        by_cases h2 : K₂ v
        · simp only [onSet, if_pos h2, if_neg (dis23 v h2), if_pos h2.last] at cs ⊢; omega
        · by_cases h3 : K₃ v
          · simp only [onSet, if_neg h2, if_pos h3, if_pos h3.last] at cs ⊢; omega
          · simp only [onSet, if_neg h2, if_neg h3] at cs ⊢; omega
      have clear_Ki_exits : ∀ (Kₐ K_b : V → Prop) (Pₐ P_b : Board V) (hₐ wₐ h_b w_b : V)
          (fa : FullAt G r C Pₐ hₐ wₐ) (fb : FullAt G r C P_b h_b w_b)
          (subA : ∀ v, Kₐ v → K_rest v) (hₐA : Kₐ hₐ) (h_bB : K_b h_b)
          (connA : ∀ v, Kₐ v → Join G Kₐ hₐ v) (sPa : ∀ v, 1 ≤ Pₐ v → Kₐ v)
          (p4_via_B : Can G (single D.x₄ 2 ⊞ single D.h₄ 1 ⊞ onSet K_b ⊞ P_b) (single r 1))
          (covAB : ∀ v, onSet A₁' v + single D.h₄ 1 v + onSet Kₐ v + onSet K_b v +
            D.P₁ v + Pₐ v + P_b v + single D.x₄ 2 v ≤ C v),
          ((∃ u, Kₐ u ∧ G.adj u r) ∨ (∃ u, Kₐ u ∧ G.adj u w_b) ∨
           (∃ u, Kₐ u ∧ G.adj u D.w₁) ∨ (∃ u, Kₐ u ∧ G.adj u D.w₄)) → Delivers G C r 2 := by
        intro Kₐ K_b Pₐ P_b hₐ wₐ h_b w_b fa fb subA hₐA h_bB connA sPa p4_via_B covAB hhit
        obtain ⟨xₐ, pxa, xaha⟩ := LeafFiveProof.full_some_pair fa
        have xaA : Kₐ xₐ := sPa xₐ (by omega)
        rcases hhit with ⟨u, hu, ur⟩ | ⟨u, hu, uwb⟩ | ⟨u, hu, uw1⟩ | ⟨u, hu, uw4⟩
        · have nr : ¬ Kₐ r := fun h => by have := (subA r h).1.last; simp [O, D.root] at this
          have w2 := LeafFiveProof.FFFH.comp_send_rim Pₐ pxa ((connA xₐ xaA).symm.trans (connA u hu)) ur nr
          exact D.deliver_of_can win1_u1 w2 fun v => by have := covAB v; simp only [addBoard]; omega
        · have nwb : ¬ Kₐ w_b := fun h => by have := (subA w_b h).1.last; have := fb.door.2; unfold O at this; omega
          have sA := LeafFiveProof.FFFH.comp_send_rim Pₐ pxa ((connA xₐ xaA).symm.trans (connA u hu)) uwb nwb
          obtain ⟨x_b, pxb, xbhb⟩ := LeafFiveProof.full_some_pair fb
          have sB : Can G (onSet K_b ⊞ P_b) (single w_b 1) :=
            (LeafFiveProof.can_half_door xbhb fb.hw).more fun v => by
              have xh_ne : x_b ≠ h_b := fun e => G.irrefl _ (e ▸ xbhb)
              by_cases vx : v = x_b
              · subst v; simp [addBoard, single, xh_ne]; omega
              · by_cases vh : v = h_b
                · subst v; simp [addBoard, onSet, single, h_bB, xh_ne.symm]
                · simp [addBoard, single, vx, vh]
          have w2 := LeafFiveProof.can_join_door fb.door.1 sA sB
          exact D.deliver_of_can win1_u1 w2 fun v => by have := covAB v; simp only [addBoard]; omega
        · have nw1 : ¬ Kₐ D.w₁ := fun h => by have := (subA D.w₁ h).1.last; have := D.f₁.door.2; unfold O at this; omega
          have sA := LeafFiveProof.FFFH.comp_send_rim Pₐ pxa ((connA xₐ xaA).symm.trans (connA u hu)) uw1 nw1
          have s1 : Can G (onSet A₁' ⊞ D.P₁) (single D.w₁ 1) :=
            (LeafFiveProof.can_half_door x1h1 D.f₁.hw).more fun v => by
              have xh_ne : x₁ ≠ D.h₁ := fun e => G.irrefl _ (e ▸ x1h1)
              by_cases vx : v = x₁
              · subst v; simp [addBoard, single, xh_ne]; omega
              · by_cases vh : v = D.h₁
                · subst v; simp [addBoard, onSet, single, h1A', xh_ne.symm]
                · simp [addBoard, single, vx, vh]
          exact D.deliver_of_can (LeafFiveProof.can_join_door D.f₁.door.1 sA s1) p4_via_B fun v => by
            have := covAB v; simp only [addBoard]; omega
        · have nw4 : ¬ Kₐ D.w₄ := fun h => by have := (subA D.w₄ h).1.last; have := D.door₄.2; unfold O at this; omega
          have sA := LeafFiveProof.FFFH.comp_send_rim Pₐ pxa ((connA xₐ xaA).symm.trans (connA u hu)) uw4 nw4
          exact D.deliver_of_can (LeafFiveProof.can_join_door D.door₄.1 sA A'_to_w4) p4_via_B fun v => by
            have := covAB v; simp only [addBoard]; omega
      have sP2_K2 : ∀ v, 1 ≤ D.P₂ v → K₂ v := fun v hv => (Join.refl h2_rest).tail (G.symm (D.f₂.near v hv)) (p2_rest v hv)
      have sP3_K3 : ∀ v, 1 ≤ D.P₃ v → K₃ v := fun v hv => (Join.refl h3_rest).tail (G.symm (D.f₃.near v hv)) (p3_rest v hv)
      by_cases k2_bad : (∃ u, K₂ u ∧ G.adj u r) ∨ (∃ u, K₂ u ∧ G.adj u D.w₃) ∨
          (∃ u, K₂ u ∧ G.adj u D.w₁) ∨ (∃ u, K₂ u ∧ G.adj u D.w₄)
      · exact clear_Ki_exits K₂ K₃ D.P₂ D.P₃ D.h₂ D.w₂ D.h₃ D.w₃ D.f₂ D.f₃ (fun _ j => j.last) (.refl h2_rest) (.refl h3_rest)
          (fun _ j => Join.in_comp j (.refl h2_rest)) sP2_K2 p4_via_K3 cov_23 k2_bad
      by_cases k3_bad : (∃ u, K₃ u ∧ G.adj u r) ∨ (∃ u, K₃ u ∧ G.adj u D.w₂) ∨
          (∃ u, K₃ u ∧ G.adj u D.w₁) ∨ (∃ u, K₃ u ∧ G.adj u D.w₄)
      · exact clear_Ki_exits K₃ K₂ D.P₃ D.P₂ D.h₃ D.w₃ D.h₂ D.w₂ D.f₃ D.f₂ (fun _ j => j.last) (.refl h3_rest) (.refl h2_rest)
          (fun _ j => Join.in_comp j (.refl h3_rest)) sP3_K3 p4_via_K2 (fun v => by have := cov_23 v; omega) k3_bad
      -- Now `∂K₂ ⊆ {w₂, h₄, z}` AND `∂K₃ ⊆ {w₃, h₄, z}`!
      have L1_close_Ki : ∀ (Kₐ K_b : V → Prop) (Pₐ P_b : Board V) (hₐ wₐ h_b w_b : V)
          (fa : FullAt G r C Pₐ hₐ wₐ) (fb : FullAt G r C P_b h_b w_b)
          (subA : ∀ v, Kₐ v → K_rest v) (sPa : ∀ v, 1 ≤ Pₐ v → Kₐ v)
          (h4_via_B : Can G (single D.h₄ 2 ⊞ onSet K_b ⊞ P_b) (single r 1))
          (connB : ∀ v, K_b v → Join G K_b v h_b)
          (exA : ∀ u v, Kₐ u → G.adj u v → Kₐ v ∨ v = wₐ ∨ v = D.h₄ ∨ (v = D.z ∧ ∃ u', K_b u' ∧ G.adj D.z u'))
          (covAB : ∀ v, onSet A₁' v + single D.h₄ 1 v + onSet Kₐ v + onSet K_b v +
            D.P₁ v + Pₐ v + P_b v + single D.x₄ 2 v ≤ C v), Delivers G C r 2 := by
        intro Kₐ K_b Pₐ P_b hₐ wₐ h_b w_b fa fb subA sPa h4_via_B connB exA covAB
        let D_ex : V → Prop := fun v => v = wₐ ∨ v = D.h₄ ∨ (v = D.z ∧ ∃ u', K_b u' ∧ G.adj D.z u')
        have srA : ¬ Kₐ r := fun h => by have := (subA r h).1.last; simp [O, D.root] at this
        have drEx : ¬ D_ex r := fun h => h.elim (fun e => G.irrefl _ (e ▸ fa.door.1))
          (fun h => h.elim (fun e => by have := D.ch₄; rw [← e, D.root] at this; omega) (fun a => D.zr a.1.symm))
        have disjEx : ∀ v, Kₐ v → ¬ D_ex v := fun v kv hd => hd.elim
          (fun e => by have h1 := (subA v kv).1.last; have h2 := fa.door.2; rw [e] at h1; unfold O at h1; omega)
          (fun h => h.elim (fun e => (subA v kv).2.2 (e.trans h4c))
            (fun a => by have := (subA v kv).1.last; rw [a.1] at this; unfold O at this; have := D.cz; omega))
        have fewEx : sites G D_ex ≤ 3 := by
          have a := sites_or (G := G) (fun v => v = wₐ) (fun v => v = D.h₄ ∨ (v = D.z ∧ ∃ u', K_b u' ∧ G.adj D.z u'))
          have b := sites_or (G := G) (fun v => v = D.h₄) (fun v => v = D.z ∧ ∃ u', K_b u' ∧ G.adj D.z u')
          have c := sites_mono (G := G) (p := fun v => v = D.z ∧ ∃ u', K_b u' ∧ G.adj D.z u') (q := fun v => v = D.z) (fun _ h => h.1)
          have := sites_eq_one_7b (G := G) wₐ; have := sites_eq_one_7b (G := G) D.h₄; have := sites_eq_one_7b (G := G) D.z
          dsimp only [D_ex]; omega
        obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up srA drEx disjEx exA
          (fun v hv => sPa v (by omega)) (Nat.le_of_eq (half_four fa.four fa.even).symm) fewEx
        have hcan : Can G (onSet Kₐ ⊞ Pₐ) (single d 2) := (Can.deliver.2 hdel).more fun v => by
          have ev := fa.even v; simp only [addBoard]; omega
        rcases hd with rfl | rfl | ⟨rfl, u_b, hu_b, zub⟩
        · exact D.deliver_of_can win1_u1 (hcan.trans (Can.move fa.door.1)) fun v => by
            have := covAB v; simp only [addBoard]; omega
        · have w2 : Can G (onSet Kₐ ⊞ Pₐ ⊞ onSet K_b ⊞ P_b) (single r 1) :=
            ((hcan.left (onSet K_b ⊞ P_b)).more fun v => by simp only [addBoard]; omega).trans
              (h4_via_B.more fun v => by simp only [addBoard]; omega)
          exact D.deliver_of_can win1_u1 w2 fun v => by have := covAB v; simp only [addBoard]; omega
        · have w2 : Can G (onSet Kₐ ⊞ Pₐ ⊞ onSet K_b ⊞ P_b) (single r 1) :=
            (((hcan.trans (Can.move zub)).left (onSet K_b ⊞ P_b)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra fb (connB u_b hu_b)).more fun v => by simp only [addBoard]; omega)
          exact D.deliver_of_can win1_u1 w2 fun v => by have := covAB v; simp only [addBoard]; omega
      have exK2_gen : ∀ u v, K₂ u → G.adj u v → K₂ v ∨ v = D.w₂ ∨ v = D.h₄ ∨ v = D.z := fun u v hu uv => by
        by_cases kv : D.K v
        · by_cases vc : v = c₁
          · exact .inr (.inr (.inl (vc.trans h4c.symm)))
          · by_cases v1 : U₁ v
            · exact absurd (g₁.exitK v u v1 (G.symm uv) hu.last.1 hu.last.2.1) hu.last.2.2
            · exact .inl (hu.tail uv ⟨kv, v1, vc⟩)
        · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hu.last.1.tail uv ov)
          rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (.inl ⟨u, hu, uv⟩) k2_bad
          · exact absurd (.inr (.inr (.inl ⟨u, hu, uv⟩))) k2_bad
          · exact .inr (.inl rfl)
          · exact absurd (.inr (.inl ⟨u, hu, uv⟩)) k2_bad
          · exact absurd (.inr (.inr (.inr ⟨u, hu, uv⟩))) k2_bad
          · exact .inr (.inr (.inr rfl))
      have exK3_gen : ∀ u v, K₃ u → G.adj u v → K₃ v ∨ v = D.w₃ ∨ v = D.h₄ ∨ v = D.z := fun u v hu uv => by
        by_cases kv : D.K v
        · by_cases vc : v = c₁
          · exact .inr (.inr (.inl (vc.trans h4c.symm)))
          · by_cases v1 : U₁ v
            · exact absurd (g₁.exitK v u v1 (G.symm uv) hu.last.1 hu.last.2.1) hu.last.2.2
            · exact .inl (hu.tail uv ⟨kv, v1, vc⟩)
        · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hu.last.1.tail uv ov)
          rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (.inl ⟨u, hu, uv⟩) k3_bad
          · exact absurd (.inr (.inr (.inl ⟨u, hu, uv⟩))) k3_bad
          · exact absurd (.inr (.inl ⟨u, hu, uv⟩)) k3_bad
          · exact .inr (.inl rfl)
          · exact absurd (.inr (.inr (.inr ⟨u, hu, uv⟩))) k3_bad
          · exact .inr (.inr (.inr rfl))
      by_cases k3z : ∃ u, K₃ u ∧ G.adj D.z u
      · exact L1_close_Ki K₂ K₃ D.P₂ D.P₃ D.h₂ D.w₂ D.h₃ D.w₃ D.f₂ D.f₃ (fun _ j => j.last) sP2_K2 h4_via_K3
          (fun _ j => Join.in_comp j.symm j)
          (fun u v hu uv => (exK2_gen u v hu uv).imp id (fun h => h.imp id (fun h => h.imp id fun e => ⟨e, k3z⟩))) cov_23
      · exact L1_close_Ki K₃ K₂ D.P₃ D.P₂ D.h₃ D.w₃ D.h₂ D.w₂ D.f₃ D.f₂ (fun _ j => j.last) sP3_K3 h4_via_K2
          (fun _ j => Join.in_comp j.symm j)
          (fun u v hu uv => by
            rcases exK3_gen u v hu uv with h | h | h | rfl
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inr (.inr (.inl h))
            · exact absurd ⟨u, hu, G.symm uv⟩ k3z) (fun v => by have := cov_23 v; omega)
    · -- **`h₄ ≠ c₁` → `h₄ ∈ B₁`, so `B₁ ⊞ single x₄ 2 → single w₄ 1`!**
      have h4B : B₁ D.h₄ := Classical.byContradiction fun n => by
        by_cases h1 : U₁ D.h₄
        · have h2 : ¬ U₂ D.h₄ := fun h => n ⟨h1, h⟩
          exact nc₂U₁ ((g₂.exitK D.x₄ D.h₄ x4_in_U2 D.x₄h₄ ((K0_eq D.h₄).2 jh₄) h2) ▸ h1)
        · exact h4c (g₁.exitK D.x₄ D.h₄ x4_in_U1 D.x₄h₄ jh₄ h1)
      have B_to_w4 : Can G (onSet B₁ ⊞ single D.x₄ 2) (single D.w₄ 1) :=
        (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄).more fun v => by
          have xh_ne : D.x₄ ≠ D.h₄ := fun e => G.irrefl _ (e ▸ D.x₄h₄)
          by_cases vx : v = D.x₄
          · subst v; simp [addBoard, single, xh_ne]
          · by_cases vh : v = D.h₄
            · subst v; simp [addBoard, onSet, single, h4B, xh_ne.symm]
            · simp [addBoard, single, vx, vh]
      refine D.deliver_of_can (LeafFiveProof.can_join_door D.door₄.1 A'_to_w4 B_to_w4) out_win fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁' v
      · have nb : ¬ B₁ v := fun hb => ha.last.2 hb.2
        have no : ¬ (D.K v ∧ ¬ U₁ v) := fun ho => ho.2 ha.last.1
        have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
        simp only [addBoard, onSet, if_pos ha, if_neg nb, if_neg no, if_pos ok] at cov ⊢; omega
      · by_cases hb : B₁ v
        · have no : ¬ (D.K v ∧ ¬ U₁ v) := fun ho => ho.2 hb.1
          have ok := (g₁.sub v hb.1).last; simp only [O] at ok
          simp only [addBoard, onSet, if_neg ha, if_pos hb, if_neg no, if_pos ok] at cov ⊢; omega
        · by_cases ho : D.K v ∧ ¬ U₁ v
          · have ok := ho.1.last; simp only [O] at ok
            simp only [addBoard, onSet, if_neg ha, if_neg hb, if_pos ho, if_pos ok] at cov ⊢; omega
          · simp only [addBoard, onSet, if_neg ha, if_neg hb, if_neg ho] at cov ⊢; omega
  -- **Subcase 2b: `¬ A₁' ~ w₄`! So `∂A₁' ⊆ {w₁, c₁, z}`!**
  let DA : V → Prop := fun v => v = D.w₁ ∨ v = c₁ ∨ v = D.z
  have a_nr : ¬ A₁' r := fun h => by have := (g₁.sub r h.last.1).last; simp [O, D.root] at this
  have c1_ne_r : c₁ ≠ r := fun e => by have := g₁.cK.last; rw [e] at this; simp [O, D.root] at this
  have dA_nr : ¬ DA r := fun h => h.elim D.w_ne_r.1.symm (fun h => h.elim c1_ne_r.symm D.zr.symm)
  have disjA : ∀ v, A₁' v → ¬ DA v := fun v kv hd => hd.elim
    (fun e => by have h1 := (g₁.sub v kv.last.1).last; have h2 := D.f₁.door.2; rw [e] at h1; unfold O at h1; omega)
    (fun h => h.elim (fun e => g₁.nc (e ▸ kv.last.1))
      (fun e => by have := (g₁.sub v kv.last.1).last; rw [e] at this; unfold O at this; have := D.cz; omega))
  have exA2 : ∀ u v, A₁' u → G.adj u v → A₁' v ∨ DA v := fun u v hu uv => by
    rcases exitA' u v hu uv with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd ⟨u, hu, h ▸ uv⟩ touch_w4
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have fewDA : sites G DA ≤ 3 := by
    have a := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = c₁ ∨ v = D.z)
    have b := sites_or (G := G) (fun v => v = c₁) (fun v => v = D.z)
    have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) c₁; have := sites_eq_one_7b (G := G) D.z
    dsimp only [DA]; omega
  obtain ⟨d, hd, hdelA⟩ := upN_region_two_pairs D.up a_nr dA_nr disjA exA2
    (fun v hv => p1_in_A1' v (by omega)) (Nat.le_of_eq (half_four D.f₁.four D.f₁.even).symm) fewDA
  have hA_d : Can G (onSet A₁' ⊞ D.P₁) (single d 2) := (Can.deliver.2 hdelA).more fun v => by
    have ev := D.f₁.even v; simp only [addBoard]; omega
  rcases hd with hd_eq | hd_eq | hd_eq
  · subst d
    -- **`A₁' ⊞ P₁ → single w₁ 2` → first delivery (`+ out_win`)!**
    refine D.deliver_of_can (hA_d.trans (Can.move D.f₁.door.1)) out_win fun v => ?_
    have cov := D.cover v
    by_cases ha : A₁' v
    · have no : ¬ (D.K v ∧ ¬ U₁ v) := fun ho => ho.2 ha.last.1
      have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
      simp only [addBoard, onSet, if_pos ha, if_neg no, if_pos ok] at cov ⊢; omega
    · by_cases ho : D.K v ∧ ¬ U₁ v
      · have ok := ho.1.last; simp only [O] at ok
        simp only [addBoard, onSet, if_neg ha, if_pos ho, if_pos ok] at cov ⊢; omega
      · simp only [addBoard, onSet, if_neg ha, if_neg ho] at cov ⊢; omega
  · subst d
    -- **`A₁' ⊞ P₁ → single c₁ 2` + `B_to_c1` + `E c₁` = `single c₁ 4` → `c1_four_wins`!**
    have put4 : Can G (onSet A₁' ⊞ D.P₁ ⊞ (onSet B₁ ⊞ single D.x₄ 2) ⊞ single c₁ 1) (single c₁ 4) :=
      ((hA_d.add B_to_c1).left (single c₁ 1)).less fun v => by by_cases vc : v = c₁ <;> simp [addBoard, single, vc]
    have tot := (put4.left (onSet K_rest ⊞ D.P₂ ⊞ D.P₃)).trans
      ((Can.deliver.2 c1_four_wins).more fun v => by dsimp only [K_rest]; simp only [addBoard]; omega)
    refine Can.deliver.1 (tot.more fun v => ?_)
    have cov := D.cover v
    by_cases vc : v = c₁
    · subst v; have oc := g₁.cK.last; simp only [O] at oc
      have na : ¬ A₁' c₁ := fun h => g₁.nc h.last.1
      have no : ¬ K_rest c₁ := fun h => h.2.2 rfl
      simp only [addBoard, onSet, single, ite_true, if_neg na, if_neg nc1B, if_neg no, if_pos oc] at cov ⊢; omega
    · by_cases ha : A₁' v
      · have nb : ¬ B₁ v := fun hb => ha.last.2 hb.2
        have no : ¬ K_rest v := fun h => h.2.1 ha.last.1
        have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
        simp only [addBoard, onSet, single, if_neg vc, if_pos ha, if_neg nb, if_neg no, if_pos ok] at cov ⊢; omega
      · by_cases hb : B₁ v
        · have no : ¬ K_rest v := fun h => h.2.1 hb.1
          have ok := (g₁.sub v hb.1).last; simp only [O] at ok
          simp only [addBoard, onSet, single, if_neg vc, if_neg ha, if_pos hb, if_neg no, if_pos ok] at cov ⊢; omega
        · by_cases ho : K_rest v
          · have ok := ho.1.last; simp only [O] at ok
            simp only [addBoard, onSet, single, if_neg vc, if_neg ha, if_neg hb, if_pos ho, if_pos ok] at cov ⊢; omega
          · simp only [addBoard, onSet, single, if_neg vc, if_neg ha, if_neg hb, if_neg ho] at cov ⊢; omega
  · subst d
    -- **`A₁' ⊞ P₁ → single z 2`!**
    let ExtO : V → Prop := fun x => D.O x ∧ ¬ D.K x
    let ExtZ : V → Prop := fun v => ∃ z₁, G.adj D.z z₁ ∧ Join G ExtO z₁ v
    have extZ_O : ∀ v, ExtZ v → D.O v ∧ ¬ D.K v := fun _ ⟨_, _, j⟩ => j.last
    have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
      comp_compl_of_shell_one D.K_conn g₁.exitK ha.1 ha.2 hb.1 hb.2
    -- 1. Clear `z ~ r`!
    by_cases zr_adj : G.adj D.z r
    · refine D.deliver_of_can (hA_d.trans (Can.move zr_adj)) out_win fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁' v
      · have no : ¬ (D.K v ∧ ¬ U₁ v) := fun ho => ho.2 ha.last.1
        have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
        simp only [addBoard, onSet, if_pos ha, if_neg no, if_pos ok] at cov ⊢; omega
      · by_cases ho : D.K v ∧ ¬ U₁ v
        · have ok := ho.1.last; simp only [O] at ok
          simp only [addBoard, onSet, if_neg ha, if_pos ho, if_pos ok] at cov ⊢; omega
        · simp only [addBoard, onSet, if_neg ha, if_neg ho] at cov ⊢; omega
    -- 2. Clear `ExtZ ~ r`!
    by_cases ext_r : ∃ u, ExtZ u ∧ G.adj u r
    · obtain ⟨u, ⟨z₁, zz₁, jz₁⟩, ur⟩ := ext_r
      have nrExt : ¬ ExtO r := fun h => by have := h.1; simp [O, D.root] at this
      have w1 : Can G (onSet A₁' ⊞ D.P₁ ⊞ onSet ExtO) (single r 1) :=
        (((hA_d.trans (Can.move zz₁)).left (onSet ExtO)).more fun v => by simp only [addBoard]; omega).trans
          ((go jz₁ ur nrExt).more fun v => by simp only [addBoard]; omega)
      refine D.deliver_of_can w1 out_win fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁' v
      · have ne : ¬ ExtO v := fun e => e.2 (g₁.sub v ha.last.1)
        have no : ¬ (D.K v ∧ ¬ U₁ v) := fun ho => ho.2 ha.last.1
        have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
        simp only [addBoard, onSet, if_pos ha, if_neg ne, if_neg no, if_pos ok] at cov ⊢; omega
      · by_cases he : ExtO v
        · have no : ¬ (D.K v ∧ ¬ U₁ v) := fun ho => he.2 ho.1
          have ok := he.1; simp only [O] at ok
          simp only [addBoard, onSet, if_neg ha, if_pos he, if_neg no, if_pos ok] at cov ⊢; omega
        · by_cases ho : D.K v ∧ ¬ U₁ v
          · have ok := ho.1.last; simp only [O] at ok
            simp only [addBoard, onSet, if_neg ha, if_neg he, if_pos ho, if_pos ok] at cov ⊢; omega
          · simp only [addBoard, onSet, if_neg ha, if_neg he, if_neg ho] at cov ⊢; omega
    -- 3. Clear `z` touching any `u ∈ K_rest = K_out \ {c₁}`!
    by_cases hz_rest : ∃ u, K_rest u ∧ G.adj D.z u
    · obtain ⟨u, hu, zu⟩ := hz_rest
      -- Helper for `u = h₂` (and `u = h₃` via `swap23`):
      have close_z_h2 : ∀ (D' : FFFHs G r C) (jh3' : D'.K D'.h₃) (eqK : D'.K = D.K)
          (no2' : ∀ v, U₁ v → ¬ G.adj v D'.w₂) (no3' : ∀ v, U₁ v → ¬ G.adj v D'.w₃)
          (hbig' : ∀ (M_s : V → Prop) (ys : V),
            (∀ v, M_s v → D'.K v ∧ ¬ U₁ v) → M_s c₁ → (D'.K ys ∧ ¬ U₁ ys) → ¬ M_s ys →
            (∀ a b, M_s a → G.adj a b → (D'.K b ∧ ¬ U₁ b) → ¬ M_s b → b = ys) →
            (∀ a, M_s a → ¬ G.adj a r) → (∀ a, M_s a → ¬ G.adj a D'.w₂) → (∀ a, M_s a → ¬ G.adj a D'.w₃) → False)
          (h2_rest' : D'.K D'.h₂ ∧ ¬ U₁ D'.h₂ ∧ D'.h₂ ≠ c₁) (zh2 : G.adj D.z D'.h₂)
          (cov' : ∀ v, onSet D.O v + D.P₁ v + D'.P₂ v + D'.P₃ v + single D.x₄ 2 v ≤ C v),
          Delivers G C r 2 := by
        intro D' jh3' eqK no2' no3' hbig' h2_rest' zh2 cov'
        let Kout' : V → Prop := fun v => D'.K v ∧ ¬ U₁ v
        let Knh2 : V → Prop := fun v => Kout' v ∧ v ≠ D'.h₂
        have h3nU1' : ¬ U₁ D'.h₃ := fun h => no3' D'.h₃ h D'.f₃.hw
        have c1_Knh2 : Knh2 c₁ := ⟨⟨eqK ▸ g₁.cK, g₁.nc⟩, h2_rest'.2.2.symm⟩
        have h3_Knh2 : Knh2 D'.h₃ := ⟨⟨jh3', h3nU1'⟩, D'.dh₂₃.symm⟩
        have h2_four : Can G (onSet A₁' ⊞ D.P₁ ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single D'.h₂ 4) :=
          ((((hA_d.trans (Can.move zh2)).add (Can.deliver.2 D'.f₂.two)).left (single D'.h₂ 1)).less fun v => by
            by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega)
        have h2_wins1 : Can G (onSet A₁' ⊞ D.P₁ ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single r 1) :=
          h2_four.trans (Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1))
        have c1_two : Can G (onSet B₁ ⊞ single D.x₄ 2 ⊞ single c₁ 1) (single c₁ 2) :=
          (B_to_c1.left (single c₁ 1)).less fun v => by by_cases e : v = c₁ <;> simp [addBoard, single, e]
        have hcov_split_h2 : ∀ v, onSet A₁' v + onSet B₁ v + single D'.h₂ 1 v + onSet Knh2 v +
            D.P₁ v + D'.P₂ v + D'.P₃ v + single D.x₄ 2 v ≤ C v := fun v => by
          have c := cov' v
          by_cases vh : v = D'.h₂
          · subst v
            have na : ¬ A₁' D'.h₂ := fun h => h2_rest'.2.1 h.last.1
            have nb : ¬ B₁ D'.h₂ := fun h => h2_rest'.2.1 h.1
            have nk : ¬ Knh2 D'.h₂ := fun h => h.2 rfl
            have oh : D.O D'.h₂ := (eqK ▸ h2_rest'.1).last
            simp only [onSet, single, ite_true, if_neg na, if_neg nb, if_neg nk, if_pos oh] at c ⊢; omega
          · by_cases ha : A₁' v
            · have nb : ¬ B₁ v := fun hb => ha.last.2 hb.2
              have nk : ¬ Knh2 v := fun k => k.1.2 ha.last.1
              have ok := (g₁.sub v ha.last.1).last
              simp only [onSet, single, if_neg vh, if_pos ha, if_neg nb, if_neg nk, if_pos ok] at c ⊢; omega
            · by_cases hb : B₁ v
              · have nk : ¬ Knh2 v := fun k => k.1.2 hb.1
                have ok := (g₁.sub v hb.1).last
                simp only [onSet, single, if_neg vh, if_neg ha, if_pos hb, if_neg nk, if_pos ok] at c ⊢; omega
              · by_cases hk : Knh2 v
                · have ok := (eqK ▸ hk.1.1).last
                  simp only [onSet, single, if_neg vh, if_neg ha, if_neg hb, if_pos hk, if_pos ok] at c ⊢; omega
                · simp only [onSet, single, if_neg vh, if_neg ha, if_neg hb, if_neg hk] at c ⊢; omega
        let M_c : V → Prop := Join G Knh2 c₁
        by_cases hjc3 : M_c D'.h₃
        · have w2 : Can G (onSet B₁ ⊞ single D.x₄ 2 ⊞ onSet Knh2 ⊞ D'.P₃) (single r 1) :=
            ((B_to_c1.left (onSet Knh2 ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D'.f₃ (hjc3.mono fun _ h => h)).more fun v => by
                simp only [addBoard]; omega)
          exact D.deliver_of_can h2_wins1 w2 fun v => by have := hcov_split_h2 v; simp only [addBoard]; omega
        by_cases hMc_r : ∃ a, M_c a ∧ G.adj a r
        · obtain ⟨a, ja, ar⟩ := hMc_r
          have nrM : ¬ M_c r := fun h => by have := (eqK ▸ h.last.1.1).last; simp [O, D.root] at this
          have w2 : Can G (onSet B₁ ⊞ single D.x₄ 2 ⊞ onSet M_c) (single r 1) :=
            ((B_to_c1.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ja (.refl c1_Knh2)) ar nrM).more fun v => by simp only [addBoard, M_c]; omega)
          refine D.deliver_of_can h2_wins1 w2 fun v => ?_
          have hc := hcov_split_h2 v
          have hm : onSet M_c v ≤ onSet Knh2 v := by
            by_cases hm_v : M_c v
            · simp [onSet, hm_v, hm_v.last]
            · simp [onSet, hm_v]
          simp only [addBoard]; omega
        by_cases hMc_w3 : ∃ a, M_c a ∧ G.adj a D'.w₃
        · obtain ⟨a, ja, aw3⟩ := hMc_w3
          have nw3M : ¬ M_c D'.w₃ := fun h => by have := (eqK ▸ h.last.1.1).last; have := D'.f₃.door.2; unfold O at this; omega
          have c_w3 : Can G (onSet B₁ ⊞ single D.x₄ 2 ⊞ onSet M_c) (single D'.w₃ 1) :=
            ((B_to_c1.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ja (.refl c1_Knh2)) aw3 nw3M).more fun v => by simp only [addBoard, M_c]; omega)
          obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D'.f₃
          have c3_w3 : Can G (D'.P₃ ⊞ single D'.h₃ 1) (single D'.w₃ 1) :=
            (LeafFiveProof.can_half_door x₃h₃ D'.f₃.hw).more fun v => by
              by_cases e : v = x₃
              · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]
          have w2 := LeafFiveProof.can_join_door D'.f₃.door.1 c_w3 c3_w3
          refine D.deliver_of_can h2_wins1 w2 fun v => ?_
          have hc := hcov_split_h2 v
          have hm : onSet M_c v + single D'.h₃ 1 v ≤ onSet Knh2 v := by
            by_cases e : v = D'.h₃
            · subst v; simp [onSet, single, hjc3, h3_Knh2]
            · by_cases a : M_c v
              · simp [onSet, single, e, a, a.last]
              · simp [onSet, single, e, a]
          simp only [addBoard]; omega
        by_cases hMc_w2 : ∃ a, M_c a ∧ G.adj a D'.w₂
        · obtain ⟨a, ja, aw2⟩ := hMc_w2
          have nw2M : ¬ M_c D'.w₂ := fun h => by have := (eqK ▸ h.last.1.1).last; have := D'.f₂.door.2; unfold O at this; omega
          have c_w2 : Can G (onSet B₁ ⊞ single D.x₄ 2 ⊞ onSet M_c) (single D'.w₂ 1) :=
            ((B_to_c1.left (onSet M_c)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ja (.refl c1_Knh2)) aw2 nw2M).more fun v => by simp only [addBoard, M_c]; omega)
          let K₃_m : V → Prop := Join G Knh2 D'.h₃
          have disj_M3 : ∀ v, M_c v → ¬ K₃_m v := fun v a b => hjc3 (a.trans b.symm)
          have hKout'_conn : ∀ x y, Kout' x → Kout' y → Join G Kout' x y := fun x y hx hy =>
            comp_compl_of_shell_one D'.K_conn (fun a b ha ab kb nb => g₁.exitK a b ha ab (eqK ▸ kb) nb) hx.1 hx.2 hy.1 hy.2
          obtain ⟨z₃, h2z₃, jz₃⟩ := (hKout'_conn D'.h₂ D'.h₃ ⟨h2_rest'.1, h2_rest'.2.1⟩ ⟨jh3', h3nU1'⟩).leave_last D'.dh₂₃
          have z3K3 : K₃_m z₃ := (jz₃.mono fun _ h => ⟨h.1, h.2⟩).symm
          have hsplit : Can G (single D'.h₂ 4) (single D'.h₂ 2 ⊞ single D'.h₂ 2) :=
            Can.of_le fun v => by by_cases e : v = D'.h₂ <;> simp [addBoard, single, e]
          have w1_h2 : Can G (single D'.h₂ 2 ⊞ (onSet B₁ ⊞ single D.x₄ 2 ⊞ onSet M_c)) (single r 1) :=
            LeafFiveProof.can_join_door D'.f₂.door.1 (Can.move D'.f₂.hw) c_w2
          have w2_h3 : Can G (single D'.h₂ 2 ⊞ (onSet K₃_m ⊞ D'.P₃)) (single r 1) :=
            (((Can.move h2z₃).left (onSet K₃_m ⊞ D'.P₃)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp z3K3.symm z3K3)).more fun v => by
                simp only [addBoard, K₃_m]; omega)
          have wall : Can G ((onSet A₁' ⊞ D.P₁ ⊞ D'.P₂ ⊞ single D'.h₂ 1) ⊞
              (onSet B₁ ⊞ single D.x₄ 2 ⊞ onSet M_c) ⊞ (onSet K₃_m ⊞ D'.P₃)) (single r 2) :=
            (((h2_four.trans hsplit).left ((onSet B₁ ⊞ single D.x₄ 2 ⊞ onSet M_c) ⊞ (onSet K₃_m ⊞ D'.P₃))).more fun v => by
              simp only [addBoard]; omega).trans
              (((w1_h2.add w2_h3).more fun v => by simp only [addBoard]; omega).less fun v => by
                by_cases e : v = r <;> simp [addBoard, single, e])
          refine Can.deliver.1 (wall.more fun v => ?_)
          have hc := hcov_split_h2 v
          have hm : onSet M_c v + onSet K₃_m v ≤ onSet Knh2 v := by
            by_cases a : M_c v
            · simp [onSet, a, disj_M3 v a, a.last]
            · by_cases b : K₃_m v
              · simp [onSet, a, b, b.last]
              · simp [onSet, a, b]
          simp only [addBoard]; omega
        -- Otherwise `M_c` misses `{r, w₂, w₃}` with unique shell `{h₂}` in `Kout'` → contradicts `hbig'`!
        exfalso
        exact hbig' M_c D'.h₂ (fun _ j => j.last.1) (.refl c1_Knh2) ⟨h2_rest'.1, h2_rest'.2.1⟩ (fun j => j.last.2 rfl)
          (fun a b ha ab kb nb => Classical.byContradiction fun bh2 => nb (ha.tail ab ⟨kb, bh2⟩))
          (fun a ha ar => hMc_r ⟨a, ha, ar⟩) (fun a ha aw => hMc_w2 ⟨a, ha, aw⟩) (fun a ha aw => hMc_w3 ⟨a, ha, aw⟩)
      by_cases uh2 : u = D.h₂
      · subst u; exact close_z_h2 D jh₃ rfl g₁.no2 g₁.no3 hbig hu zu D.cover
      by_cases uh3 : u = D.h₃
      · subst u; exact close_z_h2 (D.swap23 jh₃) D.K_h₂ rfl g₁.no3 g₁.no2
          (fun M_s ys s1 s2 s3 s4 s5 s6 s7 s8 => hbig M_s ys s1 s2 s3 s4 s5 s6 s8 s7)
          hu zu (fun v => by have := D.cover v; change onSet (fun x => C x % 2 = 1) v + D.P₁ v + D.P₃ v + D.P₂ v + single D.x₄ 2 v ≤ C v; omega)
      -- Now `u ∈ K_out \ {c₁, h₂, h₃}`! Run `menger_cap` with `sup = single c₁ 1 ⊞ single u 1`!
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
        have hput_c1 : Can G (onSet B₁ ⊞ single D.x₄ 2 ⊞ single c₁ 1) (single c₁ 2) :=
          (B_to_c1.left (single c₁ 1)).less fun v => by by_cases e : v = c₁ <;> simp [addBoard, single, e]
        have hput_u : Can G (onSet A₁' ⊞ D.P₁ ⊞ single u 1) (single u 2) :=
          ((hA_d.trans (Can.move zu)).left (single u 1)).less fun v => by by_cases e : v = u <;> simp [addBoard, single, e]
        have tot := ((hput_c1.add hput_u).left (onSet Pass ⊞ D.P₂ ⊞ D.P₃)).trans
          ((Can.deliver.2 hflow).more fun v => by simp only [addBoard]; omega)
        refine Can.deliver.1 (tot.more fun v => ?_)
        have cov := D.cover v
        by_cases vc : v = c₁
        · subst v
          have na : ¬ A₁' c₁ := fun h => g₁.nc h.last.1
          have np : ¬ Pass c₁ := fun h => h.2.1 rfl
          have oc := g₁.cK.last
          simp only [addBoard, onSet, single, ite_true, if_neg hu.2.2.symm, if_neg na, if_neg nc1B, if_neg np, if_pos oc] at cov ⊢; omega
        · by_cases vu : v = u
          · subst v
            have na : ¬ A₁' u := fun h => hu.2.1 h.last.1
            have nb : ¬ B₁ u := fun h => hu.2.1 h.1
            have np : ¬ Pass u := fun h => h.2.2 rfl
            have ou := hu.1.last
            simp only [addBoard, onSet, single, ite_true, if_neg vc, if_neg na, if_neg nb, if_neg np, if_pos ou] at cov ⊢; omega
          · by_cases ha : A₁' v
            · have nb : ¬ B₁ v := fun h => ha.last.2 h.2
              have np : ¬ Pass v := fun h => h.1.2 ha.last.1
              have ok := (g₁.sub v ha.last.1).last
              simp only [addBoard, onSet, single, if_neg vc, if_neg vu, if_pos ha, if_neg nb, if_neg np, if_pos ok] at cov ⊢; omega
            · by_cases hb : B₁ v
              · have np : ¬ Pass v := fun h => h.1.2 hb.1
                have ok := (g₁.sub v hb.1).last
                simp only [addBoard, onSet, single, if_neg vc, if_neg vu, if_neg ha, if_pos hb, if_neg np, if_pos ok] at cov ⊢; omega
              · by_cases hp : Pass v
                · have ok := hp.1.1.last
                  simp only [addBoard, onSet, single, if_neg vc, if_neg vu, if_neg ha, if_neg hb, if_pos hp, if_pos ok] at cov ⊢; omega
                · simp only [addBoard, onSet, single, if_neg vc, if_neg vu, if_neg ha, if_neg hb, if_neg hp] at cov ⊢; omega
      · -- Cut `Rm` (`< 2`): split on `Rm c₁` and `Rm u` — ALL 4 cases contradict `max1`!
        exfalso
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
          · -- Both `c₁, u ∈ R'`: every `w ∈ K_out \ R'` satisfies `Pass w`!
            have cutR' : sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ a, R' a ∧ G.adj a w) +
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
              · exact ⟨D.h₃, ⟨jh₃, h3_nU1⟩, fun h3 => not_both ⟨h2, h3⟩⟩
              · exact ⟨D.h₂, ⟨D.K_h₂, h2_nU1⟩, h2⟩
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
          · -- `Rm c₁ ∧ ¬ Rm u`: `B = 0` ⇒ `R'` exits in `K_out` ONLY to `u`, contradicting `hbig R' u`!
            have h1 := le_total_of_mem (f := fun v => if ¬ Rm v then sup v else 0) (G.complete u)
            have h2 : (if ¬ Rm u then sup u else 0) = 1 := by simp [huR, sup, addBoard, single, hu.2.2]
            have hB0 : B = 0 := by omega
            obtain ⟨noR', no2', no3', noPass⟩ := hB_no_sink hB0
            exact hbig R' u (fun _ h => h.2) ⟨hc1, g₁.cK, g₁.nc⟩ ⟨hu.1, hu.2.1⟩ (fun h => huR h.1)
              (fun a b ha ab kb nb => Classical.byContradiction fun bu =>
                noPass a b ha ab ⟨kb, fun e => nb ⟨e ▸ hc1, kb⟩, bu⟩ (fun hr => nb ⟨hr, kb⟩))
              noR' no2' no3'
        · by_cases huR : Rm u
          · -- `¬ Rm c₁ ∧ Rm u`: `B = 0` ⇒ `U₁ ∪ R'` is a strictly larger `GoodCut7B4` at `c₁`, contradicting `max1`!
            have h1 := le_total_of_mem (f := fun v => if ¬ Rm v then sup v else 0) (G.complete c₁)
            have h2 : (if ¬ Rm c₁ then sup c₁ else 0) = 1 := by simp [hc1, sup, addBoard, single, hu.2.2.symm]
            have hB0 : B = 0 := by omega
            obtain ⟨noR', no2', no3', noPass⟩ := hB_no_sink hB0
            let U' : V → Prop := fun v => U₁ v ∨ R' v
            have g' : GoodCut7B4 D U' c₁ := by
              refine ⟨fun v hv => hv.elim (g₁.sub v) (fun h => h.2.1),
                fun v hv => .inl (g₁.has1 v hv), .inl g₁.has4, g₁.cK, fun h => h.elim g₁.nc (fun h => hc1 h.1),
                ?_, fun a ha ar => ha.elim (fun h => g₁.noR a h ar) (fun h => noR' a h ar),
                fun a ha aw => ha.elim (fun h => g₁.no2 a h aw) (fun h => no2' a h aw),
                fun a ha aw => ha.elim (fun h => g₁.no3 a h aw) (fun h => no3' a h aw)⟩
              intro a b ha ab kb nb
              have nb1 : ¬ U₁ b := fun h => nb (.inl h)
              have nbr : ¬ Rm b := fun h => nb (.inr ⟨h, kb, nb1⟩)
              rcases ha with ha1 | har
              · exact g₁.exitK a b ha1 ab kb nb1
              · apply Classical.byContradiction; intro bc
                exact noPass a b har ab ⟨⟨kb, nb1⟩, bc, fun e => nbr (e ▸ huR)⟩ nbr
            have strict : sites G U₁ < sites G U' := by
              have d := sites_drop (G := G) (p := U') (a := u) (.inr ⟨huR, hu.1, hu.2.1⟩)
              have le : sites G U₁ ≤ sites G (fun v => U' v ∧ v ≠ u) :=
                sites_mono fun v hv => ⟨.inl hv, fun e => hu.2.1 (e ▸ hv)⟩
              omega
            have := hmax U' c₁ g'; omega
          · -- `¬ Rm c₁ ∧ ¬ Rm u`: `total (¬ Rm) sup ≥ 2`, contradicting `hB_le`!
            have ge2 : 2 ≤ total G.verts (fun v => if ¬ Rm v then sup v else 0) := by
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
    -- 4. Now `z` misses `K_rest`, AND `z, ExtZ` miss `r`! Call `close_L2_K23`!
    let S_in : V → Prop := fun v => U₁ v ∨ v = D.z ∨ ExtZ v
    refine D.close_L2_K23 jh₃ g₁.cK g₁.nc g₁.exitK g₁.no2 g₁.no3 hbig (S_in := S_in)
      (fun _ h => .inl h) (.inr (.inl rfl))
      (fun h => h.elim (fun h1 => by have := (g₁.sub r h1).last; simp [O, D.root] at this)
        (fun h => h.elim D.zr.symm (fun he => by have := (extZ_O r he).1; simp [O, D.root] at this)))
      (fun h => h.elim g₁.nc (fun h => h.elim (fun e => by have := g₁.cK.last; rw [e] at this; simp [O, D.cz] at this)
        (fun he => (extZ_O c₁ he).2 g₁.cK)))
      (fun v hv hd => hv.elim (fun h1 => by have := (g₁.sub v h1).last; have := D.allD4_zero hd; unfold O at this; omega)
        (fun h => h.elim (fun e => by
            subst v; rcases hd with h | h | h | h
            · exact D.dz₁ h
            · exact D.dz₂ h
            · exact D.dz₃ h
            · exact D.dz₄ h)
          (fun he => by have := (extZ_O v he).1; have := D.allD4_zero hd; unfold O at this; omega)))
      (fun v hv ko => hv.elim ko.2 (fun h => h.elim
        (fun e => by have := ko.1.last; rw [e] at this; simp [O, D.cz] at this)
        (fun he => (extZ_O v he).2 ko.1)))
      (fun a b ha ab => ?_) (fun v hv => .inl (g₁.has1 v hv)) (.inl g₁.has4) (fun v => ?_)
    · rcases ha with ha1 | rfl | ⟨z₁, zz₁, jz₁⟩
      · by_cases kb : D.K b
        · by_cases b1 : U₁ b
          · exact .inl (.inl b1)
          · exact .inr (.inl (g₁.exitK a b ha1 ab kb b1))
        · have cb : C b = 0 := (D.not_O_iff_zero b).1 fun ob => kb ((g₁.sub a ha1).tail ab ob)
          rcases D.only_zero b cb with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd ab (g₁.noR a ha1)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr rfl))))
          · exact .inl (.inr (.inl rfl))
      · by_cases kb : D.K b
        · by_cases b1 : U₁ b
          · exact .inl (.inl b1)
          · by_cases bc : b = c₁
            · exact .inr (.inl bc)
            · exact absurd ⟨b, ⟨kb, b1, bc⟩, ab⟩ hz_rest
        · by_cases ob : D.O b
          · exact .inl (.inr (.inr ⟨b, ab, .refl ⟨ob, kb⟩⟩))
          · have cb : C b = 0 := (D.not_O_iff_zero b).1 ob
            rcases D.only_zero b cb with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd ab zr_adj
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
            · exact .inr (.inr (.inr (.inr (.inr rfl))))
            · exact absurd ab (G.irrefl _)
      · by_cases kb : D.K b
        · exact absurd (kb.tail (G.symm ab) jz₁.last.1) jz₁.last.2
        · by_cases ob : D.O b
          · exact .inl (.inr (.inr ⟨z₁, zz₁, jz₁.tail ab ⟨ob, kb⟩⟩))
          · have cb : C b = 0 := (D.not_O_iff_zero b).1 ob
            rcases D.only_zero b cb with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd ⟨a, ⟨z₁, zz₁, jz₁⟩, ab⟩ ext_r
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
            · exact .inr (.inr (.inr (.inr (.inr rfl))))
            · exact .inl (.inr (.inl rfl))
    · have cov := D.cover v
      by_cases hs : S_in v ∧ v ≠ D.z
      · have ov : D.O v := hs.1.elim (fun h1 => (g₁.sub v h1).last)
          (fun h => h.elim (fun e => absurd e hs.2) (fun he => (extZ_O v he).1))
        simp only [O] at ov
        have nkr : ¬ (D.K v ∧ ¬ U₁ v ∧ v ≠ c₁) := fun kr => hs.1.elim kr.2.1 (fun h => h.elim (fun e => hs.2 e)
          (fun he => (extZ_O v he).2 kr.1))
        simp only [addBoard, onSet, if_pos hs, if_neg nkr, if_pos ov] at cov ⊢; omega
      · by_cases hk : D.K v ∧ ¬ U₁ v ∧ v ≠ c₁
        · have ov := hk.1.last; simp only [O] at ov
          simp only [addBoard, onSet, if_neg hs, if_pos hk, if_pos ov] at cov ⊢; omega
        · simp only [addBoard, onSet, if_neg hs, if_neg hk] at cov ⊢; omega

/-- **Case `7B-4` (`K h₃ ∧ K h₄`):** All four hubs lie in `K`. Always delivers `2` to `r`! -/
theorem case_7B4 (D : FFFHs G r C) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄) : Delivers G C r 2 := by
  classical
  rcases D.goodCut7B4_or_win jh₃ jh₄ with win | ex1
  · exact win
  obtain ⟨U₁, c₁, g₁, max1⟩ := D.exists_max_goodCut7B4 ex1
  have j23 : D.swap12.K D.swap12.h₃ := D.j12.symm.trans jh₃
  have j24 : D.swap12.K D.swap12.h₄ := D.j12.symm.trans jh₄
  rcases D.swap12.goodCut7B4_or_win j23 j24 with win | ex2
  · exact win
  obtain ⟨U₂, c₂, g₂, max2⟩ := D.swap12.exists_max_goodCut7B4 ex2
  have K0_eq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
  have x4_U1 : U₁ D.x₄ := g₁.has4
  have x4_U2 : U₂ D.x₄ := g₂.has4
  have h3_nU1 : ¬ U₁ D.h₃ := fun h => g₁.no3 D.h₃ h D.f₃.hw
  have h3_nU2 : ¬ U₂ D.h₃ := fun h => g₂.no3 D.h₃ h D.f₃.hw
  have j_x4_h3 : Join G D.O D.x₄ D.h₃ := (jh₄.tail (G.symm D.x₄h₄) D.O_x₄).symm.trans jh₃
  by_cases h12 : U₂ c₁ ∧ U₁ c₂
  · exfalso
    obtain ⟨u, v, _, hu, ov, nv, uv⟩ := Join.cross (U := fun x => U₁ x ∨ U₂ x) j_x4_h3
      (.inl x4_U1) (fun h => h.elim h3_nU1 h3_nU2)
    have kv : D.K v := (hu.elim (g₁.sub u) (fun h => (K0_eq u).1 (g₂.sub u h))).tail uv ov
    rcases hu with hu1 | hu2
    · exact nv (.inr ((g₁.exitK u v hu1 uv kv fun h => nv (.inl h)) ▸ h12.1))
    · exact nv (.inl ((g₂.exitK u v hu2 uv ((K0_eq v).2 kv) fun h => nv (.inr h)) ▸ h12.2))
  by_cases c1_in : U₂ c₁ ∨ c₁ = c₂
  · have nc2 : ¬ U₁ c₂ := c1_in.elim (fun h h2 => h12 ⟨h, h2⟩) (fun e => e ▸ g₁.nc)
    exact D.cut_case_7B4 jh₃ jh₄ g₁ max1 g₂ c1_in nc2
  by_cases c2_in : U₁ c₂
  · have nc1 : ¬ U₂ c₁ := fun h => c1_in (.inl h)
    have g₁_swap : GoodCut7B4 D.swap12.swap12 U₁ c₁ := g₁
    exact D.swap12.cut_case_7B4 j23 j24 g₂ max2 g₁_swap (.inl c2_in) nc1
  exfalso
  obtain ⟨u, v, _, hu, ov, nv, uv⟩ := Join.cross (U := fun x => U₁ x ∧ U₂ x) j_x4_h3
    ⟨x4_U1, x4_U2⟩ (fun h => h3_nU1 h.1)
  have kv : D.K v := (g₁.sub u hu.1).tail uv ov
  by_cases v1 : U₁ v
  · exact c2_in ((g₂.exitK u v hu.2 uv ((K0_eq v).2 kv) fun h2 => nv ⟨v1, h2⟩) ▸ v1)
  · have vc1 : v = c₁ := g₁.exitK u v hu.1 uv kv v1
    have v2 : ¬ U₂ v := vc1 ▸ fun h => c1_in (.inl h)
    exact c1_in (.inr (vc1.symm.trans (g₂.exitK u v hu.2 uv ((K0_eq v).2 kv) v2)))

end FFFHs
end Seven
#print axioms Seven.FFFHs.case_7B4
