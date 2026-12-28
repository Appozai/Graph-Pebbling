import SevenLeafSixSixA3

/-! # Shape `6A` (`FFHH`) — Part 4: `case_c_generic_subcaseB` and Generic-Cut Preparation (`A0`, `A1`)

    1. `FFHH.case_c_generic_subcaseB`: completely closes `c ∉ {h₁, h₂, h₃, h₄}` when
       `R ⊞ P₃₄ ⊞ single c 2` delivers `2` to `w₃` or `w₄`.
    2. `FFHH.generic_c_sep_h1_h2` (Step A0): in Subcase A (`R ⊞ P₃₄ ⊞ single c 2` fails `w₃, w₄ (2)`),
       proves `Delivers G C r 2 ∨ (Join (K_out \ {h₁}) c h₂ ∧ Join (K_out \ {h₂}) c h₁)`.
    3. `FFHH.generic_no_R3_when_P1c` (Step A1): in Subcase A with `1 ≤ D.P₁ c`, proves
       `Delivers G C r 2 ∨ (¬ Delivers (R ⊞ P₃₄ ⊞ single c 3) w₃ 2 ∧ ¬ Delivers ... w₄ 2)`. -/

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {C : Board V}
open Ports

namespace FFHH
variable (D : FFHH G r C)

/-! ## Section 1: Subcase B Extraction (`extract_M1_B`) and Trio Dispatch -/

private theorem extract_M1_B (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂)
    (hp1c : D.P₁ c = 0) (hp2c : D.P₂ c = 0)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2))
    (hR_c2_win : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) (single r 1))
    (hK_nr : ∀ u, D.K u → ¬ R u → ¬ G.adj u r)
    (hK_nw3 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃)
    (hK_nw4 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄) :
    Delivers G C r 2 ∨
    ∃ M : V → Prop, ∃ q : V,
      (∀ v, M v → D.K v ∧ ¬ R v ∧ v ≠ D.h₂ ∧ v ≠ c) ∧
      (∀ a b, M a → M b → Join G M a b) ∧ M D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M v) ∧
      (D.K q ∧ ¬ R q ∧ ¬ M q) ∧
      (∀ u v, M u → G.adj u v → M v ∨ v = q ∨ v = D.w₁) := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v
    · have nk : ¬ K_out v := fun h => h.2 rv
      simp [onSet, O, rv, nk, (Gcut.sub v rv).last]
    · by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
      simp [onSet, rv, kv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hP1_sub : ∀ v, 1 ≤ D.P₁ v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ c := fun v hv => by
    have kv : D.K v := D.sP₁_K v hv
    have nrv : ¬ R v := fun rv => by
      have vh1 : G.adj v D.h₁ := by
        by_cases e1 : v = a₁; · exact e1 ▸ ha₁
        by_cases e2 : v = b₁; · exact e2 ▸ hb₁
        rw [hP₁ v] at hv; simp [single, e1, e2] at hv
      exact dch1 (Gcut.exitK v D.h₁ rv vh1 D.K_h₁ Gcut.nh1).symm
    have nh2 : v ≠ D.h₂ := fun e => by have hc := D.cover D.h₂; rw [e] at hv; simp [onSet, D.f₂.hub] at hc; omega
    exact ⟨⟨kv, nrv⟩, nh2, fun e => by rw [e] at hv; omega⟩
  have hP2_sub : ∀ v, 1 ≤ D.P₂ v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ c := fun v hv => by
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R v := fun rv => by
      have vh2 : G.adj v D.h₂ := by
        by_cases e1 : v = a₂; · exact e1 ▸ ha₂
        by_cases e2 : v = b₂; · exact e2 ▸ hb₂
        rw [hP₂ v] at hv; simp [single, e1, e2] at hv
      exact dch2 (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2).symm
    have nh2 : v ≠ D.h₂ := fun e => by have hc := D.cover D.h₂; rw [e] at hv; simp [onSet, D.f₂.hub] at hc; omega
    exact ⟨⟨kv, nrv⟩, nh2, fun e => by rw [e] at hv; omega⟩
  have ha1K := hP1_sub a₁ (by rw [hP₁ a₁]; simp [single]; omega)
  have hb1K := hP1_sub b₁ (by rw [hP₁ b₁]; simp [single])
  have ha2K := hP2_sub a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2K := hP2_sub b₂ (by rw [hP₂ b₂]; simp [single])
  -- Helper: given connected `U ⊆ K_out \ {h₂, c}` holding `h₁, supp P₁`, disjoint from `supp P₂`,
  -- with unique `K_out`-exit `q`, clear `U ~ w₂` (shrinking if needed) so `M` exits ONLY `{q', w₁}`!
  have shrink_clear : ∀ (U : V → Prop) (q : V),
      (∀ v, U v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ c) → (∀ a b, U a → U b → Join G U a b) →
      U D.h₁ → (∀ v, 1 ≤ D.P₁ v → U v) → (∀ v, 1 ≤ D.P₂ v → ¬ U v) →
      K_out q → ¬ U q → (∀ a b, U a → G.adj a b → K_out b → ¬ U b → b = q) →
      Delivers G C r 2 ∨
      ∃ M : V → Prop, ∃ q' : V,
        (∀ v, M v → D.K v ∧ ¬ R v ∧ v ≠ D.h₂ ∧ v ≠ c) ∧
        (∀ a b, M a → M b → Join G M a b) ∧ M D.h₁ ∧ (∀ v, 1 ≤ D.P₁ v → M v) ∧
        (D.K q' ∧ ¬ R q' ∧ ¬ M q') ∧ (∀ u v, M u → G.adj u v → M v ∨ v = q' ∨ v = D.w₁) := by
    intro U q hUsub hUconn hh1U sP1U nP2U hqK nqU hexU
    have hKnoU_conn : ∀ a b, (K_out a ∧ ¬ U a) → (K_out b ∧ ¬ U b) → Join G (fun v => K_out v ∧ ¬ U v) a b :=
      fun a b ha hb => comp_compl_of_shell_one hKout_conn hexU ha.1 ha.2 hb.1 hb.2
    have hh2_noU : K_out D.h₂ ∧ ¬ U D.h₂ := ⟨⟨j12, Gcut.nh2⟩, fun h => (hUsub _ h).2.1 rfl⟩
    have hc_noU : K_out c ∧ ¬ U c := ⟨⟨Gcut.cK, Gcut.nc⟩, fun h => (hUsub _ h).2.2 rfl⟩
    have hcov_U : ∀ v, onSet U v + onSet (fun v => K_out v ∧ ¬ U v) v + onSet R v ≤ onSet D.O v := fun v => by
      have hkr := hcov_KR v
      have hon : onSet U v + onSet (fun v => K_out v ∧ ¬ U v) v ≤ onSet K_out v := by
        by_cases uv : U v; · simp [onSet, uv, (hUsub v uv).1]
        by_cases kv : K_out v <;> simp [onSet, uv, kv]
      omega
    have hU_hit_q : ∃ z, U z ∧ G.adj z q := by
      obtain ⟨z, jz, zq⟩ := reach_unique_shell hKout_conn (fun v uv => (hUsub v uv).1) hh1U hqK nqU hexU
      exact ⟨z, jz.last, zq⟩
    rcases D.menger2_cut_or_flow hUconn hU_hit_q D.f₁.four D.f₁.even sP1U (D.O_ne_r_w hqK.1.last).2.2.1 nqU
        (fun h => (D.O_ne_r_w (hUsub _ h).1.1.last).2.2.1 rfl) with hflow | ⟨M₁, q₁, subM, sPM, noW2, hq1_c, hexM, _⟩
    · left
      have s_h2_to_c : ∀ (A : V → Prop), (∀ v, A v → K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ c) →
          (∀ a b, (A a ∨ a = D.h₂ ∨ a = c) → (A b ∨ b = D.h₂ ∨ b = c) →
            Join G (fun v => A v ∨ v = D.h₂ ∨ v = c) a b) →
          Can G (single D.h₂ 2 ⊞ onSet A ⊞ single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
        intro A hAsub hAconn
        obtain ⟨p, jp, ph2⟩ := (hAconn c D.h₂ (.inr (.inr rfl)) (.inr (.inl rfl))).hit_first dch2
        have sc : Can G (single D.h₂ 2 ⊞ onSet A) (single c 1) := by
          by_cases pc : p = c
          · subst p; exact (Can.move (G.symm ph2)).more fun v => by simp only [addBoard]; omega
          · obtain ⟨p', jp', p'c⟩ := jp.symm.hit_first pc
            have jp'' : Join G A p p' := jp'.mono fun x ⟨hx, xc⟩ => hx.1.elim id (fun h => h.elim (fun e => absurd e hx.2) (fun e => absurd e xc))
            exact (((Can.move (G.symm ph2)).left (onSet A)).trans
              ((D.send_one_from_extra jp'' p'c (fun h => (hAsub _ h).2.2.2 rfl)).more fun v => by simp only [addBoard]; omega)).more fun v => by
                simp only [addBoard]; omega
        exact (((sc.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
          (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
            simp only [addBoard]; omega
      have w1_step : Can G (single D.w₂ 1 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₂.door.1 (Can.refl _) (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
      have w2_step : Can G (single q 1 ⊞ single a₂ 2 ⊞ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) ⊞
          (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
        by_cases qh2 : q = D.h₂
        · subst q
          have hcon : ∀ a b, ((K_out a ∧ ¬ U a ∧ a ≠ D.h₂ ∧ a ≠ c) ∨ a = D.h₂ ∨ a = c) →
              ((K_out b ∧ ¬ U b ∧ b ≠ D.h₂ ∧ b ≠ c) ∨ b = D.h₂ ∨ b = c) →
              Join G (fun v => (K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ c) ∨ v = D.h₂ ∨ v = c) a b := fun a b ha hb =>
            (hKnoU_conn a b (ha.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => h.elim (fun e => e ▸ hh2_noU) (fun e => e ▸ hc_noU)))
              (hb.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => h.elim (fun e => e ▸ hh2_noU) (fun e => e ▸ hc_noU)))).mono fun v hv => by
                by_cases e2 : v = D.h₂; exact .inr (.inl e2)
                by_cases e3 : v = c; exact .inr (.inr e3)
                exact .inl ⟨hv.1, hv.2, e2, e3⟩
          have hstep := s_h2_to_c (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ c) (fun _ h => h) hcon
          have h2make : Can G (single D.h₂ 1 ⊞ single a₂ 2) (single D.h₂ 2) :=
            (((Can.move ha₂).left (single D.h₂ 1)).less fun v => by by_cases e : v = D.h₂ <;> simp [addBoard, single, e]).more fun v => by
              simp only [addBoard]; omega
          refine (h2make.left (onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ c) ⊞ single c 1 ⊞
            (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans (hstep.more fun v => by simp only [addBoard]; omega) |>.more fun v => ?_
          have hon : onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ c) v + single c 1 v ≤
              onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) v := by
            by_cases e : v = c; · subst v; simp [onSet, single, hc_noU, dch2]
            by_cases k : K_out v ∧ ¬ U v ∧ v ≠ D.h₂ <;> simp [onSet, single, e, k]
          simp only [addBoard]; omega
        · by_cases jqc : Join G (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) q c
          · have sq_c : Can G (single q 1 ⊞ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ c) ⊞ single c 1) (single c 2) := by
              by_cases qc : q = c
              · subst q; exact (Can.refl _).less fun v => by by_cases e : v = c <;> simp [addBoard, single, e]
              · obtain ⟨p, jp, pc⟩ := jqc.hit_first qc
                have jp' : Join G (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ c) q p :=
                  jp.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
                exact (((D.send_one_from_extra jp' pc (fun h => h.2.2.2 rfl)).left (single c 1)).less fun v => by
                  by_cases e : v = c <;> simp [addBoard, single, e]).more fun v => by simp only [addBoard]; omega
            refine ((sq_c.left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
              (hR_c2_win.more fun v => by simp only [addBoard]; omega)).more fun v => ?_
            have hon : onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂ ∧ v ≠ c) v + single c 1 v ≤
                onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) v := by
              by_cases e : v = c; · subst v; simp [onSet, single, hc_noU, dch2]
              by_cases k : K_out v ∧ ¬ U v ∧ v ≠ D.h₂ <;> simp [onSet, single, e, k]
            simp only [addBoard]; omega
          · let Cq : V → Prop := Join G (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) q
            let A : V → Prop := fun v => K_out v ∧ ¬ U v ∧ ¬ Cq v ∧ v ≠ D.h₂ ∧ v ≠ c
            have nCqh2 : ¬ Cq D.h₂ := fun j => j.last.2.2 rfl
            have nCqc : ¬ Cq c := jqc
            have hexCq : ∀ a b, Cq a → G.adj a b → (K_out b ∧ ¬ U b) → ¬ Cq b → b = D.h₂ := fun a b ha ab kb ncb =>
              Classical.byContradiction fun bh2 => ncb (ha.tail ab ⟨kb.1, kb.2, bh2⟩)
            obtain ⟨z, jz, zh2⟩ := reach_unique_shell hKnoU_conn (M := Cq) (fun _ h => ⟨h.last.1, h.last.2.1⟩)
              (Join.refl ⟨hqK, nqU, qh2⟩) hh2_noU nCqh2 hexCq
            have sq_h2 : Can G (onSet Cq ⊞ single q 1) (single D.h₂ 1) := D.send_one_from_extra jz zh2 nCqh2
            have h2make : Can G (onSet Cq ⊞ single q 1 ⊞ single a₂ 2) (single D.h₂ 2) :=
              (sq_h2.add (Can.move ha₂)).less fun v => by by_cases e : v = D.h₂ <;> simp [addBoard, single, e]
            have hAconn : ∀ a b, (A a ∨ a = D.h₂ ∨ a = c) → (A b ∨ b = D.h₂ ∨ b = c) →
                Join G (fun v => A v ∨ v = D.h₂ ∨ v = c) a b := fun a b ha hb => by
              have h1 : K_out a ∧ ¬ U a ∧ ¬ Cq a := ha.elim (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
                (fun h => h.elim (fun e => e ▸ ⟨hh2_noU.1, hh2_noU.2, nCqh2⟩) (fun e => e ▸ ⟨hc_noU.1, hc_noU.2, nCqc⟩))
              have h2 : K_out b ∧ ¬ U b ∧ ¬ Cq b := hb.elim (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
                (fun h => h.elim (fun e => e ▸ ⟨hh2_noU.1, hh2_noU.2, nCqh2⟩) (fun e => e ▸ ⟨hc_noU.1, hc_noU.2, nCqc⟩))
              exact (comp_compl_of_shell_one hKnoU_conn hexCq ⟨h1.1, h1.2.1⟩ h1.2.2 ⟨h2.1, h2.2.1⟩ h2.2.2).mono fun v ⟨kv, ncq⟩ => by
                by_cases e2 : v = D.h₂; exact .inr (.inl e2)
                by_cases e3 : v = c; exact .inr (.inr e3)
                exact .inl ⟨kv.1, kv.2, ncq, e2, e3⟩
            have hstep := s_h2_to_c A (fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩) hAconn
            refine ((h2make.left (onSet A ⊞ single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans
              (hstep.more fun v => by simp only [addBoard]; omega)).more fun v => ?_
            have hon : onSet Cq v + onSet A v + single c 1 v ≤ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) v := by
              by_cases ec : v = c; · subst v; simp [onSet, single, nCqc, A, hc_noU, dch2]
              by_cases cv : Cq v; · simp [onSet, single, ec, cv, A, cv.last]
              by_cases av : A v; · simp [onSet, single, ec, cv, av, av.1, av.2.1, av.2.2.2.1]
              simp [onSet, single, ec, cv, av]
            simp only [addBoard]; omega
      refine Can.deliver.1 ((hflow.left ((single b₂ 2 ⊞ single D.h₂ 1) ⊞
          (single a₂ 2 ⊞ onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)))).trans
        (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
          simp only [addBoard]; omega) |>.more fun v => ?_)
      have hc := D.cover v; have hcv := hcov_U v; have hp2 := hP₂ v
      have hon : single D.h₂ 1 v + onSet (fun v => K_out v ∧ ¬ U v ∧ v ≠ D.h₂) v ≤ onSet (fun v => K_out v ∧ ¬ U v) v := by
        by_cases e : v = D.h₂; · subst v; simp [onSet, single, hh2_noU]
        by_cases k : K_out v ∧ ¬ U v <;> simp [onSet, single, e, k]
      unfold FFHH.O at hcv; simp only [addBoard]; omega
    · -- Cut `(M₁, q₁)` inside `U` (`M₁ ≁ w₂`, `supp P₁ ⊆ M₁`)!
      have hq1K : K_out q₁ := hq1_c.elim (fun e => e ▸ hqK) (fun h => (hUsub q₁ h.1).1)
      have nq1M : ¬ M₁ q₁ := hq1_c.elim (fun e m => nqU (e ▸ subM q₁ m)) (fun h => h.2)
      have hexM_K : ∀ a b, M₁ a → G.adj a b → K_out b → ¬ M₁ b → b = q₁ := fun a b ma ab kb nmb => by
        by_cases ub : U b
        · exact hexM a b ma ab (.inl ub) nmb
        · have bq : b = q := hexU a b (subM a ma) ab kb ub
          exact hexM a b ma ab (.inr bq) nmb
      have ha1M : M₁ a₁ := sPM a₁ (by rw [hP₁ a₁]; simp [single]; omega)
      have hb1M : M₁ b₁ := sPM b₁ (by rw [hP₁ b₁]; simp [single])
      by_cases hh1M : M₁ D.h₁
      · let U₁ : V → Prop := Join G M₁ D.h₁
        have sP1U1 : ∀ v, 1 ≤ D.P₁ v → U₁ v := fun v hv => by
          have vh1 : G.adj v D.h₁ := by
            by_cases e1 : v = a₁; · exact e1 ▸ ha₁
            by_cases e2 : v = b₁; · exact e2 ▸ hb₁
            rw [hP₁ v] at hv; simp [single, e1, e2] at hv
          exact (Join.refl hh1M).tail (G.symm vh1) (sPM v hv)
        have hU1_ex : ∀ a b, U₁ a → G.adj a b → M₁ b ∨ b = q₁ ∨ b = D.w₁ := fun a b ha ab => by
          by_cases ob : D.O b
          · have kb : D.K b := (hUsub a (subM a ha.last)).1.1.tail ab ob
            by_cases rb : R b
            · exact absurd (Gcut.exitK b a rb (G.symm ab) (hUsub a (subM a ha.last)).1.1 (hUsub a (subM a ha.last)).1.2)
                (hUsub a (subM a ha.last)).2.2
            by_cases mb : M₁ b; · exact .inl mb
            exact .inr (.inl (hexM_K a b ha.last ab ⟨kb, rb⟩ mb))
          · have cz : C b = 0 := (D.not_O_iff_zero b).1 ob
            have haK := (hUsub a (subM a ha.last)).1
            rcases D.only_zero b cz with rfl | rfl | rfl | rfl | rfl
            · exact absurd ab (hK_nr a haK.1 haK.2)
            · exact .inr (.inr rfl)
            · exact absurd ab (noW2 a ha.last)
            · exact absurd ab (hK_nw3 a haK.1 haK.2)
            · exact absurd ab (hK_nw4 a haK.1 haK.2)
        refine .inr ⟨U₁, q₁, fun v j => have h := hUsub v (subM v j.last); ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩,
          fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha, .refl hh1M, sP1U1,
          ⟨hq1K.1, hq1K.2, fun j => nq1M j.last⟩, fun a b ha ab => ?_⟩
        rcases hU1_ex a b ha ab with mb | bq | bw
        · exact .inl (ha.tail ab mb)
        · exact .inr (.inl bq)
        · exact .inr (.inr bw)
      · -- `h₁ ∉ M₁`: `a₁ ~ h₁` forces `q₁ = h₁`, so `A₁ := Join M₁ a₁` exits `G` ONLY at `{h₁, w₁}` → `A₁ ~ w₁` → delivery
        left
        have hq1_h1 : q₁ = D.h₁ := (hexM_K a₁ D.h₁ ha1M ha₁ ⟨D.K_h₁, Gcut.nh1⟩ hh1M).symm
        let A₁ : V → Prop := Join G M₁ a₁
        have nrA : ¬ A₁ r := fun j => (D.O_ne_r_w (hUsub r (subM r j.last)).1.1.last).1 rfl
        obtain ⟨u, z, hu, nz, uz, zh1, _⟩ := cutless_of_two D.conn A₁ D.h₁ (D.O_ne_r_w D.O_h₁).1 ⟨a₁, .refl ha1M⟩ nrA (fun _ _ => id)
        have hzw1 : z = D.w₁ := by
          by_cases oz : D.O z
          · have kz : D.K z := (hUsub u (subM u hu.last)).1.1.tail uz oz
            by_cases rz : R z
            · exact absurd (Gcut.exitK z u rz (G.symm uz) (hUsub u (subM u hu.last)).1.1 (hUsub u (subM u hu.last)).1.2)
                (hUsub u (subM u hu.last)).2.2
            by_cases mz : M₁ z; · exact absurd (hu.tail uz mz) nz
            exact absurd (hq1_h1 ▸ hexM_K u z hu.last uz ⟨kz, rz⟩ mz) zh1
          · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
            have huK := (hUsub u (subM u hu.last)).1
            rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
            · exact absurd uz (hK_nr u huK.1 huK.2)
            · rfl
            · exact absurd uz (noW2 u hu.last)
            · exact absurd uz (hK_nw3 u huK.1 huK.2)
            · exact absurd uz (hK_nw4 u huK.1 huK.2)
        have nw1A : ¬ A₁ D.w₁ := fun j => (D.O_ne_r_w (hUsub _ (subM _ j.last)).1.1.last).2.1 rfl
        have s1 : Can G (onSet A₁ ⊞ single a₁ 2) (single D.w₁ 1) :=
          D.send_one_from_comp (Join.in_comp hu (.refl ha1M)) (hzw1 ▸ uz) nw1A
        have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
        have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U v) ⊞ D.P₂)) (single r 1) :=
          ((hR_to_c.left (onSet (fun v => K_out v ∧ ¬ U v) ⊞ D.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (hKnoU_conn c D.h₂ hc_noU hh2_noU)).more fun v => by
              by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov_U v; have hp := hP₁ v
        have hon : onSet A₁ v + single D.h₁ 1 v ≤ onSet U v := by
          by_cases e : v = D.h₁
          · subst v; have na : ¬ A₁ D.h₁ := fun j => hh1M j.last; simp [onSet, single, na, hh1U]
          · by_cases av : A₁ v; · simp [onSet, single, e, av, subM v av.last]
            simp [onSet, single, e, av]
        unfold FFHH.O at hcv; simp only [addBoard]; omega
  -- Run `menger_cap (k = 4)` on `K_out`: `Pass := K_out \ {h₂, c}`, `Sink := {h₂ (3), c (1)}`, `sup := P₁/2 + P₂/2`!
  let Pass : V → Prop := fun v => K_out v ∧ v ≠ D.h₂ ∧ v ≠ c
  let Sink : V → Prop := fun v => v = D.h₂ ∨ v = c
  let cs : V → Nat := fun v => if v = D.h₂ then 3 else 1
  let sup : V → Nat := fun v => D.P₁ v / 2 + D.P₂ v / 2
  have hsup4 : total G.verts sup = 4 := by
    have h1 := D.full_half_four D.f₁; have h2 := D.full_half_four D.f₂
    unfold mass at h1 h2; dsimp only [sup]; rw [total_add]; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have p1z : D.P₁ v = 0 := Classical.byContradiction fun h => have hp := hP1_sub v (by omega); hs.elim hp.2.1 hp.2.2
    have p2z : D.P₂ v = 0 := Classical.byContradiction fun h => have hp := hP2_sub v (by omega); hs.elim hp.2.1 hp.2.2
    simp [sup, p1z, p2z]
  have hB : ∀ v, ¬ Sink v → (@ite _ (Pass v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤ (onSet Pass ⊞ D.P₁ ⊞ D.P₂) v := fun v _ => by
    have e1 := D.f₁.even v; have e2 := D.f₂.even v
    by_cases pv : Pass v <;> simp [addBoard, onSet, sup, pv] <;> omega
  rcases menger_cap (G := G) sup cs Pass Sink 4 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
  · left
    have hcan := can_of_menger_cap (B := onSet Pass ⊞ D.P₁ ⊞ D.P₂) adj stop bal hB
    have hsum : into G m D.h₂ + into G m c = 4 := by
      have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => (if v = D.h₂ then into G m D.h₂ else 0) + (if v = c then into G m c else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = D.h₂; · subst v; simp [Sink, Ne.symm dch2]
          by_cases e2 : v = c; · subst v; simp [Sink, e1]
          simp [Sink, e1, e2]
      have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 4 :=
        (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
      rw [eq2, total_add, total_ite_eq G.nodup (G.complete D.h₂), total_ite_eq G.nodup (G.complete c)] at hit'
      exact hit'
    have c1 : into G m D.h₂ ≤ 3 := by simpa [cs] using cap D.h₂ (.inl rfl)
    have c2 : into G m c ≤ 1 := by simpa [cs, dch2] using cap c (.inr rfl)
    have h31 : Can G (onSet Pass ⊞ D.P₁ ⊞ D.P₂) (single D.h₂ 3 ⊞ single c 1) := hcan.less fun v => by
      by_cases e1 : v = D.h₂; · subst v; simp [Sink, addBoard, single, Ne.symm dch2]; omega
      by_cases e2 : v = c; · subst v; simp [Sink, addBoard, single, e1]; omega
      simp [addBoard, single, e1, e2]
    have w12 : Can G ((single D.h₂ 3 ⊞ single c 1) ⊞ (single D.h₂ 1 ⊞ single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))) (single r 2) := by
      have p1 : Can G (single D.h₂ 3 ⊞ single D.h₂ 1) (single r 1) :=
        ((Can.refl _).less fun v => by by_cases e : v = D.h₂ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₂.hw D.f₂.door.1)
      have p2 : Can G (single c 1 ⊞ single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega
      exact ((p1.add p2).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
        simp only [addBoard]; omega
    refine Can.deliver.1 (((h31.left (single D.h₂ 1 ⊞ single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))).trans
      (w12.more fun v => by simp only [addBoard]; omega)).more fun v => ?_)
    have hc := D.cover v; have hkr := hcov_KR v
    have hon : onSet Pass v + single D.h₂ 1 v + single c 1 v ≤ onSet K_out v := by
      by_cases e2 : v = D.h₂; · subst v; simp [onSet, single, K_out, Pass, j12, Gcut.nh2, Ne.symm dch2]
      by_cases e3 : v = c; · subst v; simp [onSet, single, K_out, Pass, Gcut.cK, Gcut.nc, e2]
      by_cases kv : K_out v <;> simp [onSet, single, Pass, e2, e3, kv]
    unfold FFHH.O at hkr; simp only [addBoard]; omega
  · let M : V → Prop := fun v => S₀ v ∧ Pass v
    have hcut : total G.verts (fun v => if ¬ M v then sup v else 0) +
        sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
        (if ∃ a, M a ∧ G.adj a D.h₂ then 3 else 0) +
        (if ∃ a, M a ∧ G.adj a c then 1 else 0) ≤ 3 := by
      have hsup : total G.verts (fun v => if ¬ M v then sup v else 0) =
          total G.verts (fun v => if ¬ S₀ v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases pv : Pass v; · by_cases sv : S₀ v <;> simp [M, sv, pv]
          · have p1z : D.P₁ v = 0 := Classical.byContradiction fun h => pv (hP1_sub v (by omega))
            have p2z : D.P₂ v = 0 := Classical.byContradiction fun h => pv (hP2_sub v (by omega))
            simp [sup, p1z, p2z]
      have eq_rhs : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a D.h₂ then 3 else 0) + (if ∃ a, M a ∧ G.adj a c then 1 else 0) =
          total G.verts (fun w => (if ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = D.h₂ then (if ∃ a, M a ∧ G.adj a D.h₂ then 3 else 0) else 0) +
            (if w = c then (if ∃ a, M a ∧ G.adj a c then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_ite_eq G.nodup (G.complete D.h₂), total_ite_eq G.nodup (G.complete c)]
        unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w <;> simp [h]
      have le_cut : total G.verts (fun w => (if ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
            (if w = D.h₂ then (if ∃ a, M a ∧ G.adj a D.h₂ then 3 else 0) else 0) +
            (if w = c then (if ∃ a, M a ∧ G.adj a c then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        by_cases wh2 : w = D.h₂
        · subst w; have nrs : ¬ S₀ D.h₂ := fun h => subS D.h₂ h (.inl rfl)
          simp only [Pass, ne_eq, not_true_eq_false, false_and, and_false, Ne.symm dch2, if_false, ite_true]
          by_cases ex : ∃ a, M a ∧ G.adj a D.h₂
          · obtain ⟨a, ha, ah⟩ := ex; have ex' : ∃ a, M a ∧ G.adj a D.h₂ := ⟨a, ha, ah⟩
            have h2 : ¬ S₀ D.h₂ ∧ ∃ u, S₀ u ∧ G.adj u D.h₂ := ⟨nrs, a, ha.1, ah⟩
            have hs : Sink D.h₂ := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs, ite_true]; omega
          · simp only [if_neg ex]; omega
        · by_cases wc : w = c
          · subst w; have nrs : ¬ S₀ c := fun h => subS c h (.inr rfl)
            simp only [Pass, ne_eq, not_true_eq_false, false_and, and_false, wh2, if_false, ite_true]
            by_cases ex : ∃ a, M a ∧ G.adj a c
            · obtain ⟨a, ha, ah⟩ := ex; have ex' : ∃ a, M a ∧ G.adj a c := ⟨a, ha, ah⟩
              have h2 : ¬ S₀ c ∧ ∃ u, S₀ u ∧ G.adj u c := ⟨nrs, a, ha.1, ah⟩
              have hs : Sink c := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs, if_neg wh2]; omega
            · simp only [if_neg ex]; omega
          · simp only [wh2, wc, if_false]
            by_cases hw : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w
            · obtain ⟨nmw, pw, a, ha, aw⟩ := hw; have hw' : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w := ⟨nmw, pw, a, ha, aw⟩
              have nrs : ¬ S₀ w := fun h => nmw ⟨h, pw⟩
              have h2 : ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w := ⟨nrs, a, ha.1, aw⟩
              have ns : ¬ Sink w := fun hs => hs.elim wh2 wc
              simp only [if_pos hw', if_pos h2, if_neg ns, if_pos pw]; omega
            · simp only [if_neg hw]; omega
      omega
    have hM_ne : ∃ a₀, M a₀ := by
      apply Classical.byContradiction; intro no
      have hle : total G.verts sup ≤ total G.verts (fun v => if ¬ M v then sup v else 0) :=
        total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
      omega
    by_cases hit2 : ∃ a, M a ∧ G.adj a D.h₂
    · rw [if_pos hit2] at hcut
      have hsup0 : total G.verts (fun v => if ¬ M v then sup v else 0) = 0 := by omega
      have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by omega
      have hM_nc : ∀ a, M a → ¬ G.adj a c := fun a ma ah => by
        have e : ∃ a, M a ∧ G.adj a c := ⟨a, ma, ah⟩; rw [if_pos e] at hcut; omega
      have hP1M : ∀ v, 1 ≤ D.P₁ v → M v := fun v hv => Classical.byContradiction fun nm => by
        have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete v)
        have ev := D.f₁.even v; have hp : 1 ≤ (if ¬ M v then sup v else 0) := by simp [nm, sup]; omega
        omega
      have hP2M : ∀ v, 1 ≤ D.P₂ v → M v := fun v hv => Classical.byContradiction fun nm => by
        have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete v)
        have ev := D.f₂.even v; have hp : 1 ≤ (if ¬ M v then sup v else 0) := by simp [nm, sup]; omega
        omega
      have ha1M : M a₁ := hP1M a₁ (by rw [hP₁ a₁]; simp [single]; omega)
      have ha2M : M a₂ := hP2M a₂ (by rw [hP₂ a₂]; simp [single]; omega)
      have hb2M : M b₂ := hP2M b₂ (by rw [hP₂ b₂]; simp [single])
      have hexM : ∀ a b, M a → G.adj a b → K_out b → ¬ M b → b = D.h₂ := fun a b ma ab kb nmb => by
        have bc : b ≠ c := fun e => hM_nc a ma (e ▸ ab)
        apply Classical.byContradiction; intro bh2
        have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b)
          ⟨nmb, ⟨kb, bh2, bc⟩, a, ma, ab⟩
        omega
      have hh1M : M D.h₁ := Classical.byContradiction fun nh1 =>
        D.dh₁₂ (hexM a₁ D.h₁ ha1M ha₁ ⟨D.K_h₁, Gcut.nh1⟩ nh1)
      have hKnoM_conn : Join G (fun v => K_out v ∧ ¬ M v) D.h₂ c :=
        comp_compl_of_shell_one hKout_conn hexM ⟨j12, Gcut.nh2⟩ (fun h => h.2.2.1 rfl) ⟨Gcut.cK, Gcut.nc⟩ (fun h => h.2.2.2 rfl)
      have w_b2_h2_R : ∀ (b' : V), G.adj b' D.h₂ →
          Can G (single b' 2 ⊞ onSet (fun v => K_out v ∧ ¬ M v) ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
        intro b' hb'
        obtain ⟨p, jp, ph2⟩ := hKnoM_conn.symm.hit_first dch2
        have sc : Can G (single b' 2 ⊞ onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ c)) (single c 1) := by
          by_cases pc : p = c
          · subst p
            exact ((D.pair_to_hub_extra hb').trans (Can.move (G.symm ph2))).more fun v => by
              by_cases e : v = D.h₂
              · subst v; have nm2 : ¬ M D.h₂ := fun h => h.2.2.1 rfl
                simp [addBoard, onSet, single, K_out, j12, Gcut.nh2, nm2, Ne.symm dch2]
              simp [addBoard, single, e]
          · obtain ⟨p', jp', p'c⟩ := jp.symm.hit_first pc
            have jp'' : Join G (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ c) p p' :=
              jp'.mono fun _ h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
            have st := (((D.pair_to_hub_extra hb').trans (Can.move (G.symm ph2))).left
              (onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ c))).trans
              ((D.send_one_from_extra jp'' p'c (fun h => h.2.2.2 rfl)).more fun v => by simp only [addBoard]; omega)
            refine st.more fun v => ?_
            have hon : single D.h₂ 1 v + onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ D.h₂ ∧ v ≠ c) v ≤
                onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ c) v := by
              by_cases e : v = D.h₂
              · subst v; have nm2 : ¬ M D.h₂ := fun h => h.2.2.1 rfl
                simp [onSet, single, K_out, j12, Gcut.nh2, nm2, Ne.symm dch2]
              · by_cases k : K_out v ∧ ¬ M v ∧ v ≠ c <;> simp [onSet, single, e, k]
            simp only [addBoard]; omega
        refine (((sc.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
          (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => ?_
        have hon : onSet (fun v => K_out v ∧ ¬ M v ∧ v ≠ c) v + single c 1 v ≤ onSet (fun v => K_out v ∧ ¬ M v) v := by
          by_cases e : v = c
          · subst v; have nmc : ¬ M c := fun h => h.2.2.2 rfl
            simp [onSet, single, K_out, Gcut.cK, Gcut.nc, nmc]
          · by_cases k : K_out v ∧ ¬ M v <;> simp [onSet, single, e, k]
        simp only [addBoard]; omega
      by_cases ja2 : Join G M D.h₁ a₂
      · left
        have w1 : Can G (onSet M ⊞ D.P₁ ⊞ single a₂ 2) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₁ ja2.symm).more fun v => by
            by_cases e : v = a₂ <;> simp [addBoard, single, e] <;> omega
        refine D.deliver_of_can w1 (w_b2_h2_R b₂ hb₂) fun v => ?_
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP₂ v
        have hon : onSet M v + onSet (fun v => K_out v ∧ ¬ M v) v ≤ onSet K_out v := by
          by_cases mv : M v; · simp [onSet, mv, mv.2.1]
          by_cases kv : K_out v <;> simp [onSet, mv, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      by_cases jb2 : Join G M D.h₁ b₂
      · left
        have w1 : Can G (onSet M ⊞ D.P₁ ⊞ single b₂ 2) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₁ jb2.symm).more fun v => by
            by_cases e : v = b₂ <;> simp [addBoard, single, e] <;> omega
        refine D.deliver_of_can w1 (w_b2_h2_R a₂ ha₂) fun v => ?_
        have hc := D.cover v; have hkr := hcov_KR v; have hp := hP₂ v
        have hon : onSet M v + onSet (fun v => K_out v ∧ ¬ M v) v ≤ onSet K_out v := by
          by_cases mv : M v; · simp [onSet, mv, mv.2.1]
          by_cases kv : K_out v <;> simp [onSet, mv, kv]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
      let U : V → Prop := Join G M D.h₁
      exact shrink_clear U D.h₂ (fun v j => j.last.2) (fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha)
        (.refl hh1M) (fun v hv => by
          have vh1 : G.adj v D.h₁ := by
            by_cases e1 : v = a₁; · exact e1 ▸ ha₁
            by_cases e2 : v = b₁; · exact e2 ▸ hb₁
            rw [hP₁ v] at hv; simp [single, e1, e2] at hv
          exact (Join.refl hh1M).tail (G.symm vh1) (hP1M v hv))
        (fun v hv ju => by
          by_cases e1 : v = a₂; · exact ja2 (e1 ▸ ju)
          by_cases e2 : v = b₂; · exact jb2 (e2 ▸ ju)
          rw [hP₂ v] at hv; simp [single, e1, e2] at hv)
        ⟨j12, Gcut.nh2⟩ (fun j => j.last.2.2.1 rfl)
        (fun a b ha ab kb nub => hexM a b ha.last ab kb (fun mb => nub (ha.tail ab mb)))
    · rw [if_neg hit2] at hcut
      have hP2_out : ∀ v, 1 ≤ D.P₂ v → ¬ M v := fun v hv mv => by
        have vh2 : G.adj v D.h₂ := by
          by_cases e1 : v = a₂; · exact e1 ▸ ha₂
          by_cases e2 : v = b₂; · exact e2 ▸ hb₂
          rw [hP₂ v] at hv; simp [single, e1, e2] at hv
        exact hit2 ⟨v, mv, vh2⟩
      have hsup_ge2 : 2 ≤ total G.verts (fun v => if ¬ M v then sup v else 0) := by
        have h2 := D.full_half_four D.f₂; unfold mass at h2
        have hle : total G.verts (fun v => D.P₂ v / 2) ≤ total G.verts (fun v => if ¬ M v then sup v else 0) :=
          total_le_total fun v _ => by
            by_cases hv : 1 ≤ D.P₂ v; · rw [if_pos (hP2_out v hv)]; dsimp only [sup]; omega
            · have pz : D.P₂ v = 0 := by omega
              simp [pz]
        omega
      obtain ⟨a₀, ha₀⟩ := hM_ne
      have hex1 : 1 ≤ sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a c then 1 else 0) := by
        obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn hKout_conn ha₀.2.1 ha₀ ⟨Gcut.cK, Gcut.nc⟩ (fun h => h.2.2.2 rfl)
        have bh2 : b ≠ D.h₂ := fun e => hit2 ⟨a, ma, e ▸ ab⟩
        by_cases bc : b = c
        · have e : ∃ a, M a ∧ G.adj a c := ⟨a, ma, bc ▸ ab⟩; rw [if_pos e]; omega
        · have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, ⟨kb, bh2, bc⟩, a, ma, ab⟩
          omega
      have hsup_eq2 : total G.verts (fun v => if ¬ M v then sup v else 0) = 2 := by omega
      have hP1M : ∀ v, 1 ≤ D.P₁ v → M v := fun v hv => Classical.byContradiction fun nm => by
        have h2 := D.full_half_four D.f₂; unfold mass at h2
        have hle : total G.verts (fun w => D.P₂ w / 2 + (if w = v then 1 else 0)) ≤
            total G.verts (fun w => if ¬ M w then sup w else 0) :=
          total_le_total fun w _ => by
            by_cases wv : w = v
            · subst w; have ev := D.f₁.even v; simp only [if_pos nm, ite_true, sup]; omega
            · simp only [if_neg wv, Nat.add_zero]
              by_cases hw : 1 ≤ D.P₂ w; · rw [if_pos (hP2_out w hw)]; dsimp only [sup]; omega
              · have pz : D.P₂ w = 0 := by omega
                simp [pz]
        rw [total_add, total_ite_eq G.nodup (G.complete v)] at hle; omega
      have ha1M : M a₁ := hP1M a₁ (by rw [hP₁ a₁]; simp [single]; omega)
      have hb1M : M b₁ := hP1M b₁ (by rw [hP₁ b₁]; simp [single])
      have hexM_ex : ∃ q, K_out q ∧ ¬ M q ∧ ∀ a b, M a → G.adj a b → K_out b → ¬ M b → b = q := by
        by_cases hc_hit : ∃ a, M a ∧ G.adj a c
        · rw [if_pos hc_hit] at hcut
          have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by omega
          refine ⟨c, ⟨Gcut.cK, Gcut.nc⟩, fun h => h.2.2.2 rfl, fun a b ma ab kb nmb => ?_⟩
          have bh2 : b ≠ D.h₂ := fun e => hit2 ⟨a, ma, e ▸ ab⟩
          apply Classical.byContradiction; intro bc
          have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, ⟨kb, bh2, bc⟩, a, ma, ab⟩
          omega
        · rw [if_neg hc_hit] at hcut hex1
          have hsh1 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 1 := by omega
          obtain ⟨a, q, ma, kq, nmq, aq⟩ := exists_shell_of_conn hKout_conn ha₀.2.1 ha₀ ⟨Gcut.cK, Gcut.nc⟩ (fun h => h.2.2.2 rfl)
          have qh2 : q ≠ D.h₂ := fun e => hit2 ⟨a, ma, e ▸ aq⟩
          have qc : q ≠ c := fun e => hc_hit ⟨a, ma, e ▸ aq⟩
          refine ⟨q, kq, nmq, fun u v mu uv kv nmv => ?_⟩
          have vh2 : v ≠ D.h₂ := fun e => hit2 ⟨u, mu, e ▸ uv⟩
          have vc : v ≠ c := fun e => hc_hit ⟨u, mu, e ▸ uv⟩
          apply Classical.byContradiction; intro vq
          have d1 := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := q) ⟨nmq, ⟨kq, qh2, qc⟩, a, ma, aq⟩
          have d2 := sites_drop (G := G) (p := fun w => (¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) ∧ w ≠ q) (a := v)
            ⟨⟨nmv, ⟨kv, vh2, vc⟩, u, mu, uv⟩, vq⟩
          omega
      obtain ⟨q, hqK, nqM, hexM⟩ := hexM_ex
      by_cases hh1M : M D.h₁
      · let U : V → Prop := Join G M D.h₁
        exact shrink_clear U q (fun v j => j.last.2) (fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha)
          (.refl hh1M) (fun v hv => by
            have vh1 : G.adj v D.h₁ := by
              by_cases e1 : v = a₁; · exact e1 ▸ ha₁
              by_cases e2 : v = b₁; · exact e2 ▸ hb₁
              rw [hP₁ v] at hv; simp [single, e1, e2] at hv
            exact (Join.refl hh1M).tail (G.symm vh1) (hP1M v hv))
          (fun v hv ju => hP2_out v hv ju.last) hqK (fun j => nqM j.last)
          (fun a b ha ab kb nub => hexM a b ha.last ab kb (fun mb => nub (ha.tail ab mb)))
      · -- `h₁ ∉ M`: `a₁ ~ h₁` forces `q = h₁`, so `A₁ := Join M a₁` exits `K_out` ONLY at `h₁`!
        have hqh1 : q = D.h₁ := (hexM a₁ D.h₁ ha1M ha₁ ⟨D.K_h₁, Gcut.nh1⟩ hh1M).symm
        let A₁ : V → Prop := Join G M a₁
        have nrA : ¬ A₁ r := fun j => (D.O_ne_r_w j.last.2.1.1.last).1 rfl
        have hA_exK : ∀ u v, A₁ u → G.adj u v → K_out v → ¬ A₁ v → v = D.h₁ := fun u v hu uv kv nav =>
          hqh1 ▸ hexM u v hu.last uv kv (fun mv => nav (hu.tail uv mv))
        have hKnoA_conn : ∀ x y, (K_out x ∧ ¬ A₁ x) → (K_out y ∧ ¬ A₁ y) → Join G (fun v => K_out v ∧ ¬ A₁ v) x y :=
          fun x y hx hy => comp_compl_of_shell_one hKout_conn hA_exK hx.1 hx.2 hy.1 hy.2
        obtain ⟨u, z, hu, nz, uz, zh1, _⟩ := cutless_of_two D.conn A₁ D.h₁ (D.O_ne_r_w D.O_h₁).1 ⟨a₁, .refl ha1M⟩ nrA (fun _ _ => id)
        have hzw : z = D.w₁ ∨ z = D.w₂ := by
          by_cases oz : D.O z
          · have kz : D.K z := hu.last.2.1.1.tail uz oz
            by_cases rz : R z
            · exact absurd (Gcut.exitK z u rz (G.symm uz) hu.last.2.1.1 hu.last.2.1.2) hu.last.2.2.2
            by_cases az : A₁ z; · exact absurd az nz
            exact absurd (hA_exK u z hu uz ⟨kz, rz⟩ az) zh1
          · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
            rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
            · exact absurd uz (hK_nr u hu.last.2.1.1 hu.last.2.1.2)
            · exact .inl rfl
            · exact .inr rfl
            · exact absurd uz (hK_nw3 u hu.last.2.1.1 hu.last.2.1.2)
            · exact absurd uz (hK_nw4 u hu.last.2.1.1 hu.last.2.1.2)
        rcases hzw with rfl | rfl
        · left
          have s1 : Can G (onSet A₁ ⊞ single a₁ 2) (single D.w₁ 1) :=
            D.send_one_from_comp (Join.in_comp hu (.refl ha1M)) uz (fun j => (D.O_ne_r_w j.last.2.1.1.last).2.1 rfl)
          have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₁.door.1 s1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
          by_cases jch2 : Join G (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) c D.h₂
          · have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) ⊞ D.P₂)) (single r 1) :=
              ((hR_to_c.left (onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) ⊞ D.P₂)).trans
                ((LeafFiveProof.full_win_with_extra D.f₂ jch2).more fun v => by
                  by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
            refine D.deliver_of_can w1 w2 fun v => ?_
            have hc := D.cover v; have hkr := hcov_KR v; have hp := hP₁ v
            have hon : onSet A₁ v + single D.h₁ 1 v + onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) v ≤ onSet K_out v := by
              by_cases e : v = D.h₁
              · subst v; have na : ¬ A₁ D.h₁ := fun j => hh1M j.last; simp [onSet, single, na, K_out, D.K_h₁, Gcut.nh1]
              · by_cases av : A₁ v; · simp [onSet, single, e, av, av.last.2.1]
                by_cases kv : K_out v <;> simp [onSet, single, e, av, kv]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
          · -- `h₁` separates `c` from `h₂` in `K_out \ A₁`! `C_c := Join (K_out \ (A₁ ∪ {h₁})) c`, `K₂ := Join (K_out \ (A₁ ∪ {h₁})) h₂`!
            let C_c : V → Prop := Join G (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) c
            let K₂ : V → Prop := Join G (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) D.h₂
            have disjC2 : ∀ v, C_c v → ¬ K₂ v := fun v a b => jch2 (a.trans b.symm)
            have hc_p : K_out c ∧ ¬ A₁ c ∧ c ≠ D.h₁ := ⟨⟨Gcut.cK, Gcut.nc⟩, fun j => j.last.2.2.2 rfl, dch1⟩
            have hh2_p : K_out D.h₂ ∧ ¬ A₁ D.h₂ ∧ D.h₂ ≠ D.h₁ := ⟨⟨j12, Gcut.nh2⟩, fun j => j.last.2.2.1 rfl, D.dh₁₂.symm⟩
            obtain ⟨z_c, jz_c, zch1⟩ := reach_unique_shell hKnoA_conn (M := C_c) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
              (.refl hc_p) ⟨⟨D.K_h₁, Gcut.nh1⟩, fun j => hh1M j.last⟩ (fun j => j.last.2.2 rfl)
              fun x y hx xy ky ncy => Classical.byContradiction fun yh1 => ncy (hx.tail xy ⟨ky.1, ky.2, yh1⟩)
            have sP2K2 : ∀ v, 1 ≤ D.P₂ v → K₂ v := fun v hv => by
              have vh2 : G.adj v D.h₂ := by
                by_cases e1 : v = a₂; · exact e1 ▸ ha₂
                by_cases e2 : v = b₂; · exact e2 ▸ hb₂
                rw [hP₂ v] at hv; simp [single, e1, e2] at hv
              have hp2 := hP2_sub v hv
              have nh1 : v ≠ D.h₁ := fun e => by have hc := D.cover D.h₁; rw [e] at hv; simp [onSet, D.f₁.hub] at hc; omega
              exact (Join.refl (P := fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) hh2_p).tail (G.symm vh2) ⟨hp2.1, fun j => hP2_out v hv j.last, nh1⟩
            let D3 : V → Prop := fun v => v = D.h₁ ∨ v = D.w₁ ∨ v = D.w₂
            have few3 : sites G D3 ≤ 3 := by
              have h1 := sites_or (G := G) (fun v => v = D.h₁) (fun v => v = D.w₁ ∨ v = D.w₂)
              have h2 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂)
              have := sites_eq_one_6a (G := G) D.h₁; have := sites_eq_one_6a (G := G) D.w₁; have := sites_eq_one_6a (G := G) D.w₂
              dsimp only [D3]; omega
            obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up (fun j => (D.O_ne_r_w j.last.1.1.last).1 rfl)
              (fun h => h.elim (D.O_ne_r_w D.O_h₁).1.symm (fun h => h.elim D.w_ne_r.1.symm D.w_ne_r.2.1.symm))
              (fun v kv hd => hd.elim (fun e => kv.last.2.2 e) (fun h => h.elim (fun e => (D.O_ne_r_w kv.last.1.1.last).2.1 e)
                (fun e => (D.O_ne_r_w kv.last.1.1.last).2.2.1 e)))
              (fun x y hx xy => by
                by_cases oy : D.O y
                · have ky : D.K y := hx.last.1.1.tail xy oy
                  by_cases ry : R y
                  · exact absurd (Gcut.exitK y x ry (G.symm xy) hx.last.1.1 hx.last.1.2)
                      (fun e => disjC2 x (e ▸ Join.refl (P := fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) hc_p) hx)
                  by_cases yh1 : y = D.h₁; · exact .inr (.inl yh1)
                  have nay : ¬ A₁ y := fun ay => hx.last.2.2 (hA_exK y x ay (G.symm xy) hx.last.1 hx.last.2.1)
                  exact .inl (hx.tail xy ⟨⟨ky, ry⟩, nay, yh1⟩)
                · have cz : C y = 0 := (D.not_O_iff_zero y).1 oy
                  rcases D.only_zero y cz with rfl | rfl | rfl | rfl | rfl
                  · exact absurd xy (hK_nr x hx.last.1.1 hx.last.1.2)
                  · exact .inr (.inr (.inl rfl))
                  · exact .inr (.inr (.inr rfl))
                  · exact absurd xy (hK_nw3 x hx.last.1.1 hx.last.1.2)
                  · exact absurd xy (hK_nw4 x hx.last.1.1 hx.last.1.2))
              (fun v hv => sP2K2 v (by omega)) (Nat.le_of_eq (D.full_half_four D.f₂).symm) few3
            have hK2d : Can G (onSet K₂ ⊞ D.P₂) (single d 2) := (Can.deliver.2 hdel).more fun v => by
              have := D.f₂.even v; simp only [addBoard]; omega
            have hon3 : ∀ v, onSet A₁ v + single D.h₁ 1 v + onSet C_c v + onSet K₂ v ≤ onSet K_out v := fun v => by
              by_cases e : v = D.h₁
              · subst v; have na : ¬ A₁ D.h₁ := fun j => hh1M j.last
                have nc : ¬ C_c D.h₁ := fun j => j.last.2.2 rfl; have n2 : ¬ K₂ D.h₁ := fun j => j.last.2.2 rfl
                simp [onSet, single, na, nc, n2, K_out, D.K_h₁, Gcut.nh1]
              · by_cases av : A₁ v
                · have nc : ¬ C_c v := fun j => j.last.2.1 av; have n2 : ¬ K₂ v := fun j => j.last.2.1 av
                  simp [onSet, single, e, av, nc, n2, av.last.2.1]
                · by_cases cv : C_c v; · simp [onSet, single, e, av, cv, disjC2 v cv, cv.last.1]
                  by_cases k2 : K₂ v; · simp [onSet, single, e, av, cv, k2, k2.last.1]
                  simp [onSet, single, e, av, cv, k2]
            rcases hd with rfl | rfl | rfl
            · -- `K₂ ⊞ P₂ → h₁ (2)`! Use `K₂ ⊞ P₂ → h₁ (2) → C_c → c (1) + E c (1) + R → r (1)` (second delivery) + `w1` (first delivery)!
              have sc_c : Can G (single D.h₁ 2 ⊞ onSet (fun v => C_c v ∧ v ≠ c)) (single c 1) := by
                by_cases zcc : z_c = c
                · subst z_c; exact (Can.move (G.symm zch1)).more fun v => by simp only [addBoard]; omega
                · obtain ⟨p, jp, pc⟩ := jz_c.symm.hit_first zcc
                  have jp' : Join G (fun v => C_c v ∧ v ≠ c) z_c p := jp.mono fun _ h => ⟨h.1, h.2⟩
                  exact (((Can.move (G.symm zch1)).left (onSet (fun v => C_c v ∧ v ≠ c))).trans
                    ((D.send_one_from_extra jp' pc (fun h => h.2 rfl)).more fun v => by simp only [addBoard]; omega)).more fun v => by
                      simp only [addBoard]; omega
              have w2 : Can G (onSet K₂ ⊞ D.P₂ ⊞ onSet C_c ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
                ((((hK2d.left (onSet (fun v => C_c v ∧ v ≠ c))).trans sc_c).left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)
                  |>.trans (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
                    have hcc : onSet (fun v => C_c v ∧ v ≠ c) v + single c 1 v ≤ onSet C_c v := by
                      by_cases e : v = c
                      · subst v; simp [onSet, single, C_c, Join.refl (P := fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₁) hc_p]
                      · by_cases cv : C_c v <;> simp [onSet, single, e, cv]
                    simp only [addBoard]; omega
              exact D.deliver_of_can w1 w2 fun v => by
                have hc := D.cover v; have hkr := hcov_KR v; have h3 := hon3 v; have hp := hP₁ v
                unfold FFHH.O at hkr; simp only [addBoard]; omega
            · exact D.deliver_of_can w1 (hK2d.trans (Can.move D.f₁.door.1)) fun v => by
                have hc := D.cover v; have hkr := hcov_KR v; have h3 := hon3 v; have hp := hP₁ v
                unfold FFHH.O at hkr; simp only [addBoard]; omega
            · exact D.deliver_of_can w1 (hK2d.trans (Can.move D.f₂.door.1)) fun v => by
                have hc := D.cover v; have hkr := hcov_KR v; have h3 := hon3 v; have hp := hP₁ v
                unfold FFHH.O at hkr; simp only [addBoard]; omega
        · have s1 : Can G (onSet A₁ ⊞ single a₁ 2) (single D.w₂ 1) :=
            D.send_one_from_comp (Join.in_comp hu (.refl ha1M)) uz (fun j => (D.O_ne_r_w j.last.2.1.1.last).2.2.1 rfl)
          have w1 : Can G (onSet A₁ ⊞ single a₁ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 s1 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          by_cases jh1c : Join G (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂) D.h₁ c
          · left
            obtain ⟨p, jp, pc⟩ := jh1c.hit_first (Ne.symm dch1)
            have jp' : Join G (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂ ∧ v ≠ c) D.h₁ p :=
              jp.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
            have s_b1_c : Can G (single b₁ 2 ⊞ onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂ ∧ v ≠ c)) (single c 1) :=
              ((Can.move hb₁).left (onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂ ∧ v ≠ c))).trans
                ((D.send_one_from_extra jp' pc (fun h => h.2.2.2 rfl)).more fun v => by simp only [addBoard]; omega)
            have w2 : Can G (single b₁ 2 ⊞ onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂) ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
              (((s_b1_c.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
                (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
                  have hon : onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂ ∧ v ≠ c) v + single c 1 v ≤
                      onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂) v := by
                    by_cases e : v = c
                    · subst v; have na : ¬ A₁ c := fun j => j.last.2.2.2 rfl
                      simp [onSet, single, na, K_out, Gcut.cK, Gcut.nc, dch2]
                    · by_cases k : K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂ <;> simp [onSet, single, e, k]
                  simp only [addBoard]; omega
            refine D.deliver_of_can w1 w2 fun v => ?_
            have hc := D.cover v; have hkr := hcov_KR v; have hp1 := hP₁ v; have hp2 := hP₂ v
            have hon : onSet A₁ v + single D.h₂ 1 v + onSet (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂) v ≤ onSet K_out v := by
              by_cases e : v = D.h₂
              · subst v; have na : ¬ A₁ D.h₂ := fun j => j.last.2.2.1 rfl; simp [onSet, single, na, K_out, j12, Gcut.nh2]
              · by_cases av : A₁ v; · simp [onSet, single, e, av, av.last.2.1]
                by_cases kv : K_out v <;> simp [onSet, single, e, av, kv]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
          · -- `h₂` separates `h₁` from `c` in `K_out \ A₁` ⇒ `U_big := A₁ ∪ Join (K_out \ (A₁ ∪ {h₂})) h₁` exits `K_out` ONLY at `h₂`!
            let B1 : V → Prop := Join G (fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂) D.h₁
            let U_big : V → Prop := fun v => A₁ v ∨ B1 v
            have hh1_p : K_out D.h₁ ∧ ¬ A₁ D.h₁ ∧ D.h₁ ≠ D.h₂ := ⟨⟨D.K_h₁, Gcut.nh1⟩, fun j => hh1M j.last, D.dh₁₂⟩
            have hUb_sub : ∀ v, U_big v → K_out v ∧ v ≠ D.h₂ ∧ v ≠ c := fun v hv => by
              rcases hv with av | bv
              · exact av.last.2
              · exact ⟨bv.last.1, bv.last.2.2, fun e => jh1c (e ▸ bv)⟩
            have hUb_conn : ∀ a b, U_big a → U_big b → Join G U_big a b := by
              have to_h1 : ∀ v, U_big v → Join G U_big v D.h₁ := fun v hv => by
                rcases hv with av | bv
                · exact ((Join.in_comp av.symm av).mono fun _ j => .inl j).tail ha₁ (.inr (.refl hh1_p))
                · exact (Join.in_comp bv.symm bv).mono fun _ j => .inr j
              exact fun a b ha hb => (to_h1 a ha).trans (to_h1 b hb).symm
            have hUb_exK : ∀ x y, U_big x → G.adj x y → K_out y → ¬ U_big y → y = D.h₂ := fun x y hx xy ky nuy => by
              rcases hx with ax | bx
              · have yh1 : y = D.h₁ := hA_exK x y ax xy ky (fun ay => nuy (.inl ay))
                exact absurd (.inr (yh1 ▸ .refl hh1_p)) nuy
              · exact Classical.byContradiction fun yh2 => nuy (.inr (bx.tail xy ⟨ky, fun ay => nuy (.inl ay), yh2⟩))
            have hP1_Ub : ∀ v, 1 ≤ D.P₁ v → U_big v := fun v hv => by
              by_cases av : A₁ v; · exact .inl av
              have vh1 : G.adj v D.h₁ := by
                by_cases e1 : v = a₁; · exact e1 ▸ ha₁
                by_cases e2 : v = b₁; · exact e2 ▸ hb₁
                rw [hP₁ v] at hv; simp [single, e1, e2] at hv
              have hp := hP1_sub v hv
              exact .inr ((Join.refl (P := fun v => K_out v ∧ ¬ A₁ v ∧ v ≠ D.h₂) hh1_p).tail (G.symm vh1) ⟨hp.1, av, hp.2.1⟩)
            have w_b2_h2_R : ∀ (b' : V), G.adj b' D.h₂ →
                Can G (single b' 2 ⊞ onSet (fun v => K_out v ∧ ¬ U_big v) ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) := by
              intro b' hb'
              have hconn' : Join G (fun v => K_out v ∧ ¬ U_big v) D.h₂ c :=
                comp_compl_of_shell_one hKout_conn hUb_exK ⟨j12, Gcut.nh2⟩ (fun h => (hUb_sub _ h).2.1 rfl)
                  ⟨Gcut.cK, Gcut.nc⟩ (fun h => (hUb_sub _ h).2.2 rfl)
              obtain ⟨p, jp, ph2⟩ := hconn'.symm.hit_first dch2
              have sc : Can G (single b' 2 ⊞ onSet (fun v => K_out v ∧ ¬ U_big v ∧ v ≠ c)) (single c 1) := by
                by_cases pc : p = c
                · subst p
                  exact ((D.pair_to_hub_extra hb').trans (Can.move (G.symm ph2))).more fun v => by
                    by_cases e : v = D.h₂
                    · subst v; have nu : ¬ U_big D.h₂ := fun h => (hUb_sub _ h).2.1 rfl
                      simp [addBoard, onSet, single, K_out, j12, Gcut.nh2, nu, Ne.symm dch2]
                    simp [addBoard, single, e]
                · obtain ⟨p', jp', p'c⟩ := jp.symm.hit_first pc
                  have jp'' : Join G (fun v => K_out v ∧ ¬ U_big v ∧ v ≠ D.h₂ ∧ v ≠ c) p p' :=
                    jp'.mono fun _ h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
                  have st := (((D.pair_to_hub_extra hb').trans (Can.move (G.symm ph2))).left
                    (onSet (fun v => K_out v ∧ ¬ U_big v ∧ v ≠ D.h₂ ∧ v ≠ c))).trans
                    ((D.send_one_from_extra jp'' p'c (fun h => h.2.2.2 rfl)).more fun v => by simp only [addBoard]; omega)
                  refine st.more fun v => ?_
                  have hon : single D.h₂ 1 v + onSet (fun v => K_out v ∧ ¬ U_big v ∧ v ≠ D.h₂ ∧ v ≠ c) v ≤
                      onSet (fun v => K_out v ∧ ¬ U_big v ∧ v ≠ c) v := by
                    by_cases e : v = D.h₂
                    · subst v; have nu : ¬ U_big D.h₂ := fun h => (hUb_sub _ h).2.1 rfl
                      simp [onSet, single, K_out, j12, Gcut.nh2, nu, Ne.symm dch2]
                    · by_cases k : K_out v ∧ ¬ U_big v ∧ v ≠ c <;> simp [onSet, single, e, k]
                  simp only [addBoard]; omega
              refine (((sc.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
                (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => ?_
              have hon : onSet (fun v => K_out v ∧ ¬ U_big v ∧ v ≠ c) v + single c 1 v ≤ onSet (fun v => K_out v ∧ ¬ U_big v) v := by
                by_cases e : v = c
                · subst v; have nu : ¬ U_big c := fun h => (hUb_sub _ h).2.2 rfl
                  simp [onSet, single, K_out, Gcut.cK, Gcut.nc, nu]
                · by_cases k : K_out v ∧ ¬ U_big v <;> simp [onSet, single, e, k]
              simp only [addBoard]; omega
            by_cases ha2U : U_big a₂
            · left
              have w1' : Can G (onSet U_big ⊞ D.P₁ ⊞ single a₂ 2) (single r 1) :=
                (LeafFiveProof.full_win_with_extra D.f₁ (hUb_conn a₂ D.h₁ ha2U (.inr (.refl hh1_p)))).more fun v => by
                  by_cases e : v = a₂ <;> simp [addBoard, single, e] <;> omega
              refine D.deliver_of_can w1' (w_b2_h2_R b₂ hb₂) fun v => ?_
              have hc := D.cover v; have hkr := hcov_KR v; have hp := hP₂ v
              have hon : onSet U_big v + onSet (fun v => K_out v ∧ ¬ U_big v) v ≤ onSet K_out v := by
                by_cases uv : U_big v; · simp [onSet, uv, (hUb_sub v uv).1]
                by_cases kv : K_out v <;> simp [onSet, uv, kv]
              unfold FFHH.O at hkr; simp only [addBoard]; omega
            by_cases hb2U : U_big b₂
            · left
              have w1' : Can G (onSet U_big ⊞ D.P₁ ⊞ single b₂ 2) (single r 1) :=
                (LeafFiveProof.full_win_with_extra D.f₁ (hUb_conn b₂ D.h₁ hb2U (.inr (.refl hh1_p)))).more fun v => by
                  by_cases e : v = b₂ <;> simp [addBoard, single, e] <;> omega
              refine D.deliver_of_can w1' (w_b2_h2_R a₂ ha₂) fun v => ?_
              have hc := D.cover v; have hkr := hcov_KR v; have hp := hP₂ v
              have hon : onSet U_big v + onSet (fun v => K_out v ∧ ¬ U_big v) v ≤ onSet K_out v := by
                by_cases uv : U_big v; · simp [onSet, uv, (hUb_sub v uv).1]
                by_cases kv : K_out v <;> simp [onSet, uv, kv]
              unfold FFHH.O at hkr; simp only [addBoard]; omega
            exact shrink_clear U_big D.h₂ hUb_sub hUb_conn (.inr (.refl hh1_p)) hP1_Ub
              (fun v hv uv => by
                by_cases e1 : v = a₂; · exact ha2U (e1 ▸ uv)
                by_cases e2 : v = b₂; · exact hb2U (e2 ▸ uv)
                rw [hP₂ v] at hv; simp [single, e1, e2] at hv)
              ⟨j12, Gcut.nh2⟩ (fun h => (hUb_sub _ h).2.1 rfl) hUb_exK

/-! ## Section 2: Trio Dispatch (`y₁ = c`, `y₁ = y₂ ≠ c`, `y₁, y₂, c` distinct) & `case_c_generic_subcaseB` -/

/-- Case 1 of Subcase B: `U₁` exits ONLY at `{c, w₁}` (`y₁ = c`) ⇒ `Delivers G C r 2`! -/
private theorem trio_B_eq_c (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R U₁ : V → Prop} {c : V} (Gcut : D.GoodCut6A R c)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂)
    (hp1c : D.P₁ c = 0) (hp2c : D.P₂ c = 0)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2))
    (hR_c2_win : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) (single r 1))
    (hno3_1 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) D.w₃ 2)
    (hno4_1 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) D.w₄ 2)
    (hK_nr : ∀ u, D.K u → ¬ R u → ¬ G.adj u r)
    (hK_nw3 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃)
    (hK_nw4 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄)
    (sub1 : ∀ v, U₁ v → D.K v ∧ ¬ R v ∧ v ≠ D.h₂ ∧ v ≠ c)
    (conn1 : ∀ a b, U₁ a → U₁ b → Join G U₁ a b)
    (hh1 : U₁ D.h₁) (sP1 : ∀ v, 1 ≤ D.P₁ v → U₁ v)
    (ex1 : ∀ u v, U₁ u → G.adj u v → U₁ v ∨ v = c ∨ v = D.w₁) :
    Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let Rest : V → Prop := fun v => K_out v ∧ ¬ U₁ v ∧ v ≠ c
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hU1_exK : ∀ u v, U₁ u → G.adj u v → K_out v → ¬ U₁ v → v = c := fun u v hu uv kv nuv => by
    rcases ex1 u v hu uv with uv' | vc | vw1
    · exact absurd uv' nuv
    · exact vc
    · exact absurd vw1 (D.O_ne_r_w kv.1.last).2.1
  have hKno1_conn : ∀ a b, (K_out a ∧ ¬ U₁ a) → (K_out b ∧ ¬ U₁ b) → Join G (fun v => K_out v ∧ ¬ U₁ v) a b :=
    fun a b ha hb => comp_compl_of_shell_one hKout_conn hU1_exK ha.1 ha.2 hb.1 hb.2
  have hh2_R : Rest D.h₂ := ⟨⟨j12, Gcut.nh2⟩, fun h => (sub1 _ h).2.2.1 rfl, Ne.symm dch2⟩
  have hP2_R : ∀ v, 1 ≤ D.P₂ v → Rest v := fun v hv => by
    have vh2 : G.adj v D.h₂ := by
      by_cases e1 : v = a₂; · exact e1 ▸ ha₂
      by_cases e2 : v = b₂; · exact e2 ▸ hb₂
      rw [hP₂ v] at hv; simp [single, e1, e2] at hv
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R v := fun rv => dch2 (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2).symm
    have vc : v ≠ c := fun e => by rw [e] at hv; omega
    have nu1 : ¬ U₁ v := fun uv => by
      rcases ex1 v D.h₂ uv vh2 with h2u | h2c | h2w
      · exact (sub1 _ h2u).2.2.1 rfl
      · exact dch2 h2c.symm
      · exact (D.O_ne_r_w D.O_h₂).2.1 h2w
    exact ⟨⟨kv, nrv⟩, nu1, vc⟩
  have hon_U1_R : ∀ v, onSet U₁ v + single c 1 v + onSet Rest v ≤ onSet K_out v := fun v => by
    by_cases ec : v = c
    · subst v; have n1 : ¬ U₁ c := fun h => (sub1 _ h).2.2.2 rfl
      simp [onSet, single, Rest, n1, K_out, Gcut.cK, Gcut.nc]
    · by_cases u1 : U₁ v; · simp [onSet, single, Rest, ec, u1, (sub1 v u1).1, (sub1 v u1).2.1, K_out]
      by_cases rv : Rest v; · simp [onSet, single, ec, u1, rv, rv.1]
      simp [onSet, single, ec, u1, rv]
  -- If `U₁ ⊞ P₁` delivers `w₁ (2)` alone, instant 2-win with `R → c (2) → K_out \ U₁ ⊞ P₂`!
  have hno_U1_w1 : ¬ Delivers G (onSet U₁ ⊞ D.P₁) D.w₁ 2 → Delivers G C r 2 := by
    intro hno1
    have hU1_to_c : Can G (onSet U₁ ⊞ D.P₁) (single c 2) := by
      rcases D.cut_M1_to_q_or_w1 D.f₁ (fun v hv => (sub1 v hv).1.last) sP1 (fun h => (sub1 _ h).2.2.2 rfl)
          (D.O_ne_r_w Gcut.cK.last).1 (D.O_ne_r_w Gcut.cK.last).2.1 D.w_ne_r.1 ex1 with hw | hc
      · exact absurd (Can.deliver.1 hw) hno1
      · exact hc
    have hS1_to_c : Can G (onSet (fun v => U₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2) (single c 1) := by
      rcases D.cut_M1_half_to_q D.f₁ (fun v => by have := hP₁ v; omega) ha₁ hb₁ hh1
          (sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega)) (fun h => (sub1 _ h).2.2.2 rfl)
          (D.O_ne_r_w Gcut.cK.last).2.1 (fun v hv => (sub1 v hv).1.last) ex1 with hw | hc
      · exact absurd (Can.deliver.1 hw) hno1
      · exact hc
    have w_S1_R : Can G (onSet (fun v => U₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2 ⊞ single c 1 ⊞
        (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
      (((hS1_to_c.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
        (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
          simp only [addBoard]; omega
    -- Clear `U₁ ⊞ single a₁ 2 ⊞ single c 2 → w₁ (2)` via `weak_pair_add_two`!
    by_cases hdel_B : Delivers G (onSet U₁ ⊞ single a₁ 2 ⊞ single c 2) D.w₁ 2
    · obtain ⟨S₁, S₂, subS1, subS2, disjS, hcan1, hcan2⟩ :=
        weak_pair_add_two D.conn D.f₁ (fun v => by have := hP₁ v; omega) ha₁ hb₁ hh1
          (sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega)) (sP1 b₁ (by rw [hP₁ b₁]; simp [single]))
          (fun h => (sub1 _ h).2.2.2 rfl) (D.O_ne_r_w Gcut.cK.last).2.1
          (fun v hv => ⟨(D.O_ne_r_w (sub1 v hv).1.last).1, (D.O_ne_r_w (sub1 v hv).1.last).2.1⟩) ex1 hno1 hdel_B
      -- `Rest` exits `G` ONLY at `{c, w₁, w₂}`! Apply `L1` (`upN_region_two_pairs`) on `Rest`!
      let D3 : V → Prop := fun v => v = c ∨ v = D.w₁ ∨ v = D.w₂
      have few3 : sites G D3 ≤ 3 := by
        have h1 := sites_or (G := G) (fun v => v = c) (fun v => v = D.w₁ ∨ v = D.w₂)
        have h2 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂)
        have := sites_eq_one_6a (G := G) c; have := sites_eq_one_6a (G := G) D.w₁; have := sites_eq_one_6a (G := G) D.w₂
        dsimp only [D3]; omega
      obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up (fun h => (D.O_ne_r_w h.1.1.last).1 rfl)
        (fun h => h.elim (D.O_ne_r_w Gcut.cK.last).1.symm (fun h => h.elim D.w_ne_r.1.symm D.w_ne_r.2.1.symm))
        (fun v rv hd => hd.elim (fun e => rv.2.2 e) (fun h => h.elim (fun e => (D.O_ne_r_w rv.1.1.last).2.1 e)
          (fun e => (D.O_ne_r_w rv.1.1.last).2.2.1 e)))
        (fun u v hu uv => by
          by_cases ov : D.O v
          · have kv : D.K v := hu.1.1.tail uv ov
            by_cases rv : R v; · exact absurd (Gcut.exitK v u rv (G.symm uv) hu.1.1 hu.1.2) hu.2.2
            by_cases vc : v = c; · exact .inr (.inl vc)
            have nu1 : ¬ U₁ v := fun uv' => hu.2.2 (hU1_exK v u uv' (G.symm uv) hu.1 hu.2.1)
            exact .inl ⟨⟨kv, rv⟩, nu1, vc⟩
          · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
            rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
            · exact absurd uv (hK_nr u hu.1.1 hu.1.2)
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr rfl))
            · exact absurd uv (hK_nw3 u hu.1.1 hu.1.2)
            · exact absurd uv (hK_nw4 u hu.1.1 hu.1.2))
        (fun v hv => hP2_R v (by omega)) (Nat.le_of_eq (D.full_half_four D.f₂).symm) few3
      have hRd : Can G (onSet Rest ⊞ D.P₂) (single d 2) := (Can.deliver.2 hdel).more fun v => by
        have := D.f₂.even v; simp only [addBoard]; omega
      have w1 : Can G (onSet S₁ ⊞ single a₁ 2 ⊞ single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        (((hcan1.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
          (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
            simp only [addBoard]; omega
      have hon_S : ∀ v, onSet S₁ v + onSet S₂ v + single D.h₁ 1 v ≤ onSet U₁ v := fun v => by
        by_cases e : v = D.h₁
        · subst v; have n1 : ¬ S₁ D.h₁ := fun h => (subS1 _ h).2 rfl
          have n2 : ¬ S₂ D.h₁ := fun h => (subS2 _ h).2 rfl; simp [onSet, single, n1, n2, hh1]
        · by_cases s1 : S₁ v; · simp [onSet, single, e, s1, disjS v s1, (subS1 v s1).1]
          by_cases s2 : S₂ v; · simp [onSet, single, e, s1, s2, (subS2 v s2).1]
          simp [onSet, single, e, s1, s2]
      rcases hd with rfl | rfl | rfl
      · have w2 : Can G (onSet Rest ⊞ D.P₂ ⊞ onSet S₂ ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1
            (((hRd.left (onSet S₂)).trans (hcan2.more fun v => by simp only [addBoard]; omega)).more fun v => by
              simp only [addBoard]; omega)
            (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
        exact D.deliver_of_can w1 w2 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; have hur := hon_U1_R v; have hs := hon_S v; have hp := hP₁ v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      · exact D.deliver_of_can w1 (hRd.trans (Can.move D.f₁.door.1)) fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; have hur := hon_U1_R v; have hs := hon_S v; have hp := hP₁ v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      · exact D.deliver_of_can w1 (hRd.trans (Can.move D.f₂.door.1)) fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; have hur := hon_U1_R v; have hs := hon_S v; have hp := hP₁ v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
    -- Clear `Rest ~ w₁`!
    by_cases hRest_w1 : ∃ u, Rest u ∧ G.adj u D.w₁
    · obtain ⟨u, huR, huw1⟩ := hRest_w1
      let V₂ : V → Prop := Join G Rest D.h₂
      have hV2_hit_c : ∃ z, V₂ z ∧ G.adj z c := by
        obtain ⟨z, jz, zc⟩ := reach_unique_shell hKno1_conn (M := V₂) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
          (.refl hh2_R) ⟨⟨Gcut.cK, Gcut.nc⟩, fun h => (sub1 _ h).2.2.2 rfl⟩ (fun j => j.last.2.2 rfl)
          fun x y hx xy ky nvy => Classical.byContradiction fun yc => nvy (hx.tail xy ⟨ky.1, ky.2, yc⟩)
        exact ⟨z, jz.last, zc⟩
      have sP2V2 : ∀ v, 1 ≤ D.P₂ v → V₂ v := fun v hv => by
        have vh2 : G.adj v D.h₂ := by
          by_cases e1 : v = a₂; · exact e1 ▸ ha₂
          by_cases e2 : v = b₂; · exact e2 ▸ hb₂
          rw [hP₂ v] at hv; simp [single, e1, e2] at hv
        exact (Join.refl hh2_R).tail (G.symm vh2) (hP2_R v hv)
      by_cases huV2 : V₂ u
      · rcases D.menger2_cut_or_flow (fun a b ha hb => Join.in_comp (ha.symm.trans hb) ha) hV2_hit_c D.f₂.four D.f₂.even sP2V2
            (D.O_ne_r_w Gcut.cK.last).2.1 (fun j => j.last.2.2 rfl) (fun j => (D.O_ne_r_w j.last.1.1.last).2.1 rfl) with
          hflow | ⟨M₂, q, subM, sPM, noW1, hq_c, hexM, _⟩
        · have w1_step : Can G (single c 1 ⊞ (single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2))) (single r 1) :=
            hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega
          have w2_step : Can G (single D.w₁ 1 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
          refine Can.deliver.1 ((hflow.left ((single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) ⊞
              (single b₁ 2 ⊞ single D.h₁ 1))).trans
            (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
              simp only [addBoard]; omega) |>.more fun v => ?_)
          have hc := D.cover v; have hkr := hcov_KR v; have hur := hon_U1_R v; have hp := hP₁ v
          have h1 : single D.h₁ 1 v ≤ onSet U₁ v := by
            by_cases e : v = D.h₁
            · subst v; simp [onSet, single, hh1]
            · simp [single, e]
          have h2 : onSet V₂ v ≤ onSet Rest v := by
            by_cases vv : V₂ v
            · simp [onSet, vv, vv.last]
            · simp [onSet, vv]
          dsimp only [V₂] at h2
          unfold FFHH.O at hkr; simp only [addBoard]; omega
        · -- `q ≠ c` since `u ∈ V₂ \ M₂` and `V₂` is connected!
          have hqc : q ≠ c := fun qc => by
            subst qc
            have hM2_eq : ∀ x, V₂ x → M₂ x := fun x jx => by
              have aux : ∀ y, Join G V₂ D.h₂ y → M₂ y := by
                intro y jy
                induction jy with
                | refl _ =>
                  have ha2M : M₂ a₂ := sPM a₂ (by rw [hP₂ a₂]; simp [single]; omega)
                  exact Classical.byContradiction fun nh2 => dch2 (hexM a₂ D.h₂ ha2M ha₂ (.inl (.refl hh2_R)) nh2).symm
                | @tail x y jx xy hy ih =>
                  exact Classical.byContradiction fun nmy => hy.last.2.2 (hexM x y ih xy (.inl hy) nmy)
              exact aux x (Join.in_comp jx (.refl hh2_R))
            exact noW1 u (hM2_eq u huV2) huw1
          have hqV2 : V₂ q ∧ ¬ M₂ q := hq_c.elim (fun e => absurd e hqc) id
          have ha2M : M₂ a₂ := sPM a₂ (by rw [hP₂ a₂]; simp [single]; omega)
          have hb2M : M₂ b₂ := sPM b₂ (by rw [hP₂ b₂]; simp [single])
          have hM2_exK : ∀ x y, M₂ x → G.adj x y → K_out y → ¬ M₂ y → y = q := fun x y hx xy ky nmy => by
            have vx := subM x hx
            by_cases yc : y = c
            · exact hexM x y hx xy (.inr yc) nmy
            · have nu1y : ¬ U₁ y := fun uy => vx.last.2.2 (hU1_exK y x uy (G.symm xy) vx.last.1 vx.last.2.1)
              exact hexM x y hx xy (.inl (vx.tail xy ⟨ky, nu1y, yc⟩)) nmy
          have hon_U1_sp : ∀ v, onSet (fun v => U₁ v ∧ v ≠ D.h₁) v + single D.h₁ 1 v ≤ onSet U₁ v := fun v => by
            by_cases e : v = D.h₁; · subst v; simp [onSet, single, hh1]
            by_cases u1 : U₁ v <;> simp [onSet, single, e, u1]
          by_cases hh2M : M₂ D.h₂
          · let M₂' : V → Prop := Join G M₂ D.h₂
            have hM2'_ex : ∀ x y, M₂' x → G.adj x y → M₂' y ∨ y = q ∨ y = D.w₂ := fun x y hx xy => by
              by_cases oy : D.O y
              · have ky : D.K y := (subM x hx.last).last.1.1.tail xy oy
                by_cases ry : R y
                · exact absurd (Gcut.exitK y x ry (G.symm xy) (subM x hx.last).last.1.1 (subM x hx.last).last.1.2)
                    (subM x hx.last).last.2.2
                by_cases my : M₂ y; · exact .inl (hx.tail xy my)
                exact .inr (.inl (hM2_exK x y hx.last xy ⟨ky, ry⟩ my))
              · have cz : C y = 0 := (D.not_O_iff_zero y).1 oy
                have hxK := (subM x hx.last).last.1
                rcases D.only_zero y cz with rfl | rfl | rfl | rfl | rfl
                · exact absurd xy (hK_nr x hxK.1 hxK.2)
                · exact absurd xy (noW1 x hx.last)
                · exact .inr (.inr rfl)
                · exact absurd xy (hK_nw3 x hxK.1 hxK.2)
                · exact absurd xy (hK_nw4 x hxK.1 hxK.2)
            have ha2M' : M₂' a₂ := (Join.refl hh2M).tail (G.symm ha₂) ha2M
            have hb2M' : M₂' b₂ := (Join.refl hh2M).tail (G.symm hb₂) hb2M
            rcases D.cut_M1_half_to_q D.f₂ (fun v => by have := hP₂ v; omega) ha₂ hb₂ (.refl hh2M) ha2M'
                (fun j => hqV2.2 j.last) (D.O_ne_r_w hqV2.1.last.1.1.last).2.2.1
                (fun v j => (subM v j.last).last.1.1.last) hM2'_ex with hw2 | hS2_q
            · exact D.deliver_of_can w_S1_R (hw2.trans (Can.move D.f₂.door.1)) fun v => by
                have hc := D.cover v; have hkr := hcov_KR v; have hur := hon_U1_R v; have hsp := hon_U1_sp v; have hp1 := hP₁ v
                have h2 : onSet M₂' v ≤ onSet Rest v := by
                  by_cases mv : M₂' v
                  · simp [onSet, mv, (subM v mv.last).last]
                  · simp [onSet, mv]
                unfold FFHH.O at hkr; simp only [addBoard]; omega
            · -- Clear `(K_out \ M₂') ~ w₂`!
              have hM2'_exK : ∀ x y, M₂' x → G.adj x y → K_out y → ¬ M₂' y → y = q := fun x y hx xy ky nmy =>
                hM2_exK x y hx.last xy ky fun my => nmy (hx.tail xy my)
              have hKno2_conn : ∀ x y, (K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x) → (K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y) →
                  Join G (fun v => K_out v ∧ ¬ U₁ v ∧ ¬ M₂' v) x y := fun x y hx hy =>
                (comp_compl_of_shell_one hKno1_conn (fun a b ha ab kb nb => hM2'_exK a b ha ab kb.1 nb)
                  ⟨hx.1, hx.2.1⟩ hx.2.2 ⟨hy.1, hy.2.1⟩ hy.2.2).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
              have hc_in : K_out c ∧ ¬ U₁ c ∧ ¬ M₂' c :=
                ⟨⟨Gcut.cK, Gcut.nc⟩, fun h => (sub1 _ h).2.2.2 rfl, fun j => (subM _ j.last).last.2.2 rfl⟩
              have hq_in : K_out q ∧ ¬ U₁ q ∧ ¬ M₂' q := ⟨hqV2.1.last.1, hqV2.1.last.2.1, fun j => hqV2.2 j.last⟩
              have hon_M2_sp : ∀ v, onSet U₁ v + onSet (fun v => M₂' v ∧ v ≠ D.h₂) v + single D.h₂ 1 v +
                  onSet (fun v => K_out v ∧ ¬ U₁ v ∧ ¬ M₂' v) v ≤ onSet K_out v := fun v => by
                by_cases e : v = D.h₂
                · subst v; have n1 : ¬ U₁ D.h₂ := fun h => (sub1 _ h).2.2.1 rfl
                  have n2 : ¬ (K_out D.h₂ ∧ ¬ U₁ D.h₂ ∧ ¬ M₂' D.h₂) := fun h => h.2.2 (.refl hh2M)
                  have hm2 : M₂' D.h₂ := .refl hh2M
                  simp [onSet, single, n1, n2, hm2, K_out, j12, Gcut.nh2]
                · by_cases u1 : U₁ v
                  · have nm : ¬ M₂' v := fun j => (subM v j.last).last.2.1 u1
                    simp [onSet, single, e, u1, nm, K_out, (sub1 v u1).1, (sub1 v u1).2.1]
                  · by_cases mv : M₂' v; · simp [onSet, single, e, u1, mv, (subM v mv.last).last.1]
                    by_cases kv : K_out v <;> simp [onSet, single, e, u1, mv, kv]
              by_cases hnoM2_w2 : ∃ v, K_out v ∧ ¬ M₂' v ∧ G.adj v D.w₂
              · obtain ⟨v, hvK, hnvM, hvw2⟩ := hnoM2_w2
                have hnvU1 : ¬ U₁ v := fun uv => by
                  rcases ex1 v D.w₂ uv hvw2 with w2u | w2c | w2w1
                  · exact (D.O_ne_r_w (sub1 _ w2u).1.last).2.2.1 rfl
                  · exact (D.O_ne_r_w Gcut.cK.last).2.2.1 w2c.symm
                  · exact D.dw₁₂ w2w1.symm
                have hv_in : K_out v ∧ ¬ U₁ v ∧ ¬ M₂' v := ⟨hvK, hnvU1, hnvM⟩
                by_cases vc : v = c
                · subst v
                  have w1 : Can G (onSet U₁ ⊞ D.P₁ ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
                    LeafFiveProof.can_join_door D.f₂.door.1 (hU1_to_c.trans (Can.move hvw2)) (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
                  obtain ⟨p, jp, pc⟩ := (hKno2_conn q c hq_in hc_in).hit_first hqc
                  have jp' : Join G (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c) q p :=
                    jp.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
                  have sq_c : Can G (onSet (fun x => M₂' x ∧ x ≠ D.h₂) ⊞ single a₂ 2 ⊞
                      onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c)) (single c 1) :=
                    (hS2_q.left (onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c))).trans
                      ((D.send_one_from_extra jp' pc (fun h => h.2.2.2 rfl)).more fun x => by simp only [addBoard]; omega)
                  have w2 : Can G (onSet (fun x => M₂' x ∧ x ≠ D.h₂) ⊞ single a₂ 2 ⊞
                      onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x) ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
                    (((sq_c.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
                      (hR_c2_win.more fun x => by by_cases e : x = c <;> simp [addBoard, single, e] <;> omega)).more fun x => by
                        have hc1 : onSet (fun y => K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y ∧ y ≠ c) x + single c 1 x ≤
                            onSet (fun y => K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y) x := by
                          by_cases e : x = c; · subst x; simp [onSet, single, hc_in]
                          by_cases h : K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x <;> simp [onSet, single, e, h]
                        simp only [addBoard]; omega
                  exact D.deliver_of_can w1 w2 fun x => by
                    have hc := D.cover x; have hkr := hcov_KR x; have hm := hon_M2_sp x; have hp2 := hP₂ x
                    unfold FFHH.O at hkr; simp only [addBoard]; omega
                · by_cases jqv : Join G (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c) q v
                  · have s_w2 : Can G (onSet (fun x => M₂' x ∧ x ≠ D.h₂) ⊞ single a₂ 2 ⊞
                        onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c)) (single D.w₂ 1) :=
                      (hS2_q.left (onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c))).trans
                        ((D.send_one_from_extra jqv hvw2 (fun h => (D.O_ne_r_w h.1.1.last).2.2.1 rfl)).more fun x => by
                          simp only [addBoard]; omega)
                    have w1 : Can G (onSet (fun x => M₂' x ∧ x ≠ D.h₂) ⊞ single a₂ 2 ⊞
                        onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c) ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
                      LeafFiveProof.can_join_door D.f₂.door.1 s_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
                    have w2 : Can G (onSet U₁ ⊞ D.P₁ ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
                      ((hU1_to_c.left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
                        (hR_c2_win.more fun x => by simp only [addBoard]; omega)).more fun x => by simp only [addBoard]; omega
                    exact D.deliver_of_can w1 w2 fun x => by
                      have hc := D.cover x; have hkr := hcov_KR x; have hm := hon_M2_sp x; have hp2 := hP₂ x
                      have hsub : onSet (fun y => K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y ∧ y ≠ c) x ≤
                          onSet (fun y => K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y) x := by
                        by_cases h : K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c
                        · simp [onSet, h, h.1, h.2.1, h.2.2.1]
                        · simp [onSet, h]
                      unfold FFHH.O at hkr; simp only [addBoard]; omega
                  · let Zv : V → Prop := Join G (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ x ≠ c) v
                    have hZv_ex : ∀ x y, Zv x → G.adj x y → (K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y) → ¬ Zv y → y = c :=
                      fun x y hx xy ky nzy => Classical.byContradiction fun yc => nzy (hx.tail xy ⟨ky.1, ky.2.1, ky.2.2, yc⟩)
                    obtain ⟨z, jz, zc⟩ := reach_unique_shell hKno2_conn (M := Zv) (fun _ j => ⟨j.last.1, j.last.2.1, j.last.2.2.1⟩)
                      (.refl ⟨hv_in.1, hv_in.2.1, hv_in.2.2, vc⟩) hc_in (fun j => j.last.2.2.2 rfl) hZv_ex
                    have sZ_w2 : Can G (single c 2 ⊞ onSet Zv) (single D.w₂ 1) :=
                      (((Can.move (G.symm zc)).left (onSet Zv)).trans
                        ((D.send_one_from_extra jz.symm hvw2 (fun j => (D.O_ne_r_w j.last.1.1.last).2.2.1 rfl)).more fun x => by
                          simp only [addBoard]; omega)).more fun x => by simp only [addBoard]; omega
                    have w1 : Can G (onSet U₁ ⊞ D.P₁ ⊞ onSet Zv ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
                      LeafFiveProof.can_join_door D.f₂.door.1
                        (((hU1_to_c.left (onSet Zv)).trans sZ_w2).more fun x => by simp only [addBoard]; omega)
                        (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
                    have hnoZ_conn : Join G (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ ¬ Zv x) q c :=
                      (comp_compl_of_shell_one hKno2_conn hZv_ex hq_in (fun j => jqv j.symm) hc_in (fun j => j.last.2.2.2 rfl)).mono
                        fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
                    obtain ⟨p, jp, pc⟩ := hnoZ_conn.hit_first hqc
                    have jp' : Join G (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ ¬ Zv x ∧ x ≠ c) q p :=
                      jp.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩
                    have sq_c : Can G (onSet (fun x => M₂' x ∧ x ≠ D.h₂) ⊞ single a₂ 2 ⊞
                        onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ ¬ Zv x ∧ x ≠ c)) (single c 1) :=
                      (hS2_q.left (onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ ¬ Zv x ∧ x ≠ c))).trans
                        ((D.send_one_from_extra jp' pc (fun h => h.2.2.2.2 rfl)).more fun x => by simp only [addBoard]; omega)
                    have w2 : Can G (onSet (fun x => M₂' x ∧ x ≠ D.h₂) ⊞ single a₂ 2 ⊞
                        onSet (fun x => K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ ¬ Zv x) ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
                      (((sq_c.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
                        (hR_c2_win.more fun x => by by_cases e : x = c <;> simp [addBoard, single, e] <;> omega)).more fun x => by
                          have hc1 : onSet (fun y => K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y ∧ ¬ Zv y ∧ y ≠ c) x + single c 1 x ≤
                              onSet (fun y => K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y ∧ ¬ Zv y) x := by
                            by_cases e : x = c
                            · subst x; have nz : ¬ Zv c := fun j => j.last.2.2.2 rfl; simp [onSet, single, hc_in, nz]
                            · by_cases h : K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x ∧ ¬ Zv x <;> simp [onSet, single, e, h]
                          simp only [addBoard]; omega
                    exact D.deliver_of_can w1 w2 fun x => by
                      have hc := D.cover x; have hkr := hcov_KR x; have hm := hon_M2_sp x; have hp2 := hP₂ x
                      have hsplit : onSet Zv x + onSet (fun y => K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y ∧ ¬ Zv y) x ≤
                          onSet (fun y => K_out y ∧ ¬ U₁ y ∧ ¬ M₂' y) x := by
                        by_cases zv : Zv x; · simp [onSet, zv, zv.last.1, zv.last.2.1, zv.last.2.2.1]
                        by_cases h : K_out x ∧ ¬ U₁ x ∧ ¬ M₂' x <;> simp [onSet, zv, h]
                      unfold FFHH.O at hkr; simp only [addBoard]; omega
              · -- `(K_out \ M₂') ≁ w₂` ⇒ `case_h1_q_ne_h1_contradiction` on `D.subGraph` (`h₁ := c, q := q, R := R, M₂ := M₂'`)!
                exfalso
                have wr := D.w_ne_r
                let rS : {v // D.S v} := ⟨r, D.S_r⟩
                let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩
                let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
                let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩
                let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
                let cS : {v // D.S v} := ⟨c, .inl Gcut.cK⟩
                let qS : {v // D.S v} := ⟨q, .inl hqV2.1.last.1.1⟩
                let a2S : {v // D.S v} := ⟨a₂, .inl (subM a₂ ha2M).last.1.1⟩
                let P34S : Board {v // D.S v} := fun x => single D.x₃ 2 x.1 + single D.x₄ 2 x.1
                have dne : ∀ {x y : {v // D.S v}}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Subtype.val e)
                have hP34_mass : mass D.subGraph P34S = 4 := by
                  have h1 := D.subGraph_mass (f := fun v => single D.x₃ 2 v + single D.x₄ 2 v) fun v nsv => by
                    have nx3 : v ≠ D.x₃ := fun e => nsv (.inl (e ▸ Gcut.sub D.x₃ Gcut.x3))
                    have nx4 : v ≠ D.x₄ := fun e => nsv (.inl (e ▸ Gcut.sub D.x₄ Gcut.x4))
                    simp [single, nx3, nx4]
                  have h2 : total G.verts (fun v => single D.x₃ 2 v + single D.x₄ 2 v) = 4 := by
                    rw [total_add]; have m3 : total G.verts (single D.x₃ 2) = 2 := mass_single (G := G) D.x₃ 2
                    have m4 : total G.verts (single D.x₄ 2) = 2 := mass_single (G := G) D.x₄ 2; omega
                  exact h1.trans h2
                refine case_h1_q_ne_h1_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
                  (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (h₁ := cS) (q := qS) (a₂ := a2S)
                  (R := fun x => R x.1) (M₂ := fun x => M₂' x.1) (P₃₄ := P34S)
                  (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
                  (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne hqc.symm)
                  (fun x hx => have h := D.O_ne_r_w (Gcut.sub x.1 hx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
                  (fun x hx => have h := D.O_ne_r_w (subM x.1 hx.last).last.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
                  (have h := D.O_ne_r_w Gcut.cK.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nc, hc_in.2.2⟩)
                  (have h := D.O_ne_r_w hqV2.1.last.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hqV2.1.last.1.2, hq_in.2.2⟩)
                  (fun x rx mx => (subM x.1 mx.last).last.1.2 rx)
                  (fun x hx => by
                    by_cases e1 : x.1 = D.x₃; · exact e1 ▸ Gcut.x3
                    by_cases e2 : x.1 = D.x₄; · exact e2 ▸ Gcut.x4
                    simp [P34S, single, e1, e2] at hx)
                  hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
                  ha2M'
                  (fun x y hx xy => by
                    rcases Gcut.ex_all D x.1 y.1 hx xy with ry | yc | yw3 | yw4
                    · exact .inl ry
                    · exact .inr (.inl (Subtype.ext yc))
                    · exact .inr (.inr (.inl (Subtype.ext yw3)))
                    · exact .inr (.inr (.inr (Subtype.ext yw4))))
                  (fun x y hx xy => by
                    rcases hM2'_ex x.1 y.1 hx xy with my | yq | yw2
                    · exact .inl my
                    · exact .inr (.inl (Subtype.ext yq))
                    · exact .inr (.inr (Subtype.ext yw2)))
                  (fun y cy => by
                    have cyG : G.adj c y.1 := cy
                    exact ⟨fun e => hK_nr c Gcut.cK Gcut.nc (by rw [congrArg Subtype.val e] at cyG; exact cyG),
                      fun e => hnoM2_w2 ⟨c, ⟨Gcut.cK, Gcut.nc⟩, hc_in.2.2, by rw [congrArg Subtype.val e] at cyG; exact cyG⟩,
                      fun e => hK_nw3 c Gcut.cK Gcut.nc (by rw [congrArg Subtype.val e] at cyG; exact cyG),
                      fun e => hK_nw4 c Gcut.cK Gcut.nc (by rw [congrArg Subtype.val e] at cyG; exact cyG)⟩)
                  (fun y qy => by
                    have qyG : G.adj q y.1 := qy
                    exact ⟨fun e => hK_nr q hqV2.1.last.1.1 hqV2.1.last.1.2 (by rw [congrArg Subtype.val e] at qyG; exact qyG),
                      fun e => hnoM2_w2 ⟨q, hqV2.1.last.1, hq_in.2.2, by rw [congrArg Subtype.val e] at qyG; exact qyG⟩,
                      fun e => hK_nw3 q hqV2.1.last.1.1 hqV2.1.last.1.2 (by rw [congrArg Subtype.val e] at qyG; exact qyG),
                      fun e => hK_nw4 q hqV2.1.last.1.1 hqV2.1.last.1.2 (by rw [congrArg Subtype.val e] at qyG; exact qyG)⟩)
                  (fun x y nr1 nw1 nw2 nw3 nw4 nrx nmx _ _ xy => by
                    have kx : D.K x.1 := D.sub_eq_K nr1 nw1 nw2 nw3 nw4
                    have xyG : G.adj x.1 y.1 := xy
                    exact ⟨fun e => hK_nr x.1 kx nrx (by rw [congrArg Subtype.val e] at xyG; exact xyG),
                      fun e => hnoM2_w2 ⟨x.1, ⟨kx, nrx⟩, nmx, by rw [congrArg Subtype.val e] at xyG; exact xyG⟩,
                      fun e => hK_nw3 x.1 kx nrx (by rw [congrArg Subtype.val e] at xyG; exact xyG),
                      fun e => hK_nw4 x.1 kx nrx (by rw [congrArg Subtype.val e] at xyG; exact xyG)⟩)
                  (fun hdel => hno3_1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hdel))
                  (fun hdel => hno4_1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hdel))
                  (not_delivers_one_pair_one_extra (G := D.subGraph) (M := fun x => M₂' x.1) (a := a2S) (q := qS) (w := w2S)
                    ha2M' hq_in.2.2 (fun h => (D.O_ne_r_w (subM _ h.last).last.1.1.last).2.2.1 rfl)
                    (dne (D.O_ne_r_w hqV2.1.last.1.1.last).2.2.1))
          · -- `h₂ ∉ M₂`: `a₂ ~ h₂` forces `q = h₂`, so `A₂ := Join M₂ a₂` hits `w₂` ⇒ delivery
            have hqh2 : q = D.h₂ := (hM2_exK a₂ D.h₂ ha2M ha₂ ⟨j12, Gcut.nh2⟩ hh2M).symm
            let A₂ : V → Prop := Join G M₂ a₂
            have nrA : ¬ A₂ r := fun j => (D.O_ne_r_w (subM r j.last).last.1.1.last).1 rfl
            obtain ⟨x, z, hx, nz, xz, zh2, _⟩ := cutless_of_two D.conn A₂ D.h₂ (D.O_ne_r_w D.O_h₂).1 ⟨a₂, .refl ha2M⟩ nrA (fun _ _ => id)
            have hzw2 : z = D.w₂ := by
              by_cases oz : D.O z
              · have kz : D.K z := (subM x hx.last).last.1.1.tail xz oz
                by_cases rz : R z
                · exact absurd (Gcut.exitK z x rz (G.symm xz) (subM x hx.last).last.1.1 (subM x hx.last).last.1.2)
                    (subM x hx.last).last.2.2
                by_cases mz : M₂ z; · exact absurd (hx.tail xz mz) nz
                exact absurd (hqh2 ▸ hM2_exK x z hx.last xz ⟨kz, rz⟩ mz) zh2
              · have cz : C z = 0 := (D.not_O_iff_zero z).1 oz
                have hxK := (subM x hx.last).last.1
                rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
                · exact absurd xz (hK_nr x hxK.1 hxK.2)
                · exact absurd xz (noW1 x hx.last)
                · rfl
                · exact absurd xz (hK_nw3 x hxK.1 hxK.2)
                · exact absurd xz (hK_nw4 x hxK.1 hxK.2)
            have s2 : Can G (onSet A₂ ⊞ single a₂ 2) (single D.w₂ 1) :=
              D.send_one_from_comp (Join.in_comp hx (.refl ha2M)) (hzw2 ▸ xz) (fun j => (D.O_ne_r_w (subM _ j.last).last.1.1.last).2.2.1 rfl)
            have w2 : Can G (onSet A₂ ⊞ single a₂ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D.f₂.door.1 s2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
            exact D.deliver_of_can w_S1_R w2 fun x => by
              have hc := D.cover x; have hkr := hcov_KR x; have hur := hon_U1_R x; have hsp := hon_U1_sp x
              have hp1 := hP₁ x; have hp2 := hP₂ x
              have h2 : onSet A₂ x + single D.h₂ 1 x ≤ onSet Rest x := by
                by_cases e : x = D.h₂
                · subst x; have na : ¬ A₂ D.h₂ := fun j => hh2M j.last; simp [onSet, single, na, hh2_R]
                · by_cases ax : A₂ x; · simp [onSet, single, e, ax, (subM x ax.last).last]
                  simp [onSet, single, e, ax]
              unfold FFHH.O at hkr; simp only [addBoard]; omega
      · -- `u ∈ Rest \ V₂`: `Z_u := Join Rest u` exits `K_out` ONLY at `c`, disjoint from `V₂`!
        let Z_u : V → Prop := Join G Rest u
        have disjZV : ∀ v, Z_u v → ¬ V₂ v := fun v a b => huV2 (b.trans a.symm)
        obtain ⟨p, jp, pc⟩ := reach_unique_shell hKno1_conn (M := Z_u) (fun _ j => ⟨j.last.1, j.last.2.1⟩)
          (.refl huR) ⟨⟨Gcut.cK, Gcut.nc⟩, fun h => (sub1 _ h).2.2.2 rfl⟩ (fun j => j.last.2.2 rfl)
          fun x y hx xy ky nzy => Classical.byContradiction fun yc => nzy (hx.tail xy ⟨ky.1, ky.2, yc⟩)
        -- Apply `L1` to `V₂` (exits `{c, w₁, w₂}`)!
        let D3 : V → Prop := fun v => v = c ∨ v = D.w₁ ∨ v = D.w₂
        have few3 : sites G D3 ≤ 3 := by
          have h1 := sites_or (G := G) (fun v => v = c) (fun v => v = D.w₁ ∨ v = D.w₂)
          have h2 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂)
          have := sites_eq_one_6a (G := G) c; have := sites_eq_one_6a (G := G) D.w₁; have := sites_eq_one_6a (G := G) D.w₂
          dsimp only [D3]; omega
        obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up (fun j => (D.O_ne_r_w j.last.1.1.last).1 rfl)
          (fun h => h.elim (D.O_ne_r_w Gcut.cK.last).1.symm (fun h => h.elim D.w_ne_r.1.symm D.w_ne_r.2.1.symm))
          (fun v j hd => hd.elim (fun e => j.last.2.2 e) (fun h => h.elim (fun e => (D.O_ne_r_w j.last.1.1.last).2.1 e)
            (fun e => (D.O_ne_r_w j.last.1.1.last).2.2.1 e)))
          (fun x y hx xy => by
            by_cases oy : D.O y
            · have ky : D.K y := hx.last.1.1.tail xy oy
              by_cases ry : R y; · exact absurd (Gcut.exitK y x ry (G.symm xy) hx.last.1.1 hx.last.1.2) hx.last.2.2
              by_cases yc : y = c; · exact .inr (.inl yc)
              have nu1 : ¬ U₁ y := fun uy => hx.last.2.2 (hU1_exK y x uy (G.symm xy) hx.last.1 hx.last.2.1)
              exact .inl (hx.tail xy ⟨⟨ky, ry⟩, nu1, yc⟩)
            · have cz : C y = 0 := (D.not_O_iff_zero y).1 oy
              rcases D.only_zero y cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd xy (hK_nr x hx.last.1.1 hx.last.1.2)
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr rfl))
              · exact absurd xy (hK_nw3 x hx.last.1.1 hx.last.1.2)
              · exact absurd xy (hK_nw4 x hx.last.1.1 hx.last.1.2))
          (fun v hv => sP2V2 v (by omega)) (Nat.le_of_eq (D.full_half_four D.f₂).symm) few3
        have hV2d : Can G (onSet V₂ ⊞ D.P₂) (single d 2) := (Can.deliver.2 hdel).more fun v => by
          have := D.f₂.even v; simp only [addBoard]; omega
        have hon_ZV : ∀ v, onSet Z_u v + onSet V₂ v ≤ onSet Rest v := fun v => by
          by_cases zv : Z_u v; · simp [onSet, zv, disjZV v zv, zv.last]
          by_cases vv : V₂ v; · simp [onSet, zv, vv, vv.last]
          simp [onSet, zv, vv]
        have hon_U1_sp : ∀ v, onSet (fun v => U₁ v ∧ v ≠ D.h₁) v + single D.h₁ 1 v ≤ onSet U₁ v := fun v => by
          by_cases e : v = D.h₁; · subst v; simp [onSet, single, hh1]
          by_cases u1 : U₁ v <;> simp [onSet, single, e, u1]
        rcases hd with h1 | h1 | h1
        · subst d
          have sZ_w1 : Can G (single c 2 ⊞ onSet Z_u) (single D.w₁ 1) :=
            (((Can.move (G.symm pc)).left (onSet Z_u)).trans
              ((D.send_one_from_extra jp.symm huw1 (fun j => (D.O_ne_r_w j.last.1.1.last).2.1 rfl)).more fun v => by
                simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
          have w2 : Can G (onSet V₂ ⊞ D.P₂ ⊞ onSet Z_u ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₁.door.1
              (((hV2d.left (onSet Z_u)).trans sZ_w1).more fun v => by simp only [addBoard]; omega)
              (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
          exact D.deliver_of_can w_S1_R w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hur := hon_U1_R v; have hzv := hon_ZV v; have hsp := hon_U1_sp v; have hp := hP₁ v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst d
          exact D.deliver_of_can w_S1_R (hV2d.trans (Can.move D.f₁.door.1)) fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hur := hon_U1_R v; have hzv := hon_ZV v; have hsp := hon_U1_sp v; have hp := hP₁ v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · subst d
          exact D.deliver_of_can w_S1_R (hV2d.trans (Can.move D.f₂.door.1)) fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hur := hon_U1_R v; have hzv := hon_ZV v; have hsp := hon_U1_sp v; have hp := hP₁ v
            unfold FFHH.O at hkr; simp only [addBoard]; omega
    -- `Rest ≁ w₁` AND `¬ Delivers (U₁ ⊞ single a₁ 2 ⊞ single c 2) w₁ 2` ⇒ `single_cut_c_contradiction` on `D.subGraph`!
    exfalso
    have wr := D.w_ne_r
    let rS : {v // D.S v} := ⟨r, D.S_r⟩
    let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩
    let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
    let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩
    let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
    let cS : {v // D.S v} := ⟨c, .inl Gcut.cK⟩
    let a1S : {v // D.S v} := ⟨a₁, .inl (sub1 a₁ (sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega))).1⟩
    let P34S : Board {v // D.S v} := fun x => single D.x₃ 2 x.1 + single D.x₄ 2 x.1
    have dne : ∀ {x y : {v // D.S v}}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Subtype.val e)
    have hP34_mass : mass D.subGraph P34S = 4 := by
      have h1 := D.subGraph_mass (f := fun v => single D.x₃ 2 v + single D.x₄ 2 v) fun v nsv => by
        have nx3 : v ≠ D.x₃ := fun e => nsv (.inl (e ▸ Gcut.sub D.x₃ Gcut.x3))
        have nx4 : v ≠ D.x₄ := fun e => nsv (.inl (e ▸ Gcut.sub D.x₄ Gcut.x4))
        simp [single, nx3, nx4]
      have h2 : total G.verts (fun v => single D.x₃ 2 v + single D.x₄ 2 v) = 4 := by
        rw [total_add]; have m3 : total G.verts (single D.x₃ 2) = 2 := mass_single (G := G) D.x₃ 2
        have m4 : total G.verts (single D.x₄ 2) = 2 := mass_single (G := G) D.x₄ 2; omega
      exact h1.trans h2
    refine single_cut_c_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
      (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := cS) (b := a1S)
      (A := fun x => R x.1) (B_set := fun x => U₁ x.1) (Rest := fun x => Rest x.1)
      (DA := fun w => w = w3S ∨ w = w4S) (DB := fun w => w = w1S) (DR := fun w => w = w2S) (P_A := P34S)
      (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
      (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2)
      (fun w => ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
        fun h => by rcases h with (rfl | rfl) | rfl | rfl <;> simp⟩)
      (fun w ha hb => ha.elim (fun e => dne D.dw₁₃.symm (e.symm.trans hb)) (fun e => dne D.dw₁₄.symm (e.symm.trans hb)))
      (fun w ha hr' => ha.elim (fun e => dne D.dw₂₃.symm (e.symm.trans hr')) (fun e => dne D.dw₂₄.symm (e.symm.trans hr')))
      (fun w hb hr' => dne D.dw₁₂ (hb.symm.trans hr'))
      (fun x hx => have h := D.O_ne_r_w (Gcut.sub x.1 hx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (fun x hx => have h := D.O_ne_r_w (sub1 x.1 hx).1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (fun x hx => have h := D.O_ne_r_w hx.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (have h := D.O_ne_r_w Gcut.cK.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2,
        Gcut.nc, fun u => (sub1 _ u).2.2.2 rfl, fun h' => h'.2.2 rfl, hK_nr c Gcut.cK Gcut.nc⟩)
      (fun x nr1 nw1 nw2 nw3 nw4 nc => by
        have kx : D.K x.1 := D.sub_eq_K nr1 nw1 nw2 nw3 nw4
        by_cases rx : R x.1; · exact .inl rx
        by_cases u1 : U₁ x.1; · exact .inr (.inl u1)
        exact .inr (.inr ⟨⟨kx, rx⟩, u1, fun e => nc (Subtype.ext e)⟩))
      (fun x rx u1 => (sub1 x.1 u1).2.1 rx) (fun x rx rs => rs.1.2 rx) (fun x u1 rs => rs.2.1 u1)
      (fun x hx => by
        by_cases e1 : x.1 = D.x₃; · exact e1 ▸ Gcut.x3
        by_cases e2 : x.1 = D.x₄; · exact e2 ▸ Gcut.x4
        simp [P34S, single, e1, e2] at hx)
      hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
      (sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega))
      (fun u v hu uv => by
        rcases Gcut.ex_all D u.1 v.1 hu uv with rv | vc | vw3 | vw4
        · exact .inl rv
        · exact .inr (.inl (Subtype.ext vc))
        · exact .inr (.inr (.inl (Subtype.ext vw3)))
        · exact .inr (.inr (.inr (Subtype.ext vw4))))
      (fun u v hu uv => by
        rcases ex1 u.1 v.1 hu uv with uv' | vc | vw1
        · exact .inl uv'
        · exact .inr (.inl (Subtype.ext vc))
        · exact .inr (.inr (Subtype.ext vw1)))
      (fun u v hu uv => by
        have uvG : G.adj u.1 v.1 := uv
        by_cases ov : D.O v.1
        · have kv : D.K v.1 := hu.1.1.tail uvG ov
          by_cases rv : R v.1; · exact absurd (Gcut.exitK v.1 u.1 rv (G.symm uvG) hu.1.1 hu.1.2) hu.2.2
          by_cases vc : v.1 = c; · exact .inr (.inl (Subtype.ext vc))
          have nu1 : ¬ U₁ v.1 := fun uv' => hu.2.2 (hU1_exK v.1 u.1 uv' (G.symm uvG) hu.1 hu.2.1)
          exact .inl ⟨⟨kv, rv⟩, nu1, vc⟩
        · have cz : C v.1 = 0 := (D.not_O_iff_zero v.1).1 ov
          rcases D.only_zero v.1 cz with h | h | h | h | h
          · rw [h] at uvG; exact absurd uvG (hK_nr u.1 hu.1.1 hu.1.2)
          · rw [h] at uvG; exact absurd ⟨u.1, hu, uvG⟩ hRest_w1
          · exact .inr (.inr (Subtype.ext h))
          · rw [h] at uvG; exact absurd uvG (hK_nw3 u.1 hu.1.1 hu.1.2)
          · rw [h] at uvG; exact absurd uvG (hK_nw4 u.1 hu.1.1 hu.1.2))
      (fun w hw hdel => by
        rcases hw with rfl | rfl
        · exact hno3_1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hdel)
        · exact hno4_1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hdel))
      (fun w hw hdel => by
        subst hw
        exact hdel_B (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, D.single_sub_eq, a1S, cS]; omega) hdel))
  by_cases hdel1 : Delivers G (onSet U₁ ⊞ D.P₁) D.w₁ 2
  · have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)) (single r 1) :=
      ((hR_to_c.left (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ (hKno1_conn c D.h₂ ⟨⟨Gcut.cK, Gcut.nc⟩, fun h => (sub1 _ h).2.2.2 rfl⟩
          ⟨⟨j12, Gcut.nh2⟩, fun h => (sub1 _ h).2.2.1 rfl⟩)).more fun v => by
            by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
    exact D.deliver_of_can ((Can.deliver.2 hdel1).trans (Can.move D.f₁.door.1)) w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v
      have hon : onSet U₁ v + onSet (fun v => K_out v ∧ ¬ U₁ v) v ≤ onSet K_out v := by
        by_cases u1 : U₁ v; · simp [onSet, u1, (sub1 v u1).1, (sub1 v u1).2.1, K_out]
        by_cases kv : K_out v <;> simp [onSet, u1, kv]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  · exact hno_U1_w1 hdel1


/-- Case 2 of Subcase B: `U₁` exits `{y, w₁}` and `U₂` exits `{y, w₂}` with `y ≠ c` ⇒ `Delivers G C r 2`! -/
private theorem trio_B_eq_y (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R U₁ U₂ : V → Prop} {c y : V} (Gcut : D.GoodCut6A R c)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂) (dyc : y ≠ c)
    (hp1c : D.P₁ c = 0) (hp2c : D.P₂ c = 0)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2))
    (hR_c2_win : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) (single r 1))
    (hno3_1 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) D.w₃ 2)
    (hno4_1 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) D.w₄ 2)
    (hK_nr : ∀ u, D.K u → ¬ R u → ¬ G.adj u r)
    (hK_nw3 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃)
    (hK_nw4 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄)
    (sub1 : ∀ v, U₁ v → D.K v ∧ ¬ R v ∧ v ≠ D.h₂ ∧ v ≠ c)
    (sub2 : ∀ v, U₂ v → D.K v ∧ ¬ R v ∧ v ≠ D.h₁ ∧ v ≠ c)
    (disj12 : ∀ v, U₁ v → ¬ U₂ v)
    (conn1 : ∀ a b, U₁ a → U₁ b → Join G U₁ a b)
    (conn2 : ∀ a b, U₂ a → U₂ b → Join G U₂ a b)
    (hh1 : U₁ D.h₁) (hh2 : U₂ D.h₂) (sP1 : ∀ v, 1 ≤ D.P₁ v → U₁ v) (sP2 : ∀ v, 1 ≤ D.P₂ v → U₂ v)
    (hy : D.K y ∧ ¬ R y ∧ ¬ U₁ y ∧ ¬ U₂ y)
    (ex1 : ∀ u v, U₁ u → G.adj u v → U₁ v ∨ v = y ∨ v = D.w₁)
    (ex2 : ∀ u v, U₂ u → G.adj u v → U₂ v ∨ v = y ∨ v = D.w₂)
    (connMid : ∀ a b, (D.K a ∧ ¬ R a ∧ ¬ U₁ a ∧ ¬ U₂ a) → (D.K b ∧ ¬ R b ∧ ¬ U₁ b ∧ ¬ U₂ b) →
      Join G (fun v => D.K v ∧ ¬ R v ∧ ¬ U₁ v ∧ ¬ U₂ v) a b) :
    Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_mid : V → Prop := fun v => D.K v ∧ ¬ R v ∧ ¬ U₁ v ∧ ¬ U₂ v
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  have hcov_3 : ∀ v, onSet U₁ v + onSet U₂ v + onSet K_mid v ≤ onSet K_out v := fun v => by
    by_cases u1 : U₁ v; · simp [onSet, K_mid, K_out, u1, disj12 v u1, (sub1 v u1).1, (sub1 v u1).2.1]
    by_cases u2 : U₂ v; · simp [onSet, K_mid, K_out, u1, u2, (sub2 v u2).1, (sub2 v u2).2.1]
    by_cases km : K_mid v; · simp [onSet, K_out, u1, u2, km, km.1, km.2.1]
    simp [onSet, u1, u2, km]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hcMid : K_mid c := ⟨Gcut.cK, Gcut.nc, fun h => (sub1 _ h).2.2.2 rfl, fun h => (sub2 _ h).2.2.2 rfl⟩
  have hyMid : K_mid y := hy
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hU1_exK : ∀ u v, U₁ u → G.adj u v → K_out v → ¬ U₁ v → v = y := fun u v hu uv kv nuv => by
    rcases ex1 u v hu uv with uv' | vy | vw
    · exact absurd uv' nuv
    · exact vy
    · exact absurd vw (D.O_ne_r_w kv.1.last).2.1
  have hU2_exK : ∀ u v, U₂ u → G.adj u v → K_out v → ¬ U₂ v → v = y := fun u v hu uv kv nuv => by
    rcases ex2 u v hu uv with uv' | vy | vw
    · exact absurd uv' nuv
    · exact vy
    · exact absurd vw (D.O_ne_r_w kv.1.last).2.2.1
  -- Clear `U₁ ⊞ P₁ → w₁ (2)` and `U₂ ⊞ P₂ → w₂ (2)`!
  by_cases hdel1 : Delivers G (onSet U₁ ⊞ D.P₁) D.w₁ 2
  · have hno1_conn : Join G (fun v => K_out v ∧ ¬ U₁ v) c D.h₂ :=
      comp_compl_of_shell_one hKout_conn hU1_exK ⟨Gcut.cK, Gcut.nc⟩ (fun h => (sub1 _ h).2.2.2 rfl)
        ⟨j12, Gcut.nh2⟩ (fun h => (sub1 _ h).2.2.1 rfl)
    have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)) (single r 1) :=
      ((hR_to_c.left (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ hno1_conn).more fun v => by
          by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
    exact D.deliver_of_can ((Can.deliver.2 hdel1).trans (Can.move D.f₁.door.1)) w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v
      have hon : onSet U₁ v + onSet (fun v => K_out v ∧ ¬ U₁ v) v ≤ onSet K_out v := by
        by_cases u1 : U₁ v; · simp [onSet, u1, (sub1 v u1).1, (sub1 v u1).2.1, K_out]
        by_cases kv : K_out v <;> simp [onSet, u1, kv]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  by_cases hdel2 : Delivers G (onSet U₂ ⊞ D.P₂) D.w₂ 2
  · have hno2_conn : Join G (fun v => K_out v ∧ ¬ U₂ v) c D.h₁ :=
      comp_compl_of_shell_one hKout_conn hU2_exK ⟨Gcut.cK, Gcut.nc⟩ (fun h => (sub2 _ h).2.2.2 rfl)
        ⟨D.K_h₁, Gcut.nh1⟩ (fun h => (sub2 _ h).2.2.1 rfl)
    have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U₂ v) ⊞ D.P₁)) (single r 1) :=
      ((hR_to_c.left (onSet (fun v => K_out v ∧ ¬ U₂ v) ⊞ D.P₁)).trans
        ((LeafFiveProof.full_win_with_extra D.f₁ hno2_conn).more fun v => by
          by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
    exact D.deliver_of_can ((Can.deliver.2 hdel2).trans (Can.move D.f₂.door.1)) w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v
      have hon : onSet U₂ v + onSet (fun v => K_out v ∧ ¬ U₂ v) v ≤ onSet K_out v := by
        by_cases u2 : U₂ v; · simp [onSet, u2, (sub2 v u2).1, (sub2 v u2).2.1, K_out]
        by_cases kv : K_out v <;> simp [onSet, u2, kv]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  have hU1_y : Can G (onSet U₁ ⊞ D.P₁) (single y 2) :=
    (D.cut_M1_to_q_or_w1 D.f₁ (fun v hv => (sub1 v hv).1.last) sP1 hy.2.2.1 (D.O_ne_r_w hy.1.last).1
      (D.O_ne_r_w hy.1.last).2.1 D.w_ne_r.1 ex1).resolve_left fun hw => hdel1 (Can.deliver.1 hw)
  have hU2_y : Can G (onSet U₂ ⊞ D.P₂) (single y 2) :=
    (D.cut_M1_to_q_or_w1 D.f₂ (fun v hv => (sub2 v hv).1.last) sP2 hy.2.2.2 (D.O_ne_r_w hy.1.last).1
      (D.O_ne_r_w hy.1.last).2.2.1 D.w_ne_r.2.1 ex2).resolve_left fun hw => hdel2 (Can.deliver.1 hw)
  have hS1_y : Can G (onSet (fun v => U₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2) (single y 1) :=
    (D.cut_M1_half_to_q D.f₁ (fun v => by have := hP₁ v; omega) ha₁ hb₁ hh1 (sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega))
      hy.2.2.1 (D.O_ne_r_w hy.1.last).2.1 (fun v hv => (sub1 v hv).1.last) ex1).resolve_left fun hw => hdel1 (Can.deliver.1 hw)
  have hS2_y : Can G (onSet (fun v => U₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) (single y 1) :=
    (D.cut_M1_half_to_q D.f₂ (fun v => by have := hP₂ v; omega) ha₂ hb₂ hh2 (sP2 a₂ (by rw [hP₂ a₂]; simp [single]; omega))
      hy.2.2.2 (D.O_ne_r_w hy.1.last).2.2.1 (fun v hv => (sub2 v hv).1.last) ex2).resolve_left fun hw => hdel2 (Can.deliver.1 hw)
  -- Clear `U₂ ⊞ P₂ ⊞ single y 1 → w₂ (2)`!
  by_cases hdel2_y : Delivers G (onSet U₂ ⊞ D.P₂ ⊞ single y 1) D.w₂ 2
  · obtain ⟨z, yz, jzc⟩ := (connMid y c hyMid hcMid).leave_last dyc
    have sy_c : Can G (single y 2 ⊞ onSet (fun v => K_mid v ∧ v ≠ y ∧ v ≠ c)) (single c 1) := by
      by_cases zc : z = c
      · subst z; exact (Can.move yz).more fun v => by simp only [addBoard]; omega
      · obtain ⟨p, jp, pc⟩ := jzc.hit_first zc
        have jp' : Join G (fun v => K_mid v ∧ v ≠ y ∧ v ≠ c) z p := jp.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
        exact (((Can.move yz).left (onSet (fun v => K_mid v ∧ v ≠ y ∧ v ≠ c))).trans
          ((D.send_one_from_extra jp' pc (fun h => h.2.2 rfl)).more fun v => by simp only [addBoard]; omega)).more fun v => by
            simp only [addBoard]; omega
    have w2 : Can G (onSet U₁ ⊞ D.P₁ ⊞ onSet (fun v => K_mid v ∧ v ≠ y) ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
      (((((hU1_y.left (onSet (fun v => K_mid v ∧ v ≠ y ∧ v ≠ c))).trans sy_c).left (single c 1)).left
        (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
        (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
          have hc1 : onSet (fun x => K_mid x ∧ x ≠ y ∧ x ≠ c) v + single c 1 v ≤ onSet (fun x => K_mid x ∧ x ≠ y) v := by
            by_cases e : v = c; · subst v; simp [onSet, single, hcMid, dyc.symm]
            by_cases k : K_mid v ∧ v ≠ y <;> simp [onSet, single, e, k]
          simp only [addBoard]; omega
    exact D.deliver_of_can ((Can.deliver.2 hdel2_y).trans (Can.move D.f₂.door.1)) w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have h3 := hcov_3 v
      have hy1 : single y 1 v + onSet (fun x => K_mid x ∧ x ≠ y) v ≤ onSet K_mid v := by
        by_cases e : v = y; · subst v; simp [onSet, single, hyMid]
        by_cases k : K_mid v <;> simp [onSet, single, e, k]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  -- Helper: clear `(K_mid \ {y}) ~ w₁` (and symmetrically `w₂`)!
  have clear_mid_w : ∀ (U_s U_o : V → Prop) (P_s P_o : Board V) (h_s w_s h_o w_o a_s b_s : V)
      (f_s : FullAt G r C P_s h_s w_s) (f_o : FullAt G r C P_o h_o w_o),
      (∀ v, P_s v = single a_s 2 v + single b_s 2 v) → G.adj b_s h_s →
      U_s h_s → U_o h_o → (∀ v, U_s v → K_out v) → (∀ v, U_o v → K_out v) →
      (∀ v, U_s v → ¬ U_o v) → (∀ v, U_s v → ¬ K_mid v) → (∀ v, U_o v → ¬ K_mid v) →
      (∀ a b, U_o a → U_o b → Join G U_o a b) →
      (∀ a b, U_o a → G.adj a b → K_out b → ¬ U_o b → b = y) →
      Can G (onSet (fun v => U_s v ∧ v ≠ h_s) ⊞ single a_s 2) (single y 1) →
      Can G (onSet U_o ⊞ P_o) (single y 2) →
      (∀ v, P_s v + P_o v ≤ D.P₁ v + D.P₂ v) →
      (∃ u, K_mid u ∧ u ≠ y ∧ G.adj u w_s) → Delivers G C r 2 := by
    intro U_s U_o P_s P_o h_s w_s h_o w_o a_s b_s f_s f_o hPs hb_s hhs hho subUs subUo dso dsm dom connUo exUo hSs_y hUo_y hPsum ⟨u, huM, huy, huws⟩
    have hcov_so : ∀ v, onSet U_s v + onSet U_o v + onSet K_mid v ≤ onSet K_out v := fun v => by
      by_cases us : U_s v; · simp [onSet, us, dso v us, dsm v us, subUs v us]
      by_cases uo : U_o v; · simp [onSet, us, uo, dom v uo, subUo v uo]
      by_cases km : K_mid v; · simp [onSet, us, uo, km, K_out, km.1, km.2.1]
      simp [onSet, us, uo, km]
    have hsp_s : ∀ v, onSet (fun x => U_s x ∧ x ≠ h_s) v + single h_s 1 v ≤ onSet U_s v := fun v => by
      by_cases e : v = h_s; · subst v; simp [onSet, single, hhs]
      by_cases us : U_s v <;> simp [onSet, single, e, us]
    have nwsO : ¬ D.O w_s := fun h => by have := f_s.door.2; unfold FFHH.O at h; omega
    by_cases jcu : Join G (fun v => K_mid v ∧ v ≠ y) c u
    · have s_w : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet (fun v => K_mid v ∧ v ≠ y)) (single w_s 1) :=
        ((hR_to_c.left (onSet (fun v => K_mid v ∧ v ≠ y))).trans
          ((D.send_one_from_comp jcu huws (fun h => nwsO h.1.1.last)).more fun v => by simp only [addBoard]; omega)).more fun v => by
            simp only [addBoard]; omega
      have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet (fun v => K_mid v ∧ v ≠ y) ⊞
          (single b_s 2 ⊞ single h_s 1)) (single r 1) :=
        LeafFiveProof.can_join_door f_s.door.1 s_w (LeafFiveProof.can_half_door hb_s f_s.hw)
      obtain ⟨z_o, jz_o, zoy⟩ := reach_unique_shell hKout_conn subUo hho ⟨hy.1, hy.2.1⟩ (fun h => dom y h hyMid) exUo
      have w2 : Can G (onSet (fun v => U_s v ∧ v ≠ h_s) ⊞ single a_s 2 ⊞ single y 1 ⊞ (onSet U_o ⊞ P_o)) (single r 1) :=
        ((((hSs_y.left (single y 1)).less (U := single y 2) fun v => by
            by_cases e : v = y <;> simp [addBoard, single, e]).trans (Can.move (G.symm zoy))).left (onSet U_o ⊞ P_o)).trans
          ((LeafFiveProof.full_win_with_extra f_o (connUo z_o h_o jz_o.last hho)).more fun v => by
            simp only [addBoard]; omega) |>.more fun v => by simp only [addBoard]; omega
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hso := hcov_so v; have hsp := hsp_s v; have hp := hPsum v; have hps := hPs v
        have hy1 : onSet (fun x => K_mid x ∧ x ≠ y) v + single y 1 v ≤ onSet K_mid v := by
          by_cases e : v = y; · subst v; simp [onSet, single, hyMid]
          by_cases k : K_mid v <;> simp [onSet, single, e, k]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    · let Zu : V → Prop := Join G (fun v => K_mid v ∧ v ≠ y) u
      have hZu_ex : ∀ a b, Zu a → G.adj a b → K_mid b → ¬ Zu b → b = y := fun a b ha ab kb nzb =>
        Classical.byContradiction fun by' => nzb (ha.tail ab ⟨kb, by'⟩)
      obtain ⟨z, jz, zy⟩ := reach_unique_shell connMid (M := Zu) (fun _ j => j.last.1) (.refl ⟨huM, huy⟩) hyMid
        (fun j => j.last.2 rfl) hZu_ex
      have sZ_w : Can G (single y 2 ⊞ onSet Zu) (single w_s 1) :=
        (((Can.move (G.symm zy)).left (onSet Zu)).trans
          ((D.send_one_from_extra jz.symm huws (fun j => nwsO j.last.1.1.last)).more fun v => by
            simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
      have w1 : Can G (onSet U_o ⊞ P_o ⊞ onSet Zu ⊞ (single b_s 2 ⊞ single h_s 1)) (single r 1) :=
        LeafFiveProof.can_join_door f_s.door.1
          (((hUo_y.left (onSet Zu)).trans sZ_w).more fun v => by simp only [addBoard]; omega)
          (LeafFiveProof.can_half_door hb_s f_s.hw)
      have hnoZ_conn : Join G (fun v => K_mid v ∧ ¬ Zu v) y c :=
        comp_compl_of_shell_one connMid hZu_ex hyMid (fun j => j.last.2 rfl) hcMid (fun j => jcu j.symm)
      obtain ⟨p, jp, pc⟩ := hnoZ_conn.hit_first dyc
      have jp' : Join G (fun v => K_mid v ∧ ¬ Zu v ∧ v ≠ c) y p := jp.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
      have sy_c : Can G (onSet (fun v => U_s v ∧ v ≠ h_s) ⊞ single a_s 2 ⊞ onSet (fun v => K_mid v ∧ ¬ Zu v ∧ v ≠ c)) (single c 1) :=
        (hSs_y.left (onSet (fun v => K_mid v ∧ ¬ Zu v ∧ v ≠ c))).trans
          ((D.send_one_from_extra jp' pc (fun h => h.2.2 rfl)).more fun v => by simp only [addBoard]; omega)
      have w2 : Can G (onSet (fun v => U_s v ∧ v ≠ h_s) ⊞ single a_s 2 ⊞ onSet (fun v => K_mid v ∧ ¬ Zu v) ⊞
          (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
        (((sy_c.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
          (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
            have hc1 : onSet (fun x => K_mid x ∧ ¬ Zu x ∧ x ≠ c) v + single c 1 v ≤ onSet (fun x => K_mid x ∧ ¬ Zu x) v := by
              by_cases e : v = c
              · subst v; have nz : ¬ Zu c := fun j => jcu j.symm; simp [onSet, single, hcMid, nz]
              · by_cases k : K_mid v ∧ ¬ Zu v <;> simp [onSet, single, e, k]
            simp only [addBoard]; omega
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hso := hcov_so v; have hsp := hsp_s v; have hp := hPsum v; have hps := hPs v
        have hsplit : onSet Zu v + onSet (fun x => K_mid x ∧ ¬ Zu x) v ≤ onSet K_mid v := by
          by_cases zv : Zu v; · simp [onSet, zv, zv.last.1]
          by_cases k : K_mid v <;> simp [onSet, zv, k]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
  by_cases mw1 : ∃ u, K_mid u ∧ u ≠ y ∧ G.adj u D.w₁
  · exact clear_mid_w U₁ U₂ D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ a₁ b₁ D.f₁ D.f₂ hP₁ hb₁ hh1 hh2
      (fun v hv => ⟨(sub1 v hv).1, (sub1 v hv).2.1⟩) (fun v hv => ⟨(sub2 v hv).1, (sub2 v hv).2.1⟩)
      disj12 (fun v h km => km.2.2.1 h) (fun v h km => km.2.2.2 h) conn2 hU2_exK hS1_y hU2_y (fun _ => Nat.le_refl _) mw1
  by_cases mw2 : ∃ u, K_mid u ∧ u ≠ y ∧ G.adj u D.w₂
  · exact clear_mid_w U₂ U₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ a₂ b₂ D.f₂ D.f₁ hP₂ hb₂ hh2 hh1
      (fun v hv => ⟨(sub2 v hv).1, (sub2 v hv).2.1⟩) (fun v hv => ⟨(sub1 v hv).1, (sub1 v hv).2.1⟩)
      (fun v a b => disj12 v b a) (fun v h km => km.2.2.2 h) (fun v h km => km.2.2.1 h) conn1 hU1_exK hS2_y hU1_y (fun v => by omega) mw2
  -- Call `shared_cut_y_contradiction` on `D.subGraph`!
  exfalso
  have wr := D.w_ne_r
  let rS : {v // D.S v} := ⟨r, D.S_r⟩
  let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩
  let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
  let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩
  let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
  let yS : {v // D.S v} := ⟨y, .inl hy.1⟩
  let cS : {v // D.S v} := ⟨c, .inl Gcut.cK⟩
  let x3S : {v // D.S v} := ⟨D.x₃, .inl (Gcut.sub D.x₃ Gcut.x3)⟩
  let x4S : {v // D.S v} := ⟨D.x₄, .inl (Gcut.sub D.x₄ Gcut.x4)⟩
  let P2S : Board {v // D.S v} := fun x => D.P₂ x.1
  let P34S : Board {v // D.S v} := fun x => single D.x₃ 2 x.1 + single D.x₄ 2 x.1
  have dne : ∀ {x y : {v // D.S v}}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Subtype.val e)
  have hP2_mass : mass D.subGraph P2S = 4 := by
    have h1 := D.subGraph_mass (f := D.P₂) fun v nsv =>
      Classical.byContradiction fun h => nsv (.inl (D.sP₂_K j12 v (by omega)))
    exact h1.trans D.f₂.four
  refine shared_cut_y_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
    (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (y := yS) (c := cS) (x₃ := x3S) (x₄ := x4S)
    (U₁ := fun x => U₁ x.1) (U₂ := fun x => U₂ x.1) (R := fun x => R x.1) (P₂ := P2S) (P₃₄ := P34S)
    (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
    (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne dyc)
    (fun x hx => have h := D.O_ne_r_w (sub1 x.1 hx).1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x hx => have h := D.O_ne_r_w (sub2 x.1 hx).1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x hx => have h := D.O_ne_r_w (Gcut.sub x.1 hx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (have h := D.O_ne_r_w hy.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hy.2.2.1, hy.2.2.2, hy.2.1⟩)
    (have h := D.O_ne_r_w Gcut.cK.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2,
      fun u => (sub1 _ u).2.2.2 rfl, fun u => (sub2 _ u).2.2.2 rfl, Gcut.nc⟩)
    (fun x => disj12 x.1) (fun x u1 rx => (sub1 x.1 u1).2.1 rx) (fun x u2 rx => (sub2 x.1 u2).2.1 rx)
    (fun x hx => sP2 x.1 hx) hP2_mass (fun x => D.f₂.even x.1) Gcut.x3 Gcut.x4 (dne D.dx₃₄)
    (fun x => by simp only [P34S, D.single_sub_eq, x3S, x4S]; dsimp only [single]; split <;> split <;> omega)
    (fun u v hu uv => by rcases ex1 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
    (fun u v hu uv => by rcases ex2 u.1 v.1 hu uv with h | h | h; exact .inl h; exact .inr (.inl (Subtype.ext h)); exact .inr (.inr (Subtype.ext h)))
    (fun u v hu uv => by
      rcases Gcut.ex_all D u.1 v.1 hu uv with rv | vc | vw3 | vw4
      · exact .inl rv
      · exact .inr (.inl (Subtype.ext vc))
      · exact .inr (.inr (.inl (Subtype.ext vw3)))
      · exact .inr (.inr (.inr (Subtype.ext vw4))))
    (fun v yv => by
      have yvG : G.adj y v.1 := yv
      exact ⟨fun e => hK_nr y hy.1 hy.2.1 (by rw [congrArg Subtype.val e] at yvG; exact yvG),
        fun e => hK_nw3 y hy.1 hy.2.1 (by rw [congrArg Subtype.val e] at yvG; exact yvG),
        fun e => hK_nw4 y hy.1 hy.2.1 (by rw [congrArg Subtype.val e] at yvG; exact yvG)⟩)
    (fun u v nr1 nw1 nw2 nw3 nw4 nu1 nu2 nru uy uv => by
      have ku : D.K u.1 := D.sub_eq_K nr1 nw1 nw2 nw3 nw4
      have uMid : K_mid u.1 := ⟨ku, nru, nu1, nu2⟩
      have uy' : u.1 ≠ y := fun e => uy (Subtype.ext e)
      have uvG : G.adj u.1 v.1 := uv
      exact ⟨fun e => hK_nr u.1 ku nru (by rw [congrArg Subtype.val e] at uvG; exact uvG),
        fun e => mw1 ⟨u.1, uMid, uy', by rw [congrArg Subtype.val e] at uvG; exact uvG⟩,
        fun e => mw2 ⟨u.1, uMid, uy', by rw [congrArg Subtype.val e] at uvG; exact uvG⟩,
        fun e => hK_nw3 u.1 ku nru (by rw [congrArg Subtype.val e] at uvG; exact uvG),
        fun e => hK_nw4 u.1 ku nru (by rw [congrArg Subtype.val e] at uvG; exact uvG)⟩)
    (fun hdel => hdel2_y (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P2S, D.single_sub_eq, yS]; omega) hdel))
    (fun hdel => hno3_1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hdel))
    (fun hdel => hno4_1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hdel))

/-- Case 3 of Subcase B: `y₁, y₂, c` all distinct ⇒ `Delivers G C r 2`! -/
private theorem trio_B_distinct (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R U₁ U₂ : V → Prop} {c y₁ y₂ : V} (Gcut : D.GoodCut6A R c)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂) (dy12 : y₁ ≠ y₂) (dy1c : y₁ ≠ c) (dy2c : y₂ ≠ c)
    (hp1c : D.P₁ c = 0) (hp2c : D.P₂ c = 0)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2))
    (hR_c2_win : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) (single r 1))
    (hno3_1 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) D.w₃ 2)
    (hno4_1 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) D.w₄ 2)
    (hK_nr : ∀ u, D.K u → ¬ R u → ¬ G.adj u r)
    (hK_nw3 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃)
    (hK_nw4 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄)
    (sub1 : ∀ v, U₁ v → D.K v ∧ ¬ R v ∧ v ≠ D.h₂ ∧ v ≠ c)
    (sub2 : ∀ v, U₂ v → D.K v ∧ ¬ R v ∧ v ≠ D.h₁ ∧ v ≠ c)
    (disj12 : ∀ v, U₁ v → ¬ U₂ v)
    (conn1 : ∀ a b, U₁ a → U₁ b → Join G U₁ a b)
    (conn2 : ∀ a b, U₂ a → U₂ b → Join G U₂ a b)
    (hh1 : U₁ D.h₁) (hh2 : U₂ D.h₂) (sP1 : ∀ v, 1 ≤ D.P₁ v → U₁ v) (sP2 : ∀ v, 1 ≤ D.P₂ v → U₂ v)
    (hy1 : D.K y₁ ∧ ¬ R y₁ ∧ ¬ U₁ y₁ ∧ ¬ U₂ y₁) (hy2 : D.K y₂ ∧ ¬ R y₂ ∧ ¬ U₁ y₂ ∧ ¬ U₂ y₂)
    (ex1 : ∀ u v, U₁ u → G.adj u v → U₁ v ∨ v = y₁ ∨ v = D.w₁)
    (ex2 : ∀ u v, U₂ u → G.adj u v → U₂ v ∨ v = y₂ ∨ v = D.w₂)
    (connMid : ∀ a b, (D.K a ∧ ¬ R a ∧ ¬ U₁ a ∧ ¬ U₂ a) → (D.K b ∧ ¬ R b ∧ ¬ U₁ b ∧ ¬ U₂ b) →
      Join G (fun v => D.K v ∧ ¬ R v ∧ ¬ U₁ v ∧ ¬ U₂ v) a b) :
    Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_mid : V → Prop := fun v => D.K v ∧ ¬ R v ∧ ¬ U₁ v ∧ ¬ U₂ v
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  have hcov_3 : ∀ v, onSet U₁ v + onSet U₂ v + onSet K_mid v ≤ onSet K_out v := fun v => by
    by_cases u1 : U₁ v; · simp [onSet, K_mid, K_out, u1, disj12 v u1, (sub1 v u1).1, (sub1 v u1).2.1]
    by_cases u2 : U₂ v; · simp [onSet, K_mid, K_out, u1, u2, (sub2 v u2).1, (sub2 v u2).2.1]
    by_cases km : K_mid v; · simp [onSet, K_out, u1, u2, km, km.1, km.2.1]
    simp [onSet, u1, u2, km]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hcMid : K_mid c := ⟨Gcut.cK, Gcut.nc, fun h => (sub1 _ h).2.2.2 rfl, fun h => (sub2 _ h).2.2.2 rfl⟩
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hU1_exK : ∀ u v, U₁ u → G.adj u v → K_out v → ¬ U₁ v → v = y₁ := fun u v hu uv kv nuv => by
    rcases ex1 u v hu uv with uv' | vy | vw
    · exact absurd uv' nuv
    · exact vy
    · exact absurd vw (D.O_ne_r_w kv.1.last).2.1
  have hU2_exK : ∀ u v, U₂ u → G.adj u v → K_out v → ¬ U₂ v → v = y₂ := fun u v hu uv kv nuv => by
    rcases ex2 u v hu uv with uv' | vy | vw
    · exact absurd uv' nuv
    · exact vy
    · exact absurd vw (D.O_ne_r_w kv.1.last).2.2.1
  by_cases hdel1 : Delivers G (onSet U₁ ⊞ D.P₁) D.w₁ 2
  · have hno1_conn : Join G (fun v => K_out v ∧ ¬ U₁ v) c D.h₂ :=
      comp_compl_of_shell_one hKout_conn hU1_exK ⟨Gcut.cK, Gcut.nc⟩ (fun h => (sub1 _ h).2.2.2 rfl)
        ⟨j12, Gcut.nh2⟩ (fun h => (sub1 _ h).2.2.1 rfl)
    have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)) (single r 1) :=
      ((hR_to_c.left (onSet (fun v => K_out v ∧ ¬ U₁ v) ⊞ D.P₂)).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ hno1_conn).more fun v => by
          by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
    exact D.deliver_of_can ((Can.deliver.2 hdel1).trans (Can.move D.f₁.door.1)) w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v
      have hon : onSet U₁ v + onSet (fun v => K_out v ∧ ¬ U₁ v) v ≤ onSet K_out v := by
        by_cases u1 : U₁ v; · simp [onSet, u1, (sub1 v u1).1, (sub1 v u1).2.1, K_out]
        by_cases kv : K_out v <;> simp [onSet, u1, kv]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  by_cases hdel2 : Delivers G (onSet U₂ ⊞ D.P₂) D.w₂ 2
  · have hno2_conn : Join G (fun v => K_out v ∧ ¬ U₂ v) c D.h₁ :=
      comp_compl_of_shell_one hKout_conn hU2_exK ⟨Gcut.cK, Gcut.nc⟩ (fun h => (sub2 _ h).2.2.2 rfl)
        ⟨D.K_h₁, Gcut.nh1⟩ (fun h => (sub2 _ h).2.2.1 rfl)
    have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ (onSet (fun v => K_out v ∧ ¬ U₂ v) ⊞ D.P₁)) (single r 1) :=
      ((hR_to_c.left (onSet (fun v => K_out v ∧ ¬ U₂ v) ⊞ D.P₁)).trans
        ((LeafFiveProof.full_win_with_extra D.f₁ hno2_conn).more fun v => by
          by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by simp only [addBoard]; omega
    exact D.deliver_of_can ((Can.deliver.2 hdel2).trans (Can.move D.f₂.door.1)) w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v
      have hon : onSet U₂ v + onSet (fun v => K_out v ∧ ¬ U₂ v) v ≤ onSet K_out v := by
        by_cases u2 : U₂ v; · simp [onSet, u2, (sub2 v u2).1, (sub2 v u2).2.1, K_out]
        by_cases kv : K_out v <;> simp [onSet, u2, kv]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  have hU1_y1 : Can G (onSet U₁ ⊞ D.P₁) (single y₁ 2) :=
    (D.cut_M1_to_q_or_w1 D.f₁ (fun v hv => (sub1 v hv).1.last) sP1 hy1.2.2.1 (D.O_ne_r_w hy1.1.last).1
      (D.O_ne_r_w hy1.1.last).2.1 D.w_ne_r.1 ex1).resolve_left fun hw => hdel1 (Can.deliver.1 hw)
  have hU2_y2 : Can G (onSet U₂ ⊞ D.P₂) (single y₂ 2) :=
    (D.cut_M1_to_q_or_w1 D.f₂ (fun v hv => (sub2 v hv).1.last) sP2 hy2.2.2.2 (D.O_ne_r_w hy2.1.last).1
      (D.O_ne_r_w hy2.1.last).2.2.1 D.w_ne_r.2.1 ex2).resolve_left fun hw => hdel2 (Can.deliver.1 hw)
  have hS1_y1 : Can G (onSet (fun v => U₁ v ∧ v ≠ D.h₁) ⊞ single a₁ 2) (single y₁ 1) :=
    (D.cut_M1_half_to_q D.f₁ (fun v => by have := hP₁ v; omega) ha₁ hb₁ hh1 (sP1 a₁ (by rw [hP₁ a₁]; simp [single]; omega))
      hy1.2.2.1 (D.O_ne_r_w hy1.1.last).2.1 (fun v hv => (sub1 v hv).1.last) ex1).resolve_left fun hw => hdel1 (Can.deliver.1 hw)
  have hS2_y2 : Can G (onSet (fun v => U₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) (single y₂ 1) :=
    (D.cut_M1_half_to_q D.f₂ (fun v => by have := hP₂ v; omega) ha₂ hb₂ hh2 (sP2 a₂ (by rw [hP₂ a₂]; simp [single]; omega))
      hy2.2.2.2 (D.O_ne_r_w hy2.1.last).2.2.1 (fun v hv => (sub2 v hv).1.last) ex2).resolve_left fun hw => hdel2 (Can.deliver.1 hw)
  -- Helper: if `y₂` separates `y₁` from `c` in `K_mid`, either win or absorb `Join (K_mid \ {y₂}) y₁` into `U₁` and call `trio_B_eq_y`!
  have absorb_to_y : ∀ (D' : FFHH G r C) (j12' : D'.K D'.h₂) (jh₃' : D'.K D'.h₃) (jh₄' : D'.K D'.h₄)
      (R' V₁ V₂ : V → Prop) (c' q₁ q₂ : V) (G' : D'.GoodCut6A R' c'),
      c' ≠ D'.h₁ → c' ≠ D'.h₂ → q₁ ≠ q₂ → q₁ ≠ c' → q₂ ≠ c' → D'.P₁ c' = 0 → D'.P₂ c' = 0 →
      Can G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2) (single c' 2) →
      Can G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ single c' 2) (single r 1) →
      ¬ Delivers G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ single c' 1) D'.w₃ 2 →
      ¬ Delivers G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ single c' 1) D'.w₄ 2 →
      (∀ u, D'.K u → ¬ R' u → ¬ G.adj u r) → (∀ u, D'.K u → ¬ R' u → ¬ G.adj u D'.w₃) → (∀ u, D'.K u → ¬ R' u → ¬ G.adj u D'.w₄) →
      (∀ v, V₁ v → D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₂ ∧ v ≠ c') → (∀ v, V₂ v → D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₁ ∧ v ≠ c') →
      (∀ v, V₁ v → ¬ V₂ v) → (∀ a b, V₁ a → V₁ b → Join G V₁ a b) → (∀ a b, V₂ a → V₂ b → Join G V₂ a b) →
      V₁ D'.h₁ → V₂ D'.h₂ → (∀ v, 1 ≤ D'.P₁ v → V₁ v) → (∀ v, 1 ≤ D'.P₂ v → V₂ v) →
      (D'.K q₁ ∧ ¬ R' q₁ ∧ ¬ V₁ q₁ ∧ ¬ V₂ q₁) → (D'.K q₂ ∧ ¬ R' q₂ ∧ ¬ V₁ q₂ ∧ ¬ V₂ q₂) →
      (∀ u v, V₁ u → G.adj u v → V₁ v ∨ v = q₁ ∨ v = D'.w₁) → (∀ u v, V₂ u → G.adj u v → V₂ v ∨ v = q₂ ∨ v = D'.w₂) →
      (∀ a b, (D'.K a ∧ ¬ R' a ∧ ¬ V₁ a ∧ ¬ V₂ a) → (D'.K b ∧ ¬ R' b ∧ ¬ V₁ b ∧ ¬ V₂ b) →
        Join G (fun v => D'.K v ∧ ¬ R' v ∧ ¬ V₁ v ∧ ¬ V₂ v) a b) →
      Can G (onSet V₁ ⊞ D'.P₁) (single q₁ 2) →
      (∃ a₂' b₂', G.adj a₂' D'.h₂ ∧ G.adj b₂' D'.h₂ ∧ (∀ v, D'.P₂ v = single a₂' 2 v + single b₂' 2 v) ∧
        Can G (onSet (fun v => V₂ v ∧ v ≠ D'.h₂) ⊞ single a₂' 2) (single q₂ 1)) →
      ¬ Join G (fun v => (D'.K v ∧ ¬ R' v ∧ ¬ V₁ v ∧ ¬ V₂ v) ∧ v ≠ q₂) q₁ c' →
      Delivers G C r 2 := by
    intro D' j12' jh₃' jh₄' R' V₁ V₂ c' q₁ q₂ G' dc1 dc2 dq12 dq1c dq2c p1c p2c hRc hRc2 h3 h4 hnr hnw3 hnw4
      s1 s2 d12 c1 c2 h1' h2' sp1 sp2 hq1 hq2 e1 e2 cMid hV1_q1 ⟨a₂', b₂', ha₂', hb₂', hP₂', hS2_q2⟩ njoin
    let Km : V → Prop := fun v => D'.K v ∧ ¬ R' v ∧ ¬ V₁ v ∧ ¬ V₂ v
    let M₁ : V → Prop := Join G (fun v => Km v ∧ v ≠ q₂) q₁
    have hM1_ex : ∀ a b, M₁ a → G.adj a b → Km b → ¬ M₁ b → b = q₂ := fun a b ha ab kb nmb =>
      Classical.byContradiction fun bq2 => nmb (ha.tail ab ⟨kb, bq2⟩)
    have hcov_kr : ∀ v, onSet R' v + onSet (fun v => D'.K v ∧ ¬ R' v) v ≤ onSet D'.O v := fun v => by
      by_cases rv : R' v
      · have ov : D'.O v := (G'.sub v rv).last
        have nkr : ¬ (D'.K v ∧ ¬ R' v) := fun h => h.2 rv
        simp only [onSet, if_pos rv, if_neg nkr, if_pos ov]; omega
      · by_cases kv : D'.K v ∧ ¬ R' v
        · have ov : D'.O v := kv.1.last
          simp only [onSet, if_neg rv, if_pos kv, if_pos ov]; omega
        · simp only [onSet, if_neg rv, if_neg kv]; omega
    have hcov_m : ∀ v, onSet V₁ v + onSet V₂ v + onSet Km v ≤ onSet (fun v => D'.K v ∧ ¬ R' v) v := fun v => by
      by_cases u1 : V₁ v; · simp [onSet, Km, u1, d12 v u1, (s1 v u1).1, (s1 v u1).2.1]
      by_cases u2 : V₂ v; · simp [onSet, Km, u1, u2, (s2 v u2).1, (s2 v u2).2.1]
      by_cases km : Km v; · simp [onSet, u1, u2, km, km.1, km.2.1]
      simp [onSet, u1, u2, km]
    by_cases hM1_w2 : ∃ u, M₁ u ∧ G.adj u D'.w₂
    · obtain ⟨u, hu, uw2⟩ := hM1_w2
      have s1_w2 : Can G (onSet V₁ ⊞ D'.P₁ ⊞ onSet M₁) (single D'.w₂ 1) :=
        ((hV1_q1.left (onSet M₁)).trans
          ((D'.send_one_from_comp (Join.in_comp hu (Join.refl (P := fun v => Km v ∧ v ≠ q₂) ⟨hq1, dq12⟩)) uw2
            (fun j => (D'.O_ne_r_w j.last.1.1.last).2.2.1 rfl)).more fun v => by simp only [addBoard, M₁]; omega)).more fun v => by
              simp only [addBoard]; omega
      have w1 : Can G (onSet V₁ ⊞ D'.P₁ ⊞ onSet M₁ ⊞ (single b₂' 2 ⊞ single D'.h₂ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D'.f₂.door.1 s1_w2 (LeafFiveProof.can_half_door hb₂' D'.f₂.hw)
      have hcKm : Km c' := ⟨G'.cK, G'.nc, fun h => (s1 _ h).2.2.2 rfl, fun h => (s2 _ h).2.2.2 rfl⟩
      have hnoM_conn : Join G (fun v => Km v ∧ ¬ M₁ v) q₂ c' :=
        comp_compl_of_shell_one cMid hM1_ex hq2 (fun j => j.last.2 rfl) hcKm njoin
      obtain ⟨p, jp, pc⟩ := hnoM_conn.hit_first dq2c
      have jp' : Join G (fun v => Km v ∧ ¬ M₁ v ∧ v ≠ c') q₂ p := jp.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
      have s2_c : Can G (onSet (fun v => V₂ v ∧ v ≠ D'.h₂) ⊞ single a₂' 2 ⊞ onSet (fun v => Km v ∧ ¬ M₁ v ∧ v ≠ c')) (single c' 1) :=
        (hS2_q2.left (onSet (fun v => Km v ∧ ¬ M₁ v ∧ v ≠ c'))).trans
          ((D'.send_one_from_extra jp' pc (fun h => h.2.2 rfl)).more fun v => by simp only [addBoard]; omega)
      have w2 : Can G (onSet (fun v => V₂ v ∧ v ≠ D'.h₂) ⊞ single a₂' 2 ⊞ onSet (fun v => Km v ∧ ¬ M₁ v) ⊞
          (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)) (single r 1) :=
        (((s2_c.left (single c' 1)).left (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)).trans
          (hRc2.more fun v => by by_cases e : v = c' <;> simp [addBoard, single, e] <;> omega)).more fun v => by
            have hc1 : onSet (fun x => Km x ∧ ¬ M₁ x ∧ x ≠ c') v + single c' 1 v ≤ onSet (fun x => Km x ∧ ¬ M₁ x) v := by
              by_cases e : v = c'
              · subst v
                have h1 : ¬ (Km c' ∧ ¬ M₁ c' ∧ c' ≠ c') := fun h => h.2.2 rfl
                have h2 : Km c' ∧ ¬ M₁ c' := ⟨hcKm, njoin⟩
                simp only [onSet, single, if_neg h1, ite_true, if_pos h2]; omega
              · by_cases k : Km v ∧ ¬ M₁ v <;> simp [onSet, single, e, k]
            simp only [addBoard]; omega
      exact D'.deliver_of_can w1 w2 fun v => by
        have hc := D'.cover v; have hkr := hcov_kr v; have hm := hcov_m v; have hp2 := hP₂' v
        have hsp2 : onSet (fun x => V₂ x ∧ x ≠ D'.h₂) v + single D'.h₂ 1 v ≤ onSet V₂ v := by
          by_cases e : v = D'.h₂; · subst v; simp [onSet, single, h2']
          by_cases v2 : V₂ v <;> simp [onSet, single, e, v2]
        have hms : onSet M₁ v + onSet (fun x => Km x ∧ ¬ M₁ x) v ≤ onSet Km v := by
          by_cases mv : M₁ v
          · have kmv : Km v := mv.last.1; simp [onSet, mv, kmv]
          · by_cases k : Km v <;> simp [onSet, mv, k]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    · let V₁' : V → Prop := fun v => V₁ v ∨ M₁ v
      have hKout_c' : ∀ a b, (D'.K a ∧ ¬ R' a) → (D'.K b ∧ ¬ R' b) → Join G (fun v => D'.K v ∧ ¬ R' v) a b :=
        fun a b ha hb => comp_compl_of_shell_one D'.K_conn G'.exitK ha.1 ha.2 hb.1 hb.2
      obtain ⟨z₁, jz₁, z1q1⟩ := reach_unique_shell hKout_c' (M := V₁) (fun v hv => ⟨(s1 v hv).1, (s1 v hv).2.1⟩) h1'
        ⟨hq1.1, hq1.2.1⟩ hq1.2.2.1 fun u v hu uv kv nuv => by
          rcases e1 u v hu uv with uv' | vq | vw
          · exact absurd uv' nuv
          · exact vq
          · exact absurd vw (D'.O_ne_r_w kv.1.last).2.1
      have conn1' : ∀ a b, V₁' a → V₁' b → Join G V₁' a b := by
        have to_q1 : ∀ v, V₁' v → Join G V₁' v q₁ := fun v hv => by
          rcases hv with v1 | m1
          · exact ((c1 v z₁ v1 jz₁.last).mono fun _ h => .inl h).tail z1q1 (.inr (Join.refl (P := fun v => Km v ∧ v ≠ q₂) ⟨hq1, dq12⟩))
          · exact (Join.in_comp m1.symm m1).mono fun _ h => .inr h
        exact fun a b ha hb => (to_q1 a ha).trans (to_q1 b hb).symm
      refine D'.trio_B_eq_y j12' jh₃' jh₄' G' dc1 dc2 dq2c p1c p2c hRc hRc2 h3 h4 hnr hnw3 hnw4
        (fun v hv => hv.elim (s1 v) fun j => ⟨j.last.1.1, j.last.1.2.1, fun e => j.last.1.2.2.2 (e ▸ h2'), fun e => njoin (e ▸ j)⟩)
        s2 (fun v h1 h2 => h1.elim (fun u => d12 v u h2) fun j => j.last.1.2.2.2 h2) conn1' c2 (.inl h1') h2'
        (fun v hv => .inl (sp1 v hv)) sp2 ⟨hq2.1, hq2.2.1, fun h => h.elim hq2.2.2.1 (fun j => j.last.2 rfl), hq2.2.2.2⟩
        (fun u v hu uv => by
          rcases hu with u1 | m1
          · rcases e1 u v u1 uv with v1 | vq | vw
            · exact .inl (.inl v1)
            · exact .inl (.inr (vq ▸ Join.refl (P := fun v => Km v ∧ v ≠ q₂) ⟨hq1, dq12⟩))
            · exact .inr (.inr vw)
          · by_cases ov : D'.O v
            · have kv : D'.K v := m1.last.1.1.tail uv ov
              by_cases rv : R' v
              · exact absurd (G'.exitK v u rv (G.symm uv) m1.last.1.1 m1.last.1.2.1) (fun e => njoin (e ▸ m1))
              by_cases v1 : V₁ v; · exact .inl (.inl v1)
              by_cases v2 : V₂ v
              · rcases e2 v u v2 (G.symm uv) with u2 | uq2 | uw2
                · exact absurd u2 m1.last.1.2.2.2
                · exact absurd uq2 m1.last.2
                · exact absurd uw2 (D'.O_ne_r_w m1.last.1.1.last).2.2.1
              by_cases vq2 : v = q₂; · exact .inr (.inl vq2)
              exact .inl (.inr (m1.tail uv ⟨⟨kv, rv, v1, v2⟩, vq2⟩))
            · have cz : C v = 0 := (D'.not_O_iff_zero v).1 ov
              rcases D'.only_zero v cz with rfl | rfl | rfl | rfl | rfl
              · exact absurd uv (hnr u m1.last.1.1 m1.last.1.2.1)
              · exact .inr (.inr rfl)
              · exact absurd ⟨u, m1, uv⟩ hM1_w2
              · exact absurd uv (hnw3 u m1.last.1.1 m1.last.1.2.1)
              · exact absurd uv (hnw4 u m1.last.1.1 m1.last.1.2.1))
        e2 (fun a b ha hb => (comp_compl_of_shell_one cMid hM1_ex ⟨ha.1, ha.2.1, fun h => ha.2.2.1 (.inl h), ha.2.2.2⟩
          (fun m => ha.2.2.1 (.inr m)) ⟨hb.1, hb.2.1, fun h => hb.2.2.1 (.inl h), hb.2.2.2⟩
          (fun m => hb.2.2.1 (.inr m))).mono fun _ h => ⟨h.1.1, h.1.2.1, fun hv => hv.elim h.1.2.2.1 h.2, h.1.2.2.2⟩)
  suffices hboth : Join G (fun v => K_mid v ∧ v ≠ y₂) y₁ c → Join G (fun v => K_mid v ∧ v ≠ y₁) y₂ c → Delivers G C r 2 by
    by_cases j1c : Join G (fun v => K_mid v ∧ v ≠ y₂) y₁ c
    · by_cases j2c : Join G (fun v => K_mid v ∧ v ≠ y₁) y₂ c
      · exact hboth j1c j2c
      · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
        have Gcut' : D.swap12.GoodCut6A R c :=
          ⟨fun v rv => (hKeq v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq c).2 Gcut.cK, Gcut.nc,
           fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
        exact absorb_to_y D.swap12 ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄)
          R U₂ U₁ c y₂ y₁ Gcut' dch2 dch1 dy12.symm dy2c dy1c hp2c hp1c
          hR_to_c hR_c2_win hno3_1 hno4_1 (fun u ku => hK_nr u ((hKeq u).1 ku))
          (fun u ku => hK_nw3 u ((hKeq u).1 ku)) (fun u ku => hK_nw4 u ((hKeq u).1 ku))
          (fun v hv => ⟨(hKeq v).2 (sub2 v hv).1, (sub2 v hv).2⟩) (fun v hv => ⟨(hKeq v).2 (sub1 v hv).1, (sub1 v hv).2⟩)
          (fun v a b => disj12 v b a) conn2 conn1 hh2 hh1 sP2 sP1
          ⟨(hKeq y₂).2 hy2.1, hy2.2.1, hy2.2.2.2, hy2.2.2.1⟩ ⟨(hKeq y₁).2 hy1.1, hy1.2.1, hy1.2.2.2, hy1.2.2.1⟩ ex2 ex1
          (fun a b ha hb => (connMid a b ⟨(hKeq a).1 ha.1, ha.2.1, ha.2.2.2, ha.2.2.1⟩
            ⟨(hKeq b).1 hb.1, hb.2.1, hb.2.2.2, hb.2.2.1⟩).mono fun _ h => ⟨(hKeq _).2 h.1, h.2.1, h.2.2.2, h.2.2.1⟩)
          hU2_y2 ⟨a₁, b₁, ha₁, hb₁, hP₁, hS1_y1⟩
          (fun j => j2c (j.mono fun _ h => ⟨⟨(hKeq _).1 h.1.1, h.1.2.1, h.1.2.2.2, h.1.2.2.1⟩, h.2⟩))
    · exact absorb_to_y D j12 jh₃ jh₄ R U₁ U₂ c y₁ y₂ Gcut dch1 dch2 dy12 dy1c dy2c hp1c hp2c
        hR_to_c hR_c2_win hno3_1 hno4_1 hK_nr hK_nw3 hK_nw4 sub1 sub2 disj12 conn1 conn2 hh1 hh2 sP1 sP2 hy1 hy2 ex1 ex2 connMid
        hU1_y1 ⟨a₂, b₂, ha₂, hb₂, hP₂, hS2_y2⟩ j1c
  intro j1c j2c
  -- Clear `U₂ ⊞ P₂ ⊞ single y₂ 1 → w₂ (2)` using `j1c`!
  by_cases hdel2_y : Delivers G (onSet U₂ ⊞ D.P₂ ⊞ single y₂ 1) D.w₂ 2
  · obtain ⟨p, jp, pc⟩ := j1c.hit_first dy1c
    have jp' : Join G (fun v => K_mid v ∧ v ≠ y₂ ∧ v ≠ c) y₁ p := jp.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
    have s1_c : Can G (onSet U₁ ⊞ D.P₁ ⊞ onSet (fun v => K_mid v ∧ v ≠ y₂ ∧ v ≠ c)) (single c 1) :=
      ((hU1_y1.left (onSet (fun v => K_mid v ∧ v ≠ y₂ ∧ v ≠ c))).trans
        ((D.send_one_from_comp jp' pc (fun h => h.2.2 rfl)).more fun v => by simp only [addBoard]; omega)).more fun v => by
          simp only [addBoard]; omega
    have w2 : Can G (onSet U₁ ⊞ D.P₁ ⊞ onSet (fun v => K_mid v ∧ v ≠ y₂) ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single r 1) :=
      (((s1_c.left (single c 1)).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)).trans
        (hR_c2_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
          have hc1 : onSet (fun x => K_mid x ∧ x ≠ y₂ ∧ x ≠ c) v + single c 1 v ≤ onSet (fun x => K_mid x ∧ x ≠ y₂) v := by
            by_cases e : v = c; · subst v; simp [onSet, single, hcMid, dy2c.symm]
            by_cases k : K_mid v ∧ v ≠ y₂ <;> simp [onSet, single, e, k]
          simp only [addBoard]; omega
    exact D.deliver_of_can ((Can.deliver.2 hdel2_y).trans (Can.move D.f₂.door.1)) w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have h3 := hcov_3 v
      have hy2' : single y₂ 1 v + onSet (fun x => K_mid x ∧ x ≠ y₂) v ≤ onSet K_mid v := by
        by_cases e : v = y₂
        · subst v; have km2 : K_mid y₂ := hy2; simp [onSet, single, km2]
        · by_cases k : K_mid v <;> simp [onSet, single, e, k]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  -- Helper: clear `K_mid ~ w₁` (and symmetrically `w₂`) via `menger_cap (k = 2)` on `(U₁ \ {h₁}) ∪ (K_mid \ {c})`!
  have clear_mid_w_dist : ∀ (D' : FFHH G r C) (j12' : D'.K D'.h₂) (jh₃' : D'.K D'.h₃) (jh₄' : D'.K D'.h₄)
      (R' V₁ V₂ : V → Prop) (c' q₁ q₂ : V) (G' : D'.GoodCut6A R' c'),
      c' ≠ D'.h₁ → c' ≠ D'.h₂ → q₁ ≠ q₂ → q₁ ≠ c' → q₂ ≠ c' → D'.P₁ c' = 0 → D'.P₂ c' = 0 →
      Can G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2) (single c' 2) →
      Can G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ single c' 2) (single r 1) →
      ¬ Delivers G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ single c' 1) D'.w₃ 2 →
      ¬ Delivers G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ single c' 1) D'.w₄ 2 →
      (∀ u, D'.K u → ¬ R' u → ¬ G.adj u r) → (∀ u, D'.K u → ¬ R' u → ¬ G.adj u D'.w₃) → (∀ u, D'.K u → ¬ R' u → ¬ G.adj u D'.w₄) →
      (∀ v, V₁ v → D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₂ ∧ v ≠ c') → (∀ v, V₂ v → D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₁ ∧ v ≠ c') →
      (∀ v, V₁ v → ¬ V₂ v) → (∀ a b, V₁ a → V₁ b → Join G V₁ a b) → (∀ a b, V₂ a → V₂ b → Join G V₂ a b) →
      V₁ D'.h₁ → V₂ D'.h₂ → (∀ v, 1 ≤ D'.P₁ v → V₁ v) → (∀ v, 1 ≤ D'.P₂ v → V₂ v) →
      (D'.K q₁ ∧ ¬ R' q₁ ∧ ¬ V₁ q₁ ∧ ¬ V₂ q₁) → (D'.K q₂ ∧ ¬ R' q₂ ∧ ¬ V₁ q₂ ∧ ¬ V₂ q₂) →
      (∀ u v, V₁ u → G.adj u v → V₁ v ∨ v = q₁ ∨ v = D'.w₁) → (∀ u v, V₂ u → G.adj u v → V₂ v ∨ v = q₂ ∨ v = D'.w₂) →
      (∀ a b, (D'.K a ∧ ¬ R' a ∧ ¬ V₁ a ∧ ¬ V₂ a) → (D'.K b ∧ ¬ R' b ∧ ¬ V₁ b ∧ ¬ V₂ b) →
        Join G (fun v => D'.K v ∧ ¬ R' v ∧ ¬ V₁ v ∧ ¬ V₂ v) a b) →
      Join G (fun v => (D'.K v ∧ ¬ R' v ∧ ¬ V₁ v ∧ ¬ V₂ v) ∧ v ≠ q₁) q₂ c' →
      Can G (onSet V₁ ⊞ D'.P₁) (single q₁ 2) → Can G (onSet V₂ ⊞ D'.P₂) (single q₂ 2) →
      (∃ a₂' b₂', G.adj a₂' D'.h₂ ∧ G.adj b₂' D'.h₂ ∧ (∀ v, D'.P₂ v = single a₂' 2 v + single b₂' 2 v) ∧
        Can G (onSet (fun v => V₂ v ∧ v ≠ D'.h₂) ⊞ single a₂' 2) (single q₂ 1)) →
      (∃ u, (D'.K u ∧ ¬ R' u ∧ ¬ V₁ u ∧ ¬ V₂ u) ∧ G.adj u D'.w₁) → Delivers G C r 2 := by
    intro D' j12' jh₃' jh₄' R' V₁ V₂ c' q₁ q₂ G' dc1 dc2 dq12 dq1c dq2c p1c p2c hRc hRc2 h3 h4 hnr hnw3 hnw4
      s1 s2 d12 c1 c2 h1' h2' sp1 sp2 hq1 hq2 e1 e2 cMid jq2c hV1_q1 hV2_q2 ⟨a₂', b₂', ha₂', hb₂', hP₂', hS2_q2⟩ ⟨u, huM, huw1⟩
    obtain ⟨a₁', b₁', ha₁', hb₁', hP₁'⟩ := D'.full_two_pairs D'.f₁
    let Km : V → Prop := fun v => D'.K v ∧ ¬ R' v ∧ ¬ V₁ v ∧ ¬ V₂ v
    have hcKm : Km c' := ⟨G'.cK, G'.nc, fun h => (s1 _ h).2.2.2 rfl, fun h => (s2 _ h).2.2.2 rfl⟩
    have ha1V : V₁ a₁' := sp1 a₁' (by rw [hP₁' a₁']; simp [single]; omega)
    have ha1_nh1 : a₁' ≠ D'.h₁ := fun e => G.irrefl _ (e ▸ ha₁')
    have ha1_nq2 : a₁' ≠ q₂ := fun e => hq2.2.2.1 (e ▸ ha1V)
    have hcov_kr : ∀ v, onSet R' v + onSet (fun v => D'.K v ∧ ¬ R' v) v ≤ onSet D'.O v := fun v => by
      by_cases rv : R' v
      · have ov : D'.O v := (G'.sub v rv).last
        have nkr : ¬ (D'.K v ∧ ¬ R' v) := fun h => h.2 rv
        simp only [onSet, if_pos rv, if_neg nkr, if_pos ov]; omega
      · by_cases kv : D'.K v ∧ ¬ R' v
        · have ov : D'.O v := kv.1.last
          simp only [onSet, if_neg rv, if_pos kv, if_pos ov]; omega
        · simp only [onSet, if_neg rv, if_neg kv]; omega
    have hcov_m : ∀ v, onSet V₁ v + onSet V₂ v + onSet Km v ≤ onSet (fun v => D'.K v ∧ ¬ R' v) v := fun v => by
      by_cases u1 : V₁ v; · simp [onSet, Km, u1, d12 v u1, (s1 v u1).1, (s1 v u1).2.1]
      by_cases u2 : V₂ v; · simp [onSet, Km, u1, u2, (s2 v u2).1, (s2 v u2).2.1]
      by_cases km : Km v; · simp [onSet, u1, u2, km, km.1, km.2.1]
      simp [onSet, u1, u2, km]
    let Pass : V → Prop := fun v => (V₁ v ∧ v ≠ D'.h₁) ∨ (Km v ∧ v ≠ c')
    let Sink : V → Prop := fun v => v = c' ∨ v = D'.w₁
    let cs : V → Nat := fun _ => 1
    let sup : V → Nat := fun v => single a₁' 1 v + single q₂ 1 v
    have hsup2 : total G.verts sup = 2 := by
      dsimp only [sup]; rw [total_add]
      have m1 : total G.verts (single a₁' 1) = 1 := mass_single (G := G) a₁' 1
      have m2 : total G.verts (single q₂ 1) = 1 := mass_single (G := G) q₂ 1
      omega
    have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
      have na : v ≠ a₁' := hs.elim (fun e => fun e' => (s1 a₁' ha1V).2.2.2 (e' ▸ e))
        (fun e => fun e' => (D'.O_ne_r_w (s1 a₁' ha1V).1.last).2.1 (e' ▸ e))
      have nq : v ≠ q₂ := hs.elim (fun e => e ▸ dq2c.symm) (fun e => e ▸ (D'.O_ne_r_w hq2.1.last).2.1.symm)
      simp [sup, single, na, nq]
    have hB : ∀ v, ¬ Sink v → (@ite _ (Pass v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤
        (onSet Pass ⊞ single a₁' 2 ⊞ single q₂ 2) v := fun v _ => by
      dsimp only [addBoard, onSet, sup, single]
      split <;> split <;> split <;> omega
    rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
    · have hcan := can_of_menger_cap (B := onSet Pass ⊞ single a₁' 2 ⊞ single q₂ 2) adj stop bal hB
      have hsum : into G m c' + into G m D'.w₁ = 2 := by
        have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
            total G.verts (fun v => (if v = c' then into G m c' else 0) + (if v = D'.w₁ then into G m D'.w₁ else 0)) :=
          total_congr fun v _ => by
            by_cases e1 : v = c'; · subst v; simp [Sink, (D'.O_ne_r_w G'.cK.last).2.1]
            by_cases e2 : v = D'.w₁; · subst v; simp [Sink, e1]
            simp [Sink, e1, e2]
        have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 2 :=
          (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
        rw [eq2, total_add, total_ite_eq G.nodup (G.complete c'), total_ite_eq G.nodup (G.complete D'.w₁)] at hit'
        exact hit'
      have cc1 : into G m c' ≤ 1 := cap c' (.inl rfl)
      have cc2 : into G m D'.w₁ ≤ 1 := cap D'.w₁ (.inr rfl)
      have h11 : Can G (onSet Pass ⊞ single a₁' 2 ⊞ single q₂ 2) (single c' 1 ⊞ single D'.w₁ 1) := hcan.less fun v => by
        by_cases e1 : v = c'; · subst v; simp [Sink, addBoard, single, (D'.O_ne_r_w G'.cK.last).2.1]; omega
        by_cases e2 : v = D'.w₁; · subst v; simp [Sink, addBoard, single, e1]; omega
        simp [addBoard, single, e1, e2]
      have hflow_all : Can G (onSet Pass ⊞ single a₁' 2 ⊞ (onSet V₂ ⊞ D'.P₂)) (single c' 1 ⊞ single D'.w₁ 1) :=
        ((hV2_q2.left (onSet Pass ⊞ single a₁' 2)).trans (h11.more fun v => by simp only [addBoard]; omega)).more fun v => by
          simp only [addBoard]; omega
      have w1_step : Can G (single c' 1 ⊞ (single c' 1 ⊞ (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2))) (single r 1) :=
        hRc2.more fun v => by by_cases e : v = c' <;> simp [addBoard, single, e] <;> omega
      have w2_step : Can G (single D'.w₁ 1 ⊞ (single b₁' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D'.f₁.door.1 (Can.refl _) (LeafFiveProof.can_half_door hb₁' D'.f₁.hw)
      refine Can.deliver.1 ((hflow_all.left ((single c' 1 ⊞ (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)) ⊞
          (single b₁' 2 ⊞ single D'.h₁ 1))).trans
        (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
          simp only [addBoard]; omega) |>.more fun v => ?_)
      have hc := D'.cover v; have hkr := hcov_kr v; have hm := hcov_m v; have hp1 := hP₁' v
      have hpass : onSet Pass v + single D'.h₁ 1 v + single c' 1 v ≤ onSet V₁ v + onSet Km v := by
        by_cases e1 : v = D'.h₁
        · subst v; have np : ¬ Pass D'.h₁ := fun h => h.elim (fun x => x.2 rfl) (fun x => x.1.2.2.1 h1')
          simp [onSet, single, np, dc1.symm, h1']
        · by_cases e2 : v = c'
          · subst v; have np : ¬ Pass c' := fun h => h.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl)
            simp [onSet, single, np, e1, hcKm]
          · by_cases v1 : V₁ v; · simp [onSet, single, Pass, e1, e2, v1]
            by_cases km : Km v <;> simp [onSet, single, Pass, e1, e2, v1, km]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
    · -- Cut `M := S₀ ∩ Pass`: `sup_out + (M ~ c') + (M ~ w₁) + |Shell(Pass, M)| ≤ 1`!
      let M : V → Prop := fun v => S₀ v ∧ Pass v
      have hcut : total G.verts (fun v => if ¬ M v then sup v else 0) +
          sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a c' then 1 else 0) +
          (if ∃ a, M a ∧ G.adj a D'.w₁ then 1 else 0) ≤ 1 := by
        have hsup : total G.verts (fun v => if ¬ M v then sup v else 0) =
            total G.verts (fun v => if ¬ S₀ v then sup v else 0) :=
          total_congr fun v _ => by
            by_cases pv : Pass v; · by_cases sv : S₀ v <;> simp [M, sv, pv]
            · have na : v ≠ a₁' := fun e => pv (.inl ⟨e ▸ ha1V, e ▸ ha1_nh1⟩)
              have nq : v ≠ q₂ := fun e => pv (.inr ⟨e ▸ hq2, e ▸ dq2c⟩)
              simp [sup, single, na, nq]
        have eq_rhs : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
            (if ∃ a, M a ∧ G.adj a c' then 1 else 0) + (if ∃ a, M a ∧ G.adj a D'.w₁ then 1 else 0) =
            total G.verts (fun w => (if ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
              (if w = c' then (if ∃ a, M a ∧ G.adj a c' then 1 else 0) else 0) +
              (if w = D'.w₁ then (if ∃ a, M a ∧ G.adj a D'.w₁ then 1 else 0) else 0)) := by
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete c'), total_ite_eq G.nodup (G.complete D'.w₁)]
          unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w <;> simp [h]
        have le_cut : total G.verts (fun w => (if ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w then 1 else 0) +
              (if w = c' then (if ∃ a, M a ∧ G.adj a c' then 1 else 0) else 0) +
              (if w = D'.w₁ then (if ∃ a, M a ∧ G.adj a D'.w₁ then 1 else 0) else 0)) ≤
            total G.verts (fun w => if ¬ S₀ w ∧ ∃ a, S₀ a ∧ G.adj a w then
              (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
          refine total_le_total fun w _ => ?_
          by_cases wc : w = c'
          · subst w; have nrs : ¬ S₀ c' := fun h => subS c' h (.inl rfl)
            have np : ¬ Pass c' := fun h => h.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl)
            simp only [np, false_and, and_false, (D'.O_ne_r_w G'.cK.last).2.1, if_false, ite_true]
            by_cases ex : ∃ a, M a ∧ G.adj a c'
            · obtain ⟨a, ha, ac⟩ := ex; have ex' : ∃ a, M a ∧ G.adj a c' := ⟨a, ha, ac⟩
              have h2 : ¬ S₀ c' ∧ ∃ a, S₀ a ∧ G.adj a c' := ⟨nrs, a, ha.1, ac⟩
              have hs : Sink c' := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww : w = D'.w₁
            · subst w; have nrs : ¬ S₀ D'.w₁ := fun h => subS D'.w₁ h (.inr rfl)
              have np : ¬ Pass D'.w₁ := fun h => h.elim (fun x => (D'.O_ne_r_w (s1 _ x.1).1.last).2.1 rfl)
                (fun x => (D'.O_ne_r_w x.1.1.last).2.1 rfl)
              simp only [np, false_and, and_false, wc, if_false, ite_true]
              by_cases ex : ∃ a, M a ∧ G.adj a D'.w₁
              · obtain ⟨a, ha, aw⟩ := ex; have ex' : ∃ a, M a ∧ G.adj a D'.w₁ := ⟨a, ha, aw⟩
                have h2 : ¬ S₀ D'.w₁ ∧ ∃ a, S₀ a ∧ G.adj a D'.w₁ := ⟨nrs, a, ha.1, aw⟩
                have hs : Sink D'.w₁ := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs]; omega
              · simp only [if_neg ex]; omega
            · simp only [wc, ww, if_false]
              by_cases hw : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w
              · obtain ⟨nmw, pw, a, ha, aw⟩ := hw; have hw' : ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w := ⟨nmw, pw, a, ha, aw⟩
                have nrs : ¬ S₀ w := fun h => nmw ⟨h, pw⟩
                have h2 : ¬ S₀ w ∧ ∃ a, S₀ a ∧ G.adj a w := ⟨nrs, a, ha.1, aw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wc ww
                simp only [if_pos hw', if_pos h2, if_neg ns, if_pos pw]; omega
              · simp only [if_neg hw]; omega
        omega
      have hsup_eq : total G.verts (fun v => if ¬ M v then sup v else 0) =
          (if ¬ M a₁' then 1 else 0) + (if ¬ M q₂ then 1 else 0) := by
        have h1 : total G.verts (fun v => if ¬ M v then sup v else 0) =
            total G.verts (fun v => (if v = a₁' then (if ¬ M a₁' then 1 else 0) else 0) +
              (if v = q₂ then (if ¬ M q₂ then 1 else 0) else 0)) :=
          total_congr fun v _ => by
            by_cases ea : v = a₁'; · subst v; simp [sup, single, ha1_nq2]
            by_cases eq : v = q₂; · subst v; simp [sup, single, ea]
            simp [sup, single, ea, eq]
        rw [h1, total_add, total_ite_eq G.nodup (G.complete a₁'), total_ite_eq G.nodup (G.complete q₂)]
      rw [hsup_eq] at hcut
      -- Prove `M q₂` and `M a₁'` (so `sup_out = 0`)!
      have hq2M : M q₂ := by
        apply Classical.byContradiction; intro nq2
        rw [if_pos nq2] at hcut
        have ha1M : M a₁' := Classical.byContradiction fun na1 => by rw [if_pos na1] at hcut; omega
        have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by omega
        have hM_nc : ∀ a, M a → ¬ G.adj a c' := fun a ma ac => by have e : ∃ a, M a ∧ G.adj a c' := ⟨a, ma, ac⟩; rw [if_pos e] at hcut; omega
        have hM_nw1 : ∀ a, M a → ¬ G.adj a D'.w₁ := fun a ma aw => by have e : ∃ a, M a ∧ G.adj a D'.w₁ := ⟨a, ma, aw⟩; rw [if_pos e] at hcut; omega
        let A₁ : V → Prop := Join G (fun v => M v ∧ V₁ v ∧ v ≠ D'.h₁) a₁'
        have nrA : ¬ A₁ r := fun j => (D'.O_ne_r_w (s1 r j.last.2.1).1.last).1 rfl
        obtain ⟨x, z, hx, nz, xz, zh1, _⟩ := cutless_of_two D'.conn A₁ D'.h₁ (D'.O_ne_r_w D'.O_h₁).1
          ⟨a₁', .refl ⟨ha1M, ha1V, ha1_nh1⟩⟩ nrA (fun _ _ => id)
        rcases e1 x z hx.last.2.1 xz with vz | zq1 | zw1
        · have nmz : ¬ M z := fun mz => nz (hx.tail xz ⟨mz, vz, zh1⟩)
          have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := z)
            ⟨nmz, .inl ⟨vz, zh1⟩, x, hx.last.1, xz⟩
          omega
        · subst z
          by_cases mq1 : M q₁
          · obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn cMid hq1 mq1 hcKm
              (fun h => h.2.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl))
            by_cases bc : b = c'; · exact hM_nc a ma (bc ▸ ab)
            have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b)
              ⟨nmb, .inr ⟨kb, bc⟩, a, ma, ab⟩
            omega
          · have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := q₁)
              ⟨mq1, .inr ⟨hq1, dq1c⟩, x, hx.last.1, xz⟩
            omega
        · exact hM_nw1 x hx.last.1 (zw1 ▸ xz)
      have nq2_f : ¬ ¬ M q₂ := fun h => h hq2M
      rw [if_neg nq2_f] at hcut
      have hM_mid_ex : 1 ≤ sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) +
          (if ∃ a, M a ∧ G.adj a c' then 1 else 0) := by
        obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn cMid hq2 hq2M hcKm
          (fun h => h.2.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl))
        by_cases bc : b = c'
        · have e : ∃ a, M a ∧ G.adj a c' := ⟨a, ma, bc ▸ ab⟩; rw [if_pos e]; omega
        · have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b)
            ⟨nmb, .inr ⟨kb, bc⟩, a, ma, ab⟩
          omega
      have ha1M : M a₁' := Classical.byContradiction fun na1 => by rw [if_pos na1] at hcut; omega
      have hM_nw1 : ∀ a, M a → ¬ G.adj a D'.w₁ := fun a ma aw => by have e : ∃ a, M a ∧ G.adj a D'.w₁ := ⟨a, ma, aw⟩; rw [if_pos e] at hcut; omega
      -- `M` exits `Pass ∪ {c'}` at a UNIQUE vertex `q* ∈ Km \ M`!
      have hM_ex_uniq : ∃ qs, Km qs ∧ ¬ M qs ∧ ∀ a b, M a → G.adj a b → (Pass b ∨ b = c') → ¬ M b → b = qs := by
        by_cases hc_hit : ∃ a, M a ∧ G.adj a c'
        · rw [if_pos hc_hit] at hcut
          have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by omega
          refine ⟨c', hcKm, fun h => h.2.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl), fun a b ma ab pb nmb => ?_⟩
          rcases pb with pb' | bc
          · exfalso; have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b) ⟨nmb, pb', a, ma, ab⟩; omega
          · exact bc
        · rw [if_neg hc_hit] at hcut hM_mid_ex
          have hsh1 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 1 := by omega
          obtain ⟨a, qs, ma, kq, nmq, aq⟩ := exists_shell_of_conn cMid hq2 hq2M hcKm
            (fun h => h.2.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl))
          have qsc : qs ≠ c' := fun e => hc_hit ⟨a, ma, e ▸ aq⟩
          refine ⟨qs, kq, nmq, fun x y mx xy py nmy => ?_⟩
          rcases py with py' | yc
          · apply Classical.byContradiction; intro yqs
            have d1 := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := qs)
              ⟨nmq, .inr ⟨kq, qsc⟩, a, ma, aq⟩
            have d2 := sites_drop (G := G) (p := fun w => (¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) ∧ w ≠ qs) (a := y)
              ⟨⟨nmy, py', x, mx, xy⟩, yqs⟩
            omega
          · exact absurd ⟨x, mx, yc ▸ xy⟩ hc_hit
      obtain ⟨qs, hqsK, nqsM, hM_ex⟩ := hM_ex_uniq
      -- Check `M q₁` (if `¬ M q₁`, then `q₁ = qs` separates `q₂` from `c'` in `Km`, contradicting `jq2c`!)
      let A₁ : V → Prop := Join G (fun v => M v ∧ V₁ v ∧ v ≠ D'.h₁) a₁'
      have hA1_hit_q1 : ∃ z, A₁ z ∧ G.adj z q₁ := by
        have nrA : ¬ A₁ r := fun j => (D'.O_ne_r_w (s1 r j.last.2.1).1.last).1 rfl
        obtain ⟨x, z, hx, nz, xz, zh1, _⟩ := cutless_of_two D'.conn A₁ D'.h₁ (D'.O_ne_r_w D'.O_h₁).1
          ⟨a₁', .refl ⟨ha1M, ha1V, ha1_nh1⟩⟩ nrA (fun _ _ => id)
        rcases e1 x z hx.last.2.1 xz with vz | zq1 | zw1
        · exfalso
          have nmz : ¬ M z := fun mz => nz (hx.tail xz ⟨mz, vz, zh1⟩)
          have zqs : z = qs := hM_ex x z hx.last.1 xz (.inl (.inl ⟨vz, zh1⟩)) nmz
          exact hqsK.2.2.1 (zqs ▸ vz)
        · exact ⟨x, hx, zq1 ▸ xz⟩
        · exact absurd (zw1 ▸ xz) (hM_nw1 x hx.last.1)
      obtain ⟨za, jza, zaq1⟩ := hA1_hit_q1
      have hq1M : M q₁ := Classical.byContradiction fun nq1 => by
        have q1qs : q₁ = qs := hM_ex za q₁ jza.last.1 zaq1 (.inl (.inr ⟨hq1, dq1c⟩)) nq1
        have hM_stay : ∀ v, Join G (fun v => Km v ∧ v ≠ q₁) q₂ v → M v := by
          intro v jv
          induction jv with
          | refl _ => exact hq2M
          | @tail x y jx xy hy ih =>
            apply Classical.byContradiction; intro nmy
            have yqs : y = qs := by
              by_cases yc : y = c'; · exact hM_ex x y ih xy (.inr yc) nmy
              exact hM_ex x y ih xy (.inl (.inr ⟨hy.1, yc⟩)) nmy
            exact hy.2 (yqs.trans q1qs.symm)
        exact (hM_stay c' jq2c).2.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl)
      let M_mid : V → Prop := fun v => M v ∧ Km v
      have hMmid_ex : ∀ x y, M_mid x → G.adj x y → Km y → ¬ M_mid y → y = qs := fun x y hx xy ky nmy => by
        have nmy' : ¬ M y := fun my => nmy ⟨my, ky⟩
        by_cases yc : y = c'; · exact hM_ex x y hx.1 xy (.inr yc) nmy'
        exact hM_ex x y hx.1 xy (.inl (.inr ⟨ky, yc⟩)) nmy'
      have hKnoM_conn : ∀ x y, (Km x ∧ ¬ M_mid x) → (Km y ∧ ¬ M_mid y) → Join G (fun v => Km v ∧ ¬ M_mid v) x y :=
        fun x y hx hy => comp_compl_of_shell_one cMid hMmid_ex hx.1 hx.2 hy.1 hy.2
      by_cases jq12 : Join G M_mid q₁ q₂
      · -- `Join M_mid q₁ q₂`: two deliveries.
        have hKout_c' : ∀ a b, (D'.K a ∧ ¬ R' a) → (D'.K b ∧ ¬ R' b) → Join G (fun v => D'.K v ∧ ¬ R' v) a b :=
          fun a b ha hb => comp_compl_of_shell_one D'.K_conn G'.exitK ha.1 ha.2 hb.1 hb.2
        obtain ⟨z₂, jz₂, z2q2⟩ := reach_unique_shell hKout_c' (M := V₂) (fun v hv => ⟨(s2 v hv).1, (s2 v hv).2.1⟩) h2'
          ⟨hq2.1, hq2.2.1⟩ hq2.2.2.2 fun x y hx xy ky nvy => by
            rcases e2 x y hx xy with vy | vq | vw
            · exact absurd vy nvy
            · exact vq
            · exact absurd vw (D'.O_ne_r_w ky.1.last).2.2.1
        have sA_q1 : Can G (onSet A₁ ⊞ single a₁' 2) (single q₁ 1) :=
          D'.send_one_from_comp (Join.in_comp jza (.refl ⟨ha1M, ha1V, ha1_nh1⟩)) zaq1 (fun j => hq1.2.2.1 j.last.2.1)
        have sM_z2 : Can G (onSet A₁ ⊞ single a₁' 2 ⊞ onSet M_mid) (single z₂ 1) :=
          (sA_q1.left (onSet M_mid)).trans
            ((D'.send_one_from_extra jq12 (G.symm z2q2) (fun h => h.2.2.2.2 jz₂.last)).more fun v => by simp only [addBoard]; omega)
        have w1 : Can G (onSet A₁ ⊞ single a₁' 2 ⊞ onSet M_mid ⊞ (onSet V₂ ⊞ D'.P₂)) (single r 1) :=
          (sM_z2.left (onSet V₂ ⊞ D'.P₂)).trans
            ((LeafFiveProof.full_win_with_extra D'.f₂ (c2 z₂ D'.h₂ jz₂.last h2')).more fun v => by simp only [addBoard]; omega)
        have hu_noM : Km u ∧ ¬ M_mid u := ⟨huM, fun hm => hM_nw1 u hm.1 huw1⟩
        have hc_noM : Km c' ∧ ¬ M_mid c' := ⟨hcKm, fun hm => hm.1.2.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl)⟩
        have sR_w1 : Can G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ onSet (fun v => Km v ∧ ¬ M_mid v)) (single D'.w₁ 1) :=
          ((hRc.left (onSet (fun v => Km v ∧ ¬ M_mid v))).trans
            ((D'.send_one_from_comp (hKnoM_conn c' u hc_noM hu_noM) huw1 (fun h => (D'.O_ne_r_w h.1.1.last).2.1 rfl)).more fun v => by
              simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
        have w2 : Can G (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2 ⊞ onSet (fun v => Km v ∧ ¬ M_mid v) ⊞
            (single b₁' 2 ⊞ single D'.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D'.f₁.door.1 sR_w1 (LeafFiveProof.can_half_door hb₁' D'.f₁.hw)
        exact D'.deliver_of_can w1 w2 fun v => by
          have hc := D'.cover v; have hkr := hcov_kr v; have hm := hcov_m v; have hp1 := hP₁' v
          have h1s : onSet A₁ v + single D'.h₁ 1 v ≤ onSet V₁ v := by
            by_cases e : v = D'.h₁; · subst v; have na : ¬ A₁ D'.h₁ := fun j => j.last.2.2 rfl; simp [onSet, single, na, h1']
            by_cases av : A₁ v; · simp [onSet, single, e, av, av.last.2.1]
            simp [onSet, single, e, av]
          have hms : onSet M_mid v + onSet (fun x => Km x ∧ ¬ M_mid x) v ≤ onSet Km v := by
            by_cases mv : M_mid v; · simp [onSet, mv, mv.2]
            by_cases k : Km v <;> simp [onSet, mv, k]
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      · -- `¬ Join M_mid q₁ q₂`: absorb `M₁ := Join M_mid q₁` into `V₁`, `M₂ := Join M_mid q₂` into `V₂` → `trio_B_eq_c` or `trio_B_eq_y`!
        let M₁ : V → Prop := Join G M_mid q₁
        let M₂ : V → Prop := Join G M_mid q₂
        have disjM12 : ∀ v, M₁ v → ¬ M₂ v := fun v a b => jq12 (a.trans b.symm)
        have hM1_ex : ∀ x y, M₁ x → G.adj x y → Km y → ¬ M₁ y → y = qs := fun x y hx xy ky nmy =>
          hMmid_ex x y hx.last xy ky fun my => nmy (hx.tail xy my)
        have hM2_ex : ∀ x y, M₂ x → G.adj x y → Km y → ¬ M₂ y → y = qs := fun x y hx xy ky nmy =>
          hMmid_ex x y hx.last xy ky fun my => nmy (hx.tail xy my)
        by_cases hM1_w2 : ∃ v, M₁ v ∧ G.adj v D'.w₂
        · obtain ⟨v, hv, vw2⟩ := hM1_w2
          have s1_w2 : Can G (onSet V₁ ⊞ D'.P₁ ⊞ onSet M₁) (single D'.w₂ 1) :=
            ((hV1_q1.left (onSet M₁)).trans
              ((D'.send_one_from_comp (Join.in_comp hv (.refl ⟨hq1M, hq1⟩)) vw2
                (fun j => (D'.O_ne_r_w j.last.2.1.last).2.2.1 rfl)).more fun x => by simp only [addBoard, M₁]; omega)).more fun x => by
                  simp only [addBoard]; omega
          have w1 : Can G (onSet V₁ ⊞ D'.P₁ ⊞ onSet M₁ ⊞ (single b₂' 2 ⊞ single D'.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D'.f₂.door.1 s1_w2 (LeafFiveProof.can_half_door hb₂' D'.f₂.hw)
          obtain ⟨z₂, jz₂, z2qs⟩ := reach_unique_shell cMid (M := M₂) (fun _ j => j.last.2) (.refl ⟨hq2M, hq2⟩) hqsK
            (fun j => nqsM j.last.1) hM2_ex
          have s2_qs : Can G (onSet (fun x => V₂ x ∧ x ≠ D'.h₂) ⊞ single a₂' 2 ⊞ onSet M₂) (single qs 1) :=
            (hS2_q2.left (onSet M₂)).trans
              ((D'.send_one_from_extra jz₂ z2qs (fun j => nqsM j.last.1)).more fun x => by simp only [addBoard]; omega)
          have w2 : Can G (onSet (fun x => V₂ x ∧ x ≠ D'.h₂) ⊞ single a₂' 2 ⊞ onSet M₂ ⊞
              onSet (fun x => Km x ∧ ¬ M₁ x ∧ ¬ M₂ x) ⊞ (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)) (single r 1) := by
            by_cases qsc : qs = c'
            · subst qs
              refine (((s2_qs.left (single c' 1)).left (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)).trans
                (hRc2.more fun x => by by_cases e : x = c' <;> simp [addBoard, single, e] <;> omega)).more fun x => ?_
              have hc1 : single c' 1 x ≤ onSet (fun y => Km y ∧ ¬ M₁ y ∧ ¬ M₂ y) x := by
                by_cases e : x = c'
                · subst x; simp [onSet, single, hcKm, show ¬ M₁ c' from fun j => nqsM j.last.1, show ¬ M₂ c' from fun j => nqsM j.last.1]
                · simp [single, e]
              simp only [addBoard]; omega
            · have hno12_conn : Join G (fun x => Km x ∧ ¬ M₁ x ∧ ¬ M₂ x) qs c' :=
                (hKnoM_conn qs c' ⟨hqsK, fun h => nqsM h.1⟩ ⟨hcKm, fun h => h.1.2.elim (fun x => (s1 _ x.1).2.2.2 rfl) (fun x => x.2 rfl)⟩).mono
                  fun _ h => ⟨h.1, fun m1 => h.2 m1.last, fun m2 => h.2 m2.last⟩
              obtain ⟨p, jp, pc⟩ := hno12_conn.hit_first qsc
              have jp' : Join G (fun x => Km x ∧ ¬ M₁ x ∧ ¬ M₂ x ∧ x ≠ c') qs p := jp.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
              have s_c : Can G (onSet (fun x => V₂ x ∧ x ≠ D'.h₂) ⊞ single a₂' 2 ⊞ onSet M₂ ⊞
                  onSet (fun x => Km x ∧ ¬ M₁ x ∧ ¬ M₂ x ∧ x ≠ c')) (single c' 1) :=
                (s2_qs.left (onSet (fun x => Km x ∧ ¬ M₁ x ∧ ¬ M₂ x ∧ x ≠ c'))).trans
                  ((D'.send_one_from_extra jp' pc (fun h => h.2.2.2 rfl)).more fun x => by simp only [addBoard]; omega)
              refine (((s_c.left (single c' 1)).left (onSet R' ⊞ single D'.x₃ 2 ⊞ single D'.x₄ 2)).trans
                (hRc2.more fun x => by by_cases e : x = c' <;> simp [addBoard, single, e] <;> omega)).more fun x => ?_
              have hc1 : onSet (fun y => Km y ∧ ¬ M₁ y ∧ ¬ M₂ y ∧ y ≠ c') x + single c' 1 x ≤
                  onSet (fun y => Km y ∧ ¬ M₁ y ∧ ¬ M₂ y) x := by
                by_cases e : x = c'
                · subst x
                  have ncM : ¬ M c' := fun h => h.2.elim (fun y => (s1 _ y.1).2.2.2 rfl) (fun y => y.2 rfl)
                  simp [onSet, single, hcKm, show ¬ M₁ c' from fun j => ncM j.last.1, show ¬ M₂ c' from fun j => ncM j.last.1]
                · by_cases k : Km x ∧ ¬ M₁ x ∧ ¬ M₂ x <;> simp [onSet, single, e, k]
              simp only [addBoard]; omega
          exact D'.deliver_of_can w1 w2 fun x => by
            have hc := D'.cover x; have hkr := hcov_kr x; have hm := hcov_m x; have hp2 := hP₂' x
            have hsp2 : onSet (fun y => V₂ y ∧ y ≠ D'.h₂) x + single D'.h₂ 1 x ≤ onSet V₂ x := by
              by_cases e : x = D'.h₂; · subst x; simp [onSet, single, h2']
              by_cases v2 : V₂ x <;> simp [onSet, single, e, v2]
            have hms : onSet M₁ x + onSet M₂ x + onSet (fun y => Km y ∧ ¬ M₁ y ∧ ¬ M₂ y) x ≤ onSet Km x := by
              by_cases m1 : M₁ x; · simp [onSet, m1, disjM12 x m1, m1.last.2]
              by_cases m2 : M₂ x; · simp [onSet, m1, m2, m2.last.2]
              by_cases k : Km x <;> simp [onSet, m1, m2, k]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · -- `M₁ ≁ w₂` AND `M₁, M₂ ≁ w₁`! Build `V₁' := V₁ ∪ M₁`, `V₂' := V₂ ∪ M₂`!
          let V₁' : V → Prop := fun v => V₁ v ∨ M₁ v
          let V₂' : V → Prop := fun v => V₂ v ∨ M₂ v
          have hKout_c' : ∀ a b, (D'.K a ∧ ¬ R' a) → (D'.K b ∧ ¬ R' b) → Join G (fun v => D'.K v ∧ ¬ R' v) a b :=
            fun a b ha hb => comp_compl_of_shell_one D'.K_conn G'.exitK ha.1 ha.2 hb.1 hb.2
          obtain ⟨z₁, jz₁, z1q1⟩ := reach_unique_shell hKout_c' (M := V₁) (fun v hv => ⟨(s1 v hv).1, (s1 v hv).2.1⟩) h1'
            ⟨hq1.1, hq1.2.1⟩ hq1.2.2.1 fun x y hx xy ky nvy => by
              rcases e1 x y hx xy with vy | vq | vw
              · exact absurd vy nvy
              · exact vq
              · exact absurd vw (D'.O_ne_r_w ky.1.last).2.1
          obtain ⟨z₂, jz₂, z2q2⟩ := reach_unique_shell hKout_c' (M := V₂) (fun v hv => ⟨(s2 v hv).1, (s2 v hv).2.1⟩) h2'
            ⟨hq2.1, hq2.2.1⟩ hq2.2.2.2 fun x y hx xy ky nvy => by
              rcases e2 x y hx xy with vy | vq | vw
              · exact absurd vy nvy
              · exact vq
              · exact absurd vw (D'.O_ne_r_w ky.1.last).2.2.1
          have conn1' : ∀ a b, V₁' a → V₁' b → Join G V₁' a b := by
            have to_q1 : ∀ v, V₁' v → Join G V₁' v q₁ := fun v hv => by
              rcases hv with v1 | m1
              · exact ((c1 v z₁ v1 jz₁.last).mono fun _ h => .inl h).tail z1q1 (.inr (.refl ⟨hq1M, hq1⟩))
              · exact (Join.in_comp m1.symm m1).mono fun _ h => .inr h
            exact fun a b ha hb => (to_q1 a ha).trans (to_q1 b hb).symm
          have conn2' : ∀ a b, V₂' a → V₂' b → Join G V₂' a b := by
            have to_q2 : ∀ v, V₂' v → Join G V₂' v q₂ := fun v hv => by
              rcases hv with v2 | m2
              · exact ((c2 v z₂ v2 jz₂.last).mono fun _ h => .inl h).tail z2q2 (.inr (.refl ⟨hq2M, hq2⟩))
              · exact (Join.in_comp m2.symm m2).mono fun _ h => .inr h
            exact fun a b ha hb => (to_q2 a ha).trans (to_q2 b hb).symm
          have ex1' : ∀ x y, V₁' x → G.adj x y → V₁' y ∨ y = qs ∨ y = D'.w₁ := fun x y hx xy => by
            rcases hx with u1 | m1
            · rcases e1 x y u1 xy with v1 | vq | vw
              · exact .inl (.inl v1)
              · exact .inl (.inr (vq ▸ .refl ⟨hq1M, hq1⟩))
              · exact .inr (.inr vw)
            · by_cases oy : D'.O y
              · have ky : D'.K y := m1.last.2.1.tail xy oy
                by_cases ry : R' y
                · exact absurd (G'.exitK y x ry (G.symm xy) m1.last.2.1 m1.last.2.2.1)
                    (fun e => m1.last.1.2.elim (fun a => (s1 _ a.1).2.2.2 (e ▸ rfl)) (fun a => a.2 e))
                by_cases v1 : V₁ y; · exact .inl (.inl v1)
                by_cases v2 : V₂ y
                · rcases e2 y x v2 (G.symm xy) with u2 | uq2 | uw2
                  · exact absurd u2 m1.last.2.2.2.2
                  · exact absurd (uq2 ▸ m1) (fun j => jq12 j)
                  · exact absurd uw2 (D'.O_ne_r_w m1.last.2.1.last).2.2.1
                by_cases m1y : M₁ y; · exact .inl (.inr m1y)
                exact .inr (.inl (hM1_ex x y m1 xy ⟨ky, ry, v1, v2⟩ m1y))
              · have cz : C y = 0 := (D'.not_O_iff_zero y).1 oy
                rcases D'.only_zero y cz with rfl | rfl | rfl | rfl | rfl
                · exact absurd xy (hnr x m1.last.2.1 m1.last.2.2.1)
                · exact .inr (.inr rfl)
                · exact absurd ⟨x, m1, xy⟩ hM1_w2
                · exact absurd xy (hnw3 x m1.last.2.1 m1.last.2.2.1)
                · exact absurd xy (hnw4 x m1.last.2.1 m1.last.2.2.1)
          have ex2' : ∀ x y, V₂' x → G.adj x y → V₂' y ∨ y = qs ∨ y = D'.w₂ := fun x y hx xy => by
            rcases hx with u2 | m2
            · rcases e2 x y u2 xy with v2 | vq | vw
              · exact .inl (.inl v2)
              · exact .inl (.inr (vq ▸ .refl ⟨hq2M, hq2⟩))
              · exact .inr (.inr vw)
            · by_cases oy : D'.O y
              · have ky : D'.K y := m2.last.2.1.tail xy oy
                by_cases ry : R' y
                · exact absurd (G'.exitK y x ry (G.symm xy) m2.last.2.1 m2.last.2.2.1)
                    (fun e => m2.last.1.2.elim (fun a => (s1 _ a.1).2.2.2 (e ▸ rfl)) (fun a => a.2 e))
                by_cases v2 : V₂ y; · exact .inl (.inl v2)
                by_cases v1 : V₁ y
                · rcases e1 y x v1 (G.symm xy) with u1 | uq1 | uw1
                  · exact absurd u1 m2.last.2.2.2.1
                  · exact absurd (uq1 ▸ m2) (fun j => jq12 j.symm)
                  · exact absurd uw1 (D'.O_ne_r_w m2.last.2.1.last).2.1
                by_cases m2y : M₂ y; · exact .inl (.inr m2y)
                exact .inr (.inl (hM2_ex x y m2 xy ⟨ky, ry, v1, v2⟩ m2y))
              · have cz : C y = 0 := (D'.not_O_iff_zero y).1 oy
                rcases D'.only_zero y cz with rfl | rfl | rfl | rfl | rfl
                · exact absurd xy (hnr x m2.last.2.1 m2.last.2.2.1)
                · exact absurd xy (hM_nw1 x m2.last.1)
                · exact .inr (.inr rfl)
                · exact absurd xy (hnw3 x m2.last.2.1 m2.last.2.2.1)
                · exact absurd xy (hnw4 x m2.last.2.1 m2.last.2.2.1)
          have sub1' : ∀ v, V₁' v → D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₂ ∧ v ≠ c' := fun v hv =>
            hv.elim (s1 v) fun j => ⟨j.last.2.1, j.last.2.2.1, fun e => j.last.2.2.2.2 (e ▸ h2'),
              fun e => j.last.1.2.elim (fun a => (s1 _ a.1).2.2.2 (e ▸ rfl)) (fun a => a.2 e)⟩
          have sub2' : ∀ v, V₂' v → D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₁ ∧ v ≠ c' := fun v hv =>
            hv.elim (s2 v) fun j => ⟨j.last.2.1, j.last.2.2.1, fun e => j.last.2.2.2.1 (e ▸ h1'),
              fun e => j.last.1.2.elim (fun a => (s1 _ a.1).2.2.2 (e ▸ rfl)) (fun a => a.2 e)⟩
          by_cases qsc : qs = c'
          · subst qs
            exact D'.trio_B_eq_c j12' jh₃' jh₄' G' dc1 dc2 p1c p2c hRc hRc2 h3 h4 hnr hnw3 hnw4
              sub1' conn1' (.inl h1') (fun v hv => .inl (sp1 v hv)) ex1'
          · have hno12_conn : ∀ a b, (Km a ∧ ¬ M₁ a ∧ ¬ M₂ a) → (Km b ∧ ¬ M₁ b ∧ ¬ M₂ b) →
                Join G (fun v => Km v ∧ ¬ M₁ v ∧ ¬ M₂ v) a b := fun a b ha hb =>
              (comp_compl_of_shell_one (fun x y hx hy => comp_compl_of_shell_one cMid hM1_ex hx.1 hx.2 hy.1 hy.2)
                (fun x y hx xy ky ny => hM2_ex x y hx xy ky.1 ny) ⟨ha.1, ha.2.1⟩ ha.2.2 ⟨hb.1, hb.2.1⟩ hb.2.2).mono
                fun _ h => ⟨h.1.1, h.1.2, h.2⟩
            exact D'.trio_B_eq_y j12' jh₃' jh₄' G' dc1 dc2 qsc p1c p2c hRc hRc2 h3 h4 hnr hnw3 hnw4
              sub1' sub2' (fun v a b => a.elim (fun u1 => b.elim (d12 v u1) (fun j => j.last.2.2.2.1 u1))
                (fun m1 => b.elim (fun u2 => m1.last.2.2.2.2 u2) (disjM12 v m1)))
              conn1' conn2' (.inl h1') (.inl h2') (fun v hv => .inl (sp1 v hv)) (fun v hv => .inl (sp2 v hv))
              ⟨hqsK.1, hqsK.2.1, fun h => h.elim hqsK.2.2.1 (fun j => nqsM j.last.1), fun h => h.elim hqsK.2.2.2 (fun j => nqsM j.last.1)⟩
              ex1' ex2' (fun a b ha hb => (hno12_conn a b
                ⟨⟨ha.1, ha.2.1, fun h => ha.2.2.1 (.inl h), fun h => ha.2.2.2 (.inl h)⟩, fun m => ha.2.2.1 (.inr m), fun m => ha.2.2.2 (.inr m)⟩
                ⟨⟨hb.1, hb.2.1, fun h => hb.2.2.1 (.inl h), fun h => hb.2.2.2 (.inl h)⟩, fun m => hb.2.2.1 (.inr m), fun m => hb.2.2.2 (.inr m)⟩).mono
                fun _ h => ⟨h.1.1, h.1.2.1, fun hv => hv.elim h.1.2.2.1 h.2.1, fun hv => hv.elim h.1.2.2.2 h.2.2⟩)
  by_cases mw1 : ∃ u, K_mid u ∧ G.adj u D.w₁
  · exact clear_mid_w_dist D j12 jh₃ jh₄ R U₁ U₂ c y₁ y₂ Gcut dch1 dch2 dy12 dy1c dy2c hp1c hp2c
      hR_to_c hR_c2_win hno3_1 hno4_1 hK_nr hK_nw3 hK_nw4 sub1 sub2 disj12 conn1 conn2 hh1 hh2 sP1 sP2 hy1 hy2 ex1 ex2 connMid
      j2c hU1_y1 hU2_y2 ⟨a₂, b₂, ha₂, hb₂, hP₂, hS2_y2⟩ mw1
  by_cases mw2 : ∃ u, K_mid u ∧ G.adj u D.w₂
  · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
    have Gcut' : D.swap12.GoodCut6A R c :=
      ⟨fun v rv => (hKeq v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq c).2 Gcut.cK, Gcut.nc,
       fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
    exact clear_mid_w_dist D.swap12 ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄)
      R U₂ U₁ c y₂ y₁ Gcut' dch2 dch1 dy12.symm dy2c dy1c hp2c hp1c
      hR_to_c hR_c2_win hno3_1 hno4_1 (fun u ku => hK_nr u ((hKeq u).1 ku))
      (fun u ku => hK_nw3 u ((hKeq u).1 ku)) (fun u ku => hK_nw4 u ((hKeq u).1 ku))
      (fun v hv => ⟨(hKeq v).2 (sub2 v hv).1, (sub2 v hv).2⟩) (fun v hv => ⟨(hKeq v).2 (sub1 v hv).1, (sub1 v hv).2⟩)
      (fun v a b => disj12 v b a) conn2 conn1 hh2 hh1 sP2 sP1
      ⟨(hKeq y₂).2 hy2.1, hy2.2.1, hy2.2.2.2, hy2.2.2.1⟩ ⟨(hKeq y₁).2 hy1.1, hy1.2.1, hy1.2.2.2, hy1.2.2.1⟩ ex2 ex1
      (fun a b ha hb => (connMid a b ⟨(hKeq a).1 ha.1, ha.2.1, ha.2.2.2, ha.2.2.1⟩
        ⟨(hKeq b).1 hb.1, hb.2.1, hb.2.2.2, hb.2.2.1⟩).mono fun _ h => ⟨(hKeq _).2 h.1, h.2.1, h.2.2.2, h.2.2.1⟩)
      (j1c.mono fun _ h => ⟨⟨(hKeq _).2 h.1.1, h.1.2.1, h.1.2.2.2, h.1.2.2.1⟩, h.2⟩)
      hU2_y2 hU1_y1 ⟨a₁, b₁, ha₁, hb₁, hP₁, hS1_y1⟩
      (by obtain ⟨u, hu, uw⟩ := mw2; exact ⟨u, ⟨(hKeq u).2 hu.1, hu.2.1, hu.2.2.2, hu.2.2.1⟩, uw⟩)
  -- Call `three_distinct_cuts_contradiction` on `D.subGraph`!
  exfalso
  have wr := D.w_ne_r
  let rS : {v // D.S v} := ⟨r, D.S_r⟩
  let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩
  let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
  let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩
  let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
  let y1S : {v // D.S v} := ⟨y₁, .inl hy1.1⟩
  let y2S : {v // D.S v} := ⟨y₂, .inl hy2.1⟩
  let cS : {v // D.S v} := ⟨c, .inl Gcut.cK⟩
  let P2S : Board {v // D.S v} := fun x => D.P₂ x.1
  let P34S : Board {v // D.S v} := fun x => single D.x₃ 2 x.1 + single D.x₄ 2 x.1
  have dne : ∀ {x y : {v // D.S v}}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Subtype.val e)
  have hP2_mass : mass D.subGraph P2S = 4 := by
    have h1 := D.subGraph_mass (f := D.P₂) fun v nsv =>
      Classical.byContradiction fun h => nsv (.inl (D.sP₂_K j12 v (by omega)))
    exact h1.trans D.f₂.four
  have hP34_mass : mass D.subGraph P34S = 4 := by
    have h1 := D.subGraph_mass (f := fun v => single D.x₃ 2 v + single D.x₄ 2 v) fun v nsv => by
      have nx3 : v ≠ D.x₃ := fun e => nsv (.inl (e ▸ Gcut.sub D.x₃ Gcut.x3))
      have nx4 : v ≠ D.x₄ := fun e => nsv (.inl (e ▸ Gcut.sub D.x₄ Gcut.x4))
      simp [single, nx3, nx4]
    have h2 : total G.verts (fun v => single D.x₃ 2 v + single D.x₄ 2 v) = 4 := by
      rw [total_add]; have m3 : total G.verts (single D.x₃ 2) = 2 := mass_single (G := G) D.x₃ 2
      have m4 : total G.verts (single D.x₄ 2) = 2 := mass_single (G := G) D.x₄ 2; omega
    exact h1.trans h2
  have hno2_1 : ¬ Delivers D.subGraph (onSet (fun x => U₂ x.1) ⊞ P2S ⊞ single y2S 1) w1S 2 := by
    let B₀ : Board {v // D.S v} := onSet (fun x => U₂ x.1) ⊞ P2S ⊞ single y2S 1
    let fw : {v // D.S v} → Nat → Nat := fun x n =>
      if U₂ x.1 then n / 2 else if x = y2S then n else if x = w2S then 0 else if x = w1S then 4 * n else 2 * n
    let Phi : Board {v // D.S v} → Nat := fun B => total D.subGraph.verts (fun x => fw x (B x))
    have hinv : ∀ B, Reach D.subGraph B₀ B → B w2S ≤ 1 ∧ Phi B ≤ 3 := by
      intro B hr
      induction hr with
      | refl =>
        have hbw2 : B₀ w2S ≤ 1 := by
          have nw2 : ¬ U₂ D.w₂ := fun h => (D.O_ne_r_w (sub2 _ h).1.last).2.2.1 rfl
          have hpz : D.P₂ D.w₂ = 0 := Classical.byContradiction fun h => nw2 (sP2 D.w₂ (by omega))
          have ny : w2S ≠ y2S := dne (D.O_ne_r_w hy2.1.last).2.2.1.symm
          simp [B₀, addBoard, onSet, P2S, single, nw2, hpz, ny, w2S]
        have hP2_half : total D.subGraph.verts (fun x => P2S x / 2) = 2 := by
          have h2 : total D.subGraph.verts (fun x => P2S x / 2 + P2S x / 2) = total D.subGraph.verts P2S :=
            total_congr fun x _ => by have := D.f₂.even x.1; dsimp only [P2S]; omega
          rw [total_add] at h2; unfold mass at hP2_mass; omega
        have hphi0 : Phi B₀ = 3 := by
          have hcon : total D.subGraph.verts (fun x => fw x (B₀ x)) =
              total D.subGraph.verts (fun x => P2S x / 2 + if x = y2S then 1 else 0) :=
            total_congr fun x _ => by
              by_cases u2 : U₂ x.1
              · have xy : x ≠ y2S := fun e => hy2.2.2.2 (by have hv : x.1 = y₂ := congrArg Subtype.val e; exact hv ▸ u2)
                have ev := D.f₂.even x.1
                simp only [fw, if_pos u2, B₀, addBoard, onSet, P2S, single, if_neg xy, Nat.add_zero]; omega
              · have hpz : D.P₂ x.1 = 0 := Classical.byContradiction fun h => u2 (sP2 x.1 (by omega))
                by_cases xy : x = y2S
                · subst x; simp [fw, u2, B₀, addBoard, onSet, P2S, single, hpz]
                · by_cases xw2 : x = w2S
                  · subst x; simp [fw, u2, xy, B₀, addBoard, onSet, P2S, single, hpz]
                  · by_cases xw1 : x = w1S
                    · subst x; simp [fw, u2, xy, xw2, B₀, addBoard, onSet, P2S, single, hpz]
                    · simp [fw, u2, xy, xw2, xw1, B₀, addBoard, onSet, P2S, single, hpz]
          dsimp only [Phi]; rw [hcon, total_add, hP2_half, total_ite_eq D.subGraph.nodup (D.subGraph.complete y2S)]
        exact ⟨hbw2, by omega⟩
      | @tail B₁ B₂ hr₁ hst ih =>
        obtain ⟨u, v, huv, hu2, hbu, hbv, hrest⟩ := hst
        have uv : u ≠ v := fun e => D.subGraph.irrefl _ (e ▸ huv)
        have hB2_eq : B₂ = hop B₁ u v := funext fun x => by
          by_cases xu : x = u; · subst x; simp [hop]; omega
          by_cases xv : x = v; · subst x; simp [hop, xu, hbv]
          simp [hop, xu, xv, hrest x xu xv]
        subst hB2_eq
        have hstep : Phi (hop B₁ u v) + fw u (B₁ u) + fw v (B₁ v) =
            Phi B₁ + fw u (B₁ u - 2) + fw v (B₁ v + 1) := by
          have h1 : ∀ (xs : List {v // D.S v}) (p q : {v // D.S v} → Nat) (a b : {v // D.S v}),
              xs.Nodup → a ∈ xs → b ∈ xs → a ≠ b → (∀ x, x ∈ xs → x ≠ a → x ≠ b → p x = q x) →
              total xs p + q a + q b = total xs q + p a + p b := by
            intro xs
            induction xs with
            | nil => intro _ _ _ _ _ ha; simp at ha
            | cons d xs ihl =>
              intro p q a b nd ha hb ab heq
              rw [List.nodup_cons] at nd; simp only [total]
              have aux : ∀ (ys : List {v // D.S v}) (z : {v // D.S v}), ys.Nodup → z ∈ ys →
                  (∀ x, x ∈ ys → x ≠ z → p x = q x) → total ys p + q z = total ys q + p z := by
                intro ys z
                induction ys with
                | nil => intro _ h; simp at h
                | cons e ys ihy =>
                  intro ndy hzy hpy; rw [List.nodup_cons] at ndy; simp only [total]
                  by_cases ez : e = z
                  · subst ez
                    have hr' : total ys p = total ys q := total_congr fun x hx =>
                      hpy x (List.mem_cons_of_mem _ hx) (fun eq => ndy.1 (eq ▸ hx))
                    omega
                  · have hzy' : z ∈ ys := (List.mem_cons.1 hzy).resolve_left (Ne.symm ez)
                    have := hpy e (List.mem_cons_self ..) ez
                    have := ihy ndy.2 hzy' fun x hx xz => hpy x (List.mem_cons_of_mem _ hx) xz
                    omega
              by_cases da : d = a
              · subst da
                have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left ab.symm
                have := aux xs b nd.2 hb' fun x hx xb => heq x (List.mem_cons_of_mem _ hx) (fun eq => nd.1 (eq ▸ hx)) xb
                omega
              · by_cases db : d = b
                · subst db
                  have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left ab
                  have := aux xs a nd.2 ha' fun x hx xa => heq x (List.mem_cons_of_mem _ hx) xa (fun eq => nd.1 (eq ▸ hx))
                  omega
                · have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left (Ne.symm da)
                  have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left (Ne.symm db)
                  have := heq d (List.mem_cons_self ..) da db
                  have := ihl p q a b nd.2 ha' hb' ab fun x hx xa xb => heq x (List.mem_cons_of_mem _ hx) xa xb
                  omega
          have h := h1 D.subGraph.verts (fun x => fw x (hop B₁ u v x)) (fun x => fw x (B₁ x)) u v
            D.subGraph.nodup (D.subGraph.complete u) (D.subGraph.complete v) uv fun x _ xu xv => by simp [hop, xu, xv]
          have hu' : hop B₁ u v u = B₁ u - 2 := by simp [hop]
          have hv' : hop B₁ u v v = B₁ v + 1 := by simp [hop, uv.symm]
          rw [hu', hv'] at h; exact h
        have hu_nw2 : u ≠ w2S := fun e => by subst u; omega
        have hphi' : Phi (hop B₁ u v) ≤ 3 := by
          by_cases uu2 : U₂ u.1
          · have hd : fw u (B₁ u - 2) + 1 = fw u (B₁ u) := by simp [fw, uu2]; omega
            have hg : fw v (B₁ v + 1) ≤ fw v (B₁ v) + 1 := by
              rcases ex2 u.1 v.1 uu2 huv with vu2 | vy2 | vw2
              · simp [fw, vu2]; omega
              · have vy : v = y2S := Subtype.ext vy2
                subst v; have nyu : ¬ U₂ y2S.1 := hy2.2.2.2; simp [fw, nyu]
              · have vw : v = w2S := Subtype.ext vw2
                subst v; have nw2 : ¬ U₂ w2S.1 := fun h => (D.O_ne_r_w (sub2 _ h).1.last).2.2.1 rfl
                have ny : w2S ≠ y2S := dne (D.O_ne_r_w hy2.1.last).2.2.1.symm
                simp [fw, nw2, ny]
            omega
          · by_cases uy : u = y2S
            · subst u
              have hd : fw y2S (B₁ y2S - 2) + 2 = fw y2S (B₁ y2S) := by simp [fw, uu2]; omega
              have hvw1 : v ≠ w1S := fun e => by subst v; exact mw1 ⟨y₂, hy2, huv⟩
              have hg : fw v (B₁ v + 1) ≤ fw v (B₁ v) + 2 := by
                by_cases vu2 : U₂ v.1; · simp [fw, vu2]; omega
                by_cases vy : v = y2S; · subst v; simp [fw, vu2]
                by_cases vw2 : v = w2S; · subst v; simp [fw, vu2, vy]
                simp [fw, vu2, vy, vw2, hvw1]; omega
              omega
            · have hu_nw1 : u ≠ w1S := fun e => by
                subst u
                have hle := le_total_of_mem (f := fun x => fw x (B₁ x)) (D.subGraph.complete w1S)
                have nw1 : ¬ U₂ w1S.1 := fun h => (D.O_ne_r_w (sub2 _ h).1.last).2.1 rfl
                have ny1 : w1S ≠ y2S := dne (D.O_ne_r_w hy2.1.last).2.1.symm
                have nw12 : w1S ≠ w2S := dne D.dw₁₂
                have hfw1 : fw w1S (B₁ w1S) = 4 * B₁ w1S := by simp [fw, nw1, ny1, nw12]
                dsimp only [Phi] at ih; omega
              have hd : fw u (B₁ u - 2) + 4 = fw u (B₁ u) := by simp [fw, uu2, uy, hu_nw2, hu_nw1]; omega
              have hg : fw v (B₁ v + 1) ≤ fw v (B₁ v) + 4 := by
                by_cases vu2 : U₂ v.1; · simp only [fw, if_pos vu2]; omega
                by_cases vy : v = y2S; · simp only [fw, if_neg vu2, if_pos vy]; omega
                by_cases vw2 : v = w2S; · simp only [fw, if_neg vu2, if_neg vy, if_pos vw2]; omega
                by_cases vw1 : v = w1S
                · simp only [fw, if_neg vu2, if_neg vy, if_neg vw2, if_pos vw1]; omega
                · simp only [fw, if_neg vu2, if_neg vy, if_neg vw2, if_neg vw1]; omega
              omega
        have hbw2' : hop B₁ u v w2S ≤ 1 := Classical.byContradiction fun h => by
          have hsub : Delivers D.subGraph B₀ w2S 2 := ⟨hop B₁ u v, .tail hr₁ (hop_step huv hu2), by omega⟩
          exact hdel2_y (D.subGraph_delivers (fun x => by simp only [B₀, addBoard, onSet, P2S, D.single_sub_eq, y2S]; omega) hsub)
        exact ⟨hbw2', hphi'⟩
    intro ⟨B, hr, hbw⟩
    have h1 := (hinv B hr).2
    have hle := le_total_of_mem (f := fun x => fw x (B x)) (D.subGraph.complete w1S)
    have nw1 : ¬ U₂ w1S.1 := fun h => (D.O_ne_r_w (sub2 _ h).1.last).2.1 rfl
    have ny1 : w1S ≠ y2S := dne (D.O_ne_r_w hy2.1.last).2.1.symm
    have nw12 : w1S ≠ w2S := dne D.dw₁₂
    have hfw1 : fw w1S (B w1S) = 4 * B w1S := by simp [fw, nw1, ny1, nw12]
    dsimp only [Phi] at h1; omega
  refine three_distinct_cuts_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
    (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (y₁ := y1S) (y₂ := y2S) (c := cS)
    (K₁ := fun x => U₁ x.1) (K₂ := fun x => U₂ x.1) (R := fun x => R x.1) (P₂ := P2S) (P₃ := P34S)
    (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
    (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne dy12) (dne dy1c) (dne dy2c)
    (fun x hx => have h := D.O_ne_r_w (sub1 x.1 hx).1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x hx => have h := D.O_ne_r_w (sub2 x.1 hx).1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x hx => have h := D.O_ne_r_w (Gcut.sub x.1 hx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (have h := D.O_ne_r_w hy1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hy1.2.2.1, hy1.2.2.2, hy1.2.1⟩)
    (have h := D.O_ne_r_w hy2.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hy2.2.2.1, hy2.2.2.2, hy2.2.1⟩)
    (have h := D.O_ne_r_w Gcut.cK.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2,
      fun u => (sub1 _ u).2.2.2 rfl, fun u => (sub2 _ u).2.2.2 rfl, Gcut.nc⟩)
    (fun x => disj12 x.1) (fun x u1 rx => (sub1 x.1 u1).2.1 rx) (fun x u2 rx => (sub2 x.1 u2).2.1 rx)
    (fun u v hu uv => by
      rcases ex1 u.1 v.1 hu uv with h | h | h
      · exact .inl h
      · exact .inr (.inl (Subtype.ext h))
      · exact .inr (.inr (.inl (Subtype.ext h))))
    (fun u v hu uv => by
      rcases ex2 u.1 v.1 hu uv with h | h | h
      · exact .inl h
      · exact .inr (.inl (Subtype.ext h))
      · exact .inr (.inr (.inr (Subtype.ext h))))
    (fun u v hu uv => by
      rcases Gcut.ex_all D u.1 v.1 hu uv with rv | vc | vw3 | vw4
      · exact .inl rv
      · exact .inr (.inl (Subtype.ext vc))
      · exact .inr (.inr (.inl (Subtype.ext vw3)))
      · exact .inr (.inr (.inr (Subtype.ext vw4))))
    (fun u v nr1 nw1 nw2 nw3 nw4 nu1 nu2 nru uv => by
      have ku : D.K u.1 := D.sub_eq_K nr1 nw1 nw2 nw3 nw4
      have uMid : K_mid u.1 := ⟨ku, nru, nu1, nu2⟩
      have uvG : G.adj u.1 v.1 := uv
      exact .inl ⟨fun e => hK_nr u.1 ku nru (by rw [congrArg Subtype.val e] at uvG; exact uvG),
        fun e => mw1 ⟨u.1, uMid, by rw [congrArg Subtype.val e] at uvG; exact uvG⟩,
        fun e => mw2 ⟨u.1, uMid, by rw [congrArg Subtype.val e] at uvG; exact uvG⟩,
        fun e => hK_nw3 u.1 ku nru (by rw [congrArg Subtype.val e] at uvG; exact uvG),
        fun e => hK_nw4 u.1 ku nru (by rw [congrArg Subtype.val e] at uvG; exact uvG)⟩)
    (fun x hx => sP2 x.1 hx) hP2_mass (fun x => D.f₂.even x.1)
    (fun x hx => by
      by_cases e1 : x.1 = D.x₃; · exact e1 ▸ Gcut.x3
      by_cases e2 : x.1 = D.x₄; · exact e2 ▸ Gcut.x4
      simp [P34S, single, e1, e2] at hx)
    hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
    hno2_1
    (fun hdel => hdel2_y (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P2S, D.single_sub_eq, y2S]; omega) hdel))
    (fun hdel => hno3_1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hdel))
    (fun hdel => hno4_1 (D.subGraph_delivers (fun x => by simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hdel))

/-- **Subcase B of `case_c_generic` (`c ∉ {h₁, h₂, h₃, h₄}`):**
    If `R ⊞ P₃₄ ⊞ single c 2` delivers `2` to `w₃` or `w₄`, then `Delivers G C r 2`! -/
theorem case_c_generic_subcaseB (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c)
    (hmax : ∀ R' c', D.GoodCut6A R' c' → sites G R' ≤ sites G R)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂) (dch3 : c ≠ D.h₃) (dch4 : c ≠ D.h₄)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2))
    (hR_c2_del : Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₃ 2 ∨
      Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₄ 2) :
    Delivers G C r 2 := by
  classical
  have hR_c2_win : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) (single r 1) :=
    hR_c2_del.elim (fun h => (Can.deliver.2 h).trans (Can.move D.door₃.1))
      (fun h => (Can.deliver.2 h).trans (Can.move D.door₄.1))
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  -- Clear `1 ≤ P₁ c` and `1 ≤ P₂ c` in 5 lines each!
  by_cases hp1c : 1 ≤ D.P₁ c
  · have hP1s : ∃ b', G.adj b' D.h₁ ∧ ∀ v, single c 2 v + single b' 2 v ≤ D.P₁ v := by
      by_cases e1 : c = a₁; · exact ⟨b₁, hb₁, fun v => by have := hP₁ v; subst e1; omega⟩
      by_cases e2 : c = b₁; · exact ⟨a₁, ha₁, fun v => by have := hP₁ v; subst e2; omega⟩
      exfalso; have := hP₁ c; simp [single, e1, e2] at this; omega
    obtain ⟨b', hb', hP1_le⟩ := hP1s
    have w2 : Can G (single b' 2 ⊞ (onSet K_out ⊞ D.P₂)) (single r 1) :=
      ((Can.move hb').left (onSet K_out ⊞ D.P₂)).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ (hKout_conn D.h₁ D.h₂ ⟨D.K_h₁, Gcut.nh1⟩ ⟨j12, Gcut.nh2⟩)).more fun v => by
          simp only [addBoard]; omega)
    exact D.deliver_of_can hR_c2_win w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have hp := hP1_le v
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  by_cases hp2c : 1 ≤ D.P₂ c
  · have hP2s : ∃ b', G.adj b' D.h₂ ∧ ∀ v, single c 2 v + single b' 2 v ≤ D.P₂ v := by
      by_cases e1 : c = a₂; · exact ⟨b₂, hb₂, fun v => by have := hP₂ v; subst e1; omega⟩
      by_cases e2 : c = b₂; · exact ⟨a₂, ha₂, fun v => by have := hP₂ v; subst e2; omega⟩
      exfalso; have := hP₂ c; simp [single, e1, e2] at this; omega
    obtain ⟨b', hb', hP2_le⟩ := hP2s
    have w2 : Can G (single b' 2 ⊞ (onSet K_out ⊞ D.P₁)) (single r 1) :=
      ((Can.move hb').left (onSet K_out ⊞ D.P₁)).trans
        ((LeafFiveProof.full_win_with_extra D.f₁ (hKout_conn D.h₂ D.h₁ ⟨j12, Gcut.nh2⟩ ⟨D.K_h₁, Gcut.nh1⟩)).more fun v => by
          simp only [addBoard]; omega)
    exact D.deliver_of_can hR_c2_win w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have hp := hP2_le v
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  have hp1z : D.P₁ c = 0 := by omega
  have hp2z : D.P₂ c = 0 := by omega
  -- Clear `K_out ~ r, w₃, w₄` via `clear_Kout_r_w3_w4_generic`!
  rcases D.clear_Kout_r_w3_w4_generic j12 jh₃ jh₄ Gcut hmax dch1 dch2 dch3 dch4 hp1z hp2z hR_to_c with
    hwin | ⟨hK_nr, hK_nw3, hK_nw4⟩
  · exact hwin
  -- Prove `hno3_1` and `hno4_1` using `two_full_win_rest` on `K_out \ {c}`!
  let K_out' : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  have sP1_K' : ∀ v, 1 ≤ D.P₁ v → K_out' v := fun v hv => by
    have vh1 : G.adj v D.h₁ := by
      by_cases e1 : v = a₁; · exact e1 ▸ ha₁
      by_cases e2 : v = b₁; · exact e2 ▸ hb₁
      rw [hP₁ v] at hv; simp [single, e1, e2] at hv
    exact ⟨D.sP₁_K v hv, fun rv => dch1 (Gcut.exitK v D.h₁ rv vh1 D.K_h₁ Gcut.nh1).symm, fun e => by rw [e] at hv; omega⟩
  have sP2_K' : ∀ v, 1 ≤ D.P₂ v → K_out' v := fun v hv => by
    have vh2 : G.adj v D.h₂ := by
      by_cases e1 : v = a₂; · exact e1 ▸ ha₂
      by_cases e2 : v = b₂; · exact e2 ▸ hb₂
      rw [hP₂ v] at hv; simp [single, e1, e2] at hv
    exact ⟨D.sP₂_K j12 v hv, fun rv => dch2 (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2).symm, fun e => by rw [e] at hv; omega⟩
  have hrest : Can G (onSet K_out' ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
    have c_hit1 : ∃ z, Join G K_out' D.h₁ z ∧ G.adj z c := by
      obtain ⟨z, jz, zc⟩ := (hKout_conn D.h₁ c ⟨D.K_h₁, Gcut.nh1⟩ ⟨Gcut.cK, Gcut.nc⟩).hit_first (Ne.symm dch1)
      exact ⟨z, jz.mono (Q := K_out') fun _ h => ⟨h.1.1, h.1.2, h.2⟩, zc⟩
    have c_hit2 : ∃ z, Join G K_out' D.h₂ z ∧ G.adj c z := by
      obtain ⟨z, jz, zc⟩ := (hKout_conn D.h₂ c ⟨j12, Gcut.nh2⟩ ⟨Gcut.cK, Gcut.nc⟩).hit_first (Ne.symm dch2)
      exact ⟨z, jz.mono (Q := K_out') fun _ h => ⟨h.1.1, h.1.2, h.2⟩, G.symm zc⟩
    exact D.two_full_win_rest (fun _ h => h.1) (fun h => h.2.2 rfl) (D.O_ne_r_w Gcut.cK.last).1
      ⟨D.K_h₁, Gcut.nh1, Ne.symm dch1⟩ ⟨j12, Gcut.nh2, Ne.symm dch2⟩ sP1_K' sP2_K' (fun u v hu uv => by
        by_cases ov : D.O v
        · have kv : D.K v := hu.1.tail uv ov
          by_cases rv : R v; · exact absurd (Gcut.exitK v u rv (G.symm uv) hu.1 hu.2.1) hu.2.2
          by_cases vc : v = c; · exact .inr (.inl vc)
          exact .inl ⟨kv, rv, vc⟩
        · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))) c_hit1 c_hit2
  have hon_c_K' : ∀ v, single c 1 v + onSet K_out' v ≤ onSet K_out v := fun v => by
    by_cases e : v = c; · subst v; simp [onSet, single, K_out, K_out', Gcut.cK, Gcut.nc]
    by_cases kv : K_out v <;> simp [onSet, single, K_out, K_out', e, kv]
  by_cases hdel3_1 : Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) D.w₃ 2
  · exact D.deliver_of_can ((Can.deliver.2 hdel3_1).trans (Can.move D.door₃.1)) hrest fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have h1 := hon_c_K' v
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  by_cases hdel4_1 : Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1) D.w₄ 2
  · exact D.deliver_of_can ((Can.deliver.2 hdel4_1).trans (Can.move D.door₄.1)) hrest fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have h1 := hon_c_K' v
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  -- Extract `(U₁, y₁)` and `(U₂, y₂)` via `extract_M1_B` and `D.swap12`!
  rcases D.extract_M1_B j12 jh₃ jh₄ Gcut dch1 dch2 hp1z hp2z hR_to_c hR_c2_win hK_nr hK_nw3 hK_nw4 with
    hwin | ⟨U₁, y₁, sub1, conn1, hh1, sP1, hy1, ex1⟩
  · exact hwin
  have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
  have Gcut' : D.swap12.GoodCut6A R c :=
    ⟨fun v rv => (hKeq v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq c).2 Gcut.cK, Gcut.nc,
     fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
  rcases D.swap12.extract_M1_B ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄) Gcut'
      dch2 dch1 hp2z hp1z hR_to_c hR_c2_win (fun u ku => hK_nr u ((hKeq u).1 ku))
      (fun u ku => hK_nw3 u ((hKeq u).1 ku)) (fun u ku => hK_nw4 u ((hKeq u).1 ku)) with
    hwin | ⟨U₂, y₂, sub2', conn2, hh2, sP2, hy2', ex2⟩
  · exact hwin
  have sub2 : ∀ v, U₂ v → D.K v ∧ ¬ R v ∧ v ≠ D.h₁ ∧ v ≠ c := fun v hv => ⟨(hKeq v).1 (sub2' v hv).1, (sub2' v hv).2⟩
  have hy2 : D.K y₂ ∧ ¬ R y₂ ∧ ¬ U₂ y₂ := ⟨(hKeq y₂).1 hy2'.1, hy2'.2⟩
  -- Dispatch `y₁ = c`, `y₂ = c`, `y₁ = y₂ ≠ c`, or `y₁, y₂, c` distinct!
  by_cases dy1c : y₁ = c
  · subst dy1c
    exact D.trio_B_eq_c j12 jh₃ jh₄ Gcut dch1 dch2 hp1z hp2z hR_to_c hR_c2_win hdel3_1 hdel4_1
      hK_nr hK_nw3 hK_nw4 sub1 conn1 hh1 sP1 ex1
  by_cases dy2c : y₂ = c
  · subst dy2c
    exact D.swap12.trio_B_eq_c ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄) Gcut'
      dch2 dch1 hp2z hp1z hR_to_c hR_c2_win hdel3_1 hdel4_1
      (fun u ku => hK_nr u ((hKeq u).1 ku)) (fun u ku => hK_nw3 u ((hKeq u).1 ku)) (fun u ku => hK_nw4 u ((hKeq u).1 ku))
      sub2' conn2 hh2 sP2 ex2
  -- Prove `U₁ ∩ U₂ = ∅`, `y₁ ∉ U₂`, `y₂ ∉ U₁`, and `connMid` (exact 15-line proof from `case_c_eq_h3`)!
  have hU1_exK : ∀ u v, U₁ u → G.adj u v → K_out v → ¬ U₁ v → v = y₁ := fun u v hu uv kv nuv => by
    rcases ex1 u v hu uv with uv' | vy | vw
    · exact absurd uv' nuv
    · exact vy
    · exact absurd vw (D.O_ne_r_w kv.1.last).2.1
  have hU2_exK : ∀ u v, U₂ u → G.adj u v → K_out v → ¬ U₂ v → v = y₂ := fun u v hu uv kv nuv => by
    rcases ex2 u v hu uv with uv' | vy | vw
    · exact absurd uv' nuv
    · exact vy
    · exact absurd vw (D.O_ne_r_w kv.1.last).2.2.1
  have no_cross : ¬ (U₁ y₂ ∧ U₂ y₁) := fun ⟨m1y2, m2y1⟩ => by
    let U : V → Prop := fun v => U₁ v ∨ U₂ v
    have ncU : ¬ U c := fun h => h.elim (fun m => (sub1 _ m).2.2.2 rfl) (fun m => (sub2 _ m).2.2.2 rfl)
    obtain ⟨a, b, ua, kb, nub, ab⟩ := exists_shell_of_conn hKout_conn ⟨D.K_h₁, Gcut.nh1⟩ (.inl hh1) ⟨Gcut.cK, Gcut.nc⟩ ncU
    rcases ua with m1a | m2a
    · rcases ex1 a b m1a ab with m1b | rfl | rfl
      · exact nub (.inl m1b)
      · exact nub (.inr m2y1)
      · exact (D.O_ne_r_w kb.1.last).2.1 rfl
    · rcases ex2 a b m2a ab with m2b | rfl | rfl
      · exact nub (.inr m2b)
      · exact nub (.inl m1y2)
      · exact (D.O_ne_r_w kb.1.last).2.2.1 rfl
  have disj12 : ∀ v, U₁ v → ¬ U₂ v := fun v m1v m2v => by
    have nh1_2 : ¬ U₂ D.h₁ := fun h => (sub2 _ h).2.2.1 rfl
    have nh2_1 : ¬ U₁ D.h₂ := fun h => (sub1 _ h).2.2.1 rfl
    obtain ⟨a, b, m2a, m1b, nm2b, ab⟩ := exists_shell_of_conn conn1 m1v m2v hh1 nh1_2
    have by2 : b = y₂ := hU2_exK a b m2a ab ⟨(sub1 b m1b).1, (sub1 b m1b).2.1⟩ nm2b
    obtain ⟨e, d, m1e, m2d, nm1d, ed⟩ := exists_shell_of_conn conn2 m2v m1v hh2 nh2_1
    have dy1 : d = y₁ := hU1_exK e d m1e ed ⟨(sub2 d m2d).1, (sub2 d m2d).2.1⟩ nm1d
    exact no_cross ⟨by2 ▸ m1b, dy1 ▸ m2d⟩
  have ny1U2 : ¬ U₂ y₁ := fun m2y1 => by
    obtain ⟨z₁, jz₁, zq⟩ := reach_unique_shell hKout_conn (M := U₁) (fun _ m => ⟨(sub1 _ m).1, (sub1 _ m).2.1⟩)
      hh1 ⟨hy1.1, hy1.2.1⟩ hy1.2.2 hU1_exK
    rcases ex2 y₁ z₁ m2y1 (G.symm zq) with m2z | zy2 | zw2
    · exact disj12 z₁ jz₁.last m2z
    · exact no_cross ⟨zy2 ▸ jz₁.last, m2y1⟩
    · exact (D.O_ne_r_w (sub1 z₁ jz₁.last).1.last).2.2.1 zw2
  have ny2U1 : ¬ U₁ y₂ := fun m1y2 => by
    obtain ⟨z₂, jz₂, zq⟩ := reach_unique_shell hKout_conn (M := U₂) (fun _ m => ⟨(sub2 _ m).1, (sub2 _ m).2.1⟩)
      hh2 ⟨hy2.1, hy2.2.1⟩ hy2.2.2 hU2_exK
    rcases ex1 y₂ z₂ m1y2 (G.symm zq) with m1z | zy1 | zw1
    · exact disj12 z₂ m1z jz₂.last
    · exact no_cross ⟨m1y2, zy1 ▸ jz₂.last⟩
    · exact (D.O_ne_r_w (sub2 z₂ jz₂.last).1.last).2.1 zw1
  have hKno1 : ∀ a b, (K_out a ∧ ¬ U₁ a) → (K_out b ∧ ¬ U₁ b) → Join G (fun v => K_out v ∧ ¬ U₁ v) a b :=
    fun a b ha hb => comp_compl_of_shell_one hKout_conn hU1_exK ha.1 ha.2 hb.1 hb.2
  have connMid : ∀ a b, (D.K a ∧ ¬ R a ∧ ¬ U₁ a ∧ ¬ U₂ a) → (D.K b ∧ ¬ R b ∧ ¬ U₁ b ∧ ¬ U₂ b) →
      Join G (fun v => D.K v ∧ ¬ R v ∧ ¬ U₁ v ∧ ¬ U₂ v) a b := fun a b ha hb =>
    (comp_compl_of_shell_one hKno1 (fun u v hu uv kv nmu => hU2_exK u v hu uv kv.1 nmu)
      ⟨⟨ha.1, ha.2.1⟩, ha.2.2.1⟩ ha.2.2.2 ⟨⟨hb.1, hb.2.1⟩, hb.2.2.1⟩ hb.2.2.2).mono fun _ h =>
      ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  by_cases dy12 : y₁ = y₂
  · subst dy12
    exact D.trio_B_eq_y j12 jh₃ jh₄ Gcut dch1 dch2 dy1c hp1z hp2z hR_to_c hR_c2_win hdel3_1 hdel4_1
      hK_nr hK_nw3 hK_nw4 sub1 sub2 disj12 conn1 conn2 hh1 hh2 sP1 sP2 ⟨hy1.1, hy1.2.1, hy1.2.2, ny1U2⟩ ex1 ex2 connMid
  · exact D.trio_B_distinct j12 jh₃ jh₄ Gcut dch1 dch2 dy12 dy1c dy2c hp1z hp2z hR_to_c hR_c2_win hdel3_1 hdel4_1
      hK_nr hK_nw3 hK_nw4 sub1 sub2 disj12 conn1 conn2 hh1 hh2 sP1 sP2 ⟨hy1.1, hy1.2.1, hy1.2.2, ny1U2⟩
      ⟨hy2.1, hy2.2.1, ny2U1, hy2.2.2⟩ ex1 ex2 connMid

end FFHH
end Seven
#print axioms Seven.FFHH.case_c_generic_subcaseB
