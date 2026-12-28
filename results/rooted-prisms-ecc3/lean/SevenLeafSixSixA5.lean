import SevenLeafSixSixA4

/-! # Shape `6A` (`FFHH`) — Part 5: Subcase A Setup (`generic_c_sep_h1_h2` and `generic_no_R3_when_P1c`)

    1. `FFHH.generic_c_sep_h1_h2` (Step A0): Under `K_out ≁ r, w₃, w₄` and `hno_R_c2_w3/4`,
       either `Delivers G C r 2` or `Join (K_out \ {h₁}) c h₂` (so `h₁` does NOT separate `c` from `h₂`).
    2. `FFHH.generic_no_R3_when_P1c` (Step A1): Under `1 ≤ P₁ c`, `K_out ≁ r, w₃, w₄`, and `hno_R_c2_w3/4`,
       either `Delivers G C r 2` or `R ⊞ P₃₄ ⊞ single c 3` fails `w₃, w₄ (2)`. -/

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

namespace FFHH
variable {C : Board V} (D : FFHH G r C)

/-! ## Step A0: `FFHH.generic_c_sep_h1_h2` -/

theorem generic_c_sep_h1_h2 (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c)
    (hmax : ∀ R' c', D.GoodCut6A R' c' → sites G R' ≤ sites G R)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2))
    (hno_R_c2_w3 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₃ 2)
    (hno_R_c2_w4 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₄ 2)
    (hK_nr : ∀ u, D.K u → ¬ R u → ¬ G.adj u r)
    (hK_nw3 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃)
    (hK_nw4 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄) :
    Delivers G C r 2 ∨ Join G (fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₁) c D.h₂ := by
  classical
  by_cases hj : Join G (fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₁) c D.h₂
  · exact .inr hj
  left
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_out1 : V → Prop := fun v => K_out v ∧ v ≠ D.h₁
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hc1 : K_out1 c := ⟨⟨Gcut.cK, Gcut.nc⟩, dch1⟩
  have hh21 : K_out1 D.h₂ := ⟨⟨j12, Gcut.nh2⟩, D.dh₁₂.symm⟩
  have hP1_to_h1 : Can G D.P₁ (single D.h₁ 2) :=
    (((Can.move ha₁).add (Can.move hb₁)).less fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).more fun v => by
      have := hP₁ v; simp only [addBoard]; omega
  let C_c : V → Prop := Join G K_out1 c
  let K₂ : V → Prop := Join G K_out1 D.h₂
  have disjC2 : ∀ v, C_c v → ¬ K₂ v := fun v a b =>
    hj ((a.trans b.symm).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  have hC_exK : ∀ x y, C_c x → G.adj x y → K_out y → ¬ C_c y → y = D.h₁ := fun x y hx xy ky ncy =>
    Classical.byContradiction fun yh1 => ncy (hx.tail xy ⟨ky, yh1⟩)
  have hK2_exK : ∀ x y, K₂ x → G.adj x y → K_out y → ¬ K₂ y → y = D.h₁ := fun x y hx xy ky nk2 =>
    Classical.byContradiction fun yh1 => nk2 (hx.tail xy ⟨ky, yh1⟩)
  have sP2_K2 : ∀ v, 1 ≤ D.P₂ v → K₂ v := fun v hv => by
    have vh2 : G.adj v D.h₂ := D.f₂.near v hv
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R v := fun rv => dch2 (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2).symm
    have nh1 : v ≠ D.h₁ := fun e => by
      have hc := D.cover D.h₁; rw [e] at hv; simp [onSet, D.f₁.hub] at hc; omega
    exact (Join.refl hh21).tail (G.symm vh2) ⟨⟨kv, nrv⟩, nh1⟩
  have ha2K2 : K₂ a₂ := sP2_K2 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2K2 : K₂ b₂ := sP2_K2 b₂ (by rw [hP₂ b₂]; simp [single])
  have hCc_hit_h1 : ∃ z, C_c z ∧ G.adj z D.h₁ := by
    obtain ⟨z, jz, zh⟩ := reach_unique_shell hKout_conn (M := C_c) (fun _ j => j.last.1) (.refl hc1)
      ⟨D.K_h₁, Gcut.nh1⟩ (fun j => j.last.2 rfl) hC_exK
    exact ⟨z, jz.last, zh⟩
  have hK2_hit_h1 : ∃ z, K₂ z ∧ G.adj z D.h₁ := by
    obtain ⟨z, jz, zh⟩ := reach_unique_shell hKout_conn (M := K₂) (fun _ j => j.last.1) (.refl hh21)
      ⟨D.K_h₁, Gcut.nh1⟩ (fun j => j.last.2 rfl) hK2_exK
    exact ⟨z, jz.last, zh⟩
  have hCc_w12 : (∃ u, C_c u ∧ G.adj u D.w₁) ∨ (∃ u, C_c u ∧ G.adj u D.w₂) := by
    apply Classical.byContradiction; intro no
    have no1 : ∀ u, C_c u → ¬ G.adj u D.w₁ := fun u hu uw => no (.inl ⟨u, hu, uw⟩)
    have no2 : ∀ u, C_c u → ¬ G.adj u D.w₂ := fun u hu uw => no (.inr ⟨u, hu, uw⟩)
    let R_new : V → Prop := fun v => R v ∨ C_c v
    have Gnew : D.GoodCut6A R_new D.h₁ :=
      ⟨fun v hv => hv.elim (Gcut.sub v) (fun j => j.last.1.1), .inl Gcut.x3, .inl Gcut.x4, D.K_h₁,
       fun h => h.elim Gcut.nh1 (fun j => j.last.2 rfl), fun u v hu uv kv nrv => by
        rcases hu with ru | cu
        · have vc : v = c := Gcut.exitK u v ru uv kv fun rv => nrv (.inl rv)
          exact absurd (.inr (vc ▸ .refl hc1)) nrv
        · exact hC_exK u v cu uv ⟨kv, fun rv => nrv (.inl rv)⟩ fun cv => nrv (.inr cv),
       fun u hu => hu.elim (Gcut.noR u) (fun j => hK_nr u j.last.1.1 j.last.1.2),
       fun u hu => hu.elim (Gcut.no1 u) (no1 u),
       fun u hu => hu.elim (Gcut.no2 u) (no2 u)⟩
    have hgt : sites G R < sites G R_new := by
      have hdrop := sites_drop (G := G) (p := R_new) (a := c) (.inr (.refl hc1))
      have hle : sites G R ≤ sites G (fun v => R_new v ∧ v ≠ c) :=
        total_le_total fun v _ => by
          by_cases rv : R v
          · have vc : v ≠ c := fun e => Gcut.nc (e ▸ rv)
            simp [R_new, rv, vc]
          · simp [rv]
      omega
    have := hmax R_new D.h₁ Gnew; omega
  have w1_RC1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet C_c ⊞ D.P₁ ⊞ single D.h₁ 1) (single r 1) := by
    obtain ⟨z, hz, zh1⟩ := hCc_hit_h1
    have s_h1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet C_c) (single D.h₁ 1) :=
      ((hR_to_c.left (onSet C_c)).trans
        ((D.send_one_from_comp (Join.in_comp hz (.refl hc1)) zh1 (fun j => j.last.2 rfl)).more fun v => by
          simp only [addBoard, C_c]; omega)).more fun v => by simp only [addBoard]; omega
    exact (((s_h1.add hP1_to_h1).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
      by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
      |>.more fun v => by simp only [addBoard]; omega
  have hon_C12 : ∀ v, onSet C_c v + single D.h₁ 1 v + onSet K₂ v ≤ onSet K_out v := fun v => by
    by_cases e : v = D.h₁
    · subst v; have n1 : ¬ C_c D.h₁ := fun j => j.last.2 rfl
      have n2 : ¬ K₂ D.h₁ := fun j => j.last.2 rfl
      simp [onSet, single, n1, n2, K_out, D.K_h₁, Gcut.nh1]
    · by_cases cv : C_c v; · simp [onSet, single, e, cv, disjC2 v cv, cv.last.1]
      by_cases k2 : K₂ v; · simp [onSet, single, e, cv, k2, k2.last.1]
      simp [onSet, single, e, cv, k2]
  by_cases hK2_w2 : Delivers G (onSet K₂ ⊞ D.P₂) D.w₂ 2
  · exact D.deliver_of_can w1_RC1 ((Can.deliver.2 hK2_w2).trans (Can.move D.f₂.door.1)) fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have h12 := hon_C12 v
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  -- Case 1: `C_c ~ w₂`!
  by_cases hCc_w2 : ∃ u, C_c u ∧ G.adj u D.w₂
  · obtain ⟨uc, huc, ucw2⟩ := hCc_w2
    have sCc_w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet C_c) (single D.w₂ 1) :=
      ((hR_to_c.left (onSet C_c)).trans
        ((D.send_one_from_comp (Join.in_comp huc (.refl hc1)) ucw2
          (fun j => (D.O_ne_r_w j.last.1.1.last).2.2.1 rfl)).more fun v => by simp only [addBoard, C_c]; omega)).more fun v => by
            simp only [addBoard]; omega
    have w_Cc_b2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet C_c ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₂.door.1 sCc_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
    let A₂ : V → Prop := Join G (fun v => K₂ v ∧ v ≠ D.h₂) a₂
    have ha2_nh2 : a₂ ≠ D.h₂ := fun e => G.irrefl _ (e ▸ ha₂)
    have hon_C1A2 : ∀ v, onSet C_c v + single D.h₁ 1 v + single D.h₂ 1 v + onSet A₂ v ≤ onSet K_out v := fun v => by
      have h12 := hon_C12 v
      have hA : single D.h₂ 1 v + onSet A₂ v ≤ onSet K₂ v := by
        by_cases e : v = D.h₂; · subst v; have na : ¬ A₂ D.h₂ := fun j => j.last.2 rfl; simp [onSet, single, na, K₂, Join.refl hh21]
        by_cases av : A₂ v; · simp [onSet, single, e, av, av.last.1]
        simp [onSet, single, e, av]
      omega
    by_cases hA2_h1 : ∃ z, A₂ z ∧ G.adj z D.h₁
    · obtain ⟨z, hz, zh1⟩ := hA2_h1
      have sA_h1 : Can G (onSet A₂ ⊞ single a₂ 2) (single D.h₁ 1) :=
        D.send_one_from_comp (Join.in_comp hz (.refl ⟨ha2K2, ha2_nh2⟩)) zh1 (fun j => j.last.1.last.2 rfl)
      have w2 : Can G (onSet A₂ ⊞ single a₂ 2 ⊞ D.P₁ ⊞ single D.h₁ 1) (single r 1) :=
        (((sA_h1.add hP1_to_h1).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
          by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
          |>.more fun v => by simp only [addBoard]; omega
      exact D.deliver_of_can w_Cc_b2 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hca := hon_C1A2 v; have hp2 := hP₂ v
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    · have nrA : ¬ A₂ r := fun j => (D.O_ne_r_w j.last.1.last.1.1.last).1 rfl
      obtain ⟨x, z, hx, nz, xz, zh2, _⟩ := cutless_of_two D.conn A₂ D.h₂ (D.O_ne_r_w D.O_h₂).1
        ⟨a₂, .refl ⟨ha2K2, ha2_nh2⟩⟩ nrA (fun _ _ => id)
      have nOz : ¬ D.O z := fun oz => by
        have kz : D.K z := hx.last.1.last.1.1.tail xz oz
        by_cases rz : R z
        · have xc : x = c := Gcut.exitK z x rz (G.symm xz) hx.last.1.last.1.1 hx.last.1.last.1.2
          exact disjC2 x (xc ▸ .refl hc1) hx.last.1
        · have zh1 : z ≠ D.h₁ := fun e => hA2_h1 ⟨x, hx, e ▸ xz⟩
          exact nz (hx.tail xz ⟨hx.last.1.tail xz ⟨⟨kz, rz⟩, zh1⟩, zh2⟩)
      have cz : C z = 0 := (D.not_O_iff_zero z).1 nOz
      rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
      · exact absurd xz (hK_nr x hx.last.1.last.1.1 hx.last.1.last.1.2)
      · have sA_w1 : Can G (onSet A₂ ⊞ single a₂ 2) (single D.w₁ 1) :=
          D.send_one_from_comp (Join.in_comp hx (.refl ⟨ha2K2, ha2_nh2⟩)) xz (fun j => (D.O_ne_r_w j.last.1.last.1.1.last).2.1 rfl)
        have w2 : Can G (onSet A₂ ⊞ single a₂ 2 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 sA_w1 (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
        exact D.deliver_of_can w_Cc_b2 w2 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; have hca := hon_C1A2 v; have hp1 := hP₁ v; have hp2 := hP₂ v
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      · exfalso
        have sA_w2 : Can G (onSet A₂ ⊞ single a₂ 2) (single D.w₂ 1) :=
          D.send_one_from_comp (Join.in_comp hx (.refl ⟨ha2K2, ha2_nh2⟩)) xz (fun j => (D.O_ne_r_w j.last.1.last.1.1.last).2.2.1 rfl)
        refine hK2_w2 (Can.deliver.1 (((sA_w2.add (LeafFiveProof.can_half_door hb₂ D.f₂.hw)).less fun v => by
          by_cases e : v = D.w₂ <;> simp [addBoard, single, e]).more fun v => ?_))
        have hp2 := hP₂ v
        have hA : onSet A₂ v + single D.h₂ 1 v ≤ onSet K₂ v := by
          by_cases e : v = D.h₂; · subst v; have na : ¬ A₂ D.h₂ := fun j => j.last.2 rfl; simp [onSet, single, na, K₂, Join.refl hh21]
          by_cases av : A₂ v; · simp [onSet, single, e, av, av.last.1]
          simp [onSet, single, e, av]
        simp only [addBoard]; omega
      · exact absurd xz (hK_nw3 x hx.last.1.last.1.1 hx.last.1.last.1.2)
      · exact absurd xz (hK_nw4 x hx.last.1.last.1.1 hx.last.1.last.1.2)
  -- Case 2: `C_c ≁ w₂`, so `C_c ~ w₁`!
  obtain ⟨uc, huc, ucw1⟩ := hCc_w12.resolve_right hCc_w2
  have sCc_w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet C_c) (single D.w₁ 1) :=
    ((hR_to_c.left (onSet C_c)).trans
      ((D.send_one_from_comp (Join.in_comp huc (.refl hc1)) ucw1
        (fun j => (D.O_ne_r_w j.last.1.1.last).2.1 rfl)).more fun v => by simp only [addBoard, C_c]; omega)).more fun v => by
          simp only [addBoard]; omega
  have connK2 : ∀ a b, K₂ a → K₂ b → Join G K₂ a b := fun a b ha hb =>
    (Join.in_comp ha.symm ha).trans (Join.in_comp hb (.refl hh21))
  rcases D.menger2_cut_or_flow connK2 hK2_hit_h1 D.f₂.four D.f₂.even sP2_K2
      (D.O_ne_r_w D.O_h₁).2.1 (fun j => j.last.2 rfl) (fun j => (D.O_ne_r_w j.last.1.1.last).2.1 rfl) with
    hflow | ⟨M₂_raw, q, hsubM_raw, hsP2_raw, hM_nw1_raw, hq_loc, hexM_raw, _⟩
  · have w1_step : Can G (single D.w₁ 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet C_c)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) sCc_w1
    have w2_step : Can G (single D.h₁ 1 ⊞ (D.P₁ ⊞ single D.h₁ 1)) (single r 1) :=
      (((Can.refl (single D.h₁ 1) |>.add hP1_to_h1).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
        by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
        |>.more fun v => by simp only [addBoard]; omega
    refine Can.deliver.1 ((hflow.left ((onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet C_c) ⊞ (D.P₁ ⊞ single D.h₁ 1))).trans
      (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
        simp only [addBoard]; omega) |>.more fun v => ?_)
    have hc := D.cover v; have hkr := hcov_KR v; have h12 := hon_C12 v
    unfold FFHH.O at hkr; simp only [addBoard]; omega
  · have hh2_raw : M₂_raw D.h₂ := Classical.byContradiction fun nh2 => by
      have ha2_raw : M₂_raw a₂ := hsP2_raw a₂ (by rw [hP₂ a₂]; simp [single]; omega)
      have hq_eq : D.h₂ = q := hexM_raw a₂ D.h₂ ha2_raw ha₂ (.inl (.refl hh21)) nh2
      let A₂ : V → Prop := Join G M₂_raw a₂
      have nrA : ¬ A₂ r := fun j => (D.O_ne_r_w (hsubM_raw r j.last).last.1.1.last).1 rfl
      obtain ⟨x, z, hx, nz, xz, zh2, _⟩ := cutless_of_two D.conn A₂ D.h₂ (D.O_ne_r_w D.O_h₂).1
        ⟨a₂, .refl ha2_raw⟩ nrA (fun _ _ => id)
      have nOz : ¬ D.O z := fun oz => by
        have kz : D.K z := (hsubM_raw x hx.last).last.1.1.tail xz oz
        by_cases rz : R z
        · have xc : x = c := Gcut.exitK z x rz (G.symm xz) (hsubM_raw x hx.last).last.1.1 (hsubM_raw x hx.last).last.1.2
          exact disjC2 x (xc ▸ .refl hc1) (hsubM_raw x hx.last)
        · have mz : M₂_raw z := Classical.byContradiction fun nmz => by
            by_cases zh1 : z = D.h₁
            · exact zh2 ((hexM_raw x z hx.last xz (.inr zh1) nmz).trans hq_eq.symm)
            · exact zh2 ((hexM_raw x z hx.last xz (.inl ((hsubM_raw x hx.last).tail xz ⟨⟨kz, rz⟩, zh1⟩)) nmz).trans hq_eq.symm)
          exact nz (hx.tail xz mz)
      have cz : C z = 0 := (D.not_O_iff_zero z).1 nOz
      rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
      · exact absurd xz (hK_nr x (hsubM_raw x hx.last).last.1.1 (hsubM_raw x hx.last).last.1.2)
      · exact absurd xz (hM_nw1_raw x hx.last)
      · have sA_w2 : Can G (onSet A₂ ⊞ single a₂ 2) (single D.w₂ 1) :=
          D.send_one_from_comp (Join.in_comp hx (.refl ha2_raw)) xz
            (fun j => (D.O_ne_r_w (hsubM_raw _ j.last).last.1.1.last).2.2.1 rfl)
        refine hK2_w2 (Can.deliver.1 (((sA_w2.add (LeafFiveProof.can_half_door hb₂ D.f₂.hw)).less fun v => by
          by_cases e : v = D.w₂ <;> simp [addBoard, single, e]).more fun v => ?_))
        have hp2 := hP₂ v
        have hA : onSet A₂ v + single D.h₂ 1 v ≤ onSet K₂ v := by
          by_cases e : v = D.h₂
          · subst v; have na : ¬ A₂ D.h₂ := fun j => nh2 j.last; simp [onSet, single, na, K₂, Join.refl hh21]
          · by_cases av : A₂ v; · simp [onSet, single, e, av, hsubM_raw v av.last]
            simp [onSet, single, e, av]
        simp only [addBoard]; omega
      · exact absurd xz (hK_nw3 x (hsubM_raw x hx.last).last.1.1 (hsubM_raw x hx.last).last.1.2)
      · exact absurd xz (hK_nw4 x (hsubM_raw x hx.last).last.1.1 (hsubM_raw x hx.last).last.1.2)
    let M₂ : V → Prop := Join G M₂_raw D.h₂
    have hsubM : ∀ v, M₂ v → K₂ v := fun v hv => hsubM_raw v hv.last
    have hM_nw1 : ∀ a, M₂ a → ¬ G.adj a D.w₁ := fun a ha => hM_nw1_raw a ha.last
    have ha2M : M₂ a₂ := (Join.refl hh2_raw).tail (G.symm ha₂) (hsP2_raw a₂ (by rw [hP₂ a₂]; simp [single]; omega))
    have hb2M : M₂ b₂ := (Join.refl hh2_raw).tail (G.symm hb₂) (hsP2_raw b₂ (by rw [hP₂ b₂]; simp [single]))
    have nqM : ¬ M₂ q := fun h => hq_loc.elim (fun e => (hsubM q h).last.2 e) (fun k => k.2 h.last)
    have hM_exK2 : ∀ a b, M₂ a → G.adj a b → (K₂ b ∨ b = D.h₁) → ¬ M₂ b → b = q := fun a b ha ab kb nmb =>
      hexM_raw a b ha.last ab kb fun mb => nmb (ha.tail ab mb)
    have hM_ex : ∀ a b, M₂ a → G.adj a b → M₂ b ∨ b = q ∨ b = D.w₂ := fun a b ha ab => by
      by_cases mb : M₂ b; · exact .inl mb
      by_cases ob : D.O b
      · have kb : D.K b := (hsubM a ha).last.1.1.tail ab ob
        by_cases rb : R b
        · have ac : a = c := Gcut.exitK b a rb (G.symm ab) (hsubM a ha).last.1.1 (hsubM a ha).last.1.2
          exact absurd (ac ▸ .refl hc1) (fun hc' => disjC2 a hc' (hsubM a ha))
        · by_cases bh1 : b = D.h₁; · exact .inr (.inl (hM_exK2 a b ha ab (.inr bh1) mb))
          exact .inr (.inl (hM_exK2 a b ha ab (.inl ((hsubM a ha).tail ab ⟨⟨kb, rb⟩, bh1⟩)) mb))
      · have cz : C b = 0 := (D.not_O_iff_zero b).1 ob
        rcases D.only_zero b cz with rfl | rfl | rfl | rfl | rfl
        · exact absurd ab (hK_nr a (hsubM a ha).last.1.1 (hsubM a ha).last.1.2)
        · exact absurd ab (hM_nw1 a ha)
        · exact .inr (.inr rfl)
        · exact absurd ab (hK_nw3 a (hsubM a ha).last.1.1 (hsubM a ha).last.1.2)
        · exact absurd ab (hK_nw4 a (hsubM a ha).last.1.1 (hsubM a ha).last.1.2)
    have hM_no_w2 : ¬ Delivers G (onSet M₂ ⊞ D.P₂) D.w₂ 2 := fun hd =>
      hK2_w2 (Can.deliver.1 ((Can.deliver.2 hd).more fun v => by
        by_cases mv : M₂ v; · simp [addBoard, onSet, mv, hsubM v mv]
        simp [addBoard, onSet, mv]))
    have hq_nw2 : q ≠ D.w₂ := hq_loc.elim (fun e => e ▸ (D.O_ne_r_w D.O_h₁).2.2.1) (fun k => (D.O_ne_r_w k.1.last.1.1.last).2.2.1)
    have hS2_q : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) (single q 1) :=
      (D.cut_M1_half_to_q D.f₂ (fun v => by have := hP₂ v; omega) ha₂ hb₂ (.refl hh2_raw) ha2M nqM hq_nw2
        (fun v hv => (hsubM v hv).last.1.1.last) hM_ex).resolve_left fun hw => hM_no_w2 (Can.deliver.1 hw)
    have hS2_h1 : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v)) (single D.h₁ 1) := by
      rcases hq_loc with rfl | ⟨hqK2, _⟩
      · exact hS2_q.more fun v => by simp only [addBoard]; omega
      · obtain ⟨zh, jzh, zhh1⟩ := hK2_hit_h1
        have hnoM_conn : ∀ a b, (K₂ a ∧ ¬ M₂ a) → (K₂ b ∧ ¬ M₂ b) → Join G (fun v => K₂ v ∧ ¬ M₂ v) a b :=
          fun a b ha hb => comp_compl_of_shell_one connK2 (fun x y hx xy ky nmy => hM_exK2 x y hx xy (.inl ky) nmy) ha.1 ha.2 hb.1 hb.2
        have nzhM : ¬ M₂ zh := fun mzh =>
          hqK2.last.2 (hM_exK2 zh D.h₁ mzh zhh1 (.inr rfl) (fun h => (hsubM D.h₁ h).last.2 rfl)).symm
        exact (hS2_q.left (onSet (fun v => K₂ v ∧ ¬ M₂ v))).trans
          ((D.send_one_from_extra (hnoM_conn q zh ⟨hqK2, nqM⟩ ⟨jzh, nzhM⟩) zhh1 (fun h => h.1.last.2 rfl)).more fun v => by
            simp only [addBoard]; omega)
    -- Clear `(K_out \ M₂) ~ w₂`!
    by_cases hKnoM_w2 : ∃ u, K_out u ∧ ¬ M₂ u ∧ G.adj u D.w₂
    · obtain ⟨u, huK, nuM, uw2⟩ := hKnoM_w2
      by_cases huK2 : K₂ u
      · have hqK2 : K₂ q := hq_loc.elim (fun e => by
          have hnoM : ∀ v, K₂ v → M₂ v := fun v kv => Classical.byContradiction fun nmv => by
            obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn connK2 (.refl hh21) (.refl hh2_raw) kv nmv
            exact kb.last.2 (e ▸ hM_exK2 a b ma ab (.inl kb) nmb)
          exact absurd (hnoM u huK2) nuM) (fun k => k.1)
        have hnoM_conn : Join G (fun v => K₂ v ∧ ¬ M₂ v) q u :=
          comp_compl_of_shell_one connK2 (fun x y hx xy ky nmy => hM_exK2 x y hx xy (.inl ky) nmy) hqK2 nqM huK2 nuM
        have s_w2 : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v)) (single D.w₂ 1) :=
          (hS2_q.left (onSet (fun v => K₂ v ∧ ¬ M₂ v))).trans
            ((D.send_one_from_extra hnoM_conn uw2 (fun h => (D.O_ne_r_w h.1.last.1.1.last).2.2.1 rfl)).more fun v => by
              simp only [addBoard]; omega)
        have w2 : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v) ⊞
            (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₂.door.1 s_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
        exact D.deliver_of_can w1_RC1 w2 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; have h12 := hon_C12 v; have hp2 := hP₂ v
          have hK2s : onSet (fun x => M₂ x ∧ x ≠ D.h₂) v + onSet (fun x => K₂ x ∧ ¬ M₂ x) v + single D.h₂ 1 v ≤ onSet K₂ v := by
            by_cases e : v = D.h₂; · subst v; simp [onSet, single, K₂, Join.refl hh21, show M₂ D.h₂ from .refl hh2_raw]
            by_cases mv : M₂ v; · simp [onSet, single, e, mv, hsubM v mv]
            by_cases k2 : K₂ v <;> simp [onSet, single, e, mv, k2]
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      · -- `u ∈ K_out \ K₂` (and `u ∉ C_c`, since `C_c ≁ w₂`): first delivery uses `R, C_c, h₁, M₂ \ {h₂}, a₂, K₂ \ M₂`; second delivery uses `P₁, U_u, b₂, h₂`!
        have sS2_w1 : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v) ⊞ single D.h₁ 1) (single D.w₁ 1) :=
          (((hS2_h1.left (single D.h₁ 1)).less (U := single D.h₁ 2) fun v => by
            by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (Can.move D.f₁.hw)).more fun v => by
              simp only [addBoard]; omega
        have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet C_c ⊞
            (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ onSet (fun v => K₂ v ∧ ¬ M₂ v) ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 sCc_w1 sS2_w1
        by_cases uh1 : u = D.h₁
        · subst u
          have w2 : Can G (D.P₁ ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 (hP1_to_h1.trans (Can.move uw2)) (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          exact D.deliver_of_can w1 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have h12 := hon_C12 v; have hp2 := hP₂ v
            have hK2s : onSet (fun x => M₂ x ∧ x ≠ D.h₂) v + onSet (fun x => K₂ x ∧ ¬ M₂ x) v + single D.h₂ 1 v ≤ onSet K₂ v := by
              by_cases e : v = D.h₂; · subst v; simp [onSet, single, K₂, Join.refl hh21, show M₂ D.h₂ from .refl hh2_raw]
              by_cases mv : M₂ v; · simp [onSet, single, e, mv, hsubM v mv]
              by_cases k2 : K₂ v <;> simp [onSet, single, e, mv, k2]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · let Uu : V → Prop := Join G K_out1 u
          have disjU2 : ∀ v, Uu v → ¬ K₂ v := fun v a b => huK2 (b.trans a.symm)
          have disjUC : ∀ v, Uu v → ¬ C_c v := fun v a b => hCc_w2 ⟨u, b.trans a.symm, uw2⟩
          obtain ⟨z, jz, zh1⟩ := reach_unique_shell hKout_conn (M := Uu) (fun _ j => j.last.1) (.refl ⟨huK, uh1⟩)
            ⟨D.K_h₁, Gcut.nh1⟩ (fun j => j.last.2 rfl) fun x y hx xy ky nuy =>
              Classical.byContradiction fun yh1 => nuy (hx.tail xy ⟨ky, yh1⟩)
          have sP1_w2 : Can G (D.P₁ ⊞ onSet Uu) (single D.w₂ 1) :=
            (((hP1_to_h1.trans (Can.move (G.symm zh1))).left (onSet Uu)).trans
              ((D.send_one_from_extra jz.symm uw2 (fun j => (D.O_ne_r_w j.last.1.1.last).2.2.1 rfl)).more fun v => by
                simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
          have w2 : Can G (D.P₁ ⊞ onSet Uu ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 sP1_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          exact D.deliver_of_can w1 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hp2 := hP₂ v
            have hon_all : onSet C_c v + single D.h₁ 1 v + onSet K₂ v + onSet Uu v ≤ onSet K_out v := by
              by_cases e : v = D.h₁
              · subst v; have n1 : ¬ C_c D.h₁ := fun j => j.last.2 rfl; have n2 : ¬ K₂ D.h₁ := fun j => j.last.2 rfl
                have n3 : ¬ Uu D.h₁ := fun j => j.last.2 rfl
                simp [onSet, single, n1, n2, n3, K_out, D.K_h₁, Gcut.nh1]
              · by_cases uv : Uu v; · simp [onSet, single, e, uv, disjUC v uv, disjU2 v uv, uv.last.1]
                have h12 := hon_C12 v; simp only [onSet, if_neg uv] at *; omega
            have hK2s : onSet (fun x => M₂ x ∧ x ≠ D.h₂) v + onSet (fun x => K₂ x ∧ ¬ M₂ x) v + single D.h₂ 1 v ≤ onSet K₂ v := by
              by_cases e : v = D.h₂; · subst v; simp [onSet, single, K₂, Join.refl hh21, show M₂ D.h₂ from .refl hh2_raw]
              by_cases mv : M₂ v; · simp [onSet, single, e, mv, hsubM v mv]
              by_cases k2 : K₂ v <;> simp [onSet, single, e, mv, k2]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
    -- `(K_out \ M₂) ≁ w₂`: close by `case_h1_q_ne_h1_contradiction` on `D.subGraph`!
    exfalso
    have hnw2 : ∀ u, K_out u → ¬ M₂ u → ¬ G.adj u D.w₂ := fun u ku nm uw => hKnoM_w2 ⟨u, ku, nm, uw⟩
    have wr := D.w_ne_r
    let rS : {v // D.S v} := ⟨r, D.S_r⟩
    let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩; let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
    let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩; let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
    let cS : {v // D.S v} := ⟨c, .inl Gcut.cK⟩
    have hqK : K_out q := hq_loc.elim (fun e => e ▸ ⟨D.K_h₁, Gcut.nh1⟩) (fun k => k.1.last.1)
    let qS : {v // D.S v} := ⟨q, .inl hqK.1⟩
    let a2S : {v // D.S v} := ⟨a₂, .inl (hsubM a₂ ha2M).last.1.1⟩
    let P34S : Board {v // D.S v} := fun x => single D.x₃ 2 x.1 + single D.x₄ 2 x.1
    have dne : ∀ {a b : {v // D.S v}}, a.1 ≠ b.1 → a ≠ b := fun h e => h (congrArg Subtype.val e)
    have dcq : c ≠ q := hq_loc.elim (fun e => e ▸ dch1) (fun k => fun e => disjC2 c (.refl hc1) (e ▸ k.1))
    have ncM : ¬ M₂ c := fun m => disjC2 c (.refl hc1) (hsubM c m)
    have hP34_mass : mass D.subGraph P34S = 4 := by
      have hm := D.subGraph_mass (f := fun v => single D.x₃ 2 v + single D.x₄ 2 v) fun v nsv => by
        have n3 : v ≠ D.x₃ := fun e => nsv (.inl (e ▸ Gcut.sub _ Gcut.x3))
        have n4 : v ≠ D.x₄ := fun e => nsv (.inl (e ▸ Gcut.sub _ Gcut.x4))
        simp [single, n3, n4]
      rw [show mass D.subGraph P34S = mass G (fun v => single D.x₃ 2 v + single D.x₄ 2 v) from hm]
      change total G.verts (fun v => single D.x₃ 2 v + single D.x₄ 2 v) = 4
      rw [total_add]; have m3 : total G.verts (single D.x₃ 2) = 2 := mass_single (G := G) D.x₃ 2
      have m4 : total G.verts (single D.x₄ 2) = 2 := mass_single (G := G) D.x₄ 2; omega
    have hno3 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 1) w3S 2 := fun hd =>
      hno_R_c2_w3 (D.subGraph_delivers (fun x => by
        simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]
        by_cases e : x.1 = c <;> simp [single, e] <;> omega) hd)
    have hno4 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 1) w4S 2 := fun hd =>
      hno_R_c2_w4 (D.subGraph_delivers (fun x => by
        simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]
        by_cases e : x.1 = c <;> simp [single, e] <;> omega) hd)
    have hno2 : ¬ Delivers D.subGraph (onSet (fun x => M₂ x.1) ⊞ single a2S 2 ⊞ single qS 1) w2S 2 :=
      not_delivers_one_pair_one_extra (G := D.subGraph) (M := fun x => M₂ x.1) (a := a2S) (q := qS) (w := w2S)
        ha2M nqM (fun h => (D.O_ne_r_w (hsubM D.w₂ h).last.1.1.last).2.2.1 rfl) (dne hq_nw2)
    refine case_h1_q_ne_h1_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
      (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (h₁ := cS) (q := qS) (a₂ := a2S)
      (R := fun x => R x.1) (M₂ := fun x => M₂ x.1) (P₃₄ := P34S)
      (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
      (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne dcq)
      (fun x rx => have h := D.O_ne_r_w (Gcut.sub x.1 rx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (fun x mx => have h := D.O_ne_r_w (hsubM x.1 mx).last.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (have h := D.O_ne_r_w Gcut.cK.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nc, ncM⟩)
      (have h := D.O_ne_r_w hqK.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hqK.2, nqM⟩)
      (fun x rx mx => (hsubM x.1 mx).last.1.2 rx)
      (fun x hx => by
        by_cases e3 : x.1 = D.x₃; · exact e3 ▸ Gcut.x3
        by_cases e4 : x.1 = D.x₄; · exact e4 ▸ Gcut.x4
        simp [P34S, single, e3, e4] at hx)
      hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
      ha2M
      (fun x y rx xy => by
        rcases GoodCut6A.ex_all D Gcut x.1 y.1 rx xy with h | h | h | h
        · exact .inl h
        · exact .inr (.inl (Subtype.ext h))
        · exact .inr (.inr (.inl (Subtype.ext h)))
        · exact .inr (.inr (.inr (Subtype.ext h))))
      (fun x y mx xy => by
        rcases hM_ex x.1 y.1 mx xy with h | h | h
        · exact .inl h
        · exact .inr (.inl (Subtype.ext h))
        · exact .inr (.inr (Subtype.ext h)))
      (fun y cy => ⟨fun e => hK_nr c Gcut.cK Gcut.nc (by subst e; exact cy),
        fun e => hnw2 c ⟨Gcut.cK, Gcut.nc⟩ ncM (by subst e; exact cy),
        fun e => hK_nw3 c Gcut.cK Gcut.nc (by subst e; exact cy),
        fun e => hK_nw4 c Gcut.cK Gcut.nc (by subst e; exact cy)⟩)
      (fun y qy => ⟨fun e => hK_nr q hqK.1 hqK.2 (by subst e; exact qy),
        fun e => hnw2 q hqK nqM (by subst e; exact qy),
        fun e => hK_nw3 q hqK.1 hqK.2 (by subst e; exact qy),
        fun e => hK_nw4 q hqK.1 hqK.2 (by subst e; exact qy)⟩)
      (fun x y xr xw1 xw2 xw3 xw4 nrx nmx _ _ xy => by
        have hxK : D.K x.1 := D.sub_eq_K xr xw1 xw2 xw3 xw4
        exact ⟨fun e => hK_nr x.1 hxK nrx (by subst e; exact xy),
          fun e => hnw2 x.1 ⟨hxK, nrx⟩ nmx (by subst e; exact xy),
          fun e => hK_nw3 x.1 hxK nrx (by subst e; exact xy),
          fun e => hK_nw4 x.1 hxK nrx (by subst e; exact xy)⟩)
      hno3 hno4 hno2

/-! ## Step A1: `FFHH.generic_no_R3_when_P1c` -/

theorem generic_no_R3_when_P1c (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂)
    (hp1c : 1 ≤ D.P₁ c)
    (hno_R_c2_w3 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₃ 2)
    (hno_R_c2_w4 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₄ 2)
    (hK_nr : ∀ u, D.K u → ¬ R u → ¬ G.adj u r)
    (hK_nw3 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃)
    (hK_nw4 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄) :
    Delivers G C r 2 ∨
    (¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₃ 2 ∧
     ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₄ 2) := by
  classical
  by_cases h34 : Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₃ 2 ∨
      Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₄ 2
  · left
    have hR_c3_win : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) (single r 1) :=
      h34.elim (fun h => (Can.deliver.2 h).trans (Can.move D.door₃.1))
        (fun h => (Can.deliver.2 h).trans (Can.move D.door₄.1))
    let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
    let K_out' : V → Prop := fun v => K_out v ∧ v ≠ c
    have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
      comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
    have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
      by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut.sub v rv).last]
      by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
      simp [onSet, rv, kv]
    have hon_c_K' : ∀ v, single c 1 v + onSet K_out' v ≤ onSet K_out v := fun v => by
      by_cases e : v = c; · subst v; simp [onSet, single, K_out, K_out', Gcut.cK, Gcut.nc]
      by_cases kv : K_out v <;> simp [onSet, single, K_out, K_out', e, kv]
    obtain ⟨a₁, b₁_0, ha₁, hb₁_0, hP₁_0⟩ := D.full_two_pairs D.f₁
    have hb1_ex : ∃ b₁, G.adj b₁ D.h₁ ∧ ∀ v, D.P₁ v = single c 2 v + single b₁ 2 v := by
      by_cases e1 : c = a₁; · subst e1; exact ⟨b₁_0, hb₁_0, hP₁_0⟩
      by_cases e2 : c = b₁_0; · subst e2; exact ⟨a₁, ha₁, fun v => by have := hP₁_0 v; omega⟩
      have := hP₁_0 c; simp [single, e1, e2] at this; omega
    obtain ⟨b₁, hb₁, hP₁⟩ := hb1_ex
    obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
    have hp2c : D.P₂ c = 0 := D.disjP12 c hp1c
    have sP2_K' : ∀ v, 1 ≤ D.P₂ v → K_out' v := fun v hv => by
      have vh2 : G.adj v D.h₂ := D.f₂.near v hv
      have kv : D.K v := D.sP₂_K j12 v hv
      have nrv : ¬ R v := fun rv => dch2 (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2).symm
      exact ⟨⟨kv, nrv⟩, fun e => by rw [e] at hv; omega⟩
    have hh1K' : K_out' D.h₁ := ⟨⟨D.K_h₁, Gcut.nh1⟩, Ne.symm dch1⟩
    have hh2K' : K_out' D.h₂ := ⟨⟨j12, Gcut.nh2⟩, Ne.symm dch2⟩
    -- If `Join K_out' h₁ h₂`, two deliveries (`hR_c3_win` + `b₁ → h₁ + full_win_with_extra f₂`)!
    by_cases j12' : Join G K_out' D.h₁ D.h₂
    · have w2 : Can G (single b₁ 2 ⊞ (onSet K_out' ⊞ D.P₂)) (single r 1) :=
        ((Can.move hb₁).left (onSet K_out' ⊞ D.P₂)).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ j12').more fun v => by simp only [addBoard]; omega)
      exact D.deliver_of_can hR_c3_win w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hck := hon_c_K' v; have hp1 := hP₁ v
        have h3 : single c 3 v = single c 1 v + single c 2 v := by by_cases e : v = c <;> simp [single, e]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    -- `U₁ := Join K_out' h₁`, `U₂ := Join K_out' h₂` are disjoint!
    let U₁ : V → Prop := Join G K_out' D.h₁
    let U₂ : V → Prop := Join G K_out' D.h₂
    have disj12 : ∀ v, U₁ v → ¬ U₂ v := fun v a b => j12' (a.trans b.symm)
    have hU1_exK : ∀ x y, U₁ x → G.adj x y → K_out y → ¬ U₁ y → y = c := fun x y hx xy ky nuy =>
      Classical.byContradiction fun yc => nuy (hx.tail xy ⟨ky, yc⟩)
    have hU2_exK : ∀ x y, U₂ x → G.adj x y → K_out y → ¬ U₂ y → y = c := fun x y hx xy ky nuy =>
      Classical.byContradiction fun yc => nuy (hx.tail xy ⟨ky, yc⟩)
    have connU1 : ∀ a b, U₁ a → U₁ b → Join G U₁ a b := fun a b ha hb =>
      (Join.in_comp ha.symm ha).trans (Join.in_comp hb (.refl hh1K'))
    have connU2 : ∀ a b, U₂ a → U₂ b → Join G U₂ a b := fun a b ha hb =>
      (Join.in_comp ha.symm ha).trans (Join.in_comp hb (.refl hh2K'))
    have sP2_U2 : ∀ v, 1 ≤ D.P₂ v → U₂ v := fun v hv =>
      (Join.refl hh2K').tail (G.symm (D.f₂.near v hv)) (sP2_K' v hv)
    have ha2U2 : U₂ a₂ := sP2_U2 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
    have hb2U2 : U₂ b₂ := sP2_U2 b₂ (by rw [hP₂ b₂]; simp [single])
    have hU1_hit_c : ∃ z, U₁ z ∧ G.adj z c := by
      obtain ⟨z, jz, zc⟩ := reach_unique_shell hKout_conn (M := U₁) (fun _ j => j.last.1) (.refl hh1K')
        ⟨Gcut.cK, Gcut.nc⟩ (fun j => j.last.2 rfl) hU1_exK
      exact ⟨z, jz.last, zc⟩
    have hU2_hit_c : ∃ z, U₂ z ∧ G.adj z c := by
      obtain ⟨z, jz, zc⟩ := reach_unique_shell hKout_conn (M := U₂) (fun _ j => j.last.1) (.refl hh2K')
        ⟨Gcut.cK, Gcut.nc⟩ (fun j => j.last.2 rfl) hU2_exK
      exact ⟨z, jz.last, zc⟩
    have sU1_c : Can G (onSet U₁ ⊞ single b₁ 2) (single c 1) := by
      obtain ⟨z, hz, zc⟩ := hU1_hit_c
      exact (((Can.move hb₁).left (onSet U₁)).trans
        ((D.send_one_from_extra (connU1 D.h₁ z (.refl hh1K') hz) zc (fun j => j.last.2 rfl)).more fun v => by
          simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
    by_cases hU2_w2 : Delivers G (onSet U₂ ⊞ D.P₂) D.w₂ 2
    · exact D.deliver_of_can hR_c3_win ((Can.deliver.2 hU2_w2).trans (Can.move D.f₂.door.1)) fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hck := hon_c_K' v; have hp1 := hP₁ v
        have h3 : single c 3 v = single c 1 v + single c 2 v := by by_cases e : v = c <;> simp [single, e]
        have hu2 : onSet U₂ v ≤ onSet K_out' v := by
          by_cases u2 : U₂ v; · simp [onSet, u2, u2.last]
          simp [onSet, u2]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    -- Run `menger2_cut_or_flow` on `U₂` (`D.P₂`) targeting `{c (1), w₁ (1)}`!
    rcases D.menger2_cut_or_flow connU2 hU2_hit_c D.f₂.four D.f₂.even sP2_U2
        (D.O_ne_r_w Gcut.cK.last).2.1 (fun j => j.last.2 rfl) (fun j => (D.O_ne_r_w j.last.1.1.last).2.1 rfl) with
      hflow | ⟨M₂_raw, q, hsubM_raw, hsP2_raw, hM_nw1_raw, hq_loc, hexM_raw, _⟩
    · -- Flow `U₂ ⊞ P₂ → c (1) ⊞ w₁ (1)`: `c (1) + single c 2 + R ⊞ P₃₄` wins #1, `w₁ (1) + b₁, h₁` wins #2!
      have w1_step : Can G (single c 1 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2)) (single r 1) :=
        hR_c3_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega
      have w2_step : Can G (single D.w₁ 1 ⊞ (single b₁ 2 ⊞ single D.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (LeafFiveProof.can_half_door hb₁ D.f₁.hw)
      refine Can.deliver.1 ((hflow.left ((onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) ⊞
          (single b₁ 2 ⊞ single D.h₁ 1))).trans
        (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
          simp only [addBoard]; omega) |>.more fun v => ?_)
      have hc := D.cover v; have hkr := hcov_KR v; have hp1 := hP₁ v
      have hon : onSet U₂ v + single D.h₁ 1 v ≤ onSet K_out v := by
        by_cases e : v = D.h₁; · subst v; simp [onSet, single, disj12 D.h₁ (.refl hh1K'), K_out, D.K_h₁, Gcut.nh1]
        by_cases u2 : U₂ v; · simp [onSet, single, e, u2, u2.last.1]
        simp [onSet, single, e, u2]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
    · -- Cut `(M₂_raw, q)`: first prove `h₂ ∈ M₂_raw`!
      have hh2_raw : M₂_raw D.h₂ := Classical.byContradiction fun nh2 => by
        have ha2_raw : M₂_raw a₂ := hsP2_raw a₂ (by rw [hP₂ a₂]; simp [single]; omega)
        have hq_eq : D.h₂ = q := hexM_raw a₂ D.h₂ ha2_raw ha₂ (.inl (.refl hh2K')) nh2
        let A₂ : V → Prop := Join G M₂_raw a₂
        have nrA : ¬ A₂ r := fun j => (D.O_ne_r_w (hsubM_raw r j.last).last.1.1.last).1 rfl
        obtain ⟨x, z, hx, nz, xz, zh2, _⟩ := cutless_of_two D.conn A₂ D.h₂ (D.O_ne_r_w D.O_h₂).1
          ⟨a₂, .refl ha2_raw⟩ nrA (fun _ _ => id)
        have nOz : ¬ D.O z := fun oz => by
          have kz : D.K z := (hsubM_raw x hx.last).last.1.1.tail xz oz
          by_cases rz : R z
          · exact (hsubM_raw x hx.last).last.2 (Gcut.exitK z x rz (G.symm xz) (hsubM_raw x hx.last).last.1.1 (hsubM_raw x hx.last).last.1.2)
          · have mz : M₂_raw z := Classical.byContradiction fun nmz => by
              by_cases zc : z = c
              · exact zh2 ((hexM_raw x z hx.last xz (.inr zc) nmz).trans hq_eq.symm)
              · exact zh2 ((hexM_raw x z hx.last xz (.inl ((hsubM_raw x hx.last).tail xz ⟨⟨kz, rz⟩, zc⟩)) nmz).trans hq_eq.symm)
            exact nz (hx.tail xz mz)
        have cz : C z = 0 := (D.not_O_iff_zero z).1 nOz
        rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
        · exact absurd xz (hK_nr x (hsubM_raw x hx.last).last.1.1 (hsubM_raw x hx.last).last.1.2)
        · exact absurd xz (hM_nw1_raw x hx.last)
        · have sA_w2 : Can G (onSet A₂ ⊞ single a₂ 2) (single D.w₂ 1) :=
            D.send_one_from_comp (Join.in_comp hx (.refl ha2_raw)) xz
              (fun j => (D.O_ne_r_w (hsubM_raw _ j.last).last.1.1.last).2.2.1 rfl)
          refine hU2_w2 (Can.deliver.1 (((sA_w2.add (LeafFiveProof.can_half_door hb₂ D.f₂.hw)).less fun v => by
            by_cases e : v = D.w₂ <;> simp [addBoard, single, e]).more fun v => ?_))
          have hp2 := hP₂ v
          have hA : onSet A₂ v + single D.h₂ 1 v ≤ onSet U₂ v := by
            by_cases e : v = D.h₂
            · subst v; have na : ¬ A₂ D.h₂ := fun j => nh2 j.last; simp [onSet, single, na, U₂, Join.refl hh2K']
            · by_cases av : A₂ v; · simp [onSet, single, e, av, hsubM_raw v av.last]
              simp [onSet, single, e, av]
          simp only [addBoard]; omega
        · exact absurd xz (hK_nw3 x (hsubM_raw x hx.last).last.1.1 (hsubM_raw x hx.last).last.1.2)
        · exact absurd xz (hK_nw4 x (hsubM_raw x hx.last).last.1.1 (hsubM_raw x hx.last).last.1.2)
      let M₂ : V → Prop := Join G M₂_raw D.h₂
      have hsubM : ∀ v, M₂ v → U₂ v := fun v hv => hsubM_raw v hv.last
      have hM_nw1 : ∀ a, M₂ a → ¬ G.adj a D.w₁ := fun a ha => hM_nw1_raw a ha.last
      have ha2M : M₂ a₂ := (Join.refl hh2_raw).tail (G.symm ha₂) (hsP2_raw a₂ (by rw [hP₂ a₂]; simp [single]; omega))
      have hb2M : M₂ b₂ := (Join.refl hh2_raw).tail (G.symm hb₂) (hsP2_raw b₂ (by rw [hP₂ b₂]; simp [single]))
      have nqM : ¬ M₂ q := fun h => hq_loc.elim (fun e => (hsubM q h).last.2 e) (fun k => k.2 h.last)
      have hM_exU2 : ∀ a b, M₂ a → G.adj a b → (U₂ b ∨ b = c) → ¬ M₂ b → b = q := fun a b ha ab kb nmb =>
        hexM_raw a b ha.last ab kb fun mb => nmb (ha.tail ab mb)
      have hM_ex : ∀ a b, M₂ a → G.adj a b → M₂ b ∨ b = q ∨ b = D.w₂ := fun a b ha ab => by
        by_cases mb : M₂ b; · exact .inl mb
        by_cases ob : D.O b
        · have kb : D.K b := (hsubM a ha).last.1.1.tail ab ob
          by_cases rb : R b
          · exact absurd (Gcut.exitK b a rb (G.symm ab) (hsubM a ha).last.1.1 (hsubM a ha).last.1.2) (hsubM a ha).last.2
          · by_cases bc : b = c; · exact .inr (.inl (hM_exU2 a b ha ab (.inr bc) mb))
            exact .inr (.inl (hM_exU2 a b ha ab (.inl ((hsubM a ha).tail ab ⟨⟨kb, rb⟩, bc⟩)) mb))
        · have cz : C b = 0 := (D.not_O_iff_zero b).1 ob
          rcases D.only_zero b cz with rfl | rfl | rfl | rfl | rfl
          · exact absurd ab (hK_nr a (hsubM a ha).last.1.1 (hsubM a ha).last.1.2)
          · exact absurd ab (hM_nw1 a ha)
          · exact .inr (.inr rfl)
          · exact absurd ab (hK_nw3 a (hsubM a ha).last.1.1 (hsubM a ha).last.1.2)
          · exact absurd ab (hK_nw4 a (hsubM a ha).last.1.1 (hsubM a ha).last.1.2)
      have hM_no_w2 : ¬ Delivers G (onSet M₂ ⊞ D.P₂) D.w₂ 2 := fun hd =>
        hU2_w2 (Can.deliver.1 ((Can.deliver.2 hd).more fun v => by
          by_cases mv : M₂ v; · simp [addBoard, onSet, mv, hsubM v mv]
          simp [addBoard, onSet, mv]))
      have hq_nw2 : q ≠ D.w₂ := hq_loc.elim (fun e => e ▸ (D.O_ne_r_w Gcut.cK.last).2.2.1) (fun k => (D.O_ne_r_w k.1.last.1.1.last).2.2.1)
      have hS2_q : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) (single q 1) :=
        (D.cut_M1_half_to_q D.f₂ (fun v => by have := hP₂ v; omega) ha₂ hb₂ (.refl hh2_raw) ha2M nqM hq_nw2
          (fun v hv => (hsubM v hv).last.1.1.last) hM_ex).resolve_left fun hw => hM_no_w2 (Can.deliver.1 hw)
      -- `U₂ \ {h₂} ⊞ single a₂ 2 → c (1)`!
      have hS2_c : Can G (onSet (fun v => U₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2) (single c 1) := by
        rcases hq_loc with rfl | ⟨hqU2, _⟩
        · exact hS2_q.more fun v => by
            by_cases mv : M₂ v ∧ v ≠ D.h₂; · simp [addBoard, onSet, mv, hsubM v mv.1]
            simp [addBoard, onSet, mv]
        · obtain ⟨zc, jzc, zcc⟩ := hU2_hit_c
          have hnoM_conn : ∀ a b, (U₂ a ∧ ¬ M₂ a) → (U₂ b ∧ ¬ M₂ b) → Join G (fun v => U₂ v ∧ ¬ M₂ v) a b :=
            fun a b ha hb => comp_compl_of_shell_one connU2 (fun x y hx xy ky nmy => hM_exU2 x y hx xy (.inl ky) nmy) ha.1 ha.2 hb.1 hb.2
          have nzcM : ¬ M₂ zc := fun mzc =>
            hqU2.last.2 (hM_exU2 zc c mzc zcc (.inr rfl) (fun h => (hsubM c h).last.2 rfl)).symm
          exact ((hS2_q.left (onSet (fun v => U₂ v ∧ ¬ M₂ v))).trans
            ((D.send_one_from_extra (hnoM_conn q zc ⟨hqU2, nqM⟩ ⟨jzc, nzcM⟩) zcc (fun h => h.1.last.2 rfl)).more fun v => by
              simp only [addBoard]; omega)).more fun v => by
            have h1 : onSet (fun x => M₂ x ∧ x ≠ D.h₂) v + onSet (fun x => U₂ x ∧ ¬ M₂ x) v ≤ onSet (fun x => U₂ x ∧ x ≠ D.h₂) v := by
              by_cases e : v = D.h₂; · subst v; simp [onSet, show M₂ D.h₂ from .refl hh2_raw]
              by_cases mv : M₂ v; · simp [onSet, e, mv, hsubM v mv]
              by_cases u2 : U₂ v <;> simp [onSet, e, mv, u2]
            simp only [addBoard]; omega
      -- Clear `(K_out \ M₂) ~ w₂` (works identically for `q ≠ c` and `q = c`!)
      by_cases hKnoM_w2 : ∃ u, K_out u ∧ ¬ M₂ u ∧ G.adj u D.w₂
      · obtain ⟨u, huK, nuM, uw2⟩ := hKnoM_w2
        by_cases huU2 : U₂ u
        · have hqU2 : U₂ q := hq_loc.elim (fun e => by
            have hnoM : ∀ v, U₂ v → M₂ v := fun v kv => Classical.byContradiction fun nmv => by
              obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn connU2 (.refl hh2K') (.refl hh2_raw) kv nmv
              exact kb.last.2 (e ▸ hM_exU2 a b ma ab (.inl kb) nmb)
            exact absurd (hnoM u huU2) nuM) (fun k => k.1)
          have hnoM_conn : Join G (fun v => U₂ v ∧ ¬ M₂ v) q u :=
            comp_compl_of_shell_one connU2 (fun x y hx xy ky nmy => hM_exU2 x y hx xy (.inl ky) nmy) hqU2 nqM huU2 nuM
          have s_w2 : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ onSet (fun v => U₂ v ∧ ¬ M₂ v)) (single D.w₂ 1) :=
            (hS2_q.left (onSet (fun v => U₂ v ∧ ¬ M₂ v))).trans
              ((D.send_one_from_extra hnoM_conn uw2 (fun h => (D.O_ne_r_w h.1.last.1.1.last).2.2.1 rfl)).more fun v => by
                simp only [addBoard]; omega)
          have w2 : Can G (onSet (fun v => M₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2 ⊞ onSet (fun v => U₂ v ∧ ¬ M₂ v) ⊞
              (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 s_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          exact D.deliver_of_can hR_c3_win w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hck := hon_c_K' v; have hp1 := hP₁ v; have hp2 := hP₂ v
            have h3 : single c 3 v = single c 1 v + single c 2 v := by by_cases e : v = c <;> simp [single, e]
            have hU2s : onSet (fun x => M₂ x ∧ x ≠ D.h₂) v + onSet (fun x => U₂ x ∧ ¬ M₂ x) v + single D.h₂ 1 v ≤ onSet K_out' v := by
              by_cases e : v = D.h₂; · subst v; simp [onSet, single, hh2K', show M₂ D.h₂ from .refl hh2_raw]
              by_cases mv : M₂ v; · simp [onSet, single, e, mv, (hsubM v mv).last]
              by_cases u2 : U₂ v; · simp [onSet, single, e, mv, u2, u2.last]
              simp [onSet, single, e, mv, u2]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · by_cases huU1 : U₁ u
          · have sU1_w2 : Can G (onSet U₁ ⊞ single b₁ 2) (single D.w₂ 1) :=
              (((Can.move hb₁).left (onSet U₁)).trans
                ((D.send_one_from_extra (connU1 D.h₁ u (.refl hh1K') huU1) uw2
                  (fun j => (D.O_ne_r_w j.last.1.1.last).2.2.1 rfl)).more fun v => by simp only [addBoard]; omega)).more fun v => by
                    simp only [addBoard]; omega
            have w2 : Can G (onSet U₁ ⊞ single b₁ 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
              LeafFiveProof.can_join_door D.f₂.door.1 sU1_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
            exact D.deliver_of_can hR_c3_win w2 fun v => by
              have hc := D.cover v; have hkr := hcov_KR v; have hck := hon_c_K' v; have hp1 := hP₁ v; have hp2 := hP₂ v
              have h3 : single c 3 v = single c 1 v + single c 2 v := by by_cases e : v = c <;> simp [single, e]
              have hon : onSet U₁ v + single D.h₂ 1 v ≤ onSet K_out' v := by
                by_cases e : v = D.h₂
                · subst v; have nu1 : ¬ U₁ D.h₂ := fun h => disj12 D.h₂ h (.refl hh2K')
                  simp [onSet, single, nu1, hh2K']
                by_cases u1 : U₁ v; · simp [onSet, single, e, u1, u1.last]
                simp [onSet, single, e, u1]
              unfold FFHH.O at hkr; simp only [addBoard]; omega
          · -- `u = c` or `u ∈ K_out' \ (U₁ ∪ U₂)`: first delivery builds `c (3)` from `sU1_c + hS2_c + c (1)` → `hR_c3_win`; second delivery uses `single c 2 → Z_u → w₂ + b₂, h₂`!
            have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1 ⊞
                (onSet U₁ ⊞ single b₁ 2) ⊞ (onSet (fun v => U₂ v ∧ v ≠ D.h₂) ⊞ single a₂ 2)) (single r 1) :=
              (((sU1_c.add hS2_c).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1)).trans
                (hR_c3_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
                  simp only [addBoard]; omega
            by_cases uc : u = c
            · subst u
              have w2 : Can G (single c 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
                LeafFiveProof.can_join_door D.f₂.door.1 (Can.move uw2) (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
              exact D.deliver_of_can w1 w2 fun v => by
                have hc := D.cover v; have hkr := hcov_KR v; have hck := hon_c_K' v; have hp1 := hP₁ v; have hp2 := hP₂ v
                have h12 : onSet U₁ v + onSet (fun x => U₂ x ∧ x ≠ D.h₂) v + single D.h₂ 1 v ≤ onSet K_out' v := by
                  by_cases e : v = D.h₂
                  · subst v; have nu1 : ¬ U₁ D.h₂ := fun h => disj12 D.h₂ h (.refl hh2K')
                    simp [onSet, single, nu1, hh2K']
                  by_cases u1 : U₁ v; · simp [onSet, single, e, u1, disj12 v u1, u1.last]
                  by_cases u2 : U₂ v; · simp [onSet, single, e, u1, u2, u2.last]
                  simp [onSet, single, e, u1, u2]
                unfold FFHH.O at hkr; simp only [addBoard]; omega
            · let Zu : V → Prop := Join G K_out' u
              have disjZ1 : ∀ v, Zu v → ¬ U₁ v := fun v a b => huU1 (b.trans a.symm)
              have disjZ2 : ∀ v, Zu v → ¬ U₂ v := fun v a b => huU2 (b.trans a.symm)
              obtain ⟨z, jz, zc⟩ := reach_unique_shell hKout_conn (M := Zu) (fun _ j => j.last.1) (.refl ⟨huK, uc⟩)
                ⟨Gcut.cK, Gcut.nc⟩ (fun j => j.last.2 rfl) fun x y hx xy ky nzy =>
                  Classical.byContradiction fun yc => nzy (hx.tail xy ⟨ky, yc⟩)
              have sc_w2 : Can G (single c 2 ⊞ onSet Zu) (single D.w₂ 1) :=
                (((Can.move (G.symm zc)).left (onSet Zu)).trans
                  ((D.send_one_from_extra jz.symm uw2 (fun j => (D.O_ne_r_w j.last.1.1.last).2.2.1 rfl)).more fun v => by
                    simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
              have w2 : Can G (single c 2 ⊞ onSet Zu ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
                LeafFiveProof.can_join_door D.f₂.door.1 sc_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
              exact D.deliver_of_can w1 w2 fun v => by
                have hc := D.cover v; have hkr := hcov_KR v; have hck := hon_c_K' v; have hp1 := hP₁ v; have hp2 := hP₂ v
                have h12 : onSet U₁ v + onSet (fun x => U₂ x ∧ x ≠ D.h₂) v + single D.h₂ 1 v + onSet Zu v ≤ onSet K_out' v := by
                  by_cases e : v = D.h₂
                  · subst v; have nz : ¬ Zu D.h₂ := fun j => disjZ2 D.h₂ j (.refl hh2K')
                    have nu1 : ¬ U₁ D.h₂ := fun h => disj12 D.h₂ h (.refl hh2K')
                    simp [onSet, single, nu1, nz, hh2K']
                  · by_cases zv : Zu v; · simp [onSet, single, e, zv, disjZ1 v zv, disjZ2 v zv, zv.last]
                    by_cases u1 : U₁ v; · simp [onSet, single, e, zv, u1, disj12 v u1, u1.last]
                    by_cases u2 : U₂ v; · simp [onSet, single, e, zv, u1, u2, u2.last]
                    simp [onSet, single, e, zv, u1, u2]
                unfold FFHH.O at hkr; simp only [addBoard]; omega
      -- Now `(K_out \ M₂) ≁ w₂`! Split on `q = c` vs `q ≠ c`!
      have hnw2 : ∀ u, K_out u → ¬ M₂ u → ¬ G.adj u D.w₂ := fun u ku nm uw => hKnoM_w2 ⟨u, ku, nm, uw⟩
      have wr := D.w_ne_r
      let rS : {v // D.S v} := ⟨r, D.S_r⟩
      let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩; let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
      let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩; let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
      let cS : {v // D.S v} := ⟨c, .inl Gcut.cK⟩
      let a2S : {v // D.S v} := ⟨a₂, .inl (hsubM a₂ ha2M).last.1.1⟩
      let P34S : Board {v // D.S v} := fun x => single D.x₃ 2 x.1 + single D.x₄ 2 x.1
      have dne : ∀ {a b : {v // D.S v}}, a.1 ≠ b.1 → a ≠ b := fun h e => h (congrArg Subtype.val e)
      have hP34_mass : mass D.subGraph P34S = 4 := by
        have hm := D.subGraph_mass (f := fun v => single D.x₃ 2 v + single D.x₄ 2 v) fun v nsv => by
          have n3 : v ≠ D.x₃ := fun e => nsv (.inl (e ▸ Gcut.sub _ Gcut.x3))
          have n4 : v ≠ D.x₄ := fun e => nsv (.inl (e ▸ Gcut.sub _ Gcut.x4))
          simp [single, n3, n4]
        rw [show mass D.subGraph P34S = mass G (fun v => single D.x₃ 2 v + single D.x₄ 2 v) from hm]
        change total G.verts (fun v => single D.x₃ 2 v + single D.x₄ 2 v) = 4
        rw [total_add]; have m3 : total G.verts (single D.x₃ 2) = 2 := mass_single (G := G) D.x₃ 2
        have m4 : total G.verts (single D.x₄ 2) = 2 := mass_single (G := G) D.x₄ 2; omega
      have hno3 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 1) w3S 2 := fun hd =>
        hno_R_c2_w3 (D.subGraph_delivers (fun x => by
          simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]
          by_cases e : x.1 = c <;> simp [single, e] <;> omega) hd)
      have hno4 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 1) w4S 2 := fun hd =>
        hno_R_c2_w4 (D.subGraph_delivers (fun x => by
          simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]
          by_cases e : x.1 = c <;> simp [single, e] <;> omega) hd)
      rcases hq_loc with hqc | ⟨hqU2, _⟩
      · subst q
        -- `q = c` ⇒ `M₂ = U₂`! Check `weak_pair_add_two` on `U₂`, then `single_cut_c_contradiction`!
        have hM_eq_U2 : ∀ v, U₂ v → M₂ v := fun v kv => Classical.byContradiction fun nmv => by
          obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn connU2 (.refl hh2K') (.refl hh2_raw) kv nmv
          exact kb.last.2 (hM_exU2 a b ma ab (.inl kb) nmb)
        by_cases hdel_add2 : Delivers G (onSet U₂ ⊞ single a₂ 2 ⊞ single c 2) D.w₂ 2
        · obtain ⟨S₁, S₂, subS1, subS2, disjS, hS1_c, hS2_w2⟩ := weak_pair_add_two D.conn D.f₂
            (fun v => by have := hP₂ v; omega) ha₂ hb₂ (.refl hh2K') ha2U2 hb2U2 (fun j => j.last.2 rfl)
            (D.O_ne_r_w Gcut.cK.last).2.2.1 (fun v hv => ⟨(D.O_ne_r_w hv.last.1.1.last).1, (D.O_ne_r_w hv.last.1.1.last).2.2.1⟩)
            (fun u v hu uv => by
              rcases hM_ex u v (hM_eq_U2 u hu) uv with mv | vc | vw
              · exact .inl (hsubM v mv)
              · exact .inr (.inl vc)
              · exact .inr (.inr vw)) hU2_w2 hdel_add2
          have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1 ⊞
              (onSet U₁ ⊞ single b₁ 2) ⊞ (onSet S₁ ⊞ single a₂ 2)) (single r 1) :=
            (((sU1_c.add hS1_c).left (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 1)).trans
              (hR_c3_win.more fun v => by by_cases e : v = c <;> simp [addBoard, single, e] <;> omega)).more fun v => by
                simp only [addBoard]; omega
          have w2 : Can G (onSet S₂ ⊞ single c 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 hS2_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
          exact D.deliver_of_can w1 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hck := hon_c_K' v; have hp1 := hP₁ v; have hp2 := hP₂ v
            have hon : onSet U₁ v + onSet S₁ v + onSet S₂ v + single D.h₂ 1 v ≤ onSet K_out' v := by
              by_cases e : v = D.h₂
              · subst v; have n1 : ¬ S₁ D.h₂ := fun h => (subS1 _ h).2 rfl
                have n2 : ¬ S₂ D.h₂ := fun h => (subS2 _ h).2 rfl
                have nu1 : ¬ U₁ D.h₂ := fun h => disj12 D.h₂ h (.refl hh2K')
                simp [onSet, single, nu1, n1, n2, hh2K']
              · by_cases u1 : U₁ v
                · have n1 : ¬ S₁ v := fun h => disj12 v u1 (subS1 v h).1
                  have n2 : ¬ S₂ v := fun h => disj12 v u1 (subS2 v h).1
                  simp [onSet, single, e, u1, n1, n2, u1.last]
                · by_cases s1 : S₁ v; · simp [onSet, single, e, u1, s1, disjS v s1, (subS1 v s1).1.last]
                  by_cases s2 : S₂ v; · simp [onSet, single, e, u1, s1, s2, (subS2 v s2).1.last]
                  simp [onSet, single, e, u1, s1, s2]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · exfalso
          let Rest : V → Prop := fun v => K_out' v ∧ ¬ U₂ v
          let DA : {v // D.S v} → Prop := fun x => x = w3S ∨ x = w4S
          let DB : {v // D.S v} → Prop := fun x => x = w2S
          let DR : {v // D.S v} → Prop := fun x => x = w1S
          refine single_cut_c_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
            (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := cS) (b := a2S)
            (A := fun x => R x.1) (B_set := fun x => U₂ x.1) (Rest := fun x => Rest x.1)
            (DA := DA) (DB := DB) (DR := DR) (P_A := P34S)
            (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
            (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2)
            (fun x => ⟨fun h => by rcases h with h | h | h | h; exact .inr (.inr h); exact .inr (.inl h); exact .inl (.inl h); exact .inl (.inr h),
              fun h => by rcases h with (h | h) | h | h; exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h)); exact .inr (.inl h); exact .inl h⟩)
            (fun x ha hb => ha.elim (fun e => dne D.dw₂₃ (e ▸ hb).symm) (fun e => dne D.dw₂₄ (e ▸ hb).symm))
            (fun x ha hr => ha.elim (fun e => dne D.dw₁₃ (e ▸ hr).symm) (fun e => dne D.dw₁₄ (e ▸ hr).symm))
            (fun x hb hr => dne D.dw₁₂ (hr.symm.trans hb))
            (fun x rx => have h := D.O_ne_r_w (Gcut.sub x.1 rx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
            (fun x ux => have h := D.O_ne_r_w ux.last.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
            (fun x rx => have h := D.O_ne_r_w rx.1.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
            (have h := D.O_ne_r_w Gcut.cK.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2,
              Gcut.nc, fun u => u.last.2 rfl, fun rs => rs.1.2 rfl, fun cr => hK_nr c Gcut.cK Gcut.nc cr⟩)
            (fun x xr xw1 xw2 xw3 xw4 xc => by
              have hxK : D.K x.1 := D.sub_eq_K xr xw1 xw2 xw3 xw4
              by_cases rx : R x.1; · exact .inl rx
              by_cases ux : U₂ x.1; · exact .inr (.inl ux)
              exact .inr (.inr ⟨⟨⟨hxK, rx⟩, fun e => xc (Subtype.ext e)⟩, ux⟩))
            (fun x rx ux => ux.last.1.2 rx) (fun x rx rs => rs.1.1.2 rx) (fun x ux rs => rs.2 ux)
            (fun x hx => by
              by_cases e3 : x.1 = D.x₃; · exact e3 ▸ Gcut.x3
              by_cases e4 : x.1 = D.x₄; · exact e4 ▸ Gcut.x4
              simp [P34S, single, e3, e4] at hx)
            hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
            ha2U2
            (fun x y rx xy => by
              rcases GoodCut6A.ex_all D Gcut x.1 y.1 rx xy with h | h | h | h
              · exact .inl h
              · exact .inr (.inl (Subtype.ext h))
              · exact .inr (.inr (.inl (Subtype.ext h)))
              · exact .inr (.inr (.inr (Subtype.ext h))))
            (fun x y ux xy => by
              rcases hM_ex x.1 y.1 (hM_eq_U2 x.1 ux) xy with mv | vc | vw
              · exact .inl (hsubM y.1 mv)
              · exact .inr (.inl (Subtype.ext vc))
              · exact .inr (.inr (Subtype.ext vw)))
            (fun x y rx xy => by
              by_cases oy : D.O y.1
              · have ky : D.K y.1 := rx.1.1.1.tail xy oy
                by_cases ry : R y.1
                · exact absurd (Gcut.exitK y.1 x.1 ry (G.symm xy) rx.1.1.1 rx.1.1.2) rx.1.2
                by_cases yc : y.1 = c; · exact .inr (.inl (Subtype.ext yc))
                have nu2 : ¬ U₂ y.1 := fun u2y => rx.2 (u2y.tail (G.symm xy) rx.1)
                exact .inl ⟨⟨⟨ky, ry⟩, yc⟩, nu2⟩
              · have cz : C y.1 = 0 := (D.not_O_iff_zero y.1).1 oy
                have hxy : G.adj x.1 y.1 := xy
                rcases D.only_zero y.1 cz with e | e | e | e | e
                · rw [e] at hxy; exact absurd hxy (hK_nr x.1 rx.1.1.1 rx.1.1.2)
                · exact .inr (.inr (Subtype.ext e))
                · rw [e] at hxy; exact absurd hxy (hnw2 x.1 rx.1.1 (fun m => rx.2 (hsubM x.1 m)))
                · rw [e] at hxy; exact absurd hxy (hK_nw3 x.1 rx.1.1.1 rx.1.1.2)
                · rw [e] at hxy; exact absurd hxy (hK_nw4 x.1 rx.1.1.1 rx.1.1.2))
            (fun w hw => hw.elim (fun e => by subst w; exact hno3) (fun e => by subst w; exact hno4))
            (fun w hw hd => by
              subst w
              exact hdel_add2 (D.subGraph_delivers (fun x => by
                simp only [addBoard, onSet, D.single_sub_eq, a2S, cS]; omega) hd))
      · -- `q ≠ c` (`q ∈ U₂ \ M₂`): close by `case_h1_q_ne_h1_contradiction` on `D.subGraph`!
        exfalso
        let qS : {v // D.S v} := ⟨q, .inl hqU2.last.1.1⟩
        have ncM : ¬ M₂ c := fun m => (hsubM c m).last.2 rfl
        have hno2 : ¬ Delivers D.subGraph (onSet (fun x => M₂ x.1) ⊞ single a2S 2 ⊞ single qS 1) w2S 2 :=
          not_delivers_one_pair_one_extra (G := D.subGraph) (M := fun x => M₂ x.1) (a := a2S) (q := qS) (w := w2S)
            ha2M nqM (fun h => (D.O_ne_r_w (hsubM D.w₂ h).last.1.1.last).2.2.1 rfl) (dne hq_nw2)
        refine case_h1_q_ne_h1_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
          (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (h₁ := cS) (q := qS) (a₂ := a2S)
          (R := fun x => R x.1) (M₂ := fun x => M₂ x.1) (P₃₄ := P34S)
          (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
          (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne hqU2.last.2.symm)
          (fun x rx => have h := D.O_ne_r_w (Gcut.sub x.1 rx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
          (fun x mx => have h := D.O_ne_r_w (hsubM x.1 mx).last.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
          (have h := D.O_ne_r_w Gcut.cK.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nc, ncM⟩)
          (have h := D.O_ne_r_w hqU2.last.1.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hqU2.last.1.2, nqM⟩)
          (fun x rx mx => (hsubM x.1 mx).last.1.2 rx)
          (fun x hx => by
            by_cases e3 : x.1 = D.x₃; · exact e3 ▸ Gcut.x3
            by_cases e4 : x.1 = D.x₄; · exact e4 ▸ Gcut.x4
            simp [P34S, single, e3, e4] at hx)
          hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
          ha2M
          (fun x y rx xy => by
            rcases GoodCut6A.ex_all D Gcut x.1 y.1 rx xy with h | h | h | h
            · exact .inl h
            · exact .inr (.inl (Subtype.ext h))
            · exact .inr (.inr (.inl (Subtype.ext h)))
            · exact .inr (.inr (.inr (Subtype.ext h))))
          (fun x y mx xy => by
            rcases hM_ex x.1 y.1 mx xy with h | h | h
            · exact .inl h
            · exact .inr (.inl (Subtype.ext h))
            · exact .inr (.inr (Subtype.ext h)))
          (fun y cy => ⟨fun e => hK_nr c Gcut.cK Gcut.nc (by subst e; exact cy),
            fun e => hnw2 c ⟨Gcut.cK, Gcut.nc⟩ ncM (by subst e; exact cy),
            fun e => hK_nw3 c Gcut.cK Gcut.nc (by subst e; exact cy),
            fun e => hK_nw4 c Gcut.cK Gcut.nc (by subst e; exact cy)⟩)
          (fun y qy => ⟨fun e => hK_nr q hqU2.last.1.1 hqU2.last.1.2 (by subst e; exact qy),
            fun e => hnw2 q hqU2.last.1 nqM (by subst e; exact qy),
            fun e => hK_nw3 q hqU2.last.1.1 hqU2.last.1.2 (by subst e; exact qy),
            fun e => hK_nw4 q hqU2.last.1.1 hqU2.last.1.2 (by subst e; exact qy)⟩)
          (fun x y xr xw1 xw2 xw3 xw4 nrx nmx _ _ xy => by
            have hxK : D.K x.1 := D.sub_eq_K xr xw1 xw2 xw3 xw4
            exact ⟨fun e => hK_nr x.1 hxK nrx (by subst e; exact xy),
              fun e => hnw2 x.1 ⟨hxK, nrx⟩ nmx (by subst e; exact xy),
              fun e => hK_nw3 x.1 hxK nrx (by subst e; exact xy),
              fun e => hK_nw4 x.1 hxK nrx (by subst e; exact xy)⟩)
          hno3 hno4 hno2
  · exact .inr ⟨fun h => h34 (.inl h), fun h => h34 (.inr h)⟩

end FFHH
end Seven
#print axioms Seven.FFHH.generic_c_sep_h1_h2
#print axioms Seven.FFHH.generic_no_R3_when_P1c
