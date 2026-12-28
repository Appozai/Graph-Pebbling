import SevenLeafSixSixA5

/-! # Shape `6A` (`FFHH`) — Part 6: Subcase A Closure & `FFHH.delivers_two` (CLOSES ALL OF 6A)

    1. `shell_submod`: 10-line pointwise vertex-boundary submodularity.
    2. `FFHH.extract_no_w1_A` (Step A2): Extracts a union of `Pass`-components `U ⊆ K_out \ {h₁, h₂}`
       holding `c` and `supp P₂` with `U ≁ w₁` (or wins directly).
    3. `FFHH.case_c_generic_subcaseA` (Step A3): Intersects `U₁` (`D`) and `U₂` (`D.swap12`) to close
       Subcase A via `L6_general_M_contradiction` (`1 ≤ P₁ c ∨ 1 ≤ P₂ c`) or `L8_two_cut_contradiction`
       (`P₁ c = P₂ c = 0`).
    4. `FFHH.case_c_generic` and **`FFHH.delivers_two`**: Unconditional universal closure of Shape `6A`! -/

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

private theorem shell_submod {P A B : V → Prop} :
    sites G (fun w => ¬ (A w ∨ B w) ∧ P w ∧ ∃ u, (A u ∨ B u) ∧ G.adj u w) +
    sites G (fun w => ¬ (A w ∧ B w) ∧ P w ∧ ∃ u, (A u ∧ B u) ∧ G.adj u w) ≤
    sites G (fun w => ¬ A w ∧ P w ∧ ∃ u, A u ∧ G.adj u w) +
    sites G (fun w => ¬ B w ∧ P w ∧ ∃ u, B u ∧ G.adj u w) := by
  classical
  unfold sites; rw [← total_add, ← total_add]
  refine total_le_total fun w _ => ?_
  by_cases aw : A w
  · by_cases bw : B w
    · have n1 : ¬ (¬ (A w ∨ B w) ∧ P w ∧ ∃ u, (A u ∨ B u) ∧ G.adj u w) := fun h => h.1 (.inl aw)
      have n2 : ¬ (¬ (A w ∧ B w) ∧ P w ∧ ∃ u, (A u ∧ B u) ∧ G.adj u w) := fun h => h.1 ⟨aw, bw⟩
      simp only [if_neg n1, if_neg n2]; omega
    · have n1 : ¬ (¬ (A w ∨ B w) ∧ P w ∧ ∃ u, (A u ∨ B u) ∧ G.adj u w) := fun h => h.1 (.inl aw)
      by_cases h2 : ¬ (A w ∧ B w) ∧ P w ∧ ∃ u, (A u ∧ B u) ∧ G.adj u w
      · have hb : ¬ B w ∧ P w ∧ ∃ u, B u ∧ G.adj u w := by
          obtain ⟨_, pw, u, ⟨_, bu⟩, uw⟩ := h2; exact ⟨bw, pw, u, bu, uw⟩
        simp only [if_neg n1, if_pos h2, if_pos hb]; omega
      · simp only [if_neg n1, if_neg h2]; omega
  · by_cases bw : B w
    · have n1 : ¬ (¬ (A w ∨ B w) ∧ P w ∧ ∃ u, (A u ∨ B u) ∧ G.adj u w) := fun h => h.1 (.inr bw)
      by_cases h2 : ¬ (A w ∧ B w) ∧ P w ∧ ∃ u, (A u ∧ B u) ∧ G.adj u w
      · have ha : ¬ A w ∧ P w ∧ ∃ u, A u ∧ G.adj u w := by
          obtain ⟨_, pw, u, ⟨au, _⟩, uw⟩ := h2; exact ⟨aw, pw, u, au, uw⟩
        simp only [if_neg n1, if_pos h2, if_pos ha]; omega
      · simp only [if_neg n1, if_neg h2]; omega
    · by_cases h2 : ¬ (A w ∧ B w) ∧ P w ∧ ∃ u, (A u ∧ B u) ∧ G.adj u w
      · have ha : ¬ A w ∧ P w ∧ ∃ u, A u ∧ G.adj u w := by
          obtain ⟨_, pw, u, ⟨au, _⟩, uw⟩ := h2; exact ⟨aw, pw, u, au, uw⟩
        have hb : ¬ B w ∧ P w ∧ ∃ u, B u ∧ G.adj u w := by
          obtain ⟨_, pw, u, ⟨_, bu⟩, uw⟩ := h2; exact ⟨bw, pw, u, bu, uw⟩
        simp only [if_pos h2, if_pos ha, if_pos hb]; split <;> omega
      · by_cases h1 : ¬ (A w ∨ B w) ∧ P w ∧ ∃ u, (A u ∨ B u) ∧ G.adj u w
        · rcases h1.2.2 with ⟨u, au | bu, uw⟩
          · have ha : ¬ A w ∧ P w ∧ ∃ u, A u ∧ G.adj u w := ⟨aw, h1.2.1, u, au, uw⟩
            simp only [if_pos h1, if_neg h2, if_pos ha]; omega
          · have hb : ¬ B w ∧ P w ∧ ∃ u, B u ∧ G.adj u w := ⟨bw, h1.2.1, u, bu, uw⟩
            simp only [if_pos h1, if_neg h2, if_pos hb]; omega
        · simp only [if_neg h1, if_neg h2]; omega

namespace FFHH
variable {C : Board V} (D : FFHH G r C)

/-! ## Step A2: `FFHH.extract_no_w1_A` -/

theorem extract_no_w1_A (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c)
    (hmax : ∀ R' c', D.GoodCut6A R' c' → sites G R' ≤ sites G R)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂) (dch3 : c ≠ D.h₃) (dch4 : c ≠ D.h₄)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2))
    (hno_R_c2_w3 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₃ 2)
    (hno_R_c2_w4 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₄ 2)
    (hno_R_c3_w3 : (1 ≤ D.P₁ c ∨ 1 ≤ D.P₂ c) → ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₃ 2)
    (hno_R_c3_w4 : (1 ≤ D.P₁ c ∨ 1 ≤ D.P₂ c) → ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₄ 2)
    (hK_nr : ∀ u, D.K u → ¬ R u → ¬ G.adj u r)
    (hK_nw3 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃)
    (hK_nw4 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄)
    (hj_h1 : Join G (fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₁) c D.h₂)
    (hj_h2 : Join G (fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₂) c D.h₁) :
    Delivers G C r 2 ∨
    ∃ U : V → Prop,
      (∀ v, U v → D.K v ∧ ¬ R v ∧ v ≠ D.h₁ ∧ v ≠ D.h₂) ∧
      U c ∧ (∀ v, 1 ≤ D.P₂ v → U v) ∧
      (∀ u, U u → ¬ G.adj u D.w₁) ∧
      (∀ u v, U u → G.adj u v → (D.K v ∧ ¬ R v ∧ v ≠ D.h₁ ∧ v ≠ D.h₂) → U v) := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let Pass : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₁ ∧ v ≠ D.h₂
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  have hcov_P12 : ∀ v, onSet Pass v + single D.h₁ 1 v + single D.h₂ 1 v ≤ onSet K_out v := fun v => by
    by_cases e1 : v = D.h₁; · subst v; simp [onSet, single, Pass, K_out, D.dh₁₂, D.K_h₁, Gcut.nh1]
    by_cases e2 : v = D.h₂; · subst v; simp [onSet, single, Pass, K_out, e1, j12, Gcut.nh2]
    by_cases kv : K_out v <;> simp [onSet, single, Pass, K_out, e1, e2, kv]
  obtain ⟨a₁_0, b₁_0, ha₁_0, hb₁_0, hP₁_0⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hcPass : Pass c := ⟨Gcut.cK, Gcut.nc, dch1, dch2⟩
  have sP1_Pass : ∀ v, 1 ≤ D.P₁ v → Pass v := fun v hv => by
    have vh1 : G.adj v D.h₁ := D.f₁.near v hv
    have kv : D.K v := D.sP₁_K v hv
    have nrv : ¬ R v := fun rv => dch1 (Gcut.exitK v D.h₁ rv vh1 D.K_h₁ Gcut.nh1).symm
    have nh1 : v ≠ D.h₁ := fun e => G.irrefl _ (e ▸ vh1)
    have nh2 : v ≠ D.h₂ := fun e => by have hc := D.cover D.h₂; rw [e] at hv; simp [onSet, D.f₂.hub] at hc; omega
    exact ⟨kv, nrv, nh1, nh2⟩
  have sP2_Pass : ∀ v, 1 ≤ D.P₂ v → Pass v := fun v hv => by
    have vh2 : G.adj v D.h₂ := D.f₂.near v hv
    have kv : D.K v := D.sP₂_K j12 v hv
    have nrv : ¬ R v := fun rv => dch2 (Gcut.exitK v D.h₂ rv vh2 j12 Gcut.nh2).symm
    have nh1 : v ≠ D.h₁ := fun e => by have hc := D.cover D.h₁; rw [e] at hv; simp [onSet, D.f₁.hub] at hc; omega
    have nh2 : v ≠ D.h₂ := fun e => G.irrefl _ (e ▸ vh2)
    exact ⟨kv, nrv, nh1, nh2⟩
  have ha2P : Pass a₂ := sP2_Pass a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2P : Pass b₂ := sP2_Pass b₂ (by rw [hP₂ b₂]; simp [single])
  have hP1_to_h1 : Can G D.P₁ (single D.h₁ 2) :=
    (((Can.move ha₁_0).add (Can.move hb₁_0)).less fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).more fun v => by
      have := hP₁_0 v; simp only [addBoard]; omega
  -- `c` reaches a neighbor of `h₂` inside `Pass`, and a neighbor of `h₁` inside `Pass`!
  obtain ⟨zh2, jzh2_0, zh2_h2⟩ := hj_h1.hit_first dch2
  have jzh2 : Join G Pass c zh2 := jzh2_0.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  obtain ⟨zh1, jzh1_0, zh1_h1⟩ := hj_h2.hit_first dch1
  have jzh1 : Join G Pass c zh1 := jzh1_0.mono fun _ h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩
  -- Helper 1: Any `M ⊆ Pass` with `M c` and `M ≁ h₂` has `1 ≤ |Shell(Pass, M)|`!
  have shell_ge1_of_c_nh2 : ∀ M : V → Prop, (∀ v, M v → Pass v) → M c → (∀ u, M u → ¬ G.adj u D.h₂) →
      1 ≤ sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) := by
    intro M hsub mc nh2
    have nzh2 : ¬ M zh2 := fun m => nh2 zh2 m zh2_h2
    have hstep : ∀ y, Join G Pass c y → ¬ M y → ∃ a b, M a ∧ Pass b ∧ ¬ M b ∧ G.adj a b := by
      intro y jy
      induction jy with
      | refl => intro nm; exact absurd mc nm
      | @tail x y jx xy py ih =>
        intro nmy
        by_cases mx : M x
        · exact ⟨x, y, mx, py, nmy, xy⟩
        · exact ih mx
    obtain ⟨a, b, ma, pb, nmb, ab⟩ := hstep zh2 jzh2 nzh2
    have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) (a := b) ⟨nmb, pb, a, ma, ab⟩
    omega
  -- Helper 2: If a `Pass`-component `A₂` holds `a₂` (or `b₂`) and misses `c` AND touches `w₂`, two deliveries.
  have win_of_A2_w2 : ∀ (a₂' b₂' : V), G.adj a₂' D.h₂ → G.adj b₂' D.h₂ →
      (∀ v, D.P₂ v = single a₂' 2 v + single b₂' 2 v) →
      ∀ (A₂ : V → Prop), (∀ v, A₂ v → Pass v) → (∀ x y, A₂ x → A₂ y → Join G A₂ x y) →
      A₂ a₂' → ¬ A₂ c → (∀ x y, A₂ x → G.adj x y → Pass y → A₂ y) →
      (∃ u, A₂ u ∧ G.adj u D.w₂) → Delivers G C r 2 := by
    intro a₂' b₂' ha₂' hb₂' hP₂' A₂ subA connA ha2A ncA clA ⟨u, huA, uw2⟩
    let Cc : V → Prop := Join G Pass c
    have disjCA : ∀ v, Cc v → ¬ A₂ v := fun v cv av => by
      have hstay : ∀ x, Join G Pass c x → ¬ A₂ x := fun x jx => by
        induction jx with
        | refl => exact ncA
        | @tail p q jp pq _ ih => intro aq; exact ih (clA q p aq (G.symm pq) jp.last)
      exact hstay v cv av
    have sCc_h1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Cc) (single D.h₁ 1) :=
      ((hR_to_c.left (onSet Cc)).trans
        ((D.send_one_from_comp (Join.in_comp jzh1 (.refl hcPass)) zh1_h1 (fun j => j.last.2.2.1 rfl)).more fun v => by
          simp only [addBoard, Cc]; omega)).more fun v => by simp only [addBoard]; omega
    have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Cc ⊞ D.P₁ ⊞ single D.h₁ 1) (single r 1) :=
      (((sCc_h1.add hP1_to_h1).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
        by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
        |>.more fun v => by simp only [addBoard]; omega
    have sA_w2 : Can G (onSet A₂ ⊞ single a₂' 2) (single D.w₂ 1) :=
      D.send_one_from_comp (connA a₂' u ha2A huA) uw2 (fun h => (D.O_ne_r_w (subA _ h).1.last).2.2.1 rfl)
    have w2 : Can G (onSet A₂ ⊞ single a₂' 2 ⊞ (single b₂' 2 ⊞ single D.h₂ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₂.door.1 sA_w2 (LeafFiveProof.can_half_door hb₂' D.f₂.hw)
    exact D.deliver_of_can w1 w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have hp12 := hcov_P12 v; have hp2 := hP₂' v
      have hon : onSet Cc v + onSet A₂ v ≤ onSet Pass v := by
        by_cases cv : Cc v; · simp [onSet, cv, disjCA v cv, cv.last]
        by_cases av : A₂ v; · simp [onSet, cv, av, subA v av]
        simp [onSet, cv, av]
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  -- Helper 3: Subcase 2b handler — given `A₁` (a `Pass`-component holding `a₁`, `c ∉ A₁`, `A₁ ~ w₂`), win or return `U`!
  have close_2b : ∀ (a₁' b₁' : V), G.adj a₁' D.h₁ → G.adj b₁' D.h₁ →
      (∀ v, D.P₁ v = single a₁' 2 v + single b₁' 2 v) →
      ∀ (A₁ : V → Prop), (∀ v, A₁ v → Pass v) → (∀ x y, A₁ x → A₁ y → Join G A₁ x y) →
      A₁ a₁' → ¬ A₁ c → ¬ A₁ a₂ → ¬ A₁ b₂ → (∀ x y, A₁ x → G.adj x y → Pass y → A₁ y) →
      (∃ u, A₁ u ∧ G.adj u D.w₂) →
      Delivers G C r 2 ∨
      ∃ U : V → Prop, (∀ v, U v → Pass v) ∧ U c ∧ (∀ v, 1 ≤ D.P₂ v → U v) ∧
        (∀ u, U u → ¬ G.adj u D.w₁) ∧ (∀ u v, U u → G.adj u v → Pass v → U v) := by
    intro a₁' b₁' ha₁' hb₁' hP₁' A₁ subA1 connA1 ha1A ncA1 na2A1 nb2A1 clA1 ⟨ua1, hua1, ua1w2⟩
    let Pass' : V → Prop := fun v => Pass v ∧ ¬ A₁ v
    have hcP' : Pass' c := ⟨hcPass, ncA1⟩
    have sA1_w2 : Can G (onSet A₁ ⊞ single a₁' 2) (single D.w₂ 1) :=
      D.send_one_from_comp (connA1 a₁' ua1 ha1A hua1) ua1w2 (fun h => (D.O_ne_r_w (subA1 _ h).1.last).2.2.1 rfl)
    have jzh1' : Join G Pass' c zh1 := by
      have hstay : ∀ x, Join G Pass c x → Join G Pass' c x := fun x jx => by
        induction jx with
        | refl => exact .refl hcP'
        | @tail p q jp pq pqP ih =>
          have nqA : ¬ A₁ q := fun aq => ih.last.2 (clA1 q p aq (G.symm pq) jp.last)
          exact ih.tail pq ⟨pqP, nqA⟩
      exact hstay zh1 jzh1
    have shell'_ge1_of_c : ∀ S : V → Prop, (∀ v, S v → Pass' v) → S c → (∀ u, S u → ¬ G.adj u D.h₁) →
        1 ≤ sites G (fun w => ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w) := by
      intro S _ sc nh1
      have nzh1 : ¬ S zh1 := fun s => nh1 zh1 s zh1_h1
      have hstep : ∀ y, Join G Pass' c y → ¬ S y → ∃ a b, S a ∧ Pass' b ∧ ¬ S b ∧ G.adj a b := by
        intro y jy
        induction jy with
        | refl => intro ns; exact absurd sc ns
        | @tail x y jx xy py ih =>
          intro nsy
          by_cases sx : S x; · exact ⟨x, y, sx, py, nsy, xy⟩
          exact ih sx
      obtain ⟨a, b, sa, pb, nsb, ab⟩ := hstep zh1 jzh1' nzh1
      have := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w) (a := b) ⟨nsb, pb, a, sa, ab⟩
      omega
    -- Sub-helper: `menger_cap (k = 2)` on `Pass'` for `(a₂', c)` targeting `{h₁ (2), w₁ (1)}`!
    have menger2_step : ∀ (a₂' b₂' : V), G.adj a₂' D.h₂ → G.adj b₂' D.h₂ →
        (∀ v, D.P₂ v = single a₂' 2 v + single b₂' 2 v) → Pass' a₂' →
        Delivers G C r 2 ∨
        ∃ S : V → Prop, (∀ v, S v → Pass' v) ∧ S c ∧ S a₂' ∧
          (∀ u, S u → ¬ G.adj u D.h₁) ∧ (∀ u, S u → ¬ G.adj u D.w₁) ∧
          sites G (fun w => ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w) = 1 := by
      intro a₂' b₂' ha₂' hb₂' hP₂' ha2P'
      let Sink' : V → Prop := fun v => v = D.h₁ ∨ v = D.w₁
      let cs' : V → Nat := fun v => if v = D.h₁ then 2 else 1
      let sup' : V → Nat := fun v => single a₂' 1 v + single c 1 v
      have sup0' : ∀ v, Sink' v → sup' v = 0 := fun v hs => by
        have na : v ≠ a₂' := hs.elim (fun e => e ▸ ha2P'.1.2.2.1.symm) (fun e => e ▸ (D.O_ne_r_w ha2P'.1.1.last).2.1.symm)
        have nc : v ≠ c := hs.elim (fun e => e ▸ dch1.symm) (fun e => e ▸ (D.O_ne_r_w Gcut.cK.last).2.1.symm)
        simp [sup', single, na, nc]
      have hB' : ∀ v, ¬ Sink' v → (@ite _ (Pass' v) (Classical.propDecidable _) 1 0) + 2 * sup' v ≤
          (onSet Pass' ⊞ single a₂' 2 ⊞ single c 2) v := fun v _ => by
        dsimp only [addBoard, onSet, sup', single]; split <;> split <;> split <;> omega
      rcases menger_cap (G := G) sup' cs' Pass' Sink' 2 sup0' with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
      · left
        have hcan := can_of_menger_cap (B := onSet Pass' ⊞ single a₂' 2 ⊞ single c 2) adj stop bal hB'
        have hsum : into G m D.h₁ + into G m D.w₁ = 2 := by
          have eq2 : total G.verts (fun v => if Sink' v then into G m v else 0) =
              total G.verts (fun v => (if v = D.h₁ then into G m D.h₁ else 0) + (if v = D.w₁ then into G m D.w₁ else 0)) :=
            total_congr fun v _ => by
              by_cases e1 : v = D.h₁; · subst v; simp [Sink', (D.O_ne_r_w D.O_h₁).2.1]
              by_cases e2 : v = D.w₁; · subst v; simp [Sink', e1]
              simp [Sink', e1, e2]
          have hit' : total G.verts (fun v => if Sink' v then into G m v else 0) = 2 :=
            (total_congr fun v _ => by by_cases hs : Sink' v <;> simp [hs]).trans hit
          rw [eq2, total_add, total_ite_eq G.nodup (G.complete D.h₁), total_ite_eq G.nodup (G.complete D.w₁)] at hit'
          exact hit'
        have cw1 : into G m D.w₁ ≤ 1 := by
          have := cap D.w₁ (.inr rfl); simp only [cs', if_neg (D.O_ne_r_w D.O_h₁).2.1.symm] at this; exact this
        have w1 : Can G (onSet A₁ ⊞ single a₁' 2 ⊞ (single b₂' 2 ⊞ single D.h₂ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₂.door.1 sA1_w2 (LeafFiveProof.can_half_door hb₂' D.f₂.hw)
        have w2 : Can G (onSet Pass' ⊞ single a₂' 2 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) ⊞
            (single b₁' 2 ⊞ single D.h₁ 1)) (single r 1) := by
          by_cases hw1_1 : into G m D.w₁ = 1
          · have h1 : Can G (onSet Pass' ⊞ single a₂' 2 ⊞ single c 2) (single D.w₁ 1) := hcan.less fun v => by
              by_cases e : v = D.w₁; · subst v; simp [Sink', single]; omega
              simp [single, e]
            exact LeafFiveProof.can_join_door D.f₁.door.1
              (((hR_to_c.left (onSet Pass' ⊞ single a₂' 2)).trans (h1.more fun v => by simp only [addBoard]; omega)).more fun v => by
                simp only [addBoard]; omega)
              (LeafFiveProof.can_half_door hb₁' D.f₁.hw)
          · have hh1_2 : into G m D.h₁ = 2 := by omega
            have h2 : Can G (onSet Pass' ⊞ single a₂' 2 ⊞ single c 2) (single D.h₁ 2) := hcan.less fun v => by
              by_cases e : v = D.h₁; · subst v; simp [Sink', single]; omega
              simp [single, e]
            have h2R : Can G (onSet Pass' ⊞ single a₂' 2 ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.h₁ 2) :=
              ((hR_to_c.left (onSet Pass' ⊞ single a₂' 2)).trans (h2.more fun v => by simp only [addBoard]; omega)).more fun v => by
                simp only [addBoard]; omega
            exact (((h2R.add (Can.move hb₁')).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
              by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
              |>.more fun v => by simp only [addBoard]; omega
        exact D.deliver_of_can w1 w2 fun v => by
          have hc := D.cover v; have hkr := hcov_KR v; have hp12 := hcov_P12 v; have hp1 := hP₁' v; have hp2 := hP₂' v
          have hon : onSet A₁ v + onSet Pass' v ≤ onSet Pass v := by
            by_cases a1 : A₁ v; · simp [onSet, Pass', a1, subA1 v a1]
            by_cases pv : Pass v <;> simp [onSet, Pass', a1, pv]
          unfold FFHH.O at hkr; simp only [addBoard]; omega
      · -- Cut `S := S₀ ∩ Pass'`!
        let S : V → Prop := fun v => S₀ v ∧ Pass' v
        have hcut : (if ¬ S a₂' then 1 else 0) + (if ¬ S c then 1 else 0) +
            sites G (fun w => ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w) +
            (if ∃ u, S u ∧ G.adj u D.h₁ then 2 else 0) +
            (if ∃ u, S u ∧ G.adj u D.w₁ then 1 else 0) ≤ 1 := by
          have hsup1 : total G.verts (fun v => if ¬ S v then sup' v else 0) =
              total G.verts (fun v => if ¬ S₀ v then sup' v else 0) :=
            total_congr fun v _ => by
              by_cases pv : Pass' v; · by_cases sv : S₀ v <;> simp [S, sv, pv]
              · have na : v ≠ a₂' := fun e => pv (e ▸ ha2P')
                have nc : v ≠ c := fun e => pv (e ▸ hcP')
                simp [sup', single, na, nc]
          have hsup2 : total G.verts (fun v => if ¬ S v then sup' v else 0) =
              (if ¬ S a₂' then 1 else 0) + (if ¬ S c then 1 else 0) := by
            have h1 : total G.verts (fun v => if ¬ S v then sup' v else 0) =
                total G.verts (fun v => (if v = a₂' then (if ¬ S a₂' then 1 else 0) else 0) +
                  (if v = c then (if ¬ S c then 1 else 0) else 0)) :=
              total_congr fun v _ => by
                by_cases ea : v = a₂'
                · subst v; by_cases ec : a₂' = c
                  · subst ec; by_cases sc : S a₂' <;> simp [sup', single, sc]
                  · by_cases sa : S a₂' <;> simp [sup', single, sa, ec]
                · by_cases ec : v = c
                  · subst v; by_cases sc : S c <;> simp [sup', single, sc, ea]
                  · simp [sup', single, ea, ec]
            rw [h1, total_add, total_ite_eq G.nodup (G.complete a₂'), total_ite_eq G.nodup (G.complete c)]
          have eq_rhs : sites G (fun w => ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w) +
              (if ∃ u, S u ∧ G.adj u D.h₁ then 2 else 0) + (if ∃ u, S u ∧ G.adj u D.w₁ then 1 else 0) =
              total G.verts (fun w => (if ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w then 1 else 0) +
                (if w = D.h₁ then (if ∃ u, S u ∧ G.adj u D.h₁ then 2 else 0) else 0) +
                (if w = D.w₁ then (if ∃ u, S u ∧ G.adj u D.w₁ then 1 else 0) else 0)) := by
            rw [total_add, total_add, total_ite_eq G.nodup (G.complete D.h₁), total_ite_eq G.nodup (G.complete D.w₁)]
            unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w <;> simp [h]
          have le_cut : total G.verts (fun w => (if ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w then 1 else 0) +
                (if w = D.h₁ then (if ∃ u, S u ∧ G.adj u D.h₁ then 2 else 0) else 0) +
                (if w = D.w₁ then (if ∃ u, S u ∧ G.adj u D.w₁ then 1 else 0) else 0)) ≤
              total G.verts (fun w => if ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w then
                (@ite _ (Sink' w) (Classical.propDecidable _) (cs' w) (@ite _ (Pass' w) (Classical.propDecidable _) 1 0)) else 0) := by
            refine total_le_total fun w _ => ?_
            by_cases wh : w = D.h₁
            · subst w; have nrs : ¬ S₀ D.h₁ := fun h => subS D.h₁ h (.inl rfl)
              have np : ¬ Pass' D.h₁ := fun h => h.1.2.2.1 rfl
              simp only [np, false_and, and_false, (D.O_ne_r_w D.O_h₁).2.1, if_false, ite_true]
              by_cases ex : ∃ u, S u ∧ G.adj u D.h₁
              · obtain ⟨u, hu, uh⟩ := ex; have ex' : ∃ u, S u ∧ G.adj u D.h₁ := ⟨u, hu, uh⟩
                have h2 : ¬ S₀ D.h₁ ∧ ∃ u, S₀ u ∧ G.adj u D.h₁ := ⟨nrs, u, hu.1, uh⟩
                have hs : Sink' D.h₁ := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs', ite_true]; omega
              · simp only [if_neg ex]; omega
            · by_cases ww : w = D.w₁
              · subst w; have nrs : ¬ S₀ D.w₁ := fun h => subS D.w₁ h (.inr rfl)
                have np : ¬ Pass' D.w₁ := fun h => (D.O_ne_r_w h.1.1.last).2.1 rfl
                simp only [np, false_and, and_false, wh, if_false, ite_true]
                by_cases ex : ∃ u, S u ∧ G.adj u D.w₁
                · obtain ⟨u, hu, uw⟩ := ex; have ex' : ∃ u, S u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩
                  have h2 : ¬ S₀ D.w₁ ∧ ∃ u, S₀ u ∧ G.adj u D.w₁ := ⟨nrs, u, hu.1, uw⟩
                  have hs : Sink' D.w₁ := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs', if_neg wh]; omega
                · simp only [if_neg ex]; omega
              · simp only [wh, ww, if_false]
                by_cases hw : ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w
                · obtain ⟨nsw, pw, u, hu, uw⟩ := hw; have hw' : ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w := ⟨nsw, pw, u, hu, uw⟩
                  have nrs : ¬ S₀ w := fun h => nsw ⟨h, pw⟩
                  have h2 : ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w := ⟨nrs, u, hu.1, uw⟩
                  have ns : ¬ Sink' w := fun hs => hs.elim wh ww
                  simp only [if_pos hw', if_pos h2, if_neg ns, if_pos pw]; omega
                · simp only [if_neg hw]; omega
          omega
        have hS_nh1 : ∀ u, S u → ¬ G.adj u D.h₁ := fun u su uh => by
          have ex : ∃ u, S u ∧ G.adj u D.h₁ := ⟨u, su, uh⟩; rw [if_pos ex] at hcut; omega
        by_cases hSc : S c
        · have hge1 := shell'_ge1_of_c S (fun _ h => h.2) hSc hS_nh1
          have hSa2 : S a₂' := Classical.byContradiction fun na => by rw [if_pos na] at hcut; omega
          have hS_nw1 : ∀ u, S u → ¬ G.adj u D.w₁ := fun u su uw => by
            have ex : ∃ u, S u ∧ G.adj u D.w₁ := ⟨u, su, uw⟩; rw [if_pos ex] at hcut; omega
          exact .inr ⟨S, fun _ h => h.2, hSc, hSa2, hS_nh1, hS_nw1, by omega⟩
        · -- `¬ S c` ⇒ `S a₂'`, `|Shell'| = 0`, `S ≁ h₁, w₁` ⇒ `A₂ := Join Pass' a₂'` touches `w₂` ⇒ `win_of_A2_w2`!
          left
          rw [if_pos hSc] at hcut
          have hSa2 : S a₂' := Classical.byContradiction fun na => by rw [if_pos na] at hcut; omega
          have hsh0 : sites G (fun w => ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w) = 0 := by omega
          have hS_nw1 : ∀ u, S u → ¬ G.adj u D.w₁ := fun u su uw => by
            have ex : ∃ u, S u ∧ G.adj u D.w₁ := ⟨u, su, uw⟩; rw [if_pos ex] at hcut; omega
          let A₂ : V → Prop := Join G Pass' a₂'
          have hA2_subS : ∀ v, A₂ v → S v := fun v jv => by
            induction jv with
            | refl => exact hSa2
            | @tail x y jx xy py ih =>
              apply Classical.byContradiction; intro nsy
              have := sites_drop (G := G) (p := fun w => ¬ S w ∧ Pass' w ∧ ∃ u, S u ∧ G.adj u w) (a := y) ⟨nsy, py, x, ih, xy⟩
              omega
          have hA2_cl : ∀ x y, A₂ x → G.adj x y → Pass y → A₂ y := fun x y hx xy py =>
            hx.tail xy ⟨py, fun ay => hx.last.2 (clA1 y x ay (G.symm xy) hx.last.1)⟩
          have nrA2 : ¬ A₂ r := fun j => (D.O_ne_r_w j.last.1.1.last).1 rfl
          obtain ⟨x, z, hx, nz, xz, zh2, _⟩ := cutless_of_two D.conn A₂ D.h₂ (D.O_ne_r_w D.O_h₂).1
            ⟨a₂', .refl ha2P'⟩ nrA2 (fun _ _ => id)
          have nOz : ¬ D.O z := fun oz => by
            have kz : D.K z := hx.last.1.1.tail xz oz
            by_cases rz : R z
            · exact hSc ((Gcut.exitK z x rz (G.symm xz) hx.last.1.1 hx.last.1.2.1) ▸ hA2_subS x hx)
            · have zh1 : z ≠ D.h₁ := fun e => hS_nh1 x (hA2_subS x hx) (e ▸ xz)
              exact nz (hA2_cl x z hx xz ⟨kz, rz, zh1, zh2⟩)
          have cz : C z = 0 := (D.not_O_iff_zero z).1 nOz
          rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
          · exact absurd xz (hK_nr x hx.last.1.1 hx.last.1.2.1)
          · exact absurd xz (hS_nw1 x (hA2_subS x hx))
          · exact win_of_A2_w2 a₂' b₂' ha₂' hb₂' hP₂' A₂ (fun _ j => j.last.1)
              (fun p q hp hq => (Join.in_comp hp.symm hp).trans (Join.in_comp hq (.refl ha2P')))
              (.refl ha2P') (fun j => hSc (hA2_subS c j)) hA2_cl ⟨x, hx, xz⟩
          · exact absurd xz (hK_nw3 x hx.last.1.1 hx.last.1.2.1)
          · exact absurd xz (hK_nw4 x hx.last.1.1 hx.last.1.2.1)
    -- Run `menger2_step` for `(a₂, b₂)` and `(b₂, a₂)`, then intersect/union via `shell_submod`!
    rcases menger2_step a₂ b₂ ha₂ hb₂ hP₂ ⟨ha2P, na2A1⟩ with hwin | ⟨S₁, sub1, sc1, sa1, nh1_1, nw1_1, sh1⟩
    · exact .inl hwin
    rcases menger2_step b₂ a₂ hb₂ ha₂ (fun v => by have := hP₂ v; omega) ⟨hb2P, nb2A1⟩ with hwin | ⟨S₂, sub2, sc2, sb2, nh1_2, nw1_2, sh2⟩
    · exact .inl hwin
    let Su : V → Prop := fun v => S₁ v ∨ S₂ v
    have hSu_sub : ∀ v, Su v → Pass' v := fun v h => h.elim (sub1 v) (sub2 v)
    have hSu_nh1 : ∀ u, Su u → ¬ G.adj u D.h₁ := fun u h => h.elim (nh1_1 u) (nh1_2 u)
    have hSu_nw1 : ∀ u, Su u → ¬ G.adj u D.w₁ := fun u h => h.elim (nw1_1 u) (nw1_2 u)
    have hsh_sub := shell_submod (G := G) (P := Pass') (A := S₁) (B := S₂)
    have hsh_i := shell'_ge1_of_c (fun v => S₁ v ∧ S₂ v) (fun v h => sub1 v h.1) ⟨sc1, sc2⟩ (fun u h => nh1_1 u h.1)
    have hsh_u_ge := shell'_ge1_of_c Su hSu_sub (.inl sc1) hSu_nh1
    have hsh_u_eq : sites G (fun w => ¬ Su w ∧ Pass' w ∧ ∃ u, Su u ∧ G.adj u w) = 1 := by
      dsimp only [Su] at hsh_u_ge ⊢; omega
    obtain ⟨qs, hqs⟩ := site_of (G := G) (p := fun w => ¬ Su w ∧ Pass' w ∧ ∃ u, Su u ∧ G.adj u w) (by omega)
    have hSu_ex : ∀ x y, Su x → G.adj x y → Pass' y → ¬ Su y → y = qs := fun x y hx xy py nsy => by
      apply Classical.byContradiction; intro yq
      have d1 := sites_drop (G := G) (p := fun w => ¬ Su w ∧ Pass' w ∧ ∃ u, Su u ∧ G.adj u w) hqs
      have d2 := sites_drop (G := G) (p := fun w => (¬ Su w ∧ Pass' w ∧ ∃ u, Su u ∧ G.adj u w) ∧ w ≠ qs)
        (a := y) ⟨⟨nsy, py, x, hx, xy⟩, yq⟩
      omega
    let T' : V → Prop := Join G (fun v => Pass' v ∧ ¬ Su v) qs
    let U : V → Prop := fun v => Su v ∨ T' v
    have hU_cl : ∀ x y, U x → G.adj x y → Pass y → U y := fun x y hx xy py => by
      have py' : Pass' y := ⟨py, fun ay => (hx.elim (hSu_sub x) (fun j => j.last.1)).2 (clA1 y x ay (G.symm xy) (hx.elim (fun s => (hSu_sub x s).1) (fun j => j.last.1.1)))⟩
      by_cases sy : Su y; · exact .inl sy
      rcases hx with sx | tx
      · exact .inr ((hSu_ex x y sx xy py' sy) ▸ .refl ⟨hqs.2.1, hqs.1⟩)
      · exact .inr (tx.tail xy ⟨py', sy⟩)
    by_cases hT_w1 : ∃ u, T' u ∧ G.adj u D.w₁
    · left
      obtain ⟨u, huT, uw1⟩ := hT_w1
      -- Walk from `c` to `qs` inside `Su` (by walking along `jzh1'` until leaving `Su`, which MUST hit `qs`!)
      have jcq : ∃ z, Join G Su c z ∧ G.adj z qs := by
        have hdir : ∀ y, Join G Pass' c y → Join G Su c y ∨ ∃ z, Join G Su c z ∧ G.adj z qs := by
          intro y jy
          induction jy with
          | refl => exact .inl (.refl (.inl sc1))
          | @tail x y jx xy py ih =>
            rcases ih with jcx | ex
            · by_cases sy : Su y; · exact .inl (jcx.tail xy sy)
              exact .inr ⟨x, jcx, (hSu_ex x y jcx.last xy py sy) ▸ xy⟩
            · exact .inr ex
        exact (hdir zh1 jzh1').resolve_left fun j => hSu_nh1 zh1 j.last zh1_h1
      obtain ⟨z, jcz, zqs⟩ := jcq
      have jcu : Join G U c u := ((jcz.mono fun _ h => .inl h).tail zqs (.inr (.refl ⟨hqs.2.1, hqs.1⟩))).trans
        ((Join.in_comp huT (.refl ⟨hqs.2.1, hqs.1⟩)).mono fun _ h => .inr h)
      have sU_w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet U) (single D.w₁ 1) :=
        ((hR_to_c.left (onSet U)).trans
          ((D.send_one_from_comp jcu uw1 (fun h => (D.O_ne_r_w (h.elim (fun s => (hSu_sub _ s).1) (fun j => j.last.1.1)).1.last).2.1 rfl)).more fun v => by
            simp only [addBoard]; omega)).more fun v => by simp only [addBoard]; omega
      have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet U ⊞ (single b₁' 2 ⊞ single D.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₁.door.1 sU_w1 (LeafFiveProof.can_half_door hb₁' D.f₁.hw)
      have w2 : Can G (onSet A₁ ⊞ single a₁' 2 ⊞ (single b₂ 2 ⊞ single D.h₂ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₂.door.1 sA1_w2 (LeafFiveProof.can_half_door hb₂ D.f₂.hw)
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hkr := hcov_KR v; have hp12 := hcov_P12 v; have hp1 := hP₁' v; have hp2 := hP₂ v
        have hon : onSet U v + onSet A₁ v ≤ onSet Pass v := by
          by_cases uv : U v
          · have pv' : Pass' v := uv.elim (hSu_sub v) (fun j => j.last.1)
            simp [onSet, uv, pv'.1, pv'.2]
          · by_cases a1 : A₁ v; · simp [onSet, uv, a1, subA1 v a1]
            simp [onSet, uv, a1]
        unfold FFHH.O at hkr; simp only [addBoard]; omega
    · right
      refine ⟨U, fun v hv => hv.elim (fun s => (hSu_sub v s).1) (fun j => j.last.1.1), .inl (.inl sc1),
        fun v hv => by
          by_cases e1 : v = a₂; · exact e1 ▸ .inl (.inl sa1)
          by_cases e2 : v = b₂; · exact e2 ▸ .inl (.inr sb2)
          rw [hP₂ v] at hv; simp [single, e1, e2] at hv,
        fun u hu uw => hu.elim (fun s => hSu_nw1 u s uw) (fun t => hT_w1 ⟨u, t, uw⟩), hU_cl⟩
  -- Helper 4: Given `M ⊆ Pass` in Subcase 2c (`M c, M ≁ h₂, M ≁ w₁, |Shell(Pass, M)| = 1` with unique shell `s₂`),
  -- handle `M_c ~ w₂` or `M_a ~ w₂` (for ANY `a₁', b₁'` with `M a₁'`)!
  have close_2c_w2 : ∀ (M : V → Prop) (s₂ : V), (∀ v, M v → Pass v) → M c →
      (∀ u, M u → ¬ G.adj u D.h₂) → (∀ u, M u → ¬ G.adj u D.w₁) →
      Pass s₂ → ¬ M s₂ → (∀ x y, M x → G.adj x y → Pass y → ¬ M y → y = s₂) →
      ∀ (a₁' b₁' : V), G.adj a₁' D.h₁ → G.adj b₁' D.h₁ → (∀ v, D.P₁ v = single a₁' 2 v + single b₁' 2 v) → M a₁' →
      ((∃ u, Join G M c u ∧ G.adj u D.w₂) ∨ (∃ u, Join G M a₁' u ∧ G.adj u D.w₂)) →
      Delivers G C r 2 ∨
      ∃ U : V → Prop, (∀ v, U v → Pass v) ∧ U c ∧ (∀ v, 1 ≤ D.P₂ v → U v) ∧
        (∀ u, U u → ¬ G.adj u D.w₁) ∧ (∀ u v, U u → G.adj u v → Pass v → U v) := by
    intro M s₂ subM mc hM_nh2 hM_nw1 hs2P ns2M hM_ex a₁' b₁' ha₁' hb₁' hP₁' ha1M hw2_disj
    let Mc : V → Prop := Join G M c
    let Ma : V → Prop := Join G M a₁'
    have hP2_noM : ∀ v, 1 ≤ D.P₂ v → ¬ M v := fun v hv mv => hM_nh2 v mv (D.f₂.near v hv)
    have na2M : ¬ M a₂ := hP2_noM a₂ (by rw [hP₂ a₂]; simp [single]; omega)
    have nb2M : ¬ M b₂ := hP2_noM b₂ (by rw [hP₂ b₂]; simp [single])
    -- Check a component `A₂ := Join (Pass \ M) a₂'`: either win, or `A₂ s₂ ∧ A₂ ≁ w₁`!
    have check_A2 : ∀ (a₂' b₂' : V), G.adj a₂' D.h₂ → G.adj b₂' D.h₂ →
        (∀ v, D.P₂ v = single a₂' 2 v + single b₂' 2 v) → Pass a₂' → ¬ M a₂' →
        Delivers G C r 2 ∨
        (Join G (fun v => Pass v ∧ ¬ M v) a₂' s₂ ∧ ∀ u, Join G (fun v => Pass v ∧ ¬ M v) a₂' u → ¬ G.adj u D.w₁) := by
      intro a₂' b₂' ha₂' hb₂' hP₂' ha2'P na2'M
      let A₂ : V → Prop := Join G (fun v => Pass v ∧ ¬ M v) a₂'
      -- First prove `A₂ ≁ h₁` and `A₂ ≁ w₁` (or win)!
      by_cases hA_w1 : ∃ u, A₂ u ∧ G.adj u D.w₁
      · left; obtain ⟨u, huA, uw1⟩ := hA_w1
        have sA_w1 : Can G (onSet A₂ ⊞ single a₂' 2) (single D.w₁ 1) :=
          D.send_one_from_comp (Join.in_comp huA (.refl ⟨ha2'P, na2'M⟩)) uw1 (fun j => (D.O_ne_r_w j.last.1.1.last).2.1 rfl)
        have w2 : Can G (onSet A₂ ⊞ single a₂' 2 ⊞ (single b₁' 2 ⊞ single D.h₁ 1)) (single r 1) :=
          LeafFiveProof.can_join_door D.f₁.door.1 sA_w1 (LeafFiveProof.can_half_door hb₁' D.f₁.hw)
        rcases hw2_disj with ⟨um, hum, umw2⟩ | ⟨um, hum, umw2⟩
        · have sM_w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Mc) (single D.w₂ 1) :=
            ((hR_to_c.left (onSet Mc)).trans
              ((D.send_one_from_comp (Join.in_comp hum (.refl mc)) umw2 (fun j => (D.O_ne_r_w (subM _ j.last).1.last).2.2.1 rfl)).more fun v => by
                simp only [addBoard, Mc]; omega)).more fun v => by simp only [addBoard]; omega
          have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Mc ⊞ (single b₂' 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 sM_w2 (LeafFiveProof.can_half_door hb₂' D.f₂.hw)
          exact D.deliver_of_can w1 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hp12 := hcov_P12 v; have hp1 := hP₁' v; have hp2 := hP₂' v
            have hon : onSet Mc v + onSet A₂ v ≤ onSet Pass v := by
              by_cases cv : Mc v; · have nA : ¬ A₂ v := fun a => a.last.2 cv.last; simp [onSet, cv, nA, subM v cv.last]
              by_cases av : A₂ v; · simp [onSet, cv, av, av.last.1]
              simp [onSet, cv, av]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · have sM_w2 : Can G (onSet Ma ⊞ single a₁' 2) (single D.w₂ 1) :=
            D.send_one_from_comp (Join.in_comp hum (.refl ha1M)) umw2 (fun j => (D.O_ne_r_w (subM _ j.last).1.last).2.2.1 rfl)
          have w1 : Can G (onSet Ma ⊞ single a₁' 2 ⊞ (single b₂' 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 sM_w2 (LeafFiveProof.can_half_door hb₂' D.f₂.hw)
          exact D.deliver_of_can w1 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hp12 := hcov_P12 v; have hp1 := hP₁' v; have hp2 := hP₂' v
            have hon : onSet Ma v + onSet A₂ v ≤ onSet Pass v := by
              by_cases cv : Ma v; · have nA : ¬ A₂ v := fun a => a.last.2 cv.last; simp [onSet, cv, nA, subM v cv.last]
              by_cases av : A₂ v; · simp [onSet, cv, av, av.last.1]
              simp [onSet, cv, av]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
      by_cases hA_h1 : ∃ u, A₂ u ∧ G.adj u D.h₁
      · left; obtain ⟨u, huA, uh1⟩ := hA_h1
        have sA_h1 : Can G (onSet A₂ ⊞ single a₂' 2) (single D.h₁ 1) :=
          D.send_one_from_comp (Join.in_comp huA (.refl ⟨ha2'P, na2'M⟩)) uh1 (fun j => j.last.1.2.2.1 rfl)
        by_cases hMc_w2 : ∃ um, Mc um ∧ G.adj um D.w₂
        · obtain ⟨um, hum, umw2⟩ := hMc_w2
          have sM_w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Mc) (single D.w₂ 1) :=
            ((hR_to_c.left (onSet Mc)).trans
              ((D.send_one_from_comp (Join.in_comp hum (.refl mc)) umw2 (fun j => (D.O_ne_r_w (subM _ j.last).1.last).2.2.1 rfl)).more fun v => by
                simp only [addBoard, Mc]; omega)).more fun v => by simp only [addBoard]; omega
          have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Mc ⊞ (single b₂' 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 sM_w2 (LeafFiveProof.can_half_door hb₂' D.f₂.hw)
          have w2 : Can G (onSet A₂ ⊞ single a₂' 2 ⊞ D.P₁ ⊞ single D.h₁ 1) (single r 1) :=
            (((sA_h1.add hP1_to_h1).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
              by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
              |>.more fun v => by simp only [addBoard]; omega
          exact D.deliver_of_can w1 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hp12 := hcov_P12 v; have hp2 := hP₂' v
            have hon : onSet Mc v + onSet A₂ v ≤ onSet Pass v := by
              by_cases cv : Mc v; · have nA : ¬ A₂ v := fun a => a.last.2 cv.last; simp [onSet, cv, nA, subM v cv.last]
              by_cases av : A₂ v; · simp [onSet, cv, av, av.last.1]
              simp [onSet, cv, av]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
        · -- `Mc ≁ w₂` and `Ma ~ w₂` ⇒ `Mc ∩ Ma = ∅`, and `Mc ~ h₁` (by `hmax` on `R ∪ Mc` with cut `s₂`!)!
          obtain ⟨um, hum, umw2⟩ := hw2_disj.resolve_left hMc_w2
          have disj_ca : ∀ v, Mc v → ¬ Ma v := fun v cv av => hMc_w2 ⟨um, (cv.trans av.symm).trans hum, umw2⟩
          have hMc_h1 : ∃ z, Mc z ∧ G.adj z D.h₁ := by
            apply Classical.byContradiction; intro no
            let R_new : V → Prop := fun v => R v ∨ Mc v
            have Gnew : D.GoodCut6A R_new s₂ :=
              ⟨fun v hv => hv.elim (Gcut.sub v) (fun j => (subM v j.last).1), .inl Gcut.x3, .inl Gcut.x4, hs2P.1,
               fun h => h.elim hs2P.2.1 (fun j => ns2M j.last), fun x y hx xy ky nry => by
                rcases hx with rx | cx
                · exact absurd (.inr ((Gcut.exitK x y rx xy ky fun ry => nry (.inl ry)) ▸ .refl mc)) nry
                · have yh1 : y ≠ D.h₁ := fun e => no ⟨x, cx, e ▸ xy⟩
                  have yh2 : y ≠ D.h₂ := fun e => hM_nh2 x cx.last (e ▸ xy)
                  have nmy : ¬ M y := fun my => nry (.inr (cx.tail xy my))
                  exact hM_ex x y cx.last xy ⟨ky, fun ry => nry (.inl ry), yh1, yh2⟩ nmy,
               fun x hx => hx.elim (Gcut.noR x) (fun j => hK_nr x (subM x j.last).1 (subM x j.last).2.1),
               fun x hx => hx.elim (Gcut.no1 x) (fun j => hM_nw1 x j.last),
               fun x hx => hx.elim (Gcut.no2 x) (fun j uw => hMc_w2 ⟨x, j, uw⟩)⟩
            have hgt : sites G R < sites G R_new := by
              have hdrop := sites_drop (G := G) (p := R_new) (a := c) (.inr (.refl mc))
              have hle : sites G R ≤ sites G (fun v => R_new v ∧ v ≠ c) :=
                total_le_total fun v _ => by
                  by_cases rv : R v
                  · have vc : v ≠ c := fun e => Gcut.nc (e ▸ rv)
                    simp [R_new, rv, vc]
                  · simp [rv]
              omega
            have := hmax R_new s₂ Gnew; omega
          obtain ⟨zc, jzc, zch1⟩ := hMc_h1
          have sMc_h1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Mc) (single D.h₁ 1) :=
            ((hR_to_c.left (onSet Mc)).trans
              ((D.send_one_from_comp (Join.in_comp jzc (.refl mc)) zch1 (fun j => (subM _ j.last).2.2.1 rfl)).more fun v => by
                simp only [addBoard, Mc]; omega)).more fun v => by simp only [addBoard]; omega
          have sMa_w2 : Can G (onSet Ma ⊞ single a₁' 2) (single D.w₂ 1) :=
            D.send_one_from_comp (Join.in_comp hum (.refl ha1M)) umw2 (fun j => (D.O_ne_r_w (subM _ j.last).1.last).2.2.1 rfl)
          have w1 : Can G (onSet Ma ⊞ single a₁' 2 ⊞ (single b₂' 2 ⊞ single D.h₂ 1)) (single r 1) :=
            LeafFiveProof.can_join_door D.f₂.door.1 sMa_w2 (LeafFiveProof.can_half_door hb₂' D.f₂.hw)
          have w2 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Mc ⊞
              (onSet A₂ ⊞ single a₂' 2) ⊞ (single b₁' 2 ⊞ single D.h₁ 1)) (single r 1) :=
            ((((sMc_h1.add sA_h1).add (Can.move hb₁')).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
              by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
              |>.more fun v => by simp only [addBoard]; omega
          exact D.deliver_of_can w1 w2 fun v => by
            have hc := D.cover v; have hkr := hcov_KR v; have hp12 := hcov_P12 v; have hp1 := hP₁' v; have hp2 := hP₂' v
            have hon : onSet Ma v + onSet Mc v + onSet A₂ v ≤ onSet Pass v := by
              by_cases cv : Mc v; · have nA : ¬ A₂ v := fun a => a.last.2 cv.last; simp [onSet, cv, disj_ca v cv, nA, subM v cv.last]
              by_cases av : Ma v; · have nA : ¬ A₂ v := fun a => a.last.2 av.last; simp [onSet, cv, av, nA, subM v av.last]
              by_cases a2v : A₂ v; · simp [onSet, cv, av, a2v, a2v.last.1]
              simp [onSet, cv, av, a2v]
            unfold FFHH.O at hkr; simp only [addBoard]; omega
      -- Now `A₂ ≁ w₁` AND `A₂ ≁ h₁`! Check `A₂ s₂`!
      by_cases hs2A : A₂ s₂
      · exact .inr ⟨hs2A, fun u hu uw => hA_w1 ⟨u, hu, uw⟩⟩
      · left
        have hA2_cl : ∀ x y, A₂ x → G.adj x y → Pass y → A₂ y := fun x y hx xy py => by
          have nmy : ¬ M y := fun my => hs2A ((hM_ex y x my (G.symm xy) hx.last.1 hx.last.2) ▸ hx)
          exact hx.tail xy ⟨py, nmy⟩
        have nrA2 : ¬ A₂ r := fun j => (D.O_ne_r_w j.last.1.1.last).1 rfl
        obtain ⟨x, z, hx, nz, xz, zh2, _⟩ := cutless_of_two D.conn A₂ D.h₂ (D.O_ne_r_w D.O_h₂).1
          ⟨a₂', .refl ⟨ha2'P, na2'M⟩⟩ nrA2 (fun _ _ => id)
        have nOz : ¬ D.O z := fun oz => by
          have kz : D.K z := hx.last.1.1.tail xz oz
          by_cases rz : R z
          · exact hx.last.2 ((Gcut.exitK z x rz (G.symm xz) hx.last.1.1 hx.last.1.2.1) ▸ mc)
          · have zh1 : z ≠ D.h₁ := fun e => hA_h1 ⟨x, hx, e ▸ xz⟩
            exact nz (hA2_cl x z hx xz ⟨kz, rz, zh1, zh2⟩)
        have cz : C z = 0 := (D.not_O_iff_zero z).1 nOz
        rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
        · exact absurd xz (hK_nr x hx.last.1.1 hx.last.1.2.1)
        · exact absurd xz (fun uw => hA_w1 ⟨x, hx, uw⟩)
        · exact win_of_A2_w2 a₂' b₂' ha₂' hb₂' hP₂' A₂ (fun _ j => j.last.1)
            (fun p q hp hq => (Join.in_comp hp.symm hp).trans (Join.in_comp hq (.refl ⟨ha2'P, na2'M⟩)))
            (.refl ⟨ha2'P, na2'M⟩) (fun j => j.last.2 mc) hA2_cl ⟨x, hx, xz⟩
        · exact absurd xz (hK_nw3 x hx.last.1.1 hx.last.1.2.1)
        · exact absurd xz (hK_nw4 x hx.last.1.1 hx.last.1.2.1)
    rcases check_A2 a₂ b₂ ha₂ hb₂ hP₂ ha2P na2M with hwin | ⟨hA2s, hA2_nw1⟩
    · exact .inl hwin
    rcases check_A2 b₂ a₂ hb₂ ha₂ (fun v => by have := hP₂ v; omega) hb2P nb2M with hwin | ⟨hB2s, _⟩
    · exact .inl hwin
    let A₂ : V → Prop := Join G (fun v => Pass v ∧ ¬ M v) a₂
    right
    refine ⟨fun v => M v ∨ A₂ v, fun v h => h.elim (subM v) (fun j => j.last.1), .inl mc,
      fun v hv => by
        by_cases e1 : v = a₂; · exact e1 ▸ .inr (.refl ⟨ha2P, na2M⟩)
        by_cases e2 : v = b₂; · exact e2 ▸ .inr (hA2s.trans hB2s.symm)
        rw [hP₂ v] at hv; simp [single, e1, e2] at hv,
      fun u hu uw => hu.elim (fun m => hM_nw1 u m uw) (fun a => hA2_nw1 u a uw),
      fun x y hx xy py => by
        by_cases my : M y; · exact .inl my
        rcases hx with mx | ax
        · exact .inr ((hM_ex x y mx xy py my) ▸ hA2s)
        · exact .inr (ax.tail xy ⟨py, my⟩)⟩
  -- Helper 5: Close Subcase 2c when `M` contains BOTH `a₁_0` and `b₁_0` (or `1 ≤ P₁ c`!)!
  have close_2c_full : ∀ (M : V → Prop) (s₂ : V), (∀ v, M v → Pass v) → M c →
      (∀ u, M u → ¬ G.adj u D.h₂) → (∀ u, M u → ¬ G.adj u D.w₁) →
      Pass s₂ → ¬ M s₂ → (∀ x y, M x → G.adj x y → Pass y → ¬ M y → y = s₂) →
      (1 ≤ D.P₁ c ∨ (M a₁_0 ∧ M b₁_0)) →
      Delivers G C r 2 ∨
      ∃ U : V → Prop, (∀ v, U v → Pass v) ∧ U c ∧ (∀ v, 1 ≤ D.P₂ v → U v) ∧
        (∀ u, U u → ¬ G.adj u D.w₁) ∧ (∀ u v, U u → G.adj u v → Pass v → U v) := by
    intro M s₂ subM mc hM_nh2 hM_nw1 hs2P ns2M hM_ex hP1_cond
    let Mc : V → Prop := Join G M c
    have wr := D.w_ne_r
    let rS : {v // D.S v} := ⟨r, D.S_r⟩
    let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩; let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
    let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩; let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
    let cS : {v // D.S v} := ⟨c, .inl Gcut.cK⟩
    let h1S : {v // D.S v} := ⟨D.h₁, .inl D.K_h₁⟩
    let s2S : {v // D.S v} := ⟨s₂, .inl hs2P.1⟩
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
    by_cases hMc_w2 : ∃ u, Mc u ∧ G.adj u D.w₂
    · rcases hP1_cond with hp1c | ⟨ha1M, _⟩
      · have hb1_ex : ∃ b₁', G.adj b₁' D.h₁ ∧ ∀ v, D.P₁ v = single c 2 v + single b₁' 2 v := by
          by_cases e1 : c = a₁_0; · subst e1; exact ⟨b₁_0, hb₁_0, hP₁_0⟩
          by_cases e2 : c = b₁_0; · subst e2; exact ⟨a₁_0, ha₁_0, fun v => by have := hP₁_0 v; omega⟩
          have := hP₁_0 c; simp [single, e1, e2] at this; omega
        obtain ⟨b₁', hb₁', hP₁'⟩ := hb1_ex
        exact close_2c_w2 M s₂ subM mc hM_nh2 hM_nw1 hs2P ns2M hM_ex c b₁' (D.f₁.near c hp1c) hb₁' hP₁' mc (.inl hMc_w2)
      · exact close_2c_w2 M s₂ subM mc hM_nh2 hM_nw1 hs2P ns2M hM_ex a₁_0 b₁_0 ha₁_0 hb₁_0 hP₁_0 ha1M (.inl hMc_w2)
    rcases hP1_cond with hp1c | ⟨ha1M, hb1M⟩
    · -- `1 ≤ P₁ c` and `Mc ≁ w₂`: close by `L6_general_M_contradiction` on `Mc` (`s₁ := h₁, s₂ := s₂`)!
      left; exfalso
      have hno3 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 3) w3S 2 := fun hd =>
        hno_R_c3_w3 (.inl hp1c) (D.subGraph_delivers (fun x => by
          simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
      have hno4 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 3) w4S 2 := fun hd =>
        hno_R_c3_w4 (.inl hp1c) (D.subGraph_delivers (fun x => by
          simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
      refine L6_general_M_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
        (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := cS) (s₁ := h1S) (s₂ := s2S)
        (R := fun x => R x.1) (M := fun x => Mc x.1) (P₃₄ := P34S)
        (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
        (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2)
        (dne dch1) (dne (show c ≠ s₂ from fun e => ns2M (e ▸ mc))) (dne hs2P.2.2.1.symm)
        (fun x rx => have h := D.O_ne_r_w (Gcut.sub x.1 rx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
        (fun x mx => have p := subM x.1 mx.last; have h := D.O_ne_r_w p.1.last
          ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, p.2.1, dne p.2.2.1, dne (show x.1 ≠ s₂ from fun e => ns2M (e ▸ mx.last))⟩)
        (.refl mc)
        (have h := D.O_ne_r_w D.O_h₁; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nh1⟩)
        (have h := D.O_ne_r_w hs2P.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hs2P.2.1⟩)
        (fun x y rx xy => by
          rcases GoodCut6A.ex_all D Gcut x.1 y.1 rx xy with h | h | h | h
          · exact .inl h
          · exact .inr (.inl (Subtype.ext h))
          · exact .inr (.inr (.inl (Subtype.ext h)))
          · exact .inr (.inr (.inr (Subtype.ext h))))
        (fun x y mx xy => by
          by_cases oy : D.O y.1
          · have ky : D.K y.1 := (subM x.1 mx.last).1.tail xy oy
            by_cases ry : R y.1; · exact .inr (.inl ry)
            by_cases yh1 : y.1 = D.h₁; · exact .inr (.inr (.inl (Subtype.ext yh1)))
            have yh2 : y.1 ≠ D.h₂ := fun e => hM_nh2 x.1 mx.last (by have hxy : G.adj x.1 y.1 := xy; rw [e] at hxy; exact hxy)
            by_cases my : M y.1; · exact .inl (mx.tail xy my)
            exact .inr (.inr (.inr (Subtype.ext (hM_ex x.1 y.1 mx.last xy ⟨ky, ry, yh1, yh2⟩ my))))
          · have cz : C y.1 = 0 := (D.not_O_iff_zero y.1).1 oy
            have hxy : G.adj x.1 y.1 := xy
            rcases D.only_zero y.1 cz with e | e | e | e | e
            · rw [e] at hxy; exact absurd hxy (hK_nr x.1 (subM x.1 mx.last).1 (subM x.1 mx.last).2.1)
            · rw [e] at hxy; exact absurd hxy (hM_nw1 x.1 mx.last)
            · rw [e] at hxy; exact absurd ⟨x.1, mx, hxy⟩ hMc_w2
            · rw [e] at hxy; exact absurd hxy (hK_nw3 x.1 (subM x.1 mx.last).1 (subM x.1 mx.last).2.1)
            · rw [e] at hxy; exact absurd hxy (hK_nw4 x.1 (subM x.1 mx.last).1 (subM x.1 mx.last).2.1))
        (fun x y mx xnc xy ry => xnc (Subtype.ext (Gcut.exitK y.1 x.1 ry (G.symm xy) (subM x.1 mx.last).1 (subM x.1 mx.last).2.1)))
        (fun x y xr xw1 xw2 xw3 xw4 nrx _ xy => by
          have hxK : D.K x.1 := D.sub_eq_K xr xw1 xw2 xw3 xw4
          exact ⟨fun e => hK_nr x.1 hxK nrx (by subst e; exact xy),
            fun e => hK_nw3 x.1 hxK nrx (by subst e; exact xy),
            fun e => hK_nw4 x.1 hxK nrx (by subst e; exact xy)⟩)
        (fun x hx => by
          by_cases e3 : x.1 = D.x₃; · exact e3 ▸ Gcut.x3
          by_cases e4 : x.1 = D.x₄; · exact e4 ▸ Gcut.x4
          simp [P34S, single, e3, e4] at hx)
        hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
        hno3 hno4
    · -- `M a₁_0 ∧ M b₁_0` and `Mc ≁ w₂`: check `Ma ~ w₂` or `Mb ~ w₂`, else `L8_two_cut_contradiction` on `Mc ∪ Ma ∪ Mb`!
      by_cases hMa_w2 : ∃ u, Join G M a₁_0 u ∧ G.adj u D.w₂
      · exact close_2c_w2 M s₂ subM mc hM_nh2 hM_nw1 hs2P ns2M hM_ex a₁_0 b₁_0 ha₁_0 hb₁_0 hP₁_0 ha1M (.inr hMa_w2)
      by_cases hMb_w2 : ∃ u, Join G M b₁_0 u ∧ G.adj u D.w₂
      · exact close_2c_w2 M s₂ subM mc hM_nh2 hM_nw1 hs2P ns2M hM_ex b₁_0 a₁_0 hb₁_0 ha₁_0 (fun v => by have := hP₁_0 v; omega) hb1M (.inr hMb_w2)
      by_cases hp1c : 1 ≤ D.P₁ c
      · -- Already handled by `L6_general_M_contradiction`!
        left; exfalso
        have hno3 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 3) w3S 2 := fun hd =>
          hno_R_c3_w3 (.inl hp1c) (D.subGraph_delivers (fun x => by
            simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
        have hno4 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 3) w4S 2 := fun hd =>
          hno_R_c3_w4 (.inl hp1c) (D.subGraph_delivers (fun x => by
            simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
        refine L6_general_M_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
          (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := cS) (s₁ := h1S) (s₂ := s2S)
          (R := fun x => R x.1) (M := fun x => Mc x.1) (P₃₄ := P34S)
          (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
          (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2)
          (dne dch1) (dne (show c ≠ s₂ from fun e => ns2M (e ▸ mc))) (dne hs2P.2.2.1.symm)
          (fun x rx => have h := D.O_ne_r_w (Gcut.sub x.1 rx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
          (fun x mx => have p := subM x.1 mx.last; have h := D.O_ne_r_w p.1.last
            ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, p.2.1, dne p.2.2.1, dne (show x.1 ≠ s₂ from fun e => ns2M (e ▸ mx.last))⟩)
          (.refl mc)
          (have h := D.O_ne_r_w D.O_h₁; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nh1⟩)
          (have h := D.O_ne_r_w hs2P.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hs2P.2.1⟩)
          (fun x y rx xy => by
            rcases GoodCut6A.ex_all D Gcut x.1 y.1 rx xy with h | h | h | h
            · exact .inl h
            · exact .inr (.inl (Subtype.ext h))
            · exact .inr (.inr (.inl (Subtype.ext h)))
            · exact .inr (.inr (.inr (Subtype.ext h))))
          (fun x y mx xy => by
            by_cases oy : D.O y.1
            · have ky : D.K y.1 := (subM x.1 mx.last).1.tail xy oy
              by_cases ry : R y.1; · exact .inr (.inl ry)
              by_cases yh1 : y.1 = D.h₁; · exact .inr (.inr (.inl (Subtype.ext yh1)))
              have yh2 : y.1 ≠ D.h₂ := fun e => hM_nh2 x.1 mx.last (by have hxy : G.adj x.1 y.1 := xy; rw [e] at hxy; exact hxy)
              by_cases my : M y.1; · exact .inl (mx.tail xy my)
              exact .inr (.inr (.inr (Subtype.ext (hM_ex x.1 y.1 mx.last xy ⟨ky, ry, yh1, yh2⟩ my))))
            · have cz : C y.1 = 0 := (D.not_O_iff_zero y.1).1 oy
              have hxy : G.adj x.1 y.1 := xy
              rcases D.only_zero y.1 cz with e | e | e | e | e
              · rw [e] at hxy; exact absurd hxy (hK_nr x.1 (subM x.1 mx.last).1 (subM x.1 mx.last).2.1)
              · rw [e] at hxy; exact absurd hxy (hM_nw1 x.1 mx.last)
              · rw [e] at hxy; exact absurd ⟨x.1, mx, hxy⟩ hMc_w2
              · rw [e] at hxy; exact absurd hxy (hK_nw3 x.1 (subM x.1 mx.last).1 (subM x.1 mx.last).2.1)
              · rw [e] at hxy; exact absurd hxy (hK_nw4 x.1 (subM x.1 mx.last).1 (subM x.1 mx.last).2.1))
          (fun x y mx xnc xy ry => xnc (Subtype.ext (Gcut.exitK y.1 x.1 ry (G.symm xy) (subM x.1 mx.last).1 (subM x.1 mx.last).2.1)))
          (fun x y xr xw1 xw2 xw3 xw4 nrx _ xy => by
            have hxK : D.K x.1 := D.sub_eq_K xr xw1 xw2 xw3 xw4
            exact ⟨fun e => hK_nr x.1 hxK nrx (by subst e; exact xy),
              fun e => hK_nw3 x.1 hxK nrx (by subst e; exact xy),
              fun e => hK_nw4 x.1 hxK nrx (by subst e; exact xy)⟩)
          (fun x hx => by
            by_cases e3 : x.1 = D.x₃; · exact e3 ▸ Gcut.x3
            by_cases e4 : x.1 = D.x₄; · exact e4 ▸ Gcut.x4
            simp [P34S, single, e3, e4] at hx)
          hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
          hno3 hno4
      -- `D.P₁ c = 0`, `M₃ := Mc ∪ Ma ∪ Mb` misses `w₂`: close by `L8_two_cut_contradiction`!
      left; exfalso
      let M₃ : V → Prop := fun v => Mc v ∨ Join G M a₁_0 v ∨ Join G M b₁_0 v
      have hM3_M : ∀ v, M₃ v → M v := fun v h => h.elim (fun j => j.last) (fun h => h.elim (fun j => j.last) (fun j => j.last))
      let P1S : Board {v // D.S v} := fun x => D.P₁ x.1
      have hP1_mass : mass D.subGraph P1S = 4 :=
        (D.subGraph_mass (f := D.P₁) fun v nsv => Classical.byContradiction fun h => nsv (.inl (D.sP₁_K v (by omega)))).trans D.f₁.four
      have hno3 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 2) w3S 2 := fun hd =>
        hno_R_c2_w3 (D.subGraph_delivers (fun x => by
          simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
      have hno4 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 2) w4S 2 := fun hd =>
        hno_R_c2_w4 (D.subGraph_delivers (fun x => by
          simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
      refine L8_two_cut_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
        (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := cS) (s₁ := h1S) (s₂ := s2S)
        (R := fun x => R x.1) (M := fun x => M₃ x.1) (P₁ := P1S) (P₃₄ := P34S)
        (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
        (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2)
        (dne dch1) (dne (show c ≠ s₂ from fun e => ns2M (e ▸ mc))) (dne hs2P.2.2.1.symm)
        (fun x rx => have h := D.O_ne_r_w (Gcut.sub x.1 rx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
        (fun x mx => have p := subM x.1 (hM3_M x.1 mx); have h := D.O_ne_r_w p.1.last
          ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, p.2.1, dne p.2.2.1, dne (show x.1 ≠ s₂ from fun e => ns2M (e ▸ hM3_M x.1 mx))⟩)
        (.inl (.refl mc))
        (have h := D.O_ne_r_w D.O_h₁; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nh1⟩)
        (have h := D.O_ne_r_w hs2P.1.last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, hs2P.2.1⟩)
        (fun x y rx xy => by
          rcases GoodCut6A.ex_all D Gcut x.1 y.1 rx xy with h | h | h | h
          · exact .inl h
          · exact .inr (.inl (Subtype.ext h))
          · exact .inr (.inr (.inl (Subtype.ext h)))
          · exact .inr (.inr (.inr (Subtype.ext h))))
        (fun x y mx xy => by
          by_cases oy : D.O y.1
          · have ky : D.K y.1 := (subM x.1 (hM3_M x.1 mx)).1.tail xy oy
            by_cases ry : R y.1; · exact .inr (.inl ry)
            by_cases yh1 : y.1 = D.h₁; · exact .inr (.inr (.inl (Subtype.ext yh1)))
            have yh2 : y.1 ≠ D.h₂ := fun e => hM_nh2 x.1 (hM3_M x.1 mx) (by have hxy : G.adj x.1 y.1 := xy; rw [e] at hxy; exact hxy)
            by_cases my : M y.1
            · exact .inl (mx.elim (fun j => .inl (j.tail xy my)) (fun h => h.elim (fun j => .inr (.inl (j.tail xy my))) (fun j => .inr (.inr (j.tail xy my)))))
            exact .inr (.inr (.inr (Subtype.ext (hM_ex x.1 y.1 (hM3_M x.1 mx) xy ⟨ky, ry, yh1, yh2⟩ my))))
          · have cz : C y.1 = 0 := (D.not_O_iff_zero y.1).1 oy
            have hxy : G.adj x.1 y.1 := xy
            rcases D.only_zero y.1 cz with e | e | e | e | e
            · rw [e] at hxy; exact absurd hxy (hK_nr x.1 (subM x.1 (hM3_M x.1 mx)).1 (subM x.1 (hM3_M x.1 mx)).2.1)
            · rw [e] at hxy; exact absurd hxy (hM_nw1 x.1 (hM3_M x.1 mx))
            · rw [e] at hxy; exact mx.elim (fun j => absurd ⟨x.1, j, hxy⟩ hMc_w2)
                (fun h => h.elim (fun j => absurd ⟨x.1, j, hxy⟩ hMa_w2) (fun j => absurd ⟨x.1, j, hxy⟩ hMb_w2))
            · rw [e] at hxy; exact absurd hxy (hK_nw3 x.1 (subM x.1 (hM3_M x.1 mx)).1 (subM x.1 (hM3_M x.1 mx)).2.1)
            · rw [e] at hxy; exact absurd hxy (hK_nw4 x.1 (subM x.1 (hM3_M x.1 mx)).1 (subM x.1 (hM3_M x.1 mx)).2.1))
        (fun x y mx xnc xy ry => xnc (Subtype.ext (Gcut.exitK y.1 x.1 ry (G.symm xy) (subM x.1 (hM3_M x.1 mx)).1 (subM x.1 (hM3_M x.1 mx)).2.1)))
        (fun x y xr xw1 xw2 xw3 xw4 nrx _ xy => by
          have hxK : D.K x.1 := D.sub_eq_K xr xw1 xw2 xw3 xw4
          exact ⟨fun e => hK_nr x.1 hxK nrx (by subst e; exact xy),
            fun e => hK_nw3 x.1 hxK nrx (by subst e; exact xy),
            fun e => hK_nw4 x.1 hxK nrx (by subst e; exact xy)⟩)
        (fun x hx => by
          have hnc : x ≠ cS := fun e => hp1c (by have hv : x.1 = c := congrArg Subtype.val e; exact hv ▸ hx)
          by_cases e1 : x.1 = a₁_0; · exact ⟨.inr (.inl (e1.symm ▸ .refl ha1M)), hnc⟩
          by_cases e2 : x.1 = b₁_0; · exact ⟨.inr (.inr (e2.symm ▸ .refl hb1M)), hnc⟩
          have := hP₁_0 x.1; simp [P1S, single, e1, e2] at hx this; omega)
        hP1_mass (fun x => D.f₁.even x.1)
        (fun x hx => by
          by_cases e3 : x.1 = D.x₃; · exact e3 ▸ Gcut.x3
          by_cases e4 : x.1 = D.x₄; · exact e4 ▸ Gcut.x4
          simp [P34S, single, e3, e4] at hx)
        hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
        hno3 hno4
  -- Helper 6: One `menger_cap (k = 4)` step for `(a₁', b₁')`!
  -- Returns: win OR `U` OR a Subcase 2c cut `M` (`M c, M a₁', M ≁ h₂, M ≁ w₁, |Shell(Pass, M)| = 1`)!
  have menger4_step : ∀ (a₁' b₁' : V), G.adj a₁' D.h₁ → G.adj b₁' D.h₁ →
      (∀ v, D.P₁ v = single a₁' 2 v + single b₁' 2 v) →
      (Delivers G C r 2 ∨
       ∃ U : V → Prop, (∀ v, U v → Pass v) ∧ U c ∧ (∀ v, 1 ≤ D.P₂ v → U v) ∧
         (∀ u, U u → ¬ G.adj u D.w₁) ∧ (∀ u v, U u → G.adj u v → Pass v → U v)) ∨
      ∃ M : V → Prop, (∀ v, M v → Pass v) ∧ M c ∧ M a₁' ∧
        (∀ u, M u → ¬ G.adj u D.h₂) ∧ (∀ u, M u → ¬ G.adj u D.w₁) ∧
        sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) = 1 := by
    intro a₁' b₁' ha₁' hb₁' hP₁'
    have ha1'P : Pass a₁' := sP1_Pass a₁' (by rw [hP₁' a₁']; simp [single]; omega)
    let Sink : V → Prop := fun v => v = D.h₂ ∨ v = D.w₁
    let cs : V → Nat := fun v => if v = D.h₂ then 3 else 1
    let sup : V → Nat := fun v => single a₁' 1 v + D.P₂ v / 2 + single c 1 v
    have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
      have na : v ≠ a₁' := hs.elim (fun e => e ▸ ha1'P.2.2.2.symm) (fun e => e ▸ (D.O_ne_r_w ha1'P.1.last).2.1.symm)
      have nc : v ≠ c := hs.elim (fun e => e ▸ dch2.symm) (fun e => e ▸ (D.O_ne_r_w Gcut.cK.last).2.1.symm)
      have np2 : D.P₂ v = 0 := Classical.byContradiction fun h =>
        hs.elim (fun e => (sP2_Pass v (by omega)).2.2.2 e) (fun e => (D.O_ne_r_w (sP2_Pass v (by omega)).1.last).2.1 e)
      simp [sup, single, na, nc, np2]
    have hB : ∀ v, ¬ Sink v → (@ite _ (Pass v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤
        (onSet Pass ⊞ single a₁' 2 ⊞ D.P₂ ⊞ single c 2) v := fun v _ => by
      have ev := D.f₂.even v
      dsimp only [addBoard, onSet, sup, single]
      split <;> split <;> split <;> omega
    rcases menger_cap (G := G) sup cs Pass Sink 4 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨S₀, subS, small⟩
    · left; left
      have hcan := can_of_menger_cap (B := onSet Pass ⊞ single a₁' 2 ⊞ D.P₂ ⊞ single c 2) adj stop bal hB
      have hsum : into G m D.h₂ + into G m D.w₁ = 4 := by
        have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
            total G.verts (fun v => (if v = D.h₂ then into G m D.h₂ else 0) + (if v = D.w₁ then into G m D.w₁ else 0)) :=
          total_congr fun v _ => by
            by_cases e1 : v = D.h₂; · subst v; simp [Sink, (D.O_ne_r_w D.O_h₂).2.1]
            by_cases e2 : v = D.w₁; · subst v; simp [Sink, e1]
            simp [Sink, e1, e2]
        have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 4 :=
          (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
        rw [eq2, total_add, total_ite_eq G.nodup (G.complete D.h₂), total_ite_eq G.nodup (G.complete D.w₁)] at hit'
        exact hit'
      have ch2 : into G m D.h₂ ≤ 3 := by have := cap D.h₂ (.inl rfl); simp only [cs, ite_true] at this; exact this
      have cw1 : into G m D.w₁ ≤ 1 := by
        have := cap D.w₁ (.inr rfl); simp only [cs, if_neg (D.O_ne_r_w D.O_h₂).2.1.symm] at this; exact this
      have h31 : Can G (onSet Pass ⊞ single a₁' 2 ⊞ D.P₂ ⊞ single c 2) (single D.h₂ 3 ⊞ single D.w₁ 1) := hcan.less fun v => by
        by_cases e1 : v = D.h₂; · subst v; simp [Sink, addBoard, single, (D.O_ne_r_w D.O_h₂).2.1]; omega
        by_cases e2 : v = D.w₁; · subst v; simp [Sink, addBoard, single, e1]; omega
        simp [addBoard, single, e1, e2]
      have h31R : Can G (onSet Pass ⊞ single a₁' 2 ⊞ D.P₂ ⊞ (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2)) (single D.h₂ 3 ⊞ single D.w₁ 1) :=
        ((hR_to_c.left (onSet Pass ⊞ single a₁' 2 ⊞ D.P₂)).trans (h31.more fun v => by simp only [addBoard]; omega)).more fun v => by
          simp only [addBoard]; omega
      have w1_step : Can G (single D.h₂ 3 ⊞ single D.h₂ 1) (single r 1) :=
        (D.can_hub4_r D.f₂.hw D.f₂.door.1).more fun v => by by_cases e : v = D.h₂ <;> simp [addBoard, single, e]
      have w2_step : Can G (single D.w₁ 1 ⊞ (single b₁' 2 ⊞ single D.h₁ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.f₁.door.1 (Can.refl _) (LeafFiveProof.can_half_door hb₁' D.f₁.hw)
      refine Can.deliver.1 ((h31R.left (single D.h₂ 1 ⊞ (single b₁' 2 ⊞ single D.h₁ 1))).trans
        (((w1_step.add w2_step).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]).more fun v => by
          simp only [addBoard]; omega) |>.more fun v => ?_)
      have hc := D.cover v; have hkr := hcov_KR v; have hp12 := hcov_P12 v; have hp1 := hP₁' v
      unfold FFHH.O at hkr; simp only [addBoard]; omega
    · -- Cut `M := S₀ ∩ Pass`: `sup_out + |Shell(Pass, M)| + 3*[M ~ h₂] + [M ~ w₁] ≤ 3`!
      let M : V → Prop := fun v => S₀ v ∧ Pass v
      have hcut : (if ¬ M a₁' then 1 else 0) + total G.verts (fun v => if ¬ M v then D.P₂ v / 2 else 0) +
          (if ¬ M c then 1 else 0) + sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) +
          (if ∃ u, M u ∧ G.adj u D.h₂ then 3 else 0) + (if ∃ u, M u ∧ G.adj u D.w₁ then 1 else 0) ≤ 3 := by
        have hsup1 : total G.verts (fun v => if ¬ M v then sup v else 0) =
            total G.verts (fun v => if ¬ S₀ v then sup v else 0) :=
          total_congr fun v _ => by
            by_cases pv : Pass v; · by_cases sv : S₀ v <;> simp [M, sv, pv]
            · have na : v ≠ a₁' := fun e => pv (e ▸ ha1'P)
              have nc : v ≠ c := fun e => pv (e ▸ hcPass)
              have np2 : D.P₂ v = 0 := Classical.byContradiction fun h => pv (sP2_Pass v (by omega))
              simp [sup, single, na, nc, np2]
        have hsup2 : total G.verts (fun v => if ¬ M v then sup v else 0) =
            (if ¬ M a₁' then 1 else 0) + total G.verts (fun v => if ¬ M v then D.P₂ v / 2 else 0) + (if ¬ M c then 1 else 0) := by
          have h1 : total G.verts (fun v => if ¬ M v then sup v else 0) =
              total G.verts (fun v => (if v = a₁' then (if ¬ M a₁' then 1 else 0) else 0) +
                (if ¬ M v then D.P₂ v / 2 else 0) + (if v = c then (if ¬ M c then 1 else 0) else 0)) :=
            total_congr fun v _ => by
              dsimp only [sup, single]
              by_cases ea : v = a₁'
              · subst v; by_cases ec : a₁' = c
                · subst ec; by_cases mv : M a₁' <;> simp [mv]
                · by_cases mv : M a₁' <;> simp [mv, ec]
              · by_cases ec : v = c
                · subst v; by_cases mv : M c <;> simp [mv, ea]
                · by_cases mv : M v <;> simp [mv, ea, ec]
          rw [h1, total_add, total_add, total_ite_eq G.nodup (G.complete a₁'), total_ite_eq G.nodup (G.complete c)]
        have eq_rhs : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) +
            (if ∃ u, M u ∧ G.adj u D.h₂ then 3 else 0) + (if ∃ u, M u ∧ G.adj u D.w₁ then 1 else 0) =
            total G.verts (fun w => (if ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w then 1 else 0) +
              (if w = D.h₂ then (if ∃ u, M u ∧ G.adj u D.h₂ then 3 else 0) else 0) +
              (if w = D.w₁ then (if ∃ u, M u ∧ G.adj u D.w₁ then 1 else 0) else 0)) := by
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete D.h₂), total_ite_eq G.nodup (G.complete D.w₁)]
          unfold sites; congr 2; exact total_congr fun w _ => by by_cases h : ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w <;> simp [h]
        have le_cut : total G.verts (fun w => (if ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w then 1 else 0) +
              (if w = D.h₂ then (if ∃ u, M u ∧ G.adj u D.h₂ then 3 else 0) else 0) +
              (if w = D.w₁ then (if ∃ u, M u ∧ G.adj u D.w₁ then 1 else 0) else 0)) ≤
            total G.verts (fun w => if ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w then
              (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
          refine total_le_total fun w _ => ?_
          by_cases wh : w = D.h₂
          · subst w; have nrs : ¬ S₀ D.h₂ := fun h => subS D.h₂ h (.inl rfl)
            have np : ¬ Pass D.h₂ := fun h => h.2.2.2 rfl
            simp only [np, false_and, and_false, (D.O_ne_r_w D.O_h₂).2.1, if_false, ite_true]
            by_cases ex : ∃ u, M u ∧ G.adj u D.h₂
            · obtain ⟨u, hu, uh⟩ := ex; have ex' : ∃ u, M u ∧ G.adj u D.h₂ := ⟨u, hu, uh⟩
              have h2 : ¬ S₀ D.h₂ ∧ ∃ u, S₀ u ∧ G.adj u D.h₂ := ⟨nrs, u, hu.1, uh⟩
              have hs : Sink D.h₂ := .inl rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs, ite_true]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww : w = D.w₁
            · subst w; have nrs : ¬ S₀ D.w₁ := fun h => subS D.w₁ h (.inr rfl)
              have np : ¬ Pass D.w₁ := fun h => (D.O_ne_r_w h.1.last).2.1 rfl
              simp only [np, false_and, and_false, wh, if_false, ite_true]
              by_cases ex : ∃ u, M u ∧ G.adj u D.w₁
              · obtain ⟨u, hu, uw⟩ := ex; have ex' : ∃ u, M u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩
                have h2 : ¬ S₀ D.w₁ ∧ ∃ u, S₀ u ∧ G.adj u D.w₁ := ⟨nrs, u, hu.1, uw⟩
                have hs : Sink D.w₁ := .inr rfl; simp only [if_pos ex', if_pos h2, if_pos hs, cs, if_neg wh]; omega
              · simp only [if_neg ex]; omega
            · simp only [wh, ww, if_false]
              by_cases hw : ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w
              · obtain ⟨nmw, pw, u, hu, uw⟩ := hw; have hw' : ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w := ⟨nmw, pw, u, hu, uw⟩
                have nrs : ¬ S₀ w := fun h => nmw ⟨h, pw⟩
                have h2 : ¬ S₀ w ∧ ∃ u, S₀ u ∧ G.adj u w := ⟨nrs, u, hu.1, uw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wh ww
                simp only [if_pos hw', if_pos h2, if_neg ns, if_pos pw]; omega
              · simp only [if_neg hw]; omega
        omega
      -- Case 1: `M ~ h₂` ⇒ RETURN `U := M`!
      by_cases hM_h2 : ∃ u, M u ∧ G.adj u D.h₂
      · left; right
        rw [if_pos hM_h2] at hcut
        have hMc : M c := Classical.byContradiction fun nc => by rw [if_pos nc] at hcut; omega
        have hM_nw1 : ∀ u, M u → ¬ G.adj u D.w₁ := fun u mu uw => by
          have ex : ∃ u, M u ∧ G.adj u D.w₁ := ⟨u, mu, uw⟩; rw [if_pos ex] at hcut; omega
        have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) = 0 := by omega
        have hp20 : total G.verts (fun v => if ¬ M v then D.P₂ v / 2 else 0) = 0 := by omega
        refine ⟨M, fun _ h => h.2, hMc, fun v hv => Classical.byContradiction fun nmv => ?_, hM_nw1,
          fun x y mx xy py => Classical.byContradiction fun nmy => by
            have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) (a := y) ⟨nmy, py, x, mx, xy⟩
            omega⟩
        have ev := D.f₂.even v
        have hle := le_total_of_mem (f := fun x => if ¬ M x then D.P₂ x / 2 else 0) (G.complete v)
        simp only [if_pos nmv] at hle; omega
      -- Case 2: `M ≁ h₂` ⇒ `P₂` is completely outside `M`, so `P₂_out / 2 = 2`!
      rw [if_neg hM_h2] at hcut
      have hM_nh2 : ∀ u, M u → ¬ G.adj u D.h₂ := fun u mu uh => hM_h2 ⟨u, mu, uh⟩
      have hp2_out : total G.verts (fun v => if ¬ M v then D.P₂ v / 2 else 0) = 2 := by
        have eq1 : total G.verts (fun v => if ¬ M v then D.P₂ v / 2 else 0) = total G.verts (fun v => D.P₂ v / 2) :=
          total_congr fun v _ => by
            by_cases mv : M v
            · have pz : D.P₂ v = 0 := Classical.byContradiction fun h => hM_nh2 v mv (D.f₂.near v (by omega))
              simp [mv, pz]
            · simp [mv]
        rw [eq1]; exact D.full_half_four D.f₂
      rw [hp2_out] at hcut
      by_cases hMc : M c
      · -- `M c`: `|Shell(Pass, M)| ≥ 1` ⇒ `|Shell| = 1, M a₁', M ≁ w₁`!
        have hge1 := shell_ge1_of_c_nh2 M (fun _ h => h.2) hMc hM_nh2
        have hMa1 : M a₁' := Classical.byContradiction fun na => by rw [if_pos na] at hcut; omega
        have hM_nw1 : ∀ u, M u → ¬ G.adj u D.w₁ := fun u mu uw => by
          have ex : ∃ u, M u ∧ G.adj u D.w₁ := ⟨u, mu, uw⟩; rw [if_pos ex] at hcut; omega
        exact .inr ⟨M, fun _ h => h.2, hMc, hMa1, hM_nh2, hM_nw1, by omega⟩
      · -- `¬ M c`: Subcase 2b ⇒ `M a₁'`, `|Shell| = 0`, `M ≁ w₁` ⇒ `A₁ := Join Pass a₁' ~ w₂` ⇒ `close_2b`!
        left
        rw [if_pos hMc] at hcut
        have hMa1 : M a₁' := Classical.byContradiction fun na => by rw [if_pos na] at hcut; omega
        have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) = 0 := by omega
        have hM_nw1 : ∀ u, M u → ¬ G.adj u D.w₁ := fun u mu uw => by
          have ex : ∃ u, M u ∧ G.adj u D.w₁ := ⟨u, mu, uw⟩; rw [if_pos ex] at hcut; omega
        let A₁ : V → Prop := Join G Pass a₁'
        have hA1_subM : ∀ v, A₁ v → M v := fun v jv => by
          induction jv with
          | refl => exact hMa1
          | @tail x y jx xy py ih =>
            apply Classical.byContradiction; intro nmy
            have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ u, M u ∧ G.adj u w) (a := y) ⟨nmy, py, x, ih, xy⟩
            omega
        have nrA1 : ¬ A₁ r := fun j => (D.O_ne_r_w j.last.1.last).1 rfl
        obtain ⟨x, z, hx, nz, xz, zh1, _⟩ := cutless_of_two D.conn A₁ D.h₁ (D.O_ne_r_w D.O_h₁).1
          ⟨a₁', .refl ha1'P⟩ nrA1 (fun _ _ => id)
        have nOz : ¬ D.O z := fun oz => by
          have kz : D.K z := hx.last.1.tail xz oz
          by_cases rz : R z
          · exact hMc ((Gcut.exitK z x rz (G.symm xz) hx.last.1 hx.last.2.1) ▸ hA1_subM x hx)
          · have zh2 : z ≠ D.h₂ := fun e => hM_nh2 x (hA1_subM x hx) (e ▸ xz)
            exact nz (hx.tail xz ⟨kz, rz, zh1, zh2⟩)
        have cz : C z = 0 := (D.not_O_iff_zero z).1 nOz
        rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl
        · exact absurd xz (hK_nr x hx.last.1 hx.last.2.1)
        · exact absurd xz (hM_nw1 x (hA1_subM x hx))
        · exact close_2b a₁' b₁' ha₁' hb₁' hP₁' A₁ (fun _ j => j.last)
            (fun p q hp hq => (Join.in_comp hp.symm hp).trans (Join.in_comp hq (.refl ha1'P)))
            (.refl ha1'P) (fun j => hMc (hA1_subM c j))
            (fun j => hM_nh2 a₂ (hA1_subM a₂ j) ha₂) (fun j => hM_nh2 b₂ (hA1_subM b₂ j) hb₂)
            (fun p q hp pq pqP => hp.tail pq pqP) ⟨x, hx, xz⟩
        · exact absurd xz (hK_nw3 x hx.last.1 hx.last.2.1)
        · exact absurd xz (hK_nw4 x hx.last.1 hx.last.2.1)
  -- Execute `menger4_step` for `a₁_0`: if Subcase 2c with `P₁ c = 0` and `¬ M b₁_0`, repeat for `b₁_0` and take union `M ∪ M'`!
  rcases menger4_step a₁_0 b₁_0 ha₁_0 hb₁_0 hP₁_0 with hdone | ⟨M₁, sub1, mc1, ma1, nh2_1, nw1_1, sh1⟩
  · exact hdone
  by_cases hcond1 : 1 ≤ D.P₁ c ∨ M₁ b₁_0
  · obtain ⟨s₂, hs2⟩ := site_of (G := G) (p := fun w => ¬ M₁ w ∧ Pass w ∧ ∃ u, M₁ u ∧ G.adj u w) (by omega)
    have hM1_ex : ∀ x y, M₁ x → G.adj x y → Pass y → ¬ M₁ y → y = s₂ := fun x y hx xy py nmy => by
      apply Classical.byContradiction; intro ys
      have d1 := sites_drop (G := G) (p := fun w => ¬ M₁ w ∧ Pass w ∧ ∃ u, M₁ u ∧ G.adj u w) hs2
      have d2 := sites_drop (G := G) (p := fun w => (¬ M₁ w ∧ Pass w ∧ ∃ u, M₁ u ∧ G.adj u w) ∧ w ≠ s₂)
        (a := y) ⟨⟨nmy, py, x, hx, xy⟩, ys⟩
      omega
    exact close_2c_full M₁ s₂ sub1 mc1 nh2_1 nw1_1 hs2.2.1 hs2.1 hM1_ex (hcond1.imp id fun mb => ⟨ma1, mb⟩)
  -- Repeat `menger4_step` for `b₁_0`, take `Mu := M₁ ∪ M₂` (`|Shell(Pass, Mu)| = 1` by `shell_submod`), call `close_2c_full`!
  rcases menger4_step b₁_0 a₁_0 hb₁_0 ha₁_0 (fun v => by have := hP₁_0 v; omega) with hdone | ⟨M₂, sub2, mc2, mb2, nh2_2, nw1_2, sh2⟩
  · exact hdone
  let Mu : V → Prop := fun v => M₁ v ∨ M₂ v
  have hMu_sub : ∀ v, Mu v → Pass v := fun v h => h.elim (sub1 v) (sub2 v)
  have hMu_nh2 : ∀ u, Mu u → ¬ G.adj u D.h₂ := fun u h => h.elim (nh2_1 u) (nh2_2 u)
  have hMu_nw1 : ∀ u, Mu u → ¬ G.adj u D.w₁ := fun u h => h.elim (nw1_1 u) (nw1_2 u)
  have hsh_sub := shell_submod (G := G) (P := Pass) (A := M₁) (B := M₂)
  have hsh_i := shell_ge1_of_c_nh2 (fun v => M₁ v ∧ M₂ v) (fun v h => sub1 v h.1) ⟨mc1, mc2⟩ (fun u h => nh2_1 u h.1)
  have hsh_u_ge := shell_ge1_of_c_nh2 Mu hMu_sub (.inl mc1) hMu_nh2
  have hsh_u_eq : sites G (fun w => ¬ Mu w ∧ Pass w ∧ ∃ u, Mu u ∧ G.adj u w) = 1 := by
    dsimp only [Mu] at hsh_u_ge ⊢; omega
  obtain ⟨s₂, hs2⟩ := site_of (G := G) (p := fun w => ¬ Mu w ∧ Pass w ∧ ∃ u, Mu u ∧ G.adj u w) (by omega)
  have hMu_ex : ∀ x y, Mu x → G.adj x y → Pass y → ¬ Mu y → y = s₂ := fun x y hx xy py nmy => by
    apply Classical.byContradiction; intro ys
    have d1 := sites_drop (G := G) (p := fun w => ¬ Mu w ∧ Pass w ∧ ∃ u, Mu u ∧ G.adj u w) hs2
    have d2 := sites_drop (G := G) (p := fun w => (¬ Mu w ∧ Pass w ∧ ∃ u, Mu u ∧ G.adj u w) ∧ w ≠ s₂)
      (a := y) ⟨⟨nmy, py, x, hx, xy⟩, ys⟩
    omega
  exact close_2c_full Mu s₂ hMu_sub (.inl mc1) hMu_nh2 hMu_nw1 hs2.2.1 hs2.1 hMu_ex (.inr ⟨.inl ma1, .inr mb2⟩)

/-! ## Step A3: `FFHH.case_c_generic_subcaseA` -/

theorem case_c_generic_subcaseA (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c)
    (hmax : ∀ R' c', D.GoodCut6A R' c' → sites G R' ≤ sites G R)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂) (dch3 : c ≠ D.h₃) (dch4 : c ≠ D.h₄)
    (hR_to_c : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2))
    (hno_R_c2_w3 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₃ 2)
    (hno_R_c2_w4 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₄ 2)
    (hno_R_c3_w3 : (1 ≤ D.P₁ c ∨ 1 ≤ D.P₂ c) → ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₃ 2)
    (hno_R_c3_w4 : (1 ≤ D.P₁ c ∨ 1 ≤ D.P₂ c) → ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₄ 2)
    (hK_nr : ∀ u, D.K u → ¬ R u → ¬ G.adj u r)
    (hK_nw3 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃)
    (hK_nw4 : ∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄)
    (hj_h1 : Join G (fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₁) c D.h₂)
    (hj_h2 : Join G (fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₂) c D.h₁) :
    Delivers G C r 2 := by
  classical
  rcases D.extract_no_w1_A j12 jh₃ jh₄ Gcut hmax dch1 dch2 dch3 dch4 hR_to_c hno_R_c2_w3 hno_R_c2_w4
      hno_R_c3_w3 hno_R_c3_w4 hK_nr hK_nw3 hK_nw4 hj_h1 hj_h2 with
    hwin | ⟨U₁, sub1, uc1, sP2_1, nw1_1, cl1⟩
  · exact hwin
  have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
  have Gcut' : D.swap12.GoodCut6A R c :=
    ⟨fun v rv => (hKeq v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq c).2 Gcut.cK, Gcut.nc,
     fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
  have hmax' : ∀ R' c', D.swap12.GoodCut6A R' c' → sites G R' ≤ sites G R := fun R' c' G' =>
    hmax R' c' ⟨fun v rv => (hKeq v).1 (G'.sub v rv), G'.x3, G'.x4, (hKeq c').1 G'.cK, G'.nc,
      fun u v hu uv kv nrv => G'.exitK u v hu uv ((hKeq v).2 kv) nrv, G'.noR, G'.no2, G'.no1⟩
  rcases D.swap12.extract_no_w1_A ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄) Gcut' hmax'
      dch2 dch1 dch3 dch4 hR_to_c hno_R_c2_w3 hno_R_c2_w4
      (fun h => hno_R_c3_w3 h.symm) (fun h => hno_R_c3_w4 h.symm)
      (fun u ku => hK_nr u ((hKeq u).1 ku)) (fun u ku => hK_nw3 u ((hKeq u).1 ku)) (fun u ku => hK_nw4 u ((hKeq u).1 ku))
      (hj_h2.mono fun _ h => ⟨(hKeq _).2 h.1, h.2⟩) (hj_h1.mono fun _ h => ⟨(hKeq _).2 h.1, h.2⟩) with
    hwin | ⟨U₂, sub2', uc2, _, nw2_2, cl2'⟩
  · exact hwin
  let Pass : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₁ ∧ v ≠ D.h₂
  have cl2 : ∀ u v, U₂ u → G.adj u v → Pass v → U₂ v := fun u v hu uv pv =>
    cl2' u v hu uv ⟨(hKeq v).2 pv.1, pv.2.1, pv.2.2.2, pv.2.2.1⟩
  have hcPass : Pass c := ⟨Gcut.cK, Gcut.nc, dch1, dch2⟩
  let Cc : V → Prop := Join G Pass c
  have hCc_U1 : ∀ v, Cc v → U₁ v := fun v jv => by
    induction jv with
    | refl => exact uc1
    | @tail x y _ xy py ih => exact cl1 x y ih xy py
  have hCc_U2 : ∀ v, Cc v → U₂ v := fun v jv => by
    induction jv with
    | refl => exact uc2
    | @tail x y _ xy py ih => exact cl2 x y ih xy py
  have wr := D.w_ne_r
  let rS : {v // D.S v} := ⟨r, D.S_r⟩
  let w1S : {v // D.S v} := ⟨D.w₁, D.S_w1⟩; let w2S : {v // D.S v} := ⟨D.w₂, D.S_w2⟩
  let w3S : {v // D.S v} := ⟨D.w₃, D.S_w3⟩; let w4S : {v // D.S v} := ⟨D.w₄, D.S_w4⟩
  let cS : {v // D.S v} := ⟨c, .inl Gcut.cK⟩
  let h1S : {v // D.S v} := ⟨D.h₁, .inl D.K_h₁⟩; let h2S : {v // D.S v} := ⟨D.h₂, .inl j12⟩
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
  by_cases hp12c : 1 ≤ D.P₁ c ∨ 1 ≤ D.P₂ c
  · -- `1 ≤ P₁ c ∨ 1 ≤ P₂ c`: close by `L6_general_M_contradiction` on `Cc` (`s₁ := h₁, s₂ := h₂`)!
    exfalso
    have hno3 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 3) w3S 2 := fun hd =>
      hno_R_c3_w3 hp12c (D.subGraph_delivers (fun x => by
        simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
    have hno4 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 3) w4S 2 := fun hd =>
      hno_R_c3_w4 hp12c (D.subGraph_delivers (fun x => by
        simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
    refine L6_general_M_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
      (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := cS) (s₁ := h1S) (s₂ := h2S)
      (R := fun x => R x.1) (M := fun x => Cc x.1) (P₃₄ := P34S)
      (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
      (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne dch1) (dne dch2) (dne D.dh₁₂)
      (fun x rx => have h := D.O_ne_r_w (Gcut.sub x.1 rx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
      (fun x mx => have p := mx.last; have h := D.O_ne_r_w p.1.last
        ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, p.2.1, dne p.2.2.1, dne p.2.2.2⟩)
      (.refl hcPass)
      (have h := D.O_ne_r_w D.O_h₁; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nh1⟩)
      (have h := D.O_ne_r_w D.O_h₂; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nh2⟩)
      (fun x y rx xy => by
        rcases GoodCut6A.ex_all D Gcut x.1 y.1 rx xy with h | h | h | h
        · exact .inl h
        · exact .inr (.inl (Subtype.ext h))
        · exact .inr (.inr (.inl (Subtype.ext h)))
        · exact .inr (.inr (.inr (Subtype.ext h))))
      (fun x y mx xy => by
        by_cases oy : D.O y.1
        · have ky : D.K y.1 := mx.last.1.tail xy oy
          by_cases ry : R y.1; · exact .inr (.inl ry)
          by_cases yh1 : y.1 = D.h₁; · exact .inr (.inr (.inl (Subtype.ext yh1)))
          by_cases yh2 : y.1 = D.h₂; · exact .inr (.inr (.inr (Subtype.ext yh2)))
          exact .inl (mx.tail xy ⟨ky, ry, yh1, yh2⟩)
        · have cz : C y.1 = 0 := (D.not_O_iff_zero y.1).1 oy
          have hxy : G.adj x.1 y.1 := xy
          rcases D.only_zero y.1 cz with e | e | e | e | e
          · rw [e] at hxy; exact absurd hxy (hK_nr x.1 mx.last.1 mx.last.2.1)
          · rw [e] at hxy; exact absurd hxy (nw1_1 x.1 (hCc_U1 x.1 mx))
          · rw [e] at hxy; exact absurd hxy (nw2_2 x.1 (hCc_U2 x.1 mx))
          · rw [e] at hxy; exact absurd hxy (hK_nw3 x.1 mx.last.1 mx.last.2.1)
          · rw [e] at hxy; exact absurd hxy (hK_nw4 x.1 mx.last.1 mx.last.2.1))
      (fun x y mx xnc xy ry => xnc (Subtype.ext (Gcut.exitK y.1 x.1 ry (G.symm xy) mx.last.1 mx.last.2.1)))
      (fun x y xr xw1 xw2 xw3 xw4 nrx _ xy => by
        have hxK : D.K x.1 := D.sub_eq_K xr xw1 xw2 xw3 xw4
        exact ⟨fun e => hK_nr x.1 hxK nrx (by subst e; exact xy),
          fun e => hK_nw3 x.1 hxK nrx (by subst e; exact xy),
          fun e => hK_nw4 x.1 hxK nrx (by subst e; exact xy)⟩)
      (fun x hx => by
        by_cases e3 : x.1 = D.x₃; · exact e3 ▸ Gcut.x3
        by_cases e4 : x.1 = D.x₄; · exact e4 ▸ Gcut.x4
        simp [P34S, single, e3, e4] at hx)
      hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
      hno3 hno4
  -- `D.P₁ c = 0 ∧ D.P₂ c = 0`: check `Xa := Join Pass a₂` and `Xb := Join Pass b₂` against `w₂`, else `L8_two_cut_contradiction`!
  obtain ⟨a₁, b₁, ha₁, hb₁, hP₁⟩ := D.full_two_pairs D.f₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hP₂⟩ := D.full_two_pairs D.f₂
  have hP1_to_h1 : Can G D.P₁ (single D.h₁ 2) :=
    (((Can.move ha₁).add (Can.move hb₁)).less fun v => by by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).more fun v => by
      have := hP₁ v; simp only [addBoard]; omega
  have ha2U1 : U₁ a₂ := sP2_1 a₂ (by rw [hP₂ a₂]; simp [single]; omega)
  have hb2U1 : U₁ b₂ := sP2_1 b₂ (by rw [hP₂ b₂]; simp [single])
  have ha2P : Pass a₂ := sub1 a₂ ha2U1
  have hb2P : Pass b₂ := sub1 b₂ hb2U1
  have win_X_w2 : ∀ (a₂' b₂' : V), G.adj a₂' D.h₂ → G.adj b₂' D.h₂ →
      (∀ v, D.P₂ v = single a₂' 2 v + single b₂' 2 v) → Pass a₂' →
      (∃ u, Join G Pass a₂' u ∧ G.adj u D.w₂) → Delivers G C r 2 := by
    intro a₂' b₂' ha₂' hb₂' hP₂' ha2'P ⟨u, huX, uw2⟩
    let X : V → Prop := Join G Pass a₂'
    have disjCX : ∀ v, Cc v → ¬ X v := fun v cv xv => nw2_2 u (hCc_U2 u ((cv.trans xv.symm).trans huX)) uw2
    obtain ⟨zh1, jzh1_0, zh1_h1⟩ := hj_h2.hit_first dch1
    have jzh1 : Join G Pass c zh1 := jzh1_0.mono fun _ h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩
    have sCc_h1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Cc) (single D.h₁ 1) :=
      ((hR_to_c.left (onSet Cc)).trans
        ((D.send_one_from_comp (Join.in_comp jzh1 (.refl hcPass)) zh1_h1 (fun j => j.last.2.2.1 rfl)).more fun v => by
          simp only [addBoard, Cc]; omega)).more fun v => by simp only [addBoard]; omega
    have w1 : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ onSet Cc ⊞ D.P₁ ⊞ single D.h₁ 1) (single r 1) :=
      (((sCc_h1.add hP1_to_h1).left (single D.h₁ 1)).less (U := single D.h₁ 4) fun v => by
        by_cases e : v = D.h₁ <;> simp [addBoard, single, e]).trans (D.can_hub4_r D.f₁.hw D.f₁.door.1)
        |>.more fun v => by simp only [addBoard]; omega
    have sX_w2 : Can G (onSet X ⊞ single a₂' 2) (single D.w₂ 1) :=
      D.send_one_from_comp (Join.in_comp huX (.refl ha2'P)) uw2 (fun j => (D.O_ne_r_w j.last.1.last).2.2.1 rfl)
    have w2 : Can G (onSet X ⊞ single a₂' 2 ⊞ (single b₂' 2 ⊞ single D.h₂ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₂.door.1 sX_w2 (LeafFiveProof.can_half_door hb₂' D.f₂.hw)
    exact D.deliver_of_can w1 w2 fun v => by
      have hc := D.cover v; have hp2 := hP₂' v
      have hon : onSet R v + onSet Cc v + onSet X v + single D.h₁ 1 v + single D.h₂ 1 v ≤ onSet D.O v := by
        by_cases rv : R v
        · have n1 : ¬ Cc v := fun j => j.last.2.1 rv; have n2 : ¬ X v := fun j => j.last.2.1 rv
          have eh1 : v ≠ D.h₁ := fun e => GoodCut6A.nh1 D Gcut (e ▸ rv)
          have eh2 : v ≠ D.h₂ := fun e => GoodCut6A.nh2 D Gcut (e ▸ rv)
          simp [onSet, O, single, rv, n1, n2, eh1, eh2, (Gcut.sub v rv).last]
        · by_cases eh1 : v = D.h₁
          · subst v; have n1 : ¬ Cc D.h₁ := fun j => j.last.2.2.1 rfl; have n2 : ¬ X D.h₁ := fun j => j.last.2.2.1 rfl
            simp [onSet, O, single, rv, n1, n2, D.dh₁₂, D.O_h₁]
          · by_cases eh2 : v = D.h₂
            · subst v; have n1 : ¬ Cc D.h₂ := fun j => j.last.2.2.2 rfl; have n2 : ¬ X D.h₂ := fun j => j.last.2.2.2 rfl
              simp [onSet, O, single, rv, n1, n2, eh1, D.O_h₂]
            · by_cases cv : Cc v; · simp [onSet, O, single, rv, eh1, eh2, cv, disjCX v cv, cv.last.1.last]
              by_cases xv : X v; · simp [onSet, O, single, rv, eh1, eh2, cv, xv, xv.last.1.last]
              simp [onSet, single, rv, eh1, eh2, cv, xv]
      unfold FFHH.O at hon; simp only [addBoard]; omega
  by_cases hXa_w2 : ∃ u, Join G Pass a₂ u ∧ G.adj u D.w₂
  · exact win_X_w2 a₂ b₂ ha₂ hb₂ hP₂ ha2P hXa_w2
  by_cases hXb_w2 : ∃ u, Join G Pass b₂ u ∧ G.adj u D.w₂
  · exact win_X_w2 b₂ a₂ hb₂ ha₂ (fun v => by have := hP₂ v; omega) hb2P hXb_w2
  exfalso
  let M : V → Prop := fun v => Cc v ∨ Join G Pass a₂ v ∨ Join G Pass b₂ v
  have hXa_U1 : ∀ v, Join G Pass a₂ v → U₁ v := fun v j => by
    induction j with
    | refl => exact ha2U1
    | @tail x y _ xy py ih => exact cl1 x y ih xy py
  have hXb_U1 : ∀ v, Join G Pass b₂ v → U₁ v := fun v j => by
    induction j with
    | refl => exact hb2U1
    | @tail x y _ xy py ih => exact cl1 x y ih xy py
  have hM_U1 : ∀ v, M v → U₁ v := fun v hv => hv.elim (hCc_U1 v) (fun h => h.elim (hXa_U1 v) (hXb_U1 v))
  have hM_P : ∀ v, M v → Pass v := fun v hv => sub1 v (hM_U1 v hv)
  let P2S : Board {v // D.S v} := fun x => D.P₂ x.1
  have hP2_mass : mass D.subGraph P2S = 4 :=
    (D.subGraph_mass (f := D.P₂) fun v nsv => Classical.byContradiction fun h => nsv (.inl (D.sP₂_K j12 v (by omega)))).trans D.f₂.four
  have hno3 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 2) w3S 2 := fun hd =>
    hno_R_c2_w3 (D.subGraph_delivers (fun x => by
      simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
  have hno4 : ¬ Delivers D.subGraph (onSet (fun x => R x.1) ⊞ P34S ⊞ single cS 2) w4S 2 := fun hd =>
    hno_R_c2_w4 (D.subGraph_delivers (fun x => by
      simp only [addBoard, onSet, P34S, D.single_sub_eq, cS]; omega) hd)
  refine L8_two_cut_contradiction (G := D.subGraph) (r := rS) D.subGraph_upN
    (w₁ := w1S) (w₂ := w2S) (w₃ := w3S) (w₄ := w4S) (c := cS) (s₁ := h1S) (s₂ := h2S)
    (R := fun x => R x.1) (M := fun x => M x.1) (P₁ := P2S) (P₃₄ := P34S)
    (dne D.dw₁₂) (dne D.dw₁₃) (dne D.dw₁₄) (dne D.dw₂₃) (dne D.dw₂₄) (dne D.dw₃₄)
    (dne wr.1) (dne wr.2.1) (dne wr.2.2.1) (dne wr.2.2.2) (dne dch1) (dne dch2) (dne D.dh₁₂)
    (fun x rx => have h := D.O_ne_r_w (Gcut.sub x.1 rx).last; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2⟩)
    (fun x mx => have p := hM_P x.1 mx; have h := D.O_ne_r_w p.1.last
      ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, p.2.1, dne p.2.2.1, dne p.2.2.2⟩)
    (.inl (.refl hcPass))
    (have h := D.O_ne_r_w D.O_h₁; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nh1⟩)
    (have h := D.O_ne_r_w D.O_h₂; ⟨dne h.1, dne h.2.1, dne h.2.2.1, dne h.2.2.2.1, dne h.2.2.2.2, Gcut.nh2⟩)
    (fun x y rx xy => by
      rcases GoodCut6A.ex_all D Gcut x.1 y.1 rx xy with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (Subtype.ext h))
      · exact .inr (.inr (.inl (Subtype.ext h)))
      · exact .inr (.inr (.inr (Subtype.ext h))))
    (fun x y mx xy => by
      by_cases oy : D.O y.1
      · have ky : D.K y.1 := (hM_P x.1 mx).1.tail xy oy
        by_cases ry : R y.1; · exact .inr (.inl ry)
        by_cases yh1 : y.1 = D.h₁; · exact .inr (.inr (.inl (Subtype.ext yh1)))
        by_cases yh2 : y.1 = D.h₂; · exact .inr (.inr (.inr (Subtype.ext yh2)))
        exact .inl (mx.elim (fun j => .inl (j.tail xy ⟨ky, ry, yh1, yh2⟩))
          (fun h => h.elim (fun j => .inr (.inl (j.tail xy ⟨ky, ry, yh1, yh2⟩))) (fun j => .inr (.inr (j.tail xy ⟨ky, ry, yh1, yh2⟩)))))
      · have cz : C y.1 = 0 := (D.not_O_iff_zero y.1).1 oy
        have hxy : G.adj x.1 y.1 := xy
        rcases D.only_zero y.1 cz with e | e | e | e | e
        · rw [e] at hxy; exact absurd hxy (hK_nr x.1 (hM_P x.1 mx).1 (hM_P x.1 mx).2.1)
        · rw [e] at hxy; exact absurd hxy (nw1_1 x.1 (hM_U1 x.1 mx))
        · rw [e] at hxy; exact mx.elim (fun j => absurd hxy (nw2_2 x.1 (hCc_U2 x.1 j)))
            (fun h => h.elim (fun j => absurd ⟨x.1, j, hxy⟩ hXa_w2) (fun j => absurd ⟨x.1, j, hxy⟩ hXb_w2))
        · rw [e] at hxy; exact absurd hxy (hK_nw3 x.1 (hM_P x.1 mx).1 (hM_P x.1 mx).2.1)
        · rw [e] at hxy; exact absurd hxy (hK_nw4 x.1 (hM_P x.1 mx).1 (hM_P x.1 mx).2.1))
    (fun x y mx xnc xy ry => xnc (Subtype.ext (Gcut.exitK y.1 x.1 ry (G.symm xy) (hM_P x.1 mx).1 (hM_P x.1 mx).2.1)))
    (fun x y xr xw1 xw2 xw3 xw4 nrx _ xy => by
      have hxK : D.K x.1 := D.sub_eq_K xr xw1 xw2 xw3 xw4
      exact ⟨fun e => hK_nr x.1 hxK nrx (by subst e; exact xy),
        fun e => hK_nw3 x.1 hxK nrx (by subst e; exact xy),
        fun e => hK_nw4 x.1 hxK nrx (by subst e; exact xy)⟩)
    (fun x hx => by
      have hnc : x ≠ cS := fun e => hp12c (.inr (by have hv : x.1 = c := congrArg Subtype.val e; exact hv ▸ hx))
      by_cases e1 : x.1 = a₂; · exact ⟨.inr (.inl (e1.symm ▸ .refl ha2P)), hnc⟩
      by_cases e2 : x.1 = b₂; · exact ⟨.inr (.inr (e2.symm ▸ .refl hb2P)), hnc⟩
      have := hP₂ x.1; simp [P2S, single, e1, e2] at hx this; omega)
    hP2_mass (fun x => D.f₂.even x.1)
    (fun x hx => by
      by_cases e3 : x.1 = D.x₃; · exact e3 ▸ Gcut.x3
      by_cases e4 : x.1 = D.x₄; · exact e4 ▸ Gcut.x4
      simp [P34S, single, e3, e4] at hx)
    hP34_mass (fun x => by dsimp only [P34S, single]; split <;> split <;> omega)
    hno3 hno4

/-! ## Final Assembly: `FFHH.case_c_generic` and `FFHH.delivers_two` (CLOSES 6A!) -/

theorem case_c_generic (j12 : D.K D.h₂) (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄)
    {R : V → Prop} {c : V} (Gcut : D.GoodCut6A R c)
    (hmax : ∀ R' c', D.GoodCut6A R' c' → sites G R' ≤ sites G R)
    (dch1 : c ≠ D.h₁) (dch2 : c ≠ D.h₂) (dch3 : c ≠ D.h₃) (dch4 : c ≠ D.h₄) :
    Delivers G C r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn Gcut.exitK ha.1 ha.2 hb.1 hb.2
  have hcov_KR : ∀ v, onSet R v + onSet K_out v ≤ onSet D.O v := fun v => by
    by_cases rv : R v; · simp [onSet, O, K_out, rv, (Gcut.sub v rv).last]
    by_cases kv : K_out v; · simp [onSet, O, rv, kv, kv.1.last]
    simp [onSet, rv, kv]
  -- Step 1: `R ⊞ P₃₄` delivers `w₃/w₄ (2)` (delivery) OR `c (2)` (`upN_region_two_pairs`)!
  have hR_dich : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single r 1) ∨
      Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single c 2) := by
    let D3 : V → Prop := fun v => v = c ∨ v = D.w₃ ∨ v = D.w₄
    have wr := D.w_ne_r
    have nrR : ¬ R r := fun h => (D.O_ne_r_w (Gcut.sub r h).last).1 rfl
    have dr3 : ¬ D3 r := fun h => h.elim (D.O_ne_r_w Gcut.cK.last).1.symm (fun h => h.elim wr.2.2.1.symm wr.2.2.2.symm)
    have disj3 : ∀ v, R v → ¬ D3 v := fun v rv hd => by
      have ov := (Gcut.sub v rv).last
      rcases hd with rfl | rfl | rfl
      · exact Gcut.nc rv
      · exact (D.O_ne_r_w ov).2.2.2.1 rfl
      · exact (D.O_ne_r_w ov).2.2.2.2 rfl
    have few3 : sites G D3 ≤ 3 := by
      have h1 : sites G D3 ≤ sites G (fun v => v = c) + sites G (fun v => v = D.w₃ ∨ v = D.w₄) :=
        sites_or (G := G) (fun v => v = c) (fun v => v = D.w₃ ∨ v = D.w₄)
      have h2 : sites G (fun v => v = D.w₃ ∨ v = D.w₄) ≤ sites G (fun v => v = D.w₃) + sites G (fun v => v = D.w₄) :=
        sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄)
      have s1 : ∀ a : V, sites G (fun v => v = a) = 1 := fun a => by
        unfold sites; exact (total_congr fun v _ => by by_cases e : v = a <;> simp [e]).trans (total_ite_eq G.nodup (G.complete a) 1)
      have := s1 c; have := s1 D.w₃; have := s1 D.w₄; omega
    let U : Board V := single D.x₃ 1 ⊞ single D.x₄ 1
    have mU : mass G U = 2 := by simp only [U, mass_add, mass_single]
    have suppU : ∀ v, 1 ≤ U v → R v := fun v hv => by
      by_cases e3 : v = D.x₃; · exact e3 ▸ Gcut.x3
      by_cases e4 : v = D.x₄; · exact e4 ▸ Gcut.x4
      simp [U, addBoard, single, e3, e4] at hv
    obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrR dr3 disj3 (fun u v hu uv => by
      rcases GoodCut6A.ex_all D Gcut u v hu uv with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) suppU (by omega) few3
    have hcan : Can G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2) (single d 2) :=
      (Can.deliver.2 hdel).more fun v => by
        dsimp only [U, addBoard, single]; split <;> split <;> omega
    rcases hd with rfl | rfl | rfl
    · exact .inr hcan
    · exact .inl (hcan.trans (Can.move D.door₃.1))
    · exact .inl (hcan.trans (Can.move D.door₄.1))
  rcases hR_dich with hR_win | hR_to_c
  · obtain ⟨a₂, b₂, ha₂, _, hP₂⟩ := D.full_two_pairs D.f₂
    have w2 : Can G (single a₂ 2 ⊞ (onSet K_out ⊞ D.P₁)) (single r 1) :=
      ((Can.move ha₂).left (onSet K_out ⊞ D.P₁)).trans
        ((LeafFiveProof.full_win_with_extra D.f₁ (hKout_conn D.h₂ D.h₁ ⟨j12, Gcut.nh2⟩ ⟨D.K_h₁, Gcut.nh1⟩)).more fun v => by
          simp only [addBoard]; omega)
    exact D.deliver_of_can hR_win w2 fun v => by
      have hc := D.cover v; have hkr := hcov_KR v; have hp2 := hP₂ v
      unfold FFHH.O at hkr; simp only [addBoard]; omega
  -- Step 2: Split on Subcase B (`R ⊞ P₃₄ ⊞ single c 2 → w₃/w₄ (2)`) vs Subcase A!
  by_cases hSubB : Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₃ 2 ∨
      Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₄ 2
  · exact D.case_c_generic_subcaseB j12 jh₃ jh₄ Gcut hmax dch1 dch2 dch3 dch4 hR_to_c hSubB
  have hno_c2_w3 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₃ 2 := fun h => hSubB (.inl h)
  have hno_c2_w4 : ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 2) D.w₄ 2 := fun h => hSubB (.inr h)
  have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
  have Gcut' : D.swap12.GoodCut6A R c :=
    ⟨fun v rv => (hKeq v).2 (Gcut.sub v rv), Gcut.x3, Gcut.x4, (hKeq c).2 Gcut.cK, Gcut.nc,
     fun u v hu uv kv nrv => Gcut.exitK u v hu uv ((hKeq v).1 kv) nrv, Gcut.noR, Gcut.no2, Gcut.no1⟩
  have hmax' : ∀ R' c', D.swap12.GoodCut6A R' c' → sites G R' ≤ sites G R := fun R' c' G' =>
    hmax R' c' ⟨fun v rv => (hKeq v).1 (G'.sub v rv), G'.x3, G'.x4, (hKeq c').1 G'.cK, G'.nc,
      fun u v hu uv kv nrv => G'.exitK u v hu uv ((hKeq v).2 kv) nrv, G'.noR, G'.no2, G'.no1⟩
  -- Clear `K_out ~ r, w₃, w₄`!
  have hclear : Delivers G C r 2 ∨
      ((∀ u, D.K u → ¬ R u → ¬ G.adj u r) ∧ (∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₃) ∧ (∀ u, D.K u → ¬ R u → ¬ G.adj u D.w₄)) := by
    by_cases hp1 : 1 ≤ D.P₁ c
    · exact D.clear_Kout_r_w3_w4_P1c j12 jh₃ jh₄ Gcut dch1 dch2 dch3 dch4 hp1 hR_to_c
    by_cases hp2 : 1 ≤ D.P₂ c
    · rcases D.swap12.clear_Kout_r_w3_w4_P1c ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄) Gcut'
          dch2 dch1 dch3 dch4 hp2 hR_to_c with hwin | ⟨h1, h2, h3⟩
      · exact .inl hwin
      · exact .inr ⟨fun u ku => h1 u ((hKeq u).2 ku), fun u ku => h2 u ((hKeq u).2 ku), fun u ku => h3 u ((hKeq u).2 ku)⟩
    exact D.clear_Kout_r_w3_w4_generic j12 jh₃ jh₄ Gcut hmax dch1 dch2 dch3 dch4 (by omega) (by omega) hR_to_c
  rcases hclear with hwin | ⟨hK_nr, hK_nw3, hK_nw4⟩
  · exact hwin
  -- Step A0: `Join (K_out \ {h₁}) c h₂` and `Join (K_out \ {h₂}) c h₁`!
  rcases D.generic_c_sep_h1_h2 j12 jh₃ jh₄ Gcut hmax dch1 dch2 hR_to_c hno_c2_w3 hno_c2_w4 hK_nr hK_nw3 hK_nw4 with
    hwin | hj_h1
  · exact hwin
  rcases D.swap12.generic_c_sep_h1_h2 ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄) Gcut' hmax'
      dch2 dch1 hR_to_c hno_c2_w3 hno_c2_w4
      (fun u ku => hK_nr u ((hKeq u).1 ku)) (fun u ku => hK_nw3 u ((hKeq u).1 ku)) (fun u ku => hK_nw4 u ((hKeq u).1 ku)) with
    hwin | hj_h2'
  · exact hwin
  have hj_h2 : Join G (fun v => D.K v ∧ ¬ R v ∧ v ≠ D.h₂) c D.h₁ := hj_h2'.mono fun _ h => ⟨(hKeq _).1 h.1, h.2⟩
  -- Step A1: `¬ Delivers (R ⊞ P₃₄ ⊞ single c 3) w₃/w₄ 2` when `1 ≤ P₁ c ∨ 1 ≤ P₂ c`!
  have hno_c3 : Delivers G C r 2 ∨
      ((1 ≤ D.P₁ c ∨ 1 ≤ D.P₂ c) →
        ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₃ 2 ∧
        ¬ Delivers G (onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single c 3) D.w₄ 2) := by
    by_cases hp1 : 1 ≤ D.P₁ c
    · rcases D.generic_no_R3_when_P1c j12 jh₃ jh₄ Gcut dch1 dch2 hp1 hno_c2_w3 hno_c2_w4 hK_nr hK_nw3 hK_nw4 with
        hwin | ⟨n3, n4⟩
      · exact .inl hwin
      · exact .inr fun _ => ⟨n3, n4⟩
    by_cases hp2 : 1 ≤ D.P₂ c
    · rcases D.swap12.generic_no_R3_when_P1c ((hKeq D.h₁).2 D.K_h₁) ((hKeq D.h₃).2 jh₃) ((hKeq D.h₄).2 jh₄) Gcut'
          dch2 dch1 hp2 hno_c2_w3 hno_c2_w4
          (fun u ku => hK_nr u ((hKeq u).1 ku)) (fun u ku => hK_nw3 u ((hKeq u).1 ku)) (fun u ku => hK_nw4 u ((hKeq u).1 ku)) with
        hwin | ⟨n3, n4⟩
      · exact .inl hwin
      · exact .inr fun _ => ⟨n3, n4⟩
    exact .inr fun h => h.elim (fun h1 => absurd h1 hp1) (fun h2 => absurd h2 hp2)
  rcases hno_c3 with hwin | hno34
  · exact hwin
  exact D.case_c_generic_subcaseA j12 jh₃ jh₄ Gcut hmax dch1 dch2 dch3 dch4 hR_to_c
    hno_c2_w3 hno_c2_w4 (fun h => (hno34 h).1) (fun h => (hno34 h).2) hK_nr hK_nw3 hK_nw4 hj_h1 hj_h2

/-- **Universal Closure of Shape `6A` (`FFHH`):**
    Every fill-free 6-pair, 5-even-site board with two full groups and two half groups delivers `2` to `r`. -/
theorem delivers_two (D : FFHH G r C) : Delivers G C r 2 := by
  classical
  by_cases j12 : D.K D.h₂
  · by_cases j34 : D.K D.h₃ ∧ D.K D.h₄
    · rcases D.goodCut6A_or_win j12 j34.1 j34.2 with hwin | ⟨R₀, c₀, G0⟩
      · exact hwin
      · obtain ⟨R, c, Gcut, hmax⟩ := G0.exists_maximal
        by_cases e1 : c = D.h₁
        · subst e1; exact D.case_c_eq_h1 j12 j34.1 j34.2 Gcut hmax
        by_cases e2 : c = D.h₂
        · subst e2; exact D.case_c_eq_h2 j12 j34.1 j34.2 Gcut hmax
        by_cases e3 : c = D.h₃
        · subst e3; exact D.case_c_eq_h3 j12 j34.1 j34.2 Gcut hmax
        by_cases e4 : c = D.h₄
        · subst e4; exact D.case_c_eq_h4 j12 j34.1 j34.2 Gcut hmax
        exact D.case_c_generic j12 j34.1 j34.2 Gcut hmax e1 e2 e3 e4
    · exact D.not_both_34 j12 (by
        by_cases h3 : D.K D.h₃
        · exact .inr fun h4 => j34 ⟨h3, h4⟩
        · exact .inl h3)
  · exact D.not_joined_12 j12

end FFHH
end Seven
#print axioms Seven.FFHH.extract_no_w1_A
#print axioms Seven.FFHH.case_c_generic_subcaseA
#print axioms Seven.FFHH.case_c_generic
#print axioms Seven.FFHH.delivers_two
