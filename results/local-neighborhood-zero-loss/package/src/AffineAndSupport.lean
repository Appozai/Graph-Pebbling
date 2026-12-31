import PebblingDefs

/-!
# Optimal Affine Loss, `2PP ⇒ tPP`, Universal Piece Excess, and All-Odd Extraction

This module formalizes:
1. Optimal affine-loss invariant (`optimal_affine_loss`, `affine_bound_of_cheapFree_bound`).
2. `2PP ⇒ tPP` support-score theorem for all `t ≥ 2` (`twoPP_implies_tPP`).
3. Universal piece-excess bound `|P| - |R_G(P)| ≤ π(G, r) - |V|` (`universal_piece_excess`).
4. Exact all-odd substock extraction IFF (`all_odd_extraction_iff`).
-/

namespace PaperM2

open BigOperators Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Optimal Affine Loss Invariant -/

/-- Every configuration admits a cheap-free subconfiguration achieving at least
as large an affine excess `|C| - 2^ecc(r) * h_r(C)`. -/
lemma exists_cheapFree_ge_affine (G : SimpleGraph V) (r : V) (C : Config V) :
    ∃ C' : Config V, isCheapFree G r C' ∧
      (mass C : ℤ) - (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) ≤
      (mass C' : ℤ) - (2 ^ ecc G r : ℤ) * (harvest G C' r : ℤ) := by
  induction hn : mass C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    subst hn
    by_cases hcf : isCheapFree G r C
    · exact ⟨C, hcf, le_rfl⟩
    · unfold isCheapFree at hcf
      push_neg at hcf
      rcases hcf with ⟨W, hWle, hWmass, hWdel⟩
      have hWpos : 0 < mass W := by
        by_contra h0
        have hz : W = zeroConf := by
          funext v
          have : W v ≤ mass W := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          simp only [zeroConf]; omega
        rw [hz] at hWdel
        exact not_canDeliver_of_mass_lt (by rw [mass_zero]; omega) hWdel
      let C₁ : Config V := C - W
      have hm₁ : mass C₁ + mass W = mass C := mass_sub_of_le hWle
      have hlt : mass C₁ < mass C := by omega
      have hharv_W : 1 ≤ harvest G W r := (canDeliver_iff_le_harvest G W r 1).mp hWdel
      have hharv : 1 + harvest G C₁ r ≤ harvest G C r := by
        have hadd := harvest_superadd G W C₁ r
        rw [add_sub_cancel_of_le hWle] at hadd
        omega
      obtain ⟨C', hC'cf, hC'ineq⟩ := ih (mass C₁) hlt C₁ rfl
      refine ⟨C', hC'cf, ?_⟩
      have hstep : (mass C : ℤ) - (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) ≤
          (mass C₁ : ℤ) - (2 ^ ecc G r : ℤ) * (harvest G C₁ r : ℤ) := by
        have hm' : (mass C : ℤ) = (mass C₁ : ℤ) + (mass W : ℤ) := by exact_mod_cast hm₁.symm
        have hWm : (mass W : ℤ) ≤ (2 ^ ecc G r : ℤ) := by exact_mod_cast hWmass
        have hh' : (1 : ℤ) + (harvest G C₁ r : ℤ) ≤ (harvest G C r : ℤ) := by exact_mod_cast hharv
        have hposD : (0 : ℤ) ≤ (2 ^ ecc G r : ℤ) := by positivity
        nlinarith
      exact le_trans hstep hC'ineq

/-- Optimal affine loss equivalence:
`π_t(G, r) ≤ π(G, r) + 2^ecc(r) * (t - 1)` for all `t ≥ 1`
if and only if every cheap-free stock satisfies
`|C| - 2^ecc(r) * h_r(C) ≤ π(G, r) - 1`. -/
theorem optimal_affine_loss (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    (∀ t : ℕ, 1 ≤ t → pi G hconn r t ≤ pi1 G hconn r + 2 ^ ecc G r * (t - 1)) ↔
    (∀ C : Config V, isCheapFree G r C →
      (mass C : ℤ) ≤ (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) + ((pi1 G hconn r : ℤ) - 1)) := by
  constructor
  · intro hall C _hcf
    let t : ℕ := harvest G C r + 1
    have hfail : ¬ CanDeliver G C r t := by
      intro hd
      have hle : t ≤ harvest G C r := (canDeliver_iff_le_harvest G C r t).mp hd
      omega
    have hpi := hall t (Nat.succ_pos _)
    have hlt : mass C < pi1 G hconn r + 2 ^ ecc G r * (t - 1) := by
      by_contra hge
      push_neg at hge
      exact hfail (canDeliver_of_mass_ge_pi G hconn r t (le_trans hpi hge))
    have ht1 : t - 1 = harvest G C r := Nat.succ_sub_one _
    rw [ht1] at hlt
    have hpos : 0 < pi1 G hconn r := pi1_pos G hconn r
    have hlt' : (mass C : ℤ) < (pi1 G hconn r : ℤ) + (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) := by
      exact_mod_cast hlt
    linarith
  · intro hcf t ht
    rw [pi_le_iff]
    intro C hC
    rw [canDeliver_iff_le_harvest]
    by_contra hlt
    push_neg at hlt
    obtain ⟨C', hC'cf, hineq⟩ := exists_cheapFree_ge_affine G r C
    have hbd := hcf C' hC'cf
    have hh : (harvest G C r : ℤ) ≤ (t : ℤ) - 1 := by omega
    have hposD : (0 : ℤ) ≤ (2 ^ ecc G r : ℤ) := by positivity
    have h1 : (mass C : ℤ) - (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) ≤ (pi1 G hconn r : ℤ) - 1 := by
      linarith
    have h2 : (mass C : ℤ) ≥ (pi1 G hconn r : ℤ) + (2 ^ ecc G r : ℤ) * ((t : ℤ) - 1) := by
      have ht' : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      have hC' : (pi1 G hconn r : ℤ) + (2 ^ ecc G r : ℤ) * ((t - 1 : ℕ) : ℤ) ≤ (mass C : ℤ) := by
        exact_mod_cast hC
      rw [ht'] at hC'
      exact hC'
    nlinarith

/-- Corollary: if every cheap-free stock has mass at most `π(G, r) + 2^ecc(r) - 1`,
then `π_t(G, r) ≤ π(G, r) + 2^ecc(r) * (t - 1)` holds for all `t ≥ 1`. -/
theorem affine_bound_of_cheapFree_mass_le (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (hbd : ∀ C : Config V, isCheapFree G r C → mass C ≤ pi1 G hconn r + 2 ^ ecc G r - 1) :
    ∀ t : ℕ, 1 ≤ t → pi G hconn r t ≤ pi1 G hconn r + 2 ^ ecc G r * (t - 1) := by
  rw [optimal_affine_loss]
  intro C hcf
  by_cases h0 : harvest G C r = 0
  · have hfail : ¬ CanDeliver G C r 1 := by
      intro hd; have := (canDeliver_iff_le_harvest G C r 1).mp hd; omega
    have hlt : mass C < pi1 G hconn r := by
      by_contra hge; push_neg at hge
      exact hfail (canDeliver_of_mass_ge_pi G hconn r 1 hge)
    have hpos : 0 < pi1 G hconn r := pi1_pos G hconn r
    rw [h0]; omega
  · have h1 : 1 ≤ harvest G C r := Nat.pos_of_ne_zero h0
    have hm : (mass C : ℤ) ≤ (pi1 G hconn r : ℤ) + (2 ^ ecc G r : ℤ) - 1 := by
      have hbd' := hbd C hcf
      have hposD : 1 ≤ 2 ^ ecc G r := Nat.one_le_two_pow
      have hadd : mass C + 1 ≤ pi1 G hconn r + 2 ^ ecc G r := by omega
      have hcast : (mass C : ℤ) + 1 ≤ (pi1 G hconn r : ℤ) + ((2 ^ ecc G r : ℕ) : ℤ) := by
        exact_mod_cast hadd
      rw [Nat.cast_pow] at hcast
      linarith
    have hmul : (2 ^ ecc G r : ℤ) ≤ (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) := by
      have hh' : (1 : ℤ) ≤ (harvest G C r : ℤ) := by exact_mod_cast h1
      have hposD : (0 : ℤ) ≤ (2 ^ ecc G r : ℤ) := by positivity
      nlinarith
    linarith

/-! ## 2. Universal `2PP ⇒ tPP` Support-Score Theorem (All `t ≥ 2`) -/

/-- Rooted ordinary two-pebbling implies the support-score `t`-pebbling bound
for every integer `t ≥ 2`:
`h_r(B) ≤ t - 1 ⇒ |B| + s(B) ≤ t * π(G, r)`. -/
theorem twoPP_implies_tPP (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (h2pp : isRooted2PP G hconn r) :
    ∀ t : ℕ, 2 ≤ t → ∀ B : Config V,
      harvest G B r ≤ t - 1 → mass B + suppSize B ≤ t * pi1 G hconn r := by
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
    intro B hharv
    by_cases hm : m = 1
    · subst hm
      exact h2pp B (by omega)
    · have hm2 : 2 ≤ m := by omega
      by_contra hgt
      push_neg at hgt
      have hsm : (m + 1) * pi1 G hconn r + 1 ≤ mass B + suppSize B := hgt
      -- Split on whether `B r ≥ 1` or `B r = 0`.
      by_cases hr : 0 < B r
      · -- Remove one pebble at `r`: handles `G = K_1` (`p = 1`) and `p ≥ 2` uniformly.
        let B' : Config V := B - delta r 1
        have hle : delta r 1 ≤ B := by
          intro v; by_cases hv : v = r
          · subst hv; simp [delta]; omega
          · simp [delta, hv]
        have hmB' : mass B' + 1 = mass B := by
          have := mass_sub_of_le hle; rwa [mass_delta] at this
        have hsB' : suppSize B ≤ suppSize B' + 1 := by
          have hsub : supp B ⊆ insert r (supp B') := by
            intro v hv
            by_cases hvr : v = r
            · subst hvr; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              simp only [mem_supp] at hv ⊢
              simp [B', delta, hvr, hv]
          calc suppSize B ≤ (insert r (supp B')).card := Finset.card_le_card hsub
            _ ≤ suppSize B' + 1 := Finset.card_insert_le _ _
        have hharv' : harvest G B' r ≤ m - 1 := by
          have hadd := harvest_superadd G (delta r 1) B' r
          rw [add_sub_cancel_of_le hle] at hadd
          have h1 : 1 ≤ harvest G (delta r 1) r := by
            have := self_le_harvest G (delta r 1) r; simpa using this
          omega
        have hbd' := ih hm2 B' hharv'
        have hp1 : 1 ≤ pi1 G hconn r := pi1_pos G hconn r
        by_cases hpeq1 : pi1 G hconn r = 1
        · -- If `π(G, r) = 1`, then `|V| = 1`, so `B = B r • e_r` and `h_r(B) = B r`.
          have hcard1 : Fintype.card V ≤ 1 := le_trans (pi_ge_card G hconn r) hpeq1.le
          have huniq : ∀ v : V, v = r := fun v =>
            Fintype.card_le_one_iff.mp hcard1 v r
          have hm_eq : mass B = B r := by
            unfold mass
            exact Finset.sum_eq_single r (fun v _ hv => (hv (huniq v)).elim) (by simp)
          have hsr : suppSize B ≤ 1 := le_trans (Finset.card_le_univ _) hcard1
          have hB_le : B r ≤ harvest G B r := self_le_harvest G B r
          rw [hpeq1] at hsm
          omega
        · have hp2 : 2 ≤ pi1 G hconn r := by omega
          nlinarith
      · -- `B r = 0`: peel a winning piece `P ≤ B - 1_S` of mass at most `p`, keeping support `S` intact!
        have hBr0 : B r = 0 := by omega
        let S : Finset V := supp B
        have hs_le : suppSize B ≤ pi1 G hconn r - 1 := by
          have hr_not : r ∉ S := by simp [S, hBr0]
          have hsub : S ⊆ Finset.univ.erase r := fun v hv =>
            Finset.mem_erase.mpr ⟨fun h => hr_not (h ▸ hv), Finset.mem_univ v⟩
          have hc : S.card ≤ Fintype.card V - 1 := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at this
          have hcp : Fintype.card V ≤ pi1 G hconn r := pi_ge_card G hconn r
          exact le_trans hc (by omega)
        have h1S_le : ind S ≤ B := by
          intro v; by_cases hv : v ∈ S
          · simp only [ind_mem hv]; exact (mem_supp B v).mp hv
          · simp [ind_not_mem hv]
        let B' : Config V := B - ind S
        have hmB' : mass B' + S.card = mass B := by
          have := mass_sub_of_le h1S_le; rwa [mass_ind] at this
        have hp_le_B' : pi1 G hconn r ≤ mass B' := by
          have hp1 : 1 ≤ pi1 G hconn r := pi1_pos G hconn r
          unfold suppSize at hsm
          change mass B' + (supp B).card = mass B at hmB'
          change (supp B).card ≤ pi1 G hconn r - 1 at hs_le
          have h2s : 2 * (supp B).card ≤ 2 * pi1 G hconn r - 2 := by omega
          have h3p : 3 * pi1 G hconn r ≤ (m + 1) * pi1 G hconn r :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hwin : CanDeliver G B' r 1 := canDeliver_of_mass_ge_pi G hconn r 1 hp_le_B'
        -- Find a winning substock `P ≤ B'` of mass at most `π(G, r)`.
        have hexP : ∃ P : Config V, P ≤ B' ∧ mass P ≤ pi1 G hconn r ∧ CanDeliver G P r 1 := by
          by_cases hm_le : mass B' ≤ pi1 G hconn r
          · exact ⟨B', leConf_refl _, hm_le, hwin⟩
          · -- Take an arbitrary subconfiguration of `B'` of exact mass `π(G, r)`.
            have hpick : ∀ (X : Config V) (k : ℕ), k ≤ mass X →
                ∃ P : Config V, P ≤ X ∧ mass P = k := by
              intro X k
              induction k generalizing X with
              | zero =>
                intro _; exact ⟨zeroConf, fun _ => Nat.zero_le _, mass_zero⟩
              | succ k ihk =>
                intro hk
                have hne : ∃ v : V, 0 < X v := by
                  by_contra hall
                  push_neg at hall
                  have hz : mass X = 0 := Finset.sum_eq_zero fun v _ => by
                    have := hall v; omega
                  omega
                rcases hne with ⟨v, hv⟩
                have hdle : delta v 1 ≤ X := by
                  intro x; by_cases hx : x = v
                  · subst hx; simp [delta]; omega
                  · simp [delta, hx]
                let X' := X - delta v 1
                have hmX' : mass X' + 1 = mass X := by
                  have := mass_sub_of_le hdle; rwa [mass_delta] at this
                obtain ⟨P', hP'le, hP'm⟩ := ihk X' (by omega)
                refine ⟨P' + delta v 1, ?_, ?_⟩
                · intro x
                  have := hP'le x
                  by_cases hx : x = v
                  · subst hx; simp only [addConf_apply, delta_self]; simp only [X', subConf_apply, delta_self] at this; omega
                  · simp only [addConf_apply, delta_ne hx, Nat.add_zero]
                    simp only [X', subConf_apply, delta_ne hx, Nat.sub_zero] at this; exact this
                · rw [mass_add, hP'm, mass_delta]
            obtain ⟨P, hPle, hPm⟩ := hpick B' (pi1 G hconn r) (by omega)
            exact ⟨P, hPle, hPm.le, canDeliver_of_mass_ge_pi G hconn r 1 hPm.ge⟩
        rcases hexP with ⟨P, hPle, hPm, hPdel⟩
        have hP_le_B : P ≤ B := fun v => le_trans (hPle v) (by simp [B'])
        let Brem : Config V := B - P
        have h1S_le_Brem : ind S ≤ Brem := by
          intro v
          have h1 := hPle v
          have h2 := h1S_le v
          simp only [Brem, B', subConf_apply] at h1 ⊢
          omega
        have hsupp_eq : suppSize Brem = suppSize B := by
          apply le_antisymm
          · apply Finset.card_le_card
            intro v hv; simp only [mem_supp, Brem, subConf_apply] at hv ⊢; omega
          · apply Finset.card_le_card
            intro v hv
            have h1 := h1S_le_Brem v
            rw [ind_mem hv] at h1
            exact (mem_supp Brem v).mpr h1
        have hmrem : mass Brem + mass P = mass B := mass_sub_of_le hP_le_B
        have hharv_rem : harvest G Brem r ≤ m - 1 := by
          have hadd := harvest_superadd G P Brem r
          rw [add_sub_cancel_of_le hP_le_B] at hadd
          have hP1 : 1 ≤ harvest G P r := (canDeliver_iff_le_harvest G P r 1).mp hPdel
          omega
        have hbd_rem := ih hm2 Brem hharv_rem
        rw [hsupp_eq] at hbd_rem
        nlinarith

/-- Immediate corollary of `twoPP_implies_tPP`: `2 * ⌈B⌉ ≤ t * π(G, r)` whenever `h_r(B) ≤ t - 1`. -/
theorem twoPP_implies_tPP_ceilMass (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (h2pp : isRooted2PP G hconn r) :
    ∀ t : ℕ, 2 ≤ t → ∀ B : Config V,
      harvest G B r ≤ t - 1 → 2 * ceilMass B ≤ t * pi1 G hconn r := by
  intro t ht B hharv
  have h1 := twoPP_implies_tPP G hconn r h2pp t ht B hharv
  have h2 := mass_add_oddCount B
  have h3 := oddCount_le_suppSize B
  omega

/-! ## 3. Universal Piece-Excess Bound (`|P| - |R_G(P)| ≤ π(G, r) - |V|`) -/

/-- Reachable vertex set `R_G(P) = {v | h_v(P) ≥ 1}`. -/
noncomputable def reachSet (G : SimpleGraph V) (P : Config V) : Finset V :=
  letI := Classical.decPred (fun v => CanDeliver G P v 1)
  Finset.univ.filter (fun v => CanDeliver G P v 1)

lemma mem_reachSet (G : SimpleGraph V) (P : Config V) (v : V) :
    v ∈ reachSet G P ↔ CanDeliver G P v 1 := by
  classical
  simp [reachSet]

/-- Adding singletons strictly outside `R_G(P')` cannot enable delivery to any
vertex outside `R_G(P')`, because no vertex outside `R_G(P')` can ever fire! -/
lemma reach_singleton_outside_invariance (G : SimpleGraph V) (P' : Config V)
    {S : Finset V} (hdisj : ∀ v ∈ S, ¬ CanDeliver G P' v 1) :
    ∀ D : Config V, Reach G (P' + ind S) D →
      (∀ v ∈ S, D v = 1) ∧ ∃ D₀ : Config V, Reach G P' D₀ ∧ D = D₀ + ind S := by
  intro D hr
  induction hr with
  | refl =>
    refine ⟨fun v hv => ?_, P', Reach.refl P', rfl⟩
    have hP0 : P' v = 0 := by
      by_contra hpos
      exact hdisj v hv ⟨P', Reach.refl P', by omega⟩
    simp [hP0, ind_mem hv]
  | @tail C₁ C₂ _ hs ih =>
    rcases ih with ⟨hS1, D₀, hr₀, hC₁eq⟩
    rcases hs with ⟨u, v, hadj, hu, rfl⟩
    have hu_not_S : u ∉ S := by
      intro huS
      have := hS1 u huS; omega
    have hD₀u : 2 ≤ D₀ u := by
      rw [hC₁eq] at hu
      simpa [ind_not_mem hu_not_S] using hu
    have hv_not_S : v ∉ S := by
      intro hvS
      have hdel : CanDeliver G P' v 1 := by
        refine ⟨fire D₀ u v, Reach.tail hr₀ ⟨u, v, hadj, hD₀u, rfl⟩, ?_⟩
        simp [fire, hadj.ne.symm]
      exact hdisj v hvS hdel
    have hstep₀ : Step G D₀ (fire D₀ u v) := ⟨u, v, hadj, hD₀u, rfl⟩
    have hfire_eq : fire C₁ u v = fire D₀ u v + ind S := by
      rw [hC₁eq]
      funext x
      by_cases hxu : x = u
      · subst hxu; simp [fire, ind_not_mem hu_not_S]
      · by_cases hxv : x = v
        · subst hxv; simp [fire, hxu, ind_not_mem hv_not_S]
        · simp [fire, hxu, hxv]
    refine ⟨fun w hw => ?_, fire D₀ u v, Reach.tail hr₀ hstep₀, hfire_eq⟩
    rw [hfire_eq]
    have hwnu : w ≠ u := fun h => hu_not_S (h ▸ hw)
    have hwnv : w ≠ v := fun h => hv_not_S (h ▸ hw)
    have hC₁w : C₁ w = 1 := hS1 w hw
    rw [hC₁eq, addConf_apply, ind_mem hw] at hC₁w
    simp [fire, hwnu, hwnv, ind_mem hw]
    omega

/-- Universal piece-excess bound (zero hypotheses beyond connectedness!):
for every minimal winning stock `P` with `P r = 0`,
`|P| + |V| ≤ π(G, r) + |R_G(P)|`, i.e., `|P| - |R_G(P)| ≤ π(G, r) - |V|`. -/
theorem universal_piece_excess (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (P : Config V) (hPr : P r = 0) (hwin : CanDeliver G P r 1)
    (hmin : ∀ P' : Config V, P' ≤ P → mass P' < mass P → ¬ CanDeliver G P' r 1) :
    mass P + Fintype.card V ≤ pi1 G hconn r + (reachSet G P).card := by
  have hpos : 0 < mass P := by
    by_contra h0
    have hz : P = zeroConf := by
      funext v
      have : P v ≤ mass P := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      simp only [zeroConf]; omega
    rw [hz] at hwin
    exact not_canDeliver_of_mass_lt (by rw [mass_zero]; omega) hwin
  have hex_x : ∃ x : V, 0 < P x := by
    by_contra hall; push_neg at hall
    have : mass P = 0 := Finset.sum_eq_zero fun v _ => by have := hall v; omega
    omega
  rcases hex_x with ⟨x, hx⟩
  have hdx : delta x 1 ≤ P := by
    intro v; by_cases hv : v = x
    · subst hv; simp [delta]; omega
    · simp [delta, hv]
  let P' : Config V := P - delta x 1
  have hmP' : mass P' + 1 = mass P := by
    have := mass_sub_of_le hdx; rwa [mass_delta] at this
  have hP'le : P' ≤ P := fun v => Nat.sub_le _ _
  have hP'fail : ¬ CanDeliver G P' r 1 := hmin P' hP'le (by omega)
  let R' : Finset V := reachSet G P'
  have hr_not_R' : r ∉ R' := by rwa [mem_reachSet]
  let S : Finset V := (Finset.univ.erase r) \ R'
  have hdisj : ∀ v ∈ S, ¬ CanDeliver G P' v 1 := by
    intro v hv
    have hnotR' : v ∉ R' := (Finset.mem_sdiff.mp hv).2
    rwa [mem_reachSet] at hnotR'
  have hpad_fail : ¬ CanDeliver G (P' + ind S) r 1 := by
    rintro ⟨D, hr, hD⟩
    obtain ⟨_, D₀, hr₀, hDeq⟩ := reach_singleton_outside_invariance G P' hdisj D hr
    have hr_not_S : r ∉ S := by
      simp [S]
    rw [hDeq, addConf_apply, ind_not_mem hr_not_S, Nat.add_zero] at hD
    exact hP'fail ⟨D₀, hr₀, hD⟩
  have hpad_lt : mass (P' + ind S) < pi1 G hconn r := by
    by_contra hge; push_neg at hge
    exact hpad_fail (canDeliver_of_mass_ge_pi G hconn r 1 hge)
  have hR'_sub_erase : R' ⊆ Finset.univ.erase r := fun v hv =>
    Finset.mem_erase.mpr ⟨fun h => hr_not_R' (h ▸ hv), Finset.mem_univ v⟩
  have hScard : S.card = Fintype.card V - 1 - R'.card := by
    rw [Finset.card_sdiff_of_subset hR'_sub_erase, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ]
  have hR'_sub_R : insert r R' ⊆ reachSet G P := by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv_eq | hvR'
    · subst hv_eq; exact (mem_reachSet G P v).mpr hwin
    · exact (mem_reachSet G P v).mpr (((mem_reachSet G P' v).mp hvR').mono_conf hP'le)
  have hRcard : R'.card + 1 ≤ (reachSet G P).card := by
    have := Finset.card_le_card hR'_sub_R
    rwa [Finset.card_insert_of_notMem hr_not_R'] at this
  have hR'_lt : R'.card < Fintype.card V := by
    have := Finset.card_le_card hR'_sub_erase
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at this
    have := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  rw [mass_add, mass_ind, hScard] at hpad_lt
  omega

/-! ## 4. Exact All-Odd Substock Extraction IFF -/

/-- Maximal all-odd substock of `B`: subtracts `1` from every positive even pile. -/
def maxOddSub (B : Config V) : Config V :=
  fun v => if B v = 0 then 0 else if B v % 2 = 0 then B v - 1 else B v

/-- Number of positive even piles `e(B)`. -/
def posEvenCount (B : Config V) : ℕ :=
  (Finset.univ.filter (fun v => 0 < B v ∧ B v % 2 = 0)).card

lemma maxOddSub_le (B : Config V) : maxOddSub B ≤ B := by
  intro v; unfold maxOddSub; split_ifs <;> omega

lemma maxOddSub_allOdd (B : Config V) (v : V) :
    maxOddSub B v = 0 ∨ maxOddSub B v % 2 = 1 := by
  unfold maxOddSub; split_ifs <;> omega

lemma maxOddSub_supp (B : Config V) : supp (maxOddSub B) = supp B := by
  ext v; simp only [mem_supp, maxOddSub]; split_ifs <;> omega

lemma mass_maxOddSub (B : Config V) : mass (maxOddSub B) + posEvenCount B = mass B := by
  unfold mass maxOddSub posEvenCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> omega

/-- Reduce an all-odd configuration by an even amount `2 * k ≤ mass C`. -/
lemma exists_allOdd_sub_even (C : Config V)
    (hodd : ∀ v, C v = 0 ∨ C v % 2 = 1) (k : ℕ) (hk : 2 * k ≤ mass C) :
    ∃ D : Config V, D ≤ C ∧ (∀ v, D v = 0 ∨ D v % 2 = 1) ∧ mass D + 2 * k = mass C := by
  induction k generalizing C with
  | zero => exact ⟨C, leConf_refl _, hodd, by omega⟩
  | succ k ih =>
    by_cases hge3 : ∃ v : V, 3 ≤ C v
    · rcases hge3 with ⟨v, hv⟩
      have hdle : delta v 2 ≤ C := by
        intro x; by_cases hx : x = v
        · subst hx; simp [delta]; omega
        · simp [delta, hx]
      let C' : Config V := C - delta v 2
      have hodd' : ∀ x, C' x = 0 ∨ C' x % 2 = 1 := by
        intro x; by_cases hx : x = v
        · subst hx; simp only [C', subConf_apply, delta_self]; rcases hodd x with h | h <;> omega
        · simp only [C', subConf_apply, delta_ne hx, Nat.sub_zero]; exact hodd x
      have hmC' : mass C' + 2 = mass C := by
        have := mass_sub_of_le hdle; rwa [mass_delta] at this
      obtain ⟨D, hDle, hDodd, hDm⟩ := ih C' hodd' (by omega)
      exact ⟨D, leConf_trans hDle (fun x => Nat.sub_le _ _), hDodd, by omega⟩
    · push_neg at hge3
      -- Every entry of `C` is `0` or `1`, so `mass C = (supp C).card ≥ 2`.
      have h01 : ∀ v, C v ≤ 1 := by
        intro v; have := hge3 v; rcases hodd v with h | h <;> omega
      have hm_card : mass C = (supp C).card := by
        unfold mass
        rw [Finset.card_eq_sum_ones, supp, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        have := h01 v; split_ifs <;> omega
      have h2le : 2 ≤ (supp C).card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < (supp C).card by omega)
      have hCu : C u = 1 := by have := (mem_supp C u).mp hu; have := h01 u; omega
      have hCv : C v = 1 := by have := (mem_supp C v).mp hv; have := h01 v; omega
      have hsub_le : delta u 1 + delta v 1 ≤ C := by
        intro x
        by_cases hxu : x = u
        · subst hxu; simp [delta, huv, hCu]
        · by_cases hxv : x = v
          · subst hxv; simp [delta, huv.symm, hCv]
          · simp [delta, hxu, hxv]
      let C' : Config V := C - (delta u 1 + delta v 1)
      have hodd' : ∀ x, C' x = 0 ∨ C' x % 2 = 1 := by
        intro x
        by_cases hxu : x = u
        · subst hxu; left; simp [C', delta, huv, hCu]
        · by_cases hxv : x = v
          · subst hxv; left; simp [C', delta, huv.symm, hCv]
          · simp only [C', subConf_apply, addConf_apply, delta_ne hxu, delta_ne hxv, Nat.add_zero, Nat.sub_zero]
            exact hodd x
      have hmC' : mass C' + 2 = mass C := by
        have := mass_sub_of_le hsub_le
        rw [mass_add, mass_delta, mass_delta] at this; omega
      obtain ⟨D, hDle, hDodd, hDm⟩ := ih C' hodd' (by omega)
      exact ⟨D, leConf_trans hDle (fun x => Nat.sub_le _ _), hDodd, by omega⟩

/-- Exact all-odd substock extraction IFF:
`B` contains an all-odd substock `C ≤ B` of exact mass `M` if and only if
`M ≤ mass (maxOddSub B)` and either `mass (maxOddSub B) - M` is even or some
vertex in `supp B` has `maxOddSub B v ≤ mass (maxOddSub B) - M`. -/
theorem all_odd_extraction_iff (B : Config V) (M : ℕ) :
    (∃ C : Config V, C ≤ B ∧ (∀ v, C v = 0 ∨ C v % 2 = 1) ∧ mass C = M) ↔
    (M ≤ mass (maxOddSub B) ∧
      ((mass (maxOddSub B) - M) % 2 = 0 ∨
        ∃ v ∈ supp B, maxOddSub B v ≤ mass (maxOddSub B) - M)) := by
  constructor
  · rintro ⟨C, hCle, hCodd, hCm⟩
    have hCleM : C ≤ maxOddSub B := by
      intro v; unfold maxOddSub; have := hCle v; rcases hCodd v with h | h <;> split_ifs <;> omega
    have hm_le : M ≤ mass (maxOddSub B) := by rw [← hCm]; exact mass_mono hCleM
    refine ⟨hm_le, ?_⟩
    by_cases heven : (mass (maxOddSub B) - M) % 2 = 0
    · exact Or.inl heven
    · right
      -- If every `v ∈ supp B` stayed positive in `C`, then `mass (maxOddSub B) - mass C` would be even!
      by_contra hnone
      push_neg at hnone
      have hsame_pos : ∀ v ∈ supp B, 0 < C v := by
        intro v hv
        by_contra h0
        have hCv0 : C v = 0 := by omega
        have hdiff : maxOddSub B v ≤ mass (maxOddSub B) - mass C := by
          have hsub_le := mass_sub_of_le hCleM
          have hterm : (maxOddSub B - C) v ≤ mass (maxOddSub B - C) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          simp only [subConf_apply, hCv0, Nat.sub_zero] at hterm
          omega
        rw [hCm] at hdiff
        have := hnone v hv
        omega
      have hev_diff : (mass (maxOddSub B) - mass C) % 2 = 0 := by
        have hsub_le := mass_sub_of_le hCleM
        have hd_eq : mass (maxOddSub B - C) = ∑ v : V, (maxOddSub B v - C v) := rfl
        have hterm_ev : ∀ v : V, (maxOddSub B v - C v) % 2 = 0 := by
          intro v
          by_cases hv : v ∈ supp B
          · have hCpos : 0 < C v := hsame_pos v hv
            have hCmod : C v % 2 = 1 := (hCodd v).resolve_left (by omega)
            have hMpos : 0 < maxOddSub B v := by
              rw [← maxOddSub_supp] at hv; exact (mem_supp _ _).mp hv
            have hMmod : maxOddSub B v % 2 = 1 := (maxOddSub_allOdd B v).resolve_left (by omega)
            have hle := hCleM v
            omega
          · have hB0 : B v = 0 := by simp only [mem_supp] at hv; omega
            have hM0 : maxOddSub B v = 0 := by simp [maxOddSub, hB0]
            simp [hM0]
        have hsum_ev : ∀ s : Finset V, (∑ v ∈ s, (maxOddSub B v - C v)) % 2 = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have := hterm_ev a; omega
        have := hsum_ev Finset.univ
        omega
      rw [hCm] at hev_diff
      exact heven hev_diff
  · rintro ⟨hm_le, hpar⟩
    rcases hpar with heven | ⟨v, hv, hdv⟩
    · obtain ⟨D, hDle, hDodd, hDm⟩ :=
        exists_allOdd_sub_even (maxOddSub B) (maxOddSub_allOdd B)
          ((mass (maxOddSub B) - M) / 2) (by omega)
      exact ⟨D, leConf_trans hDle (maxOddSub_le B), hDodd, by omega⟩
    · let C' : Config V := maxOddSub B - delta v (maxOddSub B v)
      have hdle : delta v (maxOddSub B v) ≤ maxOddSub B := by
        intro x; by_cases hx : x = v
        · subst hx; simp [delta]
        · simp [delta, hx]
      have hmC' : mass C' + maxOddSub B v = mass (maxOddSub B) := by
        have := mass_sub_of_le hdle; rwa [mass_delta] at this
      have hodd' : ∀ x, C' x = 0 ∨ C' x % 2 = 1 := by
        intro x; by_cases hx : x = v
        · subst hx; left; simp [C', delta]
        · simp only [C', subConf_apply, delta_ne hx, Nat.sub_zero]; exact maxOddSub_allOdd B x
      by_cases heven : (mass (maxOddSub B) - M) % 2 = 0
      · obtain ⟨D, hDle, hDodd, hDm⟩ :=
          exists_allOdd_sub_even (maxOddSub B) (maxOddSub_allOdd B)
            ((mass (maxOddSub B) - M) / 2) (by omega)
        exact ⟨D, leConf_trans hDle (maxOddSub_le B), hDodd, by omega⟩
      · have hv_pos : 0 < maxOddSub B v := by
          rw [← maxOddSub_supp] at hv; exact (mem_supp _ _).mp hv
        have hv_odd : maxOddSub B v % 2 = 1 := (maxOddSub_allOdd B v).resolve_left (by omega)
        obtain ⟨D, hDle, hDodd, hDm⟩ :=
          exists_allOdd_sub_even C' hodd' ((mass C' - M) / 2) (by omega)
        exact ⟨D, leConf_trans hDle (leConf_trans (fun x => Nat.sub_le _ _) (maxOddSub_le B)),
          hDodd, by omega⟩

end PaperM2
