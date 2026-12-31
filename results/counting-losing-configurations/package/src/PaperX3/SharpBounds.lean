import PaperX3.EventualPoly
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin

/-! Sharp bounds `1 ≤ c ≤ Q / max_i q_i` on the leading coefficient count of
componentwise maximal losing configurations, together with exact sharpness
families: rooted stars `K_{1,m}` (`c = 1`), `K_{2,m}` rooted in the 2-vertex
part (`c = 2^m = Q / 4`), and all finite rooted trees in ordinary pebbling
(`c = Q / 2^{n-1}`). -/

namespace PaperX3

open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### General sharp bounds: `1 ≤ c ≤ Q / max_i q_i` -/

/-- Lower bound `1 ≤ c`: maximizing the cleared potential gap
`Φ(b) - Q · h(b)` over the finite nonempty set of fully active bases always
produces a critical base. Covers the 1-vertex graph `n = 1` automatically. -/
theorem critActiveCount_pos {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) : 0 < critActiveCount W t T := by
  let S : Finset (Box W t T) := Finset.univ.filter IsFullyActive
  have hS_ne : S.Nonempty := by
    refine ⟨fun v => ⟨T v, Nat.lt_add_of_pos_right (purePrice_pos W t v)⟩, ?_⟩
    simp [S, IsFullyActive]
  let gap : Box W t T → ℤ := fun b =>
    (potential W t b.toConfig : ℤ) - (priceProd W t : ℤ) * (harvest W t b.toConfig : ℤ)
  obtain ⟨bstar, hbstar_mem, hbstar_max⟩ := Finset.exists_max_image S gap hS_ne
  have hbstar_fa : IsFullyActive bstar := (Finset.mem_filter.mp hbstar_mem).2
  have hbstar_crit : IsCritical W t bstar.toConfig := by
    intro j
    have hle := harvest_add_unit_le W t bstar.toConfig j
    have hge : harvest W t bstar.toConfig ≤ harvest W t (configAdd bstar.toConfig (unitConfig j)) :=
      harvest_monotone W t (fun v => Nat.le_add_right _ _)
    by_contra hne
    have heq : harvest W t (configAdd bstar.toConfig (unitConfig j)) = harvest W t bstar.toConfig := by
      omega
    -- Construct the wrapped fully active base `b' ∈ S`.
    have hlt_wrap : (bstar j).val + 1 < T j + purePrice W t j ∨
        (bstar j).val + 1 = T j + purePrice W t j := by
      have := (bstar j).isLt; omega
    let b' : Box W t T := fun v =>
      if hv : v = j then
        if h : (bstar v).val + 1 < T v + purePrice W t v then
          ⟨(bstar v).val + 1, h⟩
        else
          ⟨T v, Nat.lt_add_of_pos_right (purePrice_pos W t v)⟩
      else bstar v
    have hb'_fa : IsFullyActive b' := by
      intro v
      dsimp only [b']
      by_cases hv : v = j
      · subst hv
        simp only [dite_true]
        split_ifs with h
        · exact Nat.le_trans (hbstar_fa v) (Nat.le_succ _)
        · exact Nat.le_refl _
      · simp only [hv, dite_false]
        exact hbstar_fa v
    have hb'_mem : b' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'_fa⟩
    have hgap_gt : gap bstar < gap b' := by
      rcases hlt_wrap with hnowrap | hwrap
      · have hb'_cfg : b'.toConfig = configAdd bstar.toConfig (unitConfig j) := by
          funext v
          dsimp only [Box.toConfig, b', configAdd]
          by_cases hv : v = j
          · subst hv; simp [hnowrap]
          · simp [hv, unitConfig_ne hv]
        dsimp only [gap]
        rw [hb'_cfg, heq, potential_add, potential_unit]
        have hpos : (0 : ℤ) < (potWeight W t j : ℤ) := by exact_mod_cast potWeight_pos W t j
        push_cast; linarith
      · have hadd_eq : configAdd b'.toConfig (pureConfig j (purePrice W t j)) =
            configAdd bstar.toConfig (unitConfig j) := by
          funext v
          dsimp only [Box.toConfig, b', configAdd]
          by_cases hv : v = j
          · subst hv
            simp only [dite_true, show ¬ ((bstar v).val + 1 < T v + purePrice W t v) by omega,
              dite_false, pureConfig_self, unitConfig_self]
            omega
          · simp [hv, pureConfig_ne _ hv, unitConfig_ne hv]
        have hharv_b' : harvest W t b'.toConfig + 1 = harvest W t bstar.toConfig := by
          have := hT.2 b'.toConfig j (hb'_fa j)
          rw [hadd_eq, heq] at this
          exact this.symm
        have hpot_b' : potential W t b'.toConfig + priceProd W t =
            potential W t bstar.toConfig + potWeight W t j := by
          have h1 : potential W t (configAdd b'.toConfig (pureConfig j (purePrice W t j))) =
              potential W t b'.toConfig + priceProd W t := by
            rw [potential_add, potential_pure, purePrice_mul_potWeight]
          have h2 : potential W t (configAdd bstar.toConfig (unitConfig j)) =
              potential W t bstar.toConfig + potWeight W t j := by
            rw [potential_add, potential_unit]
          rw [← h1, hadd_eq, h2]
        dsimp only [gap]
        have hpos : (0 : ℤ) < (potWeight W t j : ℤ) := by exact_mod_cast potWeight_pos W t j
        have hpot_z : (potential W t b'.toConfig : ℤ) + (priceProd W t : ℤ) =
            (potential W t bstar.toConfig : ℤ) + (potWeight W t j : ℤ) := by
          exact_mod_cast hpot_b'
        have hharv_z : (harvest W t b'.toConfig : ℤ) + 1 = (harvest W t bstar.toConfig : ℤ) := by
          exact_mod_cast hharv_b'
        have heq_gap : (potential W t b'.toConfig : ℤ) - (priceProd W t : ℤ) * (harvest W t b'.toConfig : ℤ) =
            (potential W t bstar.toConfig : ℤ) - (priceProd W t : ℤ) * (harvest W t bstar.toConfig : ℤ) +
            (potWeight W t j : ℤ) := by
          rw [← hharv_z]; linarith
        linarith
    have hmax := hbstar_max b' hb'_mem
    omega
  exact Fintype.card_pos_iff.mpr ⟨⟨bstar, hbstar_fa, hbstar_crit⟩⟩

/-- Upper bound `c ≤ Q / q_m` for every vertex `m : V`: along each active
residue fiber in coordinate `m`, the `q_m` unit increments increase harvest
by exactly `1` in total, so at most one residue can be critical. -/
theorem critActiveCount_le_div {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (m : V) :
    critActiveCount W t T ≤ priceProd W t / purePrice W t m := by
  let Fiber := {b : Box W t T // IsFullyActive b ∧ (b m).val = T m}
  have hcard_fiber : Fintype.card Fiber = priceProd W t / purePrice W t m := by
    let e : Fiber ≃ ∀ v : ↥(Finset.univ.erase m), Fin (purePrice W t v.1) :=
      { toFun := fun ⟨b, hfa, _⟩ v =>
          ⟨(b v.1).val - T v.1, by have := (b v.1).isLt; have := hfa v.1; omega⟩
        invFun := fun r =>
          ⟨fun v => if hv : v = m then
              ⟨T v, Nat.lt_add_of_pos_right (purePrice_pos W t v)⟩
            else
              let r' := r ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
              ⟨T v + r'.val, Nat.add_lt_add_left r'.isLt (T v)⟩,
           by
             intro v
             by_cases hv : v = m
             · subst hv; simp
             · simp [hv],
           by simp⟩
        left_inv := fun ⟨b, hfa, hm⟩ => by
          apply Subtype.ext; funext v; apply Fin.ext
          by_cases hv : v = m
          · subst hv; simp [hm]
          · have := hfa v; simp [hv]; omega
        right_inv := fun r => by
          funext v; apply Fin.ext
          have hv : v.1 ≠ m := (Finset.mem_erase.mp v.2).1
          simp [hv] }
    rw [Fintype.card_congr e, Fintype.card_pi]
    simp only [Fintype.card_fin]
    have hmul : (∏ v : ↥(Finset.univ.erase m), purePrice W t v.1) * purePrice W t m =
        priceProd W t := by
      unfold priceProd
      rw [← Finset.prod_erase_mul Finset.univ (fun v => purePrice W t v) (Finset.mem_univ m)]
      congr 1
      exact Finset.prod_bij (fun i _ => i.1) (fun i _ => i.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [← hmul, Nat.mul_div_cancel _ (purePrice_pos W t m)]
  -- Map each fully active critical base to its fiber representative `b₀` (with `b₀ m = T m`).
  let proj : {b : Box W t T // IsFullyActive b ∧ IsCritical W t b.toConfig} → Fiber :=
    fun ⟨b, hfa, _⟩ =>
      ⟨fun v => if hv : v = m then ⟨T v, Nat.lt_add_of_pos_right (purePrice_pos W t v)⟩ else b v,
       fun v => by
         by_cases hv : v = m
         · subst hv; simp
         · simp [hv, hfa v],
       by simp⟩
  have hproj_inj : Function.Injective proj := by
    rintro ⟨b₁, hfa₁, hcrit₁⟩ ⟨b₂, hfa₂, hcrit₂⟩ heq
    have hsame_other : ∀ v : V, v ≠ m → (b₁ v).val = (b₂ v).val := by
      intro v hv
      have := congrArg (fun f : Fiber => (f.1 v).val) heq
      simpa [proj, hv] using this
    have hb_eq_m : (b₁ m).val = (b₂ m).val := by
      by_contra hne
      have hord : ∀ (x y : Box W t T),
          IsFullyActive x → IsFullyActive y →
          IsCritical W t x.toConfig → IsCritical W t y.toConfig →
          (∀ v, v ≠ m → (x v).val = (y v).val) →
          (x m).val < (y m).val → False := by
        intro x y hfx hfy hcx hcy hother hlt
        let base : Config V := fun v => if v = m then T m else x.toConfig v
        have hx_eq : x.toConfig = configAdd base (pureConfig m ((x m).val - T m)) := by
          funext v
          by_cases hv : v = m
          · subst hv; have := hfx v; simp [base, Box.toConfig, configAdd]; omega
          · simp [base, hv, Box.toConfig, configAdd, pureConfig_ne _ hv]
        have hy_eq : y.toConfig = configAdd base (pureConfig m ((y m).val - T m)) := by
          funext v
          by_cases hv : v = m
          · subst hv; have := hfy v; simp [base, Box.toConfig, configAdd]; omega
          · simp [base, hv, Box.toConfig, configAdd, pureConfig_ne _ hv, hother v hv]
        have hstep1 : harvest W t (configAdd x.toConfig (unitConfig m)) ≤
            harvest W t y.toConfig := by
          refine harvest_monotone W t ?_
          intro v
          by_cases hv : v = m
          · subst hv; simp [Box.toConfig, configAdd]; omega
          · simp [Box.toConfig, configAdd, unitConfig_ne hv, hother v hv]
        have hstep2 : harvest W t (configAdd y.toConfig (unitConfig m)) ≤
            harvest W t (configAdd base (pureConfig m (purePrice W t m))) := by
          refine harvest_monotone W t ?_
          intro v
          by_cases hv : v = m
          · subst hv
            have hy_lt := (y v).isLt
            simp [base, Box.toConfig, configAdd]
          · simp [base, hv, Box.toConfig, configAdd, unitConfig_ne hv, pureConfig_ne _ hv, hother v hv]
        have hmono0 : harvest W t base ≤ harvest W t x.toConfig := by
          refine harvest_monotone W t ?_
          rw [hx_eq]; intro v; exact Nat.le_add_right _ _
        have hcxm := hcx m
        have hcym := hcy m
        have htop := hT.2 base m (by simp [base])
        omega
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hord b₁ b₂ hfa₁ hfa₂ hcrit₁ hcrit₂ hsame_other hlt
      · exact hord b₂ b₁ hfa₂ hfa₁ hcrit₂ hcrit₁ (fun v hv => (hsame_other v hv).symm) hgt
    apply Subtype.ext; funext v; apply Fin.ext
    by_cases hv : v = m
    · subst hv; exact hb_eq_m
    · exact hsame_other v hv
  calc critActiveCount W t T
      = Fintype.card {b : Box W t T // IsFullyActive b ∧ IsCritical W t b.toConfig} := rfl
    _ ≤ Fintype.card Fiber := Fintype.card_le_of_injective proj hproj_inj
    _ = priceProd W t / purePrice W t m := hcard_fiber

/-- Combined Theorem 10: `1 ≤ c ≤ Q / max_i q_i` (works for all `n ≥ 1`,
including the one-vertex graph `K_1`). -/
theorem critActiveCount_bounds {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) :
    1 ≤ critActiveCount W t T ∧
    critActiveCount W t T ≤ priceProd W t / (Finset.univ.sup fun v : V => purePrice W t v) := by
  refine ⟨critActiveCount_pos hT, ?_⟩
  have hne : (Finset.univ : Finset V).Nonempty := ⟨t, Finset.mem_univ t⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun v : V => purePrice W t v)
  rw [hm]
  exact critActiveCount_le_div hT m

/-! ### Sharpness family (a): Rooted star `K_{1,m}` (`c = 1`) -/

/-- Star graph `K_{1,m}` on `Option (Fin m)`, with center `none` and `m` leaves `some i`. -/
def starGraph (m : ℕ) : SimpleGraph (Option (Fin m)) where
  Adj u v := (u = none ∧ v.isSome) ∨ (u.isSome ∧ v = none)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

theorem starGraph_connected (m : ℕ) : (starGraph m).Connected := by
  have : Nonempty (Option (Fin m)) := ⟨none⟩
  refine ⟨fun u v => ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact SimpleGraph.Reachable.refl none
    | some j => exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  | some i =>
    cases v with
    | none => exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    | some j =>
      exact (SimpleGraph.Adj.reachable (u := some i) (v := none) (Or.inr ⟨rfl, rfl⟩)).trans
        (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩))

theorem starGraph_purePrice (m : ℕ) (v : Option (Fin m)) :
    purePrice (ordinaryGraph (starGraph m) (starGraph_connected m)) none v =
      match v with | none => 1 | some _ => 2 := by
  rw [purePrice_ordinary]
  cases v with
  | none => simp
  | some i =>
    have hadj : (starGraph m).Adj (some i) none := Or.inr ⟨rfl, rfl⟩
    have hdist : (starGraph m).dist (some i) none = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    simp [hdist]

theorem starGraph_harvest (m : ℕ) (C : Config (Option (Fin m))) :
    harvest (ordinaryGraph (starGraph m) (starGraph_connected m)) none C =
      C none + ∑ i : Fin m, C (some i) / 2 := by
  set W := ordinaryGraph (starGraph m) (starGraph_connected m)
  apply Nat.le_antisymm
  · -- Upper bound via direct step invariant on `f`
    let f : Config (Option (Fin m)) → ℕ := fun D => D none + ∑ i : Fin m, D (some i) / 2
    have hstep : ∀ {A B}, PebblingStep W A B → f B ≤ f A := by
      intro A B hs
      cases hs with
      | move u v A adj stock =>
        cases u with
        | none =>
          cases v with
          | none => exact absurd adj ((starGraph m).loopless.irrefl none)
          | some j =>
            have hA : 2 ≤ A none := stock
            have hsum : ∑ i : Fin m, stepUpdate 2 A none (some j) (some i) / 2 ≤
                (∑ i : Fin m, A (some i) / 2) + 1 := by
              have hterm : ∀ i : Fin m,
                  stepUpdate 2 A none (some j) (some i) / 2 =
                  if i = j then (A (some j) + 1) / 2 else A (some i) / 2 := by
                intro i
                by_cases hij : i = j
                · subst hij
                  simp [stepUpdate_target 2 A (by simp : (none : Option (Fin m)) ≠ some i)]
                · rw [ite_eq_right hij]
                  rw [stepUpdate_other 2 A (by simp : (some i : Option (Fin m)) ≠ none) (by simp [hij])]
              simp_rw [hterm]
              have hsp1 := Finset.add_sum_erase Finset.univ
                (fun i : Fin m => if i = j then (A (some j) + 1) / 2 else A (some i) / 2) (Finset.mem_univ j)
              have hsp2 := Finset.add_sum_erase Finset.univ
                (fun i : Fin m => A (some i) / 2) (Finset.mem_univ j)
              rw [← hsp1, ← hsp2]
              have hr : ∑ i ∈ Finset.univ.erase j,
                    (if i = j then (A (some j) + 1) / 2 else A (some i) / 2) =
                  ∑ i ∈ Finset.univ.erase j, A (some i) / 2 :=
                Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
              rw [hr]; simp only [ite_true]; omega
            dsimp only [f]
            change stepUpdate 2 A none (some j) none +
              ∑ i : Fin m, stepUpdate 2 A none (some j) (some i) / 2 ≤
              A none + ∑ i : Fin m, A (some i) / 2
            rw [stepUpdate_source]
            omega
        | some i =>
          cases v with
          | none =>
            have hA : 2 ≤ A (some i) := stock
            have hsum : (∑ j : Fin m, stepUpdate 2 A (some i) none (some j) / 2) + 1 =
                ∑ j : Fin m, A (some j) / 2 := by
              have hsp1 := Finset.add_sum_erase Finset.univ
                (fun j : Fin m => stepUpdate 2 A (some i) none (some j) / 2) (Finset.mem_univ i)
              have hsp2 := Finset.add_sum_erase Finset.univ
                (fun j : Fin m => A (some j) / 2) (Finset.mem_univ i)
              rw [← hsp1, ← hsp2]
              have hr : ∑ j ∈ Finset.univ.erase i,
                    stepUpdate 2 A (some i) none (some j) / 2 =
                  ∑ j ∈ Finset.univ.erase i, A (some j) / 2 :=
                Finset.sum_congr rfl fun j hj => by
                  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                  rw [stepUpdate_other 2 A (by simp [hne]) (by simp)]
              rw [hr, stepUpdate_source]; omega
            dsimp only [f]
            change stepUpdate 2 A (some i) none none +
              ∑ j : Fin m, stepUpdate 2 A (some i) none (some j) / 2 ≤
              A none + ∑ j : Fin m, A (some j) / 2
            rw [stepUpdate_target 2 A (by simp : (some i : Option (Fin m)) ≠ none)]
            omega
          | some j =>
            simp [W, ordinaryGraph, starGraph] at adj
    have hsteps : ∀ {A B}, Steps W A B → f B ≤ f A := by
      intro A B hs
      induction hs with
      | refl => exact Nat.le_refl _
      | step h _ ih => exact Nat.le_trans ih (hstep h)
    obtain ⟨D, sD, hD⟩ := harvest_canReachK W none C
    have h1 : D none ≤ f D := Nat.le_add_right _ _
    exact Nat.le_trans hD (Nat.le_trans h1 (hsteps sD))
  · have h := harvest_ge_sum_div W none C
    have heq : ∑ v : Option (Fin m), C v / purePrice W none v =
        C none + ∑ i : Fin m, C (some i) / 2 := by
      rw [Fintype.sum_option]
      simp [W, starGraph_purePrice]
    rwa [heq] at h

/-- On the rooted star `K_{1,m}`, the leading critical base count is exactly `c = 1`
(attaining the lower bound `1 ≤ c` for every `m ≥ 1`). -/
theorem starGraph_critActiveCount (m : ℕ) :
    critActiveCount (ordinaryGraph (starGraph m) (starGraph_connected m)) none
      (fun _ => 0) = 1 := by
  set W := ordinaryGraph (starGraph m) (starGraph_connected m)
  have hT : ValidCutoffs W none (fun _ => 0) := by
    refine ⟨rfl, fun C v _ => ?_⟩
    rw [starGraph_harvest, starGraph_harvest, starGraph_purePrice]
    cases v with
    | none =>
      simp only [configAdd, pureConfig_self]
      have h0 : ∀ i : Fin m, pureConfig (none : Option (Fin m)) 1 (some i) = 0 :=
        fun i => pureConfig_ne 1 (by simp : (some i : Option (Fin m)) ≠ none)
      simp_rw [h0]
      simp; omega
    | some i =>
      have hterm : ∀ j : Fin m, configAdd C (pureConfig (some i) 2) (some j) / 2 =
          if j = i then C (some i) / 2 + 1 else C (some j) / 2 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [configAdd]
        · simp [configAdd, pureConfig_ne 2 (by simp [hji] : some j ≠ some i), hji]
      have hnone : configAdd C (pureConfig (some i) 2) none = C none := by
        simp [configAdd, pureConfig_ne 2 (by simp : (none : Option (Fin m)) ≠ some i)]
      rw [hnone]; simp_rw [hterm]
      have hsp1 := Finset.add_sum_erase Finset.univ
        (fun j : Fin m => if j = i then C (some i) / 2 + 1 else C (some j) / 2) (Finset.mem_univ i)
      have hsp2 := Finset.add_sum_erase Finset.univ
        (fun j : Fin m => C (some j) / 2) (Finset.mem_univ i)
      rw [← hsp1, ← hsp2]
      have hr : ∑ j ∈ Finset.univ.erase i,
            (if j = i then C (some i) / 2 + 1 else C (some j) / 2) =
          ∑ j ∈ Finset.univ.erase i, C (some j) / 2 :=
        Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
      rw [hr]; simp only [ite_true]; omega
  -- Unique fully active critical base: `none ↦ 0`, `some i ↦ 1`
  let b0 : Box W none (fun _ => 0) := fun v => match v with
    | none => ⟨0, by simp [W, starGraph_purePrice]⟩
    | some _ => ⟨1, by simp [W, starGraph_purePrice]⟩
  refine Fintype.card_eq_one_iff.mpr ⟨⟨b0, fun _ => Nat.zero_le _, ?_⟩, ?_⟩
  · intro v
    rw [starGraph_harvest, starGraph_harvest]
    cases v with
    | none =>
      have h0 : ∀ i : Fin m, unitConfig (none : Option (Fin m)) (some i) = 0 :=
        fun i => unitConfig_ne (by simp : (some i : Option (Fin m)) ≠ none)
      simp [b0, Box.toConfig, configAdd, h0]
    | some i =>
      have hnone : configAdd b0.toConfig (unitConfig (some i)) none = 0 := by
        simp [b0, Box.toConfig, configAdd, unitConfig_ne (by simp : (none : Option (Fin m)) ≠ some i)]
      rw [hnone]
      have hterm : ∀ j : Fin m,
          configAdd b0.toConfig (unitConfig (some i)) (some j) / 2 = if j = i then 1 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [b0, Box.toConfig, configAdd]
        · simp [b0, Box.toConfig, configAdd, unitConfig_ne (by simp [hji] : some j ≠ some i), hji]
      simp_rw [hterm]
      simp [b0, Box.toConfig]
  · rintro ⟨b, _, hcrit⟩
    apply Subtype.ext; funext v; apply Fin.ext
    cases v with
    | none =>
      have := (b none).isLt
      simp [W, starGraph_purePrice] at this
      simp [b0]; omega
    | some i =>
      have hlt := (b (some i)).isLt
      simp [W, starGraph_purePrice] at hlt
      have hc := hcrit (some i)
      rw [starGraph_harvest, starGraph_harvest] at hc
      have hnone : configAdd b.toConfig (unitConfig (some i)) none = (b none).val := by
        simp [Box.toConfig, configAdd, unitConfig_ne (by simp : (none : Option (Fin m)) ≠ some i)]
      rw [hnone] at hc
      have hterm : ∀ j : Fin m,
          configAdd b.toConfig (unitConfig (some i)) (some j) / 2 =
          if j = i then ((b (some i)).val + 1) / 2 else (b (some j)).val / 2 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [Box.toConfig, configAdd]
        · simp [Box.toConfig, configAdd, unitConfig_ne (by simp [hji] : some j ≠ some i), hji]
      simp_rw [hterm] at hc
      have hsp1 := Finset.add_sum_erase Finset.univ
        (fun j : Fin m => if j = i then ((b (some i)).val + 1) / 2 else (b (some j)).val / 2) (Finset.mem_univ i)
      have hsp2 := Finset.add_sum_erase Finset.univ
        (fun j : Fin m => (b (some j)).val / 2) (Finset.mem_univ i)
      simp only [Box.toConfig] at hc
      rw [← hsp1, ← hsp2] at hc
      have hr : ∑ j ∈ Finset.univ.erase i,
            (if j = i then ((b (some i)).val + 1) / 2 else (b (some j)).val / 2) =
          ∑ j ∈ Finset.univ.erase i, (b (some j)).val / 2 :=
        Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
      rw [hr] at hc; simp only [ite_true] at hc
      simp only [b0] at hc ⊢
      omega

/-! ### Sharpness family (b): `K_{2,m}` rooted in the 2-vertex part (`c = 2^m = Q/4`) -/

/-- Vertices of `K_{2,m}`: `Sum.inl false` is target `t`, `Sum.inl true` is
opposite vertex `x`, and `Sum.inr i` (`i : Fin m`) are the `m` intermediaries. -/
abbrev K2mV (m : ℕ) := Bool ⊕ Fin m

def k2mGraph (m : ℕ) : SimpleGraph (K2mV m) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

theorem k2mGraph_connected {m : ℕ} (hm : 1 ≤ m) : (k2mGraph m).Connected := by
  let y0 : K2mV m := Sum.inr ⟨0, hm⟩
  have : Nonempty (K2mV m) := ⟨Sum.inl false⟩
  refine ⟨fun u v => ?_⟩
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      exact (SimpleGraph.Adj.reachable (u := Sum.inl a) (v := y0) (Or.inl ⟨rfl, rfl⟩)).trans
        (SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl⟩))
    | inr j => exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  | inr i =>
    cases v with
    | inl b => exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    | inr j =>
      exact (SimpleGraph.Adj.reachable (u := Sum.inr i) (v := Sum.inl false) (Or.inr ⟨rfl, rfl⟩)).trans
        (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩))

theorem k2mGraph_purePrice {m : ℕ} (hm : 1 ≤ m) (v : K2mV m) :
    purePrice (ordinaryGraph (k2mGraph m) (k2mGraph_connected hm)) (Sum.inl false) v =
      match v with
      | Sum.inl false => 1
      | Sum.inl true => 4
      | Sum.inr _ => 2 := by
  rw [purePrice_ordinary]
  cases v with
  | inl b =>
    cases b with
    | false => simp
    | true =>
      let y0 : K2mV m := Sum.inr ⟨0, hm⟩
      have hle : (k2mGraph m).dist (Sum.inl true) (Sum.inl false) ≤ 2 := by
        let p : (k2mGraph m).Walk (Sum.inl true) (Sum.inl false) :=
          .cons (v := y0) (Or.inl ⟨rfl, rfl⟩) (.cons (Or.inr ⟨rfl, rfl⟩) .nil)
        have hlen : p.length = 2 := rfl
        exact (SimpleGraph.dist_le p).trans (by rw [hlen])
      have hne0 : (k2mGraph m).dist (Sum.inl true) (Sum.inl false) ≠ 0 := by
        intro h
        have := (k2mGraph_connected hm).dist_eq_zero_iff.mp h
        simp at this
      have hne1 : (k2mGraph m).dist (Sum.inl true) (Sum.inl false) ≠ 1 := by
        intro h
        have := SimpleGraph.dist_eq_one_iff_adj.mp h
        simp [k2mGraph] at this
      have : (k2mGraph m).dist (Sum.inl true) (Sum.inl false) = 2 := by omega
      simp [this]
  | inr i =>
    have hdist : (k2mGraph m).dist (Sum.inr i) (Sum.inl false) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, rfl⟩)
    simp [hdist]

theorem k2mGraph_priceProd {m : ℕ} (hm : 1 ≤ m) :
    priceProd (ordinaryGraph (k2mGraph m) (k2mGraph_connected hm)) (Sum.inl false) =
      4 * 2 ^ m := by
  unfold priceProd
  rw [Fintype.prod_sum_type, Fintype.prod_bool]
  simp [k2mGraph_purePrice hm]

/-- Exact harvest formula on `K_{2,m}` when `x ≥ 2m`:
`h(b) = b_t + ⌊(∑_i y_i + ⌊x / 2⌋) / 2⌋`. -/
theorem k2mGraph_harvest_of_ge {m : ℕ} (hm : 1 ≤ m) (C : Config (K2mV m))
    (hx : 2 * m ≤ C (Sum.inl true)) :
    harvest (ordinaryGraph (k2mGraph m) (k2mGraph_connected hm)) (Sum.inl false) C =
      C (Sum.inl false) + ((∑ i : Fin m, C (Sum.inr i)) + C (Sum.inl true) / 2) / 2 := by
  set W := ordinaryGraph (k2mGraph m) (k2mGraph_connected hm)
  set t : K2mV m := Sum.inl false
  set x : K2mV m := Sum.inl true
  apply Nat.le_antisymm
  · -- Upper bound from path potential `4 b_t + 2 ∑ y_i + x`.
    have hpot := harvest_potential_le W t C
    have hQ : priceProd W t = 4 * 2 ^ m := k2mGraph_priceProd hm
    have hwt : ∀ v : K2mV m, potWeight W t v =
        match v with
        | Sum.inl false => 4 * 2 ^ m
        | Sum.inl true => 2 ^ m
        | Sum.inr _ => 2 * 2 ^ m := by
      intro v
      unfold potWeight
      rw [hQ, k2mGraph_purePrice hm]
      cases v with
      | inl b => cases b <;> simp
      | inr i =>
        have hpos : 0 < 2 := by decide
        have : 4 * 2 ^ m = 2 * (2 * 2 ^ m) := by ring
        rw [this, Nat.mul_div_right _ hpos]
    have hsum : potential W t C =
        2 ^ m * (4 * C t + 2 * (∑ i : Fin m, C (Sum.inr i)) + C x) := by
      unfold potential
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp_rw [hwt]
      rw [← Finset.sum_mul]
      ring
    rw [hQ, hsum] at hpot
    have hpow : 0 < 2 ^ m := pow_pos (by decide : 0 < 2) m
    have hlin : 4 * harvest W t C ≤ 4 * C t + 2 * (∑ i : Fin m, C (Sum.inr i)) + C x := by
      have : 2 ^ m * (4 * harvest W t C) ≤
          2 ^ m * (4 * C t + 2 * (∑ i : Fin m, C (Sum.inr i)) + C x) := by linarith
      exact Nat.le_of_mul_le_mul_left this hpow
    omega
  · -- Lower bound: send 1 arrival to each odd intermediary, then send remaining pairs
    -- to `y_0` in batches, finally pushing all pairs from `y_i` to `t`.
    let oddSet : Finset (Fin m) := Finset.univ.filter fun i => C (Sum.inr i) % 2 = 1
    have hodd_le : oddSet.card ≤ m := by
      calc oddSet.card ≤ Finset.univ.card := Finset.card_le_univ _
        _ = m := by simp
    have h2odd : 2 * oddSet.card ≤ C x := by omega
    -- Helper: pushing `k` pairs from `x` to `y_i` via `C(x) ≥ 2k`.
    have push_to_set : ∀ (s : Finset (Fin m)) (B : Config (K2mV m)),
        2 * s.card ≤ B x →
        Steps W B (fun v => match v with
          | Sum.inl false => B t
          | Sum.inl true => B x - 2 * s.card
          | Sum.inr i => B (Sum.inr i) + if i ∈ s then 1 else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro B _
        have heq : (fun v => match v with
            | Sum.inl false => B t
            | Sum.inl true => B x - 2 * (∅ : Finset (Fin m)).card
            | Sum.inr i => B (Sum.inr i) + if i ∈ (∅ : Finset (Fin m)) then 1 else 0) = B := by
          funext v; cases v with
          | inl b => cases b <;> simp [t, x]
          | inr i => simp
        rw [heq]; exact Steps.refl B
      | @insert a s ha ih =>
        intro B hBx
        have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
        have hstep1 : PebblingStep W B (stepUpdate 2 B x (Sum.inr a)) :=
          PebblingStep.move x (Sum.inr a) B (Or.inl ⟨rfl, rfl⟩) (by change 2 ≤ B x; omega)
        let B1 := stepUpdate 2 B x (Sum.inr a)
        have hB1x : B1 x = B x - 2 := stepUpdate_source 2 B x (Sum.inr a)
        have hrest := ih B1 (by omega)
        have hfin : (fun v => match v with
            | Sum.inl false => B1 t
            | Sum.inl true => B1 x - 2 * s.card
            | Sum.inr i => B1 (Sum.inr i) + if i ∈ s then 1 else 0) =
            (fun v => match v with
            | Sum.inl false => B t
            | Sum.inl true => B x - 2 * (insert a s).card
            | Sum.inr i => B (Sum.inr i) + if i ∈ insert a s then 1 else 0) := by
          funext v; cases v with
          | inl b =>
            cases b
            · simp only [B1, t, x]
              exact stepUpdate_other 2 B (by simp) (by simp)
            · simp only [B1, hB1x, x, hcard]; omega
          | inr i =>
            by_cases hia : i = a
            · subst hia
              simp only [B1, ha, Finset.mem_insert_self, ite_true, ite_false, Nat.add_zero]
              rw [stepUpdate_target 2 B (by simp [x])]
            · simp only [B1, Finset.mem_insert, hia, false_or]
              rw [stepUpdate_other 2 B (by simp [x]) (by simp [hia])]
        exact Steps.step hstep1 (hfin ▸ hrest)
    let B1 : Config (K2mV m) := fun v => match v with
      | Sum.inl false => C t
      | Sum.inl true => C x - 2 * oddSet.card
      | Sum.inr i => C (Sum.inr i) + if i ∈ oddSet then 1 else 0
    have hs1 : Steps W C B1 := push_to_set oddSet C h2odd
    let i0 : Fin m := ⟨0, hm⟩
    let k : ℕ := B1 x / 2
    -- Push `k` pairs from `x` to `y_{i0}`
    have push_many : ∀ (j : ℕ) (B : Config (K2mV m)), 2 * j ≤ B x →
        Steps W B (fun v => match v with
          | Sum.inl false => B t
          | Sum.inl true => B x - 2 * j
          | Sum.inr i => B (Sum.inr i) + if i = i0 then j else 0) := by
      intro j
      induction j with
      | zero =>
        intro B _
        have heq : (fun v => match v with
            | Sum.inl false => B t
            | Sum.inl true => B x - 2 * 0
            | Sum.inr i => B (Sum.inr i) + if i = i0 then 0 else 0) = B := by
          funext v; cases v with
          | inl b => cases b <;> simp [t, x]
          | inr i => simp
        rw [heq]; exact Steps.refl B
      | succ j ih =>
        intro B hBx
        have hstep1 : PebblingStep W B (stepUpdate 2 B x (Sum.inr i0)) :=
          PebblingStep.move x (Sum.inr i0) B (Or.inl ⟨rfl, rfl⟩) (by change 2 ≤ B x; omega)
        let B' := stepUpdate 2 B x (Sum.inr i0)
        have hB'x : B' x = B x - 2 := stepUpdate_source 2 B x (Sum.inr i0)
        have hrest := ih B' (by omega)
        have hfin : (fun v => match v with
            | Sum.inl false => B' t
            | Sum.inl true => B' x - 2 * j
            | Sum.inr i => B' (Sum.inr i) + if i = i0 then j else 0) =
            (fun v => match v with
            | Sum.inl false => B t
            | Sum.inl true => B x - 2 * (j + 1)
            | Sum.inr i => B (Sum.inr i) + if i = i0 then j + 1 else 0) := by
          funext v; cases v with
          | inl b =>
            cases b
            · simp only [B', t, x]
              exact stepUpdate_other 2 B (by simp) (by simp)
            · simp only [B', hB'x, x]; omega
          | inr i =>
            by_cases hi : i = i0
            · subst hi
              simp only [B', ite_true]
              rw [stepUpdate_target 2 B (by simp [x])]; omega
            · simp only [B', hi, ite_false, Nat.add_zero]
              rw [stepUpdate_other 2 B (by simp [x]) (by simp [hi])]
        exact Steps.step hstep1 (hfin ▸ hrest)
    let B2 : Config (K2mV m) := fun v => match v with
      | Sum.inl false => B1 t
      | Sum.inl true => B1 x - 2 * k
      | Sum.inr i => B1 (Sum.inr i) + if i = i0 then k else 0
    have hs2 : Steps W B1 B2 := push_many k B1 (by simp [k]; exact Nat.mul_div_le _ _)
    have hB2_harv : B2 t + ∑ i : Fin m, B2 (Sum.inr i) / 2 ≤ harvest W t B2 := by
      have h := harvest_ge_sum_div W t B2
      have hsum_le : B2 t + ∑ i : Fin m, B2 (Sum.inr i) / 2 ≤
          ∑ v : K2mV m, B2 v / purePrice W t v := by
        rw [Fintype.sum_sum_type, Fintype.sum_bool]
        have hqt : purePrice W t (Sum.inl false) = 1 := k2mGraph_purePrice hm (Sum.inl false)
        have hqx : purePrice W t (Sum.inl true) = 4 := k2mGraph_purePrice hm (Sum.inl true)
        have hqy : ∀ i : Fin m, purePrice W t (Sum.inr i) = 2 := fun i => k2mGraph_purePrice hm (Sum.inr i)
        change B2 (Sum.inl false) + ∑ i : Fin m, B2 (Sum.inr i) / 2 ≤
          (B2 (Sum.inl true) / purePrice W t (Sum.inl true) + B2 (Sum.inl false) / purePrice W t (Sum.inl false)) +
            ∑ i : Fin m, B2 (Sum.inr i) / purePrice W t (Sum.inr i)
        rw [hqt, hqx]
        simp_rw [hqy]
        omega
      exact Nat.le_trans hsum_le h
    have hB2_val : B2 t + ∑ i : Fin m, B2 (Sum.inr i) / 2 =
        C t + ((∑ i : Fin m, C (Sum.inr i)) + C x / 2) / 2 := by
      have heven_B1 : ∀ i : Fin m, B1 (Sum.inr i) % 2 = 0 := by
        intro i
        dsimp only [B1, oddSet]
        by_cases hodd : C (Sum.inr i) % 2 = 1
        · simp [hodd]; omega
        · simp [hodd]; omega
      have hsum_B2_div : ∑ i : Fin m, B2 (Sum.inr i) / 2 =
          (∑ i : Fin m, B1 (Sum.inr i) / 2) + k / 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => B2 (Sum.inr i) / 2) (Finset.mem_univ i0),
            ← Finset.add_sum_erase Finset.univ (fun i => B1 (Sum.inr i) / 2) (Finset.mem_univ i0)]
        have hr : ∑ i ∈ Finset.univ.erase i0, B2 (Sum.inr i) / 2 =
            ∑ i ∈ Finset.univ.erase i0, B1 (Sum.inr i) / 2 :=
          Finset.sum_congr rfl fun i hi => by simp [B2, (Finset.mem_erase.mp hi).1]
        rw [hr]
        have he0 := heven_B1 i0
        simp only [B2, ite_true]
        omega
      have h2sum_B1 : 2 * (∑ i : Fin m, B1 (Sum.inr i) / 2) = ∑ i : Fin m, B1 (Sum.inr i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := heven_B1 i; omega
      have hsum_B1_eq : ∑ i : Fin m, B1 (Sum.inr i) =
          (∑ i : Fin m, C (Sum.inr i)) + oddSet.card := by
        dsimp only [B1]
        rw [Finset.sum_add_distrib]
        congr 1
        simp
      have hk_eq : k + oddSet.card = C x / 2 := by
        have hB1x : B1 x = C x - 2 * oddSet.card := rfl
        dsimp only [k]; rw [hB1x]; omega
      have hB2t : B2 t = C t := rfl
      rw [hsum_B2_div, hB2t]; omega
    have hmono : harvest W t B2 ≤ harvest W t C := by
      obtain ⟨D, sD, hD⟩ := harvest_canReachK W t B2
      exact (le_harvest_iff W t C _).mpr ⟨D, (hs1.trans hs2).trans sD, hD⟩
    omega

/-- On `K_{2,m}` (`m ≥ 1`) rooted in the 2-vertex part, `c = 2^m = Q / 4`
(attaining the upper bound `c ≤ Q / max_i q_i` for every `m ≥ 1`). -/
theorem k2mGraph_critActiveCount {m : ℕ} (hm : 1 ≤ m) :
    critActiveCount (ordinaryGraph (k2mGraph m) (k2mGraph_connected hm))
      (Sum.inl false) (elemCutoff (ordinaryGraph (k2mGraph m) (k2mGraph_connected hm)) (Sum.inl false)) =
      2 ^ m := by
  set W := ordinaryGraph (k2mGraph m) (k2mGraph_connected hm)
  set t : K2mV m := Sum.inl false
  set x : K2mV m := Sum.inl true
  -- Enlarge cutoffs at `x` to `max (elemCutoff x) (2 * m)` so every active base obeys `x ≥ 2m`.
  let T' : K2mV m → ℕ := fun v => max (elemCutoff W t v) (if v = x then 2 * m else 0)
  have hT_elem := elemCutoff_valid W t
  have hT' : ValidCutoffs W t T' := by
    refine ⟨by simp [T', hT_elem.1, t, x], fun C v hCv => ?_⟩
    exact hT_elem.2 C v (Nat.le_trans (le_max_left _ _) hCv)
  rw [critActiveCount_indep hT_elem hT']
  -- Characterize fully active critical bases in `Box W t T'`.
  have hcrit_iff : ∀ b : Box W t T', IsFullyActive b →
      (IsCritical W t b.toConfig ↔
        (b x).val % 2 = 1 ∧ ((∑ i : Fin m, (b (Sum.inr i)).val) + (b x).val / 2) % 2 = 1) := by
    intro b hfa
    have hbx : 2 * m ≤ (b x).val := by
      have := hfa x; simp [T'] at this; omega
    have hb_h : harvest W t b.toConfig =
        (b t).val + ((∑ i : Fin m, (b (Sum.inr i)).val) + (b x).val / 2) / 2 :=
      k2mGraph_harvest_of_ge hm b.toConfig hbx
    constructor
    · intro hcrit
      have hx_c := hcrit x
      have htx_ne : t ≠ x := by intro h; simp [t, x] at h
      have hsx : configAdd b.toConfig (unitConfig x) x = (b x).val + 1 := by
        simp [Box.toConfig, configAdd]
      have hx_h := k2mGraph_harvest_of_ge hm (configAdd b.toConfig (unitConfig x))
        (show 2 * m ≤ configAdd b.toConfig (unitConfig x) x by omega)
      rw [hx_h, hb_h] at hx_c
      have hst : configAdd b.toConfig (unitConfig x) t = (b t).val := by
        simp [Box.toConfig, configAdd, unitConfig_ne htx_ne]
      have hsy : ∑ i : Fin m, configAdd b.toConfig (unitConfig x) (Sum.inr i) =
          ∑ i : Fin m, (b (Sum.inr i)).val :=
        Finset.sum_congr rfl fun i _ => by
          have hne : (Sum.inr i : K2mV m) ≠ x := by intro h; simp [x] at h
          simp [Box.toConfig, configAdd, unitConfig_ne hne]
      change configAdd b.toConfig (unitConfig x) t +
          ((∑ i : Fin m, configAdd b.toConfig (unitConfig x) (Sum.inr i)) +
            configAdd b.toConfig (unitConfig x) x / 2) / 2 =
        (b t).val + ((∑ i : Fin m, (b (Sum.inr i)).val) + (b x).val / 2) / 2 + 1 at hx_c
      rw [hst, hsy, hsx] at hx_c
      omega
    · rintro ⟨hxodd, hsumodd⟩ v
      cases v with
      | inl bflag =>
        cases bflag with
        | false => exact harvest_add_target W t b.toConfig
        | true =>
          have htx_ne : t ≠ x := by intro h; simp [t, x] at h
          have hsx : configAdd b.toConfig (unitConfig x) x = (b x).val + 1 := by
            simp [Box.toConfig, configAdd]
          have hx_h := k2mGraph_harvest_of_ge hm (configAdd b.toConfig (unitConfig x))
            (show 2 * m ≤ configAdd b.toConfig (unitConfig x) x by omega)
          change harvest W t (configAdd b.toConfig (unitConfig x)) = harvest W t b.toConfig + 1
          rw [hx_h, hb_h]
          have hst : configAdd b.toConfig (unitConfig x) t = (b t).val := by
            simp [Box.toConfig, configAdd, unitConfig_ne htx_ne]
          have hsy : ∑ i : Fin m, configAdd b.toConfig (unitConfig x) (Sum.inr i) =
              ∑ i : Fin m, (b (Sum.inr i)).val :=
            Finset.sum_congr rfl fun i _ => by
              have hne : (Sum.inr i : K2mV m) ≠ x := by intro h; simp [x] at h
              simp [Box.toConfig, configAdd, unitConfig_ne hne]
          change configAdd b.toConfig (unitConfig x) t +
              ((∑ i : Fin m, configAdd b.toConfig (unitConfig x) (Sum.inr i)) +
                configAdd b.toConfig (unitConfig x) x / 2) / 2 = _
          rw [hst, hsy, hsx]
          omega
      | inr i =>
        have hxi_ne : x ≠ (Sum.inr i : K2mV m) := by intro h; simp [x] at h
        have hti_ne : t ≠ (Sum.inr i : K2mV m) := by intro h; simp [t] at h
        have hsx : configAdd b.toConfig (unitConfig (Sum.inr i)) x = (b x).val := by
          simp [Box.toConfig, configAdd, unitConfig_ne hxi_ne]
        have hy_h := k2mGraph_harvest_of_ge hm (configAdd b.toConfig (unitConfig (Sum.inr i)))
          (show 2 * m ≤ configAdd b.toConfig (unitConfig (Sum.inr i)) x by omega)
        change harvest W t (configAdd b.toConfig (unitConfig (Sum.inr i))) = harvest W t b.toConfig + 1
        rw [hy_h, hb_h]
        have hst : configAdd b.toConfig (unitConfig (Sum.inr i)) t = (b t).val := by
          simp [Box.toConfig, configAdd, unitConfig_ne hti_ne]
        have hsy : ∑ j : Fin m, configAdd b.toConfig (unitConfig (Sum.inr i)) (Sum.inr j) =
            (∑ j : Fin m, (b (Sum.inr j)).val) + 1 := by
          have hsp1 := Finset.add_sum_erase Finset.univ
            (fun j : Fin m => configAdd b.toConfig (unitConfig (Sum.inr i)) (Sum.inr j)) (Finset.mem_univ i)
          have hsp2 := Finset.add_sum_erase Finset.univ
            (fun j : Fin m => (b (Sum.inr j)).val) (Finset.mem_univ i)
          rw [← hsp1, ← hsp2]
          have hr : ∑ j ∈ Finset.univ.erase i,
                configAdd b.toConfig (unitConfig (Sum.inr i)) (Sum.inr j) =
              ∑ j ∈ Finset.univ.erase i, (b (Sum.inr j)).val :=
            Finset.sum_congr rfl fun j hj => by
              have hne : (Sum.inr j : K2mV m) ≠ Sum.inr i := by
                intro h; exact (Finset.mem_erase.mp hj).1 (Sum.inr.inj h)
              simp [Box.toConfig, configAdd, unitConfig_ne hne]
          rw [hr]; simp [Box.toConfig, configAdd]; omega
        change configAdd b.toConfig (unitConfig (Sum.inr i)) t +
            ((∑ j : Fin m, configAdd b.toConfig (unitConfig (Sum.inr i)) (Sum.inr j)) +
              configAdd b.toConfig (unitConfig (Sum.inr i)) x / 2) / 2 = _
        rw [hst, hsx, hsy]; omega
  -- Unique odd `r ∈ {0,1,2,3}` makes `(T' x + r)` odd and `(S + (T' x + r) / 2)` odd.
  have huniq_x : ∀ (S : ℕ), ∃! r : Fin 4,
      (T' x + r.val) % 2 = 1 ∧ (S + (T' x + r.val) / 2) % 2 = 1 := by
    intro S
    have h4 : (T' x) % 4 = 0 ∨ (T' x) % 4 = 1 ∨ (T' x) % 4 = 2 ∨ (T' x) % 4 = 3 := by omega
    have hS : S % 2 = 0 ∨ S % 2 = 1 := by omega
    rcases h4 with hm0 | hm1 | hm2 | hm3 <;> rcases hS with hS0 | hS1
    · refine ⟨⟨3, by decide⟩, by dsimp; omega, fun r hr => Fin.ext (by
        have := r.isLt; dsimp at *; omega)⟩
    · refine ⟨⟨1, by decide⟩, by dsimp; omega, fun r hr => Fin.ext (by
        have := r.isLt; dsimp at *; omega)⟩
    · refine ⟨⟨2, by decide⟩, by dsimp; omega, fun r hr => Fin.ext (by
        have := r.isLt; dsimp at *; omega)⟩
    · refine ⟨⟨0, by decide⟩, by dsimp; omega, fun r hr => Fin.ext (by
        have := r.isLt; dsimp at *; omega)⟩
    · refine ⟨⟨1, by decide⟩, by dsimp; omega, fun r hr => Fin.ext (by
        have := r.isLt; dsimp at *; omega)⟩
    · refine ⟨⟨3, by decide⟩, by dsimp; omega, fun r hr => Fin.ext (by
        have := r.isLt; dsimp at *; omega)⟩
    · refine ⟨⟨0, by decide⟩, by dsimp; omega, fun r hr => Fin.ext (by
        have := r.isLt; dsimp at *; omega)⟩
    · refine ⟨⟨2, by decide⟩, by dsimp; omega, fun r hr => Fin.ext (by
        have := r.isLt; dsimp at *; omega)⟩
  -- Biject fully active critical bases with `Fin m → Fin 2` (the `y_i` parities).
  let e : {b : Box W t T' // IsFullyActive b ∧ IsCritical W t b.toConfig} ≃ (Fin m → Fin 2) :=
    { toFun := fun ⟨b, hfa, _⟩ i =>
        ⟨(b (Sum.inr i)).val - T' (Sum.inr i), by
          have hlt := (b (Sum.inr i)).isLt
          have hge := hfa (Sum.inr i)
          have hq : purePrice W t (Sum.inr i) = 2 := k2mGraph_purePrice hm (Sum.inr i)
          omega⟩
      invFun := fun y =>
        let S : ℕ := ∑ i : Fin m, (T' (Sum.inr i) + (y i).val)
        let r : Fin 4 := Classical.choose (huniq_x S)
        have hr := (Classical.choose_spec (huniq_x S)).1
        let b : Box W t T' := fun v => match v with
          | Sum.inl false => ⟨T' t, by
              have hq : purePrice W t t = 1 := k2mGraph_purePrice hm t
              change T' t < T' t + purePrice W t t; omega⟩
          | Sum.inl true => ⟨T' x + r.val, by
              have hq : purePrice W t x = 4 := k2mGraph_purePrice hm x
              change T' x + r.val < T' x + purePrice W t x; omega⟩
          | Sum.inr i => ⟨T' (Sum.inr i) + (y i).val, by
              have hq : purePrice W t (Sum.inr i) = 2 := k2mGraph_purePrice hm (Sum.inr i)
              change T' (Sum.inr i) + (y i).val < T' (Sum.inr i) + purePrice W t (Sum.inr i); omega⟩
        have hfa : IsFullyActive b := fun v => by
          cases v with
          | inl bf => cases bf <;> simp [b, t, x]
          | inr i => simp [b]
        have hcrit : IsCritical W t b.toConfig :=
          (hcrit_iff b hfa).mpr (by
            change (T' x + r.val) % 2 = 1 ∧ (S + (T' x + r.val) / 2) % 2 = 1
            exact hr)
        ⟨b, hfa, hcrit⟩
      left_inv := fun ⟨b, hfa, hcrit⟩ => by
        have hcond := (hcrit_iff b hfa).mp hcrit
        apply Subtype.ext; funext v; apply Fin.ext
        cases v with
        | inl bf =>
          cases bf with
          | false =>
            have h1 : T' (Sum.inl false) ≤ (b (Sum.inl false)).val := hfa (Sum.inl false)
            have h2 : (b (Sum.inl false)).val < T' (Sum.inl false) + purePrice W t (Sum.inl false) :=
              (b (Sum.inl false)).isLt
            have hq : purePrice W t (Sum.inl false) = 1 := k2mGraph_purePrice hm (Sum.inl false)
            change T' (Sum.inl false) = (b (Sum.inl false)).val
            omega
          | true =>
            have h1 : T' (Sum.inl true) ≤ (b (Sum.inl true)).val := hfa (Sum.inl true)
            have h2 : (b (Sum.inl true)).val < T' (Sum.inl true) + purePrice W t (Sum.inl true) :=
              (b (Sum.inl true)).isLt
            have hq : purePrice W t (Sum.inl true) = 4 := k2mGraph_purePrice hm (Sum.inl true)
            let S : ℕ := ∑ i : Fin m, (T' (Sum.inr i) + ((b (Sum.inr i)).val - T' (Sum.inr i)))
            have hS : S = ∑ i : Fin m, (b (Sum.inr i)).val :=
              Finset.sum_congr rfl fun i _ => Nat.add_sub_cancel' (hfa (Sum.inr i))
            let rx : Fin 4 := ⟨(b (Sum.inl true)).val - T' (Sum.inl true), by omega⟩
            have hrx : (T' x + rx.val) % 2 = 1 ∧ (S + (T' x + rx.val) / 2) % 2 = 1 := by
              rw [hS, show T' x + rx.val = (b x).val by dsimp [rx, x]; omega]
              exact hcond
            have heq := (Classical.choose_spec (huniq_x S)).2 rx hrx
            change T' (Sum.inl true) + (Classical.choose (huniq_x S)).val = (b (Sum.inl true)).val
            have : (Classical.choose (huniq_x S)).val = rx.val := congrArg Fin.val heq.symm
            dsimp [rx] at this; omega
        | inr i =>
          have := hfa (Sum.inr i); dsimp only; omega
      right_inv := fun y => by
        funext i; apply Fin.ext; dsimp only; omega }
  unfold critActiveCount
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ### Sharpness family (c): All finite rooted trees (`c = Q / 2^{n-1}`) -/


end PaperX3
