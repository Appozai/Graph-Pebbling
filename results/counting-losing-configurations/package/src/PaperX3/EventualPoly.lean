import PaperX3.Counting
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

/-! Exact eventual polynomials for `L_N` and `A_N` (`N > max_b h(b)`), their
degrees `n` and `n - 1`, leading coefficients `Q / n!` and `c / (n - 1)!`, and
independence of `c` from the choice of valid cutoffs `T`. -/

namespace PaperX3

open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The rising binomial polynomial `P(X; a, d) = (1/d!) ∏_{j=1}^d (X - a - 1 + j)`. -/
noncomputable def binomPoly (a d : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial d : ℚ)⁻¹) *
    ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (a + 1 : ℚ) + Polynomial.C (j + 1 : ℚ))

private theorem linFactor_eq (a j : ℕ) :
    (Polynomial.X - Polynomial.C (a + 1 : ℚ) + Polynomial.C (j + 1 : ℚ)) =
      Polynomial.X + Polynomial.C ((j + 1 : ℚ) - (a + 1 : ℚ)) := by
  rw [map_sub]; ring

theorem binomPoly_eval_nat (a d N : ℕ) (h : a < N) :
    (binomPoly a d).eval (N : ℚ) = (Nat.choose (N - 1 - a + d) d : ℚ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : ∏ j ∈ Finset.range d,
      ((N : ℚ) - (a + 1 : ℚ) + (j + 1 : ℚ)) = (Nat.descFactorial (N - 1 - a + d) d : ℚ) := by
    induction d with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have heq : (N : ℚ) - (a + 1 : ℚ) + (k + 1 : ℚ) = ((N - 1 - a + (k + 1) : ℕ) : ℚ) := by
        have : (N - 1 - a + (k + 1) : ℕ) + (a + 1) = N + (k + 1) := by omega
        have hcast : ((N - 1 - a + (k + 1) : ℕ) : ℚ) + (a + 1 : ℚ) = (N : ℚ) + (k + 1 : ℚ) := by
          exact_mod_cast this
        linarith
      rw [heq, ← Nat.cast_mul, mul_comm,
          show (N - 1 - a + (k + 1)) * (N - 1 - a + k).descFactorial k =
            (N - 1 - a + (k + 1)).descFactorial (k + 1) from
            (Nat.succ_descFactorial_succ (N - 1 - a + k) k).symm]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hprod]
  have hfac : (Nat.factorial d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hrelq : (Nat.choose (N - 1 - a + d) d : ℚ) * (Nat.factorial d : ℚ) =
      (Nat.descFactorial (N - 1 - a + d) d : ℚ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (N - 1 - a + d) d).symm
  rw [← hrelq]
  field_simp [hfac]

theorem binomPoly_natDegree (a d : ℕ) : (binomPoly a d).natDegree = d := by
  unfold binomPoly
  have hdeg : (∏ j ∈ Finset.range d,
      (Polynomial.X - Polynomial.C (a + 1 : ℚ) + Polynomial.C (j + 1 : ℚ))).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => by
      rw [linFactor_eq]; exact Polynomial.monic_X_add_C _]
    simp_rw [linFactor_eq, Polynomial.natDegree_X_add_C]; simp
  have hne : (Nat.factorial d : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  rw [Polynomial.natDegree_C_mul hne, hdeg]

theorem binomPoly_coeff_top (a d : ℕ) :
    (binomPoly a d).coeff d = (Nat.factorial d : ℚ)⁻¹ := by
  unfold binomPoly
  rw [Polynomial.coeff_C_mul]
  set P : Polynomial ℚ :=
    ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (a + 1 : ℚ) + Polynomial.C (j + 1 : ℚ))
  have hmon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => by
      rw [linFactor_eq]; exact Polynomial.monic_X_add_C _
  have hdeg : P.natDegree = d := by
    rw [show P = ∏ j ∈ Finset.range d,
      (Polynomial.X - Polynomial.C (a + 1 : ℚ) + Polynomial.C (j + 1 : ℚ)) from rfl]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => by
      rw [linFactor_eq]; exact Polynomial.monic_X_add_C _]
    simp_rw [linFactor_eq, Polynomial.natDegree_X_add_C]; simp
  rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, mul_one]

/-- Maximum base harvest over the finite box `Box W t T`. -/
noncomputable def maxBoxHarvest (W : WeightedGraph V) (t : V) (T : V → ℕ) : ℕ :=
  Finset.univ.sup fun b : Box W t T => harvest W t b.toConfig

/-- Count `c` of fully active critical bases in `Box W t T`. -/
noncomputable def critActiveCount (W : WeightedGraph V) (t : V) (T : V → ℕ) : ℕ :=
  Fintype.card {b : Box W t T // IsFullyActive b ∧ IsCritical W t b.toConfig}

/-- Eventual polynomial for `L_N`. -/
noncomputable def totalLosersEventualPoly (W : WeightedGraph V) (t : V) (T : V → ℕ) :
    Polynomial ℚ :=
  ∑ b : Box W t T, binomPoly (harvest W t b.toConfig) (activeSet b).card

/-- Eventual polynomial for `A_N`. -/
noncomputable def maximalLosersEventualPoly (W : WeightedGraph V) (t : V) (T : V → ℕ) :
    Polynomial ℚ :=
  ∑ b : Box W t T,
    if IsCritical W t b.toConfig then
      binomPoly (harvest W t b.toConfig) ((activeSet b).card - 1)
    else 0

theorem totalLosers_eventually_poly {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (hN : maxBoxHarvest W t T < N) :
    (totalLosers W t N : ℚ) = (totalLosersEventualPoly W t T).eval (N : ℚ) := by
  have hN1 : 1 ≤ N := by omega
  rw [totalLosers_eq hT hN1, Nat.cast_sum, totalLosersEventualPoly,
      ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hlt : harvest W t b.toConfig < N :=
    Nat.lt_of_le_of_lt (Finset.le_sup (f := fun b : Box W t T => harvest W t b.toConfig)
      (Finset.mem_univ b)) hN
  rw [ite_eq_left hlt, Polynomial.coe_evalRingHom, binomPoly_eval_nat _ _ _ hlt]

theorem maximalLosers_eventually_poly {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (hN : maxBoxHarvest W t T < N) :
    (maximalLosers W t N : ℚ) = (maximalLosersEventualPoly W t T).eval (N : ℚ) := by
  have hN1 : 1 ≤ N := by omega
  rw [maximalLosers_eq hT hN1, Nat.cast_sum, maximalLosersEventualPoly,
      ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hlt : harvest W t b.toConfig < N :=
    Nat.lt_of_le_of_lt (Finset.le_sup (f := fun b : Box W t T => harvest W t b.toConfig)
      (Finset.mem_univ b)) hN
  by_cases hc : IsCritical W t b.toConfig
  · rw [ite_eq_left ⟨hc, hlt⟩, ite_eq_left hc, Polynomial.coe_evalRingHom, binomPoly_eval_nat _ _ _ hlt]
    have hpos := activeSet_card_pos hT b
    congr 2; omega
  · rw [ite_eq_right (fun h => hc h.1), ite_eq_right hc, Nat.cast_zero, Polynomial.coe_evalRingHom,
        Polynomial.eval_zero]

/-- Exact degree `n` and leading coefficient `Q / n!` for `totalLosersEventualPoly`. -/
theorem totalLosersEventualPoly_degree_and_leading {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) :
    (totalLosersEventualPoly W t T).natDegree = Fintype.card V ∧
    (totalLosersEventualPoly W t T).leadingCoeff =
      (priceProd W t : ℚ) / (Nat.factorial (Fintype.card V) : ℚ) := by
  set n := Fintype.card V
  have hdeg_le : (totalLosersEventualPoly W t T).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => by
      rw [binomPoly_natDegree]; exact Finset.card_le_univ _
  have hcoeff_n : (totalLosersEventualPoly W t T).coeff n =
      (priceProd W t : ℚ) / (Nat.factorial n : ℚ) := by
    unfold totalLosersEventualPoly
    rw [show ∀ (s : Finset (Box W t T)) (f : Box W t T → Polynomial ℚ),
        (∑ b ∈ s, f b).coeff n = ∑ b ∈ s, (f b).coeff n from fun s f =>
      map_sum (Polynomial.lcoeff ℚ n) f s]
    have hterm : ∀ b : Box W t T,
        (binomPoly (harvest W t b.toConfig) (activeSet b).card).coeff n =
        if IsFullyActive b then (Nat.factorial n : ℚ)⁻¹ else 0 := by
      intro b
      by_cases hfa : IsFullyActive b
      · have hc : (activeSet b).card = n := by
          rw [(isFullyActive_iff_activeSet_univ b).mp hfa, Finset.card_univ]
        rw [ite_eq_left hfa, hc, binomPoly_coeff_top]
      · rw [ite_eq_right hfa]
        have hlt : (activeSet b).card < n :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h =>
            hfa ((isFullyActive_iff_activeSet_univ b).mpr h))
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hlt)
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter (fun b : Box W t T => IsFullyActive b)).card = priceProd W t := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_fullyActive W t T
    rw [hcnt, div_eq_mul_inv]
  have hne : (totalLosersEventualPoly W t T).coeff n ≠ 0 := by
    rw [hcoeff_n]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (priceProd_pos W t).ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hdeg_eq : (totalLosersEventualPoly W t T).natDegree = n :=
    Nat.le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨hdeg_eq, by rw [← Polynomial.coeff_natDegree, hdeg_eq, hcoeff_n]⟩

/-- Upper degree bound and coefficient at `n - 1` for `maximalLosersEventualPoly`. -/
theorem maximalLosersEventualPoly_coeff_top {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) :
    (maximalLosersEventualPoly W t T).natDegree ≤ Fintype.card V - 1 ∧
    (maximalLosersEventualPoly W t T).coeff (Fintype.card V - 1) =
      (critActiveCount W t T : ℚ) / (Nat.factorial (Fintype.card V - 1) : ℚ) := by
  set n := Fintype.card V
  have hdeg_le : (maximalLosersEventualPoly W t T).natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    split_ifs with hc
    · rw [binomPoly_natDegree]
      have := Finset.card_le_univ (activeSet b)
      omega
    · simp
  refine ⟨hdeg_le, ?_⟩
  unfold maximalLosersEventualPoly
  rw [show ∀ (s : Finset (Box W t T)) (f : Box W t T → Polynomial ℚ),
      (∑ b ∈ s, f b).coeff (n - 1) = ∑ b ∈ s, (f b).coeff (n - 1) from fun s f =>
    map_sum (Polynomial.lcoeff ℚ (n - 1)) f s]
  have hterm : ∀ b : Box W t T,
      (if IsCritical W t b.toConfig then
        binomPoly (harvest W t b.toConfig) ((activeSet b).card - 1) else 0).coeff (n - 1) =
      if IsFullyActive b ∧ IsCritical W t b.toConfig then (Nat.factorial (n - 1) : ℚ)⁻¹ else 0 := by
    intro b
    by_cases hcb : IsCritical W t b.toConfig
    · rw [ite_eq_left hcb]
      by_cases hfa : IsFullyActive b
      · have hc : (activeSet b).card = n := by
          rw [(isFullyActive_iff_activeSet_univ b).mp hfa, Finset.card_univ]
        rw [ite_eq_left ⟨hfa, hcb⟩, hc, binomPoly_coeff_top]
      · rw [ite_eq_right (fun h => hfa h.1)]
        have hlt : (activeSet b).card < n :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h =>
            hfa ((isFullyActive_iff_activeSet_univ b).mpr h))
        have hpos : 1 ≤ (activeSet b).card := activeSet_card_pos hT b
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; omega)
    · rw [ite_eq_right hcb, ite_eq_right (fun h => hcb h.2), Polynomial.coeff_zero]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcnt : (Finset.univ.filter fun b : Box W t T => IsFullyActive b ∧ IsCritical W t b.toConfig).card =
      critActiveCount W t T := by
    rw [← Fintype.card_subtype]; rfl
  rw [hcnt, div_eq_mul_inv]

/-- Exact degree `n - 1` and leading coefficient `c / (n - 1)!` for
`maximalLosersEventualPoly` given `c ≥ 1` (proved unconditionally in `SharpBounds`). -/
theorem maximalLosersEventualPoly_degree_and_leading {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (hcpos : 0 < critActiveCount W t T) :
    (maximalLosersEventualPoly W t T).natDegree = Fintype.card V - 1 ∧
    (maximalLosersEventualPoly W t T).leadingCoeff =
      (critActiveCount W t T : ℚ) / (Nat.factorial (Fintype.card V - 1) : ℚ) := by
  have ⟨hle, hcoeff⟩ := maximalLosersEventualPoly_coeff_top hT
  have hne : (maximalLosersEventualPoly W t T).coeff (Fintype.card V - 1) ≠ 0 := by
    rw [hcoeff]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hcpos.ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdeg_eq : (maximalLosersEventualPoly W t T).natDegree = Fintype.card V - 1 :=
    Nat.le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨hdeg_eq, by rw [← Polynomial.coeff_natDegree, hdeg_eq, hcoeff]⟩

/-- The leading count `c` of fully active critical bases is independent of
the choice of valid cutoffs `T`. -/
theorem critActiveCount_indep {W : WeightedGraph V} {t : V} {T₁ T₂ : V → ℕ}
    (hT₁ : ValidCutoffs W t T₁) (hT₂ : ValidCutoffs W t T₂) :
    critActiveCount W t T₁ = critActiveCount W t T₂ := by
  set P₁ := maximalLosersEventualPoly W t T₁
  set P₂ := maximalLosersEventualPoly W t T₂
  have heq_poly : P₁ = P₂ := by
    by_contra hne
    have hdiff_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    set M := max (maxBoxHarvest W t T₁) (maxBoxHarvest W t T₂)
    let rts : Finset ℚ := (Finset.range ((P₁ - P₂).natDegree + 1)).image
      fun k => ((M + 1 + k : ℕ) : ℚ)
    have hcard : rts.card = (P₁ - P₂).natDegree + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have : M + 1 + a = M + 1 + b := by exact_mod_cast h
        omega), Finset.card_range]
    have hsub : rts.val ⊆ (P₁ - P₂).roots := by
      intro x hx
      have ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      rw [← hk]
      refine (Polynomial.mem_roots hdiff_ne).mpr ?_
      rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      have hN : M < M + 1 + k := by omega
      rw [← maximalLosers_eventually_poly hT₁ (Nat.lt_of_le_of_lt (le_max_left _ _) hN),
          ← maximalLosers_eventually_poly hT₂ (Nat.lt_of_le_of_lt (le_max_right _ _) hN)]
    have hle := Multiset.card_le_card (Multiset.le_iff_subset rts.nodup |>.mpr hsub)
    have hbd := Polynomial.card_roots' (P₁ - P₂)
    change rts.card ≤ _ at hle
    omega
  have h1 : P₁.coeff (Fintype.card V - 1) =
      (critActiveCount W t T₁ : ℚ) / (Nat.factorial (Fintype.card V - 1) : ℚ) :=
    (maximalLosersEventualPoly_coeff_top hT₁).2
  have h2 : P₂.coeff (Fintype.card V - 1) =
      (critActiveCount W t T₂ : ℚ) / (Nat.factorial (Fintype.card V - 1) : ℚ) :=
    (maximalLosersEventualPoly_coeff_top hT₂).2
  rw [heq_poly] at h1
  have hfac : (Nat.factorial (Fintype.card V - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : (critActiveCount W t T₁ : ℚ) = (critActiveCount W t T₂ : ℚ) := by
    have := h1.symm.trans h2
    field_simp [hfac] at this
    exact this
  exact_mod_cast this

end PaperX3
