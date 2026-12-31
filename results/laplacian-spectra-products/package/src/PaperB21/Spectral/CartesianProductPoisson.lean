import PaperB21.Spectral.CartesianPseudoInverseComplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Zero-Mean Projector and Poisson Equations on Cartesian Products

Derives the constant zero mode from the graph Laplacian and strict positivity of
nonzero modes, establishes the two-sided zero-mean projector identities for the
product Laplacian and its pseudoinverse, and proves existence and uniqueness of
zero-mean Poisson solutions (including the canonical dipole source-sink current).
-/

open Finset Matrix

namespace PaperB21.Spectral

noncomputable section

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The unique zero mode of a complete factor system satisfies `φ₀(x) φ₀(y) = 1 / |X|`. -/
theorem completeFactor_zero_mode_outer
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {Γ : SimpleGraph X} [DecidableRel Γ.Adj]
    {n : ℕ} (sys : CompleteFactorLaplacianEigensystem n X Γ)
    (hn : 0 < n) (x y : X) :
    sys.basis ⟨0, hn⟩ x * sys.basis ⟨0, hn⟩ y = 1 / (Fintype.card X : ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let U : Matrix (Fin n) X ℝ := completeFactorBasisMatrix sys.toLaplacianEigensystem
  have hU : Uᵀ * U = 1 := completeFactorBasisMatrix_transpose_mul sys
  have hL1 : Γ.lapMatrix ℝ *ᵥ (1 : X → ℝ) = 0 :=
    SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ Γ
  have hLs : (Γ.lapMatrix ℝ)ᵀ = Γ.lapMatrix ℝ :=
    (Γ.isSymm_lapMatrix ℝ).eq
  have hsumL (i : Fin n) :
      ∑ x : X, (Γ.lapMatrix ℝ *ᵥ sys.basis i) x = 0 := by
    have hdot : dotProduct (1 : X → ℝ) ((Γ.lapMatrix ℝ) *ᵥ sys.basis i) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLs, hL1]
      simp
    simpa [dotProduct] using hdot
  have hsum_eig (i : Fin n) :
      ∑ x : X, (Γ.lapMatrix ℝ *ᵥ sys.basis i) x =
        sys.eigs i * ∑ x : X, sys.basis i x := by
    rw [sys.eigen i]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
  have hmode_sum (i : Fin n) (hi : i ≠ i₀) : ∑ x : X, sys.basis i x = 0 := by
    have hp := sys.positive_nonzero hn i hi
    have h := hsum_eig i
    rw [hsumL i] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hp)
  have hconstant_expansion (z : X) :
      ∑ i : Fin n, sys.basis i z * (∑ y : X, sys.basis i y) = 1 := by
    have hvec : Uᵀ *ᵥ (U *ᵥ (1 : X → ℝ)) = (1 : X → ℝ) := by
      have hvec' : (Uᵀ * U) *ᵥ (1 : X → ℝ) = (1 : X → ℝ) := by
        rw [hU, Matrix.one_mulVec]
      simpa only [← Matrix.mulVec_mulVec] using hvec'
    have hz := congrFun hvec z
    simpa [U, completeFactorBasisMatrix, Matrix.mulVec, dotProduct] using hz
  have hsum0 : (∑ y : X, sys.basis i₀ y) ≠ 0 := by
    intro hs
    have hx := hconstant_expansion x
    rw [Finset.sum_eq_single i₀] at hx
    · simp [hs] at hx
    · intro i _ hne
      rw [hmode_sum i hne, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₀))
  have hprod_eq (z : X) : sys.basis i₀ z * (∑ y : X, sys.basis i₀ y) = 1 := by
    have hx := hconstant_expansion z
    rw [Finset.sum_eq_single i₀] at hx
    · exact hx
    · intro i _ hne
      rw [hmode_sum i hne, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₀))
  have hconst_all (z : X) : sys.basis i₀ z = sys.basis i₀ x := by
    have hzx : sys.basis i₀ z * (∑ v : X, sys.basis i₀ v) =
        sys.basis i₀ x * (∑ v : X, sys.basis i₀ v) := by
      rw [hprod_eq z, hprod_eq x]
    exact mul_right_cancel₀ hsum0 hzx
  have hnorm := sys.orthonormal i₀ i₀
  simp only [ite_true] at hnorm
  unfold innerProd dotProduct at hnorm
  have hnorm' : (Fintype.card X : ℝ) * sys.basis i₀ x ^ 2 = 1 := by
    have hterm (z : X) : sys.basis i₀ z * sys.basis i₀ z = sys.basis i₀ x ^ 2 := by
      rw [hconst_all z]
      ring
    calc
      (Fintype.card X : ℝ) * sys.basis i₀ x ^ 2 = ∑ z : X, sys.basis i₀ z * sys.basis i₀ z := by
        simp_rw [hterm]
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := hnorm
  rw [hconst_all y]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty X›).ne'
  have hsq : sys.basis i₀ x ^ 2 = 1 / (Fintype.card X : ℝ) := by
    apply (eq_div_iff hcard).2
    nlinarith [hnorm']
  nlinarith [hsq]

/-- Every positive factor mode has zero sum. -/
theorem completeFactor_positive_mode_sum_zero
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {Γ : SimpleGraph X} [DecidableRel Γ.Adj]
    {n : ℕ} (sys : CompleteFactorLaplacianEigensystem n X Γ)
    (hn : 0 < n) (i : Fin n) (hi : i ≠ ⟨0, hn⟩) :
    ∑ x : X, sys.basis i x = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let x₀ : X := Classical.choice ‹Nonempty X›
  have houter_x (x : X) : sys.basis i₀ x * sys.basis i₀ x₀ =
      1 / (Fintype.card X : ℝ) := completeFactor_zero_mode_outer sys hn x x₀
  have houter_0 : sys.basis i₀ x₀ * sys.basis i₀ x₀ =
      1 / (Fintype.card X : ℝ) := completeFactor_zero_mode_outer sys hn x₀ x₀
  have hc : sys.basis i₀ x₀ ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at houter_0
    have hcard : (Fintype.card X : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty X›).ne'
    have hne : (1 / (Fintype.card X : ℝ)) ≠ 0 := one_div_ne_zero hcard
    exact hne houter_0.symm
  have hconst (x : X) : sys.basis i₀ x = sys.basis i₀ x₀ :=
    mul_right_cancel₀ hc (houter_x x |>.trans houter_0.symm)
  have horth := sys.orthonormal i₀ i
  have hne : i₀ ≠ i := fun heq => hi heq.symm
  rw [if_neg hne] at horth
  unfold innerProd dotProduct at horth
  simp_rw [hconst] at horth
  rw [← Finset.mul_sum] at horth
  exact (mul_eq_zero.mp horth).resolve_left hc

private theorem boxProd_lapMatrix_mul_pseudoInverse_eq_spectralDiagonal
    {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (G.boxProd H).lapMatrix ℝ * boxProdLaplacianPseudoInverseComplete G H sysG sysH =
      (boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem
          sysH.toLaplacianEigensystem)ᵀ *
        diagonal (fun p : Fin nV × Fin nW =>
          (sysG.eigs p.1 + sysH.eigs p.2) *
            pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2)) *
        boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem
          sysH.toLaplacianEigensystem := by
  rw [boxProd_lapMatrix_eq_tensor_spectral G H sysG sysH]
  unfold boxProdLaplacianPseudoInverseComplete
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem
    sysH.toLaplacianEigensystem
  let d : Fin nV × Fin nW → ℝ := fun p => sysG.eigs p.1 + sysH.eigs p.2
  have hUU : U * Uᵀ = 1 := boxProdTensorBasisMatrix_mul_transpose G H
    sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  change Uᵀ * diagonal d * U * (Uᵀ * diagonal (fun p => pseudoinv_eig (d p)) * U) = _
  have hmid : Uᵀ * diagonal d * U * (Uᵀ * diagonal (fun p => pseudoinv_eig (d p)) * U) =
      Uᵀ * (diagonal d * diagonal (fun p => pseudoinv_eig (d p))) * U := by
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
  rw [hmid, Matrix.diagonal_mul_diagonal]

private theorem tensor_mode_sum
    {nV nW : ℕ}
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H)
    (i : Fin nV) (j : Fin nW) :
    ∑ x : V × W, tensorFun (sysG.basis i) (sysH.basis j) x =
      (∑ v : V, sysG.basis i v) * (∑ w : W, sysH.basis j w) := by
  calc
    ∑ x : V × W, tensorFun (sysG.basis i) (sysH.basis j) x =
        ∑ v : V, ∑ w : W, sysG.basis i v * sysH.basis j w := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ v : V, sysG.basis i v * (∑ w : W, sysH.basis j w) := by
      congr 1
      funext v
      rw [Finset.mul_sum]
    _ = (∑ v : V, sysG.basis i v) * (∑ w : W, sysH.basis j w) := by
      rw [Finset.sum_mul]

/-- Left projection identity `L_{G □ H} L_{G □ H}⁺ = I - (1 / |V × W|) 1 1ᵀ`. -/
theorem boxProd_lapMatrix_mul_pseudoInverse_eq_zeroMeanProjector
    [Nonempty V] [Nonempty W] {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (G.boxProd H).lapMatrix ℝ * boxProdLaplacianPseudoInverseComplete G H sysG sysH =
      1 - (1 / (Fintype.card (V × W) : ℝ)) •
        vecMulVec (1 : V × W → ℝ) (1 : V × W → ℝ) := by
  have hnV : 0 < nV := by
    have hp := Fintype.card_pos_iff.mpr ‹Nonempty V›
    rw [sysG.card_eq] at hp
    exact hp
  have hnW : 0 < nW := by
    have hp := Fintype.card_pos_iff.mpr ‹Nonempty W›
    rw [sysH.card_eq] at hp
    exact hp
  let i₀ : Fin nV := ⟨0, hnV⟩
  let j₀ : Fin nW := ⟨0, hnW⟩
  let p₀ : Fin nV × Fin nW := (i₀, j₀)
  let U : Matrix (Fin nV × Fin nW) (V × W) ℝ :=
    boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  let d : Fin nV × Fin nW → ℝ := fun p => sysG.eigs p.1 + sysH.eigs p.2
  have hG0 : sysG.eigs i₀ = 0 := sysG.zero_mode hnV
  have hH0 : sysH.eigs j₀ = 0 := sysH.zero_mode hnW
  have hU : Uᵀ * U = 1 := boxProdTensorBasisMatrix_transpose_mul G H sysG sysH
  have hpositive (p : Fin nV × Fin nW) (hp : p ≠ p₀) : 0 < d p := by
    rcases p with ⟨i, j⟩
    by_cases hi : i = i₀
    · subst i
      have hj : j ≠ j₀ := by
        intro hj
        apply hp
        exact Prod.ext rfl hj
      change 0 < sysG.eigs i₀ + sysH.eigs j
      rw [hG0]
      simpa using sysH.positive_nonzero hnW j hj
    · have hnonneg : 0 ≤ sysH.eigs j := by
        by_cases hj : j = j₀
        · subst j
          rw [hH0]
        · exact le_of_lt (sysH.positive_nonzero hnW j hj)
      change 0 < sysG.eigs i + sysH.eigs j
      exact add_pos_of_pos_of_nonneg (sysG.positive_nonzero hnV i hi) hnonneg
  have hcoeff (p : Fin nV × Fin nW) :
      d p * pseudoinv_eig (d p) = if p = p₀ then 0 else 1 := by
    by_cases hp : p = p₀
    · subst p
      simp [d, p₀, i₀, j₀, hG0, hH0]
    · have hpos := hpositive p hp
      have hne : d p ≠ 0 := ne_of_gt hpos
      rw [pseudoinv_eig_of_ne_zero hne]
      simp [hp, mul_inv_cancel₀ hne]
  have hdiag : diagonal (fun p => d p * pseudoinv_eig (d p)) =
      diagonal (fun p => if p = p₀ then 0 else 1) := by
    ext p q
    by_cases hpq : p = q
    · subst q
      simp [hcoeff]
    · simp [hpq]
  have houter (x y : V × W) : U p₀ x * U p₀ y =
      1 / (Fintype.card (V × W) : ℝ) := by
    rcases x with ⟨xV, xW⟩
    rcases y with ⟨yV, yW⟩
    change (sysG.basis i₀ xV * sysH.basis j₀ xW) *
      (sysG.basis i₀ yV * sysH.basis j₀ yW) = _
    have hGV := completeFactor_zero_mode_outer sysG hnV xV yV
    have hHW := completeFactor_zero_mode_outer sysH hnW xW yW
    calc
      (sysG.basis i₀ xV * sysH.basis j₀ xW) *
          (sysG.basis i₀ yV * sysH.basis j₀ yW) =
        (sysG.basis i₀ xV * sysG.basis i₀ yV) *
          (sysH.basis j₀ xW * sysH.basis j₀ yW) := by ring
      _ = (1 / (Fintype.card V : ℝ)) * (1 / (Fintype.card W : ℝ)) := by
        rw [hGV, hHW]
      _ = 1 / (Fintype.card (V × W) : ℝ) := by
        rw [Fintype.card_prod]
        push_cast
        field_simp
  have hzeroDiagonal : Uᵀ * diagonal (fun p => if p = p₀ then (1 : ℝ) else 0) * U =
      (1 / (Fintype.card (V × W) : ℝ)) •
        vecMulVec (1 : V × W → ℝ) (1 : V × W → ℝ) := by
    ext x y
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, houter]
  have hdiagProj : diagonal (fun p => if p = p₀ then (0 : ℝ) else 1) =
      1 - diagonal (fun p => if p = p₀ then (1 : ℝ) else 0) := by
    ext p q
    by_cases hpq : p = q
    · subst q
      by_cases hp : p = p₀ <;> simp [hp]
    · simp [hpq]
  have hproj : Uᵀ * diagonal (fun p => if p = p₀ then (0 : ℝ) else 1) * U =
      1 - (1 / (Fintype.card (V × W) : ℝ)) •
        vecMulVec (1 : V × W → ℝ) (1 : V × W → ℝ) := by
    calc
      Uᵀ * diagonal (fun p => if p = p₀ then (0 : ℝ) else 1) * U =
          Uᵀ * (1 - diagonal (fun p => if p = p₀ then (1 : ℝ) else 0)) * U := by
        rw [hdiagProj]
      _ = Uᵀ * U - Uᵀ * diagonal (fun p => if p = p₀ then (1 : ℝ) else 0) * U := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hU, hzeroDiagonal]
  calc
    (G.boxProd H).lapMatrix ℝ * boxProdLaplacianPseudoInverseComplete G H sysG sysH =
        Uᵀ * diagonal (fun p => d p * pseudoinv_eig (d p)) * U := by
      exact boxProd_lapMatrix_mul_pseudoInverse_eq_spectralDiagonal G H sysG sysH
    _ = Uᵀ * diagonal (fun p => if p = p₀ then (0 : ℝ) else 1) * U := by
      rw [hdiag]
    _ = _ := hproj

private theorem diagonal_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) : (diagonal d)ᵀ = diagonal d := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.transpose_apply, Matrix.diagonal_apply]
  · simp [Matrix.transpose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]

/-- Symmetry of the product Laplacian pseudoinverse. -/
theorem boxProdLaplacianPseudoInverseComplete_transpose
    {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (boxProdLaplacianPseudoInverseComplete G H sysG sysH)ᵀ =
      boxProdLaplacianPseudoInverseComplete G H sysG sysH := by
  unfold boxProdLaplacianPseudoInverseComplete
  exact sandwich_transpose _ (diagonal_transpose_self _) _

/-- The product Laplacian pseudoinverse annihilates the constant vector `1`. -/
theorem boxProdLaplacianPseudoInverseComplete_mulVec_one_eq_zero
    [Nonempty V] [Nonempty W] {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ
      (1 : V × W → ℝ) = 0 := by
  have hnV : 0 < nV := by
    have hp := Fintype.card_pos_iff.mpr ‹Nonempty V›
    rw [sysG.card_eq] at hp
    exact hp
  have hnW : 0 < nW := by
    have hp := Fintype.card_pos_iff.mpr ‹Nonempty W›
    rw [sysH.card_eq] at hp
    exact hp
  let i₀ : Fin nV := ⟨0, hnV⟩
  let j₀ : Fin nW := ⟨0, hnW⟩
  let p₀ : Fin nV × Fin nW := (i₀, j₀)
  let U : Matrix (Fin nV × Fin nW) (V × W) ℝ :=
    boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  let d : Fin nV × Fin nW → ℝ := fun p => sysG.eigs p.1 + sysH.eigs p.2
  have hG0 : sysG.eigs i₀ = 0 := sysG.zero_mode hnV
  have hH0 : sysH.eigs j₀ = 0 := sysH.zero_mode hnW
  have hzeroMode (p : Fin nV × Fin nW) (hp : p ≠ p₀) :
      (U *ᵥ (1 : V × W → ℝ)) p = 0 := by
    rcases p with ⟨i, j⟩
    simp only [U, boxProdTensorBasisMatrix, Matrix.mulVec, dotProduct]
    simp only [Pi.one_apply, mul_one]
    change ∑ x : V × W,
      tensorFun (sysG.basis i) (sysH.basis j) x = 0
    rw [tensor_mode_sum]
    by_cases hi : i = i₀
    · have hj : j ≠ j₀ := by
        intro hj
        apply hp
        exact Prod.ext hi hj
      rw [completeFactor_positive_mode_sum_zero sysH hnW j hj]
      simp
    · rw [completeFactor_positive_mode_sum_zero sysG hnV i hi]
      simp
  have hzero : pseudoinv_eig (d p₀) = 0 := by
    simp [d, p₀, i₀, j₀, hG0, hH0]
  have hkill : diagonal (fun p => pseudoinv_eig (d p)) *ᵥ
      (U *ᵥ (1 : V × W → ℝ)) = 0 := by
    ext p
    by_cases hp : p = p₀
    · subst p
      simp [Matrix.mulVec_diagonal, hzero]
    · rw [Matrix.mulVec_diagonal, hzeroMode p hp]
      simp
  unfold boxProdLaplacianPseudoInverseComplete
  change (Uᵀ * diagonal (fun p => pseudoinv_eig (d p)) * U) *ᵥ
    (1 : V × W → ℝ) = 0
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hkill]
  simp

/-- Right projection identity `L_{G □ H}⁺ L_{G □ H} = I - (1 / |V × W|) 1 1ᵀ`. -/
theorem boxProd_pseudoInverseComplete_mul_lapMatrix_eq_zeroMeanProjector
    [Nonempty V] [Nonempty W] {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    boxProdLaplacianPseudoInverseComplete G H sysG sysH * (G.boxProd H).lapMatrix ℝ =
      1 - (1 / (Fintype.card (V × W) : ℝ)) •
        vecMulVec (1 : V × W → ℝ) (1 : V × W → ℝ) := by
  have hQ := boxProdLaplacianPseudoInverseComplete_transpose G H sysG sysH
  have hL : ((G.boxProd H).lapMatrix ℝ)ᵀ = (G.boxProd H).lapMatrix ℝ :=
    ((G.boxProd H).isSymm_lapMatrix ℝ).eq
  calc
    boxProdLaplacianPseudoInverseComplete G H sysG sysH * (G.boxProd H).lapMatrix ℝ =
        ((G.boxProd H).lapMatrix ℝ *
          boxProdLaplacianPseudoInverseComplete G H sysG sysH)ᵀ := by
      rw [Matrix.transpose_mul, hQ, hL]
    _ = _ := by
      rw [boxProd_lapMatrix_mul_pseudoInverse_eq_zeroMeanProjector G H sysG sysH]
      ext x y
      simp [Matrix.transpose_apply, Matrix.one_apply, Matrix.sub_apply,
        Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, eq_comm]

private theorem zeroMeanProjector_mulVec_eq_self
    (b : V × W → ℝ) (hb : ∑ x : V × W, b x = 0) :
    (1 - (1 / (Fintype.card (V × W) : ℝ)) •
      vecMulVec (1 : V × W → ℝ) (1 : V × W → ℝ)) *ᵥ b = b := by
  have hmean : dotProduct (1 : V × W → ℝ) b = 0 := by
    simpa [dotProduct] using hb
  have hJ : vecMulVec (1 : V × W → ℝ) (1 : V × W → ℝ) *ᵥ b = 0 := by
    rw [Matrix.vecMulVec_mulVec]
    rw [hmean]
    simp
  ext x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hJ]
  simp

/-- The product pseudoinverse maps every vector to a zero-mean potential. -/
theorem boxProd_pseudoInverseComplete_mulVec_zero_sum
    [Nonempty V] [Nonempty W] {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H)
    (b : V × W → ℝ) :
    ∑ x : V × W,
      (boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b) x = 0 := by
  have hQ := boxProdLaplacianPseudoInverseComplete_transpose G H sysG sysH
  have hQone := boxProdLaplacianPseudoInverseComplete_mulVec_one_eq_zero G H sysG sysH
  have hdot : dotProduct (1 : V × W → ℝ)
      (boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b) =
      dotProduct ((boxProdLaplacianPseudoInverseComplete G H sysG sysH)ᵀ *ᵥ
        (1 : V × W → ℝ)) b := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hQ, hQone] at hdot
  simp only [dotProduct] at hdot
  simp at hdot
  simpa [dotProduct] using hdot

/-- Existence of a zero-mean solution to `L_{G □ H} φ = b` for any zero-sum `b`. -/
theorem boxProd_zeroMean_poisson_solution
    [Nonempty V] [Nonempty W] {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H)
    (b : V × W → ℝ) (hb : ∑ x : V × W, b x = 0) :
    (G.boxProd H).lapMatrix ℝ *ᵥ
        (boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b) = b ∧
      ∑ x : V × W,
        (boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b) x = 0 := by
  constructor
  · rw [Matrix.mulVec_mulVec,
      boxProd_lapMatrix_mul_pseudoInverse_eq_zeroMeanProjector G H sysG sysH]
    exact zeroMeanProjector_mulVec_eq_self b hb
  · exact boxProd_pseudoInverseComplete_mulVec_zero_sum G H sysG sysH b

/-- Uniqueness of the zero-mean solution to `L_{G □ H} φ = b`. -/
theorem boxProd_zeroMean_poisson_unique
    [Nonempty V] [Nonempty W] {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H)
    (b potential : V × W → ℝ)
    (hsolve : (G.boxProd H).lapMatrix ℝ *ᵥ potential = b)
    (hmean : ∑ x : V × W, potential x = 0) :
    boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b = potential := by
  rw [← hsolve, Matrix.mulVec_mulVec,
    boxProd_pseudoInverseComplete_mul_lapMatrix_eq_zeroMeanProjector G H sysG sysH]
  exact zeroMeanProjector_mulVec_eq_self potential hmean

/-- Zero-mean potential for the canonical unit dipole current `δ_s - δ_t` on `G □ H`. -/
theorem boxProd_source_sink_zeroMean_potential
    [Nonempty V] [Nonempty W] {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H)
    (s t : V × W) :
    let b : V × W → ℝ := fun x => (if x = s then 1 else 0) - (if x = t then 1 else 0)
    (G.boxProd H).lapMatrix ℝ *ᵥ
        (boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b) = b ∧
      ∑ x : V × W,
        (boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b) x = 0 := by
  let b : V × W → ℝ := fun z => (if z = s then 1 else 0) - (if z = t then 1 else 0)
  change (G.boxProd H).lapMatrix ℝ *ᵥ
      (boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b) = b ∧
    ∑ x : V × W, (boxProdLaplacianPseudoInverseComplete G H sysG sysH *ᵥ b) x = 0
  have hb : (∑ z : V × W, b z) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp [b, Finset.sum_ite_eq']
  exact boxProd_zeroMean_poisson_solution G H sysG sysH b hb

end

end PaperB21.Spectral
