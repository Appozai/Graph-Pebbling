import PaperB21.Spectral.CartesianDirichlet

/-!
# Tensor Eigenbasis and Algebraic Connectivity of Cartesian Products

Establishes orthonormality of tensor-product families, the pairwise-sum eigenvector
equation for `G.boxProd H`, and the minimum formula for the first positive pairwise
sum eigenvalue.
-/

open Matrix Finset

namespace PaperB21.Spectral

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Tensor product of two real-valued functions on `V` and `W`. -/
def tensorFun (f : V → ℝ) (g : W → ℝ) : V × W → ℝ :=
  fun ⟨u, w⟩ => f u * g w

/-- Standard Euclidean inner product on a finite type. -/
def innerProd {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  dotProduct f g

/-- Tensor products of orthonormal families are orthonormal on `V × W`. -/
theorem tensor_orthonormal
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (φ : I → V → ℝ) (ψ : J → W → ℝ)
    (hφ : ∀ i₁ i₂, innerProd (φ i₁) (φ i₂) = if i₁ = i₂ then 1 else 0)
    (hψ : ∀ j₁ j₂, innerProd (ψ j₁) (ψ j₂) = if j₁ = j₂ then 1 else 0)
    (i₁ i₂ : I) (j₁ j₂ : J) :
    innerProd (tensorFun (φ i₁) (ψ j₁)) (tensorFun (φ i₂) (ψ j₂)) =
      if (i₁, j₁) = (i₂, j₂) then 1 else 0 := by
  unfold innerProd dotProduct tensorFun
  rw [Fintype.sum_prod_type]
  have h_inner (u : V) :
      (∑ w : W, φ i₁ u * ψ j₁ w * (φ i₂ u * ψ j₂ w)) =
        (φ i₁ u * φ i₂ u) * ∑ w : W, ψ j₁ w * ψ j₂ w := by
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    ring
  simp_rw [h_inner, ← sum_mul]
  have hφ_val := hφ i₁ i₂
  have hψ_val := hψ j₁ j₂
  unfold innerProd dotProduct at hφ_val hψ_val
  rw [hφ_val, hψ_val]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi; subst hj
    simp
  · have hne : (i₁, j₁) ≠ (i₂, j₂) := by
      intro h; cases h; exact hj rfl
    simp [hi, hj, hne]
  · have hne : (i₁, j₁) ≠ (i₂, j₂) := by
      intro h; cases h; exact hi rfl
    simp [hi, hj, hne]
  · have hne : (i₁, j₁) ≠ (i₂, j₂) := by
      intro h; cases h; exact hi rfl
    simp [hi, hj, hne]

/-- If `L_G φ = μ φ` and `L_H ψ = ν ψ`, then `L_{G □ H} (φ ⊗ ψ) = (μ + ν) (φ ⊗ ψ)`. -/
theorem tensor_eigenvector
    (φ : V → ℝ) (ψ : W → ℝ) (μ ν : ℝ)
    (hφ : G.lapMatrix ℝ *ᵥ φ = μ • φ)
    (hψ : H.lapMatrix ℝ *ᵥ ψ = ν • ψ) :
    (G.boxProd H).lapMatrix ℝ *ᵥ (tensorFun φ ψ) = (μ + ν) • (tensorFun φ ψ) := by
  rw [boxProd_lapMatrix_real G H, add_mulVec]
  ext ⟨u, w⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h_left := kronecker_left_mulVec G (tensorFun φ ψ) u w
  have h_right := kronecker_right_mulVec H (tensorFun φ ψ) u w
  rw [h_left, h_right]
  have h_fiber_left : (fun x => tensorFun φ ψ (x, w)) = ψ w • φ := by
    ext x
    simp only [tensorFun, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h_fiber_right : (fun y => tensorFun φ ψ (u, y)) = φ u • ψ := by
    ext y
    simp only [tensorFun, Pi.smul_apply, smul_eq_mul]
  rw [h_fiber_left, h_fiber_right]
  rw [mulVec_smul, mulVec_smul, hφ, hψ]
  simp only [Pi.smul_apply, smul_eq_mul]
  dsimp [tensorFun]
  ring

/-- Orthonormal Laplacian eigensystem data for a finite simple graph `Γ`. -/
structure LaplacianEigensystem (n : ℕ) (X : Type*) [Fintype X] [DecidableEq X]
    (Γ : SimpleGraph X) [DecidableRel Γ.Adj] where
  eigs : Fin n → ℝ
  basis : Fin n → X → ℝ
  orthonormal : ∀ i j, innerProd (basis i) (basis j) = if i = j then 1 else 0
  eigen : ∀ i, Γ.lapMatrix ℝ *ᵥ (basis i) = (eigs i) • (basis i)
  sorted : ∀ i j, i ≤ j → eigs i ≤ eigs j
  zero_mode : ∀ (h0 : 0 < n), eigs ⟨0, h0⟩ = 0

/-- Pairwise sum of factor eigenvalues indexed by `Fin nV × Fin nW`. -/
def boxProdEigensystem
    {nV nW : ℕ}
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H) :
    (Fin nV × Fin nW) → ℝ :=
  fun ⟨i, j⟩ => sysG.eigs i + sysH.eigs j

/-- Each tensor product of factor eigenvectors is an eigenvector of the product Laplacian
with eigenvalue equal to the sum of the factor eigenvalues. -/
theorem boxProd_spectrum_multiset
    {nV nW : ℕ}
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H) :
    ∀ i j, (G.boxProd H).lapMatrix ℝ *ᵥ (tensorFun (sysG.basis i) (sysH.basis j)) =
      (boxProdEigensystem G H sysG sysH (i, j)) • (tensorFun (sysG.basis i) (sysH.basis j)) := by
  intro i j
  exact tensor_eigenvector G H (sysG.basis i) (sysH.basis j)
    (sysG.eigs i) (sysH.eigs j) (sysG.eigen i) (sysH.eigen j)

/-- Minimum of the nonzero pairwise-sum eigenvalues equals `min (λ₂(G)) (λ₂(H))`. -/
theorem boxProd_lambda2_eq_min
    {nV nW : ℕ} (hnV : 2 ≤ nV) (hnW : 2 ≤ nW)
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H)
    (hposG : 0 < sysG.eigs ⟨1, by omega⟩)
    (hposH : 0 < sysH.eigs ⟨1, by omega⟩) :
    boxProdEigensystem G H sysG sysH (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 ∧
    (∀ (i : Fin nV) (j : Fin nW), (i, j) ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) →
      min (sysG.eigs ⟨1, by omega⟩) (sysH.eigs ⟨1, by omega⟩) ≤
        boxProdEigensystem G H sysG sysH (i, j)) ∧
    (boxProdEigensystem G H sysG sysH (⟨1, by omega⟩, ⟨0, by omega⟩) = sysG.eigs ⟨1, by omega⟩ ∧
     boxProdEigensystem G H sysG sysH (⟨0, by omega⟩, ⟨1, by omega⟩) = sysH.eigs ⟨1, by omega⟩) := by
  have hzG : sysG.eigs ⟨0, by omega⟩ = 0 := sysG.zero_mode (by omega)
  have hzH : sysH.eigs ⟨0, by omega⟩ = 0 := sysH.zero_mode (by omega)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [boxProdEigensystem]
    rw [hzG, hzH, add_zero]
  · intro i j h_ne
    dsimp [boxProdEigensystem]
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      have hj_ne : j ≠ ⟨0, by omega⟩ := fun hj => h_ne (Prod.ext rfl hj)
      have hj_ge : ⟨1, by omega⟩ ≤ j := by
        obtain ⟨j_val, hj_lt⟩ := j
        change 1 ≤ j_val
        by_contra h_lt
        have : j_val = 0 := by omega
        apply hj_ne
        ext
        exact this
      have hj_eig := sysH.sorted ⟨1, by omega⟩ j hj_ge
      rw [hzG, zero_add]
      exact le_trans (min_le_right _ _) hj_eig
    · by_cases hj : j = ⟨0, by omega⟩
      · subst hj
        have hi_ge : ⟨1, by omega⟩ ≤ i := by
          obtain ⟨i_val, hi_lt⟩ := i
          change 1 ≤ i_val
          by_contra h_lt
          have : i_val = 0 := by omega
          apply hi
          ext
          exact this
        have hi_eig := sysG.sorted ⟨1, by omega⟩ i hi_ge
        rw [hzH, add_zero]
        exact le_trans (min_le_left _ _) hi_eig
      · have hi_ge : ⟨1, by omega⟩ ≤ i := by
          obtain ⟨i_val, hi_lt⟩ := i
          change 1 ≤ i_val
          by_contra h_lt
          have : i_val = 0 := by omega
          apply hi
          ext
          exact this
        have hj_ge : ⟨1, by omega⟩ ≤ j := by
          obtain ⟨j_val, hj_lt⟩ := j
          change 1 ≤ j_val
          by_contra h_lt
          have : j_val = 0 := by omega
          apply hj
          ext
          exact this
        have hi_eig := sysG.sorted ⟨1, by omega⟩ i hi_ge
        have hj_eig := sysH.sorted ⟨1, by omega⟩ j hj_ge
        have h1 : min (sysG.eigs ⟨1, by omega⟩) (sysH.eigs ⟨1, by omega⟩) ≤ sysG.eigs i :=
          le_trans (min_le_left _ _) hi_eig
        have h2 : 0 ≤ sysH.eigs j := le_trans (le_of_lt hposH) hj_eig
        linarith
  · dsimp [boxProdEigensystem]
    rw [hzG, hzH]
    simp only [add_zero, zero_add, and_self]

end PaperB21.Spectral
