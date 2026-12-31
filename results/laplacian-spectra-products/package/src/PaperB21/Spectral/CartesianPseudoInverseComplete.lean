import PaperB21.Spectral.CartesianPseudoInverse
import PaperB21.Spectral.CartesianSpectrumComplete
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp

/-!
# Moore–Penrose Equations for the Cartesian Product Laplacian Pseudoinverse

Identifies the tensor-sum pseudoinverse with `Uᵀ D⁺ U` using only complete factor
Laplacian eigensystems and proves all four Moore–Penrose equations directly for
`(G.boxProd H).lapMatrix ℝ`.
-/

open Matrix Finset

namespace PaperB21.Spectral

noncomputable section

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Spectral pseudoinverse `Uᵀ D⁺ U` of `(G.boxProd H).lapMatrix ℝ` built from factor systems. -/
def boxProdLaplacianPseudoInverseComplete {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    Matrix (V × W) (V × W) ℝ :=
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  Uᵀ * diagonal (fun p : Fin nV × Fin nW =>
    pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2)) * U

/-- First Moore–Penrose equation for the product spectral pseudoinverse. -/
theorem boxProd_lapMatrix_mul_pseudoInverse_complete {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (G.boxProd H).lapMatrix ℝ * boxProdLaplacianPseudoInverseComplete G H sysG sysH *
      (G.boxProd H).lapMatrix ℝ = (G.boxProd H).lapMatrix ℝ := by
  rw [boxProd_lapMatrix_eq_tensor_spectral G H sysG sysH]
  unfold boxProdLaplacianPseudoInverseComplete
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  let d : Fin nV × Fin nW → ℝ := fun p => sysG.eigs p.1 + sysH.eigs p.2
  have hUU : U * Uᵀ = 1 := boxProdTensorBasisMatrix_mul_transpose G H
    sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  change Uᵀ * diagonal d * U * (Uᵀ * diagonal (fun p => pseudoinv_eig (d p)) * U) *
    (Uᵀ * diagonal d * U) = Uᵀ * diagonal d * U
  have h_mid1 : U * (Uᵀ * (diagonal (fun p => pseudoinv_eig (d p)) *
      (U * (Uᵀ * (diagonal d * U))))) =
      (diagonal (fun p => pseudoinv_eig (d p)) * diagonal d) * U := by
    rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [h_mid1]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  have h_diag : (fun p => d p * pseudoinv_eig (d p) * d p) = d := by
    ext p
    exact mul_pseudoinv_eig_mul (d p)
  rw [h_diag]

/-- Second Moore–Penrose equation for the product spectral pseudoinverse. -/
theorem boxProd_pseudoInverse_mul_lapMatrix_mul_pseudoInverse_complete {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    boxProdLaplacianPseudoInverseComplete G H sysG sysH * (G.boxProd H).lapMatrix ℝ *
      boxProdLaplacianPseudoInverseComplete G H sysG sysH =
      boxProdLaplacianPseudoInverseComplete G H sysG sysH := by
  rw [boxProd_lapMatrix_eq_tensor_spectral G H sysG sysH]
  unfold boxProdLaplacianPseudoInverseComplete
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  let d : Fin nV × Fin nW → ℝ := fun p => sysG.eigs p.1 + sysH.eigs p.2
  have hUU : U * Uᵀ = 1 := boxProdTensorBasisMatrix_mul_transpose G H
    sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  change Uᵀ * diagonal (fun p => pseudoinv_eig (d p)) * U *
    (Uᵀ * diagonal d * U) *
    (Uᵀ * diagonal (fun p => pseudoinv_eig (d p)) * U) = _
  have h_mid : U * (Uᵀ * (diagonal d *
      (U * (Uᵀ * (diagonal (fun p => pseudoinv_eig (d p)) * U))))) =
      (diagonal d * diagonal (fun p => pseudoinv_eig (d p))) * U := by
    rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [h_mid]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  have hd : (fun p => pseudoinv_eig (d p) * d p * pseudoinv_eig (d p)) =
      (fun p => pseudoinv_eig (d p)) := by
    ext p
    exact pseudoinv_eig_mul_pseudoinv_eig (d p)
  rw [hd]

private theorem transpose_diagonal_self_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) : (diagonal d)ᵀ = diagonal d := by
  ext i j
  simp only [transpose_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Third Moore–Penrose equation: `(L L⁺)ᵀ = L L⁺` on the product. -/
theorem boxProd_lapMatrix_mul_pseudoInverse_transpose_complete {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    ((G.boxProd H).lapMatrix ℝ * boxProdLaplacianPseudoInverseComplete G H sysG sysH)ᵀ =
      (G.boxProd H).lapMatrix ℝ * boxProdLaplacianPseudoInverseComplete G H sysG sysH := by
  rw [boxProd_lapMatrix_eq_tensor_spectral G H sysG sysH]
  unfold boxProdLaplacianPseudoInverseComplete
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  let d : Fin nV × Fin nW → ℝ := fun p => sysG.eigs p.1 + sysH.eigs p.2
  have hUU : U * Uᵀ = 1 := boxProdTensorBasisMatrix_mul_transpose G H
    sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  have hp : Uᵀ * diagonal d * U * (Uᵀ * diagonal (fun p => pseudoinv_eig (d p)) * U) =
      Uᵀ * (diagonal d * diagonal (fun p => pseudoinv_eig (d p))) * U := by
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
  rw [hp, diagonal_mul_diagonal]
  apply sandwich_transpose
  exact transpose_diagonal_self_prod _

/-- Fourth Moore–Penrose equation: `(L⁺ L)ᵀ = L⁺ L` on the product. -/
theorem boxProd_pseudoInverse_mul_lapMatrix_transpose_complete {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (boxProdLaplacianPseudoInverseComplete G H sysG sysH * (G.boxProd H).lapMatrix ℝ)ᵀ =
      boxProdLaplacianPseudoInverseComplete G H sysG sysH * (G.boxProd H).lapMatrix ℝ := by
  rw [boxProd_lapMatrix_eq_tensor_spectral G H sysG sysH]
  unfold boxProdLaplacianPseudoInverseComplete
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  let d : Fin nV × Fin nW → ℝ := fun p => sysG.eigs p.1 + sysH.eigs p.2
  have hUU : U * Uᵀ = 1 := boxProdTensorBasisMatrix_mul_transpose G H
    sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  have hp : Uᵀ * diagonal (fun p => pseudoinv_eig (d p)) * U * (Uᵀ * diagonal d * U) =
      Uᵀ * (diagonal (fun p => pseudoinv_eig (d p)) * diagonal d) * U := by
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
  rw [hp, diagonal_mul_diagonal]
  apply sandwich_transpose
  exact transpose_diagonal_self_prod _

/-- Equivalence between the tensor-sum and spectral-matrix definitions of the product pseudoinverse. -/
theorem boxProdLaplacianPseudoInverse_eq_actual_complete {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem =
      boxProdLaplacianPseudoInverseComplete G H sysG sysH := by
  ext x y
  rw [boxProdLaplacianPseudoInverse, boxProdLaplacianPseudoInverseComplete]
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  have h_assoc : Uᵀ * diagonal (fun p : Fin nV × Fin nW =>
      pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2)) * U =
      (Uᵀ * diagonal (fun p : Fin nV × Fin nW =>
      pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2))) * U := rfl
  rw [h_assoc, Matrix.mul_apply]
  have h_left (p : Fin nV × Fin nW) :
      ((Uᵀ * diagonal (fun p : Fin nV × Fin nW =>
        pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2))) x p) =
        U p x * pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2) := by
    rw [mul_diagonal]
    rfl
  simp_rw [h_left]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    U, boxProdTensorBasisMatrix]
  apply sum_congr rfl
  intro p _
  simp only [tensorFun]
  ring

/-- Moore–Penrose equation 1 transferred to the tensor-sum operator. -/
theorem boxProd_tensorPseudoInverse_moorePenrose_one {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (G.boxProd H).lapMatrix ℝ *
      boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem *
      (G.boxProd H).lapMatrix ℝ = (G.boxProd H).lapMatrix ℝ := by
  rw [boxProdLaplacianPseudoInverse_eq_actual_complete G H sysG sysH]
  exact boxProd_lapMatrix_mul_pseudoInverse_complete G H sysG sysH

/-- Moore–Penrose equation 2 transferred to the tensor-sum operator. -/
theorem boxProd_tensorPseudoInverse_moorePenrose_two {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem *
      (G.boxProd H).lapMatrix ℝ *
      boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem =
      boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem := by
  rw [boxProdLaplacianPseudoInverse_eq_actual_complete G H sysG sysH]
  exact boxProd_pseudoInverse_mul_lapMatrix_mul_pseudoInverse_complete G H sysG sysH

/-- Moore–Penrose equation 3 transferred to the tensor-sum operator. -/
theorem boxProd_tensorPseudoInverse_moorePenrose_three {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    ((G.boxProd H).lapMatrix ℝ *
      boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem)ᵀ =
      (G.boxProd H).lapMatrix ℝ *
      boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem := by
  rw [boxProdLaplacianPseudoInverse_eq_actual_complete G H sysG sysH]
  exact boxProd_lapMatrix_mul_pseudoInverse_transpose_complete G H sysG sysH

/-- Moore–Penrose equation 4 transferred to the tensor-sum operator. -/
theorem boxProd_tensorPseudoInverse_moorePenrose_four {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem *
      (G.boxProd H).lapMatrix ℝ)ᵀ =
      boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem *
      (G.boxProd H).lapMatrix ℝ := by
  rw [boxProdLaplacianPseudoInverse_eq_actual_complete G H sysG sysH]
  exact boxProd_pseudoInverse_mul_lapMatrix_transpose_complete G H sysG sysH

end

end PaperB21.Spectral
