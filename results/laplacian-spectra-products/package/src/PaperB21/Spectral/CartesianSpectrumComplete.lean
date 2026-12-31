import PaperB21.Spectral.CartesianSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Complete Product Laplacian Spectrum and Characteristic Polynomial

Derives tensor-basis completeness, orthogonal diagonalization of the product
Laplacian, exact factorization of its characteristic polynomial and root multiset,
and identification of its least positive characteristic root from complete factor
Laplacian eigensystems alone.
-/

open Matrix Finset

set_option maxHeartbeats 1000000

namespace PaperB21.Spectral

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Complete factor Laplacian eigensystem with cardinality matching `|X|` and strictly
positive eigenvalues away from mode `0`. -/
structure CompleteFactorLaplacianEigensystem (n : ℕ) (X : Type*) [Fintype X]
    [DecidableEq X] (Γ : SimpleGraph X) [DecidableRel Γ.Adj]
    extends LaplacianEigensystem n X Γ where
  card_eq : Fintype.card X = n
  positive_nonzero : ∀ (h0 : 0 < n) (i : Fin n), i ≠ ⟨0, h0⟩ → 0 < eigs i

/-- Row matrix of factor eigenvectors. -/
def completeFactorBasisMatrix {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {Γ : SimpleGraph X} [DecidableRel Γ.Adj]
    (sys : LaplacianEigensystem n X Γ) : Matrix (Fin n) X ℝ :=
  fun i x => sys.basis i x

private theorem completeFactorBasisMatrix_mul_transpose
    {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {Γ : SimpleGraph X} [DecidableRel Γ.Adj]
    (sys : LaplacianEigensystem n X Γ) :
    completeFactorBasisMatrix sys * (completeFactorBasisMatrix sys)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, completeFactorBasisMatrix, Matrix.one_apply]
  have h := sys.orthonormal i j
  unfold innerProd dotProduct at h
  exact h

/-- Column resolution of the identity for a complete factor eigensystem. -/
theorem completeFactorBasisMatrix_transpose_mul
    {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {Γ : SimpleGraph X} [DecidableRel Γ.Adj]
    (sys : CompleteFactorLaplacianEigensystem n X Γ) :
    (completeFactorBasisMatrix sys.toLaplacianEigensystem)ᵀ *
      completeFactorBasisMatrix sys.toLaplacianEigensystem = 1 := by
  have hcard : Fintype.card (Fin n) = Fintype.card X := by
    rw [Fintype.card_fin, sys.card_eq]
  exact (Matrix.mul_eq_one_comm_of_card_eq (Fin n) X ℝ hcard).mp
    (completeFactorBasisMatrix_mul_transpose sys.toLaplacianEigensystem)

/-- Row matrix of tensor-product eigenvectors indexed by `Fin nV × Fin nW`. -/
def boxProdTensorBasisMatrix {nV nW : ℕ}
    (sysG : LaplacianEigensystem nV V G) (sysH : LaplacianEigensystem nW W H) :
    Matrix (Fin nV × Fin nW) (V × W) ℝ :=
  fun p x => tensorFun (sysG.basis p.1) (sysH.basis p.2) x

/-- Row orthonormality of the tensor-product eigenbasis matrix. -/
theorem boxProdTensorBasisMatrix_mul_transpose {nV nW : ℕ}
    (sysG : LaplacianEigensystem nV V G) (sysH : LaplacianEigensystem nW W H) :
    boxProdTensorBasisMatrix G H sysG sysH *
      (boxProdTensorBasisMatrix G H sysG sysH)ᵀ = 1 := by
  ext p q
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, boxProdTensorBasisMatrix, Matrix.one_apply]
  change innerProd (tensorFun (sysG.basis i) (sysH.basis j))
      (tensorFun (sysG.basis i') (sysH.basis j')) = _
  exact tensor_orthonormal sysG.basis sysH.basis sysG.orthonormal sysH.orthonormal i i' j j'

/-- Column resolution of the identity for the tensor-product eigenbasis matrix. -/
theorem boxProdTensorBasisMatrix_transpose_mul {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem)ᵀ *
      boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem = 1 := by
  have hcard : Fintype.card (Fin nV × Fin nW) = Fintype.card (V × W) := by
    simp [Fintype.card_prod, sysG.card_eq, sysH.card_eq]
  exact (Matrix.mul_eq_one_comm_of_card_eq (Fin nV × Fin nW) (V × W) ℝ hcard).mp
    (boxProdTensorBasisMatrix_mul_transpose G H
      sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem)

/-- Orthogonal diagonalization of the product Laplacian by the tensor modes. -/
theorem boxProd_lapMatrix_eq_tensor_spectral {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (G.boxProd H).lapMatrix ℝ =
      (boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem)ᵀ *
        diagonal (fun p : Fin nV × Fin nW => sysG.eigs p.1 + sysH.eigs p.2) *
        boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem := by
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  have h_action : (G.boxProd H).lapMatrix ℝ * Uᵀ =
      Uᵀ * diagonal (fun p : Fin nV × Fin nW => sysG.eigs p.1 + sysH.eigs p.2) := by
    ext x p
    rcases p with ⟨i, j⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, U,
      boxProdTensorBasisMatrix]
    rw [Finset.sum_eq_single (i, j)]
    · simp only [Finset.mem_univ, ite_true, mul_one]
      have he := tensor_eigenvector G H (sysG.basis i) (sysH.basis j)
        (sysG.eigs i) (sysH.eigs j) (sysG.eigen i) (sysH.eigen j)
      have hx := congrFun he x
      simp only [Matrix.mulVec, dotProduct] at hx
      simpa [mul_comm] using hx
    · intro q _ hq
      simp [hq]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ (i, j)))
  have h_res := boxProdTensorBasisMatrix_transpose_mul G H sysG sysH
  calc
    (G.boxProd H).lapMatrix ℝ = (G.boxProd H).lapMatrix ℝ * 1 := by simp
    _ = (G.boxProd H).lapMatrix ℝ * (Uᵀ * U) := by rw [h_res]
    _ = ((G.boxProd H).lapMatrix ℝ * Uᵀ) * U := by rw [Matrix.mul_assoc]
    _ = (Uᵀ * diagonal (fun p : Fin nV × Fin nW => sysG.eigs p.1 + sysH.eigs p.2)) * U := by
        rw [h_action]
    _ = Uᵀ * diagonal (fun p : Fin nV × Fin nW => sysG.eigs p.1 + sysH.eigs p.2) * U := by
        rw [Matrix.mul_assoc]

/-- Characteristic polynomial factorization of the Cartesian product Laplacian. -/
theorem boxProd_lapMatrix_charpoly {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    Matrix.charpoly ((G.boxProd H).lapMatrix ℝ) =
      ∏ p : Fin nV × Fin nW,
        (Polynomial.X - Polynomial.C (sysG.eigs p.1 + sysH.eigs p.2)) := by
  rw [boxProd_lapMatrix_eq_tensor_spectral G H sysG sysH]
  let U := boxProdTensorBasisMatrix G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  let D := diagonal (fun p : Fin nV × Fin nW => sysG.eigs p.1 + sysH.eigs p.2)
  have hrow := boxProdTensorBasisMatrix_mul_transpose G H
    sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem
  calc
    Matrix.charpoly (Uᵀ * D * U) = Matrix.charpoly (D * U * Uᵀ) := by
      rw [Matrix.mul_assoc]
      have hcard : Fintype.card (Fin nV × Fin nW) = Fintype.card (V × W) := by
        simp [Fintype.card_prod, sysG.card_eq, sysH.card_eq]
      rw [Matrix.charpoly_mul_comm_of_le Uᵀ (D * U) (Nat.le_of_eq hcard)]
      rw [hcard.symm]
      simp
    _ = Matrix.charpoly D := by rw [Matrix.mul_assoc, hrow, Matrix.mul_one]
    _ = ∏ p : Fin nV × Fin nW, (Polynomial.X - Polynomial.C (sysG.eigs p.1 + sysH.eigs p.2)) := by
      change Matrix.charpoly (diagonal (fun p : Fin nV × Fin nW =>
        sysG.eigs p.1 + sysH.eigs p.2)) = _
      exact Matrix.charpoly_diagonal _

/-- Root multiset of the product Laplacian characteristic polynomial, preserving multiplicities. -/
theorem boxProd_lapMatrix_roots {nV nW : ℕ}
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    (Matrix.charpoly ((G.boxProd H).lapMatrix ℝ)).roots =
      (Finset.univ : Finset (Fin nV × Fin nW)).val.bind
        (fun p => ({sysG.toLaplacianEigensystem.eigs p.1 +
          sysH.toLaplacianEigensystem.eigs p.2} : Multiset ℝ)) := by
  rw [boxProd_lapMatrix_charpoly G H sysG sysH]
  rw [Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C]
  · exact Finset.prod_ne_zero_iff.mpr (fun p _ => Polynomial.X_sub_C_ne_zero _)

/-- The least positive characteristic root of `(G.boxProd H).lapMatrix ℝ` equals
`min (sysG.eigs 1) (sysH.eigs 1)`. -/
theorem boxProd_charpoly_min_positive_root_eq_min {nV nW : ℕ}
    (hnV : 2 ≤ nV) (hnW : 2 ≤ nW)
    (sysG : CompleteFactorLaplacianEigensystem nV V G)
    (sysH : CompleteFactorLaplacianEigensystem nW W H) :
    let S := ((Matrix.charpoly ((G.boxProd H).lapMatrix ℝ)).roots.toFinset).filter (fun r => 0 < r)
    ∃ hS : S.Nonempty,
      S.min' hS = min (sysG.eigs ⟨1, by omega⟩) (sysH.eigs ⟨1, by omega⟩) := by
  dsimp
  let roots := (Matrix.charpoly ((G.boxProd H).lapMatrix ℝ)).roots
  let S := roots.toFinset.filter (fun r => 0 < r)
  have hnG : 0 < nV := by omega
  have hnH : 0 < nW := by omega
  have hnG1 : 1 < nV := by omega
  have hnH1 : 1 < nW := by omega
  let i0G : Fin nV := ⟨0, hnG⟩
  let i1G : Fin nV := ⟨1, hnG1⟩
  let i0H : Fin nW := ⟨0, hnH⟩
  let i1H : Fin nW := ⟨1, hnH1⟩
  have h0G : sysG.eigs i0G = 0 := sysG.zero_mode (by omega)
  have h0H : sysH.eigs i0H = 0 := sysH.zero_mode (by omega)
  have hneG : i1G ≠ ⟨0, hnG⟩ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have hneH : i1H ≠ ⟨0, hnH⟩ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have hpG : 0 < sysG.eigs i1G := sysG.positive_nonzero hnG i1G hneG
  have hpH : 0 < sysH.eigs i1H := sysH.positive_nonzero hnH i1H hneH
  have hroot_repr (r : ℝ) : r ∈ roots ↔ ∃ p : Fin nV × Fin nW,
      r = sysG.eigs p.1 + sysH.eigs p.2 := by
    dsimp [roots]
    rw [boxProd_lapMatrix_roots G H sysG sysH]
    simp [eq_comm]
  have hrootG : sysG.eigs i1G ∈ roots := by
    dsimp [roots]
    rw [boxProd_lapMatrix_roots G H sysG sysH]
    exact Multiset.mem_bind.mpr ⟨(i1G, i0H), by simp [h0H]⟩
  have hrootH : sysH.eigs i1H ∈ roots := by
    dsimp [roots]
    rw [boxProd_lapMatrix_roots G H sysG sysH]
    exact Multiset.mem_bind.mpr ⟨(i0G, i1H), by simp [h0G]⟩
  have hS_nonempty : S.Nonempty := by
    by_cases hle : sysG.eigs i1G ≤ sysH.eigs i1H
    · exact ⟨sysG.eigs i1G, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrootG, hpG⟩⟩
    · exact ⟨sysH.eigs i1H, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrootH, hpH⟩⟩
  refine ⟨hS_nonempty, le_antisymm ?_ ?_⟩
  · by_cases hle : sysG.eigs i1G ≤ sysH.eigs i1H
    · rw [min_eq_left hle]
      exact Finset.min'_le S (sysG.eigs i1G)
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrootG, hpG⟩)
    · have hgt : sysH.eigs i1H < sysG.eigs i1G := lt_of_not_ge hle
      rw [min_eq_right (le_of_lt hgt)]
      exact Finset.min'_le S (sysH.eigs i1H)
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrootH, hpH⟩)
  · apply Finset.le_min' S
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrmem, hrpos⟩
    obtain ⟨p, rfl⟩ := hroot_repr r |>.mp (Multiset.mem_toFinset.mp hrmem)
    have hpne : p ≠ (i0G, i0H) := by
      intro heq
      subst p
      simp [h0G, h0H] at hrpos
    have hbound := boxProd_lambda2_eq_min G H hnV hnW
      sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem hpG hpH
    have hle := hbound.2.1 p.1 p.2 hpne
    simpa [boxProdEigensystem, i0G, i0H, i1G, i1H] using hle

end PaperB21.Spectral
