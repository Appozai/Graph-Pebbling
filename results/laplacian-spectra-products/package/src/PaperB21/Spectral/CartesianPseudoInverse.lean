import PaperB21.Spectral.LaplacianPseudoInverse
import PaperB21.Spectral.CartesianSpectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option linter.unusedSectionVars false

/-!
# Cartesian Product Laplacian Pseudoinverse Formula

Expresses the tensor-basis pseudoinverse of `G.boxProd H` as a Kronecker sum over
factor eigenmodes, simplifies it to the sum over non-constant modes `(i, j) ≠ (0, 0)`,
and computes its action on tensor basis vectors.
-/

open Matrix Kronecker Finset

namespace PaperB21.Spectral

noncomputable section

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Outer product of tensor vectors factors as the Kronecker product of factor outer products. -/
theorem tensor_vecMulVec (φ : V → ℝ) (ψ : W → ℝ) :
    vecMulVec (tensorFun φ ψ) (tensorFun φ ψ) =
      (vecMulVec φ φ) ⊗ₖ (vecMulVec ψ ψ) := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [vecMulVec_apply, tensorFun, Matrix.kroneckerMap_apply]
  ring

/-- Tensor-sum definition of the Cartesian product Laplacian pseudoinverse. -/
def boxProdLaplacianPseudoInverse
    {nV nW : ℕ}
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H) :
    Matrix (V × W) (V × W) ℝ :=
  ∑ p : Fin nV × Fin nW,
    (pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2)) •
      vecMulVec (tensorFun (sysG.basis p.1) (sysH.basis p.2))
                (tensorFun (sysG.basis p.1) (sysH.basis p.2))

/-- Kronecker-sum expansion of the product Laplacian pseudoinverse. -/
theorem boxProdLaplacianPseudoInverse_eq_kronecker_sum
    {nV nW : ℕ}
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H) :
    boxProdLaplacianPseudoInverse G H sysG sysH =
      ∑ p : Fin nV × Fin nW,
        (pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2)) •
          ((vecMulVec (sysG.basis p.1) (sysG.basis p.1)) ⊗ₖ
           (vecMulVec (sysH.basis p.2) (sysH.basis p.2))) := by
  unfold boxProdLaplacianPseudoInverse
  apply sum_congr rfl
  intro ⟨i, j⟩ _
  rw [tensor_vecMulVec]

/-- The `(0, 0)` mode has eigenvalue zero. -/
theorem boxProd_mode_zero_eig_eq_zero
    {nV nW : ℕ} (hV : 0 < nV) (hW : 0 < nW)
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H) :
    sysG.eigs ⟨0, hV⟩ + sysH.eigs ⟨0, hW⟩ = 0 := by
  rw [sysG.zero_mode hV, sysH.zero_mode hW, add_zero]

/-- The pseudoinverse weight on the `(0, 0)` mode vanishes. -/
theorem boxProd_pseudoinv_eig_zero_eq_zero
    {nV nW : ℕ} (hV : 0 < nV) (hW : 0 < nW)
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H) :
    pseudoinv_eig (sysG.eigs ⟨0, hV⟩ + sysH.eigs ⟨0, hW⟩) = 0 := by
  rw [boxProd_mode_zero_eig_eq_zero G H hV hW sysG sysH, pseudoinv_eig_zero]

/-- Every eigenvalue in a sorted Laplacian eigensystem with zero mode `0` is nonnegative. -/
theorem laplacian_eig_nonneg
    {n : ℕ} (sys : LaplacianEigensystem n V G) (h0 : 0 < n) (i : Fin n) :
    0 ≤ sys.eigs i := by
  have hi0 : ⟨0, h0⟩ ≤ i := by
    rw [Fin.le_iff_val_le_val]
    exact Nat.zero_le i.val
  have h_sorted := sys.sorted ⟨0, h0⟩ i hi0
  rw [sys.zero_mode h0] at h_sorted
  exact h_sorted

/-- For connected factor systems, every non-`(0, 0)` mode has strictly positive eigenvalue. -/
theorem boxProd_eigenvalue_pos_of_ne_zero
    {nV nW : ℕ} (hV : 0 < nV) (hW : 0 < nW)
    (sysG : CompleteLaplacianEigensystem nV V G)
    (sysH : CompleteLaplacianEigensystem nW W H)
    (p : Fin nV × Fin nW) (hp : p ≠ (⟨0, hV⟩, ⟨0, hW⟩)) :
    0 < sysG.eigs p.1 + sysH.eigs p.2 := by
  obtain ⟨i, j⟩ := p
  by_cases hi : i = ⟨0, hV⟩
  · subst hi
    have hj : j ≠ ⟨0, hW⟩ := by
      intro hj
      apply hp
      exact Prod.ext rfl hj
    have hj_pos := sysH.pos_eigs hW j hj
    have hi_zero : sysG.eigs ⟨0, hV⟩ = 0 := sysG.zero_mode hV
    rw [hi_zero, zero_add]
    exact hj_pos
  · have hi_pos := sysG.pos_eigs hV i hi
    have hj_nonneg := laplacian_eig_nonneg H sysH.toLaplacianEigensystem hW j
    linarith

/-- Reciprocal simplification on non-`(0, 0)` modes. -/
theorem boxProd_pseudoinv_eig_of_ne_zero
    {nV nW : ℕ} (hV : 0 < nV) (hW : 0 < nW)
    (sysG : CompleteLaplacianEigensystem nV V G)
    (sysH : CompleteLaplacianEigensystem nW W H)
    (p : Fin nV × Fin nW) (hp : p ≠ (⟨0, hV⟩, ⟨0, hW⟩)) :
    pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2) =
      1 / (sysG.eigs p.1 + sysH.eigs p.2) := by
  have h_pos := boxProd_eigenvalue_pos_of_ne_zero G H hV hW sysG sysH p hp
  exact pseudoinv_eig_of_ne_zero (ne_of_gt h_pos)

/-- Expansion of the product Laplacian pseudoinverse over non-constant modes. -/
theorem boxProd_laplacianPseudoInverse_eq_sum_ne_zero
    {nV nW : ℕ} (hV : 0 < nV) (hW : 0 < nW)
    (sysG : CompleteLaplacianEigensystem nV V G)
    (sysH : CompleteLaplacianEigensystem nW W H) :
    boxProdLaplacianPseudoInverse G H sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem =
      ∑ p ∈ (Finset.univ : Finset (Fin nV × Fin nW)).erase (⟨0, hV⟩, ⟨0, hW⟩),
        (1 / (sysG.eigs p.1 + sysH.eigs p.2)) •
          ((vecMulVec (sysG.basis p.1) (sysG.basis p.1)) ⊗ₖ
           (vecMulVec (sysH.basis p.2) (sysH.basis p.2))) := by
  rw [boxProdLaplacianPseudoInverse_eq_kronecker_sum]
  let zero_pair : Fin nV × Fin nW := (⟨0, hV⟩, ⟨0, hW⟩)
  let f : Fin nV × Fin nW → Matrix (V × W) (V × W) ℝ := fun p =>
    (pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2)) •
      ((vecMulVec (sysG.basis p.1) (sysG.basis p.1)) ⊗ₖ
       (vecMulVec (sysH.basis p.2) (sysH.basis p.2)))
  have h_zero_term : f zero_pair = 0 := by
    dsimp [f, zero_pair]
    rw [boxProd_pseudoinv_eig_zero_eq_zero G H hV hW
      sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem]
    simp only [zero_smul]
  have h_erase := (Finset.sum_erase (Finset.univ : Finset (Fin nV × Fin nW)) h_zero_term).symm
  change ∑ p : Fin nV × Fin nW, f p = _
  rw [h_erase]
  apply sum_congr rfl
  intro p hp
  have hp_ne : p ≠ zero_pair := (Finset.mem_erase.mp hp).1
  dsimp [f]
  rw [boxProd_pseudoinv_eig_of_ne_zero G H hV hW sysG sysH p hp_ne]

/-- Entrywise formula for the product Laplacian pseudoinverse. -/
theorem boxProd_laplacianPseudoInverse_apply
    {nV nW : ℕ} (hV : 0 < nV) (hW : 0 < nW)
    (sysG : CompleteLaplacianEigensystem nV V G)
    (sysH : CompleteLaplacianEigensystem nW W H)
    (u₁ u₂ : V) (w₁ w₂ : W) :
    boxProdLaplacianPseudoInverse G H
      sysG.toLaplacianEigensystem sysH.toLaplacianEigensystem (u₁, w₁) (u₂, w₂) =
      ∑ p ∈ (Finset.univ : Finset (Fin nV × Fin nW)).erase (⟨0, hV⟩, ⟨0, hW⟩),
        (sysG.basis p.1 u₁ * sysG.basis p.1 u₂ * sysH.basis p.2 w₁ * sysH.basis p.2 w₂) /
          (sysG.eigs p.1 + sysH.eigs p.2) := by
  rw [boxProd_laplacianPseudoInverse_eq_sum_ne_zero G H hV hW sysG sysH]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    vecMulVec_apply, smul_eq_mul]
  apply sum_congr rfl
  intro p _
  ring

/-- Action of the product Laplacian pseudoinverse on a tensor basis vector. -/
theorem boxProd_pseudoInverse_mulVec_basis
    {nV nW : ℕ}
    (sysG : LaplacianEigensystem nV V G)
    (sysH : LaplacianEigensystem nW W H)
    (i₀ : Fin nV) (j₀ : Fin nW) :
    boxProdLaplacianPseudoInverse G H sysG sysH *ᵥ (tensorFun (sysG.basis i₀) (sysH.basis j₀)) =
      (pseudoinv_eig (sysG.eigs i₀ + sysH.eigs j₀)) •
        (tensorFun (sysG.basis i₀) (sysH.basis j₀)) := by
  ext ⟨u, w⟩
  have h_lhs :
      (boxProdLaplacianPseudoInverse G H sysG sysH *ᵥ
        (tensorFun (sysG.basis i₀) (sysH.basis j₀))) (u, w) =
      ∑ y : V × W, boxProdLaplacianPseudoInverse G H sysG sysH (u, w) y *
        tensorFun (sysG.basis i₀) (sysH.basis j₀) y := rfl
  rw [h_lhs]
  have h_M (y : V × W) : boxProdLaplacianPseudoInverse G H sysG sysH (u, w) y =
      ∑ p : Fin nV × Fin nW,
        pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2) *
          tensorFun (sysG.basis p.1) (sysH.basis p.2) (u, w) *
          tensorFun (sysG.basis p.1) (sysH.basis p.2) y := by
    dsimp [boxProdLaplacianPseudoInverse]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    apply sum_congr rfl
    intro p _
    ring
  simp_rw [h_M, sum_mul]
  rw [sum_comm]
  have h_inner (p : Fin nV × Fin nW) :
      (∑ y : V × W,
        pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2) *
          tensorFun (sysG.basis p.1) (sysH.basis p.2) (u, w) *
          tensorFun (sysG.basis p.1) (sysH.basis p.2) y *
          tensorFun (sysG.basis i₀) (sysH.basis j₀) y) =
      pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2) *
        tensorFun (sysG.basis p.1) (sysH.basis p.2) (u, w) *
        (if p = (i₀, j₀) then 1 else 0) := by
    have h_split (y : V × W) :
        pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2) *
          tensorFun (sysG.basis p.1) (sysH.basis p.2) (u, w) *
          tensorFun (sysG.basis p.1) (sysH.basis p.2) y *
          tensorFun (sysG.basis i₀) (sysH.basis j₀) y =
        (pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2) *
          tensorFun (sysG.basis p.1) (sysH.basis p.2) (u, w)) *
          (tensorFun (sysG.basis p.1) (sysH.basis p.2) y *
           tensorFun (sysG.basis i₀) (sysH.basis j₀) y) := by ring
    simp_rw [h_split, ← mul_sum]
    have h_dot : (∑ y : V × W, tensorFun (sysG.basis p.1) (sysH.basis p.2) y *
                              tensorFun (sysG.basis i₀) (sysH.basis j₀) y) =
        innerProd (tensorFun (sysG.basis p.1) (sysH.basis p.2))
                  (tensorFun (sysG.basis i₀) (sysH.basis j₀)) := rfl
    rw [h_dot]
    have h_ortho := tensor_orthonormal sysG.basis sysH.basis
      sysG.orthonormal sysH.orthonormal p.1 i₀ p.2 j₀
    have h_p : (p.1, p.2) = p := Prod.mk.eta
    rw [h_p] at h_ortho
    rw [h_ortho]
  simp_rw [h_inner]
  have h_term (p : Fin nV × Fin nW) :
      (pseudoinv_eig (sysG.eigs p.1 + sysH.eigs p.2) *
        tensorFun (sysG.basis p.1) (sysH.basis p.2) (u, w) *
        (if p = (i₀, j₀) then 1 else 0)) =
      if p = (i₀, j₀) then
        (pseudoinv_eig (sysG.eigs i₀ + sysH.eigs j₀) *
          tensorFun (sysG.basis i₀) (sysH.basis j₀) (u, w))
      else 0 := by
    by_cases hp : p = (i₀, j₀)
    · subst hp
      simp only [ite_true, mul_one]
    · simp only [hp, ite_false, mul_zero]
  simp_rw [h_term]
  rw [sum_ite_eq']
  simp only [mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]

end

end PaperB21.Spectral
