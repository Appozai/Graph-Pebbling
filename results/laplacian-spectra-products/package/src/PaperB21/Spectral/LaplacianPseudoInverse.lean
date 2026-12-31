import PaperB21.Spectral.CartesianSpectrum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Spectral Moore–Penrose Pseudoinverse of a Graph Laplacian

Constructs the spectral pseudoinverse `L⁺ = Uᵀ D⁺ U` from a complete orthonormal
Laplacian eigensystem, proves the four Moore–Penrose equations, the zero-mean
projector identities, existence and uniqueness of zero-mean Poisson solutions,
and singleton-graph degeneration.
-/

open Matrix Finset

namespace PaperB21.Spectral

noncomputable section

/-- Reciprocal eigenvalue function mapping `0 ↦ 0` and `l ↦ 1 / l` for `l ≠ 0`. -/
def pseudoinv_eig (l : ℝ) : ℝ :=
  if l = 0 then 0 else 1 / l

@[simp]
theorem pseudoinv_eig_zero : pseudoinv_eig 0 = 0 := by
  simp [pseudoinv_eig]

theorem pseudoinv_eig_of_ne_zero {l : ℝ} (h : l ≠ 0) : pseudoinv_eig l = 1 / l := by
  simp [pseudoinv_eig, h]

@[simp]
theorem mul_pseudoinv_eig_mul (l : ℝ) : l * pseudoinv_eig l * l = l := by
  by_cases h : l = 0
  · simp [h]
  · rw [pseudoinv_eig_of_ne_zero h]
    field_simp

@[simp]
theorem pseudoinv_eig_mul_pseudoinv_eig (l : ℝ) :
    pseudoinv_eig l * l * pseudoinv_eig l = pseudoinv_eig l := by
  by_cases h : l = 0
  · simp [h]
  · rw [pseudoinv_eig_of_ne_zero h]
    field_simp

@[simp]
theorem mul_pseudoinv_eig (l : ℝ) : l * pseudoinv_eig l = if l = 0 then 0 else 1 := by
  by_cases h : l = 0
  · simp [h]
  · simp [pseudoinv_eig_of_ne_zero h, h]

@[simp]
theorem pseudoinv_eig_mul (l : ℝ) : pseudoinv_eig l * l = if l = 0 then 0 else 1 := by
  rw [mul_comm, mul_pseudoinv_eig]

/-- Symmetry of a congruence `Uᵀ A U` for symmetric `A`. -/
theorem sandwich_transpose {m k : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : Aᵀ = A) (U : Matrix m k ℝ) :
    (Uᵀ * A * U)ᵀ = Uᵀ * A * U := by
  have : (Uᵀ * A * U)ᵀ = Uᵀ * Aᵀ * (Uᵀ)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [this, hA, Matrix.transpose_transpose]

variable {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
variable (Γ : SimpleGraph X) [DecidableRel Γ.Adj]

/-- Complete orthonormal Laplacian eigensystem with constant zero mode and strictly
positive nonzero modes. -/
structure CompleteLaplacianEigensystem (n : ℕ) (X : Type*) [Fintype X] [DecidableEq X]
    (Γ : SimpleGraph X) [DecidableRel Γ.Adj] extends LaplacianEigensystem n X Γ where
  card_eq : Fintype.card X = n
  pos_eigs : ∀ (h0 : 0 < n) (i : Fin n), i ≠ ⟨0, h0⟩ → 0 < eigs i
  basis_zero_const : ∀ (h0 : 0 < n) (x y : X), basis ⟨0, h0⟩ x = basis ⟨0, h0⟩ y

/-- Matrix whose rows are the eigenvectors in `sys`. -/
def basisMatrix (sys : LaplacianEigensystem n X Γ) : Matrix (Fin n) X ℝ :=
  fun i x => sys.basis i x

@[simp]
theorem basisMatrix_apply (sys : LaplacianEigensystem n X Γ) (i : Fin n) (x : X) :
    basisMatrix Γ sys i x = sys.basis i x := rfl

@[simp]
theorem transpose_basisMatrix_apply (sys : LaplacianEigensystem n X Γ) (x : X) (i : Fin n) :
    (basisMatrix Γ sys)ᵀ x i = sys.basis i x := rfl

/-- Row orthonormality `U Uᵀ = I`. -/
theorem basisMatrix_mul_transpose (sys : LaplacianEigensystem n X Γ) :
    basisMatrix Γ sys * (basisMatrix Γ sys)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_basisMatrix_apply, basisMatrix_apply, Matrix.one_apply]
  have h := sys.orthonormal i j
  unfold innerProd dotProduct at h
  exact h

/-- Column resolution of the identity `Uᵀ U = I`. -/
theorem transpose_mul_basisMatrix (sys : CompleteLaplacianEigensystem n X Γ) :
    (basisMatrix Γ sys.toLaplacianEigensystem)ᵀ * basisMatrix Γ sys.toLaplacianEigensystem = 1 := by
  have hcard : Fintype.card (Fin n) = Fintype.card X := by
    rw [Fintype.card_fin, sys.card_eq]
  exact (mul_eq_one_comm_of_card_eq (Fin n) X ℝ hcard).mp
    (basisMatrix_mul_transpose Γ sys.toLaplacianEigensystem)

/-- Matrix form of the eigenvalue equations: `L Uᵀ = Uᵀ D`. -/
theorem lapMatrix_mul_transpose_basisMatrix (sys : LaplacianEigensystem n X Γ) :
    Γ.lapMatrix ℝ * (basisMatrix Γ sys)ᵀ = (basisMatrix Γ sys)ᵀ * diagonal sys.eigs := by
  ext x i
  rw [mul_diagonal, transpose_basisMatrix_apply]
  have h_mul : (Γ.lapMatrix ℝ * (basisMatrix Γ sys)ᵀ) x i = (Γ.lapMatrix ℝ *ᵥ sys.basis i) x := rfl
  rw [h_mul, sys.eigen i]
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Spectral decomposition `L = Uᵀ D U`. -/
theorem lapMatrix_eq_spectral (sys : CompleteLaplacianEigensystem n X Γ) :
    Γ.lapMatrix ℝ = (basisMatrix Γ sys.toLaplacianEigensystem)ᵀ *
      diagonal sys.eigs * basisMatrix Γ sys.toLaplacianEigensystem := by
  have h := lapMatrix_mul_transpose_basisMatrix Γ sys.toLaplacianEigensystem
  have h2 := congr_arg (· * basisMatrix Γ sys.toLaplacianEigensystem) h
  rw [Matrix.mul_assoc, transpose_mul_basisMatrix Γ sys, Matrix.mul_one] at h2
  exact h2

/-- Spectral Moore–Penrose pseudoinverse `L⁺ = Uᵀ D⁺ U`. -/
def laplacianPseudoInverse (sys : LaplacianEigensystem n X Γ) : Matrix X X ℝ :=
  (basisMatrix Γ sys)ᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * basisMatrix Γ sys

/-- Outer-product sum representation of `L⁺`. -/
theorem laplacianPseudoInverse_eq_sum (sys : LaplacianEigensystem n X Γ) :
    laplacianPseudoInverse Γ sys =
      ∑ i : Fin n, (pseudoinv_eig (sys.eigs i)) • vecMulVec (sys.basis i) (sys.basis i) := by
  ext x y
  have h_assoc :
      (basisMatrix Γ sys)ᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * basisMatrix Γ sys =
      ((basisMatrix Γ sys)ᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i))) *
        basisMatrix Γ sys := rfl
  rw [laplacianPseudoInverse, h_assoc, Matrix.mul_apply]
  have h_left (i : Fin n) :
      ((basisMatrix Γ sys)ᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i))) x i =
        sys.basis i x * pseudoinv_eig (sys.eigs i) := by
    rw [mul_diagonal, transpose_basisMatrix_apply]
  simp_rw [h_left, basisMatrix_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

/-- Moore–Penrose equation 1: `L L⁺ L = L`. -/
theorem moore_penrose_one (sys : CompleteLaplacianEigensystem n X Γ) :
    Γ.lapMatrix ℝ * laplacianPseudoInverse Γ sys.toLaplacianEigensystem * Γ.lapMatrix ℝ =
      Γ.lapMatrix ℝ := by
  rw [lapMatrix_eq_spectral Γ sys, laplacianPseudoInverse]
  let U := basisMatrix Γ sys.toLaplacianEigensystem
  have hUUT : U * Uᵀ = 1 := basisMatrix_mul_transpose Γ sys.toLaplacianEigensystem
  change Uᵀ * diagonal sys.eigs * U * (Uᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U) *
    (Uᵀ * diagonal sys.eigs * U) = Uᵀ * diagonal sys.eigs * U
  have h_mid1 :
      U * (Uᵀ * (diagonal (fun i => pseudoinv_eig (sys.eigs i)) *
        (U * (Uᵀ * (diagonal sys.eigs * U))))) =
      (diagonal (fun i => pseudoinv_eig (sys.eigs i)) * diagonal sys.eigs) * U := by
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [h_mid1]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  have h_diag : (fun i => sys.eigs i * pseudoinv_eig (sys.eigs i) * sys.eigs i) = sys.eigs := by
    ext i
    exact mul_pseudoinv_eig_mul (sys.eigs i)
  rw [h_diag]

/-- Moore–Penrose equation 2: `L⁺ L L⁺ = L⁺`. -/
theorem moore_penrose_two (sys : CompleteLaplacianEigensystem n X Γ) :
    laplacianPseudoInverse Γ sys.toLaplacianEigensystem * Γ.lapMatrix ℝ *
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem =
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem := by
  rw [lapMatrix_eq_spectral Γ sys, laplacianPseudoInverse]
  let U := basisMatrix Γ sys.toLaplacianEigensystem
  have hUUT : U * Uᵀ = 1 := basisMatrix_mul_transpose Γ sys.toLaplacianEigensystem
  change Uᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U * (Uᵀ * diagonal sys.eigs * U) *
    (Uᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U) =
    Uᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U
  have h_mid :
      U * (Uᵀ * (diagonal sys.eigs *
        (U * (Uᵀ * (diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U))))) =
      (diagonal sys.eigs * diagonal (fun i => pseudoinv_eig (sys.eigs i))) * U := by
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [h_mid]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  have h_diag : (fun i => pseudoinv_eig (sys.eigs i) * sys.eigs i * pseudoinv_eig (sys.eigs i)) =
      (fun i => pseudoinv_eig (sys.eigs i)) := by
    ext i
    exact pseudoinv_eig_mul_pseudoinv_eig (sys.eigs i)
  rw [h_diag]

/-- Diagonal matrices are symmetric. -/
theorem transpose_diagonal_self (d : Fin n → ℝ) : (diagonal d)ᵀ = diagonal d := by
  ext i j
  simp only [transpose_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- Moore–Penrose equation 3: `(L L⁺)ᵀ = L L⁺`. -/
theorem moore_penrose_three (sys : CompleteLaplacianEigensystem n X Γ) :
    (Γ.lapMatrix ℝ * laplacianPseudoInverse Γ sys.toLaplacianEigensystem)ᵀ =
      Γ.lapMatrix ℝ * laplacianPseudoInverse Γ sys.toLaplacianEigensystem := by
  rw [lapMatrix_eq_spectral Γ sys, laplacianPseudoInverse]
  let U := basisMatrix Γ sys.toLaplacianEigensystem
  have hUUT : U * Uᵀ = 1 := basisMatrix_mul_transpose Γ sys.toLaplacianEigensystem
  have h_prod :
      Uᵀ * diagonal sys.eigs * U * (Uᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U) =
      Uᵀ * (diagonal sys.eigs * diagonal (fun i => pseudoinv_eig (sys.eigs i))) * U := by
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
  rw [h_prod, diagonal_mul_diagonal]
  apply sandwich_transpose
  apply transpose_diagonal_self

/-- Moore–Penrose equation 4: `(L⁺ L)ᵀ = L⁺ L`. -/
theorem moore_penrose_four (sys : CompleteLaplacianEigensystem n X Γ) :
    (laplacianPseudoInverse Γ sys.toLaplacianEigensystem * Γ.lapMatrix ℝ)ᵀ =
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem * Γ.lapMatrix ℝ := by
  rw [lapMatrix_eq_spectral Γ sys, laplacianPseudoInverse]
  let U := basisMatrix Γ sys.toLaplacianEigensystem
  have hUUT : U * Uᵀ = 1 := basisMatrix_mul_transpose Γ sys.toLaplacianEigensystem
  have h_prod :
      Uᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U * (Uᵀ * diagonal sys.eigs * U) =
      Uᵀ * (diagonal (fun i => pseudoinv_eig (sys.eigs i)) * diagonal sys.eigs) * U := by
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
  rw [h_prod, diagonal_mul_diagonal]
  apply sandwich_transpose
  apply transpose_diagonal_self

/-- For the constant mode `0`, `φ₀(x) φ₀(y) = 1 / |X|`. -/
theorem basis_zero_sq_eq_inv_card [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n) (x y : X) :
    sys.basis ⟨0, h0⟩ x * sys.basis ⟨0, h0⟩ y = 1 / (Fintype.card X : ℝ) := by
  set x0 := Classical.arbitrary X
  have hx : sys.basis ⟨0, h0⟩ x = sys.basis ⟨0, h0⟩ x0 := sys.basis_zero_const h0 x x0
  have hy : sys.basis ⟨0, h0⟩ y = sys.basis ⟨0, h0⟩ x0 := sys.basis_zero_const h0 y x0
  rw [hx, hy]
  set c := sys.basis ⟨0, h0⟩ x0
  have h_ortho := sys.orthonormal ⟨0, h0⟩ ⟨0, h0⟩
  simp only [ite_true] at h_ortho
  unfold innerProd dotProduct at h_ortho
  have h_sum :
      (∑ v : X, sys.basis ⟨0, h0⟩ v * sys.basis ⟨0, h0⟩ v) = (Fintype.card X : ℝ) * c ^ 2 := by
    have h_term (v : X) : sys.basis ⟨0, h0⟩ v * sys.basis ⟨0, h0⟩ v = c ^ 2 := by
      rw [sys.basis_zero_const h0 v x0]
      ring
    simp_rw [h_term, sum_const, card_univ, nsmul_eq_mul]
  rw [h_sum] at h_ortho
  have hc2 : c ^ 2 = 1 / (Fintype.card X : ℝ) := by
    rw [mul_comm] at h_ortho
    exact eq_one_div_of_mul_eq_one_left h_ortho
  have hc_sq : c * c = c ^ 2 := by ring
  rw [hc_sq, hc2]

/-- Factored form of `L L⁺`. -/
theorem lapMatrix_mul_laplacianPseudoInverse (sys : CompleteLaplacianEigensystem n X Γ) :
    Γ.lapMatrix ℝ * laplacianPseudoInverse Γ sys.toLaplacianEigensystem =
      (basisMatrix Γ sys.toLaplacianEigensystem)ᵀ *
        diagonal (fun i => sys.eigs i * pseudoinv_eig (sys.eigs i)) *
        basisMatrix Γ sys.toLaplacianEigensystem := by
  rw [lapMatrix_eq_spectral Γ sys, laplacianPseudoInverse]
  let U := basisMatrix Γ sys.toLaplacianEigensystem
  have hUUT : U * Uᵀ = 1 := basisMatrix_mul_transpose Γ sys.toLaplacianEigensystem
  have h_prod :
      Uᵀ * diagonal sys.eigs * U * (Uᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U) =
      Uᵀ * (diagonal sys.eigs * diagonal (fun i => pseudoinv_eig (sys.eigs i))) * U := by
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
  rw [h_prod, diagonal_mul_diagonal]

/-- Factored form of `L⁺ L`. -/
theorem laplacianPseudoInverse_mul_lapMatrix (sys : CompleteLaplacianEigensystem n X Γ) :
    laplacianPseudoInverse Γ sys.toLaplacianEigensystem * Γ.lapMatrix ℝ =
      (basisMatrix Γ sys.toLaplacianEigensystem)ᵀ *
        diagonal (fun i => sys.eigs i * pseudoinv_eig (sys.eigs i)) *
        basisMatrix Γ sys.toLaplacianEigensystem := by
  rw [lapMatrix_eq_spectral Γ sys, laplacianPseudoInverse]
  let U := basisMatrix Γ sys.toLaplacianEigensystem
  have hUUT : U * Uᵀ = 1 := basisMatrix_mul_transpose Γ sys.toLaplacianEigensystem
  have h_prod :
      Uᵀ * diagonal (fun i => pseudoinv_eig (sys.eigs i)) * U * (Uᵀ * diagonal sys.eigs * U) =
      Uᵀ * (diagonal (fun i => pseudoinv_eig (sys.eigs i)) * diagonal sys.eigs) * U := by
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
  rw [h_prod, diagonal_mul_diagonal]
  congr 2
  ext i j
  simp only [diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij]

/-- Commutativity `L L⁺ = L⁺ L`. -/
theorem lapMatrix_mul_laplacianPseudoInverse_comm (sys : CompleteLaplacianEigensystem n X Γ) :
    Γ.lapMatrix ℝ * laplacianPseudoInverse Γ sys.toLaplacianEigensystem =
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem * Γ.lapMatrix ℝ := by
  rw [lapMatrix_mul_laplacianPseudoInverse Γ sys, laplacianPseudoInverse_mul_lapMatrix Γ sys]

/-- Projection identity `L L⁺ = I - (1 / |X|) 1 1ᵀ`. -/
theorem laplacian_mul_pseudoInverse_eq_projection [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n) :
    Γ.lapMatrix ℝ * laplacianPseudoInverse Γ sys.toLaplacianEigensystem =
      1 - (1 / (Fintype.card X : ℝ)) • vecMulVec (1 : X → ℝ) (1 : X → ℝ) := by
  rw [lapMatrix_mul_laplacianPseudoInverse Γ sys]
  ext x y
  have h_assoc :
      (basisMatrix Γ sys.toLaplacianEigensystem)ᵀ *
        diagonal (fun i => sys.eigs i * pseudoinv_eig (sys.eigs i)) *
        basisMatrix Γ sys.toLaplacianEigensystem =
      ((basisMatrix Γ sys.toLaplacianEigensystem)ᵀ *
        diagonal (fun i => sys.eigs i * pseudoinv_eig (sys.eigs i))) *
        basisMatrix Γ sys.toLaplacianEigensystem := rfl
  rw [h_assoc, Matrix.mul_apply]
  have h_left (i : Fin n) :
      ((basisMatrix Γ sys.toLaplacianEigensystem)ᵀ *
        diagonal (fun i => sys.eigs i * pseudoinv_eig (sys.eigs i))) x i =
        sys.basis i x * (sys.eigs i * pseudoinv_eig (sys.eigs i)) := by
    rw [mul_diagonal, transpose_basisMatrix_apply]
  simp_rw [h_left, basisMatrix_apply]
  have heig_val (i : Fin n) :
      sys.eigs i * pseudoinv_eig (sys.eigs i) = if i = ⟨0, h0⟩ then 0 else 1 := by
    by_cases hi : i = ⟨0, h0⟩
    · subst hi
      rw [sys.zero_mode h0]
      simp
    · have hpos := sys.pos_eigs h0 i hi
      have hne : sys.eigs i ≠ 0 := ne_of_gt hpos
      rw [pseudoinv_eig_of_ne_zero hne]
      simp [mul_inv_cancel₀ hne, hi]
  simp_rw [heig_val]
  have h_split (i : Fin n) :
      sys.basis i x * (if i = ⟨0, h0⟩ then 0 else 1) * sys.basis i y =
        sys.basis i x * sys.basis i y -
          if i = ⟨0, h0⟩ then sys.basis ⟨0, h0⟩ x * sys.basis ⟨0, h0⟩ y else 0 := by
    split_ifs with hi
    · subst hi; ring
    · ring
  simp_rw [h_split, sum_sub_distrib]
  have h_sum1 : (∑ i : Fin n, sys.basis i x * sys.basis i y) = (if x = y then 1 else 0) := by
    have hU := congr_fun (congr_fun (transpose_mul_basisMatrix Γ sys) x) y
    simp only [Matrix.mul_apply, transpose_basisMatrix_apply, basisMatrix_apply, Matrix.one_apply] at hU
    exact hU
  have h_sum2 :
      (∑ i : Fin n, if i = ⟨0, h0⟩ then sys.basis ⟨0, h0⟩ x * sys.basis ⟨0, h0⟩ y else 0) =
      sys.basis ⟨0, h0⟩ x * sys.basis ⟨0, h0⟩ y := by
    simp
  rw [h_sum1, h_sum2, basis_zero_sq_eq_inv_card Γ sys h0 x y]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply,
             Pi.one_apply, mul_one, smul_eq_mul]

/-- Projection identity `L⁺ L = I - (1 / |X|) 1 1ᵀ`. -/
theorem pseudoInverse_mul_laplacian_eq_projection [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n) :
    laplacianPseudoInverse Γ sys.toLaplacianEigensystem * Γ.lapMatrix ℝ =
      1 - (1 / (Fintype.card X : ℝ)) • vecMulVec (1 : X → ℝ) (1 : X → ℝ) := by
  rw [← lapMatrix_mul_laplacianPseudoInverse_comm Γ sys]
  exact laplacian_mul_pseudoInverse_eq_projection Γ sys h0

/-- For any zero-sum current `i`, `L (L⁺ i) = i`. -/
theorem pseudoInverse_mulVec_is_solution [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n)
    (i : X → ℝ) (hi : ∑ x : X, i x = 0) :
    Γ.lapMatrix ℝ *ᵥ (laplacianPseudoInverse Γ sys.toLaplacianEigensystem *ᵥ i) = i := by
  rw [mulVec_mulVec]
  rw [laplacian_mul_pseudoInverse_eq_projection Γ sys h0]
  ext x
  simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h_vecMul : (vecMulVec (1 : X → ℝ) (1 : X → ℝ) *ᵥ i) x = 0 := by
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.one_apply, mul_one, one_mul]
    exact hi
  rw [h_vecMul, mul_zero, sub_zero]

/-- Any zero-mean solution to `L V = i` equals `L⁺ i`. -/
theorem pseudoInverse_mulVec_unique [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n)
    (i : X → ℝ) (V : X → ℝ)
    (h_sol : Γ.lapMatrix ℝ *ᵥ V = i)
    (h_mean : ∑ x : X, V x = 0) :
    V = laplacianPseudoInverse Γ sys.toLaplacianEigensystem *ᵥ i := by
  have h_proj : laplacianPseudoInverse Γ sys.toLaplacianEigensystem *ᵥ i =
      (laplacianPseudoInverse Γ sys.toLaplacianEigensystem * Γ.lapMatrix ℝ) *ᵥ V := by
    rw [← mulVec_mulVec, h_sol]
  rw [pseudoInverse_mul_laplacian_eq_projection Γ sys h0] at h_proj
  rw [h_proj]
  ext x
  simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h_vecMul : (vecMulVec (1 : X → ℝ) (1 : X → ℝ) *ᵥ V) x = 0 := by
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.one_apply, mul_one, one_mul]
    exact h_mean
  rw [h_vecMul, mul_zero, sub_zero]

/-- `L⁺ (1 1ᵀ) = 0`. -/
theorem laplacianPseudoInverse_mul_vecMulVec_one [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n) :
    laplacianPseudoInverse Γ sys.toLaplacianEigensystem * vecMulVec (1 : X → ℝ) (1 : X → ℝ) = 0 := by
  have h2 := moore_penrose_two Γ sys
  have h_proj := laplacian_mul_pseudoInverse_eq_projection Γ sys h0
  have h_subst : laplacianPseudoInverse Γ sys.toLaplacianEigensystem *
      (1 - (1 / (Fintype.card X : ℝ)) • vecMulVec (1 : X → ℝ) (1 : X → ℝ)) =
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem := by
    rw [← h_proj]
    rw [← Matrix.mul_assoc]
    exact h2
  have hcard_ne : (1 / (Fintype.card X : ℝ)) ≠ 0 := by
    have : 0 < (Fintype.card X : ℝ) := by positivity
    exact ne_of_gt (by positivity)
  ext x y
  have h_entry := congr_fun (congr_fun h_subst x) y
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul] at h_entry
  have :
      (1 / (Fintype.card X : ℝ)) *
        (laplacianPseudoInverse Γ sys.toLaplacianEigensystem *
          vecMulVec (1 : X → ℝ) (1 : X → ℝ)) x y = 0 := by
    linarith
  have h_elem := mul_eq_zero.mp this
  cases h_elem with
  | inl h1 => exact False.elim (hcard_ne h1)
  | inr h2 =>
    rw [h2]
    rfl

/-- Row sums of `L⁺` vanish. -/
theorem laplacianPseudoInverse_row_sum_eq_zero [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n) (x : X) :
    ∑ y : X, laplacianPseudoInverse Γ sys.toLaplacianEigensystem x y = 0 := by
  have h_zero := laplacianPseudoInverse_mul_vecMulVec_one Γ sys h0
  have h_entry := congr_fun (congr_fun h_zero x) (Classical.arbitrary X)
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.one_apply, mul_one, Matrix.zero_apply] at h_entry
  exact h_entry

/-- Column sums of `L⁺` vanish. -/
theorem laplacianPseudoInverse_col_sum_eq_zero [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n) (y : X) :
    ∑ x : X, laplacianPseudoInverse Γ sys.toLaplacianEigensystem x y = 0 := by
  have h_Lplus_symm : (laplacianPseudoInverse Γ sys.toLaplacianEigensystem)ᵀ =
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem := by
    dsimp [laplacianPseudoInverse]
    apply sandwich_transpose
    apply transpose_diagonal_self
  have hxy (x : X) : laplacianPseudoInverse Γ sys.toLaplacianEigensystem x y =
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem y x := by
    have := congr_fun (congr_fun h_Lplus_symm x) y
    simp only [transpose_apply] at this
    exact this.symm
  simp_rw [hxy]
  exact laplacianPseudoInverse_row_sum_eq_zero Γ sys h0 y

/-- For every vector `i`, `L⁺ i` has zero sum. -/
theorem pseudoInverse_mulVec_zero_sum [Nonempty X]
    (sys : CompleteLaplacianEigensystem n X Γ) (h0 : 0 < n)
    (i : X → ℝ) :
    ∑ x : X, (laplacianPseudoInverse Γ sys.toLaplacianEigensystem *ᵥ i) x = 0 := by
  have h_entry (x : X) : (laplacianPseudoInverse Γ sys.toLaplacianEigensystem *ᵥ i) x =
      ∑ y : X, (laplacianPseudoInverse Γ sys.toLaplacianEigensystem) x y * i y := rfl
  simp_rw [h_entry]
  rw [sum_comm]
  have h_col (y : X) :
      (∑ x : X, (laplacianPseudoInverse Γ sys.toLaplacianEigensystem) x y * i y) = 0 := by
    rw [← sum_mul, laplacianPseudoInverse_col_sum_eq_zero Γ sys h0 y, zero_mul]
  simp_rw [h_col, sum_const_zero]

/-- On a singleton graph, the Laplacian matrix is zero. -/
theorem singleton_lapMatrix_eq_zero [Subsingleton X] : Γ.lapMatrix ℝ = 0 := by
  ext x y
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply]
  have h_adj : Γ.adjMatrix ℝ x x = 0 := by
    simp only [SimpleGraph.adjMatrix_apply, Γ.irrefl, ite_false]
  have h_deg : Γ.degMatrix ℝ x x = 0 := by
    have h_empty : Γ.neighborFinset x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      have hzx : z = x := Subsingleton.elim z x
      subst hzx
      exact Γ.irrefl hz
    have h_card : Γ.degree x = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h_empty, Finset.card_empty]
    simp only [SimpleGraph.degMatrix, diagonal_apply, ite_true, h_card, Nat.cast_zero]
  rw [h_deg, h_adj, sub_zero]
  rfl

/-- On a singleton graph, the Laplacian pseudoinverse is zero. -/
theorem singleton_laplacianPseudoInverse_eq_zero [Subsingleton X]
    (sys : LaplacianEigensystem 1 X Γ) :
    laplacianPseudoInverse Γ sys = 0 := by
  dsimp [laplacianPseudoInverse]
  have h_diag : diagonal (fun (i : Fin 1) => pseudoinv_eig (sys.eigs i)) = 0 := by
    ext i j
    have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩
    have hij : i = j := Subsingleton.elim i j
    simp only [diagonal_apply, hij, ite_true, Matrix.zero_apply]
    rw [hj0, sys.zero_mode Nat.zero_lt_one, pseudoinv_eig_zero]
  rw [h_diag, Matrix.mul_zero, Matrix.zero_mul]

/-- On a singleton graph, the zero-mean projector is zero. -/
theorem singleton_projection_eq_zero [Subsingleton X] [Nonempty X] :
    (1 : Matrix X X ℝ) - (1 / (Fintype.card X : ℝ)) • vecMulVec (1 : X → ℝ) (1 : X → ℝ) = 0 := by
  have hcard : Fintype.card X = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary X, fun x => Subsingleton.elim x _⟩
  ext x y
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  simp only [hcard, Nat.cast_one, div_one, Matrix.sub_apply, Matrix.one_apply, ite_true,
             Matrix.smul_apply, vecMulVec_apply, Pi.one_apply, mul_one, smul_eq_mul,
             sub_self]
  rfl

end

end PaperB21.Spectral
