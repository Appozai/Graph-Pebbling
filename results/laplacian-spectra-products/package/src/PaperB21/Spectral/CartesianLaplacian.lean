import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Cartesian Product Graph Laplacian Matrix Identities

Establishes Kronecker-sum decompositions for the adjacency, degree, and combinatorial
Laplacian matrices of the Cartesian product `G.boxProd H`, together with vertex and
edge count identities.
-/

open Kronecker Finset

namespace PaperB21.Spectral

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

instance decidableRelBoxProdAdj : DecidableRel (G.boxProd H).Adj := by
  intro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  change Decidable (G.Adj u₁ u₂ ∧ w₁ = w₂ ∨ H.Adj w₁ w₂ ∧ u₁ = u₂)
  infer_instance

/-- Adjacency matrix of a Cartesian product decomposes as a Kronecker sum. -/
theorem boxProd_adjMatrix (R : Type*) [CommRing R] :
    (G.boxProd H).adjMatrix R =
      (G.adjMatrix R) ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ (H.adjMatrix R) := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, SimpleGraph.adjMatrix_apply,
    Matrix.one_apply]
  change (if G.Adj u₁ u₂ ∧ w₁ = w₂ ∨ H.Adj w₁ w₂ ∧ u₁ = u₂ then (1 : R) else 0) =
    (if G.Adj u₁ u₂ then (1 : R) else 0) * (if w₁ = w₂ then 1 else 0) +
    (if u₁ = u₂ then (1 : R) else 0) * (if H.Adj w₁ w₂ then 1 else 0)
  by_cases hG : G.Adj u₁ u₂
  · have hne : u₁ ≠ u₂ := hG.ne
    simp [hG, hne]
  · by_cases hH : H.Adj w₁ w₂
    · have hne : w₁ ≠ w₂ := hH.ne
      simp [hG, hH, hne]
    · simp [hG, hH]

/-- Adjacency matrix Kronecker decomposition over `ℝ`. -/
theorem boxProd_adjMatrix_real :
    (G.boxProd H).adjMatrix ℝ =
      (G.adjMatrix ℝ) ⊗ₖ (1 : Matrix W W ℝ) + (1 : Matrix V V ℝ) ⊗ₖ (H.adjMatrix ℝ) :=
  boxProd_adjMatrix G H ℝ

/-- Degree matrix of a Cartesian product decomposes as a Kronecker sum. -/
theorem boxProd_degMatrix (R : Type*) [CommRing R] :
    (G.boxProd H).degMatrix R =
      (G.degMatrix R) ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ (H.degMatrix R) := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hu : u₁ = u₂
  · subst hu
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [ite_true, mul_one, one_mul]
      rw [← Nat.cast_add, SimpleGraph.degree_boxProd (G := G) (H := H)]
    · simp [hw]
  · simp [hu]

/-- Degree matrix Kronecker decomposition over `ℝ`. -/
theorem boxProd_degMatrix_real :
    (G.boxProd H).degMatrix ℝ =
      (G.degMatrix ℝ) ⊗ₖ (1 : Matrix W W ℝ) + (1 : Matrix V V ℝ) ⊗ₖ (H.degMatrix ℝ) :=
  boxProd_degMatrix G H ℝ

/-- Combinatorial Laplacian of a Cartesian product decomposes as a Kronecker sum. -/
theorem boxProd_lapMatrix (R : Type*) [CommRing R] :
    (G.boxProd H).lapMatrix R =
      (G.lapMatrix R) ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ (H.lapMatrix R) := by
  rw [SimpleGraph.lapMatrix, SimpleGraph.lapMatrix, SimpleGraph.lapMatrix,
      boxProd_degMatrix, boxProd_adjMatrix]
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
  ring

/-- Combinatorial Laplacian Kronecker decomposition over `ℝ`. -/
theorem boxProd_lapMatrix_real :
    (G.boxProd H).lapMatrix ℝ =
      (G.lapMatrix ℝ) ⊗ₖ (1 : Matrix W W ℝ) + (1 : Matrix V V ℝ) ⊗ₖ (H.lapMatrix ℝ) :=
  boxProd_lapMatrix G H ℝ

/-- Vertex count of a Cartesian product. -/
theorem card_boxProd_vertices :
    Fintype.card (V × W) = Fintype.card V * Fintype.card W :=
  Fintype.card_prod V W

/-- Edge count of a Cartesian product. -/
theorem boxProd_card_edgeSet :
    Fintype.card (G.boxProd H).edgeSet =
      Fintype.card W * Fintype.card G.edgeSet + Fintype.card V * Fintype.card H.edgeSet := by
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet]
  have h_sum := SimpleGraph.sum_degrees_eq_twice_card_edges (G.boxProd H)
  have hG := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hH := SimpleGraph.sum_degrees_eq_twice_card_edges H
  rw [Fintype.sum_prod_type] at h_sum
  simp_rw [SimpleGraph.degree_boxProd (G := G) (H := H), Finset.sum_add_distrib] at h_sum
  have h1 : (∑ u : V, ∑ w : W, G.degree u) = Fintype.card W * ∑ u : V, G.degree u := by
    have h (u : V) : (∑ w : W, G.degree u) = Fintype.card W * G.degree u := by
      rw [Finset.sum_const, Finset.card_univ]
      rfl
    simp_rw [h, ← Finset.mul_sum]
  have h2 : (∑ u : V, ∑ w : W, H.degree w) = Fintype.card V * ∑ w : W, H.degree w := by
    rw [Finset.sum_const, Finset.card_univ]
    rfl
  rw [h1, h2, hG, hH] at h_sum
  have h_alg :
      2 * (G □ H).edgeFinset.card =
        2 * (Fintype.card W * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card) := by
    calc 2 * (G □ H).edgeFinset.card
        = Fintype.card W * (2 * G.edgeFinset.card) +
          Fintype.card V * (2 * H.edgeFinset.card) := h_sum.symm
      _ = 2 * (Fintype.card W * G.edgeFinset.card +
          Fintype.card V * H.edgeFinset.card) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h_alg

end PaperB21.Spectral
