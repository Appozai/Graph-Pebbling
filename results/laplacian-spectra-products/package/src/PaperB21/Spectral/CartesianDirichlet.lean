import PaperB21.Spectral.CartesianLaplacian

/-!
# Dirichlet Energy Decomposition on Cartesian Products

Defines the graph Dirichlet energy `fᵀ L f`, relates it to the sum of squared
differences across ordered adjacent pairs, and decomposes the product energy
additively across horizontal and vertical fibers.
-/

open Kronecker Matrix Finset

namespace PaperB21.Spectral

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The Dirichlet energy functional `fᵀ L_G f`. -/
def dirichletEnergy (f : V → ℝ) : ℝ :=
  dotProduct f (G.lapMatrix ℝ *ᵥ f)

/-- The graph Laplacian quadratic form equals half the sum of squared differences over
ordered adjacent pairs. -/
theorem lapMatrix_quad_form_eq_edge_sum (f : V → ℝ) :
    dirichletEnergy G f =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0 := by
  have h := SimpleGraph.lapMatrix_toLinearMap₂' (G := G) (R := ℝ) f
  have h_dot : toLinearMap₂' ℝ (G.lapMatrix ℝ) f f = dotProduct f (G.lapMatrix ℝ *ᵥ f) := by
    rw [toLinearMap₂'_apply']
  unfold dirichletEnergy
  rw [← h_dot, h]
  ring

/-- Horizontal fiber energy for fixed `w : W`. -/
def fiberEnergyLeft (F : V × W → ℝ) (w : W) : ℝ :=
  dirichletEnergy G (fun u => F (u, w))

/-- Vertical fiber energy for fixed `v : V`. -/
def fiberEnergyRight (F : V × W → ℝ) (v : V) : ℝ :=
  dirichletEnergy H (fun w => F (v, w))

/-- Action of `L_G ⊗ I` on a function `F : V × W → ℝ`. -/
theorem kronecker_left_mulVec (F : V × W → ℝ) (u : V) (w : W) :
    (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ F) (u, w) =
      (G.lapMatrix ℝ *ᵥ (fun x => F (x, w))) u := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have h (x : V) :
      (∑ y : W, (G.lapMatrix ℝ u x * (if w = y then (1 : ℝ) else 0) * F (x, y))) =
        G.lapMatrix ℝ u x * F (x, w) := by
    have hterm (y : W) :
        (G.lapMatrix ℝ u x * (if w = y then (1 : ℝ) else 0) * F (x, y)) =
          if w = y then G.lapMatrix ℝ u x * F (x, w) else 0 := by
      split_ifs with hy
      · subst hy; ring
      · ring
    simp_rw [hterm, sum_ite_eq, mem_univ, ite_true]
  simp_rw [h]

/-- Action of `I ⊗ L_H` on a function `F : V × W → ℝ`. -/
theorem kronecker_right_mulVec (F : V × W → ℝ) (u : V) (w : W) :
    (((1 : Matrix V V ℝ) ⊗ₖ (H.lapMatrix ℝ)) *ᵥ F) (u, w) =
      (H.lapMatrix ℝ *ᵥ (fun y => F (u, y))) w := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have h (x : V) :
      (∑ y : W, ((if u = x then (1 : ℝ) else 0) * H.lapMatrix ℝ w y * F (x, y))) =
        if u = x then (H.lapMatrix ℝ *ᵥ (fun y => F (u, y))) w else 0 := by
    split_ifs with hx
    · subst hx
      simp only [one_mul, mulVec, dotProduct]
    · simp only [zero_mul, sum_const_zero]
  simp_rw [h, sum_ite_eq, mem_univ, ite_true]
  rfl

/-- Additive decomposition of the product Dirichlet energy across horizontal and vertical fibers. -/
theorem dirichlet_boxProd_decomp (F : V × W → ℝ) :
    dirichletEnergy (G.boxProd H) F =
      ∑ w : W, fiberEnergyLeft G F w + ∑ v : V, fiberEnergyRight H F v := by
  unfold dirichletEnergy fiberEnergyLeft fiberEnergyRight
  rw [boxProd_lapMatrix_real G H]
  simp only [add_mulVec, dotProduct_add]
  congr 1
  · unfold dotProduct
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro w _
    apply sum_congr rfl
    intro u _
    rw [kronecker_left_mulVec]
  · unfold dotProduct
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    rw [kronecker_right_mulVec]

end PaperB21.Spectral
