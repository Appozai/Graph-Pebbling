import PaperB21.Electrical.UnitFlows
import PaperB21.Spectral.LaplacianPseudoInverse
import PaperB21.Spectral.CartesianLaplacian
import PaperB21.Spectral.CartesianDirichlet
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Effective Resistance and Dirichlet Energy Identity

Defines two-terminal effective resistance `R_eff(s, t) = (L⁺)_ss - 2(L⁺)_st + (L⁺)_tt`,
links it to the harmonic potential `V = L⁺ (δ_s - δ_t)` and its Dirichlet energy,
and proves Thomson's variational inequality and exact attainment.
-/

open Matrix Finset PaperB21.Spectral

namespace PaperB21.Electrical

noncomputable section

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- Symmetry of the Laplacian pseudoinverse. -/
theorem laplacianPseudoInverse_symm (sys : LaplacianEigensystem n V Γ) (x y : V) :
    laplacianPseudoInverse Γ sys x y = laplacianPseudoInverse Γ sys y x := by
  have h : (laplacianPseudoInverse Γ sys)ᵀ = laplacianPseudoInverse Γ sys := by
    unfold laplacianPseudoInverse
    apply sandwich_transpose
    apply transpose_diagonal_self
  exact congr_fun (congr_fun h y) x

/-- Two-terminal effective resistance `(L⁺)_ss - 2(L⁺)_st + (L⁺)_tt`. -/
def effectiveResistance (sys : LaplacianEigensystem n V Γ) (s t : V) : ℝ :=
  laplacianPseudoInverse Γ sys s s - 2 * laplacianPseudoInverse Γ sys s t +
    laplacianPseudoInverse Γ sys t t

theorem effectiveResistance_self (sys : LaplacianEigensystem n V Γ) (s : V) :
    effectiveResistance Γ sys s s = 0 := by
  unfold effectiveResistance
  ring

theorem effectiveResistance_symm (sys : LaplacianEigensystem n V Γ) (s t : V) :
    effectiveResistance Γ sys s t = effectiveResistance Γ sys t s := by
  unfold effectiveResistance
  rw [laplacianPseudoInverse_symm Γ sys s t]
  ring

/-- Canonical harmonic potential `V = L⁺ (δ_s - δ_t)`. -/
def electricalPotential (sys : CompleteLaplacianEigensystem n V Γ) (s t : V) : V → ℝ :=
  laplacianPseudoInverse Γ sys.toLaplacianEigensystem *ᵥ stVector s t

theorem electricalPotential_apply (sys : CompleteLaplacianEigensystem n V Γ) (s t x : V) :
    electricalPotential Γ sys s t x =
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem x s -
        laplacianPseudoInverse Γ sys.toLaplacianEigensystem x t := by
  unfold electricalPotential
  rw [mulVec_apply, dotProduct]
  dsimp [stVector]
  have h_term (y : V) :
      laplacianPseudoInverse Γ sys.toLaplacianEigensystem x y *
        ((if y = s then (1 : ℝ) else 0) - (if y = t then (1 : ℝ) else 0)) =
        (if y = s then laplacianPseudoInverse Γ sys.toLaplacianEigensystem x y else 0) -
          (if y = t then laplacianPseudoInverse Γ sys.toLaplacianEigensystem x y else 0) := by
    split_ifs with hs ht <;> ring
  simp_rw [h_term, sum_sub_distrib]
  simp

theorem electricalPotential_sub_eq_resistance
    (sys : CompleteLaplacianEigensystem n V Γ) (s t : V) :
    electricalPotential Γ sys s t s - electricalPotential Γ sys s t t =
      effectiveResistance Γ sys.toLaplacianEigensystem s t := by
  rw [electricalPotential_apply, electricalPotential_apply]
  unfold effectiveResistance
  rw [laplacianPseudoInverse_symm Γ sys.toLaplacianEigensystem s t]
  ring

/-- Kirchhoff's current law: `L_Γ V = δ_s - δ_t`. -/
theorem lapMatrix_mulVec_electricalPotential [Nonempty V]
    (sys : CompleteLaplacianEigensystem n V Γ) (h0 : 0 < n) (s t : V) :
    Γ.lapMatrix ℝ *ᵥ electricalPotential Γ sys s t = stVector s t := by
  apply pseudoInverse_mulVec_is_solution Γ sys h0
  exact sum_stVector s t

/-- For any solution of `L_Γ V = δ_s - δ_t`, its Dirichlet energy equals `V(s) - V(t)`. -/
theorem dirichletEnergy_of_potential_sol (V_pot : V → ℝ) (s t : V)
    (h_sol : Γ.lapMatrix ℝ *ᵥ V_pot = stVector s t) :
    dirichletEnergy Γ V_pot = V_pot s - V_pot t := by
  unfold dirichletEnergy
  rw [h_sol]
  dsimp [dotProduct, stVector]
  have h_term (u : V) :
      V_pot u * ((if u = s then (1 : ℝ) else 0) - (if u = t then (1 : ℝ) else 0)) =
        (if u = s then V_pot u else 0) - (if u = t then V_pot u else 0) := by
    split_ifs with hs ht <;> ring
  simp_rw [h_term, sum_sub_distrib]
  simp

/-- Dirichlet energy of `V = L⁺ (δ_s - δ_t)` equals effective resistance. -/
theorem dirichletEnergy_eq_effectiveResistance [Nonempty V]
    (sys : CompleteLaplacianEigensystem n V Γ) (h0 : 0 < n) (s t : V) :
    dirichletEnergy Γ (electricalPotential Γ sys s t) =
      effectiveResistance Γ sys.toLaplacianEigensystem s t := by
  rw [dirichletEnergy_of_potential_sol Γ (electricalPotential Γ sys s t) s t]
  · exact electricalPotential_sub_eq_resistance Γ sys s t
  · exact lapMatrix_mulVec_electricalPotential Γ sys h0 s t

/-- Optimal unit electrical flow induced by `V = L⁺ (δ_s - δ_t)`. -/
def electricalFlow [Nonempty V] (sys : CompleteLaplacianEigensystem n V Γ) (s t : V) : Flow Γ :=
  toPotentialFlow Γ (electricalPotential Γ sys s t)

theorem isUnitFlow_electricalFlow [Nonempty V]
    (sys : CompleteLaplacianEigensystem n V Γ) (h0 : 0 < n) (s t : V) :
    IsUnitFlow Γ (electricalFlow Γ sys s t) s t := by
  intro u
  change divergence (potentialFlow Γ (electricalPotential Γ sys s t)) u = stVector s t u
  rw [divergence_potentialFlow]
  exact congr_fun (lapMatrix_mulVec_electricalPotential Γ sys h0 s t) u

theorem flowEnergy_electricalFlow [Nonempty V]
    (sys : CompleteLaplacianEigensystem n V Γ) (h0 : 0 < n) (s t : V) :
    flowEnergy (electricalFlow Γ sys s t) =
      effectiveResistance Γ sys.toLaplacianEigensystem s t := by
  change flowEnergy (potentialFlow Γ (electricalPotential Γ sys s t)) =
    effectiveResistance Γ sys.toLaplacianEigensystem s t
  rw [flowEnergy_potentialFlow]
  exact dirichletEnergy_eq_effectiveResistance Γ sys h0 s t

theorem effectiveResistance_nonneg [Nonempty V]
    (sys : CompleteLaplacianEigensystem n V Γ) (h0 : 0 < n) (s t : V) :
    0 ≤ effectiveResistance Γ sys.toLaplacianEigensystem s t := by
  rw [← flowEnergy_electricalFlow Γ sys h0 s t]
  exact flowEnergy_nonneg _

/-- Thomson's variational inequality: `R_eff(s, t) ≤ E*(j)` for every unit `s`-`t` flow `j`. -/
theorem thomson_effectiveResistance_le [Nonempty V]
    (sys : CompleteLaplacianEigensystem n V Γ) (h0 : 0 < n) (s t : V)
    (j : Flow Γ) (hj : IsUnitFlow Γ j s t) :
    effectiveResistance Γ sys.toLaplacianEigensystem s t ≤ flowEnergy j := by
  have h_min := thomson_energy_minimization Γ j (electricalPotential Γ sys s t)
  have h_div (u : V) :
      divergence j u = divergence (potentialFlow Γ (electricalPotential Γ sys s t)) u := by
    rw [hj u, divergence_potentialFlow]
    exact (congr_fun (lapMatrix_mulVec_electricalPotential Γ sys h0 s t) u).symm
  have h_le := h_min h_div
  rw [flowEnergy_potentialFlow, dirichletEnergy_eq_effectiveResistance Γ sys h0 s t] at h_le
  exact h_le

/-- Exact attainment of the Thomson energy minimum by the electrical flow. -/
theorem thomson_exact_equality [Nonempty V]
    (sys : CompleteLaplacianEigensystem n V Γ) (h0 : 0 < n) (s t : V) :
    ∃ (j : Flow Γ), IsUnitFlow Γ j s t ∧
      flowEnergy j = effectiveResistance Γ sys.toLaplacianEigensystem s t :=
  ⟨electricalFlow Γ sys s t,
   isUnitFlow_electricalFlow Γ sys h0 s t,
   flowEnergy_electricalFlow Γ sys h0 s t⟩

end

end PaperB21.Electrical
