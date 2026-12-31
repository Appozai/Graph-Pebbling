import PaperB21.Spectral.CartesianLaplacian
import PaperB21.Spectral.CartesianDirichlet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Edge-Supported Unit Flows and Thomson's Principle

Defines antisymmetric edge-supported flows on finite simple graphs, vertex
divergence, Thomson flow energy, dipole unit flows, gradient potential flows,
orthogonality to circulations, and Thomson's energy minimization principle.
-/

open Finset Matrix

namespace PaperB21.Electrical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- An edge-supported antisymmetric flow on a finite simple graph `Γ`. -/
structure Flow where
  val : V → V → ℝ
  antisymm : ∀ u v, val u v = - val v u
  edge_support : ∀ u v, ¬ Γ.Adj u v → val u v = 0

instance : CoeFun (Flow Γ) (fun _ => V → V → ℝ) where
  coe j := j.val

@[simp]
theorem flow_val_eq (j : Flow Γ) : j.val = ⇑j := rfl

theorem flow_self_zero (j : Flow Γ) (u : V) : j u u = 0 := by
  have h := j.antisymm u u
  linarith

theorem flow_sq_symm (j : Flow Γ) (u v : V) : (j u v) ^ 2 = (j v u) ^ 2 := by
  have h := j.antisymm u v
  rw [h]
  ring

/-- Divergence (net outflow) of a flow at vertex `u`. -/
def divergence (j : V → V → ℝ) (u : V) : ℝ :=
  ∑ v : V, j u v

@[simp]
theorem divergence_apply (j : V → V → ℝ) (u : V) :
    divergence j u = ∑ v : V, j u v := rfl

/-- Global flow conservation: total divergence vanishes. -/
theorem sum_divergence_eq_zero (j : Flow Γ) : ∑ u : V, divergence j u = 0 := by
  unfold divergence
  have h_add : (∑ u : V, ∑ v : V, j u v) + (∑ u : V, ∑ v : V, j u v) = 0 := by
    calc (∑ u : V, ∑ v : V, j u v) + (∑ u : V, ∑ v : V, j u v)
      _ = (∑ u : V, ∑ v : V, j u v) + (∑ v : V, ∑ u : V, j u v) := by rw [sum_comm]
      _ = (∑ u : V, ∑ v : V, j u v) + (∑ u : V, ∑ v : V, j v u) := by rw [sum_comm]
      _ = ∑ u : V, (∑ v : V, j u v + ∑ v : V, j v u) := by rw [← sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, (j u v + j v u) := by
        apply sum_congr rfl; intro u _; rw [← sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, (0 : ℝ) := by
        apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
        have h := j.antisymm u v
        linarith
      _ = 0 := by simp
  linarith

/-- Thomson flow energy `E*(j) = (1/2) ∑_{u,v} j(u,v)²`. -/
def flowEnergy (j : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (j u v) ^ 2

theorem flowEnergy_nonneg (j : V → V → ℝ) : 0 ≤ flowEnergy j := by
  unfold flowEnergy
  have h_half : 0 ≤ (1 / 2 : ℝ) := by linarith
  have h_sum : 0 ≤ ∑ u : V, ∑ v : V, (j u v) ^ 2 := by
    apply sum_nonneg
    intro u _
    apply sum_nonneg
    intro v _
    positivity
  exact mul_nonneg h_half h_sum

/-- Canonical dipole current vector `δ_s - δ_t`. -/
def stVector (s t : V) : V → ℝ :=
  fun u => (if u = s then (1 : ℝ) else 0) - (if u = t then (1 : ℝ) else 0)

@[simp]
theorem stVector_apply (s t u : V) :
    stVector s t u = (if u = s then (1 : ℝ) else 0) - (if u = t then (1 : ℝ) else 0) := rfl

theorem sum_stVector (s t : V) : ∑ u : V, stVector s t u = 0 := by
  unfold stVector
  rw [sum_sub_distrib]
  simp

/-- Predicate asserting that `j` is a unit `s`-to-`t` flow. -/
def IsUnitFlow (j : Flow Γ) (s t : V) : Prop :=
  ∀ u : V, divergence j u = stVector s t u

/-- Gradient flow induced by a vertex potential `V_pot : V → ℝ`. -/
def potentialFlow (V_pot : V → ℝ) : V → V → ℝ :=
  fun u v => if Γ.Adj u v then V_pot u - V_pot v else 0

theorem potentialFlow_antisymm (V_pot : V → ℝ) (u v : V) :
    potentialFlow Γ V_pot u v = - potentialFlow Γ V_pot v u := by
  unfold potentialFlow
  by_cases h : Γ.Adj u v
  · have hsymm := Γ.adj_symm h
    simp [h, hsymm]
  · have hsymm : ¬ Γ.Adj v u := fun h' => h (Γ.adj_symm h')
    simp [h, hsymm]

theorem potentialFlow_edge_support (V_pot : V → ℝ) (u v : V) (h : ¬ Γ.Adj u v) :
    potentialFlow Γ V_pot u v = 0 := by
  unfold potentialFlow
  simp [h]

/-- Potential flow packaged as a `Flow Γ`. -/
def toPotentialFlow (V_pot : V → ℝ) : Flow Γ where
  val := potentialFlow Γ V_pot
  antisymm := potentialFlow_antisymm Γ V_pot
  edge_support := potentialFlow_edge_support Γ V_pot

@[simp]
theorem toPotentialFlow_apply (V_pot : V → ℝ) (u v : V) :
    (toPotentialFlow Γ V_pot) u v = potentialFlow Γ V_pot u v := rfl

/-- Divergence of a potential flow equals the graph Laplacian action `L_Γ V_pot`. -/
theorem divergence_potentialFlow (V_pot : V → ℝ) (u : V) :
    divergence (potentialFlow Γ V_pot) u = (Γ.lapMatrix ℝ *ᵥ V_pot) u := by
  unfold divergence potentialFlow
  rw [SimpleGraph.lapMatrix, sub_mulVec, Pi.sub_apply]
  have h_split (v : V) :
      (if Γ.Adj u v then V_pot u - V_pot v else 0) =
        (if Γ.Adj u v then V_pot u else 0) - (if Γ.Adj u v then V_pot v else 0) := by
    split_ifs with h <;> ring
  simp_rw [h_split, sum_sub_distrib]
  congr 1
  · have h_deg : (∑ v : V, if Γ.Adj u v then V_pot u else 0) = (Γ.degree u : ℝ) * V_pot u := by
      have h_term (v : V) :
          (if Γ.Adj u v then V_pot u else 0) = (if Γ.Adj u v then (1 : ℝ) else 0) * V_pot u := by
        split_ifs with h <;> ring
      simp_rw [h_term, ← sum_mul]
      congr 1
      have h_set : (Finset.univ.filter fun v => Γ.Adj u v) = Γ.neighborFinset u := by
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      have h_sum : (∑ v : V, if Γ.Adj u v then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun v => Γ.Adj u v).card : ℝ) := by
        simp
      rw [h_sum, h_set, SimpleGraph.card_neighborFinset_eq_degree]
    rw [h_deg]
    have h_diag : (Γ.degMatrix ℝ *ᵥ V_pot) u = Γ.degMatrix ℝ u u * V_pot u := by
      rw [mulVec_apply, dotProduct]
      have h_other (v : V) (hne : v ≠ u) : Γ.degMatrix ℝ u v * V_pot v = 0 := by
        rw [SimpleGraph.degMatrix, diagonal_apply_ne _ hne.symm, zero_mul]
      have h_sum : (∑ v : V, Γ.degMatrix ℝ u v * V_pot v) = Γ.degMatrix ℝ u u * V_pot u := by
        rw [← add_sum_erase _ _ (mem_univ u)]
        have h_zero : (∑ x ∈ erase univ u, Γ.degMatrix ℝ u x * V_pot x) = 0 := by
          apply sum_eq_zero
          intro x hx
          exact h_other x (ne_of_mem_erase hx)
        rw [h_zero, add_zero]
      exact h_sum
    rw [h_diag, SimpleGraph.degMatrix, diagonal_apply_eq]
  · rw [mulVec_apply, dotProduct]
    apply sum_congr rfl
    intro v _
    simp [SimpleGraph.adjMatrix_apply]

theorem divergence_potentialFlow_fun (V_pot : V → ℝ) :
    divergence (potentialFlow Γ V_pot) = Γ.lapMatrix ℝ *ᵥ V_pot := by
  ext u
  exact divergence_potentialFlow Γ V_pot u

/-- Flow energy of a potential gradient flow equals the Dirichlet energy of the potential. -/
theorem flowEnergy_potentialFlow (V_pot : V → ℝ) :
    flowEnergy (potentialFlow Γ V_pot) = PaperB21.Spectral.dirichletEnergy Γ V_pot := by
  unfold flowEnergy potentialFlow
  have h_sq (u v : V) :
      (if Γ.Adj u v then V_pot u - V_pot v else 0) ^ 2 =
        if Γ.Adj u v then (V_pot u - V_pot v) ^ 2 else 0 := by
    split_ifs with h <;> ring
  simp_rw [h_sq]
  rw [PaperB21.Spectral.lapMatrix_quad_form_eq_edge_sum]

/-- Inner product of a potential flow with any flow equals twice `⟨V_pot, div j⟩`. -/
theorem potentialFlow_dot_flow (V_pot : V → ℝ) (j : Flow Γ) :
    (∑ u : V, ∑ v : V, potentialFlow Γ V_pot u v * j u v) =
      2 * ∑ u : V, V_pot u * divergence j u := by
  have h_term (u v : V) :
      potentialFlow Γ V_pot u v * j u v = (V_pot u - V_pot v) * j u v := by
    unfold potentialFlow
    by_cases h : Γ.Adj u v
    · simp [h]
    · simp [h, j.edge_support u v h]
  simp_rw [h_term]
  have h_split (u v : V) :
      (V_pot u - V_pot v) * j u v = V_pot u * j u v - V_pot v * j u v := by ring
  simp_rw [h_split, sum_sub_distrib]
  have h1 : (∑ u : V, ∑ v : V, V_pot u * j u v) = ∑ u : V, V_pot u * divergence j u := by
    apply sum_congr rfl
    intro u _
    rw [divergence, mul_sum]
  have h2 : (∑ u : V, ∑ v : V, V_pot v * j u v) = - ∑ u : V, V_pot u * divergence j u := by
    calc (∑ u : V, ∑ v : V, V_pot v * j u v)
      _ = ∑ v : V, ∑ u : V, V_pot v * j u v := sum_comm
      _ = ∑ v : V, ∑ u : V, - (V_pot v * j v u) := by
        apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _
        rw [j.antisymm u v]; ring
      _ = - ∑ v : V, ∑ u : V, V_pot v * j v u := by
        simp_rw [← sum_neg_distrib]
      _ = - ∑ v : V, V_pot v * (∑ u : V, j v u) := by
        simp_rw [← mul_sum]
      _ = - ∑ u : V, V_pot u * divergence j u := by rfl
  rw [h1, h2]
  ring

/-- Pointwise difference of two flows. -/
def subFlow (j1 j2 : Flow Γ) : Flow Γ where
  val := fun u v => j1 u v - j2 u v
  antisymm := by
    intro u v
    rw [j1.antisymm u v, j2.antisymm u v]
    ring
  edge_support := by
    intro u v h
    rw [j1.edge_support u v h, j2.edge_support u v h, sub_zero]

theorem divergence_subFlow (j1 j2 : Flow Γ) (u : V) :
    divergence (subFlow Γ j1 j2) u = divergence j1 u - divergence j2 u := by
  unfold divergence subFlow
  rw [← sum_sub_distrib]

/-- Thomson energy decomposition: for `div j = div j_V`, `E*(j) = E*(j_V) + E*(j - j_V)`. -/
theorem thomson_energy_decomposition (j : Flow Γ) (V_pot : V → ℝ)
    (hdiv : ∀ u : V, divergence j u = divergence (potentialFlow Γ V_pot) u) :
    flowEnergy j = flowEnergy (potentialFlow Γ V_pot) +
      flowEnergy (subFlow Γ j (toPotentialFlow Γ V_pot)) := by
  unfold flowEnergy
  let jV := toPotentialFlow Γ V_pot
  let w := subFlow Γ j jV
  have h_pt (u v : V) :
      (j u v) ^ 2 = (potentialFlow Γ V_pot u v) ^ 2 + (w u v) ^ 2 +
        2 * potentialFlow Γ V_pot u v * w u v := by
    have hj : j u v = potentialFlow Γ V_pot u v + w u v := by
      change j u v = potentialFlow Γ V_pot u v + (j u v - potentialFlow Γ V_pot u v)
      ring
    rw [hj]
    ring
  simp_rw [h_pt, sum_add_distrib]
  have h_cross : (∑ u : V, ∑ v : V, 2 * potentialFlow Γ V_pot u v * w u v) = 0 := by
    have h_const : (∑ u : V, ∑ v : V, 2 * potentialFlow Γ V_pot u v * w u v) =
        2 * (∑ u : V, ∑ v : V, potentialFlow Γ V_pot u v * w u v) := by
      simp_rw [mul_assoc, ← mul_sum]
    rw [h_const, potentialFlow_dot_flow Γ V_pot w]
    have h_div_w (u : V) : divergence w u = 0 := by
      rw [divergence_subFlow]
      have := hdiv u
      change divergence j u - divergence (potentialFlow Γ V_pot) u = 0
      linarith
    simp_rw [h_div_w, mul_zero, sum_const_zero, mul_zero]
  rw [h_cross, add_zero]
  ring

/-- Thomson's principle: any flow sharing the divergence of a potential flow has at least
the same flow energy. -/
theorem thomson_energy_minimization (j : Flow Γ) (V_pot : V → ℝ)
    (hdiv : ∀ u : V, divergence j u = divergence (potentialFlow Γ V_pot) u) :
    flowEnergy (potentialFlow Γ V_pot) ≤ flowEnergy j := by
  have h_decomp := thomson_energy_decomposition Γ j V_pot hdiv
  have h_nonneg := flowEnergy_nonneg (subFlow Γ j (toPotentialFlow Γ V_pot))
  linarith

end

end PaperB21.Electrical
