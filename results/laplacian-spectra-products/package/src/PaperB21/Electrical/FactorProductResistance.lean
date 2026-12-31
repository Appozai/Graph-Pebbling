import PaperB21.Electrical.StrictFiberContraction
import PaperB21.Spectral.CartesianProductPoisson
import PaperB21.Spectral.LaplacianEigensystemExists
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Factor-Eigensystem-Only and Unconditional Product Resistance Theorems

Derives the product Poisson equation, zero-mean gauge, attained Thomson minimum,
effective resistance subadditivity, and strict horizontal/vertical fiber contractions
from factor Laplacian eigensystems alone (without assuming any product eigensystem
or pre-existing product minimizer). Also provides unconditional graph-level corollaries
requiring only `G.Connected` and `H.Connected`, via `completeLaplacianEigensystemOfConnected`.
-/

open Finset Matrix PaperB21.Spectral

set_option maxHeartbeats 1000000

namespace PaperB21.Electrical

noncomputable section

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Convert a `CompleteLaplacianEigensystem` on `G` to a `CompleteFactorLaplacianEigensystem`. -/
def toCompleteFactorLeft {n : ℕ}
    (sys : CompleteLaplacianEigensystem n V G) :
    CompleteFactorLaplacianEigensystem n V G :=
  toCompleteFactorLaplacianEigensystem G sys

/-- Convert a `CompleteLaplacianEigensystem` on `H` to a `CompleteFactorLaplacianEigensystem`. -/
def toCompleteFactorRight {n : ℕ}
    (sys : CompleteLaplacianEigensystem n W H) :
    CompleteFactorLaplacianEigensystem n W H :=
  toCompleteFactorLaplacianEigensystem H sys

/-- Product Moore–Penrose pseudoinverse constructed from factor eigensystems only. -/
def factorProductQ {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H) : Matrix (V × W) (V × W) ℝ :=
  boxProdLaplacianPseudoInverseComplete G H
    (toCompleteFactorLeft G sysG) (toCompleteFactorRight H sysH)

/-- Product harmonic dipole potential constructed from factor eigensystems only. -/
def factorProductPotential {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) : V × W → ℝ :=
  factorProductQ G H sysG sysH *ᵥ stVector s t

/-- Two-terminal effective resistance on `G □ H` constructed from factor eigensystems only. -/
def factorProductResistance {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) : ℝ :=
  factorProductQ G H sysG sysH s s - 2 * factorProductQ G H sysG sysH s t +
    factorProductQ G H sysG sysH t t

theorem factorProductPotential_apply {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t x : V × W) :
    factorProductPotential G H sysG sysH s t x =
      factorProductQ G H sysG sysH x s - factorProductQ G H sysG sysH x t := by
  unfold factorProductPotential
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply]
  dsimp only [stVector]
  have h_term (y : V × W) :
      factorProductQ G H sysG sysH x y *
        ((if y = s then (1 : ℝ) else 0) - (if y = t then (1 : ℝ) else 0)) =
      (if y = s then factorProductQ G H sysG sysH x y else 0) -
        (if y = t then factorProductQ G H sysG sysH x y else 0) := by
    split_ifs <;> ring
  have hsum :
      (∑ y : V × W, factorProductQ G H sysG sysH x y *
        ((if y = s then (1 : ℝ) else 0) - (if y = t then (1 : ℝ) else 0))) =
      ∑ y : V × W,
        ((if y = s then factorProductQ G H sysG sysH x y else 0) -
          (if y = t then factorProductQ G H sysG sysH x y else 0)) := by
    apply Finset.sum_congr rfl
    intro y _
    exact h_term y
  rw [hsum, Finset.sum_sub_distrib]
  simp

theorem factorProductPotential_sub_eq_resistance {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) :
    factorProductPotential G H sysG sysH s t s -
      factorProductPotential G H sysG sysH s t t =
      factorProductResistance G H sysG sysH s t := by
  rw [factorProductPotential_apply, factorProductPotential_apply]
  have hQ := boxProdLaplacianPseudoInverseComplete_transpose G H
    (toCompleteFactorLeft G sysG) (toCompleteFactorRight H sysH)
  have hsymm : factorProductQ G H sysG sysH s t = factorProductQ G H sysG sysH t s := by
    have h := congrFun (congrFun hQ s) t
    simpa [factorProductQ, Matrix.transpose_apply] using h.symm
  unfold factorProductResistance
  rw [hsymm]
  ring

/-- Product Poisson equation from factor eigensystems alone. -/
theorem factorProductPotential_sol [Nonempty V] [Nonempty W] {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) :
    (G.boxProd H).lapMatrix ℝ *ᵥ factorProductPotential G H sysG sysH s t =
      stVector s t := by
  change (G.boxProd H).lapMatrix ℝ *ᵥ
      (boxProdLaplacianPseudoInverseComplete G H
        (toCompleteFactorLeft G sysG) (toCompleteFactorRight H sysH) *ᵥ
        stVector s t) = stVector s t
  exact (boxProd_source_sink_zeroMean_potential G H
    (toCompleteFactorLeft G sysG) (toCompleteFactorRight H sysH) s t).1

/-- Zero-mean gauge for the product dipole potential from factor eigensystems alone. -/
theorem factorProductPotential_zeroMean [Nonempty V] [Nonempty W] {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) :
    ∑ x : V × W, factorProductPotential G H sysG sysH s t x = 0 := by
  change ∑ x : V × W,
    (boxProdLaplacianPseudoInverseComplete G H
      (toCompleteFactorLeft G sysG) (toCompleteFactorRight H sysH) *ᵥ
      stVector s t) x = 0
  exact (boxProd_source_sink_zeroMean_potential G H
    (toCompleteFactorLeft G sysG) (toCompleteFactorRight H sysH) s t).2

/-- Gradient of the product dipole potential is a unit flow on `G □ H`. -/
theorem isUnitFlow_factorProductPotential [Nonempty V] [Nonempty W] {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) :
    IsUnitFlow (G.boxProd H)
      (toPotentialFlow (G.boxProd H) (factorProductPotential G H sysG sysH s t)) s t := by
  intro x
  change divergence (potentialFlow (G.boxProd H)
    (factorProductPotential G H sysG sysH s t)) x = stVector s t x
  rw [divergence_potentialFlow]
  exact congrFun (factorProductPotential_sol G H sysG sysH s t) x

/-- Energy of the product dipole gradient flow equals `factorProductResistance`. -/
theorem flowEnergy_factorProductPotential [Nonempty V] [Nonempty W] {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) :
    flowEnergy (potentialFlow (G.boxProd H)
      (factorProductPotential G H sysG sysH s t)) =
      factorProductResistance G H sysG sysH s t := by
  change flowEnergy (potentialFlow (G.boxProd H)
    (factorProductPotential G H sysG sysH s t)) = _
  rw [flowEnergy_potentialFlow]
  rw [dirichletEnergy_of_potential_sol (G.boxProd H)
    (factorProductPotential G H sysG sysH s t) s t
    (factorProductPotential_sol G H sysG sysH s t)]
  exact factorProductPotential_sub_eq_resistance G H sysG sysH s t

/-- Thomson lower bound on `G □ H` from factor eigensystems alone. -/
theorem factorProductResistance_le_unitFlow_energy [Nonempty V] [Nonempty W] {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) (j : Flow (G.boxProd H))
    (hj : IsUnitFlow (G.boxProd H) j s t) :
    factorProductResistance G H sysG sysH s t ≤ flowEnergy j := by
  have hdiv (x : V × W) :
      divergence j x = divergence (potentialFlow (G.boxProd H)
        (factorProductPotential G H sysG sysH s t)) x := by
    rw [hj x, divergence_potentialFlow]
    exact (congrFun (factorProductPotential_sol G H sysG sysH s t) x).symm
  have hmin := thomson_energy_minimization (G.boxProd H) j
    (factorProductPotential G H sysG sysH s t) hdiv
  change flowEnergy (potentialFlow (G.boxProd H)
    (factorProductPotential G H sysG sysH s t)) ≤ flowEnergy j at hmin
  rw [flowEnergy_factorProductPotential G H sysG sysH s t] at hmin
  exact hmin

/-- Exact attainment of the Thomson energy minimum on `G □ H` from factor eigensystems alone. -/
theorem factorProductResistance_attained [Nonempty V] [Nonempty W] {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s t : V × W) :
    ∃ j : Flow (G.boxProd H), IsUnitFlow (G.boxProd H) j s t ∧
      flowEnergy j = factorProductResistance G H sysG sysH s t := by
  refine ⟨toPotentialFlow (G.boxProd H)
    (factorProductPotential G H sysG sysH s t), ?_, ?_⟩
  · exact isUnitFlow_factorProductPotential G H sysG sysH s t
  · change flowEnergy (potentialFlow (G.boxProd H)
      (factorProductPotential G H sysG sysH s t)) = _
    exact flowEnergy_factorProductPotential G H sysG sysH s t

/-- Resistance subadditivity on `G □ H` from factor eigensystems alone. -/
theorem factorProductResistance_le_sum [Nonempty V] [Nonempty W]
    {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (s1 t1 : V) (s2 t2 : W) :
    factorProductResistance G H sysG sysH (s1, s2) (t1, t2) ≤
      effectiveResistance G sysG.toLaplacianEigensystem s1 t1 +
        effectiveResistance H sysH.toLaplacianEigensystem s2 t2 := by
  have hnG : 0 < nG := by
    have hcard := Fintype.card_pos_iff.mpr (inferInstance : Nonempty V)
    rw [sysG.card_eq] at hcard
    exact hcard
  have hnH : 0 < nH := by
    have hcard := Fintype.card_pos_iff.mpr (inferInstance : Nonempty W)
    rw [sysH.card_eq] at hcard
    exact hcard
  let jG := electricalFlow G sysG s1 t1
  let jH := electricalFlow H sysH s2 t2
  have hjG : IsUnitFlow G jG s1 t1 := isUnitFlow_electricalFlow G sysG hnG s1 t1
  have hjH : IsUnitFlow H jH s2 t2 := isUnitFlow_electricalFlow H sysH hnH s2 t2
  let jProd := toBoxProdFlow G H jG jH s2 t1
  have hjProd : IsUnitFlow (G.boxProd H) jProd (s1, s2) (t1, t2) :=
    isUnitFlow_boxProdFlow G H jG jH s1 t1 s2 t2 hjG hjH
  have hmin := factorProductResistance_le_unitFlow_energy G H sysG sysH
    (s1, s2) (t1, t2) jProd hjProd
  change factorProductResistance G H sysG sysH (s1, s2) (t1, t2) ≤
    flowEnergy (boxProdFlow G H jG jH s2 t1) at hmin
  rw [flowEnergy_boxProdFlow] at hmin
  rw [flowEnergy_electricalFlow G sysG hnG s1 t1,
      flowEnergy_electricalFlow H sysH hnH s2 t2] at hmin
  exact hmin

/-- Strict horizontal fiber contraction from factor eigensystems alone. -/
theorem factorProductResistance_lt_horizontal [Nonempty V] [Nonempty W]
    {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (hconnH : H.Connected) [Nontrivial W]
    (s t : V) (w : W) (hst : s ≠ t) :
    factorProductResistance G H sysG sysH (s, w) (t, w) <
      effectiveResistance G sysG.toLaplacianEigensystem s t := by
  have hnG : 0 < nG := by
    have hcard := Fintype.card_pos_iff.mpr (inferInstance : Nonempty V)
    rw [sysG.card_eq] at hcard
    exact hcard
  let jG := electricalFlow G sysG s t
  have hjG : IsUnitFlow G jG s t := isUnitFlow_electricalFlow G sysG hnG s t
  obtain ⟨b, hcurrent⟩ := exists_nonzero_edge_from_unitFlow G jG s t hjG hst
  have hadj : G.Adj s b := by
    by_contra h
    exact hcurrent (jG.edge_support s b h)
  obtain ⟨z, hwz⟩ := hconnH.preconnected.exists_adj_of_nontrivial w
  let Φ := factorProductPotential G H sysG sysH (s, w) (t, w)
  let jLift := toHorizontalSliceFlow G H jG w
  have hjLift : IsUnitFlow (G.boxProd H) jLift (s, w) (t, w) :=
    isUnitFlow_horizontalSlice G H jG s t w hjG
  have hnot : jLift ≠ toPotentialFlow (G.boxProd H) Φ :=
    horizontalSlice_ne_potentialFlow G H hadj hwz (H.ne_of_adj hwz) jG hcurrent Φ
  have hΦ : IsUnitFlow (G.boxProd H) (toPotentialFlow (G.boxProd H) Φ) (s, w) (t, w) := by
    simpa [Φ] using isUnitFlow_factorProductPotential G H sysG sysH (s, w) (t, w)
  have henergy := unitFlow_energy_gt_of_not_potentialFlow (G.boxProd H)
    jLift Φ (s, w) (t, w) hjLift hΦ hnot
  have hprodE : flowEnergy (potentialFlow (G.boxProd H) Φ) =
      factorProductResistance G H sysG sysH (s, w) (t, w) := by
    simpa [Φ] using flowEnergy_factorProductPotential G H sysG sysH (s, w) (t, w)
  change flowEnergy (potentialFlow (G.boxProd H) Φ) < flowEnergy jLift at henergy
  rw [hprodE] at henergy
  have hLiftE : flowEnergy jLift = flowEnergy jG := by
    change flowEnergy (horizontalSliceFlow jG w) = flowEnergy jG
    exact flowEnergy_horizontalSliceFlow G jG w
  rw [hLiftE, flowEnergy_electricalFlow G sysG hnG s t] at henergy
  exact henergy

/-- Strict vertical fiber contraction from factor eigensystems alone. -/
theorem factorProductResistance_lt_vertical [Nonempty V] [Nonempty W]
    {nG nH : ℕ}
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (hconnG : G.Connected) [Nontrivial V]
    (s t : W) (u : V) (hst : s ≠ t) :
    factorProductResistance G H sysG sysH (u, s) (u, t) <
      effectiveResistance H sysH.toLaplacianEigensystem s t := by
  have hnH : 0 < nH := by
    have hcard := Fintype.card_pos_iff.mpr (inferInstance : Nonempty W)
    rw [sysH.card_eq] at hcard
    exact hcard
  let jH := electricalFlow H sysH s t
  have hjH : IsUnitFlow H jH s t := isUnitFlow_electricalFlow H sysH hnH s t
  obtain ⟨z, hcurrent⟩ := exists_nonzero_edge_from_unitFlow H jH s t hjH hst
  have hadj : H.Adj s z := by
    by_contra h
    exact hcurrent (jH.edge_support s z h)
  obtain ⟨v, huv⟩ := hconnG.preconnected.exists_adj_of_nontrivial u
  let Φ := factorProductPotential G H sysG sysH (u, s) (u, t)
  let jLift := toVerticalSliceFlow G H jH u
  have hjLift : IsUnitFlow (G.boxProd H) jLift (u, s) (u, t) :=
    isUnitFlow_verticalSlice G H jH s t u hjH
  have hnot : jLift ≠ toPotentialFlow (G.boxProd H) Φ :=
    verticalSlice_ne_potentialFlow G H huv hadj (H.ne_of_adj hadj) jH hcurrent Φ
  have hΦ : IsUnitFlow (G.boxProd H) (toPotentialFlow (G.boxProd H) Φ) (u, s) (u, t) := by
    simpa [Φ] using isUnitFlow_factorProductPotential G H sysG sysH (u, s) (u, t)
  have henergy := unitFlow_energy_gt_of_not_potentialFlow (G.boxProd H)
    jLift Φ (u, s) (u, t) hjLift hΦ hnot
  have hprodE : flowEnergy (potentialFlow (G.boxProd H) Φ) =
      factorProductResistance G H sysG sysH (u, s) (u, t) := by
    simpa [Φ] using flowEnergy_factorProductPotential G H sysG sysH (u, s) (u, t)
  change flowEnergy (potentialFlow (G.boxProd H) Φ) < flowEnergy jLift at henergy
  rw [hprodE] at henergy
  have hLiftE : flowEnergy jLift = flowEnergy jH := by
    change flowEnergy (verticalSliceFlow jH u) = flowEnergy jH
    exact flowEnergy_verticalSliceFlow H jH u
  rw [hLiftE, flowEnergy_electricalFlow H sysH hnH s t] at henergy
  exact henergy

/-! ### Unconditional Connected-Graph Corollaries (Zero Spectral Hypotheses) -/

/-- Unconditional effective resistance subadditivity for any two finite nonempty connected graphs. -/
theorem connected_boxProd_resistance_le_sum [Nonempty V] [Nonempty W]
    (hG : G.Connected) (hH : H.Connected)
    (s1 t1 : V) (s2 t2 : W) :
    let sysG := completeLaplacianEigensystemOfConnected G hG
    let sysH := completeLaplacianEigensystemOfConnected H hH
    factorProductResistance G H sysG sysH (s1, s2) (t1, t2) ≤
      effectiveResistance G sysG.toLaplacianEigensystem s1 t1 +
        effectiveResistance H sysH.toLaplacianEigensystem s2 t2 :=
  factorProductResistance_le_sum G H
    (completeLaplacianEigensystemOfConnected G hG)
    (completeLaplacianEigensystemOfConnected H hH)
    s1 t1 s2 t2

/-- Unconditional strict horizontal fiber contraction for connected graphs with `|V(H)| ≥ 2`. -/
theorem connected_boxProd_resistance_lt_horizontal [Nonempty V] [Nonempty W] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected)
    (s t : V) (w : W) (hst : s ≠ t) :
    let sysG := completeLaplacianEigensystemOfConnected G hG
    let sysH := completeLaplacianEigensystemOfConnected H hH
    factorProductResistance G H sysG sysH (s, w) (t, w) <
      effectiveResistance G sysG.toLaplacianEigensystem s t :=
  factorProductResistance_lt_horizontal G H
    (completeLaplacianEigensystemOfConnected G hG)
    (completeLaplacianEigensystemOfConnected H hH)
    hH s t w hst

/-- Unconditional strict vertical fiber contraction for connected graphs with `|V(G)| ≥ 2`. -/
theorem connected_boxProd_resistance_lt_vertical [Nonempty V] [Nonempty W] [Nontrivial V]
    (hG : G.Connected) (hH : H.Connected)
    (s t : W) (u : V) (hst : s ≠ t) :
    let sysG := completeLaplacianEigensystemOfConnected G hG
    let sysH := completeLaplacianEigensystemOfConnected H hH
    factorProductResistance G H sysG sysH (u, s) (u, t) <
      effectiveResistance H sysH.toLaplacianEigensystem s t :=
  factorProductResistance_lt_vertical G H
    (completeLaplacianEigensystemOfConnected G hG)
    (completeLaplacianEigensystemOfConnected H hH)
    hG s t u hst

/-- Unconditional attained Thomson minimum for connected graphs. -/
theorem connected_boxProd_resistance_attained [Nonempty V] [Nonempty W]
    (hG : G.Connected) (hH : H.Connected)
    (s t : V × W) :
    let sysG := completeLaplacianEigensystemOfConnected G hG
    let sysH := completeLaplacianEigensystemOfConnected H hH
    (∃ j : Flow (G.boxProd H), IsUnitFlow (G.boxProd H) j s t ∧
      flowEnergy j = factorProductResistance G H sysG sysH s t) ∧
    (∀ j : Flow (G.boxProd H), IsUnitFlow (G.boxProd H) j s t →
      factorProductResistance G H sysG sysH s t ≤ flowEnergy j) :=
  ⟨factorProductResistance_attained G H
    (completeLaplacianEigensystemOfConnected G hG)
    (completeLaplacianEigensystemOfConnected H hH) s t,
   factorProductResistance_le_unitFlow_energy G H
    (completeLaplacianEigensystemOfConnected G hG)
    (completeLaplacianEigensystemOfConnected H hH) s t⟩

end

end PaperB21.Electrical
