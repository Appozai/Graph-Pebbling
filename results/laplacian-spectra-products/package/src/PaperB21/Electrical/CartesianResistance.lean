import PaperB21.Electrical.UnitFlows
import PaperB21.Electrical.EffectiveResistance
import PaperB21.Spectral.CartesianLaplacian
import PaperB21.Spectral.CartesianDirichlet
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Cartesian Product Unit Flows and Effective Resistance Subadditivity

Constructs horizontal and vertical slice flows and their orthogonal two-fiber sum
on `G.boxProd H`, proves effective resistance subadditivity and fiber contraction
bounds, and establishes the parallel-two-flow energy bound.
-/

open Finset Matrix PaperB21.Spectral

namespace PaperB21.Electrical

noncomputable section

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Horizontal slice flow on `G □ H` along fiber `w0 : W`. -/
def horizontalSliceFlow (j : V → V → ℝ) (w0 : W) : (V × W) → (V × W) → ℝ :=
  fun ⟨u, w⟩ ⟨u', w'⟩ => if w = w0 ∧ w' = w0 then j u u' else 0

theorem horizontalSliceFlow_antisymm (j : Flow G) (w0 : W) (x y : V × W) :
    horizontalSliceFlow j w0 x y = - horizontalSliceFlow j w0 y x := by
  rcases x with ⟨u, w⟩
  rcases y with ⟨u', w'⟩
  unfold horizontalSliceFlow
  by_cases h : w = w0 ∧ w' = w0
  · have h_rev : w' = w0 ∧ w = w0 := ⟨h.2, h.1⟩
    simp [h, h_rev]
    exact j.antisymm u u'
  · have h_rev : ¬ (w' = w0 ∧ w = w0) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h_rev]

theorem horizontalSliceFlow_edge_support (j : Flow G) (w0 : W) (x y : V × W)
    (h : ¬ (G.boxProd H).Adj x y) : horizontalSliceFlow j w0 x y = 0 := by
  rcases x with ⟨u, w⟩
  rcases y with ⟨u', w'⟩
  unfold horizontalSliceFlow
  by_cases hw : w = w0 ∧ w' = w0
  · simp only [hw]
    have h_not_adj : ¬ G.Adj u u' := by
      intro hadj
      have h_box : (G.boxProd H).Adj (u, w) (u', w') := by
        rw [hw.1, hw.2]
        exact SimpleGraph.boxProd_adj_left.mpr hadj
      exact h h_box
    exact j.edge_support u u' h_not_adj
  · simp [hw]

/-- Horizontal slice flow packaged as a `Flow (G.boxProd H)`. -/
def toHorizontalSliceFlow (j : Flow G) (w0 : W) : Flow (G.boxProd H) where
  val := horizontalSliceFlow j w0
  antisymm := horizontalSliceFlow_antisymm G j w0
  edge_support := horizontalSliceFlow_edge_support G H j w0

theorem divergence_horizontalSliceFlow (j : Flow G) (w0 : W) (u : V) (w : W) :
    divergence (horizontalSliceFlow j w0) (u, w) =
      if w = w0 then divergence j u else 0 := by
  unfold divergence horizontalSliceFlow
  rw [Fintype.sum_prod_type]
  by_cases hw : w = w0 <;> simp [hw]

theorem flowEnergy_horizontalSliceFlow (j : Flow G) (w0 : W) :
    flowEnergy (horizontalSliceFlow j w0) = flowEnergy j := by
  unfold flowEnergy
  congr 1
  rw [Fintype.sum_prod_type]
  have h_inner (u : V) (w : W) :
      (∑ y : V × W, (horizontalSliceFlow j w0 (u, w) y) ^ 2) =
        if w = w0 then ∑ u' : V, (j u u') ^ 2 else 0 := by
    rw [Fintype.sum_prod_type]
    have h_term (u' : V) (w' : W) :
        (horizontalSliceFlow j w0 (u, w) (u', w')) ^ 2 =
          if w = w0 then (if w' = w0 then (j u u') ^ 2 else 0) else 0 := by
      dsimp [horizontalSliceFlow]
      by_cases hw : w = w0 <;> by_cases hw' : w' = w0 <;> simp [hw, hw']
    simp_rw [h_term]
    by_cases hw : w = w0
    · simp [hw]
    · simp [hw]
  simp_rw [h_inner]
  have h_outer (u : V) :
      (∑ w : W, if w = w0 then ∑ u' : V, j u u' ^ 2 else 0) = ∑ u' : V, j u u' ^ 2 := by
    simp
  simp_rw [h_outer]

/-- Vertical slice flow on `G □ H` along fiber `u0 : V`. -/
def verticalSliceFlow (j : W → W → ℝ) (u0 : V) : (V × W) → (V × W) → ℝ :=
  fun ⟨u, w⟩ ⟨u', w'⟩ => if u = u0 ∧ u' = u0 then j w w' else 0

theorem verticalSliceFlow_antisymm (j : Flow H) (u0 : V) (x y : V × W) :
    verticalSliceFlow j u0 x y = - verticalSliceFlow j u0 y x := by
  rcases x with ⟨u, w⟩
  rcases y with ⟨u', w'⟩
  unfold verticalSliceFlow
  by_cases h : u = u0 ∧ u' = u0
  · have h_rev : u' = u0 ∧ u = u0 := ⟨h.2, h.1⟩
    simp [h, h_rev]
    exact j.antisymm w w'
  · have h_rev : ¬ (u' = u0 ∧ u = u0) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h_rev]

theorem verticalSliceFlow_edge_support (j : Flow H) (u0 : V) (x y : V × W)
    (h : ¬ (G.boxProd H).Adj x y) : verticalSliceFlow j u0 x y = 0 := by
  rcases x with ⟨u, w⟩
  rcases y with ⟨u', w'⟩
  unfold verticalSliceFlow
  by_cases hu : u = u0 ∧ u' = u0
  · simp only [hu]
    have h_not_adj : ¬ H.Adj w w' := by
      intro hadj
      have h_box : (G.boxProd H).Adj (u, w) (u', w') := by
        rw [hu.1, hu.2]
        exact SimpleGraph.boxProd_adj_right.mpr hadj
      exact h h_box
    exact j.edge_support w w' h_not_adj
  · simp [hu]

/-- Vertical slice flow packaged as a `Flow (G.boxProd H)`. -/
def toVerticalSliceFlow (j : Flow H) (u0 : V) : Flow (G.boxProd H) where
  val := verticalSliceFlow j u0
  antisymm := verticalSliceFlow_antisymm H j u0
  edge_support := verticalSliceFlow_edge_support G H j u0

theorem divergence_verticalSliceFlow (j : Flow H) (u0 : V) (u : V) (w : W) :
    divergence (verticalSliceFlow j u0) (u, w) =
      if u = u0 then divergence j w else 0 := by
  unfold divergence verticalSliceFlow
  rw [Fintype.sum_prod_type]
  by_cases hu : u = u0 <;> simp [hu]

theorem flowEnergy_verticalSliceFlow (j : Flow H) (u0 : V) :
    flowEnergy (verticalSliceFlow j u0) = flowEnergy j := by
  unfold flowEnergy
  congr 1
  rw [Fintype.sum_prod_type]
  have h_inner (u : V) (w : W) :
      (∑ y : V × W, (verticalSliceFlow j u0 (u, w) y) ^ 2) =
        if u = u0 then ∑ w' : W, (j w w') ^ 2 else 0 := by
    rw [Fintype.sum_prod_type]
    have h_term (u' : V) (w' : W) :
        (verticalSliceFlow j u0 (u, w) (u', w')) ^ 2 =
          if u = u0 then (if u' = u0 then (j w w') ^ 2 else 0) else 0 := by
      dsimp [verticalSliceFlow]
      by_cases hu : u = u0 <;> by_cases hu' : u' = u0 <;> simp [hu, hu']
    simp_rw [h_term]
    by_cases hu : u = u0
    · simp [hu]
    · simp [hu]
  simp_rw [h_inner]
  rw [sum_comm]
  have h_outer (w : W) :
      (∑ u : V, if u = u0 then ∑ w' : W, j w w' ^ 2 else 0) = ∑ w' : W, j w w' ^ 2 := by
    simp
  simp_rw [h_outer]

/-- Two-fiber product flow routing horizontally along `G × {s2}` and vertically along `{t1} × H`. -/
def boxProdFlow (jG : Flow G) (jH : Flow H) (s2 : W) (t1 : V) : (V × W) → (V × W) → ℝ :=
  fun x y => horizontalSliceFlow jG s2 x y + verticalSliceFlow jH t1 x y

theorem boxProdFlow_antisymm (jG : Flow G) (jH : Flow H) (s2 : W) (t1 : V) (x y : V × W) :
    boxProdFlow G H jG jH s2 t1 x y = - boxProdFlow G H jG jH s2 t1 y x := by
  unfold boxProdFlow
  rw [horizontalSliceFlow_antisymm G jG s2 x y, verticalSliceFlow_antisymm H jH t1 x y]
  ring

theorem boxProdFlow_edge_support (jG : Flow G) (jH : Flow H) (s2 : W) (t1 : V) (x y : V × W)
    (h : ¬ (G.boxProd H).Adj x y) : boxProdFlow G H jG jH s2 t1 x y = 0 := by
  unfold boxProdFlow
  rw [horizontalSliceFlow_edge_support G H jG s2 x y h,
      verticalSliceFlow_edge_support G H jH t1 x y h,
      add_zero]

/-- Two-fiber product flow packaged as a `Flow (G.boxProd H)`. -/
def toBoxProdFlow (jG : Flow G) (jH : Flow H) (s2 : W) (t1 : V) : Flow (G.boxProd H) where
  val := boxProdFlow G H jG jH s2 t1
  antisymm := boxProdFlow_antisymm G H jG jH s2 t1
  edge_support := boxProdFlow_edge_support G H jG jH s2 t1

@[simp]
theorem toBoxProdFlow_apply (jG : Flow G) (jH : Flow H) (s2 : W) (t1 : V) (x y : V × W) :
    (toBoxProdFlow G H jG jH s2 t1) x y = boxProdFlow G H jG jH s2 t1 x y := rfl

theorem divergence_boxProdFlow (jG : Flow G) (jH : Flow H) (s2 : W) (t1 : V) (u : V) (w : W) :
    divergence (boxProdFlow G H jG jH s2 t1) (u, w) =
      (if w = s2 then divergence jG u else 0) +
        (if u = t1 then divergence jH w else 0) := by
  have h_sum : divergence (boxProdFlow G H jG jH s2 t1) (u, w) =
      divergence (horizontalSliceFlow jG s2) (u, w) +
      divergence (verticalSliceFlow jH t1) (u, w) := by
    unfold divergence boxProdFlow
    exact sum_add_distrib
  rw [h_sum, divergence_horizontalSliceFlow, divergence_verticalSliceFlow]

/-- The two-fiber product flow is a unit `(s1, s2)`-to-`(t1, t2)` flow on `G □ H`. -/
theorem isUnitFlow_boxProdFlow (jG : Flow G) (jH : Flow H)
    (s1 t1 : V) (s2 t2 : W)
    (hjG : IsUnitFlow G jG s1 t1) (hjH : IsUnitFlow H jH s2 t2) :
    IsUnitFlow (G.boxProd H) (toBoxProdFlow G H jG jH s2 t1) (s1, s2) (t1, t2) := by
  intro ⟨u, w⟩
  change divergence (boxProdFlow G H jG jH s2 t1) (u, w) = stVector (s1, s2) (t1, t2) (u, w)
  rw [divergence_boxProdFlow]
  rw [hjG u, hjH w]
  unfold stVector
  have h_split1 :
      (if w = s2 then ((if u = s1 then (1 : ℝ) else 0) - (if u = t1 then (1 : ℝ) else 0)) else 0) =
      (if w = s2 then (if u = s1 then (1 : ℝ) else 0) else 0) -
        (if w = s2 then (if u = t1 then (1 : ℝ) else 0) else 0) := by
    split_ifs <;> ring
  have h_split2 :
      (if u = t1 then ((if w = s2 then (1 : ℝ) else 0) - (if w = t2 then (1 : ℝ) else 0)) else 0) =
      (if u = t1 then (if w = s2 then (1 : ℝ) else 0) else 0) -
        (if u = t1 then (if w = t2 then (1 : ℝ) else 0) else 0) := by
    split_ifs <;> ring
  rw [h_split1, h_split2]
  have h_cancel : (if w = s2 then (if u = t1 then (1 : ℝ) else 0) else 0) =
      (if u = t1 then (if w = s2 then (1 : ℝ) else 0) else 0) := by
    split_ifs <;> ring
  have h_s : (if w = s2 then (if u = s1 then (1 : ℝ) else 0) else 0) =
      if (u, w) = (s1, s2) then (1 : ℝ) else 0 := by
    by_cases h : (u, w) = (s1, s2)
    · have hu : u = s1 := congr_arg Prod.fst h
      have hw : w = s2 := congr_arg Prod.snd h
      simp [h, hu, hw]
    · have h_not : ¬ (w = s2 ∧ u = s1) := fun ⟨hw, hu⟩ => h (Prod.ext hu hw)
      by_cases hw : w = s2
      · simp [h, hw, show ¬ u = s1 from fun hu => h_not ⟨hw, hu⟩]
      · simp [h, hw]
  have h_t : (if u = t1 then (if w = t2 then (1 : ℝ) else 0) else 0) =
      if (u, w) = (t1, t2) then (1 : ℝ) else 0 := by
    by_cases h : (u, w) = (t1, t2)
    · have hu : u = t1 := congr_arg Prod.fst h
      have hw : w = t2 := congr_arg Prod.snd h
      simp [h, hu, hw]
    · have h_not : ¬ (u = t1 ∧ w = t2) := fun ⟨hu, hw⟩ => h (Prod.ext hu hw)
      by_cases hu : u = t1
      · simp [h, hu, show ¬ w = t2 from fun hw => h_not ⟨hu, hw⟩]
      · simp [h, hu]
  rw [h_cancel, h_s, h_t]
  ring

theorem horizontal_mul_vertical_zero (jG : Flow G) (jH : Flow H) (s2 : W) (t1 : V) (x y : V × W) :
    horizontalSliceFlow jG s2 x y * verticalSliceFlow jH t1 x y = 0 := by
  rcases x with ⟨u, w⟩
  rcases y with ⟨u', w'⟩
  dsimp [horizontalSliceFlow, verticalSliceFlow]
  by_cases hu : u = u'
  · subst hu
    have : jG u u = 0 := flow_self_zero G jG u
    simp [this]
  · have hu_not : ¬ (u = t1 ∧ u' = t1) := fun ⟨h1, h2⟩ => hu (h1.trans h2.symm)
    simp [hu_not]

/-- Exact energy additivity of orthogonal horizontal and vertical slice flows. -/
theorem flowEnergy_boxProdFlow (jG : Flow G) (jH : Flow H) (s2 : W) (t1 : V) :
    flowEnergy (boxProdFlow G H jG jH s2 t1) = flowEnergy jG + flowEnergy jH := by
  unfold flowEnergy
  have h_pt (x y : V × W) :
      (boxProdFlow G H jG jH s2 t1 x y) ^ 2 =
        (horizontalSliceFlow jG s2 x y) ^ 2 + (verticalSliceFlow jH t1 x y) ^ 2 := by
    unfold boxProdFlow
    have h_cross : horizontalSliceFlow jG s2 x y * verticalSliceFlow jH t1 x y = 0 :=
      horizontal_mul_vertical_zero G H jG jH s2 t1 x y
    nlinarith
  simp_rw [h_pt, sum_add_distrib, mul_add]
  have h_h := flowEnergy_horizontalSliceFlow G jG s2
  have h_v := flowEnergy_verticalSliceFlow H jH t1
  unfold flowEnergy at h_h h_v
  rw [h_h, h_v]

/-- Universal effective resistance subadditivity (with supplied product eigensystem). -/
theorem boxProd_effectiveResistance_le [Nonempty V] [Nonempty W]
    {nG nH : ℕ} (hnG : 0 < nG) (hnH : 0 < nH)
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (sysGH : CompleteLaplacianEigensystem (nG * nH) (V × W) (G.boxProd H))
    (s1 t1 : V) (s2 t2 : W) :
    effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (s1, s2) (t1, t2) ≤
      effectiveResistance G sysG.toLaplacianEigensystem s1 t1 +
      effectiveResistance H sysH.toLaplacianEigensystem s2 t2 := by
  let jG := electricalFlow G sysG s1 t1
  let jH := electricalFlow H sysH s2 t2
  have hjG : IsUnitFlow G jG s1 t1 := isUnitFlow_electricalFlow G sysG hnG s1 t1
  have hjH : IsUnitFlow H jH s2 t2 := isUnitFlow_electricalFlow H sysH hnH s2 t2
  let jProd := toBoxProdFlow G H jG jH s2 t1
  have hjProd : IsUnitFlow (G.boxProd H) jProd (s1, s2) (t1, t2) :=
    isUnitFlow_boxProdFlow G H jG jH s1 t1 s2 t2 hjG hjH
  have h_prod_pos : 0 < nG * nH := Nat.mul_pos hnG hnH
  have h_thomson := thomson_effectiveResistance_le (G.boxProd H) sysGH h_prod_pos
    (s1, s2) (t1, t2) jProd hjProd
  have h_energy : flowEnergy jProd = flowEnergy jG + flowEnergy jH := by
    change flowEnergy (boxProdFlow G H jG jH s2 t1) = flowEnergy jG + flowEnergy jH
    exact flowEnergy_boxProdFlow G H jG jH s2 t1
  rw [flowEnergy_electricalFlow G sysG hnG s1 t1] at h_energy
  rw [flowEnergy_electricalFlow H sysH hnH s2 t2] at h_energy
  linarith

/-- Horizontal fiber resistance contraction (with supplied product eigensystem). -/
theorem horizontal_fiber_resistance_le [Nonempty V] [Nonempty W]
    {nG nH : ℕ} (hnG : 0 < nG) (hnH : 0 < nH)
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (sysGH : CompleteLaplacianEigensystem (nG * nH) (V × W) (G.boxProd H))
    (s1 t1 : V) (w : W) :
    effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (s1, w) (t1, w) ≤
      effectiveResistance G sysG.toLaplacianEigensystem s1 t1 := by
  have h := boxProd_effectiveResistance_le G H hnG hnH sysG sysH sysGH s1 t1 w w
  rw [effectiveResistance_self H sysH.toLaplacianEigensystem w, add_zero] at h
  exact h

/-- Vertical fiber resistance contraction (with supplied product eigensystem). -/
theorem vertical_fiber_resistance_le [Nonempty V] [Nonempty W]
    {nG nH : ℕ} (hnG : 0 < nG) (hnH : 0 < nH)
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (sysGH : CompleteLaplacianEigensystem (nG * nH) (V × W) (G.boxProd H))
    (u : V) (s2 t2 : W) :
    effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (u, s2) (u, t2) ≤
      effectiveResistance H sysH.toLaplacianEigensystem s2 t2 := by
  have h := boxProd_effectiveResistance_le G H hnG hnH sysG sysH sysGH u u s2 t2
  rw [effectiveResistance_self G sysG.toLaplacianEigensystem u, zero_add] at h
  exact h

/-- Pointwise average of two flows. -/
def avgTwoFlows (j1 j2 : Flow G) : Flow G where
  val := fun u v => (1 / 2 : ℝ) * (j1 u v + j2 u v)
  antisymm := by
    intro u v
    rw [j1.antisymm u v, j2.antisymm u v]
    ring
  edge_support := by
    intro u v h
    rw [j1.edge_support u v h, j2.edge_support u v h]
    ring

theorem divergence_avgTwoFlows (j1 j2 : Flow G) (u : V) :
    divergence (avgTwoFlows G j1 j2) u = (1 / 2 : ℝ) * (divergence j1 u + divergence j2 u) := by
  unfold divergence avgTwoFlows
  dsimp
  rw [← mul_sum, sum_add_distrib]

theorem isUnitFlow_avgTwoFlows (j1 j2 : Flow G) (s t : V)
    (hj1 : IsUnitFlow G j1 s t) (hj2 : IsUnitFlow G j2 s t) :
    IsUnitFlow G (avgTwoFlows G j1 j2) s t := by
  intro u
  rw [divergence_avgTwoFlows, hj1 u, hj2 u]
  ring

theorem flowEnergy_avgTwoFlows_of_disjoint (j1 j2 : Flow G)
    (h_disjoint : ∀ u v, j1 u v ≠ 0 → j2 u v = 0) :
    flowEnergy (avgTwoFlows G j1 j2) = (1 / 4 : ℝ) * flowEnergy j1 + (1 / 4 : ℝ) * flowEnergy j2 := by
  unfold flowEnergy avgTwoFlows
  dsimp
  have h_pt (u v : V) :
      ((1 / 2 : ℝ) * (j1 u v + j2 u v)) ^ 2 =
        (1 / 4 : ℝ) * (j1 u v) ^ 2 + (1 / 4 : ℝ) * (j2 u v) ^ 2 := by
    by_cases h : j1 u v = 0
    · simp [h]
      ring
    · have h2 : j2 u v = 0 := h_disjoint u v h
      simp [h2]
      ring
  simp_rw [h_pt, sum_add_distrib]
  have h_pull1 :
      (∑ u : V, ∑ v : V, (1 / 4 : ℝ) * (j1 u v) ^ 2) =
        (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, (j1 u v) ^ 2 := by
    simp_rw [← mul_sum]
  have h_pull2 :
      (∑ u : V, ∑ v : V, (1 / 4 : ℝ) * (j2 u v) ^ 2) =
        (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, (j2 u v) ^ 2 := by
    simp_rw [← mul_sum]
  rw [h_pull1, h_pull2]
  ring

/-- Two edge-disjoint unit `s`-`t` flows of energy at most `E0` certify `R_eff(s, t) ≤ E0 / 2`. -/
theorem parallel_two_flow_resistance_bound [Nonempty V]
    {n : ℕ} (hn : 0 < n) (sys : CompleteLaplacianEigensystem n V G)
    (s t : V) (j1 j2 : Flow G)
    (hj1 : IsUnitFlow G j1 s t) (hj2 : IsUnitFlow G j2 s t)
    (h_disjoint : ∀ u v, j1 u v ≠ 0 → j2 u v = 0)
    (E0 : ℝ) (hE1 : flowEnergy j1 ≤ E0) (hE2 : flowEnergy j2 ≤ E0) :
    effectiveResistance G sys.toLaplacianEigensystem s t ≤ E0 / 2 := by
  let jAvg := avgTwoFlows G j1 j2
  have hjAvg : IsUnitFlow G jAvg s t := isUnitFlow_avgTwoFlows G j1 j2 s t hj1 hj2
  have h_thomson := thomson_effectiveResistance_le G sys hn s t jAvg hjAvg
  have h_energy := flowEnergy_avgTwoFlows_of_disjoint G j1 j2 h_disjoint
  have h_bound : flowEnergy jAvg ≤ E0 / 2 := by
    rw [h_energy]
    linarith
  exact h_thomson.trans h_bound

end

end PaperB21.Electrical
