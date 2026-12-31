import PaperB21.Electrical.CartesianResistance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Rectangle Obstruction and Strict Fiber Resistance Contraction

Shows via a four-cycle rectangle obstruction that a nonzero single-fiber flow on
`G.boxProd H` can never coincide with a product potential gradient flow whenever
the opposite factor supplies an incident edge. Concludes strict inequality for
effective resistance along horizontal and vertical fibers.
-/

open Finset Matrix PaperB21.Spectral

namespace PaperB21.Electrical

noncomputable section

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Directed unit current along the cyclic orientation of a Cartesian rectangle. -/
def rectangleForward (a b : V) (w z : W) (x y : V × W) : ℝ :=
  (if x = (a, w) ∧ y = (b, w) then 1 else 0) +
  (if x = (b, w) ∧ y = (b, z) then 1 else 0) +
  (if x = (b, z) ∧ y = (a, z) then 1 else 0) +
  (if x = (a, z) ∧ y = (a, w) then 1 else 0)

/-- Signed unit circulation around the four edges of a Cartesian rectangle. -/
def rectangleCycle (a b : V) (w z : W) (x y : V × W) : ℝ :=
  rectangleForward a b w z x y - rectangleForward a b w z y x

theorem rectangleCycle_antisymm (a b : V) (w z : W) (x y : V × W) :
    rectangleCycle a b w z x y = - rectangleCycle a b w z y x := by
  unfold rectangleCycle
  ring

theorem rectangleCycle_divergence (a b : V) (w z : W)
    (hab : a ≠ b) (hwz : w ≠ z) (x : V × W) :
    divergence (rectangleCycle a b w z) x = 0 := by
  unfold divergence rectangleCycle
  rw [Finset.sum_sub_distrib]
  by_cases hA : x = (a, w)
  · subst x
    simp [rectangleForward, hab, hab.symm, hwz, hwz.symm, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · by_cases hB : x = (b, w)
    · subst x
      simp [rectangleForward, hab, hab.symm, hwz, hwz.symm, Finset.sum_ite_eq, Finset.sum_ite_eq']
    · by_cases hC : x = (b, z)
      · subst x
        simp [rectangleForward, hab, hab.symm, hwz, hwz.symm, Finset.sum_ite_eq, Finset.sum_ite_eq']
      · by_cases hD : x = (a, z)
        · subst x
          simp [rectangleForward, hab, hab.symm, hwz, hwz.symm, Finset.sum_ite_eq, Finset.sum_ite_eq']
        · simp [rectangleForward, hA, hB, hC, hD]

/-- Rectangle circulation packaged as an edge-supported product flow. -/
def toRectangleCycleFlow (hab : G.Adj a b) (hwz : H.Adj w z) : Flow (G.boxProd H) where
  val := rectangleCycle a b w z
  antisymm := rectangleCycle_antisymm a b w z
  edge_support := by
    intro x y hxy
    unfold rectangleCycle rectangleForward
    have hAB : (G.boxProd H).Adj (a, w) (b, w) := SimpleGraph.boxProd_adj_left.mpr hab
    have hBC : (G.boxProd H).Adj (b, w) (b, z) := SimpleGraph.boxProd_adj_right.mpr hwz
    have hCD : (G.boxProd H).Adj (b, z) (a, z) :=
      SimpleGraph.boxProd_adj_left.mpr (G.adj_symm hab)
    have hDA : (G.boxProd H).Adj (a, z) (a, w) :=
      SimpleGraph.boxProd_adj_right.mpr (H.adj_symm hwz)
    split_ifs <;> simp_all

@[simp]
theorem toRectangleCycleFlow_apply (hab : G.Adj a b) (hwz : H.Adj w z) (x y : V × W) :
    toRectangleCycleFlow G H hab hwz x y = rectangleCycle a b w z x y := rfl

/-- A nonzero horizontal fiber flow cannot be a product potential flow when the second
factor supplies an adjacent vertex `z` to `w`. -/
theorem horizontalSlice_ne_potentialFlow (hab : G.Adj a b) (hwz : H.Adj w z)
    (hwz_ne : w ≠ z) (j : Flow G) (hcurrent : j a b ≠ 0)
    (φ : V × W → ℝ) :
    toHorizontalSliceFlow G H j w ≠ toPotentialFlow (G.boxProd H) φ := by
  intro heq
  have hbc := congrArg (fun f : Flow (G.boxProd H) => f (b, w) (b, z)) heq
  have hcd := congrArg (fun f : Flow (G.boxProd H) => f (b, z) (a, z)) heq
  have hda := congrArg (fun f : Flow (G.boxProd H) => f (a, z) (a, w)) heq
  have habv := congrArg (fun f : Flow (G.boxProd H) => f (a, w) (b, w)) heq
  change horizontalSliceFlow j w (b, w) (b, z) =
    potentialFlow (G.boxProd H) φ (b, w) (b, z) at hbc
  change horizontalSliceFlow j w (b, z) (a, z) =
    potentialFlow (G.boxProd H) φ (b, z) (a, z) at hcd
  change horizontalSliceFlow j w (a, z) (a, w) =
    potentialFlow (G.boxProd H) φ (a, z) (a, w) at hda
  change horizontalSliceFlow j w (a, w) (b, w) =
    potentialFlow (G.boxProd H) φ (a, w) (b, w) at habv
  simp [horizontalSliceFlow, potentialFlow, hwz_ne, hwz_ne.symm, hwz, hab,
    G.adj_symm hab, H.adj_symm hwz] at hbc hcd hda habv
  have hbc' : (0 : ℝ) = φ (b, w) - φ (b, z) := hbc
  have hcd' : (0 : ℝ) = φ (b, z) - φ (a, z) := hcd
  have hda' : (0 : ℝ) = φ (a, z) - φ (a, w) := hda
  have hab' : j a b = φ (a, w) - φ (b, w) := habv
  have hφ : φ (a, w) = φ (b, w) := by
    calc
      φ (a, w) = φ (a, z) := by linarith [hda']
      _ = φ (b, z) := by linarith [hcd']
      _ = φ (b, w) := by linarith [hbc']
  have hz : j a b = 0 := by rw [hab']; simp [hφ]
  exact hcurrent hz

/-- Vertical version of the rectangle obstruction. -/
theorem verticalSlice_ne_potentialFlow (hab : G.Adj a b) (hwz : H.Adj w z)
    (hwz_ne : w ≠ z) (j : Flow H) (hcurrent : j w z ≠ 0)
    (φ : V × W → ℝ) :
    toVerticalSliceFlow G H j a ≠ toPotentialFlow (G.boxProd H) φ := by
  intro heq
  have hbc := congrArg (fun f : Flow (G.boxProd H) => f (a, z) (b, z)) heq
  have hcd := congrArg (fun f : Flow (G.boxProd H) => f (b, z) (b, w)) heq
  have hda := congrArg (fun f : Flow (G.boxProd H) => f (b, w) (a, w)) heq
  have habv := congrArg (fun f : Flow (G.boxProd H) => f (a, w) (a, z)) heq
  change verticalSliceFlow j a (a, z) (b, z) =
    potentialFlow (G.boxProd H) φ (a, z) (b, z) at hbc
  change verticalSliceFlow j a (b, z) (b, w) =
    potentialFlow (G.boxProd H) φ (b, z) (b, w) at hcd
  change verticalSliceFlow j a (b, w) (a, w) =
    potentialFlow (G.boxProd H) φ (b, w) (a, w) at hda
  change verticalSliceFlow j a (a, w) (a, z) =
    potentialFlow (G.boxProd H) φ (a, w) (a, z) at habv
  simp [verticalSliceFlow, potentialFlow, hwz_ne, hwz_ne.symm, hwz, hab,
    G.adj_symm hab, H.adj_symm hwz, G.ne_of_adj hab,
    G.ne_of_adj (G.adj_symm hab)] at hbc hcd hda habv
  have hbc' : (0 : ℝ) = φ (a, z) - φ (b, z) := hbc
  have hcd' : (0 : ℝ) = φ (b, z) - φ (b, w) := hcd
  have hda' : (0 : ℝ) = φ (b, w) - φ (a, w) := hda
  have hab' : j w z = φ (a, w) - φ (a, z) := habv
  have hφ : φ (a, w) = φ (a, z) := by
    calc
      φ (a, w) = φ (b, w) := by linarith [hda']
      _ = φ (b, z) := by linarith [hcd']
      _ = φ (a, z) := by linarith [hbc']
  have hz : j w z = 0 := by rw [hab']; simp [hφ]
  exact hcurrent hz

/-- Any flow with a nonzero coordinate has strictly positive Thomson energy. -/
theorem flowEnergy_pos_of_ne {X : Type*} [Fintype X] [DecidableEq X]
    (Γ : SimpleGraph X) [DecidableRel Γ.Adj] (j : Flow Γ)
    (hne : ∃ x y, j x y ≠ 0) : 0 < flowEnergy j := by
  rcases hne with ⟨x, y, hxy⟩
  have hsquare : 0 < (j x y) ^ 2 := sq_pos_of_ne_zero hxy
  have hinner_nonneg (u : X) : 0 ≤ ∑ v : X, (j u v) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg (j u v)
  have hinner : (j x y) ^ 2 ≤ ∑ v : X, (j x v) ^ 2 :=
    Finset.single_le_sum (fun v _ => sq_nonneg (j x v)) (Finset.mem_univ y)
  have houter :
      (∑ v : X, (j x v) ^ 2) ≤ ∑ u : X, ∑ v : X, (j u v) ^ 2 :=
    Finset.single_le_sum (fun u _ => hinner_nonneg u) (Finset.mem_univ x)
  have hsum : 0 < ∑ u : X, ∑ v : X, (j u v) ^ 2 :=
    lt_of_lt_of_le hsquare (le_trans hinner houter)
  unfold flowEnergy
  nlinarith [show (0 : ℝ) < 1 / 2 by norm_num]

theorem flow_extensional {X : Type*} {Γ : SimpleGraph X} [DecidableRel Γ.Adj]
    {j k : Flow Γ} (h : ∀ x y, j x y = k x y) : j = k := by
  cases j with
  | mk jv ja js =>
    cases k with
    | mk kv ka ks =>
      have hv : jv = kv := funext fun x => funext fun y => h x y
      subst kv
      congr

/-- Any unit flow distinct from the unit potential flow has strictly larger energy. -/
theorem unitFlow_energy_gt_of_not_potentialFlow {X : Type*} [Fintype X] [DecidableEq X]
    (Γ : SimpleGraph X) [DecidableRel Γ.Adj]
    (j : Flow Γ) (φ : X → ℝ) (s t : X)
    (hj : IsUnitFlow Γ j s t)
    (hφ : IsUnitFlow Γ (toPotentialFlow Γ φ) s t)
    (hnot : j ≠ toPotentialFlow Γ φ) :
    flowEnergy (toPotentialFlow Γ φ) < flowEnergy j := by
  have hne : ∃ x y, (subFlow Γ j (toPotentialFlow Γ φ)) x y ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hnot
    apply flow_extensional
    intro x y
    have hz := hn x y
    change j x y - potentialFlow Γ φ x y = 0 at hz
    exact sub_eq_zero.mp hz
  have hpos := flowEnergy_pos_of_ne Γ (subFlow Γ j (toPotentialFlow Γ φ)) hne
  have hdiv (x : X) : divergence j x = divergence (potentialFlow Γ φ) x := by
    have hL := hj x
    have hP := hφ x
    change divergence (potentialFlow Γ φ) x = stVector s t x at hP
    rw [hL, hP]
  have hdecomp := thomson_energy_decomposition Γ j φ hdiv
  change flowEnergy (potentialFlow Γ φ) < flowEnergy j
  change flowEnergy j = flowEnergy (potentialFlow Γ φ) +
    flowEnergy (subFlow Γ j (toPotentialFlow Γ φ)) at hdecomp
  linarith

/-- Lifting a factor unit flow into a horizontal fiber preserves its dipole divergence. -/
theorem isUnitFlow_horizontalSlice (j : Flow G) (s t : V) (w : W)
    (hj : IsUnitFlow G j s t) :
    IsUnitFlow (G.boxProd H) (toHorizontalSliceFlow G H j w) (s, w) (t, w) := by
  intro x
  rcases x with ⟨u, z⟩
  change divergence (horizontalSliceFlow j w) (u, z) = stVector (s, w) (t, w) (u, z)
  rw [divergence_horizontalSliceFlow]
  by_cases hz : z = w
  · subst z
    rw [hj u]
    simp [stVector]
  · simp [hz, stVector]

/-- Lifting a factor unit flow into a vertical fiber preserves its dipole divergence. -/
theorem isUnitFlow_verticalSlice (j : Flow H) (s t : W) (u : V)
    (hj : IsUnitFlow H j s t) :
    IsUnitFlow (G.boxProd H) (toVerticalSliceFlow G H j u) (u, s) (u, t) := by
  intro x
  rcases x with ⟨v, z⟩
  change divergence (verticalSliceFlow j u) (v, z) = stVector (u, s) (u, t) (v, z)
  rw [divergence_verticalSliceFlow]
  by_cases hv : v = u
  · subst v
    rw [hj z]
    simp [stVector]
  · simp [hv, stVector]

/-- A unit `s`-`t` flow with `s ≠ t` has a nonzero outgoing edge at `s`. -/
theorem exists_nonzero_edge_from_unitFlow (j : Flow G) (s t : V)
    (hj : IsUnitFlow G j s t) (hst : s ≠ t) : ∃ b, j s b ≠ 0 := by
  have hs : divergence j s = 1 := by
    rw [hj s]
    simp [stVector, hst]
  by_contra h
  push_neg at h
  have hzero : divergence j s = 0 := by
    unfold divergence
    simp [h]
  linarith

/-- Strict horizontal fiber contraction with supplied product eigensystem. -/
theorem horizontal_fiber_resistance_lt_of_adjacent
    [Nonempty V] [Nonempty W]
    {nG nH : ℕ} (hnG : 0 < nG) (hnH : 0 < nH)
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysGH : CompleteLaplacianEigensystem (nG * nH) (V × W) (G.boxProd H))
    (s t : V) (w z : W) (hst : s ≠ t) (hwz : H.Adj w z) :
    effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (s, w) (t, w) <
      effectiveResistance G sysG.toLaplacianEigensystem s t := by
  let jG := electricalFlow G sysG s t
  have hjG : IsUnitFlow G jG s t := isUnitFlow_electricalFlow G sysG hnG s t
  obtain ⟨b, hcurrent⟩ := exists_nonzero_edge_from_unitFlow G jG s t hjG hst
  let jLift := toHorizontalSliceFlow G H jG w
  have hjLift : IsUnitFlow (G.boxProd H) jLift (s, w) (t, w) :=
    isUnitFlow_horizontalSlice G H jG s t w hjG
  let φ := electricalPotential (G.boxProd H) sysGH (s, w) (t, w)
  have hadj : G.Adj s b := by
    by_contra h
    exact hcurrent (jG.edge_support s b h)
  have hnot : jLift ≠ toPotentialFlow (G.boxProd H) φ :=
    horizontalSlice_ne_potentialFlow G H hadj hwz (H.ne_of_adj hwz)
      jG hcurrent φ
  have hprodPos : 0 < nG * nH := Nat.mul_pos hnG hnH
  have hφ : IsUnitFlow (G.boxProd H) (toPotentialFlow (G.boxProd H) φ) (s, w) (t, w) :=
    isUnitFlow_electricalFlow (G.boxProd H) sysGH hprodPos (s, w) (t, w)
  have hlt := unitFlow_energy_gt_of_not_potentialFlow (G.boxProd H)
    jLift φ (s, w) (t, w) hjLift hφ hnot
  have hLiftEnergy : flowEnergy jLift = flowEnergy jG := by
    change flowEnergy (horizontalSliceFlow jG w) = flowEnergy jG
    exact flowEnergy_horizontalSliceFlow G jG w
  rw [hLiftEnergy, flowEnergy_electricalFlow G sysG hnG s t] at hlt
  have hPotEnergy : flowEnergy (potentialFlow (G.boxProd H) φ) =
      effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (s, w) (t, w) := by
    change flowEnergy (electricalFlow (G.boxProd H) sysGH (s, w) (t, w)) = _
    exact flowEnergy_electricalFlow (G.boxProd H) sysGH hprodPos (s, w) (t, w)
  change flowEnergy (potentialFlow (G.boxProd H) φ) < _ at hlt
  rw [hPotEnergy] at hlt
  exact hlt

/-- Strict horizontal fiber contraction when `H` is connected and nontrivial. -/
theorem horizontal_fiber_resistance_lt_of_connected
    [Nonempty V] [Nonempty W] [Nontrivial W]
    {nG nH : ℕ} (hnG : 0 < nG) (hnH : 0 < nH)
    (sysG : CompleteLaplacianEigensystem nG V G)
    (sysGH : CompleteLaplacianEigensystem (nG * nH) (V × W) (G.boxProd H))
    (hconn : H.Connected) (s t : V) (w : W) (hst : s ≠ t) :
    effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (s, w) (t, w) <
      effectiveResistance G sysG.toLaplacianEigensystem s t := by
  obtain ⟨z, hwz⟩ := hconn.preconnected.exists_adj_of_nontrivial w
  exact horizontal_fiber_resistance_lt_of_adjacent G H hnG hnH sysG sysGH
    s t w z hst hwz

/-- Strict vertical fiber contraction with supplied product eigensystem. -/
theorem vertical_fiber_resistance_lt_of_adjacent
    [Nonempty V] [Nonempty W]
    {nG nH : ℕ} (hnG : 0 < nG) (hnH : 0 < nH)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (sysGH : CompleteLaplacianEigensystem (nG * nH) (V × W) (G.boxProd H))
    (s t : W) (u v : V) (hst : s ≠ t) (huv : G.Adj u v) :
    effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (u, s) (u, t) <
      effectiveResistance H sysH.toLaplacianEigensystem s t := by
  let jH := electricalFlow H sysH s t
  have hjH : IsUnitFlow H jH s t := isUnitFlow_electricalFlow H sysH hnH s t
  obtain ⟨z, hcurrent⟩ := exists_nonzero_edge_from_unitFlow H jH s t hjH hst
  let jLift := toVerticalSliceFlow G H jH u
  have hjLift : IsUnitFlow (G.boxProd H) jLift (u, s) (u, t) :=
    isUnitFlow_verticalSlice G H jH s t u hjH
  let φ := electricalPotential (G.boxProd H) sysGH (u, s) (u, t)
  have hadj : H.Adj s z := by
    by_contra h
    exact hcurrent (jH.edge_support s z h)
  have hnot : jLift ≠ toPotentialFlow (G.boxProd H) φ :=
    verticalSlice_ne_potentialFlow G H huv hadj (H.ne_of_adj hadj) jH hcurrent φ
  have hprodPos : 0 < nG * nH := Nat.mul_pos hnG hnH
  have hφ : IsUnitFlow (G.boxProd H) (toPotentialFlow (G.boxProd H) φ) (u, s) (u, t) :=
    isUnitFlow_electricalFlow (G.boxProd H) sysGH hprodPos (u, s) (u, t)
  have hlt := unitFlow_energy_gt_of_not_potentialFlow (G.boxProd H)
    jLift φ (u, s) (u, t) hjLift hφ hnot
  have hLiftEnergy : flowEnergy jLift = flowEnergy jH := by
    change flowEnergy (verticalSliceFlow jH u) = flowEnergy jH
    exact flowEnergy_verticalSliceFlow H jH u
  rw [hLiftEnergy, flowEnergy_electricalFlow H sysH hnH s t] at hlt
  have hPotEnergy : flowEnergy (potentialFlow (G.boxProd H) φ) =
      effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (u, s) (u, t) := by
    change flowEnergy (electricalFlow (G.boxProd H) sysGH (u, s) (u, t)) = _
    exact flowEnergy_electricalFlow (G.boxProd H) sysGH hprodPos (u, s) (u, t)
  change flowEnergy (potentialFlow (G.boxProd H) φ) < _ at hlt
  rw [hPotEnergy] at hlt
  exact hlt

/-- Strict vertical fiber contraction when `G` is connected and nontrivial. -/
theorem vertical_fiber_resistance_lt_of_connected
    [Nonempty V] [Nonempty W] [Nontrivial V]
    {nG nH : ℕ} (hnG : 0 < nG) (hnH : 0 < nH)
    (sysH : CompleteLaplacianEigensystem nH W H)
    (sysGH : CompleteLaplacianEigensystem (nG * nH) (V × W) (G.boxProd H))
    (hconn : G.Connected) (s t : W) (u : V) (hst : s ≠ t) :
    effectiveResistance (G.boxProd H) sysGH.toLaplacianEigensystem (u, s) (u, t) <
      effectiveResistance H sysH.toLaplacianEigensystem s t := by
  obtain ⟨v, huv⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  exact vertical_fiber_resistance_lt_of_adjacent G H hnG hnH sysH sysGH
    s t u v hst huv

end

end PaperB21.Electrical
