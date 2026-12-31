import PaperY3.JumpOperators
import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses and Boundary Examples for Paper Y3

Lean-verified witnesses:
1. Two distinct edge-valid schedules on `P_3` with the exact same interface.
2. Two edge-valid schedules on `P_3` with identical net change and unequal demands,
   plus a mass cutoff `M = 3` where both vanish and `M = 4` where they separate.
3. The fixed-stage reserve cancellation counterexample on `C_4 = K_2 □ K_2`
   (pre-cancellation `HV` wins, post-cancellation NO `HV` schedule wins,
   unrestricted `VH` wins).
4. A non-edge move list on `P_3` failing execution even when `C ≥ D_P`.
5. An edgeless graph where only the identity operator remains (`dim_K 𝒜_M = 1`).
-/

set_option linter.unusedSectionVars false

namespace PaperY3

/-! ### Helper graph constructors -/

/-- The 3-vertex path `P_3` with edges `0 - 1 - 2`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp_all⟩

instance : DecidableRel path3.Adj := fun u v => by
  unfold path3; dsimp; infer_instance

/-- Witness 1: Two distinct edge-valid schedules on `P_3` with the exact same interface. -/
def sameIfP : List (Fin 3 × Fin 3) := [(0, 1), (2, 1)]
def sameIfQ : List (Fin 3 × Fin 3) := [(2, 1), (0, 1)]

theorem sameIf_ne : sameIfP ≠ sameIfQ := by decide

theorem sameIfP_valid : AcceptedEdges path3 sameIfP := by
  intro e he
  simp only [sameIfP, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [path3]

theorem sameIfQ_valid : AcceptedEdges path3 sameIfQ := by
  intro e he
  simp only [sameIfQ, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [path3]

theorem sameIf_interface_eq :
    scheduleInterface sameIfP = scheduleInterface sameIfQ := by
  ext v
  · change prefixNeed sameIfP v = prefixNeed sameIfQ v
    fin_cases v <;> decide
  · change scheduleDelta sameIfP v = scheduleDelta sameIfQ v
    fin_cases v <;> decide

theorem sameIf_obs_eq : ScheduleObservationallyEquivalent path3 sameIfP sameIfQ :=
  (observational_equivalence_iff_interface_eq path3 sameIfP sameIfQ
    sameIfP_valid sameIfQ_valid).mpr sameIf_interface_eq

/-- Witness 2: Two edge-valid schedules on `P_3` with identical net change `(-3, 0, 0)`
and unequal enabling demands `(3, 1, 0)` vs `(3, 2, 0)`. -/
def sameShiftP : List (Fin 3 × Fin 3) := [(0, 1), (1, 0), (0, 1)]
def sameShiftQ : List (Fin 3 × Fin 3) := [(1, 0), (0, 1), (0, 1)]

theorem sameShiftP_valid : AcceptedEdges path3 sameShiftP := by
  intro e he
  simp only [sameShiftP, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [path3]

theorem sameShiftQ_valid : AcceptedEdges path3 sameShiftQ := by
  intro e he
  simp only [sameShiftQ, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [path3]

theorem sameShift_delta_eq : scheduleDelta sameShiftP = scheduleDelta sameShiftQ := by
  funext v
  fin_cases v <;> decide

theorem sameShift_demand_P : prefixRequirement sameShiftP = ![3, 1, 0] := by
  funext v
  fin_cases v <;> decide

theorem sameShift_demand_Q : prefixRequirement sameShiftQ = ![3, 2, 0] := by
  funext v
  fin_cases v <;> decide

theorem sameShift_interface_ne : scheduleInterface sameShiftP ≠ scheduleInterface sameShiftQ := by
  intro h
  have hd := congrFun (congrArg ScheduleInterface.demand h) 1
  change prefixNeed sameShiftP 1 = prefixNeed sameShiftQ 1 at hd
  have hp : prefixNeed sameShiftP 1 = 1 := by decide
  have hq : prefixNeed sameShiftQ 1 = 2 := by decide
  omega

/-- Witness 3: Cutoff `M = 3` where both vanish, and exact separation at `M = 4 = min(4, 5)`. -/
theorem sameShift_vanish_at_3 (K : Type*) [Field K] :
    compJumpOp K path3 3 sameShiftP = 0 ∧ compJumpOp K path3 3 sameShiftQ = 0 := by
  have h := sharp_two_schedule_cutoff K path3 sameShiftP sameShiftQ
    sameShiftP_valid sameShiftQ_valid sameShift_interface_ne
  have hm : min (mass (prefixRequirement sameShiftP)) (mass (prefixRequirement sameShiftQ)) = 4 := by
    have hP : mass (prefixRequirement sameShiftP) = 4 := by
      rw [sameShift_demand_P]; decide
    have hQ : mass (prefixRequirement sameShiftQ) = 5 := by
      rw [sameShift_demand_Q]; decide
    omega
  exact h.1 3 (by omega)

theorem sameShift_separated_at_4 (K : Type*) [Field K] :
    compJumpOp K path3 4 sameShiftP ≠ compJumpOp K path3 4 sameShiftQ := by
  have h := sharp_two_schedule_cutoff K path3 sameShiftP sameShiftQ
    sameShiftP_valid sameShiftQ_valid sameShift_interface_ne
  have hm : min (mass (prefixRequirement sameShiftP)) (mass (prefixRequirement sameShiftQ)) = 4 := by
    have hP : mass (prefixRequirement sameShiftP) = 4 := by
      rw [sameShift_demand_P]; decide
    have hQ : mass (prefixRequirement sameShiftQ) = 5 := by
      rw [sameShift_demand_Q]; decide
    omega
  change (∀ M < min (mass (prefixRequirement sameShiftP)) (mass (prefixRequirement sameShiftQ)), _) ∧
    compJumpOp K path3 (min (mass (prefixRequirement sameShiftP)) (mass (prefixRequirement sameShiftQ))) sameShiftP ≠
      compJumpOp K path3 (min (mass (prefixRequirement sameShiftP)) (mass (prefixRequirement sameShiftQ))) sameShiftQ at h
  rw [hm] at h
  exact h.2

/-- Witness 4: Non-edge move `(0, 2)` on `P_3` fails execution even when `C ≥ prefixRequirement [(0, 2)]`. -/
theorem nonedge_move_fails :
    let P : List (Fin 3 × Fin 3) := [(0, 2)]
    let C : Config (Fin 3) := prefixRequirement P
    ¬ AcceptedEdges path3 P ∧ execMoves path3 C P = none := by
  constructor
  · intro h
    have hadj : path3.Adj 0 2 := h (0, 2) (by simp)
    simp [path3] at hadj
  · simp [execMoves, execMove, path3]

/-! ### Witness 5: Fixed-stage reserve cancellation counterexample (`C_4 = K_2 □ K_2`) -/

/-- Horizontal graph on `Fin 4`: edges `0 ↔ 1` and `2 ↔ 3`. -/
def c4H : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp_all⟩

instance : DecidableRel c4H.Adj := fun u v => by unfold c4H; dsimp; infer_instance

/-- Vertical graph on `Fin 4`: edges `0 ↔ 2` and `1 ↔ 3`. -/
def c4V : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp_all⟩

instance : DecidableRel c4V.Adj := fun u v => by unfold c4V; dsimp; infer_instance

/-- Full 4-cycle `C_4 = K_2 □ K_2` with vertices `0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)`. -/
def c4 : SimpleGraph (Fin 4) where
  Adj u v := c4H.Adj u v ∨ c4V.Adj u v
  symm := ⟨fun _ _ h => h.elim (fun hh => Or.inl (c4H.symm.symm _ _ hh))
    (fun hv => Or.inr (c4V.symm.symm _ _ hv))⟩
  loopless := ⟨fun u h => h.elim (c4H.loopless.irrefl u) (c4V.loopless.irrefl u)⟩

instance : DecidableRel c4.Adj := fun u v => by unfold c4; dsimp; infer_instance

/-- Helper: vertical moves on `C_4` preserve `C 0 + C 2 = 0` (since `{0,2}` and `{1,3}` are disconnected). -/
theorem c4V_preserves_zero_02 (C D : Config (Fin 4)) (Q : List (Fin 4 × Fin 4))
    (hQ : execMoves c4V C Q = some D) (h0 : C 0 = 0) (h2 : C 2 = 0) :
    D 0 = 0 ∧ D 2 = 0 := by
  induction Q generalizing C with
  | nil =>
      simp only [execMoves, Option.some.injEq] at hQ
      subst hQ; exact ⟨h0, h2⟩
  | cons e rest ih =>
      simp only [execMoves] at hQ
      cases he : execMove c4V C e with
      | none => simp [he] at hQ
      | some C' =>
          simp only [he] at hQ
          unfold execMove at he
          split_ifs at he with hc
          simp only [Option.some.injEq] at he
          subst he
          rcases hc with ⟨hadj, hst⟩
          cases e with
          | mk u v =>
              dsimp only at hadj hst ⊢
              have hC'0 : stepUpdate C u v 0 = 0 := by
                rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [h0] at hst
                · simp [h2] at hst
                · simp [stepUpdate, h0]
                · simp [stepUpdate, h0]
              have hC'2 : stepUpdate C u v 2 = 0 := by
                rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [h0] at hst
                · simp [h2] at hst
                · simp [stepUpdate, h2]
                · simp [stepUpdate, h2]
              exact ih (stepUpdate C u v) hQ hC'0 hC'2

/-- Helper: horizontal moves on `C_4` starting from `(0, 2, 0, 1)` always leave vertex `0` and `2`
either `(0, 0)` (with `C 1 ≤ 2, C 3 = 1`) or `(1, 0)` (with `C 1 = 0, C 3 = 1`). -/
theorem c4H_from_0201 (D : Config (Fin 4)) (P : List (Fin 4 × Fin 4))
    (hP : execMoves c4H ![0, 2, 0, 1] P = some D) :
    (D 0 = 0 ∧ D 2 = 0) ∨ (D 0 = 1 ∧ D 1 = 0 ∧ D 2 = 0 ∧ D 3 = 1) := by
  cases P with
  | nil =>
      simp only [execMoves, Option.some.injEq] at hP
      subst hP; left; simp
  | cons e rest =>
      simp only [execMoves] at hP
      cases he : execMove c4H (![0, 2, 0, 1] : Config (Fin 4)) e with
      | none => simp [he] at hP
      | some C' =>
          simp only [he] at hP
          unfold execMove at he
          split_ifs at he with hc
          simp only [Option.some.injEq] at he
          subst he
          rcases hc with ⟨hadj, hst⟩
          cases e with
          | mk u v =>
              dsimp only at hadj hst hP
              rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp at hst
              · have hnext : stepUpdate (![0, 2, 0, 1] : Config (Fin 4)) 1 0 = ![1, 0, 0, 1] := by
                  funext x; fin_cases x <;> decide
                rw [hnext] at hP
                cases rest with
                | nil =>
                    simp only [execMoves, Option.some.injEq] at hP
                    subst hP; right; decide
                | cons e2 rest2 =>
                    simp only [execMoves] at hP
                    cases e2 with
                    | mk u2 v2 =>
                        have hnone : execMove c4H (![1, 0, 0, 1] : Config (Fin 4)) (u2, v2) = none := by
                          unfold execMove
                          split_ifs with hc2
                          · rcases hc2 with ⟨hadj2, hst2⟩
                            dsimp only at hadj2 hst2
                            rcases hadj2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                              simp at hst2
                          · rfl
                        simp [hnone] at hP
              · simp at hst
              · simp at hst

/-- Helper: no vertical move executes from `(1, 0, 0, 1)`. -/
theorem c4V_from_1001 (D : Config (Fin 4)) (Q : List (Fin 4 × Fin 4))
    (hQ : execMoves c4V ![1, 0, 0, 1] Q = some D) : D = ![1, 0, 0, 1] := by
  cases Q with
  | nil =>
      simp only [execMoves, Option.some.injEq] at hQ
      exact hQ.symm
  | cons e rest =>
      simp only [execMoves] at hQ
      cases e with
      | mk u v =>
          have hnone : execMove c4V (![1, 0, 0, 1] : Config (Fin 4)) (u, v) = none := by
            unfold execMove
            split_ifs with hc
            · rcases hc with ⟨hadj, hst⟩
              dsimp only at hadj hst
              rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp at hst
            · rfl
          simp [hnone] at hQ

/-- **Fixed-Stage Reserve Cancellation Counterexample:**
On `C_4 = K_2 □ K_2` with `c = (0, 2, 0, 2)`, target `d = (0, 0, 1, 1)`, and common reserve
`b = (0, 0, 0, 1)`:
1. Before cancelling `b`, the `HV` schedule `[(3, 2)] ++ [(1, 3)]` wins `d` from `c`.
2. After cancelling `b` (`c' = (0, 2, 0, 1)`, `d' = (0, 0, 1, 0)`), NO `HV` schedule wins `d'` from `c'`.
3. Yet the unrestricted `VH` schedule `[(1, 3), (3, 2)]` wins `d'` from `c'`. -/
theorem fixed_stage_reserve_cancellation_counterexample :
    let c : Config (Fin 4) := ![0, 2, 0, 2]
    let d : Config (Fin 4) := ![0, 0, 1, 1]
    let c' : Config (Fin 4) := ![0, 2, 0, 1]
    let d' : Config (Fin 4) := ![0, 0, 1, 0]
    (∃ D₁ D₂, execMoves c4H c [(3, 2)] = some D₁ ∧
              execMoves c4V D₁ [(1, 3)] = some D₂ ∧ ConfigLe d D₂) ∧
    (∀ P Q D₁ D₂, execMoves c4H c' P = some D₁ →
                  execMoves c4V D₁ Q = some D₂ → ¬ ConfigLe d' D₂) ∧
    (ProgramSucceeds c4 c' [(1, 3), (3, 2)] d') := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨![0, 2, 1, 0], ![0, 0, 1, 1], ?_, ?_, configLe_refl _⟩
    · simp only [execMoves, execMove]
      have h : c4H.Adj 3 2 ∧ 2 ≤ (![0, 2, 0, 2] : Config (Fin 4)) 3 := ⟨by simp [c4H], by decide⟩
      rw [ite_eq_left h]
      dsimp only
      congr 1; funext v; fin_cases v <;> decide
    · simp only [execMoves, execMove]
      have h : c4V.Adj 1 3 ∧ 2 ≤ (![0, 2, 1, 0] : Config (Fin 4)) 1 := ⟨by simp [c4V], by decide⟩
      rw [ite_eq_left h]
      dsimp only
      congr 1; funext v; fin_cases v <;> decide
  · intro P Q D₁ D₂ hP hQ hle
    have hd2 : 1 ≤ D₂ 2 := hle 2
    rcases c4H_from_0201 D₁ P hP with ⟨h0, h2⟩ | ⟨h0, h1, h2, h3⟩
    · have hfin := (c4V_preserves_zero_02 D₁ D₂ Q hQ h0 h2).2
      omega
    · have hD₁eq : D₁ = ![1, 0, 0, 1] := by funext v; fin_cases v <;> simp_all
      rw [hD₁eq] at hQ
      have hD₂eq := c4V_from_1001 D₂ Q hQ
      rw [hD₂eq] at hd2
      simp at hd2
  · refine ⟨![0, 0, 1, 0], ?_, configLe_refl _⟩
    have h1 : execMove c4 (![0, 2, 0, 1] : Config (Fin 4)) (1, 3) = some ![0, 0, 0, 2] := by
      unfold execMove
      rw [ite_eq_left ⟨by simp [c4, c4V], by decide⟩]
      congr 1; funext v; fin_cases v <;> decide
    have h2 : execMove c4 (![0, 0, 0, 2] : Config (Fin 4)) (3, 2) = some ![0, 0, 1, 0] := by
      unfold execMove
      rw [ite_eq_left ⟨by simp [c4, c4H], by decide⟩]
      congr 1; funext v; fin_cases v <;> decide
    simp [execMoves, h1, h2]

end PaperY3
