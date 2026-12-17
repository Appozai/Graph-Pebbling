import IncidenceSquare
import SemanticBridge
import PaperB_Complete

/-!
# Paper B Exact-Type Signature and Strict Axiom Verification Gate (`CheckAllB.lean`)

Mechanically verifies:
1. Exact elaborated theorem signatures (`example : <intended prop> := @Qualified.theoremName`)
   for all main and supporting theorems across `IncidenceSquare`, `SemanticBridge`, and `PaperB_Complete`.
2. `#print axioms` on every exported theorem so an automated gate confirms strict containment
   in `{propext, Classical.choice, Quot.sound}`.
-/

-- ============================================================================
-- 1. IncidenceSquare core & main theorems (strict expected-type assertions)
-- ============================================================================

example :
    ∀ (S : IncidenceSquare.IncidenceSystem) (P0 : Nat),
      P0 + 4 * S.b < 2 ^ (2 * S.D) →
      ¬ S.Solvable (S.initConfig P0) (.s, .s) :=
  @IncidenceSquare.IncidenceSystem.product_unsolvable_of_pile_lt

example :
    ∀ (F : IncidenceSquare.FactorSystem),
      4 * F.b < F.M.length →
      (∀ u w : F.JVert, F.JConnected u w) ∧
      (∀ t : F.JVert, ∀ C : F.FConfig, F.fMass C = 2 ^ F.D → F.FSolvable C t) ∧
      (∃ C : F.FConfig, F.fMass C = 2 ^ F.D - 1 ∧ ¬ F.FSolvable C .s) ∧
      (∃ C_exact : F.Config, F.sqMass C_exact = (2 ^ F.D) ^ 2 ∧ ¬ F.Solvable C_exact (.s, .s)) ∧
      (∃ C_max : F.Config,
        F.sqMass C_max = (2 ^ F.D) ^ 2 + (F.M.length - 4 * F.b - 1) ∧
        ¬ F.Solvable C_max (.s, .s)) :=
  @IncidenceSquare.FactorSystem.general_weighted_incidence_square_disproof

example :
    IncidenceSquare.Factor48_Base.N < 2 ^ 54 ∧
    (∀ u w : IncidenceSquare.Factor48_Base.JVert, IncidenceSquare.Factor48_Base.JConnected u w) ∧
    (∀ t : IncidenceSquare.Factor48_Base.JVert, ∀ C : IncidenceSquare.Factor48_Base.FConfig,
      IncidenceSquare.Factor48_Base.fMass C = 2 ^ 255 → IncidenceSquare.Factor48_Base.FSolvable C t) ∧
    (∃ C : IncidenceSquare.Factor48_Base.FConfig,
      IncidenceSquare.Factor48_Base.fMass C = 2 ^ 255 - 1 ∧ ¬ IncidenceSquare.Factor48_Base.FSolvable C .s) ∧
    (∃ C_exact : IncidenceSquare.Factor48_Base.Config,
      IncidenceSquare.Factor48_Base.sqMass C_exact = (2 ^ 255) ^ 2 ∧
      ¬ IncidenceSquare.Factor48_Base.Solvable C_exact (.s, .s)) ∧
    (∃ C_plus1 : IncidenceSquare.Factor48_Base.Config,
      IncidenceSquare.Factor48_Base.sqMass C_plus1 = (2 ^ 255) ^ 2 + 1 ∧
      ¬ IncidenceSquare.Factor48_Base.Solvable C_plus1 (.s, .s)) :=
  @IncidenceSquare.graham_disproved_on_J48_square

example :
    ∀ (n : Nat) (hn : 48 ≤ n),
      let F := IncidenceSquare.FactorUnif n hn
      4 * (n + 1) < (IncidenceSquare.gridCells n).length ∧
      (∀ u w : F.JVert, F.JConnected u w) ∧
      (∀ t : F.JVert, ∀ C : F.FConfig, F.fMass C = 2 ^ (6 * n - 1) → F.FSolvable C t) ∧
      (∃ C : F.FConfig, F.fMass C = 2 ^ (6 * n - 1) - 1 ∧ ¬ F.FSolvable C .s) ∧
      (∃ C_exact : F.Config, F.sqMass C_exact = (2 ^ (6 * n - 1)) ^ 2 ∧ ¬ F.Solvable C_exact (.s, .s)) ∧
      (∃ C_max : F.Config,
        F.sqMass C_max = (2 ^ (6 * n - 1)) ^ 2 + ((IncidenceSquare.gridCells n).length - 4 * (n + 1) - 1) ∧
        ¬ F.Solvable C_max (.s, .s)) :=
  @IncidenceSquare.uniform_family_disproof_all_ge_48

example :
    ∀ (G : Nat),
      ∃ (n : Nat) (hn : 48 ≤ n),
        let F := IncidenceSquare.FactorUnif n hn
        (∀ u w : F.JVert, F.JConnected u w) ∧
        (∀ t : F.JVert, ∀ C : F.FConfig, F.fMass C = 2 ^ (6 * n - 1) → F.FSolvable C t) ∧
        (∃ C : F.FConfig, F.fMass C = 2 ^ (6 * n - 1) - 1 ∧ ¬ F.FSolvable C .s) ∧
        (∃ C_gap : F.Config,
          F.sqMass C_gap = (2 ^ (6 * n - 1)) ^ 2 + G ∧
          ¬ F.Solvable C_gap (.s, .s)) :=
  @IncidenceSquare.unbounded_additive_gap_square_disproof

example :
    IncidenceSquare.Factor48_Compact.N = 583573301090804 ∧
    (∀ u w : IncidenceSquare.Factor48_Compact.JVert, IncidenceSquare.Factor48_Compact.JConnected u w) ∧
    (∀ t : IncidenceSquare.Factor48_Compact.JVert, ∀ C : IncidenceSquare.Factor48_Compact.FConfig,
      IncidenceSquare.Factor48_Compact.fMass C = 2 ^ 199 → IncidenceSquare.Factor48_Compact.FSolvable C t) ∧
    (∃ C : IncidenceSquare.Factor48_Compact.FConfig,
      IncidenceSquare.Factor48_Compact.fMass C = 2 ^ 199 - 1 ∧ ¬ IncidenceSquare.Factor48_Compact.FSolvable C .s) ∧
    (∃ C_exact : IncidenceSquare.Factor48_Compact.Config,
      IncidenceSquare.Factor48_Compact.sqMass C_exact = (2 ^ 199) ^ 2 ∧
      ¬ IncidenceSquare.Factor48_Compact.Solvable C_exact (.s, .s)) ∧
    (∃ C_plus1 : IncidenceSquare.Factor48_Compact.Config,
      IncidenceSquare.Factor48_Compact.sqMass C_plus1 = (2 ^ 199) ^ 2 + 1 ∧
      ¬ IncidenceSquare.Factor48_Compact.Solvable C_plus1 (.s, .s)) :=
  @IncidenceSquare.graham_disproved_on_J48_compact

example : IncidenceSquare.allMasks48.length = IncidenceSquare.F_exact_48 :=
  @IncidenceSquare.allMasks48_exact_length

example : 2 ^ 98 ≤ IncidenceSquare.N_compact_99 ^ 2 :=
  @IncidenceSquare.compact_99_fails

example : ∀ (n k : Nat), 2 ^ k ≤ n → k * n + k + 2 ≤ 2 * (IncidenceSquare.gridCells n).length :=
  @IncidenceSquare.dyadic_gridCount_bound

-- ============================================================================
-- 2. SemanticBridge exact-type assertions
-- ============================================================================

example :
    ∀ (F : IncidenceSquare.FactorSystem) (z₁ z₂ : F.SqVert),
      SemanticBridge.SqConnected F z₁ z₂ :=
  @SemanticBridge.sq_connected

example :
    ∀ (F : IncidenceSquare.FactorSystem), F.allSqVerts.length = F.N * F.N :=
  @SemanticBridge.allSqVerts_length

example :
    ∀ (F : IncidenceSquare.FactorSystem) (t : F.JVert) (C : F.FConfig),
      2 ^ F.D ≤ F.fMass C → F.FSolvable C t :=
  @SemanticBridge.factor_ge_mass_solvable

example :
    ∀ (L : Nat), 3 ≤ L → L < 100 →
      2 ^ (L - 1) ≤ (2 + (L - 1) * (48 + IncidenceSquare.F_exact_48)) ^ 2 :=
  @SemanticBridge.compact_all_lt_100_fail

-- ============================================================================
-- 3. PaperB_Complete exact-type assertions
-- ============================================================================

example :
    ∀ (G : GraphPebbling.PaperB.GeometrySystem),
      let S := G.toIncidence
      (∀ u : S.JVert, GraphPebbling.PaperB.HasDist S .x u (S.jLevel u)) ∧
      (∀ u : S.JVert, GraphPebbling.PaperB.HasDist S u .s (S.D - S.jLevel u)) ∧
      GraphPebbling.PaperB.HasDiam S (2 * G.L - 1) :=
  @GraphPebbling.PaperB.prop_geom_standalone

example : GraphPebbling.PaperB.HasDiam IncidenceSquare.Factor48_Base.toIncidenceSystem 255 :=
  @GraphPebbling.PaperB.diam_baseline_255

example : GraphPebbling.PaperB.HasDiam IncidenceSquare.Factor48_Compact.toIncidenceSystem 199 :=
  @GraphPebbling.PaperB.diam_compact_199

example :
    ∀ (n : Nat) (hn : 48 ≤ n),
      GraphPebbling.PaperB.HasDiam (IncidenceSquare.FactorUnif n hn).toIncidenceSystem (6 * n - 1) :=
  @GraphPebbling.PaperB.diam_uniform_6n_sub_1

example :
    ∀ (n : Nat) (hn : 48 ≤ n),
      let F := IncidenceSquare.FactorUnif n hn
      (∀ S : List F.JVert, S.length < n →
        ∀ u w : F.JVert, u ∉ S → w ∉ S → GraphPebbling.PaperB.AvoidWalk F.toIncidenceSystem S u w) ∧
      (∃ C : List F.JVert, C.Nodup ∧ C.length = n ∧ .x ∉ C ∧ .s ∉ C ∧
        ¬ GraphPebbling.PaperB.AvoidWalk F.toIncidenceSystem C .x .s) :=
  @GraphPebbling.PaperB.uniform_connectivity_exact

example :
    ∀ (n : Nat), 1 ≤ n →
      let k := Nat.log2 n
      (((k : Int) - 8) * (n : Int) + (k : Int) - 6 + 1) / 2 ≤
        ((IncidenceSquare.gridCells n).length : Int) - 4 * ((n : Int) + 1) :=
  @GraphPebbling.PaperB.signed_ceiling_gap_bound

example :
    ∀ (n : Nat), 2 ^ 16 ≤ n →
      let k := Nat.log2 n
      15 * n * (k + 1) ≤ 64 * ((IncidenceSquare.gridCells n).length - 4 * (n + 1)) ∧
      2 ^ k ≤ n ∧ n < 2 ^ (k + 1) :=
  @GraphPebbling.PaperB.gap_ge_15_64_n_log2

example :
    ∀ (n : Nat) (hn : 48 ≤ n),
      let F := IncidenceSquare.FactorUnif n hn
      2 ^ ((n - 1) / 2) ≤ F.N ∧ F.N < 2 ^ (2 * n) ∧
      (n - 1) / 2 ≤ Nat.log2 F.N ∧ Nat.log2 F.N < 2 * n :=
  @GraphPebbling.PaperB.uniform_N_two_sided_log_bounds

example :
    ∀ (n : Nat) (hn : 2 ^ 16 ≤ n),
      let F := IncidenceSquare.FactorUnif n (by omega)
      15 * (Nat.log2 F.N) * (Nat.log2 (Nat.log2 F.N)) ≤
        128 * ((IncidenceSquare.gridCells n).length - 4 * (n + 1)) :=
  @GraphPebbling.PaperB.gap_omega_logN_loglogN

example :
    ∀ (M : Nat) (n : Nat), max 48 M ≤ n →
      let D := 6 * n - 1
      M * ((IncidenceSquare.gridCells n).length - 4 * (n + 1)) < (2 ^ D) ^ 2 :=
  @GraphPebbling.PaperB.uniform_ratio_lower_bound_limit_one

example :
    (IncidenceSquare.allMasks48.filter (fun A => decide (IncidenceSquare.maskWeight48 A.mem = 49))).length =
      623214762660 :=
  @GraphPebbling.PaperB.z49_exact_count

example : IncidenceSquare.Factor48_Base.N = 748624335742748 :=
  @GraphPebbling.PaperB.N128_exact

example :
    ((IncidenceSquare.gridCells 47).length = 188 ∧ ((IncidenceSquare.gridCells 47).length : Int) - 4 * 48 = -4) ∧
    ((IncidenceSquare.gridCells 48).length = 198 ∧ ((IncidenceSquare.gridCells 48).length : Int) - 4 * 49 = 2) ∧
    ((IncidenceSquare.gridCells 49).length = 201 ∧ ((IncidenceSquare.gridCells 49).length : Int) - 4 * 50 = 1) ∧
    ((IncidenceSquare.gridCells 50).length = 207 ∧ ((IncidenceSquare.gridCells 50).length : Int) - 4 * 51 = 3) ∧
    ((IncidenceSquare.gridCells 53).length = 219 ∧ ((IncidenceSquare.gridCells 53).length : Int) - 4 * 54 = 3) ∧
    ((IncidenceSquare.gridCells 60).length = 261 ∧ ((IncidenceSquare.gridCells 60).length : Int) - 4 * 61 = 17) ∧
    ((IncidenceSquare.gridCells 100).length = 482 ∧ ((IncidenceSquare.gridCells 100).length : Int) - 4 * 101 = 78) ∧
    ((IncidenceSquare.gridCells 200).length = 1098 ∧ ((IncidenceSquare.gridCells 200).length : Int) - 4 * 201 = 294) ∧
    ((IncidenceSquare.gridCells 256).length = 1466 ∧ ((IncidenceSquare.gridCells 256).length : Int) - 4 * 257 = 438) ∧
    ((IncidenceSquare.gridCells 512).length = 3280 ∧ ((IncidenceSquare.gridCells 512).length : Int) - 4 * 513 = 1228) ∧
    ((IncidenceSquare.gridCells 1000).length = 7069 ∧ ((IncidenceSquare.gridCells 1000).length : Int) - 4 * 1001 = 3065) ∧
    ((IncidenceSquare.gridCells 1200).length = 8712 ∧ ((IncidenceSquare.gridCells 1200).length : Int) - 4 * 1201 = 3908) :=
  @GraphPebbling.PaperB.table1_all_12_entries

example :
    (IncidenceSquare.gridCells 49).length - 4 * (49 + 1) = 1 ∧
    ∀ n : Nat, 48 ≤ n → n ≠ 49 → 2 ≤ (IncidenceSquare.gridCells n).length - 4 * (n + 1) :=
  @GraphPebbling.PaperB.gap_unique_minimum_at_49

example :
    (1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 3 + 4 + 8 + 23 = 47) ∧
    (2 + 99 * (48 + IncidenceSquare.F_exact_48) = 583573301090804) ∧
    (583573301090804 ^ 2 = 340557797746018181056253366416) ∧
    (2 ^ 99 = 633825300114114700748351602688) ∧
    (340557797746018181056253366416 < 633825300114114700748351602688) ∧
    (2 + 98 * (48 + IncidenceSquare.F_exact_48) = 577678621281806) ∧
    (577678621281806 ^ 2 = 333712589486048244018466621636) ∧
    (2 ^ 98 = 316912650057057350374175801344) ∧
    (316912650057057350374175801344 ≤ 333712589486048244018466621636) :=
  @GraphPebbling.PaperB.compact_sizing_exact_numbers

example :
    ∀ (S : IncidenceSquare.IncidenceSystem) {P0 : Nat} {L : List S.Token} {C C' : S.Config},
      S.Realizes L C → S.Invariant P0 L → S.PebbleStep C C' →
      ∃ (z' : S.SqVert) (pNew : Nat) (T₁ T₂ : List (S.Arm × S.Arm)) (rest : List S.Token),
        let T_ret := (T₁ ++ T₂).filter (fun c => decide (c ∈ S.RList z'))
        S.Realizes ({ z := z', p := pNew, T := T_ret } :: rest) C' ∧
        S.Invariant P0 ({ z := z', p := pNew, T := T_ret } :: rest) :=
  @GraphPebbling.PaperB.remark_erasure_alternative_step

example :
    let w : Fin 48 → Nat := fun i => 48 / (i.val + 1)
    ((List.finRange 48).map w).sum = 198 ∧
    ∀ A : IncidenceSquare.Mask48,
      2 * (((List.finRange 48).filter A.mem).map w).sum < ((List.finRange 48).map w).sum :=
  @GraphPebbling.PaperB.remark_weighted_trap_counterexample

-- ============================================================================
-- 4. Strict axiom prints
-- ============================================================================

#print axioms IncidenceSquare.IncidenceSystem.product_unsolvable_of_pile_lt
#print axioms IncidenceSquare.FactorSystem.general_weighted_incidence_square_disproof
#print axioms IncidenceSquare.graham_disproved_on_J48_square
#print axioms IncidenceSquare.uniform_family_disproof_all_ge_48
#print axioms IncidenceSquare.unbounded_additive_gap_square_disproof
#print axioms IncidenceSquare.graham_disproved_on_J48_compact
#print axioms IncidenceSquare.allMasks48_exact_length
#print axioms IncidenceSquare.compact_99_fails
#print axioms IncidenceSquare.dyadic_gridCount_bound
#print axioms SemanticBridge.sq_connected
#print axioms SemanticBridge.allSqVerts_length
#print axioms SemanticBridge.factor_ge_mass_solvable
#print axioms SemanticBridge.compact_all_lt_100_fail
#print axioms GraphPebbling.PaperB.prop_geom_standalone
#print axioms GraphPebbling.PaperB.diam_baseline_255
#print axioms GraphPebbling.PaperB.diam_compact_199
#print axioms GraphPebbling.PaperB.diam_uniform_6n_sub_1
#print axioms GraphPebbling.PaperB.uniform_connectivity_exact
#print axioms GraphPebbling.PaperB.signed_ceiling_gap_bound
#print axioms GraphPebbling.PaperB.gap_ge_15_64_n_log2
#print axioms GraphPebbling.PaperB.uniform_N_two_sided_log_bounds
#print axioms GraphPebbling.PaperB.gap_omega_logN_loglogN
#print axioms GraphPebbling.PaperB.uniform_ratio_lower_bound_limit_one
#print axioms GraphPebbling.PaperB.z49_exact_count
#print axioms GraphPebbling.PaperB.N128_exact
#print axioms GraphPebbling.PaperB.table1_all_12_entries
#print axioms GraphPebbling.PaperB.gap_unique_minimum_at_49
#print axioms GraphPebbling.PaperB.compact_sizing_exact_numbers
#print axioms GraphPebbling.PaperB.remark_erasure_alternative_step
#print axioms GraphPebbling.PaperB.remark_weighted_trap_counterexample
