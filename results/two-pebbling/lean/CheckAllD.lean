/-
Paper D: Exact Expected-Type & Axiom Statement Checks (`CheckAllD.lean`)
Imports `PaperD_TwoPebbling`, `PaperD_G16`, and `PaperD_LambdaFamily`.
Checks exact expected proposition types (`example : <intended prop> := @...`) and
verifies `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
-/

import PaperD_TwoPebbling
import PaperD_G16
import PaperD_LambdaFamily

open GraphPebbling.Core
open GraphPebbling.PaperD

/-! ## Part 1: Universal Structural Theorems (`PaperD_TwoPebbling`) -/

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (C D : Board V),
      CoversDist G C D ↔ FlowCovers G C D :=
  @GraphPebbling.PaperD.coversDist_iff_flowCovers

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V)
      {B E : Board V} {y : V → V → Nat}
      (_hadj : ∀ u v, 0 < y u v → G.adj u v)
      (_hbal : ∀ v, E v + 2 * total G.verts (fun w => y v w) = B v + total G.verts (fun u => y u v))
      (w : V → Nat) (_hw : ∀ u v, G.adj u v → w v ≤ 2 * w u),
      total G.verts (fun v => w v * E v) +
        total G.verts (fun u => total G.verts (fun v => (2 * w u - w v) * y u v)) =
      total G.verts (fun v => w v * B v) :=
  @GraphPebbling.PaperD.flow_weighted_identity

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (r : V) (p : Nat) (_hp : piRooted G hconn r 1 ≤ p) (B : Board V)
      (_hfail : IsOdd2PPFailure G r p B),
      Solves G B r ∧
      2 * p + 2 * halfDeficit G p B ≤ mass G B + G.order ∧
      pairSum G B < piRooted G hconn r 1 :=
  @GraphPebbling.PaperD.thm_odd2pp_failure_structure_part1

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (r : V) (p : Nat) (_hp : piRooted G hconn r 1 ≤ p) (B W : Board V)
      (_hfail : IsOdd2PPFailure G r p B) (_hWB : leBoard W B) (_hWsol : Solves G W r),
      2 * (p - piRooted G hconn r 1) + 2 * halfDeficit G p B + 1 +
        (piRooted G hconn r 1 - G.order) + zeroCount G B + evenPileCount G B ≤ mass G W :=
  @GraphPebbling.PaperD.thm_odd2pp_failure_structure_part2

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (r : V) (p : Nat) (_hp : piRooted G hconn r 1 ≤ p) (B : Board V)
      (_hfail : IsOdd2PPFailure G r p B),
      B r = 0 ∧ 1 ≤ zeroCount G B ∧ ∀ w : V, G.adj w r → B w ≤ 1 :=
  @GraphPebbling.PaperD.thm_odd2pp_failure_structure_part3

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (r : V) (p : Nat) (_hp : piRooted G hconn r 1 ≤ p) (B : Board V)
      (_hfail : IsOdd2PPFailure G r p B),
      (∀ u w : V, G.adj u w → G.adj w r → B u ≤ 3) ∧
      (∀ u w : V, G.adj u w → G.adj w r → 2 ≤ B u → B w = 0) ∧
      (∀ u₁ u₂ w : V, u₁ ≠ u₂ → G.adj u₁ w → G.adj u₂ w → G.adj w r → 2 ≤ B u₁ → B u₂ ≤ 1) :=
  @GraphPebbling.PaperD.thm_odd2pp_failure_structure_part4

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (r : V) (_hecc : HasRootEccAtMostTwo G r), HasRootedOdd2PP G hconn r :=
  @GraphPebbling.PaperD.thm_ecc_le_2_rooted_odd2pp

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V)
      (_hconn : Connected G) (r : V)
      (_hecc : HasRootEccAtMostTwo G r)
      (_h2nbr : ∀ u : V, u ≠ r → ¬ G.adj u r →
        ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.adj u w₁ ∧ G.adj w₁ r ∧ G.adj u w₂ ∧ G.adj w₂ r),
      HasExactRootedPrice G r 1 G.order :=
  @GraphPebbling.PaperD.thm_diam2_two_common_nbrs_class0

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (r : V) (p t : Nat) (_hp : piRooted G hconn r 1 ≤ p) (_ht : 4 ≤ t)
      (_hprev : HasRootedOddTPP G r p (t - 2)),
      HasRootedOddTPP G r p t :=
  @GraphPebbling.PaperD.thm_odd_tpp_peeling_ge4

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V)
      (hconn : Connected G) (r : V) (_hodd : HasRootedOdd2PP G hconn r),
      ∀ k : Nat, 1 ≤ k → HasRootedOddTPP G r (piRooted G hconn r 1) (2 * k) :=
  @GraphPebbling.PaperD.thm_odd2pp_even_composition

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (r : V) (p : Nat)
      (C E : Board (V × Fin 2))
      (_hmass : mass (Cart G K2Graph) C = 2 * p)
      (_hfail : IsOdd2PPFailure G r p (fibre C 1))
      (_hr : Reach (Cart G K2Graph) C E),
      mass G (fibre E 0) < p :=
  @GraphPebbling.PaperD.thm_F0_barrier

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (r : V) (p : Nat) (_hp : piRooted G hconn r 1 ≤ p),
      (HasRootedOddTPP G r p 2 → HasKStepPZL2PP G r p 1) ∧
      (∀ k, HasKStepPZL2PP G r p k → HasPZL2PP G r p) ∧
      (HasPZL2PP G r p → HasZL2PP G r p) ∧
      (HasZL2PP G r p → HasRootedUpper (Cart G K2Graph) (r, 0) 1 (2 * p)) :=
  @GraphPebbling.PaperD.thm_pzl_hierarchy

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V)
      (hconn : Connected G) (κ : Nat) (_hκpos : 1 ≤ κ) (_hκ : IsKConnected G κ)
      (a : V) (p : Nat) (_hp : piRooted G hconn a 1 ≤ p) (B : Board V)
      (_hfail : IsOdd2PPFailure G a p B),
      κ ≤ zeroCount G B ∧
      (p - G.order) + halfDeficit G p B + κ + evenPileCount G B ≤ pairSum G B ∧
      κ + 1 ≤ pairSum G B ∧
      2 * p + 2 * halfDeficit G p B + κ + evenPileCount G B ≤ mass G B + G.order :=
  @GraphPebbling.PaperD.thm_connectivity_hole_bound

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V)
      (hconn : Connected G) (κ : Nat) (_hκpos : 1 ≤ κ) (_hκ : IsKConnected G κ)
      (a : V) (p : Nat) (_hp : piRooted G hconn a 1 ≤ p) (B : Board V)
      (_hfail : IsOdd2PPFailure G a p B),
      (piRooted G hconn a 1 + (piRooted G hconn a 1 - G.order) + κ + 2 + evenPileCount G B ≤ mass G B) ∧
      (∀ W : Board V, leBoard W B → Solves G W a →
        2 * (p - piRooted G hconn a 1) + 2 * halfDeficit G p B + 1 +
          (piRooted G hconn a 1 - G.order) + κ + evenPileCount G B ≤ mass G W) :=
  @GraphPebbling.PaperD.thm_connectivity_mu_and_cmin

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V)
      (a : V) (p : Nat)
      (_hprism : HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p))
      (_hmu : ∀ B : Board V, IsOdd2PPFailure G a p B → 3 * p < 2 * mass G B),
      ∀ n : Nat, (hn : 2 ≤ n) → HasRootedUpper (Cart G (CompleteGraph n)) (a, ⟨0, by omega⟩) 1 (n * p) :=
  @GraphPebbling.PaperD.thm_mu_odd_Kn_lift

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (a : V) (p : Nat) (_hp : piRooted G hconn a 1 ≤ p)
      (_hprism : HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p))
      (_hrep : ∀ B₁ B₂ : Board V, IsOdd2PPFailure G a p B₁ → IsOdd2PPFailure G a p B₂ →
        ∃ u : V, repairSet1 G a B₁ u ∧ Delivers G B₂ u 2),
      ∀ n : Nat, (hn : 2 ≤ n) → HasRootedUpper (Cart G (CompleteGraph n)) (a, ⟨0, by omega⟩) 1 (n * p) :=
  @GraphPebbling.PaperD.thm_Kn_lift

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
      (a : V) (_hodd : HasRootedOdd2PP G hconn a),
      HasRootedUpper (Cart G (StarGraph 3)) (a, (1 : Fin 4)) 1 (5 * piRooted G hconn a 1) :=
  @GraphPebbling.PaperD.thm_odd2pp_K13

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (a : V) (C : Board (V × Fin 2)),
      Solves (Cart G K2Graph) C (a, 0) ↔
      ∃ zPlus zMinus : Board V,
        (∀ v, zPlus v = 0 ∨ zMinus v = 0) ∧
        CoversDist G (addBoard (fibre C 1) zMinus) (fun v => 2 * zPlus v) ∧
        CoversDist G (addBoard (fibre C 0) zPlus) (addBoard (fun v => 2 * zMinus v) (single a 1)) :=
  @GraphPebbling.PaperD.thm_signed_transfer_duality

example :
    L13_Graph.order = 8 ∧
    total L13_Graph.verts (fun u => total L13_Graph.verts (fun v => if l13AdjBool u v then 1 else 0)) = 26 ∧
    (L13_Graph.verts.filter (fun v => decide (v ≠ 1 ∧ ¬ l13AdjBool v 1))).length = 5 ∧
    HasExactRootedPrice L13_Graph 1 1 8 :=
  ⟨L13_Graph_order, L13_Graph_edge_count, L13_Graph_nonneighbors_root1, L13_Graph_root1_price⟩

example :
    mass L13_Graph L13_C2 = 13 ∧
    oddCount L13_Graph L13_C2 = 5 ∧
    supportSize L13_Graph L13_C2 = 5 ∧
    ¬ Delivers L13_Graph L13_C2 1 2 ∧
    ¬ HasRootedOdd2PP L13_Graph L13_Graph_connected 1 ∧
    ¬ HasRooted2PP L13_Graph L13_Graph_connected 1 :=
  @GraphPebbling.PaperD.thm_L13_five_nonneighbor_failure

/-! ## Part 2: 16-Vertex Globally Class-0 TTF Counterexample (`PaperD_G16`) -/

example : G16_ttf.order = 16 := @GraphPebbling.PaperD.g16_order

example :
    total G16_ttf.verts (fun u => total G16_ttf.verts (fun v => if g16AdjBool u v then 1 else 0)) = 96 :=
  @GraphPebbling.PaperD.g16_degree_sum

example : IsTrueTwinFree G16_ttf := @GraphPebbling.PaperD.g16_true_twin_free

example :
    (∀ u v : Fin 16, ∃ d, d ≤ 4 ∧ WalkLen G16_ttf u v d) ∧
    (∀ d, WalkLen G16_ttf 0 15 d → 4 ≤ d) :=
  @GraphPebbling.PaperD.g16_diam_eq_4

example : IsKConnected G16_ttf 3 := @GraphPebbling.PaperD.g16_is_3_connected

example :
    ∀ r : Fin 16,
      ∃ r0 : Fin 16, (r0 = 0 ∨ r0 = 1 ∨ r0 = 5 ∨ r0 = 7 ∨ r0 = 8 ∨ r0 = 14 ∨ r0 = 15) ∧
        ∃ iso : GraphIso G16_ttf G16_ttf, iso.toFun r0 = r :=
  @GraphPebbling.PaperD.g16_orbit_rep

example :
    (∀ r : Fin 16, HasExactRootedPrice G16_ttf r 1 16) ∧
    HasExactGlobalKPrice G16_ttf 1 16 :=
  @GraphPebbling.PaperD.g16_global_class0

example :
    mass G16_ttf g16_B19 = 26 ∧
    oddCount G16_ttf g16_B19 = 8 ∧
    supportSize G16_ttf g16_B19 = 8 ∧
    ¬ Delivers G16_ttf g16_B19 0 2 ∧
    ¬ HasRootedOdd2PP G16_ttf g16_connected 0 ∧
    ¬ HasGlobalOdd2PP G16_ttf g16_connected ∧
    ¬ HasRooted2PP G16_ttf g16_connected 0 ∧
    ¬ HasGlobal2PP G16_ttf g16_connected :=
  @GraphPebbling.PaperD.thm_g16_refutes_odd2pp_and_2pp

/-! ## Part 3: Infinite True-Twin-Free Rooted Family `Λ_D^{ttf}` (`PaperD_LambdaFamily`) -/

example :
    ∀ (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat),
      (LambdaTTF D s r3 r1).order = 2 + sumUp D s + 4 * r3 + 2 * r1 :=
  @GraphPebbling.PaperD.lambda_order

example :
    ∀ (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat),
      4 ≤ D → (∀ j, 2 ≤ s j) → 1 ≤ r3 → 2 ≤ r3 + r1 →
      IsTrueTwinFree (LambdaTTF D s r3 r1) :=
  @GraphPebbling.PaperD.lambda_true_twin_free

example :
    ∀ (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat),
      4 ≤ D → (∀ j, 2 ≤ s j) → 1 ≤ r3 →
      (∀ u v : LambdaVert D s r3 r1, ∃ d ≤ D, WalkLen (LambdaTTF D s r3 r1) u v d) ∧
      WalkLen (LambdaTTF D s r3 r1) .v0 .vx D ∧
      (∀ d < D, ¬ WalkLen (LambdaTTF D s r3 r1) .v0 .vx d) :=
  @GraphPebbling.PaperD.lambda_diam_eq_D

example :
    ∀ (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat),
      4 ≤ D → (∀ j, 2 ≤ s j) → 1 ≤ r3 → 2 ≤ r3 + r1 →
      IsKConnected (LambdaTTF D s r3 r1) (lambdaKappa D s r3 r1) ∧
      ¬ IsKConnected (LambdaTTF D s r3 r1) (lambdaKappa D s r3 r1 + 1) :=
  @GraphPebbling.PaperD.lambda_kappa_eq_min

example :
    ∀ (D : Nat) (s : Fin (D - 3) → Nat),
      4 ≤ D → (∀ j, 2 ≤ s j) → StarWidthCond D s →
      HasExactRootedPrice (LambdaCanon D s) .v0 1 (LambdaCanon D s).order :=
  @GraphPebbling.PaperD.thm_lambda_canon_class0

example :
    ∀ (D t : Nat), 4 ≤ D → t ≤ 2 ^ (D - 3) - 1 →
      (LambdaTrunc D t).order = 2 ^ D - 2 * t ∧
      HasExactRootedPrice (LambdaTrunc D t) .v0 1 (2 ^ D) :=
  @GraphPebbling.PaperD.thm_lambda_trunc_exact

example :
    ∀ (D t : Nat) (s : Fin (D - 3) → Nat),
      4 ≤ D → (∀ j, 2 ≤ s j) → t ≤ 2 ^ (D - 3) →
      ∀ (q : Nat) (S : LambdaVert D s (2 ^ (D - 3)) (2 ^ (D - 3) - t) → Bool),
        2 * 2 ^ (D - 3) ≤ q →
        q + botSetSize S ≤ 5 * 2 ^ (D - 3) - 1 →
        let G := LambdaTTF D s (2 ^ (D - 3)) (2 ^ (D - 3) - t)
        Delivers G (lambdaBqS q S) .v0 1 ∧ ¬ Delivers G (lambdaBqS q S) .v0 2 :=
  @GraphPebbling.PaperD.thm_lambda_single_delivery_bound

example :
    ∀ (D κ : Nat), 4 ≤ D → 2 ≤ κ →
      2 ^ (D - 2) - 2 ≤ (D - 3) * κ →
      (D - 3) * κ ≤ 3 * 2 ^ (D - 3) - 3 →
      κ ≤ 2 ^ (D - 2) →
      let G := LambdaCanon D (fun _ => κ)
      IsTrueTwinFree G ∧
      IsKConnected G κ ∧
      HasExactRootedPrice G .v0 1 G.order ∧
      IsOdd2PPFailure G .v0 G.order (lambdaBqS (5 * 2 ^ (D - 3) - 1) (fun _ => false)) :=
  @GraphPebbling.PaperD.thm_lambda_high_conn_odd2pp_failure

example :
    ∀ (D : Nat), 4 ≤ D →
      let m := 2 ^ (D - 3)
      let G := LambdaStd D
      let Bmax := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (5 * m - 1) (fun _ => false)
      let Bmin := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (4 * m) (fun _ => false)
      (IsOdd2PPFailure G .v0 (2 ^ D) Bmax ∧
       mass G Bmax + oddCount G Bmax = 2 * (2 ^ D) + 2 ^ (D - 2) ∧
       mass G Bmax + oddCount G Bmax < 3 * (2 ^ D)) ∧
      (IsOdd2PPFailure G .v0 (2 ^ D) Bmin ∧
       (∀ u : LambdaVert D (stdWidths D) m m, D - 1 ≤ lambdaLayer u → ¬ repairSet1 G .v0 Bmin u) ∧
       (∀ r ≤ 2 ^ (D - 2) - 2, ¬ Delivers G (addBoard Bmin (single .vx r)) .v0 2)) ∧
      (∀ S : LambdaVert D (stdWidths D) m m → Bool,
        botSetSize S ≤ m - 1 →
        let B := lambdaBqS (5 * m - 1 - botSetSize S) S
        IsOdd2PPFailure G .v0 (2 ^ D) B ∧ evenPileCount G B = botSetSize S) :=
  @GraphPebbling.PaperD.thm_lambda_linear_odd_defect

example :
    ∀ (D t : Nat), 4 ≤ D → 1 ≤ t → t ≤ 2 ^ (D - 3) - 1 →
      let m := 2 ^ (D - 3)
      let G := LambdaTrunc D t
      let Bmax := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m - t) (5 * m - 1) (fun _ => false)
      HasExactRootedPrice G .v0 1 (2 ^ D) ∧
      G.order + 2 * t = 2 ^ D ∧
      IsOdd2PPFailure G .v0 (2 ^ D) Bmax ∧
      mass G Bmax + oddCount G Bmax = 2 * (2 ^ D) + (2 ^ (D - 2) - 2 * t) :=
  @GraphPebbling.PaperD.thm_lambda_trunc_odd_failure

example :
    ∀ (D : Nat), 4 ≤ D →
      let m := 2 ^ (D - 3)
      let G := LambdaStd D
      let Bmax := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (5 * m - 1) (fun _ => false)
      (∀ (t : Nat), t ≤ m - 1 → ∀ B' : Board (LambdaVert D (stdWidths D) m m),
        ZeroLossReachN G t Bmax B' → ¬ Solves G (addBoard (lambdaAhard D) (halfFloor B')) .v0) ∧
      ¬ HasKStepPZL2PP G .v0 (2 ^ D) (m - 1) ∧
      (∃ Bstar : Board (LambdaVert D (stdWidths D) m m),
        ZeroLossReachN G m Bmax Bstar ∧ Solves G (addBoard (lambdaAhard D) (halfFloor Bstar)) .v0) :=
  @GraphPebbling.PaperD.thm_lambda_pzl_step_lower_bound

example :
    ∀ (D : Nat) (s : Fin (D - 3) → Nat),
      4 ≤ D → (∀ j, 2 ≤ s j) → StarWidthCond D s →
      ∀ (q : Nat), 2 * 2 ^ (D - 3) + sumUp D s + 2 ≤ q → q ≤ 5 * 2 ^ (D - 3) - 1 →
      ∀ (A : Board (LambdaVert D s (2 ^ (D - 3)) (2 ^ (D - 3)))),
        A .v0 = 0 →
        mass (LambdaCanon D s) A +
          mass (LambdaCanon D s) (lambdaBqS (D := D) (s := s) (r3 := 2 ^ (D - 3)) (r1 := 2 ^ (D - 3)) q (fun _ => false)) =
          2 * (LambdaCanon D s).order →
        ∃ B' : Board (LambdaVert D s (2 ^ (D - 3)) (2 ^ (D - 3))),
          ZeroLossReach (LambdaCanon D s) (lambdaBqS q (fun _ => false)) B' ∧
          Solves (LambdaCanon D s) (addBoard A (halfFloor B')) .v0 :=
  @GraphPebbling.PaperD.thm_lambda_full_pzl

/-! ## Axiom Audit -/

#print axioms GraphPebbling.PaperD.coversDist_iff_flowCovers
#print axioms GraphPebbling.PaperD.flow_weighted_identity
#print axioms GraphPebbling.PaperD.thm_odd2pp_failure_structure_part1
#print axioms GraphPebbling.PaperD.thm_odd2pp_failure_structure_part2
#print axioms GraphPebbling.PaperD.thm_odd2pp_failure_structure_part3
#print axioms GraphPebbling.PaperD.thm_odd2pp_failure_structure_part4
#print axioms GraphPebbling.PaperD.thm_ecc_le_2_rooted_odd2pp
#print axioms GraphPebbling.PaperD.thm_diam2_two_common_nbrs_class0
#print axioms GraphPebbling.PaperD.thm_odd_tpp_peeling_ge4
#print axioms GraphPebbling.PaperD.thm_odd2pp_even_composition
#print axioms GraphPebbling.PaperD.thm_F0_barrier
#print axioms GraphPebbling.PaperD.thm_pzl_hierarchy
#print axioms GraphPebbling.PaperD.thm_connectivity_hole_bound
#print axioms GraphPebbling.PaperD.thm_connectivity_mu_and_cmin
#print axioms GraphPebbling.PaperD.thm_mu_odd_Kn_lift
#print axioms GraphPebbling.PaperD.thm_Kn_lift
#print axioms GraphPebbling.PaperD.thm_odd2pp_K13
#print axioms GraphPebbling.PaperD.thm_signed_transfer_duality
#print axioms GraphPebbling.PaperD.L13_Graph_root1_price
#print axioms GraphPebbling.PaperD.thm_L13_five_nonneighbor_failure
#print axioms GraphPebbling.PaperD.g16_order
#print axioms GraphPebbling.PaperD.g16_degree_sum
#print axioms GraphPebbling.PaperD.g16_true_twin_free
#print axioms GraphPebbling.PaperD.g16_diam_eq_4
#print axioms GraphPebbling.PaperD.g16_is_3_connected
#print axioms GraphPebbling.PaperD.g16_orbit_rep
#print axioms GraphPebbling.PaperD.g16_global_class0
#print axioms GraphPebbling.PaperD.thm_g16_refutes_odd2pp_and_2pp
#print axioms GraphPebbling.PaperD.lambda_order
#print axioms GraphPebbling.PaperD.lambda_true_twin_free
#print axioms GraphPebbling.PaperD.lambda_diam_eq_D
#print axioms GraphPebbling.PaperD.lambda_kappa_eq_min
#print axioms GraphPebbling.PaperD.thm_lambda_canon_class0
#print axioms GraphPebbling.PaperD.thm_lambda_trunc_exact
#print axioms GraphPebbling.PaperD.thm_lambda_single_delivery_bound
#print axioms GraphPebbling.PaperD.thm_lambda_high_conn_odd2pp_failure
#print axioms GraphPebbling.PaperD.thm_lambda_linear_odd_defect
#print axioms GraphPebbling.PaperD.thm_lambda_trunc_odd_failure
#print axioms GraphPebbling.PaperD.thm_lambda_pzl_step_lower_bound
#print axioms GraphPebbling.PaperD.thm_lambda_full_pzl
