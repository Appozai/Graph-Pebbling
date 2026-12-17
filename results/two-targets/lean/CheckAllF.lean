/-
  Paper F Statement & Axiom Check (`CheckAllF.lean`)
  Exact expected-type assertions and `#print axioms` for every exported theorem.
-/
import PebblingCore
import Splitting
import PaperF_Universal
import PaperF_Diam2TwoTarget

open GraphPebbling.Core GraphPebbling.PaperF

/-! ## Part 1: Exclusion, Splitting, Increment, Stack-Lift, Degree Potential, PDLL Disproofs -/

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D : Board V), piDist G hconn D ≤ mass G D * piK G hconn 1 :=
  @GraphPebbling.PaperF.piDist_le_mass_mul_pi

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (t : Nat), piK G hconn t = t * piK G hconn 1 →
    ∀ (D : Board V), mass G D = t → piDist G hconn D ≤ piK G hconn t :=
  @GraphPebbling.PaperF.tpc_exclusion_of_piK_eq_mul

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G),
    2 ≤ G.order → ∀ (t : Nat), 1 ≤ t →
    piK G hconn t + 2 ≤ piK G hconn (t + 1) :=
  @GraphPebbling.PaperF.piK_add_two_gap

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G),
    2 ≤ G.order → ∀ (t : Nat), 1 ≤ t →
    G.order + 2 * t - 2 ≤ piK G hconn t :=
  @GraphPebbling.PaperF.piK_ge_n_add_2t_sub_2

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    {C0 : Board V} {r w : V}, ¬ Solves G C0 r → ∀ (t : Nat), 1 ≤ t →
    mass G C0 + (t - 1) * (C0 w + 1) + 1 ≤ piRooted G hconn r t :=
  @GraphPebbling.PaperF.piRooted_stack_lift

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    {w r : V}, w ≠ r → ¬ G.adj w r → ∀ (t : Nat), 1 ≤ t →
    G.order + 4 * t - 2 - deg G w ≤ piRooted G hconn r t :=
  @GraphPebbling.PaperF.theta_degree_lower_bound

example : ∀ v : Fin 10, (allFin10.filter (fun u => petersenAdjB v u)).length = 3 :=
  @GraphPebbling.PaperF.petersen_is_3regular

example : HasDiamAtMostTwo PetersenGraph :=
  @GraphPebbling.PaperF.petersen_diam_le_2

example : Connected PetersenGraph :=
  @GraphPebbling.PaperF.petersen_connected

example :
    let r1 : Fin 10 := ⟨0, by decide⟩
    let r2 : Fin 10 := ⟨1, by decide⟩
    let C := petersenPDLLBoard
    PetersenGraph.adj r1 r2 ∧
    mass PetersenGraph C = 8 ∧
    C r1 = 0 ∧ C r2 = 0 ∧
    Delivers PetersenGraph C r1 2 ∧
    Delivers PetersenGraph C r2 2 ∧
    Delivers PetersenGraph (addBoard C (single r2 1)) r1 2 ∧
    Delivers PetersenGraph (addBoard C (single r1 1)) r2 2 ∧
    ¬ CoversDist PetersenGraph C (addBoard (single r1 1) (single r2 1)) :=
  @GraphPebbling.PaperF.petersen_pdll_disproof

example :
    let r1 : Fin 10 := ⟨0, by decide⟩
    let r2 : Fin 10 := ⟨1, by decide⟩
    let C := grid2x2PDLLBoard
    mass Grid2x2Graph C = 12 ∧
    Delivers Grid2x2Graph C r1 2 ∧
    Delivers Grid2x2Graph C r2 2 ∧
    ¬ CoversDist Grid2x2Graph C (addBoard (single r1 1) (single r2 1)) ∧
    HasExactDistPrice Grid2x2Graph (addBoard (single r1 1) (single r2 1)) 13 :=
  @GraphPebbling.PaperF.grid2x2_pdll_disproof_and_exact_price

/-! ## Part 2: Dominating-Support, Non-Hereditary Witness, Cones, K_n, K_n - M, Diam-2 +4 & Class 1 -/

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D : Board V), IsDominating G (fun v => 1 ≤ D v) → ∀ (M : Nat),
    (∀ v : V, 1 ≤ D v → piDist G hconn (decAt D v) + 2 ≤ M) →
    G.order - supportSize G D + 1 ≤ M →
    piDist G hconn D ≤ M :=
  @GraphPebbling.PaperF.thm_dominating_support_master

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G),
    2 ≤ G.order → ∀ {r1 r2 : V}, r1 ≠ r2 →
    IsDominating G (fun v => v = r1 ∨ v = r2) →
    piDist G hconn (addBoard (single r1 1) (single r2 1)) ≤ piK G hconn 1 + 2 ∧
    piK G hconn 1 + 2 ≤ piK G hconn 2 :=
  @GraphPebbling.PaperF.cor_dominating_pair_tpc

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (D : Board V),
    G.order - minDeg G ≤ supportSize G D → IsDominating G (fun v => 1 ≤ D v) :=
  @GraphPebbling.PaperF.dominating_of_supportSize_ge_order_sub_minDeg

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G),
    2 ≤ G.order → ∀ (t : Nat), 2 ≤ t →
    (∀ D' : Board V, mass G D' = t - 1 → piDist G hconn D' ≤ piK G hconn (t - 1)) →
    ∀ (D : Board V), mass G D = t → IsDominating G (fun v => 1 ≤ D v) →
    piDist G hconn D ≤ piK G hconn t :=
  @GraphPebbling.PaperF.cor_dominating_support_inductive

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G),
    2 ≤ G.order → ∀ (D : Board V), 2 ≤ mass G D →
    piK G hconn (mass G D) < piDist G hconn D →
    (∀ D' : Board V, mass G D' = mass G D - 1 → piDist G hconn D' ≤ piK G hconn (mass G D - 1)) →
    ¬ IsDominating G (fun v => 1 ≤ D v) ∧ supportSize G D + minDeg G + 1 ≤ G.order :=
  @GraphPebbling.PaperF.cor_minimal_tpc_counterexample_support

example :
    let D : Board (Fin 4) := fun v => if v.val < 3 then 1 else 0
    supportSize P4Graph D = P4Graph.order - minDeg P4Graph ∧
    IsDominating P4Graph (fun v => 1 ≤ D v) ∧
    ¬ IsDominating P4Graph (fun v => 1 ≤ decAt D ⟨2, by decide⟩ v) :=
  @GraphPebbling.PaperF.p4_dominance_not_hereditary

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (u : V), (∀ v : V, v ≠ u → G.adj u v) → ∀ (t : Nat), 1 ≤ t →
    ∀ (D : Board V), mass G D = t →
    piDist G hconn D ≤ G.order + 4 * t - supportSize G D - 2 :=
  @GraphPebbling.PaperF.thm_cone_upper_bound

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G),
    3 ≤ G.order → ∀ (u y : V),
    (∀ v : V, v ≠ u → G.adj u v) → deg G y = 1 → ∀ (t : Nat), 1 ≤ t →
    piK G hconn t = G.order + 4 * t - 3 ∧
    ∀ D : Board V, mass G D = t →
      piDist G hconn D ≤ piK G hconn t - supportSize G D + 1 :=
  @GraphPebbling.PaperF.thm_cone_with_leaf_stc

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G),
    2 ≤ G.order → (∀ u v : V, u ≠ v → G.adj u v) → ∀ (t : Nat), 1 ≤ t →
    piK G hconn t = G.order + 2 * t - 2 ∧
    ∀ D : Board V, mass G D = t →
      piDist G hconn D ≤ piK G hconn t - supportSize G D + 1 :=
  @GraphPebbling.PaperF.thm_Kn_stc

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G),
    4 ≤ G.order →
    (∀ u v w : V, u ≠ v → u ≠ w → ¬ G.adj u v → ¬ G.adj u w → v = w) →
    (∃ x y : V, x ≠ y ∧ ¬ G.adj x y) → ∀ (t : Nat), 1 ≤ t →
    piK G hconn t = max (G.order + 2 * t - 2) (4 * t) ∧
    ∀ D : Board V, mass G D = t →
      piDist G hconn D ≤ piK G hconn t - supportSize G D + 1 :=
  @GraphPebbling.PaperF.thm_Kn_minus_matching_stc

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hd : HasDiamAtMostTwo G)
    {a b : V}, a ≠ b →
    piDist G (connected_of_diam_le_two hd) (addBoard (single a 1) (single b 1)) ≤
      piK G (connected_of_diam_le_two hd) 1 + 4 :=
  @GraphPebbling.PaperF.thm_diam2_plus4

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hd : HasDiamAtMostTwo G),
    G.order + 1 ≤ piK G (connected_of_diam_le_two hd) 1 → ∀ (t : Nat), 1 ≤ t →
    G.order + 4 * t - 3 ≤ piK G (connected_of_diam_le_two hd) t :=
  @GraphPebbling.PaperF.thm_diam2_class1_piK

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hd : HasDiamAtMostTwo G),
    (4 ≤ G.order → (∃ w : V, deg G w ≤ 2) → G.order + 4 ≤ piK G (connected_of_diam_le_two hd) 2) ∧
    (∀ a b : V, a ≠ b → piK G (connected_of_diam_le_two hd) 1 + 5 ≤ piK G (connected_of_diam_le_two hd) 2 →
      piDist G (connected_of_diam_le_two hd) (addBoard (single a 1) (single b 1)) + 1 ≤
        piK G (connected_of_diam_le_two hd) 2) :=
  @GraphPebbling.PaperF.cor_diam2_prelim_closures

/-! ## Part 3: Complete Diameter-2 Two-Target Pebbling Theorem (`π(G, e_a + e_b) ≤ π_2(G)`) -/

example : ∀ {V : Type} [DecidableEq V] {G : Graph V} {Q : V → Prop}
    {z r : V}, z ≠ r → ¬ G.adj z r → ¬ Q z → ¬ Q r →
    WalkIn G Q z r →
    (∀ v : V, Q v → WalkIn G (fun x => Q x ∧ x ≠ v) z r) →
    ∃ xs1 xs2 : List V,
      InternalPath G Q z r xs1 ∧ z ∉ xs1 ∧
      InternalPath G Q z r xs2 ∧ z ∉ xs2 ∧
      ∀ x ∈ xs1, x ∉ xs2 :=
  @GraphPebbling.PaperF.menger_two_paths

example : ∀ {V : Type} [DecidableEq V] (G : Graph V) (hd : HasDiamAtMostTwo G) (a b : V),
    piDist G (connected_of_diam_le_two hd) (addBoard (single a 1) (single b 1)) ≤
      piK G (connected_of_diam_le_two hd) 2 :=
  @GraphPebbling.PaperF.thm_diam2_two_target

/-! ## Strict Axiom Audit -/

#print axioms GraphPebbling.PaperF.piDist_le_mass_mul_pi
#print axioms GraphPebbling.PaperF.tpc_exclusion_of_piK_eq_mul
#print axioms GraphPebbling.PaperF.piK_add_two_gap
#print axioms GraphPebbling.PaperF.piK_ge_n_add_2t_sub_2
#print axioms GraphPebbling.PaperF.piRooted_stack_lift
#print axioms GraphPebbling.PaperF.theta_degree_lower_bound
#print axioms GraphPebbling.PaperF.petersen_is_3regular
#print axioms GraphPebbling.PaperF.petersen_diam_le_2
#print axioms GraphPebbling.PaperF.petersen_pdll_disproof
#print axioms GraphPebbling.PaperF.grid2x2_pdll_disproof_and_exact_price
#print axioms GraphPebbling.PaperF.thm_dominating_support_master
#print axioms GraphPebbling.PaperF.cor_dominating_pair_tpc
#print axioms GraphPebbling.PaperF.dominating_of_supportSize_ge_order_sub_minDeg
#print axioms GraphPebbling.PaperF.cor_dominating_support_inductive
#print axioms GraphPebbling.PaperF.cor_minimal_tpc_counterexample_support
#print axioms GraphPebbling.PaperF.p4_dominance_not_hereditary
#print axioms GraphPebbling.PaperF.thm_cone_upper_bound
#print axioms GraphPebbling.PaperF.thm_cone_with_leaf_stc
#print axioms GraphPebbling.PaperF.thm_Kn_stc
#print axioms GraphPebbling.PaperF.thm_Kn_minus_matching_stc
#print axioms GraphPebbling.PaperF.menger_two_paths
#print axioms GraphPebbling.PaperF.delivers_two_restricted
#print axioms GraphPebbling.PaperF.diam2_no_le3_delivery
#print axioms GraphPebbling.PaperF.diam2_no_four_delivery
#print axioms GraphPebbling.PaperF.diam2_triple_raise_or_exceptional
#print axioms GraphPebbling.PaperF.thm_diam2_two_target
#print axioms GraphPebbling.PaperF.thm_diam2_plus4
#print axioms GraphPebbling.PaperF.thm_diam2_class1_piK
#print axioms GraphPebbling.PaperF.cor_diam2_prelim_closures
