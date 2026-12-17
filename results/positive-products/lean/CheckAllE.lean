/-
Paper E: Exact Expected-Type & Axiom Statement Checks (`CheckAllE.lean`)
Imports all 7 Paper E modules:
  `PaperE_SquareCert`, `PaperE_BlockAssemblies`, `PaperE_TheoremB_Steps`,
  `PaperE_TheoremB`, `PaperE_Obstruction`, `PaperE_PositiveProducts_Part1`,
  `PaperE_PositiveProducts`.
Checks exact expected proposition types (`example : <intended prop> := @...`) and
verifies `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
-/

import PaperE_SquareCert
import PaperE_BlockAssemblies
import PaperE_TheoremB_Steps
import PaperE_TheoremB
import PaperE_Obstruction
import PaperE_PositiveProducts_Part1
import PaperE_PositiveProducts

open GraphPebbling.Core
open GraphPebbling.PaperD
open GraphPebbling.PaperE

/-! ## Part 1: Clique/`C_4` Block Assemblies (`PaperE_SquareCert`, `PaperE_BlockAssemblies`, `PaperE_TheoremB`) -/

example :
    ∀ a b c x y z : Nat,
      diffS x y z (2 ^ a) (2 ^ b) (2 ^ c) ≤ 0 ∧
      diffJ x y z (2 ^ a) (2 ^ b) (2 ^ c) ≤ 0 :=
  @GraphPebbling.PaperE.thm_square_private_ineq

example :
    ∀ a b c x y z : Nat,
      scoreS x (2 ^ a) + scoreS y (2 ^ b) + scoreS z (2 ^ c) ≤
        2 * sqM (2 ^ a) (2 ^ b) (2 ^ c) +
          scoreS (twoGateHarvest (x / 2) y z) (sqW (2 ^ a) (2 ^ b) (2 ^ c)) :=
  @GraphPebbling.PaperE.thm_square_S

example :
    ∀ a b c x y z : Nat,
      scoreJ x (2 ^ a) + scoreJ y (2 ^ b) + scoreJ z (2 ^ c) ≤
        sqShift x y z (2 ^ a) (2 ^ b) (2 ^ c) +
          2 * sqM (2 ^ a) (2 ^ b) (2 ^ c) +
          sqCap (twoGateHarvest (x / 2) y z) y z (2 ^ a) (2 ^ b) (2 ^ c) :=
  @GraphPebbling.PaperE.thm_square_J

example :
    ∀ T : BlockTree, HasExactRootedPrice T.graph none 1 (T.K + 1) :=
  @GraphPebbling.PaperE.blockTree_exact_price

example :
    ∀ {W : Type} [DecidableEq W] (T : BlockTree) (H : Graph W) (b : W) (q : Nat),
      H.order ≤ q →
      HasRootedUpper H b 1 q →
      PassesTestS H b q →
      PassesTestD H b q →
      HasRootedUpper (Cart T.graph H) (none, b) 1 ((T.K + 1) * q) :=
  @GraphPebbling.PaperE.thm_block_transfer_TheoremA

example :
    ∀ T : BlockTree, IsCliqueC4 T → FullS T ∧ FullJ T :=
  @GraphPebbling.PaperE.thm_block_full_S_J

example :
    ∀ T : BlockTree, IsCliqueC4 T →
      PassesTestS T.graph none (T.K + 1) ∧ PassesTestD T.graph none (T.K + 1) :=
  @GraphPebbling.PaperE.thm_block_tests_TheoremB

example :
    ∀ T₁ T₂ : BlockTree, IsCliqueC4 T₂ →
      HasRootedUpper (Cart T₁.graph T₂.graph) (none, none) 1 ((T₁.K + 1) * (T₂.K + 1)) :=
  @GraphPebbling.PaperE.thm_blockTree_clique_c4_product

example :
    ∀ T₁ T₂ : BlockTree, IsCliqueC4 T₁ → IsCliqueC4 T₂ →
      HasRootedUpper (Cart T₁.graph T₂.graph) (none, none) 1 ((T₁.K + 1) * (T₂.K + 1)) :=
  @GraphPebbling.PaperE.thm_clique_c4_product

/-! ## Part 2: Transfer Obstruction & 8-Vertex Factor Certification (`PaperE_Obstruction`) -/

example :
    (∀ r : Fin 8, HasExactRootedPrice L13_Graph r 1 8) ∧
    HasExactGlobalKPrice L13_Graph 1 8 :=
  @GraphPebbling.PaperE.L13_Graph_global_class0

example : HasExactRootedPrice L11_Graph 0 1 8 :=
  @GraphPebbling.PaperE.L11_Graph_root0_price

example :
    mass (Cart K2Graph L11_Graph) X0_L11 = 13 ∧
    ¬ Delivers (Cart K2Graph L11_Graph) X0_L11 (0, 0) 1 ∧
    (∀ E : Board (Fin 2 × Fin 8), Reach (Cart K2Graph L11_Graph) X0_L11 E →
      mass L11_Graph (fibre E 0) ≤ 4) ∧
    ¬ (∃ E : Board (Fin 2 × Fin 8), Reach (Cart K2Graph L11_Graph) X0_L11 E ∧
      mass (Cart K2Graph L11_Graph) X0_L11 ≤ mass L11_Graph (fibre E 0) + 8) :=
  @GraphPebbling.PaperE.thm_universal_transfer_false

/-! ## Part 3: Positive Cartesian Products — Part 1 (`PaperE_PositiveProducts_Part1`) -/

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W]
      {G : Graph V} {H : Graph W} {f : V → W},
      IsWeakCover G H f → ∀ {r : V} {k P : Nat},
      HasRootedUpper G r k P → HasRootedUpper H (f r) k P :=
  @GraphPebbling.PaperE.thm_weakCover_rooted_upper

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W]
      {G : Graph V} {H : Graph W} {f : V → W},
      IsWeakCover G H f → ∀ {k P : Nat},
      HasGlobalKUpper G k P → HasGlobalKUpper H k P :=
  @GraphPebbling.PaperE.thm_weakCover_global_upper

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V), Connected G →
      ∀ (a : V) (p : Nat),
      HasRootedUpper G a 1 p → HasRootedOddTPP G a p 2 →
      HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p) ∧
      HasRootedOddTPP (Cart G K2Graph) (a, 0) (2 * p) 2 ∧
      HasRootedUpper (Cart G K2Graph) (a, 1) 1 (2 * p) ∧
      HasRootedOddTPP (Cart G K2Graph) (a, 1) (2 * p) 2 :=
  @GraphPebbling.PaperE.thm_odd2pp_K2_closure

example :
    ∀ (d : Nat) (r : PowVert (Fin 2) d),
      HasRootedUpper (HypercubeGraph d) r 1 (2 ^ d) ∧
      HasRootedOddTPP (HypercubeGraph d) r (2 ^ d) 2 :=
  @GraphPebbling.PaperE.thm_chung_hypercube_odd2pp

example :
    ∀ d : Nat, HasExactGlobalKPrice (HypercubeGraph d) 1 (2 ^ d) :=
  @GraphPebbling.PaperE.thm_chung_hypercube_exact

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V), Connected G →
      ∀ (a : V) (p : Nat),
      HasRootedUpper G a 1 p → HasRootedOddTPP G a p 2 →
      ∀ (d : Nat) (r : PowVert (Fin 2) d),
        HasRootedUpper (Cart G (HypercubeGraph d)) (a, r) 1 (2 ^ d * p) ∧
        HasRootedOddTPP (Cart G (HypercubeGraph d)) (a, r) (2 ^ d * p) 2 :=
  @GraphPebbling.PaperE.thm_odd2pp_Qd_closure

example : L10_Graph.order = 8 :=
  @GraphPebbling.PaperE.L10_Graph_order

example :
    ((List.finRange 8).flatMap (fun u =>
      (List.finRange 8).filter (fun v => u.val < v.val && l10AdjBool u v))).length = 10 :=
  @GraphPebbling.PaperE.L10_Graph_edge_count

example : IsWeakCover (HypercubeGraph 4) L10_Graph f_Q4_L10 :=
  @GraphPebbling.PaperE.f_Q4_L10_weakCover

example :
    ∀ k : Nat, HasExactGlobalKPrice (CartPow L10_Graph k) 1 (16 ^ k) :=
  @GraphPebbling.PaperE.thm_L10_powers

example : HasExactGlobalKPrice (Cart L10_Graph L10_Graph) 1 256 :=
  @GraphPebbling.PaperE.thm_L10_sq_256

example :
    ∀ k : Nat, 1 ≤ k → HasExactRootedPrice L10_Graph 0 k (8 * k + 2) :=
  @GraphPebbling.PaperE.thm_L10_root0_all_k

example :
    HasExactRootedPrice L10_Graph 0 1 10 ∧ HasExactRootedPrice L10_Graph 0 2 18 :=
  @GraphPebbling.PaperE.thm_L10_root0_exact

example :
    ∀ (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n),
      HasExactRootedPrice (Cart (PathGraph m) (PathGraph n)) (⟨0, hm⟩, ⟨0, hn⟩) 1 (2 ^ (m + n - 2)) ∧
      HasExactGlobalKPrice (Cart (PathGraph m) (PathGraph n)) 1 (2 ^ (m + n - 2)) :=
  @GraphPebbling.PaperE.thm_grids_exact

/-! ## Part 4: Positive Cartesian Products — Part 2 (`PaperE_PositiveProducts`) -/

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W] (F : Graph V) (a : V),
      (∀ u : V, u ≠ a → F.adj u a) →
      ∀ (H : Graph W) (b : W) (q : Nat),
      HasRootedUpper H b 1 q → HasRootedOddTPP H b q 2 →
      HasRootedUpper (Cart F H) (a, b) 1 (F.order * q) :=
  @GraphPebbling.PaperE.thm_odd2pp_universal_root

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (a : V) (p : Nat),
      HasRootedUpper G a 1 p → HasRootedOddTPP G a p 2 →
      ∀ m : Nat, HasRootedUpper (Cart G (StarGraph m)) (a, ⟨0, Nat.zero_lt_succ m⟩) 1 ((m + 1) * p) :=
  @GraphPebbling.PaperE.thm_odd2pp_star_center

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (a : V) (p : Nat),
      HasRootedUpper G a 1 p → HasRootedOddTPP G a p 2 →
      ∀ (n : Nat) (hn : 1 ≤ n), HasRootedUpper (Cart G (CompleteGraph n)) (a, ⟨0, hn⟩) 1 (n * p) :=
  @GraphPebbling.PaperE.thm_odd2pp_Kn

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V), Connected G →
      ∀ (a : V) (p : Nat),
      HasRootedUpper G a 1 p → HasRootedOddTPP G a p 2 →
      HasRootedUpper (Cart G C4Graph) (a, 0) 1 (4 * p) :=
  @GraphPebbling.PaperE.thm_odd2pp_C4

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V), Connected G →
      ∀ (a : V) (p : Nat),
      HasRootedUpper G a 1 p → HasRootedOddTPP G a p 2 →
      ∀ (r : Nat), 2 ≤ r →
      HasRootedUpper (Cart G (StarLeafGraph r)) (a, ⟨0, by omega⟩) 1 ((r + 2) * p) :=
  @GraphPebbling.PaperE.thm_odd2pp_K1r_leaf

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V), Connected G →
      ∀ (a : V) (p : Nat),
      HasRootedUpper G a 1 p → HasRootedOddTPP G a p 2 →
      HasRootedUpper (Cart G (StarLeafGraph 2)) (a, 0) 1 (4 * p) :=
  @GraphPebbling.PaperE.thm_odd2pp_P3

example :
    ∀ {V : Type} [DecidableEq V] (F : Graph V) (s : V), IsC2P F s →
      Connected F ∧
      HasExactRootedPrice F s 1 F.order ∧
      HasRootedOddTPP F s F.order 2 :=
  @GraphPebbling.PaperE.thm_C2P_class0_and_odd2pp

example :
    ∀ (n : Nat) {V W : Type} [DecidableEq V] [DecidableEq W]
      (F : Graph V) (s : V), F.order ≤ n → IsC2P F s →
      ∀ (H : Graph W), Connected H → ∀ (b : W) (q : Nat),
      HasRootedUpper H b 1 q → HasRootedOddTPP H b q 2 →
      HasRootedUpper (Cart F H) (s, b) 1 (F.order * q) :=
  @GraphPebbling.PaperE.thm_C2P_odd2pp

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W]
      (F : Graph V) (s : V), IsC2P F s →
      ∀ (J : Graph W) (t : W), IsC2P J t →
      HasExactRootedPrice (Cart F J) (s, t) 1 (F.order * J.order) :=
  @GraphPebbling.PaperE.thm_C2P_product

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W]
      (F : Graph V) (s : V), IsCint F s →
      ∀ (J : Graph W) (t : W), IsCint J t →
      HasExactRootedPrice (Cart F J) (s, t) 1 (F.order * J.order) :=
  @GraphPebbling.PaperE.thm_Cint_product

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W]
      (G : Graph V), Connected G → ∀ (a : V) (p : Nat),
      HasRootedUpper G a 1 p → HasRootedOddTPP G a p 2 →
      ∀ (H : Graph W) (side : W → Bool),
      (∃ x₁ x₂ : W, x₁ ≠ x₂ ∧ side x₁ = false ∧ side x₂ = false) →
      (∃ y₁ y₂ : W, y₁ ≠ y₂ ∧ side y₁ = true ∧ side y₂ = true) →
      (∀ u v : W, side u ≠ side v → H.adj u v) →
      ∀ b : W, HasRootedUpper (Cart G H) (a, b) 1 (p * H.order) :=
  @GraphPebbling.PaperE.thm_odd2pp_spanning_Krs

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W]
      (F : Graph V), Connected F → ∀ (s : V), HasRootedUpper F s 1 F.order →
      (∀ u v : V, u ≠ s → ¬ F.adj u s → v ≠ s → ¬ F.adj v s → u = v) →
      ∀ (J : Graph W), Connected J → ∀ (t : W), HasRootedUpper J t 1 J.order →
      (∀ u v : W, u ≠ t → ¬ J.adj u t → v ≠ t → ¬ J.adj v t → u = v) →
      HasExactRootedPrice (Cart F J) (s, t) 1 (F.order * J.order) :=
  @GraphPebbling.PaperE.thm_single_far_class0_product

example : HasRootedUpper (Cart L10_Graph L10_Graph) (0, 0) 1 144 :=
  @GraphPebbling.PaperE.thm_L10_sq_le_144

example :
    ∀ {W : Type} [DecidableEq W] (m : Nat), 2 ≤ m →
      ∀ (H : Graph W), Connected H → ∀ (b : W) (q : Nat),
      HasRootedUpper H b 1 q → HasRootedOddTPP H b q 2 →
      HasRootedUpper (Cart (K2mGraph m) H) (⟨0, by omega⟩, b) 1 ((m + 2) * q) :=
  @GraphPebbling.PaperE.thm_K2m_odd2pp

example :
    ∀ {W : Type} [DecidableEq W] (m : Nat), 2 ≤ m →
      ∀ (H : Graph W), Connected H → ∀ (b : W) (q : Nat),
      HasRootedUpper H b 1 q → HasRootedOddTPP H b q 2 →
      HasRootedUpper (Cart (DmGraph m) H) (⟨0, by omega⟩, b) 1 (max 8 (m + 4) * q) :=
  @GraphPebbling.PaperE.thm_Dm_odd2pp

example :
    HasExactRootedPrice (DmGraph 4) 0 1 8 ∧ HasRootedOddTPP (DmGraph 4) 0 8 2 :=
  @GraphPebbling.PaperE.thm_D4_odd2pp

example :
    HasExactRootedPrice (Cart (DmGraph 4) (DmGraph 4)) (0, 0) 1 64 :=
  @GraphPebbling.PaperE.thm_D4_sq_64

example :
    ∀ s : Nat,
      HasRootedUpper (Cart (DmGraph 4) (BouquetC4Graph s)) (0, ⟨0, Nat.zero_lt_succ _⟩) 1 (8 * (3 * s + 1)) :=
  @GraphPebbling.PaperE.thm_D4_Ws_bound

example :
    HasRootedUpper (Cart (DmGraph 4) (BouquetC4Graph 2)) (0, 0) 1 56 :=
  @GraphPebbling.PaperE.thm_D4_W_le_56

/-! ## Part 5: Strict Axiom Audits (`⊆ {propext, Classical.choice, Quot.sound}`) -/

#print axioms GraphPebbling.PaperE.thm_square_private_ineq
#print axioms GraphPebbling.PaperE.thm_square_S
#print axioms GraphPebbling.PaperE.thm_square_J
#print axioms GraphPebbling.PaperE.blockTree_exact_price
#print axioms GraphPebbling.PaperE.thm_block_transfer_TheoremA
#print axioms GraphPebbling.PaperE.thm_block_full_S_J
#print axioms GraphPebbling.PaperE.thm_block_tests_TheoremB
#print axioms GraphPebbling.PaperE.thm_blockTree_clique_c4_product
#print axioms GraphPebbling.PaperE.thm_clique_c4_product
#print axioms GraphPebbling.PaperE.L13_Graph_global_class0
#print axioms GraphPebbling.PaperE.L11_Graph_root0_price
#print axioms GraphPebbling.PaperE.thm_universal_transfer_false
#print axioms GraphPebbling.PaperE.thm_weakCover_rooted_upper
#print axioms GraphPebbling.PaperE.thm_weakCover_global_upper
#print axioms GraphPebbling.PaperE.thm_odd2pp_K2_closure
#print axioms GraphPebbling.PaperE.thm_chung_hypercube_odd2pp
#print axioms GraphPebbling.PaperE.thm_chung_hypercube_exact
#print axioms GraphPebbling.PaperE.thm_odd2pp_Qd_closure
#print axioms GraphPebbling.PaperE.L10_Graph_order
#print axioms GraphPebbling.PaperE.L10_Graph_edge_count
#print axioms GraphPebbling.PaperE.f_Q4_L10_weakCover
#print axioms GraphPebbling.PaperE.thm_L10_powers
#print axioms GraphPebbling.PaperE.thm_L10_sq_256
#print axioms GraphPebbling.PaperE.thm_L10_root0_all_k
#print axioms GraphPebbling.PaperE.thm_L10_root0_exact
#print axioms GraphPebbling.PaperE.thm_grids_exact
#print axioms GraphPebbling.PaperE.thm_odd2pp_universal_root
#print axioms GraphPebbling.PaperE.thm_odd2pp_star_center
#print axioms GraphPebbling.PaperE.thm_odd2pp_Kn
#print axioms GraphPebbling.PaperE.thm_odd2pp_C4
#print axioms GraphPebbling.PaperE.thm_odd2pp_K1r_leaf
#print axioms GraphPebbling.PaperE.thm_odd2pp_P3
#print axioms GraphPebbling.PaperE.thm_C2P_class0_and_odd2pp
#print axioms GraphPebbling.PaperE.thm_C2P_odd2pp
#print axioms GraphPebbling.PaperE.thm_C2P_product
#print axioms GraphPebbling.PaperE.thm_Cint_product
#print axioms GraphPebbling.PaperE.thm_odd2pp_spanning_Krs
#print axioms GraphPebbling.PaperE.thm_single_far_class0_product
#print axioms GraphPebbling.PaperE.thm_L10_sq_le_144
#print axioms GraphPebbling.PaperE.thm_K2m_odd2pp
#print axioms GraphPebbling.PaperE.thm_Dm_odd2pp
#print axioms GraphPebbling.PaperE.thm_D4_odd2pp
#print axioms GraphPebbling.PaperE.thm_D4_sq_64
#print axioms GraphPebbling.PaperE.thm_D4_Ws_bound
#print axioms GraphPebbling.PaperE.thm_D4_W_le_56
