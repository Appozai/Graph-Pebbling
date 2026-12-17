import Balance
import Main
import FixedDemands
import TrimmedSupport
import PaperAComplete
import PaperA_Formulations
import AppendixA_ManyOrigin
import AppendixB_Farkas
import AppendixB_RealRelaxation

/-!
# Paper A Exact-Type Signature and Strict Axiom Verification Gate (`CheckAllA.lean`)

Mechanically verifies:
1. Exact elaborated theorem signatures (`example : <intended prop> := @Qualified.theoremName`)
   across the balance core (`Balance.lean`), main bipartite-square disproof (`Main.lean`),
   trimmed support supplement (`TrimmedSupport.lean`), fixed-demand Herscovici extension
   (`FixedDemands.lean`), and Paper A completeness module (`PaperAComplete.lean`).
2. `#print axioms` on every exported theorem so an automated gate confirms strict containment
   in `{propext, Classical.choice, Quot.sound}`.
-/

-- ============================================================================
-- 1. Balance core exact signature checks
-- ============================================================================

example :
    ∀ (k : BipartiteBalance.Kind) (x g a b m z : Nat),
      BipartiteBalance.Local k x g a b → 2 * m + g ≤ x + a →
      BipartiteBalance.rate k z * m + 2 * z * g ≤ 2 * z * BipartiteBalance.credit k x + 2 * z * b :=
  @BipartiteBalance.local_balance

example :
    ∀ {V : Type} (l : List V) (y : V → V → Nat) (k : V → BipartiteBalance.Kind) (x g z : V → Nat),
      (∀ i, 2 * BipartiteBalance.total l (y i) + g i ≤ x i + BipartiteBalance.arrivals l y i) →
      (∀ i, BipartiteBalance.Local (k i) (x i) (g i) (BipartiteBalance.arrivals l y i) (BipartiteBalance.usable l y k i)) →
      (∀ i j, 0 < y i j → k i ≠ .dormant → 2 * z j ≤ BipartiteBalance.rate (k i) (z i)) →
      BipartiteBalance.total l (fun i => z i * g i) ≤ BipartiteBalance.total l (fun i => z i * BipartiteBalance.credit (k i) (x i)) :=
  @BipartiteBalance.balance_certificate

example :
    ∀ (k : BipartiteBalance.Kind) (w v : Nat) (d e : Bool),
      k ≠ .dormant →
      (k ≠ .plain → d = false) →
      ((v = 2 * w ∧ ((d = true ∨ k ≠ .plain) → e = true)) ∨ w = 2 * v) →
      2 * BipartiteBalance.scaled v e ≤ BipartiteBalance.rate k (BipartiteBalance.scaled w d) :=
  @BipartiteBalance.arc_rate

example :
    ∀ (ordinary ceiling count : Nat),
      ordinary = 8 * ceiling → count * ceiling < ordinary + ceiling → count ≤ 8 :=
  @BipartiteBalance.crossing_count

example :
    ∀ (p₀ b f : Nat),
      p₀ + 24 * 65536 * b + 1 = f → f ≤ p₀ + 3 * 65536 * (8 * b) → False :=
  @BipartiteBalance.square_contradiction

example :
    ∀ (p₀ b f extra : Nat),
      extra < b → p₀ + 3 * (2097152 * b) = f + extra → f ≤ p₀ + 3 * 65536 * (8 * b) → False :=
  @BipartiteBalance.scalar_contradiction

-- ============================================================================
-- 2. Main bipartite-square Graham disproof & TrimmedSupport exact signatures
-- ============================================================================

example :
    ∀ {L : Nat} (hL : 4 ≤ L), BipartiteSquare.Connected (BipartiteSquare.JGraph L hL) :=
  @BipartiteSquare.JGraph_connected

example :
    ∀ {L : Nat} (hL : 4 ≤ L), BipartiteSquare.Bipartite (BipartiteSquare.JGraph L hL) :=
  @BipartiteSquare.JGraph_bipartite

example :
    ∀ {L : Nat} (hL : 4 ≤ L), BipartiteSquare.HasExactPrice (BipartiteSquare.JGraph L hL) (BipartiteSquare.FParam L) :=
  @BipartiteSquare.factor_exact_price

example :
    ∀ (L : Nat) (hL21 : 2 ^ 21 ≤ L),
      let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
      BipartiteSquare.Connected (BipartiteSquare.JGraph L hL) ∧
      BipartiteSquare.Bipartite (BipartiteSquare.JGraph L hL) ∧
      BipartiteSquare.HasExactPrice (BipartiteSquare.JGraph L hL) (BipartiteSquare.FParam L) ∧
      BipartiteSquare.mass (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL)) (BipartiteSquare.X0 hL) =
        BipartiteSquare.FParam L * BipartiteSquare.FParam L + (3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L - 1 ∧
      (∀ p, BipartiteSquare.X0 hL p = 0 ∨ 3 ≤ BipartiteSquare.X0 hL p) ∧
      ¬ BipartiteSquare.Solves (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL)) (BipartiteSquare.X0 hL)
          (BipartiteSquare.pD L, BipartiteSquare.pD L) :=
  @BipartiteSquare.main_parametric_bipartite_square_disproof

example :
    ∀ (L : Nat) (hL21 : 2 ^ 21 ≤ L),
      let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
      BipartiteSquare.Connected (BipartiteSquare.JGraph L hL) ∧
      BipartiteSquare.Bipartite (BipartiteSquare.JGraph L hL) ∧
      BipartiteSquare.HasExactPrice (BipartiteSquare.JGraph L hL) (BipartiteSquare.FParam L) ∧
      BipartiteSquare.mass (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL)) (BipartiteSquare.X0Exact hL) =
        BipartiteSquare.FParam L * BipartiteSquare.FParam L ∧
      (∀ p, BipartiteSquare.X0Exact hL p = 0 ∨ 3 ≤ BipartiteSquare.X0Exact hL p) ∧
      ¬ BipartiteSquare.Solves (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL)) (BipartiteSquare.X0Exact hL)
          (BipartiteSquare.pD L, BipartiteSquare.pD L) :=
  @BipartiteSquare.main_exact_budget_with_support

example :
    ∀ (G : Nat),
      ∃ (V : Type) (J : BipartiteSquare.Graph V) (P : Nat) (X : BipartiteSquare.Board (V × V)) (t : V × V),
        BipartiteSquare.Connected J ∧ BipartiteSquare.Bipartite J ∧ BipartiteSquare.HasExactPrice J P ∧
        P * P + G ≤ BipartiteSquare.mass (BipartiteSquare.Cart J J) X ∧
        (∀ p, X p = 0 ∨ 3 ≤ X p) ∧
        ¬ BipartiteSquare.Solves (BipartiteSquare.Cart J J) X t :=
  @BipartiteSquare.main_unbounded_additive_gap

example : ¬ BipartiteSquare.UniversalGrahamSquareBipartite :=
  @BipartiteSquare.refutes_universal_graham_square_bipartite

example : ¬ BipartiteSquare.UniversalGraham :=
  @BipartiteSquare.refutes_universal_graham

-- ============================================================================
-- 3. Herscovici (s, t)-pebbling extension exact signature checks
-- ============================================================================

example :
    ∀ {L : Nat} (hL : 4 ≤ L) (k : Nat), 1 ≤ k →
      BipartiteSquare.Many.ExactAtWorst (BipartiteSquare.JGraph L hL) (BipartiteSquare.pD L) k (k * BipartiteSquare.FParam L) :=
  @BipartiteSquare.Many.price_all

example :
    ∀ (K : Nat) {L : Nat} (hL21 : 2 ^ 21 ≤ L), 1 ≤ K →
      let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
      ¬ BipartiteSquare.Many.Delivers (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL))
          (BipartiteSquare.Many.stock K hL) (BipartiteSquare.pD L, BipartiteSquare.pD L) K :=
  @BipartiteSquare.Many.stock_not_solves

example :
    ∀ {L : Nat} (hL21 : 2 ^ 21 ≤ L) (K : Nat), 1 ≤ K →
      let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
      BipartiteSquare.mass (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL))
          (BipartiteSquare.Many.stock K hL) + 1 + (24 * BipartiteSquare.UParam * K) * BipartiteSquare.BParam L =
        K * 2 ^ (2 * BipartiteSquare.DParam L) + (3 * L) * BipartiteSquare.BParam L :=
  @BipartiteSquare.Many.exact_margin

example :
    ∀ (N R : Nat),
      ∃ (V : Type) (G : BipartiteSquare.Graph V) (r : V) (F : Nat),
        BipartiteSquare.Connected G ∧ BipartiteSquare.Bipartite G ∧ 0 < F ∧
        (∀ k : Nat, 1 ≤ k → BipartiteSquare.Many.ExactAtWorst G r k (k * F)) ∧
        ∀ s t : Nat, 1 ≤ s → 1 ≤ t → s * t ≤ N →
          ∃ X : BipartiteSquare.Board (V × V),
            s * F * (t * F) + R ≤ BipartiteSquare.mass (BipartiteSquare.Cart G G) X ∧
            (∀ v, X v = 0 ∨ 3 ≤ X v) ∧
            ¬ BipartiteSquare.Many.Delivers (BipartiteSquare.Cart G G) X (r, r) (s * t) :=
  @BipartiteSquare.Many.simultaneous_range

-- ============================================================================
-- 4. PaperAComplete: intermediate lemmas, rem:word-order, Section 7 asymptotics
-- ============================================================================

example :
    ∀ {L : Nat} (hL : 4 ≤ L),
      BipartiteSquare.Connected (BipartiteSquare.JGraph L hL) ∧
      BipartiteSquare.Bipartite (BipartiteSquare.JGraph L hL) ∧
      (∀ v : BipartiteSquare.JVert L, BipartiteSquare.JUpPath L (BipartiteSquare.p0 L) v ∧ BipartiteSquare.JUpPath L v (BipartiteSquare.pD L)) ∧
      (∀ a : BipartiteSquare.Letter L,
        BipartiteSquare.word7 hL a ≠ BipartiteSquare.word9 hL a ∧
        (∀ v : BipartiteSquare.JVert L, (BipartiteSquare.JGraph L hL).adj (BipartiteSquare.word8 hL a) v ↔
          v = BipartiteSquare.word7 hL a ∨ v = BipartiteSquare.word9 hL a) ∧
        ((BipartiteSquare.JGraph L hL).verts.filter
          (fun v => decide (v = BipartiteSquare.word7 hL a ∨ v = BipartiteSquare.word9 hL a))).length = 2) ∧
      (∀ {u v : BipartiteSquare.JVert L}, BipartiteSquare.JUpPath L u v →
        ∀ {j₀ hj7₀ hjD₀ w₀ hlen₀}, u = BipartiteSquare.JVert.word j₀ hj7₀ hjD₀ w₀ hlen₀ →
        v.rank < BipartiteSquare.DParam L →
        ∃ j hj7 hjD w hlen, v = BipartiteSquare.JVert.word j hj7 hjD w hlen ∧
          ∀ a ∈ w₀.letters, a ∈ w.letters) :=
  @GraphPebbling.PaperA.lemma_J_basic

example :
    ∀ {L : Nat} (_hL : 4 ≤ L),
      (BipartiteSquare.allWords L).length ≤ (BipartiteSquare.mParam L) ^ (BipartiteSquare.mParam L + 1) ∧
      (BipartiteSquare.allWordVerts L).length ≤ BipartiteSquare.DParam L * (BipartiteSquare.mParam L) ^ (BipartiteSquare.mParam L + 1) ∧
      6 * BipartiteSquare.DParam L * (BipartiteSquare.mParam L) ^ (BipartiteSquare.mParam L + 1) < 2 ^ BipartiteSquare.hParam L :=
  @GraphPebbling.PaperA.lemma_size

example :
    ∀ {L : Nat} (A : List (BipartiteSquare.Letter L)), A ≠ [] → A.Nodup →
      ∃ w : BipartiteSquare.Word L, (∀ a ∈ w.letters, a ∈ A) ∧ (A.length + 3) / 4 ≤ w.letters.length :=
  @GraphPebbling.PaperA.lemma_selection_ceil

example :
    ∀ {L : Nat} (hL : 4 ≤ L),
      BipartiteSquare.Connected (GraphPebbling.PaperA.JUnordGraph L hL) ∧
      BipartiteSquare.Bipartite (GraphPebbling.PaperA.JUnordGraph L hL) ∧
      BipartiteSquare.HasExactPrice (GraphPebbling.PaperA.JUnordGraph L hL) (BipartiteSquare.FParam L) :=
  fun hL => ⟨GraphPebbling.PaperA.JUnordGraph_connected hL, GraphPebbling.PaperA.JUnordGraph_bipartite hL,
             GraphPebbling.PaperA.JUnordGraph_exact_price hL⟩

example :
    ∀ {L : Nat} (_hL : 4 ≤ L),
      (GraphPebbling.PaperA.allJUnordVerts L).length ≤
        (BipartiteSquare.DParam L + 1) + BipartiteSquare.DParam L * 2 ^ BipartiteSquare.mParam L :=
  @GraphPebbling.PaperA.JUnordGraph_wordVerts_lt

example :
    ∀ (L : Nat) (hL21 : 2 ^ 21 ≤ L),
      let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
      let JU := GraphPebbling.PaperA.JUnordGraph L hL
      let pDU := GraphPebbling.PaperA.JUnordVert.spine (BipartiteSquare.DParam L) (Nat.le_refl _)
      BipartiteSquare.Connected JU ∧ BipartiteSquare.Bipartite JU ∧ BipartiteSquare.HasExactPrice JU (BipartiteSquare.FParam L) ∧
      ∃ X : BipartiteSquare.Board (GraphPebbling.PaperA.JUnordVert L × GraphPebbling.PaperA.JUnordVert L),
        BipartiteSquare.mass (BipartiteSquare.Cart JU JU) X =
          BipartiteSquare.FParam L * BipartiteSquare.FParam L + (3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L - 1 ∧
        (∀ p, X p = 0 ∨ 3 ≤ X p) ∧
        ¬ BipartiteSquare.Solves (BipartiteSquare.Cart JU JU) X (pDU, pDU) :=
  @GraphPebbling.PaperA.JUnordGraph_main_disproof

example :
    let L := 2 ^ 21
    let hL21 : 2 ^ 21 ≤ L := Nat.le_refl _
    let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
    3 * L - 24 * BipartiteSquare.UParam = 4718592 ∧
    BipartiteSquare.BParam L = 2 ^ 2097151 ∧
    BipartiteSquare.mass (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL)) (BipartiteSquare.X0 hL) + 1 =
      BipartiteSquare.FParam L * BipartiteSquare.FParam L + 4718592 * 2 ^ 2097151 :=
  @GraphPebbling.PaperA.sec7_concrete_L_2pow21

example :
    ∀ {L : Nat} (_hL : 4 ≤ L),
      2 ^ (2 ^ (L - 1)) - 1 ≤ (BipartiteSquare.allJVerts L).length ∧
      (BipartiteSquare.allJVerts L).length < 2 ^ BipartiteSquare.hParam L ∧
      2 ^ (2 ^ (3 * L - 1)) ≤ BipartiteSquare.FParam L :=
  @GraphPebbling.PaperA.sec7_doubly_exponential_growth

example :
    ∀ (N : Nat) (L : Nat), max (2 ^ 21) N ≤ L →
      N * ((3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L) < BipartiteSquare.FParam L * BipartiteSquare.FParam L :=
  @GraphPebbling.PaperA.sec7_ratio_lower_bound_limit_one

-- ============================================================================
-- 5. PaperA_Formulations: HHH/Lourdusamy refutations, scattered demands, rubbling
-- ============================================================================

example :
    ¬ BipartiteSquare.UniversalGraham ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_2_1 ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_2_2 ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_2_4 ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_2_5 ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_2_6 ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_Prod_3_7 ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_Prod_3_8 ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_4_1 ∧
    ¬ GraphPebbling.PaperA.Formulations.HHH_4_2 ∧
    ¬ GraphPebbling.PaperA.Formulations.Lourdusamy_Conj_3_3 :=
  @GraphPebbling.PaperA.Formulations.refutes_all_HHH_formulations_and_Lourdusamy

example :
    ∀ (N R : Nat),
      ∃ (V : Type) (G : BipartiteSquare.Graph V) (r : V) (F : Nat),
        BipartiteSquare.Connected G ∧ BipartiteSquare.Bipartite G ∧ 0 < F ∧
        (∀ k : Nat, 1 ≤ k → BipartiteSquare.Many.ExactAtWorst G r k (k * F)) ∧
        ∀ t : Nat, 1 ≤ t → t ≤ N →
          ∃ X : BipartiteSquare.Board (V × V),
            F * (t * F) + R ≤ BipartiteSquare.mass (BipartiteSquare.Cart G G) X ∧
            (∀ v, X v = 0 ∨ 3 ≤ X v) ∧
            ¬ BipartiteSquare.Many.Delivers (BipartiteSquare.Cart G G) X (r, r) t :=
  @GraphPebbling.PaperA.Formulations.refutes_Lourdusamy_simultaneous_range

example :
    ∀ (m R : Nat), 2 ≤ m →
      ∃ (V : Type) (_ : DecidableEq V) (A : BipartiteSquare.Graph V) (D : BipartiteSquare.Board V) (P : Nat),
        BipartiteSquare.Connected A ∧ BipartiteSquare.Bipartite A ∧ 0 < P ∧
        (A.verts.filter (fun v => decide (D v = 1))).length = m ∧
        (∀ v, D v = 0 ∨ D v = 1) ∧
        GraphPebbling.PaperA.Formulations.HasExactDistPrice A D P ∧
        ∃ X : BipartiteSquare.Board (V × V),
          P * P + R ≤ BipartiteSquare.mass (BipartiteSquare.Cart A A) X ∧
          ¬ GraphPebbling.PaperA.Formulations.CoversDist (BipartiteSquare.Cart A A) X
              (GraphPebbling.PaperA.Formulations.tensorDist D D) :=
  @GraphPebbling.PaperA.Formulations.scattered_product_demands_disproof

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W]
      (G : BipartiteSquare.Graph V) (H : BipartiteSquare.Graph W) (X : BipartiteSquare.Board V) (Y : BipartiteSquare.Board W),
      GraphPebbling.PaperA.Formulations.RubSolvable G X →
      GraphPebbling.PaperA.Formulations.RubSolvable H Y →
      BipartiteSquare.mass (BipartiteSquare.Cart G H) (GraphPebbling.PaperA.Formulations.tensorDist X Y) =
        BipartiteSquare.mass G X * BipartiteSquare.mass H Y ∧
      GraphPebbling.PaperA.Formulations.RubSolvable (BipartiteSquare.Cart G H)
        (GraphPebbling.PaperA.Formulations.tensorDist X Y) :=
  @GraphPebbling.PaperA.Formulations.optimal_rubbling_product

-- ============================================================================
-- 6. Appendix A: Asymmetric many-origin bipartite counterexample
-- ============================================================================

example :
    ∀ {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R), 1 ≤ T →
      BipartiteSquare.HasUpperPrice (GraphPebbling.PaperA.AppendixA.JRTGraph L R T hL hR)
        (GraphPebbling.PaperA.AppendixA.FParamR L R + 4 * T) :=
  @GraphPebbling.PaperA.AppendixA.prop_many_origin_factor

example :
    ∀ {L T : Nat} (hL21 : 2 ^ 21 ≤ L) (hT : 1 ≤ T),
      let hL : 4 ≤ L := by have : 2 ^ 21 = 2097152 := rfl; omega
      let E := GraphPebbling.PaperA.AppendixA.DParamR L 1
      let Q := GraphPebbling.PaperA.AppendixA.FParamR L 1
      let R := (T * Q) ^ 2
      let hR : 1 ≤ R := by
        have hQ : 1 ≤ Q := BipartiteSquare.two_pow_pos E
        have hTQ : 1 ≤ T * Q := Nat.mul_pos hT hQ
        dsimp only [R]; rw [Nat.pow_two]; exact Nat.mul_pos hTQ hTQ
      let H := GraphPebbling.PaperA.AppendixA.JRTGraph L 1 1 hL (Nat.le_refl 1)
      let G := GraphPebbling.PaperA.AppendixA.JRTGraph L R T hL hR
      let P := GraphPebbling.PaperA.AppendixA.FParamR L R + 4 * T
      let M := L * GraphPebbling.PaperA.AppendixA.BParamR L R
      let P0 := P * Q - 3 * M
      let X := GraphPebbling.PaperA.AppendixA.XMany (T := T) hL hR P0
      BipartiteSquare.Connected G ∧ BipartiteSquare.Bipartite G ∧ BipartiteSquare.Connected H ∧ BipartiteSquare.Bipartite H ∧
      (∀ a : Fin T, (G.verts.filter (fun v => @decide (G.adj (.x a) v) (Classical.propDecidable _))).length = T - a.val) ∧
      BipartiteSquare.HasExactPrice H Q ∧ BipartiteSquare.HasUpperPrice G P ∧
      BipartiteSquare.mass (BipartiteSquare.Cart G H) X = P * Q ∧
      (∀ a : Fin T, 2 < X (.x a, .x ⟨0, Nat.zero_lt_one⟩) ∧
        X (.x a, .x ⟨0, Nat.zero_lt_one⟩) = P0 / T + (if a.val < P0 % T then 1 else 0)) ∧
      (∀ a b, GraphPebbling.PaperA.AppendixA.RComp L R a b → X (GraphPebbling.PaperA.AppendixA.rcenterVert hL hR a b) = 3) ∧
      (∀ k : Nat, T = 2 ^ k → P0 % T = 0) ∧
      ¬ BipartiteSquare.Solves (BipartiteSquare.Cart G H) X
          (GraphPebbling.PaperA.AppendixA.pDR L R T hL hR, GraphPebbling.PaperA.AppendixA.pDR L 1 1 hL (Nat.le_refl 1)) :=
  @GraphPebbling.PaperA.AppendixA.thm_many_origin

-- ============================================================================
-- 7. Appendix B: Two-constraint real relaxation ρ, cut/packing duality & product
-- ============================================================================

example :
    ∀ {V : Type} [DecidableEq V] (K : Type) [GraphPebbling.PaperA.AppendixB.OrderedField K]
      (G : BipartiteSquare.Graph V), BipartiteSquare.Connected G → ∀ (t : V) (M : Nat),
      GraphPebbling.PaperA.AppendixB.HasExactRhoK G K t M ↔
      (∀ s k d τ, GraphPebbling.PaperA.AppendixB.HasDist G s t d → k ≤ d →
        GraphPebbling.PaperA.AppendixB.HasTau G s t k τ → 2 ^ k + G.verts.length - τ ≤ M) ∧
      (∃ s k d τ, GraphPebbling.PaperA.AppendixB.HasDist G s t d ∧ k ≤ d ∧
        GraphPebbling.PaperA.AppendixB.HasTau G s t k τ ∧ M = 2 ^ k + G.verts.length - τ) :=
  @GraphPebbling.PaperA.AppendixB.prop_rho_cut

example :
    ∀ {V : Type} [DecidableEq V] (K : Type) [GraphPebbling.PaperA.AppendixB.OrderedField K]
      (G : BipartiteSquare.Graph V), BipartiteSquare.Connected G → ∀ (t : V),
      ∃ M, GraphPebbling.PaperA.AppendixB.HasExactRhoK G K t M :=
  @GraphPebbling.PaperA.AppendixB.exists_hasExactRho

example :
    ∀ {V : Type} [DecidableEq V] {G : BipartiteSquare.Graph V} {s t : V} {d k τ : Nat},
      s ≠ t → GraphPebbling.PaperA.AppendixB.HasDist G s t d → 1 ≤ k → k ≤ d →
      GraphPebbling.PaperA.AppendixB.HasTau G s t k τ →
      (∀ ps : List (GraphPebbling.PaperA.AppendixB.SimplePath G s t),
        GraphPebbling.PaperA.AppendixB.packingScore G k ps ≤ (τ : Int)) ∧
      ∃ ps : List (GraphPebbling.PaperA.AppendixB.SimplePath G s t),
        GraphPebbling.PaperA.AppendixB.packingScore G k ps = (τ : Int) :=
  @GraphPebbling.PaperA.AppendixB.lem_packing

example :
    ∀ (a b δ ε : Nat) (mark : Nat → Nat → Bool),
      (∀ ch : List (Nat × Nat), GraphPebbling.PaperA.AppendixB.GridChain a b ch →
        (ch.filter (fun p => !mark p.1 p.2)).length ≤ δ + ε) →
      (a - δ) * (b - ε) ≤
        ((GraphPebbling.PaperA.AppendixB.gridCells a b).filter (fun p => mark p.1 p.2)).length :=
  @GraphPebbling.PaperA.AppendixB.rectangle_lemma

example :
    ∀ {V W : Type} [DecidableEq V] [DecidableEq W]
      (K : Type) [GraphPebbling.PaperA.AppendixB.OrderedField K]
      {G : BipartiteSquare.Graph V} {H : BipartiteSquare.Graph W},
      BipartiteSquare.Connected G → BipartiteSquare.Connected H →
      ∀ (a : V) (b : W) {p q r P Q : Nat},
      GraphPebbling.PaperA.AppendixB.HasExactRhoK G K a p →
      GraphPebbling.PaperA.AppendixB.HasExactRhoK H K b q →
      GraphPebbling.PaperA.AppendixB.HasExactRhoK (BipartiteSquare.Cart G H) K (a, b) r →
      GraphPebbling.PaperA.AppendixB.HasRootedUpperPrice G a P →
      GraphPebbling.PaperA.AppendixB.HasRootedUpperPrice H b Q →
      r ≤ p * q ∧ p * q ≤ P * Q :=
  @GraphPebbling.PaperA.AppendixB.thm_rho_product_full

-- ============================================================================
-- 8. Strict axiom prints
-- ============================================================================

#print axioms BipartiteBalance.local_balance
#print axioms BipartiteBalance.balance_certificate
#print axioms BipartiteBalance.arc_rate
#print axioms BipartiteBalance.crossing_count
#print axioms BipartiteBalance.square_contradiction
#print axioms BipartiteBalance.scalar_contradiction
#print axioms BipartiteSquare.JGraph_connected
#print axioms BipartiteSquare.JGraph_bipartite
#print axioms BipartiteSquare.factor_exact_price
#print axioms BipartiteSquare.main_parametric_bipartite_square_disproof
#print axioms BipartiteSquare.main_exact_budget_disproof
#print axioms BipartiteSquare.trimmed_origin_lower
#print axioms BipartiteSquare.trimmed_no_small_piles
#print axioms BipartiteSquare.main_exact_budget_with_support
#print axioms BipartiteSquare.main_unbounded_additive_gap
#print axioms BipartiteSquare.refutes_universal_graham_square_bipartite
#print axioms BipartiteSquare.refutes_universal_graham
#print axioms BipartiteSquare.Many.price_all
#print axioms BipartiteSquare.Many.stock_not_solves
#print axioms BipartiteSquare.Many.exact_margin
#print axioms BipartiteSquare.Many.simultaneous_range
#print axioms GraphPebbling.PaperA.lemma_J_basic
#print axioms GraphPebbling.PaperA.lemma_size
#print axioms GraphPebbling.PaperA.lemma_selection_ceil
#print axioms GraphPebbling.PaperA.lemma_hub_zero_helpers
#print axioms GraphPebbling.PaperA.lemma_S_standalone
#print axioms GraphPebbling.PaperA.JUnordGraph_bipartite
#print axioms GraphPebbling.PaperA.JUnordGraph_connected
#print axioms GraphPebbling.PaperA.JUnordGraph_wordVerts_lt
#print axioms GraphPebbling.PaperA.JUnordGraph_exact_price
#print axioms GraphPebbling.PaperA.JUnordGraph_main_disproof
#print axioms GraphPebbling.PaperA.sec7_concrete_L_2pow21
#print axioms GraphPebbling.PaperA.sec7_doubly_exponential_growth
#print axioms GraphPebbling.PaperA.sec7_ratio_lower_bound_limit_one
#print axioms GraphPebbling.PaperA.Formulations.refutes_all_HHH_formulations_and_Lourdusamy
#print axioms GraphPebbling.PaperA.Formulations.refutes_Lourdusamy_simultaneous_range
#print axioms GraphPebbling.PaperA.Formulations.scattered_product_demands_disproof
#print axioms GraphPebbling.PaperA.Formulations.optimal_rubbling_product
#print axioms GraphPebbling.PaperA.AppendixA.JRT_1_1_exact_price
#print axioms GraphPebbling.PaperA.AppendixA.prop_many_origin_factor
#print axioms GraphPebbling.PaperA.AppendixA.thm_many_origin
#print axioms GraphPebbling.PaperA.AppendixB.prop_rho_cut
#print axioms GraphPebbling.PaperA.AppendixB.exists_hasExactRho
#print axioms GraphPebbling.PaperA.AppendixB.lem_packing
#print axioms GraphPebbling.PaperA.AppendixB.rectangle_lemma
#print axioms GraphPebbling.PaperA.AppendixB.thm_rho_product
#print axioms GraphPebbling.PaperA.AppendixB.thm_rho_product_full
