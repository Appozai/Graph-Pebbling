import Balance
import Main
import FixedDemands

/-!
# Exact-Type Signature and Strict Axiom Verification Gate (`CheckAll.lean`)

Mechanically verifies:
1. Exact elaborated theorem signatures for all top-level theorems across the
   balance core (`Balance.lean`), the bipartite-square Graham disproof
   (`Model.lean` through `Main.lean`), and the fixed-demand Herscovici
   `(s, t)`-pebbling extension (`FixedLoss.lean`, `FixedDemands.lean`).
2. Two direct corollaries of the audited Herscovici theorems:
   - explicit fixed-pair refutation for every `s, t ≥ 1` and additive excess `R`, and
   - the concrete `s = t = 2`, `L = 2^21 + 1` bound `mass + 1 = (2F)^2 + 3 * 2^(2^21)`.
3. `#print axioms` on every exported theorem so an automated gate can confirm
   strict containment in `{propext, Classical.choice, Quot.sound}`.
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
-- 2. Main bipartite-square Graham disproof exact signature checks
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
      ¬ BipartiteSquare.Solves (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL)) (BipartiteSquare.X0Exact hL)
          (BipartiteSquare.pD L, BipartiteSquare.pD L) :=
  @BipartiteSquare.main_exact_budget_disproof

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

-- Concrete s = t = 2, L = 2^21 + 1 specialization check:
-- π_2(J, r) = π_2(J) = 2F and mass(stock 4) + 1 = (2F)^2 + 3 * 2^(2^21).
theorem concrete_s2_t2_bound :
    let L := 2 ^ 21 + 1
    let hL21 : 2 ^ 21 ≤ L := by omega
    let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
    BipartiteSquare.Connected (BipartiteSquare.JGraph L hL) ∧
    BipartiteSquare.Bipartite (BipartiteSquare.JGraph L hL) ∧
    BipartiteSquare.Many.ExactAtWorst (BipartiteSquare.JGraph L hL) (BipartiteSquare.pD L) 2 (2 * BipartiteSquare.FParam L) ∧
    BipartiteSquare.mass (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL))
        (BipartiteSquare.Many.stock 4 hL) + 1 =
      (2 * BipartiteSquare.FParam L) * (2 * BipartiteSquare.FParam L) + 3 * BipartiteSquare.BParam L ∧
    BipartiteSquare.BParam L = 2 ^ (2 ^ 21) ∧
    (∀ v, BipartiteSquare.Many.stock 4 hL v = 0 ∨ 3 ≤ BipartiteSquare.Many.stock 4 hL v) ∧
    ¬ BipartiteSquare.Many.Delivers (BipartiteSquare.Cart (BipartiteSquare.JGraph L hL) (BipartiteSquare.JGraph L hL))
        (BipartiteSquare.Many.stock 4 hL) (BipartiteSquare.pD L, BipartiteSquare.pD L) 4 := by
  dsimp only
  have hL21 : 2 ^ 21 ≤ 2 ^ 21 + 1 := by omega
  let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
  have hB : BipartiteSquare.BParam (2 ^ 21 + 1) = 2 ^ (2 ^ 21) := by
    unfold BipartiteSquare.BParam
    rw [Nat.add_sub_cancel]
  refine ⟨BipartiteSquare.JGraph_connected hL, BipartiteSquare.JGraph_bipartite hL,
          BipartiteSquare.Many.price_all hL 2 (by omega), ?_, hB, ?_,
          BipartiteSquare.Many.stock_not_solves 4 hL21 (by omega)⟩
  · have hm := BipartiteSquare.Many.exact_margin hL21 4 (by omega)
    dsimp only at hm
    have hsq0 := BipartiteSquare.Many.square_product_identity 2 2 (2 ^ 21 + 1)
    have h22 : (2 : Nat) * 2 = 4 := rfl
    rw [h22] at hsq0
    have hcoef : 3 * (2 ^ 21 + 1) = 24 * BipartiteSquare.UParam * 4 + 3 := by
      unfold BipartiteSquare.UParam
      omega
    have hmul : (3 * (2 ^ 21 + 1)) * BipartiteSquare.BParam (2 ^ 21 + 1) =
        (24 * BipartiteSquare.UParam * 4) * BipartiteSquare.BParam (2 ^ 21 + 1) + 3 * BipartiteSquare.BParam (2 ^ 21 + 1) := by
      calc (3 * (2 ^ 21 + 1)) * BipartiteSquare.BParam (2 ^ 21 + 1)
          = (24 * BipartiteSquare.UParam * 4 + 3) * BipartiteSquare.BParam (2 ^ 21 + 1) :=
              congrArg (· * BipartiteSquare.BParam (2 ^ 21 + 1)) hcoef
        _ = (24 * BipartiteSquare.UParam * 4) * BipartiteSquare.BParam (2 ^ 21 + 1) +
              3 * BipartiteSquare.BParam (2 ^ 21 + 1) := Nat.add_mul _ _ _
    omega
  · intro v
    rcases BipartiteSquare.Many.stock_support_no_one_two 4 hL21 (by omega) v with h | h | h
    · exact Or.inl h
    · exact Or.inr (Nat.le_of_eq h.symm)
    · exact Or.inr h

-- ============================================================================
-- 4. Strict Axiom Closures (must be ⊆ [propext, Classical.choice, Quot.sound])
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
#print axioms BipartiteSquare.X0_not_solves
#print axioms BipartiteSquare.main_parametric_bipartite_square_disproof
#print axioms BipartiteSquare.main_exact_budget_disproof
#print axioms BipartiteSquare.main_unbounded_additive_gap
#print axioms BipartiteSquare.refutes_universal_graham_square_bipartite
#print axioms BipartiteSquare.refutes_universal_graham

#print axioms BipartiteSquare.Many.partition_bound
#print axioms BipartiteSquare.Many.price_all
#print axioms BipartiteSquare.Many.square_product_identity
#print axioms BipartiteSquare.Many.exact_margin
#print axioms BipartiteSquare.Many.stock_not_solves
#print axioms BipartiteSquare.Many.simultaneous_range
#print axioms concrete_s2_t2_bound
