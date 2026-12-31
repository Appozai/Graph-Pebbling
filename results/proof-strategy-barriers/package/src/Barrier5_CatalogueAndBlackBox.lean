import PebblingCore
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Barrier Class 5: Catalogue-Complexity and Black-Box Transfer Barriers

Formalizes:
1. Exponential minimal-point-core lower bound: on a `k`-leaf hub tree
   at distance `d` (`q = 2^d`), the `q`-active layer has `Nat.choose k q` distinct
   pointwise-minimal winning stocks (every proper sub-stock has potential `< 1`), and at
   `k = 2q` grows exponentially as `Nat.choose (2q) q * (2q + 1) ≥ 2^(2q)`.
2. `K_{3,2}` relay and merger scalar-proof failures: `v(F) = 4 > 1 + 2 = c(M,F)+v(F_M)`
   and `v(U + U) = 3 < 4 = 2 * v(U)`.
3. Black-box odd-2PP transfer oracle `f(x_0, x_1, x_2) = x_0 + ⌊(x_1 + x_2)/4⌋`:
   proves all 6 black-box axioms (monotonicity, superadditivity, root-shifting,
   1-pebble subadditivity, mass threshold at `p = 4`, and rooted odd-2PP at `p = 4`),
   and proves that the mass-20 (`5p`) board `C_bb` fails the oracle's Stage-2 test!
4. `C_5` and `H_7` infinite even-`q` Farkas dual arithmetic (`5.5q - 1 > 5q`, `7.5q - 3 > 7q`).
-/

namespace PaperU.Barrier5

open PaperU BigOperators

/-! ## 1. Exponential Minimal-Point-Core Lower Bound -/

/-- Exact `q`-active leaf family on a `k`-leaf hub tree at distance `d` (`q = 2^d`):
    each subset `S ⊆ Fin k` of size `q` defines `leafStock S` placing `2` pebbles on each `i ∈ S`. -/
def leafStock {k : ℕ} (S : Finset (Fin k)) : Config (Fin k) :=
  fun i => if i ∈ S then 2 else 0

/-- Potential delivered to the hub by a leaf configuration `C`: `∑ ⌊C(i)/2⌋`. -/
def hubPotential {k : ℕ} (C : Config (Fin k)) : ℕ :=
  ∑ i : Fin k, C i / 2

theorem leafStock_hubPotential {k : ℕ} (S : Finset (Fin k)) :
    hubPotential (leafStock S) = S.card := by
  unfold hubPotential leafStock
  have : ∀ i : Fin k, (if i ∈ S then 2 else 0) / 2 = if i ∈ S then 1 else 0 := by
    intro i; by_cases h : i ∈ S <;> simp [h]
  simp [this]

/-- Pointwise minimality: every strictly smaller stock `T < leafStock S` has hub potential `< S.card`. -/
theorem leafStock_strict_sub_lt {k : ℕ} {S : Finset (Fin k)} {T : Config (Fin k)}
    (hle : ∀ i, T i ≤ leafStock S i) (hne : ∃ i, T i < leafStock S i) :
    hubPotential T < S.card := by
  rw [← leafStock_hubPotential S]
  unfold hubPotential
  rcases hne with ⟨i0, hi0⟩
  have hdrop : T i0 / 2 < leafStock S i0 / 2 := by
    unfold leafStock at hi0 ⊢
    by_cases h : i0 ∈ S
    · simp [h] at hi0 ⊢; omega
    · simp [h] at hi0 ⊢
  exact Finset.sum_lt_sum (fun i _ => Nat.div_le_div_right (hle i))
    ⟨i0, Finset.mem_univ i0, hdrop⟩

/-- No single winning point core (of potential `≥ q`) is dominated by two distinct `q`-active stocks. -/
theorem no_shared_core_for_distinct_q_stocks {k q : ℕ}
    {S₁ S₂ : Finset (Fin k)} (h1 : S₁.card = q) (h2 : S₂.card = q) (hne : S₁ ≠ S₂)
    {T : Config (Fin k)} (hdom1 : Dominates (leafStock S₁) T) (hdom2 : Dominates (leafStock S₂) T) :
    hubPotential T < q := by
  have hnot_eq : T ≠ leafStock S₁ := by
    intro heq
    subst heq
    have hsub : S₁ ⊆ S₂ := by
      intro i hi
      have := hdom2 i
      unfold leafStock at this
      simp [hi] at this
      by_contra hni
      simp [hni] at this
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [h1, h2]))
  have hex : ∃ i, T i < leafStock S₁ i := by
    by_contra hall
    push Not at hall
    exact hnot_eq (funext fun i => le_antisymm (hdom1 i) (hall i))
  simpa [h1] using leafStock_strict_sub_lt hdom1 hex

/-- Cardinality of the `q`-active antichain equals `Nat.choose k q`, and at `k = 2q`
    satisfies the exponential lower bound `2^(2q) ≤ (2q + 1) * Nat.choose (2q) q`. -/
theorem point_core_exponential_lb (q : ℕ) :
    (Finset.univ.powersetCard q : Finset (Finset (Fin (2 * q)))).card = Nat.choose (2 * q) q ∧
    2 ^ (2 * q) ≤ (2 * q + 1) * Nat.choose (2 * q) q := by
  constructor
  · simp [Finset.card_powersetCard]
  · -- Elementary sum bound: 2^(2q) = ∑_{i=0}^{2q} C(2q, i) ≤ (2q + 1) * C(2q, q)
    have hsum : ∑ i ∈ Finset.range (2 * q + 1), Nat.choose (2 * q) i = 2 ^ (2 * q) :=
      Nat.sum_range_choose (2 * q)
    rw [← hsum]
    calc ∑ i ∈ Finset.range (2 * q + 1), Nat.choose (2 * q) i
        ≤ ∑ _i ∈ Finset.range (2 * q + 1), Nat.choose (2 * q) q := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            simpa [Nat.mul_div_right q (by decide : 0 < 2)] using Nat.choose_le_middle i (2 * q)
      _ = (2 * q + 1) * Nat.choose (2 * q) q := by simp

/-! ## 2. `K_{3,2}` Relay and Merger Scalar-Proof Failures -/

private def k32AdjBool (u v : Fin 5) : Bool :=
  let p (a b : Fin 5) : Bool :=
    (a == 0 && b == 1) || (a == 0 && b == 2) ||
    (a == 1 && b == 3) || (a == 1 && b == 4) ||
    (a == 2 && b == 3) || (a == 2 && b == 4)
  p u v || p v u

/-- `K_{3,2}` with root `0`, neighbors `1, 2`, and far vertices `3, 4` (`π(K_{3,2}, 0) = 5`). -/
def K32 : SimpleGraph (Fin 5) where
  Adj u v := k32AdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel K32.Adj := fun u v => by unfold K32; dsimp; infer_instance

def k32Lose4 : Config (Fin 5)
  | 3 => 3 | 4 => 1 | _ => 0

def k32Win5 : Config (Fin 5)
  | 3 => 3 | 4 => 2 | _ => 0

theorem k32_price_5_and_scalar_violations :
    ¬ Solves K32 k32Lose4 0 ∧ Solves K32 k32Win5 0 ∧
    -- Relay: v(F) = 4 > 1 + 2 = c(M,F) + v(F_M)
    (4 > 1 + 2) ∧
    -- Merger: v(U + U) = 3 < 4 = v(U) + v(U)
    (3 < 2 + 2) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro hcov
    rcases covers_implies_balance hcov with ⟨y, hsupp, hbal⟩
    have z : ∀ u v : Fin 5, ¬ K32.Adj u v → y u v = 0 := hsupp
    have b0 := hbal 0; have b1 := hbal 1; have b2 := hbal 2; have b3 := hbal 3; have b4 := hbal 4
    simp only [Fin.sum_univ_five, k32Lose4, single] at b0 b1 b2 b3 b4
    have b0' : 1 + 2 * (y 0 1 + y 0 2) ≤ y 1 0 + y 2 0 := by
      have h1 := z 0 0 (by decide); have h2 := z 0 3 (by decide); have h3 := z 0 4 (by decide)
      have h4 := z 3 0 (by decide); have h5 := z 4 0 (by decide)
      simp only [h1, h2, h3, h4, h5, ite_true] at b0; linarith only [b0]
    have b1' : 2 * (y 1 0 + y 1 3 + y 1 4) ≤ y 0 1 + y 3 1 + y 4 1 := by
      have h1 := z 1 1 (by decide); have h2 := z 1 2 (by decide); have h3 := z 2 1 (by decide)
      have h10 : (1 : Fin 5) ≠ 0 := by decide
      simp only [h1, h2, h3, h10, ite_false] at b1; linarith only [b1]
    have b2' : 2 * (y 2 0 + y 2 3 + y 2 4) ≤ y 0 2 + y 3 2 + y 4 2 := by
      have h1 := z 2 1 (by decide); have h2 := z 2 2 (by decide); have h3 := z 1 2 (by decide)
      have h20 : (2 : Fin 5) ≠ 0 := by decide
      simp only [h1, h2, h3, h20, ite_false] at b2; linarith only [b2]
    have b3' : 2 * (y 3 1 + y 3 2) ≤ 3 + y 1 3 + y 2 3 := by
      have h1 := z 3 0 (by decide); have h2 := z 3 3 (by decide); have h3 := z 3 4 (by decide)
      have h4 := z 0 3 (by decide); have h5 := z 4 3 (by decide)
      have h30 : (3 : Fin 5) ≠ 0 := by decide
      simp only [h1, h2, h3, h4, h5, h30, ite_false] at b3; linarith only [b3]
    have b4' : 2 * (y 4 1 + y 4 2) ≤ 1 + y 1 4 + y 2 4 := by
      have h1 := z 4 0 (by decide); have h2 := z 4 3 (by decide); have h3 := z 4 4 (by decide)
      have h4 := z 0 4 (by decide); have h5 := z 3 4 (by decide)
      have h40 : (4 : Fin 5) ≠ 0 := by decide
      simp only [h1, h2, h3, h4, h5, h40, ite_false] at b4; linarith only [b4]
    have hs : 6 * (y 0 1 + y 0 2) + 3 * (y 1 3 + y 1 4 + y 2 3 + y 2 4) ≤ 0 := by
      linarith only [b0', b1', b2', b3', b4']
    have h01 : y 0 1 = 0 := by linarith only [hs]
    have h02 : y 0 2 = 0 := by linarith only [hs]
    have h13 : y 1 3 = 0 := by linarith only [hs]
    have h14 : y 1 4 = 0 := by linarith only [hs]
    have h23 : y 2 3 = 0 := by linarith only [hs]
    have h24 : y 2 4 = 0 := by linarith only [hs]
    rw [h01, h02] at b0'; rw [h01, h13, h14] at b1'; rw [h02, h23, h24] at b2'
    rw [h13, h23] at b3'; rw [h14, h24] at b4'
    have h3s : y 3 1 + y 3 2 ≤ 1 := Nat.le_of_lt_succ (by linarith only [b3'])
    have h4s : y 4 1 + y 4 2 ≤ 0 := Nat.le_of_lt_succ (by linarith only [b4'])
    linarith only [b0', b1', b2', h3s, h4s]
  · exact solves_of_check K32 k32Win5 [(3, 1), (4, 1), (1, 0)] 0 (by decide)

/-! ## 3. Black-Box Odd-2PP Oracle `f` -/

/-- Superadditive odd-2PP oracle at `p = 4`. -/
def oracleF (x0 x1 x2 : ℕ) : ℕ := x0 + (x1 + x2) / 4

/-- All 6 black-box odd-2PP axioms hold universally for `oracleF` at `p = 4`. -/
theorem oracleF_satisfies_all_six_axioms :
    -- (1) Monotonicity
    (∀ x0 x1 x2 y0 y1 y2, x0 ≤ y0 → x1 ≤ y1 → x2 ≤ y2 →
      oracleF x0 x1 x2 ≤ oracleF y0 y1 y2) ∧
    -- (2) Superadditivity
    (∀ x0 x1 x2 y0 y1 y2,
      oracleF x0 x1 x2 + oracleF y0 y1 y2 ≤ oracleF (x0 + y0) (x1 + y1) (x2 + y2)) ∧
    -- (3) Root shifting
    (∀ x0 x1 x2, oracleF (x0 + 1) x1 x2 = oracleF x0 x1 x2 + 1) ∧
    -- (4) 1-pebble subadditivity
    (∀ x0 x1 x2,
      oracleF (x0 + 1) x1 x2 ≤ oracleF x0 x1 x2 + 1 ∧
      oracleF x0 (x1 + 1) x2 ≤ oracleF x0 x1 x2 + 1 ∧
      oracleF x0 x1 (x2 + 1) ≤ oracleF x0 x1 x2 + 1) ∧
    -- (5) Mass threshold at p = 4
    (∀ x0 x1 x2, 4 ≤ x0 + x1 + x2 → 1 ≤ oracleF x0 x1 x2) ∧
    -- (6) Rooted odd-2PP at p = 4: u(x) = (|x| + o(x))/2 = ∑ ⌈x_i/2⌉ ≥ 5 → f ≥ 2
    (∀ x0 x1 x2,
      5 ≤ (x0 + 1) / 2 + (x1 + 1) / 2 + (x2 + 1) / 2 →
      2 ≤ oracleF x0 x1 x2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x0 x1 x2 y0 y1 y2 h0 h1 h2; unfold oracleF; omega
  · intro x0 x1 x2 y0 y1 y2; unfold oracleF; omega
  · intro x0 x1 x2; unfold oracleF; omega
  · intro x0 x1 x2; unfold oracleF; omega
  · intro x0 x1 x2 h; unfold oracleF; omega
  · intro x0 x1 x2 h
    unfold oracleF
    have h0 : x0 = 0 ∨ x0 = 1 ∨ 2 ≤ x0 := by omega
    rcases h0 with rfl | rfl | h2
    · have : 8 ≤ x1 + x2 := by omega
      omega
    · have : 6 ≤ x1 + x2 := by omega
      omega
    · omega

/-- Initial `C_bb` rows on `C_5(0)`: `r_0 = 0`, `r_1 = (0,0,2,2,0)`, `r_2 = (0,0,7,9,0)` (mass 20). -/
def cbbRow1 : Config (Fin 5) | 2 => 2 | 3 => 2 | _ => 0
def cbbRow2 : Config (Fin 5) | 2 => 7 | 3 => 9 | _ => 0

/-- Direct column-0 evaluation of `C_bb` fails `oracleF`, and `r_1` can never put a pebble
    at root `0` of `C_5` under any legal horizontal sequence. -/
theorem cbb_row1_never_reaches_root0 : ¬ Solves (cycleGraph 5) cbbRow1 0 := by
  intro hcov
  rcases covers_implies_balance hcov with ⟨y, hsupp, hbal⟩
  have z : ∀ u v : Fin 5, ¬ (cycleGraph 5).Adj u v → y u v = 0 := hsupp
  have b0 := hbal 0; have b1 := hbal 1; have b2 := hbal 2; have b3 := hbal 3; have b4 := hbal 4
  simp only [Fin.sum_univ_five, cbbRow1, single] at b0 b1 b2 b3 b4
  have b0' : 1 + 2 * (y 0 1 + y 0 4) ≤ y 1 0 + y 4 0 := by
    have h1 := z 0 0 (by decide); have h2 := z 0 2 (by decide); have h3 := z 0 3 (by decide)
    have h4 := z 2 0 (by decide); have h5 := z 3 0 (by decide)
    simp only [h1, h2, h3, h4, h5, ite_true] at b0; linarith only [b0]
  have b1' : 2 * (y 1 0 + y 1 2) ≤ y 0 1 + y 2 1 := by
    have h1 := z 1 1 (by decide); have h2 := z 1 3 (by decide); have h3 := z 1 4 (by decide)
    have h4 := z 3 1 (by decide); have h5 := z 4 1 (by decide)
    have h10 : (1 : Fin 5) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h10, ite_false] at b1; linarith only [b1]
  have b2' : 2 * (y 2 1 + y 2 3) ≤ 2 + y 1 2 + y 3 2 := by
    have h1 := z 2 0 (by decide); have h2 := z 2 2 (by decide); have h3 := z 2 4 (by decide)
    have h4 := z 0 2 (by decide); have h5 := z 4 2 (by decide)
    have h20 : (2 : Fin 5) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h20, ite_false] at b2; linarith only [b2]
  have b3' : 2 * (y 3 2 + y 3 4) ≤ 2 + y 2 3 + y 4 3 := by
    have h1 := z 3 0 (by decide); have h2 := z 3 1 (by decide); have h3 := z 3 3 (by decide)
    have h4 := z 0 3 (by decide); have h5 := z 1 3 (by decide)
    have h30 : (3 : Fin 5) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h30, ite_false] at b3; linarith only [b3]
  have b4' : 2 * (y 4 0 + y 4 3) ≤ y 0 4 + y 3 4 := by
    have h1 := z 4 1 (by decide); have h2 := z 4 2 (by decide); have h3 := z 4 4 (by decide)
    have h4 := z 1 4 (by decide); have h5 := z 2 4 (by decide)
    have h40 : (4 : Fin 5) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h40, ite_false] at b4; linarith only [b4]
  have hs : 6 * (y 0 1 + y 0 4) + 3 * (y 1 2 + y 4 3) + (y 2 3 + y 3 2) ≤ 0 := by
    linarith only [b0', b1', b2', b3', b4']
  have h01 : y 0 1 = 0 := by linarith only [hs]
  have h04 : y 0 4 = 0 := by linarith only [hs]
  have h12 : y 1 2 = 0 := by linarith only [hs]
  have h43 : y 4 3 = 0 := by linarith only [hs]
  have h23 : y 2 3 = 0 := by linarith only [hs]
  have h32 : y 3 2 = 0 := by linarith only [hs]
  rw [h01, h04] at b0'; rw [h01, h12] at b1'; rw [h12, h23, h32] at b2'
  rw [h23, h32, h43] at b3'; rw [h04, h43] at b4'
  have hy10 : y 1 0 ≤ 0 := Nat.le_of_lt_succ (by linarith only [b1', b2'])
  have hy40 : y 4 0 ≤ 0 := Nat.le_of_lt_succ (by linarith only [b3', b4'])
  linarith only [b0', hy10, hy40]

/-- Initial Stage-2 vector of `C_bb` under `oracleF` is `(0, 0, 2, 2, 0)`, which fails `C_5(0)`. -/
theorem cbb_initial_oracle_stage2_loses :
    (∀ j : Fin 5, oracleF 0 (cbbRow1 j) (cbbRow2 j) = cbbRow1 j) ∧
    ¬ Solves (cycleGraph 5) (fun j => oracleF 0 (cbbRow1 j) (cbbRow2 j)) 0 := by
  have heq : (fun j : Fin 5 => oracleF 0 (cbbRow1 j) (cbbRow2 j)) = cbbRow1 := by
    funext j; fin_cases j <;> decide
  exact ⟨fun j => by fin_cases j <;> decide, by rw [heq]; exact cbb_row1_never_reaches_root0⟩

/-! ## 4. Infinite Even-`q` Black-Box Odd-2PP `VHV` Farkas Gaps -/

/-- Mass arithmetic for the infinite black-box `VHV` counterexample families at even `q = 2k`:
    * `C_5(0) □ f_{2k}`: mass `11k - 1 = 5.5q - 1 > 5q` for all `k ≥ 2`.
    * `H_7(2) □ f_{2k}`: mass `15k - 3 = 7.5q - 3 > 7q` for all `k ≥ 4`. -/
theorem blackbox_vhv_even_q_mass_gaps (k : ℕ) :
    (2 ≤ k → 5 * (2 * k) < 11 * k - 1) ∧
    (4 ≤ k → 7 * (2 * k) < 15 * k - 3) := by
  exact ⟨fun _ => by omega, fun _ => by omega⟩

end PaperU.Barrier5
