import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Separable integer cost minimization for Condition E

Proves that choosing `k_v = ⌊(a_v - b_v)_+ / 2⌋` donations simultaneously
minimizes the separable source cost `∑ (2 (b_v - a_v + 2 k_v)_+ - k_v)`, and
deduces the integer Condition E inequality from any explicit star-dispatch
budget.
-/

namespace PaperL3.Cost

universe u
variable {α : Type u}

/-- Local source cost at a neighbor with initial stock `a`, target demand `b`,
and `k` donated pairs sent to the source. -/
def localCost (a b k : ℤ) : ℤ :=
  2 * max (b - a + 2 * k) 0 - k

/-- Minimum attainable local source cost over nonnegative `k`. -/
def minimumValue (a b : ℤ) : ℤ :=
  if b ≤ a then -((a - b) / 2) else 2 * (b - a)

/-- The optimal donation count attaining `minimumValue a b`. -/
def optimalDonation (a b : ℤ) : ℤ :=
  if b ≤ a then (a - b) / 2 else 0

theorem localCost_lower (a b k : ℤ) (hk : 0 ≤ k) :
    minimumValue a b ≤ localCost a b k := by
  by_cases hba : b ≤ a
  · simp only [minimumValue, hba, ite_true, localCost]
    by_cases hnp : b - a + 2 * k ≤ 0
    · rw [max_eq_right hnp]; omega
    · rw [max_eq_left (by omega)]; omega
  · simp only [minimumValue, hba, ite_false, localCost]
    rw [max_eq_left (by omega)]; omega

theorem localCost_at_capacity (a b : ℤ) :
    localCost a b (optimalDonation a b) = minimumValue a b := by
  by_cases hba : b ≤ a
  · simp only [optimalDonation, minimumValue, hba, ite_true, localCost]
    rw [max_eq_right (by omega)]; omega
  · simp only [optimalDonation, minimumValue, hba, ite_false, localCost]
    rw [max_eq_left (by omega)]; omega

theorem localCost_minimum (a b : ℤ) :
    (∀ k : ℤ, 0 ≤ k → minimumValue a b ≤ localCost a b k) ∧
      localCost a b (optimalDonation a b) = minimumValue a b :=
  ⟨fun k hk => localCost_lower a b k hk, localCost_at_capacity a b⟩

theorem sum_minimum_le_sum_cost (S : Finset α) (a b k : α → ℤ)
    (hk : ∀ i ∈ S, 0 ≤ k i) :
    (∑ i ∈ S, minimumValue (a i) (b i)) ≤ ∑ i ∈ S, localCost (a i) (b i) (k i) :=
  Finset.sum_le_sum fun i hi => localCost_lower (a i) (b i) (k i) (hk i hi)

theorem sum_minimum_attained (S : Finset α) (a b : α → ℤ) :
    (∀ i ∈ S, 0 ≤ optimalDonation (a i) (b i)) ∧
      (∑ i ∈ S, localCost (a i) (b i) (optimalDonation (a i) (b i))) =
        ∑ i ∈ S, minimumValue (a i) (b i) := by
  refine ⟨fun i _ => ?_, Finset.sum_congr rfl fun i _ => localCost_at_capacity (a i) (b i)⟩
  unfold optimalDonation; split <;> omega

theorem minimumValue_eq_conditionE_term (a b : ℤ) :
    minimumValue a b = 2 * max (b - a) 0 - max (a - b) 0 / 2 := by
  by_cases h : b ≤ a
  · simp only [minimumValue, h, ite_true]
    rw [max_eq_right (by omega : b - a ≤ 0), max_eq_left (by omega : 0 ≤ a - b)]
    omega
  · simp only [minimumValue, h, ite_false]
    rw [max_eq_left (by omega : 0 ≤ b - a), max_eq_right (by omega : a - b ≤ 0)]
    omega

private theorem two_mul_sum_int (S : Finset α) (g : α → ℤ) :
    ∑ i ∈ S, 2 * g i = 2 * ∑ i ∈ S, g i := by
  have : ∀ i, 2 * g i = g i + g i := fun i => by omega
  simp_rw [this]
  rw [Finset.sum_add_distrib]
  omega

private theorem nat_cast_sum_int [DecidableEq α] (S : Finset α) (g : α → ℕ) :
    ((∑ i ∈ S, g i : ℕ) : ℤ) = ∑ i ∈ S, (g i : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih => simp [Finset.sum_insert hxs, ih]

theorem minimum_sum_le_source_of_star_schedule
    (S : Finset α) (p : ℤ) (a b k d : α → ℤ)
    (hk : ∀ i ∈ S, 0 ≤ k i) (hd : ∀ i ∈ S, 0 ≤ d i)
    (hresidual : ∀ i ∈ S, b i ≤ a i - 2 * k i + d i)
    (hbudget : 2 * (∑ i ∈ S, d i) ≤ p + ∑ i ∈ S, k i) :
    (∑ i ∈ S, minimumValue (a i) (b i)) ≤ p := by
  have hcost : (∑ i ∈ S, localCost (a i) (b i) (k i)) ≤ p := by
    have hterm : ∀ i ∈ S, localCost (a i) (b i) (k i) ≤ 2 * d i - k i := by
      intro i hi
      unfold localCost
      have hmax : max (b i - a i + 2 * k i) 0 ≤ d i :=
        max_le_iff.mpr ⟨by have := hresidual i hi; omega, hd i hi⟩
      omega
    calc
      (∑ i ∈ S, localCost (a i) (b i) (k i)) ≤ ∑ i ∈ S, (2 * d i - k i) :=
        Finset.sum_le_sum hterm
      _ = 2 * (∑ i ∈ S, d i) - ∑ i ∈ S, k i := by
        rw [Finset.sum_sub_distrib, two_mul_sum_int]
      _ ≤ p := by omega
  exact (sum_minimum_le_sum_cost S a b k hk).trans hcost

theorem conditionE_integer_from_star_schedule
    (S : Finset α) (p : ℤ) (a b k d : α → ℤ)
    (hk : ∀ i ∈ S, 0 ≤ k i) (hd : ∀ i ∈ S, 0 ≤ d i)
    (hresidual : ∀ i ∈ S, b i ≤ a i - 2 * k i + d i)
    (hbudget : 2 * (∑ i ∈ S, d i) ≤ p + ∑ i ∈ S, k i) :
    2 * (∑ i ∈ S, max (b i - a i) 0) ≤ p + ∑ i ∈ S, max (a i - b i) 0 / 2 := by
  have hmin := minimum_sum_le_source_of_star_schedule S p a b k d hk hd hresidual hbudget
  have hid : (∑ i ∈ S, minimumValue (a i) (b i)) =
      2 * (∑ i ∈ S, max (b i - a i) 0) - ∑ i ∈ S, max (a i - b i) 0 / 2 := by
    calc
      (∑ i ∈ S, minimumValue (a i) (b i))
          = ∑ i ∈ S, (2 * max (b i - a i) 0 - max (a i - b i) 0 / 2) :=
            Finset.sum_congr rfl fun i _ => minimumValue_eq_conditionE_term (a i) (b i)
      _ = 2 * (∑ i ∈ S, max (b i - a i) 0) - ∑ i ∈ S, max (a i - b i) 0 / 2 := by
            rw [Finset.sum_sub_distrib, two_mul_sum_int]
  rw [hid] at hmin; omega

theorem int_nat_sub_pos (m n : ℕ) :
    ((m - n : ℕ) : ℤ) = max ((m : ℤ) - (n : ℤ)) 0 := by
  by_cases h : n ≤ m
  · rw [max_eq_left (by omega)]; omega
  · rw [show (m - n : ℕ) = 0 by omega, max_eq_right (by omega)]; rfl

theorem int_nat_half_pos (m n : ℕ) :
    (((m - n : ℕ) / 2 : ℕ) : ℤ) = max ((m : ℤ) - (n : ℤ)) 0 / 2 := by
  rw [← int_nat_sub_pos]; norm_cast

/-- Equivalence between the truncated-`ℕ` and explicit `ℤ` positive-part forms
of the Condition E inequality. -/
theorem conditionE_nat_iff_int [DecidableEq α] (S : Finset α) (cz : ℕ) (a b : α → ℕ) :
    2 * ∑ v ∈ S, (b v - a v) ≤ cz + ∑ v ∈ S, (a v - b v) / 2 ↔
    2 * ∑ v ∈ S, max ((b v : ℤ) - (a v : ℤ)) 0 ≤
      (cz : ℤ) + ∑ v ∈ S, max ((a v : ℤ) - (b v : ℤ)) 0 / 2 := by
  have hd : (∑ v ∈ S, ((b v - a v : ℕ) : ℤ)) = ∑ v ∈ S, max ((b v : ℤ) - (a v : ℤ)) 0 :=
    Finset.sum_congr rfl fun v _ => int_nat_sub_pos (b v) (a v)
  have hr : (∑ v ∈ S, (((a v - b v) / 2 : ℕ) : ℤ)) =
      ∑ v ∈ S, max ((a v : ℤ) - (b v : ℤ)) 0 / 2 :=
    Finset.sum_congr rfl fun v _ => int_nat_half_pos (a v) (b v)
  rw [← hd, ← hr, ← nat_cast_sum_int, ← nat_cast_sum_int]
  omega

end PaperL3.Cost
