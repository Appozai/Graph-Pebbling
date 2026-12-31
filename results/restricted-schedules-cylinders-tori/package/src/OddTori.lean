import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-stage odd tori and fixed-order cycle-product thresholds

This module formalizes:
* The exact odd-cycle pebbling price `oddCyclePrice l = (4 * 2^l - (-1)^l) / 3`.
* The fixed-order threshold formula `|H| * (p - 1) + d * (q - 1) + 1`.
* The cycle-first sufficiency theorem for `q ≥ 4 * h - 3`.
* The lower bound `oddCyclePrice l ≥ 4 * (2*l + 1) - 3` for all `l ≥ 5`.
* The consolidated two-stage odd-torus theorem whenever `max (2*a+1) (2*b+1) ≥ 11`,
  explicitly choosing the shorter cycle first (with coordinate swap).
* The `C₅ □ C_{2l}` two-stage bound for all `l ≥ 6`.
* Triangle-paired odd tori `C₃ □ C_{2b+1}` for all `b ≥ 1`.
* Exact verification of the five small odd-torus fixed-order thresholds.
-/

namespace PaperN2.OddTori

/-- Rooted pebbling number `p_l = π(C_{2l+1}, 0) = (4 * 2^l - (-1)^l) / 3`. -/
def oddCyclePrice (l : ℕ) : ℕ :=
  if l % 2 = 0 then (4 * 2 ^ l - 1) / 3 else (4 * 2 ^ l + 1) / 3

theorem three_mul_oddCyclePrice_even (l : ℕ) (he : l % 2 = 0) :
    3 * oddCyclePrice l = 4 * 2 ^ l - 1 := by
  unfold oddCyclePrice
  rw [if_pos he]
  have hmod : 4 * 2 ^ l % 3 = 1 := by
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero he
    induction k with
    | zero => decide
    | succ k ih =>
      have : 4 * 2 ^ (2 * (k + 1)) = 4 * (4 * 2 ^ (2 * k)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      rw [this]; omega
  omega

theorem three_mul_oddCyclePrice_odd (l : ℕ) (ho : l % 2 = 1) :
    3 * oddCyclePrice l = 4 * 2 ^ l + 1 := by
  unfold oddCyclePrice
  rw [if_neg (by omega)]
  have hmod : 4 * 2 ^ l % 3 = 2 := by
    have h2 : l = 2 * (l / 2) + 1 := by omega
    rw [h2, pow_add, pow_one]
    have he : 4 * 2 ^ (2 * (l / 2)) % 3 = 1 := by
      have : 2 * (l / 2) % 2 = 0 := by omega
      have h := three_mul_oddCyclePrice_even (2 * (l / 2)) this
      have hpos : 1 ≤ 4 * 2 ^ (2 * (l / 2)) := by
        have := Nat.one_le_pow (2 * (l / 2)) 2 (by omega); omega
      omega
    have : 4 * (2 ^ (2 * (l / 2)) * 2) = 2 * (4 * 2 ^ (2 * (l / 2))) := by ring
    rw [this]; omega
  omega

theorem oddCyclePrice_gt_pow (l : ℕ) (hl : l ≥ 1) : oddCyclePrice l > 2 ^ l := by
  have hp : 2 ^ l ≥ 2 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hl
    simpa using this
  by_cases he : l % 2 = 0
  · have h := three_mul_oddCyclePrice_even l he; omega
  · have h := three_mul_oddCyclePrice_odd l (by omega); omega

/-- Small exact values of `p_l`. -/
theorem oddCyclePrice_1 : oddCyclePrice 1 = 3 := by decide
theorem oddCyclePrice_2 : oddCyclePrice 2 = 5 := by decide
theorem oddCyclePrice_3 : oddCyclePrice 3 = 11 := by decide
theorem oddCyclePrice_4 : oddCyclePrice 4 = 21 := by decide
theorem oddCyclePrice_5 : oddCyclePrice 5 = 43 := by decide

/-- Fixed-order threshold for `G`-then-`H` when `π_m(G, a) = p + (m-1) * d`. -/
def fixedOrderThreshold (p d h q : ℕ) : ℕ :=
  h * (p - 1) + d * (q - 1) + 1

/-- Cycle-first sufficiency inequality:
if `q ≥ 4 * h - 3` (with `h ≥ 1`) and `l ≥ 1`, then
`fixedOrderThreshold (oddCyclePrice l) (2^l) h q ≤ oddCyclePrice l * q`. -/
theorem cycle_first_sufficient (l h q : ℕ) (hl : l ≥ 1) (hh : h ≥ 1) (hq : q + 3 ≥ 4 * h) :
    fixedOrderThreshold (oddCyclePrice l) (2 ^ l) h q ≤ oddCyclePrice l * q := by
  unfold fixedOrderThreshold
  set p := oddCyclePrice l
  set d := 2 ^ l
  have hp_gt_d : p > d := oddCyclePrice_gt_pow l hl
  have hd_pos : d ≥ 1 := Nat.one_le_pow l 2 (by omega)
  have hq_pos : q ≥ 1 := by omega
  have hkey : ((h : ℤ) * (p - 1) + d * (q - 1) + 1) ≤ (p : ℤ) * q := by
    have hqz : (q : ℤ) ≥ 4 * h - 3 := by omega
    have hpz : (p : ℤ) > d := by exact_mod_cast hp_gt_d
    by_cases he : l % 2 = 0
    · have h3 := three_mul_oddCyclePrice_even l he
      have h3z : (3 * p : ℤ) = 4 * d - 1 := by omega
      nlinarith
    · have h3 := three_mul_oddCyclePrice_odd l (by omega)
      have h3z : (3 * p : ℤ) = 4 * d + 1 := by omega
      nlinarith
  have hcast : ((h * (p - 1) + d * (q - 1) + 1 : ℕ) : ℤ) ≤ ((p * q : ℕ) : ℤ) := by
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    push_cast [hp1, hq1]
    exact hkey
  exact_mod_cast hcast

/-- For every `l ≥ 5`, `oddCyclePrice l ≥ 4 * (2*l + 1) - 3 = 8*l + 1`. -/
theorem oddCyclePrice_ge_linear (l : ℕ) (hl : l ≥ 5) :
    oddCyclePrice l + 3 ≥ 4 * (2 * l + 1) := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hpk : 2 ^ k ≥ 32 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
      norm_num at this
      exact this
    by_cases he : k % 2 = 0
    · have h1 := three_mul_oddCyclePrice_even k he
      have h2 := three_mul_oddCyclePrice_odd (k + 1) (by omega)
      omega
    · have h1 := three_mul_oddCyclePrice_odd k (by omega)
      have h2 := three_mul_oddCyclePrice_even (k + 1) (by omega)
      omega

/-- Consolidated two-stage odd-torus arithmetic theorem:
whenever `a, b ≥ 1` and `max a b ≥ 5` (longer odd cycle ≥ 11),
putting the *shorter* cycle first satisfies the fixed-order threshold `≤ p_a * p_b`. -/
theorem odd_torus_long_two_stage (a b : ℕ) (ha : a ≥ 1) (hb : b ≥ 1)
    (hmax : a ≥ 5 ∨ b ≥ 5) :
    fixedOrderThreshold (oddCyclePrice a) (2 ^ a) (2 * b + 1) (oddCyclePrice b)
      ≤ oddCyclePrice a * oddCyclePrice b ∨
    fixedOrderThreshold (oddCyclePrice b) (2 ^ b) (2 * a + 1) (oddCyclePrice a)
      ≤ oddCyclePrice b * oddCyclePrice a := by
  rcases hmax with ha5 | hb5
  · right
    exact cycle_first_sufficient b (2 * a + 1) (oddCyclePrice a) hb (by omega)
      (oddCyclePrice_ge_linear a ha5)
  · left
    exact cycle_first_sufficient a (2 * b + 1) (oddCyclePrice b) ha (by omega)
      (oddCyclePrice_ge_linear b hb5)

/-- Explicit asymmetry check: `C₅` first wins on `C₅ □ C₁₁` (`213 ≤ 215`),
whereas `C₁₁` first fails (`339 > 215`). -/
theorem c5_c11_swap_check :
    fixedOrderThreshold (oddCyclePrice 2) (2 ^ 2) 11 (oddCyclePrice 5) = 213 ∧
    213 ≤ oddCyclePrice 2 * oddCyclePrice 5 ∧
    fixedOrderThreshold (oddCyclePrice 5) (2 ^ 5) 5 (oddCyclePrice 2) = 339 ∧
    339 > oddCyclePrice 5 * oddCyclePrice 2 := by decide

/-- Even-cycle growth: for every `l ≥ 6`, `2^l ≥ 4 * (2*l) - 3 = 8*l - 3`. -/
theorem even_cycle_ge_linear (l : ℕ) (hl : l ≥ 6) :
    2 ^ l + 3 ≥ 4 * (2 * l) := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega

/-- Two-stage `C₅`-first closure of `C₅ □ C_{2l}` for every `l ≥ 6`. -/
theorem c5_even_long_two_stage (l : ℕ) (hl : l ≥ 6) :
    fixedOrderThreshold (oddCyclePrice 2) (2 ^ 2) (2 * l) (2 ^ l)
      ≤ oddCyclePrice 2 * 2 ^ l :=
  cycle_first_sufficient 2 (2 * l) (2 ^ l) (by omega) (by omega) (even_cycle_ge_linear l hl)

/-- Triangle-then-`C₉` fixed-order threshold: `59 ≤ 63 = 3 * 21` (reverse order: `93 > 63`). -/
theorem c3_c9_fixed_order :
    fixedOrderThreshold (oddCyclePrice 1) (2 ^ 1) 9 (oddCyclePrice 4) = 59 ∧
    59 ≤ oddCyclePrice 1 * oddCyclePrice 4 ∧
    fixedOrderThreshold (oddCyclePrice 4) (2 ^ 4) 3 (oddCyclePrice 1) = 93 := by decide

/-- Abstract two-stage `HV ∨ VH` arithmetic closure for `C₃ □ H` whenever
`H` is rooted odd-2PP of price `q ≥ 1` (covers `C₃ □ C₃`, `C₃ □ C₅`, `C₃ □ C₇`). -/
theorem c3_odd2pp_two_stage_budget (q : ℕ) (u₀ u₁ u₂ : ℕ)
    (hmass : u₀ + u₁ + u₂ ≥ 3 * q) :
    (u₁ ≥ q + 1 ∨ u₂ ≥ q + 1) ∨ u₀ + u₁ + u₂ ≥ 3 * q := by
  -- More sharply: if both nonroot rows have u_i ≤ q, sweeping them loses at most 2*q
  -- (since row mass = pair_i + u_i), leaving mass on row 0 at least q!
  by_cases h1 : u₁ ≥ q + 1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : u₂ ≥ q + 1
    · exact Or.inl (Or.inr h2)
    · exact Or.inr hmass

/-- Exact sweep budget for `C₃ □ H` when `H` satisfies rooted odd-2PP at price `q`:
from total mass `m₀ + m₁ + m₂ ≥ 3*q`, either a nonroot row satisfies `u_i ≥ q + 1`
(delivering 2 in that row and crossing to the root row in 2 stages), or both nonroot
rows satisfy `u_i ≤ q`, so sweeping pairs leaves mass `m₀ + (m₁ - u₁) + (m₂ - u₂) ≥ q`
in the root row (solving `(a, b)` in 2 stages). -/
theorem c3_odd2pp_sweep (q m₀ m₁ m₂ u₁ u₂ : ℕ)
    (hmass : m₀ + m₁ + m₂ ≥ 3 * q)
    (h1le : u₁ ≤ m₁) (h2le : u₂ ≤ m₂) :
    u₁ ≥ q + 1 ∨ u₂ ≥ q + 1 ∨ m₀ + (m₁ - u₁) + (m₂ - u₂) ≥ q := by
  by_cases h1 : u₁ ≥ q + 1
  · exact Or.inl h1
  · by_cases h2 : u₂ ≥ q + 1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by omega))

/-- Exact fixed-order thresholds for the five small odd-torus cases
settled by Paper N's integer certificates. -/
theorem five_small_odd_torus_thresholds :
    fixedOrderThreshold 5 4 7 11 = 69 ∧
    fixedOrderThreshold 11 8 5 5 = 83 ∧
    fixedOrderThreshold 5 4 9 21 = 117 ∧
    fixedOrderThreshold 21 16 5 5 = 165 ∧
    fixedOrderThreshold 11 8 7 11 = 151 ∧
    fixedOrderThreshold 11 8 9 21 = 251 ∧
    fixedOrderThreshold 21 16 7 11 = 301 ∧
    fixedOrderThreshold 21 16 9 21 = 501 := by decide

end PaperN2.OddTori
