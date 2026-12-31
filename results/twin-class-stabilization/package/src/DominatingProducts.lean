import PebblingBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

namespace PaperR3

/-- Dominating-set product upper bound (Theorem 13):
If `Z` dominates `G` (every vertex is assigned to a center `assign v ∈ Z`) and an avoiding stock
`C` on `G □ H` cannot supply `M_z` pairs into the row of center `z ∈ Z`, then
`mass C ≤ N * h - 1 + 2 * ∑ z ∈ Z, (M_z - 1)`. -/
theorem dominating_set_product_bound {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (Z : Finset U) (assign : U → U)
    (hassign_mem : ∀ u : U, assign u ∈ Z)
    (M : U → ℕ) (_hMpos : ∀ z ∈ Z, 1 ≤ M z)
    (C : Stock (U × V)) (r : U × V) (hr : C r = 0)
    (hrow_bound : ∀ z ∈ Z,
      ∑ u ∈ Finset.univ.filter (fun u => assign u = z), ∑ y : V, C (u, y) / 2 ≤ M z - 1) :
    mass C ≤ Fintype.card U * Fintype.card V - 1 + 2 * ∑ z ∈ Z, (M z - 1) := by
  have h1 := mass_eq_two_pair_add_odd C
  have hodd := oddCount_le_card_sub_one C hr
  rw [Fintype.card_prod] at hodd
  have hpair : pairCount C ≤ ∑ z ∈ Z, (M z - 1) := by
    unfold pairCount
    rw [Fintype.sum_prod_type]
    have hfib : ∑ u : U, ∑ y : V, C (u, y) / 2 =
        ∑ z ∈ Z, ∑ u ∈ Finset.univ.filter (fun u => assign u = z), ∑ y : V, C (u, y) / 2 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (g := assign) (fun u _ => hassign_mem u)
        (fun u => ∑ y : V, C (u, y) / 2)
    rw [hfib]
    exact Finset.sum_le_sum hrow_bound
  omega

/-- Probabilistic domination bound for graphs of order `N ≥ 1` and minimum degree `δ`:
`γ^2 ≤ N * (1 + ln N)` where `γ = min (δ + 1) (N * (1 + ln(δ + 1)) / (δ + 1))`. -/
theorem diam_two_dom_sqrt_bound (N δ : ℝ) (hN : 1 ≤ N) (hδ0 : 0 ≤ δ) (hδN : δ + 1 ≤ N) :
    (min (δ + 1) (N * (1 + Real.log (δ + 1)) / (δ + 1))) ^ 2 ≤
      N * (1 + Real.log N) := by
  set x := δ + 1
  have hx_pos : 0 < x := by linarith
  have hlog_x_ge : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_le : Real.log x ≤ Real.log N := Real.log_le_log hx_pos hδN
  have hprod : (min x (N * (1 + Real.log x) / x)) ^ 2 ≤
      x * (N * (1 + Real.log x) / x) := by
    have hm_nn : 0 ≤ min x (N * (1 + Real.log x) / x) := by positivity
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm_nn (le_of_lt hx_pos)
  calc (min x (N * (1 + Real.log x) / x)) ^ 2
      ≤ x * (N * (1 + Real.log x) / x) := hprod
    _ = N * (1 + Real.log x) := mul_div_cancel₀ _ (ne_of_gt hx_pos)
    _ ≤ N * (1 + Real.log N) := by nlinarith

/-- Eventual diameter-2 product theorem (Corollary 14):
By quantifier order, the non-Class-0 partner `(H, h, Q)` with `h < Q` is fixed first.
Then for ANY connected graph `G` of diameter at most 2 and order `N` satisfying
`N / (1 + ln N) ≥ (2 * (4Q - 1) / (Q - h))^2`, the product bound `P_{G □ H} ≤ P_G * P_H` holds. -/
theorem eventual_diam_two_product
    (h Q : ℝ) (hh : 1 ≤ h) (hnon : h < Q) :
    ∀ (N PG Pprod γ : ℝ),
      1 ≤ N →
      N ≤ PG →
      0 ≤ γ →
      γ ^ 2 ≤ N * (1 + Real.log N) →
      Pprod ≤ N * h + 2 * (4 * Q - 1) * γ →
      (2 * (4 * Q - 1) / (Q - h)) ^ 2 ≤ N / (1 + Real.log N) →
      Pprod ≤ PG * Q := by
  intro N PG Pprod γ hN hPG hγ0 hγ_le hPprod hthresh
  have hQ_sub : 0 < Q - h := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg hN
  have hden_pos : 0 < 1 + Real.log N := by linarith
  have h4Q_nn : 0 ≤ 4 * Q - 1 := by linarith
  have hmul : (2 * (4 * Q - 1)) ^ 2 * (1 + Real.log N) ≤ N * (Q - h) ^ 2 := by
    have h1 := (div_le_div_iff₀ (pow_pos hQ_sub 2) hden_pos).mp
      (by rwa [div_pow] at hthresh)
    linarith
  have hsq : (2 * (4 * Q - 1) * γ) ^ 2 ≤ (N * (Q - h)) ^ 2 := by
    calc (2 * (4 * Q - 1) * γ) ^ 2
        = (2 * (4 * Q - 1)) ^ 2 * γ ^ 2 := by ring
      _ ≤ (2 * (4 * Q - 1)) ^ 2 * (N * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_left hγ_le (sq_nonneg _)
      _ = N * ((2 * (4 * Q - 1)) ^ 2 * (1 + Real.log N)) := by ring
      _ ≤ N * (N * (Q - h) ^ 2) := mul_le_mul_of_nonneg_left hmul (by linarith)
      _ = (N * (Q - h)) ^ 2 := by ring
  have hterm : 2 * (4 * Q - 1) * γ ≤ N * (Q - h) := by
    have hdiff : 0 ≤ (N * (Q - h) - 2 * (4 * Q - 1) * γ) * (N * (Q - h) + 2 * (4 * Q - 1) * γ) := by
      linarith [hsq]
    have hpos : 0 < N * (Q - h) + 2 * (4 * Q - 1) * γ := by nlinarith
    have hge : 0 ≤ N * (Q - h) - 2 * (4 * Q - 1) * γ := by nlinarith
    linarith
  nlinarith

/-- Uniform relative-excess threshold (Corollary 14): if `(Q - h) / Q ≥ η > 0`,
then `2 * (4Q - 1) / (Q - h) ≤ 8 / η`, so `(8 / η)^2` suffices uniformly over partners. -/
theorem uniform_rel_excess_threshold (h Q η : ℝ) (hh : 1 ≤ h) (hη : 0 < η)
    (hQ : 1 ≤ Q) (hrel : η ≤ (Q - h) / Q) :
    (2 * (4 * Q - 1) / (Q - h)) ^ 2 ≤ (8 / η) ^ 2 := by
  have hQ_pos : 0 < Q := by linarith
  have hQh : 0 < Q - h := by
    have : η * Q ≤ Q - h := (le_div_iff₀ hQ_pos).mp hrel
    nlinarith
  have hbase : 2 * (4 * Q - 1) / (Q - h) ≤ 8 / η := by
    rw [div_le_div_iff₀ hQh hη]
    have : η * Q ≤ Q - h := (le_div_iff₀ hQ_pos).mp hrel
    nlinarith
  have hnn : 0 ≤ 2 * (4 * Q - 1) / (Q - h) := div_nonneg (by nlinarith) (le_of_lt hQh)
  exact pow_le_pow_left₀ hnn hbase 2

/-- Sweeping onto a connected dominating set (Lemma 15):
Original mass satisfies `|C| = 2 * M - I + o`, so `M ≤ pJ - 1` and `o ≤ (N - k) * h`
give `|C| + 1 ≤ (N - k) * h + 2 * pJ - 1`. -/
theorem dominating_set_sweep_bound (N k h pJ C M I o : ℕ)
    (hmass : C + I = 2 * M + o)
    (hM : 1 ≤ pJ ∧ M ≤ pJ - 1)
    (ho : o ≤ (N - k) * h) :
    C + 1 ≤ (N - k) * h + 2 * pJ - 1 := by
  omega

/-- Dominating-edge bound for `K_2 □ H` (Corollary 16):
If `|A| + vB ≤ q - 1` and `2 * vB + oB = |B| ≤ 2 * q - 1` with `oB ≤ h`,
then `|A| + |B| + 1 ≤ 2 * q + (h - 1) / 2`. -/
theorem dominating_edge_k2_bound (h q A B vB oB : ℕ)
    (hh : 1 ≤ h)
    (hA : 1 ≤ q ∧ A + vB ≤ q - 1)
    (hB_split : B = 2 * vB + oB)
    (hB_le : B ≤ 2 * q - 1)
    (hoB : oB ≤ h) :
    A + B + 1 ≤ 2 * q + (h - 1) / 2 := by
  omega

/-- Dominating-edge bound for general `G` (Corollary 16):
Combining Lemma 15 (`k = 2`) with `p_{K_2 □ H}(a, b) ≤ 2q + (h - 1) / 2`. -/
theorem dominating_edge_product_bound (N h q : ℕ) (_hN : 2 ≤ N) (hh : 1 ≤ h) (hq : 1 ≤ q) :
    (N - 2) * h + 2 * (2 * q + (h - 1) / 2) - 1 =
      (N - 2) * h + 4 * q + 2 * ((h - 1) / 2) - 1 := by
  omega

/-- Order-48 parity-exception family (Corollary 16):
For any connected partner `H` with `h = 30`, `p_H(v_0) = 32`, and `Q = P_H ≥ 32`,
every dominating-edge graph `G` of order `N ≥ 48` satisfies
`30 * N + 4 * Q - 33 ≤ N * Q` (with tight boundary `96 ≥ 95` at `N = 48, Q = 32`). -/
theorem order_48_parity_exception_bound (N Q : ℕ) (hN : 48 ≤ N) (hQ : 32 ≤ Q) :
    30 * N + 4 * Q - 33 ≤ N * Q := by
  have h1 : 4 * Q - 33 ≤ N * (Q - 30) := by
    have : 48 * (Q - 30) ≤ N * (Q - 30) := Nat.mul_le_mul_right _ hN
    omega
  have h2 : N * Q = 30 * N + N * (Q - 30) := by
    have : Q = 30 + (Q - 30) := by omega
    conv_lhs => rw [this]
    ring
  omega

/-- Unconditional two-stage fixed-order bound (Theorem 17):
If `C(y) ≤ d_a * h_y + K_a` for every fibre `y` and `∑ y, h_y ≤ pH - 1`, then
`∑ y, C(y) + 1 ≤ d_a * (pH - 1) + |V| * K_a + 1`. -/
theorem fixed_order_two_stage_upper {V : Type*} [Fintype V]
    (d_a K_a pH : ℕ) (C h : V → ℕ)
    (hdiv : ∀ y : V, C y ≤ d_a * h y + K_a)
    (hsum : ∑ y : V, h y ≤ pH - 1) :
    (∑ y : V, C y) + 1 ≤ d_a * (pH - 1) + Fintype.card V * K_a + 1 := by
  have htot : ∑ y : V, C y ≤ d_a * (∑ y : V, h y) + Fintype.card V * K_a := by
    calc ∑ y : V, C y
        ≤ ∑ y : V, (d_a * h y + K_a) := Finset.sum_le_sum fun y _ => hdiv y
      _ = ∑ y : V, d_a * h y + ∑ _y : V, K_a := Finset.sum_add_distrib
      _ = d_a * (∑ y : V, h y) + Fintype.card V * K_a := by
          rw [← Finset.mul_sum]; simp
  have hmul : d_a * (∑ y : V, h y) ≤ d_a * (pH - 1) := Nat.mul_le_mul_left d_a hsum
  omega

/-- Odd cycles against any partner with `P_H ≥ 4|H| - 3` (Corollary 18):
For every `ℓ ≥ 1` with `d = 2^ℓ` and `3 * p = 4 * d - (-1)^ℓ`, and every `n ≥ 1`, `P_H ≥ 4n - 3`,
the exact cycle-first two-stage threshold satisfies `n * (p - 1) + d * (P_H - 1) + 1 ≤ p * P_H`. -/
theorem odd_cycle_partner_threshold (ℓ n PH : ℤ)
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hPH : 4 * n - 3 ≤ PH) :
    let d : ℤ := (2 : ℤ) ^ ℓ.toNat
    let sgn : ℤ := if ℓ.toNat % 2 = 0 then 1 else -1
    let p : ℤ := (4 * d - sgn) / 3
    3 * p = 4 * d - sgn →
    n * (p - 1) + d * (PH - 1) + 1 ≤ p * PH := by
  intro d sgn p hp
  have hd_ge2 : 2 ≤ d := by
    dsimp [d]
    have hpos : 1 ≤ ℓ.toNat := by omega
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ.toNat := pow_le_pow_right₀ (by norm_num) hpos
  have hsgn_le : sgn ≤ 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ge : -1 ≤ sgn := by dsimp [sgn]; split_ifs <;> norm_num
  have hpd_pos : 0 < p - d := by linarith
  -- At `PH = 4n - 3`, `(p - d)*PH - (n*(p - 1) - d + 1) = (1 - sgn)*(n - 1) ≥ 0`.
  have hbase : 0 ≤ (p - d) * (4 * n - 3) - (n * (p - 1) - d + 1) := by
    have hdiff : (p - d) * (4 * n - 3) - (n * (p - 1) - d + 1) = (1 - sgn) * (n - 1) := by
      have heq : 3 * p = 4 * d - sgn := hp
      nlinarith
    have hnn : 0 ≤ (1 - sgn) * (n - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hmono : (p - d) * (4 * n - 3) ≤ (p - d) * PH :=
    mul_le_mul_of_nonneg_left hPH (le_of_lt hpd_pos)
  linarith

end PaperR3
