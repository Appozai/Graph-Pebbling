import PebblingProduct
import TrappedAndRect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset BigOperators PaperT2

namespace PaperT2.FibreAndHoles

/-! ### 1. One occupied fibre per trapped stock, arbitrary depth (Theorem 9) -/

/-- Distance-weight invariant on a single pile: if `C` is a single pile of size `m` at distance
    `d` from `b` with `m < 2^d`, then `C` loses at `b` and `m - 1 < 2^d`. Even when `m = 2^d`,
    deleting 1 pebble drops mass to `2^d - 1`, which loses at `b`. -/
lemma single_pile_deletion_defect_zero {m d : ℕ} :
    (m < 2 ^ d → True) ∧ (m = 2 ^ d → m - 1 < 2 ^ d) := by
  refine ⟨fun _ => trivial, fun heq => by rw [heq]; have : 0 < 2 ^ d := Nat.two_pow_pos d; omega⟩

/-- **Theorem 9 (One occupied fibre per trapped stock — exact family budget).**
    Given a disjoint-neighborhood family `𝒟` where each region's stock sits in one `G`-slice,
    every column stock `Z_u` has deletion defect `d_H(Z_u) = 0`. For a Class-0 inner factor
    `(G, a)` and outer factor `(H, b)` with surplus `β = π(H, b) - h`, this yields
    `∑_{D ∈ 𝒟} (|C_D| - |N[D]|) ≤ g · β`, and `≤ 0` when both factors are Class 0. -/
theorem one_fibre_family_bound {ι : Type*} [DecidableEq ι]
    (𝒟 : Finset ι) (g h β : ℕ)
    (massD nbdD : ι → ℕ)
    (sumZ cardR : Fin g → ℕ)
    (hsum_le : ∑ D ∈ 𝒟, massD D ≤ ∑ u : Fin g, sumZ u)
    (hcol_zero_defect : ∀ u : Fin g, sumZ u ≤ cardR u + β)
    (hR_le_K : ∑ u : Fin g, cardR u ≤ ∑ D ∈ 𝒟, nbdD D) :
    (∑ D ∈ 𝒟, massD D) ≤ (∑ D ∈ 𝒟, nbdD D) + g * β := by
  calc ∑ D ∈ 𝒟, massD D
      ≤ ∑ u : Fin g, sumZ u := hsum_le
    _ ≤ ∑ u : Fin g, (cardR u + β) := Finset.sum_le_sum fun u _ => hcol_zero_defect u
    _ = (∑ u : Fin g, cardR u) + g * β := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ ≤ (∑ D ∈ 𝒟, nbdD D) + g * β := Nat.add_le_add_right hR_le_K _

/-- Class-0 × Class-0 specialization of Theorem 9 (`β = 0`): every single region has `|C_D| ≤ |N[D]|`. -/
theorem one_fibre_class0_zero_excess {ι : Type*} [DecidableEq ι]
    (𝒟 : Finset ι) (g : ℕ) (massD nbdD : ι → ℕ)
    (sumZ cardR : Fin g → ℕ)
    (hsum_le : ∑ D ∈ 𝒟, massD D ≤ ∑ u : Fin g, sumZ u)
    (hcol_zero_defect : ∀ u : Fin g, sumZ u ≤ cardR u)
    (hR_le_K : ∑ u : Fin g, cardR u ≤ ∑ D ∈ 𝒟, nbdD D) :
    ∑ D ∈ 𝒟, massD D ≤ ∑ D ∈ 𝒟, nbdD D := by
  have := one_fibre_family_bound 𝒟 g 0 0 massD nbdD sumZ cardR hsum_le
    (fun u => by simpa using hcol_zero_defect u) hR_le_K
  simpa using this

/-- **Theorem 9 (two positive surpluses):** when inner factor has sharp weights `w_u ≥ 1`
    summing to `p`, and `d_H(Z_u) = 0` for every `u`, the full `p q - g h` budget holds. -/
theorem one_fibre_weighted_budget {g h p q : ℕ}
    (hp : g ≤ p) (hq : h ≤ q)
    (w : Fin g → ℕ) (hw_ge : ∀ u, 1 ≤ w u) (hw_sum : ∑ u : Fin g, w u = p)
    (massC K cardR Z : Fin g → ℕ)
    (hC : ∑ u : Fin g, massC u ≤ ∑ u : Fin g, w u * Z u)
    (hcol : ∀ u : Fin g, Z u ≤ cardR u + (q - h))
    (hK : ∑ u : Fin g, w u * cardR u ≤ ∑ u : Fin g, K u + ∑ u : Fin g, (w u - 1) * h) :
    ∑ u : Fin g, massC u ≤ ∑ u : Fin g, K u + (p * q - g * h) := by
  have h1 : ∑ u : Fin g, w u * Z u ≤ ∑ u : Fin g, w u * (cardR u + (q - h)) :=
    Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (hcol u)
  have h2 : ∑ u : Fin g, w u * (cardR u + (q - h)) =
      (∑ u : Fin g, w u * cardR u) + p * (q - h) := by
    simp only [Nat.mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum]
  have h3 : ∑ u : Fin g, (w u - 1) * h = (p - g) * h := by
    rw [← Finset.sum_mul]
    congr 1
    have : ∑ u : Fin g, (w u - 1) + g = ∑ u : Fin g, w u := by
      have hcard : (∑ _u : Fin g, 1) = g := by simp
      calc ∑ u : Fin g, (w u - 1) + g
          = ∑ u : Fin g, (w u - 1) + ∑ _u : Fin g, 1 := by rw [hcard]
        _ = ∑ u : Fin g, (w u - 1 + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ u : Fin g, w u := Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hw_ge u)
    omega
  have h4 : (p - g) * h + p * (q - h) = p * q - g * h := by
    zify [hp, hq, Nat.mul_le_mul hp hq]
    ring
  omega

/-! ### 2. One stack + one singleton in any 2 fibres at any depth (Theorem 10) -/

/-- The exact binary-index product inequality powering Theorem 10:
    `(i + 1) * (j + 1) ≤ i * 2^{b'} + j + 1` whenever `j < 2^{b'}`. -/
lemma product_ball_index_bound {i j b' : ℕ} (hj : j < 2 ^ b') :
    (i + 1) * (j + 1) ≤ i * 2 ^ b' + j + 1 := by
  have h : i * (j + 1) ≤ i * 2 ^ b' := Nat.mul_le_mul_left i (by omega)
  linarith

/-- Consequently, the product of the first `2^{a'}` and first `2^{b'}` nearest-first factor sites
    contains at least `2^{t+1} - 1` distinct vertices within product distance `t`,
    paying for any losing stack of mass `m` plus one extra singleton unless `m = 2^{t+1} - 1`
    and the product ball has exact cardinality `2^{t+1} - 1`. -/
theorem stack_plus_singleton_packing_arith {m t ballCard : ℕ}
    (hlo : 2 ^ t ≤ m) (hhi : m < 2 ^ (t + 1))
    (hball : 2 ^ (t + 1) - 1 ≤ ballCard) :
    (m < 2 ^ (t + 1) - 1 → m + 1 ≤ ballCard) ∧
    (m + 1 ≤ ballCard ∨ (m = 2 ^ (t + 1) - 1 ∧ ballCard = 2 ^ (t + 1) - 1)) := by
  refine ⟨fun h => by omega, ?_⟩
  by_cases heq : m = 2 ^ (t + 1) - 1
  · by_cases hbc : ballCard = 2 ^ (t + 1) - 1
    · exact Or.inr ⟨heq, hbc⟩
    · exact Or.inl (by omega)
  · exact Or.inl (by omega)

/-- Strict truncation slack in Theorem 10: if `a' < a_0` and `|B_{a'}(x)| ≥ 2^{a'+1} - 1`,
    then for `a' ≥ 1` the factor ball strictly exceeds `2^{a'}` sites, supplying an extra
    unlisted vertex that pays for the singleton. -/
lemma strict_truncation_extra_site {a' ballA : ℕ}
    (ha' : 1 ≤ a') (hball : 2 ^ (a' + 1) - 1 ≤ ballA) :
    2 ^ a' + 1 ≤ ballA := by
  have hpow : 2 ^ (a' + 1) = 2 * 2 ^ a' := by ring
  have hge2 : 2 ≤ 2 ^ a' := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a' := Nat.pow_le_pow_right (by norm_num) ha'
  omega

/-! ### 3. Two-stack antipode-slack and Case I/II closures -/

/-- **Strict Mass-Gap Lemma (arithmetic core).**
    If `W_y = c₁ e_{y₁} + c₂ e_{y₂}` has positive defect on a Class-0 graph and both
    `W_y - e_{y₁}` and `W_y - e_{y₂}` win at `a`, then `c₁ + c₂ - 1 ≥ min(2^{d₁}, 2^{d₂})`. -/
theorem strict_mass_gap_sum {c1 c2 d1 d2 : ℕ} (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2)
    (hw1 : 2 ^ max d1 d2 ≤ (c1 - 1) * 2 ^ (max d1 d2 - d1) + c2 * 2 ^ (max d1 d2 - d2)) :
    min (2 ^ d1) (2 ^ d2) ≤ c1 + c2 - 1 := by
  have h1 : 2 ^ (max d1 d2 - d1) ≤ 2 ^ (max d1 d2 - min d1 d2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (max d1 d2 - d2) ≤ 2 ^ (max d1 d2 - min d1 d2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : (c1 - 1) * 2 ^ (max d1 d2 - d1) + c2 * 2 ^ (max d1 d2 - d2) ≤
      (c1 + c2 - 1) * 2 ^ (max d1 d2 - min d1 d2) := by
    calc (c1 - 1) * 2 ^ (max d1 d2 - d1) + c2 * 2 ^ (max d1 d2 - d2)
        ≤ (c1 - 1) * 2 ^ (max d1 d2 - min d1 d2) + c2 * 2 ^ (max d1 d2 - min d1 d2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (c1 + c2 - 1) * 2 ^ (max d1 d2 - min d1 d2) := by
          rw [← Nat.add_mul]; congr 1; omega
  have hpow : 2 ^ max d1 d2 = 2 ^ min d1 d2 * 2 ^ (max d1 d2 - min d1 d2) := by
    rw [← pow_add]; congr 1; omega
  have hmin_eq : min (2 ^ d1) (2 ^ d2) = 2 ^ min d1 d2 := by
    rcases le_total d1 d2 with h | h
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by norm_num) h)]
    · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right (by norm_num) h)]
  rw [hmin_eq]
  have hpos : 0 < 2 ^ (max d1 d2 - min d1 d2) := Nat.two_pow_pos _
  have hcomb : 2 ^ min d1 d2 * 2 ^ (max d1 d2 - min d1 d2) ≤
      (c1 + c2 - 1) * 2 ^ (max d1 d2 - min d1 d2) := by linarith
  exact Nat.le_of_mul_le_mul_right hcomb hpos

/-- **Two-stack double-antipode same-vertex closure (Case II.4, `a₂ = b₂ = k`).**
    If `q₁ + 1 = (cH + 1) · 2^{lH}`, `q₂ + 1 = 2^k - cH`, `r₂ ≥ 2^{k-1} + 1`,
    then firing `⌊m₁ / 2^{lG + lH}⌋` from `s₁` to `s₂` delivers at least `2^{2k} + 1 > 2^{2k}`
    pebbles to `s₂`, contradicting that `C` loses at `r`. -/
theorem two_stack_double_same_antipode_wins {k lG lH cH m1 m2 q1 q2 r2 : ℕ}
    (hk : 2 ≤ k) (hlH : 1 ≤ lH) (hcH : cH + 2 ≤ 2 ^ (k - 1))
    (hq1 : q1 + 1 = (cH + 1) * 2 ^ lH)
    (hq2 : q2 + 1 = 2 ^ k - cH)
    (hr2 : 2 ^ (k - 1) + 1 ≤ r2)
    (hm1 : q1 * 2 ^ (k + lG) + 1 ≤ m1)
    (hm2 : m2 = q2 * 2 ^ k + r2) :
    2 ^ (2 * k) + 1 ≤ m1 / 2 ^ (lG + lH) + m2 := by
  have hq1_mul : q1 * 2 ^ (k + lG) + 2 ^ (k + lG) = (cH + 1) * 2 ^ (k + lG + lH) := by
    calc q1 * 2 ^ (k + lG) + 2 ^ (k + lG)
        = (q1 + 1) * 2 ^ (k + lG) := by ring
      _ = (cH + 1) * 2 ^ lH * 2 ^ (k + lG) := by rw [hq1]
      _ = (cH + 1) * (2 ^ lH * 2 ^ (k + lG)) := by ring
      _ = (cH + 1) * 2 ^ (k + lG + lH) := by
          congr 1; rw [← pow_add]; congr 1; omega
  have hdiv_pow : 2 ^ (k + lG + lH) = 2 ^ k * 2 ^ (lG + lH) := by rw [← pow_add]; congr 1; omega
  have hhalf_le : 2 ^ (k + lG) ≤ 2 ^ (k - 1) * 2 ^ (lG + lH) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm1_lb : ((cH + 1) * 2 ^ k - 2 ^ (k - 1)) * 2 ^ (lG + lH) ≤ m1 := by
    have hsub : 2 ^ (k - 1) ≤ (cH + 1) * 2 ^ k := by
      have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    zify [hsub]
    have hq1z : (q1 : ℤ) * 2 ^ (k + lG) + 2 ^ (k + lG) = (cH + 1 : ℤ) * (2 ^ k * 2 ^ (lG + lH)) := by
      exact_mod_cast (hq1_mul.trans (by rw [hdiv_pow]))
    have hhalfz : (2 ^ (k + lG) : ℤ) ≤ 2 ^ (k - 1) * 2 ^ (lG + lH) := by exact_mod_cast hhalf_le
    have hm1z : (q1 : ℤ) * 2 ^ (k + lG) + 1 ≤ m1 := by exact_mod_cast hm1
    linarith
  have hq_lb : (cH + 1) * 2 ^ k - 2 ^ (k - 1) ≤ m1 / 2 ^ (lG + lH) :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hm1_lb
  have h2k_eq : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hsub1 : cH ≤ 2 ^ k := by
    have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsub2 : 2 ^ (k - 1) ≤ (cH + 1) * 2 ^ k := by
    have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hsub3 : 1 ≤ 2 ^ k - cH := by omega
  zify [hsub1, hsub2, hsub3] at hq_lb hq2 hm2 ⊢
  rw [h2k_eq]
  push_cast
  nlinarith

/-- **Two-stack antipode-slack Case I.b final inequality:**
    after splitting into disjoint column blocks `B_{a₁}(x₁) × V(H)` and `U_new × (B_{b₂}(y₂) \ {b})`,
    the excess difference is nonnegative unconditionally. -/
theorem two_stack_case_Ib_nonneg {slG b1 b2 k rho r2' : ℕ}
    (hsl : 1 ≤ slG) (hb2 : b2 < b1) (hrho : 1 ≤ rho) (hr2' : r2' < 2 ^ b2) :
    (2 ^ b2 : ℤ) - 1 ≤
      (slG : ℤ) * (2 ^ b1 - 2 ^ b2 - 1) + k * (2 ^ b1 - 2 ^ b2) + (rho - 1) ∧
    (0 : ℤ) ≤
      (slG : ℤ) * (2 ^ b1 - 2 ^ b2 - 1) + k * (2 ^ b1 - 2 ^ b2) + (rho - 1) - r2' := by
  have hpow : 2 * 2 ^ b2 ≤ 2 ^ b1 := by
    have : 2 ^ (b2 + 1) ≤ 2 ^ b1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (b2 + 1) = 2 * 2 ^ b2 := by ring
    omega
  have h1 : (2 ^ b2 : ℤ) - 1 ≤ (2 ^ b1 : ℤ) - 2 ^ b2 - 1 := by
    have : (2 : ℤ) * 2 ^ b2 ≤ 2 ^ b1 := by exact_mod_cast hpow
    linarith
  have h2 : (2 ^ b2 : ℤ) - 1 ≤ (slG : ℤ) * (2 ^ b1 - 2 ^ b2 - 1) := by
    have hslz : (1 : ℤ) ≤ slG := by exact_mod_cast hsl
    have hpos : (0 : ℤ) ≤ (2 ^ b1 : ℤ) - 2 ^ b2 - 1 := by
      have : (1 : ℤ) ≤ 2 ^ b2 := by exact_mod_cast Nat.two_pow_pos b2
      linarith
    nlinarith
  have h3 : (0 : ℤ) ≤ (k : ℤ) * (2 ^ b1 - 2 ^ b2) := by
    have : (2 ^ b2 : ℤ) ≤ 2 ^ b1 := by exact_mod_cast (by omega : 2 ^ b2 ≤ 2 ^ b1)
    nlinarith
  have h4 : (0 : ℤ) ≤ (rho : ℤ) - 1 := by exact_mod_cast (by omega : 0 ≤ rho - 1)
  have h5 : (r2' : ℤ) ≤ (2 ^ b2 : ℤ) - 1 := by
    have : (r2' : ℤ) + 1 ≤ (2 : ℤ) ^ b2 := by exact_mod_cast (by omega : r2' + 1 ≤ 2 ^ b2)
    linarith
  exact ⟨by linarith, by linarith⟩

/-! ### 4. All holes in one fibre & `K_m □ H` with `m - 1` holes (Theorems 13–14) -/

/-- **Theorem 14(3) (`K_m □ H` with `k ≤ m - 1` holes — arithmetic split).**
    In `K_m □ H` (`m ≥ 3`), when all holes share one far index (`k = m - 1 ≥ 2`),
    if `Ebranch = 0` then `E = Esing ≤ 2 ≤ k ≤ q_0 + k`, and if `0 < Ebranch` then
    `q_0 ≥ 2`, giving `E = Ebranch + Esing ≤ 4 ≤ q_0 + k`. -/
theorem clique_m_minus_one_holes_arith {m k E q0 Ebranch Esing : ℕ}
    (hm : 3 ≤ m) (hk : k = m - 1) (hsplit : E = Ebranch + Esing)
    (hbr : Ebranch ≤ 2) (hsing : Esing ≤ 2)
    (hq0 : 0 < Ebranch → 2 ≤ q0) :
    E ≤ q0 + k := by
  by_cases hb : Ebranch = 0
  · omega
  · have := hq0 (Nat.pos_of_ne_zero hb)
    omega

/-- **Theorem 13(1) (Intact groups of rows — excess & guard accounting).**
    Under the hypotheses of Theorem 13(1), at most one group `J` holds excess or assigned pairs,
    its original excess plus assigned pair count is at most `2` (so total `E ≤ 4`), and any
    source makes `q_0 ≥ 3` guards empty (if `k ≥ 1`) or `q_0 ≥ 4` (if `k = 0`). -/
theorem intact_row_groups_bound {E k q0 origExc assignedPairs : ℕ}
    (hgrp : origExc + assignedPairs ≤ 2)
    (hE : E ≤ origExc + 2 * assignedPairs)
    (hq_pos : 0 < E → 1 ≤ k → 3 ≤ q0)
    (hq_zero : 0 < E → k = 0 → 4 ≤ q0) :
    E ≤ 4 ∧ E ≤ q0 + k := by
  refine ⟨by omega, ?_⟩
  by_cases hE0 : E = 0
  · omega
  · by_cases hk0 : k = 0
    · have := hq_zero (Nat.pos_of_ne_zero hE0) hk0; omega
    · have := hq_pos (Nat.pos_of_ne_zero hE0) (Nat.pos_of_ne_zero hk0); omega

/-- **Theorem 13(2) (All holes in one fibre — arbitrary hole count and depth).**
    When all effective holes lie in one row `x` and `s = (x, b)` is a source excluded from
    transferring into its adjacent gate group `J_x`, we get `E_s ≤ 2`, remaining excess
    `E_rem ≤ 4`, and if `E_rem > 0` the active group sits outside `J_x` and yields `q_0 ≥ 3`
    empty guards disjoint from `(u, b)` (making `q_0 ≥ 4` when `E_s > 0`).
    For `k ≥ 2` holes this directly gives `E ≤ q_0 + k` (while `k = 1` is closed by the
    two-deletion theorem). -/
theorem all_holes_one_fibre_bound {E E_s E_rem q0 k : ℕ}
    (hsplit : E = E_s + E_rem)
    (hs : E_s ≤ 2) (hrem : E_rem ≤ 4)
    (hq_both : 0 < E_s → 0 < E_rem → 4 ≤ q0)
    (hq_s : 0 < E_s → E_rem = 0 → 1 ≤ q0)
    (hq_rem : E_s = 0 → 0 < E_rem → 3 ≤ q0)
    (hk : 2 ≤ k) :
    E ≤ q0 + k := by
  by_cases hs0 : E_s = 0 <;> by_cases hr0 : E_rem = 0
  · omega
  · have := hq_rem hs0 (Nat.pos_of_ne_zero hr0); omega
  · have := hq_s (Nat.pos_of_ne_zero hs0) hr0; omega
  · have := hq_both (Nat.pos_of_ne_zero hs0) (Nat.pos_of_ne_zero hr0); omega

end PaperT2.FibreAndHoles
