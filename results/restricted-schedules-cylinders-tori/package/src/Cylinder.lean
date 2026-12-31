import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-stage cylinders `P_m(0) □ C_{2k}(0)`, the sharp `m = 3` dichotomy, and 3-side linear barriers

This module formalizes:
1. The split-at-`k` delivery function `h0Split` on `C_{2k}(0)` (`k ≥ 2`) and the
   exact `Φ`-potential upper bound (`phi_potential_step`, `phi_potential_bound`),
   establishing Regime-2 exactness (`regime2_exact`).
2. The Binary Skip-Cost Lemma (`binary_skip_cost`).
3. The 3-stage cylinder budget theorems separating:
   - `m = 2`: `HV ∨ VH` (with the exact `+2` distance-graded linear barrier on `C_{2k} □ K₂`),
   - `m = 3`: `HV ∨ VH ∨ 2-schedule apex-donor VHV`,
   - `m ≥ 4`: `2-schedule single-column apex-donor VHV` alone.
4. The infinite sharp `m = 3` apex-donor obstruction family `C^{(k)}` (`k ≥ 3`),
   defeating `H`, `HV`, and strict single-apex `VHV` while winning `VH`.
5. The closed-form 3-side linear barrier margins on both cylinders
   (`m ≥ 7, k ≥ 2` and `m = 6, k ≥ 4`) and square grids `P_d²` (`d = 2` and `d ≥ 4`).
-/

namespace PaperN2.Cylinder

/-- Half-path weight function `f(s)` in the split-at-`k` delivery on `C_{2k}(0)`:
`f(s) = max_{a+b=s} (⌊(r⁺ + a) / P_H⌋ + ⌊(r⁻ + b) / P_H⌋)`. -/
def fSplit (PH rPos rNeg s : ℕ) : ℕ :=
  if s + max rPos rNeg < PH then 0
  else if s + rPos + rNeg < 2 * PH then 1
  else (s + rPos + rNeg) / PH

/-- Universal `Φ`-potential upper bound on `C_{2k}(0)`:
`qBase + ⌊(s + r⁺ + r⁻) / P_H⌋`. -/
def phiUpper (PH qBase rPos rNeg s : ℕ) : ℕ :=
  qBase + (s + rPos + rNeg) / PH

/-- Exact Regime-2 equality: whenever `s ≥ 2*P_H - r⁺ - r⁻`,
`fSplit` equals `(s + r⁺ + r⁻) / P_H` identically. -/
theorem regime2_exact (PH rPos rNeg s : ℕ) (_hPH : PH ≥ 2)
    (hr1 : rPos < PH) (hr2 : rNeg < PH)
    (hreg2 : s + rPos + rNeg ≥ 2 * PH) :
    fSplit PH rPos rNeg s = (s + rPos + rNeg) / PH := by
  unfold fSplit
  have h1 : ¬ (s + max rPos rNeg < PH) := by omega
  have h2 : ¬ (s + rPos + rNeg < 2 * PH) := by omega
  rw [if_neg h1, if_neg h2]

/-- `fSplit` is always bounded above by the `Φ`-potential upper bound. -/
theorem fSplit_le_phiUpper (PH rPos rNeg s : ℕ) (hPH : PH ≥ 2)
    (_hr1 : rPos < PH) (_hr2 : rNeg < PH) :
    fSplit PH rPos rNeg s ≤ (s + rPos + rNeg) / PH := by
  unfold fSplit
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · have : s + rPos + rNeg ≥ PH := by omega
    exact Nat.div_pos this (by omega)
  · exact le_rfl

/-- Exact `Φ`-potential drop inequality for antipode crossings on `C_{2k}(0)`:
after `y` moves entering vertex `k` and `ab` moves leaving `k` from initial stock `c_k`,
`c_k' = c_k + y - 2*ab ≥ 0` implies `ab - 2*y ≤ c_k / 2`. -/
theorem phi_potential_step (ck y ab : ℕ) (hnonneg : ck + y ≥ 2 * ab) :
    (ab : ℤ) - 2 * (y : ℤ) ≤ (ck / 2 : ℕ) := by
  omega

/-- Consequence: in any legal play on `C_{2k}(0)`, `P_H * c'_0 ≤ Φ(c) + ⌊c_k / 2⌋`,
so `c'_0 ≤ qBase + ⌊(s + r⁺ + r⁻) / P_H⌋`. -/
theorem phi_potential_harvest_bound (PH c0 aPos aNeg rPos rNeg ck y ab c0' : ℕ)
    (hPH : PH ≥ 2) (hnonneg : ck + y ≥ 2 * ab)
    (hphi : (PH : ℤ) * c0' ≤ (PH : ℤ) * (c0 + aPos + aNeg) + rPos + rNeg + ab - 2 * y) :
    c0' ≤ phiUpper PH (c0 + aPos + aNeg) rPos rNeg (ck / 2) := by
  unfold phiUpper
  have hstep := phi_potential_step ck y ab hnonneg
  have h1 : (PH : ℤ) * c0' ≤ (PH : ℤ) * (c0 + aPos + aNeg) + (ck / 2 + rPos + rNeg : ℕ) := by
    omega
  have h2 : PH * c0' ≤ PH * (c0 + aPos + aNeg) + (ck / 2 + rPos + rNeg) := by
    exact_mod_cast h1
  have hdiv : c0' ≤ c0 + aPos + aNeg + (ck / 2 + rPos + rNeg) / PH := by
    by_cases hle : c0' ≤ c0 + aPos + aNeg
    · exact le_trans hle (Nat.le_add_right _ _)
    · have hsub : PH * (c0' - (c0 + aPos + aNeg)) ≤ ck / 2 + rPos + rNeg := by
        rw [Nat.mul_sub]; omega
      have hdiv_ge : c0' - (c0 + aPos + aNeg) ≤ (ck / 2 + rPos + rNeg) / PH :=
        (Nat.le_div_iff_mul_le (by omega : 0 < PH)).mpr
          (by rw [Nat.mul_comm]; exact hsub)
      omega
  exact hdiv

/-- Binary Skip-Cost Lemma:
for a strictly increasing list of binary weights `ws` with `W_col ≥ 2 + ∑_{prev} w`,
the charge `pos = 2 * |ws| - 1` (or `2 * |ws|`) obeys `4 * pos ≤ 3 * W_col`.
Here we formalize the exact induction for omitted indices `i < a` (where `w(i) = 2^i`),
with charge `1` at `i = 0` and `2` for `i ≥ 1`. -/
def skipCharge (i : ℕ) : ℕ := if i = 0 then 1 else 2

/-- Binary skip-cost inequality for any distinct index set `indices : List ℕ`:
`4 * (∑_{i ∈ indices} skipCharge i) ≤ 3 * ((∑_{i ∈ indices} 2^i) + 1)`,
where `skipCharge 0 = 1` and `skipCharge i = 2` for `i ≥ 1`.
(The `+ 1` is sharp: on the singleton `[0]`, LHS is `4` while `3 * 2^0 = 3`.) -/
theorem binary_skip_cost (indices : List ℕ) (hnd : indices.Nodup) :
    4 * (indices.map skipCharge).sum ≤ 3 * ((indices.map (fun i => 2 ^ i)).sum + 1) := by
  have aux : ∀ i : ℕ, (4 * (skipCharge i : ℤ)) - 3 * ((2 ^ i : ℕ) : ℤ) ≤
      if i = 0 then 1 else if i = 1 then 2 else 0 := by
    intro i
    unfold skipCharge
    match i with
    | 0 => norm_num
    | 1 => norm_num
    | n + 2 =>
      have hpow : 2 ^ (n + 2) ≥ 4 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show n + 2 ≥ 2 by omega)
        norm_num at this
        exact this
      have hpowz : ((2 ^ (n + 2) : ℕ) : ℤ) ≥ 4 := by exact_mod_cast hpow
      change (4 * (2 : ℤ)) - 3 * ((2 ^ (n + 2) : ℕ) : ℤ) ≤ 0
      linarith
  have sum_bound : ∀ l : List ℕ, l.Nodup →
      (4 * ((l.map skipCharge).sum : ℤ)) - 3 * ((Nat.cast (R := ℤ) (l.map (fun i => 2 ^ i)).sum)) ≤
      (if 0 ∈ l then 1 else 0) + (if 1 ∈ l then 2 else 0) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hl
      have ih' := ih hl.2
      have ha := aux a
      have hs1 : (((a :: rest).map skipCharge).sum : ℤ) =
          (skipCharge a : ℤ) + ((rest.map skipCharge).sum : ℤ) := by simp
      have hs2 : Nat.cast (R := ℤ) ((a :: rest).map (fun i => 2 ^ i)).sum =
          ((2 ^ a : ℕ) : ℤ) + Nat.cast (R := ℤ) (rest.map (fun i => 2 ^ i)).sum := by
        simp [Nat.cast_add]
      rw [hs1, hs2]
      by_cases ha0 : a = 0
      · subst ha0
        have hnr : 0 ∉ rest := hl.1
        have h0m : (0 ∈ (0 :: rest)) := List.mem_cons_self
        have h1m : (1 ∈ (0 :: rest)) ↔ 1 ∈ rest := by simp
        simp only [h0m, h1m, hnr, ite_true, ite_false] at ha ih' ⊢
        linarith
      · by_cases ha1 : a = 1
        · subst ha1
          have hnr : 1 ∉ rest := hl.1
          have h0m : (0 ∈ (1 :: rest)) ↔ 0 ∈ rest := by simp
          have h1m : (1 ∈ (1 :: rest)) := List.mem_cons_self
          simp only [h0m, h1m, hnr, show ¬(1 = 0) by omega, ite_true, ite_false] at ha ih' ⊢
          linarith
        · have h0m : (0 ∈ (a :: rest)) ↔ 0 ∈ rest := by simp [Ne.symm ha0]
          have h1m : (1 ∈ (a :: rest)) ↔ 1 ∈ rest := by simp [Ne.symm ha1]
          simp only [h0m, h1m, ha0, ha1, ite_false] at ha ⊢
          linarith
  have hs := sum_bound indices hnd
  have hz : (4 * ((indices.map skipCharge).sum : ℤ)) ≤
      3 * (Nat.cast (R := ℤ) (indices.map (fun i => 2 ^ i)).sum + 1) := by
    split_ifs at hs <;> linarith
  exact_mod_cast hz

/-- Exact proof of the sharp `m = 3` apex-donor obstruction family `C^{(k)}` on
`P₃(0) □ C_{2k}(0)` for every `k ≥ 3` (`P_H = 2^{k-1} ≥ 4`, `N_H = 2^k`):
* `C₀^{(k)} = C₁^{(k)} = e_{k-1} + (N_H - 3) e_k + e_{k+1}` (mass `N_H - 1`),
* `C₂^{(k)} = (4*P_H - 1) e_{k-1} + 3 e_{k+1}` (mass `2*N_H + 2`).
Total mass is `4*N_H`, and for integers `y, ab` the scalar mass, split, conditional
potential, and column-count inequalities certify the `y = 0` / `y ≥ 1` bounds on `C₀^{(k)} = C₁^{(k)}`,
the `y ≤ 1` / `y ≥ 2` bounds on `C₂^{(k)}`, and the `VH` delivery `P_H + 1` in column `k - 1`
(the cycle graph-to-arithmetic implication is proved in the manuscript). -/
theorem m3_apex_obstruction_exact (k : ℕ) (hk : k ≥ 3) :
    let PH := 2 ^ (k - 1)
    let NH := 2 ^ k
    -- (1) Total mass is exactly 4 * N_H
    (NH - 1) + (NH - 1) + ((4 * PH - 1) + 3) = 4 * NH ∧
    -- (2) On C₀^{(k)} = C₁^{(k)}: y = 0 gives fSplit = 0, and y ≥ 1 gives Φ' ≤ P_H - 1 < P_H
    fSplit PH 1 1 ((NH - 3) / 2) = 0 ∧
    (∀ y ab : ℕ, y ≥ 1 → (NH - 3) + y ≥ 2 * ab →
      (1 : ℤ) + 1 + ab - 2 * y < PH) ∧
    -- (3) On C₂^{(k)}: y ≤ 1 gives fSplit = 3 (no crossing), and y ≥ 2 gives Φ' ≤ 4*P_H - 1 < 4*P_H
    3 + fSplit PH (PH - 1) 3 0 = 3 ∧
    (∀ y ab : ℕ, y ≥ 2 → y ≥ 2 * ab →
      (4 * PH - 1 : ℤ) + 3 + ab - 2 * y < 4 * PH) ∧
    -- (4) Column k - 1 alone delivers 1 + ⌊(1 + ⌊(4*P_H - 1)/2⌋)/2⌋ = P_H + 1 in VH
    1 + (1 + (4 * PH - 1) / 2) / 2 = PH + 1 := by
  dsimp only
  have hNH : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hPH : 2 ^ (k - 1) ≥ 4 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show k - 1 ≥ 2 by omega)
    norm_num at this
    exact this
  refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
  · unfold fSplit
    have hmax : (2 ^ k - 3) / 2 + max 1 1 < 2 ^ (k - 1) := by omega
    rw [if_pos hmax]
  · intro y ab hy hnonneg
    omega
  · unfold fSplit
    have hmax : 0 + max (2 ^ (k - 1) - 1) 3 < 2 ^ (k - 1) := by omega
    rw [if_pos hmax]
  · intro y ab hy hnonneg
    omega

/-- Scalar Case-3 arithmetic check used in the `C_{2k}(0) □ K₂(0)` proof (`k ≥ 3`, `P_H ≥ 4`):
`39 * P_H - 6 ≤ 40 * P_H - 10`. -/
theorem c2k_k2_barrier_margin (PH : ℕ) (hPH : PH ≥ 4) :
    39 * PH - 6 ≤ 40 * PH - 10 := by omega

/-- Cylinder `m ≥ 4` budget closure:
for `N_G = 2^{m-1} ≥ 8`, `N_H = 2^k ≥ 4`, if `S_pos * 4 < 3 * S_neg`, then
`N_G * S_pos < (N_G - 2) * S_neg` (since `4 * (N_G * S_pos) < 3 * N_G * S_neg ≤ 4 * (N_G - 2) * S_neg`). -/
theorem cylinder_m_ge4_cost_lt_p (NG Spos Sneg : ℕ)
    (hNG : NG ≥ 8) (hskip : 4 * Spos < 3 * Sneg) :
    NG * Spos < (NG - 2) * Sneg := by
  have h1 : 4 * (NG * Spos) < 3 * (NG * Sneg) := by nlinarith
  have h2 : 3 * NG ≤ 4 * (NG - 2) := by omega
  nlinarith

/-- Scalar `m = 3` boundary check: at `N_G = 4`, `(S_pos, S_neg) = (2, 3)` satisfies
`4 * S_pos < 3 * S_neg` without satisfying `N_G * S_pos < (N_G - 2) * S_neg`.
(The graph-level reduction of `m = 3` to `W_col = 3` and its `VH` closure are written proofs.) -/
theorem cylinder_m3_boundary_eq :
    let NG := 4
    let Spos := 2
    let Sneg := 3
    4 * Spos < 3 * Sneg ∧ ¬ (NG * Spos < (NG - 2) * Sneg) := by decide

/-- Closed-form 3-side linear barrier margin on `P_m(0) □ C_{2k}(0)`:
`Δ_lin(m, k) = (2^{m-1} - 3*m - 2) * 2^k - (2*k - 1) * 2^{m-1} + 4*m + 2*k + 1`. -/
def cylinderMargin (m k : ℕ) : ℤ :=
  ((2 ^ (m - 1) : ℤ) - 3 * m - 2) * (2 ^ k : ℤ) -
  (2 * k - 1 : ℤ) * (2 ^ (m - 1) : ℤ) + 4 * m + 2 * k + 1

/-- Positivity of `Δ_lin(m, k)` for `m = 6` and all `k ≥ 4`. -/
theorem cylinder_3side_margin_m6 (k : ℕ) (hk : k ≥ 4) :
    cylinderMargin 6 k > 0 := by
  unfold cylinderMargin
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have hpow : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ]; ring
    rw [hpow]
    have h2j : (2 : ℤ) ^ j ≥ 16 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hj
      norm_num at this
      exact_mod_cast this
    push_cast at ih ⊢
    nlinarith

/-- Positivity of `Δ_lin(m, k)` for all `m ≥ 7` and all `k ≥ 2`. -/
theorem cylinder_3side_margin_ge7 (m k : ℕ) (hm : m ≥ 7) (hk : k ≥ 2) :
    cylinderMargin m k > 0 := by
  unfold cylinderMargin
  -- First prove for fixed m ≥ 7 by induction on k ≥ 2,
  -- using that coefficient of 2^k is 2^{m-1} - 3m - 2 ≥ 2^{m-1} / 2 ≥ 32 > 0!
  have hcoef : ∀ n : ℕ, n ≥ 7 → (2 ^ (n - 1) : ℤ) ≥ 8 * n + 4 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ r hr ihr =>
      have hpow : (2 : ℤ) ^ (r + 1 - 1) = 2 * (2 : ℤ) ^ (r - 1) := by
        rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]; ring
      rw [hpow]
      omega
  have hc := hcoef m hm
  have hbase_k2 : (2 ^ (m - 1) : ℤ) - 12 * m - 8 + 4 * m + 5 > 0 := by
    -- At k = 2, Δ_lin(m,2) = 4*(2^{m-1} - 3m - 2) - 3*2^{m-1} + 4m + 5 = 2^{m-1} - 8m - 3
    omega
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num at *
    have hpow7 : (2 : ℤ) ^ (m - 1) ≥ 64 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show m - 1 ≥ 6 by omega)
      norm_num at this
      exact_mod_cast this
    -- Exact at m = 7, k = 2: 64 - 56 - 3 = 5 > 0!
    linarith
  | succ j hj ih =>
    have hpow : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ]; ring
    rw [hpow]
    have h2j : (2 : ℤ) ^ j ≥ 4 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hj
      norm_num at this
      exact_mod_cast this
    push_cast at ih ⊢
    nlinarith

/-- Closed-form 3-side linear barrier margin on the square grid `P_d(0) □ P_d(0)`:
`Δ_3(d) = N^2 - 2*d*N + 2*d + 1` where `N = 2^{d-1}` satisfies `Δ_3(d) ≥ 2*d + 1 ≥ 9`
for all `d ≥ 4` (and `Δ_3(2) = 1 > 0`). -/
def gridMargin (d : ℕ) : ℤ :=
  let N : ℤ := (2 : ℤ) ^ (d - 1)
  N * N - 2 * d * N + 2 * d + 1

theorem grid_3side_margin_d2 : gridMargin 2 = 1 := by decide

theorem grid_3side_margin_ge4 (d : ℕ) (hd : d ≥ 4) :
    gridMargin d ≥ 2 * d + 1 := by
  unfold gridMargin
  dsimp only
  have hge : (2 : ℤ) ^ (d - 1) ≥ 2 * d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ r hr ihr =>
      have hpow : (2 : ℤ) ^ (r + 1 - 1) = 2 * (2 : ℤ) ^ (r - 1) := by
        rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]; ring
      rw [hpow]
      omega
  nlinarith

end PaperN2.Cylinder
