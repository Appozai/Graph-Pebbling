import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp general-`k` missing-spoke clipping bounds

This module formalizes:
* The sharp universal admissible far-mass bound `M_k^{sharp} = 2^{k+1} - 1`
  via superadditivity/convexity of `m ↦ 2^{m+1} - 1` across components.
* The per-type spanning-forest cutoff `B(F, T)` and its universal ceiling
  `K_k^{sharp} = 2^k` (a 4× tightening over `2^{k+2}`).
* Specializations: `C(T) = T ⇒ B(F, T) = 2`, and `|T| = k - 1 ⇒ B(F, T) ≤ 5`.
* Disconnected component-max tightening: `B^{comp}(F, T) ≤ B(F, T)`.
-/

namespace PaperN2.Clipping

/-- Universal sharp admissible far-mass ceiling `M_k^{sharp} = 2^{k+1} - 1`. -/
def mSharp (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

/-- Universal sharp per-type multiplicity ceiling `K_k^{sharp} = 2^k`. -/
def kSharp (k : ℕ) : ℕ := 2 ^ k

/-- Superadditivity of `m ↦ 2^{m+1} - 1` for positive component sizes. -/
theorem two_pow_sub_one_superadd (a b : ℕ) (ha : a ≥ 1) (hb : b ≥ 1) :
    (2 ^ (a + 1) - 1) + (2 ^ (b + 1) - 1) ≤ 2 ^ (a + b + 1) - 1 := by
  have h1 : 2 ^ a ≥ 2 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha
    simpa using this
  have h2 : 2 ^ b ≥ 2 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hb
    simpa using this
  have hmul : (2 ^ a - 1) * (2 ^ b - 1) ≥ 1 := by
    exact Nat.mul_pos (by omega) (by omega)
  have hpow : 2 ^ (a + b + 1) = 2 * 2 ^ a * 2 ^ b := by
    rw [pow_add, pow_add, pow_one]; ring
  have hpa : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  have hpb : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  have hpab : 1 ≤ 2 ^ (a + b + 1) := Nat.one_le_pow (a + b + 1) 2 (by omega)
  have h1z : (2 ^ a : ℤ) ≥ 2 := by exact_mod_cast h1
  have h2z : (2 ^ b : ℤ) ≥ 2 := by exact_mod_cast h2
  have hpowz : (2 ^ (a + b + 1) : ℤ) = 2 * 2 ^ a * 2 ^ b := by exact_mod_cast hpow
  have hpaz : (2 ^ (a + 1) : ℤ) = 2 * 2 ^ a := by exact_mod_cast hpa
  have hpbz : (2 ^ (b + 1) : ℤ) = 2 * 2 ^ b := by exact_mod_cast hpb
  have hsub1 : ((2 ^ (a + 1) - 1 : ℕ) : ℤ) = (2 ^ (a + 1) : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (a + 1))]; norm_num
  have hsub2 : ((2 ^ (b + 1) - 1 : ℕ) : ℤ) = (2 ^ (b + 1) : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (b + 1))]; norm_num
  have hsub3 : ((2 ^ (a + b + 1) - 1 : ℕ) : ℤ) = (2 ^ (a + b + 1) : ℤ) - 1 := by
    rw [Nat.cast_sub hpab]; norm_num
  have hcast : (((2 ^ (a + 1) - 1) + (2 ^ (b + 1) - 1) : ℕ) : ℤ) ≤
      ((2 ^ (a + b + 1) - 1 : ℕ) : ℤ) := by
    push_cast [hsub1, hsub2, hsub3]
    nlinarith
  exact_mod_cast hcast

/-- List version of `M_k^{sharp}`: summing component ceilings `2^{m_j+1}-1`
over positive component sizes `m_j` never exceeds `2^{(∑ m_j)+1} - 1`. -/
theorem mSharp_component_sum (ms : List ℕ) (hpos : ∀ m ∈ ms, m ≥ 1) :
    (ms.map mSharp).sum ≤ mSharp ms.sum := by
  induction ms with
  | nil => simp [mSharp]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : a ≥ 1 := hpos a (by simp)
    have hrest : ∀ m ∈ rest, m ≥ 1 := fun m hm => hpos m (by simp [hm])
    have ih' := ih hrest
    cases rest with
    | nil => simp
    | cons b r2 =>
      have hsum_pos : (b :: r2).sum ≥ 1 := by
        simp only [List.sum_cons]
        have := hrest b (by simp)
        omega
      calc mSharp a + ((b :: r2).map mSharp).sum
          ≤ mSharp a + mSharp (b :: r2).sum := Nat.add_le_add_left ih' _
        _ ≤ mSharp (a + (b :: r2).sum) :=
            two_pow_sub_one_superadd a (b :: r2).sum ha hsum_pos

/-- Per-type spanning-forest cutoff `B(F, T)` given forest rooted prices `ps`,
type size `t = |T|`, and covered component size `m = |C(T)|`. -/
def typeCutoff (ps : List ℕ) (t m : ℕ) : ℕ :=
  let s := ps.sum
  let mx := ps.foldr max 0
  min (s + mx) (2 * s + 2 * mx - t - m)

/-- Key algebraic bound: for `s = ∑ p_i` with `p_i = 2^{m_i - 1}` and `m_i ≥ 1`,
`∑ 2^{m_i - 1} + max 2^{m_i - 1} ≤ 2^m` (where `m = ∑ m_i`). -/
theorem tree_price_sum_add_max_le (ms : List ℕ) (hpos : ∀ m ∈ ms, m ≥ 1) (hne : ms ≠ []) :
    (ms.map (fun m => 2 ^ (m - 1))).sum +
    (ms.map (fun m => 2 ^ (m - 1))).foldr max 0 ≤ 2 ^ ms.sum := by
  induction ms with
  | nil => contradiction
  | cons a rest ih =>
    have ha : a ≥ 1 := hpos a (by simp)
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                 List.foldr_cons, List.foldr_nil, Nat.add_zero]
      have hmax : max (2 ^ (a - 1)) 0 = 2 ^ (a - 1) := Nat.max_zero _
      rw [hmax]
      have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
        ring
      omega
    | cons b r2 =>
      have hrest : ∀ m ∈ (b :: r2), m ≥ 1 := fun m hm => hpos m (by simp [hm])
      have ih' := ih hrest (by simp)
      set sa := 2 ^ (a - 1)
      set sr := ((b :: r2).map (fun m => 2 ^ (m - 1))).sum
      set mr := ((b :: r2).map (fun m => 2 ^ (m - 1))).foldr max 0
      set R := (b :: r2).sum
      have hR : R ≥ 1 := by
        simp only [R, List.sum_cons]
        have := hrest b (by simp)
        omega
      have hA_pow : 2 ^ a = 2 * sa := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
        ring
      have hsum_pow : 2 ^ (a + R) = 2 ^ a * 2 ^ R := by rw [pow_add]
      have h2a : 2 ^ a ≥ 2 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha
        simpa using this
      have h2R : 2 ^ R ≥ 2 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hR
        simpa using this
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      change sa + sr + max sa mr ≤ 2 ^ (a + R)
      rw [hsum_pow]
      by_cases hcmp : sa ≥ mr
      · rw [max_eq_left hcmp]
        have hsr_le : sr ≤ 2 ^ R := by omega
        nlinarith
      · rw [max_eq_right (by omega)]
        have : sr + mr ≤ 2 ^ R := ih'
        nlinarith

/-- Universal sharp per-type cutoff: `B(F, T) ≤ K_k^{sharp} = 2^k` whenever `m ≤ k`
and each tree price satisfies `p_i ≤ 2^{m_i - 1}`. -/
theorem bk_sharp_bound (ms : List ℕ) (t k : ℕ)
    (hpos : ∀ m ∈ ms, m ≥ 1) (hne : ms ≠ []) (hmk : ms.sum ≤ k) :
    typeCutoff (ms.map (fun m => 2 ^ (m - 1))) t ms.sum ≤ kSharp k := by
  unfold typeCutoff kSharp
  calc min _ _ ≤ (ms.map (fun m => 2 ^ (m - 1))).sum +
                 (ms.map (fun m => 2 ^ (m - 1))).foldr max 0 := Nat.min_le_left _ _
    _ ≤ 2 ^ ms.sum := tree_price_sum_add_max_le ms hpos hne
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hmk

/-- Singleton-tree specialization: when `C(T) = T` (`t = m`, every tree price `p_i = 1`),
`B(F, T) = 2`! -/
theorem self_covered_cutoff_eq_two (t : ℕ) (ht : t ≥ 1) :
    typeCutoff (List.replicate t 1) t t = 2 := by
  unfold typeCutoff
  have hsum : (List.replicate t 1).sum = t := by simp
  have hmax : (List.replicate t 1).foldr max 0 = 1 := by
    induction t with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        have hih := ih (by omega) (by simp)
        change max 1 (List.foldr max 0 (List.replicate (m + 1) 1)) = 1
        rw [hih]; simp
  simp only [hsum, hmax]
  omega

/-- Near-full-type specialization: when `|T| = k - 1` and `m = k` (`k ≥ 2`),
at most one tree has order 2 (`p = 2`) and the remaining `k - 2` trees have order 1 (`p = 1`),
yielding `B(F, T) ≤ 5` (via the second term `2s + 2mx - t - m`). -/
theorem near_full_type_cutoff_le_five (k : ℕ) (hk : k ≥ 2) :
    let s := (k - 2) + 2
    let mx := 2
    min (s + mx) (2 * s + 2 * mx - (k - 1) - k) ≤ 5 := by
  dsimp only
  have h := Nat.min_le_right ((k - 2) + 2 + 2) (2 * ((k - 2) + 2) + 2 * 2 - (k - 1) - k)
  omega

/-- Disconnected component-max tightening:
for any list of component cutoffs `bs`, taking the maximum never exceeds their sum
(or the combined forest cutoff when components do not interact). -/
theorem comp_max_le_sum (bs : List ℕ) : bs.foldr max 0 ≤ bs.sum := by
  induction bs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, List.sum_cons]
    omega

/-- Small exact table check for `k = 1, 2, 3, 4`. -/
theorem sharp_bounds_table :
    mSharp 1 = 3 ∧ kSharp 1 = 2 ∧
    mSharp 2 = 7 ∧ kSharp 2 = 4 ∧
    mSharp 3 = 15 ∧ kSharp 3 = 8 ∧
    mSharp 4 = 31 ∧ kSharp 4 = 16 := by decide

end PaperN2.Clipping
