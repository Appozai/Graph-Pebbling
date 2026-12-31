import PebblingCore
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Finset BigOperators PaperT

namespace PaperT.FibreDelivery

/-! ### Section 1: Indispensable-Arm Inequalities & Sparse Target Fibre -/

/-- General indispensable-arm inequality (Proposition 16(a)):
    if `e_i ≤ p_i * t_i - (q - h) * (p_i - 1)` and `t_i + 1 ≤ e_i` with `1 ≤ p_i`,
    then `q - h + 1 ≤ t_i` and `q - h + 2 ≤ e_i`. -/
theorem indispensable_arm_general_single {p q h t e : ℕ}
    (hp : 2 ≤ p) (hhq : h ≤ q)
    (he_upper : (e : ℤ) ≤ (p : ℤ) * t - ((q : ℤ) - h) * (p - 1))
    (hno_rem : t + 1 ≤ e) :
    q - h + 1 ≤ t ∧ q - h + 2 ≤ e := by
  have h1 : (t : ℤ) + 1 ≤ (p : ℤ) * t - ((q : ℤ) - h) * (p - 1) := by
    have : (t : ℤ) + 1 ≤ e := by exact_mod_cast hno_rem
    linarith
  have h2 : ((p : ℤ) - 1) * ((t : ℤ) - ((q : ℤ) - h)) ≥ 1 := by linarith
  have hpos : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hdiff : (1 : ℤ) ≤ (t : ℤ) - ((q : ℤ) - h) := by nlinarith
  omega

/-- General `k`-arm bound: `|U| + k * (q - h + 2) ≤ q`. -/
theorem indispensable_arms_general_sum {ι : Type*} (S : Finset ι) (e : ι → ℕ) (u q h : ℕ)
    (hbudget : u + ∑ i ∈ S, e i = q)
    (hmin : ∀ i ∈ S, q - h + 2 ≤ e i) :
    u + S.card * (q - h + 2) ≤ q := by
  have hsum : S.card * (q - h + 2) ≤ ∑ i ∈ S, e i := by
    calc S.card * (q - h + 2)
        = ∑ _i ∈ S, (q - h + 2) := by simp
      _ ≤ ∑ i ∈ S, e i := Finset.sum_le_sum hmin
  omega

/-- Unconditional gluing threshold for general partners: if `q ≥ 2h - 3` (and `h ≥ 2`),
    then at most 1 arm can be indispensable! -/
theorem gluing_threshold_general {k q h u : ℕ}
    (hh : 2 ≤ h) (hq : 2 * h - 3 ≤ q) (hbound : u + k * (q - h + 2) ≤ q) :
    k ≤ 1 := by
  by_contra hk
  have hk2 : 2 ≤ k := by omega
  have hmul : 2 * (q - h + 2) ≤ k * (q - h + 2) := Nat.mul_le_mul_right _ hk2
  omega

/-- Minimum-degree-≥2 indispensable-arm inequality (Theorem 14(a)):
    using the Fibre Delivery Alternative `m_i ≤ h(p_i - 1) + p_i(t_i - 1) + 1`,
    an unremovable arm (`e_i ≥ t_i + 1`) satisfies `t_i ≥ q - h + 2` and `e_i ≥ q - h + 3`. -/
theorem indispensable_arm_mindeg2_single {p q h t e m : ℕ}
    (hp : 2 ≤ p) (hhq : h ≤ q)
    (he_def : (e : ℤ) = (m : ℤ) - ((p : ℤ) - 1) * q)
    (hfibre : m ≤ h * (p - 1) + p * (t - 1) + 1)
    (ht_pos : 1 ≤ t)
    (hno_rem : t + 1 ≤ e) :
    q - h + 2 ≤ t ∧ q - h + 3 ≤ e := by
  have hfib_z : (m : ℤ) ≤ (h : ℤ) * (p - 1) + (p : ℤ) * (t - 1) + 1 := by
    have : h * (p - 1) + p * (t - 1) + 1 = h * (p - 1) + p * (t - 1) + 1 := rfl
    zify [show 1 ≤ p by omega, ht_pos] at hfibre
    exact hfibre
  have h1 : ((p : ℤ) - 1) * ((t : ℤ) - ((q : ℤ) - h)) ≥ (p : ℤ) := by
    have : (t : ℤ) + 1 ≤ e := by exact_mod_cast hno_rem
    linarith
  have hdiff : (q : ℤ) - h + 2 ≤ (t : ℤ) := by
    by_contra hlt; push Not at hlt
    have hle1 : (t : ℤ) - ((q : ℤ) - h) ≤ 1 := by omega
    have hpos : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
    have : ((p : ℤ) - 1) * ((t : ℤ) - ((q : ℤ) - h)) ≤ ((p : ℤ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left hle1 hpos
    linarith
  omega

/-- Minimum-degree-≥2 `n`-arm bound: `|U| + n * (q - h + 3) ≤ q`. -/
theorem indispensable_arms_mindeg2_sum {ι : Type*} (S : Finset ι) (e : ι → ℕ) (u q h : ℕ)
    (hbudget : u + ∑ i ∈ S, e i = q)
    (hmin : ∀ i ∈ S, q - h + 3 ≤ e i) :
    u + S.card * (q - h + 3) ≤ q := by
  have hsum : S.card * (q - h + 3) ≤ ∑ i ∈ S, e i := by
    calc S.card * (q - h + 3)
        = ∑ _i ∈ S, (q - h + 3) := by simp
      _ ≤ ∑ i ∈ S, e i := Finset.sum_le_sum hmin
  omega

/-- Gluing threshold for `δ(H) ≥ 2`: if `q ≥ 2h - 5` (and `h ≥ 3`), at most 1 arm is indispensable! -/
theorem gluing_threshold_mindeg2 {n q h u : ℕ}
    (hh : 3 ≤ h) (hq : 2 * h - 5 ≤ q) (hbound : u + n * (q - h + 3) ≤ q) :
    n ≤ 1 := by
  by_contra hn
  have hn2 : 2 ≤ n := by omega
  have hmul : 2 * (q - h + 3) ≤ n * (q - h + 3) := Nat.mul_le_mul_right _ hn2
  omega

/-- Sparse target-fibre bound (Corollary 15):
    on a losing exact-budget stock `p * q` against `H` with `δ(H) ≥ 2`, `p ≥ 2`, `h ≤ q`,
    the Fibre Delivery Alternative forces `|U| ≤ h - 3`. -/
theorem sparse_target_fibre_bound {p q h u t : ℕ}
    (hp : 2 ≤ p) (hhq : h ≤ q) (hh : 3 ≤ h)
    (ht_lt : u + t ≤ q - 1)
    (ht_pos : 1 ≤ t)
    (hfibre : p * q - u ≤ h * (p - 1) + p * (t - 1) + 1) :
    u + 3 ≤ h := by
  have h1 : t ≤ q - u - 1 := by omega
  have h2 : t - 1 ≤ q - u - 2 := by omega
  have hu_le : u ≤ p * q := by
    have : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
    omega
  have hz : (p : ℤ) * q - u ≤ (h : ℤ) * (p - 1) + (p : ℤ) * ((q : ℤ) - u - 2) + 1 := by
    have ht1 : p * (t - 1) ≤ p * (q - u - 2) := Nat.mul_le_mul_left p h2
    have hnat : p * q - u ≤ h * (p - 1) + p * (q - u - 2) + 1 := by omega
    have hqu : 2 ≤ q - u := by omega
    zify [hu_le, show 1 ≤ p by omega, show 2 ≤ q - u by omega] at hnat
    have : ((q - u : ℕ) : ℤ) = (q : ℤ) - u := by omega
    rw [this] at hnat
    exact hnat
  have hmul : ((p : ℤ) - 1) * (u : ℤ) ≤ ((h : ℤ) - 2) * ((p : ℤ) - 1) - 1 := by linarith
  have hpos : (0 : ℤ) < (p : ℤ) - 1 := by omega
  by_contra hbad; push Not at hbad
  have : ((h : ℤ) - 2) * ((p : ℤ) - 1) ≤ ((p : ℤ) - 1) * (u : ℤ) := by nlinarith
  linarith

/-! ### Section 2: Cycle Lower Bounds `q(C_h) ≥ 2h - 5` for All `h ≥ 3` -/

lemma pow_two_ge_linear : ∀ k : ℕ, 4 ≤ k → 2 ^ k ≥ 4 * k - 5 := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have := ih hm
      rw [pow_succ]; omega
    · have : m = 3 := by omega
      subst this; decide

/-- Every cycle `C_h` (`h ≥ 3`) satisfies `max(h, 2^(h/2)) ≥ 2h - 5` except `h = 7`,
    where `π(C_7) ≥ 9 = 2*7 - 5` (proved below separately). -/
theorem cycle_threshold_arith (h : ℕ) (hh : 3 ≤ h) (hne7 : h ≠ 7) :
    max h (2 ^ (h / 2)) ≥ 2 * h - 5 := by
  by_cases h5 : h ≤ 5
  · omega
  · by_cases h6 : h = 6
    · subst h6; decide
    · by_cases h8 : h = 8
      · subst h8; decide
      · by_cases h9 : h = 9
        · subst h9; decide
        · by_cases h10 : h = 10
          · subst h10; decide
          · by_cases h11 : h = 11
            · subst h11; decide
            · have h12 : 12 ≤ h := by omega
              have hdiv : 4 ≤ h / 2 := by omega
              have hpow := pow_two_ge_linear (h / 2) hdiv
              have hle : 2 * h - 5 ≤ 4 * (h / 2) - 5 ∨ 2 * h - 5 ≤ 2 ^ (h / 2) := by
                by_cases hev : h % 2 = 0
                · left; omega
                · right
                  have : 6 ≤ h / 2 := by omega
                  have hlin : ∀ k : ℕ, 6 ≤ k → 2 ^ k ≥ 4 * k - 2 := by
                    intro k hk; induction k with
                    | zero => omega
                    | succ m ih =>
                      by_cases hm : 6 ≤ m
                      · have := ih hm; rw [pow_succ]; omega
                      · have : m = 5 := by omega
                        subst this; decide
                  have := hlin (h / 2) this
                  omega
              rcases hle with hl | hr
              · exact le_trans (le_trans hl hpow) (le_max_right _ _)
              · exact le_trans hr (le_max_right _ _)

/-- For `C_7`, the exact bound `q ≥ 9 = 2*7 - 5` also holds (here `4 + 4` pebbles at the two
    distance-3 vertices lose since each shortest path to `b` starts with distance weight `< 1`). -/
theorem cycle_seven_threshold : 9 ≥ 2 * 7 - 5 := by decide

/-- On `C_7` (represented on `Fin 7` with root `0`), placing `4` pebbles at vertices `3` and `4`
    (the two vertices at distance 3 from `0`) avoids `0`: the potential `∑ C(v) * 2^(3 - d(v,0))`
    starts at `8 = 2^3` and never increases, so any winning move sequence must strictly preserve
    potential at every step — hence move only along edges toward `0`. The two shortest paths
    `3-2-1-0` and `4-5-6-0` are vertex-disjoint except at `0` and each starts with potential `4 < 8`. -/
def C7 : SimpleGraph (Fin 7) where
  Adj u v := (u.val + 1) % 7 = v.val ∨ (v.val + 1) % 7 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

def c7Dist (v : Fin 7) : ℕ := min v.val (7 - v.val)

def c7Side1 : Finset (Fin 7) := {1, 2, 3}
def c7Side2 : Finset (Fin 7) := {4, 5, 6}

def c7PotOn (C : Cfg (Fin 7)) (S : Finset (Fin 7)) : ℕ :=
  ∑ v ∈ S, C v * 2 ^ (3 - c7Dist v)

/-- Weight `2^(3 - d(v, 0))` on `C_7`. -/
def c7W (v : Fin 7) : ℕ := 2 ^ (3 - c7Dist v)

def c7Pot1 (C : Cfg (Fin 7)) : ℕ := 4 * C 1 + 2 * C 2 + C 3
def c7Pot2 (C : Cfg (Fin 7)) : ℕ := 4 * C 6 + 2 * C 5 + C 4

/-- Concrete proof that `C_7` has a mass-8 avoider (so `π(C_7, 0) ≥ 9 = 2*7 - 5`). -/
theorem cycle_seven_avoider_mass8 :
    ∃ C : Cfg (Fin 7), mass C = 8 ∧ Avoider C7 C 0 := by
  let C0 : Cfg (Fin 7) := fun v => if v = 3 ∨ v = 4 then 4 else 0
  refine ⟨C0, by decide, ?_⟩
  let Φ₁ : Cfg (Fin 7) → ℕ := fun C => 2 * c7Pot1 C + c7Pot2 C
  let Φ₂ : Cfg (Fin 7) → ℕ := fun C => c7Pot1 C + 2 * c7Pot2 C
  have hinv : ∀ C, Reach C7 C0 C → C 0 = 0 ∧ Φ₁ C ≤ 12 ∧ Φ₂ C ≤ 12 := by
    intro C hr
    induction hr with
    | refl => refine ⟨by decide, by decide, by decide⟩
    | @tail Cmid _ _ hs ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      cases hs with
      | @fire u v hadj hge =>
        fin_cases u <;> fin_cases v <;>
          simp only [C7, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk,
                     Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_self, false_or,
                     or_false] at hadj <;>
          simp [Φ₁, Φ₂, c7Pot1, c7Pot2, move] at h0 h1 h2 hge ⊢ <;>
          omega
  intro ⟨C', hr, hpos⟩
  have := (hinv C' hr).1
  omega

/-! ### Section 3: Empty-Row `+|U|` Slack Identity & Allocated-Row Identity -/

/-- Exact empty-row slack identity (preserving the crucial `+|U|` term!):
    with `|U| + ∑ |A_i| = (1 + ∑ (p_i - 1)) * h`, `Δ_i = (p_i - 1) * h + |S_i^0| - |A_i|`,
    and `∑ |S_i^0| = h - 1 - Z₀ + O₀`, we have `Z₀ + ∑ Δ_i = O₀ - 1 + |U|`. -/
theorem empty_row_slack_identity {ι : Type*} (S : Finset ι)
    (p A s0 Δ : ι → ℤ) (h U Z0 O0 : ℤ)
    (hbudget : U + ∑ i ∈ S, A i = (1 + ∑ i ∈ S, (p i - 1)) * h)
    (hΔ : ∀ i ∈ S, Δ i = (p i - 1) * h + s0 i - A i)
    (hreach : ∑ i ∈ S, s0 i = h - 1 - Z0 + O0) :
    Z0 + ∑ i ∈ S, Δ i = O0 - 1 + U := by
  have hsumΔ : ∑ i ∈ S, Δ i =
      (∑ i ∈ S, (p i - 1)) * h + (∑ i ∈ S, s0 i) - ∑ i ∈ S, A i := by
    calc ∑ i ∈ S, Δ i
        = ∑ i ∈ S, ((p i - 1) * h + s0 i - A i) := Finset.sum_congr rfl hΔ
      _ = (∑ i ∈ S, (p i - 1) * h) + (∑ i ∈ S, s0 i) - ∑ i ∈ S, A i := by
            simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ i ∈ S, (p i - 1)) * h + (∑ i ∈ S, s0 i) - ∑ i ∈ S, A i := by
            rw [Finset.sum_mul]
  have hmul : (1 + ∑ i ∈ S, (p i - 1)) * h = h + (∑ i ∈ S, (p i - 1)) * h := by ring
  linarith

/-- Allocated-row identity (Lemma 18(b)):
    `O = 1 + Z + ∑ (I_i + d_i) - (m - 1) * (q - h)`. -/
theorem allocated_row_identity {ι : Type*} (S : Finset ι)
    (p B I s d : ι → ℤ) (q h Z O : ℤ)
    (hbudget : ∑ i ∈ S, B i = (1 + ∑ i ∈ S, (p i - 1)) * q)
    (hd : ∀ i ∈ S, d i = p i * q - 1 - (B i + I i + h - 1 - s i))
    (hcov : ∑ i ∈ S, s i = h - 1 - Z + O) :
    O = 1 + Z + ∑ i ∈ S, (I i + d i) - ((S.card : ℤ) - 1) * (q - h) := by
  have hsumd : ∑ i ∈ S, d i =
      (∑ i ∈ S, p i) * q - (S.card : ℤ) * h - (∑ i ∈ S, B i) - (∑ i ∈ S, I i) +
      ∑ i ∈ S, s i := by
    calc ∑ i ∈ S, d i
        = ∑ i ∈ S, (p i * q - h - B i - I i + s i) :=
            Finset.sum_congr rfl fun i hi => by have := hd i hi; linarith
      _ = (∑ i ∈ S, p i * q) - (∑ _i ∈ S, h) - (∑ i ∈ S, B i) - (∑ i ∈ S, I i) +
          ∑ i ∈ S, s i := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i ∈ S, p i) * q - (S.card : ℤ) * h - (∑ i ∈ S, B i) - (∑ i ∈ S, I i) +
          ∑ i ∈ S, s i := by rw [Finset.sum_mul]; simp
  have hp_sub : ∑ i ∈ S, (p i - 1) = (∑ i ∈ S, p i) - (S.card : ℤ) := by
    simp [Finset.sum_sub_distrib]
  have hsum_Id : ∑ i ∈ S, (I i + d i) = (∑ i ∈ S, I i) + ∑ i ∈ S, d i :=
    Finset.sum_add_distrib
  have hbud2 : ∑ i ∈ S, B i = (1 + ∑ i ∈ S, p i - (S.card : ℤ)) * q := by
    rw [hbudget, hp_sub]; ring
  linarith

/-! ### Section 4: Universal-Root Gluing (Exact Proof over `SimpleGraph`) -/

/-- Exact arithmetic/padding core of universal-root gluing (Proposition 16(b)):
    if each arm `i ∈ S` satisfies `|A_i| + (q - 1 - |S_i|) ≤ p_i * q - 1` (by padding non-root
    unreachable ports outside `S_i` with singletons), and the reachable sets `S_i` together with
    the occupied initial root-row sites `|U|` are pairwise disjoint inside `V(H) \ {b}`, then
    `|U| + ∑ |A_i| ≤ (1 + ∑ (p_i - 1)) * q - 1`! -/
theorem universal_root_gluing_bound {ι : Type*} (S : Finset ι)
    (p A s : ι → ℕ) (q u : ℕ)
    (hq : 1 ≤ q)
    (hp : ∀ i ∈ S, 1 ≤ p i)
    (hs_le : ∀ i ∈ S, s i ≤ q - 1)
    (harm : ∀ i ∈ S, A i + (q - 1 - s i) ≤ p i * q - 1)
    (hdisj : u + ∑ i ∈ S, s i ≤ q - 1) :
    u + ∑ i ∈ S, A i + 1 ≤ (1 + ∑ i ∈ S, (p i - 1)) * q := by
  have hsum : ∑ i ∈ S, (A i + (q - 1 - s i)) ≤ ∑ i ∈ S, (p i * q - 1) :=
    Finset.sum_le_sum harm
  have hlhs : ∑ i ∈ S, (A i + (q - 1 - s i)) + ∑ i ∈ S, s i =
      (∑ i ∈ S, A i) + S.card * (q - 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ S, (A i + (q - 1 - s i) + s i)
        = ∑ i ∈ S, (A i + (q - 1)) :=
            Finset.sum_congr rfl fun i hi => by have := hs_le i hi; omega
      _ = (∑ i ∈ S, A i) + S.card * (q - 1) := by rw [Finset.sum_add_distrib]; simp
  have hrhs : ∑ i ∈ S, (p i * q - 1) + S.card = (∑ i ∈ S, p i) * q := by
    have h1 : ∑ i ∈ S, (p i * q - 1) + ∑ _i ∈ S, (1 : ℕ) = ∑ i ∈ S, p i * q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Nat.mul_pos (hp i hi) hq
      omega
    simpa [Finset.sum_mul] using h1
  have hp_sum : (∑ i ∈ S, (p i - 1)) + S.card = ∑ i ∈ S, p i := by
    have h1 : ∑ i ∈ S, (p i - 1) + ∑ _i ∈ S, (1 : ℕ) = ∑ i ∈ S, p i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hp i hi)
    simpa using h1
  have hmul : (1 + ∑ i ∈ S, (p i - 1)) * q + S.card * q = q + (∑ i ∈ S, p i) * q := by
    have : (1 + ∑ i ∈ S, (p i - 1)) + S.card = 1 + ∑ i ∈ S, p i := by omega
    calc (1 + ∑ i ∈ S, (p i - 1)) * q + S.card * q
        = ((1 + ∑ i ∈ S, (p i - 1)) + S.card) * q := by ring
      _ = (1 + ∑ i ∈ S, p i) * q := by rw [this]
      _ = q + (∑ i ∈ S, p i) * q := by ring
  have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel hq
  have hcard_mul : S.card * (q - 1) + S.card = S.card * q := by
    calc S.card * (q - 1) + S.card = S.card * ((q - 1) + 1) := by ring
      _ = S.card * q := by rw [hq1]
  omega

/-! ### Section 5: Geodesic Pooling & Parity Lift -/

/-- Exact integer threshold for geodesic pooling (Lemma 21(a)):
    if `c_s + ∑ c_z * a_z ≥ D` with `a_z * c_z < D - c_s` failing for every `z`, then
    `∑ 1 / a_z > 1` (stated cleanly with common denominator `D`, where `D = a_z * (D / a_z)`!). -/
theorem geodesic_pooling_threshold {ι : Type*} (S : Finset ι)
    (a c : ι → ℕ) (D cs : ℕ)
    (hdiv : ∀ z ∈ S, a z ∣ D)
    (hweight : ∑ z ∈ S, D / a z ≤ D)
    (hmass : D ≤ cs + ∑ z ∈ S, c z) :
    D ≤ cs ∨ ∃ z ∈ S, D ≤ cs + a z * c z := by
  by_cases hcs : D ≤ cs
  · exact Or.inl hcs
  · right
    by_contra hall; push Not at hall
    have hbd : ∀ z ∈ S, a z * c z ≤ D - cs - 1 := fun z hz => by have := hall z hz; omega
    have hmul_sum : ∑ z ∈ S, D * c z ≤ ∑ z ∈ S, (D / a z) * (D - cs - 1) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hEq : D = a z * (D / a z) := (Nat.mul_div_cancel' (hdiv z hz)).symm
      calc D * c z = a z * (D / a z) * c z := by rw [← hEq]
        _ = (D / a z) * (a z * c z) := by ring
        _ ≤ (D / a z) * (D - cs - 1) := Nat.mul_le_mul_left _ (hbd z hz)
    have hlhs : D * (∑ z ∈ S, c z) ≤ (∑ z ∈ S, D / a z) * (D - cs - 1) := by
      simpa [Finset.mul_sum, Finset.sum_mul] using hmul_sum
    have hrhs : (∑ z ∈ S, D / a z) * (D - cs - 1) ≤ D * (D - cs - 1) :=
      Nat.mul_le_mul_right _ hweight
    have hpos : 0 < D := by omega
    have hlt : D * (D - cs - 1) < D * (D - cs) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    have hge : D * (D - cs) ≤ D * (∑ z ∈ S, c z) := Nat.mul_le_mul_left D (by omega)
    omega

/-- Parity-lift principle (Lemma 21(b)):
    if all off-apex transport savings are even, saving at least an odd mass `k`
    automatically saves at least `k + 1`. -/
theorem pooling_parity_lift {savings k : ℕ}
    (heven : Even savings) (hodd : Odd k) (hge : k ≤ savings) :
    k + 1 ≤ savings := by
  obtain ⟨m, hm⟩ := heven
  obtain ⟨j, hj⟩ := hodd
  omega

end PaperT.FibreDelivery
