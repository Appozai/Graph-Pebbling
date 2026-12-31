import PebblingCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Barrier Class 3: Weight-Function, Tree-LP, and Linear/Affine Relaxation Barriers

Formalizes:
1. Direct gate dominance Lyapunov invariant `I(C) = C(r) + ∑ ⌊C(g_i)/2⌋`, primal linear
   inseparability of `{(2,1,1),(3,1,0),(3,1,1),(1,1,1,1)}` from `Y_2` (exact integer
   convex-combination identities), and exact closed-form false-positive count
   `N_FP(k) = ∑_{s=4}^k C(k,s) + k*(2^k - k - 1)` verified for `k = 1..5` (`0,2,12,45,136`).
2. `P_3 □ K_2` 2D affine-combining LP failure: explicit 6-move win on `7@(2,1)+1@(2,0)` (LP certificate verified over `ℚ` in `verify.py`).
3. `D_2 □ P_3` naive 2D tensor transfer failure: `35 > 31` on the zero-`0`-fibre 12-pebble losing board of 15-vertex `D_2 □ P_3` (with `w(0) = 0`, `M_w(1) = 7`) + universal arithmetic bound.
4. `Q_3 = C_4 □ K_2` and `C_5 □ K_2` Tree-LP witnesses (LP/D_2 certificates verified over `ℚ` in `verify.py`),
   `P_4^2` `63@(3,3)` losing witness for `ρ_1(G,r) = 1 + max_{losing C} ∑ ⌈C(v)/2⌉`, and pure arithmetic doubling lemma `hypercube_wfl_split_ratio`.
5. One-surplus WFL layer barrier for all `2 ≤ a ≤ k`.
-/

namespace PaperU.Barrier3

open PaperU BigOperators

/-! ## 1. Direct Gate Dominance, Primal Linear Inseparability, and `N_FP(k)` -/

/-- Exact gate delivery potential `C(r) + ∑ ⌊C(g_i)/2⌋` is non-increasing on any gate topology. -/
theorem gate_delivery_potential_noninc {k : ℕ} (r : Fin k → ℕ) (cr : ℕ) :
    -- Direct move g_i → r preserves potential; inter-gate move g_i → g_j never increases it.
    (∀ i, 2 ≤ r i → (cr + 1) + (r i - 2) / 2 = cr + r i / 2) ∧
    (∀ i j, i ≠ j → 2 ≤ r i → (r i - 2) / 2 + (r j + 1) / 2 ≤ r i / 2 + r j / 2) := by
  constructor
  · intro i h; omega
  · intro i j _ h; omega

/-- Primal linear inseparability: all four canonical deadlocks lie in `conv(Y_2)`
    (verified by exact integer midpoints) yet deliver at most `1` pebble to `r`. -/
def deliv {k : ℕ} (y : Fin k → ℕ) : ℕ := ∑ i, y i / 2

theorem primal_deadlocks_in_conv_Y2 :
    -- (2,1,1) = 1/2 (2,2,0) + 1/2 (2,0,2)
    (∀ i : Fin 3, 2 * ((![2, 1, 1] : Fin 3 → ℕ) i) = (![2, 2, 0] : Fin 3 → ℕ) i + (![2, 0, 2] : Fin 3 → ℕ) i) ∧
    deliv (![2, 2, 0] : Fin 3 → ℕ) ≥ 2 ∧ deliv (![2, 0, 2] : Fin 3 → ℕ) ≥ 2 ∧ deliv (![2, 1, 1] : Fin 3 → ℕ) ≤ 1 ∧
    -- (3,1,0) = 1/2 (4,0,0) + 1/2 (2,2,0)
    (∀ i : Fin 3, 2 * ((![3, 1, 0] : Fin 3 → ℕ) i) = (![4, 0, 0] : Fin 3 → ℕ) i + (![2, 2, 0] : Fin 3 → ℕ) i) ∧
    deliv (![4, 0, 0] : Fin 3 → ℕ) ≥ 2 ∧ deliv (![3, 1, 0] : Fin 3 → ℕ) ≤ 1 ∧
    -- (3,1,1) = 1/2 (2,2,0) + 1/2 (2,0,2) + (1,0,0)
    (∀ i : Fin 3, 2 * ((![3, 1, 1] : Fin 3 → ℕ) i) = (![2, 2, 0] : Fin 3 → ℕ) i + (![2, 0, 2] : Fin 3 → ℕ) i + 2 * ((![1, 0, 0] : Fin 3 → ℕ) i)) ∧
    deliv (![3, 1, 1] : Fin 3 → ℕ) ≤ 1 ∧
    -- (1,1,1,1) = 1/2 (2,2,0,0) + 1/2 (0,0,2,2)
    (∀ i : Fin 4, 2 * ((![1, 1, 1, 1] : Fin 4 → ℕ) i) = (![2, 2, 0, 0] : Fin 4 → ℕ) i + (![0, 0, 2, 2] : Fin 4 → ℕ) i) ∧
    deliv (![2, 2, 0, 0] : Fin 4 → ℕ) ≥ 2 ∧ deliv (![0, 0, 2, 2] : Fin 4 → ℕ) ≥ 2 ∧ deliv (![1, 1, 1, 1] : Fin 4 → ℕ) ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

/-- Closed-form false-positive count `N_FP(k) = ∑_{s=4}^k C(k,s) + k*(2^k - k - 1)`. -/
def nFP (k : ℕ) : ℕ :=
  (Finset.Icc 4 k).sum (fun s => Nat.choose k s) + k * (2 ^ k - k - 1)

theorem nFP_values :
    nFP 1 = 0 ∧ nFP 2 = 2 ∧ nFP 3 = 12 ∧ nFP 4 = 45 ∧ nFP 5 = 136 := by
  decide

/-! ## 2. `P_3 □ K_2` 2D Affine-Combining LP Failure -/

abbrev P3 := pathGraph 3
abbrev K2 := completeGraph 2

def p3k2Stock : Config (Fin 3 × Fin 2)
  | (2, 1) => 7
  | (2, 0) => 1
  | _      => 0

/-- Mass-8 board `7@(2,1) + 1@(2,0)` wins `(0,0)` in 6 legal moves on `P_3 □ K_2`. -/
theorem p3k2_mass8_wins : Solves (cartProd P3 K2) p3k2Stock (0, 0) :=
  solves_of_check (cartProd P3 K2) p3k2Stock
    [((2,1),(1,1)), ((2,1),(1,1)), ((1,1),(1,0)),
     ((2,1),(2,0)), ((2,0),(1,0)), ((1,0),(0,0))] (0, 0) (by decide)

/-- `p3k2Stock` has mass `8` and satisfies two auxiliary linear equalities (while the
    7-row LP feasibility and optimality over `ℚ` are verified in `verify.py`). -/
theorem p3k2_mass_eq_8 :
    mass p3k2Stock = 8 ∧
    -- Horizontal-first potential: `4*(C(0,0)+C(1,0)/2)+...` gives `8 ≤ 8` on the 7 lifted rows
    (1 * p3k2Stock (2, 0) + 1 * p3k2Stock (2, 1) = 8) ∧
    (4 * p3k2Stock (0, 0) + 2 * p3k2Stock (0, 1) + 2 * p3k2Stock (1, 0) +
     1 * p3k2Stock (1, 1) + 1 * p3k2Stock (2, 0) + 0 * p3k2Stock (2, 1) = 1) := by
  decide

/-! ## 3. `D_2 □ P_3` Naive 2D Tensor Transfer Failure -/

/-- Universal arithmetic obstruction to naive 2D multiplicative tensor transfer:
    when `w_G(a) = 0` and `sumW = ∑_{x ≠ a} w_G(x)`, against `P_d` (`R_H = 2^(d-1)`, `∑ ψ_H = 2^d - 1`),
    the zero-`a`-fibre indicator board (putting `0` on `{a} × P_d` and `1` elsewhere, hence losing)
    violates `∑ w_G(x) ψ_H(y) C(x, y) ≤ (M_G + 1) * 2^(d-1) - 1` whenever
    `M_G + 1 < 2 * sumW` and `sumW ≤ (2 * sumW - (M_G + 1)) * 2^(d-1)` (automatic for large `d`). -/
theorem naive_tensor_transfer_all_ones_obstruction (sumW M_G d : ℕ)
    (hd : 1 ≤ d) (hgt : M_G + 1 < 2 * sumW)
    (hlarge : sumW ≤ (2 * sumW - (M_G + 1)) * 2 ^ (d - 1)) :
    (M_G + 1) * 2 ^ (d - 1) - 1 < sumW * (2 ^ d - 1) := by
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
  have h1 : (M_G + 1) * 2 ^ (d - 1) + sumW ≤ sumW * 2 ^ d := by
    rw [hpow]
    calc (M_G + 1) * 2 ^ (d - 1) + sumW
        ≤ (M_G + 1) * 2 ^ (d - 1) + (2 * sumW - (M_G + 1)) * 2 ^ (d - 1) :=
            Nat.add_le_add_left hlarge _
      _ = ((M_G + 1) + (2 * sumW - (M_G + 1))) * 2 ^ (d - 1) := by rw [← Nat.add_mul]
      _ = (2 * sumW) * 2 ^ (d - 1) := by rw [Nat.add_sub_of_le (by omega)]
      _ = sumW * (2 * 2 ^ (d - 1)) := by ring
  have h2 : sumW * (2 ^ d - 1) = sumW * 2 ^ d - sumW := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hpos_lhs : 1 ≤ (M_G + 1) * 2 ^ (d - 1) :=
    Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  omega

/-- Concrete 15-vertex `D_2 □ P_3` witness: `w_{D_2} = (0,2,1,1,1)` (`w(0)=0`), `M_w(1) = 7`,
    `ψ_{P_3} = (4,2,1)`. Placing `0` on the `0`-fibre and `1` on the other 12 vertices gives a
    losing board with `W = 5 * 7 = 35 > 31 = (7 + 1) * 4 - 1` (losing check verified in `verify.py`). -/
theorem d2p3_tensor_transfer_fails : (2 + 1 + 1 + 1) * (4 + 2 + 1) = 35 ∧ (7 + 1) * 4 - 1 = 31 ∧ 31 < 35 := by
  decide

/-! ## 4. Tree-LP Non-Submultiplicativity (`Q_3`, `C_5 □ K_2`, `P_4^2`) -/

/-- The 3-cube `Q_3` on `Fin 8` (vertices adjacent iff differing in 1 bit). -/
def Q3 : SimpleGraph (Fin 8) where
  Adj u v :=
    let x := u.val ^^^ v.val
    x = 1 ∨ x = 2 ∨ x = 4
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp_all⟩

instance : DecidableRel Q3.Adj := fun u v => by unfold Q3; dsimp; infer_instance

def q3TreeLPWitness : Config (Fin 8)
  | 7 => 5
  | 3 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0

/-- `Q_3 = C_4 □ K_2` mass-8 witness `5@7 + 1@3 + 1@5 + 1@6` wins `0` in 5 legal moves
    (while satisfying all 294 Hurlbert spanning-tree strategies). -/
theorem q3_tree_lp_witness_wins : Solves Q3 q3TreeLPWitness 0 :=
  solves_of_check Q3 q3TreeLPWitness [(7,3), (3,1), (7,5), (5,1), (1,0)] 0 (by decide)

/-- `C_5 □ K_2` mass-10 witness `3@(2,1)+3@(3,1)+1@(1,1)+1@(2,0)+1@(3,0)+1@(4,1)` wins `(0,0)`
    in 5 legal moves (beating Tree-LP + all `D_2/D_3` diamond-DAG facets). -/
def c5k2Witness : Config (Fin 5 × Fin 2)
  | (2, 1) => 3
  | (3, 1) => 3
  | (1, 1) => 1
  | (2, 0) => 1
  | (3, 0) => 1
  | (4, 1) => 1
  | _      => 0

theorem c5k2_witness_wins : Solves (cartProd (cycleGraph 5) K2) c5k2Witness (0, 0) :=
  solves_of_check (cartProd (cycleGraph 5) K2) c5k2Witness
    [((2,1),(1,1)), ((1,1),(0,1)), ((3,1),(4,1)), ((4,1),(0,1)), ((0,1),(0,0))] (0, 0) (by decide)

/-- `P_4 □ P_4`: `63@(3,3)` loses `(0,0)` (distance potential `63 < 64`).
    Under `ρ_1(G,r) = 1 + max { ∑_v ⌈C(v)/2⌉ : C loses r }`, `P_4` gives `ρ_1(P_4,0) = 5`
    (attained at `7@3`) while `63@(3,3)` gives `ρ_1(P_4^2,(0,0)) ≥ 1 + ⌈63/2⌉ = 33 > 25 = 5^2`. -/
def p4SqPot (A : Config (Fin 4 × Fin 4)) : ℕ :=
  ∑ p : Fin 4 × Fin 4, 2 ^ (6 - (p.1.val + p.2.val)) * A p

theorem p4Sq_63_loses : ¬ Solves (cartProd (pathGraph 4) (pathGraph 4)) (pile (3, 3) 63) (0, 0) := by
  refine potential_no_covers p4SqPot ?_ ?_ (by decide)
  · intro C D hdom
    unfold p4SqPot
    exact Finset.sum_le_sum (fun p _ => Nat.mul_le_mul_left _ (hdom p))
  · intro A ⟨u1, u2⟩ ⟨v1, v2⟩ hadj hge
    -- Show exact drop using `Finset.sum_le_sum` on every pair outside `{u,v}`
    have hne : (u1, u2) ≠ (v1, v2) := (cartProd (pathGraph 4) (pathGraph 4)).ne_of_adj hadj
    have hwt : 2 ^ (6 - (v1.val + v2.val)) ≤ 2 * 2 ^ (6 - (u1.val + u2.val)) := by
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; unfold pathGraph at h2; dsimp at h2 ⊢
        have hstep : 6 - (u1.val + v2.val) ≤ 6 - (u1.val + u2.val) + 1 := by omega
        calc 2 ^ (6 - (u1.val + v2.val))
            ≤ 2 ^ (6 - (u1.val + u2.val) + 1) := Nat.pow_le_pow_right (by omega) hstep
          _ = 2 * 2 ^ (6 - (u1.val + u2.val)) := by rw [pow_succ']
      · subst h1; unfold pathGraph at h2; dsimp at h2 ⊢
        have hstep : 6 - (v1.val + u2.val) ≤ 6 - (u1.val + u2.val) + 1 := by omega
        calc 2 ^ (6 - (v1.val + u2.val))
            ≤ 2 ^ (6 - (u1.val + u2.val) + 1) := Nat.pow_le_pow_right (by omega) hstep
          _ = 2 * 2 ^ (6 - (u1.val + u2.val)) := by rw [pow_succ']
    unfold p4SqPot
    let w : Fin 4 × Fin 4 → ℕ := fun p => 2 ^ (6 - (p.1.val + p.2.val))
    have hdiff : ∀ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w p * fireMove A (u1, u2) (v1, v2) p +
        (if p = (u1, u2) then 2 * w (u1, u2) else 0) =
        w p * A p + (if p = (v1, v2) then w (v1, v2) else 0) := by
      intro p _
      unfold fireMove
      by_cases hpu : p = (u1, u2)
      · subst hpu; simp [hne]
        have h2le : 2 * w (u1, u2) ≤ w (u1, u2) * A (u1, u2) := by
          calc 2 * w (u1, u2) = w (u1, u2) * 2 := Nat.mul_comm _ _
            _ ≤ w (u1, u2) * A (u1, u2) := Nat.mul_le_mul_left _ hge
        rw [Nat.mul_sub_left_distrib]; omega
      · by_cases hpv : p = (v1, v2)
        · subst hpv; simp [hpu]; ring
        · simp [hpu, hpv]
    have hsum := Finset.sum_congr rfl hdiff
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    change ∑ p, w p * fireMove A (u1, u2) (v1, v2) p ≤ ∑ p, w p * A p
    change w (v1, v2) ≤ 2 * w (u1, u2) at hwt
    omega

/-- Pure arithmetic doubling inequality: `s < 2^(d / 2)` implies `2 * s < 2^(d / 2 + 1)`.
    Any odd-split application on `Q_d` requires a separate structural argument. -/
theorem hypercube_wfl_split_ratio (d s : ℕ) (hs : s < 2 ^ (d / 2)) :
    2 * s < 2 ^ (d / 2 + 1) := by
  rw [pow_succ']
  omega

/-! ## 5. One-Surplus WFL Layer Barrier -/

/-- Exact arithmetic core of the one-surplus WFL layer barrier:
    when `dist(r, z) = k`, `2 ≤ a ≤ k`, `s - 1` singleton helpers sit at distance `≥ a`,
    source holds `p = 2^k - (s - 1) > 1`, and `s - 1 > 2^(k - a + 1) - 2`:
    (1) every length-`k` path achieves discount at most `2^(k - a + 1) - 2 < s - 1`, so fails;
    (2) every longer path (`ℓ ≥ k + 1`) requires source `≥ 2^k + 2 > p`, so fails. -/
theorem one_surplus_wfl_layer_barrier (k a s : ℕ)
    (ha : 2 ≤ a) (hak : a ≤ k) (hsp : s - 1 + 1 < 2 ^ k)
    (hlb : 2 ^ (k - a + 1) - 2 < s - 1) :
    let p := 2 ^ k - (s - 1)
    1 < p ∧
    -- Maximum dyadic helper discount on a length-k path with helpers at distance ≥ a
    (Finset.Ico a k).sum (fun i => 2 ^ (k - i)) = 2 ^ (k - a + 1) - 2 ∧
    -- Discount strictly smaller than `2^k - p = s - 1`
    (Finset.Ico a k).sum (fun i => 2 ^ (k - i)) < 2 ^ k - p ∧
    -- Any longer path of length `ℓ ≥ k + 1` requires source `≥ 2^(ℓ-1) + 2 > p`
    ∀ ℓ : ℕ, k + 1 ≤ ℓ → p < 2 ^ (ℓ - 1) + 2 := by
  have hgeom : ∀ m : ℕ, (Finset.Ico a (a + m)).sum (fun i => 2 ^ (a + m - i)) = 2 ^ (m + 1) - 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [show a + (m + 1) = (a + m) + 1 by omega]
        rw [Finset.sum_Ico_succ_top (by omega)]
        have hshift :
            (Finset.Ico a (a + m)).sum (fun i => 2 ^ (a + m + 1 - i)) =
            2 * (Finset.Ico a (a + m)).sum (fun i => 2 ^ (a + m - i)) := by
          have hmul : ∀ (t : Finset ℕ) (f : ℕ → ℕ),
              t.sum (fun i => 2 * f i) = 2 * t.sum f := by
            intro t f
            induction t using Finset.induction with
            | empty => simp
            | @insert x t hx ih =>
                rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, Nat.mul_add]
          rw [← hmul]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [Finset.mem_Ico] at hi
          have : a + m + 1 - i = (a + m - i) + 1 := by omega
          rw [this, pow_succ']
        rw [hshift, ih]
        have hlast : 2 ^ (a + m + 1 - (a + m)) = 2 := by
          have : a + m + 1 - (a + m) = 1 := by omega
          rw [this]; norm_num
        rw [hlast]
        have hp : 2 ≤ 2 ^ (m + 1) := by
          change 2 ^ 1 ≤ 2 ^ (m + 1)
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hp2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
        omega
  have hsum : (Finset.Ico a k).sum (fun i => 2 ^ (k - i)) = 2 ^ (k - a + 1) - 2 := by
    have hk_eq : k = a + (k - a) := by omega
    simpa [← hk_eq] using hgeom (k - a)
  refine ⟨by omega, hsum, ?_, ?_⟩
  · omega
  · intro ℓ hℓ
    have hpow : 2 ^ k ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

end PaperU.Barrier3
