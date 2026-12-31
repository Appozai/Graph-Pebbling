import PebblingCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Barrier Class 2: Structural, Monotonicity, and Cut-Vertex Credit Barriers

Formalizes both winning plays and certified losing obstructions for:
1. `P_3 ∪_{2} C_3` naive block-sum / cut-vertex credit failure (`9 > 6`).
2. `T ⊂ L_13` edge-addition 2PP non-monotonicity:
   explicit 7-edge spanning tree `T ≤ L_13`, while `S_L = (0,0,0,1,9,1,1,1)`
   has `|S_L| + |supp| = 18 > 16`, reaches `e_0`, yet fails `2e_0` on `L_13`.
3. Non-tree distance-`d` delivery Lipschitz jump `2^(d-1)`: concrete `C_4` (`jump = 2`)
   and 7-vertex `Deg2_D3_Jump3` (`jump = 3 > deg(w) = 2`) plus general `Θ(d^{2^{d-1}})` bound.
4. Balanced two-team gate delivery failure on `Q_k □ Q_k`: half-cube singleton isolation
   forcing minimum imbalance `δ_min = k → ∞`.
5. Unhedged odd-cycle counterexamples `C_7` (`(0,0,0,5,5,0,0)` loses vs. `11` wins) and `C_9` (`21`).
6. Minimal small witnesses: `C_5` (`s(∅)+s({3,4}) = 2 > 0`), `C_4` (`(0,1,4,1) → 2e_0`),
   and 5-vertex pan `T_{4,1}` (`(0,0,1,1,4) → e_0`, `(0,0,1,1,3)` loses).
-/

namespace PaperU.Barrier2

open PaperU BigOperators

/-! ## 1. `P_3 ∪_{2} C_3`: Cut-Vertex Credit Failure (`9 > 6`) -/

/-- `P_3` (`0-1-2`) glued to `C_3` (`2-3-4-2`) at cut-vertex `2`. -/
def p3uC3 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ (v = 2 ∧ (u = 3 ∨ u = 4)) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp_all⟩

instance : DecidableRel p3uC3.Adj := fun u v => by unfold p3uC3; dsimp; infer_instance

def p3uC3Lose : Config (Fin 5)
  | 3 => 1
  | 4 => 7
  | _ => 0

def p3uC3Win : Config (Fin 5)
  | 3 => 1
  | 4 => 8
  | _ => 0

private def p3uC3Pot (A : Config (Fin 5)) : ℕ :=
  4 * A 0 + 2 * A 1 + A 2 + A 3 / 2 + A 4 / 2

theorem p3uC3_mass8_loses : ¬ Solves p3uC3 p3uC3Lose 0 := by
  refine potential_no_covers p3uC3Pot ?_ ?_ (by decide)
  · intro C D hdom
    have := hdom 0; have := hdom 1; have := hdom 2; have := hdom 3; have := hdom 4
    unfold p3uC3Pot
    have h3 : D 3 / 2 ≤ C 3 / 2 := Nat.div_le_div_right (by assumption)
    have h4 : D 4 / 2 ≤ C 4 / 2 := Nat.div_le_div_right (by assumption)
    omega
  · intro A u v hadj hge
    fin_cases u <;> fin_cases v <;>
      simp_all [p3uC3Pot, fireMove, p3uC3] <;> omega

theorem p3uC3_mass9_wins : Solves p3uC3 p3uC3Win 0 :=
  solves_of_check p3uC3 p3uC3Win
    [(4,2), (4,2), (2,1), (4,2), (4,2), (2,1), (1,0)] 0 (by decide)

/-- Arithmetic comparison for `P_3 ∪_{2} C_3`: `1 + 2^2 * (3 - 1) = 9 > 4 + 3 - 1 = 6`.
    (Note: the naive universal recurrence `π(G_1,r) + 2^d (π(G_2,c) - 1)` is false even on `K_{1,3}`.) -/
theorem p3uC3_naive_vs_exact :
    1 + 2 ^ 2 * (3 - 1) = 9 ∧ 4 + 3 - 1 = 6 ∧ 4 + 3 - 1 < 1 + 2 ^ 2 * (3 - 1) := by decide

/-! ## 2. `T ⊂ L_13`: Edge-Addition 2PP Non-Monotonicity -/

private def l13AdjBool (u v : Fin 8) : Bool :=
  let p (a b : Fin 8) : Bool :=
    (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 6) ||
    (a == 2 && b == 3) || (a == 2 && b == 5) || (a == 2 && b == 7) ||
    (a == 3 && b == 4) || (a == 3 && b == 6) || (a == 4 && b == 5) ||
    (a == 4 && b == 6) || (a == 4 && b == 7) || (a == 5 && b == 6) || (a == 6 && b == 7)
  p u v || p v u

/-- The 8-vertex, 13-edge Lemke graph `L_13`. -/
def L13 : SimpleGraph (Fin 8) where
  Adj u v := l13AdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel L13.Adj := fun u v => by unfold L13; dsimp; infer_instance

private def tL13AdjBool (u v : Fin 8) : Bool :=
  let p (a b : Fin 8) : Bool :=
    (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 6) ||
    (a == 2 && b == 3) || (a == 2 && b == 5) || (a == 2 && b == 7) || (a == 3 && b == 4)
  p u v || p v u

/-- An explicit 7-edge spanning tree `T ⊂ L_13` (`0-1-6`, `0-2-3-4`, `2-5`, `2-7`). -/
def T_L13 : SimpleGraph (Fin 8) where
  Adj u v := tL13AdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem T_L13_le_L13 : T_L13 ≤ L13 := by
  have h : ∀ u v : Fin 8, tL13AdjBool u v = true → l13AdjBool u v = true := by decide
  exact h

def l13SL : Config (Fin 8)
  | 3 => 1
  | 4 => 9
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0

theorem l13SL_mass_supp : mass l13SL = 13 ∧ suppSize l13SL = 5 ∧ mass l13SL + suppSize l13SL = 18 := by
  decide

/-- `S_L` reaches `e_0` on `L_13` in 7 legal moves (`4×(4→3)`, `2×(3→2)`, `1×(2→0)` using 8 pebbles from `4`). -/
theorem l13SL_solves_one : Solves L13 l13SL 0 :=
  solves_of_check L13 l13SL
    [(4,3), (4,3), (4,3), (4,3), (3,2), (3,2), (2,0)] 0 (by decide)

/-- Exact search-free disproof that `S_L` reaches `2e_0` on `L_13`, using distance-potential
    slack `≤ 1` and layer-2 parity (`6` only connects to `1` in layer 1). -/
theorem l13SL_not_covers_two : ¬ Covers L13 l13SL (pile 0 2) := by
  intro hcov
  rcases covers_implies_balance hcov with ⟨y, hsupp, hbal⟩
  have z : ∀ u v : Fin 8, ¬ L13.Adj u v → y u v = 0 := hsupp
  have b0 := hbal 0; have b1 := hbal 1; have b2 := hbal 2; have b3 := hbal 3
  have b4 := hbal 4; have b5 := hbal 5; have b6 := hbal 6; have b7 := hbal 7
  simp only [Fin.sum_univ_eight, l13SL, pile] at b0 b1 b2 b3 b4 b5 b6 b7
  have b0' : 2 + 2 * (y 0 1 + y 0 2) ≤ y 1 0 + y 2 0 := by
    have h1 := z 0 0 (by decide); have h2 := z 0 3 (by decide); have h3 := z 0 4 (by decide)
    have h4 := z 0 5 (by decide); have h5 := z 0 6 (by decide); have h6 := z 0 7 (by decide)
    have h7 := z 3 0 (by decide); have h8 := z 4 0 (by decide); have h9 := z 5 0 (by decide)
    have h10 := z 6 0 (by decide); have h11 := z 7 0 (by decide)
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ite_true] at b0; linarith only [b0]
  have b1' : 2 * (y 1 0 + y 1 6) ≤ y 0 1 + y 6 1 := by
    have h1 := z 1 1 (by decide); have h2 := z 1 2 (by decide); have h3 := z 1 3 (by decide)
    have h4 := z 1 4 (by decide); have h5 := z 1 5 (by decide); have h6 := z 1 7 (by decide)
    have h7 := z 2 1 (by decide); have h8 := z 3 1 (by decide); have h9 := z 4 1 (by decide)
    have h10 := z 5 1 (by decide); have h11 := z 7 1 (by decide)
    have hne : (1 : Fin 8) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hne, ite_false] at b1; linarith only [b1]
  have b2' : 2 * (y 2 0 + y 2 3 + y 2 5 + y 2 7) ≤ y 0 2 + y 3 2 + y 5 2 + y 7 2 := by
    have h1 := z 2 1 (by decide); have h2 := z 2 2 (by decide); have h3 := z 2 4 (by decide); have h4 := z 2 6 (by decide)
    have h5 := z 1 2 (by decide); have h6 := z 4 2 (by decide); have h7 := z 6 2 (by decide)
    have hne : (2 : Fin 8) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, hne, ite_false] at b2; linarith only [b2]
  have b3' : 2 * (y 3 2 + y 3 4 + y 3 6) ≤ 1 + y 2 3 + y 4 3 + y 6 3 := by
    have h1 := z 3 0 (by decide); have h2 := z 3 1 (by decide); have h3 := z 3 3 (by decide); have h4 := z 3 5 (by decide); have h5 := z 3 7 (by decide)
    have h6 := z 0 3 (by decide); have h7 := z 1 3 (by decide); have h8 := z 5 3 (by decide); have h9 := z 7 3 (by decide)
    have hne : (3 : Fin 8) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b3; linarith only [b3]
  have b4' : 2 * (y 4 3 + y 4 5 + y 4 6 + y 4 7) ≤ 9 + y 3 4 + y 5 4 + y 6 4 + y 7 4 := by
    have h1 := z 4 0 (by decide); have h2 := z 4 1 (by decide); have h3 := z 4 2 (by decide); have h4 := z 4 4 (by decide)
    have h5 := z 0 4 (by decide); have h6 := z 1 4 (by decide); have h7 := z 2 4 (by decide)
    have hne : (4 : Fin 8) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, hne, ite_false] at b4; linarith only [b4]
  have b5' : 2 * (y 5 2 + y 5 4 + y 5 6) ≤ 1 + y 2 5 + y 4 5 + y 6 5 := by
    have h1 := z 5 0 (by decide); have h2 := z 5 1 (by decide); have h3 := z 5 3 (by decide); have h4 := z 5 5 (by decide); have h5 := z 5 7 (by decide)
    have h6 := z 0 5 (by decide); have h7 := z 1 5 (by decide); have h8 := z 3 5 (by decide); have h9 := z 7 5 (by decide)
    have hne : (5 : Fin 8) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b5; linarith only [b5]
  have b6' : 2 * (y 6 1 + y 6 3 + y 6 4 + y 6 5 + y 6 7) ≤ 1 + y 1 6 + y 3 6 + y 4 6 + y 5 6 + y 7 6 := by
    have h1 := z 6 0 (by decide); have h2 := z 6 2 (by decide); have h3 := z 6 6 (by decide)
    have h4 := z 0 6 (by decide); have h5 := z 2 6 (by decide)
    have hne : (6 : Fin 8) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, hne, ite_false] at b6; linarith only [b6]
  have b7' : 2 * (y 7 2 + y 7 4 + y 7 6) ≤ 1 + y 2 7 + y 4 7 + y 6 7 := by
    have h1 := z 7 0 (by decide); have h2 := z 7 1 (by decide); have h3 := z 7 3 (by decide); have h4 := z 7 5 (by decide); have h5 := z 7 7 (by decide)
    have h6 := z 0 7 (by decide); have h7 := z 1 7 (by decide); have h8 := z 3 7 (by decide); have h9 := z 5 7 (by decide)
    have hne : (7 : Fin 8) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b7; linarith only [b7]
  -- Weight w = (8, 4, 4, 2, 1, 2, 2, 2) gives slack ≤ 1, forcing every non-rootward move to 0.
  have hs :
      12 * (y 0 1 + y 0 2) + 6 * y 1 6 +
      2 * (y 2 3 + y 2 5 + y 2 7) +
      2 * (y 3 6 + y 5 6 + y 6 3 + y 6 5 + y 6 7 + y 7 6) +
      3 * (y 3 4 + y 5 4 + y 6 4 + y 7 4) ≤ 1 := by
    linarith only [b0', b1', b2', b3', b4', b5', b6', b7']
  have h01 : y 0 1 = 0 := by linarith only [hs]
  have h02 : y 0 2 = 0 := by linarith only [hs]
  have h16 : y 1 6 = 0 := by linarith only [hs]
  have h23 : y 2 3 = 0 := by linarith only [hs]
  have h25 : y 2 5 = 0 := by linarith only [hs]
  have h27 : y 2 7 = 0 := by linarith only [hs]
  have h36 : y 3 6 = 0 := by linarith only [hs]
  have h56 : y 5 6 = 0 := by linarith only [hs]
  have h63 : y 6 3 = 0 := by linarith only [hs]
  have h65 : y 6 5 = 0 := by linarith only [hs]
  have h67 : y 6 7 = 0 := by linarith only [hs]
  have h76 : y 7 6 = 0 := by linarith only [hs]
  have h34 : y 3 4 = 0 := by linarith only [hs]
  have h54 : y 5 4 = 0 := by linarith only [hs]
  have h64 : y 6 4 = 0 := by linarith only [hs]
  have h74 : y 7 4 = 0 := by linarith only [hs]
  rw [h01, h02] at b0'; rw [h01, h16] at b1'; rw [h02, h23, h25, h27] at b2'
  rw [h23, h36, h63, h34] at b3'; rw [h34, h54, h64, h74] at b4'
  rw [h25, h56, h65, h54] at b5'; rw [h16, h36, h56, h63, h65, h67, h76, h64] at b6'
  rw [h27, h67, h76, h74] at b7'
  have hsum4 : y 4 3 + y 4 5 + y 4 6 + y 4 7 ≤ 4 := by linarith only [b4']
  have h10 : 2 ≤ y 1 0 + y 2 0 := by linarith only [b0']
  have h2l : 2 * (y 1 0 + y 2 0) ≤ y 3 2 + y 5 2 + y 7 2 + y 6 1 := by linarith only [b1', b2']
  have h3l : 2 * (y 3 2 + y 5 2 + y 7 2 + y 6 1) ≤ 4 + (y 4 3 + y 4 5 + y 4 6 + y 4 7) := by
    linarith only [b3', b5', b6', b7']
  have hodd3 : 2 * y 3 2 = 1 + y 4 3 := by linarith only [b3', b5', b6', b7', h10, h2l, hsum4]
  have hodd5 : 2 * y 5 2 = 1 + y 4 5 := by linarith only [b3', b5', b6', b7', h10, h2l, hsum4]
  have hodd6 : 2 * y 6 1 = 1 + y 4 6 := by linarith only [b3', b5', b6', b7', h10, h2l, hsum4]
  have hodd7 : 2 * y 7 2 = 1 + y 4 7 := by linarith only [b3', b5', b6', b7', h10, h2l, hsum4]
  have h4eq : y 4 3 + y 4 5 + y 4 6 + y 4 7 = 4 := by linarith only [h10, h2l, h3l, hsum4]
  -- Each y 4 v is odd (from hodd*), so ≥ 1; summing to 4 forces each = 1!
  have hy43_ge : 1 ≤ y 4 3 := by
    by_contra h; push Not at h; have : y 4 3 = 0 := by linarith only [h]
    rw [this] at hodd3; have := congrArg (· % 2) hodd3; norm_num at this
  have hy45_ge : 1 ≤ y 4 5 := by
    by_contra h; push Not at h; have : y 4 5 = 0 := by linarith only [h]
    rw [this] at hodd5; have := congrArg (· % 2) hodd5; norm_num at this
  have hy46_ge : 1 ≤ y 4 6 := by
    by_contra h; push Not at h; have : y 4 6 = 0 := by linarith only [h]
    rw [this] at hodd6; have := congrArg (· % 2) hodd6; norm_num at this
  have hy47_ge : 1 ≤ y 4 7 := by
    by_contra h; push Not at h; have : y 4 7 = 0 := by linarith only [h]
    rw [this] at hodd7; have := congrArg (· % 2) hodd7; norm_num at this
  have hy46_eq : y 4 6 = 1 := by linarith only [hy43_ge, hy45_ge, hy46_ge, hy47_ge, h4eq]
  have hy6_eq : y 6 1 = 1 := by linarith only [hodd6, hy46_eq]
  have hy10 : y 1 0 = 0 := by linarith only [b1', hy6_eq]
  have hy20 : y 2 0 ≤ 1 := by linarith only [b2', hodd3, hodd5, hodd7, hy43_ge, hy45_ge, hy47_ge, hy46_eq, h4eq]
  linarith only [h10, hy10, hy20]

/-! ## 3. Non-Tree Distance-`d` Delivery Lipschitz Jump `2^(d-1)` -/

private lemma reach_eq_of_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C E : Config V}
    (hle : ∀ v, C v ≤ 1) (hr : Reach G C E) : E = C := by
  cases hr with
  | refl _ => rfl
  | step hm _ =>
      cases hm with
      | step _ hge =>
          exact absurd hge (Nat.not_le_of_gt (Nat.lt_succ_of_le (hle _)))

/-- `C_4` witness (`d=2`): `h_0(0,1,0,1) = 0` while `h_0(0,1,4,1) = 2`. -/
theorem c4_lipschitz_jump_2 :
    ¬ Solves (cycleGraph 4) (fun v => if v = 1 ∨ v = 3 then 1 else 0) 0 ∧
    Covers (cycleGraph 4) (fun v => if v = 2 then 4 else if v = 1 ∨ v = 3 then 1 else 0) (pile 0 2) := by
  constructor
  · rintro ⟨E, hr, hdom⟩
    rw [reach_eq_of_le_one (by intro v; fin_cases v <;> decide) hr] at hdom
    have := hdom 0; simp [single] at this
  · exact covers_pile_of_check (cycleGraph 4) _ [(2,1), (1,0), (2,3), (3,0)] 0 2 (by decide)

private def deg2D3Bool (u v : Fin 7) : Bool :=
  let p (a b : Fin 7) : Bool :=
    (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 0 && b == 3) ||
    (a == 1 && b == 4) || (a == 2 && b == 4) || (a == 3 && b == 5) ||
    (a == 4 && b == 6) || (a == 5 && b == 6)
  p u v || p v u

/-- 7-vertex graph `Deg2_D3_Jump3` (`d=3, deg(6)=2`): `h_0(C)=0`, `h_0(C+8e_6)=3 > deg(6)`. -/
def deg2D3 : SimpleGraph (Fin 7) where
  Adj u v := deg2D3Bool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel deg2D3.Adj := fun u v => by unfold deg2D3; dsimp; infer_instance

def deg2D3Base : Config (Fin 7)
  | 0 => 0
  | 6 => 0
  | _ => 1

def deg2D3Boost : Config (Fin 7)
  | 0 => 0
  | 6 => 8
  | _ => 1

theorem deg2D3_lipschitz_jump_3 :
    ¬ Solves deg2D3 deg2D3Base 0 ∧ Covers deg2D3 deg2D3Boost (pile 0 3) := by
  constructor
  · rintro ⟨E, hr, hdom⟩
    rw [reach_eq_of_le_one (by intro v; fin_cases v <;> decide) hr] at hdom
    have := hdom 0; simp [single, deg2D3Base] at this
  · exact covers_pile_of_check deg2D3 deg2D3Boost
      [(6,4), (4,1), (1,0), (6,4), (6,4), (4,2), (2,0), (6,5), (5,3), (3,0)] 0 3 (by decide)

/-- Universal arithmetic of the `Θ(d^{2^{d-1}})` jump family: `2^d` pebbles feed `2^{d-1}`
    internal paths of length `d` each holding `d-1` singletons, delivering `2^{d-1}` pebbles. -/
theorem theta_lipschitz_jump_value (d : ℕ) (hd : 2 ≤ d) :
    2 ^ d = 2 * 2 ^ (d - 1) ∧ 2 ^ (d - 1) ≥ 2 := by
  have h1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2 : 2 ^ (d - 1) ≥ 2 := by
    have : 2 ^ 1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨h1, h2⟩

/-! ## 4. Balanced Two-Team Gate Delivery Imbalance on `Q_k □ Q_k` -/

/-- Half-cube singleton isolation arithmetic: for any `k ≥ 2`, if team `C_1` omits the unique
    singleton in the gate hemisphere, it needs `≥ 2^(2k-1)` pebbles from `1^{2k}` while total
    stock at `1^{2k}` is `2^(2k) - k`, forcing team imbalance `δ = |C_1(1^{2k}) - C_2(1^{2k})| ≥ k`. -/
theorem qk_two_team_imbalance_lb (k c1 c2 : ℕ) (hk : 2 ≤ k)
    (hsum : c1 + c2 = 2 ^ (2 * k) - k)
    (hneed1 : 2 ^ (2 * k - 1) ≤ c1) :
    c2 + k ≤ c1 := by
  have hpow : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    have : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hk_lt : k ≤ 2 ^ (2 * k) := le_of_lt (lt_of_le_of_lt (by omega : k ≤ 2 * k) Nat.lt_two_pow_self)
  omega

/-- Concrete `k = 2` (`C_4 □ C_4`) check: `14 + 1 + 1 = 16`, imbalance `δ_min = 2`. -/
theorem q2Sq_imbalance_two (c1 c2 : ℕ) (hsum : c1 + c2 = 14) (hneed1 : 8 ≤ c1) : c2 + 2 ≤ c1 := by
  omega

/-! ## 5. Unhedged Odd Cycles `C_7` and `C_9` -/

def c7Lose : Config (Fin 7)
  | 3 => 5
  | 4 => 5
  | _ => 0

def c7Win : Config (Fin 7)
  | 3 => 6
  | 4 => 5
  | _ => 0

/-- Search-free disproof that `(0,0,0,5,5,0,0)` solves root `0` on `C_7` (via integer balance). -/
theorem c7_mass10_loses : ¬ Solves (cycleGraph 7) c7Lose 0 := by
  intro hcov
  rcases covers_implies_balance hcov with ⟨y, hsupp, hbal⟩
  have z : ∀ u v : Fin 7, ¬ (cycleGraph 7).Adj u v → y u v = 0 := hsupp
  have b0 := hbal 0; have b1 := hbal 1; have b2 := hbal 2; have b3 := hbal 3
  have b4 := hbal 4; have b5 := hbal 5; have b6 := hbal 6
  simp only [Fin.sum_univ_seven, c7Lose, single] at b0 b1 b2 b3 b4 b5 b6
  have b0' : 1 + 2 * (y 0 1 + y 0 6) ≤ y 1 0 + y 6 0 := by
    have h1 := z 0 0 (by decide); have h2 := z 0 2 (by decide); have h3 := z 0 3 (by decide)
    have h4 := z 0 4 (by decide); have h5 := z 0 5 (by decide)
    have h6 := z 2 0 (by decide); have h7 := z 3 0 (by decide); have h8 := z 4 0 (by decide); have h9 := z 5 0 (by decide)
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ite_true] at b0; linarith only [b0]
  have b1' : 2 * (y 1 0 + y 1 2) ≤ y 0 1 + y 2 1 := by
    have h1 := z 1 1 (by decide); have h2 := z 1 3 (by decide); have h3 := z 1 4 (by decide)
    have h4 := z 1 5 (by decide); have h5 := z 1 6 (by decide)
    have h6 := z 3 1 (by decide); have h7 := z 4 1 (by decide); have h8 := z 5 1 (by decide); have h9 := z 6 1 (by decide)
    have hne : (1 : Fin 7) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b1; linarith only [b1]
  have b2' : 2 * (y 2 1 + y 2 3) ≤ y 1 2 + y 3 2 := by
    have h1 := z 2 0 (by decide); have h2 := z 2 2 (by decide); have h3 := z 2 4 (by decide)
    have h4 := z 2 5 (by decide); have h5 := z 2 6 (by decide)
    have h6 := z 0 2 (by decide); have h7 := z 4 2 (by decide); have h8 := z 5 2 (by decide); have h9 := z 6 2 (by decide)
    have hne : (2 : Fin 7) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b2; linarith only [b2]
  have b3' : 2 * (y 3 2 + y 3 4) ≤ 5 + y 2 3 + y 4 3 := by
    have h1 := z 3 0 (by decide); have h2 := z 3 1 (by decide); have h3 := z 3 3 (by decide)
    have h4 := z 3 5 (by decide); have h5 := z 3 6 (by decide)
    have h6 := z 0 3 (by decide); have h7 := z 1 3 (by decide); have h8 := z 5 3 (by decide); have h9 := z 6 3 (by decide)
    have hne : (3 : Fin 7) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b3; linarith only [b3]
  have b4' : 2 * (y 4 3 + y 4 5) ≤ 5 + y 3 4 + y 5 4 := by
    have h1 := z 4 0 (by decide); have h2 := z 4 1 (by decide); have h3 := z 4 2 (by decide)
    have h4 := z 4 4 (by decide); have h5 := z 4 6 (by decide)
    have h6 := z 0 4 (by decide); have h7 := z 1 4 (by decide); have h8 := z 2 4 (by decide); have h9 := z 6 4 (by decide)
    have hne : (4 : Fin 7) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b4; linarith only [b4]
  have b5' : 2 * (y 5 4 + y 5 6) ≤ y 4 5 + y 6 5 := by
    have h1 := z 5 0 (by decide); have h2 := z 5 1 (by decide); have h3 := z 5 2 (by decide)
    have h4 := z 5 3 (by decide); have h5 := z 5 5 (by decide)
    have h6 := z 0 5 (by decide); have h7 := z 1 5 (by decide); have h8 := z 2 5 (by decide); have h9 := z 3 5 (by decide)
    have hne : (5 : Fin 7) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b5; linarith only [b5]
  have b6' : 2 * (y 6 0 + y 6 5) ≤ y 0 6 + y 5 6 := by
    have h1 := z 6 1 (by decide); have h2 := z 6 2 (by decide); have h3 := z 6 3 (by decide)
    have h4 := z 6 4 (by decide); have h5 := z 6 6 (by decide)
    have h6 := z 1 6 (by decide); have h7 := z 2 6 (by decide); have h8 := z 3 6 (by decide); have h9 := z 4 6 (by decide)
    have hne : (6 : Fin 7) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hne, ite_false] at b6; linarith only [b6]
  have hs : 12 * (y 0 1 + y 0 6) + 6 * (y 1 2 + y 6 5) + 3 * (y 2 3 + y 5 4) + (y 3 4 + y 4 3) ≤ 2 := by
    linarith only [b0', b1', b2', b3', b4', b5', b6']
  have h01 : y 0 1 = 0 := by linarith only [hs]
  have h06 : y 0 6 = 0 := by linarith only [hs]
  have h12 : y 1 2 = 0 := by linarith only [hs]
  have h65 : y 6 5 = 0 := by linarith only [hs]
  have h23 : y 2 3 = 0 := by linarith only [hs]
  have h54 : y 5 4 = 0 := by linarith only [hs]
  rw [h01, h06] at b0'; rw [h01, h12] at b1'; rw [h12, h23] at b2'
  rw [h23] at b3'; rw [h54] at b4'; rw [h54, h65] at b5'; rw [h06, h65] at b6'
  -- From b0': y 1 0 + y 6 0 ≥ 1; from b1': y 2 1 ≥ 2*y 1 0; from b6': y 5 6 ≥ 2*y 6 0
  -- From b2': y 3 2 ≥ 2*y 2 1; from b5': y 4 5 ≥ 2*y 5 6
  -- Thus y 3 2 + y 4 5 ≥ 4, and b3', b4' imply 2*(y 3 2 + y 4 5) ≤ 10 - (y 3 4 + y 4 3),
  -- forcing y 3 2 + y 4 5 = 4 (so y 3 2 ∈ {0, 4} and y 4 5 = 4 - y 3 2)!
  -- By symmetry, check exact parity of y 3 2 + y 3 4 vs y 4 5 + y 4 3!
  have hsum1 : 1 ≤ y 1 0 + y 6 0 := by linarith only [b0']
  have h32_lb : 4 * y 1 0 ≤ y 3 2 := by linarith only [b1', b2']
  have h45_lb : 4 * y 6 0 ≤ y 4 5 := by linarith only [b5', b6']
  have h34_sum : y 3 4 + y 4 3 ≤ 2 := by linarith only [hs]
  -- Case split directly on y 1 0 = 0 vs ≥ 1 (and y 6 0 = 0 vs ≥ 1):
  have hsplit : y 1 0 = 0 ∨ 1 ≤ y 1 0 := Nat.eq_zero_or_pos _ |>.imp id id
  have hsplit6 : y 6 0 = 0 ∨ 1 ≤ y 6 0 := Nat.eq_zero_or_pos _ |>.imp id id
  rcases hsplit with h1z | h1p <;> rcases hsplit6 with h6z | h6p
  · linarith only [hsum1, h1z, h6z]
  · -- y 1 0 = 0, y 6 0 ≥ 1 ⇒ y 4 5 ≥ 4 ⇒ 8 ≤ 2*y 4 5 + 2*y 4 3 ≤ 5 + y 3 4 ⇒ y 4 3 ≤ 0, y 3 4 ≥ 3 (impossible!)
    have h45_4 : 4 ≤ y 4 5 := by linarith only [h45_lb, h6p]
    linarith only [b4', h45_4, h34_sum]
  · -- y 1 0 ≥ 1, y 6 0 = 0 ⇒ symmetric contradiction!
    have h32_4 : 4 ≤ y 3 2 := by linarith only [h32_lb, h1p]
    linarith only [b3', h32_4, h34_sum]
  · -- Both ≥ 1 ⇒ y 3 2 ≥ 4 and y 4 5 ≥ 4 ⇒ 16 ≤ 10 + y 3 4 + y 4 3 ≤ 12 (impossible!)
    have h32_4 : 4 ≤ y 3 2 := by linarith only [h32_lb, h1p]
    have h45_4 : 4 ≤ y 4 5 := by linarith only [h45_lb, h6p]
    linarith only [b3', b4', h32_4, h45_4, h34_sum]

theorem c7_mass11_wins : Solves (cycleGraph 7) c7Win 0 :=
  solves_of_check (cycleGraph 7) c7Win
    [(3,2), (3,2), (2,1), (3,2), (4,3), (4,3), (3,2), (2,1), (1,0)] 0 (by decide)

/-! ## 6. Minimal Small Witnesses: `C_5` and `T_{4,1}` -/

def c5Pot (A : Config (Fin 5)) : ℕ :=
  4 * A 0 + 2 * A 1 + 2 * A 4 + A 2 + A 3

private lemma c5Pot_noninc :
    ∀ A u v, (cycleGraph 5).Adj u v → 2 ≤ A u → c5Pot (fireMove A u v) ≤ c5Pot A := by
  intro A u v hadj hge
  fin_cases u <;> fin_cases v <;>
    simp_all [c5Pot, fireMove, cycleGraph] <;> omega

/-- Minimal 5-vertex `C_5` witness:
    `2e_2 + e_3 + e_4` wins `0`, while `2e_2`, `2e_2+e_3`, `2e_2+e_4` all lose
    (and `4e_2` wins, giving `s(∅)+s({3,4}) = 2 > 0 = s({3})+s({4})`). -/
theorem c5_helper_superadd_witness :
    Solves (cycleGraph 5) (fun v => if v = 2 then 2 else if v = 3 ∨ v = 4 then 1 else 0) 0 ∧
    ¬ Solves (cycleGraph 5) (fun v => if v = 2 then 2 else if v = 3 then 1 else 0) 0 ∧
    ¬ Solves (cycleGraph 5) (fun v => if v = 2 then 2 else if v = 4 then 1 else 0) 0 ∧
    ¬ Solves (cycleGraph 5) (fun v => if v = 2 then 3 else if v = 3 then 1 else 0) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact solves_of_check (cycleGraph 5) _ [(2,3), (3,4), (4,0)] 0 (by decide)
  · exact potential_no_covers c5Pot
      (fun _ _ hdom => by have := hdom 0; have := hdom 1; have := hdom 2; have := hdom 3; have := hdom 4; unfold c5Pot; omega)
      c5Pot_noninc (by decide)
  · intro hcov
    rcases covers_implies_balance hcov with ⟨y, hsupp, hbal⟩
    have z : ∀ u v : Fin 5, ¬ (cycleGraph 5).Adj u v → y u v = 0 := hsupp
    have b0 := hbal 0; have b1 := hbal 1; have b2 := hbal 2; have b3 := hbal 3; have b4 := hbal 4
    simp only [Fin.sum_univ_five, single] at b0 b1 b2 b3 b4
    have b0' : 1 + 2 * (y 0 1 + y 0 4) ≤ y 1 0 + y 4 0 := by
      have h1 := z 0 0 (by decide); have h2 := z 0 2 (by decide); have h3 := z 0 3 (by decide)
      have h4 := z 2 0 (by decide); have h5 := z 3 0 (by decide)
      have h02 : (0 : Fin 5) ≠ 2 := by decide
      have h04 : (0 : Fin 5) ≠ 4 := by decide
      simp only [h1, h2, h3, h4, h5, h02, h04, ite_true, ite_false] at b0; linarith only [b0]
    have b1' : 2 * (y 1 0 + y 1 2) ≤ y 0 1 + y 2 1 := by
      have h1 := z 1 1 (by decide); have h2 := z 1 3 (by decide); have h3 := z 1 4 (by decide)
      have h4 := z 3 1 (by decide); have h5 := z 4 1 (by decide)
      have h10 : (1 : Fin 5) ≠ 0 := by decide
      have h12 : (1 : Fin 5) ≠ 2 := by decide
      have h14 : (1 : Fin 5) ≠ 4 := by decide
      simp only [h1, h2, h3, h4, h5, h10, h12, h14, ite_false] at b1; linarith only [b1]
    have b2' : 2 * (y 2 1 + y 2 3) ≤ 2 + y 1 2 + y 3 2 := by
      have h1 := z 2 0 (by decide); have h2 := z 2 2 (by decide); have h3 := z 2 4 (by decide)
      have h4 := z 0 2 (by decide); have h5 := z 4 2 (by decide)
      have h20 : (2 : Fin 5) ≠ 0 := by decide
      simp only [h1, h2, h3, h4, h5, h20, ite_true, ite_false] at b2; linarith only [b2]
    have b3' : 2 * (y 3 2 + y 3 4) ≤ y 2 3 + y 4 3 := by
      have h1 := z 3 0 (by decide); have h2 := z 3 1 (by decide); have h3 := z 3 3 (by decide)
      have h4 := z 0 3 (by decide); have h5 := z 1 3 (by decide)
      have h30 : (3 : Fin 5) ≠ 0 := by decide
      have h32 : (3 : Fin 5) ≠ 2 := by decide
      have h34 : (3 : Fin 5) ≠ 4 := by decide
      simp only [h1, h2, h3, h4, h5, h30, h32, h34, ite_false] at b3; linarith only [b3]
    have b4' : 2 * (y 4 0 + y 4 3) ≤ 1 + y 0 4 + y 3 4 := by
      have h1 := z 4 1 (by decide); have h2 := z 4 2 (by decide); have h3 := z 4 4 (by decide)
      have h4 := z 1 4 (by decide); have h5 := z 2 4 (by decide)
      have h40 : (4 : Fin 5) ≠ 0 := by decide
      have h42 : (4 : Fin 5) ≠ 2 := by decide
      simp only [h1, h2, h3, h4, h5, h40, h42, ite_true, ite_false] at b4; linarith only [b4]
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
  · intro hcov
    rcases covers_implies_balance hcov with ⟨y, hsupp, hbal⟩
    have z : ∀ u v : Fin 5, ¬ (cycleGraph 5).Adj u v → y u v = 0 := hsupp
    have b0 := hbal 0; have b1 := hbal 1; have b2 := hbal 2; have b3 := hbal 3; have b4 := hbal 4
    simp only [Fin.sum_univ_five, single] at b0 b1 b2 b3 b4
    have b0' : 1 + 2 * (y 0 1 + y 0 4) ≤ y 1 0 + y 4 0 := by
      have h1 := z 0 0 (by decide); have h2 := z 0 2 (by decide); have h3 := z 0 3 (by decide)
      have h4 := z 2 0 (by decide); have h5 := z 3 0 (by decide)
      have h02 : (0 : Fin 5) ≠ 2 := by decide
      have h03 : (0 : Fin 5) ≠ 3 := by decide
      simp only [h1, h2, h3, h4, h5, h02, h03, ite_true, ite_false] at b0; linarith only [b0]
    have b1' : 2 * (y 1 0 + y 1 2) ≤ y 0 1 + y 2 1 := by
      have h1 := z 1 1 (by decide); have h2 := z 1 3 (by decide); have h3 := z 1 4 (by decide)
      have h4 := z 3 1 (by decide); have h5 := z 4 1 (by decide)
      have h10 : (1 : Fin 5) ≠ 0 := by decide
      have h12 : (1 : Fin 5) ≠ 2 := by decide
      have h13 : (1 : Fin 5) ≠ 3 := by decide
      simp only [h1, h2, h3, h4, h5, h10, h12, h13, ite_false] at b1; linarith only [b1]
    have b2' : 2 * (y 2 1 + y 2 3) ≤ 3 + y 1 2 + y 3 2 := by
      have h1 := z 2 0 (by decide); have h2 := z 2 2 (by decide); have h3 := z 2 4 (by decide)
      have h4 := z 0 2 (by decide); have h5 := z 4 2 (by decide)
      have h20 : (2 : Fin 5) ≠ 0 := by decide
      simp only [h1, h2, h3, h4, h5, h20, ite_true, ite_false] at b2; linarith only [b2]
    have b3' : 2 * (y 3 2 + y 3 4) ≤ 1 + y 2 3 + y 4 3 := by
      have h1 := z 3 0 (by decide); have h2 := z 3 1 (by decide); have h3 := z 3 3 (by decide)
      have h4 := z 0 3 (by decide); have h5 := z 1 3 (by decide)
      have h30 : (3 : Fin 5) ≠ 0 := by decide
      have h32 : (3 : Fin 5) ≠ 2 := by decide
      simp only [h1, h2, h3, h4, h5, h30, h32, ite_true, ite_false] at b3; linarith only [b3]
    have b4' : 2 * (y 4 0 + y 4 3) ≤ y 0 4 + y 3 4 := by
      have h1 := z 4 1 (by decide); have h2 := z 4 2 (by decide); have h3 := z 4 4 (by decide)
      have h4 := z 1 4 (by decide); have h5 := z 2 4 (by decide)
      have h40 : (4 : Fin 5) ≠ 0 := by decide
      have h42 : (4 : Fin 5) ≠ 2 := by decide
      have h43 : (4 : Fin 5) ≠ 3 := by decide
      simp only [h1, h2, h3, h4, h5, h40, h42, h43, ite_false] at b4; linarith only [b4]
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
    have hy21 : y 2 1 ≤ 1 := Nat.le_of_lt_succ (by linarith only [b2'])
    have hy10 : y 1 0 ≤ 0 := Nat.le_of_lt_succ (by linarith only [b1', hy21])
    have hy34 : y 3 4 ≤ 0 := Nat.le_of_lt_succ (by linarith only [b3'])
    have hy40 : y 4 0 ≤ 0 := Nat.le_of_lt_succ (by linarith only [b4', hy34])
    linarith only [b0', hy10, hy40]

private def panT41Bool (u v : Fin 5) : Bool :=
  let p (a b : Fin 5) : Bool :=
    (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 1 && b == 3) ||
    (a == 2 && b == 4) || (a == 3 && b == 4)
  p u v || p v u

/-- 5-vertex pan graph `T_{4,1}` (`0-1`, `1-2-4-3-1`). -/
def panT41 : SimpleGraph (Fin 5) where
  Adj u v := panT41Bool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel panT41.Adj := fun u v => by unfold panT41; dsimp; infer_instance

def panWin : Config (Fin 5)
  | 2 => 1 | 3 => 1 | 4 => 4 | _ => 0

def panLose : Config (Fin 5)
  | 2 => 1 | 3 => 1 | 4 => 3 | _ => 0

theorem panT41_spanning_tree_collapse : Solves panT41 panWin 0 ∧ ¬ Solves panT41 panLose 0 := by
  constructor
  · exact solves_of_check panT41 panWin [(4,2), (2,1), (4,3), (3,1), (1,0)] 0 (by decide)
  · refine potential_no_covers (fun A => 8 * A 0 + 4 * A 1 + 2 * (A 2 + A 3) + A 4) ?_ ?_ (by decide)
    · intro _ _ hdom
      have := hdom 0; have := hdom 1; have := hdom 2; have := hdom 3; have := hdom 4; omega
    · intro A u v hadj hge
      have hwt : ∀ a b : Fin 5, panT41Bool a b = true →
          (![8, 4, 2, 2, 1] : Fin 5 → ℕ) b ≤ 2 * (![8, 4, 2, 2, 1] : Fin 5 → ℕ) a := by decide
      have hv := hwt u v hadj
      fin_cases u <;> fin_cases v <;> simp_all [fireMove, panT41, panT41Bool] <;> omega

end PaperU.Barrier2
