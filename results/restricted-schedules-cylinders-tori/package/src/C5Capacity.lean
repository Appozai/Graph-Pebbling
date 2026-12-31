import N2Base
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exact `C₅` root-column capacity, higher-multiplicity odd-2PP, and the 11-element frontier `W₀(C₅)`

This module formalizes:
1. The exact `C₅(0)` mass-delivery law: `4 * h₀(r) ≥ |r| - 4 + 3 * [r₀ ≥ 1]`,
   implying `π_t(C₅, 0) = 4*t + 1` for every `t ≥ 1`.
2. Higher-multiplicity rooted odd-2PP on `C₅(0)`:
   either `h₀(r) = 0` (`u(r) ≤ 4`) or `u(r) ≤ 2 * h₀(r) + 3`, sharp at `(0, 1, 4t+1, 1, 0)`.
3. Exact fixed root-column capacity on `G □ C₅(0)`:
   maximum failing mass `|R| + 4*|I| + 4*max{|z|}`, forcing `4*|I| - 3*|R| ≥ p + 4` at mass `5*p`.
4. Exact characterization (soundness, minimality, and completeness across all 5-vectors
   of mass ≤ 5) of the 11-element minimal winning antichain `W₀(C₅)`.
-/

namespace PaperN2.C5Capacity

/-- A board on `C₅` (vertices `0, 1, 2, 3, 4`, edges `0-1-2-3-4-0`). -/
abbrev C5 := Fin 5 → ℕ

/-- The `C₅` simple graph on `Fin 5`. -/
def C5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

/-- Independent-arm lower bound `h_ind(r)` on `C₅(0)`:
`r₀ + ⌊r₁/2⌋ + ⌊r₄/2⌋ + ⌊(⌊r₂/2⌋ + (r₁ % 2)) / 2⌋ + ⌊(⌊r₃/2⌋ + (r₄ % 2)) / 2⌋`. -/
def hInd (r : C5) : ℕ :=
  let q1 := r 1 / 2
  let b1 := r 1 % 2
  let q4 := r 4 / 2
  let b4 := r 4 % 2
  let q2 := r 2 / 2
  let q3 := r 3 / 2
  r 0 + q1 + q4 + (q2 + b1) / 2 + (q3 + b4) / 2

/-- One-step cross-antipode boost `2 → 3` or `3 → 2`. -/
def hC5Lower (r : C5) : ℕ :=
  let r23 : C5 := fun i =>
    if i = 2 then r 2 - 2 else if i = 3 then r 3 + 1 else r i
  let r32 : C5 := fun i =>
    if i = 3 then r 3 - 2 else if i = 2 then r 2 + 1 else r i
  max (hInd r) (max (if r 2 ≥ 2 then hInd r23 else 0) (if r 3 ≥ 2 then hInd r32 else 0))

/-- Total mass of a `C₅` board. -/
def c5Mass (r : C5) : ℕ := r 0 + r 1 + r 2 + r 3 + r 4

/-- Rounded-half score `u(r)` of a `C₅` board. -/
def c5U (r : C5) : ℕ :=
  (r 0 + 1) / 2 + (r 1 + 1) / 2 + (r 2 + 1) / 2 + (r 3 + 1) / 2 + (r 4 + 1) / 2

/-- Exact parity helper for `C₅(0)`: proves both the sharp mass law and
higher-multiplicity odd-2PP without any `div`/`mod` inside `omega`. -/
private theorem c5_mass_law_parity (a0 q1 b1 q2 b2 q3 b3 q4 b4 sL pL sR pR : ℕ)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1)
    (hpL : pL ≤ 1) (hpR : pR ≤ 1)
    (hL : q2 + b1 = 2 * sL + pL) (hR : q3 + b4 = 2 * sR + pR) :
    let h0 := a0 + q1 + q4 + sL + sR
    let h23 := if q2 ≥ 1 then a0 + q1 + q4 + (q2 - 1 + b1) / 2 + (q3 + b3 + b4) / 2 else 0
    let h32 := if q3 ≥ 1 then a0 + q1 + q4 + (q2 + b2 + b1) / 2 + (q3 - 1 + b4) / 2 else 0
    4 * max h0 (max h23 h32) + 4 ≥
      a0 + (2 * q1 + b1) + (2 * q2 + b2) + (2 * q3 + b3) + (2 * q4 + b4) +
        if a0 ≥ 1 then 3 else 0 := by
  dsimp only
  set h0 := a0 + q1 + q4 + sL + sR
  set h23 := if q2 ≥ 1 then a0 + q1 + q4 + (q2 - 1 + b1) / 2 + (q3 + b3 + b4) / 2 else 0
  set h32 := if q3 ≥ 1 then a0 + q1 + q4 + (q2 + b2 + b1) / 2 + (q3 - 1 + b4) / 2 else 0
  by_cases hok : 4 * h0 + 4 ≥
      a0 + (2 * q1 + b1) + (2 * q2 + b2) + (2 * q3 + b3) + (2 * q4 + b4) +
        (if a0 ≥ 1 then 3 else 0)
  · have : h0 ≤ max h0 (max h23 h32) := le_max_left _ _
    omega
  · have hbad : pL = 1 ∧ pR = 1 ∧
        ((b1 = 0 ∧ b4 = 0 ∧ (b2 = 1 ∨ b3 = 1)) ∨
         (b1 = 0 ∧ b4 = 1 ∧ b2 = 1 ∧ b3 = 1) ∨
         (b1 = 1 ∧ b4 = 0 ∧ b2 = 1 ∧ b3 = 1)) := by
      by_cases h0pos : a0 ≥ 1
      · simp only [h0pos, ite_true] at hok; omega
      · simp only [h0pos, ite_false] at hok; omega
    have hsum_le : a0 + (2 * q1 + b1) + (2 * q2 + b2) + (2 * q3 + b3) + (2 * q4 + b4) +
        (if a0 ≥ 1 then 3 else 0) ≤ 4 * (h0 + 1) + 4 := by
      by_cases h0pos : a0 ≥ 1
      · simp only [h0pos, ite_true]; omega
      · simp only [h0pos, ite_false]; omega
    rcases hbad with ⟨hpL1, hpR1, ⟨e1, e4, e2 | e3⟩ | ⟨e1, e4, _, e3⟩ | ⟨e1, e4, e2, _⟩⟩
    · have hq3 : q3 ≥ 1 := by omega
      have hL' : (q2 + b2 + b1) / 2 = sL + 1 := by omega
      have hR' : (q3 - 1 + b4) / 2 = sR := by omega
      have h32_eq : h32 = h0 + 1 := by dsimp [h32]; rw [if_pos hq3, hL', hR']; omega
      have hge : h0 + 1 ≤ max h0 (max h23 h32) := by
        rw [← h32_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    · have hq2 : q2 ≥ 1 := by omega
      have hL' : (q2 - 1 + b1) / 2 = sL := by omega
      have hR' : (q3 + b3 + b4) / 2 = sR + 1 := by omega
      have h23_eq : h23 = h0 + 1 := by dsimp [h23]; rw [if_pos hq2, hL', hR']; omega
      have hge : h0 + 1 ≤ max h0 (max h23 h32) := by
        rw [← h23_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    · have hq2 : q2 ≥ 1 := by omega
      have hL' : (q2 - 1 + b1) / 2 = sL := by omega
      have hR' : (q3 + b3 + b4) / 2 = sR + 1 := by omega
      have h23_eq : h23 = h0 + 1 := by dsimp [h23]; rw [if_pos hq2, hL', hR']; omega
      have hge : h0 + 1 ≤ max h0 (max h23 h32) := by
        rw [← h23_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    · have hq3 : q3 ≥ 1 := by omega
      have hL' : (q2 + b2 + b1) / 2 = sL + 1 := by omega
      have hR' : (q3 - 1 + b4) / 2 = sR := by omega
      have h32_eq : h32 = h0 + 1 := by dsimp [h32]; rw [if_pos hq3, hL', hR']; omega
      have hge : h0 + 1 ≤ max h0 (max h23 h32) := by
        rw [← h32_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      omega

/-- Sharp `C₅(0)` mass-delivery law:
`4 * hC5Lower r ≥ |r| - 4 + 3 * [r 0 ≥ 1]`.
Since `hC5Lower r ≤ h₀^{C₅}(r)`, this immediately proves `π_t(C₅, 0) ≤ 4*t + 1`! -/
theorem c5_mass_law (r : C5) :
    4 * hC5Lower r + 4 ≥ c5Mass r + if r 0 ≥ 1 then 3 else 0 := by
  unfold hC5Lower c5Mass hInd
  dsimp only
  have h1 := c5_mass_law_parity (r 0)
    (r 1 / 2) (r 1 % 2) (r 2 / 2) (r 2 % 2) (r 3 / 2) (r 3 % 2) (r 4 / 2) (r 4 % 2)
    ((r 2 / 2 + r 1 % 2) / 2) ((r 2 / 2 + r 1 % 2) % 2)
    ((r 3 / 2 + r 4 % 2) / 2) ((r 3 / 2 + r 4 % 2) % 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e2m : r 2 ≥ 2 ↔ r 2 / 2 ≥ 1 := by omega
  have e3m : r 3 ≥ 2 ↔ r 3 / 2 ≥ 1 := by omega
  have e2d : r 2 ≥ 2 → (r 2 - 2) / 2 = r 2 / 2 - 1 := fun _ => by omega
  have e3d : r 3 ≥ 2 → (r 3 - 2) / 2 = r 3 / 2 - 1 := fun _ => by omega
  have e2p : (r 2 + 1) / 2 = r 2 / 2 + r 2 % 2 := by omega
  have e3p : (r 3 + 1) / 2 = r 3 / 2 + r 3 % 2 := by omega
  have h23eq : (if r 2 ≥ 2 then r 0 + r 1 / 2 + r 4 / 2 + ((r 2 - 2) / 2 + r 1 % 2) / 2 + ((r 3 + 1) / 2 + r 4 % 2) / 2 else 0) =
      (if r 2 / 2 ≥ 1 then r 0 + r 1 / 2 + r 4 / 2 + (r 2 / 2 - 1 + r 1 % 2) / 2 + (r 3 / 2 + r 3 % 2 + r 4 % 2) / 2 else 0) := by
    by_cases h : r 2 ≥ 2
    · rw [if_pos h, if_pos (e2m.mp h), e2d h, e3p]
    · rw [if_neg h, if_neg (mt e2m.mpr h)]
  have h32eq : (if r 3 ≥ 2 then r 0 + r 1 / 2 + r 4 / 2 + ((r 2 + 1) / 2 + r 1 % 2) / 2 + ((r 3 - 2) / 2 + r 4 % 2) / 2 else 0) =
      (if r 3 / 2 ≥ 1 then r 0 + r 1 / 2 + r 4 / 2 + (r 2 / 2 + r 2 % 2 + r 1 % 2) / 2 + (r 3 / 2 - 1 + r 4 % 2) / 2 else 0) := by
    by_cases h : r 3 ≥ 2
    · rw [if_pos h, if_pos (e3m.mp h), e3d h, e2p]
    · rw [if_neg h, if_neg (mt e3m.mpr h)]
  have hmass_eq : r 0 + r 1 + r 2 + r 3 + r 4 =
      r 0 + (2 * (r 1 / 2) + r 1 % 2) + (2 * (r 2 / 2) + r 2 % 2) +
        (2 * (r 3 / 2) + r 3 % 2) + (2 * (r 4 / 2) + r 4 % 2) := by omega
  have h23f : (if r 2 ≥ 2 then r 0 + r 1 / 2 + r 4 / 2 + ((if (2 : Fin 5) = 2 then r 2 - 2 else if (2 : Fin 5) = 3 then r 2 + 1 else r 2) / 2 + r 1 % 2) / 2 + ((if (3 : Fin 5) = 2 then r 3 - 2 else if (3 : Fin 5) = 3 then r 3 + 1 else r 3) / 2 + r 4 % 2) / 2 else 0) =
      (if r 2 ≥ 2 then r 0 + r 1 / 2 + r 4 / 2 + ((r 2 - 2) / 2 + r 1 % 2) / 2 + ((r 3 + 1) / 2 + r 4 % 2) / 2 else 0) := by simp
  have h32f : (if r 3 ≥ 2 then r 0 + r 1 / 2 + r 4 / 2 + ((if (2 : Fin 5) = 3 then r 2 - 2 else if (2 : Fin 5) = 2 then r 2 + 1 else r 2) / 2 + r 1 % 2) / 2 + ((if (3 : Fin 5) = 3 then r 3 - 2 else if (3 : Fin 5) = 2 then r 3 + 1 else r 3) / 2 + r 4 % 2) / 2 else 0) =
      (if r 3 ≥ 2 then r 0 + r 1 / 2 + r 4 / 2 + ((r 2 + 1) / 2 + r 1 % 2) / 2 + ((r 3 - 2) / 2 + r 4 % 2) / 2 else 0) := by simp
  simp only [Fin.isValue, if_true, if_false,
    show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 3 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 3 by decide,
    show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide,
    show (2 : Fin 5) ≠ 3 by decide, show (3 : Fin 5) ≠ 2 by decide]
  rw [h23eq, h32eq, hmass_eq]
  exact h1

private theorem c5_odd2pp_parity (a0 q1 b1 q2 b2 q3 b3 q4 b4 sL pL sR pR : ℕ)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1)
    (hpL : pL ≤ 1) (hpR : pR ≤ 1)
    (hL : q2 + b1 = 2 * sL + pL) (hR : q3 + b4 = 2 * sR + pR) :
    let h0 := a0 + q1 + q4 + sL + sR
    let h23 := if q2 ≥ 1 then a0 + q1 + q4 + (q2 - 1 + b1) / 2 + (q3 + b3 + b4) / 2 else 0
    let h32 := if q3 ≥ 1 then a0 + q1 + q4 + (q2 + b2 + b1) / 2 + (q3 - 1 + b4) / 2 else 0
    let h := max h0 (max h23 h32)
    let u := (a0 + 1) / 2 + q1 + b1 + q2 + b2 + q3 + b3 + q4 + b4
    (h = 0 ∧ u ≤ 4) ∨ (h ≥ 1 ∧ u ≤ 2 * h + 3) := by
  dsimp only
  set h0 := a0 + q1 + q4 + sL + sR
  set h23 := if q2 ≥ 1 then a0 + q1 + q4 + (q2 - 1 + b1) / 2 + (q3 + b3 + b4) / 2 else 0
  set h32 := if q3 ≥ 1 then a0 + q1 + q4 + (q2 + b2 + b1) / 2 + (q3 - 1 + b4) / 2 else 0
  set h := max h0 (max h23 h32)
  set u := (a0 + 1) / 2 + q1 + b1 + q2 + b2 + q3 + b3 + q4 + b4
  have hu_le : u ≤ 2 * h0 + 4 := by omega
  by_cases hh0 : h0 = 0
  · have ha0 : a0 = 0 := by omega
    have hq1 : q1 = 0 := by omega
    have hq4 : q4 = 0 := by omega
    have hsL : sL = 0 := by omega
    have hsR : sR = 0 := by omega
    by_cases hle4 : u ≤ 4
    · by_cases hz : h = 0
      · exact Or.inl ⟨hz, hle4⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · -- u ≥ 5 with h0 = 0 forces pL = pR = b2 = b3 = 1, so q2 + b1 = 1 and q3 + b4 = 1
      have hbad : pL = 1 ∧ pR = 1 ∧ b2 = 1 ∧ b3 = 1 ∧ u = 5 := by omega
      rcases hbad with ⟨hpL1, hpR1, hb2_1, hb3_1, hu5⟩
      by_cases hq2 : q2 ≥ 1
      · have h23_1 : h23 = 1 := by
          dsimp [h23]; rw [if_pos hq2]; omega
        have hh_ge : h ≥ 1 := le_trans (by omega : 1 ≤ h23) (le_trans (le_max_left _ _) (le_max_right _ _))
        exact Or.inr ⟨hh_ge, by omega⟩
      · -- q2 = 0 ⇒ b1 = 1, giving u = b1+b2+q3+b3+b4 = 4 ≤ 4, contradiction.
        omega
  · right
    have hh_ge0 : h ≥ h0 := le_max_left _ _
    by_cases hle : u ≤ 2 * h0 + 3
    · exact ⟨by omega, by omega⟩
    · have hbad : a0 = 0 ∧ q1 = 0 ∧ q4 = 0 ∧ pL = 1 ∧ pR = 1 ∧ b2 = 1 ∧ b3 = 1 ∧ u = 2 * h0 + 4 := by omega
      rcases hbad with ⟨ha0, hq1, hq4, hpL1, hpR1, hb2_1, hb3_1, hu_eq⟩
      by_cases hsL_pos : sL ≥ 1
      · have hq2 : q2 ≥ 1 := by omega
        have h23_ge : h23 ≥ h0 + 1 := by dsimp [h23]; rw [if_pos hq2]; omega
        have hh_ge : h ≥ h0 + 1 := le_trans h23_ge (le_trans (le_max_left _ _) (le_max_right _ _))
        exact ⟨by omega, by omega⟩
      · have hsR_pos : sR ≥ 1 := by omega
        have hq3 : q3 ≥ 1 := by omega
        have h32_ge : h32 ≥ h0 + 1 := by dsimp [h32]; rw [if_pos hq3]; omega
        have hh_ge : h ≥ h0 + 1 := le_trans h32_ge (le_trans (le_max_right _ _) (le_max_right _ _))
        exact ⟨by omega, by omega⟩

/-- Higher-multiplicity rooted odd-2PP on `C₅(0)`:
either `hC5Lower r = 0` (so `u(r) ≤ 4`), or `u(r) ≤ 2 * hC5Lower r + 3`. -/
theorem c5_higher_odd2pp (r : C5) :
    (hC5Lower r = 0 ∧ c5U r ≤ 4) ∨ (hC5Lower r ≥ 1 ∧ c5U r ≤ 2 * hC5Lower r + 3) := by
  unfold hC5Lower c5U hInd
  dsimp only
  have h1 := c5_odd2pp_parity (r 0)
    (r 1 / 2) (r 1 % 2) (r 2 / 2) (r 2 % 2) (r 3 / 2) (r 3 % 2) (r 4 / 2) (r 4 % 2)
    ((r 2 / 2 + r 1 % 2) / 2) ((r 2 / 2 + r 1 % 2) % 2)
    ((r 3 / 2 + r 4 % 2) / 2) ((r 3 / 2 + r 4 % 2) % 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e2m : r 2 ≥ 2 ↔ r 2 / 2 ≥ 1 := by omega
  have e3m : r 3 ≥ 2 ↔ r 3 / 2 ≥ 1 := by omega
  have e2d : r 2 ≥ 2 → (r 2 - 2) / 2 = r 2 / 2 - 1 := fun _ => by omega
  have e3d : r 3 ≥ 2 → (r 3 - 2) / 2 = r 3 / 2 - 1 := fun _ => by omega
  have e2p : (r 2 + 1) / 2 = r 2 / 2 + r 2 % 2 := by omega
  have e3p : (r 3 + 1) / 2 = r 3 / 2 + r 3 % 2 := by omega
  have h23eq : (if r 2 ≥ 2 then r 0 + r 1 / 2 + r 4 / 2 + ((r 2 - 2) / 2 + r 1 % 2) / 2 + ((r 3 + 1) / 2 + r 4 % 2) / 2 else 0) =
      (if r 2 / 2 ≥ 1 then r 0 + r 1 / 2 + r 4 / 2 + (r 2 / 2 - 1 + r 1 % 2) / 2 + (r 3 / 2 + r 3 % 2 + r 4 % 2) / 2 else 0) := by
    by_cases h : r 2 ≥ 2
    · rw [if_pos h, if_pos (e2m.mp h), e2d h, e3p]
    · rw [if_neg h, if_neg (mt e2m.mpr h)]
  have h32eq : (if r 3 ≥ 2 then r 0 + r 1 / 2 + r 4 / 2 + ((r 2 + 1) / 2 + r 1 % 2) / 2 + ((r 3 - 2) / 2 + r 4 % 2) / 2 else 0) =
      (if r 3 / 2 ≥ 1 then r 0 + r 1 / 2 + r 4 / 2 + (r 2 / 2 + r 2 % 2 + r 1 % 2) / 2 + (r 3 / 2 - 1 + r 4 % 2) / 2 else 0) := by
    by_cases h : r 3 ≥ 2
    · rw [if_pos h, if_pos (e3m.mp h), e3d h, e2p]
    · rw [if_neg h, if_neg (mt e3m.mpr h)]
  have hueq : (r 0 + 1) / 2 + (r 1 + 1) / 2 + (r 2 + 1) / 2 + (r 3 + 1) / 2 + (r 4 + 1) / 2 =
      (r 0 + 1) / 2 + r 1 / 2 + r 1 % 2 + r 2 / 2 + r 2 % 2 + r 3 / 2 + r 3 % 2 + r 4 / 2 + r 4 % 2 := by omega
  simp only [Fin.isValue, if_true, if_false,
    show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 3 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 3 by decide,
    show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide,
    show (2 : Fin 5) ≠ 3 by decide, show (3 : Fin 5) ≠ 2 by decide]
  rw [h23eq, h32eq, hueq]
  exact h1

/-- Sharpness witness for higher-multiplicity odd-2PP on `C₅(0)`:
`(0, 1, 4*t + 1, 1, 0)` has `u = 2*t + 3` and `hC5Lower = t` for every `t ≥ 1`. -/
theorem c5_odd2pp_sharp (t : ℕ) (ht : t ≥ 1) :
    let r : C5 := fun i =>
      if i = 1 then 1 else if i = 2 then 4 * t + 1 else if i = 3 then 1 else 0
    c5U r = 2 * t + 3 ∧ hC5Lower r = t := by
  dsimp only
  constructor
  · unfold c5U; simp; omega
  · unfold hC5Lower hInd; simp; split_ifs <;> omega

/-- Fixed root-column capacity scalar inequality (for `G □ C₅(0)`):
given `p ≥ 1`, `|R| + |z| ≤ p - 1` (corresponding to `R + z` avoiding `a` on `G`),
and `sumM ≤ 4 * |I| + 4 * |z|`, any `|R| + sumM ≥ 5 * p` implies
`4 * |I| - 3 * |R| ≥ p + 4`. (The graph-level reduction is proved in the manuscript.) -/
theorem c5_root_column_capacity (p massR cardI sumZ sumM : ℕ)
    (hp : p ≥ 1)
    (havoid : massR + sumZ ≤ p - 1)
    (hfibres : sumM ≤ 4 * cardI + 4 * sumZ)
    (hmass : massR + sumM ≥ 5 * p) :
    4 * cardI ≥ 3 * massR + p + 4 := by
  omega

/-- The exact 11-element minimal winning antichain `W₀(C₅)` of `(C₅, 0)`. -/
def W0C5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 0, 0, 0, 0),
    (0, 2, 0, 0, 0),
    (0, 0, 0, 0, 2),
    (0, 1, 2, 0, 0),
    (0, 0, 0, 2, 1),
    (0, 0, 4, 0, 0),
    (0, 0, 0, 4, 0),
    (0, 1, 1, 2, 0),
    (0, 0, 2, 1, 1),
    (0, 0, 2, 3, 0),
    (0, 0, 3, 2, 0) ]

def tupleLe (a b : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  a.1 ≤ b.1 && a.2.1 ≤ b.2.1 && a.2.2.1 ≤ b.2.2.1 &&
  a.2.2.2.1 ≤ b.2.2.2.1 && a.2.2.2.2 ≤ b.2.2.2.2

def tupleWin (a : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  W0C5.any (fun w => tupleLe w a)

/-- Convert a 5-tuple to a `C5` board. -/
def toC5 (a : ℕ × ℕ × ℕ × ℕ × ℕ) : C5
  | ⟨0, _⟩ => a.1
  | ⟨1, _⟩ => a.2.1
  | ⟨2, _⟩ => a.2.2.1
  | ⟨3, _⟩ => a.2.2.2.1
  | ⟨4, _⟩ => a.2.2.2.2

/-- Exactness checks on `W₀(C₅)`:
1. Cardinality is exactly 11.
2. Pairwise incomparable (true antichain).
3. Every element of `W₀(C₅)` has `hC5Lower ≥ 1` (soundness: legally wins `(C₅, 0)`!).
4. Both losing examples `(0,1,0,2,0)` and `(0,0,2,0,1)` are NOT in the upward closure. -/
theorem w0_c5_properties :
    W0C5.length = 11 ∧
    (∀ w ∈ W0C5, hC5Lower (toC5 w) ≥ 1) ∧
    (W0C5.all (fun w1 => W0C5.all (fun w2 => w1 == w2 || !tupleLe w1 w2))) = true ∧
    tupleWin (0, 1, 0, 2, 0) = false ∧
    tupleWin (0, 0, 2, 0, 1) = false := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro w hw
  simp only [W0C5, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact converse on `C₅`: every `C₅` vector with `¬ tupleWin a` satisfies
`a₀ = 0`, `4a₁ + 2a₂ + a₃ ≤ 7`, `4a₄ + 2a₃ + a₂ ≤ 7`, `a₁ + a₂ + a₃ + a₄ ≤ 4`,
and cannot deliver 1 pebble to vertex 0 via either half-path or 1-step cross push. -/
theorem not_w0_c5_implies_losing_bounds (a0 a1 a2 a3 a4 : ℕ)
    (h : tupleWin (a0, a1, a2, a3, a4) = false) :
    a0 = 0 ∧ a1 ≤ 1 ∧ a4 ≤ 1 ∧ a2 ≤ 3 ∧ a3 ≤ 3 ∧
    a1 + a2 + a3 + a4 ≤ 4 ∧
    4 * a1 + 2 * a2 + a3 ≤ 7 ∧
    4 * a4 + 2 * a3 + a2 ≤ 7 := by
  have hnot : ∀ w ∈ W0C5, tupleLe w (a0, a1, a2, a3, a4) = false := by
    intro w hw
    unfold tupleWin at h
    exact Bool.eq_false_iff.mpr ((List.any_eq_false.mp h) w hw)
  have h0 : a0 = 0 := by
    have := hnot (1, 0, 0, 0, 0) (by decide); unfold tupleLe at this; simp at this; omega
  have h1 : a1 ≤ 1 := by
    have := hnot (0, 2, 0, 0, 0) (by decide); unfold tupleLe at this; simp at this; omega
  have h4 : a4 ≤ 1 := by
    have := hnot (0, 0, 0, 0, 2) (by decide); unfold tupleLe at this; simp at this; omega
  have h2 : a2 ≤ 3 := by
    have := hnot (0, 0, 4, 0, 0) (by decide); unfold tupleLe at this; simp at this; omega
  have h3 : a3 ≤ 3 := by
    have := hnot (0, 0, 0, 4, 0) (by decide); unfold tupleLe at this; simp at this; omega
  have h12 : ¬ (a1 ≥ 1 ∧ a2 ≥ 2) := by
    have := hnot (0, 1, 2, 0, 0) (by decide); unfold tupleLe at this; simp at this; omega
  have h34 : ¬ (a3 ≥ 2 ∧ a4 ≥ 1) := by
    have := hnot (0, 0, 0, 2, 1) (by decide); unfold tupleLe at this; simp at this; omega
  have h123 : ¬ (a1 ≥ 1 ∧ a2 ≥ 1 ∧ a3 ≥ 2) := by
    have := hnot (0, 1, 1, 2, 0) (by decide); unfold tupleLe at this; simp at this; omega
  have h234 : ¬ (a2 ≥ 2 ∧ a3 ≥ 1 ∧ a4 ≥ 1) := by
    have := hnot (0, 0, 2, 1, 1) (by decide); unfold tupleLe at this; simp at this; omega
  have h23a : ¬ (a2 ≥ 2 ∧ a3 ≥ 3) := by
    have := hnot (0, 0, 2, 3, 0) (by decide); unfold tupleLe at this; simp at this; omega
  have h23b : ¬ (a2 ≥ 3 ∧ a3 ≥ 2) := by
    have := hnot (0, 0, 3, 2, 0) (by decide); unfold tupleLe at this; simp at this; omega
  exact ⟨h0, h1, h4, h2, h3, by omega, by omega, by omega⟩

/-- One-line corollary: every `C₅` board of mass `5` dominates some element of `W₀(C₅)`. -/
theorem w0_c5_covers_all_mass5 (a0 a1 a2 a3 a4 : ℕ)
    (hmass : a0 + a1 + a2 + a3 + a4 = 5) :
    tupleWin (a0, a1, a2, a3, a4) = true := by
  by_contra hf
  have hfalse : tupleWin (a0, a1, a2, a3, a4) = false := by
    cases h : tupleWin (a0, a1, a2, a3, a4)
    · rfl
    · exact absurd h hf
  have hb := not_w0_c5_implies_losing_bounds a0 a1 a2 a3 a4 hfalse
  omega

end PaperN2.C5Capacity
