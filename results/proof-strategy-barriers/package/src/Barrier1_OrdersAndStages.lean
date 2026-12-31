import PebblingCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Barrier Class 1: Move-Order, Reserve-Disposal, and Stage-Schedule Barriers

Formalizes both winning plays and certified losing obstructions for:
1. `K_2 □ K_2` word-reserve cancellation failure under fixed `HV` word.
2. `P_3 □ P_3` and `C_4 □ C_4` two-stage (`HV ∨ VH`) failure at Graham mass 16
   with explicit 12-move winning traces.
3. `C_6 □ C_4` even-torus comparison: unrestricted `HV` and `VH` both win on
   `C^(3,2)` while the restricted single-row Stage-2 budget falls strictly short.
4. `P_{d+1}^2` reserve-discarding mass-conservation deficit for all `d ≥ 2`.
5. `C_4` pre-chosen packet failure across all 5 maximal relay packets.
6. `P_3 □ P_3` one-way nonnegative 1-cut gluing failure vs. 5-move catalytic win.
-/

namespace PaperU.Barrier1

open PaperU

/-! ## 1. `K_2 □ K_2` Word-Reserve Cancellation Failure (`HV`) -/

abbrev K2 := completeGraph 2

def k2c : Config (Fin 2 × Fin 2)
  | (_, 1) => 2
  | (_, 0) => 0

def k2d : Config (Fin 2 × Fin 2)
  | (1, _) => 1
  | (0, _) => 0

def k2b : Config (Fin 2 × Fin 2)
  | (1, 1) => 1
  | _      => 0

def k2c' : Config (Fin 2 × Fin 2) := fun p => k2c p - k2b p
def k2d' : Config (Fin 2 × Fin 2) := fun p => k2d p - k2b p

theorem k2_reserve_le : (∀ p, k2b p ≤ k2c p) ∧ (∀ p, k2b p ≤ k2d p) := by
  constructor <;> intro ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> decide

/-- Original `(k2c, k2d)` wins under `HV`: horizontal `(1,1)→(1,0)`, then vertical `(0,1)→(1,1)`. -/
theorem k2_orig_coversHV : CoversHV K2 K2 k2c k2d := by
  let M := fireMove k2c (1, 1) (1, 0)
  let E := fireMove M (0, 1) (1, 1)
  refine ⟨M, E, ?_, ?_, ?_⟩
  · exact Reach.step (Move.step (u := (1, 1)) (v := (1, 0)) ⟨rfl, by show (1 : Fin 2) ≠ 0; decide⟩ (by decide)) (Reach.refl _)
  · exact Reach.step (Move.step (u := (0, 1)) (v := (1, 1)) ⟨rfl, by show (0 : Fin 2) ≠ 1; decide⟩ (by decide)) (Reach.refl _)
  · intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- After subtracting `k2b`, `k2c'` still wins under `VH` (and hence unrestricted). -/
theorem k2_reduced_coversVH : CoversVH K2 K2 k2c' k2d' := by
  let M := fireMove k2c' (0, 1) (1, 1)
  let E := fireMove M (1, 1) (1, 0)
  refine ⟨M, E, ?_, ?_, ?_⟩
  · exact Reach.step (Move.step (u := (0, 1)) (v := (1, 1)) ⟨rfl, by show (0 : Fin 2) ≠ 1; decide⟩ (by decide)) (Reach.refl _)
  · exact Reach.step (Move.step (u := (1, 1)) (v := (1, 0)) ⟨rfl, by show (1 : Fin 2) ≠ 0; decide⟩ (by decide)) (Reach.refl _)
  · intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private lemma k2_reduced_hstep_le_one {M : Config (Fin 2 × Fin 2)}
    (hm : Move (hSub K2) k2c' M) : ∀ p, M p ≤ 1 := by
  cases hm with
  | @step u v hadj hge =>
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    rcases hadj with ⟨h1, h2⟩
    fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
      simp_all [k2c', k2c, k2b, fireMove, K2, completeGraph]

private lemma reach_of_all_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C E : Config V} (hle : ∀ v, C v ≤ 1) (hr : Reach G C E) : E = C := by
  cases hr with
  | refl _ => rfl
  | step hm _ =>
      cases hm with
      | @step u _ _ hge =>
          have := hle u
          omega

/-- Reduced pair `(k2c', k2d')` loses under the fixed word `HV`. -/
theorem k2_reduced_not_coversHV : ¬ CoversHV K2 K2 k2c' k2d' := by
  rintro ⟨M, E, hH, hV, hdom⟩
  cases hH with
  | refl _ =>
      have hpot := potential_nonincreasing (G := vSub K2) (fun A => A (0, 0) + A (1, 0))
        (by
          intro A u v hadj hge
          rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
          rcases hadj with ⟨heq, hne⟩
          fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
            simp_all [fireMove, K2, completeGraph] <;> omega)
        hV
      have h0 : k2c' (0, 0) + k2c' (1, 0) = 0 := by decide
      have h1 : 1 ≤ E (1, 0) := hdom (1, 0)
      omega
  | @step _ M1 _ hm hH' =>
      have h1 : ∀ p, M1 p ≤ 1 := k2_reduced_hstep_le_one hm
      have hM1 : M = M1 := reach_of_all_le_one h1 hH'
      subst hM1
      have hEM : E = M := reach_of_all_le_one h1 hV
      subst hEM
      cases hm with
      | @step u v hadj hge =>
        have h10 : 1 ≤ fireMove k2c' u v (1, 0) := by
          have := hdom (1, 0); simpa [k2d', k2d, k2b] using this
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        rcases hadj with ⟨heq, hne⟩
        fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
          simp_all [k2c', k2c, k2b, fireMove, K2, completeGraph]

/-! ## 2. `P_3 □ P_3` and `C_4 □ C_4` Two-Stage Failure (Graham Mass 16) -/

abbrev P3 := pathGraph 3
abbrev C4 := cycleGraph 4

def p3SqStock : Config (Fin 3 × Fin 3)
  | (2, 2) => 15
  | (1, 1) => 1
  | _      => 0

def c4SqStock : Config (Fin 4 × Fin 4)
  | (2, 2) => 15
  | (1, 1) => 1
  | _      => 0

private def p3RowPot (r : Fin 3) (A : Config (Fin 3 × Fin 3)) : ℕ :=
  4 * A (r, 0) + 2 * A (r, 1) + A (r, 2)

private def p3ColPot (c : Fin 3) (A : Config (Fin 3 × Fin 3)) : ℕ :=
  4 * A (0, c) + 2 * A (1, c) + A (2, c)

private lemma p3RowPot_h_noninc (r : Fin 3) :
    ∀ A u v, (hSub P3).Adj u v → 2 ≤ A u → p3RowPot r (fireMove A u v) ≤ p3RowPot r A := by
  intro A ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨heq, hadj⟩ hge
  subst heq
  by_cases hr : u1 = r
  · subst hr
    fin_cases u2 <;> fin_cases v2 <;>
      simp_all [p3RowPot, fireMove, P3, pathGraph] <;> omega
  · simp [p3RowPot, fireMove, Ne.symm hr]

private lemma p3ColPot_v_noninc (c : Fin 3) :
    ∀ A u v, (vSub P3).Adj u v → 2 ≤ A u → p3ColPot c (fireMove A u v) ≤ p3ColPot c A := by
  intro A ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨heq, hadj⟩ hge
  subst heq
  by_cases hc : u2 = c
  · subst hc
    fin_cases u1 <;> fin_cases v1 <;>
      simp_all [p3ColPot, fireMove, P3, pathGraph] <;> omega
  · simp [p3ColPot, fireMove, Ne.symm hc]

/-- Helper: if row `r` initially has all entries `≤ 1`, no horizontal move ever modifies row `r`. -/
private lemma reach_hSub_preserves_row_le_one {U V : Type*} [DecidableEq U] [DecidableEq V]
    {H : SimpleGraph V} {A B : Config (U × V)} (r : U)
    (hr : Reach (hSub H) A B) (hle : ∀ y, A (r, y) ≤ 1) : ∀ y, B (r, y) = A (r, y) := by
  induction hr with
  | refl _ => intro _; rfl
  | step hm _ ih =>
      cases hm with
      | @step u v hadj hge =>
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        rcases hadj with ⟨heq, _⟩; dsimp at heq; subst heq
        have hne : u1 ≠ r := fun h => by subst h; have := hle u2; omega
        intro y
        rw [ih (fun z => by simp [fireMove, Ne.symm hne, hle z]) y]
        simp [fireMove, Ne.symm hne]

/-- Helper: if column `c` initially has all entries `≤ 1`, no vertical move ever modifies column `c`. -/
private lemma reach_vSub_preserves_col_le_one {U V : Type*} [DecidableEq U] [DecidableEq V]
    {G : SimpleGraph U} {A B : Config (U × V)} (c : V)
    (hr : Reach (vSub G) A B) (hle : ∀ x, A (x, c) ≤ 1) : ∀ x, B (x, c) = A (x, c) := by
  induction hr with
  | refl _ => intro _; rfl
  | step hm _ ih =>
      cases hm with
      | @step u v hadj hge =>
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        rcases hadj with ⟨heq, _⟩; dsimp at heq; subst heq
        have hne : u2 ≠ c := fun h => by subst h; have := hle u1; omega
        intro x
        rw [ih (fun z => by simp [fireMove, Ne.symm hne, hle z]) x]
        simp [fireMove, Ne.symm hne]

/-- `P_3 □ P_3`: `15@(2,2) + 1@(1,1)` fails two-stage `HV`. -/
theorem p3Sq_not_coversHV : ¬ CoversHV P3 P3 p3SqStock (single (0, 0)) := by
  rintro ⟨M, E, hH, hV, hdom⟩
  have hr0 := potential_nonincreasing (p3RowPot 0) (p3RowPot_h_noninc 0) hH
  have hM1 : M (1, 0) = 0 := by
    simpa [p3SqStock] using reach_hSub_preserves_row_le_one 1 hH (by intro y; fin_cases y <;> decide) 0
  have hr2 := potential_nonincreasing (p3RowPot 2) (p3RowPot_h_noninc 2) hH
  have hc0 := potential_nonincreasing (p3ColPot 0) (p3ColPot_v_noninc 0) hV
  have hs0 : p3RowPot 0 p3SqStock = 0 := by decide
  have hs2 : p3RowPot 2 p3SqStock = 15 := by decide
  rw [hs0] at hr0; rw [hs2] at hr2
  have hE0 : 1 ≤ E (0, 0) := by simpa [single] using hdom (0, 0)
  unfold p3RowPot at hr0 hr2
  unfold p3ColPot at hc0
  omega

/-- `P_3 □ P_3`: `15@(2,2) + 1@(1,1)` fails two-stage `VH`. -/
theorem p3Sq_not_coversVH : ¬ CoversVH P3 P3 p3SqStock (single (0, 0)) := by
  rintro ⟨M, E, hV, hH, hdom⟩
  have hc0 := potential_nonincreasing (p3ColPot 0) (p3ColPot_v_noninc 0) hV
  have hM1 : M (0, 1) = 0 := by
    simpa [p3SqStock] using reach_vSub_preserves_col_le_one 1 hV (by intro x; fin_cases x <;> decide) 0
  have hc2 := potential_nonincreasing (p3ColPot 2) (p3ColPot_v_noninc 2) hV
  have hr0 := potential_nonincreasing (p3RowPot 0) (p3RowPot_h_noninc 0) hH
  have hs0 : p3ColPot 0 p3SqStock = 0 := by decide
  have hs2 : p3ColPot 2 p3SqStock = 15 := by decide
  rw [hs0] at hc0; rw [hs2] at hc2
  have hE0 : 1 ≤ E (0, 0) := by simpa [single] using hdom (0, 0)
  unfold p3ColPot at hc0 hc2
  unfold p3RowPot at hr0
  omega

/-- `P_3 □ P_3`: `15@(2,2) + 1@(1,1)` wins in 12 unrestricted legal moves (3-stage `HVH`). -/
theorem p3Sq_covers_unrestricted : Covers (cartProd P3 P3) p3SqStock (single (0, 0)) := by
  exact solves_of_check (cartProd P3 P3) p3SqStock
    [((2,2),(2,1)), ((2,2),(2,1)), ((2,1),(2,0)),
     ((2,2),(2,1)), ((2,2),(2,1)), ((2,1),(2,0)),
     ((2,0),(1,0)),
     ((2,2),(2,1)), ((2,2),(2,1)), ((2,1),(1,1)),
     ((1,1),(1,0)), ((1,0),(0,0))] (0, 0) (by decide)

private def c4RowPot (r : Fin 4) (A : Config (Fin 4 × Fin 4)) : ℕ :=
  4 * A (r, 0) + 2 * A (r, 1) + A (r, 2) + 2 * A (r, 3)

private def c4ColPot (c : Fin 4) (A : Config (Fin 4 × Fin 4)) : ℕ :=
  4 * A (0, c) + 2 * A (1, c) + A (2, c) + 2 * A (3, c)

private lemma c4RowPot_h_noninc (r : Fin 4) :
    ∀ A u v, (hSub C4).Adj u v → 2 ≤ A u → c4RowPot r (fireMove A u v) ≤ c4RowPot r A := by
  intro A ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨heq, hadj⟩ hge
  subst heq
  by_cases hr : u1 = r
  · subst hr
    fin_cases u2 <;> fin_cases v2 <;>
      simp_all [c4RowPot, fireMove, C4, cycleGraph] <;> omega
  · simp [c4RowPot, fireMove, Ne.symm hr]

private lemma c4ColPot_v_noninc (c : Fin 4) :
    ∀ A u v, (vSub C4).Adj u v → 2 ≤ A u → c4ColPot c (fireMove A u v) ≤ c4ColPot c A := by
  intro A ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨heq, hadj⟩ hge
  subst heq
  by_cases hc : u2 = c
  · subst hc
    fin_cases u1 <;> fin_cases v1 <;>
      simp_all [c4ColPot, fireMove, C4, cycleGraph] <;> omega
  · simp [c4ColPot, fireMove, Ne.symm hc]

/-- `C_4 □ C_4`: `15@(2,2) + 1@(1,1)` fails two-stage `HV`. -/
theorem c4Sq_not_coversHV : ¬ CoversHV C4 C4 c4SqStock (single (0, 0)) := by
  rintro ⟨M, E, hH, hV, hdom⟩
  have hr0 := potential_nonincreasing (c4RowPot 0) (c4RowPot_h_noninc 0) hH
  have hM1 : M (1, 0) = 0 := by
    simpa [c4SqStock] using reach_hSub_preserves_row_le_one 1 hH (by intro y; fin_cases y <;> decide) 0
  have hr2 := potential_nonincreasing (c4RowPot 2) (c4RowPot_h_noninc 2) hH
  have hr3 := potential_nonincreasing (c4RowPot 3) (c4RowPot_h_noninc 3) hH
  have hc0 := potential_nonincreasing (c4ColPot 0) (c4ColPot_v_noninc 0) hV
  have hs0 : c4RowPot 0 c4SqStock = 0 := by decide
  have hs2 : c4RowPot 2 c4SqStock = 15 := by decide
  have hs3 : c4RowPot 3 c4SqStock = 0 := by decide
  rw [hs0] at hr0; rw [hs2] at hr2; rw [hs3] at hr3
  have hE0 : 1 ≤ E (0, 0) := by simpa [single] using hdom (0, 0)
  unfold c4RowPot at hr0 hr2 hr3
  unfold c4ColPot at hc0
  omega

/-- `C_4 □ C_4`: `15@(2,2) + 1@(1,1)` fails two-stage `VH`. -/
theorem c4Sq_not_coversVH : ¬ CoversVH C4 C4 c4SqStock (single (0, 0)) := by
  rintro ⟨M, E, hV, hH, hdom⟩
  have hc0 := potential_nonincreasing (c4ColPot 0) (c4ColPot_v_noninc 0) hV
  have hM1 : M (0, 1) = 0 := by
    simpa [c4SqStock] using reach_vSub_preserves_col_le_one 1 hV (by intro x; fin_cases x <;> decide) 0
  have hc2 := potential_nonincreasing (c4ColPot 2) (c4ColPot_v_noninc 2) hV
  have hc3 := potential_nonincreasing (c4ColPot 3) (c4ColPot_v_noninc 3) hV
  have hr0 := potential_nonincreasing (c4RowPot 0) (c4RowPot_h_noninc 0) hH
  have hs0 : c4ColPot 0 c4SqStock = 0 := by decide
  have hs2 : c4ColPot 2 c4SqStock = 15 := by decide
  have hs3 : c4ColPot 3 c4SqStock = 0 := by decide
  rw [hs0] at hc0; rw [hs2] at hc2; rw [hs3] at hc3
  have hE0 : 1 ≤ E (0, 0) := by simpa [single] using hdom (0, 0)
  unfold c4ColPot at hc0 hc2 hc3
  unfold c4RowPot at hr0
  omega

/-- `C_4 □ C_4`: `15@(2,2) + 1@(1,1)` wins in 12 unrestricted legal moves. -/
theorem c4Sq_covers_unrestricted : Covers (cartProd C4 C4) c4SqStock (single (0, 0)) := by
  exact solves_of_check (cartProd C4 C4) c4SqStock
    [((2,2),(2,1)), ((2,2),(2,1)), ((2,1),(2,0)),
     ((2,2),(2,1)), ((2,2),(2,1)), ((2,1),(2,0)),
     ((2,0),(1,0)),
     ((2,2),(2,1)), ((2,2),(2,1)), ((2,1),(1,1)),
     ((1,1),(1,0)), ((1,0),(0,0))] (0, 0) (by decide)

/-! ## 3. Even-Torus Unrestricted vs. Restricted Stage 2 (`C_6 □ C_4`, `C^(3,2)`) -/

abbrev C6 := cycleGraph 6

/-- The stock `C^(3,2)` on `C_6 □ C_4`: rows 2 and 4 hold `24` at antipode 2, row 3 holds `6`. -/
def c32Stock : Config (Fin 6 × Fin 4)
  | (2, 2) => 24
  | (3, 2) => 6
  | (4, 2) => 24
  | _      => 0

/-- Pure `HV` wins on `C^(3,2)` in `C_6 □ C_4`. -/
theorem c32_coversHV : CoversHV C6 C4 c32Stock (single (0, 0)) := by
  let trH : List ((Fin 6 × Fin 4) × (Fin 6 × Fin 4)) :=
    [((2,2),(2,1)), ((2,2),(2,1)), ((2,1),(2,0)),
     ((2,2),(2,1)), ((2,2),(2,1)), ((2,1),(2,0)),
     ((3,2),(3,1)), ((3,2),(3,1)), ((3,1),(3,0)),
     ((4,2),(4,1)), ((4,2),(4,1)), ((4,1),(4,0)),
     ((4,2),(4,1)), ((4,2),(4,1)), ((4,1),(4,0)),
     ((4,2),(4,1)), ((4,2),(4,1)), ((4,1),(4,0)),
     ((4,2),(4,1)), ((4,2),(4,1)), ((4,1),(4,0)),
     ((4,2),(4,1)), ((4,2),(4,1)), ((4,1),(4,0)),
     ((4,2),(4,1)), ((4,2),(4,1)), ((4,1),(4,0))]
  let trV : List ((Fin 6 × Fin 4) × (Fin 6 × Fin 4)) :=
    [((2,0),(3,0)), ((3,0),(4,0)), ((4,0),(5,0)), ((4,0),(5,0)), ((4,0),(5,0)),
     ((5,0),(0,0))]
  have hok : ((execTrace (hSub (U := Fin 6) C4) c32Stock trH).bind
      (fun X => execTrace (vSub (V := Fin 4) C6) X trV) |>.map (fun Z => decide (1 ≤ Z (0, 0)))) = some true := by
    decide
  cases hM : execTrace (hSub (U := Fin 6) C4) c32Stock trH with
  | none => simp [hM] at hok
  | some M =>
    cases hE : execTrace (vSub (V := Fin 4) C6) M trV with
    | none => simp [hM, hE] at hok
    | some E =>
      simp [hM, hE] at hok
      refine ⟨M, E, execTrace_reach _ trH _ _ hM, execTrace_reach _ trV _ _ hE, ?_⟩
      intro ⟨a, b⟩; simp only [single]; split_ifs with h
      · rw [h]; exact hok
      · exact Nat.zero_le _

/-- Pure `VH` also wins on `C^(3,2)` in `C_6 □ C_4`. -/
theorem c32_coversVH : CoversVH C6 C4 c32Stock (single (0, 0)) := by
  let trV : List ((Fin 6 × Fin 4) × (Fin 6 × Fin 4)) :=
    [((2,2),(1,2)), ((2,2),(1,2)), ((1,2),(0,2)),
     ((2,2),(1,2)), ((2,2),(1,2)), ((1,2),(0,2)),
     ((4,2),(5,2)), ((4,2),(5,2)), ((5,2),(0,2)),
     ((4,2),(5,2)), ((4,2),(5,2)), ((5,2),(0,2))]
  let trH : List ((Fin 6 × Fin 4) × (Fin 6 × Fin 4)) :=
    [((0,2),(0,1)), ((0,2),(0,1)), ((0,1),(0,0))]
  have hok : ((execTrace (vSub (V := Fin 4) C6) c32Stock trV).bind
      (fun X => execTrace (hSub (U := Fin 6) C4) X trH) |>.map (fun Z => decide (1 ≤ Z (0, 0)))) = some true := by
    decide
  cases hM : execTrace (vSub (V := Fin 4) C6) c32Stock trV with
  | none => simp [hM] at hok
  | some M =>
    cases hE : execTrace (hSub (U := Fin 6) C4) M trH with
    | none => simp [hM, hE] at hok
    | some E =>
      simp [hM, hE] at hok
      refine ⟨M, E, execTrace_reach _ trV _ _ hM, execTrace_reach _ trH _ _ hE, ?_⟩
      intro ⟨a, b⟩; simp only [single]; split_ifs with h
      · rw [h]; exact hok
      · exact Nat.zero_le _

/-- Arithmetic obstruction for the strictly restricted single-row Stage-2 protocol. -/
theorem restricted_single_row_deficit (P_G N_H : ℕ) (hP : 1 ≤ P_G) (hN : 1 ≤ N_H) :
    ((P_G - 1) * N_H) / N_H = P_G - 1 ∧ P_G - 1 < P_G ∧ P_G - 1 < 2 * P_G := by
  have hdiv : ((P_G - 1) * N_H) / N_H = P_G - 1 := Nat.mul_div_cancel (P_G - 1) hN
  refine ⟨hdiv, by omega, by omega⟩

/-! ## 4. Reserve-Discarding Mass-Conservation Deficit on `P_{d+1}^2` -/

/-- Reserving one size-`q` piece and discarding `p - |P|` terms leaves mass strictly short by 1. -/
theorem pdSq_reserve_discard_deficit (d q : ℕ) (hd : 2 ≤ d) (hq : 2 ≤ q) :
    (d + 1) * (q - 1) - ((q - 1) + 1) = d * (q - 1) - 1 ∧
    d * (q - 1) - 1 < d * (q - 1) := by
  have h1 : (d + 1) * (q - 1) = d * (q - 1) + (q - 1) := by ring
  have hdq : 1 ≤ d * (q - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-! ## 5. `C_4` Pre-Chosen Packet Failure -/

/-- Relabeled `C_4` with root `0`, neighbors `1, 2`, and opposite vertex `3` (`0-1-3-2-0`). -/
def c4Opp : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2)) ∨ (v = 3 ∧ (u = 1 ∨ u = 2))
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp_all⟩

def c4Add (a b : Config (Fin 4)) : Config (Fin 4) := fun v => a v + b v
def c4M : Config (Fin 4) := fun v => if v = 0 then 0 else 1

private def c4OppPot (A : Config (Fin 4)) : ℕ :=
  4 * A 0 + 2 * A 1 + 2 * A 2 + A 3

private lemma c4OppPot_noninc :
    ∀ A u v, c4Opp.Adj u v → 2 ≤ A u → c4OppPot (fireMove A u v) ≤ c4OppPot A := by
  intro A u v hadj hge
  fin_cases u <;> fin_cases v <;>
    simp_all [c4OppPot, fireMove, c4Opp] <;> omega

private def c4OppFloorPot (A : Config (Fin 4)) : ℕ :=
  2 * A 0 + A 1 + A 2 + A 3 / 2

private lemma c4OppFloorPot_noninc :
    ∀ A u v, c4Opp.Adj u v → 2 ≤ A u → c4OppFloorPot (fireMove A u v) ≤ c4OppFloorPot A := by
  intro A u v hadj hge
  fin_cases u <;> fin_cases v <;>
    simp_all [c4OppFloorPot, fireMove, c4Opp] <;> omega

private lemma c4_all_le_one_not_solves {A : Config (Fin 4)}
    (hle : ∀ v, A v ≤ 1) (h0 : A 0 = 0) : ¬ Solves c4Opp A 0 := by
  rintro ⟨E, hr, hdom⟩
  rw [reach_of_all_le_one hle hr] at hdom
  have := hdom 0
  simp [single, h0] at this

/-- On `c4Opp`, `c4OppPot` bounds reachability of root `0` strictly. -/
theorem c4_not_solves_of_pot_lt_four {A : Config (Fin 4)} (h : c4OppPot A < 4) : ¬ Solves c4Opp A 0 :=
  potential_no_covers c4OppPot
    (fun _ _ hdom => by
      have := hdom 0; have := hdom 1; have := hdom 2; have := hdom 3
      unfold c4OppPot; omega)
    c4OppPot_noninc
    (by simpa [c4OppPot, single] using h)

/-- All five maximal relay packets fail their chosen two-step endings on `C_4`:
    (1) `2e_3` into `(M, e_3)` produces maximal outputs `≤ {e_1, e_2, e_3}`, each losing with `e_3`;
    (2)–(5) each of `e_1+e_3, e_2+e_3, e_1+e_2, e_0` added to `e_2, e_1, e_3, e_1` respectively
            is all-`≤ 1`, so forwards only `0` into `M`, which loses `0`. -/
theorem c4_all_five_packets_fail_chosen_endings :
    -- (1) packet 2e_3 on ending (M, e_3): every output from M+2e_3 has pot < 4 when added to e_3
    (¬ Solves c4Opp (c4Add (single 1) (single 3)) 0 ∧
     ¬ Solves c4Opp (c4Add (single 2) (single 3)) 0 ∧
     ¬ Solves c4Opp (c4Add (single 3) (single 3)) 0) ∧
    -- (2)-(5) adding the first ending stock leaves every coordinate ≤ 1, and M loses 0
    (∀ v, c4Add (c4Add (single 1) (single 3)) (single 2) v ≤ 1) ∧
    (∀ v, c4Add (c4Add (single 2) (single 3)) (single 1) v ≤ 1) ∧
    (∀ v, c4Add (c4Add (single 1) (single 2)) (single 3) v ≤ 1) ∧
    (∀ v, c4Add (single 0) (single 1) v ≤ 1) ∧
    ¬ Solves c4Opp c4M 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact c4_not_solves_of_pot_lt_four (by decide)
  · exact c4_not_solves_of_pot_lt_four (by decide)
  · exact c4_not_solves_of_pot_lt_four (by decide)
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · exact c4_all_le_one_not_solves (by intro v; fin_cases v <;> decide) (by decide)

/-- Every intermediate state reachable from `M + 2e_3` obeys both potential bounds,
    so `E 0 / 2 = 0`. -/
theorem c4_end1_max_packet_bound {E : Config (Fin 4)}
    (hr : Reach c4Opp (c4Add c4M (pile 3 2)) E) :
    E 0 ≤ 1 ∧ 2 * E 0 + E 1 + E 2 + E 3 / 2 ≤ 3 ∧
    4 * E 0 + 2 * E 1 + 2 * E 2 + E 3 ≤ 7 ∧ E 0 / 2 = 0 := by
  have hp := potential_nonincreasing c4OppFloorPot c4OppFloorPot_noninc hr
  have hp0 : c4OppFloorPot (c4Add c4M (pile 3 2)) = 3 := by decide
  rw [hp0] at hp
  have hq := potential_nonincreasing c4OppPot c4OppPot_noninc hr
  have hq0 : c4OppPot (c4Add c4M (pile 3 2)) = 7 := by decide
  rw [hq0] at hq
  have hle : 2 * E 0 + E 1 + E 2 + E 3 / 2 ≤ 3 := hp
  have hle2 : 4 * E 0 + 2 * E 1 + 2 * E 2 + E 3 ≤ 7 := hq
  exact ⟨by omega, hle, hle2, by omega⟩

/-! ## 6. `P_3 □ P_3` One-Way Nonnegative 1-Cut Gluing Failure -/

def p3CutStock : Config (Fin 3 × Fin 3)
  | (1, 0) => 2
  | (1, 2) => 1
  | (2, 0) => 1
  | (2, 1) => 1
  | (2, 2) => 1
  | _      => 0

/-- Restricting to block `B_1 □ P_3` (rows 0 and 1): `(0,2)` is unreachable by distance potential. -/
def p3CutB1 : Config (Fin 3 × Fin 3)
  | (1, 0) => 2
  | (1, 2) => 1
  | _      => 0

def p3CutB1Subgraph : SimpleGraph (Fin 3 × Fin 3) where
  Adj p q := p.1.val ≤ 1 ∧ q.1.val ≤ 1 ∧ (cartProd P3 P3).Adj p q
  symm := ⟨by rintro p q ⟨h1, h2, h3⟩; exact ⟨h2, h1, (cartProd P3 P3).symm.symm _ _ h3⟩⟩
  loopless := ⟨by rintro p ⟨_, _, h⟩; exact (cartProd P3 P3).loopless.irrefl p h⟩

private def p3CutB1Pot (A : Config (Fin 3 × Fin 3)) : ℕ :=
  8 * A (0, 2) + 4 * (A (0, 1) + A (1, 2)) + 2 * (A (0, 0) + A (1, 1)) + A (1, 0)

theorem p3Cut_B1_not_solves : ¬ Solves p3CutB1Subgraph p3CutB1 (0, 2) := by
  refine potential_no_covers p3CutB1Pot ?_ ?_ (by decide)
  · intro C D hdom
    have := hdom (0, 2); have := hdom (0, 1); have := hdom (1, 2)
    have := hdom (0, 0); have := hdom (1, 1); have := hdom (1, 0)
    unfold p3CutB1Pot; omega
  · intro A ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨hu, hv, hadj⟩ hge
    fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
      simp_all [p3CutB1Pot, fireMove, cartProd, P3, pathGraph] <;> omega

/-- Full `P_3 □ P_3` solves `(0,2)` from `p3CutStock` in 5 legal moves (catalytic signed transfer). -/
theorem p3Cut_full_solves : Solves (cartProd P3 P3) p3CutStock (0, 2) :=
  solves_of_check (cartProd P3 P3) p3CutStock
    [((1,0),(2,0)), ((2,0),(2,1)), ((2,1),(2,2)), ((2,2),(1,2)), ((1,2),(0,2))] (0, 2) (by decide)

end PaperU.Barrier1
