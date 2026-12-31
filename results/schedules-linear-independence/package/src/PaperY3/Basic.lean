import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Operational Pebbling Schedules and Signed Net Changes

Core definitions and elementary operational lemmas for finite lists of directed
pebbling moves along edges of a finite simple undirected graph `G : SimpleGraph V`.
-/

set_option linter.unusedSectionVars false

namespace PaperY3

universe u
variable {V : Type u} [DecidableEq V]

/-- A pebble configuration assigns a nonnegative integer stock to each vertex. -/
abbrev Config (V : Type u) := V → ℕ

/-- Componentwise order on pebble configurations. -/
def ConfigLe (A B : Config V) : Prop := ∀ v, A v ≤ B v

/-- The zero (empty) configuration. -/
def zeroConfig : Config V := fun _ => 0

/-- The unit configuration placing one pebble at `r` and zero elsewhere. -/
def oneAt (r : V) : Config V := fun v => if v = r then 1 else 0

/-- Pointwise addition of configurations. -/
def addConfig (A B : Config V) : Config V := fun v => A v + B v

/-- Total pebble mass of a configuration on a finite vertex set. -/
def mass [Fintype V] (C : Config V) : ℕ := ∑ v : V, C v

@[simp]
theorem configLe_refl (C : Config V) : ConfigLe C C := fun _ => Nat.le_refl _

theorem configLe_trans {A B C : Config V} (hAB : ConfigLe A B) (hBC : ConfigLe B C) :
    ConfigLe A C := fun v => Nat.le_trans (hAB v) (hBC v)

theorem configLe_antisymm {A B : Config V} (hAB : ConfigLe A B) (hBA : ConfigLe B A) :
    A = B := funext fun v => Nat.le_antisymm (hAB v) (hBA v)

@[simp]
theorem zeroConfig_le (C : Config V) : ConfigLe zeroConfig C := fun _ => Nat.zero_le _

@[simp]
theorem mass_zero [Fintype V] : mass (zeroConfig (V := V)) = 0 := by
  simp [mass, zeroConfig]

theorem mass_le_of_configLe [Fintype V] {A B : Config V} (h : ConfigLe A B) :
    mass A ≤ mass B :=
  Finset.sum_le_sum fun v _ => h v

theorem eq_of_configLe_of_mass_le [Fintype V] {A B : Config V}
    (h : ConfigLe A B) (hm : mass B ≤ mass A) : A = B := by
  have heq : mass A = mass B := Nat.le_antisymm (mass_le_of_configLe h) hm
  funext v
  by_contra hne
  have hlt : A v < B v := Nat.lt_of_le_of_ne (h v) hne
  have hsum_lt : ∑ w : V, A w < ∑ w : V, B w :=
    Finset.sum_lt_sum (fun w _ => h w) ⟨v, Finset.mem_univ v, hlt⟩
  exact Nat.ne_of_lt hsum_lt heq

/-- Pointwise update of one directed move `u → v`: subtract 2 at `u`, add 1 at `v`. -/
def stepUpdate (C : Config V) (u v : V) : Config V :=
  fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w

/-- Execute one directed move `e = (u, v)` if `G.Adj u v` and `2 ≤ C u`. -/
def execMove (G : SimpleGraph V) [DecidableRel G.Adj] (C : Config V) (e : V × V) :
    Option (Config V) :=
  if G.Adj e.1 e.2 ∧ 2 ≤ C e.1 then some (stepUpdate C e.1 e.2) else none

/-- Execute a finite ordered list of directed moves sequentially. -/
def execMoves (G : SimpleGraph V) [DecidableRel G.Adj] :
    Config V → List (V × V) → Option (Config V)
  | C, [] => some C
  | C, e :: rest =>
      match execMove G C e with
      | none => none
      | some C' => execMoves G C' rest

/-- Predicate asserting that every directed pair in a move list is an edge of `G`. -/
def AcceptedEdges (G : SimpleGraph V) (P : List (V × V)) : Prop :=
  ∀ e ∈ P, G.Adj e.1 e.2

theorem acceptedEdges_nil (G : SimpleGraph V) : AcceptedEdges G [] := by
  intro _ h; cases h

theorem acceptedEdges_cons {G : SimpleGraph V} {e : V × V} {P : List (V × V)} :
    AcceptedEdges G (e :: P) ↔ G.Adj e.1 e.2 ∧ AcceptedEdges G P := by
  constructor
  · intro h
    exact ⟨h e (by simp), fun e' he' => h e' (by simp [he'])⟩
  · rintro ⟨he, hP⟩ e' he'
    simp only [List.mem_cons] at he'
    rcases he' with rfl | hmem
    · exact he
    · exact hP e' hmem

theorem acceptedEdges_append {G : SimpleGraph V} {P Q : List (V × V)}
    (hP : AcceptedEdges G P) (hQ : AcceptedEdges G Q) : AcceptedEdges G (P ++ Q) := by
  intro e he
  rcases List.mem_append.mp he with hp | hq
  · exact hP e hp
  · exact hQ e hq

/-- A schedule `P` succeeds from `C` for terminal lower bound `d` when it executes
completely and ends at a configuration dominating `d`. -/
def ProgramSucceeds (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (P : List (V × V)) (d : Config V) : Prop :=
  ∃ D, execMoves G C P = some D ∧ ConfigLe d D

/-- Signed net inventory change of a single directed move `e = (u, v)` (for `u ≠ v`). -/
def moveDelta (e : V × V) : V → ℤ :=
  fun w => if w = e.1 then -2 else if w = e.2 then 1 else 0

/-- Signed net inventory change of a finite schedule `P`. -/
def scheduleDelta : List (V × V) → V → ℤ
  | [], _ => 0
  | e :: rest, w => moveDelta e w + scheduleDelta rest w

@[simp]
theorem scheduleDelta_nil (w : V) : scheduleDelta ([] : List (V × V)) w = 0 := rfl

@[simp]
theorem scheduleDelta_cons (e : V × V) (rest : List (V × V)) (w : V) :
    scheduleDelta (e :: rest) w = moveDelta e w + scheduleDelta rest w := rfl

theorem scheduleDelta_append (P Q : List (V × V)) (w : V) :
    scheduleDelta (P ++ Q) w = scheduleDelta P w + scheduleDelta Q w := by
  induction P with
  | nil => simp [scheduleDelta]
  | cons e rest ih =>
      simp only [List.cons_append, scheduleDelta_cons, ih]
      omega

theorem scheduleDelta_replicate (e : V × V) (m : ℕ) (w : V) :
    scheduleDelta (List.replicate m e) w = (m : ℤ) * moveDelta e w := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.replicate_succ, scheduleDelta_cons, ih]
      push_cast
      have h : ((m : ℤ) + 1) * moveDelta e w = moveDelta e w + (m : ℤ) * moveDelta e w := by
        rw [add_mul, one_mul, add_comm]
      omega

theorem stepUpdate_int (C : Config V) {u v : V} (hne : u ≠ v) (hstock : 2 ≤ C u) (w : V) :
    (stepUpdate C u v w : ℤ) = (C w : ℤ) + moveDelta (u, v) w := by
  unfold stepUpdate moveDelta
  by_cases hwu : w = u
  · subst hwu; simp; omega
  · by_cases hwv : w = v
    · subst hwv; simp [hne.symm]
    · simp [hwu, hwv]

theorem execMoves_append (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (P Q : List (V × V)) :
    execMoves G C (P ++ Q) =
      match execMoves G C P with
      | none => none
      | some D => execMoves G D Q := by
  induction P generalizing C with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.cons_append, execMoves]
      cases execMove G C e with
      | none => rfl
      | some C' => exact ih C'

theorem execMoves_inventory (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Config V) (P : List (V × V)) (h : execMoves G C P = some D) (w : V) :
    (D w : ℤ) = (C w : ℤ) + scheduleDelta P w := by
  induction P generalizing C with
  | nil =>
      simp only [execMoves, Option.some.injEq] at h
      subst h
      simp
  | cons e rest ih =>
      simp only [execMoves] at h
      cases he : execMove G C e with
      | none => simp [he] at h
      | some C' =>
          simp only [he] at h
          unfold execMove at he
          split_ifs at he with hcond
          simp only [Option.some.injEq] at he
          subst he
          have hstep := stepUpdate_int C (G.ne_of_adj hcond.1) hcond.2 w
          have hrest := ih (stepUpdate C e.1 e.2) h
          cases e with
          | mk u v =>
              simp only [scheduleDelta_cons] at *
              omega

theorem execMoves_prefix_nonnegative (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Config V) (P : List (V × V)) (h : execMoves G C P = some D) :
    ∀ n, n ≤ P.length → ∀ w, 0 ≤ (C w : ℤ) + scheduleDelta (P.take n) w := by
  intro n _ w
  have hsplit : P = P.take n ++ P.drop n := (List.take_append_drop n P).symm
  rw [hsplit, execMoves_append] at h
  cases hpre : execMoves G C (P.take n) with
  | none => simp [hpre] at h
  | some E =>
      have hinv := execMoves_inventory G C E (P.take n) hpre w
      omega

theorem execMoves_some_iff_prefix_nonnegative (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (P : List (V × V)) (edges : AcceptedEdges G P) :
    (∃ D, execMoves G C P = some D) ↔
      ∀ n, n ≤ P.length → ∀ w, 0 ≤ (C w : ℤ) + scheduleDelta (P.take n) w := by
  constructor
  · rintro ⟨D, hD⟩
    exact execMoves_prefix_nonnegative G C D P hD
  · induction P generalizing C with
    | nil =>
        intro _
        exact ⟨C, rfl⟩
    | cons e rest ih =>
        intro hpre
        obtain ⟨hadj, hrest_edges⟩ := acceptedEdges_cons.mp edges
        have h1 := hpre 1 (by simp) e.1
        simp only [List.take_succ_cons, List.take_zero, scheduleDelta_cons,
          scheduleDelta_nil, add_zero, moveDelta, ↓reduceIte] at h1
        have hstock : 2 ≤ C e.1 := by omega
        have he : execMove G C e = some (stepUpdate C e.1 e.2) := by
          simp [execMove, hadj, hstock]
        have hrest_pre :
            ∀ n, n ≤ rest.length → ∀ w,
              0 ≤ (stepUpdate C e.1 e.2 w : ℤ) + scheduleDelta (rest.take n) w := by
          intro n hn w
          have hstep := stepUpdate_int C (G.ne_of_adj hadj) hstock w
          have hfull := hpre (n + 1) (by simp; omega) w
          cases e with
          | mk u v =>
              simp only [List.take_succ_cons, scheduleDelta_cons] at hfull
              dsimp only at hstep hfull ⊢
              omega
        obtain ⟨D, hD⟩ := ih (stepUpdate C e.1 e.2) hrest_edges hrest_pre
        refine ⟨D, ?_⟩
        simp [execMoves, he, hD]

theorem sum_moveDelta [Fintype V] {e : V × V} (hne : e.1 ≠ e.2) :
    ∑ w : V, moveDelta e w = -1 := by
  have hmem : e.2 ∈ Finset.univ.erase e.1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ (moveDelta e) (Finset.mem_univ e.1)]
  rw [← Finset.add_sum_erase (Finset.univ.erase e.1) (moveDelta e) hmem]
  have h1 : moveDelta e e.1 = -2 := by simp [moveDelta]
  have h2 : moveDelta e e.2 = 1 := by simp [moveDelta, hne.symm]
  have h3 : ∑ w ∈ (Finset.univ.erase e.1).erase e.2, moveDelta e w = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    have hw2 : w ≠ e.2 := (Finset.mem_erase.mp hw).1
    have hw1 : w ≠ e.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    simp [moveDelta, hw1, hw2]
  rw [h1, h2, h3]
  omega

theorem sum_scheduleDelta [Fintype V] {G : SimpleGraph V} {P : List (V × V)}
    (edges : AcceptedEdges G P) :
    ∑ w : V, scheduleDelta P w = -(P.length : ℤ) := by
  induction P with
  | nil => simp [scheduleDelta]
  | cons e rest ih =>
      obtain ⟨hadj, hrest⟩ := acceptedEdges_cons.mp edges
      simp only [scheduleDelta_cons, Finset.sum_add_distrib, List.length_cons]
      rw [sum_moveDelta (G.ne_of_adj hadj), ih hrest]
      omega

theorem execMoves_mass_add_length [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Config V) (P : List (V × V)) (edges : AcceptedEdges G P)
    (h : execMoves G C P = some D) :
    mass D + P.length = mass C := by
  have hsum : (∑ w : V, (D w : ℤ)) = ∑ w : V, ((C w : ℤ) + scheduleDelta P w) := by
    apply Finset.sum_congr rfl
    intro w _
    exact execMoves_inventory G C D P h w
  rw [Finset.sum_add_distrib, sum_scheduleDelta edges] at hsum
  have hmD : (mass D : ℤ) = ∑ w : V, (D w : ℤ) := by unfold mass; push_cast; rfl
  have hmC : (mass C : ℤ) = ∑ w : V, (C w : ℤ) := by unfold mass; push_cast; rfl
  omega

theorem execMoves_mass_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℕ} {C : Config V} {D : Config V} {P : List (V × V)}
    (edges : AcceptedEdges G P) (hC : mass C ≤ M) (h : execMoves G C P = some D) :
    mass D ≤ M := by
  have hlen := execMoves_mass_add_length G C D P edges h
  omega

theorem stepUpdate_add_reserve (C R : Config V) {u v : V} (hstock : 2 ≤ C u) (hne : u ≠ v) :
    stepUpdate (addConfig C R) u v = addConfig (stepUpdate C u v) R := by
  funext w
  unfold stepUpdate addConfig
  by_cases hwu : w = u
  · subst hwu; simp; omega
  · by_cases hwv : w = v
    · subst hwv; simp [hne.symm]; omega
    · simp [hwu, hwv]

theorem execMove_add_reserve (G : SimpleGraph V) [DecidableRel G.Adj]
    (C R D : Config V) (e : V × V) (h : execMove G C e = some D) :
    execMove G (addConfig C R) e = some (addConfig D R) := by
  unfold execMove at h ⊢
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  subst h
  have hstock' : 2 ≤ addConfig C R e.1 := by unfold addConfig; omega
  rw [ite_eq_left ⟨hcond.1, hstock'⟩, stepUpdate_add_reserve C R hcond.2 (G.ne_of_adj hcond.1)]

/-- Nonnegative reserves lift any valid schedule execution additively. -/
theorem execMoves_add_reserve (G : SimpleGraph V) [DecidableRel G.Adj]
    (C R D : Config V) (P : List (V × V)) (h : execMoves G C P = some D) :
    execMoves G (addConfig C R) P = some (addConfig D R) := by
  induction P generalizing C with
  | nil =>
      simp only [execMoves, Option.some.injEq] at h ⊢
      subst h
      rfl
  | cons e rest ih =>
      simp only [execMoves] at h ⊢
      cases he : execMove G C e with
      | none => simp [he] at h
      | some C' =>
          simp only [he] at h
          rw [execMove_add_reserve G C R C' e he]
          exact ih C' h

theorem execMoves_length_le_mass_of_edge_valid [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C D : Config V} {P : List (V × V)}
    (edges : AcceptedEdges G P) (h : execMoves G C P = some D) :
    P.length ≤ mass C := by
  have hm := execMoves_mass_add_length G C D P edges h
  omega

/-- Every entry of `scheduleDelta P` has absolute value at most `2 * P.length`. -/
theorem abs_scheduleDelta_le (P : List (V × V)) (w : V) :
    |scheduleDelta P w| ≤ 2 * (P.length : ℤ) := by
  induction P with
  | nil => simp [scheduleDelta]
  | cons e rest ih =>
      have hm : |moveDelta e w| ≤ 2 := by
        unfold moveDelta
        split_ifs <;> decide
      simp only [scheduleDelta_cons, List.length_cons]
      have htri := abs_add_le (moveDelta e w) (scheduleDelta rest w)
      omega

theorem scheduleDelta_le_length (P : List (V × V)) (w : V) :
    scheduleDelta P w ≤ (P.length : ℤ) := by
  induction P with
  | nil => simp [scheduleDelta]
  | cons e rest ih =>
      have hm : moveDelta e w ≤ 1 := by
        unfold moveDelta
        split_ifs <;> omega
      simp only [scheduleDelta_cons, List.length_cons]
      omega

theorem neg_two_length_le_scheduleDelta (P : List (V × V)) (w : V) :
    -(2 * (P.length : ℤ)) ≤ scheduleDelta P w := by
  have h := abs_scheduleDelta_le P w
  exact (abs_le.mp h).1

/-- For an edge-valid schedule, vertices not touched by any move have zero net change. -/
theorem scheduleDelta_eq_zero_of_unused {P : List (V × V)} {w : V}
    (h : ∀ e ∈ P, w ≠ e.1 ∧ w ≠ e.2) : scheduleDelta P w = 0 := by
  induction P with
  | nil => simp
  | cons e rest ih =>
      have hw := h e (by simp)
      have hm : moveDelta e w = 0 := by simp [moveDelta, hw.1, hw.2]
      rw [scheduleDelta_cons, hm, zero_add]
      exact ih (fun e' he' => h e' (by simp [he']))

end PaperY3
