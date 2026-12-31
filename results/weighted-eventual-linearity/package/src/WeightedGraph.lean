import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Weighted Graph Pebbling: Foundations

Core definitions for edge-weighted graph pebbling on a finite nonempty
connected simple graph with symmetric integer edge weights `a u v ≥ 2`:
boards, legal moves, reachability, maximum delivery `mu`, minimum
multiplicative walk cost `cost`, potential monotonicity, reserve price
bounds, and the single-pebble drop lemma.
-/

open scoped BigOperators

namespace WeightedPebbling

set_option linter.unusedSectionVars false

/-- A finite connected simple graph equipped with symmetric integer edge weights `≥ 2`. -/
structure WeightedGraph (V : Type*) where
  graph : SimpleGraph V
  conn : graph.Connected
  wt : V → V → ℕ
  wt_symm : ∀ u v, wt u v = wt v u
  wt_ge_two : ∀ u v, graph.Adj u v → 2 ≤ wt u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A pebble configuration (board) assigns a natural number of pebbles to each vertex. -/
abbrev Board (V : Type*) := V → ℕ

/-- Total number of pebbles on a board. -/
def mass (B : Board V) : ℕ := ∑ v : V, B v

/-- The unit configuration with a single pebble at `v`. -/
def unit (v : V) : Board V := fun u => if u = v then 1 else 0

/-- Add `k` pebbles at vertex `v`. -/
def addAt (B : Board V) (v : V) (k : ℕ) : Board V :=
  fun u => if u = v then B u + k else B u

/-- Subtract `k` pebbles at vertex `v` (truncated at `0`). -/
def subAt (B : Board V) (v : V) (k : ℕ) : Board V :=
  fun u => if u = v then B u - k else B u

/-- Pointwise addition of boards. -/
def bAdd (A B : Board V) : Board V := fun u => A u + B u

/-- Pointwise order on boards. -/
def bLe (A B : Board V) : Prop := ∀ u, A u ≤ B u

lemma bLe_refl (B : Board V) : bLe B B := fun _ => le_rfl

lemma bLe_trans {A B C : Board V} (h1 : bLe A B) (h2 : bLe B C) : bLe A C :=
  fun u => (h1 u).trans (h2 u)

lemma unit_apply_self (v : V) : unit v v = 1 := by simp [unit]

lemma unit_apply_ne {u v : V} (h : u ≠ v) : unit v u = 0 := by simp [unit, h]

lemma addAt_zero (B : Board V) (v : V) : addAt B v 0 = B := by
  funext u; simp [addAt]

lemma addAt_add (B : Board V) (v : V) (a b : ℕ) :
    addAt (addAt B v a) v b = addAt B v (a + b) := by
  funext u; by_cases h : u = v <;> simp [addAt, h, Nat.add_assoc]

lemma addAt_subAt_of_le {B : Board V} {v : V} {k : ℕ} (h : k ≤ B v) :
    addAt (subAt B v k) v k = B := by
  funext u
  by_cases hu : u = v
  · subst hu; simp [addAt, subAt, Nat.sub_add_cancel h]
  · simp [addAt, subAt, hu]

lemma subAt_addAt (B : Board V) (v : V) (k : ℕ) :
    subAt (addAt B v k) v k = B := by
  funext u; by_cases h : u = v <;> simp [addAt, subAt, h]

lemma addAt_comm (B : Board V) {u v : V} (a b : ℕ) :
    addAt (addAt B u a) v b = addAt (addAt B v b) u a := by
  funext w
  by_cases h1 : w = u <;> by_cases h2 : w = v
  · subst h1; subst h2; simp [addAt, Nat.add_right_comm]
  · have huv : u ≠ v := fun h => h2 (h1.trans h)
    subst h1; simp [addAt, huv]
  · have hvu : v ≠ u := fun h => h1 (h2.trans h)
    subst h2; simp [addAt, hvu]
  · simp [addAt, h1, h2]

lemma mass_addAt (B : Board V) (v : V) (k : ℕ) :
    mass (addAt B v k) = mass B + k := by
  unfold mass addAt
  have h1 : (∑ u : V, if u = v then B u + k else B u)
      = (∑ u : V, (B u + if u = v then k else 0)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u = v <;> simp [h]
  rw [h1, Finset.sum_add_distrib]
  simp

lemma mass_subAt_of_le {B : Board V} {v : V} {k : ℕ} (h : k ≤ B v) :
    mass (subAt B v k) + k = mass B := by
  have := mass_addAt (subAt B v k) v k
  rw [addAt_subAt_of_le h] at this
  exact this.symm

lemma mass_bAdd (A B : Board V) : mass (bAdd A B) = mass A + mass B := by
  unfold mass bAdd
  exact Finset.sum_add_distrib

lemma mass_unit (v : V) : mass (unit v) = 1 := by
  unfold mass unit; simp

lemma mass_zero : mass (fun _ : V => 0) = 0 := by
  unfold mass; simp

lemma mass_le_of_bLe {A B : Board V} (h : bLe A B) : mass A ≤ mass B :=
  Finset.sum_le_sum fun u _ => h u

lemma addAt_eq_bAdd (B : Board V) (v : V) (k : ℕ) :
    addAt B v k = bAdd B (fun u => if u = v then k else 0) := by
  funext u; by_cases h : u = v <;> simp [addAt, bAdd, h]

/-- One legal pebbling move from `u` to an adjacent vertex `v`, consuming `W.wt u v` pebbles. -/
def Step (W : WeightedGraph V) (B B' : Board V) : Prop :=
  ∃ u v : V, W.graph.Adj u v ∧ W.wt u v ≤ B u ∧
    B' = addAt (subAt B u (W.wt u v)) v 1

/-- Reflexive-transitive closure of legal pebbling moves. -/
def Reachable (W : WeightedGraph V) (B B' : Board V) : Prop :=
  Relation.ReflTransGen (Step W) B B'

/-- Board `B` solves demand `D` if some reachable board dominates `D` pointwise. -/
def Solves (W : WeightedGraph V) (B D : Board V) : Prop :=
  ∃ B' : Board V, Reachable W B B' ∧ bLe D B'

/-- Board `B` delivers `t` pebbles to target vertex `y`. -/
def Delivers (W : WeightedGraph V) (B : Board V) (y : V) (t : ℕ) : Prop :=
  ∃ B' : Board V, Reachable W B B' ∧ t ≤ B' y

lemma solves_target_iff (W : WeightedGraph V) (B : Board V) (y : V) (t : ℕ) :
    Solves W B (fun u => if u = y then t else 0) ↔ Delivers W B y t := by
  constructor
  · rintro ⟨B', hR, hle⟩
    refine ⟨B', hR, ?_⟩
    simpa using hle y
  · rintro ⟨B', hR, ht⟩
    refine ⟨B', hR, fun u => ?_⟩
    by_cases hu : u = y <;> simp [hu, ht]

lemma reachable_refl (W : WeightedGraph V) (B : Board V) : Reachable W B B :=
  Relation.ReflTransGen.refl

lemma reachable_trans {W : WeightedGraph V} {A B C : Board V}
    (h1 : Reachable W A B) (h2 : Reachable W B C) : Reachable W A C :=
  h1.trans h2

lemma step_mono {W : WeightedGraph V} {A A' B : Board V}
    (hstep : Step W A A') (hle : bLe A B) :
    ∃ B', Step W B B' ∧ bLe A' B' := by
  rcases hstep with ⟨u, v, hadj, hcost, rfl⟩
  refine ⟨addAt (subAt B u (W.wt u v)) v 1, ⟨u, v, hadj, hcost.trans (hle u), rfl⟩, ?_⟩
  intro x
  by_cases hxv : x = v
  · subst hxv
    have hne : x ≠ u := hadj.ne.symm
    simp only [addAt, subAt, ↓reduceIte, hne]
    exact Nat.add_le_add_right (hle x) 1
  · by_cases hxu : x = u
    · subst hxu
      simp only [addAt, subAt, hxv, ↓reduceIte]
      exact Nat.sub_le_sub_right (hle x) (W.wt x v)
    · simp only [addAt, subAt, hxv, hxu, ↓reduceIte]
      exact hle x

lemma reachable_mono {W : WeightedGraph V} {A A' B : Board V}
    (hreach : Reachable W A A') (hle : bLe A B) :
    ∃ B', Reachable W B B' ∧ bLe A' B' := by
  induction hreach generalizing B with
  | refl => exact ⟨B, Relation.ReflTransGen.refl, hle⟩
  | tail _ hstep ih =>
    rcases ih hle with ⟨B₁, hR₁, hle₁⟩
    rcases step_mono hstep hle₁ with ⟨B₂, hS₂, hle₂⟩
    exact ⟨B₂, hR₁.tail hS₂, hle₂⟩

lemma delivers_mono_board {W : WeightedGraph V} {A B : Board V} {y : V} {t : ℕ}
    (hdel : Delivers W A y t) (hle : bLe A B) : Delivers W B y t := by
  rcases hdel with ⟨A', hR, ht⟩
  rcases reachable_mono hR hle with ⟨B', hR', hle'⟩
  exact ⟨B', hR', ht.trans (hle' y)⟩

lemma delivers_mono_target {W : WeightedGraph V} {B : Board V} {y : V} {s t : ℕ}
    (hdel : Delivers W B y t) (hst : s ≤ t) : Delivers W B y s := by
  rcases hdel with ⟨B', hR, ht⟩
  exact ⟨B', hR, hst.trans ht⟩

lemma delivers_zero (W : WeightedGraph V) (B : Board V) (y : V) :
    Delivers W B y 0 :=
  ⟨B, reachable_refl W B, Nat.zero_le _⟩

lemma step_add_right {W : WeightedGraph V} {A A' : Board V} (C : Board V)
    (hstep : Step W A A') : Step W (bAdd A C) (bAdd A' C) := by
  rcases hstep with ⟨u, v, hadj, hcost, rfl⟩
  refine ⟨u, v, hadj, le_trans hcost (Nat.le_add_right _ _), ?_⟩
  funext x
  by_cases hxv : x = v
  · subst hxv
    have hne : x ≠ u := hadj.ne.symm
    simp only [bAdd, addAt, subAt, ↓reduceIte, hne]
    omega
  · by_cases hxu : x = u
    · subst hxu
      simp only [bAdd, addAt, subAt, hxv, ↓reduceIte]
      omega
    · simp only [bAdd, addAt, subAt, hxv, hxu, ↓reduceIte]

lemma reachable_add_right {W : WeightedGraph V} {A A' : Board V} (C : Board V)
    (hreach : Reachable W A A') : Reachable W (bAdd A C) (bAdd A' C) := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (step_add_right C hstep)

lemma reachable_add_left {W : WeightedGraph V} {B B' : Board V} (A : Board V)
    (hreach : Reachable W B B') : Reachable W (bAdd A B) (bAdd A B') := by
  have h := reachable_add_right A hreach
  have hcomm1 : bAdd B A = bAdd A B := by funext u; simp [bAdd, Nat.add_comm]
  have hcomm2 : bAdd B' A = bAdd A B' := by funext u; simp [bAdd, Nat.add_comm]
  rwa [hcomm1, hcomm2] at h

lemma delivers_bAdd {W : WeightedGraph V} {A B : Board V} {y : V} {s t : ℕ}
    (hA : Delivers W A y s) (hB : Delivers W B y t) :
    Delivers W (bAdd A B) y (s + t) := by
  rcases hA with ⟨A', hRA, hs⟩
  rcases hB with ⟨B', hRB, ht⟩
  refine ⟨bAdd A' B', (reachable_add_right B hRA).trans (reachable_add_left A' hRB), ?_⟩
  simp only [bAdd]
  exact Nat.add_le_add hs ht

lemma step_mass_le {W : WeightedGraph V} {B B' : Board V} (hstep : Step W B B') :
    mass B' ≤ mass B := by
  rcases hstep with ⟨u, v, hadj, hcost, rfl⟩
  have h1 := mass_addAt (subAt B u (W.wt u v)) v 1
  have h2 := mass_subAt_of_le hcost
  have h3 := W.wt_ge_two u v hadj
  omega

lemma reachable_mass_le {W : WeightedGraph V} {B B' : Board V}
    (hreach : Reachable W B B') : mass B' ≤ mass B := by
  induction hreach with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (step_mass_le hstep).trans ih

lemma delivers_le_mass {W : WeightedGraph V} {B : Board V} {y : V} {t : ℕ}
    (hdel : Delivers W B y t) : t ≤ mass B := by
  rcases hdel with ⟨B', hR, ht⟩
  have h1 : B' y ≤ mass B' :=
    Finset.single_le_sum (fun u _ => Nat.zero_le (B' u)) (Finset.mem_univ y)
  exact ht.trans (h1.trans (reachable_mass_le hR))

/-! ### Single-pebble drop lemma (valid for any nonnegative edge weights) -/

private lemma reachable_drop_aux {W : WeightedGraph V} {X C : Board V}
    (hreach : Reachable W X C) :
    ∀ (B : Board V) (w : V), bLe X (addAt B w 1) →
      ∃ (C' : Board V) (w' : V), Reachable W B C' ∧ bLe C (addAt C' w' 1) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro B w hle
    exact ⟨B, w, Relation.ReflTransGen.refl, hle⟩
  | @head X₀ X₁ hstep hrest ih =>
    intro B w hle
    rcases hstep with ⟨u, v, hadj, hcost, hX1⟩
    by_cases hBu : W.wt u v ≤ B u
    · -- Execute the move on B, keeping the ghost pebble at w.
      let B₁ := addAt (subAt B u (W.wt u v)) v 1
      have hSB : Step W B B₁ := ⟨u, v, hadj, hBu, rfl⟩
      subst hX1
      have hle₁ : bLe (addAt (subAt X₀ u (W.wt u v)) v 1) (addAt B₁ w 1) := by
        intro x
        have hx := hle x
        by_cases hxv : x = v
        · subst hxv
          have hne : x ≠ u := hadj.ne.symm
          by_cases hxw : x = w
          · subst hxw; simp only [B₁, addAt, subAt, ↓reduceIte, hne] at hx ⊢; omega
          · simp only [B₁, addAt, subAt, ↓reduceIte, hne, hxw] at hx ⊢; omega
        · by_cases hxu : x = u
          · subst hxu
            by_cases hxw : x = w
            · subst hxw; simp only [B₁, addAt, subAt, hxv, ↓reduceIte] at hx ⊢; omega
            · simp only [B₁, addAt, subAt, hxv, hxw, ↓reduceIte] at hx ⊢; omega
          · by_cases hxw : x = w
            · subst hxw; simp only [B₁, addAt, subAt, hxv, hxu, ↓reduceIte] at hx ⊢; omega
            · simp only [B₁, addAt, subAt, hxv, hxu, hxw, ↓reduceIte] at hx ⊢; omega
      rcases ih B₁ w hle₁ with ⟨C', w', hR', hle'⟩
      exact ⟨C', w', Relation.ReflTransGen.head hSB hR', hle'⟩
    · -- The move must use the ghost pebble at w; transfer the ghost pebble to v without moving B.
      have hwu : u = w := by
        by_contra hne
        have hu := hle u
        simp only [addAt, hne, ↓reduceIte] at hu
        exact hBu (hcost.trans hu)
      subst hwu
      subst hX1
      have hle₁ : bLe (addAt (subAt X₀ u (W.wt u v)) v 1) (addAt B v 1) := by
        intro x
        have hx := hle x
        have hcost_u := hle u
        simp only [addAt, ↓reduceIte] at hcost_u
        by_cases hxv : x = v
        · subst hxv
          have hne : x ≠ u := hadj.ne.symm
          simp only [addAt, subAt, ↓reduceIte, hne] at hx ⊢
          omega
        · by_cases hxu : x = u
          · subst hxu
            simp only [addAt, subAt, hxv, ↓reduceIte] at hx ⊢
            omega
          · simp only [addAt, subAt, hxv, hxu, ↓reduceIte] at hx ⊢
            exact hx
      exact ih B v hle₁

/-- Removing one pebble from any board decreases the deliverable count by at most one. -/
theorem delivers_sub_one_of_add_unit {W : WeightedGraph V} {B : Board V} {v y : V} {t : ℕ}
    (hdel : Delivers W (addAt B v 1) y t) : Delivers W B y (t - 1) := by
  rcases hdel with ⟨C, hR, ht⟩
  rcases reachable_drop_aux hR B v (bLe_refl _) with ⟨C', w', hR', hle'⟩
  refine ⟨C', hR', ?_⟩
  have hy := hle' y
  by_cases hwy : y = w'
  · subst hwy; simp only [addAt, ↓reduceIte] at hy; omega
  · simp only [addAt, hwy, ↓reduceIte] at hy; omega

/-! ### Minimum multiplicative walk cost -/

/-- Multiplicative edge-weight product along a walk in `W.graph`. -/
def walkCost (W : WeightedGraph V) : ∀ {u v : V}, W.graph.Walk u v → ℕ
  | _, _, .nil => 1
  | u, _, .cons (v := w) _ p => W.wt u w * walkCost W p

lemma walkCost_pos (W : WeightedGraph V) {u v : V} (p : W.graph.Walk u v) :
    1 ≤ walkCost W p := by
  induction p with
  | nil => simp [walkCost]
  | cons hadj p ih =>
    simp only [walkCost]
    have h2 : 2 ≤ W.wt _ _ := W.wt_ge_two _ _ hadj
    exact Nat.mul_pos (by omega) ih

lemma walkCost_append (W : WeightedGraph V) {u v w : V}
    (p : W.graph.Walk u v) (q : W.graph.Walk v w) :
    walkCost W (p.append q) = walkCost W p * walkCost W q := by
  induction p with
  | nil => simp [walkCost]
  | cons hadj p ih =>
    simp [walkCost, ih, Nat.mul_assoc]

/-- Minimum product of edge weights on a walk from `v` to target `y`. -/
noncomputable def cost (W : WeightedGraph V) (y v : V) : ℕ :=
  sInf { m : ℕ | ∃ p : W.graph.Walk v y, walkCost W p = m }

lemma cost_set_nonempty (W : WeightedGraph V) (y v : V) :
    { m : ℕ | ∃ p : W.graph.Walk v y, walkCost W p = m }.Nonempty := by
  rcases W.conn v y with ⟨p⟩
  exact ⟨walkCost W p, p, rfl⟩

lemma cost_attained (W : WeightedGraph V) (y v : V) :
    ∃ p : W.graph.Walk v y, walkCost W p = cost W y v :=
  Nat.sInf_mem (cost_set_nonempty W y v)

lemma cost_le_walkCost (W : WeightedGraph V) {y v : V} (p : W.graph.Walk v y) :
    cost W y v ≤ walkCost W p :=
  Nat.sInf_le ⟨p, rfl⟩

lemma cost_pos (W : WeightedGraph V) (y v : V) : 1 ≤ cost W y v := by
  rcases cost_attained W y v with ⟨p, hp⟩
  rw [← hp]
  exact walkCost_pos W p

lemma cost_self (W : WeightedGraph V) (y : V) : cost W y y = 1 := by
  have h1 : cost W y y ≤ 1 := by
    simpa [walkCost] using cost_le_walkCost W (SimpleGraph.Walk.nil : W.graph.Walk y y)
  have h2 : 1 ≤ cost W y y := cost_pos W y y
  omega

lemma cost_le_mul (W : WeightedGraph V) (y : V) {u v : V} (hadj : W.graph.Adj u v) :
    cost W y u ≤ W.wt u v * cost W y v := by
  rcases cost_attained W y v with ⟨p, hp⟩
  have h := cost_le_walkCost W (SimpleGraph.Walk.cons hadj p)
  simpa [walkCost, hp] using h

/-- Pushing `k * walkCost W p` pebbles along a walk `p` delivers `k` pebbles to its endpoint. -/
lemma delivers_of_walk (W : WeightedGraph V) {u v : V} (p : W.graph.Walk u v) :
    ∀ k : ℕ, Reachable W (addAt (fun _ => 0) u (k * walkCost W p)) (addAt (fun _ => 0) v k) := by
  induction p with
  | nil =>
    intro k
    simp only [walkCost, Nat.mul_one]
    exact Relation.ReflTransGen.refl
  | @cons u w v hadj p ih =>
    intro k
    have hmove : ∀ m : ℕ,
        Reachable W (addAt (fun _ => 0) u (m * W.wt u w)) (addAt (fun _ => 0) w m) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.zero_mul, addAt_zero]
        exact Relation.ReflTransGen.refl
      | succ m ihm =>
        have hstep : Step W
            (addAt (addAt (fun _ => 0) u (m * W.wt u w)) u (W.wt u w))
            (addAt (addAt (fun _ => 0) u (m * W.wt u w)) w 1) := by
          refine ⟨u, w, hadj, ?_, ?_⟩
          · simp [addAt]
          · rw [subAt_addAt]
        have h1 : addAt (fun _ => 0) u ((m + 1) * W.wt u w)
            = addAt (addAt (fun _ => 0) u (m * W.wt u w)) u (W.wt u w) := by
          rw [addAt_add, Nat.add_mul, Nat.one_mul]
        rw [h1]
        have h2 : Reachable W
            (addAt (addAt (fun _ => 0) u (m * W.wt u w)) w 1)
            (addAt (addAt (fun _ => 0) w m) w 1) := by
          have := reachable_add_right (unit w) ihm
          have heq1 : bAdd (addAt (fun _ => 0) u (m * W.wt u w)) (unit w)
              = addAt (addAt (fun _ => 0) u (m * W.wt u w)) w 1 := by
            funext x; by_cases h : x = w <;> simp [bAdd, unit, addAt, h]
          have heq2 : bAdd (addAt (fun _ => 0) w m) (unit w)
              = addAt (addAt (fun _ => 0) w m) w 1 := by
            funext x; by_cases h : x = w <;> simp [bAdd, unit, addAt, h]
          rwa [heq1, heq2] at this
        have h3 : addAt (addAt (fun _ => 0) w m) w 1 = addAt (fun _ => 0) w (m + 1) := by
          rw [addAt_add]
        exact Relation.ReflTransGen.head hstep (by rwa [h3] at h2)
    have hmul : k * walkCost W (SimpleGraph.Walk.cons hadj p)
        = (k * walkCost W p) * W.wt u w := by
      simp only [walkCost]; ring
    rw [hmul]
    exact (hmove (k * walkCost W p)).trans (ih k)

/-- A pile of `cost W y v` pebbles at `v` delivers `1` pebble to `y`. -/
lemma delivers_cost (W : WeightedGraph V) (y v : V) :
    Delivers W (addAt (fun _ => 0) v (cost W y v)) y 1 := by
  rcases cost_attained W y v with ⟨p, hp⟩
  refine ⟨addAt (fun _ => 0) y 1, ?_, by simp [addAt]⟩
  have h := delivers_of_walk W p 1
  simpa [hp] using h

/-- Adding `k * cost W y v` pebbles at `v` to any board `B` delivers `k` additional pebbles to `y`. -/
lemma delivers_add_mul_cost (W : WeightedGraph V) (B : Board V) (y v : V) (k t : ℕ)
    (hB : Delivers W B y t) :
    Delivers W (addAt B v (k * cost W y v)) y (t + k) := by
  have hk : Delivers W (addAt (fun _ => 0) v (k * cost W y v)) y k := by
    rcases cost_attained W y v with ⟨p, hp⟩
    refine ⟨addAt (fun _ => 0) y k, ?_, by simp [addAt]⟩
    have h := delivers_of_walk W p k
    simpa [hp] using h
  have hcomb := delivers_bAdd hB hk
  have heq : bAdd B (addAt (fun _ => 0) v (k * cost W y v)) = addAt B v (k * cost W y v) := by
    funext x; by_cases hx : x = v <;> simp [bAdd, addAt, hx]
  rwa [heq] at hcomb

/-- Maximum single-pebble delivery cost to root `y`. -/
noncomputable def R_root (W : WeightedGraph V) (y : V) : ℕ :=
  Finset.univ.sup' ⟨y, Finset.mem_univ y⟩ (fun v => cost W y v)

/-- Global maximum single-pebble delivery cost over all pairs `(v, y)`. -/
noncomputable def R_glob (W : WeightedGraph V) : ℕ :=
  Finset.univ.sup' ⟨W.conn.nonempty.some, Finset.mem_univ _⟩ (fun y => R_root W y)

lemma cost_le_R_root (W : WeightedGraph V) (y v : V) : cost W y v ≤ R_root W y :=
  Finset.le_sup' (fun v => cost W y v) (Finset.mem_univ v)

lemma exists_cost_eq_R_root (W : WeightedGraph V) (y : V) :
    ∃ x : V, cost W y x = R_root W y := by
  rcases Finset.exists_mem_eq_sup' ⟨y, Finset.mem_univ y⟩ (fun v => cost W y v) with ⟨x, _, hx⟩
  exact ⟨x, hx.symm⟩

lemma R_root_pos (W : WeightedGraph V) (y : V) : 1 ≤ R_root W y :=
  (cost_pos W y y).trans (cost_le_R_root W y y)

lemma R_root_le_R_glob (W : WeightedGraph V) (y : V) : R_root W y ≤ R_glob W :=
  Finset.le_sup' (fun y => R_root W y) (Finset.mem_univ y)

lemma exists_R_root_eq_R_glob (W : WeightedGraph V) :
    ∃ y : V, R_root W y = R_glob W := by
  rcases Finset.exists_mem_eq_sup' ⟨W.conn.nonempty.some, Finset.mem_univ _⟩ (fun y => R_root W y)
    with ⟨y, _, hy⟩
  exact ⟨y, hy.symm⟩

lemma R_glob_pos (W : WeightedGraph V) : 1 ≤ R_glob W := by
  rcases exists_R_root_eq_R_glob W with ⟨y, hy⟩
  rw [← hy]
  exact R_root_pos W y

/-! ### Integer potential (clearing denominators by `L = ∏ v, cost W y v`) -/

/-- Common denominator `∏ v, cost W y v`. -/
noncomputable def costProd (W : WeightedGraph V) (y : V) : ℕ :=
  ∏ v : V, cost W y v

lemma costProd_pos (W : WeightedGraph V) (y : V) : 1 ≤ costProd W y := by
  unfold costProd
  have h : ∀ S : Finset V, 1 ≤ ∏ v ∈ S, cost W y v := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Nat.mul_pos (cost_pos W y a) ih
  exact h Finset.univ

lemma cost_dvd_costProd (W : WeightedGraph V) (y v : V) : cost W y v ∣ costProd W y :=
  Finset.dvd_prod_of_mem (fun u => cost W y u) (Finset.mem_univ v)

/-- Cleared-denominator vertex weight `L / cost W y v`. -/
noncomputable def potWt (W : WeightedGraph V) (y v : V) : ℕ :=
  costProd W y / cost W y v

lemma cost_mul_potWt (W : WeightedGraph V) (y v : V) :
    cost W y v * potWt W y v = costProd W y :=
  Nat.mul_div_cancel' (cost_dvd_costProd W y v)

lemma potWt_pos (W : WeightedGraph V) (y v : V) : 1 ≤ potWt W y v := by
  have h1 := cost_mul_potWt W y v
  have h2 := costProd_pos W y
  by_contra h0
  have hzero : potWt W y v = 0 := by omega
  rw [hzero, Nat.mul_zero] at h1
  omega

lemma potWt_self (W : WeightedGraph V) (y : V) : potWt W y y = costProd W y := by
  simp [potWt, cost_self]

lemma potWt_le_mul (W : WeightedGraph V) (y : V) {u v : V} (hadj : W.graph.Adj u v) :
    potWt W y v ≤ W.wt u v * potWt W y u := by
  have hcost := cost_le_mul W y hadj
  have hLpos := costProd_pos W y
  have hmul : costProd W y * potWt W y v ≤ costProd W y * (W.wt u v * potWt W y u) := by
    calc costProd W y * potWt W y v
        = (cost W y u * potWt W y u) * potWt W y v := by rw [cost_mul_potWt]
      _ ≤ (W.wt u v * cost W y v) * potWt W y u * potWt W y v :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcost)
      _ = (cost W y v * potWt W y v) * (W.wt u v * potWt W y u) := by ring
      _ = costProd W y * (W.wt u v * potWt W y u) := by rw [cost_mul_potWt]
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Cleared-denominator potential `∑ v, B v * (L / cost W y v)`. -/
noncomputable def pot (W : WeightedGraph V) (y : V) (B : Board V) : ℕ :=
  ∑ v : V, B v * potWt W y v

lemma step_pot_le {W : WeightedGraph V} {y : V} {B B' : Board V} (hstep : Step W B B') :
    pot W y B' ≤ pot W y B := by
  rcases hstep with ⟨u, v, hadj, hcost, rfl⟩
  have hne : u ≠ v := hadj.ne
  have hsub : pot W y (subAt B u (W.wt u v)) + W.wt u v * potWt W y u = pot W y B := by
    unfold pot subAt
    have hsplit : ∀ x : V,
        (if x = u then B x - W.wt u v else B x) * potWt W y x
        + (if x = u then W.wt u v * potWt W y x else 0)
        = B x * potWt W y x := by
      intro x
      by_cases hx : x = u
      · subst hx
        simp only [↓reduceIte]
        rw [← Nat.add_mul, Nat.sub_add_cancel hcost]
      · simp [hx]
    have hsum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hsplit x
    rw [Finset.sum_add_distrib] at hsum
    simpa using hsum
  have hadd : pot W y (addAt (subAt B u (W.wt u v)) v 1)
      = pot W y (subAt B u (W.wt u v)) + potWt W y v := by
    unfold pot addAt
    have hsplit : ∀ x : V,
        (if x = v then subAt B u (W.wt u v) x + 1 else subAt B u (W.wt u v) x) * potWt W y x
        = subAt B u (W.wt u v) x * potWt W y x
          + (if x = v then potWt W y x else 0) := by
      intro x
      by_cases hx : x = v <;> simp [hx, Nat.add_mul]
    rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib]
    simp
  have hw := potWt_le_mul W y hadj
  omega

lemma reachable_pot_le {W : WeightedGraph V} {y : V} {B B' : Board V}
    (hreach : Reachable W B B') : pot W y B' ≤ pot W y B := by
  induction hreach with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (step_pot_le hstep).trans ih

lemma delivers_mul_costProd_le_pot {W : WeightedGraph V} {y : V} {B : Board V} {t : ℕ}
    (hdel : Delivers W B y t) : t * costProd W y ≤ pot W y B := by
  rcases hdel with ⟨B', hR, ht⟩
  have h1 : t * costProd W y ≤ B' y * potWt W y y := by
    rw [potWt_self]
    exact Nat.mul_le_mul_right _ ht
  have h2 : B' y * potWt W y y ≤ pot W y B' := by
    unfold pot
    exact Finset.single_le_sum (f := fun u => B' u * potWt W y u)
      (fun u _ => Nat.zero_le _) (Finset.mem_univ y)
  exact h1.trans (h2.trans (reachable_pot_le hR))

/-! ### Maximum deliverable count `mu` and pebbling prices -/

/-- Largest number of pebbles deliverable from `B` to `y`. -/
noncomputable def mu (W : WeightedGraph V) (y : V) (B : Board V) : ℕ :=
  open scoped Classical in Nat.findGreatest (fun t => Delivers W B y t) (mass B)

lemma delivers_mu (W : WeightedGraph V) (y : V) (B : Board V) :
    Delivers W B y (mu W y B) := by
  classical
  unfold mu
  exact Nat.findGreatest_spec (P := fun t => Delivers W B y t) (Nat.zero_le _) (delivers_zero W B y)

lemma le_mu_of_delivers {W : WeightedGraph V} {y : V} {B : Board V} {t : ℕ}
    (hdel : Delivers W B y t) : t ≤ mu W y B := by
  classical
  exact Nat.le_findGreatest (delivers_le_mass hdel) hdel

lemma delivers_iff_le_mu (W : WeightedGraph V) (y : V) (B : Board V) (t : ℕ) :
    Delivers W B y t ↔ t ≤ mu W y B :=
  ⟨le_mu_of_delivers, fun h => delivers_mono_target (delivers_mu W y B) h⟩

lemma mu_add_mul_cost_ge (W : WeightedGraph V) (B : Board V) (y v : V) (k : ℕ) :
    mu W y B + k ≤ mu W y (addAt B v (k * cost W y v)) :=
  le_mu_of_delivers (delivers_add_mul_cost W B y v k (mu W y B) (delivers_mu W y B))

/-- Sending whole groups `⌊B v / cost W y v⌋` independently from each vertex. -/
lemma sum_div_cost_le_mu (W : WeightedGraph V) (y : V) (B : Board V) :
    (∑ v : V, B v / cost W y v) ≤ mu W y B := by
  have hgen : ∀ (S : Finset V),
      Delivers W (fun v => if v ∈ S then B v else 0) y (∑ v ∈ S, B v / cost W y v) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using delivers_zero W _ y
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsplit : (fun v => if v ∈ insert a s then B v else 0)
          = bAdd (fun v => if v = a then B a else 0) (fun v => if v ∈ s then B v else 0) := by
        funext v
        by_cases hva : v = a
        · subst hva; simp [bAdd, ha]
        · simp [bAdd, hva]
      rw [hsplit]
      have hsingle : Delivers W (fun v => if v = a then B a else 0) y (B a / cost W y a) := by
        have hle : bLe (addAt (fun _ => 0) a ((B a / cost W y a) * cost W y a))
            (fun v => if v = a then B a else 0) := by
          intro v
          by_cases hv : v = a
          · subst hv; simp [addAt, Nat.div_mul_le_self]
          · simp [addAt, hv]
        have hbase : Delivers W (addAt (fun _ => 0) a ((B a / cost W y a) * cost W y a)) y
            (B a / cost W y a) := by
          simpa using delivers_add_mul_cost W (fun _ => 0) y a (B a / cost W y a) 0
            (delivers_zero W _ y)
        exact delivers_mono_board hbase hle
      exact delivers_bAdd hsingle ih
  exact le_mu_of_delivers (by simpa using hgen Finset.univ)

/-- Fundamental upper bound relating mass and maximum delivery. -/
lemma mass_le_R_root_mul_mu_add (W : WeightedGraph V) (y : V) (B : Board V) :
    mass B ≤ R_root W y * mu W y B + Fintype.card V * (R_root W y - 1) := by
  have h1 : mass B = ∑ v : V, (cost W y v * (B v / cost W y v) + B v % cost W y v) := by
    unfold mass
    refine Finset.sum_congr rfl fun v _ => ?_
    exact (Nat.div_add_mod (B v) (cost W y v)).symm
  have h2 : ∑ v : V, (cost W y v * (B v / cost W y v) + B v % cost W y v)
      ≤ ∑ v : V, (R_root W y * (B v / cost W y v) + (R_root W y - 1)) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hc := cost_le_R_root W y v
    have hmod : B v % cost W y v ≤ cost W y v - 1 := by
      have hlt := Nat.mod_lt (B v) (cost_pos W y v)
      omega
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hc) (by omega)
  rw [h1]
  refine h2.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_div_cost_le_mu W y B)) _

/-- Every board of mass at least `t * R_root W y + n * (R_root W y - 1)` delivers `t` to `y`. -/
lemma delivers_of_mass_ge (W : WeightedGraph V) (y : V) (B : Board V) (t : ℕ)
    (hmass : t * R_root W y + Fintype.card V * (R_root W y - 1) ≤ mass B) :
    Delivers W B y t := by
  rw [delivers_iff_le_mu]
  have h := mass_le_R_root_mul_mu_add W y B
  have hmul : R_root W y * t ≤ R_root W y * mu W y B := by
    rw [Nat.mul_comm (R_root W y) t]
    omega
  exact Nat.le_of_mul_le_mul_left hmul (R_root_pos W y)

/-- A pile of `t * R_root W y - 1` at a farthest vertex fails to deliver `t` to `y`. -/
lemma not_delivers_pile (W : WeightedGraph V) (y : V) (t : ℕ) (ht : 1 ≤ t) :
    ∃ x : V, cost W y x = R_root W y ∧
      ¬ Delivers W (addAt (fun _ => 0) x (t * R_root W y - 1)) y t := by
  rcases exists_cost_eq_R_root W y with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro hdel
  have hpot := delivers_mul_costProd_le_pot hdel
  have heval : pot W y (addAt (fun _ => 0) x (t * R_root W y - 1))
      = (t * R_root W y - 1) * potWt W y x := by
    unfold pot addAt
    simp
  rw [heval] at hpot
  have hL : costProd W y = R_root W y * potWt W y x := by
    rw [← hx, cost_mul_potWt]
  rw [hL, ← Nat.mul_assoc] at hpot
  have hpos : 0 < potWt W y x := potWt_pos W y x
  have hle := Nat.le_of_mul_le_mul_right hpot hpos
  have hRpos := R_root_pos W y
  have hmulpos : 1 ≤ t * R_root W y := Nat.mul_pos ht hRpos
  omega

/-- Rooted weighted `t`-pebbling number `π_t(G, a, y)`. -/
noncomputable def piRoot (W : WeightedGraph V) (y : V) (t : ℕ) : ℕ :=
  sInf { m : ℕ | ∀ B : Board V, m ≤ mass B → Delivers W B y t }

lemma piRoot_nonempty (W : WeightedGraph V) (y : V) (t : ℕ) :
    { m : ℕ | ∀ B : Board V, m ≤ mass B → Delivers W B y t }.Nonempty :=
  ⟨t * R_root W y + Fintype.card V * (R_root W y - 1), fun B hB => delivers_of_mass_ge W y B t hB⟩

lemma delivers_of_mass_ge_piRoot (W : WeightedGraph V) (y : V) (t : ℕ) (B : Board V)
    (hB : piRoot W y t ≤ mass B) : Delivers W B y t :=
  Nat.sInf_mem (piRoot_nonempty W y t) B hB

lemma piRoot_le_iff (W : WeightedGraph V) (y : V) (t m : ℕ) :
    piRoot W y t ≤ m ↔ ∀ B : Board V, m ≤ mass B → Delivers W B y t := by
  constructor
  · intro hm B hB
    exact delivers_of_mass_ge_piRoot W y t B (hm.trans hB)
  · intro h
    exact Nat.sInf_le h

lemma mass_add_one_le_piRoot_of_not_delivers {W : WeightedGraph V} {y : V} {t : ℕ} {B : Board V}
    (hnot : ¬ Delivers W B y t) : mass B + 1 ≤ piRoot W y t := by
  by_contra hlt
  push Not at hlt
  exact hnot (delivers_of_mass_ge_piRoot W y t B (by omega))

lemma piRoot_ge_mul_R_root (W : WeightedGraph V) (y : V) (t : ℕ) :
    t * R_root W y ≤ piRoot W y t := by
  cases t with
  | zero => simp
  | succ t =>
    rcases not_delivers_pile W y (t + 1) (Nat.succ_pos t) with ⟨x, _, hnot⟩
    have h := mass_add_one_le_piRoot_of_not_delivers hnot
    have hm : mass (addAt (fun _ => 0) x ((t + 1) * R_root W y - 1))
        = (t + 1) * R_root W y - 1 := by
      simp [mass_addAt, mass_zero]
    rw [hm] at h
    have hpos : 1 ≤ (t + 1) * R_root W y := Nat.mul_pos (Nat.succ_pos t) (R_root_pos W y)
    omega

lemma piRoot_le_window (W : WeightedGraph V) (y : V) (t : ℕ) :
    piRoot W y t ≤ t * R_root W y + Fintype.card V * (R_root W y - 1) :=
  (piRoot_le_iff W y t _).mpr fun B hB => delivers_of_mass_ge W y B t hB

/-- Global weighted `t`-pebbling number `π_t(G, a) = max_y π_t(G, a, y)`. -/
noncomputable def piGlob (W : WeightedGraph V) (t : ℕ) : ℕ :=
  Finset.univ.sup' ⟨W.conn.nonempty.some, Finset.mem_univ _⟩ (fun y => piRoot W y t)

lemma piRoot_le_piGlob (W : WeightedGraph V) (y : V) (t : ℕ) :
    piRoot W y t ≤ piGlob W t :=
  Finset.le_sup' (fun y => piRoot W y t) (Finset.mem_univ y)

lemma exists_piRoot_eq_piGlob (W : WeightedGraph V) (t : ℕ) :
    ∃ y : V, piRoot W y t = piGlob W t := by
  rcases Finset.exists_mem_eq_sup' ⟨W.conn.nonempty.some, Finset.mem_univ _⟩
    (fun y => piRoot W y t) with ⟨y, _, hy⟩
  exact ⟨y, hy.symm⟩

lemma piGlob_ge_mul_R_glob (W : WeightedGraph V) (t : ℕ) :
    t * R_glob W ≤ piGlob W t := by
  rcases exists_R_root_eq_R_glob W with ⟨y, hy⟩
  rw [← hy]
  exact (piRoot_ge_mul_R_root W y t).trans (piRoot_le_piGlob W y t)

end WeightedPebbling
