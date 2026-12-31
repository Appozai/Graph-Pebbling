import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Paper U Core: SimpleGraph Pebbling, Move-Count Balances, and Stage Restrictions

Minimal, self-contained formalization over Mathlib's `SimpleGraph`:
* Ordinary pebbling configurations `Config V := V → ℕ`, legal 2-to-1 moves `Move G`,
  reachability `Reach G`, and target coverage `Covers G`.
* Explicit legal-move trace execution `execTrace` and soundness `execTrace_reach`.
* Universal Lyapunov potential obstruction `potential_no_covers` and
  integer move-count balance `reach_implies_balance` (used for concise,
  search-free losing proofs across all five barrier classes).
* Directed two-stage (`HV` / `VH`) reachability on Cartesian products.
-/

namespace PaperU

open BigOperators

/-- A pebbling configuration assigns a natural number of pebbles to each vertex. -/
abbrev Config (V : Type*) := V → ℕ

/-- Pointwise dominance between configurations. -/
def Dominates {V : Type*} (C D : Config V) : Prop :=
  ∀ v, D v ≤ C v

/-- Unit indicator configuration at vertex `v`. -/
def single {V : Type*} [DecidableEq V] (v : V) : Config V :=
  fun x => if x = v then 1 else 0

/-- Mass-`k` configuration concentrated at vertex `v`. -/
def pile {V : Type*} [DecidableEq V] (v : V) (k : ℕ) : Config V :=
  fun x => if x = v then k else 0

/-- Update a configuration by executing a single pebbling move `u → v`. -/
def fireMove {V : Type*} [DecidableEq V] (C : Config V) (u v : V) : Config V :=
  fun x =>
    if x = u then C x - 2
    else if x = v then C x + 1
    else C x

/-- A single legal pebbling move `u → v` in a simple graph `G`. -/
inductive Move {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Config V → Config V → Prop
  | step {C : Config V} {u v : V} (hadj : G.Adj u v) (hge : 2 ≤ C u) :
      Move G C (fireMove C u v)

/-- Multi-step pebbling reachability (reflexive-transitive closure of `Move G`). -/
inductive Reach {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Config V → Config V → Prop
  | refl (C : Config V) : Reach G C C
  | step {C₁ C₂ C₃ : Config V} : Move G C₁ C₂ → Reach G C₂ C₃ → Reach G C₁ C₃

/-- `C` covers demand `D` on `G` if some legal sequence reaches a board dominating `D`. -/
def Covers {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C D : Config V) : Prop :=
  ∃ E, Reach G C E ∧ Dominates E D

/-- `C` solves root `r` on `G` if it covers the unit indicator `single r`. -/
def Solves {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Config V) (r : V) : Prop :=
  Covers G C (single r)

theorem Reach.trans {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C₁ C₂ C₃ : Config V} (h₁ : Reach G C₁ C₂) (h₂ : Reach G C₂ C₃) : Reach G C₁ C₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hm _ ih => exact Reach.step hm (ih h₂)

/-- Execute a finite list of directed moves if every step is legal. -/
def execTrace {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Config V) : List (V × V) → Option (Config V)
  | [] => some C
  | (u, v) :: rest =>
      if G.Adj u v ∧ 2 ≤ C u then execTrace G (fireMove C u v) rest else none

/-- Soundness of `execTrace`: any successful trace yields a legal `Reach` proof. -/
theorem execTrace_reach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (tr : List (V × V)) (C E : Config V), execTrace G C tr = some E → Reach G C E
  | [], C, E, h => by
      simp [execTrace] at h
      subst h
      exact Reach.refl C
  | (u, v) :: rest, C, E, h => by
      simp [execTrace] at h
      rcases h with ⟨⟨hadj, hge⟩, hrest⟩
      exact Reach.step (Move.step hadj hge) (execTrace_reach G rest (fireMove C u v) E hrest)

/-- Helper: prove `Covers G C D` directly from a concrete move trace. -/
theorem covers_of_trace {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Config V) (tr : List (V × V))
    (h : match execTrace G C tr with | some E => ∀ v, D v ≤ E v | none => False) :
    Covers G C D := by
  cases hex : execTrace G C tr with
  | none => simp [hex] at h
  | some E =>
      simp [hex] at h
      exact ⟨E, execTrace_reach G tr C E hex, h⟩

/-- Helper: prove `Solves G C r` directly from a concrete move trace (checks only `1 ≤ E r`). -/
theorem solves_of_trace {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (r : V) (tr : List (V × V))
    (h : match execTrace G C tr with | some E => 1 ≤ E r | none => False) :
    Solves G C r := by
  cases hex : execTrace G C tr with
  | none => simp [hex] at h
  | some E =>
      simp [hex] at h
      refine ⟨E, execTrace_reach G tr C E hex, fun v => ?_⟩
      simp only [single]
      split_ifs with hv
      · rw [hv]; exact h
      · exact Nat.zero_le _

/-- Helper: prove `Covers G C (pile r k)` directly from a concrete move trace. -/
theorem covers_pile_of_trace {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (r : V) (k : ℕ) (tr : List (V × V))
    (h : match execTrace G C tr with | some E => k ≤ E r | none => False) :
    Covers G C (pile r k) := by
  cases hex : execTrace G C tr with
  | none => simp [hex] at h
  | some E =>
      simp [hex] at h
      refine ⟨E, execTrace_reach G tr C E hex, fun v => ?_⟩
      simp only [pile]
      split_ifs with hv
      · rw [hv]; exact h
      · exact Nat.zero_le _

/-- Any potential non-increasing along every legal move is non-increasing along `Reach`. -/
theorem potential_nonincreasing {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Φ : Config V → ℕ)
    (hstep : ∀ C u v, G.Adj u v → 2 ≤ C u → Φ (fireMove C u v) ≤ Φ C)
    {C E : Config V} (hreach : Reach G C E) : Φ E ≤ Φ C := by
  induction hreach with
  | refl _ => exact le_rfl
  | step hm _ ih =>
      cases hm with
      | step hadj hge => exact le_trans ih (hstep _ _ _ hadj hge)

/-- Universal Lyapunov obstruction: if `Φ` is monotone in configurations, non-increasing
under legal moves, and `Φ C < Φ D`, then `C` cannot cover `D`. -/
theorem potential_no_covers {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Φ : Config V → ℕ)
    (hmono : ∀ C D, Dominates C D → Φ D ≤ Φ C)
    (hstep : ∀ C u v, G.Adj u v → 2 ≤ C u → Φ (fireMove C u v) ≤ Φ C)
    {C D : Config V} (hlt : Φ C < Φ D) : ¬ Covers G C D := by
  rintro ⟨E, hreach, hdom⟩
  have h1 : Φ E ≤ Φ C := potential_nonincreasing Φ hstep hreach
  have h2 : Φ D ≤ Φ E := hmono E D hdom
  omega

/-- Mass of a configuration on a finite vertex type. -/
def mass {V : Type*} [Fintype V] (C : Config V) : ℕ :=
  ∑ v, C v

/-- Support size of a configuration on a finite vertex type. -/
def suppSize {V : Type*} [Fintype V] (C : Config V) : ℕ :=
  (Finset.univ.filter (fun v => 0 < C v)).card

/-- A single move strictly drops total mass by 1. -/
theorem mass_fireMove {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Config V} {u v : V}
    (hadj : G.Adj u v) (hge : 2 ≤ C u) :
    mass (fireMove C u v) + 1 = mass C := by
  have hne : u ≠ v := G.ne_of_adj hadj
  unfold mass fireMove
  have hdiff : ∀ x ∈ (Finset.univ : Finset V),
      (if x = u then C x - 2 else if x = v then C x + 1 else C x) +
      (if x = u then 2 else 0) = C x + (if x = v then 1 else 0) := by
    intro x _
    by_cases hxu : x = u
    · subst hxu; simp [hne]; omega
    · by_cases hxv : x = v
      · subst hxv; simp [hxu]
      · simp [hxu, hxv]
  have hsum := Finset.sum_congr rfl hdiff
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  omega

/-- Every legal move count witness `y : V → V → ℕ` satisfies the node balance inequality. -/
def IsBalanceWitness {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C D : Config V) (y : V → V → ℕ) : Prop :=
  (∀ u v, ¬ G.Adj u v → y u v = 0) ∧
  ∀ v, D v + 2 * (∑ w, y v w) ≤ C v + ∑ u, y u v

/-- Necessity of the integer move-count balance for every finite simple graph. -/
theorem reach_implies_balance {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C E : Config V} (hreach : Reach G C E) :
    ∃ y : V → V → ℕ, IsBalanceWitness G C E y := by
  induction hreach with
  | refl C =>
      refine ⟨fun _ _ => 0, fun _ _ _ => rfl, fun v => by simp⟩
  | @step C₁ C₂ C₃ hm _ ih =>
      cases hm with
      | @step u v hadj hge =>
      rcases ih with ⟨y, hsupp, hbal⟩
      refine ⟨fun a b => y a b + if a = u ∧ b = v then 1 else 0, ?_, ?_⟩
      · intro a b hna
        have : ¬ (a = u ∧ b = v) := fun ⟨ha, hb⟩ => hna (ha ▸ hb ▸ hadj)
        simp [hsupp a b hna, this]
      · intro x
        have hne : u ≠ v := G.ne_of_adj hadj
        have hb := hbal x
        have hout : ∑ w, (y x w + if x = u ∧ w = v then 1 else 0) =
            (∑ w, y x w) + if x = u then 1 else 0 := by
          rw [Finset.sum_add_distrib]
          congr 1
          by_cases hxu : x = u
          · subst hxu; simp
          · simp [hxu]
        have hin : ∑ a, (y a x + if a = u ∧ x = v then 1 else 0) =
            (∑ a, y a x) + if x = v then 1 else 0 := by
          rw [Finset.sum_add_distrib]
          congr 1
          by_cases hxv : x = v
          · subst hxv; simp
          · simp [hxv]
        rw [hout, hin]
        unfold fireMove at hb
        by_cases hxu : x = u
        · subst hxu; simp [hne] at hb ⊢; omega
        · by_cases hxv : x = v
          · subst hxv; simp [hxu] at hb ⊢; omega
          · simp [hxu, hxv] at hb ⊢; omega

/-- Corollary: `Covers G C D` implies existence of an integral move-count balance witness. -/
theorem covers_implies_balance {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C D : Config V} (h : Covers G C D) :
    ∃ y : V → V → ℕ, IsBalanceWitness G C D y := by
  rcases h with ⟨E, hr, hdom⟩
  rcases reach_implies_balance hr with ⟨y, hsupp, hbal⟩
  refine ⟨y, hsupp, fun v => ?_⟩
  exact le_trans (Nat.add_le_add_right (hdom v) _) (hbal v)

/-- Cartesian product of two simple graphs `G` and `H`. -/
def cartProd {U V : Type*} (G : SimpleGraph U) (H : SimpleGraph V) : SimpleGraph (U × V) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, H.symm.symm _ _ h2⟩
    · exact Or.inr ⟨h1.symm, G.symm.symm _ _ h2⟩⟩
  loopless := ⟨by
    rintro ⟨u, v⟩ (⟨_, h⟩ | ⟨_, h⟩)
    · exact H.loopless.irrefl v h
    · exact G.loopless.irrefl u h⟩

/-- Horizontal-only move subgraph on `U × V` (moves along `H` inside fixed rows `u`). -/
def hSub {U V : Type*} (H : SimpleGraph V) : SimpleGraph (U × V) where
  Adj p q := p.1 = q.1 ∧ H.Adj p.2 q.2
  symm := ⟨by rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨h1, h2⟩; exact ⟨h1.symm, H.symm.symm _ _ h2⟩⟩
  loopless := ⟨by rintro ⟨u, v⟩ ⟨_, h⟩; exact H.loopless.irrefl v h⟩

/-- Vertical-only move subgraph on `U × V` (moves along `G` inside fixed columns `v`). -/
def vSub {U V : Type*} (G : SimpleGraph U) : SimpleGraph (U × V) where
  Adj p q := p.2 = q.2 ∧ G.Adj p.1 q.1
  symm := ⟨by rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨h1, h2⟩; exact ⟨h1.symm, G.symm.symm _ _ h2⟩⟩
  loopless := ⟨by rintro ⟨u, v⟩ ⟨_, h⟩; exact G.loopless.irrefl u h⟩

/-- Two-stage `HV` reachability: all horizontal moves, then all vertical moves. -/
def CoversHV {U V : Type*} [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph U) (H : SimpleGraph V) (C D : Config (U × V)) : Prop :=
  ∃ M E, Reach (hSub H) C M ∧ Reach (vSub G) M E ∧ Dominates E D

/-- Two-stage `VH` reachability: all vertical moves, then all horizontal moves. -/
def CoversVH {U V : Type*} [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph U) (H : SimpleGraph V) (C D : Config (U × V)) : Prop :=
  ∃ M E, Reach (vSub G) C M ∧ Reach (hSub H) M E ∧ Dominates E D

/-- Path graph `P_n` on `Fin n`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by intro u h; omega⟩

/-- Cycle graph `C_n` on `Fin n` (for `n ≥ 3`). -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)
  symm := ⟨by intro u v ⟨hne, h⟩; exact ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨by intro u ⟨hne, _⟩; exact hne rfl⟩

/-- Complete graph `K_n` on `Fin n`. -/
def completeGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by intro u h; exact h rfl⟩

instance instDecRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun u v => by unfold pathGraph; dsimp; infer_instance

instance instDecRelCycleGraph (n : ℕ) : DecidableRel (cycleGraph n).Adj :=
  fun u v => by unfold cycleGraph; dsimp; infer_instance

instance instDecRelCompleteGraph (n : ℕ) : DecidableRel (completeGraph n).Adj :=
  fun u v => by unfold completeGraph; dsimp; infer_instance

instance instDecRelCartProd {U V : Type*} [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph U) (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (cartProd G H).Adj :=
  fun p q => by unfold cartProd; dsimp; infer_instance

instance instDecRelHSub {U V : Type*} [DecidableEq U]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (hSub (U := U) H).Adj :=
  fun p q => by unfold hSub; dsimp; infer_instance

instance instDecRelVSub {U V : Type*} [DecidableEq V]
    (G : SimpleGraph U) [DecidableRel G.Adj] :
    DecidableRel (vSub (V := V) G).Adj :=
  fun p q => by unfold vSub; dsimp; infer_instance

/-- Boolean-checked `execTrace` returning `true` when `tr` succeeds and leaves `≥ k` at `r`. -/
def checkTraceAt {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (tr : List (V × V)) (r : V) (k : ℕ) : Bool :=
  match execTrace G C tr with
  | some E => decide (k ≤ E r)
  | none   => false

theorem covers_pile_of_check {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (tr : List (V × V)) (r : V) (k : ℕ)
    (h : checkTraceAt G C tr r k = true) : Covers G C (pile r k) := by
  unfold checkTraceAt at h
  cases hex : execTrace G C tr with
  | none => simp [hex] at h
  | some E =>
      simp [hex] at h
      refine ⟨E, execTrace_reach G tr C E hex, fun v => ?_⟩
      simp only [pile]
      split_ifs with hv
      · rw [hv]; exact h
      · exact Nat.zero_le _

theorem solves_of_check {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (tr : List (V × V)) (r : V)
    (h : checkTraceAt G C tr r 1 = true) : Solves G C r := by
  have heq : pile r 1 = single r := funext fun x => rfl
  unfold Solves
  rw [← heq]
  exact covers_pile_of_check G C tr r 1 h

end PaperU
