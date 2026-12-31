import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card

/-!
# Base definitions for restricted pebbling schedules on Cartesian products

This module defines pebble boards, legal pebbling steps, reachability,
harvest bounds, Cartesian products of `SimpleGraph`s, coordinate-restricted
stage words, weak homomorphisms, and the rooted odd two-pebbling property
(`Odd2PP`).
-/

namespace PaperN2

open Finset BigOperators

/-- A pebble configuration (board) on a vertex type `V`. -/
abbrev Board (V : Type*) := V → ℕ

section BoardStats

variable {V : Type*} [Fintype V]

/-- Total pebble mass of a board. -/
def mass (c : Board V) : ℕ := ∑ v : V, c v

/-- Number of disjoint pebble pairs on a board: `∑ ⌊c(v)/2⌋`. -/
def pairCount (c : Board V) : ℕ := ∑ v : V, c v / 2

/-- Rounded-half (odd-harvest) score on a board: `∑ ⌈c(v)/2⌉`. -/
def uScore (c : Board V) : ℕ := ∑ v : V, (c v + 1) / 2

/-- Number of vertices holding an odd number of pebbles. -/
def oddCount (c : Board V) : ℕ := ∑ v : V, c v % 2

theorem pair_add_u_eq_mass (c : Board V) : pairCount c + uScore c = mass c := by
  unfold pairCount uScore mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by omega

theorem mass_add_odd_eq_two_u (c : Board V) : mass c + oddCount c = 2 * uScore c := by
  unfold mass oddCount uScore
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by omega

theorem odd_le_mass (c : Board V) : oddCount c ≤ mass c := by
  unfold oddCount mass
  exact Finset.sum_le_sum fun v _ => Nat.mod_le (c v) 2

theorem odd_le_card (c : Board V) : oddCount c ≤ Fintype.card V := by
  unfold oddCount
  calc ∑ v : V, c v % 2 ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by omega
    _ = Fintype.card V := by simp

theorem pair_add_odd_eq_u (c : Board V) : pairCount c + oddCount c = uScore c := by
  unfold pairCount oddCount uScore
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by omega

theorem mass_le_two_u (c : Board V) : mass c ≤ 2 * uScore c := by
  have h := mass_add_odd_eq_two_u c
  omega

theorem u_le_mass (c : Board V) : uScore c ≤ mass c := by
  have h := pair_add_u_eq_mass c
  omega

end BoardStats

section Moves

variable {V W : Type*}

/-- Update a board by moving one pebble from `u` (costing 2) to `v` (gaining 1). -/
def fire [DecidableEq V] (c : Board V) (u v : V) : Board V :=
  fun x =>
    if x = u then c u - 2
    else if x = v then c v + 1
    else c x

/-- A single legal pebbling move along an edge of `G`. -/
def Step [DecidableEq V] (G : SimpleGraph V) (c c' : Board V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ c u ≥ 2 ∧ c' = fire c u v

/-- Reflexive-transitive closure of legal pebbling moves on `G`. -/
inductive Reachable [DecidableEq V] (G : SimpleGraph V) : Board V → Board V → Prop where
  | refl (c : Board V) : Reachable G c c
  | step {c c' c'' : Board V} : Step G c c' → Reachable G c' c'' → Reachable G c c''

theorem Reachable.trans [DecidableEq V] {G : SimpleGraph V} {c₁ c₂ c₃ : Board V}
    (h₁ : Reachable G c₁ c₂) (h₂ : Reachable G c₂ c₃) : Reachable G c₁ c₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact Reachable.step hs (ih h₂)

/-- `c` can deliver at least `t` pebbles simultaneously to `r` on `G`. -/
def Delivers [DecidableEq V] (G : SimpleGraph V) (r : V) (c : Board V) (t : ℕ) : Prop :=
  ∃ c' : Board V, Reachable G c c' ∧ c' r ≥ t

/-- `c` solves target `r` if it delivers at least `1` pebble to `r`. -/
def Solves [DecidableEq V] (G : SimpleGraph V) (r : V) (c : Board V) : Prop :=
  Delivers G r c 1

/-- Every reachable board from `c` puts at most `t` pebbles on `r`. -/
def HarvestLe [DecidableEq V] (G : SimpleGraph V) (r : V) (c : Board V) (t : ℕ) : Prop :=
  ∀ c' : Board V, Reachable G c c' → c' r ≤ t

theorem fire_mono_of_le [DecidableEq V] {c₁ c₂ : Board V} (h : ∀ x, c₁ x ≤ c₂ x)
    (u v : V) : ∀ x, fire c₁ u v x ≤ fire c₂ u v x := by
  intro x
  unfold fire
  split_ifs
  · have := h u; omega
  · have := h v; omega
  · exact h x

theorem Reachable.mono [DecidableEq V] {G : SimpleGraph V} {c₁ c₂ d₁ : Board V}
    (hr : Reachable G c₁ d₁) (hle : ∀ x, c₁ x ≤ c₂ x) :
    ∃ d₂ : Board V, Reachable G c₂ d₂ ∧ ∀ x, d₁ x ≤ d₂ x := by
  induction hr generalizing c₂ with
  | refl c => exact ⟨c₂, Reachable.refl c₂, hle⟩
  | step hs _ ih =>
    rcases hs with ⟨u, v, hadj, hge, rfl⟩
    have hge2 : c₂ u ≥ 2 := le_trans hge (hle u)
    have hle' := fire_mono_of_le hle u v
    rcases ih hle' with ⟨d₂, hr₂, hle₂⟩
    exact ⟨d₂, Reachable.step ⟨u, v, hadj, hge2, rfl⟩ hr₂, hle₂⟩

theorem HarvestLe.anti [DecidableEq V] {G : SimpleGraph V} {r : V} {c₁ c₂ : Board V} {t : ℕ}
    (hh : HarvestLe G r c₂ t) (hle : ∀ x, c₁ x ≤ c₂ x) : HarvestLe G r c₁ t := by
  intro d₁ hr₁
  rcases hr₁.mono hle with ⟨d₂, hr₂, hle₂⟩
  exact le_trans (hle₂ r) (hh d₂ hr₂)

theorem Reachable.mono_graph [DecidableEq V] {G H : SimpleGraph V}
    (hsub : ∀ u v, G.Adj u v → H.Adj u v) {c c' : Board V}
    (hr : Reachable G c c') : Reachable H c c' := by
  induction hr with
  | refl c => exact Reachable.refl c
  | step hs _ ih =>
    rcases hs with ⟨u, v, hadj, hge, hEq⟩
    exact Reachable.step ⟨u, v, hsub u v hadj, hge, hEq⟩ ih

theorem HarvestLe.mono_graph [DecidableEq V] {G H : SimpleGraph V}
    (hsub : ∀ u v, G.Adj u v → H.Adj u v) {r : V} {c : Board V} {t : ℕ}
    (hh : HarvestLe H r c t) : HarvestLe G r c t :=
  fun c' hr => hh c' (hr.mono_graph hsub)

/-- Single-pebble firing is additive with respect to disjoint extra stock. -/
theorem Reachable.add_right [DecidableEq V] {G : SimpleGraph V} {c c' : Board V} (e : Board V)
    (hr : Reachable G c c') : Reachable G (fun x => c x + e x) (fun x => c' x + e x) := by
  induction hr with
  | refl c => exact Reachable.refl _
  | step hs _ ih =>
    rcases hs with ⟨u, v, hadj, hge, rfl⟩
    refine Reachable.step ⟨u, v, hadj, by dsimp only; omega, ?_⟩ ih
    funext x
    unfold fire
    have hne : u ≠ v := G.ne_of_adj hadj
    split_ifs with h1 h2
    · subst h1; dsimp only; omega
    · subst h2; dsimp only; omega
    · rfl

/-- Superadditivity of delivery across disjoint sub-boards. -/
theorem Delivers.add [DecidableEq V] {G : SimpleGraph V} {r : V}
    {c₁ c₂ : Board V} {t₁ t₂ : ℕ}
    (h₁ : Delivers G r c₁ t₁) (h₂ : Delivers G r c₂ t₂) :
    Delivers G r (fun x => c₁ x + c₂ x) (t₁ + t₂) := by
  rcases h₁ with ⟨d₁, hr₁, hd₁⟩
  rcases h₂ with ⟨d₂, hr₂, hd₂⟩
  refine ⟨fun x => d₁ x + d₂ x, ?_, by dsimp only; omega⟩
  have hA := hr₁.add_right c₂
  have hB : Reachable G (fun x => c₂ x + d₁ x) (fun x => d₂ x + d₁ x) := hr₂.add_right d₁
  have hEq1 : (fun x => d₁ x + c₂ x) = (fun x => c₂ x + d₁ x) := funext fun x => Nat.add_comm _ _
  have hEq2 : (fun x => d₂ x + d₁ x) = (fun x => d₁ x + d₂ x) := funext fun x => Nat.add_comm _ _
  rw [hEq1] at hA
  rw [hEq2] at hB
  exact hA.trans hB

/-- Reachable vertex set from a board `c` on `G`. -/
def reachSet [DecidableEq V] (G : SimpleGraph V) (c : Board V) : Set V :=
  {v : V | Solves G v c}

/-- A board can reach `v` iff `¬ HarvestLe G v c 0`. -/
theorem not_harvestLe_zero_iff [DecidableEq V] {G : SimpleGraph V} {v : V} {c : Board V} :
    Solves G v c ↔ ¬ HarvestLe G v c 0 := by
  constructor
  · intro ⟨c', hr, hge⟩ hh
    have := hh c' hr
    omega
  · intro h
    unfold HarvestLe at h
    push Not at h
    rcases h with ⟨c', hr, hgt⟩
    exact ⟨c', hr, hgt⟩

/-- Rooted pebbling price bound `π(G, r) ≤ p`. -/
def PriceLe [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  ∀ c : Board V, mass c ≥ p → Solves G r c

/-- Rooted odd two-pebbling property at surplus `β`: `π(G,r) ≤ |V|+β` and
`HarvestLe G r c 1 → uScore c ≤ |V|+β`. -/
structure Odd2PP [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) (β : ℕ) : Prop where
  price : PriceLe G r (Fintype.card V + β)
  odd : ∀ c : Board V, HarvestLe G r c 1 → uScore c ≤ Fintype.card V + β

/-- Standard rooted two-pebbling property at surplus `β`. -/
def suppCard [Fintype V] (c : Board V) : ℕ :=
  (Finset.univ.filter fun v : V => c v > 0).card

structure Strong2PP [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) (β : ℕ) : Prop where
  price : PriceLe G r (Fintype.card V + β)
  two : ∀ c : Board V, HarvestLe G r c 1 → mass c + suppCard c ≤ 2 * (Fintype.card V + β)

theorem Strong2PP.toOdd2PP [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {β : ℕ}
    (h : Strong2PP G r β) : Odd2PP G r β := by
  refine ⟨h.price, fun c hh => ?_⟩
  have h2 := h.two c hh
  have hodd : oddCount c ≤ suppCard c := by
    unfold oddCount suppCard
    calc ∑ v : V, c v % 2
        ≤ ∑ v : V, if c v > 0 then 1 else 0 := by
          refine Finset.sum_le_sum fun v _ => by
            split_ifs with hv
            · omega
            · have : c v = 0 := by omega
              simp [this]
      _ = (Finset.univ.filter fun v : V => c v > 0).card := by
          simp
  have hm := mass_add_odd_eq_two_u c
  omega

end Moves

section Product

variable {V W : Type*}

/-- Cartesian product `G □ H` of two `SimpleGraph`s. -/
def box (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨ha, he⟩ | ⟨he, ha⟩
    · exact Or.inl ⟨ha.symm, he.symm⟩
    · exact Or.inr ⟨he.symm, ha.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨ha, _⟩ | ⟨_, ha⟩
    · exact G.loopless.irrefl p.1 ha
    · exact H.loopless.irrefl p.2 ha⟩

/-- Spanning subgraph of `G □ H` containing only first-coordinate (`G`) moves. -/
def boxG (G : SimpleGraph V) (_H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ p.2 = q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h => G.loopless.irrefl p.1 h.1⟩

/-- Spanning subgraph of `G □ H` containing only second-coordinate (`H`) moves. -/
def boxH (_G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := p.1 = q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h => H.loopless.irrefl p.2 h.2⟩

/-- Coordinate stage labels: `fst` moves in `G`, `snd` moves in `H`. -/
inductive Stage where
  | fst : Stage
  | snd : Stage
  deriving DecidableEq, Repr

/-- The spanning subgraph corresponding to a stage label. -/
def stageGraph (G : SimpleGraph V) (H : SimpleGraph W) : Stage → SimpleGraph (V × W)
  | Stage.fst => boxG G H
  | Stage.snd => boxH G H

theorem stageGraph_sub_box (G : SimpleGraph V) (H : SimpleGraph W) (s : Stage)
    (p q : V × W) (h : (stageGraph G H s).Adj p q) : (box G H).Adj p q := by
  cases s with
  | fst => exact Or.inl h
  | snd => exact Or.inr h

/-- A legal move trace on `G □ H` obeying a sequence of coordinate stages. -/
inductive FollowsWord [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) : List Stage → Board (V × W) → Board (V × W) → Prop where
  | nil (c : Board (V × W)) : FollowsWord G H [] c c
  | cons {s : Stage} {w : List Stage} {c c' c'' : Board (V × W)} :
      Reachable (stageGraph G H s) c c' →
      FollowsWord G H w c' c'' →
      FollowsWord G H (s :: w) c c''

theorem FollowsWord.toReachable [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {w : List Stage} {c c' : Board (V × W)}
    (hf : FollowsWord G H w c c') : Reachable (box G H) c c' := by
  induction hf with
  | nil c => exact Reachable.refl c
  | cons hr _ ih => exact (hr.mono_graph (stageGraph_sub_box G H _)).trans ih

/-- A board solves `(a, b)` under stage word `w`. -/
def SolvesWord [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (w : List Stage)
    (target : V × W) (c : Board (V × W)) : Prop :=
  ∃ c' : Board (V × W), FollowsWord G H w c c' ∧ c' target ≥ 1

/-- Push a board forward along a vertex map `φ : V₁ → V₂` by summing fibers. -/
def pushBoard {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₂]
    (φ : V₁ → V₂) (c : Board V₁) : Board V₂ :=
  fun y => ∑ x ∈ Finset.univ.filter (fun x => φ x = y), c x

/-- A weak graph homomorphism maps edges to edges or equal vertices. -/
def IsWeakHom {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ → V₂) : Prop :=
  ∀ u v : V₁, G₁.Adj u v → G₂.Adj (φ u) (φ v) ∨ φ u = φ v

/-- A surjective weak graph homomorphism. -/
def IsSurjWeakHom {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ → V₂) : Prop :=
  IsWeakHom G₁ G₂ φ ∧ Function.Surjective φ

end Product

end PaperN2
