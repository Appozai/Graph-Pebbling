import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open Finset BigOperators

namespace PaperT

/-- A pebble configuration on vertex set `V`. -/
abbrev Cfg (V : Type*) := V → ℕ

/-- Total mass of a configuration on a finite vertex set. -/
def mass {V : Type*} [Fintype V] (C : Cfg V) : ℕ := ∑ v : V, C v

/-- Mass of a configuration restricted to a finset `S`. -/
def massOn {V : Type*} (C : Cfg V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, C v

/-- Unit configuration placing one pebble at `v`. -/
def single {V : Type*} [DecidableEq V] (v : V) : Cfg V :=
  fun x => if x = v then 1 else 0

/-- Support of a configuration. -/
def supp {V : Type*} [Fintype V] (C : Cfg V) : Finset V :=
  Finset.univ.filter fun v => 0 < C v

/-- Closed neighborhood of a vertex set `D` in a simple graph `G`. -/
def closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- Open exterior boundary `Γ(D) = N[D] \ D`. -/
def bdry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  closedNhd G D \ D

/-- Result of firing one pebble from `u` to `v`. -/
def move {V : Type*} [DecidableEq V] (C : Cfg V) (u v : V) : Cfg V :=
  fun x =>
    if x = u then C u - 2
    else if x = v then C v + 1
    else C x

/-- One legal pebbling step on `G`. -/
inductive Step {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Cfg V → Cfg V → Prop
  | fire {C : Cfg V} {u v : V} (hadj : G.Adj u v) (hge : 2 ≤ C u) : Step G C (move C u v)

/-- Multi-step reachability under legal pebbling moves. -/
def Reach {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Cfg V → Cfg V → Prop :=
  Relation.ReflTransGen (Step G)

/-- One legal pebbling step whose source lies in `S`. -/
inductive StepFrom {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Set V) :
    Cfg V → Cfg V → Prop
  | fire {C : Cfg V} {u v : V} (hu : u ∈ S) (hadj : G.Adj u v) (hge : 2 ≤ C u) :
      StepFrom G S C (move C u v)

/-- Reachability using only moves originating in `S`. -/
def ReachFrom {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Set V) :
    Cfg V → Cfg V → Prop :=
  Relation.ReflTransGen (StepFrom G S)

/-- `C` can deliver at least `k` pebbles to `r` on `G`. -/
def Delivers {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) (r : V) (k : ℕ) : Prop :=
  ∃ C', Reach G C C' ∧ k ≤ C' r

/-- `C` can deliver at least `k` pebbles to `r` using only moves originating in `S`. -/
def DeliversFrom {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Set V)
    (C : Cfg V) (r : V) (k : ℕ) : Prop :=
  ∃ C', ReachFrom G S C C' ∧ k ≤ C' r

/-- `C` solves root `r` (delivers at least 1 pebble). -/
def Solves {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) (r : V) : Prop :=
  Delivers G C r 1

/-- `C` avoids root `r` (never delivers a pebble). -/
def Avoider {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) (r : V) : Prop :=
  ¬ Solves G C r

/-- `p` is an upper bound on the rooted pebbling number `π(G, r)`. -/
def IsRootedPebblingBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  ∀ C : Cfg V, p ≤ mass C → Solves G C r

/-- `p` equals the exact rooted pebbling number `π(G, r)`. -/
def IsExactRootedPebbling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  IsRootedPebblingBound G r p ∧ (∀ q < p, ¬ IsRootedPebblingBound G r q)

/-- Rooted Class 0: `π(G, r) = |V|`. -/
def Class0At {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) : Prop :=
  IsExactRootedPebbling G r (Fintype.card V)

/-- Active vertices of `C`: vertices to which `C` can deliver at least 2 pebbles. -/
def Active {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) : Set V :=
  {v | Delivers G C v 2}

/-- Cartesian product `G □ H` of two simple graphs. -/
def cart {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact H.loopless.irrefl p.2 h2
    · exact G.loopless.irrefl p.1 h2⟩

/-! ### Basic properties of `move`, `Step`, `Reach`, and `mass` -/

lemma move_ne {V : Type*} [DecidableEq V] (C : Cfg V) {u v x : V}
    (hu : x ≠ u) (hv : x ≠ v) : move C u v x = C x := by
  simp [move, hu, hv]

lemma move_src {V : Type*} [DecidableEq V] (C : Cfg V) (u v : V) :
    move C u v u = C u - 2 := by
  simp [move]

lemma move_dst {V : Type*} [DecidableEq V] (C : Cfg V) {u v : V} (hne : v ≠ u) :
    move C u v v = C v + 1 := by
  simp [move, hne]

lemma move_mono {V : Type*} [DecidableEq V] {C D : Cfg V} (h : ∀ x, C x ≤ D x)
    (u v : V) : ∀ x, move C u v x ≤ move D u v x := by
  intro x
  unfold move
  split_ifs
  · exact Nat.sub_le_sub_right (h u) 2
  · exact Nat.add_le_add_right (h v) 1
  · exact h x

lemma move_add_right {V : Type*} [DecidableEq V] (C E : Cfg V) {u v : V}
    (hge : 2 ≤ C u) :
    move (fun x => C x + E x) u v = fun x => move C u v x + E x := by
  funext x
  unfold move
  split_ifs with h1 h2
  · subst h1; dsimp only; omega
  · subst h2; dsimp only; omega
  · rfl

lemma move_add_left {V : Type*} [DecidableEq V] (E C : Cfg V) {u v : V}
    (hge : 2 ≤ C u) :
    move (fun x => E x + C x) u v = fun x => E x + move C u v x := by
  funext x
  unfold move
  split_ifs with h1 h2
  · subst h1; dsimp only; omega
  · subst h2; dsimp only; omega
  · rfl

lemma mass_single {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    mass (single v) = 1 := by
  simp [mass, single]

lemma mass_move_eq {V : Type*} [Fintype V] [DecidableEq V] (C : Cfg V) {u v : V}
    (hne : u ≠ v) (hge : 2 ≤ C u) : mass (move C u v) + 1 = mass C := by
  unfold mass
  have hu : u ∈ (Finset.univ : Finset V) := mem_univ u
  have hv : v ∈ (Finset.univ : Finset V).erase u := mem_erase.mpr ⟨hne.symm, mem_univ v⟩
  have hsum : ∀ f : V → ℕ, ∑ x : V, f x = f u + f v + ∑ x ∈ (univ.erase u).erase v, f x := by
    intro f
    rw [← add_sum_erase _ _ hu, ← add_sum_erase _ _ hv, add_assoc]
  rw [hsum (move C u v), hsum C]
  have hrest : ∑ x ∈ (univ.erase u).erase v, move C u v x =
               ∑ x ∈ (univ.erase u).erase v, C x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [mem_erase] at hx
    exact move_ne C hx.2.1 hx.1
  rw [hrest, move_src, move_dst C hne.symm]
  omega

lemma step_mass_drop {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C C' : Cfg V} (h : Step G C C') : mass C' + 1 = mass C := by
  cases h with
  | fire hadj hge => exact mass_move_eq _ hadj.ne hge

lemma reach_mass_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C C' : Cfg V} (h : Reach G C C') : mass C' ≤ mass C := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    have := step_mass_drop hs
    omega

lemma reach_refl {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) :
    Reach G C C := Relation.ReflTransGen.refl

lemma reach_trans {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C₁ C₂ C₃ : Cfg V}
    (h1 : Reach G C₁ C₂) (h2 : Reach G C₂ C₃) : Reach G C₁ C₃ :=
  Relation.ReflTransGen.trans h1 h2

lemma step_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C₁ C₂ D₁ : Cfg V}
    (h : Step G C₁ C₂) (hle : ∀ x, C₁ x ≤ D₁ x) :
    ∃ D₂, Step G D₁ D₂ ∧ ∀ x, C₂ x ≤ D₂ x := by
  cases h with
  | fire hadj hge =>
    exact ⟨move D₁ _ _, Step.fire hadj (le_trans hge (hle _)), move_mono hle _ _⟩

lemma reach_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C₁ C₂ D₁ : Cfg V}
    (h : Reach G C₁ C₂) (hle : ∀ x, C₁ x ≤ D₁ x) :
    ∃ D₂, Reach G D₁ D₂ ∧ ∀ x, C₂ x ≤ D₂ x := by
  induction h generalizing D₁ with
  | refl => exact ⟨D₁, Relation.ReflTransGen.refl, hle⟩
  | tail _ hs ih =>
    obtain ⟨D₂, hr, hle₂⟩ := ih hle
    obtain ⟨D₃, hs', hle₃⟩ := step_mono hs hle₂
    exact ⟨D₃, Relation.ReflTransGen.tail hr hs', hle₃⟩

lemma delivers_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C D : Cfg V}
    {r : V} {k : ℕ} (hle : ∀ x, C x ≤ D x) (hd : Delivers G C r k) :
    Delivers G D r k := by
  obtain ⟨C', hr, hk⟩ := hd
  obtain ⟨D', hr', hle'⟩ := reach_mono hr hle
  exact ⟨D', hr', le_trans hk (hle' r)⟩

lemma delivers_of_le_k {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C : Cfg V}
    {r : V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hd : Delivers G C r k₂) :
    Delivers G C r k₁ := by
  obtain ⟨C', hr, hle⟩ := hd
  exact ⟨C', hr, le_trans hk hle⟩

lemma delivers_self {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) (r : V) :
    Delivers G C r (C r) :=
  ⟨C, reach_refl G C, le_rfl⟩

lemma reachFrom_to_reach {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {C C' : Cfg V} (h : ReachFrom G S C C') : Reach G C C' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    cases hs with
    | fire _ hadj hge => exact Relation.ReflTransGen.tail ih (Step.fire hadj hge)

lemma reachFrom_mono_set {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) {C C' : Cfg V} (h : ReachFrom G S C C') : ReachFrom G T C C' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    cases hs with
    | fire hu hadj hge => exact Relation.ReflTransGen.tail ih (StepFrom.fire (hST hu) hadj hge)

lemma reachFrom_add_right {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {C C' : Cfg V} (E : Cfg V) (h : ReachFrom G S C C') :
    ReachFrom G S (fun x => C x + E x) (fun x => C' x + E x) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hu hadj hge =>
      have hge' : 2 ≤ (fun x => Cmid x + E x) u := by dsimp; omega
      have hstep := StepFrom.fire (C := fun x => Cmid x + E x) hu hadj hge'
      rw [move_add_right Cmid E hge] at hstep
      exact Relation.ReflTransGen.tail ih hstep

lemma reachFrom_add_left {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    (E : Cfg V) {C C' : Cfg V} (h : ReachFrom G S C C') :
    ReachFrom G S (fun x => E x + C x) (fun x => E x + C' x) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hu hadj hge =>
      have hge' : 2 ≤ (fun x => E x + Cmid x) u := by dsimp; omega
      have hstep := StepFrom.fire (C := fun x => E x + Cmid x) hu hadj hge'
      rw [move_add_left E Cmid hge] at hstep
      exact Relation.ReflTransGen.tail ih hstep

lemma reach_add_right {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C C' : Cfg V} (E : Cfg V) (h : Reach G C C') :
    Reach G (fun x => C x + E x) (fun x => C' x + E x) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hadj hge =>
      have hstep := Step.fire (C := fun x => Cmid x + E x) hadj (by omega : 2 ≤ Cmid u + E u)
      rw [move_add_right Cmid E hge] at hstep
      exact Relation.ReflTransGen.tail ih hstep

lemma reach_add_left {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (E : Cfg V) {C C' : Cfg V} (h : Reach G C C') :
    Reach G (fun x => E x + C x) (fun x => E x + C' x) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hadj hge =>
      have hstep := Step.fire (C := fun x => E x + Cmid x) hadj (by omega : 2 ≤ E u + Cmid u)
      rw [move_add_left E Cmid hge] at hstep
      exact Relation.ReflTransGen.tail ih hstep

lemma delivers_add {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C₁ C₂ : Cfg V} {r : V} {k₁ k₂ : ℕ}
    (h1 : Delivers G C₁ r k₁) (h2 : Delivers G C₂ r k₂) :
    Delivers G (fun x => C₁ x + C₂ x) r (k₁ + k₂) := by
  obtain ⟨D₁, hr₁, hk₁⟩ := h1
  obtain ⟨D₂, hr₂, hk₂⟩ := h2
  refine ⟨fun x => D₁ x + D₂ x, ?_, Nat.add_le_add hk₁ hk₂⟩
  exact reach_trans (reach_add_right C₂ hr₁) (reach_add_left D₁ hr₂)

lemma deliversFrom_add {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {C₁ C₂ : Cfg V} {r : V} {k₁ k₂ : ℕ}
    (h1 : DeliversFrom G S C₁ r k₁) (h2 : DeliversFrom G S C₂ r k₂) :
    DeliversFrom G S (fun x => C₁ x + C₂ x) r (k₁ + k₂) := by
  obtain ⟨D₁, hr₁, hk₁⟩ := h1
  obtain ⟨D₂, hr₂, hk₂⟩ := h2
  refine ⟨fun x => D₁ x + D₂ x, ?_, Nat.add_le_add hk₁ hk₂⟩
  exact Relation.ReflTransGen.trans (reachFrom_add_right C₂ hr₁) (reachFrom_add_left D₁ hr₂)

lemma reachFrom_unchanged {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {C C' : Cfg V} (h : ReachFrom G S C C') {x : V} (hx : x ∉ S) :
    C x ≤ C' x := by
  induction h with
  | refl => exact le_rfl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hu _ _ =>
      have hne : x ≠ u := fun heq => hx (heq ▸ hu)
      by_cases hxv : x = v
      · subst hxv; rw [move_dst Cmid hne]; omega
      · rw [move_ne Cmid hne hxv]; exact ih

lemma reachFrom_eq_if_no_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {C C' : Cfg V} (h : ReachFrom G S C C') {x : V} (hx : x ∉ S)
    (hnadj : ∀ u ∈ S, ¬ G.Adj u x) : C' x = C x := by
  induction h with
  | refl => rfl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hu hadj _ =>
      have hne1 : x ≠ u := fun heq => hx (heq ▸ hu)
      have hne2 : x ≠ v := fun heq => hnadj u hu (heq ▸ hadj)
      rw [move_ne Cmid hne1 hne2, ih]

/-! ### First-Departure Principle (Live-Complex Isolation Engine) -/

/-- If no play with all move sources outside `P` ever puts `≥ 2` at any `p ∈ P`,
    then NO legal play can ever fire a vertex of `P`. -/
theorem first_departure_principle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Set V) (C : Cfg V)
    (hno_fire : ∀ C', ReachFrom G Pᶜ C C' → ∀ p ∈ P, C' p ≤ 1) :
    ∀ C', Reach G C C' → ReachFrom G Pᶜ C C' := by
  intro C' h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hadj hge =>
      by_cases hu : u ∈ P
      · have hle := hno_fire Cmid ih u hu
        omega
      · exact Relation.ReflTransGen.tail ih (StepFrom.fire hu hadj hge)

theorem avoider_of_first_departure {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Set V) (C : Cfg V) (r : V)
    (hno_root : ∀ C', ReachFrom G Pᶜ C C' → C' r = 0)
    (hno_fire : ∀ C', ReachFrom G Pᶜ C C' → ∀ p ∈ P, C' p ≤ 1) :
    Avoider G C r := by
  intro ⟨C', hr, hpos⟩
  have hr' := first_departure_principle G P C hno_fire C' hr
  have hz := hno_root C' hr'
  omega

/-- Auxiliary: adding a static padding stock supported on `P` commutes with `ReachFrom G Pᶜ`. -/
lemma reachFrom_pad_lift {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Set V) (C pad : Cfg V)
    (hpad_out : ∀ u ∉ P, pad u = 0) :
    ∀ X, ReachFrom G Pᶜ (fun x => C x + pad x) X →
      ∃ C', ReachFrom G Pᶜ C C' ∧ X = fun x => C' x + pad x := by
  intro X hX
  induction hX with
  | refl => exact ⟨C, Relation.ReflTransGen.refl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨Cmid, hrC, hEq⟩ := ih
    cases hs with
    | @fire u v hu hadj hge =>
      have hgeC : 2 ≤ Cmid u := by
        rw [hEq] at hge
        have hp0 : pad u = 0 := hpad_out u hu
        dsimp only at hge
        omega
      refine ⟨move Cmid u v, Relation.ReflTransGen.tail hrC (StepFrom.fire hu hadj hgeC), ?_⟩
      rw [hEq]
      exact move_add_right Cmid pad hgeC

/-- Outside-padding lemma: given a stock `C` vanishing on `P` such that no play
    originating outside `P` delivers a pebble to `r` or to any vertex of `P`,
    padding `P \ {r}` with singletons yields an `r`-avoider. -/
theorem outside_padding_avoider {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Set V) (C : Cfg V) (r : V)
    [DecidablePred (· ∈ P)]
    (hC_zero : ∀ p ∈ P, C p = 0)
    (hno_arr_r : ∀ C', ReachFrom G Pᶜ C C' → C' r = 0)
    (hno_arr_P : ∀ C', ReachFrom G Pᶜ C C' → ∀ p ∈ P, C' p = 0) :
    Avoider G (fun x => if x ∈ P ∧ x ≠ r then 1 else C x) r := by
  let pad : Cfg V := fun x => if x ∈ P ∧ x ≠ r then 1 else 0
  have hDC : (fun x => if x ∈ P ∧ x ≠ r then 1 else C x) = fun x => C x + pad x := by
    funext x
    unfold pad
    by_cases hx : x ∈ P ∧ x ≠ r
    · simp [hx, hC_zero x hx.1]
    · simp [hx]
  have hpad_out : ∀ u ∉ P, pad u = 0 := fun u hu => by simp [pad, hu]
  rw [hDC]
  refine avoider_of_first_departure G P (fun x => C x + pad x) r ?_ ?_
  · intro D' hrD
    obtain ⟨C'', hrC, hEq⟩ := reachFrom_pad_lift G P C pad hpad_out D' hrD
    rw [hEq]; dsimp only
    have := hno_arr_r C'' hrC
    simp [pad, this]
  · intro D' hrD p hpP
    obtain ⟨C'', hrC, hEq⟩ := reachFrom_pad_lift G P C pad hpad_out D' hrD
    rw [hEq]; dsimp only
    have := hno_arr_P C'' hrC p hpP
    unfold pad
    split_ifs <;> omega

/-- General outside-padding lemma allowing `1` arrival on non-padded boundary sites. -/
theorem outside_padding_avoider_le_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P padSet : Set V) (C : Cfg V) (r : V)
    [DecidablePred (· ∈ padSet)]
    (hC_zero : ∀ p ∈ P, C p = 0)
    (hno_arr_r : ∀ C', ReachFrom G Pᶜ C C' → C' r = 0)
    (hno_arr_P : ∀ C', ReachFrom G Pᶜ C C' → ∀ p ∈ P, C' p ≤ 1)
    (hpad_sub : padSet ⊆ P \ {r})
    (hpad_zero : ∀ C', ReachFrom G Pᶜ C C' → ∀ p ∈ padSet, C' p = 0) :
    Avoider G (fun x => if x ∈ padSet then 1 else C x) r := by
  let pad : Cfg V := fun x => if x ∈ padSet then 1 else 0
  have hDC : (fun x => if x ∈ padSet then 1 else C x) = fun x => C x + pad x := by
    funext x; unfold pad
    by_cases hx : x ∈ padSet
    · simp [hx, hC_zero x (hpad_sub hx).1]
    · simp [hx]
  have hpad_out : ∀ u ∉ P, pad u = 0 := fun u hu => by
    have : u ∉ padSet := fun h => hu (hpad_sub h).1
    simp [pad, this]
  rw [hDC]
  refine avoider_of_first_departure G P (fun x => C x + pad x) r ?_ ?_
  · intro D' hrD
    obtain ⟨C'', hrC, hEq⟩ := reachFrom_pad_lift G P C pad hpad_out D' hrD
    rw [hEq]; dsimp only
    have hnotr : r ∉ padSet := fun hp => (hpad_sub hp).2 rfl
    simp [pad, hnotr, hno_arr_r C'' hrC]
  · intro D' hrD p hpP
    obtain ⟨C'', hrC, hEq⟩ := reachFrom_pad_lift G P C pad hpad_out D' hrD
    rw [hEq]; dsimp only
    unfold pad
    by_cases hp : p ∈ padSet
    · simp [hp, hpad_zero C'' hrC p hp]
    · simp [hp, hno_arr_P C'' hrC p hpP]

/-- Padding unreachable vertices with singletons preserves `Avoider`:
    if `C` avoids `r`, and no vertex in `U` is individually solvable from `C`,
    then adding `1` pebble at every `u ∈ U` yields an `r`-avoider. -/
theorem pad_unreachable_avoider {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : Cfg V) (r : V) (U : Set V)
    [DecidablePred (· ∈ U)]
    (hr_not : r ∉ U)
    (hU_unreach : ∀ u ∈ U, ¬ Solves G C u)
    (hr_unreach : ¬ Solves G C r) :
    Avoider G (fun x => C x + if x ∈ U then 1 else 0) r := by
  let P : Set V := U ∪ {r}
  let pad : Cfg V := fun x => if x ∈ U then 1 else 0
  have hpad_out : ∀ u ∉ P, pad u = 0 := fun u hu => by
    have : u ∉ U := fun h => hu (Or.inl h)
    simp [pad, this]
  refine avoider_of_first_departure G P (fun x => C x + pad x) r ?_ ?_
  · intro D' hrD
    obtain ⟨C'', hrC, hEq⟩ := reachFrom_pad_lift G P C pad hpad_out D' hrD
    rw [hEq]; dsimp only
    have hCr : C'' r = 0 := by
      by_contra hne
      exact hr_unreach ⟨C'', reachFrom_to_reach hrC, Nat.pos_of_ne_zero hne⟩
    simp [pad, hr_not, hCr]
  · intro D' hrD p hpP
    obtain ⟨C'', hrC, hEq⟩ := reachFrom_pad_lift G P C pad hpad_out D' hrD
    rw [hEq]; dsimp only
    unfold pad
    rcases hpP with hpU | hpr
    · have hCp : C'' p = 0 := by
        by_contra hne
        exact hU_unreach p hpU ⟨C'', reachFrom_to_reach hrC, Nat.pos_of_ne_zero hne⟩
      simp [hpU, hCp]
    · subst hpr
      have hCr : C'' p = 0 := by
        by_contra hne
        exact hr_unreach ⟨C'', reachFrom_to_reach hrC, Nat.pos_of_ne_zero hne⟩
      simp [hr_not, hCr]

/-- Padding unreachable non-root vertices yields the exact unreachable-site bound:
    if `C` avoids `r` and `π(G, r) ≤ p`, then `mass C + |U| + 1 ≤ p` for every
    finset `U` of non-root vertices individually unreachable from `C`. -/
theorem mass_add_unreachable_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Cfg V) (r : V) (p : ℕ) (U : Finset V)
    (hp : IsRootedPebblingBound G r p)
    (havoid : Avoider G C r)
    (hr_not : r ∉ U)
    (hU : ∀ u ∈ U, ¬ Solves G C u) :
    mass C + U.card + 1 ≤ p := by
  let P : Set V := (U : Set V) ∪ {r}
  let pad : Cfg V := fun x => if x ∈ U then 1 else 0
  have hpad_out : ∀ u ∉ P, pad u = 0 := fun u hu => by
    have : u ∉ U := fun h => hu (Or.inl h)
    simp [pad, this]
  have hpad : Avoider G (fun x => C x + pad x) r := by
    refine avoider_of_first_departure G P (fun x => C x + pad x) r ?_ ?_
    · intro D' hrD
      obtain ⟨C'', hrC, hEq⟩ := reachFrom_pad_lift G P C pad hpad_out D' hrD
      rw [hEq]; dsimp only
      have hCr : C'' r = 0 := by
        by_contra hne
        exact havoid ⟨C'', reachFrom_to_reach hrC, Nat.pos_of_ne_zero hne⟩
      simp [pad, hr_not, hCr]
    · intro D' hrD v hvP
      obtain ⟨C'', hrC, hEq⟩ := reachFrom_pad_lift G P C pad hpad_out D' hrD
      rw [hEq]; dsimp only
      unfold pad
      rcases hvP with hvU | hvr
      · have hCv : C'' v = 0 := by
          by_contra hne
          exact hU v hvU ⟨C'', reachFrom_to_reach hrC, Nat.pos_of_ne_zero hne⟩
        have hvU' : v ∈ U := hvU
        simp [hvU', hCv]
      · subst hvr
        have hCr : C'' v = 0 := by
          by_contra hne
          exact havoid ⟨C'', reachFrom_to_reach hrC, Nat.pos_of_ne_zero hne⟩
        simp [hr_not, hCr]
  have hmass : mass (fun x => C x + pad x) = mass C + U.card := by
    unfold mass pad
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext x; simp
  by_contra hlt
  push Not at hlt
  exact hpad (hp _ (by omega))

/-- Every finite graph has `|V| ≤ π(G, r)` (all-singletons avoider outside `r`). -/
theorem card_le_rooted_pebbling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p : ℕ) (hp : IsRootedPebblingBound G r p) :
    Fintype.card V ≤ p := by
  let C : Cfg V := fun x => if x = r then 0 else 1
  have hC_av : Avoider G C r := by
    refine avoider_of_first_departure G Set.univ C r ?_ ?_
    · intro C' hr
      have hC' : C' = C := by
        induction hr with
        | refl => rfl
        | tail _ hs _ => cases hs with | fire hu _ _ => exact absurd (Set.mem_univ _) hu
      simp [hC', C]
    · intro C' hr x _
      have hC' : C' = C := by
        induction hr with
        | refl => rfl
        | tail _ hs _ => cases hs with | fire hu _ _ => exact absurd (Set.mem_univ _) hu
      rw [hC']; dsimp [C]; split_ifs <;> omega
  have hmass : mass C + 1 = Fintype.card V := by
    unfold mass
    have hsum : ∑ x : V, (if x = r then (0 : ℕ) else 1) = ∑ x ∈ Finset.univ.erase r, 1 := by
      rw [← add_sum_erase _ _ (mem_univ r)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [(mem_erase.mp hx).1]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (mem_univ r),
        Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  by_contra hlt
  push Not at hlt
  exact hC_av (hp C (by omega))

end PaperT
