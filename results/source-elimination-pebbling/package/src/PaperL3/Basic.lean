import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core definitions for source elimination and neighborhood-supported pebbling

Defines pebble configurations, legal moves, execution traces, the exact
source-deleted graph `G - E(z)`, additive reserve monotonicity, minimal
winning demands, and the helper-stock restriction on `N(z)`.
-/

namespace PaperL3

universe u
variable {V : Type u}

/-- A nonnegative integral pebble configuration on vertex set `V`. -/
abbrev Config (V : Type u) := V → ℕ

/-- Pointwise sum of two configurations. -/
def configAdd (A B : Config V) : Config V := fun v => A v + B v

@[simp] theorem configAdd_apply (A B : Config V) (v : V) :
    configAdd A B v = A v + B v := rfl

theorem configAdd_comm (A B : Config V) : configAdd A B = configAdd B A := by
  funext v; simp [configAdd, Nat.add_comm]

theorem configAdd_assoc (A B C : Config V) :
    configAdd (configAdd A B) C = configAdd A (configAdd B C) := by
  funext v; simp [configAdd, Nat.add_assoc]

/-- Pointwise dominance between configurations. -/
def ConfigLe (A B : Config V) : Prop := ∀ v, A v ≤ B v

theorem configLe_refl (A : Config V) : ConfigLe A A := fun _ => Nat.le_refl _

theorem configLe_trans {A B C : Config V} (h1 : ConfigLe A B) (h2 : ConfigLe B C) :
    ConfigLe A C := fun v => Nat.le_trans (h1 v) (h2 v)

/-- A pile of `k` pebbles located at vertex `u`. -/
def purePile [DecidableEq V] (u : V) (k : ℕ) : Config V :=
  fun v => if v = u then k else 0

@[simp] theorem purePile_self [DecidableEq V] (u : V) (k : ℕ) :
    purePile u k u = k := by simp [purePile]

theorem purePile_ne [DecidableEq V] {u v : V} (h : v ≠ u) (k : ℕ) :
    purePile u k v = 0 := by simp [purePile, h]

/-- Unit indicator configuration at vertex `r`. -/
def oneAt [DecidableEq V] (r : V) : Config V := purePile r 1

/-- Total mass of a configuration on a finite vertex set. -/
def configMass [Fintype V] (C : Config V) : ℕ := ∑ v ∈ Finset.univ, C v

/-- Coordinate update of firing one pebble from `u` to `v`. -/
def stepUpdate [DecidableEq V] (C : Config V) (u v : V) : Config V :=
  fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w

theorem stepUpdate_source [DecidableEq V] (C : Config V) (u v : V) :
    stepUpdate C u v u = C u - 2 := by simp [stepUpdate]

theorem stepUpdate_target [DecidableEq V] (C : Config V) {u v : V} (h : u ≠ v) :
    stepUpdate C u v v = C v + 1 := by simp [stepUpdate, h.symm]

theorem stepUpdate_other [DecidableEq V] (C : Config V) {u v w : V}
    (hu : w ≠ u) (hv : w ≠ v) : stepUpdate C u v w = C w := by
  simp [stepUpdate, hu, hv]

/-- One legal adjacent pebbling move removes 2 pebbles at `u` and adds 1 at `v`. -/
inductive PebblingStep (G : SimpleGraph V) : Config V → Config V → Prop where
  | move (u v : V) (C C' : Config V) (adj : G.Adj u v) (stock : 2 ≤ C u)
      (source : C' u = C u - 2) (target : C' v = C v + 1)
      (other : ∀ w, w ≠ u → w ≠ v → C' w = C w) : PebblingStep G C C'

/-- Finite reflexive-transitive sequence of legal pebbling moves. -/
inductive Steps (G : SimpleGraph V) : Config V → Config V → Prop where
  | refl (C : Config V) : Steps G C C
  | step {C D E : Config V} : PebblingStep G C D → Steps G D E → Steps G C E

/-- Ordered list of directed edges witnessing a legal execution. -/
inductive MoveTrace [DecidableEq V] (G : SimpleGraph V) :
    Config V → List (V × V) → Config V → Prop where
  | nil (C : Config V) : MoveTrace G C [] C
  | cons {C E : Config V} {u v : V} {moves : List (V × V)}
      (adj : G.Adj u v) (stock : 2 ≤ C u)
      (tail : MoveTrace G (stepUpdate C u v) moves E) :
      MoveTrace G C ((u, v) :: moves) E

/-- At least `k` pebbles can be placed on `r`. -/
def CanReachK (G : SimpleGraph V) (C : Config V) (r : V) (k : ℕ) : Prop :=
  ∃ D, Steps G C D ∧ k ≤ D r

/-- At least one pebble can be placed on `r`. -/
def Reachable (G : SimpleGraph V) (C : Config V) (r : V) : Prop :=
  CanReachK G C r 1

theorem stepUpdate_legal [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    {u v : V} (adj : G.Adj u v) (stock : 2 ≤ C u) :
    PebblingStep G C (stepUpdate C u v) :=
  PebblingStep.move u v C _ adj stock (stepUpdate_source C u v)
    (stepUpdate_target C (G.ne_of_adj adj)) (fun _ hu hv => stepUpdate_other C hu hv)

theorem Steps.trans {G : SimpleGraph V} {C D E : Config V}
    (first : Steps G C D) (rest : Steps G D E) : Steps G C E := by
  induction first with
  | refl => exact rest
  | step h _ ih => exact Steps.step h (ih rest)

theorem Steps.single {G : SimpleGraph V} {C D : Config V}
    (h : PebblingStep G C D) : Steps G C D := Steps.step h (Steps.refl D)

theorem MoveTrace.toSteps [DecidableEq V] {G : SimpleGraph V} {C D : Config V}
    {moves : List (V × V)} (h : MoveTrace G C moves D) : Steps G C D := by
  induction h with
  | nil C => exact Steps.refl C
  | cons adj stock _ ih => exact Steps.step (stepUpdate_legal G _ adj stock) ih

theorem MoveTrace.append [DecidableEq V] {G : SimpleGraph V} {C D E : Config V}
    {xs ys : List (V × V)} (h1 : MoveTrace G C xs D) (h2 : MoveTrace G D ys E) :
    MoveTrace G C (xs ++ ys) E := by
  induction h1 with
  | nil _ => simpa using h2
  | @cons c0 e0 u0 v0 ms adj stock _ ih =>
    exact MoveTrace.cons adj stock (ih h2)

theorem steps_to_moveTrace [DecidableEq V] {G : SimpleGraph V} {C D : Config V}
    (h : Steps G C D) : ∃ moves : List (V × V), MoveTrace G C moves D := by
  induction h with
  | refl C => exact ⟨[], MoveTrace.nil C⟩
  | @step C D E first _ ih =>
    obtain ⟨moves, htail⟩ := ih
    cases first with
    | move u v _ _ adj stock hsrc hdst hoth =>
      have hEq : D = stepUpdate C u v := by
        funext w
        by_cases hu : w = u
        · subst w; rw [hsrc, stepUpdate_source]
        · by_cases hv : w = v
          · subst w
            have hne : u ≠ v := G.ne_of_adj adj
            rw [hdst, stepUpdate_target C hne]
          · rw [hoth w hu hv, stepUpdate_other C hu hv]
      rw [hEq] at htail
      exact ⟨(u, v) :: moves, MoveTrace.cons adj stock htail⟩

theorem step_add_reserve [DecidableEq V] (G : SimpleGraph V)
    {A A' B : Config V} (h : PebblingStep G A A') :
    PebblingStep G (configAdd A B) (configAdd A' B) := by
  cases h with
  | move u v _ _ adj stock source target other =>
    refine PebblingStep.move u v _ _ adj (by simp [configAdd]; omega) ?_ ?_ ?_
    · rw [configAdd_apply, configAdd_apply, source]; omega
    · rw [configAdd_apply, configAdd_apply, target]; omega
    · intro w hu hv; rw [configAdd_apply, configAdd_apply, other w hu hv]

theorem steps_add_reserve [DecidableEq V] (G : SimpleGraph V)
    {A A' B : Config V} (h : Steps G A A') :
    Steps G (configAdd A B) (configAdd A' B) := by
  induction h with
  | refl => exact Steps.refl _
  | step first _ ih => exact Steps.step (step_add_reserve G first) ih

theorem steps_add_reserve_left [DecidableEq V] (G : SimpleGraph V)
    (B : Config V) {A A' : Config V} (h : Steps G A A') :
    Steps G (configAdd B A) (configAdd B A') := by
  rw [configAdd_comm B A, configAdd_comm B A']
  exact steps_add_reserve G h

theorem steps_monotone [DecidableEq V] (G : SimpleGraph V)
    {A A' B : Config V} (h : Steps G A A') (hle : ConfigLe A B) :
    ∃ B', Steps G B B' ∧ ConfigLe A' B' := by
  let diff : Config V := fun v => B v - A v
  have hB : B = configAdd A diff := by
    funext v
    have hv := hle v
    simp [configAdd, diff]; omega
  refine ⟨configAdd A' diff, ?_, ?_⟩
  · rw [hB]; exact steps_add_reserve G h
  · intro v; simp [configAdd]

theorem reachable_mono [DecidableEq V] {G : SimpleGraph V} {A B : Config V} {r : V}
    (h : Reachable G A r) (hle : ConfigLe A B) : Reachable G B r := by
  obtain ⟨A', hsteps, hr⟩ := h
  obtain ⟨B', hsteps', hle'⟩ := steps_monotone G hsteps hle
  exact ⟨B', hsteps', Nat.le_trans hr (hle' r)⟩

/-- Repeatedly firing one legal edge `k` times. -/
theorem edge_fire_many [DecidableEq V] (G : SimpleGraph V) {u v : V}
    (adj : G.Adj u v) (C : Config V) (k : ℕ) (stock : 2 * k ≤ C u) :
    ∃ D, Steps G C D ∧ D u = C u - 2 * k ∧ D v = C v + k ∧
      ∀ w, w ≠ u → w ≠ v → D w = C w := by
  induction k generalizing C with
  | zero => exact ⟨C, Steps.refl C, by simp, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    let C' := stepUpdate C u v
    have hstep := stepUpdate_legal G C adj (by omega)
    have hnext : 2 * k ≤ C' u := by simp [C', stepUpdate_source]; omega
    obtain ⟨D, hrest, huD, hvD, hothD⟩ := ih C' hnext
    refine ⟨D, Steps.step hstep hrest, ?_, ?_, ?_⟩
    · rw [huD]; simp [C', stepUpdate_source]; omega
    · rw [hvD]; simp [C', stepUpdate_target C (G.ne_of_adj adj)]; omega
    · intro w hu hv; rw [hothD w hu hv]; simp [C', stepUpdate_other C hu hv]

/-- Exact source-deleted spanning subgraph `G - E(z)`:
all edges incident to `z` are removed, while every vertex (including `z` and
any neighbor `r ∈ N(z)`) is retained. -/
def sourceDeletedGraph (G : SimpleGraph V) (z : V) : SimpleGraph V where
  Adj u v := u ≠ z ∧ v ≠ z ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2.2⟩

theorem sourceDeletedGraph_adj_iff (G : SimpleGraph V) (z u v : V) :
    (sourceDeletedGraph G z).Adj u v ↔ u ≠ z ∧ v ≠ z ∧ G.Adj u v := Iff.rfl

theorem steps_of_sourceDeleted [DecidableEq V] (G : SimpleGraph V) (z : V)
    {C D : Config V} (h : Steps (sourceDeletedGraph G z) C D) : Steps G C D := by
  induction h with
  | refl C => exact Steps.refl C
  | step first _ ih =>
    cases first with
    | move u v _ _ hadj stock hsrc hdst hoth =>
      exact Steps.step (PebblingStep.move u v _ _ hadj.2.2 stock hsrc hdst hoth) ih

theorem reachable_of_sourceDeleted [DecidableEq V] (G : SimpleGraph V) (z r : V)
    {C : Config V} (h : Reachable (sourceDeletedGraph G z) C r) : Reachable G C r := by
  obtain ⟨D, hsteps, hr⟩ := h
  exact ⟨D, steps_of_sourceDeleted G z hsteps, hr⟩

/-- Restriction of a configuration to the open neighborhood `N(z)`. -/
def helperStock (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (a : Config V) : Config V :=
  fun v => if G.Adj z v then a v else 0

theorem helperStock_eq_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (a : Config V) (x : V) (hx : G.Adj z x) :
    helperStock G z a x = a x := by simp [helperStock, hx]

theorem helperStock_eq_zero_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (a : Config V) (x : V) (hx : ¬ G.Adj z x) :
    helperStock G z a x = 0 := by simp [helperStock, hx]

theorem helperStock_coordinate (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (z : V) (a : Config V) (x : V) :
    helperStock G z a x = ∑ v ∈ G.neighborFinset z, if v = x then a v else 0 := by
  by_cases hx : G.Adj z x
  · have hmem : x ∈ G.neighborFinset z := (G.mem_neighborFinset z x).2 hx
    rw [helperStock_eq_of_adj G z a x hx, Finset.sum_eq_single x]
    · simp
    · intro v _ hvx; simp [hvx]
    · intro hnot; exact (hnot hmem).elim
  · rw [helperStock_eq_zero_of_not_adj G z a x hx]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    by_cases hvx : v = x
    · subst v; exact (hx ((G.mem_neighborFinset z x).1 hv)).elim
    · simp [hvx]

/-- Closed-neighborhood support predicate: `supp(C) ⊆ N[z]`. -/
def SupportedOnClosedNbhd (G : SimpleGraph V) (z : V) (C : Config V) : Prop :=
  ∀ v, v ≠ z → G.Adj z v ∨ C v = 0

/-- Every configuration supported on `N[z]` decomposes into its source pile
and its open-neighborhood helper stock. -/
theorem supported_stock_decomposition (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (z : V) (C : Config V) (hsupport : SupportedOnClosedNbhd G z C) :
    C = configAdd (purePile z (C z)) (helperStock G z C) := by
  funext v
  by_cases hv : v = z
  · subst v
    have hz : helperStock G z C z = 0 :=
      helperStock_eq_zero_of_not_adj G z C z (G.loopless.irrefl z)
    simp [configAdd, purePile, hz]
  · rcases hsupport v hv with hadj | hzero
    · simp [configAdd, purePile, hv, helperStock, hadj]
    · by_cases hadj : G.Adj z v
      · simp [configAdd, purePile, hv, helperStock, hadj, hzero]
      · simp [configAdd, purePile, hv, helperStock, hadj, hzero]

/-- A componentwise-minimal winning one-pebble demand at `r`. -/
def IsMinimalDemand (G : SimpleGraph V) (r : V) (w : Config V) : Prop :=
  CanReachK G w r 1 ∧ ∀ u, CanReachK G u r 1 → ConfigLe u w → ConfigLe w u

theorem no_pebbling_step_from_zero (G : SimpleGraph V) (D : Config V)
    (h : PebblingStep G (fun _ => 0) D) : False := by
  cases h with
  | move _ _ _ _ _ stock _ _ _ => simp at stock

theorem zero_execution_stays_zero (G : SimpleGraph V) (D : Config V)
    (h : Steps G (fun _ => 0) D) : D = fun _ => 0 := by
  cases h with
  | refl => rfl
  | step first _ => exact False.elim (no_pebbling_step_from_zero G _ first)

/-- The unit indicator `oneAt r` is always a minimal winning demand at `r`. -/
theorem unitDemand_is_minimal [DecidableEq V] (G : SimpleGraph V) (r : V) :
    IsMinimalDemand G r (oneAt r) := by
  refine ⟨⟨oneAt r, Steps.refl _, by simp [oneAt]⟩, ?_⟩
  intro u hu hle v
  have hr : 1 ≤ u r := by
    by_contra hnot
    have hr0 : u r = 0 := by omega
    have hzero : u = fun _ => 0 := by
      funext w
      by_cases hw : w = r
      · subst w; exact hr0
      · have hb := hle w; simp [oneAt, purePile, hw] at hb; omega
    obtain ⟨D, run, del⟩ := hu
    rw [hzero] at run
    have hD := zero_execution_stays_zero G D run
    rw [hD] at del; simp at del
  by_cases hv : v = r
  · subst v; simpa [oneAt] using hr
  · simp [oneAt, purePile, hv]

theorem configMass_lt_of_le_not_reverse [Fintype V] (A B : Config V)
    (hle : ConfigLe A B) (hnot : ¬ ConfigLe B A) : configMass A < configMass B := by
  classical
  have hlt : ∃ v ∈ Finset.univ, A v < B v := by
    by_contra hn
    apply hnot
    intro v
    by_contra hv
    exact hn ⟨v, Finset.mem_univ v, by omega⟩
  obtain ⟨v, hv, hstrict⟩ := hlt
  exact Finset.sum_lt_sum (fun x _ => hle x) ⟨v, hv, hstrict⟩

/-- Every winning configuration on a finite graph dominates a
componentwise-minimal winning demand. -/
theorem exists_minimal_demand_below [Fintype V] (G : SimpleGraph V) (r : V)
    (C : Config V) (hwin : CanReachK G C r 1) :
    ∃ w, IsMinimalDemand G r w ∧ ConfigLe w C := by
  suffices h : ∀ n, ∀ C : Config V, configMass C = n → CanReachK G C r 1 →
      ∃ w, IsMinimalDemand G r w ∧ ConfigLe w C from h (configMass C) C rfl hwin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hmass hwin
    by_cases hmin : ∀ u, CanReachK G u r 1 → ConfigLe u C → ConfigLe C u
    · exact ⟨C, ⟨hwin, hmin⟩, configLe_refl C⟩
    · push Not at hmin
      obtain ⟨u, hwinU, huC, hnotCU⟩ := hmin
      have hdrop : configMass u < n := by
        rw [← hmass]; exact configMass_lt_of_le_not_reverse u C huC hnotCU
      obtain ⟨w, hwmin, hwU⟩ := ih (configMass u) hdrop u rfl hwinU
      exact ⟨w, hwmin, configLe_trans hwU huC⟩

end PaperL3
