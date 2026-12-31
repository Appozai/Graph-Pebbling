import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Operational graph pebbling on finite simple graphs, residual reserve
lifting, mass accounting, and weak-homomorphism pushforward. -/

namespace PaperD2

universe u v

/-- A pebble configuration assigns a nonnegative integer stock to each vertex. -/
abbrev Config (V : Type u) := V → ℕ

variable {V : Type u} {W : Type v}

/-- One legal adjacent pebbling move removes two pebbles from `u` and adds one to `v`. -/
inductive PebblingStep (G : SimpleGraph V) : Config V → Config V → Prop where
  | move (u v : V) (C C' : Config V) (adj : G.Adj u v) (stock : 2 ≤ C u)
      (source : C' u = C u - 2) (target : C' v = C v + 1)
      (other : ∀ w, w ≠ u → w ≠ v → C' w = C w) : PebblingStep G C C'

/-- Finite reflexive-transitive sequence of legal pebbling moves. -/
inductive Steps (G : SimpleGraph V) : Config V → Config V → Prop where
  | refl (C : Config V) : Steps G C C
  | step {C D E : Config V} : PebblingStep G C D → Steps G D E → Steps G C E

/-- Reachability of at least `k` pebbles at vertex `r`. -/
def CanReachK (G : SimpleGraph V) (C : Config V) (r : V) (k : ℕ) : Prop :=
  ∃ D, Steps G C D ∧ k ≤ D r

/-- Reachability of at least one pebble at vertex `r`. -/
def Reachable (G : SimpleGraph V) (C : Config V) (r : V) : Prop :=
  CanReachK G C r 1

/-- Pointwise coordinate update for a single move from `u` to `v`. -/
def stepUpdate [DecidableEq V] (C : Config V) (u v : V) : Config V :=
  fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w

theorem stepUpdate_source [DecidableEq V] (C : Config V) (u v : V) :
    stepUpdate C u v u = C u - 2 := by
  simp [stepUpdate]

theorem stepUpdate_target [DecidableEq V] (C : Config V) {u v : V} (h : u ≠ v) :
    stepUpdate C u v v = C v + 1 := by
  simp [stepUpdate, h.symm]

theorem stepUpdate_other [DecidableEq V] (C : Config V) {u v w : V}
    (hu : w ≠ u) (hv : w ≠ v) : stepUpdate C u v w = C w := by
  simp [stepUpdate, hu, hv]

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
    (h : PebblingStep G C D) : Steps G C D :=
  Steps.step h (Steps.refl D)

theorem canReachK_of_stock (G : SimpleGraph V) (C : Config V) (r : V)
    (k : ℕ) (stock : k ≤ C r) : CanReachK G C r k :=
  ⟨C, Steps.refl C, stock⟩

theorem canReachK_zero (G : SimpleGraph V) (C : Config V) (r : V) :
    CanReachK G C r 0 :=
  canReachK_of_stock G C r 0 (Nat.zero_le _)

/-- Pointwise partial order on configurations. -/
def ConfigLe (C D : Config V) : Prop := ∀ v, C v ≤ D v

theorem configLe_refl (C : Config V) : ConfigLe C C := fun _ => Nat.le_refl _

theorem configLe_trans {C D E : Config V} (h : ConfigLe C D) (j : ConfigLe D E) :
    ConfigLe C E := fun v => Nat.le_trans (h v) (j v)

/-- Pointwise addition of configurations. -/
def configAdd (A B : Config V) : Config V := fun v => A v + B v

@[simp] theorem configAdd_apply (A B : Config V) (v : V) :
    configAdd A B v = A v + B v := rfl

theorem pebblingStep_monotone [DecidableEq V] (G : SimpleGraph V)
    {C C' D : Config V} (step : PebblingStep G C C') (larger : ConfigLe C D) :
    ∃ D', PebblingStep G D D' ∧ ConfigLe C' D' := by
  cases step with
  | move u v _ _ adj stock hu hv other =>
    refine ⟨stepUpdate D u v, stepUpdate_legal G D adj (Nat.le_trans stock (larger u)), ?_⟩
    intro w
    by_cases a : w = u
    · subst w
      rw [stepUpdate_source, hu]
      exact Nat.sub_le_sub_right (larger u) 2
    · by_cases b : w = v
      · subst w
        rw [stepUpdate_target D (G.ne_of_adj adj), hv]
        exact Nat.add_le_add_right (larger v) 1
      · rw [stepUpdate_other D a b, other w a b]
        exact larger w

theorem steps_monotone [DecidableEq V] (G : SimpleGraph V)
    {C C' D : Config V} (steps : Steps G C C') (larger : ConfigLe C D) :
    ∃ D', Steps G D D' ∧ ConfigLe C' D' := by
  induction steps generalizing D with
  | refl => exact ⟨D, Steps.refl D, larger⟩
  | step first _ ih =>
    obtain ⟨E, move, above⟩ := pebblingStep_monotone G first larger
    obtain ⟨F, rest, final⟩ := ih above
    exact ⟨F, Steps.step move rest, final⟩

theorem canReachK_monotone [DecidableEq V] (G : SimpleGraph V)
    {C D : Config V} (r : V) (k : ℕ) (h : CanReachK G C r k)
    (larger : ConfigLe C D) : CanReachK G D r k := by
  obtain ⟨C', steps, stock⟩ := h
  obtain ⟨D', simulation, above⟩ := steps_monotone G steps larger
  exact ⟨D', simulation, Nat.le_trans stock (above r)⟩

theorem step_add_reserve [DecidableEq V] (G : SimpleGraph V)
    {A A' B : Config V} (h : PebblingStep G A A') :
    PebblingStep G (configAdd A B) (configAdd A' B) := by
  cases h with
  | move u v _ _ adj stock source target other =>
    refine PebblingStep.move u v _ _ adj (by simp [configAdd]; omega) ?_ ?_ ?_
    · rw [configAdd_apply, configAdd_apply, source]; omega
    · rw [configAdd_apply, configAdd_apply, target]; omega
    · intro w hu hv
      rw [configAdd_apply, configAdd_apply, other w hu hv]

theorem steps_add_reserve [DecidableEq V] (G : SimpleGraph V)
    {A A' B : Config V} (h : Steps G A A') :
    Steps G (configAdd A B) (configAdd A' B) := by
  induction h with
  | refl => exact Steps.refl _
  | step first _ ih => exact Steps.step (step_add_reserve G first) ih

theorem steps_add_reserve_left [DecidableEq V] (G : SimpleGraph V)
    (B A A' : Config V) (h : Steps G A A') :
    Steps G (configAdd B A) (configAdd B A') := by
  have hsum : Steps G (configAdd A B) (configAdd A' B) :=
    steps_add_reserve G (B := B) h
  have hstart : configAdd B A = configAdd A B := by
    funext v; simp [configAdd, Nat.add_comm]
  have hfinish : configAdd A' B = configAdd B A' := by
    funext v; simp [configAdd, Nat.add_comm]
  rw [hstart, ← hfinish]
  exact hsum

/-- Total number of pebbles in a finite configuration. -/
def mass [Fintype V] (C : Config V) : ℕ := ∑ v ∈ Finset.univ, C v

/-- Occupied support of a finite configuration. -/
def support [Fintype V] [DecidableEq V] (C : Config V) : Finset V :=
  Finset.univ.filter fun v => 0 < C v

theorem weightedPotential_move_exact [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (w : V → ℕ) {u v : V} {C C' : Config V}
    (hadj : G.Adj u v) (stock : 2 ≤ C u)
    (hsource : C' u = C u - 2) (htarget : C' v = C v + 1)
    (hother : ∀ x, x ≠ u → x ≠ v → C' x = C x) :
    (∑ x ∈ Finset.univ, C' x * w x) + 2 * w u =
      (∑ x ∈ Finset.univ, C x * w x) + w v := by
  have hu : u ≠ v := G.ne_of_adj hadj
  have hpoint : ∀ x, C' x * w x + (if x = u then 2 * w u else 0) =
      C x * w x + (if x = v then w v else 0) := by
    intro x
    by_cases hxu : x = u
    · subst x
      simp only [ite_eq_right hu]
      rw [hsource]
      calc (C u - 2) * w u + 2 * w u = (C u - 2 + 2) * w u := by rw [Nat.add_mul]
        _ = C u * w u := by rw [Nat.sub_add_cancel stock]
    · by_cases hxv : x = v
      · subst x
        simp only [ite_eq_right (Ne.symm hu)]
        rw [htarget, Nat.add_mul]
        simp
      · simp only [ite_eq_right hxu, ite_eq_right hxv]
        rw [hother x hxu hxv]
  have hsum :
      (∑ x ∈ Finset.univ, (C' x * w x + if x = u then 2 * w u else 0)) =
        ∑ x ∈ Finset.univ, (C x * w x + if x = v then w v else 0) :=
    Finset.sum_congr rfl fun x _ => hpoint x
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  exact hsum

theorem mass_step_exact [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {C C' : Config V} (hstep : PebblingStep G C C') :
    mass C' + 1 = mass C := by
  cases hstep with
  | move u v _ _ hadj stock hsource htarget hother =>
    have hdelta := weightedPotential_move_exact (fun _ : V => 1) hadj stock hsource htarget hother
    simp only [mul_one] at hdelta
    change mass C' + 2 = mass C + 1 at hdelta
    omega

theorem mass_steps_exact [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {C C' : Config V} (hsteps : Steps G C C') :
    ∃ n : ℕ, mass C' + n = mass C := by
  induction hsteps with
  | refl => exact ⟨0, by simp⟩
  | step hmove _ ih =>
    obtain ⟨n, hn⟩ := ih
    have hm := mass_step_exact G hmove
    exact ⟨n + 1, by omega⟩

/-- Push a configuration forward along a map by summing over each fiber. -/
def pushConfig [Fintype V] [DecidableEq W] (f : V → W) (C : Config V) : Config W :=
  fun y => ∑ x ∈ Finset.univ, C x * (if f x = y then 1 else 0)

theorem pushConfig_coord_le [Fintype V] [DecidableEq W]
    (f : V → W) (C : Config V) (x : V) : C x ≤ pushConfig f C (f x) := by
  classical
  have h := Finset.single_le_sum
    (fun a (_ : a ∈ (Finset.univ : Finset V)) =>
      Nat.zero_le (C a * (if f a = f x then 1 else 0))) (Finset.mem_univ x)
  simpa [pushConfig] using h

theorem pushConfig_step [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {C D : Config V} (h : PebblingStep G C D) :
    PebblingStep H (pushConfig f C) (pushConfig f D) := by
  cases h with
  | move a b _ _ hab hs hsource htarget hother =>
    have hab' := hedge a b hab
    have hne : f a ≠ f b := H.ne_of_adj hab'
    have balance (y : W) := weightedPotential_move_exact
      (fun x => if f x = y then 1 else 0) hab hs hsource htarget hother
    refine PebblingStep.move (f a) (f b) _ _ hab'
      (le_trans hs (pushConfig_coord_le f C a)) ?_ ?_ ?_
    · have hb := balance (f a)
      change pushConfig f D (f a) + 2 * (if f a = f a then 1 else 0) =
        pushConfig f C (f a) + (if f b = f a then 1 else 0) at hb
      simp only [ite_true, ite_eq_right hne.symm, mul_one, Nat.add_zero] at hb
      omega
    · have hb := balance (f b)
      change pushConfig f D (f b) + 2 * (if f a = f b then 1 else 0) =
        pushConfig f C (f b) + (if f b = f b then 1 else 0) at hb
      simpa [hne] using hb
    · intro y hya hyb
      have hb := balance y
      change pushConfig f D y + 2 * (if f a = y then 1 else 0) =
        pushConfig f C y + (if f b = y then 1 else 0) at hb
      simpa [Ne.symm hya, Ne.symm hyb] using hb

theorem pushConfig_steps [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hedge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {C D : Config V} (h : Steps G C D) :
    Steps H (pushConfig f C) (pushConfig f D) := by
  induction h with
  | refl => exact Steps.refl _
  | step first _ ih => exact Steps.step (pushConfig_step G H f hedge first) ih

end PaperD2
