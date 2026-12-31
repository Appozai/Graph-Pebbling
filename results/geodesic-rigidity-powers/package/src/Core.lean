import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
Core operational pebbling definitions and weighted potential accounting on
finite Mathlib `SimpleGraph`s.
-/
namespace PaperR4

universe u v
variable {V : Type u} {W : Type v}

/-- A pebble configuration assigns a natural number of pebbles to each vertex. -/
abbrev Config (V : Type u) := V → ℕ

/-- One legal adjacent pebbling move removes two pebbles from `u` and adds one at `v`. -/
inductive PebblingStep (G : SimpleGraph V) : Config V → Config V → Prop where
  | move (u v : V) (C C' : Config V) (adj : G.Adj u v) (stock : 2 ≤ C u)
      (source : C' u = C u - 2) (target : C' v = C v + 1)
      (other : ∀ w, w ≠ u → w ≠ v → C' w = C w) : PebblingStep G C C'

/-- Reflexive-transitive closure of legal pebbling moves. -/
inductive Steps (G : SimpleGraph V) : Config V → Config V → Prop where
  | refl (C : Config V) : Steps G C C
  | step {C D E : Config V} : PebblingStep G C D → Steps G D E → Steps G C E

/-- `k` pebbles can be delivered simultaneously to root `r` from configuration `C`. -/
def CanReachK (G : SimpleGraph V) (C : Config V) (r : V) (k : ℕ) : Prop :=
  ∃ D, Steps G C D ∧ k ≤ D r

/-- Fixed-mass universal reachability across all configurations of mass `N` and all roots. -/
def UniversalAtMass (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (N k : ℕ) : Prop := ∀ C : Config V, (∑ v ∈ Finset.univ, C v) = N → ∀ r, CanReachK G C r k

/-- Total mass of a finite configuration. -/
def mass [Fintype V] (C : Config V) : ℕ := ∑ v ∈ Finset.univ, C v

/-- Occupied vertex support of a finite configuration. -/
def support [Fintype V] [DecidableEq V] (C : Config V) : Finset V :=
  Finset.univ.filter fun v => 0 < C v

/-- Pointwise sum of two configurations. -/
def configAdd (A B : Config V) : Config V := fun v => A v + B v

@[simp] theorem configAdd_apply (A B : Config V) (v : V) :
    configAdd A B v = A v + B v := rfl

theorem configAdd_comm (A B : Config V) : configAdd A B = configAdd B A := by
  funext x
  exact Nat.add_comm _ _

/-- A configuration placing all `N` pebbles at a single vertex `x`. -/
def purePile [DecidableEq V] (x : V) (N : ℕ) : Config V :=
  fun y => if y = x then N else 0

theorem purePile_mass [Fintype V] [DecidableEq V] (x : V) (N : ℕ) :
    mass (purePile x N) = N := by
  simp [mass, purePile]

theorem mass_configAdd [Fintype V] (A B : Config V) :
    mass (configAdd A B) = mass A + mass B := by
  simp [mass, configAdd, Finset.sum_add_distrib]

/-- Pointwise domination order on configurations. -/
def ConfigLe (C D : Config V) : Prop := ∀ v, C v ≤ D v

/-- Total coordinate update for firing `(u, v)`; legality is verified separately. -/
def stepUpdate [DecidableEq V] (C : Config V) (u v : V) : Config V :=
  fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w

theorem adj_ne (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : u ≠ v :=
  G.ne_of_adj h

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
    (stepUpdate_target C (adj_ne G adj)) (fun _ hu hv => stepUpdate_other C hu hv)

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
        rw [stepUpdate_target D (adj_ne G adj), hv]
        exact Nat.add_le_add_right (larger v) 1
      · rw [stepUpdate_other D a b, other w a b]
        exact larger w

theorem steps_monotone [DecidableEq V] (G : SimpleGraph V)
    {C C' D : Config V} (steps : Steps G C C') (larger : ConfigLe C D) :
    ∃ D', Steps G D D' ∧ ConfigLe C' D' := by
  induction steps generalizing D with
  | refl _ => exact ⟨D, Steps.refl D, larger⟩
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
  | move u v A A' adj stock source target other =>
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
  have hsum : Steps G (configAdd A B) (configAdd A' B) := steps_add_reserve G (B := B) h
  rw [configAdd_comm B A, configAdd_comm B A']
  exact hsum

/-- Nonnegative integer-weighted sum of a finite pebble configuration. -/
def weightedPotential [Fintype V] (w : V → ℕ) (C : Config V) : ℕ :=
  ∑ v ∈ Finset.univ, C v * w v

theorem purePile_potential [Fintype V] [DecidableEq V]
    (x : V) (N : ℕ) (w : V → ℕ) :
    weightedPotential w (purePile x N) = N * w x := by
  simp [weightedPotential, purePile]

theorem weightedPotential_move_exact [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (w : V → ℕ) {u v : V} {C C' : Config V}
    (hadj : G.Adj u v) (stock : 2 ≤ C u)
    (hsource : C' u = C u - 2) (htarget : C' v = C v + 1)
    (hother : ∀ x, x ≠ u → x ≠ v → C' x = C x) :
    weightedPotential w C' + 2 * w u = weightedPotential w C + w v := by
  let hu : u ≠ v := G.ne_of_adj hadj
  have hpoint : ∀ x, C' x * w x + (if x = u then 2 * w u else 0) =
      C x * w x + (if x = v then w v else 0) := by
    intro x
    by_cases hxu : x = u
    · subst x
      have hsub : C u - 2 + 2 = C u := Nat.sub_add_cancel stock
      simp only [ite_true, ite_eq_right hu]
      rw [hsource]
      calc
        (C u - 2) * w u + 2 * w u = (C u - 2 + 2) * w u := by rw [Nat.add_mul]
        _ = C u * w u := by rw [hsub]
    · by_cases hxv : x = v
      · subst x
        simp only [ite_eq_right (Ne.symm hu), ite_true]
        rw [htarget, Nat.add_mul]
        simp
      · simp only [ite_eq_right hxu, ite_eq_right hxv]
        rw [hother x hxu hxv]
  have hsum :
      (∑ x ∈ Finset.univ, (C' x * w x + if x = u then 2 * w u else 0)) =
        ∑ x ∈ Finset.univ, (C x * w x + if x = v then w v else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    exact hpoint x
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  simpa [weightedPotential] using hsum

theorem weightedPotential_step_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (w : V → ℕ) {C C' : Config V} (hstep : PebblingStep G C C')
    (hweight : ∀ u v, G.Adj u v → w v ≤ 2 * w u) :
    weightedPotential w C' ≤ weightedPotential w C := by
  cases hstep with
  | @move u v C C' hadj stock hsource htarget hother =>
    have hdelta := weightedPotential_move_exact w hadj stock hsource htarget hother
    have hwt := hweight u v hadj
    omega

theorem weightedPotential_steps_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℕ) {C C' : Config V}
    (hsteps : Steps G C C')
    (hweight : ∀ u v, G.Adj u v → w v ≤ 2 * w u) :
    weightedPotential w C' ≤ weightedPotential w C := by
  induction hsteps with
  | refl => exact Nat.le_refl _
  | @step C D E hmove _ ih =>
    exact Nat.le_trans ih (weightedPotential_step_le w hmove hweight)

theorem weightedPotential_canReachK [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℕ) (C : Config V) (r : V) (k : ℕ)
    (hweight : ∀ u v, G.Adj u v → w v ≤ 2 * w u)
    (hreach : CanReachK G C r k) : k * w r ≤ weightedPotential w C := by
  obtain ⟨D, hsteps, hstock⟩ := hreach
  have hroot : D r * w r ≤ weightedPotential w D :=
    Finset.single_le_sum (fun v _ => Nat.zero_le (D v * w v)) (Finset.mem_univ r)
  have hkw : k * w r ≤ D r * w r := Nat.mul_le_mul_right (w r) hstock
  exact Nat.le_trans hkw (Nat.le_trans hroot
    (weightedPotential_steps_le G w hsteps hweight))

/-- Split a finite sum over `univ` at two distinct vertices. -/
theorem sum_univ_split_two [Fintype V] [DecidableEq V]
    (f : V → ℕ) (u v : V) (huv : u ≠ v) :
    (∑ x ∈ Finset.univ, f x) =
      f u + f v + ∑ x ∈ (Finset.univ.erase u).erase v, f x := by
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hv : v ∈ (Finset.univ : Finset V).erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase Finset.univ f hu]
  rw [← Finset.add_sum_erase (Finset.univ.erase u) f hv]
  omega

end PaperR4
