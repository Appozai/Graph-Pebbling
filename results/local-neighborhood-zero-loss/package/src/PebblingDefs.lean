import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Graph Pebbling over `SimpleGraph`

This module defines configurations, legal pebbling moves, reachability,
harvest, rooted `k`-pebbling numbers, ordinary and odd two-pebbling,
cheap-free stocks, and Cartesian products over finite `SimpleGraph`s.
-/

namespace PaperM2

open BigOperators Finset

variable {V : Type*}

/-- A pebble configuration assigns a nonnegative integer to each vertex. -/
abbrev Config (V : Type*) := V → ℕ

/-- Pointwise addition of configurations. -/
def addConf (C₁ C₂ : Config V) : Config V := fun v => C₁ v + C₂ v

/-- Pointwise truncated subtraction of configurations. -/
def subConf (C₁ C₂ : Config V) : Config V := fun v => C₁ v - C₂ v

/-- Pointwise order on configurations. -/
def leConf (C₁ C₂ : Config V) : Prop := ∀ v, C₁ v ≤ C₂ v

/-- Single-vertex delta configuration with `k` pebbles at `x`. -/
def delta [DecidableEq V] (x : V) (k : ℕ) : Config V :=
  fun v => if v = x then k else 0

/-- Indicator configuration `1` on a finset `S`. -/
def ind [DecidableEq V] (S : Finset V) : Config V :=
  fun v => if v ∈ S then 1 else 0

/-- Zero configuration. -/
def zeroConf : Config V := fun _ => 0

/-- Halved configuration `v ↦ ⌊C(v)/2⌋`. -/
def halfConf (C : Config V) : Config V := fun v => C v / 2

instance : Add (Config V) := ⟨addConf⟩
instance : Sub (Config V) := ⟨subConf⟩
instance : LE (Config V) := ⟨leConf⟩

@[simp] lemma addConf_apply (C₁ C₂ : Config V) (v : V) : (C₁ + C₂) v = C₁ v + C₂ v := rfl
@[simp] lemma subConf_apply (C₁ C₂ : Config V) (v : V) : (C₁ - C₂) v = C₁ v - C₂ v := rfl
@[simp] lemma leConf_iff (C₁ C₂ : Config V) : C₁ ≤ C₂ ↔ ∀ v, C₁ v ≤ C₂ v := Iff.rfl
@[simp] lemma delta_self [DecidableEq V] (x : V) (k : ℕ) : delta x k x = k := by simp [delta]
@[simp] lemma delta_ne [DecidableEq V] {x v : V} (h : v ≠ x) (k : ℕ) : delta x k v = 0 := by
  simp [delta, h]
@[simp] lemma ind_mem [DecidableEq V] {S : Finset V} {v : V} (h : v ∈ S) : ind S v = 1 := by
  simp [ind, h]
@[simp] lemma ind_not_mem [DecidableEq V] {S : Finset V} {v : V} (h : v ∉ S) : ind S v = 0 := by
  simp [ind, h]
@[simp] lemma halfConf_apply (C : Config V) (v : V) : halfConf C v = C v / 2 := rfl

lemma leConf_refl (C : Config V) : C ≤ C := fun _ => le_rfl
lemma leConf_trans {C₁ C₂ C₃ : Config V} (h₁ : C₁ ≤ C₂) (h₂ : C₂ ≤ C₃) : C₁ ≤ C₃ :=
  fun v => le_trans (h₁ v) (h₂ v)
lemma leConf_antisymm {C₁ C₂ : Config V} (h₁ : C₁ ≤ C₂) (h₂ : C₂ ≤ C₁) : C₁ = C₂ :=
  funext fun v => le_antisymm (h₁ v) (h₂ v)

lemma add_sub_cancel_of_le {C₁ C₂ : Config V} (h : C₁ ≤ C₂) : C₁ + (C₂ - C₁) = C₂ :=
  funext fun v => Nat.add_sub_cancel' (h v)

lemma sub_add_cancel_of_le {C₁ C₂ : Config V} (h : C₁ ≤ C₂) : (C₂ - C₁) + C₁ = C₂ :=
  funext fun v => Nat.sub_add_cancel (h v)

section FiniteMetrics

variable [Fintype V] [DecidableEq V]

/-- Total pebble mass `|C| = ∑ v, C v`. -/
def mass (C : Config V) : ℕ := ∑ v : V, C v

/-- Support finset `{v | C v > 0}`. -/
def supp (C : Config V) : Finset V := Finset.univ.filter (fun v => 0 < C v)

/-- Support size `s(C)`. -/
def suppSize (C : Config V) : ℕ := (supp C).card

/-- Odd-pile finset `{v | C v % 2 = 1}`. -/
def oddSet (C : Config V) : Finset V := Finset.univ.filter (fun v => C v % 2 = 1)

/-- Number of odd piles `o(C)`. -/
def oddCount (C : Config V) : ℕ := (oddSet C).card

/-- Total pair count `Φ(C) = ∑ v, ⌊C v / 2⌋`. -/
def pairCount (C : Config V) : ℕ := ∑ v : V, C v / 2

/-- Subset pair count `Φ_A(C) = ∑ v ∈ A, ⌊C v / 2⌋`. -/
def subsetPairCount (A : Finset V) (C : Config V) : ℕ := ∑ v ∈ A, C v / 2

/-- Ceiling-half mass `u(C) = ∑ v, ⌈C v / 2⌉ = ∑ v, (C v + 1) / 2`. -/
def ceilMass (C : Config V) : ℕ := ∑ v : V, (C v + 1) / 2

@[simp] lemma mem_supp (C : Config V) (v : V) : v ∈ supp C ↔ 0 < C v := by simp [supp]
@[simp] lemma mem_oddSet (C : Config V) (v : V) : v ∈ oddSet C ↔ C v % 2 = 1 := by simp [oddSet]

lemma mass_zero : mass (zeroConf : Config V) = 0 := by simp [mass, zeroConf]

lemma mass_add (C₁ C₂ : Config V) : mass (C₁ + C₂) = mass C₁ + mass C₂ := by
  simp [mass, Finset.sum_add_distrib]

lemma mass_sub_of_le {C₁ C₂ : Config V} (h : C₁ ≤ C₂) :
    mass (C₂ - C₁) + mass C₁ = mass C₂ := by
  rw [← mass_add, sub_add_cancel_of_le h]

lemma mass_mono {C₁ C₂ : Config V} (h : C₁ ≤ C₂) : mass C₁ ≤ mass C₂ :=
  Finset.sum_le_sum fun v _ => h v

lemma mass_delta (x : V) (k : ℕ) : mass (delta x k) = k := by
  simp [mass, delta]

lemma mass_ind (S : Finset V) : mass (ind S) = S.card := by
  simp [mass, ind]

lemma oddCount_le_suppSize (C : Config V) : oddCount C ≤ suppSize C := by
  apply Finset.card_le_card
  intro v hv
  simp only [mem_oddSet, mem_supp] at hv ⊢
  omega

lemma mass_add_oddCount (C : Config V) : mass C + oddCount C = 2 * ceilMass C := by
  unfold mass oddCount ceilMass oddSet
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have h1 : (∑ x ∈ Finset.univ, if C x % 2 = 1 then 1 else 0) =
      ∑ x ∈ Finset.univ, C x % 2 :=
    Finset.sum_congr rfl fun x _ => by split_ifs <;> omega
  rw [h1, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by omega

lemma ceilMass_eq_pairCount_add_oddCount (C : Config V) :
    ceilMass C = pairCount C + oddCount C := by
  have h1 := mass_add_oddCount C
  have h2 : mass C = 2 * pairCount C + oddCount C := by
    unfold mass pairCount oddCount oddSet
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  omega

lemma mass_eq_pairCount_add_ceilMass (C : Config V) :
    mass C = pairCount C + ceilMass C := by
  have h1 := mass_add_oddCount C
  have h2 := ceilMass_eq_pairCount_add_oddCount C
  omega

lemma ceilMass_le_mass (C : Config V) : ceilMass C ≤ mass C := by
  rw [mass_eq_pairCount_add_ceilMass]; omega

lemma mass_halfConf (C : Config V) : mass (halfConf C) = pairCount C := rfl

end FiniteMetrics

section Moves

variable [DecidableEq V]

/-- Result of firing one legal pebbling move `u → v` on `C`. -/
def fire (C : Config V) (u v : V) : Config V :=
  fun x => if x = u then C u - 2 else if x = v then C v + 1 else C x

/-- One legal pebbling move `u → v` along an edge of `G`. -/
def Step (G : SimpleGraph V) (C C' : Config V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ 2 ≤ C u ∧ C' = fire C u v

/-- A finite legal pebbling sequence (indexed explicitly as an inductive relation). -/
inductive Reach (G : SimpleGraph V) : Config V → Config V → Prop
  | refl (C : Config V) : Reach G C C
  | tail {C₁ C₂ C₃ : Config V} : Reach G C₁ C₂ → Step G C₂ C₃ → Reach G C₁ C₃

lemma Reach.single {G : SimpleGraph V} {C₁ C₂ : Config V} (h : Step G C₁ C₂) :
    Reach G C₁ C₂ :=
  Reach.tail (Reach.refl C₁) h

lemma Reach.trans {G : SimpleGraph V} {C₁ C₂ C₃ : Config V}
    (h₁ : Reach G C₁ C₂) (h₂ : Reach G C₂ C₃) : Reach G C₁ C₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hs ih => exact Reach.tail ih hs

lemma Reach.head {G : SimpleGraph V} {C₁ C₂ C₃ : Config V}
    (hs : Step G C₁ C₂) (h : Reach G C₂ C₃) : Reach G C₁ C₃ :=
  Reach.trans (Reach.single hs) h

lemma fire_add_right (C D : Config V) {u v : V} (hu : 2 ≤ C u) (huv : u ≠ v) :
    fire (C + D) u v = fire C u v + D := by
  funext x
  by_cases hxu : x = u
  · subst hxu; simp [fire]; omega
  · by_cases hxv : x = v
    · subst hxv; simp [fire, hxu]; omega
    · simp [fire, hxu, hxv]

lemma Step.add_right {G : SimpleGraph V} {C C' : Config V} (D : Config V)
    (hs : Step G C C') : Step G (C + D) (C' + D) := by
  rcases hs with ⟨u, v, hadj, hu, rfl⟩
  exact ⟨u, v, hadj, le_trans hu (Nat.le_add_right _ _), (fire_add_right C D hu hadj.ne).symm⟩

lemma Step.add_left {G : SimpleGraph V} {C C' : Config V} (D : Config V)
    (hs : Step G C C') : Step G (D + C) (D + C') := by
  have heq1 : D + C = C + D := funext fun x => Nat.add_comm _ _
  have heq2 : D + C' = C' + D := funext fun x => Nat.add_comm _ _
  rw [heq1, heq2]
  exact hs.add_right D

lemma Reach.add_right {G : SimpleGraph V} {C C' : Config V} (D : Config V)
    (hr : Reach G C C') : Reach G (C + D) (C' + D) := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.tail ih (hs.add_right D)

lemma Reach.add_left {G : SimpleGraph V} {C C' : Config V} (D : Config V)
    (hr : Reach G C C') : Reach G (D + C) (D + C') := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.tail ih (hs.add_left D)

lemma Reach.superpose {G : SimpleGraph V} {C₁ D₁ C₂ D₂ : Config V}
    (h₁ : Reach G C₁ D₁) (h₂ : Reach G C₂ D₂) : Reach G (C₁ + C₂) (D₁ + D₂) :=
  (h₁.add_right C₂).trans (h₂.add_left D₁)

lemma Reach.mono_subgraph {G H : SimpleGraph V} (hsub : G ≤ H) {C C' : Config V}
    (hr : Reach G C C') : Reach H C C' := by
  induction hr with
  | refl => exact Reach.refl _
  | tail _ hs ih =>
    rcases hs with ⟨u, v, hadj, hu, rfl⟩
    exact Reach.tail ih ⟨u, v, hsub hadj, hu, rfl⟩

/-- `C` can legally deliver at least `k` pebbles to `r` in `G`. -/
def CanDeliver (G : SimpleGraph V) (C : Config V) (r : V) (k : ℕ) : Prop :=
  ∃ D : Config V, Reach G C D ∧ k ≤ D r

lemma CanDeliver.zero (G : SimpleGraph V) (C : Config V) (r : V) : CanDeliver G C r 0 :=
  ⟨C, Reach.refl C, Nat.zero_le _⟩

lemma CanDeliver.of_ge {G : SimpleGraph V} {C : Config V} {r : V} {k : ℕ}
    (h : k ≤ C r) : CanDeliver G C r k :=
  ⟨C, Reach.refl C, h⟩

lemma CanDeliver.mono_k {G : SimpleGraph V} {C : Config V} {r : V} {k₁ k₂ : ℕ}
    (h : CanDeliver G C r k₂) (hk : k₁ ≤ k₂) : CanDeliver G C r k₁ := by
  rcases h with ⟨D, hr, hD⟩
  exact ⟨D, hr, le_trans hk hD⟩

lemma CanDeliver.mono_conf {G : SimpleGraph V} {C₁ C₂ : Config V} {r : V} {k : ℕ}
    (h : CanDeliver G C₁ r k) (hle : C₁ ≤ C₂) : CanDeliver G C₂ r k := by
  rcases h with ⟨D, hr, hD⟩
  have hadd := hr.add_right (C₂ - C₁)
  rw [add_sub_cancel_of_le hle] at hadd
  exact ⟨D + (C₂ - C₁), hadd, le_trans hD (Nat.le_add_right _ _)⟩

lemma CanDeliver.add {G : SimpleGraph V} {C₁ C₂ : Config V} {r : V} {k₁ k₂ : ℕ}
    (h₁ : CanDeliver G C₁ r k₁) (h₂ : CanDeliver G C₂ r k₂) :
    CanDeliver G (C₁ + C₂) r (k₁ + k₂) := by
  rcases h₁ with ⟨D₁, hr₁, hD₁⟩
  rcases h₂ with ⟨D₂, hr₂, hD₂⟩
  exact ⟨D₁ + D₂, hr₁.superpose hr₂, Nat.add_le_add hD₁ hD₂⟩

lemma CanDeliver.of_reach {G : SimpleGraph V} {C₁ C₂ : Config V} {r : V} {k : ℕ}
    (hr : Reach G C₁ C₂) (h : CanDeliver G C₂ r k) : CanDeliver G C₁ r k := by
  rcases h with ⟨D, hr', hD⟩
  exact ⟨D, hr.trans hr', hD⟩

lemma CanDeliver.mono_subgraph {G H : SimpleGraph V} (hsub : G ≤ H)
    {C : Config V} {r : V} {k : ℕ} (h : CanDeliver G C r k) : CanDeliver H C r k := by
  rcases h with ⟨D, hr, hD⟩
  exact ⟨D, hr.mono_subgraph hsub, hD⟩

lemma canDeliver_adj_two (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    CanDeliver G (delta u 2) v 1 := by
  refine ⟨fire (delta u 2) u v, Reach.single ⟨u, v, hadj, by simp, rfl⟩, ?_⟩
  simp [fire, hadj.ne.symm]

lemma canDeliver_walk (G : SimpleGraph V) {u v : V} (w : G.Walk u v) (k : ℕ) :
    CanDeliver G (delta u (k * 2 ^ w.length)) v k := by
  induction w generalizing k with
  | nil =>
    refine ⟨delta _ k, by simpa using Reach.refl (delta _ k), by simp⟩
  | @cons a b c hadj rest ih =>
    have hstep : Reach G (delta a (k * 2 ^ (rest.length + 1))) (delta b (k * 2 ^ rest.length)) := by
      have hsend : ∀ m : ℕ, Reach G (delta a (2 * m)) (delta b m) := by
        intro m
        induction m with
        | zero =>
          have : delta a 0 = delta b 0 := by funext x; simp [delta]
          rw [this]; exact Reach.refl _
        | succ m ihm =>
          have h1 : delta a (2 * (m + 1)) = delta a 2 + delta a (2 * m) := by
            funext x; by_cases hx : x = a
            · subst hx; simp [delta]; omega
            · simp [delta, hx]
          have h2 : delta b (m + 1) = delta b 1 + delta b m := by
            funext x; by_cases hx : x = b
            · subst hx; simp [delta]; omega
            · simp [delta, hx]
          rw [h1, h2]
          have hs : Reach G (delta a 2) (delta b 1) := by
            refine Reach.single ⟨a, b, hadj, by simp, ?_⟩
            funext x
            by_cases hxa : x = a
            · subst hxa; simp [fire, hadj.ne]
            · by_cases hxb : x = b
              · subst hxb; simp [fire, hxa]
              · simp [fire, hxa, hxb]
          exact hs.superpose ihm
      have heq : k * 2 ^ (rest.length + 1) = 2 * (k * 2 ^ rest.length) := by
        rw [pow_succ]; ring
      rw [heq]
      exact hsend (k * 2 ^ rest.length)
    have hlen : (SimpleGraph.Walk.cons hadj rest).length = rest.length + 1 := rfl
    rw [hlen]
    exact (ih k).of_reach hstep

lemma canDeliver_dist (G : SimpleGraph V) (hconn : G.Connected) (u v : V) (k : ℕ) :
    CanDeliver G (delta u (k * 2 ^ G.dist u v)) v k := by
  rcases hconn.exists_walk_length_eq_dist u v with ⟨w, hw⟩
  rw [← hw]
  exact canDeliver_walk G w k

lemma canDeliver_of_step_mass_drop [Fintype V] {G : SimpleGraph V} {C C' : Config V}
    (hs : Step G C C') : mass C' + 1 = mass C := by
  rcases hs with ⟨u, v, hadj, hu, rfl⟩
  have hne : u ≠ v := hadj.ne
  unfold mass
  have hsum : ∑ x : V, fire C u v x + 1 = ∑ x : V, C x := by
    have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    have hv_mem : v ∈ (Finset.univ.erase u : Finset V) := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
    rw [← Finset.add_sum_erase _ (fun x => C x) hu_mem, ← Finset.add_sum_erase _ (fun x => C x) hv_mem]
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, fire C u v x =
        ∑ x ∈ (Finset.univ.erase u).erase v, C x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_erase] at hx
      simp [fire, hx.1, hx.2.1]
    rw [hrest]
    simp [fire, hne.symm]
    omega
  exact hsum

lemma mass_le_of_reach [Fintype V] {G : SimpleGraph V} {C C' : Config V}
    (hr : Reach G C C') : mass C' ≤ mass C := by
  induction hr with
  | refl => exact le_rfl
  | tail _ hs ih =>
    have := canDeliver_of_step_mass_drop hs
    omega

lemma not_canDeliver_of_mass_lt [Fintype V] {G : SimpleGraph V} {C : Config V} {r : V} {k : ℕ}
    (h : mass C < k) : ¬ CanDeliver G C r k := by
  rintro ⟨D, hr, hD⟩
  have h1 : D r ≤ mass D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have h2 : mass D ≤ mass C := mass_le_of_reach hr
  omega

/-- Rooted eccentricity `ecc_G(r)`. -/
noncomputable def ecc [Fintype V] (G : SimpleGraph V) (r : V) : ℕ :=
  Finset.univ.sup (fun v => G.dist r v)

lemma dist_le_ecc [Fintype V] (G : SimpleGraph V) (r v : V) : G.dist r v ≤ ecc G r :=
  Finset.le_sup (f := fun v => G.dist r v) (Finset.mem_univ v)

/-- Maximum deliverable count `h_r(C)`. -/
noncomputable def harvest [Fintype V] (G : SimpleGraph V) (C : Config V) (r : V) : ℕ :=
  letI := Classical.decPred (fun k => CanDeliver G C r k)
  Finset.sup ((Finset.range (mass C + 1)).filter (fun k => CanDeliver G C r k)) id

lemma canDeliver_iff_le_harvest [Fintype V] (G : SimpleGraph V) (C : Config V) (r : V) (k : ℕ) :
    CanDeliver G C r k ↔ k ≤ harvest G C r := by
  classical
  constructor
  · intro hk
    have hlt : k < mass C + 1 := by
      by_contra h
      push_neg at h
      exact not_canDeliver_of_mass_lt (by omega) hk
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hk⟩)
  · intro hle
    have h0 : 0 ∈ (Finset.range (mass C + 1)).filter (fun m => CanDeliver G C r m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), CanDeliver.zero G C r⟩
    have hne : ((Finset.range (mass C + 1)).filter (fun m => CanDeliver G C r m)).Nonempty :=
      ⟨0, h0⟩
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup _ hne id
    have hm_del : CanDeliver G C r m := (Finset.mem_filter.mp hm).2
    have : harvest G C r = m := hmeq
    rw [this] at hle
    exact hm_del.mono_k hle

lemma harvest_superadd [Fintype V] (G : SimpleGraph V) (C₁ C₂ : Config V) (r : V) :
    harvest G C₁ r + harvest G C₂ r ≤ harvest G (C₁ + C₂) r := by
  rw [← canDeliver_iff_le_harvest]
  exact ((canDeliver_iff_le_harvest G C₁ r _).mpr le_rfl).add
    ((canDeliver_iff_le_harvest G C₂ r _).mpr le_rfl)

lemma harvest_mono [Fintype V] {G : SimpleGraph V} {C₁ C₂ : Config V} (r : V)
    (hle : C₁ ≤ C₂) : harvest G C₁ r ≤ harvest G C₂ r := by
  rw [← canDeliver_iff_le_harvest]
  exact ((canDeliver_iff_le_harvest G C₁ r _).mpr le_rfl).mono_conf hle

lemma harvest_le_mass [Fintype V] (G : SimpleGraph V) (C : Config V) (r : V) :
    harvest G C r ≤ mass C := by
  have hd : CanDeliver G C r (harvest G C r) := (canDeliver_iff_le_harvest G C r _).mpr le_rfl
  by_contra h
  push_neg at h
  exact not_canDeliver_of_mass_lt h hd

lemma self_le_harvest [Fintype V] (G : SimpleGraph V) (C : Config V) (r : V) :
    C r ≤ harvest G C r := by
  rw [← canDeliver_iff_le_harvest]
  exact ⟨C, Reach.refl C, le_rfl⟩

/-- Explicit upper bound ensuring `pi` is well-defined via `Nat.find`. -/
lemma exists_mass_delivers [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r : V) (k : ℕ) :
    ∃ m : ℕ, ∀ C : Config V, m ≤ mass C → CanDeliver G C r k := by
  refine ⟨k * 2 ^ ecc G r * Fintype.card V + 1, fun C hC => ?_⟩
  by_contra hfail
  have hbound : ∀ v : V, C v ≤ k * 2 ^ ecc G r := by
    intro v
    by_contra hv
    push_neg at hv
    have h1 : delta v (k * 2 ^ G.dist v r) ≤ C := by
      intro x
      by_cases hx : x = v
      · subst hx; simp only [delta_self]
        have hd : G.dist x r ≤ ecc G r := by rw [G.dist_comm]; exact dist_le_ecc G r x
        have hp : k * 2 ^ G.dist x r ≤ k * 2 ^ ecc G r :=
          Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) hd)
        omega
      · simp [delta, hx]
    exact hfail ((canDeliver_dist G hconn v r k).mono_conf h1)
  have hsum : mass C ≤ ∑ _v : V, (k * 2 ^ ecc G r) := Finset.sum_le_sum fun v _ => hbound v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have : Fintype.card V * (k * 2 ^ ecc G r) = k * 2 ^ ecc G r * Fintype.card V := Nat.mul_comm _ _
  omega

/-- Rooted `k`-pebbling number `π_k(G, r)`. -/
noncomputable def pi [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r : V) (k : ℕ) : ℕ :=
  letI := Classical.decPred (fun m => ∀ C : Config V, m ≤ mass C → CanDeliver G C r k)
  Nat.find (exists_mass_delivers G hconn r k)

/-- Rooted 1-pebbling number `π(G, r)`. -/
noncomputable def pi1 [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r : V) : ℕ :=
  pi G hconn r 1

lemma canDeliver_of_mass_ge_pi [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (r : V) (k : ℕ) {C : Config V} (h : pi G hconn r k ≤ mass C) : CanDeliver G C r k := by
  classical
  have hspec := Nat.find_spec (exists_mass_delivers G hconn r k)
  exact hspec C h

lemma pi_le_iff [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r : V) (k m : ℕ) :
    pi G hconn r k ≤ m ↔ ∀ C : Config V, m ≤ mass C → CanDeliver G C r k := by
  classical
  constructor
  · intro hle C hC
    exact canDeliver_of_mass_ge_pi G hconn r k (le_trans hle hC)
  · intro h
    exact Nat.find_min' (exists_mass_delivers G hconn r k) h

lemma exists_avoider_of_lt_pi [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (r : V) (k : ℕ) (hk : 0 < k) :
    ∃ C : Config V, mass C = pi G hconn r k - 1 ∧ ¬ CanDeliver G C r k := by
  classical
  have hpos : 0 < pi G hconn r k := by
    by_contra h0
    push_neg at h0
    have hspec : ∀ C : Config V, 0 ≤ mass C → CanDeliver G C r k :=
      (pi_le_iff G hconn r k 0).mp (Nat.eq_zero_of_le_zero h0 ▸ le_rfl)
    have hz := hspec zeroConf (Nat.zero_le _)
    exact not_canDeliver_of_mass_lt (by rw [mass_zero]; exact hk) hz
  have hnot := Nat.find_min (exists_mass_delivers G hconn r k) (show pi G hconn r k - 1 < pi G hconn r k by omega)
  push_neg at hnot
  rcases hnot with ⟨C, hCm, hfail⟩
  by_cases heq : mass C = pi G hconn r k - 1
  · exact ⟨C, heq, hfail⟩
  · have hlt : mass C < pi G hconn r k := by
      by_contra hge
      push_neg at hge
      exact hfail (canDeliver_of_mass_ge_pi G hconn r k hge)
    -- Contradiction: `hCm` says `pi - 1 ≤ mass C`!
    omega

lemma pi_ge_card [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    Fintype.card V ≤ pi1 G hconn r := by
  by_contra hlt
  push_neg at hlt
  let C : Config V := ind (Finset.univ.erase r)
  have hmass : mass C = Fintype.card V - 1 := by
    rw [mass_ind, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hdel : CanDeliver G C r 1 := canDeliver_of_mass_ge_pi G hconn r 1 (by
    unfold pi1 at hlt; omega)
  rcases hdel with ⟨D, hr, hD⟩
  have hno_step : ∀ {C₁ C₂ : Config V}, (∀ v, C₁ v ≤ 1) → ¬ Step G C₁ C₂ := by
    intro C₁ C₂ hle ⟨u, v, _, hu, _⟩
    have := hle u; omega
  have hDC : D = C := by
    cases hr with
    | refl => rfl
    | tail h1 hs =>
      exfalso
      have h1_eq : ∀ {X Y : Config V}, Reach G X Y → (∀ v, X v ≤ 1) → X = Y := by
        intro X Y hr' hle
        induction hr' with
        | refl => rfl
        | tail _ hs' ih =>
          subst ih
          exact (hno_step hle hs').elim
      have := h1_eq h1 (fun v => by by_cases hv : v = r <;> simp [C, ind, hv])
      subst this
      exact hno_step (fun v => by by_cases hv : v = r <;> simp [C, ind, hv]) hs
  subst hDC
  simp [C, ind] at hD

lemma pi1_ge_two_pow_dist [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r x : V) :
    2 ^ G.dist r x ≤ pi1 G hconn r := by
  by_contra hlt
  push_neg at hlt
  let C : Config V := delta x (2 ^ G.dist r x - 1)
  have hdel : CanDeliver G C r 1 :=
    canDeliver_of_mass_ge_pi G hconn r 1 (by rw [mass_delta]; unfold pi1 at hlt; omega)
  -- Dyadic potential `∑ v, C v * 2^(d - dist r v)` drops or stays ≤ on every step.
  have hstep_pot : ∀ {C₁ C₂ : Config V}, Step G C₁ C₂ →
      (∑ v : V, C₂ v * 2 ^ (G.dist r x - G.dist r v)) ≤
      (∑ v : V, C₁ v * 2 ^ (G.dist r x - G.dist r v)) := by
    intro C₁ C₂ ⟨u, v, hadj, hu, hEq⟩
    subst hEq
    let w : V → ℕ := fun z => 2 ^ (G.dist r x - G.dist r z)
    have hne : u ≠ v := hadj.ne
    have htri : G.dist r u ≤ G.dist r v + 1 := by
      rcases hconn.exists_walk_length_eq_dist r v with ⟨p, hp⟩
      let hwalk : G.Walk r u := p.append (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
      have hlen : hwalk.length = G.dist r v + 1 := by simp [hwalk, hp]
      exact le_trans (G.dist_le hwalk) hlen.le
    have hpow : w v ≤ 2 * w u := by
      show 2 ^ (G.dist r x - G.dist r v) ≤ 2 * 2 ^ (G.dist r x - G.dist r u)
      have : G.dist r x - G.dist r v ≤ (G.dist r x - G.dist r u) + 1 := by omega
      calc 2 ^ (G.dist r x - G.dist r v)
          ≤ 2 ^ ((G.dist r x - G.dist r u) + 1) := Nat.pow_le_pow_right (by omega) this
        _ = 2 * 2 ^ (G.dist r x - G.dist r u) := by rw [pow_succ]; ring
    have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    have hv_mem : v ∈ (Finset.univ.erase u : Finset V) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    change (∑ z : V, fire C₁ u v z * w z) ≤ ∑ z : V, C₁ z * w z
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
    rw [← Finset.add_sum_erase _ (fun z => C₁ z * w z) hu_mem,
        ← Finset.add_sum_erase _ (fun z => C₁ z * w z) hv_mem]
    have hrest : ∑ z ∈ (Finset.univ.erase u).erase v, fire C₁ u v z * w z =
        ∑ z ∈ (Finset.univ.erase u).erase v, C₁ z * w z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [Finset.mem_erase] at hz
      simp [fire, hz.1, hz.2.1]
    rw [hrest]
    have hveq : (if v = u then C₁ u - 2 else C₁ v + 1) = C₁ v + 1 := by simp [hne.symm]
    simp only [fire, ite_true]
    rw [hveq]
    have hdiff : (C₁ u - 2) * w u + (C₁ v + 1) * w v ≤ C₁ u * w u + C₁ v * w v := by
      have h1 : (C₁ u - 2) * w u + 2 * w u = C₁ u * w u := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hu]
      nlinarith
    linarith
  have hreach_pot : ∀ {C₁ C₂ : Config V}, Reach G C₁ C₂ →
      (∑ v : V, C₂ v * 2 ^ (G.dist r x - G.dist r v)) ≤
      (∑ v : V, C₁ v * 2 ^ (G.dist r x - G.dist r v)) := by
    intro C₁ C₂ hr
    induction hr with
    | refl => exact le_rfl
    | tail _ hs ih => exact le_trans (hstep_pot hs) ih
  rcases hdel with ⟨D, hr, hD⟩
  have hle := hreach_pot hr
  have hLHS : 2 ^ G.dist r x ≤ ∑ v : V, D v * 2 ^ (G.dist r x - G.dist r v) := by
    have hterm := Finset.single_le_sum (f := fun v => D v * 2 ^ (G.dist r x - G.dist r v))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    simp only [SimpleGraph.dist_self, Nat.sub_zero] at hterm
    calc 2 ^ G.dist r x = 1 * 2 ^ G.dist r x := (Nat.one_mul _).symm
      _ ≤ D r * 2 ^ G.dist r x := Nat.mul_le_mul_right _ hD
      _ ≤ _ := hterm
  have hRHS : ∑ v : V, C v * 2 ^ (G.dist r x - G.dist r v) = 2 ^ G.dist r x - 1 := by
    have : ∑ v : V, delta x (2 ^ G.dist r x - 1) v * 2 ^ (G.dist r x - G.dist r v) =
        delta x (2 ^ G.dist r x - 1) x * 2 ^ (G.dist r x - G.dist r x) := by
      refine Finset.sum_eq_single x (fun v _ hv => by simp [delta, hv]) (by simp)
    rw [show C = delta x (2 ^ G.dist r x - 1) from rfl, this]
    simp
  have hpos : 0 < 2 ^ G.dist r x := Nat.two_pow_pos _
  omega

/-- Rooted ordinary two-pebbling property (2PP). -/
def isRooted2PP [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r : V) : Prop :=
  ∀ C : Config V, harvest G C r ≤ 1 → mass C + suppSize C ≤ 2 * pi1 G hconn r

/-- Rooted odd two-pebbling property (odd-2PP). -/
def isRootedOdd2PP [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r : V) : Prop :=
  ∀ C : Config V, harvest G C r ≤ 1 → mass C + oddCount C ≤ 2 * pi1 G hconn r

/-- A configuration is cheap-free if no substock of mass at most `2^ecc(r)` delivers `1` to `r`. -/
def isCheapFree [Fintype V] (G : SimpleGraph V) (r : V) (C : Config V) : Prop :=
  ∀ W : Config V, W ≤ C → mass W ≤ 2 ^ ecc G r → ¬ CanDeliver G W r 1

lemma pi1_pos [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    0 < pi1 G hconn r := by
  have h1 : Fintype.card V ≤ pi1 G hconn r := pi_ge_card G hconn r
  have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

lemma pi1_ge_two_of_ne [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {r x : V} (h : x ≠ r) : 2 ≤ pi1 G hconn r := by
  have h1 : Fintype.card V ≤ pi1 G hconn r := pi_ge_card G hconn r
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, r, h⟩
  omega

lemma cheapFree_root_zero [Fintype V] {G : SimpleGraph V} {r : V} {C : Config V}
    (hcf : isCheapFree G r C) : C r = 0 := by
  by_contra hpos
  have h1 : delta r 1 ≤ C := by
    intro v; by_cases hv : v = r
    · subst hv; simp [delta]; omega
    · simp [delta, hv]
  have hm : mass (delta r 1) ≤ 2 ^ ecc G r := by
    rw [mass_delta]; exact Nat.one_le_two_pow
  exact hcf (delta r 1) h1 hm ⟨delta r 1, Reach.refl _, by simp⟩

lemma cheapFree_lt_two_pow_dist [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {r v : V} {C : Config V} (hcf : isCheapFree G r C) :
    C v < 2 ^ G.dist r v := by
  by_contra hge
  push_neg at hge
  have h1 : delta v (2 ^ G.dist r v) ≤ C := by
    intro x; by_cases hx : x = v
    · subst hx; simp [delta]; exact hge
    · simp [delta, hx]
  have hm : mass (delta v (2 ^ G.dist r v)) ≤ 2 ^ ecc G r := by
    rw [mass_delta]; exact Nat.pow_le_pow_right (by omega) (dist_le_ecc G r v)
  have hdel : CanDeliver G (delta v (2 ^ G.dist r v)) r 1 := by
    have := canDeliver_dist G hconn v r 1
    rw [Nat.one_mul, G.dist_comm] at this
    exact this
  exact hcf (delta v (2 ^ G.dist r v)) h1 hm hdel

lemma cheapFree_of_le [Fintype V] {G : SimpleGraph V} {r : V} {C₁ C₂ : Config V}
    (hcf : isCheapFree G r C₂) (hle : C₁ ≤ C₂) : isCheapFree G r C₁ :=
  fun W hW hm hd => hcf W (leConf_trans hW hle) hm hd

/-- Useful helper for evaluating `fire C u v` inside a sum over `Finset.univ`. -/
lemma sum_fire_eq [Fintype V] (C : Config V) {u v : V} (hne : u ≠ v) (hu : 2 ≤ C u) (f : V → ℕ) :
    ∑ x : V, fire C u v x * f x + 2 * f u =
      ∑ x : V, C x * f x + f v := by
  have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hv_mem : v ∈ (Finset.univ.erase u : Finset V) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
  rw [← Finset.add_sum_erase _ (fun x => C x * f x) hu_mem,
      ← Finset.add_sum_erase _ (fun x => C x * f x) hv_mem]
  have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, fire C u v x * f x =
      ∑ x ∈ (Finset.univ.erase u).erase v, C x * f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_erase] at hx
    simp [fire, hx.1, hx.2.1]
  rw [hrest]
  have hveq : (if v = u then C u - 2 else C v + 1) = C v + 1 := by simp [hne.symm]
  simp only [fire, ite_true]
  rw [hveq]
  have h1 : (C u - 2) * f u + 2 * f u = C u * f u := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  rw [Nat.add_mul, Nat.one_mul]
  linarith

end Moves

end PaperM2
