import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Operational edge-weighted and ordinary graph pebbling, pure-pile walk
products, cleared-denominator potential, single-pebble drop, and maximum
target harvest. -/

namespace PaperX3

universe u

/-- A finite connected simple graph equipped with symmetric integer edge firing
costs `a u v ≥ 2`. Ordinary pebbling is the special case `a u v = 2`. -/
structure WeightedGraph (V : Type u) [Fintype V] [DecidableEq V] where
  G : SimpleGraph V
  a : V → V → ℕ
  symm : ∀ u v, a u v = a v u
  ge_two : ∀ {u v}, G.Adj u v → 2 ≤ a u v
  conn : G.Connected

/-- Ordinary unweighted pebbling on a finite connected simple graph (`a_e = 2`). -/
def ordinaryGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) : WeightedGraph V where
  G := G
  a := fun _ _ => 2
  symm := fun _ _ => rfl
  ge_two := fun _ => Nat.le_refl 2
  conn := hconn

/-- A pebble configuration assigns a nonnegative integer stock to each vertex. -/
abbrev Config (V : Type u) := V → ℕ

variable {V : Type u}

/-- Pointwise partial order on configurations. -/
def ConfigLe (C D : Config V) : Prop := ∀ v, C v ≤ D v

theorem configLe_refl (C : Config V) : ConfigLe C C := fun _ => Nat.le_refl _

theorem configLe_trans {C D E : Config V} (h : ConfigLe C D) (j : ConfigLe D E) :
    ConfigLe C E := fun v => Nat.le_trans (h v) (j v)

theorem configLe_antisymm {C D : Config V} (h : ConfigLe C D) (j : ConfigLe D C) :
    C = D := funext fun v => Nat.le_antisymm (h v) (j v)

/-- Pointwise addition of configurations. -/
def configAdd (A B : Config V) : Config V := fun v => A v + B v

@[simp] theorem configAdd_apply (A B : Config V) (v : V) :
    configAdd A B v = A v + B v := rfl

theorem configAdd_comm (A B : Config V) : configAdd A B = configAdd B A :=
  funext fun v => Nat.add_comm (A v) (B v)

theorem configAdd_assoc (A B C : Config V) :
    configAdd (configAdd A B) C = configAdd A (configAdd B C) :=
  funext fun v => Nat.add_assoc (A v) (B v) (C v)

theorem configAdd_zero (A : Config V) : configAdd A 0 = A :=
  funext fun v => Nat.add_zero (A v)

theorem zero_configAdd (A : Config V) : configAdd 0 A = A :=
  funext fun v => Nat.zero_add (A v)

/-- Pointwise truncated subtraction of configurations. -/
def configSub (A B : Config V) : Config V := fun v => A v - B v

@[simp] theorem configSub_apply (A B : Config V) (v : V) :
    configSub A B v = A v - B v := rfl

theorem configAdd_sub_cancel_of_le {A B : Config V} (h : ConfigLe B A) :
    configAdd B (configSub A B) = A :=
  funext fun v => Nat.add_sub_cancel' (h v)

/-- Unit stock placing one pebble at `v`. -/
def unitConfig [DecidableEq V] (v : V) : Config V := fun w => if w = v then 1 else 0

@[simp] theorem unitConfig_self [DecidableEq V] (v : V) : unitConfig v v = 1 := by
  simp [unitConfig]

theorem unitConfig_ne [DecidableEq V] {v w : V} (h : w ≠ v) : unitConfig v w = 0 := by
  simp [unitConfig, h]

/-- Pure pile placing `k` pebbles at `v`. -/
def pureConfig [DecidableEq V] (v : V) (k : ℕ) : Config V := fun w => if w = v then k else 0

@[simp] theorem pureConfig_self [DecidableEq V] (v : V) (k : ℕ) : pureConfig v k v = k := by
  simp [pureConfig]

theorem pureConfig_ne [DecidableEq V] {v w : V} (k : ℕ) (h : w ≠ v) : pureConfig v k w = 0 := by
  simp [pureConfig, h]

@[simp] theorem pureConfig_zero [DecidableEq V] (v : V) : pureConfig v 0 = 0 := by
  funext w; simp [pureConfig]

@[simp] theorem pureConfig_one [DecidableEq V] (v : V) : pureConfig v 1 = unitConfig v := rfl

theorem pureConfig_add [DecidableEq V] (v : V) (k l : ℕ) :
    configAdd (pureConfig v k) (pureConfig v l) = pureConfig v (k + l) := by
  funext w; by_cases h : w = v <;> simp [pureConfig, h]

/-- Total pebble mass of a configuration. -/
def mass [Fintype V] (C : Config V) : ℕ := ∑ v : V, C v

theorem mass_zero [Fintype V] : mass (0 : Config V) = 0 := by
  simp [mass]

theorem mass_add [Fintype V] (A B : Config V) :
    mass (configAdd A B) = mass A + mass B := by
  simp [mass, configAdd, Finset.sum_add_distrib]

theorem mass_unit [Fintype V] [DecidableEq V] (v : V) : mass (unitConfig v) = 1 := by
  simp [mass, unitConfig]

theorem mass_pure [Fintype V] [DecidableEq V] (v : V) (k : ℕ) :
    mass (pureConfig v k) = k := by
  simp [mass, pureConfig]

theorem mass_le_of_configLe [Fintype V] {A B : Config V} (h : ConfigLe A B) :
    mass A ≤ mass B :=
  Finset.sum_le_sum fun v _ => h v

theorem mass_lt_of_configLe_not_ge [Fintype V] {A B : Config V}
    (hle : ConfigLe A B) (hng : ¬ ConfigLe B A) : mass A < mass B := by
  have ⟨v, hv⟩ : ∃ v, A v < B v := by
    by_contra h
    push Not at h
    exact hng h
  exact Finset.sum_lt_sum (fun w _ => hle w) ⟨v, Finset.mem_univ v, hv⟩

section WeightedOps

variable [Fintype V] [DecidableEq V]

/-- Coordinate update for one legal move from `u` to `v` at cost `cost`. -/
def stepUpdate (cost : ℕ) (C : Config V) (u v : V) : Config V :=
  fun w => if w = u then C u - cost else if w = v then C v + 1 else C w

omit [Fintype V] in
theorem stepUpdate_source (cost : ℕ) (C : Config V) (u v : V) :
    stepUpdate cost C u v u = C u - cost := by simp [stepUpdate]

omit [Fintype V] in
theorem stepUpdate_target (cost : ℕ) (C : Config V) {u v : V} (h : u ≠ v) :
    stepUpdate cost C u v v = C v + 1 := by simp [stepUpdate, h.symm]

omit [Fintype V] in
theorem stepUpdate_other (cost : ℕ) (C : Config V) {u v w : V}
    (hu : w ≠ u) (hv : w ≠ v) : stepUpdate cost C u v w = C w := by
  simp [stepUpdate, hu, hv]

/-- One legal weighted pebbling move along an edge `u -- v`. -/
inductive PebblingStep (W : WeightedGraph V) : Config V → Config V → Prop where
  | move (u v : V) (C : Config V) (adj : W.G.Adj u v) (stock : W.a u v ≤ C u) :
      PebblingStep W C (stepUpdate (W.a u v) C u v)

/-- Finite reflexive-transitive sequence of legal weighted pebbling moves. -/
inductive Steps (W : WeightedGraph V) : Config V → Config V → Prop where
  | refl (C : Config V) : Steps W C C
  | step {C D E : Config V} : PebblingStep W C D → Steps W D E → Steps W C E

theorem Steps.trans {W : WeightedGraph V} {C D E : Config V}
    (h1 : Steps W C D) (h2 : Steps W D E) : Steps W C E := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact Steps.step s (ih h2)

theorem Steps.single {W : WeightedGraph V} {C D : Config V}
    (s : PebblingStep W C D) : Steps W C D :=
  Steps.step s (Steps.refl D)

/-- `C` can deliver at least `k` pebbles to target `t`. -/
def CanReachK (W : WeightedGraph V) (C : Config V) (t : V) (k : ℕ) : Prop :=
  ∃ D, Steps W C D ∧ k ≤ D t

theorem canReachK_of_stock (W : WeightedGraph V) (C : Config V) (t : V)
    {k : ℕ} (hk : k ≤ C t) : CanReachK W C t k :=
  ⟨C, Steps.refl C, hk⟩

theorem canReachK_zero (W : WeightedGraph V) (C : Config V) (t : V) :
    CanReachK W C t 0 :=
  canReachK_of_stock W C t (Nat.zero_le _)

theorem pebblingStep_add_reserve (W : WeightedGraph V) {C C' : Config V} (R : Config V)
    (s : PebblingStep W C C') :
    PebblingStep W (configAdd C R) (configAdd C' R) := by
  cases s with
  | move u v C adj stock =>
    have hneq : u ≠ v := W.G.ne_of_adj adj
    have hstock : W.a u v ≤ configAdd C R u := Nat.le_trans stock (Nat.le_add_right _ _)
    have heq : stepUpdate (W.a u v) (configAdd C R) u v =
        configAdd (stepUpdate (W.a u v) C u v) R := by
      funext w
      by_cases hu : w = u
      · subst hu
        simp only [stepUpdate_source, configAdd_apply]
        omega
      · by_cases hv : w = v
        · subst hv
          simp only [stepUpdate_target _ _ hneq, configAdd_apply]
          omega
        · simp only [stepUpdate_other _ _ hu hv, configAdd_apply]
    rw [← heq]
    exact PebblingStep.move u v (configAdd C R) adj hstock

theorem steps_add_reserve (W : WeightedGraph V) {C C' : Config V} (R : Config V)
    (s : Steps W C C') : Steps W (configAdd C R) (configAdd C' R) := by
  induction s with
  | refl => exact Steps.refl _
  | step h _ ih => exact Steps.step (pebblingStep_add_reserve W R h) ih

theorem steps_add_left_reserve (W : WeightedGraph V) (R : Config V) {C C' : Config V}
    (s : Steps W C C') : Steps W (configAdd R C) (configAdd R C') := by
  rw [configAdd_comm R C, configAdd_comm R C']
  exact steps_add_reserve W R s

theorem steps_monotone (W : WeightedGraph V) {C C' D : Config V}
    (s : Steps W C C') (hle : ConfigLe C D) :
    ∃ D', Steps W D D' ∧ ConfigLe C' D' := by
  refine ⟨configAdd C' (configSub D C), ?_, fun w => Nat.le_add_right _ _⟩
  have h1 := steps_add_reserve W (configSub D C) s
  rwa [configAdd_sub_cancel_of_le hle] at h1

theorem canReachK_monotone (W : WeightedGraph V) {C D : Config V} {t : V} {k : ℕ}
    (h : CanReachK W C t k) (hle : ConfigLe C D) : CanReachK W D t k := by
  obtain ⟨C', s, hk⟩ := h
  obtain ⟨D', s', hle'⟩ := steps_monotone W s hle
  exact ⟨D', s', Nat.le_trans hk (hle' t)⟩

theorem canReachK_mono_k (W : WeightedGraph V) {C : Config V} {t : V} {k l : ℕ}
    (h : CanReachK W C t k) (hlk : l ≤ k) : CanReachK W C t l := by
  obtain ⟨D, s, hk⟩ := h
  exact ⟨D, s, Nat.le_trans hlk hk⟩

theorem canReachK_add (W : WeightedGraph V) {A B : Config V} {t : V} {k l : ℕ}
    (hA : CanReachK W A t k) (hB : CanReachK W B t l) :
    CanReachK W (configAdd A B) t (k + l) := by
  obtain ⟨A', sA, hk⟩ := hA
  obtain ⟨B', sB, hl⟩ := hB
  refine ⟨configAdd A' B', (steps_add_reserve W B sA).trans (steps_add_left_reserve W A' sB), ?_⟩
  exact Nat.add_le_add hk hl

theorem mass_step_drop (W : WeightedGraph V) {C C' : Config V}
    (s : PebblingStep W C C') : mass C' + 1 ≤ mass C := by
  cases s with
  | move u v C adj stock =>
    have hneq : u ≠ v := W.G.ne_of_adj adj
    have hge : 2 ≤ W.a u v := W.ge_two adj
    have hsub : mass (stepUpdate (W.a u v) C u v) + W.a u v = mass C + 1 := by
      unfold mass
      have hsplit : ∀ f : V → ℕ, ∑ w : V, f w =
          f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
        intro f
        have hu : u ∈ Finset.univ := Finset.mem_univ u
        have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hneq.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ f hu, ← Finset.add_sum_erase _ f hv, Nat.add_assoc]
      rw [hsplit (stepUpdate (W.a u v) C u v), hsplit C]
      have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, stepUpdate (W.a u v) C u v w =
          ∑ w ∈ (Finset.univ.erase u).erase v, C w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hnv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hnu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        exact stepUpdate_other _ _ hnu hnv
      rw [hrest, stepUpdate_source, stepUpdate_target _ _ hneq]
      omega
    omega

theorem mass_steps_le (W : WeightedGraph V) {C C' : Config V}
    (s : Steps W C C') : mass C' ≤ mass C := by
  induction s with
  | refl => exact Nat.le_refl _
  | step h _ ih => exact Nat.le_trans ih (Nat.le_of_succ_le (mass_step_drop W h))

theorem canReachK_le_mass (W : WeightedGraph V) {C : Config V} {t : V} {k : ℕ}
    (h : CanReachK W C t k) : k ≤ mass C := by
  obtain ⟨D, s, hk⟩ := h
  have h1 : D t ≤ mass D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  exact Nat.le_trans hk (Nat.le_trans h1 (mass_steps_le W s))

theorem canReachK_zero_config_iff (W : WeightedGraph V) {t : V} {k : ℕ} :
    CanReachK W 0 t k ↔ k = 0 := by
  constructor
  · intro h
    have := canReachK_le_mass W h
    simp [mass_zero] at this
    exact this
  · intro hk; subst hk; exact canReachK_zero W 0 t

/-- Multiplicative weight of a walk in `W`. -/
def walkWeight (W : WeightedGraph V) : ∀ {u v : V}, W.G.Walk u v → ℕ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => W.a u v * walkWeight W p

theorem walkWeight_pos (W : WeightedGraph V) {u v : V} (p : W.G.Walk u v) :
    0 < walkWeight W p := by
  induction p with
  | nil => exact Nat.one_pos
  | cons hadj _ ih =>
    exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (W.ge_two hadj)) ih

theorem walkWeight_append (W : WeightedGraph V) {u v w : V}
    (p : W.G.Walk u v) (q : W.G.Walk v w) :
    walkWeight W (p.append q) = walkWeight W p * walkWeight W q := by
  induction p with
  | nil => simp [walkWeight]
  | cons _ _ ih => simp [walkWeight, ih, Nat.mul_assoc]

theorem walkWeight_ordinary (G : SimpleGraph V) (hconn : G.Connected)
    {u v : V} (p : G.Walk u v) :
    walkWeight (ordinaryGraph G hconn) p = 2 ^ p.length := by
  induction p with
  | nil => simp [walkWeight]
  | cons _ _ ih =>
    change 2 * walkWeight (ordinaryGraph G hconn) _ = 2 ^ (_ + 1)
    rw [ih, pow_succ']

/-- Sending `k * walkWeight W p` pebbles from `u` along `p` yields `k` at `v`. -/
theorem walk_delivers (W : WeightedGraph V) {u v : V} (p : W.G.Walk u v) (k : ℕ) :
    CanReachK W (pureConfig u (k * walkWeight W p)) v k := by
  induction p generalizing k with
  | nil =>
    simp only [walkWeight, Nat.mul_one]
    exact canReachK_of_stock W _ _ (by simp)
  | @cons u m v hadj rest ih =>
    have hpush : ∀ j : ℕ, Steps W (pureConfig u (j * W.a u m)) (pureConfig m j) := by
      intro j
      induction j with
      | zero => simp; exact Steps.refl _
      | succ j ihj =>
        have hstep : PebblingStep W
            (configAdd (pureConfig u (W.a u m)) (pureConfig u (j * W.a u m)))
            (configAdd (pureConfig m 1) (pureConfig u (j * W.a u m))) := by
          have hs := PebblingStep.move u m (pureConfig u (W.a u m)) hadj (by simp)
          have hupd : stepUpdate (W.a u m) (pureConfig u (W.a u m)) u m = pureConfig m 1 := by
            funext w
            by_cases hu : w = u
            · subst hu; simp [stepUpdate_source, pureConfig_ne 1 (W.G.ne_of_adj hadj)]
            · by_cases hm : w = m
              · subst hm; simp [stepUpdate_target _ _ (W.G.ne_of_adj hadj), pureConfig_ne _ (W.G.ne_of_adj hadj).symm]
              · simp [stepUpdate_other _ _ hu hm, pureConfig_ne _ hu, pureConfig_ne _ hm]
          rw [hupd] at hs
          exact pebblingStep_add_reserve W _ hs
        have h1 : Steps W (pureConfig u ((j + 1) * W.a u m))
            (configAdd (pureConfig m 1) (pureConfig u (j * W.a u m))) := by
          have heq : pureConfig u ((j + 1) * W.a u m) =
              configAdd (pureConfig u (W.a u m)) (pureConfig u (j * W.a u m)) := by
            rw [pureConfig_add]; congr 1; ring
          rw [heq]
          exact Steps.single hstep
        have h2 : Steps W (configAdd (pureConfig m 1) (pureConfig u (j * W.a u m)))
            (pureConfig m (j + 1)) := by
          have heq : pureConfig m (j + 1) = configAdd (pureConfig m 1) (pureConfig m j) := by
            rw [pureConfig_add]; congr 1; omega
          rw [heq]
          exact steps_add_left_reserve W _ ihj
        exact h1.trans h2
    have heq : k * walkWeight W (.cons hadj rest) = (k * walkWeight W rest) * W.a u m := by
      simp [walkWeight]; ring
    rw [heq]
    obtain ⟨D, sD, hD⟩ := ih k
    exact ⟨D, (hpush (k * walkWeight W rest)).trans sD, hD⟩

/-- Minimum single-pebble pure-pile delivery cost from `v` to `t`. -/
noncomputable def purePrice (W : WeightedGraph V) (t v : V) : ℕ :=
  sInf {w : ℕ | ∃ p : W.G.Walk v t, walkWeight W p = w}

theorem purePrice_spec (W : WeightedGraph V) (t v : V) :
    ∃ p : W.G.Walk v t, walkWeight W p = purePrice W t v := by
  have hne : {w : ℕ | ∃ p : W.G.Walk v t, walkWeight W p = w}.Nonempty := by
    obtain ⟨p⟩ := W.conn v t
    exact ⟨walkWeight W p, p, rfl⟩
  exact Nat.sInf_mem hne

theorem purePrice_le_walkWeight (W : WeightedGraph V) {t v : V} (p : W.G.Walk v t) :
    purePrice W t v ≤ walkWeight W p :=
  Nat.sInf_le ⟨p, rfl⟩

theorem purePrice_pos (W : WeightedGraph V) (t v : V) : 0 < purePrice W t v := by
  obtain ⟨p, hp⟩ := purePrice_spec W t v
  rw [← hp]
  exact walkWeight_pos W p

theorem purePrice_self (W : WeightedGraph V) (t : V) : purePrice W t t = 1 := by
  apply Nat.le_antisymm
  · exact purePrice_le_walkWeight W .nil
  · exact purePrice_pos W t t

theorem purePrice_triangle (W : WeightedGraph V) (t : V) {u v : V} (hadj : W.G.Adj u v) :
    purePrice W t u ≤ W.a u v * purePrice W t v := by
  obtain ⟨p, hp⟩ := purePrice_spec W t v
  have h := purePrice_le_walkWeight W (.cons hadj p)
  simpa [walkWeight, hp] using h

theorem purePrice_ordinary (G : SimpleGraph V) (hconn : G.Connected) (t v : V) :
    purePrice (ordinaryGraph G hconn) t v = 2 ^ G.dist v t := by
  apply Nat.le_antisymm
  · obtain ⟨p, hp⟩ := (hconn v t).exists_walk_length_eq_dist
    have h := purePrice_le_walkWeight (ordinaryGraph G hconn) p
    rw [walkWeight_ordinary, hp] at h
    exact h
  · obtain ⟨p, hp⟩ := purePrice_spec (ordinaryGraph G hconn) t v
    change G.Walk v t at p
    rw [← hp, walkWeight_ordinary G hconn p]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (SimpleGraph.dist_le p)

theorem pureConfig_delivers_one (W : WeightedGraph V) (t v : V) :
    CanReachK W (pureConfig v (purePrice W t v)) t 1 := by
  obtain ⟨p, hp⟩ := purePrice_spec W t v
  have h := walk_delivers W p 1
  simpa [hp] using h

theorem pureConfig_delivers_k (W : WeightedGraph V) (t v : V) (k : ℕ) :
    CanReachK W (pureConfig v (k * purePrice W t v)) t k := by
  obtain ⟨p, hp⟩ := purePrice_spec W t v
  have h := walk_delivers W p k
  simpa [hp] using h

/-- Product `Q = ∏_i q_i` of pure-pile prices to target `t`. -/
noncomputable def priceProd (W : WeightedGraph V) (t : V) : ℕ :=
  ∏ v : V, purePrice W t v

theorem priceProd_pos (W : WeightedGraph V) (t : V) : 0 < priceProd W t :=
  Finset.prod_pos fun v _ => purePrice_pos W t v

theorem purePrice_dvd_priceProd (W : WeightedGraph V) (t v : V) :
    purePrice W t v ∣ priceProd W t :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ v)

/-- Cleared-denominator potential weight `ω_v = Q / q_v`. -/
noncomputable def potWeight (W : WeightedGraph V) (t v : V) : ℕ :=
  priceProd W t / purePrice W t v

theorem purePrice_mul_potWeight (W : WeightedGraph V) (t v : V) :
    purePrice W t v * potWeight W t v = priceProd W t :=
  Nat.mul_div_cancel' (purePrice_dvd_priceProd W t v)

theorem potWeight_pos (W : WeightedGraph V) (t v : V) : 0 < potWeight W t v := by
  have h := purePrice_mul_potWeight W t v
  have hp := priceProd_pos W t
  by_contra hz
  push Not at hz
  simp [Nat.le_zero.mp hz] at h
  omega

theorem potWeight_target (W : WeightedGraph V) (t : V) : potWeight W t t = priceProd W t := by
  simp [potWeight, purePrice_self]

theorem potWeight_adj (W : WeightedGraph V) (t : V) {u v : V} (hadj : W.G.Adj u v) :
    potWeight W t v ≤ W.a u v * potWeight W t u := by
  have htri := purePrice_triangle W t hadj
  have h1 : purePrice W t u * potWeight W t u * potWeight W t v ≤
      W.a u v * (purePrice W t v * potWeight W t v) * potWeight W t u := by
    have := Nat.mul_le_mul_right (potWeight W t u * potWeight W t v) htri
    linarith
  rw [purePrice_mul_potWeight, purePrice_mul_potWeight] at h1
  have hmul' : priceProd W t * potWeight W t v ≤ priceProd W t * (W.a u v * potWeight W t u) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmul' (priceProd_pos W t)

/-- Cleared-denominator potential `Φ(C) = ∑_v C(v) * ω_v`. -/
noncomputable def potential (W : WeightedGraph V) (t : V) (C : Config V) : ℕ :=
  ∑ v : V, C v * potWeight W t v

theorem potential_add (W : WeightedGraph V) (t : V) (A B : Config V) :
    potential W t (configAdd A B) = potential W t A + potential W t B := by
  simp [potential, configAdd, Nat.add_mul, Finset.sum_add_distrib]

theorem potential_unit (W : WeightedGraph V) (t v : V) :
    potential W t (unitConfig v) = potWeight W t v := by
  simp [potential, unitConfig]

theorem potential_pure (W : WeightedGraph V) (t v : V) (k : ℕ) :
    potential W t (pureConfig v k) = k * potWeight W t v := by
  simp [potential, pureConfig]

theorem potential_step_le (W : WeightedGraph V) (t : V) {C C' : Config V}
    (s : PebblingStep W C C') : potential W t C' ≤ potential W t C := by
  cases s with
  | move u v C adj stock =>
    have hneq : u ≠ v := W.G.ne_of_adj adj
    have hpot := potWeight_adj W t adj
    have hsplit : ∀ f : V → ℕ, ∑ w : V, f w =
        f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
      intro f
      have hu : u ∈ Finset.univ := Finset.mem_univ u
      have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hneq.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ f hu, ← Finset.add_sum_erase _ f hv, Nat.add_assoc]
    unfold potential
    rw [hsplit (fun w => stepUpdate (W.a u v) C u v w * potWeight W t w),
        hsplit (fun w => C w * potWeight W t w)]
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v,
          stepUpdate (W.a u v) C u v w * potWeight W t w =
        ∑ w ∈ (Finset.univ.erase u).erase v, C w * potWeight W t w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hnv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hnu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [stepUpdate_other _ _ hnu hnv]
    rw [hrest, stepUpdate_source, stepUpdate_target _ _ hneq]
    have hdec : (C u - W.a u v) * potWeight W t u + W.a u v * potWeight W t u =
        C u * potWeight W t u := by
      rw [← Nat.add_mul, Nat.sub_add_cancel stock]
    have hadd : (C v + 1) * potWeight W t v = C v * potWeight W t v + potWeight W t v := by
      ring
    linarith

theorem potential_steps_le (W : WeightedGraph V) (t : V) {C C' : Config V}
    (s : Steps W C C') : potential W t C' ≤ potential W t C := by
  induction s with
  | refl => exact Nat.le_refl _
  | step h _ ih => exact Nat.le_trans ih (potential_step_le W t h)

theorem canReachK_potential_le (W : WeightedGraph V) (t : V) {C : Config V} {k : ℕ}
    (h : CanReachK W C t k) : k * priceProd W t ≤ potential W t C := by
  obtain ⟨D, s, hk⟩ := h
  have h1 : k * priceProd W t = k * potWeight W t t := by rw [potWeight_target]
  have h2 : k * potWeight W t t ≤ D t * potWeight W t t := Nat.mul_le_mul_right _ hk
  have h3 : D t * potWeight W t t ≤ potential W t D :=
    Finset.single_le_sum (f := fun v => D v * potWeight W t v)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  exact Nat.le_trans (h1 ▸ h2) (Nat.le_trans h3 (potential_steps_le W t s))

/-- Maximum target harvest `h(C) = max {k : C →_t k}`. -/
noncomputable def harvest (W : WeightedGraph V) (t : V) (C : Config V) : ℕ :=
  sSup {k : ℕ | CanReachK W C t k}

theorem harvest_bddAbove (W : WeightedGraph V) (t : V) (C : Config V) :
    BddAbove {k : ℕ | CanReachK W C t k} :=
  ⟨mass C, fun _ hk => canReachK_le_mass W hk⟩

theorem harvest_canReachK (W : WeightedGraph V) (t : V) (C : Config V) :
    CanReachK W C t (harvest W t C) := by
  have hne : {k : ℕ | CanReachK W C t k}.Nonempty := ⟨0, canReachK_zero W C t⟩
  exact Nat.sSup_mem hne (harvest_bddAbove W t C)

theorem le_harvest_iff (W : WeightedGraph V) (t : V) (C : Config V) (k : ℕ) :
    k ≤ harvest W t C ↔ CanReachK W C t k := by
  constructor
  · intro hk; exact canReachK_mono_k W (harvest_canReachK W t C) hk
  · intro hk; exact le_csSup (harvest_bddAbove W t C) hk

theorem harvest_lt_iff (W : WeightedGraph V) (t : V) (C : Config V) (k : ℕ) :
    harvest W t C < k ↔ ¬ CanReachK W C t k := by
  rw [← not_le, le_harvest_iff]

theorem harvest_monotone (W : WeightedGraph V) (t : V) {C D : Config V}
    (hle : ConfigLe C D) : harvest W t C ≤ harvest W t D := by
  rw [le_harvest_iff]
  exact canReachK_monotone W (harvest_canReachK W t C) hle

theorem harvest_zero (W : WeightedGraph V) (t : V) : harvest W t 0 = 0 := by
  exact (canReachK_zero_config_iff W).mp (harvest_canReachK W t 0)

theorem harvest_add_ge (W : WeightedGraph V) (t : V) (A B : Config V) :
    harvest W t A + harvest W t B ≤ harvest W t (configAdd A B) := by
  rw [le_harvest_iff]
  exact canReachK_add W (harvest_canReachK W t A) (harvest_canReachK W t B)

theorem harvest_add_pure_ge (W : WeightedGraph V) (t : V) (C : Config V) (v : V) (k : ℕ) :
    harvest W t C + k ≤ harvest W t (configAdd C (pureConfig v (k * purePrice W t v))) := by
  rw [le_harvest_iff]
  exact canReachK_add W (harvest_canReachK W t C) (pureConfig_delivers_k W t v k)

theorem harvest_ge_sum_div (W : WeightedGraph V) (t : V) (C : Config V) :
    ∑ v : V, C v / purePrice W t v ≤ harvest W t C := by
  have hreach : ∀ s : Finset V,
      CanReachK W (fun v => if v ∈ s then C v else 0) t (∑ v ∈ s, C v / purePrice W t v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
      exact canReachK_zero W _ _
    | insert a s ha ih =>
      have hsplit : (fun v => if v ∈ insert a s then C v else 0) =
          configAdd (pureConfig a (C a)) (fun v => if v ∈ s then C v else 0) := by
        funext v
        by_cases hva : v = a
        · subst hva; simp [ha]
        · simp [hva, pureConfig_ne _ hva]
      rw [Finset.sum_insert ha, hsplit]
      have ha_reach : CanReachK W (pureConfig a (C a)) t (C a / purePrice W t a) := by
        refine canReachK_monotone W (pureConfig_delivers_k W t a (C a / purePrice W t a)) ?_
        intro v
        by_cases hva : v = a
        · subst hva; simp only [pureConfig_self]; exact Nat.div_mul_le_self _ _
        · simp [pureConfig_ne _ hva]
      exact canReachK_add W ha_reach ih
  rw [le_harvest_iff]
  simpa using hreach Finset.univ

theorem harvest_potential_le (W : WeightedGraph V) (t : V) (C : Config V) :
    harvest W t C * priceProd W t ≤ potential W t C :=
  canReachK_potential_le W t (harvest_canReachK W t C)

theorem coord_lt_of_loser (W : WeightedGraph V) (t : V) {C : Config V} {N : ℕ}
    (h : harvest W t C < N) (v : V) : C v < N * purePrice W t v := by
  have h1 : C v / purePrice W t v ≤ harvest W t C :=
    Nat.le_trans
      (Finset.single_le_sum (f := fun x => C x / purePrice W t x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      (harvest_ge_sum_div W t C)
  have h2 : C v / purePrice W t v < N := Nat.lt_of_le_of_lt h1 h
  have hp := purePrice_pos W t v
  have := Nat.lt_mul_of_div_lt h2 hp
  exact this

/-- Ghost-pebble lemma: removing one pebble leaves a reachable configuration
within one ghost pebble of the original target state. -/
theorem steps_drop_one (W : WeightedGraph V) {X C : Config V}
    (s : Steps W X C) :
    ∀ {B : Config V} {w : V}, ConfigLe X (configAdd B (unitConfig w)) →
    ∃ C' w', Steps W B C' ∧ ConfigLe C (configAdd C' (unitConfig w')) := by
  induction s with
  | refl =>
    intro B w hle
    exact ⟨B, w, Steps.refl B, hle⟩
  | @step X X₁ C hstep _ ih =>
    intro B w hle
    cases hstep with
    | move u v X adj stock =>
      have hneq : u ≠ v := W.G.ne_of_adj adj
      by_cases hBu : W.a u v ≤ B u
      · have hstepB : PebblingStep W B (stepUpdate (W.a u v) B u v) :=
          PebblingStep.move u v B adj hBu
        have hle1 : ConfigLe (stepUpdate (W.a u v) X u v)
            (configAdd (stepUpdate (W.a u v) B u v) (unitConfig w)) := by
          intro x
          by_cases hxu : x = u
          · subst hxu
            simp only [stepUpdate_source, configAdd_apply]
            have := hle x; simp only [configAdd_apply] at this; omega
          · by_cases hxv : x = v
            · subst hxv
              simp only [stepUpdate_target _ _ hneq, configAdd_apply]
              have := hle x; simp only [configAdd_apply] at this; omega
            · simp only [stepUpdate_other _ _ hxu hxv, configAdd_apply]
              exact hle x
        obtain ⟨C', w', s', hle'⟩ := ih hle1
        exact ⟨C', w', Steps.step hstepB s', hle'⟩
      · have huw : u = w := by
          have := hle u
          simp only [configAdd_apply, unitConfig] at this
          split_ifs at this with heq
          · exact heq
          · omega
        subst huw
        have hBeq : B u + 1 = W.a u v := by
          have := hle u
          simp only [configAdd_apply, unitConfig_self] at this
          omega
        have hXeq : X u = W.a u v := by
          have := hle u
          simp only [configAdd_apply, unitConfig_self] at this
          omega
        have hle1 : ConfigLe (stepUpdate (W.a u v) X u v) (configAdd B (unitConfig v)) := by
          intro x
          by_cases hxu : x = u
          · subst hxu
            simp only [stepUpdate_source, hXeq, Nat.sub_self, configAdd_apply, Nat.zero_le]
          · by_cases hxv : x = v
            · subst hxv
              have h := hle x
              simp only [configAdd_apply, unitConfig_ne hneq.symm, Nat.add_zero] at h
              simp only [stepUpdate_target _ _ hneq, configAdd_apply, unitConfig_self]
              omega
            · have h := hle x
              simp only [configAdd_apply, unitConfig_ne hxu, Nat.add_zero] at h
              simp only [stepUpdate_other _ _ hxu hxv, configAdd_apply, unitConfig_ne hxv, Nat.add_zero]
              exact h
        exact ih hle1

/-- Single-token Lipschitz bound: `h(C + e_v) ≤ h(C) + 1`. -/
theorem harvest_add_unit_le (W : WeightedGraph V) (t : V) (C : Config V) (v : V) :
    harvest W t (configAdd C (unitConfig v)) ≤ harvest W t C + 1 := by
  obtain ⟨D, sD, hD⟩ := harvest_canReachK W t (configAdd C (unitConfig v))
  obtain ⟨D', w', sD', hle'⟩ := steps_drop_one W sD (configLe_refl _)
  have h1 : harvest W t (configAdd C (unitConfig v)) ≤ D' t + 1 := by
    have ht := hle' t
    simp only [configAdd_apply, unitConfig] at ht
    split_ifs at ht <;> omega
  have h2 : D' t ≤ harvest W t C := (le_harvest_iff W t C (D' t)).mpr ⟨D', sD', Nat.le_refl _⟩
  omega

/-- Exact target increment: `h(C + e_t) = h(C) + 1`. -/
theorem harvest_add_target (W : WeightedGraph V) (t : V) (C : Config V) :
    harvest W t (configAdd C (unitConfig t)) = harvest W t C + 1 := by
  apply Nat.le_antisymm (harvest_add_unit_le W t C t)
  have h := harvest_add_pure_ge W t C t 1
  simpa [purePrice_self] using h

end WeightedOps

end PaperX3
