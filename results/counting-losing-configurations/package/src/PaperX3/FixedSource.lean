import PaperX3.Reduction
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic

/-! Fixed-source delivery threshold `β_K(H)`, exact recurrence, initial sink
occupancy removal, nonpure minimal-demand profile `α_j(H)`, exact envelope
`h(H + p e_u) = max_{α_j ≤ p} ⌊(p + g_j) / κ⌋`, sufficient onset `(κ - 1) |H|`,
exact earliest permanent translation onset, and an explicit `C_4` counterexample
refuting onset-0. -/

namespace PaperX3

open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Fixed-source threshold `β_K(H)` and exact recurrence -/

/-- Least source supply `p` at `u` delivering at least `K` pebbles to `t` with
fixed helper stock `H`. (Finite because `p = K * q_u` always suffices.) -/
noncomputable def beta (W : WeightedGraph V) (u t : V) (H : Config V) (K : ℕ) : ℕ :=
  sInf {p : ℕ | CanReachK W (configAdd H (pureConfig u p)) t K}

theorem beta_spec (W : WeightedGraph V) (u t : V) (H : Config V) (K : ℕ) :
    CanReachK W (configAdd H (pureConfig u (beta W u t H K))) t K := by
  have hne : {p : ℕ | CanReachK W (configAdd H (pureConfig u p)) t K}.Nonempty :=
    ⟨K * purePrice W t u,
      canReachK_monotone W (pureConfig_delivers_k W t u K) (fun v => Nat.le_add_left _ _)⟩
  exact Nat.sInf_mem hne

theorem beta_le_iff (W : WeightedGraph V) (u t : V) (H : Config V) (K p : ℕ) :
    beta W u t H K ≤ p ↔ K ≤ harvest W t (configAdd H (pureConfig u p)) := by
  rw [le_harvest_iff]
  constructor
  · intro hle
    exact canReachK_monotone W (beta_spec W u t H K) fun v => by
      dsimp only [configAdd]
      by_cases hvu : v = u
      · subst hvu; simp; omega
      · simp [pureConfig_ne _ hvu]
  · intro hreach
    exact Nat.sInf_le hreach

theorem beta_le_pure (W : WeightedGraph V) (u t : V) (H : Config V) (K : ℕ) :
    beta W u t H K ≤ K * purePrice W t u :=
  (beta_le_iff W u t H K _).mpr <| by
    have h := harvest_add_pure_ge W t H u K
    omega

@[simp] theorem beta_zero (W : WeightedGraph V) (u t : V) (H : Config V) :
    beta W u t H 0 = 0 :=
  Nat.le_zero.mp ((beta_le_iff W u t H 0 0).mpr (Nat.zero_le _))

/-- Boundary case `B = 0` (`H = 0`): `β_K(0) = K * q_u`. -/
theorem beta_empty_helpers (W : WeightedGraph V) (u t : V) (K : ℕ) :
    beta W u t 0 K = K * purePrice W t u := by
  apply Nat.le_antisymm (beta_le_pure W u t 0 K)
  have hpot := canReachK_potential_le W t (beta_spec W u t 0 K)
  rw [zero_configAdd, potential_pure, ← purePrice_mul_potWeight W t u] at hpot
  have h1 : K * purePrice W t u * potWeight W t u ≤
      beta W u t 0 K * potWeight W t u := by linarith
  exact Nat.le_of_mul_le_mul_right h1 (potWeight_pos W t u)

/-- Exact initial target occupancy removal: for distinct `u ≠ t` and `z = H t`,
removing `z` pebbles from `t` shifts the request `K` down by `z`. -/
theorem harvest_add_source_add_target (W : WeightedGraph V) (u t : V) (H : Config V) (p : ℕ) :
    harvest W t (configAdd H (pureConfig u p)) =
      H t + harvest W t (configAdd (fun v => if v = t then 0 else H v) (pureConfig u p)) := by
  have hsplit : ∀ (z : ℕ) (B : Config V),
      harvest W t (configAdd B (pureConfig t z)) = z + harvest W t B := by
    intro z B
    induction z with
    | zero => simp [configAdd_zero]
    | succ z ih =>
      have heq : configAdd B (pureConfig t (z + 1)) =
          configAdd (configAdd B (pureConfig t z)) (unitConfig t) := by
        rw [configAdd_assoc, show unitConfig t = pureConfig t 1 from rfl, pureConfig_add]
      rw [heq, harvest_add_target, ih]; omega
  by_cases hut : u = t
  · subst hut
    have hsplitH : configAdd H (pureConfig u p) =
        configAdd (fun v => if v = u then 0 else H v) (pureConfig u (H u + p)) := by
      funext v; by_cases hv : v = u <;> simp [hv, configAdd, pureConfig]
    rw [hsplitH, hsplit, hsplit]
    have hpure : configAdd (fun v => if v = u then 0 else H v) (pureConfig u p) =
        configAdd (fun v => if v = u then 0 else H v) (pureConfig u p) := rfl
    omega
  · have hsplitH : configAdd H (pureConfig u p) =
        configAdd (configAdd (fun v => if v = t then 0 else H v) (pureConfig u p))
          (pureConfig t (H t)) := by
      funext v
      by_cases hvt : v = t
      · subst hvt; simp [configAdd, pureConfig_ne _ (Ne.symm hut)]
      · simp [hvt, configAdd, pureConfig_ne _ hvt]
    rw [hsplitH, hsplit]

theorem beta_remove_target (W : WeightedGraph V) (u t : V) (H : Config V) (K : ℕ) (_hut : u ≠ t) :
    beta W u t H K =
      if K ≤ H t then 0
      else beta W u t (fun v => if v = t then 0 else H v) (K - H t) := by
  by_cases hle : K ≤ H t
  · rw [ite_eq_left hle]
    apply Nat.le_zero.mp
    rw [beta_le_iff, harvest_add_source_add_target]
    omega
  · rw [ite_eq_right hle]
    apply Nat.le_antisymm
    · rw [beta_le_iff, harvest_add_source_add_target]
      have := (beta_le_iff W u t (fun v => if v = t then 0 else H v) (K - H t) _).mp (Nat.le_refl _)
      omega
    · rw [beta_le_iff]
      have := (beta_le_iff W u t H K _).mp (Nat.le_refl _)
      rw [harvest_add_source_add_target] at this
      omega

/-- Off-source projection `w_off` of a configuration (`w_off u = 0`). -/
def offSource (u : V) (w : Config V) : Config V :=
  fun v => if v = u then 0 else w v

/-- Pure source demand `κ e_u`. -/
noncomputable def pureSource (W : WeightedGraph V) (u t : V) : Config V :=
  pureConfig u (purePrice W t u)

/-- A minimal one-pebble demand is *nonpure for source `u`* if `w ≠ q_u · e_u`. -/
def IsNonpureForSource (W : WeightedGraph V) (u t : V) (w : Config V) : Prop :=
  IsMinDemand W t w ∧ w ≠ pureSource W u t

theorem nonpure_source_lt (W : WeightedGraph V) (u t : V) {w : Config V}
    (h : IsNonpureForSource W u t w) : w u < purePrice W t u := by
  by_contra hge
  push Not at hge
  have hle : ConfigLe (pureSource W u t) w := fun v => by
    by_cases hvu : v = u
    · subst hvu; simpa [pureSource] using hge
    · simp [pureSource, pureConfig_ne _ hvu]
  have hge' : ConfigLe w (pureSource W u t) :=
    h.1.2 _ (pureConfig_delivers_one W t u) hle
  exact h.2 (configLe_antisymm hge' hle)

theorem nonpure_offSource_mass_pos (W : WeightedGraph V) (u t : V) {w : Config V}
    (h : IsNonpureForSource W u t w) : 0 < mass (offSource u w) := by
  by_contra hz
  push Not at hz
  have hzero : ∀ v : V, v ≠ u → w v = 0 := by
    intro v hv
    have := Finset.single_le_sum (f := offSource u w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    change offSource u w v ≤ mass (offSource u w) at this
    simp [offSource, hv] at this
    omega
  have hle : ConfigLe w (pureSource W u t) := fun v => by
    by_cases hvu : v = u
    · rw [hvu]
      have := nonpure_source_lt W u t h
      simp [pureSource]; omega
    · simp [pureSource, pureConfig_ne _ hvu, hzero v hvu]
  have hpot := canReachK_potential_le W t h.1.1
  have hsum : potential W t w = w u * potWeight W t u := by
    unfold potential
    rw [Finset.sum_eq_single u]
    · intro v _ hvu; simp [hzero v hvu]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [Nat.one_mul, hsum, ← purePrice_mul_potWeight W t u] at hpot
  have := Nat.le_of_mul_le_mul_right hpot (potWeight_pos W t u)
  have := nonpure_source_lt W u t h
  omega

/-- **Exact `β_K(H)` recurrence (Theorem 13):** for `H u = 0` and `K ≥ 1`,
`β_K(H) = min { w_u + β_{K-1}(H - w_off) | w ∈ M_t, w_off ≤ H }`.
In particular, splitting off `w = κ e_u` gives the explicit `min(κ + β_{K-1}(H), ...)` form. -/
theorem beta_succ_le (W : WeightedGraph V) (u t : V) (H : Config V) (hHu : H u = 0)
    (K : ℕ) {w : Config V} (hw : IsMinDemand W t w) (hfit : ConfigLe (offSource u w) H) :
    beta W u t H (K + 1) ≤ w u + beta W u t (configSub H (offSource u w)) K := by
  rw [beta_le_iff, le_harvest_iff]
  have hw_del : CanReachK W w t 1 := hw.1
  have hr_del : CanReachK W
      (configAdd (configSub H (offSource u w)) (pureConfig u (beta W u t (configSub H (offSource u w)) K)))
      t K := beta_spec W u t _ K
  have hcomb := canReachK_add W hw_del hr_del
  rw [Nat.add_comm 1 K] at hcomb
  refine canReachK_monotone W hcomb fun v => ?_
  dsimp only [configAdd, configSub]
  by_cases hvu : v = u
  · subst hvu; simp [hHu, offSource]
  · simp only [offSource, hvu, ite_false, pureConfig_ne _ hvu, Nat.add_zero]
    have := hfit v; simp [offSource, hvu] at this
    omega

theorem beta_succ_exists_min (W : WeightedGraph V) (u t : V) (H : Config V) (hHu : H u = 0)
    (K : ℕ) :
    ∃ w : Config V, IsMinDemand W t w ∧ ConfigLe (offSource u w) H ∧
      w u + beta W u t (configSub H (offSource u w)) K = beta W u t H (K + 1) := by
  have hspec := beta_spec W u t H (K + 1)
  obtain ⟨ws, hlen, hmin, hle⟩ := (canReachK_iff_packing W t _ (K + 1)).mp hspec
  cases ws with
  | nil => simp at hlen
  | cons w rest =>
    have hw_min : IsMinDemand W t w := hmin w (by simp)
    have hrest_len : rest.length = K := by simpa using hlen
    have hrest_reach : CanReachK W (listConfigSum rest) t K :=
      (canReachK_iff_packing W t _ K).mpr ⟨rest, hrest_len,
        fun x hx => hmin x (by simp [hx]), configLe_refl _⟩
    have hfit_w : ConfigLe (offSource u w) H := fun v => by
      by_cases hvu : v = u
      · subst hvu; simp [offSource]
      · have := hle v
        simp only [listConfigSum_cons, configAdd_apply, pureConfig_ne _ hvu, Nat.add_zero] at this
        simp [offSource, hvu]; omega
    have hrest_le : ConfigLe (listConfigSum rest)
        (configAdd (configSub H (offSource u w)) (pureConfig u (beta W u t H (K + 1) - w u))) := by
      intro v
      have := hle v
      simp only [listConfigSum_cons, configAdd_apply, configSub_apply] at this ⊢
      by_cases hvu : v = u
      · subst hvu; simp [hHu, offSource] at this ⊢; omega
      · simp only [offSource, hvu, ite_false, pureConfig_ne _ hvu, Nat.add_zero] at this ⊢
        omega
    have hbeta_rest : beta W u t (configSub H (offSource u w)) K ≤
        beta W u t H (K + 1) - w u :=
      (beta_le_iff W u t _ K _).mpr ((le_harvest_iff W t _ K).mpr
        (canReachK_monotone W hrest_reach hrest_le))
    have hwu_le : w u ≤ beta W u t H (K + 1) := by
      have := hle u; simp [hHu] at this; omega
    have hup := beta_succ_le W u t H hHu K hw_min hfit_w
    exact ⟨w, hw_min, hfit_w, by omega⟩

/-- Corollary: `β_K(H) = min(κ + β_{K-1}(H), min_{nonpure w, w_off ≤ H} (w_u + β_{K-1}(H - w_off)))`.
Also handles initial target occupancy cleanly because `e_t` is nonpure when `u ≠ t`. -/
theorem beta_succ_isLeast (W : WeightedGraph V) (u t : V) (H : Config V) (hHu : H u = 0) (K : ℕ) :
    IsLeast
      {x : ℕ | ∃ w : Config V, IsMinDemand W t w ∧ ConfigLe (offSource u w) H ∧
        x = w u + beta W u t (configSub H (offSource u w)) K}
      (beta W u t H (K + 1)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hfit, heq⟩ := beta_succ_exists_min W u t H hHu K
    exact ⟨w, hw, hfit, heq.symm⟩
  · rintro x ⟨w, hw, hfit, rfl⟩
    exact beta_succ_le W u t H hHu K hw hfit

/-! ### Nonpure profile `α_j(H)`, exact envelope, and earliest permanent onset -/

/-- Set of achievable source costs for `j` nonpure minimal demands fitting inside `H`. -/
def nonpureCostSet (W : WeightedGraph V) (u t : V) (H : Config V) (j : ℕ) : Set ℕ :=
  {a : ℕ | ∃ ws : List (Config V),
    ws.length = j ∧
    (∀ w ∈ ws, IsNonpureForSource W u t w) ∧
    ConfigLe (offSource u (listConfigSum ws)) H ∧
    listConfigSum ws u = a}

/-- A count `j` is *profile-feasible* for `H` when `nonpureCostSet` is nonempty. -/
def ProfileFeasible (W : WeightedGraph V) (u t : V) (H : Config V) (j : ℕ) : Prop :=
  (nonpureCostSet W u t H j).Nonempty

theorem profileFeasible_zero (W : WeightedGraph V) (u t : V) (H : Config V) :
    ProfileFeasible W u t H 0 :=
  ⟨0, [], rfl, fun _ h => by simp at h, fun v => by simp [offSource], rfl⟩

theorem profileFeasible_le_mass (W : WeightedGraph V) (u t : V) (H : Config V) {j : ℕ}
    (hf : ProfileFeasible W u t H j) : j ≤ mass H := by
  obtain ⟨_, ws, hlen, hnp, hfit, _⟩ := hf
  have hmass_list : ∀ ls : List (Config V), (∀ w ∈ ls, IsNonpureForSource W u t w) →
      ls.length ≤ mass (offSource u (listConfigSum ls)) := by
    intro ls
    induction ls with
    | nil => intro _; simp [mass_zero]
    | cons w rest ih =>
      intro hall
      have h1 := nonpure_offSource_mass_pos W u t (hall w (by simp))
      have h2 := ih fun x hx => hall x (by simp [hx])
      have hadd : offSource u (listConfigSum (w :: rest)) =
          configAdd (offSource u w) (offSource u (listConfigSum rest)) := by
        funext v; by_cases hv : v = u <;> simp [offSource, hv, configAdd]
      rw [hadd, mass_add, List.length_cons]
      omega
  have h1 := hmass_list ws hnp
  have h2 := mass_le_of_configLe hfit
  omega

/-- Minimum source cost `α_j(H)` of `j` nonpure minimal demands fitting `H`. -/
noncomputable def alpha (W : WeightedGraph V) (u t : V) (H : Config V) (j : ℕ) : ℕ :=
  sInf (nonpureCostSet W u t H j)

theorem alpha_zero (W : WeightedGraph V) (u t : V) (H : Config V) :
    alpha W u t H 0 = 0 := by
  apply Nat.le_zero.mp
  exact Nat.sInf_le ⟨[], rfl, fun _ h => by simp at h, fun v => by simp [offSource], rfl⟩

theorem alpha_spec (W : WeightedGraph V) (u t : V) (H : Config V) {j : ℕ}
    (hf : ProfileFeasible W u t H j) :
    ∃ ws : List (Config V),
      ws.length = j ∧
      (∀ w ∈ ws, IsNonpureForSource W u t w) ∧
      ConfigLe (offSource u (listConfigSum ws)) H ∧
      listConfigSum ws u = alpha W u t H j :=
  Nat.sInf_mem hf

theorem alpha_le_mul (W : WeightedGraph V) (u t : V) (H : Config V) {j : ℕ}
    (hf : ProfileFeasible W u t H j) :
    alpha W u t H j ≤ j * (purePrice W t u - 1) := by
  obtain ⟨ws, hlen, hnp, _, hcost⟩ := alpha_spec W u t H hf
  have hbd : ∀ ls : List (Config V), (∀ w ∈ ls, IsNonpureForSource W u t w) →
      listConfigSum ls u ≤ ls.length * (purePrice W t u - 1) := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons w rest ih =>
      intro hall
      have h1 := nonpure_source_lt W u t (hall w (by simp))
      have h2 := ih fun x hx => hall x (by simp [hx])
      simp only [listConfigSum_cons, configAdd_apply, List.length_cons, Nat.succ_mul]
      omega
  have := hbd ws hnp
  rw [hlen, hcost] at this
  exact this

theorem alpha_le_sufficient (W : WeightedGraph V) (u t : V) (H : Config V) {j : ℕ}
    (hf : ProfileFeasible W u t H j) :
    alpha W u t H j ≤ (purePrice W t u - 1) * mass H := by
  have h1 := alpha_le_mul W u t H hf
  have h2 := profileFeasible_le_mass W u t H hf
  calc alpha W u t H j ≤ j * (purePrice W t u - 1) := h1
    _ ≤ mass H * (purePrice W t u - 1) := Nat.mul_le_mul_right _ h2
    _ = (purePrice W t u - 1) * mass H := Nat.mul_comm _ _

/-- Gain `g_j = κ * j - α_j(H)` (as an integer `ℤ`). -/
noncomputable def gain (W : WeightedGraph V) (u t : V) (H : Config V) (j : ℕ) : ℤ :=
  (purePrice W t u : ℤ) * (j : ℤ) - (alpha W u t H j : ℤ)

theorem gain_nonneg (W : WeightedGraph V) (u t : V) (H : Config V) {j : ℕ}
    (hf : ProfileFeasible W u t H j) : 0 ≤ gain W u t H j := by
  have h1 := alpha_le_mul W u t H hf
  have h2 : alpha W u t H j ≤ j * purePrice W t u :=
    Nat.le_trans h1 (Nat.mul_le_mul_left j (Nat.sub_le _ _))
  unfold gain
  have h2z : (alpha W u t H j : ℤ) ≤ (j : ℤ) * (purePrice W t u : ℤ) := by exact_mod_cast h2
  linarith

/-- Finite set of feasible profile indices `j ∈ {0, ..., |H|}`. -/
noncomputable def feasibleJs (W : WeightedGraph V) (u t : V) (H : Config V) : Finset ℕ :=
  (Finset.range (mass H + 1)).filter (ProfileFeasible W u t H)

theorem zero_mem_feasibleJs (W : WeightedGraph V) (u t : V) (H : Config V) :
    0 ∈ feasibleJs W u t H := by
  simp [feasibleJs, profileFeasible_zero]

theorem mem_feasibleJs_iff (W : WeightedGraph V) (u t : V) (H : Config V) (j : ℕ) :
    j ∈ feasibleJs W u t H ↔ ProfileFeasible W u t H j := by
  simp only [feasibleJs, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro hf; exact ⟨Nat.lt_succ_of_le (profileFeasible_le_mass W u t H hf), hf⟩

/-- Maximum eventual gain `G = max_{feasible j} g_j`. -/
noncomputable def maxGain (W : WeightedGraph V) (u t : V) (H : Config V) : ℤ :=
  (feasibleJs W u t H).sup' ⟨0, zero_mem_feasibleJs W u t H⟩ (gain W u t H)

/-- Exact quotient identity: `j + (p - α_j) / κ = ⌊(p + g_j) / κ⌋` for `p ≥ α_j`. -/
theorem env_term_eq (W : WeightedGraph V) (u t : V) (H : Config V) {j p : ℕ}
    (hp : alpha W u t H j ≤ p) :
    ((j + (p - alpha W u t H j) / purePrice W t u : ℕ) : ℤ) =
      ((p : ℤ) + gain W u t H j) / (purePrice W t u : ℤ) := by
  set κ := purePrice W t u
  have hκ : 0 < κ := purePrice_pos W t u
  have hκz : (0 : ℤ) < (κ : ℤ) := by exact_mod_cast hκ
  have heq : (p : ℤ) + gain W u t H j = ((p - alpha W u t H j : ℕ) : ℤ) + (κ : ℤ) * (j : ℤ) := by
    unfold gain
    have : (p - alpha W u t H j : ℕ) + alpha W u t H j = p := Nat.sub_add_cancel hp
    have hz : ((p - alpha W u t H j : ℕ) : ℤ) + (alpha W u t H j : ℤ) = (p : ℤ) := by
      exact_mod_cast this
    linarith
  rw [heq, Int.add_mul_ediv_left _ _ (ne_of_gt hκz)]
  have hdiv : ((p - alpha W u t H j : ℕ) : ℤ) / (κ : ℤ) =
      (((p - alpha W u t H j) / κ : ℕ) : ℤ) := (Int.natCast_div _ _).symm
  rw [hdiv]; push_cast; ring

/-- **Exact fixed-source envelope (Theorem 13):** for `H u = 0`,
`h(H + p e_u) = max_{feasible j, α_j ≤ p} (j + (p - α_j) / κ)`. -/
theorem harvest_source_envelope_isGreatest (W : WeightedGraph V) (u t : V) (H : Config V)
    (hHu : H u = 0) (p : ℕ) :
    IsGreatest
      {k : ℕ | ∃ j ∈ feasibleJs W u t H,
        alpha W u t H j ≤ p ∧ k = j + (p - alpha W u t H j) / purePrice W t u}
      (harvest W t (configAdd H (pureConfig u p))) := by
  set κ := purePrice W t u
  refine ⟨?_, ?_⟩
  · -- Attainment: decompose an optimal packing into `j` nonpure + `m` pure demands.
    obtain ⟨ws, hlen, hmin, hle⟩ :=
      (canReachK_iff_packing W t _ _).mp (harvest_canReachK W t (configAdd H (pureConfig u p)))
    let split : List (Config V) → ℕ × List (Config V) :=
      List.foldr (fun w acc => if w = pureSource W u t then (acc.1 + 1, acc.2)
                             else (acc.1, w :: acc.2)) (0, [])
    have hsplit_spec : ∀ ls : List (Config V), (∀ w ∈ ls, IsMinDemand W t w) →
        (split ls).1 + (split ls).2.length = ls.length ∧
        (∀ w ∈ (split ls).2, IsNonpureForSource W u t w) ∧
        ∀ v : V, (split ls).1 * pureSource W u t v + listConfigSum (split ls).2 v =
          listConfigSum ls v := by
      intro ls
      induction ls with
      | nil => intro _; simp [split]
      | cons w rest ih =>
        intro hall
        have ⟨h1, h2, h3⟩ := ih fun x hx => hall x (by simp [hx])
        have hstep : split (w :: rest) =
            if w = pureSource W u t then ((split rest).1 + 1, (split rest).2)
            else ((split rest).1, w :: (split rest).2) := rfl
        rw [hstep]
        by_cases hwp : w = pureSource W u t
        · rw [ite_eq_left hwp]
          refine ⟨by change (split rest).1 + 1 + (split rest).2.length = (w :: rest).length
                     rw [List.length_cons]; omega, h2, fun v => ?_⟩
          have hv := h3 v
          simp only [listConfigSum_cons, configAdd_apply, hwp]
          rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [ite_eq_right hwp]
          refine ⟨?_, ?_, fun v => ?_⟩
          · change (split rest).1 + (w :: (split rest).2).length = (w :: rest).length
            rw [List.length_cons, List.length_cons]; omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨hall x (by simp), hwp⟩
            · exact h2 x hx'
          · have hv := h3 v
            simp only [listConfigSum_cons, configAdd_apply]
            omega
    obtain ⟨hcnt, hnp, hsum_eq⟩ := hsplit_spec ws hmin
    set m := (split ws).1
    set nps := (split ws).2
    set j := nps.length
    have hfit_nps : ConfigLe (offSource u (listConfigSum nps)) H := fun v => by
      by_cases hvu : v = u
      · subst hvu; simp [offSource]
      · have hv := hsum_eq v
        have hle_v := hle v
        simp only [pureSource, pureConfig_ne _ hvu, Nat.mul_zero, Nat.zero_add,
          configAdd_apply, Nat.add_zero] at hv hle_v
        simp only [offSource, hvu, ite_false]; omega
    have hfeas : ProfileFeasible W u t H j := ⟨listConfigSum nps u, nps, rfl, hnp, hfit_nps, rfl⟩
    have hj_mem : j ∈ feasibleJs W u t H := (mem_feasibleJs_iff W u t H j).mpr hfeas
    have hα_le_cost : alpha W u t H j ≤ listConfigSum nps u :=
      Nat.sInf_le ⟨nps, rfl, hnp, hfit_nps, rfl⟩
    have hsrc_le : m * κ + listConfigSum nps u ≤ p := by
      have hv := hsum_eq u
      have hle_u := hle u
      simp only [pureSource, pureConfig_self, configAdd_apply, hHu, Nat.zero_add] at hv hle_u
      change m * κ + listConfigSum nps u ≤ p
      change m * κ + listConfigSum nps u = listConfigSum ws u at hv
      omega
    have hm_le : m ≤ (p - alpha W u t H j) / κ :=
      (Nat.le_div_iff_mul_le (purePrice_pos W t u)).mpr (by
        change m * κ ≤ p - alpha W u t H j; omega)
    have hα_le_p : alpha W u t H j ≤ p := by omega
    have hlow : j + (p - alpha W u t H j) / κ ≤ harvest W t (configAdd H (pureConfig u p)) := by
      obtain ⟨ws', hlen', hnp', hfit', hcost'⟩ := alpha_spec W u t H hfeas
      rw [le_harvest_iff]
      have h1 : CanReachK W (listConfigSum ws') t j :=
        (canReachK_iff_packing W t _ j).mpr ⟨ws', hlen', fun w hw => (hnp' w hw).1, configLe_refl _⟩
      have h2 : CanReachK W (pureConfig u (((p - alpha W u t H j) / κ) * κ)) t
          ((p - alpha W u t H j) / κ) := pureConfig_delivers_k W t u _
      refine canReachK_monotone W (canReachK_add W h1 h2) fun v => ?_
      dsimp only [configAdd]
      by_cases hvu : v = u
      · rw [hvu, hHu, Nat.zero_add, pureConfig_self, hcost', pureConfig_self]
        have := Nat.div_mul_le_self (p - alpha W u t H j) κ
        omega
      · simp only [pureConfig_ne _ hvu, Nat.add_zero]
        have := hfit' v; simp [offSource, hvu] at this; exact this
    refine ⟨j, hj_mem, hα_le_p, ?_⟩
    omega
  · -- Upper bound: every feasible `j` with `α_j ≤ p` gives an attainable packing.
    rintro k ⟨j, hj_mem, hα_le_p, rfl⟩
    have hf := (mem_feasibleJs_iff W u t H j).mp hj_mem
    obtain ⟨ws', hlen', hnp', hfit', hcost'⟩ := alpha_spec W u t H hf
    rw [le_harvest_iff]
    have h1 : CanReachK W (listConfigSum ws') t j :=
      (canReachK_iff_packing W t _ j).mpr ⟨ws', hlen', fun w hw => (hnp' w hw).1, configLe_refl _⟩
    have h2 : CanReachK W (pureConfig u (((p - alpha W u t H j) / κ) * κ)) t
        ((p - alpha W u t H j) / κ) := pureConfig_delivers_k W t u _
    refine canReachK_monotone W (canReachK_add W h1 h2) fun v => ?_
    dsimp only [configAdd]
    by_cases hvu : v = u
    · rw [hvu, hHu, Nat.zero_add, pureConfig_self, hcost', pureConfig_self]
      have := Nat.div_mul_le_self (p - alpha W u t H j) κ
      omega
    · simp only [pureConfig_ne _ hvu, Nat.add_zero]
      have := hfit' v; simp [offSource, hvu] at this; exact this

/-- Integer envelope equality: `h(H + p e_u) = ⌊(p + G) / κ⌋` once `p ≥ u_{p mod κ}`. -/
noncomputable def residueThreshold (W : WeightedGraph V) (u t : V) (H : Config V)
    (r : Fin (purePrice W t u)) : ℕ :=
  sInf {a : ℕ | ∃ j ∈ feasibleJs W u t H,
    ((r.val : ℤ) + gain W u t H j) / (purePrice W t u : ℤ) =
    ((r.val : ℤ) + maxGain W u t H) / (purePrice W t u : ℤ) ∧
    alpha W u t H j = a}

theorem residueThreshold_spec (W : WeightedGraph V) (u t : V) (H : Config V)
    (r : Fin (purePrice W t u)) :
    ∃ j ∈ feasibleJs W u t H,
      ((r.val : ℤ) + gain W u t H j) / (purePrice W t u : ℤ) =
      ((r.val : ℤ) + maxGain W u t H) / (purePrice W t u : ℤ) ∧
      alpha W u t H j = residueThreshold W u t H r := by
  obtain ⟨jstar, hj_mem, hj_max⟩ :=
    Finset.exists_mem_eq_sup' ⟨0, zero_mem_feasibleJs W u t H⟩ (gain W u t H)
  have hne : {a : ℕ | ∃ j ∈ feasibleJs W u t H,
      ((r.val : ℤ) + gain W u t H j) / (purePrice W t u : ℤ) =
      ((r.val : ℤ) + maxGain W u t H) / (purePrice W t u : ℤ) ∧
      alpha W u t H j = a}.Nonempty :=
    ⟨alpha W u t H jstar, jstar, hj_mem, by rw [show maxGain W u t H = gain W u t H jstar from hj_max], rfl⟩
  exact Nat.sInf_mem hne

/-- Upper bound `h(H + p e_u) ≤ ⌊(p + G) / κ⌋` for ALL `p ≥ 0`. -/
theorem harvest_source_le_maxGain (W : WeightedGraph V) (u t : V) (H : Config V)
    (hHu : H u = 0) (p : ℕ) :
    (harvest W t (configAdd H (pureConfig u p)) : ℤ) ≤
      ((p : ℤ) + maxGain W u t H) / (purePrice W t u : ℤ) := by
  obtain ⟨j, hj_mem, hα_le, heq⟩ := (harvest_source_envelope_isGreatest W u t H hHu p).1
  rw [heq, env_term_eq W u t H hα_le]
  have hgle : gain W u t H j ≤ maxGain W u t H :=
    Finset.le_sup' (gain W u t H) hj_mem
  have hκz : (0 : ℤ) < (purePrice W t u : ℤ) := by exact_mod_cast purePrice_pos W t u
  exact Int.ediv_le_ediv hκz (by linarith)

/-- Exact characterization of when `h(H + p e_u)` achieves the asymptotic line `⌊(p + G) / κ⌋`:
if and only if `p ≥ u_{p mod κ}`. -/
theorem harvest_source_eq_maxGain_iff (W : WeightedGraph V) (u t : V) (H : Config V)
    (hHu : H u = 0) (p : ℕ) :
    (harvest W t (configAdd H (pureConfig u p)) : ℤ) =
      ((p : ℤ) + maxGain W u t H) / (purePrice W t u : ℤ) ↔
    residueThreshold W u t H ⟨p % purePrice W t u, Nat.mod_lt _ (purePrice_pos W t u)⟩ ≤ p := by
  set κ := purePrice W t u
  have hκ : 0 < κ := purePrice_pos W t u
  have hκz : (0 : ℤ) < (κ : ℤ) := by exact_mod_cast hκ
  set r : Fin κ := ⟨p % κ, Nat.mod_lt _ hκ⟩
  have hp_eq : (p : ℤ) = (r.val : ℤ) + (κ : ℤ) * ((p / κ : ℕ) : ℤ) := by
    have := Nat.mod_add_div p κ
    exact_mod_cast this.symm
  have hshift : ∀ g : ℤ, ((p : ℤ) + g) / (κ : ℤ) =
      ((r.val : ℤ) + g) / (κ : ℤ) + ((p / κ : ℕ) : ℤ) := by
    intro g
    rw [show (p : ℤ) + g = ((r.val : ℤ) + g) + (κ : ℤ) * ((p / κ : ℕ) : ℤ) by linarith,
        Int.add_mul_ediv_left _ _ (ne_of_gt hκz)]
  constructor
  · intro heq
    obtain ⟨j, hj_mem, hα_le, hj_eq⟩ := (harvest_source_envelope_isGreatest W u t H hHu p).1
    rw [hj_eq, env_term_eq W u t H hα_le] at heq
    rw [hshift, hshift] at heq
    have hdiv_r : ((r.val : ℤ) + gain W u t H j) / (κ : ℤ) =
        ((r.val : ℤ) + maxGain W u t H) / (κ : ℤ) := by omega
    have hu_le : residueThreshold W u t H r ≤ alpha W u t H j :=
      Nat.sInf_le ⟨j, hj_mem, hdiv_r, rfl⟩
    exact Nat.le_trans hu_le hα_le
  · intro hu_le
    obtain ⟨j, hj_mem, hdiv_r, hα_eq⟩ := residueThreshold_spec W u t H r
    have hα_le : alpha W u t H j ≤ p := hα_eq ▸ hu_le
    have hge : j + (p - alpha W u t H j) / κ ≤ harvest W t (configAdd H (pureConfig u p)) :=
      (harvest_source_envelope_isGreatest W u t H hHu p).2 ⟨j, hj_mem, hα_le, rfl⟩
    have hgez : ((p : ℤ) + maxGain W u t H) / (κ : ℤ) ≤
        (harvest W t (configAdd H (pureConfig u p)) : ℤ) := by
      rw [hshift, ← hdiv_r, ← hshift, ← env_term_eq W u t H hα_le]
      exact_mod_cast hge
    exact le_antisymm (harvest_source_le_maxGain W u t H hHu p) hgez

/-- **Sufficient onset (Theorem 13):** for `p ≥ (κ - 1) |H|`,
`h(H + (p + κ) e_u) = h(H + p e_u) + 1`. -/
theorem harvest_source_period_sufficient (W : WeightedGraph V) (u t : V) (H : Config V)
    (hHu : H u = 0) {p : ℕ} (hp : (purePrice W t u - 1) * mass H ≤ p) :
    harvest W t (configAdd H (pureConfig u (p + purePrice W t u))) =
      harvest W t (configAdd H (pureConfig u p)) + 1 := by
  set κ := purePrice W t u
  have hκz : (0 : ℤ) < (κ : ℤ) := by exact_mod_cast purePrice_pos W t u
  have hsat : ∀ q : ℕ, (κ - 1) * mass H ≤ q →
      (harvest W t (configAdd H (pureConfig u q)) : ℤ) =
      ((q : ℤ) + maxGain W u t H) / (κ : ℤ) := by
    intro q hq
    rw [harvest_source_eq_maxGain_iff W u t H hHu q]
    set r : Fin κ := ⟨q % κ, Nat.mod_lt _ (purePrice_pos W t u)⟩
    obtain ⟨j, hj_mem, _, hα_eq⟩ := residueThreshold_spec W u t H r
    rw [← hα_eq]
    exact Nat.le_trans (alpha_le_sufficient W u t H ((mem_feasibleJs_iff W u t H j).mp hj_mem)) hq
  have h1 := hsat p hp
  have h2 := hsat (p + κ) (by omega)
  have heq : ((p + κ : ℕ) : ℤ) + maxGain W u t H = ((p : ℤ) + maxGain W u t H) + (κ : ℤ) * 1 := by
    push_cast; ring
  rw [heq, Int.add_mul_ediv_left _ _ (ne_of_gt hκz)] at h2
  have hz : (harvest W t (configAdd H (pureConfig u (p + κ))) : ℤ) =
      (harvest W t (configAdd H (pureConfig u p)) : ℤ) + 1 := by linarith
  exact_mod_cast hz

/-- **Exact earliest permanent translation onset (Theorem 13):**
`1 + max({-1} ∪ {p ≥ 0 : p < u_{p mod κ}})`, written cleanly as a natural number
via the finite box `[0, (κ - 1)|H|]`. -/
noncomputable def exactOnset (W : WeightedGraph V) (u t : V) (H : Config V) : ℕ :=
  let deficients : Finset ℕ :=
    (Finset.range ((purePrice W t u - 1) * mass H + 1)).filter fun p =>
      p < residueThreshold W u t H ⟨p % purePrice W t u, Nat.mod_lt _ (purePrice_pos W t u)⟩
  if hne : deficients.Nonempty then deficients.max' hne + 1 else 0

/-- Equivalently in `ℤ`: `exactOnset` equals `1 + max ({-1} ∪ {p ≥ 0 : p < u_{p mod κ}})`. -/
theorem exactOnset_isLeast (W : WeightedGraph V) (u t : V) (H : Config V) (hHu : H u = 0) :
    IsLeast
      {P : ℕ | ∀ p ≥ P,
        harvest W t (configAdd H (pureConfig u (p + purePrice W t u))) =
          harvest W t (configAdd H (pureConfig u p)) + 1}
      (exactOnset W u t H) := by
  set κ := purePrice W t u
  have hκ : 0 < κ := purePrice_pos W t u
  have hκz : (0 : ℤ) < (κ : ℤ) := by exact_mod_cast hκ
  let deficients : Finset ℕ :=
    (Finset.range ((κ - 1) * mass H + 1)).filter fun p =>
      p < residueThreshold W u t H ⟨p % κ, Nat.mod_lt _ hκ⟩
  have hdef_all : ∀ p : ℕ,
      p < residueThreshold W u t H ⟨p % κ, Nat.mod_lt _ hκ⟩ ↔ p ∈ deficients := by
    intro p
    simp only [deficients, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hlt
      refine ⟨?_, hlt⟩
      obtain ⟨j, hj_mem, _, hα_eq⟩ := residueThreshold_spec W u t H ⟨p % κ, Nat.mod_lt _ hκ⟩
      have hα_bd := alpha_le_sufficient W u t H ((mem_feasibleJs_iff W u t H j).mp hj_mem)
      rw [hα_eq] at hα_bd
      exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hlt) hα_bd)
    · exact And.right
  have hsat_of_ge : ∀ p ≥ exactOnset W u t H,
      (harvest W t (configAdd H (pureConfig u p)) : ℤ) =
        ((p : ℤ) + maxGain W u t H) / (κ : ℤ) := by
    intro p hp
    rw [harvest_source_eq_maxGain_iff W u t H hHu p]
    by_contra hlt
    push Not at hlt
    have hmem : p ∈ deficients := (hdef_all p).mp hlt
    have hne : deficients.Nonempty := ⟨p, hmem⟩
    have hle := Finset.le_max' deficients p hmem
    unfold exactOnset at hp
    change (if hne' : deficients.Nonempty then deficients.max' hne' + 1 else 0) ≤ p at hp
    rw [dite_eq_left hne] at hp
    omega
  refine ⟨?_, ?_⟩
  · intro p hp
    have h1 := hsat_of_ge p hp
    have h2 := hsat_of_ge (p + κ) (by omega)
    have heq : ((p + κ : ℕ) : ℤ) + maxGain W u t H = ((p : ℤ) + maxGain W u t H) + (κ : ℤ) * 1 := by
      push_cast; ring
    rw [heq, Int.add_mul_ediv_left _ _ (ne_of_gt hκz)] at h2
    have hz : (harvest W t (configAdd H (pureConfig u (p + κ))) : ℤ) =
        (harvest W t (configAdd H (pureConfig u p)) : ℤ) + 1 := by linarith
    exact_mod_cast hz
  · intro P hP
    by_contra hlt
    push Not at hlt
    unfold exactOnset at hlt
    change P < (if hne : deficients.Nonempty then deficients.max' hne + 1 else 0) at hlt
    by_cases hne : deficients.Nonempty
    · rw [dite_eq_left hne] at hlt
      set p0 := deficients.max' hne
      have hp0_mem : p0 ∈ deficients := Finset.max'_mem deficients hne
      have hp0_def : p0 < residueThreshold W u t H ⟨p0 % κ, Nat.mod_lt _ hκ⟩ :=
        (hdef_all p0).mpr hp0_mem
      have hnot_eq : (harvest W t (configAdd H (pureConfig u p0)) : ℤ) ≠
          ((p0 : ℤ) + maxGain W u t H) / (κ : ℤ) := by
        intro heq
        have hge_rt := (harvest_source_eq_maxGain_iff W u t H hHu p0).mp heq
        exact Nat.not_lt_of_ge hge_rt hp0_def
      have hlt_p0 : (harvest W t (configAdd H (pureConfig u p0)) : ℤ) <
          ((p0 : ℤ) + maxGain W u t H) / (κ : ℤ) :=
        lt_of_le_of_ne (harvest_source_le_maxGain W u t H hHu p0) hnot_eq
      have hsat_next : (harvest W t (configAdd H (pureConfig u (p0 + κ))) : ℤ) =
          (((p0 + κ : ℕ) : ℤ) + maxGain W u t H) / (κ : ℤ) := by
        have hge : exactOnset W u t H ≤ p0 + κ := by
          unfold exactOnset
          change (if hne' : deficients.Nonempty then deficients.max' hne' + 1 else 0) ≤ p0 + κ
          rw [dite_eq_left hne]; omega
        exact hsat_of_ge (p0 + κ) hge
      have hstep := hP p0 (by omega)
      have heq : ((p0 + κ : ℕ) : ℤ) + maxGain W u t H =
          ((p0 : ℤ) + maxGain W u t H) + (κ : ℤ) * 1 := by push_cast; ring
      rw [heq, Int.add_mul_ediv_left _ _ (ne_of_gt hκz)] at hsat_next
      have hstep_z : (harvest W t (configAdd H (pureConfig u (p0 + κ))) : ℤ) =
          (harvest W t (configAdd H (pureConfig u p0)) : ℤ) + 1 := by exact_mod_cast hstep
      linarith
    · rw [dite_eq_right hne] at hlt; omega

/-- Threshold inversion formula (Theorem 13):
`β_K(H) = min_{0 ≤ j ≤ min(|H|, K), feasible j} (α_j + κ (K - j))`. -/
theorem beta_eq_profile_min (W : WeightedGraph V) (u t : V) (H : Config V)
    (hHu : H u = 0) (K : ℕ) :
    IsLeast
      {p : ℕ | ∃ j ∈ feasibleJs W u t H, j ≤ K ∧
        p = alpha W u t H j + (K - j) * purePrice W t u}
      (beta W u t H K) := by
  set κ := purePrice W t u
  have hκ : 0 < κ := purePrice_pos W t u
  refine ⟨?_, ?_⟩
  · have hK : K ≤ harvest W t (configAdd H (pureConfig u (beta W u t H K))) :=
      (beta_le_iff W u t H K _).mp (Nat.le_refl _)
    obtain ⟨j, hj_mem, hα_le, hj_eq⟩ :=
      (harvest_source_envelope_isGreatest W u t H hHu (beta W u t H K)).1
    by_cases hjk : j ≤ K
    · refine ⟨j, hj_mem, hjk, ?_⟩
      have hdiv : K - j ≤ (beta W u t H K - alpha W u t H j) / purePrice W t u := by omega
      have hmul : (K - j) * κ ≤ beta W u t H K - alpha W u t H j :=
        (Nat.le_div_iff_mul_le hκ).mp hdiv
      have hge : alpha W u t H j + (K - j) * κ ≤ beta W u t H K := by omega
      have hle : beta W u t H K ≤ alpha W u t H j + (K - j) * κ := by
        rw [beta_le_iff]
        have h1 : j + (alpha W u t H j + (K - j) * κ - alpha W u t H j) / κ ≤
            harvest W t (configAdd H (pureConfig u (alpha W u t H j + (K - j) * κ))) :=
          (harvest_source_envelope_isGreatest W u t H hHu _).2
            ⟨j, hj_mem, Nat.le_add_right _ _, rfl⟩
        rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hκ] at h1
        omega
      exact Nat.le_antisymm hle hge
    · -- Case `j > K`: take a subset of size `K` from the `α_j` witness to get a feasible `j' = K`.
      have hf := (mem_feasibleJs_iff W u t H j).mp hj_mem
      obtain ⟨ws, hlen, hnp, hfit, hcost⟩ := alpha_spec W u t H hf
      let wsK := ws.take K
      have hlenK : wsK.length = K := List.length_take_of_le (by omega)
      have hnpK : ∀ w ∈ wsK, IsNonpureForSource W u t w := fun w hw => hnp w (List.mem_of_mem_take hw)
      have hle_ws : ConfigLe (listConfigSum wsK) (listConfigSum ws) := fun v => by
        have hsp : wsK ++ ws.drop K = ws := List.take_append_drop K ws
        rw [← hsp, listConfigSum_append, configAdd_apply]
        exact Nat.le_add_right _ _
      have hfitK : ConfigLe (offSource u (listConfigSum wsK)) H := fun v => by
        by_cases hvu : v = u
        · subst hvu; simp [offSource]
        · have h1 := hle_ws v; have h2 := hfit v
          simp only [offSource, hvu, ite_false] at h2 ⊢; omega
      have hfeasK : K ∈ feasibleJs W u t H :=
        (mem_feasibleJs_iff W u t H K).mpr ⟨listConfigSum wsK u, wsK, hlenK, hnpK, hfitK, rfl⟩
      have hαK_le : alpha W u t H K ≤ beta W u t H K := by
        have h1 : alpha W u t H K ≤ listConfigSum wsK u :=
          Nat.sInf_le ⟨wsK, hlenK, hnpK, hfitK, rfl⟩
        have h2 := hle_ws u
        omega
      have hle_beta : beta W u t H K ≤ alpha W u t H K := by
        rw [beta_le_iff]
        have h1 : K + (alpha W u t H K - alpha W u t H K) / κ ≤
            harvest W t (configAdd H (pureConfig u (alpha W u t H K))) :=
          (harvest_source_envelope_isGreatest W u t H hHu (alpha W u t H K)).2
            ⟨K, hfeasK, Nat.le_refl _, rfl⟩
        simp only [Nat.sub_self, Nat.zero_div, Nat.add_zero] at h1
        exact h1
      exact ⟨K, hfeasK, Nat.le_refl K, by simp [Nat.le_antisymm hle_beta hαK_le]⟩
  · rintro p ⟨j, hj_mem, hjk, rfl⟩
    rw [beta_le_iff]
    have h1 := (harvest_source_envelope_isGreatest W u t H hHu
      (alpha W u t H j + (K - j) * κ)).2 ⟨j, hj_mem, Nat.le_add_right _ _, rfl⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hκ] at h1
    omega

/-! ### Explicit counterexample refuting onset-0 (`C_4` with `H = (0, 1, 0, 1)`) -/

/-- The 4-cycle `C_4` (`0 - 1 - 2 - 3 - 0`) with target `0` and source `2` has
`κ = 4`, helper stock `H = (0, 1, 0, 1)` (`B = 2`), exact harvests `h(H) = 0`
and `h(H + 4 e_2) = 2 ≠ 0 + 1`, refuting onset-0. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

theorem c4Graph_connected : c4Graph.Connected := by
  have hto0 : ∀ x : Fin 4, c4Graph.Reachable x 0 := by
    rintro ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact .refl _
    · exact SimpleGraph.Adj.reachable (show c4Graph.Adj 1 0 by simp [c4Graph])
    · exact (SimpleGraph.Adj.reachable (show c4Graph.Adj 2 1 by simp [c4Graph])).trans
        (SimpleGraph.Adj.reachable (show c4Graph.Adj 1 0 by simp [c4Graph]))
    · exact SimpleGraph.Adj.reachable (show c4Graph.Adj 3 0 by simp [c4Graph])
  haveI : Nonempty (Fin 4) := ⟨0⟩
  exact ⟨fun u v => (hto0 u).trans (hto0 v).symm⟩

theorem c4_onset_zero_counterexample :
    let W := ordinaryGraph c4Graph c4Graph_connected
    let H : Config (Fin 4) := fun i => if i = 1 ∨ i = 3 then 1 else 0
    purePrice W 0 2 = 4 ∧
    harvest W 0 H = 0 ∧
    harvest W 0 (configAdd H (pureConfig 2 4)) = 2 ∧
    harvest W 0 (configAdd H (pureConfig 2 (0 + purePrice W 0 2))) ≠ harvest W 0 H + 1 := by
  set W := ordinaryGraph c4Graph c4Graph_connected
  set H : Config (Fin 4) := fun i => if i = 1 ∨ i = 3 then 1 else 0
  have hκ : purePrice W 0 2 = 4 := by
    rw [purePrice_ordinary]
    have hle : c4Graph.dist 2 0 ≤ 2 := by
      let p : c4Graph.Walk 2 0 :=
        .cons (v := 1) (by simp [c4Graph]) (.cons (by simp [c4Graph]) .nil)
      exact (SimpleGraph.dist_le p).trans (by decide)
    have hne0 : c4Graph.dist 2 0 ≠ 0 := fun h => by
      have := c4Graph_connected.dist_eq_zero_iff.mp h; exact absurd this (by decide)
    have hne1 : c4Graph.dist 2 0 ≠ 1 := fun h => by
      have := SimpleGraph.dist_eq_one_iff_adj.mp h; simp [c4Graph] at this
    have : c4Graph.dist 2 0 = 2 := by omega
    simp [this]
  have h0 : harvest W 0 H = 0 := by
    apply Nat.le_zero.mp
    obtain ⟨D, sD, hD⟩ := harvest_canReachK W 0 H
    cases sD with
    | refl => simpa [H] using hD
    | step hstep _ =>
      cases hstep with
      | move u v _ adj stock =>
        change 2 ≤ H u at stock
        match u with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [H] at stock
  have h2 : harvest W 0 (configAdd H (pureConfig 2 4)) = 2 := by
    apply Nat.le_antisymm
    · have hpot := harvest_potential_le W 0 (configAdd H (pureConfig 2 4))
      have hd1 : purePrice W 0 1 = 2 := by
        rw [purePrice_ordinary, SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [c4Graph])]; norm_num
      have hd3 : purePrice W 0 3 = 2 := by
        rw [purePrice_ordinary, SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [c4Graph])]; norm_num
      have huniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      have hQ : priceProd W 0 = 16 := by
        unfold priceProd
        rw [huniv4]
        simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.prod_singleton]
        rw [purePrice_self, hd1, hκ, hd3]
        rfl
      have hsum : potential W 0 (configAdd H (pureConfig 2 4)) = 32 := by
        unfold potential potWeight
        rw [hQ, huniv4]
        simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
          Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.sum_singleton]
        have hv0 : configAdd H (pureConfig 2 4) 0 = 0 := by simp [H, configAdd, pureConfig]
        have hv1 : configAdd H (pureConfig 2 4) 1 = 1 := by simp [H, configAdd, pureConfig]
        have hv2 : configAdd H (pureConfig 2 4) 2 = 4 := by simp [H, configAdd, pureConfig]
        have hv3 : configAdd H (pureConfig 2 4) 3 = 1 := by simp [H, configAdd, pureConfig]
        rw [hv0, hv1, hv2, hv3, purePrice_self, hd1, hκ, hd3]
        rfl
      rw [hQ, hsum] at hpot
      omega
    · rw [le_harvest_iff]
      have hadj21 : W.G.Adj 2 1 := by simp [W, ordinaryGraph, c4Graph]
      have hadj23 : W.G.Adj 2 3 := by simp [W, ordinaryGraph, c4Graph]
      have hadj10 : W.G.Adj 1 0 := by simp [W, ordinaryGraph, c4Graph]
      have hadj30 : W.G.Adj 3 0 := by simp [W, ordinaryGraph, c4Graph]
      have s1 : PebblingStep W (configAdd H (pureConfig 2 4))
          (stepUpdate 2 (configAdd H (pureConfig 2 4)) 2 1) :=
        PebblingStep.move 2 1 _ hadj21 (by change 2 ≤ H 2 + 4; simp [H])
      let C1 := stepUpdate 2 (configAdd H (pureConfig 2 4)) 2 1
      have s2 : PebblingStep W C1 (stepUpdate 2 C1 2 3) :=
        PebblingStep.move 2 3 C1 hadj23 (by change 2 ≤ C1 2; simp [C1, stepUpdate, H, configAdd, pureConfig])
      let C2 := stepUpdate 2 C1 2 3
      have s3 : PebblingStep W C2 (stepUpdate 2 C2 1 0) :=
        PebblingStep.move 1 0 C2 hadj10 (by change 2 ≤ C2 1; simp [C2, C1, stepUpdate, H, configAdd, pureConfig])
      let C3 := stepUpdate 2 C2 1 0
      have s4 : PebblingStep W C3 (stepUpdate 2 C3 3 0) :=
        PebblingStep.move 3 0 C3 hadj30 (by change 2 ≤ C3 3; simp [C3, C2, C1, stepUpdate, H, configAdd, pureConfig])
      exact ⟨stepUpdate 2 C3 3 0,
        Steps.step s1 (Steps.step s2 (Steps.step s3 (Steps.step s4 (Steps.refl _)))),
        by simp [C3, C2, C1, stepUpdate, H, configAdd, pureConfig]⟩
  exact ⟨hκ, h0, h2, by rw [hκ, Nat.zero_add, h2, h0]; omega⟩

end PaperX3
