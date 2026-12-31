import PaperD2.LibraryBounds
import Mathlib.Data.Finset.Max

/-! Sink-avoiding minimal-demand packing, exact maximum delivery `h_t`,
initial target-occupancy linearity, mass quotient bounds, and threshold caching. -/

namespace PaperD2

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A single move avoids firing the sink `t` when `t`'s stock does not decrease. -/
def StepAvoidsSink (G : SimpleGraph V) (t : V) {C D : Config V}
    (_h : PebblingStep G C D) : Prop := C t ≤ D t

theorem stepAvoidsSink_move_iff (G : SimpleGraph V) (t u v : V)
    (C D : Config V) (adj : G.Adj u v) (stock : 2 ≤ C u)
    (source : D u = C u - 2) (target : D v = C v + 1)
    (other : ∀ w, w ≠ u → w ≠ v → D w = C w) :
    StepAvoidsSink G t (PebblingStep.move u v C D adj stock source target other) ↔ u ≠ t := by
  constructor
  · intro h hut; subst u; change C t ≤ D t at h; rw [source] at h; omega
  · intro hu
    change C t ≤ D t
    by_cases hv : v = t
    · subst v; rw [target]; omega
    · rw [other t (Ne.symm hu) (Ne.symm hv)]

/-- Legal traces whose individual moves never fire the target `t`. -/
inductive SinkSteps (G : SimpleGraph V) (t : V) : Config V → Config V → Prop where
  | refl (C : Config V) : SinkSteps G t C C
  | step {C D E : Config V} (first : PebblingStep G C D)
      (avoids : StepAvoidsSink G t first) (rest : SinkSteps G t D E) :
      SinkSteps G t C E

theorem SinkSteps.toSteps (G : SimpleGraph V) (t : V) {C D : Config V}
    (h : SinkSteps G t C D) : Steps G C D := by
  induction h with
  | refl => exact Steps.refl _
  | step first _ _ ih => exact Steps.step first ih

theorem SinkSteps.trans (G : SimpleGraph V) (t : V) {A B C : Config V}
    (h : SinkSteps G t A B) (j : SinkSteps G t B C) : SinkSteps G t A C := by
  induction h with
  | refl => exact j
  | step first avoids _ ih => exact SinkSteps.step first avoids (ih j)

private theorem step_add_reserve_avoids (G : SimpleGraph V) (t : V)
    {A B R : Config V} (h : PebblingStep G A B) (ha : StepAvoidsSink G t h) :
    StepAvoidsSink G t (step_add_reserve G (B := R) h) := by
  change A t ≤ B t at ha
  change configAdd A R t ≤ configAdd B R t
  exact Nat.add_le_add_right ha (R t)

theorem SinkSteps.add_reserve (G : SimpleGraph V) (t : V)
    {A A' R : Config V} (h : SinkSteps G t A A') :
    SinkSteps G t (configAdd A R) (configAdd A' R) := by
  induction h with
  | refl => exact SinkSteps.refl _
  | step first avoids _ ih =>
      exact SinkSteps.step (step_add_reserve G first)
        (step_add_reserve_avoids G t first avoids) ih

theorem SinkSteps.add_reserve_left (G : SimpleGraph V) (t : V)
    (R A A' : Config V) (h : SinkSteps G t A A') :
    SinkSteps G t (configAdd R A) (configAdd R A') := by
  have hsum := SinkSteps.add_reserve G t (R := R) h
  have hs : configAdd R A = configAdd A R := by funext v; simp [configAdd, Nat.add_comm]
  have he : configAdd A' R = configAdd R A' := by funext v; simp [configAdd, Nat.add_comm]
  rw [hs, ← he]
  exact hsum

/-- Truncating any delivery trace from an unoccupied target at the first arrival
produces a legal sink-avoiding trace delivering exactly one pebble. -/
theorem exists_sinkSteps_first_hit (G : SimpleGraph V) (t : V)
    {C D : Config V} (h : Steps G C D) (hC : C t = 0) (hD : 1 ≤ D t) :
    ∃ E, SinkSteps G t C E ∧ E t = 1 := by
  revert hC hD
  induction h with
  | refl C => intro hC hD; simp [hC] at hD
  | @step C D E first _ ih =>
      intro hC hE
      cases first with
      | @move u v C D adj stock source target other =>
        have hu : u ≠ t := by intro hut; subst u; rw [hC] at stock; omega
        by_cases hv : v = t
        · subst v
          refine ⟨D, SinkSteps.step (PebblingStep.move u t C D adj stock source target other)
              (by change C t ≤ D t; rw [target, hC]; omega) (SinkSteps.refl D), ?_⟩
          rw [target, hC]
        · have hD0 : D t = 0 := by rw [other t hu.symm (Ne.symm hv), hC]
          obtain ⟨F, hprefix, hhit⟩ := ih hD0 hE
          have havoids : StepAvoidsSink G t (PebblingStep.move u v C D adj stock source target other) := by
            change C t ≤ D t; rw [other t hu.symm (Ne.symm hv), hC]
          exact ⟨F, SinkSteps.step (PebblingStep.move u v C D adj stock source target other)
            havoids hprefix, hhit⟩

/-- Every minimal one-pebble demand has a sink-avoiding delivery witness. -/
theorem minimalDemand_has_sink_witness (G : SimpleGraph V) (t : V) (w : Config V)
    (hminimal : IsMinimalDemand G t w) :
    ∃ D, SinkSteps G t w D ∧ 1 ≤ D t := by
  by_cases hpos : 0 < w t
  · rw [minimalDemand_eq_unit_of_pos G t w hminimal hpos]
    exact ⟨unitDemand t, SinkSteps.refl _, by simp [unitDemand]⟩
  · obtain ⟨D, hsteps, hdelivered⟩ := hminimal.1
    obtain ⟨E, hsafe, hhit⟩ := exists_sinkSteps_first_hit G t hsteps
      (Nat.eq_zero_of_not_pos hpos) hdelivered
    exact ⟨E, hsafe, by omega⟩

/-- A minimal one-pebble sink schedule whose trace never fires the sink `t`. -/
structure SinkMinimalSchedule (G : SimpleGraph V) (t : V) where
  initial : Config V
  finish : Config V
  trace : SinkSteps G t initial finish
  delivered : 1 ≤ finish t
  minimal : IsMinimalDemand G t initial

noncomputable def safeScheduleOfDemand (G : SimpleGraph V) (t : V)
    (w : Config V) (hmin : IsMinimalDemand G t w) : SinkMinimalSchedule G t :=
  let proof := minimalDemand_has_sink_witness G t w hmin
  ⟨w, Classical.choose proof, (Classical.choose_spec proof).1,
    (Classical.choose_spec proof).2, hmin⟩

/-- Packing of at least `k` sink-avoiding minimal one-pebble demands fitting inside `C`. -/
def HasSinkDemandPacking (G : SimpleGraph V) (t : V) (C : Config V) (k : ℕ) : Prop :=
  ∃ ws : List (SinkMinimalSchedule G t),
    ConfigLe (sumStocks (ws.map SinkMinimalSchedule.initial)) C ∧ k ≤ ws.length

private theorem sumStocks_map_at (xs : List (SinkMinimalSchedule G t)) (v : V) :
    sumStocks (xs.map SinkMinimalSchedule.initial) v =
      (xs.map fun w => w.initial v).sum := by
  induction xs with
  | nil => simp [sumStocks]
  | cons w rest ih =>
      change w.initial v + sumStocks (rest.map SinkMinimalSchedule.initial) v =
        w.initial v + (rest.map fun w => w.initial v).sum
      rw [ih]

private theorem sinkSchedule_filter_resource_le (G : SimpleGraph V) (t : V)
    (ws : List (SinkMinimalSchedule G t)) (p : SinkMinimalSchedule G t → Prop)
    [DecidablePred p] :
    ConfigLe (sumStocks ((ws.filter p).map SinkMinimalSchedule.initial))
      (sumStocks (ws.map SinkMinimalSchedule.initial)) := by
  intro v
  rw [sumStocks_map_at, sumStocks_map_at]
  induction ws with
  | nil => simp
  | cons w rest ih =>
      by_cases hp : p w
      · simpa [hp] using Nat.add_le_add_left ih (w.initial v)
      · simpa [hp] using le_trans ih (Nat.le_add_left _ _)

private theorem sinkSchedule_filter_one_le_resource (G : SimpleGraph V) (t : V)
    (ws : List (SinkMinimalSchedule G t)) :
    (ws.filter fun w => w.initial t = 1).length ≤
      sumStocks (ws.map SinkMinimalSchedule.initial) t := by
  rw [sumStocks_map_at]
  induction ws with
  | nil => simp
  | cons w rest ih =>
      by_cases h : w.initial t = 1
      · simp [h]; omega
      · have hzero : w.initial t = 0 := by
          rcases minimalDemand_target_coord G t w.initial w.minimal with hz | hone
          · exact hz
          · exact False.elim (h hone)
        simp [hzero]; omega

private theorem sinkSchedule_filter_lengths (G : SimpleGraph V) (t : V)
    (ws : List (SinkMinimalSchedule G t)) :
    (ws.filter fun w => w.initial t = 0).length +
      (ws.filter fun w => w.initial t = 1).length = ws.length := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
      rcases minimalDemand_target_coord G t w.initial w.minimal with hz | hone
      · simp [hz]; omega
      · simp [hone]; omega

private theorem sumStocks_replicate_unit (t : V) (q : ℕ) :
    sumStocks (List.replicate q (unitDemand t)) = fun v => q * unitDemand t v := by
  induction q with
  | zero => funext v; simp [sumStocks]
  | succ q ih =>
      funext v; simp [List.replicate_succ, sumStocks, configAdd, ih, Nat.succ_mul, Nat.add_comm]

private noncomputable def identitySinkSchedule (G : SimpleGraph V) (t : V) :
    SinkMinimalSchedule G t :=
  safeScheduleOfDemand G t (unitDemand t) (unitDemand_is_minimal G t)

private theorem sinkSchedules_compose (G : SimpleGraph V) (t : V)
    (ws : List (SinkMinimalSchedule G t)) :
    ∃ D, SinkSteps G t (sumStocks (ws.map SinkMinimalSchedule.initial)) D ∧
      ws.length ≤ D t := by
  induction ws with
  | nil => exact ⟨sumStocks [], SinkSteps.refl _, by simp [sumStocks]⟩
  | cons w rest ih =>
      obtain ⟨Drest, hrest, hlen⟩ := ih
      let restStock := sumStocks (rest.map SinkMinimalSchedule.initial)
      have hfirst := SinkSteps.add_reserve G t w.trace (R := restStock)
      have hsecond := SinkSteps.add_reserve_left G t w.finish _ _ hrest
      refine ⟨configAdd w.finish Drest, SinkSteps.trans G t hfirst hsecond, ?_⟩
      change Nat.succ rest.length ≤ w.finish t + Drest t
      have := w.delivered; omega

theorem sinkDemandPacking_has_sinkSteps (G : SimpleGraph V) (t : V)
    (C : Config V) (k : ℕ) (hpack : HasSinkDemandPacking G t C k) :
    ∃ D, SinkSteps G t C D ∧ k ≤ D t := by
  obtain ⟨ws, hresources, hk⟩ := hpack
  obtain ⟨D, hrun, hout⟩ := sinkSchedules_compose G t ws
  let reserve : Config V := fun v => C v - sumStocks (ws.map SinkMinimalSchedule.initial) v
  have hadd : configAdd (sumStocks (ws.map SinkMinimalSchedule.initial)) reserve = C := by
    funext v
    change sumStocks (ws.map SinkMinimalSchedule.initial) v +
      (C v - sumStocks (ws.map SinkMinimalSchedule.initial) v) = C v
    have := hresources v; omega
  have hlift := SinkSteps.add_reserve G t (R := reserve) hrun
  rw [hadd] at hlift
  exact ⟨configAdd D reserve, hlift, le_trans hk (le_trans hout (Nat.le_add_right _ _))⟩

private theorem scheduleFilter_resource_le (G : SimpleGraph V) (t : V)
    (ws : List (MinimalTargetSchedule G)) :
    ConfigLe (scheduleResource G (ws.filter fun w => w.target = t))
      (scheduleResource G ws) := by
  intro v
  have happly (xs : List (MinimalTargetSchedule G)) :
      scheduleResource G xs v = (xs.map fun w => w.initial v).sum := by
    induction xs with
    | nil => simp [scheduleResource, sumStocks]
    | cons w rest ih =>
        change w.initial v + scheduleResource G rest v =
          w.initial v + (rest.map fun w => w.initial v).sum
        rw [ih]
  rw [happly, happly]
  induction ws with
  | nil => simp
  | cons w rest ih =>
      by_cases h : w.target = t
      · simpa [h] using Nat.add_le_add_left ih (w.initial v)
      · simpa [h] using le_trans ih (Nat.le_add_left _ _)

private theorem scheduleFilter_length (G : SimpleGraph V) (t : V)
    (ws : List (MinimalTargetSchedule G)) :
    (ws.filter fun w => w.target = t).length = scheduleOutput G ws t := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
      by_cases h : w.target = t
      · simp [scheduleOutput, targetCount, h, ih, Nat.add_comm]
      · simp [scheduleOutput, targetCount, h, Ne.symm h, ih]

private noncomputable def sinkDemandListOfSchedules (G : SimpleGraph V) (t : V)
    (ws : List (MinimalTargetSchedule G)) :
    List {d : Config V // IsMinimalDemand G t d} :=
  ((ws.filter fun w => w.target = t).attach).map fun w =>
    ⟨w.val.initial, by
      have heq : w.val.target = t := by simpa using (List.mem_filter.mp w.property).2
      simpa [heq] using w.val.minimal⟩

/-- Delivering `k` pebbles to `t` is equivalent to packing `k` sink-avoiding
componentwise-minimal one-pebble demands inside `C`. -/
theorem canReachK_iff_sinkDemandPacking (G : SimpleGraph V) (t : V)
    (C : Config V) (k : ℕ) :
    CanReachK G C t k ↔ HasSinkDemandPacking G t C k := by
  constructor
  · intro hreach
    obtain ⟨D, hsteps, hstock⟩ := hreach
    let requested : Config V := fun v => if v = t then k else 0
    have hout : ConfigLe requested D := by
      intro v
      by_cases hv : v = t
      · subst v; simpa [requested] using hstock
      · simp [requested, hv]
    obtain ⟨ws, hresources, houtputs⟩ :=
      multioutput_allocation_necessity G C requested ⟨D, hsteps, hout⟩
    let ds := sinkDemandListOfSchedules G t ws
    have hdsList : ds.map Subtype.val =
        (ws.filter fun w => w.target = t).map MinimalTargetSchedule.initial := by
      simp [ds, sinkDemandListOfSchedules, Function.comp_def]
    have hdsResource : ConfigLe (sumStocks (ds.map Subtype.val)) C := by
      intro v; rw [hdsList]
      exact le_trans (scheduleFilter_resource_le G t ws v) (hresources v)
    have hcount : k ≤ ds.length := by
      have hlen : ds.length = scheduleOutput G ws t := by
        simp [ds, sinkDemandListOfSchedules, scheduleFilter_length]
      rw [hlen]; simpa [requested] using houtputs t
    refine ⟨ds.map (fun d => safeScheduleOfDemand G t d.val d.property), ?_, ?_⟩
    · intro v
      have hinit : (ds.map fun d => safeScheduleOfDemand G t d.val d.property).map
          SinkMinimalSchedule.initial = ds.map Subtype.val := by
        simp [safeScheduleOfDemand]
      rw [hinit]; exact hdsResource v
    · simpa using hcount
  · rintro ⟨ws, hresources, hk⟩
    obtain ⟨D, hsafe, hlen⟩ := sinkDemandPacking_has_sinkSteps G t C k ⟨ws, hresources, hk⟩
    exact ⟨D, hsafe.toSteps G t, hlen⟩

private theorem canReachK_le_mass (G : SimpleGraph V) (C : Config V) (t : V) (k : ℕ)
    (h : CanReachK G C t k) : k ≤ mass C := by
  obtain ⟨D, hsteps, hstock⟩ := h
  obtain ⟨_, hm⟩ := mass_steps_exact G hsteps
  have hcoord : D t ≤ mass D :=
    Finset.single_le_sum (fun v _ => Nat.zero_le (D v)) (Finset.mem_univ t)
  omega

/-- Finite set of all attainable delivery counts at `t` from `C`. -/
noncomputable def deliveryAmounts (G : SimpleGraph V) (t : V) (C : Config V) : Finset ℕ := by
  classical
  exact (Finset.range (mass C + 1)).filter fun k => CanReachK G C t k

private theorem deliveryAmounts_nonempty (G : SimpleGraph V) (t : V) (C : Config V) :
    (deliveryAmounts G t C).Nonempty := by
  classical
  exact ⟨0, Finset.mem_filter.mpr ⟨by simp, canReachK_zero G C t⟩⟩

/-- Exact maximum number of pebbles deliverable to `t` from `C`. -/
noncomputable def h_t (G : SimpleGraph V) (t : V) (C : Config V) : ℕ :=
  (deliveryAmounts G t C).max' (deliveryAmounts_nonempty G t C)

theorem h_t_canReachK (G : SimpleGraph V) (t : V) (C : Config V) :
    CanReachK G C t (h_t G t C) := by
  classical
  exact (Finset.mem_filter.mp
    (Finset.max'_mem (deliveryAmounts G t C) (deliveryAmounts_nonempty G t C))).2

theorem canReachK_le_h_t (G : SimpleGraph V) (t : V) (C : Config V) (k : ℕ)
    (h : CanReachK G C t k) : k ≤ h_t G t C := by
  classical
  have hbound := canReachK_le_mass G C t k h
  exact Finset.le_max' _ _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hbound), h⟩)

/-- Mass quotient lower bound on maximum delivery from a universal exact-mass theorem. -/
theorem h_t_ge_mass_div_of_universalAtMass (G : SimpleGraph V) (t : V)
    (N : ℕ) (huniv : UniversalAtMass G t N) (C : Config V) :
    mass C / N ≤ h_t G t C := by
  apply canReachK_le_h_t
  apply canReachK_of_universalAtMass_mul G t N (mass C / N) huniv C
  simpa [Nat.mul_comm] using Nat.div_mul_le_self (mass C) N

/-- Add `q` pebbles directly at the target vertex `t`. -/
def addSinkStock (C : Config V) (t : V) (q : ℕ) : Config V :=
  fun v => C v + q * unitDemand t v

private theorem identityScheduleList_initials (G : SimpleGraph V) (t : V) (q : ℕ) :
    (List.replicate q (identitySinkSchedule G t)).map SinkMinimalSchedule.initial =
      List.replicate q (unitDemand t) := by
  simp [identitySinkSchedule, safeScheduleOfDemand]

private theorem zeroSinkSchedule_resource (G : SimpleGraph V) (t : V)
    (ws : List (SinkMinimalSchedule G t)) :
    sumStocks ((ws.filter fun w => w.initial t = 0).map SinkMinimalSchedule.initial) t = 0 := by
  rw [sumStocks_map_at]
  have hzero : ∀ xs : List (SinkMinimalSchedule G t),
      (∀ w ∈ xs, w.initial t = 0) → (xs.map fun w => w.initial t).sum = 0 := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons w rest ih =>
        intro hall
        simp [hall w (List.Mem.head rest), ih (fun z hz => hall z (List.Mem.tail w hz))]
  exact hzero _ (fun w hw => by simpa using (List.mem_filter.mp hw).2)

/-- Exact linearity of maximum delivery under initial target occupancy:
adding `q` pebbles at `t` increases `h_t` by exactly `q`. -/
theorem h_t_add_sinkStock (G : SimpleGraph V) (t : V) (C : Config V) (q : ℕ) :
    h_t G t (addSinkStock C t q) = h_t G t C + q := by
  apply le_antisymm
  · obtain ⟨ws, hresources, hlen⟩ :=
      (canReachK_iff_sinkDemandPacking G t (addSinkStock C t q)
        (h_t G t (addSinkStock C t q))).mp (h_t_canReachK G t (addSinkStock C t q))
    let ws0 := ws.filter fun w => w.initial t = 0
    let ws1 := ws.filter fun w => w.initial t = 1
    let ids := List.replicate (C t) (identitySinkSchedule G t)
    have hzeroResources : ConfigLe (sumStocks (ws0.map SinkMinimalSchedule.initial)) C := by
      intro v
      by_cases hv : v = t
      · subst v; rw [zeroSinkSchedule_resource]; exact Nat.zero_le _
      · have hle := le_trans (sinkSchedule_filter_resource_le G t ws
          (fun w => w.initial t = 0) v) (hresources v)
        simpa [addSinkStock, unitDemand, hv] using hle
    have hzeroPacking : HasSinkDemandPacking G t C (ws0.length + C t) := by
      refine ⟨ws0 ++ ids, ?_, by simp [ids]⟩
      intro v
      rw [List.map_append, sumStocks_append, identityScheduleList_initials, sumStocks_replicate_unit]
      by_cases hv : v = t
      · subst v
        change sumStocks (ws0.map SinkMinimalSchedule.initial) t + C t * unitDemand t t ≤ C t
        rw [zeroSinkSchedule_resource]; simp [unitDemand]
      · change sumStocks (ws0.map SinkMinimalSchedule.initial) v + C t * unitDemand t v ≤ C v
        simp [unitDemand, hv]; exact hzeroResources v
    have hzeroLe : ws0.length + C t ≤ h_t G t C :=
      canReachK_le_h_t G t C _ ((canReachK_iff_sinkDemandPacking G t C _).mpr hzeroPacking)
    have honeLe : ws1.length ≤ C t + q := by
      have := le_trans (sinkSchedule_filter_one_le_resource G t ws) (hresources t)
      simpa [addSinkStock, unitDemand] using this
    have hsplit : ws0.length + ws1.length = ws.length := sinkSchedule_filter_lengths G t ws
    omega
  · obtain ⟨ws, hresources, hlen⟩ :=
      (canReachK_iff_sinkDemandPacking G t C (h_t G t C)).mp (h_t_canReachK G t C)
    have hpack : HasSinkDemandPacking G t (addSinkStock C t q) (h_t G t C + q) := by
      refine ⟨ws ++ List.replicate q (identitySinkSchedule G t), ?_, by simp; omega⟩
      intro v
      rw [List.map_append, sumStocks_append, identityScheduleList_initials, sumStocks_replicate_unit]
      exact Nat.add_le_add_right (hresources v) (q * unitDemand t v)
    exact canReachK_le_h_t G t (addSinkStock C t q) _
      ((canReachK_iff_sinkDemandPacking G t (addSinkStock C t q) _).mpr hpack)

/-- Capped threshold query `min K (h_t G t C)`. -/
noncomputable def cappedDelivery (G : SimpleGraph V) (t : V) (C : Config V) (K : ℕ) : ℕ :=
  min K (h_t G t C)

theorem cappedDelivery_unsaturated_exact (G : SimpleGraph V) (t : V)
    (C : Config V) (K z : ℕ) (hz : cappedDelivery G t C K = z) (hzK : z < K) :
    h_t G t C = z := by
  unfold cappedDelivery at hz; rw [Nat.min_def] at hz; split at hz <;> omega

theorem cappedDelivery_saturated_lower (G : SimpleGraph V) (t : V)
    (C : Config V) (K : ℕ) (hz : cappedDelivery G t C K = K) :
    K ≤ h_t G t C := by
  unfold cappedDelivery at hz; rw [Nat.min_def] at hz; split at hz <;> omega

theorem cappedDelivery_reuse_from_saturation (G : SimpleGraph V) (t : V)
    (C : Config V) (Ksmall Klarge : ℕ) (hsmall : Ksmall ≤ Klarge)
    (hsaturated : cappedDelivery G t C Klarge = Klarge) :
    cappedDelivery G t C Ksmall = Ksmall := by
  have hlarge := cappedDelivery_saturated_lower G t C Klarge hsaturated
  unfold cappedDelivery
  exact Nat.min_eq_left (le_trans hsmall hlarge)

/-- Certified lower/upper interval enclosing `h_t G t C`. -/
structure HtInterval (G : SimpleGraph V) (t : V) (C : Config V) where
  lower : ℕ
  upper : ℕ
  lower_sound : lower ≤ h_t G t C
  upper_sound : h_t G t C ≤ upper

theorem cappedDelivery_interval (G : SimpleGraph V) (t : V) (C : Config V)
    (K : ℕ) (I : HtInterval G t C) :
    min K I.lower ≤ cappedDelivery G t C K ∧
      cappedDelivery G t C K ≤ min K I.upper := by
  unfold cappedDelivery
  have hlo := I.lower_sound
  have hhi := I.upper_sound
  exact ⟨by omega, by omega⟩

theorem cappedDelivery_interval_exact (G : SimpleGraph V) (t : V)
    (C : Config V) (K value : ℕ) (I : HtInterval G t C)
    (hlower : min K I.lower = value) (hupper : min K I.upper = value) :
    cappedDelivery G t C K = value := by
  obtain ⟨hlo, hhi⟩ := cappedDelivery_interval G t C K I
  rw [hlower] at hlo; rw [hupper] at hhi
  exact Nat.le_antisymm hhi hlo

end PaperD2
