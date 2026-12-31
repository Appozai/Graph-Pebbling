import PaperY3.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Schedule Interface Calculus

Componentwise least enabling stock `D_P` (prefix-deficit formula), signed net change
`Δ_P`, exact composition law, associativity, backward-demand equivalence (comparison
with backward pullback), one-sided safe replacement, observational equivalence iff
interface equality, and repeated-arc batch formulas.
-/

set_option linter.unusedSectionVars false

namespace PaperY3

universe u
variable {V : Type u} [DecidableEq V]

/-- Maximum clipped prefix deficit at vertex `v` over all prefixes of `P`
(including the empty prefix `n = 0` and the full prefix `n = P.length`). -/
def prefixNeed (P : List (V × V)) (v : V) : ℕ :=
  (Finset.univ : Finset (Fin (P.length + 1))).sup
    (fun n => Int.toNat (-(scheduleDelta (P.take n.val) v)))

/-- The componentwise least enabling stock `D_P` of a schedule `P`. -/
def prefixRequirement (P : List (V × V)) : Config V :=
  fun v => prefixNeed P v

/-- Least initial stock executing `P` and leaving at least terminal vector `d`. -/
def leastTraceRequirement (P : List (V × V)) (d : Config V) : Config V :=
  fun v => max (prefixNeed P v) (Int.toNat ((d v : ℤ) - scheduleDelta P v))

theorem clipped_prefix_iff (x : ℤ) (c : ℕ) :
    Int.toNat (-x) ≤ c ↔ 0 ≤ (c : ℤ) + x := by
  omega

theorem prefixNeed_le_iff (P : List (V × V)) (v : V) (c : ℕ) :
    prefixNeed P v ≤ c ↔
      ∀ n, n ≤ P.length → 0 ≤ (c : ℤ) + scheduleDelta (P.take n) v := by
  unfold prefixNeed
  constructor
  · intro hs n hn
    let i : Fin (P.length + 1) := ⟨n, by omega⟩
    have hi : i ∈ (Finset.univ : Finset (Fin (P.length + 1))) := Finset.mem_univ _
    have hle := Finset.le_sup
      (f := fun j : Fin (P.length + 1) => Int.toNat (-(scheduleDelta (P.take j.val) v))) hi
    exact (clipped_prefix_iff _ _).mp (Nat.le_trans hle hs)
  · intro h
    apply Finset.sup_le
    intro i _
    exact (clipped_prefix_iff _ _).mpr (h i.val (by omega))

theorem prefixRequirement_le_iff (P : List (V × V)) (C : Config V) :
    ConfigLe (prefixRequirement P) C ↔
      ∀ n, n ≤ P.length → ∀ w, 0 ≤ (C w : ℤ) + scheduleDelta (P.take n) w := by
  constructor
  · intro h n hn w
    exact (prefixNeed_le_iff P w (C w)).mp (h w) n hn
  · intro h w
    exact (prefixNeed_le_iff P w (C w)).mpr fun n hn => h n hn w

/-- Exact enabling characterization: an edge-valid schedule `P` executes legally on `C`
if and only if `C ≥ D_P` coordinatewise. -/
theorem execMoves_some_iff_prefixRequirement (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (C : Config V) (edges : AcceptedEdges G P) :
    (∃ D, execMoves G C P = some D) ↔ ConfigLe (prefixRequirement P) C := by
  rw [execMoves_some_iff_prefix_nonnegative G C P edges, prefixRequirement_le_iff]

/-- Exact input-output characterization for an edge-valid schedule. -/
theorem execMoves_eq_some_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (C D : Config V) (edges : AcceptedEdges G P) :
    execMoves G C P = some D ↔
      ConfigLe (prefixRequirement P) C ∧ ∀ v, (D v : ℤ) = (C v : ℤ) + scheduleDelta P v := by
  constructor
  · intro h
    exact ⟨(execMoves_some_iff_prefixRequirement G P C edges).mp ⟨D, h⟩,
      execMoves_inventory G C D P h⟩
  · rintro ⟨hle, hinv⟩
    obtain ⟨E, hE⟩ := (execMoves_some_iff_prefixRequirement G P C edges).mpr hle
    have hED : E = D := funext fun v => by
      have h1 := execMoves_inventory G C E P hE v
      have h2 := hinv v
      omega
    rwa [← hED]

/-- Terminal lower-bound characterization: `P` executes on `C` and ends above `d`
if and only if `C ≥ max(D_P, (d - Δ_P)_+)`. -/
theorem programSucceeds_iff_leastTraceRequirement (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (C d : Config V) (edges : AcceptedEdges G P) :
    ProgramSucceeds G C P d ↔ ConfigLe (leastTraceRequirement P d) C := by
  constructor
  · rintro ⟨D, hD, hdD⟩ v
    have ⟨hle, hinv⟩ := (execMoves_eq_some_iff G P C D edges).mp hD
    have h1 : prefixNeed P v ≤ C v := hle v
    have h2 : Int.toNat ((d v : ℤ) - scheduleDelta P v) ≤ C v := by
      have hd_v := hdD v
      have hi_v := hinv v
      omega
    exact Nat.max_le.mpr ⟨h1, h2⟩
  · intro h
    have hpre : ConfigLe (prefixRequirement P) C := fun v =>
      Nat.le_trans (Nat.le_max_left _ _) (h v)
    obtain ⟨D, hD⟩ := (execMoves_some_iff_prefixRequirement G P C edges).mpr hpre
    refine ⟨D, hD, fun v => ?_⟩
    have hinv := execMoves_inventory G C D P hD v
    have h2 : Int.toNat ((d v : ℤ) - scheduleDelta P v) ≤ C v :=
      Nat.le_trans (Nat.le_max_right _ _) (h v)
    omega

/-- The least enabling stock `D_P` itself legally executes `P`. -/
theorem prefixRequirement_self_executes (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (edges : AcceptedEdges G P) :
    ∃ D, execMoves G (prefixRequirement P) P = some D :=
  (execMoves_some_iff_prefixRequirement G P _ edges).mpr (configLe_refl _)

theorem prefixRequirement_unique_minimal (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (b : Config V) (edges : AcceptedEdges G P)
    (hb : ∃ D, execMoves G b P = some D)
    (hmin : ∀ C, (∃ D, execMoves G C P = some D) → ConfigLe b C) :
    b = prefixRequirement P :=
  configLe_antisymm
    (hmin _ (prefixRequirement_self_executes G P edges))
    ((execMoves_some_iff_prefixRequirement G P b edges).mp hb)

/-- Bound on prefix requirement: every coordinate of `D_P` is at most `2 * P.length`. -/
theorem prefixNeed_le_two_length (P : List (V × V)) (v : V) :
    prefixNeed P v ≤ 2 * P.length := by
  rw [prefixNeed_le_iff]
  intro n hn
  have h := neg_two_length_le_scheduleDelta (P.take n) v
  have hlen : (P.take n).length ≤ P.length := by rw [List.length_take]; exact Nat.min_le_right _ _
  omega

/-- Unused vertices have zero prefix requirement. -/
theorem prefixNeed_eq_zero_of_unused {P : List (V × V)} {v : V}
    (h : ∀ e ∈ P, v ≠ e.1 ∧ v ≠ e.2) : prefixNeed P v = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [prefixNeed_le_iff]
  intro n _
  have hsub : ∀ e ∈ P.take n, v ≠ e.1 ∧ v ≠ e.2 :=
    fun e he => h e (List.mem_of_mem_take he)
  rw [scheduleDelta_eq_zero_of_unused hsub]
  omega

/-- For an edge-valid schedule, the total mass of `D_P` is at most `2 * P.length`. -/
theorem mass_prefixRequirement_le_two_length [Fintype V] {G : SimpleGraph V}
    (P : List (V × V)) (edges : AcceptedEdges G P) :
    mass (prefixRequirement P) ≤ 2 * P.length := by
  induction P with
  | nil =>
      have hz : prefixRequirement ([] : List (V × V)) = zeroConfig := by
        funext v
        apply prefixNeed_eq_zero_of_unused
        intro _ h; cases h
      rw [hz, mass_zero]
      omega
  | cons e rest ih =>
      obtain ⟨hadj, hrest⟩ := acceptedEdges_cons.mp edges
      have hbound : ∀ v, prefixNeed (e :: rest) v ≤
          prefixNeed rest v + (if v = e.1 then 2 else 0) := by
        intro v
        rw [prefixNeed_le_iff]
        intro n hn
        cases n with
        | zero => simp; omega
        | succ m =>
            have hm : m ≤ rest.length := by simpa using hn
            have hrest_pre := (prefixNeed_le_iff rest v (prefixNeed rest v)).mp
              (Nat.le_refl _) m hm
            have hmove : moveDelta e v + ((if v = e.1 then 2 else 0 : ℕ) : ℤ) ≥ 0 := by
              unfold moveDelta
              split_ifs <;> omega
            simp only [List.take_succ_cons, scheduleDelta_cons]
            push_cast at hmove ⊢
            omega
      have hsum : mass (prefixRequirement (e :: rest)) ≤
          mass (prefixRequirement rest) + ∑ v : V, (if v = e.1 then 2 else 0) := by
        calc
          mass (prefixRequirement (e :: rest))
              ≤ ∑ v : V, (prefixNeed rest v + if v = e.1 then 2 else 0) :=
                Finset.sum_le_sum fun v _ => hbound v
          _ = mass (prefixRequirement rest) + ∑ v : V, (if v = e.1 then 2 else 0) :=
                Finset.sum_add_distrib
      have hite : (∑ v : V, if v = e.1 then 2 else 0) = 2 := by simp
      have ih' := ih hrest
      simp only [List.length_cons]
      omega

/-- A schedule interface stores its least enabling stock `demand` and signed net change `net`. -/
@[ext]
structure ScheduleInterface (V : Type u) where
  demand : Config V
  net : V → ℤ

instance [Fintype V] : DecidableEq (ScheduleInterface V) :=
  fun I J =>
    if h : I.demand = J.demand ∧ I.net = J.net then
      isTrue (ScheduleInterface.ext h.1 h.2)
    else
      isFalse (fun heq => h ⟨congrArg ScheduleInterface.demand heq,
        congrArg ScheduleInterface.net heq⟩)

/-- Exact composition of two schedule interfaces:
`(D_{PQ}, Δ_{PQ}) = (max(D_P, (D_Q - Δ_P)_+), Δ_P + Δ_Q)`. -/
def composeInterface (I J : ScheduleInterface V) : ScheduleInterface V :=
  ⟨fun v => max (I.demand v) (Int.toNat ((J.demand v : ℤ) - I.net v)),
   fun v => I.net v + J.net v⟩

/-- The interface of a concrete directed move list `P`. -/
def scheduleInterface (P : List (V × V)) : ScheduleInterface V :=
  ⟨prefixRequirement P, scheduleDelta P⟩

@[simp]
theorem scheduleInterface_nil :
    scheduleInterface ([] : List (V × V)) = ⟨zeroConfig, fun _ => 0⟩ := by
  ext v
  · exact prefixNeed_eq_zero_of_unused fun _ h => by cases h
  · rfl

/-- Exact composition law for concatenated edge-valid schedules. -/
theorem scheduleInterface_append (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : List (V × V)) (edgesP : AcceptedEdges G P) (edgesQ : AcceptedEdges G Q) :
    scheduleInterface (P ++ Q) =
      composeInterface (scheduleInterface P) (scheduleInterface Q) := by
  ext v
  · change prefixNeed (P ++ Q) v =
      max (prefixNeed P v) (Int.toNat ((prefixNeed Q v : ℤ) - scheduleDelta P v))
    apply Nat.le_antisymm
    · have hle : ConfigLe (prefixRequirement (P ++ Q))
          (fun w => max (prefixNeed P w) (Int.toNat ((prefixNeed Q w : ℤ) - scheduleDelta P w))) := by
        rw [← execMoves_some_iff_prefixRequirement G (P ++ Q) _ (acceptedEdges_append edgesP edgesQ)]
        set C := fun w => max (prefixNeed P w) (Int.toNat ((prefixNeed Q w : ℤ) - scheduleDelta P w))
        have hP : ConfigLe (prefixRequirement P) C := fun w => Nat.le_max_left _ _
        obtain ⟨D, hD⟩ := (execMoves_some_iff_prefixRequirement G P C edgesP).mpr hP
        have hQ : ConfigLe (prefixRequirement Q) D := fun w => by
          have hinv := execMoves_inventory G C D P hD w
          have hmax : Int.toNat ((prefixNeed Q w : ℤ) - scheduleDelta P w) ≤ C w :=
            Nat.le_max_right _ _
          change prefixNeed Q w ≤ D w
          omega
        obtain ⟨E, hE⟩ := (execMoves_some_iff_prefixRequirement G Q D edgesQ).mpr hQ
        refine ⟨E, ?_⟩
        rw [execMoves_append, hD]; exact hE
      exact hle v
    · obtain ⟨E, hE⟩ := prefixRequirement_self_executes G (P ++ Q) (acceptedEdges_append edgesP edgesQ)
      rw [execMoves_append] at hE
      cases hP : execMoves G (prefixRequirement (P ++ Q)) P with
      | none => simp [hP] at hE
      | some D =>
          simp only [hP] at hE
          have h1 : prefixNeed P v ≤ prefixNeed (P ++ Q) v :=
            (execMoves_some_iff_prefixRequirement G P _ edgesP).mp ⟨D, hP⟩ v
          have hQ : prefixNeed Q v ≤ D v :=
            (execMoves_some_iff_prefixRequirement G Q D edgesQ).mp ⟨E, hE⟩ v
          have hinv := execMoves_inventory G (prefixRequirement (P ++ Q)) D P hP v
          have h2 : Int.toNat ((prefixNeed Q v : ℤ) - scheduleDelta P v) ≤ prefixNeed (P ++ Q) v := by
            change prefixNeed Q v ≤ D v at hQ
            change (D v : ℤ) = (prefixNeed (P ++ Q) v : ℤ) + scheduleDelta P v at hinv
            omega
          exact Nat.max_le.mpr ⟨h1, h2⟩
  · exact scheduleDelta_append P Q v

theorem composeInterface_identity_left (I : ScheduleInterface V) :
    composeInterface ⟨zeroConfig, fun _ => 0⟩ I = I := by
  ext v
  · simp [composeInterface, zeroConfig]
  · simp [composeInterface]

/-- A schedule interface is *valid* (mass-nonincreasing and nonnegative on its own output)
when executing from `demand` leaves nonnegative stock everywhere and does not increase mass. -/
def ValidInterface [Fintype V] (I : ScheduleInterface V) : Prop :=
  (∀ v, 0 ≤ (I.demand v : ℤ) + I.net v) ∧ ∑ v : V, I.net v ≤ 0

theorem scheduleInterface_valid [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (edges : AcceptedEdges G P) :
    ValidInterface (scheduleInterface P) := by
  constructor
  · intro v
    obtain ⟨D, hD⟩ := prefixRequirement_self_executes G P edges
    have hinv := execMoves_inventory G (prefixRequirement P) D P hD v
    change 0 ≤ (prefixRequirement P v : ℤ) + scheduleDelta P v
    omega
  · change ∑ v : V, scheduleDelta P v ≤ 0
    rw [sum_scheduleDelta edges]
    omega

theorem composeInterface_valid [Fintype V] {I J : ScheduleInterface V}
    (hI : ValidInterface I) (hJ : ValidInterface J) :
    ValidInterface (composeInterface I J) := by
  constructor
  · intro v
    have h1 := hI.1 v
    have h2 := hJ.1 v
    dsimp only [composeInterface]
    omega
  · change ∑ v : V, (I.net v + J.net v) ≤ 0
    rw [Finset.sum_add_distrib]
    exact add_nonpos hI.2 hJ.2

theorem composeInterface_id_right_of_valid [Fintype V] {I : ScheduleInterface V}
    (hI : ValidInterface I) :
    composeInterface I ⟨zeroConfig, fun _ => 0⟩ = I := by
  ext v
  · have hv := hI.1 v
    change max (I.demand v) (Int.toNat ((0 : ℤ) - I.net v)) = I.demand v
    omega
  · simp [composeInterface]

/-- Associativity of interface composition on all edge-valid schedules. -/
theorem scheduleInterface_associative (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q R : List (V × V)) (hP : AcceptedEdges G P) (hQ : AcceptedEdges G Q)
    (hR : AcceptedEdges G R) :
    composeInterface (composeInterface (scheduleInterface P) (scheduleInterface Q))
        (scheduleInterface R) =
      composeInterface (scheduleInterface P)
        (composeInterface (scheduleInterface Q) (scheduleInterface R)) := by
  have hL :
      composeInterface (composeInterface (scheduleInterface P) (scheduleInterface Q))
          (scheduleInterface R) = scheduleInterface ((P ++ Q) ++ R) := by
    rw [← scheduleInterface_append G P Q hP hQ]
    rw [← scheduleInterface_append G (P ++ Q) R (acceptedEdges_append hP hQ) hR]
  have hRi :
      composeInterface (scheduleInterface P)
          (composeInterface (scheduleInterface Q) (scheduleInterface R)) =
        scheduleInterface (P ++ (Q ++ R)) := by
    rw [← scheduleInterface_append G Q R hQ hR]
    rw [← scheduleInterface_append G P (Q ++ R) hP (acceptedEdges_append hQ hR)]
  rw [hL, hRi, List.append_assoc]

/-- One-sided safe replacement: if `D_P ≤ D_Q` and `Δ_Q ≤ Δ_P`, then `P` safely replaces `Q`
for every terminal lower bound `b`. -/
theorem safe_schedule_replacement (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : List (V × V)) (C b : Config V)
    (edgesP : AcceptedEdges G P) (edgesQ : AcceptedEdges G Q)
    (demandLE : ConfigLe (prefixRequirement P) (prefixRequirement Q))
    (netGE : ∀ v, scheduleDelta Q v ≤ scheduleDelta P v)
    (successQ : ProgramSucceeds G C Q b) :
    ProgramSucceeds G C P b := by
  obtain ⟨DQ, hQ, hbQ⟩ := successQ
  have hQen := (execMoves_some_iff_prefixRequirement G Q C edgesQ).mp ⟨DQ, hQ⟩
  have hPen := configLe_trans demandLE hQen
  obtain ⟨DP, hP⟩ := (execMoves_some_iff_prefixRequirement G P C edgesP).mpr hPen
  refine ⟨DP, hP, fun v => ?_⟩
  have hinvP := execMoves_inventory G C DP P hP v
  have hinvQ := execMoves_inventory G C DQ Q hQ v
  have hle := netGE v
  have hb := hbQ v
  omega

/-- Observational equivalence of two schedules across all initial stocks. -/
def ScheduleObservationallyEquivalent (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : List (V × V)) : Prop :=
  (∀ C, (∃ D, execMoves G C P = some D) ↔ (∃ D, execMoves G C Q = some D)) ∧
  (∀ C DP DQ, execMoves G C P = some DP → execMoves G C Q = some DQ → DP = DQ)

/-- Two edge-valid schedules have identical enabled domains and final outputs on every
initial stock if and only if their interfaces `(D, Δ)` coincide. -/
theorem observational_equivalence_iff_interface_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : List (V × V)) (edgesP : AcceptedEdges G P) (edgesQ : AcceptedEdges G Q) :
    ScheduleObservationallyEquivalent G P Q ↔
      scheduleInterface P = scheduleInterface Q := by
  constructor
  · intro hobs
    ext v
    · apply Nat.le_antisymm
      · obtain ⟨DP, hP⟩ := (hobs.1 (prefixRequirement Q)).mpr
          (prefixRequirement_self_executes G Q edgesQ)
        exact (execMoves_some_iff_prefixRequirement G P _ edgesP).mp ⟨DP, hP⟩ v
      · obtain ⟨DQ, hQ⟩ := (hobs.1 (prefixRequirement P)).mp
          (prefixRequirement_self_executes G P edgesP)
        exact (execMoves_some_iff_prefixRequirement G Q _ edgesQ).mp ⟨DQ, hQ⟩ v
    · let C : Config V := fun w => max (prefixNeed P w) (prefixNeed Q w)
      obtain ⟨DP, hP⟩ := (execMoves_some_iff_prefixRequirement G P C edgesP).mpr
        (fun w => Nat.le_max_left _ _)
      obtain ⟨DQ, hQ⟩ := (execMoves_some_iff_prefixRequirement G Q C edgesQ).mpr
        (fun w => Nat.le_max_right _ _)
      have heqv := congrFun (hobs.2 C DP DQ hP hQ) v
      have hinvP := execMoves_inventory G C DP P hP v
      have hinvQ := execMoves_inventory G C DQ Q hQ v
      change scheduleDelta P v = scheduleDelta Q v
      omega
  · intro heq
    have hD : prefixRequirement P = prefixRequirement Q :=
      congrArg ScheduleInterface.demand heq
    have hΔ : scheduleDelta P = scheduleDelta Q :=
      congrArg ScheduleInterface.net heq
    constructor
    · intro C
      rw [execMoves_some_iff_prefixRequirement G P C edgesP,
          execMoves_some_iff_prefixRequirement G Q C edgesQ, hD]
    · intro C DP DQ hP hQ
      funext v
      have h1 := execMoves_inventory G C DP P hP v
      have h2 := execMoves_inventory G C DQ Q hQ v
      have h3 := congrFun hΔ v
      omega

/-- Exact interface of `m` consecutive firings of a single directed edge `(u, v)`. -/
theorem repeatedEdge_interface (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (adj : G.Adj u v) (m : ℕ) :
    scheduleInterface (List.replicate m (u, v)) =
      ⟨fun w => if w = u then 2 * m else 0,
       fun w => (m : ℤ) * moveDelta (u, v) w⟩ := by
  have hne : u ≠ v := G.ne_of_adj adj
  ext w
  · change prefixNeed (List.replicate m (u, v)) w = if w = u then 2 * m else 0
    apply Nat.le_antisymm
    · rw [prefixNeed_le_iff]
      intro n hn
      have hlen : n ≤ m := by simpa using hn
      rw [List.take_replicate, Nat.min_eq_left hlen, scheduleDelta_replicate]
      by_cases hwu : w = u
      · subst hwu; simp [moveDelta]; omega
      · by_cases hwv : w = v
        · subst hwv; simp [moveDelta, hne.symm]
        · simp [moveDelta, hwu, hwv]
    · by_cases hwu : w = u
      · subst hwu
        simp only [↓reduceIte]
        have hfull := (prefixNeed_le_iff (List.replicate m (w, v)) w
          (prefixNeed (List.replicate m (w, v)) w)).mp (Nat.le_refl _) m (by simp)
        rw [List.take_replicate, Nat.min_self, scheduleDelta_replicate] at hfull
        simp only [moveDelta, ↓reduceIte] at hfull
        omega
      · simp [hwu]
  · exact scheduleDelta_replicate (u, v) m w

/-! ### Comparison bridge with backward-pullback demands -/

/-- One backward pullback step for a single move `e = (u, v)` and post-demand `d`. -/
def reverseStep (e : V × V) (d : Config V) : Config V :=
  fun w => if w = e.1 then max 2 (d e.1 + 2) else if w = e.2 then d e.2 - 1 else d w

/-- Recursive backward pullback demand for a schedule `P` and terminal target `d`. -/
def backwardDemand : List (V × V) → Config V → Config V
  | [], d => d
  | e :: rest, d => reverseStep e (backwardDemand rest d)

theorem reverseStep_le_iff {u v : V} (hne : u ≠ v) (d C : Config V) :
    ConfigLe (reverseStep (u, v) d) C ↔
      2 ≤ C u ∧ ConfigLe d (stepUpdate C u v) := by
  constructor
  · intro h
    have hu := h u
    have hv := h v
    simp only [reverseStep, ↓reduceIte, hne.symm] at hu hv
    refine ⟨by omega, fun w => ?_⟩
    unfold stepUpdate
    by_cases hwu : w = u
    · subst hwu; simp; omega
    · by_cases hwv : w = v
      · subst hwv; simp [hne.symm]; omega
      · simp [hwu, hwv]
        simpa [reverseStep, hwu, hwv] using h w
  · rintro ⟨hstock, hd⟩ w
    unfold reverseStep
    by_cases hwu : w = u
    · subst hwu
      have hdu := hd w
      simp only [stepUpdate, ↓reduceIte] at hdu ⊢
      omega
    · by_cases hwv : w = v
      · subst hwv
        have hdv := hd w
        simp only [stepUpdate, hne.symm, ↓reduceIte] at hdv ⊢
        omega
      · have hdw := hd w
        simp only [stepUpdate, hwu, hwv, ↓reduceIte] at hdw ⊢
        exact hdw

theorem programSucceeds_iff_backwardDemand (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (C d : Config V) (edges : AcceptedEdges G P) :
    ProgramSucceeds G C P d ↔ ConfigLe (backwardDemand P d) C := by
  induction P generalizing C with
  | nil =>
      simp [ProgramSucceeds, execMoves, backwardDemand]
  | cons e rest ih =>
      obtain ⟨hadj, hrest⟩ := acceptedEdges_cons.mp edges
      simp only [backwardDemand]
      rw [reverseStep_le_iff (G.ne_of_adj hadj)]
      constructor
      · rintro ⟨D, hD, hdD⟩
        simp only [execMoves] at hD
        cases he : execMove G C e with
        | none => simp [he] at hD
        | some C' =>
            simp only [he] at hD
            unfold execMove at he
            split_ifs at he with hcond
            simp only [Option.some.injEq] at he
            subst he
            exact ⟨hcond.2, (ih (stepUpdate C e.1 e.2) hrest).mp ⟨D, hD, hdD⟩⟩
      · rintro ⟨hstock, hsucc⟩
        obtain ⟨D, hD, hdD⟩ := (ih (stepUpdate C e.1 e.2) hrest).mpr hsucc
        refine ⟨D, ?_, hdD⟩
        simp [execMoves, execMove, hadj, hstock, hD]

/-- Exact agreement between the closed prefix-deficit formula and backward pullback demand. -/
theorem leastTraceRequirement_eq_backwardDemand (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (d : Config V) (edges : AcceptedEdges G P) :
    leastTraceRequirement P d = backwardDemand P d := by
  apply configLe_antisymm
  · exact (programSucceeds_iff_leastTraceRequirement G P _ d edges).mp
      ((programSucceeds_iff_backwardDemand G P _ d edges).mpr (configLe_refl _))
  · exact (programSucceeds_iff_backwardDemand G P _ d edges).mp
      ((programSucceeds_iff_leastTraceRequirement G P _ d edges).mpr (configLe_refl _))

theorem prefixRequirement_eq_backwardDemand_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V)) (edges : AcceptedEdges G P) :
    prefixRequirement P = backwardDemand P zeroConfig := by
  have h := leastTraceRequirement_eq_backwardDemand G P zeroConfig edges
  have heq : leastTraceRequirement P zeroConfig = prefixRequirement P := by
    funext v
    have hpre : 0 ≤ (prefixNeed P v : ℤ) + scheduleDelta P v := by
      obtain ⟨D, hD⟩ := prefixRequirement_self_executes G P edges
      have hinv := execMoves_inventory G (prefixRequirement P) D P hD v
      change (D v : ℤ) = (prefixNeed P v : ℤ) + scheduleDelta P v at hinv
      omega
    change max (prefixNeed P v) (Int.toNat ((0 : ℤ) - scheduleDelta P v)) = prefixNeed P v
    omega
  rwa [heq] at h

end PaperY3
