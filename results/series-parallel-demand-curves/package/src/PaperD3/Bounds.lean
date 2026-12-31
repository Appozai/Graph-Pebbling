import PaperD3.Compression
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Sharpness families, stock-interval bounds, mass-capped prefix truncation,
`O(m^2)` node-operation bounds, source-budget inversion, and ambient-graph
scope guardrails for Paper D3. -/

namespace PaperD3

/-! ### 1. Equality family attaining `E = s = k` and non-power-of-two example -/

/-- A single 2-edge directed path `0 → mid → 1` with arc costs `2` and distinct arc IDs. -/
def twoEdgePath (arcBase mid : ℕ) : SPNet ℕ :=
  SPNet.series (SPNet.edge arcBase 0 mid 2) (SPNet.edge (arcBase + 1) mid 1 2)

/-- Parallel union of `k` disjoint 2-edge paths (`0 → (j+2) → 1`, `j = 0..k-1`).
For `k ≥ 1`, `sharpFamily k` has `seriesCount = k` and attains `E = k` intermediate entries. -/
def sharpFamily : ℕ → SPNet ℕ
  | 0 => twoEdgePath 0 2
  | 1 => twoEdgePath 0 2
  | n + 2 => SPNet.parallel (sharpFamily (n + 1)) (twoEdgePath (2 * (n + 1)) (n + 3))

/-- Unit stock at every midpoint `v ≥ 2`, zero at terminals `0, 1`. -/
def sharpStock (v : ℕ) : ℕ := if 2 ≤ v then 1 else 0

lemma twoEdgePath_valid (arcBase mid : ℕ) (hmid : 2 ≤ mid) :
    (twoEdgePath arcBase mid).Valid := by
  unfold twoEdgePath
  apply SPNet.Valid.series (SPNet.Valid.edge le_rfl (by omega)) (SPNet.Valid.edge le_rfl (by omega))
  · rfl
  · simp [SPNet.source, SPNet.sink]
  · simp [SPNet.source, SPNet.interiors]
  · simp [SPNet.sink, SPNet.interiors]
  · simp [SPNet.interiors]
  · simp [SPNet.arcIds]

lemma sharpFamily_endpoints (n : ℕ) :
    (sharpFamily (n + 1)).source = 0 ∧ (sharpFamily (n + 1)).sink = 1 := by
  induction n with
  | zero => simp [sharpFamily, twoEdgePath, SPNet.source, SPNet.sink]
  | succ n ih => exact ih

lemma sharpFamily_interiors_le (n : ℕ) :
    ∀ v ∈ (sharpFamily (n + 1)).interiors, 2 ≤ v ∧ v ≤ n + 2 := by
  induction n with
  | zero =>
    intro v hv
    simp [sharpFamily, twoEdgePath, SPNet.interiors, SPNet.sink] at hv
    omega
  | succ n ih =>
    intro v hv
    simp only [sharpFamily, SPNet.interiors, Finset.mem_union] at hv
    rcases hv with h1 | h2
    · have := ih v h1; omega
    · simp [twoEdgePath, SPNet.interiors, SPNet.sink] at h2; omega

lemma sharpFamily_arcIds_lt (n : ℕ) :
    ∀ a ∈ (sharpFamily (n + 1)).arcIds, a < 2 * (n + 1) := by
  induction n with
  | zero =>
    intro a ha
    simp [sharpFamily, twoEdgePath, SPNet.arcIds] at ha
    omega
  | succ n ih =>
    intro a ha
    simp only [sharpFamily, SPNet.arcIds, Finset.mem_union] at ha
    rcases ha with h1 | h2
    · have := ih a h1; omega
    · simp [twoEdgePath, SPNet.arcIds] at h2; omega

lemma sharpFamily_valid (n : ℕ) : (sharpFamily (n + 1)).Valid := by
  induction n with
  | zero => exact twoEdgePath_valid 0 2 le_rfl
  | succ n ih =>
    have hR := twoEdgePath_valid (2 * (n + 1)) (n + 3) (by omega)
    have hE := sharpFamily_endpoints n
    apply SPNet.Valid.parallel ih hR
    · exact hE.1
    · exact hE.2
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := sharpFamily_interiors_le n v hv1
      simp [twoEdgePath, SPNet.interiors, SPNet.sink] at hv2
      omega
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := sharpFamily_arcIds_lt n a ha1
      simp [twoEdgePath, SPNet.arcIds] at ha2
      omega

lemma sharpFamily_seriesCount (n : ℕ) : (sharpFamily (n + 1)).seriesCount = n + 1 := by
  induction n with
  | zero => simp [sharpFamily, twoEdgePath, SPNet.seriesCount]
  | succ n ih => simp [sharpFamily, twoEdgePath, SPNet.seriesCount, ih]

lemma twoEdgePath_compress (arcBase mid : ℕ) (hmid : 2 ≤ mid) :
    CompressedCurve.compressNet (twoEdgePath arcBase mid) sharpStock = ⟨0, [2], 4⟩ := by
  have hst : sharpStock mid = 1 := by simp [sharpStock, hmid]
  simp [twoEdgePath, CompressedCurve.compressNet, CompressedCurve.edgeCurve,
    CompressedCurve.seriesCurve, CompressedCurve.countLE, CompressedCurve.countLEScan,
    CompressedCurve.evalFast, CompressedCurve.emitSeriesMid, CompressedCurve.emitSeriesTail,
    CompressedCurve.takeSum, CompressedCurve.takeSumGo, SPNet.sink, hst]

lemma mergeLt_replicate_two (m : ℕ) :
    CompressedCurve.mergeLt 4 (List.replicate m 2) [2] = List.replicate (m + 1) 2 := by
  induction m with
  | zero => simp [CompressedCurve.mergeLt]
  | succ m ih =>
    simp [List.replicate_succ, CompressedCurve.mergeLt, ih]

/-- **Sharpness theorem (Theorem 7):** For every `k = n + 1 ≥ 1`, `sharpFamily k`
has compressed curve `(0, [2, ..., 2], 4)` with exact equality `E = k = s`. -/
theorem sharpFamily_compress (n : ℕ) :
    CompressedCurve.compressNet (sharpFamily (n + 1)) sharpStock =
      ⟨0, List.replicate (n + 1) 2, 4⟩ := by
  induction n with
  | zero => exact twoEdgePath_compress 0 2 le_rfl
  | succ n ih =>
    simp only [sharpFamily, CompressedCurve.compressNet, ih,
      twoEdgePath_compress (2 * (n + 1)) (n + 3) (by omega),
      CompressedCurve.mergeCurve, Nat.zero_add, Nat.min_self,
      mergeLt_replicate_two]

theorem sharpFamily_mid_length_eq_seriesCount (n : ℕ) :
    (CompressedCurve.compressNet (sharpFamily (n + 1)) sharpStock).mid.length =
      (sharpFamily (n + 1)).seriesCount := by
  rw [sharpFamily_compress, sharpFamily_seriesCount]
  simp

/-- 3-edge directed path `0 → 1 → 2 → 3` with all arc costs `2`. -/
def threeEdgePath : SPNet ℕ :=
  SPNet.series
    (SPNet.edge 0 0 1 2)
    (SPNet.series (SPNet.edge 1 1 2 2) (SPNet.edge 2 2 3 2))

/-- Stock placing 1 pebble at the first interior vertex `1` and 0 elsewhere. -/
def threeEdgeStock : ℕ → ℕ := fun v => if v = 1 then 1 else 0

theorem threeEdgePath_valid : threeEdgePath.Valid := by
  unfold threeEdgePath
  apply SPNet.Valid.series (SPNet.Valid.edge le_rfl (by omega))
  · apply SPNet.Valid.series (SPNet.Valid.edge le_rfl (by omega)) (SPNet.Valid.edge le_rfl (by omega))
    · rfl
    · simp [SPNet.source, SPNet.sink]
    · simp [SPNet.source, SPNet.interiors]
    · simp [SPNet.sink, SPNet.interiors]
    · simp [SPNet.interiors]
    · simp [SPNet.arcIds]
  · simp [SPNet.sink, SPNet.source]
  · simp [SPNet.source, SPNet.sink]
  · simp [SPNet.source, SPNet.interiors, SPNet.sink]
  · simp [SPNet.sink, SPNet.interiors]
  · simp [SPNet.interiors]
  · simp [SPNet.arcIds]

/-- Non-power-of-two marginal example: `threeEdgePath` with stock `1` at vertex `1`
has marginals `6, 8, 8, ...` (compressed form `(0, [6], 8)`). -/
theorem threeEdgePath_compress :
    CompressedCurve.compressNet threeEdgePath threeEdgeStock = ⟨0, [6], 8⟩ := by
  decide

theorem threeEdgePath_demands :
    SPNet.demand threeEdgePath threeEdgeStock 0 = 0 ∧
    SPNet.demand threeEdgePath threeEdgeStock 1 = 6 ∧
    SPNet.demand threeEdgePath threeEdgeStock 2 = 14 ∧
    SPNet.demand threeEdgePath threeEdgeStock 3 = 22 := by
  have h := fun q => CompressedCurve.compressNet_evalFast threeEdgePath_valid threeEdgeStock q
  simp only [threeEdgePath_compress] at h
  refine ⟨by rw [← h]; decide, by rw [← h]; decide, by rw [← h]; decide, by rw [← h]; decide⟩

/-! ### 2. Stock monotonicity and sharp pointwise stock-interval bounds -/

lemma demand_mono_q {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid) (C : V → ℕ) :
    Monotone (SPNet.demand N C) := by
  intro a b hab
  rw [← CompressedCurve.compressNet_eval h C a, ← CompressedCurve.compressNet_eval h C b]
  exact CompressedCurve.eval_mono _ hab

/-- Increasing internal stock can only decrease (never increase) the required source supply. -/
theorem demand_antitone_stock {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid)
    {L C : V → ℕ} (hLC : ∀ v ∈ N.interiors, L v ≤ C v) (q : ℕ) :
    SPNet.demand N C q ≤ SPNet.demand N L q := by
  induction h generalizing q with
  | edge _ _ => simp [SPNet.demand_edge]
  | parallel _ _ _ _ _ _ ihA ihB =>
    simp only [SPNet.demand_parallel]
    rw [Finset.le_inf'_iff]
    intro i hi
    have h1 := ihA (fun v hv => hLC v (Finset.mem_union_left _ hv)) i
    have h2 := ihB (fun v hv => hLC v (Finset.mem_union_right _ hv)) (q - i)
    exact le_trans (Finset.inf'_le _ hi) (Nat.add_le_add h1 h2)
  | @series A B hA hB _ _ _ _ _ _ ihA ihB =>
    simp only [SPNet.demand_series]
    have hB_le : SPNet.demand B C q ≤ SPNet.demand B L q :=
      ihB (fun v hv => hLC v (Finset.mem_union_right _ (Finset.mem_insert_of_mem hv))) q
    have hjoin_le : L A.sink ≤ C A.sink :=
      hLC A.sink (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have harg : SPNet.demand B C q - C A.sink ≤ SPNet.demand B L q - L A.sink := by omega
    calc SPNet.demand A C (SPNet.demand B C q - C A.sink)
        ≤ SPNet.demand A L (SPNet.demand B C q - C A.sink) :=
          ihA (fun v hv => hLC v (Finset.mem_union_left _ hv)) _
      _ ≤ SPNet.demand A L (SPNet.demand B L q - L A.sink) :=
          demand_mono_q hA L harg

/-- Sharp pointwise stock-interval bounds: `F_U(q) ≤ F_C(q) ≤ F_L(q)` for all `L ≤ C ≤ U`. -/
theorem demand_interval_bounds {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid)
    {L C U : V → ℕ} (hLCU : ∀ v ∈ N.interiors, L v ≤ C v ∧ C v ≤ U v) (q : ℕ) :
    SPNet.demand N U q ≤ SPNet.demand N C q ∧ SPNet.demand N C q ≤ SPNet.demand N L q :=
  ⟨demand_antitone_stock h (fun v hv => (hLCU v hv).2) q,
   demand_antitone_stock h (fun v hv => (hLCU v hv).1) q⟩

/-! ### 3. Mass-capped evaluation with absent suffix (`Option ℕ`) -/

/-- Mass-capped demand evaluation: `none` represents an unachievable request (`> M`),
and is propagated cleanly through series joins without subtracting from a sentinel. -/
def capEval {V : Type*} [DecidableEq V] (N : SPNet V) (C : V → ℕ) (M q : ℕ) : Option ℕ :=
  let v := SPNet.demand N C q
  if v ≤ M then some v else none

theorem capEval_eq_some_iff {V : Type*} [DecidableEq V] (N : SPNet V) (C : V → ℕ)
    (M q p : ℕ) :
    capEval N C M q = some p ↔ SPNet.demand N C q = p ∧ p ≤ M := by
  unfold capEval
  dsimp only
  split_ifs with h
  · constructor
    · intro heq; injection heq with hp; subst hp; exact ⟨rfl, h⟩
    · rintro ⟨rfl, _⟩; rfl
  · constructor
    · intro heq; cases heq
    · rintro ⟨rfl, hp⟩; omega

theorem capEval_eq_none_iff {V : Type*} [DecidableEq V] (N : SPNet V) (C : V → ℕ) (M q : ℕ) :
    capEval N C M q = none ↔ M < SPNet.demand N C q := by
  unfold capEval
  dsimp only
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · intro hlt; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-- Exact prefix truncation of a compressed curve up to mass budget `M`:
`truncProfile c M = [F(0), F(1), ..., F(q_max)]` for all `F(q) ≤ M`. -/
def truncProfile (c : CompressedCurve) (M : ℕ) : List ℕ :=
  let qMax := CompressedCurve.countLE c M
  (List.range (qMax + 1)).map c.evalFast

theorem truncProfile_getElem?_eq_capEval {V : Type*} [DecidableEq V] {N : SPNet V}
    (h : N.Valid) (C : V → ℕ) (M q : ℕ) :
    (truncProfile (CompressedCurve.compressNet N C) M)[q]? = capEval N C M q := by
  have hw := CompressedCurve.compressNet_wellFormed h C
  have hiff := CompressedCurve.countLE_spec hw M q
  unfold truncProfile capEval
  dsimp only
  by_cases hle : SPNet.demand N C q ≤ M
  · have hq : q ≤ (CompressedCurve.compressNet N C).countLE M := by
      rw [hiff, CompressedCurve.compressNet_eval h C q]; exact hle
    simp only [hle, ↓reduceIte, List.getElem?_map,
      List.getElem?_range (by omega : q < (CompressedCurve.compressNet N C).countLE M + 1),
      Option.map_some, CompressedCurve.compressNet_evalFast h C q]
  · have hq : ¬(q ≤ (CompressedCurve.compressNet N C).countLE M) := by
      intro h'; apply hle; rw [← CompressedCurve.compressNet_eval h C q]; exact hiff.mp h'
    simp only [hle, ↓reduceIte, List.getElem?_map,
      List.getElem?_eq_none (by simp only [List.length_range]; omega :
        (List.range ((CompressedCurve.compressNet N C).countLE M + 1)).length ≤ q),
      Option.map_none]

theorem truncProfile_length_le {V : Type*} [DecidableEq V] {N : SPNet V}
    (h : N.Valid) (C : V → ℕ) (M : ℕ) :
    (truncProfile (CompressedCurve.compressNet N C) M).length ≤ M + 1 + N.totalInternalStock C := by
  have hw := CompressedCurve.compressNet_wellFormed h C
  have hz := CompressedCurve.compressNet_zeros_le_totalInternalStock h C
  have hqmax : (CompressedCurve.compressNet N C).countLE M ≤
      M + (CompressedCurve.compressNet N C).zeros := by
    have hev : (CompressedCurve.compressNet N C).eval
        ((CompressedCurve.compressNet N C).countLE M) ≤ M :=
      (CompressedCurve.countLE_spec hw M _).mp le_rfl
    by_cases hle : (CompressedCurve.compressNet N C).countLE M ≤
        (CompressedCurve.compressNet N C).zeros
    · omega
    · have hsp := Finset.sum_range_add (CompressedCurve.compressNet N C).marginal
        (CompressedCurve.compressNet N C).zeros
        ((CompressedCurve.compressNet N C).countLE M - (CompressedCurve.compressNet N C).zeros)
      rw [show (CompressedCurve.compressNet N C).zeros +
            ((CompressedCurve.compressNet N C).countLE M -
              (CompressedCurve.compressNet N C).zeros) =
            (CompressedCurve.compressNet N C).countLE M by omega] at hsp
      have hge := Finset.sum_le_sum
        (s := Finset.range ((CompressedCurve.compressNet N C).countLE M -
          (CompressedCurve.compressNet N C).zeros))
        (f := fun _ => 1)
        (g := fun k => (CompressedCurve.compressNet N C).marginal
          ((CompressedCurve.compressNet N C).zeros + k))
        (fun k _ => Nat.succ_le_of_lt ((CompressedCurve.marginal_pos_iff hw _).mpr (Nat.le_add_right _ _)))
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hge
      have hev' : (Finset.range (CompressedCurve.compressNet N C).zeros).sum
            (CompressedCurve.compressNet N C).marginal +
          (Finset.range ((CompressedCurve.compressNet N C).countLE M -
            (CompressedCurve.compressNet N C).zeros)).sum
            (fun k => (CompressedCurve.compressNet N C).marginal
              ((CompressedCurve.compressNet N C).zeros + k)) ≤ M := by
        rw [← hsp]; exact hev
      have hsub_le : (CompressedCurve.compressNet N C).countLE M -
          (CompressedCurve.compressNet N C).zeros ≤ M :=
        le_trans hge (le_trans (Nat.le_add_left _ _) hev')
      omega
  unfold truncProfile
  simp only [List.length_map, List.length_range]
  omega

/-! ### 4. Quadratic `O(m^2)` node-operation and storage bounds -/

/-- Total number of stored intermediate marginals summed across all nodes in `N`. -/
def totalMidStored {V : Type*} (N : SPNet V) (C : V → ℕ) : ℕ :=
  match N with
  | .edge _ _ _ _ => 0
  | .parallel A B =>
      totalMidStored A C + totalMidStored B C + (CompressedCurve.compressNet N C).mid.length
  | .series A B =>
      totalMidStored A C + totalMidStored B C + (CompressedCurve.compressNet N C).mid.length

/-- Bound on total stored intermediate entries across the entire decomposition tree:
at most `m * s ≤ m^2` entries, independent of internal stock values. -/
theorem totalMidStored_le {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid) (C : V → ℕ) :
    totalMidStored N C ≤ N.nodeCount * N.seriesCount := by
  induction h with
  | edge _ _ => simp [totalMidStored, SPNet.nodeCount, SPNet.seriesCount]
  | @parallel A B hA hB _ _ _ _ ihA ihB =>
    have hm := CompressedCurve.compressNet_mid_length_le_seriesCount
      (SPNet.Valid.parallel hA hB ‹_› ‹_› ‹_› ‹_›) C
    simp only [totalMidStored, SPNet.nodeCount, SPNet.seriesCount] at ihA ihB hm ⊢
    calc totalMidStored A C + totalMidStored B C +
          (CompressedCurve.compressNet (SPNet.parallel A B) C).mid.length
        ≤ A.nodeCount * A.seriesCount + B.nodeCount * B.seriesCount + (A.seriesCount + B.seriesCount) := by omega
      _ ≤ (A.nodeCount + B.nodeCount + 1) * (A.seriesCount + B.seriesCount) := by
          have h1 : A.nodeCount * A.seriesCount ≤ A.nodeCount * (A.seriesCount + B.seriesCount) :=
            Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
          have h2 : B.nodeCount * B.seriesCount ≤ B.nodeCount * (A.seriesCount + B.seriesCount) :=
            Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
          calc A.nodeCount * A.seriesCount + B.nodeCount * B.seriesCount + (A.seriesCount + B.seriesCount)
              ≤ A.nodeCount * (A.seriesCount + B.seriesCount) +
                B.nodeCount * (A.seriesCount + B.seriesCount) +
                1 * (A.seriesCount + B.seriesCount) := by omega
            _ = (A.nodeCount + B.nodeCount + 1) * (A.seriesCount + B.seriesCount) := by
                rw [Nat.add_mul, Nat.add_mul]
  | @series A B hA hB _ _ _ _ _ _ ihA ihB =>
    have hm := CompressedCurve.compressNet_mid_length_le_seriesCount
      (SPNet.Valid.series hA hB ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) C
    simp only [totalMidStored, SPNet.nodeCount, SPNet.seriesCount] at ihA ihB hm ⊢
    calc totalMidStored A C + totalMidStored B C +
          (CompressedCurve.compressNet (SPNet.series A B) C).mid.length
        ≤ A.nodeCount * A.seriesCount + B.nodeCount * B.seriesCount + (A.seriesCount + B.seriesCount + 1) := by omega
      _ ≤ (A.nodeCount + B.nodeCount + 1) * (A.seriesCount + B.seriesCount + 1) := by
          have h1 : A.nodeCount * A.seriesCount ≤ A.nodeCount * (A.seriesCount + B.seriesCount + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2 : B.nodeCount * B.seriesCount ≤ B.nodeCount * (A.seriesCount + B.seriesCount + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Total cursor/arithmetic work bound across all decomposition nodes:
at each node work is `≤ 2 * (E_A + E_B) + 4`, totaling `O(m^2)` operations. -/
def totalNodeWork {V : Type*} (N : SPNet V) (C : V → ℕ) : ℕ :=
  match N with
  | .edge _ _ _ _ => 1
  | .parallel A B =>
      totalNodeWork A C + totalNodeWork B C +
        ((CompressedCurve.compressNet A C).mid.length + (CompressedCurve.compressNet B C).mid.length + 1)
  | .series A B =>
      totalNodeWork A C + totalNodeWork B C +
        (2 * ((CompressedCurve.compressNet A C).mid.length + (CompressedCurve.compressNet B C).mid.length) + 4)

theorem totalNodeWork_le_four_mul_sq {V : Type*} [DecidableEq V] {N : SPNet V}
    (h : N.Valid) (C : V → ℕ) :
    totalNodeWork N C ≤ 4 * N.nodeCount ^ 2 := by
  have hgen : totalNodeWork N C ≤ 4 * N.nodeCount * N.nodeCount := by
    induction h with
    | edge _ _ => simp [totalNodeWork, SPNet.nodeCount]
    | @parallel A B hA hB _ _ _ _ ihA ihB =>
      have hmA : (CompressedCurve.compressNet A C).mid.length ≤ A.nodeCount := by
        have h1 := CompressedCurve.compressNet_mid_length_le_seriesCount hA C
        have h2 := SPNet.seriesCount_mul_two_add_one_le_nodeCount A
        omega
      have hmB : (CompressedCurve.compressNet B C).mid.length ≤ B.nodeCount := by
        have h1 := CompressedCurve.compressNet_mid_length_le_seriesCount hB C
        have h2 := SPNet.seriesCount_mul_two_add_one_le_nodeCount B
        omega
      simp only [totalNodeWork, SPNet.nodeCount] at ihA ihB ⊢
      have hx : 4 * (A.nodeCount + B.nodeCount + 1) * (A.nodeCount + B.nodeCount + 1) =
          4 * (A.nodeCount * A.nodeCount) + 4 * (B.nodeCount * B.nodeCount) +
          8 * (A.nodeCount * B.nodeCount) + 8 * A.nodeCount + 8 * B.nodeCount + 4 := by
        simp only [Nat.mul_add, Nat.one_mul, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm]
        omega
      rw [Nat.mul_assoc 4 A.nodeCount A.nodeCount] at ihA
      rw [Nat.mul_assoc 4 B.nodeCount B.nodeCount] at ihB
      omega
    | @series A B hA hB _ _ _ _ _ _ ihA ihB =>
      have hmA : (CompressedCurve.compressNet A C).mid.length ≤ A.nodeCount := by
        have h1 := CompressedCurve.compressNet_mid_length_le_seriesCount hA C
        have h2 := SPNet.seriesCount_mul_two_add_one_le_nodeCount A
        omega
      have hmB : (CompressedCurve.compressNet B C).mid.length ≤ B.nodeCount := by
        have h1 := CompressedCurve.compressNet_mid_length_le_seriesCount hB C
        have h2 := SPNet.seriesCount_mul_two_add_one_le_nodeCount B
        omega
      simp only [totalNodeWork, SPNet.nodeCount] at ihA ihB ⊢
      have hx : 4 * (A.nodeCount + B.nodeCount + 1) * (A.nodeCount + B.nodeCount + 1) =
          4 * (A.nodeCount * A.nodeCount) + 4 * (B.nodeCount * B.nodeCount) +
          8 * (A.nodeCount * B.nodeCount) + 8 * A.nodeCount + 8 * B.nodeCount + 4 := by
        simp only [Nat.mul_add, Nat.one_mul, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm]
        omega
      rw [Nat.mul_assoc 4 A.nodeCount A.nodeCount] at ihA
      rw [Nat.mul_assoc 4 B.nodeCount B.nodeCount] at ihB
      omega
  simpa [Nat.pow_two, Nat.mul_assoc] using hgen

/-! ### 5. Source-budget query inversion (`maxDeliverable`) -/

/-- Exact maximum number of new sink arrivals deliverable from source budget `P`. -/
def maxDeliverable {V : Type*} (N : SPNet V) (C : V → ℕ) (P : ℕ) : ℕ :=
  CompressedCurve.countLE (CompressedCurve.compressNet N C) P

theorem maxDeliverable_spec {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid)
    (C : V → ℕ) (P q : ℕ) :
    SPNet.Delivers N C P q ↔ q ≤ maxDeliverable N C P := by
  rw [SPNet.delivers_iff_demand_le h C P q,
    ← CompressedCurve.compressNet_eval h C q,
    ← CompressedCurve.countLE_spec (CompressedCurve.compressNet_wellFormed h C) P q]
  rfl

/-! ### 6. Ambient-graph sufficiency and strict separation witness on `K_3` -/

/-- Ordinary pebbling step on a simple undirected graph. -/
inductive OrdinaryStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) : (V → ℕ) → (V → ℕ) → Prop where
  | move {u v : V} {C : V → ℕ} (hadj : G.Adj u v) (hstock : 2 ≤ C u) :
      OrdinaryStep G C (fun w => if w = u then C w - 2 else if w = v then C w + 1 else C w)

/-- Finite sequence of ordinary pebbling moves on `G`. -/
inductive OrdinarySteps {V : Type*} [DecidableEq V] (G : SimpleGraph V) : (V → ℕ) → (V → ℕ) → Prop where
  | refl (C : V → ℕ) : OrdinarySteps G C C
  | step {C D E : V → ℕ} : OrdinaryStep G C D → OrdinarySteps G D E → OrdinarySteps G C E

/-- Sufficiency guardrail: if a directed ordinary-cost (`a_e = 2`, two pebbles per move) SP network embeds in `G`,
any directed delivery witness lifts directly to an ordinary pebbling witness in `G`. -/
theorem embedded_sp_steps_lift {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {N : SPNet V} (hcost : ∀ e ∈ N.arcs, e.cost = 2) (hadj : ∀ e ∈ N.arcs, G.Adj e.src e.tgt)
    {C D : V → ℕ} (hsteps : SPNet.SPSteps N C D) :
    OrdinarySteps G C D := by
  induction hsteps with
  | refl C => exact OrdinarySteps.refl C
  | step hs _ ih =>
    cases hs with
    | move he hle =>
      have hc := hcost _ he
      have ha := hadj _ he
      apply OrdinarySteps.step _ ih
      unfold SPNet.fire
      simp only [hc]
      exact OrdinaryStep.move ha (hc ▸ hle)

/-- Embedded 2-edge directed path `0 → 1 → 2` inside `K_3` (`Fin 3`). -/
def k3Path : SPNet (Fin 3) :=
  SPNet.series (SPNet.edge 0 0 1 2) (SPNet.edge 1 1 2 2)

lemma k3Path_valid : k3Path.Valid := by
  apply SPNet.Valid.series (SPNet.Valid.edge le_rfl (by decide)) (SPNet.Valid.edge le_rfl (by decide))
  · rfl
  · decide
  · simp [SPNet.source, SPNet.interiors]
  · simp [SPNet.sink, SPNet.interiors]
  · simp [SPNet.interiors]
  · simp [SPNet.arcIds]

/-- Stock placing `2` pebbles at source `0` and `0` elsewhere on `K_3`. -/
def k3Stock : Fin 3 → ℕ := fun i => if i = 0 then 2 else 0

/-- **Scope guardrail (separation witness):** On `K_3` with embedded directed path `0 → 1 → 2`
and stock `(2, 0, 0)`, the directed SP network fails to deliver `1` pebble to `2` (`F(1) = 4 > 2`),
yet ordinary pebbling in the ambient graph `K_3` wins in one move (`0 → 2`). -/
theorem k3_ambient_separation :
    SPNet.demand k3Path k3Stock 1 = 4 ∧
    ¬ SPNet.Delivers k3Path k3Stock 2 1 ∧
    ∃ D, OrdinarySteps (⊤ : SimpleGraph (Fin 3)) k3Stock D ∧ 1 ≤ D 2 := by
  have hd : SPNet.demand k3Path k3Stock 1 = 4 := by
    simp [k3Path, k3Stock, SPNet.demand_series, SPNet.demand_edge, SPNet.sink]
  refine ⟨hd, ?_, ?_⟩
  · rw [SPNet.delivers_iff_demand_le k3Path_valid k3Stock 2 1, hd]; omega
  · let D : Fin 3 → ℕ := fun w => if w = (0 : Fin 3) then k3Stock w - 2
      else if w = (2 : Fin 3) then k3Stock w + 1 else k3Stock w
    refine ⟨D, OrdinarySteps.step (OrdinaryStep.move (u := 0) (v := 2) (by decide) (by decide))
      (OrdinarySteps.refl D), by decide⟩

end PaperD3
