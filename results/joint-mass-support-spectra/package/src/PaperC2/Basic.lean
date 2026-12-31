import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Core configuration, mass, support, operational graph pebbling, and exact
backward demand pullback / ancestry extraction for finite simple graphs.
-/
namespace PaperC2

universe u
variable {V : Type u}

/-- A nonnegative integral pebble configuration on vertex type `V`. -/
abbrev Config (V : Type u) := V → ℕ

/-- Pointwise configuration addition. -/
def configAdd (A B : Config V) : Config V := fun v => A v + B v

@[simp] theorem configAdd_apply (A B : Config V) (v : V) :
    configAdd A B v = A v + B v := rfl

/-- Pointwise configuration order. -/
def ConfigLe (C D : Config V) : Prop := ∀ v, C v ≤ D v

theorem configLe_refl (C : Config V) : ConfigLe C C := fun _ => Nat.le_refl _

theorem configLe_trans {C D E : Config V} (h : ConfigLe C D) (j : ConfigLe D E) :
    ConfigLe C E := fun v => Nat.le_trans (h v) (j v)

section MassSupport
variable [Fintype V] [DecidableEq V]

/-- Total pebble mass of a configuration. -/
def mass (C : Config V) : ℕ := ∑ v ∈ Finset.univ, C v

/-- Occupied vertex support of a configuration. -/
def support (C : Config V) : Finset V := Finset.univ.filter fun v => 0 < C v

omit [DecidableEq V] in
theorem mem_support_iff (C : Config V) (v : V) : v ∈ support C ↔ 0 < C v := by
  simp [support]

omit [DecidableEq V] in
theorem mass_eq_support_sum (C : Config V) : mass C = ∑ v ∈ support C, C v := by
  classical
  unfold mass support
  symm
  exact Finset.sum_filter_of_ne fun _ _ hne => Nat.pos_iff_ne_zero.mpr hne

theorem support_card_le_mass (C : Config V) : (support C).card ≤ mass C := by
  classical
  rw [mass_eq_support_sum]
  calc
    (support C).card = ∑ _v ∈ support C, (1 : ℕ) := by simp
    _ ≤ ∑ v ∈ support C, C v :=
      Finset.sum_le_sum fun v hv => Nat.succ_le_iff.mpr ((mem_support_iff C v).mp hv)

theorem mass_eq_coord_add_rest (C : Config V) (a : V) :
    C a + (∑ v ∈ (support C).erase a, C v) = mass C := by
  classical
  have ha : a ∈ support C ↔ 0 < C a := mem_support_iff C a
  by_cases hpos : 0 < C a
  · rw [mass_eq_support_sum C, ← Finset.sum_erase_add (support C) C (ha.mpr hpos)]
    omega
  · have hzero : C a = 0 := Nat.eq_zero_of_not_pos hpos
    have hnot : a ∉ support C := fun hx => hpos (ha.mp hx)
    rw [Finset.erase_eq_self.mpr hnot, mass_eq_support_sum C]
    simp [hzero]

omit [DecidableEq V] in
theorem mass_mono {A B : Config V} (hAB : ConfigLe A B) : mass A ≤ mass B := by
  unfold mass
  exact Finset.sum_le_sum fun v _ => hAB v

theorem mass_rest_ge_support_erase_card (C : Config V) (a : V) :
    ((support C).erase a).card ≤ ∑ v ∈ (support C).erase a, C v := by
  classical
  calc
    ((support C).erase a).card = ∑ _v ∈ (support C).erase a, (1 : ℕ) := by simp
    _ ≤ ∑ v ∈ (support C).erase a, C v :=
      Finset.sum_le_sum fun v hv =>
        Nat.succ_le_iff.mpr ((mem_support_iff C v).mp (Finset.mem_of_mem_erase hv))

theorem source_excess_additive (C : Config V) (a : V) (s0 : ℕ)
    (hs : s0 ≤ (support C).card) (ha : 0 < C a) :
    C a + (s0 - 1) ≤ mass C := by
  classical
  have hcard : ((support C).erase a).card = (support C).card - 1 := by
    rw [Finset.card_erase_of_mem ((mem_support_iff C a).mpr ha)]
  have hrest := mass_rest_ge_support_erase_card C a
  rw [← mass_eq_coord_add_rest C a]
  omega

theorem other_excess_additive (C : Config V) {a v : V} (hav : a ≠ v)
    (s0 : ℕ) (hs : 2 ≤ s0) (hsup : s0 ≤ (support C).card)
    (ha : 0 < C a) (hv : 0 < C v) :
    C a + C v + (s0 - 2) ≤ mass C := by
  classical
  let R := ((support C).erase a).erase v
  have haMem : a ∈ support C := (mem_support_iff C a).mpr ha
  have hvMem : v ∈ support C := (mem_support_iff C v).mpr hv
  have hvErase : v ∈ (support C).erase a := Finset.mem_erase.mpr ⟨hav.symm, hvMem⟩
  have hcard : R.card = (support C).card - 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hvErase, Finset.card_erase_of_mem haMem]
    omega
  have hrest : R.card ≤ ∑ x ∈ R, C x := by
    dsimp [R]
    calc
      (((support C).erase a).erase v).card =
          ∑ _x ∈ ((support C).erase a).erase v, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ ((support C).erase a).erase v, C x :=
        Finset.sum_le_sum fun x hx =>
          Nat.succ_le_iff.mpr ((mem_support_iff C x).mp
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
  have hrestSplit : C v + (∑ x ∈ R, C x) = ∑ x ∈ (support C).erase a, C x := by
    rw [← Finset.sum_erase_add ((support C).erase a) C hvErase]
    dsimp [R]
    omega
  rw [← mass_eq_coord_add_rest C a, ← hrestSplit]
  omega

/-- Safe excess clipping bounds on a configuration with mass `M`, support at
least `s0 ≥ 1`, and distinguished positive source `C a ≥ t ≥ 1`. -/
theorem excess_clipping (C : Config V) (M s0 t : ℕ) (a : V)
    (hM : mass C = M) (hs0 : 1 ≤ s0) (hs : s0 ≤ (support C).card)
    (htpos : 1 ≤ t) (ht : t ≤ C a) :
    C a ≤ M - s0 + 1 ∧ ∀ v, v ≠ a → C v ≤ M + 2 - t - s0 := by
  classical
  have hapos : 0 < C a := by omega
  have hsource := source_excess_additive C a s0 hs hapos
  constructor
  · omega
  · intro v hav
    by_cases hvpos : 0 < C v
    · by_cases hsone : s0 = 1
      · have hsingle : C a + C v ≤ mass C := by
          rw [← mass_eq_coord_add_rest C a]
          have hvMem : v ∈ (support C).erase a :=
            Finset.mem_erase.mpr ⟨hav, (mem_support_iff C v).mpr hvpos⟩
          have hsum := Finset.sum_erase_add ((support C).erase a) C hvMem
          omega
        omega
      · have hother := other_excess_additive C hav.symm s0 (by omega) hs hapos hvpos
        omega
    · have hvzero : C v = 0 := Nat.eq_zero_of_not_pos hvpos
      omega

end MassSupport

/-! ### Operational graph pebbling on `SimpleGraph` -/

/-- One legal adjacent move removes two pebbles at `u` and places one at `v`. -/
inductive PebblingStep (G : SimpleGraph V) : Config V → Config V → Prop where
  | move (u v : V) (C C' : Config V) (adj : G.Adj u v) (stock : 2 ≤ C u)
      (source : C' u = C u - 2) (target : C' v = C v + 1)
      (other : ∀ w, w ≠ u → w ≠ v → C' w = C w) : PebblingStep G C C'

/-- Finite reflexive-transitive sequence of legal pebbling moves. -/
inductive Steps (G : SimpleGraph V) : Config V → Config V → Prop where
  | refl (C : Config V) : Steps G C C
  | step {C D E : Config V} : PebblingStep G C D → Steps G D E → Steps G C E

/-- Reachability of at least `k` pebbles at root `r`. -/
def CanReachK (G : SimpleGraph V) (C : Config V) (r : V) (k : ℕ) : Prop :=
  ∃ D, Steps G C D ∧ k ≤ D r

/-- Reachability of at least one pebble at root `r`. -/
def Reachable (G : SimpleGraph V) (C : Config V) (r : V) : Prop :=
  CanReachK G C r 1

/-- Coordinate update for moving along `(u, v)`. -/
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
    (h : PebblingStep G C D) : Steps G C D := Steps.step h (Steps.refl D)

theorem pebblingStep_add_reserve (G : SimpleGraph V) {A A' : Config V}
    (B : Config V) (h : PebblingStep G A A') :
    PebblingStep G (configAdd A B) (configAdd A' B) := by
  cases h with
  | move u v _ _ adj stock hu hv other =>
    refine PebblingStep.move u v _ _ adj ?_ ?_ ?_ ?_
    · simp only [configAdd_apply]; omega
    · simp only [configAdd_apply, hu]; omega
    · simp only [configAdd_apply, hv]; omega
    · intro w wu wv; simp only [configAdd_apply, other w wu wv]

theorem steps_add_reserve (G : SimpleGraph V) {A A' B : Config V}
    (h : Steps G A A') : Steps G (configAdd A B) (configAdd A' B) := by
  induction h with
  | refl => exact Steps.refl _
  | step s _ ih => exact Steps.step (pebblingStep_add_reserve G B s) ih

theorem pebblingStep_monotone [DecidableEq V] (G : SimpleGraph V)
    {C C' D : Config V} (step : PebblingStep G C C') (larger : ConfigLe C D) :
    ∃ D', PebblingStep G D D' ∧ ConfigLe C' D' := by
  cases step with
  | move u v _ _ adj stock hu hv other =>
    refine ⟨stepUpdate D u v, stepUpdate_legal G D adj (Nat.le_trans stock (larger u)), ?_⟩
    intro w
    by_cases a : w = u
    · subst w; rw [stepUpdate_source, hu]; exact Nat.sub_le_sub_right (larger u) 2
    · by_cases b : w = v
      · subst w; rw [stepUpdate_target D (adj_ne G adj), hv]
        exact Nat.add_le_add_right (larger v) 1
      · rw [stepUpdate_other D a b, other w a b]; exact larger w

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
  obtain ⟨D', sim, above⟩ := steps_monotone G steps larger
  exact ⟨D', sim, Nat.le_trans stock (above r)⟩

theorem reachable_monotone [DecidableEq V] (G : SimpleGraph V)
    {C D : Config V} (r : V) (h : Reachable G C r)
    (larger : ConfigLe C D) : Reachable G D r :=
  canReachK_monotone G r 1 h larger

/-- Executable single-move verifier. -/
def execMove [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (edge : V × V) : Option (Config V) :=
  if G.Adj edge.1 edge.2 then
    if 2 ≤ C edge.1 then some (stepUpdate C edge.1 edge.2) else none
  else none

/-- Executable move-list verifier. -/
def execMoves [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Config V → List (V × V) → Option (Config V)
  | C, [] => some C
  | C, edge :: rest =>
    match execMove G C edge with
    | none => none
    | some D => execMoves G D rest

/-- Boolean verifier for `CanReachK G C r k` via an explicit witness trace. -/
def checkReachable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (r : V) (k : ℕ) (moves : List (V × V)) : Bool :=
  match execMoves G C moves with
  | none => false
  | some D => decide (k ≤ D r)

theorem execMove_sound [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Config V) (edge : V × V) (h : execMove G C edge = some D) :
    PebblingStep G C D := by
  unfold execMove at h
  split at h
  next adj =>
    split at h
    next stock => cases h; exact stepUpdate_legal G C adj stock
    next => contradiction
  next => contradiction

theorem execMoves_sound [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Config V) (moves : List (V × V)) (h : execMoves G C moves = some D) :
    Steps G C D := by
  induction moves generalizing C with
  | nil => cases h; exact Steps.refl _
  | cons edge rest ih =>
    unfold execMoves at h
    cases he : execMove G C edge with
    | none => rw [he] at h; contradiction
    | some E =>
      rw [he] at h
      exact Steps.step (execMove_sound G C E edge he) (ih E h)

theorem checkReachable_sound [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Config V) (r : V) (k : ℕ) (moves : List (V × V))
    (h : checkReachable G C r k moves = true) : CanReachK G C r k := by
  unfold checkReachable at h
  cases he : execMoves G C moves with
  | none => rw [he] at h; contradiction
  | some D => rw [he] at h; exact ⟨D, execMoves_sound G C D moves he, of_decide_eq_true h⟩

/-! ### Exact backward demand pullback and ancestry extraction -/

/-- Single-move backward demand operator for directed move `(u, v)`. -/
def backwardStep [DecidableEq V] (e : V × V) (d : Config V) : Config V :=
  fun w => if w = e.1 then d e.1 + 2 else if w = e.2 then d e.2 - 1 else d w

/-- Backward demand operator composed along a finite move sequence. -/
def backwardProg [DecidableEq V] : List (V × V) → Config V → Config V
  | [], d => d
  | e :: rest, d => backwardStep e (backwardProg rest d)

theorem backwardStep_mono [DecidableEq V] (e : V × V) {d₁ d₂ : Config V}
    (h : ConfigLe d₁ d₂) : ConfigLe (backwardStep e d₁) (backwardStep e d₂) := by
  intro w
  unfold backwardStep
  split_ifs
  · exact Nat.add_le_add_right (h e.1) 2
  · exact Nat.sub_le_sub_right (h e.2) 1
  · exact h w

theorem backwardProg_mono [DecidableEq V] (P : List (V × V)) {d₁ d₂ : Config V}
    (h : ConfigLe d₁ d₂) : ConfigLe (backwardProg P d₁) (backwardProg P d₂) := by
  induction P with
  | nil => exact h
  | cons e rest ih => exact backwardStep_mono e ih

/-- Composition law for backward demand pullback. -/
theorem backwardProg_append [DecidableEq V] (P Q : List (V × V)) (d : Config V) :
    backwardProg (P ++ Q) d = backwardProg P (backwardProg Q d) := by
  induction P with
  | nil => rfl
  | cons e rest ih => simp [backwardProg, ih]

/-- Single-move exact equivalence for backward demand pullback (Theorem 1, one step). -/
theorem execMove_ge_iff_backwardStep [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C d : Config V) (e : V × V) (hadj : G.Adj e.1 e.2) :
    (∃ D, execMove G C e = some D ∧ ConfigLe d D) ↔ ConfigLe (backwardStep e d) C := by
  have hne : e.1 ≠ e.2 := adj_ne G hadj
  constructor
  · rintro ⟨D, hexec, hle⟩
    unfold execMove at hexec
    simp only [hadj, ↓reduceIte] at hexec
    split at hexec
    next hstock =>
      cases hexec
      intro w
      unfold backwardStep
      by_cases hu : w = e.1
      · subst w
        have h1 := hle e.1
        rw [stepUpdate_source] at h1
        simp only [↓reduceIte]
        omega
      · by_cases hv : w = e.2
        · subst w
          have h2 := hle e.2
          rw [stepUpdate_target C hne] at h2
          simp only [hu, ↓reduceIte]
          omega
        · have h3 := hle w
          rw [stepUpdate_other C hu hv] at h3
          simp only [hu, hv, ↓reduceIte]
          exact h3
    next => contradiction
  · intro hle
    have h1 := hle e.1
    simp [backwardStep] at h1
    have hstock : 2 ≤ C e.1 := by omega
    refine ⟨stepUpdate C e.1 e.2, ?_, ?_⟩
    · simp [execMove, hadj, hstock]
    · intro w
      by_cases hu : w = e.1
      · subst w; rw [stepUpdate_source]; omega
      · by_cases hv : w = e.2
        · subst w
          have h2 := hle e.2
          simp [backwardStep, hne.symm] at h2
          rw [stepUpdate_target C hne]
          omega
        · have h3 := hle w
          simp [backwardStep, hu, hv] at h3
          rw [stepUpdate_other C hu hv]
          exact h3

/-- Exact backward demand characterization (Theorem 1) for any finite sequence
of adjacent moves (no acyclicity or shortest-path assumption). -/
theorem execMoves_ge_iff_backwardProg [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C d : Config V) (P : List (V × V))
    (hadj : ∀ e ∈ P, G.Adj e.1 e.2) :
    (∃ D, execMoves G C P = some D ∧ ConfigLe d D) ↔ ConfigLe (backwardProg P d) C := by
  induction P generalizing C with
  | nil =>
    simp [execMoves, backwardProg]
  | cons e rest ih =>
    have he : G.Adj e.1 e.2 := hadj e (List.mem_cons_self ..)
    have hrest : ∀ f ∈ rest, G.Adj f.1 f.2 :=
      fun f hf => hadj f (List.mem_cons_of_mem _ hf)
    simp only [execMoves, backwardProg]
    constructor
    · rintro ⟨D, hrun, hle⟩
      cases hm : execMove G C e with
      | none => rw [hm] at hrun; contradiction
      | some E =>
        rw [hm] at hrun
        have hE : ConfigLe (backwardProg rest d) E := (ih E hrest).mp ⟨D, hrun, hle⟩
        exact (execMove_ge_iff_backwardStep G C (backwardProg rest d) e he).mp ⟨E, hm, hE⟩
    · intro hle
      obtain ⟨E, hm, hE⟩ :=
        (execMove_ge_iff_backwardStep G C (backwardProg rest d) e he).mpr hle
      obtain ⟨D, hrun, hD⟩ := (ih E hrest).mpr hE
      exact ⟨D, by rw [hm]; exact hrun, hD⟩

/-- Ancestry extraction (Theorem 2): drops moves whose receiver currently has
zero demand, returning `(retainedSubsequence, extractedDemand)`. -/
def extractAncestry [DecidableEq V] : List (V × V) → Config V → List (V × V) × Config V
  | [], d => ([], d)
  | e :: rest, d =>
    let (Q, a) := extractAncestry rest d
    if 0 < a e.2 then (e :: Q, backwardStep e a) else (Q, a)

/-- Ancestry extraction yields only edges from the original move list. -/
theorem extractAncestry_subset [DecidableEq V] (P : List (V × V)) (d : Config V) :
    ∀ e ∈ (extractAncestry P d).1, e ∈ P := by
  induction P with
  | nil => simp [extractAncestry]
  | cons f rest ih =>
    simp only [extractAncestry]
    split_ifs
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih e hmem)
    · intro e he
      exact List.mem_cons_of_mem _ (ih e he)

/-- Exact pullback of the extracted subsequence equals the extracted demand. -/
theorem extractAncestry_exact [DecidableEq V] (P : List (V × V)) (d : Config V) :
    backwardProg (extractAncestry P d).1 d = (extractAncestry P d).2 := by
  induction P with
  | nil => rfl
  | cons e rest ih =>
    simp only [extractAncestry]
    split_ifs
    · simp only [backwardProg, ih]
    · exact ih

/-- The extracted demand is pointwise at most the full backward demand. -/
theorem extractAncestry_le [DecidableEq V] (P : List (V × V)) (d : Config V)
    (hadj : ∀ e ∈ P, e.1 ≠ e.2) :
    ConfigLe (extractAncestry P d).2 (backwardProg P d) := by
  induction P with
  | nil => exact configLe_refl d
  | cons e rest ih =>
    have he : e.1 ≠ e.2 := hadj e (List.mem_cons_self ..)
    have hrest : ∀ f ∈ rest, f.1 ≠ f.2 :=
      fun f hf => hadj f (List.mem_cons_of_mem _ hf)
    have hih := ih hrest
    simp only [extractAncestry, backwardProg]
    split_ifs with hpos
    · exact backwardStep_mono e hih
    · intro w
      unfold backwardStep
      by_cases hu : w = e.1
      · subst w; simp only [↓reduceIte]; exact Nat.le_trans (hih e.1) (Nat.le_add_right _ 2)
      · by_cases hv : w = e.2
        · subst w
          have h0 : (extractAncestry rest d).2 e.2 = 0 := Nat.eq_zero_of_not_pos hpos
          simp only [hu, ↓reduceIte, h0]
          exact Nat.zero_le _
        · simp only [hu, hv, ↓reduceIte]; exact hih w

/-- Ancestry extraction replay soundness (Theorem 2): if `P` legally achieves `d` from `C`, then the
extracted subsequence legally achieves `d` from the extracted (no-larger)
demand vector, and therefore also from `C`. -/
theorem extractAncestry_replays [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : List (V × V)) (C d : Config V)
    (hadj : ∀ e ∈ P, G.Adj e.1 e.2)
    (hwin : ∃ D, execMoves G C P = some D ∧ ConfigLe d D) :
    let (Q, A) := extractAncestry P d
    ConfigLe A (backwardProg P d) ∧
    ConfigLe A C ∧
    (∃ D, execMoves G A Q = some D ∧ ConfigLe d D) := by
  have hQadj : ∀ e ∈ (extractAncestry P d).1, G.Adj e.1 e.2 :=
    fun e he => hadj e (extractAncestry_subset P d e he)
  have hne : ∀ e ∈ P, e.1 ≠ e.2 := fun e he => adj_ne G (hadj e he)
  have hleP : ConfigLe (extractAncestry P d).2 (backwardProg P d) :=
    extractAncestry_le P d hne
  have hPC : ConfigLe (backwardProg P d) C :=
    (execMoves_ge_iff_backwardProg G C d P hadj).mp hwin
  refine ⟨hleP, configLe_trans hleP hPC, ?_⟩
  apply (execMoves_ge_iff_backwardProg G _ d _ hQadj).mpr
  rw [extractAncestry_exact]
  exact configLe_refl _

end PaperC2
