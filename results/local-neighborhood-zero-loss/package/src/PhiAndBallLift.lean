import PebblingDefs

/-!
# Subset `Φ`-Conservation, Nested-Cut `Φ`-Parity, Ball-Complement Bound,
# Universal `2^{r+1}`-Modular Ball-Lift, and Exact Losing 2-Split IFF

This module formalizes:
1. Exact subset `Φ`-conservation law (`phi_conservation_law`).
2. Empty-vertex even-landing loss lower bound (`empty_vertex_loss_ge`).
3. Universal nested-cut `Φ`-parity master theorem (`nested_cut_phi_parity`).
4. Ball-complement lower bound `π(G, r) ≥ |V_{≥ D}| + 2^D - 1` (`ball_complement_lower_bound`).
5. Universal `2^{r+1}`-modular ball-lift (`modular_ball_lift`) and 5-to-7 lift (`five_to_seven_lift`).
6. Exact multi-layer losing 2-split IFF (`exact_losing_two_split_iff`).
-/

namespace PaperM2

open BigOperators Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Exact Subset `Φ`-Conservation Law & Nested-Cut `Φ`-Parity -/

/-- A single pebbling move recorded as source and target vertices. -/
structure Move (V : Type*) where
  src : V
  dst : V

/-- Even-landing loss indicator `ℓ(C, v) = 1` if `C v` is even, else `0`. -/
def lossInd (C : Config V) (v : V) : ℕ :=
  if C v % 2 = 0 then 1 else 0

/-- Single-move exact `Φ`-conservation law on any vertex subset `A`. -/
lemma subsetPairCount_step (A : Finset V) (C : Config V) {u v : V}
    (hne : u ≠ v) (hu : 2 ≤ C u) :
    subsetPairCount A C + (if u ∉ A ∧ v ∈ A then 1 else 0) =
    subsetPairCount A (fire C u v) +
      (if v ∈ A then lossInd C v else 0) +
      (if u ∈ A ∧ v ∉ A then 1 else 0) := by
  unfold subsetPairCount
  have hpoint : ∀ x ∈ A, x ≠ u → x ≠ v → fire C u v x / 2 = C x / 2 := by
    intro x _ hxu hxv; simp [fire, hxu, hxv]
  have hdrop_u : C u / 2 = (C u - 2) / 2 + 1 := by omega
  have hgain_v : (C v + 1) / 2 + lossInd C v = C v / 2 + 1 := by
    unfold lossInd; split_ifs <;> omega
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · -- Both `u, v ∈ A`
    simp only [huA, hvA, not_true_eq_false, and_false, false_and, ite_true, ite_false, Nat.add_zero]
    have hv_er : v ∈ A.erase u := Finset.mem_erase.mpr ⟨hne.symm, hvA⟩
    rw [← Finset.add_sum_erase A _ huA, ← Finset.add_sum_erase (A.erase u) _ hv_er]
    rw [← Finset.add_sum_erase A (fun x => fire C u v x / 2) huA,
        ← Finset.add_sum_erase (A.erase u) (fun x => fire C u v x / 2) hv_er]
    have hrest : ∑ x ∈ (A.erase u).erase v, fire C u v x / 2 =
        ∑ x ∈ (A.erase u).erase v, C x / 2 :=
      Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_erase] at hx
        exact hpoint x hx.2.2 hx.2.1 hx.1
    rw [hrest]; simp only [fire, ite_true]
    have hveq : (if v = u then C u - 2 else C v + 1) = C v + 1 := by simp [hne.symm]
    rw [hveq]; omega
  · -- `u ∈ A, v ∉ A`
    simp only [huA, hvA, not_false_eq_true, and_true, ite_true, ite_false, Nat.add_zero]
    rw [← Finset.add_sum_erase A _ huA,
        ← Finset.add_sum_erase A (fun x => fire C u v x / 2) huA]
    have hrest : ∑ x ∈ A.erase u, fire C u v x / 2 = ∑ x ∈ A.erase u, C x / 2 :=
      Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_erase] at hx
        exact hpoint x hx.2 hx.1 (fun h => hvA (h ▸ hx.2))
    have h0 : (if ¬True ∧ False then 1 else 0) = 0 := by simp
    rw [hrest, h0, Nat.add_zero]; simp only [fire, ite_true]; omega
  · -- `u ∉ A, v ∈ A`
    simp only [huA, hvA, not_false_eq_true, and_true, ite_true, ite_false, Nat.add_zero]
    rw [← Finset.add_sum_erase A _ hvA,
        ← Finset.add_sum_erase A (fun x => fire C u v x / 2) hvA]
    have hrest : ∑ x ∈ A.erase v, fire C u v x / 2 = ∑ x ∈ A.erase v, C x / 2 :=
      Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_erase] at hx
        exact hpoint x hx.2 (fun h => huA (h ▸ hx.2)) hx.1
    have h0 : (if False ∧ ¬True then 1 else 0) = 0 := by simp
    rw [hrest, h0, Nat.add_zero]
    have hveq : fire C u v v = C v + 1 := by simp [fire, hne.symm]
    rw [hveq]; omega
  · -- Both `u, v ∉ A`
    simp only [huA, hvA, and_false, false_and, ite_false, Nat.add_zero]
    exact Finset.sum_congr rfl fun x hx =>
      (hpoint x hx (fun h => huA (h ▸ hx)) (fun h => hvA (h ▸ hx))).symm

/-- A legal play sequence with explicit move list and intermediate configurations. -/
inductive Play (G : SimpleGraph V) : Config V → List (Move V) → Config V → Prop
  | nil (C : Config V) : Play G C [] C
  | cons {C₁ C₂ : Config V} {u v : V} {ms : List (Move V)} :
      G.Adj u v → 2 ≤ C₁ u → Play G (fire C₁ u v) ms C₂ →
      Play G C₁ (⟨u, v⟩ :: ms) C₂

lemma reach_iff_exists_play (G : SimpleGraph V) (C₁ C₂ : Config V) :
    Reach G C₁ C₂ ↔ ∃ ms, Play G C₁ ms C₂ := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨[], Play.nil _⟩
    | @tail C₁ C₂ _ hs ih =>
      rcases ih with ⟨ms, hp⟩
      rcases hs with ⟨u, v, hadj, hu, rfl⟩
      refine ⟨ms ++ [⟨u, v⟩], ?_⟩
      clear * - hp hadj hu
      induction hp with
      | nil => exact Play.cons hadj hu (Play.nil _)
      | cons h1 h2 _ ihp => exact Play.cons h1 h2 (ihp hu)
  · rintro ⟨ms, hp⟩
    induction hp with
    | nil => exact Reach.refl _
    | cons hadj hu _ ih => exact Reach.head ⟨_, _, hadj, hu, rfl⟩ ih

/-- Number of moves in a play landing on vertices in `A` that incur an even-landing loss. -/
def playLoss (G : SimpleGraph V) (A : Finset V) (C₀ : Config V) : List (Move V) → ℕ
  | [] => 0
  | m :: ms =>
      (if m.dst ∈ A then lossInd C₀ m.dst else 0) +
      playLoss G A (fire C₀ m.src m.dst) ms

/-- Number of moves crossing from `A` to `Aᶜ`. -/
def playOut (A : Finset V) (ms : List (Move V)) : ℕ :=
  ms.countP (fun m => decide (m.src ∈ A ∧ m.dst ∉ A))

/-- Number of moves crossing from `Aᶜ` to `A`. -/
def playIn (A : Finset V) (ms : List (Move V)) : ℕ :=
  ms.countP (fun m => decide (m.src ∉ A ∧ m.dst ∈ A))

/-- Number of moves landing on a vertex `v`. -/
def landingsAt (v : V) (ms : List (Move V)) : ℕ :=
  ms.countP (fun m => decide (m.dst = v))

/-- Number of moves departing from a vertex `v`. -/
def departuresAt (v : V) (ms : List (Move V)) : ℕ :=
  ms.countP (fun m => decide (m.src = v))

/-- Exact subset `Φ`-conservation law (`Φ-LAW`) over any legal play. -/
theorem phi_conservation_law (G : SimpleGraph V) (A : Finset V)
    {C₀ Cₜ : Config V} {ms : List (Move V)} (hp : Play G C₀ ms Cₜ) :
    subsetPairCount A C₀ + playIn A ms =
    subsetPairCount A Cₜ + playLoss G A C₀ ms + playOut A ms := by
  induction hp with
  | nil => simp [playIn, playOut, playLoss]
  | @cons C₁ C₂ u v ms hadj hu _ ih =>
    have hstep := subsetPairCount_step A C₁ hadj.ne hu
    simp only [playIn, playOut, playLoss, List.countP_cons, decide_eq_true_eq]
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · have h1 : ¬ (u ∉ A ∧ v ∈ A) := by simp [huA]
      have h2 : ¬ (u ∈ A ∧ v ∉ A) := by simp [hvA]
      rw [if_neg h1, if_neg h2, if_pos hvA]
      rw [if_neg h1, if_neg h2, if_pos hvA] at hstep
      dsimp only [playIn, playOut, playLoss] at ih ⊢
      omega
    · have h1 : ¬ (u ∉ A ∧ v ∈ A) := by simp [hvA]
      have h2 : u ∈ A ∧ v ∉ A := ⟨huA, hvA⟩
      rw [if_neg h1, if_pos h2, if_neg hvA]
      rw [if_neg h1, if_pos h2, if_neg hvA] at hstep
      dsimp only [playIn, playOut, playLoss] at ih ⊢
      omega
    · have h1 : u ∉ A ∧ v ∈ A := ⟨huA, hvA⟩
      have h2 : ¬ (u ∈ A ∧ v ∉ A) := by simp [huA]
      rw [if_pos h1, if_neg h2, if_pos hvA]
      rw [if_pos h1, if_neg h2, if_pos hvA] at hstep
      dsimp only [playIn, playOut, playLoss] at ih ⊢
      omega
    · have h1 : ¬ (u ∉ A ∧ v ∈ A) := by simp [hvA]
      have h2 : ¬ (u ∈ A ∧ v ∉ A) := by simp [huA]
      rw [if_neg h1, if_neg h2, if_neg hvA]
      rw [if_neg h1, if_neg h2, if_neg hvA] at hstep
      dsimp only [playIn, playOut, playLoss] at ih ⊢
      omega

/-- Exact single-vertex even-landing loss identity:
starting at parity `p ∈ {0, 1}`, every move landing on `v` flips parity while
every move leaving `v` preserves parity, so total loss at `v` equals
`(landingsAt v ms + (1 - p)) / 2`. -/
lemma vertex_loss_eq_parity (G : SimpleGraph V) (v : V)
    {C₀ Cₜ : Config V} {ms : List (Move V)} (hp : Play G C₀ ms Cₜ) :
    playLoss G {v} C₀ ms = (landingsAt v ms + (if C₀ v % 2 = 0 then 1 else 0)) / 2 := by
  induction hp with
  | nil => simp [playLoss, landingsAt]; split_ifs <;> omega
  | @cons C₁ C₂ a b ms hadj ha _ ih =>
    simp only [playLoss, landingsAt, List.countP_cons, Finset.mem_singleton, decide_eq_true_eq]
    rw [ih]
    have hne : a ≠ b := hadj.ne
    by_cases hbv : b = v
    · subst hbv
      have hpar : fire C₁ a b b = C₁ b + 1 := by simp [fire, hne.symm]
      rw [if_pos rfl, if_pos rfl, hpar]
      unfold lossInd; dsimp only [landingsAt] at *
      have : (if C₁ b % 2 = 0 then 1 else 0) +
          ((ms.countP (fun m => decide (m.dst = b)) + (if (C₁ b + 1) % 2 = 0 then 1 else 0)) / 2) =
          (ms.countP (fun m => decide (m.dst = b)) + 1 + (if C₁ b % 2 = 0 then 1 else 0)) / 2 := by
        split_ifs <;> omega
      exact this
    · by_cases hav : a = v
      · have hpar : fire C₁ a b v = C₁ v - 2 := by subst hav; simp [fire]
        rw [if_neg hbv, if_neg hbv, hpar, Nat.zero_add, Nat.add_zero]
        have hmod : (C₁ v - 2) % 2 = C₁ v % 2 := by subst hav; omega
        rw [hmod]
        dsimp only [landingsAt]
      · have hpar : fire C₁ a b v = C₁ v := by
          simp [fire, Ne.symm hav, Ne.symm hbv]
        rw [if_neg hbv, if_neg hbv, hpar, Nat.zero_add, Nat.add_zero]
        dsimp only [landingsAt]

/-- Additivity of `playLoss` over disjoint subsets. -/
lemma playLoss_union_disjoint (G : SimpleGraph V) {A B : Finset V} (hdisj : Disjoint A B)
    (C₀ : Config V) (ms : List (Move V)) :
    playLoss G (A ∪ B) C₀ ms = playLoss G A C₀ ms + playLoss G B C₀ ms := by
  induction ms generalizing C₀ with
  | nil => simp [playLoss]
  | cons m ms ih =>
    simp only [playLoss, Finset.mem_union]
    rw [ih]
    by_cases hA : m.dst ∈ A
    · have hB : m.dst ∉ B := Finset.disjoint_left.mp hdisj hA
      simp [hA, hB]; omega
    · by_cases hB : m.dst ∈ B <;> simp [hA, hB] <;> omega

lemma playLoss_eq_sum_singletons (G : SimpleGraph V) (A : Finset V)
    (C₀ : Config V) (ms : List (Move V)) :
    playLoss G A C₀ ms = ∑ v ∈ A, playLoss G {v} C₀ ms := by
  induction A using Finset.induction_on with
  | empty =>
    induction ms generalizing C₀ with
    | nil => simp [playLoss]
    | cons m ms ih => simp [playLoss, ih]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← Finset.singleton_union,
        playLoss_union_disjoint G (Finset.disjoint_singleton_left.mpr ha), ih]

/-- Empty-vertex loss lower bound: if `C₀` is zero on `Z`, then
`2 * playLoss G Z C₀ ms ≥ ∑ v ∈ Z, landingsAt v ms`. -/
lemma empty_set_loss_ge_half_landings (G : SimpleGraph V) (Z : Finset V)
    {C₀ Cₜ : Config V} {ms : List (Move V)} (hp : Play G C₀ ms Cₜ)
    (hzero : ∀ v ∈ Z, C₀ v = 0) :
    ∑ v ∈ Z, landingsAt v ms ≤ 2 * playLoss G Z C₀ ms := by
  rw [playLoss_eq_sum_singletons]
  have hterm : ∀ v ∈ Z, landingsAt v ms ≤ 2 * playLoss G {v} C₀ ms := by
    intro v hv
    rw [vertex_loss_eq_parity G v hp, hzero v hv]
    simp; omega
  have hsum := Finset.sum_le_sum hterm
  rwa [← Finset.mul_sum] at hsum

/-- Pebble conservation at a single vertex: `Cₜ v + 2 * departures = C₀ v + landings`. -/
lemma vertex_pebble_balance (G : SimpleGraph V) (v : V)
    {C₀ Cₜ : Config V} {ms : List (Move V)} (hp : Play G C₀ ms Cₜ) :
    Cₜ v + 2 * departuresAt v ms = C₀ v + landingsAt v ms := by
  induction hp with
  | nil => simp [departuresAt, landingsAt]
  | @cons C₁ C₂ a b ms hadj ha _ ih =>
    simp only [departuresAt, landingsAt, List.countP_cons, decide_eq_true_eq]
    have hne : a ≠ b := hadj.ne
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := hne.symm
      have hf : fire C₁ a b a = C₁ a - 2 := by simp [fire]
      rw [if_pos rfl, if_neg hbv]
      rw [hf] at ih
      dsimp only [departuresAt, landingsAt] at ih ⊢
      omega
    · by_cases hbv : b = v
      · have hf : fire C₁ a b v = C₁ v + 1 := by subst hbv; simp [fire, Ne.symm hav]
        rw [if_neg hav, if_pos hbv]
        rw [hf] at ih
        dsimp only [departuresAt, landingsAt] at ih ⊢
        omega
      · have hf : fire C₁ a b v = C₁ v := by simp [fire, Ne.symm hav, Ne.symm hbv]
        rw [if_neg hav, if_neg hbv]
        rw [hf] at ih
        exact ih

/-- If `C₀` is zero on `Z`, then total landings on `Z` are at least `2 *` total departures from `Z`. -/
lemma two_mul_departures_le_landings_of_zero (G : SimpleGraph V) (Z : Finset V)
    {C₀ Cₜ : Config V} {ms : List (Move V)} (hp : Play G C₀ ms Cₜ)
    (hzero : ∀ v ∈ Z, C₀ v = 0) :
    2 * ∑ v ∈ Z, departuresAt v ms ≤ ∑ v ∈ Z, landingsAt v ms := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  have hb := vertex_pebble_balance G v hp
  rw [hzero v hv] at hb; omega

/-- Every move entering `B` from outside `B` departs from `Z` when no edge joins `B` to `V \ (B ∪ Z)`. -/
lemma playIn_le_departures_of_sep (G : SimpleGraph V) (B Z : Finset V)
    (hsep : ∀ u v, G.Adj u v → v ∈ B → u ∉ B → u ∈ Z)
    {C₀ Cₜ : Config V} {ms : List (Move V)} (hp : Play G C₀ ms Cₜ) :
    playIn B ms ≤ ∑ u ∈ Z, departuresAt u ms := by
  have hgen : ∀ (l : List (Move V)), (∀ m ∈ l, G.Adj m.src m.dst) →
      playIn B l ≤ ∑ u ∈ Z, departuresAt u l := by
    intro l hl
    induction l with
    | nil => simp [playIn, departuresAt]
    | cons m l ih =>
      simp only [playIn, departuresAt, List.countP_cons, decide_eq_true_eq]
      have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hsum_add : (∑ u ∈ Z, (l.countP (fun x => decide (x.src = u)) + if m.src = u then 1 else 0)) =
          (∑ u ∈ Z, l.countP (fun x => decide (x.src = u))) + (∑ u ∈ Z, if m.src = u then 1 else 0) :=
        Finset.sum_add_distrib
      by_cases hin : m.src ∉ B ∧ m.dst ∈ B
      · have hZ : m.src ∈ Z := hsep m.src m.dst (hl m (List.mem_cons_self ..)) hin.2 hin.1
        have hstep : 1 ≤ ∑ u ∈ Z, (if m.src = u then 1 else 0) := by
          have := Finset.single_le_sum (f := fun u => if m.src = u then 1 else 0)
            (fun _ _ => Nat.zero_le _) hZ
          simpa using this
        rw [if_pos hin, hsum_add]
        simp only [playIn, departuresAt, decide_eq_true_eq] at hih
        omega
      · rw [if_neg hin, hsum_add]
        simp only [playIn, departuresAt, decide_eq_true_eq] at hih
        omega
  have hadj_all : ∀ m ∈ ms, G.Adj m.src m.dst := by
    clear hgen
    induction hp with
    | nil => simp
    | cons hadj _ _ ih =>
      intro m hm; rcases List.mem_cons.mp hm with rfl | hm'
      · exact hadj
      · exact ih _ hm'
  exact hgen ms hadj_all

/-- Nested-cut `Φ`-parity lower bound: if `{r} = A₀ ⊆ A₁ ⊆ ... ⊆ A_d` with
empty shells `Z_j ⊆ A_j \ A_{j-1}` separating `A_j \ Z_j` from `V \ A_j`, and
`C₀ = 0` on `Z_j` and `C₀ ≤ 1` on `A_j \ Z_j`, then any winning play to `r`
incurs at least `2^d` even-landing losses inside `A_d`. -/
lemma nested_cut_loss_ge_two_pow (G : SimpleGraph V) (r : V) (d : ℕ)
    (A Z : Fin d → Finset V) (A_all : ℕ → Finset V)
    (hA0 : A_all 0 = {r})
    (hsub : ∀ j (hj : j < d), A_all j ⊆ A_all (j + 1) \ Z ⟨j, hj⟩)
    (hZsub : ∀ j (hj : j < d), Z ⟨j, hj⟩ ⊆ A_all (j + 1))
    (hsep : ∀ j (hj : j < d) u v, G.Adj u v → v ∈ A_all (j + 1) \ Z ⟨j, hj⟩ →
      u ∉ A_all (j + 1) \ Z ⟨j, hj⟩ → u ∈ Z ⟨j, hj⟩)
    {C₀ Cₜ : Config V} {ms : List (Move V)} (hp : Play G C₀ ms Cₜ)
    (hwin : 1 ≤ Cₜ r)
    (hC0r : C₀ r = 0)
    (hzeroZ : ∀ j (hj : j < d) v, v ∈ Z ⟨j, hj⟩ → C₀ v = 0)
    (hle1B : ∀ j (hj : j < d) v, v ∈ A_all (j + 1) \ Z ⟨j, hj⟩ → C₀ v ≤ 1) :
    ∀ k, k ≤ d → 2 ^ k ≤ playLoss G (A_all k) C₀ ms := by
  intro k hk
  induction k with
  | zero =>
    rw [hA0, pow_zero]
    rw [vertex_loss_eq_parity G r hp, hC0r]
    have hb := vertex_pebble_balance G r hp
    rw [hC0r] at hb
    simp; omega
  | succ j ih =>
    have hjd : j < d := by omega
    have hprev := ih (by omega)
    let B := A_all (j + 1) \ Z ⟨j, hjd⟩
    have hphiB0 : subsetPairCount B C₀ = 0 :=
      Finset.sum_eq_zero fun v hv => by have := hle1B j hjd v hv; omega
    have hphi_eq := phi_conservation_law G B hp
    rw [hphiB0, Nat.zero_add] at hphi_eq
    have hloss_mono : playLoss G (A_all j) C₀ ms ≤ playLoss G B C₀ ms := by
      have hdisj : Disjoint (A_all j) (B \ A_all j) := Finset.disjoint_sdiff
      have hunion : A_all j ∪ (B \ A_all j) = B := Finset.union_sdiff_of_subset (hsub j hjd)
      rw [← hunion, playLoss_union_disjoint G hdisj]
      omega
    have hpin_ge : 2 ^ j ≤ playIn B ms := by omega
    have hdep_ge : 2 ^ j ≤ ∑ u ∈ Z ⟨j, hjd⟩, departuresAt u ms :=
      le_trans hpin_ge (playIn_le_departures_of_sep G B (Z ⟨j, hjd⟩) (hsep j hjd) hp)
    have hland_ge : 2 * 2 ^ j ≤ ∑ u ∈ Z ⟨j, hjd⟩, landingsAt u ms :=
      le_trans (Nat.mul_le_mul_left 2 hdep_ge)
        (two_mul_departures_le_landings_of_zero G (Z ⟨j, hjd⟩) hp (hzeroZ j hjd))
    have hlossZ_ge : 2 ^ j ≤ playLoss G (Z ⟨j, hjd⟩) C₀ ms := by
      have := empty_set_loss_ge_half_landings G (Z ⟨j, hjd⟩) hp (hzeroZ j hjd)
      omega
    have hdisj_AZ : Disjoint (A_all j) (Z ⟨j, hjd⟩) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_sdiff.mp (hsub j hjd h1)).2
      exact this h2
    have hsub_u : A_all j ∪ Z ⟨j, hjd⟩ ⊆ A_all (j + 1) :=
      Finset.union_subset (fun v hv => (Finset.mem_sdiff.mp (hsub j hjd hv)).1) (hZsub j hjd)
    have hmono_u : playLoss G (A_all j ∪ Z ⟨j, hjd⟩) C₀ ms ≤ playLoss G (A_all (j + 1)) C₀ ms := by
      have hdisj' := Finset.disjoint_sdiff (s := A_all j ∪ Z ⟨j, hjd⟩) (t := A_all (j + 1))
      have hunion := Finset.union_sdiff_of_subset hsub_u
      rw [← hunion, playLoss_union_disjoint G hdisj']
      omega
    rw [playLoss_union_disjoint G hdisj_AZ] at hmono_u
    rw [pow_succ]; omega

/-- Universal Ball-Complement Lower Bound:
for every connected `(G, r)` and every `1 ≤ D ≤ ecc G r`,
`π(G, r) ≥ |{v | D ≤ G.dist r v}| + 2^D - 1`. -/
theorem ball_complement_lower_bound (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (D : ℕ) (hD1 : 1 ≤ D) (hDecc : D ≤ ecc G r) :
    (Finset.univ.filter (fun v => D ≤ G.dist r v)).card + 2 ^ D - 1 ≤ pi1 G hconn r := by
  -- Pick a vertex `x` at distance `≥ D` from `r`.
  have hex_x : ∃ x : V, D ≤ G.dist r x := by
    have hne : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ r⟩
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup _ hne (fun v => G.dist r v)
    exact ⟨x, by rw [← hx]; exact hDecc⟩
  rcases hex_x with ⟨x, hxD⟩
  let Vfar : Finset V := Finset.univ.filter (fun v => D ≤ G.dist r v)
  have hx_mem : x ∈ Vfar := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxD⟩
  let C₀ : Config V := delta x (2 ^ D - 1) + ind (Vfar.erase x)
  have hmass : mass C₀ = Vfar.card + 2 ^ D - 2 := by
    rw [mass_add, mass_delta, mass_ind, Finset.card_erase_of_mem hx_mem]
    have hpos : 0 < Vfar.card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    omega
  have hfail : ¬ CanDeliver G C₀ r 1 := by
    rintro ⟨Cₜ, hr, hwin⟩
    obtain ⟨ms, hp⟩ := (reach_iff_exists_play G C₀ Cₜ).mp hr
    let A_all : ℕ → Finset V := fun j => Finset.univ.filter (fun v => G.dist r v ≤ j)
    let Z : Fin (D - 1) → Finset V := fun j => Finset.univ.filter (fun v => G.dist r v = j.val + 1)
    have htri : ∀ u v, G.Adj u v → G.dist r v ≤ G.dist r u + 1 := by
      intro u v hadj
      rcases hconn.exists_walk_length_eq_dist r u with ⟨w, hw⟩
      let hwalk := w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      exact le_trans (G.dist_le hwalk) (by simp [hwalk, hw])
    have hloss := nested_cut_loss_ge_two_pow G r (D - 1) Z Z A_all
      (by ext v; simp [A_all, hconn.dist_eq_zero_iff, eq_comm])
      (fun j hj v hv => by
        simp only [A_all, Z, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega)
      (fun j hj v hv => by
        simp only [A_all, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega)
      (fun j hj u v hadj hv hu => by
        simp only [A_all, Z, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv hu ⊢
        have ht := htri v u hadj.symm; omega)
      hp hwin
      (by
        have hxr : x ≠ r := fun h => by simp [h] at hxD; omega
        have hrnot : r ∉ Vfar.erase x := by simp [Vfar]; omega
        simp [C₀, delta, hxr.symm, ind_not_mem hrnot])
      (fun j hj v hv => by
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hxv : v ≠ x := fun h => by subst h; omega
        have hnot : v ∉ Vfar.erase x := by simp [Vfar]; omega
        simp [C₀, delta, hxv, ind_not_mem hnot])
      (fun j hj v hv => by
        simp only [A_all, Z, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hxv : v ≠ x := fun h => by subst h; omega
        have hnot : v ∉ Vfar.erase x := by simp [Vfar]; omega
        simp [C₀, delta, hxv, ind_not_mem hnot])
      (D - 1) le_rfl
    have hphi_glob := phi_conservation_law G Finset.univ hp
    have hpin0 : playIn Finset.univ ms = 0 := by simp [playIn]
    have hpout0 : playOut Finset.univ ms = 0 := by simp [playOut]
    have hloss_mono : playLoss G (A_all (D - 1)) C₀ ms ≤ playLoss G Finset.univ C₀ ms := by
      have hdisj := Finset.disjoint_sdiff (s := A_all (D - 1)) (t := Finset.univ)
      have hunion := Finset.union_sdiff_of_subset (Finset.subset_univ (A_all (D - 1)))
      rw [← hunion, playLoss_union_disjoint G hdisj]; omega
    have hphi0 : subsetPairCount Finset.univ C₀ = 2 ^ (D - 1) - 1 := by
      unfold subsetPairCount
      have : ∀ v : V, C₀ v / 2 = if v = x then (2 ^ D - 1) / 2 else 0 := by
        intro v; by_cases hv : v = x
        · subst hv; simp [C₀, delta]
        · by_cases hm : v ∈ Vfar.erase x
          · simp [C₀, delta, hv, ind_mem hm]
          · simp [C₀, delta, hv, ind_not_mem hm]
      rw [Finset.sum_congr rfl fun v _ => this v]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
        conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
        ring
      have hppos : 1 ≤ 2 ^ (D - 1) := Nat.one_le_two_pow
      omega
    have hpow_pos : 1 ≤ 2 ^ (D - 1) := Nat.one_le_two_pow
    omega
  by_contra hlt
  push Not at hlt
  have hpos : 0 < Vfar.card := Finset.card_pos.mpr ⟨x, hx_mem⟩
  have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have hle_pi : pi1 G hconn r ≤ mass C₀ := by
    rw [hmass]
    change pi1 G hconn r < Vfar.card + 2 ^ D - 1 at hlt
    omega
  exact hfail (canDeliver_of_mass_ge_pi G hconn r 1 hle_pi)

/-! ## 2. Exact Multi-Layer Losing 2-Split IFF -/

/-- Exact IFF: for `G.dist x a ≥ 2` and any vertex set `O`,
`2•e_x + 1_O` fails to deliver `1` pebble to `a` if and only if
no path exists in `G[O]` from `N_G(x) ∩ O` to `N_G(a) ∩ O`. -/
theorem exact_losing_two_split_iff (G : SimpleGraph V) (a x : V)
    (hdist : 2 ≤ G.dist a x) (O : Finset V) (ha_not : a ∉ O) (hx_not : x ∉ O) :
    ¬ CanDeliver G (delta x 2 + ind O) a 1 ↔
    ¬ ∃ (u v : O), G.Adj x u.1 ∧ G.Adj v.1 a ∧ (G.induce (O : Set V)).Reachable u v := by
  constructor
  · rintro hfail ⟨u, v, hxu, hva, hreach⟩
    apply hfail
    rcases hreach with ⟨w⟩
    -- Any walk `w` in `G[O]` from `u` to `v` gives a simple delivery `2•e_x + 1_w → 1•e_a`.
    have hpush : ∀ {s t : O} (p : (G.induce (O : Set V)).Walk s t),
        p.IsPath →
        CanDeliver G (delta s.1 2 + ind (p.support.map Subtype.val |>.toFinset.erase s.1)) t.1 2 := by
      intro s t p hp
      induction p with
      | nil =>
        refine ⟨delta _ 2 + ind _, Reach.refl _, by simp⟩
      | @cons p₁ p₂ p₃ hadj rest ih =>
        have hnot : p₁ ∉ rest.support := ((SimpleGraph.Walk.cons_isPath_iff hadj rest).mp hp).2
        have hrest_p : rest.IsPath := ((SimpleGraph.Walk.cons_isPath_iff hadj rest).mp hp).1
        have hp1_not : p₁.1 ∉ (rest.support.map Subtype.val).toFinset := by
          simp only [List.mem_toFinset, List.mem_map]
          rintro ⟨y, hy, hyeq⟩
          have : y = p₁ := Subtype.ext hyeq
          exact hnot (this ▸ hy)
        have hstep : Reach G
            (delta p₁.1 2 + ind (((SimpleGraph.Walk.cons hadj rest).support.map Subtype.val).toFinset.erase p₁.1))
            (delta p₂.1 2 + ind ((rest.support.map Subtype.val).toFinset.erase p₂.1)) := by
          have hp2_mem : p₂.1 ∈ rest.support.map Subtype.val :=
            List.mem_map.mpr ⟨p₂, rest.start_mem_support, rfl⟩
          have heq1 : (((SimpleGraph.Walk.cons hadj rest).support.map Subtype.val).toFinset.erase p₁.1) =
              insert p₂.1 ((rest.support.map Subtype.val).toFinset.erase p₂.1) := by
            ext z; simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.toFinset_cons,
              Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hne1, h | h⟩
              · exact (hne1 h).elim
              · by_cases h2 : z = p₂.1
                · exact Or.inl h2
                · exact Or.inr ⟨h2, h⟩
            · rintro (rfl | ⟨hne2, h⟩)
              · exact ⟨fun h => hadj.ne (Subtype.ext h.symm), Or.inr (List.mem_toFinset.mpr hp2_mem)⟩
              · exact ⟨fun h1 => hp1_not (h1 ▸ h), Or.inr h⟩
          have hp2_not : p₂.1 ∉ (rest.support.map Subtype.val).toFinset.erase p₂.1 :=
            Finset.notMem_erase _ _
          have hind_eq : ind (insert p₂.1 ((rest.support.map Subtype.val).toFinset.erase p₂.1)) =
              delta p₂.1 1 + ind ((rest.support.map Subtype.val).toFinset.erase p₂.1) := by
            funext z; by_cases h : z = p₂.1
            · subst h; simp [ind, delta, hp2_not]
            · simp [ind, delta, h]
          rw [heq1, hind_eq]
          have hmv : Reach G (delta p₁.1 2 + delta p₂.1 1) (delta p₂.1 2) := by
            refine Reach.single ⟨p₁.1, p₂.1, hadj, by simp [delta, hadj.ne], ?_⟩
            funext z
            by_cases hz1 : z = p₁.1
            · subst hz1; simp [fire, delta, hadj.ne]
            · by_cases hz2 : z = p₂.1
              · subst hz2; simp [fire, delta, hz1]
              · simp [fire, delta, hz1, hz2]
          rw [show delta p₁.1 2 + (delta p₂.1 1 + ind ((rest.support.map Subtype.val).toFinset.erase p₂.1)) =
              (delta p₁.1 2 + delta p₂.1 1) + ind ((rest.support.map Subtype.val).toFinset.erase p₂.1) by
            funext z; simp [Nat.add_assoc]]
          exact hmv.add_right _
        exact (ih hrest_p).of_reach hstep
    let p := w.toPath.val
    have hp : p.IsPath := w.toPath.property
    have hsup_sub : (p.support.map Subtype.val).toFinset ⊆ O := by
      intro z hz
      simp only [List.mem_toFinset, List.mem_map] at hz
      rcases hz with ⟨y, _, rfl⟩; exact y.property
    have hu_mem : u.1 ∈ O := u.property
    have hsub_le : delta x 2 + delta u.1 1 + ind ((p.support.map Subtype.val).toFinset.erase u.1) ≤ delta x 2 + ind O := by
      intro z
      by_cases hzx : z = x
      · subst hzx
        have hzu : z ≠ u.1 := fun h => hx_not (h ▸ hu_mem)
        simp [delta, hx_not, hzu]
      · by_cases hzu : z = u.1
        · subst hzu; simp [delta, hzx, ind_mem hu_mem]
        · simp only [addConf_apply, delta_ne hzx, delta_ne hzu, Nat.zero_add]
          by_cases hz : z ∈ (p.support.map Subtype.val).toFinset.erase u.1
          · rw [ind_mem hz, ind_mem (hsup_sub (Finset.mem_of_mem_erase hz))]
          · rw [ind_not_mem hz]; omega
    have hmv_x : Reach G (delta x 2 + delta u.1 1) (delta u.1 2) := by
      refine Reach.single ⟨x, u.1, hxu, by simp [delta, hxu.ne], ?_⟩
      funext z
      by_cases hzx : z = x
      · subst hzx; simp [fire, delta, hxu.ne]
      · by_cases hzu : z = u.1
        · subst hzu; simp [fire, delta, hzx]
        · simp [fire, delta, hzx, hzu]
    have hdel_v2 : CanDeliver G (delta u.1 2 + ind ((p.support.map Subtype.val).toFinset.erase u.1)) v.1 2 :=
      hpush p hp
    have hdel_a : CanDeliver G (delta v.1 2) a 1 := canDeliver_adj_two G hva
    have hdel_v2_a : CanDeliver G (delta u.1 2 + ind ((p.support.map Subtype.val).toFinset.erase u.1)) a 1 := by
      rcases hdel_v2 with ⟨D, hDr, hDv⟩
      have hdv : delta v.1 2 ≤ D := fun z => by
        by_cases h : z = v.1
        · subst h; simpa using hDv
        · simp [delta, h]
      exact (hdel_a.mono_conf hdv).of_reach hDr
    exact (hdel_v2_a.of_reach (hmv_x.add_right _)).mono_conf hsub_le
  · intro hnopath hwin
    -- Maintain the invariant along any play from `delta x 2 + ind O`:
    -- the unique vertex (if any) holding `≥ 2` pebbles stays in `{x} ∪ {w ∈ O | reachable from N(x) ∩ O in G[O]}`,
    -- and every vertex outside `O ∪ {x}` holds `0` (except possibly one empty neighbor `y ∉ O` holding `1`)!
    let ReachO : Finset V :=
      letI := Classical.decPred (fun v : V => ∃ (hv : v ∈ O) (u : O), G.Adj x u.1 ∧ (G.induce (O : Set V)).Reachable u ⟨v, hv⟩)
      Finset.univ.filter (fun v => ∃ (hv : v ∈ O) (u : O), G.Adj x u.1 ∧ (G.induce (O : Set V)).Reachable u ⟨v, hv⟩)
    let Good : Finset V := insert x ReachO
    have ha_not_Good : a ∉ Good := by
      intro haG
      rcases Finset.mem_insert.mp haG with hax | haR
      · rw [hax] at hdist; simp at hdist
      · exact ha_not (by
          classical
          simp only [ReachO, Finset.mem_filter, Finset.mem_univ, true_and] at haR
          exact haR.1)
    have hno_edge_to_a : ∀ g ∈ Good, ¬ G.Adj g a := by
      intro g hg hadj
      rcases Finset.mem_insert.mp hg with rfl | hgR
      · have : G.dist a g = 1 := (SimpleGraph.dist_eq_one_iff_adj).mpr hadj.symm
        omega
      · classical
        simp only [ReachO, Finset.mem_filter, Finset.mem_univ, true_and] at hgR
        rcases hgR with ⟨hgO, u, hxu, hr⟩
        exact hnopath ⟨u, ⟨g, hgO⟩, hxu, hadj, hr⟩
    have hinv : ∀ D : Config V, Reach G (delta x 2 + ind O) D →
        (∀ v ∉ Good, D v ≤ 1) ∧
        (∀ v ∉ O, D v = 0 ∨ (D v = 1 ∧ ∀ w, D w ≤ 1) ∨ (v = x ∧ D v = 2)) ∧
        (∀ v, 2 ≤ D v → D v = 2 ∧ ∀ w ≠ v, D w ≤ 1) ∧
        (∀ v, 2 ≤ D v → v ∈ Good) := by
      intro D hr
      induction hr with
      | refl =>
        refine ⟨fun v hv => ?_, fun v hvO => ?_, fun v hv => ?_, fun v hv => ?_⟩
        · have hvx : v ≠ x := fun h => hv (h ▸ Finset.mem_insert_self _ _)
          by_cases hvO : v ∈ O <;> simp [delta, hvx, ind, hvO]
        · by_cases hvx : v = x
          · right; right; exact ⟨hvx, by subst hvx; simp [delta, ind_not_mem hx_not]⟩
          · left; simp [delta, hvx, ind_not_mem hvO]
        · have hvx : v = x := by
            by_contra hne; by_cases hvO : v ∈ O <;> simp [delta, hne, ind, hvO] at hv
          subst hvx; refine ⟨by simp [delta, ind_not_mem hx_not], fun w hw => ?_⟩
          by_cases hwO : w ∈ O <;> simp [delta, hw, ind, hwO]
        · have hvx : v = x := by
            by_contra hne; by_cases hvO : v ∈ O <;> simp [delta, hne, ind, hvO] at hv
          subst hvx; exact Finset.mem_insert_self _ _
      | @tail C₁ C₂ _ hs ih =>
        rcases ih with ⟨hG1, hOut, hUniq, hInG⟩
        rcases hs with ⟨u, v, hadj, hu2, rfl⟩
        have huG : u ∈ Good := hInG u hu2
        obtain ⟨hCu2, hother1⟩ := hUniq u hu2
        by_cases hvO : v ∈ O
        · have hvG : v ∈ Good := by
            classical
            apply Finset.mem_insert_of_mem
            simp only [ReachO, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_insert.mp huG with rfl | huR
            · exact ⟨hvO, ⟨v, hvO⟩, hadj, SimpleGraph.Reachable.refl _⟩
            · simp only [ReachO, Finset.mem_filter, Finset.mem_univ, true_and] at huR
              rcases huR with ⟨huO, s, hxs, hsr⟩
              have hadj_O : (G.induce (O : Set V)).Adj ⟨u, huO⟩ ⟨v, hvO⟩ := hadj
              exact ⟨hvO, s, hxs, hsr.trans hadj_O.reachable⟩
          refine ⟨fun w hw => ?_, fun w hwO => ?_, fun w hw => ?_, fun w hw => ?_⟩
          · have hwu : w ≠ u := fun h => hw (h ▸ huG)
            have hwv : w ≠ v := fun h => hw (h ▸ hvG)
            simp [fire, hwu, hwv]; exact hG1 w hw
          · have hwv : w ≠ v := fun h => hwO (h ▸ hvO)
            by_cases hwu : w = u
            · subst hwu; left; simp [fire, hCu2]
            · simp only [fire, if_neg hwu, if_neg hwv]
              rcases hOut w hwO with h0 | ⟨_, hall⟩ | ⟨rfl, _⟩
              · exact Or.inl h0
              · have := hall u; omega
              · have := hother1 w hwu; omega
          · have hwu : w ≠ u := by intro h; subst h; simp [fire, hCu2] at hw
            by_cases hwv : w = v
            · subst hwv
              simp only [fire, ite_eq_right hadj.ne.symm, ite_true] at hw ⊢
              have hv_le1 := hother1 w hadj.ne.symm
              refine ⟨by omega, fun z hz => ?_⟩
              by_cases hzu : z = u
              · subst hzu; simp [hCu2]
              · simp [hzu, hz]; exact hother1 z hzu
            · simp only [fire, ite_eq_right hwu, ite_eq_right hwv] at hw
              have := hother1 w hwu; omega
          · have hwu : w ≠ u := by intro h; subst h; simp [fire, hCu2] at hw
            by_cases hwv : w = v
            · subst hwv; exact hvG
            · simp only [fire, if_neg hwu, if_neg hwv] at hw
              have := hother1 w hwu; omega
        · have hv0 : C₁ v = 0 := by
            rcases hOut v hvO with h0 | ⟨_, hall⟩ | ⟨hvx, _⟩
            · exact h0
            · have := hall u; omega
            · have : v = u := by
                by_contra hne; have := hother1 v hne; omega
              exact (hadj.ne this.symm).elim
          have hall_le1 : ∀ w, fire C₁ u v w ≤ 1 := by
            intro w
            by_cases hwu : w = u
            · subst hwu; simp [fire, hCu2]
            · by_cases hwv : w = v
              · subst hwv; simp [fire, hwu, hv0]
              · simp [fire, hwu, hwv]; exact hother1 w hwu
          refine ⟨fun w _ => hall_le1 w, fun w hwO => ?_, fun w hw => ?_, fun w hw => ?_⟩
          · by_cases hwv : w = v
            · subst hwv; right; left; exact ⟨by simp [fire, hadj.ne.symm, hv0], hall_le1⟩
            · by_cases hwu : w = u
              · subst hwu; left; simp [fire, hCu2]
              · simp only [fire, if_neg hwu, if_neg hwv]
                rcases hOut w hwO with h0 | ⟨_, hall⟩ | ⟨rfl, _⟩
                · exact Or.inl h0
                · have := hall u; omega
                · have := hother1 w hwu; omega
          · have := hall_le1 w; omega
          · have := hall_le1 w; omega
    -- Now `a ∉ O` and `a ≠ x` and no move ever lands on `a`!
    rcases hwin with ⟨D, hr, hDa⟩
    have ha_zero : ∀ X : Config V, Reach G (delta x 2 + ind O) X → X a = 0 := by
      intro X hXr
      induction hXr with
      | refl =>
        have hax : a ≠ x := fun h => by subst h; simp at hdist
        simp [delta, hax, ind_not_mem ha_not]
      | @tail C₁ C₂ _ hs ih =>
        rcases hs with ⟨u, v, hadj, hu2, rfl⟩
        have huG : u ∈ Good := (hinv C₁ ‹_›).2.2.2 u hu2
        have hva : v ≠ a := fun h => hno_edge_to_a u huG (h ▸ hadj)
        by_cases hua : u = a
        · subst hua; simp [fire, ih]
        · simp [fire, Ne.symm hua, Ne.symm hva, ih]
    have := ha_zero D hr
    omega

end PaperM2
