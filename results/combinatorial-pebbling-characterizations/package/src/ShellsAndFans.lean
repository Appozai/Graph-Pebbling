import PebblingCore

/-!
# ShellsAndFans: Multi-Output Fan Two-Inequality Theorem, Weighted Path Extra Stock,
# Backward Demands, Clipped Shell Potential, and Equality-Shell Characterization

Proves:
1. Multi-output fan two-inequality theorem & exact source packet count.
2. Closed weighted path extra-stock formula summing `0 ≤ j < ℓ`.
3. Backward demand equivalence & ancestry extraction.
4. Nonlinear clipped shell potential `P_h` monotonicity.
5. Equality-shell rootward-only necessity & class quotient formula `G(M_0)`.
-/

namespace PaperY

open scoped BigOperators

/-!
## 1. Multi-Output Fan Two-Inequality Theorem
-/

section MultiOutputFan

variable {L Z : Type*} [Fintype L] [Fintype Z] [DecidableEq L] [DecidableEq Z]

/-- Exact minimum source-packet cost for a uniform fan `s → L → Z` with direct arcs `s → J`.
    Here `D = ∑ ℓ, C ℓ / 2`, `O = #{ℓ | C ℓ % 2 = 1}`, `B = ∑ j, b j`, `Q = ∑ j ∉ J, b j`. -/
def fanMinPackets (D O B Q : ℕ) : ℕ := (B - D) + (Q - (D + O))

/-- **Multi-Output Fan Two-Inequality Theorem**:
    A uniform fan with nonempty leaf set `L`, source packet budget `A`, leaf stocks `c : L → ℕ`,
    direct-port subset `J : Finset Z`, and nonnegative integer demand `b : Z → ℕ`
    can realize `b` via integer leaf outputs `t : L → ℕ` and direct source outputs `dir : ℕ`
    (with total source packet cost `dir + ∑ ℓ, (2 * t ℓ - c ℓ) ≤ A` and `dir ≤ ∑ j ∈ J, b j`,
    `dir + ∑ ℓ, t ℓ = ∑ j, b j`) if and only if
    `B ≤ D + A` and `B + Q ≤ 2 * D + O + A`. -/
theorem fan_two_facet_iff {L Z : Type*} [Fintype L] [Fintype Z]
    [DecidableEq L] [DecidableEq Z] [Nonempty L]
    (c : L → ℕ) (J : Finset Z) (b : Z → ℕ) (A : ℕ) :
    let D := ∑ l : L, c l / 2
    let O := (Finset.univ.filter fun l : L => c l % 2 = 1).card
    let B := ∑ j : Z, b j
    let Q := ∑ j ∈ Finset.univ \ J, b j
    (∃ (t : L → ℕ) (dir : ℕ),
      dir ≤ ∑ j ∈ J, b j ∧
      dir + ∑ l : L, t l = B ∧
      dir + ∑ l : L, (2 * t l - c l) ≤ A) ↔
    (B ≤ D + A ∧ B + Q ≤ 2 * D + O + A) := by
  intro D O B Q
  have hQ_eq : B = (∑ j ∈ J, b j) + Q := by
    have h := Finset.sum_sdiff (f := b) (Finset.subset_univ J)
    change ∑ j ∈ Finset.univ \ J, b j + ∑ j ∈ J, b j = ∑ j : Z, b j at h
    omega
  have hO_eq : O = ∑ l : L, c l % 2 := by
    change (Finset.univ.filter fun l : L => c l % 2 = 1).card = ∑ l : L, c l % 2
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun l _ => by
      split_ifs with h <;> omega
  constructor
  · rintro ⟨t, dir, hdir_le, hsum_eq, hcost⟩
    have hT_ge_Q : Q ≤ ∑ l : L, t l := by omega
    have hleaf1 : ∑ l : L, t l ≤ D + ∑ l : L, (2 * t l - c l) := by
      change ∑ l : L, t l ≤ ∑ l : L, c l / 2 + ∑ l : L, (2 * t l - c l)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l _ => by omega
    have hleaf2 : 2 * ∑ l : L, t l ≤ 2 * D + O + ∑ l : L, (2 * t l - c l) := by
      rw [hO_eq]
      change 2 * ∑ l : L, t l ≤ 2 * ∑ l : L, c l / 2 + ∑ l : L, c l % 2 + ∑ l : L, (2 * t l - c l)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l _ => by omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    let T := if Q ≤ D then min B D else Q
    let dir := B - T
    have hdir_le : dir ≤ ∑ j ∈ J, b j := by
      dsimp only [dir, T]; split_ifs <;> omega
    have hpass : ∀ (S : Finset L) (m : ℕ) (cap : L → ℕ),
        ∃ t : L → ℕ, (∀ l ∈ S, t l ≤ cap l) ∧ ∑ l ∈ S, t l = min m (∑ l ∈ S, cap l) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro m cap; exact ⟨fun _ => 0, by simp, by simp⟩
      | @insert l0 R hl0 ih =>
        intro m cap
        let tl0 := min m (cap l0)
        obtain ⟨tR, htR_le, htR_sum⟩ := ih (m - tl0) cap
        refine ⟨fun l => if l = l0 then tl0 else tR l, ?_, ?_⟩
        · intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hR
          · simp [tl0]
          · simp [show l ≠ l0 from fun h => hl0 (h ▸ hR), htR_le l hR]
        · rw [Finset.sum_insert hl0, Finset.sum_insert hl0]
          simp only [ite_true]
          have hc : ∑ l ∈ R, (if l = l0 then tl0 else tR l) = ∑ l ∈ R, tR l :=
            Finset.sum_congr rfl fun l hl => if_neg (fun (h : l = l0) => hl0 (h ▸ hl))
          rw [hc, htR_sum]; omega
    by_cases hTD : T ≤ D
    · obtain ⟨t1, ht1_le, ht1_sum⟩ := hpass Finset.univ T (fun l => c l / 2)
      change ∑ l : L, t1 l = min T D at ht1_sum
      refine ⟨t1, dir, hdir_le, by rw [ht1_sum]; dsimp only [dir, T] at hTD ⊢; split_ifs at hTD ⊢ <;> omega, ?_⟩
      have hcost0 : ∑ l : L, (2 * t1 l - c l) = 0 :=
        Finset.sum_eq_zero fun l _ => by
          have := ht1_le l (Finset.mem_univ l); omega
      rw [hcost0, add_zero]
      dsimp only [dir, T] at hTD ⊢; split_ifs at hTD ⊢ <;> omega
    · by_cases hTDO : T ≤ D + O
      · obtain ⟨t2, ht2_le, ht2_sum⟩ := hpass Finset.univ (T - D) (fun l => c l % 2)
        rw [← hO_eq] at ht2_sum
        let t : L → ℕ := fun l => c l / 2 + t2 l
        refine ⟨t, dir, hdir_le, ?_, ?_⟩
        · have hts : ∑ l : L, t l = D + ∑ l : L, t2 l := Finset.sum_add_distrib
          rw [hts, ht2_sum]; dsimp only [dir, T] at hTD hTDO ⊢; split_ifs at hTD hTDO ⊢ <;> omega
        · have hcost_le : ∑ l : L, (2 * t l - c l) ≤ ∑ l : L, t2 l :=
            Finset.sum_le_sum fun l _ => by
              have := ht2_le l (Finset.mem_univ l); dsimp only [t]; omega
          rw [ht2_sum] at hcost_le
          have hT_eq : T = Q := by dsimp only [T] at hTD ⊢; split_ifs at hTD ⊢ <;> omega
          have hdir_eq : dir = B - Q := by dsimp only [dir]; rw [hT_eq]
          rw [hT_eq] at hcost_le hTDO
          omega
      · -- `T > D + O`: saturate all free and odd slots, put `rem = T - (D + O)` on arbitrary `l0 : L`.
        obtain ⟨l0⟩ := ‹Nonempty L›
        let rem := T - (D + O)
        let t : L → ℕ := fun l => c l / 2 + c l % 2 + (if l = l0 then rem else 0)
        refine ⟨t, dir, hdir_le, ?_, ?_⟩
        · have hts : ∑ l : L, t l = D + O + rem := by
            simp only [t, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [← hO_eq]
          rw [hts]; dsimp only [rem, dir, T] at hTD hTDO ⊢; split_ifs at hTD hTDO ⊢ <;> omega
        · have hcost_eq : ∑ l : L, (2 * t l - c l) = O + 2 * rem := by
            have hpt : ∀ l : L, 2 * t l - c l = c l % 2 + 2 * (if l = l0 then rem else 0) := by
              intro l; dsimp only [t]; split_ifs <;> omega
            rw [Finset.sum_congr rfl fun l _ => hpt l, Finset.sum_add_distrib, ← hO_eq,
                ← Finset.mul_sum, Finset.sum_ite_eq']
            simp
          rw [hcost_eq]
          dsimp only [rem, dir, T] at hTD hTDO ⊢; split_ifs at hTD hTDO ⊢ <;> omega

end MultiOutputFan

/-!
## 2. Closed Weighted Path Extra-Stock Formula
-/

section WeightedPath

/-- Recursive backward extra-stock demand along a path with stocks `cs = [C(v₀), ..., C(v_{ℓ-1})]`
    to deliver `p` new packets to `v_ℓ` (sink initial stock excluded). -/
def pathExtraRec : List ℕ → ℕ → ℕ
  | [], p => p
  | c :: rest, p => 2 * pathExtraRec rest p - c

/-- Closed-form binary weighted sum `∑_{0 ≤ j < ℓ} 2^j * C(v_j)`. -/
def weightedSum : List ℕ → ℕ
  | [] => 0
  | c :: rest => c + 2 * weightedSum rest

/-- **Exact Weighted Path Extra-Stock Formula**.
    Note the sum runs over `0 ≤ j < ℓ`, explicitly including `C(v₀)`. -/
theorem path_extra_stock_exact (cs : List ℕ) (p : ℕ) :
    pathExtraRec cs p = 2 ^ cs.length * p - weightedSum cs := by
  induction cs with
  | nil => simp [pathExtraRec, weightedSum]
  | cons c rest ih =>
    simp only [pathExtraRec, weightedSum, List.length_cons, pow_succ', Nat.mul_assoc]
    rw [ih]
    omega

/-- Explicit `Finset.range` version of the weighted sum for `c : ℕ → ℕ` and length `ℓ`. -/
lemma weightedSum_ofFn (c : ℕ → ℕ) (ℓ : ℕ) :
    weightedSum ((List.range ℓ).map c) = ∑ j ∈ Finset.range ℓ, 2 ^ j * c j := by
  induction ℓ generalizing c with
  | zero => simp [weightedSum]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, weightedSum]
    simp only [Function.comp_def]
    rw [ih (fun j => c (j + 1)), Finset.sum_range_succ']
    simp only [pow_zero, Nat.one_mul, Nat.add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring

end WeightedPath

/-!
## 3. Backward Demand & Ancestry Extraction
-/

section BackwardDemands

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Backward demand operator for a single directed move `e = (u, v)`. -/
def backStep (e : V × V) (d : Board V) : Board V :=
  fun w =>
    if w = e.1 then d e.1 + 2
    else if w = e.2 then d e.2 - 1
    else d w

/-- Backward demand operator for a finite ordered move list `P`. -/
def backProg : List (V × V) → Board V → Board V
  | [], d => d
  | e :: rest, d => backStep e (backProg rest d)

/-- Executing a fixed ordered move list `P` legally from `C` and ending at `≥ d`. -/
def ExecValid (P : List (V × V)) (C d : Board V) : Prop :=
  match P with
  | [] => Dom C d
  | e :: rest =>
      e.1 ≠ e.2 ∧ 2 ≤ C e.1 ∧
      ExecValid rest (fun w =>
        if w = e.1 then C e.1 - 2
        else if w = e.2 then C e.2 + 1
        else C w) d

/-- **Theorem 12(a)**:
    Executing a fixed loopless move list `P` legally from `C` and ending at `≥ d`
    is equivalent to `C ≥ R_P(d)`. -/
theorem backward_demand_iff (P : List (V × V)) (hno : ∀ e ∈ P, e.1 ≠ e.2)
    (C d : Board V) :
    ExecValid P C d ↔ Dom C (backProg P d) := by
  induction P generalizing C with
  | nil => simp [ExecValid, backProg]
  | cons e rest ih =>
    have hne : e.1 ≠ e.2 := hno e (by simp)
    have hno' : ∀ x ∈ rest, x.1 ≠ x.2 := fun x hx => hno x (by simp [hx])
    simp only [ExecValid, backProg]
    constructor
    · rintro ⟨_, hge, hrest⟩
      have hd := (ih hno' _).mp hrest
      intro w
      have hw := hd w
      have hu := hd e.1
      have hv := hd e.2
      by_cases hwu : w = e.1
      · subst hwu; simp [backStep] at hu ⊢; omega
      · by_cases hwv : w = e.2
        · subst hwv; simp [backStep, hne.symm] at hv ⊢; omega
        · simp [backStep, hwu, hwv] at hw ⊢; omega
    · intro hdom
      have hu := hdom e.1
      have hge : 2 ≤ C e.1 := by simp [backStep] at hu; omega
      refine ⟨hne, hge, (ih hno' _).mpr fun w => ?_⟩
      have hw := hdom w
      by_cases hwu : w = e.1
      · subst hwu; simp [backStep] at hw ⊢; omega
      · by_cases hwv : w = e.2
        · subst hwv; simp [backStep, hne.symm] at hw ⊢; omega
        · simp [backStep, hwu, hwv] at hw ⊢; omega

/-- Composition law `R_{P ++ Q}(d) = R_P(R_Q(d))`. -/
theorem backProg_append (P Q : List (V × V)) (d : Board V) :
    backProg (P ++ Q) d = backProg P (backProg Q d) := by
  induction P with
  | nil => rfl
  | cons e rest ih => simp [backProg, ih]

/-- **Ancestry Extraction Theorem**:
    Retaining a move `(u, v)` iff the current backward demand at `v` is positive
    yields a subsequence `Q` with `R_Q(d) ≤ R_P(d)` componentwise. -/
def extractAncestry : List (V × V) → Board V → List (V × V) × Board V
  | [], d => ([], d)
  | e :: rest, d =>
      let (Q, A) := extractAncestry rest d
      if 0 < A e.2 then (e :: Q, backStep e A) else (Q, A)

lemma backStep_mono (e : V × V) {d₁ d₂ : Board V} (h : Dom d₂ d₁) :
    Dom (backStep e d₂) (backStep e d₁) := by
  intro w
  have hw := h w
  unfold backStep
  by_cases hwu : w = e.1
  · simp only [if_pos hwu]; have := h e.1; omega
  · by_cases hwv : w = e.2
    · simp only [if_neg hwu, if_pos hwv]; have := h e.2; omega
    · simp only [if_neg hwu, if_neg hwv]; exact hw

theorem ancestry_extract_sound (P : List (V × V)) (d : Board V) :
    backProg (extractAncestry P d).1 d = (extractAncestry P d).2 ∧
    Dom (backProg P d) (extractAncestry P d).2 := by
  induction P with
  | nil => simp [extractAncestry, backProg, Dom]
  | cons e rest ih =>
    simp only [extractAncestry, backProg]
    generalize hgen : extractAncestry rest d = res at ih ⊢
    rcases res with ⟨Q, A⟩
    dsimp only at ih ⊢
    obtain ⟨heq, hdom⟩ := ih
    by_cases hpos : 0 < A e.2
    · simp only [if_pos hpos, backProg, heq]
      exact ⟨trivial, backStep_mono e hdom⟩
    · simp only [if_neg hpos]
      refine ⟨heq, fun w => ?_⟩
      have hw := hdom w
      unfold backStep
      by_cases hwu : w = e.1
      · simp only [if_pos hwu]; have h1 := hdom e.1; rw [hwu]; omega
      · by_cases hwv : w = e.2
        · simp only [if_neg hwu, if_pos hwv]; rw [hwv]; omega
        · simp only [if_neg hwu, if_neg hwv]; exact hw

end BackwardDemands

/-!
## 4. Nonlinear Clipped Shell Potential
-/

section ClippedShellPotential

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The clipped shell potential `P_h(C)` scaled by `2^(M - h)` (avoiding fractions)
    for any `M ≥ h` bounding `G.dist v r`. -/
noncomputable def shellPotScaled (G : SimpleGraph V) (r : V) (h M : ℕ) (C : Board V) : ℕ :=
  ∑ v : V,
    if G.dist v r < h then C v * 2 ^ (M - 1 - G.dist v r)
    else if G.dist v r = h then (C v - 1) * 2 ^ (M - h)
    else C v * 2 ^ (M - G.dist v r)

private noncomputable def spTerm (G : SimpleGraph V) (r : V) (h M : ℕ) (v : V) (c : ℕ) : ℕ :=
  if G.dist v r < h then c * 2 ^ (M - 1 - G.dist v r)
  else if G.dist v r = h then (c - 1) * 2 ^ (M - h)
  else c * 2 ^ (M - G.dist v r)

/-- **Theorem 23**: Every legal ordinary pebbling move weakly decreases
    the clipped shell potential `P_h(C)`. -/
theorem clipped_shell_potential_step_le (G : SimpleGraph V) (r : V) (h M : ℕ)
    (hconn : G.Connected) (hh : 1 ≤ h) (hM : ∀ v : V, G.dist v r ≤ M) (hhM : h ≤ M)
    {C C' : Board V} (hstep : Step G C C') :
    shellPotScaled G r h M C' ≤ shellPotScaled G r h M C := by
  cases hstep with
  | @move u v hadj hge =>
    have hne : u ≠ v := G.ne_of_adj hadj
    have hd_uv : G.dist u r ≤ G.dist v r + 1 := adj_dist_le_add_one G hconn r hadj
    have hd_vu : G.dist v r ≤ G.dist u r + 1 := adj_dist_le_add_one G hconn r hadj.symm
    have hsum_eq : ∀ f : V → ℕ,
        ∑ w : V, f w = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
      intro f
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv_mem]
      omega
    change ∑ w : V, spTerm G r h M w
        (if w = u then C u - 2 else if w = v then C v + 1 else C w) ≤
      ∑ w : V, spTerm G r h M w (C w)
    rw [hsum_eq, hsum_eq]
    have htail : ∑ w ∈ (Finset.univ.erase u).erase v,
        spTerm G r h M w (if w = u then C u - 2 else if w = v then C v + 1 else C w) =
        ∑ w ∈ (Finset.univ.erase u).erase v, spTerm G r h M w (C w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1, (Finset.mem_erase.mp hw).1]
    rw [htail]
    simp only [ite_true, if_neg hne.symm]
    suffices hpair : spTerm G r h M u (C u - 2) + spTerm G r h M v (C v + 1) ≤
        spTerm G r h M u (C u) + spTerm G r h M v (C v) by omega
    have huM := hM u
    have hvM := hM v
    unfold spTerm
    -- Case analysis on `dist u r` and `dist v r` relative to `h`.
    by_cases hu_lt : G.dist u r < h
    · by_cases hv_lt : G.dist v r < h
      · simp only [if_pos hu_lt, if_pos hv_lt]
        have hexp : M - 1 - G.dist v r ≤ (M - 1 - G.dist u r) + 1 := by omega
        have hw : 2 ^ (M - 1 - G.dist v r) ≤ 2 * 2 ^ (M - 1 - G.dist u r) := by
          calc 2 ^ (M - 1 - G.dist v r) ≤ 2 ^ ((M - 1 - G.dist u r) + 1) :=
                Nat.pow_le_pow_right (by omega) hexp
            _ = 2 * 2 ^ (M - 1 - G.dist u r) := by rw [pow_succ, Nat.mul_comm]
        have hmu : (C u - 2) * 2 ^ (M - 1 - G.dist u r) + 2 * 2 ^ (M - 1 - G.dist u r) =
            C u * 2 ^ (M - 1 - G.dist u r) := by
          calc _ = ((C u - 2) + 2) * 2 ^ (M - 1 - G.dist u r) := by ring
            _ = _ := by rw [Nat.sub_add_cancel hge]
        have hmv : (C v + 1) * 2 ^ (M - 1 - G.dist v r) =
            C v * 2 ^ (M - 1 - G.dist v r) + 2 ^ (M - 1 - G.dist v r) := by ring
        omega
      · have hv_eq : G.dist v r = h := by omega
        simp only [if_pos hu_lt, if_neg hv_lt, if_pos hv_eq]
        have hu_eq : G.dist u r = h - 1 := by omega
        have heq_p : M - 1 - G.dist u r = M - h := by omega
        rw [heq_p]
        have hmu : (C u - 2) * 2 ^ (M - h) + 2 * 2 ^ (M - h) = C u * 2 ^ (M - h) := by
          calc _ = ((C u - 2) + 2) * 2 ^ (M - h) := by ring
            _ = _ := by rw [Nat.sub_add_cancel hge]
        have hmv : ((C v + 1) - 1) * 2 ^ (M - h) ≤ (C v - 1) * 2 ^ (M - h) + 2 ^ (M - h) := by
          have : (C v + 1) - 1 ≤ (C v - 1) + 1 := by omega
          calc _ ≤ ((C v - 1) + 1) * 2 ^ (M - h) := Nat.mul_le_mul_right _ this
            _ = _ := by ring
        omega
    · by_cases hu_eq : G.dist u r = h
      · by_cases hv_lt : G.dist v r < h
        · simp only [if_neg hu_lt, if_pos hu_eq, if_pos hv_lt]
          have hv_eq : G.dist v r = h - 1 := by omega
          have heq_p : M - 1 - G.dist v r = M - h := by omega
          rw [heq_p]
          have hmu : ((C u - 2) - 1) * 2 ^ (M - h) + 2 ^ (M - h) ≤ (C u - 1) * 2 ^ (M - h) := by
            have : (C u - 2) - 1 + 1 ≤ C u - 1 := by omega
            calc _ = ((C u - 2) - 1 + 1) * 2 ^ (M - h) := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ this
          have hmv : (C v + 1) * 2 ^ (M - h) = C v * 2 ^ (M - h) + 2 ^ (M - h) := by ring
          omega
        · by_cases hv_eq : G.dist v r = h
          · simp only [if_neg hu_lt, if_pos hu_eq, if_neg hv_lt, if_pos hv_eq]
            have hmu : ((C u - 2) - 1) * 2 ^ (M - h) + 2 ^ (M - h) ≤ (C u - 1) * 2 ^ (M - h) := by
              have : (C u - 2) - 1 + 1 ≤ C u - 1 := by omega
              calc _ = ((C u - 2) - 1 + 1) * 2 ^ (M - h) := by ring
                _ ≤ _ := Nat.mul_le_mul_right _ this
            have hmv : ((C v + 1) - 1) * 2 ^ (M - h) ≤ (C v - 1) * 2 ^ (M - h) + 2 ^ (M - h) := by
              have : (C v + 1) - 1 ≤ (C v - 1) + 1 := by omega
              calc _ ≤ ((C v - 1) + 1) * 2 ^ (M - h) := Nat.mul_le_mul_right _ this
                _ = _ := by ring
            omega
          · simp only [if_neg hu_lt, if_pos hu_eq, if_neg hv_lt, if_neg hv_eq]
            have hv_eq2 : G.dist v r = h + 1 := by omega
            have hpow : 2 ^ (M - h) = 2 * 2 ^ (M - G.dist v r) := by
              have : M - h = (M - G.dist v r) + 1 := by omega
              rw [this, pow_succ, Nat.mul_comm]
            have hmu : ((C u - 2) - 1) * 2 ^ (M - h) + 2 ^ (M - h) ≤ (C u - 1) * 2 ^ (M - h) := by
              have : (C u - 2) - 1 + 1 ≤ C u - 1 := by omega
              calc _ = ((C u - 2) - 1 + 1) * 2 ^ (M - h) := by ring
                _ ≤ _ := Nat.mul_le_mul_right _ this
            have hmv : (C v + 1) * 2 ^ (M - G.dist v r) =
                C v * 2 ^ (M - G.dist v r) + 2 ^ (M - G.dist v r) := by ring
            omega
      · -- `dist u r > h`
        have hv_not_lt : ¬G.dist v r < h := by omega
        by_cases hv_eq : G.dist v r = h
        · simp only [if_neg hu_lt, if_neg hu_eq, if_neg hv_not_lt, if_pos hv_eq]
          have hu_eq2 : G.dist u r = h + 1 := by omega
          have hpow : 2 ^ (M - h) = 2 * 2 ^ (M - G.dist u r) := by
            have : M - h = (M - G.dist u r) + 1 := by omega
            rw [this, pow_succ, Nat.mul_comm]
          have hmu : (C u - 2) * 2 ^ (M - G.dist u r) + 2 * 2 ^ (M - G.dist u r) =
              C u * 2 ^ (M - G.dist u r) := by
            calc _ = ((C u - 2) + 2) * 2 ^ (M - G.dist u r) := by ring
              _ = _ := by rw [Nat.sub_add_cancel hge]
          have hmv : ((C v + 1) - 1) * 2 ^ (M - h) ≤ (C v - 1) * 2 ^ (M - h) + 2 ^ (M - h) := by
            have : (C v + 1) - 1 ≤ (C v - 1) + 1 := by omega
            calc _ ≤ ((C v - 1) + 1) * 2 ^ (M - h) := Nat.mul_le_mul_right _ this
              _ = _ := by ring
          omega
        · simp only [if_neg hu_lt, if_neg hu_eq, if_neg hv_not_lt, if_neg hv_eq]
          have hexp : M - G.dist v r ≤ (M - G.dist u r) + 1 := by omega
          have hw : 2 ^ (M - G.dist v r) ≤ 2 * 2 ^ (M - G.dist u r) := by
            calc 2 ^ (M - G.dist v r) ≤ 2 ^ ((M - G.dist u r) + 1) :=
                  Nat.pow_le_pow_right (by omega) hexp
              _ = 2 * 2 ^ (M - G.dist u r) := by rw [pow_succ, Nat.mul_comm]
          have hmu : (C u - 2) * 2 ^ (M - G.dist u r) + 2 * 2 ^ (M - G.dist u r) =
              C u * 2 ^ (M - G.dist u r) := by
            calc _ = ((C u - 2) + 2) * 2 ^ (M - G.dist u r) := by ring
              _ = _ := by rw [Nat.sub_add_cancel hge]
          have hmv : (C v + 1) * 2 ^ (M - G.dist v r) =
              C v * 2 ^ (M - G.dist v r) + 2 ^ (M - G.dist v r) := by ring
          omega

/-- **Corollary**: Solving `r` requires `P_h(C) ≥ 2^(h-1)` (in scaled integer form `≥ 2^(M-1)`). -/
theorem clipped_shell_potential_necessary (G : SimpleGraph V) (r : V) (h M : ℕ)
    (hconn : G.Connected) (hh : 1 ≤ h) (hM : ∀ v : V, G.dist v r ≤ M) (hhM : h ≤ M)
    {C : Board V} (hsol : Solves G C r) :
    2 ^ (M - 1) ≤ shellPotScaled G r h M C := by
  obtain ⟨E, hCE, hEdom⟩ := hsol
  have hle : shellPotScaled G r h M E ≤ shellPotScaled G r h M C := by
    clear hEdom
    induction hCE with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      exact le_trans (clipped_shell_potential_step_le G r h M hconn hh hM hhM hstep) ih
  have hr : 2 ^ (M - 1) ≤ shellPotScaled G r h M E := by
    have h1 := Finset.single_le_sum (f := fun v => spTerm G r h M v (E v))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hEr : 1 ≤ E r := by simpa [single] using hEdom r
    have h0 : G.dist r r = 0 := SimpleGraph.dist_self
    simp only [spTerm, h0, if_pos (by omega : 0 < h), Nat.sub_zero] at h1
    exact le_trans (by simpa using Nat.mul_le_mul_right (2 ^ (M - 1)) hEr) h1
  exact le_trans hr hle

end ClippedShellPotential

/-!
## 5. Equality-Shell Rootward Necessity & Class Quotient
-/

section EqualityShell

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integer-scaled ordinary distance potential `Q(C) = ∑ v, C(v) · 2^(D - dist(v, r))`. -/
noncomputable def ordPot (G : SimpleGraph V) (r : V) (D : ℕ) (C : Board V) : ℕ :=
  ∑ v : V, C v * 2 ^ (D - G.dist v r)

/-- Any legal move is nonincreasing under `ordPot`, and strictly decreases `ordPot`
    unless the move is strictly rootward (`dist v r + 1 = dist u r`). -/
lemma ordPot_step_le (G : SimpleGraph V) (r : V) (D : ℕ)
    (hconn : G.Connected) (hD : ∀ v : V, G.dist v r ≤ D)
    {C : Board V} {u v : V} (hadj : G.Adj u v) (hge : 2 ≤ C u) :
    let C' : Board V := fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w
    ordPot G r D C' ≤ ordPot G r D C ∧
    (ordPot G r D C' = ordPot G r D C → G.dist v r + 1 = G.dist u r) := by
  intro C'
  have hne : u ≠ v := G.ne_of_adj hadj
  have hd_uv : G.dist u r ≤ G.dist v r + 1 := adj_dist_le_add_one G hconn r hadj
  have huD := hD u
  have hvD := hD v
  have hsum_eq : ∀ f : V → ℕ,
      ∑ w : V, f w = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
    intro f
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv_mem]
    omega
  have htail : ∑ w ∈ (Finset.univ.erase u).erase v, C' w * 2 ^ (D - G.dist w r) =
      ∑ w ∈ (Finset.univ.erase u).erase v, C w * 2 ^ (D - G.dist w r) :=
    Finset.sum_congr rfl fun w hw => by
      simp [C', (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1, (Finset.mem_erase.mp hw).1]
  have hdiff : ordPot G r D C' + 2 * 2 ^ (D - G.dist u r) =
      ordPot G r D C + 2 ^ (D - G.dist v r) := by
    unfold ordPot
    rw [hsum_eq, hsum_eq, htail]
    simp only [C', ite_true, if_neg hne.symm]
    have hmu : (C u - 2) * 2 ^ (D - G.dist u r) + 2 * 2 ^ (D - G.dist u r) =
        C u * 2 ^ (D - G.dist u r) := by
      calc _ = ((C u - 2) + 2) * 2 ^ (D - G.dist u r) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hge]
    have hmv : (C v + 1) * 2 ^ (D - G.dist v r) =
        C v * 2 ^ (D - G.dist v r) + 2 ^ (D - G.dist v r) := by ring
    omega
  have hw_le : 2 ^ (D - G.dist v r) ≤ 2 * 2 ^ (D - G.dist u r) := by
    have hexp : D - G.dist v r ≤ (D - G.dist u r) + 1 := by omega
    calc 2 ^ (D - G.dist v r) ≤ 2 ^ ((D - G.dist u r) + 1) :=
          Nat.pow_le_pow_right (by omega) hexp
      _ = 2 * 2 ^ (D - G.dist u r) := by rw [pow_succ, Nat.mul_comm]
  refine ⟨by omega, fun heq => ?_⟩
  have hpow_eq : 2 ^ (D - G.dist v r) = 2 ^ ((D - G.dist u r) + 1) := by
    rw [pow_succ, Nat.mul_comm]; omega
  have hexp_eq := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow_eq
  omega

/-- **Equality-Shell Potential Floor**: solving `r` requires `ordPot G r D C ≥ 2 ^ D`. -/
theorem ordPot_necessary (G : SimpleGraph V) (r : V) (D : ℕ)
    (hconn : G.Connected) (hD : ∀ v : V, G.dist v r ≤ D)
    {C : Board V} (hsol : Solves G C r) :
    2 ^ D ≤ ordPot G r D C := by
  obtain ⟨E, hCE, hEdom⟩ := hsol
  have hle : ordPot G r D E ≤ ordPot G r D C := by
    clear hEdom
    induction hCE with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      cases hstep with
      | move hadj hge =>
        exact le_trans (ordPot_step_le G r D hconn hD hadj hge).1 ih
  have hr : 2 ^ D ≤ ordPot G r D E := by
    have h1 := Finset.single_le_sum (f := fun v => E v * 2 ^ (D - G.dist v r))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hEr : 1 ≤ E r := by simpa [single] using hEdom r
    simp only [SimpleGraph.dist_self, Nat.sub_zero] at h1
    exact le_trans (by simpa using Nat.mul_le_mul_right (2 ^ D) hEr) h1
  exact le_trans hr hle

/-- **Identical-Inward-Neighborhood Class Quotient Formula**:
    For a class with stocks `B : I → ℕ`, write `T = ∑ v, B v / 2`, `O = ∑ v, B v % 2`.
    The maximum helper credit for `M₀` assigned exports is
    `G(M₀) = 2 * min M₀ T + min (M₀ - T) O`. -/
theorem payload_class_quotient_max {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (B : I → ℕ) (M₀ : ℕ) :
    let T := ∑ v : I, B v / 2
    let O := ∑ v : I, B v % 2
    (∀ m : I → ℕ, ∑ v : I, m v = M₀ →
      ∑ v : I, min (B v) (2 * m v) ≤ 2 * min M₀ T + min (M₀ - T) O) ∧
    (∃ m : I → ℕ, ∑ v : I, m v = M₀ ∧
      ∑ v : I, min (B v) (2 * m v) = 2 * min M₀ T + min (M₀ - T) O) := by
  intro T O
  constructor
  · intro m hm
    have h1 : ∀ v : I, min (B v) (2 * m v) ≤ 2 * m v := fun v => min_le_right _ _
    have h2 : ∀ v : I, min (B v) (2 * m v) ≤ 2 * (B v / 2) + B v % 2 := fun v => by
      have := min_le_left (B v) (2 * m v); omega
    have h3 : ∀ v : I, min (B v) (2 * m v) ≤ 2 * (B v / 2) + min (m v - B v / 2) (B v % 2) :=
      fun v => by omega
    have hs1 : ∑ v : I, min (B v) (2 * m v) ≤ 2 * M₀ := by
      calc _ ≤ ∑ v : I, 2 * m v := Finset.sum_le_sum fun v _ => h1 v
        _ = 2 * M₀ := by rw [← Finset.mul_sum, hm]
    have hs2 : ∑ v : I, min (B v) (2 * m v) ≤ 2 * T + O := by
      calc _ ≤ ∑ v : I, (2 * (B v / 2) + B v % 2) := Finset.sum_le_sum fun v _ => h2 v
        _ = 2 * T + O := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs3 : ∑ v : I, min (B v) (2 * m v) ≤ T + M₀ := by
      have hpt : ∀ v : I, min (B v) (2 * m v) ≤ B v / 2 + m v := fun v => by omega
      calc _ ≤ ∑ v : I, (B v / 2 + m v) := Finset.sum_le_sum fun v _ => hpt v
        _ = T + M₀ := by rw [Finset.sum_add_distrib, hm]
    omega
  · -- Construct `m` by greedy fill: first fill up to `B v / 2`, then up to `B v % 2`, then dump remainder.
    have hfill : ∀ (S : Finset I) (k : ℕ) (cap : I → ℕ),
        ∃ m : I → ℕ, (∀ v ∈ S, m v ≤ cap v) ∧ ∑ v ∈ S, m v = min k (∑ v ∈ S, cap v) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro k cap; exact ⟨fun _ => 0, by simp, by simp⟩
      | @insert v0 R hv0 ih =>
        intro k cap
        let mv0 := min k (cap v0)
        obtain ⟨mR, hmR_le, hmR_sum⟩ := ih (k - mv0) cap
        refine ⟨fun v => if v = v0 then mv0 else mR v, ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hR
          · simp [mv0]
          · simp [show v ≠ v0 from fun h => hv0 (h ▸ hR), hmR_le v hR]
        · rw [Finset.sum_insert hv0, Finset.sum_insert hv0]; simp only [ite_true]
          have hc : ∑ v ∈ R, (if v = v0 then mv0 else mR v) = ∑ v ∈ R, mR v :=
            Finset.sum_congr rfl fun v hv => if_neg (fun (h : v = v0) => hv0 (h ▸ hv))
          rw [hc, hmR_sum]; omega
    by_cases hM0 : M₀ = 0
    · exact ⟨fun _ => 0, by simp [hM0], by simp [hM0]⟩
    · have hneI : Nonempty I := inferInstance
      by_cases hMT : M₀ ≤ T
      · obtain ⟨m, hm_le, hm_sum⟩ := hfill Finset.univ M₀ (fun v => B v / 2)
        change ∑ v : I, m v = min M₀ T at hm_sum
        refine ⟨m, by omega, ?_⟩
        have heq : ∑ v : I, min (B v) (2 * m v) = ∑ v : I, 2 * m v :=
          Finset.sum_congr rfl fun v _ => by
            have := hm_le v (Finset.mem_univ v); omega
        rw [heq, ← Finset.mul_sum, hm_sum]; omega
      · by_cases hMTO : M₀ ≤ T + O
        · obtain ⟨m2, hm2_le, hm2_sum⟩ := hfill Finset.univ (M₀ - T) (fun v => B v % 2)
          change ∑ v : I, m2 v = min (M₀ - T) O at hm2_sum
          let m : I → ℕ := fun v => B v / 2 + m2 v
          refine ⟨m, ?_, ?_⟩
          · have : ∑ v : I, m v = T + ∑ v : I, m2 v := Finset.sum_add_distrib
            rw [this, hm2_sum]; omega
          · have hpt : ∀ v : I, min (B v) (2 * m v) = 2 * (B v / 2) + m2 v := fun v => by
              have := hm2_le v (Finset.mem_univ v); dsimp only [m]; omega
            rw [Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_add_distrib,
                ← Finset.mul_sum, hm2_sum]
            omega
        · obtain ⟨v0⟩ := hneI
          let rem := M₀ - (T + O)
          let m : I → ℕ := fun v => B v / 2 + B v % 2 + (if v = v0 then rem else 0)
          refine ⟨m, ?_, ?_⟩
          · simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            omega
          · have hpt : ∀ v : I, min (B v) (2 * m v) = 2 * (B v / 2) + B v % 2 := fun v => by
              dsimp only [m]; split_ifs <;> omega
            rw [Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_add_distrib, ← Finset.mul_sum]
            omega

end EqualityShell

end PaperY
