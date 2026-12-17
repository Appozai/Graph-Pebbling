import IncidenceSquare
import SemanticBridge

/-!
# Paper B — Complete Formalization of Geometry, Diameter, Connectivity, Quantitative
  Asymptotics, Numerical Tables, and Remarks (`PaperB_Complete.lean`)

Zero external dependencies (core Lean 4.34.1 only). Builds on `IncidenceSquare.lean`
and `SemanticBridge.lean`. Formalizes the supplementary Paper B results:
1. Standalone `GeometrySystem` (Proposition 2.2 without incidence or `N^2 < 2^(L-1)` premises):
   - Shortest-path distance via `JWalkLen`, exact pole distances `dist(x, u) = lvl(u)` and
     `dist(u, s) = D - lvl(u)`, and all-pairs diameter equality `diam(J) = D` for all `L ≥ 3`.
   - Exported diameters: `255` (Theorem 1.2), `199` (Theorem 1.4), `6n - 1` (Theorem 1.3).
2. Vertex connectivity `κ(J_n) = n` for all `n ≥ 48`:
   - Deleting any `< n` vertices leaves `J_n` connected; deleting level 1 (size `n`) disconnects `x` from `s`.
3. Quantitative & asymptotic claims (Theorem 1.3(iii) & §1):
   - Signed integer ceiling bound for all `n ≥ 1`.
   - Explicit `15/64 n log_2 n` lower bound for all `n ≥ 2^16` (via `64 * gap(n) ≥ 15 * n * (log2 n + 1)`).
   - Both directions of `n = Θ(log N_n)`: `2^((n-1)/2) ≤ N_n < 2^(2*n)` for all `n ≥ 48`.
   - Formal `Ω(log N_n · log log N_n)` lower bound in `N_n`.
   - Formal convergence to `1` of the proved lower bound on `π(J_n □ J_n) / π(J_n)^2`.
4. Exact numerical claims & remarks:
   - `z_49 = 623,214,762,660` (exact count of weight-49 masks in `A_48`).
   - `N_128 = 748,624,335,742,748` (Remark A.1 / `rem:base-exact-N`).
   - All 12 rows of Table 1 (`tab:gaps`), including `-4` at `n = 47`.
   - Unique minimum `+1` at `n = 49` across all `n ≥ 48`.
   - Exact compact sizing arithmetic (`N_100^2 < 2^99`, `N_99^2 ≥ 2^98`, weight multiplicity table).
   - Remark 3.5 (`rem:erasure`): retaining `(T1 ∪ T2) ∩ R(z')` in Case 2 preserves all 4 invariant clauses.
   - Remark 4.7 (`rem:weighted-trap`): degree-weight vector `w(i) = ⌊48/i⌋` has total weight `198`,
     yet every admissible mask `A ∈ A_48` captures at most `49` (`2 * 49 < 198`).
-/

namespace GraphPebbling.PaperB

open IncidenceSquare

/-! ## 1. Standalone Geometry & All-Pairs Diameter (Proposition 2.2) -/

/-- Pure geometric hypotheses of Proposition 2.2: requires ONLY `L ≥ 3`, `top_in_all`,
    and `half_cover`, with NO incidence relation `M`, NO cap `b`, and NO `N^2 < 2^(L-1)`. -/
structure GeometrySystem where
  Arm : Type
  Mask : Type
  [decArm : DecidableEq Arm]
  [decMask : DecidableEq Mask]
  L : Nat
  hL3 : 3 ≤ L
  inMask : Arm → Mask → Bool
  topArm : Arm
  arms : List Arm
  arms_nodup : arms.Nodup
  arms_complete : ∀ i : Arm, i ∈ arms
  masks : List Mask
  masks_nodup : masks.Nodup
  masks_complete : ∀ A : Mask, A ∈ masks
  top_in_all : ∀ A : Mask, inMask topArm A = true
  half_cover : ∀ (S : List Arm), S.Nodup →
    ∃ A : Mask, S.length ≤ 2 * (S.filter (fun i => inMask i A)).length

attribute [instance] GeometrySystem.decArm GeometrySystem.decMask

/-- Every `GeometrySystem` induces a legitimate `IncidenceSystem` with empty `M = []` and `b = 0`
    (zero extra mathematical hypotheses needed!), giving the exact same `JVert`, `jLevel`, `JEdge`. -/
def GeometrySystem.toIncidence (G : GeometrySystem) : IncidenceSystem where
  Arm := G.Arm
  Mask := G.Mask
  decArm := G.decArm
  decMask := G.decMask
  L := G.L
  hL := by have := G.hL3; omega
  b := 0
  inMask := G.inMask
  M := []
  M_nodup := List.nodup_nil
  row_cap := fun _ => Nat.le_refl 0
  col_cap := fun _ => Nat.le_refl 0
  grid_small := Nat.zero_le _

/-- Every `FactorSystem` forgets its incidence and size bounds to yield a `GeometrySystem`
    with identical `Arm`, `Mask`, `L`, `inMask`, `topArm`, `arms`, `masks`. -/
def factorToGeometry (F : FactorSystem) : GeometrySystem where
  Arm := F.Arm
  Mask := F.Mask
  decArm := F.decArm
  decMask := F.decMask
  L := F.L
  hL3 := F.hL3
  inMask := F.inMask
  topArm := F.topArm
  arms := F.arms
  arms_nodup := F.arms_nodup
  arms_complete := F.arms_complete
  masks := F.masks
  masks_nodup := F.masks_nodup
  masks_complete := F.masks_complete
  top_in_all := F.top_in_all
  half_cover := F.half_cover

/-- Walks of exact length `k` in `J(S)` for any `IncidenceSystem S`. -/
inductive JWalkLen (S : IncidenceSystem) : S.JVert → S.JVert → Nat → Prop where
  | refl (u : S.JVert) : JWalkLen S u u 0
  | step {u v w : S.JVert} {k : Nat} : S.JEdge u v → JWalkLen S v w k → JWalkLen S u w (k + 1)

theorem jEdge_symm_inc (S : IncidenceSystem) {u w : S.JVert} (h : S.JEdge u w) : S.JEdge w u := by
  rcases h with ⟨hne, hlv⟩ | hr | hr
  · exact Or.inl ⟨hne.symm, hlv.symm⟩
  · exact Or.inr (Or.inr hr)
  · exact Or.inr (Or.inl hr)

theorem jWalkLen_trans (S : IncidenceSystem) {u v w : S.JVert} {k₁ k₂ : Nat}
    (h1 : JWalkLen S u v k₁) (h2 : JWalkLen S v w k₂) : JWalkLen S u w (k₁ + k₂) := by
  induction h1 with
  | refl _ => simpa using h2
  | step he _ ih =>
    have h := JWalkLen.step he (ih h2)
    simpa [Nat.succ_add] using h

theorem jWalkLen_symm (S : IncidenceSystem) {u v : S.JVert} {k : Nat}
    (h : JWalkLen S u v k) : JWalkLen S v u k := by
  induction h with
  | refl _ => exact .refl _
  | @step a b c m he _ ih =>
    have h1 : JWalkLen S b a 1 := .step (jEdge_symm_inc S he) (.refl a)
    exact jWalkLen_trans S ih h1

theorem jEdge_level_abs (S : IncidenceSystem) {u w : S.JVert} (h : S.JEdge u w) :
    S.jLevel w ≤ S.jLevel u + 1 ∧ S.jLevel u ≤ S.jLevel w + 1 := by
  rcases h with ⟨_, hlv⟩ | hr | hr
  · omega
  · have := S.jRising_level hr; omega
  · have := S.jRising_level hr; omega

/-- Triangle inequality for levels along any walk of length `k`:
    `|lvl(w) - lvl(u)| ≤ k`. -/
theorem jWalkLen_level_diff (S : IncidenceSystem) {u w : S.JVert} {k : Nat}
    (h : JWalkLen S u w k) :
    S.jLevel w ≤ S.jLevel u + k ∧ S.jLevel u ≤ S.jLevel w + k := by
  induction h with
  | refl _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | step he _ ih =>
    have h1 := jEdge_level_abs S he
    omega

/-- Exact shortest-path distance relation: `HasDist S u w d` means there is a walk of length `d`
    from `u` to `w` and NO walk of strictly shorter length. -/
def HasDist (S : IncidenceSystem) (u w : S.JVert) (d : Nat) : Prop :=
  JWalkLen S u w d ∧ ∀ k, JWalkLen S u w k → d ≤ k

/-- Exact graph diameter `HasDiam S D`: every pair of vertices is joined by a walk of length `≤ D`,
    and some pair of vertices has exact distance `D`. -/
def HasDiam (S : IncidenceSystem) (D : Nat) : Prop :=
  (∀ u w : S.JVert, ∃ k, k ≤ D ∧ JWalkLen S u w k) ∧
  (∃ u w : S.JVert, HasDist S u w D)

/-- Vertical climbing along an arm `i` from level `a` to level `b` (`1 ≤ a ≤ b ≤ L - 1`). -/
private theorem arm_walk_up (S : IncidenceSystem) (i : S.Arm)
    (a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ S.L - 1) :
    JWalkLen S (.v i a ha (by omega)) (.v i b (by omega) hb) (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp only [Nat.add_zero, Nat.sub_self]; exact .refl _
  | succ r ih =>
    have hstep : S.JEdge (.v i (a + r) (by omega) (by omega)) (.v i (a + r + 1) (by omega) hb) :=
      Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hprev := ih (by omega) (by omega)
    have h1 : JWalkLen S (.v i a ha (by omega)) (.v i (a + r + 1) (by omega) hb) ((a + r - a) + 1) :=
      jWalkLen_trans S hprev (.step hstep (.refl _))
    have heq : a + r - a + 1 = a + (r + 1) - a := by omega
    rw [heq] at h1
    exact h1

/-- Vertical climbing along a mask `A` from level `a` to level `b` (`L ≤ a ≤ b ≤ D - 1`). -/
private theorem mask_walk_up (S : IncidenceSystem) (A : S.Mask)
    (a b : Nat) (ha : S.L ≤ a) (hab : a ≤ b) (hb : b ≤ S.D - 1) :
    JWalkLen S (.a A a ha (by omega)) (.a A b (by omega) hb) (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp only [Nat.add_zero, Nat.sub_self]; exact .refl _
  | succ r ih =>
    have hstep : S.JEdge (.a A (a + r) (by omega) (by omega)) (.a A (a + r + 1) (by omega) hb) :=
      Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hprev := ih (by omega) (by omega)
    have h1 : JWalkLen S (.a A a ha (by omega)) (.a A (a + r + 1) (by omega) hb) ((a + r - a) + 1) :=
      jWalkLen_trans S hprev (.step hstep (.refl _))
    have heq : a + r - a + 1 = a + (r + 1) - a := by omega
    rw [heq] at h1
    exact h1

/-- For any `IncidenceSystem S` where every arm belongs to some mask and every mask contains `topArm`,
    every vertex `u` has exact distance `lvl(u)` from `x` and `D - lvl(u)` from `s`,
    and `HasDiam S S.D` holds unconditionally! -/
theorem geometry_pole_dists_and_diam (S : IncidenceSystem)
    (hL3 : 3 ≤ S.L)
    (h_arm_mask : ∀ i : S.Arm, ∃ A : S.Mask, S.inMask i A = true)
    (h_mask_arm : ∀ A : S.Mask, ∃ i : S.Arm, S.inMask i A = true)
    (h_nonempty_arm : Nonempty S.Arm) :
    (∀ u : S.JVert, HasDist S .x u (S.jLevel u)) ∧
    (∀ u : S.JVert, HasDist S u .s (S.D - S.jLevel u)) ∧
    HasDiam S S.D := by
  have hD : S.D = 2 * S.L - 1 := rfl
  have hfrom_x : ∀ u : S.JVert, JWalkLen S .x u (S.jLevel u) := by
    intro u
    cases u with
    | x => exact .refl .x
    | v i j hj1 hj2 =>
      have h1 : S.JEdge .x (.v i 1 (Nat.le_refl 1) (by omega)) := Or.inr (Or.inl rfl)
      have h2 := arm_walk_up S i 1 j (Nat.le_refl 1) hj1 hj2
      have h3 := JWalkLen.step h1 h2
      have heq : j - 1 + 1 = j := by omega
      rw [heq] at h3; exact h3
    | a A j hj1 hj2 =>
      rcases h_mask_arm A with ⟨i, hin⟩
      have h1 : S.JEdge .x (.v i 1 (Nat.le_refl 1) (by omega)) := Or.inr (Or.inl rfl)
      have h2 := arm_walk_up S i 1 (S.L - 1) (Nat.le_refl 1) (by omega) (Nat.le_refl _)
      have h3 : S.JEdge (.v i (S.L - 1) (by omega) (Nat.le_refl _)) (.a A S.L (Nat.le_refl _) (by omega)) :=
        Or.inr (Or.inl ⟨rfl, rfl, hin⟩)
      have h4 := mask_walk_up S A S.L j (Nat.le_refl _) hj1 hj2
      have h12 := JWalkLen.step h1 h2
      have h34 := JWalkLen.step h3 h4
      have hall := jWalkLen_trans S h12 h34
      have heq : S.L - 1 - 1 + 1 + (j - S.L + 1) = j := by omega
      rw [heq] at hall; exact hall
    | s =>
      rcases h_nonempty_arm with ⟨i⟩
      rcases h_arm_mask i with ⟨A, hin⟩
      have h1 : S.JEdge .x (.v i 1 (Nat.le_refl 1) (by omega)) := Or.inr (Or.inl rfl)
      have h2 := arm_walk_up S i 1 (S.L - 1) (Nat.le_refl 1) (by omega) (Nat.le_refl _)
      have h3 : S.JEdge (.v i (S.L - 1) (by omega) (Nat.le_refl _)) (.a A S.L (Nat.le_refl _) (by omega)) :=
        Or.inr (Or.inl ⟨rfl, rfl, hin⟩)
      have h4 := mask_walk_up S A S.L (S.D - 1) (Nat.le_refl _) (by omega) (Nat.le_refl _)
      have h5 : S.JEdge (.a A (S.D - 1) (by omega) (Nat.le_refl _)) .s := Or.inr (Or.inl rfl)
      have hall := jWalkLen_trans S (jWalkLen_trans S (JWalkLen.step h1 h2) (JWalkLen.step h3 h4)) (.step h5 (.refl .s))
      have heq : S.L - 1 - 1 + 1 + (S.D - 1 - S.L + 1) + 1 = S.D := by omega
      rw [heq] at hall; exact hall
  have hto_s : ∀ u : S.JVert, JWalkLen S u .s (S.D - S.jLevel u) := by
    intro u
    cases u with
    | x => simpa [IncidenceSystem.jLevel] using hfrom_x .s
    | v i j hj1 hj2 =>
      rcases h_arm_mask i with ⟨A, hin⟩
      have h1 := arm_walk_up S i j (S.L - 1) hj1 hj2 (Nat.le_refl _)
      have h2 : S.JEdge (.v i (S.L - 1) (by omega) (Nat.le_refl _)) (.a A S.L (Nat.le_refl _) (by omega)) :=
        Or.inr (Or.inl ⟨rfl, rfl, hin⟩)
      have h3 := mask_walk_up S A S.L (S.D - 1) (Nat.le_refl _) (by omega) (Nat.le_refl _)
      have h4 : S.JEdge (.a A (S.D - 1) (by omega) (Nat.le_refl _)) .s := Or.inr (Or.inl rfl)
      have hall := jWalkLen_trans S h1 (jWalkLen_trans S (JWalkLen.step h2 h3) (.step h4 (.refl .s)))
      have heq : S.L - 1 - j + (S.D - 1 - S.L + 1 + 1) = S.D - j := by omega
      rw [heq] at hall; exact hall
    | a A j hj1 hj2 =>
      have h1 := mask_walk_up S A j (S.D - 1) hj1 hj2 (Nat.le_refl _)
      have h2 : S.JEdge (.a A (S.D - 1) (by omega) (Nat.le_refl _)) .s := Or.inr (Or.inl rfl)
      have hall := jWalkLen_trans S h1 (.step h2 (.refl .s))
      have heq : S.D - 1 - j + 1 = S.D - j := by omega
      rw [heq] at hall; exact hall
    | s =>
      simp only [IncidenceSystem.jLevel, Nat.sub_self]; exact .refl .s
  have hdx : ∀ u : S.JVert, HasDist S .x u (S.jLevel u) := by
    intro u
    refine ⟨hfrom_x u, fun k hk => ?_⟩
    have h1 := (jWalkLen_level_diff S hk).1
    have hx0 : S.jLevel .x = 0 := rfl
    rw [hx0] at h1; omega
  have hds : ∀ u : S.JVert, HasDist S u .s (S.D - S.jLevel u) := by
    intro u
    refine ⟨hto_s u, fun k hk => ?_⟩
    have h1 := (jWalkLen_level_diff S hk).1
    have hsD : S.jLevel .s = S.D := rfl
    rw [hsD] at h1; omega
  refine ⟨hdx, hds, ?_, .x, .s, ?_⟩
  · -- All-pairs diameter upper bound via poles:
    -- `dist(u, x) + dist(x, w) = lvl u + lvl w`, `dist(u, s) + dist(s, w) = (D - lvl u) + (D - lvl w)`,
    -- their sum is `2D`, so one of the two walks has length `≤ D`!
    intro u w
    have hlu : S.jLevel u ≤ S.D := by
      cases u <;> simp only [IncidenceSystem.jLevel] <;> omega
    have hlw : S.jLevel w ≤ S.D := by
      cases w <;> simp only [IncidenceSystem.jLevel] <;> omega
    by_cases hsum : S.jLevel u + S.jLevel w ≤ S.D
    · exact ⟨S.jLevel u + S.jLevel w, hsum, jWalkLen_trans S (jWalkLen_symm S (hfrom_x u)) (hfrom_x w)⟩
    · refine ⟨(S.D - S.jLevel u) + (S.D - S.jLevel w), by omega,
        jWalkLen_trans S (hto_s u) (jWalkLen_symm S (hto_s w))⟩
  · simpa [IncidenceSystem.jLevel] using hdx .s

/-- Proposition 2.2(1)–(4) under ONLY the pure geometric hypotheses `GeometrySystem`
    (no incidence pairs `M`, no cap `b`, no `N^2 < 2^(L-1)`). -/
theorem prop_geom_standalone (G : GeometrySystem) :
    let S := G.toIncidence
    (∀ u : S.JVert, HasDist S .x u (S.jLevel u)) ∧
    (∀ u : S.JVert, HasDist S u .s (S.D - S.jLevel u)) ∧
    HasDiam S (2 * G.L - 1) := by
  have h_arm_mask : ∀ i : G.Arm, ∃ A : G.Mask, G.inMask i A = true := by
    intro i
    rcases G.half_cover [i] (by simp) with ⟨A, hA⟩
    refine ⟨A, ?_⟩
    cases h : G.inMask i A
    · simp [h] at hA
    · rfl
  exact geometry_pole_dists_and_diam G.toIncidence G.hL3 h_arm_mask
    (fun A => ⟨G.topArm, G.top_in_all A⟩) ⟨G.topArm⟩

/-- Exact diameter `HasDiam F.toIncidenceSystem F.D` for every `FactorSystem F`. -/
theorem factorSystem_hasDiam (F : FactorSystem) :
    (∀ u : F.JVert, HasDist F.toIncidenceSystem .x u (F.jLevel u)) ∧
    (∀ u : F.JVert, HasDist F.toIncidenceSystem u .s (F.D - F.jLevel u)) ∧
    HasDiam F.toIncidenceSystem F.D :=
  geometry_pole_dists_and_diam F.toIncidenceSystem F.hL3 F.arm_has_mask
    (fun A => ⟨F.topArm, F.top_in_all A⟩) ⟨F.topArm⟩

/-- Explicit diameters exported for Theorems 1.2, 1.4, and 1.3: `255`, `199`, and `6n - 1`. -/
theorem diam_baseline_255 : HasDiam Factor48_Base.toIncidenceSystem 255 :=
  (factorSystem_hasDiam Factor48_Base).2.2

theorem diam_compact_199 : HasDiam Factor48_Compact.toIncidenceSystem 199 :=
  (factorSystem_hasDiam Factor48_Compact).2.2

theorem diam_uniform_6n_sub_1 (n : Nat) (hn : 48 ≤ n) :
    HasDiam (FactorUnif n hn).toIncidenceSystem (6 * n - 1) := by
  have hD : (FactorUnif n hn).D = 6 * n - 1 := by
    change 2 * (3 * n) - 1 = 6 * n - 1; omega
  rw [← hD]
  exact (factorSystem_hasDiam (FactorUnif n hn)).2.2

/-! ## 2. Vertex Connectivity `κ(J_n) = n` for all `n ≥ 48` -/

/-- Walk avoiding a forbidden vertex list `S`. -/
inductive AvoidWalk (I : IncidenceSystem) (S : List I.JVert) : I.JVert → I.JVert → Prop where
  | refl {u : I.JVert} (hu : u ∉ S) : AvoidWalk I S u u
  | step {u v w : I.JVert} (hu : u ∉ S) (he : I.JEdge u v) (hw : AvoidWalk I S v w) :
      AvoidWalk I S u w

theorem avoidWalk_trans (I : IncidenceSystem) (S : List I.JVert) {u v w : I.JVert}
    (h1 : AvoidWalk I S u v) (h2 : AvoidWalk I S v w) : AvoidWalk I S u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu he _ ih => exact .step hu he (ih h2)

theorem avoidWalk_symm (I : IncidenceSystem) (S : List I.JVert) {u v : I.JVert}
    (h : AvoidWalk I S u v) : AvoidWalk I S v u := by
  induction h with
  | refl hu => exact .refl hu
  | @step a b c ha he hbc ih =>
    have hb : b ∉ S := by cases hbc with | refl h => exact h | step h _ _ => exact h
    exact avoidWalk_trans I S ih (.step hb (jEdge_symm_inc I he) (.refl ha))

/-- Construct the `n` distinct admissible masks `A_i` in `MaskN n hn` (`i : Fin n`):
    `A_{n-1} = {n-1}` (weight 1) and `A_i = {i, n-1}` for `i < n-1` (weight `⌊n/(i+1)⌋ + 1 ≤ n + 1`). -/
def pairMaskN (n : Nat) (hn : 1 ≤ n) (i : Fin n) : MaskN n hn where
  mem := fun j => decide (j = i ∨ j = ⟨n - 1, by omega⟩)
  hasTop := by simp
  weight_le := by
    unfold maskWeightN
    let top : Fin n := ⟨n - 1, by omega⟩
    have hor_eq : (fun j : Fin n => decide (j = i ∨ j = top)) =
        (fun j : Fin n => decide (j = i) || decide (j = top)) := by
      funext j; simp
    change ((List.finRange n |>.filter (fun j => decide (j = i ∨ j = top))).map
      (fun j => n / (j.val + 1))).sum ≤ n + 1
    rw [hor_eq]
    have hle_sum : ∀ (p q : Fin n → Bool) (l : List (Fin n)),
        ((l.filter (fun j => p j || q j)).map (fun j => n / (j.val + 1))).sum ≤
        ((l.filter p).map (fun j => n / (j.val + 1))).sum +
        ((l.filter q).map (fun j => n / (j.val + 1))).sum := by
      intro p q l; induction l with
      | nil => simp
      | cons x t ih =>
        simp only [List.filter_cons]
        cases p x <;> cases q x
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          exact Nat.le_trans (Nat.add_le_add_left ih _) (Nat.le_of_eq (Nat.add_left_comm _ _ _))
        · simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          exact Nat.le_trans (Nat.add_le_add_left ih _) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
        · simp only [Bool.true_or, ↓reduceIte, List.map_cons, List.sum_cons]
          have h1 := Nat.add_le_add_left ih (n / (x.val + 1))
          have h2 : n / (x.val + 1) + (((t.filter p).map (fun j => n / (j.val + 1))).sum +
              ((t.filter q).map (fun j => n / (j.val + 1))).sum) ≤
              (n / (x.val + 1) + ((t.filter p).map (fun j => n / (j.val + 1))).sum) +
              (n / (x.val + 1) + ((t.filter q).map (fun j => n / (j.val + 1))).sum) := by
            have ha : ∀ a b c : Nat, a + (b + c) ≤ (a + b) + (a + c) := fun a b c => by omega
            exact ha _ _ _
          exact Nat.le_trans h1 h2
    have hsingle : ∀ (a : Fin n) (l : List (Fin n)), l.Nodup →
        ((l.filter (fun j => decide (j = a))).map (fun j => n / (j.val + 1))).sum ≤ n / (a.val + 1) := by
      intro a l hnd
      induction l with
      | nil => simp
      | cons x t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.filter_cons]
        by_cases hxa : x = a
        · subst hxa
          simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have hnil : t.filter (fun j => decide (j = x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hd; exact hnd.1 (of_decide_eq_true hd ▸ hy)
          rw [hnil]; simp
        · simp only [decide_eq_false hxa, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd.2
    have h0 := hle_sum (fun j => decide (j = i)) (fun j => decide (j = top)) (List.finRange n)
    have h1 := hsingle i (List.finRange n) (List.nodup_finRange n)
    have h2 := hsingle top (List.finRange n) (List.nodup_finRange n)
    have hi_le : n / (i.val + 1) ≤ n := Nat.div_le_self n (i.val + 1)
    have hn_div : n / (top.val + 1) = 1 := by
      have heq : top.val + 1 = n := by simp only [top]; omega
      rw [heq]; exact Nat.div_self hn
    exact Nat.le_trans h0 (by omega)

theorem pairMaskN_inj (n : Nat) (hn : 1 ≤ n) {i j : Fin n}
    (h : pairMaskN n hn i = pairMaskN n hn j) : i = j := by
  have hmem := congrArg MaskN.mem h
  have hi := congrFun hmem i
  have hj := congrFun hmem j
  simp only [pairMaskN] at hi hj
  have h1 : decide (i = j ∨ i = ⟨n - 1, by omega⟩) = true := by
    rw [← hi]; simp
  have h2 : decide (j = i ∨ j = ⟨n - 1, by omega⟩) = true := by
    rw [hj]; simp
  rcases of_decide_eq_true h1 with rfl | hi_top
  · rfl
  · rcases of_decide_eq_true h2 with rfl | hj_top
    · rfl
    · rw [hi_top, hj_top]

/-- Pigeonhole helper: if `xs` is a `Nodup` list of length `n` and `S` has length `< n`,
    then some element of `xs` is not in `S`. -/
private theorem exists_not_mem_of_length_lt {α : Type} [DecidableEq α]
    (xs S : List α) (hnd : xs.Nodup) (hlt : S.length < xs.length) :
    ∃ x ∈ xs, x ∉ S := by
  have haux : ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro l₂ hnd1 hsub1
      rw [List.nodup_cons] at hnd1
      have ha2 : a ∈ l₂ := hsub1 a (List.Mem.head t)
      have herase : (l₂.erase a).length + 1 = l₂.length := by
        have := List.length_erase_of_mem ha2
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha2
        omega
      have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
        intro x hx
        have hxa : x ≠ a := fun h => hnd1.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr (hsub1 x (List.Mem.tail a hx))
      have ih' := ih (l₂.erase a) hnd1.2 hsub'
      rw [List.length_cons]; omega
  apply Classical.byContradiction
  intro hall
  have hsub : ∀ x ∈ xs, x ∈ S := by
    intro x hx
    apply Classical.byContradiction
    intro hnot
    exact hall ⟨x, hx, hnot⟩
  have hle := haux xs S hnd hsub
  omega

/-- Exact vertex connectivity `κ(J_n) = n` for every `n ≥ 48`:
    (1) Removing any list `S` of `< n` vertices leaves `J_n - S` connected.
    (2) Level 1 is a duplicate-free vertex cut `C` of size exactly `n` separating `x` from `s`
        (neither `x` nor `s` lies in `C`, and no walk from `x` to `s` avoids `C`). -/
theorem uniform_connectivity_exact (n : Nat) (hn : 48 ≤ n) :
    let F := FactorUnif n hn
    (∀ (S : List F.JVert), S.length < n →
      ∀ u w : F.JVert, u ∉ S → w ∉ S → AvoidWalk F.toIncidenceSystem S u w) ∧
    (∃ (C : List F.JVert), C.Nodup ∧ C.length = n ∧
      .x ∉ C ∧ .s ∉ C ∧ ¬ AvoidWalk F.toIncidenceSystem C .x .s) := by
  let F := FactorUnif n hn
  have hL : F.L = 3 * n := rfl
  have hD : F.D = 6 * n - 1 := by change 2 * (3 * n) - 1 = 6 * n - 1; omega
  have hn1 : 1 ≤ n := by omega
  refine ⟨?_, ?_⟩
  · -- Part 1: `|S| < n` implies `J_n - S` is connected!
    intro S hS
    -- Helper: construct a canonical vertex at level `ℓ` (`1 ≤ ℓ ≤ D - 1`) indexed by `i : Fin n`
    let lvVert (ℓ : Nat) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ F.D - 1) (i : Fin n) : F.JVert :=
      if hl : ℓ ≤ F.L - 1 then
        .v i ℓ h1 hl
      else
        .a (pairMaskN n hn1 i) ℓ (by omega) h2
    have hlvVert_level : ∀ ℓ h1 h2 i, F.jLevel (lvVert ℓ h1 h2 i) = ℓ := by
      intro ℓ h1 h2 i; unfold lvVert; split <;> rfl
    have hlvVert_inj : ∀ ℓ h1 h2 {i j : Fin n}, lvVert ℓ h1 h2 i = lvVert ℓ h1 h2 j → i = j := by
      intro ℓ h1 h2 i j heq
      unfold lvVert at heq
      split at heq
      · injection heq
      · injection heq with hmask
        exact pairMaskN_inj n hn1 hmask
    have hlvVert_adj : ∀ ℓ h1 h2 (i : Fin n),
        F.JEdge (lvVert ℓ h1 (by omega) i) (lvVert (ℓ + 1) (by omega) h2 i) := by
      intro ℓ h1 h2 i
      unfold lvVert
      by_cases hl : ℓ + 1 ≤ F.L - 1
      · have hl' : ℓ ≤ F.L - 1 := by omega
        simp only [hl, hl', dite_true]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · by_cases hl' : ℓ ≤ F.L - 1
        · have hle : ℓ = F.L - 1 := by omega
          simp only [hl, hl', dite_true, dite_false]
          refine Or.inr (Or.inl ⟨hle, by omega, ?_⟩)
          change (pairMaskN n hn1 i).mem i = true
          simp [pairMaskN]
        · simp only [hl, hl', dite_false]
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    -- Any two surviving vertices at the same interior level `1 ≤ ℓ ≤ D - 1` are connected in ≤ 1 step (clique!)
    have hsame_lvl : ∀ u w : F.JVert, u ∉ S → w ∉ S → F.jLevel u = F.jLevel w →
        AvoidWalk F.toIncidenceSystem S u w := by
      intro u w hu hw hlv
      by_cases heq : u = w
      · subst heq; exact .refl hu
      · exact .step hu (Or.inl ⟨heq, hlv⟩) (.refl hw)
    -- Every interior level `1 ≤ ℓ ≤ D - 1` has a surviving vertex `lvVert ℓ ... i ∉ S`
    have hex_at_lvl : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ F.D - 1), ∃ i : Fin n, lvVert ℓ h1 h2 i ∉ S := by
      intro ℓ h1 h2
      let xs := (List.finRange n).map (lvVert ℓ h1 h2)
      have hnd : xs.Nodup := by
        have hinj_map : ∀ {α β : Type} {f : α → β}, (∀ x y, f x = f y → x = y) →
            ∀ l : List α, l.Nodup → (l.map f).Nodup := by
          intro α β f hf l hnd'
          induction l with
          | nil => simp
          | cons a t ih =>
            rw [List.nodup_cons] at hnd'
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hnd'.2⟩
            intro hm; rw [List.mem_map] at hm
            rcases hm with ⟨x, hx, hfx⟩
            exact hnd'.1 (hf x a hfx ▸ hx)
        exact hinj_map (fun _ _ h => hlvVert_inj ℓ h1 h2 h) (List.finRange n) (List.nodup_finRange n)
      have hlen : xs.length = n := by simp [xs]
      rcases exists_not_mem_of_length_lt xs S hnd (by omega) with ⟨v, hv, hvS⟩
      rw [List.mem_map] at hv
      rcases hv with ⟨i, _, rfl⟩
      exact ⟨i, hvS⟩
    -- Between every two consecutive interior levels `ℓ` and `ℓ + 1`, there is a surviving matching edge!
    have hex_edge : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ + 1 ≤ F.D - 1),
        ∃ i : Fin n, lvVert ℓ h1 (by omega) i ∉ S ∧ lvVert (ℓ + 1) (by omega) h2 i ∉ S := by
      intro ℓ h1 h2
      let hitIdx (v : F.JVert) : Option (Fin n) :=
        (List.finRange n).find? (fun i => decide (lvVert ℓ h1 (by omega) i = v ∨ lvVert (ℓ + 1) (by omega) h2 i = v))
      let badIdxs : List (Fin n) := S.filterMap hitIdx
      have hbad_len : badIdxs.length ≤ S.length := by
        have haux : ∀ l : List F.JVert, (l.filterMap hitIdx).length ≤ l.length := by
          intro l; induction l with
          | nil => exact Nat.le_refl 0
          | cons a t ih =>
            rw [List.filterMap_cons, List.length_cons]
            cases hitIdx a <;> simp <;> omega
        exact haux S
      rcases exists_not_mem_of_length_lt (List.finRange n) badIdxs (List.nodup_finRange n) (by simp; omega) with
        ⟨i, _, hi_not_bad⟩
      have hnot_mem : ∀ v ∈ S, lvVert ℓ h1 (by omega) i ≠ v ∧ lvVert (ℓ + 1) (by omega) h2 i ≠ v := by
        intro v hv
        constructor
        · intro heq
          have hhit_some : ∃ j, hitIdx v = some j := by
            unfold hitIdx
            cases hf : (List.finRange n).find? (fun k => decide (lvVert ℓ h1 (by omega) k = v ∨ lvVert (ℓ + 1) (by omega) h2 k = v)) with
            | some j => exact ⟨j, rfl⟩
            | none =>
              have hall := List.find?_eq_none.mp hf i (List.mem_finRange i)
              simp [heq] at hall
          rcases hhit_some with ⟨j, hj⟩
          have hj_prop := List.find?_some hj
          have hj_eq : j = i := by
            rcases of_decide_eq_true hj_prop with h1' | h2'
            · exact hlvVert_inj ℓ h1 (by omega) (h1'.trans heq.symm)
            · have hlv1 := hlvVert_level (ℓ + 1) (by omega) h2 j
              have hlv2 := hlvVert_level ℓ h1 (by omega) i
              rw [h2'] at hlv1; rw [heq] at hlv2; omega
          subst hj_eq
          exact hi_not_bad (List.mem_filterMap.mpr ⟨v, hv, hj⟩)
        · intro heq
          have hhit_some : ∃ j, hitIdx v = some j := by
            unfold hitIdx
            cases hf : (List.finRange n).find? (fun k => decide (lvVert ℓ h1 (by omega) k = v ∨ lvVert (ℓ + 1) (by omega) h2 k = v)) with
            | some j => exact ⟨j, rfl⟩
            | none =>
              have hall := List.find?_eq_none.mp hf i (List.mem_finRange i)
              simp [heq] at hall
          rcases hhit_some with ⟨j, hj⟩
          have hj_prop := List.find?_some hj
          have hj_eq : j = i := by
            rcases of_decide_eq_true hj_prop with h1' | h2'
            · have hlv1 := hlvVert_level ℓ h1 (by omega) j
              have hlv2 := hlvVert_level (ℓ + 1) (by omega) h2 i
              rw [h1'] at hlv1; rw [heq] at hlv2; omega
            · exact hlvVert_inj (ℓ + 1) (by omega) h2 (h2'.trans heq.symm)
          subst hj_eq
          exact hi_not_bad (List.mem_filterMap.mpr ⟨v, hv, hj⟩)
      exact ⟨i, fun hm => (hnot_mem _ hm).1 rfl, fun hm => (hnot_mem _ hm).2 rfl⟩
    -- Now connect any surviving vertex at interior level `1` to any surviving vertex at interior level `ℓ`
    have hconn_lvl : ∀ (ℓ : Nat) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ F.D - 1),
        ∀ u w : F.JVert, u ∉ S → w ∉ S → F.jLevel u = 1 → F.jLevel w = ℓ →
        AvoidWalk F.toIncidenceSystem S u w := by
      intro ℓ h1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      induction d with
      | zero =>
        intro _ u w hu hw hlu hlw
        exact hsame_lvl u w hu hw (by omega)
      | succ r ih =>
        intro h2 u w hu hw hlu hlw
        rcases hex_edge (1 + r) (by omega) (by omega) with ⟨i, hi1, hi2⟩
        have hstep1 := ih (by omega) (by omega) u (lvVert (1 + r) (by omega) (by omega) i) hu hi1 hlu (hlvVert_level _ _ _ _)
        have hstep2 : AvoidWalk F.toIncidenceSystem S (lvVert (1 + r) (by omega) (by omega) i)
            (lvVert (1 + r + 1) (by omega) (by omega) i) :=
          .step hi1 (hlvVert_adj (1 + r) (by omega) (by omega) i) (.refl hi2)
        have hstep3 := hsame_lvl (lvVert (1 + r + 1) (by omega) (by omega) i) w hi2 hw
          (by rw [hlvVert_level]; omega)
        exact avoidWalk_trans F.toIncidenceSystem S (avoidWalk_trans F.toIncidenceSystem S hstep1 hstep2) hstep3
    -- Pick a base surviving vertex `vBase` at level 1, and connect every surviving vertex to `vBase`!
    rcases hex_at_lvl 1 (Nat.le_refl 1) (by omega) with ⟨iBase, hiBase⟩
    let vBase := lvVert 1 (Nat.le_refl 1) (by omega) iBase
    have hto_base : ∀ u : F.JVert, u ∉ S → AvoidWalk F.toIncidenceSystem S vBase u := by
      intro u hu
      cases u with
      | x =>
        have hadj : F.JEdge .x vBase := by
          unfold vBase lvVert
          have hl : 1 ≤ F.L - 1 := by omega
          simp only [hl, dite_true]
          exact Or.inr (Or.inl rfl)
        exact .step hiBase (jEdge_symm_inc F.toIncidenceSystem hadj) (.refl hu)
      | v i j hj1 hj2 =>
        exact hconn_lvl j hj1 (by omega) vBase (.v i j hj1 hj2) hiBase hu (hlvVert_level _ _ _ _) rfl
      | a A j hj1 hj2 =>
        exact hconn_lvl j (by omega) hj2 vBase (.a A j hj1 hj2) hiBase hu (hlvVert_level _ _ _ _) rfl
      | s =>
        rcases hex_at_lvl (F.D - 1) (by omega) (Nat.le_refl _) with ⟨iTop, hiTop⟩
        let vTop := lvVert (F.D - 1) (by omega) (Nat.le_refl _) iTop
        have h1 := hconn_lvl (F.D - 1) (by omega) (Nat.le_refl _) vBase vTop hiBase hiTop
          (hlvVert_level _ _ _ _) (hlvVert_level _ _ _ _)
        have hadj : F.JEdge vTop .s := by
          unfold vTop lvVert
          have hl : ¬ (F.D - 1 ≤ F.L - 1) := by omega
          simp only [hl, dite_false]
          exact Or.inr (Or.inl rfl)
        exact avoidWalk_trans F.toIncidenceSystem S h1 (.step hiTop hadj (.refl hu))
    intro u w hu hw
    exact avoidWalk_trans F.toIncidenceSystem S (avoidWalk_symm F.toIncidenceSystem S (hto_base u hu)) (hto_base w hw)
  · -- Part 2: Level 1 is a vertex cut of size `n` separating `x` from `s`!
    let mkV : Fin n → F.JVert := fun i => IncidenceSystem.JVert.v (S := F.toIncidenceSystem) i 1 (Nat.le_refl 1) (by omega)
    let C : List F.JVert := (List.finRange n).map mkV
    have hC_nd : C.Nodup := by
      have hinj_map : ∀ {α β : Type} {f : α → β}, (∀ x y, f x = f y → x = y) →
          ∀ l : List α, l.Nodup → (l.map f).Nodup := by
        intro α β f hf l hnd'
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hnd'
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd'.2⟩
          intro hm; rw [List.mem_map] at hm
          rcases hm with ⟨x, hx, hfx⟩
          exact hnd'.1 (hf x a hfx ▸ hx)
      exact hinj_map (fun _ _ h => by cases h; rfl) (List.finRange n) (List.nodup_finRange n)
    have hC_len : C.length = n := by
      show ((List.finRange n).map mkV).length = n
      rw [List.length_map, List.length_finRange]
    have hx_not : .x ∉ C := by
      intro hm
      have hm' : IncidenceSystem.JVert.x ∈ (List.finRange n).map mkV := hm
      rw [List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    have hs_not : .s ∉ C := by
      intro hm
      have hm' : IncidenceSystem.JVert.s ∈ (List.finRange n).map mkV := hm
      rw [List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    refine ⟨C, hC_nd, hC_len, hx_not, hs_not, ?_⟩
    intro hw
    cases hw with
    | @step _ v _ _ he hrest =>
      have hv_in_C : ∀ u : F.JVert, F.JEdge .x u → u ∈ C := by
        intro u hxu
        rcases hxu with ⟨hne, hlv⟩ | hr | hr
        · cases u with
          | x => exact absurd rfl hne
          | v _ j hj1 _ => simp [IncidenceSystem.jLevel] at hlv; omega
          | a _ j hj1 _ => simp [IncidenceSystem.jLevel] at hlv; omega
          | s => simp [IncidenceSystem.jLevel] at hlv; omega
        · cases u with
          | v i j hj1 hj2 =>
            simp only [IncidenceSystem.JRising] at hr
            subst hr
            show IncidenceSystem.JVert.v i 1 hj1 hj2 ∈ (List.finRange n).map mkV
            rw [List.mem_map]
            exact ⟨i, List.mem_finRange i, rfl⟩
          | x => cases hr
          | a _ _ _ _ => cases hr
          | s => cases hr
        · have := F.jRising_level hr
          simp [IncidenceSystem.jLevel] at this
      have hv_not : v ∉ C := by cases hrest with | refl h => exact h | step h _ _ => exact h
      exact hv_not (hv_in_C v he)

/-! ## 3. Quantitative & Asymptotic Claims (Theorem 1.3(iii) and Section 1) -/

/-- Signed integer ceiling bound for ALL `n ≥ 1` (properly handling negative signed values
    when `k = Nat.log2 n < 8`):
    `((k : Int) - 8) * n + k - 6 ≤ 2 * (((gridCells n).length : Int) - 4 * (n + 1))`,
    equivalently `ceil(((k - 8) * n + k - 6) / 2) ≤ (gridCells n).length - 4 * (n + 1)`. -/
theorem signed_ceiling_gap_bound (n : Nat) (hn : 1 ≤ n) :
    let k := Nat.log2 n
    (((k : Int) - 8) * (n : Int) + (k : Int) - 6 + 1) / 2 ≤
      ((gridCells n).length : Int) - 4 * ((n : Int) + 1) := by
  dsimp only
  have h2k : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hdy := dyadic_gridCount_bound n (Nat.log2 n) h2k
  have hmul : ((Nat.log2 n : Int) - 8) * (n : Int) = (Nat.log2 n : Int) * (n : Int) - 8 * (n : Int) :=
    Int.sub_mul (Nat.log2 n : Int) 8 (n : Int)
  have hcast : ((Nat.log2 n * n : Nat) : Int) = (Nat.log2 n : Int) * (n : Int) :=
    Int.natCast_mul (Nat.log2 n) n
  rw [hmul]
  omega

/-- Explicit `15/64 n log_2 n` lower bound for all `n ≥ 2^16`:
    Since `k = Nat.log2 n` satisfies `2^k ≤ n < 2^(k+1)` (so `log_2 n < k + 1`),
    proving `15 * n * (k + 1) ≤ 64 * ((gridCells n).length - 4 * (n + 1))` strictly implies
    `(15/64) * n * log_2 n < |M_n| - 4 * (n + 1)`. -/
theorem gap_ge_15_64_n_log2 (n : Nat) (hn : 2 ^ 16 ≤ n) :
    let k := Nat.log2 n
    15 * n * (k + 1) ≤ 64 * ((gridCells n).length - 4 * (n + 1)) ∧
    2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  dsimp only
  have h2k : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hlt : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hk16 : 16 ≤ Nat.log2 n := by
    apply Classical.byContradiction
    intro h
    have hle15 : Nat.log2 n + 1 ≤ 16 := by omega
    have hp : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hle15
    omega
  have hdy := dyadic_gridCount_bound n (Nat.log2 n) h2k
  refine ⟨?_, h2k, hlt⟩
  have hsub : 8 * (n + 1) ≤ 2 * (gridCells n).length := by
    have : 16 * n ≤ Nat.log2 n * n := Nat.mul_le_mul_right n hk16
    omega
  have hgap2 : (Nat.log2 n - 8) * n ≤ 2 * ((gridCells n).length - 4 * (n + 1)) := by
    have hm : (Nat.log2 n - 8) * n + 8 * n = Nat.log2 n * n := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have h32 := Nat.mul_le_mul_left 32 hgap2
  have hcoef : 15 * (Nat.log2 n + 1) ≤ 32 * (Nat.log2 n - 8) := by omega
  have hmul := Nat.mul_le_mul_right n hcoef
  have ha1 : 15 * n * (Nat.log2 n + 1) = 15 * (Nat.log2 n + 1) * n := by ac_rfl
  have ha2 : 32 * ((Nat.log2 n - 8) * n) = 32 * (Nat.log2 n - 8) * n := by ac_rfl
  omega

/-- Lower bound on `|A_n|` and `N_n` for `n ≥ 48` (both directions of `n = Θ(log N_n)`):
    Every subset of `{i : n/2 < i < n}` (of size `m = (n - 1) / 2`), union `{n}`, has every
    element of degree `⌊n/i⌋ = 1`, hence weight `≤ 1 + m ≤ n + 1`, giving `2^((n-1)/2) ≤ |A_n| ≤ N_n`. -/
theorem uniform_N_two_sided_log_bounds (n : Nat) (hn : 48 ≤ n) :
    let F := FactorUnif n hn
    2 ^ ((n - 1) / 2) ≤ F.N ∧ F.N < 2 ^ (2 * n) ∧
    (n - 1) / 2 ≤ Nat.log2 F.N ∧ Nat.log2 F.N < 2 * n := by
  let F := FactorUnif n hn
  have hn1 : 1 ≤ n := by omega
  -- Upper bound `F.N < 2^(2n)`
  have hN_upper : F.N < 2 ^ (2 * n) := by
    have hsq := F.N_sq_lt
    have hlt : F.N * F.N < 2 ^ (2 * n) * 2 ^ (2 * n) := by
      have hp1 : F.N ^ 2 = F.N * F.N := Nat.pow_two _
      have hp2 : 2 ^ (2 * n) * 2 ^ (2 * n) = 2 ^ (4 * n) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h34 : 2 ^ (3 * n - 1) ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      change F.N ^ 2 < 2 ^ (3 * n - 1) at hsq
      rw [hp1] at hsq; rw [hp2]; omega
    apply Classical.byContradiction
    intro hge
    have hle : 2 ^ (2 * n) ≤ F.N := by omega
    have hmul := Nat.mul_le_mul hle hle
    omega
  let m := (n - 1) / 2
  have hm_lt : m < n := by omega
  let liftHalf (f : Fin m → Bool) : Fin n → Bool := fun j =>
    if j.val = n - 1 then true
    else if h1 : n - 1 - m ≤ j.val ∧ j.val < n - 1 then
      f ⟨j.val - (n - 1 - m), by omega⟩
    else false
  have hlift_wt : ∀ f : Fin m → Bool, maskWeightN n (liftHalf f) ≤ n + 1 := by
    intro f
    unfold maskWeightN
    have haux : ∀ l : List (Fin n),
        ((l.filter (liftHalf f)).map (fun j => n / (j.val + 1))).sum ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons j t ih =>
        rw [List.filter_cons, List.length_cons]
        cases hl : liftHalf f j with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | true =>
          simp only [↓reduceIte, List.map_cons, List.sum_cons]
          have hdiv1 : n / (j.val + 1) = 1 := by
            unfold liftHalf at hl
            by_cases htop : j.val = n - 1
            · have heq : j.val + 1 = n := by omega
              rw [heq]; exact Nat.div_self hn1
            · simp only [htop, ite_false] at hl
              split at hl
              · rename_i hrange
                have hgt : n < 2 * (j.val + 1) := by omega
                have hle : j.val + 1 ≤ n := by omega
                have hge1 : 1 ≤ n / (j.val + 1) := Nat.div_pos hle (by omega)
                have hlt2 : n / (j.val + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
                omega
              · cases hl
          omega
    have h := haux (List.finRange n)
    rw [List.length_finRange] at h
    omega
  let mkHalfMask (f : Fin m → Bool) : MaskN n hn1 :=
    ⟨liftHalf f, by simp [liftHalf], hlift_wt f⟩
  have hmk_inj : ∀ f g : Fin m → Bool, mkHalfMask f = mkHalfMask g → f = g := by
    intro f g heq
    have hmem := congrArg MaskN.mem heq
    funext k
    let j : Fin n := ⟨n - 1 - m + k.val, by omega⟩
    have hj := congrFun hmem j
    have hj1 : j.val ≠ n - 1 := by simp [j]; have := k.isLt; omega
    have hj2 : n - 1 - m ≤ j.val ∧ j.val < n - 1 := by simp [j]; have := k.isLt; omega
    have hidx : (⟨j.val - (n - 1 - m), by omega⟩ : Fin m) = k := by
      apply Fin.ext; simp [j]
    simp only [mkHalfMask, liftHalf, hj1, ite_false, hj2, hidx] at hj
    exact hj
  let halfMasks := (allBoolFnsN m).map mkHalfMask
  have hhm_nd : halfMasks.Nodup := by
    have hinj_map : ∀ {α β : Type} {φ : α → β}, (∀ x y, φ x = φ y → x = y) →
        ∀ l : List α, l.Nodup → (l.map φ).Nodup := by
      intro α β φ hφ l hnd'
      induction l with
      | nil => simp
      | cons a t ih' =>
        rw [List.nodup_cons] at hnd'
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih' hnd'.2⟩
        intro hm; rw [List.mem_map] at hm
        rcases hm with ⟨x, hx, hfx⟩
        exact hnd'.1 (hφ x a hfx ▸ hx)
    exact hinj_map hmk_inj (allBoolFnsN m) (allBoolFnsN_spec m).1
  have hhm_le : halfMasks.length ≤ F.masks.length := by
    have haux : ∀ (l₁ l₂ : List (MaskN n hn1)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l₂ hnd1 hsub1
        rw [List.nodup_cons] at hnd1
        have ha2 : a ∈ l₂ := hsub1 a (List.Mem.head t)
        have herase : (l₂.erase a).length + 1 = l₂.length := by
          have := List.length_erase_of_mem ha2
          have hpos : 0 < l₂.length := List.length_pos_of_mem ha2
          omega
        have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
          intro x hx
          have hxa : x ≠ a := fun h => hnd1.1 (h ▸ hx)
          exact (List.mem_erase_of_ne hxa).mpr (hsub1 x (List.Mem.tail a hx))
        have ih' := ih (l₂.erase a) hnd1.2 hsub'
        rw [List.length_cons]; omega
    exact haux halfMasks F.masks hhm_nd (fun x _ => F.masks_complete x)
  have hN_lower : 2 ^ ((n - 1) / 2) ≤ F.N := by
    have h1 : 2 ^ m ≤ F.masks.length := by
      have : halfMasks.length = 2 ^ m := by
        simp only [halfMasks, List.length_map]; exact (allBoolFnsN_spec m).2.2
      omega
    have hN_ge_masks : F.masks.length ≤ F.N := by
      unfold FactorSystem.N
      have hL_ge : 1 ≤ F.L - 1 := by have := F.hL3; omega
      have hmul : 1 * F.masks.length ≤ (F.L - 1) * (F.arms.length + F.masks.length) :=
        Nat.mul_le_mul hL_ge (Nat.le_add_left _ _)
      omega
    exact Nat.le_trans h1 hN_ge_masks
  have hlog_lo : (n - 1) / 2 ≤ Nat.log2 F.N := by
    have hN_pos : F.N ≠ 0 := by
      have := Nat.pow_pos (a := 2) (n := (n - 1) / 2) (by omega)
      omega
    exact (Nat.le_log2 hN_pos).mpr hN_lower
  have hlog_hi : Nat.log2 F.N < 2 * n := by
    have hN_pos : F.N ≠ 0 := by
      have := Nat.pow_pos (a := 2) (n := (n - 1) / 2) (by omega)
      omega
    exact (Nat.log2_lt hN_pos).mpr hN_upper
  exact ⟨hN_lower, hN_upper, hlog_lo, hlog_hi⟩

/-- Formal `Ω(log N_n · log log N_n)` lower bound in terms of the vertex count `N_n`:
    for all `n ≥ 2^16`, writing `L_N = Nat.log2 N_n`,
    `15 * L_N * Nat.log2 L_N ≤ 128 * (|M_n| - 4 * (n + 1))`. -/
theorem gap_omega_logN_loglogN (n : Nat) (hn : 2 ^ 16 ≤ n) :
    let F := FactorUnif n (by omega)
    let LN := Nat.log2 F.N
    15 * LN * Nat.log2 LN ≤ 128 * ((gridCells n).length - 4 * (n + 1)) := by
  dsimp only
  have h2sided := uniform_N_two_sided_log_bounds n (by omega)
  have h15 := (gap_ge_15_64_n_log2 n hn).1
  have hLN_lt : Nat.log2 (FactorUnif n (by omega)).N < 2 * n := h2sided.2.2.2
  have hlogLN_le : Nat.log2 (Nat.log2 (FactorUnif n (by omega)).N) ≤ Nat.log2 n + 1 := by
    have hpos : 2 * n ≠ 0 := by omega
    have hmono : ∀ a b : Nat, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
      intro a b hab
      by_cases ha : a = 0
      · subst ha; exact Nat.zero_le _
      · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) hab)
    have hmono_app := hmono _ _ (Nat.le_of_lt hLN_lt)
    have h2n : Nat.log2 (2 * n) = Nat.log2 n + 1 := by
      have hge : 2 ^ (Nat.log2 n + 1) ≤ 2 * n := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
      have hlt : 2 * n < 2 ^ (Nat.log2 n + 1 + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        have := (Nat.log2_lt (by omega : n ≠ 0)).mp (Nat.lt_succ_self _)
        omega
      have h1 := (Nat.le_log2 hpos).mpr hge
      have h2 := (Nat.log2_lt hpos).mpr hlt
      omega
    omega
  have hmul : 15 * Nat.log2 (FactorUnif n (by omega)).N *
      Nat.log2 (Nat.log2 (FactorUnif n (by omega)).N) ≤
      15 * (2 * n) * (Nat.log2 n + 1) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_of_lt hLN_lt)) hlogLN_le
  have h2x : 15 * (2 * n) * (Nat.log2 n + 1) = 2 * (15 * n * (Nat.log2 n + 1)) := by ac_rfl
  omega

/-- Limit of the proved multiplicative lower bound approaches `1` as `n → ∞`:
    For every `M ≥ 1` and every `n ≥ max 48 M`, `M * (|M_n| - 4*(n+1)) < (2^(6n-1))^2`. -/
theorem uniform_ratio_lower_bound_limit_one (M : Nat) :
    ∀ n : Nat, max 48 M ≤ n →
      M * ((gridCells n).length - 4 * (n + 1)) < (2 ^ (6 * n - 1)) ^ 2 := by
  intro n hmax
  have hn48 : 48 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hmax
  have hMn : M ≤ n := Nat.le_trans (Nat.le_max_right _ _) hmax
  have hgc_le : (gridCells n).length ≤ n * n := by
    unfold gridCells
    have haux : ∀ l : List Nat, (l.flatMap (fun i => (List.range' 1 (n / i)).map (fun j => (i, j)))).length ≤ l.length * n := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range', List.length_cons]
        have hd : n / a ≤ n := Nat.div_le_self n a
        rw [Nat.add_mul, Nat.one_mul]; omega
    have h := haux (List.range' 1 n)
    rw [List.length_range'] at h
    exact h
  have h1 : M * ((gridCells n).length - 4 * (n + 1)) ≤ n * (n * n) :=
    Nat.mul_le_mul hMn (by omega)
  have hlt2 : ∀ k, k < 2 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ r ih =>
      rw [Nat.pow_succ]
      have := Nat.pow_pos (a := 2) (n := r) (by omega)
      omega
  have h2 : n * (n * n) < 2 ^ (3 * n) := by
    have hnn := Nat.mul_lt_mul_of_lt_of_lt (hlt2 n) (hlt2 n)
    have hnnn := Nat.mul_lt_mul_of_lt_of_lt (hlt2 n) hnn
    have hp : 2 ^ n * (2 ^ n * 2 ^ n) = 2 ^ (3 * n) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hp] at hnnn; exact hnnn
  have h3 : 2 ^ (3 * n) ≤ (2 ^ (6 * n - 1)) ^ 2 := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

/-! ## 4. Numerical & Explanatory Claims -/

private def dpStepB (wk : Nat) (dp : List Nat) : List Nat :=
  dp.take wk ++ List.zipWith (· + ·) (dp.drop wk) dp

private def dpRunB (w : Nat → Nat) : Nat → List Nat
  | 0 => List.replicate 49 1
  | k + 1 => dpStepB (w k) (dpRunB w k)

private def subsetWeightB (k : Nat) (w : Nat → Nat) (f : Fin k → Bool) : Nat :=
  (((List.finRange k).filter f).map (fun i => w i.val)).sum

private theorem dpStepB_length (wk : Nat) (dp : List Nat) : (dpStepB wk dp).length = dp.length := by
  unfold dpStepB
  simp only [List.length_append, List.length_take, List.length_zipWith, List.length_drop]
  omega

private theorem dpRunB_length (w : Nat → Nat) (k : Nat) : (dpRunB w k).length = 49 := by
  induction k with
  | zero => simp [dpRunB]
  | succ m ih => rw [dpRunB, dpStepB_length, ih]

private theorem dpStepB_getElem (wk : Nat) (dp : List Nat) (c : Nat) (hc : c < dp.length) :
    (dpStepB wk dp)[c]'(by rw [dpStepB_length]; exact hc) =
    dp[c]'hc + if h : wk ≤ c then dp[c - wk]'(by omega) else 0 := by
  unfold dpStepB
  by_cases hlt : c < wk
  · have hnot : ¬ wk ≤ c := by omega
    have hlt_take : c < (dp.take wk).length := by simp only [List.length_take]; omega
    rw [List.getElem_append_left hlt_take, List.getElem_take]
    simp only [hnot, ↓reduceDIte, Nat.add_zero]
  · have hge : wk ≤ c := by omega
    have htake_len : (dp.take wk).length = wk := by simp only [List.length_take]; omega
    rw [List.getElem_append_right (by omega)]
    simp only [htake_len, List.getElem_zipWith, List.getElem_drop, hge, ↓reduceDIte]
    have hadd : wk + (c - wk) = c := by omega
    simp only [hadd]

private theorem nodup_filter_b {α : Type} (p : α → Bool) (l : List α) (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases p a with
    | false => exact ih h.2
    | true =>
      simp only [↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_len_le_b {α : Type} (l₁ l₂ : List α)
    (h1 : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha : a ∈ l₂ := hsub a (List.Mem.head t)
    have her := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    have ih' := ih (l₂.erase a) h1.2 (fun x hx =>
      (List.mem_erase_of_ne (fun h => h1.1 (by rwa [h] at hx))).mpr (hsub x (List.Mem.tail a hx)))
    rw [List.length_cons]; omega

private theorem dpRunB_spec (w : Nat → Nat) (k : Nat) :
    ∀ (c : Nat) (hc : c < 49), (dpRunB w k)[c]'(by rw [dpRunB_length]; exact hc) =
      ((allBoolFnsN k).filter (fun f => decide (subsetWeightB k w f ≤ c))).length := by
  have hfin_last : ∀ m, List.finRange (m + 1) =
      (List.finRange m).map (fun i => ⟨i.val, by omega⟩) ++ [⟨m, Nat.lt_succ_self m⟩] := by
    intro m; apply List.ext_getElem
    · simp
    · intro idx h1 _
      simp only [List.length_finRange] at h1
      by_cases hlt : idx < m
      · rw [List.getElem_append_left (by simp; omega)]
        apply Fin.ext; simp
      · have hidx : idx = m := by omega
        rw [List.getElem_append_right (by simp; omega)]
        have hlen : ((List.finRange m).map (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 1)))).length = m := by simp
        simp only [hlen, List.getElem_singleton]
        apply Fin.ext; simp [hidx]
  have hsw_succ : ∀ m (g : Fin (m + 1) → Bool),
      subsetWeightB (m + 1) w g =
      subsetWeightB m w (fun i => g ⟨i.val, by omega⟩) + (if g ⟨m, Nat.lt_succ_self m⟩ then w m else 0) := by
    intro m g
    unfold subsetWeightB
    rw [hfin_last m, List.filter_append, List.map_append, List.sum_append]
    have h1 : ((List.finRange m).map (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 1)))).filter g =
        ((List.finRange m).filter (fun i => g ⟨i.val, by omega⟩)).map (fun i => ⟨i.val, by omega⟩) := by
      rw [List.filter_map]; rfl
    rw [h1, List.map_map]
    have hcomp : ((fun i : Fin (m + 1) => w i.val) ∘ fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 1))) =
        fun i : Fin m => w i.val := rfl
    rw [hcomp]
    cases hg : g ⟨m, Nat.lt_succ_self m⟩ <;> simp [hg]
  have hsplit_bool : ∀ {α : Type} (l : List α) (P Q : α → Bool),
      (l.filter P).length = (l.filter (fun x => P x && !Q x)).length + (l.filter (fun x => P x && Q x)).length := by
    intro α l P Q; induction l with
    | nil => simp
    | cons a t ih => simp only [List.filter_cons]; cases P a <;> cases Q a <;> simp <;> omega
  have hmap_inj_on : ∀ {α β : Type} (f : α → β) (l : List α),
      l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
    intro α β f l hnd hinj; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy))⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
      exact hnd.1 ((hinj a (List.Mem.head t) b (List.Mem.tail a hb) hba.symm) ▸ hb)
  induction k with
  | zero =>
    intro c hc
    have h0 : (dpRunB w 0)[c]'(by rw [dpRunB_length]; exact hc) = 1 := by
      dsimp only [dpRunB]; exact List.getElem_replicate (by simp; exact hc)
    rw [h0]
    have hspec := allBoolFnsN_spec 0
    have hall : ∀ f ∈ allBoolFnsN 0, decide (subsetWeightB 0 w f ≤ c) = true := by
      intro f _; exact decide_eq_true (by simp [subsetWeightB])
    rw [List.filter_eq_self.mpr hall, hspec.2.2]
  | succ m ih =>
    intro c hc
    have hstep := dpStepB_getElem (w m) (dpRunB w m) c (by rw [dpRunB_length]; exact hc)
    change (dpStepB (w m) (dpRunB w m))[c]'(by rw [dpStepB_length, dpRunB_length]; exact hc) = _
    rw [hstep, ih c hc, hsplit_bool (allBoolFnsN (m + 1)) _ (fun g => g ⟨m, Nat.lt_succ_self m⟩)]
    let rest : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun g i => g ⟨i.val, by omega⟩
    let extB (b : Bool) (f : Fin m → Bool) : Fin (m + 1) → Bool := fun i =>
      if h : i.val < m then f ⟨i.val, h⟩ else b
    have hext_rest : ∀ (b : Bool) (g : Fin (m + 1) → Bool), g ⟨m, Nat.lt_succ_self m⟩ = b → extB b (rest g) = g := by
      intro b g hgm; funext i; simp only [extB, rest]
      by_cases hi : i.val < m
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hm : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; simp; omega)
        rw [hm, hgm]
    have hrest_ext : ∀ (b : Bool) (f : Fin m → Bool), rest (extB b f) = f := by
      intro b f; funext i; simp [rest, extB, i.isLt]
    have hext_last : ∀ (b : Bool) (f : Fin m → Bool), extB b f ⟨m, Nat.lt_succ_self m⟩ = b := by
      intro b f; simp [extB]
    have hspec_m := allBoolFnsN_spec m
    have hspec_s := allBoolFnsN_spec (m + 1)
    have hfalse : ((allBoolFnsN (m + 1)).filter (fun g =>
        decide (subsetWeightB (m + 1) w g ≤ c) && !g ⟨m, Nat.lt_succ_self m⟩)).length =
        ((allBoolFnsN m).filter (fun f => decide (subsetWeightB m w f ≤ c))).length := by
      let L1 := (allBoolFnsN (m + 1)).filter (fun g =>
        decide (subsetWeightB (m + 1) w g ≤ c) && !g ⟨m, Nat.lt_succ_self m⟩)
      let L2 := (allBoolFnsN m).filter (fun f => decide (subsetWeightB m w f ≤ c))
      have hnd1 : L1.Nodup := nodup_filter_b _ _ hspec_s.1
      have hnd2 : L2.Nodup := nodup_filter_b _ _ hspec_m.1
      have h12 : L1.length ≤ L2.length := by
        have hnd_map := hmap_inj_on rest L1 hnd1 (fun g1 hg1 g2 hg2 hr => by
          have hb1 : g1 ⟨m, Nat.lt_succ_self m⟩ = false := by
            have h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg1).2).2
            cases hv : g1 ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
          have hb2 : g2 ⟨m, Nat.lt_succ_self m⟩ = false := by
            have h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg2).2).2
            cases hv : g2 ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
          rw [← hext_rest false g1 hb1, ← hext_rest false g2 hb2, hr])
        have hsub : ∀ f ∈ L1.map rest, f ∈ L2 := by
          intro f hf; rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
          have hcond := Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2
          have hbf : g ⟨m, Nat.lt_succ_self m⟩ = false := by cases hv : g ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
          have hwt := of_decide_eq_true hcond.1
          rw [hsw_succ, hbf] at hwt
          exact List.mem_filter.mpr ⟨hspec_m.2.1 _, decide_eq_true (by simpa [rest] using hwt)⟩
        simpa [List.length_map] using nodup_len_le_b (L1.map rest) L2 hnd_map hsub
      have h21 : L2.length ≤ L1.length := by
        have hnd_map := hmap_inj_on (extB false) L2 hnd2 (fun f1 _ f2 _ h => by
          rw [← hrest_ext false f1, ← hrest_ext false f2, h])
        have hsub : ∀ g ∈ L2.map (extB false), g ∈ L1 := by
          intro g hg; rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
          have hwt := of_decide_eq_true (List.mem_filter.mp hf).2
          refine List.mem_filter.mpr ⟨hspec_s.2.1 _, Bool.and_eq_true_iff.mpr ⟨?_, by simp [hext_last]⟩⟩
          apply decide_eq_true; rw [hsw_succ, hext_last]
          have hreq : (fun i : Fin m => extB false f ⟨i.val, by omega⟩) = f := hrest_ext false f
          rw [hreq]; simpa using hwt
        simpa [List.length_map] using nodup_len_le_b (L2.map (extB false)) L1 hnd_map hsub
      exact Nat.le_antisymm h12 h21
    have htrue : ((allBoolFnsN (m + 1)).filter (fun g =>
        decide (subsetWeightB (m + 1) w g ≤ c) && g ⟨m, Nat.lt_succ_self m⟩)).length =
        if h : w m ≤ c then (dpRunB w m)[c - w m]'(by rw [dpRunB_length]; omega) else 0 := by
      by_cases hwm : w m ≤ c
      · simp only [hwm, ↓reduceDIte]
        rw [ih (c - w m) (by omega)]
        let L1 := (allBoolFnsN (m + 1)).filter (fun g =>
          decide (subsetWeightB (m + 1) w g ≤ c) && g ⟨m, Nat.lt_succ_self m⟩)
        let L2 := (allBoolFnsN m).filter (fun f => decide (subsetWeightB m w f ≤ c - w m))
        have hnd1 : L1.Nodup := nodup_filter_b _ _ hspec_s.1
        have hnd2 : L2.Nodup := nodup_filter_b _ _ hspec_m.1
        have h12 : L1.length ≤ L2.length := by
          have hnd_map := hmap_inj_on rest L1 hnd1 (fun g1 hg1 g2 hg2 hr => by
            have hb1 := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg1).2).2
            have hb2 := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg2).2).2
            rw [← hext_rest true g1 hb1, ← hext_rest true g2 hb2, hr])
          have hsub : ∀ f ∈ L1.map rest, f ∈ L2 := by
            intro f hf; rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
            have hcond := Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2
            have hwt := of_decide_eq_true hcond.1
            rw [hsw_succ, hcond.2] at hwt; simp only [↓reduceIte] at hwt
            have hwt' : subsetWeightB m w (rest g) + w m ≤ c := hwt
            exact List.mem_filter.mpr ⟨hspec_m.2.1 _, decide_eq_true (by omega)⟩
          simpa [List.length_map] using nodup_len_le_b (L1.map rest) L2 hnd_map hsub
        have h21 : L2.length ≤ L1.length := by
          have hnd_map := hmap_inj_on (extB true) L2 hnd2 (fun f1 _ f2 _ h => by
            rw [← hrest_ext true f1, ← hrest_ext true f2, h])
          have hsub : ∀ g ∈ L2.map (extB true), g ∈ L1 := by
            intro g hg; rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
            have hwt := of_decide_eq_true (List.mem_filter.mp hf).2
            refine List.mem_filter.mpr ⟨hspec_s.2.1 _, Bool.and_eq_true_iff.mpr ⟨?_, hext_last true f⟩⟩
            apply decide_eq_true; rw [hsw_succ, hext_last]
            have hreq : (fun i : Fin m => extB true f ⟨i.val, by omega⟩) = f := hrest_ext true f
            rw [hreq]; simp only [↓reduceIte]; omega
          simpa [List.length_map] using nodup_len_le_b (L2.map (extB true)) L1 hnd_map hsub
        exact Nat.le_antisymm h12 h21
      · simp only [hwm, ↓reduceDIte]
        have hnil : (allBoolFnsN (m + 1)).filter (fun g =>
            decide (subsetWeightB (m + 1) w g ≤ c) && g ⟨m, Nat.lt_succ_self m⟩) = [] := by
          rw [List.filter_eq_nil_iff]
          intro g _ hcond
          have hc' := Bool.and_eq_true_iff.mp hcond
          have hwt := of_decide_eq_true hc'.1
          rw [hsw_succ, hc'.2] at hwt; simp only [↓reduceIte] at hwt
          omega
        rw [hnil]; rfl
    rw [hfalse, htrue]

/-- Exact value `z_49 = 623,214,762,660`: number of masks in `A_48` of exact weight `49`,
    proved by differencing the cumulative DP counts at capacity `48` and `47`. -/
theorem z49_exact_count :
    (allMasks48.filter (fun A => decide (maskWeight48 A.mem = 49))).length = 623214762660 := by
  have hdp47 : (dpRunB (fun i => 48 / (i + 1)) 47)[47]'(by rw [dpRunB_length]; omega) = 5271465046290 := by
    decide
  let lift47B (f : Fin 47 → Bool) : Fin 48 → Bool := fun i =>
    if h : i.val < 47 then f ⟨i.val, h⟩ else true
  have hmw : ∀ f : Fin 47 → Bool,
      maskWeight48 (lift47B f) = subsetWeightB 47 (fun i => 48 / (i + 1)) f + 1 := by
    intro f
    unfold maskWeight48 subsetWeightB
    have hlast : List.finRange 48 =
        (List.finRange 47).map (fun i : Fin 47 => (⟨i.val, by omega⟩ : Fin 48)) ++ [⟨47, by omega⟩] := by
      decide
    rw [hlast, List.filter_append, List.map_append, List.sum_append]
    have h1 : ((List.finRange 47).map (fun i : Fin 47 => (⟨i.val, by omega⟩ : Fin 48))).filter (lift47B f) =
        ((List.finRange 47).filter f).map (fun i => ⟨i.val, by omega⟩) := by
      rw [List.filter_map]; congr 1
    rw [h1, List.map_map]
    have hcomp : ((fun i : Fin 48 => 48 / (i.val + 1)) ∘ fun i : Fin 47 => (⟨i.val, by omega⟩ : Fin 48)) =
        fun i : Fin 47 => 48 / (i.val + 1) := rfl
    have htail : (([⟨47, by omega⟩] : List (Fin 48)).filter (lift47B f)).map (fun i => 48 / (i.val + 1)) = [1] := by
      have h47 : lift47B f ⟨47, by omega⟩ = true := by
        unfold lift47B
        have hlt : ¬((⟨47, by omega⟩ : Fin 48).val < 47) := by simp
        simp only [hlt, ↓reduceDIte]
      rw [List.filter_cons, h47]
      rfl
    rw [hcomp, htail]; rfl
  -- Bijection between `allMasks48.filter (weight ≤ 48)` and `(allBoolFnsN 47).filter (subsetWeightB ≤ 47)`
  have hle48_len : (allMasks48.filter (fun A => decide (maskWeight48 A.mem ≤ 48))).length = 5271465046290 := by
    have hdp := dpRunB_spec (fun i => 48 / (i + 1)) 47 47 (by omega)
    rw [hdp47] at hdp
    let L1 := allMasks48.filter (fun A => decide (maskWeight48 A.mem ≤ 48))
    let L2 := (allBoolFnsN 47).filter (fun f => decide (subsetWeightB 47 (fun i => 48 / (i + 1)) f ≤ 47))
    have hnd1 : L1.Nodup := nodup_filter_b _ _ allMasks48_nodup
    have hnd2 : L2.Nodup := nodup_filter_b _ _ (allBoolFnsN_spec 47).1
    let toFn (A : Mask48) : Fin 47 → Bool := fun i => A.mem ⟨i.val, by omega⟩
    let ofFn (f : Fin 47 → Bool) (hf : subsetWeightB 47 (fun i => 48 / (i + 1)) f ≤ 47) : Mask48 :=
      ⟨lift47B f, by unfold lift47B; simp, by rw [hmw f]; omega⟩
    have htoFn_inj : ∀ A B : Mask48, toFn A = toFn B → A = B := by
      intro A B h
      have hmem : A.mem = B.mem := by
        funext i
        by_cases hi : i.val < 47
        · exact congrFun h ⟨i.val, hi⟩
        · have hi47 : i = ⟨47, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
          rw [hi47, A.has48, B.has48]
      cases A; cases B; cases hmem; rfl
    have htoFn_lift : ∀ A : Mask48, lift47B (toFn A) = A.mem := by
      intro A; funext i
      by_cases hi : i.val < 47
      · simp [lift47B, toFn, hi]
      · have hi47 : i = ⟨47, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
        rw [hi47, A.has48]; unfold lift47B; simp
    have hmap_inj : ∀ {α β : Type} {φ : α → β}, (∀ x y, φ x = φ y → x = y) →
        ∀ l : List α, l.Nodup → (l.map φ).Nodup := by
      intro α β φ hφ l hnd; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hfx⟩
        exact hnd.1 (hφ x a hfx ▸ hx)
    have h12 : L1.length ≤ L2.length := by
      have hndm := hmap_inj htoFn_inj L1 hnd1
      have hsub : ∀ f ∈ L1.map toFn, f ∈ L2 := by
        intro f hf; rcases List.mem_map.mp hf with ⟨A, hA, rfl⟩
        have hw48 := of_decide_eq_true (List.mem_filter.mp hA).2
        have hm := hmw (toFn A)
        rw [htoFn_lift A] at hm
        exact List.mem_filter.mpr ⟨(allBoolFnsN_spec 47).2.1 _, decide_eq_true (by omega)⟩
      simpa [List.length_map] using nodup_len_le_b (L1.map toFn) L2 hndm hsub
    have h21 : L2.length ≤ L1.length := by
      let mkOpt (f : Fin 47 → Bool) : Option Mask48 :=
        if h : subsetWeightB 47 (fun i => 48 / (i + 1)) f ≤ 47 then some (ofFn f h) else none
      have hfm_len : (L2.filterMap mkOpt).length = L2.length := by
        have haux : ∀ ls : List (Fin 47 → Bool),
            (∀ f ∈ ls, subsetWeightB 47 (fun i => 48 / (i + 1)) f ≤ 47) → (ls.filterMap mkOpt).length = ls.length := by
          intro ls hls; induction ls with
          | nil => rfl
          | cons a t ih =>
            have ha := hls a (List.Mem.head t)
            rw [List.filterMap_cons]
            have ho : mkOpt a = some (ofFn a ha) := by unfold mkOpt; simp [ha]
            rw [ho, List.length_cons, List.length_cons, ih (fun x hx => hls x (List.Mem.tail a hx))]
        exact haux L2 (fun f hf => of_decide_eq_true (List.mem_filter.mp hf).2)
      have hfm_nd : (L2.filterMap mkOpt).Nodup := by
        have haux : ∀ ls : List (Fin 47 → Bool), ls.Nodup → (ls.filterMap mkOpt).Nodup := by
          intro ls hnd; induction ls with
          | nil => simp
          | cons a t ih =>
            rw [List.nodup_cons] at hnd
            rw [List.filterMap_cons]
            cases ho : mkOpt a with
            | none => exact ih hnd.2
            | some M =>
              rw [List.nodup_cons]
              refine ⟨?_, ih hnd.2⟩
              intro hm; rw [List.mem_filterMap] at hm
              rcases hm with ⟨b, hb, hbo⟩
              have hMa : toFn M = a := by
                unfold mkOpt at ho; split at ho
                · cases ho; funext i; simp [toFn, ofFn, lift47B, i.isLt]
                · cases ho
              have hMb : toFn M = b := by
                unfold mkOpt at hbo; split at hbo
                · cases hbo; funext i; simp [toFn, ofFn, lift47B, i.isLt]
                · cases hbo
              exact hnd.1 ((hMa.symm.trans hMb) ▸ hb)
        exact haux L2 hnd2
      have hsub : ∀ A ∈ L2.filterMap mkOpt, A ∈ L1 := by
        intro A hA; rw [List.mem_filterMap] at hA
        rcases hA with ⟨f, hf, hfo⟩
        have hwt := of_decide_eq_true (List.mem_filter.mp hf).2
        have hAeq : A = ofFn f hwt := by
          unfold mkOpt at hfo; simp only [hwt, dite_true] at hfo; cases hfo; rfl
        rw [hAeq]
        refine List.mem_filter.mpr ⟨allMasks48_complete _, decide_eq_true ?_⟩
        change maskWeight48 (lift47B f) ≤ 48
        rw [hmw f]; omega
      rw [← hfm_len]
      exact nodup_len_le_b _ _ hfm_nd hsub
    have heq : L1.length = L2.length := Nat.le_antisymm h12 h21
    rw [heq, ← hdp]
  -- Partition `allMasks48` into `weight ≤ 48` and `weight = 49`
  have hpart : (allMasks48.filter (fun A => decide (maskWeight48 A.mem ≤ 48))).length +
      (allMasks48.filter (fun A => decide (maskWeight48 A.mem = 49))).length = allMasks48.length := by
    have haux : ∀ l : List Mask48,
        (l.filter (fun A => decide (maskWeight48 A.mem ≤ 48))).length +
        (l.filter (fun A => decide (maskWeight48 A.mem = 49))).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons A t ih =>
        rw [List.filter_cons, List.filter_cons, List.length_cons]
        have hle := A.weight_le
        by_cases h : maskWeight48 A.mem ≤ 48
        · have hne : ¬ maskWeight48 A.mem = 49 := by omega
          simp [h, hne]; omega
        · have heq : maskWeight48 A.mem = 49 := by omega
          simp [heq]; omega
    exact haux allMasks48
  have hall := allMasks48_exact_length
  unfold F_exact_48 at hall
  omega

/-- Remark A.1 (`rem:base-exact-N`): exact baseline order `N_128 = 748,624,335,742,748`. -/
theorem N128_exact : Factor48_Base.N = 748624335742748 := by
  unfold FactorSystem.N
  change 2 + (128 - 1) * ((List.finRange 48).length + allMasks48.length) = 748624335742748
  rw [List.length_finRange, allMasks48_exact_length]
  rfl

/-- Fast Dirichlet hyperbola sum `∑_{i=1}^{s} ⌊n / i⌋`. -/
def divPrefixSum (n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => divPrefixSum n s + n / (s + 1)

theorem divPrefixSum_eq (n s : Nat) :
    divPrefixSum n s = ((List.range' 1 s).map (fun i => n / i)).sum := by
  induction s with
  | zero => rfl
  | succ k ih =>
    have hr : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      have haux : ∀ a m, List.range' a (m + 1) = List.range' a m ++ [a + m] := by
        intro a m; induction m generalizing a with
        | zero => simp
        | succ r ihr =>
          calc List.range' a (r + 1 + 1)
              = a :: List.range' (a + 1) (r + 1) := by rw [List.range'_succ]
            _ = a :: (List.range' (a + 1) r ++ [a + 1 + r]) := congrArg (a :: ·) (ihr (a + 1))
            _ = List.range' a (r + 1) ++ [a + (r + 1)] := by
                rw [List.range'_succ, List.cons_append]
                have h1 : a + 1 + r = a + (r + 1) := by omega
                rw [h1]
      simpa [Nat.add_comm] using haux 1 k
    rw [divPrefixSum, ih, hr, List.map_append, List.sum_append]
    simp

/-- Exact Dirichlet hyperbola identity:
    if `s * s ≤ n` and `n < (s + 1) * (s + 1)`, then
    `(gridCells n).length = 2 * divPrefixSum n s - s * s`.
    Reduces `|M_{1200}|` from 1,200 divisions to 34 divisions! -/
theorem gridCells_length_dirichlet (n s : Nat) (hlo : s * s ≤ n) (hhi : n < (s + 1) * (s + 1)) :
    (gridCells n).length + s * s = 2 * divPrefixSum n s := by
  -- Express `(gridCells n).length` as the number of pairs `(i, j)` in `gridCells n`.
  -- Partition `gridCells n` into `{p | p.1 ≤ s}` and `{p | s < p.1}`.
  -- The first set has size `divPrefixSum n s`;
  -- the second set is in bijection via `(i, j) ↦ (j, i)` with `{p ∈ gridCells n | p.1 ≤ s ∧ s < p.2}`,
  -- which has size `divPrefixSum n s - s * s`.
  have hmem : ∀ p : Nat × Nat, p ∈ gridCells n ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ n := by
    intro ⟨i, j⟩
    unfold gridCells
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hb⟩
      rw [List.mem_range'] at ha
      rcases ha with ⟨ka, hka, haeq⟩
      unfold rowCells at hb
      rw [List.mem_map] at hb
      rcases hb with ⟨b, hb, heq⟩
      rw [List.mem_range'] at hb
      rcases hb with ⟨kb, hkb, hbeq⟩
      cases heq
      have hmul : i * j ≤ n := by
        have hle : j ≤ n / i := by omega
        calc i * j ≤ i * (n / i) := Nat.mul_le_mul_left i hle
          _ ≤ n := Nat.mul_div_le n i
      dsimp only; omega
    · rintro ⟨hi, hj, hmul⟩
      dsimp only at hi hj hmul
      refine ⟨i, ?_, ?_⟩
      · rw [List.mem_range']
        have : i ≤ i * j := Nat.le_mul_of_pos_right i (by omega)
        exact ⟨i - 1, by omega, by omega⟩
      · unfold rowCells
        rw [List.mem_map]
        refine ⟨j, ?_, rfl⟩
        rw [List.mem_range']
        have hjle : j ≤ n / i := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
        exact ⟨j - 1, by omega, by omega⟩
  have hnd_gc : (gridCells n).Nodup := by
    unfold gridCells
    have haux : ∀ l : List Nat, l.Nodup →
        (l.flatMap (rowCells n)).Nodup := by
      intro l hnd; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd.2, ?_⟩
        · unfold rowCells
          have hmap_nd : ∀ m : List Nat, m.Nodup → (m.map (fun j => (a, j))).Nodup := by
            intro m hm; induction m with
            | nil => simp
            | cons x tx ihx =>
              rw [List.nodup_cons] at hm
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun h => ?_, ihx hm.2⟩
              rcases List.mem_map.mp h with ⟨y, hy, hxy⟩
              cases hxy; exact hm.1 hy
          exact hmap_nd _ List.nodup_range'
        · intro p hp1 p2 hp2 heq
          subst heq
          unfold rowCells at hp1
          rcases List.mem_map.mp hp1 with ⟨j1, _, rfl⟩
          rcases List.mem_flatMap.mp hp2 with ⟨b, hb, hb2⟩
          unfold rowCells at hb2
          rcases List.mem_map.mp hb2 with ⟨j2, _, hjb⟩
          cases hjb
          exact hnd.1 hb
    exact haux _ List.nodup_range'
  -- Build the explicit list `A = flatMap_{i=1..s} map (i, ·) [1..n/i]` of length `divPrefixSum n s`.
  let A : List (Nat × Nat) :=
    (List.range' 1 s).flatMap (fun i => (List.range' 1 (n / i)).map (fun j => (i, j)))
  have hA_len : A.length = divPrefixSum n s := by
    rw [divPrefixSum_eq]
    have haux : ∀ l : List Nat,
        (l.flatMap (fun i => (List.range' 1 (n / i)).map (fun j => (i, j)))).length =
        (l.map (fun i => n / i)).sum := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, ih]
    exact haux (List.range' 1 s)
  have hA_nd : A.Nodup := by
    have haux : ∀ l : List Nat, l.Nodup →
        (l.flatMap (fun i => (List.range' 1 (n / i)).map (fun j => (i, j)))).Nodup := by
      intro l hnd; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd.2, ?_⟩
        · have hmap_nd : ∀ m : List Nat, m.Nodup → (m.map (fun j => (a, j))).Nodup := by
            intro m hm; induction m with
            | nil => simp
            | cons x tx ihx =>
              rw [List.nodup_cons] at hm; rw [List.map_cons, List.nodup_cons]
              refine ⟨fun h => ?_, ihx hm.2⟩
              rcases List.mem_map.mp h with ⟨y, hy, hxy⟩; cases hxy; exact hm.1 hy
          exact hmap_nd _ List.nodup_range'
        · intro p hp1 p2 hp2 heq; subst heq
          rcases List.mem_map.mp hp1 with ⟨j1, _, rfl⟩
          rcases List.mem_flatMap.mp hp2 with ⟨b, hb, hb2⟩
          rcases List.mem_map.mp hb2 with ⟨j2, _, hjb⟩; cases hjb; exact hnd.1 hb
    exact haux _ List.nodup_range'
  have hA_mem : ∀ p : Nat × Nat, p ∈ A ↔ p ∈ gridCells n ∧ p.1 ≤ s := by
    intro ⟨i, j⟩
    rw [hmem]
    constructor
    · intro hp
      rcases List.mem_flatMap.mp hp with ⟨a, ha, hb⟩
      rw [List.mem_range'] at ha; rcases ha with ⟨ka, hka, haeq⟩
      rcases List.mem_map.mp hb with ⟨b, hb, heq⟩
      rw [List.mem_range'] at hb; rcases hb with ⟨kb, hkb, hbeq⟩
      cases heq
      have hmul : i * j ≤ n := Nat.le_trans (Nat.mul_le_mul_left i (by omega)) (Nat.mul_div_le n i)
      dsimp only; omega
    · rintro ⟨⟨hi, hj, hmul⟩, his⟩
      rw [List.mem_flatMap]
      refine ⟨i, ?_, ?_⟩
      · rw [List.mem_range']; exact ⟨i - 1, by omega, by omega⟩
      · rw [List.mem_map]
        refine ⟨j, ?_, rfl⟩
        rw [List.mem_range']
        have hjle : j ≤ n / i := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
        exact ⟨j - 1, by omega, by omega⟩
  -- Build the square `Sq = [1..s] × [1..s]` of length `s * s`.
  let Sq : List (Nat × Nat) :=
    (List.range' 1 s).flatMap (fun i => (List.range' 1 s).map (fun j => (i, j)))
  have hSq_len : Sq.length = s * s := by
    have haux : ∀ l : List Nat,
        (l.flatMap (fun i => (List.range' 1 s).map (fun j => (i, j)))).length = l.length * s := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range',
          List.length_cons, ih]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have h1 := haux (List.range' 1 s)
    rw [List.length_range'] at h1
    exact h1
  have hSq_nd : Sq.Nodup := by
    have haux : ∀ l : List Nat, l.Nodup →
        (l.flatMap (fun i => (List.range' 1 s).map (fun j => (i, j)))).Nodup := by
      intro l hnd; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd.2, ?_⟩
        · have hmap_nd : ∀ m : List Nat, m.Nodup → (m.map (fun j => (a, j))).Nodup := by
            intro m hm; induction m with
            | nil => simp
            | cons x tx ihx =>
              rw [List.nodup_cons] at hm; rw [List.map_cons, List.nodup_cons]
              refine ⟨fun h => ?_, ihx hm.2⟩
              rcases List.mem_map.mp h with ⟨y, hy, hxy⟩; cases hxy; exact hm.1 hy
          exact hmap_nd _ List.nodup_range'
        · intro p hp1 p2 hp2 heq; subst heq
          rcases List.mem_map.mp hp1 with ⟨j1, _, rfl⟩
          rcases List.mem_flatMap.mp hp2 with ⟨b, hb, hb2⟩
          rcases List.mem_map.mp hb2 with ⟨j2, _, hjb⟩; cases hjb; exact hnd.1 hb
    exact haux _ List.nodup_range'
  have hSq_mem : ∀ p : Nat × Nat, p ∈ Sq ↔ 1 ≤ p.1 ∧ p.1 ≤ s ∧ 1 ≤ p.2 ∧ p.2 ≤ s := by
    intro ⟨i, j⟩
    constructor
    · intro hp
      rcases List.mem_flatMap.mp hp with ⟨a, ha, hb⟩
      rw [List.mem_range'] at ha; rcases ha with ⟨ka, hka, haeq⟩
      rcases List.mem_map.mp hb with ⟨b, hb, heq⟩
      rw [List.mem_range'] at hb; rcases hb with ⟨kb, hkb, hbeq⟩
      cases heq; omega
    · rintro ⟨hi1, hi2, hj1, hj2⟩
      rw [List.mem_flatMap]
      refine ⟨i, ?_, ?_⟩
      · rw [List.mem_range']; exact ⟨i - 1, by omega, by omega⟩
      · rw [List.mem_map]; refine ⟨j, ?_, rfl⟩
        rw [List.mem_range']; exact ⟨j - 1, by omega, by omega⟩
  -- Helper: partition length of `l` by any boolean predicate `P`.
  have hpart : ∀ {α : Type} (l : List α) (P : α → Bool),
      l.length = (l.filter P).length + (l.filter (fun x => !P x)).length := by
    intro α l P; induction l with
    | nil => simp
    | cons a t ih => simp only [List.filter_cons]; cases P a <;> simp <;> omega
  -- Helper: `Nodup` lists with same membership have equal length.
  have hsame_len : ∀ {α : Type} [DecidableEq α] (l₁ l₂ : List α),
      l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length := by
    intro α _ l₁ l₂ h1 h2 hiff
    exact Nat.le_antisymm
      (nodup_len_le_b l₁ l₂ h1 (fun x hx => (hiff x).mp hx))
      (nodup_len_le_b l₂ l₁ h2 (fun x hx => (hiff x).mpr hx))
  -- 1. `gridCells n` partitions into `P1 = (p.1 ≤ s)` and `P2 = !(p.1 ≤ s)`.
  have hgc_part := hpart (gridCells n) (fun p => decide (p.1 ≤ s))
  -- 2. `(gridCells n).filter (p.1 ≤ s)` has the same elements as `A`.
  have hlen1 : ((gridCells n).filter (fun p => decide (p.1 ≤ s))).length = A.length := by
    apply hsame_len _ _ (nodup_filter_b _ _ hnd_gc) hA_nd
    intro p; simp [List.mem_filter, hA_mem]
  -- 3. `A` partitions into `(p.2 ≤ s)` and `!(p.2 ≤ s)`.
  have hA_part := hpart A (fun p => decide (p.2 ≤ s))
  -- 4. `A.filter (p.2 ≤ s)` has the same elements as `Sq`.
  have hlenSq : (A.filter (fun p => decide (p.2 ≤ s))).length = Sq.length := by
    apply hsame_len _ _ (nodup_filter_b _ _ hA_nd) hSq_nd
    intro p; simp only [List.mem_filter, hA_mem, hmem, hSq_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hi, hj, _⟩, his⟩, hjs⟩; exact ⟨hi, his, hj, hjs⟩
    · rintro ⟨hi, his, hj, hjs⟩
      exact ⟨⟨⟨hi, hj, Nat.le_trans (Nat.mul_le_mul his hjs) hlo⟩, his⟩, hjs⟩
  -- 5. `(gridCells n).filter (!(p.1 ≤ s))` is in bijection via `Prod.swap` with `A.filter (!(p.2 ≤ s))`.
  have hlen2 : ((gridCells n).filter (fun p => !decide (p.1 ≤ s))).length =
      (A.filter (fun p => !decide (p.2 ≤ s))).length := by
    let L1 := (gridCells n).filter (fun p => !decide (p.1 ≤ s))
    let L2 := A.filter (fun p => !decide (p.2 ≤ s))
    have hnd1 : L1.Nodup := nodup_filter_b _ _ hnd_gc
    have hnd2 : L2.Nodup := nodup_filter_b _ _ hA_nd
    have hmap_nd : (L1.map Prod.swap).Nodup := by
      have haux : ∀ l : List (Nat × Nat), l.Nodup → (l.map Prod.swap).Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons x t ih =>
          rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hl.2⟩
          rcases List.mem_map.mp hm with ⟨y, hy, hxy⟩
          have : y = x := by cases x; cases y; simp [Prod.swap] at hxy; cases hxy.1; cases hxy.2; rfl
          exact hl.1 (this ▸ hy)
      exact haux L1 hnd1
    have hiff : ∀ p : Nat × Nat, p ∈ L1.map Prod.swap ↔ p ∈ L2 := by
      intro ⟨i, j⟩
      constructor
      · intro hp
        rcases List.mem_map.mp hp with ⟨⟨a, b⟩, hab, hsw⟩
        simp only [Prod.swap] at hsw; cases hsw
        dsimp only [L1] at hab; rw [List.mem_filter] at hab
        have hgc_ji := (hmem (j, i)).mp hab.1
        dsimp only at hgc_ji
        have hj_gt : s < j := by
          have : ¬(j ≤ s) := by intro h; simp [h] at hab
          omega
        have hi_le : i ≤ s := by
          by_cases h : i ≤ s
          · exact h
          · have hge : (s + 1) * (s + 1) ≤ j * i := Nat.mul_le_mul (by omega) (by omega)
            omega
        dsimp only [L2]; rw [List.mem_filter]
        refine ⟨(hA_mem (i, j)).mpr ⟨(hmem (i, j)).mpr ⟨hgc_ji.2.1, hgc_ji.1, by rw [Nat.mul_comm]; exact hgc_ji.2.2⟩, hi_le⟩, ?_⟩
        simp [show ¬(j ≤ s) by omega]
      · intro hp
        dsimp only [L2] at hp; rw [List.mem_filter] at hp
        have hA_ij := (hA_mem (i, j)).mp hp.1
        have hgc_ij := (hmem (i, j)).mp hA_ij.1
        have hj_gt : s < j := by
          have : ¬(j ≤ s) := by intro h; simp [h] at hp
          omega
        rw [List.mem_map]
        refine ⟨(j, i), ?_, rfl⟩
        dsimp only [L1]; rw [List.mem_filter]
        refine ⟨(hmem (j, i)).mpr ⟨hgc_ij.2.1, hgc_ij.1, by rw [Nat.mul_comm]; exact hgc_ij.2.2⟩, ?_⟩
        simp [show ¬(j ≤ s) by omega]
    have hlen_map := hsame_len (L1.map Prod.swap) L2 hmap_nd hnd2 hiff
    rw [List.length_map] at hlen_map
    exact hlen_map
  omega

/-- All 12 rows of Table 1 (`tab:gaps`), including exact `|M_n|`, `4(n+1)`, and signed difference
    `(|M_n| : Int) - 4*(n+1)` (including `-4` at `n = 47`).
    Uses Dirichlet's hyperbola identity (`≤ 34` divisions per row) for instant kernel checking. -/
theorem table1_all_12_entries :
    ((gridCells 47).length = 188 ∧ ((gridCells 47).length : Int) - 4 * 48 = -4) ∧
    ((gridCells 48).length = 198 ∧ ((gridCells 48).length : Int) - 4 * 49 = 2) ∧
    ((gridCells 49).length = 201 ∧ ((gridCells 49).length : Int) - 4 * 50 = 1) ∧
    ((gridCells 50).length = 207 ∧ ((gridCells 50).length : Int) - 4 * 51 = 3) ∧
    ((gridCells 53).length = 219 ∧ ((gridCells 53).length : Int) - 4 * 54 = 3) ∧
    ((gridCells 60).length = 261 ∧ ((gridCells 60).length : Int) - 4 * 61 = 17) ∧
    ((gridCells 100).length = 482 ∧ ((gridCells 100).length : Int) - 4 * 101 = 78) ∧
    ((gridCells 200).length = 1098 ∧ ((gridCells 200).length : Int) - 4 * 201 = 294) ∧
    ((gridCells 256).length = 1466 ∧ ((gridCells 256).length : Int) - 4 * 257 = 438) ∧
    ((gridCells 512).length = 3280 ∧ ((gridCells 512).length : Int) - 4 * 513 = 1228) ∧
    ((gridCells 1000).length = 7069 ∧ ((gridCells 1000).length : Int) - 4 * 1001 = 3065) ∧
    ((gridCells 1200).length = 8712 ∧ ((gridCells 1200).length : Int) - 4 * 1201 = 3908) := by
  have hval : ∀ n s v : Nat, s * s ≤ n → n < (s + 1) * (s + 1) →
      v + s * s = 2 * divPrefixSum n s → (gridCells n).length = v := by
    intro n s v hlo hhi hv
    have hd := gridCells_length_dirichlet n s hlo hhi
    omega
  have h47 : (gridCells 47).length = 188 := hval 47 6 188 (by decide) (by decide) (by decide)
  have h48 : (gridCells 48).length = 198 := hval 48 6 198 (by decide) (by decide) (by decide)
  have h49 : (gridCells 49).length = 201 := hval 49 7 201 (by decide) (by decide) (by decide)
  have h50 : (gridCells 50).length = 207 := hval 50 7 207 (by decide) (by decide) (by decide)
  have h53 : (gridCells 53).length = 219 := hval 53 7 219 (by decide) (by decide) (by decide)
  have h60 : (gridCells 60).length = 261 := hval 60 7 261 (by decide) (by decide) (by decide)
  have h100 : (gridCells 100).length = 482 := hval 100 10 482 (by decide) (by decide) (by decide)
  have h200 : (gridCells 200).length = 1098 := hval 200 14 1098 (by decide) (by decide) (by decide)
  have h256 : (gridCells 256).length = 1466 := hval 256 16 1466 (by decide) (by decide) (by decide)
  have h512 : (gridCells 512).length = 3280 := hval 512 22 3280 (by decide) (by decide) (by decide)
  have h1000 : (gridCells 1000).length = 7069 := hval 1000 31 7069 (by decide) (by decide) (by decide)
  have h1200 : (gridCells 1200).length = 8712 := hval 1200 34 8712 (by decide) (by decide) (by decide)
  refine ⟨⟨h47, by omega⟩, ⟨h48, by omega⟩, ⟨h49, by omega⟩, ⟨h50, by omega⟩,
          ⟨h53, by omega⟩, ⟨h60, by omega⟩, ⟨h100, by omega⟩, ⟨h200, by omega⟩,
          ⟨h256, by omega⟩, ⟨h512, by omega⟩, ⟨h1000, by omega⟩, ⟨h1200, by omega⟩⟩

private theorem mul4_expand (x : Nat) : 4 * x = x + (x + (x + x)) := by omega
private theorem mul5_expand (x : Nat) : 5 * x = x + (x + (x + (x + x))) := by omega
private theorem mul10_expand (x : Nat) : 10 * x = x + (x + (x + (x + (x + (x + (x + (x + (x + x)))))))) := by omega

private theorem hpure_gap (n : Nat) (hn : 82 ≤ n)
    (q1 q2 q3 q4 q5 q6 q10 q15 q20 q30 : Nat)
    (h1 : 60 * n ≤ 60 * q1) (h2 : 30 * n ≤ 60 * q2 + 30) (h3 : 20 * n ≤ 60 * q3 + 40)
    (h4 : 15 * n ≤ 60 * q4 + 45) (h5 : 12 * n ≤ 60 * q5 + 48) (h6 : 10 * n ≤ 60 * q6 + 50)
    (h10 : 24 * n ≤ 60 * q10 + 216) (h15 : 20 * n ≤ 60 * q15 + 280)
    (h20 : 15 * n ≤ 60 * q20 + 285) (h30 : 20 * n ≤ 60 * q30 + 580) :
    4 * (n + 1) + 2 ≤ q1 + q2 + q3 + q4 + q5 + q6 + q10 + q15 + q20 + q30 + (n - 30) := by
  have hsum := Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4
    (Nat.add_le_add h5 (Nat.add_le_add h6 (Nat.add_le_add h10 (Nat.add_le_add h15
    (Nat.add_le_add h20 h30))))))))
  have hlhs : 60 * n + (30 * n + (20 * n + (15 * n + (12 * n + (10 * n +
      (24 * n + (20 * n + (15 * n + 20 * n)))))))) = 226 * n := by omega
  have hrhs : 60 * q1 + (60 * q2 + 30 + (60 * q3 + 40 + (60 * q4 + 45 + (60 * q5 + 48 +
      (60 * q6 + 50 + (60 * q10 + 216 + (60 * q15 + 280 + (60 * q20 + 285 + (60 * q30 + 580))))))))) =
      60 * (q1 + q2 + q3 + q4 + q5 + q6 + q10 + q15 + q20 + q30) + 1574 := by
    have hconst : 1574 = 30 + (40 + (45 + (48 + (50 + (216 + (280 + (285 + 580))))))) := rfl
    rw [hconst]
    simp only [Nat.mul_add]
    ac_rfl
  rw [hlhs, hrhs] at hsum
  generalize q1 + q2 + q3 + q4 + q5 + q6 + q10 + q15 + q20 + q30 = S at hsum ⊢
  omega

/-- Elementary block lower bound: for every `n ≥ 82`, `|M_n| ≥ 4(n + 1) + 2`.
    Proved purely algebraically by bounding `⌊n / i⌋` on 10 explicit intervals up to `30` plus `1` on `[31, n]`. -/
theorem gridCells_gap_ge_2_of_ge_82 (n : Nat) (hn : 82 ≤ n) :
    4 * (n + 1) + 2 ≤ (gridCells n).length := by
  have hgc_sum : (gridCells n).length = ((List.range' 1 n).map (fun i => n / i)).sum := by
    unfold gridCells
    have haux : ∀ l : List Nat,
        (l.flatMap (rowCells n)).length =
        (l.map (fun i => n / i)).sum := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, rowCells, ih]
    exact haux (List.range' 1 n)
  rw [hgc_sum]
  have hsplit_range : ∀ a k₁ k₂,
      List.range' a (k₁ + k₂) = List.range' a k₁ ++ List.range' (a + k₁) k₂ := by
    intro a k₁; induction k₁ generalizing a with
    | zero => intro k₂; simp
    | succ r ih =>
      intro k₂
      rw [Nat.succ_add, List.range'_succ, List.range'_succ, List.cons_append, ih (a + 1) k₂]
      have : a + 1 + r = a + (r + 1) := by omega
      rw [this]
  have hlen_eq : 30 + (n - 30) = n := by omega
  have hpart : List.range' 1 n = List.range' 1 30 ++ List.range' 31 (n - 30) := by
    have := hsplit_range 1 30 (n - 30)
    rwa [hlen_eq] at this
  rw [hpart, List.map_append, List.sum_append]
  have htail : n - 30 ≤ ((List.range' 31 (n - 30)).map (fun i => n / i)).sum := by
    have haux : ∀ l : List Nat, (∀ i ∈ l, 1 ≤ n / i) → l.length ≤ (l.map (fun i => n / i)).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have ha := hl a (List.Mem.head t)
        have ht := ih (fun x hx => hl x (List.Mem.tail a hx))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have hlen : (List.range' 31 (n - 30)).length = n - 30 := List.length_range'
    have h1 : (List.range' 31 (n - 30)).length ≤ ((List.range' 31 (n - 30)).map (fun i => n / i)).sum := by
      apply haux
      intro i hi; rw [List.mem_range'] at hi; rcases hi with ⟨k, hk, heq⟩
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hdiv_mono : ∀ a b : Nat, 0 < a → a ≤ b → n / b ≤ n / a := by
    intro a b ha hab
    exact (Nat.le_div_iff_mul_le ha).mpr
      (Nat.le_trans (Nat.mul_le_mul_left (n / b) hab) (by rw [Nat.mul_comm]; exact Nat.mul_div_le n b))
  have hhead :
      n / 1 + n / 2 + n / 3 + n / 4 + n / 5 + n / 6 +
      4 * (n / 10) + 5 * (n / 15) + 5 * (n / 20) + 10 * (n / 30) ≤
      ((List.range' 1 30).map (fun i => n / i)).sum := by
    have h7 : n / 10 ≤ n / 7 := hdiv_mono 7 10 (by omega) (by omega)
    have h8 : n / 10 ≤ n / 8 := hdiv_mono 8 10 (by omega) (by omega)
    have h9 : n / 10 ≤ n / 9 := hdiv_mono 9 10 (by omega) (by omega)
    have h11 : n / 15 ≤ n / 11 := hdiv_mono 11 15 (by omega) (by omega)
    have h12 : n / 15 ≤ n / 12 := hdiv_mono 12 15 (by omega) (by omega)
    have h13 : n / 15 ≤ n / 13 := hdiv_mono 13 15 (by omega) (by omega)
    have h14 : n / 15 ≤ n / 14 := hdiv_mono 14 15 (by omega) (by omega)
    have h16 : n / 20 ≤ n / 16 := hdiv_mono 16 20 (by omega) (by omega)
    have h17 : n / 20 ≤ n / 17 := hdiv_mono 17 20 (by omega) (by omega)
    have h18 : n / 20 ≤ n / 18 := hdiv_mono 18 20 (by omega) (by omega)
    have h19 : n / 20 ≤ n / 19 := hdiv_mono 19 20 (by omega) (by omega)
    have h21 : n / 30 ≤ n / 21 := hdiv_mono 21 30 (by omega) (by omega)
    have h22 : n / 30 ≤ n / 22 := hdiv_mono 22 30 (by omega) (by omega)
    have h23 : n / 30 ≤ n / 23 := hdiv_mono 23 30 (by omega) (by omega)
    have h24 : n / 30 ≤ n / 24 := hdiv_mono 24 30 (by omega) (by omega)
    have h25 : n / 30 ≤ n / 25 := hdiv_mono 25 30 (by omega) (by omega)
    have h26 : n / 30 ≤ n / 26 := hdiv_mono 26 30 (by omega) (by omega)
    have h27 : n / 30 ≤ n / 27 := hdiv_mono 27 30 (by omega) (by omega)
    have h28 : n / 30 ≤ n / 28 := hdiv_mono 28 30 (by omega) (by omega)
    have h29 : n / 30 ≤ n / 29 := hdiv_mono 29 30 (by omega) (by omega)
    have h30 : List.range' 1 30 =
        [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] := by
      decide
    rw [h30]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have b1 : 4 * (n / 10) ≤ n / 7 + (n / 8 + (n / 9 + n / 10)) := by
      rw [mul4_expand]
      exact Nat.add_le_add h7 (Nat.add_le_add h8 (Nat.add_le_add h9 (Nat.le_refl _)))
    have b2 : 5 * (n / 15) ≤ n / 11 + (n / 12 + (n / 13 + (n / 14 + n / 15))) := by
      rw [mul5_expand]
      exact Nat.add_le_add h11 (Nat.add_le_add h12 (Nat.add_le_add h13 (Nat.add_le_add h14 (Nat.le_refl _))))
    have b3 : 5 * (n / 20) ≤ n / 16 + (n / 17 + (n / 18 + (n / 19 + n / 20))) := by
      rw [mul5_expand]
      exact Nat.add_le_add h16 (Nat.add_le_add h17 (Nat.add_le_add h18 (Nat.add_le_add h19 (Nat.le_refl _))))
    have b4 : 10 * (n / 30) ≤ n / 21 + (n / 22 + (n / 23 + (n / 24 + (n / 25 +
        (n / 26 + (n / 27 + (n / 28 + (n / 29 + n / 30)))))))) := by
      rw [mul10_expand]
      exact Nat.add_le_add h21 (Nat.add_le_add h22 (Nat.add_le_add h23 (Nat.add_le_add h24
        (Nat.add_le_add h25 (Nat.add_le_add h26 (Nat.add_le_add h27 (Nat.add_le_add h28
        (Nat.add_le_add h29 (Nat.le_refl _)))))))))
    have s_comb := Nat.add_le_add (Nat.le_refl (n / 1 + n / 2 + n / 3 + n / 4 + n / 5 + n / 6))
      (Nat.add_le_add b1 (Nat.add_le_add b2 (Nat.add_le_add b3 b4)))
    have hassoc :
        n / 1 + (n / 2 + (n / 3 + (n / 4 + (n / 5 + (n / 6 +
        (n / 7 + (n / 8 + (n / 9 + (n / 10 + (n / 11 + (n / 12 + (n / 13 + (n / 14 + (n / 15 +
        (n / 16 + (n / 17 + (n / 18 + (n / 19 + (n / 20 + (n / 21 + (n / 22 + (n / 23 + (n / 24 +
        (n / 25 + (n / 26 + (n / 27 + (n / 28 + (n / 29 + n / 30)))))))))))))))))))))))))))) =
        (n / 1 + n / 2 + n / 3 + n / 4 + n / 5 + n / 6) +
        ((n / 7 + (n / 8 + (n / 9 + n / 10))) +
         ((n / 11 + (n / 12 + (n / 13 + (n / 14 + n / 15)))) +
          ((n / 16 + (n / 17 + (n / 18 + (n / 19 + n / 20)))) +
           (n / 21 + (n / 22 + (n / 23 + (n / 24 + (n / 25 +
            (n / 26 + (n / 27 + (n / 28 + (n / 29 + n / 30)))))))))))) := by
      ac_rfl
    rw [hassoc]
    have hnorm :
        n / 1 + n / 2 + n / 3 + n / 4 + n / 5 + n / 6 +
        4 * (n / 10) + 5 * (n / 15) + 5 * (n / 20) + 10 * (n / 30) =
        (n / 1 + n / 2 + n / 3 + n / 4 + n / 5 + n / 6) +
        (4 * (n / 10) + (5 * (n / 15) + (5 * (n / 20) + 10 * (n / 30)))) := by
      ac_rfl
    rw [hnorm]
    exact s_comb
  have hdiv_ub : ∀ d : Nat, 0 < d → n ≤ d * (n / d) + (d - 1) := by
    intro d hd
    have hdm := Nat.div_add_mod n d
    have hmlt := Nat.mod_lt n hd
    omega
  have hmul_ub : ∀ (c d : Nat), 0 < d → c * n ≤ (c * d) * (n / d) + c * (d - 1) := by
    intro c d hd
    have h := Nat.mul_le_mul_left c (hdiv_ub d hd)
    rw [Nat.mul_add, ← Nat.mul_assoc] at h
    exact h
  have m1 : 60 * n ≤ 60 * (n / 1) := by rw [Nat.div_one]; exact Nat.le_refl _
  have m2 : 30 * n ≤ 60 * (n / 2) + 30 := hmul_ub 30 2 (by omega)
  have m3 : 20 * n ≤ 60 * (n / 3) + 40 := hmul_ub 20 3 (by omega)
  have m4 : 15 * n ≤ 60 * (n / 4) + 45 := hmul_ub 15 4 (by omega)
  have m5 : 12 * n ≤ 60 * (n / 5) + 48 := hmul_ub 12 5 (by omega)
  have m6 : 10 * n ≤ 60 * (n / 6) + 50 := hmul_ub 10 6 (by omega)
  have m10 : 24 * n ≤ 60 * (4 * (n / 10)) + 216 := by
    rw [← Nat.mul_assoc]; exact hmul_ub 24 10 (by omega)
  have m15 : 20 * n ≤ 60 * (5 * (n / 15)) + 280 := by
    rw [← Nat.mul_assoc]; exact hmul_ub 20 15 (by omega)
  have m20 : 15 * n ≤ 60 * (5 * (n / 20)) + 285 := by
    rw [← Nat.mul_assoc]; exact hmul_ub 15 20 (by omega)
  have m30 : 20 * n ≤ 60 * (10 * (n / 30)) + 580 := by
    rw [← Nat.mul_assoc]; exact hmul_ub 20 30 (by omega)
  have hcomb := hpure_gap n hn (n/1) (n/2) (n/3) (n/4) (n/5) (n/6) (4*(n/10)) (5*(n/15)) (5*(n/20)) (10*(n/30))
    m1 m2 m3 m4 m5 m6 m10 m15 m20 m30
  exact Nat.le_trans hcomb (Nat.add_le_add hhead htail)

/-- Fast verified range checker for `48 ≤ n ≤ 81`, `n ≠ 49`, using Dirichlet hyperbola (`s ≤ 9`). -/
private def checkGap48to81 : List (Nat × Nat) :=
  [(48,6), (50,7), (51,7), (52,7), (53,7), (54,7), (55,7), (56,7), (57,7), (58,7),
   (59,7), (60,7), (61,7), (62,7), (63,7), (64,8), (65,8), (66,8), (67,8), (68,8),
   (69,8), (70,8), (71,8), (72,8), (73,8), (74,8), (75,8), (76,8), (77,8), (78,8),
   (79,8), (80,8), (81,9)]

/-- Unique minimum `+1` of `|M_n| - 4(n+1)` over ALL `n ≥ 48` is attained uniquely at `n = 49`! -/
theorem gap_unique_minimum_at_49 :
    (gridCells 49).length - 4 * (49 + 1) = 1 ∧
    ∀ n : Nat, 48 ≤ n → n ≠ 49 → 2 ≤ (gridCells n).length - 4 * (n + 1) := by
  refine ⟨by have h := table1_all_12_entries.2.2.1.1; omega, ?_⟩
  have hlist_ok : checkGap48to81.all (fun p =>
      decide (p.2 * p.2 ≤ p.1 ∧ p.1 < (p.2 + 1) * (p.2 + 1) ∧
              4 * (p.1 + 1) + 2 + p.2 * p.2 ≤ 2 * divPrefixSum p.1 p.2)) = true := by
    decide
  have hmem_range : ∀ n : Nat, 48 ≤ n → n ≤ 81 → n ≠ 49 →
      ∃ s, (n, s) ∈ checkGap48to81 := by
    intro n hlo hhi hne
    have hcov : ((List.range' 48 34).filter (fun m => decide (m ≠ 49))).all
        (fun m => checkGap48to81.any (fun p => decide (p.1 = m))) = true := by
      decide
    have hnin : n ∈ (List.range' 48 34).filter (fun m => decide (m ≠ 49)) := by
      rw [List.mem_filter, List.mem_range']
      exact ⟨⟨n - 48, by omega, by omega⟩, decide_eq_true hne⟩
    have hany := List.all_eq_true.mp hcov n hnin
    rcases List.any_eq_true.mp hany with ⟨⟨m, s⟩, hms, hmeq⟩
    have heq : m = n := of_decide_eq_true hmeq
    subst heq
    exact ⟨s, hms⟩
  intro n hn hne
  by_cases h82 : 82 ≤ n
  · have := gridCells_gap_ge_2_of_ge_82 n h82; omega
  · rcases hmem_range n hn (by omega) hne with ⟨s, hs⟩
    have hprop := of_decide_eq_true (List.all_eq_true.mp hlist_ok (n, s) hs)
    dsimp only at hprop
    have hd := gridCells_length_dirichlet n s hprop.1 hprop.2.1
    omega

/-- Exact compact sizing arithmetic displayed in Appendix A (`app:compact`):
    multiplicity sum = 47, exact values of `N_100`, `N_100^2 < 2^99`, `N_99`, `N_99^2 ≥ 2^98`. -/
theorem compact_sizing_exact_numbers :
    (1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 3 + 4 + 8 + 23 = 47) ∧
    (2 + 99 * (48 + F_exact_48) = 583573301090804) ∧
    (583573301090804 ^ 2 = 340557797746018181056253366416) ∧
    (2 ^ 99 = 633825300114114700748351602688) ∧
    (340557797746018181056253366416 < 633825300114114700748351602688) ∧
    (2 + 98 * (48 + F_exact_48) = 577678621281806) ∧
    (577678621281806 ^ 2 = 333712589486048244018466621636) ∧
    (2 ^ 98 = 316912650057057350374175801344) ∧
    (316912650057057350374175801344 ≤ 333712589486048244018466621636) := by
  decide

/-- Remark 3.5 (`rem:erasure`): retaining surviving eligible credits `(T1 ∪ T2) ∩ R(z')`
    on a non-rising move preserves all four clauses of the Forward Live-Token Invariant! -/
theorem remark_erasure_alternative_step (S : IncidenceSystem)
    {P0 : Nat} {L : List S.Token} {C C' : S.Config}
    (hreal : S.Realizes L C)
    (hinv : S.Invariant P0 L)
    (hstep : S.PebbleStep C C') :
    ∃ (z' : S.SqVert) (pNew : Nat) (T₁ T₂ : List (S.Arm × S.Arm)) (rest : List S.Token),
      let T_ret := (T₁ ++ T₂).filter (fun c => decide (c ∈ S.RList z'))
      S.Realizes ({ z := z', p := pNew, T := T_ret } :: rest) C' ∧
      S.Invariant P0 ({ z := z', p := pNew, T := T_ret } :: rest) := by
  rcases hstep with ⟨z, z', hedge, hge2, hCz, hCz', hCother⟩
  have hne : z ≠ z' := S.sqEdge_ne hedge
  have htok2 : 2 ≤ S.tokensAt L z := by rw [hreal z]; exact hge2
  rcases S.extract_two_at htok2 with
    ⟨τ₁, τ₂, rest, h1z, h2z, h1m, h2m, hrest_sub, htok_eq, hpile_eq, hnd_split⟩
  have hnd_all : (τ₁.T ++ τ₂.T ++ S.allCredits rest).Nodup := hnd_split hinv.credits_nodup
  have hnd_pair : (τ₁.T ++ τ₂.T).Nodup := (List.nodup_append.mp hnd_all).1
  have hnd_rest : (S.allCredits rest).Nodup := (List.nodup_append.mp hnd_all).2.1
  have hdisj : ∀ c ∈ τ₁.T ++ τ₂.T, ∀ d ∈ S.allCredits rest, c ≠ d :=
    (List.nodup_append.mp hnd_all).2.2
  let T_ret : List (S.Arm × S.Arm) := (τ₁.T ++ τ₂.T).filter (fun c => decide (c ∈ S.RList z'))
  let τ_new : S.Token := { z := z', p := τ₁.p + τ₂.p, T := T_ret }
  refine ⟨z', τ₁.p + τ₂.p, τ₁.T, τ₂.T, rest, ?_, ?_⟩
  · -- Realizes `C'`
    intro w
    have hw_old := htok_eq w
    rw [hreal w] at hw_old
    by_cases hwz' : w = z'
    · subst hwz'
      have hne' : w ≠ z := hne.symm
      simp only [hne', ↓reduceIte, Nat.zero_add] at hw_old
      have hcons : S.tokensAt (τ_new :: rest) w = 1 + S.tokensAt rest w := by
        unfold IncidenceSystem.tokensAt; simp [τ_new]; omega
      rw [hcons, ← hw_old, hCz']; omega
    · have hcons : S.tokensAt (τ_new :: rest) w = S.tokensAt rest w := by
        unfold IncidenceSystem.tokensAt
        simp only [List.filter_cons, τ_new, decide_eq_false (Ne.symm hwz'), Bool.false_eq_true, ↓reduceIte]
      rw [hcons]
      by_cases hwz : w = z
      · subst hwz
        simp only [↓reduceIte] at hw_old
        omega
      · simp only [hwz, ↓reduceIte, Nat.zero_add] at hw_old
        rw [← hw_old, hCother w hwz hwz']
  · -- Invariant (I1)–(I4)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (I1) pile_le
      have hp : S.pileSum (τ_new :: rest) = τ₁.p + τ₂.p + S.pileSum rest := by
        unfold IncidenceSystem.pileSum; simp [τ_new]
      rw [hp, ← hpile_eq]
      exact hinv.pile_le
    · -- (I2) credits_nodup
      change (T_ret ++ S.allCredits rest).Nodup
      rw [List.nodup_append]
      exact ⟨nodup_filter_b _ _ hnd_pair, hnd_rest,
        fun c hc d hd => hdisj c (List.mem_filter.mp hc).1 d hd⟩
    · -- (I3) eligible
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hrest
      · intro c hc
        exact of_decide_eq_true (List.mem_filter.mp hc).2
      · exact hinv.eligible τ (hrest_sub τ hrest)
    · -- (I4) weight_ok
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hrest
      · change S.W z' ≤ τ₁.p + τ₂.p + 4 * T_ret.length
        have hw1 : S.W z ≤ τ₁.p + 4 * τ₁.T.length := h1z ▸ hinv.weight_ok τ₁ h1m
        have hw2 : S.W z ≤ τ₂.p + 4 * τ₂.T.length := h2z ▸ hinv.weight_ok τ₂ h2m
        by_cases hrise : S.sqLevel z' = S.sqLevel z + 1
        · have hW : S.W z' = 2 * S.W z := (S.rising_edge_R_subset hedge hrise).2
          have hall_in : ∀ c ∈ τ₁.T ++ τ₂.T, decide (c ∈ S.RList z') = true := by
            intro c hc
            apply decide_eq_true
            rcases List.mem_append.mp hc with hc1 | hc2
            · exact (S.rising_edge_R_subset hedge hrise).1 c (h1z ▸ hinv.eligible τ₁ h1m c hc1)
            · exact (S.rising_edge_R_subset hedge hrise).1 c (h2z ▸ hinv.eligible τ₂ h2m c hc2)
          have hfilt_eq : T_ret = τ₁.T ++ τ₂.T := List.filter_eq_self.mpr hall_in
          rw [hfilt_eq, List.length_append]; omega
        · have hstep_le := S.sqEdge_level_step hedge
          have hW_le : S.W z' ≤ S.W z :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hsub_R : ∀ c ∈ τ₁.T ++ τ₂.T, c ∈ S.RList z := by
            intro c hc
            rcases List.mem_append.mp hc with hc1 | hc2
            · exact h1z ▸ hinv.eligible τ₁ h1m c hc1
            · exact h2z ▸ hinv.eligible τ₂ h2m c hc2
          have hlen_R : (τ₁.T ++ τ₂.T).length ≤ (S.RList z).length :=
            nodup_len_le_b _ _ hnd_pair hsub_R
          have h4R := S.four_mul_R_le_W z
          rw [List.length_append] at hlen_R
          omega
      · exact hinv.weight_ok τ (hrest_sub τ hrest)

/-- Remark 4.7 (`rem:weighted-trap`):
    Assigning weight `w(i) = ⌊48/i⌋` to arm `i ∈ {1..48}` gives total weight `198`,
    while EVERY admissible mask `A ∈ A_48` captures weight `≤ 49` (so `2 * 49 < 198`,
    failing weighted half-coverage!). -/
theorem remark_weighted_trap_counterexample :
    let w : Fin 48 → Nat := fun i => 48 / (i.val + 1)
    ((List.finRange 48).map w).sum = 198 ∧
    ∀ A : Mask48,
      2 * (((List.finRange 48).filter A.mem).map w).sum < ((List.finRange 48).map w).sum := by
  dsimp only
  have htot : ((List.finRange 48).map (fun i : Fin 48 => 48 / (i.val + 1))).sum = 198 := by decide
  refine ⟨htot, ?_⟩
  intro A
  have hle : (((List.finRange 48).filter A.mem).map (fun i : Fin 48 => 48 / (i.val + 1))).sum ≤ 49 :=
    A.weight_le
  omega

end GraphPebbling.PaperB
