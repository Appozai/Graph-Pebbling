import TargetTriangle
import CommonRemainder

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open TargetSaving Prepub.Demand Prepub.Remainder

namespace Prepub.TargetDiam

set_option maxHeartbeats 2000000

/-!
# Universal Diameter-Chunk & High-Support Target Pebbling Theorems

Establishes universal structural target-pebbling bounds valid on **ALL** finite connected graphs
(arbitrary order, arbitrary diameter, arbitrary subadditivity gap `t · π(G) - π_t(G)`):

1. **Zero-Loss Matching + Diameter-Chunk Upper Bound (`diam_chunk_target_bound`):**
   For EVERY connected `G` with `HasDiam G m` and EVERY demand `D` of mass `t ≥ 1` and support `s`:
   `piDist G h D ≤ (t - 1) * 2 ^ m + (G.order - s) * (2 ^ m - 1) + 1`.
2. **Unconditional Near-Full-Support Ordinary Target (`near_full_support_ordinary_target`):**
   For EVERY finite connected graph `G` (ZERO hypotheses on `G`!) and EVERY demand `D` of mass `t ≥ 1`
   with `G.order - 1 ≤ supportSize G D` (demanding all vertices or all-but-one vertex):
   `piDist G h D ≤ piK G h (mass G D)`.
3. **Full-Support Strong Target (`full_support_strong_target_of_order_le_pow`):**
   Whenever `HasDiam G m`, `G.order ≤ 2 ^ m`, and `supportSize G D = G.order`:
   `piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1`.
4. **Sharpened Multi-Hit Greedy Bound (`greedy_multi_hit_bound`) & High-Support Ordinary Target
   (`high_support_ordinary_target`, `class_zero_high_support_ordinary_target`):**
   Combines the volume cap on `tail m C₁` with a sharpened `j`-hit greedy extraction
   (`saveSum s j` strictly improving `TargetTriangle` for all `j < s`) to prove Ordinary Target
   whenever `piK G h 1 ≤ G.order + d`, `G.order - s ≤ s`, and
   `3 * (G.order - s) + 2 * d ≤ 2 * 2 ^ m - 1` (covering a `(2/3) * 2^m`-wide support band on
   EVERY Class-0 graph of diameter `m`, even when `π_t(G) ≪ t · π(G)`!).
5. **Minimal Counterexample Marginal-Price Barriers (`min_ordinary_counterexample_margin`,
   `min_strong_counterexample_margin`):**
   Derives universal `k = m + 1` marginal-price bounds directly from `UniversalSaving.hit_count`
   (without pulling in heavy finite counterexample modules).
-/

section CoreTarget

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- Every nonempty finite connected graph achieves some exact diameter `m`. -/
theorem exists_hasDiam_of_connected {G : Graph V} (h : Connected G) (v0 : V) :
    ∃ m, HasDiam G m := by
  haveI : Nonempty V := ⟨v0⟩
  let ecc : Board V := fun x => top G.verts (fun y => d h x y)
  obtain ⟨x0, hx0⟩ := attain G ecc
  obtain ⟨y0, hy0⟩ := attain G (fun y => d h x0 y)
  refine ⟨d h x0 y0, ?_, ⟨x0, y0, metric h x0 y0⟩⟩
  intro u v
  refine ⟨d h u v, ?_, (metric h u v).1⟩
  have h1 : d h u v ≤ ecc u := le_top (fun y => d h u y) (G.complete v)
  have h2 : ecc u ≤ top G.verts ecc := le_top ecc (G.complete u)
  rw [← hx0] at h2
  have h3 : ecc x0 = d h x0 y0 := hy0.symm
  omega

/-- Pointwise zero-loss matching board `min C D`. -/
def matchMin (C D : Board V) : Board V := fun v => min (C v) (D v)

omit [DecidableEq V] in
/-- Zero-loss pointwise matching `M = matchMin C D`, leaving disjoint `C₁ = C - M` and `D₁ = D - M`. -/
theorem zero_loss_match_reduction {G : Graph V} (C D : Board V) :
    (∀ v, 0 < minus D (matchMin C D) v → minus C (matchMin C D) v = 0) ∧
    mass G (matchMin C D) + mass G (minus C (matchMin C D)) = mass G C ∧
    mass G (matchMin C D) + mass G (minus D (matchMin C D)) = mass G D ∧
    supportSize G D ≤ supportSize G (minus D (matchMin C D)) + mass G (matchMin C D) ∧
    (¬ CoversDist G C D → ¬ CoversDist G (minus C (matchMin C D)) (minus D (matchMin C D))) := by
  have hdisj : ∀ v, 0 < minus D (matchMin C D) v → minus C (matchMin C D) v = 0 := by
    intro v hv; simp only [minus, matchMin] at hv ⊢; omega
  have hC : addBoard (matchMin C D) (minus C (matchMin C D)) = C := by
    funext v; simp only [addBoard, minus, matchMin]; omega
  have hD : addBoard (matchMin C D) (minus D (matchMin C D)) = D := by
    funext v; simp only [addBoard, minus, matchMin]; omega
  have hmC : mass G (matchMin C D) + mass G (minus C (matchMin C D)) = mass G C := by
    rw [← mass_add, hC]
  have hmD : mass G (matchMin C D) + mass G (minus D (matchMin C D)) = mass G D := by
    rw [← mass_add, hD]
  have hsupp : supportSize G D ≤ supportSize G (minus D (matchMin C D)) + mass G (matchMin C D) := by
    rw [← marks_count, ← marks_count, ← mass_add]
    apply mass_mono G; intro v
    simp only [marks, addBoard, minus, matchMin]
    by_cases h1 : 0 < D v <;> by_cases h2 : 0 < D v - min (C v) (D v) <;> simp [h1, h2] <;> omega
  have hfail : ¬ CoversDist G C D →
      ¬ CoversDist G (minus C (matchMin C D)) (minus D (matchMin C D)) := by
    intro hno hcov
    apply hno
    have hM : CoversDist G (matchMin C D) (matchMin C D) :=
      ⟨matchMin C D, .refl _, leBoard_refl _⟩
    have hadd := coversDist_add G hM hcov
    rw [hC, hD] at hadd
    exact hadd
  exact ⟨hdisj, hmC, hmD, hsupp, hfail⟩

omit [DecidableEq V] in
/-- Tail mass upper bound when `C1` is zero on `supp(D1)`:
    `mass G (tail m C1) ≤ (G.order - supportSize G D1) * (2 ^ m - 1)`. -/
private theorem tail_mass_le_disjoint (G : Graph V) (m : Nat) {C1 D1 : Board V}
    (hdisj : ∀ v, 0 < D1 v → C1 v = 0) :
    mass G (tail m C1) ≤ (G.order - supportSize G D1) * (2 ^ m - 1) := by
  have hpos : 0 < 2 ^ m := Nat.one_le_two_pow
  have hle : leBoard (tail m C1) (fun v => if 0 < D1 v then 0 else 2 ^ m - 1) := by
    intro v
    by_cases hv : 0 < D1 v
    · simp [tail, hv, hdisj v hv]
    · simp only [tail, hv, ↓reduceIte]
      have hlt := Nat.mod_lt (C1 v) hpos
      omega
  have hm := mass_mono G hle
  have hsum : mass G (fun v => if 0 < D1 v then 0 else 2 ^ m - 1) +
      supportSize G D1 * (2 ^ m - 1) = G.order * (2 ^ m - 1) := by
    rw [← marks_count, Nat.mul_comm (mass G (marks D1)), ← scale_mass, ← mass_add]
    unfold mass Graph.order
    rw [← total_const]
    apply total_congr; intro v _
    by_cases hv : 0 < D1 v <;> simp [addBoard, scale, marks, hv]
  have hsle : supportSize G D1 ≤ G.order := List.length_filter_le _ _
  have hsub : (G.order - supportSize G D1) * (2 ^ m - 1) + supportSize G D1 * (2 ^ m - 1) =
      G.order * (2 ^ m - 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hsle]
  omega

/-- **Universal Diameter-Chunk Target Upper Bound:**
    For EVERY connected `G` with `HasDiam G m` and EVERY demand `D` with `1 ≤ mass G D`:
    `piDist G h D ≤ (mass G D - 1) * 2 ^ m + (G.order - supportSize G D) * (2 ^ m - 1) + 1`. -/
theorem diam_chunk_target_bound {G : Graph V} (h : Connected G) {m : Nat} (hdiam : HasDiam G m)
    (D : Board V) (hpos : 1 ≤ mass G D) :
    piDist G h D ≤ (mass G D - 1) * 2 ^ m + (G.order - supportSize G D) * (2 ^ m - 1) + 1 := by
  apply piDist_le_of_upper
  intro C hC
  apply Classical.byContradiction; intro hfail
  obtain ⟨hdisj, hmC, hmD, hsupp, hfail1⟩ := zero_loss_match_reduction (G := G) C D
  let M := matchMin C D
  let C1 := minus C M
  let D1 := minus D M
  change mass G M + mass G C1 = mass G C at hmC
  change mass G M + mass G D1 = mass G D at hmD
  change supportSize G D ≤ supportSize G D1 + mass G M at hsupp
  have hfail1' : ¬ CoversDist G C1 D1 := hfail1 hfail
  have ht1_pos : 1 ≤ mass G D1 := by
    by_cases hz : mass G D1 = 0
    · exfalso; apply hfail1'
      refine ⟨C1, .refl C1, fun v => ?_⟩
      unfold mass at hz
      have := le_total_of_mem (f := D1) (G.complete v); omega
    · omega
  have hfewer : mass G (chunks m C1) < mass G D1 := fewer h hdiam hfail1'
  have hcnt := count G m C1
  have htail : mass G (tail m C1) ≤ (G.order - supportSize G D1) * (2 ^ m - 1) := tail_mass_le_disjoint G m hdisj
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsle : supportSize G D ≤ G.order := List.length_filter_le _ _
  have hs1le : supportSize G D1 ≤ G.order := List.length_filter_le _ _
  have hr_eq : mass G M + (mass G D1 - 1) * 2 ^ m + (G.order - supportSize G D1) * (2 ^ m - 1) ≤
      (mass G D - 1) * 2 ^ m + (G.order - supportSize G D) * (2 ^ m - 1) := by
    -- Cancel `r * (2 ^ m - 1)` against `(G.order - s1) - (G.order - s) ≤ r`!
    have h1 : (mass G D1 - 1) * 2 ^ m + mass G M * 2 ^ m = (mass G D - 1) * 2 ^ m := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2 : mass G M + mass G M * (2 ^ m - 1) = mass G M * 2 ^ m := by
      have := (Nat.mul_add (mass G M) 1 (2 ^ m - 1)).symm
      rw [Nat.mul_one, show 1 + (2 ^ m - 1) = 2 ^ m by omega] at this
      omega
    have h3 : (G.order - supportSize G D1) * (2 ^ m - 1) ≤
        (G.order - supportSize G D) * (2 ^ m - 1) + mass G M * (2 ^ m - 1) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hchk : mass G (chunks m C1) * 2 ^ m ≤ (mass G D1 - 1) * 2 ^ m :=
    Nat.mul_le_mul_right (2 ^ m) (by omega)
  omega

/-- **Unconditional Near-Full-Support Ordinary Target Theorem:**
    For **EVERY** finite connected graph `G` (arbitrary order, arbitrary diameter, ZERO extra
    hypotheses!) and **EVERY** demand `D` of mass `t ≥ 1` with `G.order - 1 ≤ supportSize G D`
    (demanding all vertices or all-but-one vertex), Ordinary Target holds:
    `piDist G h D ≤ piK G h (mass G D)`. -/
theorem near_full_support_ordinary_target {G : Graph V} (h : Connected G) (D : Board V)
    (hpos : 1 ≤ mass G D) (hnear : G.order - 1 ≤ supportSize G D) :
    piDist G h D ≤ piK G h (mass G D) := by
  obtain ⟨v0, _⟩ := positive G D hpos
  obtain ⟨m, hdiam⟩ := exists_hasDiam_of_connected h v0
  have hbd := diam_chunk_target_bound h hdiam D hpos
  have hfl := stack_floor h hdiam (mass G D)
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hk : G.order - supportSize G D ≤ 1 := by omega
  have hmul : (G.order - supportSize G D) * (2 ^ m - 1) ≤ 2 ^ m - 1 := by
    have := Nat.mul_le_mul_right (2 ^ m - 1) hk; simpa using this
  have hstep : (mass G D - 1) * 2 ^ m + 2 ^ m = mass G D * 2 ^ m := by
    have := (Nat.add_mul (mass G D - 1) 1 (2 ^ m)).symm
    rw [Nat.one_mul, Nat.sub_add_cancel hpos] at this; exact this
  omega

/-- **Universal Full-Support Strong Target for Graphs with `G.order ≤ 2 ^ diam(G)`:**
    Whenever `HasDiam G m`, `G.order ≤ 2 ^ m`, `1 ≤ mass G D`, and `supportSize G D = G.order`,
    Strong Target `piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1` holds! -/
theorem full_support_strong_target_of_order_le_pow {G : Graph V} (h : Connected G)
    {m : Nat} (hdiam : HasDiam G m) (hord : G.order ≤ 2 ^ m)
    (D : Board V) (hpos : 1 ≤ mass G D) (hfull : supportSize G D = G.order) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 := by
  have hbd := diam_chunk_target_bound h hdiam D hpos
  have hfl := stack_floor h hdiam (mass G D)
  have hstep : (mass G D - 1) * 2 ^ m + 2 ^ m = mass G D * 2 ^ m := by
    have := (Nat.add_mul (mass G D - 1) 1 (2 ^ m)).symm
    rw [Nat.one_mul, Nat.sub_add_cancel hpos] at this; exact this
  rw [hfull, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hbd
  omega

/-! ### Part 2: Sharpened Greedy `j`-Hit Saving & High-Support Ordinary Target -/

/-- Cumulative support saving over `j` greedy hits starting from demand support `s`:
    `saveSum s j = ∑_{i=0}^{j-1} (max 1 (s - i) - 1)`. -/
def saveSum : Nat → Nat → Nat
  | _, 0 => 0
  | s, j + 1 => (s - 1) + saveSum (max 1 (s - 1)) j

theorem saveSum_mono_left {s1 s2 : Nat} (hs : s1 ≤ s2) (j : Nat) :
    saveSum s1 j ≤ saveSum s2 j := by
  induction j generalizing s1 s2 with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    simp only [saveSum]
    have h1 : s1 - 1 ≤ s2 - 1 := by omega
    have h2 : max 1 (s1 - 1) ≤ max 1 (s2 - 1) := by omega
    have h3 := ih h2
    omega

theorem saveSum_lipschitz {s1 s2 : Nat} (hs1 : 1 ≤ s1) (hs : s1 ≤ s2) (j : Nat) :
    saveSum s2 j ≤ saveSum s1 j + j * (s2 - s1) := by
  induction j generalizing s1 s2 with
  | zero => simp [saveSum]
  | succ j ih =>
    simp only [saveSum]
    have h1 : max 1 (s1 - 1) ≤ max 1 (s2 - 1) := by omega
    have h2 : max 1 (s2 - 1) - max 1 (s1 - 1) ≤ s2 - s1 := by omega
    have hih := ih (by omega : 1 ≤ max 1 (s1 - 1)) h1
    have hmul : j * (max 1 (s2 - 1) - max 1 (s1 - 1)) ≤ j * (s2 - s1) :=
      Nat.mul_le_mul_left j h2
    rw [Nat.succ_mul]
    omega

theorem two_mul_saveSum_eq {s j : Nat} (hjs : j ≤ s) :
    2 * saveSum s j + j * (j - 1) = 2 * (j * (s - 1)) := by
  induction j generalizing s with
  | zero => simp [saveSum]
  | succ j ih =>
    simp only [saveSum]
    by_cases hj0 : j = 0
    · subst hj0; simp [saveSum]
    · have hmax : max 1 (s - 1) = s - 1 := by omega
      rw [hmax]
      have hih := ih (s := s - 1) (by omega)
      have h1 : (j + 1) * (j + 1 - 1) = j * (j - 1) + 2 * j := by
        have : j + 1 - 1 = j := by omega
        rw [this]
        have hjj : j * (j - 1) + j = j * j := by
          have := (Nat.mul_add j (j - 1) 1).symm
          rw [Nat.mul_one, show j - 1 + 1 = j by omega] at this; exact this
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (j + 1) * (s - 1) = (s - 1) + j * (s - 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have h3 : j * (s - 1 - 1) + j = j * (s - 1) := by
        have := (Nat.mul_add j (s - 1 - 1) 1).symm
        rw [Nat.mul_one, show s - 1 - 1 + 1 = s - 1 by omega] at this; exact this
      omega

/-- **Sharpened Greedy `j`-Hit Extraction:**
    For ANY connected `G`, ANY demand `D`, and ANY `j ≤ mass G D`, if
    `j * piK G h 1 ≤ mass G C + saveSum (supportSize G D) j`, then `C` covers SOME
    sub-demand `E ≤ D` of mass `j`! -/
theorem greedy_multi_hit_exists {G : Graph V} (h : Connected G) :
    ∀ j (C D : Board V), j ≤ mass G D →
      j * piK G h 1 ≤ mass G C + saveSum (supportSize G D) j →
      ∃ E : Board V, leBoard E D ∧ mass G E = j ∧ CoversDist G C E := by
  intro j
  induction j with
  | zero =>
    intro C D _ _
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, total_zero_of_all_zero (fun _ _ => rfl),
      ⟨C, .refl C, fun _ => Nat.zero_le _⟩⟩
  | succ j ih =>
    intro C D hj hbud
    have hpos : 0 < mass G D := by omega
    obtain ⟨hs1, hsn, _⟩ := size G D hpos
    have hp := order_le h hpos
    have hsave_le : saveSum (supportSize G D) (j + 1) ≤ (j + 1) * piK G h 1 := by
      have hrec : ∀ n s, s ≤ piK G h 1 → saveSum s n ≤ n * piK G h 1 := by
        intro n; induction n with
        | zero => intro _ _; simp [saveSum]
        | succ n ihn =>
          intro s hs; simp only [saveSum, Nat.succ_mul]
          have := ihn (max 1 (s - 1)) (by omega)
          omega
      exact hrec (j + 1) (supportSize G D) (Nat.le_trans hsn hp)
    let q := piK G h 1 - (supportSize G D - 1)
    have hq_le : q ≤ mass G C := by
      simp only [saveSum, Nat.succ_mul] at hbud
      have hrem : saveSum (max 1 (supportSize G D - 1)) j ≤ j * piK G h 1 := by
        have hrec : ∀ n s, s ≤ piK G h 1 → saveSum s n ≤ n * piK G h 1 := by
          intro n; induction n with
          | zero => intro _ _; simp [saveSum]
          | succ n ihn =>
            intro s hs; simp only [saveSum, Nat.succ_mul]
            have := ihn (max 1 (s - 1)) (by omega)
            omega
        exact hrec j (max 1 (supportSize G D - 1)) (by omega)
      dsimp only [q]; omega
    obtain ⟨A, hAC, hAm⟩ := trim_board G C q hq_le
    have haux : piK G h 1 + 1 ≤ mass G A + supportSize G D := by
      dsimp only [q] at hAm; omega
    obtain ⟨B, hBA, hBm, x, hx, hwin⟩ := cheap h hpos (k := 1) (q := q) haux (by rw [Nat.one_mul]; omega)
    have hBC : leBoard B C := leBoard_trans hBA hAC
    have hmrest := mass_rest G hBC
    have hmd := mass_decAt G hx
    have hsd := supportSize_decAt_ge G D x
    have hsave_m : saveSum (max 1 (supportSize G D - 1)) j ≤ saveSum (supportSize G (decAt D x)) j := by
      by_cases hj0 : j = 0
      · subst hj0; simp [saveSum]
      · exact saveSum_mono_left (by
          have hpos' : 0 < mass G (decAt D x) := by omega
          have := (size G (decAt D x) hpos').1; omega) j
    have hbud' : j * piK G h 1 ≤ mass G (fun v => C v - B v) + saveSum (supportSize G (decAt D x)) j := by
      simp only [saveSum, Nat.succ_mul] at hbud
      dsimp only [q] at hBm
      omega
    obtain ⟨E', hE'D, hE'm, hE'cov⟩ := ih (fun v => C v - B v) (decAt D x) (by omega) hbud'
    let E : Board V := addBoard E' (single x 1)
    refine ⟨E, ?_, ?_, ?_⟩
    · intro v
      have h1 := hE'D v
      by_cases hvx : v = x
      · subst hvx; simp only [E, addBoard, single, ↓reduceIte]; simp only [decAt, ↓reduceIte] at h1; omega
      · simp only [E, addBoard, single, hvx, ↓reduceIte, Nat.add_zero]
        simp only [decAt, hvx, ↓reduceIte] at h1; exact h1
    · simp only [E, mass_add, mass_single, hE'm]
    · have hadd := coversDist_add G hE'cov (delivers_iff_coversDist_single.mp hwin)
      exact coversDist_mono G (fun v => by have := hBC v; simp only [addBoard]; omega) hadd

/-- **Universal High-Support Ordinary Target Theorem:**
    For **EVERY** connected graph `G` with `HasDiam G m` (`1 ≤ m`) and `piK G h 1 ≤ G.order + d`,
    and **EVERY** demand `D` (`1 ≤ mass G D`) whose undemanded count `k = G.order - supportSize G D`
    satisfies `k ≤ supportSize G D` and `3 * k + 2 * d ≤ 2 * 2 ^ m - 1`:
    **Ordinary Target holds: `piDist G h D ≤ piK G h (mass G D)`!** -/
theorem high_support_ordinary_target {G : Graph V} (h : Connected G)
    {m d : Nat} (hdiam : HasDiam G m) (hm : 1 ≤ m)
    (hsl : piK G h 1 ≤ G.order + d) (D : Board V) (_hpos : 1 ≤ mass G D)
    (hks : G.order - supportSize G D ≤ supportSize G D)
    (hband : 3 * (G.order - supportSize G D) + 2 * d ≤ 2 * 2 ^ m - 1) :
    piDist G h D ≤ piK G h (mass G D) := by
  have hfl := stack_floor h hdiam (mass G D)
  apply Nat.le_trans _ hfl
  apply piDist_le_of_upper
  intro C hC
  apply Classical.byContradiction; intro hfail
  obtain ⟨hdisj, hmC, hmD, hsupp, hfail1⟩ := zero_loss_match_reduction (G := G) C D
  let M := matchMin C D
  let C1 := minus C M
  let D1 := minus D M
  change mass G M + mass G C1 = mass G C at hmC
  change mass G M + mass G D1 = mass G D at hmD
  change supportSize G D ≤ supportSize G D1 + mass G M at hsupp
  have hfail1' : ¬ CoversDist G C1 D1 := hfail1 hfail
  have ht1_pos : 1 ≤ mass G D1 := by
    by_cases hz : mass G D1 = 0
    · exfalso; apply hfail1'
      refine ⟨C1, .refl C1, fun v => ?_⟩
      unfold mass at hz
      have := le_total_of_mem (f := D1) (G.complete v); omega
    · omega
  have hfewer : mass G (chunks m C1) < mass G D1 := fewer h hdiam hfail1'
  let j := mass G D1 - mass G (chunks m C1)
  have hj_pos : 1 ≤ j := by dsimp only [j]; omega
  have hj_le : j ≤ mass G D1 := by dsimp only [j]; omega
  have hcnt := count G m C1
  have hpow : 2 ≤ 2 ^ m := by
    have := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hm
    simpa using this
  let k := G.order - supportSize G D
  have hsle : supportSize G D ≤ G.order := List.length_filter_le _ _
  have hs1le : supportSize G D1 ≤ G.order := List.length_filter_le _ _
  by_cases hjk : k ≤ j
  · -- Regime 1 (`j ≥ k`): volume cap on `tail m C1` beats `mass G D * 2 ^ m`!
    have htail : mass G (tail m C1) ≤ (G.order - supportSize G D1) * (2 ^ m - 1) := tail_mass_le_disjoint G m hdisj
    have hchk : mass G (chunks m C1) * 2 ^ m + j * 2 ^ m = mass G D1 * 2 ^ m := by
      rw [← Nat.add_mul]; congr 1; dsimp only [j]; omega
    have hM_eq : mass G M + mass G M * (2 ^ m - 1) = mass G M * 2 ^ m := by
      have := (Nat.mul_add (mass G M) 1 (2 ^ m - 1)).symm
      rw [Nat.mul_one, show 1 + (2 ^ m - 1) = 2 ^ m by omega] at this; omega
    have hD_eq : mass G D1 * 2 ^ m + mass G M * 2 ^ m = mass G D * 2 ^ m := by
      rw [← Nat.add_mul]; congr 1; omega
    have hsub : (G.order - supportSize G D1) * (2 ^ m - 1) ≤
        k * (2 ^ m - 1) + mass G M * (2 ^ m - 1) := by
      rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; dsimp only [k]; omega
    have hkj : k * 2 ^ m ≤ j * 2 ^ m := Nat.mul_le_mul_right _ hjk
    have hk_strict : k * (2 ^ m - 1) < k * 2 ^ m ∨ k = 0 := by
      by_cases hk0 : k = 0
      · exact .inr hk0
      · left; have := Nat.mul_add k (2 ^ m - 1) 1
        rw [Nat.mul_one, show 2 ^ m - 1 + 1 = 2 ^ m by omega] at this; omega
    rcases hk_strict with hlt | hk0
    · omega
    · have : k * (2 ^ m - 1) = 0 := by rw [hk0]; simp
      have : 1 * 2 ^ m ≤ j * 2 ^ m := Nat.mul_le_mul_right _ hj_pos
      omega
  · -- Regime 2 (`1 ≤ j < k`): sharpened greedy `j`-hit bound on `tail m C1`!
    have hj_lt_k : j < k := by omega
    have hj_le_s : j ≤ supportSize G D := by dsimp only [k] at hj_lt_k; omega
    have hmiss_all : ∀ E, leBoard E D1 → mass G E = j → ¬ CoversDist G (tail m C1) E := by
      intro E hED hEm
      exact miss h hdiam hfail1' E hED (by dsimp only [j] at hEm; omega)
    have htail_lt : mass G (tail m C1) + saveSum (supportSize G D1) j < j * piK G h 1 := by
      apply Nat.lt_of_not_ge; intro hge
      obtain ⟨E, hED, hEm, hcov⟩ := greedy_multi_hit_exists h j (tail m C1) D1 hj_le hge
      exact hmiss_all E hED hEm hcov
    have hs1_pos : 1 ≤ supportSize G D1 := (size G D1 ht1_pos).1
    have hs1_le_s : supportSize G D1 ≤ supportSize G D := by
      rw [← marks_count, ← marks_count]
      apply mass_mono G; intro v; simp only [marks, D1, minus, M, matchMin]
      by_cases h1 : 0 < D v <;> by_cases h2 : 0 < D v - min (C v) (D v) <;> simp [h1, h2] <;> omega
    have hlip := saveSum_lipschitz hs1_pos hs1_le_s j
    have h2save := two_mul_saveSum_eq hj_le_s
    have hj_le_pow : j ≤ 2 ^ m - 1 := by dsimp only [k] at hj_lt_k hband; omega
    have hjr : j * (supportSize G D - supportSize G D1) ≤ mass G M * (2 ^ m - 1) := by
      have h1 : j * (supportSize G D - supportSize G D1) ≤ j * mass G M :=
        Nat.mul_le_mul_left j (by omega)
      have h2 : j * mass G M ≤ (2 ^ m - 1) * mass G M := Nat.mul_le_mul_right _ hj_le_pow
      rw [Nat.mul_comm (2 ^ m - 1)] at h2
      exact Nat.le_trans h1 h2
    have hchk : mass G (chunks m C1) * 2 ^ m + j * 2 ^ m = mass G D1 * 2 ^ m := by
      rw [← Nat.add_mul]; congr 1; dsimp only [j]; omega
    have hM_eq : mass G M + mass G M * (2 ^ m - 1) = mass G M * 2 ^ m := by
      have := (Nat.mul_add (mass G M) 1 (2 ^ m - 1)).symm
      rw [Nat.mul_one, show 1 + (2 ^ m - 1) = 2 ^ m by omega] at this; omega
    have hD_eq : mass G D1 * 2 ^ m + mass G M * 2 ^ m = mass G D * 2 ^ m := by
      rw [← Nat.add_mul]; congr 1; omega
    -- Show `2 * (j * piK G h 1 - saveSum s j) ≤ 2 * (j * 2 ^ m)` (in fact strictly `<` or `+ 1`!)
    have hpi_bd : 2 * (j * piK G h 1) ≤ 2 * saveSum (supportSize G D) j + 2 * (j * 2 ^ m) := by
      have h1 : 2 * (j * piK G h 1) ≤ 2 * (j * (G.order + d)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left j hsl)
      have h2 : 2 * (j * (G.order + d)) =
          2 * (j * (supportSize G D - 1)) + j * (2 * k + 2 * d + 2) := by
        have heq : 2 * (G.order + d) = 2 * (supportSize G D - 1) + (2 * k + 2 * d + 2) := by
          dsimp only [k]; omega
        have := congrArg (j * ·) heq
        rw [Nat.mul_add j] at this
        have hL : j * (2 * (G.order + d)) = 2 * (j * (G.order + d)) := by rw [Nat.mul_left_comm]
        have hR1 : j * (2 * (supportSize G D - 1)) = 2 * (j * (supportSize G D - 1)) := by
          rw [Nat.mul_left_comm]
        rw [hL, hR1] at this; exact this
      have h3 : j * (2 * k + 2 * d + 2) + j * (j - 1) ≤ 2 * (j * 2 ^ m) := by
        rw [← Nat.mul_add]
        have hlin : (2 * k + 2 * d + 2) + (j - 1) ≤ 2 * 2 ^ m := by
          dsimp only [k] at hj_lt_k hband ⊢; omega
        have hmul := Nat.mul_le_mul_left j hlin
        rw [Nat.mul_left_comm j 2 (2 ^ m)] at hmul
        exact hmul
      omega
    omega

/-- **Class-0 High-Support Ordinary Target Corollary:**
    On **EVERY** Class-0 graph `G` (`piK G h 1 = G.order`, including all Class-0 Kneser graphs) with `HasDiam G m` (`1 ≤ m`), Ordinary Target holds for ALL
    demands `D` (`1 ≤ mass G D`) with `G.order ≤ 2 * supportSize G D` and
    `3 * (G.order - supportSize G D) ≤ 2 * 2 ^ m - 1`! -/
theorem class_zero_high_support_ordinary_target {G : Graph V} (h : Connected G)
    {m : Nat} (hdiam : HasDiam G m) (hm : 1 ≤ m) (hc0 : piK G h 1 = G.order)
    (D : Board V) (hpos : 1 ≤ mass G D)
    (hks : G.order - supportSize G D ≤ supportSize G D)
    (hband : 3 * (G.order - supportSize G D) ≤ 2 * 2 ^ m - 1) :
    piDist G h D ≤ piK G h (mass G D) :=
  high_support_ordinary_target h hdiam hm (d := 0) (by omega) D hpos hks (by omega)

/-- **Missing-Two Ordinary Target Corollary:**
    On **EVERY** connected graph `G` with `HasDiam G m` (`2 ≤ m`) and `piK G h 1 + 3 ≤ G.order + 2 ^ m`
    (in particular EVERY Class-0 graph of diameter `≥ 2`!), Ordinary Target holds for ALL
    demands `D` (`1 ≤ mass G D`, `2 ≤ supportSize G D`) missing at most 2 vertices (`G.order - 2 ≤ s`)! -/
theorem missing_two_ordinary_target {G : Graph V} (h : Connected G)
    {m : Nat} (hdiam : HasDiam G m) (hm : 2 ≤ m)
    (hsl : piK G h 1 + 3 ≤ G.order + 2 ^ m)
    (D : Board V) (hpos : 1 ≤ mass G D)
    (h2 : 2 ≤ supportSize G D) (hmiss : G.order - 2 ≤ supportSize G D) :
    piDist G h D ≤ piK G h (mass G D) := by
  by_cases h1 : G.order - 1 ≤ supportSize G D
  · exact near_full_support_ordinary_target h D hpos h1
  · have hpow : 4 ≤ 2 ^ m := by
      have := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hm
      simpa using this
    have heq : G.order - supportSize G D = 2 := by omega
    have hfl := stack_floor h hdiam (mass G D)
    apply Nat.le_trans _ hfl
    apply piDist_le_of_upper
    intro C hC
    apply Classical.byContradiction; intro hfail
    obtain ⟨hdisj, hmC, hmD, hsupp, hfail1⟩ := zero_loss_match_reduction (G := G) C D
    let M := matchMin C D
    let C1 := minus C M
    let D1 := minus D M
    change mass G M + mass G C1 = mass G C at hmC
    change mass G M + mass G D1 = mass G D at hmD
    change supportSize G D ≤ supportSize G D1 + mass G M at hsupp
    have hfail1' : ¬ CoversDist G C1 D1 := hfail1 hfail
    have ht1_pos : 1 ≤ mass G D1 := by
      by_cases hz : mass G D1 = 0
      · exfalso; apply hfail1'
        refine ⟨C1, .refl C1, fun v => ?_⟩
        unfold mass at hz
        have := le_total_of_mem (f := D1) (G.complete v); omega
      · omega
    have hfewer : mass G (chunks m C1) < mass G D1 := fewer h hdiam hfail1'
    have hcnt := count G m C1
    have hM_eq : mass G M + mass G M * (2 ^ m - 1) = mass G M * 2 ^ m := by
      have := (Nat.mul_add (mass G M) 1 (2 ^ m - 1)).symm
      rw [Nat.mul_one, show 1 + (2 ^ m - 1) = 2 ^ m by omega] at this; omega
    have hD_eq : mass G D1 * 2 ^ m + mass G M * 2 ^ m = mass G D * 2 ^ m := by
      rw [← Nat.add_mul]; congr 1; omega
    by_cases hge2 : mass G (chunks m C1) + 2 ≤ mass G D1
    · have htail : mass G (tail m C1) ≤ (G.order - supportSize G D1) * (2 ^ m - 1) := tail_mass_le_disjoint G m hdisj
      have hchk : mass G (chunks m C1) * 2 ^ m + 2 * 2 ^ m ≤ mass G D1 * 2 ^ m := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hge2
      have hsub : (G.order - supportSize G D1) * (2 ^ m - 1) ≤
          2 * (2 ^ m - 1) + mass G M * (2 ^ m - 1) := by
        rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
      omega
    · have hc_eq : mass G (chunks m C1) + 1 = mass G D1 := by omega
      have hmiss1 : ∀ E, leBoard E D1 → mass G E = 1 → ¬ CoversDist G (tail m C1) E :=
        fun E hED hEm => miss h hdiam hfail1' E hED (by omega)
      have htail_lt : mass G (tail m C1) + (supportSize G D1 - 1) < piK G h 1 := by
        apply Nat.lt_of_not_ge; intro hge
        have hge' : 1 * piK G h 1 ≤ mass G (tail m C1) + saveSum (supportSize G D1) 1 := by
          simp only [saveSum, Nat.one_mul, Nat.add_zero]; exact hge
        obtain ⟨E, hED, hEm, hcov⟩ := greedy_multi_hit_exists h 1 (tail m C1) D1 ht1_pos hge'
        exact hmiss1 E hED hEm hcov
      have hchk : mass G (chunks m C1) * 2 ^ m + 2 ^ m = mass G D1 * 2 ^ m := by
        have := (Nat.add_mul (mass G (chunks m C1)) 1 (2 ^ m)).symm
        rw [Nat.one_mul, hc_eq] at this; exact this
      have hmr : mass G M ≤ mass G M * (2 ^ m - 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega

/-! ### Part 3: Minimal Counterexample Marginal-Price Barriers (Self-Contained) -/

private theorem obstruction_self {G : Graph V} (h : Connected G) {C D : Board V}
    (hfail : ¬ CoversDist G C D)
    {q : Nat} (hcost : ∀ y, 0 < D y → piDist G h (decAt D y) + q ≤ mass G C + 1)
    {x : V} (hx : 0 < D x) {k : Nat}
    (henough : piRooted G h x k + 1 ≤ mass G C + supportSize G D)
    (hfloor : supportSize G D ≤ piRooted G h x k + 1) :
    k * q + supportSize G D ≤ piRooted G h x k + 1 := by
  obtain ⟨A, hAC, hAm⟩ := trim_board G C (piRooted G h x k + 1 - supportSize G D) (by omega)
  let U := decAt (marks D) x
  have hext : Extra D U := by
    intro y; by_cases e : y = x
    · simp [U, decAt, e, marks, hx]
    · simp [U, decAt, e, marks]; split <;> omega
  have hmU := mass_decAt G (B := marks D) (v := x) (by simp [marks, hx])
  rw [marks_count] at hmU
  have hplay := (piRooted_spec G h x k).1 (addBoard A U) (by rw [mass_add]; unfold U; omega)
  have hmin : ∀ B, leBoard B A → Hit G B D → q ≤ mass G B := by
    rintro B hBA ⟨y, hy, hwin⟩
    apply Nat.le_of_not_gt; intro hsmall
    have hBC := leBoard_trans hBA hAC
    have hmr := mass_rest G hBC
    have hc := hcost y hy
    exact hfail (finish hy hBC hwin ((piDist_spec G h _).1 _ (by omega)))
  have hhc := hit_count hext hx (by simp [U, decAt, marks, hx]) hplay hmin
  omega

/-- **Universal Minimal Ordinary-Target Counterexample Barrier:**
    In ANY minimal counterexample `D` of mass `t = m + 1` (`1 ≤ m`) to Ordinary Target on
    a connected graph `G` (`2 ≤ |G|`), EVERY demanded vertex `x ∈ supp(D)` satisfies:
    `(m + 1) * (piK G h (m + 1) - piK G h m + 1) + supportSize G D ≤ piRooted G h x (m + 1) + 1`,
    and in particular `3 * (m + 1) + supportSize G D ≤ piRooted G h x (m + 1) + 1`! -/
theorem min_ordinary_counterexample_margin {G : Graph V} (h : Connected G) (hord : 2 ≤ G.order)
    {D : Board V} {m : Nat} (hm : 1 ≤ m) (hmd : mass G D = m + 1)
    (hfail : piK G h (m + 1) < piDist G h D)
    (hprior : ∀ y, 0 < D y → piDist G h (decAt D y) ≤ piK G h m)
    {x : V} (hx : 0 < D x) :
    (m + 1) * (piK G h (m + 1) - piK G h m + 1) + supportSize G D ≤ piRooted G h x (m + 1) + 1 ∧
    3 * (m + 1) + supportSize G D ≤ piRooted G h x (m + 1) + 1 := by
  have hgap := piK_add_two_gap G h hord m hm
  have hlo : supportSize G D ≤ piRooted G h x (m + 1) := by
    apply Nat.le_trans (List.length_filter_le _ _)
    apply Nat.le_trans (piRooted_ge_order G h x)
    apply piRooted_le_of_upper; intro A hA
    obtain ⟨E, hr, hE⟩ := (piRooted_spec G h x (m + 1)).1 A hA
    exact ⟨E, hr, by omega⟩
  have hhi : piRooted G h x (m + 1) ≤ piK G h (m + 1) := piRooted_le_piK G h x (m + 1)
  have hs1 := (size G D (by omega)).1
  obtain ⟨A, hAm, hAw⟩ := (piDist_spec G h D).2 (by omega)
  have hobs := obstruction_self h hAw (q := piK G h (m + 1) - piK G h m + 1)
    (fun y hy => by have := hprior y hy; omega) hx (k := m + 1) (by omega) (by omega)
  have h3 : 3 * (m + 1) ≤ (m + 1) * (piK G h (m + 1) - piK G h m + 1) := by
    rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨hobs, by omega⟩

/-- **Universal Minimal Strong-Target Counterexample Barrier:**
    In ANY minimal counterexample `D` of mass `t = m + 1` (`1 ≤ m`) to Strong Target on
    a connected graph `G` (`2 ≤ |G|`), EVERY demanded vertex `x ∈ supp(D)` satisfies:
    1. `(m + 1) * (piK G h (m + 1) - piK G h m) + supportSize G D ≤ piRooted G h x (m + 1) + 1`,
    2. `2 * (m + 1) + supportSize G D ≤ piRooted G h x (m + 1) + 1`, and
    3. `m * piK G h (m + 1) + supportSize G D ≤ (m + 1) * piK G h m + 1` (strict average-price drop)! -/
theorem min_strong_counterexample_margin {G : Graph V} (h : Connected G) (hord : 2 ≤ G.order)
    {D : Board V} {m : Nat} (hm : 1 ≤ m) (hmd : mass G D = m + 1)
    (hfail : piK G h (m + 1) + 1 < piDist G h D + supportSize G D)
    (hprior : ∀ y, 0 < D y → piDist G h (decAt D y) + supportSize G (decAt D y) ≤ piK G h m + 1)
    {x : V} (hx : 0 < D x) :
    (m + 1) * (piK G h (m + 1) - piK G h m) + supportSize G D ≤ piRooted G h x (m + 1) + 1 ∧
    2 * (m + 1) + supportSize G D ≤ piRooted G h x (m + 1) + 1 ∧
    m * piK G h (m + 1) + supportSize G D ≤ (m + 1) * piK G h m + 1 := by
  have hgap := piK_add_two_gap G h hord m hm
  have hlo : supportSize G D ≤ piRooted G h x (m + 1) := by
    apply Nat.le_trans (List.length_filter_le _ _)
    apply Nat.le_trans (piRooted_ge_order G h x)
    apply piRooted_le_of_upper; intro A hA
    obtain ⟨E, hr, hE⟩ := (piRooted_spec G h x (m + 1)).1 A hA
    exact ⟨E, hr, by omega⟩
  have hhi : piRooted G h x (m + 1) ≤ piK G h (m + 1) := piRooted_le_piK G h x (m + 1)
  obtain ⟨A, hAm, hAw⟩ := (piDist_spec G h D).2 (by omega)
  have hobs := obstruction_self h hAw (q := piK G h (m + 1) - piK G h m)
    (fun y hy => by
      have hp := hprior y hy
      have hs := supportSize_decAt_ge G D y
      omega)
    hx (k := m + 1) (by omega) (by omega)
  have h2 : 2 * (m + 1) ≤ (m + 1) * (piK G h (m + 1) - piK G h m) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have havg : m * piK G h (m + 1) + supportSize G D ≤ (m + 1) * piK G h m + 1 := by
    have hdiff : (m + 1) * (piK G h (m + 1) - piK G h m) + (m + 1) * piK G h m =
        (m + 1) * piK G h (m + 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hsucc : (m + 1) * piK G h (m + 1) = m * piK G h (m + 1) + piK G h (m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨hobs, by omega, havg⟩

end CoreTarget

end Prepub.TargetDiam
