/-
Paper E: Exact Section 7 Certificate for Private Square Inequalities
(`PaperE_SquareCert.lean`)

Pure Lean 4.34.1 (no Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Proves BOTH private square inequalities `(12)` universally for ALL
nonnegative integer child harvests `x y z : Nat` and ALL dyadic slopes `A = 2^a, B = 2^b, C = 2^c`:
  1. `scoreS x A + scoreS y B + scoreS z C ≤ 2 * sqM A B C + scoreS r (sqW A B C)`
  2. `scoreJ x A + scoreJ y B + scoreJ z C ≤ sqShift x y z A B C + 2 * sqM A B C + sqCap r y z A B C`
where `r = twoGateHarvest (x / 2) y z`, `M = max (3 * A) (A + B + C)`, `W = max (4 * A) (max (2 * B) (2 * C))`.
-/

namespace GraphPebbling.PaperE

/-! ## 1. Exact Score Functions from §§5–7 -/

def twoGateHarvest (k y z : Nat) : Nat :=
  if k = 0 then y / 2 + z / 2 else (k + y + z) / 2

def scoreS (d W : Nat) : Nat :=
  if d = 0 then 0 else 2 + W * (d - 1)

def scoreAlone (c : Nat) : Nat :=
  (c / 2 - 1) + 2 * (c % 2)

def scoreJ (d W : Nat) : Nat :=
  if W = 1 then scoreAlone d
  else if d = 0 then 0
  else 2 + (W / 2) * (d - 3)

def sqM (A B C : Nat) : Nat := max (3 * A) (A + B + C)
def sqW (A B C : Nat) : Nat := max (4 * A) (max (2 * B) (2 * C))

def sqShift (x y z A B C : Nat) : Nat :=
  if A = 1 ∧ B = 1 ∧ C = 1 then
    min (x / 2 - 1) ((if y = 1 then 1 else 0) + (if z = 1 then 1 else 0))
  else 0

def sqCap (r y z A B C : Nat) : Nat :=
  if r < 2 then 0
  else if r = 2 then
    if A = 1 ∧ B = 1 ∧ C = 1 ∧ 4 ≤ max y z then 1 else 0
  else 2 + (sqW A B C / 2) * (r - 3)

def diffS (x y z A B C : Nat) : Int :=
  ((scoreS x A + scoreS y B + scoreS z C : Nat) : Int) -
    ((2 * sqM A B C + scoreS (twoGateHarvest (x / 2) y z) (sqW A B C) : Nat) : Int)

def diffJ (x y z A B C : Nat) : Int :=
  ((scoreJ x A + scoreJ y B + scoreJ z C : Nat) : Int) -
    ((sqShift x y z A B C + 2 * sqM A B C + sqCap (twoGateHarvest (x / 2) y z) y z A B C : Nat) : Int)

/-! ## 2. Exact Symmetry (`y ↔ z`, `B ↔ C`) -/

theorem twoGateHarvest_comm_yz (k y z : Nat) :
    twoGateHarvest k z y = twoGateHarvest k y z := by
  unfold twoGateHarvest; split <;> omega

theorem sqM_comm_BC (A B C : Nat) : sqM A C B = sqM A B C := by
  unfold sqM; omega

theorem sqW_comm_BC (A B C : Nat) : sqW A C B = sqW A B C := by
  unfold sqW; omega

theorem sqShift_comm (x y z A B C : Nat) :
    sqShift x z y A C B = sqShift x y z A B C := by
  unfold sqShift
  by_cases h1 : A = 1 ∧ C = 1 ∧ B = 1
  · simp [h1]; omega
  · have h2 : ¬ (A = 1 ∧ B = 1 ∧ C = 1) := fun h => h1 ⟨h.1, h.2.2, h.2.1⟩
    simp [h1, h2]

theorem sqCap_comm (r y z A B C : Nat) :
    sqCap r z y A C B = sqCap r y z A B C := by
  unfold sqCap
  rw [sqW_comm_BC]
  by_cases hlt : r < 2
  · simp [hlt]
  · by_cases heq : r = 2
    · simp only [heq, ↓reduceIte]
      by_cases h1 : A = 1 ∧ C = 1 ∧ B = 1 ∧ 4 ≤ max z y
      · have h2 : A = 1 ∧ B = 1 ∧ C = 1 ∧ 4 ≤ max y z := ⟨h1.1, h1.2.2.1, h1.2.1, by omega⟩
        simp [h1, h2]
      · have h2 : ¬ (A = 1 ∧ B = 1 ∧ C = 1 ∧ 4 ≤ max y z) :=
          fun h => h1 ⟨h.1, h.2.2.1, h.2.1, by omega⟩
        simp [h1, h2]
    · simp [hlt, heq]

theorem diffS_comm (x y z A B C : Nat) : diffS x z y A C B = diffS x y z A B C := by
  unfold diffS
  rw [twoGateHarvest_comm_yz, sqM_comm_BC, sqW_comm_BC]; omega

theorem diffJ_comm (x y z A B C : Nat) : diffJ x z y A C B = diffJ x y z A B C := by
  unfold diffJ
  rw [twoGateHarvest_comm_yz, sqShift_comm, sqM_comm_BC, sqCap_comm]; omega

/-! ## 3. §7.1 Reduction from Unbounded Harvests `(x, y, z)` to `x ≤ 15, y ≤ 7, z ≤ 7` -/

private theorem twoGateHarvest_add_x4 (x y z : Nat) (hx : 6 ≤ x) :
    twoGateHarvest ((x + 4) / 2) y z = twoGateHarvest (x / 2) y z + 1 := by
  unfold twoGateHarvest
  have h1 : x / 2 ≠ 0 := by omega
  have h2 : (x + 4) / 2 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]; omega

private theorem twoGateHarvest_add_y2 (x y z : Nat) :
    twoGateHarvest (x / 2) (y + 2) z = twoGateHarvest (x / 2) y z + 1 := by
  unfold twoGateHarvest; split <;> omega

private theorem twoGateHarvest_add_z2 (x y z : Nat) :
    twoGateHarvest (x / 2) y (z + 2) = twoGateHarvest (x / 2) y z + 1 := by
  unfold twoGateHarvest; split <;> omega

private theorem scoreS_add (d δ W : Nat) (hd : 1 ≤ d) :
    scoreS (d + δ) W = scoreS d W + W * δ := by
  unfold scoreS
  have h1 : d ≠ 0 := by omega
  have h2 : d + δ ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  have hsub : d + δ - 1 = (d - 1) + δ := by omega
  rw [hsub, Nat.mul_add]; omega

private theorem scoreJ_step_4 (x A : Nat) (hx : 6 ≤ x) (hA : 1 ≤ A) (hAev : A = 1 ∨ A % 2 = 0) :
    scoreJ (x + 4) A ≤ scoreJ x A + 2 * A := by
  unfold scoreJ scoreAlone
  rcases hAev with rfl | hev
  · simp; omega
  · have hne : A ≠ 1 := by omega
    have hx0 : x ≠ 0 := by omega
    have hx4 : x + 4 ≠ 0 := by omega
    simp only [hne, hx0, hx4, ↓reduceIte]
    have hsub : x + 4 - 3 = (x - 3) + 4 := by omega
    rw [hsub, Nat.mul_add]; omega

private theorem scoreJ_step_2 (y B : Nat) (hy : 3 ≤ y) (hB : 1 ≤ B) (hBev : B = 1 ∨ B % 2 = 0) :
    scoreJ (y + 2) B ≤ scoreJ y B + B := by
  unfold scoreJ scoreAlone
  rcases hBev with rfl | hev
  · simp; omega
  · have hne : B ≠ 1 := by omega
    have hy0 : y ≠ 0 := by omega
    have hy2 : y + 2 ≠ 0 := by omega
    simp only [hne, hy0, hy2, ↓reduceIte]
    have hsub : y + 2 - 3 = (y - 3) + 2 := by omega
    rw [hsub, Nat.mul_add]; omega

private theorem sqW_even (A B C : Nat) :
    sqW A B C % 2 = 0 ∧ 4 * A ≤ sqW A B C ∧ 2 * B ≤ sqW A B C ∧ 2 * C ≤ sqW A B C := by
  unfold sqW
  refine ⟨?_, by omega, by omega, by omega⟩
  by_cases h1 : 4 * A ≤ max (2 * B) (2 * C)
  · rw [Nat.max_eq_right h1]
    by_cases h2 : 2 * B ≤ 2 * C
    · rw [Nat.max_eq_right h2]; omega
    · rw [Nat.max_eq_left (by omega)]; omega
  · rw [Nat.max_eq_left (by omega)]; omega

private theorem sqCap_step_ge3 (r y z y' z' A B C : Nat) (hr : 3 ≤ r) :
    sqCap (r + 1) y' z' A B C = sqCap r y z A B C + sqW A B C / 2 := by
  unfold sqCap
  have h1 : ¬ r < 2 := by omega
  have h2 : r ≠ 2 := by omega
  have h3 : ¬ r + 1 < 2 := by omega
  have h4 : r + 1 ≠ 2 := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  have hsub : r + 1 - 3 = (r - 3) + 1 := by omega
  rw [hsub, Nat.mul_add]; omega

private theorem diff_step_x4 (x y z A B C : Nat)
    (hx : 6 ≤ x) (hr : 3 ≤ twoGateHarvest (x / 2) y z)
    (hA : 1 ≤ A) (hAev : A = 1 ∨ A % 2 = 0) :
    diffS (x + 4) y z A B C ≤ diffS x y z A B C ∧
    diffJ (x + 4) y z A B C ≤ diffJ x y z A B C := by
  have hW := sqW_even A B C
  have hr_eq := twoGateHarvest_add_x4 x y z hx
  have hsh : sqShift (x + 4) y z A B C = sqShift x y z A B C := by
    unfold sqShift; split
    · have : 2 ≤ x / 2 - 1 := by omega
      have : 2 ≤ (x + 4) / 2 - 1 := by omega
      have : (if y = 1 then 1 else 0) + (if z = 1 then 1 else 0) ≤ 2 := by split <;> split <;> omega
      omega
    · rfl
  constructor
  · unfold diffS; rw [hr_eq, scoreS_add x 4 A (by omega), scoreS_add _ 1 (sqW A B C) (by omega)]; omega
  · unfold diffJ; rw [hr_eq, hsh, sqCap_step_ge3 _ y z y z A B C hr]
    have hJ := scoreJ_step_4 x A hx hA hAev
    omega

private theorem diff_step_y2 (x y z A B C : Nat)
    (hy : 3 ≤ y) (hr : 3 ≤ twoGateHarvest (x / 2) y z)
    (hB : 1 ≤ B) (hBev : B = 1 ∨ B % 2 = 0) :
    diffS x (y + 2) z A B C ≤ diffS x y z A B C ∧
    diffJ x (y + 2) z A B C ≤ diffJ x y z A B C := by
  have hW := sqW_even A B C
  have hr_eq := twoGateHarvest_add_y2 x y z
  have hsh : sqShift x (y + 2) z A B C = sqShift x y z A B C := by
    unfold sqShift; split
    · have hy1 : y ≠ 1 := by omega
      have hy2 : y + 2 ≠ 1 := by omega
      simp [hy1, hy2]
    · rfl
  constructor
  · unfold diffS; rw [hr_eq, scoreS_add y 2 B (by omega), scoreS_add _ 1 (sqW A B C) (by omega)]; omega
  · unfold diffJ; rw [hr_eq, hsh, sqCap_step_ge3 _ y z (y + 2) z A B C hr]
    have hJ := scoreJ_step_2 y B hy hB hBev
    omega

private theorem diff_step_z2 (x y z A B C : Nat)
    (hz : 3 ≤ z) (hr : 3 ≤ twoGateHarvest (x / 2) y z)
    (hC : 1 ≤ C) (hCev : C = 1 ∨ C % 2 = 0) :
    diffS x y (z + 2) A B C ≤ diffS x y z A B C ∧
    diffJ x y (z + 2) A B C ≤ diffJ x y z A B C := by
  rw [← diffS_comm x y (z + 2) A B C, ← diffS_comm x y z A B C,
      ← diffJ_comm x y (z + 2) A B C, ← diffJ_comm x y z A B C]
  exact diff_step_y2 x z y A C B hz (by rw [twoGateHarvest_comm_yz]; exact hr) hC hCev

theorem reduce_to_box (A B C : Nat)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hAev : A = 1 ∨ A % 2 = 0) (hBev : B = 1 ∨ B % 2 = 0) (hCev : C = 1 ∨ C % 2 = 0)
    (hbox : ∀ x y z, x ≤ 15 → y ≤ 7 → z ≤ 7 → diffS x y z A B C ≤ 0 ∧ diffJ x y z A B C ≤ 0) :
    ∀ x y z : Nat, diffS x y z A B C ≤ 0 ∧ diffJ x y z A B C ≤ 0 := by
  suffices h : ∀ m n x y z, n ≤ m → x + y + z = n → diffS x y z A B C ≤ 0 ∧ diffJ x y z A B C ≤ 0 from
    fun x y z => h (x + y + z) (x + y + z) x y z (Nat.le_refl _) rfl
  intro m
  induction m with
  | zero =>
    intro n x y z hnm hsum
    exact hbox x y z (by omega) (by omega) (by omega)
  | succ m ih =>
    intro n x y z hnm hsum
    by_cases hle : x ≤ 15 ∧ y ≤ 7 ∧ z ≤ 7
    · exact hbox x y z hle.1 hle.2.1 hle.2.2
    · have hr4 : 4 ≤ twoGateHarvest (x / 2) y z := by
        unfold twoGateHarvest; split <;> omega
      by_cases hx10 : 10 ≤ x
      · have hprev_r : 3 ≤ twoGateHarvest ((x - 4) / 2) y z := by
          have := twoGateHarvest_add_x4 (x - 4) y z (by omega)
          have heq : x - 4 + 4 = x := by omega
          rw [heq] at this; omega
        have hstep := diff_step_x4 (x - 4) y z A B C (by omega) hprev_r hA hAev
        have hih := ih (x - 4 + y + z) (x - 4) y z (by omega) rfl
        have heq : x - 4 + 4 = x := by omega
        rw [heq] at hstep; exact ⟨Int.le_trans hstep.1 hih.1, Int.le_trans hstep.2 hih.2⟩
      · by_cases hy5 : 5 ≤ y
        · have hprev_r : 3 ≤ twoGateHarvest (x / 2) (y - 2) z := by
            have := twoGateHarvest_add_y2 x (y - 2) z
            have heq : y - 2 + 2 = y := by omega
            rw [heq] at this; omega
          have hstep := diff_step_y2 x (y - 2) z A B C (by omega) hprev_r hB hBev
          have hih := ih (x + (y - 2) + z) x (y - 2) z (by omega) rfl
          have heq : y - 2 + 2 = y := by omega
          rw [heq] at hstep; exact ⟨Int.le_trans hstep.1 hih.1, Int.le_trans hstep.2 hih.2⟩
        · have hz5 : 5 ≤ z := by
            unfold twoGateHarvest at hr4; split at hr4 <;> omega
          have hprev_r : 3 ≤ twoGateHarvest (x / 2) y (z - 2) := by
            have := twoGateHarvest_add_z2 x y (z - 2)
            have heq : z - 2 + 2 = z := by omega
            rw [heq] at this; omega
          have hstep := diff_step_z2 x y (z - 2) A B C (by omega) hprev_r hC hCev
          have hih := ih (x + y + (z - 2)) x y (z - 2) (by omega) rfl
          have heq : z - 2 + 2 = z := by omega
          rw [heq] at hstep; exact ⟨Int.le_trans hstep.1 hih.1, Int.le_trans hstep.2 hih.2⟩

/-! ## 4. Exact 10-Base / 22-Ray Kernel Certificate (Zero `native_decide`!) -/

def checkBasePt (x y z A B C : Nat) : Bool :=
  decide (diffS x y z A B C ≤ 0 ∧ diffJ x y z A B C ≤ 0)

def checkRayPt (x y z A B C dA dB dC : Nat) : Bool :=
  decide (diffS x y z (A + dA) (B + dB) (C + dC) ≤ diffS x y z A B C ∧
          diffJ x y z (A + dA) (B + dB) (C + dC) ≤ diffJ x y z A B C)

def allBox (p : Nat → Nat → Nat → Bool) : Bool :=
  let rec goX : Nat → Bool
    | 0 => true
    | x' + 1 =>
      let rec goY : Nat → Bool
        | 0 => true
        | y' + 1 =>
          let rec goZ : Nat → Bool
            | 0 => true
            | z' + 1 => p x' y' z' && goZ z'
          goZ 8 && goY y'
      goY 8 && goX x'
  goX 16

theorem allBox_sound (p : Nat → Nat → Nat → Bool) (h : allBox p = true) :
    ∀ x y z, x ≤ 15 → y ≤ 7 → z ≤ 7 → p x y z = true := by
  have hX : ∀ nx, allBox.goX p nx = true → ∀ x y z, x < nx → y < 8 → z < 8 → p x y z = true := by
    intro nx; induction nx with
    | zero => intro _ _ _ _ hx; omega
    | succ nx ihX =>
      intro hgo x y z hx hy hz
      simp only [allBox.goX, Bool.and_eq_true] at hgo
      by_cases hxeq : x = nx
      · subst hxeq
        have hY : ∀ ny, allBox.goX.goY p x ny = true → ∀ y z, y < ny → z < 8 → p x y z = true := by
          intro ny; induction ny with
          | zero => intro _ _ _ hy; omega
          | succ ny ihY =>
            intro hgoY y z hy hz
            simp only [allBox.goX.goY, Bool.and_eq_true] at hgoY
            by_cases hyeq : y = ny
            · subst hyeq
              have hZ : ∀ nz, allBox.goX.goY.goZ p x y nz = true → ∀ z, z < nz → p x y z = true := by
                intro nz; induction nz with
                | zero => intro _ _ hz; omega
                | succ nz ihZ =>
                  intro hgoZ z hz
                  simp only [allBox.goX.goY.goZ, Bool.and_eq_true] at hgoZ
                  by_cases hzeq : z = nz
                  · subst hzeq; exact hgoZ.1
                  · exact ihZ hgoZ.2 z (by omega)
              exact hZ 8 hgoY.1 z hz
            · exact ihY hgoY.2 y z (by omega) hz
        exact hY 8 hgo.1 y z hy hz
      · exact ihX hgo.2 x y z (by omega) hy hz
  intro x y z hx hy hz
  exact hX 16 h x y z (by omega) (by omega) (by omega)

def checkBaseAndRays (A B C : Nat) (rays : List (Nat × Nat × Nat)) : Bool :=
  allBox (fun x y z =>
    checkBasePt x y z A B C &&
    rays.all (fun (dA, dB, dC) => checkRayPt x y z A B C dA dB dC))

-- Region I: A ≥ B, C (5 bases, 9 rays)
theorem cert_base_1_1_1 : checkBaseAndRays 1 1 1 [] = true := by decide
theorem cert_base_2_1_1 : checkBaseAndRays 2 1 1 [(2, 0, 0)] = true := by decide
theorem cert_base_2_1_2 : checkBaseAndRays 2 1 2 [(2, 0, 0), (2, 0, 2)] = true := by decide
theorem cert_base_2_2_1 : checkBaseAndRays 2 2 1 [(2, 0, 0), (2, 2, 0)] = true := by decide
theorem cert_base_2_2_2 : checkBaseAndRays 2 2 2 [(2, 0, 0), (2, 0, 2), (2, 2, 0), (2, 2, 2)] = true := by decide

-- Region II: B ≥ 2A, B ≥ C (5 bases, 13 rays)
theorem cert_base_1_2_1 : checkBaseAndRays 1 2 1 [(0, 2, 0)] = true := by decide
theorem cert_base_1_2_2 : checkBaseAndRays 1 2 2 [(0, 2, 0), (0, 2, 2)] = true := by decide
theorem cert_base_2_4_1 : checkBaseAndRays 2 4 1 [(0, 2, 0), (2, 4, 0)] = true := by decide
theorem cert_base_2_4_2 : checkBaseAndRays 2 4 2 [(0, 2, 0), (0, 2, 2), (2, 4, 0), (2, 4, 4)] = true := by decide
theorem cert_base_2_4_4 : checkBaseAndRays 2 4 4 [(0, 2, 0), (0, 2, 2), (2, 4, 0), (2, 4, 4)] = true := by decide

private theorem extract_cert {A B C : Nat} {rays : List (Nat × Nat × Nat)}
    (hcert : checkBaseAndRays A B C rays = true) (x y z : Nat) (hx : x ≤ 15) (hy : y ≤ 7) (hz : z ≤ 7) :
    (diffS x y z A B C ≤ 0 ∧ diffJ x y z A B C ≤ 0) ∧
    ∀ r ∈ rays, diffS x y z (A + r.1) (B + r.2.1) (C + r.2.2) ≤ diffS x y z A B C ∧
                diffJ x y z (A + r.1) (B + r.2.1) (C + r.2.2) ≤ diffJ x y z A B C := by
  have hpt := allBox_sound _ hcert x y z hx hy hz
  simp only [Bool.and_eq_true, List.all_eq_true, checkBasePt, checkRayPt, decide_eq_true_eq] at hpt
  exact ⟨hpt.1, fun r hr => hpt.2 r hr⟩

/-! ## 5. §7.2 Affine Ray Invariance & Inductive Closure over All Dyadic Weights -/

private theorem scoreS_step_int (d W dW : Nat) :
    (scoreS d (W + dW) : Int) - (scoreS d W : Int) = ((dW * (d - 1) : Nat) : Int) := by
  unfold scoreS
  by_cases h0 : d = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]; rw [Nat.add_mul]; omega

private theorem scoreJ_step_int (d W dW : Nat) (_hW : 2 ≤ W) (hWev : W % 2 = 0) (hdWev : dW % 2 = 0) :
    (scoreJ d (W + dW) : Int) - (scoreJ d W : Int) = (((dW / 2) * (d - 3) : Nat) : Int) := by
  unfold scoreJ
  have h1 : W ≠ 1 := by omega
  have h2 : W + dW ≠ 1 := by omega
  simp only [h1, h2, ↓reduceIte]
  by_cases h0 : d = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hdiv : (W + dW) / 2 = W / 2 + dW / 2 := by omega
    rw [hdiv, Nat.add_mul]; omega

/-- Region I (`A ≥ B, C`, `A ≥ 2`, even): step change depends ONLY on `(dA, dB, dC)` and the `= 1` flags! -/
private theorem diff_step_regI (x y z A B C dA dB dC : Nat)
    (hA2 : 2 ≤ A) (hAev : A % 2 = 0) (hAB : B ≤ A) (hAC : C ≤ A)
    (hB : B = 1 ∨ (2 ≤ B ∧ B % 2 = 0)) (hC : C = 1 ∨ (2 ≤ C ∧ C % 2 = 0))
    (hdAev : dA % 2 = 0) (hdBev : dB % 2 = 0) (hdCev : dC % 2 = 0)
    (hdB1 : B = 1 → dB = 0) (hdC1 : C = 1 → dC = 0)
    (hdAB : dB ≤ dA) (hdAC : dC ≤ dA) :
    diffS x y z (A + dA) (B + dB) (C + dC) - diffS x y z A B C =
      ((dA * (x - 1) + dB * (y - 1) + dC * (z - 1) : Nat) : Int) -
      ((6 * dA + (if twoGateHarvest (x / 2) y z = 0 then 0 else 4 * dA * (twoGateHarvest (x / 2) y z - 1)) : Nat) : Int) ∧
    diffJ x y z (A + dA) (B + dB) (C + dC) - diffJ x y z A B C =
      (((dA / 2) * (x - 3) + (if B = 1 then 0 else (dB / 2) * (y - 3)) + (if C = 1 then 0 else (dC / 2) * (z - 3)) : Nat) : Int) -
      ((6 * dA + (if twoGateHarvest (x / 2) y z < 3 then 0 else 2 * dA * (twoGateHarvest (x / 2) y z - 3)) : Nat) : Int) := by
  have hM1 : sqM A B C = 3 * A := by unfold sqM; omega
  have hM2 : sqM (A + dA) (B + dB) (C + dC) = 3 * (A + dA) := by unfold sqM; omega
  have hW1 : sqW A B C = 4 * A := by unfold sqW; omega
  have hW2 : sqW (A + dA) (B + dB) (C + dC) = 4 * (A + dA) := by unfold sqW; omega
  have hsh1 : sqShift x y z A B C = 0 := by
    unfold sqShift
    have hn : ¬ (A = 1 ∧ B = 1 ∧ C = 1) := by omega
    simp [hn]
  have hsh2 : sqShift x y z (A + dA) (B + dB) (C + dC) = 0 := by
    unfold sqShift
    have hn : ¬ (A + dA = 1 ∧ B + dB = 1 ∧ C + dC = 1) := by omega
    simp [hn]
  have hsA := scoreS_step_int x A dA
  have hsB := scoreS_step_int y B dB
  have hsC := scoreS_step_int z C dC
  have hsR := scoreS_step_int (twoGateHarvest (x / 2) y z) (4 * A) (4 * dA)
  constructor
  · unfold diffS; rw [hM1, hM2, hW1, hW2]
    have h4 : 4 * (A + dA) = 4 * A + 4 * dA := by omega
    rw [h4]
    by_cases hr0 : twoGateHarvest (x / 2) y z = 0
    · have hz1 : scoreS 0 (4 * A) = 0 := rfl
      have hz2 : scoreS 0 (4 * A + 4 * dA) = 0 := rfl
      simp only [hr0, ↓reduceIte, hz1, hz2]; omega
    · simp only [hr0, ↓reduceIte]; omega
  · unfold diffJ; rw [hM1, hM2, hsh1, hsh2]
    have hjA := scoreJ_step_int x A dA hA2 hAev hdAev
    have hjB : (scoreJ y (B + dB) : Int) - (scoreJ y B : Int) = ((if B = 1 then 0 else (dB / 2) * (y - 3) : Nat) : Int) := by
      rcases hB with rfl | ⟨hB2, hBev⟩
      · rw [hdB1 rfl]; simp
      · have hne : B ≠ 1 := by omega
        simp only [hne, ↓reduceIte]; exact scoreJ_step_int y B dB hB2 hBev hdBev
    have hjC : (scoreJ z (C + dC) : Int) - (scoreJ z C : Int) = ((if C = 1 then 0 else (dC / 2) * (z - 3) : Nat) : Int) := by
      rcases hC with rfl | ⟨hC2, hCev⟩
      · rw [hdC1 rfl]; simp
      · have hne : C ≠ 1 := by omega
        simp only [hne, ↓reduceIte]; exact scoreJ_step_int z C dC hC2 hCev hdCev
    have hcap : (sqCap (twoGateHarvest (x / 2) y z) y z (A + dA) (B + dB) (C + dC) : Int) -
        (sqCap (twoGateHarvest (x / 2) y z) y z A B C : Int) =
        ((if twoGateHarvest (x / 2) y z < 3 then 0 else 2 * dA * (twoGateHarvest (x / 2) y z - 3) : Nat) : Int) := by
      unfold sqCap; rw [hW1, hW2]
      by_cases hlt2 : twoGateHarvest (x / 2) y z < 2
      · have hlt3 : twoGateHarvest (x / 2) y z < 3 := by omega
        simp [hlt2, hlt3]
      · by_cases heq2 : twoGateHarvest (x / 2) y z = 2
        · have hn1 : ¬ (A = 1 ∧ B = 1 ∧ C = 1 ∧ 4 ≤ max y z) := by omega
          have hn2 : ¬ (A + dA = 1 ∧ B + dB = 1 ∧ C + dC = 1 ∧ 4 ≤ max y z) := by omega
          simp [heq2, hn1, hn2]
        · have hge3 : ¬ twoGateHarvest (x / 2) y z < 3 := by omega
          simp only [hlt2, heq2, hge3, ↓reduceIte]
          have h1 : 4 * A / 2 = 2 * A := by omega
          have h2 : 4 * (A + dA) / 2 = 2 * A + 2 * dA := by omega
          rw [h1, h2, Nat.add_mul]; omega
    omega

/-- Region II (`B ≥ 2A, B ≥ C`, `B ≥ 2`, even): step change depends ONLY on `(dA, dB, dC)` and the `= 1` flags! -/
private theorem diff_step_regII (x y z A B C dA dB dC : Nat)
    (hB2 : 2 ≤ B) (hBev : B % 2 = 0) (hBA : 2 * A ≤ B) (hBC : C ≤ B)
    (hA : A = 1 ∨ (2 ≤ A ∧ A % 2 = 0)) (hC : C = 1 ∨ (2 ≤ C ∧ C % 2 = 0))
    (hdAev : dA % 2 = 0) (hdBev : dB % 2 = 0) (hdCev : dC % 2 = 0)
    (hdA1 : A = 1 → dA = 0) (hdC1 : C = 1 → dC = 0)
    (hdBA : 2 * dA ≤ dB) (hdBC : dC ≤ dB) :
    diffS x y z (A + dA) (B + dB) (C + dC) - diffS x y z A B C =
      ((dA * (x - 1) + dB * (y - 1) + dC * (z - 1) : Nat) : Int) -
      ((2 * (dA + dB + dC) + (if twoGateHarvest (x / 2) y z = 0 then 0 else 2 * dB * (twoGateHarvest (x / 2) y z - 1)) : Nat) : Int) ∧
    diffJ x y z (A + dA) (B + dB) (C + dC) - diffJ x y z A B C =
      (((if A = 1 then 0 else (dA / 2) * (x - 3)) + (dB / 2) * (y - 3) + (if C = 1 then 0 else (dC / 2) * (z - 3)) : Nat) : Int) -
      ((2 * (dA + dB + dC) + (if twoGateHarvest (x / 2) y z < 3 then 0 else dB * (twoGateHarvest (x / 2) y z - 3)) : Nat) : Int) := by
  have hM1 : sqM A B C = A + B + C := by unfold sqM; omega
  have hM2 : sqM (A + dA) (B + dB) (C + dC) = A + dA + (B + dB) + (C + dC) := by unfold sqM; omega
  have hW1 : sqW A B C = 2 * B := by unfold sqW; omega
  have hW2 : sqW (A + dA) (B + dB) (C + dC) = 2 * (B + dB) := by unfold sqW; omega
  have hsh1 : sqShift x y z A B C = 0 := by
    unfold sqShift
    have hn : ¬ (A = 1 ∧ B = 1 ∧ C = 1) := by omega
    simp [hn]
  have hsh2 : sqShift x y z (A + dA) (B + dB) (C + dC) = 0 := by
    unfold sqShift
    have hn : ¬ (A + dA = 1 ∧ B + dB = 1 ∧ C + dC = 1) := by omega
    simp [hn]
  have hsA := scoreS_step_int x A dA
  have hsB := scoreS_step_int y B dB
  have hsC := scoreS_step_int z C dC
  have hsR := scoreS_step_int (twoGateHarvest (x / 2) y z) (2 * B) (2 * dB)
  constructor
  · unfold diffS; rw [hM1, hM2, hW1, hW2]
    have h2 : 2 * (B + dB) = 2 * B + 2 * dB := by omega
    rw [h2]
    by_cases hr0 : twoGateHarvest (x / 2) y z = 0
    · have hz1 : scoreS 0 (2 * B) = 0 := rfl
      have hz2 : scoreS 0 (2 * B + 2 * dB) = 0 := rfl
      simp only [hr0, ↓reduceIte, hz1, hz2]; omega
    · simp only [hr0, ↓reduceIte]; omega
  · unfold diffJ; rw [hM1, hM2, hsh1, hsh2]
    have hjB := scoreJ_step_int y B dB hB2 hBev hdBev
    have hjA : (scoreJ x (A + dA) : Int) - (scoreJ x A : Int) = ((if A = 1 then 0 else (dA / 2) * (x - 3) : Nat) : Int) := by
      rcases hA with rfl | ⟨hA2, hAev⟩
      · rw [hdA1 rfl]; simp
      · have hne : A ≠ 1 := by omega
        simp only [hne, ↓reduceIte]; exact scoreJ_step_int x A dA hA2 hAev hdAev
    have hjC : (scoreJ z (C + dC) : Int) - (scoreJ z C : Int) = ((if C = 1 then 0 else (dC / 2) * (z - 3) : Nat) : Int) := by
      rcases hC with rfl | ⟨hC2, hCev⟩
      · rw [hdC1 rfl]; simp
      · have hne : C ≠ 1 := by omega
        simp only [hne, ↓reduceIte]; exact scoreJ_step_int z C dC hC2 hCev hdCev
    have hcap : (sqCap (twoGateHarvest (x / 2) y z) y z (A + dA) (B + dB) (C + dC) : Int) -
        (sqCap (twoGateHarvest (x / 2) y z) y z A B C : Int) =
        ((if twoGateHarvest (x / 2) y z < 3 then 0 else dB * (twoGateHarvest (x / 2) y z - 3) : Nat) : Int) := by
      unfold sqCap; rw [hW1, hW2]
      by_cases hlt2 : twoGateHarvest (x / 2) y z < 2
      · have hlt3 : twoGateHarvest (x / 2) y z < 3 := by omega
        simp [hlt2, hlt3]
      · by_cases heq2 : twoGateHarvest (x / 2) y z = 2
        · have hn1 : ¬ (A = 1 ∧ B = 1 ∧ C = 1 ∧ 4 ≤ max y z) := by omega
          have hn2 : ¬ (A + dA = 1 ∧ B + dB = 1 ∧ C + dC = 1 ∧ 4 ≤ max y z) := by omega
          simp [heq2, hn1, hn2]
        · have hge3 : ¬ twoGateHarvest (x / 2) y z < 3 := by omega
          simp only [hlt2, heq2, hge3, ↓reduceIte]
          have h1 : 2 * B / 2 = B := by omega
          have h2 : 2 * (B + dB) / 2 = B + dB := by omega
          rw [h1, h2, Nat.add_mul]; omega
    omega

/-- Repeat a verified Region I ray `(rA, rB, rC)` `n` times from any valid `(A, B, C)`! -/
private theorem regI_repeat (x y z A0 B0 C0 rA rB rC : Nat)
    (hA0 : 2 ≤ A0) (hA0ev : A0 % 2 = 0) (hAB0 : B0 ≤ A0) (hAC0 : C0 ≤ A0)
    (hB0 : B0 = 1 ∨ (2 ≤ B0 ∧ B0 % 2 = 0)) (hC0 : C0 = 1 ∨ (2 ≤ C0 ∧ C0 % 2 = 0))
    (hrA : rA % 2 = 0) (hrB : rB % 2 = 0) (hrC : rC % 2 = 0)
    (hrB1 : B0 = 1 → rB = 0) (hrC1 : C0 = 1 → rC = 0)
    (hrAB : rB ≤ rA) (hrAC : rC ≤ rA)
    (hray : diffS x y z (A0 + rA) (B0 + rB) (C0 + rC) ≤ diffS x y z A0 B0 C0 ∧
            diffJ x y z (A0 + rA) (B0 + rB) (C0 + rC) ≤ diffJ x y z A0 B0 C0) :
    ∀ n A B C,
      2 ≤ A → A % 2 = 0 → B ≤ A → C ≤ A →
      (B = 1 ↔ B0 = 1) → (C = 1 ↔ C0 = 1) →
      (B = 1 ∨ (2 ≤ B ∧ B % 2 = 0)) → (C = 1 ∨ (2 ≤ C ∧ C % 2 = 0)) →
      diffS x y z (A + n * rA) (B + n * rB) (C + n * rC) ≤ diffS x y z A B C ∧
      diffJ x y z (A + n * rA) (B + n * rB) (C + n * rC) ≤ diffJ x y z A B C := by
  have h0 := diff_step_regI x y z A0 B0 C0 rA rB rC hA0 hA0ev hAB0 hAC0 hB0 hC0 hrA hrB hrC hrB1 hrC1 hrAB hrAC
  intro n; induction n with
  | zero => intro A B C _ _ _ _ _ _ _ _; simp
  | succ k ih =>
    intro A B C hA hAev hAB hAC hBiff hCiff hB hC
    have h1 := diff_step_regI x y z A B C rA rB rC hA hAev hAB hAC hB hC hrA hrB hrC
      (fun h => hrB1 (hBiff.mp h)) (fun h => hrC1 (hCiff.mp h)) hrAB hrAC
    have hstepS : diffS x y z (A + rA) (B + rB) (C + rC) ≤ diffS x y z A B C := by omega
    have hstepJ : diffJ x y z (A + rA) (B + rB) (C + rC) ≤ diffJ x y z A B C := by
      have hBeq : (if B = 1 then 0 else (rB / 2) * (y - 3)) = (if B0 = 1 then 0 else (rB / 2) * (y - 3)) := by
        by_cases h : B = 1
        · simp [h, hBiff.mp h]
        · have h0' : B0 ≠ 1 := fun hb => h (hBiff.mpr hb)
          simp [h, h0']
      have hCeq : (if C = 1 then 0 else (rC / 2) * (z - 3)) = (if C0 = 1 then 0 else (rC / 2) * (z - 3)) := by
        by_cases h : C = 1
        · simp [h, hCiff.mp h]
        · have h0' : C0 ≠ 1 := fun hc => h (hCiff.mpr hc)
          simp [h, h0']
      rw [hBeq, hCeq] at h1; omega
    have hB' : B + rB = 1 ∨ (2 ≤ B + rB ∧ (B + rB) % 2 = 0) := by
      rcases hB with rfl | ⟨h2, hev⟩
      · left; rw [hrB1 (hBiff.mp rfl)]
      · right; omega
    have hC' : C + rC = 1 ∨ (2 ≤ C + rC ∧ (C + rC) % 2 = 0) := by
      rcases hC with rfl | ⟨h2, hev⟩
      · left; rw [hrC1 (hCiff.mp rfl)]
      · right; omega
    have hBiff' : B + rB = 1 ↔ B0 = 1 := by
      constructor
      · intro h; rcases hB with rfl | ⟨h2, _⟩; exact hBiff.mp rfl; omega
      · intro h; rw [hBiff.mpr h, hrB1 h]
    have hCiff' : C + rC = 1 ↔ C0 = 1 := by
      constructor
      · intro h; rcases hC with rfl | ⟨h2, _⟩; exact hCiff.mp rfl; omega
      · intro h; rw [hCiff.mpr h, hrC1 h]
    have hrest := ih (A + rA) (B + rB) (C + rC) (by omega) (by omega) (by omega) (by omega) hBiff' hCiff' hB' hC'
    have eA : A + (k + 1) * rA = A + rA + k * rA := by rw [Nat.succ_mul]; omega
    have eB : B + (k + 1) * rB = B + rB + k * rB := by rw [Nat.succ_mul]; omega
    have eC : C + (k + 1) * rC = C + rC + k * rC := by rw [Nat.succ_mul]; omega
    rw [eA, eB, eC]
    exact ⟨Int.le_trans hrest.1 hstepS, Int.le_trans hrest.2 hstepJ⟩

/-- Repeat a verified Region II ray `(rA, rB, rC)` `n` times from any valid `(A, B, C)`! -/
private theorem regII_repeat (x y z A0 B0 C0 rA rB rC : Nat)
    (hB0 : 2 ≤ B0) (hB0ev : B0 % 2 = 0) (hBA0 : 2 * A0 ≤ B0) (hBC0 : C0 ≤ B0)
    (hA0 : A0 = 1 ∨ (2 ≤ A0 ∧ A0 % 2 = 0)) (hC0 : C0 = 1 ∨ (2 ≤ C0 ∧ C0 % 2 = 0))
    (hrA : rA % 2 = 0) (hrB : rB % 2 = 0) (hrC : rC % 2 = 0)
    (hrA1 : A0 = 1 → rA = 0) (hrC1 : C0 = 1 → rC = 0)
    (hrBA : 2 * rA ≤ rB) (hrBC : rC ≤ rB)
    (hray : diffS x y z (A0 + rA) (B0 + rB) (C0 + rC) ≤ diffS x y z A0 B0 C0 ∧
            diffJ x y z (A0 + rA) (B0 + rB) (C0 + rC) ≤ diffJ x y z A0 B0 C0) :
    ∀ n A B C,
      2 ≤ B → B % 2 = 0 → 2 * A ≤ B → C ≤ B →
      (A = 1 ↔ A0 = 1) → (C = 1 ↔ C0 = 1) →
      (A = 1 ∨ (2 ≤ A ∧ A % 2 = 0)) → (C = 1 ∨ (2 ≤ C ∧ C % 2 = 0)) →
      diffS x y z (A + n * rA) (B + n * rB) (C + n * rC) ≤ diffS x y z A B C ∧
      diffJ x y z (A + n * rA) (B + n * rB) (C + n * rC) ≤ diffJ x y z A B C := by
  have h0 := diff_step_regII x y z A0 B0 C0 rA rB rC hB0 hB0ev hBA0 hBC0 hA0 hC0 hrA hrB hrC hrA1 hrC1 hrBA hrBC
  intro n; induction n with
  | zero => intro A B C _ _ _ _ _ _ _ _; simp
  | succ k ih =>
    intro A B C hB hBev hBA hBC hAiff hCiff hA hC
    have h1 := diff_step_regII x y z A B C rA rB rC hB hBev hBA hBC hA hC hrA hrB hrC
      (fun h => hrA1 (hAiff.mp h)) (fun h => hrC1 (hCiff.mp h)) hrBA hrBC
    have hstepS : diffS x y z (A + rA) (B + rB) (C + rC) ≤ diffS x y z A B C := by omega
    have hstepJ : diffJ x y z (A + rA) (B + rB) (C + rC) ≤ diffJ x y z A B C := by
      have hAeq : (if A = 1 then 0 else (rA / 2) * (x - 3)) = (if A0 = 1 then 0 else (rA / 2) * (x - 3)) := by
        by_cases h : A = 1
        · simp [h, hAiff.mp h]
        · have h0' : A0 ≠ 1 := fun ha => h (hAiff.mpr ha)
          simp [h, h0']
      have hCeq : (if C = 1 then 0 else (rC / 2) * (z - 3)) = (if C0 = 1 then 0 else (rC / 2) * (z - 3)) := by
        by_cases h : C = 1
        · simp [h, hCiff.mp h]
        · have h0' : C0 ≠ 1 := fun hc => h (hCiff.mpr hc)
          simp [h, h0']
      rw [hAeq, hCeq] at h1; omega
    have hA' : A + rA = 1 ∨ (2 ≤ A + rA ∧ (A + rA) % 2 = 0) := by
      rcases hA with rfl | ⟨h2, hev⟩
      · left; rw [hrA1 (hAiff.mp rfl)]
      · right; omega
    have hC' : C + rC = 1 ∨ (2 ≤ C + rC ∧ (C + rC) % 2 = 0) := by
      rcases hC with rfl | ⟨h2, hev⟩
      · left; rw [hrC1 (hCiff.mp rfl)]
      · right; omega
    have hAiff' : A + rA = 1 ↔ A0 = 1 := by
      constructor
      · intro h; rcases hA with rfl | ⟨h2, _⟩; exact hAiff.mp rfl; omega
      · intro h; rw [hAiff.mpr h, hrA1 h]
    have hCiff' : C + rC = 1 ↔ C0 = 1 := by
      constructor
      · intro h; rcases hC with rfl | ⟨h2, _⟩; exact hCiff.mp rfl; omega
      · intro h; rw [hCiff.mpr h, hrC1 h]
    have hrest := ih (A + rA) (B + rB) (C + rC) (by omega) (by omega) (by omega) (by omega) hAiff' hCiff' hA' hC'
    have eA : A + (k + 1) * rA = A + rA + k * rA := by rw [Nat.succ_mul]; omega
    have eB : B + (k + 1) * rB = B + rB + k * rB := by rw [Nat.succ_mul]; omega
    have eC : C + (k + 1) * rC = C + rC + k * rC := by rw [Nat.succ_mul]; omega
    rw [eA, eB, eC]
    exact ⟨Int.le_trans hrest.1 hstepS, Int.le_trans hrest.2 hstepJ⟩

/-- Midpoint ray `(2, 4, 2)` in Region II follows in 3 lines from `(2, 4, 0)` and `(2, 4, 4)`! -/
private theorem regII_midpoint_242 (x y z A0 B0 C0 : Nat)
    (hB0 : 2 ≤ B0) (hB0ev : B0 % 2 = 0) (hBA0 : 2 * A0 ≤ B0) (hBC0 : C0 ≤ B0)
    (hA2 : 2 ≤ A0 ∧ A0 % 2 = 0) (hC2 : 2 ≤ C0 ∧ C0 % 2 = 0)
    (h240 : diffS x y z (A0 + 2) (B0 + 4) C0 ≤ diffS x y z A0 B0 C0 ∧
            diffJ x y z (A0 + 2) (B0 + 4) C0 ≤ diffJ x y z A0 B0 C0)
    (h244 : diffS x y z (A0 + 2) (B0 + 4) (C0 + 4) ≤ diffS x y z A0 B0 C0 ∧
            diffJ x y z (A0 + 2) (B0 + 4) (C0 + 4) ≤ diffJ x y z A0 B0 C0) :
    diffS x y z (A0 + 2) (B0 + 4) (C0 + 2) ≤ diffS x y z A0 B0 C0 ∧
    diffJ x y z (A0 + 2) (B0 + 4) (C0 + 2) ≤ diffJ x y z A0 B0 C0 := by
  have e0 := diff_step_regII x y z A0 B0 C0 2 4 0 hB0 hB0ev hBA0 hBC0 (Or.inr hA2) (Or.inr hC2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e2 := diff_step_regII x y z A0 B0 C0 2 4 2 hB0 hB0ev hBA0 hBC0 (Or.inr hA2) (Or.inr hC2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e4 := diff_step_regII x y z A0 B0 C0 2 4 4 hB0 hB0ev hBA0 hBC0 (Or.inr hA2) (Or.inr hC2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hA1 : A0 ≠ 1 := by omega
  have hC1 : C0 ≠ 1 := by omega
  simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_div, hA1, hC1, ↓reduceIte] at e0 e2 e4
  constructor <;> omega

/-- Complete Region II cone closure from base `(2, 4, C0)` (`C0 ∈ {2, 4}`) using rays `(0,2,0), (0,2,2), (2,4,0), (2,4,4)`. -/
private theorem regII_cone_24 (x y z C0 dA dB dC : Nat)
    (hC0 : C0 = 2 ∨ C0 = 4)
    (hdAev : dA % 2 = 0) (hdBev : dB % 2 = 0) (hdCev : dC % 2 = 0)
    (hdBA : 2 * dA ≤ dB) (hdBC : dC ≤ dB)
    (h_020 : diffS x y z 2 6 C0 ≤ diffS x y z 2 4 C0 ∧ diffJ x y z 2 6 C0 ≤ diffJ x y z 2 4 C0)
    (h_022 : diffS x y z 2 6 (C0 + 2) ≤ diffS x y z 2 4 C0 ∧ diffJ x y z 2 6 (C0 + 2) ≤ diffJ x y z 2 4 C0)
    (h_240 : diffS x y z 4 8 C0 ≤ diffS x y z 2 4 C0 ∧ diffJ x y z 4 8 C0 ≤ diffJ x y z 2 4 C0)
    (h_244 : diffS x y z 4 8 (C0 + 4) ≤ diffS x y z 2 4 C0 ∧ diffJ x y z 4 8 (C0 + 4) ≤ diffJ x y z 2 4 C0) :
    diffS x y z (2 + dA) (4 + dB) (C0 + dC) ≤ diffS x y z 2 4 C0 ∧
    diffJ x y z (2 + dA) (4 + dB) (C0 + dC) ≤ diffJ x y z 2 4 C0 := by
  have hC0_2 : 2 ≤ C0 ∧ C0 % 2 = 0 ∧ C0 ≤ 4 := by rcases hC0 with rfl | rfl <;> omega
  have h_242 := regII_midpoint_242 x y z 2 4 C0 (by omega) (by omega) (by omega) hC0_2.2.2 ⟨by omega, by omega⟩ ⟨hC0_2.1, hC0_2.2.1⟩ h_240 h_244
  have r020 := regII_repeat x y z 2 4 C0 0 2 0 (by omega) (by omega) (by omega) hC0_2.2.2 (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨hC0_2.1, hC0_2.2.1⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h_020
  have r022 := regII_repeat x y z 2 4 C0 0 2 2 (by omega) (by omega) (by omega) hC0_2.2.2 (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨hC0_2.1, hC0_2.2.1⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h_022
  have r240 := regII_repeat x y z 2 4 C0 2 4 0 (by omega) (by omega) (by omega) hC0_2.2.2 (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨hC0_2.1, hC0_2.2.1⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h_240
  have r242 := regII_repeat x y z 2 4 C0 2 4 2 (by omega) (by omega) (by omega) hC0_2.2.2 (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨hC0_2.1, hC0_2.2.1⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h_242
  have r244 := regII_repeat x y z 2 4 C0 2 4 4 (by omega) (by omega) (by omega) hC0_2.2.2 (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨hC0_2.1, hC0_2.2.1⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h_244
  let a := dA / 2; let b := dB / 2; let c := dC / 2
  let n44 := min a (c / 2)
  have s1 := r244 n44 2 4 C0 (by omega) (by omega) (by omega) hC0_2.2.2 Iff.rfl Iff.rfl (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨hC0_2.1, hC0_2.2.1⟩)
  let A1 := 2 + n44 * 2; let B1 := 4 + n44 * 4; let C1 := C0 + n44 * 4
  by_cases hcase : a ≤ c / 2
  · -- `n44 = a`: take `c - 2*a` steps of `(0, 2, 2)` and `b - c` steps of `(0, 2, 0)`!
    let n022 := c - 2 * a
    let n020 := b - c
    have s2 := r022 n022 A1 B1 C1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    let A2 := A1 + n022 * 0; let B2 := B1 + n022 * 2; let C2 := C1 + n022 * 2
    have s3 := r020 n020 A2 B2 C2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    have eA : A2 + n020 * 0 = 2 + dA := by dsimp only [A2, A1, n44, a]; omega
    have eB : B2 + n020 * 2 = 4 + dB := by dsimp only [B2, B1, n022, n020, n44, a, b, c]; omega
    have eC : C2 + n020 * 0 = C0 + dC := by dsimp only [C2, C1, n022, n44, a, c]; omega
    rw [eA, eB, eC] at s3
    exact ⟨Int.le_trans s3.1 (Int.le_trans s2.1 s1.1), Int.le_trans s3.2 (Int.le_trans s2.2 s1.2)⟩
  · -- `n44 = c / 2 < a`: take `c % 2` step(s) of `(2, 4, 2)`, `a - c/2 - c%2` steps of `(2, 4, 0)`, and `b - 2*a` steps of `(0, 2, 0)`!
    let n242 := c % 2
    let n240 := a - c / 2 - n242
    let n020 := b - 2 * a
    have s2 := r242 n242 A1 B1 C1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    let A2 := A1 + n242 * 2; let B2 := B1 + n242 * 4; let C2 := C1 + n242 * 2
    have s3 := r240 n240 A2 B2 C2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    let A3 := A2 + n240 * 2; let B3 := B2 + n240 * 4; let C3 := C2 + n240 * 0
    have s4 := r020 n020 A3 B3 C3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    have eA : A3 + n020 * 0 = 2 + dA := by dsimp only [A3, A2, A1, n240, n242, n44, a, c]; omega
    have eB : B3 + n020 * 2 = 4 + dB := by dsimp only [B3, B2, B1, n020, n240, n242, n44, a, b, c]; omega
    have eC : C3 + n020 * 0 = C0 + dC := by dsimp only [C3, C2, C1, n242, n44, c]; omega
    rw [eA, eB, eC] at s4
    exact ⟨Int.le_trans s4.1 (Int.le_trans s3.1 (Int.le_trans s2.1 s1.1)),
           Int.le_trans s4.2 (Int.le_trans s3.2 (Int.le_trans s2.2 s1.2))⟩

/-! ## 6. Universal Private Square Theorem (`∀ a b c x y z`) -/

private theorem pow2_pos_and_even (e : Nat) : 1 ≤ 2 ^ e ∧ (2 ^ e = 1 ∨ (2 ≤ 2 ^ e ∧ 2 ^ e % 2 = 0)) := by
  cases e with
  | zero => exact ⟨by omega, Or.inl rfl⟩
  | succ k =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.pow_succ]; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩

/-- **Universal Square-Inequality Theorem (`thm_square_private_ineq`):**
    For ALL nonnegative integer child harvests `x, y, z : Nat` and ALL dyadic slopes
    `A = 2^a`, `B = 2^b`, `C = 2^c`, BOTH private square inequalities `(12)` hold! -/
theorem thm_square_private_ineq (a b c x y z : Nat) :
    diffS x y z (2 ^ a) (2 ^ b) (2 ^ c) ≤ 0 ∧ diffJ x y z (2 ^ a) (2 ^ b) (2 ^ c) ≤ 0 := by
  suffices hsym : ∀ a b c : Nat, 2 ^ c ≤ 2 ^ b → ∀ x y z : Nat,
      diffS x y z (2 ^ a) (2 ^ b) (2 ^ c) ≤ 0 ∧ diffJ x y z (2 ^ a) (2 ^ b) (2 ^ c) ≤ 0 by
    by_cases hcb : 2 ^ c ≤ 2 ^ b
    · exact hsym a b c hcb x y z
    · rw [← diffS_comm, ← diffJ_comm]
      exact hsym a c b (by omega) x z y
  intro a b c hcb
  rcases pow2_pos_and_even a with ⟨hA1, hAev⟩
  rcases pow2_pos_and_even b with ⟨hB1, hBev⟩
  rcases pow2_pos_and_even c with ⟨hC1, hCev⟩
  apply reduce_to_box (2 ^ a) (2 ^ b) (2 ^ c) hA1 hB1 hC1
    (by rcases hAev with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)
    (by rcases hBev with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)
    (by rcases hCev with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)
  intro x y z hx hy hz
  by_cases hRegI : 2 ^ b ≤ 2 ^ a
  · -- Region I: `2^a ≥ 2^b ≥ 2^c`
    rcases hAev with hAeq1 | ⟨hA2, hA2ev⟩
    · have hB_eq1 : 2 ^ b = 1 := by omega
      have hC_eq1 : 2 ^ c = 1 := by omega
      rw [hAeq1, hB_eq1, hC_eq1]
      exact (extract_cert cert_base_1_1_1 x y z hx hy hz).1
    · rcases hBev with hBeq1 | ⟨hB2, hB2ev⟩
      · have hC_eq1 : 2 ^ c = 1 := by omega
        rw [hBeq1, hC_eq1]
        rcases extract_cert cert_base_2_1_1 x y z hx hy hz with ⟨hb, hr⟩
        have s := regI_repeat x y z 2 1 1 2 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
          (by omega) (by omega) (by omega) (fun _ => rfl) (fun _ => rfl) (by omega) (by omega) (hr (2, 0, 0) (by simp))
          ((2 ^ a - 2) / 2) 2 1 1 (by omega) (by omega) (by omega) (by omega) Iff.rfl Iff.rfl (Or.inl rfl) (Or.inl rfl)
        have eA : 2 + (2 ^ a - 2) / 2 * 2 = 2 ^ a := by omega
        rw [eA, Nat.mul_zero, Nat.add_zero] at s
        exact ⟨Int.le_trans s.1 hb.1, Int.le_trans s.2 hb.2⟩
      · rcases hCev with hCeq1 | ⟨hC2, hC2ev⟩
        · rw [hCeq1]
          rcases extract_cert cert_base_2_2_1 x y z hx hy hz with ⟨hb, hr⟩
          have r200 := regI_repeat x y z 2 2 1 2 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inl rfl)
            (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (hr (2, 0, 0) (by simp))
          have r220 := regI_repeat x y z 2 2 1 2 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inl rfl)
            (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (hr (2, 2, 0) (by simp))
          let n1 := (2 ^ b - 2) / 2; let n0 := (2 ^ a - 2 ^ b) / 2
          have s1 := r220 n1 2 2 1 (by omega) (by omega) (by omega) (by omega) Iff.rfl Iff.rfl (Or.inr ⟨by omega, by omega⟩) (Or.inl rfl)
          have s2 := r200 n0 (2 + n1 * 2) (2 + n1 * 2) (1 + n1 * 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inl rfl)
          have eA : 2 + n1 * 2 + n0 * 2 = 2 ^ a := by dsimp only [n1, n0]; omega
          have eB : 2 + n1 * 2 + n0 * 0 = 2 ^ b := by dsimp only [n1]; omega
          have eC : 1 + n1 * 0 + n0 * 0 = 1 := by omega
          rw [eA, eB, eC] at s2
          exact ⟨Int.le_trans s2.1 (Int.le_trans s1.1 hb.1), Int.le_trans s2.2 (Int.le_trans s1.2 hb.2)⟩
        · rcases extract_cert cert_base_2_2_2 x y z hx hy hz with ⟨hb, hr⟩
          have r200 := regI_repeat x y z 2 2 2 2 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hr (2, 0, 0) (by simp))
          have r220 := regI_repeat x y z 2 2 2 2 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hr (2, 2, 0) (by simp))
          have r222 := regI_repeat x y z 2 2 2 2 2 2 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hr (2, 2, 2) (by simp))
          let n2 := (2 ^ c - 2) / 2; let n1 := (2 ^ b - 2 ^ c) / 2; let n0 := (2 ^ a - 2 ^ b) / 2
          have s1 := r222 n2 2 2 2 (by omega) (by omega) (by omega) (by omega) Iff.rfl Iff.rfl (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
          have s2 := r220 n1 (2 + n2 * 2) (2 + n2 * 2) (2 + n2 * 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
          have s3 := r200 n0 (2 + n2 * 2 + n1 * 2) (2 + n2 * 2 + n1 * 2) (2 + n2 * 2 + n1 * 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
          have eA : 2 + n2 * 2 + n1 * 2 + n0 * 2 = 2 ^ a := by dsimp only [n2, n1, n0]; omega
          have eB : 2 + n2 * 2 + n1 * 2 + n0 * 0 = 2 ^ b := by dsimp only [n2, n1]; omega
          have eC : 2 + n2 * 2 + n1 * 0 + n0 * 0 = 2 ^ c := by dsimp only [n2]; omega
          rw [eA, eB, eC] at s3
          exact ⟨Int.le_trans s3.1 (Int.le_trans s2.1 (Int.le_trans s1.1 hb.1)),
                 Int.le_trans s3.2 (Int.le_trans s2.2 (Int.le_trans s1.2 hb.2))⟩
  · -- Region II: `2^b > 2^a`, so `2 * 2^a ≤ 2^b` and `2^c ≤ 2^b`!
    have hBA : 2 * 2 ^ a ≤ 2 ^ b := by
      have hab : a + 1 ≤ b := by
        by_cases h : b ≤ a
        · exact absurd (Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) h) hRegI
        · omega
      have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) hab
      rw [Nat.pow_succ] at hp; omega
    have hB2ev : 2 ^ b % 2 = 0 := by
      rcases hBev with h | ⟨_, h⟩
      · omega
      · exact h
    rcases hAev with hAeq1 | ⟨hA2, hA2ev⟩
    · rw [hAeq1]
      rcases hCev with hCeq1 | ⟨hC2, hC2ev⟩
      · rw [hCeq1]
        rcases extract_cert cert_base_1_2_1 x y z hx hy hz with ⟨hb, hr⟩
        have s := regII_repeat x y z 1 2 1 0 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
          (by omega) (by omega) (by omega) (fun _ => rfl) (fun _ => rfl) (by omega) (by omega) (hr (0, 2, 0) (by simp))
          ((2 ^ b - 2) / 2) 1 2 1 (by omega) (by omega) (by omega) (by omega) Iff.rfl Iff.rfl (Or.inl rfl) (Or.inl rfl)
        have eB : 2 + (2 ^ b - 2) / 2 * 2 = 2 ^ b := by omega
        rw [Nat.mul_zero, Nat.add_zero, eB] at s
        exact ⟨Int.le_trans s.1 hb.1, Int.le_trans s.2 hb.2⟩
      · rcases extract_cert cert_base_1_2_2 x y z hx hy hz with ⟨hb, hr⟩
        have r020 := regII_repeat x y z 1 2 2 0 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inr ⟨by omega, by omega⟩)
          (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) (hr (0, 2, 0) (by simp))
        have r022 := regII_repeat x y z 1 2 2 0 2 2 (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inr ⟨by omega, by omega⟩)
          (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) (hr (0, 2, 2) (by simp))
        let n1 := (2 ^ c - 2) / 2; let n0 := (2 ^ b - 2 ^ c) / 2
        have s1 := r022 n1 1 2 2 (by omega) (by omega) (by omega) (by omega) Iff.rfl Iff.rfl (Or.inl rfl) (Or.inr ⟨by omega, by omega⟩)
        have s2 := r020 n0 (1 + n1 * 0) (2 + n1 * 2) (2 + n1 * 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inr ⟨by omega, by omega⟩)
        have eA : 1 + n1 * 0 + n0 * 0 = 1 := by omega
        have eB : 2 + n1 * 2 + n0 * 2 = 2 ^ b := by dsimp only [n1, n0]; omega
        have eC : 2 + n1 * 2 + n0 * 0 = 2 ^ c := by dsimp only [n1]; omega
        rw [eA, eB, eC] at s2
        exact ⟨Int.le_trans s2.1 (Int.le_trans s1.1 hb.1), Int.le_trans s2.2 (Int.le_trans s1.2 hb.2)⟩
    · rcases hCev with hCeq1 | ⟨hC2, hC2ev⟩
      · rw [hCeq1]
        rcases extract_cert cert_base_2_4_1 x y z hx hy hz with ⟨hb, hr⟩
        have r020 := regII_repeat x y z 2 4 1 0 2 0 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inl rfl)
          (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (hr (0, 2, 0) (by simp))
        have r240 := regII_repeat x y z 2 4 1 2 4 0 (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inl rfl)
          (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (hr (2, 4, 0) (by simp))
        let n1 := (2 ^ a - 2) / 2; let n0 := (2 ^ b - 2 * 2 ^ a) / 2
        have s1 := r240 n1 2 4 1 (by omega) (by omega) (by omega) (by omega) Iff.rfl Iff.rfl (Or.inr ⟨by omega, by omega⟩) (Or.inl rfl)
        have s2 := r020 n0 (2 + n1 * 2) (4 + n1 * 4) (1 + n1 * 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inl rfl)
        have eA : 2 + n1 * 2 + n0 * 0 = 2 ^ a := by dsimp only [n1]; omega
        have eB : 4 + n1 * 4 + n0 * 2 = 2 ^ b := by dsimp only [n1, n0]; omega
        have eC : 1 + n1 * 0 + n0 * 0 = 1 := by omega
        rw [eA, eB, eC] at s2
        exact ⟨Int.le_trans s2.1 (Int.le_trans s1.1 hb.1), Int.le_trans s2.2 (Int.le_trans s1.2 hb.2)⟩
      · by_cases hCle : 2 ^ c ≤ 2 ^ b - 2
        · rcases extract_cert cert_base_2_4_2 x y z hx hy hz with ⟨hb, hr⟩
          have s := regII_cone_24 x y z 2 (2 ^ a - 2) (2 ^ b - 4) (2 ^ c - 2) (Or.inl rfl)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (hr (0, 2, 0) (by simp)) (hr (0, 2, 2) (by simp)) (hr (2, 4, 0) (by simp)) (hr (2, 4, 4) (by simp))
          have eA : 2 + (2 ^ a - 2) = 2 ^ a := by omega
          have eB : 4 + (2 ^ b - 4) = 2 ^ b := by omega
          have eC : 2 + (2 ^ c - 2) = 2 ^ c := by omega
          rw [eA, eB, eC] at s
          exact ⟨Int.le_trans s.1 hb.1, Int.le_trans s.2 hb.2⟩
        · have hCeqB : 2 ^ c = 2 ^ b := by omega
          rw [hCeqB]
          rcases extract_cert cert_base_2_4_4 x y z hx hy hz with ⟨hb, hr⟩
          have s := regII_cone_24 x y z 4 (2 ^ a - 2) (2 ^ b - 4) (2 ^ b - 4) (Or.inr rfl)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (hr (0, 2, 0) (by simp)) (hr (0, 2, 2) (by simp)) (hr (2, 4, 0) (by simp)) (hr (2, 4, 4) (by simp))
          have eA : 2 + (2 ^ a - 2) = 2 ^ a := by omega
          have eB : 4 + (2 ^ b - 4) = 2 ^ b := by omega
          rw [eA, eB] at s
          exact ⟨Int.le_trans s.1 hb.1, Int.le_trans s.2 hb.2⟩

/-- Nat-form corollaries of `thm_square_private_ineq` for direct use in Theorem B! -/
theorem thm_square_S (a b c x y z : Nat) :
    scoreS x (2 ^ a) + scoreS y (2 ^ b) + scoreS z (2 ^ c) ≤
      2 * sqM (2 ^ a) (2 ^ b) (2 ^ c) +
        scoreS (twoGateHarvest (x / 2) y z) (sqW (2 ^ a) (2 ^ b) (2 ^ c)) := by
  have h := (thm_square_private_ineq a b c x y z).1
  unfold diffS at h; omega

theorem thm_square_J (a b c x y z : Nat) :
    scoreJ x (2 ^ a) + scoreJ y (2 ^ b) + scoreJ z (2 ^ c) ≤
      sqShift x y z (2 ^ a) (2 ^ b) (2 ^ c) +
        2 * sqM (2 ^ a) (2 ^ b) (2 ^ c) +
        sqCap (twoGateHarvest (x / 2) y z) y z (2 ^ a) (2 ^ b) (2 ^ c) := by
  have h := (thm_square_private_ineq a b c x y z).2
  unfold diffJ at h; omega

end GraphPebbling.PaperE
