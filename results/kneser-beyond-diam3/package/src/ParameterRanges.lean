import LayerRouting

open scoped BigOperators Classical

namespace PaperJ2.Ranges

open PaperJ2.Batching PaperJ2.Shells PaperJ2.Routing

/-! ### Elementary binomial inequalities for the uniform parameter check -/

theorem two_pow_descFactorial_le {m k s : ℕ} (h : 2 * m ≤ k) :
    2 ^ s * Nat.descFactorial m s ≤ Nat.descFactorial k s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    have hfac : 2 * (m - s) ≤ k - s := by omega
    calc 2 ^ s * 2 * ((m - s) * Nat.descFactorial m s)
        = (2 * (m - s)) * (2 ^ s * Nat.descFactorial m s) := by ring
      _ ≤ (k - s) * Nat.descFactorial k s := Nat.mul_le_mul hfac ih

theorem two_pow_choose_le {m k s : ℕ} (h : 2 * m ≤ k) :
    2 ^ s * Nat.choose m s ≤ Nat.choose k s := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos s)
  have h1 := Nat.descFactorial_eq_factorial_mul_choose m s
  have h2 := Nat.descFactorial_eq_factorial_mul_choose k s
  have h3 := two_pow_descFactorial_le (s := s) h
  rw [h1, h2] at h3
  calc s.factorial * (2 ^ s * Nat.choose m s)
      = 2 ^ s * (s.factorial * Nat.choose m s) := by ring
    _ ≤ s.factorial * Nat.choose k s := h3

theorem descFactorial_succ_front (n s : ℕ) :
    (n + 1).descFactorial (s + 1) = (n + 1) * n.descFactorial s := by
  induction s with
  | zero => simp [Nat.descFactorial_succ]
  | succ s ih =>
    rw [Nat.descFactorial_succ (n + 1) (s + 1), ih, Nat.descFactorial_succ n s,
      Nat.add_sub_add_right]
    ring

theorem pow_factorial_le_descFactorial {a n s : ℕ} (ha : 1 ≤ a) (hn : a * s ≤ n) :
    a ^ s * s.factorial ≤ Nat.descFactorial n s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have hn1 : 1 ≤ n := by nlinarith
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [descFactorial_succ_front]
    have hih := ih (n := m) (by nlinarith)
    have hfac : a * (s + 1) ≤ m + 1 := by nlinarith
    calc a ^ (s + 1) * (s + 1).factorial
        = (a * (s + 1)) * (a ^ s * s.factorial) := by rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ (m + 1) * Nat.descFactorial m s := Nat.mul_le_mul hfac hih

theorem pow_le_choose_mul {a s : ℕ} (ha : 1 ≤ a) :
    a ^ s ≤ Nat.choose (a * s) s := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos s)
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (a * s) s
  have h3 := pow_factorial_le_descFactorial ha (le_refl (a * s))
  rw [h2] at h3
  calc s.factorial * a ^ s = a ^ s * s.factorial := by ring
    _ ≤ s.factorial * Nat.choose (a * s) s := h3

theorem pow_le_choose_mul_succ {a s : ℕ} (ha : 1 ≤ a) :
    a ^ s ≤ Nat.choose (a * s + 1) s :=
  le_trans (pow_le_choose_mul ha) (Nat.choose_le_choose s (Nat.le_succ _))

/-! ### Uniform check of condition (1) for `s ≥ 3` and `2s+2 ≤ k ≤ 2s(s+1)+1` -/

private theorem seven_five_pow_ge {a : ℕ} (ha : 5 ≤ a) : 8 * 4 ^ a ≤ 7 * 5 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    omega

private theorem seven_six_pow_ge {s : ℕ} (hs : 5 ≤ s) : 8 * 4 ^ (s + 1) ≤ 7 * 6 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ 4 (n + 1), pow_succ 6 n]
    omega

private theorem a_pow_ge_five_pow {a s : ℕ} (ha : 5 ≤ a) (has : a ≤ s) :
    5 ^ a ≤ a ^ s := by
  calc 5 ^ a ≤ a ^ a := Nat.pow_le_pow_left ha a
    _ ≤ a ^ s := Nat.pow_le_pow_right (by omega) has

private theorem condOne_of_ratio {s k j p : ℕ} (hs : 3 ≤ s)
    (hp_def : p = if lowIdx s j < highIdx s (k - j) then j else k - j + s)
    (h2p : 2 * (p - s) ≤ k)
    (hrat : 8 * 2 ^ (idxOf s k j + 1) ≤ 7 * Nat.choose p s) :
    condOne s k j := by
  unfold condOne
  rw [← hp_def]
  set d := dCount k s
  have hpow8 : 8 ≤ 2 ^ s := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hbad : 8 * Nat.choose (p - s) s ≤ d := by
    calc 8 * Nat.choose (p - s) s
        ≤ 2 ^ s * Nat.choose (p - s) s := Nat.mul_le_mul_right _ hpow8
      _ ≤ Nat.choose k s := two_pow_choose_le h2p
  have hsub : 7 * d ≤ 8 * (d - Nat.choose (p - s) s) := by omega
  have hh : idxOf s k j + 3 - 2 = idxOf s k j + 1 := by omega
  change 2 ^ (idxOf s k j + 3 - 2) * d ≤ Nat.choose p s * (d - Nat.choose (p - s) s)
  rw [hh]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  calc 8 * (2 ^ (idxOf s k j + 1) * d)
      = (8 * 2 ^ (idxOf s k j + 1)) * d := by ring
    _ ≤ (7 * Nat.choose p s) * d := Nat.mul_le_mul_right d hrat
    _ = Nat.choose p s * (7 * d) := by ring
    _ ≤ Nat.choose p s * (8 * (d - Nat.choose (p - s) s)) := Nat.mul_le_mul_left _ hsub
    _ = 8 * (Nat.choose p s * (d - Nat.choose (p - s) s)) := by ring

private theorem two_pow_two_mul (a : ℕ) : 2 ^ (2 * a) = 4 ^ a := by
  rw [pow_mul]; rfl

theorem condOne_of_s_ge_3 {s k j : ℕ} (hs : 3 ≤ s) (hk_lo : 2 * s + 2 ≤ k)
    (hk_hi : k ≤ 2 * s * (s + 1) + 1) (hj_lo : s < j) (hj_hi : j < k) :
    condOne s k j := by
  set p := if lowIdx s j < highIdx s (k - j) then j else k - j + s with hp_def
  have hnotlt : ¬ j < s := by omega
  have hrow :
      (∃ a, isLow s k j a ∧ a ≤ s ∧ a * s + 1 ≤ p ∧ 2 * (p - s) ≤ k ∧ idxOf s k j + 1 = 2 * a) ∨
      (∃ a, isHigh s k j a ∧ a ≤ s + 1 ∧ a * s + 1 ≤ p ∧ 2 * (p - s) ≤ k ∧ idxOf s k j + 1 = 2 * a - 1) := by
    rcases table_classify (by omega) hj_lo hj_hi with ⟨hcmp, hL, hieq⟩ | ⟨hcmp, hH, hieq⟩
    · left
      set a := lowIdx s j
      have ⟨ha, hj1, hj2, hb1⟩ := hL
      have hpeq : p = j := by rw [hp_def, ite_eq_left hcmp]
      have ha_le : a ≤ s := by
        have h2a : 2 * (a * s) + 2 ≤ 2 * s * (s + 1) + 1 := by omega
        have hlt : a * s < s * (s + 1) := by linarith
        by_contra hgt
        push Not at hgt
        have : s * (s + 1) ≤ a * s := by
          calc s * (s + 1) = (s + 1) * s := by ring
            _ ≤ a * s := Nat.mul_le_mul_right s hgt
        omega
      have h2p : 2 * (p - s) ≤ k := by
        rw [hpeq]
        have : j - s ≤ a * s := by
          have : (a + 1) * s = a * s + s := by ring
          omega
        omega
      exact ⟨a, hL, ha_le, by rw [hpeq]; omega, h2p, by omega⟩
    · right
      set a := highIdx s (k - j)
      have ⟨ha, hb1, hb2, hj1⟩ := hH
      have hpeq : p = k - j + s := by rw [hp_def, ite_eq_right (Nat.not_lt.mpr hcmp)]
      have has_eq : (a - 1) * s + s = a * s := by
        rw [Nat.sub_mul, Nat.one_mul]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left s ha)
      have ha_le : a ≤ s + 1 := by
        have h2a : (a - 1) * s + a * s + 2 ≤ 2 * s * (s + 1) + 1 := by omega
        by_contra hgt
        push Not at hgt
        have : s + 1 ≤ a - 1 := by omega
        have hm1 : (s + 1) * s ≤ (a - 1) * s := Nat.mul_le_mul_right s this
        have hm2 : (s + 2) * s ≤ a * s := Nat.mul_le_mul_right s (by omega)
        have hring : (s + 1) * s + (s + 2) * s = 2 * s * (s + 1) + s := by ring
        omega
      have h2p : 2 * (p - s) ≤ k := by
        rw [hpeq]; omega
      exact ⟨a, hH, ha_le, by rw [hpeq]; omega, h2p, by omega⟩
  -- Handle `a = 1` uniformly for all `s ≥ 3`
  have ha1_ok : ∀ (hex : idxOf s k j + 1 ≤ 2), s + 1 ≤ p → 2 * (p - s) ≤ k → condOne s k j := by
    intro hex hp_ge h2p
    by_cases hlt2 : p < 2 * s
    · unfold condOne
      rw [← hp_def]
      change 2 ^ (idxOf s k j + 3 - 2) * dCount k s ≤
        Nat.choose p s * (dCount k s - Nat.choose (p - s) s)
      have h0 : Nat.choose (p - s) s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.sub_zero]
      have hc : 4 ≤ Nat.choose p s := by
        have h1 : Nat.choose (s + 1) s ≤ Nat.choose p s := Nat.choose_le_choose s hp_ge
        have h2 : Nat.choose (s + 1) s = s + 1 := Nat.choose_succ_self_right s
        omega
      have hpow : 2 ^ (idxOf s k j + 3 - 2) ≤ 4 := by
        calc 2 ^ (idxOf s k j + 3 - 2) = 2 ^ (idxOf s k j + 1) := by rfl
          _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hex
          _ = 4 := by decide
      exact Nat.mul_le_mul_right _ (le_trans hpow hc)
    · apply condOne_of_ratio hs hp_def h2p
      have h20 : 20 ≤ Nat.choose p s := by
        have h1 : 20 ≤ Nat.choose (2 * s) s := by
          by_cases hs3 : s = 3
          · subst hs3; decide
          · by_cases hs4 : s = 4
            · subst hs4; decide
            · have h2p' : 2 ^ s ≤ Nat.choose (2 * s) s := pow_le_choose_mul (a := 2) (s := s) (by decide)
              have h32 : 32 ≤ 2 ^ s := by
                calc 32 = 2 ^ 5 := by decide
                  _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
              omega
        exact le_trans h1 (Nat.choose_le_choose s (by omega))
      have hpow : 2 ^ (idxOf s k j + 1) ≤ 4 := by
        calc 2 ^ (idxOf s k j + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hex
          _ = 4 := by decide
      omega
  rcases hrow with ⟨a, hL, ha_le, hp_ge, h2p, hidx⟩ | ⟨a, hH, ha_le, hp_ge, h2p, hidx⟩
  · have ha1 : 1 ≤ a := hL.1
    by_cases h1 : a = 1
    · exact ha1_ok (by omega) (by rw [h1] at hp_ge; linarith) h2p
    · apply condOne_of_ratio hs hp_def h2p
      rw [hidx, two_pow_two_mul]
      by_cases hs3 : s = 3
      · subst hs3
        have ha_cases : a = 2 ∨ a = 3 := by omega
        rcases ha_cases with rfl | rfl
        · have hc : Nat.choose 7 3 ≤ Nat.choose p 3 := Nat.choose_le_choose 3 hp_ge
          have hv : Nat.choose 7 3 = 35 := by decide
          omega
        · have hc : Nat.choose 10 3 ≤ Nat.choose p 3 := Nat.choose_le_choose 3 hp_ge
          have hv : Nat.choose 10 3 = 120 := by decide
          omega
      · by_cases hs4 : s = 4
        · subst hs4
          have ha_cases : a = 2 ∨ a = 3 ∨ a = 4 := by omega
          rcases ha_cases with rfl | rfl | rfl
          · have hc : Nat.choose 9 4 ≤ Nat.choose p 4 := Nat.choose_le_choose 4 hp_ge
            have hv : Nat.choose 9 4 = 126 := by decide
            omega
          · have hc : Nat.choose 13 4 ≤ Nat.choose p 4 := Nat.choose_le_choose 4 hp_ge
            have hv : Nat.choose 13 4 = 715 := by decide
            omega
          · have hc : Nat.choose 17 4 ≤ Nat.choose p 4 := Nat.choose_le_choose 4 hp_ge
            have hv : Nat.choose 17 4 = 2380 := by decide
            omega
        · have hs5 : 5 ≤ s := by omega
          have hpow : a ^ s ≤ Nat.choose p s :=
            le_trans (pow_le_choose_mul_succ (by omega)) (Nat.choose_le_choose s hp_ge)
          have hineq : 8 * 4 ^ a ≤ 7 * a ^ s := by
            by_cases ha4 : a ≤ 4
            · have h5 : a ^ 5 ≤ a ^ s := Nat.pow_le_pow_right (by omega) hs5
              have ha_c : a = 2 ∨ a = 3 ∨ a = 4 := by omega
              rcases ha_c with rfl | rfl | rfl <;> omega
            · exact le_trans (seven_five_pow_ge (by omega)) (Nat.mul_le_mul_left 7 (a_pow_ge_five_pow (by omega) ha_le))
          exact le_trans hineq (Nat.mul_le_mul_left 7 hpow)
  · have ha1 : 1 ≤ a := hH.1
    by_cases h1 : a = 1
    · exact ha1_ok (by omega) (by rw [h1] at hp_ge; linarith) h2p
    · apply condOne_of_ratio hs hp_def h2p
      rw [hidx]
      have hpow_le : 2 ^ (2 * a - 1) ≤ 4 ^ a := by
        calc 2 ^ (2 * a - 1) ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 4 ^ a := two_pow_two_mul a
      by_cases hs3 : s = 3
      · subst hs3
        have ha_cases : a = 2 ∨ a = 3 ∨ a = 4 := by omega
        rcases ha_cases with rfl | rfl | rfl
        · have hc : Nat.choose 7 3 ≤ Nat.choose p 3 := Nat.choose_le_choose 3 hp_ge
          have hv : Nat.choose 7 3 = 35 := by decide
          omega
        · have hc : Nat.choose 10 3 ≤ Nat.choose p 3 := Nat.choose_le_choose 3 hp_ge
          have hv : Nat.choose 10 3 = 120 := by decide
          omega
        · have hc : Nat.choose 13 3 ≤ Nat.choose p 3 := Nat.choose_le_choose 3 hp_ge
          have hv : Nat.choose 13 3 = 286 := by decide
          omega
      · by_cases hs4 : s = 4
        · subst hs4
          have ha_cases : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
          rcases ha_cases with rfl | rfl | rfl | rfl
          · have hc : Nat.choose 9 4 ≤ Nat.choose p 4 := Nat.choose_le_choose 4 hp_ge
            have hv : Nat.choose 9 4 = 126 := by decide
            omega
          · have hc : Nat.choose 13 4 ≤ Nat.choose p 4 := Nat.choose_le_choose 4 hp_ge
            have hv : Nat.choose 13 4 = 715 := by decide
            omega
          · have hc : Nat.choose 17 4 ≤ Nat.choose p 4 := Nat.choose_le_choose 4 hp_ge
            have hv : Nat.choose 17 4 = 2380 := by decide
            omega
          · have hc : Nat.choose 21 4 ≤ Nat.choose p 4 := Nat.choose_le_choose 4 hp_ge
            have hv : Nat.choose 21 4 = 5985 := by decide
            omega
        · have hs5 : 5 ≤ s := by omega
          have hpow : a ^ s ≤ Nat.choose p s :=
            le_trans (pow_le_choose_mul_succ (by omega)) (Nat.choose_le_choose s hp_ge)
          have hineq : 8 * 4 ^ a ≤ 7 * a ^ s := by
            by_cases ha4 : a ≤ 4
            · have h5 : a ^ 5 ≤ a ^ s := Nat.pow_le_pow_right (by omega) hs5
              have ha_c : a = 2 ∨ a = 3 ∨ a = 4 := by omega
              rcases ha_c with rfl | rfl | rfl <;> omega
            · by_cases has : a ≤ s
              · exact le_trans (seven_five_pow_ge (by omega)) (Nat.mul_le_mul_left 7 (a_pow_ge_five_pow (by omega) has))
              · have heq : a = s + 1 := by omega
                subst heq
                calc 8 * 4 ^ (s + 1) ≤ 7 * 6 ^ s := seven_six_pow_ge hs5
                  _ ≤ 7 * (s + 1) ^ s := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (by omega) s)
          exact le_trans (Nat.mul_le_mul_left 8 hpow_le) (le_trans hineq (Nat.mul_le_mul_left 7 hpow))

/-- **Main theorem (s ≥ 3, large family).** Every Kneser graph `K(2k+s, k)` with
`s ≥ 3` and `2s + 2 ≤ k ≤ 2s(s + 1) + 1` is Class 0 at every root. -/
theorem kneser_class_zero_s3_main {k s : ℕ} (hs : 3 ≤ s)
    (hk_lo : 2 * s + 2 ≤ k) (hk_hi : k ≤ 2 * s * (s + 1) + 1) :
    IsClassZero (kneserGraph (2 * k + s) k (by omega)) :=
  layer_route_class_zero (by omega) hk_lo (fun j hj1 hj2 =>
    condOne_of_s_ge_3 hs hk_lo hk_hi hj1 hj2)

end PaperJ2.Ranges
