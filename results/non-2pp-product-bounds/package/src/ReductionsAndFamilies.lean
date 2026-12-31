import Core
import TreesAndHealing

namespace PaperS

open scoped BigOperators

/-! ### Part 1: Pair-Mass Barrier `F₀` & Zero-Loss `PZL-2PP` Implication -/

section PairMassBarrier

variable {V : Type*} [Fintype V] [DecidableEq V]

def pairMass (C : Config (V × Fin 2)) : ℕ :=
  mass (slice0 C) + floorHalfMass (slice1 C)

lemma step_pairMass_le {G : SimpleGraph V} {C D : Config (V × Fin 2)}
    (hs : Step (cartProd G K2) C D) : pairMass D ≤ pairMass C := by
  cases hs with
  | @move p q hadj C h2 =>
    rcases p with ⟨u, i⟩
    rcases q with ⟨v, j⟩
    rcases hadj with ⟨hij, huv⟩ | ⟨huv, hij⟩
    · -- Horizontal move within copy i = j
      subst hij
      fin_cases i
      · -- Move inside copy 0: mass drops by 1, slice1 unchanged
        have h1 : slice1 (fire (u, 0) (v, 0) C) = slice1 C := by
          funext w; dsimp [slice1, fire]; simp
        have h0 : slice0 (fire (u, 0) (v, 0) C) = fire u v (slice0 C) := by
          funext w; dsimp [slice0, fire]
          by_cases hwu : w = u
          · subst hwu; simp
          · by_cases hwv : w = v
            · subst hwv; simp [huv.ne.symm]
            · simp [hwu, hwv]
        have hdrop := step_mass_drop (Step.move huv (C := slice0 C) h2)
        dsimp [pairMass]; rw [h0, h1]; dsimp [mass] at hdrop ⊢; omega
      · -- Move inside copy 1: slice0 unchanged, floorHalfMass non-increasing
        have h0 : slice0 (fire (u, 1) (v, 1) C) = slice0 C := by
          funext w; dsimp [slice0, fire]; simp
        have h1 : slice1 (fire (u, 1) (v, 1) C) = fire u v (slice1 C) := by
          funext w; dsimp [slice1, fire]
          by_cases hwu : w = u
          · subst hwu; simp
          · by_cases hwv : w = v
            · subst hwv; simp [huv.ne.symm]
            · simp [hwu, hwv]
        have hfl := step_floorHalfMass_le (Step.move huv (C := slice1 C) h2)
        dsimp [pairMass]; rw [h0, h1]
        exact Nat.add_le_add_left hfl _
    · -- Vertical move across K₂ at vertex u = v
      subst huv
      fin_cases i <;> fin_cases j
      · exact absurd hij.ne (by simp)
      · -- (u, 0) → (u, 1): slice0 drops by 2, slice1 gains at most 1 pair
        have hsum0 : mass (slice0 (fire (u, 0) (u, 1) C)) + 2 = mass (slice0 C) := by
          have : ∑ w : V, (slice0 (fire (u, 0) (u, 1) C) w + if w = u then 2 else 0) =
              ∑ w : V, slice0 C w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp [slice0, fire]
            by_cases hwu : w = u
            · subst hwu; simp; have h2' : 2 ≤ C (w, 0) := h2; omega
            · simp [hwu]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
          exact this
        have hsum1 : floorHalfMass (slice1 (fire (u, 0) (u, 1) C)) ≤
            floorHalfMass (slice1 C) + 1 := by
          have : ∑ w : V, slice1 (fire (u, 0) (u, 1) C) w / 2 ≤
              ∑ w : V, (slice1 C w / 2 + if w = u then 1 else 0) := by
            refine Finset.sum_le_sum fun w _ => ?_
            dsimp [slice1, fire]
            by_cases hwu : w = u
            · subst hwu; simp; omega
            · simp [hwu]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
          exact this
        dsimp [pairMass]; omega
      · -- (u, 1) → (u, 0): slice0 gains 1, slice1 loses 1 pair (exact equality!)
        have hsum0 : mass (slice0 (fire (u, 1) (u, 0) C)) = mass (slice0 C) + 1 := by
          have : ∑ w : V, slice0 (fire (u, 1) (u, 0) C) w =
              ∑ w : V, (slice0 C w + if w = u then 1 else 0) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp [slice0, fire]
            by_cases hwu : w = u
            · subst hwu; simp
            · simp [hwu]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
          exact this
        have hsum1 : floorHalfMass (slice1 (fire (u, 1) (u, 0) C)) + 1 =
            floorHalfMass (slice1 C) := by
          have : ∑ w : V, (slice1 (fire (u, 1) (u, 0) C) w / 2 + if w = u then 1 else 0) =
              ∑ w : V, slice1 C w / 2 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp [slice1, fire]
            by_cases hwu : w = u
            · subst hwu; simp; have h2' : 2 ≤ C (w, 1) := h2; omega
            · simp [hwu]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
          exact this
        dsimp [pairMass]; omega
      · exact absurd hij.ne (by simp)

lemma moves_pairMass_le {G : SimpleGraph V} {C D : Config (V × Fin 2)}
    (hm : Moves (cartProd G K2) C D) : pairMass D ≤ pairMass C := by
  induction hm with
  | refl _ => exact le_rfl
  | step s _ ih => exact le_trans ih (step_pairMass_le s)

theorem pairMass_barrier {G : SimpleGraph V} {p : ℕ} {C D : Config (V × Fin 2)}
    (hmass : mass C = 2 * p)
    (hfail : p + 1 ≤ ceilHalfMass (slice1 C))
    (hm : Moves (cartProd G K2) C D) :
    mass (slice0 D) < p := by
  have h1 := moves_pairMass_le hm
  have h2 : mass (slice0 C) + mass (slice1 C) = 2 * p := by
    have := mass_pairCfg (slice0 C) (slice1 C)
    rw [pairCfg_slices] at this; omega
  have h3 := mass_eq_floor_add_ceil (slice1 C)
  dsimp [pairMass] at h1
  omega

/-- Exact zero-loss `PZL-2PP` criterion (allowing arbitrary surplus mass `≥ 2p`). -/
theorem pzl2pp_implies_k2_price' {G : SimpleGraph V} {r : V} {p : ℕ}
    (hprice : SolvesPrice G r p)
    (hpzl : ∀ A B : Config V,
      2 * p ≤ mass A + mass B →
      ¬ Delivers G r 2 B →
      p + 1 ≤ ceilHalfMass B →
      ∃ B' : Config V, Moves G B B' ∧ Delivers G r 1 (addCfg A (floorHalf B'))) :
    SolvesPrice (cartProd G K2) (r, 0) (2 * p) := by
  intro C hC
  let A := slice0 C
  let B := slice1 C
  rw [← pairCfg_slices C]
  have hAB : 2 * p ≤ mass A + mass B := by
    have := mass_pairCfg A B; rw [pairCfg_slices] at this; omega
  by_cases hA : p ≤ mass A
  · obtain ⟨A', hm, hr⟩ := hprice A hA
    exact ⟨pairCfg A' B, moves_pairCfg_left B hm, by simp [pairCfg, hr]⟩
  · by_cases hB2 : Delivers G r 2 B
    · exact delivers_cross_k2 (t := 1) hB2
    · by_cases hceil : ceilHalfMass B ≤ p
      · have hB_eq := mass_eq_floor_add_ceil B
        have hfl : p - mass A ≤ floorHalfMass B := by omega
        obtain ⟨E, hEle, hEeven, hEmass⟩ := exists_even_sub_of_le B (p - mass A) hfl
        have hflE : mass (floorHalf E) = p - mass A := by
          have h1 := two_mul_floorHalf_add_odd E
          have h0 : oddCount E = 0 := Finset.sum_eq_zero fun v _ => by have := hEeven v; omega
          have h2 : floorHalfMass E = mass (floorHalf E) := rfl
          omega
        have hm1 := moves_cross_even_sub G A B E hEle hEeven
        have hA'_win : Delivers G r 1 (addCfg A (floorHalf E)) :=
          hprice (addCfg A (floorHalf E)) (by rw [mass_addCfg, hflE]; omega)
        obtain ⟨A', hm2, hr⟩ := hA'_win
        exact ⟨pairCfg A' _, moves_trans hm1 (moves_pairCfg_left _ hm2), by simp [pairCfg, hr]⟩
      · push_neg at hceil
        obtain ⟨B', hmB, hwin⟩ := hpzl A B hAB hB2 hceil
        have hm1 := moves_pairCfg_right A hmB
        have hm2 := moves_cross_even_sub G A B' (fun v => 2 * (B' v / 2))
          (fun v => by dsimp only; omega) (fun v => Nat.mul_mod_right 2 (B' v / 2))
        have hfl_eq : floorHalf (fun v => 2 * (B' v / 2)) = floorHalf B' := by
          funext v; dsimp [floorHalf]; omega
        rw [hfl_eq] at hm2
        obtain ⟨A', hm3, hr⟩ := hwin
        exact ⟨pairCfg A' _, moves_trans (moves_trans hm1 hm2) (moves_pairCfg_left _ hm3),
          by simp [pairCfg, hr]⟩

end PairMassBarrier

/-! ### Part 2: Partner-Test Amplification -/

section PartnerTestAmp

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Amplification of the support test `(S)`:
If `h_b(X) ≤ 1 → |X| + s(X) ≤ 2q` and `|V(H)| ≤ q` and `π(H, b) ≤ q`,
then for ALL `j ≥ 1`, `h_b(X) ≤ j → |X| + s(X) ≤ (j + 1) * q`. -/
theorem testS_amplification {H : SimpleGraph W} {b : W} {q : ℕ}
    (hcard : Fintype.card W ≤ q)
    (hprice : SolvesPrice H b q)
    (hS : ∀ X : Config W, ¬ Delivers H b 2 X → supportScore X ≤ 2 * q) :
    ∀ j : ℕ, 1 ≤ j → ∀ X : Config W, ¬ Delivers H b (j + 1) X →
      supportScore X ≤ (j + 1) * q := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    intro X hlose
    by_cases hk : k = 0
    · subst hk; simpa using hS X hlose
    · have hk1 : 1 ≤ k := by omega
      by_contra hlt
      push_neg at hlt
      have hs_le : supportCount X ≤ q := le_trans (supportCount_le_card X) hcard
      have havail : q ≤ mass X - supportCount X := by
        dsimp [supportScore] at hlt
        have hmul1 : (k + 1 + 1) * q = (k + 1) * q + q := by ring
        have hge2 : 2 * q ≤ (k + 1) * q := by
          have : 2 ≤ k + 1 := by omega
          calc 2 * q = q * 2 := by ring
            _ ≤ q * (k + 1) := Nat.mul_le_mul_left q this
            _ = (k + 1) * q := by ring
        omega
      obtain ⟨E, hEle, hsupp_eq, hEmass⟩ := exists_keep_supp_sub X q havail
      have hEwin : Delivers H b 1 E := hprice E (by omega)
      have hrem_lose : ¬ Delivers H b (k + 1) (subCfg X E) := fun h =>
        hlose (by
          have := delivers_of_sub hEle hEwin h
          simpa [Nat.add_comm] using this)
      have hrem_b := ih hk1 (subCfg X E) hrem_lose
      have hrem_mass : mass (subCfg X E) + q = mass X := by
        rw [← hEmass]; exact mass_subCfg_of_le hEle
      dsimp [supportScore] at hrem_b hlt
      rw [hsupp_eq] at hrem_b
      have hmul : (k + 1 + 1) * q = (k + 1) * q + q := by ring
      omega

/-- Exact arithmetic amplification of the packet test `(D)`:
if `h_b(X) ≤ 3 → ∃ F', J(X, F') ≤ 2q`, then deleting `(k - 1) * q` pairs yields
`h_b(X) ≤ 2k + 1 → ∃ F', J(X, F') ≤ (k + 1) * q` for all `k ≥ 1`. -/
theorem testD_amp_arith (q k f o sF' : ℕ)
    (hk : 1 ≤ k) (ho : o ≤ q)
    (hstep : (k - 1) * q ≤ f →
      (f - (k - 1) * q) - sF' + 2 * o ≤ 2 * q) :
    f - sF' + 2 * o ≤ (k + 1) * q := by
  by_cases hf : f < (k - 1) * q
  · have hmul : (k - 1) * q + 2 * q = (k + 1) * q := by
      have : k - 1 + 2 = k + 1 := by omega
      calc (k - 1) * q + 2 * q = (k - 1 + 2) * q := (Nat.add_mul _ _ _).symm
        _ = (k + 1) * q := by rw [this]
    omega
  · push_neg at hf
    have h := hstep hf
    have hmul : (k - 1) * q + 2 * q = (k + 1) * q := by
      have : k - 1 + 2 = k + 1 := by omega
      calc (k - 1) * q + 2 * q = (k - 1 + 2) * q := (Nat.add_mul _ _ _).symm
        _ = (k + 1) * q := by rw [this]
    omega

end PartnerTestAmp

/-! ### Part 3: Two-Gate Block Capacity & Mark-Choice Transfer Bounds -/

section TwoGateAndMarks

/-- Exact scalar harvest function of the two-gate block `K_{2, m+1}`. -/
def twoGateHarvest (k y z : ℕ) : ℕ :=
  if k = 0 then y / 2 + z / 2 else (k + y + z) / 2

/-- Exact private capacity upper bound of the two-gate block with arbitrary slopes
`A = max a_i`, `B ≥ C ≥ 1`. -/
theorem twoGate_capacity_bound (sumA A B C k y z r : ℕ)
    (hB_ge_C : C ≤ B) (hC_pos : 1 ≤ C)
    (hharv : twoGateHarvest k y z ≤ r) :
    2 * A * k + B * y + C * z ≤ max (B + C) (2 * A) + 2 * max B (2 * A) * r := by
  by_cases hk : k = 0
  · subst hk
    simp only [twoGateHarvest, ↓reduceIte] at hharv
    have hy_le : y ≤ 2 * (y / 2) + 1 := by omega
    have hz_le : z ≤ 2 * (z / 2) + 1 := by omega
    have h1 : B * y + C * z ≤ B + C + 2 * B * (y / 2 + z / 2) := by
      have hyB : B * y ≤ B + 2 * B * (y / 2) := by
        calc B * y ≤ B * (2 * (y / 2) + 1) := Nat.mul_le_mul_left B hy_le
          _ = B + 2 * B * (y / 2) := by ring
      have hzC : C * z ≤ C + 2 * B * (z / 2) := by
        calc C * z ≤ C * (2 * (z / 2) + 1) := Nat.mul_le_mul_left C hz_le
          _ = C + 2 * C * (z / 2) := by ring
          _ ≤ C + 2 * B * (z / 2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB_ge_C)) C
      linarith
    have h2 : B + C ≤ max (B + C) (2 * A) := le_max_left _ _
    have h3 : B ≤ max B (2 * A) := le_max_left _ _
    calc 2 * A * 0 + B * y + C * z
        = B * y + C * z := by ring
      _ ≤ B + C + 2 * B * (y / 2 + z / 2) := h1
      _ ≤ max (B + C) (2 * A) + 2 * max B (2 * A) * r := by
        have hm1 : 2 * B * (y / 2 + z / 2) ≤ 2 * max B (2 * A) * r := by
          calc 2 * B * (y / 2 + z / 2)
              ≤ 2 * max B (2 * A) * (y / 2 + z / 2) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 2 * max B (2 * A) * r := Nat.mul_le_mul_left _ hharv
        omega
  · simp only [twoGateHarvest, hk, ↓reduceIte] at hharv
    have hsum : k + y + z ≤ 2 * r + 1 := by omega
    let L := max B (2 * A)
    have h2A_le : 2 * A ≤ L := le_max_right _ _
    have hB_le : B ≤ L := le_max_left _ _
    have hC_le : C ≤ L := le_trans hB_ge_C hB_le
    have h1 : 2 * A * k + B * y + C * z ≤ L * (k + y + z) := by nlinarith
    have h2 : L * (k + y + z) ≤ L * (2 * r + 1) := Nat.mul_le_mul_left L hsum
    have h3 : L ≤ max (B + C) (2 * A) := by
      dsimp [L]
      apply max_le
      · exact le_trans (by omega : B ≤ B + C) (le_max_left _ _)
      · exact le_max_right _ _
    calc 2 * A * k + B * y + C * z ≤ L * (2 * r + 1) := le_trans h1 h2
      _ = L + 2 * L * r := by ring
      _ ≤ max (B + C) (2 * A) + 2 * L * r := Nat.add_le_add_right h3 _

/-- Exact edge-transfer bound in the mark-choice induction:
`8 * (a + (2a - 1)r - (a - 1)d) ≥ 8 * (r + 1)` whenever `a ≥ 1` and `d ≤ 2r + 1`. -/
theorem mark_edge_allowance (a r d : ℕ) (ha : 1 ≤ a) (hd : d ≤ 2 * r + 1) :
    (r + 1) + (a - 1) * d ≤ a + (2 * a - 1) * r := by
  have h1 : (a - 1) * d ≤ (a - 1) * (2 * r + 1) := Nat.mul_le_mul_left _ hd
  have h2 : (r + 1) + (a - 1) * (2 * r + 1) = a + (2 * a - 1) * r := by
    zify [ha, show 1 ≤ 2 * a by omega]; ring
  omega

/-- Exact square-block slack `L ≥ 0` in the mark-choice induction for `k = 0`. -/
theorem mark_square_slack_k0 (a b c y z r : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : c ≤ b)
    (hr : y / 2 + z / 2 ≤ r) :
    (a - 1) + (b - 1) * y + (c - 1) * z + 3 + r ≤
      a + max (2 * a) (b + c) + (max (4 * a) (2 * b) - 1) * r := by
  have hM : b + c ≤ max (2 * a) (b + c) := le_max_right _ _
  have hW : 2 * b ≤ max (4 * a) (2 * b) := le_max_right _ _
  have hhy : y ≤ 2 * (y / 2) + 1 := by omega
  have hhz : z ≤ 2 * (z / 2) + 1 := by omega
  have hby : (b - 1) * y ≤ (b - 1) * (2 * (y / 2) + 1) := Nat.mul_le_mul_left _ hhy
  have hcz : (c - 1) * z ≤ (c - 1) * (2 * (z / 2) + 1) := Nat.mul_le_mul_left _ hhz
  have hcz' : (c - 1) * (2 * (z / 2) + 1) ≤ (c - 1) + 2 * (b - 1) * (z / 2) := by
    calc (c - 1) * (2 * (z / 2) + 1)
        = (c - 1) + 2 * (c - 1) * (z / 2) := by ring
      _ ≤ (c - 1) + 2 * (b - 1) * (z / 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))) _
  have hsum_r : (b - 1) * (y / 2 + z / 2) ≤ (b - 1) * r := Nat.mul_le_mul_left _ hr
  zify [ha, hb, hc, show 1 ≤ max (4 * a) (2 * b) by omega] at hby hcz hcz' hsum_r hM hW ⊢
  nlinarith

/-- Exact square-block slack `L ≥ 0` for `1 ≤ k ≤ 2r`. -/
theorem mark_square_slack_kpos (a b c k y z r : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : c ≤ b)
    (hdyadic : b < 2 * a → b ≤ a ∧ c ≤ a)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ 2 * r)
    (hsum : k + y + z ≤ 2 * r + 1) :
    (a - 1) * (2 * k + 1) + (b - 1) * y + (c - 1) * z + (k + 3 + r) ≤
      a + max (2 * a) (b + c) + (max (4 * a) (2 * b) - 1) * r := by
  let e := 2 * r + 1 - k - y - z
  have he : k + y + z + e = 2 * r + 1 := by omega
  by_cases hbig : 2 * a ≤ b
  · have hM : b + c ≤ max (2 * a) (b + c) := le_max_right _ _
    have hW : 2 * b ≤ max (4 * a) (2 * b) := le_max_right _ _
    zify [ha, hb, hc, show 1 ≤ max (4 * a) (2 * b) by omega]
    nlinarith
  · push_neg at hbig
    obtain ⟨hba, hca⟩ := hdyadic hbig
    have hM : 2 * a ≤ max (2 * a) (b + c) := le_max_left _ _
    have hW : 4 * a ≤ max (4 * a) (2 * b) := le_max_left _ _
    have hpos : 1 ≤ e + y + z := by omega
    zify [ha, hb, hc, show 1 ≤ max (4 * a) (2 * b) by omega]
    nlinarith

end TwoGateAndMarks

/-! ### Part 4: Twin-Bisimulation Clique Blowup Lifting -/

section CliqueBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Replace a single vertex `v₀` of `G` by a clique `K_m` (`m ≥ 1`), preserving all external
adjacencies identically. -/
def blowup (G : SimpleGraph V) (v₀ : V) (m : ℕ) :
    SimpleGraph ({v : V // v ≠ v₀} ⊕ Fin m) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u.1 v.1
    | Sum.inl u, Sum.inr _ => G.Adj u.1 v₀
    | Sum.inr _, Sum.inl v => G.Adj v₀ v.1
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun x y h => by
    cases x with
    | inl u => cases y with | inl v => exact h.symm | inr j => exact h.symm
    | inr i => cases y with | inl v => exact h.symm | inr j => exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact h.ne rfl
    | inr i => exact h rfl⟩

/-- Project a configuration on `G[K_m]` down to `G` by keeping all pairs inside `F_m` and
at most one singleton (`O_F' = min(O_F, 1)`). -/
def blowupProj (v₀ : V) {m : ℕ} (C : Config ({v : V // v ≠ v₀} ⊕ Fin m)) : Config V :=
  fun v =>
    if h : v = v₀ then
      let pf := ∑ i : Fin m, C (Sum.inr i) / 2
      let of := ∑ i : Fin m, C (Sum.inr i) % 2
      2 * pf + min of 1
    else
      C (Sum.inl ⟨v, h⟩)

/-- Exact mass loss of the twin-bisimulation projection:
`mass C ≤ mass (blowupProj v₀ C) + (m - 1)` for every `m ≥ 1`. -/
theorem blowupProj_mass_loss (v₀ : V) {m : ℕ} (hm : 1 ≤ m)
    (C : Config ({v : V // v ≠ v₀} ⊕ Fin m)) :
    mass C ≤ mass (blowupProj v₀ C) + (m - 1) := by
  have hL : mass C = (∑ u : {v : V // v ≠ v₀}, C (Sum.inl u)) + (∑ i : Fin m, C (Sum.inr i)) := by
    simp [mass, Fintype.sum_sum_type]
  have hR : mass (blowupProj v₀ C) =
      (∑ u : {v : V // v ≠ v₀}, C (Sum.inl u)) +
      (2 * (∑ i : Fin m, C (Sum.inr i) / 2) + min (∑ i : Fin m, C (Sum.inr i) % 2) 1) := by
    have hsplit : ∑ v : V, blowupProj v₀ C v =
        blowupProj v₀ C v₀ + ∑ v ∈ Finset.univ.erase v₀, blowupProj v₀ C v :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)).symm
    have hhead : blowupProj v₀ C v₀ =
        2 * (∑ i : Fin m, C (Sum.inr i) / 2) + min (∑ i : Fin m, C (Sum.inr i) % 2) 1 := by
      simp [blowupProj]
    have htail : ∑ v ∈ Finset.univ.erase v₀, blowupProj v₀ C v =
        ∑ u : {v : V // v ≠ v₀}, C (Sum.inl u) := by
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro u _; exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩
      · intro v hv; simp [blowupProj, (Finset.mem_erase.mp hv).1]
    rw [mass, hsplit, hhead, htail, Nat.add_comm]
  have hFm : ∑ i : Fin m, C (Sum.inr i) =
      2 * (∑ i : Fin m, C (Sum.inr i) / 2) + ∑ i : Fin m, C (Sum.inr i) % 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by omega
  have hof_le : ∑ i : Fin m, C (Sum.inr i) % 2 ≤ m := by
    calc ∑ i : Fin m, C (Sum.inr i) % 2 ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = m := by simp
  rw [hL, hR]
  omega

/-- Exact odd-score inequality for twin-bisimulation projection (used to lift Odd-`t`-PP for `t ≥ 3`):
`oddScore C ≤ oddScore (blowupProj v₀ C) + 2 * (m - 1)` for every `m ≥ 1`. -/
theorem blowupProj_oddScore_loss (v₀ : V) {m : ℕ} (hm : 1 ≤ m)
    (C : Config ({v : V // v ≠ v₀} ⊕ Fin m)) :
    oddScore C ≤ oddScore (blowupProj v₀ C) + 2 * (m - 1) := by
  have hm_loss := blowupProj_mass_loss v₀ hm C
  have ho_L : oddCount C = (∑ u : {v : V // v ≠ v₀}, C (Sum.inl u) % 2) +
      (∑ i : Fin m, C (Sum.inr i) % 2) := by
    simp [oddCount, Fintype.sum_sum_type]
  have ho_R : oddCount (blowupProj v₀ C) =
      (∑ u : {v : V // v ≠ v₀}, C (Sum.inl u) % 2) +
      (min (∑ i : Fin m, C (Sum.inr i) % 2) 1) := by
    have hsplit : ∑ v : V, blowupProj v₀ C v % 2 =
        blowupProj v₀ C v₀ % 2 + ∑ v ∈ Finset.univ.erase v₀, blowupProj v₀ C v % 2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)).symm
    have hhead : blowupProj v₀ C v₀ % 2 = min (∑ i : Fin m, C (Sum.inr i) % 2) 1 := by
      simp [blowupProj]
    have htail : ∑ v ∈ Finset.univ.erase v₀, blowupProj v₀ C v % 2 =
        ∑ u : {v : V // v ≠ v₀}, C (Sum.inl u) % 2 := by
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro u _; exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩
      · intro v hv; simp [blowupProj, (Finset.mem_erase.mp hv).1]
    rw [oddCount, hsplit, hhead, htail, Nat.add_comm]
  have hof_le : ∑ i : Fin m, C (Sum.inr i) % 2 ≤ m := by
    calc ∑ i : Fin m, C (Sum.inr i) % 2 ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = m := by simp
  dsimp [oddScore]
  rw [ho_L, ho_R]
  have h1 := hm_loss
  omega

/-- Key twin-bisimulation move lifting:
every legal move on `G` from `blowupProj v₀ C` is simulated by a legal move on `G[K_m]`
preserving the invariant `blowupProj v₀ C' ≥ target` (in fact `=`). -/
theorem blowupProj_sim_moves (G : SimpleGraph V) (v₀ : V) {m : ℕ} (hm : 1 ≤ m)
    {C : Config ({v : V // v ≠ v₀} ⊕ Fin m)} {D : Config V}
    (hmov : Moves G (blowupProj v₀ C) D) :
    ∃ C' : Config ({v : V // v ≠ v₀} ⊕ Fin m),
      Moves (blowup G v₀ m) C C' ∧ leCfg D (blowupProj v₀ C') := by
  have hstep_sim : ∀ {C : Config ({v : V // v ≠ v₀} ⊕ Fin m)} {D : Config V},
      Step G (blowupProj v₀ C) D →
      ∃ C' : Config ({v : V // v ≠ v₀} ⊕ Fin m),
        Step (blowup G v₀ m) C C' ∧ leCfg D (blowupProj v₀ C') := by
    intro C D hs
    cases hs with
    | @move u v hadj _ h2 =>
      by_cases hu : u = v₀
      · -- Leaving the clique: pick some i ∈ Fin m with C (inr i) ≥ 2
        have hv : v ≠ v₀ := by rw [hu] at hadj; exact hadj.ne.symm
        have hpf_pos : 1 ≤ ∑ i : Fin m, C (Sum.inr i) / 2 := by
          simp [blowupProj, hu] at h2; omega
        have hex : ∃ i : Fin m, 2 ≤ C (Sum.inr i) := by
          by_contra hnone; push_neg at hnone
          have : ∑ i : Fin m, C (Sum.inr i) / 2 = 0 :=
            Finset.sum_eq_zero fun i _ => by have := hnone i; omega
          omega
        obtain ⟨i, hi⟩ := hex
        let C' := fire (Sum.inr i) (Sum.inl ⟨v, hv⟩) C
        have hadj' : (blowup G v₀ m).Adj (Sum.inr i) (Sum.inl ⟨v, hv⟩) := by
          show G.Adj v₀ v; rwa [← hu]
        have hof_le : ∑ j : Fin m, C (Sum.inr j) % 2 ≤ m := by
          calc ∑ j : Fin m, C (Sum.inr j) % 2 ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun _ _ => by omega
            _ = m := by simp
        refine ⟨C', Step.move hadj' hi, fun w => ?_⟩
        by_cases hw : w = v₀
        · subst hw
          have hpf_eq : (∑ j : Fin m, C' (Sum.inr j) / 2) + 1 = ∑ j : Fin m, C (Sum.inr j) / 2 := by
            have : ∑ j : Fin m, (C' (Sum.inr j) / 2 + if j = i then 1 else 0) =
                ∑ j : Fin m, C (Sum.inr j) / 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [C', fire]
              by_cases hji : j = i
              · subst hji; simp; omega
              · simp [hji]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
            exact this
          have hof_eq : ∑ j : Fin m, C' (Sum.inr j) % 2 = ∑ j : Fin m, C (Sum.inr j) % 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [C', fire]
            by_cases hji : j = i
            · subst hji; simp; omega
            · simp [hji]
          have hleft : fire u v (blowupProj w C) w = blowupProj w C w - 2 := by
            rw [fire, if_pos hu.symm]
          have hright : blowupProj w C' w = blowupProj w C w - 2 := by
            simp only [blowupProj, ↓reduceDIte, hof_eq]
            omega
          rw [hleft, hright]
        · by_cases hwv : w = v
          · subst hwv
            have hvu : w ≠ u := hadj.ne.symm
            have hleft : fire u w (blowupProj v₀ C) w = blowupProj v₀ C w + 1 := by
              rw [fire, if_neg hvu, if_pos rfl]
            have hright : blowupProj v₀ C' w = blowupProj v₀ C w + 1 := by
              simp [blowupProj, hv, C', fire]
            rw [hleft, hright]
          · by_cases hwu : w = u
            · subst hwu; exact absurd hu hw
            · simp [fire, blowupProj, C', hw, hwv, hwu]
      · by_cases hv : v = v₀
        · -- Entering the clique: fire into an odd vertex if one exists, else into 0
          have h2' : 2 ≤ C (Sum.inl ⟨u, hu⟩) := by simp [blowupProj, hu] at h2; exact h2
          let tgt : Fin m :=
            if hodd : ∃ j : Fin m, C (Sum.inr j) % 2 = 1 then hodd.choose else ⟨0, hm⟩
          let C' := fire (Sum.inl ⟨u, hu⟩) (Sum.inr tgt) C
          have hadj' : (blowup G v₀ m).Adj (Sum.inl ⟨u, hu⟩) (Sum.inr tgt) := by
            show G.Adj u v₀; rwa [← hv]
          refine ⟨C', Step.move hadj' h2', ?_⟩
          intro w
          by_cases hw : w = v₀
          · subst hw
            have huv : u ≠ v := hadj.ne
            have hu_ne : w ≠ u := fun h => hu h.symm
            rw [show fire u v (blowupProj w C) w = blowupProj w C w + 1 by
                  rw [fire, if_neg hu_ne, if_pos hv.symm]]
            simp only [blowupProj, ↓reduceDIte]
            by_cases hodd : ∃ j : Fin m, C (Sum.inr j) % 2 = 1
            · have htgt : C (Sum.inr tgt) % 2 = 1 := by
                simp only [tgt, dif_pos hodd]; exact hodd.choose_spec
              have hpf_eq : ∑ j : Fin m, C' (Sum.inr j) / 2 = (∑ j : Fin m, C (Sum.inr j) / 2) + 1 := by
                have : ∑ j : Fin m, C' (Sum.inr j) / 2 =
                    ∑ j : Fin m, (C (Sum.inr j) / 2 + if j = tgt then 1 else 0) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp [C', fire]
                  by_cases hjt : j = tgt
                  · subst hjt; simp; omega
                  · simp [hjt]
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
                exact this
              have hof_eq : (∑ j : Fin m, C' (Sum.inr j) % 2) + 1 = ∑ j : Fin m, C (Sum.inr j) % 2 := by
                have : ∑ j : Fin m, (C' (Sum.inr j) % 2 + if j = tgt then 1 else 0) =
                    ∑ j : Fin m, C (Sum.inr j) % 2 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp [C', fire]
                  by_cases hjt : j = tgt
                  · subst hjt; simp; omega
                  · simp [hjt]
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
                exact this
              have hsum_pos : 1 ≤ ∑ j : Fin m, C (Sum.inr j) % 2 := by
                have hle : (fun j : Fin m => C (Sum.inr j) % 2) tgt ≤
                    ∑ j : Fin m, (fun j : Fin m => C (Sum.inr j) % 2) j :=
                  Finset.single_le_sum (f := fun j : Fin m => C (Sum.inr j) % 2)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ tgt)
                dsimp only at hle
                omega
              rw [hpf_eq]; omega
            · push_neg at hodd
              have hof0 : ∑ j : Fin m, C (Sum.inr j) % 2 = 0 :=
                Finset.sum_eq_zero fun j _ => by have := hodd j; omega
              have hpf_eq : ∑ j : Fin m, C' (Sum.inr j) / 2 = ∑ j : Fin m, C (Sum.inr j) / 2 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp [C', fire]
                by_cases hjt : j = tgt
                · subst hjt; simp; have := hodd tgt; omega
                · simp [hjt]
              have hof_eq : ∑ j : Fin m, C' (Sum.inr j) % 2 = 1 := by
                have : ∑ j : Fin m, C' (Sum.inr j) % 2 =
                    ∑ j : Fin m, (if j = tgt then 1 else 0) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp [C', fire]
                  by_cases hjt : j = tgt
                  · subst hjt; simp; have := hodd tgt; omega
                  · simp [hjt]; have := hodd j; omega
                simp [this]
              rw [hpf_eq, hof_eq, hof0]; omega
          · by_cases hwu : w = u
            · subst hwu; simp [fire, blowupProj, C', hu]
            · by_cases hwv : w = v
              · exact absurd (hwv.trans hv) hw
              · simp [fire, blowupProj, C', hw, hwu, hwv]
        · -- Both u, v outside the clique
          have h2' : 2 ≤ C (Sum.inl ⟨u, hu⟩) := by simp [blowupProj, hu] at h2; exact h2
          let C' := fire (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) C
          have hadj' : (blowup G v₀ m).Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) := hadj
          refine ⟨C', Step.move hadj' h2', ?_⟩
          intro w
          by_cases hw : w = v₀
          · subst hw
            have h1' : w ≠ u := fun h => hu h.symm
            have h2'' : w ≠ v := fun h => hv h.symm
            simp [fire, blowupProj, C', h1', h2'']
          · by_cases hwu : w = u
            · subst hwu; simp [fire, blowupProj, C', hu]
            · by_cases hwv : w = v
              · subst hwv; simp [fire, blowupProj, C', hv, hadj.ne.symm]
              · simp [fire, blowupProj, C', hw, hwu, hwv]
  -- Lift a single step with monotone slack, then induct on `Moves`
  have hstep_mono : ∀ {D1 D2 : Config V} {C : Config ({v : V // v ≠ v₀} ⊕ Fin m)},
      leCfg D1 (blowupProj v₀ C) → Step G D1 D2 →
      ∃ C' : Config ({v : V // v ≠ v₀} ⊕ Fin m),
        Moves (blowup G v₀ m) C C' ∧ leCfg D2 (blowupProj v₀ C') := by
    intro D1 D2 C hle hs
    cases hs with
    | @move u v hadj _ h2 =>
      have h2' : 2 ≤ blowupProj v₀ C u := le_trans h2 (hle u)
      obtain ⟨C', hs', hle'⟩ := hstep_sim (Step.move hadj h2')
      refine ⟨C', Moves.step hs' (Moves.refl _), fun w => ?_⟩
      have h1 := hle w
      have h2w := hle' w
      have hfeq : fire u v (blowupProj v₀ C) w =
          if w = u then blowupProj v₀ C w - 2 else if w = v then blowupProj v₀ C w + 1 else blowupProj v₀ C w := rfl
      rw [hfeq] at h2w
      dsimp [fire]
      by_cases hwu : w = u
      · rw [if_pos hwu] at h2w ⊢; omega
      · by_cases hwv : w = v
        · rw [if_neg hwu, if_pos hwv] at h2w ⊢; omega
        · rw [if_neg hwu, if_neg hwv] at h2w ⊢; omega
  have haux : ∀ {D1 D2 : Config V} {C : Config ({v : V // v ≠ v₀} ⊕ Fin m)},
      Moves G D1 D2 → leCfg D1 (blowupProj v₀ C) →
      ∃ C' : Config ({v : V // v ≠ v₀} ⊕ Fin m),
        Moves (blowup G v₀ m) C C' ∧ leCfg D2 (blowupProj v₀ C') := by
    intro D1 D2 C hm
    induction hm generalizing C with
    | refl _ => intro hle; exact ⟨C, Moves.refl C, hle⟩
    | step s _ ih =>
      intro hle
      obtain ⟨C1, hm1, hle1⟩ := hstep_mono hle s
      obtain ⟨C2, hm2, hle2⟩ := ih hle1
      exact ⟨C2, moves_trans hm1 hm2, hle2⟩
  exact haux hmov (leCfg_refl _)

theorem blowupProj_delivers_nonclique (G : SimpleGraph V) (v₀ : V) {m : ℕ} (hm : 1 ≤ m)
    {r : V} (hr : r ≠ v₀) {t : ℕ} {C : Config ({v : V // v ≠ v₀} ⊕ Fin m)}
    (hd : Delivers G r t (blowupProj v₀ C)) :
    Delivers (blowup G v₀ m) (Sum.inl ⟨r, hr⟩) t C := by
  obtain ⟨D, hmov, hrt⟩ := hd
  obtain ⟨C', hm', hle⟩ := blowupProj_sim_moves G v₀ hm hmov
  refine ⟨C', hm', ?_⟩
  have := hle r
  simp [blowupProj, hr] at this
  omega

/-- Class-0 preservation under clique blowup (Theorem 3(b), non-clique roots). -/
theorem blowup_solvesPrice_nonclique (G : SimpleGraph V) (v₀ : V) {m : ℕ} (hm : 1 ≤ m)
    {r : V} (hr : r ≠ v₀)
    (hp : SolvesPrice G r (Fintype.card V)) :
    SolvesPrice (blowup G v₀ m) (Sum.inl ⟨r, hr⟩) (Fintype.card V + m - 1) := by
  intro C hC
  apply blowupProj_delivers_nonclique G v₀ hm hr
  apply hp
  have := blowupProj_mass_loss v₀ hm C
  omega

/-- Odd-`t`-PP lifting for `t ≥ 3` under clique blowup (Theorem 3(b), non-clique roots). -/
theorem blowup_oddTPP_nonclique (G : SimpleGraph V) (v₀ : V) {m : ℕ} (hm : 1 ≤ m)
    {r : V} (hr : r ≠ v₀) {t : ℕ} (ht : 3 ≤ t)
    (hpp : HasOddTPP G r (Fintype.card V) t) :
    HasOddTPP (blowup G v₀ m) (Sum.inl ⟨r, hr⟩) (Fintype.card V + m - 1) t := by
  intro C hC
  apply blowupProj_delivers_nonclique G v₀ hm hr
  apply hpp
  have hloss := blowupProj_oddScore_loss v₀ hm C
  have hlin : t * (Fintype.card V + m - 1) = t * Fintype.card V + t * (m - 1) := by
    have : Fintype.card V + m - 1 = Fintype.card V + (m - 1) := by omega
    rw [this, Nat.mul_add]
  have htm : 2 * (m - 1) ≤ t * (m - 1) := by
    have : 2 ≤ t := by omega
    exact Nat.mul_le_mul_right (m - 1) this
  omega

end CliqueBlowup

/-! ### Part 5: `(S2-PD)` Equivalence, Radius-2 Class-0 & Positive-`α` Singleton Cancellation -/

section S2PDAndDense

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact `(S2-PD)` equivalence:
when `R` contains the root `a`, `|R \ N[a]| ≤ |R| - |P|` iff `|P| - 1 ≤ |R ∩ N(a)|`. -/
theorem s2pd_iff (R N : Finset V) (a : V) (ha : a ∈ R) (haN : a ∉ N) :
    (R \ insert a N).card + mass_p ≤ R.card ↔ mass_p - 1 ≤ (R ∩ N).card := by
  have hpart : R.card = (R \ insert a N).card + (R ∩ insert a N).card :=
    (Finset.card_sdiff_add_card_inter R (insert a N)).symm
  have hhead : (R ∩ insert a N).card = 1 + (R ∩ N).card := by
    have : R ∩ insert a N = insert a (R ∩ N) := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hvR, rfl | hvN⟩
        · left; rfl
        · right; exact ⟨hvR, hvN⟩
      · rintro (rfl | ⟨hvR, hvN⟩)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hvR, Or.inr hvN⟩
    rw [this, Finset.card_insert_of_notMem (fun h => haN (Finset.mem_inter.mp h).2)]
    omega
  omega

/-- Positive-`α` singleton-column cancellation:
every singleton remainder `L ∈ {0, 1}^V` satisfies `α + |supp(L)| - |L| = α`. -/
theorem positive_alpha_singleton_slack (α : ℕ) (L : Config V)
    (hsing : ∀ v : V, L v ≤ 1) :
    α + supportCount L = α + mass L := by
  have heq : supportCount L = mass L :=
    Finset.sum_congr rfl fun v _ => by have := hsing v; split_ifs <;> omega
  rw [heq]

/-- Class-0 criterion for connected radius-2 graphs with `≥ 3` common gate neighbors per far vertex:
if every far vertex with `C x ≥ 2` has `C x ≤ 3` and owns 3 pairwise-disjoint empty gates in `N(a)`,
then `mass C ≤ |V| - 1`. -/
theorem radius2_dense_class0_bound (a : V) (N D2 : Finset V)
    (hdisj1 : a ∉ N) (hdisj2 : a ∉ D2) (hdisj3 : Disjoint N D2)
    (hcov : ∀ v : V, v = a ∨ v ∈ N ∨ v ∈ D2)
    (gates : V → Finset V)
    (hgates_sub : ∀ x ∈ D2, gates x ⊆ N)
    (hgates_card : ∀ x ∈ D2, 3 ≤ (gates x).card)
    (C : Config V)
    (hC_root : C a = 0)
    (hC_N : ∀ v ∈ N, C v ≤ 1)
    (hC_D2 : ∀ x ∈ D2, C x ≤ 3)
    (hC_empty : ∀ x ∈ D2, 2 ≤ C x → ∀ w ∈ gates x, C w = 0)
    (hC_disj : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → 2 ≤ C x → 2 ≤ C y → Disjoint (gates x) (gates y)) :
    mass C + 1 ≤ Fintype.card V := by
  let S := D2.filter (fun x => 2 ≤ C x)
  let G_used := S.biUnion gates
  have hG_sub_N : G_used ⊆ N := by
    intro w hw
    obtain ⟨x, hxS, hwx⟩ := Finset.mem_biUnion.mp hw
    exact hgates_sub x (Finset.mem_filter.mp hxS).1 hwx
  have hG_card : 3 * S.card ≤ G_used.card := by
    have hpair : (S : Set V).PairwiseDisjoint gates := by
      intro x hx y hy hxy
      exact hC_disj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    rw [Finset.card_biUnion hpair]
    calc 3 * S.card = ∑ _x ∈ S, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ S, (gates x).card := Finset.sum_le_sum fun x hx =>
          hgates_card x (Finset.mem_filter.mp hx).1
  have hsum_split : mass C = (∑ x ∈ S, C x) + (∑ v ∈ Finset.univ \ S, C v) := by
    have h := (Finset.sum_sdiff (f := C) (Finset.subset_univ S)).symm
    change mass C = ∑ v ∈ Finset.univ \ S, C v + ∑ x ∈ S, C x at h
    omega
  have hsum_S : ∑ x ∈ S, C x ≤ 3 * S.card := by
    calc ∑ x ∈ S, C x ≤ ∑ _x ∈ S, 3 := Finset.sum_le_sum fun x hx =>
          hC_D2 x (Finset.mem_filter.mp hx).1
      _ = 3 * S.card := by simp [Nat.mul_comm]
  have hsum_rest : ∑ v ∈ Finset.univ \ S, C v ≤ (Finset.univ \ (S ∪ G_used ∪ {a})).card := by
    have hzero : ∀ v ∈ G_used ∪ {a}, C v = 0 := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvG | hva
      · obtain ⟨x, hxS, hvx⟩ := Finset.mem_biUnion.mp hvG
        exact hC_empty x (Finset.mem_filter.mp hxS).1 (Finset.mem_filter.mp hxS).2 v hvx
      · rw [Finset.mem_singleton.mp hva]; exact hC_root
    have hsub_le : ∀ v ∈ Finset.univ \ (S ∪ G_used ∪ {a}), C v ≤ 1 := by
      intro v hv
      have hnotS : v ∉ S := fun h => (Finset.mem_sdiff.mp hv).2 (by simp [h])
      rcases hcov v with rfl | hvN | hvD
      · exact absurd (by simp) (Finset.mem_sdiff.mp hv).2
      · exact hC_N v hvN
      · by_contra hgt; push_neg at hgt
        exact hnotS (Finset.mem_filter.mpr ⟨hvD, by omega⟩)
    calc ∑ v ∈ Finset.univ \ S, C v
        = ∑ v ∈ Finset.univ \ (S ∪ G_used ∪ {a}), C v := by
          refine (Finset.sum_subset ?_ ?_).symm
          · intro v hv
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hv).2 (by simp [h])⟩
          · intro v hv1 hv2
            have hv_notS := (Finset.mem_sdiff.mp hv1).2
            have hv_in : v ∈ G_used ∪ {a} := by
              by_contra h
              apply hv2
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [Finset.mem_union]
              rintro ((h1 | h2) | h3)
              · exact hv_notS h1
              · exact h (Finset.mem_union_left _ h2)
              · exact h (Finset.mem_union_right _ h3)
            exact hzero v hv_in
      _ ≤ ∑ _v ∈ Finset.univ \ (S ∪ G_used ∪ {a}), 1 := Finset.sum_le_sum hsub_le
      _ = (Finset.univ \ (S ∪ G_used ∪ {a})).card := by simp
  have hSG_disj : Disjoint S G_used :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right hG_sub_N hdisj3.symm)
  have ha_not : a ∉ S ∪ G_used := by
    intro h
    rcases Finset.mem_union.mp h with hS | hG
    · exact hdisj2 (Finset.mem_filter.mp hS).1
    · exact hdisj1 (hG_sub_N hG)
  have hcard_union : (S ∪ G_used ∪ {a}).card = S.card + G_used.card + 1 := by
    rw [Finset.card_union_of_disjoint (by
      exact Finset.disjoint_singleton_right.mpr ha_not)]
    rw [Finset.card_union_of_disjoint hSG_disj, Finset.card_singleton]
  have hcard_rest : (Finset.univ \ (S ∪ G_used ∪ {a})).card + (S ∪ G_used ∪ {a}).card =
      Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ G_used ∪ {a}))
  omega

end S2PDAndDense

end PaperS
