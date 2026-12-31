import PebblingCore

/-! Exact six-aggregate characterization of simultaneous reserve feasibility on
any complete bipartite graph `K_{a,b}` with both parts nonempty, plus the
one-root reachability corollary. -/

namespace PaperY2.CompleteBipartiteExact

open PaperY2

/-- Positive pair reserve contributed by the signed initial surplus `C - D`. -/
def sitePairs (C D : ℕ) : ℕ := if D ≤ C then (C - D) / 2 else 0

/-- Initial deficit in a signed site balance `C - D`. -/
def siteDeficit (C D : ℕ) : ℕ := if C < D then D - C else 0

/-- Odd surplus credit (`0` or `1`) in a signed site balance `C - D`. -/
def siteOdd (C D : ℕ) : ℕ := if D ≤ C then (C - D) % 2 else 0

def shiftStock {ι : Type*} (C D : ι → ℕ) (i : ι) : ℕ :=
  if D i ≤ C i then C i - D i else 0

def totalPairs {ι : Type*} [Fintype ι] (C D : ι → ℕ) : ℕ := ∑ i, sitePairs (C i) (D i)
def totalDeficit {ι : Type*} [Fintype ι] (C D : ι → ℕ) : ℕ := ∑ i, siteDeficit (C i) (D i)
def totalOdd {ι : Type*} [Fintype ι] (C D : ι → ℕ) : ℕ := ∑ i, siteOdd (C i) (D i)

/-- Signed cross-bank slack `P_A - N_B`. -/
def slackA (pA nB : ℕ) : ℤ := (pA : ℤ) - nB

/-- Signed cross-bank slack `P_B - N_A`. -/
def slackB (pB nA : ℕ) : ℤ := (pB : ℤ) - nA

/-- One coordinate's signed initial profile and parity constraints. -/
def ProfileOK (p n o : ℕ) : Prop := o ≤ 1 ∧ (n = 0 ∨ (p = 0 ∧ o = 0))

/-- Reduced crossing-count feasibility after mandatory repairs are paid. -/
def CountFeasible (pA nA oA pB nB oB : ℕ) : Prop :=
  ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧
    i - j ≤ slackA pA nB ∧
    2 * i - j ≤ 2 * slackA pA nB + (oA : ℤ) ∧
    j - i ≤ slackB pB nA ∧
    2 * j - i ≤ 2 * slackB pB nA + (oB : ℤ)

/-- The three-case six-aggregate criterion. -/
def AggregateCriterion (pA nA oA pB nB oB : ℕ) : Prop :=
  (0 ≤ slackA pA nB ∧ 0 ≤ slackB pB nA) ∨
  (slackA pA nB < 0 ∧
    slackB pB nA ≥ -slackA pA nB + max (-slackA pA nB - (oA : ℤ)) 0) ∨
  (slackB pB nA < 0 ∧
    slackA pA nB ≥ -slackB pB nA + max (-slackB pB nA - (oB : ℤ)) 0)

theorem countFeasible_of_criterion {pA nA oA pB nB oB : ℕ}
    (h : AggregateCriterion pA nA oA pB nB oB) :
    CountFeasible pA nA oA pB nB oB := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ⟨0, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · let d : ℤ := -slackA pA nB
    let t : ℤ := d + max (d - (oA : ℤ)) 0
    refine ⟨0, t, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [t, d]; omega
    · dsimp [t, d]; omega
    · dsimp [t, d]; omega
    · dsimp [t, d] at hb ⊢; omega
    · dsimp [t, d] at hb ⊢; omega
  · let d : ℤ := -slackB pB nA
    let t : ℤ := d + max (d - (oB : ℤ)) 0
    refine ⟨t, 0, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · dsimp [t, d]; omega
    · dsimp [t, d] at ha ⊢; omega
    · dsimp [t, d] at ha ⊢; omega
    · dsimp [t, d]; omega
    · dsimp [t, d]; omega

theorem criterion_of_countFeasible {pA nA oA pB nB oB : ℕ}
    (h : CountFeasible pA nA oA pB nB oB) :
    AggregateCriterion pA nA oA pB nB oB := by
  rcases h with ⟨i, j, hi, hj, h1, h2, h3, h4⟩
  by_cases ha : 0 ≤ slackA pA nB
  · by_cases hb : 0 ≤ slackB pB nA
    · exact Or.inl ⟨ha, hb⟩
    · right; right; exact ⟨by omega, by omega⟩
  · by_cases hb : 0 ≤ slackB pB nA
    · right; left; exact ⟨by omega, by omega⟩
    · exfalso; omega

theorem countFeasible_iff_aggregateCriterion {pA nA oA pB nB oB : ℕ} :
    CountFeasible pA nA oA pB nB oB ↔ AggregateCriterion pA nA oA pB nB oB :=
  ⟨criterion_of_countFeasible, countFeasible_of_criterion⟩

theorem local_pair_bounds {p n o inc out : ℕ}
    (ho : o ≤ 1) (hdisj : n = 0 ∨ (p = 0 ∧ o = 0))
    (hbal : n + 2 * out ≤ 2 * p + o + inc) :
    out + n ≤ p + inc ∧ 2 * out + n ≤ 2 * p + o + inc := by
  constructor
  · rcases hdisj with rfl | ⟨rfl, rfl⟩ <;> omega
  · omega

theorem local_deficit_paid {p n o inc out : ℕ}
    (hdisj : n = 0 ∨ (p = 0 ∧ o = 0))
    (hbal : n + 2 * out ≤ 2 * p + o + inc) : n ≤ inc := by
  rcases hdisj with rfl | ⟨rfl, rfl⟩ <;> omega

theorem site_balance_profile {C D inc out : ℕ}
    (hbal : (C : ℤ) + inc ≥ 2 * out + D) :
    ProfileOK (sitePairs C D) (siteDeficit C D) (siteOdd C D) ∧
      out + siteDeficit C D ≤ sitePairs C D + inc ∧
      2 * out + siteDeficit C D ≤ 2 * sitePairs C D + siteOdd C D + inc := by
  by_cases hCD : D ≤ C
  · refine ⟨⟨?_, Or.inl ?_⟩, ?_, ?_⟩ <;> simp [sitePairs, siteDeficit, siteOdd, hCD] <;> omega
  · have hDC : C < D := by omega
    refine ⟨⟨?_, Or.inr ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> simp [sitePairs, siteDeficit, siteOdd, hCD, hDC] <;> omega

theorem balance_implies_countFeasible {A B : Type*} [Fintype A] [Fintype B]
    (x : A → B → ℕ) (y : B → A → ℕ)
    (pA nA oA : A → ℕ) (pB nB oB : B → ℕ)
    (hprofA : ∀ a, ProfileOK (pA a) (nA a) (oA a))
    (hprofB : ∀ b, ProfileOK (pB b) (nB b) (oB b))
    (hbalA : ∀ a, nA a + 2 * (∑ b, x a b) ≤ 2 * pA a + oA a + ∑ b, y b a)
    (hbalB : ∀ b, nB b + 2 * (∑ a, y b a) ≤ 2 * pB b + oB b + ∑ a, x a b) :
    CountFeasible (∑ a, pA a) (∑ a, nA a) (∑ a, oA a)
      (∑ b, pB b) (∑ b, nB b) (∑ b, oB b) := by
  let X := ∑ a : A, ∑ b : B, x a b
  let Y := ∑ b : B, ∑ a : A, y b a
  let PA := ∑ a, pA a; let NA := ∑ a, nA a; let OA := ∑ a, oA a
  let PB := ∑ b, pB b; let NB := ∑ b, nB b; let OB := ∑ b, oB b
  have hA1 : X + NA ≤ PA + Y := by
    dsimp [X, NA, PA, Y]
    rw [← Finset.sum_add_distrib]
    calc
      ∑ a, ((∑ b, x a b) + nA a) ≤ ∑ a, (pA a + ∑ b, y b a) :=
        Finset.sum_le_sum fun a _ => (local_pair_bounds (hprofA a).1 (hprofA a).2 (hbalA a)).1
      _ = (∑ a, pA a) + ∑ b, ∑ a, y b a := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hA2 : 2 * X + NA ≤ 2 * PA + OA + Y := by
    dsimp [X, NA, PA, OA, Y]
    calc
      2 * (∑ a, ∑ b, x a b) + ∑ a, nA a = ∑ a, (2 * (∑ b, x a b) + nA a) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ a, (2 * pA a + oA a + ∑ b, y b a) :=
        Finset.sum_le_sum fun a _ => (local_pair_bounds (hprofA a).1 (hprofA a).2 (hbalA a)).2
      _ = 2 * (∑ a, pA a) + ∑ a, oA a + ∑ b, ∑ a, y b a := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm]
  have hB1 : Y + NB ≤ PB + X := by
    dsimp [X, NB, PB, Y]
    rw [← Finset.sum_add_distrib]
    calc
      ∑ b, ((∑ a, y b a) + nB b) ≤ ∑ b, (pB b + ∑ a, x a b) :=
        Finset.sum_le_sum fun b _ => (local_pair_bounds (hprofB b).1 (hprofB b).2 (hbalB b)).1
      _ = (∑ b, pB b) + ∑ a, ∑ b, x a b := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hB2 : 2 * Y + NB ≤ 2 * PB + OB + X := by
    dsimp [X, NB, PB, OB, Y]
    calc
      2 * (∑ b, ∑ a, y b a) + ∑ b, nB b = ∑ b, (2 * (∑ a, y b a) + nB b) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ b, (2 * pB b + oB b + ∑ a, x a b) :=
        Finset.sum_le_sum fun b _ => (local_pair_bounds (hprofB b).1 (hprofB b).2 (hbalB b)).2
      _ = 2 * (∑ b, pB b) + ∑ b, oB b + ∑ a, ∑ b, x a b := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm]
  have hX : NB ≤ X := by
    dsimp [NB, X]
    calc
      ∑ b, nB b ≤ ∑ b, ∑ a, x a b :=
        Finset.sum_le_sum fun b _ => local_deficit_paid (hprofB b).2 (hbalB b)
      _ = ∑ a, ∑ b, x a b := Finset.sum_comm
  have hY : NA ≤ Y := by
    dsimp [NA, Y]
    calc
      ∑ a, nA a ≤ ∑ a, ∑ b, y b a :=
        Finset.sum_le_sum fun a _ => local_deficit_paid (hprofA a).2 (hbalA a)
      _ = ∑ b, ∑ a, y b a := Finset.sum_comm
  refine ⟨(X : ℤ) - NB, (Y : ℤ) - NA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · change (X : ℤ) - NB - ((Y : ℤ) - NA) ≤ (PA : ℤ) - NB; omega
  · change 2 * ((X : ℤ) - NB) - ((Y : ℤ) - NA) ≤ 2 * ((PA : ℤ) - NB) + OA; omega
  · change (Y : ℤ) - NA - ((X : ℤ) - NB) ≤ (PB : ℤ) - NA; omega
  · change 2 * ((Y : ℤ) - NA) - ((X : ℤ) - NB) ≤ 2 * ((PB : ℤ) - NA) + OB; omega

/-! ### Complete bipartite graph `K_{a,b}` and the six aggregates -/

abbrev V (a b : ℕ) := Sum (Fin a) (Fin b)
abbrev K (a b : ℕ) := completeBipartiteGraph (Fin a) (Fin b)

def totalPairsA {a b : ℕ} (C D : Config (V a b)) : ℕ :=
  ∑ i : Fin a, sitePairs (C (Sum.inl i)) (D (Sum.inl i))
def totalDeficitA {a b : ℕ} (C D : Config (V a b)) : ℕ :=
  ∑ i : Fin a, siteDeficit (C (Sum.inl i)) (D (Sum.inl i))
def totalOddA {a b : ℕ} (C D : Config (V a b)) : ℕ :=
  ∑ i : Fin a, siteOdd (C (Sum.inl i)) (D (Sum.inl i))
def totalPairsB {a b : ℕ} (C D : Config (V a b)) : ℕ :=
  ∑ j : Fin b, sitePairs (C (Sum.inr j)) (D (Sum.inr j))
def totalDeficitB {a b : ℕ} (C D : Config (V a b)) : ℕ :=
  ∑ j : Fin b, siteDeficit (C (Sum.inr j)) (D (Sum.inr j))
def totalOddB {a b : ℕ} (C D : Config (V a b)) : ℕ :=
  ∑ j : Fin b, siteOdd (C (Sum.inr j)) (D (Sum.inr j))

/-- Necessity: any legal sequence on `K_{a,b}` meeting reserve `D` satisfies
the six-aggregate criterion. -/
theorem selected_steps_imply_aggregateCriterion {a b : ℕ}
    (C D : Config (V a b))
    (h : Covers (K a b) C D) :
    AggregateCriterion
      (totalPairsA C D) (totalDeficitA C D) (totalOddA C D)
      (totalPairsB C D) (totalDeficitB C D) (totalOddB C D) := by
  obtain ⟨f, hedge, hbal⟩ := (steps_iff_edgeSupported_integerBalance (K a b) C D).mp h
  let x : Fin a → Fin b → ℕ := fun i j => f (Sum.inl i) (Sum.inr j)
  let y : Fin b → Fin a → ℕ := fun j i => f (Sum.inr j) (Sum.inl i)
  have hAA : ∀ i k : Fin a, f (Sum.inl i) (Sum.inl k) = 0 := fun i k => by
    by_contra hn
    have := hedge _ _ (Nat.pos_of_ne_zero hn)
    simp [K, completeBipartiteGraph] at this
  have hBB : ∀ j l : Fin b, f (Sum.inr j) (Sum.inr l) = 0 := fun j l => by
    by_contra hn
    have := hedge _ _ (Nat.pos_of_ne_zero hn)
    simp [K, completeBipartiteGraph] at this
  have hOutA : ∀ i, outgoing f (Sum.inl i) = ∑ j, x i j := fun i => by
    unfold outgoing x; rw [Fintype.sum_sum_type]; simp [hAA]
  have hInA : ∀ i, incoming f (Sum.inl i) = ∑ j, y j i := fun i => by
    unfold incoming y; rw [Fintype.sum_sum_type]; simp [hAA]
  have hOutB : ∀ j, outgoing f (Sum.inr j) = ∑ i, y j i := fun j => by
    unfold outgoing y; rw [Fintype.sum_sum_type]; simp [hBB]
  have hInB : ∀ j, incoming f (Sum.inr j) = ∑ i, x i j := fun j => by
    unfold incoming x; rw [Fintype.sum_sum_type]; simp [hBB]
  apply countFeasible_iff_aggregateCriterion.mp
  apply balance_implies_countFeasible x y
    (fun i => sitePairs (C (Sum.inl i)) (D (Sum.inl i)))
    (fun i => siteDeficit (C (Sum.inl i)) (D (Sum.inl i)))
    (fun i => siteOdd (C (Sum.inl i)) (D (Sum.inl i)))
    (fun j => sitePairs (C (Sum.inr j)) (D (Sum.inr j)))
    (fun j => siteDeficit (C (Sum.inr j)) (D (Sum.inr j)))
    (fun j => siteOdd (C (Sum.inr j)) (D (Sum.inr j)))
  · intro i; exact (site_balance_profile (C := C (Sum.inl i)) (D := D (Sum.inl i))
      (inc := incoming f (Sum.inl i)) (out := outgoing f (Sum.inl i))
      (by have := hbal (Sum.inl i); omega)).1
  · intro j; exact (site_balance_profile (C := C (Sum.inr j)) (D := D (Sum.inr j))
      (inc := incoming f (Sum.inr j)) (out := outgoing f (Sum.inr j))
      (by have := hbal (Sum.inr j); omega)).1
  · intro i
    have hloc := (site_balance_profile (C := C (Sum.inl i)) (D := D (Sum.inl i))
      (inc := incoming f (Sum.inl i)) (out := outgoing f (Sum.inl i))
      (by have := hbal (Sum.inl i); omega)).2.2
    rw [hOutA i, hInA i] at hloc; omega
  · intro j
    have hloc := (site_balance_profile (C := C (Sum.inr j)) (D := D (Sum.inr j))
      (inc := incoming f (Sum.inr j)) (out := outgoing f (Sum.inr j))
      (by have := hbal (Sum.inr j); omega)).2.2
    rw [hOutB j, hInB j] at hloc; omega

/-! ### Constructive shared-bank sufficiency -/

private theorem shift_decomp {ι : Type*} (C D : ι → ℕ) (i : ι) :
    C i + siteDeficit (C i) (D i) = D i + shiftStock C D i := by
  by_cases h : D i ≤ C i
  · simp [siteDeficit, shiftStock, h]
  · have hlt : C i < D i := by omega
    simp [siteDeficit, shiftStock, h, hlt]; omega

private theorem odd_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] (C D : ι → ℕ) :
    totalOdd C D = (Finset.univ.filter fun i : ι => siteOdd (C i) (D i) = 1).card := by
  unfold totalOdd
  calc
    ∑ i, siteOdd (C i) (D i) = ∑ i, if siteOdd (C i) (D i) = 1 then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h : D i ≤ C i
        · have hmod : (C i - D i) % 2 = 0 ∨ (C i - D i) % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · simp [siteOdd, h, h0]
          · simp [siteOdd, h, h1]
        · simp [siteOdd, h]
    _ = (Finset.univ.filter fun i => siteOdd (C i) (D i) = 1).card := by simp

/-- On one nonempty finite bank, an arrival budget `F` satisfying the exact
odd-credit pair bound can be distributed to sites and turned into outgoing pair
counts while paying every initial site deficit first. -/
theorem side_supply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C D : ι → ℕ) (hne : Nonempty ι) (F outputs : ℕ)
    (hcap : outputs ≤ totalPairs C D + min F (totalOdd C D) + (F - totalOdd C D) / 2) :
    ∃ extra send : ι → ℕ,
      (∑ i, extra i) = F ∧
      (∑ i, send i) = outputs ∧
      ∀ i, D i + 2 * send i ≤ C i + siteDeficit (C i) (D i) + extra i := by
  let S := shiftStock C D
  let O := Finset.univ.filter fun i : ι => siteOdd (C i) (D i) = 1
  have hOcard : O.card = totalOdd C D := (odd_eq_card C D).symm
  have hSodd : ∀ i, S i % 2 = siteOdd (C i) (D i) := fun i => by
    by_cases h : D i ≤ C i <;> simp [S, shiftStock, siteOdd, h]
  have hSpair : ∀ i, S i / 2 = sitePairs (C i) (D i) := fun i => by
    by_cases h : D i ≤ C i <;> simp [S, shiftStock, sitePairs, h]
  have hex_extra : ∃ extra : ι → ℕ,
      (∑ i, extra i) = F ∧ outputs ≤ ∑ i, (S i + extra i) / 2 := by
    by_cases hFO : F ≤ O.card
    · obtain ⟨T, hTO, hTcard⟩ := Finset.exists_subset_card_eq hFO
      let extra : ι → ℕ := fun i => if i ∈ T then 1 else 0
      refine ⟨extra, by simp [extra, hTcard], ?_⟩
      have hterm : ∀ i, (S i + extra i) / 2 = S i / 2 + extra i := fun i => by
        by_cases hi : i ∈ T
        · have hodd : S i % 2 = 1 := by
            rw [hSodd i]; exact (Finset.mem_filter.mp (hTO hi)).2
          simp [extra, hi]; omega
        · simp [extra, hi]
      have hsum : (∑ i, (S i + extra i) / 2) = totalPairs C D + F := by
        calc
          ∑ i, (S i + extra i) / 2 = ∑ i, (S i / 2 + extra i) :=
            Finset.sum_congr rfl fun i _ => hterm i
          _ = (∑ i, sitePairs (C i) (D i)) + ∑ i, extra i := by
            rw [Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ => hSpair i
          _ = totalPairs C D + F := by simp [totalPairs, extra, hTcard]
      rw [hsum]
      have hmin : min F (totalOdd C D) = F := Nat.min_eq_left (by omega)
      have hsub : F - totalOdd C D = 0 := by omega
      omega
    · have hOF : O.card < F := Nat.lt_of_not_ge hFO
      let i0 : ι := Classical.choice hne
      let rem := F - O.card
      let extra : ι → ℕ := fun i => (if i ∈ O then 1 else 0) + if i = i0 then rem else 0
      have hextra : (∑ i, extra i) = F := by
        dsimp [extra]; rw [Finset.sum_add_distrib]; simp [rem]; omega
      have hterm : ∀ i, S i / 2 + (if i ∈ O then 1 else 0) +
          (if i = i0 then rem / 2 else 0) ≤ (S i + extra i) / 2 := fun i => by
        by_cases hiO : i ∈ O
        · have hodd : S i % 2 = 1 := by
            rw [hSodd i]; exact (Finset.mem_filter.mp hiO).2
          by_cases hi0 : i = i0
          · subst hi0; simp only [extra, hiO, ite_true]; omega
          · simp only [extra, hiO, hi0, ite_true, ite_false]; omega
        · by_cases hi0 : i = i0
          · subst hi0; simp only [extra, hiO, ite_true, ite_false]; omega
          · simp only [extra, hiO, hi0, ite_false]; omega
      have hsum : totalPairs C D + O.card + rem / 2 ≤ ∑ i, (S i + extra i) / 2 := by
        calc
          totalPairs C D + O.card + rem / 2 =
              ∑ i, (S i / 2 + (if i ∈ O then 1 else 0) + (if i = i0 then rem / 2 else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            have h1 : (∑ i, S i / 2) = totalPairs C D :=
              Finset.sum_congr rfl fun i _ => hSpair i
            simp [h1]
          _ ≤ ∑ i, (S i + extra i) / 2 := Finset.sum_le_sum fun i _ => hterm i
      refine ⟨extra, hextra, ?_⟩
      have hmin : min F (totalOdd C D) = totalOdd C D := Nat.min_eq_right (by omega)
      omega
  obtain ⟨extra, hextra, hsumcap⟩ := hex_extra
  obtain ⟨send, hsendcap, _, hsendsum⟩ :=
    exists_bounded_allocation_on Finset.univ (fun i => (S i + extra i) / 2) outputs hsumcap
  refine ⟨extra, send, hextra, by simpa using hsendsum, ?_⟩
  intro i
  have hs := hsendcap i (Finset.mem_univ i)
  have hd := shift_decomp C D i
  dsimp [S] at hs
  omega

private theorem site_pair_capacity (C D k : ℕ) (hk : k ≤ sitePairs C D) :
    D + 2 * k ≤ C + siteDeficit C D := by
  by_cases h : D ≤ C
  · simp [sitePairs, siteDeficit, h] at hk ⊢; omega
  · have hlt : C < D := by omega
    simp [sitePairs, siteDeficit, h, hlt] at hk ⊢; omega

theorem steps_of_A_bank {a b : ℕ} (C D : Config (V a b))
    (hA : 0 < a) (_hB : 0 < b) (F : ℕ)
    (hBbudget : totalDeficitA C D + F ≤ totalPairsB C D)
    (hAcap : totalDeficitB C D ≤ totalPairsA C D + min F (totalOddA C D) +
      (F - totalOddA C D) / 2) :
    Covers (K a b) C D := by
  let CA : Fin a → ℕ := fun i => C (Sum.inl i)
  let DA : Fin a → ℕ := fun i => D (Sum.inl i)
  let CB : Fin b → ℕ := fun j => C (Sum.inr j)
  let DB : Fin b → ℕ := fun j => D (Sum.inr j)
  obtain ⟨extraA, sendA, hextraA, hsendA, hlocalA⟩ :=
    side_supply CA DA ⟨⟨0, hA⟩⟩ F (totalDeficitB C D)
      (by simpa [CA, DA, totalPairs, totalOdd, totalPairsA, totalOddA] using hAcap)
  obtain ⟨sendB, hsendBcap, _, hsendBsum⟩ :=
    exists_bounded_allocation_on Finset.univ
      (fun j : Fin b => sitePairs (CB j) (DB j))
      (totalDeficitA C D + F)
      (by simpa [CB, DB, totalPairsB] using hBbudget)
  obtain ⟨mAB, hmABrow, hmABcol⟩ := exists_full_transport sendA
    (fun j : Fin b => siteDeficit (CB j) (DB j))
    (by rw [hsendA]; rfl)
  obtain ⟨mBA, hmBArow, hmBAcol⟩ := exists_full_transport sendB
    (fun i : Fin a => siteDeficit (CA i) (DA i) + extraA i)
    (by rw [Finset.sum_add_distrib, hextraA]; simpa [CA, DA, totalDeficitA] using hsendBsum)
  let f : V a b → V a b → ℕ := fun u v =>
    match u, v with
    | Sum.inl i, Sum.inr j => mAB i j
    | Sum.inr j, Sum.inl i => mBA j i
    | _, _ => 0
  apply (steps_iff_edgeSupported_integerBalance (K a b) C D).mpr
  refine ⟨f, ?_, ?_⟩
  · intro u v hp
    cases u <;> cases v <;> simp [f, K, completeBipartiteGraph] at hp ⊢
  · intro v
    cases v with
    | inl i =>
      have hin : incoming f (Sum.inl i) = siteDeficit (CA i) (DA i) + extraA i := by
        unfold incoming f; rw [Fintype.sum_sum_type]; simp [hmBAcol]
      have hout : outgoing f (Sum.inl i) = sendA i := by
        unfold outgoing f; rw [Fintype.sum_sum_type]; simp [hmABrow]
      rw [hin, hout]
      have hnat := hlocalA i
      dsimp [CA, DA] at hnat ⊢; omega
    | inr j =>
      have hin : incoming f (Sum.inr j) = siteDeficit (CB j) (DB j) := by
        unfold incoming f; rw [Fintype.sum_sum_type]; simp [hmABcol]
      have hout : outgoing f (Sum.inr j) = sendB j := by
        unfold outgoing f; rw [Fintype.sum_sum_type]; simp [hmBArow]
      rw [hin, hout]
      have hnat := site_pair_capacity (CB j) (DB j) (sendB j) (hsendBcap j (Finset.mem_univ j))
      dsimp [CB, DB] at hnat ⊢; omega

private theorem swapK_adj {a b : ℕ} (u v : V b a) :
    (K b a).Adj u v ↔
      (K a b).Adj (Equiv.sumComm (Fin b) (Fin a) u) (Equiv.sumComm (Fin b) (Fin a) v) := by
  cases u <;> cases v <;> simp [K, completeBipartiteGraph]

theorem steps_of_nonnegative_or_negativeA {a b : ℕ} (C D : Config (V a b))
    (hA : 0 < a) (hB : 0 < b)
    (hcrit :
      (0 ≤ slackA (totalPairsA C D) (totalDeficitB C D) ∧
       0 ≤ slackB (totalPairsB C D) (totalDeficitA C D)) ∨
      (slackA (totalPairsA C D) (totalDeficitB C D) < 0 ∧
       slackB (totalPairsB C D) (totalDeficitA C D) ≥
         -slackA (totalPairsA C D) (totalDeficitB C D) +
           max (-slackA (totalPairsA C D) (totalDeficitB C D) - (totalOddA C D : ℤ)) 0)) :
    Covers (K a b) C D := by
  rcases hcrit with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact steps_of_A_bank C D hA hB 0 (by unfold slackB at hb; omega) (by unfold slackA at ha; omega)
  · let d := totalDeficitB C D - totalPairsA C D
    let F := d + (d - totalOddA C D)
    apply steps_of_A_bank C D hA hB F
    · unfold slackA slackB at hb; unfold slackA at ha; dsimp [F, d]; omega
    · unfold slackA at ha; dsimp [F, d]; omega

theorem steps_of_nonnegative_or_negativeB {a b : ℕ} (C D : Config (V a b))
    (hA : 0 < a) (hB : 0 < b)
    (hcrit :
      (0 ≤ slackA (totalPairsA C D) (totalDeficitB C D) ∧
       0 ≤ slackB (totalPairsB C D) (totalDeficitA C D)) ∨
      (slackB (totalPairsB C D) (totalDeficitA C D) < 0 ∧
       slackA (totalPairsA C D) (totalDeficitB C D) ≥
         -slackB (totalPairsB C D) (totalDeficitA C D) +
           max (-slackB (totalPairsB C D) (totalDeficitA C D) - (totalOddB C D : ℤ)) 0)) :
    Covers (K a b) C D := by
  let e : V b a ≃ V a b := Equiv.sumComm (Fin b) (Fin a)
  let C' : Config (V b a) := transportConfig e.symm C
  let D' : Config (V b a) := transportConfig e.symm D
  have hpA : totalPairsA C' D' = totalPairsB C D := by simp [C', D', transportConfig, e, totalPairsA, totalPairsB]
  have hnA : totalDeficitA C' D' = totalDeficitB C D := by simp [C', D', transportConfig, e, totalDeficitA, totalDeficitB]
  have hoA : totalOddA C' D' = totalOddB C D := by simp [C', D', transportConfig, e, totalOddA, totalOddB]
  have hpB : totalPairsB C' D' = totalPairsA C D := by simp [C', D', transportConfig, e, totalPairsA, totalPairsB]
  have hnB : totalDeficitB C' D' = totalDeficitA C D := by simp [C', D', transportConfig, e, totalDeficitA, totalDeficitB]
  have hcrit' :
      (0 ≤ slackA (totalPairsA C' D') (totalDeficitB C' D') ∧
       0 ≤ slackB (totalPairsB C' D') (totalDeficitA C' D')) ∨
      (slackA (totalPairsA C' D') (totalDeficitB C' D') < 0 ∧
       slackB (totalPairsB C' D') (totalDeficitA C' D') ≥
         -slackA (totalPairsA C' D') (totalDeficitB C' D') +
           max (-slackA (totalPairsA C' D') (totalDeficitB C' D') - (totalOddA C' D' : ℤ)) 0) := by
    rw [hpA, hnA, hoA, hpB, hnB]
    rcases hcrit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by unfold slackB at h2; unfold slackA; exact h2,
                    by unfold slackA at h1; unfold slackB; exact h1⟩
    · exact Or.inr ⟨by unfold slackB at h1; unfold slackA; exact h1,
                    by unfold slackA slackB at h2 ⊢; exact h2⟩
  obtain ⟨E', hs', hd'⟩ := steps_of_nonnegative_or_negativeA C' D' hB hA hcrit'
  refine ⟨transportConfig e E', ?_, fun v => by simpa [D', transportConfig] using hd' (e.symm v)⟩
  have hs := steps_transport_equiv e (swapK_adj (a := a) (b := b)) hs'
  have hC : transportConfig e C' = C := by funext x; simp [C', transportConfig]
  simpa only [hC] using hs

/-- **Main Theorem (Six-Aggregate Characterization on `K_{a,b}`).**
For any complete bipartite graph `K_{a,b}` with both parts nonempty (`0 < a`,
`0 < b`), initial stock `C`, already-present arrival stock `I`, and target
reserve `D`, simultaneous reserve reachability holds if and only if the six
aggregates computed sitewise from `C + I` and `D` satisfy `AggregateCriterion`. -/
theorem selected_steps_iff_aggregateCriterion {a b : ℕ}
    (C I D : Config (V a b)) (ha : 0 < a) (hb : 0 < b) :
    Covers (K a b) (fun v => C v + I v) D ↔
    AggregateCriterion
      (totalPairsA (fun v => C v + I v) D)
      (totalDeficitA (fun v => C v + I v) D)
      (totalOddA (fun v => C v + I v) D)
      (totalPairsB (fun v => C v + I v) D)
      (totalDeficitB (fun v => C v + I v) D)
      (totalOddB (fun v => C v + I v) D) := by
  constructor
  · exact selected_steps_imply_aggregateCriterion (fun v => C v + I v) D
  · intro h
    rcases h with hpos | hnegA | hnegB
    · exact steps_of_nonnegative_or_negativeA _ D ha hb (Or.inl hpos)
    · exact steps_of_nonnegative_or_negativeA _ D ha hb (Or.inr hnegA)
    · exact steps_of_nonnegative_or_negativeB _ D ha hb (Or.inr hnegB)

end PaperY2.CompleteBipartiteExact
