import BatchRounding
import KneserShells

open scoped BigOperators Classical

namespace PaperJ2.Routing

open PaperJ2.Batching PaperJ2.Shells

private theorem card_sdiff_sub {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    (A \ B).card = A.card - B.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private theorem two_le_choose_of_pos_lt {n r : ℕ} (h1 : 1 ≤ r) (h2 : r < n) :
    2 ≤ Nat.choose n r := by
  have hge : r + 1 ≤ n := h2
  have hm := Nat.choose_le_choose r hge
  rw [Nat.choose_succ_self_right] at hm
  omega

/-- Binomial identity: `C(n, j) * C(j, u) = C(n, n - u) * C(n - u, j - u)`. -/
theorem choose_mul_choose_eq {n j u : ℕ} (huj : u ≤ j) (hjn : j ≤ n) :
    Nat.choose n j * Nat.choose j u = Nat.choose n (n - u) * Nat.choose (n - u) (j - u) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hjn
  have h2 := Nat.choose_mul_factorial_mul_factorial huj
  have h3 := Nat.choose_mul_factorial_mul_factorial (show n - u ≤ n by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show j - u ≤ n - u by omega)
  have hsub1 : n - (n - u) = u := by omega
  have hsub2 : n - u - (j - u) = n - j := by omega
  rw [hsub1] at h3
  rw [hsub2] at h4
  have hpos : 0 < u.factorial * (j - u).factorial * (n - j).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc Nat.choose n j * Nat.choose j u * (u.factorial * (j - u).factorial * (n - j).factorial)
      = Nat.choose n j * (Nat.choose j u * u.factorial * (j - u).factorial) * (n - j).factorial := by ring
    _ = Nat.choose n j * j.factorial * (n - j).factorial := by rw [h2]
    _ = n.factorial := h1
    _ = Nat.choose n (n - u) * (n - u).factorial * u.factorial := h3.symm
    _ = Nat.choose n (n - u) * (Nat.choose (n - u) (j - u) * (j - u).factorial * (n - j).factorial) * u.factorial := by rw [h4]
    _ = Nat.choose n (n - u) * Nat.choose (n - u) (j - u) * (u.factorial * (j - u).factorial * (n - j).factorial) := by ring

theorem low_dest_binom_ge {k s j a : ℕ} (hlow : a * s < j) (hhi : j ≤ (a + 1) * s)
    (hb : a * s < k - j) :
    Nat.choose ((a + 1) * s) s ≤
      Nat.choose j (a * s) * Nat.choose (k + s - j - 1) ((a + 1) * s - j) := by
  set u := a * s
  have h1 : (a + 1) * s = u + s := by ring
  rw [h1]
  have hstep1 : Nat.choose (u + s) (u + s - j) ≤ Nat.choose (k + s - j - 1) (u + s - j) :=
    Nat.choose_le_choose _ (by omega)
  have hsymm : Nat.choose (u + s) (u + s - j) = Nat.choose (u + s) j :=
    Nat.choose_symm (by omega)
  have hmul : Nat.choose (u + s) j * Nat.choose j u = Nat.choose (u + s) s * Nat.choose s (j - u) := by
    have := choose_mul_choose_eq (n := u + s) (j := j) (u := u) (by omega) (by omega)
    have hsub : u + s - u = s := by omega
    rwa [hsub] at this
  have hpos : 1 ≤ Nat.choose s (j - u) := Nat.choose_pos (by omega)
  calc Nat.choose (u + s) s
      ≤ Nat.choose (u + s) s * Nat.choose s (j - u) := Nat.le_mul_of_pos_right _ hpos
    _ = Nat.choose j u * Nat.choose (u + s) j := by rw [← hmul, Nat.mul_comm]
    _ = Nat.choose j u * Nat.choose (u + s) (u + s - j) := by rw [hsymm]
    _ ≤ Nat.choose j u * Nat.choose (k + s - j - 1) (u + s - j) := Nat.mul_le_mul_left _ hstep1

theorem high_dest_binom_ge {k s j a : ℕ} (ha : 1 ≤ a) (hb_lo : (a - 1) * s < k - j)
    (hb_hi : k - j ≤ a * s) (hj_hi : a * s < j) :
    Nat.choose (a * s) s ≤
      Nat.choose (k - j) ((a - 1) * s) * Nat.choose j (a * s - (k - j)) := by
  set u := a * s
  set b := k - j
  have hus : u - s = (a - 1) * s := by
    have : a * s = (a - 1) * s + s := by
      cases a with
      | zero => omega
      | succ n => simp [Nat.succ_mul]
    omega
  have hstep1 : Nat.choose u (u - b) ≤ Nat.choose j (u - b) :=
    Nat.choose_le_choose _ (by omega)
  have hsymm : Nat.choose u (u - b) = Nat.choose u b :=
    Nat.choose_symm (by omega)
  have hmul : Nat.choose u b * Nat.choose b (u - s) = Nat.choose u s * Nat.choose s (b - (u - s)) := by
    have := choose_mul_choose_eq (n := u) (j := b) (u := u - s) (by omega) (by omega)
    have hsub : u - (u - s) = s := by
      have : s ≤ u := by
        calc s = 1 * s := (Nat.one_mul s).symm
          _ ≤ a * s := Nat.mul_le_mul_right s ha
      omega
    rwa [hsub] at this
  have hpos : 1 ≤ Nat.choose s (b - (u - s)) := Nat.choose_pos (by omega)
  rw [← hus]
  calc Nat.choose u s
      ≤ Nat.choose u s * Nat.choose s (b - (u - s)) := Nat.le_mul_of_pos_right _ hpos
    _ = Nat.choose b (u - s) * Nat.choose u b := by rw [← hmul, Nat.mul_comm]
    _ = Nat.choose b (u - s) * Nat.choose u (u - b) := by rw [hsymm]
    _ ≤ Nat.choose b (u - s) * Nat.choose j (u - b) := Nat.mul_le_mul_left _ hstep1

/-! ### Row classification for loose vertices -/

def lowIdx (s j : ℕ) : ℕ := (j - 1) / s
def highIdx (s b : ℕ) : ℕ := (b + s - 1) / s

def isDirect (s j : ℕ) : Prop := 1 ≤ j ∧ j < s
def isLow (s k j a : ℕ) : Prop := 1 ≤ a ∧ a * s < j ∧ j ≤ (a + 1) * s ∧ a * s < k - j
def isHigh (s k j a : ℕ) : Prop := 1 ≤ a ∧ (a - 1) * s < k - j ∧ k - j ≤ a * s ∧ a * s < j

/-- 0-based level index `i = h - 3` for every loose vertex's outside size `j`. -/
def idxOf (s k j : ℕ) : ℕ :=
  if j < s then 0
  else if lowIdx s j < highIdx s (k - j) then 2 * lowIdx s j - 1
  else 2 * highIdx s (k - j) - 2

/-- Common destination choice lower bound `M = C((i/2 + 2)*s, s)` for level `i+1 → i`. -/
def choiceOf (s i : ℕ) : ℕ := Nat.choose ((i / 2 + 2) * s) s

theorem choiceOf_pos {s i : ℕ} (_hs : 1 ≤ s) : 0 < choiceOf s i := by
  apply Nat.choose_pos
  have : 1 ≤ i / 2 + 2 := by omega
  nlinarith

theorem div_bounds_low {s j : ℕ} (hs : 1 ≤ s) (hj : s < j) :
    1 ≤ lowIdx s j ∧ lowIdx s j * s < j ∧ j ≤ (lowIdx s j + 1) * s := by
  unfold lowIdx
  have hq : 1 ≤ (j - 1) / s := by
    have : s ≤ j - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have h1 : ((j - 1) / s) * s ≤ j - 1 := Nat.div_mul_le_self (j - 1) s
  have h2 : j - 1 < ((j - 1) / s + 1) * s := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_add_mod (j - 1) s
    have := Nat.mod_lt (j - 1) (show 0 < s by omega)
    nlinarith
  exact ⟨hq, by omega, by omega⟩

theorem div_bounds_high {s b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) :
    1 ≤ highIdx s b ∧ (highIdx s b - 1) * s < b ∧ b ≤ highIdx s b * s := by
  unfold highIdx
  have hq : 1 ≤ (b + s - 1) / s :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h1 : ((b + s - 1) / s) * s ≤ b + s - 1 := Nat.div_mul_le_self (b + s - 1) s
  have h2 : b + s - 1 < ((b + s - 1) / s + 1) * s := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_add_mod (b + s - 1) s
    have := Nat.mod_lt (b + s - 1) (show 0 < s by omega)
    nlinarith
  have h2' : b + s - 1 < ((b + s - 1) / s) * s + s := by
    rwa [Nat.add_mul, Nat.one_mul] at h2
  have hsub : ((b + s - 1) / s - 1) * s = ((b + s - 1) / s) * s - s := by
    rw [Nat.sub_mul, Nat.one_mul]
  have hs_le : s ≤ ((b + s - 1) / s) * s := by
    calc s = 1 * s := (Nat.one_mul s).symm
      _ ≤ ((b + s - 1) / s) * s := Nat.mul_le_mul_right s hq
  have hmid : ((b + s - 1) / s) * s - s < b := by
    have hadd := Nat.sub_add_cancel hs_le
    omega
  exact ⟨hq, by rw [hsub]; exact hmid, by omega⟩

theorem table_classify {s k j : ℕ} (hs : 1 ≤ s) (hlo : s < j) (hhi : j < k) :
    (lowIdx s j < highIdx s (k - j) ∧ isLow s k j (lowIdx s j) ∧
      idxOf s k j = 2 * lowIdx s j - 1) ∨
    (highIdx s (k - j) ≤ lowIdx s j ∧ isHigh s k j (highIdx s (k - j)) ∧
      idxOf s k j = 2 * highIdx s (k - j) - 2) := by
  have ⟨hl1, hl2, hl3⟩ := div_bounds_low hs hlo
  have ⟨hh1, hh2, hh3⟩ := div_bounds_high hs (show 1 ≤ k - j by omega)
  have hnotlt : ¬ j < s := by omega
  by_cases hcmp : lowIdx s j < highIdx s (k - j)
  · left
    have hble : lowIdx s j ≤ highIdx s (k - j) - 1 := by omega
    have hbgt : lowIdx s j * s < k - j := by
      have : lowIdx s j * s ≤ (highIdx s (k - j) - 1) * s := Nat.mul_le_mul_right s hble
      omega
    exact ⟨hcmp, ⟨hl1, hl2, hl3, hbgt⟩, by simp [idxOf, hnotlt, hcmp]⟩
  · right
    have hle : highIdx s (k - j) ≤ lowIdx s j := by omega
    have hjgt : highIdx s (k - j) * s < j := by
      have : highIdx s (k - j) * s ≤ lowIdx s j * s := Nat.mul_le_mul_right s hle
      omega
    exact ⟨hle, ⟨hh1, hh2, hh3, hjgt⟩, by simp [idxOf, hnotlt, hcmp]⟩

theorem idxOf_low_iff {s k j a : ℕ} (hs : 1 ≤ s) (hlo : s < j) (hhi : j < k)
    (h : isLow s k j a) : lowIdx s j = a ∧ lowIdx s j < highIdx s (k - j) ∧ idxOf s k j = 2 * a - 1 := by
  have ⟨ha, hj1, hj2, hb1⟩ := h
  have hlow_eq : lowIdx s j = a := by
    unfold lowIdx
    have : a * s ≤ j - 1 := by omega
    have : j - 1 < (a + 1) * s := by omega
    exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have hhigh_ge : a + 1 ≤ highIdx s (k - j) := by
    unfold highIdx
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have : (a + 1) * s = a * s + s := by ring
      omega)
  have hcmp : lowIdx s j < highIdx s (k - j) := by omega
  have hnotlt : ¬ j < s := by omega
  exact ⟨hlow_eq, hcmp, by unfold idxOf; rw [if_neg hnotlt, if_pos hcmp, hlow_eq]⟩

theorem idxOf_high_iff {s k j a : ℕ} (hs : 1 ≤ s) (hlo : s < j) (hhi : j < k)
    (h : isHigh s k j a) : highIdx s (k - j) = a ∧ highIdx s (k - j) ≤ lowIdx s j ∧ idxOf s k j = 2 * a - 2 := by
  have ⟨ha, hb1, hb2, hj1⟩ := h
  have hhigh_eq : highIdx s (k - j) = a := by
    unfold highIdx
    have h1 : a * s ≤ k - j + s - 1 := by
      have : a * s = (a - 1) * s + s := by
        cases a with
        | zero => omega
        | succ n => simp [Nat.succ_mul]
      omega
    have h2 : k - j + s - 1 < (a + 1) * s := by
      have : (a + 1) * s = a * s + s := by ring
      omega
    exact Nat.div_eq_of_lt_le h1 h2
  have hlow_ge : a ≤ lowIdx s j := by
    unfold lowIdx
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hcmp : ¬ lowIdx s j < highIdx s (k - j) := by omega
  have hnotlt : ¬ j < s := by omega
  exact ⟨hhigh_eq, by omega, by unfold idxOf; rw [if_neg hnotlt, if_neg hcmp, hhigh_eq]⟩

/-- The `P_x ⊆ I` set associated to a loose vertex `x` in the routing table. -/
noncomputable def Pset {k s : ℕ} (r x : KneserV (2 * k + s) k) : Finset (Fin (2 * k + s)) :=
  if jval r x < s then x.val ∩ Iset r
  else if lowIdx s (jval r x) < highIdx s (k - jval r x) then x.val ∩ Iset r
  else Iset r \ x.val

theorem Pset_subset_I {k s : ℕ} (r x : KneserV (2 * k + s) k) : Pset r x ⊆ Iset r := by
  unfold Pset
  split_ifs
  · exact Finset.inter_subset_right
  · exact Finset.inter_subset_right
  · exact Finset.sdiff_subset

theorem Pset_card_low {k s : ℕ} (r x : KneserV (2 * k + s) k)
    (_hs : 1 ≤ s) (hlo : s < jval r x) (hcmp : lowIdx s (jval r x) < highIdx s (k - jval r x)) :
    (Pset r x).card = jval r x := by
  have hnotlt : ¬ jval r x < s := by omega
  unfold Pset
  rw [if_neg hnotlt, if_pos hcmp]
  rfl

theorem Pset_card_high {k s : ℕ} (r x : KneserV (2 * k + s) k)
    (_hs : 1 ≤ s) (hlo : s < jval r x) (hcmp : ¬ lowIdx s (jval r x) < highIdx s (k - jval r x)) :
    (Pset r x).card = k - jval r x + s := by
  have hnotlt : ¬ jval r x < s := by omega
  unfold Pset
  rw [if_neg hnotlt, if_neg hcmp]
  have hsub : x.val ∩ Iset r ⊆ Iset r := Finset.inter_subset_right
  have heq : Iset r \ x.val = Iset r \ (x.val ∩ Iset r) := by
    ext a; simp [Finset.mem_sdiff, Finset.mem_inter]
  rw [heq, card_sdiff_sub hsub, card_Iset, ← jval]
  have := jval_le_k r x
  omega

/-- Eligibility of a `P`-set toward side `Q` in comparison `(Q, R)`. -/
def eligP {n : ℕ} (P Q R : Finset (Fin n)) : Prop := Q ⊆ P ∧ ¬ (R ⊆ P)

/-- Eligibility of a loose vertex `x` toward side `Q` in comparison `(Q, R)`. -/
def eligToward {k s : ℕ} (r : KneserV (2 * k + s) k)
    (Q R : Finset (Fin (2 * k + s))) (x : KneserV (2 * k + s) k) : Prop :=
  isLoose r x ∧
  if jval r x < s then x.val ∩ Iset r ⊆ Q
  else eligP (Pset r x) Q R

theorem eligToward_disjoint {k s : ℕ} (hs : 1 ≤ s) (hsk : s < k)
    (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hp : (Q, R) ∈ LinkSet r s)
    {x : KneserV (2 * k + s) k} :
    ¬ (eligToward r Q R x ∧ eligToward r R Q x) := by
  rintro ⟨⟨hl, h1⟩, ⟨_, h2⟩⟩
  by_cases hj : jval r x < s
  · simp only [hj, ↓reduceIte] at h1 h2
    have hdisj := (Finset.mem_filter.mp hp).2
    have hpos : 1 ≤ jval r x := by
      rcases (isLoose_iff_jval hs hsk r x).mp hl with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hne : (x.val ∩ Iset r).Nonempty := Finset.card_pos.mp (by change 0 < jval r x; omega)
    obtain ⟨a, ha⟩ := hne
    exact Finset.disjoint_left.mp hdisj (h1 ha) (h2 ha)
  · simp only [hj, ↓reduceIte, eligP] at h1 h2
    exact h1.2 h2.1

theorem isInter_not_elig {k s : ℕ} (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hp : (Q, R) ∈ LinkSet r s)
    {z : KneserV (2 * k + s) k} (hz : isInter r (Q, R) z) :
    ¬ eligToward r Q R z ∧ ¬ eligToward r R Q z := by
  have hj := isInter_jval r hp hz
  have ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hp
  have ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
  have hQsub := (Finset.mem_powersetCard.mp hQ).1
  have hRsub := (Finset.mem_powersetCard.mp hR).1
  have hhigh : isHigh s k (jval r z) 1 := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> rw [hj] <;> omega
  have ⟨_, hcmp, _⟩ := idxOf_high_iff hs (by rw [hj]; omega) (by rw [hj]; omega) hhigh
  have hnotlt : ¬ jval r z < s := by rw [hj]; omega
  have hPeq : Pset r z = Q ∪ R := by
    simp only [Pset, hnotlt, ↓reduceIte, show ¬ lowIdx s (jval r z) < highIdx s (k - jval r z) by omega]
    ext a
    have ha := Finset.ext_iff.mp hz a
    constructor
    · intro h
      have haI := (Finset.mem_sdiff.mp h).1
      have hnaz := (Finset.mem_sdiff.mp h).2
      by_contra hnu
      have : a ∈ Iset r \ (Q ∪ R) := Finset.mem_sdiff.mpr ⟨haI, hnu⟩
      exact hnaz (Finset.mem_inter.mp (ha.mpr this)).1
    · intro h
      refine Finset.mem_sdiff.mpr ⟨(Finset.union_subset hQsub hRsub) h, fun haz => ?_⟩
      have : a ∈ z.val ∩ Iset r := Finset.mem_inter.mpr ⟨haz, (Finset.union_subset hQsub hRsub) h⟩
      exact (Finset.mem_sdiff.mp (ha.mp this)).2 h
  constructor
  · rintro ⟨_, he⟩
    simp only [hnotlt, ↓reduceIte, eligP, hPeq] at he
    exact he.2 Finset.subset_union_right
  · rintro ⟨_, he⟩
    simp only [hnotlt, ↓reduceIte, eligP, hPeq] at he
    exact he.2 Finset.subset_union_left

/-! ### Exact counting of eligible ordered comparisons -/

theorem eligP_link_count {k s : ℕ} (r : KneserV (2 * k + s) k)
    {P : Finset (Fin (2 * k + s))} (hPI : P ⊆ Iset r) :
    ((LinkSet r s).filter (fun p => eligP P p.1 p.2)).card =
      Nat.choose P.card s * (dCount k s - Nat.choose (P.card - s) s) := by
  have heq : (LinkSet r s).filter (fun p => eligP P p.1 p.2) =
      (P.powersetCard s).biUnion (fun Q =>
        (((Iset r \ Q).powersetCard s).filter (fun R => ¬ R ⊆ P)).image (fun R => (Q, R))) := by
    ext ⟨Q, R⟩
    constructor
    · intro h
      have ⟨hpl, hQP, hRP⟩ := Finset.mem_filter.mp h
      have ⟨hprod, hdisj⟩ := Finset.mem_filter.mp hpl
      have ⟨hQ, hR⟩ := Finset.mem_product.mp hprod
      have hQc := (Finset.mem_powersetCard.mp hQ).2
      have ⟨hRI, hRc⟩ := Finset.mem_powersetCard.mp hR
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨Q, ⟨hQP, hQc⟩, R, ⟨⟨Finset.subset_sdiff.mpr ⟨hRI, hdisj.symm⟩, hRc⟩, hRP⟩, rfl⟩
    · intro h
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard] at h
      obtain ⟨Q', ⟨hQ'P, hQ'c⟩, R', ⟨⟨hR'sub, hR'c⟩, hR'P⟩, hprod⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
      have ⟨hRI, hdisj⟩ := Finset.subset_sdiff.mp hR'sub
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hQ'P.trans hPI, hQ'c⟩,
             Finset.mem_powersetCard.mpr ⟨hRI, hR'c⟩⟩,
           hdisj.symm⟩,
         hQ'P, hR'P⟩
  rw [heq, Finset.card_biUnion]
  · have hinner : ∀ Q ∈ P.powersetCard s,
        ((((Iset r \ Q).powersetCard s).filter (fun R => ¬ R ⊆ P)).image (fun R => (Q, R))).card =
        dCount k s - Nat.choose (P.card - s) s := by
      intro Q hQ
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have ⟨hQP, hQc⟩ := Finset.mem_powersetCard.mp hQ
      have htot : ((Iset r \ Q).powersetCard s).card = dCount k s := by
        rw [Finset.card_powersetCard, card_sdiff_sub (hQP.trans hPI), card_Iset, hQc, dCount]
        congr 1; omega
      have hsub_eq : ((Iset r \ Q).powersetCard s).filter (fun R => R ⊆ P) =
          (P \ Q).powersetCard s := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
        constructor
        · rintro ⟨⟨⟨_, hdisj⟩, hRc⟩, hRP⟩; exact ⟨⟨hRP, hdisj⟩, hRc⟩
        · rintro ⟨⟨hRP, hdisj⟩, hRc⟩; exact ⟨⟨⟨hRP.trans hPI, hdisj⟩, hRc⟩, hRP⟩
      have hbad : (((Iset r \ Q).powersetCard s).filter (fun R => R ⊆ P)).card =
          Nat.choose (P.card - s) s := by
        rw [hsub_eq, Finset.card_powersetCard, card_sdiff_sub hQP, hQc]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Iset r \ Q).powersetCard s) (p := fun R => R ⊆ P)
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  · intro Q1 _ Q2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, he⟩ := hp2
    exact hne (Prod.mk.inj he).1.symm

theorem elig_both_sides_count {k s : ℕ} (hs : 1 ≤ s) (hsk : s < k)
    (r : KneserV (2 * k + s) k) {x : KneserV (2 * k + s) k}
    (hl : isLoose r x) (hge : s < jval r x) :
    ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)).card =
      2 * Nat.choose (Pset r x).card s * (dCount k s - Nat.choose ((Pset r x).card - s) s) := by
  have hdisj : Disjoint
      ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 x))
      ((LinkSet r s).filter (fun p => eligToward r p.2 p.1 x)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact eligToward_disjoint hs hsk r (Finset.mem_filter.mp hp1).1
      ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
  have hunion : (LinkSet r s).filter (fun p => eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x) =
      (LinkSet r s).filter (fun p => eligToward r p.1 p.2 x) ∪
      (LinkSet r s).filter (fun p => eligToward r p.2 p.1 x) := by
    ext p; simp [or_and_right, and_or_left]
  have hswap : ((LinkSet r s).filter (fun p => eligToward r p.2 p.1 x)).card =
      ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 x)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      obtain ⟨hpl, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hdj⟩ := Finset.mem_filter.mp hpl
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdj.symm⟩, he⟩
    · intro _ _ _ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      obtain ⟨hpl, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hdj⟩ := Finset.mem_filter.mp hpl
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      exact ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdj.symm⟩, he⟩, rfl⟩
  have heq : (LinkSet r s).filter (fun p => eligToward r p.1 p.2 x) =
      (LinkSet r s).filter (fun p => eligP (Pset r x) p.1 p.2) := by
    ext p
    have hnotlt : ¬ jval r x < s := by omega
    simp [eligToward, hl, hnotlt]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hswap, heq,
    eligP_link_count r (Pset_subset_I r x)]
  ring

theorem elig_direct_both_sides_ge {k s : ℕ} (hs : 1 ≤ s) (hsk : s < k)
    (r : KneserV (2 * k + s) k) {x : KneserV (2 * k + s) k}
    (hl : isLoose r x) (hdir : isDirect s (jval r x)) :
    4 * dCount k s ≤
      ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)).card := by
  have hdisj : Disjoint
      ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 x))
      ((LinkSet r s).filter (fun p => eligToward r p.2 p.1 x)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact eligToward_disjoint hs hsk r (Finset.mem_filter.mp hp1).1
      ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
  have hunion : (LinkSet r s).filter (fun p => eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x) =
      (LinkSet r s).filter (fun p => eligToward r p.1 p.2 x) ∪
      (LinkSet r s).filter (fun p => eligToward r p.2 p.1 x) := by
    ext p; simp [or_and_right, and_or_left]
  have hswap : ((LinkSet r s).filter (fun p => eligToward r p.2 p.1 x)).card =
      ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 x)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      obtain ⟨hpl, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hdj⟩ := Finset.mem_filter.mp hpl
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdj.symm⟩, he⟩
    · intro _ _ _ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      obtain ⟨hpl, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hdj⟩ := Finset.mem_filter.mp hpl
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      exact ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdj.symm⟩, he⟩, rfl⟩
  have hone : 2 * dCount k s ≤ ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 x)).card := by
    let X := x.val ∩ Iset r
    have hXc : X.card = jval r x := rfl
    let Qgood := (GateSet r s).filter (fun Q => X ⊆ Q)
    have hQgood_card : Qgood.card = Nat.choose (k + s - jval r x) (s - jval r x) := by
      have hbij : Qgood.card = ((Iset r \ X).powersetCard (s - jval r x)).card := by
        apply Finset.card_bij (fun Q _ => Q \ X)
        · intro Q hQ
          obtain ⟨hQg, hXQ⟩ := Finset.mem_filter.mp hQ
          obtain ⟨hQI, hQc⟩ := Finset.mem_powersetCard.mp hQg
          refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hQI (Finset.Subset.refl _), ?_⟩
          rw [card_sdiff_sub hXQ, hQc, hXc]
        · intro Q1 hQ1 Q2 hQ2 he
          have h1 := (Finset.mem_filter.mp hQ1).2
          have h2 := (Finset.mem_filter.mp hQ2).2
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, he]
        · intro T hT
          obtain ⟨hTI, hTc⟩ := Finset.mem_powersetCard.mp hT
          have hdj : Disjoint T X := disjoint_sdiff_self_left.mono_left hTI
          refine ⟨T ∪ X, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_right⟩, ?_⟩
          · exact Finset.union_subset (hTI.trans Finset.sdiff_subset) Finset.inter_subset_right
          · have hjl : jval r x < s := by have := hdir.2; omega
            rw [Finset.card_union_of_disjoint hdj, hTc, hXc]; omega
          · exact Finset.union_sdiff_cancel_right hdj
      rw [hbij, Finset.card_powersetCard, card_sdiff_sub Finset.inter_subset_right,
        card_Iset, hXc]
    have hge2 : 2 ≤ Qgood.card := by
      rw [hQgood_card]
      exact two_le_choose_of_pos_lt (by have := hdir.2; omega) (by have := hdir.2; omega)
    have hsub : Qgood.biUnion (fun Q =>
        ((GateSet r s).filter (fun R => Disjoint Q R)).image (fun R => (Q, R))) ⊆
        (LinkSet r s).filter (fun p => eligToward r p.1 p.2 x) := by
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Qgood] at hp
      obtain ⟨Q, ⟨hQg, hXQ⟩, R, ⟨hRg, hdj⟩, rfl⟩ := hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQg, hRg⟩, hdj⟩, ?_⟩
      have hlt : jval r x < s := hdir.2
      refine ⟨hl, ?_⟩
      change if jval r x < s then x.val ∩ Iset r ⊆ Q else eligP (Pset r x) Q R
      rw [ite_eq_left hlt]; exact hXQ
    calc 2 * dCount k s
        ≤ Qgood.card * dCount k s := Nat.mul_le_mul_right _ hge2
      _ = ∑ _Q ∈ Qgood, dCount k s := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ Q ∈ Qgood, (((GateSet r s).filter (fun R => Disjoint Q R)).image (fun R => (Q, R))).card := by
          apply Finset.sum_congr rfl
          intro Q hQ
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            partners_card r (Finset.mem_filter.mp hQ).1]
      _ = (Qgood.biUnion (fun Q =>
            ((GateSet r s).filter (fun R => Disjoint Q R)).image (fun R => (Q, R)))).card := by
          rw [Finset.card_biUnion]
          intro Q1 _ Q2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, he⟩ := hp2
          exact hne (Prod.mk.inj he).1.symm
      _ ≤ ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 x)).card :=
          Finset.card_le_card hsub
  rw [hunion, Finset.card_union_of_disjoint hdisj, hswap]
  omega

/-! ### Recipient multiplicity bound: each vertex is eligible in ≤ 2 * d * M comparisons -/

theorem recipient_multiplicity {k s M : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (r : KneserV (2 * k + s) k) {y : KneserV (2 * k + s) k}
    (hge : s < jval r y) (hcard : Nat.choose (Pset r y).card s ≤ M) :
    ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y)).card ≤
      2 * dCount k s * M := by
  have hle : ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y)).card ≤
      ((LinkSet r s).filter (fun p => eligP (Pset r y) p.1 p.2)).card +
      ((LinkSet r s).filter (fun p => eligP (Pset r y) p.2 p.1)).card := by
    have hnotlt : ¬ jval r y < s := by omega
    calc ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y)).card
        ≤ ((LinkSet r s).filter (fun p => eligP (Pset r y) p.1 p.2) ∪
           (LinkSet r s).filter (fun p => eligP (Pset r y) p.2 p.1)).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hpl, hor⟩ := Finset.mem_filter.mp hp
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hor with ⟨_, h⟩ | ⟨_, h⟩
          · left; exact ⟨hpl, by simpa [hnotlt] using h⟩
          · right; exact ⟨hpl, by simpa [hnotlt] using h⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hswap : ((LinkSet r s).filter (fun p => eligP (Pset r y) p.2 p.1)).card =
      ((LinkSet r s).filter (fun p => eligP (Pset r y) p.1 p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      obtain ⟨hpl, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hdj⟩ := Finset.mem_filter.mp hpl
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdj.symm⟩, he⟩
    · intro _ _ _ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      obtain ⟨hpl, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hdj⟩ := Finset.mem_filter.mp hpl
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      exact ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdj.symm⟩, he⟩, rfl⟩
  have h1 := eligP_link_count r (Pset_subset_I r y)
  calc ((LinkSet r s).filter (fun p => eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y)).card
      ≤ 2 * ((LinkSet r s).filter (fun p => eligP (Pset r y) p.1 p.2)).card := by omega
    _ = 2 * (Nat.choose (Pset r y).card s * (dCount k s - Nat.choose ((Pset r y).card - s) s)) := by
        rw [h1]
    _ ≤ 2 * (M * dCount k s) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hcard (Nat.sub_le _ _))
    _ = 2 * dCount k s * M := by ring

/-! ### Destination sets and exact lower bounds for Low a and High a transitions -/

/-- Valid move relation for a single comparison `(Q, R)` at transition `i + 1 → i`. -/
def moveRel {k s : ℕ} (r : KneserV (2 * k + s) k)
    (Q R : Finset (Fin (2 * k + s))) (i : ℕ)
    (x y : KneserV (2 * k + s) k) : Prop :=
  Disjoint x.val y.val ∧
  isLoose r x ∧ isLoose r y ∧
  s < jval r y ∧
  idxOf s k (jval r x) = i + 1 ∧
  idxOf s k (jval r y) = i ∧
  ((eligToward r Q R x ∧ eligToward r Q R y) ∨
   (eligToward r R Q x ∧ eligToward r R Q y))

/-- Destination boundary property: any target `y` of `moveRel` has `|P_y| = (i / 2 + 2) * s`. -/
theorem moveRel_target_Pset_card {k s : ℕ} (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k)
    (Q R : Finset (Fin (2 * k + s))) (i : ℕ)
    {x y : KneserV (2 * k + s) k} (hm : moveRel r Q R i x y) :
    (Pset r y).card ≤ (i / 2 + 2) * s := by
  obtain ⟨_, _, hly, hgt, _, hiy, _⟩ := hm
  have hlt : jval r y < k := by
    rcases (isLoose_iff_jval hs (by omega) r y).mp hly with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rcases table_classify hs hgt hlt with ⟨hcmp, ⟨_, _, hj2, _⟩, hieq⟩ | ⟨hcmp, ⟨_, _, hb2, _⟩, hieq⟩
  · rw [Pset_card_low r y hs hgt hcmp]
    have hdiv : i / 2 + 2 = lowIdx s (jval r y) + 1 := by
      have h1 : i = 2 * lowIdx s (jval r y) - 1 := by rw [← hiy, hieq]
      have h2 : 1 ≤ lowIdx s (jval r y) := (div_bounds_low hs hgt).1
      omega
    rwa [hdiv]
  · rw [Pset_card_high r y hs hgt (by omega)]
    have hdiv : i / 2 + 2 = highIdx s (k - jval r y) + 1 := by
      have h1 : i = 2 * highIdx s (k - jval r y) - 2 := by rw [← hiy, hieq]
      have h2 : 1 ≤ highIdx s (k - jval r y) := (div_bounds_high hs (by omega)).1
      omega
    rw [hdiv, Nat.add_mul, Nat.one_mul]
    omega

/-- Every eligible `Low a` vertex has at least `C((a+1)*s, s)` valid destinations in `High a`. -/
theorem low_enough_dests {k s a : ℕ} (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hp : (Q, R) ∈ LinkSet r s)
    {x : KneserV (2 * k + s) k} (hlow : isLow s k (jval r x) a)
    (helig : eligToward r Q R x) :
    choiceOf s (2 * a - 1 - 1) ≤
      (Finset.univ.filter (fun y => moveRel r Q R (2 * a - 1 - 1) x y)).card := by
  have ⟨ha, hj1, hj2, hb1⟩ := hlow
  set j := jval r x
  set u := a * s
  set i := 2 * a - 2
  have hi_eq : 2 * a - 1 - 1 = i := by omega
  have hchoice : choiceOf s i = Nat.choose (u + s) s := by
    unfold choiceOf
    have : (i / 2 + 2) * s = u + s := by
      have : i / 2 = a - 1 := by omega
      rw [this]
      have : a - 1 + 2 = a + 1 := by omega
      rw [this]; ring
    rw [this]
  rw [hi_eq, hchoice]
  have hjk : j < k := by omega
  have hjs : s < j := by
    have : s ≤ a * s := Nat.le_mul_of_pos_left s ha
    omega
  have ⟨_, hcmp, hix⟩ := idxOf_low_iff hs hjs hjk hlow
  have hnotlt : ¬ j < s := by omega
  have hPx : Pset r x = x.val ∩ Iset r := by
    unfold Pset; rw [ite_eq_right hnotlt, ite_eq_left hcmp]
  have ⟨hQx, hRx⟩ : Q ⊆ x.val ∩ Iset r ∧ ¬ (R ⊆ x.val ∩ Iset r) := by
    have h2 := helig.2
    rw [ite_eq_right hnotlt] at h2
    change Q ⊆ Pset r x ∧ ¬ (R ⊆ Pset r x) at h2
    rwa [hPx] at h2
  obtain ⟨e, heR, heX⟩ := Finset.not_subset.mp hRx
  have hRsub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
  have heI : e ∈ Iset r := hRsub heR
  let availA := Aset r \ (x.val ∩ Aset r)
  let availI := (Iset r \ (x.val ∩ Iset r)).erase e
  have hcardA : availA.card = j := by
    rw [card_sdiff_sub Finset.inter_subset_right, card_Aset]
    have := card_inter_A_add_I r x; omega
  have hcardI : availI.card = k + s - j - 1 := by
    have he_mem : e ∈ Iset r \ (x.val ∩ Iset r) := Finset.mem_sdiff.mpr ⟨heI, heX⟩
    rw [Finset.card_erase_of_mem he_mem, card_sdiff_sub Finset.inter_subset_right, card_Iset]
    have : j ≤ k := jval_le_k r x
    change k + s - j - 1 = k + s - j - 1; rfl
  let SA := availA.powersetCard u
  let SI := availI.powersetCard (u + s - j)
  -- Injection `(tA, tI) ↦ mkVert r tA (Iset r \ (x.val ∩ Iset r ∪ tI))`
  let mkY (p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))) : KneserV (2 * k + s) k :=
    if h : p.1 ∈ SA ∧ p.2 ∈ SI then
      mkVert r p.1 (Iset r \ ((x.val ∩ Iset r) ∪ p.2))
        ((Finset.mem_powersetCard.mp h.1).1.trans Finset.sdiff_subset)
        Finset.sdiff_subset
        (by
          have h1 := (Finset.mem_powersetCard.mp h.1).2
          have h2 := (Finset.mem_powersetCard.mp h.2).2
          have hsub2 : p.2 ⊆ Iset r \ (x.val ∩ Iset r) :=
            (Finset.mem_powersetCard.mp h.2).1.trans (Finset.erase_subset _ _)
          have hdj : Disjoint (x.val ∩ Iset r) p.2 :=
            disjoint_sdiff_self_right.mono_right hsub2
          rw [card_sdiff_sub (Finset.union_subset Finset.inter_subset_right (hsub2.trans Finset.sdiff_subset)),
            Finset.card_union_of_disjoint hdj, card_Iset, h1, h2]
          have hjx : (x.val ∩ Iset r).card = j := rfl
          have hle_us : j ≤ u + s := by
            have : (a + 1) * s = u + s := by ring
            omega
          rw [hjx]; omega)
    else r
  have hmem_dest : ∀ p ∈ SA ×ˢ SI, mkY p ∈ Finset.univ.filter (fun y => moveRel r Q R i x y) := by
    intro p hp
    have hmem : p.1 ∈ SA ∧ p.2 ∈ SI := Finset.mem_product.mp hp
    have hsub1 := (Finset.mem_powersetCard.mp hmem.1).1
    have hc1 := (Finset.mem_powersetCard.mp hmem.1).2
    have hsub2_er := (Finset.mem_powersetCard.mp hmem.2).1
    have hc2 := (Finset.mem_powersetCard.mp hmem.2).2
    have hsub2 : p.2 ⊆ Iset r \ (x.val ∩ Iset r) := hsub2_er.trans (Finset.erase_subset _ _)
    have he_not_p2 : e ∉ p.2 := fun h => (Finset.mem_erase.mp (hsub2_er h)).1 rfl
    have hdj : Disjoint (x.val ∩ Iset r) p.2 := disjoint_sdiff_self_right.mono_right hsub2
    have hpy_def : (mkY p).val ∩ Iset r = Iset r \ ((x.val ∩ Iset r) ∪ p.2) := by
      simp only [mkY, dif_pos hmem, mkVert_inter_I]
    have hpA_def : (mkY p).val ∩ Aset r = p.1 := by
      simp only [mkY, dif_pos hmem, mkVert_inter_A]
    have hjy : jval r (mkY p) = k - u := by
      rw [jval, hpy_def, card_sdiff_sub (Finset.union_subset Finset.inter_subset_right (hsub2.trans Finset.sdiff_subset)),
        Finset.card_union_of_disjoint hdj, card_Iset, hc2]
      have hjx : (x.val ∩ Iset r).card = j := rfl
      have hle_us : j ≤ u + s := by
        have : (a + 1) * s = u + s := by ring
        omega
      rw [hjx]; omega
    have hhigh_y : isHigh s k (jval r (mkY p)) a := by
      refine ⟨ha, ?_, ?_, ?_⟩ <;> rw [hjy]
      · have : (a - 1) * s < u := by
          have : a * s = (a - 1) * s + s := by
            cases a with
            | zero => omega
            | succ n => simp [Nat.succ_mul]
          omega
        omega
      · omega
      · omega
    have hs_lt_ku : s < k - u := by
      have : s ≤ u := Nat.le_mul_of_pos_left s ha
      omega
    have hku_lt_k : k - u < k := by
      have : 1 ≤ u := Nat.mul_pos ha hs
      omega
    have hloose_y : isLoose r (mkY p) := by
      rw [isLoose_iff_jval hs (by omega), hjy]; right; exact ⟨hs_lt_ku, hku_lt_k⟩
    have hjs_y : s < jval r (mkY p) := by rw [hjy]; exact hs_lt_ku
    have hjk_y : jval r (mkY p) < k := by rw [hjy]; exact hku_lt_k
    have ⟨_, hcmpy, hiy⟩ := idxOf_high_iff hs hjs_y hjk_y hhigh_y
    have hPy : Pset r (mkY p) = (x.val ∩ Iset r) ∪ p.2 := by
      have hnotlt_y : ¬ jval r (mkY p) < s := by omega
      unfold Pset; rw [ite_eq_right hnotlt_y, ite_eq_right (by omega)]
      ext a'
      have ha' := Finset.ext_iff.mp hpy_def a'
      constructor
      · intro h'
        have ha'I := (Finset.mem_sdiff.mp h').1
        have hnay := (Finset.mem_sdiff.mp h').2
        by_contra hnu
        exact hnay (Finset.mem_inter.mp (ha'.mpr (Finset.mem_sdiff.mpr ⟨ha'I, hnu⟩))).1
      · intro h'
        have ha'I := (Finset.union_subset Finset.inter_subset_right (hsub2.trans Finset.sdiff_subset)) h'
        refine Finset.mem_sdiff.mpr ⟨ha'I, fun hay => ?_⟩
        exact (Finset.mem_sdiff.mp (ha'.mp (Finset.mem_inter.mpr ⟨hay, ha'I⟩))).2 h'
    have hadj : (kneserGraph (2 * k + s) k (by omega)).Adj x (mkY p) := by
      change Disjoint x.val (mkY p).val
      rw [mkVert_disjoint_iff r]
      refine ⟨?_, ?_⟩
      · rw [hpA_def]; exact disjoint_sdiff_self_right.mono_right hsub1
      · rw [hpy_def]; exact disjoint_sdiff_self_right.mono_left Finset.subset_union_left
    have heligy : eligToward r Q R (mkY p) := by
      refine ⟨hloose_y, ?_⟩
      have hnotlt_y : ¬ jval r (mkY p) < s := by omega
      rw [ite_eq_right hnotlt_y]
      change Q ⊆ Pset r (mkY p) ∧ ¬ (R ⊆ Pset r (mkY p))
      rw [hPy]
      refine ⟨hQx.trans Finset.subset_union_left, ?_⟩
      intro hsub
      have := hsub heR
      rcases Finset.mem_union.mp this with h1 | h2
      · exact heX h1
      · exact he_not_p2 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, helig.1, hloose_y, hjs_y, ?_, ?_, Or.inl ⟨helig, heligy⟩⟩
    · rw [hix]; omega
    · rw [hiy]
  have hinj : ∀ p1 ∈ SA ×ˢ SI, ∀ p2 ∈ SA ×ˢ SI, mkY p1 = mkY p2 → p1 = p2 := by
    intro p1 hp1 p2 hp2 heq
    have hm1 := Finset.mem_product.mp hp1
    have hm2 := Finset.mem_product.mp hp2
    have hA1 : (mkY p1).val ∩ Aset r = p1.1 := by simp only [mkY, dif_pos hm1, mkVert_inter_A]
    have hA2 : (mkY p2).val ∩ Aset r = p2.1 := by simp only [mkY, dif_pos hm2, mkVert_inter_A]
    have hI1 : (mkY p1).val ∩ Iset r = Iset r \ ((x.val ∩ Iset r) ∪ p1.2) := by
      simp only [mkY, dif_pos hm1, mkVert_inter_I]
    have hI2 : (mkY p2).val ∩ Iset r = Iset r \ ((x.val ∩ Iset r) ∪ p2.2) := by
      simp only [mkY, dif_pos hm2, mkVert_inter_I]
    have hf1 : p1.1 = p2.1 := by rw [← hA1, ← hA2, heq]
    have hf2 : p1.2 = p2.2 := by
      have hsI : Iset r \ ((x.val ∩ Iset r) ∪ p1.2) = Iset r \ ((x.val ∩ Iset r) ∪ p2.2) := by
        rw [← hI1, ← hI2, heq]
      have hsub1 : p1.2 ⊆ Iset r \ (x.val ∩ Iset r) :=
        (Finset.mem_powersetCard.mp hm1.2).1.trans (Finset.erase_subset _ _)
      have hsub2 : p2.2 ⊆ Iset r \ (x.val ∩ Iset r) :=
        (Finset.mem_powersetCard.mp hm2.2).1.trans (Finset.erase_subset _ _)
      ext a'
      have ha' := Finset.ext_iff.mp hsI a'
      constructor
      · intro h1
        have ⟨ha'I, hnaX⟩ := Finset.mem_sdiff.mp (hsub1 h1)
        by_contra h2
        have : a' ∈ Iset r \ ((x.val ∩ Iset r) ∪ p2.2) :=
          Finset.mem_sdiff.mpr ⟨ha'I, by simp [hnaX, h2]⟩
        exact (Finset.mem_sdiff.mp (ha'.mpr this)).2 (Finset.mem_union_right _ h1)
      · intro h2
        have ⟨ha'I, hnaX⟩ := Finset.mem_sdiff.mp (hsub2 h2)
        by_contra h1
        have : a' ∈ Iset r \ ((x.val ∩ Iset r) ∪ p1.2) :=
          Finset.mem_sdiff.mpr ⟨ha'I, by simp [hnaX, h1]⟩
        exact (Finset.mem_sdiff.mp (ha'.mp this)).2 (Finset.mem_union_right _ h2)
    exact Prod.ext hf1 hf2
  have hcard_le : (SA ×ˢ SI).card ≤ (Finset.univ.filter (fun y => moveRel r Q R i x y)).card :=
    Finset.card_le_card_of_injOn mkY (fun p hp => by exact hmem_dest p hp) hinj
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hcardA, hcardI] at hcard_le
  have heq_us : (a + 1) * s = u + s := by ring
  have hlow_bin := low_dest_binom_ge hj1 hj2 hb1
  rw [heq_us] at hlow_bin
  exact le_trans hlow_bin hcard_le

/-- Every eligible `High a` vertex (`a ≥ 2`) has at least `C(a*s, s)` valid destinations in `Low (a-1)`. -/
theorem high_enough_dests {k s a : ℕ} (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k) (ha2 : 2 ≤ a)
    (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hp : (Q, R) ∈ LinkSet r s)
    {x : KneserV (2 * k + s) k} (hhigh : isHigh s k (jval r x) a)
    (helig : eligToward r Q R x) :
    choiceOf s (2 * a - 3) ≤
      (Finset.univ.filter (fun y => moveRel r Q R (2 * a - 3) x y)).card := by
  have ⟨ha, hb1, hb2, hj1⟩ := hhigh
  set j := jval r x
  set b := k - j
  set u := a * s
  set i := 2 * a - 3
  have hchoice : choiceOf s i = Nat.choose u s := by
    unfold choiceOf
    have : i / 2 + 2 = a := by omega
    rw [this]
  rw [hchoice]
  have hjk : j < k := by omega
  have hjs : s < j := by
    have : s ≤ a * s := Nat.le_mul_of_pos_left s ha
    omega
  have ⟨_, hcmp, hix⟩ := idxOf_high_iff hs hjs hjk hhigh
  have hnotlt : ¬ j < s := by omega
  have hnotcmp : ¬ lowIdx s j < highIdx s b := Nat.not_lt.mpr hcmp
  have hPx : Pset r x = Iset r \ x.val := by
    unfold Pset; rw [ite_eq_right hnotlt, ite_eq_right hnotcmp]
  have ⟨hQx, hRx⟩ : Q ⊆ Iset r \ x.val ∧ ¬ (R ⊆ Iset r \ x.val) := by
    have h2 := helig.2
    rw [ite_eq_right hnotlt] at h2
    change Q ⊆ Pset r x ∧ ¬ (R ⊆ Pset r x) at h2
    rwa [hPx] at h2
  have hQc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
  have hPxc : (Iset r \ x.val).card = b + s := by
    have := Pset_card_high r x hs hjs hnotcmp; rwa [hPx] at this
  let availA := Aset r \ (x.val ∩ Aset r)
  let availI := (Iset r \ x.val) \ Q
  have hcardA : availA.card = j := by
    rw [card_sdiff_sub Finset.inter_subset_right, card_Aset]
    have := card_inter_A_add_I r x; omega
  have hcardI : availI.card = b := by
    rw [card_sdiff_sub hQx, hPxc, hQc]; omega
  let SA := availA.powersetCard (k - u)
  let SI := availI.powersetCard ((a - 1) * s)
  have hu_eq : (a - 1) * s + s = u := by
    cases a with
    | zero => omega
    | succ n => simp [u, Nat.succ_mul]
  have hs_le_u : s ≤ u := by omega
  have hu_le_k : u ≤ k := by omega
  let mkY (p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))) : KneserV (2 * k + s) k :=
    if h : p.1 ∈ SA ∧ p.2 ∈ SI then
      mkVert r p.1 (Q ∪ p.2)
        ((Finset.mem_powersetCard.mp h.1).1.trans Finset.sdiff_subset)
        (Finset.union_subset (hQx.trans Finset.sdiff_subset)
          ((Finset.mem_powersetCard.mp h.2).1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
        (by
          have h1 := (Finset.mem_powersetCard.mp h.1).2
          have h2 := (Finset.mem_powersetCard.mp h.2).2
          have hdj : Disjoint Q p.2 := disjoint_sdiff_self_right.mono_right (Finset.mem_powersetCard.mp h.2).1
          rw [Finset.card_union_of_disjoint hdj, h1, hQc, h2]; omega)
    else r
  have hmem_dest : ∀ p ∈ SA ×ˢ SI, mkY p ∈ Finset.univ.filter (fun y => moveRel r Q R i x y) := by
    intro p hp
    have hmem : p.1 ∈ SA ∧ p.2 ∈ SI := Finset.mem_product.mp hp
    have hsub1 := (Finset.mem_powersetCard.mp hmem.1).1
    have hsub2 := (Finset.mem_powersetCard.mp hmem.2).1
    have hc2 := (Finset.mem_powersetCard.mp hmem.2).2
    have hdj : Disjoint Q p.2 := disjoint_sdiff_self_right.mono_right hsub2
    have hpy_def : (mkY p).val ∩ Iset r = Q ∪ p.2 := by
      simp only [mkY, dif_pos hmem, mkVert_inter_I]
    have hpA_def : (mkY p).val ∩ Aset r = p.1 := by
      simp only [mkY, dif_pos hmem, mkVert_inter_A]
    have hjy : jval r (mkY p) = u := by
      rw [jval, hpy_def, Finset.card_union_of_disjoint hdj, hQc, hc2]; omega
    have hu_gt_s : s < u := by
      have : 2 * s ≤ a * s := Nat.mul_le_mul_right s ha2
      omega
    have hlow_y : isLow s k (jval r (mkY p)) (a - 1) := by
      refine ⟨by omega, ?_, ?_, ?_⟩ <;> rw [hjy]
      · omega
      · have : (a - 1 + 1) * s = a * s := by congr 1; omega
        rw [this]
      · -- `k = j + b > a*s + (a-1)*s = u + (a-1)*s`, hence `(a-1)*s < k - u`
        have hj_gt : u < j := hj1
        have hb_gt : (a - 1) * s < k - j := hb1
        omega
    have hloose_y : isLoose r (mkY p) := by
      rw [isLoose_iff_jval hs (by omega), hjy]; right; exact ⟨hu_gt_s, by omega⟩
    have hjs_y : s < jval r (mkY p) := by rw [hjy]; exact hu_gt_s
    have hjk_y : jval r (mkY p) < k := by rw [hjy]; omega
    have ⟨_, hcmpy, hiy⟩ := idxOf_low_iff hs hjs_y hjk_y hlow_y
    have hPy : Pset r (mkY p) = Q ∪ p.2 := by
      have hnotlt_y : ¬ jval r (mkY p) < s := by omega
      unfold Pset; rw [ite_eq_right hnotlt_y, ite_eq_left hcmpy, hpy_def]
    have hsub_Px : Q ∪ p.2 ⊆ Iset r \ x.val :=
      Finset.union_subset hQx (hsub2.trans Finset.sdiff_subset)
    have hadj : (kneserGraph (2 * k + s) k (by omega)).Adj x (mkY p) := by
      change Disjoint x.val (mkY p).val
      rw [mkVert_disjoint_iff r]
      refine ⟨?_, ?_⟩
      · rw [hpA_def]; exact disjoint_sdiff_self_right.mono_right hsub1
      · rw [hpy_def]
        exact (disjoint_sdiff_self_right.mono_right hsub_Px).mono_left Finset.inter_subset_left
    have heligy : eligToward r Q R (mkY p) := by
      refine ⟨hloose_y, ?_⟩
      have hnotlt_y : ¬ jval r (mkY p) < s := by omega
      rw [ite_eq_right hnotlt_y]
      change Q ⊆ Pset r (mkY p) ∧ ¬ (R ⊆ Pset r (mkY p))
      rw [hPy]
      exact ⟨Finset.subset_union_left, fun h => hRx (h.trans hsub_Px)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, helig.1, hloose_y, hjs_y, ?_, ?_, Or.inl ⟨helig, heligy⟩⟩
    · rw [hix]; omega
    · rw [hiy]; omega
  have hinj : ∀ p1 ∈ SA ×ˢ SI, ∀ p2 ∈ SA ×ˢ SI, mkY p1 = mkY p2 → p1 = p2 := by
    intro p1 hp1 p2 hp2 heq
    have hm1 := Finset.mem_product.mp hp1
    have hm2 := Finset.mem_product.mp hp2
    have hA1 : (mkY p1).val ∩ Aset r = p1.1 := by simp only [mkY, dif_pos hm1, mkVert_inter_A]
    have hA2 : (mkY p2).val ∩ Aset r = p2.1 := by simp only [mkY, dif_pos hm2, mkVert_inter_A]
    have hI1 : (mkY p1).val ∩ Iset r = Q ∪ p1.2 := by simp only [mkY, dif_pos hm1, mkVert_inter_I]
    have hI2 : (mkY p2).val ∩ Iset r = Q ∪ p2.2 := by simp only [mkY, dif_pos hm2, mkVert_inter_I]
    have hf1 : p1.1 = p2.1 := by rw [← hA1, ← hA2, heq]
    have hf2 : p1.2 = p2.2 := by
      have huI : Q ∪ p1.2 = Q ∪ p2.2 := by rw [← hI1, ← hI2, heq]
      have hd1 : Disjoint Q p1.2 := disjoint_sdiff_self_right.mono_right (Finset.mem_powersetCard.mp hm1.2).1
      have hd2 : Disjoint Q p2.2 := disjoint_sdiff_self_right.mono_right (Finset.mem_powersetCard.mp hm2.2).1
      calc p1.2 = (Q ∪ p1.2) \ Q := (Finset.union_sdiff_cancel_left hd1).symm
        _ = (Q ∪ p2.2) \ Q := by rw [huI]
        _ = p2.2 := Finset.union_sdiff_cancel_left hd2
    exact Prod.ext hf1 hf2
  have hcard_le : (SA ×ˢ SI).card ≤ (Finset.univ.filter (fun y => moveRel r Q R i x y)).card :=
    Finset.card_le_card_of_injOn mkY (fun p hp => by exact hmem_dest p hp) hinj
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hcardA, hcardI] at hcard_le
  have hsym : Nat.choose j (k - u) = Nat.choose j (u - b) := by
    have hku : k - u ≤ j := by omega
    have hsub : j - (k - u) = u - b := by omega
    rw [← hsub]
    exact (Nat.choose_symm hku).symm
  rw [hsym] at hcard_le
  have hhigh_bin := high_dest_binom_ge ha hb1 hb2 hj1
  have hmul_comm : Nat.choose b ((a - 1) * s) * Nat.choose j (u - b) =
      Nat.choose j (u - b) * Nat.choose b ((a - 1) * s) := Nat.mul_comm _ _
  exact le_trans hhigh_bin (hmul_comm ▸ hcard_le)

/-- Every level-0 eligible vertex (`High 1` or direct `1 ≤ j < s`) has an adjacent vertex
in its designated gate group (`Q` or `R`). -/
theorem level0_to_group {k s : ℕ} (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hp : (Q, R) ∈ LinkSet r s)
    {x : KneserV (2 * k + s) k} (hidx : idxOf s k (jval r x) = 0)
    (helig : eligToward r Q R x) :
    ∃ y : KneserV (2 * k + s) k, inGroup r Q y ∧
      (kneserGraph (2 * k + s) k (by omega)).Adj x y := by
  have ⟨hmem, _⟩ := Finset.mem_filter.mp hp
  have ⟨hQ, _⟩ := Finset.mem_product.mp hmem
  have hQsub := (Finset.mem_powersetCard.mp hQ).1
  have hQc := (Finset.mem_powersetCard.mp hQ).2
  by_cases hdir : jval r x < s
  · refine ⟨gateOf r Q hQ, Or.inl rfl, ?_⟩
    have hXQ : x.val ∩ Iset r ⊆ Q := by
      have := helig.2; simpa [hdir] using this
    change Disjoint x.val (gateOf r Q hQ).val
    rw [mkVert_disjoint_iff r]
    refine ⟨?_, ?_⟩
    · have : (gateOf r Q hQ).val ∩ Aset r = ∅ := by
        ext a
        simp only [gateOf, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨haI, _⟩, haA⟩; exact Finset.mem_compl.mp haI haA
      rw [this]; exact Finset.disjoint_empty_right _
    · have h1 : (gateOf r Q hQ).val ∩ Iset r = Iset r \ Q :=
        Finset.inter_eq_left.mpr Finset.sdiff_subset
      rw [h1]; exact disjoint_sdiff_self_right.mono_left hXQ
  · have hlo : s < jval r x := by
      rcases (isLoose_iff_jval hs (by omega) r x).mp helig.1 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hhi : jval r x < k := by
      rcases (isLoose_iff_jval hs (by omega) r x).mp helig.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hhigh1 : isHigh s k (jval r x) 1 := by
      rcases table_classify hs hlo hhi with ⟨_, ⟨ha, _, _, _⟩, heq⟩ | ⟨_, hH, heq⟩
      · omega
      · have := hH.1
        have : highIdx s (k - jval r x) = 1 := by omega
        rwa [this] at hH
    have ⟨_, hcmp, _⟩ := idxOf_high_iff hs hlo hhi hhigh1
    have hnotcmp : ¬ lowIdx s (jval r x) < highIdx s (k - jval r x) := Nat.not_lt.mpr hcmp
    have hPx : Pset r x = Iset r \ x.val := by
      unfold Pset; rw [ite_eq_right hdir, ite_eq_right hnotcmp]
    have hQx : Q ⊆ Iset r \ x.val := by
      have h2 := helig.2
      rw [ite_eq_right hdir] at h2
      change Q ⊆ Pset r x ∧ ¬ (R ⊆ Pset r x) at h2
      exact (hPx ▸ h2).1
    have hcardA : (Aset r \ (x.val ∩ Aset r)).card = jval r x := by
      rw [card_sdiff_sub Finset.inter_subset_right, card_Aset]
      have := card_inter_A_add_I r x; omega
    have hb_le : k - jval r x ≤ s := by have := hhigh1.2.2.1; change k - jval r x ≤ 1 * s at this; linarith
    obtain ⟨tA, htA_sub, htA_card⟩ := Finset.exists_subset_card_eq (show k - s ≤ (Aset r \ (x.val ∩ Aset r)).card by
      rw [hcardA]; omega)
    let y := mkVert r tA Q (htA_sub.trans Finset.sdiff_subset) hQsub (by
      rw [htA_card, hQc]; omega)
    refine ⟨y, Or.inr (mkVert_inter_I r _ _ _ _ _), ?_⟩
    change Disjoint x.val y.val
    rw [mkVert_disjoint_iff r]
    refine ⟨?_, ?_⟩
    · rw [mkVert_inter_A]; exact disjoint_sdiff_self_right.mono_right htA_sub
    · rw [mkVert_inter_I]
      exact (disjoint_sdiff_self_right.mono_right hQx).mono_left Finset.inter_subset_left

/-! ### Full routing theorem for any schedule satisfying condition (1) -/

/-- Row eligibility condition (1) for a given `(s, k, j)`. -/
def condOne (s k j : ℕ) : Prop :=
  let d := dCount k s
  let p := if lowIdx s j < highIdx s (k - j) then j else k - j + s
  let h := idxOf s k j + 3
  2 ^ (h - 2) * d ≤ Nat.choose p s * (d - Nat.choose (p - s) s)

/-- Helper: execute all level-0 pairs on side `Q` and side `R` into their groups,
preserving every intermediate vertex untouched. -/
theorem push_level0 {k s : ℕ} (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hp : (Q, R) ∈ LinkSet r s)
    (C : Board (KneserV (2 * k + s) k)) (B0 : Board (KneserV (2 * k + s) k))
    (hB0_ok : ∀ x, 0 < B0 x → idxOf s k (jval r x) = 0 ∧ (eligToward r Q R x ∨ eligToward r R Q x))
    (hsub : leBoard (addBoard B0 B0) C) :
    ∃ D : Board (KneserV (2 * k + s) k),
      Reach (kneserGraph (2 * k + s) k (by omega)) C D ∧
      stock r D Q + stock r D R = stock r C Q + stock r C R + mass B0 ∧
      (∀ z, isInter r (Q, R) z → D z = C z) := by
  have ⟨hmem, hdj⟩ := Finset.mem_filter.mp hp
  have ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
  have hRQ : (R, Q) ∈ LinkSet r s :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdj.symm⟩
  have hQneR : Q ≠ R := by
    intro heq
    have hdQ : Disjoint Q Q := heq ▸ hdj
    have h0 : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun a ha => Finset.disjoint_left.mp hdQ ha ha)
    have hqc := (Finset.mem_powersetCard.mp hQ).2
    rw [h0, Finset.card_empty] at hqc; omega
  induction hn : mass B0 using Nat.strongRecOn generalizing B0 C with
  | ind n ih =>
    by_cases hex : ∃ x, 0 < B0 x
    · obtain ⟨x, hx⟩ := hex
      obtain ⟨B', hB'⟩ := rem hx
      have hxb := hB0_ok x hx
      have hex_y : ∃ y, (inGroup r Q y ∨ inGroup r R y) ∧
          (kneserGraph (2 * k + s) k (by omega)).Adj x y := by
        rcases hxb.2 with h1 | h2
        · obtain ⟨y, hy, ha⟩ := level0_to_group hs hk2 r hp hxb.1 h1
          exact ⟨y, Or.inl hy, ha⟩
        · obtain ⟨y, hy, ha⟩ := level0_to_group hs hk2 r hRQ hxb.1 h2
          exact ⟨y, Or.inr hy, ha⟩
      obtain ⟨y, hy_grp, hadj⟩ := hex_y
      have hcx : 2 ≤ C x := by
        have := hsub x; rw [hB'] at this; simp [plus, addBoard, single] at this; omega
      let C1 : Board (KneserV (2 * k + s) k) :=
        fun v => if v = x then C x - 2 else if v = y then C y + 1 else C v
      have hne_xy : x ≠ y := (kneserGraph (2 * k + s) k (by omega)).ne_of_adj hadj
      have hstep : Step (kneserGraph (2 * k + s) k (by omega)) C C1 :=
        ⟨x, y, hadj, hcx, by simp [C1], by simp [C1, hne_xy.symm], fun z h1 h2 => by simp [C1, h1, h2]⟩
      have hx_loose : isLoose r x := by
        rcases hxb.2 with h1 | h2
        · exact h1.1
        · exact h2.1
      have hx_not_Q : ¬ inGroup r Q x := fun h => hx_loose.2 ⟨Q, hQ, h⟩
      have hx_not_R : ¬ inGroup r R x := fun h => hx_loose.2 ⟨R, hR, h⟩
      have hstock_step : stock r C1 Q + stock r C1 R = stock r C Q + stock r C R + 1 := by
        have bump : ∀ S ∈ GateSet r s, ¬ inGroup r S x →
            stock r C1 S = stock r C S + if inGroup r S y then 1 else 0 := by
          intro S _ hnx
          by_cases hny : inGroup r S y
          · rw [if_pos hny]
            have hm : y ∈ Finset.univ.filter (inGroup r S) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ y, hny⟩
            unfold stock
            rw [← Finset.add_sum_erase _ C1 hm, ← Finset.add_sum_erase _ C hm]
            have hrest : ∑ v ∈ (Finset.univ.filter (inGroup r S)).erase y, C1 v =
                ∑ v ∈ (Finset.univ.filter (inGroup r S)).erase y, C v := by
              apply Finset.sum_congr rfl
              intro v hv
              have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
              have hvx : v ≠ x := fun h => hnx (h ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2)
              simp [C1, hvx, hvy]
            rw [hrest]; simp [C1, hne_xy.symm]; omega
          · rw [if_neg hny, Nat.add_zero]
            unfold stock
            apply Finset.sum_congr rfl
            intro v hv
            have hvS := (Finset.mem_filter.mp hv).2
            have hvx : v ≠ x := fun h => hnx (h ▸ hvS)
            have hvy : v ≠ y := fun h => hny (h ▸ hvS)
            simp [C1, hvx, hvy]
        rw [bump Q hQ hx_not_Q, bump R hR hx_not_R]
        rcases hy_grp with hyQ | hyR
        · have hnyR : ¬ inGroup r R y := fun h => hQneR (inGroup_unique hs (by omega) r hQ hR hyQ h)
          simp [hyQ, hnyR]; omega
        · have hnyQ : ¬ inGroup r Q y := fun h => hQneR (inGroup_unique hs (by omega) r hQ hR h hyR)
          simp [hyR, hnyQ]; omega
      have hinter_step : ∀ z, isInter r (Q, R) z → C1 z = C z := by
        intro z hz
        have hzl := isInter_isLoose hs hk2 r hp hz
        have hzy : z ≠ y := by
          rintro rfl
          rcases hy_grp with hyQ | hyR
          · exact hzl.2 ⟨Q, hQ, hyQ⟩
          · exact hzl.2 ⟨R, hR, hyR⟩
        have hzx : z ≠ x := by
          rintro rfl
          have hne := isInter_not_elig hs hk2 r hp hz
          rcases hxb.2 with h1 | h2
          · exact hne.1 h1
          · exact hne.2 h2
        simp [C1, hzx, hzy]
      have hB'_ok : ∀ v, 0 < B' v → idxOf s k (jval r v) = 0 ∧ (eligToward r Q R v ∨ eligToward r R Q v) :=
        fun v hv => hB0_ok v (by rw [hB']; exact Nat.lt_of_lt_of_le hv (plus_le B' x v))
      have hsub' : leBoard (addBoard B' B') C1 := by
        intro v
        have hv := hsub v; rw [hB'] at hv
        by_cases hvx : v = x
        · subst hvx; simp [C1, plus, addBoard, single] at hv ⊢; omega
        · by_cases hvy : v = y
          · subst hvy; simp [C1, hvx, plus, addBoard, single] at hv ⊢; omega
          · simp [C1, hvx, hvy, plus, addBoard, single] at hv ⊢; omega
      have hmass_B' : mass B' < n := by rw [← hn, hB', plus_mass]; omega
      obtain ⟨D, hreach, hst, hi⟩ := ih (mass B') hmass_B' C1 B' hB'_ok hsub' rfl
      refine ⟨D, reach_trans (reach_step hstep) hreach, ?_, fun z hz => (hi z hz).trans (hinter_step z hz)⟩
      rw [hst, hstock_step]
      have hmn : mass B' + 1 = n := by rw [← hn, hB', plus_mass]
      omega
    · have h0 := zeroBoard hex
      subst h0
      exact ⟨C, reach_refl C, by rw [← hn, mass_zero, Nat.add_zero], fun _ _ => rfl⟩

/-- Master level-sweep theorem: given any `s ≥ 2`, `k ≥ 2s + 2`, if condition (1) holds for
every `s < j < k`, then `K(2k+s, k)` is Class 0 at every root. -/
theorem layer_route_class_zero {k s : ℕ} (hs : 2 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (hcond : ∀ j, s < j → j < k → condOne s k j) :
    IsClassZero (kneserGraph (2 * k + s) k (by omega)) := by
  intro r
  apply isClassZeroAt_of_upper
  intro C hmass
  by_contra hmiss_neg
  have hmiss : Miss (kneserGraph (2 * k + s) k (by omega)) C r := hmiss_neg
  have hcr : C r = 0 := miss_root_zero hmiss
  let d := dCount k s
  have hd_pos : 0 < d := Nat.choose_pos (by omega)
  let N := 2 * k + 4 -- strictly above every possible `idxOf s k j`
  -- Define per-level sets and counts
  let isLevel (i : ℕ) (x : KneserV (2 * k + s) k) : Prop :=
    isLoose r x ∧ idxOf s k (jval r x) = i
  let zLev (i : ℕ) : ℕ :=
    (Finset.univ.filter (fun x => isLevel i x ∧ C x % 2 = 0)).card
  let aLev (i : ℕ) : ℕ :=
    ∑ x ∈ Finset.univ.filter (isLevel i), C x / 2
  let links := LinkSet r s
  let initPairs (i : ℕ) (p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))) : ℕ :=
    ∑ x ∈ Finset.univ.filter (fun x => isLevel i x ∧ (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)),
      C x / 2
  -- Prove existence of level-by-level legal play on each link `p`
  have hex_play : ∀ p ∈ links,
      ∃ (t e : ℕ → ℕ),
        (∀ i, i < N →
          choiceOf s i * (t (i + 1) + 2 * initPairs i p) ≤ 2 * choiceOf s i * t i + e i) ∧
        (∀ i, i < N →
          e i ≤ (Finset.univ.filter (fun y =>
            isLevel i y ∧ s < jval r y ∧ (eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y) ∧ C y % 2 = 0)).card) ∧
        stock r C p.1 + stock r C p.2 + t 0 ≤
          quota r p.1 + quota r p.2 +
          2 * (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card := by
    intro p hp
    -- Build the sequence of boards inductively from level N down to level 0
    let eligL (i : ℕ) (x : KneserV (2 * k + s) k) : Prop :=
      isLevel i x ∧ (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)
    -- Construct `t i, e i` and the remaining board `cur` by downward induction on `m = N - i`
    have hdown : ∀ m : ℕ, m ≤ N →
        ∃ (t e : ℕ → ℕ) (B : Board (KneserV (2 * k + s) k)) (Cend : Board (KneserV (2 * k + s) k)),
          Reach (kneserGraph (2 * k + s) k (by omega)) C Cend ∧
          (∀ x, ¬ eligL (N - m) x → B x = 0) ∧
          (∀ x, eligL (N - m) x → 2 * B x ≤ Cend x) ∧
          (∀ i, i < N - m → ∀ x, eligL i x → Cend x = C x) ∧
          (∀ x, inGroup r p.1 x ∨ inGroup r p.2 x → Cend x = C x) ∧
          (∀ z, isInter r p z → Cend z = C z) ∧
          mass B = t (N - m) ∧
          (∀ i, N - m ≤ i → i < N →
            choiceOf s i * (t (i + 1) + 2 * initPairs i p) ≤ 2 * choiceOf s i * t i + e i) ∧
          (∀ i, N - m ≤ i → i < N →
            e i ≤ (Finset.univ.filter (fun y => eligL i y ∧ s < jval r y ∧ C y % 2 = 0)).card) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, C, reach_refl C,
          fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl, by simp [mass_zero],
          fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩
      | succ m ih =>
        intro hm
        obtain ⟨t, e, B, Cend, hreach, hBsupp, hBle, hCbelow, hCgrp, hCinter, hBmass, hstep_ineq, he_ineq⟩ :=
          ih (by omega)
        set i := N - (m + 1)
        have hi_succ : i + 1 = N - m := by omega
        rw [← hi_succ] at hBsupp hBle hCbelow hBmass hstep_ineq he_ineq
        let W : KneserV (2 * k + s) k → KneserV (2 * k + s) k → Prop := moveRel r p.1 p.2 i
        have hW_edge : ∀ x y, W x y → (kneserGraph (2 * k + s) k (by omega)).Adj x y :=
          fun _ _ h => h.1
        have hW_enough : enough W B (choiceOf s i) := by
          intro x hx
          have hx_el : eligL (i + 1) x := by
            by_contra h; exact absurd (hBsupp x h) (Nat.ne_of_gt hx)
          rcases hx_el with ⟨⟨hlx, hix⟩, helig_x⟩
          have hjs_x : s < jval r x := by
            rcases (isLoose_iff_jval (by omega) (by omega) r x).mp hlx with ⟨_, hlt⟩ | ⟨hgt, _⟩
            · have : idxOf s k (jval r x) = 0 := by simp [idxOf, hlt]
              omega
            · exact hgt
          have hjk_x : jval r x < k := by
            rcases (isLoose_iff_jval (by omega) (by omega) r x).mp hlx with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
          have hcard : choiceOf s i ≤ size (W x) := by
            unfold size
            rcases table_classify (by omega) hjs_x hjk_x with ⟨_, hlow, hix'⟩ | ⟨_, hhigh, hix'⟩
            · have hia : i = 2 * lowIdx s (jval r x) - 1 - 1 := by omega
              rcases helig_x with hQ | hR
              · have := low_enough_dests (by omega) hk2 r hp hlow hQ
                rwa [← hia] at this
              · have hswap : (p.2, p.1) ∈ LinkSet r s :=
                  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2,
                     (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
                    (Finset.mem_filter.mp hp).2.symm⟩
                have h := low_enough_dests (by omega) hk2 r hswap hlow hR
                rw [← hia] at h
                refine le_trans h (Finset.card_le_card ?_)
                intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                obtain ⟨ha, hl1, hl2, hgt_y, h1, h2, hor⟩ := hy
                exact ⟨ha, hl1, hl2, hgt_y, h1, h2, hor.symm⟩
            · have ha2 : 2 ≤ highIdx s (k - jval r x) := by omega
              have hia : i = 2 * highIdx s (k - jval r x) - 3 := by omega
              rcases helig_x with hQ | hR
              · have := high_enough_dests (by omega) hk2 ha2 r hp hhigh hQ
                rwa [← hia] at this
              · have hswap : (p.2, p.1) ∈ LinkSet r s :=
                  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2,
                     (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
                    (Finset.mem_filter.mp hp).2.symm⟩
                have h := high_enough_dests (by omega) hk2 ha2 r hswap hhigh hR
                rw [← hia] at h
                refine le_trans h (Finset.card_le_card ?_)
                intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                obtain ⟨ha, hl1, hl2, hgt_y, h1, h2, hor⟩ := hy
                exact ⟨ha, hl1, hl2, hgt_y, h1, h2, hor.symm⟩
          exact hcard
        let Ci : Board (KneserV (2 * k + s) k) := fun x => if eligL i x then C x else 0
        have hpairCi : pairSum Ci = initPairs i p := by
          unfold pairSum initPairs
          calc ∑ v : KneserV (2 * k + s) k, Ci v / 2
              = ∑ v : KneserV (2 * k + s) k, if eligL i v then C v / 2 else 0 := by
                apply Finset.sum_congr rfl; intro v _; by_cases h : eligL i v <;> simp [Ci, h]
            _ = ∑ x ∈ Finset.univ.filter (eligL i), C x / 2 := (Finset.sum_filter _ _).symm
        obtain ⟨D, hreachD, hDsupp, hround⟩ :=
          legal_rounding (G := kneserGraph (2 * k + s) k (by omega)) Ci (choiceOf_pos (by omega)) hW_enough hW_edge
        -- Split Cend into `Ci + 2B + Rest`
        let Rest : Board (KneserV (2 * k + s) k) := fun x => Cend x - (Ci x + 2 * B x)
        have hsplit : addBoard (addBoard Ci (addBoard B B)) Rest = Cend := by
          funext x
          have hdisj : ¬ (eligL i x ∧ eligL (i + 1) x) := by
            rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; omega
          by_cases h1 : eligL i x
          · have h2 : ¬ eligL (i + 1) x := fun h => hdisj ⟨h1, h⟩
            have hBx : B x = 0 := hBsupp x h2
            have hCx : Cend x = C x := hCbelow i (by omega) x h1
            simp [addBoard, Rest, Ci, h1, hBx, hCx]
          · by_cases h2 : eligL (i + 1) x
            · have := hBle x h2
              simp [addBoard, Rest, Ci, h1]; omega
            · have hBx : B x = 0 := hBsupp x h2
              simp [addBoard, Rest, Ci, h1, hBx]
        let Cnext := addBoard (addBoard Ci D) Rest
        have hreach_step : Reach (kneserGraph (2 * k + s) k (by omega)) Cend Cnext := by
          rw [← hsplit]
          exact reach_add_right Rest hreachD
        let Bnext : Board (KneserV (2 * k + s) k) := fun x => if eligL i x then (Ci x + D x) / 2 else 0
        have hBnext_supp : ∀ x, ¬ eligL i x → Bnext x = 0 := fun x hx => by simp [Bnext, hx]
        have hBnext_le : ∀ x, eligL i x → 2 * Bnext x ≤ Cnext x := by
          intro x hx
          simp [Bnext, Cnext, addBoard, hx]; omega
        have hBnext_mass : mass Bnext = pairSum (addBoard Ci D) := by
          unfold mass pairSum
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : eligL i x
          · simp [Bnext, addBoard, hx]
          · have hDx : D x = 0 := by
              by_contra h
              obtain ⟨z, _, hw⟩ := hDsupp x (Nat.pos_of_ne_zero h)
              exact hx ⟨⟨hw.2.2.1, hw.2.2.2.2.2.1⟩, hw.2.2.2.2.2.2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
            simp [Bnext, Ci, addBoard, hx, hDx]
        have hD_only_i : ∀ x, ¬ eligL i x → D x = 0 := by
          intro x hx; by_contra h
          obtain ⟨z, _, hw⟩ := hDsupp x (Nat.pos_of_ne_zero h)
          exact hx ⟨⟨hw.2.2.1, hw.2.2.2.2.2.1⟩, hw.2.2.2.2.2.2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
        have hCnext_below : ∀ j, j < i → ∀ x, eligL j x → Cnext x = C x := by
          intro j hj x hx
          have hnoti : ¬ eligL i x := fun h => by have := hx.1.2; have := h.1.2; omega
          have hnoti1 : ¬ eligL (i + 1) x := fun h => by have := hx.1.2; have := h.1.2; omega
          simp [Cnext, Rest, Ci, addBoard, hnoti, hBsupp x hnoti1, hD_only_i x hnoti, hCbelow j (by omega) x hx]
        have hCnext_grp : ∀ x, inGroup r p.1 x ∨ inGroup r p.2 x → Cnext x = C x := by
          intro x hx
          have hnot_loose : ¬ isLoose r x := by
            rcases hx with h1 | h2
            · exact fun h => h.2 ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, h1⟩
            · exact fun h => h.2 ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2, h2⟩
          have hnoti : ¬ eligL i x := fun h => hnot_loose h.1.1
          have hnoti1 : ¬ eligL (i + 1) x := fun h => hnot_loose h.1.1
          simp [Cnext, Rest, Ci, addBoard, hnoti, hBsupp x hnoti1, hD_only_i x hnoti, hCgrp x hx]
        have hCnext_inter : ∀ z, isInter r p z → Cnext z = C z := by
          intro z hz
          have hne := isInter_not_elig (by omega) hk2 r hp hz
          have hnoti : ¬ eligL i z := fun h => h.2.elim hne.1 hne.2
          have hnoti1 : ¬ eligL (i + 1) z := fun h => h.2.elim hne.1 hne.2
          simp [Cnext, Rest, Ci, addBoard, hnoti, hBsupp z hnoti1, hD_only_i z hnoti, hCinter z hz]
        have hbud : budget W B Ci ≤ (Finset.univ.filter (fun y => eligL i y ∧ s < jval r y ∧ C y % 2 = 0)).card := by
          unfold budget size
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          obtain ⟨⟨x, _, hw⟩, hev⟩ := hy
          have hyl : eligL i y := ⟨⟨hw.2.2.1, hw.2.2.2.2.2.1⟩, hw.2.2.2.2.2.2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
          exact ⟨hyl, hw.2.2.2.1, by simpa [Ci, hyl] using hev⟩
        let t' : ℕ → ℕ := fun j => if j = i then mass Bnext else t j
        let e' : ℕ → ℕ := fun j => if j = i then budget W B Ci else e j
        refine ⟨t', e', Bnext, Cnext, reach_trans hreach hreach_step, hBnext_supp, hBnext_le,
          hCnext_below, hCnext_grp, hCnext_inter, by simp [t'], ?_, ?_⟩
        · intro j hj1 hj2
          by_cases hji : j = i
          · subst hji
            simp only [t', e', ↓reduceIte, show i + 1 ≠ i by omega]
            rw [hBnext_mass, ← hBmass, ← hpairCi]
            exact hround
          · have hjge : i + 1 ≤ j := by omega
            simp only [t', e', hji, ↓reduceIte, show j + 1 ≠ i by omega]
            exact hstep_ineq j hjge hj2
        · intro j hj1 hj2
          by_cases hji : j = i
          · subst hji; simpa [e'] using hbud
          · simp only [e', hji, ↓reduceIte]; exact he_ineq j (by omega) hj2
    obtain ⟨t, e, B0, Cend, hreach, hB0supp, hB0le, _, hCgrp, hCinter, hB0mass, hstep, he⟩ :=
      hdown N (le_refl N)
    simp only [Nat.sub_self] at hB0supp hB0le hB0mass hstep he
    have hB0_ok : ∀ x, 0 < B0 x → idxOf s k (jval r x) = 0 ∧ (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x) := by
      intro x hx
      by_contra h
      have hne : ¬ (isLoose r x ∧ idxOf s k (jval r x) = 0 ∧ (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)) :=
        fun ⟨_, h1, h2⟩ => h ⟨h1, h2⟩
      exact absurd (hB0supp x (fun ⟨⟨_, h1⟩, h2⟩ => h ⟨h1, h2⟩)) (Nat.ne_of_gt hx)
    have hsub0 : leBoard (addBoard B0 B0) Cend := by
      intro x
      by_cases hx : isLevel 0 x ∧ (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)
      · have := hB0le x hx; simp [addBoard]; omega
      · have := hB0supp x hx; simp [addBoard, this]
    obtain ⟨Dfin, hreachFin, hstFin, hIntFin⟩ := push_level0 (by omega) hk2 r hp Cend B0 hB0_ok hsub0
    have hmissFin : Miss (kneserGraph (2 * k + s) k (by omega)) Dfin r :=
      miss_of_reach hmiss (reach_trans hreach hreachFin)
    have hcmp := group_compare_bound (by omega) (by omega) hk2 r hp hmissFin
    have hst_eq : stock r Cend p.1 = stock r C p.1 ∧ stock r Cend p.2 = stock r C p.2 := by
      constructor
      · apply Finset.sum_congr rfl; intro x hx; exact hCgrp x (Or.inl (Finset.mem_filter.mp hx).2)
      · apply Finset.sum_congr rfl; intro x hx; exact hCgrp x (Or.inr (Finset.mem_filter.mp hx).2)
    have hInt_eq : (Finset.univ.filter (fun z => isInter r p z ∧ Dfin z % 2 = 0)).card =
        (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card := by
      congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hz, hev⟩; exact ⟨hz, by rwa [← hCinter z hz, ← hIntFin z hz]⟩
      · rintro ⟨hz, hev⟩; exact ⟨hz, by rwa [hIntFin z hz, hCinter z hz]⟩
    refine ⟨t, e, fun i hi => hstep i (Nat.zero_le _) hi, fun i hi => ?_, ?_⟩
    · have := he i (Nat.zero_le _) hi
      convert this using 2
      ext y; simp [eligL, and_assoc, and_left_comm]
    · rw [← hst_eq.1, ← hst_eq.2, ← hInt_eq, ← hB0mass]
      omega
  -- Choose `t p`, `e p` for each `p ∈ links`
  choose tFn eFn htFn heFn hgrpFn using fun (p : links) => hex_play p.1 p.2
  let t (i : ℕ) (p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))) : ℕ :=
    if h : p ∈ links then tFn ⟨p, h⟩ i else 0
  let e (i : ℕ) (p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))) : ℕ :=
    if h : p ∈ links then eFn ⟨p, h⟩ i else 0
  -- Verify `level_bound` hypotheses
  have hcopies : ∀ i, i < N → (4 * d * 2 ^ i) * aLev i ≤ ∑ p ∈ links, initPairs i p := by
    intro i _
    have hswap : ∑ p ∈ links, initPairs i p =
        ∑ x ∈ Finset.univ.filter (isLevel i),
          (links.filter (fun p => eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)).card * (C x / 2) := by
      unfold initPairs
      calc ∑ p ∈ links, ∑ x ∈ Finset.univ.filter (fun x => isLevel i x ∧
              (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)), C x / 2
          = ∑ p ∈ links, ∑ x ∈ Finset.univ.filter (isLevel i),
              if (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x) then C x / 2 else 0 := by
            apply Finset.sum_congr rfl; intro p _
            calc ∑ x ∈ Finset.univ.filter (fun x => isLevel i x ∧
                    (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x)), C x / 2
                = ∑ x ∈ (Finset.univ.filter (isLevel i)).filter
                    (fun x => eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x), C x / 2 := by
                  congr 1; ext x; simp [Finset.mem_filter, and_assoc]
              _ = ∑ x ∈ Finset.univ.filter (isLevel i),
                    if (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x) then C x / 2 else 0 :=
                  Finset.sum_filter _ _
        _ = ∑ x ∈ Finset.univ.filter (isLevel i),
              ∑ p ∈ links, if (eligToward r p.1 p.2 x ∨ eligToward r p.2 p.1 x) then C x / 2 else 0 :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro x _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap, show (4 * d * 2 ^ i) * aLev i =
      ∑ x ∈ Finset.univ.filter (isLevel i), (4 * d * 2 ^ i) * (C x / 2) by
        unfold aLev; rw [Finset.mul_sum]]
    apply Finset.sum_le_sum
    intro x hx
    apply Nat.mul_le_mul_right
    obtain ⟨hlx, hix⟩ := (Finset.mem_filter.mp hx).2
    rcases (isLoose_iff_jval (by omega) (by omega) r x).mp hlx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi0 : i = 0 := by rw [← hix]; simp [idxOf, h2]
      rw [hi0]; simp only [pow_zero, mul_one]
      exact elig_direct_both_sides_ge (by omega) (by omega) r hlx ⟨h1, h2⟩
    · rw [elig_both_sides_count (by omega) (by omega) r hlx h1]
      have hc := hcond (jval r x) h1 h2
      unfold condOne at hc
      have hPeq : (Pset r x).card = if lowIdx s (jval r x) < highIdx s (k - jval r x) then jval r x else k - jval r x + s := by
        by_cases hcmp : lowIdx s (jval r x) < highIdx s (k - jval r x)
        · rw [if_pos hcmp, Pset_card_low r x (by omega) h1 hcmp]
        · rw [if_neg hcmp, Pset_card_high r x (by omega) h1 hcmp]
      rw [← hPeq] at hc
      have hpow : 4 * d * 2 ^ i = 2 * (2 ^ (idxOf s k (jval r x) + 3 - 2) * d) := by
        rw [hix]
        have : i + 3 - 2 = i + 1 := by omega
        rw [this, Nat.pow_succ]; ring
      rw [hpow]; linarith
  have hloss : ∀ i, i < N → ∑ p ∈ links, e i p ≤ choiceOf s i * (2 * d * zLev i) := by
    intro i hi
    calc ∑ p ∈ links, e i p
        ≤ ∑ p ∈ links, (Finset.univ.filter (fun y =>
            isLevel i y ∧ s < jval r y ∧ (eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y) ∧ C y % 2 = 0)).card := by
          apply Finset.sum_le_sum; intro p hp
          simpa [e, hp] using heFn ⟨p, hp⟩ i hi
      _ = ∑ y ∈ Finset.univ.filter (fun y => isLevel i y ∧ s < jval r y ∧ C y % 2 = 0),
            (links.filter (fun p => eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y)).card := by
          calc ∑ p ∈ links, (Finset.univ.filter (fun y =>
                  isLevel i y ∧ s < jval r y ∧ (eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y) ∧ C y % 2 = 0)).card
              = ∑ p ∈ links, ∑ y ∈ Finset.univ.filter (fun y => isLevel i y ∧ s < jval r y ∧ C y % 2 = 0),
                  if (eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y) then 1 else 0 := by
                apply Finset.sum_congr rfl; intro p _
                rw [Finset.card_filter, Finset.sum_filter]
                apply Finset.sum_congr rfl; intro y _
                by_cases h1 : isLevel i y ∧ s < jval r y ∧ C y % 2 = 0 <;>
                  by_cases h2 : eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y <;> simp [h1, h2]
            _ = ∑ y ∈ Finset.univ.filter (fun y => isLevel i y ∧ s < jval r y ∧ C y % 2 = 0),
                  ∑ p ∈ links, if (eligToward r p.1 p.2 y ∨ eligToward r p.2 p.1 y) then 1 else 0 :=
                Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro y _; rw [Finset.card_filter]
      _ ≤ ∑ _y ∈ Finset.univ.filter (fun y => isLevel i y ∧ s < jval r y ∧ C y % 2 = 0),
            (2 * d * choiceOf s i) := by
          apply Finset.sum_le_sum; intro y hy
          have ⟨⟨hly, hiy⟩, hgt, _⟩ := (Finset.mem_filter.mp hy).2
          have hlt : jval r y < k := by
            rcases (isLoose_iff_jval (by omega) (by omega) r y).mp hly with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          apply recipient_multiplicity (by omega) (by omega) r hgt
          rcases table_classify (by omega) hgt hlt with ⟨hcmp, ⟨_, _, hj2, _⟩, hieq⟩ | ⟨hcmp, ⟨_, _, hb2, _⟩, hieq⟩
          · rw [Pset_card_low r y (by omega) hgt hcmp]
            unfold choiceOf
            have : i / 2 + 2 = lowIdx s (jval r y) + 1 := by omega
            rw [this]; exact Nat.choose_le_choose s hj2
          · rw [Pset_card_high r y (by omega) hgt (by omega)]
            unfold choiceOf
            have : i / 2 + 2 = highIdx s (k - jval r y) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]; exact Nat.choose_le_choose s (by omega)
      _ ≤ ∑ _y ∈ Finset.univ.filter (fun y => isLevel i y ∧ C y % 2 = 0),
            (2 * d * choiceOf s i) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨hy.1, hy.2.2⟩
          · intro _ _ _; exact Nat.zero_le _
      _ = choiceOf s i * (2 * d * zLev i) := by
          rw [Finset.sum_const, smul_eq_mul]; unfold zLev; ring
  -- Apply `level_bound` and `order_control`
  have hroute : ∀ i, i < N → ∀ p ∈ links,
      choiceOf s i * (t (i + 1) p + 2 * initPairs i p) ≤ 2 * choiceOf s i * t i p + e i p := by
    intro i hi p hp; simpa [t, e, hp] using htFn ⟨p, hp⟩ i hi
  have hsweeps := level_bound (d := d) links initPairs t e aLev zLev (choiceOf s) N
    (fun _ _ => choiceOf_pos (by omega)) hroute hcopies hloss
  have hgroups : 2 * d * (∑ x ∈ Finset.univ.filter (inAnyGroup r), C x) + ∑ p ∈ links, t 0 p ≤
      2 * d * (Finset.univ.filter (inAnyGroup r)).card +
      d * (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card := by
    have hsum : ∑ p ∈ links, (stock r C p.1 + stock r C p.2 + t 0 p) ≤
        ∑ p ∈ links, (quota r p.1 + quota r p.2 +
          2 * (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card) :=
      Finset.sum_le_sum (fun p hp => by simpa [t, hp] using hgrpFn ⟨p, hp⟩)
    have hsum' : (∑ p ∈ links, (stock r C p.1 + stock r C p.2)) + ∑ p ∈ links, t 0 p ≤
        (∑ p ∈ links, (quota r p.1 + quota r p.2)) +
          2 * ∑ p ∈ links, (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card := by
      have hl : ∑ p ∈ links, (stock r C p.1 + stock r C p.2 + t 0 p) =
          (∑ p ∈ links, (stock r C p.1 + stock r C p.2)) + ∑ p ∈ links, t 0 p :=
        Finset.sum_add_distrib
      have hr : ∑ p ∈ links, (quota r p.1 + quota r p.2 +
          2 * (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card) =
          (∑ p ∈ links, (quota r p.1 + quota r p.2)) +
          2 * ∑ p ∈ links, (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    rw [show ∑ p ∈ links, (stock r C p.1 + stock r C p.2) = 2 * d * ∑ Q ∈ GateSet r s, stock r C Q
        from sum_links_stock r (stock r C)] at hsum'
    rw [show ∑ p ∈ links, (quota r p.1 + quota r p.2) = 2 * d * ∑ Q ∈ GateSet r s, quota r Q
        from sum_links_stock r (quota r)] at hsum'
    rw [sum_groups_eq (by omega) (by omega) r C] at hsum'
    have hq_eq : ∑ Q ∈ GateSet r s, quota r Q = (Finset.univ.filter (inAnyGroup r)).card := by
      have := sum_groups_eq (by omega) (by omega) r (fun _ => 1)
      simpa [stock, quota] using this
    rw [hq_eq] at hsum'
    have hinter := sum_links_even_inter (by omega) hk2 r C
    have hDle := two_DCount_le_dCount (by omega) hk2
    have h2 : 2 * ∑ p ∈ links, (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card ≤
        d * (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card := by
      calc 2 * ∑ p ∈ links, (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card
          ≤ 2 * (DCount s * (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card) :=
            Nat.mul_le_mul_left 2 hinter
        _ = (2 * DCount s) * (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card := by ring
        _ ≤ d * (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card :=
            Nat.mul_le_mul_right _ hDle
    omega
  have hidx_all : ∀ x : KneserV (2 * k + s) k, isLoose r x → idxOf s k (jval r x) < N := by
    intro x hl
    rcases (isLoose_iff_jval (by omega) (by omega) r x).mp hl with ⟨_, hlt⟩ | ⟨hgt, hlt⟩
    · simp [idxOf, hlt, N]
    · rcases table_classify (by omega) hgt hlt with ⟨_, ⟨_, hj1, _, _⟩, hieq⟩ | ⟨_, ⟨_, hb1, _, _⟩, hieq⟩
      · rw [hieq]; have : lowIdx s (jval r x) ≤ k := by nlinarith
        omega
      · rw [hieq]; have : highIdx s (k - jval r x) ≤ k := by nlinarith
        omega
  have hspan_eq : ∀ (f : ℕ → ℕ) (a n : ℕ), span f a n = ∑ i ∈ Finset.range n, f (a + i) := by
    intro f a n
    induction n generalizing a with
    | zero => simp [span]
    | succ n ih =>
      rw [span, ih (a + 1), Finset.sum_range_succ']
      simp [add_assoc, add_comm, add_left_comm]
  have hspan_a : span aLev 0 N = ∑ x ∈ Finset.univ.filter (isLoose r), C x / 2 := by
    rw [hspan_eq]
    simp only [Nat.zero_add, aLev]
    have hf := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (isLoose r)) (t := Finset.range N)
      (g := fun x => idxOf s k (jval r x))
      (fun x hx => Finset.mem_range.mpr (hidx_all x (Finset.mem_filter.mp hx).2))
      (fun x => C x / 2)
    rw [← hf]
    apply Finset.sum_congr rfl
    intro i _
    congr 1; ext x; simp [isLevel, Finset.mem_filter]
  have hspan_z : span zLev 0 N ≤ (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card := by
    rw [hspan_eq]
    simp only [Nat.zero_add, zLev]
    have h1 : (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card =
        ∑ i ∈ Finset.range N, (Finset.univ.filter (fun x => isLevel i x ∧ C x % 2 = 0)).card := by
      have heq := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0))
        (t := Finset.range N)
        (g := fun x => idxOf s k (jval r x))
        (fun x hx => Finset.mem_range.mpr (hidx_all x (Finset.mem_filter.mp hx).2.1))
        (fun _ => (1 : ℕ))
      simpa [Finset.sum_const, smul_eq_mul, mul_one, isLevel, Finset.filter_filter, and_right_comm, and_assoc] using heq.symm
    omega
  have hord := order_control (d := d)
    (B := ∑ x ∈ Finset.univ.filter (inAnyGroup r), C x)
    (Q := (Finset.univ.filter (inAnyGroup r)).card)
    (F := (Finset.univ.filter (isLoose r)).card)
    (E := (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card)
    (P := ∑ x ∈ Finset.univ.filter (isLoose r), C x / 2)
    (T := ∑ p ∈ links, t 0 p)
    hd_pos
    (by
      rw [← hspan_a]
      exact le_trans hsweeps (Nat.add_le_add_left (Nat.mul_le_mul_left d hspan_z) _))
    hgroups
  have hdecomp := mass_decomp_of_miss r (inAnyGroup r) (root_not_inAnyGroup (by omega) (by omega) r) C hcr
  have hE_eq : (Finset.univ.filter (fun v => v ≠ r ∧ ¬ inAnyGroup r v ∧ C v % 2 = 0)).card =
      (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card := by
    congr 1; ext v; simp [isLoose, and_assoc]
  have hL_card : (Finset.univ.filter (fun v => v ≠ r ∧ ¬ inAnyGroup r v)).card =
      (Finset.univ.filter (isLoose r)).card := by
    congr 1; ext v; simp [isLoose]
  have hL_sum : ∑ v ∈ Finset.univ.filter (fun v => v ≠ r ∧ ¬ inAnyGroup r v), C v / 2 =
      ∑ x ∈ Finset.univ.filter (isLoose r), C x / 2 := by
    apply Finset.sum_congr
    · ext v; simp [isLoose]
    · intro _ _; rfl
  have hdecomp' : mass C + (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card =
      (∑ x ∈ Finset.univ.filter (inAnyGroup r), C x) +
      2 * (∑ x ∈ Finset.univ.filter (isLoose r), C x / 2) +
      (Finset.univ.filter (isLoose r)).card := by
    have hG_sum : ∑ v ∈ Finset.univ.filter (inAnyGroup r), C v =
        ∑ x ∈ Finset.univ.filter (inAnyGroup r), C x := rfl
    rw [← hE_eq, ← hL_card, ← hL_sum]
    simpa [hG_sum] using hdecomp
  have hcard_tot : (Finset.univ.filter (inAnyGroup r)).card +
      (Finset.univ.filter (isLoose r)).card = Fintype.card (KneserV (2 * k + s) k) - 1 := by
    have hunion : Finset.univ.filter (inAnyGroup r) ∪ Finset.univ.filter (isLoose r) =
        Finset.univ.erase r := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, isLoose]
      by_cases hvr : v = r
      · subst hvr; simp [root_not_inAnyGroup (by omega) (by omega) v]
      · simp [hvr, em]
    have hdj : Disjoint (Finset.univ.filter (inAnyGroup r)) (Finset.univ.filter (isLoose r)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdj, hunion, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]
  have hpos_card : 1 ≤ Fintype.card (KneserV (2 * k + s) k) :=
    Fintype.card_pos_iff.mpr ⟨r⟩
  omega

end PaperJ2.Routing
