import PebblingBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators Classical

namespace PaperJ2.Shells

variable {k s : ℕ}

/-- Root's ground set `A = r.val` (size `k`). -/
abbrev Aset (r : KneserV (2 * k + s) k) : Finset (Fin (2 * k + s)) := r.val

/-- Complement `I = r.valᶜ` (size `k + s`). -/
abbrev Iset (r : KneserV (2 * k + s) k) : Finset (Fin (2 * k + s)) := r.valᶜ

/-- Outside size `j(x) = |x ∩ I|`. -/
def jval (r x : KneserV (2 * k + s) k) : ℕ := (x.val ∩ Iset r).card

/-- Inside size `b(x) = k - j(x) = |x ∩ A|`. -/
def bval (r x : KneserV (2 * k + s) k) : ℕ := k - jval r x

theorem card_Aset (r : KneserV (2 * k + s) k) : (Aset r).card = k := r.property

theorem card_Iset (r : KneserV (2 * k + s) k) : (Iset r).card = k + s := by
  rw [Iset, Finset.card_compl, Fintype.card_fin, r.property]; omega

theorem card_inter_A_add_I (r x : KneserV (2 * k + s) k) :
    (x.val ∩ Aset r).card + jval r x = k := by
  have h := Finset.card_inter_add_card_sdiff x.val (Aset r)
  rw [x.property] at h
  have heq : x.val \ Aset r = x.val ∩ Iset r := by ext a; simp [Aset, Iset]
  rw [heq] at h
  exact h

theorem card_inter_A (r x : KneserV (2 * k + s) k) : (x.val ∩ Aset r).card = bval r x := by
  have := card_inter_A_add_I r x; unfold bval; omega

theorem jval_le_k (r x : KneserV (2 * k + s) k) : jval r x ≤ k := by
  have := card_inter_A_add_I r x; omega

private theorem card_sdiff_sub {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    (A \ B).card = A.card - B.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

theorem jval_eq_zero_iff (r x : KneserV (2 * k + s) k) : jval r x = 0 ↔ x = r := by
  constructor
  · intro h
    have hemp : x.val ∩ Iset r = ∅ := Finset.card_eq_zero.mp h
    have hsub : x.val ⊆ Aset r := by
      intro a ha
      by_contra hna
      have : a ∈ x.val ∩ Iset r := Finset.mem_inter.mpr ⟨ha, Finset.mem_compl.mpr hna⟩
      simp [hemp] at this
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [x.property, r.property]))
  · rintro rfl
    have h0 : x.val ∩ Iset x = ∅ := by ext a; simp [Iset]
    simp [jval, h0]

/-- Build a Kneser vertex from disjoint subsets `inA ⊆ A` and `inI ⊆ I` of total card `k`. -/
def mkVert (r : KneserV (2 * k + s) k)
    (inA inI : Finset (Fin (2 * k + s)))
    (hA : inA ⊆ Aset r) (hI : inI ⊆ Iset r) (hcard : inA.card + inI.card = k) :
    KneserV (2 * k + s) k :=
  ⟨inA ∪ inI, by
    rw [Finset.card_union_of_disjoint (disjoint_compl_right.mono hA hI), hcard]⟩

theorem mkVert_inter_A (r : KneserV (2 * k + s) k)
    (inA inI : Finset (Fin (2 * k + s)))
    (hA : inA ⊆ Aset r) (hI : inI ⊆ Iset r) (hcard : inA.card + inI.card = k) :
    (mkVert r inA inI hA hI hcard).val ∩ Aset r = inA := by
  ext a
  simp only [mkVert, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨haA | haI, haR⟩
    · exact haA
    · exact absurd haR (Finset.mem_compl.mp (hI haI))
  · intro haA; exact ⟨Or.inl haA, hA haA⟩

theorem mkVert_inter_I (r : KneserV (2 * k + s) k)
    (inA inI : Finset (Fin (2 * k + s)))
    (hA : inA ⊆ Aset r) (hI : inI ⊆ Iset r) (hcard : inA.card + inI.card = k) :
    (mkVert r inA inI hA hI hcard).val ∩ Iset r = inI := by
  ext a
  simp only [mkVert, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨haA | haI, haI'⟩
    · exact absurd (hA haA) (Finset.mem_compl.mp haI')
    · exact haI
  · intro haI; exact ⟨Or.inr haI, hI haI⟩

theorem mkVert_disjoint_iff (r : KneserV (2 * k + s) k)
    (x y : KneserV (2 * k + s) k) :
    Disjoint x.val y.val ↔
      Disjoint (x.val ∩ Aset r) (y.val ∩ Aset r) ∧ Disjoint (x.val ∩ Iset r) (y.val ∩ Iset r) := by
  constructor
  · intro h
    exact ⟨h.mono Finset.inter_subset_left Finset.inter_subset_left,
           h.mono Finset.inter_subset_left Finset.inter_subset_left⟩
  · rintro ⟨hA, hI⟩
    rw [Finset.disjoint_left]
    intro a hx hy
    by_cases ha : a ∈ Aset r
    · exact Finset.disjoint_left.mp hA (Finset.mem_inter.mpr ⟨hx, ha⟩) (Finset.mem_inter.mpr ⟨hy, ha⟩)
    · have haI : a ∈ Iset r := Finset.mem_compl.mpr ha
      exact Finset.disjoint_left.mp hI (Finset.mem_inter.mpr ⟨hx, haI⟩) (Finset.mem_inter.mpr ⟨hy, haI⟩)

/-- `s`-subsets of `I`, indexing the gates of root `r`. -/
def GateSet {k s : ℕ} (r : KneserV (2 * k + s) k) (s' : ℕ) : Finset (Finset (Fin (2 * k + s))) :=
  (Iset r).powersetCard s'

/-- The gate corresponding to an omitted `s`-set `Q ⊆ I`. -/
def gateOf (r : KneserV (2 * k + s) k) (Q : Finset (Fin (2 * k + s)))
    (hQ : Q ∈ GateSet r s) : KneserV (2 * k + s) k :=
  ⟨Iset r \ Q, by
    have hsub : Q ⊆ Iset r := (Finset.mem_powersetCard.mp hQ).1
    have hqc : Q.card = s := (Finset.mem_powersetCard.mp hQ).2
    rw [card_sdiff_sub hsub, card_Iset, hqc]; omega⟩

theorem gateOf_adj_root (hk : 1 ≤ k) (r : KneserV (2 * k + s) k)
    (Q : Finset (Fin (2 * k + s))) (hQ : Q ∈ GateSet r s) :
    (kneserGraph (2 * k + s) k hk).Adj r (gateOf r Q hQ) := by
  change Disjoint (Aset r) (Iset r \ Q)
  exact disjoint_compl_right.mono_right Finset.sdiff_subset

theorem gateOf_jval (r : KneserV (2 * k + s) k)
    (Q : Finset (Fin (2 * k + s))) (hQ : Q ∈ GateSet r s) :
    jval r (gateOf r Q hQ) = k := by
  have heq : (Iset r \ Q) ∩ Iset r = Iset r \ Q :=
    Finset.inter_eq_left.mpr Finset.sdiff_subset
  rw [jval, gateOf, heq, card_sdiff_sub (Finset.mem_powersetCard.mp hQ).1, card_Iset,
    (Finset.mem_powersetCard.mp hQ).2]
  omega

theorem gateOf_inj (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hQ : Q ∈ GateSet r s) (hR : R ∈ GateSet r s)
    (heq : gateOf r Q hQ = gateOf r R hR) : Q = R := by
  have hs : Iset r \ Q = Iset r \ R := congrArg Subtype.val heq
  have hQsub := (Finset.mem_powersetCard.mp hQ).1
  have hRsub := (Finset.mem_powersetCard.mp hR).1
  ext a
  have ha := Finset.ext_iff.mp hs a
  constructor
  · intro haQ
    by_contra haR
    have : a ∈ Iset r \ R := Finset.mem_sdiff.mpr ⟨hQsub haQ, haR⟩
    exact (Finset.mem_sdiff.mp (ha.mpr this)).2 haQ
  · intro haR
    by_contra haQ
    have : a ∈ Iset r \ Q := Finset.mem_sdiff.mpr ⟨hRsub haR, haQ⟩
    exact (Finset.mem_sdiff.mp (ha.mp this)).2 haR

/-- Private vertex of gate `Q`: `x ∩ I = Q`. -/
def isPrivate (r : KneserV (2 * k + s) k) (Q : Finset (Fin (2 * k + s)))
    (x : KneserV (2 * k + s) k) : Prop :=
  x.val ∩ Iset r = Q

theorem isPrivate_jval (r : KneserV (2 * k + s) k) {Q : Finset (Fin (2 * k + s))}
    (hQ : Q ∈ GateSet r s) {x : KneserV (2 * k + s) k} (hx : isPrivate r Q x) :
    jval r x = s := by
  rw [jval, hx, (Finset.mem_powersetCard.mp hQ).2]

theorem isPrivate_adj_gate (hk : 1 ≤ k) (r : KneserV (2 * k + s) k)
    {Q : Finset (Fin (2 * k + s))} (hQ : Q ∈ GateSet r s)
    {x : KneserV (2 * k + s) k} (hx : isPrivate r Q x) :
    (kneserGraph (2 * k + s) k hk).Adj x (gateOf r Q hQ) := by
  change Disjoint x.val (gateOf r Q hQ).val
  rw [mkVert_disjoint_iff r]
  refine ⟨?_, ?_⟩
  · have : (gateOf r Q hQ).val ∩ Aset r = ∅ := by
      ext a
      simp only [gateOf, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      rintro ⟨⟨haI, _⟩, haA⟩
      exact Finset.mem_compl.mp haI haA
    rw [this]; exact Finset.disjoint_empty_right _
  · have h1 : (gateOf r Q hQ).val ∩ Iset r = Iset r \ Q :=
      Finset.inter_eq_left.mpr Finset.sdiff_subset
    rw [hx, h1]
    exact disjoint_sdiff_self_right

/-- Membership in gate `Q`'s group (its gate and its private vertices). -/
def inGroup (r : KneserV (2 * k + s) k) (Q : Finset (Fin (2 * k + s)))
    (x : KneserV (2 * k + s) k) : Prop :=
  x.val = Iset r \ Q ∨ isPrivate r Q x

theorem inGroup_iff_gate_or_priv (r : KneserV (2 * k + s) k)
    {Q : Finset (Fin (2 * k + s))} (hQ : Q ∈ GateSet r s) (x : KneserV (2 * k + s) k) :
    inGroup r Q x ↔ x = gateOf r Q hQ ∨ isPrivate r Q x := by
  simp [inGroup, gateOf, Subtype.ext_iff]

theorem inGroup_unique (_hs : 1 ≤ s) (hk : s < k) (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hQ : Q ∈ GateSet r s) (hR : R ∈ GateSet r s)
    {x : KneserV (2 * k + s) k} (hxQ : inGroup r Q x) (hxR : inGroup r R x) : Q = R := by
  rcases hxQ with hgQ | hpQ <;> rcases hxR with hgR | hpR
  · exact gateOf_inj r hQ hR (Subtype.ext (hgQ.symm.trans hgR))
  · have hj1 : jval r x = k := by
      have : x = gateOf r Q hQ := Subtype.ext hgQ
      rw [this, gateOf_jval]
    have hj2 := isPrivate_jval r hR hpR
    omega
  · have hj1 := isPrivate_jval r hQ hpQ
    have hj2 : jval r x = k := by
      have : x = gateOf r R hR := Subtype.ext hgR
      rw [this, gateOf_jval]
    omega
  · exact hpQ.symm.trans hpR

/-- Membership in some gate's group. -/
def inAnyGroup (r : KneserV (2 * k + s) k) (x : KneserV (2 * k + s) k) : Prop :=
  ∃ Q ∈ GateSet r s, inGroup r Q x

theorem inAnyGroup_iff_jval (r : KneserV (2 * k + s) k) (x : KneserV (2 * k + s) k) :
    inAnyGroup r x ↔ jval r x = s ∨ jval r x = k := by
  constructor
  · rintro ⟨Q, hQ, hg | hp⟩
    · right
      have : x = gateOf r Q hQ := Subtype.ext hg
      rw [this, gateOf_jval]
    · left; exact isPrivate_jval r hQ hp
  · rintro (hsj | hkj)
    · refine ⟨x.val ∩ Iset r, ?_, Or.inr rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hsj⟩
    · have hsubI : x.val ⊆ Iset r := by
        have hA0 : (x.val ∩ Aset r).card = 0 := by
          have := card_inter_A_add_I r x; omega
        have hemp : x.val ∩ Aset r = ∅ := Finset.card_eq_zero.mp hA0
        intro a ha
        by_contra hna
        have hmemA : a ∈ Aset r := by
          by_contra hnaA; exact hna (Finset.mem_compl.mpr hnaA)
        have : a ∈ x.val ∩ Aset r := Finset.mem_inter.mpr ⟨ha, hmemA⟩
        simp [hemp] at this
      let Q := Iset r \ x.val
      have hQ : Q ∈ GateSet r s := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
        rw [card_sdiff_sub hsubI, card_Iset, x.property]; omega
      refine ⟨Q, hQ, Or.inl ?_⟩
      ext a
      simp only [Q, Finset.mem_sdiff]
      constructor
      · intro ha; exact ⟨hsubI ha, fun h => h.2 ha⟩
      · rintro ⟨haI, hna⟩; by_contra hax; exact hna ⟨haI, hax⟩

theorem root_not_inAnyGroup (hs : 1 ≤ s) (hk : 1 ≤ k) (r : KneserV (2 * k + s) k) :
    ¬ inAnyGroup r r := by
  rw [inAnyGroup_iff_jval, (jval_eq_zero_iff r r).mpr rfl]
  omega

/-- Loose vertex: neither root nor in any gate group. -/
def isLoose (r : KneserV (2 * k + s) k) (x : KneserV (2 * k + s) k) : Prop :=
  x ≠ r ∧ ¬ inAnyGroup r x

theorem isLoose_iff_jval (hs : 1 ≤ s) (hsk : s < k) (r x : KneserV (2 * k + s) k) :
    isLoose r x ↔ (1 ≤ jval r x ∧ jval r x < s) ∨ (s < jval r x ∧ jval r x < k) := by
  rw [isLoose, inAnyGroup_iff_jval, not_or]
  have hle := jval_le_k r x
  have h0 : x ≠ r ↔ jval r x ≠ 0 := by
    constructor
    · intro h hj; exact h ((jval_eq_zero_iff r x).mp hj)
    · intro hj h; exact hj ((jval_eq_zero_iff r x).mpr h)
  rw [h0]
  change (jval r x ≠ 0 ∧ jval r x ≠ s ∧ jval r x ≠ k) ↔ _
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : jval r x < s
    · left; exact ⟨Nat.pos_of_ne_zero h1, h⟩
    · have hgt : s < jval r x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Ne.symm h2)
      have hlt : jval r x < k := Nat.lt_of_le_of_ne hle h3
      right; exact ⟨hgt, hlt⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩

/-- Ordered comparisons `(Q, R)` of disjoint `s`-subsets of `I`. -/
def LinkSet {k s : ℕ} (r : KneserV (2 * k + s) k) (s' : ℕ) :
    Finset (Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))) :=
  (GateSet r s' ×ˢ GateSet r s').filter (fun p => Disjoint p.1 p.2)

/-- Number of ordered partners `d = C(k, s)` per gate. -/
def dCount (k s : ℕ) : ℕ := Nat.choose k s

/-- Number of ordered comparisons `D = C(2s, s)` per intermediate vertex. -/
def DCount (s : ℕ) : ℕ := Nat.choose (2 * s) s

theorem partners_card (r : KneserV (2 * k + s) k) {Q : Finset (Fin (2 * k + s))}
    (hQ : Q ∈ GateSet r s) :
    ((GateSet r s).filter (fun R => Disjoint Q R)).card = dCount k s := by
  have heq : (GateSet r s).filter (fun R => Disjoint Q R) = (Iset r \ Q).powersetCard s := by
    ext R
    simp only [Finset.mem_filter, GateSet, Finset.mem_powersetCard, Finset.subset_sdiff]
    constructor
    · rintro ⟨⟨hRI, hRc⟩, hdj⟩; exact ⟨⟨hRI, hdj.symm⟩, hRc⟩
    · rintro ⟨⟨hRI, hdj⟩, hRc⟩; exact ⟨⟨hRI, hRc⟩, hdj.symm⟩
  rw [heq, Finset.card_powersetCard, card_sdiff_sub (Finset.mem_powersetCard.mp hQ).1,
    card_Iset, (Finset.mem_powersetCard.mp hQ).2, dCount]
  congr 1; omega

theorem two_DCount_le_dCount (hs : 1 ≤ s) (hk : 2 * s + 2 ≤ k) :
    2 * DCount s ≤ dCount k s := by
  unfold DCount dCount
  have hmono : Nat.choose (2 * s + 2) s ≤ Nat.choose k s := Nat.choose_le_choose s hk
  have hstep1 : Nat.choose (2 * s + 1) s * (s + 1) = Nat.choose (2 * s) s * (2 * s + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (2 * s) s
    have h2 : Nat.choose (2 * s + 1) (s + 1) = Nat.choose (2 * s + 1) s := by
      have := Nat.choose_symm (n := 2 * s + 1) (k := s) (by omega)
      have h3 : 2 * s + 1 - s = s + 1 := by omega
      rwa [h3] at this
    rw [h2] at h1; linarith
  have hstep2 : Nat.choose (2 * s + 2) s * (s + 2) = Nat.choose (2 * s + 1) s * (2 * s + 2) := by
    have h1 := Nat.add_one_mul_choose_eq (2 * s + 1) (s + 1)
    have h2 : Nat.choose (2 * s + 2) (s + 2) = Nat.choose (2 * s + 2) s := by
      have := Nat.choose_symm (n := 2 * s + 2) (k := s) (by omega)
      have h3 : 2 * s + 2 - s = s + 2 := by omega
      rwa [h3] at this
    have h4 : Nat.choose (2 * s + 1) (s + 1) = Nat.choose (2 * s + 1) s := by
      have := Nat.choose_symm (n := 2 * s + 1) (k := s) (by omega)
      have h5 : 2 * s + 1 - s = s + 1 := by omega
      rwa [h5] at this
    rw [show 2 * s + 1 + 1 = 2 * s + 2 by omega, h2, h4] at h1
    linarith
  have hmul : Nat.choose (2 * s + 2) s * (s + 2) * (s + 1) =
      Nat.choose (2 * s) s * (2 * s + 2) * (2 * s + 1) := by
    calc Nat.choose (2 * s + 2) s * (s + 2) * (s + 1)
        = Nat.choose (2 * s + 1) s * (2 * s + 2) * (s + 1) := by rw [hstep2]
      _ = (Nat.choose (2 * s + 1) s * (s + 1)) * (2 * s + 2) := by ring
      _ = (Nat.choose (2 * s) s * (2 * s + 1)) * (2 * s + 2) := by rw [hstep1]
      _ = Nat.choose (2 * s) s * (2 * s + 2) * (2 * s + 1) := by ring
  have hcmp : 2 * Nat.choose (2 * s) s * (s + 2) * (s + 1) ≤
      Nat.choose (2 * s + 2) s * (s + 2) * (s + 1) := by
    rw [hmul]
    have hfac : 2 * (s + 2) * (s + 1) ≤ (2 * s + 2) * (2 * s + 1) := by nlinarith
    calc 2 * Nat.choose (2 * s) s * (s + 2) * (s + 1)
        = Nat.choose (2 * s) s * (2 * (s + 2) * (s + 1)) := by ring
      _ ≤ Nat.choose (2 * s) s * ((2 * s + 2) * (2 * s + 1)) := Nat.mul_le_mul_left _ hfac
      _ = Nat.choose (2 * s) s * (2 * s + 2) * (2 * s + 1) := by ring
  have hle : 2 * Nat.choose (2 * s) s ≤ Nat.choose (2 * s + 2) s := by
    have hpos : 0 < (s + 2) * (s + 1) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    linarith
  omega

/-- Local stock held by group `Q`. -/
noncomputable def stock (r : KneserV (2 * k + s) k) (C : Board (KneserV (2 * k + s) k))
    (Q : Finset (Fin (2 * k + s))) : ℕ :=
  ∑ x ∈ Finset.univ.filter (inGroup r Q), C x

/-- Quota (cardinality) of group `Q`. -/
noncomputable def quota (r : KneserV (2 * k + s) k) (Q : Finset (Fin (2 * k + s))) : ℕ :=
  (Finset.univ.filter (inGroup r Q)).card

/-- Local stock bound for one gate group on a losing board. -/
theorem group_local_bound (hk : 1 ≤ k) (_hs : 1 ≤ s) (hsk : s < k)
    (r : KneserV (2 * k + s) k) {Q : Finset (Fin (2 * k + s))} (hQ : Q ∈ GateSet r s)
    {C : Board (KneserV (2 * k + s) k)} (hmiss : Miss (kneserGraph (2 * k + s) k hk) C r) :
    stock r C Q ≤ quota r Q + 1 ∧
    (stock r C Q = quota r Q + 1 →
      C (gateOf r Q hQ) = 0 ∧
      ∃ x : KneserV (2 * k + s) k, isPrivate r Q x ∧ C x = 3 ∧
        ∀ x', isPrivate r Q x' → x' ≠ x → C x' = 1) := by
  let g := gateOf r Q hQ
  let Gf := Finset.univ.filter (inGroup r Q)
  let Pf := Finset.univ.filter (isPrivate r Q)
  have hg_mem : g ∈ Gf := Finset.mem_filter.mpr ⟨Finset.mem_univ g, Or.inl rfl⟩
  have hg_not_priv : g ∉ Pf := by
    intro h
    have hj1 : jval r g = k := gateOf_jval r Q hQ
    have hj2 := isPrivate_jval r hQ (Finset.mem_filter.mp h).2
    omega
  have hGf_eq : Gf = insert g Pf := by
    ext x
    simp only [Gf, Pf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact inGroup_iff_gate_or_priv r hQ x
  have hstock : stock r C Q = C g + ∑ x ∈ Pf, C x := by
    change ∑ x ∈ Gf, C x = _
    rw [hGf_eq, Finset.sum_insert hg_not_priv]
  have hquota : quota r Q = 1 + Pf.card := by
    change Gf.card = _
    rw [hGf_eq, Finset.card_insert_of_notMem hg_not_priv]; omega
  have hcg_le : C g ≤ 1 := miss_neighbor_le_one hmiss (gateOf_adj_root hk r Q hQ).symm
  -- No private vertex can hold ≥ 4 pebbles
  have hpriv_lt4 : ∀ x ∈ Pf, C x ≤ 3 := by
    intro x hx
    by_contra h
    have h4 : 4 ≤ C x := by omega
    have hadj_xg := isPrivate_adj_gate hk r hQ (Finset.mem_filter.mp hx).2
    have hadj_gr := (gateOf_adj_root hk r Q hQ).symm
    obtain ⟨D1, hm1, h1x, h1g, h1rest⟩ := move_from_miss hmiss hadj_xg (by omega)
    have h1x_ge : 2 ≤ D1 x := by omega
    obtain ⟨D2, hm2, _, h2g, _⟩ := move_from_miss hm1 hadj_xg h1x_ge
    have hD2g : D2 (gateOf r Q hQ) ≤ 1 := miss_neighbor_le_one hm2 hadj_gr
    omega
  -- If gate holds 1, no private vertex holds ≥ 2
  have hcg1_priv : C g = 1 → ∀ x ∈ Pf, C x ≤ 1 := by
    intro hcg1 x hx
    by_contra h
    have h2 : 2 ≤ C x := by omega
    have hadj_xg := isPrivate_adj_gate hk r hQ (Finset.mem_filter.mp hx).2
    have hadj_gr := (gateOf_adj_root hk r Q hQ).symm
    obtain ⟨D1, hm1, _, h1g, _⟩ := move_from_miss hmiss hadj_xg h2
    have hD1g : D1 (gateOf r Q hQ) ≤ 1 := miss_neighbor_le_one hm1 hadj_gr
    have hcg1' : C (gateOf r Q hQ) = 1 := hcg1
    omega
  -- No two distinct private vertices can both hold ≥ 2
  have htwo_priv : ∀ x ∈ Pf, ∀ y ∈ Pf, x ≠ y → 2 ≤ C x → C y ≤ 1 := by
    intro x hx y hy hxy hcx
    by_contra h
    have hcy : 2 ≤ C y := by omega
    have hadj_xg := isPrivate_adj_gate hk r hQ (Finset.mem_filter.mp hx).2
    have hadj_yg := isPrivate_adj_gate hk r hQ (Finset.mem_filter.mp hy).2
    have hadj_gr := (gateOf_adj_root hk r Q hQ).symm
    have hy_ne_g : y ≠ g := fun h' => hg_not_priv (h' ▸ hy)
    obtain ⟨D1, hm1, _, h1g, h1rest⟩ := move_from_miss hmiss hadj_xg hcx
    have h1y : D1 y = C y := h1rest y hxy.symm hy_ne_g
    obtain ⟨D2, hm2, _, h2g, _⟩ := move_from_miss hm1 hadj_yg (by omega)
    have := miss_neighbor_le_one hm2 hadj_gr
    omega
  have hle_sum : ∑ x ∈ Pf, C x ≤ Pf.card + 2 := by
    by_cases hex : ∃ x ∈ Pf, 2 ≤ C x
    · obtain ⟨x, hx, hcx⟩ := hex
      rw [← Finset.add_sum_erase Pf C hx]
      have hrest : ∑ y ∈ Pf.erase x, C y ≤ (Pf.erase x).card := by
        calc ∑ y ∈ Pf.erase x, C y
            ≤ ∑ _y ∈ Pf.erase x, 1 := Finset.sum_le_sum (fun y hy =>
              htwo_priv x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm hcx)
          _ = (Pf.erase x).card := by simp
      have hcard := Finset.card_erase_add_one hx
      have := hpriv_lt4 x hx
      omega
    · push Not at hex
      calc ∑ x ∈ Pf, C x
          ≤ ∑ _x ∈ Pf, 1 := Finset.sum_le_sum (fun x hx => by have := hex x hx; omega)
        _ = Pf.card := by simp
        _ ≤ Pf.card + 2 := by omega
  constructor
  · by_cases hcg0 : C g = 0
    · rw [hstock, hquota, hcg0]; omega
    · have hcg1 : C g = 1 := by omega
      have hps : ∑ x ∈ Pf, C x ≤ Pf.card := by
        calc ∑ x ∈ Pf, C x
            ≤ ∑ _x ∈ Pf, 1 := Finset.sum_le_sum (hcg1_priv hcg1)
          _ = Pf.card := by simp
      rw [hstock, hquota, hcg1]; omega
  · intro heq
    have hcg0 : C g = 0 := by
      by_contra h
      have hcg1 : C g = 1 := by omega
      have hps : ∑ x ∈ Pf, C x ≤ Pf.card := by
        calc ∑ x ∈ Pf, C x
            ≤ ∑ _x ∈ Pf, 1 := Finset.sum_le_sum (hcg1_priv hcg1)
          _ = Pf.card := by simp
      rw [hstock, hquota, hcg1] at heq; omega
    have hps_eq : ∑ x ∈ Pf, C x = Pf.card + 2 := by
      rw [hstock, hquota, hcg0] at heq; omega
    have hex : ∃ x ∈ Pf, 2 ≤ C x := by
      by_contra hno
      push Not at hno
      have : ∑ x ∈ Pf, C x ≤ Pf.card := by
        calc ∑ x ∈ Pf, C x
            ≤ ∑ _x ∈ Pf, 1 := Finset.sum_le_sum (fun x hx => by have := hno x hx; omega)
          _ = Pf.card := by simp
      omega
    obtain ⟨x, hx, hcx⟩ := hex
    have hrest_le : ∀ y ∈ Pf.erase x, C y ≤ 1 := fun y hy =>
      htwo_priv x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm hcx
    have hrest_sum_le : ∑ y ∈ Pf.erase x, C y ≤ (Pf.erase x).card := by
      calc ∑ y ∈ Pf.erase x, C y
          ≤ ∑ _y ∈ Pf.erase x, 1 := Finset.sum_le_sum hrest_le
        _ = (Pf.erase x).card := by simp
    have hsplit := Finset.add_sum_erase Pf C hx
    have hcard := Finset.card_erase_add_one hx
    have hcx_le := hpriv_lt4 x hx
    have hcx3 : C x = 3 := by omega
    have hrest_sum_eq : ∑ y ∈ Pf.erase x, C y = (Pf.erase x).card := by omega
    refine ⟨hcg0, x, (Finset.mem_filter.mp hx).2, hcx3, ?_⟩
    intro x' hx' hne
    have hmem : x' ∈ Pf.erase x := Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ x', hx'⟩⟩
    by_contra hne1
    have h0 : C x' = 0 := by have := hrest_le x' hmem; omega
    have hlt : ∑ y ∈ Pf.erase x, C y < (Pf.erase x).card := by
      calc ∑ y ∈ Pf.erase x, C y
          = C x' + ∑ y ∈ (Pf.erase x).erase x', C y := (Finset.add_sum_erase _ _ hmem).symm
        _ ≤ 0 + ∑ _y ∈ (Pf.erase x).erase x', 1 := by
            rw [h0]; exact Nat.add_le_add_left (Finset.sum_le_sum fun y hy => hrest_le y (Finset.mem_of_mem_erase hy)) 0
        _ = ((Pf.erase x).erase x').card := by simp
        _ < (Pf.erase x).card := by have := Finset.card_erase_add_one hmem; omega
    omega

/-- Intermediate vertex for an ordered comparison `(Q, R)`: `z ∩ I = I \ (Q ∪ R)`. -/
def isInter (r : KneserV (2 * k + s) k)
    (p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s)))
    (z : KneserV (2 * k + s) k) : Prop :=
  z.val ∩ Iset r = Iset r \ (p.1 ∪ p.2)

theorem isInter_jval (r : KneserV (2 * k + s) k)
    {p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))}
    (hp : p ∈ LinkSet r s) {z : KneserV (2 * k + s) k} (hz : isInter r p z) :
    jval r z = k - s := by
  have ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hp
  have ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
  have hQsub := (Finset.mem_powersetCard.mp hQ).1
  have hRsub := (Finset.mem_powersetCard.mp hR).1
  have hQc := (Finset.mem_powersetCard.mp hQ).2
  have hRc := (Finset.mem_powersetCard.mp hR).2
  rw [jval, hz, card_sdiff_sub (Finset.union_subset hQsub hRsub),
    Finset.card_union_of_disjoint hdisj, card_Iset, hQc, hRc]
  omega

theorem isInter_isLoose (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k) (r : KneserV (2 * k + s) k)
    {p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))}
    (hp : p ∈ LinkSet r s) {z : KneserV (2 * k + s) k} (hz : isInter r p z) :
    isLoose r z := by
  rw [isLoose_iff_jval hs (by omega), isInter_jval r hp hz]
  right; omega

/-- Every private vertex of `Q` has a 2-step path through an intermediate of `(Q, R)`
to the matching private vertex of `R`. -/
theorem inter_bridge (hk : 1 ≤ k) (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k)
    {Q R : Finset (Fin (2 * k + s))} (hp : (Q, R) ∈ LinkSet r s)
    {x : KneserV (2 * k + s) k} (hx : isPrivate r Q x) :
    ∃ z y : KneserV (2 * k + s) k,
      isInter r (Q, R) z ∧ isPrivate r R y ∧
      (kneserGraph (2 * k + s) k hk).Adj x z ∧
      (kneserGraph (2 * k + s) k hk).Adj z y := by
  have ⟨hmem, hdisjQR⟩ := Finset.mem_filter.mp hp
  have ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
  have hQsub := (Finset.mem_powersetCard.mp hQ).1
  have hRsub := (Finset.mem_powersetCard.mp hR).1
  have hQc := (Finset.mem_powersetCard.mp hQ).2
  have hRc := (Finset.mem_powersetCard.mp hR).2
  have hxA_card : (x.val ∩ Aset r).card = k - s := by
    have := card_inter_A_add_I r x; rw [jval, hx, hQc] at this; omega
  have hzA_card : (Aset r \ (x.val ∩ Aset r)).card = s := by
    rw [card_sdiff_sub Finset.inter_subset_right, card_Aset, hxA_card]; omega
  have hzI_card : (Iset r \ (Q ∪ R)).card = k - s := by
    rw [card_sdiff_sub (Finset.union_subset hQsub hRsub),
      Finset.card_union_of_disjoint hdisjQR, card_Iset, hQc, hRc]; omega
  let z := mkVert r (Aset r \ (x.val ∩ Aset r)) (Iset r \ (Q ∪ R))
    Finset.sdiff_subset Finset.sdiff_subset (by omega)
  let y := mkVert r (x.val ∩ Aset r) R Finset.inter_subset_right hRsub (by
    rw [hxA_card, hRc]; omega)
  have hz_inter : isInter r (Q, R) z := mkVert_inter_I r _ _ _ _ _
  have hy_priv : isPrivate r R y := mkVert_inter_I r _ _ _ _ _
  have hxz : (kneserGraph (2 * k + s) k hk).Adj x z := by
    change Disjoint x.val z.val
    rw [mkVert_disjoint_iff r]
    refine ⟨?_, ?_⟩
    · rw [mkVert_inter_A]; exact disjoint_sdiff_self_right
    · rw [hx, hz_inter]
      exact (disjoint_sdiff_self_right).mono_left Finset.subset_union_left
  have hzy : (kneserGraph (2 * k + s) k hk).Adj z y := by
    change Disjoint z.val y.val
    rw [mkVert_disjoint_iff r]
    refine ⟨?_, ?_⟩
    · rw [mkVert_inter_A, mkVert_inter_A]; exact disjoint_sdiff_self_left
    · rw [hz_inter, hy_priv]
      exact (disjoint_sdiff_self_left).mono_right Finset.subset_union_right
  exact ⟨z, y, hz_inter, hy_priv, hxz, hzy⟩

/-- Two-group comparison bound: if `C` loses at `r`, the combined stocks of groups `Q` and `R`
exceed their combined quotas by at most twice the number of even intermediates. -/
theorem group_compare_bound (hk : 1 ≤ k) (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k)
    {p : Finset (Fin (2 * k + s)) × Finset (Fin (2 * k + s))} (hp : p ∈ LinkSet r s)
    {C : Board (KneserV (2 * k + s) k)} (hmiss : Miss (kneserGraph (2 * k + s) k hk) C r) :
    stock r C p.1 + stock r C p.2 ≤
      quota r p.1 + quota r p.2 +
      2 * (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card := by
  obtain ⟨Q, R⟩ := p
  have ⟨hmem, hdisjQR⟩ := Finset.mem_filter.mp hp
  have ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
  have hQneR : Q ≠ R := by
    intro heq
    have hdQ : Disjoint Q Q := heq ▸ hdisjQR
    have h0 : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun a ha => Finset.disjoint_left.mp hdQ ha ha)
    have hqc := (Finset.mem_powersetCard.mp hQ).2
    rw [h0, Finset.card_empty] at hqc; omega
  have hRQ : (R, Q) ∈ LinkSet r s :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdisjQR.symm⟩
  have hQ_bnd := group_local_bound hk hs (by omega) r hQ hmiss
  have hR_bnd := group_local_bound hk hs (by omega) r hR hmiss
  change stock r C Q ≤ quota r Q + 1 ∧ _ at hQ_bnd
  change stock r C R ≤ quota r R + 1 ∧ _ at hR_bnd
  let evenI := Finset.univ.filter (fun z => isInter r (Q, R) z ∧ C z % 2 = 0)
  by_cases hpos : 0 < evenI.card
  · change stock r C Q + stock r C R ≤ quota r Q + quota r R + 2 * evenI.card
    omega
  · have hall_odd : ∀ z, isInter r (Q, R) z → 1 ≤ C z := by
      intro z hz
      by_contra h0
      have hc0 : C z = 0 := by omega
      have : z ∈ evenI := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz, by omega⟩
      have := Finset.card_pos.mpr ⟨z, this⟩
      omega
    -- Symmetric helper: if group Q is at excess 1, then group R is strictly below quota
    have asym : ∀ {A B : Finset (Fin (2 * k + s))} (hA : A ∈ GateSet r s) (hB : B ∈ GateSet r s),
        (A, B) ∈ LinkSet r s → (B, A) ∈ LinkSet r s → A ≠ B →
        (∀ z, isInter r (A, B) z → 1 ≤ C z) →
        stock r C A = quota r A + 1 → stock r C B < quota r B := by
      intro A B hA hB hAB hBA hne hodd hfull
      obtain ⟨_, x, hx, hcx3, _⟩ := (group_local_bound hk hs (by omega) r hA hmiss).2 hfull
      -- Every private vertex of B has C ≤ 1
      have hB_low : ∀ y, isPrivate r B y → C y ≤ 1 := by
        intro y hy
        by_contra hgt
        have hcy2 : 2 ≤ C y := by omega
        obtain ⟨z, x', hz_inter_BA, hx'_priv, hyz, hzx'⟩ := inter_bridge hk hs hk2 r hBA hy
        have hz_inter_AB : isInter r (A, B) z := by
          unfold isInter at hz_inter_BA ⊢; rwa [Finset.union_comm] at hz_inter_BA
        have hcz1 := hodd z hz_inter_AB
        have hz_loose := isInter_isLoose hs hk2 r hAB hz_inter_AB
        have hgx'_adj := isPrivate_adj_gate hk r hA hx'_priv
        -- Push y → z, then z → x', raising stock of A to quota A + 2
        obtain ⟨D1, hm1, h1y, h1z, h1rest⟩ := move_from_miss hmiss hyz hcy2
        obtain ⟨D2, hm2, h2z, h2x', h2rest⟩ := move_from_miss hm1 hzx' (by omega)
        have hstock_inc : stock r D2 A = stock r C A + 1 := by
          have hy_not_A : ¬ inGroup r A y := by
            intro hin; exact hne (inGroup_unique hs (by omega) r hA hB hin (Or.inr hy))
          have hz_not_A : ¬ inGroup r A z := fun hin => hz_loose.2 ⟨A, hA, hin⟩
          have hx'_in_A : inGroup r A x' := Or.inr hx'_priv
          have hmem_x' : x' ∈ Finset.univ.filter (inGroup r A) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x', hx'_in_A⟩
          unfold stock
          rw [← Finset.add_sum_erase _ D2 hmem_x', ← Finset.add_sum_erase _ C hmem_x']
          have hrest_eq : ∑ v ∈ (Finset.univ.filter (inGroup r A)).erase x', D2 v =
              ∑ v ∈ (Finset.univ.filter (inGroup r A)).erase x', C v := by
            apply Finset.sum_congr rfl
            intro v hv
            have hvx' : v ≠ x' := (Finset.mem_erase.mp hv).1
            have hvA : inGroup r A v := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
            have hvz : v ≠ z := fun he => hz_not_A (he ▸ hvA)
            have hvy : v ≠ y := fun he => hy_not_A (he ▸ hvA)
            rw [h2rest v hvz hvx', h1rest v hvy hvz]
          rw [hrest_eq, h2x', h1rest x' (fun he => hy_not_A (he ▸ hx'_in_A)) (fun he => hz_not_A (he ▸ hx'_in_A))]
          omega
        have := (group_local_bound hk hs (by omega) r hA hm2).1
        omega
      -- Gate B has C ≤ 1
      have hgB_le := miss_neighbor_le_one hmiss (gateOf_adj_root hk r B hB).symm
      -- If stock B ≥ quota B, every vertex of group B holds exactly 1
      by_contra hge
      have hall_one : ∀ v, inGroup r B v → C v = 1 := by
        let GfB := Finset.univ.filter (inGroup r B)
        have hle_one : ∀ v ∈ GfB, C v ≤ 1 := by
          intro v hv
          rcases (inGroup_iff_gate_or_priv r hB v).mp (Finset.mem_filter.mp hv).2 with rfl | hpv
          · exact hgB_le
          · exact hB_low v hpv
        have hsum_eq : ∑ v ∈ GfB, C v = GfB.card := by
          have hup : ∑ v ∈ GfB, C v ≤ GfB.card := by
            calc ∑ v ∈ GfB, C v ≤ ∑ _v ∈ GfB, 1 := Finset.sum_le_sum hle_one
              _ = GfB.card := by simp
          change stock r C B ≤ quota r B at hup
          change stock r C B = quota r B
          omega
        intro v hv
        have hmv : v ∈ GfB := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        by_contra hne1
        have h0 : C v = 0 := by have := hle_one v hmv; omega
        have hlt : ∑ w ∈ GfB, C w < GfB.card := by
          calc ∑ w ∈ GfB, C w
              = C v + ∑ w ∈ GfB.erase v, C w := (Finset.add_sum_erase _ _ hmv).symm
            _ ≤ 0 + ∑ _w ∈ GfB.erase v, 1 := by
                rw [h0]; exact Nat.add_le_add_left (Finset.sum_le_sum fun w hw => hle_one w (Finset.mem_of_mem_erase hw)) 0
            _ = (GfB.erase v).card := by simp
            _ < GfB.card := by have := Finset.card_erase_add_one hmv; omega
        omega
      -- Push x → z → y → gateOf r B → r
      obtain ⟨z, y, hz_inter, hy_priv, hxz, hzy⟩ := inter_bridge hk hs hk2 r hAB hx
      have hcz1 := hodd z hz_inter
      have hcy1 := hall_one y (Or.inr hy_priv)
      have hcgB1 := hall_one (gateOf r B hB) (Or.inl rfl)
      have hz_loose := isInter_isLoose hs hk2 r hAB hz_inter
      have hy_ne_x : y ≠ x := by
        intro he; exact hne (inGroup_unique hs (by omega) r hA hB (Or.inr (he ▸ hx)) (Or.inr hy_priv))
      have hz_ne_x : z ≠ x := fun he => hz_loose.2 ⟨A, hA, Or.inr (he ▸ hx)⟩
      have hgB_ne_x : gateOf r B hB ≠ x := by
        intro he; exact hne (inGroup_unique hs (by omega) r hA hB (Or.inr (he ▸ hx)) (Or.inl rfl))
      have hgB_ne_z : gateOf r B hB ≠ z := fun he => hz_loose.2 ⟨B, hB, Or.inl (congrArg Subtype.val he.symm)⟩
      have hgB_ne_y : gateOf r B hB ≠ y := (kneserGraph (2 * k + s) k hk).ne_of_adj (isPrivate_adj_gate hk r hB hy_priv).symm
      obtain ⟨D1, hm1, _, h1z, h1rest⟩ := move_from_miss hmiss hxz (by omega)
      have h1y : D1 y = C y := h1rest y (by exact fun he => hy_ne_x he) (by
        intro he; exact hz_loose.2 ⟨B, hB, Or.inr (he ▸ hy_priv)⟩)
      have h1gB : D1 (gateOf r B hB) = C (gateOf r B hB) := h1rest _ hgB_ne_x hgB_ne_z
      obtain ⟨D2, hm2, _, h2y, h2rest⟩ := move_from_miss hm1 hzy (by omega)
      have h2gB : D2 (gateOf r B hB) = C (gateOf r B hB) := by
        rw [h2rest _ hgB_ne_z hgB_ne_y, h1gB]
      obtain ⟨D3, hm3, _, h3gB, _⟩ := move_from_miss hm2 (isPrivate_adj_gate hk r hB hy_priv) (by omega)
      have := miss_neighbor_le_one hm3 (gateOf_adj_root hk r B hB).symm
      omega
    have hQle : stock r C Q ≤ quota r Q + 1 := hQ_bnd.1
    have hRle : stock r C R ≤ quota r R + 1 := hR_bnd.1
    change stock r C Q + stock r C R ≤ quota r Q + quota r R +
      2 * (Finset.univ.filter (fun z => isInter r (Q, R) z ∧ C z % 2 = 0)).card
    by_cases hQfull : stock r C Q = quota r Q + 1
    · have hlt := asym hQ hR hp hRQ hQneR hall_odd hQfull
      dsimp only at hlt; omega
    · by_cases hRfull : stock r C R = quota r R + 1
      · have hall_odd' : ∀ z, isInter r (R, Q) z → 1 ≤ C z := fun z hz =>
          hall_odd z (by unfold isInter at hz ⊢; rwa [Finset.union_comm] at hz)
        have hlt := asym hR hQ hRQ hp hQneR.symm hall_odd' hRfull
        dsimp only at hlt; omega
      · omega

/-- Each vertex `z` appears as an intermediate in at most `DCount s = C(2s, s)` ordered comparisons. -/
theorem inter_multiplicity (r : KneserV (2 * k + s) k) (z : KneserV (2 * k + s) k) :
    ((LinkSet r s).filter (fun p => isInter r p z)).card ≤ DCount s := by
  by_cases hcard : (Iset r \ z.val).card = 2 * s
  · have hsub : (LinkSet r s).filter (fun p => isInter r p z) ⊆
        ((Iset r \ z.val).powersetCard s).image (fun Q => (Q, (Iset r \ z.val) \ Q)) := by
      intro p hp
      obtain ⟨hpl, hz⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hpl
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      have hQsub := (Finset.mem_powersetCard.mp hQ).1
      have hRsub := (Finset.mem_powersetCard.mp hR).1
      have hQc := (Finset.mem_powersetCard.mp hQ).2
      have hunion : p.1 ∪ p.2 = Iset r \ z.val := by
        ext a
        have ha := Finset.ext_iff.mp hz a
        constructor
        · intro h
          refine Finset.mem_sdiff.mpr ⟨(Finset.union_subset hQsub hRsub) h, fun haz => ?_⟩
          have : a ∈ z.val ∩ Iset r := Finset.mem_inter.mpr ⟨haz, (Finset.union_subset hQsub hRsub) h⟩
          exact (Finset.mem_sdiff.mp (ha.mp this)).2 h
        · intro h
          by_contra hnu
          have haI := (Finset.mem_sdiff.mp h).1
          have haz := (Finset.mem_sdiff.mp h).2
          have : a ∈ Iset r \ (p.1 ∪ p.2) := Finset.mem_sdiff.mpr ⟨haI, hnu⟩
          exact haz (Finset.mem_inter.mp (ha.mpr this)).1
      have hR_eq : p.2 = (Iset r \ z.val) \ p.1 := by
        rw [← hunion]
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro ha2; exact ⟨Or.inr ha2, fun ha1 => Finset.disjoint_left.mp hdisj ha1 ha2⟩
        · rintro ⟨ha1 | ha2, hna1⟩
          · exact absurd ha1 hna1
          · exact ha2
      refine Finset.mem_image.mpr ⟨p.1, ?_, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, hQc⟩
        rw [← hunion]; exact Finset.subset_union_left
      · exact Prod.ext rfl hR_eq.symm
    calc ((LinkSet r s).filter (fun p => isInter r p z)).card
        ≤ (((Iset r \ z.val).powersetCard s).image (fun Q => (Q, (Iset r \ z.val) \ Q))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Iset r \ z.val).powersetCard s).card := Finset.card_image_le
      _ = Nat.choose (Iset r \ z.val).card s := Finset.card_powersetCard _ _
      _ = DCount s := by rw [hcard, DCount]
  · have hemp : (LinkSet r s).filter (fun p => isInter r p z) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hpl, hz⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hpl
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      have hQsub := (Finset.mem_powersetCard.mp hQ).1
      have hRsub := (Finset.mem_powersetCard.mp hR).1
      have hunion : p.1 ∪ p.2 = Iset r \ z.val := by
        ext a
        have ha := Finset.ext_iff.mp hz a
        constructor
        · intro h
          refine Finset.mem_sdiff.mpr ⟨(Finset.union_subset hQsub hRsub) h, fun haz => ?_⟩
          have : a ∈ z.val ∩ Iset r := Finset.mem_inter.mpr ⟨haz, (Finset.union_subset hQsub hRsub) h⟩
          exact (Finset.mem_sdiff.mp (ha.mp this)).2 h
        · intro h
          by_contra hnu
          have : a ∈ Iset r \ (p.1 ∪ p.2) := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, hnu⟩
          exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (ha.mpr this)).1
      apply hcard
      rw [← hunion, Finset.card_union_of_disjoint hdisj,
        (Finset.mem_powersetCard.mp hQ).2, (Finset.mem_powersetCard.mp hR).2]
      omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- Summing `stock(Q) + stock(R)` over all ordered links gives `2 * d * ∑_Q stock(Q)`. -/
theorem sum_links_stock (r : KneserV (2 * k + s) k) (f : Finset (Fin (2 * k + s)) → ℕ) :
    ∑ p ∈ LinkSet r s, (f p.1 + f p.2) = 2 * dCount k s * ∑ Q ∈ GateSet r s, f Q := by
  have h1 : ∑ p ∈ LinkSet r s, f p.1 = dCount k s * ∑ Q ∈ GateSet r s, f Q := by
    have heq : LinkSet r s = (GateSet r s).biUnion (fun Q =>
        ((GateSet r s).filter (fun R => Disjoint Q R)).image (fun R => (Q, R))) := by
      ext ⟨Q, R⟩
      simp only [LinkSet, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hQ, hR⟩, hdj⟩; exact ⟨Q, hQ, R, ⟨hR, hdj⟩, rfl⟩
      · rintro ⟨Q', hQ', R', ⟨hR', hdj⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨⟨hQ', hR'⟩, hdj⟩
    rw [heq, Finset.sum_biUnion]
    · have hinner : ∀ Q ∈ GateSet r s,
          ∑ p ∈ ((GateSet r s).filter (fun R => Disjoint Q R)).image (fun R => (Q, R)), f p.1 =
          dCount k s * f Q := by
        intro Q hQ
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        simp [partners_card r hQ]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    · intro Q1 _ Q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, he⟩ := hp2
      exact hne (Prod.mk.inj he).1.symm
  have h2 : ∑ p ∈ LinkSet r s, f p.2 = ∑ p ∈ LinkSet r s, f p.1 := by
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp
      obtain ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdisj.symm⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      obtain ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hmem
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hQ⟩, hdisj.symm⟩, rfl⟩
    · intro p _; rfl
  rw [Finset.sum_add_distrib, h2, h1]; ring

/-- Partition sum: `∑_Q stock(Q) = ∑_{inAnyGroup} C`. -/
theorem sum_groups_eq (hs : 1 ≤ s) (hsk : s < k) (r : KneserV (2 * k + s) k)
    (C : Board (KneserV (2 * k + s) k)) :
    ∑ Q ∈ GateSet r s, stock r C Q = ∑ x ∈ Finset.univ.filter (inAnyGroup r), C x := by
  unfold stock
  have hpt : ∀ x : KneserV (2 * k + s) k,
      ∑ Q ∈ GateSet r s, (if inGroup r Q x then C x else 0) =
      if inAnyGroup r x then C x else 0 := by
    intro x
    by_cases hx : inAnyGroup r x
    · obtain ⟨Q0, hQ0, hin0⟩ := hx
      rw [ite_eq_left ⟨Q0, hQ0, hin0⟩]
      rw [Finset.sum_eq_single Q0]
      · simp [hin0]
      · intro Q hQ hne
        simp only [ite_eq_right_iff]
        intro hin
        exact absurd (inGroup_unique hs hsk r hQ hQ0 hin hin0) hne
      · intro hnot; exact absurd hQ0 hnot
    · rw [ite_eq_right hx]
      apply Finset.sum_eq_zero
      intro Q hQ
      rw [ite_eq_right (fun hin => hx ⟨Q, hQ, hin⟩)]
  have hl : ∀ Q ∈ GateSet r s, ∑ x ∈ Finset.univ.filter (inGroup r Q), C x =
      ∑ x : KneserV (2 * k + s) k, if inGroup r Q x then C x else 0 := by
    intro Q _; rw [Finset.sum_filter]
  calc ∑ Q ∈ GateSet r s, ∑ x ∈ Finset.univ.filter (inGroup r Q), C x
      = ∑ Q ∈ GateSet r s, ∑ x : KneserV (2 * k + s) k, if inGroup r Q x then C x else 0 :=
        Finset.sum_congr rfl hl
    _ = ∑ x : KneserV (2 * k + s) k, ∑ Q ∈ GateSet r s, if inGroup r Q x then C x else 0 :=
        Finset.sum_comm
    _ = ∑ x : KneserV (2 * k + s) k, if inAnyGroup r x then C x else 0 :=
        Finset.sum_congr rfl (fun x _ => hpt x)
    _ = ∑ x ∈ Finset.univ.filter (inAnyGroup r), C x := (Finset.sum_filter _ _).symm

/-- Summing intermediate even counts over all links is bounded by `DCount s * E`. -/
theorem sum_links_even_inter (hs : 1 ≤ s) (hk2 : 2 * s + 2 ≤ k)
    (r : KneserV (2 * k + s) k) (C : Board (KneserV (2 * k + s) k)) :
    ∑ p ∈ LinkSet r s, (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card ≤
    DCount s * (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card := by
  have h1 : ∀ p ∈ LinkSet r s,
      (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card =
      ∑ z ∈ Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0),
        if isInter r p z then 1 else 0 := by
    intro p hp
    rw [Finset.card_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : isInter r p z
    · have hl := isInter_isLoose hs hk2 r hp hz
      simp [hz, hl]
    · simp [hz]
  calc ∑ p ∈ LinkSet r s, (Finset.univ.filter (fun z => isInter r p z ∧ C z % 2 = 0)).card
      = ∑ p ∈ LinkSet r s, ∑ z ∈ Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0),
          if isInter r p z then 1 else 0 := Finset.sum_congr rfl h1
    _ = ∑ z ∈ Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0),
          ∑ p ∈ LinkSet r s, if isInter r p z then 1 else 0 := Finset.sum_comm
    _ = ∑ z ∈ Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0),
          ((LinkSet r s).filter (fun p => isInter r p z)).card := by
        apply Finset.sum_congr rfl
        intro z _; rw [Finset.card_filter]
    _ ≤ ∑ _z ∈ Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0), DCount s :=
        Finset.sum_le_sum (fun z _ => inter_multiplicity r z)
    _ = DCount s * (Finset.univ.filter (fun z => isLoose r z ∧ C z % 2 = 0)).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end PaperJ2.Shells
