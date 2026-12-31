import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.List.Chain

/-! Finite integral directed flows from directed cut inequalities, edge-count
identities, and vertex-simple unit path decomposition into `Fin q` families. -/

namespace PaperT3.Flow

universe u v

/-! ### Part 1: Finite integral row/column allocation -/

section Bipartite

variable {R : Type u} {U : Type v} [Fintype R] [DecidableEq R]
  [Fintype U] [DecidableEq U]

def rowMass (ell : R → ℕ) (T : Finset R) : ℕ :=
  ∑ r, if r ∈ T then ell r else 0

def pairMass (k : R → U → ℕ) (T : Finset R) (w : U) : ℕ :=
  ∑ r, if r ∈ T then k r w else 0

def cutMass (k : R → U → ℕ) (c : U → ℕ) (T : Finset R) : ℕ :=
  ∑ w, min (c w) (pairMass k T w)

def CutFeasible (ell : R → ℕ) (k : R → U → ℕ) (c : U → ℕ) : Prop :=
  ∀ T : Finset R, rowMass ell T ≤ cutMass k c T

def Allocation (ell : R → ℕ) (k : R → U → ℕ) (c : U → ℕ)
    (a : R → U → ℕ) : Prop :=
  (∀ r w, a r w ≤ k r w) ∧
  (∀ r, (∑ w, a r w) = ell r) ∧
  (∀ w, (∑ r, a r w) ≤ c w)

def decRow (ell : R → ℕ) (z : R) : R → ℕ := fun r =>
  if r = z then ell r - 1 else ell r

def decPair (k : R → U → ℕ) (z : R) (u : U) : R → U → ℕ := fun r w =>
  if r = z ∧ w = u then k r w - 1 else k r w

def decColumn (c : U → ℕ) (u : U) : U → ℕ := fun w =>
  if w = u then c w - 1 else c w

def addUnit (a : R → U → ℕ) (z : R) (u : U) : R → U → ℕ := fun r w =>
  a r w + if r = z ∧ w = u then 1 else 0

private lemma min_sub_one_both (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    min (a - 1) (b - 1) + 1 = min a b := by
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab, Nat.min_eq_left (Nat.sub_le_sub_right hab 1)]; omega
  · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hab)
    rw [Nat.min_eq_right hba, Nat.min_eq_right (Nat.sub_le_sub_right hba 1)]; omega

private lemma pairMass_decPair (k : R → U → ℕ) (T : Finset R) (z : R) (u w : U)
    (hku : 0 < k z u) :
    pairMass (decPair k z u) T w =
      if z ∈ T ∧ w = u then pairMass k T w - 1 else pairMass k T w := by
  classical
  by_cases hwu : w = u
  · subst w
    by_cases hzt : z ∈ T
    · unfold pairMass decPair
      rw [← Finset.sum_erase_add (s := Finset.univ)
            (f := fun r => if r ∈ T then k r u else 0) (Finset.mem_univ z),
          ← Finset.sum_erase_add (s := Finset.univ)
            (f := fun r => if r ∈ T then (if r = z ∧ u = u then k r u - 1 else k r u) else 0)
            (Finset.mem_univ z)]
      have herase : (∑ r ∈ Finset.univ.erase z,
          if r ∈ T then (if r = z ∧ u = u then k r u - 1 else k r u) else 0) =
        ∑ r ∈ Finset.univ.erase z, if r ∈ T then k r u else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [Finset.ne_of_mem_erase hr]
      rw [herase]; simp [hzt]; omega
    · unfold pairMass decPair
      have hsum : (∑ r, if r ∈ T then
          (if r = z ∧ u = u then k r u - 1 else k r u) else 0) =
        ∑ r, if r ∈ T then k r u else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases hrz : r = z
        · subst r; simp [hzt]
        · simp [hrz]
      rw [hsum]; simp [hzt]
  · simp [pairMass, decPair, hwu]

private lemma cutMass_decPairColumn (k : R → U → ℕ) (c : U → ℕ)
    (T : Finset R) (z : R) (u : U) (hku : 0 < k z u) (hcu : 0 < c u) :
    cutMass (decPair k z u) (decColumn c u) T =
      if z ∈ T then cutMass k c T - 1
      else if pairMass k T u < c u then cutMass k c T
      else cutMass k c T - 1 := by
  classical
  unfold cutMass
  rw [← Finset.sum_erase_add (s := Finset.univ)
        (f := fun w => min (decColumn c u w) (pairMass (decPair k z u) T w)) (Finset.mem_univ u),
      ← Finset.sum_erase_add (s := Finset.univ)
        (f := fun w => min (c w) (pairMass k T w)) (Finset.mem_univ u)]
  have herase : (∑ w ∈ Finset.univ.erase u,
      min (decColumn c u w) (pairMass (decPair k z u) T w)) =
    ∑ w ∈ Finset.univ.erase u, min (c w) (pairMass k T w) := by
    apply Finset.sum_congr rfl
    intro w hw
    have hne : w ≠ u := Finset.ne_of_mem_erase hw
    rw [pairMass_decPair k T z u w hku]
    simp [decColumn, hne]
  rw [herase, pairMass_decPair k T z u u hku]
  by_cases hzt : z ∈ T
  · simp [decColumn, hzt]
    have hpu : 0 < pairMass k T u := by
      unfold pairMass
      have hsum : k z u ≤ ∑ r ∈ T, k r u :=
        Finset.single_le_sum (s := T) (f := fun r => k r u) (fun _ _ => Nat.zero_le _) hzt
      simpa [Finset.sum_filter] using Nat.lt_of_lt_of_le hku hsum
    have hmin := min_sub_one_both (c u) (pairMass k T u) hcu hpu
    omega
  · simp [decColumn, hzt]
    by_cases hsat : c u ≤ pairMass k T u
    · have hnot : ¬ pairMass k T u < c u := by omega
      simp [hnot, Nat.min_eq_left (by omega : c u - 1 ≤ pairMass k T u), Nat.min_eq_left hsat]
      omega
    · have hsmall : pairMass k T u < c u := Nat.lt_of_not_ge hsat
      simp [hsmall, Nat.min_eq_right (by omega : pairMass k T u ≤ c u - 1),
            Nat.min_eq_right (by omega : pairMass k T u ≤ c u)]

private lemma rowMass_decRow (ell : R → ℕ) (T : Finset R) (z : R) (hpos : 0 < ell z) :
    rowMass (decRow ell z) T =
      if z ∈ T then rowMass ell T - 1 else rowMass ell T := by
  classical
  by_cases hzt : z ∈ T
  · unfold rowMass decRow
    rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := fun r => if r ∈ T then if r = z then ell r - 1 else ell r else 0)
          (Finset.mem_univ z),
        ← Finset.sum_erase_add (s := Finset.univ)
          (f := fun r => if r ∈ T then ell r else 0) (Finset.mem_univ z)]
    have herase : (∑ r ∈ Finset.univ.erase z,
        if r ∈ T then if r = z then ell r - 1 else ell r else 0) =
      ∑ r ∈ Finset.univ.erase z, if r ∈ T then ell r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      simp [Finset.ne_of_mem_erase hr]
    rw [herase]; simp [hzt, hpos]; omega
  · unfold rowMass decRow
    have heq : (∑ r, if r ∈ T then if r = z then ell r - 1 else ell r else 0) =
      ∑ r, if r ∈ T then ell r else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrz : r = z
      · subst r; simp [hzt]
      · simp [hrz]
    rw [heq]; simp [hzt]

private lemma sum_row_addUnit (a : R → U → ℕ) (z r : R) (u : U) :
    (∑ w, addUnit a z u r w) = (∑ w, a r w) + if r = z then 1 else 0 := by
  classical
  unfold addUnit; rw [Finset.sum_add_distrib]
  by_cases hr : r = z <;> simp [hr]

private lemma sum_col_addUnit (a : R → U → ℕ) (z : R) (u w : U) :
    (∑ r, addUnit a z u r w) = (∑ r, a r w) + if w = u then 1 else 0 := by
  classical
  unfold addUnit; rw [Finset.sum_add_distrib]
  by_cases hw : w = u <;> simp [hw]

private lemma rowMass_insert_singleton (ell : R → ℕ) (T : Finset R) (z : R)
    (hz : z ∉ T) : rowMass ell (T ∪ {z}) = rowMass ell T + ell z := by
  classical
  calc
    rowMass ell (T ∪ {z}) =
        ∑ r, ((if r ∈ T then ell r else 0) + (if r = z then ell r else 0)) := by
      unfold rowMass; apply Finset.sum_congr rfl; intro r _
      by_cases hrT : r ∈ T <;> by_cases hrz : r = z <;> simp [hrT, hrz, hz]
    _ = rowMass ell T + ell z := by rw [Finset.sum_add_distrib]; simp [rowMass]

private lemma pairMass_insert_singleton (k : R → U → ℕ) (T : Finset R) (z : R)
    (w : U) (hz : z ∉ T) :
    pairMass k (T ∪ {z}) w = pairMass k T w + k z w := by
  classical
  calc
    pairMass k (T ∪ {z}) w =
        ∑ r, ((if r ∈ T then k r w else 0) + (if r = z then k r w else 0)) := by
      unfold pairMass; apply Finset.sum_congr rfl; intro r _
      by_cases hrT : r ∈ T <;> by_cases hrz : r = z <;> simp [hrT, hrz, hz]
    _ = pairMass k T w + k z w := by rw [Finset.sum_add_distrib]; simp [pairMass]

private lemma rowMass_union (ell : R → ℕ) (A B : Finset R) :
    rowMass ell A + rowMass ell B = rowMass ell (A ∩ B) + rowMass ell (A ∪ B) := by
  classical
  unfold rowMass; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  by_cases hA : r ∈ A <;> by_cases hB : r ∈ B <;> simp [hA, hB]

private lemma pairMass_mono (k : R → U → ℕ) {A B : Finset R} (hAB : A ⊆ B) (w : U) :
    pairMass k A w ≤ pairMass k B w := by
  classical
  unfold pairMass; apply Finset.sum_le_sum; intro r _
  by_cases hA : r ∈ A
  · simp [hA, hAB hA]
  · simp [hA]

private lemma pairMass_union (k : R → U → ℕ) (A B : Finset R) (w : U) :
    pairMass k A w + pairMass k B w =
      pairMass k (A ∩ B) w + pairMass k (A ∪ B) w := by
  classical
  unfold pairMass; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  by_cases hA : r ∈ A <;> by_cases hB : r ∈ B <;> simp [hA, hB]

private lemma min_submod (c a b i o : ℕ) (hiA : i ≤ a) (hiB : i ≤ b)
    (hAo : a ≤ o) (hBo : b ≤ o) (hsum : a + b = i + o) :
    min c a + min c b ≥ min c i + min c o := by
  by_cases hca : c ≤ a <;> by_cases hcb : c ≤ b <;>
    by_cases hci : c ≤ i <;> by_cases hco : c ≤ o <;>
    simp [Nat.min_def, hca, hcb, hci, hco] <;> omega

private lemma cutMass_submod (k : R → U → ℕ) (c : U → ℕ) (A B : Finset R) :
    cutMass k c A + cutMass k c B ≥
      cutMass k c (A ∩ B) + cutMass k c (A ∪ B) := by
  classical
  unfold cutMass; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro w _
  exact min_submod (c w) _ _ _ _
    (pairMass_mono k Finset.inter_subset_left w)
    (pairMass_mono k Finset.inter_subset_right w)
    (pairMass_mono k Finset.subset_union_left w)
    (pairMass_mono k Finset.subset_union_right w)
    (pairMass_union k A B w)

theorem exists_allocation_iff_cutFeasible (ell : R → ℕ) (k : R → U → ℕ)
    (c : U → ℕ) :
    (∃ a, Allocation ell k c a) ↔ CutFeasible ell k c := by
  classical
  constructor
  · rintro ⟨a, hadm, hrows, hcols⟩ T
    change rowMass ell T ≤ cutMass k c T
    have hrowform : rowMass ell T = ∑ r ∈ T, ell r := by simp [rowMass]
    have hpairform (w : U) : pairMass k T w = ∑ r ∈ T, k r w := by simp [pairMass]
    rw [hrowform]; unfold cutMass; simp_rw [hpairform]
    calc
      (∑ r ∈ T, ell r) = ∑ w, ∑ r ∈ T, a r w := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => (hrows r).symm
      _ ≤ ∑ w, min (c w) (∑ r ∈ T, k r w) :=
        Finset.sum_le_sum fun w _ => le_min
          (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
            (fun _ _ _ => Nat.zero_le _)) (hcols w))
          (Finset.sum_le_sum fun r _ => hadm r w)
  · intro hcut
    let total (e : R → ℕ) := ∑ r, e r
    suffices hrec : ∀ n (e : R → ℕ) (q : R → U → ℕ) (d : U → ℕ),
        total e = n → CutFeasible e q d → ∃ a, Allocation e q d a by
      exact hrec (total ell) ell k c rfl hcut
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro e q d htotal hfeas
      by_cases hn : n = 0
      · rw [hn] at htotal
        have hezero : ∀ r, e r = 0 := fun r => by
          have hle := Finset.single_le_sum (s := Finset.univ) (f := e)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          have hsum0 : (∑ r, e r) = 0 := htotal
          omega
        exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun r => by simp [hezero], fun _ => by simp⟩
      · have hex : ∃ z, 0 < e z := by
          by_contra hnone; push_neg at hnone
          have hsum0 : total e = 0 := by
            simp [total, show ∀ z, e z = 0 from fun z => by have := hnone z; omega]
          omega
        obtain ⟨z, hzpos⟩ := hex
        let tight : Finset (Finset R) := Finset.univ.filter fun T =>
          z ∉ T ∧ rowMass e T = cutMass q d T
        have htight_ne : tight.Nonempty := ⟨∅, by simp [tight, rowMass, cutMass, pairMass]⟩
        obtain ⟨T₀, hT₀mem, hT₀max⟩ := Finset.exists_max_image tight Finset.card htight_ne
        have hT₀not : z ∉ T₀ := (Finset.mem_filter.mp hT₀mem).2.1
        have hT₀eq : rowMass e T₀ = cutMass q d T₀ := (Finset.mem_filter.mp hT₀mem).2.2
        have hcontains : ∀ S, z ∉ S → rowMass e S = cutMass q d S → S ⊆ T₀ := by
          intro S hSnot hSeq
          by_contra hnot
          let X := T₀ ∪ S
          have hrowmod := rowMass_union e T₀ S
          have hsubmod := cutMass_submod q d T₀ S
          have hIle := hfeas (T₀ ∩ S)
          have hUle := hfeas X
          have hXeq : rowMass e X = cutMass q d X := by
            rw [hT₀eq, hSeq] at hrowmod
            change rowMass e (T₀ ∪ S) ≤ cutMass q d (T₀ ∪ S) at hUle
            change rowMass e (T₀ ∪ S) = cutMass q d (T₀ ∪ S); omega
          have hmaxcard := hT₀max X (by simp [tight, X, hT₀not, hSnot, hXeq])
          have hproper : T₀ ⊂ X := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_union_left, fun heq => hnot (fun x hx => heq ▸ Finset.mem_union_right _ hx)⟩
          exact (not_lt_of_ge hmaxcard) (Finset.card_lt_card hproper)
        have hinc : ∃ u, min (d u) (pairMass q T₀ u + q z u) >
            min (d u) (pairMass q T₀ u) := by
          by_contra hnone; push_neg at hnone
          have hcutEq : cutMass q d (T₀ ∪ {z}) = cutMass q d T₀ := by
            unfold cutMass; apply Finset.sum_congr rfl; intro u _
            rw [pairMass_insert_singleton q T₀ z u hT₀not]
            exact le_antisymm (hnone u) (min_le_min le_rfl (Nat.le_add_right _ _))
          have hbad := hfeas (T₀ ∪ {z})
          rw [rowMass_insert_singleton e T₀ z hT₀not, hT₀eq, hcutEq] at hbad; omega
        obtain ⟨u, huinc⟩ := hinc
        have hqu : 0 < q z u := by
          by_contra h
          have hq0 : q z u = 0 := by omega
          rw [hq0, Nat.add_zero] at huinc
          omega
        have hTs : pairMass q T₀ u < d u := by
          by_contra h
          have hs : d u ≤ pairMass q T₀ u := by omega
          rw [Nat.min_eq_left (by omega : d u ≤ pairMass q T₀ u + q z u), Nat.min_eq_left hs] at huinc
          omega
        let e' := decRow e z; let q' := decPair q z u; let d' := decColumn d u
        have hcut' : CutFeasible e' q' d' := by
          intro S
          rw [rowMass_decRow e S z hzpos, cutMass_decPairColumn q d S z u hqu (by omega)]
          by_cases hzS : z ∈ S
          · simp [hzS]; have := hfeas S; omega
          · by_cases hsmall : pairMass q S u < d u
            · simp [hzS, hsmall]; exact hfeas S
            · have hnotTight : rowMass e S < cutMass q d S := by
                by_contra hge
                have hSeq : rowMass e S = cutMass q d S := by have := hfeas S; omega
                have hmono := pairMass_mono q (hcontains S hzS hSeq) u; omega
              simp [hzS, hsmall]; omega
        have htotal' : total e' = n - 1 := by
          calc
            total e' = rowMass e' Finset.univ := by simp [total, rowMass]
            _ = rowMass e Finset.univ - 1 := by
              simpa [e'] using rowMass_decRow e Finset.univ z hzpos
            _ = n - 1 := by simp [total, rowMass] at htotal ⊢; omega
        obtain ⟨a', ha'⟩ := ih (n - 1) (by omega) e' q' d' htotal' hcut'
        refine ⟨addUnit a' z u, ?_, ?_, ?_⟩
        · intro r w
          by_cases hp : r = z ∧ w = u
          · have hb := ha'.1 r w; simp [hp, q', decPair] at hb; simp [addUnit, hp]; omega
          · have hb := ha'.1 r w
            rw [show q' r w = q r w by simp [q', decPair, hp]] at hb
            simpa [addUnit, hp] using hb
        · intro r; rw [sum_row_addUnit]
          by_cases hr : r = z
          · subst r; have := ha'.2.1 z; simp [e', decRow] at this; simp [this]; omega
          · have := ha'.2.1 r; simp [e', decRow, hr] at this; simp [hr, this]
        · intro w; rw [sum_col_addUnit]
          by_cases hw : w = u
          · subst w; have := ha'.2.2 u; simp [d', decColumn] at this; simp [this]; omega
          · have := ha'.2.2 w; simp [d', decColumn, hw] at this; simp [hw, this]

end Bipartite

/-! ### Part 2: Integral directed flows and max-flow / min-cut -/

section DirectedFlow

variable {V : Type u} [Fintype V] [DecidableEq V]

def directedCutCapacity (cap : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then cap u v else 0

/-- Exact signed divergence balance for a `q`-unit flow from `s` to `t`. -/
def DirectedFlowBalance (f : V → V → ℕ) (s t : V) (q : ℕ) : Prop :=
  ∀ v, (∑ w, f v w) + (if v = t then q else 0) =
    (∑ u, f u v) + (if v = s then q else 0)

private def internalFlowMass (f : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u, ∑ v, if u ∈ S ∧ v ∈ S then f u v else 0

private def outgoingBoundaryMass (f : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then f u v else 0

private def incomingBoundaryMass (f : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u, ∑ v, if u ∉ S ∧ v ∈ S then f u v else 0

private theorem outgoing_mass_split (f : V → V → ℕ) (S : Finset V) :
    (∑ u, if u ∈ S then ∑ v, f u v else 0) =
      internalFlowMass f S + outgoingBoundaryMass f S := by
  classical
  unfold internalFlowMass outgoingBoundaryMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  by_cases huS : u ∈ S
  · simp only [if_pos huS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by by_cases hvS : v ∈ S <;> simp [huS, hvS]
  · simp [huS]

private theorem incoming_mass_split (f : V → V → ℕ) (S : Finset V) :
    (∑ v, if v ∈ S then ∑ u, f u v else 0) =
      internalFlowMass f S + incomingBoundaryMass f S := by
  classical
  unfold internalFlowMass incomingBoundaryMass
  rw [Finset.sum_comm (f := fun u v => if u ∈ S ∧ v ∈ S then f u v else 0),
      Finset.sum_comm (f := fun u v => if u ∉ S ∧ v ∈ S then f u v else 0),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _
  by_cases hvS : v ∈ S
  · simp only [if_pos hvS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by by_cases huS : u ∈ S <;> simp [huS, hvS]
  · simp [hvS]

theorem flow_satisfies_cutBounds (cap f : V → V → ℕ) (s t : V) (q : ℕ)
    (hcap : ∀ u v, u ≠ v → f u v ≤ cap u v)
    (hflow : DirectedFlowBalance f s t q) :
    ∀ S : Finset V, s ∈ S → t ∉ S → q ≤ directedCutCapacity cap S := by
  classical
  intro S hs ht
  have hsum :
      (∑ v, if v ∈ S then ∑ w, f v w else 0) + (∑ v, if v ∈ S then if v = t then q else 0 else 0) =
      (∑ v, if v ∈ S then ∑ u, f u v else 0) + (∑ v, if v ∈ S then if v = s then q else 0 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    by_cases hv : v ∈ S <;> simp [hv, hflow v]
  have ht0 : (∑ v, if v ∈ S then if v = t then q else 0 else 0) = 0 :=
    Finset.sum_eq_zero fun v _ => by by_cases hv : v = t <;> simp [hv, ht]
  have hsQ : (∑ v, if v ∈ S then if v = s then q else 0 else 0) = q := by
    rw [Finset.sum_eq_single s]
    · simp [hs]
    · intro v _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ s))
  rw [ht0, hsQ, outgoing_mass_split, incoming_mass_split] at hsum
  have hle : outgoingBoundaryMass f S ≤ directedCutCapacity cap S := by
    unfold outgoingBoundaryMass directedCutCapacity
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    by_cases hcross : u ∈ S ∧ v ∉ S
    · have hne : u ≠ v := fun heq => hcross.2 (heq ▸ hcross.1)
      simp [hcross, hcap u v hne]
    · simp [hcross]
  omega

private theorem rowMass_eq_card_slack (M q : ℕ) (s : V) (S : Finset V) :
    rowMass (fun u => M + if u = s then q else 0) S =
      S.card * M + if s ∈ S then q else 0 := by
  classical
  calc
    rowMass (fun u => M + if u = s then q else 0) S =
        (∑ u, if u ∈ S then M else 0) + (∑ u, if u ∈ S then if u = s then q else 0 else 0) := by
      unfold rowMass; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by by_cases hu : u ∈ S <;> simp [hu]
    _ = S.card * M + if s ∈ S then q else 0 := by
      congr 1
      · simp [Finset.sum_ite_mem, mul_comm]
      · by_cases hs : s ∈ S
        · rw [Finset.sum_eq_single s]
          · simp [hs]
          · intro u _ hne; simp [hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ s))
        · simp only [if_neg hs]
          exact Finset.sum_eq_zero fun u _ => by by_cases hu : u = s <;> simp [hu, hs]

private theorem pairMass_offdiag_le_total (cap diag : V → V → ℕ) (M : ℕ)
    (hM : (∑ u, ∑ v, cap u v) ≤ M) (S : Finset V) (v : V) (hv : v ∉ S) :
    pairMass (fun u w => if u = w then diag u w else cap u w) S v ≤ M := by
  classical
  have hpairs : pairMass (fun u w => if u = w then diag u w else cap u w) S v =
      ∑ u, if u ∈ S then cap u v else 0 := by
    unfold pairMass; apply Finset.sum_congr rfl; intro u _
    by_cases hmem : u ∈ S
    · simp [hmem, show u ≠ v from fun h => hv (h ▸ hmem)]
    · simp [hmem]
  rw [hpairs]
  have hle : (∑ u, if u ∈ S then cap u v else 0) ≤ ∑ u, cap u v :=
    Finset.sum_le_sum fun u _ => by split_ifs <;> omega
  have hcol : (∑ u, cap u v) ≤ ∑ u, ∑ w, cap u w :=
    Finset.sum_le_sum fun u _ => Finset.single_le_sum (s := Finset.univ)
      (f := fun w => cap u w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  omega

private theorem directedCut_eq_externalPair (cap : V → V → ℕ) (S : Finset V) :
    directedCutCapacity cap S = ∑ v, if v ∉ S then pairMass cap S v else 0 := by
  classical
  unfold directedCutCapacity pairMass; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => by by_cases hmem : v ∈ S <;> simp [hmem]

/-- Integral directed max-flow from all directed cut bounds. -/
theorem exists_integralFlow_of_cutBounds
    (cap : V → V → ℕ) (s t : V) (q : ℕ)
    (hcut : ∀ S : Finset V, s ∈ S → t ∉ S → q ≤ directedCutCapacity cap S) :
    ∃ f : V → V → ℕ,
      (∀ u v, u ≠ v → f u v ≤ cap u v) ∧
      (∀ v, f v v = 0) ∧
      DirectedFlowBalance f s t q := by
  classical
  let M : ℕ := q + ∑ u, ∑ v, cap u v
  let row : V → ℕ := fun u => M + if u = s then q else 0
  let col : V → ℕ := fun v => M + if v = t then q else 0
  let pair : V → V → ℕ := fun u v => if u = v then col v else cap u v
  have hM : (∑ u, ∑ v, cap u v) ≤ M := by dsimp [M]; omega
  have hrows : (∑ u, row u) = Fintype.card V * M + q := by
    simp [row, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, mul_comm]
  have hcols : (∑ v, col v) = Fintype.card V * M + q := by
    simp [col, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, mul_comm]
  have htotal : (∑ u, row u) = ∑ v, col v := hrows.trans hcols.symm
  have hcutFeasible : CutFeasible row pair col := by
    intro S
    have hrow := rowMass_eq_card_slack M q s S
    have hcutExt := directedCut_eq_externalPair cap S
    have hcolterm (v : V) :
        min (col v) (pairMass pair S v) =
          if v ∈ S then col v else pairMass cap S v := by
      by_cases hv : v ∈ S
      · have hpair : col v ≤ pairMass pair S v := by
          unfold pairMass
          have hsingle := Finset.single_le_sum (s := S) (f := fun u => pair u v)
            (fun _ _ => Nat.zero_le _) hv
          rw [show (∑ u ∈ S, pair u v) = ∑ u, if u ∈ S then pair u v else 0 by
            simp [Finset.sum_filter]] at hsingle
          exact le_trans (by simp [pair]) hsingle
        rw [Nat.min_eq_left hpair]; simp [hv]
      · have hpair := pairMass_offdiag_le_total cap (fun _ w => col w) M hM S v hv
        have hpairs : pairMass pair S v = pairMass cap S v := by
          unfold pairMass; apply Finset.sum_congr rfl; intro u _
          by_cases huS : u ∈ S
          · simp [pair, huS, show u ≠ v from fun h => hv (h ▸ huS)]
          · simp [huS]
        have hle : pairMass pair S v ≤ col v := le_trans hpair (by dsimp [col]; omega)
        rw [Nat.min_eq_right hle, hpairs]; simp [hv]
    have hcutmass : cutMass pair col S =
        (∑ v, if v ∈ S then col v else 0) + directedCutCapacity cap S := by
      unfold cutMass; simp_rw [hcolterm]
      rw [show (∑ v, if v ∈ S then col v else pairMass cap S v) =
          ∑ v, ((if v ∈ S then col v else 0) + (if v ∉ S then pairMass cap S v else 0)) from
          Finset.sum_congr rfl fun v _ => by by_cases hmem : v ∈ S <;> simp [hmem],
          Finset.sum_add_distrib, ← hcutExt]
    have hinsideCol : (∑ v, if v ∈ S then col v else 0) =
        S.card * M + if t ∈ S then q else 0 := by
      simpa [rowMass, col] using rowMass_eq_card_slack M q t S
    change rowMass row S ≤ cutMass pair col S
    rw [hrow, hcutmass, hinsideCol]
    by_cases hs : s ∈ S <;> by_cases ht : t ∈ S <;> simp [hs, ht]
    · exact hcut S hs ht
    · omega
  obtain ⟨a, ha⟩ := (exists_allocation_iff_cutFeasible row pair col).2 hcutFeasible
  have hcolsExact : ∀ v, (∑ u, a u v) = col v := by
    intro v; by_contra hne
    have hlt : (∑ u, a u v) < col v := Nat.lt_of_le_of_ne (ha.2.2 v) hne
    have htotalA : (∑ v, ∑ u, a u v) = ∑ v, col v := by
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun u _ => ha.2.1 u).trans htotal
    rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun v => ∑ u, a u v) (Finset.mem_univ v),
        ← Finset.sum_erase_add (s := Finset.univ) (f := col) (Finset.mem_univ v)] at htotalA
    have hrest : (∑ w ∈ Finset.univ.erase v, ∑ u, a u w) ≤
        ∑ w ∈ Finset.univ.erase v, col w := Finset.sum_le_sum fun w _ => ha.2.2 w
    omega
  let f : V → V → ℕ := fun u v => if u = v then 0 else a u v
  refine ⟨f, fun u v huv => by simpa [f, pair, huv] using ha.1 u v, fun v => by simp [f], ?_⟩
  intro v
  have hrowDiag : (∑ w, f v w) + a v v = ∑ w, a v w := by
    have hsum : (∑ w, f v w) = ∑ w ∈ Finset.univ.erase v, a v w := by
      rw [show (∑ w, f v w) = ∑ w, if w = v then 0 else a v w from
            Finset.sum_congr rfl fun w _ => by simp [f, eq_comm],
          ← Finset.sum_erase_add (s := Finset.univ)
            (f := fun w => if w = v then 0 else a v w) (Finset.mem_univ v)]
      simp only [↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun w hw => by simp [Finset.ne_of_mem_erase hw]
    rw [hsum]
    simpa [Nat.add_comm] using Finset.sum_erase_add (s := Finset.univ) (f := fun w => a v w) (Finset.mem_univ v)
  have hcolDiag : (∑ u, f u v) + a v v = ∑ u, a u v := by
    have hsum : (∑ u, f u v) = ∑ u ∈ Finset.univ.erase v, a u v := by
      rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun u => f u v) (Finset.mem_univ v)]
      simp only [f, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun u hu => by simp [Finset.ne_of_mem_erase hu]
    rw [hsum]
    simpa [Nat.add_comm] using Finset.sum_erase_add (s := Finset.univ) (f := fun u => a u v) (Finset.mem_univ v)
  rw [ha.2.1 v] at hrowDiag
  rw [hcolsExact v] at hcolDiag
  dsimp [row, col] at hrowDiag hcolDiag
  omega

/-- Integral directed max-flow / min-cut equivalence. -/
theorem exists_integralFlow_iff_cutBounds (cap : V → V → ℕ) (s t : V) (q : ℕ) :
    (∀ S : Finset V, s ∈ S → t ∉ S → q ≤ directedCutCapacity cap S) ↔
      ∃ f : V → V → ℕ,
        (∀ u v, u ≠ v → f u v ≤ cap u v) ∧
        (∀ v, f v v = 0) ∧ DirectedFlowBalance f s t q :=
  ⟨exists_integralFlow_of_cutBounds cap s t q,
   fun ⟨f, hcap, _, hflow⟩ S hs ht => flow_satisfies_cutBounds cap f s t q hcap hflow S hs ht⟩

end DirectedFlow

/-! ### Part 3: Trace multiplicities and vertex-simple unit path decomposition -/

section PathDecomposition

variable {V : Type u} [Fintype V] [DecidableEq V]

def traceMultiplicity (moves : List (V × V)) (u v : V) : ℕ := moves.count (u, v)
def traceOutgoing (moves : List (V × V)) (u : V) : ℕ := (moves.map Prod.fst).count u
def traceIncoming (moves : List (V × V)) (v : V) : ℕ := (moves.map Prod.snd).count v

lemma sum_traceMultiplicity_left (moves : List (V × V)) (u : V) :
    (∑ v, traceMultiplicity moves u v) = traceOutgoing moves u := by
  classical
  induction moves with
  | nil => simp [traceMultiplicity, traceOutgoing]
  | cons e moves ih =>
      rcases e with ⟨a, b⟩
      calc
        (∑ v, traceMultiplicity ((a, b) :: moves) u v) =
            (∑ v, traceMultiplicity moves u v) + (if a = u then 1 else 0) := by
          simp only [traceMultiplicity, List.count_cons, Finset.sum_add_distrib]
          by_cases hau : a = u <;> simp [hau]
        _ = traceOutgoing ((a, b) :: moves) u := by
          rw [ih]; by_cases hau : a = u <;> simp [traceOutgoing, List.map_cons, hau]

lemma sum_traceMultiplicity_right (moves : List (V × V)) (v : V) :
    (∑ u, traceMultiplicity moves u v) = traceIncoming moves v := by
  classical
  induction moves with
  | nil => simp [traceMultiplicity, traceIncoming]
  | cons e moves ih =>
      rcases e with ⟨a, b⟩
      calc
        (∑ u, traceMultiplicity ((a, b) :: moves) u v) =
            (∑ u, traceMultiplicity moves u v) + (if b = v then 1 else 0) := by
          simp only [traceMultiplicity, List.count_cons, Finset.sum_add_distrib]
          by_cases hbv : b = v <;> simp [hbv]
        _ = traceIncoming ((a, b) :: moves) v := by
          rw [ih]; by_cases hbv : b = v <;> simp [traceIncoming, List.map_cons, hbv]

@[instance_reducible]
def relationQuiver (R : V → V → Prop) : Quiver V := ⟨fun a b => PLift (R a b)⟩

theorem transGen_to_quiverPath (R : V → V → Prop) {a b : V}
    (h : Relation.TransGen R a b) :
    letI : Quiver V := relationQuiver R
    ∃ p : Quiver.Path a b, 0 < p.length := by
  letI : Quiver V := relationQuiver R
  induction h with
  | single hab => exact ⟨Quiver.Path.nil.cons ⟨hab⟩, by simp⟩
  | tail _ hbc ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p.cons ⟨hbc⟩, by simp [Quiver.Path.length_cons, hp]⟩

def pathEdges [Quiver V] {a : V} : ∀ {b : V}, Quiver.Path a b → List (V × V)
  | _, .nil => []
  | b, @Quiver.Path.cons _ _ _ c _ p _ => pathEdges p ++ [(c, b)]

def pathMultiplicity [Quiver V] {a b : V} (p : Quiver.Path a b) (u v : V) : ℕ :=
  traceMultiplicity (pathEdges p) u v

theorem pathEdges_map_fst [Quiver V] {a b : V} (p : Quiver.Path a b) :
    (pathEdges p).map Prod.fst = p.vertices.dropLast := by
  induction p with
  | nil => simp [pathEdges]
  | cons p _ ih => simpa [pathEdges, ih, Quiver.Path.vertices_cons] using Quiver.Path.dropLast_append_end_eq p

theorem pathEdges_map_snd [Quiver V] {a b : V} (p : Quiver.Path a b) :
    (pathEdges p).map Prod.snd = p.vertices.tail := by
  induction p with
  | nil => simp [pathEdges]
  | cons p _ ih => simp [pathEdges, ih, Quiver.Path.vertices_cons, List.tail_append_of_ne_nil p.vertices_ne_nil]

theorem pathEdges_nodup [Quiver V] {a b : V} (p : Quiver.Path a b)
    (hsrc : p.vertices.dropLast.Nodup) : (pathEdges p).Nodup := by
  have hndfst : ((pathEdges p).map Prod.fst).Nodup := by simpa only [pathEdges_map_fst] using hsrc
  have hpair : (pathEdges p).Pairwise (fun e₁ e₂ => e₁.1 ≠ e₂.1) :=
    List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hndfst)
  exact List.nodup_iff_pairwise_ne.mpr (hpair.imp fun hne heq => hne (congrArg Prod.fst heq))

theorem pathEdges_count_le_one [Quiver V] {a b : V} (p : Quiver.Path a b)
    (hsrc : p.vertices.dropLast.Nodup) (u v : V) : (pathEdges p).count (u, v) ≤ 1 :=
  List.nodup_iff_count_le_one.mp (pathEdges_nodup p hsrc) (u, v)

theorem simplePathMultiplicity_le_one {s t : V} [Quiver V] (p : Quiver.Path s t)
    (hsimple : p.vertices.Nodup) (u v : V) : pathMultiplicity p u v ≤ 1 :=
  pathEdges_count_le_one p (List.Nodup.sublist (List.dropLast_sublist p.vertices) hsimple) u v

private theorem path_of_chain (R : V → V → Prop) {l : List V}
    (hchain : l.IsChain R) {a b : V}
    (hhead : l.head? = some a) (hlast : l.getLast? = some b) :
    letI : Quiver V := relationQuiver R
    ∃ p : Quiver.Path a b, p.vertices = l := by
  letI : Quiver V := relationQuiver R
  cases l with
  | nil => simp at hhead
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.head?_cons, List.getLast?_singleton] at hhead hlast
      have ha : x = a := Option.some.inj hhead
      have hb : x = b := Option.some.inj hlast
      subst a; subst b; exact ⟨Quiver.Path.nil, by simp⟩
    | cons y ys =>
      rcases (List.isChain_cons_iff R x (y :: ys)).mp hchain with hempty | ⟨y', ys', hxy, htail, heq⟩
      · simp at hempty
      · injection heq with hy hys; subst y'; subst ys'
        have ha : x = a := Option.some.inj hhead; subst a
        obtain ⟨p, hp⟩ := path_of_chain R htail rfl hlast
        refine ⟨(Quiver.Hom.toPath (PLift.up hxy)).comp p, ?_⟩
        rw [Quiver.Path.vertices_comp, hp]; simp [Quiver.Path.vertices, Quiver.Path.vertices_cons]

private theorem erase_repeated_index_chain (R : V → V → Prop)
    (l : List V) (hchain : l.IsChain R) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length) (hij : i < j)
    (heq : l[i] = l[j]) :
    let l' := l.take (i + 1) ++ l.drop (j + 1)
    l'.IsChain R ∧ l'.length < l.length ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? := by
  dsimp
  let l₁ := l.take (i + 1); let l₂ := l.drop (j + 1)
  have hlen : l₁.length = i + 1 := by
    simp [l₁, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length)]
  have hlastLeft : l₁.getLast? = some l[i] := by simp [l₁, List.getLast?_take, hi]
  have hhead : l₁.head? = l.head? := by simp [l₁, List.head?_take, hi]
  have hshort : (l₁ ++ l₂).length < l.length := by
    rw [List.length_append, hlen, show l₂.length = l.length - (j + 1) from List.length_drop]; omega
  have hlne : l ≠ [] := fun h => by subst l; simp at hi
  have hheadApp : (l₁ ++ l₂).head? = l.head? := by
    rw [List.head?_append, hhead]
    cases hh : l.head? with
    | none => exact False.elim (hlne (by simpa using hh))
    | some _ => simp
  by_cases htail : j + 1 < l.length
  · have hheadRight : l₂.head? = some l[j + 1] := by simp [l₂, List.head?_drop, htail]
    have hrel : R l[j] l[j + 1] := by
      have hpairs := List.isChain_iff_forall₂.mp hchain
      have hrel' := hpairs.get (i := j) (by rw [List.length_dropLast]; omega)
        (by rw [List.length_tail]; omega)
      simpa only [List.get_eq_getElem, List.getElem_dropLast, List.getElem_tail] using hrel'
    have hnewChain : (l₁ ++ l₂).IsChain R :=
      List.IsChain.append (hchain.take _) (hchain.drop _) fun x hx y hy => by
        rw [hlastLeft] at hx; rw [hheadRight] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        subst x; subst y; rw [heq]; exact hrel
    have hlastRight : l₂.getLast? = l.getLast? := by
      simp [l₂, List.getLast?_drop, Nat.not_le.mpr htail]
    have hlastApp : (l₁ ++ l₂).getLast? = l.getLast? := by
      rw [List.getLast?_append, hlastRight]
      cases hh : l.getLast? with
      | none => exact False.elim (hlne (by simpa using hh))
      | some _ => simp
    exact ⟨hnewChain, hshort, hheadApp, hlastApp⟩
  · have hdropNil : l₂ = [] := List.drop_eq_nil_iff.mpr (by omega)
    have hlastApp : (l₁ ++ l₂).getLast? = l.getLast? := by
      rw [List.getLast?_append, hdropNil, List.getLast?_nil, Option.none_or, hlastLeft,
          List.getLast?_eq_getElem?, show l.length - 1 = j by omega, List.getElem?_eq_getElem hj]
      exact congrArg some heq
    have hnewChain : (l₁ ++ l₂).IsChain R := by
      have : l₁ ++ l₂ = l.take (i + 1) := by simp [l₁, hdropNil]
      rw [this]; exact hchain.take (i + 1)
    exact ⟨hnewChain, hshort, hheadApp, hlastApp⟩

private theorem path_vertices_isChain (R : V → V → Prop) :
    letI : Quiver V := relationQuiver R
    ∀ {a b : V} (p : Quiver.Path a b), p.vertices.IsChain R := by
  letI : Quiver V := relationQuiver R
  intro a b p
  induction p with
  | nil => simp [Quiver.Path.vertices]
  | cons p e ih =>
      rw [Quiver.Path.vertices_cons, List.concat_eq_append]
      apply List.IsChain.append ih (List.isChain_singleton _)
      intro x hx y hy
      have hlast : p.vertices.getLast? = some p.end := by
        rw [List.getLast?_eq_some_getLast p.vertices_ne_nil]
        exact congrArg some (Quiver.Path.vertices_getLast p)
      rw [hlast] at hx
      have hx' : x = p.end := by simpa using hx.symm
      have hy' : y = (p.cons e).end := by simpa using hy.symm
      subst x; subst y; exact e.down

private theorem pathEdges_supported_of_vertices_chain {R : V → V → Prop}
    [Quiver V] {a b : V} (p : Quiver.Path a b) (hchain : p.vertices.IsChain R) :
    ∀ e ∈ pathEdges p, R e.1 e.2 := by
  induction p with
  | nil => simp [pathEdges]
  | cons p edge ih =>
      have hchain' : (p.vertices ++ [(p.cons edge).end]).IsChain R := by
        simpa [Quiver.Path.vertices_cons, List.concat_eq_append] using hchain
      have hparts := List.isChain_append.mp hchain'
      have hlast : p.vertices.getLast? = some p.end := by
        rw [List.getLast?_eq_some_getLast p.vertices_ne_nil]
        exact congrArg some (Quiver.Path.vertices_getLast p)
      intro e he; rw [pathEdges] at he
      rcases List.mem_append.mp he with hpre | hlastEdge
      · exact ih hparts.1 e hpre
      · simp only [List.mem_singleton] at hlastEdge; rcases hlastEdge with rfl
        exact hparts.2.2 p.end (by rw [hlast]; exact rfl) (p.cons edge).end rfl

theorem positive_divergence_has_transGen_path
    (f : V → V → ℕ) (s t : V) (q : ℕ) (hst : s ≠ t)
    (hbal : DirectedFlowBalance f s t q) (hq : 0 < q) :
    Relation.TransGen (fun u v => 0 < f u v) s t := by
  classical
  by_contra hnot
  let S : Finset V := Finset.univ.filter fun v => v = s ∨ Relation.TransGen (fun u v => 0 < f u v) s v
  have hs : s ∈ S := by simp [S]
  have ht : t ∉ S := fun hmem => by
    rcases (Finset.mem_filter.mp hmem).2 with heq | hr
    · exact hst heq.symm
    · exact hnot hr
  have hcut := flow_satisfies_cutBounds f f s t q (fun _ _ _ => le_rfl) hbal S hs ht
  have houtzero : directedCutCapacity f S = 0 :=
    Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
      split_ifs with hcross
      · have hz : f u v = 0 := by
          by_contra hn
          have huR := (Finset.mem_filter.mp hcross.1).2
          have hvR : Relation.TransGen (fun a b => 0 < f a b) s v := by
            rcases huR with rfl | huR
            · exact Relation.TransGen.single (Nat.pos_of_ne_zero hn)
            · exact Relation.TransGen.tail huR (Nat.pos_of_ne_zero hn)
          exact hcross.2 (by simp [S, hvR])
        simp [hz]
      · rfl
  rw [houtzero] at hcut; omega

theorem positive_divergence_has_simple_path_in_base
    (f base : V → V → ℕ) (s t : V) (q : ℕ) (hst : s ≠ t)
    (hbal : DirectedFlowBalance f s t q) (hq : 0 < q)
    (hdom : ∀ u v, f u v ≤ base u v) :
    letI : Quiver V := relationQuiver (fun u v => 0 < base u v)
    ∃ p : Quiver.Path s t, p.vertices.Nodup ∧ ∀ e ∈ pathEdges p, 0 < f e.1 e.2 := by
  classical
  let R : V → V → Prop := fun u v => 0 < f u v
  letI : Quiver V := relationQuiver R
  obtain ⟨p₀, _⟩ := transGen_to_quiverPath R (positive_divergence_has_transGen_path f s t q hst hbal hq)
  have hplast : p₀.vertices.getLast? = some t := by
    rw [List.getLast?_eq_some_getLast p₀.vertices_ne_nil]; simp [Quiver.Path.vertices_getLast]
  let P : ℕ → Prop := fun n => ∃ l : List V,
    l.IsChain R ∧ l.head? = some s ∧ l.getLast? = some t ∧ l.length = n
  have hex : ∃ n, P n := ⟨p₀.vertices.length, p₀.vertices, path_vertices_isChain R p₀, by simp, hplast, rfl⟩
  let n := Nat.find hex
  obtain ⟨l, hlchain, hlhead, hllast, hllen⟩ := Nat.find_spec hex
  have hnodup : l.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj hEq; by_contra hne
    rcases (show i < j ∨ j < i by omega) with hij | hji
    · obtain ⟨hc, hlt, hh, ht⟩ := erase_repeated_index_chain R l hlchain i j hi hj hij hEq
      have := Nat.find_min' hex ⟨_, hc, hh.trans hlhead, ht.trans hllast, rfl⟩; omega
    · obtain ⟨hc, hlt, hh, ht⟩ := erase_repeated_index_chain R l hlchain j i hj hi hji hEq.symm
      have := Nat.find_min' hex ⟨_, hc, hh.trans hlhead, ht.trans hllast, rfl⟩; omega
  have hchainBase : l.IsChain (fun u v => 0 < base u v) :=
    hlchain.imp fun _ _ h => lt_of_lt_of_le h (hdom _ _)
  letI : Quiver V := relationQuiver (fun u v => 0 < base u v)
  obtain ⟨p, hpv⟩ := path_of_chain (fun u v => 0 < base u v) hchainBase hlhead hllast
  exact ⟨p, by rwa [hpv], pathEdges_supported_of_vertices_chain p (R := R) (by rwa [hpv])⟩

theorem simplePathMultiplicity_le_flow_of_support {s t : V} [Quiver V]
    (f : V → V → ℕ) (p : Quiver.Path s t) (hsimple : p.vertices.Nodup)
    (hsupported : ∀ e ∈ pathEdges p, 0 < f e.1 e.2) :
    ∀ u v, pathMultiplicity p u v ≤ f u v := by
  intro u v
  by_cases hz : pathMultiplicity p u v = 0
  · simp [hz]
  · have hmem : (u, v) ∈ pathEdges p :=
      List.count_pos_iff.mp (by simpa [pathMultiplicity, traceMultiplicity] using Nat.pos_of_ne_zero hz)
    have hf : 0 < f u v := hsupported (u, v) hmem
    have hone := simplePathMultiplicity_le_one p hsimple u v; omega

theorem pathMultiplicity_balance {s t : V} [Quiver V] (p : Quiver.Path s t) (x : V) :
    (∑ w, pathMultiplicity p x w) + (if x = t then 1 else 0) =
      (∑ u, pathMultiplicity p u x) + (if x = s then 1 else 0) := by
  classical
  have hverticesDrop : p.vertices.dropLast ++ [t] = p.vertices :=
    Quiver.Path.dropLast_append_end_eq p
  have hverticesHead : p.vertices = s :: p.vertices.tail := by
    have hh := p.vertices_head?
    cases hv : p.vertices with
    | nil => exact False.elim (p.vertices_ne_nil hv)
    | cons y ys =>
        have hy : y = s := by simpa [hv] using hh
        rw [hy]; rfl
  have hcountDrop : p.vertices.count x = p.vertices.dropLast.count x + (if x = t then 1 else 0) := by
    rw [← hverticesDrop, List.count_append]
    by_cases h : x = t
    · simp [h]
    · simp [h, List.count_singleton, Ne.symm h]
  have hcountTail : p.vertices.count x = p.vertices.tail.count x + (if x = s then 1 else 0) := by
    rw [hverticesHead, List.count_cons]
    by_cases h : x = s
    · simp [h]
    · simp [h, Ne.symm h]
  change (∑ w, traceMultiplicity (pathEdges p) x w) + (if x = t then 1 else 0) =
      (∑ u, traceMultiplicity (pathEdges p) u x) + (if x = s then 1 else 0)
  rw [sum_traceMultiplicity_left, sum_traceMultiplicity_right]
  change (pathEdges p |>.map Prod.fst).count x + (if x = t then 1 else 0) =
      (pathEdges p |>.map Prod.snd).count x + (if x = s then 1 else 0)
  rw [pathEdges_map_fst, pathEdges_map_snd]
  exact hcountDrop.symm.trans hcountTail

def subtractPathFlow {s t : V} [Quiver V] (f : V → V → ℕ)
    (p : Quiver.Path s t) : V → V → ℕ := fun u v => f u v - pathMultiplicity p u v

theorem subtract_simplePath_preserves_balance
    (f : V → V → ℕ) (s t : V) (q : ℕ) (hst : s ≠ t) (hq : 0 < q)
    (hbal : DirectedFlowBalance f s t q)
    [Quiver V] (p : Quiver.Path s t) (hsimple : p.vertices.Nodup)
    (hsupported : ∀ e ∈ pathEdges p, 0 < f e.1 e.2) :
    DirectedFlowBalance (subtractPathFlow f p) s t (q - 1) := by
  classical
  have hdom := simplePathMultiplicity_le_flow_of_support f p hsimple hsupported
  intro x
  have hfo : (∑ w, subtractPathFlow f p x w) + (∑ w, pathMultiplicity p x w) = ∑ w, f x w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => Nat.sub_add_cancel (hdom x w)
  have hfi : (∑ u, subtractPathFlow f p u x) + (∑ u, pathMultiplicity p u x) = ∑ u, f u x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hdom u x)
  have hflow := hbal x
  have hpath := pathMultiplicity_balance p x
  rw [← hfo, ← hfi] at hflow
  by_cases hxt : x = t
  · have hts : t ≠ s := hst.symm
    subst x; simp [hts] at hflow hpath ⊢; omega
  · by_cases hxs : x = s
    · subst x; simp [hst] at hflow hpath ⊢; omega
    · simp [hxt, hxs] at hflow hpath ⊢; omega

def finPathFamilyMultiplicity {s t : V} [Quiver V] {q : ℕ}
    (paths : Fin q → Quiver.Path s t) (u v : V) : ℕ :=
  ∑ i, pathMultiplicity (paths i) u v

/-- A divergence-`q` integral flow between distinct terminals decomposes into a
`Fin q`-indexed family of vertex-simple unit paths whose aggregate edge
multiplicity is pointwise dominated by the flow. -/
theorem exists_simple_unit_fin_path_decomposition
    (f : V → V → ℕ) (s t : V) (q : ℕ) (hst : s ≠ t)
    (hbal : DirectedFlowBalance f s t q) :
    letI : Quiver V := relationQuiver (fun u v => 0 < f u v)
    ∃ paths : Fin q → Quiver.Path s t,
      (∀ i, (paths i).vertices.Nodup) ∧
      ∀ u v, finPathFamilyMultiplicity paths u v ≤ f u v := by
  classical
  letI : Quiver V := relationQuiver (fun u v => 0 < f u v)
  have go : ∀ (k : ℕ) (g : V → V → ℕ),
      DirectedFlowBalance g s t k → (∀ u v, g u v ≤ f u v) →
      ∃ paths : Fin k → Quiver.Path s t,
        (∀ i, (paths i).vertices.Nodup) ∧
        ∀ u v, finPathFamilyMultiplicity paths u v ≤ g u v := by
    intro k
    induction k with
    | zero =>
        intro _ _ _
        exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ _ => by simp [finPathFamilyMultiplicity]⟩
    | succ k ih =>
        intro g hgBal hgDom
        obtain ⟨p, hpSimple, hpSupport⟩ :=
          positive_divergence_has_simple_path_in_base g f s t (k + 1) hst hgBal (by omega) hgDom
        have hpDom := simplePathMultiplicity_le_flow_of_support g p hpSimple hpSupport
        have hrBal : DirectedFlowBalance (subtractPathFlow g p) s t k := by
          simpa using subtract_simplePath_preserves_balance g s t (k + 1) hst (by omega)
            hgBal p hpSimple hpSupport
        have hrDom : ∀ u v, subtractPathFlow g p u v ≤ f u v :=
          fun u v => (Nat.sub_le (g u v) _).trans (hgDom u v)
        obtain ⟨ps, hpsSimple, hpsDom⟩ := ih (subtractPathFlow g p) hrBal hrDom
        refine ⟨Fin.cases p ps, ?_, ?_⟩
        · intro i; cases i using Fin.cases with
          | zero => exact hpSimple
          | succ j => exact hpsSimple j
        · intro u v
          rw [show finPathFamilyMultiplicity (Fin.cases p ps) u v =
              pathMultiplicity p u v + finPathFamilyMultiplicity ps u v by
              simp [finPathFamilyMultiplicity, Fin.sum_univ_succ]]
          have hexact : pathMultiplicity p u v + subtractPathFlow g p u v = g u v := by
            simpa [subtractPathFlow, Nat.add_comm] using Nat.sub_add_cancel (hpDom u v)
          calc
            pathMultiplicity p u v + finPathFamilyMultiplicity ps u v ≤
                pathMultiplicity p u v + subtractPathFlow g p u v :=
              Nat.add_le_add_left (hpsDom u v) _
            _ = g u v := hexact
  exact go q f hbal (fun _ _ => le_rfl)

end PathDecomposition

end PaperT3.Flow
