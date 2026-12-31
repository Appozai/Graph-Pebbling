import PaperR5.Basic
import PaperR5.FundedCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlated reserve-tree prices, ambient graph bounds, and exact two-row optimization

We formalize:
1. The exact dyadic inequality derived from any embedded reserve tree:
   `∑_{v ∈ X} 2^{-d(v)} e_v ≤ (d - 1) - ∑_v 2^{-d(v)} (b_v - ρ_v) + ∑_{v ≠ r} 2^{-d(v)}`,
   specializing for binary `b` to `d - 1 - (b_r - ρ_r) + ∑_{v ≠ r} 2^{-d(v)} (1 + ρ_v - b_v)`.
2. Ambient graph embedding: any nonwinner on an ambient graph `G` containing a spanning tree
   `T` obeys the tree losing-capacity and dyadic price bounds; nonnegative combinations of two
   rows on the same excess set yield a rational upper bound on total excess `∑_{i ∈ X} e_i`.
3. Exact two-row price optimization: for two supplied rows `A e ≤ R_A`, `B e ≤ R_B` with
   positive coefficients on the same nonempty finite set `X`, the ratio
   `(x R_A + y R_B) / min_{i ∈ X} (x A_i + y B_i)` over nonnegative `(x, y) ≠ (0, 0)` attains
   its global minimum on the finite set of endpoints `(1, 0), (0, 1)` and opposing-slope
   pairwise crossings `(|B_u - B_v|, |A_v - A_u|)`. The same finite set minimizes the floor
   bound and yields reduced integer price certificates when `A, B` are positive integers.
4. A concrete witness where an interior crossing strictly beats both single rows.
-/

namespace PaperR5

universe u

namespace RootedTree

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma qsum_div' {α : Type*} (S : Finset α) (f : α → ℚ) (d : ℚ) :
    (∑ x ∈ S, f x) / d = ∑ x ∈ S, f x / d := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

/-- Weighted dyadic inequality on a rooted tree for arbitrary funded `b ≥ ρ`:
`∑_v 2^{-d(v)} harvest(C, v) ≥ ...` — specifically,
`∑_v 2^{-d(v)} C(v) - ∑_{v ≠ r} 2^{-d(v)} ≤ harvest(C, r)`. -/
theorem dyadic_harvest_lower_bound (T : RootedTree V) (C : Config V) :
    (∑ v : V, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * (C v : ℚ)) -
      (∑ v ∈ Finset.univ.erase T.root, ((1 : ℚ) / (2 : ℚ) ^ T.depth v)) ≤
      (T.harvest C T.root : ℚ) := by
  have hsub : ∀ v : V,
      (∑ u ∈ T.subtree v, ((1 : ℚ) / (2 : ℚ) ^ (T.depth u - T.depth v)) * (C u : ℚ)) -
        (∑ u ∈ (T.subtree v).erase v, ((1 : ℚ) / (2 : ℚ) ^ (T.depth u - T.depth v))) ≤
        (T.harvest C v : ℚ) := by
    refine T.induction_bottom_up fun v ih => ?_
    have hsum1 : ∑ u ∈ T.subtree v, ((1 : ℚ) / (2 : ℚ) ^ (T.depth u - T.depth v)) * (C u : ℚ) =
        (C v : ℚ) + ∑ c ∈ T.children v,
          (∑ u ∈ T.subtree c, ((1 : ℚ) / (2 : ℚ) ^ (T.depth u - T.depth c)) * (C u : ℚ)) / 2 := by
      rw [T.sum_over_subtree _ v, Nat.sub_self, pow_zero, div_one, one_mul]
      congr 1; apply Finset.sum_congr rfl; intro c hc
      rw [qsum_div']; apply Finset.sum_congr rfl; intro u hu
      have hd_u := isDesc_depth_le ((T.mem_subtree_iff c u).mp hu)
      have hd_c := T.hdepth c v (mem_children.mp hc)
      have hexp : T.depth u - T.depth v = (T.depth u - T.depth c) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have hsum2 : ∑ u ∈ (T.subtree v).erase v, ((1 : ℚ) / (2 : ℚ) ^ (T.depth u - T.depth v)) =
        ∑ c ∈ T.children v,
          (1 + ∑ u ∈ (T.subtree c).erase c, ((1 : ℚ) / (2 : ℚ) ^ (T.depth u - T.depth c))) / 2 := by
      have hpart : (T.subtree v).erase v = (T.children v).biUnion T.subtree := by
        rw [T.subtree_eq v]
        have hnotin : v ∉ (T.children v).biUnion T.subtree := by
          rw [Finset.mem_biUnion]; rintro ⟨c, hc, hvc⟩
          have := isDesc_depth_le ((T.mem_subtree_iff c v).mp hvc)
          have := T.hdepth c v (mem_children.mp hc); omega
        exact Finset.erase_insert hnotin
      have hpw : (T.children v : Set V).PairwiseDisjoint T.subtree := by
        intro c₁ h1 c₂ h2 hne
        change Disjoint (T.subtree c₁) (T.subtree c₂)
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hne (isDesc_children_disjoint h1 h2
          ((T.mem_subtree_iff c₁ u).mp hu1) ((T.mem_subtree_iff c₂ u).mp hu2))
      rw [hpart, Finset.sum_biUnion hpw]
      apply Finset.sum_congr rfl; intro c hc
      have hcmem : c ∈ T.subtree c := (T.mem_subtree_iff c c).mpr (isDesc_refl T c)
      rw [← Finset.add_sum_erase _ _ hcmem]
      have hd_c := T.hdepth c v (mem_children.mp hc)
      have hfirst : (1 : ℚ) / (2 : ℚ) ^ (T.depth c - T.depth v) = 1 / 2 := by
        have : T.depth c - T.depth v = 1 := by omega
        rw [this, pow_one]
      rw [hfirst, add_div]; congr 1
      rw [qsum_div']; apply Finset.sum_congr rfl; intro u hu
      have hd_u := isDesc_depth_le ((T.mem_subtree_iff c u).mp (Finset.mem_of_mem_erase hu))
      have hexp : T.depth u - T.depth v = (T.depth u - T.depth c) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have hch : ∀ c ∈ T.children v,
        (∑ u ∈ T.subtree c, ((1 : ℚ) / (2 : ℚ) ^ (T.depth u - T.depth c)) * (C u : ℚ)) / 2 -
        (1 + ∑ u ∈ (T.subtree c).erase c, ((1 : ℚ) / (2 : ℚ) ^ (T.depth u - T.depth c))) / 2 ≤
        ((T.harvest C c / 2 : ℕ) : ℚ) := by
      intro c hc
      have hih := ih c hc
      have hdiv : ((T.harvest C c : ℚ) - 1) / 2 ≤ ((T.harvest C c / 2 : ℕ) : ℚ) := by
        have hnat : T.harvest C c ≤ 2 * (T.harvest C c / 2) + 1 := by omega
        have hq : (T.harvest C c : ℚ) ≤ 2 * ((T.harvest C c / 2 : ℕ) : ℚ) + 1 := by
          exact_mod_cast hnat
        linarith
      linarith
    have hhv : (T.harvest C v : ℚ) =
        (C v : ℚ) + ∑ c ∈ T.children v, ((T.harvest C c / 2 : ℕ) : ℚ) := by
      rw [T.harvest_eq C v]; push_cast; rfl
    rw [hsum1, hsum2, hhv]
    have hdiff := Finset.sum_le_sum hch
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have := hsub T.root
  simpa [T.subtree_root, T.hdepth_root] using this

/-- **Correlated reserve-tree price inequality.** For any tree `T` embedded in an ambient graph
`G`, binary baseline `b ≥ ρ`, excess `e` supported on `X`, and demand `d ≥ 1`, every stock
failing to cover `ρ + d e_r` in `G` obeys the exact dyadic inequality on `e`. -/
theorem reserve_tree_dyadic_ineq (T : RootedTree V) (G : SimpleGraph V)
    (hemb : ∀ u v, T.toSimpleGraph.Adj u v → G.Adj u v)
    (b ρ e : Config V) (X : Finset V) (d : ℕ)
    (hρb : ∀ v, ρ v ≤ b v) (hbin : ∀ v, b v ≤ 1)
    (hsupp : SupportedOn X e) (hd : 1 ≤ d)
    (hnot : ¬ Covers G (addConfig b e) (addConfig ρ (singleConfig T.root d))) :
    ∑ v ∈ X, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * (e v : ℚ) ≤
      ((d - 1 : ℕ) : ℚ) - ((b T.root - ρ T.root : ℕ) : ℚ) +
        ∑ v ∈ Finset.univ.erase T.root,
          ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((1 + ρ v - b v : ℕ) : ℚ) := by
  have hnotT : ¬ Covers T.toSimpleGraph (addConfig b e) (addConfig ρ (singleConfig T.root d)) :=
    fun h => hnot (covers_mono_graph hemb h)
  rw [funded_reserve_cancellation T.toSimpleGraph b ρ e T.root d hρb,
    T.covers_root_iff_harvest] at hnotT
  have hle : (T.harvest (addConfig (subConfig b ρ) e) T.root : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show T.harvest (addConfig (subConfig b ρ) e) T.root ≤ d - 1 by omega)
  have hlb := T.dyadic_harvest_lower_bound (addConfig (subConfig b ρ) e)
  have hsplit : ∑ v : V, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((addConfig (subConfig b ρ) e v) : ℚ) =
      (∑ v : V, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((b v - ρ v : ℕ) : ℚ)) +
      (∑ v ∈ X, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * (e v : ℚ)) := by
    have heq : ∑ v : V, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((addConfig (subConfig b ρ) e v) : ℚ) =
        (∑ v : V, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((b v - ρ v : ℕ) : ℚ)) +
        (∑ v : V, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * (e v : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      simp [addConfig, subConfig]; ring
    rw [heq]; congr 1
    symm
    apply Finset.sum_subset (Finset.subset_univ X)
    intro v _ hvX; simp [hsupp v hvX]
  rw [hsplit] at hlb
  have hroot_term := Finset.add_sum_erase Finset.univ
    (fun v => ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((b v - ρ v : ℕ) : ℚ))
    (Finset.mem_univ T.root)
  rw [T.hdepth_root, pow_zero, div_one, one_mul] at hroot_term
  have hcomb : ∑ v ∈ Finset.univ.erase T.root, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) -
      ∑ v ∈ Finset.univ.erase T.root,
        ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((b v - ρ v : ℕ) : ℚ) =
      ∑ v ∈ Finset.univ.erase T.root,
        ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((1 + ρ v - b v : ℕ) : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _
    have h1 := hbin v; have h2 := hρb v
    have hq : (1 : ℚ) - ((b v - ρ v : ℕ) : ℚ) = ((1 + ρ v - b v : ℕ) : ℚ) := by
      exact_mod_cast (show (1 : ℤ) - ((b v - ρ v : ℕ) : ℤ) = ((1 + ρ v - b v : ℕ) : ℤ) by omega)
    rw [← hq]; ring
  linarith

/-- **Ambient graph embedding bound** using a tree's exact losing capacity. -/
theorem ambient_tree_capacity_bound (T : RootedTree V) (G : SimpleGraph V)
    (hemb : ∀ u v, T.toSimpleGraph.Adj u v → G.Adj u v)
    (b ρ e : Config V) (X : Finset V) (d : ℕ)
    (hρb : ∀ v, ρ v ≤ b v) (hlose : T.treeM b ρ T.root < d)
    (hsupp : SupportedOn X e)
    (hnot : ¬ Covers G (addConfig b e) (addConfig ρ (singleConfig T.root d))) :
    mass e ≤ T.treeK b ρ X T.root + T.treeW X T.root * (d - 1 - T.treeM b ρ T.root) :=
  (T.funded_capacity_exact b ρ X d hρb hlose).1 e hsupp
    (fun h => hnot (covers_mono_graph hemb h))

end RootedTree

/-! ## Combining linear inequalities & exact two-row price optimization -/

/-- Nonnegative combination of two linear inequalities `∑_{i ∈ X} A_i e_i ≤ R_A` and
`∑_{i ∈ X} B_i e_i ≤ R_B` yields an upper bound on `∑_{i ∈ X} e_i`. -/
theorem combine_two_rows {ι : Type*} [DecidableEq ι] (X : Finset ι) (hX : X.Nonempty)
    (A B e : ι → ℚ) (R_A R_B x y : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : ∑ i ∈ X, A i * e i ≤ R_A) (hB : ∑ i ∈ X, B i * e i ≤ R_B)
    (he : ∀ i ∈ X, 0 ≤ e i)
    (hpos : 0 < X.inf' hX (fun i => x * A i + y * B i)) :
    ∑ i ∈ X, e i ≤ (x * R_A + y * R_B) / X.inf' hX (fun i => x * A i + y * B i) := by
  set μ := X.inf' hX (fun i => x * A i + y * B i)
  have h1 : μ * ∑ i ∈ X, e i ≤ ∑ i ∈ X, (x * A i + y * B i) * e i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (he i hi)
  have h2 : ∑ i ∈ X, (x * A i + y * B i) * e i =
      x * (∑ i ∈ X, A i * e i) + y * (∑ i ∈ X, B i * e i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have h3 : x * (∑ i ∈ X, A i * e i) + y * (∑ i ∈ X, B i * e i) ≤ x * R_A + y * R_B := by
    nlinarith
  exact (le_div_iff₀' hpos).mpr (by linarith)

/-- Objective ratio for two supplied rows at nonnegative prices `(x, y) ≠ (0, 0)`. -/
noncomputable def twoRowRatio {ι : Type*} [DecidableEq ι] (X : Finset ι) (hX : X.Nonempty)
    (A B : ι → ℚ) (R_A R_B x y : ℚ) : ℚ :=
  (x * R_A + y * R_B) / X.inf' hX (fun i => x * A i + y * B i)

/-- The finite candidate price list: endpoints `(1, 0), (0, 1)` and all opposing-slope
pairwise crossings `(|B_u - B_v|, |A_v - A_u|)`. -/
noncomputable def twoRowCandidates {ι : Type*} [DecidableEq ι] (X : Finset ι) (A B : ι → ℚ) :
    List (ℚ × ℚ) :=
  (1, 0) :: (0, 1) ::
    ((X.product X).toList.filterMap fun p =>
      let da := A p.2 - A p.1
      let db := B p.1 - B p.2
      if 0 < da * db then some (|db|, |da|) else none)

lemma twoRowCandidates_nonneg_pos {ι : Type*} [DecidableEq ι] (X : Finset ι) (A B : ι → ℚ) :
    ∀ p ∈ twoRowCandidates X A B, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2 := by
  intro p hp
  simp only [twoRowCandidates, List.mem_cons, List.mem_filterMap] at hp
  rcases hp with rfl | rfl | ⟨⟨u, v⟩, _, hfm⟩
  · norm_num
  · norm_num
  · split_ifs at hfm with hmul
    · injection hfm with heq; subst heq
      have hne_db : B u - B v ≠ 0 := fun h => by rw [h, mul_zero] at hmul; linarith
      refine ⟨abs_nonneg _, abs_nonneg _, ?_⟩
      linarith [abs_pos.mpr hne_db, abs_nonneg (A v - A u)]

lemma twoRowRatio_scale {ι : Type*} [DecidableEq ι] (X : Finset ι) (hX : X.Nonempty)
    (A B : ι → ℚ) (R_A R_B x y c : ℚ) (hc : 0 < c) :
    twoRowRatio X hX A B R_A R_B (c * x) (c * y) = twoRowRatio X hX A B R_A R_B x y := by
  unfold twoRowRatio
  have hinf : X.inf' hX (fun i => c * x * A i + c * y * B i) =
      c * X.inf' hX (fun i => x * A i + y * B i) := by
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hX (fun i => x * A i + y * B i) with ⟨i, hi, heq⟩
      rw [heq]
      calc X.inf' hX (fun j => c * x * A j + c * y * B j)
          ≤ c * x * A i + c * y * B i := Finset.inf'_le _ hi
        _ = c * (x * A i + y * B i) := by ring
    · apply Finset.le_inf'
      intro i hi
      have := Finset.inf'_le (f := fun j => x * A j + y * B j) hi
      nlinarith
  rw [hinf]
  have hnum : c * x * R_A + c * y * R_B = c * (x * R_A + y * R_B) := by ring
  rw [hnum, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- Convex-combination minimum property for linear-fractional functions with positive denominator:
if `t ∈ [lo, hi]` with `0 < D(lo), 0 < D(hi)`, then `N(t)/D(t) ≥ min (N(lo)/D(lo)) (N(hi)/D(hi))`. -/
private lemma linfrac_ge_min_endpoints (R_A R_B a b lo hi t : ℚ)
    (hlo_t : lo ≤ t) (ht_hi : t ≤ hi)
    (hdlo : 0 < lo * a + (1 - lo) * b) (hdhi : 0 < hi * a + (1 - hi) * b) :
    min ((lo * R_A + (1 - lo) * R_B) / (lo * a + (1 - lo) * b))
        ((hi * R_A + (1 - hi) * R_B) / (hi * a + (1 - hi) * b)) ≤
      (t * R_A + (1 - t) * R_B) / (t * a + (1 - t) * b) := by
  by_cases heq : lo = hi
  · have : t = lo := le_antisymm (by linarith) hlo_t
    subst this; exact min_le_left _ _
  · have hlt : lo < hi := lt_of_le_of_ne (le_trans hlo_t ht_hi) heq
    let s : ℚ := (t - lo) / (hi - lo)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hs1 : 0 ≤ 1 - s := by
      have : s ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have ht_eq : t = (1 - s) * lo + s * hi := by
      simp only [s]; field_simp; ring
    have hd_eq : t * a + (1 - t) * b =
        (1 - s) * (lo * a + (1 - lo) * b) + s * (hi * a + (1 - hi) * b) := by
      rw [ht_eq]; ring
    have hdt : 0 < t * a + (1 - t) * b := by
      rw [hd_eq]
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · have hs' : s = 0 := h0.symm; rw [hs']; linarith
      · nlinarith
    set m := min ((lo * R_A + (1 - lo) * R_B) / (lo * a + (1 - lo) * b))
                 ((hi * R_A + (1 - hi) * R_B) / (hi * a + (1 - hi) * b))
    have h1 : m * (lo * a + (1 - lo) * b) ≤ lo * R_A + (1 - lo) * R_B :=
      (le_div_iff₀ hdlo).mp (min_le_left _ _)
    have h2 : m * (hi * a + (1 - hi) * b) ≤ hi * R_A + (1 - hi) * R_B :=
      (le_div_iff₀ hdhi).mp (min_le_right _ _)
    apply (le_div_iff₀ hdt).mpr
    have hn_eq : t * R_A + (1 - t) * R_B =
        (1 - s) * (lo * R_A + (1 - lo) * R_B) + s * (hi * R_A + (1 - hi) * R_B) := by
      rw [ht_eq]; ring
    rw [hn_eq, hd_eq]
    nlinarith

/-- Crossing parameter `t ∈ (0, 1)` for opposing-slope lines `i, j` corresponds to an element
of `twoRowCandidates`. -/
private lemma crossing_mem_candidates {ι : Type*} [DecidableEq ι] (X : Finset ι) (hX : X.Nonempty)
    (A B : ι → ℚ) (R_A R_B : ℚ) {i j : ι} (hi : i ∈ X) (hj : j ∈ X)
    (hopp : 0 < (A j - A i) * (B i - B j)) :
    let t := (B i - B j) / ((B i - B j) + (A j - A i))
    ∃ p ∈ twoRowCandidates X A B,
      twoRowRatio X hX A B R_A R_B p.1 p.2 = twoRowRatio X hX A B R_A R_B t (1 - t) := by
  intro t
  let da := A j - A i
  let db := B i - B j
  have hden_ne : db + da ≠ 0 := by
    rcases mul_pos_iff.mp hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hmem : (|db|, |da|) ∈ twoRowCandidates X A B := by
    simp only [twoRowCandidates, List.mem_cons, List.mem_filterMap]
    right; right
    refine ⟨(i, j), Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨hi, hj⟩), ?_⟩
    simp [da, db, hopp]
  refine ⟨(|db|, |da|), hmem, ?_⟩
  have hpos_sum : 0 < |db| + |da| := by
    have : db ≠ 0 := fun h => by
      have : B i - B j = 0 := h
      rw [this, mul_zero] at hopp; linarith
    linarith [abs_pos.mpr this, abs_nonneg da]
  have ht_eq : t = |db| / (|db| + |da|) := by
    simp only [t, da, db]
    rcases mul_pos_iff.mp hopp with ⟨hda, hdb⟩ | ⟨hda, hdb⟩
    · rw [abs_of_pos hdb, abs_of_pos hda]
    · rw [abs_of_neg hdb, abs_of_neg hda]
      have hne1 : B i - B j + (A j - A i) ≠ 0 := by linarith
      have hne2 : -(B i - B j) + -(A j - A i) ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
  have h1t_eq : 1 - t = |da| / (|db| + |da|) := by
    rw [ht_eq]; field_simp; ring
  have hrew : twoRowRatio X hX A B R_A R_B t (1 - t) =
      twoRowRatio X hX A B R_A R_B (|db| / (|db| + |da|)) (|da| / (|db| + |da|)) := by
    rw [h1t_eq, ht_eq]
  rw [hrew]
  have hc : 0 < 1 / (|db| + |da|) := by positivity
  have h := twoRowRatio_scale X hX A B R_A R_B |db| |da| (1 / (|db| + |da|)) hc
  simpa [div_eq_mul_inv, mul_comm] using h.symm

/-- **Theorem 12 (Exact two-row price optimization):**
For positive rows `A, B` on the same nonempty finite set `X`, the minimum ratio
`twoRowRatio` over all nonnegative nonzero prices `(x, y)` is attained on the finite
set `twoRowCandidates X A B` of endpoints and opposing-slope pairwise crossings. -/
theorem two_row_optimizer_exact {ι : Type*} [DecidableEq ι] (X : Finset ι) (hX : X.Nonempty)
    (A B : ι → ℚ) (R_A R_B : ℚ)
    (hA : ∀ i ∈ X, 0 < A i) (hB : ∀ i ∈ X, 0 < B i) :
    ∃ p ∈ twoRowCandidates X A B,
      ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → 0 < x + y →
        twoRowRatio X hX A B R_A R_B p.1 p.2 ≤ twoRowRatio X hX A B R_A R_B x y := by
  -- First pick a minimizer `p*` over the finite nonempty list `twoRowCandidates`.
  let cands := twoRowCandidates X A B
  have hne : cands.toFinset.Nonempty := ⟨(1, 0), List.mem_toFinset.mpr (by simp [cands, twoRowCandidates])⟩
  rcases Finset.exists_min_image cands.toFinset (fun p => twoRowRatio X hX A B R_A R_B p.1 p.2) hne
    with ⟨pStar, hpStar_mem, hpStar_min⟩
  have hpStar_list : pStar ∈ cands := List.mem_toFinset.mp hpStar_mem
  refine ⟨pStar, hpStar_list, ?_⟩
  intro x y hx hy hxy
  -- Normalize to `θ = x / (x + y) ∈ [0, 1]`.
  let θ := x / (x + y)
  have hθ0 : 0 ≤ θ := div_nonneg hx (le_of_lt hxy)
  have hθ1 : θ ≤ 1 := (div_le_iff₀ hxy).mpr (by linarith)
  have h1θ : 1 - θ = y / (x + y) := by simp only [θ]; field_simp; ring
  have hscale : twoRowRatio X hX A B R_A R_B x y = twoRowRatio X hX A B R_A R_B θ (1 - θ) := by
    have := twoRowRatio_scale X hX A B R_A R_B x y (1 / (x + y)) (by positivity)
    rw [h1θ]; simpa [θ, div_eq_mul_inv, mul_comm] using this.symm
  rw [hscale]
  -- Handle endpoints `θ = 0` and `θ = 1` directly.
  by_cases hθ0_eq : θ = 0
  · rw [hθ0_eq]; simp only [sub_zero]
    exact hpStar_min (0, 1) (List.mem_toFinset.mpr (by simp [cands, twoRowCandidates]))
  by_cases hθ1_eq : θ = 1
  · rw [hθ1_eq]; simp only [sub_self]
    exact hpStar_min (1, 0) (List.mem_toFinset.mpr (by simp [cands, twoRowCandidates]))
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ0_eq)
  have h1θ_pos : 0 < 1 - θ := by linarith [lt_of_le_of_ne hθ1 hθ1_eq]
  -- Pick `i ∈ X` attaining the minimum denominator at `θ`.
  rcases Finset.exists_mem_eq_inf' hX (fun i => θ * A i + (1 - θ) * B i) with ⟨i, hi, hmin_i⟩
  have hle_i : ∀ j ∈ X, θ * A i + (1 - θ) * B i ≤ θ * A j + (1 - θ) * B j := fun j hj => by
    rw [← hmin_i]; exact Finset.inf'_le _ hj
  -- Build the finite lower endpoint set `L` and upper endpoint set `U` on `[0, 1]`.
  let leftCross : Finset ℚ := insert 0 (X.biUnion fun j =>
    if 0 < (A j - A i) * (B i - B j) ∧ A i < A j
    then {(B i - B j) / ((B i - B j) + (A j - A i))} else ∅)
  let rightCross : Finset ℚ := insert 1 (X.biUnion fun j =>
    if 0 < (A j - A i) * (B i - B j) ∧ A j < A i
    then {(B i - B j) / ((B i - B j) + (A j - A i))} else ∅)
  let L := leftCross.filter (· ≤ θ)
  let U := rightCross.filter (θ ≤ ·)
  have hL_ne : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hθ0⟩⟩
  have hU_ne : U.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 1 _, hθ1⟩⟩
  let tLo := L.max' hL_ne
  let tHi := U.min' hU_ne
  have hlo_mem : tLo ∈ L := Finset.max'_mem L hL_ne
  have hhi_mem : tHi ∈ U := Finset.min'_mem U hU_ne
  have hlo_θ : tLo ≤ θ := (Finset.mem_filter.mp hlo_mem).2
  have hθ_hi : θ ≤ tHi := (Finset.mem_filter.mp hhi_mem).2
  have hlo_0 : 0 ≤ tLo := Finset.le_max' L 0 (Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hθ0⟩)
  have hhi_1 : tHi ≤ 1 := Finset.min'_le U 1 (Finset.mem_filter.mpr ⟨Finset.mem_insert_self 1 _, hθ1⟩)
  -- Show `i` still attains the minimum denominator at both `tLo` and `tHi`.
  have hdom_lo : ∀ j ∈ X, tLo * A i + (1 - tLo) * B i ≤ tLo * A j + (1 - tLo) * B j := by
    intro j hj
    have hθj := hle_i j hj
    rcases le_or_gt (A i) (A j) with hAij | hAji
    · rcases le_or_gt (B i) (B j) with hBij | hBji
      · nlinarith
      · rcases eq_or_lt_of_le hAij with hAeq | hAlt
        · exfalso; rw [hAeq] at hθj; nlinarith
        · have hopp : 0 < (A j - A i) * (B i - B j) := mul_pos (by linarith) (by linarith)
          let t := (B i - B j) / ((B i - B j) + (A j - A i))
          have hpos_d : 0 < (B i - B j) + (A j - A i) := by linarith
          have ht_le_θ : t ≤ θ := by rw [div_le_iff₀ hpos_d]; linarith
          have ht_in_L : t ∈ L := Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, by simp [hopp, hAlt, t]⟩),
             ht_le_θ⟩
          have ht_le_lo : t ≤ tLo := Finset.le_max' L t ht_in_L
          have : (B i - B j) ≤ tLo * ((B i - B j) + (A j - A i)) :=
            (div_le_iff₀ hpos_d).mp ht_le_lo
          linarith
    · rcases le_or_gt (B i) (B j) with hBij | hBji
      · nlinarith
      · exfalso; nlinarith
  have hdom_hi : ∀ j ∈ X, tHi * A i + (1 - tHi) * B i ≤ tHi * A j + (1 - tHi) * B j := by
    intro j hj
    have hθj := hle_i j hj
    rcases le_or_gt (A i) (A j) with hAij | hAji
    · rcases le_or_gt (B i) (B j) with hBij | hBji
      · nlinarith
      · nlinarith
    · rcases le_or_gt (B i) (B j) with hBij | hBji
      · rcases eq_or_lt_of_le hBij with hBeq | hBlt
        · exfalso; rw [hBeq] at hθj; nlinarith
        · have hopp : 0 < (A j - A i) * (B i - B j) :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          let t := (B i - B j) / ((B i - B j) + (A j - A i))
          have ht_eq_pos : t = (B j - B i) / ((B j - B i) + (A i - A j)) := by
            simp only [t]
            have h1 : B i - B j + (A j - A i) ≠ 0 := by linarith
            have h2 : B j - B i + (A i - A j) ≠ 0 := by linarith
            field_simp [h1, h2]; ring
          have hpos_d : 0 < (B j - B i) + (A i - A j) := by linarith
          have hθ_le_t : θ ≤ t := by rw [ht_eq_pos, le_div_iff₀ hpos_d]; linarith
          have ht_in_U : t ∈ U := Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, by simp [hopp, hAji, t]⟩),
             hθ_le_t⟩
          have hhi_le_t : tHi ≤ t := Finset.min'_le U t ht_in_U
          have : tHi * ((B j - B i) + (A i - A j)) ≤ B j - B i :=
            (le_div_iff₀ hpos_d).mp (by rwa [← ht_eq_pos])
          linarith
      · exfalso; nlinarith
  have hd_pos : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 0 < t * A i + (1 - t) * B i := by
    intro t ht0 ht1
    have ha := hA i hi; have hb := hB i hi
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith
  have hinf_lo : X.inf' hX (fun j => tLo * A j + (1 - tLo) * B j) = tLo * A i + (1 - tLo) * B i :=
    le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' hX _ hdom_lo)
  have hinf_hi : X.inf' hX (fun j => tHi * A j + (1 - tHi) * B j) = tHi * A i + (1 - tHi) * B i :=
    le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' hX _ hdom_hi)
  -- Both `tLo` and `tHi` correspond to candidates in `cands`.
  have hlo_ge : twoRowRatio X hX A B R_A R_B pStar.1 pStar.2 ≤
      twoRowRatio X hX A B R_A R_B tLo (1 - tLo) := by
    have hlc := (Finset.mem_filter.mp hlo_mem).1
    rcases Finset.mem_insert.mp hlc with h0 | hu
    · rw [h0]; simp only [sub_zero]
      exact hpStar_min (0, 1) (List.mem_toFinset.mpr (by simp [cands, twoRowCandidates]))
    · rcases Finset.mem_biUnion.mp hu with ⟨j, hj, hmem⟩
      split_ifs at hmem with hcond
      · have heq := Finset.mem_singleton.mp hmem
        rw [heq]
        rcases crossing_mem_candidates X hX A B R_A R_B hi hj hcond.1 with ⟨q, hq, hqr⟩
        rw [← hqr]; exact hpStar_min q (List.mem_toFinset.mpr hq)
      · simp at hmem
  have hhi_ge : twoRowRatio X hX A B R_A R_B pStar.1 pStar.2 ≤
      twoRowRatio X hX A B R_A R_B tHi (1 - tHi) := by
    have huc := (Finset.mem_filter.mp hhi_mem).1
    rcases Finset.mem_insert.mp huc with h1 | hu
    · rw [h1]; simp only [sub_self]
      exact hpStar_min (1, 0) (List.mem_toFinset.mpr (by simp [cands, twoRowCandidates]))
    · rcases Finset.mem_biUnion.mp hu with ⟨j, hj, hmem⟩
      split_ifs at hmem with hcond
      · have heq := Finset.mem_singleton.mp hmem
        rw [heq]
        rcases crossing_mem_candidates X hX A B R_A R_B hi hj hcond.1 with ⟨q, hq, hqr⟩
        rw [← hqr]; exact hpStar_min q (List.mem_toFinset.mpr hq)
      · simp at hmem
  -- Apply linear-fractional endpoint minimum on `[tLo, tHi]`.
  have hlf := linfrac_ge_min_endpoints R_A R_B (A i) (B i) tLo tHi θ hlo_θ hθ_hi
    (hd_pos tLo hlo_0 (le_trans hlo_θ hθ1)) (hd_pos tHi (le_trans hθ0 hθ_hi) hhi_1)
  have hr_θ : twoRowRatio X hX A B R_A R_B θ (1 - θ) =
      (θ * R_A + (1 - θ) * R_B) / (θ * A i + (1 - θ) * B i) := by
    unfold twoRowRatio; rw [hmin_i]
  have hr_lo : twoRowRatio X hX A B R_A R_B tLo (1 - tLo) =
      (tLo * R_A + (1 - tLo) * R_B) / (tLo * A i + (1 - tLo) * B i) := by
    unfold twoRowRatio; rw [hinf_lo]
  have hr_hi : twoRowRatio X hX A B R_A R_B tHi (1 - tHi) =
      (tHi * R_A + (1 - tHi) * R_B) / (tHi * A i + (1 - tHi) * B i) := by
    unfold twoRowRatio; rw [hinf_hi]
  rw [hr_θ]
  rw [← hr_lo, ← hr_hi] at hlf
  exact le_trans (le_min hlo_ge hhi_ge) hlf

/-- Corollary: the same finite candidate set attains the minimum integer floor bound:
every integer `k ≤ Φ(p*)` also satisfies `k ≤ Φ(x, y)` for all nonnegative `(x, y) ≠ (0, 0)`. -/
theorem two_row_floor_optimizer_exact {ι : Type*} [DecidableEq ι] (X : Finset ι) (hX : X.Nonempty)
    (A B : ι → ℚ) (R_A R_B : ℚ)
    (hA : ∀ i ∈ X, 0 < A i) (hB : ∀ i ∈ X, 0 < B i) :
    ∃ p ∈ twoRowCandidates X A B,
      ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → 0 < x + y →
        ∀ k : ℤ, (k : ℚ) ≤ twoRowRatio X hX A B R_A R_B p.1 p.2 →
          (k : ℚ) ≤ twoRowRatio X hX A B R_A R_B x y := by
  rcases two_row_optimizer_exact X hX A B R_A R_B hA hB with ⟨p, hp, hmin⟩
  exact ⟨p, hp, fun x y hx hy hxy k hk => le_trans hk (hmin x y hx hy hxy)⟩

/-- Corollary: the optimal two-row ratio is always at least as good as both single rows. -/
theorem two_row_le_single_rows {ι : Type*} [DecidableEq ι] (X : Finset ι) (hX : X.Nonempty)
    (A B : ι → ℚ) (R_A R_B : ℚ)
    (hA : ∀ i ∈ X, 0 < A i) (hB : ∀ i ∈ X, 0 < B i) :
    ∃ p ∈ twoRowCandidates X A B,
      twoRowRatio X hX A B R_A R_B p.1 p.2 ≤
        min (twoRowRatio X hX A B R_A R_B 1 0) (twoRowRatio X hX A B R_A R_B 0 1) := by
  rcases two_row_optimizer_exact X hX A B R_A R_B hA hB with ⟨p, hp, hmin⟩
  exact ⟨p, hp, le_min (hmin 1 0 (by norm_num) (by norm_num) (by norm_num))
                       (hmin 0 1 (by norm_num) (by norm_num) (by norm_num))⟩

/-- Concrete example where an integer crossing price `(1, 1)` strictly beats both single rows:
`A = (4, 1), R_A = 10`, `B = (1, 4), R_B = 10`.
Single rows give `10/1 = 10`; crossing `(1, 1)` gives `20/5 = 4 < 10`. -/
theorem two_row_crossing_strictly_beats_single :
    let X : Finset (Fin 2) := Finset.univ
    let A : Fin 2 → ℚ := fun i => if i.val = 0 then 4 else 1
    let B : Fin 2 → ℚ := fun i => if i.val = 0 then 1 else 4
    twoRowRatio X Finset.univ_nonempty A B 10 10 1 1 = 4 ∧
    twoRowRatio X Finset.univ_nonempty A B 10 10 1 0 = 10 ∧
    twoRowRatio X Finset.univ_nonempty A B 10 10 0 1 = 10 := by
  intro X A B
  have h1 : X.inf' Finset.univ_nonempty (fun i => (1 : ℚ) * A i + 1 * B i) = 5 := by
    apply le_antisymm
    · calc X.inf' Finset.univ_nonempty (fun i => (1 : ℚ) * A i + 1 * B i)
          ≤ (1 : ℚ) * A 0 + 1 * B 0 := Finset.inf'_le _ (Finset.mem_univ 0)
        _ = 5 := by norm_num [A, B]
    · apply Finset.le_inf'; intro i _; fin_cases i <;> norm_num [A, B]
  have h2 : X.inf' Finset.univ_nonempty (fun i => (1 : ℚ) * A i + 0 * B i) = 1 := by
    apply le_antisymm
    · calc X.inf' Finset.univ_nonempty (fun i => (1 : ℚ) * A i + 0 * B i)
          ≤ (1 : ℚ) * A 1 + 0 * B 1 := Finset.inf'_le _ (Finset.mem_univ 1)
        _ = 1 := by norm_num [A, B]
    · apply Finset.le_inf'; intro i _; fin_cases i <;> norm_num [A, B]
  have h3 : X.inf' Finset.univ_nonempty (fun i => (0 : ℚ) * A i + 1 * B i) = 1 := by
    apply le_antisymm
    · calc X.inf' Finset.univ_nonempty (fun i => (0 : ℚ) * A i + 1 * B i)
          ≤ (0 : ℚ) * A 0 + 1 * B 0 := Finset.inf'_le _ (Finset.mem_univ 0)
        _ = 1 := by norm_num [A, B]
    · apply Finset.le_inf'; intro i _; fin_cases i <;> norm_num [A, B]
  unfold twoRowRatio
  rw [h1, h2, h3]
  norm_num

end PaperR5
