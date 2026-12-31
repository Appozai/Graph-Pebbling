import PaperX3.Counting
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! Bivariate rational generating functions in `PowerSeries (Polynomial ℚ)`
for all `N`-losers (`L_N`) and componentwise maximal `N`-losers (`A_N`),
where `PowerSeries.X` marks the request `z` and `Polynomial.X` marks total
stock mass `y`. -/

namespace PaperX3

open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Geometric series `∑_{k ≥ 0} p^k z^k = (1 - p z)⁻¹` in `PowerSeries (Polynomial ℚ)`. -/
noncomputable def geomSeries (p : Polynomial ℚ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k => p ^ k

theorem one_sub_mul_geomSeries (p : Polynomial ℚ) :
    (1 - PowerSeries.C p * PowerSeries.X) * geomSeries p = 1 := by
  ext n
  cases n with
  | zero => simp [geomSeries]
  | succ n =>
    simp [geomSeries, sub_mul, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      pow_succ']

/-- Mass-weighted count of all `N`-losers as a polynomial in `y`. -/
noncomputable def totalLosersPoly (W : WeightedGraph V) (t : V) (N : ℕ) : Polynomial ℚ :=
  ∑ C : {C : ∀ v : V, Fin (N * purePrice W t v) // harvest W t (fun v => (C v).val) < N},
    Polynomial.X ^ (mass (fun v => (C.1 v).val))

/-- Mass-weighted count of all maximal `N`-losers as a polynomial in `y`. -/
noncomputable def maximalLosersPoly (W : WeightedGraph V) (t : V) (N : ℕ) : Polynomial ℚ :=
  ∑ C : {C : ∀ v : V, Fin (N * purePrice W t v) // IsMaximalLoser W t N (fun v => (C v).val)},
    Polynomial.X ^ (mass (fun v => (C.1 v).val))

/-- Bivariate ordinary generating function for all losing boards (`z^N y^{|C|}`). -/
noncomputable def totalLosersGF (W : WeightedGraph V) (t : V) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun N => if N = 0 then 0 else totalLosersPoly W t N

/-- Bivariate ordinary generating function for maximal losing boards (`z^N y^{|C|}`). -/
noncomputable def maximalLosersGF (W : WeightedGraph V) (t : V) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun N => if N = 0 then 0 else maximalLosersPoly W t N

/-- Coefficient of `z^m` in `∏_{i ∈ S} (1 - y^{q_i} z)⁻¹` equals the weighted
sum over all `ExactComp S m`. -/
theorem coeff_prod_geomSeries {α : Type*} [DecidableEq α] (S : Finset α) (q : α → ℕ) (m : ℕ) :
    PowerSeries.coeff m (∏ i ∈ S, geomSeries (Polynomial.X ^ q i : Polynomial ℚ)) =
      ∑ k : ExactComp S m,
        (Polynomial.X : Polynomial ℚ) ^ (∑ i : S, (k.1 i).val * q i.1) := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty]
    cases m with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one]
      let k0 : ExactComp (∅ : Finset α) 0 :=
        ⟨fun i => (Finset.notMem_empty i.1 i.2).elim, by simp⟩
      rw [Finset.sum_eq_single k0]
      · simp
      · intro k _ hk
        exact absurd (Subtype.ext (funext fun i => (Finset.notMem_empty i.1 i.2).elim)) hk
      · intro h; exact absurd (Finset.mem_univ k0) h
    | succ m =>
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
      symm
      exact Finset.sum_eq_zero fun ⟨k, hk⟩ _ => by simp at hk
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (geomSeries (Polynomial.X ^ q a)) *
      PowerSeries.coeff j (∏ b ∈ s, geomSeries (Polynomial.X ^ q b)))]
    symm
    let e := exactCompInsertEquiv a s ha m
    rw [Fintype.sum_equiv e _ (fun p =>
      (Polynomial.X : Polynomial ℚ) ^ (q a * p.1.val + ∑ i : s, (p.2.1 i).val * q i.1)) ?_]
    · rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun r =>
        ∑ g : ExactComp s (m - r),
          (Polynomial.X : Polynomial ℚ) ^ (q a * r + ∑ i : s, (g.1 i).val * q i.1)) (m + 1)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show PowerSeries.coeff r (geomSeries (Polynomial.X ^ q a)) =
            (Polynomial.X : Polynomial ℚ) ^ (q a * r) by
          simp [geomSeries, ← pow_mul]]
      rw [ih (m - r), Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← pow_add]
    · intro ⟨k, hk⟩
      congr 1
      have hsp := sum_coe_insert a s ha (fun i => (k i).val * q i.1)
      rw [hsp]
      have h1 : (e ⟨k, hk⟩).1.val = (k ⟨a, Finset.mem_insert_self a s⟩).val := rfl
      have h2 : ∀ i : s, ((e ⟨k, hk⟩).2.1 i).val = (k ⟨i.1, Finset.mem_insert_of_mem i.2⟩).val :=
        fun _ => rfl
      simp_rw [h2]
      rw [h1, Nat.mul_comm]

/-- Helper: sum over `LeComp S M` split by total weight `r ∈ {0, ..., M}`. -/
def leCompSigmaEquiv {α : Type*} (S : Finset α) (M : ℕ) :
    LeComp S M ≃ Σ r : Fin (M + 1), ExactComp S r.val :=
  (leCompNatEquiv S M).symm.trans <|
    ({ toFun := fun ⟨k, hk⟩ => ⟨⟨∑ i, k i, Nat.lt_succ_of_le hk⟩, ⟨k, rfl⟩⟩
       invFun := fun ⟨r, k, hk⟩ => ⟨k, by have := r.isLt; omega⟩
       left_inv := fun ⟨_, _⟩ => rfl
       right_inv := fun ⟨r, k, hk⟩ => by
         have hfin : (⟨∑ i, k i, Nat.lt_succ_of_le (by rw [hk]; have := r.isLt; omega)⟩ : Fin (M + 1)) = r :=
           Fin.ext hk
         refine Sigma.ext hfin ?_
         have htr : ∀ (x y : Fin (M + 1)) (h : x = y) (px : ∑ i, k i = x.val) (py : ∑ i, k i = y.val),
             (⟨k, px⟩ : {k : S → ℕ // ∑ i, k i = x.val}) ≍
             (⟨k, py⟩ : {k : S → ℕ // ∑ i, k i = y.val}) := by
           rintro x _ rfl px py; rfl
         exact htr _ _ hfin _ _ } :
      {k : S → ℕ // ∑ i, k i ≤ M} ≃
      Σ r : Fin (M + 1), {k : S → ℕ // ∑ i, k i = r.val}).trans <|
    Equiv.sigmaCongrRight fun r => exactCompNatEquiv S r.val

/-- Helper: weighted coefficient identity on a single base fiber for `rebuild`. -/
private theorem coeff_term_eq (W : WeightedGraph V) (t : V) {T : V → ℕ}
    (b : Box W t T) (N : ℕ) :
    PowerSeries.coeff N
      (PowerSeries.C (Polynomial.X ^ mass b.toConfig) *
       PowerSeries.X ^ (harvest W t b.toConfig + 1) *
       ∏ i ∈ activeSet b, geomSeries (Polynomial.X ^ purePrice W t i)) =
    if harvest W t b.toConfig + 1 ≤ N then
      (Polynomial.X : Polynomial ℚ) ^ mass b.toConfig *
      ∑ k : ExactComp (activeSet b) (N - (harvest W t b.toConfig + 1)),
        (Polynomial.X : Polynomial ℚ) ^ (∑ i : activeSet b, (k.1 i).val * purePrice W t i.1)
    else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_prod_geomSeries]
  · simp

/-- Helper: rebuilding a base `b` with active block counts `k` reduces back to `b`
with the exact same quotient vector `k`. -/
private theorem reduce_rebuild_eq {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (b : Box W t T) (k : activeSet b → ℕ) :
    reduceBase W t T (rebuild b k) = b ∧
    ∀ i : activeSet b, ((rebuild b k i.1) - T i.1) / purePrice W t i.1 = k i := by
  have hr := (configDecompEquiv W t T).right_inv ⟨b, k⟩
  refine ⟨congrArg Sigma.fst hr, fun i => ?_⟩
  have hv : i.1 ∈ activeSet b := i.2
  have hTv : T i.1 ≤ (b i.1).val := (Finset.mem_filter.mp hv).2
  have hlt_b : (b i.1).val - T i.1 < purePrice W t i.1 := by have := (b i.1).isLt; omega
  dsimp only [rebuild]
  rw [dite_eq_left hv]
  have hsub : (b i.1).val + k i * purePrice W t i.1 - T i.1 =
      ((b i.1).val - T i.1) + k i * purePrice W t i.1 := by omega
  rw [hsub, Nat.add_mul_div_right _ _ (purePrice_pos W t i.1), Nat.div_eq_of_lt hlt_b,
      Nat.zero_add]

/-- Reconstruct a `Config` on a box fiber: `rebuild b (quot C) = C`. -/
private theorem rebuild_quot_of_reduceBase_eq {W : WeightedGraph V} {t : V} {T : V → ℕ}
    {C : Config V} {b : Box W t T} (hrb : reduceBase W t T C = b) :
    rebuild b (fun i => (C i.1 - T i.1) / purePrice W t i.1) = C := by
  subst hrb
  exact (configDecompEquiv W t T).left_inv C

/-- Fiber sum equality for maximal `N`-losers at a fixed critical base `b`. -/
private theorem maxLoser_fiber_sum {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (hN : 1 ≤ N) (b : Box W t T)
    (hc : IsCritical W t b.toConfig) (hlt : harvest W t b.toConfig < N) :
    ∑ C ∈ Finset.univ.filter
        (fun C : {C : ∀ v : V, Fin (N * purePrice W t v) //
            IsMaximalLoser W t N (fun v => (C v).val)} =>
          reduceBase W t T (fun v => (C.1 v).val) = b),
      (Polynomial.X : Polynomial ℚ) ^ mass (fun v => (C.1 v).val) =
    (Polynomial.X : Polynomial ℚ) ^ mass b.toConfig *
    ∑ k : ExactComp (activeSet b) (N - 1 - harvest W t b.toConfig),
      (Polynomial.X : Polynomial ℚ) ^ (∑ i : activeSet b, (k.1 i).val * purePrice W t i.1) := by
  set M := N - 1 - harvest W t b.toConfig
  rw [Finset.mul_sum]
  let fwd : {C : ∀ v : V, Fin (N * purePrice W t v) // IsMaximalLoser W t N (fun v => (C v).val)} →
      ExactComp (activeSet b) M := fun C =>
    if h : reduceBase W t T (fun v => (C.1 v).val) = b then
      have hrec := rebuild_quot_of_reduceBase_eq h
      have hsum : ∑ i : activeSet b, ((C.1 i.1).val - T i.1) / purePrice W t i.1 = M :=
        ((isMaximalLoser_rebuild_iff hT hN b _).mp (hrec.symm ▸ C.2)).2.2
      ⟨fun i => ⟨((C.1 i.1).val - T i.1) / purePrice W t i.1,
        Nat.lt_succ_of_le (Nat.le_trans (Finset.single_le_sum (f := fun j : activeSet b =>
          ((C.1 j.1).val - T j.1) / purePrice W t j.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)) (le_of_eq hsum))⟩, hsum⟩
    else ⟨fun i => ⟨if i.1 = t then M else 0, by split_ifs <;> omega⟩, by
      rw [Finset.sum_eq_single ⟨t, target_mem_activeSet hT b⟩]
      · simp
      · intro i _ hi; simp [show i.1 ≠ t from fun h => hi (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
  let bwd : ExactComp (activeSet b) M →
      {C : ∀ v : V, Fin (N * purePrice W t v) // IsMaximalLoser W t N (fun v => (C v).val)} :=
    fun k =>
      have hm : IsMaximalLoser W t N (rebuild b (fun i => (k.1 i).val)) :=
        (isMaximalLoser_rebuild_iff hT hN b _).mpr ⟨hlt, hc, k.2⟩
      ⟨fun v => ⟨rebuild b (fun i => (k.1 i).val) v, coord_lt_of_loser W t hm.1 v⟩, hm⟩
  refine Finset.sum_nbij' fwd bwd
    (fun _ _ => Finset.mem_univ _)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only [bwd]; exact (reduce_rebuild_eq b (fun i => (k.1 i).val)).1⟩)
    (fun C hC => by
      have hrb : reduceBase W t T (fun v => (C.1 v).val) = b := (Finset.mem_filter.mp hC).2
      apply Subtype.ext; funext v; apply Fin.ext
      dsimp only [fwd, bwd]; rw [dite_eq_left hrb]
      exact congrFun (rebuild_quot_of_reduceBase_eq hrb) v)
    (fun k _ => by
      have hrb : reduceBase W t T (fun v => ((bwd k).1 v).val) = b := by
        dsimp only [bwd]; exact (reduce_rebuild_eq b (fun i => (k.1 i).val)).1
      apply Subtype.ext; funext i; apply Fin.ext
      dsimp only [fwd]; rw [dite_eq_left hrb]
      exact (reduce_rebuild_eq b (fun i => (k.1 i).val)).2 i)
    (fun C hC => by
      have hrb : reduceBase W t T (fun v => (C.1 v).val) = b := (Finset.mem_filter.mp hC).2
      dsimp only [fwd]; rw [dite_eq_left hrb]
      rw [← pow_add, ← mass_rebuild b (fun i => ((C.1 i.1).val - T i.1) / purePrice W t i.1),
          rebuild_quot_of_reduceBase_eq hrb])

/-- Fiber sum equality for all `N`-losers at a fixed base `b`. -/
private theorem loser_fiber_sum {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (b : Box W t T)
    (hlt : harvest W t b.toConfig < N) :
    ∑ C ∈ Finset.univ.filter
        (fun C : {C : ∀ v : V, Fin (N * purePrice W t v) // harvest W t (fun v => (C v).val) < N} =>
          reduceBase W t T (fun v => (C.1 v).val) = b),
      (Polynomial.X : Polynomial ℚ) ^ mass (fun v => (C.1 v).val) =
    ∑ k : LeComp (activeSet b) (N - 1 - harvest W t b.toConfig),
      (Polynomial.X : Polynomial ℚ) ^ mass (rebuild b (fun i => (k.1 i).val)) := by
  set M := N - 1 - harvest W t b.toConfig
  let fwd : {C : ∀ v : V, Fin (N * purePrice W t v) // harvest W t (fun v => (C v).val) < N} →
      LeComp (activeSet b) M := fun C =>
    if h : reduceBase W t T (fun v => (C.1 v).val) = b then
      have hrec := rebuild_quot_of_reduceBase_eq h
      have hhr := harvest_rebuild hT b (fun j => ((C.1 j.1).val - T j.1) / purePrice W t j.1)
      have hltC : harvest W t (rebuild b (fun j => ((C.1 j.1).val - T j.1) / purePrice W t j.1)) < N :=
        hrec.symm ▸ C.2
      have hsum : ∑ j : activeSet b, ((C.1 j.1).val - T j.1) / purePrice W t j.1 ≤ M := by omega
      ⟨fun i => ⟨((C.1 i.1).val - T i.1) / purePrice W t i.1,
        Nat.lt_succ_of_le (Nat.le_trans (Finset.single_le_sum (f := fun j : activeSet b =>
          ((C.1 j.1).val - T j.1) / purePrice W t j.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)) hsum)⟩, hsum⟩
    else ⟨fun _ => ⟨0, Nat.succ_pos M⟩, by simp⟩
  let bwd : LeComp (activeSet b) M →
      {C : ∀ v : V, Fin (N * purePrice W t v) // harvest W t (fun v => (C v).val) < N} :=
    fun k =>
      have hharv : harvest W t (rebuild b (fun i => (k.1 i).val)) < N := by
        rw [harvest_rebuild hT]; have := k.2; omega
      ⟨fun v => ⟨rebuild b (fun i => (k.1 i).val) v, coord_lt_of_loser W t hharv v⟩, hharv⟩
  refine Finset.sum_nbij' fwd bwd
    (fun _ _ => Finset.mem_univ _)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only [bwd]; exact (reduce_rebuild_eq b (fun i => (k.1 i).val)).1⟩)
    (fun C hC => by
      have hrb : reduceBase W t T (fun v => (C.1 v).val) = b := (Finset.mem_filter.mp hC).2
      apply Subtype.ext; funext v; apply Fin.ext
      dsimp only [fwd, bwd]; rw [dite_eq_left hrb]
      exact congrFun (rebuild_quot_of_reduceBase_eq hrb) v)
    (fun k _ => by
      have hrb : reduceBase W t T (fun v => ((bwd k).1 v).val) = b := by
        dsimp only [bwd]; exact (reduce_rebuild_eq b (fun i => (k.1 i).val)).1
      apply Subtype.ext; funext i; apply Fin.ext
      dsimp only [fwd]; rw [dite_eq_left hrb]
      exact (reduce_rebuild_eq b (fun i => (k.1 i).val)).2 i)
    (fun C hC => by
      have hrb : reduceBase W t T (fun v => (C.1 v).val) = b := (Finset.mem_filter.mp hC).2
      dsimp only [fwd]; rw [dite_eq_left hrb]
      rw [rebuild_quot_of_reduceBase_eq hrb])

/-- Theorem 8 (bivariate generating function for `A_N`): exact identity in
`PowerSeries (Polynomial ℚ)` where `PowerSeries.X` plays `z` and `Polynomial.X` plays `y`. -/
theorem maximalLosersGF_eq {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) :
    maximalLosersGF W t =
      ∑ b : Box W t T,
        if IsCritical W t b.toConfig then
          PowerSeries.C (Polynomial.X ^ mass b.toConfig) *
          PowerSeries.X ^ (harvest W t b.toConfig + 1) *
          ∏ i ∈ activeSet b, geomSeries (Polynomial.X ^ purePrice W t i)
        else 0 := by
  apply PowerSeries.ext
  intro N
  rw [map_sum (PowerSeries.coeff N)]
  cases N with
  | zero =>
    simp only [maximalLosersGF, PowerSeries.coeff_mk, ite_true]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hc : IsCritical W t b.toConfig
    · rw [ite_eq_left hc, coeff_term_eq W t b 0]; simp
    · rw [ite_eq_right hc, map_zero]
  | succ n =>
    set N := n + 1
    have hN : 1 ≤ N := Nat.succ_pos n
    simp only [maximalLosersGF, PowerSeries.coeff_mk, show N ≠ 0 by omega, ite_false]
    unfold maximalLosersPoly
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun C => reduceBase W t T (fun v => (C.1 v).val))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hc : IsCritical W t b.toConfig
    · rw [ite_eq_left hc, coeff_term_eq W t b N]
      by_cases hlt : harvest W t b.toConfig < N
      · rw [ite_eq_left (by omega : harvest W t b.toConfig + 1 ≤ N),
            show N - (harvest W t b.toConfig + 1) = N - 1 - harvest W t b.toConfig by omega]
        exact maxLoser_fiber_sum hT hN b hc hlt
      · rw [ite_eq_right (by omega : ¬ (harvest W t b.toConfig + 1 ≤ N))]
        refine Finset.sum_eq_zero fun C hC => ?_
        have hrb : reduceBase W t T (fun v => (C.1 v).val) = b := (Finset.mem_filter.mp hC).2
        have hlt_C : harvest W t (rebuild b (fun i => ((C.1 i.1).val - T i.1) / purePrice W t i.1)) < N :=
          (rebuild_quot_of_reduceBase_eq hrb).symm ▸ C.2.1
        rw [harvest_rebuild hT] at hlt_C
        exact absurd (by omega) hlt
    · rw [ite_eq_right hc, map_zero]
      refine Finset.sum_eq_zero fun C hC => ?_
      have hrb : reduceBase W t T (fun v => (C.1 v).val) = b := (Finset.mem_filter.mp hC).2
      have hm := (isMaximalLoser_rebuild_iff hT hN b _).mp ((rebuild_quot_of_reduceBase_eq hrb).symm ▸ C.2)
      exact absurd hm.2.1 hc

/-- Theorem 8 (bivariate generating function for `L_N`): exact identity
`L_GF(y, z) = (1 - z)⁻¹ * ∑_b y^{|b|} z^{a+1} ∏_{i ∈ S(b)} (1 - z y^{q_i})⁻¹`. -/
theorem totalLosersGF_eq {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) :
    totalLosersGF W t =
      geomSeries 1 *
      ∑ b : Box W t T,
        PowerSeries.C (Polynomial.X ^ mass b.toConfig) *
        PowerSeries.X ^ (harvest W t b.toConfig + 1) *
        ∏ i ∈ activeSet b, geomSeries (Polynomial.X ^ purePrice W t i) := by
  apply PowerSeries.ext
  intro N
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (geomSeries 1) *
    PowerSeries.coeff j (∑ b : Box W t T,
      PowerSeries.C (Polynomial.X ^ mass b.toConfig) *
      PowerSeries.X ^ (harvest W t b.toConfig + 1) *
      ∏ i ∈ activeSet b, geomSeries (Polynomial.X ^ purePrice W t i)))]
  have hgs1 : ∀ i : ℕ, PowerSeries.coeff i (geomSeries 1) = 1 := fun i => by
    simp [geomSeries]
  simp_rw [hgs1, one_mul, map_sum (PowerSeries.coeff _)]
  rw [Finset.sum_comm]
  cases N with
  | zero =>
    simp only [totalLosersGF, PowerSeries.coeff_mk, ite_true]
    symm
    exact Finset.sum_eq_zero fun b _ => by
      simp [coeff_term_eq W t b 0]
  | succ n =>
    set N := n + 1
    simp only [totalLosersGF, PowerSeries.coeff_mk, show N ≠ 0 by omega, ite_false]
    unfold totalLosersPoly
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun C => reduceBase W t T (fun v => (C.1 v).val))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hlt : harvest W t b.toConfig < N
    · set a := harvest W t b.toConfig
      set M := N - 1 - a
      rw [loser_fiber_sum hT b hlt]
      let ec := leCompSigmaEquiv (activeSet b) M
      have hLHS : ∑ k : LeComp (activeSet b) M,
            (Polynomial.X : Polynomial ℚ) ^ mass (rebuild b (fun i => (k.1 i).val)) =
          ∑ r ∈ Finset.range (M + 1),
            (Polynomial.X : Polynomial ℚ) ^ mass b.toConfig *
            ∑ k : ExactComp (activeSet b) r,
              (Polynomial.X : Polynomial ℚ) ^ (∑ i : activeSet b, (k.1 i).val * purePrice W t i.1) := by
        rw [Fintype.sum_equiv ec _ (fun p =>
          (Polynomial.X : Polynomial ℚ) ^ mass b.toConfig *
          (Polynomial.X : Polynomial ℚ) ^ (∑ i : activeSet b, (p.2.1 i).val * purePrice W t i.1))
          (fun ⟨k, _⟩ => by rw [mass_rebuild, pow_add]; rfl)]
        rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun r =>
          ∑ k : ExactComp (activeSet b) r,
            (Polynomial.X : Polynomial ℚ) ^ mass b.toConfig *
            (Polynomial.X : Polynomial ℚ) ^ (∑ i : activeSet b, (k.1 i).val * purePrice W t i.1)) (M + 1)]
        refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
      rw [hLHS]
      symm
      change ∑ x ∈ Finset.range (N + 1),
            PowerSeries.coeff (N - x)
              (PowerSeries.C (Polynomial.X ^ mass b.toConfig) *
               PowerSeries.X ^ (a + 1) *
               ∏ i ∈ activeSet b, geomSeries (Polynomial.X ^ purePrice W t i)) = _
      have hdrop : ∑ x ∈ Finset.range (N + 1),
            PowerSeries.coeff (N - x)
              (PowerSeries.C (Polynomial.X ^ mass b.toConfig) *
               PowerSeries.X ^ (a + 1) *
               ∏ i ∈ activeSet b, geomSeries (Polynomial.X ^ purePrice W t i)) =
          ∑ x ∈ Finset.range (M + 1),
            PowerSeries.coeff (N - x)
              (PowerSeries.C (Polynomial.X ^ mass b.toConfig) *
               PowerSeries.X ^ (a + 1) *
               ∏ i ∈ activeSet b, geomSeries (Polynomial.X ^ purePrice W t i)) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ N + 1)) ?_
        intro x hx hxn
        simp only [Finset.mem_range] at hx hxn
        rw [coeff_term_eq W t b (N - x), ite_eq_right (by omega : ¬ (a + 1 ≤ N - x))]
      rw [hdrop, ← Finset.sum_range_reflect _ (M + 1)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hidx : N - (M + 1 - 1 - r) = a + 1 + r := by omega
      rw [hidx, coeff_term_eq W t b (a + 1 + r),
          ite_eq_left (by omega : a + 1 ≤ a + 1 + r),
          show a + 1 + r - (a + 1) = r by omega]
    · rw [Finset.sum_eq_zero fun C hC => ?_]
      · symm
        exact Finset.sum_eq_zero fun x hx => by
          simp only [Finset.mem_range] at hx
          rw [coeff_term_eq W t b (N - x), ite_eq_right (by omega)]
      · have hrb : reduceBase W t T (fun v => (C.1 v).val) = b := (Finset.mem_filter.mp hC).2
        have hlt_C : harvest W t (rebuild b (fun i => ((C.1 i.1).val - T i.1) / purePrice W t i.1)) < N :=
          (rebuild_quot_of_reduceBase_eq hrb).symm ▸ C.2
        rw [harvest_rebuild hT] at hlt_C
        exact absurd (by omega) hlt

end PaperX3
