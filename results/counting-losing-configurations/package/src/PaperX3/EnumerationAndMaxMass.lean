import PaperX3.EventualPoly
import PaperX3.FixedSource

/-! Quotient-simplex enumeration of componentwise maximal `N`-losers with exact
prefilter count `C(N + n - 2, n - 1) * ∏_{v ≠ u, t} q_v` (Theorem 15), and exact
multiplicity and eventual polynomiality of maximum-mass `N`-losers (Theorem 17). -/

namespace PaperX3

open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Quotient-simplex enumeration (Theorem 15) -/

/-- Helper vertex set `V \ {u, t}`. -/
def helperVerts (u t : V) : Finset V :=
  (Finset.univ.erase u).erase t

theorem helperVerts_card {u t : V} (hut : u ≠ t) :
    (helperVerts u t).card = Fintype.card V - 2 := by
  unfold helperVerts
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hut.symm, Finset.mem_univ t⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- A prefilter candidate `(z, a, r)`: target stock `z < N`, quotient vector
`a` with `∑_{v ∈ helperVerts u t} a_v ≤ N - z - 1`, and residue vector
`0 ≤ r_v < q_v`. -/
abbrev QuotientCandidate (W : WeightedGraph V) (u t : V) (N : ℕ) :=
  Σ z : Fin N,
    LeComp (helperVerts u t) (N - z.val - 1) ×
    (∀ v : helperVerts u t, Fin (purePrice W t v.1))

/-- Reconstruct the helper-plus-target stock `H_cand` (with `0` at `u`) from a candidate. -/
noncomputable def QuotientCandidate.toHelper {W : WeightedGraph V} {u t : V} {N : ℕ}
    (c : QuotientCandidate W u t N) : Config V :=
  fun v =>
    if hv : v ∈ helperVerts u t then
      (c.2.1.1 ⟨v, hv⟩).val * purePrice W t v + (c.2.2 ⟨v, hv⟩).val
    else if v = t then c.1.val
    else 0

theorem QuotientCandidate.toHelper_source' {W : WeightedGraph V} {u t : V} (hut : u ≠ t) {N : ℕ}
    (c : QuotientCandidate W u t N) : c.toHelper u = 0 := by
  have hnot : u ∉ helperVerts u t := by simp [helperVerts]
  dsimp only [QuotientCandidate.toHelper]
  rw [dite_eq_right hnot, ite_eq_right hut]

theorem QuotientCandidate.toHelper_target {W : WeightedGraph V} {u t : V} {N : ℕ}
    (c : QuotientCandidate W u t N) : c.toHelper t = c.1.val := by
  have hnot : t ∉ helperVerts u t := by simp [helperVerts]
  dsimp only [QuotientCandidate.toHelper]
  rw [dite_eq_right hnot, ite_eq_left rfl]

/-- **Exact prefilter candidate count (Theorem 15):** for distinct `u, t` (`n ≥ 2`) and `N ≥ 1`,
the quotient-simplex prefilter contains exactly `C(N + n - 2, n - 1) * ∏_{v ≠ u, t} q_v`
helper contexts. -/
theorem card_quotientCandidates (W : WeightedGraph V) {u t : V} (hut : u ≠ t) (N : ℕ) :
    Fintype.card (QuotientCandidate W u t N) =
      Nat.choose (N + Fintype.card V - 2) (Fintype.card V - 1) *
      ∏ v ∈ helperVerts u t, purePrice W t v := by
  set n := Fintype.card V
  have hn2 : 2 ≤ n := by
    have := Finset.card_le_univ ({u, t} : Finset V)
    rwa [Finset.card_pair hut] at this
  have hcard_h : (helperVerts u t).card = n - 2 := helperVerts_card hut
  unfold QuotientCandidate
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_leComp, Fintype.card_pi, Fintype.card_fin]
  rw [← Finset.sum_mul]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range
      (fun z => Nat.choose (N - z - 1 + (helperVerts u t).card) (helperVerts u t).card) N]
    have hrew : ∑ k ∈ Finset.range N,
          Nat.choose (N - (N - 1 - k) - 1 + (helperVerts u t).card) (helperVerts u t).card =
        ∑ k ∈ Finset.range N, Nat.choose (k + (helperVerts u t).card) (helperVerts u t).card := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < N := Finset.mem_range.mp hk
      congr 1; omega
    have href := Finset.sum_range_reflect
      (fun z => Nat.choose (N - z - 1 + (helperVerts u t).card) (helperVerts u t).card) N
    rw [← href, hrew]
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    | succ M =>
      rw [sum_choose_hockey (helperVerts u t).card M, hcard_h]
      congr 1 <;> omega
  · exact Finset.prod_bij (fun i _ => i.1) (fun i _ => i.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

/-- Candidate passes the endpoint retention test: `β_N(H) > 0` and every
non-source unit increment raises `h(H + (β_N(H) - 1) e_u)` to at least `N`. -/
def QuotientCandidate.Retained (W : WeightedGraph V) {u t : V} {N : ℕ}
    (c : QuotientCandidate W u t N) : Prop :=
  let H := c.toHelper
  let β := beta W u t H N
  0 < β ∧ ∀ v : V, v ≠ u → N ≤ harvest W t (configAdd (configAdd H (pureConfig u (β - 1))) (unitConfig v))

/-- The board produced from a candidate: `H_cand + (β_N(H_cand) - 1) e_u`. -/
noncomputable def QuotientCandidate.toBoard (W : WeightedGraph V) {u t : V} {N : ℕ}
    (c : QuotientCandidate W u t N) : Config V :=
  configAdd c.toHelper (pureConfig u (beta W u t c.toHelper N - 1))

/-- **Soundness and completeness of quotient-simplex enumeration (Theorem 15):**
a configuration `C` is a componentwise maximal `N`-loser if and only if
`C = c.toBoard` for some retained candidate `c ∈ QuotientCandidate W u t N`
(and in fact that candidate is unique). -/
theorem quotient_enumeration_iff (W : WeightedGraph V) {u t : V} (hut : u ≠ t)
    {N : ℕ} (hN : 1 ≤ N) (C : Config V) :
    IsMaximalLoser W t N C ↔
      ∃ c : QuotientCandidate W u t N, c.Retained W ∧ c.toBoard W = C := by
  constructor
  · intro hmax
    have hlt : harvest W t C < N := hmax.1
    have hz_lt : C t < N := by
      have := coord_lt_of_loser W t hlt t
      rwa [purePrice_self, Nat.mul_one] at this
    -- Quotient sum on `helperVerts u t` is at most `N - C t - 1`.
    have hsum_le : ∑ v : helperVerts u t, C v.1 / purePrice W t v.1 ≤ N - C t - 1 := by
      have h1 := harvest_ge_sum_div W t C
      have ht_mem : t ∈ Finset.univ := Finset.mem_univ t
      have hu_mem : u ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hut, Finset.mem_univ u⟩
      have hsplit : ∑ v : V, C v / purePrice W t v =
          C t + C u / purePrice W t u + ∑ v ∈ helperVerts u t, C v / purePrice W t v := by
        rw [← Finset.add_sum_erase Finset.univ _ ht_mem,
            ← Finset.add_sum_erase (Finset.univ.erase t) _ hu_mem]
        have hrem : (Finset.univ.erase t).erase u = helperVerts u t := by
          ext v; simp [helperVerts, and_comm]
        rw [hrem, purePrice_self, Nat.div_one, Nat.add_assoc]
      have hbij : ∑ v : helperVerts u t, C v.1 / purePrice W t v.1 =
          ∑ v ∈ helperVerts u t, C v / purePrice W t v :=
        Finset.sum_bij (fun i _ => i.1) (fun i _ => i.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have h1' : C t + ∑ v : helperVerts u t, C v.1 / purePrice W t v.1 ≤ harvest W t C := by
        rw [hbij]
        have := h1
        rw [hsplit] at this
        exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (C t) _) _) this
      omega
    let a : helperVerts u t → Fin (N - C t - 1 + 1) := fun v =>
      ⟨C v.1 / purePrice W t v.1, Nat.lt_succ_of_le (by
        have := Finset.single_le_sum (f := fun w : helperVerts u t => C w.1 / purePrice W t w.1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        omega)⟩
    let r : ∀ v : helperVerts u t, Fin (purePrice W t v.1) := fun v =>
      ⟨C v.1 % purePrice W t v.1, Nat.mod_lt _ (purePrice_pos W t v.1)⟩
    let c : QuotientCandidate W u t N := ⟨⟨C t, hz_lt⟩, ⟨⟨a, hsum_le⟩, r⟩⟩
    have hH_eq : ∀ v : V, v ≠ u → c.toHelper v = C v := by
      intro v hvu
      dsimp only [QuotientCandidate.toHelper, c]
      by_cases hvt : v = t
      · subst hvt
        rw [dite_eq_right (by simp [helperVerts]), ite_eq_left rfl]
      · have hmem : v ∈ helperVerts u t :=
          Finset.mem_erase.mpr ⟨hvt, Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩⟩
        rw [dite_eq_left hmem]
        have hdm := Nat.div_add_mod (C v) (purePrice W t v)
        dsimp only [a, r]; rw [Nat.mul_comm]; exact hdm
    have hC_eq : C = configAdd c.toHelper (pureConfig u (C u)) := by
      funext v
      by_cases hvu : v = u
      · subst hvu
        simp only [configAdd_apply, c.toHelper_source' hut, Nat.zero_add, pureConfig_self]
      · simp only [configAdd_apply, pureConfig_ne _ hvu, Nat.add_zero, hH_eq v hvu]
    -- Since `C` loses at `N` and `C + e_u` wins at `N`, we must have `C u = β_N(H) - 1`.
    have hβ_gt : C u < beta W u t c.toHelper N := by
      by_contra hge; push Not at hge
      have hwin := (beta_le_iff W u t c.toHelper N (C u)).mp hge
      rw [← hC_eq] at hwin; omega
    have hβ_le : beta W u t c.toHelper N ≤ C u + 1 := by
      rw [beta_le_iff]
      have hinc := hmax.2 u
      have heq : configAdd c.toHelper (pureConfig u (C u + 1)) = configAdd C (unitConfig u) := by
        rw [hC_eq, configAdd_assoc]
        have hu : configAdd c.toHelper (pureConfig u (C u)) u = C u := by
          simp [configAdd, c.toHelper_source' hut]
        rw [hu]
        change configAdd c.toHelper (pureConfig u (C u + 1)) =
          configAdd c.toHelper (configAdd (pureConfig u (C u)) (pureConfig u 1))
        rw [pureConfig_add]
      rwa [heq]
    have hCu_eq : C u = beta W u t c.toHelper N - 1 := by omega
    have hboard : c.toBoard W = C := by
      unfold QuotientCandidate.toBoard
      rw [← hCu_eq, ← hC_eq]
    refine ⟨c, ⟨by omega, fun v _ => ?_⟩, hboard⟩
    rw [show configAdd c.toHelper (pureConfig u (beta W u t c.toHelper N - 1)) = C from hboard]
    exact hmax.2 v
  · rintro ⟨c, ⟨hβpos, hinc⟩, rfl⟩
    refine ⟨?_, fun j => ?_⟩
    · unfold QuotientCandidate.toBoard
      by_contra hge; push Not at hge
      have := (beta_le_iff W u t c.toHelper N (beta W u t c.toHelper N - 1)).mpr hge
      omega
    · by_cases hju : j = u
      · subst hju
        have heq : configAdd (c.toBoard W) (unitConfig j) =
            configAdd c.toHelper (pureConfig j (beta W j t c.toHelper N)) := by
          unfold QuotientCandidate.toBoard
          rw [configAdd_assoc]
          change configAdd c.toHelper (configAdd (pureConfig j (beta W j t c.toHelper N - 1)) (pureConfig j 1)) =
            configAdd c.toHelper (pureConfig j (beta W j t c.toHelper N))
          rw [pureConfig_add, Nat.sub_add_cancel hβpos]
        rw [heq]
        exact (beta_le_iff W j t c.toHelper N _).mp (Nat.le_refl _)
      · exact hinc j hju

/-! ### Maximum-mass `N`-losers and exact multiplicity (Theorem 17) -/

/-- A configuration `C` is a *maximum-mass `N`-loser* when it loses at `N` and
achieves the largest mass among all `N`-losers. -/
def IsMaxMassLoser (W : WeightedGraph V) (t : V) (N : ℕ) (C : Config V) : Prop :=
  IsLoser W t N C ∧ ∀ D : Config V, IsLoser W t N D → mass D ≤ mass C

theorem isMaxMassLoser_isMaximalLoser (W : WeightedGraph V) (t : V) {N : ℕ}
    {C : Config V} (h : IsMaxMassLoser W t N C) : IsMaximalLoser W t N C := by
  refine ⟨h.1, fun j => ?_⟩
  by_contra hlt; push Not at hlt
  have hle := h.2 (configAdd C (unitConfig j)) hlt
  rw [mass_add, mass_unit] at hle
  omega

/-- Maximum pure price among active coordinates of a base `b`. -/
noncomputable def baseMaxPrice {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (b : Box W t T) : ℕ :=
  (activeSet b).sup fun v => purePrice W t v

/-- Number `m_b` of active coordinates achieving `baseMaxPrice b`. -/
noncomputable def baseMaxPriceMult {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (b : Box W t T) : ℕ :=
  ((activeSet b).filter fun v => purePrice W t v = baseMaxPrice b).card

theorem baseMaxPriceMult_pos {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (b : Box W t T) : 0 < baseMaxPriceMult b := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup (activeSet b) (activeSet_nonempty hT b)
    (fun v => purePrice W t v)
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hmax.symm⟩⟩

/-- Largest mass among maximal `N`-losers having base `b` (assuming `h(b) < N`). -/
noncomputable def baseMaxMass {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (b : Box W t T) (N : ℕ) : ℕ :=
  mass b.toConfig + (N - 1 - harvest W t b.toConfig) * baseMaxPrice b

/-- Exact maximum losing mass `M_N = max {|C| : h(C) < N}`. -/
noncomputable def maxLosingMass (W : WeightedGraph V) (t : V) (N : ℕ) : ℕ :=
  ((Finset.univ : Finset (∀ v : V, Fin (N * purePrice W t v))).filter
    (fun C => harvest W t (fun v => (C v).val) < N)).sup
    fun C => mass (fun v => (C v).val)

/-- Number of maximum-mass `N`-losers. -/
noncomputable def maxMassLosers (W : WeightedGraph V) (t : V) (N : ℕ) : ℕ :=
  Nat.card {C : ∀ v : V, Fin (N * purePrice W t v) //
    IsMaxMassLoser W t N (fun v => (C v).val)}

/-- **Base maximum-mass characterization (Theorem 17):** among maximal `N`-losers
in base `b`, the mass is at most `|b| + (N - 1 - a) R_b`, with equality if and
only if every block `k_i` is placed on an active coordinate of price `R_b`. -/
theorem mass_rebuild_eq_baseMaxMass_iff {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (b : Box W t T) (k : activeSet b → ℕ)
    (hsum : ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig) :
    mass (rebuild b k) ≤ baseMaxMass b N ∧
    (mass (rebuild b k) = baseMaxMass b N ↔
      ∀ i : activeSet b, 0 < k i → purePrice W t i.1 = baseMaxPrice b) := by
  have hle_each : ∀ i : activeSet b, k i * purePrice W t i.1 ≤ k i * baseMaxPrice b :=
    fun i => Nat.mul_le_mul_left _ (Finset.le_sup (f := fun v => purePrice W t v) i.2)
  have hsum_eq : ∑ i : activeSet b, k i * baseMaxPrice b =
      (N - 1 - harvest W t b.toConfig) * baseMaxPrice b := by
    rw [← Finset.sum_mul, hsum]
  rw [mass_rebuild, baseMaxMass, ← hsum_eq]
  constructor
  · exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hle_each i) _
  · constructor
    · intro heq i hki
      have hsum_same : ∑ j : activeSet b, k j * purePrice W t j.1 =
          ∑ j : activeSet b, k j * baseMaxPrice b := Nat.add_left_cancel heq
      have hterm_eq : k i * purePrice W t i.1 = k i * baseMaxPrice b := by
        by_contra hne
        have hlt : k i * purePrice W t i.1 < k i * baseMaxPrice b :=
          lt_of_le_of_ne (hle_each i) hne
        have := Finset.sum_lt_sum (fun j _ => hle_each j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      exact Nat.eq_of_mul_eq_mul_left hki hterm_eq
    · intro hall
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : k i = 0
      · simp [h0]
      · rw [hall i (Nat.pos_of_ne_zero h0)]

/-- Exact formula for `maxMassLosers`: sum of `C(N - 1 - a + m_b - 1, m_b - 1)`
over all critical bases with `a < N` achieving the maximum losing mass `M_N`. -/
theorem maxMassLosers_eq {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (hN : 1 ≤ N) :
    maxMassLosers W t N =
      ∑ b : Box W t T,
        if IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
            baseMaxMass b N = maxLosingMass W t N then
          Nat.choose (N - 1 - harvest W t b.toConfig + baseMaxPriceMult b - 1)
            (baseMaxPriceMult b - 1)
        else 0 := by
  have hle_max : ∀ E : Config V, harvest W t E < N → mass E ≤ maxLosingMass W t N := by
    intro E hE
    let f : (∀ v : V, Fin (N * purePrice W t v)) → ℕ := fun D => mass (fun v => (D v).val)
    let p : (∀ v : V, Fin (N * purePrice W t v)) → Prop := fun D => harvest W t (fun v => (D v).val) < N
    have hm : (fun v => ⟨E v, coord_lt_of_loser W t hE v⟩ : ∀ v : V, Fin (N * purePrice W t v)) ∈
        Finset.univ.filter p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩
    exact Finset.le_sup (f := f) hm
  -- Helper: `C` is a max-mass `N`-loser iff `C` is a loser with `mass C = maxLosingMass W t N`.
  have hM_iff : ∀ C : Config V, IsMaxMassLoser W t N C ↔
      harvest W t C < N ∧ mass C = maxLosingMass W t N := by
    intro C
    constructor
    · rintro ⟨hlt, hmax⟩
      refine ⟨hlt, Nat.le_antisymm (hle_max C hlt) ?_⟩
      exact Finset.sup_le fun D hD => hmax _ (Finset.mem_filter.mp hD).2
    · rintro ⟨hlt, heq⟩
      exact ⟨hlt, fun D hD => heq ▸ hle_max D hD⟩
  -- Decompose via `maxLoserDecompEquiv` and keep only top-mass bases and top-price blocks.
  have hbase_le : ∀ b : Box W t T, IsCritical W t b.toConfig → harvest W t b.toConfig < N →
      baseMaxMass b N ≤ maxLosingMass W t N := by
    intro b hc hlt
    obtain ⟨v0, hv0, hv0_max⟩ := Finset.exists_mem_eq_sup (activeSet b) (activeSet_nonempty hT b)
      (fun v => purePrice W t v)
    let k0 : activeSet b → ℕ := fun i => if i.1 = v0 then N - 1 - harvest W t b.toConfig else 0
    have hsum0 : ∑ i : activeSet b, k0 i = N - 1 - harvest W t b.toConfig := by
      rw [Finset.sum_eq_single ⟨v0, hv0⟩]
      · simp [k0]
      · intro i _ hi; simp [k0, show i.1 ≠ v0 from fun h => hi (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hm0 : IsMaximalLoser W t N (rebuild b k0) :=
      (isMaximalLoser_rebuild_iff hT hN b k0).mpr ⟨hlt, hc, hsum0⟩
    have hmass0 : mass (rebuild b k0) = baseMaxMass b N :=
      (mass_rebuild_eq_baseMaxMass_iff hT b k0 hsum0).2.mpr fun i hi => by
        dsimp only [k0] at hi
        split_ifs at hi with hiv
        · rw [hiv, show baseMaxPrice b = purePrice W t v0 from hv0_max]
        · omega
    rw [← hmass0]
    exact hle_max (rebuild b k0) hm0.1
  let e : {C : ∀ v : V, Fin (N * purePrice W t v) // IsMaxMassLoser W t N (fun v => (C v).val)} ≃
      Σ b : Box W t T, {k : activeSet b → ℕ //
        IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
        baseMaxMass b N = maxLosingMass W t N ∧
        ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig ∧
        ∀ i : activeSet b, 0 < k i → purePrice W t i.1 = baseMaxPrice b} :=
    { toFun := fun ⟨C, hC⟩ =>
        have hmax := isMaxMassLoser_isMaximalLoser W t hC
        let p := maxLoserDecompEquiv hT hN ⟨C, hmax⟩
        have hrec : rebuild p.1 p.2.1 = fun v => (C v).val :=
          congrFun ((configDecompEquiv W t T).left_inv (fun v => (C v).val)) |> fun _ =>
            (configDecompEquiv W t T).left_inv (fun v => (C v).val)
        have hmassC : mass (rebuild p.1 p.2.1) = maxLosingMass W t N := by
          rw [hrec]; exact ((hM_iff _).mp hC).2
        have ⟨hle_b, heq_b⟩ := mass_rebuild_eq_baseMaxMass_iff hT p.1 p.2.1 p.2.2.2.2
        have hge_b : baseMaxMass p.1 N ≤ maxLosingMass W t N := hbase_le p.1 p.2.2.1 p.2.2.2.1
        have hbeq : baseMaxMass p.1 N = maxLosingMass W t N := by omega
        ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, hbeq, p.2.2.2.2, heq_b.mp (by omega)⟩⟩
      invFun := fun ⟨b, ⟨k, hc, hlt, hbeq, hsum, htop⟩⟩ =>
        have hm : IsMaximalLoser W t N (rebuild b k) :=
          (isMaximalLoser_rebuild_iff hT hN b k).mpr ⟨hlt, hc, hsum⟩
        have hmass : mass (rebuild b k) = maxLosingMass W t N := by
          rw [((mass_rebuild_eq_baseMaxMass_iff hT b k hsum).2.mpr htop), hbeq]
        ⟨fun v => ⟨rebuild b k v, coord_lt_of_loser W t hm.1 v⟩, (hM_iff _).mpr ⟨hm.1, hmass⟩⟩
      left_inv := fun ⟨C, _⟩ => by
        apply Subtype.ext; funext v; apply Fin.ext
        exact congrFun ((configDecompEquiv W t T).left_inv (fun v => (C v).val)) v
      right_inv := fun ⟨b, ⟨k, hc, hlt, hbeq, hsum, htop⟩⟩ => by
        have hr := (configDecompEquiv W t T).right_inv ⟨b, k⟩
        have htr : ∀ (x y : Σ b : Box W t T, activeSet b → ℕ) (h : x = y)
            {P : ∀ b, (activeSet b → ℕ) → Prop} (hx : P x.1 x.2) (hy : P y.1 y.2),
            (⟨x.1, ⟨x.2, hx⟩⟩ : Σ b, {k // P b k}) = ⟨y.1, ⟨y.2, hy⟩⟩ := by
          rintro x _ rfl _ hx hy; rfl
        exact htr (configDecompEquiv W t T (rebuild b k))
          ⟨b, k⟩ hr (P := fun b k =>
            IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
            baseMaxMass b N = maxLosingMass W t N ∧
            ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig ∧
            ∀ i : activeSet b, 0 < k i → purePrice W t i.1 = baseMaxPrice b)
          _ ⟨hc, hlt, hbeq, hsum, htop⟩ }
  unfold maxMassLosers
  rw [Nat.card_congr e]
  have : ∀ b : Box W t T, Finite {k : activeSet b → ℕ //
      IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
      baseMaxMass b N = maxLosingMass W t N ∧
      ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig ∧
      ∀ i : activeSet b, 0 < k i → purePrice W t i.1 = baseMaxPrice b} := fun b =>
    Finite.of_injective (fun x => exactCompNatEquiv (activeSet b)
      (N - 1 - harvest W t b.toConfig) ⟨x.1, x.2.2.2.2.1⟩) (by
        rintro ⟨k₁, _⟩ ⟨k₂, _⟩ h
        apply Subtype.ext; funext i
        exact congrArg (fun p : ExactComp (activeSet b) _ => (p.1 i).val) h)
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hcond : IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
      baseMaxMass b N = maxLosingMass W t N
  · rw [ite_eq_left hcond]
    let topSet : Finset V := (activeSet b).filter fun v => purePrice W t v = baseMaxPrice b
    have htop_ne : topSet.Nonempty := Finset.card_pos.mp (baseMaxPriceMult_pos hT b)
    let ef : {k : activeSet b → ℕ //
        IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
        baseMaxMass b N = maxLosingMass W t N ∧
        ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig ∧
        ∀ i : activeSet b, 0 < k i → purePrice W t i.1 = baseMaxPrice b} ≃
        {g : topSet → ℕ // ∑ i : topSet, g i = N - 1 - harvest W t b.toConfig} :=
      { toFun := fun ⟨k, _, _, _, hsum, htop⟩ =>
          ⟨fun i => k ⟨i.1, (Finset.mem_filter.mp i.2).1⟩, by
            rw [← hsum]
            symm
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun i : activeSet b => purePrice W t i.1 = baseMaxPrice b) (f := k)]
            have hz : ∑ i ∈ Finset.univ.filter
                (fun i : activeSet b => ¬ purePrice W t i.1 = baseMaxPrice b), k i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                by_contra hne
                exact (Finset.mem_filter.mp hi).2 (htop i (Nat.pos_of_ne_zero hne))
            rw [hz, Nat.add_zero]
            exact Finset.sum_bij (fun i hi => ⟨i.1, Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
              (fun j _ => ⟨⟨j.1, (Finset.mem_filter.mp j.2).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp j.2).2⟩, rfl⟩)
              (fun _ _ => rfl)⟩
        invFun := fun ⟨g, hg⟩ =>
          ⟨fun i => if hi : purePrice W t i.1 = baseMaxPrice b
                    then g ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hi⟩⟩ else 0,
           hcond.1, hcond.2.1, hcond.2.2, by
            rw [← hg]
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun i : activeSet b => purePrice W t i.1 = baseMaxPrice b)
              (f := fun i => if hi : purePrice W t i.1 = baseMaxPrice b
                    then g ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hi⟩⟩ else 0)]
            have hz : ∑ i ∈ Finset.univ.filter
                (fun i : activeSet b => ¬ purePrice W t i.1 = baseMaxPrice b),
                (if hi : purePrice W t i.1 = baseMaxPrice b
                 then g ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hi⟩⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => dite_eq_right (Finset.mem_filter.mp hi).2
            rw [hz, Nat.add_zero]
            exact Finset.sum_bij (fun i hi => ⟨i.1, Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
              (fun j _ => ⟨⟨j.1, (Finset.mem_filter.mp j.2).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp j.2).2⟩, rfl⟩)
              (fun i hi => dite_eq_left (Finset.mem_filter.mp hi).2),
           fun i hpos => by
             by_contra hne
             dsimp only at hpos
             rw [dite_eq_right hne] at hpos; omega⟩
        left_inv := fun ⟨k, _, _, _, _, htop⟩ => by
          apply Subtype.ext; funext i; dsimp only
          by_cases hi : purePrice W t i.1 = baseMaxPrice b
          · rw [dite_eq_left hi]
          · rw [dite_eq_right hi]
            by_contra hne
            exact hi (htop i (Nat.pos_of_ne_zero (Ne.symm hne)))
        right_inv := fun ⟨g, _⟩ => by
          apply Subtype.ext; funext i; dsimp only
          rw [dite_eq_left (Finset.mem_filter.mp i.2).2] }
    rw [Nat.card_congr ef, card_nat_exactComp topSet htop_ne]; rfl
  · rw [ite_eq_right hcond]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, hc, hl, hbm, _, _⟩ => hcond ⟨hc, hl, hbm⟩⟩)

/-- **Eventual polynomiality of maximum-mass loser multiplicity (Theorem 17):**
beyond the maximum base harvest and all pairwise affine-line crossings, the
set of leading critical bases is fixed and `maxMassLosers W t N` equals an
exact polynomial in `ℚ[X]`. -/
theorem maxMassLosers_eventually_poly {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) :
    ∃ (N₀ : ℕ) (P : Polynomial ℚ),
      ∀ N ≥ N₀, (maxMassLosers W t N : ℚ) = P.eval (N : ℚ) := by
  let critBases : Finset (Box W t T) := Finset.univ.filter fun b => IsCritical W t b.toConfig
  have hcrit_ne : critBases.Nonempty := by
    -- Pick any `N = maxBoxHarvest + 1` loser of maximum mass; its base is critical.
    set N0 := maxBoxHarvest W t T + 1
    have hlos_ne : ((Finset.univ : Finset (∀ v : V, Fin (N0 * purePrice W t v))).filter
        (fun C => harvest W t (fun v => (C v).val) < N0)).Nonempty :=
      ⟨fun _ => ⟨0, Nat.mul_pos (Nat.succ_pos _) (purePrice_pos W t _)⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
         change harvest W t 0 < N0; rw [harvest_zero]; exact Nat.succ_pos _⟩⟩
    obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image _ (fun C => mass (fun v => (C v).val)) hlos_ne
    have hC_mm : IsMaxMassLoser W t N0 (fun v => (C v).val) :=
      ⟨(Finset.mem_filter.mp hC_mem).2, fun D hD =>
        hC_max (fun v => ⟨D v, coord_lt_of_loser W t hD v⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)⟩
    have hm := isMaxMassLoser_isMaximalLoser W t hC_mm
    let p := configDecompEquiv W t T (fun v => (C v).val)
    have hrb : rebuild p.1 p.2 = fun v => (C v).val := (configDecompEquiv W t T).left_inv _
    have ⟨_, hcb, _⟩ := (isMaximalLoser_rebuild_iff hT (Nat.succ_pos _) p.1 p.2).mp (hrb.symm ▸ hm)
    exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩⟩
  -- Define exact affine intercept `int_b = |b| - (a_b + 1) * R_b` and lexicographic leaders.
  let maxSlope : ℕ := critBases.sup baseMaxPrice
  let topSlopeBases : Finset (Box W t T) := critBases.filter fun b => baseMaxPrice b = maxSlope
  have hts_ne : topSlopeBases.Nonempty := by
    obtain ⟨b, hb, hbm⟩ := Finset.exists_mem_eq_sup critBases hcrit_ne baseMaxPrice
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, hbm.symm⟩⟩
  let intercept : Box W t T → ℤ := fun b =>
    (mass b.toConfig : ℤ) - ((harvest W t b.toConfig + 1 : ℕ) : ℤ) * (baseMaxPrice b : ℤ)
  let maxInt : ℤ := topSlopeBases.sup' hts_ne intercept
  let leadBases : Finset (Box W t T) := topSlopeBases.filter fun b => intercept b = maxInt
  -- Cutoff `N₀`: past `maxBoxHarvest` and past all pairwise slope-gap crossings.
  let maxMassBox : ℕ := Finset.univ.sup fun b : Box W t T => mass b.toConfig
  let maxHarvBox : ℕ := maxBoxHarvest W t T
  let N₀ : ℕ := maxHarvBox + 1 + (maxHarvBox + 1) * maxSlope + maxMassBox + 1
  -- For `N ≥ N₀`, a critical base maximizes `baseMaxMass b N` iff `b ∈ leadBases`.
  have hlead_iff : ∀ N ≥ N₀, ∀ b ∈ critBases,
      baseMaxMass b N = maxLosingMass W t N ↔ b ∈ leadBases := by
    intro N hN b hb
    have hline : ∀ x : Box W t T, harvest W t x.toConfig < N →
        (baseMaxMass x N : ℤ) = (N : ℤ) * (baseMaxPrice x : ℤ) + intercept x := by
      intro x hx
      unfold baseMaxMass
      dsimp only [intercept]
      have : (N - 1 - harvest W t x.toConfig : ℕ) + (harvest W t x.toConfig + 1) = N := by omega
      have hz : ((N - 1 - harvest W t x.toConfig : ℕ) : ℤ) + ((harvest W t x.toConfig + 1 : ℕ) : ℤ) =
          (N : ℤ) := by exact_mod_cast this
      have hm : ((mass x.toConfig + (N - 1 - harvest W t x.toConfig) * baseMaxPrice x : ℕ) : ℤ) =
          (mass x.toConfig : ℤ) + ((N - 1 - harvest W t x.toConfig : ℕ) : ℤ) * (baseMaxPrice x : ℤ) := by
        push_cast; rfl
      rw [hm]
      have hz' : ((N - 1 - harvest W t x.toConfig : ℕ) : ℤ) =
          (N : ℤ) - ((harvest W t x.toConfig + 1 : ℕ) : ℤ) := by linarith
      rw [hz']; ring
    have hharv_lt : ∀ x : Box W t T, harvest W t x.toConfig < N := by
      intro x
      have hle : harvest W t x.toConfig ≤ maxHarvBox :=
        Finset.le_sup (f := fun b : Box W t T => harvest W t b.toConfig) (Finset.mem_univ x)
      omega
    have hstrict_slope : ∀ x ∈ critBases, baseMaxPrice x < maxSlope →
        ∀ y ∈ topSlopeBases, baseMaxMass x N < baseMaxMass y N := by
      intro x hx hsl y hy
      have hxh : harvest W t x.toConfig < N := hharv_lt x
      have hyh : harvest W t y.toConfig < N := hharv_lt y
      have hx_m : mass x.toConfig ≤ maxMassBox :=
        Finset.le_sup (f := fun b : Box W t T => mass b.toConfig) (Finset.mem_univ x)
      have hy_h : harvest W t y.toConfig ≤ maxHarvBox :=
        Finset.le_sup (f := fun b : Box W t T => harvest W t b.toConfig) (Finset.mem_univ y)
      have hy_sl : baseMaxPrice y = maxSlope := (Finset.mem_filter.mp hy).2
      have hxz := hline x hxh
      have hyz := hline y hyh
      rw [hy_sl] at hyz
      have hgap : (baseMaxPrice x : ℤ) + 1 ≤ (maxSlope : ℤ) := by exact_mod_cast hsl
      have hN_ge : (maxHarvBox + 1 : ℤ) * (maxSlope : ℤ) + (maxMassBox : ℤ) + 1 ≤ (N : ℤ) := by
        have : (maxHarvBox + 1) * maxSlope + maxMassBox + 1 ≤ N := by omega
        exact_mod_cast this
      have : (baseMaxMass x N : ℤ) < (baseMaxMass y N : ℤ) := by
        dsimp only [intercept] at hxz hyz
        have hx1 : (0 : ℤ) ≤ ((harvest W t x.toConfig + 1 : ℕ) : ℤ) * (baseMaxPrice x : ℤ) :=
          mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hy1 : ((harvest W t y.toConfig + 1 : ℕ) : ℤ) * (maxSlope : ℤ) ≤
            (maxHarvBox + 1 : ℤ) * (maxSlope : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hy_h 1) (Int.natCast_nonneg _)
        have hx2 : (mass x.toConfig : ℤ) ≤ (maxMassBox : ℤ) := by exact_mod_cast hx_m
        have hy2 : (0 : ℤ) ≤ (mass y.toConfig : ℤ) := Int.natCast_nonneg _
        nlinarith
      exact_mod_cast this
    -- Express `maxLosingMass W t N` as the sup of `baseMaxMass` over `critBases`.
    have hM_eq : maxLosingMass W t N = critBases.sup fun x => baseMaxMass x N := by
      apply Nat.le_antisymm
      · refine Finset.sup_le fun C hC => ?_
        have hlos : harvest W t (fun v => (C v).val) < N := (Finset.mem_filter.mp hC).2
        have hmax_ex : ∃ D : Config V, IsMaximalLoser W t N D ∧ mass (fun v => (C v).val) ≤ mass D := by
          have hne : ((Finset.univ : Finset (∀ v : V, Fin (N * purePrice W t v))).filter
              (fun E => harvest W t (fun v => (E v).val) < N)).Nonempty := ⟨C, hC⟩
          obtain ⟨E, hEm, hEmax⟩ := Finset.exists_max_image _ (fun E => mass (fun v => (E v).val)) hne
          have hE_mm : IsMaxMassLoser W t N (fun v => (E v).val) :=
            ⟨(Finset.mem_filter.mp hEm).2, fun F hF =>
              hEmax (fun v => ⟨F v, coord_lt_of_loser W t hF v⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)⟩
          exact ⟨_, isMaxMassLoser_isMaximalLoser W t hE_mm, hEmax C hC⟩
        obtain ⟨D, hDm, hleD⟩ := hmax_ex
        let p := configDecompEquiv W t T D
        have hrb : rebuild p.1 p.2 = D := (configDecompEquiv W t T).left_inv D
        have ⟨_, hcb, hsum⟩ := (isMaximalLoser_rebuild_iff hT (by omega) p.1 p.2).mp (hrb.symm ▸ hDm)
        have h1 : mass D ≤ baseMaxMass p.1 N := by
          rw [← hrb]; exact (mass_rebuild_eq_baseMaxMass_iff hT p.1 p.2 hsum).1
        have h2 : baseMaxMass p.1 N ≤ critBases.sup fun x => baseMaxMass x N :=
          Finset.le_sup (f := fun x => baseMaxMass x N) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩)
        omega
      · refine Finset.sup_le fun x hx => ?_
        have hxh : harvest W t x.toConfig < N := hharv_lt x
        have hxc : IsCritical W t x.toConfig := (Finset.mem_filter.mp hx).2
        obtain ⟨v0, hv0, hv0_max⟩ := Finset.exists_mem_eq_sup (activeSet x) (activeSet_nonempty hT x)
          (fun v => purePrice W t v)
        let k0 : activeSet x → ℕ := fun i => if i.1 = v0 then N - 1 - harvest W t x.toConfig else 0
        have hsum0 : ∑ i : activeSet x, k0 i = N - 1 - harvest W t x.toConfig := by
          rw [Finset.sum_eq_single ⟨v0, hv0⟩]
          · simp [k0]
          · intro i _ hi; simp [k0, show i.1 ≠ v0 from fun h => hi (Subtype.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hm0 : IsMaximalLoser W t N (rebuild x k0) :=
          (isMaximalLoser_rebuild_iff hT (by omega) x k0).mpr ⟨hxh, hxc, hsum0⟩
        have hmass0 : mass (rebuild x k0) = baseMaxMass x N :=
          (mass_rebuild_eq_baseMaxMass_iff hT x k0 hsum0).2.mpr fun i hi => by
            dsimp only [k0] at hi; split_ifs at hi with hiv
            · rw [hiv, show baseMaxPrice x = purePrice W t v0 from hv0_max]
            · omega
        rw [← hmass0]
        unfold maxLosingMass
        have hm_mem : (fun v => (⟨rebuild x k0 v, coord_lt_of_loser W t hm0.1 v⟩ : Fin (N * purePrice W t v))) ∈
            Finset.univ.filter (fun D : ∀ v : V, Fin (N * purePrice W t v) =>
              harvest W t (fun v => (D v).val) < N) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0.1⟩
        exact Finset.le_sup (f := fun D : ∀ v : V, Fin (N * purePrice W t v) =>
          mass (fun v => (D v).val)) hm_mem
    rw [hM_eq]
    obtain ⟨bstar, hbs_mem, hbs_max⟩ := Finset.exists_mem_eq_sup' hts_ne intercept
    have hbs_crit : bstar ∈ critBases := (Finset.mem_filter.mp hbs_mem).1
    have hbs_sl : baseMaxPrice bstar = maxSlope := (Finset.mem_filter.mp hbs_mem).2
    have hval_star : (baseMaxMass bstar N : ℤ) = (N : ℤ) * (maxSlope : ℤ) + maxInt := by
      rw [hline bstar (hharv_lt bstar), hbs_sl, show maxInt = intercept bstar from hbs_max]
    have hsup_eq : (critBases.sup fun x => baseMaxMass x N) = baseMaxMass bstar N := by
      apply Nat.le_antisymm
      · refine Finset.sup_le fun x hx => ?_
        by_cases hxsl : baseMaxPrice x = maxSlope
        · have hxt : x ∈ topSlopeBases := Finset.mem_filter.mpr ⟨hx, hxsl⟩
          have hxz := hline x (hharv_lt x)
          have hint : intercept x ≤ maxInt := Finset.le_sup' intercept hxt
          have : (baseMaxMass x N : ℤ) ≤ (baseMaxMass bstar N : ℤ) := by
            rw [hxz, hxsl, hval_star]; linarith
          exact_mod_cast this
        · have hlt : baseMaxPrice x < maxSlope :=
            lt_of_le_of_ne (Finset.le_sup (f := baseMaxPrice) hx) hxsl
          exact Nat.le_of_lt (hstrict_slope x hx hlt bstar hbs_mem)
      · exact Finset.le_sup (f := fun x => baseMaxMass x N) hbs_crit
    rw [hsup_eq]
    constructor
    · intro heq
      have hbt : b ∈ topSlopeBases := by
        refine Finset.mem_filter.mpr ⟨hb, ?_⟩
        by_contra hne
        have hlt : baseMaxPrice b < maxSlope :=
          lt_of_le_of_ne (Finset.le_sup (f := baseMaxPrice) hb) hne
        have := hstrict_slope b hb hlt bstar hbs_mem
        omega
      refine Finset.mem_filter.mpr ⟨hbt, ?_⟩
      have hbz := hline b (hharv_lt b)
      rw [(Finset.mem_filter.mp hbt).2] at hbz
      have heqz : (baseMaxMass b N : ℤ) = (baseMaxMass bstar N : ℤ) := by exact_mod_cast heq
      linarith
    · intro hbl
      have hbt : b ∈ topSlopeBases := (Finset.mem_filter.mp hbl).1
      have hbi : intercept b = maxInt := (Finset.mem_filter.mp hbl).2
      have hbz := hline b (hharv_lt b)
      rw [(Finset.mem_filter.mp hbt).2, hbi] at hbz
      exact_mod_cast (hbz.trans hval_star.symm)
  -- Assemble the eventual polynomial over the fixed set `leadBases`.
  let P : Polynomial ℚ :=
    ∑ b ∈ leadBases, binomPoly (harvest W t b.toConfig) (baseMaxPriceMult b - 1)
  refine ⟨N₀, P, fun N hN => ?_⟩
  rw [maxMassLosers_eq hT (by omega), Nat.cast_sum]
  change _ = (Polynomial.evalRingHom (N : ℚ)) P
  rw [map_sum]
  have hlhs : ∑ x : Box W t T,
      ((if IsCritical W t x.toConfig ∧ harvest W t x.toConfig < N ∧
            baseMaxMass x N = maxLosingMass W t N then
          Nat.choose (N - 1 - harvest W t x.toConfig + baseMaxPriceMult x - 1)
            (baseMaxPriceMult x - 1)
        else 0 : ℕ) : ℚ) =
      ∑ b ∈ leadBases,
        ((if IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
              baseMaxMass b N = maxLosingMass W t N then
            Nat.choose (N - 1 - harvest W t b.toConfig + baseMaxPriceMult b - 1)
              (baseMaxPriceMult b - 1)
          else 0 : ℕ) : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ leadBases) fun b _ hbn => ?_
    have hcond : ¬ (IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
        baseMaxMass b N = maxLosingMass W t N) := by
      rintro ⟨hc, _, hbm⟩
      exact hbn ((hlead_iff N hN b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)).mp hbm)
    rw [ite_eq_right hcond, Nat.cast_zero]
  rw [hlhs]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbt := (Finset.mem_filter.mp hb).1
  have hbc : b ∈ critBases := (Finset.mem_filter.mp hbt).1
  have hcrit : IsCritical W t b.toConfig := (Finset.mem_filter.mp hbc).2
  have hlt : harvest W t b.toConfig < N := by
    have hle : harvest W t b.toConfig ≤ maxHarvBox :=
      Finset.le_sup (f := fun b : Box W t T => harvest W t b.toConfig) (Finset.mem_univ b)
    omega
  have hbm : baseMaxMass b N = maxLosingMass W t N := (hlead_iff N hN b hbc).mpr hb
  rw [ite_eq_left ⟨hcrit, hlt, hbm⟩]
  change (((N - 1 - harvest W t b.toConfig + baseMaxPriceMult b - 1).choose
    (baseMaxPriceMult b - 1) : ℕ) : ℚ) =
    (binomPoly (harvest W t b.toConfig) (baseMaxPriceMult b - 1)).eval (N : ℚ)
  rw [binomPoly_eval_nat _ _ _ hlt]
  have hpos := baseMaxPriceMult_pos hT b
  rw [Nat.add_sub_assoc hpos]

end PaperX3
