import PaperC2.Spectrum
import PaperC2.RectangleMass
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
Disjoint-block convolution factorization, zero-demand annihilation and shared
coordinate obstructions, positive coverage capacity upper bounds, and knapsack
score-retirement soundness.
-/
namespace PaperC2.Demands

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Restriction of a box spectrum to coordinates in `S` (fixing `v ∉ S` to `0`). -/
noncomputable def spectrumOn (L U : Config V) (S : Finset V) (T : Finset (Config V)) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((stockRectangle L U).filter fun C => (∀ v ∉ S, C v = 0) ∧ Avoids T C).image
    fun C => (mass C, (support C).card)

/-- Exact zero-extended block bounds: `L_S(v) = L(v)` on `S` and `0` outside `S`. -/
def maskConfig (S : Finset V) (C : Config V) : Config V :=
  fun v => if v ∈ S then C v else 0

theorem maskConfig_add_compl (S : Finset V) (C : Config V) :
    configAdd (maskConfig S C) (maskConfig Sᶜ C) = C := by
  funext v
  by_cases hv : v ∈ S <;> simp [maskConfig, hv]

theorem mass_maskConfig_add_compl (S : Finset V) (C : Config V) :
    mass C = mass (maskConfig S C) + mass (maskConfig Sᶜ C) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ S <;> simp [maskConfig, hv]

theorem support_maskConfig_card_add_compl (S : Finset V) (C : Config V) :
    (support C).card = (support (maskConfig S C)).card + (support (maskConfig Sᶜ C)).card := by
  classical
  have hdisj : Disjoint (support (maskConfig S C)) (support (maskConfig Sᶜ C)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mem_support_iff] at h1 h2
    by_cases hv : v ∈ S <;> simp [maskConfig, hv] at h1 h2
  have hunion : support C = support (maskConfig S C) ∪ support (maskConfig Sᶜ C) := by
    ext v
    simp only [mem_support_iff, Finset.mem_union]
    by_cases hv : v ∈ S <;> simp [maskConfig, hv]
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- `S`-restricted spectrum computed via masked lower/upper bounds. -/
noncomputable def blockSpectrum (L U : Config V) (S : Finset V) (T : Finset (Config V)) :
    Finset (ℕ × ℕ) :=
  spectrum (maskConfig S L) (maskConfig S U) T

/-- When every demand in `T` vanishes outside `S`, dominance depends only on the
coordinates inside `S`. -/
theorem dominates_maskConfig_iff (S : Finset V) {C d : Config V}
    (hd : ∀ v ∉ S, d v = 0) :
    Dominates (maskConfig S C) d ↔ Dominates C d := by
  constructor
  · intro h v
    by_cases hv : v ∈ S
    · simpa [maskConfig, hv] using h v
    · simp [hd v hv]
  · intro h v
    by_cases hv : v ∈ S
    · simpa [maskConfig, hv] using h v
    · simp [maskConfig, hv, hd v hv]

theorem avoids_maskConfig_iff (S : Finset V) (T : Finset (Config V)) {C : Config V}
    (hT : ∀ d ∈ T, ∀ v ∉ S, d v = 0) :
    Avoids T (maskConfig S C) ↔ Avoids T C := by
  simp only [Avoids, Covered]
  constructor <;> intro h ⟨d, hd, hdom⟩
  · exact h ⟨d, hd, (dominates_maskConfig_iff S (hT d hd)).mpr hdom⟩
  · exact h ⟨d, hd, (dominates_maskConfig_iff S (hT d hd)).mp hdom⟩

/-- Exact disjoint-block convolution factorization: if every demand in `T₁` is
supported in `S` and every demand in `T₂` is supported in `Sᶜ`, the joint
mass-support spectrum of `T₁ ∪ T₂` equals the Boolean semiring convolution of
the two independent block spectra. -/
theorem spectrum_disjoint_block_factor (L U : Config V) (S : Finset V)
    (T₁ T₂ : Finset (Config V))
    (h1 : ∀ d ∈ T₁, ∀ v ∉ S, d v = 0)
    (h2 : ∀ d ∈ T₂, ∀ v ∈ S, d v = 0) :
    spectrum L U (T₁ ∪ T₂) =
      spectrumConv (blockSpectrum L U S T₁) (blockSpectrum L U Sᶜ T₂) := by
  classical
  have h2' : ∀ d ∈ T₂, ∀ v ∉ Sᶜ, d v = 0 := by
    intro d hd v hv; simp only [Finset.mem_compl, not_not] at hv; exact h2 d hd v hv
  ext p
  simp only [mem_spectrumConv, blockSpectrum]
  constructor
  · intro hp
    rcases p with ⟨M, s⟩
    obtain ⟨C, hbox, hav, hm, hs⟩ := (mem_spectrum L U (T₁ ∪ T₂) M s).mp hp
    have ⟨hav1, hav2⟩ := (avoids_union T₁ T₂ C).mp hav
    refine ⟨(mass (maskConfig S C), (support (maskConfig S C)).card), ?_,
            (mass (maskConfig Sᶜ C), (support (maskConfig Sᶜ C)).card), ?_, ?_⟩
    · apply (mem_spectrum _ _ _ _ _).mpr
      refine ⟨maskConfig S C, ?_, (avoids_maskConfig_iff S T₁ h1).mpr hav1, rfl, rfl⟩
      constructor <;> intro v <;> by_cases hv : v ∈ S <;> simp [maskConfig, hv]
      · exact hbox.1 v
      · exact hbox.2 v
    · apply (mem_spectrum _ _ _ _ _).mpr
      refine ⟨maskConfig Sᶜ C, ?_, (avoids_maskConfig_iff Sᶜ T₂ h2').mpr hav2, rfl, rfl⟩
      constructor <;> intro v <;> by_cases hv : v ∈ S <;> simp [maskConfig, hv]
      · exact hbox.1 v
      · exact hbox.2 v
    · apply Prod.ext
      · rw [← mass_maskConfig_add_compl S C, hm]
      · rw [← support_maskConfig_card_add_compl S C, hs]
  · rintro ⟨⟨m1, s1⟩, hp1, ⟨m2, s2⟩, hp2, rfl⟩
    obtain ⟨C₁, hb1, hav1, hm1, hs1⟩ := (mem_spectrum _ _ _ m1 s1).mp hp1
    obtain ⟨C₂, hb2, hav2, hm2, hs2⟩ := (mem_spectrum _ _ _ m2 s2).mp hp2
    let C := configAdd C₁ C₂
    have hC1 : maskConfig S C = C₁ := by
      funext v; by_cases hv : v ∈ S
      · have hzero := hb2.2 v; simp [maskConfig, hv] at hzero
        have : C₂ v = 0 := by omega
        simp [C, maskConfig, hv, this]
      · have hzero := hb1.2 v; simp [maskConfig, hv] at hzero
        have : C₁ v = 0 := by omega
        simp [C, maskConfig, hv, this]
    have hC2 : maskConfig Sᶜ C = C₂ := by
      funext v; by_cases hv : v ∈ S
      · have hzero := hb2.2 v; simp [maskConfig, hv] at hzero
        have : C₂ v = 0 := by omega
        simp [C, maskConfig, hv, this]
      · have hzero := hb1.2 v; simp [maskConfig, hv] at hzero
        have : C₁ v = 0 := by omega
        simp [C, maskConfig, hv, this]
    have hbox : InStockRectangle L U C := by
      constructor <;> intro v <;> by_cases hv : v ∈ S
      · have := hb1.1 v; simp [maskConfig, hv] at this; simp [C]; omega
      · have := hb2.1 v; simp [maskConfig, hv] at this; simp [C]; omega
      · have h1u := hb1.2 v; have h2u := hb2.2 v; simp [maskConfig, hv] at h1u h2u; simp [C]; omega
      · have h1u := hb1.2 v; have h2u := hb2.2 v; simp [maskConfig, hv] at h1u h2u; simp [C]; omega
    have hav : Avoids (T₁ ∪ T₂) C := by
      apply (avoids_union T₁ T₂ C).mpr
      exact ⟨(avoids_maskConfig_iff S T₁ h1).mp (hC1.symm ▸ hav1),
             (avoids_maskConfig_iff Sᶜ T₂ h2').mp (hC2.symm ▸ hav2)⟩
    apply (mem_spectrum L U (T₁ ∪ T₂) _ _).mpr
    refine ⟨C, hbox, hav, ?_, ?_⟩
    · rw [mass_maskConfig_add_compl S C, hC1, hC2, hm1, hm2]
    · rw [support_maskConfig_card_add_compl S C, hC1, hC2, hs1, hs2]

/-- Zero-demand annihilation: inserting the zero demand into either factor
collapses the entire spectrum to `∅`, even if the other block has avoiders. -/
theorem zero_demand_annihilates_factor (L U : Config V) (S : Finset V)
    (T₁ T₂ : Finset (Config V))
    (h1 : ∀ d ∈ T₁, ∀ v ∉ S, d v = 0)
    (h2 : ∀ d ∈ T₂, ∀ v ∈ S, d v = 0)
    (hzero : (fun _ : V => 0) ∈ T₁) :
    spectrum L U (T₁ ∪ T₂) = ∅ := by
  rw [spectrum_disjoint_block_factor L U S T₁ T₂ h1 h2, blockSpectrum,
    zero_demand_finite_spectrum_empty _ _ T₁ hzero, spectrumConv_empty_left]

/-- A single demand spanning two coordinates can break naive independent
block factorization: on `Fin 2` with box `[0, 1]²` and single demand `(1, 1)`,
neither coordinate alone is constrained, so the product of empty-block spectra
includes `(2, 2)`, whereas the true spectrum excludes `(2, 2)`. -/
theorem shared_coord_breaks_naive_factorization :
    let L : Config (Fin 2) := fun _ => 0
    let U : Config (Fin 2) := fun _ => 1
    let d : Config (Fin 2) := fun _ => 1
    let S : Finset (Fin 2) := {0}
    (2, 2) ∈ spectrumConv (blockSpectrum L U S ∅) (blockSpectrum L U Sᶜ ∅) ∧
    (2, 2) ∉ spectrum L U {d} := by
  intro L U d S
  constructor
  · rw [mem_spectrumConv]
    refine ⟨(1, 1), ?_, (1, 1), ?_, rfl⟩
    · apply (mem_spectrum _ _ _ 1 1).mpr
      refine ⟨fun v => if v = 0 then 1 else 0, ?_, avoids_empty _, ?_, ?_⟩
      · constructor <;> intro v <;> fin_cases v <;> simp [L, U, S, maskConfig]
      · simp [mass]
      · decide
    · apply (mem_spectrum _ _ _ 1 1).mpr
      refine ⟨fun v => if v = 1 then 1 else 0, ?_, avoids_empty _, ?_, ?_⟩
      · constructor <;> intro v <;> fin_cases v <;> simp [L, U, S, maskConfig]
      · simp [mass]
      · decide
  · intro hmem
    obtain ⟨C, hb, hav, hm, _⟩ := (mem_spectrum L U {d} 2 2).mp hmem
    have h0 := hb.2 0; have h1 := hb.2 1
    have hsum : C 0 + C 1 = 2 := by simpa [mass, Fin.sum_univ_two] using hm
    have hc0 : C 0 = 1 := by simp [U] at h0 h1; omega
    have hc1 : C 1 = 1 := by simp [U] at h0 h1; omega
    apply hav
    refine ⟨d, Finset.mem_singleton_self d, fun v => ?_⟩
    fin_cases v <;> simp [d, hc0, hc1]

/-! ### Positive coverage capacity upper bound -/

/-- Positive-cover capacity upper bound: if every demand in `T` reaches root `r`
in `G`, `U` covers mass `M0` on every coordinate (`∀ v, M0 ≤ U v`), and the full
spectrum of `([0, U], T)` contains no pair `(M0, s)`, then every configuration
on `G` with mass at least `M0` reaches `r`. No exhaustive nonwinner search is
needed. Exact tightness (`capacity = M0 - 1`) requires a separate losing witness
of mass `M0 - 1`. -/
theorem positive_cover_capacity_upper_bound (G : SimpleGraph V) (r : V)
    (U : Config V) (T : Finset (Config V)) (M0 : ℕ)
    (hU : ∀ v, M0 ≤ U v)
    (hport : ∀ d ∈ T, Reachable G d r)
    (hcov : ∀ s, (M0, s) ∉ spectrum (fun _ => 0) U T)
    (C : Config V) (hM : M0 ≤ mass C) :
    Reachable G C r := by
  have hLC : Dominates C (fun _ => 0) := fun _ => Nat.zero_le _
  have h0le : mass (fun _ : V => 0) ≤ M0 := by simp [mass]
  obtain ⟨C', _, hCC', hmass'⟩ := exists_intermediate_mass (fun _ => 0) C M0 hLC h0le hM
  have hbox : InStockRectangle (fun _ => 0) U C' := by
    refine ⟨fun _ => Nat.zero_le _, fun v => ?_⟩
    have hvle : C' v ≤ mass C' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    exact Nat.le_trans (hmass' ▸ hvle) (hU v)
  have hzero : SpectrumZero (fun _ => 0) U T M0 (support C').card := by
    intro hat
    exact hcov (support C').card ((mem_spectrum _ _ _ _ _).mpr hat)
  have hwin' : Reachable G C' r :=
    spectrumZero_portfolio_wins G r (fun _ => 0) U T M0 (support C').card
      hport hzero C' hbox hmass' rfl
  exact reachable_monotone G r hwin' hCC'

/-! ### Knapsack score-retirement soundness (with explicit guardrails) -/

/-- Exact score-retirement soundness: given a valid upper bound `U` on all
admissible future score contributions (`∀ f ∈ F, score f ≤ U`), if `a + U < K`,
then erasing the score counter to `0` preserves the acceptance predicate across
every future continuation `f ∈ F`. Note: `a + U < K` already implies `a < K`
(`hfail` is kept explicitly for readability); the two necessary conditions are
validity of `U` and the strict test `a + U < K`. -/
theorem knapsack_retirement_sound {α : Type*} (F : Set α) (score : α → ℕ)
    (a K U : ℕ) (hfail : a < K) (hbound : ∀ f ∈ F, score f ≤ U)
    (hret : a + U < K) :
    ∀ f ∈ F, (K ≤ a + score f) ↔ (K ≤ 0 + score f) := by
  intro f hf
  have hsf : score f ≤ U := hbound f hf
  constructor <;> intro h <;> omega

/-- Sharpness guardrail for knapsack retirement: violating the strict test
`a + U < K` (e.g., erasing an already-accepting score `a ≥ K`), or using a
mass-blind bound `U_small < score f` for a larger actual remaining mass budget,
is unsound. -/
theorem knapsack_retirement_guardrails :
    (∃ a K score, K ≤ a ∧ K ≤ a + score ∧ ¬ (K ≤ 0 + score)) ∧
    (∃ a K U_small score, a < K ∧ a + U_small < K ∧ K ≤ a + score ∧ ¬ (K ≤ 0 + score)) := by
  exact ⟨⟨5, 5, 0, by omega, by omega, by omega⟩,
         ⟨4, 5, 0, 1, by omega, by omega, by omega, by omega⟩⟩

end PaperC2.Demands
