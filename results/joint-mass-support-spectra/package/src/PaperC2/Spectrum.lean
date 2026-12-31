import PaperC2.Basic
import PaperC2.Orthants
import PaperC2.RectangleMass
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod

/-!
Exact joint mass-support spectrum `Σ([L, U], T)` on finite coordinate boxes,
one-coordinate cofactor recurrence, skipped-variable factorization, empty /
zero / empty-vertex base cases, safe degree truncation with explicit `UNKNOWN`
semantics, and the `SimpleGraph` reachability coverage bridge.
-/
namespace PaperC2.Demands

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Existence of a stock in `[L, U]` avoiding `T` with mass `M` and support size `s`. -/
def SpectrumAt (L U : Config V) (T : Finset (Config V)) (M s : ℕ) : Prop :=
  ∃ C, InStockRectangle L U C ∧ Avoids T C ∧ mass C = M ∧ (support C).card = s

/-- Vanishing of the `(M, s)` spectrum coefficient. -/
def SpectrumZero (L U : Config V) (T : Finset (Config V)) (M s : ℕ) : Prop :=
  ¬ SpectrumAt L U T M s

/-- Erase one coordinate of a stock configuration by setting it to `0`. -/
def eraseStock (v : V) (C : Config V) : Config V := Function.update C v 0

/-- Restore coordinate `v` of a stock configuration to value `c`. -/
def restoreStock (v : V) (c : ℕ) (C : Config V) : Config V := Function.update C v c

theorem eraseStock_at (v : V) (C : Config V) : eraseStock v C v = 0 := by
  simp [eraseStock]

theorem eraseStock_other (v w : V) (C : Config V) (hw : w ≠ v) :
    eraseStock v C w = C w := by
  simp [eraseStock, hw]

theorem erase_restore_zero (v : V) (c : ℕ) (C : Config V) (hzero : C v = 0) :
    eraseStock v (restoreStock v c C) = C := by
  funext w
  by_cases hw : w = v
  · subst w; simp [eraseStock, restoreStock]; exact hzero.symm
  · simp [eraseStock, restoreStock, hw]

theorem erase_bounds (L U C : Config V) (v : V) (hbox : InStockRectangle L U C) :
    InStockRectangle (eraseStock v L) (eraseStock v U) (eraseStock v C) := by
  constructor <;> intro w <;> by_cases hw : w = v
  · subst w; simp [eraseStock]
  · simpa [eraseStock, hw] using hbox.1 w
  · subst w; simp [eraseStock]
  · simpa [eraseStock, hw] using hbox.2 w

theorem restore_bounds (L U C : Config V) (v : V) (c : ℕ)
    (hc : L v ≤ c ∧ c ≤ U v)
    (hbox : InStockRectangle (eraseStock v L) (eraseStock v U) C)
    (hzero : C v = 0) :
    InStockRectangle L U (restoreStock v c C) := by
  constructor <;> intro w <;> by_cases hw : w = v
  · subst w; simpa [restoreStock] using hc.1
  · simpa [restoreStock, hw, eraseStock, hzero] using hbox.1 w
  · subst w; simpa [restoreStock] using hc.2
  · simpa [restoreStock, hw, eraseStock, hzero] using hbox.2 w

/-- Exact coordinate decomposition of total mass. -/
theorem mass_eraseStock (C : Config V) (v : V) :
    mass C = C v + mass (eraseStock v C) := by
  classical
  unfold mass
  have hC : (∑ w ∈ Finset.univ, C w) = C v + ∑ w ∈ Finset.univ.erase v, C w := by
    rw [← Finset.sum_erase_add Finset.univ C (Finset.mem_univ v), Nat.add_comm]
  have hE : (∑ w ∈ Finset.univ, eraseStock v C w) =
      ∑ w ∈ Finset.univ.erase v, C w := by
    rw [← Finset.sum_erase_add Finset.univ (eraseStock v C) (Finset.mem_univ v)]
    simp only [eraseStock, Function.update_self, zero_add]
    exact Finset.sum_congr rfl fun w hw => by
      simp [Function.update_of_ne (Finset.mem_erase.mp hw).1]
  rw [hC, hE]

/-- Exact coordinate decomposition of occupied support cardinality. -/
theorem support_eraseStock_card (C : Config V) (v : V) (c : ℕ) (hcv : C v = c) :
    (support C).card = (support (eraseStock v C)).card + if 0 < c then 1 else 0 := by
  classical
  have hsupp : support C = if 0 < c then insert v (support (eraseStock v C))
      else support (eraseStock v C) := by
    by_cases hpos : 0 < c
    · have hset : support C = insert v (support (eraseStock v C)) := by
        ext w
        rw [mem_support_iff C w, Finset.mem_insert, mem_support_iff (eraseStock v C) w]
        by_cases hw : w = v
        · subst w; simp [hcv, hpos, eraseStock]
        · simp [eraseStock, hw]
      simpa [hpos] using hset
    · have hc0 : c = 0 := by omega
      have hset : support C = support (eraseStock v C) := by
        ext w
        rw [mem_support_iff C w, mem_support_iff (eraseStock v C) w]
        by_cases hw : w = v
        · subst w; simp [hcv, hc0, eraseStock]
        · simp [eraseStock, hw]
      simpa [hpos] using hset
  rw [hsupp]
  split_ifs with hpos
  · have hvnot : v ∉ support (eraseStock v C) := by
      intro hv; rw [mem_support_iff] at hv; simp [eraseStock] at hv
    simp [hvnot]
  · simp

/-- One-coordinate cofactor recurrence (existential form). -/
theorem spectrum_cofactor_recurrence (L U : Config V) (T : Finset (Config V))
    (v : V) (M s : ℕ) :
    SpectrumAt L U T M s ↔
      ∃ c, L v ≤ c ∧ c ≤ U v ∧
        ∃ C, InStockRectangle (eraseStock v L) (eraseStock v U) C ∧
          C v = 0 ∧ Avoids (cofactor T v c) C ∧
          c + mass C = M ∧
          (support C).card + (if 0 < c then 1 else 0) = s := by
  constructor
  · rintro ⟨C, hbox, hav, hm, hs⟩
    let c := C v
    refine ⟨c, hbox.1 v, hbox.2 v, eraseStock v C, erase_bounds L U C v hbox,
      eraseStock_at v C, (avoids_cofactor T v c rfl).mpr hav, ?_, ?_⟩
    · rw [← mass_eraseStock C v, hm]
    · rw [← support_eraseStock_card C v c rfl, hs]
  · rintro ⟨c, hl, hu, C, hbox, hzero, hav, hm, hs⟩
    let D := restoreStock v c C
    have hbounds : InStockRectangle L U D := restore_bounds L U C v c ⟨hl, hu⟩ hbox hzero
    have hDv : D v = c := by simp [D, restoreStock]
    have hErase : eraseCoord v D = C := by
      simpa [eraseCoord, eraseStock, D] using erase_restore_zero v c C hzero
    have havD : Avoids T D :=
      (avoids_cofactor T v c hDv).mp (hErase.symm ▸ hav)
    have hMass : mass D = M := by
      rw [mass_eraseStock D v, hDv, erase_restore_zero v c C hzero]; omega
    have hSupport : (support D).card = s := by
      rw [support_eraseStock_card D v c hDv, erase_restore_zero v c C hzero]; omega
    exact ⟨D, hbounds, havD, hMass, hSupport⟩

/-- Finite exact joint mass-support spectrum `Σ([L, U], T)`. -/
noncomputable def spectrum (L U : Config V) (T : Finset (Config V)) : Finset (ℕ × ℕ) := by
  classical
  exact (rectangleAvoiders L U T).image fun C => (mass C, (support C).card)

theorem mem_spectrum (L U : Config V) (T : Finset (Config V)) (M s : ℕ) :
    (M, s) ∈ spectrum L U T ↔ SpectrumAt L U T M s := by
  classical
  simp only [spectrum, Finset.mem_image]
  constructor
  · rintro ⟨C, hC, hpair⟩
    have hav := (mem_rectangleAvoiders L U T C).mp hC
    have hp := Prod.mk.inj hpair
    exact ⟨C, hav.1, hav.2, hp.1, hp.2⟩
  · rintro ⟨C, hb, ha, hm, hs⟩
    exact ⟨C, (mem_rectangleAvoiders L U T C).mpr ⟨hb, ha⟩, by simp [hm, hs]⟩

/-- Mass-support shift contributed by fixing one coordinate at value `c`. -/
def shiftIndex (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (c + p.1, (if 0 < c then 1 else 0) + p.2)

/-- Boolean semiring convolution of two mass-support spectra. -/
noncomputable def spectrumConv (A B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).image fun pq => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)

theorem mem_spectrumConv (A B : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ spectrumConv A B ↔ ∃ a ∈ A, ∃ b ∈ B, (a.1 + b.1, a.2 + b.2) = p := by
  simp only [spectrumConv, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨(a, b), ⟨ha, hb⟩, h⟩

@[simp] theorem spectrumConv_empty_left (B : Finset (ℕ × ℕ)) :
    spectrumConv ∅ B = ∅ := by simp [spectrumConv]

@[simp] theorem spectrumConv_empty_right (A : Finset (ℕ × ℕ)) :
    spectrumConv A ∅ = ∅ := by simp [spectrumConv]

/-- Single-coordinate factor spectrum for an unconstrained coordinate `v`. -/
def singleCoordFactor (L U : Config V) (v : V) : Finset (ℕ × ℕ) :=
  (Finset.Icc (L v) (U v)).image fun c => (c, if 0 < c then 1 else 0)

/-- Finite-set cofactor recurrence for `spectrum`. -/
theorem spectrum_cofactor_or_shift (L U : Config V) (T : Finset (Config V)) (v : V) :
    spectrum L U T = Finset.biUnion (Finset.Icc (L v) (U v)) fun c =>
      (spectrum (eraseStock v L) (eraseStock v U) (cofactor T v c)).image (shiftIndex c) := by
  classical
  ext p
  constructor
  · intro hp
    rcases p with ⟨M, s⟩
    obtain ⟨c, hl, hu, C, hbox, hzero, hav, hm, hs⟩ :=
      (spectrum_cofactor_recurrence L U T v M s).mp ((mem_spectrum L U T M s).mp hp)
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_Icc.mpr ⟨hl, hu⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(mass C, (support C).card), (mem_spectrum _ _ _ _ _).mpr ⟨C, hbox, hav, rfl, rfl⟩, ?_⟩
    ext <;> simp [shiftIndex] <;> omega
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨c, hc, hp⟩
    rcases Finset.mem_image.mp hp with ⟨⟨M, s⟩, hq, heq⟩
    obtain ⟨C, hbox, hav, hm, hs⟩ := (mem_spectrum _ _ _ M s).mp hq
    have hzero : C v = 0 := by
      have hhi := hbox.2 v; simp [eraseStock] at hhi; omega
    have hrec : SpectrumAt L U T (c + M) ((if 0 < c then 1 else 0) + s) :=
      (spectrum_cofactor_recurrence L U T v _ _).mpr
        ⟨c, (Finset.mem_Icc.mp hc).1, (Finset.mem_Icc.mp hc).2,
          C, hbox, hzero, hav, by omega, by omega⟩
    have hp' : p = (c + M, (if 0 < c then 1 else 0) + s) := by
      simpa [shiftIndex] using heq.symm
    rw [hp']; exact (mem_spectrum L U T _ _).mpr hrec

/-- Cofactor of a family that does not constrain coordinate `v` is unchanged. -/
theorem cofactor_of_unconstrained (T : Finset (Config V)) (v : V) (c : ℕ)
    (huncon : ∀ d ∈ T, d v = 0) :
    cofactor T v c = T := by
  classical
  ext d
  simp only [cofactor, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, _⟩, rfl⟩
    have hEq : eraseCoord v e = e := by
      funext w
      by_cases hw : w = v
      · subst w; simp [eraseCoord, huncon e he]
      · simp [eraseCoord, hw]
    rwa [hEq]
  · intro hd
    have hdv : d v = 0 := huncon d hd
    have hEq : eraseCoord v d = d := by
      funext w
      by_cases hw : w = v
      · subst w; simp [eraseCoord, hdv]
      · simp [eraseCoord, hw]
    exact ⟨d, ⟨hd, by omega⟩, hEq⟩

/-- Skipped-variable correctness: a coordinate absent from every demand in `T`
contributes its exact independent factor spectrum convolved with the remainder. -/
theorem spectrum_skipped_var (L U : Config V) (T : Finset (Config V)) (v : V)
    (huncon : ∀ d ∈ T, d v = 0) :
    spectrum L U T =
      spectrumConv (singleCoordFactor L U v)
        (spectrum (eraseStock v L) (eraseStock v U) T) := by
  classical
  rw [spectrum_cofactor_or_shift L U T v]
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_image, mem_spectrumConv, singleCoordFactor]
  constructor
  · rintro ⟨c, hc, q, hq, rfl⟩
    rw [cofactor_of_unconstrained T v c huncon] at hq
    exact ⟨(c, if 0 < c then 1 else 0), ⟨c, hc, rfl⟩, q, hq, rfl⟩
  · rintro ⟨a, ⟨c, hc, rfl⟩, q, hq, rfl⟩
    refine ⟨c, hc, q, ?_, rfl⟩
    rwa [cofactor_of_unconstrained T v c huncon]

/-! ### Safe truncation and explicit `UNKNOWN` semantics -/

/-- Truncated spectrum predicate retaining coefficients within `(massCap, supportCap)`. -/
def TruncatedSpectrumAt (L U : Config V) (T : Finset (Config V))
    (massCap supportCap M s : ℕ) : Prop :=
  M ≤ massCap ∧ s ≤ supportCap ∧ SpectrumAt L U T M s

theorem truncation_sound_within_caps (L U : Config V) (T : Finset (Config V))
    (massCap supportCap M s : ℕ) (hm : M ≤ massCap) (hs : s ≤ supportCap) :
    TruncatedSpectrumAt L U T massCap supportCap M s ↔ SpectrumAt L U T M s := by
  simp [TruncatedSpectrumAt, hm, hs]

theorem shiftIndex_preimage_within_caps (c M s Mc Sc : ℕ)
    (hm : (shiftIndex c (M, s)).1 ≤ Mc) (hs : (shiftIndex c (M, s)).2 ≤ Sc) :
    M ≤ Mc ∧ s ≤ Sc := by
  simp [shiftIndex] at hm hs; omega

noncomputable def truncateSpectrum (Mc Sc : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.filter fun p => p.1 ≤ Mc ∧ p.2 ≤ Sc

theorem truncate_shift_eq (Mc Sc c : ℕ) (S : Finset (ℕ × ℕ)) :
    truncateSpectrum Mc Sc (S.image (shiftIndex c)) =
      truncateSpectrum Mc Sc ((truncateSpectrum Mc Sc S).image (shiftIndex c)) := by
  classical
  ext p
  simp only [truncateSpectrum, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    exact ⟨⟨q, ⟨hq, shiftIndex_preimage_within_caps c q.1 q.2 Mc Sc hp.1 hp.2⟩, rfl⟩, hp⟩
  · rintro ⟨⟨q, ⟨hq, _⟩, rfl⟩, hp⟩
    exact ⟨⟨q, hq, rfl⟩, hp⟩

/-- Exactness of pushing degree truncation inside every cofactor branch. -/
theorem truncated_spectrum_cofactor_or_shift (L U : Config V)
    (T : Finset (Config V)) (v : V) (Mc Sc : ℕ) :
    truncateSpectrum Mc Sc (spectrum L U T) =
      Finset.biUnion (Finset.Icc (L v) (U v)) fun c =>
        truncateSpectrum Mc Sc
          ((truncateSpectrum Mc Sc
            (spectrum (eraseStock v L) (eraseStock v U) (cofactor T v c))).image
              (shiftIndex c)) := by
  classical
  rw [spectrum_cofactor_or_shift, truncateSpectrum, Finset.filter_biUnion]
  congr 1; funext c
  exact truncate_shift_eq Mc Sc c _

/-- Explicit three-valued query outcome preserving `UNKNOWN` outside degree caps. -/
inductive QueryStatus where
  | certifiedAbsent
  | presentGap
  | unknownOutOfCaps
  deriving DecidableEq, Repr

/-- Query a truncated spectrum: pairs outside `(Mc, Sc)` always return `unknownOutOfCaps`. -/
noncomputable def queryTruncated (L U : Config V) (T : Finset (Config V))
    (Mc Sc M s : ℕ) : QueryStatus := by
  classical
  exact if M ≤ Mc ∧ s ≤ Sc then
    if (M, s) ∈ truncateSpectrum Mc Sc (spectrum L U T) then
      QueryStatus.presentGap
    else
      QueryStatus.certifiedAbsent
  else
    QueryStatus.unknownOutOfCaps

theorem queryTruncated_absent_iff (L U : Config V) (T : Finset (Config V))
    (Mc Sc M s : ℕ) :
    queryTruncated L U T Mc Sc M s = QueryStatus.certifiedAbsent ↔
      M ≤ Mc ∧ s ≤ Sc ∧ SpectrumZero L U T M s := by
  classical
  unfold queryTruncated truncateSpectrum SpectrumZero
  by_cases hcap : M ≤ Mc ∧ s ≤ Sc
  · simp [hcap, Finset.mem_filter, mem_spectrum]
  · simp [hcap]; intro hm hs; exact False.elim (hcap ⟨hm, hs⟩)

theorem queryTruncated_out_of_caps (L U : Config V) (T : Finset (Config V))
    (Mc Sc M s : ℕ) (hout : ¬ (M ≤ Mc ∧ s ≤ Sc)) :
    queryTruncated L U T Mc Sc M s = QueryStatus.unknownOutOfCaps := by
  classical
  simp [queryTruncated, hout]

/-! ### Empty-family, zero-demand, and empty-vertex base cases -/

theorem empty_demand_spectrum (L U : Config V) (M s : ℕ) :
    SpectrumAt L U (∅ : Finset (Config V)) M s ↔
      ∃ C, InStockRectangle L U C ∧ mass C = M ∧ (support C).card = s := by
  simp [SpectrumAt, avoids_empty]

theorem empty_demand_spectrum_or_shift (L U : Config V) (v : V) :
    spectrum L U (∅ : Finset (Config V)) =
      Finset.biUnion (Finset.Icc (L v) (U v)) fun c =>
        (spectrum (eraseStock v L) (eraseStock v U) (∅ : Finset (Config V))).image
          (shiftIndex c) := by
  rw [spectrum_cofactor_or_shift]; congr 1

theorem zero_demand_spectrum_empty (L U : Config V)
    (T : Finset (Config V)) (M s : ℕ) (hzero : (fun _ : V => 0) ∈ T) :
    SpectrumAt L U T M s ↔ False := by
  constructor
  · rintro ⟨C, _, hAvoid, _, _⟩; exact hAvoid (covered_zero hzero C)
  · exact False.elim

theorem zero_demand_finite_spectrum_empty (L U : Config V)
    (T : Finset (Config V)) (hzero : (fun _ : V => 0) ∈ T) :
    spectrum L U T = ∅ := by
  classical
  ext p
  constructor
  · intro hp
    exact False.elim ((zero_demand_spectrum_empty L U T p.1 p.2 hzero).mp
      ((mem_spectrum L U T p.1 p.2).mp hp))
  · intro hp; simp at hp

theorem empty_vertex_spectrum [IsEmpty V] (L U : Config V) (T : Finset (Config V)) :
    spectrum L U T = if (fun _ : V => 0) ∈ T then ∅ else {(0, 0)} := by
  classical
  by_cases hz : (fun _ : V => 0) ∈ T
  · simpa [hz] using zero_demand_finite_spectrum_empty L U T hz
  · have hT : T = ∅ := by
      by_contra hne
      obtain ⟨d, hd⟩ := (Finset.ne_empty_iff_nonempty.mp hne)
      have heq : d = (fun _ : V => 0) := by funext v; exact isEmptyElim v
      exact hz (heq ▸ hd)
    subst T
    ext p
    have hnot : (fun _ : V => 0) ∉ (∅ : Finset (Config V)) := by simp
    simp only [hnot, ↓reduceIte, Finset.mem_singleton]
    constructor
    · intro hp
      obtain ⟨C, _, _, hm, hs⟩ := (mem_spectrum L U ∅ p.1 p.2).mp hp
      have heq : C = (fun _ : V => 0) := by funext v; exact isEmptyElim v
      subst C
      have hm0 : mass (fun _ : V => 0) = 0 := by simp [mass]
      have hs0 : (support (fun _ : V => 0)).card = 0 := by simp [support]
      apply Prod.ext <;> omega
    · intro hp
      subst p
      let C : Config V := fun _ => 0
      have hb : InStockRectangle L U C := ⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩
      exact (mem_spectrum L U ∅ 0 0).mpr ⟨C, hb, avoids_empty C, by simp [mass], by simp [support]⟩

/-! ### Semantic bridge to `SimpleGraph` reachability -/

/-- An absent pair `(M, s) ∉ Σ([L, U], T)` certifies universal coverage by `T`. -/
theorem spectrumZero_iff_covered (L U : Config V) (T : Finset (Config V)) (M s : ℕ) :
    SpectrumZero L U T M s ↔
      ∀ C, InStockRectangle L U C → mass C = M → (support C).card = s → Covered T C := by
  unfold SpectrumZero SpectrumAt
  constructor
  · intro h C hbox hm hs; by_contra hnot; exact h ⟨C, hbox, hnot, hm, hs⟩
  · intro h ⟨C, hbox, hav, hm, hs⟩; exact hav (h C hbox hm hs)

/-- If every demand in `T` reaches root `r` in `G`, an absent pair certifies
that every stock in `[L, U]` with mass `M` and support size `s` reaches `r`. -/
theorem spectrumZero_portfolio_wins (G : SimpleGraph V) (r : V) (L U : Config V)
    (T : Finset (Config V)) (M s : ℕ)
    (portfolio : ∀ d ∈ T, Reachable G d r)
    (zero : SpectrumZero L U T M s)
    (C : Config V) (hbox : InStockRectangle L U C)
    (hm : mass C = M) (hs : (support C).card = s) :
    Reachable G C r := by
  obtain ⟨d, hd, hdom⟩ := (spectrumZero_iff_covered L U T M s).mp zero C hbox hm hs
  exact reachable_monotone G r (portfolio d hd) hdom

/-- Present-pair semantics: a pair `(M, s) ∈ Σ([L, U], W)` witnesses only a gap
in the chosen portfolio `W` and can still be reachable in `G` via a stronger
winning demand outside `W`. -/
theorem present_pair_can_still_win (G : SimpleGraph V) (r : V) (L U : Config V)
    (W : Finset (Config V)) (C d : Config V)
    (hbox : InStockRectangle L U C) (hav : Avoids W C)
    (hwin : Reachable G d r) (hdom : Dominates C d) :
    (mass C, (support C).card) ∈ spectrum L U W ∧ Reachable G C r :=
  ⟨(mem_spectrum L U W _ _).mpr ⟨C, hbox, hav, rfl, rfl⟩,
    reachable_monotone G r hwin hdom⟩

end PaperC2.Demands
