import PaperC2.Basic
import PaperC2.Orthants
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Pi

/-!
Exact mass slices of finite coordinate boxes `[L, U]` avoiding a finite
demand family `T`, including the intermediate-mass interval theorem.
-/
namespace PaperC2.Demands

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Coordinatewise inclusion in the finite stock rectangle `[L, U]`. -/
def InStockRectangle (L U C : Config V) : Prop := Dominates C L ∧ Dominates U C

/-- The rectangle `[L, U]` as a finite set of configurations. -/
noncomputable def stockRectangle (L U : Config V) : Finset (Config V) := by
  classical
  exact Fintype.piFinset fun v => Finset.Icc (L v) (U v)

theorem mem_stockRectangle (L U C : Config V) :
    C ∈ stockRectangle L U ↔ InStockRectangle L U C := by
  simp only [stockRectangle, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩, fun ⟨hl, hu⟩ v => ⟨hl v, hu v⟩⟩

/-- Stocks in `[L, U]` avoiding every demand in `T`. -/
noncomputable def rectangleAvoiders (L U : Config V) (T : Finset (Config V)) :
    Finset (Config V) := by
  classical
  exact (stockRectangle L U).filter (Avoids T)

theorem mem_rectangleAvoiders (L U : Config V) (T : Finset (Config V)) (C : Config V) :
    C ∈ rectangleAvoiders L U T ↔ InStockRectangle L U C ∧ Avoids T C := by
  simp [rectangleAvoiders, mem_stockRectangle]

theorem rectangleAvoiders_empty_demands (L U : Config V) :
    rectangleAvoiders L U (∅ : Finset (Config V)) = stockRectangle L U := by
  classical
  ext C; simp [rectangleAvoiders, Avoids, Covered]

theorem rectangleAvoiders_zero_demand (L U : Config V)
    (T : Finset (Config V)) (hzero : (fun _ : V => 0) ∈ T) :
    rectangleAvoiders L U T = ∅ := by
  classical
  apply Finset.subset_empty.mp
  intro C hC
  exact False.elim (((mem_rectangleAvoiders L U T C).mp hC).2 (covered_zero hzero C))

/-- Maximum avoider mass in `[L, U]`, with `⊥` recording zero avoiders. -/
noncomputable def rectangleAvoiderMassMax (L U : Config V)
    (T : Finset (Config V)) : WithBot ℕ :=
  ((rectangleAvoiders L U T).image mass).max

theorem rectangleAvoiderMassMax_eq_bot_iff (L U : Config V) (T : Finset (Config V)) :
    rectangleAvoiderMassMax L U T = ⊥ ↔ rectangleAvoiders L U T = ∅ := by
  change ((rectangleAvoiders L U T).image mass).max = ⊥ ↔ rectangleAvoiders L U T = ∅
  rw [Finset.max_eq_bot]; simp

theorem rectangleAvoider_maximum (L U : Config V) (T : Finset (Config V))
    (hne : (rectangleAvoiders L U T).Nonempty) :
    ∃ C ∈ rectangleAvoiders L U T,
      rectangleAvoiderMassMax L U T = (mass C : WithBot ℕ) ∧
      ∀ C' ∈ rectangleAvoiders L U T, mass C' ≤ mass C := by
  classical
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image (rectangleAvoiders L U T) mass hne
  have hEq : rectangleAvoiderMassMax L U T = (mass C : WithBot ℕ) := by
    apply le_antisymm
    · apply Finset.max_le
      intro n hn
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hn
      exact WithBot.coe_le_coe.mpr (hmax C' hC')
    · exact Finset.le_max (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
  exact ⟨C, hC, hEq, hmax⟩

/-- Any target mass between `mass L` and `mass C` (for `L ≤ C`) is attained
by an intermediate configuration `L ≤ C' ≤ C`. -/
theorem exists_intermediate_mass (L C : Config V) (M : ℕ)
    (hLC : Dominates C L) (hMassLower : mass L ≤ M) (hMassUpper : M ≤ mass C) :
    ∃ C' : Config V, Dominates C' L ∧ Dominates C C' ∧ mass C' = M := by
  classical
  have aux (s : Finset V) (lo hi : V → ℕ) (target : ℕ)
      (bounds : ∀ a ∈ s, lo a ≤ hi a)
      (hlo : (∑ a ∈ s, lo a) ≤ target)
      (hhi : target ≤ ∑ a ∈ s, hi a) :
      ∃ f : V → ℕ, (∀ a ∈ s, lo a ≤ f a ∧ f a ≤ hi a) ∧
        (∑ a ∈ s, f a) = target := by
    induction s using Finset.induction_on generalizing target with
    | empty =>
      refine ⟨lo, by intro a ha; simp at ha, ?_⟩
      simp only [Finset.sum_empty] at hlo hhi
      have ht : target = 0 := by omega
      simp [ht]
    | @insert a s ha ih =>
      have hlo' : lo a + (∑ x ∈ s, lo x) ≤ target := by
        simpa [Finset.sum_insert, ha] using hlo
      have hhi' : target ≤ hi a + (∑ x ∈ s, hi x) := by
        simpa [Finset.sum_insert, ha] using hhi
      have hab := bounds a (Finset.mem_insert_self a s)
      let x := min (hi a) (target - ∑ y ∈ s, lo y)
      have hlowRest : (∑ y ∈ s, lo y) ≤ target - x := by
        dsimp [x]
        have hx : min (hi a) (target - ∑ y ∈ s, lo y) ≤ target - ∑ y ∈ s, lo y :=
          min_le_right _ _
        omega
      have hhighRest : target - x ≤ ∑ y ∈ s, hi y := by
        by_cases hcap : hi a ≤ target - ∑ y ∈ s, lo y
        · dsimp [x]; rw [min_eq_left hcap]; omega
        · have hrest : target - ∑ y ∈ s, lo y ≤ hi a := le_of_not_ge hcap
          dsimp [x]; rw [min_eq_right hrest]
          have hsumBounds : (∑ y ∈ s, lo y) ≤ ∑ y ∈ s, hi y :=
            Finset.sum_le_sum fun y hy => bounds y (Finset.mem_insert_of_mem hy)
          have hsub : target - (target - ∑ y ∈ s, lo y) = ∑ y ∈ s, lo y := by omega
          rw [hsub]; exact hsumBounds
      obtain ⟨f, hf, hsum⟩ := ih (target - x)
        (fun y hy => bounds y (Finset.mem_insert_of_mem hy)) hlowRest hhighRest
      let g : V → ℕ := fun y => if y = a then x else f y
      refine ⟨g, ?_, ?_⟩
      · intro y hy
        by_cases hya : y = a
        · subst y
          simp only [g, ↓reduceIte]
          have hxL : lo a ≤ min (hi a) (target - ∑ y ∈ s, lo y) :=
            le_min_iff.2 ⟨hab, by omega⟩
          exact ⟨by simpa [x] using hxL, min_le_left _ _⟩
        · simp only [g, hya, ↓reduceIte]
          rcases Finset.mem_insert.mp hy with heq | hys
          · exact False.elim (hya heq)
          · exact hf y hys
      · calc
          (∑ y ∈ insert a s, g y) = g a + ∑ y ∈ s, g y := Finset.sum_insert ha
          _ = x + ∑ y ∈ s, f y := by
            simp only [g, ↓reduceIte]
            congr 1
            apply Finset.sum_congr rfl
            intro y hy
            have hne : y ≠ a := fun hya => ha (hya ▸ hy)
            simp [hne]
          _ = target := by rw [hsum]; dsimp [x]; omega
  obtain ⟨C', hC', hsum⟩ := aux Finset.univ L C M
    (fun v _ => hLC v) hMassLower hMassUpper
  exact ⟨C', fun v => (hC' v (Finset.mem_univ v)).1,
    fun v => (hC' v (Finset.mem_univ v)).2, hsum⟩

omit [Fintype V] [DecidableEq V] in
theorem avoids_of_stock_le {T : Finset (Config V)} {C C' : Config V}
    (hCC' : Dominates C C') (hAvoid : Avoids T C) : Avoids T C' :=
  fun hcovered => hAvoid (covered_mono_stock hCC' hcovered)

theorem rectangleAvoiders_mass_le_max (L U : Config V) (T : Finset (Config V))
    {C : Config V} (hC : C ∈ rectangleAvoiders L U T) :
    (mass C : WithBot ℕ) ≤ rectangleAvoiderMassMax L U T :=
  Finset.le_max (Finset.mem_image.mpr ⟨C, hC, rfl⟩)

theorem rectangleAvoiders_every_mass (L U : Config V) (T : Finset (Config V))
    (hne : (rectangleAvoiders L U T).Nonempty) (M : ℕ) (hLo : mass L ≤ M)
    (hM : (M : WithBot ℕ) ≤ rectangleAvoiderMassMax L U T) :
    ∃ C ∈ rectangleAvoiders L U T, mass C = M := by
  obtain ⟨C, hC, hmax, _⟩ := rectangleAvoider_maximum L U T hne
  have hrect := (mem_rectangleAvoiders L U T C).mp hC
  have hMassUpper : M ≤ mass C := by
    rw [hmax] at hM
    exact WithBot.coe_le_coe.mp hM
  obtain ⟨C', hLC', hCC', hmass⟩ :=
    exists_intermediate_mass L C M hrect.1.1 hLo hMassUpper
  have hAvoid := avoids_of_stock_le hCC' hrect.2
  have hCU' : Dominates U C' := dominates_trans hCC' hrect.1.2
  exact ⟨C', (mem_rectangleAvoiders L U T C').mpr ⟨⟨hLC', hCU'⟩, hAvoid⟩, hmass⟩

/-- Exact attainable mass set of avoiders is the contiguous interval
`[mass L, maxAvoiderMass]`. -/
theorem rectangleAvoiders_mass_interval (L U : Config V) (T : Finset (Config V))
    (hne : (rectangleAvoiders L U T).Nonempty) (M : ℕ) :
    (∃ C ∈ rectangleAvoiders L U T, mass C = M) ↔
      mass L ≤ M ∧ (M : WithBot ℕ) ≤ rectangleAvoiderMassMax L U T := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨mass_mono ((mem_rectangleAvoiders L U T C).mp hC).1.1,
      rectangleAvoiders_mass_le_max L U T hC⟩
  · rintro ⟨hLo, hMax⟩
    exact rectangleAvoiders_every_mass L U T hne M hLo hMax

/-- Exact mass-`M` slice coverage predicate on `[L, U]`. -/
def MassSliceCovered (L U : Config V) (T : Finset (Config V)) (M : ℕ) : Prop :=
  ∀ C, InStockRectangle L U C → mass C = M → Covered T C

theorem massSlice_covered_iff (L U : Config V) (T : Finset (Config V)) (M : ℕ) :
    MassSliceCovered L U T M ↔
      M < mass L ∨ mass U < M ∨ rectangleAvoiderMassMax L U T < (M : WithBot ℕ) := by
  constructor
  · intro hcovered
    by_cases hlo : M < mass L
    · exact Or.inl hlo
    · by_cases hhi : mass U < M
      · exact Or.inr (Or.inl hhi)
      · right; right
        by_contra hnot
        have hMlo : mass L ≤ M := Nat.le_of_not_gt hlo
        have hB : (rectangleAvoiders L U T).Nonempty := by
          by_contra hempty
          have hbot := (rectangleAvoiderMassMax_eq_bot_iff L U T).2
            (Finset.not_nonempty_iff_eq_empty.mp hempty)
          rw [hbot] at hnot
          exact hnot (WithBot.bot_lt_coe M)
        obtain ⟨C, hC, hmass⟩ :=
          rectangleAvoiders_every_mass L U T hB M hMlo (le_of_not_gt hnot)
        have hrect := (mem_rectangleAvoiders L U T C).mp hC
        exact hrect.2 (hcovered C hrect.1 hmass)
  · rintro (hlo | hhi | hmax) C hrect hmass
    · have := mass_mono hrect.1; omega
    · have := mass_mono hrect.2; omega
    · by_contra hAvoid
      have hmem : C ∈ rectangleAvoiders L U T :=
        (mem_rectangleAvoiders L U T C).mpr ⟨hrect, hAvoid⟩
      have hle := rectangleAvoiders_mass_le_max L U T hmem
      rw [hmass] at hle
      exact (not_lt_of_ge hle) hmax

end PaperC2.Demands
