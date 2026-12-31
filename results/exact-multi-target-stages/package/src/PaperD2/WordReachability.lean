import PaperD2.Allocation
import Mathlib.Combinatorics.SimpleGraph.Prod

/-! Exact equivalence between stage-by-stage residual integer allocations and
arbitrary interleaved legal moves inside each orientation block for every fixed
finite word of coordinate directions on `G.boxProd H`, including the empty word. -/

namespace PaperD2

universe u v
variable {A : Type u} {B : Type v}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- First-coordinate fibre slice `b ↦ C (i, b)`. -/
def firstFibreConfig (C : Config (A × B)) (i : A) : Config B := fun b => C (i, b)

/-- Second-coordinate fibre slice `a ↦ C (a, j)`. -/
def secondFibreConfig (C : Config (A × B)) (j : B) : Config A := fun a => C (a, j)

def flattenFirstFibre (rows : A → Config B) : Config (A × B) := fun p => rows p.1 p.2
def flattenSecondFibre (cols : B → Config A) : Config (A × B) := fun p => cols p.2 p.1

theorem firstFibreConfig_eq_flatten (C : Config (A × B)) :
    flattenFirstFibre (firstFibreConfig C) = C := by funext p; rfl

theorem secondFibreConfig_eq_flatten (C : Config (A × B)) :
    flattenSecondFibre (secondFibreConfig C) = C := by funext p; rfl

/-- Residual stock retained pointwise after reserving `R` out of `C`. -/
def residualStock (C R : Config (A × B)) : Config (A × B) := fun p => C p - R p

/-- One independent-fibre first-coordinate (row/`H`) stage. -/
def FirstFibreStage (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) : Prop :=
  ∃ outputs : A → Config B,
    (∀ i, Steps H (firstFibreConfig C i) (outputs i)) ∧
      ConfigLe D (flattenFirstFibre outputs)

/-- One independent-fibre second-coordinate (column/`G`) stage. -/
def SecondFibreStage (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) : Prop :=
  ∃ outputs : B → Config A,
    (∀ j, Steps G (secondFibreConfig C j) (outputs j)) ∧
      ConfigLe D (flattenSecondFibre outputs)

/-- Residual integer allocation for one first-coordinate (`H`) stage. -/
def FirstStageAllocation (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) : Prop :=
  ∃ resources outputs : A → Config B,
    (∀ i, HasMinimalDemandPacking H (resources i) (outputs i) ∧
      ConfigLe (resources i) (firstFibreConfig C i)) ∧
    ConfigLe D (configAdd (residualStock C (flattenFirstFibre resources))
      (flattenFirstFibre outputs))

/-- Residual integer allocation for one second-coordinate (`G`) stage. -/
def SecondStageAllocation (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) : Prop :=
  ∃ resources outputs : B → Config A,
    (∀ j, HasMinimalDemandPacking G (resources j) (outputs j) ∧
      ConfigLe (resources j) (secondFibreConfig C j)) ∧
    ConfigLe D (configAdd (residualStock C (flattenSecondFibre resources))
      (flattenSecondFibre outputs))

theorem firstFibreStage_iff_allocation (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) :
    FirstFibreStage G H C D ↔ FirstStageAllocation G H C D := by
  classical
  constructor
  · rintro ⟨outputs, hsteps, hD⟩
    let schedules : A → List (MinimalTargetSchedule H) := fun i =>
      Classical.choose ((multioutput_allocation_iff H
        (firstFibreConfig C i) (outputs i)).mp ⟨outputs i, hsteps i, configLe_refl _⟩)
    have hschedules (i : A) := Classical.choose_spec
      ((multioutput_allocation_iff H (firstFibreConfig C i) (outputs i)).mp
        ⟨outputs i, hsteps i, configLe_refl _⟩)
    refine ⟨fun i => scheduleResource H (schedules i),
      fun i => scheduleOutput H (schedules i), ?_, ?_⟩
    · intro i
      exact ⟨⟨schedules i, configLe_refl _, configLe_refl _⟩, (hschedules i).1⟩
    · intro p
      have hres : scheduleResource H (schedules p.1) p.2 ≤ C p := by
        simpa [firstFibreConfig] using (hschedules p.1).1 p.2
      have hout : outputs p.1 p.2 ≤ scheduleOutput H (schedules p.1) p.2 := (hschedules p.1).2 p.2
      have hp : D p ≤ outputs p.1 p.2 := hD p
      change D p ≤ C p - scheduleResource H (schedules p.1) p.2 +
        scheduleOutput H (schedules p.1) p.2
      omega
  · rintro ⟨resources, outputs, halloc, hD⟩
    let packedFinishes : A → Config B := fun i =>
      Classical.choose (allocation_sufficiency H (resources i) (outputs i) (halloc i).1)
    have hfinish (i : A) := Classical.choose_spec
      (allocation_sufficiency H (resources i) (outputs i) (halloc i).1)
    let rowReserve : A → Config B := fun i b => firstFibreConfig C i b - resources i b
    let finishes : A → Config B := fun i => configAdd (rowReserve i) (packedFinishes i)
    have hsteps : ∀ i, Steps H (firstFibreConfig C i) (finishes i) := by
      intro i
      have hrun := steps_add_reserve_left H (rowReserve i) (resources i)
        (packedFinishes i) (hfinish i).1
      have hstart : configAdd (rowReserve i) (resources i) = firstFibreConfig C i := by
        funext b; simp [rowReserve, configAdd]; exact Nat.sub_add_cancel ((halloc i).2 b)
      rw [hstart] at hrun; exact hrun
    refine ⟨finishes, hsteps, ?_⟩
    intro p
    have hp := hD p
    have hout : outputs p.1 p.2 ≤ packedFinishes p.1 p.2 := (hfinish p.1).2 p.2
    change D p ≤ firstFibreConfig C p.1 p.2 - resources p.1 p.2 + outputs p.1 p.2 at hp
    change D p ≤ firstFibreConfig C p.1 p.2 - resources p.1 p.2 + packedFinishes p.1 p.2
    omega

theorem secondFibreStage_iff_allocation (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) :
    SecondFibreStage G H C D ↔ SecondStageAllocation G H C D := by
  classical
  constructor
  · rintro ⟨outputs, hsteps, hD⟩
    let schedules : B → List (MinimalTargetSchedule G) := fun j =>
      Classical.choose ((multioutput_allocation_iff G
        (secondFibreConfig C j) (outputs j)).mp ⟨outputs j, hsteps j, configLe_refl _⟩)
    have hschedules (j : B) := Classical.choose_spec
      ((multioutput_allocation_iff G (secondFibreConfig C j) (outputs j)).mp
        ⟨outputs j, hsteps j, configLe_refl _⟩)
    refine ⟨fun j => scheduleResource G (schedules j),
      fun j => scheduleOutput G (schedules j), ?_, ?_⟩
    · intro j
      exact ⟨⟨schedules j, configLe_refl _, configLe_refl _⟩, (hschedules j).1⟩
    · intro p
      have hres : scheduleResource G (schedules p.2) p.1 ≤ C p := by
        simpa [secondFibreConfig] using (hschedules p.2).1 p.1
      have hout : outputs p.2 p.1 ≤ scheduleOutput G (schedules p.2) p.1 := (hschedules p.2).2 p.1
      have hp : D p ≤ outputs p.2 p.1 := hD p
      change D p ≤ C p - scheduleResource G (schedules p.2) p.1 +
        scheduleOutput G (schedules p.2) p.1
      omega
  · rintro ⟨resources, outputs, halloc, hD⟩
    let packedFinishes : B → Config A := fun j =>
      Classical.choose (allocation_sufficiency G (resources j) (outputs j) (halloc j).1)
    have hfinish (j : B) := Classical.choose_spec
      (allocation_sufficiency G (resources j) (outputs j) (halloc j).1)
    let colReserve : B → Config A := fun j a => secondFibreConfig C j a - resources j a
    let finishes : B → Config A := fun j => configAdd (colReserve j) (packedFinishes j)
    have hsteps : ∀ j, Steps G (secondFibreConfig C j) (finishes j) := by
      intro j
      have hrun := steps_add_reserve_left G (colReserve j) (resources j)
        (packedFinishes j) (hfinish j).1
      have hstart : configAdd (colReserve j) (resources j) = secondFibreConfig C j := by
        funext a; simp [colReserve, configAdd]; exact Nat.sub_add_cancel ((halloc j).2 a)
      rw [hstart] at hrun; exact hrun
    refine ⟨finishes, hsteps, ?_⟩
    intro p
    have hp := hD p
    have hout : outputs p.2 p.1 ≤ packedFinishes p.2 p.1 := (hfinish p.2).2 p.1
    change D p ≤ secondFibreConfig C p.2 p.1 - resources p.2 p.1 + outputs p.2 p.1 at hp
    change D p ≤ secondFibreConfig C p.2 p.1 - resources p.2 p.1 + packedFinishes p.2 p.1
    omega

/-- Coordinate direction symbol for a stage word on `G.boxProd H`. -/
inductive FibreOrientation where
  | first
  | second
  deriving DecidableEq, Repr

/-- Stage-by-stage residual integer allocation chain for a finite orientation word. -/
inductive ProductWordAllocation (G : SimpleGraph A) (H : SimpleGraph B) :
    List FibreOrientation → Config (A × B) → Config (A × B) → Prop where
  | nil (C : Config (A × B)) : ProductWordAllocation G H [] C C
  | first {word : List FibreOrientation} {C M D : Config (A × B)}
      (stage : FirstStageAllocation G H C M)
      (rest : ProductWordAllocation G H word M D) :
      ProductWordAllocation G H (.first :: word) C D
  | second {word : List FibreOrientation} {C M D : Config (A × B)}
      (stage : SecondStageAllocation G H C M)
      (rest : ProductWordAllocation G H word M D) :
      ProductWordAllocation G H (.second :: word) C D

/-- One physical product move along the first-coordinate fibre (fixing `i`, moving in `H`). -/
inductive FirstProductMove (G : SimpleGraph A) (H : SimpleGraph B) :
    Config (A × B) → Config (A × B) → Prop where
  | move {C D} (i : A) (b b' : B) (adj : H.Adj b b')
      (stock : 2 ≤ C (i, b)) (source : D (i, b) = C (i, b) - 2)
      (target : D (i, b') = C (i, b') + 1)
      (other : ∀ w, w ≠ (i, b) → w ≠ (i, b') → D w = C w) :
      FirstProductMove G H C D

/-- One physical product move along the second-coordinate fibre (fixing `j`, moving in `G`). -/
inductive SecondProductMove (G : SimpleGraph A) (H : SimpleGraph B) :
    Config (A × B) → Config (A × B) → Prop where
  | move {C D} (j : B) (a a' : A) (adj : G.Adj a a')
      (stock : 2 ≤ C (a, j)) (source : D (a, j) = C (a, j) - 2)
      (target : D (a', j) = C (a', j) + 1)
      (other : ∀ w, w ≠ (a, j) → w ≠ (a', j) → D w = C w) :
      SecondProductMove G H C D

/-- Arbitrary cross-fibre interleaving of legal first-orientation moves. -/
inductive FirstInterleavedSteps (G : SimpleGraph A) (H : SimpleGraph B) :
    Config (A × B) → Config (A × B) → Prop where
  | refl (C) : FirstInterleavedSteps G H C C
  | step {C D E} : FirstProductMove G H C D →
      FirstInterleavedSteps G H D E → FirstInterleavedSteps G H C E

/-- Arbitrary cross-fibre interleaving of legal second-orientation moves. -/
inductive SecondInterleavedSteps (G : SimpleGraph A) (H : SimpleGraph B) :
    Config (A × B) → Config (A × B) → Prop where
  | refl (C) : SecondInterleavedSteps G H C C
  | step {C D E} : SecondProductMove G H C D →
      SecondInterleavedSteps G H D E → SecondInterleavedSteps G H C E

theorem FirstInterleavedSteps.trans (G : SimpleGraph A) (H : SimpleGraph B)
    {C D E} (h₁ : FirstInterleavedSteps G H C D)
    (h₂ : FirstInterleavedSteps G H D E) : FirstInterleavedSteps G H C E := by
  induction h₁ with
  | refl => exact h₂
  | step hm _ ih => exact FirstInterleavedSteps.step hm (ih h₂)

theorem SecondInterleavedSteps.trans (G : SimpleGraph A) (H : SimpleGraph B)
    {C D E} (h₁ : SecondInterleavedSteps G H C D)
    (h₂ : SecondInterleavedSteps G H D E) : SecondInterleavedSteps G H C E := by
  induction h₁ with
  | refl => exact h₂
  | step hm _ ih => exact SecondInterleavedSteps.step hm (ih h₂)

theorem firstProductMove_legal (G : SimpleGraph A) (H : SimpleGraph B)
    {C D} (h : FirstProductMove G H C D) : PebblingStep (G.boxProd H) C D := by
  cases h with
  | move i b b' adj stock source target other =>
      exact PebblingStep.move (i, b) (i, b') C D (Or.inr ⟨adj, rfl⟩) stock source target other

theorem secondProductMove_legal (G : SimpleGraph A) (H : SimpleGraph B)
    {C D} (h : SecondProductMove G H C D) : PebblingStep (G.boxProd H) C D := by
  cases h with
  | move j a a' adj stock source target other =>
      exact PebblingStep.move (a, j) (a', j) C D (Or.inl ⟨adj, rfl⟩) stock source target other

theorem firstInterleavedSteps_forget (G : SimpleGraph A) (H : SimpleGraph B)
    {C D} (h : FirstInterleavedSteps G H C D) : Steps (G.boxProd H) C D := by
  induction h with
  | refl C => exact Steps.refl C
  | step hm _ ih => exact Steps.step (firstProductMove_legal G H hm) ih

theorem secondInterleavedSteps_forget (G : SimpleGraph A) (H : SimpleGraph B)
    {C D} (h : SecondInterleavedSteps G H C D) : Steps (G.boxProd H) C D := by
  induction h with
  | refl C => exact Steps.refl C
  | step hm _ ih => exact Steps.step (secondProductMove_legal G H hm) ih

private theorem firstProductMove_project (G : SimpleGraph A) (H : SimpleGraph B)
    {C D : Config (A × B)} (h : FirstProductMove G H C D) (i : A) :
    Steps H (firstFibreConfig C i) (firstFibreConfig D i) := by
  cases h with
  | move r b b' hadj stock source target other =>
      by_cases hir : i = r
      · subst i
        refine Steps.single (PebblingStep.move b b' _ _ hadj stock source target ?_)
        intro x hxb hxb'
        exact other (r, x) (fun he => hxb (congrArg Prod.snd he))
          (fun he => hxb' (congrArg Prod.snd he))
      · have heq : firstFibreConfig C i = firstFibreConfig D i := by
          funext b0
          exact (other (i, b0) (fun he => hir (congrArg Prod.fst he))
            (fun he => hir (congrArg Prod.fst he))).symm
        exact heq ▸ Steps.refl _

private theorem secondProductMove_project (G : SimpleGraph A) (H : SimpleGraph B)
    {C D : Config (A × B)} (h : SecondProductMove G H C D) (j : B) :
    Steps G (secondFibreConfig C j) (secondFibreConfig D j) := by
  cases h with
  | move r a a' hadj stock source target other =>
      by_cases hjr : j = r
      · subst j
        refine Steps.single (PebblingStep.move a a' _ _ hadj stock source target ?_)
        intro x hxa hxa'
        exact other (x, r) (fun he => hxa (congrArg Prod.fst he))
          (fun he => hxa' (congrArg Prod.fst he))
      · have heq : secondFibreConfig C j = secondFibreConfig D j := by
          funext a0
          exact (other (a0, j) (fun he => hjr (congrArg Prod.snd he))
            (fun he => hjr (congrArg Prod.snd he))).symm
        exact heq ▸ Steps.refl _

private theorem firstFibre_update_interleaved (G : SimpleGraph A) (H : SimpleGraph B)
    (f : A → Config B) (i : A) {x y : Config B} (hfi : f i = x) (hxy : Steps H x y) :
    FirstInterleavedSteps G H (flattenFirstFibre f)
      (flattenFirstFibre (Function.update f i y)) := by
  induction hxy generalizing f with
  | refl x =>
      have heq : Function.update f i x = f := by
        funext a; by_cases ha : a = i
        · subst a; simp [Function.update, hfi]
        · simp [Function.update, ha]
      simpa [heq] using (FirstInterleavedSteps.refl (flattenFirstFibre f))
  | @step x y _ hmove _ ih =>
      cases hmove with
      | move b b' _ _ adj stock source target other =>
        let f' := Function.update f i y
        have hm : FirstProductMove G H (flattenFirstFibre f) (flattenFirstFibre f') := by
          refine FirstProductMove.move i b b' adj ?_ ?_ ?_ ?_
          · simpa [flattenFirstFibre, hfi] using stock
          · simpa [flattenFirstFibre, f', hfi] using source
          · simpa [flattenFirstFibre, f', hfi] using target
          · intro p hp hp'
            rcases p with ⟨a, q⟩
            by_cases ha : a = i
            · subst a
              change (Function.update f i y) i q = f i q
              simp [Function.update, hfi]
              exact other q (fun h => hp (Prod.ext rfl h)) (fun h => hp' (Prod.ext rfl h))
            · simp [flattenFirstFibre, f', Function.update, ha]
        simpa [f', Function.update] using FirstInterleavedSteps.step hm (ih f' (by simp [f']))

private theorem secondFibre_update_interleaved (G : SimpleGraph A) (H : SimpleGraph B)
    (f : B → Config A) (j : B) {x y : Config A} (hfj : f j = x) (hxy : Steps G x y) :
    SecondInterleavedSteps G H (flattenSecondFibre f)
      (flattenSecondFibre (Function.update f j y)) := by
  induction hxy generalizing f with
  | refl x =>
      have heq : Function.update f j x = f := by
        funext b; by_cases hb : b = j
        · subst b; simp [Function.update, hfj]
        · simp [Function.update, hb]
      simpa [heq] using (SecondInterleavedSteps.refl (flattenSecondFibre f))
  | @step x y _ hmove _ ih =>
      cases hmove with
      | move a a' _ _ adj stock source target other =>
        let f' := Function.update f j y
        have hm : SecondProductMove G H (flattenSecondFibre f) (flattenSecondFibre f') := by
          refine SecondProductMove.move j a a' adj ?_ ?_ ?_ ?_
          · simpa [flattenSecondFibre, hfj] using stock
          · simpa [flattenSecondFibre, f', hfj] using source
          · simpa [flattenSecondFibre, f', hfj] using target
          · intro p hp hp'
            rcases p with ⟨q, b⟩
            by_cases hb : b = j
            · subst b
              change (Function.update f j y) j q = f j q
              simp [Function.update, hfj]
              exact other q (fun h => hp (Prod.ext h rfl)) (fun h => hp' (Prod.ext h rfl))
            · simp [flattenSecondFibre, f', Function.update, hb]
        simpa [f', Function.update] using SecondInterleavedSteps.step hm (ih f' (by simp [f']))

private theorem firstList_interleaved (G : SimpleGraph A) (H : SimpleGraph B)
    (is : List A) (hnodup : is.Nodup) (f g : A → Config B)
    (hall : ∀ i ∈ is, Steps H (f i) (g i)) (hout : ∀ i ∉ is, f i = g i) :
    FirstInterleavedSteps G H (flattenFirstFibre f) (flattenFirstFibre g) := by
  induction is generalizing f with
  | nil =>
      have hfg : f = g := funext fun i => hout i (by simp)
      subst g; exact FirstInterleavedSteps.refl _
  | cons i rest ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hnotTail, htail⟩
      have hstep := firstFibre_update_interleaved G H f i rfl (hall i (List.Mem.head rest))
      have hrest := ih htail (Function.update f i (g i))
        (fun j hj => by
          have hji : j ≠ i := fun h => hnotTail (h ▸ hj)
          simpa [Function.update_of_ne hji] using hall j (List.Mem.tail i hj))
        (fun j hj => by
          by_cases hji : j = i
          · subst j; simp [Function.update]
          · simpa [Function.update_of_ne hji] using hout j (by simp [hji, hj]))
      exact FirstInterleavedSteps.trans G H hstep hrest

private theorem secondList_interleaved (G : SimpleGraph A) (H : SimpleGraph B)
    (js : List B) (hnodup : js.Nodup) (f g : B → Config A)
    (hall : ∀ j ∈ js, Steps G (f j) (g j)) (hout : ∀ j ∉ js, f j = g j) :
    SecondInterleavedSteps G H (flattenSecondFibre f) (flattenSecondFibre g) := by
  induction js generalizing f with
  | nil =>
      have hfg : f = g := funext fun j => hout j (by simp)
      subst g; exact SecondInterleavedSteps.refl _
  | cons j rest ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hnotTail, htail⟩
      have hstep := secondFibre_update_interleaved G H f j rfl (hall j (List.Mem.head rest))
      have hrest := ih htail (Function.update f j (g j))
        (fun k hk => by
          have hkj : k ≠ j := fun h => hnotTail (h ▸ hk)
          simpa [Function.update_of_ne hkj] using hall k (List.Mem.tail j hk))
        (fun k hk => by
          by_cases hkj : k = j
          · subst k; simp [Function.update]
          · simpa [Function.update_of_ne hkj] using hout k (by simp [hkj, hk]))
      exact SecondInterleavedSteps.trans G H hstep hrest

/-- Arbitrary cross-row interleavings are equivalent to independent per-row traces. -/
theorem firstInterleaving_iff_fibre_traces (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) :
    FirstInterleavedSteps G H C D ↔
      ∀ i, Steps H (firstFibreConfig C i) (firstFibreConfig D i) := by
  constructor
  · intro h i
    induction h with
    | refl => exact Steps.refl _
    | step hm _ ih => exact Steps.trans (firstProductMove_project G H hm i) ih
  · intro h
    simpa [firstFibreConfig_eq_flatten] using firstList_interleaved G H Finset.univ.toList
      (Finset.nodup_toList Finset.univ) (firstFibreConfig C) (firstFibreConfig D)
      (fun i _ => h i) (fun i hi => False.elim (hi (by simp)))

/-- Arbitrary cross-column interleavings are equivalent to independent per-column traces. -/
theorem secondInterleaving_iff_fibre_traces (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) :
    SecondInterleavedSteps G H C D ↔
      ∀ j, Steps G (secondFibreConfig C j) (secondFibreConfig D j) := by
  constructor
  · intro h j
    induction h with
    | refl => exact Steps.refl _
    | step hm _ ih => exact Steps.trans (secondProductMove_project G H hm j) ih
  · intro h
    simpa [secondFibreConfig_eq_flatten] using secondList_interleaved G H Finset.univ.toList
      (Finset.nodup_toList Finset.univ) (secondFibreConfig C) (secondFibreConfig D)
      (fun j _ => h j) (fun j hj => False.elim (hj (by simp)))

private theorem firstProductMove_monotone (G : SimpleGraph A) (H : SimpleGraph B)
    {C D C₀ : Config (A × B)} (h : FirstProductMove G H C D) (hle : ConfigLe C C₀) :
    ∃ E, FirstProductMove G H C₀ E ∧ ConfigLe D E := by
  cases h with
  | move i b b' adj stock source target other =>
      let E := stepUpdate C₀ (i, b) (i, b')
      have hne : (i, b) ≠ (i, b') := fun he => H.ne_of_adj adj (congrArg Prod.snd he)
      have hEs : E (i, b) = C₀ (i, b) - 2 := by simp [E, stepUpdate]
      have hEt : E (i, b') = C₀ (i, b') + 1 := by simp [E, stepUpdate, hne, hne.symm]
      have hEo (w : A × B) (hs : w ≠ (i, b)) (ht : w ≠ (i, b')) : E w = C₀ w := by
        simp [E, stepUpdate, hs, ht]
      refine ⟨E, FirstProductMove.move i b b' adj (le_trans stock (hle (i, b))) hEs hEt hEo, ?_⟩
      intro w
      by_cases hs : w = (i, b)
      · subst w; rw [source, hEs]; exact Nat.sub_le_sub_right (hle (i, b)) 2
      · by_cases ht : w = (i, b')
        · subst w; rw [target, hEt]; exact Nat.add_le_add_right (hle (i, b')) 1
        · rw [other w hs ht, hEo w hs ht]; exact hle w

private theorem secondProductMove_monotone (G : SimpleGraph A) (H : SimpleGraph B)
    {C D C₀ : Config (A × B)} (h : SecondProductMove G H C D) (hle : ConfigLe C C₀) :
    ∃ E, SecondProductMove G H C₀ E ∧ ConfigLe D E := by
  cases h with
  | move j a a' adj stock source target other =>
      let E := stepUpdate C₀ (a, j) (a', j)
      have hne : (a, j) ≠ (a', j) := fun he => G.ne_of_adj adj (congrArg Prod.fst he)
      have hEs : E (a, j) = C₀ (a, j) - 2 := by simp [E, stepUpdate]
      have hEt : E (a', j) = C₀ (a', j) + 1 := by simp [E, stepUpdate, hne, hne.symm]
      have hEo (w : A × B) (hs : w ≠ (a, j)) (ht : w ≠ (a', j)) : E w = C₀ w := by
        simp [E, stepUpdate, hs, ht]
      refine ⟨E, SecondProductMove.move j a a' adj (le_trans stock (hle (a, j))) hEs hEt hEo, ?_⟩
      intro w
      by_cases hs : w = (a, j)
      · subst w; rw [source, hEs]; exact Nat.sub_le_sub_right (hle (a, j)) 2
      · by_cases ht : w = (a', j)
        · subst w; rw [target, hEt]; exact Nat.add_le_add_right (hle (a', j)) 1
        · rw [other w hs ht, hEo w hs ht]; exact hle w

theorem firstInterleaved_monotone (G : SimpleGraph A) (H : SimpleGraph B)
    {C D C₀ : Config (A × B)} (h : FirstInterleavedSteps G H C D) (hle : ConfigLe C C₀) :
    ∃ E, FirstInterleavedSteps G H C₀ E ∧ ConfigLe D E := by
  induction h generalizing C₀ with
  | refl => exact ⟨C₀, FirstInterleavedSteps.refl C₀, hle⟩
  | step hm _ ih =>
      obtain ⟨D₀, hm₀, hD⟩ := firstProductMove_monotone G H hm hle
      obtain ⟨E₀, hrest, hE⟩ := ih hD
      exact ⟨E₀, FirstInterleavedSteps.step hm₀ hrest, hE⟩

theorem secondInterleaved_monotone (G : SimpleGraph A) (H : SimpleGraph B)
    {C D C₀ : Config (A × B)} (h : SecondInterleavedSteps G H C D) (hle : ConfigLe C C₀) :
    ∃ E, SecondInterleavedSteps G H C₀ E ∧ ConfigLe D E := by
  induction h generalizing C₀ with
  | refl => exact ⟨C₀, SecondInterleavedSteps.refl C₀, hle⟩
  | step hm _ ih =>
      obtain ⟨D₀, hm₀, hD⟩ := secondProductMove_monotone G H hm hle
      obtain ⟨E₀, hrest, hE⟩ := ih hD
      exact ⟨E₀, SecondInterleavedSteps.step hm₀ hrest, hE⟩

/-- First-orientation block with slack domination at the stage boundary. -/
def FirstInterleavedStage (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) : Prop :=
  ∃ E, FirstInterleavedSteps G H C E ∧ ConfigLe D E

/-- Second-orientation block with slack domination at the stage boundary. -/
def SecondInterleavedStage (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) : Prop :=
  ∃ E, SecondInterleavedSteps G H C E ∧ ConfigLe D E

theorem firstInterleavedStage_iff_allocation (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) :
    FirstInterleavedStage G H C D ↔ FirstStageAllocation G H C D := by
  constructor
  · rintro ⟨E, hsteps, hD⟩
    exact (firstFibreStage_iff_allocation G H C D).mp
      ⟨fun i => firstFibreConfig E i,
        (firstInterleaving_iff_fibre_traces G H C E).mp hsteps,
        by simpa [firstFibreConfig_eq_flatten] using hD⟩
  · intro halloc
    rcases (firstFibreStage_iff_allocation G H C D).mpr halloc with ⟨outputs, hlocal, hD⟩
    exact ⟨flattenFirstFibre outputs,
      (firstInterleaving_iff_fibre_traces G H C (flattenFirstFibre outputs)).mpr hlocal, hD⟩

theorem secondInterleavedStage_iff_allocation (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) :
    SecondInterleavedStage G H C D ↔ SecondStageAllocation G H C D := by
  constructor
  · rintro ⟨E, hsteps, hD⟩
    exact (secondFibreStage_iff_allocation G H C D).mp
      ⟨fun j => secondFibreConfig E j,
        (secondInterleaving_iff_fibre_traces G H C E).mp hsteps,
        by simpa [secondFibreConfig_eq_flatten] using hD⟩
  · intro halloc
    rcases (secondFibreStage_iff_allocation G H C D).mpr halloc with ⟨outputs, hlocal, hD⟩
    exact ⟨flattenSecondFibre outputs,
      (secondInterleaving_iff_fibre_traces G H C (flattenSecondFibre outputs)).mpr hlocal, hD⟩

/-- Bounded interleaved stage-word relation with endpoint domination at each block. -/
inductive InterleavedWordActual (G : SimpleGraph A) (H : SimpleGraph B) :
    List FibreOrientation → Config (A × B) → Config (A × B) → Prop where
  | nil (C : Config (A × B)) : InterleavedWordActual G H [] C C
  | first {word : List FibreOrientation} {C M D : Config (A × B)}
      (stage : FirstInterleavedStage G H C M)
      (rest : InterleavedWordActual G H word M D) :
      InterleavedWordActual G H (.first :: word) C D
  | second {word : List FibreOrientation} {C M D : Config (A × B)}
      (stage : SecondInterleavedStage G H C M)
      (rest : InterleavedWordActual G H word M D) :
      InterleavedWordActual G H (.second :: word) C D

/-- Orientation-labelled physical product trace allowing arbitrary cross-fibre interleaving
inside every block prescribed by `word`. -/
inductive InterleavedWordTrace (G : SimpleGraph A) (H : SimpleGraph B) :
    List FibreOrientation → Config (A × B) → Config (A × B) → Prop where
  | nil (C : Config (A × B)) : InterleavedWordTrace G H [] C C
  | first {word : List FibreOrientation} {C M D : Config (A × B)}
      (stage : FirstInterleavedSteps G H C M)
      (rest : InterleavedWordTrace G H word M D) :
      InterleavedWordTrace G H (.first :: word) C D
  | second {word : List FibreOrientation} {C M D : Config (A × B)}
      (stage : SecondInterleavedSteps G H C M)
      (rest : InterleavedWordTrace G H word M D) :
      InterleavedWordTrace G H (.second :: word) C D

theorem interleavedWordTrace_monotone (G : SimpleGraph A) (H : SimpleGraph B)
    {word : List FibreOrientation} {C D C₀ : Config (A × B)}
    (h : InterleavedWordTrace G H word C D) (hle : ConfigLe C C₀) :
    ∃ D₀, InterleavedWordTrace G H word C₀ D₀ ∧ ConfigLe D D₀ := by
  induction h generalizing C₀ with
  | nil => exact ⟨C₀, InterleavedWordTrace.nil C₀, hle⟩
  | first hstage _ ih =>
      obtain ⟨M₀, hstage₀, hM⟩ := firstInterleaved_monotone G H hstage hle
      obtain ⟨D₀, hrest₀, hD⟩ := ih hM
      exact ⟨D₀, InterleavedWordTrace.first hstage₀ hrest₀, hD⟩
  | second hstage _ ih =>
      obtain ⟨M₀, hstage₀, hM⟩ := secondInterleaved_monotone G H hstage hle
      obtain ⟨D₀, hrest₀, hD⟩ := ih hM
      exact ⟨D₀, InterleavedWordTrace.second hstage₀ hrest₀, hD⟩

theorem interleavedWordActual_iff_allocation (G : SimpleGraph A) (H : SimpleGraph B)
    (word : List FibreOrientation) (C D : Config (A × B)) :
    InterleavedWordActual G H word C D ↔ ProductWordAllocation G H word C D := by
  induction word generalizing C D with
  | nil =>
      constructor
      · intro h; cases h; exact ProductWordAllocation.nil C
      · intro h; cases h; exact InterleavedWordActual.nil C
  | cons orient word ih =>
      cases orient with
      | first =>
          constructor
          · intro h; cases h with
            | first hstage hrest =>
                exact ProductWordAllocation.first
                  ((firstInterleavedStage_iff_allocation G H C _).mp hstage)
                  ((ih _ _).mp hrest)
          · intro h; cases h with
            | first hstage hrest =>
                exact InterleavedWordActual.first
                  ((firstInterleavedStage_iff_allocation G H C _).mpr hstage)
                  ((ih _ _).mpr hrest)
      | second =>
          constructor
          · intro h; cases h with
            | second hstage hrest =>
                exact ProductWordAllocation.second
                  ((secondInterleavedStage_iff_allocation G H C _).mp hstage)
                  ((ih _ _).mp hrest)
          · intro h; cases h with
            | second hstage hrest =>
                exact InterleavedWordActual.second
                  ((secondInterleavedStage_iff_allocation G H C _).mpr hstage)
                  ((ih _ _).mpr hrest)

theorem interleavedWordActual_realizes (G : SimpleGraph A) (H : SimpleGraph B)
    {word : List FibreOrientation} {C D : Config (A × B)}
    (h : InterleavedWordActual G H word C D) :
    ∃ E, InterleavedWordTrace G H word C E ∧ ConfigLe D E := by
  induction h with
  | nil C => exact ⟨C, InterleavedWordTrace.nil C, configLe_refl C⟩
  | first stage _ ih =>
      obtain ⟨E, hstage, hM⟩ := stage
      obtain ⟨F, hrest, hD⟩ := ih
      obtain ⟨F₀, hrest₀, hF⟩ := interleavedWordTrace_monotone G H hrest hM
      exact ⟨F₀, InterleavedWordTrace.first hstage hrest₀, configLe_trans hD hF⟩
  | second stage _ ih =>
      obtain ⟨E, hstage, hM⟩ := stage
      obtain ⟨F, hrest, hD⟩ := ih
      obtain ⟨F₀, hrest₀, hF⟩ := interleavedWordTrace_monotone G H hrest hM
      exact ⟨F₀, InterleavedWordTrace.second hstage hrest₀, configLe_trans hD hF⟩

theorem interleavedWordTrace_to_actual (G : SimpleGraph A) (H : SimpleGraph B)
    {word : List FibreOrientation} {C D : Config (A × B)}
    (h : InterleavedWordTrace G H word C D) : InterleavedWordActual G H word C D := by
  induction h with
  | nil C => exact InterleavedWordActual.nil C
  | first stage _ ih => exact InterleavedWordActual.first ⟨_, stage, configLe_refl _⟩ ih
  | second stage _ ih => exact InterleavedWordActual.second ⟨_, stage, configLe_refl _⟩ ih

theorem interleavedWordTrace_to_allocation (G : SimpleGraph A) (H : SimpleGraph B)
    {word : List FibreOrientation} {C D : Config (A × B)}
    (h : InterleavedWordTrace G H word C D) : ProductWordAllocation G H word C D :=
  (interleavedWordActual_iff_allocation G H word C D).mp (interleavedWordTrace_to_actual G H h)

/-- Exact word-constrained multi-target equivalence for every finite orientation word `word`
(including `[]`): arbitrary interleaved legal moves within each block match residual
minimal-demand allocation chains carrying full unused stock forward. -/
theorem interleavedWordTrace_allocation_iff (G : SimpleGraph A) (H : SimpleGraph B)
    (word : List FibreOrientation) (C D : Config (A × B)) :
    (∃ E, InterleavedWordTrace G H word C E ∧ ConfigLe D E) ↔
      (∃ E, ProductWordAllocation G H word C E ∧ ConfigLe D E) := by
  constructor
  · rintro ⟨E, htrace, hD⟩
    exact ⟨E, interleavedWordTrace_to_allocation G H htrace, hD⟩
  · rintro ⟨E, halloc, hD⟩
    obtain ⟨F, htrace, hEF⟩ := interleavedWordActual_realizes G H
      ((interleavedWordActual_iff_allocation G H word C E).mpr halloc)
    exact ⟨F, htrace, configLe_trans hD hEF⟩

/-- Exact single-target specialization for any prescribed orientation word `word`. -/
theorem interleavedWordTrace_canReachK_iff (G : SimpleGraph A) (H : SimpleGraph B)
    (word : List FibreOrientation) (C : Config (A × B)) (r : A × B) (k : ℕ) :
    (∃ E, InterleavedWordTrace G H word C E ∧ k ≤ E r) ↔
      (∃ E, ProductWordAllocation G H word C E ∧ k ≤ E r) := by
  constructor
  · rintro ⟨E, htrace, hk⟩
    exact ⟨E, interleavedWordTrace_to_allocation G H htrace, hk⟩
  · rintro ⟨E, halloc, hk⟩
    obtain ⟨F, htrace, hEF⟩ := interleavedWordActual_realizes G H
      ((interleavedWordActual_iff_allocation G H word C E).mpr halloc)
    exact ⟨F, htrace, Nat.le_trans hk (hEF r)⟩

/-- Empty-word base case: both sides reduce identically to pointwise domination `D ≤ C`. -/
theorem interleavedWordTrace_nil_iff (G : SimpleGraph A) (H : SimpleGraph B)
    (C D : Config (A × B)) :
    (∃ E, InterleavedWordTrace G H [] C E ∧ ConfigLe D E) ↔ ConfigLe D C := by
  constructor
  · rintro ⟨E, htrace, hD⟩; cases htrace; exact hD
  · intro hD; exact ⟨C, InterleavedWordTrace.nil C, hD⟩

/-- Forgetting orientation labels yields an ordinary legal trace in `G.boxProd H`. -/
theorem interleavedWordTrace_forget (G : SimpleGraph A) (H : SimpleGraph B)
    {word : List FibreOrientation} {C D : Config (A × B)}
    (h : InterleavedWordTrace G H word C D) : Steps (G.boxProd H) C D := by
  induction h with
  | nil C => exact Steps.refl C
  | first stage _ ih => exact Steps.trans (firstInterleavedSteps_forget G H stage) ih
  | second stage _ ih => exact Steps.trans (secondInterleavedSteps_forget G H stage) ih

end PaperD2
