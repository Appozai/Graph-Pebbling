import SevenManyFull
import SevenOneCopy

/-! # Intermediate reduction target for the rooted prism theorem, with every proved restriction applied
    `lossCore_iff`: `LossCore` is equivalent to its case of seven pairs and its case of eight or more pairs with
    many separate full groups. In both, the number of pairs exceeds the number of even sites by one to four.
    `goal_of_leaves`: together with six donor pairs these give `Goal`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- Intermediate branch predicate: Exactly seven pairs. -/
def LeafSeven : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, pairSum G C = 7 → C r = 0 → Priced G r C →
      (∀ W, leBoard W C → Solves G W r → 9 ≤ mass G W) →
      evenCount G C ≤ 6 → 3 ≤ evenCount G C →
      ¬ EdgeMaximal (fun H => Delivers H C r 2) G

/-- Intermediate branch predicate: Eight or more pairs, rigid, with at least `N + 2` full groups, pairwise disjoint and not joined. -/
def LeafSeparate : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, 8 ≤ pairSum G C → C r = 0 → Priced G r C →
      (∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W) →
      FillFree G C → PileShape G r C →
      evenCount G C + 1 ≤ pairSum G C → pairSum G C ≤ evenCount G C + 4 →
      (∃ (L : List V) (A : V → Board V) (h : V → V), L.Nodup ∧
        sites G (fun v => (C v = 0 ∧ v ≠ r) ∧ ¬ G.adj v r) + 2 ≤ L.length ∧
        (∀ w ∈ L, FullAt G r C (A w) (h w) w) ∧
        (∀ w ∈ L, ∀ w' ∈ L, w ≠ w' → ∀ x, A w x + A w' x ≤ C x) ∧
        ∀ w ∈ L, ∀ w' ∈ L, w ≠ w' → ∀ l, PathList G (h w) (h w') l → l.Nodup → ¬ ∀ v ∈ l, C v ≠ 0) →
      ¬ EdgeMaximal (fun H => Delivers H C r 2) G

/-- Pairs against even sites (the root counts as even). -/
theorem pairs_band {V : Type} [DecidableEq V] {G : Graph V} {r : V} (c : Connected G) (d : Within G r)
    {C : Board V} (f : 7 ≤ pairSum G C) (all : Priced G r C) (no : ¬ Delivers G C r 2) :
    evenCount G C + 1 ≤ pairSum G C ∧ pairSum G C ≤ evenCount G C + 4 := by
  have up : HasRootedUpper G r 1 (oddCount G C + pairSum G C - 1) := fun L le => all L (by omega)
  have a := piRooted_le_of_upper G c r 1 up
  have b := piRooted_ge_order G c r
  have e := evenCount_add_oddCount G C
  have m := mass_eq_two_pairSum_add_odd G C
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction
  intro big
  exact no (twice_of_heavy c d (by omega) (by omega))

theorem lossCore_iff : LossCore ↔ LeafSeven ∧ LeafSeparate := by
  constructor
  · intro core
    refine ⟨?_,?_⟩
    · intro V _ G r c d k C f root all cost _ _
      exact core V G r c d k C (by omega) root all (fun W a b => by have := cost W a b; omega) (.inl f)
    · intro V _ G r c d k C f root all cost ff sh _ _ _
      exact core V G r c d k C (by omega) root all cost (.inr ⟨f,ff,sh⟩)
  · intro ⟨seven,sep⟩ V _ G r c d k C f root all cost shape sat
    obtain ⟨lo,hi⟩ := pairs_band c d f all sat.1
    rcases shape with e | ⟨eight,ff,sh⟩
    · exact seven V G r c d k C e root all (fun W a b => by have := cost W a b; omega) (by omega) (by omega) sat
    · exact sep V G r c d k C eight root all cost ff sh lo hi (many_full d all root cost ff sat.1 eight) sat

/-- **The open leaves are enough.** -/
theorem goal_of_leaves (seven : LeafSeven) (sep : LeafSeparate) (six : CoreSix) : Goal :=
  goal_of_lossCore_and_coreSix (lossCore_iff.2 ⟨seven,sep⟩) six

/-- **`Wide` and `CoreSix` are exactly what is needed.** -/
theorem goal_iff_wide_and_coreSix : Goal ↔ Wide ∧ CoreSix :=
  goal_iff_wide_and_core5.trans (and_congr Iff.rfl core5_iff_coreSix)
end Seven
#print axioms Seven.lossCore_iff
#print axioms Seven.goal_of_leaves
#print axioms Seven.goal_iff_wide_and_coreSix
