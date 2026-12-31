import SevenOneTarget

/-! # Rooted Prism Theorem from one statement about a single copy of the graph
    `SixPairs`: if a board with at least six pairs cannot put two pebbles on `r`, some board with at least
    `odd sites + pairs - 1` pebbles cannot put one there. It mentions neither the prism nor the price.
    `SixLaw` is the part of it that `LossLaw` (seven pairs) does not contain, at price `n`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- **One copy, six pairs.** -/
def SixPairs : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, 6 ≤ pairSum G C → ¬ Delivers G C r 2 →
      ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1

/-- Exactly six pairs and price `n`: a board with four even sites besides `r` puts two on `r`. -/
def SixLaw : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V), Within G r →
    IsKConnected G 2 → piRooted G c r 1 = G.order → ∀ C : Board V, C r = 0 →
      pairSum G C = 6 → evenCount G C = 5 → Delivers G C r 2

theorem lossLaw_of_sixPairs (h : SixPairs) : LossLaw :=
  fun V _ G r c d k C f no => h V G r c d k C (by omega) no

theorem sixLaw_of_sixPairs (h : SixPairs) : SixLaw := by
  intro V _ G c r d k pn C _ six ev
  apply Classical.byContradiction
  intro no
  obtain ⟨L,bad,m⟩ := h V G r c d k C (by omega) no
  have e := evenCount_add_oddCount G C
  exact bad ((piRooted_spec G c r 1).1 L (by omega))

theorem coreSix_of_sixLaw (h : SixLaw) : CoreSix := by
  intro V _ G c r d k _ A B L six _ ev _ _ sat
  have up : HasRootedUpper G r 1 (piRooted G c r 1) := (piRooted_spec G c r 1).1
  have r0 : B r = 0 := B_root_zero up (by have := L.price; have := L.total; omega) sat.1
  exact sat.1 (solves1 (h V G c r d k L.price B r0 six ev))

/-- **The rooted prism theorem from two one-copy statements.** -/
theorem goal_of_lossLaw_and_sixLaw (law : LossLaw) (six : SixLaw) : Goal :=
  goal_of_lossCore_and_coreSix (lossLaw_iff_core.1 law) (coreSix_of_sixLaw six)

/-- **The rooted prism theorem from one one-copy statement.** -/
theorem goal_of_sixPairs (h : SixPairs) : Goal :=
  goal_of_lossLaw_and_sixLaw (lossLaw_of_sixPairs h) (sixLaw_of_sixPairs h)
end Seven
#print axioms Seven.goal_of_lossLaw_and_sixLaw
#print axioms Seven.goal_of_sixPairs
