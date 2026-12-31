import SevenGatherTwo
import SevenWideLast

/-! # Two bookkeeping forms and the remaining cases of the rooted prism theorem

`price_count`: the price in the form used by every cut argument (pairs against even sites).
`rest_wins`: removing `t` pairs and emptying `x` further sites leaves a winning configuration.
`Core6`: `Core5` with the joined split `5+1` removed. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B C E : Board V} {p : Nat}

/-- A board wins when twice its pairs exceed its even sites (root included) by `p - order`. -/
theorem price_count (up : HasRootedUpper G r 1 p)
    (h : p + evenCount G E ≤ G.order + 2 * pairSum G E) : Solves G E r := by
  have a := evenCount_add_oddCount G E
  have b := mass_eq_two_pairSum_add_odd G E
  exact up _ (by omega)

/-- **The rest wins.** `C` has surplus one; `E` has `t` pairs fewer and `x` more even sites. -/
theorem rest_wins (up : HasRootedUpper G r 1 p) {t x : Nat}
    (one : oddCount G C + pairSum G C = p + 1)
    (pairs : pairSum G E + t = pairSum G C) (even : evenCount G E = evenCount G C + x)
    (room : x + 2 * t ≤ pairSum G C + 1) : Solves G E r := by
  have a := evenCount_add_oddCount G C
  exact price_count up (by omega)

/-- `Core5`, where a pair next to a five-pair site is not joined to it by single pebbles. -/
def Core6 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, Left G c r A B →
      (pairSum G B = 6 → ∀ x, ∃ v, 2 ≤ B v ∧ v ≠ x) →
      (pairSum G B = 6 → ∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 →
        (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem core5_iff_core6 : Core5 ↔ Core6 := by
  constructor
  · intro h V _ G c r d k below A B L a _
    exact h V G c r d k below A B L a
  · intro h V _ G c r d k below A B L a sat
    refine h V G c r d k below A B L a ?_ sat
    intro six x g gx odd pair top low way
    have pn := L.price; have tot := L.total
    have ev := evenCount_add_oddCount G B
    have eB := mass_eq_two_pairSum_add_odd G B
    have s := short_of_loss c (by omega) sat.1 (by rcases L.split with q | q <;> omega)
    have j0 : pairSum G A = 0 := by rcases L.split with q | q <;> omega
    have one : ∀ v, A v ≤ 1 := by
      intro v
      have q : halfFloor A v ≤ pairSum G A := le_total_of_mem (f := halfFloor A) (G.complete v)
      have e : halfFloor A v = A v / 2 := rfl
      omega
    exact no_linked_pair d k below L sat.1 six s.ar s.br one gx odd pair top low way

/-- **The rooted prism theorem follows from two statements.** One is about a single copy of `G` with at least seven
    pairs, the other about the prism with five or six donor pairs. -/
theorem goal_of_lossCore_and_core6 (core : LossCore) (six : Core6) : Goal :=
  goal_of_lossCore core (core5_iff_core6.2 six)
end Seven
