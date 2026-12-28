import SevenSixDoors

/-! # Intermediate reduction of `CoreSix`
    `SixRest` is `CoreCentres` without the shape settled by `SixLoss.no_doors`. `coreSix_iff_rest`: it is equivalent to
    `CoreSix`. So a six-pair loss has one centre and one extra pair, or it has two centres and at least one of the
    following: a pair site that is not plain (a stack, an even pile, or no pebble in the root layer), or a centre
    without an even neighbour next to the root. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedVariables false
set_option autoImplicit false

/-- `e` has an even neighbour next to the root. -/
def Doored {V : Type} (G : Graph V) (r : V) (B : Board V) (e : V) : Prop :=
  ∃ w, G.adj e w ∧ G.adj w r ∧ B w % 2 = 0

/-- Intermediate branch predicate: the remaining shapes of a six-pair loss. -/
def SixRest : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → ∀ A B : Board V, SixLoss G c r A B →
      ((∃ e f, TwoCentres G r B e f ∧ ¬ (Plain A B ∧ Doored G r B e ∧ Doored G r B f)) ∨
        (∃ e x0, OneCentre G r B e x0)) →
      (∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem coreCentres_of_rest (h : SixRest) : CoreCentres := by
  intro V _ G c r d k below A B L shape far
  refine h V G c r d k below A B L ?_ far
  rcases shape with ⟨e,f,C⟩ | o
  · refine .inl ⟨e,f,C,?_⟩
    rintro ⟨pl,⟨w,ew,wr,ow⟩,⟨w',fw,wr',ow'⟩⟩
    exact L.no_doors pl C ew wr ow fw wr' ow'
  · exact .inr o

theorem rest_of_coreCentres (h : CoreCentres) : SixRest := by
  intro V _ G c r d k below A B L shape far
  exact h V G c r d k below A B L (shape.elim (fun ⟨e,f,C,_⟩ => .inl ⟨e,f,C⟩) .inr) far

/-- **`CoreSix` is exactly the remaining shapes.** -/
theorem coreSix_iff_rest : CoreSix ↔ SixRest :=
  ⟨fun h => rest_of_coreCentres (coreSix_iff_centres.1 h),fun h => coreSix_iff_centres.2 (coreCentres_of_rest h)⟩
end Seven
#print axioms Seven.coreSix_iff_rest
