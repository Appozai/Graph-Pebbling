import SevenSides

/-! # The reduced form of the six-pair case
    `SixSides` is `SixTwo` with what the door counts give. `e` is the centre within two steps of the root. Either both centres are
    that near, or `e` is heavy and the pairs away from `e` weigh at most two. A heavy centre is not next to the root and has even
    doors. The two statements are equivalent. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

/-- A heavy centre is two steps from the root and all its doors are even. -/
def EvenDoors {V : Type} [DecidableEq V] (G : Graph V) (r : V) (B : Board V) (e : V) : Prop :=
  Heavy G B e → ¬ G.adj e r ∧ ∀ w, G.adj e w → G.adj w r → B w % 2 = 0

open Classical in
/-- Intermediate branch predicate: Six pairs, two centres. -/
def SixSides : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → ∀ A B : Board V, SixLoss G c r A B → ¬ Plain A B →
      ∀ e f, TwoCentres G r B e f → (¬ ∃ e x0, OneCentre G r B e x0) → Close G r e →
      (Heavy G B e ∨ 2 ≤ B f) → (Heavy G B f ∨ 2 ≤ B e) → EvenDoors G r B e → EvenDoors G r B f →
      (Close G r f ∨ (Heavy G B e ∧ total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) ≤ 2)) →
      (∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem sides_iff_two : SixSides ↔ SixTwo := by
  constructor
  · intro h V _ G c r d k below A B L np ⟨e,f,C⟩ none far
    have co := L.cost
    have doors : ∀ e, EvenDoors G r B e := fun e hv => ⟨co.heavy_near hv,fun w a b => co.heavy_door hv a b⟩
    have go : ∀ {e f : V}, TwoCentres G r B e f → Close G r e →
        ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G := fun {e f} C ce =>
      h V G c r d k below A B L np e f C none ce (L.heavy_or C none) (L.heavy_or C.symm none) (doors e) (doors f)
        (Classical.byCases .inl fun cf => .inr (L.far_two d C ce cf)) far
    exact (L.close_one d C).elim (go C) (go C.symm)
  · intro h V _ G c r d k below A B L np e f C none _ _ _ _ _ _ far
    exact h V G c r d k below A B L np ⟨e,f,C⟩ none far

/-- **The root theorem, with the reduced form of the six-pair case.** -/
theorem goal_of_sides (five : LeafFive) (tight : TightNarrow) (six : SixSides) : Goal :=
  goal_of_six_two five tight (sides_iff_two.1 six)
end Seven
#print axioms Seven.sides_iff_two
#print axioms Seven.goal_of_sides
