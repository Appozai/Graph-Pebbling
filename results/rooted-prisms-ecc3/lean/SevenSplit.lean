import SevenOne

/-! Splitting a losing prism board into two losing base boards. On any one graph this gives the
    prism inequality at the root. It does not hold on every 2-connected graph of eccentricity at most three (small-order
    boards can fail to split while still winning in the prism). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven

section
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `T` is a sum of two losing boards and at most one further pebble. -/
def Splits (G : Graph V) (r : V) (T : Board V) : Prop :=
  ∃ X Y e : Board V, T = addBoard (addBoard X Y) e ∧ mass G e ≤ 1 ∧
    ¬ Solves G X r ∧ ¬ Solves G Y r

/-- Every losing two-layer board projects to a board that splits. -/
def Principle (G : Graph V) (r : V) : Prop :=
  ∀ A B : Board V, ¬ Solves (Cart G K2Graph) (two A B) (r,0) → Splits G r (addBoard A B)

theorem Splits.light {p : Nat} {T : Board V} (up : HasRootedUpper G r 1 p) (h : Splits G r T) :
    mass G T < 2 * p := by
  obtain ⟨X,Y,e,q,one,x,y⟩ := h
  have a : mass G X < p := Nat.lt_of_not_ge fun t => x (up X t)
  have b : mass G Y < p := Nat.lt_of_not_ge fun t => y (up Y t)
  rw [q,mass_add,mass_add]; omega

/-- On one graph, the principle gives the prism inequality at that root. -/
theorem Principle.price (c : Connected G) (h : Principle G r) :
    piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1 ≤ 2 * piRooted G c r 1 := by
  apply piRooted_le_of_upper
  intro C full
  apply Classical.byContradiction
  intro bad
  have bad' : ¬ Solves (Cart G K2Graph) C (r,0) := bad
  rw [← layers C] at bad'
  have t := (h _ _ bad').light (piRooted_spec G c r 1).1
  rw [mass_add] at t
  rw [mass_cart_K2] at full
  omega

/-- The sweep half of the canonical split always loses. -/
theorem sweep_loses {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    ¬ Solves G (addBoard A (halfFloor B)) r :=
  fun h => bad (receive (.refl _) (by rwa [two_zero,two_one]))

/-- The principle holds outright whenever the rounded-up half of the donor loses. -/
theorem canonical {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (half : ¬ Solves G (fun v => (B v + 1) / 2) r) : Splits G r (addBoard A B) := by
  refine ⟨_,_,fun _ => 0,?_,?_,sweep_loses bad,half⟩
  · funext v; simp only [addBoard,halfFloor]; omega
  · have : mass G (fun _ : V => 0) = 0 := total_zero_of_all_zero fun _ _ => rfl
    omega
end
end Seven
