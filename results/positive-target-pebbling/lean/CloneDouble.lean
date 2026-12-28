import CloneTest
import ReserveDistinct
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Clone
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} {G : Graph V} {x y z : V} {B C D : Board V}
    {U W : Board (Option V)} {k t : Nat}

open Prepub.Reserve
variable [DecidableEq V] {E L : Board V}

/-- A common board cancels exactly, including when a play uses some of
    the common stock as intermediate relays. -/
theorem cancel (G : Graph V) (C D B : Board V) :
    CoversDist G (addBoard C B) (addBoard D B) ↔ CoversDist G C D := by
  constructor
  · rintro ⟨F,r,a⟩
    obtain ⟨T,l,q⟩ := Prepub.Table.record r
    apply Prepub.Table.execute l
    intro i; have := q i; have := a i; unfold addBoard at *; omega
  intro win
  exact coversDist_add G win ⟨B,.refl _,leBoard_refl _⟩

theorem double (G : Graph V) (C D : Board V) :
    CoversDist G (addBoard C D) (scale 2 D) ↔ CoversDist G C D := by
  rw [show scale 2 D = addBoard D D by funext i; simp [scale,addBoard,Nat.two_mul]]
  exact cancel G C D D

/-- Only one unit of demand is allowed at a site. The price comparisons
    below do not assume these sites have any particular geometry. -/
def Singletons (M D : Board V) : Prop :=
  (∀ i, D i ≤ 1) ∧ (∀ i, 0 < D i → M i = 1)

def DoubleAll (b : Nat) :=
  ∀ {V : Type} [DecidableEq V] {G : Graph V} (h : Connected G) (M D : Board V),
    0 < mass G D → Singletons M D →
    mass G M = piK G h (mass G D) + 1 + b → CoversDist G M (scale 2 D)

theorem full_to_double {b : Nat} (hyp : ∀ t, StrongAt t b) : DoubleAll b := by
  intro V inst G h M D pos s m
  have a := hyp _ h D pos rfl
  rw [unit_count G s.1] at a
  have sub : leBoard D M := by
    intro i; by_cases p : 0 < D i
    · rw [s.2 _ p]; exact s.1 i
    omega
  have := minus_mass G sub
  have q := (piDist_spec G h D).1 (minus M D) (by omega)
  have v := (double G _ _).mpr q
  rwa [subtract sub] at v

/-- For a first failure among all orders, an overlap would already
    produce a smaller failure, since a stacked price drops by two. -/
theorem disjoint {b : Nat} (h : Connected G) (pos : 0 < mass G D)
    (small : ∀ t, t < mass G D → StrongAt t b)
    (money : mass G C + supportSize G D = piK G h (mass G D) + 1 + b)
    (bad : ¬ CoversDist G C D) :
    ∀ i, 0 < D i → C i = 0 := by
  intro i r
  apply Nat.eq_zero_of_not_pos; intro p
  have m := mass_decAt G r
  have q := mass_decAt G p
  apply bad
  apply coversDist_of_decAt G p r
  by_cases z : mass G (decAt D i) = 0
  · exact noDemand G _ z
  have ord := two_vertices G (both_sides h (strong:=true) pos
    (C:=C) (by change _ ≤ _ + supportSize G D; omega) bad).2
  have step := piK_add_two_gap G h ord (mass G (decAt D i)) (by omega)
  rw [m] at step
  have a := small _ (show mass G (decAt D i) < mass G D by omega) h (decAt D i) (by omega) rfl
  have := supportSize_decAt_ge G D i
  exact (piDist_spec G h _).1 _ (by omega)

end Prepub.Clone
