import CloneDemand
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Clone
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} {G : Graph V} {x y z : V} {B C D : Board V}
    {U W : Board (Option V)} {k t : Nat}

def StrongAt (t b : Nat) :=
  ∀ {V : Type} [DecidableEq V] {G : Graph V} (h : Connected G) (D : Board V),
    0 < t → mass G D = t → piDist G h D + supportSize G D ≤ piK G h t + 1 + b

def UnitAt (t b : Nat) :=
  ∀ {V : Type} [DecidableEq V] {G : Graph V} (h : Connected G) (D : Board V),
    0 < t → mass G D = t → (∀ i, D i ≤ 1) → piDist G h D + t ≤ piK G h t + 1 + b

theorem unit_count (G : Graph V) (one : ∀ i, D i ≤ 1) :
    supportSize G D = mass G D := by
  rw [←marks_count]; apply total_congr; intro i _
  have := one i; simp [marks]; split <;> omega

variable [DecidableEq V]

theorem witness (h : Connected G) (pos : 0 < mass G D)
    {b : Nat} (fail : piK G h (mass G D) + 1 + b < piDist G h D + supportSize G D) :
    ∃ C, mass G C + supportSize G D = piK G h (mass G D) + 1 + b ∧
      ¬ CoversDist G C D ∧ spread C ∧ spread D := by
  have := slope_support h D pos
  obtain ⟨U,mu,f⟩ := (piDist_spec G h D).2 (by omega)
  obtain ⟨C,p,m⟩ := trim_board G U (piK G h (mass G D) + 1 + b - supportSize G D) (by omega)
  have a : ¬ CoversDist G C D := fun q => f (coversDist_mono G p q)
  exact ⟨C,by omega,a,both_sides h (strong:=true) pos (by change _ ≤ _ + supportSize G D; omega) a⟩

/-- At every fixed t the same additive error bound works with or
    without multiplicities, when quantified over all connected graphs. -/
theorem unit_iff (t b : Nat) : StrongAt t b ↔ UnitAt t b := by
  constructor
  · intro test V i G h D pos m one
    have a := test h D pos m
    rwa [unit_count G one,m] at a
  intro test V i G h D pos m
  subst t
  apply Nat.le_of_not_gt; intro f
  obtain ⟨C,_,_,_,d⟩ := witness h pos f
  obtain ⟨W,j,H,g,E,u,k,_,c,p⟩ := distinct_realization h D (two_vertices G d) pos
  have a := @test W j H g E pos k u
  rw [k] at p
  omega

theorem target_of_units {t b : Nat} (test : UnitAt t b) (h : Connected G)
    (pos : 0 < t) (m : mass G D = t) (many : b+1 ≤ supportSize G D) :
    piDist G h D ≤ piK G h t := by
  have := (unit_iff t b).mpr test h D pos m
  omega

end Prepub.Clone
