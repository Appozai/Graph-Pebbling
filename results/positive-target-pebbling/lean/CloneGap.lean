import CloneDouble
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Clone
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} {G : Graph V} {x y z : V} {B C D : Board V}
    {U W : Board (Option V)} {k t : Nat}

open Prepub.Reserve
variable [DecidableEq V] {b : Nat} {L A : Board V}

/-- In a first failure a successful proper part must spend more
    than the drop in stack price, counting the selected marks. -/
def Hard (h : Connected G) (M D : Board V) : Prop :=
  ∀ L A, leBoard L D → 0 < mass G L → mass G L < mass G D →
    leBoard (addBoard A (minus D L)) M → CoversDist G A (scale 2 L) →
    piK G h (mass G D) < mass G A + piK G h (mass G D - mass G L)

theorem hard_of_first (h : Connected G) (s : Singletons B D)
    (m : mass G B = piK G h (mass G D) + 1 + b)
    (bad : ¬ CoversDist G B (scale 2 D))
    (small : ∀ t, t < mass G D → StrongAt t b) : Hard h B D := by
  intro L A l p q a w
  have d := minus_mass G l
  have sub : leBoard A B := fun i => Nat.le_trans (Nat.le_add_right ..) (a i)
  have c := minus_mass G sub
  have keep : leBoard (minus D L) (minus B A) := by
    intro i; have j := a i; simp only [addBoard,minus] at *; omega
  have u := minus_mass G keep
  have one : ∀ i, minus D L i ≤ 1 := fun i => Nat.le_trans (Nat.sub_le ..) (s.1 i)
  have y := small _ (show mass G (minus D L) < mass G D by omega)
    h (minus D L) (by omega) rfl
  rw [unit_count _ one] at y
  rw [show mass G D - mass G L = mass G (minus D L) by omega]
  apply Nat.lt_of_not_ge; intro cheap
  have e := (piDist_spec G h (minus D L)).1 (minus (minus B A) (minus D L)) (by omega)
  have z := (double G _ _).mpr e
  rw [subtract keep] at z
  have sol := coversDist_add G z w
  rw [subtract sub,←double_join,subtract l] at sol
  exact bad sol

omit [DecidableEq V] in
theorem unit_marks (empty : ∀ i, 0 < D i → C i = 0)
    (one : ∀ i, D i ≤ 1) : Singletons (addBoard C D) D := by
  exact ⟨one, fun i p => by have := one i; simp [addBoard,empty i p]; omega⟩

/-- The restricted test has no multiplicities and tests only marked
    singleton positions in a possible least failure. -/
def Test (b : Nat) :=
  ∀ {V : Type} [DecidableEq V] {G : Graph V} (h : Connected G) (M D : Board V),
    0 < mass G D → Singletons M D →
    mass G M = piK G h (mass G D) + 1 + b →
    spread D → spread (minus M D) →
    Conflict G (minus M D) D → ¬ DistinctAligned G D →
    (¬ ∀ y, 0 < D y → Three G y) →
    Hard h M D → CoversDist G M (scale 2 D)

theorem first_step (test : Test b) (small : ∀ k, k < t → StrongAt k b) :
    StrongAt t b := by
  apply (unit_iff t b).mpr
  intro V i G h D p m one
  subst t
  apply Nat.le_of_not_gt; intro f
  have g : piK G h (mass G D) + 1 + b < piDist G h D + supportSize G D := by
    rwa [unit_count G one]
  obtain ⟨C,m,bad,sc,sd⟩ := witness h p g
  have a := disjoint h p small m bad
  have s := unit_marks a one
  have u : mass G (addBoard C D) = piK G h (mass G D) + 1 + b := by
    rw [mass_add]; simpa only [unit_count G one] using m
  have e : minus (addBoard C D) D = C := by funext j; simp [minus,addBoard]
  have r : Priced h C D := by
    intro j _
    have := piRooted_le_piK G h j (mass G D); omega
  have loss : ¬ CoversDist G (addBoard C D) (scale 2 D) :=
    fun q => bad ((double G C D).mp q)
  exact loss (test h _ _ p s u sd (by rw [e]; exact sc)
    (by rw [e]; exact conflict_of_loss h p r a bad)
    (fun ok => bad (distinct_play h p r a ok))
    (fun ok => bad (three_play h p ok (by omega)))
    (hard_of_first h s u loss small))

theorem exact_test (b : Nat) : (∀ t, StrongAt t b) ↔ Test b := by
  constructor
  · intro a V i G h M D p s m _ _ _ _ _ _
    exact full_to_double a h M D p s m
  intro test t
  induction t using Nat.strongRecOn with
  | ind t ih => exact first_step test ih

theorem double_iff (b : Nat) : (∀ t, StrongAt t b) ↔ DoubleAll b := by
  refine ⟨full_to_double,fun a => (exact_test b).mpr ?_⟩
  intro V i G h M D p s m _ _ _ _ _ _
  exact a h M D p s m

end Prepub.Clone
