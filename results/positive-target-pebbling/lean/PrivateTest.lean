import PrivateMerge
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

variable [DecidableEq V]

def Ordinary (h : Connected G) (t : Nat) :=
  ∀ D, mass G D = t → 0 < t → piDist G h D ≤ piK G h t

def Costly (h : Connected G) (C D : Board V) :=
  ∀ A L, leBoard A C → leBoard L D → 0 < mass G L → mass G L < mass G D →
    CoversDist G A L → piK G h (mass G D) < mass G A + piK G h (mass G D - mass G L)

theorem costly (h : Connected G) (m : mass G C = piK G h (mass G D))
    (bad : ¬ CoversDist G C D) (small : ∀ k, k < mass G D → Ordinary h k) :
    Costly h C D := by
  intro A L a l p q win
  have d := minus_mass G l
  have c := minus_mass G a
  have y := small _ (show mass G (minus D L) < mass G D by omega)
    (minus D L) rfl (by omega)
  rw [show mass G D - mass G L = mass G (minus D L) by omega]
  apply Nat.lt_of_not_ge; intro cheap
  have w := (piDist_spec G h (minus D L)).1 (minus C A) (by omega)
  have sol := coversDist_add G w win
  rw [subtract a,subtract l] at sol
  exact bad sol

theorem remote {h : Connected G} (d : spread D) (r : Costly h C D)
    (a : 0 < D y) (p : Near G x y) : C x < 2 := by
  apply Nat.lt_of_not_ge; intro big
  have t : 2 ≤ mass G D := Nat.le_trans (Clone.two_marks G d)
    (TargetSaving.size G D (Nat.lt_of_lt_of_le a (le_total_of_mem (G.complete y)))).2.2
  have j := r (single x 2) (single y 1)
    (by intro i; by_cases e:i=x <;> simp [single,e] <;> omega)
    (by intro i; by_cases e:i=y <;> simp [single,e] <;> omega)
    (by rw [mass_single]; decide) (by rw [mass_single]; exact t) (one_pair p)
  rw [mass_single,mass_single] at j
  have g := piK_add_two_gap G h (two_vertices G d) (mass G D-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ mass G D)] at g
  omega

/-- Sufficient and necessary over each fixed connected graph.
    For each ordered pair of distinct requested sites, several
    disjoint substocks must discriminate in that direction. -/
def OrdinaryTest (h : Connected G) :=
  ∀ C D, 0 < mass G D → mass G C = piK G h (mass G D) →
    spread C → spread D → (∀ i, 0 < D i → C i = 0) →
    (∀ x y, 0 < D y → Near G x y → C x < 2) →
    Antichain G D → Competing G C D → Costly h C D →
    ¬ DistinctAligned G D → (¬ ∀ y, 0 < D y → Three G y) → CoversDist G C D

theorem test_step (h : Connected G) (test : OrdinaryTest h)
    (small : ∀ k, k < t → Ordinary h k) : Ordinary h t := by
  intro D m p
  apply piDist_le_of_upper
  intro U u
  obtain ⟨C,c,massC⟩ := trim_board G U (piK G h t) u
  apply coversDist_mono G c
  apply Classical.byContradiction; intro fail
  let P (s : Nat) := ∃ E, mass G E = t ∧ supportSize G E = s ∧ ¬ CoversDist G C E
  obtain ⟨s,⟨E,me,k,bad⟩,least⟩ := nat_least P ⟨_,D,m,rfl,fail⟩
  subst t
  have comp := merge bad (by
    intro T n a; apply Classical.byContradiction; intro f
    exact least _ (by rw [←k]; exact a) ⟨T,n.trans me,rfl,f⟩)
  rw [←me] at massC p small
  obtain ⟨sc,se⟩ := both_sides h (strong:=false) p (C:=C)
    (by simp [credit,massC]) bad
  have high := costly h massC bad small
  have empty (i) (q : 0 < E i) : C i = 0 := by
    apply Nat.eq_zero_of_not_pos; intro w
    have t : 2 ≤ mass G E := Nat.le_trans (Clone.two_marks G se) (TargetSaving.size G E p).2.2
    have a := high (single i 1) (single i 1)
      (by intro z; by_cases e:z=i <;> simp [single,e] <;> omega)
      (by intro z; by_cases e:z=i <;> simp [single,e] <;> omega)
      (by rw [mass_single]; decide) (by rw [mass_single]; exact t) ⟨_,.refl _,leBoard_refl _⟩
    rw [mass_single] at a
    have g := piK_add_two_gap G h (two_vertices G se) (mass G E-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ mass G E)] at g
    omega
  have s1 := (TargetSaving.size G E p).1
  exact bad (test _ _ p massC sc se empty (fun _ _ => remote se high)
    (incompatible comp empty) comp high
    (fun a => bad (distinct_play h p (by
      intro i _; have := piRooted_le_piK G h i (mass G E); omega) empty a))
    (fun a => bad (three_play h p a (by omega))))

theorem ordinary_iff (h : Connected G) :
    (∀ D, 0 < mass G D → piDist G h D ≤ piK G h (mass G D)) ↔ OrdinaryTest h := by
  constructor
  · intro q C D p m _ _ _ _ _ _ _ _ _
    exact (piDist_spec G h D).1 C (by have := q D p; omega)
  intro test D pos
  have a (k : Nat) : Ordinary h k := by
    induction k using Nat.strongRecOn with
    | ind k ih => exact test_step h test ih
  exact a _ D rfl pos

end Prepub.Vicinal
