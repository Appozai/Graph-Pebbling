import CloneGap
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Clone
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} {G : Graph V} {x y z : V} {B C D : Board V}
    {U W : Board (Option V)} {k t : Nat}

variable [DecidableEq V] {A L M : Board V} {h : Connected G}

theorem two_marks (G : Graph V) (s : spread D) : 2 ≤ supportSize G D := by
  obtain ⟨i,j,ne,p,q⟩ := s
  have sub : leBoard (addBoard (single i 1) (single j 1)) (marks D) := by
    intro v
    by_cases a : v=i
    · subst v; simp [addBoard,single,marks,ne,p]
    by_cases l : v=j
    · subst v; simp [addBoard,single,marks,a,q]
    simp [addBoard,single,a,l]
  have := mass_mono G sub
  rw [mass_add,mass_single,mass_single,marks_count] at this
  exact this

theorem target_of_one_error (hyp : StrongAt t 1) (h : Connected G)
    (pos : 0 < t) (m : mass G D = t) : piDist G h D ≤ piK G h t := by
  by_cases s : spread D
  · have := hyp h D pos m
    have := two_marks G s; omega
  obtain ⟨x,p⟩ := positive_site (G:=G) (B:=D) (by omega)
  have r := one_site x p s
  rw [r,mass_single] at m
  rw [r,piDist_single_eq_piRooted,m]
  exact piRooted_le_piK G h x t

theorem strong_from_test (test : Test 0) (h : Connected G) (pos : 0 < mass G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  (exact_test 0).mpr test _ h D pos rfl

theorem ordinary_from_test (test : Test 1) (h : Connected G) (pos : 0 < mass G D) :
    piDist G h D ≤ piK G h (mass G D) :=
  target_of_one_error ((exact_test 1).mpr test _) h pos rfl

theorem ordinary_from_doubling (test : DoubleAll 1) (h : Connected G)
    (pos : 0 < mass G D) : piDist G h D ≤ piK G h (mass G D) :=
  target_of_one_error ((double_iff 1).mpr test _) h pos rfl

theorem expensive (hard : Hard h M D) (l : leBoard L D) (p : 0 < mass G L)
    (q : mass G L < mass G D) (sub : leBoard (addBoard A D) M)
    (paid : CoversDist G A L) :
    piK G h (mass G D) < mass G A + mass G L + piK G h (mass G D - mass G L) := by
  have a := hard L (addBoard A L) l p q (by
    intro i; have := l i; have := sub i; simp only [addBoard,minus] at *; omega)
    ((double _ _ _).mpr paid)
  rwa [mass_add] at a

/-- Even a single direct pair forces the smallest possible increment. -/
theorem direct_gap (hard : Hard h M D) (s : spread D) (one : ∀ i, D i ≤ 1)
    (hy : 0 < D y) (near : Near G x y) (stock : D x + 2 ≤ M x)
    (sub : leBoard D M) :
    piK G h (mass G D) = piK G h (mass G D - 1) + 2 := by
  have t : 2 ≤ mass G D := by rw [←unit_count _ one]; exact two_marks G s
  have q := expensive (L:=single y 1) (A:=single x 2) hard
    (by intro i; by_cases e:i=y <;> simp [single,e] <;> omega)
    (by rw [mass_single]; decide) (by rw [mass_single]; exact t)
    (by intro i; by_cases e:i=x
        · subst i; simp [addBoard,single,Nat.add_comm,stock]
        simp [addBoard,single,e,sub i]) (one_pair near)
  rw [mass_single,mass_single] at q
  have a := piK_add_two_gap G h (two_vertices G s) (mass G D - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ mass G D)] at a
  omega

end Prepub.Clone
