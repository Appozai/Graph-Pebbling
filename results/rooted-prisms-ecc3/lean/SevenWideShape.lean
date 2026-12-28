import SevenWideDescent

/-! # Local shape of a rigid failing board
    Piles have three or five pebbles and are at distance three. Their neighbours at distance two
    carry one pebble, and the root neighbours next to those are empty. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem two_le {C : Board V} {x y : V} {i j : Nat} (ne : x ≠ y) (a : i ≤ C x) (b : j ≤ C y) :
    leBoard (addBoard (single x i) (single y j)) C := by
  intro v
  by_cases e : v = x
  · subst e; simp only [addBoard,single,if_true,if_neg ne]; omega
  · by_cases e' : v = y
    · subst e'; simp only [addBoard,single,if_neg e,if_true]; omega
    · simp only [addBoard,single,if_neg e,if_neg e']; omega

/-- The shape of the piles. -/
def PileShape (G : Graph V) (r : V) (C : Board V) : Prop :=
  ∀ x, 2 ≤ C x → Outer G r x ∧ (C x = 3 ∨ C x = 5) ∧
    ∀ u, G.adj x u → Mid G r u → C u = 1 ∧ ∀ w, G.adj u w → G.adj w r → C w = 0

theorem pile_shape (d : Within G r) {C : Board V} (co : Costly G r C) (ff : FillFree G C) :
    PileShape G r C := by
  have r0 := costly_root co
  have out : ∀ x, 2 ≤ C x → Outer G r x := by
    intro x pile
    refine ⟨fun e => by rw [e] at pile; omega,fun a => ?_,?_⟩
    · have := TokenFrame.near_le co a; omega
    · rintro ⟨w,a,b⟩
      have od := ff.2 x w pile a
      have ne : x ≠ w := fun e => G.irrefl _ (e ▸ a)
      have h := co _ (two_le (i := 2) (j := 1) ne pile (by omega))
        (near_two b (delivers_plus (move_one (k := 1) a (lone x 2)) (lone w 1)))
      rw [mass_add,mass_single,mass_single] at h; omega
  intro x pile
  have ox := out x pile
  have one : ∀ u, G.adj x u → Mid G r u → C u = 1 := by
    intro u a m
    have od := ff.2 x u pile a
    apply Classical.byContradiction
    intro k
    obtain ⟨w,h⟩ := m.2.2
    exact (out u (by omega)).2.2 ⟨w,h⟩
  refine ⟨ox,?_,fun u a m => ⟨one u a m,fun w b c => ?_⟩⟩
  · have od : C x % 2 = 1 := by have := ff.1 x; omega
    apply Classical.byContradiction
    intro k
    obtain ⟨u,a,m⟩ := outer_nbr d ox
    obtain ⟨w,b,c⟩ := m.2.2
    have ne : x ≠ u := fun e => G.irrefl _ (e ▸ a)
    have cu := one u a m
    have h := co _ (two_le (i := 6) (j := 1) ne (by omega) (by omega))
      (near_two c (move_one (k := 2) b
        (delivers_plus (i := 3) (j := 1) (move_one (k := 3) a (lone x 6)) (lone u 1))))
    rw [mass_add,mass_single,mass_single] at h; omega
  · apply Classical.byContradiction
    intro k
    have ne : x ≠ u := fun e => G.irrefl _ (e ▸ a)
    have xw : x ≠ w := fun e => ox.2.1 (e ▸ c)
    have uw : u ≠ w := fun e => G.irrefl _ (e ▸ b)
    have cu := one u a m
    have le : leBoard (addBoard (addBoard (single x 2) (single u 1)) (single w 1)) C := by
      intro v
      by_cases e : v = w
      · subst e
        simp only [addBoard,single,if_neg (Ne.symm xw),if_neg (Ne.symm uw),if_true]; omega
      · have := two_le (C := C) (i := 2) (j := 1) ne pile (by omega) v
        simp only [addBoard,single,if_neg e] at this ⊢; omega
    have h := co _ le (near_two c (delivers_plus (move_one (k := 1) b
      (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone x 2)) (lone u 1))) (lone w 1)))
    rw [mass_add,mass_add,mass_single,mass_single,mass_single] at h; omega

/-- Intermediate branch predicate: The rigid half with everything proved here among its hypotheses. -/
def LeanPiles : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → piRooted G c r 1 ≤ G.order + 3 →
    ∀ C : Board V, 8 ≤ pairSum G C → oddCount G C + pairSum G C = piRooted G c r 1 + 1 →
      C r = 0 → FillFree G C → PileShape G r C →
      (∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W) →
      (∀ D, InRange G (piRooted G c r 1) D → mass G D < mass G C → Delivers G D r 2) →
      Delivers G C r 2

theorem rigid_of_piles (h : LeanPiles) : LeanRigid := by
  intro V _ G c r d k pn C f q ff min
  apply Classical.byContradiction
  intro no
  have up := (piRooted_spec G c r 1).1
  have e := mass_eq_two_pairSum_add_odd G C
  have cost : ∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W := by
    intro W le win
    have := light up le win no
    omega
  have co : Costly G r C := fun W le win => by have := cost W le win; omega
  exact no (h V G c r d k pn C f q (costly_root co) ff (pile_shape d co ff) cost min)

/-- **Exact form of the remaining dense-law obligation.** -/
theorem lean_iff_small_and_piles : LeanDense ↔ LeanSmall ∧ LeanPiles :=
  ⟨fun h => ⟨(lean_iff_small_and_rigid.1 h).1,
    fun V _ G c r d k pn C f q _ ff _ _ min =>
      (lean_iff_small_and_rigid.1 h).2 V G c r d k pn C f q ff min⟩,
   fun h => lean_of_small_and_rigid h.1 (rigid_of_piles h.2)⟩

theorem wide_of_small_and_piles (small : LeanSmall) (piles : LeanPiles) : Wide :=
  wide_of_small_and_rigid small (rigid_of_piles piles)

theorem goal_of_small_piles_core5 (small : LeanSmall) (piles : LeanPiles) (core : Core5) : Goal :=
  goal_of_wide_and_core5 (wide_of_small_and_piles small piles) core
end Seven
#print axioms Seven.pile_shape
#print axioms Seven.lean_iff_small_and_piles
#print axioms Seven.wide_of_small_and_piles
#print axioms Seven.goal_of_small_piles_core5
