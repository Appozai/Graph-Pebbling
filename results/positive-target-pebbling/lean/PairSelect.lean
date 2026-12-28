import PairRoute
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {D A C : Board V}
    {a k : Nat} {y : V}

/-- The number of unused pairs allowed in a two-pair payment. -/
def Selects (G : Graph V) (y : V) (a : Nat) : Prop :=
  ∀ U : Board V, 2+a ≤ mass G U →
    ∃ W, leBoard W U ∧ mass G W = 2 ∧ Solves G (scale 2 W) y

def SelectsFor (G : Graph V) (D : Board V) (a : Nat) : Prop :=
  ∀ v, 0 < D v → Selects G v a

omit [DecidableEq V] in
theorem restricted (sel : SelectsFor G D a) (sub : leBoard A D) :
    SelectsFor G A a := fun i h => sel i (Nat.lt_of_lt_of_le h (sub i))

omit [DecidableEq V] in
theorem double_join (A B : Board V) :
    scale 2 (addBoard A B) = addBoard (scale 2 A) (scale 2 B) := by
  funext i; simp [scale,addBoard,Nat.mul_add]

theorem select_play (sel : SelectsFor G D a) (p : 2 * mass G D + a ≤ mass G A) :
    CoversDist G (scale 2 A) D := by
  induction n : mass G D using Nat.strongRecOn generalizing A D with
  | ind n ih =>
    by_cases z : mass G D = 0
    · exact noDemand _ _ z
    obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=D) (by omega)
    obtain ⟨E,e,s,b⟩ := take_pile G (B:=D) (x:=y) (a:=1) hy
    obtain ⟨W,w,g,k⟩ := sel y hy A (by omega)
    have := minus_mass G w
    have r := ih (mass G E) (by omega) (A:=minus A W) (restricted sel s) (by omega) rfl
    have j := coversDist_add G r (delivers_iff_coversDist_single.mp k)
    rw [←double_join,subtract w,←e] at j
    exact j

/-- Greedy payments are only needed while two or more requests remain.
    The final request may use all the initial spare pebbles. -/
theorem ordinary_reserve (h : Connected G) (sel : SelectsFor G D a)
    (stock : leBoard (scale 2 A) C) (enough : 2*mass G D ≤ mass G A)
    (extra : 2*mass G D+a ≤ mass G A+2)
    (price : piK G h (mass G D + k) ≤ mass G C + k*4) :
    CoversDist G C D := by
  induction n : mass G D using Nat.strongRecOn generalizing A C D k with
  | ind n ih =>
    by_cases z : mass G D = 0
    · exact noDemand _ _ z
    obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=D) (by omega)
    obtain ⟨E,e,s,b⟩ := take_pile G (B:=D) (x:=y) (a:=1) hy
    by_cases zero : mass G E = 0
    · obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=A) (by omega)
      have r : 2 ≤ C x := by have := stock x; unfold scale at this; omega
      rw [show mass G D + k = k+1 by omega] at price
      have w := last_hit h r price y
      have d : D = single y 1 := by
        rw [e]; funext i
        have := total_eq_zero_iff.mp zero i (G.complete i)
        simp [addBoard,this]
      rw [d]
      exact delivers_iff_coversDist_single.mp w
    obtain ⟨W,w,g,j⟩ := sel y hy A (by omega)
    have sub : leBoard (scale 2 W) C :=
      fun i => Nat.le_trans (Nat.mul_le_mul_left _ (w i)) (stock i)
    have l := minus_mass G w
    have m := minus_mass G sub
    rw [scale_mass,g] at m
    have q : leBoard (scale 2 (minus A W)) (minus C (scale 2 W)) := by
      intro i; have := stock i; simp only [scale,minus] at this ⊢; omega
    have d := ih (mass G E) (by omega) (k:=k+1) (restricted sel s)
      q (by omega) (by omega) (by
        rw [show mass G E+(k+1)=mass G D+k by omega]; omega) rfl
    have r := coversDist_add G d (delivers_iff_coversDist_single.mp j)
    rw [subtract sub,←e] at r
    exact r

end Prepub.Payment
