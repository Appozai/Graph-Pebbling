import ReserveLocal
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {Q L R P : Board V}

def Best (G : Graph V) (Q L R E : Board V) : Prop :=
  ∀ T W U H : Board V, addBoard Q R = addBoard T U → addBoard L E = addBoard W H →
    mass G T = mass G W → CoversDist G (scale 2 T) W → mass G E ≤ mass G H

theorem best_plan (G : Graph V) (P D : Board V) :
    ∃ Q L R E, P = addBoard Q R ∧ D = addBoard L E ∧ mass G Q = mass G L ∧
      CoversDist G (scale 2 Q) L ∧ Best G Q L R E := by
  let f (n : Nat) := ∃ Q L R E, P = addBoard Q R ∧ D = addBoard L E ∧
      mass G Q = mass G L ∧ CoversDist G (scale 2 Q) L ∧ mass G E = n
  obtain ⟨Q,L,R,E,a,b,c,d,_⟩ := maximal G P D
  obtain ⟨n,⟨Q,L,R,E,a,b,c,d,e⟩,least⟩ := nat_least f ⟨_,Q,L,R,E,a,b,c,d,rfl⟩
  refine ⟨Q,L,R,E,a,b,c,d,?_⟩
  intro T W U H p q r s
  exact Nat.le_of_not_gt fun l => least _ (e ▸ l)
    ⟨T,W,U,H,a.trans p,b.trans q,r,s,rfl⟩

theorem add_direct (p : CoversDist G (scale 2 Q) L) (a : Near G x y) :
    CoversDist G (scale 2 (addBoard Q (single x 1))) (addBoard L (single y 1)) := by
  rw [double_join,show scale 2 (single x 1) = single x 2 by
    funext i; by_cases l:i=x <;> simp [scale,single,l]]
  exact coversDist_add G p (one_pair a)

theorem best_far (best : Best G Q L R E) (eq : mass G Q = mass G L)
    (play : CoversDist G (scale 2 Q) L) (p : 0 < R x) (u : 0 < E y) :
    ¬ Near G x y := by
  intro n
  have m := best _ _ (decAt R x) (decAt E y)
    (by funext i; have := refund p i; simp only [addBoard]; omega)
    (by funext i; have := refund u i; simp only [addBoard]; omega)
    (by rw [mass_add,mass_add,mass_single,mass_single,eq]) (add_direct play n)
  have := mass_decAt G u; omega

/-- Outside each two distinct requests, there is at most one common
    nonneighbor. The condition only concerns requests in D. -/
def UniqueFar (G : Graph V) (D : Board V) : Prop :=
  ∀ x v y z, 0 < D y → 0 < D z → y ≠ z →
    ¬ Near G x y → ¬ Near G x z → ¬ Near G v y → ¬ Near G v z → v = x

/-- Only different sources require a common gate. -/
def DistinctAligned (G : Graph V) (D : Board V) : Prop :=
  ∀ x v y z, x ≠ v → 0 < D y → 0 < D z → y ≠ z →
    ¬ Near G x y → ¬ Near G x z → ¬ Near G v y → ¬ Near G v z → Together G y x v

def Sole (G : Graph V) (D : Board V) (x y : V) : Prop :=
  ∀ v w, 0 < D w → w ≠ y → ¬ Near G x w → ¬ Near G v w → ¬ Near G v y → v = x

omit [DecidableEq V] in
theorem sole_of_gap (ok : DistinctAligned G D) (p : 0 < D y)
    (g : ¬ Near G x y) (gap : ¬ Together G y x x) : Sole G D x y := by
  intro v w t ne a b c
  apply Classical.byContradiction; intro h
  obtain ⟨i,j,k,_⟩ := ok x v y w (Ne.symm h) p t (Ne.symm ne) g a c b
  exact gap ⟨i,j,k,k⟩

omit [DecidableEq V] in
theorem choice_of_two (a : Sole G D x y) (s : leBoard E D)
    (p : 0 < E y) (b : ∃ w, 0 < E w ∧ w ≠ y)
    (f : ∀ i, 0 < E i → ¬ Near G x i) (n : z ≠ x) :
    ∃ i, 0 < E i ∧ Near G z i := by
  obtain ⟨w,q,ne⟩ := b
  by_cases r : Near G z y
  · exact ⟨_,p,r⟩
  by_cases t : Near G z w
  · exact ⟨_,q,t⟩
  exact False.elim (n (a _ _ (Nat.lt_of_lt_of_le q (s _)) ne (f _ q) t r))

end Prepub.Reserve
