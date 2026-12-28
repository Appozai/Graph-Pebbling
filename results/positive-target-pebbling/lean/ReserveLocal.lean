import ReserveRemainder
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

/-- Examine only two different requests missed by both pair locations.
    Pair locations may coincide. -/
def Safe (G : Graph V) (C D : Board V) : Prop :=
  ∀ x z y w, 2 ≤ C x → 2 ≤ C z → 0 < D y → 0 < D w → y ≠ w →
    ¬ Near G x y → ¬ Near G x w → ¬ Near G z y → ¬ Near G z w → Together G y x z

def Aligned (G : Graph V) (D : Board V) : Prop :=
  ∀ x z y w, 0 < D y → 0 < D w → y ≠ w →
    ¬ Near G x y → ¬ Near G x w → ¬ Near G z y → ¬ Near G z w → Together G y x z

theorem local_play (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (empty : ∀ i, 0 < D i → C i = 0)
    (safe : Safe G C D) : CoversDist G C D := by
  obtain ⟨Q,L,R,E,src,dem,eq,play,far⟩ := maximal G (pairs C) D
  by_cases many : spread E
  · obtain ⟨i,j,ij,pi,pj⟩ := many
    have pair (x : V) (p : 0 < R x) : 2 ≤ C x := by
      have := congrFun src x; simp only [pairs,addBoard] at this; omega
    have req (x : V) (p : 0 < E x) : 0 < D x := by
      have := congrFun dem x; simp only [addBoard] at this; omega
    have both : Joint G R E := by
      intro x z y a b u
      obtain ⟨w,p,ne⟩ : ∃ w, 0 < E w ∧ y ≠ w := by
        by_cases f : y = i
        · exact ⟨j,pj,f.symm ▸ ij⟩
        exact ⟨i,pi,f⟩
      exact safe x z y w (pair _ a) (pair _ b) (req _ u) (req _ p) ne
        (far x y a u) (far x w a p) (far z y b u) (far z w b p)
    have r := remainder h pos cash empty src dem eq both
    rw [dem]; refine coversDist_mono G ?_ (coversDist_add G play r)
    intro x; have := congrFun src x
    simp only [pairs,spare,scale,addBoard] at *; omega
  refine single_rest h pos cash empty dem ?_ eq play many
  intro i; rw [src]; exact Nat.le_add_right _ _

theorem cover_local (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (safe : Safe G (minus C D) (minus D C)) :
    CoversDist G C D := by
  apply Classical.byContradiction; intro bad
  obtain ⟨a,b,c,d⟩ := disjoint_reduction h pos cash bad
  exact d (local_play h b a c safe)

/-- Only stacked prices at requested sites enter this comparison. -/
theorem aligned_price (h : Connected G) (pos : 0 < mass G D) (ok : Aligned G D)
    (P : Nat) (price : ∀ y, 0 < D y → piRooted G h y (mass G D) ≤ P) :
    piDist G h D + supportSize G D ≤ P + 1 := by
  obtain ⟨y,hy⟩ := positive_site pos
  have low : supportSize G D ≤ P := by
    have q := price y hy
    have a : piRooted G h y 1 ≤ piRooted G h y (mass G D) := by
      apply piRooted_le_of_upper
      intro A m; obtain ⟨F,w,g⟩ := (piRooted_spec G h y _).1 A m
      exact ⟨F,w,by omega⟩
    have := GraphPebbling.PaperD.piRooted_ge_order G h y
    have := (TargetSaving.size G D pos).2.1
    omega
  have high : piDist G h D ≤ P+1-supportSize G D := by
    apply piDist_le_of_upper
    intro C money
    exact cover_local h pos (fun i hi => by have := price i hi; omega)
      (fun x z i j _ _ a b ne => ok x z i j (by unfold minus at a; omega)
        (by unfold minus at b; omega) ne)
  omega

theorem strong_aligned (h : Connected G) (pos : 0 < mass G D)
    (ok : Aligned G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  aligned_price h pos ok _ (fun i _ => piRooted_le_piK G h i _)

end Prepub.Reserve
