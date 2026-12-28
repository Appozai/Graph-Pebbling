import ReserveConflict
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

/-- The obstruction depends only on the signed remaining stock. -/
theorem by_cuts (h : Connected G) (pos : 0 < mass G D) (cash : Priced h C D)
    (ok : ∀ (c : Cut G) (y z : V), y ≠ z → C y < D y → C z < D z →
      c.b y = false → c.b z = false →
      part G c.a (pairs (minus C D)) ≤ part G c.b (minus D C)) :
    CoversDist G C D := by
  apply Classical.byContradiction; intro bad
  obtain ⟨c,y,z,ne,a,b,i,j,gap⟩ := residual_gap h pos cash bad
  exact (Nat.not_le_of_gt gap) (ok c y z ne (by unfold minus at a; omega)
    (by unfold minus at b; omega) i j)

omit [DecidableEq V] in
theorem two_missed (q : Conflict G B E) :
    ∃ x y z, y ≠ z ∧ 2 ≤ B x ∧ 0 < E y ∧ 0 < E z ∧
      ¬ Near G x y ∧ ¬ Near G x z := by
  obtain ⟨c,y,z,ne,a,b,i,j,gap⟩ := q
  have p : 0 < part G c.a (pairs B) := Nat.lt_of_le_of_lt (Nat.zero_le _) gap
  obtain ⟨x,u⟩ := positive_site (G:=G) (B:=fun i => if c.a i then pairs B i else 0) p
  cases f : c.a x
  · simp [f] at u
  simp [pairs,f] at u
  exact ⟨x,y,z,ne,by omega,a,b,not_near f i,not_near f j⟩

theorem cover_near (h : Connected G) (pos : 0 < mass G D) (cash : Priced h C D)
    (ok : ∀ x y z, D x + 2 ≤ C x → C y < D y → C z < D z → y ≠ z →
      Near G x y ∨ Near G x z) :
    CoversDist G C D := by
  apply Classical.byContradiction; intro bad
  obtain ⟨x,y,z,ne,m,a,b,i,j⟩ := two_missed (residual_gap h pos cash bad)
  unfold minus at m a b
  exact (ok x y z (by omega) (by omega) (by omega) ne).elim i j

def DominatingPairs (G : Graph V) (D : Board V) :=
  ∀ x y z, 0 < D y → 0 < D z → y ≠ z → Near G x y ∨ Near G x z

/-- Only stacked prices at requested sites enter this comparison. -/
theorem local_price (h : Connected G) (pos : 0 < mass G D) (ok : DominatingPairs G D)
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
    exact cover_near h pos (fun i hi => by have := price i hi; omega)
      (fun x i j _ a b ne => ok x i j (by omega) (by omega) ne)
  omega

theorem strong_dominating (h : Connected G) (pos : 0 < mass G D)
    (ok : DominatingPairs G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  local_price h pos ok _ (fun i _ => piRooted_le_piK G h i _)

end Prepub.Reserve
