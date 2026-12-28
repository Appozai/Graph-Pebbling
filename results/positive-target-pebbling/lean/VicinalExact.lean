import VicinalLower
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

/-- Every requested vertex belongs to one class of true twins. -/
def Twins (G : Graph V) (D : Board V) :=
  ∀ x y, 0 < D x → 0 < D y → ∀ u, Near G u x → Near G u y

theorem below_twins (a : Twins G D) (p : 0 < D x) (q : 0 < D y) : Below G x y :=
  fun u e => a x y p q u (.inr e)

variable [DecidableEq V]

def flip (x y i : V) := if i=x then y else if i=y then x else i

theorem twice (x y i : V) : flip x y (flip x y i) = i := by
  by_cases a : i=x
  · subst i; by_cases b : y=x <;> simp [flip,b]
  by_cases b : i=y
  · subst i; simp [flip,a]
  simp [flip,a,b]

theorem flip_edge (a : Below G x y) (b : Below G y x) {i j : V}
    (e : G.adj i j) : G.adj (flip x y i) (flip x y j) := by
  by_cases l : x=y
  · subst y
    have q (u : V) : flip x x u = u := by by_cases p:u=x <;> simp [flip,p]
    rwa [q,q]
  have ne : i ≠ j := by rintro rfl; exact G.irrefl i e
  by_cases ix:i=x
  · subst i
    by_cases jy:j=y
    · subst j; simpa [flip,Ne.symm l] using G.symm e
    simpa [flip,jy,Ne.symm ne] using G.symm ((a j (G.symm e)).resolve_left jy)
  by_cases iy:i=y
  · subst i
    by_cases jx:j=x
    · subst j; simpa [flip,Ne.symm l] using G.symm e
    simpa [flip,Ne.symm l,jx,Ne.symm ne] using G.symm ((b j (G.symm e)).resolve_left jx)
  by_cases jx:j=x
  · subst j; simpa [flip,ix,iy] using (a i e).resolve_left iy
  by_cases jy:j=y
  · subst j; simpa [flip,ix,iy,Ne.symm l] using (b i e).resolve_left ix
  simpa [flip,ix,iy,jx,jy] using e

theorem same_price (h : Connected G) (a : Below G x y) (b : Below G y x) (t : Nat) :
    piRooted G h x t ≤ piRooted G h y t := by
  let e : GraphIso G G := ⟨flip x y,flip x y,twice x y,twice x y,flip_edge a b,flip_edge a b⟩
  apply piRooted_le_of_upper
  intro C m
  have q := (piRooted_spec G h y t).1 (e.mapBoard C) (by rwa [e.mapBoard_mass])
  have w := e.map_delivers q
  have p : e.toFun y = x := by
    change flip x y y = x
    by_cases s:y=x <;> simp [flip,s]
  rwa [p,show e.mapBoard (e.mapBoard C) = C by funext i; exact congrArg C (twice x y i)] at w

theorem exact_twins (h : Connected G) (tw : Twins G D) (p : 0 < D y) (out : D z = 0) :
    piDist G h D + supportSize G D = piRooted G h y (mass G D) + 1 := by
  have pos : 0 < mass G D := Nat.lt_of_lt_of_le p (le_total_of_mem (G.complete y))
  have chain : Chain G D := fun _ _ a b => .inl (below_twins tw a b)
  apply Nat.le_antisymm
  · exact chain_price h pos chain _ (fun i r =>
      same_price h (below_twins tw r p) (below_twins tw p r) _)
  exact local_lower h p out (fun i r => tw i y r p _ (.inl rfl)) (fun i r => below_twins tw r p)

end Prepub.Vicinal
