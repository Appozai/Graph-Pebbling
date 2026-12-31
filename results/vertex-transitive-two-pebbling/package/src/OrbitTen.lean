import OrbitFork
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

set_option maxHeartbeats 2500000

theorem Dense.cover (f : Dense G m a k) (tr : TransitiveAt G r) (d : Within G r) :
    FlexCover G r (fun _ => False) := by
  intro x o
  obtain ⟨y,xy,my⟩ := outer_nbr d o
  obtain ⟨b,yb,br⟩ := my.2.2
  exact f.flex tr o xy yb br

theorem dense_or_ten (c : Connected G) (tr : TransitiveAt G r)
    (degree : 11 ≤ width G r) (thin : ¬ Wide G r)
    (no : ¬ IsKConnected G 10) :
    ∃ m, Dense G m 3 9 := by
  have order := width_le_order G r
  apply Classical.byContradiction; intro bad
  apply no
  refine ⟨by omega,?_⟩
  intro S len u v hu hv
  apply Classical.byContradiction
  intro off
  let P : V → Prop := fun x => WalkAvoid G S u x
  let Q : V → Prop := fun x => x ∉ S ∧ ¬ P x
  have s : Sep G P Q := by
    refine ⟨⟨u,.refl hu⟩,⟨v,hv,off⟩,?_⟩
    intro x y hx hy
    exact ⟨fun e => hy.2 (e ▸ hx),fun e =>
      hy.2 (walkAvoid_symm (.step hy.1 (G.symm e) (walkAvoid_symm hx)))⟩
  have h : sites G (gap P Q) ≤ sites G (fun x => x ∈ S) := sites_mono fun x hx =>
    Classical.byContradiction fun j => hx.2 ⟨j,hx.1⟩
  have := sites_list (G:=G) S
  have := size_gap s
  obtain ⟨m,a,f,X,Y,t⟩ := choose s
  have := f.upper s
  have p := cells c tr f t
  have := p.sep
  have := narrow tr thin f t
  have k : G.order-m = 9 := by omega
  have l : 3 ≤ a := by omega
  have v := separator_divides c tr f t
  rw [k] at v p
  have eq : a=3 := by
    by_cases j : a=4
    · rw [j] at v; exact absurd v (by decide)
    omega
  rw [eq] at p
  exact bad ⟨m,p,by decide,fun x => by rw [regular tr]; omega⟩

theorem degree_ten (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (degree : 11 ≤ width G r) : HasGlobal2PP G c := by
  by_cases w : Wide G r
  · exact degree_six c tr d w (by omega)
  by_cases conn : IsKConnected G 10
  · exact diameter_three_ten c (all_centers tr d) conn (by omega)
  obtain ⟨m,f⟩ := dense_or_ten c tr degree w conn
  have zero : sites G (fun _ => False) = 0 := total_zero_of_all_zero fun v _ => by simp
  exact flexible_nine c tr d (by omega) _ (f.cover tr d) (by omega)

theorem reduced_order (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (no : ¬ HasGlobal2PP G c) : G.order ≤ 658 := by
  by_cases n : 10+1 ≤ G.order
  case neg => omega
  have fail : ¬ IsKConnected G 10 := fun h => no (diameter_three_ten c (all_centers tr d) h (by omega))
  obtain ⟨m,a,f,k,_,_⟩ := find_cut c tr n fail
  have := f.pos
  have := f.sep
  by_cases one : a=1
  · have h := f.moore r (q:=8) (D:=3) (by omega) d
    rw [show geom 8 3 = 73 by decide] at h; omega
  have h := f.moore r (q:=4) (D:=3) (by omega) d
  rw [show geom 4 3 = 21 by decide] at h; omega

end TenCross
#check TenCross.diameter_three_ten
#check TenCross.degree_ten
#check TenCross.reduced_order
#print axioms TenCross.degree_ten
#print axioms TenCross.reduced_order
