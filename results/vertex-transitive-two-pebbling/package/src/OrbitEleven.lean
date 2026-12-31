import OrbitBalance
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

theorem Cells.wide (f : Cells G m a k) (tr : TransitiveAt G r)
    (few : k < 3*a) (odd : a % 2 = 1) (deg : k+2 ≤ width G r) : Wide G r := by
  intro u mid b
  obtain ⟨w,e,n⟩ := mid.2.2
  have low := f.common tr few odd (Link.edge (G.symm e)) (Link.edge n)
  apply Classical.byContradiction; intro bad
  have high : sites G (fun v => N G u v ∧ N G r v) ≤ 1 := by
    rw [← sites_eq (G:=G) b]
    apply sites_mono
    rintro v ⟨k,z⟩
    rcases k with i | i <;> rcases z with y | y
    · exact (mid.1 (i.symm.trans y)).elim
    · exact (mid.2.1 (i ▸ G.symm y)).elim
    · exact (mid.2.1 (y ▸ i)).elim
    exact Classical.byContradiction fun ne => bad ⟨v,i,G.symm y,ne⟩
  omega

theorem thin_eleven (c : Connected G) (tr : TransitiveAt G r)
    (thin : ¬ Wide G r) (deg : 12 ≤ width G r) (s : Sep G A C) :
    11 ≤ sites G (gap A C) := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨m,a,f,X,Y,t⟩ := choose s
  have := size_gap s
  have := f.upper s
  have p := cells c tr f t
  have := p.sep
  have := narrow tr thin f t
  have k : G.order-m = 10 := by omega
  have l : 3 ≤ a := by omega
  have v := separator_divides c tr f t
  rw [k] at v
  have aa : a = 5 := by
    have alt : a=3 ∨ a=4 ∨ a=5 := by omega
    rcases alt with i|i|i
    · rw [i] at v; exact absurd v (by decide)
    · rw [i] at v; exact absurd v (by decide)
    exact i
  exact thin (p.wide tr (by omega) (by omega) (by omega))

theorem connected_eleven (c : Connected G) (tr : TransitiveAt G r)
    (thin : ¬ Wide G r) (degree : 12 ≤ width G r) : IsKConnected G 11 := by
  have := width_le_order G r
  refine ⟨by omega,?_⟩
  intro S len u v hu hv
  apply Classical.byContradiction
  intro bad
  let P : V → Prop := fun x => WalkAvoid G S u x
  let Q : V → Prop := fun x => x ∉ S ∧ ¬ P x
  have s : Sep G P Q := by
    refine ⟨⟨u,.refl hu⟩,⟨v,hv,bad⟩,?_⟩
    intro x y hx hy
    exact ⟨fun e => hy.2 (e ▸ hx),fun e =>
      hy.2 (walkAvoid_symm (.step hy.1 (G.symm e) (walkAvoid_symm hx)))⟩
  have h : sites G (gap P Q) ≤ sites G (fun x => x ∈ S) := sites_mono fun x hx =>
    Classical.byContradiction fun j => hx.2 ⟨j,hx.1⟩
  have := sites_list (G:=G) S
  have := thin_eleven c tr thin degree s
  omega

theorem degree_eleven (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (degree : 12 ≤ width G r) : HasGlobal2PP G c := by
  by_cases w : Wide G r
  · exact degree_six c tr d w (by omega)
  exact diameter_three c (all_centers tr d) (connected_eleven c tr w degree) (by omega)

end TenCross
#check TenCross.Cells.wide
#check TenCross.connected_eleven
#check TenCross.degree_eleven
#print axioms TenCross.Cells.wide
#print axioms TenCross.connected_eleven
#print axioms TenCross.degree_eleven
