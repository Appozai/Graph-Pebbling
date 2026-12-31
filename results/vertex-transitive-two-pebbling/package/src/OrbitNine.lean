import OrbitEven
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

theorem Cells.wide_even (f : Cells G m a k) (tr : TransitiveAt G r)
    (even : a + 2*k = 2*width G r) (deg : k+2 ≤ width G r) : Wide G r := by
  intro u mid b
  obtain ⟨w,e,n⟩ := mid.2.2
  have low := f.shared_even tr even deg (.inr e) (.inr (G.symm n))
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

theorem thin_nine (c : Connected G) (tr : TransitiveAt G r)
    (thin : ¬ Wide G r) (size : n ≤ 9) (deg : n+1 ≤ width G r) (s : Sep G A C) :
    n ≤ sites G (gap A C) := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨m,a,f,X,Y,t⟩ := choose s
  have := size_gap s
  have := f.upper s
  have p := cells c tr f t
  have := p.sep
  have := narrow tr thin f t
  have l : 3 ≤ a := by omega
  have v := separator_divides c tr f t
  by_cases three : a = 3
  · have k : G.order-m = 6 := by
      rw [three] at v
      omega
    exact thin (p.wide tr (by omega) (by omega) (by omega))
  exact thin (p.wide_even tr (by omega) (by omega))

theorem connected_nine (c : Connected G) (tr : TransitiveAt G r)
    (thin : ¬ Wide G r) (size : n ≤ 9) (degree : n+1 ≤ width G r) : IsKConnected G n := by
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
  have := thin_nine c tr thin size degree s
  omega


theorem degree_plus_price (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (size : n ≤ 9) (deg : 7 ≤ width G r) (l : n+1 ≤ width G r)
    (high : 10 ≤ n + (piK G c 1 - G.order)) : HasGlobal2PP G c := by
  by_cases w : Wide G r
  · exact degree_six c tr d w deg
  exact diameter_three_ten c (all_centers tr d) (connected_nine c tr w size l) high

theorem nine_residue (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (no : ¬ HasGlobal2PP G c) :
    width G r = 10 ∧ IsKConnected G 9 ∧ piK G c 1 = G.order := by
  have lo := piRooted_ge_order G c r
  have hi := piRooted_le_piK G c r 1
  have n : ¬ 11 ≤ width G r := fun h => no (degree_ten c tr d h)
  have conn := connected_nine (n:=9) c tr (fun w => no (degree_six c tr d w (by omega))) (by decide) deg
  have p : ¬ 10 ≤ 9 + (piK G c 1 - G.order) :=
    fun h => no (diameter_three_ten c (all_centers tr d) conn h)
  exact ⟨by omega,conn,by omega⟩
end TenCross
#check TenCross.connected_nine
#check TenCross.degree_plus_price
#check TenCross.nine_residue
#print axioms TenCross.connected_nine
#print axioms TenCross.degree_plus_price
#print axioms TenCross.nine_residue
