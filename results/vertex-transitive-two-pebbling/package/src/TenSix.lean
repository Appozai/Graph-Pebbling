import TenExtended
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

theorem light_outer (c : Connected G) (d : Within G r) (wide : Wide G r)
    (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (h : ∀ x, Outer G r x → B x ≤ 2) : Delivers G B r 2 := by
  obtain ⟨F⟩ := exists_frame d
  exact paid_solves c wide F s (fun _ m => light_paid F m (fun x o _ => h x o))

omit [DecidableEq V] in
theorem alternate (tr : TransitiveAt G r) (wide : Wide G r) {x y : V}
    (ox : Outer G r x) (my : Mid G r y) (xy : G.adj x y) : Fork G r x y := by
  obtain ⟨b,yb,br⟩ := my.2.2
  obtain ⟨e,b0⟩ := tr b
  have m : Mid G r (e.toFun x) := by
    rw [← b0]
    refine ⟨?_,?_,e.toFun y,e.map_adj xy,e.map_adj yb⟩
    · intro h
      have a := congrArg e.invFun h
      rw [e.left_inv,e.left_inv] at a
      exact ox.2.1 (a.symm ▸ br)
    · intro h
      have a := e.inv_adj h
      rw [e.left_inv,e.left_inv] at a
      exact ox.2.2 ⟨b,a,br⟩
  obtain ⟨u,xu,ur,ne⟩ := wide _ m (e.toFun y)
  rw [← b0] at ur
  have a := e.inv_adj xu
  have j := e.inv_adj ur
  rw [e.left_inv] at a j
  exact ⟨e.invFun u,b,fun h => ne (by rw [← h,e.right_inv]),a,j,yb,br⟩

theorem wide_failure (c : Connected G) (tr : TransitiveAt G r) (d : Within G r) (wide : Wide G r)
    (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    ∃ C, 2*piK G c 1 + 1 ≤ mass G C + supportSize G C ∧ ¬ Delivers G C r 2 ∧
      Packed G C ∧ (∃ x, Outer G r x ∧ 3 ≤ C x) ∧
      zeroCount G C + (piK G c 1 - G.order) ≤ 4 ∧ pairSum G C ≤ 9 := by
  obtain ⟨C,sc,no,pack⟩ := minimal_failure c s bad
  have p := piRooted_le_piK G c r 1
  have n := piRooted_ge_order G c r
  have u := support_zero_sum G C
  have t : mass G C < piRooted G c r 1 + 6 := by
    apply Nat.lt_of_not_ge
    intro big
    have cost : NoSix G r C := fun W l w => by
      have := cheap_forbidden c no W l w
      omega
    obtain ⟨F⟩ := exists_frame d
    apply no
    apply paid_solves c wide F sc
    intro y my
    apply fork_paid F cost pack _ my
    intro x ox _ ax
    have e := (F.outer x ox).1
    rw [ax] at e
    exact alternate tr wide ox my e
  have heavy : ∃ x, Outer G r x ∧ 3 ≤ C x := by
    apply Classical.byContradiction
    intro h
    exact no (light_outer c d wide sc (fun x ox => by
      have l : ¬ 3 ≤ C x := fun v => h ⟨x,ox,v⟩
      omega))
  have a : pairSum G C + supportSize G C ≤ mass G C := by
    rw [support_count]
    unfold pairSum mass
    rw [← total_add]
    apply total_le_total
    intro v _
    split <;> omega
  exact ⟨C,sc,no,pack,heavy,by omega,by omega⟩

theorem wide_five (c : Connected G) (tr : TransitiveAt G r) (d : Within G r) (wide : Wide G r)
    {k : Nat} (conn : IsKConnected G k) (high : 5 ≤ k + (piK G c 1 - G.order)) :
    HasGlobal2PP G c := by
  apply (one_root_iff c r tr).mpr
  intro B s
  apply Classical.byContradiction
  intro bad
  obtain ⟨C,sc,no,_,_,z,_⟩ := wide_failure c tr d wide s bad
  have h := (ordinary_holes c conn sc no).1
  omega

theorem degree_six (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (wide : Wide G r) (degree : 7 ≤ TenAtoms.width G r) : HasGlobal2PP G c := by
  have a := width_le_order G r
  have k : IsKConnected G 5 := TenAtoms.connected_of_width c tr (by omega) (by omega)
  exact wide_five c tr d wide k (by omega)
end TenNext
#check TenNext.light_outer
#check TenNext.wide_failure
#check TenNext.wide_five
#check TenNext.degree_six
#print axioms TenNext.light_outer
#print axioms TenNext.alternate
#print axioms TenNext.wide_failure
#print axioms TenNext.wide_five
#print axioms TenNext.degree_six
