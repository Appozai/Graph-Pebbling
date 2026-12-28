import BridgeSeven
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

open GraphPebbling.PaperG
variable {W : Type} [DecidableEq W] {H : Graph W}

noncomputable def setIso (J : KneserSets H A k) : GraphIso G H := by
  let s x := J.full (K.set x) (K.bit x) (K.size x)
  let t y := K.full (J.set y) (J.bit y) (J.size y)
  let f x := Classical.choose (s x)
  let p y := Classical.choose (t y)
  have u x : J.set (f x)=K.set x := Classical.choose_spec (s x)
  have v y : K.set (p y)=J.set y := Classical.choose_spec (t y)
  exact {
    toFun := f
    invFun := p
    left_inv := fun x => K.inj _ _ ((v _).trans (u x))
    right_inv := fun y => J.inj _ _ ((u _).trans (v y))
    map_adj := fun {x y} a => by rw [J.edge,u,u];exact (K.edge x y).mp a
    inv_adj := fun {x y} a => by rw [K.edge,v,v];exact (J.edge x y).mp a
  }

theorem transport_zero (e : GraphIso G H) (c : Connected H) (u : HasUpperPrice H H.order)
    (v : W) : Connected G ∧ HasExactPrice G G.order ∧ ∀ r, HasExactRootedPrice G r 1 G.order := by
  have a : Connected G := by
    intro x y
    obtain ⟨d,w⟩ := c (e.toFun x) (e.toFun y)
    have l := e.symm.map_walkLen w
    simp only [GraphIso.symm,e.left_inv] at l
    exact ⟨d,l⟩
  have eq : H.order=G.order := by
    have p := e.mapBoard_mass (fun _ => 1)
    change mass H (fun _ => 1)=mass G (fun _ => 1) at p
    simpa only [mass,total_const,Nat.mul_one,Graph.order] using p
  have upper : HasUpperPrice G G.order := by
    intro r B m
    have s := u (e.toFun r) (e.mapBoard B) (by rw [eq,e.mapBoard_mass];exact m)
    have b := e.symm.map_delivers s
    have h : e.symm.mapBoard (e.mapBoard B)=B := by
      funext x;simp [GraphIso.mapBoard,GraphIso.symm,e.left_inv]
    rw [h,show e.symm.toFun (e.toFun r)=r from e.left_inv _] at b
    exact b
  have exactAt (r : V) : piRooted G a r 1=G.order ∧ piK G a 1=G.order := by
    have := piRooted_ge_order G a r
    have := piRooted_le_piK G a r 1
    have := piK_le_of_upper G a 1 upper
    omega
  refine ⟨a,?_,?_⟩
  · rw [←(exactAt (e.invFun v)).2];exact piK_spec G a 1
  intro r;rw [←(exactAt r).1];exact piRooted_spec G a r 1

theorem triple_model (t : A.order=7) : Nonempty (KneserSets K73Graph A 3) := by
  obtain ⟨f,i,j⟩ := numbering A t
  refine ⟨⟨tripleOn f,?_,three_mass A f,tripleFull i j,three_inj i,three_edge i j⟩⟩
  intro a u;obtain ⟨w,rfl⟩ := j u;rw [tripleValue i];split <;> omega

include K in
theorem kneser_three (bound : 5*k ≤ 2*A.order+1) (pos : 1 ≤ k) :
    Connected G ∧ HasExactPrice G G.order ∧ ∀ r, HasExactRootedPrice G r 1 G.order := by
  by_cases e : k ≠ 3 ∨ A.order ≠ 7
  · exact border K bound pos e
  have t : k=3 := by omega
  subst k
  obtain ⟨J⟩ := triple_model (A:=A) (by omega)
  exact transport_zero (setIso K J) K73Graph_connected_and_diam3.1
    (by rw [K73Graph_order];exact K73_upper_35) R0
end Prepub.Paired
