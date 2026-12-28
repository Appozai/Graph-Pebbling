import SmallBound
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.SmallPrice
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v g : V}
  {B : Board V} {c : Connected G} {T U : V → Prop}

theorem donor (c : Connected G) (w : Prism.Within G r) (p : piRooted G c r 1 ≤ 9)
    (B : Board V) (l : 2*piRooted G c r 1≤mass G B+2) (o : 4≤oddCount G B) :
    Delivers G B r 2 := by
  apply Classical.byContradiction; intro no
  exact Stock.impossible ⟨⟨no,by omega⟩,l,Or.inl o⟩ w p

theorem vertical (c : Connected G) (r : V) (C : Board (V × Fin 2))
    (enough : piRooted G c r 1 ≤ mass G (fibre C 0)+pairSum G (fibre C 1)) :
    Solves (Cart G K2Graph) C (r,0) := by
  have edge : K2Graph.adj 1 0 := show (1:Fin 2) ≠ 0 by decide
  obtain ⟨D,u,l,_⟩ := reach_sweep_fibre G K2Graph edge C
  have m := mass_mono G l; rw [mass_add] at m
  obtain ⟨A,v,s⟩ := (piRooted_spec G c r 1).1 (fibre D 0) (Nat.le_trans enough m)
  obtain ⟨E,t,j,_⟩ := reach_lift_fibre G K2Graph 0 v D rfl
  exact ⟨_,reach_trans u t,by have := congrFun j r; unfold fibre at this; omega⟩

theorem cross (C : Board (V × Fin 2)) (k : Delivers G (fibre C 1) r 2) :
    Solves (Cart G K2Graph) C (r,0) := by
  obtain ⟨_,v,s⟩ := k
  obtain ⟨E,t,j,_⟩ := reach_lift_fibre G K2Graph 1 v C rfl
  have m : Delivers (Cart G K2Graph) C (r,1) 2 :=
    ⟨E,t,by have := congrFun j r; unfold fibre at this; omega⟩
  exact send m (.inl ⟨rfl,show (1:Fin 2)≠0 by decide⟩) (by decide)

theorem receiver (c : Connected G) (w : Prism.Within G r) (p : piRooted G c r 1 ≤ 9)
    (C : Board (V × Fin 2)) (full : 2*piRooted G c r 1 ≤ mass (Cart G K2Graph) C)
    (a : mass G (fibre C 0)≤2) : Solves (Cart G K2Graph) C (r,0) := by
  rw [mass_cart_K2] at full
  by_cases e : piRooted G c r 1 ≤ mass G (fibre C 0)+pairSum G (fibre C 1)
  · exact vertical c r C e
  apply cross C; apply Classical.byContradiction; intro no
  have m := mass_eq_two_pairSum_add_odd G (fibre C 1)
  exact Stock.impossible ⟨⟨no,by omega⟩,by omega,by omega⟩ w p

theorem prism (c : Connected G) (w : Prism.Within G r) (conn : IsKConnected G 2)
    (p : piRooted G c r 1 ≤ 9 ∨ 13≤piRooted G c r 1)
    (C : Board (V × Fin 2)) (full : 2*piRooted G c r 1 ≤ mass (Cart G K2Graph) C)
    (a : mass G (fibre C 0)≤2) : Solves (Cart G K2Graph) C (r,0) := by
  rcases p with l|l
  · exact receiver c w l C full a
  exact Prism.receiver_two c w conn l C full a
end Prepub.SmallPrice
