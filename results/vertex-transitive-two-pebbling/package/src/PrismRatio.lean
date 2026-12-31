import PrismObstruction
open GraphPebbling.Core GraphPebbling.PaperD PrismObstruction
namespace PrismRatio
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {κ : Nat}
variable {C : Board (V × Fin 2)}

/-- The two inequalities use different plays on the initial stock. -/
theorem both_sweeps (c : Connected G) (bad : ¬ Solves (Cart G K2Graph) C (r,0)) :
    mass G (fibre C 0) + pairSum G (fibre C 1) < piRooted G c r 1 ∧
    mass G (fibre C 1) + pairSum G (fibre C 0) < piRooted G c r 2 := by
  constructor
  · have h : ¬ Solves G (addBoard (fibre C 0) (halfFloor (fibre C 1))) r :=
      fun s => bad (receive (.refl _) s)
    have a := piRooted_gt_of_fail G c r 1 h
    rw [mass_add] at a
    exact a
  have e : K2Graph.adj 0 1 := show (0 : Fin 2) ≠ 1 by decide
  obtain ⟨D,w,l,_⟩ := reach_sweep_fibre G K2Graph e C
  have h : ¬ Delivers G (addBoard (fibre C 1) (halfFloor (fibre C 0))) r 2 := by
    intro p
    obtain ⟨E,v,b⟩ := cross (delivers_mono _ l p)
    exact bad ⟨E,reach_trans w v,b⟩
  have a := piRooted_gt_of_fail G c r 2 h
  rw [mass_add] at a
  exact a

/-- The order pays two units per unit above the conjectured price,
    plus the slack in the two-pebble price, receiver pairs and even donor sites. -/
theorem loss_budget (c : Connected G) (bad : ¬ Solves (Cart G K2Graph) C (r,0))
    (full : 2*piRooted G c r 1 ≤ mass (Cart G K2Graph) C) :
    IsOdd2PPFailure G r (piRooted G c r 1) (fibre C 1) ∧
    2 * (mass (Cart G K2Graph) C + 1 - 2*piRooted G c r 1) + 1 +
      (2*piRooted G c r 1 - piRooted G c r 2) + pairSum G (fibre C 0) +
      zeroCount G (fibre C 1) + evenPileCount G (fibre C 1) ≤ G.order := by
  obtain ⟨a,b⟩ := both_sweeps c bad
  have d := mass_eq_two_pairSum_add_odd G (fibre C 1)
  have z := odd_zero_evenPile_sum G (fibre C 1)
  have t := piRooted_mul_le G c r 2
  rw [mass_cart_K2] at full ⊢
  exact ⟨⟨fun s => bad (cross s),by omega⟩,by omega⟩

theorem connected_budget (c : Connected G) (k : 1 ≤ κ) (con : IsKConnected G κ)
    (bad : ¬ Solves (Cart G K2Graph) C (r,0))
    (full : 2*piRooted G c r 1 ≤ mass (Cart G K2Graph) C) :
    2 * (mass (Cart G K2Graph) C + 1 - 2*piRooted G c r 1) + 1 +
      (2*piRooted G c r 1 - piRooted G c r 2) + pairSum G (fibre C 0) +
      κ + evenPileCount G (fibre C 1) ≤ G.order := by
  obtain ⟨f,h⟩ := loss_budget c bad full
  have l := (thm_connectivity_hole_bound G c κ k con r _ (Nat.le_refl _) _ f).1
  omega

theorem price_bound (c : Connected G) (k : 1 ≤ κ) (con : IsKConnected G κ) (r : V) :
    piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1 ≤
      2*piRooted G c r 1 + (G.order - κ - 1 - (2*piRooted G c r 1 - piRooted G c r 2))/2 := by
  apply piRooted_le_of_upper
  intro D m
  apply Classical.byContradiction
  intro bad
  have := connected_budget c k con (C:=D) (r:=r) bad (by omega)
  omega

theorem any_root (c : Connected G) (r : V) :
    2*piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1 <
      5*piRooted G c r 1 := by
  have bound : piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1 ≤
      2*piRooted G c r 1 + (G.order-2)/2 := by
    apply piRooted_le_of_upper
    intro D m
    apply Classical.byContradiction
    intro bad
    obtain ⟨f,h⟩ := loss_budget c (C:=D) (r:=r) bad (by omega)
    have := (thm_odd2pp_failure_structure_part3 _ c r _ (Nat.le_refl _) _ f).2.1
    omega
  have a := piRooted_ge_order G c r
  have b : 0 < G.order := List.length_pos_of_mem (G.complete r)
  omega

def flip (i : Fin 2) : Fin 2 := if i=0 then 1 else 0
theorem involution : ∀ i, flip (flip i) = i := by decide

def exchange (G : Graph V) : GraphIso (Cart G K2Graph) (Cart G K2Graph) := by
  let f (x : V × Fin 2) := (x.1,flip x.2)
  have h (x) : f (f x) = x := by simp [f,involution]
  have a {x y} (e : (Cart G K2Graph).adj x y) : (Cart G K2Graph).adj (f x) (f y) := by
    rcases e with ⟨l,m⟩|⟨l,m⟩
    · refine .inl ⟨l,?_⟩
      change flip x.2 ≠ flip y.2
      intro eq
      exact m (by simpa only [involution] using congrArg flip eq)
    exact .inr ⟨congrArg flip l,m⟩
  exact ⟨f,f,h,h,a,a⟩

theorem global (c : Connected G) (x : V) :
    2*piK (Cart G K2Graph) (Cart_connected c edge_connected) 1 < 5*piK G c 1 := by
  let a := Cart_connected c edge_connected
  have t := piRooted_ge_order _ c x
  have u := piRooted_le_piK _ c x 1
  have pos : 0 < G.order := List.length_pos_of_mem (G.complete x)
  by_cases d : piK (Cart G K2Graph) a 1 = 0
  · rw [d]; omega
  obtain ⟨⟨v,i⟩,D,size,no⟩ := (piK_spec _ a 1).2 (by omega)
  have lo : mass (Cart G K2Graph) D < piRooted (Cart G K2Graph) a (v,0) 1 := by
    by_cases e : i = 0
    · subst i; exact piRooted_gt_of_fail _ a _ _ no
    have ei : i=1 := by omega
    subst i
    let f := exchange G
    have bad : ¬ Delivers (Cart G K2Graph) (f.mapBoard D) (v,0) 1 := by
      intro h
      have b := f.symm.map_delivers h
      have eq : f.symm.mapBoard (f.mapBoard D) = D := by
        funext j; change D (f.invFun (f.toFun j)) = D j
        rw [f.left_inv]
      rw [eq] at b
      exact no b
    rw [←f.mapBoard_mass D]
    exact piRooted_gt_of_fail _ a _ _ bad
  have l := any_root c v
  have r := piRooted_le_piK _ c v 1
  omega
end PrismRatio
