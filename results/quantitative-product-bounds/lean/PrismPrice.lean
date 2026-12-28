import PrismCross
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A sharp improvement of the strict mass condition in cheap_eleven.
    No rooted or global price assumption. -/
theorem cheap (d : Within G r) (c : IsKConnected G 2) (B : Board V)
    (l : 2*G.order ≤ mass G B+2) :
    ∃ A, leBoard A B ∧ mass G A ≤ 11 ∧ Solves G A r := by
  obtain ⟨L,p,lip⟩ := build r d c
  apply Classical.byContradiction; intro no
  have b : Denied L B := by
    left
    intro A sub k s
    have m : mass G A ≤ price3 L A := by
      apply mass_mono; intro z
      have a : 1 ≤ cost3 L z := Nat.pow_pos (by decide)
      exact Nat.le_mul_of_pos_left _ a
    exact no ⟨A,sub,by omega,s⟩
  have a : mass G B ≤ account L B := by
    apply mass_mono; intro i
    simp only [bill]; split <;> (try split) <;> omega
  have t : Packed L B := ⟨p,b,by intro v h; exact (Nat.lt_irrefl _ h).elim,by omega⟩
  by_cases high : ∃ x, L.d x=3
  · obtain ⟨x,j⟩ := high
    exact t.disconnect lip c j
  have upper : mass G B≤G.order := by
    have low (v) : B v≤1 := by
      by_cases w : 2≤B v
      · have n : L.d v≠3 := fun l => high ⟨v,l⟩
        have m : mass G (addBoard B (single v 1)) ≤ account L B := by
          apply mass_mono; intro x
          by_cases e : x=v
          · subst x; simp [bill,n,addBoard,single]; split <;> omega
          simp [bill,addBoard,single,e]; split <;> (try split) <;> omega
        rw [mass_add,mass_single] at m
        have lim := packing p b (F:=fun _ => 0) (by intro i j; exact (Nat.lt_irrefl _ j).elim)
        omega
      omega
    have k := mass_mono G (B:=fun _ => 1) low
    simpa [mass,total_const,Graph.order] using k
  have := c.1; omega

/-- The donor alone suffices for all receiver sizes allowed by this inequality. -/
theorem donor (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (B : Board V) (n : 2*G.order ≤ mass G B+2)
    (p : piRooted G con r 1+11≤mass G B) : Delivers G B r 2 := by
  obtain ⟨A,l,k,w⟩ := cheap d c B n
  exact Classical.byContradiction (fun h => by
    have := EccTwo.cheap_forbidden con h A l w; omega)

theorem two_price (con : Connected G) (d : Within G r) (c : IsKConnected G 2) :
    piRooted G con r 2 ≤ max (2*G.order-2) (piRooted G con r 1+11) := by
  apply piRooted_le_of_upper
  intro B m; exact donor con d c B (by omega) (by omega)

theorem many_price (con : Connected G) (d : Within G r) (c : IsKConnected G 2) (t : Nat) :
    piRooted G con r (t+1) ≤ max (piRooted G con r 1+11*t) (2*G.order-2+11*(t-1)) := by
  induction t with
  | zero => simp; omega
  | succ t ih =>
    by_cases i : t=0
    · subst t; simp only [Nat.zero_add, show 1+1=2 by rfl]; have := two_price con d c; omega
    apply piRooted_le_of_upper
    intro B m
    obtain ⟨A,a,k,w⟩ := cheap d c B (by omega)
    let Y := fun v => B v-A v
    have e : addBoard Y A=B := by
      funext v; have := a v; simp [addBoard,Y]; omega
    have l := mass_add G Y A; rw [e] at l
    exact (delivers_split G B r (t+1) 1).mpr
      ⟨Y,A,by rw [e]; exact leBoard_refl _,(piRooted_spec G con r _).1 Y (by omega),w⟩

theorem receiver (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (C : Board (V × Fin 2)) (full : 2*piRooted G con r 1≤mass (Cart G K2Graph) C)
    (n : 2*G.order+mass G (fibre C 0) ≤ 2*piRooted G con r 1+2)
    (p : mass G (fibre C 0)+11 ≤ piRooted G con r 1) :
    Solves (Cart G K2Graph) C (r,0) := by
  rw [mass_cart_K2] at full
  obtain ⟨D,w,k⟩ := donor con d c (fibre C 1) (by omega) (by omega)
  obtain ⟨Y,v,j,_⟩ := reach_lift_fibre G K2Graph 1 w C rfl
  have pair : 2≤Y (r,1) := by
    have := congrFun j r; unfold fibre at this; omega
  have e : (Cart G K2Graph).adj (r,1) (r,0) :=
    .inl ⟨rfl,show (1:Fin 2)≠0 by decide⟩
  exact send (show Delivers (Cart G K2Graph) C (r,1) 2 from ⟨Y,v,pair⟩) e (by decide)

theorem receiver_two (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (p : 13 ≤ piRooted G con r 1) (C : Board (V × Fin 2))
    (full : 2*piRooted G con r 1 ≤ mass (Cart G K2Graph) C) (a : mass G (fibre C 0)≤2) :
    Solves (Cart G K2Graph) C (r,0) :=
  receiver con d c C full (by have := piRooted_ge_order G con r; omega) (by omega)

#print axioms cheap
#print axioms two_price
#print axioms many_price
#print axioms receiver_two
end Prepub.Prism
