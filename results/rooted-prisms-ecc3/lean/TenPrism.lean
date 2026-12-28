import SmallPrism
import TenLimit
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far Prepub.Prism
namespace Prepub.Ten
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem cheap_ten (d : Within G r) (c : IsKConnected G 2) (n : G.order≤13)
    (B : Board V) (l : 2*G.order ≤ mass G B+2) :
    ∃ A, leBoard A B ∧ mass G A ≤ 10 ∧ Solves G A r := by
  obtain ⟨L,p,lip⟩ := build r d c
  apply Classical.byContradiction; intro no
  have k : NoTen L B := by
    intro A s t w
    have m : mass G A ≤ price3 L A := by
      apply mass_mono; intro z
      have a : 1 ≤ cost3 L z := Nat.pow_pos (by decide)
      exact Nat.le_mul_of_pos_left _ a
    exact no ⟨A,s,by omega,w⟩
  have b : Denied L B := by
    right; refine ⟨k,?_⟩
    intro x y z dx bx ex dy byy ey
    apply Classical.byContradiction; intro ne
    exact Shared.impossible ⟨dx,dy,ex,ey,ne,bx,byy⟩ k lip n l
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
        have lim := Prism.packing p b (F:=fun _ => 0) (by intro i j; exact (Nat.lt_irrefl _ j).elim)
        omega
      omega
    have k := mass_mono G (B:=fun _ => 1) low
    simpa [mass,total_const,Graph.order] using k
  have := c.1; omega

theorem two_price (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (n : G.order≤13) :
    piRooted G con r 2 ≤ max (2*G.order-2) (piRooted G con r 1+10) := by
  apply piRooted_le_of_upper
  intro B m
  obtain ⟨A,l,k,w⟩ := cheap_ten d c n B (by omega)
  exact Classical.byContradiction (fun h => by
    have := EccTwo.cheap_forbidden con h A l w; omega)

theorem receiver (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (C : Board (V × Fin 2)) (full : 2*piRooted G con r 1 ≤ mass (Cart G K2Graph) C)
    (a : mass G (fibre C 0)≤2)
    (p : piRooted G con r 1≤9 ∨ mass G (fibre C 0)+10 ≤ piRooted G con r 1) :
    Solves (Cart G K2Graph) C (r,0) := by
  rcases p with lo|hi
  · exact SmallPrice.receiver con d lo C full a
  by_cases q : 13≤piRooted G con r 1
  · exact Prism.receiver_two con d c q C full a
  have := piRooted_ge_order G con r
  have := two_price con d c (by omega)
  rw [mass_cart_K2] at full
  exact SmallPrice.cross C ((piRooted_spec G con r 2).1 _ (by omega))

theorem receiver_two (con : Connected G) (d : Within G r) (c : IsKConnected G 2)
    (p : piRooted G con r 1 ≠ 10) (q : piRooted G con r 1 ≠ 11)
    (C : Board (V × Fin 2)) (full : 2*piRooted G con r 1 ≤ mass (Cart G K2Graph) C)
    (a : mass G (fibre C 0)≤2) :
    Solves (Cart G K2Graph) C (r,0) := receiver con d c C full a (by omega)
end Prepub.Ten
