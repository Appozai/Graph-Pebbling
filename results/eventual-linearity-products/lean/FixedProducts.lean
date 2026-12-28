import IntervalTail
import PaperE_PositiveProducts_Part1
open GraphPebbling.Core GraphPebbling.PaperE
namespace Prepub.Demand
variable {V W : Type} {G : Graph V} {H : Graph W} [DecidableEq V] [DecidableEq W]
    {D E : Nat}
set_option maxHeartbeats 1200000

theorem eventually_left (h : Connected H) (g : Connected G)
    (dh : HasDiam H E) (dg : HasDiam G D) :
    ∃ T, ∀ t s : Nat, T ≤ t → 1 ≤ s →
      piK (Cart H G) (Cart_connected h g) (t*s) ≤ piK H h t * piK G g s := by
  obtain ⟨N,c,_,_,tail⟩ := stack_tail h dh
  have apply_if : ∃ M, Intervals g D → ∀ k, M ≤ k →
      piK (Cart H G) (Cart_connected h g) k ≤ k*(2^D*2^E) + G.order*c := by
    by_cases yes : Intervals g D
    · obtain ⟨M,b⟩ := interval_tail h g dh dg (N:=N) (c:=c)
        (fun j p => Nat.le_of_eq (tail j p)) yes
      exact ⟨M,fun _ => b⟩
    exact ⟨0,fun r => False.elim (yes r)⟩
  obtain ⟨M,apply_if⟩ := apply_if
  let loss := overhead (Cart H G).order (2^(E+D))
  refine ⟨N+M+loss+1,?_⟩
  intro t s big pos
  have size : M ≤ t*s := Nat.le_trans (by omega : M ≤ t) (Nat.le_mul_of_pos_right t pos)
  have e : (t*2^E)*(s*2^D) = t*s*(2^D*2^E) := by ac_rfl
  by_cases tight : piK G g s ≤ s*2^D
  · have interval := interval_necessary g dg pos tight
    have l := apply_if interval (t*s) size
    have price := Nat.le_antisymm tight (stack_floor g dg s)
    obtain ⟨a,_,_⟩ := dg.2
    have v := Nat.mul_le_mul_right c (size_price g a pos)
    rw [tail t (by omega),Nat.add_mul,Nat.mul_comm c (piK G g s),price,e]
    rw [price] at v
    exact Nat.le_trans l (Nat.add_le_add_left v _)
  have upper := full_window h g dh dg (t*s)
  have pay := Nat.mul_le_mul (stack_floor h dh t)
    (show s*2^D + 1 ≤ piK G g s by omega)
  rw [Nat.mul_add,Nat.mul_one,e] at pay
  have enough : loss ≤ t*2^E := Nat.le_trans (by omega : loss ≤ t)
    (Nat.le_mul_of_pos_right t (Nat.pow_pos (by decide)))
  exact Nat.le_trans upper (Nat.le_trans (Nat.add_le_add_left enough _) pay)

theorem swap_price (h : Connected H) (g : Connected G) (k : Nat) :
    piK (Cart H G) (Cart_connected h g) k ≤ piK (Cart G H) (Cart_connected g h) k := by
  apply piK_le_of_upper
  rintro ⟨b,a⟩
  exact hasRootedUpper_cart_symm G H a b k _ ((piK_spec _ (Cart_connected g h) k).1 _)

/-- For a fixed pair of factors, all violations lie in a finite rectangle.
There is no lower bound on the smaller positive demand. -/
theorem finite_rectangle [Nonempty V] [Nonempty W] (g : Connected G) (h : Connected H) :
    ∃ S T, ∀ s t : Nat, 1 ≤ s → 1 ≤ t → S ≤ s ∨ T ≤ t →
      piK (Cart G H) (Cart_connected g h) (s*t) ≤ piK G g s * piK H h t := by
  obtain ⟨D,dg⟩ := diameter_exists g
  obtain ⟨E,dh⟩ := diameter_exists h
  obtain ⟨S,u⟩ := eventually_left g h dg dh
  obtain ⟨T,v⟩ := eventually_left h g dh dg
  refine ⟨S,T,?_⟩
  intro s t ps pt either
  rcases either with large|large
  · exact u s t large pt
  apply Nat.le_trans (swap_price g h _)
  rw [Nat.mul_comm s t,Nat.mul_comm (piK G g s)]
  exact v t s large ps

theorem eventual_cartesian [Nonempty V] [Nonempty W] (g : Connected G) (h : Connected H) :
    ∃ M, ∀ s t : Nat, 1 ≤ s → 1 ≤ t → M ≤ s*t →
      piK (Cart G H) (Cart_connected g h) (s*t) ≤ piK G g s * piK H h t := by
  obtain ⟨S,T,u⟩ := finite_rectangle g h
  refine ⟨S*T+1,?_⟩
  intro s t ps pt high
  apply u s t ps pt
  by_cases a : S ≤ s
  · exact .inl a
  right
  apply Nat.le_of_not_gt
  intro b
  have := Nat.mul_le_mul (show s ≤ S by omega) (Nat.le_of_lt b)
  omega

theorem no_fixed_witness [Nonempty V] (g : Connected G) :
    ¬ (∀ M, ∃ s t : Nat, 1 ≤ s ∧ 1 ≤ t ∧ M ≤ s*t ∧
      piK G g s * piK G g t < piK (Cart G G) (Cart_connected g g) (s*t)) := by
  obtain ⟨M,u⟩ := eventual_cartesian g g
  intro bad
  obtain ⟨s,t,p,q,l,v⟩ := bad M
  exact Nat.not_lt_of_ge (u s t p q l) v

end Prepub.Demand
