import PairPayment
open GraphPebbling.Core
namespace Prepub.Payment
open Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {x y : V}
  {B C : Board V} {k b t : Nat}

theorem pair_floor (ne : x ≠ y)
    (loss : ¬ Solves G (addBoard B (single x (2*b))) y)
    (win : Delivers G (addBoard B (single x (2*k))) y t) :
    t*(b+1) ≤ k := by
  let Z : Board V := fun _ => 0
  have e : addBoard B Z = B := by funext i; simp [Z,addBoard]
  have a : Delivers G (addBoard (addBoard B Z) (single x (2*k))) y t := by
    rw [e]; exact win
  have c := count_pairs (b:=b+1) ne a (by
    intro W sub j sol
    have z : W = Z := funext fun i => Nat.eq_zero_of_le_zero (sub i)
    rw [z,e] at sol
    apply Nat.le_of_not_gt
    intro small
    apply loss
    apply solves_mono G _ sol
    intro i; by_cases d : i=x <;> simp [addBoard,single,d] <;> omega)
  simpa [Z,mass,total_const] using c

/-- Any failure for one unit with b pairs in a pile extends to every
    requested stack of k+1 units at the same destination. -/
theorem amplify (rich : 2*b ≤ C x) (ne : x ≠ y)
    (loss : ¬ Solves G C y) (k : Nat) :
    ¬ Delivers G (addBoard C (single x (k*(2*b+2)))) y (k+1) := by
  obtain ⟨B,h,_,_⟩ := take_pile G rich
  rw [h] at loss ⊢
  have q : 2*b + k*(2*b+2) = 2*(b+k*(b+1)) := by
    rw [Nat.mul_add k,Nat.mul_left_comm k 2,Nat.mul_add 2 b,Nat.mul_add k b,
      Nat.mul_one,Nat.mul_add 2 (k*b),Nat.mul_comm k 2]
  rw [show addBoard (addBoard B (single x (2*b))) (single x (k*(2*b+2))) =
    addBoard B (single x (2*(b+k*(b+1)))) by
    funext i; by_cases d : i=x <;> simp [addBoard,single,d,Nat.add_assoc,q]]
  intro w
  have l := pair_floor ne loss w
  rw [Nat.succ_mul k] at l
  omega

theorem price_floor (h : Connected G) (rich : 2*b ≤ C x) (ne : x ≠ y)
    (loss : ¬ Solves G C y) (k : Nat) :
    mass G C + k*(2*b+2) + 1 ≤ piRooted G h y (k+1) := by
  have := piRooted_gt_of_fail G h _ _ (amplify rich ne loss k)
  rw [mass_add,mass_single] at this
  exact this

theorem last_hit (h : Connected G) (rich : 2 ≤ C x)
    (budget : piK G h (k+1) ≤ mass G C + k*4) (y : V) :
    Solves G C y := by
  apply Classical.byContradiction
  intro bad
  have ne : x ≠ y := by
    rintro rfl
    exact bad ⟨_,.refl _,by omega⟩
  have z := price_floor (b:=1) h rich ne bad k
  have := piRooted_le_piK G h y (k+1)
  omega

theorem large_one (h : Connected G) (y : V)
    (large : G.order < piRooted G h y 1) (k : Nat) :
    piRooted G h y 1 + k*4 ≤ piRooted G h y (k+1) := by
  obtain ⟨C,a,l⟩ := (piRooted_spec G h y 1).2 (by omega)
  have z : C y = 0 := Nat.eq_zero_of_not_pos fun p => l ⟨_,.refl _,p⟩
  have rich : ∃ x, 2 ≤ C x := by
    apply Classical.byContradiction
    intro no
    have ub : leBoard (addBoard C (single y 1)) (fun _ => 1) := by
      intro i
      by_cases d : i=y
      · simp [addBoard,single,d,z]
      have v : C i < 2 := Nat.lt_of_not_ge fun c => no ⟨i,c⟩
      simp [addBoard,single,d]; omega
    have u := mass_mono G ub
    rw [mass_add,mass_single] at u
    unfold mass at u
    rw [total_const,Nat.mul_one] at u
    unfold mass Graph.order at *
    omega
  obtain ⟨x,q⟩ := rich
  have := price_floor (b:=1) h q (show x ≠ y by rintro rfl; omega) l k
  omega

end Prepub.Payment
