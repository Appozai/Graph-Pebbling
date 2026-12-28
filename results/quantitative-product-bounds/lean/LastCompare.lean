import LastRatio
import CartesianRatio
open GraphPebbling GraphPebbling.Core
open BipartiteSquare (JGraph FParam BParam JVert DParam hParam mParam)
namespace LastSites
variable {S L : Nat}

theorem size_small (h : 4 ≤ L) : (J h).order < 2 ^ hParam L := by
  have b := BipartiteSquare.size_bound_one h
  rw [Nat.mul_assoc] at b
  have a := BipartiteSquare.allWordVerts_length_le h
  have ge := BipartiteSquare.mParam_ge_eight h
  have d := BipartiteSquare.DParam_ge h
  have p := BipartiteSquare.hParam_ge h
  have e : 1 ≤ (mParam L) ^ (mParam L + 1) := Nat.one_le_pow _ _ (by omega)
  have w := Nat.mul_le_mul_left (DParam L) e
  rw [Nat.mul_one] at w
  change (BipartiteSquare.allSpineVerts L ++ BipartiteSquare.allWordVerts L).length < _
  rw [List.length_append,BipartiteSquare.allSpineVerts,List.length_map,
    BipartiteSquare.finList_length]
  omega

theorem exponent_jump (h : 4 ≤ S) (lt : S < L) :
    hParam L + (DParam S + DParam S) ≤ DParam L := by
  have d := BipartiteSquare.DParam_ge (by omega : 4 ≤ L)
  have b : 2*mParam S ≤ mParam L := by
    have w := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show S+1 ≤ L from lt)
    rw [Nat.pow_succ] at w
    unfold mParam;omega
  have c : 4*hParam S ≤ hParam L := by
    have a := Nat.mul_le_mul b b
    rw [Nat.mul_mul_mul_comm 2 _ 2] at a
    unfold hParam; simp only [Nat.pow_two];omega
  have e : 4*DParam S ≤ DParam L := by
    unfold DParam
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul (by omega) c
  omega

theorem order_gap (h : 4 ≤ S) (lt : S < L) (l : 4 ≤ L) :
    (J l).order * (FParam S * FParam S) < FParam L := by
  unfold FParam
  rw [← Nat.pow_add]
  have a := Nat.mul_lt_mul_of_pos_right (size_small l)
    (show 0 < 2^(DParam S+DParam S) from Nat.pow_pos (by decide))
  rw [← Nat.pow_add] at a
  exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (exponent_jump h lt))

theorem partner {W : Type} [DecidableEq W] (H : Graph W) (c : Connected H)
    (s : 4 ≤ S) (l : 4 ≤ L) (lt : S < L) (w : W) :
    let q := piK H c 1
    let a := FParam S * FParam S
    piK (Cart (J l) H) (Cart_connected (jc l) c) 1 * a <
      (a+1)*(FParam L*q) := by
  intro q a
  let n := (J l).order
  let p := FParam L
  let u := piK (Cart (J l) H) (Cart_connected (jc l) c) 1
  have b := Prepub.Cartesian.finite_orders (J l) H (jc l) c
  dsimp only at b
  rw [WordBridge.exact_one l (jc l)] at b
  have b' : u ≤ q*(p-1) + n*(q-1)+1 := (Nat.le_min.mp b).2
  have pos : 1 ≤ q := Nat.le_trans (List.length_pos_of_mem (H.complete w))
    (Nat.le_trans (PaperD.piRooted_ge_order H c w) (piRooted_le_piK _ _ _ _))
  have step : u ≤ p*q + n*q := by
    have pa : 1 ≤ p := BipartiteSquare.two_pow_pos _
    have m := Nat.mul_le_mul_left n (Nat.sub_le q 1)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm q p] at b'
    have := Nat.le_mul_of_pos_left q pa
    omega
  have small : n*a < p := order_gap s lt l
  have mult := Nat.mul_lt_mul_of_pos_right small pos
  have v := Nat.mul_le_mul_right a step
  rw [Nat.add_mul,Nat.mul_right_comm n q a,Nat.mul_comm (p*q) a] at v
  change u*a < (a+1)*(p*q)
  rw [Nat.succ_mul]
  omega

/-- This compares the true prices. The other factor in the larger product
is arbitrary. All fractions are compared by positive cross-products. -/
theorem beats_all_later {W : Type} [DecidableEq W] (H : Graph W) (c : Connected H)
    (w : W) (s : 4 ≤ S) (l : 4 ≤ L) (pos : firstL ≤ S) (lt : S < L) :
    piK (Cart (J l) H) (Cart_connected (jc l) c) 1 * (piK (J s) (jc s) 1 * piK (J s) (jc s) 1)
      < piK (Cart (J s) (J s)) (Cart_connected (jc s) (jc s)) 1 *
        (piK (J l) (jc l) 1 * piK H c 1) := by
  rw [WordBridge.exact_one s (jc s),WordBridge.exact_one l (jc l)]
  have lower := one_bonus s pos
  have one : 1 ≤ BParam S := BipartiteSquare.two_pow_pos _
  exact Nat.lt_of_lt_of_le (partner H c s l lt w)
    (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.add_le_add_left one _) lower))

end LastSites
