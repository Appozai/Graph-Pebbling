import DyadicTarget
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {L M : List (Board V)}
  {q m t : Nat} {C A : Board V} {y : V}

/-- In a rigid list, total payment is bounded by the capacity of the full
    chunks plus the sum of the coordinate remainders. -/
theorem remainder_bound (_hq : 0 < q) (r : Rigid G q L) (pos : 0 < L.length) :
    mass G (sumBoards L) + q ≤ L.length*q + mass G (fun x => sumBoards L x % q) := by
  classical
  let B := sumBoards L
  let W := fun x => B x / q
  let R := fun x => B x % q
  have eq : addBoard (scale q W) R = B := funext (fun x => Nat.div_add_mod _ _)
  have h : mass G W < L.length := by
    apply Nat.lt_of_not_ge
    intro a
    obtain ⟨D,l,d⟩ := trim_board G W L.length a
    apply r L (.refl _) pos D d
    intro x
    exact Nat.le_trans (Nat.mul_le_mul_left _ (l x)) (Nat.mul_div_le _ _)
  have b := Nat.mul_le_mul_right q h
  rw [Nat.succ_mul,Nat.mul_comm (mass G W)] at b
  change mass G B + q ≤ _ + mass G R
  have e := mass_add G (scale q W) R
  rw [eq,scale_mass] at e
  omega

theorem large_mass (large : ∀ B ∈ L, q ≤ mass G B) :
    L.length * q ≤ mass G (sumBoards L) := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have h := ih (fun B b => large B (.tail _ b))
    have k := large A (.head _)
    change (L.length+1)*q ≤ mass G (addBoard A (sumBoards L))
    rw [Nat.succ_mul,mass_add]; omega

/-- A dyadic zero sum on all coordinates except one suffices. At that last
    coordinate fewer than q units can be lost to rounding. -/
theorem large_count (G : Graph V) (y : V) (r : Rigid G (2^m) L)
    (large : ∀ B ∈ L, 2^m ≤ mass G B) :
    L.length ≤ (G.order-1)*(2^m-1) := by
  classical
  let q := 2^m
  have pos : 0 < q := Nat.one_le_two_pow
  let f : Test V := fun X => decide (∀ x, x ≠ y → X x % q = 0)
  let Z : Board V := fun _ => 0
  let R : Board V := fun x => if x = y then 0 else q-1
  have start : f Z = true := by simp [f,Z]
  have cap (x : V) : power (single x 1) (R x+1) f = fun _ => false := by
    by_cases e : x = y
    · subst x
      have p : R y = 0 := by simp [R]
      rw [p]
      funext X
      have u : f (addBoard X (single y 1)) = f X := by
        unfold f
        have a : (∀ x, x ≠ y → addBoard X (single y 1) x % q = 0) ↔
            (∀ x, x ≠ y → X x % q = 0) := by
          constructor
          · intro h i n; simpa [addBoard,single,n] using h i n
          · intro h i n; simpa [addBoard,single,n] using h i n
        simp only [a]
      change (f X ^^ f (addBoard X (single y 1))) = false
      rw [u,Bool.xor_self]
    have p : R x+1 = 2^m := by simp [R,e,q,Nat.sub_add_cancel (Nat.one_le_two_pow)]
    rw [p,power_two]
    funext X
    have u : f (addBoard X (scale (2^m) (single x 1))) = f X := by
      simp [f,q,addBoard,scale,Nat.add_mul_mod_self_left]
    simp [diff,u]
  have rim : mass G R = (G.order-1)*(q-1) := by
    have e : addBoard R (single y (q-1)) = fun _ => q-1 := by
      funext x; by_cases b : x=y <;> simp [R,single,addBoard,b]
    have a := mass_add G R (single y (q-1))
    rw [e,mass_single,show mass G (fun _ => q-1) = G.order*(q-1) from total_const _ _] at a
    have n : 0 < G.order := List.length_pos_of_mem (G.complete y)
    rw [Nat.sub_mul,Nat.one_mul]; omega
  cases w : mixed L f Z with
  | true => exact Nat.le_trans (degree G L f R Z cap w) (Nat.le_of_eq rim)
  | false =>
    obtain ⟨S,s,k,z⟩ := nonempty_hit f Z start w
    have h : ∀ x, x ≠ y → sumBoards S x % q = 0 := by
      simpa [f,Z,addBoard] using z
    have le : leBoard (fun x => sumBoards S x % q) (single y (q-1)) := by
      intro x; by_cases d : x = y
      · subst x; simp [single]; exact Nat.le_sub_one_of_lt (Nat.mod_lt _ pos)
      simp [single,d,h x d]
    have b := mass_mono G le
    rw [mass_single] at b
    have st : Rigid G q S := fun T t => r T (t.trans s)
    have a := remainder_bound pos st k
    have c := large_mass (G:=G) (L:=S) (q:=q) (fun B j => large B (s.subset j))
    omega

theorem separate (G : Graph V) (q : Nat) (L : List (Board V)) :
    ∃ H, H.Sublist L ∧ (∀ B ∈ H, q ≤ mass G B) ∧
      mass G (sumBoards L) + L.length ≤
        mass G (sumBoards H) + H.length + (L.length-H.length)*q := by
  induction L with
  | nil => exact ⟨[],.slnil,by simp,by simp⟩
  | cons B L ih =>
    obtain ⟨H,s,a,b⟩ := ih
    have := s.length_le
    by_cases h : q ≤ mass G B
    · refine ⟨B::H,s.cons_cons B,?_,?_⟩
      · intro U i; rcases List.mem_cons.mp i with rfl|i
        · exact h
        exact a U i
      change mass G (addBoard B (sumBoards L)) + (L.length+1) ≤
        mass G (addBoard B (sumBoards H)) + (H.length+1) + (L.length+1-(H.length+1))*q
      rw [mass_add,mass_add,Nat.succ_sub_succ_eq_sub]; omega
    refine ⟨H,s.cons B,a,?_⟩
    change mass G (addBoard B (sumBoards L)) + (L.length+1) ≤
      mass G (sumBoards H) + H.length + (L.length+1-H.length)*q
    rw [mass_add,show L.length+1-H.length = L.length-H.length+1 by omega,Nat.succ_mul]
    omega

def packetLimit (n q : Nat) := max 1 (max (n-1) ((n-1)*(2*q-1)-1))

theorem filtered_bound [DecidableEq V]
    (big : t*2^m < mass G C + G.order)
    (win : Delivers G (addBoard C A) y t) (hard : ¬ Peel G (2^m) C A y t) :
    t ≤ packetLimit G.order (2^m) := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
    obtain ⟨L,len,e,r⟩ := rigid_packets win hard
    obtain ⟨H,s,h,u⟩ := separate G (2^m) L
    have sh := s.length_le
    have rH : Rigid G (2^m) H := fun T j => r T (j.trans s)
    have high := large_count G y rH h
    have pos : 0 < 2^m := Nat.one_le_two_pow
    have n : 0 < G.order := List.length_pos_of_mem (G.complete y)
    rw [e,Nat.sub_mul] at u
    rw [←len] at big ⊢
    have mul := Nat.mul_le_mul_right (2^m) sh
    unfold packetLimit
    by_cases low : H.length = 0
    · have z : mass G (sumBoards H) = 0 := by
        rw [List.length_eq_zero_iff.mp low]
        exact total_zero_of_all_zero (fun _ _ => rfl)
      rw [low,Nat.zero_mul] at u
      omega
    have a := remainder_bound pos rH (by omega)
    have b : mass G (fun x => sumBoards H x % 2^m) ≤ G.order * (2^m-1) := by
      unfold Graph.order; rw [←total_const]
      exact total_le_total (fun _ _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ pos))
    rw [Nat.mul_sub,Nat.mul_one] at b
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.one_mul] at high
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_one,Nat.one_mul,Nat.mul_left_comm G.order 2]
    have := Nat.le_mul_of_pos_right G.order pos
    have := Nat.le_mul_of_pos_left (2^m) n
    omega
end Prepub.Demand
