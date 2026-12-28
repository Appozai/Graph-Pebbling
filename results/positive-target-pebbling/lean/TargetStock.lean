import TargetSurplus
open GraphPebbling.Core GraphPebbling.PaperF TargetSaving
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {L : List (Board V)} {m t b : Nat}
  {C A U : Board V} {y : V}

/-- Restrict the difference test to the original stock support except for one site. -/
theorem stock_count (G : Graph V) (y : V) (uy : 0 < U y)
    (sub : leBoard (sumBoards L) U) (r : Rigid G (2^m) L)
    (large : ∀ B ∈ L, 2^m ≤ mass G B) :
    L.length ≤ (supportSize G U-1)*(2^m-1) := by
  classical
  let q := 2^m
  have pos : 0 < q := Nat.one_le_two_pow
  let P := fun x => x ≠ y ∧ 0 < U x
  let f : Test V := fun X => decide (∀ x, P x → X x % q = 0)
  let Z : Board V := fun _ => 0
  let R : Board V := fun x => if P x then q-1 else 0
  have start : f Z = true := by simp [f,Z]
  have cap (x : V) : power (single x 1) (R x+1) f = fun _ => false := by
    by_cases e : ¬ P x
    · have p : R x = 0 := by simp [R,e]
      rw [p]
      funext X
      have u : f (addBoard X (single x 1)) = f X := by
        unfold f
        have a : (∀ z, P z → addBoard X (single x 1) z % q = 0) ↔
            (∀ z, P z → X z % q = 0) := by
          have ne (i : V) (pi : P i) : i ≠ x := fun r => e (r ▸ pi)
          constructor
          · intro h i n; simpa [addBoard,single,ne i n] using h i n
          · intro h i n; simpa [addBoard,single,ne i n] using h i n
        simp only [a]
      change (f X ^^ f (addBoard X (single x 1))) = false
      rw [u,Bool.xor_self]
    have px : P x := Classical.byContradiction e
    have p : R x+1 = 2^m := by simp [R,px,q,Nat.sub_add_cancel (Nat.one_le_two_pow)]
    rw [p,power_two]
    funext X
    have u : f (addBoard X (scale (2^m) (single x 1))) = f X := by
      simp [f,q,addBoard,scale,Nat.add_mul_mod_self_left]
    simp [diff,u]
  have rim : mass G R = (supportSize G U-1)*(q-1) := by
    have e : addBoard R (single y (q-1)) = scale (q-1) (marks U) := by
      funext x
      by_cases a : x = y
      · subst x; simp [R,single,addBoard,P,scale,marks,uy]
      by_cases b : 0 < U x <;> simp [R,single,addBoard,P,scale,marks,a,b]
    have a := mass_add G R (single y (q-1))
    rw [e,mass_single,scale_mass,marks_count,Nat.mul_comm (q-1)] at a
    rw [Nat.sub_mul,Nat.one_mul]; omega
  cases w : mixed L f Z with
  | true => exact Nat.le_trans (degree G L f R Z cap w) (Nat.le_of_eq rim)
  | false =>
    obtain ⟨S,s,k,z⟩ := nonempty_hit f Z start w
    have h : ∀ x, P x → sumBoards S x % q = 0 := by
      simpa [f,Z,addBoard] using z
    have le : leBoard (fun x => sumBoards S x % q) (single y (q-1)) := by
      intro x; by_cases d : x = y
      · subst x; simp [single]; exact Nat.le_sub_one_of_lt (Nat.mod_lt _ pos)
      by_cases v : 0 < U x
      · simp [single,d,h x ⟨d,v⟩]
      have l := Nat.le_trans (sum_sub s x) (sub x)
      have z : sumBoards S x = 0 := by omega
      simp [z]
    have b := mass_mono G le
    rw [mass_single] at b
    have st : Rigid G q S := fun T t => r T (t.trans s)
    have a := remainder_bound pos st k
    have c := large_mass (G:=G) (L:=S) (q:=q) (fun B j => large B (s.subset j))
    omega

/-- u counts actual sources and b is the comparison credit. -/
def stockLimit (u b q : Nat) :=
  max 1 (max (b-1) ((u-1)*(q-1) + (u-1)*(q-1) + b - 2))

theorem stock_bound [DecidableEq V] {z : V}
    (uz : 0 < U z) (sub : leBoard C U) (big : t*2^m < mass G C + b)
    (win : Delivers G (addBoard C A) y t) (hard : ¬ Peel G (2^m) C A y t) :
    t ≤ stockLimit (supportSize G U) b (2^m) := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
    obtain ⟨L,len,e,r⟩ := rigid_packets win hard
    obtain ⟨H,s,h,u⟩ := separate G (2^m) L
    have sh := s.length_le
    have rH : Rigid G (2^m) H := fun T j => r T (j.trans s)
    have small := sum_sub s
    rw [e] at small
    have l := leBoard_trans small sub
    have high := stock_count G z uz l rH h
    have pos : 0 < 2^m := Nat.one_le_two_pow
    rw [e,Nat.sub_mul] at u
    rw [←len] at big ⊢
    have mul := Nat.mul_le_mul_right (2^m) sh
    unfold stockLimit
    by_cases low : H.length = 0
    · have z : mass G (sumBoards H) = 0 := by
        rw [List.length_eq_zero_iff.mp low]
        exact total_zero_of_all_zero (fun _ _ => rfl)
      rw [low,Nat.zero_mul] at u
      omega
    have a := remainder_bound pos rH (by omega)
    have cap : leBoard (fun x => sumBoards H x % 2^m) (scale (2^m-1) (marks U)) := by
      intro x
      by_cases p : 0 < U x
      · simp [scale,marks,p]; exact Nat.le_sub_one_of_lt (Nat.mod_lt _ pos)
      have z : sumBoards H x = 0 := by have := l x; omega
      simp [z]
    have rem := mass_mono G cap
    rw [scale_mass,marks_count,Nat.mul_comm (2^m-1)] at rem
    have n : 0 < supportSize G U := by
      rw [←marks_count]; exact Nat.lt_of_lt_of_le (by simp [marks,uz]) (le_total_of_mem (G.complete z))
    have h1 := Nat.le_mul_of_pos_left (2^m-1) n
    rw [Nat.sub_mul,Nat.one_mul] at high ⊢
    omega

end Prepub.Demand
