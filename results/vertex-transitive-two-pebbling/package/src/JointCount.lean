import JointAccount
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenJoint
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B N : Board V} {D k q m : Nat}

theorem excess_eq (G : Graph V) (B : Board V) :
    mass G (excess B) + supportSize G B = mass G B := by
  rw [support_count]
  unfold mass
  rw [← total_add]
  apply total_congr
  intro v _
  unfold excess; split <;> omega

theorem Account.cap (a : Account G B N q k m) (lim : Limited G B q) :
    2*mass G N ≤ q * (2*zeroCount G B + mass G (bill B N)) + (q-4) * sites G (heavy B N) := by
  classical
  have z : sites G (fun v => B v = 0) = zeroCount G B := by
    unfold zeroCount sites
    rw [filter_len_eq_total_prop]
    apply total_congr
    intro v _
    by_cases e : B v = 0 <;> simp [e]
  rw [← z]
  unfold sites mass
  simp only [← total_scale_left,← total_add]
  apply total_le_total
  intro v _
  have l := lim _ _ (a.save v)
  by_cases p : 0 < N v
  case neg =>
    have : N v = 0 := by omega
    rw [this]; omega
  by_cases b : B v = 0
  · rw [ite_eq_left b]; rw [Nat.mul_add q]
    rw [b,Nat.add_zero] at l
    omega
  rw [ite_eq_right b]
  have e : bill B N v = if B v % 2 = 1 then 2 else 1 := by simp [bill,dues,p,fee,b]
  rw [e]
  by_cases odd : B v % 2 = 1
  · rw [ite_eq_left odd]; simp only [Nat.mul_zero,Nat.zero_add]; omega
  have h : heavy B N v := ⟨p,by omega,by omega⟩
  rw [ite_eq_left h,ite_eq_right odd]; simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]; omega

def twiceBound (q : Nat) := q * (2*q) + (q-4)*(q-1)

theorem ledger (c : Connected G) (conn : IsKConnected G k) (lim : Limited G B q)
    (many : q < pairSum G B)
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (r : V) :
    ∃ m N, 0 < m ∧ Account G B N q k m ∧
      2 * (m*k) + q * (2*(piK G c 1 - G.order) + 1) ≤
        m * (q * (2*q)) + (q-4) * sites G (heavy B N) := by
  obtain ⟨m,N,a⟩ := account conn lim many (leBoard_refl B)
  have t := a.cap lim
  have u := a.cost
  have v := excess_eq G B
  have := support_zero_sum G B
  have := piRooted_ge_order G c r
  have := piRooted_le_piK G c r 1
  have s : 2*zeroCount G B + mass G (bill B N) + (2*(piK G c 1-G.order)+1) ≤ m*(2*q) := by omega
  have pos : 0 < m := by
    by_cases e : m=0
    · rw [e,Nat.zero_mul] at s; omega
    omega
  refine ⟨m,N,pos,a,?_⟩
  have p := Nat.mul_le_mul_left q s
  rw [Nat.mul_add,Nat.mul_left_comm q m] at p
  have := a.count
  omega

theorem necessary (c : Connected G) (conn : IsKConnected G k) (lim : Limited G B q)
    (many : q < pairSum G B) (qp : 0 < q)
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (r : V) :
    2*k < twiceBound q := by
  obtain ⟨m,N,pos,a,t⟩ := ledger c conn lim many sc r
  have l := Nat.mul_le_mul_left (q-4) a.large
  rw [Nat.mul_left_comm (q-4) m] at l
  have p := Nat.mul_pos qp (show 0 < 2*(piK G c 1 - G.order)+1 by omega)
  suffices l' : m * (2*k) < m * twiceBound q from Nat.lt_of_mul_lt_mul_left l'
  unfold twiceBound
  rw [Nat.mul_add, Nat.mul_left_comm m 2]
  omega
end TenJoint
#print axioms TenJoint.ledger
#print axioms TenJoint.necessary
