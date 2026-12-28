/- Integral counting for the proposed Class-0 enlargement. The input x is the
number of freely directed arrivals. There are a odd sites and b local pairs. -/
namespace ArmCount

def sends (a b x : Nat) := b + min x ((x+a)/2)

theorem sends_cases (a b x : Nat) :
    (x ≤ a ∧ sends a b x = b + x) ∨
    (a < x ∧ sends a b x = b + (x+a)/2) := by
  unfold sends
  omega

/-- With six satellites and one centre, excess at most four per outgoing pair.
The centre can spend pairs to choose any of the six satellites. -/
theorem seven_count (a b z : Nat) (ha : a ≤ 6) :
    2*b + a + z ≤ 7 + 4 * sends a b (z / 2) := by
  unfold sends
  omega

/-- The first min(a,x) arrivals can be paired with distinct odd sites.
Remaining arrivals can be paired with one another. -/
theorem dispatch (a b x : Nat) :
    sends a b x = b + min a x + (x - min a x) / 2 := by
  unfold sends
  omega

/-- The indices are mass charged to this arm, outgoing units, number of
doubling steps, sum of odd-site counts on other steps and the number of
four-cost arrivals before any doubling. -/
inductive Run : Nat → Nat → Nat → Nat → Nat → Prop
  | start (m : Nat) : Run m (m/2) 0 0 0
  | keep {m y d s e : Nat} (prev : Run m y d s e) (a b u v : Nat)
      (h : y+u+v ≤ a) :
      Run (m + (2*b+a) + 2*u + 4*v) (sends a b (y+u+v)) d
        (s+a) (e + if d = 0 then v else 0)
  | double {m y d s e : Nat} (prev : Run m y d s e) (a b u v : Nat)
      (h : a < y+u+v) :
      Run (m + (2*b+a) + 2*u + 4*v) (sends a b (y+u+v)) (d+1)
        s (e + if d = 0 then v else 0)

theorem debit (d b u v : Nat) :
    2*b + 2*u + 4*v ≤ 2^(d+1) * (b+u+v) + 2 * (if d = 0 then v else 0) := by
  by_cases h : d = 0
  · subst d; simp; omega
  · have hh : 4 ≤ 2^(d+1) := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ d+1)
    have := Nat.mul_le_mul_right (b+u+v) hh
    omega

theorem account {m y d s e : Nat} (hr : Run m y d s e) :
    m + 1 ≤ s + 2*e + 2^(d+1)*(y+1) ∧ e + 1 ≤ 2^d*(y+1) := by
  induction hr with
  | start m => simp; omega
  | @keep m y d s e prev a b u v h ih =>
    have ht := debit d b u v
    have hedge : (if d = 0 then v else 0) ≤ v := by split <;> omega
    have hq : sends a b (y+u+v)+1 = (y+1) + (b+u+v) := by unfold sends; omega
    rw [hq, Nat.mul_add (2^(d+1)), Nat.mul_add (2^d)]
    have hv := Nat.mul_le_mul_right (b+u+v)
      (show 1 ≤ 2^d from Nat.one_le_pow _ _ (by decide))
    omega
  | @double m y d s e prev a b u v h ih =>
    let z := sends a b (y+u+v)
    have he : (y+1)+(b+u+v)+a ≤ 2*(z+1) := by unfold z sends; omega
    have hm := Nat.mul_le_mul_left (2^(d+1)) he
    have hn := Nat.mul_le_mul_left (2^d) he
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ] at hm hn
    simp only [Nat.succ_eq_add_one] at hm hn
    have ht := debit d b u v
    have hedge : (if d = 0 then v else 0) ≤ v := by split <;> omega
    have hv := Nat.mul_le_mul_right (b+u+v)
      (show 1 ≤ 2^d from Nat.one_le_pow _ _ (by decide))
    have ha := Nat.mul_le_mul_right a
      (show 1 ≤ 2^(d+1) from Nat.one_le_pow _ _ (by decide))
    change _ ≤ _ + 2^(d+1+1)*(z+1) ∧ _ ≤ 2^(d+1)*(z+1)
    omega

theorem arm_bound {m y d s e K : Nat} (hr : Run m y d s e) (hy : y < K) :
    m + 1 ≤ s + (if e = 0 then 1 else 2) * (2^(d+1) * K) := by
  obtain ⟨hm,he⟩ := account hr
  have hi := Nat.mul_le_mul_left (2^(d+1)) (show y+1 ≤ K by omega)
  have h₂ : 2^(d+1)*(y+1) = 2 * (2^d*(y+1)) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^d), Nat.mul_assoc]
  split <;> omega

end ArmCount
