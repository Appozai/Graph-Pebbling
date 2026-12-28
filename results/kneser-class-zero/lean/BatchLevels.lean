import BatchBound
open GraphPebbling.Core
namespace Prepub.Batching
set_option maxHeartbeats 2400000
variable {J : Type} {d : Nat}

/-- Sum over a contiguous range, starting at i and using n levels. -/
def span (a : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a i + span a (i+1) n

/-- Sum the rounding estimates for one level across an arbitrary list of comparisons.
A repeated comparison implements integer weights. -/
theorem aggregate (links : List J) (p t u e : J → Nat) (a z m : Nat)
    (pos : 0 < m)
    (localBound : ∀ l ∈ links, m*(u l+2*p l) ≤ 2*m*t l + e l)
    (count : a ≤ total links p)
    (cost : total links e ≤ m*(2*d*z)) :
    2*a + total links u ≤ 2*total links t + 2*d*z := by
  have sum : total links (fun l => m*(u l+2*p l)) ≤
      total links (fun l => 2*m*t l+e l) := total_le_total localBound
  simp only [total_add,total_scale_left] at sum
  have cmp : m*(total links u+2*total links p) ≤
      m*(2*total links t+2*d*z) := by
    rw [Nat.mul_add m (2*_)]
    rw [←Nat.mul_assoc m 2,Nat.mul_comm m 2];omega
  have := Nat.le_of_mul_le_mul_left cmp pos
  omega

/-- Level zero is distance three. t counts all outgoing requests, a the original
pairs, and z the original even sites. The last level may have surplus. -/
theorem unfold_levels (a z t : Nat → Nat) (i n : Nat)
    (step : ∀ j, i ≤ j → j < i+n →
       2*((4*d*2^j)*a j) + t (j+1) ≤ 2*t j + 2*d*z j) :
    (4*d*2^i)*span a i n ≤ t i + d*span z i n := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih =>
    have next := ih (i+1) (fun j l u => step j (by omega) (by omega))
    have cur := step i (by omega) (by omega)
    rw [Nat.pow_succ,←Nat.mul_assoc (4*d),Nat.mul_comm _ 2,
      Nat.mul_assoc 2] at next
    rw [span,span,Nat.mul_add,Nat.mul_add d]
    rw [Nat.mul_assoc 2 d] at cur
    omega

/-- Conversion of finite per-comparison inequalities to a loss bound.
The initial pair inventory at level zero may also include direct loose sites. -/
theorem level_bound (links : List J) (p t e : Nat → J → Nat)
    (a z choices : Nat → Nat) (n : Nat)
    (pos : ∀ i,i<n → 0 < choices i)
    (route : ∀ i,i<n → ∀ l ∈ links,
      choices i*(t (i+1) l+2*p i l) ≤ 2*choices i*t i l+e i l)
    (copies : ∀ i,i<n → (4*d*2^i)*a i ≤ total links (p i))
    (loss : ∀ i,i<n → total links (e i) ≤ choices i*(2*d*z i)) :
    4*d*span a 0 n ≤ total links (t 0) + d*span z 0 n := by
  have q := unfold_levels (d:=d) a z (fun i => total links (t i)) 0 n (by
    intro i _ b;have l : i<n := by omega
    exact aggregate links (p i) (t i) (t (i+1)) (e i) _ _ _ (pos i l)
      (route i l) (copies i l) (loss i l))
  simpa using q

theorem order_control {B Q F E P T : Nat} (pos : 0 < d)
    (sweeps : 4*d*P ≤ T+d*E)
    (groups : 2*d*B+T ≤ 2*d*Q+d*E) :
    B+2*P+F ≤ Q+F+E := by
  have w : 2*d*(B+2*P) ≤ 2*d*(Q+E) := by
    rw [Nat.mul_add,Nat.mul_add (2*d) Q,←Nat.mul_assoc (2*d) 2,
      Nat.mul_comm (2*d) 2,←Nat.mul_assoc 2 2 d]
    rw [Nat.mul_assoc 2 d E]
    change 2*d*B + 4*d*P ≤ 2*d*Q + 2*(d*E)
    omega
  have := Nat.le_of_mul_le_mul_left w (by omega : 0<2*d)
  omega
end Prepub.Batching
