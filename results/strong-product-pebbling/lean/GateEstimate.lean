import GateWeights
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.GateRow
open scoped Classical
open Diagonal Charge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x z : V} {s i j : W}
  {C D : Board (V × W)} {U Y : Board W} {F : V → Bool}

variable (T : Strategy G r)
def credit (T : Strategy G r) := if T.hub=r then T.w T.hub else 0

theorem weighted (b : Connected H) (ord : 2 ≤ H.order)
    (bad : Miss (Strong G H) C (r,s)) :
    value G H T.w C + credit T ≤
      H.order * mass G T.w + (piRooted H b s 1 - H.order)*T.w T.hub := by
  obtain ⟨D,u,a,l⟩ := settle T bad
  have n : around T T.hub = false := by simp [around,G.irrefl]
  have w := bound b ord T.near n (fun x p => by simpa [around] using p) u
  have k := total_le_total (xs:=H.verts) (fun i _ => column T a i)
  rw [total_add,total_const,total_add,total_const,total_scale_left] at k
  have e : value G H T.w D = total H.verts (fun i =>
      mass G (fun x => T.w x * D (x,i))) :=
    mass_cart_eq_sum_fibres G H (fun v => T.w v.1 * D v)
  rw [← e] at k
  change value G H T.w D + H.order*T.w T.hub ≤ H.order*mass G T.w +
    T.w T.hub * mass H (score G (around T) T.hub D) at k
  have m := Nat.mul_le_mul_left (T.w T.hub) w
  rw [Nat.mul_add,Nat.mul_comm (T.w T.hub) (piRooted H b s 1)] at m
  have y : (piRooted H b s 1-H.order)*T.w T.hub + H.order*T.w T.hub =
      piRooted H b s 1 * T.w T.hub := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (piRooted_ge_order H b s)]
  unfold credit
  by_cases p : T.hub = r <;> simp only [p,ite_true,ite_false,Nat.mul_one,Nat.mul_zero] at m k y ⊢ <;> omega

theorem single_bound (b : Connected H) (ord : 2 ≤ H.order)
    (bad : Miss (Strong G H) C (r,s)) :
    value G H T.w C + credit T ≤ piRooted H b s 1 * mass G T.w := by
  apply Nat.le_trans (weighted T b ord bad)
  have a : T.w T.hub ≤ mass G T.w := le_total_of_mem (G.complete _)
  have u := Nat.add_le_add_left (Nat.mul_le_mul_left (piRooted H b s 1-H.order) a)
    (H.order * mass G T.w)
  rw [← Nat.add_mul,Nat.add_sub_of_le (piRooted_ge_order H b s)] at u
  exact u

def combined (L : List (Strategy G r)) : Board V := fun x => total L (fun t => t.w x)

theorem sum_weights (G : Graph V) {r : V} (L : List (Strategy G r)) :
    mass G (combined L) = total L (fun t => mass G t.w) :=
  transpose G.verts L (fun t => t.w)

theorem sum_bounds (b : Connected H) (ord : 2 ≤ H.order)
    (bad : Miss (Strong G H) C (r,s)) (L : List (Strategy G r)) :
    value G H (combined L) C + total L credit ≤
      piRooted H b s 1 * mass G (combined L) := by
  have m := total_le_total (xs:=L) (fun t _ => single_bound t b ord bad)
  rw [total_add,total_scale_left,← sum_weights] at m
  suffices value G H (combined L) C = total L (fun t => value G H t.w C) by
    rw [this]; exact m
  unfold value mass
  rw [← transpose (Strong G H).verts L (fun t v => t.w v.1 * C v)]
  apply total_congr
  intro v _
  rw [Nat.mul_comm]
  simp only [Nat.mul_comm _ (C v),total_scale_left,combined]

end Prepub.GateRow
