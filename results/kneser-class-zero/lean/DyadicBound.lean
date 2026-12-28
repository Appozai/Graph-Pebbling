import DyadicStock
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {m t : Nat} {L : List (Board V)}
    {C A : Board V} {y : V}

theorem count_losses (r : Rigid G (2^m) L) :
    ∃ g, L.length < (g+1)*(G.order*(2^m-1)+1) ∧
      mass G (sumBoards L) + g*2^m ≤ L.length * 2^m + G.order*(2^m-1) := by
  induction e : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    by_cases small : L.length ≤ G.order*(2^m-1)
    · refine ⟨0,by rw [Nat.one_mul]; omega,?_⟩
      have u := rigid_short (Nat.pow_pos (by decide)) r
      rw [Nat.zero_mul,Nat.add_zero,← e]; omega
    obtain ⟨S,T,s,u,p,b,z,len,eq⟩ := short_zero G m (L:=L) (by omega)
    have rt : Rigid G (2^m) T := fun X x => r X (x.trans u)
    obtain ⟨g,w,h⟩ := ih T.length (by omega) rt rfl
    have loss := rigid_loss (Nat.pow_pos (by decide)) r s p z
    refine ⟨g+1,?_,?_⟩
    · rw [Nat.succ_mul (g+1)]
      omega
    rw [← eq,mass_add,Nat.succ_mul g,← e,← len,Nat.add_mul]
    omega

/-- A polynomial in order and the cost of the longest shortest path. -/
def threshold (n q : Nat) := n * (n*(q-1)+1)

theorem dyadic_bound [DecidableEq V]
    (big : t*2^m < mass G C + G.order)
    (win : Delivers G (addBoard C A) y t) (hard : ¬ Peel G (2^m) C A y t) :
    t ≤ threshold G.order (2^m) := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
    obtain ⟨L,len,e,r⟩ := rigid_packets win hard
    obtain ⟨g,l,h⟩ := count_losses r
    rw [len,e] at h
    rw [len] at l
    have pos : 0 < 2^m := Nat.pow_pos (by decide)
    have eq : G.order * (2^m-1) + G.order = G.order*2^m := by
      rw [← Nat.mul_succ]; exact congrArg (fun k => G.order*k) (by omega)
    have a : g < G.order := by
      apply Nat.lt_of_not_ge
      intro b
      have := Nat.mul_le_mul_right (2^m) b
      omega
    exact Nat.le_trans (Nat.le_of_lt l) (Nat.mul_le_mul_right _ a)

end Prepub.Demand
