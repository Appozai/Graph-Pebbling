import DemandMetric
open GraphPebbling.Core Prepub.Demand

namespace Prepub.FreeSites
variable {V : Type} [DecidableEq V] {G : Graph V} {A w : Board V} {x r : V} {t : Nat}

/-- One free initial pebble at each selected vertex. At those vertices the
    outgoing price is w, at the other vertices it is twice w. -/
theorem price (h : Connected G) (hw : w x = 1) (hr : A r = 0)
    (bit : ∀ v, A v ≤ 1)
    (edge : ∀ u v, G.adj u v → w v ≤ if A u = 0 then 2 * w u else w u)
    (pos : 0 < t * w r) :
    t * w r + mass G A ≤ piRooted G h r t := by
  let k := t * w r - 1
  let B := addBoard (single x k) A
  let f : V → Nat → Nat := fun v j => (j - A v) * w v
  let c := fun u => if A u = 0 then 2 * w u else w u
  have pay (u : V) (j : Nat) : f u j + c u ≤ f u (j+2) := by
    have := bit u
    by_cases e : A u = 0
    · simp [f,c,e,Nat.add_mul]
    · have e1 : A u = 1 := by omega
      simp only [f,c,e1,show j + 2 - 1 = j + 1 by omega,Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
  have gain (u v : V) (e : G.adj u v) (j : Nat) : f v (j+1) ≤ f v j + c u := by
    have a := Nat.mul_le_mul_right (w v) (show j+1-A v ≤ (j-A v)+1 by omega)
    rw [Nat.succ_mul] at a
    exact Nat.le_trans a (Nat.add_le_add_left (edge u v e) _)
  have init : (fun v => f v (B v)) = single x k := by
    funext v
    by_cases e : v = x
    · subst v; simp [f,B,addBoard,single,hw]
    · simp [f,B,addBoard,single,e]
  have loss : ¬ Delivers G B r t := by
    rintro ⟨E,p,done⟩
    have q := tariff G f c gain pay p
    rw [init,show total G.verts (single x k) = k from mass_single G x k] at q
    have z := Nat.le_trans (le_total_of_mem (f:=fun v => f v (E v)) (G.complete r)) q
    simp only [f, hr, Nat.sub_zero] at z
    have := Nat.mul_le_mul_right (w r) done
    unfold k at z; omega
  have b := piRooted_gt_of_fail G h r t loss
  unfold B at b
  rw [mass_add,mass_single] at b
  unfold k at b; omega

/-- The two open balls about x and r may leave a gap. Every site in
    that gap can carry its own initial singleton simultaneously. -/
theorem gap (h : Connected G) {m j : Nat} (dist : d h r x = m)
    (ht : 0 < t) (ar : A r = 0) (bit : ∀ v, A v ≤ 1)
    (out : ∀ v, 0 < A v → j ≤ d h x v ∧ m < j + d h r v) :
    t * 2^m + mass G A ≤ piRooted G h r t := by
  let L := fun v => max (m - d h r v) (min j (d h x v))
  have self (v : V) : d h v v = 0 := Nat.le_zero.mp ((metric h v v).2 0 (.refl v))
  have lx : L x = 0 := by simp [L,dist,self]
  have lr : m ≤ L r := by simp [L,self]; omega
  have ledge (u v : V) (e : G.adj u v) :
      2 ^ L v ≤ if A u = 0 then 2 * 2 ^ L u else 2 ^ L u := by
    have a := dist_step h x e
    have b := dist_step h r (G.symm e)
    split
    · rw [Nat.mul_comm 2, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)
    · next ne =>
      obtain ⟨_, _⟩ := out u (by omega)
      exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)
  have dom := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0 < 2) lr)
  exact Nat.le_trans (Nat.add_le_add_right dom _)
    (price (w := fun v => 2 ^ L v) (x:=x) h (by simp [lx]) ar bit ledge
      (Nat.mul_pos ht Nat.one_le_two_pow))
end Prepub.FreeSites
