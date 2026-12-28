import GateCoverPrice
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.GateRow
open Diagonal Charge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x z : V} {s i j : W}
  {C D : Board (V × W)} {U Y : Board W} {F : V → Bool}

noncomputable def closed (G : Graph V) (r : V) : Board V := by
  classical
  exact fun y => if Near G y r then 1 else 0

theorem short (e : Near G x z) : ∃ a, a ≤ 1 ∧ WalkLen G x z a := by
  rcases e with rfl | h
  · exact ⟨0,by decide,.refl _⟩
  exact ⟨1,by decide,.step h (.refl _)⟩

theorem decay (T : Strategy G r) (d : Nat)
    (away : ∀ a, WalkLen G x r a → d+2 ≤ a) :
    2^d*T.w x ≤ T.w T.hub := by
  induction d generalizing x with
  | zero => simpa using T.cap x
  | succ d ih =>
    by_cases p : 0 < T.w x
    · have no : ¬ Near G x T.hub := by
        intro e
        obtain ⟨_,k,a⟩ := short e
        obtain ⟨_,m,b⟩ := short T.near
        have := away _ (walkLen_trans a b)
        omega
      obtain ⟨y,h,l⟩ := T.up x p no
      have k := ih (x:=y) (fun t w => by have := away _ (.step h w); omega)
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ l) k
    simp [Nat.eq_zero_of_not_pos p]

theorem hub_total (T : Strategy G r) :
    T.w T.hub ≤ mass G (fun y => closed G r y * T.w y) := by
  have p := le_total_of_mem (f:=fun y => closed G r y * T.w y) (G.complete T.hub)
  simpa [closed,T.near,mass] using p

theorem limit_cost {p d : Nat} (t : Certificate G r p)
    (away : ∀ a, WalkLen G x r a → d+2 ≤ a) :
    G.order + 2^d ≤ p + mass G (closed G r) := by
  classical
  obtain ⟨L,u,v,w,c⟩ := t
  let A := combined L
  have pos : 0 < u := by
    have l : total L credit ≤ combined L r := by
      apply total_le_total
      intro a _
      unfold credit
      split
      · next k => rw [k]; exact Nat.le_refl _
      exact Nat.zero_le _
    have k : combined L r ≤ mass G (combined L) := le_total_of_mem (G.complete r)
    by_cases e : u=0
    · simp [e] at w; omega
    omega
  have low : 2^d*u ≤ mass G (fun y => closed G r y * A y) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (v x))
    unfold combined
    rw [←total_scale_left]
    have k := total_le_total (xs:=L) (fun a _ =>
      Nat.le_trans (decay a d away) (hub_total a))
    refine Nat.le_trans k (Nat.le_of_eq ?_)
    unfold mass
    rw [← transpose G.verts L (fun a y => closed G r y * a.w y)]
    apply total_congr
    intro y _
    exact total_scale_left _ _ _
  have q : leBoard (addBoard (fun y => closed G r y * A y) (fun _ => u))
      (addBoard A (fun y => u * closed G r y)) := by
    intro y
    by_cases h : Near G y r
    · simp [addBoard,closed,h]
    simpa [addBoard,closed,h,A] using v y
  have k := mass_mono G q
  rw [mass_add,mass_add,show mass G (fun _ => u) = G.order*u from total_const _ _,
    show mass G (fun y => u*closed G r y) = u*mass G (closed G r)
      from total_scale_left _ _ _, Nat.mul_comm G.order] at k
  rw [Nat.mul_comm] at low
  change mass G A ≤ _ at w
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add,Nat.mul_add]
  omega

end Prepub.GateRow
