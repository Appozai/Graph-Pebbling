import VertexFree
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.VertexCut
open Prepub.Table
variable {V : Type} [DecidableEq V] {G : Graph V} {B D X : Board V} {F : Moves V}
set_option maxHeartbeats 1500000

open Prepub.Demand
variable {m : Nat} {H : Board V}

omit [DecidableEq V] in
theorem part_scale (G : Graph V) (p : V → Bool) (m : Nat) (B : Board V) :
    part G p (scale m B) = m * part G p B := by
  unfold part mass
  rw [← total_scale_left]
  apply total_congr
  intro i _
  cases g : p i <;> simp [scale]

omit [DecidableEq V] in
theorem part_order (G : Graph V) (p : V → Bool) (a : leBoard B X) :
    part G p B ≤ part G p X := by
  apply mass_mono
  intro i
  cases j : p i <;> simp [j,a i]

/-- Simultaneous obstruction for every way of rounding a scaled plan.
    H is any surplus at the end of the scaled plan. -/
theorem discrepancy (loss : ¬ CoversDist G B D)
    (h : Test G (scale m B) (addBoard (scale m D) H) X)
    (Y E L : Board V) (eq : addBoard (scale m Y) L = addBoard X E) :
    ∃ c : Cut G, m + part G (inner c) H + part G (inner c) L + part G (mid G c) E ≤
      part G (inner c) E + part G (mid G c) L := by
  obtain ⟨c,g⟩ := defeat loss Y
  have a := h c
  rw [part_add,part_add,part_scale,part_scale] at a
  have i := congrArg (part G (inner c)) eq
  have j := congrArg (part G (mid G c)) eq
  rw [part_add,part_add,part_scale] at i j
  have e := Nat.mul_le_mul_left m g
  simp only [Nat.mul_add,Nat.mul_one] at e
  exact ⟨c,by omega⟩

/-- Rounding up costs only the unreserved portion of the error.
    The boundary error helps. -/
theorem shortage (loss : ¬ CoversDist G B D)
    (h : Test G (scale m B) (addBoard (scale m D) H) X)
    (Y E : Board V) (eq : scale m Y = addBoard X E) :
    ∃ c : Cut G, m + part G (inner c) H + part G (mid G c) E ≤ part G (inner c) E := by
  obtain ⟨c,a⟩ := discrepancy loss h Y E (fun _ => 0)
    (by rw [show addBoard (scale m Y) (fun _ => 0) = scale m Y from rfl,eq])
  have z : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
  have zero (p : V → Bool) : part G p (fun _ => 0) = 0 := by simp [part,z]
  rw [zero,zero] at a
  exact ⟨c,by omega⟩

def odds (X : Board V) : Board V := fun i => X i % 2
def exposed (X H : Board V) : Board V := fun i => odds X i - H i

theorem double_loss (loss : ¬ CoversDist G B D)
    (h : Test G (scale 2 B) (addBoard (scale 2 D) H) X) :
    ∃ c : Cut G, 2 + part G (mid G c) (odds X) ≤ part G (inner c) (exposed X H) := by
  obtain ⟨c,a⟩ := shortage loss h (fun i => (X i + 1)/2) (odds X)
    (by funext i; simp only [scale,addBoard,odds]; omega)
  have g : leBoard (odds X) (addBoard (exposed X H) H) := by
    intro i; simp only [exposed,addBoard]; omega
  have i := part_order G (inner c) g
  rw [part_add] at i
  exact ⟨c,by omega⟩

def error (m : Nat) (X : Board V) : Board V := fun i => (m - X i % m) % m
def rounded (m : Nat) (X : Board V) : Board V := fun i =>
  X i / m + if X i % m = 0 then 0 else 1

omit [DecidableEq V] in
theorem round_eq (p : 0 < m) (X : Board V) :
    scale m (rounded m X) = addBoard X (error m X) := by
  funext i
  simp only [scale,rounded,error,addBoard,Nat.mul_add]
  have u := Nat.mod_add_div (X i) m
  have t := Nat.mod_lt (X i) p
  by_cases e : X i % m = 0
  · simp [e] at u ⊢; omega
  simp [e,Nat.mod_eq_of_lt (show m-X i % m < m by omega)]
  omega

end Prepub.VertexCut
