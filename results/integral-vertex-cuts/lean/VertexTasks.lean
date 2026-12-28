import VertexObstruction
import TargetSphere
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.VertexCut
open Prepub.Table
variable {V : Type} [DecidableEq V] {G : Graph V} {B D X : Board V} {F : Moves V}
set_option maxHeartbeats 1500000

open Prepub.Demand

/-- When every isolated stack of m wins, multiplying any stock of
    mass m by m suffices for m simultaneous copies of the demand. -/
theorem stacks {m : Nat} (h : ∀ x, CoversDist G (single x m) D) (C : Board V) :
    CoversDist G (scale m C) (scale (mass G C) D) := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      rw [z]
      exact ⟨_,.refl _,by intro i; simp [scale]⟩
    obtain ⟨x,l⟩ := positive_site (G:=G) (B:=C) (by omega)
    obtain ⟨R,e,_,w⟩ := take_pile G (a:=1) l
    have u := coversDist_add G (ih _ (show mass G R < n by omega) R rfl) (h x)
    rw [show scale m C = addBoard (scale m R) (single x m) by
      rw [e]
      funext i; by_cases a : i=x <;> simp [scale,addBoard,single,a,Nat.mul_add]]
    rw [show n = mass G R + 1 by omega]
    rw [show scale (mass G R + 1) D = addBoard (scale (mass G R) D) D by
      funext i; simp [scale,addBoard,Nat.add_mul]]
    exact u

theorem target (h : Connected G) (p : 0 < mass G D)
    (cash : piK G h (mass G D) + 1 ≤ mass G B + supportSize G D) :
    Obstruction G B D (mass G B) ↔ ¬ CoversDist G B D := by
  have s := slope_support h D p
  obtain ⟨x,_⟩ := positive_site p
  have a := Nat.le_trans (mass_le_bill G (cost_pos h) D x) (bill_le h D x)
  apply obstruction_iff (by omega)
  apply stacks
  intro i
  have := bill_le h D i
  exact from_pile h D i _ (by simp [single]; omega)

theorem ordinary (h : Connected G) (p : 0 < mass G D)
    (cash : piK G h (mass G D) ≤ mass G B) :
    Obstruction G B D (mass G B) ↔ ¬ CoversDist G B D := by
  have := (TargetSaving.size G D p).1
  exact target h p (by omega)

/-- Superpose one pure play per demanded unit. -/
theorem combine {t : Nat} (h : ∀ i, Delivers G B i t) (D : Board V) :
    CoversDist G (scale (mass G D) B) (scale t D) := by
  induction hn : mass G D using Nat.strongRecOn generalizing D with
  | ind n ih =>
    by_cases z : n=0
    · have m : mass G D = 0 := by omega
      refine ⟨_,.refl _,?_⟩
      intro i
      have l := total_eq_zero_iff.mp m i (G.complete i)
      simp [scale,l]
    obtain ⟨x,l⟩ := positive_site (G:=G) (B:=D) (by omega)
    obtain ⟨R,e,_,w⟩ := take_pile G (a:=1) l
    have u := coversDist_add G (ih _ (show mass G R < n by omega) R rfl)
      (delivers_iff_coversDist_single.mp (h x))
    rw [show scale t D = addBoard (scale t R) (single x t) by
      rw [e]
      funext i; by_cases a : i=x <;> simp [scale,addBoard,single,a,Nat.mul_add]]
    rw [show n = mass G R + 1 by omega]
    rw [show scale (mass G R + 1) B = addBoard (scale (mass G R) B) B by
      funext i; simp [scale,addBoard,Nat.add_mul]]
    exact u

theorem at_demand_scale (h : Connected G) (p : 0 < mass G D)
    (cash : piK G h (mass G D) ≤ mass G B) :
    Obstruction G B D (mass G D) ↔ ¬ CoversDist G B D :=
  obstruction_iff p (combine (fun i => (piK_spec G h _).1 i B cash) D)

end Prepub.VertexCut
