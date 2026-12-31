import CutAudit
import Hubs
import OrbitMain
import PeakLimit
import TenFinite
/- Summary of the remaining cases after the unconditional class theorems, as one
equivalence with the frozen target, and the axioms of every load-bearing node. This is bookkeeping, not progress. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven
namespace Frontier
set_option autoImplicit false

/-- Every distance is at most `D`. -/
def Diam {V : Type} (G : Graph V) (D : Nat) : Prop := ∀ x y, ∃ d, d ≤ D ∧ WalkLen G x y d

/-- What a graph must satisfy to be outside every closed class below. -/
def Left {V : Type} [DecidableEq V] (G : Graph V) : Prop := ∀ (r : V) (D : Nat), Diam G D →
  3 ≤ D ∧ sites G (G.adj r) < Orbit.bound D ∧ 2 * TenAtoms.width G r + 2 < 3 * TenJoint.cutoff D ∧
    (D = 3 → TenAtoms.width G r ≤ 10 ∧ G.order ≤ 478)

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t V _ G c tr => ?_⟩
  apply Classical.byContradiction; intro no
  refine no (t V G c tr fun r D dm => ?_)
  have three : 3 ≤ D := by
    apply Nat.le_of_not_lt; intro l
    exact no (Base.transitive_two c (fun x y => by obtain ⟨d, k, w⟩ := dm x y; exact ⟨d, by omega, w⟩) r (tr r)).2
  refine ⟨three, ?_, ?_, fun e => ?_⟩
  · apply Nat.lt_of_not_le; intro l
    exact no (Orbit.wide c (tr r) (fun v => dm v r) (by omega) l)
  · apply Nat.lt_of_not_le; intro l
    exact no (TenJoint.joint_degree c (tr r) (fun v => dm v r) l)
  · subst e
    exact ⟨Nat.le_of_not_lt fun l => no (TenCross.degree_ten c (tr r) (fun v => dm v r) l),
      TenPeak.order_bound c (tr r) (fun v => dm v r) no⟩

/-- For each diameter only finitely many graphs are left, with an explicit order bound. -/
theorem finite {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} (c : Connected G) (tr : TransitiveAt G r)
    (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d) (D1 : 1 ≤ D) (no : ¬ HasGlobal2PP G c) :
    G.order ≤ Orbit.bound D ^ D := by
  have deg : sites G (G.adj r) < Orbit.bound D := Nat.lt_of_not_le fun l => no (Orbit.wide c tr rad D1 l)
  have w : TenAtoms.width G r ≤ sites G (G.adj r) + 1 := by
    have := sites_or (G := G) (fun v => v = r) (G.adj r)
    rw [sites_eq] at this
    show sites G (fun u => u = r ∨ G.adj r u) ≤ _
    omega
  have l : G.order ≤ TenSym.volume c r D := by
    rw [← Seven.total_one (G := G)]
    apply total_le_total
    intro x _
    obtain ⟨n, lt, k⟩ := rad x
    have h := Nat.le_trans ((Prepub.Demand.metric c r x).2 _ (GraphPebbling.Core.walkLen_symm k)) lt
    simp [TenSym.ball, h]
  exact Nat.le_trans l (Nat.le_trans (TenNext.volume_bound c tr D) (Nat.pow_le_pow_left (by omega) _))
end Frontier
#print axioms Frontier.finite
#print axioms Frontier.frontier
#print axioms Base.transitive_two
#print axioms Base.regular_two
#print axioms TenCross.degree_ten
#print axioms TenCross.nine_residue
#print axioms TenPeak.order_bound
#print axioms TenPeak.degree_nine_cases
#print axioms TenJoint.joint_degree
#print axioms Orbit.wide
#print axioms Sym.balanced
#print axioms Carry.gather
#print axioms Cut.close_nine
#print axioms Cut.flat_tall
#print axioms Cut.flat_nine
#print axioms Cut.flat_three
#print axioms Cut.flat_pressure
#print axioms Cut.cut_reduction
#print axioms Cut.fill_iff
#print axioms Cert.two_paid
#print axioms Chain.full_parts
#print axioms Hubs.thick
#print axioms Root.settles
#print axioms Root.join
#print axioms Middle.join
#print axioms Odd.join
#print axioms Far.parts
#print axioms Far.even_cycle_cube
#print axioms Odd.odd_cycle
