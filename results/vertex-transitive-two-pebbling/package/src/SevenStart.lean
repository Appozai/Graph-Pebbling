import PrismComplete
import PrismRatio
import TransferExact
import VertexFree

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option maxHeartbeats 1500000

/-- The reduced six-pair target assertion. -/
def Goal : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 →
    piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1 ≤
      2 * piRooted G c r 1

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
  {C : Board (V × Fin 2)}

/-- Necessary conditions only. None asserts failure on the whole prism. -/
structure Residual (G : Graph V) (c : Connected G) (r : V)
    (C : Board (V × Fin 2)) : Prop where
  size : mass (Cart G K2Graph) C = 2 * piRooted G c r 1
  empty : fibre C 0 r = 0
  many : 3 ≤ mass G (fibre C 0)
  outside : 2*piRooted G c r 1 + 2 < 2*G.order + mass G (fibre C 0) ∨
    piRooted G c r 1 < mass G (fibre C 0) + 11
  donor : IsOdd2PPFailure G r (piRooted G c r 1) (fibre C 1)
  sweepA : mass G (fibre C 0) + pairSum G (fibre C 1) < piRooted G c r 1
  sweepB : mass G (fibre C 1) + pairSum G (fibre C 0) < piRooted G c r 2
  budget : 5 + (2*piRooted G c r 1 - piRooted G c r 2) + pairSum G (fibre C 0)
      + evenPileCount G (fibre C 1) ≤ G.order

theorem residual (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    (size : mass (Cart G K2Graph) C = 2 * piRooted G c r 1)
    (bad : ¬ Solves (Cart G K2Graph) C (r,0)) : Residual G c r C := by
  have full := Nat.le_of_eq size.symm
  have h := blocked (piRooted_spec G c r 1).1 size bad
  obtain ⟨a,b⟩ := PrismRatio.both_sweeps c bad
  refine ⟨size,h.empty,?_,?_,h.failure,a,b,?_⟩
  · exact Nat.le_of_not_lt (fun t => bad (Prepub.Last.prism c d k C full (by omega)))
  · apply Classical.byContradiction
    intro t
    exact bad (Prepub.Prism.receiver c d k C full (by omega) (by omega))
  · have u := PrismRatio.connected_budget c (by decide : 1 ≤ 2) k bad full
    omega

/-- It suffices to solve every residual board. Conversely a proof of Goal solves them. -/
theorem reduce : Goal ↔
    ∀ (X : Type) [DecidableEq X] (H : Graph X) (g : Connected H) (x : X),
      Within H x → IsKConnected H 2 → ∀ B : Board (X × Fin 2),
      Residual H g x B → Solves (Cart H K2Graph) B (x,0) := by
  constructor
  · intro h X inst H g x d k B t
    exact (piRooted_spec _ (Cart_connected g edge_connected) (x,0) 1).1 B
      (Nat.le_trans (h X H g x d k) (Nat.le_of_eq t.size.symm))
  intro h X inst H g x d k
  apply piRooted_le_of_upper
  intro B full
  obtain ⟨A,le,eq⟩ := trim_board _ B _ full
  apply solves_mono _ le
  apply Classical.byContradiction
  intro bad
  exact bad (h X H g x d k A (residual g d k eq bad))

/-- Sufficient route, one receiver board shared by every cut. -/
theorem joint (h : ∃ W, Solves G W r ∧ ∀ t : Prepub.Cut G,
    Prepub.CrossingCut.load t (Prepub.CrossingCut.need (fibre C 0) W) ≤
      Prepub.CrossingCut.bound t (fibre C 1)) : Solves (Cart G K2Graph) C (r,0) := by
  obtain ⟨E,s,w⟩ := (Prepub.CrossingCut.receiver r (fibre C 0) (fibre C 1)).mpr h
  exact receive (zeroLossReach_to_reach s) w

/-- Exact route, unrestricted moves on both layers. -/
theorem unrestricted :
    Solves (Cart G K2Graph) C (r,0) ↔
    ∃ X, Prepub.VertexCut.Test (Cart G K2Graph) C (single (r,0) 1) X :=
  solves_iff_delivers_one.trans (delivers_iff_coversDist_single.trans Prepub.VertexCut.iff_test)

/-- A certified upper bound on the base price suffices for the negative route. -/
theorem refute (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {p : Nat} (cap : HasRootedUpper G r 1 p)
    (size : 2*p ≤ mass (Cart G K2Graph) C)
    (bad : ¬ Solves (Cart G K2Graph) C (r,0)) : ¬ Goal := by
  intro h
  have a := piRooted_le_of_upper G c r 1 cap
  have b := h V G c r d k
  have e := piRooted_gt_of_fail _ (Cart_connected c edge_connected) (r,0) 1 (B:=C) bad
  omega
end Seven
