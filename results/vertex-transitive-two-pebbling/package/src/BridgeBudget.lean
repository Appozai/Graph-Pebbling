import BridgeEven
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenBridge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross
variable {m a k n : Nat} {A C : V → Prop}

variable {W : Board V}

def leftOver (B W : Board V) : Board V := fun x => B x - W x

theorem split_eq (le : leBoard W B) : addBoard W (leftOver B W) = B := by
  funext x
  have := le x
  simp only [addBoard,leftOver]; omega

theorem residual_loss (bad : ¬ Delivers G B r 2) (le : leBoard W B) (win : Solves G W r) :
    ¬ Solves G (leftOver B W) r := by
  intro w
  exact bad ((delivers_split G B r 1 1).mpr
    ⟨W,_,by rw [split_eq le]; exact leBoard_refl _,win,w⟩)

theorem loss_price (c : Connected G) (bad : ¬ Solves G R r) :
    mass G R + sites G (Blocked G r R) < piRooted G c r 1 := by
  rw [← mass_topUp]
  exact piRooted_gt_of_fail G c r 1 (fun h => bad (remove_padding h))

theorem shortfall (c : Connected G) (bad : ¬ Delivers G B r 2) (le : leBoard W B)
    (win : Solves G W r) :
    mass G B + sites G (Blocked G r (leftOver B W)) < piRooted G c r 1 + mass G W := by
  have eq := mass_add G W (leftOver B W)
  rw [split_eq le] at eq
  have bound := loss_price c (residual_loss bad le win)
  omega

-- A single joint certificate at any diameter.
theorem delivery (c : Connected G) (le : leBoard W B) (win : Solves G W r)
    (budget : piRooted G c r 1 + mass G W ≤ mass G B + sites G (Blocked G r (leftOver B W))) :
    Delivers G B r 2 := by
  apply Classical.byContradiction
  intro bad
  exact Nat.not_le_of_lt (shortfall c bad le win) budget

theorem via_budget (c : Connected G) (tr : TransitiveAt G r)
    (h : ∀ B, Candidate G c r B → ∃ W, leBoard W B ∧ Solves G W r ∧
      piRooted G c r 1 + mass G W ≤ mass G B + sites G (Blocked G r (leftOver B W))) :
    HasGlobal2PP G c := by
  apply (reduction c tr).mpr
  intro B b
  obtain ⟨_,l,d,t⟩ := h B b
  exact delivery c l d t

structure Critical (G : Graph V) (c : Connected G) (r : V) (R : Board V) : Prop where
  loses : ¬ Solves G R r
  size : mass G R + 1 = piRooted G c r 1
  refill : ∀ v, v ≠ r → R v % 2 = 0 → Solves G (clearPile R v) v
  extra : ∀ v, Solves G (addBoard R (single v 1)) r

theorem unit_gap (c : Connected G) (bad : ¬ Delivers G B r 2) (le : leBoard W B)
    (win : Solves G W r) (gap : piRooted G c r 1 + mass G W ≤ mass G B + 1) :
    Critical G c r (leftOver B W) := by
  have eq := mass_add G W (leftOver B W)
  rw [split_eq le] at eq
  have no := residual_loss bad le win
  have l := loss_price c no
  refine ⟨no,by omega,?_,?_⟩
  · intro v ne even
    apply Classical.byContradiction; intro off
    have drop := sites_drop (G:=G) (p:=Blocked G r (leftOver B W)) (a:=v) ⟨ne,even,off⟩
    omega
  intro v
  apply (piRooted_spec G c r 1).1
  rw [mass_add,mass_single]; omega
end TenBridge
#print axioms TenBridge.loss_price
#print axioms TenBridge.shortfall
#print axioms TenBridge.delivery
#print axioms TenBridge.via_budget
#print axioms TenBridge.unit_gap
