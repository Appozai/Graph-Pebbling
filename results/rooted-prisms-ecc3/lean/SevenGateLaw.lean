import SevenPairDoor
import SevenGates

/-! # The gate law
    `gates_law`: in a loss, number the sites 1 (a start region around a pair or any other site), 2 (first gates), 3 (between), 4 (second gates), 0 (the
    rest, the root included), so that region 1 leads only to 1 and 2, and 2, 3 lead to anything but 0. Then
      (even donor sites, the root counted) + 6 < gates + (donor pairs).
    `six_gates`: for price `n`, `odd B + pairs B = n + 1`: at least six gates. Any number of pairs, and the start is any site.
    This is `price_layers` applied to the donor layer. It does not close `LeastLeft`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- **The gate law.** -/
theorem gates_law {p : Nat} (up : HasRootedUpper G r 1 p) (gap : p + 1 ≤ oddCount G B + pairSum G B) (k : V → Nat) (kr : k r = 0) {x : V} (kx : k x = 1)
    (one : ∀ u v, G.adj u v → k u = 1 → k v = 1 ∨ k v = 2)
    (mid : ∀ u v, G.adj u v → k u = 2 ∨ k u = 3 → k v = 1 ∨ k v = 2 ∨ k v = 3 ∨ k v = 4) (cap : ∀ v, k v ≤ 4) :
    evenCount G B + 6 < sites G (fun v => k v = 2 ∨ k v = 4) + pairSum G B :=
  price_layers (C:=B) (fun L h => up L (by omega)) k kr kx one mid cap

/-- **Six gates**, for `p = n` and surplus one. -/
theorem six_gates (up : HasRootedUpper G r 1 G.order) (gap : oddCount G B + pairSum G B = G.order + 1) (k : V → Nat) (kr : k r = 0) {x : V} (kx : k x = 1)
    (one : ∀ u v, G.adj u v → k u = 1 → k v = 1 ∨ k v = 2)
    (mid : ∀ u v, G.adj u v → k u = 2 ∨ k u = 3 → k v = 1 ∨ k v = 2 ∨ k v = 3 ∨ k v = 4) (cap : ∀ v, k v ≤ 4) :
    6 ≤ sites G (fun v => k v = 2 ∨ k v = 4) := by
  have h := gates_law (B:=B) up (by omega) k kr kx one mid cap
  have e := evenCount_add_oddCount G B
  omega
end Seven
#print axioms Seven.gates_law
#print axioms Seven.six_gates
