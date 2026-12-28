import SevenNearUnits
import SevenCommonGate

/-! # A region whose gates are shut
    `gate_shut`: let `Z` be a set of sites with `p + |Z| ≤ n + 5` (any five sites for `p = n`). A region outside `Z` and `r` whose only outer neighbours lie in `Z`
    has a gate `z` next to it with a way from `z` to the root that meets no other site of `Z`. If every such gate is shut, the price is violated. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- **Shut gates contradict the price.** -/
theorem gate_shut {p : Nat} (up : HasRootedUpper G r 1 p) {Z R : V → Prop} (zr : ¬ Z r) (few : p + sites G Z ≤ G.order + 5)
    {x : V} (rx : R x) (nr : ¬ R r) (rz : ∀ v, R v → ¬ Z v) (cl : ∀ u v, R u → G.adj u v → R v ∨ Z v)
    (shut : ∀ z, Z z → (∃ u, R u ∧ G.adj u z) → ¬ Way G (fun v => ¬ Z v) r z) : False := by
  rcases common_gate up zr (fun e => nr (e ▸ rx)) (rz x rx) few with w | ⟨z,zz,w,w'⟩
  · obtain ⟨y,ny,h,u,ru,uy⟩ := way_exit nr rx w
    rcases h with h | h
    · subst h; exact (cl u _ ru uy).elim nr zr
    · exact (cl u y ru uy).elim ny h
  · obtain ⟨y,ny,h,u,ru,uy⟩ := way_exit (fun q => rz z q zz) rx w
    rcases h with h | h
    · subst h; exact shut _ zz ⟨u,ru,uy⟩ w'
    · exact (cl u y ru uy).elim ny h
end Seven
#print axioms Seven.gate_shut
