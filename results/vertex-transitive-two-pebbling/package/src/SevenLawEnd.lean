import SevenLawFour

/-! # Two consequences used by the prism and by later work, and the audit -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- **Sealed excess.** For every set `Q` that `C|Q` cannot leave, the pebbles on `Q` exceed the
    sites of `Q` by at most `p - n`. No connectivity, distance or cost hypothesis. -/
theorem sealed_excess {C : Board V} {p : Nat} (up : HasRootedUpper G r 1 p) {Q : V → Prop}
    (root : ¬ Q r) (se : Sealed G C Q) : mass G (cut C Q) + G.order ≤ p + card G Q := by
  classical
  have lose : mass G (padded C r Q) < p := by
    apply Classical.byContradiction
    intro h
    exact padded_loses root se (up _ (by omega))
  have lose' : total G.verts (padded C r Q) < p := lose
  have one : total G.verts (single r 1) = 1 := mass_single G r 1
  have a := total_add G.verts (padded C r Q) (single r 1)
  have b := total_add G.verts (fun v => padded C r Q v + single r 1 v) (fun v => if Q v then 1 else 0)
  have c := total_add G.verts (cut C Q) (fun _ => 1)
  have e : total G.verts (fun v => padded C r Q v + single r 1 v + if Q v then 1 else 0) =
      total G.verts (fun v => cut C Q v + 1) := by
    apply total_congr
    intro v _
    by_cases vr : v = r
    · subst vr; simp [padded,single,cut,root]
    · by_cases q : Q v <;> simp [padded,single,cut,vr,q]
  have o : total G.verts (fun _ => 1) = G.order := total_one
  unfold card mass
  omega

/-- **Prism form on the full donor.** If `B` with the halves of `A` has weight at least `p+8`, a loss
    has `3 q ≤ 2n+p+9` for `q` the sum of the rounded-up halves of that combined board. -/
theorem prism_loss_full (c : Connected G) (d : Within G r) {A B : Board V}
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (wide : piRooted G c r 1 + 8 ≤ mass G B + pairSum G A) :
    3 * (oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A))) ≤
      2 * G.order + piRooted G c r 1 + 9 := by
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  apply Classical.byContradiction
  intro far
  exact drop_fails bad (twice_of_heavy c d (by omega) (by omega))
end Seven
#print axioms Seven.Net.wins
#print axioms Seven.Net.wins_twice
#print axioms Seven.Net.span
#print axioms Seven.sealed_union
#print axioms Seven.padded_loses
#print axioms Seven.sealed_excess
#print axioms Seven.TokenFrame.weight_all
#print axioms Seven.TokenFrame.sealed_price
#print axioms Seven.TokenFrame.loose_small
#print axioms Seven.heavy_twice
#print axioms Seven.heavy_shape
#print axioms Seven.twice_of_heavy
#print axioms Seven.dense_of_lean
#print axioms Seven.goal_of_lean_and_core
#print axioms Seven.prism_loss_lean
#print axioms Seven.prism_loss_full
