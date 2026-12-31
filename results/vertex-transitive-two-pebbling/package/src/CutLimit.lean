import CutLaw
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross
namespace Cut
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r q : V}

/-- Limit of `closes_by_border`. For a vertex `q` at distance at least three from `r`, everything
outside the closed neighborhood of `q` is a side whose border lies in the neighborhood of `q`. -/
theorem border_limit (c : Connected G) (ne : r ≠ q) (na : ¬ G.adj r q)
    (far : ∀ v, G.adj v r → ¬ G.adj v q)
    (wide : ∀ X, Side G r X → 11 ≤ sites G (Border G X) + (piK G c 1 - G.order)) :
    11 ≤ sites G (fun v => G.adj v q) + (piK G c 1 - G.order) := by
  have sub : ∀ v, Border G (fun v => v ≠ q ∧ ¬ G.adj v q) v → G.adj v q := by
    rintro v ⟨o, u, ⟨_, n⟩, a⟩
    apply Classical.byContradiction; intro h
    exact o ⟨fun e => n (G.symm (e ▸ a)), h⟩
  have side : Side G r (fun v => v ≠ q ∧ ¬ G.adj v q) := by
    refine ⟨⟨ne, na⟩, ?_, q, fun h => h.1 rfl, fun h => G.irrefl q (sub q h)⟩
    have : sites G (fun v => G.adj v r) ≤ sites G (fun v => G.adj v r ∧ (fun v => v ≠ q ∧ ¬ G.adj v q) v) :=
      sites_mono fun v a => ⟨a, fun e => na (G.symm (e ▸ a)), far v a⟩
    omega
  exact Nat.le_trans (wide _ side) (Nat.add_le_add_right (sites_mono sub) _)

end Cut
#print axioms Cut.border_limit
