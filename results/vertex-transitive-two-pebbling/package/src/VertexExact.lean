import VertexBalance
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.VertexCut
open Prepub.Table
variable {V : Type} [DecidableEq V] {G : Graph V} {B D X : Board V} {F : Moves V}
set_option maxHeartbeats 1500000

def twice (X : Board V) : Board V := fun i => 2 * X i
def charge (B D X : Board V) : Board V := fun i => D i + 2 * X i - B i

omit [DecidableEq V] in
theorem part_add (G : Graph V) (g : V → Bool) (A B : Board V) :
    part G g (addBoard A B) = part G g A + part G g B := by
  unfold part mass; rw [←total_add]
  apply total_congr
  intro i _
  cases f : g i <;> simp [addBoard]

omit [DecidableEq V] in
theorem split_cut (c : Cut G) (X : Board V) :
    part G (inner c) X + part G (mid G c) X = part G (outside G c) X := by
  unfold part mass; rw [← total_add]
  apply total_congr
  intro i _
  have z := fun h => c.closed i i h (.inl rfl)
  cases e : c.a i <;> cases f : c.b i <;> simp [e,f,inner,mid,outside] at z ⊢

omit [DecidableEq V] in
theorem split_all (c : Cut G) (X : Board V) :
    part G (inner c) X + part G c.b X = mass G X := by
  unfold part mass; rw [← total_add]
  apply total_congr
  intro i _
  cases e : c.b i <;> simp [inner,e]

omit [DecidableEq V] in
theorem paid (h : Budget G B D X) :
    addBoard (charge B D X) B = addBoard (addBoard D X) X := by
  funext i
  have := h.1 i
  unfold addBoard charge; omega

omit [DecidableEq V] in
theorem direct (h : Budget G B D X) :
    Valid G X (fun _ => 0) (charge B D X) (mass G (charge B D X)) := by
  intro c
  have i := h.2 c
  have e := congrArg (part G (inner c)) (paid h)
  rw [part_add,part_add] at e
  have j := split_cut c X
  have a := split_all c (charge B D X)
  unfold cap
  omega

theorem sufficient (h : Budget G B D X) : CoversDist G B D := by
  have bound : mass G (charge B D X) ≤ mass G X := by
    have i := congrArg (mass G) (paid h)
    simp only [mass_add] at i
    have := whole h
    omega
  have w : CoversDist G (twice X) (charge B D X) := by
    rw [show twice X = pile X (fun _ => 0) (fun _ => 0) by funext i; simp [twice,pile]]
    exact routeAux (.inr (Nat.le_refl _)) (fun _ => 0) (direct h) (by omega)
  obtain ⟨E,r,l⟩ := w
  obtain ⟨F,a,p⟩ := record r
  apply execute a
  intro i
  have b := p i
  have v := l i
  have u := congrFun (paid h) i
  unfold addBoard at u
  unfold twice at b
  omega

/-- A complete cut description with a single nonnegative integer per vertex. -/
theorem exact_budget : CoversDist G B D ↔ ∃ X, Budget G B D X :=
  ⟨necessary,fun ⟨_,h⟩ => sufficient h⟩

theorem exact_root (r : V) (t : Nat) :
    Delivers G B r t ↔ ∃ X, Budget G B (single r t) X := by
  rw [delivers_iff_coversDist_single,exact_budget]

end Prepub.VertexCut
