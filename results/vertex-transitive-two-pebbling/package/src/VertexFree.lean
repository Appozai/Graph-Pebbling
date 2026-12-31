import VertexExact
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.VertexCut
open Prepub.Table
variable {V : Type} [DecidableEq V] {G : Graph V} {B D X : Board V} {F : Moves V}
set_option maxHeartbeats 1500000

/-- No pointwise lower bound on the integer labels. -/
def Test (G : Graph V) (B D X : Board V) :=
  ∀ c : Cut G, part G (inner c) (addBoard D X) ≤
              part G (inner c) B + part G (mid G c) X

omit [DecidableEq V] in
theorem trim (h : Test G B D X) :
    Budget G (fun i => min (B i) (2*X i + D i)) D X := by
  refine ⟨fun i => Nat.min_le_right _ _,?_⟩
  intro c
  let d : Cut G :=
    { a := c.a
      b := fun i => c.b i || decide (2*X i + D i < B i)
      closed := by
        intro i j l e
        simp [c.closed i j l e] }
  have g := h d
  let C := fun i => min (B i) (2*X i + D i)
  have compare :
      part G (inner c) (addBoard D X) + (part G (inner d) B + part G (mid G d) X) ≤
      part G (inner d) (addBoard D X) + (part G (inner c) C + part G (mid G c) X) := by
    unfold part mass
    simp only [← total_add]
    apply total_le_total
    intro i _
    have z := fun h => c.closed i i h (.inl rfl)
    by_cases j : 2*X i + D i < B i <;>
      cases e : c.a i <;> cases f : c.b i <;>
        simp [d,j,inner,mid,e,f,C,addBoard] at z ⊢ <;> omega
  change _ ≤ part G (inner c) C + _
  omega

theorem realize (h : Test G B D X) : CoversDist G B D :=
  coversDist_mono G (fun _ => Nat.min_le_left ..) (sufficient (trim h))

theorem iff_test : CoversDist G B D ↔ ∃ X, Test G B D X := by
  constructor
  · intro w
    obtain ⟨L,h⟩ := necessary w
    exact ⟨L,h.2⟩
  rintro ⟨_,h⟩
  exact realize h

theorem defeat (loss : ¬ CoversDist G B D) (X : Board V) :
    ∃ c : Cut G, part G (inner c) B + part G (mid G c) X + 1 ≤
      part G (inner c) D + part G (inner c) X := by
  apply Classical.byContradiction
  intro no
  apply loss
  apply realize (X:=X)
  intro c
  rw [part_add]
  exact Nat.le_of_not_gt (fun m => no ⟨c,m⟩)

end Prepub.VertexCut
