import SiteFloor
import OccupiedPrism
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace WideAll.AllSites
set_option maxHeartbeats 2000000
variable {D : Nat} {spec : Profile D}
variable {r x : V spec} {B C : Board (V spec)} {i : I D} {y : Nat}

theorem noninitial (hD : 4 ≤ D) (r : V spec) (ne : r ≠ .v0) :
    HasRootedOdd2PP (G spec) (conn spec hD) r := by
  intro C h
  apply Classical.byContradiction; intro loss
  let F := IsOdd2PPFailure (G spec) r (piRooted (G spec) (conn spec hD) r 1)
  obtain ⟨_,⟨B,f,rfl⟩,least⟩ := nat_least (fun n => ∃ A, F A ∧ mass (G spec) A=n)
    ⟨_,C,⟨loss,h⟩,rfl⟩
  have d : Least hD r B := ⟨f,fun A q => Nat.le_of_not_gt (fun v => least _ v ⟨A,q,rfl⟩)⟩
  clear least f F loss h
  cases r with
  | v0 => exact ne rfl
  | vx => exact apex_stop d
  | up j t => exact inside d
  | mid j => exact mid_stop d
  | bot3 i t =>
    let j : I D := ⟨i.val,by have := i.isLt; unfold m at *; omega⟩
    apply foot_stop (i:=j) d
    unfold groups groupVerts
    rw [dite_eq_left (show j.val < m D from i.isLt)]
    exact List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩
  | bot1 i =>
    let j : I D := ⟨m D+i.val,by have := i.isLt; unfold m at *; omega⟩
    apply foot_stop (i:=j) d
    unfold groups groupVerts
    rw [dite_eq_right (show ¬ j.val < m D from Nat.not_lt.mpr (Nat.le_add_right _ _))]
    apply List.mem_singleton.mpr
    congr 1
    apply Fin.ext
    simp [j]


def depth (spec : Profile D) := m D-2*((G spec).order-8*m D)

theorem exactly (hD : 4 ≤ D) (r : V spec) (k : Nat) :
    HasKStepPZL2PP (G spec) r (piRooted (G spec) (conn spec hD) r 1) k ↔
      (r = .v0 → depth spec ≤ k) := by
  by_cases e : r=.v0
  · subst r
    simp only [true_implies]
    exact Occupied.rooted_depth hD spec.wide spec.star (Nat.le_refl (m D)) (conn spec hD) k
  refine ⟨fun _ a => False.elim (e a),?_⟩
  intro _ A B fail _ _
  exact False.elim (fail.1 (noninitial hD r e B fail.2))

theorem uniform (hD : 4 ≤ D) (spec : Profile D) (k : Nat) :
    (∀ r, HasKStepPZL2PP (G spec) r (G spec).order k) ↔ depth spec ≤ k := by
  have h (r) := exactly (spec:=spec) hD r k
  simp only [(class_zero hD).2] at h
  exact ⟨fun p => (h .v0).mp (p _) rfl,fun p r => (h r).mpr (fun _ => p)⟩

theorem full (hD : 4 ≤ D) (r : V spec) :
    HasPZL2PP (G spec) r (piRooted (G spec) (conn spec hD) r 1) := by
  apply (thm_pzl_hierarchy _ (conn spec hD) r _ (Nat.le_refl _)).2.1 (depth spec)
  exact (exactly hD r _).mpr fun _ => Nat.le_refl _

theorem global_odd (hD : 4 ≤ D) (spec : Profile D) :
    HasGlobalOdd2PP (G spec) (conn spec hD) ↔ 9*m D ≤ (G spec).order := by
  have first : HasRootedOdd2PP (G spec) (conn spec hD) .v0 ↔ 9*m D ≤ (G spec).order := by
    have h := (Occupied.classification hD spec.wide spec.star (Nat.le_refl (m D)) (conn spec hD)).2
    apply h.trans
    change m D=0 ∨ 8*m D+m D ≤ (G spec).order ↔ _
    have := wm hD; omega
  have equal (r : V spec) : piK (G spec) (conn spec hD) 1 =
      piRooted (G spec) (conn spec hD) r 1 :=
    (class_zero hD).1.trans ((class_zero hD).2 r).symm
  constructor
  · intro h
    have a := h .v0
    rw [equal .v0] at a
    exact first.mp a
  intro h r
  rw [equal r]
  by_cases e : r=.v0
  · subst r; exact first.mpr h
  exact noninitial hD r e

end WideAll.AllSites
