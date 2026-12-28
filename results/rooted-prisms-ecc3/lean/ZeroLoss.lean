import ZLBounce
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
open Prepub.TwoFar (mark count positive count_sel mem_sel selected two_sel)
namespace Prepub.Zero
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v g : V} {Q : V → Board V} {T U : V → Prop}

theorem pair_bound (h : Quiet L B) (a : Assignment L B Q) :
    3*count G (pureGroup G B Q) + 2*count G (fun i => load G Q i=2) ≤ P G B := by
  classical
  rw [h.sum a]; apply Nat.le_trans _ (Nat.le_add_left _ _)
  unfold count mass; rw [← total_scale_left,← total_scale_left,← total_add]
  apply total_le_total; intro i _
  by_cases b : pureGroup G B Q i
  · simp [mark,b,b.1]
  simp [mark,b]; split <;> omega

theorem two_count (G : Graph V) (n : y≠z) (p : T y) (q : T z) : 2≤count G T := by
  apply many_sites G [y,z] (by simp [n])
  intro i a; simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl <;> assumption

theorem Quiet.impossible (h : Quiet L B) : False := by
  classical
  obtain ⟨Q,a⟩ := choose L B
  have d := h.surplus a.toAssignment
  by_cases p : 10≤P G B
  · have l : 2*count G (pureGroup G B Q) ≤ 2*count G (spare L B Q) := by
      apply incidence G _ _ (touches G Q) 2 2 _ (fun y _ => h.three_groups p a.toAssignment y)
      intro u j
      obtain ⟨y,z,n,s,t⟩ := h.two_alternates a.toAssignment j
      have sy := (h.alternate a j s).resolve_right (fun x => by have := x.2; omega)
      have sz := (h.alternate a j t).resolve_right (fun x => by have := x.2; omega)
      exact two_count G n ⟨sy,s⟩ ⟨sz,t⟩
    omega
  have m := pair_bound h a.toAssignment
  obtain ⟨u,j⟩ := (positive G (pureGroup G B Q)).mp (by omega)
  obtain ⟨y,z,n,s,t⟩ := h.two_alternates a.toAssignment j
  let U := fun i => spare L B Q i ∨ load G Q i=2
  have k : 2≤count G U := two_count G n
    ((h.alternate a j s).imp_right And.left) ((h.alternate a j t).imp_right And.left)
  have b : count G U ≤ count G (spare L B Q) + count G (fun i => load G Q i=2) := by
    unfold count mass; rw [← total_add]; apply total_le_total; intro i _
    by_cases l : spare L B Q i <;> by_cases g : load G Q i=2 <;> simp [mark,U,l,g]
  omega

theorem zero_loss (con : Connected G) (r : V) (d : Within G r) (c : IsKConnected G 3)
    (B : Board V) (f : IsOdd2PPFailure G r (piRooted G con r 1) B) :
    ∃ D, ZeroLossStep G B D := by
  have k : IsKConnected G 2 := ⟨by have := c.1; omega,fun l t => c.2 l (by omega)⟩
  obtain ⟨L,_,lip⟩ := Prism.build r d k
  apply Classical.byContradiction; intro no
  apply Quiet.impossible (L:=L) (B:=B)
  refine ⟨con,c,lip,f,?_⟩
  intro x y p e
  obtain ⟨D,_,a,b,q⟩ := EccTwo.push e p
  apply Classical.byContradiction; intro t
  exact no ⟨D,x,y,e,p,by omega,a,b,q⟩
end Prepub.Zero
