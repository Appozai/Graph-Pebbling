import TenResidual
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Demand Prepub.EccTwo TenAtoms
namespace TenNext
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem volume_bound (c : Connected G) (tr : TransitiveAt G r) (D : Nat) :
    TenSym.volume c r D ≤ width G r ^ D := by
  classical
  induction D with
  | zero =>
    rw [Nat.pow_zero,← mass_single G r 1]
    apply mass_mono
    intro x
    unfold TenSym.ball
    split
    next l =>
      have eq : d c r x = 0 := by omega
      have w := (metric c r x).1
      rw [eq] at w
      cases w
      simp [single]
    next => omega
  | succ D ih =>
    let f := fun x y => if d c r y ≤ D ∧ (x=y ∨ G.adj y x) then 1 else 0
    have l : TenSym.volume c r (D+1) ≤ total G.verts (fun x => total G.verts (f x)) := by
      apply total_le_total
      intro x _
      unfold TenSym.ball
      split
      next b =>
        have w := GraphPebbling.Core.walkLen_symm (metric c r x).1
        obtain ⟨y,h,j⟩ : ∃ y, d c r y ≤ D ∧ (x=y ∨ G.adj y x) := by
          generalize eq : d c r x = n at w
          cases w with
          | refl => exact ⟨_,by omega,.inl rfl⟩
          | @step _ y _ _ e u =>
            have := (metric c r y).2 _ (GraphPebbling.Core.walkLen_symm u)
            exact ⟨y,by omega,.inr (G.symm e)⟩
        apply Nat.le_trans _ (le_total_of_mem (G.complete y))
        simp [f,h,j]
      next => omega
    rw [Seven.total_swap] at l
    rw [Nat.pow_succ, Nat.mul_comm]
    refine Nat.le_trans l (Nat.le_trans ?_ (Nat.mul_le_mul_left _ ih))
    unfold TenSym.volume mass
    rw [← total_scale_left]
    apply total_le_total
    intro y _
    unfold TenSym.ball
    split
    next h =>
      obtain ⟨e,er⟩ := tr y
      rw [Nat.mul_one]
      unfold width
      rw [← pre_sites e]
      apply total_le_total
      intro x _
      by_cases a : x=y ∨ G.adj y x
      · have k : e.toFun x = r ∨ G.adj r (e.toFun x) := by
          rw [← er]
          exact a.imp (congrArg _) e.map_adj
        simp [h,a,pre,k]
      simp [a]
    next h =>
      have z : total G.verts (fun x => f x y) = 0 := total_zero_of_all_zero fun x _ => by simp [f,h]
      rw [z]; omega

theorem finite_order (c : Connected G) (tr : TransitiveAt G r)
    {D : Nat} (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d) (no : ¬ HasGlobal2PP G c) :
    G.order ≤ ((3 * threshold D - 3) / 2) ^ D := by
  have deg : 2 * width G r + 2 < 3 * threshold D :=
    Nat.lt_of_not_ge fun t => no (high_degree c tr rad t)
  have l : G.order ≤ TenSym.volume c r D := by
    rw [← Seven.total_one (G:=G)]
    apply total_le_total
    intro x _
    obtain ⟨n,lt,w⟩ := rad x
    have h := Nat.le_trans ((metric c r x).2 _ (GraphPebbling.Core.walkLen_symm w)) lt
    simp [TenSym.ball,h]
  exact Nat.le_trans l (Nat.le_trans (volume_bound c tr D) (Nat.pow_le_pow_left (by omega) _))
end TenNext
#check TenNext.finite_order
#print axioms TenNext.finite_order
