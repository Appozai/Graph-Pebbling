import JointCount
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenJoint
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B C N : Board V} {D k q m : Nat}

-- Charge again for a site with a pair in the ORIGINAL stock at each incidence.
-- Only the first such incidence gets a discount.
def toll (b c n : Nat) : Nat :=
  if 2 ≤ b then 2*n - (if 0 < c then 1 else 0)
  else if 0 < c ∧ 0 < n then 2 else 0

def repeatCost (B C N : Board V) : Board V := fun v => toll (B v) (C v) (N v)

theorem repeat_step (conn : IsKConnected G k)
    (lim : Limited G B q) (many : q < pairSum G B) (le : leBoard C B)
    {x : V} (cx : 2 ≤ C x) :
    ∃ A, Nonempty (Charged G C q k A) ∧
     ∀ (D N L : Board V), (∀ v, ¬ A v → ¬ Rim G A v → D v = C v) →
       (∀ v, Rim G A v → D v = 0) → (∀ v, A v → N v = 0) →
       (∀ v, Rim G A v → L v = 1) → (∀ v, ¬ Rim G A v → L v = 0) →
       mass G (excess C) + mass G (repeatCost B C (addBoard N L)) ≤
         mass G (excess D) + mass G (repeatCost B D N) + 2*q := by
  classical
  obtain ⟨t,bx,small⟩ := small_cut lim many x
  let T := fun v => t.b v = false ∧ 0 < C v
  let A := Join G T x
  have a : A x := .refl ⟨bx,by omega⟩
  have inside : ∀ v, A v → t.a v = false := by
    intro v av
    cases e : t.a v
    · rfl
    have := t.closed v v e (.inl rfl)
    have := av.last.1
    simp_all
  have out : ∀ v, Rim G A v → t.a v = false := by
    rintro v ⟨_,u,j,e⟩
    cases w : t.a v
    · rfl
    have n := t.closed v u w (.inr (G.symm e))
    exact absurd n (by rw [j.last.1]; decide)
  have rim : ∀ v, Rim G A v → 0 < C v → t.b v = true := by
    rintro v ⟨nv,u,j,e⟩ cv
    cases b : t.b v
    · exact (nv (.tail j e ⟨b,cv⟩)).elim
    · rfl
  obtain ⟨w,tw⟩ : ∃ w, t.a w = true := by
    apply Classical.byContradiction
    intro none
    have l : pairSum G B ≤ part G (outside G t) (pairs B) := by
      apply total_le_total
      intro v _
      have h : t.a v = false := by cases a : t.a v; rfl; exact (none ⟨v,a⟩).elim
      simp [outside,h,pairs]
    omega
  refine ⟨A,?_,?_⟩
  case refine_2 =>
    intro D N L eq gone untouch onR offR
    refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 small) _)
    unfold part mass
    rw [← total_add,← total_add,← total_add,← total_scale_left,← total_add]
    apply total_le_total
    intro v _
    have l := le v
    simp only [excess,repeatCost,addBoard]
    by_cases r : Rim G A v
    · rw [onR v r, gone v r]
      have av := out v r
      by_cases cv : 0 < C v
      · have bv := rim v r cv
        simp only [outside,mid,av,bv,Bool.not_false,Bool.true_and,ite_true,pairs,Prepub.spare,toll]
        repeat' first | omega | split
      have z : C v = 0 := by omega
      simp only [outside,av,Bool.not_false,ite_true,pairs,toll,z]
      repeat' first | omega | split
    rw [offR v r,Nat.add_zero]
    by_cases i : A v
    · have b := inside v i
      simp only [outside,b,Bool.not_false,ite_true,pairs,untouch v i,toll]
      repeat' first | omega | split
    rw [eq v i r]; omega
  refine ⟨⟨fun _ j => j.last.2,rim_size conn a (fun h => by have := inside w h; simp_all)
    (fun h => by have := out w h; simp_all),?_,?_,?_,x,a,cx⟩⟩
  · rintro v ⟨nv,u,j,e⟩
    have b : Join G A x u := by
      clear e
      change Join G T x u at j
      induction j with
      | refl => exact .refl a
      | tail h g z ih => exact .tail ih g (.tail h g z)
    apply Can.deliver.mp
    apply (Seven.go b e nv).more
    intro y
    by_cases h : A y
    · have pos := h.last.2
      by_cases i : y=x
      · subst y; simp [addBoard,onSet,cut,single,a]; omega
      simp [addBoard,onSet,cut,single,h,i]; omega
    have n : y ≠ x := fun i => h (i.symm ▸ a)
    simp [addBoard,onSet,cut,single,h,n]
  · rw [← mass_single G x 1]
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_right _ _) small)
    unfold sites mass part
    rw [← total_add]
    apply total_le_total
    intro v _
    have l := le v
    by_cases e : v=x
    · subst v
      have na : ¬ (Rim G A x ∧ 2 ≤ C x) := fun h => h.1.1 a
      simp only [ite_eq_right na,single,ite_true,outside,inside x a,Bool.not_false,pairs]; omega
    rw [show single x 1 v = 0 by simp [single,e]]
    split
    next h =>
      simp only [outside,out v h.1,Bool.not_false,ite_true,pairs]
      have := h.2
      omega
    next => omega
  · intro D eq
    refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 small) _)
    unfold part mass
    rw [← total_add,← total_add,← total_scale_left,← total_add]
    apply total_le_total
    intro v _
    have l := le v
    simp only [excess,dues]
    by_cases h : Rim G A v
    · rw [ite_eq_left h]
      by_cases b : 0 < C v
      · have a0 := out v h
        have b1 := rim v h b
        simp only [outside,mid,a0,b1,Bool.not_false,Bool.true_and,ite_true,pairs,Prepub.spare,fee]
        split <;> first | omega | (split <;> omega)
      have e : C v = 0 := by omega
      rw [e]; simp [fee]
    rw [ite_eq_right h]
    by_cases i : A v
    · have b := inside v i
      simp only [outside,b,Bool.not_false,ite_true,pairs]; omega
    rw [eq v i h]; omega
end TenJoint
#print axioms TenJoint.repeat_step
