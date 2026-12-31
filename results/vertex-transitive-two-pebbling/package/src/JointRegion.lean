import OrbitTen
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
open TenNext
namespace TenJoint
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B C : Board V} {k q : Nat}


def excess (C : Board V) : Board V := fun v => C v - 1
def fee (i : Nat) := if i=0 then 0 else if i%2=1 then 2 else 1

open Classical in
noncomputable def dues (A : V → Prop) (C : Board V) : Board V :=
  fun v => if A v then fee (C v) else 0

-- Joint accounting on the region in TenRegions.exists_region.
structure Charged (G : Graph V) (C : Board V) (q k : Nat) (A : V → Prop) where
  occupied : ∀ u, A u → 0 < C u
  count : k ≤ sites G (Rim G A)
  send : ∀ v, Rim G A v → Delivers G (cut C A) v 1
  large : sites G (fun v => Rim G A v ∧ 2 ≤ C v) + 1 ≤ q
  cost : ∀ D : Board V, (∀ v, ¬ A v → ¬ Rim G A v → D v = C v) →
      mass G (excess C) + mass G (dues (Rim G A) C) ≤ mass G (excess D) + 2*q
  source : ∃ x, A x ∧ 2 ≤ C x

theorem charged (conn : IsKConnected G k)
    (lim : Limited G B q) (many : q < pairSum G B) (le : leBoard C B)
    {x : V} (cx : 2 ≤ C x) :
    ∃ A, Nonempty (Charged G C q k A) := by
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
  refine ⟨A,⟨⟨fun _ j => j.last.2,rim_size conn a (fun h => by have := inside w h; simp_all)
    (fun h => by have := out w h; simp_all),?_,?_,?_,x,a,cx⟩⟩⟩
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
#print axioms TenJoint.charged
