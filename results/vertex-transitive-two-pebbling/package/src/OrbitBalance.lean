import OrbitUniform
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

set_option maxHeartbeats 2500000

theorem N.flip (e : N G x y) : N G y x := e.imp Eq.symm G.symm
theorem N.link (e : N G x y) : Link G m a x y := ⟨_,_,.self _,.self _,e⟩

open Classical in
theorem Cells.count_hits (f : Cells G m a k) (tr : TransitiveAt G r)
    (few : k < 3*a) (odd : a % 2 = 1) (l : Link G m a x y) :
    (total G.verts (fun u => total G.verts (fun v =>
      if Same G m a x u ∧ Same G m a y v ∧ N G u v then 1 else 0))) = hit G m a x y * a := by
  conv => rhs; arg 2; rw [← f.group x]
  unfold sites
  rw [← total_scale_left]
  apply total_congr
  intro u _
  by_cases h : Same G m a x u
  · rw [ite_eq_left h,Nat.mul_one,f.uniform tr few odd h l]
    apply total_congr
    intro v _
    by_cases b : Same G m a y v ∧ N G u v <;> simp [h,b]
  have z : (total G.verts (fun v => if Same G m a x u ∧ Same G m a y v ∧ N G u v then 1 else 0)) = 0 :=
    total_zero_of_all_zero fun _ _ => by simp [h]
  rw [z,ite_eq_right h,Nat.mul_zero]

theorem Cells.balance (f : Cells G m a k) (tr : TransitiveAt G r)
    (few : k < 3*a) (odd : a % 2 = 1) (l : Link G m a x y) :
    hit G m a x y = hit G m a y x := by
  classical
  apply Nat.eq_of_mul_eq_mul_left f.pos
  rw [Nat.mul_comm a,Nat.mul_comm a,← f.count_hits tr few odd l,← f.count_hits tr few odd l.flip,Seven.total_swap]
  apply total_congr
  intro v _
  apply total_congr
  intro u _
  have eq : (Same G m a x u ∧ Same G m a y v ∧ N G u v) ↔
      (Same G m a y v ∧ Same G m a x u ∧ N G v u) :=
    ⟨fun h => ⟨h.2.1,h.1,h.2.2.flip⟩,fun h => ⟨h.2.1,h.1,h.2.2.flip⟩⟩
  by_cases p : Same G m a x u ∧ Same G m a y v ∧ N G u v
  · rw [ite_eq_left p,ite_eq_left (eq.mp p)]
  rw [ite_eq_right p,ite_eq_right (fun h => p (eq.mpr h))]

theorem Cells.lower (f : Cells G m a k) (tr : TransitiveAt G r)
    (l : Link G m a w x) (h : Link G m a w y) (d : ¬ Same G m a x y) :
    width G r + a ≤ k + hit G m a w x + hit G m a w y := by
  let T := fun v => Same G m a x v ∨ Same G m a y v
  have eq : sites G T = a+a := by
    unfold T
    rw [← sites_apart (fun _ i j => d (i.then' j.flip)),f.group,f.group]
  have cov : sites G (fun v => T v ∨ N G w v) ≤ sites G (Link G m a w) := by
    apply sites_mono
    rintro v ((vx|vy)|e)
    · exact l.last vx
    · exact h.last vy
    exact e.link
  have spl : sites G (fun v => T v ∧ N G w v) ≤ hit G m a w x + hit G m a w y := by
    refine Nat.le_trans ?_ (sites_or _ _)
    apply sites_mono
    rintro v ⟨vx|vy,n⟩
    · exact .inl ⟨vx,n⟩
    exact .inr ⟨vy,n⟩
  have j := ie G T (N G w)
  rw [eq,regular tr] at j
  have := f.cloud w
  omega

theorem Cells.common (f : Cells G m a k) (tr : TransitiveAt G r)
    (few : k < 3*a) (odd : a % 2 = 1)
    (l : Link G m a w x) (h : Link G m a w y) :
    width G r ≤ k + sites G (fun v => N G x v ∧ N G y v) := by
  by_cases s : Same G m a x y
  · have ub : sites G (fun v => N G x v ∨ N G y v) ≤ sites G (Link G m a x) :=
      sites_mono fun v t => t.elim (fun a => a.link) (fun a => a.link.left s.flip)
    have j := ie G (N G x) (N G y)
    rw [regular tr,regular tr] at j
    have p := f.cloud x
    have union : sites G (fun v => N G x v ∨ N G y v) ≤ sites G (N G x) + sites G (N G y) :=
      sites_or _ _
    have sa : a ≤ k := by have := f.sep; omega
    omega
  have b := f.lower tr l h s
  rw [f.balance tr few odd l, f.balance tr few odd h] at b
  let X := fun v => Same G m a w v ∧ N G x v
  let Y := fun v => Same G m a w v ∧ N G y v
  have un : sites G (fun v => X v ∨ Y v) ≤ sites G (Same G m a w) :=
    sites_mono fun _ t => t.elim And.left And.left
  rw [f.group] at un
  have inter : sites G (fun v => X v ∧ Y v) ≤ sites G (fun v => N G x v ∧ N G y v) :=
    sites_mono fun _ t => ⟨t.1.2,t.2.2⟩
  change width G r + a ≤ k + sites G X + sites G Y at b
  have := ie G X Y
  omega
end TenCross
#print axioms TenCross.Cells.balance
#print axioms TenCross.Cells.common
