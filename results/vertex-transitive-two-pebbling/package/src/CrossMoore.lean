import CrossCells
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

theorem Cells.start (f : Cells G m a k) (r : V) : sites G (Ring G m a r 0) ≤ k := by
  have b : sites G (Ball G m a r 1) ≤ sites G (Link G m a r) := by
    apply sites_mono
    rintro y ⟨x,p,l⟩
    exact (l.flip.last (Same.flip p)).flip
  rw [ball_add] at b
  have j : sites G (Ball G m a r 0) = a := f.group r
  have := f.cloud r
  omega

theorem Cells.forward (f : Cells G m a k) (b : Ring G m a r n x) :
    sites G (fun y => Ring G m a r (n+1) y ∧ Link G m a x y) + a ≤ k := by
  obtain ⟨⟨v,h,e⟩,out⟩ := b
  let Y := fun y => Ring G m a r (n+1) y ∧ Link G m a x y
  have dis : ∀ y, Same G m a x y → ¬ Same G m a v y :=
    fun _ p q => out ((Ball.fill h q).fill p.flip)
  have off : ∀ y, Y y → ¬ (Same G m a x y ∨ Same G m a v y) := by
    rintro y t (p|p)
    · exact t.1.2 (Ball.fill ⟨v,h,e⟩ p)
    exact t.1.2 (h.fill p).grow
  have le : sites G (fun y => Y y ∨ (Same G m a x y ∨ Same G m a v y)) ≤ sites G (Link G m a x) := by
    apply sites_mono
    rintro y (p|p|p)
    · exact p.2
    · exact p.link
    exact e.flip.last p
  rw [← sites_apart off,← sites_apart dis,f.group,f.group] at le
  have := f.cloud x
  change sites G Y + a ≤ k
  omega

theorem Cells.step (f : Cells G m a k) (r : V) (n : Nat) :
    a * sites G (Ring G m a r (n+1)) ≤ (k-a) * sites G (Ring G m a r n) := by
  classical
  let T := fun y x => if Ring G m a r (n+1) y ∧ Ring G m a r n x ∧ Link G m a x y then 1 else 0
  have lo : a * sites G (Ring G m a r (n+1)) ≤ total G.verts (fun y => total G.verts (T y)) := by
    unfold sites; rw [← total_scale_left]
    apply total_le_total
    intro y _
    split
    next b =>
      obtain ⟨x,p,l⟩ := Ring.prev b
      rw [Nat.mul_one,← f.group x]
      apply total_le_total
      intro v _
      split
      next s => simp [T,b,p.fill s,(l.last s).flip]
      next => omega
    next => omega
  rw [Seven.total_swap] at lo
  refine Nat.le_trans lo ?_
  unfold sites; rw [← total_scale_left]
  apply total_le_total
  intro x _
  split
  next b =>
    have j := f.forward b
    rw [Nat.mul_one]
    refine Nat.le_trans ?_ (Nat.le_sub_of_add_le j)
    apply total_le_total
    intro y _
    simp only [b,true_and]; split <;> omega
  next b =>
    have e : total G.verts (fun y => T y x) = 0 := total_zero_of_all_zero fun y _ => by simp [T,b]
    rw [e]; omega

theorem Cells.rate (f : Cells G m a k) (r : V) (n : Nat) {q : Nat} (p : k ≤ a*q+a) :
    sites G (Ring G m a r (n+1)) ≤ q * sites G (Ring G m a r n) := by
  apply Nat.le_of_mul_le_mul_left _ f.pos
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (f.step r n) (Nat.mul_le_mul_right _ (by omega))

def geom (q : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => geom q i + q^i

theorem Cells.moore (f : Cells G m a k) (r : V) {D q : Nat} (p : k ≤ a*q+a)
    (rad : ∀ x, ∃ n, n ≤ D ∧ WalkLen G x r n) :
    G.order ≤ a + k * geom q D := by
  have le : ∀ i, sites G (Ring G m a r i) ≤ k*q^i := by
    intro i
    induction i with
    | zero => simpa using f.start r
    | succ i ih =>
      rw [Nat.pow_succ,← Nat.mul_assoc, Nat.mul_comm _ q]
      exact Nat.le_trans (f.rate r i p) (Nat.mul_le_mul_left _ ih)
  have bd : ∀ i, sites G (Ball G m a r i) ≤ a + k * geom q i := by
    intro i
    induction i with
    | zero => simp [Ball,geom,f.group]
    | succ i ih =>
      rw [ball_add,geom,Nat.mul_add,← Nat.add_assoc]
      exact Nat.add_le_add ih (le i)
  apply Nat.le_trans _ (bd D)
  rw [← Seven.total_one (G:=G)]
  apply total_le_total
  intro x _
  obtain ⟨i,l,h⟩ := rad x
  rw [ite_eq_left (Ball.reach h l)]; decide
end TenCross
#print axioms TenCross.Cells.step
#print axioms TenCross.Cells.moore
