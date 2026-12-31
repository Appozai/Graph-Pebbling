import JointLimit
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

theorem Cells.hit_floor (f : Cells G m a k) (tr : TransitiveAt G r)
    (l : Link G m a x y) : width G r ≤ k + hit G m a x y := by
  have cov : sites G (fun v => N G x v ∨ Same G m a y v) ≤ sites G (Link G m a x) :=
    sites_mono fun _ b => b.elim N.link l.last
  have b := ie G (N G x) (Same G m a y)
  rw [regular tr, f.group] at b
  have t : sites G (fun v => N G x v ∧ Same G m a y v) ≤ hit G m a x y :=
    sites_mono fun _ s => And.symm s
  have := f.cloud x
  omega

theorem Cells.focus (f : Cells G m a k) (tr : TransitiveAt G r)
    (l : Link G m a x y) (tight : k + hit G m a x y ≤ width G r)
    (u : V) : ∃ v, Link G m a u v ∧ hit G m a u v = hit G m a x y ∧
      ∀ w, Link G m a u w → ¬ N G u w → Same G m a v w := by
  obtain ⟨e,b⟩ := shift tr x u
  subst u
  refine ⟨e.toFun y,l.map e,hit_map e x y,?_⟩
  intro w j n
  apply Classical.byContradiction; intro bad
  have b := f.lower tr (l.map e) j bad
  rw [hit_map] at b
  have h : hit G m a (e.toFun x) w ≤ sites G (fun v => Same G m a w v ∧ v ≠ w) := by
    apply sites_mono
    rintro v ⟨s,t⟩
    exact ⟨s,fun eq => n (eq ▸ t)⟩
  have u := sites_drop (G:=G) (Same.self (G:=G) (m:=m) (a:=a) w)
  rw [f.group] at u
  omega

theorem Cells.shared_even (f : Cells G m a k) (tr : TransitiveAt G r)
    (even : a + 2*k = 2 * width G r) (big : k+2 ≤ width G r)
    (p : N G x y) (q : N G z y) :
    2 ≤ sites G (fun v => N G x v ∧ N G z v) := by
  have i : Link G m a x y := p.link
  have j : Link G m a z y := q.link
  have d : ¬ Same G m a x z ∨ 2 ≤ sites G (fun v => N G x v ∧ N G z v) := by
    by_cases s : Same G m a x z
    case neg => exact .inl s
    right
    have cov : sites G (fun v => N G x v ∨ N G z v) ≤ sites G (Link G m a x) :=
      sites_mono fun _ h => h.elim N.link (fun l => l.link.left s.flip)
    have b := ie G (N G x) (N G z)
    rw [regular tr,regular tr] at b
    have := f.cloud x
    have := f.sep
    omega
  rcases d with d | ok
  case inr => exact ok
  let X := fun v => Same G m a y v ∧ N G x v
  let Z := fun v => Same G m a y v ∧ N G z v
  have xi : width G r ≤ k + sites G X := f.hit_floor tr i
  have zj : width G r ≤ k + sites G Z := f.hit_floor tr j
  have union : sites G (fun v => X v ∨ Z v) ≤ a := by
    rw [← f.group y]; exact sites_mono fun _ h => h.elim And.left And.left
  have meet : 1 ≤ sites G (fun v => X v ∧ Z v) := by
    have : (fun v => X v ∧ Z v) y := ⟨⟨.self _,p⟩,⟨.self _,q⟩⟩
    have := sites_drop (G:=G) (p:=fun v => X v ∧ Z v) this
    omega
  have sub : sites G (fun v => X v ∧ Z v) ≤ sites G (fun v => N G x v ∧ N G z v) :=
    sites_mono fun _ h => ⟨h.1.2,h.2.2⟩
  have eq := ie G X Z
  apply Nat.le_of_not_lt; intro low
  have foc : ∀ u, ∃ v, Link G m a u v ∧ k + hit G m a u v ≤ width G r ∧
      ∀ w, Link G m a u w → ¬ N G u w → Same G m a v w := by
    intro u
    by_cases t : k + sites G X ≤ width G r
    · obtain ⟨v,l,b,h⟩ := f.focus tr i t u
      exact ⟨v,l,by rw [b]; exact t,h⟩
    obtain ⟨v,l,b,h⟩ := f.focus tr j (show k + sites G Z ≤ width G r by omega) u
    exact ⟨v,l,by rw [b]; change k + sites G Z ≤ _; omega,h⟩
  have exactHit : ∀ u, Link G m a u y → hit G m a u y < a → k + hit G m a u y ≤ width G r := by
    intro u l h
    obtain ⟨v,_,b,t⟩ := foc u
    by_cases s : Same G m a v y
    · rw [← hit_eq u s]; exact b
    have c : sites G (Same G m a y) ≤ hit G m a u y := by
      apply sites_mono
      intro w yw
      exact ⟨yw,Classical.byContradiction fun n => s ((t w (l.last yw) n).then' yw.flip)⟩
    rw [f.group] at c; omega
  have t : k + sites G X ≤ width G r := exactHit x i (show sites G X < a by omega)
  have b : k + sites G Z ≤ width G r := exactHit z j (show sites G Z < a by omega)
  have all : a ≤ sites G (fun v => X v ∨ Z v) := by
    rw [← f.group y]
    apply sites_mono
    intro v yv
    by_cases h : N G x v
    · exact .inl ⟨yv,h⟩
    right; refine ⟨yv,?_⟩
    apply Classical.byContradiction; intro l
    obtain ⟨u,_,_,e⟩ := foc v
    exact d ((e x (i.last yv).flip (fun s => h s.flip)).flip.then'
      (e z (j.last yv).flip (fun s => l s.flip)))
  omega
end TenCross
#print axioms TenCross.Cells.focus
#print axioms TenCross.Cells.shared_even
