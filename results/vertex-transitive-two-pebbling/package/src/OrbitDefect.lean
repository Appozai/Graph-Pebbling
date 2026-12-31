import OrbitEleven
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

theorem diameter_three_ten (c : Connected G) (diam : ∀ u, Within G u)
    (conn : IsKConnected G k) (big : 10 ≤ k + (piK G c 1 - G.order)) :
    HasGlobal2PP G c := by
  intro r B s
  apply Classical.byContradiction
  intro bad
  obtain ⟨C,t,f,p,l,_⟩ := small_loss c diam s bad
  have := (ordinary_holes c conn t f).1
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G C
  have g : Guard G r C := by
    refine ⟨?_,.inr (stable_of_tight c conn f (by omega) (by omega))⟩
    intro W h w
    have := cheap_forbidden c f W h w
    omega
  have := guard_ceiling g p diam
  omega

structure Dense (G : Graph V) (m a k : Nat)  : Prop extends Cells G m a k where
  many : 3 ≤ a
  close : ∀ v, a+k ≤ sites G (N G v) + 1

theorem Dense.miss (f : Dense G m a k) (i : Link G m a x y) (j : Link G m a x z)
    (p : ¬ N G x y) (q : ¬ N G x z) : y=z := by
  apply Classical.byContradiction
  intro d
  have l : sites G (fun v => N G x v ∨ (v=y ∨ v=z)) ≤ sites G (Link G m a x) := by
    apply sites_mono
    rintro v (h|rfl|rfl)
    · exact h.link
    · exact i
    exact j
  have dis : ∀ v, N G x v → ¬ (v=y ∨ v=z) := by
    rintro v h (rfl|rfl)
    · exact p h
    exact q h
  rw [← sites_apart dis,← sites_apart (fun v b e => d (b.symm.trans e)),sites_eq,sites_eq] at l
  have := f.close x
  have := f.cloud x
  omega

theorem Dense.other (f : Dense G m a k) (l : Link G m a x y) (z : V) :
    ∃ v, Same G m a y v ∧ N G x v ∧ v ≠ z := by
  by_cases full : ∀ v, Same G m a y v → N G x v
  · have b : 1 ≤ sites G (fun v => Same G m a y v ∧ v ≠ z) := by
      by_cases s : Same G m a y z
      · have := sites_drop (G:=G) s; have := f.group y; have := f.many; omega
      have eq : (fun v => Same G m a y v ∧ v ≠ z) = Same G m a y := by
        funext v; apply propext
        exact ⟨And.left,fun u => ⟨u,fun e => s (e ▸ u)⟩⟩
      rw [eq,f.group]; have := f.many; omega
    obtain ⟨v,h,d⟩ := sites_some b
    exact ⟨v,h,full v h,d⟩
  obtain ⟨w,off⟩ := Classical.not_forall.mp full
  have t : Same G m a y w := Classical.byContradiction fun n => off fun u => (n u).elim
  have mn : ¬ N G x w := fun h => off fun _ => h
  have b : 1 ≤ sites G (fun v => Same G m a y v ∧ ¬ (v=z ∨ v=w)) := by
    let U := fun v => Same G m a y v ∧ ¬ (v=z ∨ v=w)
    have l : sites G (Same G m a y) ≤ sites G U + sites G (fun v => v=z ∨ v=w) := by
      refine Nat.le_trans ?_ (sites_or _ _)
      apply sites_mono; intro v h
      by_cases i : v=z ∨ v=w
      · exact .inr i
      exact .inl ⟨h,i⟩
    have j := sites_or (G:=G) (fun v => v=z) (fun v => v=w)
    rw [sites_eq,sites_eq] at j
    rw [f.group] at l; have := f.many
    change 1 ≤ sites G U
    omega
  obtain ⟨v,h,d⟩ := sites_some b
  exact ⟨v,h,Classical.byContradiction fun no => d (.inr (f.miss (l.last h) (l.last t) no mn)),
    fun e => d (.inl e)⟩

theorem Dense.meet (f : Dense G m a k) (l : Link G m a x y) (t : Link G m a z y) :
    ∃ v, Same G m a y v ∧ N G x v ∧ N G z v := by
  obtain ⟨u,p,i,_⟩ := f.other l y
  obtain ⟨v,q,j,d⟩ := f.other l u
  by_cases h : N G z u
  · exact ⟨u,p,i,h⟩
  exact ⟨v,q,j,Classical.byContradiction fun e => d (f.miss (t.last q) (t.last p) e h)⟩
end TenCross
#print axioms TenCross.diameter_three_ten
#print axioms TenCross.Dense.meet
