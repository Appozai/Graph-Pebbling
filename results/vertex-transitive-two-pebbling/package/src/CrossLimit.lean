import CrossMoore
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

theorem find_cut (c : Connected G) (tr : TransitiveAt G r)
    (n : k+1 ≤ G.order) (no : ¬ IsKConnected G k) :
    ∃ m a, Cells G m a (G.order-m) ∧ G.order-m < k ∧
      width G r ≤ G.order-m+a ∧ (¬ Wide G r → 2*width G r ≤ 2*(G.order-m)+a+1) := by
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨n,?_⟩
  intro S len u v hu hv
  apply Classical.byContradiction
  intro off
  let P : V → Prop := fun x => WalkAvoid G S u x
  let Q : V → Prop := fun x => x ∉ S ∧ ¬ P x
  have s : Sep G P Q := by
    refine ⟨⟨u,.refl hu⟩,⟨v,hv,off⟩,?_⟩
    intro x y hx hy
    exact ⟨fun e => hy.2 (e ▸ hx),fun e =>
      hy.2 (walkAvoid_symm (.step hy.1 (G.symm e) (walkAvoid_symm hx)))⟩
  have h : sites G (gap P Q) ≤ sites G (fun x => x ∈ S) := sites_mono fun x hx =>
    Classical.byContradiction fun j => hx.2 ⟨j,hx.1⟩
  have := sites_list (G:=G) S
  obtain ⟨m,a,f,X,Y,t⟩ := choose s
  have := size_gap s
  have := f.upper s
  obtain ⟨U,W,b,i⟩ := through tr t r
  have := shore_bound b i
  refine bad ⟨m,a,cells c tr f t,by omega,by omega,?_⟩
  intro thin
  have := narrow tr thin f t
  omega

theorem limits (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (no : ¬ HasGlobal2PP G c) :
    G.order ≤ 911 ∧
    (12 ≤ width G r → G.order ≤ 89) ∧
    (13 ≤ width G r → G.order ≤ 35) := by
  by_cases n : 11+1 ≤ G.order
  case neg => omega
  have fail : ¬ IsKConnected G 11 := fun h => no (diameter_three c (all_centers tr d) h (by omega))
  obtain ⟨m,a,f,k,_,thin⟩ := find_cut c tr n fail
  have := f.pos
  have := f.sep
  have small : G.order ≤ 911 := by
    by_cases one : a = 1
    · have h := f.moore r (q:=9) (D:=3) (by omega) d
      rw [show geom 9 3 = 91 by decide] at h; omega
    have h := f.moore r (q:=4) (D:=3) (by omega) d
    rw [show geom 4 3 = 21 by decide] at h; omega
  refine ⟨small,?_⟩
  by_cases l : 12 ≤ width G r
  case neg => omega
  have t := thin (fun w => no (degree_six c tr d w (by omega)))
  by_cases high : 5 ≤ a
  · have j := f.moore r (q:=1) (D:=3) (by omega) d
    rw [show geom 1 3 = 3 by decide] at j; omega
  have p := f.start r
  have i := f.step r 0
  have j := f.step r 1
  have h : G.order ≤ sites G (Ball G m a r 3) := by
    rw [← Seven.total_one (G:=G)]
    apply total_le_total
    intro x _
    obtain ⟨_,e,w⟩ := d x
    rw [ite_eq_left (Ball.reach w e)]; decide
  rw [ball_add,ball_add,ball_add,show sites G (Ball G m a r 0) = a from f.group r] at h
  have e : G.order - m = 10 := by omega
  rw [e] at i j
  have alt : a = 3 ∨ a = 4 := by omega
  rcases alt with eq|eq <;> subst a <;> simp only [Nat.reduceSub,Nat.reduceAdd] at i j <;> omega

theorem all_sizes (c : Connected G) (tr : TransitiveAt G r)
    {D : Nat} (rad : ∀ x, ∃ i, i ≤ D ∧ WalkLen G x r i) (no : ¬ HasGlobal2PP G c) :
    G.order ≤ threshold D ∨
    ∃ a k, 1 ≤ a ∧ 2*a ≤ k ∧ k < threshold D ∧ width G r ≤ k+a ∧
      (¬ Wide G r → 2*width G r ≤ 2*k+a+1) ∧
      ∀ q, k ≤ a*q+a → G.order ≤ a + k * geom q D := by
  by_cases n : threshold D + 1 ≤ G.order
  case neg => exact .inl (by omega)
  have fail : ¬ IsKConnected G (threshold D) := by
    intro h; apply no
    apply (one_root_iff c r tr).mpr
    intro B sc
    exact Classical.byContradiction fun bad => Nat.lt_irrefl _ (connectivity_limit c h rad sc bad)
  obtain ⟨m,a,f,k,l,t⟩ := find_cut c tr n fail
  exact .inr ⟨a,_,f.pos,f.sep,k,l,t,fun _ u => f.moore r u rad⟩
end TenCross
#check TenCross.limits
#check TenCross.all_sizes
#print axioms TenCross.limits
#print axioms TenCross.all_sizes
