import OrbitBlock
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

noncomputable def hit (G : Graph V) (m a : Nat) (x y : V) : Nat :=
  sites G (fun v => Same G m a y v ∧ N G x v)

theorem hit_eq (x : V) (h : Same G m a y z) : hit G m a x y = hit G m a x z := by
  unfold hit; rw [h.replace]
theorem hit_map (e : GraphIso G G) (x y : V) :
    hit G m a (e.toFun x) (e.toFun y) = hit G m a x y := by
  unfold hit
  rw [← pre_sites e]
  congr 1
  funext v
  simp only [pre,same_iff]
  apply propext; apply and_congr_right
  intro _
  refine ⟨?_,fun a => a.imp (congrArg _) e.map_adj⟩
  rintro (p|p)
  · have b := congrArg e.invFun p
    rw [e.left_inv,e.left_inv] at b
    exact .inl b
  have b := e.inv_adj p
  rw [e.left_inv,e.left_inv] at b
  exact .inr b

theorem Cells.ordered (f : Cells G m a k) (few : k < 3*a)
    (i : Side G m a x y) (j : Side G m a x z) (d : ¬ Same G m a y z)
    (e : GraphIso G G) (t : Same G m a x (e.toFun x)) :
    (Same G m a y (e.toFun y) ∧ Same G m a z (e.toFun z)) ∨
    (Same G m a z (e.toFun y) ∧ Same G m a y (e.toFun z)) := by
  have off : ¬ Same G m a (e.toFun y) (e.toFun z) := fun u => d ((same_iff e).mp u)
  rcases f.two few i j d ((i.map e).left t.flip) with l|l <;>
    rcases f.two few i j d ((j.map e).left t.flip) with h|h
  · exact (off (l.flip.then' h)).elim
  · exact .inl ⟨l,h⟩
  · exact .inr ⟨l,h⟩
  exact (off (l.flip.then' h)).elim

theorem Cells.uniform (f : Cells G m a k) (tr : TransitiveAt G r)
    (few : k < 3*a) (odd : a % 2 = 1) (s : Same G m a x u) (l : Link G m a x y) :
    hit G m a x y = hit G m a u y := by
  obtain ⟨e,ex⟩ := shift tr x u
  have fix : Same G m a x (e.toFun x) := by rw [ex]; exact s
  have eq : hit G m a x y = hit G m a u (e.toFun y) := by rw [← ex,hit_map]
  by_cases good : Same G m a y (e.toFun y)
  · exact eq.trans (hit_eq u good.flip)
  have i : Side G m a x y := ⟨l,fun h => good ((h.flip.then' fix).then' (h.map e))⟩
  let z := e.toFun y
  have j : Side G m a x z := (i.map e).left fix.flip
  have d : ¬ Same G m a y z := good
  by_cases match' : hit G m a x y = hit G m a x z
  · have rev : Same G m a y (e.toFun z) := ((f.ordered few i j d e fix).resolve_left
      (fun a => good a.1)).2
    rw [match',← ex,hit_eq (e.toFun x) rev,hit_map]
  let L := fun p => Same G m a x p ∧ hit G m a p y = hit G m a x y
  let R := fun p => Same G m a x p ∧ hit G m a p z = hit G m a x y
  have both : ∀ p, Same G m a x p → (L p ∧ ¬ R p) ∨ (R p ∧ ¬ L p) := by
    intro p xp
    obtain ⟨b,hb⟩ := shift tr x p
    subst p
    rcases f.ordered few i j d b xp with ⟨by',bz⟩|⟨by',bz⟩
    · exact .inl ⟨⟨xp,(hit_eq _ by').trans (hit_map b x y)⟩,fun h =>
        match' (h.2.symm.trans ((hit_eq _ bz).trans (hit_map b x z)))⟩
    exact .inr ⟨⟨xp,(hit_eq _ by').trans (hit_map b x y)⟩,fun h =>
        match' (h.2.symm.trans ((hit_eq _ bz).trans (hit_map b x z)))⟩
  have sum : sites G L + sites G R = a := by
    have dis : ∀ p, L p → ¬ R p := fun p a b =>
      (both p a.1).elim (fun h => h.2 b) (fun h => h.2 a)
    have or : (fun p => L p ∨ R p) = Same G m a x := by
      funext p; apply propext
      exact ⟨fun a => a.elim And.left And.left,fun a =>
        (both p a).elim (fun h => .inl h.1) (fun h => .inr h.1)⟩
    rw [sites_apart dis,or,f.group]
  have eq' : pre e R = L := by
    funext p
    change (Same G m a x (e.toFun p) ∧ hit G m a (e.toFun p) (e.toFun y) = hit G m a x y) = L p
    rw [fix.replace, same_iff, hit_map]
  have same := pre_sites e R
  rw [eq'] at same
  omega

end TenCross
#print axioms TenCross.Cells.uniform
