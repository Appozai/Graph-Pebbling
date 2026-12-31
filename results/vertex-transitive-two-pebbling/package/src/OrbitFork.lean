import OrbitDefect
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

theorem no_meet (o : Outer G r x) (p : N G x u) (q : N G r u) : False := by
  rcases p with h|h <;> rcases q with g|g
  · exact o.1 (h.symm.trans g)
  · exact o.2.1 (h ▸ G.symm g)
  · exact o.2.1 (g ▸ h)
  exact o.2.2 ⟨u,h,G.symm g⟩

theorem genuine (o : Outer G r x) (p : N G x u) (q : N G u v) (t : N G r v) :
    G.adj x u ∧ Mid G r u ∧ G.adj u v ∧ G.adj v r := by
  have a := p.resolve_left (fun e => no_meet o (e ▸ q) t)
  have b := q.resolve_left (fun e => no_meet o p (e ▸ t))
  have c := t.resolve_left (fun e => no_meet o p (e ▸ q.flip))
  exact ⟨a,⟨fun e => o.2.1 (e ▸ a),fun h => o.2.2 ⟨u,a,h⟩,v,b,G.symm c⟩,b,G.symm c⟩

theorem N.map (e : GraphIso G G) (h : N G x y) : N G (e.toFun x) (e.toFun y) :=
  h.imp (congrArg _) e.map_adj
theorem N.back (e : GraphIso G G) (h : N G (e.toFun x) (e.toFun y)) : N G x y := by
  have i : N G (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) := h.map e.symm
  rwa [e.left_inv,e.left_inv] at i

theorem Dense.flex (f : Dense G m a k) (tr : TransitiveAt G r)
    (o : Outer G r x) (xy : G.adj x y) (yb : G.adj y z) (br : G.adj z r) :
    ∃ u, Flexible G r (fun _ => False) x u := by
  have l : Link G m a x y := .edge xy
  have j : Link G m a y z := .edge yb
  have g : Link G m a r z := .edge (G.symm br)
  have dis : ¬ Same G m a x z := by
    intro s
    obtain ⟨_,_,p,q⟩ := f.meet s.link g
    exact no_meet o p q
  apply Classical.byContradiction; intro bad
  have defect : ∀ u, Same G m a y u → N G x u → ∃ v, Same G m a z v ∧ ¬ N G u v := by
    intro u yu p
    apply Classical.byContradiction; intro none
    have full : ∀ v, Same G m a z v → N G u v :=
      fun v t => Classical.byContradiction fun n => none ⟨v,t,n⟩
    obtain ⟨a,m,h,b⟩ := genuine o p (full z (.self z)) (.inr (G.symm br))
    refine bad ⟨u,a,m,.inr ?_⟩
    intro w _ _ one
    obtain ⟨v,s,q,d⟩ := f.other g w
    obtain ⟨_,_,i,t⟩ := genuine o p (full v s) q
    exact d (one v i t)
  obtain ⟨u,yu,zu,ny⟩ := f.other j.flip y
  have off : ¬ N G x u := by
    intro a
    obtain ⟨xu,_,ub,_⟩ := genuine o a zu.flip (.inr (G.symm br))
    have m := (genuine o (.inr xy) (.inr yb) (.inr (G.symm br))).2.1
    exact bad ⟨y,xy,m,.inl ⟨u,z,ny,xu,ub,yb,br⟩⟩
  obtain ⟨w,yw,xw,wy⟩ := f.other l y
  obtain ⟨p,zp,yp⟩ := defect y (.self _) (.inr xy)
  obtain ⟨q,zq,wq⟩ := defect w yw xw
  obtain ⟨e,eq⟩ := shift tr y u
  have keep : Same G m a y (e.toFun y) := eq.symm ▸ yu
  have xp : e.toFun p = x := by
    have n : ¬ N G (e.toFun y) (e.toFun p) := fun h => yp (h.back e)
    have t := (j.last zp).map e
    rw [eq] at n t
    exact f.miss t (l.flip.left yu) n (fun h => off h.flip)
  have yy := keep.then' (yw.map e)
  have xq : Same G m a x (e.toFun q) := by
    rw [← xp]; exact (zp.flip.then' zq).map e
  have good : N G x (e.toFun w) := by
    apply Classical.byContradiction; intro no
    have h := f.miss (l.last yy) (l.last yu) no off
    rw [← eq] at h
    have h' := congrArg e.invFun h
    rw [e.left_inv,e.left_inv] at h'
    exact wy h'
  obtain ⟨v,zv,nv⟩ := defect _ yy good
  have same := f.miss ((l.flip.last xq).left yy) ((j.last zv).left yy)
    (fun h => wq (h.back e)) nv
  rw [same] at xq
  exact dis (xq.then' zv.flip)
end TenCross
#print axioms TenCross.Dense.flex
