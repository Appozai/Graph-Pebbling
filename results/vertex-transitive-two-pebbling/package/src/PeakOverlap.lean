import PeakOrder
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenPeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross TenBridge
variable {m a k n : Nat} {A C : V → Prop}

variable {b i j l t s : V}


theorem away (h : AtGate.Expensive G r B) (p : Packed G B) (F : TokenFrame G r)
    (o : Occupied G r B b) (vb : G.adj v b) : ¬ Band F B 3 v := by
  intro inc
  obtain ⟨_,W,_,l,m,win,keep⟩ := inc.stock h p
  have zero : W b=0 := by
    apply Classical.byContradiction; intro q
    obtain ⟨_,T,_,lt,mt,hit,_⟩ := ((keep b q).1).stock h p
    have := h T lt (near_two o.1 hit); omega
  have ok : leBoard (addBoard W (single b 1)) B := by
    intro u; by_cases e : u=b
    · subst u; simp [addBoard,single,zero]; exact o.2
    simp [addBoard,single,e,l u]
  have := h _ ok (near_two o.1 (delivers_plus (i:=1) (j:=1) (move_one (k:=1) vb win) (lone b 1)))
  rw [mass_add,mass_single] at this; omega

def nearHoles (G : Graph V) (r v : V) (B : Board V) (w : V) :=
  G.adj w v ∧ B w=0 ∧ w≠r

-- Each distinct hot row requires its own empty site next to v.
theorem overlap (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ w, Within G w)
    (o : Occupied G r B b) (vb : G.adj v b) (pv : 1 ≤ B v) (F : TokenFrame G r) :
    sites G (Hot F B) ≤ sites G (nearHoles G r v B) := by
  have far := away h p F o vb
  let R := clearPile (clearPile B v) b
  have nz (j z : V) (a : Source F B j z) : 3 ≤ R z := by
    have nb : z≠b := fun e => a.2.1.1.2.1 (e ▸ o.1)
    have nv : z≠v := fun e => far (e ▸ Band.start 3 a)
    simpa [R,clearPile,nb,nv] using a.2.2
  let P := fun j w => nearHoles G r v B w ∧ ∃ z, Source F B j z ∧ Way G R z w
  apply inject_sites P
  · intro j a
    obtain ⟨z,f,bz⟩ := (AtGate.info h p a).2.2.1
    have s : Source F B j z := ⟨a,f,bz⟩
    obtain ⟨t,w,e,g,l,bw,ne⟩ := barrier p diam far pv s
    have tb : t≠b := fun eq => f.1.2.2 ⟨t,e,eq ▸ o.1⟩
    have tv : t≠v := fun eq => far (.step (.start 2 s) (eq ▸ e) pv)
    have pos : 1 ≤ R t := by simpa [R,clearPile,tb,tv] using p z bz t e
    exact ⟨w,⟨l,bw,ne⟩,⟨l,bw,ne⟩,z,s,.inr ⟨t,e,g,pos⟩⟩
  rintro i j w _ _ ⟨guard,x,a,wx⟩ ⟨_,z,d,wz⟩
  apply Classical.byContradiction; intro ij
  have xz : x≠z := fun e => ij (a.2.1.2.symm.trans (e ▸ d.2.1.2 : F.a x=j))
  have reg : ∀ u, G.adj x u → G.adj z u → R u=1 → 4 ≤ R x := by
    intro u xu zu one
    have wo : B u=1 := by unfold R clearPile at one; (repeat' split at one) <;> omega
    have eq : R x=B x := by have q := nz i x a; by_cases xb : x=b <;> by_cases xv : x=v <;> simp [R,clearPile,xb,xv] at q ⊢ <;> omega
    apply Nat.le_of_not_lt; intro small
    have := a.2.2
    exact AtGate.apart h p a.1 a.2.1 d.2.1 (Ne.symm ij) d.2.2 (by omega) zu (G.symm xu) wo
  -- The common w need only be considered when it is an actual empty neighbor.
  have zero : R w=0 := by simp [R,clearPile,guard.2.1]
  obtain ⟨W,l,m,hit⟩ := joint xz (nz i x a) (nz j z d) zero wx wz reg
  have ok : leBoard (addBoard (addBoard W (single v 1)) (single b 1)) B := by
    intro t
    have j := l t
    by_cases tv : t=v
    · subst t; simp [R,clearPile] at j; simp [single,addBoard,j,diff vb,pv]
    by_cases tb : t=b
    · subst t; simp [R,clearPile] at j; simp [single,addBoard,tv,j]; exact o.2
    simp [R,clearPile,tv,tb] at j; simp [addBoard,single,tv,tb,j]
  have q := move_one (k:=1) guard.1 hit
  have r' := move_one (k:=1) vb (delivers_plus (i:=1) (j:=1) q (lone v 1))
  have := h _ ok (near_two o.1 (delivers_plus (i:=1) (j:=1) r' (lone b 1)))
  rw [mass_add,mass_add,mass_single,mass_single] at this; omega

theorem alternative (h : AtGate.Expensive G r B) (p : Packed G B) (diam : ∀ w, Within G w)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B)
    (o : Occupied G r B b) (vb : G.adj v b) (pv : 1 ≤ B v) :
    3 ≤ sites G (Outside G r B) + sites G (AtGate.Tri G r v B) := by
  obtain ⟨F⟩ := exists_frame (diam r)
  have l := AtGate.pressure (n:=0) h p diam sc F
  refine Nat.le_trans (show 3 ≤ sites G (Hot F B) by omega) ?_
  refine Nat.le_trans (overlap h p diam o vb pv F) (Nat.le_trans ?_ (sites_or _ _))
  apply sites_mono; intro w q
  by_cases wr : G.adj w r
  · exact .inr ⟨wr,q.1,q.2.1⟩
  exact .inl ⟨q.2.2,wr,q.2.1⟩

end TenPeak
#print axioms TenPeak.overlap
#print axioms TenPeak.alternative
