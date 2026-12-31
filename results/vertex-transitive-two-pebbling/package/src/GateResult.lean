import GateBound
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

namespace AtGate

def common (G : Graph V) (r b : V) (w : V) := G.adj w r ∧ G.adj w b

-- In any counterexample with enough extra mass, at least three different
-- edges at the root lie in many triangles, even restricting the third
-- vertex to be initially empty.
theorem crowded (h : Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (high : 2*G.order + 1 + n ≤ mass G B + supportSize G B) :
    3 + n ≤ sites G (fun b => G.adj b r ∧ B b = 0 ∧ 2 + n ≤ sites G (Tri G r b B)) ∧
    ∀ b, G.adj b r → 0 < B b → 3 + n ≤ sites G (Tri G r b B) := by
  classical
  obtain ⟨F⟩ := exists_frame (diam r)
  constructor
  · have a : 3 + n ≤ sites G (Hot F B) := by have := pressure h p diam high F; omega
    have big : ∀ y, Hot F B y → F.Big B y := fun y l =>
      ⟨l.1,by rw [F.rest_mid _ l.1,(info h p l).2.1]; decide⟩
    refine Nat.le_trans a ?_
    apply inject_sites (fun x v => F.z x = v)
    · intro y t
      obtain ⟨e,br⟩ := F.mid y t.1
      obtain ⟨R,s⟩ := staged h p t e br
      have b := s.bound (.inr t) h p diam high
      rw [ite_eq_left t] at b
      exact ⟨F.z y,⟨br,F.big_nbr h.co (big _ t) e br,by omega⟩,rfl⟩
    intro x y w i j e d
    exact F.z_inj h.co (big _ i) (big _ j) (e.trans d.symm)
  intro b br one
  obtain ⟨R,s⟩ := occupied F h br one
  have t := s.bound (.inl rfl) h p diam high
  rw [ite_eq_right (show ¬ Hot F B r from fun a => a.1.1 rfl)] at t
  omega

def FewTriangles (G : Graph V) (r : V) (n : Nat) : Prop :=
  sites G (fun b => G.adj b r ∧ 2+n ≤ sites G (common G r b)) < 3+n

theorem price_case (c : Connected G) (diam : ∀ u, Within G u)
    (h : FewTriangles G r n)
    (price : piRooted G c r 1 + 10 ≤ mass G B)
    (sc : 2*G.order + 1 + n ≤ mass G B + supportSize G B)
    (p : Packed G B) : Delivers G B r 2 := by
  apply Classical.byContradiction; intro no
  have hard : Expensive G r B := fun W l d => by have := cheap_forbidden c no W l d; omega
  apply Nat.not_le_of_lt h
  refine Nat.le_trans (crowded hard p diam sc).1 ?_
  apply sites_mono
  rintro v ⟨vr,_,t⟩
  exact ⟨vr,Nat.le_trans t (sites_mono fun _ g => ⟨g.1,g.2.1⟩)⟩

theorem sparse (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (h : FewTriangles G r (2*(piK G c 1 - G.order)))
    (deg : 7 ≤ width G r) (size : k ≤ 9) (l : k+1 ≤ width G r)
    (high : 9 ≤ k + (piK G c 1 - G.order)) : HasGlobal2PP G c := by
  by_cases wide : Wide G r
  · exact degree_six c tr d wide deg
  have conn := connected_nine c tr wide size l
  apply (one_root_iff c r tr).mpr
  intro B sc
  apply Classical.byContradiction; intro no
  obtain ⟨C,t,b,p⟩ := minimal_failure c sc no
  have := (ordinary_holes c conn t b).1
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G C
  exact b (price_case c (all_centers tr d) h (by omega) (by omega) p)

theorem nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (few : FewTriangles G r 0) : HasGlobal2PP G c := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,eq⟩ := nine_residue c tr d deg no
  exact no (sparse c tr d (by simpa [eq]) (by omega) (k:=9) (by decide) deg (by omega))

theorem triangle_free_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r)
    (free : ∀ b w, G.adj b r → G.adj w r → ¬ G.adj w b) : HasGlobal2PP G c := by
  apply nine c tr d deg
  have none : sites G (fun b => G.adj b r ∧ 2+0 ≤ sites G (common G r b)) = 0 := by
    apply total_zero_of_all_zero; intro v _
    apply ite_eq_right; rintro ⟨vr,l⟩
    obtain ⟨w,wr,wv⟩ := sites_some (G:=G) (p:=common G r v) (by omega)
    exact free v w vr wr wv
  unfold FewTriangles; omega
end AtGate
end TenCross
#check TenCross.AtGate.crowded
#check TenCross.AtGate.sparse
#check TenCross.AtGate.nine
#print axioms TenCross.AtGate.crowded
#print axioms TenCross.AtGate.sparse
#print axioms TenCross.AtGate.nine
#print axioms TenCross.AtGate.triangle_free_nine
