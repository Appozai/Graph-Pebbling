import BridgeTags
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

variable (sz : A.order=2*k+s) (lo : 1 ≤ s) (hi : s < k) (two : 2 ≤ s) (odd : k=2*s+1)
variable {z i : V}

def passage (r g h z : V) := together K r g h ∧ ∀ a,
  K.set r a + available K r g a + available K r h a + outer K r z a=1

theorem reflect (p : passage K r g h z) : passage K r h g z :=
  ⟨reversePair K p.1,fun a => by have := p.2 a;omega⟩

theorem otherUnique (p : passage K r g h z) (q : passage K r g i z) : h=i := by
  apply gate_inj K p.1.2.1 q.1.2.1
  funext a;have := p.2 a;have := q.2 a;omega

include sz in
theorem leftOver {B : Board U} (a : together K r g h)
    (f : ∀ i, K.set r i + available K r g i + available K r h i + B i=1) :
    mass A B = k-s := by
  have e : addBoard (addBoard (addBoard (K.set r) (available K r g)) (available K r h)) B =
      (fun _ => 1) := funext f
  have m := congrArg (mass A) e
  rw [mass_add,mass_add,mass_add,omit_size K sz a.1,omit_size K sz a.2.1,K.size,
    show mass A (fun _ => 1)=A.order by unfold Graph.order mass;rw [total_const,Nat.mul_one]] at m
  omega

include odd in
theorem middleFree (p : passage K r g h z) : loose (rooms K sz lo hi r) z := by
  have m := leftOver K sz p.1 p.2
  constructor
  · rintro rfl
    have : mass A (outer K z z)=0 := total_zero_of_all_zero (by intro i _;simp [outer])
    omega
  intro i u
  rcases u with ⟨b,rfl⟩|⟨_,_,t⟩
  · have := (gate_iff K).mp b;omega
  omega

include sz odd in
theorem middleCover (p : passage K r g h z) :
    ∃ i, G.adj r i ∧ ∀ a b, passage K r a b z → together K r i a := by
  have := leftOver K sz p.1 p.2
  obtain ⟨D,l,m⟩ := trim_board A (outer K r z) s (by omega)
  obtain ⟨i,c,e⟩ := gate_of K sz (r:=r) (D:=D) (by
    intro j;have u := l j;unfold outer at u;have := K.bit z j;dsimp;omega) m
  refine ⟨i,c,?_⟩
  intro a b w
  refine ⟨c,w.1.1,?_⟩
  intro j;have u := l j;rw [←e] at u
  have v := w.2 j;unfold available at u v;omega

include odd in
theorem middlePath (a : together K r g h) (t : (rooms K sz lo hi r).site g x) :
    ∃ y z, (rooms K sz lo hi r).site h y ∧ passage K r g h z ∧ G.adj x z ∧ G.adj z y := by
  obtain ⟨b,c,d⟩ := t
  let B : Board U := fun i => 1-(K.set r i + available K r g i + available K r h i)
  have e (i) : K.set r i + available K r g i + available K r h i + B i=1 := by
    have := a.2.2 i;have := K.bit r i;unfold B available;omega
  have m := leftOver K sz a e
  have u := inner_mass K r x
  have bits (i) : addBoard B (outer K x r) i ≤ 1 := by
    have := e i;unfold addBoard outer;omega
  obtain ⟨z,l⟩ := K.full _ bits (by rw [mass_add,m,u,d];omega)
  have p : passage K r g h z := by
    refine ⟨a,?_⟩;intro i
    have := e i;unfold outer;rw [l];unfold addBoard outer;omega
  have j : G.adj x z := by
    apply (K.edge _ _).mpr;intro i
    have f := congrFun (forced K sz b c d) i
    have := e i;have := K.bit r i
    rw [l];unfold addBoard outer;unfold outer at f;omega
  have sub : leBoard (available K r h) (available K r z) := by
    intro i;have v := p.2 i;unfold outer available at v;unfold available;omega
  have w : mass A (outer K z r)=k-s := (inner_mass K r z).trans (leftOver K sz a p.2)
  obtain ⟨y,_,q,o⟩ := destination K sz lo hi a.2.1 sub
    (show leBoard (outer K z r) (outer K z r) from fun _ => Nat.le_refl _) w
  exact ⟨y,z,q,p,j,o⟩
end Prepub.Paired
