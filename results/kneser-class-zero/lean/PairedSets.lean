import PairedMean
import KneserClass
open GraphPebbling.Core GraphPebbling.PaperD Prepub.Charge
namespace Prepub.Paired
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k s : Nat} {x r g h : V} (K : KneserSets G A k)

def outer (r x : V) (i : U) := K.set x i - K.set r i

theorem diff_eq {a b : Board U} (e : mass A a=mass A b) :
    mass A (fun i => a i-b i)=mass A (fun i => b i-a i) := by
  have q : addBoard a (fun i => b i-a i)=addBoard b (fun i => a i-b i) := by
    funext i;simp only [addBoard];omega
  have := congrArg (mass A) q;rw [mass_add,mass_add] at this;omega

theorem outside (r x : V) :
    mass A (available K r x) + mass A (outer K r x) + k = A.order := by
  have q : addBoard (addBoard (available K r x) (outer K r x)) (K.set r) =
      fun _ => 1 := by
    funext i;have := K.bit r i;have := K.bit x i
    unfold addBoard available outer;omega
  have := congrArg (mass A) q
  rw [mass_add,mass_add,K.size,show mass A (fun _ => 1)=A.order by
    unfold Graph.order mass;rw [total_const,Nat.mul_one]] at this
  exact this

theorem gate_iff : G.adj r g ↔ mass A (outer K r g)=k := by
  constructor
  · intro a
    rw [show outer K r g=K.set g by
      funext i;have := (K.edge _ _).mp a i;unfold outer;omega,K.size]
  intro m
  have e := total_tight (G:=A) (A:=outer K r g) (D:=K.set g)
    (fun i => Nat.sub_le _ _) (by rw [m,K.size];omega)
  apply (K.edge _ _).mpr; intro i;have := e i;unfold outer at this;omega

theorem two_parts {B : Board U} {n : Nat} (p : 1 ≤ n) (m : n < mass A B) (bits : ∀ i,B i ≤ 1) :
    ∃ D E, D ≠ E ∧ leBoard D B ∧ mass A D=n ∧ leBoard E B ∧ mass A E=n := by
  obtain ⟨D,b,s⟩ := trim_board A B n (by omega)
  obtain ⟨i,t⟩ := positive_site (A:=A) (B:=D) (by omega)
  have q : B i=1 := by have := b i;have := bits i;omega
  have z := drop_mass A q
  obtain ⟨E,c,l⟩ := trim_board A (dropAt B i) n (by omega)
  refine ⟨D,E,?_,b,s,fun a => Nat.le_trans (c a) (Nat.sub_le _ _),l⟩
  rintro rfl;have d := c i;simp [dropAt,single,q] at d;omega

variable (sz : A.order=2*k+s)
include sz in
theorem omit_size (a : G.adj r g) : mass A (available K r g)=s := by
  have := outside K r g;have := (gate_iff K).mp a;omega

theorem gate_inj (a : G.adj r g) (b : G.adj r h)
    (e : available K r g=available K r h) : g=h := by
  apply K.inj; funext i
  have := (K.edge _ _).mp a i;have := (K.edge _ _).mp b i
  have := K.bit g i; have := K.bit h i
  have := congrFun e i;unfold available at this;omega

include sz in
theorem gate_of {D : Board U} (b : leBoard D (fun i => 1-K.set r i)) (m : mass A D=s) :
    ∃ g, G.adj r g ∧ available K r g=D := by
  let C := fun i => 1-(K.set r i + D i)
  have eq : addBoard (addBoard (K.set r) D) C=fun _ => 1 := by
    funext i;have : D i ≤ 1-K.set r i := b i;have := K.bit r i;unfold addBoard C;omega
  have q := congrArg (mass A) eq
  rw [mass_add,mass_add,K.size,m,show mass A (fun _ => 1)=A.order by
    unfold mass Graph.order;rw [total_const,Nat.mul_one]] at q
  obtain ⟨g,e⟩ := K.full C (fun i => Nat.sub_le _ _) (by omega)
  refine ⟨g,(K.edge _ _).mpr ?_,?_⟩
  · intro i;rw [e];unfold C;omega
  funext i;unfold available;rw [e];have : D i ≤ 1-K.set r i := b i;unfold C;omega

include sz in
theorem forced (a : G.adj r g) (b : G.adj x g) (m : mass A (outer K r x)=s) :
    outer K r x=available K r g := by
  apply funext;apply total_tight (G:=A)
  · intro i;have := K.bit x i;have := (K.edge _ _).mp b i
    unfold outer available;omega
  rw [m,omit_size K sz a];omega

def rooms (sz : A.order=2*k+s) (_lo : 1 ≤ s) (_hi : s < k) (r : V) : Rooms G r where
  site g x := G.adj r g ∧ G.adj x g ∧ mass A (outer K r x)=s
  valid := by
    intro g x t;obtain ⟨a,b,m⟩ := t
    refine ⟨a,b,?_,fun e => by have := (gate_iff K).mp e;omega⟩
    rintro rfl
    have : mass A (outer K x x)=0 := total_zero_of_all_zero (by intro i _;simp [outer])
    omega
  unique := by
    intro g h x u v
    obtain ⟨a,b,m⟩ := u;obtain ⟨c,d,_⟩ := v
    exact gate_inj K a c ((forced K sz a b m).symm.trans (forced K sz c d m))
end Prepub.Paired
