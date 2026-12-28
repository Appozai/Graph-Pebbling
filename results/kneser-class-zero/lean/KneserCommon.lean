import NeighbourBypass
import KneserTargets
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Charge
set_option maxHeartbeats 2000000
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {A : Graph U} {k : Nat} {x r : V} {B : Board U}

def dropAt (B : Board U) (u : U) := fun i => B i - single u 1 i

theorem drop_mass (A : Graph U) {u : U} (a : B u=1) :
    mass A (dropAt B u)+1 = mass A B := by
  have e : addBoard (dropAt B u) (single u 1)=B := by
    funext i;by_cases r : i=u <;> simp [dropAt,addBoard,single,r,a]
  rw [←mass_single A u 1,←mass_add,e]

omit [DecidableEq U] in
theorem positive_site (m : 0 < mass A B) : ∃ u, 0 < B u := by
  apply Classical.byContradiction; intro no
  have q : mass A B=0 := total_zero_of_all_zero (fun x _ =>
    Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun a => no ⟨x,a⟩)))
  omega

theorem two_sites (m : 2 ≤ mass A B) (b : ∀ i, B i ≤ 1) :
    ∃ u v, u ≠ v ∧ B u=1 ∧ B v=1 := by
  obtain ⟨u,t⟩ := positive_site (A:=A) (B:=B) (by omega)
  have := b u
  have a : B u=1 := by omega
  have e := drop_mass A a
  obtain ⟨v,l⟩ := positive_site (A:=A) (B:=dropAt B u) (by omega)
  have n : u ≠ v := by rintro rfl;simp [dropAt,a,single] at l
  have := b v;simp [dropAt,single,Ne.symm n] at l
  exact ⟨u,v,n,a,by omega⟩

variable (K : KneserSets G A k)
def available (x r : V) (i : U) := 1-(K.set x i + K.set r i)
def sharedAt (x r : V) (i : U) := K.set x i * K.set r i

omit [DecidableEq V] [DecidableEq U] in
theorem bits_avail (i : U) : available K x r i ≤ 1 := by unfold available;omega
omit [DecidableEq V] [DecidableEq U] in
theorem bits_shared (i : U) : sharedAt K x r i ≤ 1 := by
  have := K.bit x i
  have := K.bit r i
  by_cases a : K.set x i=0
  · simp [sharedAt,a]
  simp [sharedAt,show K.set x i=1 by omega];omega

omit [DecidableEq V] [DecidableEq U] in
theorem complement_mass (x r : V) :
    mass A (available K x r)+2*k = A.order+mass A (sharedAt K x r) := by
  have e : addBoard (available K x r) (addBoard (K.set x) (K.set r)) =
      addBoard (fun _ => 1) (sharedAt K x r) := by
    funext i
    have := K.bit x i; have := K.bit r i
    by_cases b : K.set x i=0
    · simp [addBoard,available,sharedAt,b];omega
    simp [addBoard,available,sharedAt,show K.set x i=1 by omega]
  have q := congrArg (mass A) e
  have n : mass A (fun _ => 1)=A.order := by unfold Graph.order mass;rw [total_const,Nat.mul_one]
  simp only [mass_add,K.size,n] at q;omega

omit [DecidableEq V] [DecidableEq U] in
theorem hits (h : ¬G.adj x r) : 1 ≤ mass A (sharedAt K x r) := by
  apply Nat.le_of_not_gt;intro z
  apply h;apply (K.edge x r).mpr
  intro i
  have q := le_total_of_mem (f:=sharedAt K x r) (A.complete i)
  change sharedAt K x r i ≤ mass A _ at q
  have := K.bit x i
  by_cases a : K.set x i=0
  · exact .inl a
  simp only [sharedAt,show K.set x i=1 by omega,Nat.one_mul] at q;omega

omit [DecidableEq V] [DecidableEq U] in
theorem realize (b : leBoard B (available K x r)) (m : mass A B=k) :
    ∃ v, K.set v=B ∧ Common G x r v := by
  obtain ⟨v,e⟩ := K.full B (fun i => Nat.le_trans (b i) (bits_avail K _)) m
  refine ⟨v,e,(K.edge _ _).mpr ?_,(K.edge _ _).mpr ?_⟩ <;>
    intro i <;> rw [e] <;> have t := b i <;> unfold available at t <;> omega

omit [DecidableEq V] in
theorem alternatives (pos : 1 ≤ k) (m : k < mass A (available K x r)) : Rich G x r := by
  obtain ⟨D,b,s⟩ := trim_board A _ k (Nat.le_of_lt m)
  obtain ⟨u,f,p⟩ := realize K b s
  obtain ⟨i,t⟩ := positive_site (A:=A) (B:=D) (by omega)
  have g := b i; have j := bits_avail K (x:=x) (r:=r) i
  have q : available K x r i=1 := by omega
  have z := drop_mass A q
  obtain ⟨E,c,l⟩ := trim_board A (dropAt (available K x r) i) k (by omega)
  have sub : leBoard E (available K x r) :=
    fun a => Nat.le_trans (c a) (Nat.sub_le _ _)
  obtain ⟨v,h,w⟩ := realize K sub l
  refine ⟨u,v,?_,p,w⟩
  rintro rfl
  have d := c i
  rw [←f] at t
  rw [h] at t
  simp [dropAt,single,q] at d;omega

include K in
omit [DecidableEq V] in
theorem diameter (n : 3*k ≤ A.order+1) : Dia G := by
  intro x r _ h
  have := hits K h; have := complement_mass K x r
  obtain ⟨D,b,s⟩ := trim_board A (available K x r) k (by omega)
  obtain ⟨v,_,p⟩ := realize K b s
  exact ⟨v,p⟩
end Prepub.Charge
