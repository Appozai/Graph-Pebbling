import DemandChunks
open GraphPebbling.Core
namespace Prepub.Remainder
open Demand
variable {V : Type} [DecidableEq V] {G : Graph V} {D C : Board V} {m : Nat}

def chunks (m : Nat) (C : Board V) : Board V := fun i => C i / (2^m)
def tail (m : Nat) (C : Board V) : Board V := fun i => C i % (2^m)

omit [DecidableEq V] in
theorem split (m : Nat) (C : Board V) : addBoard (scale (2^m) (chunks m C)) (tail m C) = C :=
  funext fun _ => Nat.div_add_mod _ _

omit [DecidableEq V] in
theorem count (G : Graph V) (m : Nat) (C : Board V) :
    mass G (chunks m C) * 2^m + mass G (tail m C) = mass G C := by
  rw [Nat.mul_comm,←scale_mass,←mass_add,split]

theorem fewer (h : Connected G) (diam : HasDiam G m) (loss : ¬ CoversDist G C D) :
    mass G (chunks m C) < mass G D := by
  apply Nat.lt_of_not_ge; intro le
  apply loss
  apply coversDist_mono G _ (chunk_play h diam _ _ le)
  intro i
  exact Nat.mul_div_le _ _

theorem miss (h : Connected G) (diam : HasDiam G m) (loss : ¬ CoversDist G C D)
    (E : Board V) (l : leBoard E D)
    (unpaid : mass G D ≤ mass G (chunks m C) + mass G E) :
    ¬ CoversDist G (tail m C) E := by
  intro w
  have u := minus_mass G l
  have a := chunk_play h diam (chunks m C) (minus D E) (by omega)
  have r := coversDist_add G a w
  rw [subtract l,split] at r
  exact loss r

theorem replay (h : Connected G) (m : Nat) {extra : Nat}
    (cash : piK G h (mass G D) ≤ mass G C + extra)
    (Z : Board V) (enough : mass G (chunks m C)*2^m + extra ≤ mass G Z)
    (v : V) : Delivers G (addBoard (tail m C) Z) v (mass G D) := by
  apply (piK_spec G h _).1
  rw [mass_add]
  have := count G m C
  omega

theorem pair_loss (h : Connected G) (diam : HasDiam G m)
    (loss : ¬ CoversDist G C D)
    (cash : piK G h (mass G D) ≤ mass G C)
    (x y : V) (thin : ∀ i, i ≠ x → i ≠ y → C i = 0) :
    mass G (chunks m C) + 1 = mass G D ∧ 2^m ≤ mass G (tail m C) ∧
    (∀ v, 0 < D v → ¬ Solves G (tail m C) v) ∧
    (∀ Z : Board V, (mass G D-1)*2^m ≤ mass G Z →
      ∀ v, Delivers G (addBoard (tail m C) Z) v (mass G D)) := by
  have top : leBoard (tail m C) (addBoard (single x (2^m-1)) (single y (2^m-1))) := by
    intro i
    have k := Nat.mod_lt (C i) (show 0 < 2^m from Nat.one_le_two_pow)
    by_cases a : i=x
    · simp only [tail,addBoard,single,a,↓reduceIte] at *; omega
    by_cases b : i=y
    · simp only [tail,addBoard,single,b,↓reduceIte] at *; omega
    simp [tail,thin i a b,addBoard]
  have r := mass_mono G top
  rw [mass_add,mass_single,mass_single] at r
  have f := fewer h diam loss
  have q := count G m C
  have v := stack_floor h diam (mass G D)
  have p : 0 < 2^m := Nat.one_le_two_pow
  have eq : mass G (chunks m C)+1 = mass G D := by
    apply Nat.le_antisymm f
    apply Nat.le_of_not_gt
    intro z
    have t := Nat.mul_le_mul_right (2^m) z
    rw [Nat.succ_mul,Nat.succ_mul] at t
    omega
  rw [←eq,Nat.succ_mul,eq] at v
  refine ⟨eq,by omega,?_,?_⟩
  · intro u a w
    have sub : leBoard (single u 1) D := by
      intro i; by_cases e : i=u <;> simp [single,e] <;> omega
    exact miss h diam loss _ sub (by rw [mass_single];omega)
      (delivers_iff_coversDist_single.mp w)
  intro Z z u
  apply replay h m (extra:=0) (by simpa using cash) Z _ u
  rw [←eq,Nat.add_sub_cancel] at z
  simpa using z

/-- In a two-source ordinary failure, at least one actual source
    must be diametrically opposite every request at once. -/
theorem common_far (h : Connected G) (diam : HasDiam G m)
    (loss : ¬ CoversDist G C D)
    (cash : piK G h (mass G D) ≤ mass G C)
    (x y : V) (thin : ∀ i, i ≠ x → i ≠ y → C i = 0) :
    ∃ z, 0 < C z ∧ (z=x ∨ z=y) ∧ ∀ v, 0 < D v → d h z v=m := by
  obtain ⟨_,r,bad,_⟩ := pair_loss h diam loss cash x y thin
  let A := tail m C
  have sub : leBoard A (addBoard (single x (A x)) (single y (A y))) := by
    intro i
    by_cases e : i=x
    · subst i; simp [addBoard,single]
    by_cases f : i=y
    · subst i; simp [addBoard,single]
    simp [A,tail,thin i e f,addBoard]
  have l := mass_mono G sub
  rw [mass_add,mass_single,mass_single] at l
  have pool : 2^m ≤ A x + A y := Nat.le_trans r l
  have pick : ∃ z, (z=x ∨ z=y) ∧ 2^m ≤ 2*A z := by
    by_cases e : 2^m ≤ 2*A x
    · exact ⟨x,.inl rfl,e⟩
    exact ⟨y,.inr rfl,by omega⟩
  obtain ⟨z,u,k⟩ := pick
  have p : 0 < 2^m := Nat.one_le_two_pow
  have le : A z ≤ C z := Nat.mod_le _ _
  refine ⟨z,by omega,u,?_⟩
  intro v q
  apply Nat.le_antisymm (bounded h diam _ _)
  apply Nat.le_of_not_gt
  intro short
  have j := Nat.pow_le_pow_right (show 0 < 2 by decide) short
  rw [Nat.pow_succ] at j
  apply bad v q
  apply delivers_of_walkLen G (metric h z v).1 (k:=1)
  change 1 * 2 ^ d h z v ≤ A z
  omega

end Prepub.Remainder
