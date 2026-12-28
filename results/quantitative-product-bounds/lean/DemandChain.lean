import DemandChunks
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {C A : Board V} {t q : Nat} {y : V}

structure Chain (G : Graph V) (X : Board V) (y : V) (t : Nat) (P : Nat → Board V) : Prop where
  sub : ∀ i, i ≤ t → leBoard (P i) X
  inc : ∀ i j, i ≤ j → j ≤ t → leBoard (P i) (P j)
  left : ∀ i, i ≤ t → Delivers G (P i) y i
  right : ∀ i, i ≤ t → Delivers G (minus X (P i)) y (t-i)

theorem chain [DecidableEq V] (win : Delivers G C y t) : ∃ P, Chain G C y t P := by
  induction t generalizing C with
  | zero =>
    exact ⟨fun _ _ => 0, fun _ _ _ => Nat.zero_le _, fun _ _ _ _ _ => Nat.le_refl _,
      fun i hi => ⟨_,.refl _,hi⟩,fun i _ => ⟨_,.refl _,by omega⟩⟩
  | succ t ih =>
    obtain ⟨L,R,s,l,r⟩ := (delivers_split G C y 1 t).mp (by rw [Nat.add_comm];exact win)
    obtain ⟨P,h⟩ := ih r
    let F : Nat → Board V
      | 0 => fun _ => 0
      | i+1 => addBoard L (P i)
    refine ⟨F,?_,?_,?_,?_⟩
    · rintro (_|i) hi x
      · exact Nat.zero_le _
      have := s x; have := h.sub i (by omega) x
      simp only [F,addBoard] at *; omega
    · rintro (_|i) (_|j) ij hj x
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · omega
      exact Nat.add_le_add_left (h.inc i j (by omega) (by omega) x) _
    · rintro (_|i) hi
      · exact ⟨_,.refl _,Nat.zero_le _⟩
      change Delivers G (addBoard L (P i)) y (i+1)
      rw [Nat.add_comm i 1]
      exact (delivers_split G _ y 1 i).mpr ⟨L,P i,leBoard_refl _,l,h.left i (by omega)⟩
    · rintro (_|i) hi
      · apply delivers_mono G _ win
        intro x; simp [minus,F]
      rw [Nat.succ_sub_succ_eq_sub]
      apply delivers_mono G _ (h.right i (by omega))
      intro x; have := s x; simp only [minus,F,addBoard] at *; omega

def realPart (C X : Board V) : Board V := fun x => min (C x) (X x)

variable {P : Nat → Board V}

theorem real_sub (C X : Board V) : leBoard (realPart C X) C := fun _ => Nat.min_le_left _ _

theorem chain_interval [DecidableEq V] (h : Chain G (addBoard C A) y t P)
    {i j : Nat} (ij : i ≤ j) (jt : j ≤ t) :
    Delivers G (addBoard (minus C (minus (realPart C (P j)) (realPart C (P i)))) A)
      y (t-(j-i)) := by
  rw [show t-(j-i)=i+(t-j) by omega]
  apply (delivers_split G _ y _ _).mpr
  refine ⟨_,_,?_,h.left i (by omega),h.right j jt⟩
  intro x
  have := h.inc i j ij jt x
  have := h.sub j jt x
  simp only [minus,addBoard,realPart] at *
  omega

theorem chain_bounds (h : Chain G (addBoard C A) y t P) (hq : 0 < q)
    (big : t*q ≤ mass G C + G.order) (hard : ¬ Peel G q C A y t)
    (i : Nat) (hi : 0 < i) (it : i < t) :
    mass G (realPart C (P i)) < i*q + G.order*(q-1) ∧
    i*q + G.order*(q-1) - mass G (realPart C (P i)) < 2*(G.order*(q-1)) + G.order := by
  let U := realPart C (P i)
  have a : mass G U < i*q + G.order*(q-1) := by
    apply Nat.lt_of_not_ge
    intro b
    apply hard
    apply peel_large hq hi (by omega) (real_sub C (P i)) b
    apply delivers_mono G _ (h.right i (by omega))
    intro x; simp only [minus,addBoard,realPart]; omega
  have b : mass G (minus C U) < (t-i)*q + G.order*(q-1) := by
    apply Nat.lt_of_not_ge
    intro b
    apply hard
    apply peel_large hq (by omega : 0 < t-i) (by omega)
      (show leBoard (minus C U) C from fun _ => Nat.sub_le ..) b
    rw [show t-(t-i)=i by omega]
    apply delivers_mono G _ (h.left i (by omega))
    intro x; have := h.sub i (by omega) x
    simp only [minus,addBoard,U,realPart] at *; omega
  have m := minus_mass G (real_sub C (P i))
  rw [Nat.sub_mul] at b
  unfold U at a b
  have := Nat.mul_le_mul_right q (Nat.le_of_lt it)
  exact ⟨a,by omega⟩

theorem matched [DecidableEq V] (h : Chain G (addBoard C A) y t P) (hq : 0 < q)
    {i j : Nat} (ij : i < j) (jt : j ≤ t)
    (residues : ∀ x, realPart C (P j) x % q = realPart C (P i) x % q)
    (m : mass G (realPart C (P j)) + i*q = mass G (realPart C (P i)) + j*q) :
    Peel G q C A y t := by
  have sub : leBoard (realPart C (P i)) (realPart C (P j)) := by
    intro x; have := h.inc i j (by omega) jt x; unfold realPart; omega
  obtain ⟨S,s,e⟩ := exact_chunks G _ hq (j-i)
    (show ∀ x, minus (realPart C (P j)) (realPart C (P i)) x % q = 0 from
      fun x => Nat.sub_mod_eq_zero_of_mod_eq (residues x))
    (by have := minus_mass G sub; rw [Nat.sub_mul]; omega)
  refine ⟨j-i,S,by omega,by omega,s,?_,?_⟩
  · rw [e]
    exact fun x => Nat.le_trans (Nat.sub_le ..) (real_sub C (P j) x)
  · rw [e]
    exact chain_interval h (by omega) jt

end Prepub.Demand
