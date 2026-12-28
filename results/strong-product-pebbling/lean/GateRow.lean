import DiagonalLimit
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.GateRow
open Diagonal Charge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x z : V} {s i j : W}
  {C D : Board (V × W)} {U Y : Board W} {F : V → Bool}

def pairs (_G : Graph V) (F : V → Bool) (C : Board (V × W)) (i : W) : Board V :=
  fun x => if F x then 2 * (C (x,i) / 2) else 0

def score (G : Graph V) (F : V → Bool) (z : V) (C : Board (V × W)) : Board W :=
  fun i => C (z,i) + mass G (pairs G F C i)

def Clear (H : Graph W) (s : W) (F : V → Bool) (C : Board (V × W)) :=
  ∀ x i, F x = true → Near H i s → C (x,i) ≤ 1

variable (G) in
theorem shift (z : V) (n : F z = false) {t : Nat} (i : W) (D : Board (V × W)) :
    score G F z (addBoard (single (z,i) t) D) =
      addBoard (single i t) (score G F z D) := by
  funext j
  have e : pairs G F (addBoard (single (z,i) t) D) j = pairs G F D j := by
    funext y
    by_cases p : y = z
    · subst y; simp [pairs,n]
    simp [pairs,addBoard,single,p]
  simp [score,e,addBoard,single,Nat.add_assoc]

variable (G) in
theorem add_pair (z : V) (n : F z = false) (i : W) (D : Board (V × W))
    (a : x=z ∨ F x = true) :
    score G F z (addBoard (single (x,i) 2) D) =
      addBoard (single i 2) (score G F z D) := by
  rcases a with rfl | a
  · exact shift G _ n i D
  have k : z ≠ x := by rintro rfl; simp [n] at a
  funext j
  have e : pairs G F (addBoard (single (x,i) 2) D) j =
      addBoard (single x (single i 2 j)) (pairs G F D j) := by
    funext y
    by_cases p : y=x
    · subst y
      by_cases b : j=i <;> simp [pairs,a,addBoard,single,b] <;> omega
    simp [pairs,addBoard,single,p]
  simp [score,e,mass_add,mass_single,addBoard,single,k,Nat.add_left_comm]

theorem remove (c : Clear H s F (addBoard (single (x,i) 2) D))
    (n : F z = false) (j : W) :
    Clear H s F (addBoard (single (z,j) 1) D) := by
  intro y v a b
  have l : y ≠ z := by intro u; subst y; simp [n] at a
  have := c y v a b
  simp [addBoard,single,l] at *
  omega

theorem choose (u : 2 ≤ score G F z C i) :
    ∃ x, (x=z ∨ F x = true) ∧ 2 ≤ C (x,i) := by
  apply Classical.byContradiction
  intro none
  have a : ¬ 2 ≤ C (z,i) := fun p => none ⟨_,.inl rfl,p⟩
  have t : mass G (pairs G F C i) = 0 := by
    apply total_zero_of_all_zero
    intro y _
    unfold pairs
    split
    · next r =>
        have l : ¬ 2 ≤ C (y,i) := fun p => none ⟨_,.inr r,p⟩
        omega
    rfl
  unfold score at u
  rw [t] at u
  omega

theorem forbid {v : V × W} (bad : Miss (Strong G H) C (r,s))
    (adj : (Strong G H).adj v (r,s)) (p : 2 ≤ C v) : False :=
  (far bad p).2 adj

theorem exchange (h : Near G z r) (n : F z = false) (gate : ∀ x, F x = true → G.adj x z)
    (bad : Miss (Strong G H) C (r,s)) (c : Clear H s F C)
    (l : leBoard U (score G F z C)) (a : U s = 0) (e : Step H U Y) :
    Y s = 0 ∧ ∃ E, Miss (Strong G H) E (r,s) ∧ Clear H s F E ∧
      leBoard Y (score G F z E) := by
  obtain ⟨i,j,w,g,u,v,o⟩ := e
  obtain ⟨x,q,p⟩ := choose (Nat.le_trans g (l i))
  have k : Near G x z := q.imp_right (gate x)
  have js : j ≠ s := by
    intro t; subst j
    rcases q with rfl | d
    · exact forbid bad ((lift_near h (.inr w)).resolve_left
        (fun f => H.irrefl i (by have : i=s := congrArg Prod.snd f; rwa [← this] at w))) p
    have := c x i d (.inr w)
    omega
  have is : i ≠ s := by rintro rfl; omega
  have ne : i ≠ j := by rintro rfl; exact H.irrefl i w
  have b : (Strong G H).adj (x,i) (z,j) :=
    (lift_near k (.inr w)).resolve_left (fun d => ne (congrArg Prod.snd d))
  obtain ⟨D,rfl⟩ := extract p
  let E := addBoard (single (z,j) 1) D
  have path : Reach (Strong G H) (addBoard (single (x,i) 2) D) E :=
    reach_add_right _ D (reach_edge_push _ b 1)
  refine ⟨by rw [o _ (Ne.symm is) (Ne.symm js),a], E,
    fun ⟨_,r,t⟩ => bad ⟨_,reach_trans path r,t⟩,remove c n j,?_⟩
  rw [add_pair G z n i D q] at l
  unfold E
  rw [shift G z n]
  intro f
  have t := l f
  by_cases d : f=i
  · subst f; simp [addBoard,single,ne] at t ⊢; omega
  by_cases d' : f=j
  · subst f; simp [addBoard,single,d] at t ⊢; omega
  rw [o f d d']
  simp [addBoard,single,d,d'] at t ⊢
  exact t

end Prepub.GateRow
