import BatchMoves
open GraphPebbling.Core
namespace Prepub.Batching
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {A B C D E : Board V}
    {W : V → V → Prop} {x y z : V} {m : Nat}

theorem choices (q : enough G W B m) (l : leBoard A B) : enough G W A m :=
  fun x a => q x (Nat.lt_of_lt_of_le a (l x))

theorem exists_slot (q : 0 < m) (p : m ≤ size G (W x)) : ∃ z,W x z := by
  apply Classical.byContradiction;intro n
  have t : size G (W x)=0 := total_zero_of_all_zero
    (by intro i _;simp [show ¬W x i from fun v => n ⟨i,v⟩])
  omega

theorem gainTwo (G : Graph V) (C D : Board V) (z : V) :
    pairSum G (addBoard C (plus (plus D z) z))=pairSum G (addBoard C D)+1 := by
  rw [gain,gain];simp only [plus,addBoard,single,↓reduceIte];omega

theorem rounding (C : Board V) (p : 0 < m) (q : enough G W B m) :
    ∃ D, Assign W B D ∧
      m * (mass G B + 2*pairSum G C) ≤ 2*m*pairSum G (addBoard C D) + budget G W B C := by
  induction hn : mass G B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases pos : ∃ x,0 < B x
    · obtain ⟨x,t⟩ := pos
      obtain ⟨A,rfl⟩ := rem t
      have le := plus_le A x
      have small := choices q le
      have u := plus_size G A x
      by_cases collide : ∃ z, W x z ∧ possible W A z
      · obtain ⟨z,b,y,a,c⟩ := collide
        obtain ⟨E,rfl⟩ := rem a
        have s := plus_size G E y
        obtain ⟨F,j,v⟩ := ih _ (show mass G E < n by omega) (choices small (plus_le E y)) rfl
        have cost := baseCost G (fun i => Nat.le_trans (plus_le E y i) (le i)) C W
        refine ⟨plus (plus F z) z,.push b (.push c j),?_⟩
        rw [gainTwo,←hn,u,s]
        simp only [Nat.mul_add,Nat.mul_one] at v ⊢
        omega
      have alone (z) (b : W x z) : ¬possible W A z := fun a => collide ⟨z,b,a⟩
      obtain ⟨F,j,v⟩ := ih _ (show mass G A < n by omega) small rfl
      by_cases odd : ∃ z,W x z ∧ C z%2=1
      · obtain ⟨z,b,w⟩ := odd
        have e : F z=0 := Nat.eq_zero_of_not_pos (fun k => alone z b (j.used k))
        have := baseCost G le C W
        refine ⟨plus F z,.push b j,?_⟩
        rw [gain,←hn,u,e,Nat.add_zero (C z),w]
        simp only [Nat.mul_add,Nat.mul_one] at v ⊢;omega
      have even (z) (b : W x z) : C z%2=0 := by
        have ne : C z%2≠1 := fun k => odd ⟨z,b,k⟩
        omega
      have a := q x t
      have cost := uniqueCost G alone even
      obtain ⟨z,b⟩ := exists_slot p a
      refine ⟨plus F z,.push b j,?_⟩
      rw [gain,←hn,u]
      simp only [Nat.mul_add,Nat.mul_one] at v ⊢;omega
    have h := zeroBoard pos
    subst B
    refine ⟨_,.nil,?_⟩
    have eq : addBoard C (fun _ => 0)=C := by funext i;simp [addBoard]
    rw [eq,←hn,show mass G (fun _ => 0)=0 from total_zero_of_all_zero (fun _ _ => rfl),
      Nat.zero_add,←Nat.mul_assoc,Nat.mul_comm m 2];omega

theorem legal_rounding (C : Board V) (p : 0 < m) (q : enough G W B m)
    (edge : ∀ x y,W x y → G.adj x y) :
    ∃ D, Reach G (addBoard C (addBoard B B)) (addBoard C D) ∧
      (∀ z, 0 < D z → possible W B z) ∧
      m * (mass G B + 2*pairSum G C) ≤ 2*m*pairSum G (addBoard C D) + budget G W B C := by
  obtain ⟨D,j,v⟩ := rounding C p q
  exact ⟨D,reach_add_left G C (j.legal edge),fun _ => j.used,v⟩
end Prepub.Batching
