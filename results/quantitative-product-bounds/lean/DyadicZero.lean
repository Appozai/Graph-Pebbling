import DyadicDifference
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V} {L M : List (Board V)}

theorem witness (f : Test V) (X : Board V) (yes : mixed L f X = true) :
    ∃ S, S.Sublist L ∧ f (addBoard X (sumBoards S)) = true := by
  induction L generalizing X with
  | nil =>
    have e : addBoard X (sumBoards []) = X := by funext x; simp [addBoard]
    exact ⟨[],.slnil,by rw [e];exact yes⟩
  | cons A L ih =>
    by_cases p : mixed L f X = true
    · obtain ⟨S,s,e⟩ := ih X p
      exact ⟨S,s.cons A,e⟩
    have b : mixed L f (addBoard X A) = true := by
      simp [mixed,diff,p] at yes; exact yes
    obtain ⟨S,s,e⟩ := ih _ b
    refine ⟨A::S,s.cons_cons A,?_⟩
    have u : addBoard X (sumBoards (A::S)) = addBoard (addBoard X A) (sumBoards S) := by
      funext x; simp [addBoard,Nat.add_assoc]
    rw [u]; exact e

theorem nonempty_hit (f : Test V) (X : Board V) (start : f X = true)
    (off : mixed L f X = false) :
    ∃ S, S.Sublist L ∧ 0 < S.length ∧ f (addBoard X (sumBoards S)) = true := by
  induction L with
  | nil => change f X = false at off; simp [start] at off
  | cons A L ih =>
    by_cases p : mixed L f X = false
    · obtain ⟨S,s,k,e⟩ := ih p
      exact ⟨S,s.cons A,k,e⟩
    have b : mixed L f (addBoard X A) = true := by
      simp [mixed,diff,p] at off; exact off
    obtain ⟨S,s,e⟩ := witness _ _ b
    refine ⟨A::S,s.cons_cons A,by simp,?_⟩
    have u : addBoard X (sumBoards (A::S)) = addBoard (addBoard X A) (sumBoards S) := by
      funext x; simp [addBoard,Nat.add_assoc]
    rw [u]; exact e

/-- The dyadic zero-sum bound for a list of boards. -/
theorem zero_sum (G : Graph V) (m : Nat) (long : G.order * (2^m-1) < L.length) :
    ∃ S, S.Sublist L ∧ 0 < S.length ∧ ∀ x, sumBoards S x % 2^m = 0 := by
  classical
  let f : Test V := fun X => decide (∀ x, X x % 2^m = 0)
  let Z : Board V := fun _ => 0
  have start : f Z = true := by simp [f,Z]
  have cap (x : V) :
      power (single x 1) ((2^m-1)+1) f = fun _ => false := by
    rw [Nat.sub_add_cancel (by exact Nat.one_le_two_pow),power_two]
    funext X
    have e : f (addBoard X (scale (2^m) (single x 1))) = f X := by
      simp [f,addBoard,scale,Nat.add_mul_mod_self_left]
    simp [diff,e]
  have off : mixed L f Z = false := by
    cases a : mixed L f Z with
    | false => rfl
    | true =>
      have l := degree G L f (fun _ => 2^m-1) Z cap a
      unfold mass at l
      rw [total_const] at l
      exact False.elim (Nat.not_le_of_gt long l)
  obtain ⟨S,s,k,w⟩ := nonempty_hit _ _ start off
  exact ⟨S,s,k,by simpa [f,Z,addBoard] using w⟩

theorem leftover (s : M.Sublist L) :
    ∃ T, T.Sublist L ∧ M.length + T.length = L.length ∧
      addBoard (sumBoards M) (sumBoards T) = sumBoards L := by
  induction s with
  | slnil => exact ⟨[],.slnil,rfl,rfl⟩
  | @cons A B X _ ih =>
    obtain ⟨T,r,l,e⟩ := ih
    refine ⟨X::T,r.cons_cons X,by simp only [List.length_cons];omega,?_⟩
    funext x; have := congrFun e x; simp only [addBoard,sumBoards_cons] at *; omega
  | @cons_cons A B X _ ih =>
    obtain ⟨T,r,l,e⟩ := ih
    refine ⟨T,r.cons X,by simp only [List.length_cons];omega,?_⟩
    funext x; have := congrFun e x; simp only [addBoard,sumBoards_cons] at *; omega

theorem short_zero (G : Graph V) (m : Nat) (long : G.order * (2^m-1) < L.length) :
    ∃ S T, S.Sublist L ∧ T.Sublist L ∧ 0 < S.length ∧ S.length ≤ G.order*(2^m-1)+1 ∧
      (∀ x, sumBoards S x % 2^m = 0) ∧ S.length + T.length = L.length ∧
      addBoard (sumBoards S) (sumBoards T) = sumBoards L := by
  let n := G.order * (2^m-1) + 1
  have l : (L.take n).length = n := by
    rw [List.length_take,Nat.min_eq_left long]
  obtain ⟨S,s,p,z⟩ := zero_sum G m (L:=L.take n) (by rw [l];unfold n;omega)
  have sub := s.trans (List.take_sublist n L)
  obtain ⟨T,t,a,b⟩ := leftover sub
  exact ⟨S,T,sub,t,p,Nat.le_trans s.length_le (Nat.le_of_eq l),z,a,b⟩

end Prepub.Demand
