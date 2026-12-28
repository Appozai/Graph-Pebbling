import MoveRemove
open GraphPebbling.Core
namespace Prepub.Table
variable {V : Type} {G : Graph V} {C A : Board V} {F : Moves V}
  {u v y : V} {q m t : Nat} [DecidableEq V]

def Label (G : Graph V) (F : Moves V) (C : Board V) (q : Nat) (v : V) (w : Nat) :=
  w = 0 ∨ ∃ j, 2^j * w = q ∧ Trail G F C q v (2^j) ∧
    ∃ x i, q ≤ C x ∧ WalkLen G x v i ∧ w = 2^i

theorem label_bound (a : Label G F C q v t) : t ≤ q := by
  rcases a with z|⟨j,r,_⟩
  · omega
  rw [← r]; exact Nat.le_mul_of_pos_left t Nat.one_le_two_pow

theorem best (G : Graph V) (F : Moves V) (C : Board V) (q : Nat) (v : V) :
    ∃ w, Label G F C q v w ∧ ∀ z, Label G F C q v z → z ≤ w := by
  obtain ⟨k,⟨w,a,e⟩,least⟩ := nat_least (fun k => ∃ w, Label G F C q v w ∧ q-w=k)
    ⟨_,0,.inl rfl,rfl⟩
  refine ⟨w,a,fun z l => Nat.le_of_not_gt fun h => ?_⟩
  have := label_bound l
  exact least (q-z) (by omega) ⟨z,l,rfl⟩

structure Scene (G : Graph V) (F : Moves V) (C A : Board V)
    (m : Nat) (y : V) (t : Nat) (w : Board V) : Prop where
  legal : Legal G F
  pays : Pays G F (addBoard C A) (single y t)
  light : Light G F
  hard : ¬ Strip G (2^m) C A y t
  label : ∀ u, Label G F C (2^m) u (w u)
  greatest : ∀ u z, Label G F C (2^m) u z → z ≤ w u

theorem scene (win : Delivers G (addBoard C A) y t) (hard : ¬ Strip G (2^m) C A y t) :
    ∃ F w, Scene G F C A m y t w := by
  obtain ⟨F,l,p,r⟩ := light_table (delivers_iff_coversDist_single.mp win)
  have choose := best G F C (2^m)
  exact ⟨F,fun u => Classical.choose (choose u),l,p,r,hard,
    fun u => (Classical.choose_spec (choose u)).1,fun u => (Classical.choose_spec (choose u)).2⟩

namespace Scene
variable {w : Board V} (s : Scene G F C A m y t w)
include s

theorem nontrivial {j : Nat} (a : Trail G F C (2^m) v (2^j)) : 0 < j := by
  have b := no_single s.legal s.pays s.hard a
  have := s.pays v
  cases j with
  | zero => simp only [Nat.pow_zero] at b; omega
  | succ => omega

theorem half (v : V) : 2*w v ≤ 2^m := by
  rcases s.label v with z|⟨j,e,a,_⟩
  · simp [z]
  have b : 2 ≤ 2^j := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (s.nontrivial a)
  rw [←e]; exact Nat.mul_le_mul_right _ b

theorem distant (r : ∀ x, 2^m ≤ C x → ∀ i, WalkLen G x y i → m ≤ i) : w y = 0 := by
  rcases s.label y with z|⟨j,e,a,x,i,h,p,k⟩
  · exact z
  have b := s.half y
  have g := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (r x h i p)
  rw [k] at b
  have : 0 < 2^m := Nat.one_le_two_pow
  omega

theorem vertex (u : V) :
    C u + w u * inp G F u + 1 ≤ w u * (2*out G F u + single y t u) + 2^m := by
  rcases s.label u with z|⟨j,e,a,_⟩
  · have b : C u < 2^m := by
      apply Nat.lt_of_not_ge
      intro r
      have := s.greatest u 1 (.inr ⟨m,by simp,start G F r,u,0,r,.refl _,by simp⟩)
      omega
    simp [z]; omega
  have positive : 0 < w u := Nat.pos_of_ne_zero fun z => by
    rw [z,Nat.mul_zero] at e
    exact Nat.ne_of_gt (show 0 < 2^m from Nat.one_le_two_pow) e.symm
  have c := Nat.mul_lt_mul_of_pos_left (no_single s.legal s.pays s.hard a) positive
  simp only [addBoard,Nat.mul_add,Nat.mul_one] at c
  rw [Nat.mul_comm (2^j)] at e
  have := Nat.le_mul_of_pos_left (C u) positive
  rw [Nat.mul_add]; omega

/-- A heavily used edge doubles the weight. Each remaining used edge
    can lose strictly less than one group. -/
theorem edge (u v : V) :
    2*w u * F u v ≤ w v * F u v + (if 0 < F u v then 2^m else 0) := by
  by_cases f : 0 < F u v
  · simp only [f,↓reduceIte]
    rcases s.label u with z|⟨j,e,a,x,i,h,p,k⟩
    · simp [z]
    cases j with
    | zero => have := s.nontrivial a; omega
    | succ j =>
      rw [Nat.pow_succ,Nat.mul_comm (2^j) 2] at e a
      by_cases big : 2^j ≤ F u v
      · have path := walkLen_trans p (WalkLen.step (s.legal u v f) (WalkLen.refl _))
        have d : 2*w u ≤ w v := s.greatest _ _ (.inr ⟨j,by
            rw [←Nat.mul_assoc,Nat.mul_comm (2^j) 2]; exact e,
          extend s.light a Nat.one_le_two_pow big,x,i+1,h,path,by rw [k,Nat.pow_succ,Nat.mul_comm]⟩)
        exact Nat.le_trans (Nat.mul_le_mul_right _ d) (Nat.le_add_right ..)
      have l := Nat.mul_le_mul_left (2*w u) (Nat.le_of_not_ge big)
      rw [Nat.mul_assoc 2 (w u) (2^j),Nat.mul_comm (w u) (2^j),←Nat.mul_assoc,e] at l
      omega
  simp [Nat.eq_zero_of_not_pos f]

end Scene
end Prepub.Table
