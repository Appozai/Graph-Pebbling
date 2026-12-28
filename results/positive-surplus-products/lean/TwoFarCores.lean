import TwoFarArithmetic
namespace Prepub.TwoFar
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev Code := Bool × Nat × Nat × Nat
def cores : List Code :=
  [(false,0,0,1),(false,0,1,1),(false,1,1,0),(true,0,0,1),(true,0,1,0),
   (false,0,0,2),(true,0,0,2),(false,0,1,2),(false,1,1,1),(true,1,1,1),
   (true,0,2,0),(true,0,3,0),(false,1,2,0),(false,2,2,0),(true,0,1,1),
   (true,1,1,0),(true,0,4,0)]

def stuck (e : Bool) (a b c : Nat) :=
  (2≤a → excess e (a-1) b c ≠ excess e a b c) ∧
  (2≤b → excess e a (b-1) c ≠ excess e a b c) ∧
  (2≤c → excess e a b (c-1) ≠ excess e a b c)

instance (e : Bool) (a b c : Nat) : Decidable (stuck e a b c) := by
  unfold stuck; infer_instance
instance (e : Bool) (a b c : Nat) : Decidable (linked e a b c) := by
  unfold linked; infer_instance

theorem upper (e : Bool) (a b c : Nat) (s : stuck e a b c) :
    a≤4 ∧ b≤4 ∧ c≤2 := by
  have one {a b c : Nat} (h : 5≤a) : excess e (a-1) b c = excess e a b c := by
    cases e <;> simp [excess] <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega
  have sym (a b c) : excess e a b c=excess e b a c := by
    simp [excess,or_comm,Nat.add_comm a b,Nat.min_comm a b,Nat.add_comm (2-a) (2-b)]
  refine ⟨Nat.le_of_not_gt (fun i => s.1 (by omega) (one i)),?_,?_⟩
  · apply Nat.le_of_not_gt; intro i; apply s.2.1 (by omega)
    rw [sym a (b-1),sym a b]; exact one i
  apply Nat.le_of_not_gt; intro i; apply s.2.2 (by omega)
  cases e <;> simp [excess] <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem list_check : ∀ e : Bool, ∀ a b : Fin 5, ∀ c : Fin 3,
    ((a.val≤b.val ∧ linked e a b c ∧ stuck e a b c) ↔ (e,a.val,b.val,c.val) ∈ cores) := by
  decide +kernel

theorem on_list : ∀ u ∈ cores, u.2.1≤4 ∧ u.2.2.1≤4 ∧ u.2.2.2≤2 := by
  decide

theorem seventeen (e : Bool) (a b c : Nat) :
    (a≤b ∧ linked e a b c ∧ stuck e a b c) ↔ (e,a,b,c) ∈ cores := by
  have iff (h : a≤4 ∧ b≤4 ∧ c≤2) :=
    list_check e ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  exact ⟨fun t => (iff (upper _ _ _ _ t.2.2)).mp t,
    fun t => (iff (on_list _ t)).mpr t⟩

inductive Peel (e : Bool) : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | done (a b c : Nat) : Peel e a b c a b c
  | first {a b c u v w} : 2≤a → excess e (a-1) b c = excess e a b c →
      Peel e (a-1) b c u v w → Peel e a b c u v w
  | second {a b c u v w} : 2≤b → excess e a (b-1) c = excess e a b c →
      Peel e a (b-1) c u v w → Peel e a b c u v w
  | shared {a b c u v w} : 2≤c → excess e a b (c-1) = excess e a b c →
      Peel e a b (c-1) u v w → Peel e a b c u v w

theorem reduce_all (e : Bool) (a b c : Nat) (l : linked e a b c) :
    ∃ u v w, Peel e a b c u v w ∧ (e,min u v,max u v,w) ∈ cores := by
  induction k : a+b+c using Nat.strongRecOn generalizing a b c with
  | ind z ih =>
    by_cases i : 2≤a ∧ excess e (a-1) b c = excess e a b c
    · obtain ⟨u,v,w,k,t⟩ := ih (a-1+b+c) (by omega) (a-1) b c
        (by cases e <;> simp [linked] at l ⊢ <;> omega) rfl
      exact ⟨_,_,_,.first i.1 i.2 k,t⟩
    by_cases j : 2≤b ∧ excess e a (b-1) c = excess e a b c
    · obtain ⟨u,v,w,k,t⟩ := ih (a+(b-1)+c) (by omega) a (b-1) c
        (by cases e <;> simp [linked] at l ⊢ <;> omega) rfl
      exact ⟨_,_,_,.second j.1 j.2 k,t⟩
    by_cases m : 2≤c ∧ excess e a b (c-1) = excess e a b c
    · obtain ⟨u,v,w,k,t⟩ := ih (a+b+(c-1)) (by omega) a b (c-1)
        (by cases e <;> simp [linked] at l ⊢ <;> omega) rfl
      exact ⟨_,_,_,.shared m.1 m.2 k,t⟩
    refine ⟨a,b,c,.done _ _ _,(seventeen _ _ _ _).mp ?_⟩
    have s : stuck e a b c := ⟨fun k t => i ⟨k,t⟩,fun k t => j ⟨k,t⟩,fun k t => m ⟨k,t⟩⟩
    by_cases ab : a≤b
    · rw [Nat.min_eq_left ab,Nat.max_eq_right ab]; exact ⟨ab,l,s⟩
    have ba : b≤a := by omega
    rw [Nat.min_eq_right ba,Nat.max_eq_left ba]
    have sym (a b c) : excess e a b c=excess e b a c := by
      simp [excess,or_comm,Nat.add_comm a b,Nat.min_comm a b,Nat.add_comm (2-a) (2-b)]
    refine ⟨ba,⟨l.2,l.1⟩,?_,?_,?_⟩
    · rw [sym (b-1) a,sym b a]; exact s.2.1
    · rw [sym b (a-1),sym b a]; exact s.1
    rw [sym b a (c-1),sym b a c]; exact s.2.2

#print axioms seventeen
#print axioms reduce_all
end Prepub.TwoFar
