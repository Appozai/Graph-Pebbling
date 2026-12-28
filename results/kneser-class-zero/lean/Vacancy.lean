import WeightStrategy
open GraphPebbling.Core
namespace Prepub.Weight
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {w : Board V}
def Bad (w C : Board V) (a : Nat) :=
  (∃ x, w x=a ∧ 2 ≤ C x) ∨ (∃ y, w y=2*a ∧ C y%2=0)
def holes (w C : Board V) (x : V) := if w x=1 then 1-C x%2 else 0
def Flex (G : Graph V) (w : Board V) (a : Nat) := ∀ x, w x=a →
   ∃ y z, y ≠ z ∧ G.adj x y ∧ G.adj x z ∧ w y=2*a ∧ w z=2*a
def Empty (w C : Board V) (a : Nat) := ∃ y, w y=2*a ∧ C y%2=0

omit [DecidableEq V] in
theorem persists {C B : Board V} {x y : V} {a : Nat}
    (f : B x+2=C x) (g : B y=C y+1) (o : ∀ v, v ≠ x → v ≠ y → B v=C v)
    (q : w y=2*w x) (z : w x=a → Empty w B a) (bad : Bad w C a) :
    Bad w B a := by
  by_cases d : w x=a
  · exact .inr (z d)
  rcases bad with ⟨u,h,k⟩|⟨u,h,k⟩
  · left; refine ⟨u,h,?_⟩
    by_cases j : u=y
    · subst u; omega
    rw [o _ (fun l => d (l ▸ h)) j]; assumption
  right; refine ⟨u,h,?_⟩
  by_cases i : u=x
  · subst u; omega
  rw [o _ i (fun j => by subst u; omega)]
  assumption

theorem vacancy (s : Strategy G r w) (two : Flex G w 2) (C : Board V)
    (h : ¬ Solves G C r) (a b : Nat)
    (pa : a=0 ∨ (a=2 ∧ Bad w C 1)) (pb : b=0 ∨ (b=4 ∧ Bad w C 2)) :
    wt G w C + mass G (holes w C) + a + b ≤ mass G w := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases u : ∃ x, 1 ≤ w x ∧ 2 ≤ C x
    · obtain ⟨x,p,l⟩ := u
      have step : ∃ y, G.adj x y ∧ (y=r ∨ w y=2*w x) ∧
          (w x=1 ∨ w x=2 → ∃ z, w z=2*w x ∧ z ≠ x ∧
              ((z=y ∧ C z%2=1) ∨ (z ≠ y ∧ C z%2=0))) := by
        by_cases low : w x=1 ∨ w x=2
        · have flex : Flex G w (w x) := by
            rcases low with i|i
            · rw [i]; exact s.choice
            rw [i]; exact two
          obtain ⟨j,k,ne,e,f,g,t⟩ := flex x rfl
          by_cases odd : C j%2=1
          · exact ⟨j,e,.inr g,fun _ => ⟨j,g,fun a => by subst j; omega,.inl ⟨rfl,odd⟩⟩⟩
          exact ⟨k,f,.inr t,fun _ => ⟨j,g,fun a => by subst j; omega,.inr ⟨ne,by omega⟩⟩⟩
        obtain ⟨j,e,k⟩ := s.parent x p
        exact ⟨j,e,k,fun a => False.elim (low a)⟩
      obtain ⟨y,e,q,z⟩ := step
      let B := fun v => if v=x then C x-2 else if v=y then C y+1 else C v
      have ne : x ≠ y := fun t => G.irrefl x (t ▸ e)
      have c : B x+2=C x := by simp [B]; omega
      have d : B y=C y+1 := by simp [B,Ne.symm ne]
      have f : ∀ v, v ≠ x → v ≠ y → B v=C v := by intro v i j; simp [B,i,j]
      have k : Step G C B := ⟨x,y,e,l,c,d,f⟩
      have m := step_mass G k
      have fail : ¬ Solves G B r := by
        rintro ⟨F,j,t⟩; exact h ⟨F,reach_head k j,t⟩
      have eq : w y=2*w x := q.resolve_left (fun t =>
        fail ⟨_,.refl _,by rw [← t,d]; omega⟩)
      have vacancy' (v : Nat) (i : v=1 ∨ v=2) (j : w x=v) : Empty w B v := by
        obtain ⟨t,wv,nx,hv⟩ := z (by omega)
        refine ⟨t,by omega,?_⟩
        rcases hv with ⟨rfl,jj⟩|⟨ny,jj⟩
        · omega
        rw [f _ nx ny]; omega
      have ea : holes w B = holes w C := by
        funext v; unfold holes
        by_cases i : v=x
        · subst v; split <;> omega
        by_cases j : v=y
        · subst v; split <;> omega
        rw [f _ i j]
      rw [← weight_step c d f ne eq,← ea]
      exact ih _ (by omega) _ fail
        (pa.imp_right (fun j => ⟨j.1,persists c d f eq (vacancy' 1 (by decide)) j.2⟩))
        (pb.imp_right (fun j => ⟨j.1,persists c d f eq (vacancy' 2 (by decide)) j.2⟩)) rfl
    have cap' (v : V) (i : 1 ≤ w v) : C v ≤ 1 :=
      Nat.le_of_not_gt (fun j => u ⟨v,i,j⟩)
    have empty (t : Nat) (i : 1 ≤ t) (q : Bad w C t) : ∃ v, w v=2*t ∧ C v=0 := by
      rcases q with ⟨v,z,k⟩|⟨v,z,k⟩
      · exact False.elim (u ⟨v,by omega,k⟩)
      have := cap' v (by omega)
      exact ⟨v,z,by omega⟩
    obtain ⟨i,hi⟩ : ∃ i, a=0 ∨ (a=2 ∧ w i=2 ∧ C i=0) := by
      rcases pa with t|⟨t,k⟩
      · exact ⟨r,.inl t⟩
      obtain ⟨i,d,e⟩ := empty _ (by decide) k
      exact ⟨i,.inr ⟨t,d,e⟩⟩
    obtain ⟨j,hj⟩ : ∃ j, b=0 ∨ (b=4 ∧ w j=4 ∧ C j=0) := by
      rcases pb with t|⟨t,k⟩
      · exact ⟨r,.inl t⟩
      obtain ⟨j,d,e⟩ := empty _ (by decide) k
      exact ⟨j,.inr ⟨t,d,e⟩⟩
    unfold wt
    rw [← mass_single G i a,← mass_single G j b,← mass_add,← mass_add,← mass_add]
    apply mass_mono
    intro v
    simp only [addBoard,holes,single]
    have cv : C v=0 ∨ C v=1 ∨ w v=0 := by have := cap' v; omega
    have fi : (if v=i then a else 0)=0 ∨
        ((if v=i then a else 0)=2 ∧ w v=2 ∧ C v=0) := by
      split
      · subst v; exact hi
      · exact .inl rfl
    have fj : (if v=j then b else 0)=0 ∨
        ((if v=j then b else 0)=4 ∧ w v=4 ∧ C v=0) := by
      split
      · subst v; exact hj
      · exact .inl rfl
    have prod : (C v=0 ∧ w v*C v=0) ∨ (C v=1 ∧ w v*C v=w v) ∨ (w v=0 ∧ w v*C v=0) := by
      rcases cv with l|l|l <;> simp [l]
    by_cases o : w v=1
    · simp only [o,↓reduceIte,Nat.one_mul]; omega
    simp only [o,↓reduceIte]; omega

#print axioms vacancy
end Prepub.Weight
