import TreeQuota
open GraphPebbling.Core
namespace Prepub.Tree
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} (T : Rooting G r)
variable {i : Bool} {t : Nat} {C D : Board2 V} {f : Board V}

omit [DecidableEq V] in
theorem across {x y : V} (e : G.adj x y) (j k : Bool) :
    (Strong G edge2).adj (x,j) (y,k) := by
  by_cases b : j=k
  · exact .inl (.inr ⟨b,e⟩)
  exact .inr ⟨e,b⟩

theorem step_safe (h : Sealed T i t C) (step : Step (Strong G edge2) C D) :
    Sealed T i t D := by
  obtain ⟨f,s⟩ := h
  obtain ⟨⟨x,j⟩,⟨y,k⟩,adj,_,a,b,c⟩ := step
  by_cases e : x=y
  · subst y
    have ne : j ≠ k := by rintro rfl; exact (Strong G edge2).irrefl _ adj
    refine ⟨f,s.1,fun v => ?_⟩
    have q := s.2 v
    by_cases h : v=x
    · subst v
      have or : (j=i ∧ k=(!i)) ∨ (j=(!i) ∧ k=i) := by
        cases i <;> cases j <;> cases k <;> simp_all
      unfold Slot at q ⊢
      rcases or with ⟨rfl,rfl⟩|⟨hj,rfl⟩
      · split at q <;> split <;> first | contradiction | omega
      rw [hj] at a
      split at q <;> split <;> first | contradiction | omega
    rw [c (v,i) (by simp [h]) (by simp [h]),c (v,!i) (by simp [h]) (by simp [h])]
    exact q
  have edge : G.adj x y := by
    rcases adj with (d|d)|d
    · exact False.elim (e d.1)
    · exact d.2
    exact d.1
  have sub : Shift i D C x 2 :=
    shift_at a.symm (c (x,!j) (by simp) (by simp [e])).symm
  have add : Shift i C D y 1 := shift_at b (c (y,!k) (by simp [Ne.symm e]) (by simp))
  have keep (v : V) (l : Bool) (u : v ≠ x) (w : v ≠ y) : D (v,l) = C (v,l) :=
    c _ (by simp [u]) (by simp [w])
  rcases T.sides x y edge with ⟨p,m⟩|⟨p,m⟩
  · subst y; exact lower_quota T p s sub add keep
  subst x; exact raise_quota T p s (.inl add) (.inl sub) (fun v l a b => keep v l b a)

theorem sealed_fails (h : Sealed T i t C) : ¬ Delivers (Strong G edge2) C (r,i) t := by
  rintro ⟨D,e,q⟩
  have hh : Sealed T i t D := by
    clear q
    induction e with
    | refl => exact h
    | tail _ st ih => exact step_safe T ih st
  obtain ⟨f,s⟩ := hh
  have := s.2 r
  simp [Slot] at this
  omega

omit [DecidableEq V] in
theorem stuck {B : Board2 V} (h : ¬ Delivers (Strong G edge2) B (r,i) t) :
    B (r,i)+B (r,!i)/2 < t := by
  classical
  have adj : (Strong G edge2).adj (r,!i) (r,i) :=
    .inl (.inl ⟨rfl,show (!i) ≠ i by simp⟩)
  apply Nat.lt_of_not_ge
  intro a
  exact h ⟨_,sweep_reach B adj,by simpa [sweep] using a⟩

/-- An optimized upward sweep always yields a certificate if the target fails.
A first arrival at a nonroot must break ties between odd piles. -/
theorem fails_sealed (h : ¬ Delivers (Strong G edge2) C (r,i) t) : Sealed T i t C := by
  induction hn : mass (Strong G edge2) C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases a : ∃ x j, x ≠ r ∧ 2 ≤ C (x,j)
    · obtain ⟨x,j,nr,p⟩ := a
      have ne := up_ne T nr
      let y := T.up x
      let k := if y=r ∨ C (y,!i)%2=0 then i else !i
      let B : Board2 V := fun v =>
        if v=(x,j) then C v-2 else if v=(y,k) then C v+1 else C v
      have a1 : B (x,j)+2=C (x,j) := by simp [B]; omega
      have a2 : B (y,k)=C (y,k)+1 := by simp [B,y,ne]
      have a3 : ∀ v, v ≠ (x,j) → v ≠ (y,k) → B v=C v := by
        intro v u w; simp [B,u,w]
      have q : Step (Strong G edge2) C B := ⟨_,_,across (T.edge x nr) j k,p,a1,a2,a3⟩
      have drop := step_mass _ q
      obtain ⟨f,s⟩ := ih _ (show mass (Strong G edge2) B < n by omega) (C:=B)
        (by rintro ⟨F,m,u⟩; exact h ⟨_,reach_head q m,u⟩) rfl
      have u : B (x,!j) = C (x,!j) := a3 _ (by simp) (by simp [y,Ne.symm ne])
      have v : B (y,!k) = C (y,!k) := a3 _ (by simp [y,ne]) (by simp)
      refine raise_quota T nr s (.inr (shift_at a1.symm u.symm))
        (.inr ⟨shift_at a2 v,?_,?_⟩) ?_
      · intro root
        have wk : k=i := by simp [k,y,root]
        rw [wk] at a2; exact a2
      · by_cases e : y = r
        · exact .inr (.inr e)
        by_cases w : C (y,!i)%2=0
        · have wk : k=i := by simp [k,w]
          rw [wk] at v
          exact .inr (.inl (v ▸ w : B (y,!i)%2=0))
        have wk : k=(!i) := by simp [k,e,w]
        rw [wk] at a2
        change _ ∨ B (y,!i)%2=0 ∨ _
        right; left; omega
      · intro z l e d; exact (a3 _ (by simp [e]) (by simp [y,d])).symm
    refine ⟨fun _ => 0,rfl,fun x => ?_⟩
    rw [incoming_zero]; unfold Slot
    split
    · rename_i e; subst x; simpa using stuck h
    rename_i nr
    have b (j : Bool) : C (x,j) ≤ 1 := Nat.le_of_not_gt (fun p => a ⟨x,j,nr,p⟩)
    have := b i; have := b (!i); simp only [↓reduceIte]; omega

theorem certificate_iff : (¬ Delivers (Strong G edge2) C (r,i) t) ↔ Sealed T i t C :=
  ⟨fails_sealed T,sealed_fails T⟩

end Prepub.Tree
