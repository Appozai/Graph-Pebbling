import Splitting

open GraphPebbling.Core
namespace SolePile
variable {V : Type} [DecidableEq V] {G : Graph V} {r s u : V} {B E : Board V}

theorem last_entry (play : Reach G B E) (hit : 1 ≤ E r) :
    1 ≤ B r ∨ ∃ u, G.adj u r ∧ Delivers G B u 2 := by
  induction play with
  | refl => exact .inl hit
  | @tail C D p m ih =>
    obtain ⟨a,b,adj,n,da,_,same⟩ := m
    by_cases e : r = b
    · subst b; exact .inr ⟨a,adj,C,p,n⟩
    apply ih
    by_cases f : r = a
    · subst a; exact Nat.le_trans (by decide : 1 ≤ 2) n
    rw [same r f e] at hit
    exact hit

theorem step_from_two (a : G.adj u r) (p : Delivers G B u 2) : Solves G B r := by
  obtain ⟨C,w,h⟩ := p
  have l : leBoard (single u 2) C := by
    intro v; unfold single; split
    · next eq => subst v; exact h
    · exact Nat.zero_le _
  obtain ⟨D,q,d⟩ := reach_mono G l (reach_edge_push G a 1)
  exact ⟨D,reach_trans w q,by simpa [single] using d r⟩

theorem cost (p : Solves G B r) : 1 ≤ mass G B := by
  obtain ⟨C,w,h⟩ := p
  exact Nat.le_trans (Nat.le_trans h (le_total_of_mem (G.complete r))) (reach_mass_le G w)

theorem inert (small : ∀ v, B v ≤ 1) (p : Reach G B E) : E = B := by
  induction p with
  | refl => rfl
  | tail _ m ih =>
    obtain ⟨x,_,_,h,_⟩ := m
    rw [ih] at h
    have := small x
    omega

/-- Trim the payment for one arrival. Every site other than the designated source
    has at most one unit. The retained payment at the source can be made even. -/
theorem even_payment (neq : r ≠ s) (small : ∀ v, v ≠ s → B v ≤ 1)
    (p : Solves G B r) :
    ∃ A, leBoard A B ∧ A s % 2 = 0 ∧ Solves G A r := by
  suffices ∀ n : Nat, ∀ (C : Board V) (t : V), mass G C ≤ n → t ≠ s →
      (∀ v, v ≠ s → C v ≤ 1) → Solves G C t →
      ∃ A, leBoard A C ∧ A s % 2 = 0 ∧ Solves G A t from
    this _ B r (Nat.le_refl _) neq small p
  intro n
  induction n with
  | zero =>
    intro C t l _ _ h
    have := cost h
    omega
  | succ n ih =>
    rintro C t l ne thin ⟨D,w,hit⟩
    rcases last_entry w hit with start | ⟨v,a,two⟩
    · refine ⟨single t 1,?_,by simp [single,Ne.symm ne],_,.refl _,by simp [single]⟩
      intro x; unfold single; split
      · next e => subst x; exact start
      · exact Nat.zero_le _
    by_cases eq : v = s
    · subst v
      have h : 2 ≤ C s := by
        by_cases big : 2 ≤ C s
        · exact big
        have allSmall : ∀ x, C x ≤ 1 := by
          intro x; by_cases e : x = s
          · subst x; omega
          exact thin x e
        obtain ⟨Z,z,hz⟩ := two
        rw [inert allSmall z] at hz
        exact hz
      refine ⟨single s 2,?_,by simp [single],_,reach_edge_push G a 1,by simp [single]⟩
      intro x; unfold single; split
      · next e => subst x; exact h
      · exact Nat.zero_le _
    obtain ⟨X,Y,b,x,y⟩ := (delivers_split G C v 1 1).mp two
    have m := mass_mono G b
    rw [mass_add] at m
    have mx := cost x
    have my := cost y
    have tx (i : V) (e : i ≠ s) : X i ≤ 1 :=
      Nat.le_trans (Nat.le_add_right _ (Y i)) (Nat.le_trans (b i) (thin i e))
    have ty (i : V) (e : i ≠ s) : Y i ≤ 1 :=
      Nat.le_trans (Nat.le_add_left _ (X i)) (Nat.le_trans (b i) (thin i e))
    obtain ⟨U,ux,us,hu⟩ := ih X v (by omega) eq tx x
    obtain ⟨W,wy,ws,hw⟩ := ih Y v (by omega) eq ty y
    exact ⟨addBoard U W, fun i => Nat.le_trans (Nat.add_le_add (ux i) (wy i)) (b i),
      by simp [addBoard,Nat.add_mod,us,ws],step_from_two a
        ((delivers_split G _ v 1 1).mpr ⟨U,W,leBoard_refl _,hu,hw⟩)⟩

/-- With a sole movable pile of even size, appending one there never helps
    a different target, even with unrestricted moves. -/
theorem bonus (neq : r ≠ s) (small : ∀ v, v ≠ s → B v ≤ 1)
    (even : B s % 2 = 0) (loss : ¬ Solves G B r) :
    ¬ Solves G (addBoard B (single s 1)) r := by
  intro p
  obtain ⟨A,b,a,h⟩ := even_payment neq (by
    intro x e; simpa [addBoard,single,e] using small x e) p
  apply loss
  apply solves_mono G _ h
  intro x
  by_cases e : x = s
  · subst x
    have q := b s
    simp [addBoard,single] at q
    omega
  simpa [addBoard,single,e] using b x
end SolePile
