import ReserveCut
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

def Priced (h : Connected G) (C D : Board V) :=
  ∀ y, 0 < D y → piRooted G h y (mass G D) + 1 ≤ mass G C + supportSize G D

theorem stack_pairs (h : Connected G)
    (pos : 0 < mass G D) (cash : Priced h C D)
    (empty : ∀ i, 0 < D i → C i = 0) :
    mass G D ≤ mass G (pairs C) := by
  obtain ⟨y,hy⟩ := positive_site pos
  let A := decAt (marks D) y
  have a : Extra D A := by
    intro i
    by_cases e : i=y
    · simp [A,decAt,e,marks,hy]
    simp [A,decAt,e,marks]; split <;> omega
  have m := mass_decAt G (B:=marks D) (v:=y) (by simp [marks,hy])
  rw [marks_count] at m
  have win := (piRooted_spec G h y (mass G D)).1 (addBoard C A) (by
    have := cash y hy; rw [mass_add]; unfold A; omega)
  obtain ⟨B,R,s,_,n,_⟩ := hold_of_stack (k:=0) (F:=fun _ => true)
    (fun i => (a i).1) (fun i j => empty i ((a i).2 j))
    (empty y hy) (by simp [A,decAt,marks,hy]) (by simp) win
    (by simp [part,other,mass,total_const])
    (by have := site_room G D y; unfold A; omega)
  rw [←n,Nat.add_zero]
  apply mass_mono; intro i
  have := s i; simp only [pairs,addBoard,scale] at *; omega

theorem conflict_of_loss (h : Connected G)
    (pos : 0 < mass G D) (cash : Priced h C D)
    (empty : ∀ i, 0 < D i → C i = 0) (bad : ¬ CoversDist G C D) :
    Conflict G C D := by
  have full := stack_pairs h pos cash empty
  obtain ⟨c,s⟩ := failure_cut (G:=G) (A:=pairs C) (E:=D)
    (fun q => bad (coversDist_mono G (available C) q))
  have eq := side_mass G c (pairs C)
  obtain ⟨y,hy,e⟩ := missed (G:=G) (D:=D) (F:=c.b) (by omega)
  by_cases two : ∃ z, y ≠ z ∧ 0 < D z ∧ c.b z = false
  · obtain ⟨z,ne,hz,j⟩ := two
    exact ⟨c,y,z,ne,hy,hz,e,j,by omega⟩
  have rest : mass G D ≤ part G c.b D + D y := by
    have b : part G (other c.b) D ≤ mass G (single y (D y)) := by
      apply mass_mono; intro i
      by_cases l : i=y
      · subst i; simp [single,other,e]
      cases q : c.b i
      · have z := Nat.eq_zero_of_not_pos (show ¬0 < D i from fun u =>
          two ⟨i,Ne.symm l,u,q⟩)
        simp [z]
      simp [other,q]
    rw [mass_single] at b
    have := part_balance G c.b D; omega
  have few : part G (other (far G y)) (pairs C) ≤ part G (outside G c) (pairs C) := by
    apply mass_mono; intro i
    cases q : c.a i
    · simp [outside,q]; split <;> omega
    have v := not_near q e
    simp [other,far,v]
  exact hold_conflict hy bad (hold_site h hy empty (cash y hy)
    (fun _ => far_false) (by omega))

theorem no_single_failure (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (bad : ¬ CoversDist G C D) : spread D := by
  obtain ⟨x,u⟩ := positive_site pos
  apply Classical.byContradiction; intro no
  have e := one_site x u no
  have m : supportSize G D = 1 := by
    have a : marks D = single x 1 := by
      funext i; have b := congrFun e i
      by_cases g : i=x
      · subst i; simp [u,marks,single]
      simp [single,g] at b; simp [marks,b,single,g]
    rw [←marks_count,a,mass_single]
  have q := cash x u
  have n : mass G D = D x := by simpa only [mass_single] using congrArg (mass G) e
  rw [n] at q
  apply bad
  have w := delivers_iff_coversDist_single.mp ((piRooted_spec G h x (D x)).1 C (by omega))
  exact e.symm ▸ w

/-- A cancellation keeps the local price condition at every site that
    still has demand. Only original surplus sites can carry residual stock. -/
theorem disjoint_reduction (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (bad : ¬ CoversDist G C D) :
    Priced h (minus C D) (minus D C) ∧ 0 < mass G (minus D C) ∧
    (∀ i, 0 < minus D C i → minus C D i = 0) ∧
    ¬ CoversDist G (minus C D) (minus D C) := by
  induction n : mass G D using Nat.strongRecOn generalizing C D with
  | ind n ih =>
    by_cases joint : ∃ v, 0 < C v ∧ 0 < D v
    · obtain ⟨v,hv,dv⟩ := joint
      have ord := two_vertices G (no_single_failure h pos cash bad)
      have fail : ¬ CoversDist G (decAt C v) (decAt D v) :=
        fun j => bad (coversDist_of_decAt G hv dv j)
      have u : 0 < mass G (decAt D v) := Nat.pos_of_ne_zero
        (fun j => fail (noDemand G _ j))
      have sub : leBoard (decAt D v) D := by
        intro i; by_cases q : i=v <;> simp [decAt,q]
      have m := mass_decAt G dv
      have g := mass_decAt G hv
      have q := supportSize_decAt_ge G D v
      have b : Priced h (decAt C v) (decAt D v) := by
        intro i r
        have j := piRooted_add_two_gap G h ord i _ u
        rw [m] at j
        have := cash i (Nat.lt_of_lt_of_le r (sub i))
        omega
      have w := ih _ (by omega) u b fail rfl
      rw [show minus (decAt C v) (decAt D v) = minus C D by
        funext i; by_cases a : i=v <;> simp [minus,decAt,a] <;> omega,
        show minus (decAt D v) (decAt C v) = minus D C by
        funext i; by_cases a : i=v <;> simp [minus,decAt,a] <;> omega] at w
      exact w
    have empty (i : V) (p : 0 < D i) := Nat.eq_zero_of_not_pos
      (show ¬ 0 < C i from fun j => joint ⟨i,j,p⟩)
    have dis (i : V) : C i = 0 ∨ D i = 0 := by
      by_cases a : 0 < D i
      · exact .inl (empty i a)
      exact .inr (Nat.eq_zero_of_not_pos a)
    rw [show minus C D = C by funext i; have := dis i; unfold minus; omega,
        show minus D C = D by funext i; have := dis i; unfold minus; omega]
    exact ⟨cash,pos,empty,bad⟩

theorem residual_gap (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (bad : ¬ CoversDist G C D) :
    Conflict G (minus C D) (minus D C) := by
  obtain ⟨a,b,c,d⟩ := disjoint_reduction h pos cash bad
  exact conflict_of_loss h b a c d

end Prepub.Reserve
