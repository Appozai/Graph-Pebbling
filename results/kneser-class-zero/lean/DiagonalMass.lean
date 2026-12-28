import DiagonalTrace
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

variable {D E : Board V}

theorem ones (G : Graph V) (a : ∀ x, D x ≤ 1) : mass G D ≤ G.order := by
  have t := mass_mono G (show leBoard D (fun _ => 1) from a)
  simpa [mass,total_const,Graph.order] using t

theorem fill (a : ∀ x, D x ≤ 1) (z : D x=0) :
    ∀ v, addBoard D (single x 1) v ≤ 1 := by
  intro v; by_cases e : v=x
  · subst v; simp [addBoard,single,z]
  simpa [addBoard,single,e] using a v

theorem saturate (a : ∀ x, D x ≤ 1) (b : G.order ≤ mass G D) : ∀ v, 1 ≤ D v := by
  intro v; apply Nat.le_of_not_gt; intro lt
  have t := ones G (fill a (show D v=0 by omega))
  rw [mass_add,mass_single] at t; omega

theorem extract (a : 2 ≤ D x) : ∃ E, D=addBoard (single x 2) E := by
  refine ⟨fun v => D v-single x 2 v,?_⟩
  funext v
  by_cases e : v=x
  · subst v; simp [addBoard,single];omega
  simp [addBoard,single,e]

theorem sheet_add (i : W) (D E : Board V) :
    sheet i (addBoard D E) = addBoard (sheet i D) (sheet i E) := by
  funext v; simp only [sheet,addBoard];split <;> rfl

theorem sheet_single (i : W) (x : V) (k : Nat) :
    sheet i (single x k) = single (x,i) k := by
  funext v; obtain ⟨y,j⟩ := v
  by_cases a : j=i <;> simp [sheet,single,a]

theorem single_out (a : ∀ x, 1 ≤ D x) : Pool G H r s i 1 (sheet i D) := by
  refine .one ⟨r,fun _ => .inl rfl,fun z _ => ?_⟩
  exact ⟨_,.refl _,by simpa [sheet] using a z⟩

theorem thin (a : ∀ x, D x ≤ 1) :
    ∃ k, Pool G H r s i k (sheet i D) ∧ mass G D + 1 ≤ G.order + k := by
  by_cases e : G.order ≤ mass G D
  · exact ⟨1,single_out (saturate a e),by have := ones G a; omega⟩
  exact ⟨0,.zero _,by omega⟩

theorem distant (e : ¬Near H i s) (D : Board V) :
    ∃ k, Pool G H r s i k (sheet i D) ∧ mass G D + 1 ≤ G.order + k := by
  induction n : mass G D using Nat.strongRecOn generalizing D with
  | ind n ih =>
    by_cases b : ∃ x, 2 ≤ D x
    · obtain ⟨x,p⟩ := b
      obtain ⟨E,a⟩ := extract p
      have m := congrArg (mass G) a; rw [mass_add,mass_single] at m
      obtain ⟨k,t,q⟩ := ih (mass G E) (by omega) E rfl
      have u : Ticket G H r s i (single (x,i) 2) := by
        intro j w
        exact ⟨x,fun eq => False.elim (e (eq ▸ w)),raw w x⟩
      rw [a,sheet_add,sheet_single]
      exact ⟨k+2,.push (fun d => e (.inl d)) u t,by omega⟩
    have z := thin (G:=G) (H:=H) (r:=r) (s:=s) (i:=i) (D:=D)
      (fun x => Nat.le_of_not_gt fun p => b ⟨x,p⟩)
    rw [←n]; exact z

theorem near_one {z : V} (a : ∀ v, D v ≤ 1) (b : D z=0) (e : Near G x z) :
    ∃ k, Pool G H r s i k (sheet i (addBoard (single x 2) D)) ∧
      mass G (addBoard (single x 2) D) ≤ G.order + k := by
  rw [mass_add,mass_single]
  have f := fill a b
  have t := ones G f
  rw [mass_add,mass_single] at t
  by_cases h : mass G D + 2 ≤ G.order
  · exact ⟨0,.zero _,by omega⟩
  have full := saturate (G:=G) f (by rw [mass_add,mass_single];omega)
  refine ⟨1,.one ⟨r,fun _ => .inl rfl,?_⟩,by omega⟩
  intro v _
  rw [sheet_add,sheet_single]
  by_cases q : v=z
  · subst v
    exact solves_mono _ (fun u => Nat.le_add_right _ (sheet i D u)) (raw (.inl rfl) x z e)
  have c := full v
  simp [addBoard,single,q] at c
  exact ⟨_,.refl _,Nat.le_trans (show 1 ≤ sheet i D (v,i) by simpa [sheet] using c)
    (Nat.le_add_left ..)⟩

end Prepub.Diagonal
