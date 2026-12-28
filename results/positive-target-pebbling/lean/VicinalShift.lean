import VicinalChain
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

variable [DecidableEq V]

theorem drop_unit (win : Delivers G (addBoard C (single x 1)) y (t+1)) :
    Delivers G C y t := by
  induction t generalizing C with
  | zero => exact ⟨_,.refl _,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨L,R,s,l,r⟩ := (delivers_split G _ y 1 (t+1)).mp
      (by rw [Nat.add_comm]; exact win)
    by_cases a : leBoard L C
    · have sub : leBoard R (addBoard (minus C L) (single x 1)) := by
        intro i; have := s i; simp only [minus,addBoard] at *; omega
      have d := ih (delivers_mono G sub r)
      rw [Nat.add_comm]; apply (delivers_split G _ y 1 t).mpr
      exact ⟨L,minus C L,by intro i; have := a i; simp only [minus,addBoard]; omega,l,d⟩
    have p : C x < L x := by
      apply Nat.lt_of_not_ge; intro small
      apply a; intro i
      by_cases e:i=x
      · subst i; exact small
      have := s i; simp [addBoard,single,e] at this; omega
    apply delivers_mono _ _ r
    intro i; have := s i
    by_cases e:i=x <;> simp [e,addBoard,single] at * <;> omega

theorem drop_pair (ne : x ≠ y)
    (win : Delivers G (addBoard C (single x 2)) y (t+1)) :
    Delivers G C y t := by
  rcases first_pair ne win with ⟨F,r,p⟩|⟨_,_,a⟩
  · exact ⟨_,r,by omega⟩
  exact drop_unit a

/-- Choose a largest failing stack with the largest possible stock
    at a specified nontarget. Every neighbor elsewhere is thin. -/
theorem normalize (h : Connected G) (pos : 0 < t) (ne : z ≠ y) :
    ∃ C, mass G C + 1 = piRooted G h y t ∧ ¬ Delivers G C y t ∧
      C y = 0 ∧ ∀ x, x ≠ z → G.adj x y → C x ≤ 1 := by
  have p : 0 < piRooted G h y t := by
    have q := GraphPebbling.PaperD.piRooted_ge_order G h y
    have a : piRooted G h y 1 ≤ piRooted G h y t := by
      apply piRooted_le_of_upper
      intro A m; obtain ⟨F,w,g⟩ := (piRooted_spec G h y _).1 A m
      exact ⟨F,w,by omega⟩
    have l : 0 < G.order := List.length_pos_of_mem (G.complete y)
    omega
  obtain ⟨B,m,f⟩ := (piRooted_spec G h y t).2 p
  let P (n : Nat) := ∃ C, mass G C + 1 = piRooted G h y t ∧
    ¬ Delivers G C y t ∧ mass G C - C z = n
  obtain ⟨n,⟨C,mc,bad,w⟩,least⟩ := nat_least P ⟨_,B,by omega,f,rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  change mass G C + 1 = piRooted G h y (k+1) at mc
  refine ⟨C,mc,bad,?_,?_⟩
  · apply Nat.eq_zero_of_not_pos; intro u
    obtain ⟨U,e,_,a⟩ := take_pile G (B:=C) (x:=y) (a:=1) u
    have d := (piRooted_spec G h y (k+1)).1 (addBoard U (single z 2))
      (by rw [mass_add,mass_single]; omega)
    apply bad; rw [e]
    apply (delivers_split G _ y k 1).mpr
    exact ⟨_,_,leBoard_refl _,drop_pair ne d,_,.refl _,by simp [single]⟩
  intro x xz edge
  apply Nat.le_of_not_gt; intro u
  obtain ⟨U,e,_,a⟩ := take_pile G (B:=C) (x:=x) (a:=2) u
  let T := addBoard U (single z 2)
  have b : mass G T = mass G C := by unfold T; rw [mass_add,mass_single]; omega
  have zz : T z = C z + 2 := by simp [T,e,addBoard,single,Ne.symm xz]
  have zt : T z ≤ mass G T := le_total_of_mem (G.complete z)
  apply least (mass G T - T z) (by omega)
  refine ⟨T,by rw [b]; exact mc,?_,rfl⟩
  intro d; apply bad; rw [e]
  apply (delivers_split G _ y k 1).mpr
  exact ⟨_,_,leBoard_refl _,drop_pair ne d,delivers_iff_coversDist_single.mpr (one_pair (.inr edge))⟩

end Prepub.Vicinal
