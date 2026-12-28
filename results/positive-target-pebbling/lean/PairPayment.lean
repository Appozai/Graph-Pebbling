import TargetFirst

open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand Prepub.Table
variable {V : Type} {G : Graph V} [DecidableEq V] {x y : V}
  {A B C D : Board V} {t n b : Nat}

/-- A designated pair at a site off the target can be spent before the
    other moves, or discarded. The new board still pays the entire stack. -/
theorem first_pair (ne : x ≠ y)
    (win : Delivers G (addBoard B (single x 2)) y t) :
    Delivers G B y t ∨
    ∃ v, G.adj x v ∧ Delivers G (addBoard B (single v 1)) y t := by
  obtain ⟨E,r,z⟩ := delivers_iff_coversDist_single.mp win
  obtain ⟨F,l,p⟩ := record r
  by_cases a : ∃ v, 0 < F x v
  · obtain ⟨v,h⟩ := a
    have s := arc_sub (show 1 ≤ F x v from h)
    refine .inr ⟨v,l _ _ h,delivers_iff_coversDist_single.mpr
      (execute (legal_cut l (arc x v 1)) ?_)⟩
    intro i
    have j := inp_cut G s i
    have k := out_cut G s i
    rw [inp_arc] at j
    rw [out_arc] at k
    have := p i
    have d := z i
    by_cases e : i=x <;> simp only [single,addBoard,e,↓reduceIte] at * <;> omega
  left
  apply delivers_iff_coversDist_single.mpr
  apply execute l
  intro i
  by_cases e : i=x
  · subst i
    have w : out G F x = 0 := total_zero_of_all_zero fun v _ =>
      Nat.eq_zero_of_not_pos fun q => a ⟨v,q⟩
    simp [w,single,ne]
  have := p i
  have d := z i
  simp only [addBoard,single,e,↓reduceIte] at this
  exact Nat.le_trans (Nat.add_le_add_left d _) (by simpa [addBoard,single,e] using p i)

/-- A bound on the amount of a marked subboard needed for a single
    delivery multiplies by the number of outputs. -/
theorem count_marks (win : Delivers G (addBoard B A) y t)
    (hard : ∀ W, leBoard W A → Solves G (addBoard B W) y → b ≤ mass G W) :
    t*b ≤ mass G A := by
  induction t generalizing A with
  | zero => simp
  | succ t ih =>
    obtain ⟨L,R,s,l,r⟩ := (delivers_split G _ y 1 t).mp (by rw [Nat.add_comm]; exact win)
    let W := minus L B
    have sub : leBoard W A := by
      intro i; have := s i; simp only [W,minus,addBoard] at *; omega
    have cost := hard W sub (solves_mono G (by intro i; unfold addBoard W minus; omega) l)
    have rem : leBoard R (addBoard B (minus A W)) := by
      intro i; have := s i; simp only [W,minus,addBoard] at *; omega
    have rest := ih (delivers_mono G rem r)
      (fun U m => hard U (fun i => Nat.le_trans (m i) (Nat.sub_le ..)))
    have := minus_mass G sub
    rw [Nat.succ_mul]; omega

/-- Track previously spent arrivals and unopened pairs together. -/
theorem count_pairs (ne : x ≠ y)
    (win : Delivers G (addBoard (addBoard B A) (single x (2*n))) y t)
    (hard : ∀ W, leBoard W A → ∀ k, Solves G
      (addBoard (addBoard B W) (single x (2*k))) y → b ≤ mass G W + k) :
    t*b ≤ mass G A + n := by
  induction n generalizing A with
  | zero =>
    rw [show addBoard (addBoard B A) (single x (2*0)) = addBoard B A by
      funext i; simp [addBoard,single]] at win
    apply count_marks win
    intro W p v
    simpa using hard W p 0 (by
      rw [show addBoard (addBoard B W) (single x (2*0)) = addBoard B W by
        funext i; simp [addBoard,single]]; exact v)
  | succ n ih =>
    rw [show addBoard (addBoard B A) (single x (2*n.succ)) =
      addBoard (addBoard (addBoard B A) (single x (2*n))) (single x 2) by
      funext i; by_cases e : i=x <;> simp [addBoard,single,e,Nat.mul_succ,Nat.add_assoc]] at win
    rcases first_pair ne win with g|⟨v,e,g⟩
    · have := ih g hard; omega
    rw [show addBoard (addBoard (addBoard B A) (single x (2*n))) (single v 1) =
      addBoard (addBoard B (addBoard A (single v 1))) (single x (2*n)) by
      funext i; unfold addBoard; omega] at g
    suffices z : t*b ≤ mass G (addBoard A (single v 1)) + n by
      rw [mass_add,mass_single] at z; omega
    apply ih g
    intro W s k l
    by_cases sub : leBoard W A
    · exact hard _ sub _ l
    have hv : 1 ≤ W v := by
      apply Nat.le_of_not_gt
      intro bad; apply sub; intro i
      by_cases a : i=v
      · subst i; omega
      simpa [addBoard,single,a] using s i
    obtain ⟨U,d,_,m⟩ := take_pile G hv
    have u : leBoard U A := by
      intro i; have := s i; rw [d] at this; unfold addBoard at this; omega
    have z := hard U u (k+1) (by
      let R := addBoard (addBoard B U) (single x (2*k))
      have r := reach_add_left G R (reach_edge_push G e 1)
      rw [show addBoard R (single x (2*1)) =
        addBoard (addBoard B U) (single x (2*(k+1))) by
        funext i; by_cases q : i=x <;> simp [R,addBoard,single,q,Nat.mul_succ,Nat.add_assoc],
        show addBoard R (single v 1) =
        addBoard (addBoard B W) (single x (2*k)) by
        rw [d]; funext i; unfold R addBoard; omega] at r
      obtain ⟨F,p,a⟩ := l
      exact ⟨_,reach_trans r p,a⟩)
    omega

end Prepub.Payment
