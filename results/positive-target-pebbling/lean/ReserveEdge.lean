import ReserveBest
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {P R : Board V}

theorem take_edge (empty : ∀ i, 0 < E i → P i = 0)
    (win : CoversDist G (scale 2 P) E) (eq : mass G P = mass G E) (p : 0 < E z) :
    ∃ x Q, P = addBoard Q (single x 1) ∧ Near G x z ∧ leBoard Q P ∧ mass G Q = mass G (decAt E z) ∧
      CoversDist G (scale 2 Q) (decAt E z) := by
  have h := (coversDist_split G (scale 2 P) (decAt E z) (single z 1)).mp (by
    rw [restore p]; exact win)
  obtain ⟨B,L,sub,b,l⟩ := h
  have q := min_payment (by
    have v := sub z; simp [scale,addBoard,empty z p] at v; omega)
      (delivers_iff_coversDist_single.mpr l)
  have w := min_total (by
    intro i u
    have t : 0 < E i := by by_cases g:i=z <;> simp [decAt,g] at * <;> omega
    have := sub i; simp [scale,addBoard,empty i t] at this; omega) b
  have a := mass_mono G sub
  rw [mass_add,scale_mass] at a
  have := mass_decAt G (show 1 ≤ E z from p)
  obtain ⟨x,e⟩ := q.2 (by omega)
  rw [e] at sub
  have px : 1 ≤ P x := by
    have := sub x; simp [addBoard,scale,single] at this; omega
  have edge : Near G x z := by
    by_cases f : x=z
    · exact .inl f
    rw [e,show scale 2 (single x 1) = single x 2 by
      funext i; by_cases g : i=x <;> simp [scale,single,g]] at l
    let Z : Board V := fun _ => 0
    have t : Delivers G (addBoard Z (single x 2)) z 1 := by
      rw [show addBoard Z (single x 2) = single x 2 by funext i; simp [Z,addBoard]]
      exact delivers_iff_coversDist_single.mpr l
    rcases first_pair f t with b|⟨v,g,b⟩
    · obtain ⟨i,m⟩ := pair_start (C:=Z) (y:=z) rfl b
      exact False.elim (by simp [Z] at m)
    by_cases j : z=v
    · exact .inr (j.symm ▸ g)
    obtain ⟨i,m⟩ := pair_start (by simp [Z,addBoard,single,j]) b
    by_cases h : i=v <;> simp [Z,addBoard,single,h] at m
  refine ⟨x,decAt P x,(restore px).symm,edge,by intro i; by_cases d:i=x <;> simp [decAt,d],
    by have := mass_decAt G px; omega,coversDist_mono G ?_ b⟩
  intro i; have := sub i
  by_cases d:i=x <;> simp [decAt,addBoard,scale,single,d] at * <;> omega

end Prepub.Reserve
