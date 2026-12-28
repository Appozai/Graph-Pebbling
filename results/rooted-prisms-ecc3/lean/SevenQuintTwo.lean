import SevenQuintPlay

/-! # Cuts with two hub exits

    `Quint.cut12`: a region with exits `h₁, h₂` that holds a pair of each of the two full groups gives two wins.
    `Quint.swap`: the full groups exchanged. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

namespace Quint
variable {E : Board V} (Q : Quint G r E)

/-- Exchange the two full groups. -/
def swap : Quint G r E where
  up := Q.up; conn := Q.conn
  d₁ := Q.d₂; d₂ := Q.d₁; d₃ := Q.d₃; h₁ := Q.h₂; h₂ := Q.h₁; h₃ := Q.h₃
  a₁ := Q.a₂; b₁ := Q.b₂; a₂ := Q.a₁; b₂ := Q.b₁; e := Q.e
  d₁r := Q.d₂r; d₂r := Q.d₁r; d₃r := Q.d₃r; d₁₂ := Q.d₁₂.symm; d₁₃ := Q.d₂₃; d₂₃ := Q.d₁₃
  Er := Q.Er; Ed₁ := Q.Ed₂; Ed₂ := Q.Ed₁; Ed₃ := Q.Ed₃
  odd := fun v a b c d => Q.odd v a c b d
  Eh₁ := Q.Eh₂; Eh₂ := Q.Eh₁; Eh₃ := Q.Eh₃; h₁₂ := Q.h₁₂.symm; h₁₃ := Q.h₂₃; h₂₃ := Q.h₁₃
  hd₁ := Q.hd₂; hd₂ := Q.hd₁; hd₃ := Q.hd₃
  a₁h₁ := Q.a₂h₂; b₁h₁ := Q.b₂h₂; a₂h₂ := Q.a₁h₁; b₂h₂ := Q.b₁h₁; eh₃ := Q.eh₃
  pairs_le := fun v => by have := Q.pairs_le v; omega
  unit_nr := Q.unit_nr; h₁_nr := Q.h₂_nr; h₂_nr := Q.h₁_nr; h₃_nr := Q.h₃_nr
  h₁_nd := Q.h₂_nd; h₂_nd := Q.h₁_nd; h₃_nd := Q.h₃_nd.symm

/-- A region whose exits are odd sites consists of odd sites. -/
theorem region_O {R : V → Prop} (Rr : ¬ R r) (Rd : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃) {v : V} (h : R v) : Q.O v :=
  ⟨fun e => Rr (e ▸ h), fun e => Rd.1 (e ▸ h), fun e => Rd.2.1 (e ▸ h), fun e => Rd.2.2 (e ▸ h)⟩

/-- The lane leaves by `h₁`: one pair of group one takes it, the other crosses `R` to `h₂`. -/
theorem lane12 {R S : V → Prop} {x y t : V} (Rr : ¬ R r) (Rd : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃) (Rh₁ : ¬ R Q.h₁) (Rh₂ : ¬ R Q.h₂)
    (hxy : (x = Q.a₁ ∧ y = Q.b₁) ∨ (x = Q.b₁ ∧ y = Q.a₁)) (j : Join G R x t) (th : G.adj t Q.h₂)
    (lane : Way G S r Q.h₁) (hS : ∀ v, S v → Q.O v ∧ ¬ R v ∧ v ≠ Q.h₁ ∧ v ≠ Q.h₂) : Delivers G E r 2 := by
  have yh : G.adj y Q.h₁ := by rcases hxy with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e; exact Q.b₁h₁; exact Q.a₁h₁
  have w1 : Way G (fun v => S v ∨ v = Q.h₁) r y := .step yh (.inr rfl) (lane.mono fun _ => .inl)
  have A := way_send w1 (by rintro (s | e); exact (hS r s).1.1 rfl; exact Q.Oh₁.1 e.symm)
  have B := hub_three Q.a₂h₂ Q.b₂h₂ Q.hd₂ Q.d₂r Rh₂ (join_send j th Rh₂)
  refine Q.play A B ?_ ?_ ?_ fun v => ?_
  · rintro v (s | e)
    · exact (hS v s).1
    · exact e ▸ Q.Oh₁
  · rintro v (s | e)
    · exact Q.region_O Rr Rd s
    · exact e ▸ Q.Oh₂
  · rintro v (s | e) (s' | e')
    · exact (hS v s).2.1 s'
    · exact (hS v s).2.2.2 e'
    · exact Rh₁ (e ▸ s')
    · exact Q.h₁₂ (e.symm.trans e')
  · rcases hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 <;> subst e2 <;> simp only [u, addBoard] <;> omega

/-- **Two exits `h₁, h₂`.** -/
theorem cut12 {R : V → Prop} {x₁ x₂ : V} (Rr : ¬ R r) (Rd : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃) (Rh₁ : ¬ R Q.h₁) (Rh₂ : ¬ R Q.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = Q.h₁ ∨ b = Q.h₂) (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁) (g₂ : x₂ = Q.a₂ ∨ x₂ = Q.b₂)
    (hx₁ : R x₁) (hx₂ : R x₂) : Delivers G E r 2 := by
  obtain ⟨z, hz, S, lane, hS, _⟩ := Q.gate hx₁ Rr Rd Rh₁ Rh₂ Q.Oh₁ Q.Oh₂ ex
  rcases hz with e | e <;> subst e
  · obtain ⟨t, j, th⟩ := cut_two_reach Q.conn hx₁ Rr Q.Oh₁.1 (fun a b h k l => (ex a b h k l).symm)
    rcases g₁ with e | e
    · exact Q.lane12 Rr Rd Rh₁ Rh₂ (.inl ⟨e, rfl⟩) j th lane hS
    · exact Q.lane12 Rr Rd Rh₁ Rh₂ (.inr ⟨e, rfl⟩) j th lane hS
  · obtain ⟨t, j, th⟩ := cut_two_reach Q.conn hx₂ Rr Q.Oh₂.1 ex
    have hS' : ∀ v, S v → Q.swap.O v ∧ ¬ R v ∧ v ≠ Q.swap.h₁ ∧ v ≠ Q.swap.h₂ := fun v s =>
      ⟨⟨(hS v s).1.1, (hS v s).1.2.2.1, (hS v s).1.2.1, (hS v s).1.2.2.2⟩, (hS v s).2.1, (hS v s).2.2.2, (hS v s).2.2.1⟩
    rcases g₂ with e | e
    · exact Q.swap.lane12 Rr ⟨Rd.2.1, Rd.1, Rd.2.2⟩ Rh₂ Rh₁ (.inl ⟨e, rfl⟩) j th lane hS'
    · exact Q.swap.lane12 Rr ⟨Rd.2.1, Rd.1, Rd.2.2⟩ Rh₂ Rh₁ (.inr ⟨e, rfl⟩) j th lane hS'

end Quint
end Seven
#print axioms Seven.Quint.cut12
