import SevenQuintAim

/-! # Two pockets: three situations are left

    `Quint.one_gate`: a `Quint` wins twice, or
    * all five units lie in a set of odd sites with doors as its only exits (`NoWay`), or
    * `e` lies alone in such a set (`Alone`), or
    * one odd site `w` is the exit of both pockets. -/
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

/-- A set of odd sites whose only exits are the doors. -/
structure Shut (K : V → Prop) : Prop where
  sub : ∀ v, K v → Q.O v
  ex : ∀ a b, K a → G.adj a b → K b ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃

/-- All five units are cut off from `r` by the doors. -/
def NoWay : Prop := ∃ K, Q.Shut K ∧ K Q.a₁ ∧ K Q.b₁ ∧ K Q.a₂ ∧ K Q.b₂ ∧ K Q.e

/-- `e` is cut off from the other units by the doors. -/
def Alone : Prop := ∃ K, Q.Shut K ∧ K Q.e ∧ ¬ K Q.a₁ ∧ ¬ K Q.b₁ ∧ ¬ K Q.a₂ ∧ ¬ K Q.b₂

theorem notdoor {v : V} (o : Q.O v) : ¬ (v = Q.d₁ ∨ v = Q.d₂ ∨ v = Q.d₃) := fun h =>
  h.elim o.2.1 fun h => h.elim o.2.2.1 o.2.2.2

theorem cross_pocket {W W' : V → Prop} {y y' : V} (P : Q.Pocket W y) (P' : Q.swap.Pocket W' y') (h : W' y) (h' : ¬ W y') :
    Delivers G E r 2 := by
  have oW' : ∀ v, W' v → Q.O v := fun v k => Q.swap_O.1 (P'.sub v k)
  have ex' : ∀ a b, W' a → G.adj a b → W' b ∨ b = y' ∨ (b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃) := fun a b k l => by
    rcases P'.ex a b k l with e | e | e | e | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr (.inl e)))
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (.inr e)))
  have back : ∀ a b, W a → ¬ W' a → G.adj a b → W' b → False := fun a b wa na ab wb => by
    rcases ex' b a wb (G.symm ab) with e | e | e
    · exact na e
    · exact h' (e ▸ wa)
    · exact Q.notdoor (P.sub a wa) e
  have off : ∀ x, W x → G.adj x Q.h₂ → ¬ W' x := fun x wx xh wx' => by
    have n2 : ¬ W' Q.h₂ := P'.h₁'
    have e' : Q.h₂ = y' := ((ex' x _ wx' xh).resolve_left n2).resolve_right (Q.notdoor Q.Oh₂)
    rcases P.ex x _ wx xh with e | e | e
    · exact h' (e' ▸ e)
    · exact n2 (e ▸ h)
    · exact Q.notdoor Q.Oh₂ e
  refine Q.split_win (K := fun v => W v ∧ ¬ W' v) (x := Q.a₂) (y := Q.b₂) (z := Q.a₁) (w := Q.b₁) (fun v k => P.sub v k.1) (fun a b k ab ob => ?_)
    ⟨P.a₂', off _ P.a₂' Q.a₂h₂⟩ ⟨P.b₂', off _ P.b₂' Q.b₂h₂⟩ ⟨oW' _ P'.a₂', fun k => k.2 P'.a₂'⟩ ⟨oW' _ P'.b₂', fun k => k.2 P'.b₂'⟩
    fun v => by simp only [u, addBoard]; omega
  have nb : ¬ W' b := back a b k.1 k.2 ab
  rcases P.ex a b k.1 ab with e | e | e
  · exact ⟨e, nb⟩
  · exact absurd (e ▸ h) nb
  · exact absurd e (Q.notdoor ob)

/-- **Three situations.** -/
theorem one_gate : Delivers G E r 2 ∨ Q.NoWay ∨ Q.Alone ∨ ∃ W W' w, Q.Pocket W w ∧ Q.swap.Pocket W' w := by
  classical
  rcases Q.pocket_cut with d | ⟨W, y, P⟩
  · exact .inl d
  rcases Q.swap.pocket_cut with d | ⟨W', y', P'⟩
  · exact .inl d
  have oW' : ∀ v, W' v → Q.O v := fun v k => Q.swap_O.1 (P'.sub v k)
  have ex' : ∀ a b, W' a → G.adj a b → W' b ∨ b = y' ∨ (b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃) := fun a b k l => by
    rcases P'.ex a b k l with e | e | e | e | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr (.inl e)))
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (.inr e)))
  by_cases h : W' y
  · by_cases h' : W y'
    · refine .inr (.inl ⟨fun v => W v ∨ W' v, ⟨fun v k => k.elim (P.sub v) (oW' v), ?_⟩, .inr P'.a₂', .inr P'.b₂', .inl P.a₂', .inl P.b₂', .inl P.e'⟩)
      rintro a b (k | k) ab
      · rcases P.ex a b k ab with e | e | e
        · exact .inl (.inl e)
        · exact .inl (.inr (e ▸ h))
        · exact .inr e
      · rcases ex' a b k ab with e | e | e
        · exact .inl (.inr e)
        · exact .inl (.inl (e ▸ h'))
        · exact .inr e
    · exact .inl (Q.cross_pocket P P' h h')
  · by_cases h' : W y'
    · refine .inl (Q.swap.cross_pocket (W := W') (W' := W) P' ?_ h' h)
      exact ⟨fun v k => Q.swap.swap_O.2 (Q.swap_O.2 (P.sub v k)), P.h₁', P.a₂', P.b₂', P.e', ⟨Q.swap.swap_O.2 (Q.swap_O.2 P.y'.1), P.y'.2⟩, P.touch, P.ex⟩
    · by_cases e : y = y'
      · subst e; exact .inr (.inr (.inr ⟨W, W', y, P, P'⟩))
      · have n2 : ¬ W' Q.h₂ := P'.h₁'
        have n1 : ¬ W Q.h₁ := P.h₁'
        have off2 : ∀ x, G.adj x Q.h₂ → ¬ (W x ∧ W' x) := fun x xh k => by
          have e' : Q.h₂ = y' := ((ex' x _ k.2 xh).resolve_left n2).resolve_right (Q.notdoor Q.Oh₂)
          rcases P.ex x _ k.1 xh with q | q | q
          · exact h' (e' ▸ q)
          · exact e (q.symm.trans e')
          · exact Q.notdoor Q.Oh₂ q
        have off1 : ∀ x, G.adj x Q.h₁ → ¬ (W x ∧ W' x) := fun x xh k => by
          have e' : Q.h₁ = y := ((P.ex x _ k.1 xh).resolve_left n1).resolve_right (Q.notdoor Q.Oh₁)
          rcases ex' x _ k.2 xh with q | q | q
          · exact h (e' ▸ q)
          · exact e (e'.symm.trans q)
          · exact Q.notdoor Q.Oh₁ q
        refine .inr (.inr (.inl ⟨fun v => W v ∧ W' v, ⟨fun v k => P.sub v k.1, fun a b k ab => ?_⟩, ⟨P.e', P'.e'⟩, off1 _ Q.a₁h₁, off1 _ Q.b₁h₁, off2 _ Q.a₂h₂, off2 _ Q.b₂h₂⟩))
        rcases P.ex a b k.1 ab with q | q | q
        · rcases ex' a b k.2 ab with q' | q' | q'
          · exact .inl ⟨q, q'⟩
          · exact absurd (q' ▸ q) h'
          · exact .inr q'
        · rcases ex' a b k.2 ab with q' | q' | q'
          · exact absurd (q ▸ q') h
          · exact absurd (q.symm.trans q') e
          · exact .inr q'
        · exact .inr q

end Quint
end Seven
#print axioms Seven.Quint.one_gate
