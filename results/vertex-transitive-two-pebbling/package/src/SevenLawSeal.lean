import SevenLawFrame

/-! # Closed and sealed sets -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

open Classical in
/-- `C` on the set `Q`, nothing elsewhere. -/
noncomputable def cut (C : Board V) (Q : V → Prop) : Board V := fun v => if Q v then C v else 0

theorem cut_on {C : Board V} {Q : V → Prop} {v : V} (h : Q v) : cut C Q v = C v := if_pos h
theorem cut_off {C : Board V} {Q : V → Prop} {v : V} (h : ¬ Q v) : cut C Q v = 0 := if_neg h

/-- No play from `C` on `Q` puts a pebble outside `Q`. -/
def Sealed (G : Graph V) (C : Board V) (Q : V → Prop) : Prop :=
  ∀ E, Reach G (cut C Q) E → ∀ v, ¬ Q v → E v = 0

theorem sealed_union {C : Board V} {Q N : V → Prop} (dis : ∀ v, Q v → ¬ N v) (q : Sealed G C Q)
    (n : Sealed G C N) : Sealed G C (fun v => Q v ∨ N v) := by
  have key : ∀ E, Reach G (cut C fun v => Q v ∨ N v) E →
      ∃ A B, Reach G (cut C Q) A ∧ Reach G (cut C N) B ∧ E = addBoard A B := by
    intro E w
    induction w with
    | refl =>
      refine ⟨_,_,.refl _,.refl _,?_⟩
      funext v
      by_cases a : Q v
      · simp [addBoard,cut,a,dis v a]
      · by_cases b : N v <;> simp [addBoard,cut,a,b]
    | tail _ st ih =>
      obtain ⟨A,B,wA,wB,e⟩ := ih
      obtain ⟨u,v,a,two,h1,h2,h3⟩ := st
      subst e
      have uv : u ≠ v := fun h => G.irrefl _ (h ▸ a)
      simp only [addBoard] at two h1 h2 h3
      by_cases hu : Q u
      · have z := n B wB u (dis u hu)
        refine ⟨_,B,.tail wA (hop_step a (v := u) (w := v) (by omega)),wB,?_⟩
        funext x
        simp only [addBoard,hop]
        by_cases x1 : x = u
        · subst x1; simp; omega
        · by_cases x2 : x = v
          · subst x2; simp [x1]; omega
          · have := h3 x x1 x2; simp [x1,x2]; omega
      · have z := q A wA u hu
        refine ⟨A,_,wA,.tail wB (hop_step a (v := u) (w := v) (by omega)),?_⟩
        funext x
        simp only [addBoard,hop]
        by_cases x1 : x = u
        · subst x1; simp; omega
        · by_cases x2 : x = v
          · subst x2; simp [x1]; omega
          · have := h3 x x1 x2; simp [x1,x2]; omega
  intro E w v hv
  obtain ⟨A,B,wA,wB,e⟩ := key E w
  have a := q A wA v fun h => hv (Or.inl h)
  have b := n B wB v fun h => hv (Or.inr h)
  rw [e]; simp only [addBoard]; omega

open Classical in
/-- `C` on `Q` and one pebble on every other nonroot site. -/
noncomputable def padded (C : Board V) (r : V) (Q : V → Prop) : Board V :=
  fun v => if v = r then 0 else if Q v then C v else 1

open Classical in
/-- **Padding.** A sealed part surrounded by single pebbles loses. -/
theorem padded_loses {C : Board V} {Q : V → Prop} (root : ¬ Q r) (q : Sealed G C Q) :
    ¬ Solves G (padded C r Q) r := by
  have key : ∀ E, Reach G (padded C r Q) E →
      ∃ A, Reach G (cut C Q) A ∧ ∀ v, E v = A v + (if v = r ∨ Q v then 0 else 1) := by
    intro E w
    induction w with
    | refl =>
      refine ⟨_,.refl _,fun v => ?_⟩
      unfold padded cut
      by_cases a : v = r
      · subst a; simp [root]
      · by_cases b : Q v <;> simp [a,b]
    | tail _ st ih =>
      obtain ⟨A,wA,e⟩ := ih
      obtain ⟨u,v,a,two,h1,h2,h3⟩ := st
      have uv : u ≠ v := fun h => G.irrefl _ (h ▸ a)
      have zu := q A wA u
      have eu := e u
      have Au : 2 ≤ A u := by
        by_cases hu : Q u
        · simp [hu] at eu; omega
        · have := zu hu; split at eu <;> omega
      refine ⟨_,.tail wA (hop_step a (v := u) (w := v) Au),fun x => ?_⟩
      have ex := e x
      by_cases x1 : x = u
      · subst x1; simp [hop]; omega
      · by_cases x2 : x = v
        · subst x2; simp [hop,x1]; omega
        · have := h3 x x1 x2; simp [hop,x1,x2]; omega
  intro ⟨E,w,l⟩
  obtain ⟨A,wA,e⟩ := key E w
  have a := q A wA r root
  have := e r
  simp at this; omega
end Seven
#print axioms Seven.padded_loses
