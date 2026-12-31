import SevenQuintPockets

/-! # The unit `e` is cut off alone

    `Quint.alone_two`: `e` lies in a shut set `K` with none of the other units, and `K` touches `d₂`: two wins.
    `Quint.alone_wins`: every `Alone` board wins twice. -/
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

theorem Shut.swap {Q : Quint G r E} {K : V → Prop} (S : Q.Shut K) : Q.swap.Shut K :=
  ⟨fun v h => Q.swap_O.2 (S.sub v h), fun a b h ab => by
    rcases S.ex a b h ab with e | e | e | e
    · exact .inl e
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr e))⟩

theorem Oa₁ : Q.O Q.a₁ := (Q.unit_O Q.Ea₁).1
theorem Ob₁ : Q.O Q.b₁ := (Q.unit_O Q.Eb₁).1
theorem Oa₂ : Q.O Q.a₂ := (Q.unit_O Q.Ea₂).1
theorem Ob₂ : Q.O Q.b₂ := (Q.unit_O Q.Eb₂).1
theorem Oe : Q.O Q.e := (Q.unit_O Q.Ee).1

/-- `x` gets to the door `d` inside `K`. -/
theorem to_door {K : V → Prop} (KO : ∀ v, K v → Q.O v) {x d : V} (hd : d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) (t : To G K x d) :
    Can G (onSet K ⊞ single x 2) (single d 1) := by
  obtain ⟨t, j, td⟩ := t
  exact join_send j td fun h => Q.notdoor (KO _ h) hd

theorem alone_two {K : V → Prop} (S : Q.Shut K) (he : K Q.e) (n1 : ¬ K Q.a₁) (n2 : ¬ K Q.a₂) (n2' : ¬ K Q.b₂)
    (t₂ : To G (Join G K Q.e) Q.e Q.d₂) : Delivers G E r 2 := by
  classical
  -- `e` also reaches `d₃`
  have h₃K : K Q.h₃ := (S.ex _ _ he Q.eh₃).resolve_right (Q.notdoor Q.Oh₃)
  have shutK : ∀ a b, K a → G.adj a b → Q.O b → K b := fun a b h ab ob => (S.ex a b h ab).resolve_right (Q.notdoor ob)
  have t₃ : To G (Join G K Q.e) Q.e Q.d₃ := ⟨Q.h₃, (Join.refl (Join.refl he)).tail Q.eh₃ ((Join.refl he).tail Q.eh₃ h₃K), Q.hd₃⟩
  have JO : ∀ v, Join G K Q.e v → Q.O v := fun v j => S.sub v j.last
  have nK1 : ¬ K Q.h₁ := fun h => n1 (shutK _ _ h (G.symm Q.a₁h₁) Q.Oa₁)
  have nK2 : ¬ K Q.h₂ := fun h => n2 (shutK _ _ h (G.symm Q.a₂h₂) Q.Oa₂)
  obtain ⟨F, hF⟩ : ∃ F : V → Prop, ∀ v, F v ↔ Q.O v ∧ ¬ K v ∧ v ≠ Q.h₂ := ⟨_, fun _ => Iff.rfl⟩
  have FO : ∀ v, F v → Q.O v := fun v h => ((hF v).1 h).1
  have FK : ∀ v, F v → Join G K Q.e v → False := fun v h j => ((hF v).1 h).2.1 j.last
  have nF2 : ¬ F Q.h₂ := fun h => ((hF _).1 h).2.2 rfl
  have a₁F : F Q.a₁ := (hF _).2 ⟨Q.Oa₁, n1, fun e => (Q.unit_O Q.Ea₁).2 (.inr (.inl e))⟩
  have b₂F : F Q.b₂ := (hF _).2 ⟨Q.Ob₂, n2', fun e => (Q.unit_O Q.Eb₂).2 (.inr (.inl e))⟩
  have h₁F : F Q.h₁ := (hF _).2 ⟨Q.Oh₁, nK1, Q.h₁₂⟩
  have step₂ : Can G (onSet (fun v => v = Q.h₂) ⊞ single Q.a₂ 2) (single Q.d₂ 1) :=
    way_send (.step Q.a₂h₂ rfl (.edge Q.hd₂)) fun e => Q.Oh₂.2.2.1 e.symm
  -- `a₂` and `e` win at `d₂`; any win of the other three without `h₂` is enough
  have W₂ := door_two Q.d₂r step₂ (Q.to_door JO (.inr (.inl rfl)) t₂) fun v e j => nK2 (e ▸ j.last)
  have fin : ∀ {S' : V → Prop} {U : Board V}, Can G (onSet S' ⊞ U) (single r 1) → (∀ v, S' v → F v) →
      (∀ v, U v ≤ single Q.a₁ 2 v + single Q.b₁ 2 v + single Q.b₂ 2 v) → Delivers G E r 2 := fun {S' U} c sub le =>
    Q.play W₂ c (fun v h => h.elim (fun e => e ▸ Q.Oh₂) (JO v)) (fun v h => FO v (sub v h))
      (fun v h k => h.elim (fun e => nF2 (e ▸ sub v k)) (FK v (sub v k))) fun v => by have := le v; simp only [u, addBoard]; omega
  have nFr : ¬ F r := fun h => (FO _ h).1 rfl
  by_cases l : Way G F r Q.b₂
  · exact fin (way_send l nFr) (fun _ h => h) fun v => by omega
  by_cases p : Join G F Q.b₂ Q.h₁
  · -- `b₂` helps at `h₁`
    obtain ⟨t, j, th⟩ := p.hit_first fun e => (Q.unit_O Q.Eb₂).2 (.inl e)
    refine fin (hub_three Q.a₁h₁ Q.b₁h₁ Q.hd₁ Q.d₁r (fun h => h.2 rfl) (join_send j th fun h => h.2 rfl)) ?_ fun v => by
      simp only [addBoard]; omega
    rintro v (h | e)
    · exact h.1
    · exact e ▸ h₁F
  -- the part `C` of `b₂` without `h₂` misses `h₁`
  obtain ⟨C, hC⟩ : ∃ C : V → Prop, ∀ v, C v ↔ Join G F Q.b₂ v := ⟨_, fun _ => Iff.rfl⟩
  have CF : ∀ v, C v → F v := fun v h => ((hC v).1 h).last
  have b₂C : C Q.b₂ := (hC _).2 (.refl b₂F)
  have inC : ∀ {v}, C v → Join G C Q.b₂ v := fun {v} h => (((hC v).1 h).in_comp (.refl b₂F)).mono fun v h => (hC v).2 h
  have carry : ∀ {P : V → Prop} {a b : V}, (∀ v, P v → Q.O v) → K a → Join G P a b → K b := fun {P a b} PO ha j => by
    induction j with
    | refl _ => exact ha
    | tail _ ab hb ih => exact shutK _ _ ih ab (PO _ hb)
  have exC : ∀ a b, C a → G.adj a b → ¬ C b → b = Q.h₂ ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃ := fun a b ha ab nb => by
    have nF : ¬ F b := fun h => nb ((hC b).2 (((hC a).1 ha).tail ab h))
    have fa := (hF a).1 (CF a ha)
    refine Classical.byContradiction fun no => nF ((hF b).2 ⟨⟨fun e => ?_, fun e => no (.inr (.inl e)), fun e => no (.inr (.inr (.inl e))),
      fun e => no (.inr (.inr (.inr e)))⟩, fun kb => fa.2.1 (shutK _ _ kb (G.symm ab) fa.1), fun e => no (.inl e)⟩)
    exact l (join_way ((hC a).1 ha) (e ▸ ab))
  obtain ⟨a, b, ha, nb, ab, bh, _⟩ := cutless_of_two (r := r) Q.conn C Q.h₂ Q.Oh₂.1 ⟨_, b₂C⟩ (fun h => nFr (CF _ h)) (fun _ _ => id)
  have CO : ∀ v, C v → Q.O v := fun v h => FO v (CF v h)
  rcases (exC a b ha ab nb).resolve_left bh with e | dd
  · -- `C` touches `d₁`
    subst e
    have A := way_send (S := fun v => v = Q.h₁) (.step Q.a₁h₁ rfl (.edge Q.hd₁)) fun e => Q.Oh₁.2.1 e.symm
    refine fin (door_two Q.d₁r A (Q.to_door CO (.inl rfl) ⟨a, inC ha, ab⟩) fun v e h => p ((hC _).1 (e ▸ h))) ?_ fun v => by
      simp only [addBoard]; omega
    rintro v (e | h)
    · exact e ▸ h₁F
    · exact CF v h
  · -- `C` touches a door that `e` reaches
    have We : Can G (onSet (fun v => C v ∨ Join G K Q.e v) ⊞ (single Q.b₂ 2 ⊞ single Q.e 2)) (single r 1) := by
      rcases dd with e | e <;> subst e
      · exact door_two Q.d₂r (Q.to_door CO (.inr (.inl rfl)) ⟨a, inC ha, ab⟩) (Q.to_door JO (.inr (.inl rfl)) t₂) fun v h j => FK v (CF v h) j
      · exact door_two Q.d₃r (Q.to_door CO (.inr (.inr rfl)) ⟨a, inC ha, ab⟩) (Q.to_door JO (.inr (.inr rfl)) t₃) fun v h j => FK v (CF v h) j
    by_cases H : Join G Q.O Q.h₂ Q.h₁
    · obtain ⟨z, h₂z, jz⟩ := H.leave_last Q.h₁₂.symm
      obtain ⟨L, hL⟩ : ∃ L : V → Prop, ∀ v, L v ↔ Join G F Q.h₁ v := ⟨_, fun _ => Iff.rfl⟩
      have jL : Join G L z Q.h₁ := by
        have a1 := (jz.symm.in_comp (.refl jz.last)).symm
        have a2 : Join G F z Q.h₁ := a1.mono fun v h => (hF v).2 ⟨h.last.1, fun kv => nK1 (carry (fun v h => h.1) kv h.symm), h.last.2⟩
        exact (a2.symm.in_comp (.refl h₁F)).symm.mono fun v h => (hL v).2 h
      have LC : ∀ v, L v → C v → False := fun v h k => p (((hC v).1 k).trans ((hL v).1 h).symm)
      have way : Way G (fun v => (L v ∧ v ≠ Q.h₁) ∨ v = Q.h₂) Q.h₁ Q.a₂ := by
        refine .step Q.a₂h₂ (.inr rfl) ?_
        by_cases zh : z = Q.h₁
        · exact .edge (zh ▸ h₂z)
        · obtain ⟨t, j, th⟩ := jL.hit_first zh
          exact .step h₂z (.inl ⟨jL.symm.last, zh⟩) ((join_way j th).mono fun v h => .inl h)
      have nT : ¬ ((L Q.h₁ ∧ Q.h₁ ≠ Q.h₁) ∨ Q.h₁ = Q.h₂) := fun h => h.elim (fun h => h.2 rfl) Q.h₁₂
      have LF : ∀ v, L v → F v := fun v h => ((hL v).1 h).last
      refine Q.play We (hub_three (T := fun v => (L v ∧ v ≠ Q.h₁) ∨ v = Q.h₂) Q.a₁h₁ Q.b₁h₁ Q.hd₁ Q.d₁r nT (way_send way nT)) ?_ ?_ ?_ fun v => by
        simp only [u, addBoard]; omega
      · exact fun v h => h.elim (CO v) (JO v)
      · rintro v ((h | e) | e)
        · exact FO v (LF v h.1)
        · exact e ▸ Q.Oh₂
        · exact e ▸ Q.Oh₁
      · rintro v (h | h) ((k | e) | e)
        · exact LC v k.1 h
        · exact nF2 (e ▸ CF v h)
        · exact p ((hC _).1 (e ▸ h))
        · exact FK v (LF v k.1) h
        · exact nK2 (e ▸ h.last)
        · exact nK1 (e ▸ h.last)
    · have no : ∀ x, Q.O x → G.adj x Q.h₁ → ¬ Join G Q.O Q.h₂ x := fun x ox xh j => H (j.tail xh Q.Oh₁)
      exact Q.split_win (K := Join G Q.O Q.h₂) (x := Q.a₂) (y := Q.b₂) (z := Q.a₁) (w := Q.b₁) (fun v j => j.last) (fun a b j ab ob => j.tail ab ob)
        ((Join.refl Q.Oh₂).tail (G.symm Q.a₂h₂) Q.Oa₂) ((Join.refl Q.Oh₂).tail (G.symm Q.b₂h₂) Q.Ob₂) ⟨Q.Oa₁, no _ Q.Oa₁ Q.a₁h₁⟩ ⟨Q.Ob₁, no _ Q.Ob₁ Q.b₁h₁⟩
        fun v => by simp only [u, addBoard]; omega

/-- **`e` cut off alone wins twice.** -/
theorem alone_wins (A : Q.Alone) : Delivers G E r 2 := by
  classical
  obtain ⟨K, S, he, n1, n1', n2, n2'⟩ := A
  have J : ∀ v, Join G K Q.e v → K v := fun v j => j.last
  obtain ⟨a, b, ha, nb, ab, bd, _⟩ := cutless_of_two (r := r) Q.conn (Join G K Q.e) Q.d₃ (fun e => by have q := Q.d₃r; rw [e] at q; exact G.irrefl _ q)
    ⟨_, .refl he⟩ (fun h => (S.sub _ h.last).1 rfl) (fun _ _ => id)
  have to : To G (Join G K Q.e) Q.e b := ⟨a, ha.in_comp (.refl he), ab⟩
  rcases S.ex a b ha.last ab with k | e | e | e
  · exact absurd (ha.tail ab k) nb
  · subst e; exact Q.swap.alone_two S.swap he n2 n1 n1' to
  · exact Q.alone_two S he n1 n2 n2' (e ▸ to)
  · exact absurd e bd

end Quint
end Seven
#print axioms Seven.Quint.alone_wins
