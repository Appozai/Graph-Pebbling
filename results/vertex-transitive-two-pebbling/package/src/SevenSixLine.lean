import SevenSixArms

/-! # Four sites in a joined set

    `route`: in a joined set four sites can be paired by two disjoint joins, in one of the three ways, or one site `o`
    separates any two of the four. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- A walk without repeats, with its set of sites. -/
inductive Thread (G : Graph V) : (V → Prop) → V → V → Prop
  | one (p : V) : Thread G (fun v => v = p) p p
  | cons {A : V → Prop} {p p' q : V} : G.adj p p' → ¬ A p → Thread G A p' q → Thread G (fun v => v = p ∨ A v) p q

namespace Thread
variable {A N : V → Prop} {p q u v : V}
theorem first (l : Thread G A p q) : A p := by
  cases l with
  | one p => rfl
  | cons e n l => exact .inl rfl
theorem join (l : Thread G A p q) : Join G A p q := by
  induction l with
  | one p => exact .refl rfl
  | cons e n l ih => exact ((Join.refl (.inl rfl)).tail e (.inr l.first)).trans (ih.mono fun v h => .inr h)
theorem suffix (l : Thread G A p q) : ∀ {v}, A v → ∃ B, (∀ u, B u → A u) ∧ Thread G B v q := by
  induction l with
  | one p => intro v h; subst h; exact ⟨_, fun u h => h, .one _⟩
  | @cons A p p' q e n l ih =>
    intro v h
    rcases h with h | h
    · subst h; exact ⟨_, fun u h => h, .cons e n l⟩
    · obtain ⟨B, s, m⟩ := ih h; exact ⟨B, fun u h => .inr (s u h), m⟩
theorem split (l : Thread G A p q) : ∀ {u v}, A u → A v → u ≠ v → ∃ B D : V → Prop, (∀ w, B w → A w) ∧ (∀ w, D w → A w) ∧ (∀ w, B w → D w → False) ∧
    ((Join G B p u ∧ Join G D v q) ∨ (Join G B p v ∧ Join G D u q)) := by
  induction l with
  | one p => intro u v hu hv ne; exact (ne (hu.trans hv.symm)).elim
  | @cons A p p' q e n l ih =>
    intro u v hu hv ne
    by_cases up : u = p
    · subst up
      obtain ⟨D, s, m⟩ := l.suffix (hv.resolve_left ne.symm)
      exact ⟨fun w => w = u, D, fun w h => .inl h, fun w h => .inr (s w h), fun w a b => n (a ▸ s w b), .inl ⟨.refl rfl, m.join⟩⟩
    by_cases vp : v = p
    · subst vp
      obtain ⟨D, s, m⟩ := l.suffix (hu.resolve_left ne)
      exact ⟨fun w => w = v, D, fun w h => .inl h, fun w h => .inr (s w h), fun w a b => n (a ▸ s w b), .inr ⟨.refl rfl, m.join⟩⟩
    obtain ⟨B, D, sB, sD, d, h⟩ := ih (hu.resolve_left up) (hv.resolve_left vp) ne
    refine ⟨fun w => w = p ∨ B w, D, fun w h => h.imp id (sB w), fun w h => .inr (sD w h), fun w a b => a.elim (fun a => n (a ▸ sD w b)) fun a => d w a b, ?_⟩
    have pre : ∀ {t}, Join G B p' t → Join G (fun w => w = p ∨ B w) p t := fun j =>
      ((Join.refl (.inl rfl)).tail e (.inr j.first)).trans (j.mono fun w h => .inr h)
    exact h.imp (fun h => ⟨pre h.1, h.2⟩) fun h => ⟨pre h.1, h.2⟩
theorem ofJoin (j : Join G N p q) : ∃ A, (∀ v, A v → N v) ∧ Thread G A q p := by
  classical
  induction j with
  | refl h => exact ⟨fun v => v = p, fun v (e : v = p) => e ▸ h, .one _⟩
  | @tail a b _ e h ih =>
    obtain ⟨A, s, l⟩ := ih
    by_cases ab : A b
    · obtain ⟨B, s', m⟩ := l.suffix ab; exact ⟨B, fun v h => s v (s' v h), m⟩
    · exact ⟨_, fun v h' => h'.elim (fun e => e ▸ h) (s v), .cons (G.symm e) ab l⟩
end Thread

/-- Two disjoint joins inside `N`. -/
def Two (G : Graph V) (N : V → Prop) (p q s t : V) : Prop :=
  ∃ A B : V → Prop, (∀ v, A v → N v) ∧ (∀ v, B v → N v) ∧ (∀ v, A v → B v → False) ∧ Join G A p q ∧ Join G B s t

/-- **Pair four sites, or find a centre.** -/
theorem route {N : V → Prop} (con : ∀ u v, N u → N v → Join G N u v) {p q s t : V} (hp : N p) (hq : N q) (hs : N s) (ht : N t) :
    Two G N p q s t ∨ Two G N p s q t ∨ Two G N p t q s ∨
    ∃ o, N o ∧ ¬ Join G (fun v => N v ∧ v ≠ o) p q ∧ ¬ Join G (fun v => N v ∧ v ≠ o) p s ∧ ¬ Join G (fun v => N v ∧ v ≠ o) p t ∧
      ¬ Join G (fun v => N v ∧ v ≠ o) q s ∧ ¬ Join G (fun v => N v ∧ v ≠ o) q t ∧ ¬ Join G (fun v => N v ∧ v ≠ o) s t := by
  classical
  refine Classical.byContradiction fun no => ?_
  have n₁ : ¬ Two G N p q s t := fun h => no (.inl h)
  have n₂ : ¬ Two G N p s q t := fun h => no (.inr (.inl h))
  have n₃ : ¬ Two G N p t q s := fun h => no (.inr (.inr (.inl h)))
  obtain ⟨A, AN, l⟩ := Thread.ofJoin (con q p hq hp)
  have Ap := l.first
  have Aq := l.join.last
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : V → V → Prop, ∀ x v, Γ x v ↔ Join G (fun v => N v ∧ ¬ A v) x v := ⟨_, fun _ _ => Iff.rfl⟩
  have ΓN : ∀ {x v}, Γ x v → N v ∧ ¬ A v := fun h => ((hΓ _ _).1 h).last
  have Γf : ∀ {x v}, Γ x v → N x ∧ ¬ A x := fun h => ((hΓ _ _).1 h).first
  have Γs : ∀ {x v}, Γ x v → Join G (Γ x) x v := fun h => (Join.in_comp ((hΓ _ _).1 h) (.refl (Γf h))).mono fun w k => (hΓ _ _).2 k
  -- where the tail of `x` meets the line
  obtain ⟨att, hatt⟩ : ∃ att : V → V → Prop, ∀ x u, att x u ↔ A u ∧ (x = u ∨ ∃ e, Γ x e ∧ G.adj e u) := ⟨_, fun _ _ => Iff.rfl⟩
  have ex : ∀ x, N x → ∃ u, att x u := fun x hx => by
    by_cases ax : A x
    · exact ⟨x, (hatt _ _).2 ⟨ax, .inl rfl⟩⟩
    · have : ∀ v, Join G N x v → Γ x v ∨ ∃ u, att x u := fun v j => by
        induction j with
        | refl h => exact .inl ((hΓ _ _).2 (.refl ⟨h, ax⟩))
        | @tail a b _ e h ih =>
          refine ih.elim (fun g => ?_) .inr
          by_cases ab : A b
          · exact .inr ⟨b, (hatt _ _).2 ⟨ab, .inr ⟨a, g, e⟩⟩⟩
          · exact .inl ((hΓ _ _).2 (((hΓ _ _).1 g).tail e ⟨h, ab⟩))
      exact (this p (con x p hx hp)).resolve_left fun h => (ΓN h).2 Ap
  have st : ¬ Γ s t := fun h => n₁ ⟨A, Γ s, AN, fun v h => (ΓN h).1, fun v a b => (ΓN b).2 a, l.join, Γs h⟩
  -- a line end, continued by the tail of `x`
  have up : ∀ {B : V → Prop} {a x u}, Join G B a u → att x u → Join G (fun v => B v ∨ Γ x v) a x := fun {B a x u} j h => by
    rcases ((hatt _ _).1 h).2 with e | ⟨e, g, eu⟩
    · exact e ▸ j.mono fun v h => .inl h
    · exact ((j.mono fun v h => .inl h).tail (G.symm eu) (.inr g)).trans ((Γs g).symm.mono fun v h => .inr h)
  have sep : ∀ v, Γ s v → Γ t v → False := fun v a b => st ((hΓ _ _).2 (((hΓ _ _).1 a).trans ((hΓ _ _).1 b).symm))
  have key : ∀ u v, att s u → att t v → u = v := fun u v hu hv => Classical.byContradiction fun ne => by
    obtain ⟨B, D, sB, sD, d, h⟩ := l.split ((hatt _ _).1 hu).1 ((hatt _ _).1 hv).1 ne
    rcases h with ⟨j, j'⟩ | ⟨j, j'⟩
    · refine n₂ ⟨_, _, fun v h => h.elim (fun h => AN v (sB v h)) fun h => (ΓN h).1, fun v h => h.elim (fun h => AN v (sD v h)) fun h => (ΓN h).1, fun v a b => ?_, up j hu, up j'.symm hv⟩
      rcases a with a | a <;> rcases b with b | b
      · exact d v a b
      · exact (ΓN b).2 (sB v a)
      · exact (ΓN a).2 (sD v b)
      · exact sep v a b
    · refine n₃ ⟨_, _, fun v h => h.elim (fun h => AN v (sB v h)) fun h => (ΓN h).1, fun v h => h.elim (fun h => AN v (sD v h)) fun h => (ΓN h).1, fun v a b => ?_, up j hv, up j'.symm hu⟩
      rcases a with a | a <;> rcases b with b | b
      · exact d v a b
      · exact (ΓN b).2 (sB v a)
      · exact (ΓN a).2 (sD v b)
      · exact sep v b a
  obtain ⟨o, ho⟩ := ex s hs
  have ho' : att t o := by obtain ⟨u, hu⟩ := ex t ht; exact (key o u ho hu) ▸ hu
  have us : ∀ u, att s u → u = o := fun u h => key u o h ho'
  have ut : ∀ u, att t u → u = o := fun u h => (key o u ho h).symm
  have Ao := ((hatt _ _).1 ho).1
  -- behind `o` the tails are closed
  have clo : ∀ {x}, (∀ u, att x u → u = o) → ∀ a b, Γ x a → G.adj a b → (N b ∧ b ≠ o) → Γ x b := fun {x} ux a b g e h => by
    by_cases ab : A b
    · exact (h.2 (ux b ((hatt _ _).2 ⟨ab, .inr ⟨a, g, e⟩⟩))).elim
    · exact (hΓ _ _).2 (((hΓ _ _).1 g).tail e ⟨h.1, ab⟩)
  have stay : ∀ {x v}, (∀ u, att x u → u = o) → Join G (fun v => N v ∧ v ≠ o) x v → Γ x v := fun {x v} ux j => by
    have nx : ¬ A x := fun h => j.first.2 (ux x ((hatt _ _).2 ⟨h, .inl rfl⟩))
    exact j.stay (X := Γ x) ((hΓ _ _).2 (.refl ⟨j.first.1, nx⟩)) (clo ux)
  refine no (.inr (.inr (.inr ⟨o, AN o Ao, fun j => ?_, fun j => (ΓN (stay us j.symm)).2 Ap, fun j => (ΓN (stay ut j.symm)).2 Ap,
    fun j => (ΓN (stay us j.symm)).2 Aq, fun j => (ΓN (stay ut j.symm)).2 Aq, fun j => st (stay us j)⟩)))
  -- `p` and `q` joined beside `o`: then `s`, `o`, `t` are free
  have j' : Join G (fun v => (N v ∧ v ≠ o) ∧ ¬ Γ s v ∧ ¬ Γ t v) p q := by
    refine (Join.in_comp j (.refl j.first)).mono fun v h => ⟨h.last, ?_⟩
    refine ((Join.in_comp h (.refl h.first)).stay (X := fun v => (N v ∧ v ≠ o) ∧ ¬ Γ s v ∧ ¬ Γ t v) ⟨h.first, fun g => (ΓN g).2 Ap, fun g => (ΓN g).2 Ap⟩ fun a b na e hb => ?_).2
    exact ⟨hb.last, fun g => na.2.1 (clo us b a g (G.symm e) na.1), fun g => na.2.2 (clo ut b a g (G.symm e) na.1)⟩
  have m₁ := up (Join.refl (G := G) (P := fun v => v = o) rfl) ho
  have m₂ := up (Join.refl (G := G) (P := fun v => v = o) rfl) ho'
  refine n₁ ⟨_, fun v => (v = o ∨ Γ s v) ∨ (v = o ∨ Γ t v), fun v h => h.1.1, fun v h => ?_, fun v a b => ?_, j', (m₁.symm.mono fun v h => .inl h).trans (m₂.mono fun v h => .inr h)⟩
  · rcases h with (h | h) | (h | h)
    · exact h ▸ AN o Ao
    · exact (ΓN h).1
    · exact h ▸ AN o Ao
    · exact (ΓN h).1
  · rcases b with (h | h) | (h | h)
    · exact a.1.2 h
    · exact a.2.1 h
    · exact a.1.2 h
    · exact a.2.2 h
end Seven
#print axioms Seven.route
