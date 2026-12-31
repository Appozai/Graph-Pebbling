import SevenQuintOutlet

/-! # The common gate, complete

    `Quint.gate_inner`: the gate is neither `h₁` nor `h₂`.
    `Quint.gate_wins`: one common gate gives two wins, or no unit has a way to the root.
    `Quint.wins_or_noway`: every `Quint` wins twice, or all five units are cut off from `r` by the doors. -/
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

/-- One unit goes through the gate and on to `r`. -/
theorem via_gate {T C : V → Prop} {w x : V} (go : Can G (onSet T ⊞ single w 2) (single r 1)) (snd : Can G (onSet C ⊞ single x 2) (single w 1))
    (tc : ∀ v, T v → C v → False) (tw : ¬ T w) (cw : ¬ C w) : Can G (onSet (fun v => (T v ∨ C v) ∨ v = w) ⊞ single x 2) (single r 1) := by
  have s := ((snd.add (Can.refl (single w 1))).add (Can.refl (onSet T))).less (U := onSet T ⊞ single w 2) fun v => by
    simp only [addBoard, single]; split <;> omega
  refine (s.trans go).more fun v => ?_
  have := tc v
  simp only [addBoard, onSet, single]
  by_cases e : v = w
  · subst e; simp [tw, cw]; omega
  · by_cases a : T v <;> by_cases b : C v <;> simp_all <;> omega

namespace Quint
variable {E : Board V} (Q : Quint G r E)

theorem NoWay.swap {Q : Quint G r E} (h : Q.swap.NoWay) : Q.NoWay := by
  obtain ⟨K, S, h1, h2, h3, h4, h5⟩ := h
  exact ⟨K, ⟨fun v k => Q.swap_O.1 (S.sub v k), fun a b k ab => by
    rcases S.ex a b k ab with e | e | e | e
    · exact .inl e
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr e))⟩, h3, h4, h1, h2, h5⟩

theorem gate_inner {W W' : V → Prop} {w : V} (P : Q.Pocket W w) (P' : Q.swap.Pocket W' w) (n1 : Q.h₁ ≠ w) (n2 : Q.h₂ ≠ w) :
    Delivers G E r 2 ∨ Q.NoWay := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : V → Prop, ∀ v, U v ↔ W v ∨ W' v := ⟨_, fun _ => Iff.rfl⟩
  have g : Q.Gated U w := by
    have := Q.two_pockets P P'
    exact ⟨fun v h => this.sub v ((hU v).1 h), ⟨this.w'.1, fun h => this.w'.2 ((hU _).1 h)⟩, fun a b h ab =>
      (this.ex a b ((hU a).1 h) ab).imp (hU b).2 id⟩
  have ua₁ : U Q.a₁ := (hU _).2 (.inr P'.a₂')
  have ub₁ : U Q.b₁ := (hU _).2 (.inr P'.b₂')
  have ua₂ : U Q.a₂ := (hU _).2 (.inl P.a₂')
  have ub₂ : U Q.b₂ := (hU _).2 (.inl P.b₂')
  have ue : U Q.e := (hU _).2 (.inl P.e')
  refine g.lane.symm.elim (fun ⟨K, S, sub⟩ => .inr ⟨K, S, sub _ ua₁, sub _ ub₁, sub _ ua₂, sub _ ub₂, sub _ ue⟩) fun lane => .inl ?_
  have ow := g.w'.1
  have stay : ∀ {X : V → Prop} {x v}, (∀ a b, X a → G.adj a b → U b → X b) → X x → Join G U x v → X v := fun {X x v} cl h j => by
    induction j with
    | refl _ => exact h
    | tail _ ab hb ih => exact cl _ _ ih ab hb
  have clW : ∀ a b, W a → G.adj a b → U b → W b := fun a b h ab ub => by
    rcases P.ex a b h ab with e | e | e
    · exact e
    · exact absurd (e ▸ ub) g.w'.2
    · exact absurd e (Q.notdoor (g.sub b ub))
  have clW' : ∀ a b, W' a → G.adj a b → U b → W' b := fun a b h ab ub => by
    rcases P'.ex a b h ab with e | e | e | e | e
    · exact e
    · exact absurd (e ▸ ub) g.w'.2
    · exact absurd (.inr (.inl e)) (Q.notdoor (g.sub b ub))
    · exact absurd (.inl e) (Q.notdoor (g.sub b ub))
    · exact absurd (.inr (.inr e)) (Q.notdoor (g.sub b ub))
  have uh₁ : U Q.h₁ := (g.ex _ _ ua₁ Q.a₁h₁).resolve_right fun h => h.elim n1 (Q.notdoor Q.Oh₁)
  have uh₂ : U Q.h₂ := (g.ex _ _ ua₂ Q.a₂h₂).resolve_right fun h => h.elim n2 (Q.notdoor Q.Oh₂)
  have na₁ : ¬ W Q.a₁ := fun h => P.h₁' (clW _ _ h Q.a₁h₁ uh₁)
  have na₂ : ¬ W' Q.a₂ := fun h => P'.h₁' (clW' _ _ h Q.a₂h₂ uh₂)
  -- the three parts
  have mk : ∀ x, U x → ∃ C : V → Prop, (∀ v, C v ↔ Join G U x v) ∧ C x ∧ (∀ v, C v → Q.O v) ∧ ¬ C w ∧ ¬ C r ∧ (∀ v, C v → U v) ∧
      (∀ v, C v → Join G C x v) ∧ (∀ a b, C a → G.adj a b → C b ∨ b = w ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃) ∧ (To G C x w ∨ Q.Shut C) := fun x ux => by
    obtain ⟨C, hC⟩ : ∃ C : V → Prop, ∀ v, C v ↔ Join G U x v := ⟨_, fun _ => Iff.rfl⟩
    have Ce : C = Join G U x := funext fun v => propext (hC v)
    subst Ce
    exact ⟨_, fun _ => Iff.rfl, .refl ux, fun v h => g.sub v h.last, fun h => g.w'.2 h.last, fun h => (g.sub _ h.last).1 rfl, fun v h => h.last,
      fun v h => h.in_comp (.refl ux), g.comp, g.to_gate ux⟩
  obtain ⟨C₁, h₁C, x₁C, O₁, w₁, r₁, U₁, j₁, e₁, g₁⟩ := mk _ ua₁
  obtain ⟨C₂, h₂C, x₂C, O₂, w₂, r₂, U₂, j₂, e₂, g₂⟩ := mk _ ua₂
  obtain ⟨C₃, h₃C, x₃C, O₃, w₃, r₃, U₃, j₃, e₃, g₃⟩ := mk _ ue
  have hh₁ : C₁ Q.h₁ := (h₁C _).2 ((Join.refl ua₁).tail Q.a₁h₁ uh₁)
  have hh₂ : C₂ Q.h₂ := (h₂C _).2 ((Join.refl ua₂).tail Q.a₂h₂ uh₂)
  have y₁C : C₁ Q.b₁ := (h₁C _).2 (((h₁C _).1 hh₁).tail (G.symm Q.b₁h₁) ub₁)
  have y₂C : C₂ Q.b₂ := (h₂C _).2 (((h₂C _).1 hh₂).tail (G.symm Q.b₂h₂) ub₂)
  have c12 : ∀ v, C₁ v → C₂ v → False := fun v h k => na₂ (stay clW' P'.a₂' (((h₁C v).1 h).trans ((h₂C v).1 k).symm))
  have c31 : ∀ v, C₃ v → C₁ v → False := fun v h k => na₁ (stay clW P.e' (((h₃C v).1 h).trans ((h₁C v).1 k).symm))
  have c32 : ∀ v, C₃ v → C₂ v → False := fun v h k => na₂ (stay clW' P'.e' (((h₃C v).1 h).trans ((h₂C v).1 k).symm))
  have c21 : ∀ v, C₂ v → C₁ v → False := fun v h k => c12 v k h
  have c13 : ∀ v, C₁ v → C₃ v → False := fun v h k => c31 v k h
  have c23 : ∀ v, C₂ v → C₃ v → False := fun v h k => c32 v k h
  have shutO : ∀ {C : V → Prop}, Q.Shut C → ∀ a b, C a → G.adj a b → Q.O b → C b := fun S a b h ab ob => (S.ex a b h ab).resolve_right (Q.notdoor ob)
  have s12 : (∃ C : V → Prop, Q.Shut C ∧ (C = C₁ ∨ C = C₂)) → Delivers G E r 2 := by
    rintro ⟨C, S, e | e⟩ <;> subst e
    · exact Q.split_win (K := C) (z := Q.a₂) (w := Q.b₂) O₁ (shutO S) x₁C y₁C ⟨Q.Oa₂, c21 _ x₂C⟩ ⟨Q.Ob₂, c21 _ y₂C⟩ fun v => by
        simp only [u, addBoard]; omega
    · exact Q.split_win (K := C) (z := Q.a₁) (w := Q.b₁) O₂ (shutO S) x₂C y₂C ⟨Q.Oa₁, c12 _ x₁C⟩ ⟨Q.Ob₁, c12 _ y₁C⟩ fun v => by
        simp only [u, addBoard]; omega
  refine g₁.symm.elim (fun S => s12 ⟨_, S, .inl rfl⟩) fun t₁ => ?_
  refine g₂.symm.elim (fun S => s12 ⟨_, S, .inr rfl⟩) fun t₂ => ?_
  refine g₃.symm.elim (fun S => Q.alone_wins ⟨_, S, x₃C, c13 _ x₁C, c13 _ y₁C, c23 _ x₂C, c23 _ y₂C⟩) fun t₃ => ?_
  -- beyond the gate
  obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ v, T v ↔ Q.O v ∧ ¬ C₁ v ∧ ¬ C₂ v ∧ ¬ C₃ v ∧ v ≠ w := ⟨_, fun _ => Iff.rfl⟩
  replace lane : Way G T r w := lane.mono fun v h => (hT v).2 ⟨h.1, fun k => h.2.1 (U₁ v k), fun k => h.2.1 (U₂ v k), fun k => h.2.1 (U₃ v k), h.2.2⟩
  have TO : ∀ v, T v → Q.O v := fun v h => ((hT v).1 h).1
  have Tr : ¬ T r := fun h => (TO _ h).1 rfl
  have Tw : ¬ T w := fun h => ((hT _).1 h).2.2.2.2 rfl
  have T1 : ∀ v, T v → C₁ v → False := fun v h => ((hT v).1 h).2.1
  have T2 : ∀ v, T v → C₂ v → False := fun v h => ((hT v).1 h).2.2.1
  have T3 : ∀ v, T v → C₃ v → False := fun v h => ((hT v).1 h).2.2.2.1
  have goLane : Can G (onSet T ⊞ single w 2) (single r 1) := way_send lane Tr
  have snd : ∀ {C : V → Prop} {x}, ¬ C w → To G C x w → Can G (onSet C ⊞ single x 2) (single w 1) := fun nw ⟨t, j, tw⟩ => join_send j tw nw
  -- a win that leaves one part free
  have spare : ∀ {S' C : V → Prop} {X : Board V} {z : V}, Can G (onSet S' ⊞ X) (single r 1) → (∀ v, C v → Q.O v) → (∀ v, T v → C v → False) →
      ¬ C w → To G C z w → (∀ v, S' v → Q.O v ∧ ¬ T v ∧ ¬ C v ∧ v ≠ w) → (∀ v, X v + single z 2 v ≤ Q.u v) → Delivers G E r 2 :=
    fun {S' C X z} c CO tc nw tz sS le => Q.play c (via_gate goLane (snd nw tz) tc Tw nw) (fun v h => (sS v h).1)
      (fun v h => h.elim (fun h => h.elim (TO v) (CO v)) fun e => e ▸ ow)
      (fun v h k => k.elim (fun k => k.elim (sS v h).2.1 (sS v h).2.2.1) (sS v h).2.2.2) le
  have f1 : ∀ v, C₁ v → Q.O v ∧ ¬ T v ∧ v ≠ w := fun v h => ⟨O₁ v h, fun k => T1 v k h, fun e => w₁ (e ▸ h)⟩
  have f2 : ∀ v, C₂ v → Q.O v ∧ ¬ T v ∧ v ≠ w := fun v h => ⟨O₂ v h, fun k => T2 v k h, fun e => w₂ (e ▸ h)⟩
  have f3 : ∀ v, C₃ v → Q.O v ∧ ¬ T v ∧ v ≠ w := fun v h => ⟨O₃ v h, fun k => T3 v k h, fun e => w₃ (e ▸ h)⟩
  have dor : ∀ {d}, (d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) → G.adj d r := by
    rintro d (e | e | e) <;> subst e
    · exact Q.d₁r
    · exact Q.d₂r
    · exact Q.d₃r
  have j12 : ∀ d, (d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) → To G C₁ Q.a₁ d → To G C₂ Q.a₂ d → Delivers G E r 2 := fun d hd p q =>
    spare (door_two (dor hd) (Q.to_door O₁ hd p) (Q.to_door O₂ hd q) c12) O₃ T3 w₃ t₃ (fun v h => h.elim
      (fun h => ⟨(f1 v h).1, (f1 v h).2.1, c13 v h, (f1 v h).2.2⟩) fun h => ⟨(f2 v h).1, (f2 v h).2.1, c23 v h, (f2 v h).2.2⟩) fun v => by
      simp only [u, addBoard]; omega
  have j13 : ∀ d, (d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) → To G C₁ Q.a₁ d → To G C₃ Q.e d → Delivers G E r 2 := fun d hd p q =>
    spare (door_two (dor hd) (Q.to_door O₁ hd p) (Q.to_door O₃ hd q) c13) O₂ T2 w₂ t₂ (fun v h => h.elim
      (fun h => ⟨(f1 v h).1, (f1 v h).2.1, c12 v h, (f1 v h).2.2⟩) fun h => ⟨(f3 v h).1, (f3 v h).2.1, c32 v h, (f3 v h).2.2⟩) fun v => by
      simp only [u, addBoard]; omega
  have j23 : ∀ d, (d = Q.d₁ ∨ d = Q.d₂ ∨ d = Q.d₃) → To G C₂ Q.a₂ d → To G C₃ Q.e d → Delivers G E r 2 := fun d hd p q =>
    spare (door_two (dor hd) (Q.to_door O₂ hd p) (Q.to_door O₃ hd q) c23) O₁ T1 w₁ t₁ (fun v h => h.elim
      (fun h => ⟨(f2 v h).1, (f2 v h).2.1, c21 v h, (f2 v h).2.2⟩) fun h => ⟨(f3 v h).1, (f3 v h).2.1, c31 v h, (f3 v h).2.2⟩) fun v => by
      simp only [u, addBoard]; omega
  have D1 : To G C₁ Q.a₁ Q.d₁ := ⟨_, j₁ _ hh₁, Q.hd₁⟩
  have D2 : To G C₂ Q.a₂ Q.d₂ := ⟨_, j₂ _ hh₂, Q.hd₂⟩
  by_cases a2 : To G C₁ Q.a₁ Q.d₂
  · exact j12 _ (.inr (.inl rfl)) a2 D2
  by_cases b1 : To G C₂ Q.a₂ Q.d₁
  · exact j12 _ (.inl rfl) D1 b1
  by_cases e1 : To G C₃ Q.e Q.d₁
  · exact j13 _ (.inl rfl) D1 e1
  by_cases e2 : To G C₃ Q.e Q.d₂
  · exact j23 _ (.inr (.inl rfl)) D2 e2
  have D3 : To G C₃ Q.e Q.d₃ := by
    obtain ⟨a, b, ha, nb, ab, bw, _⟩ := cutless_of_two (r := r) Q.conn C₃ w ow.1 ⟨_, x₃C⟩ r₃ (fun _ _ => id)
    rcases e₃ a b ha ab with k | k | k | k | k
    · exact absurd k nb
    · exact absurd k bw
    · exact absurd ⟨a, j₃ _ ha, k ▸ ab⟩ e1
    · exact absurd ⟨a, j₃ _ ha, k ▸ ab⟩ e2
    · exact ⟨a, j₃ _ ha, k ▸ ab⟩
  by_cases a3 : To G C₁ Q.a₁ Q.d₃
  · exact j13 _ (.inr (.inr rfl)) a3 D3
  by_cases b3 : To G C₂ Q.a₂ Q.d₃
  · exact j23 _ (.inr (.inr rfl)) b3 D3
  have ex1 : ∀ a b, C₁ a → G.adj a b → C₁ b ∨ b = w ∨ b = Q.d₁ := fun a b h ab => by
    rcases e₁ a b h ab with k | k | k | k | k
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr k)
    · exact absurd ⟨a, j₁ _ h, k ▸ ab⟩ a2
    · exact absurd ⟨a, j₁ _ h, k ▸ ab⟩ a3
  have ex2 : ∀ a b, C₂ a → G.adj a b → C₂ b ∨ b = w ∨ b = Q.d₂ := fun a b h ab => by
    rcases e₂ a b h ab with k | k | k | k | k
    · exact .inl k
    · exact .inr (.inl k)
    · exact absurd ⟨a, j₂ _ h, k ▸ ab⟩ b1
    · exact .inr (.inr k)
    · exact absurd ⟨a, j₂ _ h, k ▸ ab⟩ b3
  have ex3 : ∀ a b, C₃ a → G.adj a b → C₃ b ∨ b = w ∨ b = Q.d₃ := fun a b h ab => by
    rcases e₃ a b h ab with k | k | k | k | k
    · exact .inl k
    · exact .inr (.inl k)
    · exact absurd ⟨a, j₃ _ h, k ▸ ab⟩ e1
    · exact absurd ⟨a, j₃ _ h, k ▸ ab⟩ e2
    · exact .inr (.inr k)
  have ne : ∀ {d}, G.adj d r → d ≠ r := fun h e => G.irrefl _ (e ▸ h)
  -- both units of a full group reach the gate
  rcases gate_or_door Q.up Q.conn x₁C y₁C r₁ w₁ (fun h => (O₁ _ h).2.1 rfl) ow.1 (ne Q.d₁r) ow.2.1 ex1 with B1 | B1
  case inr =>
    exact spare (S' := C₁) (X := single Q.a₁ 2 ⊞ single Q.b₁ 2) ((B1.trans (Can.move Q.d₁r)).more fun v => by simp only [addBoard]; omega) O₂ T2 w₂ t₂
      (fun v h => ⟨(f1 v h).1, (f1 v h).2.1, c12 v h, (f1 v h).2.2⟩) fun v => by simp only [u, addBoard]; omega
  rcases gate_or_door Q.up Q.conn x₂C y₂C r₂ w₂ (fun h => (O₂ _ h).2.2.1 rfl) ow.1 (ne Q.d₂r) ow.2.2.1 ex2 with B2 | B2
  case inr =>
    exact spare (S' := C₂) (X := single Q.a₂ 2 ⊞ single Q.b₂ 2) ((B2.trans (Can.move Q.d₂r)).more fun v => by simp only [addBoard]; omega) O₁ T1 w₁ t₁
      (fun v h => ⟨(f2 v h).1, (f2 v h).2.1, c21 v h, (f2 v h).2.2⟩) fun v => by simp only [u, addBoard]; omega
  -- three arrivals at the gate finish through the outlet
  have five : ∀ {A B C : V → Prop} {x : V} {X Y : Board V}, Can G (onSet (fun v => T v ∨ A v) ⊞ single w 4 ⊞ single x 2) (single r 2) →
      Can G (onSet B ⊞ X) (single w 2) → Can G (onSet C ⊞ Y) (single w 1) → (∀ v, A v → Q.O v ∧ ¬ B v ∧ ¬ C v ∧ v ≠ w) →
      (∀ v, B v → Q.O v ∧ ¬ T v ∧ ¬ C v ∧ v ≠ w) → (∀ v, C v → Q.O v ∧ ¬ T v ∧ v ≠ w) →
      (∀ v, X v + Y v + single x 2 v ≤ Q.u v) → Delivers G E r 2 := fun {A B C x X Y} o b c hA hB hC le => by
    have s := (((b.add c).add (Can.refl (single w 1))).add (Can.refl (onSet (fun v => T v ∨ A v) ⊞ single x 2))).less
      (U := onSet (fun v => T v ∨ A v) ⊞ single w 4 ⊞ single x 2) fun v => by simp only [addBoard, single]; split <;> omega
    refine Q.play_one (S := Q.O) (U := Q.u) ((s.trans o).more fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    have := Q.pack4 (A := fun v => T v ∨ A v) (B := B) (C := C) (w := w) (fun v h => h.elim (TO v) fun h => (hA v h).1) (fun v h => (hB v h).1)
      (fun v h => (hC v h).1) ow (fun v h k => h.elim (hB v k).2.1 fun h => (hA v h).2.1 k) (fun v h k => h.elim (hC v k).2.1 fun h => (hA v h).2.2.1 k)
      (fun v h k => (hB v h).2.2.1 k) (fun h => h.elim Tw fun h => (hA _ h).2.2.2 rfl) (fun h => (hB _ h).2.2.2 rfl) (fun h => (hC _ h).2.2 rfl) v
    have := le v
    simp only [addBoard]; omega
  let C : Fin 3 → V → Prop := fun i => if i.val = 0 then C₁ else if i.val = 1 then C₂ else C₃
  let d : Fin 3 → V := fun i => if i.val = 0 then Q.d₁ else if i.val = 1 then Q.d₂ else Q.d₃
  let x : Fin 3 → V := fun i => if i.val = 0 then Q.a₁ else if i.val = 1 then Q.a₂ else Q.e
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hdoor : ∀ i, d i = Q.d₁ ∨ d i = Q.d₂ ∨ d i = Q.d₃ := by
    intro i; rcases all i with e | e | e <;> subst e
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have nd : ∀ v, Q.O v → ∀ j, v ≠ d j := fun v o j e => Q.notdoor o (by rw [e]; exact hdoor j)
  have loopOf : ∀ {C : V → Prop} {x d : V}, To G C x w → To G C x d → Way G C d w := fun ⟨t, j, tw⟩ ⟨t', j', td⟩ =>
    .step (G.symm tw) j.last (join_way (j.symm.trans j') td)
  have ownOf : ∀ {C : V → Prop} {x d : V}, To G C x d → Way G C d x := fun ⟨t', j', td⟩ => join_way j' td
  have hC : ∀ i v, C i v → C₁ v ∨ C₂ v ∨ C₃ v := by
    intro i v; rcases all i with e | e | e <;> subst e
    · exact .inl
    · exact fun h => .inr (.inl h)
    · exact fun h => .inr (.inr h)
  have nt : ∀ v, (C₁ v ∨ C₂ v ∨ C₃ v) → ¬ T v := fun v h k => h.elim (T1 v k) fun h => h.elim (T2 v k) (T3 v k)
  have far : ∀ a b, Q.O b → G.adj a b → a ≠ w → Q.O a → ¬ (C₁ a ∨ C₂ a ∨ C₃ a) → ¬ (C₁ b ∨ C₂ b ∨ C₃ b) := by
    rintro a b ob ab aw oa na (h | h | h)
    · rcases e₁ b a h (G.symm ab) with k | k | k
      · exact na (.inl k)
      · exact aw k
      · exact Q.notdoor oa k
    · rcases e₂ b a h (G.symm ab) with k | k | k
      · exact na (.inr (.inl k))
      · exact aw k
      · exact Q.notdoor oa k
    · rcases e₃ b a h (G.symm ab) with k | k | k
      · exact na (.inr (.inr k))
      · exact aw k
      · exact Q.notdoor oa k
  have sort : ∀ b, b ≠ w → T b ∨ (C₁ b ∨ C₂ b ∨ C₃ b) ∨ b = r ∨ ∃ j, b = d j := fun b bw => by
    by_cases ob : Q.O b
    · by_cases k : C₁ b ∨ C₂ b ∨ C₃ b
      · exact .inr (.inl k)
      · exact .inl ((hT b).2 ⟨ob, fun h => k (.inl h), fun h => k (.inr (.inl h)), fun h => k (.inr (.inr h)), bw⟩)
    · refine .inr (.inr (Classical.byContradiction fun no => ob ⟨fun e => no (.inl e), fun e => no (.inr ⟨0, e⟩), fun e => no (.inr ⟨1, e⟩), fun e => no (.inr ⟨2, e⟩)⟩))
  obtain ⟨i, out⟩ := outlet (G := G) (r := r) Q.up (T := T) (C := C) (d := d) (x := x) (w := w) (fun i => dor (hdoor i))
    (by intro i; rcases all i with e | e | e <;> subst e; exact x₁C; exact x₂C; exact x₃C) ow.1 (nd w ow)
    (by
      intro i j; rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e' <;> intro q
      · rfl
      · exact absurd q Q.d₁₂
      · exact absurd q Q.d₁₃
      · exact absurd q.symm Q.d₁₂
      · rfl
      · exact absurd q Q.d₂₃
      · exact absurd q.symm Q.d₁₃
      · exact absurd q.symm Q.d₂₃
      · rfl)
    (by
      intro i v h
      have o : Q.O v ∧ v ≠ w := (hC i v h).elim (fun h => ⟨O₁ v h, fun e => w₁ (e ▸ h)⟩) fun h => h.elim (fun h => ⟨O₂ v h, fun e => w₂ (e ▸ h)⟩) fun h => ⟨O₃ v h, fun e => w₃ (e ▸ h)⟩
      refine ⟨o.1.1, o.2, nd v o.1, nt v (hC i v h), fun j k => ?_⟩
      rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e'
      · rfl
      · exact (c12 v h k).elim
      · exact (c13 v h k).elim
      · exact (c21 v h k).elim
      · rfl
      · exact (c23 v h k).elim
      · exact (c31 v h k).elim
      · exact (c32 v h k).elim
      · rfl)
    (fun v h => ⟨(TO v h).1, fun e => Tw (e ▸ h), nd v (TO v h)⟩)
    (by
      intro i; rcases all i with e | e | e <;> subst e
      · exact ex1
      · exact ex2
      · exact ex3)
    (fun a b h ab => by
      by_cases bw : b = w
      · exact .inr (.inl bw)
      · rcases sort b bw with k | k | k
        · exact .inl k
        · by_cases ob : Q.O b
          · exact absurd k (far a b ob ab (fun e => Tw (e ▸ h)) (TO a h) fun q => nt a q h)
          · exact absurd (k.elim (O₁ b) fun k => k.elim (O₂ b) (O₃ b)) ob
        · exact .inr (.inr k))
    (fun b wb => by
      rcases sort b (fun e => G.irrefl _ (e ▸ wb)) with k | k | k
      · exact .inl k
      · refine .inr (.inl ?_)
        rcases k with k | k | k
        · exact ⟨0, k⟩
        · exact ⟨1, k⟩
        · exact ⟨2, k⟩
      · exact .inr (.inr k))
    lane
    (by
      intro i; rcases all i with e | e | e <;> subst e
      · exact loopOf t₁ D1
      · exact loopOf t₂ D2
      · exact loopOf t₃ D3)
    (by
      intro i; rcases all i with e | e | e <;> subst e
      · exact ownOf D1
      · exact ownOf D2
      · exact ownOf D3)
  have B1' : Can G (onSet C₁ ⊞ (single Q.a₁ 2 ⊞ single Q.b₁ 2)) (single w 2) := B1.more fun v => by simp only [addBoard]; omega
  have B2' : Can G (onSet C₂ ⊞ (single Q.a₂ 2 ⊞ single Q.b₂ 2)) (single w 2) := B2.more fun v => by simp only [addBoard]; omega
  rcases all i with e | e | e <;> subst e
  · exact five (A := C₁) (B := C₂) (C := C₃) (x := Q.a₁) out B2' (snd w₃ t₃) (fun v h => ⟨O₁ v h, c12 v h, c13 v h, (f1 v h).2.2⟩)
      (fun v h => ⟨O₂ v h, (f2 v h).2.1, c23 v h, (f2 v h).2.2⟩) f3 fun v => by simp only [u, addBoard]; omega
  · exact five (A := C₂) (B := C₁) (C := C₃) (x := Q.a₂) out B1' (snd w₃ t₃) (fun v h => ⟨O₂ v h, c21 v h, c23 v h, (f2 v h).2.2⟩)
      (fun v h => ⟨O₁ v h, (f1 v h).2.1, c13 v h, (f1 v h).2.2⟩) f3 fun v => by simp only [u, addBoard]; omega
  · exact five (A := C₃) (B := C₁) (C := C₂) (x := Q.e) out B1' (snd w₂ t₂) (fun v h => ⟨O₃ v h, c31 v h, c32 v h, (f3 v h).2.2⟩)
      (fun v h => ⟨O₁ v h, (f1 v h).2.1, c12 v h, (f1 v h).2.2⟩) f2 fun v => by simp only [u, addBoard]; omega

theorem Pocket.back {Q : Quint G r E} {W : V → Prop} {y : V} (P : Q.Pocket W y) : Q.swap.swap.Pocket W y :=
  ⟨fun v k => Q.swap.swap_O.2 (Q.swap_O.2 (P.sub v k)), P.h₁', P.a₂', P.b₂', P.e', ⟨Q.swap.swap_O.2 (Q.swap_O.2 P.y'.1), P.y'.2⟩, P.touch, P.ex⟩

/-- **One common gate.** -/
theorem gate_wins {W W' : V → Prop} {w : V} (P : Q.Pocket W w) (P' : Q.swap.Pocket W' w) : Delivers G E r 2 ∨ Q.NoWay := by
  by_cases e : Q.h₁ = w
  · subst e; exact Q.gate_hub P P'
  · by_cases e' : Q.h₂ = w
    · subst e'; exact (Q.swap.gate_hub P' P.back).imp id NoWay.swap
    · exact Q.gate_inner P P' e e'

/-- **Two wins, or no way to the root at all.** -/
theorem wins_or_noway : Delivers G E r 2 ∨ Q.NoWay := by
  rcases Q.one_gate with h | h | h | ⟨W, W', w, P, P'⟩
  · exact .inl h
  · exact .inr h
  · exact .inl (Q.alone_wins h)
  · exact Q.gate_wins P P'

end Quint
end Seven
#print axioms Seven.Quint.gate_wins
#print axioms Seven.Quint.wins_or_noway
