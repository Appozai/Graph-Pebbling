import SevenQuintNeck

/-! # Every region whose exits are the three hubs wins

    `Quint.cut123`: a region of odd sites with exits among `h₁, h₂, h₃`, holding `e` and one pair of each full group, gives two wins. -/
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

theorem join_way {S : V → Prop} {a v : V} (j : Join G S a v) : ∀ {b}, G.adj v b → Way G S b a := by
  induction j with
  | refl _ => exact fun h => .edge h
  | tail _ xy sy ih => exact fun h => (ih xy).snoc sy h

namespace Quint
variable {E : Board V} (Q : Quint G r E)

theorem hub_tail {R T : V → Prop} (P : Q.Pen R) (hT : ∀ v, T v → ¬ Q.Hub v) {a : V} (w : Way G T r a) :
    ¬ R a ∧ Way G (fun v => T v ∧ ¬ R v) r a := by
  induction w with
  | @edge a e => exact ⟨fun h => (Q.hubO (P.ex a r h e P.r')).1 rfl, .edge e⟩
  | @step a c e s _ ih => exact ⟨fun h => hT c s (P.ex a c h e ih.1), .step e ⟨s, ih.1⟩ ih.2⟩

/-- A clean lane from some hub to `r`. -/
def Lane (R : V → Prop) : Prop := ∃ S z, Q.Hub z ∧ Q.Clean R S ∧ Way G S r z

theorem lane_from {R S : V → Prop} (P : Q.Pen R) {z : V} (hz : Q.Hub z) (hS : ∀ v, S v → Q.O v) (w : Way G S r z) : Q.Lane R := by
  have key : ∀ f, Q.Hub f → Way G (fun v => S v ∧ ¬ Q.Hub v) r f → Q.Lane R := fun f hf w' =>
    ⟨_, f, hf, fun v s => ⟨hS v s.1.1, s.2, s.1.2⟩, (Q.hub_tail P (fun v s => s.2) w').2⟩
  rcases way_last_in (H := Q.Hub) w with h | ⟨f, hf, _, h⟩
  · exact key z hz h
  · exact key f hf h

/-- Two exits that are hubs give a clean lane. -/
theorem lane_two {R X : V → Prop} (P : Q.Pen R) (sub : ∀ v, X v → R v) {x h k : V} (hx : X x) (hh : Q.Hub h) (hk : Q.Hub k)
    (ex : ∀ a b, X a → G.adj a b → ¬ X b → b = h ∨ b = k) : Q.Lane R := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := Q.pen_part P sub
  have nh : ∀ z, Q.Hub z → ¬ X z := by rintro z (e | e | e) <;> subst e <;> assumption
  obtain ⟨z, hz, S, w, hS, _⟩ := Q.gate hx p1 p2 (nh _ hh) (nh _ hk) (Q.hubO hh) (Q.hubO hk) ex
  exact Q.lane_from P (hz.elim (fun e => e ▸ hh) fun e => e ▸ hk) (fun v s => (hS v s).1) w

theorem to_hub {R : V → Prop} (P : Q.Pen R) (nl : ¬ Q.Lane R) {x h : V} (hx : R x) (hh : Q.Hub h) : To G R x h := by
  refine Classical.byContradiction fun no => nl ?_
  have ex := Q.part_ex P hx no
  have go' : ∀ k l, Q.Hub k → Q.Hub l → (∀ b, Q.Hub b → b ≠ h → b = k ∨ b = l) → Q.Lane R := fun k l hk hl cov =>
    Q.lane_two P (X := Join G R x) (fun v j => j.last) (.refl hx) hk hl fun a b j ab n => cov b (ex a b j ab n).1 (ex a b j ab n).2
  rcases hh with e | e | e
  · exact go' Q.h₂ Q.h₃ (.inr (.inl rfl)) (.inr (.inr rfl)) fun b hb n => hb.elim (fun k => absurd (k.trans e.symm) n) id
  · exact go' Q.h₁ Q.h₃ (.inl rfl) (.inr (.inr rfl)) fun b hb n => hb.elim .inl fun k => k.elim (fun k => absurd (k.trans e.symm) n) .inr
  · exact go' Q.h₁ Q.h₂ (.inl rfl) (.inr (.inl rfl)) fun b hb n => hb.elim .inl fun k => k.elim .inr fun k => absurd (k.trans e.symm) n

/-- Three arrivals at `h₃`, and the other pairs of the two full groups meet at `d₁`. -/
theorem star_win {R : V → Prop} (P : Q.Pen R) {x₁ x₂ : V} (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁) (g₂ : x₂ = Q.a₂ ∨ x₂ = Q.b₂)
    (arr : Can G (onSet R ⊞ single x₁ 2 ⊞ single x₂ 2) (single Q.h₃ 2)) (c : Q.Cross R Q.h₂ Q.d₁) : Delivers G E r 2 := by
  obtain ⟨S, w, hS⟩ := c.way
  have cl : Q.Clean R S := fun v s => (hS v s).1
  have four : Can G (single Q.h₃ 4) (single r 1) := Can.deliver.2 (hub_four_delivers Q.hd₃ Q.d₃r)
  have A : Can G (onSet (fun v => R v ∨ v = Q.h₃) ⊞ (single x₁ 2 ⊞ single x₂ 2 ⊞ single Q.e 2)) (single r 1) := by
    refine (((arr.add (Can.move Q.eh₃)).add (Can.refl (G := G) (single Q.h₃ 1))).more fun v => ?_).less (fun v => ?_) |>.trans four
    · have := P.h₃'
      simp only [addBoard, onSet, single]
      by_cases e : v = Q.h₃
      · subst e; simp [this]; omega
      · by_cases t : R v <;> simp [e, t] <;> omega
    · by_cases e : v = Q.h₃ <;> simp [addBoard, single, e]
  have fin : ∀ y z, G.adj y Q.h₁ → G.adj z Q.h₂ → (∀ v, single y 2 v + single x₁ 2 v ≤ single Q.a₁ 2 v + single Q.b₁ 2 v) →
      (∀ v, single z 2 v + single x₂ 2 v ≤ single Q.a₂ 2 v + single Q.b₂ 2 v) → Delivers G E r 2 := fun y z yh zh l1 l2 => by
    have B1 := way_send (S := fun v => v = Q.h₁) (.step yh rfl (.edge Q.hd₁)) (fun e => Q.Oh₁.2.1 e.symm)
    have B2 := way_send (S := fun v => S v ∨ v = Q.h₂) (.step zh (.inr rfl) (w.mono fun _ => .inl))
      (by rintro (s | e); exact (cl _ s).1.2.1 rfl; exact Q.Oh₂.2.1 e.symm)
    have B : Can G (onSet (fun v => v = Q.h₁ ∨ (S v ∨ v = Q.h₂)) ⊞ (single y 2 ⊞ single z 2)) (single r 1) := by
      refine (LeafFiveProof.can_join_door Q.d₁r B1 B2).more fun v => ?_
      have h1 : S v → v ≠ Q.h₁ := fun s e => (cl v s).2.2 (.inl e)
      have h2 : v = Q.h₁ → v ≠ Q.h₂ := fun e e' => Q.h₁₂ (e.symm.trans e')
      simp only [addBoard, onSet]
      by_cases s : S v <;> by_cases e1 : v = Q.h₁ <;> by_cases e2 : v = Q.h₂ <;> simp_all <;> omega
    refine Q.play A B ?_ ?_ ?_ fun v => ?_
    · rintro v (s | e)
      · exact Q.region_O P.r' P.d' s
      · exact e ▸ Q.Oh₃
    · rintro v (e | s | e)
      · exact e ▸ Q.Oh₁
      · exact (cl v s).1
      · exact e ▸ Q.Oh₂
    · rintro v (s | e) (e' | s' | e')
      · exact P.h₁' (e' ▸ s)
      · exact (cl v s').2.1 s
      · exact P.h₂' (e' ▸ s)
      · exact Q.h₁₃ (e'.symm.trans e)
      · exact (cl v s').2.2 (.inr (.inr e))
      · exact Q.h₂₃ (e'.symm.trans e)
    · have := l1 v; have := l2 v; simp only [u, addBoard]; omega
  rcases g₁ with e | e <;> rcases g₂ with e' | e' <;> subst e <;> subst e'
  · exact fin _ _ Q.b₁h₁ Q.b₂h₂ (fun v => by omega) fun v => by omega
  · exact fin _ _ Q.b₁h₁ Q.a₂h₂ (fun v => by omega) fun v => by omega
  · exact fin _ _ Q.a₁h₁ Q.b₂h₂ (fun v => by omega) fun v => by omega
  · exact fin _ _ Q.a₁h₁ Q.a₂h₂ (fun v => by omega) fun v => by omega

theorem Cross.swap {Q : Quint G r E} {R : V → Prop} {h d : V} (c : Q.Cross R h d) : Q.swap.Cross R h d := by
  have m : ∀ v, Q.Mid R v → Q.swap.Mid R v := fun v k => ⟨Q.swap_O.2 k.1, k.2.1, fun h => k.2.2 (by
    rcases h with e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e))⟩
  rcases c with a | ⟨v, hv, mv, w, j, wd⟩
  · exact .inl a
  · exact .inr ⟨v, hv, m v mv, w, j.mono m, wd⟩

/-- With no lane, some hub crosses to the door of another. -/
theorem some_cross {R : V → Prop} (P : Q.Pen R) (nl : ¬ Q.Lane R) {x : V} (hx : R x) :
    (Q.Cross R Q.h₃ Q.d₁ ∨ Q.Cross R Q.h₃ Q.d₂ ∨ Q.Cross R Q.h₁ Q.d₃ ∨ Q.Cross R Q.h₂ Q.d₃) ∨ Q.Cross R Q.h₁ Q.d₂ ∨ Q.Cross R Q.h₂ Q.d₁ := by
  let h : Fin 3 → V := fun i => if i.val = 0 then Q.h₁ else if i.val = 1 then Q.h₂ else Q.h₃
  let d : Fin 3 → V := fun i => if i.val = 0 then Q.d₁ else if i.val = 1 then Q.d₂ else Q.d₃
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hh : ∀ i, Q.Hub (h i) := by
    intro i; rcases all i with e | e | e <;> subst e
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have ho := fun i => Q.hubO (hh i)
  have hd : ∀ v, Q.O v → ∀ i, v ≠ d i := by
    intro v o i; rcases all i with e | e | e <;> subst e
    · exact o.2.1
    · exact o.2.2.1
    · exact o.2.2.2
  have od : ∀ v, v ≠ r → (∀ i, v ≠ d i) → Q.O v := fun v a b => ⟨a, b 0, b 1, b 2⟩
  have hub : ∀ v, Q.Hub v → ∃ i, v = h i := by
    rintro v (e | e | e)
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  have dr : ∀ i, d i ≠ r := by
    intro i e
    have q : G.adj (d i) r := by
      rcases all i with e | e | e <;> subst e
      · exact Q.d₁r
      · exact Q.d₂r
      · exact Q.d₃r
    rw [e] at q; exact G.irrefl _ q
  have dR : ∀ i, ¬ R (d i) := by
    intro i; rcases all i with e | e | e <;> subst e
    · exact P.d'.1
    · exact P.d'.2.1
    · exact P.d'.2.2
  have hR : ∀ i, ¬ R (h i) := by
    intro i; rcases all i with e | e | e <;> subst e
    · exact P.h₁'
    · exact P.h₂'
    · exact P.h₃'
  have inj : ∀ i j, h i = h j → i = j := by
    intro i j
    rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e' <;> intro q
    · rfl
    · exact absurd q Q.h₁₂
    · exact absurd q Q.h₁₃
    · exact absurd q.symm Q.h₁₂
    · rfl
    · exact absurd q Q.h₂₃
    · exact absurd q.symm Q.h₁₃
    · exact absurd q.symm Q.h₂₃
    · rfl
  rcases three_hubs_escape Q.up hx P.r' h d hR (fun i => (ho i).1) dr dR (fun i j => hd _ (ho i) j) inj
      (fun u v a b c => hub v (P.ex u v a b c)) with ⟨i, u, j, ur⟩ | ⟨i, j, ji, c⟩
  · exact absurd (Q.lane_from P (hh i) (fun v s => od v s.1 s.2.2) (join_way j ur)) nl
  · have c' : Q.Cross R (h j) (d i) := by
      rcases c with a | ⟨u, w, a, jj, wd⟩
      · exact .inl a
      · have m : ∀ v, ((v ≠ r ∧ ¬ R v ∧ ∀ l, v ≠ d l) ∧ ∀ l, v ≠ h l) → Q.Mid R v := fun v k =>
          ⟨od v k.1.1 k.1.2.2, k.1.2.1, fun hv => (hub v hv).elim fun l e => k.2 l e⟩
        have jj' := jj.mono m
        exact .inr ⟨u, a, jj'.symm.last, w, jj', wd⟩
    rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e'
    · exact absurd rfl ji
    · exact .inr (.inr c')
    · exact .inl (.inl c')
    · exact .inr (.inl c')
    · exact absurd rfl ji
    · exact .inl (.inr (.inl c'))
    · exact .inl (.inr (.inr (.inl c')))
    · exact .inl (.inr (.inr (.inr c')))
    · exact absurd rfl ji

/-- **The cut at the three hubs.** -/
theorem cut123 {R : V → Prop} (P : Q.Pen R) {x₁ x₂ : V} (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁) (g₂ : x₂ = Q.a₂ ∨ x₂ = Q.b₂)
    (hx₁ : R x₁) (hx₂ : R x₂) (he : R Q.e) : Delivers G E r 2 := by
  classical
  by_cases L : Q.Lane R
  · obtain ⟨S, z, hz, c, w⟩ := L
    exact Q.lane_win P g₁ g₂ hx₁ hx₂ he hz c w
  have t12 := Q.to_hub P L hx₁ (h := Q.h₂) (.inr (.inl rfl))
  have t21 := Q.to_hub P L hx₂ (h := Q.h₁) (.inl rfl)
  have empty : Q.Clean R (fun _ => False) := fun _ h => h.elim
  by_cases c31 : Q.Cross R Q.h₃ Q.d₁
  · obtain ⟨S, w, hS⟩ := c31.way
    exact Q.cross_win P g₁ t12 empty (fun v s => (hS v s).1) (fun _ h _ => h.elim) Q.d₁r (fun o => o.2.1 rfl) (.edge Q.hd₁) w
  by_cases c13 : Q.Cross R Q.h₁ Q.d₃
  · obtain ⟨S, w, hS⟩ := c13.way
    exact Q.cross_win P g₁ t12 (fun v s => (hS v s).1) empty (fun _ _ h => h.elim) Q.d₃r (fun o => o.2.2.2 rfl) w (.edge Q.hd₃)
  by_cases c32 : Q.Cross R Q.h₃ Q.d₂
  · obtain ⟨S, w, hS⟩ := c32.way
    exact Q.swap.cross_win P.swap g₂ t21 (S := fun _ => False) (T := S) (fun _ h => h.elim) (Clean.swap fun v s => (hS v s).1)
      (fun _ h _ => h.elim) Q.d₂r (fun o => o.2.1 rfl) (.edge Q.hd₂) w
  by_cases c23 : Q.Cross R Q.h₂ Q.d₃
  · obtain ⟨S, w, hS⟩ := c23.way
    exact Q.swap.cross_win P.swap g₂ t21 (S := S) (T := fun _ => False) (Clean.swap fun v s => (hS v s).1) (fun _ h => h.elim)
      (fun _ _ h => h.elim) Q.d₃r (fun o => o.2.2.2 rfl) w (.edge Q.hd₃)
  have cr := (Q.some_cross P L hx₁).resolve_left fun h => h.elim c31 fun h => h.elim c32 fun h => h.elim c13 c23
  rcases reach_two_or_cut hx₁ hx₂ P.h₃' with arr | ⟨X, sub, not3, small⟩
  · rcases cr with c | c
    · exact Q.swap.star_win P.swap g₂ g₁ (arr.more fun v => by simp only [addBoard]; omega) c.swap
    · exact Q.star_win P g₁ g₂ arr c
  · exfalso
    have exh : ∀ a b, X a → G.adj a b → ¬ X b → Shell G R X b ∨ b = Q.h₁ ∨ b = Q.h₂ := fun a b xa ab nb => by
      by_cases rb : R b
      · exact .inl ⟨nb, rb, a, xa, ab⟩
      · rcases P.ex a b (sub a xa) ab rb with e | e | e
        · exact .inr (.inl e)
        · exact .inr (.inr e)
        · exact absurd e (not3 a b xa ab)
    have none : ∀ x, X x → (∀ w, ¬ Shell G R X w) → False := fun x hx no =>
      L (Q.lane_two P sub hx (.inl rfl) (.inr (.inl rfl)) fun a b xa ab nb => (exh a b xa ab nb).resolve_left (no b))
    rcases small with ⟨xa, xb, one⟩ | ⟨xa, zero⟩
    · by_cases ys : ∃ y, Shell G R X y
      · obtain ⟨y, hy⟩ := ys
        refine Q.neck P sub xa hy.2.1 hy.1 (fun a b xa ab nb => ?_) (fun v wv nv vr => L ?_) c31 c32 c13 c23
        · rcases exh a b xa ab nb with h | h | h
          · exact .inr (.inr (sites_only one hy h))
          · exact .inl h
          · exact .inr (.inl h)
        · rcases wv with h | ⟨z, hz, j⟩
          · exact absurd h nv
          · exact Q.lane_from P hz (fun v s => s.1) (join_way j vr)
      · exact none _ xa fun w h => ys ⟨w, h⟩
    · have no : ∀ w, ¬ Shell G R X w := fun w h => by
        have := sites_drop (G := G) (p := Shell G R X) h; omega
      rcases xa with xa | xa
      · exact none _ xa no
      · exact none _ xa no

end Quint
end Seven
#print axioms Seven.Quint.cut123
