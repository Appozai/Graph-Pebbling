import SevenQuintStar

/-! # The region whose exits are hubs: a lane or a crossing wins

    `Quint.lane_win`: region with exits `h₁, h₂, h₃` holding `e` and a pair of each full group, and a clean lane from a hub to `r`.
    `Quint.cross_win`: the same with two disjoint ways from `h₁` and `h₃` to one door. -/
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

/-- The last visit of a way to `H`. -/
theorem way_last_in {S H : V → Prop} {a b : V} (w : Way G S b a) :
    Way G (fun v => S v ∧ ¬ H v) b a ∨ ∃ f, H f ∧ S f ∧ Way G (fun v => S v ∧ ¬ H v) b f := by
  induction w with
  | edge e => exact .inl (.edge e)
  | @step a c e s _ ih =>
    rcases ih with h | h
    · by_cases k : H c
      · exact .inr ⟨c, k, s, h⟩
      · exact .inl (.step e ⟨s, k⟩ h)
    · exact .inr h

namespace Quint
variable {E : Board V} (Q : Quint G r E)

def Hub (v : V) : Prop := v = Q.h₁ ∨ v = Q.h₂ ∨ v = Q.h₃

/-- A region of odd sites whose exits are hubs. -/
structure Pen (R : V → Prop) : Prop where
  r' : ¬ R r
  d' : ¬ R Q.d₁ ∧ ¬ R Q.d₂ ∧ ¬ R Q.d₃
  h₁' : ¬ R Q.h₁
  h₂' : ¬ R Q.h₂
  h₃' : ¬ R Q.h₃
  ex : ∀ a b, R a → G.adj a b → ¬ R b → Q.Hub b

theorem Pen.swap {Q : Quint G r E} {R : V → Prop} (P : Q.Pen R) : Q.swap.Pen R :=
  ⟨P.r', ⟨P.d'.2.1, P.d'.1, P.d'.2.2⟩, P.h₂', P.h₁', P.h₃', fun a b h k l => by
    rcases P.ex a b h k l with e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e)⟩

theorem swap_O {v : V} : Q.swap.O v ↔ Q.O v := ⟨fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩⟩

theorem hubO {v : V} (h : Q.Hub v) : Q.O v := by
  rcases h with e | e | e <;> subst e
  · exact Q.Oh₁
  · exact Q.Oh₂
  · exact Q.Oh₃

/-- `x` gets to `h` inside `R`. -/
def To (G : Graph V) (R : V → Prop) (x h : V) : Prop := ∃ t, Join G R x t ∧ G.adj t h

/-- A clean set: odd sites outside `R` that are not hubs. -/
def Clean (R S : V → Prop) : Prop := ∀ v, S v → Q.O v ∧ ¬ R v ∧ ¬ Q.Hub v

theorem Clean.swap {Q : Quint G r E} {R S : V → Prop} (c : Q.Clean R S) : Q.swap.Clean R S := fun v s =>
  ⟨Q.swap_O.2 (c v s).1, (c v s).2.1, fun h => (c v s).2.2 (by
    rcases h with e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e))⟩

/-- The part of `R` around `x`, when it misses one of the hubs. -/
theorem part_ex {R : V → Prop} (P : Q.Pen R) {x h : V} (hx : R x) (no : ¬ To G R x h) :
    ∀ a b, Join G R x a → G.adj a b → ¬ Join G R x b → Q.Hub b ∧ b ≠ h := fun a b j ab n =>
  ⟨P.ex a b j.last ab fun k => n (j.tail ab k), fun e => no ⟨a, j, e ▸ ab⟩⟩

theorem pen_part {R : V → Prop} (P : Q.Pen R) {W : V → Prop} (sub : ∀ v, W v → R v) :
    ¬ W r ∧ (¬ W Q.d₁ ∧ ¬ W Q.d₂ ∧ ¬ W Q.d₃) ∧ ¬ W Q.h₁ ∧ ¬ W Q.h₂ ∧ ¬ W Q.h₃ :=
  ⟨fun h => P.r' (sub _ h), ⟨fun h => P.d'.1 (sub _ h), fun h => P.d'.2.1 (sub _ h), fun h => P.d'.2.2 (sub _ h)⟩,
    fun h => P.h₁' (sub _ h), fun h => P.h₂' (sub _ h), fun h => P.h₃' (sub _ h)⟩

/-- If neither the pair of group one nor `e` gets to `h₂`, the cut `h₁, h₃` wins. -/
theorem miss₂ {R : V → Prop} (P : Q.Pen R) {x₁ : V} (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁) (hx₁ : R x₁) (he : R Q.e)
    (n1 : ¬ To G R x₁ Q.h₂) (n2 : ¬ To G R Q.e Q.h₂) : Delivers G E r 2 := by
  obtain ⟨W, hW⟩ : ∃ W : V → Prop, ∀ v, W v ↔ Join G R x₁ v ∨ Join G R Q.e v := ⟨_, fun _ => Iff.rfl⟩
  have sub : ∀ v, W v → R v := fun v h => ((hW v).1 h).elim Join.last Join.last
  obtain ⟨p1, p2, p3, p4, p5⟩ := Q.pen_part P sub
  refine Q.cut13 p1 p2 p3 p5 (fun a b ha ab nb => ?_) g₁ ((hW _).2 (.inl (.refl hx₁))) ((hW _).2 (.inr (.refl he)))
  have key : Q.Hub b ∧ b ≠ Q.h₂ := by
    rcases (hW a).1 ha with h | h
    · exact Q.part_ex P hx₁ n1 a b h ab fun k => nb ((hW b).2 (.inl k))
    · exact Q.part_ex P he n2 a b h ab fun k => nb ((hW b).2 (.inr k))
  rcases key.1 with e | e | e
  · exact .inl e
  · exact absurd e key.2
  · exact .inr e

/-- A pair next to `h₁` takes the way from `h₁`; `x` helps group two at `h₂`. -/
theorem way1_hub2 {R S : V → Prop} (P : Q.Pen R) (c : Q.Clean R S) (lane : Way G S r Q.h₁) {x y : V} (yh : G.adj y Q.h₁)
    (to : To G R x Q.h₂) (le : ∀ v, single y 2 v + single x 2 v ≤ single Q.a₁ 2 v + single Q.b₁ 2 v + single Q.e 2 v) : Delivers G E r 2 := by
  obtain ⟨t, j, th⟩ := to
  have A := way_send (S := fun v => S v ∨ v = Q.h₁) (.step yh (.inr rfl) (lane.mono fun _ => .inl))
    (by rintro (s | e); exact (c r s).1.1 rfl; exact Q.Oh₁.1 e.symm)
  have B := hub_three Q.a₂h₂ Q.b₂h₂ Q.hd₂ Q.d₂r P.h₂' (join_send j th P.h₂')
  refine Q.play A B ?_ ?_ ?_ fun v => ?_
  · rintro v (s | e)
    · exact (c v s).1
    · exact e ▸ Q.Oh₁
  · rintro v (s | e)
    · exact Q.region_O P.r' P.d' s
    · exact e ▸ Q.Oh₂
  · rintro v (s | e) (s' | e')
    · exact (c v s).2.1 s'
    · exact (c v s).2.2 (.inr (.inl e'))
    · exact P.h₁' (e ▸ s')
    · exact Q.h₁₂ (e.symm.trans e')
  · have := le v; simp only [u, addBoard]; omega

/-- A pair next to `h₃`, or one that gets there, takes the way from `h₃`; `x` helps group one at `h₁`. -/
theorem way3_hub1 {R S : V → Prop} (P : Q.Pen R) (c : Q.Clean R S) (lane : Way G S r Q.h₃) {x : V}
    (to : To G R x Q.h₁) (le : ∀ v, single x 2 v ≤ single Q.a₂ 2 v + single Q.b₂ 2 v) : Delivers G E r 2 := by
  obtain ⟨t, j, th⟩ := to
  have A := way_send (S := fun v => S v ∨ v = Q.h₃) (.step Q.eh₃ (.inr rfl) (lane.mono fun _ => .inl))
    (by rintro (s | e); exact (c r s).1.1 rfl; exact Q.Oh₃.1 e.symm)
  have B := hub_three Q.a₁h₁ Q.b₁h₁ Q.hd₁ Q.d₁r P.h₁' (join_send j th P.h₁')
  refine Q.play A B ?_ ?_ ?_ fun v => ?_
  · rintro v (s | e)
    · exact (c v s).1
    · exact e ▸ Q.Oh₃
  · rintro v (s | e)
    · exact Q.region_O P.r' P.d' s
    · exact e ▸ Q.Oh₁
  · rintro v (s | e) (s' | e')
    · exact (c v s).2.1 s'
    · exact (c v s).2.2 (.inl e')
    · exact P.h₃' (e ▸ s')
    · exact Q.h₁₃ (e'.symm.trans e)
  · have := le v; simp only [u, addBoard]; omega

/-- **A clean lane from a hub wins.** -/
theorem lane_win {R S : V → Prop} (P : Q.Pen R) {x₁ x₂ z : V} (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁) (g₂ : x₂ = Q.a₂ ∨ x₂ = Q.b₂)
    (hx₁ : R x₁) (hx₂ : R x₂) (he : R Q.e) (hz : Q.Hub z) (c : Q.Clean R S) (lane : Way G S r z) : Delivers G E r 2 := by
  classical
  have m₂ : (To G R x₁ Q.h₂ ∨ To G R Q.e Q.h₂) ∨ Delivers G E r 2 := by
    by_cases p : To G R x₁ Q.h₂
    · exact .inl (.inl p)
    · by_cases q : To G R Q.e Q.h₂
      · exact .inl (.inr q)
      · exact .inr (Q.miss₂ P g₁ hx₁ he p q)
  have m₁ : (To G R x₂ Q.h₁ ∨ To G R Q.e Q.h₁) ∨ Delivers G E r 2 := by
    by_cases p : To G R x₂ Q.h₁
    · exact .inl (.inl p)
    · by_cases q : To G R Q.e Q.h₁
      · exact .inl (.inr q)
      · exact .inr (Q.swap.miss₂ P.swap g₂ hx₂ he p q)
  refine m₂.elim (fun m₂ => ?_) id
  refine m₁.elim (fun m₁ => ?_) id
  rcases hz with e | e | e <;> subst e
  · rcases m₂ with m | m
    · rcases g₁ with e | e <;> subst e
      · exact Q.way1_hub2 P c lane Q.b₁h₁ m fun v => by omega
      · exact Q.way1_hub2 P c lane Q.a₁h₁ m fun v => by omega
    · exact Q.way1_hub2 P c lane Q.a₁h₁ m fun v => by omega
  · rcases m₁ with m | m
    · rcases g₂ with e | e <;> subst e
      · exact Q.swap.way1_hub2 P.swap c.swap lane Q.b₂h₂ m fun v => by simp only [Quint.swap]; omega
      · exact Q.swap.way1_hub2 P.swap c.swap lane Q.a₂h₂ m fun v => by simp only [Quint.swap]; omega
    · exact Q.swap.way1_hub2 P.swap c.swap lane Q.a₂h₂ m fun v => by simp only [Quint.swap]; omega
  · by_cases p : To G R x₂ Q.h₁
    · exact Q.way3_hub1 P c lane p fun v => by rcases g₂ with e | e <;> subst e <;> omega
    · by_cases q : To G R x₁ Q.h₂
      · exact Q.swap.way3_hub1 P.swap c.swap lane q fun v => by rcases g₁ with e | e <;> subst e <;> simp only [Quint.swap] <;> omega
      · -- `e` helps at `h₁`; `x₂` takes the lane
        obtain ⟨t, j, th⟩ := m₁.resolve_left p
        have nj : ∀ v, Join G R Q.e v → Join G R x₂ v → False := fun v a b => p ⟨t, b.trans (a.symm.trans j), th⟩
        have ex2 := Q.part_ex P hx₂ p
        obtain ⟨p1, p2, p3, p4, p5⟩ := Q.pen_part P (W := Join G R x₂) fun v h => h.last
        obtain ⟨t', j', th'⟩ := cut_two_reach (u := Q.h₃) (v := Q.h₂) Q.conn (Join.refl hx₂) p1 Q.Oh₂.1 (fun a b h k l => by
          obtain ⟨h1, h2⟩ := ex2 a b h k l
          rcases h1 with e | e | e
          · exact absurd e h2
          · exact .inr e
          · exact .inl e)
        have je : Join G (Join G R Q.e) Q.e t := j.in_comp (.refl he)
        have ne1 : ¬ Join G R Q.e Q.h₁ := fun h => P.h₁' h.last
        have B := hub_three Q.a₁h₁ Q.b₁h₁ Q.hd₁ Q.d₁r ne1 (join_send je th ne1)
        obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ v, T v ↔ (Join G R x₂ v ∨ v = Q.h₃) ∨ S v := ⟨_, fun _ => Iff.rfl⟩
        obtain ⟨w, jw, wr⟩ := way_to_join (lane.mono fun v s => (hT v).2 (.inr s)) ((hT _).2 (.inl (.inr rfl)))
        have A : Can G (onSet T ⊞ single x₂ 2) (single r 1) := join_send
          ((((j'.mono fun v k => (hT v).2 (.inl (.inl k))).tail th' ((hT _).2 (.inl (.inr rfl)))).trans jw)) wr (fun h => by
            rcases (hT r).1 h with (k | e) | s
            · exact p1 k
            · exact Q.Oh₃.1 e.symm
            · exact (c r s).1.1 rfl)
        refine Q.play A B ?_ ?_ ?_ fun v => ?_
        · intro v h
          rcases (hT v).1 h with (k | e) | s
          · exact Q.region_O P.r' P.d' k.last
          · exact e ▸ Q.Oh₃
          · exact (c v s).1
        · rintro v (s | e)
          · exact Q.region_O P.r' P.d' s.last
          · exact e ▸ Q.Oh₁
        · rintro v h (s' | e') <;> rcases (hT v).1 h with (k | e) | s
          · exact nj v s' k
          · exact P.h₃' (e ▸ s'.last)
          · exact (c v s).2.1 s'.last
          · exact P.h₁' (e' ▸ k.last)
          · exact Q.h₁₃ (e'.symm.trans e)
          · exact (c v s).2.2 (.inl e')
        · rcases g₂ with e | e <;> subst e <;> simp only [u, addBoard] <;> omega

/-- **Two disjoint ways from `h₁` and `h₃` to one door win**, if a pair of group one gets to `h₂`. -/
theorem cross_win {R S T : V → Prop} (P : Q.Pen R) {x₁ d : V} (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁) (to : To G R x₁ Q.h₂)
    (c : Q.Clean R S) (c' : Q.Clean R T) (dis : ∀ v, S v → T v → False) (dr : G.adj d r) (nO : ¬ Q.O d)
    (w₁ : Way G S d Q.h₁) (w₃ : Way G T d Q.h₃) : Delivers G E r 2 := by
  obtain ⟨t, j, th⟩ := to
  have A3 := way_send (S := fun v => T v ∨ v = Q.h₃) (.step Q.eh₃ (.inr rfl) (w₃.mono fun _ => .inl))
    (by rintro (s | e); exact nO (c' d s).1; exact nO (e ▸ Q.Oh₃))
  have B := hub_three Q.a₂h₂ Q.b₂h₂ Q.hd₂ Q.d₂r P.h₂' (join_send j th P.h₂')
  have fin : ∀ y, G.adj y Q.h₁ → (∀ v, single y 2 v + single x₁ 2 v ≤ single Q.a₁ 2 v + single Q.b₁ 2 v) → Delivers G E r 2 := fun y yh le => by
    have A1 := way_send (S := fun v => S v ∨ v = Q.h₁) (.step yh (.inr rfl) (w₁.mono fun _ => .inl))
      (by rintro (s | e); exact nO (c d s).1; exact nO (e ▸ Q.Oh₁))
    have A := LeafFiveProof.can_join_door dr A1 A3
    have A' : Can G (onSet (fun v => (S v ∨ v = Q.h₁) ∨ (T v ∨ v = Q.h₃)) ⊞ (single y 2 ⊞ single Q.e 2)) (single r 1) := by
      refine A.more fun v => ?_
      have h1 := dis v
      have h2 : S v → v ≠ Q.h₃ := fun s e => (c v s).2.2 (.inr (.inr e))
      have h3 : T v → v ≠ Q.h₁ := fun s e => (c' v s).2.2 (.inl e)
      have h4 : v = Q.h₁ → v ≠ Q.h₃ := fun e e' => Q.h₁₃ (e.symm.trans e')
      simp only [addBoard, onSet]
      by_cases s : S v <;> by_cases t : T v <;> by_cases e1 : v = Q.h₁ <;> by_cases e3 : v = Q.h₃ <;> simp_all <;> omega
    refine Q.play A' B ?_ ?_ ?_ fun v => ?_
    · rintro v ((s | e) | (s | e))
      · exact (c v s).1
      · exact e ▸ Q.Oh₁
      · exact (c' v s).1
      · exact e ▸ Q.Oh₃
    · rintro v (s | e)
      · exact Q.region_O P.r' P.d' s
      · exact e ▸ Q.Oh₂
    · rintro v ((s | e) | (s | e)) (s' | e')
      · exact (c v s).2.1 s'
      · exact (c v s).2.2 (.inr (.inl e'))
      · exact P.h₁' (e ▸ s')
      · exact Q.h₁₂ (e.symm.trans e')
      · exact (c' v s).2.1 s'
      · exact (c' v s).2.2 (.inr (.inl e'))
      · exact P.h₃' (e ▸ s')
      · exact Q.h₂₃ (e'.symm.trans e)
    · have := le v; simp only [u, addBoard]; omega
  rcases g₁ with e | e <;> subst e
  · exact fin _ Q.b₁h₁ fun v => by omega
  · exact fin _ Q.a₁h₁ fun v => by omega

end Quint
end Seven
#print axioms Seven.Quint.lane_win
#print axioms Seven.Quint.cross_win
