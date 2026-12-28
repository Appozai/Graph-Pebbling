import SevenQuintInner

/-! # No way to the root: two bare sets win

    `Quint.Bare K I`: a part `I` of the shut set `K` that touches no door.
    `Quint.three_exits`: it has at least three odd exits.
    `Quint.two_nuts`: a bare set with `e` and a unit of group one, and a bare set with `e` and a unit of group two, each with
    at most three exits: two wins. -/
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

/-- The odd exits of `W`. -/
def ORim (W : V → Prop) (v : V) : Prop := Q.O v ∧ ¬ W v ∧ ∃ u, W u ∧ G.adj u v

theorem rim_uncross (A B : V → Prop) : sites G (Q.ORim fun v => A v ∧ B v) + sites G (Q.ORim fun v => A v ∨ B v) ≤
    sites G (Q.ORim A) + sites G (Q.ORim B) := by
  classical
  unfold sites
  rw [← total_add, ← total_add]
  refine total_le_total fun v _ => ?_
  have h1 : Q.ORim (fun v => A v ∧ B v) v → Q.ORim A v ∨ Q.ORim B v := fun ⟨o, n, u, hu, uv⟩ => by
    by_cases a : A v
    · exact .inr ⟨o, fun b => n ⟨a, b⟩, u, hu.2, uv⟩
    · exact .inl ⟨o, a, u, hu.1, uv⟩
  have h2 : Q.ORim (fun v => A v ∨ B v) v → Q.ORim A v ∨ Q.ORim B v := fun ⟨o, n, u, hu, uv⟩ =>
    hu.elim (fun hu => .inl ⟨o, fun a => n (.inl a), u, hu, uv⟩) fun hu => .inr ⟨o, fun b => n (.inr b), u, hu, uv⟩
  have h3 : Q.ORim (fun v => A v ∧ B v) v → Q.ORim (fun v => A v ∨ B v) v → Q.ORim A v ∧ Q.ORim B v := fun ⟨o, _, u, hu, uv⟩ ⟨_, n, _⟩ =>
    ⟨⟨o, fun a => n (.inl a), u, hu.1, uv⟩, ⟨o, fun b => n (.inr b), u, hu.2, uv⟩⟩
  by_cases a : Q.ORim (fun v => A v ∧ B v) v <;> by_cases b : Q.ORim (fun v => A v ∨ B v) v <;>
    by_cases c : Q.ORim A v <;> by_cases d : Q.ORim B v <;> simp only [a, b, c, d, if_true, if_false] <;> first | omega | (simp [a, b, c, d] at h1 h2 h3)

/-- `I` lies in `K` and touches no door. -/
structure Bare (K I : V → Prop) : Prop where
  sub : ∀ v, I v → K v
  ex : ∀ a b, I a → G.adj a b → Q.O b

variable {Q}
theorem Shut.no_lane {K S : V → Prop} (C : Q.Shut K) {z : V} (hz : K z) (sO : ∀ v, S v → Q.O v) (w : Way G S r z) : False := by
  obtain ⟨b, nb, c, a, ha, ab⟩ := way_exit (fun h => (C.sub _ h).1 rfl) hz w
  rcases C.ex a b ha ab with h | h | h | h
  · exact nb h
  all_goals
    rcases c with c | c
    · have q := h.symm.trans c
      first
        | (have p := Q.d₁r; rw [q] at p; exact G.irrefl _ p)
        | (have p := Q.d₂r; rw [q] at p; exact G.irrefl _ p)
        | (have p := Q.d₃r; rw [q] at p; exact G.irrefl _ p)
    · first
        | exact Q.notdoor (sO b c) (.inl h)
        | exact Q.notdoor (sO b c) (.inr (.inl h))
        | exact Q.notdoor (sO b c) (.inr (.inr h))

/-- **A bare set has three odd exits.** -/
theorem Shut.three_exits {K I : V → Prop} (C : Q.Shut K) (B : Q.Bare K I) {x : V} (hx : I x) : 3 ≤ sites G (Q.ORim I) := by
  classical
  refine Classical.byContradiction fun few => ?_
  have d₁r' : Q.d₁ ≠ r := fun e => by have q := Q.d₁r; rw [e] at q; exact G.irrefl _ q
  have IO : ∀ v, I v → Q.O v := fun v h => C.sub v (B.sub v h)
  have Ir : ¬ I r := fun h => (IO _ h).1 rfl
  obtain ⟨a, h, ha, nh, ah, _⟩ := cutless_of_two (r := r) Q.conn I Q.d₁ d₁r' ⟨x, hx⟩ Ir (fun _ _ => id)
  have rh : Q.ORim I h := ⟨B.ex a h ha ah, nh, a, ha, ah⟩
  have dr := sites_drop (G := G) (p := Q.ORim I) rh
  obtain ⟨k, rk, all⟩ : ∃ k, Q.ORim I k ∧ ∀ b, Q.ORim I b → b = h ∨ b = k := by
    by_cases q : ∃ k, Q.ORim I k ∧ k ≠ h
    · obtain ⟨k, hk, kh⟩ := q
      refine ⟨k, hk, fun b hb => ?_⟩
      by_cases bh : b = h
      · exact .inl bh
      · exact .inr (sites_only (G := G) (p := fun v => Q.ORim I v ∧ v ≠ h) (by omega) ⟨hk, kh⟩ ⟨hb, bh⟩)
    · exact ⟨h, rh, fun b hb => .inl (Classical.byContradiction fun bh => q ⟨b, hb, bh⟩)⟩
  obtain ⟨z, hz, S, w, hS, _⟩ := Q.gate hx Ir ⟨fun h => (IO _ h).2.1 rfl, fun h => (IO _ h).2.2.1 rfl, fun h => (IO _ h).2.2.2 rfl⟩ nh rk.2.1 rh.1 rk.1
    fun a b ha ab nb => all b ⟨B.ex a b ha ab, nb, a, ha, ab⟩
  have Kz : K z := by
    have : Q.ORim I z := hz.elim (fun e => e ▸ rh) fun e => e ▸ rk
    obtain ⟨o, _, u, hu, uz⟩ := this
    exact (C.ex u z (B.sub u hu) uz).resolve_right (Q.notdoor o)
  exact C.no_lane Kz (fun v h => (hS v h).1) w

theorem Bare.union {K A B : V → Prop} (a : Q.Bare K A) (b : Q.Bare K B) : Q.Bare K fun v => A v ∨ B v :=
  ⟨fun v h => h.elim (a.sub v) (b.sub v), fun x y h e => h.elim (fun h => a.ex x y h e) fun h => b.ex x y h e⟩
theorem Bare.inter {K A B : V → Prop} (a : Q.Bare K A) (b : Q.Bare K B) : Q.Bare K fun v => A v ∧ B v :=
  ⟨fun v h => a.sub v h.1, fun x y h e => a.ex x y h.1 e⟩
theorem Bare.no_hub {K I : V → Prop} (B : Q.Bare K I) : ¬ I Q.h₁ ∧ ¬ I Q.h₂ ∧ ¬ I Q.h₃ :=
  ⟨fun h => (B.ex _ _ h Q.hd₁).2.1 rfl, fun h => (B.ex _ _ h Q.hd₂).2.2.1 rfl, fun h => (B.ex _ _ h Q.hd₃).2.2.2 rfl⟩

/-- Two bare sets with a common site and at most three exits each: their union has at most three exits. -/
theorem Shut.join_bare {K A B : V → Prop} (C : Q.Shut K) (a : Q.Bare K A) (b : Q.Bare K B) {x : V} (hx : A x ∧ B x)
    (fa : sites G (Q.ORim A) ≤ 3) (fb : sites G (Q.ORim B) ≤ 3) : sites G (Q.ORim fun v => A v ∨ B v) ≤ 3 := by
  have h1 := Q.rim_uncross A B
  have h2 := C.three_exits (a.inter b) (x := x) hx
  omega

/-- **Two bare sets win.** -/
theorem Shut.two_nuts {K I I' : V → Prop} (C : Q.Shut K) (B : Q.Bare K I) (B' : Q.Bare K I') {x₁ x₂ : V}
    (g₁ : x₁ = Q.a₁ ∨ x₁ = Q.b₁) (g₂ : x₂ = Q.a₂ ∨ x₂ = Q.b₂) (h₂ : I x₂) (he : I Q.e) (h₁ : I' x₁) (he' : I' Q.e)
    (few : sites G (Q.ORim I) ≤ 3) (few' : sites G (Q.ORim I') ≤ 3) : Delivers G E r 2 := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : V → Prop, ∀ v, R v ↔ I v ∨ I' v := ⟨_, fun _ => Iff.rfl⟩
  have Re : R = fun v => I v ∨ I' v := funext fun v => propext (hR v)
  have BR : Q.Bare K R := Re ▸ B.union B'
  have fR : sites G (Q.ORim R) ≤ 3 := Re ▸ C.join_bare B B' ⟨he, he'⟩ few few'
  have nh := BR.no_hub
  have e₁ : Q.ORim R Q.h₁ := ⟨Q.Oh₁, nh.1, x₁, (hR _).2 (.inr h₁), by rcases g₁ with e | e <;> rw [e]; exact Q.a₁h₁; exact Q.b₁h₁⟩
  have e₂ : Q.ORim R Q.h₂ := ⟨Q.Oh₂, nh.2.1, x₂, (hR _).2 (.inl h₂), by rcases g₂ with e | e <;> rw [e]; exact Q.a₂h₂; exact Q.b₂h₂⟩
  have e₃ : Q.ORim R Q.h₃ := ⟨Q.Oh₃, nh.2.2, Q.e, (hR _).2 (.inl he), Q.eh₃⟩
  have RO : ∀ v, R v → Q.O v := fun v h => C.sub v (BR.sub v h)
  have d1 := sites_drop (G := G) (p := Q.ORim R) e₁
  have d2 := sites_drop (G := G) (p := fun v => Q.ORim R v ∧ v ≠ Q.h₁) (a := Q.h₂) ⟨e₂, fun e => Q.h₁₂ e.symm⟩
  have P : Q.Pen R := ⟨fun h => (RO _ h).1 rfl, ⟨fun h => (RO _ h).2.1 rfl, fun h => (RO _ h).2.2.1 rfl, fun h => (RO _ h).2.2.2 rfl⟩,
    nh.1, nh.2.1, nh.2.2, fun a b ha ab nb => by
      have rb : Q.ORim R b := ⟨BR.ex a b ha ab, nb, a, ha, ab⟩
      by_cases b1 : b = Q.h₁
      · exact .inl b1
      by_cases b2 : b = Q.h₂
      · exact .inr (.inl b2)
      exact .inr (.inr (sites_only (G := G) (p := fun v => (Q.ORim R v ∧ v ≠ Q.h₁) ∧ v ≠ Q.h₂) (by omega)
        ⟨⟨e₃, fun e => Q.h₁₃ e.symm⟩, fun e => Q.h₂₃ e.symm⟩ ⟨⟨rb, b1⟩, b2⟩))⟩
  exact Q.cut123 P g₁ g₂ ((hR _).2 (.inr h₁)) ((hR _).2 (.inl h₂)) ((hR _).2 (.inl he))

end Quint
end Seven
#print axioms Seven.Quint.Shut.three_exits
#print axioms Seven.Quint.Shut.two_nuts
