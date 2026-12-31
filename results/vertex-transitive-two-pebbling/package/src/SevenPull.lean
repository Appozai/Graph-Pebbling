import SevenConvoy
import SevenSidesEnd

/-! # A road into a centre limits its units
    `e` is an even site with an even neighbour `g` of the root. `units G r A B e` counts `e` twice and its tied pairs once.
    In every losing board, at any price and with any number of pairs:
    `units_le`: units + 4 min(1, A g) is at most 7;
    `pull_one`: at most 6, if a pair that is not tied to `e` has a road of odd sites to a tied pair;
    `pull_two`: at most 5, if a stack of five with a pebble of the root layer, not tied to `e`, has a road of solid sites to a tied pair.
    `two_quays`: so two centres that are joined by such a road are both short of units. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

theorem units_supply (e : V) : units G r A B e = 2 * (A e + B e / 2) + supply G A B (Tied G r B e) (fun _ _ => 0) (fun _ _ => 0) := by
  classical
  have z : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have z' : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  unfold units supply
  congr 1
  refine total_congr fun t _ => ?_
  by_cases h : Tied G r B e t
  · simp only [if_pos h,spare,z,z']; omega
  · simp only [if_neg h]

/-- An even site `e` with an even door `g`. -/
structure Quay (G : Graph V) (r : V) (B : Board V) (e g : V) : Prop where
  br : B r = 0
  ee : B e % 2 = 0
  er : e ≠ r
  eg : G.adj e g
  gr : G.adj g r
  og : B g % 2 = 0

namespace Quay
variable {e g : V}

theorem units_le (P : Quay G r B e g) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) : units G r A B e + 4 * min 1 (A g) ≤ 7 := by
  apply Classical.byContradiction; intro no
  rw [units_supply] at no
  exact bad (eight_units (T:=Tied G r B e) P.br P.ee P.er P.eg P.gr (fun t h => ⟨h.b,h.o,h.xe⟩) (fun h => by have := h.o; have := P.og; omega) (by omega))

theorem pull (P : Quay G r B e g) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x y : V} {S : V → Prop} {c : Nat}
    (Ty : Tied G r B e y) (Tx : ¬ Tied G r B e x) (xr : x ≠ r) (xe : x ≠ e) (xg : x ≠ g)
    (hx : 4 * c ≤ 2 * A x + B x + 2) (hx' : 2 * c + 2 ≤ A x + 2 * B x)
    (hs : ∀ v, S v → B v % 2 = 1 ∧ 2 * c ≤ 2 * A v + B v + 1 ∧ c + 1 ≤ A v + 2 * B v) (w : Way G S y x) (hc : c = 1 ∨ c = 2) :
    units G r A B e + 4 * min 1 (A g) + c ≤ 7 := by
  classical
  apply Classical.byContradiction; intro no
  rw [units_supply] at no
  -- the first tied pair on the road
  have first : ∃ y, Tied G r B e y ∧ Way G (fun v => S v ∧ ¬ Tied G r B e v) y x := by
    rcases w.meet (P:=fun v => S v ∧ Tied G r B e v) with q | ⟨z,⟨_,tz⟩,q⟩
    · exact ⟨y,Ty,q.mono fun v h => ⟨h.1,fun t => h.2 ⟨h.1,t⟩⟩⟩
    · exact ⟨z,tz,q.mono fun v h => ⟨h.1,fun t => h.2 ⟨h.1,t⟩⟩⟩
  obtain ⟨y,Ty,w⟩ := first
  obtain ⟨l,W⟩ := w.lane (fun q => Tx (q ▸ Ty))
  have key := fun (L : Arcs V) (h1 : ∀ a b, l a b ≤ L a b) (h2 : ∀ a b, 0 < L a b → 0 < l a b)
      (h3 : ∀ v, outOf G L v = c * outOf G l v) (h4 : ∀ v, into G L v = c * into G l v) =>
    bad (convoy_core (T:=Tied G r B e) (c:=c) P.br P.ee P.er P.eg P.gr P.og (fun t h => ⟨h.b,h.o,h.xe⟩) Ty Tx xr xe xg hx hx'
      (fun v h => ⟨h.2,hs v h.1⟩) W h1 h2 h3 h4 (by omega))
  rcases hc with q | q
  · subst q; exact key l (fun _ _ => Nat.le_refl _) (fun _ _ h => h) (fun _ => (Nat.one_mul _).symm) fun _ => (Nat.one_mul _).symm
  · subst q
    exact key (addArcs l l) (fun a b => by simp only [addArcs]; omega) (fun a b h => by simp only [addArcs] at h; omega)
      (fun v => by rw [outOf_addArcs]; omega) fun v => by rw [into_addArcs]; omega

/-- **A road of odd sites from another pair.** -/
theorem pull_one (P : Quay G r B e g) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x y : V} (Ty : Tied G r B e y) (Tx : ¬ Tied G r B e x)
    (xe : x ≠ e) (xg : x ≠ g) (px : 2 ≤ B x) (w : Way G (fun v => B v % 2 = 1) y x) : units G r A B e + 4 * min 1 (A g) ≤ 6 := by
  have := P.pull bad (c:=1) Ty Tx (fun q => by have := P.br; rw [q] at px; omega) xe xg (by omega) (by omega) (fun v h => ⟨h,by omega,by omega⟩) w (.inl rfl)
  omega

/-- **A road of solid sites from another stack.** -/
theorem pull_two (P : Quay G r B e g) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x y : V} (Ty : Tied G r B e y) (Tx : ¬ Tied G r B e x)
    (xe : x ≠ e) (xg : x ≠ g) (px : 4 ≤ B x) (ax : 1 ≤ A x) (w : Way G (fun v => 1 ≤ A v ∧ B v % 2 = 1) y x) :
    units G r A B e + 4 * min 1 (A g) ≤ 5 := by
  have := P.pull bad (c:=2) Ty Tx (fun q => by have := P.br; rw [q] at px; omega) xe xg (by omega) (by omega) (fun v h => ⟨h.2,by omega,by omega⟩) w (.inr rfl)
  omega
end Quay

/-- **Two centres.** Pairs tied to different centres are different, so a road from one side to the other limits both. -/
theorem two_quays {e f g h : V} (P : Quay G r B e g) (Q : Quay G r B f h) (ne : e ≠ f) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {x y : V} (Tx : Tied G r B f x) (Ty : Tied G r B e y) (w : Way G (fun v => B v % 2 = 1) y x) :
    units G r A B e + 4 * min 1 (A g) ≤ 6 ∧ units G r A B f + 4 * min 1 (A h) ≤ 6 ∧
      (Way G (fun v => 1 ≤ A v ∧ B v % 2 = 1) y x →
        (5 ≤ B x → 1 ≤ A x → units G r A B e + 4 * min 1 (A g) ≤ 5) ∧ (5 ≤ B y → 1 ≤ A y → units G r A B f + 4 * min 1 (A h) ≤ 5)) := by
  have odd : ∀ {v u : V}, B v % 2 = 1 → B u % 2 = 0 → v ≠ u := fun a b q => by rw [q] at a; omega
  have nx : ¬ Tied G r B e x := fun k => ne (Tx.only e k.xe P.ee)
  have ny : ¬ Tied G r B f y := fun k => ne (Ty.only f k.xe Q.ee).symm
  have px := Tx.b; have py := Ty.b
  exact ⟨P.pull_one bad Ty nx (odd Tx.o P.ee) (odd Tx.o P.og) (by omega) w,Q.pull_one bad Tx ny (odd Ty.o Q.ee) (odd Ty.o Q.og) (by omega) w.rev,
    fun solid => ⟨fun b a => P.pull_two bad Ty nx (odd Tx.o P.ee) (odd Tx.o P.og) (by omega) a solid,
      fun b a => Q.pull_two bad Tx ny (odd Ty.o Q.ee) (odd Ty.o Q.og) (by omega) a solid.rev⟩⟩
end Seven
#print axioms Seven.Quay.units_le
#print axioms Seven.Quay.pull_one
#print axioms Seven.Quay.pull_two
#print axioms Seven.two_quays
