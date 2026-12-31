import SevenUnits
import SevenCopies

/-! # The component law
    An odd component is a set of sites with an odd number of donor pebbles that are joined by such sites. A donor pair walks inside its
    odd component at no cost, on top of any play. So it can pay a pebble that was lent anywhere in the component.
    `idle_walk`: if a win of the board with one pebble lent to `t` leaves a unit of the pair `x` unused, then no walk along odd
    sites joins `x` to `t`.
    `component_tight`: lend one pebble to any odd site `t`. In a smallest win every pair in the odd component of `t` is used up.
    `odd_call_line`, `even_call_line`: so every other pair of the component with odd call receives a line, and so does `t` if its
    call is even. No centre is named, and nothing is assumed on the number or the kind of the pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- **An unused unit pays by a walk.** -/
theorem idle_walk (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {m : Arcs V} {t x : V}
    (f : Flow G r (debt A B t) m) (hit : 1 ≤ into G m r) (ot : B t % 2 = 1) (px : 2 ≤ B x) (xt : x ≠ t)
    (idle : 2 * outOf G m x + 1 ≤ A x + B x / 2 + into G m x) : ¬ Way G (fun v => B v % 2 = 1) t x := fun w => by
  obtain ⟨l,W⟩ := w.lane xt
  have xr : x ≠ r := fun q => by rw [q,br] at px; omega
  have tr : t ≠ r := fun q => by rw [q,br] at ot; omega
  have ro : outOf G l r = 0 := Nat.eq_zero_of_not_pos fun q => (W.on r q).elim (fun k => xr k.symm) fun k => by simp only [br] at k; omega
  have rb := W.bal r
  rw [if_neg (Ne.symm xr),if_neg (Ne.symm tr)] at rb
  refine bad (win_of (m:=addArcs m l) (k:=l) (fun a b h => ?_) (fun b => ?_) ?_ (fun a b => ?_) (by omega) (fun v vr => ?_) fun v vr => ?_)
  · by_cases q : 0 < m a b
    · exact f.adj a b q
    · exact W.adj a b (by simp only [addArcs] at h; omega)
  · have := f.stop b; have := le_out (G:=G) l r b; simp only [addArcs]; omega
  · rw [into_addArcs]; omega
  · simp only [addArcs]; omega
  all_goals
    have b := f.bal v vr
    rw [debt_at] at b
    have q := W.bal v
    have one := W.one v
    have on := W.on v
    rw [into_addArcs,outOf_addArcs]
    by_cases i : v = x
    · subst i; rw [if_neg xt] at b; rw [if_pos rfl,if_neg xt] at q; omega
    · by_cases j : v = t
      · subst j
        have z : outOf G l v = 0 := W.stop
        rw [if_pos rfl] at b; rw [if_neg i,if_pos rfl] at q; omega
      · rw [if_neg j] at b; rw [if_neg i,if_neg j] at q
        by_cases k : 0 < outOf G l v
        · have o : B v % 2 = 1 := (on k).elim (fun e => absurd e i) id
          omega
        · omega

/-- **The component law.** -/
theorem component_tight {p : Nat} (s : Short G r A B p) {t : V} (ot : B t % 2 = 1) : ∃ m, Lean1 G r (debt A B t) m ∧
    2 * outOf G m t = A t + B t / 2 + 1 + into G m t ∧
      ∀ x, 2 ≤ B x → x ≠ t → Way G (fun v => B v % 2 = 1) t x → 2 * outOf G m x = A x + B x / 2 + into G m x := by
  have tr : t ≠ r := fun q => by rw [q,s.br] at ot; omega
  obtain ⟨m,L⟩ := lean_of (X:=debt A B t) s.up (by
    have := s.size
    have h : mass G (halfFloor B) = pairSum G B := rfl
    rw [debt,mass_add,mass_add,mass_single,h]; exact this)
  have hit : 1 ≤ into G m r := by
    have := L.f.hit; rw [debt_at,s.ar,s.br,if_neg tr.symm] at this; omega
  refine ⟨m,L,?_,fun x px xt w => ?_⟩
  · have := s.stuck.tight tr L.f
    simp only [addBoard,halfFloor,single,if_true] at this
    omega
  · have b := L.f.bal x fun q => by rw [q,s.br] at px; omega
    rw [debt_at,if_neg xt] at b
    apply Classical.byContradiction; intro no
    exact idle_walk s.bad s.br L.f hit ot px xt (by omega) w

/-- A pair with odd call in the component of `t` receives a line, for a smallest win with one pebble lent to `t`. The same `m` serves all of
them, and `t` itself if its call is even. -/
theorem calls_line {p : Nat} (s : Short G r A B p) {t : V} (ot : B t % 2 = 1) : ∃ m, Lean1 G r (debt A B t) m ∧
    ((A t + B t / 2) % 2 = 0 → 1 ≤ into G m t) ∧
      ∀ x, 2 ≤ B x → x ≠ t → Way G (fun v => B v % 2 = 1) t x → (A x + B x / 2) % 2 = 1 → 1 ≤ into G m x := by
  obtain ⟨m,L,h,k⟩ := component_tight s ot
  exact ⟨m,L,fun _ => by omega,fun x px xt w o => by have := k x px xt w; omega⟩
end Seven
#print axioms Seven.idle_walk
#print axioms Seven.component_tight
#print axioms Seven.calls_line
