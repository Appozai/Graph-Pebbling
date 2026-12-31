import SevenRelay

/-! # Two units pass a hole
    `walk_donor`: a pair at `a` walks in the donor layer through occupied donor sites of `S` to `q`. Take its pair and the way, put one donor pebble
    on `q`: still a loss.
    `pass_hole`: `u` has a pebble in both layers (a hole that a first unit has just filled), and a further pair has such a way to `u`. Then one
    root-layer pebble can be put on any neighbour `s` of `u`, and the rest still loses.
    So two units bring one pebble past a hole. Any graph, no price. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- **Walking in the donor layer.** -/
theorem walk_donor (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {a q : V} (ne : a ≠ q) (pair : 2 ≤ B a) {S : V → Prop}
    (hS : ∀ v, S v → 1 ≤ B v) (w : Way G S q a) : ∃ P : V → Prop, (∀ v, P v → v = a ∨ S v) ∧ ¬ P q ∧
      ¬ Solves (Cart G K2Graph) (two A (fun v => (if P v then 0 else B v) + if v = q then 1 else 0)) (r,0) := by
  obtain ⟨l,L⟩ := w.lane ne
  let P : V → Prop := fun v => 0 < outOf G l v
  have nq : ¬ P q := fun h => by have := L.stop; simp only [P] at h; omega
  refine ⟨P,L.on,nq,?_⟩
  have win : Solves G (fun v => if P v then B v else 0) q := by
    refine win_of_flow (m:=l) ⟨L.adj,fun b => ?_,?_,fun v vq => ?_⟩
    · have := le_out (G:=G) l q b; have := L.stop; omega
    · have := L.bal q; have := L.stop; rw [if_pos rfl,if_neg ne.symm] at *; omega
    · have b := L.bal v; have o := L.one v
      rw [if_neg vq] at b
      by_cases p : P v
      · rw [if_pos p]
        by_cases va : v = a
        · subst va; omega
        · rw [if_neg va] at b
          have := hS v ((L.on v p).resolve_left va); omega
      · have : outOf G l v = 0 := Nat.eq_zero_of_not_pos p
        omega
  obtain ⟨E,p,one⟩ := win
  obtain ⟨X,x,x0,_⟩ := reach_lift_fibre G K2Graph 1 p (two (fun _ => 0) (fun v => if P v then B v else 0)) (two_one _ _)
  have h := relay (R:=two A (fun v => if P v then 0 else B v)) (t:=(q,1)) (fun ⟨v,i⟩ => ?_)
    ⟨X,x,by have := congrFun x0 q; simp only [fibre] at this; rw [this]; exact one⟩ bad
  · refine fun k => h (delivers_mono _ (fun ⟨v,i⟩ => ?_) k)
    by_cases i0 : i = 0
    · subst i0; simp [Seven.two,addBoard,single]
    · have i1 : i = 1 := by omega
      subst i1; by_cases vs : v = q <;> simp [Seven.two,addBoard,single,vs]
  · by_cases i0 : i = 0 <;> by_cases pv : P v <;> simp [Seven.two,i0,pv]

open Classical in
/-- **Two units pass a hole.** -/
theorem pass_hole (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {u s x : V} (us : G.adj u s) (hA : 1 ≤ A u) (hB : 1 ≤ B u)
    (xu : x ≠ u) (px : 2 ≤ B x) {S : V → Prop} (hS : ∀ v, S v → 1 ≤ B v ∧ v ≠ u) (w : Way G S u x) :
    ∃ P : V → Prop, (∀ v, P v → v = x ∨ S v) ∧ ¬ P u ∧
      ¬ Solves (Cart G K2Graph) (two (fun v => (if v = u then 0 else A v) + if v = s then 1 else 0) (fun v => if v = u ∨ P v then 0 else B v)) (r,0) := by
  obtain ⟨P,hP,nu,lost⟩ := walk_donor bad xu px (fun v h => (hS v h).1) w
  refine ⟨P,hP,nu,?_⟩
  have c := cross_loss lost us (T:=fun _ => False) (fun _ h => h.elim) (by simp only [if_neg nu,if_true]; omega)
  refine fun h => c (delivers_mono _ (fun ⟨v,i⟩ => ?_) h)
  by_cases i0 : i = 0 <;> by_cases vu : v = u <;> by_cases pv : P v <;> simp [Seven.two,i0,vu,pv]
end Seven
#print axioms Seven.walk_donor
#print axioms Seven.pass_hole
