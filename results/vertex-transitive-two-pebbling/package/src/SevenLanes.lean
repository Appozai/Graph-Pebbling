import SevenFerry
import SevenFan

/-! # Winning by lanes
    A play in the prism described by walks. `L0` lists unit lanes in the root layer, `L1` unit lanes in the donor
    layer, and `c v` pairs of the donor layer cross at `v`. A lane costs two pebbles at its first site and one at every
    inner site, and it brings one pebble to its last site. `lanes_win`: if at every site other than the root the
    costs are covered in both layers, and some lane of the root layer ends at the root, the board wins.
    No order of the moves is needed. Every graph. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Lanes `(first site, last site, inner sites)`. -/
abbrev Run (V : Type) := List (V × V × (V → Prop))

open Classical in
/-- Cost of a list of lanes at `v`. -/
noncomputable def uses (L : Run V) (v : V) : Nat :=
  (L.map fun t => (if v = t.1 then 2 else 0) + if t.2.2 v ∧ v ≠ t.1 ∧ v ≠ t.2.1 then 1 else 0).sum

/-- Lanes that end at `v`. -/
def gots (L : Run V) (v : V) : Nat := (L.map fun t => if v = t.2.1 then 1 else 0).sum

/-- All lanes are walks, and none of them leaves the root. -/
def Runs (G : Graph V) (r : V) (L : Run V) : Prop :=
  ∀ t, t ∈ L → Way G t.2.2 t.2.1 t.1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ r ∧ ¬ t.2.2 r

open Classical in
theorem arcs_of_run : ∀ {L : Run V}, Runs G r L → ∃ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) ∧
    outOf G m r = 0 ∧ gots L r ≤ into G m r ∧ ∀ v, 2 * outOf G m v + gots L v ≤ into G m v + uses L v
  | [], _ => by
    have z : (total G.verts fun _ => 0) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
    refine ⟨fun _ _ => 0,fun _ _ h => absurd h (Nat.lt_irrefl 0),z,by simp [gots],fun v => ?_⟩
    have o : outOf G (fun _ _ => 0) v = 0 := z
    have : gots ([] : Run V) v = 0 := rfl
    omega
  | t :: L, h => by
    obtain ⟨m,ad,o,g,b⟩ := arcs_of_run (L:=L) fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨w,ne,sr,nr⟩ := h t (List.mem_cons_self ..)
    obtain ⟨l,W⟩ := w.lane ne
    have rr := W.bal r
    have ro : outOf G l r = 0 := by
      apply Nat.eq_zero_of_not_pos; intro q
      exact (W.on r q).elim (fun e => sr e.symm) nr
    refine ⟨addArcs m l,?_,?_,?_,fun v => ?_⟩
    · intro a b h
      by_cases q : 0 < m a b
      · exact ad a b q
      · exact W.adj a b (by unfold addArcs at h; omega)
    · rw [outOf_addArcs]; omega
    · rw [into_addArcs]
      have : gots (t :: L) r = (if r = t.2.1 then 1 else 0) + gots L r := by simp [gots]
      rw [if_neg (Ne.symm sr)] at rr
      omega
    · rw [outOf_addArcs,into_addArcs]
      have e1 : gots (t :: L) v = (if v = t.2.1 then 1 else 0) + gots L v := by simp [gots]
      have e2 : uses (t :: L) v = ((if v = t.1 then 2 else 0) +
          if t.2.2 v ∧ v ≠ t.1 ∧ v ≠ t.2.1 then 1 else 0) + uses L v := by simp [uses]
      have q := W.bal v
      have p := b v
      have one := W.one v
      have on := W.on v
      have stop := W.stop
      rw [e1,e2]
      by_cases i : v = t.1
      · have : v ≠ t.2.1 := fun e => ne (i.symm.trans e)
        simp only [if_pos i,if_neg this] at q ⊢; omega
      · by_cases j : v = t.2.1
        · have z : outOf G l v = 0 := by rw [j]; exact stop
          simp only [if_neg i,if_pos j] at q ⊢; omega
        · simp only [if_neg i,if_neg j] at q ⊢
          by_cases k : 0 < outOf G l v
          · have : t.2.2 v := (on k).elim (fun e => absurd e i) id
            rw [if_pos ⟨this,i,j⟩]; omega
          · omega

/-- **Lanes that are paid for win.** -/
theorem lanes_win {A B : Board V} {L0 L1 : Run V} (h0 : Runs G r L0) (h1 : Runs G r L1) (c : V → Nat)
    (hit : 1 ≤ gots L0 r)
    (pay : ∀ v, v ≠ r → uses L1 v + 2 * c v ≤ B v + gots L1 v ∧ uses L0 v ≤ A v + c v + gots L0 v) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨m0,a0,o0,g0,b0⟩ := arcs_of_run h0
  obtain ⟨m1,a1,o1,g1,b1⟩ := arcs_of_run h1
  refine solves_of_biFlow (m0:=m0) (m1:=m1) ⟨a0,a1,fun b => ?_,fun b => ?_,by omega,fun v vr => ?_,fun v vr => ?_⟩
  · have := le_out (G:=G) m0 r b; omega
  · have := le_out (G:=G) m1 r b; omega
  · have := b0 v; have := b1 v; have := pay v vr; omega
  · have := b0 v; have := b1 v; have := pay v vr; omega

/-- One lane on top of a list. -/
theorem Runs.cons {a b : V} {S : V → Prop} {L : Run V} (w : Way G S b a) (ab : a ≠ b) (ar : a ≠ r) (sr : ¬ S r)
    (h : Runs G r L) : Runs G r ((a,b,S) :: L) := by
  intro t ht
  rcases List.mem_cons.mp ht with e | e
  · subst e; exact ⟨w,ab,ar,sr⟩
  · exact h t e

theorem Runs.nil : Runs G r [] := fun _ h => by cases h

/-- A single move as a lane. -/
theorem Runs.move {a b : V} {L : Run V} (w : G.adj a b) (ar : a ≠ r) (h : Runs G r L) :
    Runs G r ((a,b,fun _ => False) :: L) :=
  h.cons (.edge w) (fun e => G.irrefl b (by rw [e] at w; exact w)) ar id
end Seven
#print axioms Seven.lanes_win
