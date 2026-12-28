import SevenBudget

/-! # Relay: a loss stays a loss, and a group can cross its even site
    `relay` (any graph): if a part `W` of a losing board puts a pebble on `t`, then the rest with one more pebble on `t` loses too.
    `cross_loss`: `y` any site, `T` pairs next to `y` with `2 A y + B y + Σ (A + B/2) ≥ 4`, `s` a neighbour of `y` outside `T`. Take `y` and
    `T` away and put one root-layer pebble on `s`: still a loss.
    `walk_loss`: a site `a` with two root-layer pebbles, and a way from `a` to `q` through sites of `S`, all with a root-layer pebble. Take the
    root-layer pebbles of the way and put one on `q`: still a loss.
    Together: a group of weight four pushes one pebble over its even site and on through the root layer, and **all laws hold again** for the
    board after that. No price, no distance bound, no connectivity, any number of pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false

/-- **Relay.** -/
theorem relay {U : Type} [DecidableEq U] {K : Graph U} {C W R : Board U} {t z : U} (split : ∀ v, W v + R v ≤ C v) (w : Solves K W t)
    (bad : ¬ Solves K C z) : ¬ Solves K (addBoard R (single t 1)) z := fun h => bad <| by
  obtain ⟨E,p,one⟩ := w
  have le : leBoard (addBoard R (single t 1)) (addBoard E R) := fun v => by
    simp only [addBoard,single]; split
    · next q => subst q; have : 1 ≤ E v := one; omega
    · omega
  have a : Solves K (addBoard E R) z := delivers_mono _ le h
  obtain ⟨F,q,l⟩ := a
  exact delivers_mono _ (A:=addBoard W R) (fun v => split v) ⟨F,reach_trans (reach_add K p (.refl R)) q,l⟩

variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- **The crossing law.** -/
theorem cross_loss (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {y s : V} (ys : G.adj y s) {T : V → Prop}
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t y ∧ t ≠ s) (four : 4 ≤ 2 * A y + B y + total G.verts (fun t => if T t then A t + B t / 2 else 0)) :
    ¬ Solves (Cart G K2Graph) (two (fun v => (if v = y ∨ T v then 0 else A v) + if v = s then 1 else 0)
      (fun v => if v = y ∨ T v then 0 else B v)) (r,0) := by
  have yS := adj_ne ys
  have z : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have z' : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  let A1 : Board V := fun v => if v = y ∨ T v then A v else 0
  let B1 : Board V := fun v => if v = y ∨ T v then B v else 0
  have aT : ∀ t, T t → A1 t = A t ∧ B1 t = B t := fun t h => ⟨if_pos (.inr h),if_pos (.inr h)⟩
  have aO : ∀ v, v ≠ y → ¬ T v → A1 v = 0 ∧ B1 v = 0 := fun v a b => ⟨if_neg fun h => h.elim a b,if_neg fun h => h.elim a b⟩
  have ay : A1 y = A y ∧ B1 y = B y := ⟨if_pos (.inl rfl),if_pos (.inl rfl)⟩
  have same : supply G A1 B1 T (copies 1 y s) (fun _ _ => 0) = total G.verts (fun t => if T t then A t + B t / 2 else 0) := by
    unfold supply
    refine total_congr fun t _ => ?_
    by_cases h : T t
    · have e := aT t h
      simp only [if_pos h,spare,out_copies,into_copies,z,z',if_neg (adj_ne (hT t h).2.1),if_neg (hT t h).2.2,e.1,e.2]; omega
    · simp only [if_neg h]
  have win : Solves (Cart G K2Graph) (two A1 B1) (s,0) := by
    refine collect_any (e:=y) (T:=T) (m:=copies 1 y s) (k0:=fun _ _ => 0) yS (fun t h => ⟨by rw [(aT t h).2]; exact (hT t h).1,(hT t h).2⟩)
      (fun a b h => copies_adj ys h) (fun b => copies_stop yS b) (by rw [into_copies,if_pos rfl]; exact Nat.le_refl _) (fun a b => Nat.zero_le _) (z' s) (z y)
      (fun t h => ?_) (fun v vr vw _ => ?_) (fun v vr vw _ => ?_) ?_
    · rw [z t,z' t,out_copies,if_neg (adj_ne (hT t h).2.1)]; exact ⟨rfl,Nat.zero_le _,by omega⟩
    · rw [z v,z' v,out_copies,into_copies,if_neg vw,if_neg vr]; omega
    · rw [z v,z' v,out_copies,into_copies,if_neg vw,if_neg vr]; omega
    · rw [same,z' y,out_copies,into_copies,if_pos rfl,if_neg yS,ay.1,ay.2]; omega
  have h := relay (R:=two (fun v => if v = y ∨ T v then 0 else A v) (fun v => if v = y ∨ T v then 0 else B v)) (fun ⟨v,i⟩ => ?_) win bad
  · refine fun q => h (delivers_mono _ (fun ⟨v,i⟩ => ?_) q)
    simp only [two,addBoard,single,Prod.mk.injEq]
    by_cases i0 : i = 0 <;> by_cases vs : v = s <;> simp [i0,vs]
  · simp only [two,A1,B1]; split <;> split <;> omega

open Classical in
/-- **Walking in the root layer.** -/
theorem walk_loss (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {a q : V} (ne : a ≠ q) (pair : 2 ≤ A a) {S : V → Prop}
    (hS : ∀ v, S v → 1 ≤ A v) (w : Way G S q a) : ∃ P : V → Prop, (∀ v, P v → v = a ∨ S v) ∧ ¬ P q ∧
      ¬ Solves (Cart G K2Graph) (two (fun v => (if P v then 0 else A v) + if v = q then 1 else 0) B) (r,0) := by
  obtain ⟨l,L⟩ := w.lane ne
  let P : V → Prop := fun v => 0 < outOf G l v
  have nq : ¬ P q := fun h => by have := L.stop; simp only [P] at h; omega
  refine ⟨P,L.on,nq,?_⟩
  have win : Solves G (fun v => if P v then A v else 0) q := by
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
  obtain ⟨X,x,x0,_⟩ := reach_lift_fibre G K2Graph 0 p (two (fun v => if P v then A v else 0) (fun _ => 0)) (two_zero _ _)
  have h := relay (R:=two (fun v => if P v then 0 else A v) B) (t:=(q,0)) (fun ⟨v,i⟩ => ?_) ⟨X,x,by have := congrFun x0 q; simp only [fibre] at this; rw [this]; exact one⟩ bad
  · refine fun k => h (delivers_mono _ (fun ⟨v,i⟩ => ?_) k)
    simp only [two,addBoard,single,Prod.mk.injEq]
    by_cases i0 : i = 0 <;> by_cases vs : v = q <;> simp [i0,vs]
  · by_cases i0 : i = 0 <;> by_cases pv : P v <;> simp [two,i0,pv]
end Seven
#print axioms Seven.relay
#print axioms Seven.cross_loss
#print axioms Seven.walk_loss
