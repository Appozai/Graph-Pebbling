import SevenPull

/-! # A road that ends at the centre itself
    `Quay.pull_centre`: in every loss, if a pair that is not tied to `e` has a road of odd sites, without tied pairs, to a solid site `z` next to `e`,
    then units + 4 min(1, A g) is at most 5. The ferry brings a pebble of the root layer to `z`, `z` sends one to `e`, and that counts two units.
    So a stack is not needed here. Every price, any number of pairs. -/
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
theorem Quay.pull_centre {e g x z : V} (P : Quay G r B e g) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (Tx : ¬ Tied G r B e x)
    (xe : x ≠ e) (xg : x ≠ g) (px : 2 ≤ B x) (xz : x ≠ z) (Tz : ¬ Tied G r B e z) (ze : G.adj z e) (oz : B z % 2 = 1) (az : 1 ≤ A z)
    (w : Way G (fun v => B v % 2 = 1 ∧ ¬ Tied G r B e v) z x) : units G r A B e + 4 * min 1 (A g) ≤ 5 := by
  apply Classical.byContradiction; intro no
  rw [units_supply] at no
  obtain ⟨l,W⟩ := w.lane xz
  obtain ⟨br,ee,er,eg,gr,og⟩ := P
  have ge : g ≠ e := (adj_ne eg).symm
  have gR := adj_ne gr
  have zE := adj_ne ze
  have xr : x ≠ r := fun q => by rw [q,br] at px; omega
  have zr : z ≠ r := fun q => by rw [q,br] at oz; omega
  have zg : z ≠ g := fun q => by rw [q] at oz; omega
  have idle : ∀ v, B v % 2 = 0 → v ≠ x → outOf G l v = 0 ∧ into G l v = 0 := fun v h n => by
    have o : outOf G l v = 0 := Nat.eq_zero_of_not_pos fun q => (W.on v q).elim n fun s => by have := s.1; omega
    have q := W.bal v
    rw [if_neg n,if_neg (fun k : v = z => by rw [k] at h; omega)] at q
    omega
  have li := idle r (by omega) (Ne.symm xr)
  have le := idle e ee (Ne.symm xe)
  have lg := idle g og (Ne.symm xg)
  have atT : ∀ t, Tied G r B e t → outOf G l t = 0 ∧ into G l t = 0 := fun t h => by
    have n : t ≠ x := fun q => Tx (q ▸ h)
    have n' : t ≠ z := fun q => Tz (q ▸ h)
    have o : outOf G l t = 0 := Nat.eq_zero_of_not_pos fun q => (W.on t q).elim n fun s => s.2 h
    have q := W.bal t
    rw [if_neg n,if_neg n'] at q; omega
  let j : Nat := 2 - min 1 (A g)
  have jj : j = 2 - min 1 (A g) := rfl
  let d : Arcs V := addArcs (copies 1 z e) (addArcs (copies j e g) (copies 1 g r))
  have m1 : ∀ v, outOf G (addArcs l d) v = outOf G l v + ((if v = z then 1 else 0) + ((if v = e then j else 0) + if v = g then 1 else 0)) := fun v => by
    rw [outOf_addArcs]; simp only [d]; rw [outOf_addArcs,outOf_addArcs,out_copies,out_copies,out_copies]
  have m2 : ∀ v, into G (addArcs l d) v = into G l v + ((if v = e then 1 else 0) + ((if v = g then j else 0) + if v = r then 1 else 0)) := fun v => by
    rw [into_addArcs]; simp only [d]; rw [into_addArcs,into_addArcs,into_copies,into_copies,into_copies]
  have o0 : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have i0 : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  have tn : ∀ t, Tied G r B e t → t ≠ e ∧ t ≠ g ∧ t ≠ r ∧ t ≠ z := fun t h =>
    ⟨adj_ne h.xe,fun q => by have := h.o; rw [q] at this; omega,h.xr,fun q => Tz (q ▸ h)⟩
  have same : supply G A B (Tied G r B e) (addArcs l d) (fun _ _ => 0) = supply G A B (Tied G r B e) (fun _ _ => 0) (fun _ _ => 0) := by
    unfold supply
    refine total_congr fun t _ => ?_
    by_cases h : Tied G r B e t
    · obtain ⟨t1,t2,t3,t4⟩ := tn t h
      obtain ⟨a1,a2⟩ := atT t h
      simp only [if_pos h,spare,m1,m2,o0,i0,if_neg t1,if_neg t2,if_neg t3,if_neg t4,a1,a2]
    · simp only [if_neg h]
  refine bad (collect_in (e:=e) (T:=Tied G r B e) (m:=addArcs l d) (k0:=l) ee er (fun t h => ⟨h.b,h.o,h.xe,h.xr⟩)
    (fun a b h => ?_) (fun b => ?_) (by rw [m2,if_pos rfl]; omega) (fun a b => by simp only [addArcs]; omega) li.2 le.2 le.1 (fun t h => ?_)
    (fun v vr ve tv => ?_) (fun v vr ve tv => ?_) ?_)
  · by_cases q : 0 < l a b
    · exact W.adj a b q
    · by_cases q0 : 0 < copies 1 z e a b
      · exact copies_adj ze q0
      · by_cases q1 : 0 < copies j e g a b
        · exact copies_adj eg q1
        · refine copies_adj (n:=1) gr ?_
          simp only [addArcs,d] at h; omega
  · have : l r b = 0 := by have := le_out (G:=G) l r b; omega
    simp only [addArcs,d,copies_stop er,copies_stop gR,copies_stop zr,this]
  · obtain ⟨a1,a2⟩ := atT t h
    obtain ⟨t1,t2,t3,t4⟩ := tn t h
    refine ⟨a1,by omega,?_⟩
    rw [m1,a1,if_neg t1,if_neg t2,if_neg t4]; omega
  all_goals try
    rw [m1,m2,if_neg ve,if_neg ve,if_neg vr]
    by_cases q : v = g
    · subst q; rw [lg.1,lg.2,if_pos rfl,if_pos rfl,if_neg (Ne.symm zg)]; omega
    · rw [if_neg q,if_neg q]
      have w := W.bal v
      have one := W.one v
      by_cases i : v = x
      · subst i; have := W.start; rw [if_pos rfl,if_neg xz] at w
        have o : outOf G l v = 1 := by omega
        rw [o,this,if_neg xz]; omega
      · rw [if_neg i] at w
        by_cases y : v = z
        · subst y; have := W.stop; rw [if_pos rfl] at w
          have o : into G l v = 1 := by omega
          rw [o,this,if_pos rfl]; omega
        · rw [if_neg y] at w
          rw [if_neg y]
          by_cases p : 0 < outOf G l v
          · have s := (W.on v p).resolve_left i
            have := s.1
            have o : outOf G l v = 1 := by omega
            have o' : into G l v = 1 := by omega
            rw [o,o']; omega
          · have o : outOf G l v = 0 := by omega
            have o' : into G l v = 0 := by omega
            rw [o,o']; omega
  · rw [m1,m2,same,le.1,le.2,if_pos rfl,if_pos rfl,if_neg (Ne.symm ge),if_neg (Ne.symm ge),if_neg er,if_neg (Ne.symm zE)]; omega
end Seven
#print axioms Seven.Quay.pull_centre
