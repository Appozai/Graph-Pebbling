import SevenCentreRoad

/-! # A line and a ferry from two different pairs
    `Quay.pull_pair`: in every loss, if a pair with a pebble of the root layer has a road of solid sites to the tied pairs of `e`, and another pair
    has a road of odd sites to them, then units + 4 min(1, A g) is at most 5. The two roads may cross or share sites: a solid site carries one line and
    one ferry. Neither pair has to be a stack. Every price, any number of pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- A road to a set can be cut at the first site of the set. -/
theorem first_hit {S T : V → Prop} {x y : V} (Ty : T y) (w : Way G S y x) : ∃ y, T y ∧ Way G (fun v => S v ∧ ¬ T v) y x := by
  rcases w.meet (P:=fun v => S v ∧ T v) with q | ⟨z,⟨_,tz⟩,q⟩
  · exact ⟨y,Ty,q.mono fun v h => ⟨h.1,fun t => h.2 ⟨h.1,t⟩⟩⟩
  · exact ⟨z,tz,q.mono fun v h => ⟨h.1,fun t => h.2 ⟨h.1,t⟩⟩⟩

/-- What a lane does at a site that is not its end. -/
theorem lane_at {S : V → Prop} {a b v : V} {l : Arcs V} (W : Lane2 G S a b l) (vb : v ≠ b) :
    (v = a ∧ outOf G l v = 1 ∧ into G l v = 0) ∨ (v ≠ a ∧ outOf G l v = 1 ∧ into G l v = 1 ∧ S v) ∨ (v ≠ a ∧ outOf G l v = 0 ∧ into G l v = 0) := by
  have q := W.bal v
  have one := W.one v
  rw [if_neg vb] at q
  by_cases i : v = a
  · subst i; have := W.start; rw [if_pos rfl] at q; exact .inl ⟨rfl,by omega,this⟩
  · rw [if_neg i] at q
    by_cases p : 0 < outOf G l v
    · exact .inr (.inl ⟨i,by omega,by omega,(W.on v p).resolve_left i⟩)
    · exact .inr (.inr ⟨i,by omega,by omega⟩)

open Classical in
theorem Quay.pull_pair {e g x x' y y' : V} (P : Quay G r B e g) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (ne : x ≠ x')
    (Tx : ¬ Tied G r B e x) (Tx' : ¬ Tied G r B e x') (xe : x ≠ e) (xg : x ≠ g) (xe' : x' ≠ e) (xg' : x' ≠ g) (px : 2 ≤ B x) (ax : 1 ≤ A x) (px' : 2 ≤ B x')
    (Ty : Tied G r B e y) (Ty' : Tied G r B e y') (w : Way G (fun v => 1 ≤ A v ∧ B v % 2 = 1) y x) (w' : Way G (fun v => B v % 2 = 1) y' x') :
    units G r A B e + 4 * min 1 (A g) ≤ 5 := by
  apply Classical.byContradiction; intro no
  rw [units_supply] at no
  obtain ⟨y,Ty,w⟩ := first_hit Ty w
  obtain ⟨y',Ty',w'⟩ := first_hit Ty' w'
  obtain ⟨l,W⟩ := w.lane (fun q => Tx (q ▸ Ty))
  obtain ⟨k,W'⟩ := w'.lane (fun q => Tx' (q ▸ Ty'))
  obtain ⟨br,ee,er,eg,gr,og⟩ := P
  have ge : g ≠ e := (adj_ne eg).symm
  have gR := adj_ne gr
  have xr : x ≠ r := fun q => by rw [q,br] at px; omega
  have xr' : x' ≠ r := fun q => by rw [q,br] at px'; omega
  have even : ∀ {v}, B v % 2 = 0 → ¬ Tied G r B e v := fun h q => by have := q.o; omega
  have idle : ∀ v, B v % 2 = 0 → v ≠ x → v ≠ x' → outOf G l v = 0 ∧ into G l v = 0 ∧ outOf G k v = 0 ∧ into G k v = 0 := fun v h n n' => by
    have a := lane_at W (v:=v) fun q => even h (q ▸ Ty)
    have b := lane_at W' (v:=v) fun q => even h (q ▸ Ty')
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      rcases a with ⟨q,_⟩ | ⟨_,_,_,s⟩ | a
      · exact absurd q n
      · have := s.1.2; omega
      · rcases b with ⟨q,_⟩ | ⟨_,_,_,s⟩ | b
        · exact absurd q n'
        · have := s.1; omega
        · omega
  have li := idle r (by omega) (Ne.symm xr) (Ne.symm xr')
  have le := idle e ee (Ne.symm xe) (Ne.symm xe')
  have lg := idle g og (Ne.symm xg) (Ne.symm xg')
  have atT : ∀ t, Tied G r B e t → outOf G l t = 0 ∧ outOf G k t = 0 ∧ (into G l t = if t = y then 1 else 0) ∧ into G k t = if t = y' then 1 else 0 :=
    fun t h => by
    have n : t ≠ x := fun q => Tx (q ▸ h)
    have n' : t ≠ x' := fun q => Tx' (q ▸ h)
    have o : outOf G l t = 0 := Nat.eq_zero_of_not_pos fun q => (W.on t q).elim n fun s => s.2 h
    have o' : outOf G k t = 0 := Nat.eq_zero_of_not_pos fun q => (W'.on t q).elim n' fun s => s.2 h
    have q := W.bal t; have q' := W'.bal t
    rw [if_neg n] at q; rw [if_neg n'] at q'
    exact ⟨o,o',by omega,by omega⟩
  let j : Nat := 2 - min 1 (A g)
  have jj : j = 2 - min 1 (A g) := rfl
  let d : Arcs V := addArcs (copies j e g) (copies 1 g r)
  let m : Arcs V := addArcs (addArcs l k) d
  have m1 : ∀ v, outOf G m v = outOf G l v + outOf G k v + ((if v = e then j else 0) + if v = g then 1 else 0) := fun v => by
    simp only [m,d]; rw [outOf_addArcs,outOf_addArcs,outOf_addArcs,out_copies,out_copies]
  have m2 : ∀ v, into G m v = into G l v + into G k v + ((if v = g then j else 0) + if v = r then 1 else 0) := fun v => by
    simp only [m,d]; rw [into_addArcs,into_addArcs,into_addArcs,into_copies,into_copies]
  have o0 : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have i0 : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  have tn : ∀ t, Tied G r B e t → t ≠ e ∧ t ≠ g ∧ t ≠ r := fun t h => ⟨adj_ne h.xe,fun q => even og (q ▸ h),h.xr⟩
  have same : supply G A B (Tied G r B e) m (fun _ _ => 0) = supply G A B (Tied G r B e) (fun _ _ => 0) (fun _ _ => 0) + 2 := by
    have t1 : total G.verts (fun t => if t = y then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete y) 1
    have t2 : total G.verts (fun t => if t = y' then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete y') 1
    have : supply G A B (Tied G r B e) m (fun _ _ => 0) = supply G A B (Tied G r B e) (fun _ _ => 0) (fun _ _ => 0) +
        total G.verts (fun t => if t = y then 1 else 0) + total G.verts (fun t => if t = y' then 1 else 0) := by
      unfold supply
      rw [← total_add,← total_add]
      refine total_congr fun t _ => ?_
      by_cases h : Tied G r B e t
      · obtain ⟨t1,t2,t3⟩ := tn t h
        obtain ⟨a1,a2,a3,a4⟩ := atT t h
        simp only [if_pos h,spare,m1,m2,o0,i0,if_neg t1,if_neg t2,if_neg t3,a1,a2,a3,a4]; omega
      · have n : t ≠ y := fun q => h (q ▸ Ty)
        have n' : t ≠ y' := fun q => h (q ▸ Ty')
        simp only [if_neg h,if_neg n,if_neg n']
    omega
  refine bad (collect_in (e:=e) (T:=Tied G r B e) (m:=m) (k0:=k) ee er (fun t h => ⟨h.b,h.o,h.xe,h.xr⟩)
    (fun a b h => ?_) (fun b => ?_) (by rw [m2,if_pos rfl]; omega) (fun a b => by simp only [m,addArcs]; omega) li.2.2.2 le.2.2.2 le.2.2.1 (fun t h => ?_)
    (fun v vr ve tv => ?_) (fun v vr ve tv => ?_) ?_)
  · by_cases q : 0 < l a b
    · exact W.adj a b q
    · by_cases q0 : 0 < k a b
      · exact W'.adj a b q0
      · by_cases q1 : 0 < copies j e g a b
        · exact copies_adj eg q1
        · refine copies_adj (n:=1) gr ?_
          simp only [m,addArcs,d] at h; omega
  · have h1 : l r b = 0 := by have := le_out (G:=G) l r b; omega
    have h2 : k r b = 0 := by have := le_out (G:=G) k r b; omega
    simp only [m,addArcs,d,copies_stop er,copies_stop gR,h1,h2]
  · obtain ⟨a1,a2,a3,a4⟩ := atT t h
    obtain ⟨t1,t2,t3⟩ := tn t h
    refine ⟨a2,by rw [a4]; split <;> omega,?_⟩
    rw [m1,a1,a2,if_neg t1,if_neg t2]; omega
  all_goals try
    rw [m1,m2,if_neg ve,if_neg vr]
    by_cases q : v = g
    · subst q; rw [lg.1,lg.2.1,lg.2.2.1,lg.2.2.2,if_pos rfl,if_pos rfl]; omega
    · rw [if_neg q,if_neg q]
      have a := lane_at W (v:=v) fun q => tv (q ▸ Ty)
      have b := lane_at W' (v:=v) fun q => tv (q ▸ Ty')
      rcases a with ⟨i,a,a'⟩ | ⟨i,a,a',s⟩ | ⟨i,a,a'⟩ <;> rcases b with ⟨i',b,b'⟩ | ⟨i',b,b',s'⟩ | ⟨i',b,b'⟩ <;> rw [a,a',b,b']
      · exact absurd (i.symm.trans i') ne
      · subst i; have := s'.1; omega
      · subst i; omega
      · subst i'; have := s.1; omega
      · have := s.1; omega
      · have := s.1; omega
      · subst i'; omega
      · have := s'.1; omega
      · omega
  · rw [m1,m2,same,le.1,le.2.1,le.2.2.1,le.2.2.2,if_pos rfl,if_neg (Ne.symm ge),if_neg (Ne.symm ge),if_neg er]; omega
end Seven
#print axioms Seven.Quay.pull_pair
