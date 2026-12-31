import SevenCollect

/-! # The balance at a centre
    `centre_balance`: take the arcs of a one-layer win. At the odd pairs tied to `e` the win may use more than the layers have (`lam`)
    or less (`bet`). If the total shortage is at most the total surplus, the two layers win.
    `one_debt`: lend one pebble to one pair `t0` tied to `e`. In a loss every win of that board sends all of `t0` to `e`, and it
    uses everything that the pairs tied to `e` and `e` itself have. A stack tied to `e` sends only to `e`.
    Both hold for every graph, every number of pairs and every mix of bare pairs, plain pairs and stacks. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

open Classical in
/-- The arcs of `m` without those from pairs tied to `e` into `e`. -/
noncomputable def offArcs (G : Graph V) (r : V) (B : Board V) (e : V) (m : Arcs V) : Arcs V := fun a b =>
  if Tied G r B e a ∧ b = e then 0 else m a b

open Classical in
theorem off_out (e : V) (m : Arcs V) (v : V) :
    outOf G m v = outOf G (offArcs G r B e m) v + (if Tied G r B e v then m v e else 0) := by
  by_cases h : Tied G r B e v
  · rw [if_pos h]
    have : outOf G m v = outOf G (offArcs G r B e m) v + total G.verts (fun w => if w = e then m v e else 0) := by
      unfold outOf; rw [← total_add]
      refine total_congr fun w _ => ?_
      by_cases q : w = e
      · subst q; simp only [offArcs,h,true_and,if_true]; omega
      · simp only [offArcs,h,true_and,if_neg q]; omega
    rw [this,total_ite_eq G.nodup (G.complete e)]
  · rw [if_neg h]; unfold outOf
    exact total_congr fun w _ => by simp only [offArcs,h,false_and,if_false]

theorem off_into (e : V) (m : Arcs V) {v : V} (h : v ≠ e) : into G (offArcs G r B e m) v = into G m v := by
  unfold into; exact total_congr fun u _ => by simp only [offArcs,h,and_false,if_false]

open Classical in
theorem off_centre (e : V) (m : Arcs V) :
    into G m e = into G (offArcs G r B e m) e + total G.verts (fun t => if Tied G r B e t then m t e else 0) := by
  unfold into; rw [← total_add]
  refine total_congr fun u _ => ?_
  by_cases h : Tied G r B e u
  · simp only [offArcs,h,and_self,if_true]; omega
  · simp only [offArcs,h,false_and,if_false]; omega

open Classical in
theorem centre_balance {e : V} (ee : B e % 2 = 0) (er : e ≠ r) {m k0 : Arcs V} {lam bet : V → Nat} {gam : Nat}
    (edge : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0) (some : 1 ≤ into G m r)
    (part : ∀ a b, k0 a b ≤ m a b) (ke : ∀ a, k0 a e = 0) (kr : into G k0 r = 0)
    (kin : ∀ v, v ≠ r → into G k0 v ≤ B v % 2) (kT : ∀ v, 0 < outOf G k0 v → Tied G r B e v) (k1 : ∀ v, outOf G k0 v ≤ 1)
    (kh : ∀ v, 0 < outOf G k0 v → 5 ≤ B v ∨ (A v + B v / 2 + into G m v + 1) % 2 = 0)
    (others : ∀ v, v ≠ r → v ≠ e → ¬ Tied G r B e v → 2 * outOf G m v ≤ A v + B v / 2 + into G m v)
    (own : ∀ t, Tied G r B e t → 2 * outOf G m t ≤ A t + B t / 2 + into G m t + outOf G k0 t + 2 * m t e)
    (gain : ∀ t, Tied G r B e t → 2 * outOf G m t + bet t ≤ A t + B t / 2 + into G m t + outOf G k0 t + lam t)
    (centre : 2 * outOf G m e + gam ≤ A e + B e / 2 + into G m e)
    (sum : total G.verts (fun t => if Tied G r B e t then lam t else 0) ≤
      total G.verts (fun t => if Tied G r B e t then bet t else 0) + 2 * gam) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have te : ¬ Tied G r B e e := fun h => G.irrefl e h.xe
  have oe := off_out (G:=G) (r:=r) (B:=B) e m e
  rw [if_neg te] at oe
  have ie := off_centre (G:=G) (r:=r) (B:=B) e m
  have sp : ∀ t, Tied G r B e t → spare G A B (offArcs G r B e m) k0 t + 2 * outOf G m t =
      A t + B t / 2 + into G m t + outOf G k0 t + 2 * m t e := fun t h => by
    have a := off_out (G:=G) (r:=r) (B:=B) e m t
    have b := off_into (G:=G) (r:=r) (B:=B) e m (v:=t) (fun q => te (q ▸ h))
    have c := own t h
    rw [if_pos h] at a
    unfold spare; omega
  have all : 2 * total G.verts (fun t => if Tied G r B e t then m t e else 0) +
      total G.verts (fun t => if Tied G r B e t then bet t else 0) ≤
      supply G A B (Tied G r B e) (offArcs G r B e m) k0 + total G.verts (fun t => if Tied G r B e t then lam t else 0) := by
    have : total G.verts (fun t => if Tied G r B e t then m t e else 0) + total G.verts (fun t => if Tied G r B e t then m t e else 0) +
      total G.verts (fun t => if Tied G r B e t then bet t else 0) ≤
      supply G A B (Tied G r B e) (offArcs G r B e m) k0 + total G.verts (fun t => if Tied G r B e t then lam t else 0) := by
      unfold supply
      rw [← total_add,← total_add,← total_add]
      refine total_le_total fun t _ => ?_
      by_cases h : Tied G r B e t
      · simp only [if_pos h]; have := sp t h; have := gain t h; omega
      · simp only [if_neg h]; omega
    omega
  refine collect (T:=Tied G r B e) (m:=offArcs G r B e m) (k0:=k0) ee er (fun t h => ⟨h.b,h.o,h.xe,h.xr⟩) ?_ ?_ ?_ ?_ kr kin kT k1 ?_ ?_ ?_
  · intro a b h
    by_cases q : Tied G r B e a ∧ b = e
    · simp only [offArcs,if_pos q] at h; omega
    · simp only [offArcs,if_neg q] at h; exact edge a b h
  · intro b; have := stop b; simp only [offArcs]; split <;> omega
  · rw [off_into e m er.symm]; exact some
  · intro a b
    by_cases q : Tied G r B e a ∧ b = e
    · rw [q.2,ke a]; exact Nat.zero_le _
    · simp only [offArcs,if_neg q]; exact part a b
  · intro v h
    refine (kh v h).imp id fun q => ?_
    have := sp v (kT v h); have := k1 v; omega
  · intro v vr ve
    have a := off_out (G:=G) (r:=r) (B:=B) e m v
    rw [off_into e m ve]
    by_cases h : Tied G r B e v
    · rw [if_pos h] at a; have := own v h; omega
    · rw [if_neg h] at a; have := others v vr ve h; omega
  · omega

open Classical in
/-- **One debt.** -/
theorem one_debt (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (ar : A r = 0) (br : B r = 0) {e t0 : V}
    (ee : B e % 2 = 0) (er : e ≠ r) (T0 : Tied G r B e t0) {m : Arcs V}
    (f : Flow G r (addBoard (addBoard A (halfFloor B)) (single t0 1)) m) :
    (∀ b, 0 < m t0 b → b = e) ∧ 2 * outOf G m t0 = A t0 + B t0 / 2 + 1 + into G m t0 ∧
      2 * outOf G m e = A e + B e / 2 + into G m e ∧
      ∀ t, Tied G r B e t → t ≠ t0 → 2 * outOf G m t = A t + B t / 2 + into G m t ∧ (5 ≤ B t → ∀ b, 0 < m t b → b = e) := by
  have tight := flow_tight bad T0.xr f
  have bal := f.bal
  have hit := f.hit
  simp only [addBoard,halfFloor,single] at bal hit
  have some : 1 ≤ into G m r := by rw [ar,br,if_neg T0.xr.symm] at hit; omega
  have to0 : ∀ b, 0 < m t0 b → b = e := fun b h => by
    have a := f.adj t0 b h
    rcases only_even bad (by have := T0.b; omega) f h with q | q
    · exact absurd (q ▸ a) T0.off
    · exact T0.only b a q
  have b0 := bal t0 T0.xr
  rw [if_pos rfl] at b0
  have o0 := out_one (G:=G) to0
  have te : e ≠ t0 := fun q => G.irrefl e (by have := T0.xe; rwa [← q] at this)
  have be := bal e er
  rw [if_neg te] at be
  have one : ∀ c, total G.verts (fun t => if Tied G r B e t then (if t = c then 1 else 0) else 0) = if Tied G r B e c then 1 else 0 := by
    intro c
    by_cases h : Tied G r B e c
    · rw [if_pos h]
      refine Eq.trans (total_congr fun t _ => ?_) (total_ite_eq G.nodup (G.complete c) 1)
      by_cases q : t = c
      · subst q; simp only [h,if_true]
      · simp only [q,if_false]; split <;> rfl
    · rw [if_neg h]
      refine total_zero_of_all_zero fun t _ => ?_
      by_cases q : t = c
      · subst q; simp only [h,if_false]
      · simp only [q,if_false]; split <;> rfl
  -- no donor arcs
  have plain : ∀ {bet : V → Nat} {gam : Nat}, (∀ t, Tied G r B e t → 2 * outOf G m t + bet t ≤ A t + B t / 2 + into G m t + (if t = t0 then 1 else 0)) →
      2 * outOf G m e + gam ≤ A e + B e / 2 + into G m e →
      1 ≤ total G.verts (fun t => if Tied G r B e t then bet t else 0) + 2 * gam → False := by
    intro bet gam gain centre sum
    refine bad (centre_balance (m:=m) (k0:=fun _ _ => 0) (lam:=fun t => if t = t0 then 1 else 0) (bet:=bet) (gam:=gam) ee er f.adj f.stop some
      (fun _ _ => Nat.zero_le _) (fun _ => rfl) (into_blank r) (fun v _ => by rw [into_blank]; exact Nat.zero_le _)
      (fun v h => by rw [out_blank] at h; omega) (fun v => by rw [out_blank]; omega) (fun v h => by rw [out_blank] at h; omega)
      ?_ ?_ ?_ centre ?_)
    · intro v vr ve h
      have := bal v vr
      rw [if_neg (fun q : v = t0 => h (by rw [q]; exact T0))] at this; exact this
    · intro t h
      rw [out_blank]
      have := bal t h.xr
      by_cases q : t = t0
      · subst q; omega
      · rw [if_neg q] at this; omega
    · intro t h; rw [out_blank]; have := gain t h; omega
    · rw [one t0,if_pos T0]; exact sum
  have tie : 2 * outOf G m e = A e + B e / 2 + into G m e := by
    apply Classical.byContradiction; intro no
    refine plain (bet:=fun _ => 0) (gam:=1) (fun t h => ?_) (by omega) (by omega)
    have := bal t h.xr; omega
  refine ⟨to0,by omega,tie,fun t h n => ?_⟩
  have bt := bal t h.xr
  rw [if_neg n] at bt
  constructor
  · apply Classical.byContradiction; intro no
    refine plain (bet:=fun v => if v = t then 1 else 0) (gam:=0) (fun u hu => ?_) (by omega) (by rw [one t,if_pos h]; omega)
    have := bal u hu.xr
    by_cases q : u = t
    · subst q; rw [if_pos rfl]; omega
    · rw [if_neg q]; omega
  · intro b5 b hb
    apply Classical.byContradiction; intro no
    have a := f.adj t b hb
    have odd : B b % 2 = 1 := by
      apply Classical.byContradiction; intro q; exact no (h.only b a (by omega))
    have rb : b ≠ r := fun q => h.off (q ▸ a)
    refine bad (centre_balance (m:=m) (k0:=oneArc t b) (lam:=fun v => if v = t0 then 1 else 0) (bet:=fun v => if v = t then 1 else 0) (gam:=0)
      ee er f.adj f.stop some (oneArc_le hb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_)
    · intro a'; unfold oneArc; rw [if_neg (fun q => no q.2.symm)]
    · rw [into_oneArc,if_neg rb.symm]
    · intro v _; rw [into_oneArc]
      by_cases q : v = b
      · subst q; rw [if_pos rfl]; omega
      · rw [if_neg q]; omega
    · intro v q; rw [out_oneArc] at q
      by_cases p : v = t
      · exact p ▸ h
      · rw [if_neg p] at q; omega
    · intro v; rw [out_oneArc]; split <;> omega
    · intro v q; rw [out_oneArc] at q
      by_cases p : v = t
      · subst p; exact .inl b5
      · rw [if_neg p] at q; omega
    · intro v vr ve q
      have := bal v vr
      rw [if_neg (fun p : v = t0 => q (by rw [p]; exact T0))] at this; exact this
    · intro u hu
      have := bal u hu.xr
      by_cases q : u = t0
      · subst q; rw [if_pos rfl] at this; omega
      · rw [if_neg q] at this; omega
    · intro u hu
      have := bal u hu.xr
      rw [out_oneArc]
      by_cases q : u = t
      · subst q; simp only [if_true,if_neg n] at this ⊢; omega
      · simp only [if_neg q]; omega
    · rw [one t0,one t,if_pos T0,if_pos h]; omega
end Seven
#print axioms Seven.centre_balance
#print axioms Seven.one_debt
