import SevenOneLeft

/-! # The last shape with one centre, first part
    Tied pairs `s` and `t` with (A,B) = (0,7) or (1,5) (2A + B = 7), and `x0` worth two. One pebble of `x0` is moved to `s`, and one more is lent to `s`.
    `knot_of`: in a smallest win of that board `t` sends its one line to `s`, and `s` sends all three of its arcs to one odd site `y`.
    `Knot.one_door`, `Knot.odd_next`, `Knot.odd_after`: `y` is tight, and neither `y` nor the next even site leads to an odd site. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

structure Knot (G : Graph V) (r : V) (A B : Board V) (e x0 s t y : V) (m : Arcs V) : Prop where
  src : Sourced G m
  no : ∀ a c b, G.adj a b → 0 < m a c → ¬ PathTo m c b
  adj : ∀ a b, 0 < m a b → G.adj a b
  stop : ∀ b, m r b = 0
  hit : 1 ≤ into G m r
  bs : 2 * A s + B s = 7 ∧ 5 ≤ B s
  bt : 2 * A t + B t = 7 ∧ 5 ≤ B t
  sr : s ≠ r
  tr : t ≠ r
  xs : x0 ≠ s
  os : outOf G m s = 3
  is1 : into G m s = 1
  ot : outOf G m t = 1
  it : into G m t = 0
  ts : PathTo m t s
  sy : ∀ b, 0 < m s b → b = y
  yo : B y % 2 = 1
  bal : ∀ v, v ≠ r → v ≠ s → 2 * outOf G m v + (if v = x0 then 1 else 0) ≤ A v + B v / 2 + into G m v
  low : ∀ v, v ≠ r → v ≠ s → v ≠ t → A v + B v / 2 ≤ 1 + if v = x0 then 1 else 0

/-- Donor arcs on a win that has one pebble too many at `s` only. -/
theorem knot_pay (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {s : V} {m k : Arcs V} (adj : ∀ a b, 0 < m a b → G.adj a b)
    (stop : ∀ b, m r b = 0) (hit : 1 ≤ into G m r) (part : ∀ a b, k a b ≤ m a b) (kr : into G k r = 0)
    (low : ∀ v, v ≠ r → 4 * outOf G m v + into G k v ≤ 2 * A v + B v + 2 * into G m v + 2 * outOf G k v)
    (high : ∀ v, v ≠ r → 2 * outOf G m v + 2 * outOf G k v ≤ A v + 2 * B v + into G m v + into G k v) : False := by
  have f : Flow G r (fun v => 2 * outOf G m v) m := ⟨adj,stop,by omega,fun v _ => Nat.le_add_right _ _⟩
  refine bad (pay (n:=fun _ _ => 0) (k:=k) f hit (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun _ => rfl)
    (fun a b => by have := part a b; omega) kr (fun v vr => ?_) fun v vr => ?_)
  · rw [out_blank,into_blank]; exact low v vr
  · rw [out_blank,into_blank]; exact high v vr

theorem knot_of {p : Nat} {e x0 s t : V} (S : Solo G r A B p e x0) (Q : Tied G r B e s) (T : Tied G r B e t) (n : s ≠ t)
    (bs : 2 * A s + B s = 7 ∧ 5 ≤ B s) (bt : 2 * A t + B t = 7 ∧ 5 ≤ B t) (only : ∀ v, Tied G r B e v → v = s ∨ v = t) :
    ∃ y m, Knot G r A B e x0 s t y m := by
  have sx : s ≠ x0 := fun q => S.xt (q ▸ Q)
  have tx : t ≠ x0 := fun q => S.xt (q ▸ T)
  let X : Board V := fun v => A v + B v / 2 + (if v = s then 1 else 0) + (if v = s then 1 else 0) - (if v = x0 then 1 else 0)
  obtain ⟨m,L⟩ := lean_of (X:=X) S.s.up (S.mass_shift (t:=s) (t':=s) fun v => by
    simp only [X]
    by_cases q : v = x0
    · have := S.x1; rw [if_pos q,q]; omega
    · rw [if_neg q]; omega)
  have quiet : ∀ v, v ≠ r → v ≠ s → v ≠ t → outOf G m v ≤ into G m v := fun v vr a b => by
    have h := L.f.bal v vr
    have := S.quiet vr fun k => (only v k).elim a b
    simp only [X,if_neg a] at h; omega
  have hs := L.f.bal s Q.xr
  have ht := L.f.bal t T.xr
  simp only [X,if_true,if_neg sx] at hs
  simp only [X,if_neg n.symm,if_neg tx] at ht
  have cyc : ∀ {v}, PathTo m v v → False := fun q => PathTo.irrefl L.src q
  -- with one lent pebble only, `t` has the wrong parity
  have tight : ¬ 2 * outOf G m s ≤ A s + B s / 2 + 1 + into G m s := fun le => by
    have f : Flow G r (fun v => if v = s then A s + B s / 2 + 1 else X v) m := by
      refine ⟨L.f.adj,L.f.stop,?_,fun v vr => ?_⟩
      · have := L.f.hit; simp only [if_neg Q.xr.symm]; exact this
      · by_cases q : v = s
        · subst q; simp only [if_true]; omega
        · simp only [if_neg q]; exact L.f.bal v vr
    have H := S.tense Q (X:=fun v => if v = s then A s + B s / 2 + 1 else X v) ⟨f,L.src,L.no⟩ fun v => by
      rw [debt_at]
      by_cases q : v = s
      · subst q; simp only [if_true]; omega
      · simp only [if_neg q,X]; omega
    obtain ⟨h2,h3⟩ := H.rest t T n.symm
    obtain ⟨c,h⟩ := of_out (show 0 < outOf G m t by omega)
    have te : 0 < m t e := h3 (by omega) c h ▸ h
    have := dry L.src (t:=t) fun v q => quiet v (Tense.not_root L.f q) (fun k => Tense.of_no L.no te Q (k ▸ q))
      fun k => Tense.of_no L.no te T (k ▸ q)
    omega
  have path : PathTo m t s := by
    apply Classical.byContradiction; intro no
    have := dry L.src (t:=s) fun v q => quiet v (Tense.not_root L.f q) (fun k => cyc (k ▸ q)) fun k => no (k ▸ q)
    omega
  have it := dry L.src (t:=t) fun v q => quiet v (Tense.not_root L.f q) (fun k => cyc (path.trans (k ▸ q))) fun k => cyc (k ▸ q)
  have ot := path.out_pos (G:=G)
  have is1 := one_enters L.src (s:=t) (u:=s) fun v q => by
    by_cases k : v = t
    · rw [if_pos k,k]; omega
    · rw [if_neg k]; exact quiet v (Tense.not_root L.f q) (fun k => cyc (k ▸ q)) k
  have hit : 1 ≤ into G m r := by
    have := L.f.hit; simp only [X,if_neg Q.xr.symm,if_neg S.xr.symm,S.s.ar,S.s.br] at this; omega
  have bal : ∀ v, v ≠ r → v ≠ s → 2 * outOf G m v + (if v = x0 then 1 else 0) ≤ A v + B v / 2 + into G m v := fun v vr a => by
    have h := L.f.bal v vr
    simp only [X,if_neg a] at h
    by_cases q : v = x0
    · have := S.x1; rw [if_pos q] at h ⊢; rw [q] at h ⊢; omega
    · rw [if_neg q] at h ⊢; omega
  have arcs : ∀ b, 0 < m s b → b ≠ r ∧ b ≠ e ∧ b ≠ s ∧ b ≠ t ∧ B b % 2 = 1 := fun b h => by
    have a := L.f.adj s b h
    have be : b ≠ e := fun k => by
      obtain ⟨c,h1,q⟩ := path.first
      rw [k] at h
      exact L.no t c e T.xe h1 (q.elim (fun q => q ▸ .edge h) fun q => q.trans (.edge h))
    refine ⟨fun k => Q.off (k ▸ a),be,(adj_ne a).symm,fun k => cyc (path.trans (.edge (k ▸ h))),?_⟩
    apply Classical.byContradiction; intro o
    exact be (Q.only b a (by omega))
  obtain ⟨y,hy⟩ := of_out (show 0 < outOf G m s by omega)
  refine ⟨y,m,L.src,L.no,L.f.adj,L.f.stop,hit,bs,bt,Q.xr,T.xr,sx.symm,by omega,by omega,by omega,it,path,fun b hb => ?_,(arcs y hy).2.2.2.2,bal,
    fun v vr a b => ?_⟩
  · -- two different odd targets take one donor pebble each
    apply Classical.byContradiction; intro ne
    obtain ⟨r1,_,s1,t1,o1⟩ := arcs y hy
    obtain ⟨r2,_,s2,t2,o2⟩ := arcs b hb
    refine knot_pay (s:=s) S.s.bad (k:=addArcs (oneArc s y) (oneArc s b)) L.f.adj L.f.stop hit (fun u w => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
    · simp only [addArcs,oneArc]
      by_cases k : u = s ∧ w = y
      · rw [if_pos k,if_neg (fun k' => ne (k'.2.symm.trans k.2)),k.1,k.2]; exact hy
      · rw [if_neg k]
        by_cases k' : u = s ∧ w = b
        · rw [if_pos k',k'.1,k'.2]; omega
        · rw [if_neg k']; omega
    · rw [into_addArcs,into_oneArc,into_oneArc,if_neg r1.symm,if_neg r2.symm]
    · rw [into_addArcs,outOf_addArcs,into_oneArc,into_oneArc,out_oneArc,out_oneArc]
      by_cases k : v = s
      · subst k; simp only [if_true,if_neg s1.symm,if_neg s2.symm]; omega
      · have h := bal v vr k
        have h' : 2 * outOf G m v ≤ A v + B v / 2 + into G m v := Nat.le_trans (Nat.le_add_right _ _) h
        clear h
        simp only [if_neg k]
        by_cases k1 : v = y
        · subst k1; rw [if_pos rfl,if_neg (Ne.symm ne)]; omega
        · rw [if_neg k1]
          by_cases k2 : v = b
          · subst k2; rw [if_pos rfl]; omega
          · rw [if_neg k2]; omega
    · rw [into_addArcs,outOf_addArcs,into_oneArc,into_oneArc,out_oneArc,out_oneArc]
      by_cases k : v = s
      · subst k; simp only [if_true,if_neg s1.symm,if_neg s2.symm]; omega
      · have h := bal v vr k
        have h' : 2 * outOf G m v ≤ A v + B v / 2 + into G m v := Nat.le_trans (Nat.le_add_right _ _) h
        clear h
        simp only [if_neg k]; omega
  · have vt : ¬ Tied G r B e v := fun k => (only v k).elim a b
    by_cases q : v = x0
    · rw [if_pos q,q]; exact S.x2
    · rw [if_neg q]; exact S.low v vr vt q

namespace Knot
variable {e x0 s t y : V} {m : Arcs V}

theorem arcs (K : Knot G r A B e x0 s t y m) : m s y = 3 := (out_one (G:=G) K.sy).symm.trans K.os

theorem dir (K : Knot G r A B e x0 s t y m) : 0 < m s y := by have := K.arcs; omega

theorem down (K : Knot G r A B e x0 s t y m) {v : V} (q : PathTo m y v) : v ≠ s ∧ v ≠ t ∧ v ≠ y :=
  ⟨fun k => PathTo.irrefl K.src (.step K.dir (k ▸ q)),fun k => PathTo.irrefl K.src (K.ts.trans (.step K.dir (k ▸ q))),
    fun k => PathTo.irrefl K.src (k ▸ q)⟩

theorem ys (K : Knot G r A B e x0 s t y m) : y ≠ s ∧ y ≠ t :=
  ⟨fun k => PathTo.irrefl K.src (.edge (k ▸ K.dir : 0 < m s s)),fun k => PathTo.irrefl K.src (K.ts.trans (.edge (k ▸ K.dir)))⟩

theorem ge (K : Knot G r A B e x0 s t y m) {v : V} (vr : v ≠ r) (vs : v ≠ s) :
    2 * outOf G m v ≤ A v + B v / 2 + into G m v := Nat.le_trans (Nat.le_add_right _ _) (K.bal v vr vs)

/-- `y` uses everything it gets. -/
theorem one_door (K : Knot G r A B e x0 s t y m) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (yr : y ≠ r) :
    2 * outOf G m y = A y + B y / 2 + into G m y := by
  apply Classical.byContradiction; intro ne
  have hy := K.ge yr K.ys.1
  have a := K.arcs; have os := K.os; have is1 := K.is1; have b1 := K.bs.1; have b2 := K.bs.2
  refine knot_pay (s:=s) bad (k:=addArcs (oneArc s y) (oneArc s y)) K.adj K.stop K.hit (fun u w => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
  · simp only [addArcs,oneArc]
    by_cases k : u = s ∧ w = y
    · rw [if_pos k,k.1,k.2]; omega
    · rw [if_neg k]; omega
  · rw [into_addArcs,into_oneArc,if_neg yr.symm]
  all_goals
    rw [into_addArcs,outOf_addArcs,into_oneArc,out_oneArc]
    by_cases k : v = s
    · subst k; simp only [if_true,if_neg K.ys.1.symm]; omega
    · have h := K.ge vr k
      simp only [if_neg k]
      by_cases k1 : v = y
      · subst k1; rw [if_pos rfl]; omega
      · rw [if_neg k1]; omega

/-- `y` sends nothing to an odd site. -/
theorem odd_next (K : Knot G r A B e x0 s t y m) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (yr : y ≠ r) {v : V}
    (h : 0 < m y v) (vr : v ≠ r) : B v % 2 = 0 := by
  apply Classical.byContradiction; intro o
  obtain ⟨vs,vt,vy⟩ := K.down (.edge h)
  have hy := K.ge yr K.ys.1
  have a := K.arcs; have os := K.os; have is1 := K.is1; have b1 := K.bs.1; have b2 := K.bs.2; have yo := K.yo
  have ys := K.ys.1
  refine knot_pay (s:=s) bad (k:=addArcs (addArcs (oneArc s y) (oneArc s y)) (oneArc y v)) K.adj K.stop K.hit (fun u w => ?_) ?_ (fun u ur => ?_) fun u ur => ?_
  · simp only [addArcs,oneArc]
    by_cases k : u = s ∧ w = y
    · rw [if_pos k,if_neg (fun k' => ys (k'.1.symm.trans k.1)),k.1,k.2]; omega
    · rw [if_neg k]
      by_cases k' : u = y ∧ w = v
      · rw [if_pos k',k'.1,k'.2]; omega
      · rw [if_neg k']; omega
  · rw [into_addArcs,into_addArcs,into_oneArc,into_oneArc,if_neg yr.symm,if_neg vr.symm]
  all_goals
    rw [into_addArcs,into_addArcs,outOf_addArcs,outOf_addArcs,into_oneArc,into_oneArc,out_oneArc,out_oneArc]
    by_cases k : u = s
    · subst k; simp only [if_true,if_neg ys.symm,if_neg (Ne.symm vs)]; omega
    · have h := K.ge ur k
      simp only [if_neg k]
      by_cases k1 : u = y
      · subst k1; simp only [if_true,if_neg (Ne.symm vy)]; omega
      · simp only [if_neg k1]
        by_cases k2 : u = v
        · subst k2; simp only [if_true]; omega
        · simp only [if_neg k2]; omega

/-- An empty-handed site after `y` that takes two arcs from `y` sends nothing to an odd site. -/
theorem odd_after (K : Knot G r A B e x0 s t y m) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (yr : y ≠ r) (by1 : B y = 1)
    {v c : V} (h : 2 ≤ m y v) (vr : v ≠ r) (b0 : B v = 0) (h' : 0 < m v c) (cr : c ≠ r) : B c % 2 = 0 := by
  apply Classical.byContradiction; intro o
  obtain ⟨vs,vt,vy⟩ := K.down (.edge (show 0 < m y v by omega))
  obtain ⟨cs,ct,cy⟩ := K.down (.step (show 0 < m y v by omega) (.edge h'))
  have cv : c ≠ v := fun k => PathTo.irrefl K.src (.edge (k ▸ h' : 0 < m v v))
  have hy := K.ge yr K.ys.1
  have a := K.arcs; have os := K.os; have is1 := K.is1; have b1 := K.bs.1; have b2 := K.bs.2; have yo := K.yo
  have ys := K.ys.1
  refine knot_pay (s:=s) bad (k:=addArcs (addArcs (oneArc s y) (oneArc s y)) (addArcs (addArcs (oneArc y v) (oneArc y v)) (oneArc v c)))
    K.adj K.stop K.hit (fun u w => ?_) ?_ (fun u ur => ?_) fun u ur => ?_
  · simp only [addArcs,oneArc]
    by_cases k : u = s ∧ w = y
    · rw [if_pos k,if_neg (fun k' => ys (k'.1.symm.trans k.1)),if_neg (fun k' => vs (k'.1.symm.trans k.1)),k.1,k.2]; omega
    · rw [if_neg k]
      by_cases k' : u = y ∧ w = v
      · rw [if_pos k',if_neg (fun k2 => vy (k2.1.symm.trans k'.1)),k'.1,k'.2]; omega
      · rw [if_neg k']
        by_cases k2 : u = v ∧ w = c
        · rw [if_pos k2,k2.1,k2.2]; omega
        · rw [if_neg k2]; omega
  · simp only [into_addArcs,into_oneArc,if_neg yr.symm,if_neg vr.symm,if_neg cr.symm]
  all_goals
    simp only [into_addArcs,outOf_addArcs,into_oneArc,out_oneArc]
    by_cases k : u = s
    · subst k; simp only [if_true,if_neg ys.symm,if_neg (Ne.symm vs),if_neg (Ne.symm cs)]; omega
    · have h := K.ge ur k
      simp only [if_neg k]
      by_cases k1 : u = y
      · subst k1; simp only [if_true,if_neg (Ne.symm vy),if_neg (Ne.symm cy)]; omega
      · simp only [if_neg k1]
        by_cases k2 : u = v
        · subst k2; simp only [if_true,if_neg (Ne.symm cv)]; omega
        · simp only [if_neg k2]
          by_cases k3 : u = c
          · subst k3; simp only [if_true]; omega
          · simp only [if_neg k3]; omega
end Knot
end Seven
#print axioms Seven.knot_of
#print axioms Seven.Knot.odd_after
