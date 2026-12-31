import SevenCopies

/-! # One centre: closed
    `Knot.road`: the line of the extra pebbles of `s` runs `s`, a solid site `y`, an empty door `b`, the root.
    `no_one_centre`: a six-pair loss has no single centre. The five even sites are the root, the centre `e`, a door `g` of `e`,
    a site served by `x0`, and one more, `b`. So `s` and `t` use the same door `b`, and one unit from each wins. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- `s` next to a solid neighbour of the root. -/
theorem near_solid {s y : V} (sr : s ≠ r) (sy : G.adj s y) (yR : G.adj y r) (vs : 5 ≤ B s) (vy : A y = 1 ∧ B y = 1) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have n1 := adj_ne sy; have n2 := adj_ne yR
  refine win_of (m:=addArcs (copies 1 s y) (copies 1 y r)) (k:=copies 1 s y) (fun a b h => ?_) (fun b => ?_) ?_
    (fun a b => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
  · by_cases h1 : 0 < copies 1 s y a b
    · exact copies_adj sy h1
    · refine copies_adj (n:=1) yR ?_
      simp only [addArcs] at h; omega
  · simp only [addArcs,copies_stop sr,copies_stop n2]
  · simp only [into_addArcs,into_copies,if_true]; omega
  · simp only [addArcs]; omega
  · simp only [into_copies,if_neg n2.symm]
  all_goals
    simp only [into_addArcs,outOf_addArcs,into_copies,out_copies,if_neg vr]
    by_cases q1 : v = s
    · subst q1; simp only [if_true,if_neg n1]; omega
    · by_cases q2 : v = y
      · subst q2; simp only [if_true,if_neg n1.symm]; omega
      · simp only [if_neg q1,if_neg q2]; omega

/-- The centre next to the root. -/
theorem centre_next {e s t : V} (sr : s ≠ r) (tr : t ≠ r) (st : s ≠ t) (se : G.adj s e) (te : G.adj t e) (eR : G.adj e r)
    (vs : 5 ≤ B s) (vt : 5 ≤ B t) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  have es := adj_ne se; have et := adj_ne te; have er := adj_ne eR
  let k : Arcs V := addArcs (copies 2 s e) (copies 2 t e)
  refine win_of (m:=addArcs k (copies 1 e r)) (k:=k) (fun a b h => ?_) (fun b => ?_) ?_
    (fun a b => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
  · by_cases h1 : 0 < copies 2 s e a b
    · exact copies_adj se h1
    · by_cases h2 : 0 < copies 2 t e a b
      · exact copies_adj te h2
      · refine copies_adj (n:=1) eR ?_
        simp only [addArcs,k] at h; omega
  · simp only [addArcs,k,copies_stop sr,copies_stop tr,copies_stop er]
  · simp only [k,into_addArcs,into_copies,if_true]; omega
  · simp only [addArcs]; omega
  · simp only [k,into_addArcs,into_copies,if_neg er.symm]
  all_goals
    simp only [k,into_addArcs,outOf_addArcs,into_copies,out_copies,if_neg vr]
    by_cases q1 : v = t
    · subst q1; simp only [if_true,if_neg st.symm,if_neg et]; omega
    · by_cases q2 : v = s
      · subst q2; simp only [if_true,if_neg st,if_neg es]; omega
      · by_cases q3 : v = e
        · subst q3; simp only [if_true,if_neg et.symm,if_neg es.symm]; omega
        · simp only [if_neg q1,if_neg q2,if_neg q3]; omega

/-- A door of the centre that has a pebble in the root layer. -/
theorem door_next {e g s t : V} (sr : s ≠ r) (tr : t ≠ r) (er : e ≠ r) (st : s ≠ t) (se : G.adj s e) (te : G.adj t e)
    (eg : G.adj e g) (gR : G.adj g r) (gs : g ≠ s) (gt : g ≠ t) (vs : 5 ≤ B s) (vt : 5 ≤ B t) (ag : 1 ≤ A g) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have es := adj_ne se; have et := adj_ne te; have ge := adj_ne eg; have gr := adj_ne gR
  let k : Arcs V := addArcs (copies 2 s e) (copies 2 t e)
  refine win_of (m:=addArcs k (addArcs (copies 1 e g) (copies 1 g r))) (k:=k) (fun a b h => ?_) (fun b => ?_) ?_
    (fun a b => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
  · by_cases h1 : 0 < copies 2 s e a b
    · exact copies_adj se h1
    · by_cases h2 : 0 < copies 2 t e a b
      · exact copies_adj te h2
      · by_cases h3 : 0 < copies 1 e g a b
        · exact copies_adj eg h3
        · refine copies_adj (n:=1) gR ?_
          simp only [addArcs,k] at h; omega
  · simp only [addArcs,k,copies_stop sr,copies_stop tr,copies_stop er,copies_stop gr]
  · simp only [k,into_addArcs,into_copies,if_true]; omega
  · simp only [addArcs]; omega
  · simp only [k,into_addArcs,into_copies,if_neg er.symm]
  all_goals
    simp only [k,into_addArcs,outOf_addArcs,into_copies,out_copies,if_neg vr]
    by_cases q1 : v = t
    · subst q1; simp only [if_true,if_neg st.symm,if_neg et,if_neg gt.symm]; omega
    · by_cases q2 : v = s
      · subst q2; simp only [if_true,if_neg st,if_neg es,if_neg gs.symm]; omega
      · by_cases q3 : v = e
        · subst q3; simp only [if_true,if_neg et.symm,if_neg es.symm,if_neg ge]; omega
        · by_cases q4 : v = g
          · subst q4; simp only [if_true,if_neg gs,if_neg gt,if_neg ge.symm]; omega
          · simp only [if_neg q1,if_neg q2,if_neg q3,if_neg q4]; omega

namespace Knot
variable {e x0 s t y : V} {m : Arcs V}

theorem root (K : Knot G r A B e x0 s t y m) {v w : V} (p : PathTo m v w) : v ≠ r := fun q => path_not_root K.stop (q ▸ p)

theorem yx (K : Knot G r A B e x0 s t y m) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (yr : y ≠ r) : y ≠ x0 := fun q => by
  have := K.one_door bad yr
  have h := K.bal y yr K.ys.1
  rw [if_pos q] at h; omega

theorem even_out (K : Knot G r A B e x0 s t y m) {v : V} (vr : v ≠ r) (vs : v ≠ s) (vt : v ≠ t) : outOf G m v ≤ into G m v := by
  have h := K.bal v vr vs
  have := K.low v vr vs vt
  omega

/-- How much enters a site after `y`, or `y`. `l` are losses on the way. -/
theorem in_le (K : Knot G r A B e x0 s t y m) {u : V} (l : V → Nat) (ls : l s = 0) (lt : l t = 0)
    (loss : ∀ v, v ≠ r → v ≠ s → v ≠ t → outOf G m v + l v ≤ into G m v) :
    into G m u + total G.verts (fun v => (open Classical in if PathTo m v u then l v else 0)) ≤ 3 := by
  classical
  have h := lines (G:=G) (m:=m) (Y:=fun v => PathTo m v u) (R:=fun v => v = u)
    (g:=fun v => (if v = t then 1 else 0) + ((if v = s then 1 else 0) + if v = s then 1 else 0)) (l:=l)
    (fun a b ab h => h.elim (fun p => .step ab p) fun q => .edge (q ▸ ab)) (fun v q p => PathTo.irrefl K.src (q ▸ p))
    (fun v p => by
      have ot := K.ot; have it := K.it; have os := K.os; have is1 := K.is1
      by_cases vt : v = t
      · subst vt; rw [if_pos rfl]; omega
      · by_cases vs : v = s
        · subst vs; simp only [if_true]; omega
        · have := loss v (K.root p) vs vt; omega)
  have a : total G.verts (fun v => if PathTo m v u then (if v = t then 1 else 0) + ((if v = s then 1 else 0) + if v = s then 1 else 0) else 0) ≤ 3 := by
    refine Nat.le_trans (total_le_total (g:=fun v => (if v = t then 1 else 0) + ((if v = s then 1 else 0) + if v = s then 1 else 0))
      fun v _ => by split <;> omega) ?_
    rw [total_add,total_add,total_ite_eq G.nodup (G.complete t),total_ite_eq G.nodup (G.complete s)]; omega
  have b : total G.verts (fun v => if v = u then into G m v else 0) = into G m u := by
    rw [← total_ite_eq G.nodup (G.complete u) (into G m u)]
    exact total_congr fun v _ => by by_cases q : v = u <;> simp [q]
  have c : total G.verts (fun v => (open Classical in if PathTo m v u then l v else 0)) = total G.verts (fun v => if PathTo m v u then l v else 0) :=
    total_congr fun v _ => by by_cases q : PathTo m v u <;> simp [q]
  rw [c]; omega

/-- The site `v` after `y` is even and uses all it gets, and no pair next to it is idle. -/
theorem exit_tight (K : Knot G r A B e x0 s t y m) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (yr : y ≠ r) {v : V}
    (h : 0 < m y v) (vr : v ≠ r) {d : Nat} (hd : d = 0 ∨ d = 1 ∧ G.adj x0 v ∧ 2 ≤ B x0 ∧ x0 ≠ r)
    (loose : d = 1 ∨ B v % 2 = 1 ∨ 2 * outOf G m v + 1 ≤ A v + B v / 2 + into G m v) : False := by
  obtain ⟨vs,vt,vy⟩ := K.down (.edge h)
  have hy := K.ge yr K.ys.1
  have a := K.arcs; have os := K.os; have is1 := K.is1; have b1 := K.bs.1; have b2 := K.bs.2; have yo := K.yo
  have ys := K.ys.1; have xy := K.yx bad yr; have xs := K.xs
  have xv : d = 1 → v ≠ x0 := fun q => (adj_ne (hd.resolve_left (by omega)).2.1).symm
  have xr : d = 1 → x0 ≠ r := fun q => (hd.resolve_left (by omega)).2.2.2
  have bx : d = 1 → 2 ≤ B x0 := fun q => (hd.resolve_left (by omega)).2.2.1
  have d1 : d ≤ 1 := by omega
  refine knot_pay (s:=s) bad (m:=addArcs m (copies d x0 v)) (k:=addArcs (addArcs (copies 2 s y) (copies 1 y v)) (copies d x0 v))
    (fun a b h => ?_) (fun b => ?_) ?_ (fun u w => ?_) ?_ (fun u ur => ?_) fun u ur => ?_
  · by_cases q : 0 < copies d x0 v a b
    · refine copies_adj (hd.resolve_left fun z => ?_).2.1 q
      subst z; unfold copies at q; split at q <;> omega
    · exact K.adj a b (by simp only [addArcs] at h; omega)
  · have := K.stop b
    by_cases q : d = 0
    · subst q; simp only [addArcs,copies,this,ite_self]
    · simp only [addArcs,this,copies_stop (xr (by omega))]
  · have := K.hit; rw [into_addArcs]; omega
  · simp only [addArcs,copies]
    by_cases k : u = s ∧ w = y
    · rw [if_pos k,if_neg (fun k' => ys (k'.1.symm.trans k.1)),k.1,k.2]; omega
    · rw [if_neg k]
      by_cases k' : u = y ∧ w = v
      · rw [if_pos k',k'.1,k'.2]; omega
      · rw [if_neg k']; omega
  · simp only [into_addArcs,into_copies,if_neg yr.symm,if_neg vr.symm]
  all_goals
    simp only [into_addArcs,outOf_addArcs,into_copies,out_copies]
    by_cases k : u = s
    · subst k; simp only [if_true,if_neg ys.symm,if_neg (Ne.symm vs),if_neg xs.symm]; omega
    · have h := K.ge ur k
      have h' := K.bal u ur k
      simp only [if_neg k]
      by_cases k1 : u = y
      · subst k1; simp only [if_true,if_neg (Ne.symm vy),if_neg xy]; omega
      · simp only [if_neg k1]
        by_cases k2 : u = v
        · subst k2
          by_cases q : d = 1
          · simp only [if_true,if_neg (xv q)]; omega
          · have : d = 0 := by omega
            subst this
            simp only [if_true,ite_self]; omega
        · by_cases k3 : u = x0
          · subst k3
            by_cases q : d = 1
            · have := bx q; rw [if_pos rfl] at h'; simp only [if_true,if_neg k2]; omega
            · have : d = 0 := by omega
              subst this; simp only [if_true,if_neg k2]; omega
          · simp only [if_neg k2,if_neg k3]; omega

/-- The same one site later, after an empty site `b`. -/
theorem after_tight (K : Knot G r A B e x0 s t y m) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (yr : y ≠ r) (by1 : B y = 1)
    {b v : V} (h2 : 2 ≤ m y b) (br : b ≠ r) (b0 : A b = 0 ∧ B b = 0) (h : 0 < m b v) (vr : v ≠ r)
    {d : Nat} (hd : d = 0 ∨ d = 1 ∧ G.adj x0 v ∧ 2 ≤ B x0 ∧ x0 ≠ r)
    (loose : d = 1 ∨ B v % 2 = 1 ∨ 2 * outOf G m v + 1 ≤ A v + B v / 2 + into G m v) : False := by
  obtain ⟨bs,bt,bY⟩ := K.down (.edge (show 0 < m y b by omega))
  obtain ⟨vs,vt,vy⟩ := K.down (.step (show 0 < m y b by omega) (.edge h))
  have vb : v ≠ b := fun k => PathTo.irrefl K.src (.edge (k ▸ h : 0 < m b b))
  have hy := K.ge yr K.ys.1
  have a := K.arcs; have os := K.os; have is1 := K.is1; have b1 := K.bs.1; have b2 := K.bs.2
  have ys := K.ys.1; have xy := K.yx bad yr; have xs := K.xs
  have xv : d = 1 → v ≠ x0 := fun q => (adj_ne (hd.resolve_left (by omega)).2.1).symm
  have xr : d = 1 → x0 ≠ r := fun q => (hd.resolve_left (by omega)).2.2.2
  have bx : d = 1 → 2 ≤ B x0 := fun q => (hd.resolve_left (by omega)).2.2.1
  have xb : d = 1 → b ≠ x0 := fun q k => by have := bx q; rw [← k] at this; omega
  have d1 : d ≤ 1 := by omega
  refine knot_pay (s:=s) bad (m:=addArcs m (copies d x0 v))
    (k:=addArcs (addArcs (copies 2 s y) (addArcs (copies 2 y b) (copies 1 b v))) (copies d x0 v))
    (fun a b h => ?_) (fun b => ?_) ?_ (fun u w => ?_) ?_ (fun u ur => ?_) fun u ur => ?_
  · by_cases q : 0 < copies d x0 v a b
    · refine copies_adj (hd.resolve_left fun z => ?_).2.1 q
      subst z; unfold copies at q; split at q <;> omega
    · exact K.adj a b (by simp only [addArcs] at h; omega)
  · have := K.stop b
    by_cases q : d = 0
    · subst q; simp only [addArcs,copies,this,ite_self]
    · simp only [addArcs,this,copies_stop (xr (by omega))]
  · have := K.hit; rw [into_addArcs]; omega
  · simp only [addArcs,copies]
    by_cases k : u = s ∧ w = y
    · rw [if_pos k,if_neg (fun k' => ys (k'.1.symm.trans k.1)),if_neg (fun k' => bs (k'.1.symm.trans k.1)),k.1,k.2]; omega
    · rw [if_neg k]
      by_cases k' : u = y ∧ w = b
      · rw [if_pos k',if_neg (fun k2 => bY (k2.1.symm.trans k'.1)),k'.1,k'.2]; omega
      · rw [if_neg k']
        by_cases k2 : u = b ∧ w = v
        · rw [if_pos k2,k2.1,k2.2]; omega
        · rw [if_neg k2]; omega
  · simp only [into_addArcs,into_copies,if_neg yr.symm,if_neg vr.symm,if_neg br.symm]
  all_goals
    simp only [into_addArcs,outOf_addArcs,into_copies,out_copies]
    by_cases k : u = s
    · subst k; simp only [if_true,if_neg ys.symm,if_neg (Ne.symm vs),if_neg (Ne.symm bs),if_neg xs.symm]; omega
    · have h := K.ge ur k
      have h' := K.bal u ur k
      simp only [if_neg k]
      by_cases k1 : u = y
      · subst k1; simp only [if_true,if_neg (Ne.symm vy),if_neg (Ne.symm bY),if_neg xy]; omega
      · simp only [if_neg k1]
        by_cases k4 : u = b
        · subst k4
          by_cases q : d = 1
          · simp only [if_true,if_neg (Ne.symm vb),if_neg (xb q)]; omega
          · have : d = 0 := by omega
            subst this
            simp only [if_true,if_neg (Ne.symm vb),ite_self]; omega
        · simp only [if_neg k4]
          by_cases k2 : u = v
          · subst k2
            by_cases q : d = 1
            · simp only [if_true,if_neg (xv q)]; omega
            · have : d = 0 := by omega
              subst this
              simp only [if_true,ite_self]; omega
          · by_cases k3 : u = x0
            · subst k3
              by_cases q : d = 1
              · have := bx q; rw [if_pos rfl] at h'; simp only [if_true,if_neg k2]; omega
              · have : d = 0 := by omega
                subst this; simp only [if_true,if_neg k2]; omega
            · simp only [if_neg k2,if_neg k3]; omega

/-- A neighbour of `t` is not reached after `s`. -/
theorem not_next (K : Knot G r A B e x0 s t y m) {v : V} (tv : G.adj t v) (q : PathTo m s v) : False := by
  obtain ⟨c,h,p⟩ := K.ts.first
  exact K.no t c v tv h (p.elim (fun p => p ▸ q) fun p => p.trans q)

/-- **The road.** `U` are the even sites that are known. Any two even sites outside `U` are equal. -/
theorem road (K : Knot G r A B e x0 s t y m) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {g w0 : V}
    (br0 : B r % 2 = 0) (xr : x0 ≠ r) (te : G.adj t e) (sm : ∀ v, v ≠ s → v ≠ t → v ≠ x0 → B v ≤ 1) (bx : 2 ≤ B x0)
    (yg : ¬ G.adj y g) (yR : ¬ G.adj y r) (sR : ¬ G.adj s r) (dg : A g = 0 ∧ B g = 0)
    (sv : x0 = w0 ∨ G.adj x0 w0)
    (one : ∀ u v, B u % 2 = 0 → B v % 2 = 0 → (u ≠ r ∧ u ≠ e ∧ u ≠ g ∧ u ≠ w0) → (v ≠ r ∧ v ≠ e ∧ v ≠ g ∧ v ≠ w0) → u = v) :
    A y = 1 ∧ B y = 1 ∧ ∃ b, G.adj y b ∧ G.adj b r ∧ B b % 2 = 0 ∧ (b ≠ r ∧ b ≠ e ∧ b ≠ g ∧ b ≠ w0) ∧ b ≠ s ∧ b ≠ t := by
  classical
  have sy := K.adj s y K.dir
  have yr : y ≠ r := fun q => sR (q ▸ sy)
  have tight := K.one_door bad yr
  have yx := K.yx bad yr
  obtain ⟨ys,yt⟩ := K.ys
  have quiet := fun v a b c => K.even_out (v:=v) a b c
  have iy3 := K.in_le (u:=y) (fun _ => 0) rfl rfl fun v a b c => by have := quiet v a b c; omega
  have iy := le_into (G:=G) m s y
  rw [K.arcs] at iy
  have ly := K.low y yr ys yt; rw [if_neg yx] at ly
  have by1 : B y = 1 := by have := sm y ys yt yx; have := K.yo; omega
  have ay : A y = 1 := by omega
  have oy : outOf G m y = 2 := by omega
  have iy' : into G m y = 3 := by omega
  -- the sites after `y`
  have exit : ∀ v, 0 < m y v → v ≠ r ∧ B v % 2 = 0 ∧ 2 * outOf G m v = A v + B v / 2 + into G m v ∧ v ≠ x0 ∧
      (v ≠ r ∧ v ≠ e ∧ v ≠ g ∧ v ≠ w0) := fun v h => by
    have vr : v ≠ r := fun q => yR (q ▸ K.adj y v h)
    obtain ⟨vs,vt,vy⟩ := K.down (.edge h)
    have ge := K.ge vr vs
    have none := fun l => K.exit_tight bad yr h vr (d:=0) (.inl rfl) l
    have ev : B v % 2 = 0 := by
      apply Classical.byContradiction; intro o; exact none (.inr (.inl (by omega)))
    have eq : 2 * outOf G m v = A v + B v / 2 + into G m v := by
      apply Classical.byContradiction; intro o; exact none (.inr (.inr (by omega)))
    have vx : v ≠ x0 := fun q => by have := K.bal v vr vs; rw [if_pos q] at this; omega
    refine ⟨vr,ev,eq,vx,vr,fun q => ?_,fun q => yg (q ▸ K.adj y v h),fun q => ?_⟩
    · exact K.not_next te (q ▸ .step K.dir (.edge h))
    · rcases sv with k | k
      · exact vx (q.trans k.symm)
      · exact K.exit_tight bad yr h vr (d:=1) (.inr ⟨rfl,q ▸ k,bx,xr⟩) (.inl rfl)
  obtain ⟨b,hb⟩ := of_out (show 0 < outOf G m y by omega)
  obtain ⟨br,be,bt',bx',nb⟩ := exit b hb
  have only : ∀ v, 0 < m y v → v = b := fun v h => by
    obtain ⟨_,a,_,_,c⟩ := exit v h
    exact one v b a be c nb
  have two' : m y b = 2 := (out_one (G:=G) only).symm.trans oy
  obtain ⟨bs,bt,bY⟩ := K.down (.edge hb)
  have ib := le_into (G:=G) m y b
  have ib2 := K.in_le (u:=b) (fun v => if v = y then 1 else 0) (if_neg ys.symm) (if_neg yt.symm) fun v a b c => by
    by_cases q : v = y
    · rw [if_pos q,q]; omega
    · rw [if_neg q]; have := quiet v a b c; omega
  have l1 : 1 ≤ total G.verts (fun v => (open Classical in if PathTo m v b then (if v = y then 1 else 0) else 0)) := by
    refine Nat.le_trans (Nat.le_of_eq (total_ite_eq G.nodup (G.complete y) 1).symm) (total_le_total fun v _ => ?_)
    by_cases q : v = y
    · subst q; rw [if_pos rfl,if_pos (.edge hb)]; exact Nat.le_refl _
    · rw [if_neg q]; exact Nat.zero_le _
  have lb := K.low b br bs bt; rw [if_neg bx'] at lb
  have b0 : A b = 0 ∧ B b = 0 := by omega
  have ob : outOf G m b = 1 := by omega
  obtain ⟨c,hc⟩ := of_out (show 0 < outOf G m b by omega)
  refine ⟨ay,by1,b,K.adj y b hb,?_,be,nb,bs,bt⟩
  apply Classical.byContradiction; intro nR
  have cr : c ≠ r := fun q => nR (q ▸ K.adj b c hc)
  have down : PathTo m y c := .step hb (.edge hc)
  obtain ⟨cs,ct,cy⟩ := K.down down
  have cb : c ≠ b := fun k => PathTo.irrefl K.src (.edge (k ▸ hc : 0 < m b b))
  have none := fun l => K.after_tight bad yr by1 (by omega) br b0 hc cr (d:=0) (.inl rfl) l
  have gec := K.ge cr cs
  have ev : B c % 2 = 0 := by
    apply Classical.byContradiction; intro o; exact none (.inr (.inl (by omega)))
  have eq : 2 * outOf G m c = A c + B c / 2 + into G m c := by
    apply Classical.byContradiction; intro o; exact none (.inr (.inr (by omega)))
  have cx : c ≠ x0 := fun q => by have := K.bal c cr cs; rw [if_pos q] at this; omega
  have ce : c ≠ e := fun q => K.not_next te (q ▸ .step K.dir down)
  have cw : c ≠ w0 := fun q => by
    rcases sv with k | k
    · exact cx (q.trans k.symm)
    · exact K.after_tight bad yr by1 (by omega) br b0 hc cr (d:=1) (.inr ⟨rfl,q ▸ k,bx,xr⟩) (.inl rfl)
  have cg : c = g := Classical.byContradiction fun q => cb (one c b ev be ⟨cr,ce,q,cw⟩ nb)
  have ic := le_into (G:=G) m b c
  have ic2 := K.in_le (u:=c) (fun v => (if v = y then 1 else 0) + if v = b then 1 else 0)
    (by simp only [if_neg ys.symm,if_neg bs.symm]) (by simp only [if_neg yt.symm,if_neg bt.symm]) fun v a' b' c' => by
    by_cases q : v = y
    · subst q; simp only [if_true,if_neg (Ne.symm bY)]; omega
    · by_cases k : v = b
      · subst k; simp only [if_true,if_neg q]; omega
      · simp only [if_neg q,if_neg k]; have := quiet v a' b' c'; omega
  have l2 : 2 ≤ total G.verts (fun v => (open Classical in if PathTo m v c then ((if v = y then 1 else 0) + if v = b then 1 else 0) else 0)) := by
    have : total G.verts (fun v => (if v = y then 1 else 0) + if v = b then 1 else 0) = 2 := by
      rw [total_add,total_ite_eq G.nodup (G.complete y),total_ite_eq G.nodup (G.complete b)]
    refine Nat.le_trans (Nat.le_of_eq this.symm) (total_le_total fun v _ => ?_)
    by_cases q : v = y
    · subst q; rw [if_pos (down : PathTo m v c)]; exact Nat.le_refl _
    · by_cases k : v = b
      · subst k; rw [if_pos (.edge hc : PathTo m v c)]; exact Nat.le_refl _
      · simp only [if_neg q,if_neg k]; exact Nat.zero_le _
  subst cg
  omega
end Knot

/-- Five even sites, four of them known. -/
theorem fifth {p : V → Prop} {a b c d : V} (five : sites G p = 5) (pa : p a) (pb : p b) (pc : p c) (pd : p d) (ab : b ≠ a) (ac : c ≠ a)
    (bc : c ≠ b) (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) {u v : V} (pu : p u) (pv : p v)
    (nu : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d) (nv : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d) : u = v := by
  apply Classical.byContradiction; intro ne
  have k1 := sites_drop (G:=G) (p:=p) (a:=a) pa
  have k2 := sites_drop (G:=G) (p:=fun v => p v ∧ v ≠ a) (a:=b) ⟨pb,ab⟩
  have k3 := sites_drop (G:=G) (p:=fun v => (p v ∧ v ≠ a) ∧ v ≠ b) (a:=c) ⟨⟨pc,ac⟩,bc⟩
  have k4 := sites_drop (G:=G) (p:=fun v => ((p v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) (a:=d) ⟨⟨⟨pd,da⟩,db⟩,dc⟩
  have k5 := sites_drop (G:=G) (p:=fun v => (((p v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) ∧ v ≠ d) (a:=u) ⟨⟨⟨⟨pu,nu.1⟩,nu.2.1⟩,nu.2.2.1⟩,nu.2.2.2⟩
  have k6 := sites_drop (G:=G) (p:=fun w => ((((p w ∧ w ≠ a) ∧ w ≠ b) ∧ w ≠ c) ∧ w ≠ d) ∧ w ≠ u) (a:=v)
    ⟨⟨⟨⟨⟨pv,nv.1⟩,nv.2.1⟩,nv.2.2.1⟩,nv.2.2.2⟩,Ne.symm ne⟩
  omega

/-- **One centre: closed.** -/
theorem no_one_centre {c : Connected G} (L : SixLoss G c r A B) (d : Within G r) {e x0 : V} (O : OneCentre G r B e x0)
    (far : ∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
      ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) : False := by
  obtain ⟨s,t,st,Q,T,vs,vt,ax,sm⟩ := L.one_centre_left d O far
  have S := L.solo d O
  have bad := L.s.bad
  obtain ⟨px,px3⟩ := O.pair
  obtain ⟨w0,we,wr,sv⟩ := O.other
  have off := L.off x0 px
  have nx : ∀ {v}, Tied G r B e v → v ≠ x0 := fun K k => S.xt (k ▸ K)
  have only : ∀ v, Tied G r B e v → v = s ∨ v = t := fun v K => by
    by_cases a : v = s
    · exact .inl a
    · by_cases b : v = t
      · exact .inr b
      · have := sm v a b (nx K); have := K.b; omega
  -- the centre is two steps from the root, and its door `g` is empty
  have near := L.far_one d O
  have eR : ¬ G.adj e r := fun k => bad (centre_next Q.xr T.xr st Q.xe T.xe k (by omega) (by omega))
  obtain ⟨g,eg,gR⟩ := near.resolve_left eR
  have gr := adj_ne gR
  have gs : g ≠ s := fun q => Q.off (q ▸ gR)
  have gt : g ≠ t := fun q => T.off (q ▸ gR)
  have gx : g ≠ x0 := fun q => off (q ▸ gR)
  have ag : A g = 0 := by
    apply Classical.byContradiction; intro no
    exact bad (door_next Q.xr T.xr S.er st Q.xe T.xe eg gR gs gt (by omega) (by omega) (by omega))
  have bg : B g = 0 := by
    apply Classical.byContradiction; intro no
    have b1 : B g = 1 := by have := sm g gs gt gx; omega
    obtain ⟨m,H⟩ := S.lend Q
    obtain ⟨h2,h3⟩ := H.rest t T st.symm
    obtain ⟨c,h⟩ := of_out (show 0 < outOf G m t by omega)
    have te : 0 < m t e := h3 (by omega) c h ▸ h
    refine bad (hole_door (X:=debt A B s) H.f H.src Q.xr T.xr S.er st Q.xe T.xe eg gR gs gt vs vt b1 (Tense.of_no H.no te Q)
      (Tense.not_e H.src te) (by omega) fun v q => ?_)
    have := H.f.bal v (Tense.not_root H.f q)
    rwa [debt_at,if_neg (fun k : v = s => Tense.of_no H.no te Q (k ▸ q))] at this
  have xs := (nx Q).symm; have xt := (nx T).symm
  have xe : x0 ≠ e := fun q => by have h1 := S.de; rw [← q] at h1; omega
  have wg : w0 ≠ g := fun q => by
    rcases sv.2.2 with k | k
    · exact gx (q.symm.trans k.symm)
    · exact bad (even_door Q.xr T.xr S.er S.xr st Q.xe T.xe eg gR (q ▸ k) gs gt xs xt xe (by omega) (by omega) (by omega))
  have five : sites G (fun v => B v % 2 = 0) = 5 := (sites_evens (G:=G) B).trans L.five
  have br := L.s.br
  have one : ∀ u v, B u % 2 = 0 → B v % 2 = 0 → (u ≠ r ∧ u ≠ e ∧ u ≠ g ∧ u ≠ w0) → (v ≠ r ∧ v ≠ e ∧ v ≠ g ∧ v ≠ w0) → u = v :=
    fun u v pu pv nu nv => fifth (G:=G) (p:=fun v => B v % 2 = 0) five (by rw [br]) O.ee (by rw [bg]) sv.2.1 O.er gr (adj_ne eg).symm
      wr we wg pu pv nu nv
  have road : ∀ {s t : V}, s ≠ t → Tied G r B e s → Tied G r B e t → (2 * A s + B s = 7 ∧ 5 ≤ B s) → (2 * A t + B t = 7 ∧ 5 ≤ B t) →
      (A s + A t = 1) → (∀ v, Tied G r B e v → v = s ∨ v = t) → (∀ v, v ≠ s → v ≠ t → v ≠ x0 → B v ≤ 1) → g ≠ s → g ≠ t →
      ∃ y b, G.adj s y ∧ y ≠ r ∧ y ≠ t ∧ (A y = 1 ∧ B y = 1) ∧ G.adj y b ∧ G.adj b r ∧ B b % 2 = 0 ∧
        (b ≠ r ∧ b ≠ e ∧ b ≠ g ∧ b ≠ w0) ∧ b ≠ s ∧ b ≠ t := by
    intro s t st Q T vs vt sum only sm gs gt
    obtain ⟨y,m,K⟩ := knot_of S Q T st vs vt only
    have sy := K.adj s y K.dir
    have yr : y ≠ r := fun q => Q.off (q ▸ sy)
    have tight := K.one_door bad yr
    have yx := K.yx bad yr
    have quiet := fun v a b c => K.even_out (v:=v) a b c
    have iy3 := K.in_le (u:=y) (fun _ => 0) rfl rfl fun v a b c => by have := quiet v a b c; omega
    have iy := le_into (G:=G) m s y
    rw [K.arcs] at iy
    have ly := K.low y yr K.ys.1 K.ys.2; rw [if_neg yx] at ly
    have by1 : B y = 1 := by have := sm y K.ys.1 K.ys.2 yx; have := K.yo; omega
    have vy : A y = 1 ∧ B y = 1 := by omega
    have ye : y ≠ e := fun q => by have := S.ee; rw [← q] at this; omega
    obtain ⟨_,_,b,yb,bR,be,nb,bs,bt⟩ := K.road bad (g:=g) (w0:=w0) (by rw [br]) S.xr T.xe sm px
      (fun k => bad (solid_door Q.xr T.xr S.er yr st Q.xe T.xe eg gR sy k gs gt K.ys.2 ye vs vt sum vy))
      (fun k => bad (near_solid Q.xr sy k (by omega) vy)) Q.off ⟨ag,bg⟩ sv.2.2 one
    exact ⟨y,b,sy,yr,K.ys.2,vy,yb,bR,be,nb,bs,bt⟩
  obtain ⟨y,b,sy,yr,yt,vy,yb,bR,be,nb,bs,bt⟩ := road st Q T (by omega) (by omega) (by omega) only sm gs gt
  obtain ⟨y',b',ty,yr',ys,vy',yb',bR',be',nb',_,_⟩ := road st.symm T Q (by omega) (by omega) (by omega) (fun v K => (only v K).symm)
    (fun v a b k => sm v b a k) gt gs
  have bb := one b' b be' be nb' nb
  rw [bb] at yb'
  by_cases q : y = y'
  · subst q
    exact bad (one_road Q.xr T.xr yr st sy ty yb bR bs bt vs vt vy)
  · exact bad (two_roads Q.xr T.xr yr yr' st q sy ty yb yb' bR bs bt ys yt (by omega) (by omega) vy vy')
end Seven
#print axioms Seven.no_one_centre
#print axioms Seven.Knot.exit_tight
#print axioms Seven.Knot.after_tight
#print axioms Seven.Knot.road
