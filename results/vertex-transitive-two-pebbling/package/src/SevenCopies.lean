import SevenKnot

/-! # Explicit wins for two tied pairs with 2A + B = 7
    `s` and `t` are next to the even site `e`, `g` is a neighbour of `e` and of the root. `copies n a b` is `n` arcs from `a` to `b`.
    `hole_door`: a line into `t` wins if `g` is odd. `even_door`: one unit from elsewhere at `g` wins. `two_roads`, `one_road`: `s` and
    `t` reach a second door by solid sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

def copies (n : Nat) (a b : V) : Arcs V := fun u w => if u = a ∧ w = b then n else 0

theorem out_copies (n : Nat) (a b v : V) : outOf G (copies n a b) v = if v = a then n else 0 := by
  by_cases h : v = a
  · subst h; unfold outOf copies; simp only [true_and,if_true]; exact total_ite_eq G.nodup (G.complete b) n
  · rw [if_neg h]; exact total_zero_of_all_zero fun _ _ => by simp [copies,h]

theorem into_copies (n : Nat) (a b v : V) : into G (copies n a b) v = if v = b then n else 0 := by
  by_cases h : v = b
  · subst h; unfold into copies; simp only [and_true,if_true]; exact total_ite_eq G.nodup (G.complete a) n
  · rw [if_neg h]; exact total_zero_of_all_zero fun _ _ => by simp [copies,h]

theorem copies_adj {n : Nat} {a b u w : V} (h : G.adj a b) (k : 0 < copies n a b u w) : G.adj u w := by
  unfold copies at k
  by_cases q : u = a ∧ w = b
  · rw [q.1,q.2]; exact h
  · rw [if_neg q] at k; omega

theorem copies_stop {n : Nat} {a b : V} (h : a ≠ r) (w : V) : copies n a b r w = 0 := by
  unfold copies; exact if_neg fun q => h q.1.symm

/-- `pay` for arcs that need no price. -/
theorem win_of {m k : Arcs V} (adj : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0) (hit : 1 ≤ into G m r)
    (part : ∀ a b, k a b ≤ m a b) (kr : into G k r = 0)
    (low : ∀ v, v ≠ r → 4 * outOf G m v + into G k v ≤ 2 * A v + B v + 2 * into G m v + 2 * outOf G k v)
    (high : ∀ v, v ≠ r → 2 * outOf G m v + 2 * outOf G k v ≤ A v + 2 * B v + into G m v + into G k v) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  apply Classical.byContradiction; intro bad
  exact knot_pay (s:=r) bad adj stop hit part kr low high

/-- A line into `t`, and an odd door. -/
theorem hole_door {X : Board V} {m : Arcs V} {e g s t : V} (f : Flow G r X m) (src : Sourced G m) (sr : s ≠ r) (tr : t ≠ r) (er : e ≠ r)
    (st : s ≠ t) (se : G.adj s e) (te : G.adj t e) (eg : G.adj e g) (gr : G.adj g r) (gs : g ≠ s) (gt : g ≠ t)
    (vs : A s = 0 ∧ B s = 7) (vt : A t = 1 ∧ B t = 5) (bg : B g = 1)
    (ns : ¬ PathTo m s t) (ne : ¬ PathTo m e t) (i : 1 ≤ into G m t)
    (bal : ∀ v, PathTo m v t → 2 * outOf G m v ≤ A v + B v / 2 + into G m v) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  classical
  let l : Arcs V := fun a b => if PathTo m a t then m a b else 0
  have lo : ∀ v, outOf G l v = if PathTo m v t then outOf G m v else 0 := fun v => by
    by_cases h : PathTo m v t
    · rw [if_pos h]; exact total_congr fun w _ => if_pos h
    · rw [if_neg h]; exact total_zero_of_all_zero fun w _ => if_neg h
  have li : ∀ v, PathTo m v t ∨ v = t → into G l v = into G m v := fun v h => total_congr fun w _ => by
    by_cases k : 0 < m w v
    · exact if_pos (h.elim (fun p => .step k p) fun q => .edge (q ▸ k))
    · simp only [l]; split <;> omega
  have es := adj_ne se; have et := adj_ne te; have ge := adj_ne eg; have gR := adj_ne gr
  let k : Arcs V := addArcs (addArcs (copies 3 s e) (copies 3 t e)) (copies 3 e g)
  refine win_of (m:=addArcs l (addArcs k (copies 1 g r))) (k:=k) (fun a b h => ?_) (fun b => ?_) ?_ (fun a b => ?_) ?_ (fun v vr => ?_)
    fun v vr => ?_
  · by_cases h1 : 0 < l a b
    · refine f.adj a b ?_
      simp only [l] at h1; split at h1 <;> omega
    · by_cases h2 : 0 < copies 3 s e a b
      · exact copies_adj se h2
      · by_cases h3 : 0 < copies 3 t e a b
        · exact copies_adj te h3
        · by_cases h4 : 0 < copies 3 e g a b
          · exact copies_adj eg h4
          · refine copies_adj (n:=1) gr ?_
            simp only [addArcs,k] at h; omega
  · have : l r b = 0 := if_neg fun p => path_not_root f.stop p
    simp only [addArcs,k,this,copies_stop sr,copies_stop tr,copies_stop er,copies_stop gR]
  · simp only [k,into_addArcs,into_copies,if_true]; omega
  · simp only [addArcs]; omega
  · simp only [k,into_addArcs,into_copies,if_neg er.symm,if_neg gR.symm]
  all_goals
    simp only [k,into_addArcs,outOf_addArcs,into_copies,out_copies,lo,if_neg vr]
    have b := bal v
    have j := li v
    by_cases q1 : v = t
    · subst q1
      have nt : ¬ PathTo m v v := fun p => PathTo.irrefl src p
      rw [if_neg nt,li v (.inr rfl)]
      simp only [if_true,if_neg st.symm,if_neg et,if_neg gt.symm]; omega
    · by_cases q2 : v = s
      · subst q2; rw [if_neg ns]
        simp only [if_true,if_neg st,if_neg es,if_neg gs.symm]; omega
      · by_cases q3 : v = e
        · subst q3; rw [if_neg ne]
          simp only [if_true,if_neg et.symm,if_neg es.symm,if_neg ge]; omega
        · by_cases q4 : v = g
          · subst q4
            simp only [if_true,if_neg gs,if_neg gt,if_neg ge.symm]
            by_cases p : PathTo m v t
            · have := b p; rw [if_pos p,j (.inl p)]; omega
            · rw [if_neg p]; omega
          · simp only [if_neg q1,if_neg q2,if_neg q3,if_neg q4]
            by_cases p : PathTo m v t
            · have := b p; rw [if_pos p,j (.inl p)]; omega
            · rw [if_neg p]; omega

/-- `x` next to the door `g` gives one unit, with no use of `s` and `t`. -/
theorem even_door {e g s t x : V} (sr : s ≠ r) (tr : t ≠ r) (er : e ≠ r) (xr : x ≠ r) (st : s ≠ t) (se : G.adj s e) (te : G.adj t e)
    (eg : G.adj e g) (gr : G.adj g r) (xg : G.adj x g) (gs : g ≠ s) (gt : g ≠ t) (xs : x ≠ s) (xt : x ≠ t) (xe : x ≠ e)
    (vs : 2 * A s + B s = 7 ∧ 5 ≤ B s) (vt : 2 * A t + B t = 7 ∧ 5 ≤ B t) (vx : 2 ≤ A x + B x / 2) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have es := adj_ne se; have et := adj_ne te; have ge := adj_ne eg; have gR := adj_ne gr; have gx := adj_ne xg
  let k : Arcs V := addArcs (copies 2 s e) (copies 2 t e)
  refine win_of (m:=addArcs k (addArcs (copies 1 e g) (addArcs (copies 1 x g) (copies 1 g r)))) (k:=k) (fun a b h => ?_) (fun b => ?_) ?_
    (fun a b => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
  · by_cases h1 : 0 < copies 1 x g a b
    · exact copies_adj xg h1
    · by_cases h2 : 0 < copies 2 s e a b
      · exact copies_adj se h2
      · by_cases h3 : 0 < copies 2 t e a b
        · exact copies_adj te h3
        · by_cases h4 : 0 < copies 1 e g a b
          · exact copies_adj eg h4
          · refine copies_adj (n:=1) gr ?_
            simp only [addArcs,k] at h; omega
  · simp only [addArcs,k,copies_stop sr,copies_stop tr,copies_stop er,copies_stop gR,copies_stop xr]
  · simp only [k,into_addArcs,into_copies,if_true]; omega
  · simp only [addArcs]; omega
  · simp only [k,into_addArcs,into_copies,if_neg er.symm]
  all_goals
    simp only [k,into_addArcs,outOf_addArcs,into_copies,out_copies,if_neg vr]
    by_cases q1 : v = t
    · subst q1; simp only [if_true,if_neg st.symm,if_neg et,if_neg gt.symm,if_neg xt.symm]; omega
    · by_cases q2 : v = s
      · subst q2; simp only [if_true,if_neg st,if_neg es,if_neg gs.symm,if_neg xs.symm]; omega
      · by_cases q3 : v = e
        · subst q3; simp only [if_true,if_neg et.symm,if_neg es.symm,if_neg ge,if_neg xe.symm]; omega
        · by_cases q4 : v = g
          · subst q4; simp only [if_true,if_neg gs,if_neg gt,if_neg ge.symm,if_neg gx.symm]; omega
          · by_cases q5 : v = x
            · subst q5; simp only [if_true,if_neg xs,if_neg xt,if_neg xe,if_neg gx]; omega
            · simp only [if_neg q1,if_neg q2,if_neg q3,if_neg q4,if_neg q5]; omega

/-- A solid site `y` next to `s` and to the door `g`. -/
theorem solid_door {e g s t y : V} (sr : s ≠ r) (tr : t ≠ r) (er : e ≠ r) (yr : y ≠ r) (st : s ≠ t) (se : G.adj s e) (te : G.adj t e)
    (eg : G.adj e g) (gr : G.adj g r) (sy : G.adj s y) (yg : G.adj y g) (gs : g ≠ s) (gt : g ≠ t) (yt : y ≠ t) (ye : y ≠ e)
    (vs : 2 * A s + B s = 7 ∧ 5 ≤ B s) (vt : 2 * A t + B t = 7 ∧ 5 ≤ B t) (as : A s + A t = 1) (vy : A y = 1 ∧ B y = 1) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have es := adj_ne se; have et := adj_ne te; have ge := adj_ne eg; have gR := adj_ne gr; have gy := adj_ne yg; have ys := adj_ne sy
  let k : Arcs V := addArcs (addArcs (copies (2 - A s) s e) (copies (2 + A s) t e)) (copies 1 s y)
  refine win_of (m:=addArcs k (addArcs (copies 1 e g) (addArcs (copies 1 y g) (copies 1 g r)))) (k:=k) (fun a b h => ?_) (fun b => ?_) ?_
    (fun a b => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
  · by_cases h1 : 0 < copies 1 y g a b
    · exact copies_adj yg h1
    · by_cases h2 : 0 < copies (2 - A s) s e a b
      · exact copies_adj se h2
      · by_cases h3 : 0 < copies (2 + A s) t e a b
        · exact copies_adj te h3
        · by_cases h4 : 0 < copies 1 e g a b
          · exact copies_adj eg h4
          · by_cases h5 : 0 < copies 1 s y a b
            · exact copies_adj sy h5
            · refine copies_adj (n:=1) gr ?_
              simp only [addArcs,k] at h; omega
  · simp only [addArcs,k,copies_stop sr,copies_stop tr,copies_stop er,copies_stop gR,copies_stop yr]
  · simp only [k,into_addArcs,into_copies,if_true]; omega
  · simp only [addArcs]; omega
  · simp only [k,into_addArcs,into_copies,if_neg er.symm,if_neg yr.symm]
  all_goals
    simp only [k,into_addArcs,outOf_addArcs,into_copies,out_copies,if_neg vr]
    by_cases q1 : v = t
    · subst q1; simp only [if_true,if_neg st.symm,if_neg et,if_neg gt.symm,if_neg yt.symm]; omega
    · by_cases q2 : v = s
      · subst q2; simp only [if_true,if_neg st,if_neg es,if_neg gs.symm,if_neg ys]; omega
      · by_cases q3 : v = e
        · subst q3; simp only [if_true,if_neg et.symm,if_neg es.symm,if_neg ge,if_neg ye.symm]; omega
        · by_cases q4 : v = g
          · subst q4; simp only [if_true,if_neg gs,if_neg gt,if_neg ge.symm,if_neg gy.symm]; omega
          · by_cases q5 : v = y
            · subst q5; simp only [if_true,if_neg ys.symm,if_neg yt,if_neg ye,if_neg gy]; omega
            · simp only [if_neg q1,if_neg q2,if_neg q3,if_neg q4,if_neg q5]; omega

/-- `s` and `t` reach the door `b` by two solid sites. -/
theorem two_roads {s t y y' b : V} (sr : s ≠ r) (tr : t ≠ r) (yr : y ≠ r) (yr' : y' ≠ r) (st : s ≠ t) (yy : y ≠ y')
    (sy : G.adj s y) (ty : G.adj t y') (yb : G.adj y b) (yb' : G.adj y' b) (br : G.adj b r) (bs : b ≠ s) (bt : b ≠ t) (ys : y' ≠ s) (yt : y ≠ t)
    (vs : 5 ≤ B s) (vt : 5 ≤ B t) (vy : A y = 1 ∧ B y = 1) (vy' : A y' = 1 ∧ B y' = 1) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have n1 := adj_ne sy; have n2 := adj_ne ty; have n3 := adj_ne yb; have n4 := adj_ne yb'; have n5 := adj_ne br
  let k : Arcs V := addArcs (copies 1 s y) (copies 1 t y')
  refine win_of (m:=addArcs k (addArcs (copies 1 y b) (addArcs (copies 1 y' b) (copies 1 b r)))) (k:=k) (fun a c h => ?_) (fun c => ?_) ?_
    (fun a c => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
  · by_cases h1 : 0 < copies 1 s y a c
    · exact copies_adj sy h1
    · by_cases h2 : 0 < copies 1 t y' a c
      · exact copies_adj ty h2
      · by_cases h3 : 0 < copies 1 y b a c
        · exact copies_adj yb h3
        · by_cases h4 : 0 < copies 1 y' b a c
          · exact copies_adj yb' h4
          · refine copies_adj (n:=1) br ?_
            simp only [addArcs,k] at h; omega
  · simp only [addArcs,k,copies_stop sr,copies_stop tr,copies_stop yr,copies_stop yr',copies_stop n5]
  · simp only [k,into_addArcs,into_copies,if_true]; omega
  · simp only [addArcs]; omega
  · simp only [k,into_addArcs,into_copies,if_neg yr.symm,if_neg yr'.symm]
  all_goals
    simp only [k,into_addArcs,outOf_addArcs,into_copies,out_copies,if_neg vr]
    by_cases q1 : v = t
    · subst q1; simp only [if_true,if_neg st.symm,if_neg n2,if_neg yt.symm,if_neg bt.symm]; omega
    · by_cases q2 : v = s
      · subst q2; simp only [if_true,if_neg st,if_neg n1,if_neg ys.symm,if_neg bs.symm]; omega
      · by_cases q3 : v = y
        · subst q3; simp only [if_true,if_neg n1.symm,if_neg yt,if_neg yy,if_neg n3]; omega
        · by_cases q4 : v = y'
          · subst q4; simp only [if_true,if_neg ys,if_neg n2.symm,if_neg yy.symm,if_neg n4]; omega
          · by_cases q5 : v = b
            · subst q5; simp only [if_true,if_neg bs,if_neg bt,if_neg n3.symm,if_neg n4.symm]; omega
            · simp only [if_neg q1,if_neg q2,if_neg q3,if_neg q4,if_neg q5]; omega

/-- `s` and `t` reach the door `b` by the same solid site. -/
theorem one_road {s t y b : V} (sr : s ≠ r) (tr : t ≠ r) (yr : y ≠ r) (st : s ≠ t)
    (sy : G.adj s y) (ty : G.adj t y) (yb : G.adj y b) (br : G.adj b r) (bs : b ≠ s) (bt : b ≠ t)
    (vs : A s = 0 ∧ B s = 7) (vt : A t = 1 ∧ B t = 5) (vy : A y = 1 ∧ B y = 1) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have n1 := adj_ne sy; have n2 := adj_ne ty; have n3 := adj_ne yb; have n5 := adj_ne br
  let k : Arcs V := addArcs (copies 3 s y) (copies 2 t y)
  refine win_of (m:=addArcs k (addArcs (copies 2 y b) (copies 1 b r))) (k:=k) (fun a c h => ?_) (fun c => ?_) ?_
    (fun a c => ?_) ?_ (fun v vr => ?_) fun v vr => ?_
  · by_cases h1 : 0 < copies 3 s y a c
    · exact copies_adj sy h1
    · by_cases h2 : 0 < copies 2 t y a c
      · exact copies_adj ty h2
      · by_cases h3 : 0 < copies 2 y b a c
        · exact copies_adj yb h3
        · refine copies_adj (n:=1) br ?_
          simp only [addArcs,k] at h; omega
  · simp only [addArcs,k,copies_stop sr,copies_stop tr,copies_stop yr,copies_stop n5]
  · simp only [k,into_addArcs,into_copies,if_true]; omega
  · simp only [addArcs]; omega
  · simp only [k,into_addArcs,into_copies,if_neg yr.symm]
  all_goals
    simp only [k,into_addArcs,outOf_addArcs,into_copies,out_copies,if_neg vr]
    by_cases q1 : v = t
    · subst q1; simp only [if_true,if_neg st.symm,if_neg n2,if_neg bt.symm]; omega
    · by_cases q2 : v = s
      · subst q2; simp only [if_true,if_neg st,if_neg n1,if_neg bs.symm]; omega
      · by_cases q3 : v = y
        · subst q3; simp only [if_true,if_neg n1.symm,if_neg n2.symm,if_neg n3]; omega
        · by_cases q5 : v = b
          · subst q5; simp only [if_true,if_neg bs,if_neg bt,if_neg n3.symm]; omega
          · simp only [if_neg q1,if_neg q2,if_neg q3,if_neg q5]; omega
end Seven
#print axioms Seven.hole_door
#print axioms Seven.even_door
#print axioms Seven.solid_door
#print axioms Seven.two_roads
#print axioms Seven.one_road
