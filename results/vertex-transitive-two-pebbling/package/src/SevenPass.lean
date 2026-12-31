import SevenLoan

/-! # Paths in a flow
    `cut_path`: one line from `a` to `b` can be removed from an acyclic flow.
    `straight_flow`: a win has an acyclic flow without shortcuts: if `a` leads to `b` and they are adjacent, `a` sends to `b`.
    `Clash.closed`, `Clash.after`: in a clash at `b` every line passes through `b`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {m : Arcs V} {S : V → Prop}

theorem take_out {u w : V} (h : 0 < m u w) (x : V) : outOf G (take m u w) x + (if x = u then 1 else 0) = outOf G m x := by
  have := out_put (G:=G) (take m u w) u w x; rw [put_take h] at this; omega
theorem take_into {u w : V} (h : 0 < m u w) (x : V) : into G (take m u w) x + (if x = w then 1 else 0) = into G m x := by
  have := into_put (G:=G) (take m u w) u w x; rw [put_take h] at this; omega
theorem take_le (m : Arcs V) (u w a b : V) : take m u w a b ≤ m a b := Nat.sub_le _ _
theorem take_other {u w a b : V} (n : a ≠ u) : take m u w a b = m a b := by
  unfold take; rw [if_neg fun q => n q.1]; rfl

/-- One line from `a` to `b` is removed. -/
structure CutPath (G : Graph V) (m m' : Arcs V) (a b : V) : Prop where
  le : ∀ u v, m' u v ≤ m u v
  same : ∀ u v, u ≠ a → ¬ PathTo m a u → m' u v = m u v
  keep : ∀ v, outOf G m' v + into G m v + (if v = a then 1 else 0) = outOf G m v + into G m' v + (if v = b then 1 else 0)
  out : outOf G m' a + 1 = outOf G m a
  into : into G m' b + 1 = into G m b

theorem cut_path (src : Sourced G m) {a b : V} (p : PathTo m a b) : ∃ m', CutPath G m m' a b := by
  induction p with
  | @edge a b h =>
    have ne : a ≠ b := fun q => by rw [q] at h; exact PathTo.irrefl src (.edge h)
    refine ⟨take m a b,take_le m a b,fun u v n _ => take_other n,fun v => ?_,?_,?_⟩
    · have := take_out (G:=G) h v; have := take_into (G:=G) h v; omega
    · have := take_out (G:=G) h a; rw [if_pos rfl] at this; exact this
    · have := take_into (G:=G) h b; rw [if_pos rfl] at this; exact this
  | @step a w b h q ih =>
    obtain ⟨m1,c⟩ := ih
    have aw : a ≠ w := fun e => by rw [e] at h; exact PathTo.irrefl src (.edge h)
    have wb : w ≠ b := fun e => by rw [e] at q; exact PathTo.irrefl src q
    have ab : a ≠ b := fun e => by rw [e] at h; exact PathTo.irrefl src (.step h q)
    have nwa : ¬ PathTo m w a := fun p => PathTo.irrefl src (.step h p)
    have arc : ∀ v, m1 a v = m a v := fun v => c.same a v aw nwa
    have h1 : 0 < m1 a w := by rw [arc]; exact h
    have oa : outOf G m1 a = outOf G m a := total_congr fun v _ => arc v
    refine ⟨take m1 a w,fun u v => Nat.le_trans (take_le _ _ _ _ _) (c.le u v),fun u v n k => ?_,fun v => ?_,?_,?_⟩
    · rw [take_other n]
      refine c.same u v (fun e => k (by rw [e]; exact .edge h)) (fun p => k (.step h p))
    · have h2 := take_out (G:=G) h1 v; have h3 := take_into (G:=G) h1 v; have h4 := c.keep v
      omega
    · have := take_out (G:=G) h1 a; rw [if_pos rfl] at this; omega
    · have := take_into (G:=G) h1 b; rw [if_neg wb.symm] at this; have := c.into; omega

theorem CutPath.out_le {m' : Arcs V} {a b : V} (c : CutPath G m m' a b) (v : V) : outOf G m' v ≤ outOf G m v :=
  total_le_total fun w _ => c.le v w
theorem CutPath.into_le {m' : Arcs V} {a b : V} (c : CutPath G m m' a b) (v : V) : Seven.into G m' v ≤ Seven.into G m v :=
  total_le_total fun w _ => c.le w v

/-- **No shortcuts.** -/
theorem straight_flow {C : Board V} (h : Solves G C r) :
    ∃ m, Flow G r C m ∧ Sourced G m ∧ ∀ a b, G.adj a b → PathTo m a b → 0 < m a b := by
  obtain ⟨m,f⟩ := flow_of_win h
  have all : ∀ (k : Nat) (m : Arcs V), size G m = k → Flow G r C m →
      ∃ m, Flow G r C m ∧ Sourced G m ∧ ∀ a b, G.adj a b → PathTo m a b → 0 < m a b := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m e f
      by_cases src : Sourced G m
      · by_cases ok : ∀ a b, G.adj a b → PathTo m a b → 0 < m a b
        · exact ⟨m,f,src,ok⟩
        · have : ∃ a b, G.adj a b ∧ PathTo m a b ∧ m a b = 0 := by
            apply Classical.byContradiction; intro no
            exact ok fun a b x y => Nat.pos_of_ne_zero fun z => no ⟨a,b,x,y,z⟩
          obtain ⟨a,b,adj,p,zero⟩ := this
          have ar : a ≠ r := fun q => by rw [q] at p; exact path_not_root f.stop p
          obtain ⟨w,mw,q⟩ := p.first
          have wb : w ≠ b := fun e => by rw [e] at mw; omega
          have q := q.resolve_left wb
          have wr : w ≠ r := fun e => by rw [e] at q; exact path_not_root f.stop q
          have aw : a ≠ w := fun e => by rw [← e] at mw; exact PathTo.irrefl src (.edge mw)
          have ab : a ≠ b := adj_ne adj
          have nwa : ¬ PathTo m w a := fun p => PathTo.irrefl src (.step mw p)
          obtain ⟨m1,c⟩ := cut_path src q
          have arc : 0 < m1 a w := by rw [c.same a w aw nwa]; exact mw
          have small : size G m1 < size G m := total_lt (fun x _ => c.out_le x) (G.complete w) (by have := c.out; omega)
          have sz : size G (put (take m1 a w) a b) = size G m1 := by
            have h1 := size_put (G:=G) (take m1 a w) a w
            rw [put_take arc] at h1; rw [size_put]; omega
          refine ih _ (by rw [sz]; omega) (put (take m1 a w) a b) rfl ⟨fun x y h => ?_,fun y => ?_,?_,fun v vr => ?_⟩
          · unfold put at h
            by_cases k : x = a ∧ y = b
            · rw [k.1,k.2]; exact adj
            · rw [if_neg k] at h
              have := take_le m1 a w x y; have := c.le x y
              exact f.adj x y (by omega)
          · have := f.stop y; have := c.le r y; have := take_le m1 a w r y
            unfold put; rw [if_neg fun k => ar k.1.symm]; omega
          · have h1 := f.hit
            have h2 := c.keep r
            have z : ∀ {n : Arcs V}, (∀ y, n r y = 0) → outOf G n r = 0 := fun h => total_zero_of_all_zero fun y _ => h y
            rw [z f.stop,z fun y => by have := f.stop y; have := c.le r y; omega,if_neg wr.symm] at h2
            have h3 := take_into (G:=G) arc r
            rw [if_neg wr.symm] at h3
            rw [into_put]; omega
          · have h1 := f.bal v vr
            have h2 := c.keep v
            have h3 := take_into (G:=G) arc v
            have h4 := take_out (G:=G) arc v
            have h5 := c.out_le v
            have h6 := c.out
            rw [into_put,out_put]
            by_cases e1 : v = a
            · subst e1; rw [if_neg aw] at h2 h3; rw [if_pos rfl] at h4; rw [if_neg ab] at h2 ⊢; rw [if_pos rfl]; omega
            · by_cases e2 : v = w
              · subst e2; rw [if_pos rfl] at h2 h3; rw [if_neg e1] at h4 ⊢; rw [if_neg wb] at h2 ⊢; omega
              · rw [if_neg e2] at h2 h3; rw [if_neg e1] at h4 ⊢; omega
      · obtain ⟨m',f',lt⟩ := f.shrink src
        exact ih _ (by omega) m' rfl f'
  exact all _ m rfl f

/-- Nothing leaves the sites before `b` except to `b`. -/
theorem Clash.closed {x y b : V} (C : Clash G m S x y b) (F : Four G r m S) {a c : V} (p : PathTo m a b) (h : 0 < m a c) :
    c = b ∨ PathTo m c b := by
  classical
  apply Classical.byContradiction; intro no
  let n : Arcs V := fun u v => if v = b ∨ PathTo m v b then m u v else 0
  have le : ∀ u v, n u v ≤ m u v := fun u v => by simp only [n]; split <;> omega
  have ins : ∀ v, v = b ∨ PathTo m v b → Seven.into G n v = Seven.into G m v := fun v q =>
    total_congr fun u _ => if_pos q
  have h := lines (G:=G) (m:=n) (Y:=fun v => PathTo m v b) (R:=fun v => v = b) (g:=fun v => if S v then 1 else 0)
    (l:=fun v => if v = a then 1 else 0) ?_ ?_ ?_
  · have e1 : total G.verts (fun v => if v = b then Seven.into G n v else 0) = 4 := by
      have : (fun v => if v = b then Seven.into G n v else 0) = fun v => if v = b then Seven.into G n b else 0 := by
        funext v; by_cases q : v = b
        · subst q; rfl
        · simp [q]
      rw [this,total_ite_eq G.nodup (G.complete b),ins b (.inl rfl),C.four]
    have e2 : total G.verts (fun v => if PathTo m v b then (if v = a then 1 else 0) else 0) = 1 := by
      have : (fun v => if PathTo m v b then (if v = a then 1 else 0) else 0) = fun v => if v = a then 1 else 0 := by
        funext v; by_cases q : v = a
        · subst q; simp [p]
        · simp [q]
      rw [this,total_ite_eq G.nodup (G.complete a)]
    have e3 : total G.verts (fun v => if PathTo m v b then (if S v then 1 else 0) else 0) ≤ sites G S := by
      unfold sites; refine total_le_total fun v _ => ?_
      by_cases q : PathTo m v b <;> simp [q]
    have := F.four
    rw [e1,e2] at h; omega
  · intro u v p' q
    exact q.elim (fun k => .step (Nat.lt_of_lt_of_le p' (le u v)) k) fun e => .edge (e ▸ Nat.lt_of_lt_of_le p' (le u v))
  · intro v q k; rw [q] at k; exact PathTo.irrefl F.src k
  · intro v q
    have vr : v ≠ r := fun e => by rw [e] at q; exact path_not_root F.stop q
    have g := F.gain v vr
    rw [sites_at] at g
    show outOf G n v + (if v = a then 1 else 0) ≤ Seven.into G n v + if S v then 1 else 0
    rw [ins v (.inr q)]
    by_cases e : v = a
    · subst e
      have : outOf G n v < outOf G m v := total_lt (fun w _ => le v w) (G.complete c) (by simp only [n,if_neg no]; exact h)
      rw [if_pos rfl]; omega
    · have : outOf G n v ≤ outOf G m v := total_le_total fun w _ => le v w
      rw [if_neg e]; omega

theorem Clash.pass {x y b : V} (C : Clash G m S x y b) (F : Four G r m S) {u v : V} (p : PathTo m u v) :
    PathTo m u b → v = b ∨ PathTo m v b ∨ PathTo m b v := by
  induction p with
  | edge h => intro q; exact (C.closed F q h).imp id .inl
  | step h p ih =>
    intro q
    rcases C.closed F q h with e | e
    · exact .inr (.inr (e ▸ p))
    · exact ih e

/-- Every used site is `b`, before `b` or after `b`. -/
theorem Clash.after {x y b : V} (C : Clash G m S x y b) (F : Four G r m S) {v : V} (h : 0 < into G m v) :
    v = b ∨ PathTo m v b ∨ PathTo m b v := by
  classical
  obtain ⟨u0,h0⟩ := of_into h
  obtain ⟨u,pu,first⟩ := first_of (G:=G) (T:=fun u => PathTo m u v) F.src ⟨u0,.edge h0⟩
  have zero : into G m u = 0 := by
    apply Nat.eq_zero_of_not_pos; intro q
    obtain ⟨y,hy⟩ := of_into q
    exact first y (.step hy pu) (.edge hy)
  have ur : u ≠ r := fun e => by rw [e] at pu; exact path_not_root F.stop pu
  have g := F.gain u ur
  rw [sites_at] at g
  have o := pu.out_pos (G:=G)
  have su : S u := Classical.byContradiction fun n => by rw [if_neg n] at g; omega
  exact C.pass F pu (C.all u su)
end Seven
#print axioms Seven.straight_flow
#print axioms Seven.Clash.after
