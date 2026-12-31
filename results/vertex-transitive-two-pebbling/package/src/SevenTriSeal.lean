import SevenTri

/-! # The 3-3 split, sealed: `w` and `w'` cannot cut both centres off the root
    By the price every unit reaches `w` or `w'` off `e`, `f` and any further site. Two units of different kinds never reach different doors disjointly, so all units miss
    the same door, say `w'`. Then the three units of `f` reach `w` together, on top of the one from `e`: four pebbles on `w`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B D : Board V}


namespace Tri
variable {e f w w' : V} {τ η : V → Nat}

/-- What `w`, `w'` cutting off `e` and `f` means for a unit. -/
theorem seal_gate (S : Tri G r A B e f w w' τ η) (he : ¬ Way G (Op r [w,w']) r e) (hf : ¬ Way G (Op r [w,w']) r f) {x : V}
    (hx : τ x ≠ 0 ∨ η x ≠ 0) {d : V} (xd : x ≠ d) : Way G (Op r [d,e,f,w,w']) w x ∨ Way G (Op r [d,e,f,w,w']) w' x := by
  have nx : x ≠ r ∧ x ≠ e ∧ x ≠ f ∧ x ≠ w ∧ x ≠ w' := hx.elim S.ne_t S.ne_y
  have ox : Op r [w,w'] x := ⟨nx.1,by simp [nx]⟩
  have tx : ¬ Way G (Op r [w,w']) r x := fun q => hx.elim (fun h => he (.step (G.symm (S.te x h).1) ox q)) fun h => hf (.step (G.symm (S.yf x h).1) ox q)
  have sub : ∀ v, v ∈ [w,w'] → v ∈ [d,e,f,w,w'] := fun v h => by simp at h ⊢; grind
  rcases gate_any S.up (l:=[d,e,f,w,w']) (by simp) nx.1 (by simp [nx,xd]) with q | ⟨z,zl,zr,q,q'⟩
  · exact absurd (Op.sub sub q) tx
  · by_cases zw : z = w
    · exact .inl (zw ▸ q)
    · by_cases zw' : z = w'
      · exact .inr (zw' ▸ q)
      · exact absurd (way_join (Op.sub sub q) ⟨zr,by simp [zw,zw']⟩ (Op.sub sub q')) tx

/-- Two units of different kinds miss a common door. -/
theorem miss_one (S : Tri G r A B e f w w' τ η) (he : ¬ Way G (Op r [w,w']) r e) (hf : ¬ Way G (Op r [w,w']) r f) {t y : V}
    (ht : τ t ≠ 0) (hy : η y ≠ 0) : (¬ Way G (Op r [e,f,w,w']) w' t ∧ ¬ Way G (Op r [e,f,w,w']) w' y) ∨
      (¬ Way G (Op r [e,f,w,w']) w t ∧ ¬ Way G (Op r [e,f,w,w']) w y) := by
  have nt := S.ne_t ht
  have ny := S.ne_y hy
  have t0 : η t = 0 := (S.priv t).resolve_left ht
  have y0 : τ y = 0 := (S.priv y).resolve_right hy
  have ty : t ≠ y := fun q => ht (q ▸ y0)
  obtain ⟨D1,l1,w1,u1,k1⟩ := S.half S.bad (fun v => by have := S.units v; omega) ht
  obtain ⟨D2,l2,w2,u2,k2⟩ := S.swap.half l1 (fun v => by
    by_cases vw : v = w
    · have := S.y0 (v:=v) (by rw [vw]; unfold Op; simp); omega
    · have := k1 v vw; have := S.units v; have := S.priv v; omega) hy
  have pos : ∀ v, Op r [e,f] v → 1 ≤ D2 v := fun v h => by
    by_cases vw : v = w
    · subst vw; have := k2 v S.ww; have := S.y0 (v:=v) (by unfold Op; simp); omega
    · by_cases vw' : v = w'
      · subst vw'; omega
      · have o : Op r [e,f,w,w'] v := ⟨h.1,by have := h.2; simp at this ⊢; exact ⟨this.1,this.2,vw,vw'⟩⟩
        have := S.one o; have := k1 v vw; have := k2 v vw'; omega
  have d2t : 3 ≤ D2 t := by have := S.one (S.te t ht).2; have := k2 t nt.2.2.2.2; omega
  have d2y : 3 ≤ D2 y := by have := S.one (S.yf y hy).2; have := k1 y ny.2.2.2.1; omega
  obtain ⟨d,ct,cy⟩ := ship_two l2 (Pass:=Op r [e,f]) ty (fun q => q.1 rfl) nt.1 ny.1 (by omega) (by omega) (fun _ => d2t) (fun _ => d2y) pos
  have ow : Op r [e,f] w := ⟨S.wr,by simp [S.ew.symm,S.fw.symm]⟩
  have ow' : Op r [e,f] w' := ⟨S.wr',by simp [S.ew'.symm,S.fw'.symm]⟩
  -- a unit off `d` cannot reach a door other than `d` clear of `d`
  have key : ∀ {x s}, ¬ Way G (fun v => Op r [e,f] v ∧ v ≠ d) r x → (s = w ∨ s = w') → s ≠ d → ¬ Way G (Op r [d,e,f,w,w']) s x := fun {x s} no hs sd q => by
    have os : Op r [e,f] s := hs.elim (fun h => h ▸ ow) fun h => h ▸ ow'
    have sr : G.adj s r := hs.elim (fun h => h ▸ S.wa) fun h => h ▸ S.wa'
    exact no ((q.mono fun v h => ⟨⟨h.1,fun k => h.2 (by simp at k ⊢; grind)⟩,fun k => h.2 (by simp [k])⟩).snoc ⟨os,sd⟩ sr)
  by_cases dw : d = w
  · subst dw
    have tn : t ≠ d := nt.2.2.2.1
    have yn : y ≠ d := ny.2.2.2.1
    exact .inl ⟨fun q => key (ct.resolve_left tn) (.inr rfl) S.ww.symm (Op.sub (fun v h => by simp at h ⊢; grind) q),
      fun q => key (cy.resolve_left yn) (.inr rfl) S.ww.symm (Op.sub (fun v h => by simp at h ⊢; grind) q)⟩
  · by_cases dw' : d = w'
    · subst dw'
      have tn : t ≠ d := nt.2.2.2.2
      have yn : y ≠ d := ny.2.2.2.2
      exact .inr ⟨fun q => key (ct.resolve_left tn) (.inl rfl) S.ww (Op.sub (fun v h => by simp at h ⊢; grind) q),
        fun q => key (cy.resolve_left yn) (.inl rfl) S.ww (Op.sub (fun v h => by simp at h ⊢; grind) q)⟩
    · exfalso
      have no : ∀ {x}, (τ x ≠ 0 ∨ η x ≠ 0) → x ≠ d → ¬ Way G (fun v => Op r [e,f] v ∧ v ≠ d) r x → False := fun {x} hx xd c =>
        (S.seal_gate he hf hx xd).elim (key c (.inl rfl) (Ne.symm dw)) (key c (.inr rfl) (Ne.symm dw'))
      by_cases td : t = d
      · have yd : y ≠ d := fun q => ty (td.trans q.symm)
        exact no (.inr hy) yd (cy.resolve_left yd)
      · exact no (.inl ht) td (ct.resolve_left td)

theorem two_names {P : V → Prop} (a : V) (h : sites G P ≤ 2) : ∃ d1 d2, (P d1 ∨ d1 = a) ∧ (P d2 ∨ d2 = a) ∧ ∀ v, P v → v = d1 ∨ v = d2 := by
  by_cases e1 : ∃ d, P d
  · obtain ⟨d1,h1⟩ := e1
    have s1 := sites_drop (G:=G) h1
    by_cases e2 : ∃ d, P d ∧ d ≠ d1
    · obtain ⟨d2,h2⟩ := e2
      have s2 := sites_drop (G:=G) (p:=fun v => P v ∧ v ≠ d1) h2
      refine ⟨d1,d2,.inl h1,.inl h2.1,fun v hv => Classical.byContradiction fun no => ?_⟩
      have := sites_drop (G:=G) (p:=fun v => (P v ∧ v ≠ d1) ∧ v ≠ d2) (a:=v) ⟨⟨hv,fun q => no (.inl q)⟩,fun q => no (.inr q)⟩
      omega
    · exact ⟨d1,a,.inl h1,.inr rfl,fun v hv => Classical.byContradiction fun no => e2 ⟨v,hv,fun q => no (.inl q)⟩⟩
  · exact ⟨a,a,.inr rfl,.inr rfl,fun v hv => absurd ⟨v,hv⟩ e1⟩

/-- If the units of `f` all miss `w'`, they all go to `w`. -/
theorem seal_end (S : Tri G r A B e f w w' τ η) (he : ¬ Way G (Op r [w,w']) r e) (hf : ¬ Way G (Op r [w,w']) r f)
    (miss : ∀ y, η y ≠ 0 → ¬ Way G (Op r [e,f,w,w']) w' y) : False := by
  obtain ⟨D,l,de,dw,k⟩ := S.fill
  have eo : Op r [f,w,w'] e := ⟨S.er,by simp [S.ef,S.ew,S.ew']⟩
  rcases ship l (Pass:=Op r [f,w,w']) (sup:=η) (s:=w) (fun q => q.1 rfl) (S.y0 fun q => q.1 rfl) (fun q => q.2 (by simp)) (S.y0 (by unfold Op; simp))
    (fun v => by have := S.units v; have := k v; omega)
    (fun v p => by
      by_cases ve : v = e
      · subst ve; have := S.y0 (v:=v) (by unfold Op; simp); omega
      · have := S.one (v:=v) ⟨p.1,by have := p.2; simp at this ⊢; exact ⟨ve,this⟩⟩; have := k v; omega) 3 with ⟨D',l',h,_⟩ | ⟨R,D0,_,hD,cut,cost⟩
  · have := (hopOn l' S.wa S.wr 2 (by omega)).low
    simp at this
  · obtain ⟨y,ry,hy⟩ : ∃ y, R y ∧ η y ≠ 0 := Classical.byContradiction fun no => by
      classical
      have : total G.verts η ≤ total G.verts (fun v => if ¬ R v then η v else 0) := total_le_total fun v _ => by
        by_cases rv : R v
        · have : η v = 0 := Classical.byContradiction fun q => no ⟨v,rv,q⟩
          omega
        · rw [if_pos rv]; exact Nat.le_refl _
      have := S.ty
      have e : total G.verts (fun v => if ¬ R v then η v else 0) ≤ 2 := by
        refine Nat.le_trans (Nat.le_of_eq (total_congr fun v _ => ?_)) (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) cost))
        by_cases rv : R v <;> simp [rv]
      omega
    have ny := S.ne_y hy
    obtain ⟨d1,d2,h1,h2,all⟩ := two_names (G:=G) (P:=D0) f (by omega)
    have oy : Op r [w,w'] y := ⟨ny.1,by simp [ny]⟩
    have ty : ¬ Way G (Op r [w,w']) r y := fun q => hf (.step (G.symm (S.yf y hy).1) oy q)
    have off : ∀ d, (D0 d ∨ d = f) → y ≠ d ∧ d ≠ w ∧ d ≠ w' := fun d h => by
      rcases h with h | h
      · have := hD d h
        have := this.1.2; simp at this
        exact ⟨fun q => (hD d h).2 (q ▸ ry),this.2⟩
      · subst h; exact ⟨ny.2.2.1,S.fw,S.fw'⟩
    have sub : ∀ v, v ∈ [w,w'] → v ∈ [d1,d2,f,w,w'] := fun v h => by simp at h ⊢; grind
    have clear : ∀ v, Op r [d1,d2,f,w,w'] v → Op r [f,w,w'] v ∧ ¬ D0 v := fun v h =>
      ⟨⟨h.1,fun q => h.2 (by simp at q ⊢; grind)⟩,fun q => h.2 (by rcases all v q with q | q <;> simp [q])⟩
    have nw : ¬ Way G (Op r [d1,d2,f,w,w']) w y := fun q => cut y ry (q.mono clear)
    rcases gate_any S.up (l:=[d1,d2,f,w,w']) (by simp) ny.1 (by simp [ny,(off d1 h1).1,(off d2 h2).1]) with q | ⟨z,zl,zr,q,q'⟩
    · exact ty (Op.sub sub q)
    · by_cases zw : z = w
      · exact nw (zw ▸ q)
      · by_cases zw' : z = w'
        · subst zw'
          rcases way_split e q with q | q
          · exact miss y hy (q.mono fun v h => ⟨h.1.1,fun k => by
              have := h.1.2; have := h.2; simp at *; grind⟩)
          · by_cases el : e ∈ [d1,d2,f,w,z]
            · -- the walk avoids `e` anyway
              rename_i q0
              exact miss y hy (q0.mono fun v h => ⟨h.1,fun k => by
                have a := h.2
                simp only [List.mem_cons,List.mem_nil_iff,or_false] at k a el
                grind⟩)
            · exact nw ((q.mono fun v h => h.1).snoc ⟨S.er,el⟩ S.aw)
        · exact ty (way_join (Op.sub sub q) ⟨zr,by simp [zw,zw']⟩ (Op.sub sub q'))

/-- **The sealed case is impossible.** -/
theorem sealed_false (S : Tri G r A B e f w w' τ η) (he : ¬ Way G (Op r [w,w']) r e) (hf : ¬ Way G (Op r [w,w']) r f) : False := by
  obtain ⟨t,ht⟩ := S.some_t
  obtain ⟨y,hy⟩ := S.swap.some_t
  have sw : ∀ v, v ∈ [w',w] → v ∈ [w,w'] := fun v h => by simp at h ⊢; grind
  have sw' : ∀ v, v ∈ [w,w'] → v ∈ [w',w] := fun v h => by simp at h ⊢; grind
  have reach : ∀ {x}, (τ x ≠ 0 ∨ η x ≠ 0) → Way G (Op r [e,f,w,w']) w x ∨ Way G (Op r [e,f,w,w']) w' x := fun {x} hx =>
    have xe : x ≠ e := (hx.elim S.ne_t S.ne_y).2.1
    (S.seal_gate he hf hx xe).imp (Op.sub fun v h => by simp at h ⊢; grind) (Op.sub fun v h => by simp at h ⊢; grind)
  rcases S.miss_one he hf ht hy with h | h
  · refine S.seal_end he hf fun y' hy' q => ?_
    rcases S.miss_one he hf ht hy' with k | k
    · exact k.2 q
    · exact (reach (.inl ht)).elim k.1 h.1
  · refine S.swap.seal_end (fun q => hf (Op.sub sw' q)) (fun q => he (Op.sub sw' q)) fun t' ht' q => ?_
    rcases S.miss_one he hf ht' hy with k | k
    · exact (reach (.inr hy)).elim h.2 k.2
    · exact k.1 (Op.sub (fun v h => by simp at h ⊢; grind) q)
end Tri
end Seven
#print axioms Seven.Tri.sealed_false
