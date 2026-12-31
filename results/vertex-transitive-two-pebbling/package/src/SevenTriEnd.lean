import SevenTriSide

/-! # The 3-3 split with two different doors is impossible
    Every side pays a pebble at the root by itself, or brings two to its gate. `pay_one_one`, `pay_one_two`, `pay_two_two`: any two sides with separate regions win.
    `apart_or_sealed`: the regions are separate, or `w`, `w'` cut both centres off, which `sealed_false` excludes. `three_three`: the conclusion.
    Hypotheses: two-connected, every board of `n` pebbles wins, three units at each centre, no pebble needed in the root layer. -/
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

/-- Remaining obligation after the first side is discharged. -/
theorem left_over (S : Tri G r A B e f w w' τ η) {X X' : V → Prop} (sub : ∀ v, X v → Op r [e,f,w,w'] v) (sub' : ∀ v, X' v → Op r [f,e,w',w] v)
    (dis : ∀ v, X v → ¬ X' v) {D : Board V} {s : V} (hs : B s ≤ D s + 2 * τ s) (a : ∀ v, v ≠ s → ¬ X v → B v ≤ D v + 2 * τ v) (b : ∀ v, v ≠ s → B v ≤ D v + 2 * τ v + 1) :
    (∀ v, 2 * η v ≤ D v) ∧ ∀ v, X' v → 2 * η v + 1 ≤ D v := by
  have g : ∀ v, ¬ X v → B v ≤ D v + 2 * τ v := fun v h => by
    by_cases vs : v = s
    · subst vs; exact hs
    · exact a v vs h
  refine ⟨fun v => ?_,fun v h => ?_⟩
  · by_cases xv : X v
    · have := S.one (sub v xv)
      by_cases vs : v = s
      · subst vs; omega
      · have := b v vs; omega
    · have := g v xv; have := S.units v; omega
  · have o : Op r [e,f,w,w'] v := ⟨(sub' v h).1,fun q => (sub' v h).2 (by simp at q ⊢; grind)⟩
    have := S.one o; have := g v fun q => dis v q h; omega

theorem pay_one_one (S : Tri G r A B e f w w' τ η) {X X' : V → Prop} {h h' : V} (o : OutOne G r A e f w w' τ X h) (o' : OutOne G r A f e w' w η X' h')
    (dis : ∀ v, X v → ¬ X' v) : False := by
  obtain ⟨D1,l1,a1,b1,c1⟩ := o.pay B S.bad (fun v => by have := S.units v; omega) (fun v h => by have := S.one (o.sub v h); omega)
  obtain ⟨p,q⟩ := S.left_over o.sub o'.sub dis (D:=D1) (s:=r) (by omega) b1 c1
  obtain ⟨D2,l2,a2,_⟩ := o'.pay D1 l1 p q
  have := l2.low
  have := S.t0 (v:=r) fun q => q.1 rfl
  have := S.y0 (v:=r) fun q => q.1 rfl
  omega

theorem pay_one_two (S : Tri G r A B e f w w' τ η) {X X' : V → Prop} {h z : V} (o : OutOne G r A e f w w' τ X h) (o' : OutTwo G r A f e w' w η X' z)
    (dis : ∀ v, X v → ¬ X' v) (xz : ¬ X z) : False := by
  classical
  obtain ⟨D1,l1,a1,b1,c1⟩ := o.pay B S.bad (fun v => by have := S.units v; omega) (fun v h => by have := S.one (o.sub v h); omega)
  obtain ⟨p,q⟩ := S.left_over o.sub o'.sub dis (D:=D1) (s:=r) (by omega) b1 c1
  obtain ⟨D2,l2,a2,b2,c2⟩ := o'.pay D1 l1 p q
  have t0 := S.t0 (v:=r) fun q => q.1 rfl
  have y0 := S.y0 (v:=r) fun q => q.1 rfl
  have r2 := b2 r o'.zr.symm fun q => (o'.sub r q).1 rfl
  have z1 := b1 z o'.zr xz
  have uz := S.units z
  -- the lane keeps clear of both regions
  have lane : Way G (fun v => Op r [e,f,w,w'] v ∧ v ≠ z ∧ ¬ X v ∧ ¬ X' v) r z := by
    have k := way_off (way_off (o'.lane h) (N:=fun v => (X v ∨ v = e) ∧ Op r [w,h] v) fun c hc k => o.trap c hc.1 hc.2 (Op.sub (fun v h => by simp at h ⊢; grind) k))
      (N:=fun v => (X' v ∨ v = f) ∧ Op r [w',z] v) fun c hc k => o'.trap c hc.1 hc.2 (k.mono fun v j => ⟨j.1.1,fun q => j.1.2 (by simp at q ⊢; grind)⟩)
    refine k.mono fun v j => ?_
    obtain ⟨⟨⟨j1,j2⟩,j3⟩,j4⟩ := j
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at j2
    have o1 : Op r [w,h] v := ⟨j1,by simp; exact ⟨j2.2.2.2.1,j2.2.2.2.2⟩⟩
    have o2 : Op r [w',z] v := ⟨j1,by simp; exact ⟨j2.2.2.1,j2.2.1⟩⟩
    exact ⟨⟨j1,by simp; exact ⟨fun q => j3 ⟨.inr q,o1⟩,j2.1,j2.2.2.2.1,j2.2.2.1⟩⟩,j2.2.1,fun q => j3 ⟨.inl q,o1⟩,fun q => j4 ⟨.inl q,o2⟩⟩
  rcases ship l2 (Pass:=fun v => Op r [e,f,w,w'] v ∧ v ≠ z ∧ ¬ X v ∧ ¬ X' v) (sup:=fun v => if v = z then 1 else 0) (s:=r) (fun q => q.1.1 rfl)
    (if_neg o'.zr.symm) (fun q => q.1.1 rfl) (if_neg o'.zr.symm)
    (fun v => by
      by_cases vz : v = z
      · subst vz; simp; omega
      · simp [vz])
    (fun v j => by
      simp only [if_neg j.2.1]
      have := S.one j.1; have := b1 v j.1.1 j.2.2.1; have := b2 v j.2.1 j.2.2.2; omega) 1 with ⟨D3,l3,x,_⟩ | ⟨R,D0,_,hD,cut,cost⟩
  · have := l3.low; omega
  · by_cases rz : R z
    · exact cut z rz (lane.mono fun v h => ⟨h,fun q => by have := sites_drop (G:=G) q; omega⟩)
    · have := le_total_of_mem (f:=fun v => if ¬ R v then (if v = z then 1 else 0) else 0) (G.complete z)
      rw [if_pos rz,if_pos rfl] at this; omega

theorem pay_two_two (S : Tri G r A B e f w w' τ η) {X X' : V → Prop} {a b : V} (o : OutTwo G r A e f w w' τ X a) (o' : OutTwo G r A f e w' w η X' b)
    (dis : ∀ v, X v → ¬ X' v) (xb : ¬ X b) (xa : ¬ X' a) : False := by
  obtain ⟨D1,l1,a1,b1,c1⟩ := o.pay B S.bad (fun v => by have := S.units v; omega) (fun v h => by have := S.one (o.sub v h); omega)
  obtain ⟨p,q⟩ := S.left_over o.sub o'.sub dis (D:=D1) (s:=a) (by omega) b1 c1
  obtain ⟨D2,l2,a2,b2,c2⟩ := o'.pay D1 l1 p q
  -- every lane that is clear of the other gate keeps clear of both regions
  have clear : ∀ {s d : V}, Way G (fun v => Op r [e,a,w,w',d] v ∧ ¬ v = b) r s → Way G (fun v => (Op r [e,f,w,w'] v ∧ v ≠ a ∧ v ≠ b ∧ ¬ X v ∧ ¬ X' v) ∧ v ≠ d) r s := fun {s d} q => by
    have k := way_off (way_off q (N:=fun v => (X v ∨ v = e) ∧ Op r [w,a] v) fun c hc k => o.trap c hc.1 hc.2 (k.mono fun v j => ⟨j.1.1,fun q => j.1.2 (by simp at q ⊢; grind)⟩))
      (N:=fun v => (X' v ∨ v = f) ∧ Op r [w',b] v) fun c hc k => o'.trap c hc.1 hc.2 (k.mono fun v j => ⟨j.1.1.1,fun q => by
        have := j.1.1.2; have := j.1.2; simp at *; grind⟩)
    refine k.mono fun v j => ?_
    obtain ⟨⟨⟨⟨j1,j2⟩,jb⟩,j3⟩,j4⟩ := j
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at j2
    have o1 : Op r [w,a] v := ⟨j1,by simp; exact ⟨j2.2.2.1,j2.2.1⟩⟩
    have o2 : Op r [w',b] v := ⟨j1,by simp; exact ⟨j2.2.2.2.1,jb⟩⟩
    exact ⟨⟨⟨j1,by simp; exact ⟨j2.1,fun q => j4 ⟨.inr q,o2⟩,j2.2.2.1,j2.2.2.2.1⟩⟩,j2.2.1,jb,fun q => j3 ⟨.inl q,o1⟩,fun q => j4 ⟨.inl q,o2⟩⟩,j2.2.2.2.2⟩
  have ub := S.units b
  have ua := S.units a
  have pos : ∀ v, (Op r [e,f,w,w'] v ∧ v ≠ a ∧ v ≠ b ∧ ¬ X v ∧ ¬ X' v) → 1 ≤ D2 v := fun v j => by
    have := S.one j.1; have := b1 v j.2.1 j.2.2.2.1; have := b2 v j.2.2.1 j.2.2.2.2; omega
  by_cases ab : a = b
  · subst ab
    have oa : Op r [e,f,w,w'] a := ⟨o.zr,by simp [o.ze,o'.ze,o.zw,o.zw']⟩
    have := S.one oa
    obtain ⟨d,ad,c⟩ := ship_one l2 (Pass:=fun v => Op r [e,f,w,w'] v ∧ v ≠ a ∧ v ≠ a ∧ ¬ X v ∧ ¬ X' v) (a:=a) (fun q => q.1.1 rfl) o.zr (by omega) (fun q => absurd rfl q.2.1) pos
    exact c (clear ((o.lane d).mono fun v h => ⟨h,fun q => h.2 (by simp [q])⟩))
  · have da := b2 a ab xa
    have db := b1 b (Ne.symm ab) xb
    obtain ⟨d,ca,cb⟩ := ship_two l2 (Pass:=fun v => Op r [e,f,w,w'] v ∧ v ≠ a ∧ v ≠ b ∧ ¬ X v ∧ ¬ X' v) ab (fun q => q.1.1 rfl) o.zr o'.zr (by omega) (by omega)
      (fun q => absurd rfl q.2.1) (fun q => absurd rfl q.2.2.1) pos
    have wa : Way G (fun v => (Op r [e,f,w,w'] v ∧ v ≠ a ∧ v ≠ b ∧ ¬ X v ∧ ¬ X' v) ∧ v ≠ b) r a := clear ((o.lane b).mono fun v h => ⟨h,fun q => h.2 (by simp [q])⟩)
    have wb : Way G (fun v => (Op r [e,f,w,w'] v ∧ v ≠ a ∧ v ≠ b ∧ ¬ X v ∧ ¬ X' v) ∧ v ≠ a) r b := by
      have k := way_off (way_off (o'.lane a) (N:=fun v => (X v ∨ v = e) ∧ Op r [w,a] v) fun c hc k => o.trap c hc.1 hc.2 (Op.sub (fun v h => by simp at h ⊢; grind) k))
        (N:=fun v => (X' v ∨ v = f) ∧ Op r [w',b] v) fun c hc k => o'.trap c hc.1 hc.2 (k.mono fun v j => ⟨j.1.1,fun q => j.1.2 (by simp at q ⊢; grind)⟩)
      refine k.mono fun v j => ?_
      obtain ⟨⟨⟨j1,j2⟩,j3⟩,j4⟩ := j
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at j2
      have o1 : Op r [w,a] v := ⟨j1,by simp; exact ⟨j2.2.2.2.1,j2.2.2.2.2⟩⟩
      have o2 : Op r [w',b] v := ⟨j1,by simp; exact ⟨j2.2.2.1,j2.2.1⟩⟩
      exact ⟨⟨⟨j1,by simp; exact ⟨fun q => j3 ⟨.inr q,o1⟩,j2.1,j2.2.2.2.1,j2.2.2.1⟩⟩,j2.2.2.2.2,j2.2.1,fun q => j3 ⟨.inl q,o1⟩,fun q => j4 ⟨.inl q,o2⟩⟩,j2.2.2.2.2⟩
    by_cases ad : a = d
    · exact (cb.resolve_left fun q => ab (ad.trans q.symm)) (ad ▸ wb)
    · by_cases bd : b = d
      · exact ca.resolve_left ad (bd ▸ wa)
      · -- the lane of `a` clear of `d`: it is clear of `b`, or its last part starts at `b`
        rcases way_split b (o.lane d).rev with q | q
        · exact ca.resolve_left ad (clear q.rev)
        · exact cb.resolve_left bd (clear q.rev)

/-- If the gate `z` of `e` is outside the region of `f`, the two sides are separate. -/
theorem apart_half (S : Tri G r A B e f w w' τ η) {z z' : V} (zr' : z' ≠ r) (cut : ¬ Way G (Op r [w,z]) r e)
    (cut' : ¬ Way G (Op r [w',z']) r f) (far : ¬ Rg G r [w',z'] f z) (zw' : z ≠ w') :
    ¬ Rg G r [w,z] e f ∧ ¬ Rg G r [w',z'] f e ∧ (∀ v, Rg G r [w,z] e v → ¬ Rg G r [w',z'] f v) ∧ ¬ Rg G r [w,z] e z' ∧ ¬ Rg G r [w',z'] f z := by
  have fw : ¬ Rg G r [w',z'] f w := fun q => q.far cut' S.wa
  have ef : ¬ Rg G r [w,z] e f := fun q => by
    rcases q.next S.aw' with h | h | h
    · exact h.far cut S.wa'
    · exact S.wr' h
    · have : w' = w ∨ w' = z := by simpa using h
      exact this.elim S.ww.symm (Ne.symm zw')
  have dis : ∀ v, Rg G r [w,z] e v → ¬ Rg G r [w',z'] f v := fun v ev fv => by
    rcases fv with q | ⟨o,q⟩
    · exact ef (q ▸ ev)
    · have k := way_stay (S:=fun c => Op r [w',z'] c ∧ Way G (Op r [w',z']) f c) (q.rev.keep.mono fun c h => h)
        (X:=fun c => Rg G r [w,z] e c) (fun x y hx xy hy => ?_) ev
      · obtain ⟨u,hu,uf⟩ := k.2
        rcases hu.next uf with h | h | h
        · exact ef h
        · exact S.fr h
        · have : f = w ∨ f = z := by simpa using h
          rcases this with h | h
          · exact S.fw h
          · exact far (.inl h.symm)
      · have fy : Rg G r [w',z'] f y := .inr ⟨hy.1,hy.2.rev⟩
        rcases hx.next xy with h | h | h
        · exact h
        · exact absurd h hy.1.1
        · have : y = w ∨ y = z := by simpa using h
          rcases this with h | h
          · exact absurd (h ▸ fy) fw
          · exact absurd (h ▸ fy) far
  refine ⟨ef,fun q => dis e (.inl rfl) q,dis,fun q => ?_,far⟩
  rcases way_split z' (two_way S.two S.wr' S.fr S.fw') with k | k
  · exact cut' (k.mono fun v h => ⟨h.1.1,by have := h.1.2; have := h.2; simp at *; grind⟩)
  · have k' : Way G (Op r [w',z']) z' f := k.mono fun v h => ⟨h.1.1,by have := h.1.2; have := h.2; simp at *; grind⟩
    obtain ⟨u,hu,uz⟩ := (way_stay k' (X:=Rg G r [w',z'] f) (fun x y hx xy hy => (hx.next xy).resolve_right fun h => h.elim hy.1 hy.2) (.inl rfl)).2
    rcases q.next (G.symm uz) with h | h | h
    · exact dis u h hu
    · exact hu.elim (fun q => S.fr (q.symm.trans h)) fun q => q.1.1 h
    · have : u = w ∨ u = z := by simpa using h
      rcases this with h | h
      · exact fw (h ▸ hu)
      · exact far (h ▸ hu)

/-- The two sides are separate, or sealed. -/
theorem apart_or_sealed (S : Tri G r A B e f w w' τ η) {z z' : V} (zr : z ≠ r) (zr' : z' ≠ r) (cut : ¬ Way G (Op r [w,z]) r e)
    (cut' : ¬ Way G (Op r [w',z']) r f) :
    ¬ Rg G r [w,z] e f ∧ ¬ Rg G r [w',z'] f e ∧ (∀ v, Rg G r [w,z] e v → ¬ Rg G r [w',z'] f v) ∧ ¬ Rg G r [w,z] e z' ∧ ¬ Rg G r [w',z'] f z := by
  by_cases p1 : Rg G r [w',z'] f z ∨ z = w'
  · by_cases p2 : Rg G r [w,z] e z' ∨ z' = w
    · exfalso
      have cl : ∀ u v, (Rg G r [w,z] e u ∨ Rg G r [w',z'] f u) → G.adj u v → Op r [w,w'] v → (Rg G r [w,z] e v ∨ Rg G r [w',z'] f v) := fun u v hu uv o => by
        have o2 := o.2
        simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at o2
        rcases hu with h | h
        · rcases h.next uv with k | k | k
          · exact .inl k
          · exact absurd k o.1
          · have : v = w ∨ v = z := by simpa using k
            rcases this with k | k
            · exact absurd k o2.1
            · subst k; exact .inr (p1.resolve_right o2.2)
        · rcases h.next uv with k | k | k
          · exact .inr k
          · exact absurd k o.1
          · have : v = w' ∨ v = z' := by simpa using k
            rcases this with k | k
            · exact absurd k o2.2
            · subst k; exact .inl (p2.resolve_right o2.1)
      have no : ∀ a, (Rg G r [w,z] e a ∨ Rg G r [w',z'] f a) → ¬ Way G (Op r [w,w']) r a := fun a ha q => by
        obtain ⟨u,hu,ur⟩ := (way_stay q cl ha).2
        exact hu.elim (fun h => h.far cut ur) fun h => h.far cut' ur
      exact S.sealed_false (no e (.inl (.inl rfl))) (no f (.inr (.inl rfl)))
    · obtain ⟨a,b,c,d,g⟩ := S.swap.apart_half zr cut' cut (fun q => p2 (.inl q)) (fun q => p2 (.inr q))
      exact ⟨b,a,fun v h k => c v k h,g,d⟩
  · exact S.apart_half zr' cut cut' (fun q => p1 (.inl q)) (fun q => p1 (.inr q))

/-- One far side, one cut side. -/
theorem mixed (S : Tri G r A B e f w w' τ η) (far : ∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,w]) r t) {z : V} (zr : z ≠ r) (zf : z ≠ f) (zw : z ≠ w')
    (cut : ¬ Way G (Op r [w',z]) r f) (ex : ∃ y, η y ≠ 0 ∧ y ≠ z) : False := by
  have O := S.side_far far
  by_cases fe : Rg G r [w',z] f e
  · have zw0 : z = w := by
      rcases fe.next S.aw with h | h | h
      · exact absurd S.wa (h.far cut)
      · exact absurd h S.wr
      · have : w = w' ∨ w = z := by simpa using h
        exact (this.resolve_left S.ww).symm
    subst zw0
    exact S.sealed_false (fun q => fe.trap cut (Op.sub (fun v h => by simp at h ⊢; grind) q)) fun q => cut (Op.sub (fun v h => by simp at h ⊢; grind) q)
  · have fw : ¬ Rg G r [w',z] f w := fun q => q.far cut S.wa
    have dis0 : ∀ v, (∃ t, τ t ≠ 0 ∧ Rg G r [e,w] t v) → ¬ Rg G r [w',z] f v := fun v hv fv => by
      rcases fv with q | ⟨o,q⟩
      · exact (O.sub v hv).2 (by simp [q])
      · obtain ⟨u,hu,uf⟩ := (way_stay (S:=fun c => Op r [w',z] c ∧ Way G (Op r [w',z]) f c) (X:=fun c => ∃ t, τ t ≠ 0 ∧ Rg G r [e,w] t c)
          (q.rev.keep.mono fun c h => h) (fun x y ⟨t,ht,hx⟩ xy hy => by
            rcases hx.next xy with h | h | h
            · exact ⟨t,ht,h⟩
            · exact absurd h hy.1.1
            · have : y = e ∨ y = w := by simpa using h
              have fy : Rg G r [w',z] f y := .inr ⟨hy.1,hy.2.rev⟩
              rcases this with h | h
              · exact absurd (h ▸ fy) fe
              · exact absurd (h ▸ fy) fw) hv).2
        obtain ⟨t,ht,hu⟩ := hu
        rcases hu.next uf with h | h | h
        · exact (O.sub f ⟨t,ht,h⟩).2 (by simp)
        · exact S.fr h
        · have : f = e ∨ f = w := by simpa using h
          exact this.elim S.ef.symm S.fw
    have xz : ¬ ∃ t, τ t ≠ 0 ∧ Rg G r [e,w] t z := fun ⟨t,ht,hz⟩ => by
      rcases way_split z (two_way S.two S.wr' S.fr S.fw') with k | k
      · exact cut (k.mono fun v h => ⟨h.1.1,by have := h.1.2; have := h.2; simp at *; grind⟩)
      · have k' : Way G (Op r [w',z]) z f := k.mono fun v h => ⟨h.1.1,by have := h.1.2; have := h.2; simp at *; grind⟩
        obtain ⟨u,hu,uz⟩ := (way_stay k' (X:=Rg G r [w',z] f) (fun x y hx xy hy => (hx.next xy).resolve_right fun h => h.elim hy.1 hy.2) (.inl rfl)).2
        rcases hz.next (G.symm uz) with h | h | h
        · exact dis0 u ⟨t,ht,h⟩ hu
        · exact hu.elim (fun q => S.fr (q.symm.trans h)) fun q => q.1.1 h
        · have : u = e ∨ u = w := by simpa using h
          rcases this with h | h
          · exact fe (h ▸ hu)
          · exact fw (h ▸ hu)
    rcases S.swap.side_cut zr zf zw cut ex fe with o | o
    · exact S.pay_one_one O o fun v h k => dis0 v h k.2
    · exact S.pay_one_two O o (fun v h k => dis0 v h k.2) xz

/-- **The 3-3 split with two doors is impossible.** -/
theorem three_three (S : Tri G r A B e f w w' τ η) : False := by
  rcases S.cut_side with a | ⟨z,zr,ze,zw,cut,_,ex⟩
  · rcases S.swap.cut_side with b | ⟨z',zr',zf',zw',cut',_,ex'⟩
    · have O := S.side_far a
      have O' := S.swap.side_far b
      refine S.pay_one_one O O' fun v hv ⟨y,hy,hv'⟩ => ?_
      have step : ∀ c c', (∃ t, τ t ≠ 0 ∧ Rg G r [e,w] t c) → G.adj c c' → Op r [e,f,w,w'] c' → ∃ t, τ t ≠ 0 ∧ Rg G r [e,w] t c' := fun c c' ⟨t,ht,h⟩ cc o =>
        ⟨t,ht,(h.next cc).resolve_right fun k => k.elim o.1 fun k => o.2 (by simp at k ⊢; grind)⟩
      have hy' : ∃ t, τ t ≠ 0 ∧ Rg G r [e,w] t y := by
        rcases hv' with q | ⟨o,q⟩
        · exact q ▸ hv
        · obtain ⟨u,hu,uy⟩ := (way_stay (S:=fun c => Op r [f,w'] c ∧ Way G (Op r [f,w']) y c) (q.rev.keep.mono fun c h => h) (fun x c hx xc hc =>
            step x c hx xc (by
              have := O'.sub c ⟨y,hy,.inr ⟨hc.1,hc.2.rev⟩⟩
              exact ⟨this.1,fun q => this.2 (by simp at q ⊢; grind)⟩)) hv).2
          exact step u y hu uy (S.yf y hy).2
      obtain ⟨t,ht,h⟩ := hy'
      rcases h.next (S.yf y hy).1 with h | h | h
      · exact (O.sub f ⟨t,ht,h⟩).2 (by simp)
      · exact S.fr h
      · have : f = e ∨ f = w := by simpa using h
        exact this.elim S.ef.symm S.fw
    · exact S.mixed a zr' zf' zw' cut' ex'
  · rcases S.swap.cut_side with b | ⟨z',zr',zf',zw',cut',_,ex'⟩
    · exact S.swap.mixed b zr ze zw cut ex
    · obtain ⟨p1,p2,dis,p3,p4⟩ := S.apart_or_sealed zr zr' cut cut'
      have d : ∀ v, (v ≠ e ∧ Rg G r [w,z] e v) → ¬ (v ≠ f ∧ Rg G r [w',z'] f v) := fun v h k => dis v h.2 k.2
      rcases S.side_cut zr ze zw cut ex p1 with o | o
      · rcases S.swap.side_cut zr' zf' zw' cut' ex' p2 with o' | o'
        · exact S.pay_one_one o o' d
        · exact S.pay_one_two o o' d fun q => p3 q.2
      · rcases S.swap.side_cut zr' zf' zw' cut' ex' p2 with o' | o'
        · exact S.swap.pay_one_two o' o (fun v h k => d v k h) fun q => p4 q.2
        · exact S.pay_two_two o o' d (fun q => p3 q.2) fun q => p4 q.2
end Tri
end Seven
#print axioms Seven.Tri.three_three
