import SevenSharedFour

/-! # One shared door, the 3-3 split
    `DoorThree`: three units next to `e` and three others next to `f`. `noe`: `e` has no odd way to the root, by `twin_gate`. `reach`: every unit reaches the door.
    `DoorThree.false`: all units sit on holes, so two of them win. -/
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

/-- One shared door, three units next to `e` and three others next to `f`. -/
structure DoorThree (G : Graph V) (r : V) (A : Board V) (e f w u : V) (τ σ : V → Nat) : Prop where
  nm : Nm r e f w u
  up : HasRootedUpper G r 1 G.order
  ew : G.adj e w
  fw : G.adj f w
  wr : G.adj w r
  away : ∀ x, τ x + σ x ≠ 0 → Op r [e,f,w,u] x ∧ ¬ G.adj x w ∧ ¬ G.adj x u ∧ ¬ G.adj x r
  ar : A r = 0
  aw : A w = 0
  zero : sites G (fun v => A v = 0 ∧ v ≠ r) ≤ 6
  bad : Bq G r A e f w u 0 0 0 0 0 (fun v => τ v + σ v) (fun _ => False)
  te : ∀ v, τ v ≠ 0 → G.adj v e
  sf : ∀ v, σ v ≠ 0 → G.adj v f
  tt : total G.verts τ = 3
  ts : total G.verts σ = 3
  priv : ∀ v, τ v = 0 ∨ σ v = 0

theorem op_swap {e f w u v : V} : Op r [f,e,w,u] v ↔ Op r [e,f,w,u] v := by rw [Nm.iff,Nm.iff]; grind

namespace DoorThree
variable {e f w u : V} {τ σ : V → Nat}

theorem swap (S : DoorThree G r A e f w u τ σ) : DoorThree G r A f e w u σ τ := by
  have N := S.nm
  refine ⟨⟨N.fr,N.er,N.wr,N.zr,N.ef.symm,N.fw,N.fz,N.ew,N.ez,N.wz⟩,S.up,S.fw,S.ew,S.wr,fun x hx => ?_,S.ar,S.aw,S.zero,?_,S.sf,S.te,S.ts,S.tt,fun v => (S.priv v).symm⟩
  · have := S.away x (by omega); exact ⟨op_swap.2 this.1,this.2⟩
  · refine St.into S.bad (fun v o => ?_) (fun v o => ?_)
    · rw [St.on (op_swap.1 o) id]; exact ⟨by omega,fun _ => by omega⟩
    · have : ct f e w u 0 0 0 0 0 v = 0 := by unfold ct; repeat (first | rfl | split)
      rw [this]; exact Nat.zero_le _

theorem ote (S : DoorThree G r A e f w u τ σ) (v : V) (h : τ v ≠ 0) : Op r [e,f,w,u] v ∧ G.adj v e := ⟨(S.away v (by omega)).1,S.te v h⟩
theorem osf (S : DoorThree G r A e f w u τ σ) (v : V) (h : σ v ≠ 0) : Op r [e,f,w,u] v ∧ G.adj v f := ⟨(S.away v (by omega)).1,S.sf v h⟩

/-- Take one unit off each side; the others stand on `e` and pay at `w`. -/
theorem split (S : DoorThree G r A e f w u τ σ) {t y : V} (ht : τ t ≠ 0) (hy : σ y ≠ 0) : ∃ ρ : V → Nat, total G.verts ρ = 2 ∧ (∀ v, τ v = (if v = t then 1 else 0) + ρ v) ∧
    Bq G r A e f w u 2 0 1 0 0 (fun v => (if v = t then 1 else 0) + if v = y then 1 else 0) (fun _ => False) := by
  obtain ⟨ρ,t1,e1⟩ := take_unit (G:=G) ht S.tt
  obtain ⟨π,t2,e2⟩ := take_unit (G:=G) hy S.ts
  have h1 := S.bad.at_e S.nm ρ (fun v => (if v = t then 1 else 0) + σ v) (fun v k => S.ote v (by have := e1 v; omega)) t1 fun v _ => by have := e1 v; omega
  exact ⟨ρ,t1,e1,(h1.at_f S.nm π (fun v => (if v = t then 1 else 0) + if v = y then 1 else 0) (fun v k => S.osf v (by have := e2 v; omega)) t2 fun v _ => by
    have := e2 v; omega).hop_fw S.nm S.fw 1 (by omega)⟩

theorem pay (S : DoorThree G r A e f w u τ σ) {t y : V} (ht : τ t ≠ 0) (hy : σ y ≠ 0) :
    Bq G r A e f w u 0 0 2 0 0 (fun v => (if v = t then 1 else 0) + if v = y then 1 else 0) (fun _ => False) := by
  obtain ⟨_,_,_,h⟩ := S.split ht hy
  exact h.hop_ew S.nm S.ew 1 (by omega)

theorem someT (S : DoorThree G r A e f w u τ σ) : ∃ t, τ t ≠ 0 := some_unit (G:=G) (by have := S.tt; omega)
theorem someS (S : DoorThree G r A e f w u τ σ) : ∃ t, σ t ≠ 0 := some_unit (G:=G) (by have := S.ts; omega)

theorem shared (S : DoorThree G r A e f w u τ σ) : Shared G r A e f w u (fun v => τ v + σ v) := by
  refine ⟨S.nm,S.up,S.ew,S.fw,S.wr,S.away,S.ar,S.aw,S.zero,fun x hx => ?_⟩
  by_cases sx : σ x = 0
  · obtain ⟨y,hy⟩ := S.someS
    exact ⟨_,by simp,S.pay (t:=x) (by omega) hy⟩
  · obtain ⟨t,ht⟩ := S.someT
    exact ⟨_,by simp,S.pay ht (y:=x) sx⟩

/-- **`e` has no odd way to the root.** -/
theorem noe (S : DoorThree G r A e f w u τ σ) : ¬ Way G (Op r [e,f,w,u]) r e := fun lane => by
  have N := S.nm
  obtain ⟨t,ht⟩ := S.someT
  obtain ⟨y,hy⟩ := S.someS
  have ty : t ≠ y := fun q => (S.priv t).elim ht fun k => hy (q ▸ k)
  have ot := S.ote t ht; have oy := S.osf y hy
  have ut : τ t + σ t ≠ 0 := by omega
  have uy : τ y + σ y ≠ 0 := by omega
  have lt := S.shared.lane ut; have ly := S.shared.lane uy
  obtain ⟨ρ,tρ,eρ,h0⟩ := S.split ht hy
  -- the lane pays one at the root
  have h1 := h0.go N (X:=fun v => Op r [e,f,w,u] v ∧ Way G (Op r [e,f,w,u]) r v) (a':=0) (b':=0) (c':=1) (d':=0) (k':=1)
    (ρ:=fun v => (if v = t then 1 else 0) + if v = y then 1 else 0) lane.keep
    (fun v o => ⟨o.1,id⟩) Nm.or' N.er N.er (fun v o => by rw [if_neg (fun q => Nm.oe (q ▸ o))]; omega) (by names N)
  have two : ∀ {a b d σ U}, Bq G r A e f w u a b 2 d 1 σ U → False := fun h => by have := (h.hop_wr N S.wr 1 (by omega)).root N; omega
  have xo : ∀ v, (Op r [e,f,w,u] v ∧ ¬ Way G (Op r [e,f,w,u]) r v) → Op r [e,f,w,u] v ∧ ¬ (False ∨ (Op r [e,f,w,u] v ∧ Way G (Op r [e,f,w,u]) r v)) :=
    fun v o => ⟨o.1,fun q => q.elim id fun q => o.2 q.2⟩
  have tw : ¬ Way G (Op r [e,f,w,u]) w t := fun q => two (h1.goO N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) (avoid q lt) xo Nm.ow ot.1 (fun v _ => by omega) (by names N))
  have yw : ¬ Way G (Op r [e,f,w,u]) w y := fun q => two (h1.goO N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) (avoid q ly) xo Nm.ow oy.1 (fun v _ => by omega) (by names N))
  have ye : ¬ Way G (Op r [e,f,w,u]) e y := fun q => by
    have h2 := h1.goO N (a':=1) (b':=0) (c':=1) (d':=0) (k':=1) (ρ:=fun v => if v = t then 1 else 0) (avoid q ly) xo Nm.oe oy.1 (fun v _ => by omega) (by names N)
    have h3 := h2.at_e N (fun v => if v = t then 1 else 0) (fun _ => 0) (fun v k => by
      have : v = t := Classical.byContradiction fun q => k (if_neg q)
      rw [this]; exact ot) (total_ite_eq G.nodup (G.complete t) 1) fun v _ => by omega
    exact two (h3.hop_ew N S.ew 1 (by omega))
  have tf : ¬ Way G (Op r [e,f,w,u]) f t := fun q => by
    have g1 := S.bad.at_e N ρ (fun v => (if v = t then 1 else 0) + σ v) (fun v k => S.ote v (by have := eρ v; omega)) tρ fun v _ => by have := eρ v; omega
    have g2 := g1.go N (X:=fun v => Op r [e,f,w,u] v ∧ Way G (Op r [e,f,w,u]) r v) (a':=0) (b':=0) (c':=0) (d':=0) (k':=1)
      (ρ:=fun v => (if v = t then 1 else 0) + σ v) lane.keep
      (fun v o => ⟨o.1,id⟩) Nm.or' N.er N.er (fun v o => by rw [if_neg (fun q => Nm.oe (q ▸ o))]; omega) (by names N)
    have g3 := g2.goO N (a':=0) (b':=1) (c':=0) (d':=0) (k':=1) (ρ:=σ) (avoid q lt) xo Nm.of' ot.1 (fun v _ => by omega) (by names N)
    exact two ((g3.at_f N σ (fun _ => 0) S.osf S.ts fun v _ => by omega).hop_fw N S.fw 2 (by omega))
  -- the price for both units
  obtain ⟨π,hπ⟩ : ∃ π : V → Nat, ∀ v, π v = (if v = t then 1 else 0) + if v = y then 1 else 0 := ⟨_,fun _ => rfl⟩
  have tπ : total G.verts π = 2 := by
    rw [total_congr fun v _ => hπ v,total_add,total_ite_eq G.nodup (G.complete t),total_ite_eq G.nodup (G.complete y)]
  have pt : ∀ {x}, π x ≠ 0 → x = t ∨ x = y := fun {x} h => Classical.byContradiction fun q => h (by rw [hπ,if_neg fun k => q (.inl k),if_neg fun k => q (.inr k)])
  have p0 : ∀ v, ¬ Op r [e,f,w,u] v → π v = 0 := fun v o => Classical.byContradiction fun q => (pt q).elim (fun k => o (k ▸ ot.1)) fun k => o (k ▸ oy.1)
  have missr : ∀ {x}, π x ≠ 0 → ¬ Way G (Op r [e,f,w,u]) r x := fun h => (pt h).elim (fun k => k ▸ lt) fun k => k ▸ ly
  have missw : ∀ {x}, π x ≠ 0 → ¬ Way G (Op r [e,f,w,u]) w x := fun h => (pt h).elim (fun k => k ▸ tw) fun k => k ▸ yw
  have three : sites G (fun v => v = e ∨ v = f ∨ v = u) ≤ 3 := by
    have := sites_list (G:=G) [e,f,u]
    exact Nat.le_trans (sites_mono fun v h => by simpa using h) this
  have split : ∀ {s x}, Way G (fun v => v ≠ r ∧ ¬ (v = e ∨ v = f ∨ v = u)) s x → Way G (Op r [e,f,w,u]) s x ∨ Way G (Op r [e,f,w,u]) w x := fun {s x} q =>
    (way_split w q).imp (fun q => q.mono fun v h => Nm.iff.2 (by grind)) fun q => q.mono fun v h => Nm.iff.2 (by grind)
  have stay : ∀ x v, π x ≠ 0 → (v ≠ r ∧ ¬ (v = e ∨ v = f ∨ v = u)) → Way G (fun v => v ≠ r ∧ ¬ (v = e ∨ v = f ∨ v = u)) v x →
      (Op r [e,f,w,u] v ∧ ¬ Way G (Op r [e,f,w,u]) r v) ∧ ¬ Way G (Op r [e,f,w,u]) w v := fun x v sx p q => by
    have q1 := (split q).resolve_right (missw sx)
    have vw : v ≠ w := fun k => missw sx (k ▸ q1)
    have ov : Op r [e,f,w,u] v := Nm.iff.2 (by grind)
    exact ⟨⟨ov,fun k => missr sx (way_join q1 ov k)⟩,fun k => missw sx (way_join q1 ov k)⟩
  -- one unit that misses `s` in `O` refutes the price at `s`
  have refute : ∀ {s x x' : V}, x ≠ x' → (∀ v, π v = (if v = x then 1 else 0) + if v = x' then 1 else 0) → s ≠ x → ¬ Way G (Op r [e,f,w,u]) s x →
      ¬ NoCut G (fun v => v ≠ r ∧ ¬ (v = e ∨ v = f ∨ v = u)) π s := fun {s x x'} ne hx sx no nc => by
    have px : π x ≠ 0 := by rw [hx,if_pos rfl]; omega
    obtain ⟨Rx,hR⟩ : ∃ Rx : V → Prop, ∀ v, Rx v ↔ v = x := ⟨_,fun _ => Iff.rfl⟩
    have := (nc.shrink (X:=Op r [e,f,w,u]) (fun v h => by have := Nm.iff.1 h; grind) fun x v a b c => (stay x v a b c).1.1) Rx (fun _ => False) (fun k => sx ((hR s).1 k)) (fun v k => k.elim)
      (fun v _ k q => no ((hR v).1 k ▸ q.mono fun _ h => h.1))
    classical
    have z : sites G (fun _ : V => False) = 0 := total_zero_of_all_zero fun v _ => if_neg id
    have le := total_le_total (xs:=G.verts) (f:=fun v => if ¬ Rx v then π v else 0) (g:=fun v => if v = x' then 1 else 0) fun v _ => by
      by_cases vx : Rx v
      · rw [if_neg (fun q => q vx)]; exact Nat.zero_le _
      · rw [if_pos vx,hx,if_neg (fun k => vx ((hR v).2 k))]; omega
    rw [total_ite_eq G.nodup (G.complete x')] at le
    omega
  have nt := Nm.iff.1 ot.1; have ny := Nm.iff.1 oy.1
  have pe := p0 e Nm.oe; have pf := p0 f Nm.of'; have pw := p0 w Nm.ow; have pz := p0 u Nm.oz; have pr := p0 r Nm.or'
  rcases twin_gate S.up (Z:=fun v => v = e ∨ v = f ∨ v = u) (by have := N.er; have := N.fr; have := N.zr; grind) three pr tπ with ⟨x,sx,q⟩ | ⟨z,hz,sz,q,nc⟩
  · exact (split q).elim (missr sx) (missw sx)
  · rcases hz with rfl | rfl | rfl
    · exact refute ty.symm (fun v => by rw [hπ,Nat.add_comm]) ny.2.1.symm ye nc
    · exact refute ty hπ nt.2.2.1.symm tf nc
    · by_cases ur : Way G (Op r [e,f,w,z]) r z
      · -- both to `u`, one on to the root
        rcases St.ship (S.pay ht hy) (c':=ct e f w z 0 0 2 2 0) (fun v => Op r [e,f,w,z] v ∧ ¬ Way G (Op r [e,f,w,z]) r v) π (fun _ => 0) z 2 Nm.or' Nm.oz pr pz
          (fun v o => ⟨o.1,id⟩) (fun v _ => by rw [hπ]; exact Nat.le_refl _) (by names N) with h | h
        · have := (((show Bq G r A e f w z 0 0 2 2 0 _ _ from h).go N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) ur.keep
            (fun v o => ⟨o.1,fun k => k.elim id fun k => k.2 o.2⟩) Nm.or' N.zr N.zr (fun v o => by rw [if_neg (fun k => Nm.oz (k ▸ o))]; omega) (by names N)).hop_wr N S.wr 1 (by omega)).root N
          omega
        · exact (nc.shrink (fun v h => by have := Nm.iff.1 h.1; grind) fun x v a b c => (stay x v a b c).1).shut h
      · -- both to `u`, one on to `w`
        have uw := (split q).resolve_left ur
        rcases St.ship h1 (c':=ct e f w z 0 0 1 2 1) (fun v => (Op r [e,f,w,z] v ∧ ¬ Way G (Op r [e,f,w,z]) r v) ∧ ¬ Way G (Op r [e,f,w,z]) w v) π (fun _ => 0) z 2 Nm.or' Nm.oz pr pz
          (fun v o => xo v o.1) (fun v _ => by rw [hπ]; exact Nat.le_refl _) (by names N) with h | h
        · exact two ((show Bq G r A e f w z 0 0 1 2 1 _ _ from h).go N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) (avoid uw ur).keep
            (fun v o => ⟨o.1.1,fun k => k.elim (xo v o.1).2 fun k => k.2 (o.2.mono fun _ h => h.1)⟩) Nm.ow N.zr N.wz.symm (fun v o => by rw [if_neg (fun k => Nm.oz (k ▸ o))]; omega) (by names N))
        · exact (nc.shrink (fun v h => by have := Nm.iff.1 h.1.1; grind) stay).shut h

theorem nof (S : DoorThree G r A e f w u τ σ) : ¬ Way G (Op r [e,f,w,u]) r f := fun q => S.swap.noe (q.mono fun _ h => op_swap.2 h)

/-- **Every unit next to `e` reaches the door.** -/
theorem reach (S : DoorThree G r A e f w u τ σ) {t : V} (ht : τ t ≠ 0) : Way G (Op r [e,f,w,u]) w t := Classical.byContradiction fun no => by
  have N := S.nm
  have C := S.shared
  have gt := fun {x d : V} (hx : τ x + σ x ≠ 0) (xd : x ≠ d) => C.gate S.noe S.nof hx xd
  -- all of `σ` misses `u`, all of `τ` misses `w`
  have su : ∀ {y}, σ y ≠ 0 → ¬ Way G (Op r [e,f,w,u]) u y := fun {y} hy =>
    (C.pair_miss S.noe S.nof (a:=t) (b:=y) (fun _ => rfl) (by omega) (by omega) (S.pay ht hy)).1 no
  obtain ⟨y,hy⟩ := S.someS
  have tw : ∀ {x}, τ x ≠ 0 → ¬ Way G (Op r [e,f,w,u]) w x := fun {x} hx =>
    (C.pair_miss S.noe S.nof (a:=y) (b:=x) (fun v => Nat.add_comm _ _) (by omega) (by omega) (S.pay hx hy)).2 (su hy)
  have oy := S.osf y hy
  have yw : Way G (Op r [e,f,w,u]) w y := ((gt (x:=y) (by omega) oy.1.1).resolve_right fun k => su hy (k.1.mono fun _ h => h.1)).mono fun _ h => h.1
  obtain ⟨σ1,s1,e1⟩ := take_unit (G:=G) hy S.ts
  obtain ⟨ρ1,t1,g1⟩ := take_unit (G:=G) ht S.tt
  obtain ⟨a,ha⟩ := some_unit (G:=G) (τ:=ρ1) (by omega)
  obtain ⟨ρ2,t2,g2⟩ := take_unit (G:=G) ha t1
  have ha' : τ a ≠ 0 := by have := g1 a; omega
  obtain ⟨π,hπ⟩ : ∃ π : V → Nat, ∀ v, π v = (if v = t then 1 else 0) + if v = a then 1 else 0 := ⟨_,fun _ => rfl⟩
  have ot := S.ote t ht; have oa := S.ote a ha'
  have p0 : ∀ v, ¬ Op r [e,f,w,u] v → π v = 0 := fun v o => by rw [hπ,if_neg (fun k : v = t => o (k ▸ ot.1)),if_neg (fun k : v = a => o (k ▸ oa.1))]
  have pe := p0 e Nm.oe; have pf := p0 f Nm.of'; have pw := p0 w Nm.ow; have pz := p0 u Nm.oz; have pr := p0 r Nm.or'
  have rob : ∀ {x}, τ x ≠ 0 → ∀ d, x ≠ d → Way G (fun v => ((Op r [e,f,w,u] v ∧ ¬ Way G (Op r [e,f,w,u]) r v) ∧ ¬ Way G (Op r [e,f,w,u]) w v) ∧ v ≠ d) u x := fun {x} hx d xd => by
    have k := ((gt (x:=x) (by omega) xd).resolve_left fun k => tw hx (k.mono fun _ h => h.1)).1
    exact k.keep2.mono fun v h => ⟨⟨⟨h.1.1,fun j => C.lane (x:=x) (by omega) (way_join (h.2.rev.mono fun _ h => h.1) h.1.1 j)⟩,
      fun j => tw hx (way_join (h.2.rev.mono fun _ h => h.1) h.1.1 j)⟩,h.1.2⟩
  have ur : Way G (Op r [e,f,w,u]) r u := ((gt (x:=t) (by omega) ot.1.1).resolve_left fun k => no (k.mono fun _ h => h.1)).2.mono fun _ h => h.1
  have uw : ¬ Way G (Op r [e,f,w,u]) r y := C.lane (by omega)
  have b1 := (S.bad.at_f N σ1 (fun v => τ v + if v = y then 1 else 0) (fun v k => S.osf v (by have := e1 v; omega)) s1 fun v _ => by have := e1 v; omega).hop_fw N S.fw 1 (by omega)
  have b2 := b1.goO N (X:=fun v => (Op r [e,f,w,u] v ∧ ¬ Way G (Op r [e,f,w,u]) r v) ∧ Way G (Op r [e,f,w,u]) w v) (a':=0) (b':=0) (c':=2) (d':=0) (k':=0) (ρ:=τ)
    ((avoid yw uw).keep.mono fun v h => ⟨h.1,h.2.mono fun _ h => h.1⟩) (fun v o => ⟨o.1.1,id⟩) Nm.ow oy.1 (fun v _ => by omega) (by names N)
  rcases St.ship b2 (c':=ct e f w u 0 0 2 2 0) (fun v => (Op r [e,f,w,u] v ∧ ¬ Way G (Op r [e,f,w,u]) r v) ∧ ¬ Way G (Op r [e,f,w,u]) w v) π (fun _ => 0) u 2 Nm.or' Nm.oz pr pz
    (fun v o => ⟨o.1.1,fun k => k.elim id fun k => o.2 k.2⟩) (fun v _ => by have := g1 v; have := g2 v; have := hπ v; omega) (by names N) with h | h
  · have := (((show Bq G r A e f w u 0 0 2 2 0 _ _ from h).go N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) ur.keep
      (fun v o => ⟨o.1,fun k => k.elim (fun k => k.elim id fun k => k.1.2 o.2) fun k => k.1.2 o.2⟩) Nm.or' N.zr N.zr (fun v o => by
        rw [if_neg (fun k => Nm.oz (k ▸ o))]; omega) (by names N)).hop_wr N S.wr 1 (by omega)).root N
    omega
  · exact other_misses h hπ (rob ht) ((rob ha' r (Nm.iff.1 oa.1).1).mono fun _ h => h.1)

theorem reachS (S : DoorThree G r A e f w u τ σ) {y : V} (hy : σ y ≠ 0) : Way G (Op r [e,f,w,u]) w y := (S.swap.reach hy).mono fun _ h => op_swap.1 h

/-- Two units on `e`, a donor pair on `w`, one unit of `τ` left. -/
theorem ready (S : DoorThree G r A e f w u τ σ) {t : V} (ht : τ t ≠ 0) : Bq G r A e f w u 2 0 2 0 0 (fun v => if v = t then 1 else 0) (fun v => False ∨ Op r [e,f,w,u] v) := by
  obtain ⟨y,hy⟩ := S.someS
  obtain ⟨_,_,_,h⟩ := S.split ht hy
  exact h.goO S.nm (a':=2) (b':=0) (c':=2) (d':=0) (k':=0) (ρ:=fun v => if v = t then 1 else 0) (S.reachS hy) (fun v o => ⟨o,id⟩) Nm.ow (S.osf y hy).1 (fun v _ => by omega) (by names S.nm)

theorem ae (S : DoorThree G r A e f w u τ σ) : A e = 0 := Nat.eq_zero_of_not_pos fun a => by
  obtain ⟨t,ht⟩ := S.someT
  refine chain_law (S.ready ht) S.nm.er S.ew S.wr 0 1 1 1 ?_ (by omega) ?_ (by omega)
  · rw [St.off Nm.oe,S.shared.cte]; omega
  · rw [St.off Nm.ow,S.shared.ctw]; omega

theorem holes (S : DoorThree G r A e f w u τ σ) {t : V} (ht : τ t ≠ 0) : A t = 0 := Nat.eq_zero_of_not_pos fun a => by
  have ot := S.ote t ht
  have nt := Nm.iff.1 ot.1
  refine root_fork (S.ready ht) S.wr (v:=e) (x:=t) (.inr S.ew) S.nm.er nt.1 nt.2.1 nt.2.2.2.1 a ?_ ?_ (fun _ => ?_) (S:=fun _ => False) (.edge ot.2) fun v k => k.elim
  · refine Nat.le_trans ?_ (St.ge ot.1); simp
  · rw [St.off Nm.ow,S.shared.ctw]; omega
  · rw [St.off Nm.oe,S.shared.cte]; omega

/-- **No board with a private 3-3 split at one shared door loses.** -/
theorem false (S : DoorThree G r A e f w u τ σ) : False := by
  obtain ⟨t,ht⟩ := S.someT
  obtain ⟨y,hy⟩ := S.someS
  have ty : t ≠ y := fun q => (S.priv t).elim ht fun k => hy (q ▸ k)
  exact S.shared.two_holes S.noe S.nof S.ae S.swap.ae (x:=t) (y:=y) (by omega) (by omega) (S.holes ht) (S.swap.holes hy) ty (S.reach ht)
end DoorThree
end Seven
#print axioms Seven.DoorThree.false
