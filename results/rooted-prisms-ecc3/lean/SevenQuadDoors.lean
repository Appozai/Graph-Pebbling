import SevenQuad

/-! # The 4-2 split with two different doors is impossible
    `gate`: every unit reaches `w` or `z` off one further site. `miss`: all of `τ` misses `z`, or all of it misses `w`. `far_w`: missing `w` wins.
    `far_z`: missing `z` wins, by `twin_gate` with `e` as a passage. `Quad.false`: the two together. Only the donor layer and the price are used. -/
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

/-- Take one unit out of a family. -/
theorem take_unit {τ : V → Nat} {t : V} {k : Nat} (ht : τ t ≠ 0) (tt : total G.verts τ = k + 1) :
    ∃ ρ : V → Nat, total G.verts ρ = k ∧ ∀ v, τ v = (if v = t then 1 else 0) + ρ v :=
  ⟨fun v => τ v - if v = t then 1 else 0,by have := total_less (G:=G) ht; omega,fun v => by
    by_cases vt : v = t
    · subst vt; simp only [if_true]; omega
    · simp only [if_neg vt]; omega⟩

theorem some_unit {τ : V → Nat} (h : total G.verts τ ≠ 0) : ∃ t, τ t ≠ 0 :=
  Classical.byContradiction fun no => h (total_zero_of_all_zero fun v _ => Classical.byContradiction fun q => no ⟨v,q⟩)

namespace Quad
variable {e f w z : V} {τ σ : V → Nat}

theorem lane_t (S : Quad G r A e f w z τ σ) {t : V} (ht : τ t ≠ 0) : ¬ Way G (Op r [e,f,w,z]) r t :=
  fun q => S.lane_e (.step (G.symm (S.te t ht).2) (S.te t ht).1 q)

theorem lane (S : Quad G r A e f w z τ σ) {x : V} (hx : τ x ≠ 0 ∨ σ x ≠ 0) : ¬ Way G (Op r [e,f,w,z]) r x := hx.elim S.lane_t S.lane_s

/-- The gate with two free sites; `e` is a passage. -/
theorem gate2 (S : Quad G r A e f w z τ σ) {x d1 d2 : V} (hx : τ x ≠ 0 ∨ σ x ≠ 0) (ox : Op r [e,f,w,z] x) (x1 : x ≠ d1) (x2 : x ≠ d2) :
    Way G (Op r [d1,d2,f,w,z]) w x ∨ Way G (Op r [d1,d2,f,w,z]) z x := by
  have nx := Nm.iff.1 ox
  -- no way to the root through `e`
  have no : ∀ {y}, y ≠ e → ¬ Way G (Op r [e,f,w,z]) r y → ¬ Way G (Op r [f,w,z]) r y := fun {y} ye h q => by
    rcases way_split e q.rev with q | q
    · exact h (q.rev.mono fun v h => Nm.iff.2 (by have := h.1; have := h.2; unfold Op at *; simp at *; grind))
    · exact S.lane_e (q.rev.mono fun v h => Nm.iff.2 (by have := h.1; have := h.2; unfold Op at *; simp at *; grind))
  have sub : ∀ {y s}, Way G (Op r [d1,d2,f,w,z]) s y → Way G (Op r [f,w,z]) s y := fun q => Op.sub (fun v h => by simp at h ⊢; grind) q
  rcases gate_any S.up (l:=[d1,d2,f,w,z]) (by simp) nx.1 (by simp [nx,x1,x2]) with q | ⟨y,yl,yr,q,q'⟩
  · exact absurd (sub q) (no nx.2.1 (S.lane hx))
  · by_cases yw : y = w
    · exact .inl (yw ▸ q)
    · by_cases yz : y = z
      · exact .inr (yz ▸ q)
      · by_cases yf : y = f
        · exact absurd (sub q') (yf ▸ no S.nm.ef.symm S.lane_f)
        · exact absurd (way_join (sub q) ⟨yr,by simp [yw,yz,yf]⟩ (sub q')) (no nx.2.1 (S.lane hx))

/-- The gate with one free site, off `e`. -/
theorem gate (S : Quad G r A e f w z τ σ) {x d : V} (hx : τ x ≠ 0 ∨ σ x ≠ 0) (ox : Op r [e,f,w,z] x) (xd : x ≠ d) :
    Way G (fun v => Op r [e,f,w,z] v ∧ v ≠ d) w x ∨ Way G (fun v => Op r [e,f,w,z] v ∧ v ≠ d) z x :=
  (S.gate2 hx ox (Nm.iff.1 ox).2.1 xd).imp (fun q => q.mono fun v h => ⟨Nm.iff.2 (by unfold Op at h; simp at h; grind),by unfold Op at h; simp at h; grind⟩)
    fun q => q.mono fun v h => ⟨Nm.iff.2 (by unfold Op at h; simp at h; grind),by unfold Op at h; simp at h; grind⟩

theorem t0 (S : Quad G r A e f w z τ σ) {v : V} (h : ¬ Op r [e,f,w,z] v) : τ v = 0 := Classical.byContradiction fun q => h (S.te v q).1

/-- **All of `τ` misses the same door.** -/
theorem miss (S : Quad G r A e f w z τ σ) : (∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,f,w,z]) z t) ∨ (∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,f,w,z]) w t) := by
  apply Classical.byContradiction; intro no
  have N := S.nm
  obtain ⟨t1,h1,q1⟩ : ∃ t, τ t ≠ 0 ∧ Way G (Op r [e,f,w,z]) z t := Classical.byContradiction fun h => no (.inl fun t a b => h ⟨t,a,b⟩)
  obtain ⟨t2,h2,q2⟩ : ∃ t, τ t ≠ 0 ∧ Way G (Op r [e,f,w,z]) w t := Classical.byContradiction fun h => no (.inr fun t a b => h ⟨t,a,b⟩)
  obtain ⟨ρ1,r1,e1⟩ := take_unit (G:=G) h1 S.tt
  -- two units, among them both walks
  obtain ⟨t3,h3,h4⟩ : ∃ t3, ρ1 t3 ≠ 0 ∧ (t2 = t1 ∨ t2 = t3) := by
    by_cases q : t2 = t1
    · obtain ⟨t,ht⟩ := some_unit (G:=G) (τ:=ρ1) (by omega)
      exact ⟨t,ht,.inl q⟩
    · exact ⟨t2,by have := e1 t2; rw [if_neg q] at this; omega,.inr rfl⟩
  obtain ⟨ρ2,r2,e2⟩ := take_unit (G:=G) h3 r1
  obtain ⟨π,hπ⟩ : ∃ π : V → Nat, ∀ v, π v = (if v = t1 then 1 else 0) + if v = t3 then 1 else 0 := ⟨_,fun _ => rfl⟩
  have tπ : total G.verts π = 2 := by
    have a := total_ite_eq G.nodup (G.complete t1) 1
    have b := total_ite_eq G.nodup (G.complete t3) 1
    rw [total_congr fun v _ => hπ v,total_add]; omega
  have sum : ∀ v, τ v = π v + ρ2 v := fun v => by have := e1 v; have := e2 v; have := hπ v; omega
  have pt : ∀ v, π v ≠ 0 → τ v ≠ 0 := fun v h => by have := sum v; omega
  have p0 : ∀ v, ¬ Op r [e,f,w,z] v → π v = 0 := fun v h => Classical.byContradiction fun q => h (S.te v (pt v q)).1
  have pe := p0 e Nm.oe; have pf := p0 f Nm.of'; have pw := p0 w Nm.ow; have pz := p0 z Nm.oz; have pr := p0 r Nm.or'
  -- the other two fill `w`, `σ` fills `z`
  have b1 := (S.bad.at_e N ρ2 (fun v => π v + σ v) (fun v h => S.te v (by have := sum v; omega)) r2 fun v _ => by have := sum v; omega).hop_ew N S.ew 1 (by omega)
  have b2 := (S.fill b1 (ρ:=π) fun v _ => Nat.le_refl _).hop_fz N S.fz 1 (by omega)
  rcases St.ship2 b2 (c':=ct e f w z 0 0 2 2 0) (Op r [e,f,w,z]) π (fun _ => 0) w z 1 1 N.wz Nm.or' Nm.ow Nm.oz pr pw pz (fun v o => ⟨o,id⟩) (fun v _ => by omega) (by names N)
    with h | ⟨R,D0,q1',q2',a1,a2,hD,c1,c2,cost⟩
  · have := (((show Bq G r A e f w z 0 0 2 2 0 _ _ from h).hop_wr N S.wr 1 (by omega)).hop_zr N S.zr 1 (by omega)).root N
    omega
  · obtain ⟨x,px,rx⟩ := in_region (G:=G) (s:=π) (R:=R) (by omega)
    have here : ∀ v, sites G D0 = 0 → Op r [e,f,w,z] v → Op r [e,f,w,z] v ∧ ¬ D0 v := fun v h o => ⟨o,no_site (G:=G) h v⟩
    have inR : total G.verts (fun v => (open Classical in if ¬ R v then π v else 0)) = 0 → ∀ v, π v ≠ 0 → R v := fun h v hv => Classical.byContradiction fun q => by
      have := out_region (G:=G) (s:=π) q; omega
    rcases c1 with c1 | ⟨c1,k1⟩
    · rcases c2 with c2 | ⟨c2,k2⟩
      · omega
      · exact k2 t1 (inR (by omega) t1 (by rw [hπ,if_pos rfl]; omega)) (q1.mono fun v o => here v (by omega) o)
    · rcases c2 with c2 | ⟨c2,k2⟩
      · have : π t2 ≠ 0 := by rcases h4 with q | q <;> rw [hπ,q,if_pos rfl] <;> omega
        exact k1 t2 (inR (by omega) t2 this) (q2.mono fun v o => here v (by omega) o)
      · obtain ⟨d,hd,only⟩ := lone_site (G:=G) (D0:=D0) r (by omega)
        have xd : x ≠ d := fun q => hd.elim (fun k => (hD d k).2 (q ▸ rx)) fun k => px (q.trans k ▸ pr)
        have ox := (S.te x (pt x px)).1
        rcases S.gate (.inl (pt x px)) ox xd with q | q
        · exact k1 x rx (q.mono fun v h => ⟨h.1,fun k => h.2 (only v k)⟩)
        · exact k2 x rx (q.mono fun v h => ⟨h.1,fun k => h.2 (only v k)⟩)

/-- **If `τ` misses `w`, the board wins.** -/
theorem far_w (S : Quad G r A e f w z τ σ) (hw : ∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,f,w,z]) w t) : False := by
  have N := S.nm
  obtain ⟨s1,s2,s3,s4⟩ := S.s0
  obtain ⟨t1,h1⟩ := some_unit (G:=G) (τ:=τ) (by have := S.tt; omega)
  obtain ⟨ρ1,r1,e1⟩ := take_unit (G:=G) h1 S.tt
  obtain ⟨t3,h3⟩ := some_unit (G:=G) (τ:=ρ1) (by omega)
  obtain ⟨ρ2,r2,e2⟩ := take_unit (G:=G) h3 r1
  obtain ⟨π,hπ⟩ : ∃ π : V → Nat, ∀ v, π v = (if v = t1 then 1 else 0) + if v = t3 then 1 else 0 := ⟨_,fun _ => rfl⟩
  have tπ : total G.verts π = 2 := by
    have a := total_ite_eq G.nodup (G.complete t1) 1
    have b := total_ite_eq G.nodup (G.complete t3) 1
    rw [total_congr fun v _ => hπ v,total_add]; omega
  have sum : ∀ v, τ v = π v + ρ2 v := fun v => by have := e1 v; have := e2 v; have := hπ v; omega
  have pt : ∀ v, π v ≠ 0 → τ v ≠ 0 := fun v h => by have := sum v; omega
  have p0 : ∀ v, ¬ Op r [e,f,w,z] v → π v = 0 := fun v h => Classical.byContradiction fun q => h (S.te v (pt v q)).1
  have pe := p0 e Nm.oe; have pf := p0 f Nm.of'; have pw := p0 w Nm.ow; have pz := p0 z Nm.oz; have pr := p0 r Nm.or'
  -- two units go to `z`, two fill `w`
  have b1 := (S.bad.at_e N ρ2 (fun v => π v + σ v) (fun v h => S.te v (by have := sum v; omega)) r2 fun v _ => by have := sum v; omega).hop_ew N S.ew 1 (by omega)
  have b2 := (b1.go2 N (X:=fun v => Op r [e,f,w,z] v ∧ ¬ Way G (Op r [e,f,w,z]) w v) (sup:=π) (s:=z) (a':=0) (b':=2*σ f) (c':=1) (d':=2) (k':=0) (ρ:=σ) (by omega)
    (fun x d px xd => by
      have q := (S.gate (.inl (pt x px)) (S.te x (pt x px)).1 xd).resolve_left fun q => hw x (pt x px) (q.mono fun _ h => h.1)
      exact (q.keep2).mono fun v h => ⟨⟨h.1.1,fun k => hw x (pt x px) (way_join (h.2.rev.mono fun _ h => h.1) h.1.1 k)⟩,h.1.2⟩)
    (fun v o => ⟨o.1,id⟩) Nm.oz pr pz (fun v _ => Nat.le_refl _) (by names N)).hop_zr N S.zr 1 (by omega)
  have two : ∀ {b σ U}, Bq G r A e f w z 0 b 2 0 1 σ U → False := fun h => by have := (h.hop_wr N S.wr 1 (by omega)).root N; omega
  have xo : ∀ v, (Op r [e,f,w,z] v ∧ Way G (Op r [e,f,w,z]) w v) → Op r [e,f,w,z] v ∧ ¬ (False ∨ (Op r [e,f,w,z] v ∧ ¬ Way G (Op r [e,f,w,z]) w v)) :=
    fun v o => ⟨o.1,fun q => q.elim id fun q => q.2 o.2⟩
  have fw : ¬ Way G (Op r [e,f,w,z]) w f := fun q => by
    have h4 := S.fill (ρ:=fun _ => 0) b2 fun v _ => by omega
    exact two (h4.go N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) q.keep xo Nm.ow N.fr N.fw (fun v o => by
      rw [if_neg (fun q => Nm.of' (q ▸ o))]; omega) (by names N))
  have sw : ∀ {x}, σ x ≠ 0 → ¬ Way G (Op r [e,f,w,z]) w x := fun {x} sx q => by
    rcases S.so x sx with xf | ox
    · exact fw (xf ▸ q)
    · exact two (b2.goO N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) q.keep xo Nm.ow ox (fun v o => by
        by_cases vx : v = x
        · subst vx; simp; omega
        · simp [vx]) (by names N))
  -- four units, two to `e` and two to `z`
  rcases St.ship2 S.bad (c':=ct e f w z 2 0 0 2 0) (Op r [e,f,w,z]) (fun v => π v + σ v) ρ2 e z 2 2 N.ez Nm.or' Nm.oe Nm.oz (by omega) (by omega) (by omega)
    (fun v o => ⟨o,id⟩) (fun v _ => by have := sum v; omega) (by names N) with h | ⟨R,D0,q1,q2,a1,a2,hD,c1,c2,cost⟩
  · have b := (((show Bq G r A e f w z 2 0 0 2 0 ρ2 _ from h).at_e N ρ2 (fun _ => 0) (fun v h => S.te v (by have := sum v; omega)) r2 fun v _ => by omega).hop_ew N S.ew 2 (by omega))
    have := ((b.hop_wr N S.wr 1 (by omega)).hop_zr N S.zr 1 (by omega)).root N
    omega
  · have tot : total G.verts (fun v => (open Classical in if ¬ R v then π v + σ v else 0)) =
        total G.verts (fun v => (open Classical in if ¬ R v then π v else 0)) + total G.verts (fun v => (open Classical in if ¬ R v then σ v else 0)) := by
      rw [← total_add]; exact total_congr fun v _ => by split <;> omega
    rw [tot] at cost
    -- a unit in the region reaches `z`
    have reach : ∀ x, (τ x ≠ 0 ∨ σ x ≠ 0) → Op r [e,f,w,z] x → R x → sites G D0 ≤ 1 → q2 = 2 := fun x hx ox rx le => by
      rcases c2 with c2 | ⟨c2,k2⟩
      · exact c2
      · exfalso
        obtain ⟨d,hd,only⟩ := lone_site (G:=G) (D0:=D0) r le
        have xd : x ≠ d := fun q => hd.elim (fun k => (hD d k).2 (q ▸ rx)) fun k => ox.1 (q.trans k)
        rcases S.gate hx ox xd with q | q
        · exact (hx.elim (hw x) sw) (q.mono fun _ h => h.1)
        · exact k2 x rx (q.mono fun v h => ⟨h.1,fun k => h.2 (only v k)⟩)
    by_cases tR : ∃ t, π t ≠ 0 ∧ R t
    · obtain ⟨t,pt',rt⟩ := tR
      have ht := S.te t (pt t pt')
      have q1' : q1 = 2 := c1.resolve_right fun k => k.2 t rt (.edge ht.2)
      have := reach t (.inl (pt t pt')) ht.1 rt (by omega)
      omega
    · have : 2 ≤ total G.verts (fun v => (open Classical in if ¬ R v then π v else 0)) := Nat.le_of_not_lt fun q => tR (in_region (G:=G) (s:=π) (R:=R) (by omega))
      obtain ⟨x,sx,rx⟩ := in_region (G:=G) (s:=σ) (R:=R) (by have := S.ts; omega)
      rcases S.so x sx with xf | ox
      · have q2' : q2 = 2 := c2.resolve_right fun k => k.2 x rx (.edge (xf ▸ S.fz))
        omega
      · have := reach x (.inr sx) ox rx (by omega)
        omega
end Quad
end Seven
#print axioms Seven.Quad.miss
#print axioms Seven.Quad.far_w
