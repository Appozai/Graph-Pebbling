import SevenQuadDoors

/-! # The 4-2 split with two different doors, last step
    `ecut`: one unit of `τ` and `σ` do not reach `w` three times through `O` and `e`. `far_z`: if `τ` misses `z`, the board wins. `Quad.false`: no such board loses. -/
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

/-- Split a walk at the first visit of `f`, which is then an open site. -/
theorem way_hit {S : V → Prop} {a b : V} (f : V) (w : Way G S b a) : Way G (fun c => S c ∧ c ≠ f) b a ∨ (S f ∧ Way G (fun c => S c ∧ c ≠ f) f a) := by
  induction w with
  | edge h => exact .inl (.edge h)
  | @step a c h sc _ ih =>
    by_cases cf : c = f
    · subst cf; exact .inr ⟨sc,.edge h⟩
    · exact ih.imp (fun q => .step h ⟨sc,cf⟩ q) fun q => ⟨q.1,.step h ⟨sc,cf⟩ q.2⟩

namespace Quad
variable {e f w z : V} {τ σ : V → Nat}

/-- A walk through `O` and `e`: either it misses `e`, or `e` has the same end. -/
theorem split_e {X : V → Prop} {s x : V} (q : Way G X s x) : Way G (fun v => X v ∧ v ≠ e) s x ∨ Way G (fun v => X v ∧ v ≠ e) s e :=
  (way_split e q.rev).imp Way.rev Way.rev

open Classical in
theorem ecut (S : Quad G r A e f w z τ σ) (hz : ∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,f,w,z]) z t) :
    Shut G (fun v => v ≠ r ∧ ¬ (v = f ∨ v = w ∨ v = z)) σ w 2 := by
  have N := S.nm
  obtain ⟨s1,s2,s3,s4⟩ := S.s0
  obtain ⟨t1,h1⟩ := some_unit (G:=G) (τ:=τ) (by have := S.tt; omega)
  obtain ⟨ρ1,r1,e1⟩ := take_unit (G:=G) h1 S.tt
  have ht := S.te t1 h1
  have nt := Nm.iff.1 ht.1
  obtain ⟨π,hπ⟩ : ∃ π : V → Nat, ∀ v, π v = if v = t1 then 1 else 0 := ⟨_,fun _ => rfl⟩
  have pe : π e = 0 := by rw [hπ,if_neg nt.2.1.symm]
  have pf : π f = 0 := by rw [hπ,if_neg nt.2.2.1.symm]
  have pw : π w = 0 := by rw [hπ,if_neg nt.2.2.2.1.symm]
  have pz : π z = 0 := by rw [hπ,if_neg nt.2.2.2.2.symm]
  have pr : π r = 0 := by rw [hπ,if_neg nt.1.symm]
  have p1 : π t1 = 1 := by rw [hπ,if_pos rfl]
  have sum : ∀ v, τ v = π v + ρ1 v := fun v => by rw [e1 v,hπ v]
  rcases St.ship2 S.bad (c':=ct e f w z 1 0 2 0 0) (Op r [e,f,w,z]) (fun v => π v + σ v) ρ1 e w 1 2 N.ew Nm.or' Nm.oe Nm.ow (by omega) (by omega) (by omega)
    (fun v o => ⟨o,id⟩) (fun v _ => by have := sum v; omega) (by names N) with h | ⟨R,D0,q1,q2,a1,a2,hD,c1,c2,cost⟩
  · have b := ((show Bq G r A e f w z 1 0 2 0 0 ρ1 _ from h).at_e N ρ1 (fun _ => 0) (fun v h => S.te v (by have := sum v; omega)) r1 fun v _ => by omega).hop_ew N S.ew 2 (by omega)
    have := (b.hop_wr N S.wr 2 (by omega)).root N
    omega
  · have tot : total G.verts (fun v => if ¬ R v then π v + σ v else 0) =
        total G.verts (fun v => if ¬ R v then π v else 0) + total G.verts (fun v => if ¬ R v then σ v else 0) := by
      rw [← total_add]; exact total_congr fun v _ => by split <;> omega
    rw [tot] at cost
    have tR : ¬ R t1 := fun rt => by
      have q1' : q1 = 1 := c1.resolve_right fun k => k.2 t1 rt (.edge ht.2)
      rcases c2 with c2 | ⟨c2,k2⟩
      · omega
      · obtain ⟨d,hd,only⟩ := lone_site (G:=G) (D0:=D0) r (by omega)
        have xd : t1 ≠ d := fun q => hd.elim (fun k => (hD d k).2 (q ▸ rt)) fun k => ht.1.1 (q.trans k)
        rcases S.gate (.inl h1) ht.1 xd with q | q
        · exact k2 t1 rt (q.mono fun v h => ⟨h.1,fun k => h.2 (only v k)⟩)
        · exact hz t1 h1 (q.mono fun _ h => h.1)
    have o1 := out_region (G:=G) (s:=π) tR
    rcases c2 with c2 | ⟨c2,k2⟩
    · omega
    · refine ⟨R,fun v => D0 v ∨ (v = e ∧ q1 = 1),a2,fun v d => ?_,fun x rx q => ?_,?_⟩
      · rcases d with d | d
        · have := hD v d; have n := Nm.iff.1 this.1; exact ⟨⟨n.1,by grind⟩,this.2⟩
        · rw [d.1]; exact ⟨⟨N.er,by have := N.ef; have := N.ew; have := N.ez; grind⟩,a1⟩
      · rcases way_hit e q with k | ⟨oe,k⟩
        · exact k2 x rx (k.mono fun v h => ⟨Nm.iff.2 (by grind),fun j => h.1.2 (.inl j)⟩)
        · rcases c1 with c1 | ⟨c1,k1⟩
          · exact oe.2 (.inr ⟨rfl,c1⟩)
          · exact k1 x rx (k.mono fun v h => ⟨Nm.iff.2 (by grind),fun j => h.1.2 (.inl j)⟩)
      · have a := sites_or (G:=G) D0 (fun v => v = e ∧ q1 = 1)
        have b : sites G (fun v => v = e ∧ q1 = 1) ≤ q1 := by
          rcases c1 with c1 | ⟨c1,_⟩
          · exact Nat.le_trans (sites_mono fun v h => h.1) (Nat.le_of_eq ((sites_eq e).trans c1.symm))
          · exact Nat.le_of_eq ((total_zero_of_all_zero fun v _ => if_neg fun q => by omega).trans c1.symm)
        omega

open Classical in
/-- **If `τ` misses `z`, the board wins.** -/
theorem far_z (S : Quad G r A e f w z τ σ) (hz : ∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,f,w,z]) z t) : False := by
  have N := S.nm
  obtain ⟨s1,s2,s3,s4⟩ := S.s0
  have ec := S.ecut hz
  have three : sites G (fun v => v = f ∨ v = w ∨ v = z) ≤ 3 := by
    have := sites_list (G:=G) [f,w,z]
    exact Nat.le_trans (sites_mono fun v h => by simpa using h) this
  have conv : ∀ {v}, ((v ≠ r ∧ ¬ (v = f ∨ v = w ∨ v = z)) ∧ v ≠ e) → Op r [e,f,w,z] v := fun {v} h => Nm.iff.2 (by grind)
  have noe : ∀ {x}, ¬ Way G (Op r [e,f,w,z]) r x → ¬ Way G (fun v => v ≠ r ∧ ¬ (v = f ∨ v = w ∨ v = z)) r x := fun {x} h q =>
    (split_e q).elim (fun q => h (q.mono fun _ => conv)) fun q => S.lane_e (q.mono fun _ => conv)
  -- the price: both units of `σ` reach `z` through `O` and `e`
  have nc : NoCut G (fun v => v ≠ r ∧ ¬ (v = f ∨ v = w ∨ v = z)) σ z := by
    rcases twin_gate S.up (Z:=fun v => v = f ∨ v = w ∨ v = z) (by have := N.wr; have := N.fr; have := N.zr; grind) three s4 S.ts with ⟨x,sx,q⟩ | ⟨y,hy,sy,q,nc⟩
    · exact absurd q (noe (S.lane_s sx))
    · rcases hy with rfl | rfl | rfl
      · exact absurd q (noe S.lane_f)
      · exact absurd ec nc.shut
      · exact nc
  obtain ⟨R1,D1,a1,b1,c1,cost1⟩ := ec
  obtain ⟨R2,D2,a2,b2,c2,cost2⟩ := S.zcut
  have fR : ¬ R2 f := fun q => c2 f q (.edge S.fz)
  by_cases one : ∃ d, D2 d
  · obtain ⟨d,hd⟩ := one
    have s2' := sites_drop (G:=G) hd
    obtain ⟨x,sx,rx⟩ := in_region (G:=G) (s:=σ) (R:=R1) (by have := S.ts; omega)
    have rx2 : R2 x := Classical.byContradiction fun q => by have := out_region (G:=G) (s:=σ) q; omega
    have only : ∀ v, D2 v → v = d := fun v hv => Classical.byContradiction fun ne => by
      have := sites_drop (G:=G) (p:=fun v => D2 v ∧ v ≠ d) ⟨hv,ne⟩; omega
    obtain ⟨d0,hd0,only0⟩ := lone_site (G:=G) (D0:=D1) d (by omega)
    have xf : x ≠ f := fun q => fR (q ▸ rx2)
    have ox := (S.so x sx).resolve_left xf
    have xd : x ≠ d := fun q => (b2 d hd).2 (q ▸ rx2)
    have xd0 : x ≠ d0 := fun q => hd0.elim (fun k => (b1 d0 k).2 (q ▸ rx)) fun k => xd (q.trans k)
    have open1 : ∀ {v}, Op r [d,d0,f,w,z] v → (v ≠ r ∧ ¬ (v = f ∨ v = w ∨ v = z)) ∧ ¬ D1 v := fun {v} h => by
      unfold Op at h; simp at h
      exact ⟨⟨h.1,by grind⟩,fun q => h.2.2.1 (only0 v q)⟩
    rcases S.gate2 (.inr sx) ox xd xd0 with q | q
    · exact c1 x rx (q.mono fun _ => open1)
    · rcases way_hit e q with k | ⟨oe,k⟩
      · refine c2 x rx2 (k.mono fun v h => ?_)
        have h1 := h.1; unfold Op at h1; simp at h1
        exact ⟨Nm.iff.2 (by grind),fun q => h1.2.1 (only v q)⟩
      · exact c1 x rx ((k.mono fun _ h => open1 h.1).snoc (open1 oe) S.ew)
  · -- one unit `a` misses `z`
    have none : sites G D2 = 0 := total_zero_of_all_zero fun v _ => if_neg fun q => one ⟨v,q⟩
    obtain ⟨a,sa,ra⟩ := in_region (G:=G) (s:=σ) (R:=R2) (by have := S.ts; omega)
    have az : ¬ Way G (Op r [e,f,w,z]) z a := fun q => c2 a ra (q.mono fun v o => ⟨o,fun q => one ⟨v,q⟩⟩)
    have af : a ≠ f := fun q => fR (q ▸ ra)
    have oa := (S.so a sa).resolve_left af
    have na := Nm.iff.1 oa
    have aw : Way G (Op r [e,f,w,z]) w a := ((S.gate (.inr sa) oa na.1).resolve_right fun q => az (q.mono fun _ h => h.1)).mono fun _ h => h.1
    obtain ⟨σ1,ts1,es⟩ := take_unit (G:=G) sa S.ts
    obtain ⟨b,hb⟩ := some_unit (G:=G) (τ:=σ1) (by omega)
    obtain ⟨σ2,ts2,es2⟩ := take_unit (G:=G) hb ts1
    have sb : σ b ≠ 0 := by have := es b; omega
    have nb : b ≠ e ∧ b ≠ w ∧ b ≠ z ∧ b ≠ r := ⟨fun q => sb (q ▸ s1),fun q => sb (q ▸ s2),fun q => sb (q ▸ s3),fun q => sb (q ▸ s4)⟩
    obtain ⟨π,hπ⟩ : ∃ π : V → Nat, ∀ v, π v = (if v = e then 1 else 0) + if v = b then 1 else 0 := ⟨_,fun _ => rfl⟩
    obtain ⟨α,hα⟩ : ∃ α : V → Nat, ∀ v, α v = if v = a then 1 else 0 := ⟨_,fun _ => rfl⟩
    have pe : π e = 1 := by rw [hπ,if_pos rfl,if_neg nb.1.symm]
    have pf : π f ≤ σ f := by
      have h1 := es f; have h2 := es2 f
      rw [if_neg af.symm] at h1
      rw [hπ,if_neg N.ef.symm]; omega
    have pw : π w = 0 := by rw [hπ,if_neg N.ew.symm,if_neg nb.2.1.symm]
    have pz : π z = 0 := by rw [hπ,if_neg N.ez.symm,if_neg nb.2.2.1.symm]
    have pr : π r = 0 := by rw [hπ,if_neg N.er.symm,if_neg nb.2.2.2.symm]
    have g := S.bad.at_e N τ σ S.te S.tt fun v _ => Nat.le_refl _
    rcases St.ship g (c':=ct e f w z 2 0 0 2 0) (fun v => Op r [e,f,w,z] v ∧ Way G (Op r [e,f,w,z]) z v) π α z 2 Nm.or' Nm.oz pr pz (fun v o => ⟨o.1,id⟩)
      (fun v o => by
        have ve : v ≠ e := fun q => Nm.oe (q ▸ o)
        have := es v; have := es2 v; rw [hπ,hα,if_neg ve]; omega) (by names N) with h | ⟨R3,D3,a3,b3,c3,cost3⟩
    · have h1 := ((show Bq G r A e f w z 2 0 0 2 0 α _ from h).hop_ew N S.ew 1 (by omega)).hop_zr N S.zr 1 (by omega)
      have h2 := h1.goO N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) (avoid aw az)
        (fun v o => ⟨o.1,fun q => q.elim id fun q => o.2 q.2⟩) Nm.ow oa (fun v o => by rw [hα]; omega) (by names N)
      have := (h2.hop_wr N S.wr 1 (by omega)).root N
      omega
    · -- a cut for `e` and `b` is a cut for `σ`
      obtain ⟨Rn,hR⟩ : ∃ Rn : V → Prop, ∀ v, Rn v ↔ (v = a ∨ R3 v) := ⟨_,fun _ => Iff.rfl⟩
      have cost := nc Rn (fun v => D3 v ∨ (v = e ∧ ¬ R3 e)) (fun q => ((hR z).1 q).elim (fun q => na.2.2.2.2 q.symm) a3) (fun v d => by
        rcases d with d | d
        · obtain ⟨⟨o,q⟩,nr⟩ := b3 v d
          have := Nm.iff.1 o
          exact ⟨⟨this.1,by grind⟩,fun k => ((hR v).1 k).elim (fun k => az (k ▸ q)) nr⟩
        · rw [d.1]; exact ⟨⟨N.er,by have := N.ef; have := N.ew; have := N.ez; grind⟩,fun k => ((hR e).1 k).elim (fun k => na.2.1 k.symm) d.2⟩) (fun x sx rx q => by
        have rx := (hR x).1 rx
        have back : ∀ {y}, Way G (fun v => ((v ≠ r ∧ ¬ (v = f ∨ v = w ∨ v = z)) ∧ ¬ (D3 v ∨ (v = e ∧ ¬ R3 e))) ∧ v ≠ e) z y →
            Way G (fun v => (Op r [e,f,w,z] v ∧ Way G (Op r [e,f,w,z]) z v) ∧ ¬ D3 v) z y := fun {y} q =>
          q.keep.mono fun v h => ⟨⟨conv ⟨h.1.1.1,h.1.2⟩,h.2.mono fun u k => conv ⟨k.1.1,k.2⟩⟩,fun k => h.1.1.2 (.inl k)⟩
        rcases way_hit e q with k | ⟨oe,k⟩
        · rcases rx with rx | rx
          · exact az (rx ▸ (back k).mono fun _ h => h.1.1)
          · exact c3 x rx (back k)
        · have re : R3 e := Classical.byContradiction fun k => oe.2 (.inr ⟨rfl,k⟩)
          rcases split_e q with j | j
          · rcases rx with rx | rx
            · exact az (rx ▸ (back j).mono fun _ h => h.1.1)
            · exact c3 x rx (back j)
          · exact c3 e re (back j))
      have le1 : total G.verts (fun v => if ¬ Rn v then σ v else 0) + (if ¬ R3 e then 1 else 0) ≤ total G.verts (fun v => if ¬ R3 v then π v else 0) := by
        rw [← total_ite_eq G.nodup (G.complete e) (if ¬ R3 e then 1 else 0),← total_add]
        refine total_le_total fun v _ => ?_
        by_cases ve : v = e
        · subst ve; rw [s1,pe]; simp
        · by_cases va : v = a
          · have : Rn v := (hR v).2 (.inl va)
            simp [this,ve]
          · have h1 := es v; have h2 := es2 v; have h3 := hπ v
            have h4 : σ2 v = 0 := Classical.byContradiction fun q => by
              have := le_total_of_mem (f:=σ2) (G.complete v); omega
            rw [if_neg va] at h1; rw [if_neg ve] at h3
            by_cases rv : R3 v
            · have : Rn v := (hR v).2 (.inr rv)
              simp [this,ve]
            · have : ¬ Rn v := fun q => ((hR v).1 q).elim va rv
              simp [this,rv,ve]; omega
      have le2 : sites G (fun v => D3 v ∨ (v = e ∧ ¬ R3 e)) ≤ sites G D3 + if ¬ R3 e then 1 else 0 := by
        have a := sites_or (G:=G) D3 (fun v => v = e ∧ ¬ R3 e)
        by_cases re : R3 e
        · have : sites G (fun v => v = e ∧ ¬ R3 e) = 0 := total_zero_of_all_zero fun v _ => if_neg fun q => q.2 re
          rw [if_neg fun q => q re]; omega
        · have : sites G (fun v => v = e ∧ ¬ R3 e) ≤ 1 := Nat.le_trans (sites_mono fun v h => h.1) (Nat.le_of_eq (sites_eq e))
          rw [if_pos re]; omega
      omega

/-- **No board with a 4-2 split at two different doors loses.** -/
theorem false (S : Quad G r A e f w z τ σ) : False := S.miss.elim S.far_z S.far_w
end Quad
end Seven
#print axioms Seven.Quad.false
