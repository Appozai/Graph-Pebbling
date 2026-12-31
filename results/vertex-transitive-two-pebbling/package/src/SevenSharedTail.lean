import SevenSharedFour

/-! # One shared door, the 4-2 split: the end
    All of `τ` sits on one hole `h`. `mixed`: one unit of `σ` on `h`, one on a solid site. `swing`, `back`: both units of `σ` on one solid site `s`; its solid part is
    left through a hole next to `w`, or through `h`. `DoorFour.false`: no such board loses. -/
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

theorem Shared.Part.solid {l : List V} {s y : V} (k : Shared.Part G r A l s y) (as : 1 ≤ A s) (os : Op r l s) : Op r l y ∧ 1 ≤ A y :=
  k.elim (fun q => q ▸ ⟨os,as⟩) fun q => q.1

/-- From `s` through its solid part to a site next to it. -/
theorem Shared.Part.out {l : List V} {s y p : V} (k : Shared.Part G r A l s y) (yp : G.adj y p) : Way G (fun v => Op r l v ∧ 1 ≤ A v) p s := by
  rcases k with q | q
  · exact .edge (q ▸ yp)
  · exact q.2.snoc q.1 yp

/-- From a site of the solid part of `s` to a site next to `s`. -/
theorem Shared.Part.home {l : List V} {s y p : V} (k : Shared.Part G r A l s y) (as : 1 ≤ A s) (os : Op r l s) (sp : G.adj s p) : Way G (fun v => Op r l v ∧ 1 ≤ A v) p y := by
  rcases k with q | q
  · exact .edge (q ▸ sp)
  · exact q.2.rev.snoc ⟨os,as⟩ sp

namespace DoorFour
variable {e f w u : V} {τ σ : V → Nat}

theorem one_hole (S : DoorFour G r A e f w u τ σ) {h x : V} (hh : τ h ≠ 0) (hx : τ x + σ x ≠ 0) (ax : A x = 0) : x = h := Classical.byContradiction fun ne =>
  S.shared.two_holes S.noe S.nof S.ae S.af (x:=h) (y:=x) (by omega) hx (S.holes hh) ax (fun k => ne k.symm) (S.reach hh)

theorem mixed (S : DoorFour G r A e f w u τ σ) {h s : V} (ht : ∀ v, τ v = if v = h then 4 else 0) (hs : ∀ v, σ v = (if v = s then 1 else 0) + if v = h then 1 else 0)
    (as : 1 ≤ A s) : False := by
  have N := S.nm
  have th : τ h ≠ 0 := by rw [ht,if_pos rfl]; omega
  have sg : σ s ≠ 0 := by rw [hs,if_pos rfl]; omega
  have oh := S.ote h th
  have hf := (S.osf h (by rw [hs,if_pos rfl]; omega)).2
  have os := S.osf s sg
  have ns := Nm.iff.1 os.1
  have h1 := S.bad.goO N (a':=0) (b':=0) (c':=1) (d':=0) (k':=0) (ρ:=fun v => (if v = h then 4 else 0) + if v = s then 1 else 0) (S.reach th) (fun v o => ⟨o,id⟩) Nm.ow oh.1
    (fun v _ => by have := ht v; have := hs v; omega) (by names N)
  have two : total G.verts (fun v => if v = h then 2 else 0) = 2 := total_ite_eq G.nodup (G.complete h) 2
  have h2 := h1.at_e N (fun v => if v = h then 2 else 0) (fun v => (if v = h then 2 else 0) + if v = s then 1 else 0) (fun v k => by
      have : v = h := Classical.byContradiction fun q => k (if_neg q)
      rw [this]; exact oh) two (fun v _ => by by_cases vh : v = h <;> simp [vh]; omega)
  have h3 := (h2.at_f N (fun v => if v = h then 2 else 0) (fun v => if v = s then 1 else 0) (fun v k => by
      have : v = h := Classical.byContradiction fun q => k (if_neg q)
      rw [this]; exact ⟨oh.1,hf⟩) two (fun v _ => by omega)).hop_ew N S.ew 1 (by omega)
  refine root_fork h3 S.wr (v:=f) (x:=s) (.inr S.fw) N.fr ns.1 ns.2.2.1 ns.2.2.2.1 as ?_ ?_ (fun _ => ?_) (S:=fun _ => False) (.edge os.2) fun v k => k.elim
  · refine Nat.le_trans ?_ (St.ge os.1); simp
  · rw [St.off Nm.ow,S.shared.ctw]; omega
  · rw [St.off Nm.of',S.shared.ctf]; omega

/-- The solid part of `s` is next to a hole next to the door. -/
theorem swing (S : DoorFour G r A e f w u τ σ) {s y p : V} (hs : ∀ v, σ v = if v = s then 2 else 0) (as : 1 ≤ A s) (ky : Shared.Part G r A [e,f,w,u] s y) (yp : G.adj y p)
    (op : Op r [e,f,w,u] p) (pw : G.adj p w) : False := by
  have N := S.nm
  have sg : σ s ≠ 0 := by rw [hs,if_pos rfl]; omega
  have os := S.away s (by omega)
  have ns := Nm.iff.1 os.1
  have sp : s ≠ p := fun q => os.2.1 (q ▸ pw)
  obtain ⟨D,l,d1,d2,d3⟩ := S.pay.goIn (ρ:=fun v => if v = s then 1 else 0) ((ky.out yp).mono fun _ h => h.1) (fun v o => ⟨o,id⟩) os.1 op id sp (fun v _ => by
    rw [hs]; split <;> omega)
  have ds := d2 s os.1; rw [if_pos rfl] at ds
  have dw := d3 w Nm.ow; rw [S.shared.ctw] at dw
  exact root_fork l S.wr (.inr pw) op.1 ns.1 sp ns.2.2.2.1 as (by omega) dw (fun _ => by omega) (ky.out yp) fun v h => ⟨h.2,h.1.1⟩

/-- The solid part of `s` is next to `h`. -/
theorem back (S : DoorFour G r A e f w u τ σ) {h s y : V} {X : V → Prop} (ht : ∀ v, τ v = if v = h then 4 else 0) (hs : ∀ v, σ v = if v = s then 2 else 0) (sh : s ≠ h)
    (as : 1 ≤ A s) (ky : Shared.Part G r A [e,f,w,u] s y) (yh : G.adj y h) (hX : ∀ v, X v → Op r [e,f,w,u] v) (way : Way G (fun v => X v ∧ ¬ Shared.Part G r A [e,f,w,u] s v) w h) : False := by
  have N := S.nm
  have th : τ h ≠ 0 := by rw [ht,if_pos rfl]; omega
  have sg : σ s ≠ 0 := by rw [hs,if_pos rfl]; omega
  have oh := S.ote h th
  have os := S.osf s sg
  have oy := ky.solid as os.1
  have ny := Nm.iff.1 oy.1
  have h1 := S.bad.goO N (a':=0) (b':=0) (c':=1) (d':=0) (k':=0) (ρ:=fun v => (if v = h then 3 else 0) + if v = s then 2 else 0) way (fun v o => ⟨hX v o.1,id⟩) Nm.ow oh.1
    (fun v _ => by have := ht v; have := hs v; by_cases vh : v = h <;> simp [vh] at * <;> omega) (by names N)
  have two : ∀ x, total G.verts (fun v => if v = x then 2 else 0) = 2 := fun x => total_ite_eq G.nodup (G.complete x) 2
  have h2 := h1.at_e N (fun v => if v = h then 2 else 0) (fun v => (if v = h then 1 else 0) + if v = s then 2 else 0) (fun v k => by
      have : v = h := Classical.byContradiction fun q => k (if_neg q)
      rw [this]; exact oh) (two h) (fun v _ => by by_cases vh : v = h <;> simp [vh]; omega)
  have h3 := (h2.at_f N (fun v => if v = s then 2 else 0) (fun v => if v = h then 1 else 0) (fun v k => by
      have : v = s := Classical.byContradiction fun q => k (if_neg q)
      rw [this]; exact os) (two s) (fun v _ => by omega)).hop_ew N S.ew 1 (by omega)
  obtain ⟨D,l,d1,_,d3⟩ := h3.goIn (ρ:=fun _ => 0) (X:=fun _ => False) (.edge (G.symm yh)) (fun v o => o.elim) oh.1 oy.1 (fun q => q.elim id fun q => q.2 ky) (adj_ne yh).symm
    (fun v _ => by omega)
  have dw := d3 w Nm.ow; rw [S.shared.ctw] at dw
  have df := d3 f Nm.of'; rw [S.shared.ctf] at df
  exact root_fork l S.wr (.inr S.fw) N.fr ny.1 ny.2.2.1 ny.2.2.2.1 oy.2 (by omega) (by omega) (fun _ => by omega) (ky.home as os.1 os.2) fun v h => ⟨h.2,h.1.1⟩

/-- Both units of `σ` on one solid site. -/
theorem single (S : DoorFour G r A e f w u τ σ) {h s : V} (ht : ∀ v, τ v = if v = h then 4 else 0) (hs : ∀ v, σ v = if v = s then 2 else 0) (as : 1 ≤ A s) : False := by
  have N := S.nm
  have th : τ h ≠ 0 := by rw [ht,if_pos rfl]; omega
  have sg : σ s ≠ 0 := by rw [hs,if_pos rfl]; omega
  have uh : τ h + σ h ≠ 0 := by omega
  have us : τ s + σ s ≠ 0 := by omega
  have ah := S.holes th
  have sh : s ≠ h := fun q => by rw [q,ah] at as; omega
  have oh := S.away h uh; have os := S.away s us
  -- a way from `s` to the door leaves the solid part through a third hole
  have leave : ∀ {X : V → Prop}, (∀ v, X v → Op r [e,f,w,u] v) → Way G X w s → ∃ p, X p ∧ A p = 0 ∧ ¬ G.adj p w ∧ p ≠ h := fun {X} hX q => by
    obtain ⟨y,p,ky,yp,xp,ap,way⟩ := S.shared.exit_hole us as hX q
    exact ⟨p,xp,ap,fun pw => S.swing hs as ky yp (hX p xp) pw,fun ph => S.back ht hs sh as ky (ph ▸ yp) hX (ph ▸ way)⟩
  have sw : Way G (Op r [e,f,w,u]) w s := by
    apply Classical.byContradiction; intro no
    have pm := S.shared.pair_miss S.noe S.nof (a:=s) (b:=s) (π:=σ) (fun v => by rw [hs]; split <;> rfl) us us S.pay
    exact (S.either us).elim no (pm.1 no)
  obtain ⟨p,op,ap,pw,ph⟩ := leave (fun _ h => h) sw
  obtain ⟨q,oq,qw,aq,hq⟩ := S.shared.door_hole uh (fun _ h => h) (S.reach th)
  have pq : p ≠ q := fun k => pw (k ▸ qw)
  have hq' : h ≠ q := fun k => oh.2.1 (k ▸ qw)
  have sq : s ≠ q := fun k => os.2.1 (k ▸ qw)
  have sp : s ≠ p := fun k => by rw [k,ap] at as; omega
  have solid : ∀ v, (Op r [e,f,w,u] v ∨ v = u) → v ≠ h → v ≠ p → v ≠ q → 1 ≤ A v := fun v o a b c => S.shared.full S.ae S.af oh.1 op oq ah ap aq ph.symm hq' pq o a b c
  by_cases off : Way G (fun v => Op r [e,f,w,u] v ∧ v ≠ p) w s
  · obtain ⟨p',op',ap',pw',ph'⟩ := leave (fun _ h => h.1) off
    have := solid p' (.inl op'.1) ph' op'.2 fun k => pw' (k ▸ qw)
    omega
  · obtain ⟨k1,k2⟩ := (S.shared.gate S.noe S.nof us sp).resolve_left off
    -- both parts of the way avoid `q`
    have j1 : Way G (fun v => (Op r [e,f,w,u] v ∧ v ≠ p) ∧ v ≠ q) u s := by
      rcases way_hit q k1 with k | ⟨_,k⟩
      · exact k
      · exact absurd ((k.mono fun _ h => h.1).snoc ⟨oq,pq.symm⟩ qw) off
    have j2 : Way G (fun v => (Op r [e,f,w,u] v ∧ v ≠ p) ∧ v ≠ q) r u := by
      rcases way_hit q k2.rev with k | ⟨_,k⟩
      · exact k.rev
      · exact absurd (way_join hq oq (k.rev.mono fun _ h => h.1.1)) (S.shared.lane uh)
    have k : Way G (fun v => (Op r [e,f,w,u] v ∨ v = u) ∧ v ≠ p ∧ v ≠ q) r s :=
      way_join (j1.mono fun v h => ⟨.inl h.1.1,h.1.2,h.2⟩) ⟨.inr rfl,fun k => Nm.oz (k ▸ op),fun k => Nm.oz (k ▸ oq)⟩ (j2.mono fun v h => ⟨.inl h.1.1,h.1.2,h.2⟩)
    have fin : ∀ {t}, τ t + σ t ≠ 0 → ¬ Way G (fun v => ((Op r [e,f,w,u] v ∨ v = u) ∧ v ≠ p ∧ v ≠ q) ∧ ¬ (v = s ∨ v = h)) t r := fun {t} ht k =>
      S.shared.solid_root ht (fun v h => ⟨solid v h.1.1 (fun q => h.2 (.inr q)) h.1.2.1 h.1.2.2,h.1.1⟩) k.rev
    rcases k.rev.meet (P:=fun v => v = s ∨ v = h) with k | ⟨t,ht,k⟩
    · exact fin us k
    · rcases ht with rfl | rfl
      · exact fin us k
      · exact fin uh k

/-- **No board with a 4-2 split at one shared door loses.** -/
theorem false (S : DoorFour G r A e f w u τ σ) : False := by
  have N := S.nm
  obtain ⟨h,hh⟩ := some_unit (G:=G) (τ:=τ) (by have := S.tt; omega)
  have off : ∀ v, v ≠ h → τ v = 0 := fun v vh => Classical.byContradiction fun q => vh (S.one_hole hh (by omega) (S.holes q))
  have ht : ∀ v, τ v = if v = h then 4 else 0 := fun v => by
    by_cases vh : v = h
    · rw [if_pos vh,vh,← S.tt,← total_ite_eq G.nodup (G.complete h) (τ h)]
      refine total_congr fun x _ => ?_
      by_cases xh : x = h
      · rw [if_pos xh,xh]
      · rw [if_neg xh,off x xh]
    · rw [if_neg vh]; exact off v vh
  obtain ⟨s,hs⟩ := some_unit (G:=G) (τ:=σ) (by have := S.ts; omega)
  obtain ⟨σ1,t1,e1⟩ := take_unit (G:=G) hs S.ts
  obtain ⟨t,hs1⟩ := some_unit (G:=G) (τ:=σ1) (by omega)
  obtain ⟨σ2,t2,e2⟩ := take_unit (G:=G) hs1 t1
  have z2 : ∀ v, σ2 v = 0 := fun v => by have := le_total_of_mem (f:=σ2) (G.complete v); omega
  have sum : ∀ v, σ v = (if v = s then 1 else 0) + if v = t then 1 else 0 := fun v => by have := e1 v; have := e2 v; have := z2 v; omega
  have ht' : σ t ≠ 0 := by rw [sum,if_pos (rfl : t = t)]; omega
  have hole : ∀ {x}, σ x ≠ 0 → A x = 0 → x = h := fun {x} hx ax => S.one_hole hh (by omega) ax
  by_cases as : A s = 0
  · have sh := hole hs as
    by_cases at' : A t = 0
    · have th := hole ht' at'
      obtain ⟨v,hv,vh⟩ := S.spread h
      have a := off v vh; have b := sum v
      rw [if_neg (fun q => vh (q.trans sh)),if_neg (fun q => vh (q.trans th))] at b; omega
    · exact S.mixed ht (s:=t) (fun v => by rw [sum,sh,Nat.add_comm]) (by omega)
  · by_cases at' : A t = 0
    · have th := hole ht' at'
      exact S.mixed ht (s:=s) (fun v => by rw [sum,th]) (by omega)
    · by_cases st : s = t
      · exact S.single ht (s:=s) (fun v => by rw [sum,← st]; split <;> rfl) (by omega)
      · have os := S.osf s hs; have ot := S.osf t ht'
        have ge : ∀ x, σ x ≠ 0 → 2 ≤ St (Op r [e,f,w,u]) (ct e f w u 0 0 2 0 0) σ (fun _ => False) x := fun x hx => by
          have := St.ge (c:=ct e f w u 0 0 2 0 0) (σ:=σ) (U:=fun _ => False) (S.osf x hx).1; omega
        exact two_solid S.pay st os.2 ot.2 N.fr S.fw S.wr (by omega) (ge s hs) (by omega) (ge t ht') (by rw [St.off Nm.ow,S.shared.ctw]; omega)
          (Nm.iff.1 os.1).2.2.2.1 (Nm.iff.1 ot.1).2.2.2.1
end DoorFour
end Seven
#print axioms Seven.DoorFour.false
