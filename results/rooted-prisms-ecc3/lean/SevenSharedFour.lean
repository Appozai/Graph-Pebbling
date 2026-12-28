import SevenSharedDoor

/-! # One shared door, the 4-2 split
    `Shared.pair_miss`: in a pair of units that can be spared together, if one misses `w` the other misses `u`, and if one misses `u` the other misses `w`.
    `exit_hole`: a solid unit that reaches the door leaves its solid part through a hole. `DoorFour.false`: four units next to `e` and two next to `f` never lose. -/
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

/-- If one of two units reaches `s` off every site, a cut for both stops the other one. -/
theorem other_misses {X : V → Prop} {π : V → Nat} {s a b : V} (cut : Shut G X π s 2) (hπ : ∀ v, π v = (if v = a then 1 else 0) + if v = b then 1 else 0)
    (rob : ∀ d, a ≠ d → Way G (fun v => X v ∧ v ≠ d) s a) : ¬ Way G X s b := fun q => by
  obtain ⟨R,D0,sR,hD,c,cost⟩ := cut
  have aR : ¬ R a := fun ra => by
    by_cases one : ∃ d, D0 d
    · obtain ⟨d,hd,only⟩ := lone_site (G:=G) (D0:=D0) (Classical.choose one) (by omega)
      have dD : D0 d := hd.elim id fun k => k ▸ Classical.choose_spec one
      exact c a ra ((rob d fun k => (hD d dD).2 (k ▸ ra)).mono fun v h => ⟨h.1,fun k => h.2 (only v k)⟩)
    · have as : a ≠ s := fun k => sR (k ▸ ra)
      exact c a ra ((rob s as).mono fun v h => ⟨h.1,fun k => one ⟨v,k⟩⟩)
  have h1 := out_region (G:=G) (s:=π) aR
  have pa : 1 ≤ π a := by rw [hπ,if_pos rfl]; omega
  have none : sites G D0 = 0 := by omega
  by_cases rb : R b
  · exact c b rb (q.mono fun v h => ⟨h,no_site (G:=G) none v⟩)
  · by_cases ab : a = b
    · subst ab; rw [hπ,if_pos rfl] at h1; omega
    · classical
      have le := total_le_total (xs:=G.verts) (f:=fun v => (if v = a then 1 else 0) + if v = b then 1 else 0) (g:=fun v => if ¬ R v then π v else 0) fun v _ => by
        by_cases va : v = a
        · subst va; rw [if_pos aR,hπ]; exact Nat.le_refl _
        · by_cases vb : v = b
          · subst vb; rw [if_pos rb,hπ]; exact Nat.le_refl _
          · rw [if_neg va,if_neg vb]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at le
      have : total G.verts (fun v => if ¬ R v then π v else 0) + sites G D0 < 2 := cost
      omega

/-- Two solid units next to `f` pay one root-layer pebble at the door. -/
theorem two_solid (bad : Lo G r A D) {s t f w : V} (st : s ≠ t) (sf : G.adj s f) (tf : G.adj t f) (fr : f ≠ r) (fw : G.adj f w) (wr : G.adj w r)
    (as : 1 ≤ A s) (bs : 2 ≤ D s) (at' : 1 ≤ A t) (bt : 2 ≤ D t) (dw : 2 ≤ D w) (sw : s ≠ w) (tw : t ≠ w) : False := by
  have sf' : s ≠ f := adj_ne sf
  have tf' : t ≠ f := adj_ne tf
  have h1 := gatherU_up bad sf as bs
  have h2 := gatherU_up h1 tf (by rw [if_neg st.symm,if_neg tf']; exact at') (by rw [if_neg st.symm]; exact bt)
  refine chain_law h2 fr fw wr 0 0 1 1 (by omega) ?_ ?_ (by omega)
  · rw [if_neg tf'.symm,if_pos rfl,if_neg sf'.symm,if_pos rfl]; omega
  · rw [if_neg tw.symm,if_neg sw.symm]; omega

namespace Shared
variable {e f w u : V} {μ : V → Nat}

/-- **Two units spared together.** -/
theorem pair_miss (S : Shared G r A e f w u μ) (noe : ¬ Way G (Op r [e,f,w,u]) r e) (nof : ¬ Way G (Op r [e,f,w,u]) r f) {a b : V} {π : V → Nat}
    (hπ : ∀ v, π v = (if v = a then 1 else 0) + if v = b then 1 else 0) (ha : μ a ≠ 0) (hb : μ b ≠ 0)
    (h : Bq G r A e f w u 0 0 2 0 0 π (fun _ => False)) :
    (¬ Way G (Op r [e,f,w,u]) w a → ¬ Way G (Op r [e,f,w,u]) u b) ∧ (¬ Way G (Op r [e,f,w,u]) u a → ¬ Way G (Op r [e,f,w,u]) w b) := by
  have N := S.nm
  have oa := (S.away a ha).1; have ob := (S.away b hb).1
  have p0 : ∀ v, ¬ Op r [e,f,w,u] v → π v = 0 := fun v o => by rw [hπ,if_neg (fun k : v = a => o (k ▸ oa)),if_neg (fun k : v = b => o (k ▸ ob))]
  have pe := p0 e Nm.oe; have pf := p0 f Nm.of'; have pw := p0 w Nm.ow; have pz := p0 u Nm.oz; have pr := p0 r Nm.or'
  refine ⟨fun na q => ?_,fun na => ?_⟩
  · -- both go to `u`, and `u` pays at the root
    have g := fun {d} (ad : a ≠ d) => (S.gate noe nof ha ad).resolve_left fun k => na (k.mono fun _ h => h.1)
    have ur : Way G (Op r [e,f,w,u]) r u := (g oa.1).2.mono fun _ h => h.1
    have low : ∀ {x} {Y : V → Prop}, (∀ v, Y v → Op r [e,f,w,u] v) → ¬ Way G (Op r [e,f,w,u]) r x → Way G Y u x → Way G (fun v => Y v ∧ ¬ Way G (Op r [e,f,w,u]) r v) u x :=
      fun hY nx k => k.keep2.mono fun v h => ⟨h.1,fun j => nx (way_join (h.2.rev.mono hY) (hY v h.1) j)⟩
    have cut : Shut G (fun v => Op r [e,f,w,u] v ∧ ¬ Way G (Op r [e,f,w,u]) r v) π u 2 := by
      rcases St.ship h (c':=ct e f w u 0 0 2 2 0) (fun v => Op r [e,f,w,u] v ∧ ¬ Way G (Op r [e,f,w,u]) r v) π (fun _ => 0) u 2 Nm.or' Nm.oz pr pz
        (fun v o => ⟨o.1,id⟩) (fun v _ => by omega) (by names N) with h1 | h1
      · have := (((show Bq G r A e f w u 0 0 2 2 0 _ _ from h1).go N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) ur.keep
          (fun v o => ⟨o.1,fun k => k.elim id fun k => k.2 o.2⟩) Nm.or' N.zr N.zr (fun v o => by rw [if_neg (fun k => Nm.oz (k ▸ o))]; omega) (by names N)).hop_wr N S.wr 1 (by omega)).root N
        omega
      · exact h1
    exact other_misses cut hπ (fun d ad => (low (fun _ h => h.1) (S.lane ha) (g ad).1).mono fun v h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) (low (fun _ h => h) (S.lane hb) q)
  · -- both go to `w`
    have cut : Shut G (Op r [e,f,w,u]) π w 2 := by
      rcases St.ship h (c':=ct e f w u 0 0 4 0 0) (Op r [e,f,w,u]) π (fun _ => 0) w 2 Nm.or' Nm.ow pr pw
        (fun v o => ⟨o,id⟩) (fun v _ => by omega) (by names N) with h1 | h1
      · have := ((show Bq G r A e f w u 0 0 4 0 0 _ _ from h1).hop_wr N S.wr 2 (by omega)).root N
        omega
      · exact h1
    exact other_misses cut hπ fun d ad => (S.gate noe nof ha ad).resolve_right fun k => na (k.1.mono fun _ h => h.1)

/-- The solid part of a site. -/
def Part (G : Graph V) (r : V) (A : Board V) (l : List V) (s v : V) : Prop := v = s ∨ ((Op r l v ∧ 1 ≤ A v) ∧ Way G (fun v => Op r l v ∧ 1 ≤ A v) v s)

/-- **A solid unit leaves its solid part through a hole.** -/
theorem exit_hole (S : Shared G r A e f w u μ) {s : V} {X : V → Prop} (hs : μ s ≠ 0) (as : 1 ≤ A s) (hX : ∀ v, X v → Op r [e,f,w,u] v) (q : Way G X w s) :
    ∃ y p, Part G r A [e,f,w,u] s y ∧ G.adj y p ∧ X p ∧ A p = 0 ∧ Way G (fun v => X v ∧ ¬ Part G r A [e,f,w,u] s v) w p := by
  have os := S.away s hs
  obtain ⟨y,ky,k⟩ : ∃ y, Part G r A [e,f,w,u] s y ∧ Way G (fun v => X v ∧ ¬ Part G r A [e,f,w,u] s v) y w := by
    rcases q.rev.meet (P:=Part G r A [e,f,w,u] s) with k | ⟨y,ky,k⟩
    · exact ⟨s,.inl rfl,k⟩
    · exact ⟨y,ky,k⟩
  rcases last_site k with wy | ⟨p,xp,py,k'⟩
  · exfalso
    rcases ky with ky | ky
    · exact os.2.1 (ky ▸ G.symm wy)
    · exact S.solid_door hs ky.1.1 (G.symm wy) ky.1.2 (ky.2.mono fun _ h => h.1)
  · refine ⟨y,p,ky,G.symm py,xp.1,Nat.eq_zero_of_not_pos fun ap => xp.2 (.inr ⟨⟨hX p xp.1,ap⟩,?_⟩),k'.rev⟩
    rcases ky with ky | ky
    · exact .edge (G.symm (ky ▸ py))
    · exact ky.2.snoc ky.1 (G.symm py)
end Shared

/-- One shared door, four units next to `e` and two next to `f`. -/
structure DoorFour (G : Graph V) (r : V) (A : Board V) (e f w u : V) (τ σ : V → Nat) : Prop where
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
  tt : total G.verts τ = 4
  ts : total G.verts σ = 2
  spread : ∀ x, ∃ v, τ v + σ v ≠ 0 ∧ v ≠ x

namespace DoorFour
variable {e f w u : V} {τ σ : V → Nat}

theorem ote (S : DoorFour G r A e f w u τ σ) (v : V) (h : τ v ≠ 0) : Op r [e,f,w,u] v ∧ G.adj v e := ⟨(S.away v (by omega)).1,S.te v h⟩
theorem osf (S : DoorFour G r A e f w u τ σ) (v : V) (h : σ v ≠ 0) : Op r [e,f,w,u] v ∧ G.adj v f := ⟨(S.away v (by omega)).1,S.sf v h⟩

theorem pay (S : DoorFour G r A e f w u τ σ) : Bq G r A e f w u 0 0 2 0 0 σ (fun _ => False) :=
  (S.bad.at_e S.nm τ σ S.ote S.tt fun v _ => Nat.le_refl _).hop_ew S.nm S.ew 2 (by omega)

theorem pay2 (S : DoorFour G r A e f w u τ σ) {π ρ : V → Nat} (h : ∀ v, τ v = π v + ρ v) (t : total G.verts ρ = 2) : Bq G r A e f w u 0 0 2 0 0 π (fun _ => False) := by
  have h1 := (S.bad.at_e S.nm ρ (fun v => π v + σ v) (fun v q => S.ote v (by have := h v; omega)) t fun v _ => by have := h v; omega).hop_ew S.nm S.ew 1 (by omega)
  exact (h1.at_f S.nm σ π S.osf S.ts fun v _ => by omega).hop_fw S.nm S.fw 1 (by omega)

/-- Pick three of the four units one by one. -/
theorem three (S : DoorFour G r A e f w u τ σ) {t : V} (ht : τ t ≠ 0) : ∃ (a b : V) (ρ : V → Nat), τ a ≠ 0 ∧ τ b ≠ 0 ∧ total G.verts ρ = 1 ∧
    ∀ v, τ v = (if v = t then 1 else 0) + ((if v = a then 1 else 0) + ((if v = b then 1 else 0) + ρ v)) := by
  obtain ⟨ρ1,t1,e1⟩ := take_unit (G:=G) ht S.tt
  obtain ⟨a,ha⟩ := some_unit (G:=G) (τ:=ρ1) (by omega)
  obtain ⟨ρ2,t2,e2⟩ := take_unit (G:=G) ha t1
  obtain ⟨b,hb⟩ := some_unit (G:=G) (τ:=ρ2) (by omega)
  obtain ⟨ρ3,t3,e3⟩ := take_unit (G:=G) hb t2
  exact ⟨a,b,ρ3,by have := e1 a; omega,by have := e1 b; have := e2 b; omega,t3,fun v => by have := e1 v; have := e2 v; have := e3 v; omega⟩

theorem shared (S : DoorFour G r A e f w u τ σ) : Shared G r A e f w u (fun v => τ v + σ v) := by
  refine ⟨S.nm,S.up,S.ew,S.fw,S.wr,S.away,S.ar,S.aw,S.zero,fun x hx => ?_⟩
  by_cases sx : σ x = 0
  · obtain ⟨a,b,ρ,_,_,tρ,sum⟩ := S.three (t:=x) (by omega)
    refine ⟨fun v => (if v = x then 1 else 0) + if v = a then 1 else 0,by simp,S.pay2 (ρ:=fun v => (if v = b then 1 else 0) + ρ v) (fun v => by have := sum v; omega) ?_⟩
    rw [total_add,total_ite_eq G.nodup (G.complete b),tρ]
  · exact ⟨σ,by omega,S.pay⟩

theorem noe (S : DoorFour G r A e f w u τ σ) : ¬ Way G (Op r [e,f,w,u]) r e := fun q => by
  have N := S.nm
  have h1 := (S.bad.at_e N τ σ S.ote S.tt fun v _ => Nat.le_refl _).at_f N σ (fun _ => 0) S.osf S.ts fun v _ => Nat.le_refl _
  have h2 := h1.go N (a':=2) (b':=2) (c':=0) (d':=0) (k':=1) (ρ:=fun _ => 0) q (fun v o => ⟨o,id⟩) Nm.or' N.er N.er (fun v o => by
    rw [if_neg (fun k => Nm.oe (k ▸ o))]; omega) (by names N)
  have := (((h2.hop_ew N S.ew 1 (by omega)).hop_fw N S.fw 1 (by omega)).hop_wr N S.wr 1 (by omega)).root N
  omega

theorem nof (S : DoorFour G r A e f w u τ σ) : ¬ Way G (Op r [e,f,w,u]) r f := fun q => by
  have N := S.nm
  have h1 := S.pay.at_f N σ (fun _ => 0) S.osf S.ts fun v _ => Nat.le_refl _
  have h2 := h1.go N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) q (fun v o => ⟨o,id⟩) Nm.or' N.fr N.fr (fun v o => by
    rw [if_neg (fun k => Nm.of' (k ▸ o))]; omega) (by names N)
  have := (h2.hop_wr N S.wr 1 (by omega)).root N
  omega

theorem ae (S : DoorFour G r A e f w u τ σ) : A e = 0 := Nat.eq_zero_of_not_pos fun a => by
  have N := S.nm
  have h := ((S.bad.at_e N τ σ S.ote S.tt fun v _ => Nat.le_refl _).at_f N σ (fun _ => 0) S.osf S.ts fun v _ => Nat.le_refl _).hop_fw N S.fw 1 (by omega)
  refine chain_law h N.er S.ew S.wr 1 1 1 1 ?_ (by omega) ?_ (by omega)
  · rw [St.off Nm.oe,S.shared.cte]; omega
  · rw [St.off Nm.ow,S.shared.ctw]; omega

theorem af (S : DoorFour G r A e f w u τ σ) : A f = 0 := Nat.eq_zero_of_not_pos fun a => by
  have N := S.nm
  have h := S.pay.at_f N σ (fun _ => 0) S.osf S.ts fun v _ => Nat.le_refl _
  refine chain_law h N.fr S.fw S.wr 0 1 1 1 ?_ (by omega) ?_ (by omega)
  · rw [St.off Nm.of',S.shared.ctf]; omega
  · rw [St.off Nm.ow,S.shared.ctw]; omega

/-- A unit reaches `w` or `u`. -/
theorem either (S : DoorFour G r A e f w u τ σ) {x : V} (hx : τ x + σ x ≠ 0) : Way G (Op r [e,f,w,u]) w x ∨ Way G (Op r [e,f,w,u]) u x :=
  (S.shared.gate S.noe S.nof hx (S.away x hx).1.1).imp (fun k => k.mono fun _ h => h.1) fun k => k.1.mono fun _ h => h.1

/-- **Every unit next to `e` reaches the door.** -/
theorem reach (S : DoorFour G r A e f w u τ σ) {t : V} (ht : τ t ≠ 0) : Way G (Op r [e,f,w,u]) w t := Classical.byContradiction fun no => by
  obtain ⟨a,b,ρ,ha,hb,tρ,sum⟩ := S.three ht
  have one : ∀ c : V, total G.verts (fun v => (if v = c then 1 else 0) + ρ v) = 2 := fun c => by rw [total_add,total_ite_eq G.nodup (G.complete c),tρ]
  have p1 := S.shared.pair_miss S.noe S.nof (a:=t) (b:=a) (fun _ => rfl) (by omega) (by omega) (S.pay2 (fun v => by have := sum v; omega) (one b))
  have p2 := S.shared.pair_miss S.noe S.nof (a:=t) (b:=b) (fun _ => rfl) (by omega) (by omega) (S.pay2 (fun v => by have := sum v; omega) (one a))
  have p3 := S.shared.pair_miss S.noe S.nof (a:=a) (b:=b) (fun _ => rfl) (by omega) (by omega) (S.pay2 (fun v => by have := sum v; omega) (one t))
  exact (S.either (x:=b) (by omega)).elim (p3.2 (p1.1 no)) (p2.1 no)

/-- Every unit next to `e` sits on a hole. -/
theorem holes (S : DoorFour G r A e f w u τ σ) {t : V} (ht : τ t ≠ 0) : A t = 0 := Nat.eq_zero_of_not_pos fun a => by
  have N := S.nm
  obtain ⟨p,q,ρ,hp,hq,tρ,sum⟩ := S.three ht
  have h1 := (S.bad.at_e N (fun v => (if v = q then 1 else 0) + ρ v) (fun v => (if v = t then 1 else 0) + (if v = p then 1 else 0) + σ v) (fun v k => S.ote v (by have := sum v; omega))
    (by rw [total_add,total_ite_eq G.nodup (G.complete q),tρ]) fun v _ => by have := sum v; omega)
  have h2 := (h1.at_f N σ (fun v => (if v = t then 1 else 0) + (if v = p then 1 else 0)) S.osf S.ts fun v _ => by omega).hop_fw N S.fw 1 (by omega)
  have h3 := h2.goO N (a':=2) (b':=0) (c':=2) (d':=0) (k':=0) (ρ:=fun v => if v = t then 1 else 0) (S.reach hp) (fun v o => ⟨o,id⟩) Nm.ow (S.ote p hp).1 (fun v _ => by omega) (by names N)
  have ot := S.ote t ht
  have nt := Nm.iff.1 ot.1
  refine root_fork h3 S.wr (v:=e) (x:=t) (.inr S.ew) N.er nt.1 nt.2.1 nt.2.2.2.1 a ?_ ?_ (fun _ => ?_) (S:=fun _ => False) (.edge ot.2) fun v k => k.elim
  · have := St.ge (c:=ct e f w u 2 0 2 0 0) (σ:=fun v => if v = t then 1 else 0) (U:=fun v => False ∨ Op r [e,f,w,u] v) ot.1
    simp only [if_true] at this; exact this
  · rw [St.off Nm.ow,S.shared.ctw]; omega
  · rw [St.off Nm.oe,S.shared.cte]; omega
end DoorFour
end Seven
#print axioms Seven.DoorFour.reach
#print axioms Seven.DoorFour.holes
