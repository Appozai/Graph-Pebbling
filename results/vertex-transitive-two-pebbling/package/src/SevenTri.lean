import SevenShip

/-! # The 3-3 split with two different doors: the setup and the sealed case
    `Tri`: three units `τ` next to `e`, three units `η` next to `f`, doors `w`, `w'`, every other site odd. Only the donor layer is used.
    `Tri.fill`: the three units of `e` pay for one pebble on `e` and one on `w`. `Tri.sealed_false`: `w`, `w'` cannot cut both centres off the root. -/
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

/-- One source holding two units, and the root. -/
theorem ship_one (bad : Lo G r A D) {Pass : V → Prop} {a : V} (nr : ¬ Pass r) (ar : a ≠ r) (ha : 4 ≤ D a) (pa : Pass a → 5 ≤ D a)
    (hp : ∀ v, Pass v → 1 ≤ D v) : ∃ d, a ≠ d ∧ ¬ Way G (fun v => Pass v ∧ v ≠ d) r a := by
  classical
  rcases ship bad (Pass:=Pass) (sup:=fun v => if v = a then 2 else 0) (s:=r) nr (if_neg ar.symm) nr (if_neg ar.symm)
    (fun v => by by_cases va : v = a <;> simp [va]; exact ha)
    (fun v p => by
      by_cases va : v = a
      · subst va; simp; exact pa p
      · simp [va]; exact hp v p) 2 with ⟨D',l,h,_⟩ | ⟨R,D0,_,hD,cut,cost⟩
  · have := l.low; omega
  · have ra : R a := Classical.byContradiction fun q => by
      have := le_total_of_mem (f:=fun v => if ¬ R v then (if v = a then 2 else 0) else 0) (G.complete a)
      rw [if_pos q,if_pos rfl] at this; omega
    by_cases e : ∃ d, D0 d
    · obtain ⟨d,hd⟩ := e
      have uniq : ∀ v, D0 v → v = d := fun v hv => Classical.byContradiction fun ne => by
        have := sites_drop (G:=G) hd
        have := sites_drop (G:=G) (p:=fun v => D0 v ∧ v ≠ d) ⟨hv,ne⟩
        omega
      exact ⟨d,fun q => (hD d hd).2 (q ▸ ra),fun w => cut a ra (w.mono fun v h => ⟨h.1,fun q => h.2 (uniq v q)⟩)⟩
    · exact ⟨r,ar,fun w => cut a ra (w.mono fun v h => ⟨h.1,fun q => e ⟨v,q⟩⟩)⟩

/-- The common gate, with the root allowed in the list. -/
theorem gate_any (up : HasRootedUpper G r 1 G.order) {l : List V} (len : l.length ≤ 5) {x : V} (xr : x ≠ r) (xl : x ∉ l) :
    Way G (Op r l) r x ∨ ∃ z ∈ l, z ≠ r ∧ Way G (Op r l) z x ∧ Way G (Op r l) r z := by
  have same : ∀ v, Op r (l.filter (fun v => decide (v ≠ r))) v → Op r l v := fun v h => ⟨h.1,fun q => h.2 (by simp [q,h.1])⟩
  rcases gate_list up (l:=l.filter (fun v => decide (v ≠ r))) (Nat.le_trans (List.length_filter_le _ _) len) (by simp) xr (fun q => xl (List.mem_filter.1 q).1)
    with w | ⟨z,zl,w,w'⟩
  · exact .inl (w.mono same)
  · have := List.mem_filter.1 zl
    exact .inr ⟨z,this.1,by simpa using this.2,w.mono same,w'.mono same⟩

/-- A walk keeps clear of sites that do not reach its end. -/
theorem way_off {S N : V → Prop} {a b : V} (w : Way G S b a) (no : ∀ c, N c → ¬ Way G S b c) : Way G (fun c => S c ∧ ¬ N c) b a :=
  w.keep.mono fun c h => ⟨h.1,fun n => no c n h.2⟩

/-- A walk from a region that is closed under open steps stays inside, and ends next to it. -/
theorem way_stay {S X : V → Prop} {a b : V} (w : Way G S b a) (cl : ∀ u v, X u → G.adj u v → S v → X v) (xa : X a) :
    Way G (fun c => S c ∧ X c) b a ∧ ∃ u, X u ∧ G.adj u b := by
  induction w with
  | edge h => exact ⟨.edge h,_,xa,h⟩
  | step h sc _ ih =>
    have xc := cl _ _ xa h sc
    exact ⟨.step h ⟨sc,xc⟩ (ih xc).1,(ih xc).2⟩

theorem total_less {τ : V → Nat} {t : V} (h : τ t ≠ 0) : total G.verts (fun v => τ v - if v = t then 1 else 0) + 1 = total G.verts τ := by
  have h1 := total_ite_eq G.nodup (G.complete t) 1
  have h2 := total_add G.verts (fun v => τ v - if v = t then 1 else 0) (fun v => if v = t then 1 else 0)
  have h3 : total G.verts (fun v => (τ v - if v = t then 1 else 0) + if v = t then 1 else 0) = total G.verts τ := total_congr fun v _ => by
    by_cases vt : v = t
    · subst vt; simp only [if_true]; omega
    · simp only [if_neg vt]; omega
  omega

/-- The 3-3 split. -/
structure Tri (G : Graph V) (r : V) (A B : Board V) (e f w w' : V) (τ η : V → Nat) : Prop where
  two : IsKConnected G 2
  up : HasRootedUpper G r 1 G.order
  bad : Lo G r A B
  er : e ≠ r
  fr : f ≠ r
  wr : w ≠ r
  wr' : w' ≠ r
  ef : e ≠ f
  ew : e ≠ w
  ew' : e ≠ w'
  fw : f ≠ w
  fw' : f ≠ w'
  ww : w ≠ w'
  aw : G.adj e w
  wa : G.adj w r
  aw' : G.adj f w'
  wa' : G.adj w' r
  odd : ∀ v, Op r [e,f,w,w'] v → B v % 2 = 1
  units : ∀ v, 2 * τ v + 2 * η v ≤ B v
  te : ∀ v, τ v ≠ 0 → G.adj v e ∧ Op r [e,f,w,w'] v
  yf : ∀ v, η v ≠ 0 → G.adj v f ∧ Op r [e,f,w,w'] v
  tt : total G.verts τ = 3
  ty : total G.verts η = 3
  priv : ∀ v, τ v = 0 ∨ η v = 0

namespace Tri
variable {e f w w' : V} {τ η : V → Nat}

theorem swap (S : Tri G r A B e f w w' τ η) : Tri G r A B f e w' w η τ where
  two := S.two
  up := S.up
  bad := S.bad
  er := S.fr
  fr := S.er
  wr := S.wr'
  wr' := S.wr
  ef := S.ef.symm
  ew := S.fw'
  ew' := S.fw
  fw := S.ew'
  fw' := S.ew
  ww := S.ww.symm
  aw := S.aw'
  wa := S.wa'
  aw' := S.aw
  wa' := S.wa
  odd v h := S.odd v ⟨h.1,fun q => h.2 (by simp at q ⊢; grind)⟩
  units v := by have := S.units v; omega
  te v h := ⟨(S.yf v h).1,(S.yf v h).2.1,fun q => (S.yf v h).2.2 (by simp at q ⊢; grind)⟩
  yf v h := ⟨(S.te v h).1,(S.te v h).2.1,fun q => (S.te v h).2.2 (by simp at q ⊢; grind)⟩
  tt := S.ty
  ty := S.tt
  priv v := (S.priv v).symm

theorem t0 (S : Tri G r A B e f w w' τ η) {v : V} (h : ¬ Op r [e,f,w,w'] v) : τ v = 0 := Classical.byContradiction fun q => h (S.te v q).2
theorem y0 (S : Tri G r A B e f w w' τ η) {v : V} (h : ¬ Op r [e,f,w,w'] v) : η v = 0 := Classical.byContradiction fun q => h (S.yf v q).2
theorem one (S : Tri G r A B e f w w' τ η) {v : V} (h : Op r [e,f,w,w'] v) : 2 * τ v + 2 * η v + 1 ≤ B v := by
  have := S.units v; have := S.odd v h; omega
theorem ne_t (S : Tri G r A B e f w w' τ η) {v : V} (h : τ v ≠ 0) : v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ w ∧ v ≠ w' := by
  have := (S.te v h).2; unfold Op at this; simp at this; exact this
theorem ne_y (S : Tri G r A B e f w w' τ η) {v : V} (h : η v ≠ 0) : v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ w ∧ v ≠ w' := by
  have := (S.yf v h).2; unfold Op at this; simp at this; exact this
theorem some_t (S : Tri G r A B e f w w' τ η) : ∃ t, τ t ≠ 0 := Classical.byContradiction fun no => by
  have := S.tt; have : total G.verts τ = 0 := total_zero_of_all_zero fun v _ => Classical.byContradiction fun q => no ⟨v,q⟩
  omega

/-- Two of the units (all but one at `t`) fill the door. -/
theorem half (S : Tri G r A B e f w w' τ η) (h : Lo G r A D) (le : ∀ v, 2 * τ v ≤ D v) {t : V} (tt : τ t ≠ 0) :
    ∃ D', Lo G r A D' ∧ D w + 1 ≤ D' w ∧ D t + 2 ≤ D' t + 2 * τ t ∧ ∀ v, v ≠ w → D v ≤ D' v + 2 * (τ v - if v = t then 1 else 0) := by
  have l1 := gatherU h (e:=e) (W:=fun v => τ v - if v = t then 1 else 0) (k:=2) (fun v => by have := le v; omega) (fun v q => (S.te v (by omega)).1)
    (by have := S.t0 (v:=r) (fun q => q.1 rfl); omega) (by have := total_less (G:=G) tt; have := S.tt; omega)
  have l2 := hopOn (G:=G) (r:=r) (A:=A) l1 S.aw S.er 1 (by simp)
  have nt := S.ne_t tt
  refine ⟨_,l2,?_,?_,fun v vw => ?_⟩
  · simp [S.ew.symm]; have := S.t0 (v:=w) (by unfold Op; simp); omega
  · simp [nt.2.1,nt.2.2.2.1]; have := le t; omega
  · by_cases ve : v = e
    · subst ve; simp [S.ew]
    · simp only [vw,ve,if_false]; have := le v; omega

/-- All three units fill the centre and the door. -/
theorem fill (S : Tri G r A B e f w w' τ η) : ∃ D, Lo G r A D ∧ 1 ≤ D e ∧ 1 ≤ D w ∧ ∀ v, B v ≤ D v + 2 * τ v := by
  have l1 := gatherU S.bad (e:=e) (W:=τ) (k:=3) (fun v => by have := S.units v; omega) (fun v q => (S.te v q).1)
    (S.t0 (v:=r) (fun q => q.1 rfl)) S.tt
  have l2 := hopOn (G:=G) (r:=r) (A:=A) l1 S.aw S.er 1 (by simp)
  refine ⟨_,l2,?_,?_,fun v => ?_⟩
  · simp [S.ew]
  · simp
  · by_cases vw : v = w
    · subst vw; simp [S.ew.symm]; omega
    · by_cases ve : v = e
      · subst ve; simp [S.ew]; omega
      · simp [vw,ve]; omega
end Tri
end Seven
