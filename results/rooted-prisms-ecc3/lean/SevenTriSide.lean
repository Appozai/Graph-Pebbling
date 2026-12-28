import SevenTriSeal

/-! # The 3-3 split: one side
    `cut_side`: with the other three units spent, either `e`, `w` cut all units of `e` off the root, or some `z` and `w` cut `e` and all its units off, except `z` itself.
    `Brings`: what the units of one side can deliver using only a region `X`. `OutOne`: one pebble to the root. `OutTwo`: two to a gate `z` with free ways to the root.
    `side_far`, `side_cut`: every side has one of the two. -/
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


/-- The region of `a` among the open sites. -/
def Rg (G : Graph V) (r : V) (l : List V) (a v : V) : Prop := v = a ∨ (Op r l v ∧ Way G (Op r l) v a)

theorem Rg.next {l : List V} {a u v : V} (h : Rg G r l a u) (uv : G.adj u v) : Rg G r l a v ∨ v = r ∨ v ∈ l := by
  by_cases vr : v = r
  · exact .inr (.inl vr)
  · by_cases vl : v ∈ l
    · exact .inr (.inr vl)
    · refine .inl (.inr ⟨⟨vr,vl⟩,?_⟩)
      rcases h with h | ⟨o,w⟩
      · exact .edge (h ▸ uv)
      · exact w.snoc o uv

theorem Rg.trap {l : List V} {a v : V} (h : Rg G r l a v) (no : ¬ Way G (Op r l) r a) : ¬ Way G (Op r l) r v := fun q => by
  rcases h with h | ⟨o,w⟩
  · exact no (h ▸ q)
  · exact no (way_join w o q)

theorem Rg.far {l : List V} {a v : V} (h : Rg G r l a v) (no : ¬ Way G (Op r l) r a) : ¬ G.adj v r := fun q => h.trap no (.edge q)

/-- The units `τ` can bring `k` pebbles to `s`, spending one pebble at most on each site of `X`. -/
def Brings (G : Graph V) (r : V) (A : Board V) (τ : V → Nat) (X : V → Prop) (s : V) (k : Nat) : Prop :=
  ∀ D, Lo G r A D → (∀ v, 2 * τ v ≤ D v) → (∀ v, X v → 2 * τ v + 1 ≤ D v) →
    ∃ D', Lo G r A D' ∧ D s + k ≤ D' s + 2 * τ s ∧ (∀ v, v ≠ s → ¬ X v → D v ≤ D' v + 2 * τ v) ∧ ∀ v, v ≠ s → D v ≤ D' v + 2 * τ v + 1

/-- Two pebbles at a door pay one at the root. -/
theorem Brings.door {τ : V → Nat} {X : V → Prop} {s : V} (h : Brings G r A τ X s 2) (sr : G.adj s r) (xs : ¬ X s) (ts : τ s = 0) (xr : ¬ X r) (tr : τ r = 0) :
    Brings G r A τ X r 1 := fun D l h1 h2 => by
  obtain ⟨D',l',a,b,c⟩ := h D l h1 h2
  have ne : s ≠ r := adj_ne sr
  refine ⟨_,hopOn l' sr ne 1 (by omega),?_,fun v vr xv => ?_,fun v vr => ?_⟩
  · simp; have := b r ne.symm xr; omega
  · by_cases vs : v = s
    · subst vs; simp [vr]; omega
    · simp [vr,vs]; exact b v vs xv
  · by_cases vs : v = s
    · subst vs; simp [vr]; omega
    · simp [vr,vs]; exact c v vs

namespace Tri
variable {e f w w' : V} {τ η : V → Nat}

/-- One side can pay a pebble at the root by itself. -/
structure OutOne (G : Graph V) (r : V) (A : Board V) (e f w w' : V) (τ : V → Nat) (X : V → Prop) (h : V) : Prop where
  sub : ∀ v, X v → Op r [e,f,w,w'] v
  pay : Brings G r A τ X r 1
  trap : ∀ v, (X v ∨ v = e) → Op r [w,h] v → ¬ Way G (Op r [w,h]) r v

/-- One side can bring two pebbles to its gate `z`, and `z` has free ways to the root. -/
structure OutTwo (G : Graph V) (r : V) (A : Board V) (e f w w' : V) (τ : V → Nat) (X : V → Prop) (z : V) : Prop where
  sub : ∀ v, X v → Op r [e,f,w,w'] v
  nz : ¬ X z
  zr : z ≠ r
  ze : z ≠ e
  zw : z ≠ w
  zw' : z ≠ w'
  pay : Brings G r A τ X z 2
  lane : ∀ h, Way G (Op r [e,z,w,w',h]) r z
  trap : ∀ v, (X v ∨ v = e) → Op r [w,z] v → ¬ Way G (Op r [w,z]) r v

/-- **The cut of one side.** -/
theorem cut_side (S : Tri G r A B e f w w' τ η) : (∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,w]) r t) ∨
    ∃ z, z ≠ r ∧ z ≠ e ∧ z ≠ w ∧ ¬ Way G (Op r [w,z]) r e ∧ (∀ t, τ t ≠ 0 → t ≠ z → ¬ Way G (Op r [w,z]) r t) ∧ ∃ t, τ t ≠ 0 ∧ t ≠ z := by
  by_cases none : ∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,w]) r t
  · exact .inl none
  · right
    obtain ⟨t3,h3,w3⟩ : ∃ t, τ t ≠ 0 ∧ Way G (Op r [e,w]) r t := Classical.byContradiction fun no => none fun t a b => no ⟨t,a,b⟩
    obtain ⟨D1,l1,df,dw',k1⟩ := S.swap.fill
    have n3 := S.ne_t h3
    have ot : ∀ {t}, τ t ≠ 0 → Op r [e,w] t := fun {t} h => ⟨(S.ne_t h).1,by have := S.ne_t h; simp [this]⟩
    have k1' : ∀ v, 2 * τ v ≤ D1 v := fun v => by have := k1 v; have := S.units v; omega
    have pos1 : ∀ v, Op r [e,w] v → 2 * τ v + 1 ≤ D1 v := fun v h => by
      by_cases vf : v = f
      · subst vf; have := S.t0 (v:=v) (by unfold Op; simp); omega
      · by_cases vw' : v = w'
        · subst vw'; have := S.t0 (v:=v) (by unfold Op; simp); omega
        · have := S.one (v:=v) ⟨h.1,by have := h.2; simp at this ⊢; exact ⟨this.1,vf,this.2,vw'⟩⟩; have := k1 v; omega
    -- `e` and one unit
    obtain ⟨D2,l2,_,k2t,k2⟩ : ∃ D2, Lo G r A D2 ∧ 2 ≤ D2 e ∧ D1 t3 + 2 ≤ D2 t3 + 2 * τ t3 ∧ ∀ v, v ≠ e → D1 v ≤ D2 v + 2 * (τ v - if v = t3 then 1 else 0) := by
      refine ⟨_,gatherU l1 (e:=e) (W:=fun v => τ v - if v = t3 then 1 else 0) (k:=2) (fun v => by have := k1' v; omega) (fun v q => (S.te v (by omega)).1)
        (by have := S.t0 (v:=r) (fun q => q.1 rfl); omega) (by have := total_less (G:=G) h3; have := S.tt; omega),by simp,?_,fun v ve => ?_⟩
      · simp [n3.2.1]; have := k1' t3; omega
      · simp only [ve,if_false]; have := k1' v; omega
    obtain ⟨d,ce,ct⟩ := ship_two l2 (Pass:=Op r [e,w]) (a:=e) (b:=t3) n3.2.1.symm (fun q => q.1 rfl) S.er n3.1 (by assumption) (by have := pos1 t3 (ot h3); omega)
      (fun q => absurd q.2 (by simp)) (fun _ => by have := pos1 t3 (ot h3); omega) (fun v h => by have := pos1 v h; have := k2 v (fun q => h.2 (by simp [q])); omega)
    have we : Way G (Op r [e,w]) r e := .step (G.symm (S.te t3 h3).1) (ot h3) w3
    have bar : ∀ {x}, Way G (Op r [e,w]) r x → ¬ Way G (fun v => Op r [e,w] v ∧ v ≠ d) r x → d ≠ r ∧ d ≠ e ∧ d ≠ w := fun {x} q no =>
      ⟨fun h => no (q.mono fun v k => ⟨k,fun j => k.1 (j.trans h)⟩),fun h => no (q.mono fun v k => ⟨k,fun j => k.2 (by simp [j,h])⟩),
        fun h => no (q.mono fun v k => ⟨k,fun j => k.2 (by simp [j,h])⟩)⟩
    have de : e ≠ d := fun q => (bar w3 (ct.resolve_left fun h => n3.2.1 (h.trans q.symm))).2.1 q.symm
    have ce' := ce.resolve_left de
    have nd := bar we ce'
    -- from a cut `z` of `e` to the statement
    have done : ∀ z, z ≠ r → z ≠ e → z ≠ w → ¬ Way G (fun v => Op r [e,w] v ∧ v ≠ z) r e → (∃ t, τ t ≠ 0 ∧ t ≠ z) →
        ∃ z, z ≠ r ∧ z ≠ e ∧ z ≠ w ∧ ¬ Way G (Op r [w,z]) r e ∧ (∀ t, τ t ≠ 0 → t ≠ z → ¬ Way G (Op r [w,z]) r t) ∧ ∃ t, τ t ≠ 0 ∧ t ≠ z := fun z zr ze zw no ex => by
      have ne : ¬ Way G (Op r [w,z]) r e := fun q => by
        exact no (q.simple.mono fun v h => ⟨⟨h.1.1,by have := h.1.2; have := h.2; simp at *; grind⟩,fun k => h.1.2 (by simp [k])⟩)
      exact ⟨z,zr,ze,zw,ne,fun t ht tz q => ne (.step (G.symm (S.te t ht).1) ⟨(S.ne_t ht).1,by have := S.ne_t ht; simp [this,tz]⟩ q),ex⟩
    by_cases td : t3 = d
    · by_cases other : ∃ t, τ t ≠ 0 ∧ t ≠ d
      · exact done d nd.1 nd.2.1 nd.2.2 ce' other
      · -- all three units on one site: cut it once more
        have all : τ t3 = 3 := by
          have h := total_ite_eq G.nodup (G.complete t3) (τ t3)
          have : total G.verts τ = total G.verts (fun v => if v = t3 then τ t3 else 0) := total_congr fun v _ => by
            by_cases vt : v = t3
            · rw [if_pos vt,vt]
            · rw [if_neg vt]; exact Classical.byContradiction fun q => other ⟨v,q,fun k => vt (k.trans td.symm)⟩
          have := S.tt; omega
        have p3 := pos1 t3 (ot h3)
        obtain ⟨d',nd',c'⟩ := ship_one l1 (Pass:=Op r [e,w]) (a:=t3) (fun q => q.1 rfl) n3.1 (by omega) (fun _ => by omega) (fun v h => by have := pos1 v h; omega)
        have b' : d' ≠ r ∧ d' ≠ e ∧ d' ≠ w :=
          ⟨fun h => c' (w3.mono fun v k => ⟨k,fun j => k.1 (j.trans h)⟩),fun h => c' (w3.mono fun v k => ⟨k,fun j => k.2 (by simp [j,h])⟩),
            fun h => c' (w3.mono fun v k => ⟨k,fun j => k.2 (by simp [j,h])⟩)⟩
        suffices cut' : ¬ Way G (fun v => Op r [e,w] v ∧ v ≠ d') r e from done d' b'.1 b'.2.1 b'.2.2 cut' ⟨t3,h3,nd'⟩
        intro q
        rcases way_split t3 q.rev with q | q
        · have q1 : Way G (fun v => Op r [e,w] v ∧ v ≠ d) r e := q.rev.mono fun v h => ⟨h.1.1,fun k => h.2 (k.trans td.symm)⟩
          exact ce' q1
        · have q1 : Way G (fun v => Op r [e,w] v ∧ v ≠ d') r t3 := q.rev.mono fun v h => h.1
          exact c' q1
    · exact done d nd.1 nd.2.1 nd.2.2 ce' ⟨t3,h3,td⟩

/-- A unit of `e` with a way to `w` inside `X` pays. -/
theorem brings_door (S : Tri G r A B e f w w' τ η) {X : V → Prop} (sub : ∀ v, X v → Op r [e,f,w,w'] v) {t : V} (ht : τ t ≠ 0) (way : Way G X w t) :
    Brings G r A τ X r 1 := by
  classical
  refine Brings.door (s:=w) (fun D l h1 h2 => ?_) S.wa (fun q => (sub w q).2 (by simp)) (S.t0 (by unfold Op; simp)) (fun q => (sub r q).1 rfl) (S.t0 fun q => q.1 rfl)
  obtain ⟨D1,l1,a,b,c⟩ := S.half l h1 ht
  have nt := S.ne_t ht
  rcases ship l1 (Pass:=X) (sup:=fun v => if v = t then 1 else 0) (s:=w) (fun q => (sub r q).1 rfl) (if_neg nt.1.symm) (fun q => (sub w q).2 (by simp)) (if_neg nt.2.2.2.1.symm)
    (fun v => by
      by_cases vt : v = t
      · subst vt; simp; have := h1 v; omega
      · simp [vt])
    (fun v xv => by
      have vw : v ≠ w := fun q => (sub v xv).2 (by simp [q])
      have := h2 v xv; have := c v vw
      by_cases vt : v = t
      · subst vt; simp at *; omega
      · simp [vt] at *; omega) 1 with ⟨D',l',x,y,z⟩ | ⟨R,D0,_,hD,cut,cost⟩
  · refine ⟨D',l',by omega,fun v vw xv => ?_,fun v vw => ?_⟩
    · have := y v vw xv; have := c v vw
      by_cases vt : v = t
      · subst vt; simp at *; omega
      · simp [vt] at *; omega
    · have := z v vw; have := c v vw
      by_cases vt : v = t
      · subst vt; simp at *; omega
      · simp [vt] at *; omega
  · exfalso
    by_cases rt : R t
    · exact cut t rt (way.mono fun v h => ⟨h,fun q => by have := sites_drop (G:=G) q; omega⟩)
    · have := le_total_of_mem (f:=fun v => if ¬ R v then (if v = t then 1 else 0) else 0) (G.complete t)
      rw [if_pos rt,if_pos rfl] at this; omega

/-- Two units reach `z` inside `X` unless one site cuts a unit off. -/
theorem brings_two (S : Tri G r A B e f w w' τ η) {X : V → Prop} (sub : ∀ v, X v → Op r [e,f,w,w'] v) {z : V} (nz : ¬ X z)
    (way : τ z = 0 → ∀ x d, τ x ≠ 0 → x ≠ d → Way G (fun v => X v ∧ v ≠ d) z x) : Brings G r A τ X z 2 := fun D l h1 h2 => by
  classical
  by_cases tz : τ z = 0
  · rcases ship l (Pass:=X) (sup:=τ) (s:=z) (fun q => (sub r q).1 rfl) (S.t0 fun q => q.1 rfl) nz tz h1 h2 2 with ⟨D',l',x,y,k⟩ | ⟨R,D0,_,hD,cut,cost⟩
    · exact ⟨D',l',by omega,y,k⟩
    · exfalso
      obtain ⟨y,ry,hy⟩ : ∃ y, R y ∧ τ y ≠ 0 := Classical.byContradiction fun no => by
        have : total G.verts τ ≤ total G.verts (fun v => if ¬ R v then τ v else 0) := total_le_total fun v _ => by
          by_cases rv : R v
          · have : τ v = 0 := Classical.byContradiction fun q => no ⟨v,rv,q⟩
            omega
          · rw [if_pos rv]; exact Nat.le_refl _
        have := S.tt; omega
      by_cases ex : ∃ d, D0 d
      · obtain ⟨d,hd⟩ := ex
        refine cut y ry ((way tz y d hy fun q => (hD d hd).2 (q ▸ ry)).mono fun v h => ⟨h.1,fun q => ?_⟩)
        have := sites_drop (G:=G) hd
        have := sites_drop (G:=G) (p:=fun v => D0 v ∧ v ≠ d) ⟨q,h.2⟩
        omega
      · exact cut y ry ((way tz y r hy (S.ne_t hy).1).mono fun v h => ⟨h.1,fun q => ex ⟨v,q⟩⟩)
  · exact ⟨D,l,by omega,fun v _ _ => by omega,fun v _ => by omega⟩

/-- First kind of side: `e`, `w` cut all its units off. -/
theorem side_far (S : Tri G r A B e f w w' τ η) (far : ∀ t, τ t ≠ 0 → ¬ Way G (Op r [e,w]) r t) :
    OutOne G r A e f w w' τ (fun v => ∃ t, τ t ≠ 0 ∧ Rg G r [e,w] t v) e := by
  have ow' : Op r [e,w] w' := ⟨S.wr',by simp [S.ew'.symm,S.ww.symm]⟩
  have sub : ∀ v, (∃ t, τ t ≠ 0 ∧ Rg G r [e,w] t v) → Op r [e,f,w,w'] v := fun v ⟨t,ht,h⟩ => by
    have trap := h.trap (far t ht)
    have o : Op r [e,w] v := h.elim (fun q => q ▸ ⟨(S.ne_t ht).1,by have := S.ne_t ht; simp [this]⟩) fun q => q.1
    have vf : v ≠ f := fun q => trap (.step (q ▸ S.aw') ow' (.edge S.wa'))
    have vw' : v ≠ w' := fun q => trap (.edge (q ▸ S.wa'))
    exact ⟨o.1,by have := o.2; simp at this ⊢; exact ⟨this.1,vf,this.2,vw'⟩⟩
  obtain ⟨t,ht⟩ := S.some_t
  have nt := S.ne_t ht
  refine ⟨sub,S.brings_door sub ht ?_,fun v h o => ?_⟩
  · rcases way_split w (two_way S.two S.er nt.1 nt.2.1) with q | q
    · exact absurd (q.mono fun v h => ⟨h.1.1,by have := h.1.2; have := h.2; simp at *; grind⟩) (far t ht)
    · have q' : Way G (Op r [e,w]) w t := q.mono fun v h => ⟨h.1.1,by have := h.1.2; have := h.2; simp at *; grind⟩
      exact (way_stay q' (X:=Rg G r [e,w] t) (fun u v h uv o => (h.next uv).resolve_right fun k => k.elim o.1 o.2) (.inl rfl)).1.mono fun v h => ⟨t,ht,h.2⟩
  · rcases h with ⟨t,ht,h⟩ | h
    · exact fun q => h.trap (far t ht) (Op.sub (fun v h => by simp at h ⊢; grind) q)
    · exact absurd o.2 (by simp [h])

/-- Second kind of side: `z`, `w` cut it off. -/
theorem side_cut (S : Tri G r A B e f w w' τ η) {z : V} (zr : z ≠ r) (ze : z ≠ e) (zw : z ≠ w) (cut : ¬ Way G (Op r [w,z]) r e)
    (ex : ∃ t, τ t ≠ 0 ∧ t ≠ z) (nf : ¬ Rg G r [w,z] e f) :
    OutOne G r A e f w w' τ (fun v => v ≠ e ∧ Rg G r [w,z] e v) z ∨ OutTwo G r A e f w w' τ (fun v => v ≠ e ∧ Rg G r [w,z] e v) z := by
  have oe : Op r [w,z] e := ⟨S.er,by simp [S.ew,ze.symm]⟩
  have open' : ∀ v, Rg G r [w,z] e v → Op r [w,z] v := fun v h => h.elim (fun q => q ▸ oe) fun q => q.1
  have sub : ∀ v, (v ≠ e ∧ Rg G r [w,z] e v) → Op r [e,f,w,w'] v := fun v ⟨ve,h⟩ => by
    have o := open' v h
    have vf : v ≠ f := fun q => nf (q ▸ h)
    have vw' : v ≠ w' := fun q => h.far cut (q ▸ S.wa')
    exact ⟨o.1,by have := o.2; simp at this ⊢; exact ⟨ve,vf,this.1,vw'⟩⟩
  have trap : ∀ v, ((v ≠ e ∧ Rg G r [w,z] e v) ∨ v = e) → Op r [w,z] v → ¬ Way G (Op r [w,z]) r v := fun v h _ =>
    h.elim (fun h => h.2.trap cut) fun h => h ▸ cut
  have nz : ¬ (z ≠ e ∧ Rg G r [w,z] e z) := fun q => (open' z q.2).2 (by simp)
  have inT : ∀ {t}, τ t ≠ 0 → t ≠ z → t ≠ e ∧ Rg G r [w,z] e t := fun {t} ht tz =>
    ⟨(S.ne_t ht).2.1,.inr ⟨⟨(S.ne_t ht).1,by have := S.ne_t ht; simp [this,tz]⟩,.edge (G.symm (S.te t ht).1)⟩⟩
  by_cases door : ∃ t, τ t ≠ 0 ∧ Way G (fun v => v ≠ e ∧ Rg G r [w,z] e v) w t
  · obtain ⟨t,ht,q⟩ := door
    exact .inl ⟨sub,S.brings_door sub ht q,trap⟩
  · -- the gate argument
    have key : ∀ x d, τ x ≠ 0 → x ≠ z → x ≠ d → Way G (fun v => (v ≠ e ∧ Rg G r [w,z] e v) ∧ v ≠ d) z x ∧ Way G (Op r [e,z,w,w',d]) r z := fun x d hx xz xd => by
      have nx := S.ne_t hx
      have xX := inT hx xz
      have s1 : ∀ v, v ∈ [w,z] → v ∈ [e,z,w,w',d] := fun v h => by simp at h ⊢; grind
      have cl : ∀ u v, (u ≠ e ∧ Rg G r [w,z] e u) → G.adj u v → Op r [e,z,w,w',d] v → (v ≠ e ∧ Rg G r [w,z] e v) := fun u v h uv o =>
        ⟨fun q => o.2 (by simp [q]),(h.2.next uv).resolve_right fun k => k.elim o.1 fun k => o.2 (s1 v k)⟩
      rcases gate_any S.up (l:=[e,z,w,w',d]) (by simp) nx.1 (by simp [nx,xz,xd]) with q | ⟨g,gl,gr,q,q'⟩
      · exact absurd (Op.sub s1 q) (xX.2.trap cut)
      · obtain ⟨stay,u,xu,ug⟩ := way_stay q cl xX
        have q2 := Op.sub s1 q'
        rcases xu.2.next ug with h | h | h
        · exact absurd q2 (h.trap cut)
        · exact absurd h gr
        · have : g = w ∨ g = z := by simpa using h
          rcases this with h | h
          · subst h; exact absurd ⟨x,hx,stay.mono fun v h => h.2⟩ door
          · subst h; exact ⟨stay.mono fun v h => ⟨h.2,fun q => h.1.2 (by simp [q])⟩,q'⟩
    have two : Brings G r A τ (fun v => v ≠ e ∧ Rg G r [w,z] e v) z 2 := S.brings_two sub nz fun tz x d hx xd => (key x d hx (fun q => hx (q ▸ tz)) xd).1
    by_cases zw' : z = w'
    · subst zw'
      exact .inl ⟨sub,two.door S.wa' nz (S.t0 (by unfold Op; simp)) (fun q => (sub r q).1 rfl) (S.t0 fun q => q.1 rfl),trap⟩
    · refine .inr ⟨sub,nz,zr,ze,zw,zw',two,fun h => ?_,trap⟩
      obtain ⟨x,hx,xz⟩ := ex
      by_cases xh : x = h
      · -- the walk keeps clear of `x` by itself
        have q := (key x e hx xz (S.ne_t hx).2.1).2
        exact (way_off q (N:=fun v => v = h) fun c ch k => (inT hx xz).2.trap cut (Op.sub (fun v h => by simp at h ⊢; grind) (ch.trans xh.symm ▸ k))).mono fun v k =>
          ⟨k.1.1,by have := k.1.2; have := k.2; simp at *; grind⟩
      · exact (key x h hx xz xh).2
end Tri
end Seven
#print axioms Seven.Tri.cut_side
#print axioms Seven.Tri.side_far
#print axioms Seven.Tri.side_cut
