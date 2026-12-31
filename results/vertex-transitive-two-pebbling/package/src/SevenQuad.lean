import SevenCount

/-! # The 4-2 split with two different doors: the donor layer
    `Quad`: four units `τ` next to `e`, two units `σ` that bring two pebbles to `f` (both next to `f`, or one of them the pile on `f`), doors `w`, `z`.
    `zcut`: `σ` does not reach `z` twice. `lane_e`: `e` has no odd way to the root, by `twin_gate`. `miss`: all of `τ` misses the same door. -/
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

open Classical in
theorem in_region {s : V → Nat} {R : V → Prop} (h : total G.verts (fun v => if ¬ R v then s v else 0) < total G.verts s) : ∃ x, s x ≠ 0 ∧ R x :=
  Classical.byContradiction fun no => by
    have : total G.verts s ≤ total G.verts (fun v => if ¬ R v then s v else 0) := total_le_total fun v _ => by
      by_cases rv : R v
      · have : s v = 0 := Classical.byContradiction fun q => no ⟨v,q,rv⟩
        omega
      · rw [if_pos rv]; exact Nat.le_refl _
    omega

open Classical in
theorem out_region {s : V → Nat} {R : V → Prop} {x : V} (h : ¬ R x) : s x ≤ total G.verts (fun v => if ¬ R v then s v else 0) := by
  have := le_total_of_mem (f:=fun v => if ¬ R v then s v else 0) (G.complete x)
  rw [if_pos h] at this; exact this

theorem lone_site {D0 : V → Prop} (a : V) (h : sites G D0 ≤ 1) : ∃ d, (D0 d ∨ d = a) ∧ ∀ v, D0 v → v = d := by
  by_cases e : ∃ d, D0 d
  · obtain ⟨d,hd⟩ := e
    refine ⟨d,.inl hd,fun v hv => Classical.byContradiction fun ne => ?_⟩
    have := sites_drop (G:=G) hd
    have := sites_drop (G:=G) (p:=fun v => D0 v ∧ v ≠ d) ⟨hv,ne⟩
    omega
  · exact ⟨a,.inr rfl,fun v hv => absurd ⟨v,hv⟩ e⟩

theorem no_site {D0 : V → Prop} (h : sites G D0 = 0) (v : V) : ¬ D0 v := fun d => by have := sites_drop (G:=G) d; omega

/-- A walk from a site that misses `t` keeps clear of all sites that do not miss it. -/
theorem avoid {S : V → Prop} {s t x : V} (w : Way G S s x) (no : ¬ Way G S t x) : Way G (fun v => S v ∧ ¬ Way G S t v) s x :=
  w.keep2.mono fun c h => ⟨h.1,fun q => no (way_join h.2.rev h.1 q)⟩

theorem NoCut.shut {P : V → Prop} {s : V → Nat} {z : V} (h : NoCut G P s z) : ¬ Shut G P s z 2 := fun ⟨R,D0,a,b,c,d⟩ => by
  have := h R D0 a b fun x _ rx => c x rx
  omega

theorem NoCut.shrink {P X : V → Prop} {s : V → Nat} {z : V} (h : NoCut G P s z) (sub : ∀ v, X v → P v) (stay : ∀ x v, s x ≠ 0 → P v → Way G P v x → X v) :
    NoCut G X s z := fun R D0 a b c => h R D0 a (fun v d => ⟨sub v (b v d).1,(b v d).2⟩) fun x sx rx w => c x sx rx
      (w.keep2.mono fun v k => ⟨stay x v sx k.1.1 (k.2.rev.mono fun _ h => h.1),k.1.2⟩)

theorem Nm.iff {e f w z v : V} : Op r [e,f,w,z] v ↔ v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ w ∧ v ≠ z := by unfold Op; simp

namespace Bq
variable {e f w z : V} {a b c d k a' b' c' d' k' : Nat} {σ ρ : V → Nat} {U : V → Prop}

theorem less (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) (hk : k' ≤ k)
    (hO : ∀ v, Op r [e,f,w,z] v → ρ v ≤ σ v) : Bq G r A e f w z a' b' c' d' k' ρ U := St.less h hO (by names N)

open Classical in
/-- One unit walks to `s`. -/
theorem go (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) {X : V → Prop} {x s : V} (way : Way G X s x) (xo : ∀ v, X v → Op r [e,f,w,z] v ∧ ¬ U v)
    (sO : ¬ Op r [e,f,w,z] s) (xr : x ≠ r) (xs : x ≠ s) (hO : ∀ v, Op r [e,f,w,z] v → (if v = x then 1 else 0) + ρ v ≤ σ v)
    (hc : ∀ v, ¬ Op r [e,f,w,z] v → ct e f w z a' b' c' d' k' v + 2 * (if v = x then 1 else 0) ≤ ct e f w z a b c d k v + if v = s then 1 else 0) :
    Bq G r A e f w z a' b' c' d' k' ρ (fun v => U v ∨ X v) := by
  rcases St.ship h X (fun v => if v = x then 1 else 0) ρ s 1 Nm.or' sO (if_neg xr.symm) (if_neg xs.symm) xo hO hc with q | ⟨R,D0,_,hD,cut,cost⟩
  · exact q
  · exfalso
    by_cases rx : R x
    · exact cut x rx (way.mono fun v h => ⟨h,no_site (G:=G) (by omega) v⟩)
    · have h1 := le_total_of_mem (f:=fun v => if ¬ R v then (if v = x then 1 else 0) else 0) (G.complete x)
      rw [if_pos rx,if_pos rfl] at h1
      change total G.verts (fun v => if ¬ R v then (if v = x then 1 else 0) else 0) + sites G D0 < 1 at cost
      omega

/-- One unit of `σ` walks to `s`. -/
theorem goO (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) {X : V → Prop} {x s : V} (way : Way G X s x) (xo : ∀ v, X v → Op r [e,f,w,z] v ∧ ¬ U v)
    (sO : ¬ Op r [e,f,w,z] s) (ox : Op r [e,f,w,z] x) (hO : ∀ v, Op r [e,f,w,z] v → (if v = x then 1 else 0) + ρ v ≤ σ v)
    (hc : ∀ v, ¬ Op r [e,f,w,z] v → ct e f w z a' b' c' d' k' v ≤ ct e f w z a b c d k v + if v = s then 1 else 0) :
    Bq G r A e f w z a' b' c' d' k' ρ (fun v => U v ∨ X v) :=
  h.go N way xo sO ox.1 (fun q => sO (q ▸ ox)) hO fun v o => by rw [if_neg (fun q : v = x => o (q ▸ ox))]; exact hc v o

/-- Two units walk to `s` if no single site stops one of them. -/
theorem go2 (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) {X : V → Prop} {sup : V → Nat} {s : V} (two : 2 ≤ total G.verts sup)
    (way : ∀ x d, sup x ≠ 0 → x ≠ d → Way G (fun v => X v ∧ v ≠ d) s x) (xo : ∀ v, X v → Op r [e,f,w,z] v ∧ ¬ U v)
    (sO : ¬ Op r [e,f,w,z] s) (sr : sup r = 0) (ss : sup s = 0) (hO : ∀ v, Op r [e,f,w,z] v → sup v + ρ v ≤ σ v)
    (hc : ∀ v, ¬ Op r [e,f,w,z] v → ct e f w z a' b' c' d' k' v + 2 * sup v ≤ ct e f w z a b c d k v + if v = s then 2 else 0) :
    Bq G r A e f w z a' b' c' d' k' ρ (fun v => U v ∨ X v) := by
  rcases St.ship h X sup ρ s 2 Nm.or' sO sr ss xo hO hc with q | ⟨R,D0,_,hD,cut,cost⟩
  · exact q
  · exfalso
    obtain ⟨x,sx,rx⟩ := in_region (G:=G) (s:=sup) (R:=R) (by omega)
    obtain ⟨d,hd,only⟩ := lone_site (G:=G) (D0:=D0) r (by omega)
    have xd : x ≠ d := fun q => hd.elim (fun k => (hD d k).2 (q ▸ rx)) fun k => sx (q.trans k ▸ sr)
    exact cut x rx ((way x d sx xd).mono fun v h => ⟨h.1,fun q => h.2 (only v q)⟩)
end Bq

/-- The 4-2 split at two different doors. -/
structure Quad (G : Graph V) (r : V) (A : Board V) (e f w z : V) (τ σ : V → Nat) : Prop where
  nm : Nm r e f w z
  up : HasRootedUpper G r 1 G.order
  bad : Bq G r A e f w z 0 (2 * σ f) 0 0 0 (fun v => τ v + σ v) (fun _ => False)
  ew : G.adj e w
  wr : G.adj w r
  fz : G.adj f z
  zr : G.adj z r
  te : ∀ v, τ v ≠ 0 → Op r [e,f,w,z] v ∧ G.adj v e
  so : ∀ v, σ v ≠ 0 → v = f ∨ Op r [e,f,w,z] v
  tt : total G.verts τ = 4
  ts : total G.verts σ = 2
  fills : (∀ v, σ v ≠ 0 → v = f ∨ G.adj v f) ∨ 1 ≤ σ f

namespace Quad
variable {e f w z : V} {τ σ : V → Nat}

theorem s0 (S : Quad G r A e f w z τ σ) : σ e = 0 ∧ σ w = 0 ∧ σ z = 0 ∧ σ r = 0 := by
  have h : ∀ v, v ≠ f → ¬ Op r [e,f,w,z] v → σ v = 0 := fun v a b => Classical.byContradiction fun q => (S.so v q).elim a b
  exact ⟨h e S.nm.ef Nm.oe,h w S.nm.fw.symm Nm.ow,h z S.nm.fz.symm Nm.oz,h r S.nm.fr.symm Nm.or'⟩

/-- The units `τ` pay one pebble at the root and use no other site. -/
theorem pay (S : Quad G r A e f w z τ σ) : Bq G r A e f w z 0 (2 * σ f) 0 0 1 σ (fun _ => False) := by
  have h1 := S.bad.at_e S.nm τ σ S.te S.tt fun v _ => Nat.le_refl _
  have h2 := (h1.hop_ew S.nm S.ew 2 (by omega)).hop_wr S.nm S.wr 1 (by omega)
  exact h2.less S.nm (by omega) (by omega) (by omega) (by omega) (by omega) fun v _ => Nat.le_refl _

/-- The units `σ` bring two pebbles to `f`. -/
theorem fill (S : Quad G r A e f w z τ σ) {a c d k : Nat} {ρ π : V → Nat} {U : V → Prop} (h : Bq G r A e f w z a (2 * σ f) c d k π U)
    (le : ∀ v, Op r [e,f,w,z] v → ρ v + σ v ≤ π v) : Bq G r A e f w z a 2 c d k ρ U := by
  rcases S.fills with all | one
  · have e1 := total_ite_eq G.nodup (G.complete f) (σ f)
    have e2 : total G.verts (fun v => (if v = f then σ f else 0) + if v = f then 0 else σ v) = total G.verts σ := total_congr fun v _ => by
      by_cases vf : v = f
      · subst vf; simp
      · simp [vf]
    rw [total_add,e1,S.ts] at e2
    have h1 := h.at_f S.nm (fun v => if v = f then 0 else σ v) ρ (fun v q => by
      by_cases vf : v = f
      · exact absurd (if_pos vf) q
      · rw [if_neg vf] at q; exact ⟨(S.so v q).resolve_left vf,(all v q).resolve_left vf⟩) rfl (fun v o => by
      have := le v o; split <;> omega)
    exact h1.less S.nm (by omega) (by omega) (by omega) (by omega) (by omega) fun v _ => Nat.le_refl _
  · exact h.less S.nm (by omega) (by omega) (by omega) (by omega) (by omega) fun v o => by have := le v o; omega

theorem lane_f (S : Quad G r A e f w z τ σ) : ¬ Way G (Op r [e,f,w,z]) r f := fun q => by
  have h := S.fill (ρ:=fun _ => 0) S.pay fun v _ => by omega
  have := (h.go S.nm (a':=0) (b':=0) (c':=0) (d':=0) (k':=2) (ρ:=fun _ => 0) q (fun v o => ⟨o,id⟩) Nm.or' S.nm.fr S.nm.fr (fun v o => by
    rw [if_neg (fun q => Nm.of' (q ▸ o))]; omega) (by names S.nm)).root S.nm
  omega

theorem lane_s (S : Quad G r A e f w z τ σ) {x : V} (sx : σ x ≠ 0) : ¬ Way G (Op r [e,f,w,z]) r x := fun q => by
  rcases S.so x sx with xf | ox
  · exact S.lane_f (xf ▸ q)
  · have := (S.pay.goO S.nm (a':=0) (b':=0) (c':=0) (d':=0) (k':=2) (ρ:=fun _ => 0) q (fun v o => ⟨o,id⟩) Nm.or' ox (fun v o => by
      by_cases vx : v = x
      · subst vx; simp; omega
      · simp [vx]) (by names S.nm)).root S.nm
    omega

/-- `σ` does not reach `z` twice. -/
theorem zcut (S : Quad G r A e f w z τ σ) : Shut G (Op r [e,f,w,z]) σ z 2 := by
  obtain ⟨s1,s2,s3,s4⟩ := S.s0
  rcases St.ship S.pay (c':=ct e f w z 0 0 0 2 1) (Op r [e,f,w,z]) σ (fun _ => 0) z 2 Nm.or' Nm.oz s4 s3 (fun v o => ⟨o,id⟩) (fun v _ => by omega)
    (by names S.nm) with h | h
  · have := (hop_zr (show Bq G r A e f w z 0 0 0 2 1 _ _ from h) S.nm S.zr 1 (by omega)).root S.nm
    omega
  · exact h
where hop_zr {a b c d k : Nat} {σ : V → Nat} {U : V → Prop} (h : Bq G r A e f w z a b c d k σ U) := h.hop_zr

/-- **`e` has no odd way to the root.** -/
theorem lane_e (S : Quad G r A e f w z τ σ) : ¬ Way G (Op r [e,f,w,z]) r e := fun lane => by
  obtain ⟨s1,s2,s3,s4⟩ := S.s0
  have N := S.nm
  -- `τ` pays one at the root through the lane and one at `w`
  have h1 := S.bad.at_e N τ σ S.te S.tt fun v _ => Nat.le_refl _
  have h2 := h1.go N (X:=fun v => Op r [e,f,w,z] v ∧ Way G (Op r [e,f,w,z]) r v) (a':=2) (b':=2*σ f) (c':=0) (d':=0) (k':=1) (ρ:=σ) lane.keep
    (fun v o => ⟨o.1,id⟩) Nm.or' N.er N.er (fun v o => by rw [if_neg (fun q => Nm.oe (q ▸ o))]; omega) (by names N)
  have h3 := h2.hop_ew N S.ew 1 (by omega)
  have two : ∀ {b d σ U}, Bq G r A e f w z 0 b 2 d 1 σ U → False := fun h => by have := (h.hop_wr N S.wr 1 (by omega)).root N; omega
  have xo : ∀ v, (Op r [e,f,w,z] v ∧ ¬ Way G (Op r [e,f,w,z]) r v) → Op r [e,f,w,z] v ∧ ¬ (False ∨ (Op r [e,f,w,z] v ∧ Way G (Op r [e,f,w,z]) r v)) :=
    fun v o => ⟨o.1,fun q => q.elim id fun q => o.2 q.2⟩
  have fw : ¬ Way G (Op r [e,f,w,z]) w f := fun q => by
    have h4 := S.fill (ρ:=fun _ => 0) h3 fun v _ => by omega
    exact two (h4.go N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) (avoid q S.lane_f) xo Nm.ow N.fr N.fw (fun v o => by
      rw [if_neg (fun q => Nm.of' (q ▸ o))]; omega) (by names N))
  have sw : ∀ {x}, σ x ≠ 0 → ¬ Way G (Op r [e,f,w,z]) w x := fun {x} sx q => by
    rcases S.so x sx with xf | ox
    · exact fw (xf ▸ q)
    · exact two (h3.goO N (a':=0) (b':=0) (c':=2) (d':=0) (k':=1) (ρ:=fun _ => 0) (avoid q (S.lane_s sx)) xo Nm.ow ox (fun v o => by
        by_cases vx : v = x
        · subst vx; simp; omega
        · simp [vx]) (by names N))
  -- the price
  have three : sites G (fun v => v = e ∨ v = f ∨ v = z) ≤ 3 := by
    have := sites_list (G:=G) [e,f,z]
    exact Nat.le_trans (sites_mono fun v h => by simpa using h) this
  have split : ∀ {s x}, Way G (fun v => v ≠ r ∧ ¬ (v = e ∨ v = f ∨ v = z)) s x → Way G (Op r [e,f,w,z]) s x ∨ Way G (Op r [e,f,w,z]) w x := fun {s x} q =>
    (way_split w q).imp (fun q => q.mono fun v h => Nm.iff.2 (by grind)) fun q => q.mono fun v h => Nm.iff.2 (by grind)
  have stay : ∀ x v, σ x ≠ 0 → (v ≠ r ∧ ¬ (v = e ∨ v = f ∨ v = z)) → Way G (fun v => v ≠ r ∧ ¬ (v = e ∨ v = f ∨ v = z)) v x →
      Op r [e,f,w,z] v ∧ ¬ Way G (Op r [e,f,w,z]) r v := fun x v sx p q => by
    have q1 := (split q).resolve_right (sw sx)
    have vw : v ≠ w := fun k => sw sx (k ▸ q1)
    have ov : Op r [e,f,w,z] v := Nm.iff.2 (by grind)
    exact ⟨ov,fun k => S.lane_s sx (way_join q1 ov k)⟩
  rcases twin_gate S.up (Z:=fun v => v = e ∨ v = f ∨ v = z) (by have := N.er; have := N.fr; have := N.zr; grind) three s4 S.ts with ⟨x,sx,q⟩ | ⟨y,hy,sy,q,nc⟩
  · exact (split q).elim (S.lane_s sx) (sw sx)
  · rcases hy with rfl | rfl | rfl
    · -- both to `e`
      have nc' := nc.shrink (X:=fun v => Op r [y,f,w,z] v ∧ ¬ Way G (Op r [y,f,w,z]) r v) (fun v h => by have := Nm.iff.1 h.1; grind) stay
      rcases St.ship h3 (c':=ct y f w z 2 0 1 0 1) _ σ (fun _ => 0) y 2 Nm.or' Nm.oe s4 s1 xo (fun v _ => by omega) (by names N) with h | h
      · exact two ((show Bq G r A y f w z 2 0 1 0 1 _ _ from h).hop_ew N S.ew 1 (by omega))
      · exact nc'.shut h
    · exact (split q).elim S.lane_f fw
    · exact (nc.shrink (X:=Op r [e,f,w,y]) (fun v h => by have := Nm.iff.1 h; grind) fun x v a b c => (stay x v a b c).1).shut S.zcut
end Quad
end Seven
#print axioms Seven.Quad.lane_e
