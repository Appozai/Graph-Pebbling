import SevenTwinGate

/-! # Boards by counters
    `St O c σ U`: the sites of `O` hold `σ` units and one pebble more unless they lie in the used region `U`; every other site holds `c`. `St.ship`, `St.ship2`, `St.hop`,
    `St.gather`: units go to one or two sinks, step along an edge, or come together. `Nm`: five different names `r,e,f,w,z`; `ct`: the counters by name. -/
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
/-- **Shipping to two sinks.** `q1`, `q2` say whether a sink is next to the cut region. -/
theorem send2 (bad : Lo G r A D) {X : V → Prop} {sup : V → Nat} {s1 s2 : V} (ne : s1 ≠ s2) (nr : ¬ X r) (sr : sup r = 0) (p1 : ¬ X s1) (p2 : ¬ X s2)
    (z1 : sup s1 = 0) (z2 : sup s2 = 0) (h1 : ∀ v, 2 * sup v ≤ D v) (h2 : ∀ v, X v → 2 * sup v + 1 ≤ D v) (k1 k2 : Nat) :
    (∃ D', Lo G r A D' ∧ D s1 + k1 ≤ D' s1 ∧ D s2 + k2 ≤ D' s2 ∧ (∀ v, v ≠ s1 → v ≠ s2 → ¬ X v → D v ≤ D' v + 2 * sup v) ∧
      ∀ v, v ≠ s1 → v ≠ s2 → D v ≤ D' v + 2 * sup v + 1) ∨
    (∃ (R D0 : V → Prop) (q1 q2 : Nat), ¬ R s1 ∧ ¬ R s2 ∧ (∀ v, D0 v → X v ∧ ¬ R v) ∧
      (q1 = k1 ∨ (q1 = 0 ∧ ∀ x, R x → ¬ Way G (fun v => X v ∧ ¬ D0 v) s1 x)) ∧ (q2 = k2 ∨ (q2 = 0 ∧ ∀ x, R x → ¬ Way G (fun v => X v ∧ ¬ D0 v) s2 x)) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) + sites G D0 + q1 + q2 < k1 + k2) := by
  obtain ⟨Sk,hS⟩ : ∃ Sk : V → Prop, ∀ v, Sk v ↔ v = s1 ∨ v = s2 := ⟨_,fun _ => Iff.rfl⟩
  have sk1 : Sk s1 := (hS s1).2 (.inl rfl)
  have sk2 : Sk s2 := (hS s2).2 (.inr rfl)
  let cs : V → Nat := fun v => if v = s1 then k1 else k2
  have c1 : cs s1 = k1 := if_pos rfl
  have c2 : cs s2 = k2 := if_neg ne.symm
  rcases menger_cap (G:=G) sup cs X Sk (k1+k2) (fun v e => by rcases (hS v).1 e with q | q <;> rw [q] <;> assumption) with ⟨m,madj,mstop,mhit,mcap,mbal⟩ | ⟨R,hR,hlt⟩
  · left
    have o1 : outOf G m s1 = 0 := total_zero_of_all_zero fun b _ => mstop s1 sk1 b
    have o2 : outOf G m s2 = 0 := total_zero_of_all_zero fun b _ => mstop s2 sk2 b
    have b1 := mcap s1 sk1; have b2 := mcap s2 sk2
    rw [c1] at b1; rw [c2] at b2
    have hit : into G m s1 + into G m s2 = k1 + k2 := by
      rw [← mhit,← total_ite_eq G.nodup (G.complete s1) (into G m s1),← total_ite_eq G.nodup (G.complete s2) (into G m s2),← total_add]
      refine total_congr fun v _ => ?_
      by_cases v1 : v = s1
      · rw [if_pos v1,if_pos ((hS v).2 (.inl v1)),if_neg (fun q => ne (v1.symm.trans q)),v1]; rfl
      · by_cases v2 : v = s2
        · rw [if_neg v1,if_pos v2,if_pos ((hS v).2 (.inr v2)),v2]; omega
        · rw [if_neg v1,if_neg v2,if_neg fun q => ((hS v).1 q).elim v1 v2]
    have ns : ∀ v, v ≠ s1 → v ≠ s2 → ¬ Sk v := fun v a b q => ((hS v).1 q).elim a b
    refine ⟨fun v => D v + into G m v - 2 * outOf G m v,?_,by dsimp only; omega,by dsimp only; omega,fun v v1 v2 p => ?_,fun v v1 v2 => ?_⟩
    · refine flow_loss (l0:=fun _ _ => 0) bad (fun _ _ h => absurd h (Nat.lt_irrefl 0)) madj (fun _ => rfl) (fun b => ?_)
        (fun v => by rw [out_blank,into_blank]; omega) (fun v => ?_)
      · by_cases rs : Sk r
        · exact mstop r rs b
        · have b0 := mbal r rs
          have := b0.1; have := b0.2.2 nr; have := le_out (G:=G) m r b; omega
      · by_cases v1 : v = s1
        · subst v1; rw [o1]; omega
        · by_cases v2 : v = s2
          · subst v2; rw [o2]; omega
          · obtain ⟨b1,b2,b3⟩ := mbal v (ns v v1 v2)
            have := h1 v
            by_cases p : X v
            · have := b2 p; have := h2 v p; omega
            · have := b3 p; omega
    · obtain ⟨b1,b2,b3⟩ := mbal v (ns v v1 v2)
      have := b3 p; dsimp only; omega
    · obtain ⟨b1,b2,b3⟩ := mbal v (ns v v1 v2)
      by_cases p : X v
      · have := b2 p; dsimp only; omega
      · have := b3 p; dsimp only; omega
  · right
    obtain ⟨D0,hD⟩ : ∃ D0 : V → Prop, ∀ v, D0 v ↔ ¬ R v ∧ (∃ u, R u ∧ G.adj u v) ∧ X v := ⟨_,fun _ => Iff.rfl⟩
    have r1 : ¬ R s1 := fun q => hR s1 q sk1
    have r2 : ¬ R s2 := fun q => hR s2 q sk2
    have cutoff : ∀ s, ¬ R s → (¬ ∃ u, R u ∧ G.adj u s) → ∀ x, R x → ¬ Way G (fun v => X v ∧ ¬ D0 v) s x := fun s rs no x rx w => by
      obtain ⟨z,nz,h,u,ru,uz⟩ := way_exit rs rx w
      rcases h with h | h
      · subst h; exact no ⟨u,ru,uz⟩
      · exact h.2 ((hD z).2 ⟨nz,⟨u,ru,uz⟩,h.1⟩)
    refine ⟨R,D0,if ∃ u, R u ∧ G.adj u s1 then k1 else 0,if ∃ u, R u ∧ G.adj u s2 then k2 else 0,r1,r2,fun v d => ⟨((hD v).1 d).2.2,((hD v).1 d).1⟩,?_,?_,?_⟩
    · by_cases h : ∃ u, R u ∧ G.adj u s1
      · exact .inl (if_pos h)
      · exact .inr ⟨if_neg h,cutoff s1 r1 h⟩
    · by_cases h : ∃ u, R u ∧ G.adj u s2
      · exact .inl (if_pos h)
      · exact .inr ⟨if_neg h,cutoff s2 r2 h⟩
    · have e1 := total_ite_eq G.nodup (G.complete s1) (if ∃ u, R u ∧ G.adj u s1 then k1 else 0)
      have e2 := total_ite_eq G.nodup (G.complete s2) (if ∃ u, R u ∧ G.adj u s2 then k2 else 0)
      have : total G.verts (fun w => (if D0 w then 1 else 0) + ((if w = s1 then (if ∃ u, R u ∧ G.adj u s1 then k1 else 0) else 0) +
          if w = s2 then (if ∃ u, R u ∧ G.adj u s2 then k2 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sk w then cs w else if X w then 1 else 0) else 0) := total_le_total fun v _ => by
        by_cases v1 : v = s1
        · subst v1
          rw [if_neg (fun q => p1 ((hD v).1 q).2.2),if_pos rfl,if_neg ne]
          by_cases h : ∃ u, R u ∧ G.adj u v
          · rw [if_pos h,if_pos ⟨r1,h⟩,if_pos sk1,c1]; omega
          · rw [if_neg h]; exact Nat.zero_le _
        · by_cases v2 : v = s2
          · subst v2
            rw [if_neg (fun q => p2 ((hD v).1 q).2.2),if_neg v1,if_pos rfl]
            by_cases h : ∃ u, R u ∧ G.adj u v
            · rw [if_pos h,if_pos ⟨r2,h⟩,if_pos sk2,c2]; omega
            · rw [if_neg h]; exact Nat.zero_le _
          · rw [if_neg v1,if_neg v2]
            by_cases d : D0 v
            · obtain ⟨a,b,c⟩ := (hD v).1 d
              rw [if_pos d,if_pos ⟨a,b⟩,if_neg (fun q => ((hS v).1 q).elim v1 v2),if_pos c]; exact Nat.le_refl _
            · rw [if_neg d]; exact Nat.zero_le _
      rw [total_add,total_add] at this
      unfold sites
      omega

open Classical in
/-- The board by counters. -/
noncomputable def St (O : V → Prop) (c σ : V → Nat) (U : V → Prop) : Board V := fun v => if O v then 2 * σ v + (if U v then 0 else 1) else c v

theorem St.on {O : V → Prop} {c σ : V → Nat} {U : V → Prop} {v : V} (o : O v) (u : ¬ U v) : St O c σ U v = 2 * σ v + 1 := by
  unfold St; rw [if_pos o,if_neg u]
theorem St.ge {O : V → Prop} {c σ : V → Nat} {U : V → Prop} {v : V} (o : O v) : 2 * σ v ≤ St O c σ U v := by
  unfold St; rw [if_pos o]; exact Nat.le_add_right _ _
theorem St.off {O : V → Prop} {c σ : V → Nat} {U : V → Prop} {v : V} (o : ¬ O v) : St O c σ U v = c v := by unfold St; exact if_neg o
theorem St.used {O : V → Prop} {c σ : V → Nat} {U : V → Prop} {v : V} (o : O v) (u : U v) : St O c σ U v = 2 * σ v := by
  unfold St; rw [if_pos o,if_pos u]; rfl

/-- To lose with less. -/
theorem St.into {O : V → Prop} {c σ : V → Nat} {U : V → Prop} (h : Lo G r A D) (hO : ∀ v, O v → 2 * σ v ≤ D v ∧ (¬ U v → 2 * σ v + 1 ≤ D v))
    (hc : ∀ v, ¬ O v → c v ≤ D v) : Lo G r A (St O c σ U) := h.mono fun v => by
  by_cases o : O v
  · by_cases u : U v
    · rw [St.used o u]; exact (hO v o).1
    · rw [St.on o u]; exact (hO v o).2 u
  · rw [St.off o]; exact hc v o

theorem St.less {O : V → Prop} {c c' σ ρ : V → Nat} {U : V → Prop} (h : Lo G r A (St O c σ U)) (hO : ∀ v, O v → ρ v ≤ σ v) (hc : ∀ v, ¬ O v → c' v ≤ c v) :
    Lo G r A (St O c' ρ U) := St.into h (fun v o => by
      have := hO v o
      exact ⟨by have := St.ge (c:=c) (σ:=σ) (U:=U) o; omega,fun u => by rw [St.on o u]; omega⟩) fun v o => by rw [St.off o]; exact hc v o

open Classical in
/-- What stops a shipment of `k` units to `s`. -/
def Shut (G : Graph V) (X : V → Prop) (sup : V → Nat) (s : V) (k : Nat) : Prop :=
  ∃ R D0 : V → Prop, ¬ R s ∧ (∀ v, D0 v → X v ∧ ¬ R v) ∧ (∀ x, R x → ¬ Way G (fun v => X v ∧ ¬ D0 v) s x) ∧
    total G.verts (fun v => if ¬ R v then sup v else 0) + sites G D0 < k

section
variable {O : V → Prop} {c c' σ : V → Nat} {U : V → Prop}

/-- **Shipping by counters.** -/
theorem St.ship (h : Lo G r A (St O c σ U)) (X : V → Prop) (sup ρ : V → Nat) (s : V) (k : Nat) (rO : ¬ O r) (sO : ¬ O s) (sr : sup r = 0) (ss : sup s = 0)
    (xo : ∀ v, X v → O v ∧ ¬ U v) (hO : ∀ v, O v → sup v + ρ v ≤ σ v) (hc : ∀ v, ¬ O v → c' v + 2 * sup v ≤ c v + if v = s then k else 0) :
    Lo G r A (St O c' ρ (fun v => U v ∨ X v)) ∨ Shut G X sup s k := by
  rcases Seven.ship h (Pass:=X) (sup:=sup) (s:=s) (fun q => rO (xo r q).1) sr (fun q => sO (xo s q).1) ss (fun v => by
      by_cases o : O v
      · have := hO v o; have := St.ge (c:=c) (σ:=σ) (U:=U) o; omega
      · rw [St.off o]; have := hc v o
        by_cases vs : v = s
        · subst vs; omega
        · rw [if_neg vs] at this; omega) (fun v x => by
      have o := xo v x; rw [St.on o.1 o.2]; have := hO v o.1; omega) k with ⟨D',l,a,b,d⟩ | cut
  · refine .inl (St.into l (fun v o => ?_) fun v o => ?_)
    · have vs : v ≠ s := fun q => sO (q ▸ o)
      have := hO v o
      by_cases x : X v
      · have q := d v vs; rw [St.on o (xo v x).2] at q
        exact ⟨by omega,fun k => absurd (.inr x) k⟩
      · have q := b v vs x
        by_cases u : U v
        · rw [St.used o u] at q; exact ⟨by omega,fun k => absurd (.inl u) k⟩
        · rw [St.on o u] at q; exact ⟨by omega,fun _ => by omega⟩
    · have := hc v o
      by_cases vs : v = s
      · subst vs; rw [St.off o] at a; rw [if_pos rfl] at this; omega
      · have q := b v vs (fun x => o (xo v x).1); rw [St.off o] at q; rw [if_neg vs] at this; omega
  · exact .inr cut

/-- Shipping by counters to two sinks. -/
theorem St.ship2 (h : Lo G r A (St O c σ U)) (X : V → Prop) (sup ρ : V → Nat) (s1 s2 : V) (k1 k2 : Nat) (ne : s1 ≠ s2) (rO : ¬ O r) (s1O : ¬ O s1) (s2O : ¬ O s2)
    (sr : sup r = 0) (z1 : sup s1 = 0) (z2 : sup s2 = 0) (xo : ∀ v, X v → O v ∧ ¬ U v) (hO : ∀ v, O v → sup v + ρ v ≤ σ v)
    (hc : ∀ v, ¬ O v → c' v + 2 * sup v ≤ c v + (if v = s1 then k1 else 0) + if v = s2 then k2 else 0) :
    Lo G r A (St O c' ρ (fun v => U v ∨ X v)) ∨ ∃ (R D0 : V → Prop) (q1 q2 : Nat), ¬ R s1 ∧ ¬ R s2 ∧ (∀ v, D0 v → X v ∧ ¬ R v) ∧
      (q1 = k1 ∨ (q1 = 0 ∧ ∀ x, R x → ¬ Way G (fun v => X v ∧ ¬ D0 v) s1 x)) ∧ (q2 = k2 ∨ (q2 = 0 ∧ ∀ x, R x → ¬ Way G (fun v => X v ∧ ¬ D0 v) s2 x)) ∧
      (open Classical in total G.verts (fun v => if ¬ R v then sup v else 0)) + sites G D0 + q1 + q2 < k1 + k2 := by
  rcases send2 h (X:=X) (sup:=sup) ne (fun q => rO (xo r q).1) sr (fun q => s1O (xo s1 q).1) (fun q => s2O (xo s2 q).1) z1 z2 (fun v => by
      by_cases o : O v
      · have := hO v o; have := St.ge (c:=c) (σ:=σ) (U:=U) o; omega
      · rw [St.off o]; have := hc v o
        by_cases v1 : v = s1
        · subst v1; omega
        · by_cases v2 : v = s2
          · subst v2; omega
          · rw [if_neg v1,if_neg v2] at this; omega) (fun v x => by
      have o := xo v x; rw [St.on o.1 o.2]; have := hO v o.1; omega) k1 k2 with ⟨D',l,a1,a2,b,d⟩ | cut
  · refine .inl (St.into l (fun v o => ?_) fun v o => ?_)
    · have v1 : v ≠ s1 := fun q => s1O (q ▸ o)
      have v2 : v ≠ s2 := fun q => s2O (q ▸ o)
      have := hO v o
      by_cases x : X v
      · have q := d v v1 v2; rw [St.on o (xo v x).2] at q
        exact ⟨by omega,fun k => absurd (.inr x) k⟩
      · have q := b v v1 v2 x
        by_cases u : U v
        · rw [St.used o u] at q; exact ⟨by omega,fun k => absurd (.inl u) k⟩
        · rw [St.on o u] at q; exact ⟨by omega,fun _ => by omega⟩
    · have := hc v o
      by_cases v1 : v = s1
      · subst v1; rw [St.off o] at a1; rw [if_pos rfl,if_neg ne] at this; omega
      · by_cases v2 : v = s2
        · subst v2; rw [St.off o] at a2; rw [if_pos rfl,if_neg v1] at this; omega
        · have q := b v v1 v2 (fun x => o (xo v x).1); rw [St.off o] at q; rw [if_neg v1,if_neg v2] at this; omega
  · exact .inr cut

/-- `m` pairs step along an edge outside `O`. -/
theorem St.hop (h : Lo G r A (St O c σ U)) {a b : V} (ab : G.adj a b) (ar : a ≠ r) (aO : ¬ O a) (bO : ¬ O b) (m : Nat)
    (hc : ∀ v, ¬ O v → c' v + (if v = a then 2 * m else 0) ≤ c v + if v = b then m else 0) : Lo G r A (St O c' σ U) := by
  have ne : a ≠ b := adj_ne ab
  have ha := hc a aO; rw [if_pos rfl,if_neg ne] at ha
  refine St.into (hopOn h ab ar m (by rw [St.off aO]; omega)) (fun v o => ?_) fun v o => ?_
  · have va : v ≠ a := fun q => aO (q ▸ o)
    have vb : v ≠ b := fun q => bO (q ▸ o)
    rw [if_neg vb,if_neg va]
    exact ⟨St.ge o,fun u => by rw [St.on o u]; exact Nat.le_refl _⟩
  · have := hc v o
    by_cases vb : v = b
    · subst vb; rw [if_pos rfl,St.off o]; rw [if_pos rfl,if_neg ne.symm] at this; omega
    · by_cases va : v = a
      · subst va; rw [if_neg vb,if_pos rfl,St.off o]; omega
      · rw [if_neg vb,if_neg va,St.off o]; rw [if_neg vb,if_neg va] at this; omega

/-- Units next to `e` come together on `e`. -/
theorem St.gather (h : Lo G r A (St O c σ U)) (W ρ : V → Nat) {e : V} {k : Nat} (eO : ¬ O e) (rO : ¬ O r) (nb : ∀ v, W v ≠ 0 → O v ∧ G.adj v e) (sum : total G.verts W = k)
    (hO : ∀ v, O v → W v + ρ v ≤ σ v) (hc : ∀ v, ¬ O v → c' v ≤ c v + if v = e then k else 0) : Lo G r A (St O c' ρ U) := by
  have w0 : ∀ v, ¬ O v → W v = 0 := fun v o => Classical.byContradiction fun q => o (nb v q).1
  refine St.into (gatherU h (W:=W) (k:=k) (fun v => ?_) (fun v q => (nb v q).2) (w0 r rO) sum) (fun v o => ?_) fun v o => ?_
  · by_cases o : O v
    · have := hO v o; have := St.ge (c:=c) (σ:=σ) (U:=U) o; omega
    · rw [w0 v o]; omega
  · have ve : v ≠ e := fun q => eO (q ▸ o)
    have := hO v o
    rw [if_neg ve]
    exact ⟨by have := St.ge (c:=c) (σ:=σ) (U:=U) o; omega,fun u => by rw [St.on o u]; omega⟩
  · have := hc v o
    by_cases ve : v = e
    · subst ve; rw [if_pos rfl,St.off o]; rw [if_pos rfl] at this; omega
    · rw [if_neg ve,St.off o,w0 v o]; rw [if_neg ve] at this; omega

theorem St.low (h : Lo G r A (St O c σ U)) (rO : ¬ O r) : c r ≤ 1 := by have := Lo.low h; rw [St.off rO] at this; exact this
end

/-! ## Names -/

/-- Five different sites. -/
structure Nm (r e f w z : V) : Prop where
  er : e ≠ r
  fr : f ≠ r
  wr : w ≠ r
  zr : z ≠ r
  ef : e ≠ f
  ew : e ≠ w
  ez : e ≠ z
  fw : f ≠ w
  fz : f ≠ z
  wz : w ≠ z

/-- The counters by name. -/
def ct (e f w z : V) (a b c d k : Nat) (v : V) : Nat := if v = e then a else if v = f then b else if v = w then c else if v = z then d else k

namespace Nm
variable {e f w z : V}

theorem all (N : Nm r e f w z) {P : V → Prop} (hr : P r) (he : P e) (hf : P f) (hw : P w) (hz : P z) : ∀ v, ¬ Op r [e,f,w,z] v → P v := fun v h => by
  by_cases vr : v = r
  · exact vr ▸ hr
  · have : v ∈ [e,f,w,z] := Classical.byContradiction fun q => h ⟨vr,q⟩
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at this
    rcases this with q | q | q | q <;> rw [q] <;> assumption

theorem oe : ¬ Op r [e,f,w,z] e := fun h => h.2 (by simp)
theorem of' : ¬ Op r [e,f,w,z] f := fun h => h.2 (by simp)
theorem ow : ¬ Op r [e,f,w,z] w := fun h => h.2 (by simp)
theorem oz : ¬ Op r [e,f,w,z] z := fun h => h.2 (by simp)
theorem or' : ¬ Op r [e,f,w,z] r := fun h => h.1 rfl

theorem ne (N : Nm r e f w z) {v : V} (h : Op r [e,f,w,z] v) : v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ w ∧ v ≠ z := by
  have := h.2; simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at this; exact ⟨h.1,this⟩
end Nm

/-- Check a statement about counters name by name. -/
macro "names" N:ident : tactic => `(tactic| (refine Nm.all $N ?_ ?_ ?_ ?_ ?_ <;>
  simp [ct,($N).er,($N).fr,($N).wr,($N).zr,($N).ef,($N).ew,($N).ez,($N).fw,($N).fz,($N).wz,($N).er.symm,($N).fr.symm,($N).wr.symm,($N).zr.symm,
    ($N).ef.symm,($N).ew.symm,($N).ez.symm,($N).fw.symm,($N).fz.symm,($N).wz.symm] <;> (try omega)))

/-- The board by names. -/
def Bq (G : Graph V) (r : V) (A : Board V) (e f w z : V) (a b c d k : Nat) (σ : V → Nat) (U : V → Prop) : Prop :=
  Lo G r A (St (Op r [e,f,w,z]) (ct e f w z a b c d k) σ U)

namespace Bq
variable {e f w z : V} {a b c d k : Nat} {σ : V → Nat} {U : V → Prop}

theorem root (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) : k ≤ 1 := by
  have := St.low h Nm.or'
  simpa [ct,N.er.symm,N.fr.symm,N.wr.symm,N.zr.symm] using this
theorem hop_ew (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) (ew : G.adj e w) (m : Nat) (le : 2 * m ≤ a) : Bq G r A e f w z (a-2*m) b (c+m) d k σ U :=
  St.hop h ew N.er Nm.oe Nm.ow m (by names N)
theorem hop_wr (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) (wr : G.adj w r) (m : Nat) (le : 2 * m ≤ c) : Bq G r A e f w z a b (c-2*m) d (k+m) σ U :=
  St.hop h wr N.wr Nm.ow Nm.or' m (by names N)
theorem hop_fz (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) (fz : G.adj f z) (m : Nat) (le : 2 * m ≤ b) : Bq G r A e f w z a (b-2*m) c (d+m) k σ U :=
  St.hop h fz N.fr Nm.of' Nm.oz m (by names N)
theorem hop_fw (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) (fw : G.adj f w) (m : Nat) (le : 2 * m ≤ b) : Bq G r A e f w z a (b-2*m) (c+m) d k σ U :=
  St.hop h fw N.fr Nm.of' Nm.ow m (by names N)
theorem hop_zr (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) (zr : G.adj z r) (m : Nat) (le : 2 * m ≤ d) : Bq G r A e f w z a b c (d-2*m) (k+m) σ U :=
  St.hop h zr N.zr Nm.oz Nm.or' m (by names N)
theorem at_e (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) (W ρ : V → Nat) {j : Nat} (nb : ∀ v, W v ≠ 0 → Op r [e,f,w,z] v ∧ G.adj v e) (sum : total G.verts W = j)
    (hO : ∀ v, Op r [e,f,w,z] v → W v + ρ v ≤ σ v) : Bq G r A e f w z (a+j) b c d k ρ U :=
  St.gather h W ρ Nm.oe Nm.or' nb sum hO (by names N)
theorem at_f (h : Bq G r A e f w z a b c d k σ U) (N : Nm r e f w z) (W ρ : V → Nat) {j : Nat} (nb : ∀ v, W v ≠ 0 → Op r [e,f,w,z] v ∧ G.adj v f) (sum : total G.verts W = j)
    (hO : ∀ v, Op r [e,f,w,z] v → W v + ρ v ≤ σ v) : Bq G r A e f w z a (b+j) c d k ρ U :=
  St.gather h W ρ Nm.of' Nm.or' nb sum hO (by names N)
end Bq
end Seven
#print axioms Seven.St.ship2
#print axioms Seven.Bq.hop_ew
