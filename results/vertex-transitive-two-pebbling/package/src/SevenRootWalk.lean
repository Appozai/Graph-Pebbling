import SevenNearDoors

/-! # Root-layer endings
    `root_walk`: two pebbles on a root-layer site send one along sites that hold one. `root_fork`: a solid unit walks through solid sites to `v`, which holds a donor pair
    and is next to the door `w` (or is `w`), and `w` holds a donor pair: win. `root_fin`: the same walk to the root wins at once. `Bq.goIn`: a unit walks to a site of `O`. -/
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
theorem root_walk (bad : Lo G r A D) {S : V → Prop} {x s : V} (xr : x ≠ r) (xs : x ≠ s) (two : 2 ≤ A x) (w : Way G S s x) (hS : ∀ v, S v → 1 ≤ A v ∧ v ≠ r) :
    ∃ A', Lo G r A' D ∧ A s + 1 ≤ A' s ∧ ∀ v, v ≠ x → ¬ S v → A v ≤ A' v := by
  obtain ⟨Sk,hSk⟩ : ∃ Sk : V → Prop, ∀ v, Sk v ↔ v = s := ⟨_,fun _ => Iff.rfl⟩
  obtain ⟨sup,hsup⟩ : ∃ sup : V → Nat, ∀ v, sup v = if v = x then 1 else 0 := ⟨_,fun _ => rfl⟩
  obtain ⟨P,hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ ((S v ∧ v ≠ s) ∧ v ≠ x) := ⟨_,fun _ => Iff.rfl⟩
  have sk : Sk s := (hSk s).2 rfl
  have way : Way G P s x := by
    have w1 : Way G (fun v => S v ∧ v ≠ s) s x := (way_split s w).elim id id
    have w2 := (way_split x w1.rev).elim id id
    exact w2.rev.mono fun v h => (hP v).2 h
  rcases menger_cap (G:=G) sup (fun _ => 1) P Sk 1 (fun v e => by rw [(hSk v).1 e,hsup,if_neg xs.symm]) with
    ⟨m,madj,mstop,mhit,mcap,mbal⟩ | ⟨R,hR,hlt⟩
  · have os : outOf G m s = 0 := total_zero_of_all_zero fun b _ => mstop s sk b
    have is : into G m s = 1 := by
      rw [← mhit,← total_ite_eq G.nodup (G.complete s) (into G m s)]
      refine total_congr fun v _ => ?_
      by_cases vs : v = s
      · rw [if_pos vs,if_pos ((hSk v).2 vs),vs]
      · rw [if_neg vs,if_neg fun q => vs ((hSk v).1 q)]
    refine ⟨fun v => A v + into G m v - 2 * outOf G m v,?_,by dsimp only; rw [os,is]; omega,fun v vx p => ?_⟩
    · refine flow_loss (l1:=fun _ _ => 0) bad madj (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun b => ?_) (fun _ => rfl)
        (fun v => ?_) (fun v => by rw [out_blank,into_blank]; omega)
      · by_cases rs : r = s
        · exact mstop r ((hSk r).2 rs) b
        · have b0 := mbal r fun q => rs ((hSk r).1 q)
          have h1 := b0.1; have h2 := b0.2.2 fun q => (hS r ((hP r).1 q).1.1).2 rfl
          rw [hsup,if_neg xr.symm] at h1
          have := le_out (G:=G) m r b; omega
      · by_cases vs : v = s
        · subst vs; rw [os]; omega
        · obtain ⟨b1,b2,b3⟩ := mbal v fun q => vs ((hSk v).1 q)
          by_cases vx : v = x
          · subst vx
            have := b3 fun q => ((hP v).1 q).2 rfl
            rw [hsup,if_pos rfl] at b1; omega
          · rw [hsup,if_neg vx] at b1
            by_cases p : P v
            · have := b2 p; have := hS v ((hP v).1 p).1.1; omega
            · have := b3 p; omega
    · by_cases vs : v = s
      · subst vs; dsimp only; rw [os]; omega
      · obtain ⟨b1,b2,b3⟩ := mbal v fun q => vs ((hSk v).1 q)
        have := b3 fun q => p ((hP v).1 q).1.1
        rw [hsup,if_neg vx] at b1
        dsimp only; omega
  · exfalso
    have rx : R x := Classical.byContradiction fun q => by
      have := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete x)
      rw [if_pos q,hsup,if_pos rfl] at this; omega
    obtain ⟨z,nz,h,y,ry,yz⟩ := way_exit (fun q => hR s q sk) rx way
    have := le_total_of_mem (f:=fun v => if ¬ R v ∧ ∃ u, R u ∧ G.adj u v then (if Sk v then 1 else if P v then 1 else 0) else 0) (G.complete z)
    rw [if_pos ⟨nz,y,ry,yz⟩] at this
    rcases h with h | h
    · rw [if_pos ((hSk z).2 h)] at this; omega
    · rw [if_neg (fun q => ((hP z).1 h).1.2 ((hSk z).1 q)),if_pos h] at this; omega

/-- A donor pair crosses at `x`. -/
theorem cross_at (bad : Lo G r A D) {x : V} (two : 2 ≤ D x) : Lo G r (fun v => A v + if v = x then 1 else 0) (fun v => D v - 2 * if v = x then 1 else 0) :=
  lifts bad (w:=fun v => if v = x then 1 else 0) fun v => by
    by_cases vx : v = x
    · subst vx; simp; exact two
    · simp [vx]

/-- **A solid unit walks through solid sites to a donor pair next to the door.** -/
theorem root_fork (bad : Lo G r A D) {S : V → Prop} {x v w : V} (wr : G.adj w r) (vw : v = w ∨ G.adj v w) (vr : v ≠ r) (xr : x ≠ r) (xv : x ≠ v) (xw : x ≠ w)
    (ax : 1 ≤ A x) (dx : 2 ≤ D x) (dw : 2 ≤ D w) (dv : v ≠ w → 2 ≤ D v) (way : Way G S v x) (hS : ∀ v, S v → 1 ≤ A v ∧ v ≠ r) : False := by
  obtain ⟨A',h,hv,_⟩ := root_walk (cross_at bad dx) (S:=S) xr xv (by simp; omega) way fun v s => ⟨by have := (hS v s).1; omega,(hS v s).2⟩
  have d0 : ∀ y, x ≠ y → D y - 2 * (if y = x then 1 else 0) = D y := fun y n => by rw [if_neg n.symm]; rfl
  rcases vw with q | q
  · subst q
    -- `w` itself: cross there and step to the root
    have h2 := cross_at h (x:=v) (by rw [d0 v xv]; exact dw)
    exact h2 (hop0 wr (by rw [if_pos rfl]; omega) (done0 (by simp [hop,vr.symm])))
  · refine chain_law h vr q wr 0 1 1 1 ?_ (by omega) ?_ (by omega)
    · rw [d0 v xv]; have := dv (adj_ne q); omega
    · rw [d0 w xw]; omega

/-- **A solid unit that walks through solid sites to the root wins.** -/
theorem root_fin (bad : Lo G r A D) {S : V → Prop} {x : V} (xr : x ≠ r) (ax : 1 ≤ A x) (dx : 2 ≤ D x) (way : Way G S r x) (hS : ∀ v, S v → 1 ≤ A v ∧ v ≠ r) : False := by
  obtain ⟨A',h,hv,_⟩ := root_walk (cross_at bad dx) (S:=S) xr xr (by simp; omega) way fun v s => ⟨by have := (hS v s).1; omega,(hS v s).2⟩
  exact h (done0 (by omega))

/-- One unit walks to a site `q` of `O`. -/
theorem Bq.goIn {e f w z : V} {a b c d k : Nat} {σ ρ : V → Nat} {U X : V → Prop} (h : Bq G r A e f w z a b c d k σ U) {x q : V} (way : Way G X q x)
    (xo : ∀ v, X v → Op r [e,f,w,z] v ∧ ¬ U v) (ox : Op r [e,f,w,z] x) (oq : Op r [e,f,w,z] q) (uq : ¬ U q) (xq : x ≠ q)
    (hO : ∀ v, Op r [e,f,w,z] v → (if v = x then 1 else 0) + ρ v ≤ σ v) :
    ∃ D, Lo G r A D ∧ 2 * ρ q + 2 ≤ D q ∧ (∀ v, Op r [e,f,w,z] v → 2 * ρ v ≤ D v) ∧ ∀ v, ¬ Op r [e,f,w,z] v → ct e f w z a b c d k v ≤ D v := by
  have way' : Way G (fun v => X v ∧ ¬ v = q) q x := (way_split q way).elim id id
  rcases Seven.ship h (Pass:=fun v => X v ∧ ¬ v = q) (sup:=fun v => if v = x then 1 else 0) (s:=q) (fun k => (xo r k.1).1.1 rfl) (if_neg ox.1.symm) (fun k => k.2 rfl) (if_neg xq.symm)
    (fun v => by
      by_cases vx : v = x
      · subst vx; have := hO v ox; have := St.ge (c:=ct e f w z a b c d k) (σ:=σ) (U:=U) ox; rw [if_pos rfl] at *; omega
      · rw [if_neg vx]; exact Nat.zero_le _)
    (fun v p => by
      have o := xo v p.1; rw [St.on o.1 o.2]; have := hO v o.1; omega) 1 with ⟨D',l,h1,h2,h3⟩ | ⟨R,D0,_,hD,cut,cost⟩
  · refine ⟨D',l,?_,fun v o => ?_,fun v o => ?_⟩
    · have := hO q oq; rw [St.on oq uq] at h1; omega
    · by_cases vq : v = q
      · subst vq; have := hO v o; rw [St.on o uq] at h1; omega
      · have := hO v o
        by_cases p : X v
        · have q := h3 v vq; rw [St.on o (xo v p).2] at q; omega
        · have q := h2 v vq (fun k => p k.1); have := St.ge (c:=ct e f w z a b c d k) (σ:=σ) (U:=U) o; omega
    · have vq : v ≠ q := fun k => o (k ▸ oq)
      have q := h2 v vq fun k => o (xo v k.1).1
      rw [St.off o,if_neg (fun k : v = x => o (k ▸ ox))] at q; omega
  · exfalso
    by_cases rx : R x
    · exact cut x rx (way'.mono fun v h => ⟨h,no_site (G:=G) (by omega) v⟩)
    · classical
      have h1 := le_total_of_mem (f:=fun v => if ¬ R v then (if v = x then 1 else 0) else 0) (G.complete x)
      rw [if_pos rx,if_pos rfl] at h1
      have : total G.verts (fun v => if ¬ R v then (if v = x then 1 else 0) else 0) = 0 := by
        refine Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_of_eq (total_congr fun v _ => ?_)) (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) cost)))
        by_cases rv : R v <;> simp [rv]
      omega
end Seven
#print axioms Seven.root_fork
#print axioms Seven.root_fin
#print axioms Seven.Bq.goIn
