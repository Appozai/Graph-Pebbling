import SevenQuadShut

/-! # Two different doors: nothing is left
    `split_units`: six units, each next to `e` or `f`, at least two next to each: they split 4-2, 2-4, or 3-3 on separate sites. `Heavy.units`: a heavy centre without a
    pile has two units next to it. `SixLoss.two_doors`: a loss with six pairs and two near centres has only one door. -/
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

/-- `pickU` for any decision procedure. -/
theorem pickD {u : V → Nat} {F : V → Prop} [i : DecidablePred F] (k : Nat) (h : k ≤ total G.verts (fun v => if F v then u v else 0)) :
    ∃ W : V → Nat, (∀ v, W v ≤ u v) ∧ (∀ v, ¬ F v → W v = 0) ∧ total G.verts W = k := by
  have e : i = fun v => Classical.propDecidable (F v) := Subsingleton.elim _ _
  subst e; exact pickU k h

open Classical in
theorem split_units {u : V → Nat} {P Q : V → Prop} (cov : ∀ v, u v ≠ 0 → P v ∨ Q v) (six : total G.verts u = 6)
    (hp : 2 ≤ total G.verts (fun v => if P v then u v else 0)) (hq : 2 ≤ total G.verts (fun v => if Q v then u v else 0)) :
    ∃ τ σ : V → Nat, (∀ v, τ v + σ v = u v) ∧ (∀ v, τ v ≠ 0 → P v) ∧ (∀ v, σ v ≠ 0 → Q v) ∧
      ((total G.verts τ = 4 ∧ total G.verts σ = 2) ∨ (total G.verts τ = 2 ∧ total G.verts σ = 4) ∨
        (total G.verts τ = 3 ∧ total G.verts σ = 3 ∧ ∀ v, τ v = 0 ∨ σ v = 0)) := by
  -- one side: at most two units belong to `Q` alone
  have side : ∀ {P Q : V → Prop}, (∀ v, u v ≠ 0 → P v ∨ Q v) → 2 ≤ total G.verts (fun v => if Q v then u v else 0) →
      total G.verts (fun v => if Q v ∧ ¬ P v then u v else 0) ≤ 2 →
      ∃ τ σ : V → Nat, (∀ v, τ v + σ v = u v) ∧ (∀ v, τ v ≠ 0 → P v) ∧ (∀ v, σ v ≠ 0 → Q v) ∧ total G.verts τ = 4 ∧ total G.verts σ = 2 := by
    intro P Q cov hq le
    have h1 : total G.verts (fun v => if P v ∧ ¬ Q v then u v else 0) + total G.verts (fun v => if Q v then u v else 0) = 6 := by
      rw [← six,← total_add]
      refine total_congr fun v _ => ?_
      by_cases u0 : u v = 0
      · rw [u0]; split <;> split <;> rfl
      · have := cov v u0
        by_cases pv : P v <;> by_cases qv : Q v <;> simp [pv,qv]
        exact absurd this (by simp [pv,qv])
    have h2 : total G.verts (fun v => if P v ∧ Q v then u v else 0) + total G.verts (fun v => if Q v ∧ ¬ P v then u v else 0) = total G.verts (fun v => if Q v then u v else 0) := by
      rw [← total_add]
      refine total_congr fun v _ => ?_
      by_cases pv : P v <;> by_cases qv : Q v <;> simp [pv,qv]
    obtain ⟨W,wl,w0,wt⟩ := pickD (G:=G) (F:=fun v => P v ∧ Q v) (u:=u) (4 - total G.verts (fun v => if P v ∧ ¬ Q v then u v else 0)) (by omega)
    have le1 : ∀ v, (if P v ∧ ¬ Q v then u v else 0) + W v ≤ u v := fun v => by
      have a := wl v
      by_cases h : P v ∧ ¬ Q v
      · have := w0 v fun q => h.2 q.2
        rw [if_pos h]; omega
      · rw [if_neg h]; omega
    have t1 : total G.verts (fun v => (if P v ∧ ¬ Q v then u v else 0) + W v) = 4 := by rw [total_add,wt]; omega
    have t2 : total G.verts (fun v => u v - ((if P v ∧ ¬ Q v then u v else 0) + W v)) = 2 := by
      have h := total_add G.verts (fun v => (if P v ∧ ¬ Q v then u v else 0) + W v) (fun v => u v - ((if P v ∧ ¬ Q v then u v else 0) + W v))
      have k : total G.verts (fun v => ((if P v ∧ ¬ Q v then u v else 0) + W v) + (u v - ((if P v ∧ ¬ Q v then u v else 0) + W v))) = total G.verts u :=
        total_congr fun v _ => by have := le1 v; omega
      omega
    refine ⟨_,_,fun v => ?_,fun v h => ?_,fun v h => ?_,t1,t2⟩
    · have := le1 v; omega
    · apply Classical.byContradiction; intro pv
      have := w0 v fun q => pv q.1
      rw [if_neg (fun q => pv q.1),this] at h; exact h rfl
    · apply Classical.byContradiction; intro qv
      have pv : P v := (cov v fun q => h (by rw [q]; exact Nat.zero_sub _)).resolve_right qv
      rw [if_pos ⟨pv,qv⟩] at h; omega
  by_cases a : total G.verts (fun v => if Q v ∧ ¬ P v then u v else 0) ≤ 2
  · obtain ⟨τ,σ,h1,h2,h3,h4,h5⟩ := side cov hq a
    exact ⟨τ,σ,h1,h2,h3,.inl ⟨h4,h5⟩⟩
  · by_cases b : total G.verts (fun v => if P v ∧ ¬ Q v then u v else 0) ≤ 2
    · obtain ⟨τ,σ,h1,h2,h3,h4,h5⟩ := side (fun v h => (cov v h).symm) hp b
      exact ⟨σ,τ,fun v => by rw [Nat.add_comm]; exact h1 v,h3,h2,.inr (.inl ⟨h5,h4⟩)⟩
    · have h1 : total G.verts (fun v => if P v ∧ ¬ Q v then u v else 0) + (total G.verts (fun v => if Q v ∧ ¬ P v then u v else 0) +
          total G.verts (fun v => if P v ∧ Q v then u v else 0)) = 6 := by
        rw [← six,← total_add,← total_add]
        refine total_congr fun v _ => ?_
        by_cases u0 : u v = 0
        · rw [u0]; split <;> split <;> split <;> rfl
        · have := cov v u0
          by_cases pv : P v <;> by_cases qv : Q v <;> simp [pv,qv]
          exact absurd this (by simp [pv,qv])
      have both : ∀ v, P v ∧ Q v → u v = 0 := fun v h => by
        have := le_total_of_mem (f:=fun v => if P v ∧ Q v then u v else 0) (G.complete v)
        rw [if_pos h] at this; omega
      refine ⟨fun v => if P v ∧ ¬ Q v then u v else 0,fun v => if Q v ∧ ¬ P v then u v else 0,fun v => ?_,fun v h => ?_,fun v h => ?_,
        .inr (.inr ⟨by omega,by omega,fun v => ?_⟩)⟩
      · dsimp only
        by_cases u0 : u v = 0
        · rw [u0]; split <;> split <;> rfl
        · have := cov v u0; have := both v
          by_cases pv : P v <;> by_cases qv : Q v <;> simp_all
      · by_cases q : P v ∧ ¬ Q v
        · exact q.1
        · exact absurd (if_neg q) h
      · by_cases q : Q v ∧ ¬ P v
        · exact q.1
        · exact absurd (if_neg q) h
      · by_cases pv : P v
        · exact .inr (if_neg fun q => q.2 pv)
        · exact .inl (if_neg fun q => pv q.1)

/-- Moves never raise the mass plus the pebbles on `f`. -/
theorem deliver_mass {W : Board V} {f : V} {k : Nat} (h : Delivers G W f k) : 2 * k ≤ mass G W + W f := by
  obtain ⟨E,re,ke⟩ := h
  have low : ∀ {X Y : Board V}, Reach G X Y → mass G Y + Y f ≤ mass G X + X f := by
    intro X Y s
    induction s with
    | refl => exact Nat.le_refl _
    | tail _ e ih =>
      refine Nat.le_trans ?_ ih
      rename_i Y Z _
      obtain ⟨u,v,uv,two,eu,ev,rest⟩ := e
      have ne : u ≠ v := fun q => G.irrefl u (q ▸ uv)
      have key : total G.verts (fun w => Z w + if w = u then 2 else 0) ≤ total G.verts (fun w => Y w + if w = v then 1 else 0) := total_le_total fun w _ => by
        by_cases wu : w = u
        · subst wu; rw [if_pos rfl,if_neg ne]; omega
        · by_cases wv : w = v
          · subst wv; rw [if_neg wu,if_pos rfl]; omega
          · rw [if_neg wu,if_neg wv,rest w wu wv]; omega
      rw [total_add,total_add,total_ite_eq G.nodup (G.complete u),total_ite_eq G.nodup (G.complete v)] at key
      have : Z f ≤ Y f + 1 := by
        by_cases fu : f = u
        · subst fu; omega
        · by_cases fv : f = v
          · subst fv; omega
          · rw [rest f fu fv]; omega
      unfold mass; omega
  have := low re
  have : E f ≤ mass G E := le_total_of_mem (G.complete f)
  omega

open Classical in
/-- A heavy centre without a pile has two units next to it. -/
theorem Heavy.units {f : V} (h : Heavy G B f) (b : B f ≤ 1) : 2 ≤ total G.verts (fun v => if G.adj v f then B v / 2 else 0) := by
  obtain ⟨W,le,m,d,sup⟩ := h
  have wf : W f = 0 := Nat.eq_zero_of_not_pos fun q => by have := (sup f q).1; omega
  have big := deliver_mass d
  apply Classical.byContradiction; intro no
  obtain ⟨a,ha⟩ : ∃ a, 0 < W a := Classical.byContradiction fun q => by
    have : mass G W = 0 := total_zero_of_all_zero fun v _ => Nat.eq_zero_of_not_pos fun k => q ⟨v,k⟩
    omega
  have adj : ∀ v, 0 < W v → 2 ≤ B v ∧ G.adj v f := fun v hv => ⟨(sup v hv).1,(sup v hv).2.resolve_right fun q => by rw [q,wf] at hv; omega⟩
  have only : ∀ v, 0 < W v → v = a := fun v hv => Classical.byContradiction fun ne => by
    have h1 := total_le_total (xs:=G.verts) (f:=fun x => (if x = v then 1 else 0) + if x = a then 1 else 0) (g:=fun v => if G.adj v f then B v / 2 else 0) fun x _ => by
      by_cases xv : x = v
      · subst xv; have := adj x hv; rw [if_pos rfl,if_neg ne,if_pos this.2]; omega
      · by_cases xa : x = a
        · subst xa; have := adj x ha; rw [if_neg xv,if_pos rfl,if_pos this.2]; omega
        · rw [if_neg xv,if_neg xa]; exact Nat.zero_le _
    rw [total_add,total_ite_eq G.nodup (G.complete v),total_ite_eq G.nodup (G.complete a)] at h1; omega
  have h2 : mass G W ≤ W a := by
    rw [← total_ite_eq G.nodup (G.complete a) (W a)]
    refine total_le_total fun v _ => ?_
    by_cases va : v = a
    · rw [if_pos va,va]; exact Nat.le_refl _
    · rw [if_neg va]; exact Nat.le_of_not_lt fun q => va (only v q)
  have h3 := le_total_of_mem (f:=fun v => if G.adj v f then B v / 2 else 0) (G.complete a)
  rw [if_pos (adj a ha).2] at h3
  have := le a
  omega

open Classical in
/-- The 4-2 split gives a `Quad`. -/
theorem SixLoss.no_quad {c : Connected G} (L : SixLoss G c r A B) {e f w z : V} {τ σ : V → Nat} (N : Nm r e f w z) (ew : G.adj e w) (wr : G.adj w r) (fz : G.adj f z) (zr : G.adj z r)
    (odd : ∀ v, Op r [e,f,w,z] v → B v % 2 = 1) (le : ∀ v, 2 * τ v + 2 * σ v ≤ B v)
    (te : ∀ v, τ v ≠ 0 → Op r [e,f,w,z] v ∧ G.adj v e) (so : ∀ v, σ v ≠ 0 → v = f ∨ Op r [e,f,w,z] v) (tt : total G.verts τ = 4) (ts : total G.verts σ = 2)
    (fills : (∀ v, σ v ≠ 0 → v = f ∨ G.adj v f) ∨ 1 ≤ σ f) : False :=
  Quad.false (G:=G) (r:=r) (A:=A) (e:=e) (f:=f) (w:=w) (z:=z) (τ:=τ) (σ:=σ) ⟨N,L.price ▸ L.s.up,St.into L.s.bad (fun v o => by
      have := le v; have := odd v o; exact ⟨by omega,fun _ => by omega⟩) (Nm.all N (by simp [ct,N.er.symm,N.fr.symm,N.wr.symm,N.zr.symm]) (by simp [ct])
        (by have := le f; simp [ct,N.ef.symm]; omega) (by simp [ct,N.ew.symm,N.fw.symm]) (by simp [ct,N.ez.symm,N.fz.symm,N.wz.symm])),
    ew,wr,fz,zr,te,so,tt,ts,fills⟩

open Classical in
/-- **A loss with six pairs and two near centres has one door.** -/
theorem SixLoss.two_doors {c : Connected G} (L : SixLoss G c r A B) (k : IsKConnected G 2) {e f w z : V} (C : TwoCentres G r B e f) (ce : Close G r e) (cf : Close G r f)
    (he : Heavy G B e) (hf : Heavy G B f) (er : ¬ G.adj e r) (fr : ¬ G.adj f r) (ew : G.adj e w) (wr : G.adj w r) (bw : B w = 0)
    (fz : G.adj f z) (zr : G.adj z r) (bz : B z = 0) : w = z := Classical.byContradiction fun wz => by
  have N : Nm r e f w z := ⟨C.er,C.fr,adj_ne wr,adj_ne zr,C.ne,adj_ne ew,fun q => er (q ▸ zr),fun q => fr (q ▸ wr),adj_ne fz,wz⟩
  have N' : Nm r f e z w := ⟨N.fr,N.er,N.zr,N.wr,N.ef.symm,N.fz,N.fw,N.ez,N.ew,N.wz.symm⟩
  have odd := near_odd L.five (by rw [L.s.br]) C.ee C.ef (by rw [bw]) (by rw [bz]) N.er N.fr N.wr N.zr N.ef N.ew N.ez N.fw N.fz N.wz
  have odd' : ∀ v, Op r [f,e,z,w] v → B v % 2 = 1 := fun v h => odd v (Nm.iff.2 (by have := Nm.iff.1 h; grind))
  have six : total G.verts (fun v => B v / 2) = 6 := L.six
  -- a unit off the centres sits on an open site
  have site : ∀ v, 1 ≤ B v / 2 → v ≠ e → v ≠ f → Op r [e,f,w,z] v ∧ (G.adj v e ∨ G.adj v f) := fun v h ve vf => by
    refine ⟨Nm.iff.2 ⟨fun q => ?_,ve,vf,fun q => ?_,fun q => ?_⟩,((sixLoss_pair_near_centre L C (by omega)).resolve_left ve).resolve_left vf⟩
    · rw [q,L.s.br] at h; omega
    · rw [q,bw] at h; omega
    · rw [q,bz] at h; omega
  -- a pile on `f` leaves four units next to `e` only
  have piled : ∀ {e f w z : V}, TwoCentres G r B e f → Close G r e → Close G r f → Nm r e f w z → G.adj e w → G.adj w r → G.adj f z → G.adj z r →
      (∀ v, Op r [e,f,w,z] v → B v % 2 = 1) → (∀ v, 1 ≤ B v / 2 → v ≠ e → v ≠ f → Op r [e,f,w,z] v ∧ (G.adj v e ∨ G.adj v f)) → 2 ≤ B f → False := by
    intro e f w z C ce cf N ew wr fz zr odd site bf
    have be : B e = 0 := by have := near_not_both_piles L C ce cf; have := C.ee; omega
    obtain ⟨f2,cap⟩ := near_even_pile_cap L C.fr C.ef cf
    have cap := cap bf
    have ef := total_ite_eq G.nodup (G.complete f) 1
    have cnt : 4 ≤ total G.verts (fun v => if (v ≠ f ∧ ¬ G.adj v f) then B v / 2 else 0) := by
      have : total G.verts (fun v => B v / 2) ≤ total G.verts (fun v => (if v = f then 1 else 0) + ((if 2 ≤ B v ∧ G.adj v f then B v / 2 else 0) +
          if (v ≠ f ∧ ¬ G.adj v f) then B v / 2 else 0)) := total_le_total fun v _ => by
        by_cases vf : v = f
        · subst vf; rw [if_pos rfl]; omega
        · by_cases a : G.adj v f
          · by_cases b : 2 ≤ B v
            · simp [vf,a,b]
            · simp [vf,a,b]; omega
          · simp [vf,a]
      rw [total_add,total_add,ef] at this
      have : total G.verts (fun v => B v / 2) = 6 := L.six
      omega
    obtain ⟨τ,tl,t0,tt⟩ := pickD (G:=G) (F:=fun v => v ≠ f ∧ ¬ G.adj v f) (u:=fun v => B v / 2) 4 cnt
    have te : ∀ v, τ v ≠ 0 → Op r [e,f,w,z] v ∧ G.adj v e := fun v h => by
      have a : v ≠ f ∧ ¬ G.adj v f := Classical.byContradiction fun q => h (t0 v q)
      have b := tl v
      have ve : v ≠ e := fun q => by rw [q,be] at b; rw [q] at h; omega
      obtain ⟨o,q⟩ := site v (by omega) ve a.1
      exact ⟨o,q.resolve_right a.2⟩
    have ts : total G.verts (fun v => B v / 2 - τ v) = 2 := by
      have h := total_add G.verts τ (fun v => B v / 2 - τ v)
      have k : total G.verts (fun v => τ v + (B v / 2 - τ v)) = total G.verts (fun v => B v / 2) := total_congr fun v _ => by have := tl v; omega
      have : total G.verts (fun v => B v / 2) = 6 := L.six
      omega
    have tf : τ f = 0 := t0 f fun q => q.1 rfl
    refine L.no_quad N ew wr fz zr odd (τ:=τ) (σ:=fun v => B v / 2 - τ v) (fun v => by have := tl v; omega) te (fun v h => ?_) tt ts (.inr (by omega))
    by_cases vf : v = f
    · exact .inl vf
    · exact .inr (site v (by omega) (fun q => by rw [q,be] at h; omega) vf).1
  by_cases bf : 2 ≤ B f
  · exact piled C ce cf N ew wr fz zr odd site bf
  by_cases be : 2 ≤ B e
  · exact piled C.symm cf ce N' fz zr ew wr odd' (fun v h a b => by
      obtain ⟨o,q⟩ := site v h b a
      exact ⟨Nm.iff.2 (by have := Nm.iff.1 o; grind),q.symm⟩) be
  have off : ∀ v, B v / 2 ≠ 0 → v ≠ e ∧ v ≠ f := fun v h => ⟨fun q => by rw [q] at h; omega,fun q => by rw [q] at h; omega⟩
  obtain ⟨τ,σ,sum,te,sf,cases'⟩ := split_units (G:=G) (u:=fun v => B v / 2) (P:=fun v => G.adj v e) (Q:=fun v => G.adj v f)
    (fun v h => (site v (by omega) (off v h).1 (off v h).2).2) six (he.units (by omega)) (hf.units (by omega))
  have open' : ∀ v, τ v ≠ 0 ∨ σ v ≠ 0 → Op r [e,f,w,z] v := fun v h => by
    have h1 := sum v
    have h2 : B v / 2 ≠ 0 := by omega
    exact (site v (by omega) (off v h2).1 (off v h2).2).1
  have le : ∀ v, 2 * τ v + 2 * σ v ≤ B v := fun v => by have := sum v; omega
  rcases cases' with ⟨tt,ts⟩ | ⟨tt,ts⟩ | ⟨tt,ts,priv⟩
  · exact L.no_quad N ew wr fz zr odd le (fun v h => ⟨open' v (.inl h),te v h⟩) (fun v h => .inr (open' v (.inr h))) tt ts (.inl fun v h => .inr (sf v h))
  · exact L.no_quad N' fz zr ew wr odd' (τ:=σ) (σ:=τ) (fun v => by have := le v; omega) (fun v h => ⟨Nm.iff.2 (by have := Nm.iff.1 (open' v (.inr h)); grind),sf v h⟩)
      (fun v h => .inr (Nm.iff.2 (by have := Nm.iff.1 (open' v (.inl h)); grind))) ts tt (.inl fun v h => .inr (te v h))
  · exact L.no_three_split k C er fr ew wr bw fz zr bz wz ⟨τ,σ,le,fun v h => ⟨te v h,odd v (open' v (.inl h))⟩,fun v h => ⟨sf v h,odd v (open' v (.inr h))⟩,tt,ts,priv⟩
end Seven
#print axioms Seven.SixLoss.two_doors
