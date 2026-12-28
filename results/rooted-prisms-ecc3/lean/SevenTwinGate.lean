import SevenNearRest

/-! # The price for two units
    `twin_gate`: let every board of `n` pebbles win and let `Z` be at most three sites without the root. Put two units `s` anywhere, nothing else on `Z`, one pebble on
    every other site. Then one unit walks to the root off `Z`, or some `z` in `Z` has a way to the root off `Z` and both units reach `z` off `Z` disjointly
    (`NoCut`: no region with fewer than two exits). `common_gate` is the same for three units on one site and five sites. The proof counts losses along a flow. -/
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
/-- What enters a region is what leaves it and what crosses into it. -/
theorem region_bal (m : Arcs V) (U : V → Prop) : total G.verts (fun v => if U v then into G m v else 0) ≤
    total G.verts (fun v => if U v then outOf G m v else 0) + total G.verts (fun v => if U v then total G.verts (fun u => if U u then 0 else m u v) else 0) := by
  have h1 : total G.verts (fun v => if U v then into G m v else 0) =
      total G.verts (fun v => total G.verts (fun u => if U v ∧ U u then m u v else 0)) + total G.verts (fun v => if U v then total G.verts (fun u => if U u then 0 else m u v) else 0) := by
    rw [← total_add]
    refine total_congr fun v _ => ?_
    by_cases uv : U v
    · rw [if_pos uv,if_pos uv]; unfold into; rw [← total_add]
      refine total_congr fun u _ => ?_
      by_cases uu : U u <;> simp [uv,uu]
    · rw [if_neg uv,if_neg uv,total_zero_of_all_zero fun u _ => if_neg fun q => uv q.1]
  have h2 : total G.verts (fun v => total G.verts (fun u => if U v ∧ U u then m u v else 0)) ≤ total G.verts (fun u => if U u then outOf G m u else 0) := by
    rw [total_swap]
    refine total_le_total fun u _ => ?_
    by_cases uu : U u
    · rw [if_pos uu]; unfold outOf; exact total_le_total fun v _ => by split <;> omega
    · rw [if_neg uu,total_zero_of_all_zero fun v _ => if_neg fun q => uu q.2]; exact Nat.le_refl _
  omega

open Classical in
/-- The region count for a flow with supply `s` and losses `L`. -/
theorem region_flow {m : Arcs V} {s L : V → Nat} (out0 : outOf G m r = 0) (loss : ∀ v, v ≠ r → outOf G m v + L v ≤ into G m v + s v) (l0 : L r = 0)
    {U : V → Prop} (ur : U r) : into G m r + total G.verts (fun v => if U v then L v else 0) ≤
      total G.verts (fun v => if U v then s v else 0) + total G.verts (fun v => if U v then total G.verts (fun u => if U u then 0 else m u v) else 0) := by
  have h := region_bal (G:=G) m U
  have e := total_ite_eq G.nodup (G.complete r) (into G m r)
  have k : total G.verts (fun v => (if v = r then into G m r else 0) + ((if U v then L v else 0) + if U v then outOf G m v else 0)) ≤
      total G.verts (fun v => (if U v then s v else 0) + if U v then into G m v else 0) := total_le_total fun v _ => by
    by_cases vr : v = r
    · subst vr; simp only [if_pos ur,if_true]; omega
    · rw [if_neg vr]; have := loss v vr
      by_cases uv : U v
      · simp only [if_pos uv]; omega
      · simp only [if_neg uv]; omega
  rw [total_add,total_add,total_add] at k
  omega

open Classical in
/-- Both units reach `z` through `P`, one pebble to a site: no region without `z` holds units and has fewer than two exits. -/
def NoCut (G : Graph V) (P : V → Prop) (s : V → Nat) (z : V) : Prop :=
  ∀ R D0 : V → Prop, ¬ R z → (∀ v, D0 v → P v ∧ ¬ R v) → (∀ x, s x ≠ 0 → R x → ¬ Way G (fun v => P v ∧ ¬ D0 v) z x) →
    2 ≤ total G.verts (fun v => if ¬ R v then s v else 0) + sites G D0

open Classical in
/-- **The price for two units.** -/
theorem twin_gate (up : HasRootedUpper G r 1 G.order) {Z : V → Prop} (zr : ¬ Z r) (few : sites G Z ≤ 3) {s : V → Nat} (sr : s r = 0) (two : total G.verts s = 2) :
    (∃ x, s x ≠ 0 ∧ Way G (fun v => v ≠ r ∧ ¬ Z v) r x) ∨
    ∃ z, Z z ∧ s z = 0 ∧ Way G (fun v => v ≠ r ∧ ¬ Z v) r z ∧ NoCut G (fun v => v ≠ r ∧ ¬ Z v) s z := by
  by_cases dir : ∃ x, s x ≠ 0 ∧ Way G (fun v => v ≠ r ∧ ¬ Z v) r x
  · exact .inl dir
  right
  -- the test board
  let C : Board V := fun v => (if v = r ∨ Z v then 0 else 1) + 2 * s v
  have ma : G.order ≤ mass G C := by
    have h1 : sites G (fun v => v = r ∨ Z v) ≤ 1 + sites G Z := by
      rw [sites_drop (G:=G) (p:=fun v => v = r ∨ Z v) (a:=r) (.inl rfl)]
      exact Nat.add_le_add_left (sites_mono fun v h => h.1.resolve_left h.2) 1
    have h2 : mass G C + sites G (fun v => v = r ∨ Z v) = G.order + 2 * total G.verts s := by
      unfold mass sites
      rw [← total_scale_left,← total_add,← total_one (G:=G),← total_add]
      refine total_congr fun v _ => ?_
      by_cases h : v = r ∨ Z v <;> simp [C,h] <;> omega
    omega
  obtain ⟨m,F⟩ := flow_of_win (up C ma)
  have out0 : outOf G m r = 0 := total_zero_of_all_zero fun b _ => F.stop b
  have hit : 1 ≤ into G m r := by have := F.hit; simp only [C,sr,true_or,if_true] at this; omega
  let L : V → Nat := fun v => if v = r then 0 else if 2 ≤ into G m v ∨ (1 ≤ into G m v ∧ Z v) then 1 else 0
  have l0 : L r = 0 := if_pos rfl
  have loss : ∀ v, v ≠ r → outOf G m v + L v ≤ into G m v + s v := fun v vr => by
    have b := F.bal v vr
    simp only [C,L,vr,false_or,if_false] at b ⊢
    by_cases zv : Z v
    · simp only [zv,if_true,and_true] at b ⊢; split <;> omega
    · simp only [zv,if_false,and_false,or_false] at b ⊢; split <;> omega
  have whole : into G m r + total G.verts L ≤ 2 := by
    have h := region_flow (G:=G) (U:=fun _ => True) out0 loss l0 trivial
    simp only [if_true] at h
    rw [total_zero_of_all_zero (xs:=G.verts) (f:=fun v => total G.verts fun u => 0) fun v _ => total_zero_of_all_zero fun u _ => rfl] at h
    change into G m r + total G.verts L ≤ total G.verts s + 0 at h
    omega
  have one : ∀ {a b}, L a ≠ 0 → L b ≠ 0 → a = b := fun {a b} ha hb => Classical.byContradiction fun ne => by
    have h := total_le_total (xs:=G.verts) (f:=fun v => (if v = a then 1 else 0) + if v = b then 1 else 0) (g:=L) fun v _ => by
      by_cases va : v = a
      · subst va; rw [if_pos rfl,if_neg ne]; omega
      · by_cases vb : v = b
        · subst vb; rw [if_pos rfl,if_neg va]; omega
        · rw [if_neg va,if_neg vb]; exact Nat.zero_le _
    rw [total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)] at h
    omega
  have lz : ∀ v, v ≠ r → Z v → 1 ≤ into G m v → L v ≠ 0 := fun v vr zv h => by simp only [L,if_neg vr,zv,and_true]; rw [if_pos (.inr h)]; omega
  have lp : ∀ v, v ≠ r → 2 ≤ into G m v → L v ≠ 0 := fun v vr h => by simp only [L,if_neg vr]; rw [if_pos (.inl h)]; omega
  have cross : ∀ (U : V → Prop) v, total G.verts (fun u => if U u then 0 else m u v) ≠ 0 → ∃ u, ¬ U u ∧ 0 < m u v := fun U v h =>
    Classical.byContradiction fun no => h (total_zero_of_all_zero fun u _ => by
      by_cases uu : U u
      · exact if_pos uu
      · rw [if_neg uu]; exact Nat.eq_zero_of_not_pos fun q => no ⟨u,uu,q⟩)
  have crossle : ∀ (U : V → Prop) v, total G.verts (fun u => if U u then 0 else m u v) ≤ into G m v := fun U v =>
    total_le_total fun u _ => by split <;> omega
  -- the sites the units reach
  obtain ⟨K,hK⟩ : ∃ K : V → Prop, ∀ v, K v ↔ ∃ x, s x ≠ 0 ∧ (v = x ∨ ((v ≠ r ∧ ¬ Z v) ∧ Way G (fun v => v ≠ r ∧ ¬ Z v) v x)) := ⟨_,fun _ => Iff.rfl⟩
  have kr : ¬ K r := fun h => by
    obtain ⟨x,sx,h | h⟩ := (hK r).1 h
    · exact sx (h ▸ sr)
    · exact h.1.1 rfl
  have knext : ∀ {u v}, K u → G.adj u v → K v ∨ (Z v ∧ v ≠ r) := fun {u v} ku uv => by
    obtain ⟨x,sx,h⟩ := (hK u).1 ku
    have w : Way G (fun v => v ≠ r ∧ ¬ Z v) v x := h.elim (fun q => .edge (q ▸ uv)) fun q => q.2.snoc q.1 uv
    have vr : v ≠ r := fun q => dir ⟨x,sx,q ▸ w⟩
    by_cases zv : Z v
    · exact .inr ⟨zv,vr⟩
    · exact .inl ((hK v).2 ⟨x,sx,.inr ⟨⟨vr,zv⟩,w⟩⟩)
  obtain ⟨N,hN⟩ : ∃ N : V → Prop, ∀ v, N v ↔ ¬ K v := ⟨_,fun _ => Iff.rfl⟩
  have nn : ∀ {v}, ¬ N v → K v := fun {v} h => Classical.byContradiction fun q => h ((hN v).2 q)
  obtain ⟨z,zz,zr',nk,z2,only⟩ : ∃ z, Z z ∧ z ≠ r ∧ ¬ K z ∧ 2 ≤ into G m z ∧ ∀ v, v ≠ z → L v = 0 := by
    have h := region_flow (G:=G) (U:=N) out0 loss l0 ((hN r).2 kr)
    rw [total_zero_of_all_zero (xs:=G.verts) (f:=fun v => if N v then s v else 0) fun v _ => by
      by_cases kv : N v
      · rw [if_pos kv]; exact Classical.byContradiction fun q => (hN v).1 kv ((hK v).2 ⟨v,q,.inl rfl⟩)
      · exact if_neg kv] at h
    obtain ⟨z,hz⟩ : ∃ z, (if N z then total G.verts (fun u => if N u then 0 else m u z) else 0) ≠ 0 := Classical.byContradiction fun no => by
      rw [total_zero_of_all_zero (xs:=G.verts) (f:=fun v => if N v then total G.verts (fun u => if N u then 0 else m u v) else 0) fun v _ =>
        Classical.byContradiction fun q => no ⟨v,q⟩] at h
      omega
    have kz : N z := Classical.byContradiction fun q => hz (if_neg q)
    rw [if_pos kz] at hz
    obtain ⟨u,ku,uz⟩ := cross N z hz
    have zz := (knext (nn ku) (F.adj u z uz)).resolve_left ((hN z).1 kz)
    have lz' := lz z zz.2 zz.1 (by have := crossle N z; omega)
    have only : ∀ v, v ≠ z → L v = 0 := fun v vz => Classical.byContradiction fun q => vz (one q lz')
    have c1 : total G.verts (fun v => if N v then total G.verts (fun u => if N u then 0 else m u v) else 0) ≤ into G m z := by
      have e := total_ite_eq G.nodup (G.complete z) (into G m z)
      refine Nat.le_trans (total_le_total fun v _ => ?_) (Nat.le_of_eq e)
      by_cases vz : v = z
      · subst vz; rw [if_pos rfl,if_pos kz]; exact crossle _ _
      · rw [if_neg vz]
        by_cases kv : N v
        · rw [if_pos kv]
          refine Nat.le_of_eq (Classical.byContradiction fun q => ?_)
          obtain ⟨u,ku,uv⟩ := cross N v q
          have zv := (knext (nn ku) (F.adj u v uv)).resolve_left ((hN v).1 kv)
          exact lz v zv.2 zv.1 (by have := le_into (G:=G) m u v; omega) (only v vz)
        · rw [if_neg kv]; exact Nat.le_refl _
    have c2 := le_total_of_mem (f:=fun v => if N v then L v else 0) (G.complete z)
    rw [if_pos kz] at c2
    exact ⟨z,zz.1,zz.2,(hN z).1 kz,by omega,only⟩
  have lz1 : 1 ≤ L z := by have := lp z zr' z2; omega
  have sz : s z = 0 := Classical.byContradiction fun q => nk ((hK z).2 ⟨z,q,.inl rfl⟩)
  have in0 : ∀ v, v ≠ z → v ≠ r → Z v → into G m v = 0 := fun v vz vr zv => Classical.byContradiction fun q => lz v vr zv (by omega) (only v vz)
  refine ⟨z,zz,sz,?_,?_⟩
  · -- from `z` to the root
    apply Classical.byContradiction; intro no
    obtain ⟨U,hU⟩ : ∃ U : V → Prop, ∀ v, U v ↔ v = r ∨ ((v ≠ r ∧ ¬ Z v) ∧ Way G (fun v => v ≠ r ∧ ¬ Z v) r v) := ⟨_,fun _ => Iff.rfl⟩
    have h := region_flow (G:=G) (U:=U) out0 loss l0 ((hU r).2 (.inl rfl))
    rw [total_zero_of_all_zero (xs:=G.verts) (f:=fun v => if U v then s v else 0) fun v _ => by
      by_cases uv : U v
      · rw [if_pos uv]
        rcases (hU v).1 uv with q | q
        · rw [q]; exact sr
        · exact Classical.byContradiction fun k => dir ⟨v,k,q.2⟩
      · exact if_neg uv] at h
    obtain ⟨v,hv⟩ : ∃ v, (if U v then total G.verts (fun u => if U u then 0 else m u v) else 0) ≠ 0 := Classical.byContradiction fun no => by
      rw [total_zero_of_all_zero (xs:=G.verts) (f:=fun v => if U v then total G.verts (fun u => if U u then 0 else m u v) else 0) fun v _ =>
        Classical.byContradiction fun q => no ⟨v,q⟩] at h
      omega
    have uv : U v := Classical.byContradiction fun q => hv (if_neg q)
    rw [if_pos uv] at hv
    obtain ⟨u,uu,q⟩ := cross U v hv
    have w : Way G (fun v => v ≠ r ∧ ¬ Z v) r u := ((hU v).1 uv).elim (fun k => .edge (k ▸ F.adj u v q)) fun k => .step (F.adj u v q) k.1 k.2
    have ur : u ≠ r := fun k => uu (k ▸ (hU r).2 (.inl rfl))
    have zu : Z u := Classical.byContradiction fun k => uu ((hU u).2 (.inr ⟨⟨ur,k⟩,w⟩))
    have uz : u ≠ z := fun k => no (k ▸ w)
    have := loss u ur; have := in0 u uz ur zu; have := le_out (G:=G) m u v
    exact dir ⟨u,by omega,w⟩
  · intro R D0 rz hD cut
    obtain ⟨R',hR⟩ : ∃ R' : V → Prop, ∀ v, R' v ↔ ∃ x, (s x ≠ 0 ∧ R x) ∧ (v = x ∨ (((v ≠ r ∧ ¬ Z v) ∧ ¬ D0 v) ∧ Way G (fun v => (v ≠ r ∧ ¬ Z v) ∧ ¬ D0 v) v x)) := ⟨_,fun _ => Iff.rfl⟩
    have r0 : ¬ R' r := fun h => by
      obtain ⟨x,sx,h | h⟩ := (hR r).1 h
      · exact sx.1 (h ▸ sr)
      · exact h.1.1.1 rfl
    have z0 : ¬ R' z := fun h => by
      obtain ⟨x,sx,h | h⟩ := (hR z).1 h
      · exact sx.1 (h ▸ sz)
      · exact h.1.1.2 zz
    obtain ⟨M,hM⟩ : ∃ M : V → Prop, ∀ v, M v ↔ ¬ R' v := ⟨_,fun _ => Iff.rfl⟩
    have mm : ∀ {v}, ¬ M v → R' v := fun {v} h => Classical.byContradiction fun q => h ((hM v).2 q)
    have h := region_flow (G:=G) (U:=M) out0 loss l0 ((hM r).2 r0)
    have c2 := le_total_of_mem (f:=fun v => if M v then L v else 0) (G.complete z)
    rw [if_pos ((hM z).2 z0)] at c2
    have hs : total G.verts (fun v => if M v then s v else 0) ≤ total G.verts (fun v => if ¬ R v then s v else 0) := total_le_total fun v _ => by
      by_cases sv : s v = 0
      · rw [sv]; split <;> split <;> omega
      · by_cases rv : R v
        · rw [if_neg fun q => (hM v).1 q ((hR v).2 ⟨v,⟨sv,rv⟩,.inl rfl⟩)]; exact Nat.zero_le _
        · rw [if_pos rv]; split <;> omega
    have hc : total G.verts (fun v => if M v then total G.verts (fun u => if M u then 0 else m u v) else 0) ≤ sites G D0 := by
      unfold sites
      refine total_le_total fun v _ => ?_
      by_cases rv : M v
      · rw [if_pos rv]
        by_cases q : total G.verts (fun u => if M u then 0 else m u v) = 0
        · rw [q]; exact Nat.zero_le _
        · obtain ⟨u,ru,k⟩ := cross M v q
          have uv := F.adj u v k
          obtain ⟨x,sx,h⟩ := (hR u).1 (mm ru)
          have w : Way G (fun v => (v ≠ r ∧ ¬ Z v) ∧ ¬ D0 v) v x := h.elim (fun q => .edge (q ▸ uv)) fun q => q.2.snoc q.1 uv
          have w' : Way G (fun v => v ≠ r ∧ ¬ Z v) v x := w.mono fun _ h => h.1
          have vr : v ≠ r := fun q => dir ⟨x,sx.1,by rw [q] at w'; exact w'⟩
          have vz : v ≠ z := fun q => cut x sx.1 sx.2 (q ▸ w)
          have zv : ¬ Z v := fun q => by have := in0 v vz vr q; have := le_into (G:=G) m u v; omega
          have dv : D0 v := Classical.byContradiction fun q => (hM v).1 rv ((hR v).2 ⟨x,sx,.inr ⟨⟨⟨vr,zv⟩,q⟩,w⟩⟩)
          rw [if_pos dv]
          have a := crossle M v
          have b : ¬ 2 ≤ into G m v := fun q => lp v vr q (only v vz)
          omega
      · rw [if_neg rv]; exact Nat.zero_le _
    omega
end Seven
#print axioms Seven.twin_gate
