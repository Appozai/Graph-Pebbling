import SevenRootLane
import SevenFarOne

/-! # `FarLeft 1` when `e` is joined to the root by odd sites: no loss
    `second_feeder`: if `f` is empty, a pair next to `e` also touches `f`.
    `one_joined`: with a root lane from `e` no pair reaches `g`; fill `f` if it is empty; then one site cuts `f` and a near pair off `h`, and
    this contradicts the gate count at `f` or at that pair. With `one_big_f`, weight one is left only with `f` empty and `e` not joined. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- A walk that ends off the root lanes stays off them. -/
theorem snor {P : V → Prop} {a b : V} (nr : ¬ Way G (fun v => B v % 2 = 1) r b) (w : Way G (fun v => B v % 2 = 1 ∧ P v) a b) :
    Way G (fun v => (B v % 2 = 1 ∧ ¬ Way G (fun v => B v % 2 = 1) r v) ∧ P v) a b :=
  (Way.keep2 w).mono fun _ k => ⟨⟨k.1.1,fun q => nr (way_join (k.2.rev.mono fun _ m => m.1) k.1.1 q)⟩,k.1.2⟩

namespace FarCtx
variable {c : Connected G} {e f g h : V}

theorem second_feeder (ctx : FarCtx G c r A B e f g h) {x0 y : V} (O : One G r B e f h x0 y) (bf : B f = 0) :
    ∃ t0, Ne G B e t0 ∧ G.adj t0 f := by
  apply Classical.byContradiction; intro no
  obtain ⟨W0,leW0,mW0,⟨E,p,ef2⟩,supp0⟩ := ctx.hf
  have only : ∀ v, 0 < W0 v → v = x0 := fun v pos => by
    obtain ⟨pv,vf⟩ := supp0 v pos
    have vf' : G.adj v f := vf.resolve_right fun q => by rw [q,bf] at pv; omega
    have ve : v ≠ e := fun q => by rw [q,ctx.be0] at pv; omega
    refine O.sole v ⟨pv,fun a => no ⟨v,⟨pv,a⟩,vf'⟩,ve⟩
  have m3 : mass G W0 ≤ 3 := by
    have h := total_le_total (xs:=G.verts) (f:=W0) (g:=fun v => if v = x0 then 3 else 0) fun v _ => by
      by_cases vx : v = x0
      · rw [if_pos vx]; have := leW0 v; rw [vx] at this ⊢; rw [O.b0] at this; exact this
      · rw [if_neg vx]; exact Nat.le_of_not_lt fun q => vx (only v q)
    rwa [total_ite_eq G.nodup (G.complete x0) 3] at h
  have a := arrive f p
  have w0 : W0 f = 0 := by have := leW0 f; omega
  have e2 : 2 ≤ mass G E := Nat.le_trans ef2 (le_total_of_mem (G.complete f))
  omega

open Classical in
/-- **With `e` joined to the root, weight one is no loss.** -/
theorem one_joined (ctx : FarCtx G c r A B e f g h) {x0 y : V} (O : One G r B e f h x0 y)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (weR : Way G (fun v => B v % 2 = 1) r e) : False := by
  have br := ctx.L.s.br
  have be := ctx.be0
  have ef := ctx.C.ef
  have x0f : x0 ≠ f := adj_ne O.xf
  have ox0 : B x0 % 2 = 1 := by rw [O.b0]
  have nx0 : ¬ Ne G B e x0 := fun k => O.a0.2.1 k.2
  have yf : y ≠ f := fun q => by have := O.by1; rw [q] at this; omega
  have off : ∀ {x z}, 2 ≤ B x → B z = 0 → x ≠ z := fun px z q => by rw [q,z] at px; omega
  obtain ⟨cR,cRe,cRr,nR⟩ := e_single_root_cut ctx.L.s.bad br ctx.C.er be (F:=Ne G B e) (fun t ht => ⟨ht.2,off ht.1 br⟩)
    (Nat.le_trans (by omega : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 else 0)) (Nat.le_of_eq (tot_eq _ _ fun _ _ => rfl)))
  have noe : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ cR) r e := fun w => nR (w.mono fun v k =>
    ⟨k.1,fun q => by have := k.1; rw [q,br] at this; omega,k.2⟩)
  -- the units next to `e` that one pair leaves
  have left4 : ∀ x, 4 ≤ total G.verts (fun t => if Ne G B e t then (if t = x then B t - 2 else B t) / 2 else 0) := fun x => by
    have k := less_one (G:=G) (B:=B) (F:=Ne G B e) (W:=single x 1) (x:=x) (fun t q => if_neg q) (Nat.le_of_eq (if_pos rfl))
    have k' : total G.verts (fun t => if Ne G B e t then B t / 2 - single x 1 t else 0) =
        total G.verts (fun t => if Ne G B e t then (if t = x then B t - 2 else B t) / 2 else 0) := tot_eq _ _ fun t ht => by
      by_cases tx : t = x
      · simp only [single,if_pos tx]; omega
      · simp only [single,if_neg tx]; omega
    omega
  -- no pair reaches `g`
  have no_g : ∀ {x}, 2 ≤ B x → ¬ Way G (fun v => B v % 2 = 1) r x → ¬ Way G (fun v => B v % 2 = 1) g x := fun {x} px nr w =>
    ctx.no_e_R_and_pair_g px (off px be) (off px ctx.bg0) (off px br)
      (Nat.le_trans (left4 x) (Nat.le_of_eq (tot_eq _ _ fun _ _ => rfl))) nr w weR
  -- the end of both cases: one site for `f` and a pair `t`
  have fin : ∀ t z, t ≠ f → 2 ≤ B t → B t % 2 = 1 → ¬ Way G (fun v => B v % 2 = 1) g f →
      (z ≠ f → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h f) → (z ≠ t → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h t) → False :=
    fun t z tf pt ot fg hf ht => by
      by_cases zf : z = f
      · subst zf
        refine ctx.one_gate noe (.inl ot) (ctx.one_nr w5 pt ot) tf.symm (fun p => ?_) (fun p => ?_)
        · rcases split_f (P:=fun v => v ≠ z) p with q | q
          · exact no_g pt (ctx.one_nr w5 pt ot) (q.mono fun _ k => k.1)
          · exact q.1 rfl
        · rcases split_f (P:=fun v => v ≠ z) p with q | q
          · exact ht tf.symm q
          · exact q.1 rfl
      · refine ctx.one_gate noe (.inr rfl) ctx.no_f_R zf (fun p => ?_) (fun p => ?_)
        · rcases split_f (P:=fun v => v ≠ z) p with q | q
          · exact fg (q.mono fun _ k => k.1)
          · exact fg (q.2.mono fun _ k => k.1)
        · rcases split_f (P:=fun v => v ≠ z) p with q | q
          · exact hf zf q
          · exact hf zf q.2
  by_cases bf : 2 ≤ B f
  · have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 - addBoard (single x0 1) (single f 1) t else 0) :=
      Nat.le_trans (left4 f) (Nat.le_of_eq (tot_eq _ _ fun t ht => by
        have tx : t ≠ x0 := fun q => nx0 (q ▸ ht)
        by_cases tf : t = f
        · simp only [addBoard,single,if_neg tx,if_pos tf]; omega
        · simp only [addBoard,single,if_neg tx,if_neg tf]; omega))
    obtain ⟨z,z0,zf⟩ := ctx.door_cut (w:=h) (.inr ⟨rfl,O.hr⟩) x0f O.a0.1 bf rem4
    exact fin x0 z x0f O.a0.1 ox0 (no_g bf ctx.no_f_R) zf z0
  · have bf0 : B f = 0 := by omega
    obtain ⟨t0,n0,t0f⟩ := ctx.second_feeder O bf0
    have t0x : t0 ≠ x0 := fun q => nx0 (q ▸ n0)
    have t0f' : t0 ≠ f := adj_ne t0f
    -- fill `f` by one unit of `x0` and one of `t0`
    let C : Board V := hop B x0 f
    have Cf : C f = 1 := by simp only [C,hop,if_neg x0f.symm,if_true,bf0]
    have Cx : C x0 = 1 := by simp only [C,hop,if_true,O.b0]
    have Co : ∀ v, v ≠ x0 → v ≠ f → C v = B v := fun v a b => by simp only [C,hop,if_neg a,if_neg b]
    let D : Board V := hop C t0 f
    have Df : D f = 2 := by simp only [D,hop,if_neg t0f'.symm,if_true,Cf]
    have Dt : D t0 = B t0 - 2 := by simp only [D,hop,if_true]; rw [Co t0 t0x t0f']
    have Dx : D x0 = 1 := by simp only [D,hop,if_neg t0x.symm,if_neg x0f,Cx]
    have Do : ∀ v, v ≠ x0 → v ≠ f → v ≠ t0 → D v = B v := fun v a b d => by
      simp only [D,hop,if_neg d,if_neg b]; exact Co v a b
    have lD : ¬ Solves (Cart G K2Graph) (two A D) (r,0) := fun s =>
      ctx.L.s.bad (hop1 O.xf O.a0.1 (hop1 t0f (by show 2 ≤ C t0; rw [Co t0 t0x t0f']; exact n0.1) s))
    have odd : ∀ v, D v % 2 = B v % 2 := fun v => by
      by_cases a : v = x0
      · rw [a,Dx,O.b0]
      · by_cases b : v = f
        · rw [b,Df,bf0]
        · by_cases d : v = t0
          · rw [d,Dt]; have := n0.1; omega
          · rw [Do v a b d]
    have wD : ∀ {P : V → Prop} {a b}, Way G (fun v => D v % 2 = 1 ∧ P v) a b ↔ Way G (fun v => B v % 2 = 1 ∧ P v) a b := fun {P a b} =>
      ⟨fun w => w.mono fun v k => ⟨by rw [← odd v]; exact k.1,k.2⟩,fun w => w.mono fun v k => ⟨by rw [odd v]; exact k.1,k.2⟩⟩
    have wD' : ∀ {a b}, Way G (fun v => D v % 2 = 1) a b → Way G (fun v => B v % 2 = 1) a b := fun w => w.mono fun v k => by rw [← odd v]; exact k
    have Dr : D r = 0 := by rw [Do r (off O.a0.1 br).symm ctx.C.fr.symm (off n0.1 br).symm,br]
    have De : D e = 0 := by rw [Do e (off O.a0.1 be).symm ctx.C.ne (off n0.1 be).symm,be]
    have Dg : D g = 0 := by rw [Do g (off O.a0.1 ctx.bg0).symm ctx.gf (off n0.1 ctx.bg0).symm,ctx.bg0]
    have Dh : D h = 0 := by rw [Do h (off O.a0.1 ctx.bh0).symm ctx.hf_ne (off n0.1 ctx.bh0).symm,ctx.bh0]
    have wDR : Way G (fun v => D v % 2 = 1) r e := weR.mono fun v k => by rw [odd v]; exact k
    -- four units stay next to `e`
    have nf : ¬ Ne G B e f := fun k => by have := k.1; omega
    have D4 : 4 ≤ total G.verts (fun t => if Ne G B e t then D t / 2 else 0) :=
      Nat.le_trans (left4 t0) (Nat.le_of_eq (tot_eq _ _ fun t ht => by
        have tx : t ≠ x0 := fun q => nx0 (q ▸ ht)
        have tf : t ≠ f := fun q => nf (q ▸ ht)
        by_cases t1 : t = t0
        · rw [if_pos t1,t1,Dt]
        · rw [if_neg t1,Do t tx tf t1]))
    have hF : ∀ w, B w = 0 → ∀ t, Ne G B e t → G.adj t e ∧ t ≠ w ∧ t ≠ r ∧ ¬ Way G (fun v => D v % 2 = 1) r t := fun w bw t ht =>
      ⟨ht.2,off ht.1 bw,off ht.1 br,fun q => ctx.one_nr w5 ht.1 (Classical.byContradiction fun ev => by
        rcases ctx.even_cases t (by omega) with k | k | k | k | k
        · exact off ht.1 br k
        · exact off ht.1 be k
        · exact off ht.1 bf0 k
        · exact off ht.1 ctx.bg0 k
        · exact off ht.1 ctx.bh0 k) (wD' q)⟩
    have nrD : ∀ {v}, v = f ∨ Ne G B e v → ¬ Way G (fun v => D v % 2 = 1) r v := fun {v} q => by
      rcases q with q | q
      · rw [q]; exact fun w => ctx.no_f_R (wD' w)
      · exact (hF r br v q).2.2.2
    have hP : ∀ v, (B v % 2 = 1 ∧ ¬ Way G (fun v => B v % 2 = 1) r v) → D v % 2 = 1 ∧ ¬ Way G (fun v => D v % 2 = 1) r v :=
      fun v k => ⟨by rw [odd v]; exact k.1,fun w => k.2 (wD' w)⟩
    -- `f` does not reach `g`
    have fg : ¬ Way G (fun v => B v % 2 = 1) g f := fun w => by
      refine no_way_of_no_flow (S:=fun v => B v % 2 = 1 ∧ ¬ Way G (fun v => B v % 2 = 1) r v) ctx.gf.symm (fun m madj mstop mhit mbal => ?_)
        ((snor (P:=fun _ => True) ctx.no_f_R (w.mono fun _ k => ⟨k,trivial⟩)).mono fun _ k => k.1)
      refine door_flow_eR lD Dr ctx.C.er ctx.ner ctx.gr De Dg (adj_ne ctx.eg) wDR (k:=1) (.inr ctx.eg) (hF g ctx.bg0) (sup:=single f 1)
        (fun v => ?_) (fun v pos => ?_) (Pass:=fun v => (B v % 2 = 1 ∧ ¬ Way G (fun v => B v % 2 = 1) r v) ∧ v ≠ f)
        (fun v k => ⟨(hP v k.1).1,if_neg k.2,(hP v k.1).2⟩) ?_ madj mstop (by omega) mbal
      · by_cases q : v = f
        · simp only [single,if_pos q]; rw [q,Df]; exact Nat.le_refl _
        · simp only [single,if_neg q]; exact Nat.zero_le _
      · by_cases q : v = f
        · exact nrD (.inl q)
        · simp only [single,if_neg q] at pos; omega
      · refine Nat.le_trans D4 (Nat.le_of_eq (tot_eq _ _ fun t ht => ?_))
        have tf : t ≠ f := fun q => nf (q ▸ ht)
        simp only [single,if_neg tf]; omega
    obtain ⟨t,nt,pt⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=fun t => D t / 2) (by omega)
    have tf : t ≠ f := fun q => nf (q ▸ nt)
    have ot : B t % 2 = 1 := Classical.byContradiction fun ev => by
      rcases ctx.even_cases t (by omega) with k | k | k | k | k
      · exact off nt.1 br k
      · exact off nt.1 be k
      · exact off nt.1 bf0 k
      · exact off nt.1 ctx.bg0 k
      · exact off nt.1 ctx.bh0 k
    obtain ⟨z,zf,zt⟩ := cut_of_no_flow (G:=G) (S:=fun v => B v % 2 = 1 ∧ ¬ Way G (fun v => B v % 2 = 1) r v) (w:=h) tf.symm ctx.hf_ne.symm
      (off nt.1 ctx.bh0) fun m madj mstop mhit mbal => by
      refine door_flow_eR lD Dr ctx.C.er ctx.ner O.hr De Dh ctx.he_ne.symm wDR (k:=0) (.inl rfl) (hF h ctx.bh0)
        (sup:=addBoard (single f 1) (single t 1))
        (fun v => ?_) (fun v pos => ?_) (Pass:=fun v => (B v % 2 = 1 ∧ ¬ Way G (fun v => B v % 2 = 1) r v) ∧ v ≠ f ∧ v ≠ t)
        (fun v k => ⟨(hP v k.1).1,by simp only [addBoard,single,if_neg k.2.1,if_neg k.2.2],(hP v k.1).2⟩) ?_ madj mstop (by omega) mbal
      · by_cases q : v = f
        · have qt : v ≠ t := fun k => tf (k.symm.trans q)
          simp only [addBoard,single,if_pos q,if_neg qt]; rw [q,Df]; exact Nat.le_refl _
        · by_cases qt : v = t
          · simp only [addBoard,single,if_neg q,if_pos qt]; rw [qt]; omega
          · simp only [addBoard,single,if_neg q,if_neg qt]; exact Nat.zero_le _
      · by_cases q : v = f
        · exact nrD (.inl q)
        · by_cases qt : v = t
          · exact nrD (.inr (qt ▸ nt))
          · simp only [addBoard,single,if_neg q,if_neg qt] at pos; omega
      · have k := less_one (G:=G) (B:=D) (F:=Ne G B e) (W:=single t 1) (x:=t) (fun u q => if_neg q) (Nat.le_of_eq (if_pos rfl))
        have k' : total G.verts (fun u => if Ne G B e u then D u / 2 - single t 1 u else 0) =
            total G.verts (fun u => if Ne G B e u then D u / 2 - addBoard (single f 1) (single t 1) u else 0) := tot_eq _ _ fun u hu => by
          have uf : u ≠ f := fun q => nf (q ▸ hu)
          simp only [addBoard,single,if_neg uf,Nat.zero_add]
        omega
    refine fin t z tf nt.1 ot fg (fun n w => zf n ?_) (fun n w => zt n ?_)
    · exact snor (P:=fun v => v ≠ z) ctx.no_f_R w
    · exact snor (P:=fun v => v ≠ z) (ctx.one_nr w5 nt.1 ot) w
end FarCtx
end Seven
#print axioms Seven.FarCtx.second_feeder
#print axioms Seven.FarCtx.one_joined
