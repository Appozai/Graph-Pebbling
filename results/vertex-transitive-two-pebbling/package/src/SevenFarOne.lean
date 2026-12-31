import SevenPassage

/-! # The far centre with one unit away from the near centre (`FarLeft 1`)
    `one_setup`: the only away pair `x0` holds three pebbles, touches `f`, and has a walk `x0 - y - h - r`; five units are at pairs next to `e`.
    `one_big_f`: no loss if `f` holds two pebbles or more and no odd walk joins `e` to the root. -/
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
namespace FarCtx
variable {c : Connected G} {e f g h : V}

/-- What weight one gives. -/
structure One (G : Graph V) (r : V) (B : Board V) (e f h x0 y : V) : Prop where
  b0 : B x0 = 3
  a0 : Away G B e x0
  xf : G.adj x0 f
  hr : G.adj h r
  neh : ¬ G.adj e h
  by1 : B y = 1
  xy : G.adj x0 y
  yh : G.adj y h
  sole : ∀ v, Away G B e v → v = x0

open Classical in
theorem one_setup (ctx : FarCtx G c r A B e f g h) (w1 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) = 1) :
    (∃ x0 y, One G r B e f h x0 y) ∧ total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5 := by
  constructor
  · obtain ⟨x0,ax,_⟩ := exists_of_total_pos (G:=G) (P:=Away G B e) (f:=fun x => B x / 2) (by omega)
    obtain ⟨ox,xf',xaf,hr,neh,y,by1,xy,yh⟩ := ctx.away_facts ax.1 ax.2.1 ax.2.2
    have le := le_total_of_mem (f:=fun x => if Away G B e x then B x / 2 else 0) (G.complete x0)
    rw [if_pos ax] at le
    have b0 : B x0 = 3 := by have := ax.1; omega
    refine ⟨x0,y,⟨b0,ax,xaf,hr,neh,by1,xy,yh,fun v av => Classical.byContradiction fun ne => ?_⟩⟩
    have two := total_le_total (xs:=G.verts) (f:=fun x => (if x = x0 then 1 else 0) + if x = v then 1 else 0)
      (g:=fun x => if Away G B e x then B x / 2 else 0) fun u _ => by
        by_cases u1 : u = x0
        · subst u1; simp only [if_true,if_neg (Ne.symm ne),if_pos ax]; omega
        · by_cases u2 : u = v
          · subst u2; simp only [if_neg u1,if_true,if_pos av]; have := av.1; omega
          · simp only [if_neg u1,if_neg u2]; exact Nat.zero_le _
    rw [total_add,total_ite_eq G.nodup (G.complete x0) 1,total_ite_eq G.nodup (G.complete v) 1] at two
    omega
  · have := ctx.w_e_eq
    have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
        total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) := total_congr fun t _ => ite_any _ _ _ _
    have eq2 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) =
        total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) := total_congr fun t _ => ite_any _ _ _ _
    omega

/-- Sums over the same sites agree when the terms do, whatever the decidability instances. -/
theorem tot_eq {xs : List V} {F : V → Prop} (i j : ∀ t, Decidable (F t)) {u v : V → Nat} (h : ∀ t, F t → u t = v t) :
    total xs (fun t => @ite Nat (F t) (i t) (u t) 0) = total xs (fun t => @ite Nat (F t) (j t) (v t) 0) :=
  total_congr fun t _ => by
    by_cases k : F t
    · rw [if_pos k,if_pos k,h t k]
    · rw [if_neg k,if_neg k]

open Classical in
/-- One unit taken at one site costs the near centre at most one. -/
theorem less_one {F : V → Prop} {W : V → Nat} {x : V} (off : ∀ t, t ≠ x → W t = 0) (at1 : W x ≤ 1) :
    total G.verts (fun t => if F t then B t / 2 else 0) ≤ total G.verts (fun t => if F t then B t / 2 - W t else 0) + 1 := by
  have one : total G.verts (fun t => if t = x then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete x) 1
  refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.le_of_eq one) _)
  rw [← total_add]
  refine total_le_total fun t _ => ?_
  by_cases ht : F t
  · rw [if_pos ht,if_pos ht]
    by_cases tx : t = x
    · rw [if_pos tx]; rw [tx]; omega
    · rw [if_neg tx,off t tx]; omega
  · rw [if_neg ht,if_neg ht]; exact Nat.zero_le _

open Classical in
/-- No odd pair is joined to the root by odd sites. -/
theorem one_nr (ctx : FarCtx G c r A B e f g h) (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5)
    {t : V} (pt : 2 ≤ B t) (ot : B t % 2 = 1) : ¬ Way G (fun v => B v % 2 = 1) r t := by
  refine ctx.no_root_way pt ot ?_
  have h := total_le_total (xs:=G.verts) (f:=fun u => if Ne G B e u then B u / 2 else 0)
    (g:=fun u => (if 2 ≤ B u ∧ G.adj u e then (if u = t then B u - 2 else B u) / 2 else 0) + if u = t then 1 else 0) fun u _ => by
      by_cases hu : Ne G B e u
      · have hu' : 2 ≤ B u ∧ G.adj u e := hu
        rw [if_pos hu,if_pos hu']
        by_cases ut : u = t
        · rw [if_pos ut,if_pos ut]; omega
        · rw [if_neg ut,if_neg ut]; omega
      · rw [if_neg hu]; exact Nat.zero_le _
  rw [total_add,total_ite_eq G.nodup (G.complete t) 1] at h
  omega

open Classical in
/-- **A full far centre is no loss.** -/
theorem one_big_f (ctx : FarCtx G c r A B e f g h) {x0 y : V} (O : One G r B e f h x0 y)
    (w5 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 5) (noe : ¬ Way G (fun v => B v % 2 = 1) r e) (bf : 2 ≤ B f) : False := by
  have br := ctx.L.s.br
  have ef := ctx.C.ef
  have x0f : x0 ≠ f := adj_ne O.xf
  have yf : y ≠ f := fun q => by have := O.by1; rw [q] at this; omega
  have nx0 : ¬ Ne G B e x0 := fun k => O.a0.2.1 k.2
  have ox0 : B x0 % 2 = 1 := by rw [O.b0]
  have nr0 := ctx.one_nr w5 O.a0.1 ox0
  have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 - addBoard (single x0 1) (single f 1) t else 0) := by
    have k := less_one (G:=G) (B:=B) (F:=Ne G B e) (W:=single f 1) (x:=f) (fun t q => if_neg q) (Nat.le_of_eq (if_pos rfl))
    have k' : total G.verts (fun t => if Ne G B e t then B t / 2 - single f 1 t else 0) =
        total G.verts (fun t => if Ne G B e t then B t / 2 - addBoard (single x0 1) (single f 1) t else 0) := total_congr fun t _ => by
      by_cases ht : Ne G B e t
      · have tx : t ≠ x0 := fun q => nx0 (q ▸ ht)
        rw [if_pos ht,if_pos ht]; simp only [addBoard,single,if_neg tx]; omega
      · rw [if_neg ht,if_neg ht]
    omega
  obtain ⟨cg,g0,gf⟩ := ctx.door_cut (w:=g) (.inl rfl) x0f O.a0.1 bf rem4
  obtain ⟨ch,h0,hf⟩ := ctx.door_cut (w:=h) (.inr ⟨rfl,O.hr⟩) x0f O.a0.1 bf rem4
  have hy : ∀ {z}, z ≠ y → Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h x0 := fun n => .step O.xy ⟨by rw [O.by1],n.symm⟩ (.edge O.yh)
  have chf : ch ≠ f := fun q => h0 (q ▸ x0f.symm) (q ▸ hy yf.symm)
  have cgf : cg = f := Classical.byContradiction fun n => by
    refine ctx.two_gate noe (.inr rfl) ctx.no_f_R n chf (fun p => ?_) (fun p => ?_)
    · rcases split_f (P:=fun v => v ≠ cg ∧ v ≠ ch) p with q | q
      · exact gf n (q.mono fun _ k => ⟨k.1,k.2.1⟩)
      · exact gf n (q.2.mono fun _ k => ⟨k.1,k.2.1⟩)
    · rcases split_f (P:=fun v => v ≠ cg ∧ v ≠ ch) p with q | q
      · exact hf chf (q.mono fun _ k => ⟨k.1,k.2.2⟩)
      · exact hf chf (q.2.mono fun _ k => ⟨k.1,k.2.2⟩)
  have g0' : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ f) g x0 := cgf ▸ g0 (cgf ▸ x0f.symm)
  -- a single cut `z` of `x0` from `h` would finish with `f`
  have fin : ∀ z, z ≠ x0 → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ z) h x0 → False := fun z zx nz => by
    refine ctx.two_gate noe (.inl ox0) nr0 zx x0f.symm (fun p => ?_) (fun p => ?_)
    · rcases split_f (P:=fun v => v ≠ z ∧ v ≠ f) p with q | q
      · exact g0' (q.mono fun _ k => ⟨k.1,k.2.2⟩)
      · exact q.1.2 rfl
    · rcases split_f (P:=fun v => v ≠ z ∧ v ≠ f) p with q | q
      · exact nz (q.mono fun _ k => ⟨k.1,k.2.1⟩)
      · exact q.1.2 rfl
  -- push one unit from `f` to `x0`: a stack
  have l1 : ¬ Solves (Cart G K2Graph) (two A (hop B f x0)) (r,0) := fun s => ctx.L.s.bad (hop1 (G.symm O.xf) bf s)
  have b1x : hop B f x0 x0 = 4 := by simp only [hop,if_neg x0f,if_true,O.b0]
  have b1 : ∀ v, v ≠ f → v ≠ x0 → hop B f x0 v = B v := fun v a b => by simp only [hop,if_neg a,if_neg b]
  have b1f : hop B f x0 f = B f - 2 := by simp only [hop,if_true]
  have off : ∀ {x z}, 2 ≤ B x → B z = 0 → x ≠ z := fun px z q => by rw [q,z] at px; omega
  have rh := ctx.hr_ne
  obtain ⟨z,zx,nz⟩ := menger_B_stack_cut (w:=h) (x:=x0) l1 (by rw [b1 r ctx.C.fr.symm (off O.a0.1 br).symm,br]) ctx.C.er ctx.eg ctx.gr rh
    (by rw [b1x]; exact Nat.le_refl _) (off O.a0.1 ctx.bh0) (off O.a0.1 ctx.be0) (off O.a0.1 ctx.bg0) (off O.a0.1 br)
    (F:=Ne G B e) (fun t ht => ⟨ht.2,off ht.1 ctx.bg0,off ht.1 br,off ht.1 ctx.bh0⟩)
    (by
      refine Nat.le_trans rem4 (Nat.le_of_eq (tot_eq _ _ fun t ht => ?_))
      have tx : t ≠ x0 := fun q => nx0 (q ▸ ht)
      by_cases tf : t = f
      · rw [tf,b1f]; simp only [addBoard,single,if_neg x0f.symm,if_true]; omega
      · rw [b1 t tf tx]; simp only [addBoard,single,if_neg tx,if_neg tf])
    (S:=fun v => B v % 2 = 1 ∧ v ≠ x0) (fun v hv => by
      have vf : v ≠ f := fun q => by have := hv.1; rw [q] at this; omega
      refine ⟨by rw [b1 v vf hv.2]; exact hv.1,fun q => ?_,fun q => ?_,fun q => ?_,fun q => ?_⟩
      · have := hv.1; rw [q,ctx.be0] at this; omega
      · have := hv.1; rw [q,ctx.bg0] at this; omega
      · have := hv.1; rw [q,br] at this; omega
      · have := hv.1; rw [q,ctx.bh0] at this; omega)
    (.inr (.inl O.hr))
  refine fin z zx fun p => nz ?_
  have conv : ∀ {a}, Way G (fun v => (B v % 2 = 1 ∧ v ≠ z) ∧ ¬ v = x0) a x0 → Way G (fun v => (B v % 2 = 1 ∧ v ≠ x0) ∧ v ≠ z) a x0 :=
    fun q => q.mono fun _ k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩
  rcases meet_at x0 p.rev with q | q
  · exact conv q.rev
  · exact conv q.rev
end FarCtx
end Seven
#print axioms Seven.FarCtx.one_setup
#print axioms Seven.FarCtx.one_big_f
