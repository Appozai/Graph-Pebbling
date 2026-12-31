import SevenFarRepair

/-! # The far centre as a passage
    Shared engine for the weights one and two of the far-centre case.
    `both_cut`: two units that leave four units at the near centre cannot reach one door by disjoint odd walks, and then ONE site cuts BOTH pairs
    off that door (`menger_B_pairs_cut` records only one of the two).
    `FarCtx.gate`: with `f` allowed as a passage, a pair that the root does not reach is not cut off from both doors `g`, `h` by two sites; if `e`
    is joined to the root by odd sites, not even by one site besides the cut `cR` between them. No use of the weight away from `e`. -/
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

open Classical in
/-- **One site cuts both pairs off the door.** -/
theorem both_cut (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e g w x1 x2 : V} (er : e ≠ r) (eg : G.adj e g) (gr : G.adj g r) (wr : w ≠ r)
    (n12 : x1 ≠ x2) (p1 : 2 ≤ B x1) (p2 : 2 ≤ B x2)
    (x1w : x1 ≠ w) (x1e : x1 ≠ e) (x1g : x1 ≠ g) (x1r : x1 ≠ r)
    (x2w : x2 ≠ w) (x2e : x2 ≠ e) (x2g : x2 ≠ g) (x2r : x2 ≠ r)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r ∧ t ≠ w)
    (rem4 : 4 ≤ total G.verts (fun t => if F t then B t / 2 - addBoard (single x1 1) (single x2 1) t else 0))
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ v ≠ e ∧ v ≠ g ∧ v ≠ r ∧ v ≠ w)
    (exit : w = g ∨ G.adj w r ∨
      (w ≠ e ∧ w ≠ g ∧ ∃ (v : V) (l : Arcs V), G.adj w v ∧ B v % 2 = 1 ∧ v ≠ r ∧ v ≠ e ∧ v ≠ g ∧ v ≠ w ∧
        Lane2 G (fun u => B u % 2 = 1 ∧ ¬ (S u ∧ u ≠ x1 ∧ u ≠ x2) ∧ addBoard (single x1 1) (single x2 1) u = 0 ∧
          ¬ F u ∧ u ≠ e ∧ u ≠ g ∧ u ≠ r ∧ u ≠ w) v r l ∧
        ¬ (S v ∧ v ≠ x1 ∧ v ≠ x2) ∧ addBoard (single x1 1) (single x2 1) v = 0 ∧ ¬ F v)) :
    ∃ c, (c ≠ x1 → ¬ Way G (fun v => S v ∧ v ≠ c) w x1) ∧ (c ≠ x2 → ¬ Way G (fun v => S v ∧ v ≠ c) w x2) := by
  let sup : V → Nat := addBoard (single x1 1) (single x2 1)
  let Pass : V → Prop := fun v => S v ∧ v ≠ x1 ∧ v ≠ x2
  rcases vertex_menger_supply (G:=G) sup Pass (fun v => v = w) 2
      (fun v hv => by subst hv; simp [sup,addBoard,single,x1w.symm,x2w.symm]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRw,hRnw,hlt⟩
  · exfalso
    have inw : into G m w = 2 := by
      have eq : total G.verts (fun v => if v = w then into G m w else 0) = 2 := by
        rw [← mhit]; exact total_congr fun v _ => by by_cases h : v = w <;> simp [h]
      rwa [total_ite_eq G.nodup (G.complete w)] at eq
    exact menger_B_door_no_flow bad br er eg gr wr hF
      (fun v => by
        simp only [sup,addBoard,single]
        by_cases e1 : v = x1
        · subst e1; rw [if_pos rfl,if_neg n12]; omega
        · by_cases e2 : v = x2
          · subst e2; rw [if_neg e1,if_pos rfl]; omega
          · rw [if_neg e1,if_neg e2]; omega)
      (by simp [sup,addBoard,single,x1e.symm,x2e.symm])
      (by simp [sup,addBoard,single,x1g.symm,x2g.symm])
      (by simp [sup,addBoard,single,x1r.symm,x2r.symm])
      (by simp [sup,addBoard,single,x1w.symm,x2w.symm])
      (fun v h => ⟨(hS v h.1).1,by simp [sup,addBoard,single,h.2.1,h.2.2],
        (hS v h.1).2.1,(hS v h.1).2.2.1,(hS v h.1).2.2.2.1,(hS v h.1).2.2.2.2⟩)
      rem4 madj (fun b => mstop w rfl b) inw mbal exit
  · let C_cut : V → Prop := fun u => ¬ R u ∧ Pass u ∧ ∃ v, R v ∧ G.adj v u
    have hcut_eq : card G C_cut = card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) := rfl
    have sup_at : ∀ z, ¬ R z → 1 ≤ sup z → 1 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun z nrz hz => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete z)
      rw [if_pos nrz] at h; omega
    have sup_both : ¬ R x1 → ¬ R x2 → 2 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nr1 nr2 => by
      have le : total G.verts (fun v => (if v = x1 then 1 else 0) + if v = x2 then 1 else 0) ≤
          total G.verts (fun v => if ¬ R v then sup v else 0) := total_le_total fun v _ => by
        by_cases e1 : v = x1
        · subst e1; simp only [if_pos nr1,if_true,if_neg n12,sup,addBoard,single]; omega
        · by_cases e2 : v = x2
          · subst e2; simp only [if_pos nr2,if_true,if_neg e1,sup,addBoard,single]; omega
          · rw [if_neg e1,if_neg e2]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete x1) 1,total_ite_eq G.nodup (G.complete x2) 1] at le
      exact le
    by_cases r1 : R x1
    · by_cases r2 : R x2
      · have hcard : card G C_cut ≤ 1 := by omega
        by_cases some : ∃ c, C_cut c
        · obtain ⟨c,hc⟩ := some
          have both : ∀ x, R x → ¬ Way G (fun v => S v ∧ v ≠ c) w x := fun x rx p => by
            obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
            have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,fun q => nru (q ▸ r1),fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
            omega
          exact ⟨c,fun _ => both x1 r1,fun _ => both x2 r2⟩
        · have both : ∀ x, R x → ¬ Way G (fun v => S v ∧ v ≠ w) w x := fun x rx p => by
            obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) rx p
            exact some ⟨u,nru,⟨su,fun q => nru (q ▸ r1),fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
          exact ⟨w,fun _ => both x1 r1,fun _ => both x2 r2⟩
      · have ge1 := sup_at x2 r2 (by simp [sup,addBoard,single])
        refine ⟨x2,fun _ p => ?_,fun q => (q rfl).elim⟩
        obtain ⟨u,nru,⟨su,u2⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r1 p
        have := card_one (G:=G) (A:=C_cut) ⟨nru,⟨su,fun q => nru (q ▸ r1),u2⟩,v,rv,vu⟩
        omega
    · have r2 : R x2 := Classical.byContradiction fun nr2 => by have := sup_both r1 nr2; omega
      have ge1 := sup_at x1 r1 (by simp [sup,addBoard,single])
      refine ⟨x1,fun q => (q rfl).elim,fun _ p => ?_⟩
      obtain ⟨u,nru,⟨su,u1⟩,v,rv,vu⟩ := way_exits_cut (fun h => hRw w h rfl) (fun u ru h => hRnw u w ru h rfl) r2 p
      have := card_one (G:=G) (A:=C_cut) ⟨nru,⟨su,u1,fun q => nru (q ▸ r2)⟩,v,rv,vu⟩
      omega

namespace FarCtx
variable {c : Connected G} {e f g h : V}

/-- **The gate count with `f` as a passage.** `c2 = c1` or `cR = e` keeps the list at five gates. -/
theorem gate (ctx : FarCtx G c r A B e f g h) {x c1 c2 cR : V} (few : c2 = c1 ∨ cR = e)
    (noe : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ cR) r e) (hxf : B x % 2 = 1 ∨ x = f) (nrx : ¬ Way G (fun v => B v % 2 = 1) r x)
    (c1x : c1 ≠ x) (c2x : c2 ≠ x)
    (nwg : ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) g x)
    (nwh : ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) h x) : False := by
  have br := ctx.L.s.br
  have no_fR := ctx.no_f_R
  let S : V → Prop := fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2
  let T : V → Prop := fun v => S v ∧ v ≠ cR
  have no_K_to_rO : ∀ z, (B z % 2 = 1 ∨ z = f) → (z = x ∨ Way G S z x) → ¬ Way G (fun v => B v % 2 = 1) r z := fun z hzf hz wr => by
    rcases hz with rfl | wz
    · exact nrx wr
    · rcases meet_at f (wz.rev) with w1 | w1
      · have wO : Way G (fun v => B v % 2 = 1) z x := w1.rev.mono fun v hv => hv.1.1.resolve_right hv.2
        rcases hzf with oz | rfl
        · exact nrx (way_join wO oz wr)
        · exact no_fR wr
      · have wO : Way G (fun v => B v % 2 = 1) z f := w1.rev.mono fun v hv => hv.1.1.resolve_right hv.2
        rcases hzf with oz | rfl
        · exact no_fR (way_join wO oz wr)
        · exact no_fR wr
  have t_r : ∀ v, Way G T r v → Way G (fun v => B v % 2 = 1 ∧ v ≠ cR) r v := fun v w => by
    rcases meet_at f w.rev with w1 | w1
    · exact w1.rev.mono fun u hu => ⟨hu.1.1.1.resolve_right hu.2,hu.1.2⟩
    · exfalso; exact no_fR (w1.rev.mono fun u hu => hu.1.1.1.resolve_right hu.2)
  have h6 := ctx.six_two_layer S T (fun q => q.1.elim (fun o => by rw [br] at o; omega) ctx.C.fr.symm)
    (fun _ h => h.1) ⟨hxf,c1x.symm,c2x.symm⟩
    (fun u su hu ur => no_K_to_rO u su.1 hu (.edge ur))
    (fun z v nsz zr ⟨u,su,hu,uz⟩ hv zv => by
      have wu : Way G S z x := hu.elim (fun q => .edge (q ▸ uz)) fun w => w.snoc su uz
      have wT_rv : v = r ∨ ((B v % 2 = 1 ∧ v ≠ cR) ∧ Way G (fun v => B v % 2 = 1 ∧ v ≠ cR) r v) := hv.imp id fun ⟨sv,wv⟩ =>
        ⟨⟨sv.1.1.resolve_right fun q => no_fR (q ▸ (t_r v wv).mono fun _ k => k.1),sv.2⟩,t_r v wv⟩
      have wT_rz : Way G (fun v => B v % 2 = 1 ∧ v ≠ cR) r z := wT_rv.elim (fun q => .edge (q ▸ zv)) fun ⟨ov,wv⟩ => .step zv ov wv
      have wO_rz : Way G (fun v => B v % 2 = 1) r z := wT_rz.mono fun _ k => k.1
      by_cases oz : B z % 2 = 1
      · exact no_K_to_rO z (.inl oz) (.inr wu) wO_rz
      · rcases ctx.even_cases z (by omega) with rfl | rfl | rfl | rfl | rfl
        · exact zr rfl
        · exact noe wT_rz
        · exact no_fR wO_rz
        · exact nwg wu
        · exact nwh wu)
  have hle5 : sites G (fun z =>
      (¬ S z ∧ z ≠ r ∧ ∃ u, S u ∧ (u = x ∨ Way G S u x) ∧ G.adj u z) ∨
      (¬ T z ∧ z ≠ r ∧ ¬ (S z ∧ (z = x ∨ Way G S z x)) ∧
        ∃ v, (v = r ∨ (T v ∧ Way G T r v)) ∧ G.adj z v)) ≤ 5 := by
    have key : ∀ z, ¬ T z → z ≠ r → z = e ∨ z = g ∨ z = h ∨ z = c1 ∨ z = c2 ∨ z = cR := fun z nt zr => by
      apply Classical.byContradiction; intro no
      have k : z ≠ e ∧ z ≠ g ∧ z ≠ h ∧ z ≠ c1 ∧ z ≠ c2 ∧ z ≠ cR :=
        ⟨fun q => no (.inl q),fun q => no (.inr (.inl q)),fun q => no (.inr (.inr (.inl q))),fun q => no (.inr (.inr (.inr (.inl q)))),
          fun q => no (.inr (.inr (.inr (.inr (.inl q))))),fun q => no (.inr (.inr (.inr (.inr (.inr q)))))⟩
      refine nt ⟨⟨?_,k.2.2.2.1,k.2.2.2.2.1⟩,k.2.2.2.2.2⟩
      by_cases oz : B z % 2 = 1
      · exact .inl oz
      · rcases ctx.even_cases z (by omega) with q | q | q | q | q
        · exact (zr q).elim
        · exact (k.1 q).elim
        · exact .inr q
        · exact (k.2.1 q).elim
        · exact (k.2.2.1 q).elim
    have near : ∀ z, ((¬ S z ∧ z ≠ r ∧ ∃ u, S u ∧ (u = x ∨ Way G S u x) ∧ G.adj u z) ∨
        (¬ T z ∧ z ≠ r ∧ ¬ (S z ∧ (z = x ∨ Way G S z x)) ∧ ∃ v, (v = r ∨ (T v ∧ Way G T r v)) ∧ G.adj z v)) →
        z = e ∨ z = g ∨ z = h ∨ z = c1 ∨ z = c2 ∨ z = cR := fun z hz =>
      hz.elim (fun q => key z (fun t => q.1 t.1) q.2.1) fun q => key z q.1 q.2.1
    rcases few with q | q
    · exact sites_le_five (a:=e) (b:=g) (c:=h) (d:=c1) (e:=cR) fun z hz => by
        rcases near z hz with k | k | k | k | k | k
        · exact .inl k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl k))
        · exact .inr (.inr (.inr (.inl k)))
        · exact .inr (.inr (.inr (.inl (k.trans q))))
        · exact .inr (.inr (.inr (.inr k)))
    · exact sites_le_five (a:=e) (b:=g) (c:=h) (d:=c1) (e:=c2) fun z hz => by
        rcases near z hz with k | k | k | k | k | k
        · exact .inl k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl k))
        · exact .inr (.inr (.inr (.inl k)))
        · exact .inr (.inr (.inr (.inr k)))
        · exact .inl (k.trans q)
  omega

/-- Without an odd walk from `e` to the root: no two sites cut a pair off both doors. -/
theorem two_gate (ctx : FarCtx G c r A B e f g h) (noe : ¬ Way G (fun v => B v % 2 = 1) r e) {x c1 c2 : V}
    (hxf : B x % 2 = 1 ∨ x = f) (nrx : ¬ Way G (fun v => B v % 2 = 1) r x) (c1x : c1 ≠ x) (c2x : c2 ≠ x)
    (nwg : ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) g x)
    (nwh : ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) h x) : False :=
  ctx.gate (cR:=e) (.inr rfl) (fun w => noe (w.mono fun _ k => k.1)) hxf nrx c1x c2x nwg nwh

/-- With one: no single site does. -/
theorem one_gate (ctx : FarCtx G c r A B e f g h) {cR : V} (noe : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ cR) r e) {x c1 : V}
    (hxf : B x % 2 = 1 ∨ x = f) (nrx : ¬ Way G (fun v => B v % 2 = 1) r x) (c1x : c1 ≠ x)
    (nwg : ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1) g x)
    (nwh : ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1) h x) : False :=
  ctx.gate (c2:=c1) (.inl rfl) noe hxf nrx c1x c1x (fun w => nwg (w.mono fun _ k => ⟨k.1,k.2.1⟩)) (fun w => nwh (w.mono fun _ k => ⟨k.1,k.2.1⟩))

/-- A walk through `H` splits at `f`: an odd walk all the way, or an odd walk from `f` on. -/
theorem split_f {P : V → Prop} {w x : V} (p : Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ P v) w x) :
    Way G (fun v => B v % 2 = 1 ∧ P v) w x ∨ (P f ∧ Way G (fun v => B v % 2 = 1 ∧ P v) w f) := by
  by_cases pf : P f
  · rcases meet_at f p.rev with q | q
    · exact .inl (q.rev.mono fun _ k => ⟨k.1.1.resolve_right k.2,k.1.2⟩)
    · exact .inr ⟨pf,q.rev.mono fun _ k => ⟨k.1.1.resolve_right k.2,k.1.2⟩⟩
  · exact .inl (p.mono fun v k => ⟨k.1.resolve_right fun q => pf (q ▸ k.2),k.2⟩)

open Classical in
/-- `both_cut` at a door of the far-centre case: `w` is `g`, or `h` when it touches the root. -/
theorem door_cut (ctx : FarCtx G c r A B e f g h) {x1 x2 w : V} (hw : w = g ∨ (w = h ∧ G.adj h r)) (n12 : x1 ≠ x2)
    (p1 : 2 ≤ B x1) (p2 : 2 ≤ B x2)
    (rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 - addBoard (single x1 1) (single x2 1) t else 0)) :
    ∃ c, (c ≠ x1 → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) w x1) ∧ (c ≠ x2 → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) w x2) := by
  have br := ctx.L.s.br
  have bw : B w = 0 := hw.elim (fun q => q ▸ ctx.bg0) fun q => q.1 ▸ ctx.bh0
  have wr : w ≠ r := hw.elim (fun q => q ▸ ctx.gr') fun q => q.1 ▸ ctx.hr_ne
  have off : ∀ {x y}, 2 ≤ B x → B y = 0 → x ≠ y := fun px z q => by rw [q,z] at px; omega
  refine both_cut ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr wr n12 p1 p2 (off p1 bw) (off p1 ctx.be0) (off p1 ctx.bg0) (off p1 br)
    (off p2 bw) (off p2 ctx.be0) (off p2 ctx.bg0) (off p2 br) (F:=Ne G B e) (fun t ht => ⟨ht.2,off ht.1 ctx.bg0,off ht.1 br,off ht.1 bw⟩) ?_
    (S:=fun v => B v % 2 = 1) (fun v hv => ?_) ?_
  · exact Nat.le_trans rem4 (Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _))
  · refine ⟨hv,fun q => ?_,fun q => ?_,fun q => ?_,fun q => ?_⟩
    · rw [q,ctx.be0] at hv; omega
    · rw [q,ctx.bg0] at hv; omega
    · rw [q,br] at hv; omega
    · rw [q,bw] at hv; omega
  · rcases hw with q | ⟨q,hr⟩
    · exact .inl q
    · exact .inr (.inl (q ▸ hr))
end FarCtx
end Seven
#print axioms Seven.both_cut
#print axioms Seven.FarCtx.gate
#print axioms Seven.FarCtx.two_gate
#print axioms Seven.FarCtx.one_gate
#print axioms Seven.FarCtx.split_f
#print axioms Seven.FarCtx.door_cut
