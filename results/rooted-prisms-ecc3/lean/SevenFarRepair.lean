import SevenFarShut
import SevenNearHoles
import SevenFewClosure
import SevenCommonGate
import SevenRichShut

/-! # Far-centre branch with zero weight away from the near centre (`W_away = 0`)
    Proves `FarCtx.far_W0_false`: weight `W_away = 0` of the far-centre case is impossible.
    Shared by the remaining far-centre weights: `no_f_R`, `far_ZL_card`, `exit_h_lane`,
    `meet_at`, `keepTo`. -/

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

/-! ## 1. Shared `FarCtx` Engines -/

namespace FarCtx
variable {c : Connected G} {e f g h : V}

/-- `B`-odd sites. -/
def O (B : Board V) (v : V) : Prop := B v % 2 = 1

/-- `B`-odd sites reachable from `r` in `O`. -/
def Rodd (G : Graph V) (r : V) (B : Board V) (v : V) : Prop :=
  B v % 2 = 1 ∧ Way G (fun v => B v % 2 = 1) r v

/-- `B`-odd sites NOT reachable from `r` in `O`. -/
def SnoR (G : Graph V) (r : V) (B : Board V) (v : V) : Prop :=
  B v % 2 = 1 ∧ ¬ Way G (fun v => B v % 2 = 1) r v

/-- Donor pairs adjacent to `e`. -/
def Ne (G : Graph V) (B : Board V) (e : V) (v : V) : Prop :=
  2 ≤ B v ∧ G.adj v e

/-- Donor pairs not adjacent to `e` (and `≠ e`). -/
def Away (G : Graph V) (B : Board V) (e : V) (v : V) : Prop :=
  2 ≤ B v ∧ ¬ G.adj v e ∧ v ≠ e

/-- Free holes `(0, 1)`. -/
def Hfree (A B : Board V) (v : V) : Prop := A v = 0 ∧ B v = 1

/-- Bare pairs (`A v = 0, 2 ≤ B v`). -/
def BarePair (A B : Board V) (v : V) : Prop := A v = 0 ∧ 2 ≤ B v

/-- Non-root zeros of `L = A + halfFloor B`. -/
def ZL (r : V) (A B : Board V) (v : V) : Prop := v ≠ r ∧ A v = 0 ∧ B v ≤ 1

/-- A walk avoids `f`, or its last part from `f` does. -/
theorem meet_at {S : V → Prop} {a b : V} (f : V) (w : Way G S b a) :
    Way G (fun c => S c ∧ ¬ c = f) b a ∨ Way G (fun c => S c ∧ ¬ c = f) f a := by
  rcases w.meet (P:=fun v => v = f) with q | ⟨y,yf,q⟩
  · exact .inl q
  · have k := yf.symm; subst k; exact .inr q

/-- The same case split under two decidability instances. -/
theorem ite_any {P : Prop} (i j : Decidable P) (a b : Nat) : @ite Nat P i a b = @ite Nat P j a b := by
  cases Subsingleton.elim i j; rfl

/-- Every inner site keeps its own walk to the far end. -/
theorem keepTo {S : V → Prop} {a b : V} (w : Way G S b a) : Way G (fun v => S v ∧ Way G S v a) b a :=
  w.rev.keep.rev.mono fun _ h => ⟨h.1,h.2.rev⟩

/-- Each move into `f` costs a pebble, so arrivals at `f` are paid for by the total. -/
theorem arrive (f : V) {X Y : Board V} (w : Reach G X Y) : Y f + mass G Y ≤ X f + mass G X := by
  induction w with
  | refl => exact Nat.le_refl _
  | @tail B1 B2 _ s ih =>
    obtain ⟨u,v,uv,p2,hu,hv,hoth⟩ := s
    have mdrop : mass G B2 + 1 = mass G B1 := by
      have eq : total G.verts (fun z => B2 z + if z = u then 2 else 0) =
          total G.verts (fun z => B1 z + if z = v then 1 else 0) := total_congr fun z _ => by
        by_cases zu : z = u
        · subst zu; rw [if_pos rfl,if_neg (adj_ne uv)]; omega
        · by_cases zv : z = v
          · subst zv; rw [if_neg zu,if_pos rfl]; omega
          · rw [if_neg zu,if_neg zv,hoth z zu zv]
      rw [total_add,total_add,total_ite_eq G.nodup (G.complete u) 2,total_ite_eq G.nodup (G.complete v) 1] at eq
      unfold mass at *; omega
    have fstep : B2 f ≤ B1 f + 1 := by
      by_cases fu : f = u
      · subst fu; omega
      · by_cases fv : f = v
        · subst fv; omega
        · rw [hoth f fu fv]; omega
    omega

/-- One site is enough for a positive count. -/
theorem sites_ge_one {P : V → Prop} {a : V} (pa : P a) : 1 ≤ sites G P := by
  have h := sites_mono (G:=G) (p:=fun v => v = a) (q:=P) fun v q => by rw [q]; exact pa
  rwa [sites_eq a] at h

theorem way_O_iff_SnoR {x w : V} (nr : ¬ Way G (fun v => B v % 2 = 1) r x) :
    Way G (fun v => B v % 2 = 1) w x ↔ Way G (SnoR G r B) w x := by
  constructor
  · intro p
    refine (keepTo p).mono fun v hv => ⟨hv.1,fun wr => nr (way_join hv.2 hv.1 wr)⟩
  · exact fun p => p.mono fun _ h => h.1

theorem snoR_props (ctx : FarCtx G c r A B e f g h) {v : V} (hv : SnoR G r B v) :
    B v % 2 = 1 ∧ v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ v ≠ h ∧ v ≠ r := by
  have ov := hv.1
  refine ⟨ov,fun q => by rw [q,ctx.be0] at ov; omega,
    fun q => by rw [q] at ov; have := ctx.C.ef; omega,
    fun q => by rw [q,ctx.bg0] at ov; omega,
    fun q => by rw [q,ctx.bh0] at ov; omega,
    fun q => by rw [q,ctx.L.s.br] at ov; omega⟩

/-- Universal odd-lane exit from `h` whenever `h ∼ r ∨ Way G O r h` and `F ∪ supp` avoids `Rodd`. -/
theorem exit_h_lane (ctx : FarCtx G c r A B e f g h) (h_root : G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h)
    {P : V → Prop} (hP : ∀ u, Rodd G r B u → P u) :
    G.adj h r ∨ ∃ (v : V) (l : Arcs V), G.adj h v ∧ B v % 2 = 1 ∧
      v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ v ≠ h ∧
      Lane2 G (fun u => B u % 2 = 1 ∧ P u) v r l ∧ P v := by
  rcases h_root with hr | wh
  · exact .inl hr
  · by_cases hr : G.adj h r
    · exact .inl hr
    · obtain ⟨v,hv,rest⟩ := way_first_adj wh
      rcases rest with rfl | ⟨ov,wv⟩
      · exact (hr hv).elim
      · have vr : v ≠ r := fun q => by rw [q,ctx.L.s.br] at ov; omega
        have ve : v ≠ e := fun q => by rw [q,ctx.be0] at ov; omega
        have vf : v ≠ f := fun q => by rw [q] at ov; have := ctx.C.ef; omega
        have vg : v ≠ g := fun q => by rw [q,ctx.bg0] at ov; omega
        have vh : v ≠ h := fun q => by rw [q,ctx.bh0] at ov; omega
        have wR : Way G (fun u => B u % 2 = 1 ∧ P u) r v :=
          wv.keep.mono fun u hu => ⟨hu.1,hP u ⟨hu.1,hu.2⟩⟩
        obtain ⟨l,L⟩ := wR.lane vr
        exact .inr ⟨v,l,hv,ov,vr,ve,vf,vg,vh,L,hP v ⟨ov,wv⟩⟩

/-- Exact subtraction-of-halves identity for odd numbers: `b % 2 = 1 → w ≤ b → b / 2 ≤ (b - w) / 2 + w / 2`. -/
theorem odd_sub_div2 {b w : Nat} (ob : b % 2 = 1) (le : w ≤ b) : b / 2 ≤ (b - w) / 2 + w / 2 := by omega

open Classical in
/-- Universal helper: in `FarCtx`, `B f = 2` variant of `menger_B_cut_gh_k3` (with `W_f = 0`). -/
theorem menger_B_cut_gh_k3_Bf2 (ctx : FarCtx G c r A B e f g h) {x : V}
    (xf : x ≠ f) (xe : x ≠ e) (px : 4 ≤ B x) (bf2 : B f = 2)
    {S : V → Prop} (hS : ∀ v, S v → B v % 2 = 1 ∧ v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ v ≠ h ∧ v ≠ r)
    (nfh : ¬ G.adj f h)
    {q_g : V} (hqg : ∀ v, S v → G.adj v g → v = q_g)
    (ch_cut : ∃ ch, ch ≠ x ∧ ¬ Way G (fun v => S v ∧ v ≠ ch) h x)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ h ∧ t ≠ r ∧ t ≠ f)
    (rem_e : 2 ≤ total G.verts (fun t => if F t then B t / 2 - single x 2 t else 0))
    (exit : G.adj h r ∨
      ∃ (v : V) (l : Arcs V), G.adj h v ∧ B v % 2 = 1 ∧ v ≠ r ∧ v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ v ≠ h ∧
        Lane2 G (fun u => B u % 2 = 1 ∧ ¬ (S u ∧ u ≠ x) ∧ u ≠ x ∧ ¬ F u ∧ u ≠ e ∧ u ≠ f ∧ u ≠ g ∧ u ≠ h ∧ u ≠ r) v r l ∧
        ¬ (S v ∧ v ≠ x) ∧ v ≠ x ∧ ¬ F v) :
    (∃ c, c ≠ x ∧ ¬ Way G (fun v => S v ∧ v ≠ c) g x ∧ ¬ Way G (fun v => S v ∧ v ≠ c) h x) ∨
    (∃ c1 c2, c1 ≠ x ∧ c2 ≠ x ∧
      ¬ Way G (fun v => (S v ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) g x ∧
      ¬ Way G (fun v => (S v ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) h x) := by
  have br := ctx.L.s.br
  have xr : x ≠ r := fun q => by rw [q,br] at px; omega
  have xg : x ≠ g := fun q => by rw [q,ctx.bg0] at px; omega
  have xh : x ≠ h := fun q => by rw [q,ctx.bh0] at px; omega
  have nxg : ¬ G.adj x g := ctx.no_pair_g x (by omega)
  have nxh : ¬ G.adj x h := ctx.no_pair_h x (by omega)
  let sup : V → Nat := addBoard (single x 2) (single f 1)
  let Pass : V → Prop := fun v => S v ∧ v ≠ x
  let Sink : V → Prop := fun v => v = g ∨ v = h
  rcases vertex_menger_supply (G:=G) sup Pass Sink 3
      (fun v hv => by rcases hv with rfl | rfl <;> simp [sup,addBoard,single,xg.symm,ctx.gf,xh.symm,ctx.hf_ne]) with
    ⟨m,madj,mstop,mhit,mbal⟩ | ⟨R,hRs,hRns,hlt⟩
  · exfalso
    have eg' : e ≠ g := adj_ne ctx.eg
    have gr' : g ≠ r := adj_ne ctx.gr
    have hit_eq : into G m g + into G m h = 3 := by
      have eq : total G.verts (fun v => (if v = g then into G m g else 0) + if v = h then into G m h else 0) = 3 := by
        rw [← mhit]
        refine total_congr fun v _ => ?_
        by_cases vg : v = g
        · subst vg; simp [Sink,ctx.hg_ne.symm]
        · by_cases vh : v = h
          · subst vh; simp [Sink,vg]
          · simp [Sink,vg,vh]
      rwa [total_add,total_ite_eq G.nodup (G.complete g),total_ite_eq G.nodup (G.complete h)] at eq
    have ing_le : into G m g ≤ 1 := by
      have eq : into G m g = m q_g g := by
        unfold into
        have h1 : total G.verts (fun a => m a g) = total G.verts (fun a => if a = q_g then m q_g g else 0) :=
          total_congr fun a _ => by
            by_cases aq : a = q_g
            · subst aq; simp
            · rw [if_neg aq]
              apply Nat.eq_zero_of_not_pos; intro pos
              have ag : G.adj a g := madj a g pos
              have na : a ≠ g := adj_ne ag
              have nh : a ≠ h := fun q => by have := mstop a (.inr q) g; omega
              have hb := mbal a (fun q => q.elim na nh)
              by_cases pa : Pass a
              · exact aq (hqg a pa.1 ag)
              · have in0 := hb.2.2 pa
                have o1 : 1 ≤ outOf G m a := Nat.le_trans pos (le_out (G:=G) m a g)
                have s1 : 1 ≤ sup a := by omega
                simp only [sup,addBoard,single] at s1
                by_cases ax : a = x
                · subst ax; exact nxg ag
                · by_cases af : a = f
                  · subst af; exact ctx.nfg ag
                  · rw [if_neg ax,if_neg af] at s1; omega
        rw [h1,total_ite_eq G.nodup (G.complete q_g)]
      by_cases pq : Pass q_g
      · have nsk : ¬ Sink q_g := fun q => q.elim (hS q_g pq.1).2.2.2.1 (hS q_g pq.1).2.2.2.2.1
        have hb := mbal q_g nsk
        have o_le : m q_g g ≤ outOf G m q_g := le_out (G:=G) m q_g g
        have in1 := hb.2.1 pq
        have s0 : sup q_g = 0 := by
          simp only [sup,addBoard,single,if_neg pq.2,if_neg (hS q_g pq.1).2.2.1]
        omega
      · have mq0 : m q_g g = 0 := by
          apply Nat.eq_zero_of_not_pos; intro pos
          have ag := madj q_g g pos
          have nsk : ¬ Sink q_g := fun q => q.elim (adj_ne ag) fun e' => by
            subst e'; have := mstop q_g (.inr rfl) g; omega
          have hb := mbal q_g nsk
          have in0 := hb.2.2 pq
          have o1 : 1 ≤ outOf G m q_g := Nat.le_trans pos (le_out (G:=G) m q_g g)
          have s1 : 1 ≤ sup q_g := by omega
          simp only [sup,addBoard,single] at s1
          by_cases ax : q_g = x
          · subst ax; exact nxg ag
          · by_cases af : q_g = f
            · subst af; exact ctx.nfg ag
            · rw [if_neg ax,if_neg af] at s1; omega
        omega
    have inh_le : into G m h ≤ 2 := by
      obtain ⟨ch,chx,nwh⟩ := ch_cut
      let U : V → Prop := fun v => v = x ∨ (S v ∧ v ≠ ch ∧ Way G (fun u => S u ∧ u ≠ ch) v x)
      have nhU : ¬ U h := fun q => q.elim xh.symm fun s => (hS h s.1).2.2.2.2.1 rfl
      have ngU : ¬ U g := fun q => q.elim xg.symm fun s => (hS g s.1).2.2.2.1 rfl
      have nfU : ¬ U f := fun q => q.elim xf.symm fun s => (hS f s.1).2.2.1 rfl
      have nchU : ¬ U ch := fun q => q.elim chx fun s => s.2.1 rfl
      have arc_out : ∀ u w, U u → ¬ U w → 0 < m u w → (w = ch ∧ Pass w) ∨ w = g := fun u w hu hnw pos => by
        have uw : G.adj u w := madj u w pos
        have nwh' : w ≠ h := by
          intro q; subst q
          rcases hu with rfl | ⟨su,uch,wu⟩
          · exact nxh uw
          · exact nwh (wu.snoc ⟨su,uch⟩ uw)
        by_cases wg : w = g
        · exact .inr wg
        · have nsk : ¬ Sink w := fun q => q.elim wg nwh'
          have hb := mbal w nsk
          have inpos : 0 < into G m w := Nat.lt_of_lt_of_le pos (le_into (G:=G) m u w)
          have pw : Pass w := Classical.byContradiction fun np => by have := hb.2.2 np; omega
          by_cases wch : w = ch
          · exact .inl ⟨wch,pw⟩
          · exfalso; apply hnw; right; refine ⟨pw.1,wch,?_⟩
            rcases hu with rfl | ⟨su,uch,wu⟩
            · exact .edge uw
            · exact wu.snoc ⟨su,uch⟩ uw
      have cross_le : ∀ v, ¬ U v → total G.verts (fun u => if U u then m u v else 0) ≤
          if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0 := fun v hnv => by
        by_cases cg : (v = ch ∧ Pass v) ∨ v = g
        · rw [if_pos cg]
          exact total_le_total fun u _ => by by_cases hu : U u <;> simp [hu]
        · rw [if_neg cg]
          apply Nat.le_of_eq; refine total_zero_of_all_zero fun u _ => ?_
          by_cases hu : U u
          · rw [if_pos hu]; apply Nat.eq_zero_of_not_pos; intro pos; exact cg (arc_out u v hu hnv pos)
          · rw [if_neg hu]
      have sum_split : total G.verts (fun v => if ¬ U v then into G m v else 0) ≤
          total G.verts (fun u => if ¬ U u then outOf G m u else 0) +
          total G.verts (fun v => if ¬ U v then (if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0) else 0) := by
        have h1 : total G.verts (fun v => if ¬ U v then into G m v else 0) =
            total G.verts (fun v => if ¬ U v then total G.verts (fun u => if ¬ U u then m u v else 0) else 0) +
            total G.verts (fun v => if ¬ U v then total G.verts (fun u => if U u then m u v else 0) else 0) := by
          rw [← total_add]
          refine total_congr fun v _ => ?_
          by_cases hv : ¬ U v
          · simp only [if_pos hv]; unfold into; rw [← total_add]
            exact total_congr fun u _ => by by_cases hu : U u <;> simp [hu]
          · simp [hv]
        have h2 : total G.verts (fun v => if ¬ U v then total G.verts (fun u => if ¬ U u then m u v else 0) else 0) ≤
            total G.verts (fun u => if ¬ U u then outOf G m u else 0) := by
          have swap : ∀ l1 l2 : List V,
              total l1 (fun v => total l2 (fun u => if ¬ U v ∧ ¬ U u then m u v else 0)) =
              total l2 (fun u => total l1 (fun v => if ¬ U v ∧ ¬ U u then m u v else 0)) := by
            intro l1 l2
            induction l1 with
            | nil => simp [total,total_zero_of_all_zero]
            | cons a l1 ih => simp only [total]; rw [ih,← total_add]
          have eL : total G.verts (fun v => if ¬ U v then total G.verts (fun u => if ¬ U u then m u v else 0) else 0) =
              total G.verts (fun v => total G.verts (fun u => if ¬ U v ∧ ¬ U u then m u v else 0)) :=
            total_congr fun v _ => by
              by_cases hv : ¬ U v
              · rw [if_pos hv]; exact total_congr fun u _ => by simp [hv]
              · rw [if_neg hv]; exact (total_zero_of_all_zero fun u _ => by simp [hv]).symm
          rw [eL,swap G.verts G.verts]
          refine total_le_total fun u _ => ?_
          by_cases hu : ¬ U u
          · rw [if_pos hu]; unfold outOf
            exact total_le_total fun v _ => by by_cases hv : ¬ U v <;> simp [hv,hu]
          · rw [if_neg hu]; exact Nat.le_of_eq (total_zero_of_all_zero fun v _ => by simp [hu])
        have h3 : total G.verts (fun v => if ¬ U v then total G.verts (fun u => if U u then m u v else 0) else 0) ≤
            total G.verts (fun v => if ¬ U v then (if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0) else 0) :=
          total_le_total fun v _ => by
            by_cases hv : ¬ U v
            · simp only [if_pos hv]; exact cross_le v hv
            · simp only [if_neg hv]; exact Nat.le_refl _
        omega
      have out_le : total G.verts (fun u => if ¬ U u then outOf G m u else 0) + into G m g + into G m h ≤
          total G.verts (fun u => if ¬ U u then into G m u else 0) + 1 := by
        have le' : total G.verts (fun u => (if ¬ U u then outOf G m u else 0) +
            (if u = g then into G m g else 0) + (if u = h then into G m h else 0)) ≤
            total G.verts (fun u => (if ¬ U u then into G m u else 0) + if u = f then 1 else 0) :=
          total_le_total fun u _ => by
            by_cases ug : u = g
            · subst ug; have o0 : outOf G m u = 0 := total_zero_of_all_zero fun b _ => mstop u (.inl rfl) b
              simp only [if_pos ngU,if_true,if_neg ctx.hg_ne.symm,if_neg ctx.gf,o0]; omega
            · by_cases uh : u = h
              · subst uh; have o0 : outOf G m u = 0 := total_zero_of_all_zero fun b _ => mstop u (.inr rfl) b
                simp only [if_pos nhU,if_neg ug,if_true,if_neg ctx.hf_ne,o0]; omega
              · rw [if_neg ug,if_neg uh]
                by_cases hu : ¬ U u
                · rw [if_pos hu,if_pos hu]
                  have hb := (mbal u (fun q => q.elim ug uh)).1
                  have ux : u ≠ x := fun q => hu (.inl q)
                  by_cases uf : u = f
                  · subst uf; simp only [if_true,sup,addBoard,single,if_neg ux] at hb ⊢; omega
                  · simp only [if_neg uf,sup,addBoard,single,if_neg ux] at hb ⊢; omega
                · rw [if_neg hu,if_neg hu]; omega
        rw [total_add,total_add,total_add,
          total_ite_eq G.nodup (G.complete g),total_ite_eq G.nodup (G.complete h),
          total_ite_eq G.nodup (G.complete f)] at le'
        exact le'
      have bnd : total G.verts (fun v => if ¬ U v then (if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0) else 0) ≤
          1 + into G m g := by
        have le' : total G.verts (fun v => if ¬ U v then (if (v = ch ∧ Pass v) ∨ v = g then into G m v else 0) else 0) ≤
            total G.verts (fun v => (if v = ch then 1 else 0) + if v = g then into G m g else 0) :=
          total_le_total fun v _ => by
            by_cases vg : v = g
            · subst vg; rw [if_pos ngU,if_pos (Or.inr rfl),if_pos (rfl : v = v)]; exact Nat.le_add_left _ _
            · by_cases vch : v = ch ∧ Pass v
              · have e1 : v = ch := vch.1
                subst e1; rw [if_pos nchU,if_pos (Or.inl vch),if_pos (rfl : v = v),if_neg vg]
                have := (mbal v (fun q => q.elim vg (hS v vch.2.1).2.2.2.2.1)).2.1 vch.2; omega
              · have nv : ¬ ((v = ch ∧ Pass v) ∨ v = g) := fun q => q.elim vch vg
                by_cases hu : ¬ U v
                · rw [if_pos hu,if_neg nv]; exact Nat.zero_le _
                · rw [if_neg hu]; exact Nat.zero_le _
        rw [total_add,total_ite_eq G.nodup (G.complete ch),total_ite_eq G.nodup (G.complete g)] at le'
        exact le'
      omega
    have nPr : ¬ Pass r := fun q => (hS r q.1).2.2.2.2.2 rfl
    have nPe : ¬ Pass e := fun q => (hS e q.1).2.1 rfl
    have nPf : ¬ Pass f := fun q => (hS f q.1).2.2.1 rfl
    have mstop_r : ∀ b, m r b = 0 := by
      have hb := mbal r (fun q => q.elim gr'.symm ctx.hr_ne.symm)
      have o0 : outOf G m r = 0 := by
        have := hb.1; have := hb.2.2 nPr
        have s0 : sup r = 0 := by simp [sup,addBoard,single,xr.symm,ctx.C.fr.symm]
        omega
      intro b; have := le_out (G:=G) m r b; omega
    have out_mg : outOf G m g = 0 := total_zero_of_all_zero fun b _ => mstop g (.inl rfl) b
    have out_mh : outOf G m h = 0 := total_zero_of_all_zero fun b _ => mstop h (.inr rfl) b
    let mF : Arcs V := fun a b => if F a ∧ b = e then B a / 2 - single x 2 a else 0
    have outF : ∀ v, outOf G mF v = if F v then B v / 2 - single x 2 v else 0 := fun v => by
      by_cases q : F v
      · rw [if_pos q]
        have eq : (fun b => mF v b) = fun b => if b = e then B v / 2 - single x 2 v else 0 := by
          funext b; simp [mF,q]
        unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
      · rw [if_neg q]; exact total_zero_of_all_zero fun b _ => by simp [mF,q]
    have inFe : into G mF e = total G.verts (fun t => if F t then B t / 2 - single x 2 t else 0) :=
      total_congr fun t _ => by by_cases q : F t <;> simp [mF,q]
    have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
      total_zero_of_all_zero fun a _ => by simp [mF,ve]
    have Fe : ¬ F e := fun q => G.irrefl e (hF e q).1
    have Fg : ¬ F g := fun q => (hF g q).2.1 rfl
    have Fh : ¬ F h := fun q => (hF h q).2.2.1 rfl
    have Fr : ¬ F r := fun q => (hF r q).2.2.2.1 rfl
    have Ff : ¬ F f := fun q => (hF f q).2.2.2.2 rfl
    have ing1 : into G m g = 1 := by omega
    have inh2 : into G m h = 2 := by omega
    rcases exit with hhr | ⟨v0,l,hv0,ov0,v0r,v0e,v0f,v0g,v0h,L0,nPv0,v0x,nFv0⟩
    · let m1 : Arcs V := addArcs m (addArcs mF (addArcs (copies 1 e g) (addArcs (copies 1 g r) (copies 1 h r))))
      refine ctx.L.s.bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ q => absurd q (Nat.lt_irrefl 0),
        fun a b q => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
      · by_cases q1 : 0 < m a b
        · exact madj a b q1
        · by_cases q2 : 0 < mF a b
          · have : F a ∧ b = e := by simp only [mF] at q2; split at q2 <;> first | assumption | omega
            rw [this.2]; exact (hF a this.1).1
          · by_cases q3 : 0 < copies 1 e g a b
            · exact copies_adj ctx.eg q3
            · by_cases q4 : 0 < copies 1 g r a b
              · exact copies_adj ctx.gr q4
              · refine copies_adj (n:=1) hhr ?_; simp only [m1,addArcs] at q; omega
      · have zF : mF r b = 0 := by simp [mF,Fr]
        simp only [m1,addArcs,mstop_r b,zF,copies_stop ctx.C.er,copies_stop gr',copies_stop ctx.hr_ne]
      · simp only [into_blank,m1,into_addArcs,into_copies,if_true]; omega
      all_goals
        simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
        by_cases vg : v = g
        · subst vg; rw [out_mg,ing1,inFne v eg'.symm,if_neg Fg,if_neg eg'.symm,if_pos rfl,if_neg ctx.hg_ne.symm]; omega
        · by_cases vh : v = h
          · subst vh; rw [out_mh,inh2,inFne v ctx.he_ne,if_neg Fh,if_neg ctx.he_ne,if_neg vg,if_pos rfl]; omega
          · obtain ⟨b1,b2,b3⟩ := mbal v (fun q => q.elim vg vh)
            by_cases ve : v = e
            · subst ve; have := b3 nPe
              have s0 : sup v = 0 := by simp [sup,addBoard,single,xe.symm,ctx.C.ne]
              rw [inFe,if_neg Fe,if_pos rfl,if_neg vg,if_neg vh,if_neg vr]; omega
            · by_cases vf : v = f
              · subst vf; have := b3 nPf
                have s1 : sup v = 1 := by simp [sup,addBoard,single,xf.symm]
                rw [inFne v ve,if_neg Ff,if_neg ve,if_neg vg,if_neg vh,if_neg vr]; omega
              · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vh,if_neg vr]
                by_cases vx : v = x
                · subst vx
                  have nPx : ¬ Pass v := fun q => q.2 rfl
                  have in0 := b3 nPx
                  have s2 : sup v = 2 := by simp [sup,addBoard,single,xf]
                  by_cases fv : F v
                  · rw [if_pos fv]; simp only [single,if_true]; omega
                  · rw [if_neg fv]; omega
                · by_cases pv : Pass v
                  · have in1 := b2 pv
                    have s0 : sup v = 0 := by simp [sup,addBoard,single,vx,vf]
                    have ov := (hS v pv.1).1
                    by_cases fv : F v
                    · rw [if_pos fv]; simp only [single,if_neg vx]; omega
                    · rw [if_neg fv]; omega
                  · have in0 := b3 pv
                    have s0 : sup v = 0 := by simp [sup,addBoard,single,vx,vf]
                    by_cases fv : F v
                    · rw [if_pos fv]; simp only [single,if_neg vx]; omega
                    · rw [if_neg fv]; omega
    · let m1 : Arcs V := addArcs m (addArcs mF (addArcs (copies 1 e g)
        (addArcs (copies 1 g r) (addArcs (copies 1 h v0) l))))
      have lstop_r : ∀ b, l r b = 0 := fun b => by
        have := le_out (G:=G) l r b; have := L0.stop; omega
      have loff : ∀ v, v ≠ v0 → v ≠ r → (Pass v ∨ v = x ∨ F v ∨ v = e ∨ v = f ∨ v = g ∨ v = h) →
          outOf G l v = 0 ∧ into G l v = 0 := fun v nv0 nr q =>
        L0.off nv0 nr fun s => by
          rcases q with q | q | q | q | q | q | q
          · exact s.2.1 q
          · exact s.2.2.1 q
          · exact s.2.2.2.1 q
          · exact s.2.2.2.2.1 q
          · exact s.2.2.2.2.2.1 q
          · exact s.2.2.2.2.2.2.1 q
          · exact s.2.2.2.2.2.2.2.1 q
      refine ctx.L.s.bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ q => absurd q (Nat.lt_irrefl 0),
        fun a b q => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
      · by_cases q1 : 0 < m a b
        · exact madj a b q1
        · by_cases q2 : 0 < mF a b
          · have : F a ∧ b = e := by simp only [mF] at q2; split at q2 <;> first | assumption | omega
            rw [this.2]; exact (hF a this.1).1
          · by_cases q3 : 0 < copies 1 e g a b
            · exact copies_adj ctx.eg q3
            · by_cases q4 : 0 < copies 1 g r a b
              · exact copies_adj ctx.gr q4
              · by_cases q5 : 0 < copies 1 h v0 a b
                · exact copies_adj hv0 q5
                · refine L0.adj a b ?_; simp only [m1,addArcs] at q; omega
      · have zF : mF r b = 0 := by simp [mF,Fr]
        simp only [m1,addArcs,mstop_r b,zF,copies_stop ctx.C.er,copies_stop gr',copies_stop ctx.hr_ne,lstop_r b]
      · have ilr : into G l r = 1 := by
          have hbal := L0.bal r; have hst := L0.stop; rw [if_pos rfl,if_neg v0r.symm] at hbal; omega
        simp only [into_blank,m1,into_addArcs,into_copies,if_true,ilr]; omega
      all_goals
        simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
        by_cases vg : v = g
        · subst vg
          have hl := loff v v0g.symm vr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
          rw [out_mg,ing1,inFne v eg'.symm,if_neg Fg,if_neg eg'.symm,if_pos rfl,if_neg ctx.hg_ne.symm,if_neg v0g.symm,hl.1,hl.2]; omega
        · by_cases vh : v = h
          · subst vh
            have hl := loff v v0h.symm vr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
            rw [out_mh,inh2,inFne v ctx.he_ne,if_neg Fh,if_neg ctx.he_ne,if_neg vg,if_pos rfl,if_neg vr,if_neg v0h.symm,hl.1,hl.2]; omega
          · obtain ⟨b1,b2,b3⟩ := mbal v (fun q => q.elim vg vh)
            by_cases ve : v = e
            · subst ve
              have hl := loff v v0e.symm vr (.inr (.inr (.inr (.inl rfl))))
              have := b3 nPe; have s0 : sup v = 0 := by simp [sup,addBoard,single,xe.symm,ctx.C.ne]
              rw [inFe,if_neg Fe,if_pos rfl,if_neg vg,if_neg vh,if_neg vr,if_neg v0e.symm,hl.1,hl.2]; omega
            · by_cases vf : v = f
              · subst vf
                have hl := loff v v0f.symm vr (.inr (.inr (.inr (.inr (.inl rfl)))))
                have := b3 nPf; have s1 : sup v = 1 := by simp [sup,addBoard,single,xf.symm]
                rw [inFne v ve,if_neg Ff,if_neg ve,if_neg vg,if_neg vh,if_neg vr,if_neg v0f.symm,hl.1,hl.2]; omega
              · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vh,if_neg vr]
                by_cases vv0 : v = v0
                · subst vv0
                  have in0 := b3 nPv0; have s0 : sup v = 0 := by simp [sup,addBoard,single,v0x,vf]
                  have lb := L0.bal v; have lo1 := L0.one v; have ls := L0.start
                  rw [if_neg vr,if_pos rfl] at lb
                  rw [if_neg nFv0,if_pos rfl]; omega
                · rw [if_neg vv0]
                  by_cases vx : v = x
                  · subst vx
                    have hl := loff v vv0 vr (.inr (.inl rfl))
                    have nPx : ¬ Pass v := fun q => q.2 rfl
                    have in0 := b3 nPx; have s2 : sup v = 2 := by simp [sup,addBoard,single,xf]
                    by_cases fv : F v
                    · rw [if_pos fv,hl.1,hl.2]; simp only [single,if_true]; omega
                    · rw [if_neg fv,hl.1,hl.2]; omega
                  · by_cases pv : Pass v
                    · have hl := loff v vv0 vr (.inl pv)
                      have in1 := b2 pv; have s0 : sup v = 0 := by simp [sup,addBoard,single,vx,vf]
                      have ov := (hS v pv.1).1
                      by_cases fv : F v
                      · rw [if_pos fv,hl.1,hl.2]; simp only [single,if_neg vx]; omega
                      · rw [if_neg fv,hl.1,hl.2]; omega
                    · have in0 := b3 pv; have s0 : sup v = 0 := by simp [sup,addBoard,single,vx,vf]
                      by_cases fv : F v
                      · have hl := loff v vv0 vr (.inr (.inr (.inl fv)))
                        rw [if_pos fv,hl.1,hl.2]; simp only [single,if_neg vx]; omega
                      · rw [if_neg fv]
                        have lb := L0.bal v; have lo1 := L0.one v
                        rw [if_neg vr,if_neg vv0] at lb
                        by_cases lpos : 0 < outOf G l v
                        · have ov := ((L0.on v lpos).resolve_left vv0).1; omega
                        · omega
  · let C_cut : V → Prop := fun u => ¬ R u ∧ Pass u ∧ ∃ v, R v ∧ G.adj v u
    have hcut_eq : card G C_cut = card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) := rfl
    have sup_x : ¬ R x → 2 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nrx => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete x)
      have sx : sup x = 2 := by simp [sup,addBoard,single,xf]
      rw [if_pos nrx,sx] at h; exact h
    have sup_f : ¬ R f → 1 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nrf => by
      have h := le_total_of_mem (f:=fun v => if ¬ R v then sup v else 0) (G.complete f)
      have sf : sup f = 1 := by simp [sup,addBoard,single,xf.symm]
      rw [if_pos nrf,sf] at h; exact h
    have sup_both : ¬ R x → ¬ R f → 3 ≤ total G.verts (fun v => if ¬ R v then sup v else 0) := fun nrx nrf => by
      have le : total G.verts (fun v => (if v = x then 2 else 0) + if v = f then 1 else 0) ≤
          total G.verts (fun v => if ¬ R v then sup v else 0) := total_le_total fun v _ => by
        by_cases vx : v = x
        · subst vx; simp only [if_pos nrx,if_true,if_neg xf,sup,addBoard,single]; omega
        · by_cases vf : v = f
          · subst vf; simp only [if_pos nrf,if_neg vx,if_true,sup,addBoard,single]; omega
          · rw [if_neg vx,if_neg vf]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete x) 2,total_ite_eq G.nodup (G.complete f) 1] at le
      exact le
    by_cases rx : R x
    · by_cases rf : R f
      · have hc2 : card G C_cut ≤ 2 := by omega
        have ex_pair : ∃ c1 c2, c1 ≠ x ∧ c2 ≠ x ∧ ∀ u, C_cut u → u = c1 ∨ u = c2 := by
          by_cases e1 : ∃ c1, C_cut c1
          · obtain ⟨c1,hc1⟩ := e1
            by_cases e2 : ∃ c2, C_cut c2 ∧ c2 ≠ c1
            · obtain ⟨c2,hc2',n21⟩ := e2
              refine ⟨c1,c2,hc1.2.1.2,hc2'.2.1.2,fun u hu => Classical.byContradiction fun no => ?_⟩
              have u1 : u ≠ c1 := fun q => no (.inl q)
              have u2 : u ≠ c2 := fun q => no (.inr q)
              have := sites_ge_three (G:=G) (P:=C_cut) u1 u2 n21.symm hu hc1 hc2'
              have hce : card G C_cut = sites G C_cut := rfl
              omega
            · exact ⟨c1,c1,hc1.2.1.2,hc1.2.1.2,fun u hu => .inl (Classical.byContradiction fun ne => e2 ⟨u,hu,ne⟩)⟩
          · exact ⟨g,g,xg.symm,xg.symm,fun u hu => (e1 ⟨u,hu⟩).elim⟩
        obtain ⟨c1,c2,n1,n2,hall⟩ := ex_pair
        refine .inr ⟨c1,c2,n1,n2,fun p => ?_,fun p => ?_⟩
        · obtain ⟨u,nru,⟨su,u1,u2⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs g q (.inl rfl)) (fun u ru q => hRns u g ru q (.inl rfl)) rx p
          rcases su with su | rfl
          · have ux : u ≠ x := fun q => nru (q ▸ rx)
            rcases hall u ⟨nru,⟨su,ux⟩,v,rv,vu⟩ with rfl | rfl <;> contradiction
          · exact nru rf
        · obtain ⟨u,nru,⟨su,u1,u2⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs h q (.inr rfl)) (fun u ru q => hRns u h ru q (.inr rfl)) rx p
          rcases su with su | rfl
          · have ux : u ≠ x := fun q => nru (q ▸ rx)
            rcases hall u ⟨nru,⟨su,ux⟩,v,rv,vu⟩ with rfl | rfl <;> contradiction
          · exact nru rf
      · have ge1 := sup_f rf
        have hc1 : card G C_cut ≤ 1 := by omega
        by_cases e1 : ∃ c, C_cut c
        · obtain ⟨c,hc⟩ := e1
          refine .inl ⟨c,hc.2.1.2,fun p => ?_,fun p => ?_⟩
          · obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs g q (.inl rfl)) (fun u ru q => hRns u g ru q (.inl rfl)) rx p
            have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩; omega
          · obtain ⟨u,nru,⟨su,uc⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs h q (.inr rfl)) (fun u ru q => hRns u h ru q (.inr rfl)) rx p
            have := card_two (G:=G) (A:=C_cut) uc.symm hc ⟨nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩; omega
        · refine .inl ⟨g,xg.symm,fun p => ?_,fun p => ?_⟩
          · obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs g q (.inl rfl)) (fun u ru q => hRns u g ru q (.inl rfl)) rx p
            exact e1 ⟨u,nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩
          · obtain ⟨u,nru,⟨su,_⟩,v,rv,vu⟩ := way_exits_cut (fun q => hRs h q (.inr rfl)) (fun u ru q => hRns u h ru q (.inr rfl)) rx p
            exact e1 ⟨u,nru,⟨su,fun q => nru (q ▸ rx)⟩,v,rv,vu⟩
    · have rf : R f := Classical.byContradiction fun nrf => by have := sup_both rx nrf; omega
      have ge2 := sup_x rx
      have no_f : ∀ w, Sink w → ¬ Way G Pass w f := fun w sw p => by
        obtain ⟨u,nru,pu,v,rv,vu⟩ := way_exits_cut (fun q => hRs w q sw) (fun u ru q => hRns u w ru q sw) rf p
        have := card_one (G:=G) (A:=C_cut) ⟨nru,pu,v,rv,vu⟩; omega
      obtain ⟨ch,chx,nwh⟩ := ch_cut
      have qg_or : ∃ c1, c1 ≠ x ∧ ¬ Way G (fun v => S v ∧ v ≠ c1) g x := by
        by_cases qx : q_g = x
        · refine ⟨g,xg.symm,fun p => ?_⟩
          obtain ⟨u,ug,hu⟩ := way_last_adj p
          rcases hu with rfl | ⟨su,_⟩
          · exact nxg ug
          · have := hqg u su.1 ug; subst qx; exact nxg (this ▸ ug)
        · refine ⟨q_g,qx,fun p => ?_⟩
          obtain ⟨u,ug,hu⟩ := way_last_adj p
          rcases hu with rfl | ⟨su,_⟩
          · exact nxg ug
          · exact su.2 (hqg u su.1 ug)
      obtain ⟨c1,n1,nwg⟩ := qg_or
      refine .inr ⟨c1,ch,n1,chx,fun p => ?_,fun p => ?_⟩
      · rcases p.rev.meet (P:=fun v => v = f) with p1 | ⟨y,rfl,p1⟩
        · exact nwg (p1.rev.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.1⟩)
        · rcases p1.meet (P:=fun v => v = x) with p2 | ⟨z,rfl,p2⟩
          · exact no_f g (.inl rfl) (p2.rev.mono fun v hv => ⟨hv.1.1.1.resolve_right hv.1.2,hv.2⟩)
          · exact nwg (p2.rev.mono fun v hv => ⟨hv.1.1.1.resolve_right hv.1.2,hv.1.1.2.1⟩)
      · rcases p.rev.meet (P:=fun v => v = f) with p1 | ⟨y,rfl,p1⟩
        · exact nwh (p1.rev.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.2⟩)
        · rcases p1.meet (P:=fun v => v = x) with p2 | ⟨z,rfl,p2⟩
          · exact no_f h (.inr rfl) (p2.rev.mono fun v hv => ⟨hv.1.1.1.resolve_right hv.1.2,hv.2⟩)
          · exact nwh (p2.rev.mono fun v hv => ⟨hv.1.1.1.resolve_right hv.1.2,hv.1.1.2.2⟩)

open Classical in
/-- **With `1 ≤ B r`, `Way G (O B ∧ ≠ r) r e`, and `2` pairs in `N_e` (avoiding `Rodd`), `(A, B)` wins!** -/
theorem two_pairs_with_root_B_and_eR (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (br1 : 1 ≤ B r) {e : V} (er : e ≠ r) (ner : ¬ G.adj e r) (be0 : B e % 2 = 0)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ r ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ r) r t)
    (two : 2 ≤ total G.verts (fun t => if F t then B t / 2 else 0))
    (weR : Way G (fun v => B v % 2 = 1 ∧ v ≠ r) r e) : False := by
  obtain ⟨v0,ev0,rest⟩ := way_first_adj weR
  rcases rest with rfl | ⟨⟨ov0,v0r⟩,wv0⟩
  · exact ner ev0
  · have v0e : v0 ≠ e := (adj_ne ev0).symm
    let P : V → Prop := fun u => B u % 2 = 1 ∧ u ≠ r ∧ u ≠ e ∧ ¬ F u
    have wR : Way G P r v0 := wv0.keep.mono fun u hu =>
      ⟨hu.1.1,hu.1.2,fun q => by rw [q] at hu; omega,fun fu => (hF u fu).2.2 hu.2⟩
    obtain ⟨l,L⟩ := wR.lane v0r
    have nFv0 : ¬ F v0 := fun fu => (hF v0 fu).2.2 wv0
    let mF : Arcs V := fun a b => if F a ∧ b = e then B a / 2 else 0
    let m1 : Arcs V := addArcs mF (addArcs (copies 1 e v0) l)
    have outF : ∀ v, outOf G mF v = if F v then B v / 2 else 0 := fun v => by
      by_cases q : F v
      · rw [if_pos q]
        have eq : (fun b => mF v b) = fun b => if b = e then B v / 2 else 0 := by funext b; simp [mF,q]
        unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
      · rw [if_neg q]; exact total_zero_of_all_zero fun b _ => by simp [mF,q]
    have inFe : into G mF e = total G.verts (fun t => if F t then B t / 2 else 0) :=
      total_congr fun t _ => by by_cases q : F t <;> simp [mF,q]
    have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
      total_zero_of_all_zero fun a _ => by simp [mF,ve]
    have Fe : ¬ F e := fun q => G.irrefl e (hF e q).1
    have Fr : ¬ F r := fun q => (hF r q).2.1 rfl
    have lstop_r : ∀ b, l r b = 0 := fun b => by
      have := le_out (G:=G) l r b; have := L.stop; omega
    have loff : ∀ v, v ≠ v0 → v ≠ r → (v = e ∨ F v) → outOf G l v = 0 ∧ into G l v = 0 := fun v nv0 nr q =>
      L.off nv0 nr fun p => q.elim p.2.2.1 p.2.2.2
    refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),
      fun a b h => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q1 : 0 < mF a b
      · have : F a ∧ b = e := by simp only [mF] at q1; split at q1 <;> first | assumption | omega
        rw [this.2]; exact (hF a this.1).1
      · by_cases q2 : 0 < copies 1 e v0 a b
        · exact copies_adj ev0 q2
        · refine L.adj a b ?_; simp only [m1,addArcs] at h; omega
    · have zF : mF r b = 0 := by simp [mF,Fr]
      simp only [m1,addArcs,zF,copies_stop er,lstop_r b]
    · have ilr : into G l r = 1 := by
        have hbal := L.bal r; have hst := L.stop; rw [if_pos rfl,if_neg v0r.symm] at hbal; omega
      simp only [into_blank,m1,into_addArcs,into_copies,if_true,ilr]; omega
    all_goals
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
      by_cases ve : v = e
      · subst ve
        have hl := loff v v0e.symm vr (.inl rfl)
        rw [inFe,if_neg Fe,if_pos rfl,if_neg v0e.symm,hl.1,hl.2]; omega
      · rw [inFne v ve,if_neg ve]
        by_cases vv0 : v = v0
        · subst vv0
          have lb := L.bal v; have lo1 := L.one v; have ls := L.start
          rw [if_neg vr,if_pos rfl] at lb
          rw [if_neg nFv0,if_pos rfl]; omega
        · rw [if_neg vv0]
          by_cases fv : F v
          · have hl := loff v vv0 vr (.inr fv)
            rw [if_pos fv,hl.1,hl.2]; omega
          · rw [if_neg fv]
            have lb := L.bal v; have lo1 := L.one v
            rw [if_neg vr,if_neg vv0] at lb
            by_cases lpos : 0 < outOf G l v
            · have ov := ((L.on v lpos).resolve_left vv0).1; omega
            · omega

open Classical in
/-- **With `1 ≤ B g`, `Way G O r e`, and `4` pairs in `N_e` (avoiding `Rodd`), `(A, B)` wins!** -/
theorem four_pairs_with_Bg1_and_eR (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (br : B r = 0) {e g : V} (er : e ≠ r) (ner : ¬ G.adj e r) (eg : G.adj e g) (gr : G.adj g r)
    (be0 : B e % 2 = 0) (bg1 : 1 ≤ B g) (bg_odd : B g % 2 = 1 → B g = 1)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t e ∧ t ≠ g ∧ t ≠ r ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ g) r t)
    (four : 4 ≤ total G.verts (fun t => if F t then B t / 2 else 0))
    (weR : Way G (fun v => B v % 2 = 1 ∧ v ≠ g) r e) : False := by
  have eg' : e ≠ g := adj_ne eg
  have gr' : g ≠ r := adj_ne gr
  obtain ⟨v0,ev0,rest⟩ := way_first_adj weR
  rcases rest with rfl | ⟨⟨ov0,v0g⟩,wv0⟩
  · exact ner ev0
  · have v0e : v0 ≠ e := (adj_ne ev0).symm
    have v0r : v0 ≠ r := fun q => by rw [q,br] at ov0; omega
    let P : V → Prop := fun u => B u % 2 = 1 ∧ u ≠ g ∧ u ≠ r ∧ u ≠ e ∧ ¬ F u
    have wR : Way G P r v0 := wv0.keep.mono fun u hu =>
      ⟨hu.1.1,hu.1.2,fun q => by rw [q,br] at hu; omega,fun q => by rw [q] at hu; omega,
        fun fu => (hF u fu).2.2.2 hu.2⟩
    obtain ⟨l,L⟩ := wR.lane v0r
    have nFv0 : ¬ F v0 := fun fu => (hF v0 fu).2.2.2 wv0
    let mF : Arcs V := fun a b => if F a ∧ b = e then B a / 2 else 0
    let m1 : Arcs V := addArcs mF (addArcs (copies 1 e g) (addArcs (copies 1 g r) (addArcs (copies 1 e v0) l)))
    have outF : ∀ v, outOf G mF v = if F v then B v / 2 else 0 := fun v => by
      by_cases q : F v
      · rw [if_pos q]
        have eq : (fun b => mF v b) = fun b => if b = e then B v / 2 else 0 := by funext b; simp [mF,q]
        unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
      · rw [if_neg q]; exact total_zero_of_all_zero fun b _ => by simp [mF,q]
    have inFe : into G mF e = total G.verts (fun t => if F t then B t / 2 else 0) :=
      total_congr fun t _ => by by_cases q : F t <;> simp [mF,q]
    have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
      total_zero_of_all_zero fun a _ => by simp [mF,ve]
    have Fe : ¬ F e := fun q => G.irrefl e (hF e q).1
    have Fg : ¬ F g := fun q => (hF g q).2.1 rfl
    have Fr : ¬ F r := fun q => (hF r q).2.2.1 rfl
    have lstop_r : ∀ b, l r b = 0 := fun b => by
      have := le_out (G:=G) l r b; have := L.stop; omega
    have loff : ∀ v, v ≠ v0 → v ≠ r → (v = e ∨ v = g ∨ F v) → outOf G l v = 0 ∧ into G l v = 0 := fun v nv0 nr q =>
      L.off nv0 nr fun p => by
        rcases q with rfl | rfl | fv
        · exact p.2.2.2.1 rfl
        · exact p.2.1 rfl
        · exact p.2.2.2.2 fv
    refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ h => absurd h (Nat.lt_irrefl 0),
      fun a b h => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q1 : 0 < mF a b
      · have : F a ∧ b = e := by simp only [mF] at q1; split at q1 <;> first | assumption | omega
        rw [this.2]; exact (hF a this.1).1
      · by_cases q2 : 0 < copies 1 e g a b
        · exact copies_adj eg q2
        · by_cases q3 : 0 < copies 1 g r a b
          · exact copies_adj gr q3
          · by_cases q4 : 0 < copies 1 e v0 a b
            · exact copies_adj ev0 q4
            · refine L.adj a b ?_; simp only [m1,addArcs] at h; omega
    · have zF : mF r b = 0 := by simp [mF,Fr]
      simp only [m1,addArcs,zF,copies_stop er,copies_stop gr',lstop_r b]
    · have ilr : into G l r = 1 := by
        have hbal := L.bal r; have hst := L.stop; rw [if_pos rfl,if_neg v0r.symm] at hbal; omega
      simp only [into_blank,m1,into_addArcs,into_copies,if_true,ilr]; omega
    all_goals
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
      by_cases ve : v = e
      · subst ve
        have hl := loff v v0e.symm vr (.inl rfl)
        rw [inFe,if_neg Fe,if_neg eg',if_neg vr,if_neg v0e.symm,hl.1,hl.2]; simp only [if_pos (rfl : v = v),if_true]; omega
      · by_cases vg : v = g
        · subst vg
          have hl := loff v v0g.symm vr (.inr (.inl rfl))
          rw [inFne v ve,if_neg Fg,if_neg ve,if_neg vr,if_neg v0g.symm,hl.1,hl.2]; simp only [if_pos (rfl : v = v),if_true]; omega
        · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vr]
          by_cases vv0 : v = v0
          · subst vv0
            have lb := L.bal v; have lo1 := L.one v; have ls := L.start
            rw [if_neg vr,if_pos rfl] at lb
            rw [if_neg nFv0,if_pos rfl]; omega
          · rw [if_neg vv0]
            by_cases fv : F v
            · have hl := loff v vv0 vr (.inr (.inr fv))
              rw [if_pos fv,hl.1,hl.2]; omega
            · rw [if_neg fv]
              have lb := L.bal v; have lo1 := L.one v
              rw [if_neg vr,if_neg vv0] at lb
              by_cases lpos : 0 < outOf G l v
              · have ov := ((L.on v lpos).resolve_left vv0).1; omega
              · omega

open Classical in
/-- **In `FarCtx`, `Way G O r e` and `Way G O g x` (with `4` pairs left in `N_e` and `¬ Way G O r x`) are impossible!** -/
theorem no_e_R_and_pair_g (ctx : FarCtx G c r A B e f g h) {x : V} (px : 2 ≤ B x)
    (xe : x ≠ e) (xg : x ≠ g) (xr : x ≠ r)
    (rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then (if t = x then B t - 2 else B t) / 2 else 0))
    (nrx : ¬ Way G (fun v => B v % 2 = 1) r x) (wgx : Way G (fun v => B v % 2 = 1) g x) (weR : Way G (fun v => B v % 2 = 1) r e) : False := by
  have wS : Way G (SnoR G r B) g x := (way_O_iff_SnoR nrx).1 wgx
  have hS_odd : ∀ v, SnoR G r B v → B v % 2 = 1 := fun _ h => h.1
  obtain ⟨B',l1,bg',bx',rest⟩ := odd_walk_to_even ctx.L.s.bad ctx.L.s.br hS_odd xg px (by rw [ctx.bg0]) wS
  -- Show `Rodd` is untouched (`B' v = B v` for all `v ∈ Rodd`)!
  -- Actually `odd_walk_to_even` only states `B v / 2 ≤ B' v / 2` and even preserved, NOT odd preserved on `Rodd`!
  -- So apply `odd_walk_in` directly with `S := SnoR` to get exact `B' v = B v` on `Rodd`!
  have b_un : ∃ B1 : Board V, ¬ Solves (Cart G K2Graph) (two A B1) (r,0) ∧
      B1 r = 0 ∧ B1 e = 0 ∧ B1 g = 1 ∧ B1 x = B x - 2 ∧
      (∀ v, Rodd G r B v → B1 v = B v) ∧
      (∀ t, Ne G B e t → t ≠ x → B t / 2 ≤ B1 t / 2) := by
    by_cases adj : G.adj x g
    · exact (ctx.no_pair_g x px adj).elim
    · obtain ⟨q,qg,hq⟩ := way_last_adj wS
      rcases hq with rfl | ⟨sq,wq⟩
      · exact (adj qg).elim
      · have xq : x ≠ q := fun k => adj (k ▸ qg)
        have qg' : q ≠ g := adj_ne qg
        have qp := ctx.snoR_props sq
        obtain ⟨P,hP,l0⟩ := odd_walk_in ctx.L.s.bad ctx.L.s.br hS_odd xq px wq
        let B0 : Board V := fun v => if v = x then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v
        have b0q : 2 ≤ B0 q := by simp only [B0,if_neg xq.symm,if_true]; omega
        refine ⟨hop B0 q g,fun hw => l0 (hop1 qg b0q hw),?_,?_,?_,?_,fun v rv => ?_,fun t nt tx => ?_⟩
        · have nPr : ¬ P r := fun k => (ctx.snoR_props (hP r k).1).2.2.2.2.2 rfl
          simp [hop,B0,qp.2.2.2.2.2.symm,ctx.gr'.symm,xr.symm,nPr,ctx.L.s.br]
        · have nPe : ¬ P e := fun k => (ctx.snoR_props (hP e k).1).2.1 rfl
          simp [hop,B0,qp.2.1.symm,ctx.ge.symm,xe.symm,nPe,ctx.be0]
        · have nPg : ¬ P g := fun k => (ctx.snoR_props (hP g k).1).2.2.2.1 rfl
          simp [hop,B0,qg'.symm,xg.symm,nPg,ctx.bg0]
        · simp [hop,B0,xq,xg]
        · have vx : v ≠ x := fun k => nrx (k ▸ rv.2)
          have vq : v ≠ q := fun k => sq.2 (k ▸ rv.2)
          have vg : v ≠ g := fun k => by have := rv.1; rw [k,ctx.bg0] at this; omega
          have nPv : ¬ P v := fun k => (hP v k).1.2 rv.2
          simp [hop,B0,vq,vg,vx,nPv]
        · have tg : t ≠ g := fun k => by have := nt.1; rw [k,ctx.bg0] at this; omega
          simp only [hop,if_neg tg]
          by_cases tq : t = q
          · subst tq; simp only [if_true,B0,if_neg tx]; omega
          · simp only [if_neg tq,B0,if_neg tx]
            by_cases pt : P t
            · have ot := (hP t pt).1.1; rw [if_pos pt]; omega
            · rw [if_neg pt]; exact Nat.le_refl _
  obtain ⟨B1,l1,b1r,b1e,b1g,b1x,hRodd,hNe⟩ := b_un
  have weR' : Way G (fun v => B1 v % 2 = 1 ∧ v ≠ g) r e :=
    weR.keep.mono fun v hv => by
      have eq := hRodd v ⟨hv.1,hv.2⟩
      exact ⟨by rw [eq]; exact hv.1,fun q => by have := hv.1; rw [q,ctx.bg0] at this; omega⟩
  obtain ⟨v0,ev0,rest⟩ := way_first_adj weR'
  rcases rest with rfl | ⟨⟨ov0,v0g⟩,wv0⟩
  · exact ctx.ner ev0
  · have v0e : v0 ≠ e := (adj_ne ev0).symm
    have v0r : v0 ≠ r := fun q => by rw [q,b1r] at ov0; omega
    let P : V → Prop := fun u => B1 u % 2 = 1 ∧ u ≠ g ∧ u ≠ r ∧ u ≠ e
    have wR : Way G P r v0 := wv0.keep.mono fun u hu =>
      ⟨hu.1.1,hu.1.2,fun q => by rw [q,b1r] at hu; omega,fun q => by rw [q,b1e] at hu; omega⟩
    obtain ⟨l,L⟩ := wR.lane v0r
    let F : V → Prop := Ne G B e
    let mF : Arcs V := fun a b => if F a ∧ b = e then B1 a / 2 else 0
    let m1 : Arcs V := addArcs mF (addArcs (copies 1 e g) (addArcs (copies 1 g r) (addArcs (copies 1 e v0) l)))
    have outF : ∀ v, outOf G mF v = if F v then B1 v / 2 else 0 := fun v => by
      by_cases q : F v
      · rw [if_pos q]
        have eq : (fun b => mF v b) = fun b => if b = e then B1 v / 2 else 0 := by funext b; simp [mF,q]
        unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
      · rw [if_neg q]; exact total_zero_of_all_zero fun b _ => by simp [mF,q]
    have inFe : into G mF e = total G.verts (fun t => if F t then B1 t / 2 else 0) :=
      total_congr fun t _ => by by_cases q : F t <;> simp [mF,q]
    have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
      total_zero_of_all_zero fun a _ => by simp [mF,ve]
    have Fe : ¬ F e := fun q => G.irrefl e q.2
    have Fg : ¬ F g := fun q => by have := q.1; rw [ctx.bg0] at this; omega
    have Fr : ¬ F r := fun q => by have := q.1; rw [ctx.L.s.br] at this; omega
    have eg' : e ≠ g := adj_ne ctx.eg
    have gr' : g ≠ r := adj_ne ctx.gr
    have lstop_r : ∀ b, l r b = 0 := fun b => by
      have := le_out (G:=G) l r b; have := L.stop; omega
    have loff : ∀ v, v ≠ v0 → v ≠ r → (v = e ∨ v = g) → outOf G l v = 0 ∧ into G l v = 0 := fun v nv0 nr q =>
      L.off nv0 nr fun p => q.elim p.2.2.2 p.2.1
    have four1 : 4 ≤ total G.verts (fun t => if F t then B1 t / 2 else 0) :=
      Nat.le_trans rem4 (total_le_total fun t _ => by
        by_cases ft : F t
        · rw [if_pos ft,if_pos ft]
          by_cases tx : t = x
          · subst tx; rw [if_pos rfl,b1x]; exact Nat.le_refl _
          · rw [if_neg tx]; exact hNe t ft tx
        · rw [if_neg ft,if_neg ft]; exact Nat.le_refl _)
    refine l1 (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ q => absurd q (Nat.lt_irrefl 0),
      fun a b q => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q1 : 0 < mF a b
      · have : F a ∧ b = e := by simp only [mF] at q1; split at q1 <;> first | assumption | omega
        rw [this.2]; exact this.1.2
      · by_cases q2 : 0 < copies 1 e g a b
        · exact copies_adj ctx.eg q2
        · by_cases q3 : 0 < copies 1 g r a b
          · exact copies_adj ctx.gr q3
          · by_cases q4 : 0 < copies 1 e v0 a b
            · exact copies_adj ev0 q4
            · refine L.adj a b ?_; simp only [m1,addArcs] at q; omega
    · have zF : mF r b = 0 := by simp [mF,Fr]
      simp only [m1,addArcs,zF,copies_stop ctx.C.er,copies_stop gr',lstop_r b]
    · have ilr : into G l r = 1 := by
        have hbal := L.bal r; have hst := L.stop; rw [if_pos rfl,if_neg v0r.symm] at hbal; omega
      simp only [into_blank,m1,into_addArcs,into_copies,if_true,ilr]; omega
    all_goals
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
      by_cases ve : v = e
      · subst ve
        have hl := loff v v0e.symm vr (.inl rfl)
        rw [inFe,if_neg Fe,if_neg eg',if_neg vr,if_neg v0e.symm,hl.1,hl.2]; simp only [if_pos (rfl : v = v),if_true]; omega
      · by_cases vg : v = g
        · subst vg
          have hl := loff v v0g.symm vr (.inr rfl)
          rw [inFne v ve,if_neg Fg,if_neg ve,if_neg vr,if_neg v0g.symm,hl.1,hl.2]; simp only [if_pos (rfl : v = v),if_true]; omega
        · rw [inFne v ve,if_neg ve,if_neg vg,if_neg vr]
          by_cases vv0 : v = v0
          · subst vv0
            have lb := L.bal v; have lo1 := L.one v; have ls := L.start
            rw [if_neg vr,if_pos rfl] at lb
            rw [if_pos rfl]; by_cases fv : F v <;> simp [fv] <;> omega
          · rw [if_neg vv0]
            have lb := L.bal v; have lo1 := L.one v
            rw [if_neg vr,if_neg vv0] at lb
            by_cases lpos : 0 < outOf G l v
            · have ov := ((L.on v lpos).resolve_left vv0).1
              by_cases fv : F v <;> simp [fv] <;> omega
            · by_cases fv : F v <;> simp [fv] <;> omega

open Classical in
/-- **In `FarCtx`, `W_e = 6` forbids `Way G O r e` directly (in one `BiFlow`).** -/
theorem no_e_R_of_W6 (ctx : FarCtx G c r A B e f g h)
    (w6 : 6 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 else 0))
    (weR : Way G (fun v => B v % 2 = 1) r e) : False := by
  obtain ⟨v0,ev0,rest⟩ := way_first_adj weR
  rcases rest with rfl | ⟨ov0,wv0⟩
  · exact ctx.ner ev0
  · have v0e : v0 ≠ e := (adj_ne ev0).symm
    have v0r : v0 ≠ r := fun q => by rw [q,ctx.L.s.br] at ov0; omega
    have v0g : v0 ≠ g := fun q => by rw [q,ctx.bg0] at ov0; omega
    let P : V → Prop := fun u => B u % 2 = 1 ∧ u ≠ g ∧ u ≠ r ∧ u ≠ e
    have wR : Way G P r v0 := wv0.keep.mono fun u hu =>
      ⟨hu.1,fun q => by rw [q,ctx.bg0] at hu; omega,fun q => by rw [q,ctx.L.s.br] at hu; omega,
        fun q => by rw [q,ctx.be0] at hu; omega⟩
    obtain ⟨l,L⟩ := wR.lane v0r
    let F : V → Prop := Ne G B e
    let mF : Arcs V := fun a b => if F a ∧ b = e then B a / 2 else 0
    let m1 : Arcs V := addArcs mF (addArcs (copies 2 e g) (addArcs (copies 1 g r) (addArcs (copies 1 e v0) l)))
    have outF : ∀ v, outOf G mF v = if F v then B v / 2 else 0 := fun v => by
      by_cases q : F v
      · rw [if_pos q]
        have eq : (fun b => mF v b) = fun b => if b = e then B v / 2 else 0 := by funext b; simp [mF,q]
        unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete e) _
      · rw [if_neg q]; exact total_zero_of_all_zero fun b _ => by simp [mF,q]
    have inFe : into G mF e = total G.verts (fun t => if F t then B t / 2 else 0) :=
      total_congr fun t _ => by by_cases q : F t <;> simp [mF,q]
    have inFne : ∀ v, v ≠ e → into G mF v = 0 := fun v ve =>
      total_zero_of_all_zero fun a _ => by simp [mF,ve]
    have Fe : ¬ F e := fun q => G.irrefl e q.2
    have Fg : ¬ F g := fun q => by have := q.1; rw [ctx.bg0] at this; omega
    have Fr : ¬ F r := fun q => by have := q.1; rw [ctx.L.s.br] at this; omega
    have eg' : e ≠ g := adj_ne ctx.eg
    have gr' : g ≠ r := adj_ne ctx.gr
    have lstop_r : ∀ b, l r b = 0 := fun b => by
      have := le_out (G:=G) l r b; have := L.stop; omega
    have loff : ∀ v, v ≠ v0 → v ≠ r → (v = e ∨ v = g) → outOf G l v = 0 ∧ into G l v = 0 := fun v nv0 nr q =>
      L.off nv0 nr fun p => q.elim p.2.2.2 p.2.1
    refine ctx.L.s.bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=m1) ⟨fun _ _ q => absurd q (Nat.lt_irrefl 0),
      fun a b q => ?_,fun _ => rfl,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩)
    · by_cases q1 : 0 < mF a b
      · have : F a ∧ b = e := by simp only [mF] at q1; split at q1 <;> first | assumption | omega
        rw [this.2]; exact this.1.2
      · by_cases q2 : 0 < copies 2 e g a b
        · exact copies_adj ctx.eg q2
        · by_cases q3 : 0 < copies 1 g r a b
          · exact copies_adj ctx.gr q3
          · by_cases q4 : 0 < copies 1 e v0 a b
            · exact copies_adj ev0 q4
            · refine L.adj a b ?_; simp only [m1,addArcs] at q; omega
    · have zF : mF r b = 0 := by simp [mF,Fr]
      simp only [m1,addArcs,zF,copies_stop ctx.C.er,copies_stop gr',lstop_r b]
    · have ilr : into G l r = 1 := by
        have hbal := L.bal r; have hst := L.stop; rw [if_pos rfl,if_neg v0r.symm] at hbal; omega
      simp only [into_blank,m1,into_addArcs,into_copies,if_true,ilr]; omega
    all_goals
      have w6' : 6 ≤ total G.verts (fun t => if F t then B t / 2 else 0) :=
        Nat.le_trans w6 (Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _))
      simp only [out_blank,into_blank,m1,outOf_addArcs,into_addArcs,outF,out_copies,into_copies]
      by_cases ve : v = e
      · subst ve
        have hl := loff v v0e.symm vr (.inl rfl)
        simp [inFe,Fe,eg',vr,v0e.symm,hl.1,hl.2]; omega
      · by_cases vg : v = g
        · subst vg
          have hl := loff v v0g.symm vr (.inr rfl)
          simp [inFne v ve,Fg,ve,vr,v0g.symm,hl.1,hl.2]
        · simp only [inFne v ve,if_neg ve,if_neg vg,if_neg vr]
          by_cases vv0 : v = v0
          · subst vv0
            have lb := L.bal v; have lo1 := L.one v; have ls := L.start
            rw [if_neg vr,if_pos rfl] at lb
            rw [if_pos rfl]; by_cases fv : F v <;> simp [fv] <;> omega
          · rw [if_neg vv0]
            have lb := L.bal v; have lo1 := L.one v
            rw [if_neg vr,if_neg vv0] at lb
            by_cases lpos : 0 < outOf G l v
            · have ov := ((L.on v lpos).resolve_left vv0).1
              by_cases fv : F v <;> simp [fv] <;> omega
            · by_cases fv : F v <;> simp [fv] <;> omega

open Classical in
/-- **Universal `¬ Way G O r f` across ALL of `FarCtx` (`W_away ∈ {0, 1, 2}`)!** -/
theorem no_f_R (ctx : FarCtx G c r A B e f g h) : ¬ Way G (fun v => B v % 2 = 1) r f := fun wfR => by
  -- Construct `W ≤ B` delivering `2` to `f` such that `4 ≤ ∑_{Ne} (B t - W t) / 2` and `W` vanishes on `Rodd`?
  -- Even simpler: if `∃ u, W u > 0 ∧ Way G O r u`:
  -- So split cleanly on `W_away = 0`, `W_away = 1`, `W_away = 2`!
  have finish : ∀ W : Board V, leBoard W B → Delivers G W f 2 → W r = 0 →
      (∀ v, 0 < W v → ¬ Way G (fun v => B v % 2 = 1) r v) →
      4 ≤ total G.verts (fun t => if Ne G B e t then (B t - W t) / 2 else 0) → False := fun W leW dW wr0 hWnr rem4 => by
    have wR : Way G (fun v => B v % 2 = 1 ∧ W v = 0) r f :=
      wfR.keep.mono fun v hv => ⟨hv.1,Nat.eq_zero_of_not_pos fun pos => hWnr v pos hv.2⟩
    obtain ⟨B',l1,br',rest⟩ := heavy_to_even ctx.L.s.bad ctx.L.s.br leW dW ctx.C.fr.symm wr0 (by rw [ctx.L.s.br]) (fun _ k => k) wR
    refine four_pairs_with_root_B l1 (by omega) ctx.C.er ctx.eg ctx.gr (F:=Ne G B e)
      (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
        fun q => by have := ht.1; rw [q,ctx.L.s.br] at this; omega⟩) ?_
    have le1 : 4 ≤ total G.verts (fun t => if Ne G B e t then B' t / 2 else 0) :=
      Nat.le_trans rem4 (total_le_total fun t _ => by
        by_cases ht : Ne G B e t
        · rw [if_pos ht,if_pos ht]
          have tr : t ≠ r := fun q => by have := ht.1; rw [q,ctx.L.s.br] at this; omega
          exact (rest t tr).1
        · rw [if_neg ht,if_neg ht]; exact Nat.le_refl _)
    exact Nat.le_trans le1 (Nat.le_trans (Nat.le_of_eq (total_congr fun t _ => by
      by_cases ht : Ne G B e t <;> simp [ht])) (Nat.le_add_left _ _))
  -- Helper: every `t ∈ Away` has `¬ Way G O r t` (since `W_e ≥ 4` untouched!)
  have away_noR : ∀ x, Away G B e x → ¬ Way G (fun v => B v % 2 = 1) r x := fun x hx => by
    have af := ctx.away_facts hx.1 hx.2.1 hx.2.2
    refine ctx.no_root_way hx.1 af.1 ?_
    have h4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 else 0) := by
      have := ctx.w_away_le; have := ctx.w_e_eq
      have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
          total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
        total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
      omega
    refine Nat.le_trans h4 (Nat.le_of_eq (total_congr fun t _ => ?_))
    by_cases ht : 2 ≤ B t ∧ G.adj t e
    · have tx : t ≠ x := fun q => hx.2.1 (q ▸ ht.2)
      simp [Ne,ht,tx]
    · simp [Ne,ht]
  -- Check `W_away`!
  by_cases wa2 : 2 ≤ total G.verts (fun x => if Away G B e x then B x / 2 else 0)
  · -- `W_away = 2`: `Away` alone delivers `2` to `f` (`W` supported on `Away`, leaving ALL `W_e = 4` untouched!)
    obtain ⟨x1,ax1,pos1⟩ := exists_of_total_pos (G:=G) (P:=Away G B e) (f:=fun x => B x / 2) (by omega)
    have af1 := ctx.away_facts ax1.1 ax1.2.1 ax1.2.2
    have h4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 else 0) := by
      have := ctx.w_away_le; have := ctx.w_e_eq
      have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
          total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
        total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
      omega
    by_cases stk : 4 ≤ B x1
    · refine finish (single x1 4) (fun v => by simp only [single]; split <;> (try next q => subst q; omega); omega)
        (pass_two af1.2.2.1 (lone x1 4))
        (by unfold single; exact if_neg fun q : r = x1 => by have := ax1.1; rw [← q,ctx.L.s.br] at this; omega)
        (fun v hv => away_noR v (Classical.byContradiction fun na => by
          have q : v ≠ x1 := fun q => na (q ▸ ax1)
          have z : single x1 4 v = 0 := by unfold single; exact if_neg q
          omega)) ?_
      refine Nat.le_trans h4 (Nat.le_of_eq (total_congr fun t _ => ?_))
      by_cases ht : Ne G B e t
      · have tx1 : t ≠ x1 := fun q => ax1.2.1 (q ▸ ht.2)
        simp [ht,single,tx1]
      · simp [ht]
    · have bx1 : B x1 / 2 = 1 := by have := ax1.1; omega
      obtain ⟨x2,ax2,n21,_⟩ := exists_ne_of_total_gt (G:=G) (P:=Away G B e) (f:=fun x => B x / 2) (x:=x1) (by omega)
      have af2 := ctx.away_facts ax2.1 ax2.2.1 ax2.2.2
      let W : Board V := addBoard (single x1 2) (single x2 2)
      refine finish W (fun v => by
          simp only [W,addBoard,single]
          by_cases e1 : v = x1
          · subst e1; rw [if_pos rfl,if_neg n21.symm]; have := ax1.1; omega
          · by_cases e2 : v = x2
            · subst e2; rw [if_neg e1,if_pos rfl]; have := ax2.1; omega
            · rw [if_neg e1,if_neg e2]; omega)
        (plus_two (pass_one af1.2.2.1 (lone x1 2)) (pass_one af2.2.2.1 (lone x2 2)))
        (by
          have r1 : r ≠ x1 := fun q => by have := ax1.1; rw [← q,ctx.L.s.br] at this; omega
          have r2 : r ≠ x2 := fun q => by have := ax2.1; rw [← q,ctx.L.s.br] at this; omega
          simp [W,addBoard,single,r1,r2])
        (fun v hv => by
          simp only [W,addBoard,single] at hv
          by_cases e1 : v = x1
          · subst e1; exact away_noR v ax1
          · by_cases e2 : v = x2
            · subst e2; exact away_noR v ax2
            · rw [if_neg e1,if_neg e2] at hv; omega) ?_
      refine Nat.le_trans h4 (Nat.le_of_eq (total_congr fun t _ => ?_))
      by_cases ht : Ne G B e t
      · have t1 : t ≠ x1 := fun q => ax1.2.1 (q ▸ ht.2)
        have t2 : t ≠ x2 := fun q => ax2.2.1 (q ▸ ht.2)
        simp [ht,W,addBoard,single,t1,t2]
      · simp [ht]
  · -- `W_away ≤ 1`, so `W_e ≥ 5`! Every odd `t ∈ Ne` satisfies `¬ Way G O r t` (`5 - 1 = 4`)!
    have h5 : 5 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 else 0) := by
      have := ctx.w_e_eq
      have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
          total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
        total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
      have eq2 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) =
          total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) :=
        total_congr fun x _ => by unfold Away; exact ite_any _ _ _ _
      omega
    have ne_noR : ∀ t, Ne G B e t → B t % 2 = 1 → ¬ Way G (fun v => B v % 2 = 1) r t := fun t nt ot => by
      refine ctx.no_root_way nt.1 ot ?_
      have hsub : total G.verts (fun u => if Ne G B e u then B u / 2 else 0) ≤
          total G.verts (fun u => if 2 ≤ B u ∧ G.adj u e then (if u = t then B u - 2 else B u) / 2 else 0) + 1 := by
        have one : total G.verts (fun u => if u = t then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete t) 1
        rw [← one,← total_add]
        refine total_le_total fun u _ => ?_
        by_cases hu : Ne G B e u
        · have hu' : 2 ≤ B u ∧ G.adj u e := hu
          rw [if_pos hu,if_pos hu']
          by_cases ut : u = t
          · subst ut; rw [if_pos rfl,if_pos rfl]; omega
          · rw [if_neg ut,if_neg ut]; omega
        · have hu' : ¬ (2 ≤ B u ∧ G.adj u e) := hu
          rw [if_neg hu,if_neg hu']; omega
      omega
    by_cases bf2 : 2 ≤ B f
    · -- `W := single f 2`: drops `W_e` by at most 1, leaving `≥ 4` pairs!
      -- `f` is EVEN, so `f ∉ Rodd`, so we can just use `odd_walk_to_even` directly on `f → r`!
      obtain ⟨B',l1,br',bf',rest⟩ := odd_walk_to_even ctx.L.s.bad ctx.L.s.br (fun _ h => h)
        ctx.C.fr bf2 (by rw [ctx.L.s.br]) wfR
      refine four_pairs_with_root_B l1 (by omega) ctx.C.er ctx.eg ctx.gr (F:=Ne G B e)
        (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
          fun q => by have := ht.1; rw [q,ctx.L.s.br] at this; omega⟩) ?_
      have hsub : total G.verts (fun u => if Ne G B e u then B u / 2 else 0) ≤
          total G.verts (fun u => if Ne G B e u then B' u / 2 else 0) + 1 := by
        have one : total G.verts (fun u => if u = f then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete f) 1
        rw [← one,← total_add]
        refine total_le_total fun u _ => ?_
        by_cases hu : Ne G B e u
        · rw [if_pos hu,if_pos hu]
          by_cases uf : u = f
          · subst uf; rw [if_pos rfl,bf']; omega
          · rw [if_neg uf]
            have ur : u ≠ r := fun q => by have := hu.1; rw [q,ctx.L.s.br] at this; omega
            have := (rest u uf ur).1; omega
        · rw [if_neg hu,if_neg hu]; omega
      have le1 : 4 ≤ total G.verts (fun u => if Ne G B e u then B' u / 2 else 0) := by omega
      exact Nat.le_trans le1 (Nat.le_trans (Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _)) (Nat.le_add_left _ _))
    · -- `B f = 0`!
      have bf0 : B f = 0 := by have := ctx.C.ef; omega
      by_cases wa1 : 1 ≤ total G.verts (fun x => if Away G B e x then B x / 2 else 0)
      · -- `W_away = 1`, `W_e = 5`: `Away = {x0}` (`B x0 = 3, x0 ∼ f`). By `ctx.hf`, `∃ t0 ∈ Ne, t0 ∼ f`!
        obtain ⟨x0,ax0,pos0⟩ := exists_of_total_pos (G:=G) (P:=Away G B e) (f:=fun x => B x / 2) (by omega)
        have af0 := ctx.away_facts ax0.1 ax0.2.1 ax0.2.2
        have bx0_le : B x0 ≤ 3 := by
          have le := le_total_of_mem (f:=fun x => if Away G B e x then B x / 2 else 0) (G.complete x0)
          rw [if_pos ax0] at le; omega
        -- Find `t0 ≠ x0` with `2 ≤ B t0 ∧ G.adj t0 f` from `ctx.hf` (`Delivers G W f 2` needs `mass W ≥ 4` when `B f = 0`, so `W` cannot be supported only on `{x0}` since `B x0 ≤ 3 < 4`!)
        obtain ⟨W0,leW0,mW0,dW0,supp0⟩ := ctx.hf
        have ex_t0 : ∃ t0, t0 ≠ x0 ∧ 2 ≤ B t0 ∧ G.adj t0 f := by
          apply Classical.byContradiction; intro no
          have w_le : mass G W0 ≤ B x0 := by
            have h1 : mass G W0 ≤ total G.verts (fun v => if v = x0 then B x0 else 0) :=
              total_le_total fun v _ => by
                by_cases vx : v = x0
                · subst vx; rw [if_pos rfl]; exact leW0 v
                · rw [if_neg vx]
                  apply Nat.le_of_eq; apply Nat.eq_zero_of_not_pos; intro pos
                  obtain ⟨pv,vf⟩ := supp0 v pos
                  rcases vf with vf | rfl
                  · exact no ⟨v,vx,pv,vf⟩
                  · omega
            rwa [total_ite_eq G.nodup (G.complete x0)] at h1
          have d4 : 4 ≤ mass G W0 := by
            -- Delivering 2 pebbles to `f` from `W0 f = 0` requires mass at least 4 (via `arrive`).
            have h_le3 : ∀ v, W0 v ≤ single x0 3 v := fun v => by
              by_cases vx : v = x0
              · subst vx; simp only [single,if_true]; have := leW0 v; omega
              · simp only [single,if_neg vx]
                apply Nat.le_of_eq; apply Nat.eq_zero_of_not_pos; intro pos
                obtain ⟨pv,vf⟩ := supp0 v pos
                rcases vf with vf | rfl
                · exact no ⟨v,vx,pv,vf⟩
                · omega
            have d3 : Delivers G (single x0 3) f 2 := delivers_mono G h_le3 dW0
            obtain ⟨E,p,ef2⟩ := d3
            have aux : ∀ {X Y : Board V}, Reach G X Y → Y f + mass G Y ≤ X f + mass G X := fun r_ => arrive f r_
            have hbound := aux p
            have m3 : mass G (single x0 3) = 3 := mass_single G x0 3
            have sf0 : single x0 3 f = 0 := by simp [single,af0.2.1.symm]
            have em2 : 2 ≤ mass G E := Nat.le_trans ef2 (le_total_of_mem (G.complete f))
            omega
          omega
        obtain ⟨t0,nt0,pt0,t0f⟩ := ex_t0
        have t0_ne : Ne G B e t0 := by
          refine ⟨pt0,Classical.byContradiction fun na => ?_⟩
          have t0e : t0 ≠ e := fun q => by rw [q,ctx.be0] at pt0; omega
          have ge2 : 2 ≤ total G.verts (fun x => if Away G B e x then B x / 2 else 0) := by
            have le := total_le_total (xs:=G.verts) (f:=fun x => (if x = x0 then 1 else 0) + if x = t0 then 1 else 0)
              (g:=fun x => if Away G B e x then B x / 2 else 0) fun v _ => by
                by_cases v1 : v = x0
                · subst v1; simp only [if_true,if_neg nt0.symm,if_pos ax0]; have := ax0.1; omega
                · by_cases v2 : v = t0
                  · subst v2; simp only [if_neg v1,if_true,if_pos (show Away G B e v from ⟨pt0,na,t0e⟩)]; omega
                  · simp only [if_neg v1,if_neg v2]; exact Nat.zero_le _
            rw [total_add,total_ite_eq G.nodup (G.complete x0) 1,total_ite_eq G.nodup (G.complete t0) 1] at le
            exact le
          exact wa2 ge2
        have ot0 : B t0 % 2 = 1 := by
          apply Classical.byContradiction; intro ev
          rcases ctx.even_cases t0 (by omega) with rfl | rfl | rfl | rfl | rfl
          · rw [ctx.L.s.br] at pt0; omega
          · rw [ctx.be0] at pt0; omega
          · rw [bf0] at pt0; omega
          · rw [ctx.bg0] at pt0; omega
          · rw [ctx.bh0] at pt0; omega
        let W : Board V := addBoard (single x0 2) (single t0 2)
        refine finish W (fun v => by
            simp only [W,addBoard,single]
            by_cases e1 : v = x0
            · subst e1; rw [if_pos rfl,if_neg nt0.symm]; have := ax0.1; omega
            · by_cases e2 : v = t0
              · subst e2; rw [if_neg e1,if_pos rfl]; omega
              · rw [if_neg e1,if_neg e2]; omega)
          (plus_two (pass_one af0.2.2.1 (lone x0 2)) (pass_one t0f (lone t0 2)))
          (by
            have r1 : r ≠ x0 := fun q => by have := ax0.1; rw [← q,ctx.L.s.br] at this; omega
            have r2 : r ≠ t0 := fun q => by rw [← q,ctx.L.s.br] at pt0; omega
            simp [W,addBoard,single,r1,r2])
          (fun v hv => by
            simp only [W,addBoard,single] at hv
            by_cases e1 : v = x0
            · subst e1; exact away_noR v ax0
            · by_cases e2 : v = t0
              · subst e2; exact ne_noR v t0_ne ot0
              · rw [if_neg e1,if_neg e2] at hv; omega) ?_
        have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
            total G.verts (fun t => if Ne G B e t then (B t - W t) / 2 else 0) + 1 := by
          have one : total G.verts (fun t => if t = t0 then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete t0) 1
          rw [← one,← total_add]
          refine total_le_total fun t _ => ?_
          by_cases ht : Ne G B e t
          · rw [if_pos ht,if_pos ht]
            have tx0 : t ≠ x0 := fun q => ax0.2.1 (q ▸ ht.2)
            by_cases tt : t = t0
            · subst tt; simp only [W,addBoard,single,if_neg tx0,if_true]; omega
            · simp only [W,addBoard,single,if_neg tx0,if_neg tt]; omega
          · rw [if_neg ht,if_neg ht]; omega
        omega
      · -- `W_away = 0`, `W_e = 6`, `B f = 0`: every `v` with `W0 v > 0` is an odd pair in `Ne`!
        have h6 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 6 := by
          have := ctx.w_e_eq
          have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
              total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
            total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
          have eq2 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) =
              total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) :=
            total_congr fun x _ => by unfold Away; exact ite_any _ _ _ _
          omega
        obtain ⟨W0,leW0,mW0,dW0,supp0⟩ := ctx.hf
        have all_odd_ne : ∀ v, 0 < W0 v → Ne G B e v ∧ B v % 2 = 1 := fun v pos => by
          obtain ⟨pv,_⟩ := supp0 v pos
          have ve : v ≠ e := fun q => by rw [q,ctx.be0] at pv; omega
          have vne : G.adj v e := Classical.byContradiction fun na => by
            have le := le_total_of_mem (f:=fun x => if Away G B e x then B x / 2 else 0) (G.complete v)
            rw [if_pos (show Away G B e v from ⟨pv,na,ve⟩)] at le; omega
          have ov : B v % 2 = 1 := Classical.byContradiction fun ev => by
            rcases ctx.even_cases v (by omega) with rfl | rfl | rfl | rfl | rfl
            · rw [ctx.L.s.br] at pv; omega
            · rw [ctx.be0] at pv; omega
            · rw [bf0] at pv; omega
            · rw [ctx.bg0] at pv; omega
            · rw [ctx.bh0] at pv; omega
          exact ⟨⟨pv,vne⟩,ov⟩
        have wr0 : W0 r = 0 := Nat.eq_zero_of_not_pos fun pos => by
          have := (all_odd_ne r pos).2; rw [ctx.L.s.br] at this; omega
        refine finish W0 leW0 dW0 wr0 (fun v pos => ne_noR v (all_odd_ne v pos).1 (all_odd_ne v pos).2) ?_
        have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
            total G.verts (fun t => if Ne G B e t then (B t - W0 t) / 2 else 0) + total G.verts (fun t => W0 t / 2) := by
          rw [← total_add]
          refine total_le_total fun t _ => ?_
          by_cases ht : Ne G B e t
          · rw [if_pos ht,if_pos ht]
            by_cases pos : 0 < W0 t
            · exact odd_sub_div2 (all_odd_ne t pos).2 (leW0 t)
            · have z : W0 t = 0 := by omega
              rw [z]; omega
          · rw [if_neg ht,if_neg ht]; omega
        have hdiv : 2 * total G.verts (fun t => W0 t / 2) ≤ mass G W0 := by
          unfold mass; rw [← total_scale_left]
          exact total_le_total fun t _ => by omega
        omega

open Classical in
/-- **Exact `|ZL| + |BarePair| = 6` identity in `FarCtx`!** -/
theorem far_ZL_card (ctx : FarCtx G c r A B e f g h) :
    sites G (ZL r A B) + sites G (BarePair A B) = 6 := by
  have hA_ev : evenCount G A = 7 := by
    have ea := evenCount_add_oddCount G A
    have ma := mass_eq_two_pairSum_add_odd G A
    have pa : pairSum G A = 0 := total_zero_of_all_zero fun v _ => by have := ctx.L.one v; omega
    have := ctx.L.massA; omega
  have hev_eq : evenCount G A = sites G (fun v => A v = 0) := by
    unfold evenCount sites
    exact total_congr fun v _ => by have := ctx.L.one v; by_cases h : A v = 0 <;> simp [h] <;> omega
  have hdrop := sites_drop (G:=G) (p:=fun v => A v = 0) (a:=r) ctx.L.s.ar
  have hsplit : sites G (fun v => A v = 0 ∧ v ≠ r) = sites G (ZL r A B) + sites G (BarePair A B) := by
    unfold sites; rw [← total_add]
    refine total_congr fun v _ => ?_
    by_cases av : A v = 0
    · by_cases vr : v = r
      · subst vr; simp [ZL,BarePair,ctx.L.s.br]
      · by_cases bv : 2 ≤ B v <;> simp [ZL,BarePair,av,vr,bv] <;> omega
    · simp [ZL,BarePair,av]
  omega

open Classical in
/-- **Universal `Way G (¬ Z) g x` exclusion when `Z ⊇ ZL` and `W_e` keeps `≥ 4` pairs after lifting.**
    More specifically, if every `v ∉ Z ∪ {r}` with `v ∉ {f} ∪ Ne ∪ Away` is solid odd (`A v = 1 ∧ B v = 1`),
    and `W_away = 0` (`W_e = 6`), then `Way G (fun v => ¬ Z v ∧ v ≠ e ∧ v ≠ h) g x` is IMPOSSIBLE for any
    `x ∈ {f} ∪ Ne`! -/
theorem far_W0_ZL_no_g (ctx : FarCtx G c r A B e f g h)
    (w6 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 6)
    {Z : V → Prop} (hZL : ∀ v, ZL r A B v → Z v) (hZe : Z e) (hZg : Z g) (hZh : Z h)
    {x : V} (hx : Ne G B e x ∨ (x = f ∧ A f = 1))
    (wgx : Way G (fun v => ¬ Z v) g x) : False := by
  have br := ctx.L.s.br
  -- Take the LAST vertex `u ∈ {f} ∪ Ne` along `wgx` (starting at `x`)!
  let Src : V → Prop := fun v => Ne G B e v ∨ (v = f ∧ A f = 1)
  have last_src : ∃ u, Src u ∧ Way G (fun v => ¬ Z v ∧ ¬ Src v) g u := by
    rcases wgx.rev.meet (P:=Src) with w1 | ⟨u,su,w1⟩
    · exact ⟨x,hx,w1.rev⟩
    · exact ⟨u,su,w1.rev⟩
  obtain ⟨u,su,wgu⟩ := last_src
  -- Every internal vertex `v` of `wgu` has `¬ Z v ∧ ¬ Src v`, hence `v ≠ r` (unless `v = r`, impossible? Check `v = r`!)
  -- First eliminate `r` from `wgu`: if `wgu` hits `r`, take suffix after `r`? Better: pass `v ≠ r` via `wgu.meet (· = r)`!
  -- Every vertex `v` with `¬ Z v ∧ ¬ Src v ∧ v ≠ r` has `A v = 1 ∧ B v = 1`!
  have all_sol : ∀ v, ¬ Z v → ¬ Src v → v ≠ r → A v = 1 ∧ B v = 1 := fun v nzv nsv vr => by
    have a1 := ctx.L.one v
    have not_zl : ¬ (A v = 0 ∧ B v ≤ 1) := fun q => nzv (hZL v ⟨vr,q.1,q.2⟩)
    have b_le1 : B v ≤ 1 := by
      apply Classical.byContradiction; intro h2
      have pv : 2 ≤ B v := by omega
      have ve : v ≠ e := fun q => nzv (q.symm ▸ hZe)
      have vne : G.adj v e := Classical.byContradiction fun na => by
        have le := le_total_of_mem (f:=fun z => if 2 ≤ B z ∧ ¬ G.adj z e ∧ z ≠ e then B z / 2 else 0) (G.complete v)
        rw [if_pos (show 2 ≤ B v ∧ ¬ G.adj v e ∧ v ≠ e from ⟨pv,na,fun q => nzv (q ▸ hZe)⟩)] at le
        have := ctx.w_e_eq
        have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
            total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
          total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
        omega
      exact nsv (.inl ⟨pv,vne⟩)
    have av1 : A v = 1 := by omega
    have bv1 : B v = 1 := by
      apply Classical.byContradiction; intro h1
      have ev : B v % 2 = 0 := by omega
      rcases ctx.even_cases v ev with rfl | rfl | rfl | rfl | rfl
      · exact vr rfl
      · exact nzv hZe
      · exact nsv (.inr ⟨rfl,av1⟩)
      · exact nzv hZg
      · exact nzv hZh
    exact ⟨av1,bv1⟩
  have wgu_nr : Way G (fun v => A v = 1 ∧ B v = 1) g u := by
    rcases meet_at r (wgu) with w1 | w1
    · exact w1.mono fun v hv => all_sol v hv.1.1 hv.1.2 hv.2
    · -- `Way G (A = 1 ∧ B = 1) r u`: impossible since every `O`-nbr of `r` has `A = 0` (`d1_free`)!
      exfalso
      obtain ⟨q,qr,hq⟩ := way_last_adj w1
      rcases hq with rfl | ⟨⟨⟨nzq,nsq⟩,qr'⟩,_⟩
      · rcases su with ⟨pu,_⟩ | ⟨rfl,_⟩
        · exact ctx.L.off _ pu qr
        · exact ctx.nfr qr
      · have hs := all_sol q nzq nsq qr'
        have := ctx.d1_free qr (by omega); omega
  -- Now finish according to `u ∈ Ne` (odd or even `f`) vs `u = f ∧ A f = 1 ∧ B f = 0`!
  rcases su with ⟨pu,ue⟩ | ⟨uf,af1⟩
  · -- `u ∈ Ne` (`2 ≤ B u`), `u` reaches `g` via `A = 1 ∧ B = 1`!
    obtain ⟨q,qg,hq⟩ := way_last_adj wgu_nr
    rcases hq with rfl | ⟨⟨aq1,bq1⟩,wqu⟩
    · exact ctx.no_pair_g _ pu qg
    · have qne : q ≠ e := fun k => by rw [k,ctx.be0] at bq1; omega
      have une : u ≠ e := adj_ne ue
      have uq : u ≠ q := fun k => ctx.no_pair_g u pu (k ▸ qg)
      have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t ∧ (t = u → 4 ≤ B u) then
            A t + (if t = u then B t - 2 else B t) / 2 else 0) := by
        have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
            total G.verts (fun t => if Ne G B e t ∧ (t = u → 4 ≤ B u) then
              A t + (if t = u then B t - 2 else B t) / 2 else 0) + 1 := by
          have one : total G.verts (fun t => if t = u then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete u) 1
          rw [← one,← total_add]
          refine total_le_total fun t _ => ?_
          by_cases ht : Ne G B e t
          · rw [if_pos ht]
            by_cases tu : t = u
            · subst tu; rw [if_pos rfl]
              by_cases p4 : 4 ≤ B t
              · rw [if_pos (show Ne G B e t ∧ (t = t → 4 ≤ B t) from ⟨ht,fun _ => p4⟩),if_pos rfl]; omega
              · rw [if_neg (fun k => p4 (k.2 rfl)),if_pos rfl]; omega
            · rw [if_neg tu,if_pos (show Ne G B e t ∧ (t = u → 4 ≤ B u) from ⟨ht,fun k => (tu k).elim⟩),if_neg tu]; omega
          · rw [if_neg ht,if_neg (fun k => ht k.1)]; omega
        omega
      refine unit_to_hub_door ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr qg (by omega) (by omega) qne uq pu une
        (wqu.mono fun v hv => ⟨by omega,fun k => by rw [k,ctx.be0] at hv; omega⟩)
        (F:=fun t => Ne G B e t ∧ (t = u → 4 ≤ B u))
        (fun t ht => ⟨ht.1.1,ht.1.2,fun k => by have := ht.1.1; rw [k,ctx.bg0] at this; omega,
          fun k => ctx.no_pair_g t ht.1.1 (k ▸ qg),ht.2⟩) ?_
      refine Nat.le_trans rem4 (Nat.le_trans ?_ (Nat.le_add_left _ _))
      exact Nat.le_of_eq (total_congr fun t _ => by by_cases h : Ne G B e t ∧ (t = u → 4 ≤ B u) <;> simp [h])
  · -- `u = f ∧ A f = 1`: deliver `2` to `(f, 1)` via `ctx.hf` (leaving `≥ 4` pairs in `Ne`!),
    -- lift `(f, 1) → (f, 0)` (`A' f = 2`), walk in `A = 1` to `g` (`A'' g = 1`), `load_law` gives `8 > 7`!
    have uf' := uf.symm; subst uf'
    by_cases bf2 : 2 ≤ B f
    ·
      have fe : G.adj f e := Classical.byContradiction fun na => by
        have le := le_total_of_mem (f:=fun z => if 2 ≤ B z ∧ ¬ G.adj z e ∧ z ≠ e then B z / 2 else 0) (G.complete f)
        rw [if_pos (show 2 ≤ B f ∧ ¬ G.adj f e ∧ f ≠ e from ⟨bf2,na,ctx.C.ne.symm⟩)] at le
        have := ctx.w_e_eq
        have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
            total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
          total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
        omega
      -- Reuse `unit_to_hub_door` at `u = f`!
      obtain ⟨q,qg,hq⟩ := way_last_adj wgu_nr
      rcases hq with rfl | ⟨⟨aq1,bq1⟩,wqf⟩
      · exact ctx.nfg qg
      · have qne : q ≠ e := fun k => by rw [k,ctx.be0] at bq1; omega
        have fq : f ≠ q := fun k => ctx.nfg (k ▸ qg)
        refine unit_to_hub_door ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr qg (by omega) (by omega) qne fq bf2 ctx.C.ne.symm
          (wqf.mono fun v hv => ⟨by omega,fun k => by rw [k,ctx.be0] at hv; omega⟩)
          (F:=fun t => Ne G B e t ∧ (t = f → 4 ≤ B f))
          (fun t ht => ⟨ht.1.1,ht.1.2,fun k => by have := ht.1.1; rw [k,ctx.bg0] at this; omega,
            fun k => ctx.no_pair_g t ht.1.1 (k ▸ qg),ht.2⟩) ?_
        have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
            total G.verts (fun t => if Ne G B e t ∧ (t = f → 4 ≤ B f) then
              A t + (if t = f then B t - 2 else B t) / 2 else 0) + 1 := by
          have one : total G.verts (fun t => if t = f then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete f) 1
          rw [← one,← total_add]
          refine total_le_total fun t _ => ?_
          by_cases ht : Ne G B e t
          · rw [if_pos ht]
            by_cases tf : t = f
            · subst tf; rw [if_pos rfl]
              by_cases p4 : 4 ≤ B t
              · rw [if_pos (show Ne G B e t ∧ (t = t → 4 ≤ B t) from ⟨ht,fun _ => p4⟩),if_pos rfl]; omega
              · rw [if_neg (fun k => p4 (k.2 rfl)),if_pos rfl]; omega
            · rw [if_neg tf,if_pos (show Ne G B e t ∧ (t = f → 4 ≤ B f) from ⟨ht,fun k => (tf k).elim⟩),if_neg tf]; omega
          · rw [if_neg ht,if_neg (fun k => ht k.1)]; omega
        have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t ∧ (t = f → 4 ≤ B f) then
            A t + (if t = f then B t - 2 else B t) / 2 else 0) := by omega
        exact Nat.le_trans rem4 (Nat.le_trans (Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _)) (Nat.le_add_left _ _))
    · -- `B f = 0, A f = 1`! Deliver `2` to `(f, 1)` via `ctx.hf`, lift to `(f, 0)` -> `A' f = 2`, walk to `g`!
      have bf0 : B f = 0 := by have := ctx.C.ef; omega
      obtain ⟨W0,leW0,mW0,dW0,supp0⟩ := ctx.hf
      -- Relay `W0` to `(f, 1)`!
      have l0 : ¬ Solves (Cart G K2Graph) (two A (fun v => (B v - W0 v) + if v = f then 2 else 0)) (r,0) := by
        intro hw
        obtain ⟨E,p,two_f⟩ := dW0
        obtain ⟨X,px',x1,_⟩ := reach_lift_fibre G K2Graph 1 p (two (fun _ => 0) W0) (two_one _ _)
        have le1 : leBoard (two A (fun v => (B v - W0 v) + if v = f then 2 else 0))
            (addBoard X (two A (fun v => B v - W0 v))) := fun ⟨v,i⟩ => by
          by_cases i0 : i = 0
          · subst i0; simp [Seven.two,addBoard]
          · have i1 : i = 1 := by omega
            subst i1
            by_cases vf : v = f
            · subst vf; have hf' : X (v,1) = E v := congrFun x1 v
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              simp only [Seven.two,addBoard,if_neg h10,if_true,hf']; omega
            · simp [Seven.two,addBoard,vf]
        obtain ⟨Z',qz,hz⟩ := delivers_mono _ le1 hw
        exact ctx.L.s.bad (delivers_mono _ (A:=addBoard (two (fun _ => 0) W0) (two A (fun v => B v - W0 v)))
          (fun ⟨v,i⟩ => by
            have := leW0 v; by_cases i0 : i = 0 <;> simp [Seven.two,addBoard,i0] <;> omega)
          ⟨Z',reach_trans (reach_add (Cart G K2Graph) px' (.refl _)) qz,hz⟩)
      let B0 : Board V := fun v => (B v - W0 v) + if v = f then 2 else 0
      have b0f : 2 ≤ B0 f := by simp [B0]
      have l1 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single f 1)) (less B0 f 2)) (r,0) :=
        fun hw => l0 (lift1 b0f hw)
      have fg_ne : f ≠ g := ctx.gf.symm
      obtain ⟨P,hP,_,l2⟩ := walk_loss l1 fg_ne (by simp [addBoard,single,af1])
        (S:=fun v => A v = 1 ∧ B v = 1) (fun v hv => by simp only [addBoard,single]; omega) wgu_nr
      let A2 : Board V := fun v => (if P v then 0 else addBoard A (single f 1) v) + if v = g then 1 else 0
      let B2 : Board V := less B0 f 2
      have b2r : B2 r = 0 := by
        simp only [B2,less,if_neg ctx.C.fr.symm,B0,if_neg ctx.C.fr.symm,br]; omega
      have law := load_law (A:=A2) (B:=B2) l2 b2r ctx.C.er ctx.eg ctx.gr
      have a2g : 1 ≤ A2 g := by simp [A2]
      -- Compute `4 ≤ nearby G A2 B2 e g`!
      have all_odd_ne : ∀ v, 0 < W0 v → Ne G B e v ∧ B v % 2 = 1 := fun v pos => by
        obtain ⟨pv,_⟩ := supp0 v pos
        have ve : v ≠ e := fun q => by rw [q,ctx.be0] at pv; omega
        have vne : G.adj v e := Classical.byContradiction fun na => by
          have le := le_total_of_mem (f:=fun z => if 2 ≤ B z ∧ ¬ G.adj z e ∧ z ≠ e then B z / 2 else 0) (G.complete v)
          rw [if_pos (show 2 ≤ B v ∧ ¬ G.adj v e ∧ v ≠ e from ⟨pv,na,ve⟩)] at le
          have := ctx.w_e_eq
          have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
              total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
            total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
          omega
        have ov : B v % 2 = 1 := Classical.byContradiction fun ev => by
          rcases ctx.even_cases v (by omega) with rfl | rfl | rfl | rfl | rfl
          · rw [br] at pv; omega
          · rw [ctx.be0] at pv; omega
          · rw [bf0] at pv; omega
          · rw [ctx.bg0] at pv; omega
          · rw [ctx.bh0] at pv; omega
        exact ⟨⟨pv,vne⟩,ov⟩
      have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
          total G.verts (fun t => if Ne G B e t then (B t - W0 t) / 2 else 0) + total G.verts (fun t => W0 t / 2) := by
        rw [← total_add]
        refine total_le_total fun t _ => ?_
        by_cases ht : Ne G B e t
        · rw [if_pos ht,if_pos ht]
          by_cases pos : 0 < W0 t
          · exact odd_sub_div2 (all_odd_ne t pos).2 (leW0 t)
          · have z : W0 t = 0 := by omega
            rw [z]; omega
        · rw [if_neg ht,if_neg ht]; omega
      have hdiv : 2 * total G.verts (fun t => W0 t / 2) ≤ mass G W0 := by
        unfold mass; rw [← total_scale_left]
        exact total_le_total fun t _ => by omega
      have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then (B t - W0 t) / 2 else 0) := by omega
      have hnear : total G.verts (fun t => if Ne G B e t then (B t - W0 t) / 2 else 0) ≤ nearby G A2 B2 e g :=
        total_le_total fun t _ => by
          by_cases ht : Ne G B e t
          · rw [if_pos ht]
            have tf : t ≠ f := fun q => by have := ht.1; rw [q,bf0] at this; omega
            have tg : t ≠ g := fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega
            have b2t : B2 t = B t - W0 t := by simp [B2,less,tf,B0]
            by_cases p2 : 2 ≤ B2 t
            · rw [if_pos (show 2 ≤ B2 t ∧ G.adj t e ∧ t ≠ g from ⟨p2,ht.2,tg⟩),b2t]; omega
            · rw [if_neg (fun k => p2 k.1)]; omega
          · rw [if_neg ht]; exact Nat.zero_le _
      omega

/-! ## 2. Complete Closure of `W_away = 0` (`far_W0_false`) -/

open Classical in
theorem far_W0_false (ctx : FarCtx G c r A B e f g h)
    (w0 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) = 0) : False := by
  have br := ctx.L.s.br
  have w6 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) = 6 := by
    have := ctx.w_e_eq
    have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
        total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
      total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
    have eq2 : total G.verts (fun x => if Away G B e x then B x / 2 else 0) =
        total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) :=
      total_congr fun x _ => by unfold Away; exact ite_any _ _ _ _
    omega
  have ae0 : A e = 0 := by
    have := ctx.se_le
    have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
        total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
      total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
    omega
  have sumA_le1 : total G.verts (fun t => if Ne G B e t then A t else 0) ≤ 1 := by
    have := ctx.se_le
    have eq1 : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) =
        total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) :=
      total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
    have eq2 : total G.verts (fun t => if Ne G B e t then A t else 0) =
        total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then A t else 0) :=
      total_congr fun t _ => by unfold Ne; exact ite_any _ _ _ _
    omega
  -- Every pair `2 ≤ B v` is in `Ne`!
  have pair_in_Ne : ∀ v, 2 ≤ B v → Ne G B e v := fun v pv => by
    refine ⟨pv,Classical.byContradiction fun na => ?_⟩
    have ve : v ≠ e := fun q => by rw [q,ctx.be0] at pv; omega
    have le := le_total_of_mem (f:=fun x => if Away G B e x then B x / 2 else 0) (G.complete v)
    rw [if_pos (show Away G B e v from ⟨pv,na,ve⟩)] at le; omega
  -- Root separation (`δ_R = 0` ALWAYS!): `¬ Way G O r e`, `¬ Way G O r f`, and `∀ t ∈ Ne, ¬ Way G O r t`!
  have no_eR : ¬ Way G (fun v => B v % 2 = 1) r e := ctx.no_e_R_of_W6 (by omega)
  have no_fR : ¬ Way G (fun v => B v % 2 = 1) r f := ctx.no_f_R
  have no_tR : ∀ t, Ne G B e t → ¬ Way G (fun v => B v % 2 = 1) r t := fun t nt w => by
    by_cases ot : B t % 2 = 1
    · exact no_eR (.step (G.symm nt.2) ot w)
    · rcases ctx.even_cases t (by omega) with rfl | rfl | rfl | rfl | rfl
      · have := nt.1; rw [br] at this; omega
      · exact no_eR w
      · exact no_fR w
      · have := nt.1; rw [ctx.bg0] at this; omega
      · have := nt.1; rw [ctx.bh0] at this; omega
  -- Reusable `six_two_layer` contradiction when `x` (`O x`) has cuts `c1` (optional) and `c2` (or `c1` alone)
  -- Helper: given `x` (`O x`) and `c`, if `¬ Way G (O ∧ ≠ c) g x` and `(h ∼ r ∨ Way G O r h → ¬ Way G (O ∧ ≠ c) h x)`,
  -- then `six_two_layer` gives `≤ 5` gates -> `False`!
  have close_one_cut : ∀ {x c : V}, B x % 2 = 1 → ¬ Way G (fun v => B v % 2 = 1) r x → c ≠ x →
      ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) g x →
      ((G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h) → ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) h x) → False := fun {x c} ox nrx cx nwg nwh => by
    let S : V → Prop := fun v => B v % 2 = 1 ∧ v ≠ c
    have h6 := ctx.six_two_layer S S (fun q => by have := q.1; rw [br] at this; omega) (fun _ h => h) ⟨ox,cx.symm⟩
      (fun u su hu ur => by
        rcases hu with rfl | wu
        · exact nrx (.edge ur)
        · exact nrx (wu.snoc su ur |>.mono fun _ h => h.1))
      (fun z v nsz zr ⟨u,su,hu,uz⟩ hv zv => by
        have wu : Way G S z x := hu.elim (fun q => .edge (q ▸ uz)) fun w => w.snoc su uz
        have wO_zx : Way G (fun v => B v % 2 = 1) z x := wu.mono fun _ h => h.1
        have wO_rv : v = r ∨ (B v % 2 = 1 ∧ Way G (fun v => B v % 2 = 1) r v) := hv.imp id fun ⟨sv,wv⟩ => ⟨sv.1,wv.mono fun _ h => h.1⟩
        have wO_rz : Way G (fun v => B v % 2 = 1) r z := wO_rv.elim (fun q => .edge (q ▸ zv)) fun ⟨ov,wv⟩ => .step zv ov wv
        by_cases oz : B z % 2 = 1
        · exact nrx (way_join wO_zx oz wO_rz)
        · rcases ctx.even_cases z (by omega) with rfl | rfl | rfl | rfl | rfl
          · exact zr rfl
          · exact no_eR wO_rz
          · exact no_fR wO_rz
          · exact nwg wu
          · exact nwh (wO_rv.elim (fun q => .inl (q ▸ zv)) fun ⟨ov,wv⟩ => .inr (.step zv ov wv)) wu)
    have hle5 : sites G (fun z =>
        (¬ S z ∧ z ≠ r ∧ ∃ u, S u ∧ (u = x ∨ Way G S u x) ∧ G.adj u z) ∨
        (¬ S z ∧ z ≠ r ∧ ¬ (S z ∧ (z = x ∨ Way G S z x)) ∧
          ∃ v, (v = r ∨ (S v ∧ Way G S r v)) ∧ G.adj z v)) ≤ 5 :=
      sites_le_five (a:=e) (b:=f) (c:=g) (d:=h) (e:=c) fun z hz => by
        have nsz : ¬ S z := hz.elim (fun q => q.1) fun q => q.1
        have zr : z ≠ r := hz.elim (fun q => q.2.1) fun q => q.2.1
        by_cases oz : B z % 2 = 1
        · right; right; right; right; exact Classical.byContradiction fun zc => nsz ⟨oz,zc⟩
        · rcases ctx.even_cases z (by omega) with rfl | rfl | rfl | rfl | rfl
          · exact (zr rfl).elim
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
    omega
  -- Helper: given `x` (`O x ∨ x = f`), `c1, c2`, if `¬ Way G ((O ∨ = f) ∧ ≠ c1 ∧ ≠ c2) g x` and
  -- `(h ∼ r ∨ Way G O r h → ¬ Way G ((O ∨ = f) ∧ ≠ c1 ∧ ≠ c2) h x)` (and `f ≁ h` when `h ∼ r ∨ Way G O r h`),
  -- then `six_two_layer` gives `≤ 5` gates `{e, g, h, c1, c2}` -> `False`!
  have close_two_cut_with_f : ∀ {x c1 c2 : V}, (B x % 2 = 1 ∨ x = f) → ¬ Way G (fun v => B v % 2 = 1) r x →
      c1 ≠ x → c2 ≠ x →
      ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) g x →
      ((G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h) → ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) h x) →
      False := fun {x c1 c2} hxf nrx c1x c2x nwg nwh => by
    let S : V → Prop := fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2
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
    -- Also every `Way G S r v` avoids `f` (else `no_fR`), so `Way G S r v → Way G (fun v => B v % 2 = 1) r v`!
    have s_r_to_O : ∀ v, Way G S r v → Way G (fun v => B v % 2 = 1) r v := fun v w => by
      rcases meet_at f w.rev with w1 | w1
      · exact w1.rev.mono fun u hu => hu.1.1.resolve_right hu.2
      · exfalso; exact no_fR (w1.rev.mono fun u hu => hu.1.1.resolve_right hu.2)
    have h6 := ctx.six_two_layer S S (fun q => q.1.elim (fun o => by rw [br] at o; omega) ctx.C.fr.symm)
      (fun _ h => h) ⟨hxf,c1x.symm,c2x.symm⟩
      (fun u su hu ur => no_K_to_rO u su.1 hu (.edge ur))
      (fun z v nsz zr ⟨u,su,hu,uz⟩ hv zv => by
        have wu : Way G S z x := hu.elim (fun q => .edge (q ▸ uz)) fun w => w.snoc su uz
        have wO_rv : v = r ∨ (B v % 2 = 1 ∧ Way G (fun v => B v % 2 = 1) r v) := hv.imp id fun ⟨sv,wv⟩ =>
          ⟨sv.1.resolve_right fun q => no_fR (q ▸ s_r_to_O v wv),s_r_to_O v wv⟩
        have wO_rz : Way G (fun v => B v % 2 = 1) r z := wO_rv.elim (fun q => .edge (q ▸ zv)) fun ⟨ov,wv⟩ => .step zv ov wv
        by_cases oz : B z % 2 = 1
        · exact no_K_to_rO z (.inl oz) (.inr wu) wO_rz
        · rcases ctx.even_cases z (by omega) with rfl | rfl | rfl | rfl | rfl
          · exact zr rfl
          · exact no_eR wO_rz
          · exact no_fR wO_rz
          · exact nwg wu
          · exact nwh (wO_rv.elim (fun q => .inl (q ▸ zv)) fun ⟨ov,wv⟩ => .inr (.step zv ov wv)) wu)
    have hle5 : sites G (fun z =>
        (¬ S z ∧ z ≠ r ∧ ∃ u, S u ∧ (u = x ∨ Way G S u x) ∧ G.adj u z) ∨
        (¬ S z ∧ z ≠ r ∧ ¬ (S z ∧ (z = x ∨ Way G S z x)) ∧
          ∃ v, (v = r ∨ (S v ∧ Way G S r v)) ∧ G.adj z v)) ≤ 5 :=
      sites_le_five (a:=e) (b:=g) (c:=h) (d:=c1) (e:=c2) fun z hz => by
        have nsz : ¬ S z := hz.elim (fun q => q.1) fun q => q.1
        have zr : z ≠ r := hz.elim (fun q => q.2.1) fun q => q.2.1
        by_cases zf : z = f
        · by_cases z1 : z = c1
          · exact .inr (.inr (.inr (.inl z1)))
          · right; right; right; right; exact Classical.byContradiction fun z2 => nsz ⟨.inr zf,z1,z2⟩
        · by_cases oz : B z % 2 = 1
          · by_cases z1 : z = c1
            · exact .inr (.inr (.inr (.inl z1)))
            · right; right; right; right; exact Classical.byContradiction fun z2 => nsz ⟨.inl oz,z1,z2⟩
          · rcases ctx.even_cases z (by omega) with rfl | rfl | rfl | rfl | rfl
            · exact (zr rfl).elim
            · exact .inl rfl
            · exact (zf rfl).elim
            · exact .inr (.inl rfl)
            · exact .inr (.inr (.inl rfl))
    omega
  -- ============================================================================
  -- SUBCASE A: `4 ≤ B f` (`f ∈ Ne`, `6 - 2 = 4` pairs remain in `Ne`!)
  -- ============================================================================
  by_cases bf4 : 4 ≤ B f
  · have f_ne : Ne G B e f := pair_in_Ne f (by omega)
    have rem4_f : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 - single f 2 t else 0) := by
      have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
          total G.verts (fun t => if Ne G B e t then B t / 2 - single f 2 t else 0) + 2 := by
        have two : total G.verts (fun t => if t = f then 2 else 0) = 2 := total_ite_eq G.nodup (G.complete f) 2
        rw [← two,← total_add]
        refine total_le_total fun t _ => ?_
        by_cases ht : Ne G B e t
        · rw [if_pos ht,if_pos ht]
          by_cases tf : t = f
          · subst tf; simp only [single,if_true]; omega
          · simp only [single,if_neg tf]; omega
        · rw [if_neg ht,if_neg ht]; omega
      omega
    have hS_noR : ∀ v, SnoR G r B v → B v % 2 = 1 ∧ v ≠ e ∧ v ≠ g ∧ v ≠ r ∧ v ≠ g := fun v hv =>
      have p := ctx.snoR_props hv; ⟨p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.2,p.2.2.2.1⟩
    obtain ⟨cg,cgf,nw_g⟩ := menger_B_stack_cut ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr ctx.gr' bf4
      ctx.gf.symm ctx.C.ne.symm ctx.gf.symm ctx.C.fr (F:=Ne G B e)
      (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
        fun q => by have := ht.1; rw [q,br] at this; omega,
        fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega⟩)
      rem4_f (S:=SnoR G r B) hS_noR (.inl rfl)
    -- Clean conversion: `¬ Way G (SnoR ∧ ≠ c) w f → ¬ Way G (O ∧ ≠ c) w f`!
    have to_O_cut : ∀ {w c : V}, ¬ Way G (fun v => SnoR G r B v ∧ v ≠ c) w f →
        ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) w f := fun {w c} no p =>
      no ((keepTo p).mono fun v hv => ⟨⟨hv.1.1,fun wr => no_fR (way_join (hv.2.mono fun _ q => q.1) hv.1.1 wr)⟩,hv.1.2⟩)
    have nw_gO : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ cg) g f := to_O_cut nw_g
    by_cases h_root : G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h
    · -- First prove `¬ G.adj f h`: else `single f 4` puts `2` on `h` -> `1` on `r`, leaving `4` pairs at `e`!
      have nfh : ¬ G.adj f h := fun fh => by
        have l1 : ¬ Solves (Cart G K2Graph) (two A (hop (hop B f h) f h)) (r,0) := fun hw =>
          ctx.L.s.bad (hop1 fh (by omega) (hop1 fh (by simp only [hop,if_true]; omega) hw))
        let B1 := hop (hop B f h) f h
        have b1h : 2 ≤ B1 h := by simp only [B1,hop,if_neg ctx.hf_ne,if_true]; omega
        have b1f : B1 f = B f - 4 := by simp only [B1,hop,if_neg ctx.hf_ne.symm,if_true]; omega
        have b1_off : ∀ v, v ≠ f → v ≠ h → B1 v = B v := fun v vf vh => by simp [B1,hop,vf,vh]
        have b1r : B1 r = 0 := by rw [b1_off r ctx.C.fr.symm ctx.hr_ne.symm,br]
        have to_r : ∃ B2 : Board V, ¬ Solves (Cart G K2Graph) (two A B2) (r,0) ∧ 1 ≤ B2 r ∧
            ∀ t, Ne G B e t → B1 t / 2 ≤ B2 t / 2 := by
          rcases h_root with hr | wh
          · refine ⟨hop B1 h r,fun hw => l1 (hop1 hr b1h hw),by simp [hop,ctx.hr_ne.symm],fun t nt => ?_⟩
            have th : t ≠ h := fun q => by have := nt.1; rw [q,ctx.bh0] at this; omega
            have tr : t ≠ r := fun q => by have := nt.1; rw [q,br] at this; omega
            simp [hop,th,tr]
          · have w1 : Way G (fun v => B1 v % 2 = 1) r h :=
              wh.keep.mono fun v hv => by
                have vf : v ≠ f := fun q => by rw [q] at hv; have := ctx.C.ef; omega
                have vh : v ≠ h := fun q => by rw [q,ctx.bh0] at hv; omega
                rw [b1_off v vf vh]; exact hv.1
            obtain ⟨B2,l2,br2,_,rest⟩ := odd_walk_to_even l1 b1r (fun _ k => k) ctx.hr_ne b1h (by show B1 r % 2 = 0; rw [b1r]) w1
            refine ⟨B2,l2,by omega,fun t nt => ?_⟩
            have th : t ≠ h := fun q => by have := nt.1; rw [q,ctx.bh0] at this; omega
            have tr : t ≠ r := fun q => by have := nt.1; rw [q,br] at this; omega
            exact (rest t th tr).1
        obtain ⟨B2,l2,br2,hge⟩ := to_r
        refine four_pairs_with_root_B l2 br2 ctx.C.er ctx.eg ctx.gr (F:=Ne G B e)
          (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
            fun q => by have := ht.1; rw [q,br] at this; omega⟩) ?_
        have h4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B1 t / 2 else 0) := by
          have eq : total G.verts (fun t => if Ne G B e t then B1 t / 2 else 0) =
              total G.verts (fun t => if Ne G B e t then B t / 2 - single f 2 t else 0) :=
            total_congr fun t _ => by
              by_cases ht : Ne G B e t
              · rw [if_pos ht,if_pos ht]
                by_cases tf : t = f
                · subst tf; rw [b1f]; simp only [single,if_true]; omega
                · have th : t ≠ h := fun q => by have := ht.1; rw [q,ctx.bh0] at this; omega
                  rw [b1_off t tf th]; simp only [single,if_neg tf]; omega
              · rw [if_neg ht,if_neg ht]
          omega
        refine Nat.le_trans h4 (Nat.le_trans (total_le_total fun t _ => by
          by_cases ht : Ne G B e t
          · rw [if_pos ht,if_pos ht]; exact hge t ht
          · rw [if_neg ht,if_neg ht]; exact Nat.le_refl _) (Nat.le_add_left _ _))
      -- Get `c_h` via `menger_B_stack_cut` to `h` with `exit_h_lane`!
      have ex_h := ctx.exit_h_lane h_root (P:=fun u => ¬ (SnoR G r B u ∧ u ≠ f) ∧ single f 2 u = 0 ∧
          ¬ Ne G B e u ∧ u ≠ e ∧ u ≠ g ∧ u ≠ r ∧ u ≠ h) fun u hu =>
        ⟨fun q => q.1.2 hu.2,
          by simp only [single]; exact if_neg fun q : u = f => no_fR (q ▸ hu.2),
          fun nt => no_tR u nt hu.2,
          fun q => by have := hu.1; rw [q,ctx.be0] at this; omega,
          fun q => by have := hu.1; rw [q,ctx.bg0] at this; omega,
          fun q => by have := hu.1; rw [q,br] at this; omega,
          fun q => by have := hu.1; rw [q,ctx.bh0] at this; omega⟩
      obtain ⟨ch,chf,nw_h⟩ := menger_B_stack_cut ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr ctx.hr_ne bf4
        ctx.hf_ne.symm ctx.C.ne.symm ctx.gf.symm ctx.C.fr (F:=Ne G B e)
        (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
          fun q => by have := ht.1; rw [q,br] at this; omega,
          fun q => by have := ht.1; rw [q,ctx.bh0] at this; omega⟩)
        rem4_f (S:=SnoR G r B) (fun v hv => have p := ctx.snoR_props hv; ⟨p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.2,p.2.2.2.2.1⟩)
        (ex_h.elim (fun hr => .inr (.inl hr)) fun ⟨v,l,hv,ov,vr,ve,_,vg,vh,L,pv⟩ =>
          .inr (.inr ⟨ctx.he_ne,ctx.hg_ne,v,l,hv,ov,vr,ve,vg,vh,L,pv.1,pv.2.1,pv.2.2.1⟩))
      have nw_hO : ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ ch) h f := to_O_cut nw_h
      exact close_two_cut_with_f (.inr rfl) no_fR cgf chf
        (fun p => by
          rcases meet_at f (p.rev) with p1 | p1
          · exact nw_gO (p1.rev.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.1⟩)
          · exact nw_gO (p1.rev.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.1⟩))
        (fun _ p => by
          rcases meet_at f (p.rev) with p1 | p1
          · exact nw_hO (p1.rev.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.2⟩)
          · exact nw_hO (p1.rev.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.2⟩))
    · -- `¬ (h ∼ r ∨ Way G O r h)`: `cg` alone suffices (`c1 = c2 = cg`)!
      exact close_two_cut_with_f (.inr rfl) no_fR cgf cgf
        (fun p => by
          rcases meet_at f (p.rev) with p1 | p1
          · exact nw_gO (p1.rev.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.1⟩)
          · exact nw_gO (p1.rev.mono fun v hv => ⟨hv.1.1.resolve_right hv.2,hv.1.2.1⟩))
        (fun hr _ => h_root hr)
  -- ============================================================================
  -- NOW `B f ≤ 2` (`B f ∈ {0, 2}`), so `Ne \ {f}` has odd weight `≥ 5`!
  -- ============================================================================
  have bf_le2 : B f ≤ 2 := by have := ctx.C.ef; omega
  let OddNe : V → Prop := fun t => Ne G B e t ∧ B t % 2 = 1
  have odd_of_nef : ∀ t, Ne G B e t → t ≠ f → B t % 2 = 1 := fun t nt tf =>
    Classical.byContradiction fun ev => by
      rcases ctx.even_cases t (by omega) with rfl | rfl | rfl | rfl | rfl
      · have := nt.1; rw [br] at this; omega
      · exact G.irrefl _ nt.2
      · exact tf rfl
      · have := nt.1; rw [ctx.bg0] at this; omega
      · have := nt.1; rw [ctx.bh0] at this; omega
  have w_oddNe : total G.verts (fun t => if OddNe t then B t / 2 else 0) + B f / 2 = 6 := by
    have sp := total_split_pred (G:=G) (Ne G B e) (fun t => t = f) (fun t => B t / 2)
    have f_term : total G.verts (fun t => if Ne G B e t ∧ t = f then B t / 2 else 0) = B f / 2 := by
      have eq : total G.verts (fun t => if Ne G B e t ∧ t = f then B t / 2 else 0) =
          total G.verts (fun t => if t = f then B f / 2 else 0) := total_congr fun t _ => by
        by_cases tf : t = f
        · subst tf
          by_cases bf2 : 2 ≤ B t
          · simp [pair_in_Ne t bf2]
          · have : B t / 2 = 0 := by omega
            by_cases h : Ne G B e t <;> simp [h,this]
        · simp [tf]
      rw [eq,total_ite_eq G.nodup (G.complete f)]
    have odd_eq : total G.verts (fun t => if Ne G B e t ∧ ¬ t = f then B t / 2 else 0) =
        total G.verts (fun t => if OddNe t then B t / 2 else 0) := total_congr fun t _ => by
      by_cases ht : Ne G B e t
      · by_cases tf : t = f
        · subst tf; have : B t % 2 = 0 := ctx.C.ef; simp [OddNe,this]
        · simp [OddNe,ht,tf,odd_of_nef t ht tf]
      · simp [OddNe,ht]
    omega
  -- Helper: cut `x ∈ OddNe` from `h` (when `h ∼ r ∨ Way G O r h`) using `menger_B_stack_cut` (`4 ≤ B x`)!
  have stack_cut_h : ∀ {x : V}, OddNe x → 4 ≤ B x → (G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h) →
      ∃ ch, ch ≠ x ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ ch) h x := fun {x} ox px4 h_root => by
    have xp : x ≠ e ∧ x ≠ g ∧ x ≠ r ∧ x ≠ h :=
      ⟨adj_ne ox.1.2,fun q => by have := ox.1.1; rw [q,ctx.bg0] at this; omega,
        fun q => by have := ox.1.1; rw [q,br] at this; omega,
        fun q => by have := ox.1.1; rw [q,ctx.bh0] at this; omega⟩
    have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 - single x 2 t else 0) := by
      have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
          total G.verts (fun t => if Ne G B e t then B t / 2 - single x 2 t else 0) + 2 := by
        have two : total G.verts (fun t => if t = x then 2 else 0) = 2 := total_ite_eq G.nodup (G.complete x) 2
        rw [← two,← total_add]
        refine total_le_total fun t _ => ?_
        by_cases ht : Ne G B e t
        · rw [if_pos ht,if_pos ht]; by_cases tx : t = x <;> simp [single,tx] <;> omega
        · rw [if_neg ht,if_neg ht]; omega
      omega
    have ex_h := ctx.exit_h_lane h_root (P:=fun u => ¬ (SnoR G r B u ∧ u ≠ x) ∧ single x 2 u = 0 ∧
        ¬ Ne G B e u ∧ u ≠ e ∧ u ≠ g ∧ u ≠ r ∧ u ≠ h) fun u hu =>
      ⟨fun q => q.1.2 hu.2,
        by simp only [single]; exact if_neg fun q : u = x => no_tR x ox.1 (q ▸ hu.2),
        fun nt => no_tR u nt hu.2,
        fun q => by have := hu.1; rw [q,ctx.be0] at this; omega,
        fun q => by have := hu.1; rw [q,ctx.bg0] at this; omega,
        fun q => by have := hu.1; rw [q,br] at this; omega,
        fun q => by have := hu.1; rw [q,ctx.bh0] at this; omega⟩
    obtain ⟨ch,chx,nwh⟩ := menger_B_stack_cut ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr ctx.hr_ne px4
      xp.2.2.2 xp.1 xp.2.1 xp.2.2.1 (F:=Ne G B e)
      (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
        fun q => by have := ht.1; rw [q,br] at this; omega,
        fun q => by have := ht.1; rw [q,ctx.bh0] at this; omega⟩)
      rem4 (S:=SnoR G r B) (fun v hv => have p := ctx.snoR_props hv; ⟨p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.2,p.2.2.2.2.1⟩)
      (ex_h.elim (fun hr => .inr (.inl hr)) fun ⟨v,l,hv,ov,vr,ve,_,vg,vh,L,pv⟩ =>
        .inr (.inr ⟨ctx.he_ne,ctx.hg_ne,v,l,hv,ov,vr,ve,vg,vh,L,pv.1,pv.2.1,pv.2.2.1⟩))
    exact ⟨ch,chx,fun p => nwh ((keepTo p).mono fun v hv =>
      ⟨⟨hv.1.1,fun wr => no_tR x ox.1 (way_join (hv.2.mono fun _ q => q.1) hv.1.1 wr)⟩,hv.1.2⟩)⟩
  -- Helper: cut one of two distinct `x1, x2 ∈ OddNe` from target `w ∈ {g, h}`!
  have pair_cut_target : ∀ {x1 x2 w : V}, OddNe x1 → OddNe x2 → x1 ≠ x2 →
      (w = g ∨ (w = h ∧ (G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h))) →
      ∃ c, (c ≠ x1 ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) w x1) ∨
           (c ≠ x2 ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) w x2) := fun {x1 x2 w} o1 o2 n12 hw => by
    have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 - addBoard (single x1 1) (single x2 1) t else 0) := by
      have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
          total G.verts (fun t => if Ne G B e t then B t / 2 - addBoard (single x1 1) (single x2 1) t else 0) + 2 := by
        have two : total G.verts (fun t => (if t = x1 then 1 else 0) + if t = x2 then 1 else 0) = 2 := by
          rw [total_add,total_ite_eq G.nodup (G.complete x1) 1,total_ite_eq G.nodup (G.complete x2) 1]
        rw [← two,← total_add]
        refine total_le_total fun t _ => ?_
        by_cases ht : Ne G B e t
        · rw [if_pos ht,if_pos ht]
          by_cases e1 : t = x1
          · subst e1; simp only [addBoard,single,if_true,if_neg n12]; omega
          · by_cases e2 : t = x2
            · subst e2; simp only [addBoard,single,if_neg e1,if_true]; omega
            · simp only [addBoard,single,if_neg e1,if_neg e2]; omega
        · rw [if_neg ht,if_neg ht]; omega
      omega
    have wr : w ≠ r := hw.elim (fun q => q ▸ ctx.gr') fun q => q.1 ▸ ctx.hr_ne
    have x1p : x1 ≠ w ∧ x1 ≠ e ∧ x1 ≠ g ∧ x1 ≠ r :=
      ⟨hw.elim (fun q => fun k => by have := o1.1.1; rw [k,q,ctx.bg0] at this; omega)
         (fun q => fun k => by have := o1.1.1; rw [k,q.1,ctx.bh0] at this; omega),
       adj_ne o1.1.2,fun q => by have := o1.1.1; rw [q,ctx.bg0] at this; omega,
       fun q => by have := o1.1.1; rw [q,br] at this; omega⟩
    have x2p : x2 ≠ w ∧ x2 ≠ e ∧ x2 ≠ g ∧ x2 ≠ r :=
      ⟨hw.elim (fun q => fun k => by have := o2.1.1; rw [k,q,ctx.bg0] at this; omega)
         (fun q => fun k => by have := o2.1.1; rw [k,q.1,ctx.bh0] at this; omega),
       adj_ne o2.1.2,fun q => by have := o2.1.1; rw [q,ctx.bg0] at this; omega,
       fun q => by have := o2.1.1; rw [q,br] at this; omega⟩
    have exit_w : w = g ∨ G.adj w r ∨
        (w ≠ e ∧ w ≠ g ∧ ∃ (v : V) (l : Arcs V), G.adj w v ∧ B v % 2 = 1 ∧ v ≠ r ∧ v ≠ e ∧ v ≠ g ∧ v ≠ w ∧
          Lane2 G (fun u => B u % 2 = 1 ∧ ¬ (SnoR G r B u ∧ u ≠ x1 ∧ u ≠ x2) ∧ addBoard (single x1 1) (single x2 1) u = 0 ∧
            ¬ Ne G B e u ∧ u ≠ e ∧ u ≠ g ∧ u ≠ r ∧ u ≠ w) v r l ∧
          ¬ (SnoR G r B v ∧ v ≠ x1 ∧ v ≠ x2) ∧ addBoard (single x1 1) (single x2 1) v = 0 ∧ ¬ Ne G B e v) := by
      rcases hw with rfl | ⟨wh,h_root⟩
      · exact .inl rfl
      · have wh' := wh.symm; subst wh'
        have ex_h := ctx.exit_h_lane h_root (P:=fun u => ¬ (SnoR G r B u ∧ u ≠ x1 ∧ u ≠ x2) ∧
            addBoard (single x1 1) (single x2 1) u = 0 ∧ ¬ Ne G B e u ∧ u ≠ e ∧ u ≠ g ∧ u ≠ r ∧ u ≠ h) fun u hu =>
          ⟨fun q => q.1.2 hu.2,
            by simp only [addBoard,single]
               rw [if_neg fun q : u = x1 => no_tR x1 o1.1 (q ▸ hu.2),if_neg fun q : u = x2 => no_tR x2 o2.1 (q ▸ hu.2)],
            fun nt => no_tR u nt hu.2,
            fun q => by have := hu.1; rw [q,ctx.be0] at this; omega,
            fun q => by have := hu.1; rw [q,ctx.bg0] at this; omega,
            fun q => by have := hu.1; rw [q,br] at this; omega,
            fun q => by have := hu.1; rw [q,ctx.bh0] at this; omega⟩
        exact ex_h.elim (fun hr => .inr (.inl hr)) fun ⟨v,l,hv,ov,vr,ve,_,vg,vh,L,pv⟩ =>
          .inr (.inr ⟨ctx.he_ne,ctx.hg_ne,v,l,hv,ov,vr,ve,vg,vh,L,pv.1,pv.2.1,pv.2.2.1⟩)
    obtain ⟨c,hc⟩ := menger_B_pairs_cut ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr wr n12 o1.1.1 o2.1.1
      x1p.1 x1p.2.1 x1p.2.2.1 x1p.2.2.2 x2p.1 x2p.2.1 x2p.2.2.1 x2p.2.2.2 (F:=Ne G B e)
      (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
        fun q => by have := ht.1; rw [q,br] at this; omega,
        hw.elim (fun q => fun k => by have := ht.1; rw [k,q,ctx.bg0] at this; omega)
          (fun q => fun k => by have := ht.1; rw [k,q.1,ctx.bh0] at this; omega)⟩)
      rem4 (S:=SnoR G r B) (fun v hv => have p := ctx.snoR_props hv;
        ⟨p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.2,hw.elim (fun q => q ▸ p.2.2.2.1) fun q => q.1 ▸ p.2.2.2.2.1⟩)
      exit_w
    refine ⟨c,hc.imp (fun ⟨cx,nw⟩ => ⟨cx,fun p => nw ((keepTo p).mono fun v hv =>
        ⟨⟨hv.1.1,fun wr => no_tR x1 o1.1 (way_join (hv.2.mono fun _ q => q.1) hv.1.1 wr)⟩,hv.1.2⟩)⟩)
      (fun ⟨cx,nw⟩ => ⟨cx,fun p => nw ((keepTo p).mono fun v hv =>
        ⟨⟨hv.1.1,fun wr => no_tR x2 o2.1 (way_join (hv.2.mono fun _ q => q.1) hv.1.1 wr)⟩,hv.1.2⟩)⟩)⟩
  -- Helper: `¬ Way G O g x` for ANY `x ∈ OddNe` implies `False` (via `stack_cut_h` / `pair_cut_target`)?
  -- Specifically, if EVERY `x ∈ OddNe` with `P_ok x` has `¬ Way G O g x`, and `OddNe ∧ P_ok` has either a stack `≥ 4` or two distinct sites, then `False`!
  -- ============================================================================
  -- SUBCASE B: `∑_{Ne} A t = 1` (unique `x1 ∈ Ne` with `A x1 = 1`)
  -- ============================================================================
  by_cases hasA : 1 ≤ total G.verts (fun t => if Ne G B e t then A t else 0)
  · obtain ⟨x1,nx1,ax1_pos⟩ := exists_of_total_pos (G:=G) (P:=Ne G B e) (f:=A) (by omega)
    -- Every `x ∈ OddNe` with `x ≠ x1 ∨ 4 ≤ B x1` satisfies `¬ Way G O g x` via `load6_with_Bg1` (`5 + 1 = 6`)!
    have no_g_of_ok : ∀ x, OddNe x → (x ≠ x1 ∨ 4 ≤ B x1) → ¬ Way G (fun v => B v % 2 = 1) g x := fun x ox hok wgx => by
      have xg : x ≠ g := fun q => by have := ox.1.1; rw [q,ctx.bg0] at this; omega
      obtain ⟨B',l1,bg',bx',rest⟩ := odd_walk_to_even ctx.L.s.bad br (fun _ h => h) xg ox.1.1 (by rw [ctx.bg0]) wgx
      let F' : V → Prop := fun t => Ne G B e t ∧ (t = x → 4 ≤ B x)
      refine load6_with_Bg1 l1 ctx.C.er ctx.eg ctx.gr (by omega) (F:=F') (fun t ht => ?_) ?_ ?_
      · have tg : t ≠ g := fun q => by have := ht.1.1; rw [q,ctx.bg0] at this; omega
        have tr : t ≠ r := fun q => by have := ht.1.1; rw [q,br] at this; omega
        refine ⟨?_,ht.1.2,tg,tr⟩
        by_cases tx : t = x
        · subst tx; have := ht.2 rfl; omega
        · have := (rest t tx tg).1; have := ht.1.1; omega
      · -- `5 ≤ ∑_{F'} B' t / 2`!
        have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
            total G.verts (fun t => if F' t then B' t / 2 else 0) + 1 := by
          have one : total G.verts (fun t => if t = x then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete x) 1
          rw [← one,← total_add]
          refine total_le_total fun t _ => ?_
          by_cases ht : Ne G B e t
          · rw [if_pos ht]
            by_cases tx : t = x
            · subst tx; rw [if_pos rfl]
              by_cases p4 : 4 ≤ B t
              · rw [if_pos (show F' t from ⟨ht,fun _ => p4⟩),bx']; omega
              · rw [if_neg (fun k => p4 (k.2 rfl))]; omega
            · have tg : t ≠ g := fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega
              rw [if_neg tx,if_pos (show F' t from ⟨ht,fun k => (tx k).elim⟩)]
              have := (rest t tx tg).1; omega
          · rw [if_neg ht,if_neg (fun k => ht k.1)]; omega
        exact Nat.le_trans (m:=total G.verts (fun t => if F' t then B' t / 2 else 0)) (by omega)
          (Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _))
      · -- `6 ≤ 0 + 0 + 5 + 1` (since `F' x1 ∧ 1 ≤ A x1`)!
        have fx1 : F' x1 := ⟨nx1,fun q => hok.resolve_left (fun h => h q.symm) |> fun h4 => q ▸ h4⟩
        have ge1 : 1 ≤ sites G (fun t => F' t ∧ 1 ≤ A t) := sites_ge_one (G:=G) (P:=fun t => F' t ∧ 1 ≤ A t) ⟨fx1,ax1_pos⟩
        have h5 : 5 ≤ total G.verts (fun t => if F' t then B' t / 2 else 0) := by
          have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
              total G.verts (fun t => if F' t then B' t / 2 else 0) + 1 := by
            have one : total G.verts (fun t => if t = x then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete x) 1
            rw [← one,← total_add]
            refine total_le_total fun t _ => ?_
            by_cases ht : Ne G B e t
            · rw [if_pos ht]
              by_cases tx : t = x
              · subst tx; rw [if_pos rfl]
                by_cases p4 : 4 ≤ B t
                · rw [if_pos (show F' t from ⟨ht,fun _ => p4⟩),bx']; omega
                · rw [if_neg (fun k => p4 (k.2 rfl))]; omega
              · have tg : t ≠ g := fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega
                rw [if_neg tx,if_pos (show F' t from ⟨ht,fun k => (tx k).elim⟩)]
                have := (rest t tx tg).1; omega
            · rw [if_neg ht,if_neg (fun k => ht k.1)]; omega
          omega
        refine Nat.le_trans (m:=2 * A e + B' e + total G.verts (fun t => if F' t then B' t / 2 else 0) +
          min 2 (sites G (fun t => F' t ∧ 1 ≤ A t))) (by omega) ?_
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _)) _) _
    -- Now find an `x ∈ OddNe` with `x ≠ x1 ∨ 4 ≤ B x1` that ALSO has a 1-cut `ch` to `h`!
    by_cases h_root : G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h
    · by_cases stk_ok : ∃ x, OddNe x ∧ (x ≠ x1 ∨ 4 ≤ B x1) ∧ 4 ≤ B x
      · obtain ⟨x,ox,hok,px4⟩ := stk_ok
        obtain ⟨ch,chx,nwh⟩ := stack_cut_h ox px4 h_root
        exact close_one_cut ox.2 (no_tR x ox.1) chx (fun p => no_g_of_ok x ox hok (p.mono fun _ q => q.1)) (fun _ => nwh)
      · -- Every `x ∈ OddNe` with `x ≠ x1 ∨ 4 ≤ B x1` has `B x = 3` (`B x / 2 = 1`)!
        -- Since `w_oddNe ≥ 5` and `B x1 / 2 ≤ 1` if `x1 ∈ OddNe` (else `4 ≤ B x1`, contradicting `stk_ok`!),
        -- there are at least `5 - 1 = 4 ≥ 2` distinct `x ∈ OddNe \ {x1}`!
        have bx1_le : OddNe x1 → B x1 / 2 ≤ 1 := fun ox1 =>
          Classical.byContradiction fun h => stk_ok ⟨x1,ox1,.inr (by omega),by omega⟩
        have ge4 : 4 ≤ total G.verts (fun t => if OddNe t ∧ t ≠ x1 then B t / 2 else 0) := by
          have sp := total_split_pred (G:=G) OddNe (fun t => t = x1) (fun t => B t / 2)
          have le1 : total G.verts (fun t => if OddNe t ∧ t = x1 then B t / 2 else 0) ≤ 1 := by
            have h := total_le_total (xs:=G.verts) (f:=fun t => if OddNe t ∧ t = x1 then B t / 2 else 0)
              (g:=fun t => if t = x1 then 1 else 0) fun t _ => by
                by_cases tx : t = x1
                · subst tx; rw [if_pos rfl]
                  by_cases ox1 : OddNe t
                  · rw [if_pos ⟨ox1,rfl⟩]; exact bx1_le ox1
                  · rw [if_neg (fun q => ox1 q.1)]; exact Nat.zero_le _
                · simp [tx]
            rwa [total_ite_eq G.nodup (G.complete x1) 1] at h
          have e1 : total G.verts (fun t => if OddNe t ∧ t ≠ x1 then B t / 2 else 0) =
              total G.verts (fun t => if OddNe t ∧ ¬ t = x1 then B t / 2 else 0) := total_congr fun t _ => ite_any _ _ _ _
          omega
        obtain ⟨y1,⟨oy1,ny1⟩,_⟩ := exists_of_total_pos (G:=G) (P:=fun t => OddNe t ∧ t ≠ x1) (f:=fun t => B t / 2) (by omega)
        have by1 : B y1 / 2 = 1 := by
          have : ¬ 4 ≤ B y1 := fun h => stk_ok ⟨y1,oy1,.inl ny1,h⟩
          have := oy1.1.1; omega
        obtain ⟨y2,⟨oy2,ny2⟩,n21,_⟩ := exists_ne_of_total_gt (G:=G) (P:=fun t => OddNe t ∧ t ≠ x1) (f:=fun t => B t / 2) (x:=y1) (by omega)
        obtain ⟨ch,hch⟩ := pair_cut_target oy1 oy2 n21.symm (.inr ⟨rfl,h_root⟩)
        rcases hch with ⟨c1,nw1⟩ | ⟨c2,nw2⟩
        · exact close_one_cut oy1.2 (no_tR y1 oy1.1) c1 (fun p => no_g_of_ok y1 oy1 (.inl ny1) (p.mono fun _ q => q.1)) (fun _ => nw1)
        · exact close_one_cut oy2.2 (no_tR y2 oy2.1) c2 (fun p => no_g_of_ok y2 oy2 (.inl ny2) (p.mono fun _ q => q.1)) (fun _ => nw2)
    · -- `¬ (h ∼ r ∨ Way G O r h)`: pick ANY `x ∈ OddNe` with `x ≠ x1 ∨ 4 ≤ B x1`!
      have ex_ok : ∃ x, OddNe x ∧ (x ≠ x1 ∨ 4 ≤ B x1) := by
        by_cases h4 : 4 ≤ B x1
        · obtain ⟨x,ox,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
          exact ⟨x,ox,.inr h4⟩
        · have le1 : total G.verts (fun t => if OddNe t ∧ t = x1 then B t / 2 else 0) ≤ 1 := by
            have h := total_le_total (xs:=G.verts) (f:=fun t => if OddNe t ∧ t = x1 then B t / 2 else 0)
              (g:=fun t => if t = x1 then 1 else 0) fun t _ => by
                by_cases tx : t = x1
                · subst tx; rw [if_pos rfl]
                  by_cases ox1 : OddNe t
                  · rw [if_pos ⟨ox1,rfl⟩]; omega
                  · rw [if_neg (fun q => ox1 q.1)]; exact Nat.zero_le _
                · simp [tx]
            rwa [total_ite_eq G.nodup (G.complete x1) 1] at h
          have sp := total_split_pred (G:=G) OddNe (fun t => t = x1) (fun t => B t / 2)
          obtain ⟨x,⟨ox,nx⟩,_⟩ := exists_of_total_pos (G:=G) (P:=fun t => OddNe t ∧ ¬ t = x1) (f:=fun t => B t / 2) (by omega)
          exact ⟨x,ox,.inl nx⟩
      obtain ⟨x,ox,hok⟩ := ex_ok
      exact close_one_cut ox.2 (no_tR x ox.1) (adj_ne ox.1.2).symm
        (fun p => no_g_of_ok x ox hok (p.mono fun _ q => q.1)) (fun hr _ => h_root hr)
  -- ============================================================================
  -- SUBCASE C: `∑_{Ne} A t = 0` (`A e = 0`, ALL pairs are bare!)
  -- ============================================================================
  have all_bare : ∀ t, 2 ≤ B t → A t = 0 := fun t pt => by
    have nt := pair_in_Ne t pt
    apply Nat.eq_zero_of_not_pos; intro pos
    have le := le_total_of_mem (f:=fun u => if Ne G B e u then A u else 0) (G.complete t)
    rw [if_pos nt] at le; omega
  -- By `L.spread`, there are AT LEAST TWO distinct pairs (`|BarePair| ≥ 2`)!
  have bare_ge2 : 2 ≤ sites G (BarePair A B) := by
    obtain ⟨x1,ox1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
    obtain ⟨x2,px2,n21⟩ := ctx.L.spread x1
    exact sites_ge_two (G:=G) n21.symm ⟨all_bare x1 ox1.1.1,ox1.1.1⟩ ⟨all_bare x2 px2,px2⟩
  -- Helper: `¬ Way G O g x` for EVERY `x ∈ OddNe` -> `False`!
  have kill_of_no_g : (∀ x, OddNe x → ¬ Way G (fun v => B v % 2 = 1) g x) → False := fun hng => by
    by_cases h_root : G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h
    · by_cases stk : ∃ x, OddNe x ∧ 4 ≤ B x
      · obtain ⟨x,ox,px4⟩ := stk
        obtain ⟨ch,chx,nwh⟩ := stack_cut_h ox px4 h_root
        exact close_one_cut ox.2 (no_tR x ox.1) chx (fun p => hng x ox (p.mono fun _ q => q.1)) (fun _ => nwh)
      · obtain ⟨x1,o1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
        have b1 : B x1 / 2 = 1 := by have : ¬ 4 ≤ B x1 := fun h => stk ⟨x1,o1,h⟩; have := o1.1.1; omega
        obtain ⟨x2,o2,n21,_⟩ := exists_ne_of_total_gt (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (x:=x1) (by omega)
        obtain ⟨ch,hch⟩ := pair_cut_target o1 o2 n21.symm (.inr ⟨rfl,h_root⟩)
        rcases hch with ⟨c1,nw1⟩ | ⟨c2,nw2⟩
        · exact close_one_cut o1.2 (no_tR x1 o1.1) c1 (fun p => hng x1 o1 (p.mono fun _ q => q.1)) (fun _ => nw1)
        · exact close_one_cut o2.2 (no_tR x2 o2.1) c2 (fun p => hng x2 o2 (p.mono fun _ q => q.1)) (fun _ => nw2)
    · obtain ⟨x1,o1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
      exact close_one_cut o1.2 (no_tR x1 o1.1) (adj_ne o1.1.2).symm
        (fun p => hng x1 o1 (p.mono fun _ q => q.1)) (fun hr _ => h_root hr)
  -- Helper: `¬ (h ∼ r ∨ Way G O r h)` -> `False` (cut `g` via stack or two pairs -> `≤ 5` gates)!
  by_cases h_root : G.adj h r ∨ Way G (fun v => B v % 2 = 1) r h
  · -- Subcase C1: `¬ G.adj h r` (so `Way G O r h` holds!) -> ONE-SHOT `common_gate` ON `ZL ∪ {h}` (size `≤ 4 + 1 = 5`).
    by_cases hhr : G.adj h r
    · -- Subcase C2: `G.adj h r` (`h ∼ r`, so `f ≁ h` by `ctx.nfh_of_hr`!)
      have nfh : ¬ G.adj f h := ctx.nfh_of_hr hhr
      -- Compute `sites OddNe + sites Hfree = A f + A h + 2`!
      have hole_split_W0 : sites G OddNe + sites G (Hfree A B) = A f + A h + 2 := by
        have heq := ctx.hole_eq
        rw [ae0] at heq
        have sp : sites G (Hole A B) = sites G OddNe + sites G (Hfree A B) := by
          unfold sites; rw [← total_add]
          refine total_congr fun v _ => ?_
          by_cases hv : Hole A B v
          · have av0 : A v = 0 := by have := hv.1; have := ctx.L.one v; omega
            have ov : B v % 2 = 1 := hv.2
            by_cases pv : 2 ≤ B v
            · simp [OddNe,Hfree,hv,pair_in_Ne v pv,ov,av0,show B v ≠ 1 by omega]
            · have n1 : ¬ OddNe v := fun q => pv q.1.1
              have y2 : Hfree A B v := ⟨av0,by omega⟩
              simp [hv,n1,y2]
          · have no1 : ¬ OddNe v := fun q => hv ⟨by rw [all_bare v q.1.1],q.2⟩
            have no2 : ¬ Hfree A B v := fun q => hv ⟨by have := q.1; omega,by have := q.2; omega⟩
            simp [hv,no1,no2]
        omega
      -- Every `x ∈ OddNe` satisfies `no_solid_g_way` (`6 - 1 = 5 ≥ 4`)!
      have no_sol_g : ∀ x q, OddNe x → G.adj q g → 1 ≤ A q → B q % 2 = 1 → ¬ Way G (fun v => B v % 2 = 1) q x := fun x q ox qg aq oq w => by
        refine ctx.no_solid_g_way ox.1.1 ox.2 qg aq oq ?_ w
        have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
            total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then (if t = x then B t - 2 else B t) / 2 else 0) + 1 := by
          have one : total G.verts (fun t => if t = x then 1 else 0) = 1 := total_ite_eq G.nodup (G.complete x) 1
          rw [← one,← total_add]
          refine total_le_total fun t _ => ?_
          by_cases ht : Ne G B e t
          · have ht' : 2 ≤ B t ∧ G.adj t e := ht
            rw [if_pos ht,if_pos ht']; by_cases tx : t = x <;> simp [tx] <;> omega
          · have ht' : ¬ (2 ≤ B t ∧ G.adj t e) := ht
            rw [if_neg ht,if_neg ht']; omega
        omega
      -- So every `Way G O g x` (`x ∈ OddNe`) ends at a free hole `q ∈ Hfree` with `q ∼ g`!
      have way_g_ends_free : ∀ x, OddNe x → Way G (fun v => B v % 2 = 1) g x → ∃ q, Hfree A B q ∧ G.adj q g ∧ Way G (fun v => B v % 2 = 1) q x := fun x ox w => by
        obtain ⟨q,qg,oq,_,wq⟩ := ctx.way_to_g_end ox.1.1 w
        have aq0 : A q = 0 := by
          apply Nat.eq_zero_of_not_pos; intro pos
          exact no_sol_g x q ox qg pos oq wq
        have bq1 : B q = 1 := by
          apply Classical.byContradiction; intro h1
          exact ctx.no_pair_g q (by omega) qg
        exact ⟨q,⟨aq0,bq1⟩,qg,wq⟩
      -- If no free hole touches `g`, `kill_of_no_g` closes this branch immediately.
      by_cases has_qg : ∃ qg, Hfree A B qg ∧ G.adj qg g
      · obtain ⟨qg,hqg,qgg⟩ := has_qg
        -- Helper: if `qg` is the UNIQUE free hole adjacent to `g`, finish via `menger_B_cut_gh_k3` or `menger_B_cut_gh_k3_Bf2` or 1-cut!
        have finish_uniq_qg : (∀ v, Hfree A B v → G.adj v g → v = qg) → False := fun uniq_g => by
          -- First: if `sites OddNe = 1` (`B f = 2`, `OddNe = {x1}`, `B x1 = 11`): use `menger_B_cut_gh_k3_Bf2`!
          by_cases odd1 : sites G OddNe ≤ 1
          · obtain ⟨x1,ox1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
            have only_x1 : ∀ t, OddNe t → t = x1 := sites_mem_of_le_one ox1 odd1
            have bf2 : B f = 2 := by
              obtain ⟨x2,px2,n21⟩ := ctx.L.spread x1
              have nx2 := pair_in_Ne x2 px2
              have x2f : x2 = f := Classical.byContradiction fun nf => n21 (only_x1 x2 ⟨nx2,odd_of_nef x2 nx2 nf⟩)
              subst x2f; have := ctx.C.ef; omega
            have bx1_5 : B x1 / 2 = 5 := by
              have eq : total G.verts (fun t => if OddNe t then B t / 2 else 0) = B x1 / 2 := by
                rw [← total_ite_eq G.nodup (G.complete x1) (B x1 / 2)]
                exact total_congr fun t _ => by
                  by_cases ht : OddNe t
                  · rw [if_pos ht,only_x1 t ht,if_pos rfl]
                  · rw [if_neg ht,if_neg fun q : t = x1 => ht (q ▸ ox1)]
              omega
            obtain ⟨ch,chx,nwh⟩ := stack_cut_h ox1 (by omega) (.inl hhr)
            have x1f : x1 ≠ f := fun q => by have := ox1.2; rw [q] at this; have := ctx.C.ef; omega
            let Sc : V → Prop := fun v => SnoR G r B v ∧ (G.adj v g → A v = 0)
            have way_to_Sc : ∀ {w c : V}, ¬ Way G (fun v => Sc v ∧ v ≠ c) w x1 →
                ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) w x1 := fun {w c} no p =>
              no ((keepTo p).mono fun v hv =>
                ⟨⟨⟨hv.1.1,fun wr => no_tR x1 ox1.1 (way_join (hv.2.mono fun _ q => q.1) hv.1.1 wr)⟩,
                  fun vg => Nat.eq_zero_of_not_pos fun pos => no_sol_g x1 v ox1 vg pos hv.1.1 (hv.2.mono fun _ q => q.1)⟩,
                 hv.1.2⟩)
            have way_to_Sc_f : ∀ {w c1 c2 : V}, ¬ Way G (fun v => (Sc v ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) w x1 →
                ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) w x1 := fun {w c1 c2} no p => by
              -- For any internal vertex `v` of `p` with `v ≠ f`: either `Way G O v x1` or `Way G O v f`!
              have no_sol_g_f : ∀ q, G.adj q g → 1 ≤ A q → B q % 2 = 1 → ¬ Way G (fun v => B v % 2 = 1) q f := fun q qg aq oq wf => by
                have qne : q ≠ e := fun k => by rw [k,ctx.be0] at oq; omega
                have fq : f ≠ q := fun k => ctx.nfg (k ▸ qg)
                refine unit_to_hub_door ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr qg aq oq qne fq (by omega) ctx.C.ne.symm
                  (wf.mono fun v ov => ⟨ov,fun k => by rw [k,ctx.be0] at ov; omega⟩)
                  (F:=fun t => t = x1)
                  (fun t ht => by subst ht; exact ⟨ox1.1.1,ox1.1.2,fun k => by have := ox1.1.1; rw [k,ctx.bg0] at this; omega,
                    fun k => ctx.no_pair_g t ox1.1.1 (k ▸ qg),fun k => (x1f k).elim⟩) ?_
                have eq : total G.verts (fun t => if t = x1 then A t + (if t = f then B t - 2 else B t) / 2 else 0) =
                    A x1 + B x1 / 2 := by
                  rw [← total_ite_eq G.nodup (G.complete x1) (A x1 + B x1 / 2)]
                  exact total_congr fun t _ => by by_cases tx : t = x1 <;> simp [tx,x1f]
                refine Nat.le_trans (m:=A x1 + B x1 / 2) (by omega) (Nat.le_trans ?_ (Nat.le_add_left _ _))
                rw [← eq]
                exact Nat.le_of_eq (total_congr fun t _ => by by_cases tx : t = x1 <;> simp [tx])
              refine no ((keepTo p).mono fun v hv => ?_)
              refine ⟨?_,hv.1.2.1,hv.1.2.2⟩
              rcases hv.1.1 with ov | rfl
              · left
                rcases meet_at f (hv.2.rev) with w1 | w1
                · have wO : Way G (fun v => B v % 2 = 1) v x1 := w1.rev.mono fun u hu => hu.1.1.resolve_right hu.2
                  exact ⟨⟨ov,fun wr => no_tR x1 ox1.1 (way_join wO ov wr)⟩,
                    fun vg => Nat.eq_zero_of_not_pos fun pos => no_sol_g x1 v ox1 vg pos ov wO⟩
                · have wO : Way G (fun v => B v % 2 = 1) v f := w1.rev.mono fun u hu => hu.1.1.resolve_right hu.2
                  exact ⟨⟨ov,fun wr => no_fR (way_join wO ov wr)⟩,
                    fun vg => Nat.eq_zero_of_not_pos fun pos => no_sol_g_f v vg pos ov wO⟩
              · exact .inr rfl
            have rem_e : 2 ≤ total G.verts (fun t => if OddNe t then B t / 2 - single x1 2 t else 0) := by
              have eq : total G.verts (fun t => if OddNe t then B t / 2 - single x1 2 t else 0) = B x1 / 2 - 2 := by
                rw [← total_ite_eq G.nodup (G.complete x1) (B x1 / 2 - 2)]
                exact total_congr fun t _ => by
                  by_cases ht : OddNe t
                  · rw [if_pos ht,only_x1 t ht,if_pos rfl]; simp [single]
                  · rw [if_neg ht,if_neg fun q : t = x1 => ht (q ▸ ox1)]
              omega
            rcases ctx.menger_B_cut_gh_k3_Bf2 x1f (adj_ne ox1.1.2) (by omega) bf2 (S:=Sc)
              (fun v hv => ctx.snoR_props hv.1) nfh
              (fun v hv vg => uniq_g v ⟨hv.2 vg,Classical.byContradiction fun h1 => ctx.no_pair_g v (by have := hv.1.1; omega) vg⟩ vg)
              ⟨ch,chx,fun p => nwh (p.mono fun v hv => ⟨hv.1.1.1,hv.2⟩)⟩
              (F:=OddNe) (fun t ht => ⟨ht.1.2,fun q => by have := ht.1.1; rw [q,ctx.bg0] at this; omega,
                fun q => by have := ht.1.1; rw [q,ctx.bh0] at this; omega,
                fun q => by have := ht.1.1; rw [q,br] at this; omega,
                fun q => by have := ht.2; rw [q] at this; have := ctx.C.ef; omega⟩)
              (Nat.le_trans rem_e (Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _))) (.inl hhr) with
              ⟨c,cx,nwg,nwh'⟩ | ⟨c1,c2,n1,n2,nwg,nwh'⟩
            · exact close_one_cut ox1.2 (no_tR x1 ox1.1) cx (way_to_Sc nwg) (fun _ => way_to_Sc nwh')
            · exact close_two_cut_with_f (.inl ox1.2) (no_tR x1 ox1.1) n1 n2 (way_to_Sc_f nwg) (fun _ => way_to_Sc_f nwh')
          · -- `sites OddNe ≥ 2`!
            -- Note: `B f = 0`! (Since if `B f = 2`, `A f = 0`, so `hole_split_W0`: `2 + sites Hfree ≤ A h + 2 ≤ 3` -> `sites Hfree ≤ 1`,
            -- actually `B f = 2` IS STILL POSSIBLE if `A h = 1` and `sites OddNe = 2` and `sites Hfree = 1`!
            by_cases hf1_ah1 : A h = 1 ∧ sites G (Hfree A B) ≤ 1
            · -- `{qg}` cuts `x1` from BOTH `g` (via `uniq_g`) AND `h` (via `csite_free`)!
              obtain ⟨x1,ox1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
              have qgx : qg ≠ x1 := fun q => by have := ox1.1.1; rw [← q,hqg.2] at this; omega
              have all_free : ∀ v, Hfree A B v → v = qg := sites_mem_of_le_one hqg hf1_ah1.2
              refine close_one_cut ox1.2 (no_tR x1 ox1.1) qgx (fun p => ?_) (fun _ p => ?_)
              · obtain ⟨q,hq,qg',_⟩ := way_g_ends_free x1 ox1 (p.mono fun _ k => k.1)
                obtain ⟨u,ug,hu⟩ := way_last_adj p
                rcases hu with rfl | ⟨⟨ou,uqg⟩,wu⟩
                · exact ctx.no_pair_g _ ox1.1.1 ug
                · have au0 : A u = 0 := Nat.eq_zero_of_not_pos fun pos =>
                    no_sol_g x1 u ox1 ug pos ou (wu.mono fun _ k => k.1)
                  have bu1 : B u = 1 := Classical.byContradiction fun h1 => ctx.no_pair_g u (by omega) ug
                  exact uqg (all_free u ⟨au0,bu1⟩)
              · obtain ⟨u,uh,hu⟩ := way_last_adj p
                rcases hu with rfl | ⟨⟨ou,uqg⟩,_⟩
                · exact ctx.no_pair_h _ ox1.1.1 uh
                · exact uqg (all_free u (ctx.csite_free hhr hf1_ah1.1 uh ou))
            · -- Now `B f = 0` AND `sites OddNe = 2`!
              have odd2_bf0 : sites G OddNe = 2 ∧ B f = 0 := by
                have af1 : A f ≤ 1 := ctx.L.one f
                have ah1 : A h ≤ 1 := ctx.L.one h
                have hf_ge1 : 1 ≤ sites G (Hfree A B) := by
                  have h := le_total_of_mem (f:=fun v => if Hfree A B v then 1 else 0) (G.complete qg)
                  rw [if_pos hqg] at h; exact h
                have bf_imp : 2 ≤ B f → A f = 0 := fun p => all_bare f p
                have bf_ev : B f % 2 = 0 := ctx.C.ef
                by_cases bf2 : 2 ≤ B f
                · have := bf_imp bf2
                  exfalso; apply hf1_ah1; omega
                · omega
              obtain ⟨odd2,bf0⟩ := odd2_bf0
              -- `OddNe = {x1, x2}` (`B x1 / 2 + B x2 / 2 = 6`), and `ctx.hf` gives `W_f` (using `≤ 2` pairs, all even!).
              -- First construct explicit even `W_f ≤ B` delivering `2` to `f` using `≤ 2` pairs from `{x1, x2}`:
              obtain ⟨W0,leW0,mW0,dW0,supp0⟩ := ctx.hf
              -- Normalize `W_f` to have even entries (`single t 4` or `single x1 2 + single x2 2`)!
              -- Since `B f = 0`, `supp0 ⊆ OddNe = {x1, x2}`!
              obtain ⟨x1,ox1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
              have ex_x2 : ∃ x2, OddNe x2 ∧ x2 ≠ x1 := by
                apply Classical.byContradiction; intro no
                have le1 : sites G OddNe ≤ 1 := by
                  have h := sites_mono (G:=G) (p:=OddNe) (q:=fun v => v = x1) fun v hv =>
                    Classical.byContradiction fun ne => no ⟨v,hv,ne⟩
                  rwa [sites_eq x1] at h
                omega
              obtain ⟨x2,ox2,n21⟩ := ex_x2
              have all_odd : ∀ t, OddNe t → t = x1 ∨ t = x2 := sites_mem_of_le_two (G:=G) n21.symm ox1 ox2 (by omega)
              have sum6 : B x1 / 2 + B x2 / 2 = 6 := by
                have eq : total G.verts (fun t => if OddNe t then B t / 2 else 0) = B x1 / 2 + B x2 / 2 := by
                  have h1 : total G.verts (fun t => if OddNe t then B t / 2 else 0) =
                      total G.verts (fun t => (if t = x1 then B x1 / 2 else 0) + if t = x2 then B x2 / 2 else 0) :=
                    total_congr fun t _ => by
                      by_cases e1 : t = x1
                      · subst e1; simp [ox1,n21.symm]
                      · by_cases e2 : t = x2
                        · subst e2; simp [ox2,e1]
                        · have no : ¬ OddNe t := fun q => (all_odd t q).elim e1 e2
                          simp [no,e1,e2]
                  rw [h1,total_add,total_ite_eq G.nodup (G.complete x1),total_ite_eq G.nodup (G.complete x2)]
                omega
              -- Construct clean even `W_f` supported on `{x1, x2}` delivering `2` to `f`!
              have mk_Wf : ∃ Wf : Board V, leBoard Wf B ∧ Delivers G Wf f 2 ∧
                  (∀ v, 0 < Wf v → OddNe v ∧ 2 ≤ B v) ∧ (∀ v, Wf v % 2 = 0) ∧
                  total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 else 0) = 4 := by
                have supp_odd : ∀ v, 0 < W0 v → OddNe v ∧ G.adj v f := fun v pos => by
                  obtain ⟨pv,vf⟩ := supp0 v pos
                  have nf : v ≠ f := fun q => by rw [q,bf0] at pv; omega
                  exact ⟨⟨pair_in_Ne v pv,odd_of_nef v (pair_in_Ne v pv) nf⟩,vf.resolve_right nf⟩
                by_cases both : G.adj x1 f ∧ G.adj x2 f
                · let Wf := addBoard (single x1 2) (single x2 2)
                  refine ⟨Wf,fun v => by
                      simp only [Wf,addBoard,single]
                      by_cases e1 : v = x1
                      · subst e1; rw [if_pos rfl,if_neg n21.symm]; have := ox1.1.1; omega
                      · by_cases e2 : v = x2
                        · subst e2; rw [if_neg e1,if_pos rfl]; have := ox2.1.1; omega
                        · rw [if_neg e1,if_neg e2]; omega,
                    plus_two (pass_one both.1 (lone x1 2)) (pass_one both.2 (lone x2 2)),
                    fun v hv => by
                      simp only [Wf,addBoard,single] at hv
                      by_cases e1 : v = x1
                      · subst e1; exact ⟨ox1,ox1.1.1⟩
                      · by_cases e2 : v = x2
                        · subst e2; exact ⟨ox2,ox2.1.1⟩
                        · rw [if_neg e1,if_neg e2] at hv; omega,
                    fun v => by
                      simp only [Wf,addBoard,single]
                      split <;> split <;> omega,
                    ?_⟩
                  have eq : total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 else 0) =
                      (B x1 - 2) / 2 + (B x2 - 2) / 2 := by
                    have h1 : total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 else 0) =
                        total G.verts (fun t => (if t = x1 then (B x1 - 2) / 2 else 0) +
                          if t = x2 then (B x2 - 2) / 2 else 0) := total_congr fun t _ => by
                      by_cases e1 : t = x1
                      · subst e1; simp [ox1,Wf,addBoard,single,n21.symm]
                      · by_cases e2 : t = x2
                        · subst e2; simp [ox2,Wf,addBoard,single,e1]
                        · have no : ¬ OddNe t := fun q => (all_odd t q).elim e1 e2
                          simp [no,e1,e2]
                    rw [h1,total_add,total_ite_eq G.nodup (G.complete x1),total_ite_eq G.nodup (G.complete x2)]
                  rw [eq]; have := ox1.1.1; have := ox2.1.1; omega
                · -- Only ONE of `x1, x2` is adjacent to `f`! That vertex must have `4 ≤ B` (since `W0` is supported on it)!
                  have one_stk : (G.adj x1 f ∧ 4 ≤ B x1) ∨ (G.adj x2 f ∧ 4 ≤ B x2) := by
                    have aux_ge4 : ∀ {a : V}, (∀ v, 0 < W0 v → v = a) → G.adj a f ∧ 4 ≤ B a := fun {a} only_a => by
                      have m4 : 4 ≤ mass G W0 := by
                        obtain ⟨E,p,ef2⟩ := dW0
                        have drop : ∀ {X Y : Board V}, Reach G X Y → Y f + mass G Y ≤ X f + mass G X := fun r_ => arrive f r_
                        have hb := drop p
                        have w0f : W0 f = 0 := by have := leW0 f; omega
                        have em2 : 2 ≤ mass G E := Nat.le_trans ef2 (le_total_of_mem (G.complete f))
                        omega
                      have wa : mass G W0 = W0 a := by
                        unfold mass
                        have eq : total G.verts W0 = total G.verts (fun v => if v = a then W0 a else 0) :=
                          total_congr fun v _ => by
                            by_cases va : v = a
                            · subst va; simp
                            · rw [if_neg va]; exact Nat.eq_zero_of_not_pos fun pos => va (only_a v pos)
                        rw [eq,total_ite_eq G.nodup (G.complete a)]
                      have pos_a : 0 < W0 a := by omega
                      exact ⟨(supp_odd a pos_a).2,by have := leW0 a; omega⟩
                    by_cases a1 : G.adj x1 f
                    · have na2 : ¬ G.adj x2 f := fun h => both ⟨a1,h⟩
                      exact .inl (aux_ge4 fun v pos => (all_odd v (supp_odd v pos).1).resolve_right fun q => na2 (q ▸ (supp_odd v pos).2))
                    · exact .inr (aux_ge4 fun v pos => (all_odd v (supp_odd v pos).1).resolve_left fun q => a1 (q ▸ (supp_odd v pos).2))
                  have build_stk : ∀ {a b : V}, OddNe a → OddNe b → a ≠ b → B a / 2 + B b / 2 = 6 →
                      (∀ t, OddNe t → t = a ∨ t = b) → G.adj a f → 4 ≤ B a →
                      ∃ Wf : Board V, leBoard Wf B ∧ Delivers G Wf f 2 ∧
                        (∀ v, 0 < Wf v → OddNe v ∧ 2 ≤ B v) ∧ (∀ v, Wf v % 2 = 0) ∧
                        total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 else 0) = 4 :=
                    fun {a b} oa ob ab sab hall af pa4 => by
                      let Wf := single a 4
                      refine ⟨Wf,fun v => by
                          simp only [Wf,single]
                          by_cases q : v = a
                          · rw [if_pos q,q]; exact pa4
                          · rw [if_neg q]; exact Nat.zero_le _,
                        pass_two af (lone a 4),
                        fun v hv => by
                          have q : v = a := Classical.byContradiction fun q => by
                            have z : Wf v = 0 := by simp only [Wf,single]; exact if_neg q
                            rw [z] at hv; exact Nat.lt_irrefl 0 hv
                          rw [q]; exact ⟨oa,oa.1.1⟩,
                        fun v => by simp only [Wf,single]; split <;> omega,?_⟩
                      have eq : total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 else 0) =
                          (B a - 4) / 2 + B b / 2 := by
                        have h1 : total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 else 0) =
                            total G.verts (fun t => (if t = a then (B a - 4) / 2 else 0) +
                              if t = b then B b / 2 else 0) := total_congr fun t _ => by
                          by_cases e1 : t = a
                          · subst e1; simp [oa,Wf,single,ab]
                          · by_cases e2 : t = b
                            · subst e2; simp [ob,Wf,single,e1]
                            · have no : ¬ OddNe t := fun q => (hall t q).elim e1 e2
                              simp [no,e1,e2]
                        rw [h1,total_add,total_ite_eq G.nodup (G.complete a),total_ite_eq G.nodup (G.complete b)]
                      rw [eq]; omega
                  rcases one_stk with ⟨a1,p1⟩ | ⟨a2,p2⟩
                  · exact build_stk ox1 ox2 n21.symm sum6 all_odd a1 p1
                  · exact build_stk ox2 ox1 n21 (by omega) (fun t ht => (all_odd t ht).symm) a2 p2
              obtain ⟨Wf,leWf,dWf,wf_supp,wf_ev,rem4_all⟩ := mk_Wf
              -- Pick `x ∈ {x1, x2}` with `2 ≤ (B x - Wf x) / 2` (since `(B x1 - Wf x1)/2 + (B x2 - Wf x2)/2 = 4`)!
              have pick_x : ∃ x, OddNe x ∧ 2 ≤ (B x - Wf x) / 2 := by
                have eq : (B x1 - Wf x1) / 2 + (B x2 - Wf x2) / 2 = 4 := by
                  have h1 : total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 else 0) =
                      total G.verts (fun t => (if t = x1 then (B x1 - Wf x1) / 2 else 0) +
                        if t = x2 then (B x2 - Wf x2) / 2 else 0) := total_congr fun t _ => by
                    by_cases e1 : t = x1
                    · subst e1; simp [ox1,n21.symm]
                    · by_cases e2 : t = x2
                      · subst e2; simp [ox2,e1]
                      · have no : ¬ OddNe t := fun q => (all_odd t q).elim e1 e2
                        simp [no,e1,e2]
                  rw [h1,total_add,total_ite_eq G.nodup (G.complete x1),total_ite_eq G.nodup (G.complete x2)] at rem4_all
                  exact rem4_all
                by_cases h1 : 2 ≤ (B x1 - Wf x1) / 2
                · exact ⟨x1,ox1,h1⟩
                · exact ⟨x2,ox2,by omega⟩
              obtain ⟨x,ox,rem_x⟩ := pick_x
              have px4 : 4 ≤ B x := by omega
              obtain ⟨ch,chx,nwh⟩ := stack_cut_h ox px4 (.inl hhr)
              have xf : x ≠ f := fun q => by have := ox.2; rw [q,bf0] at this; omega
              have xe : x ≠ e := adj_ne ox.1.2
              have xg : x ≠ g := fun q => by have := ox.1.1; rw [q,ctx.bg0] at this; omega
              have xh : x ≠ h := fun q => by have := ox.1.1; rw [q,ctx.bh0] at this; omega
              have xr : x ≠ r := fun q => by have := ox.1.1; rw [q,br] at this; omega
              let Sc : V → Prop := fun v => SnoR G r B v ∧ (G.adj v g → A v = 0)
              have no_sol_g_f : ∀ q, G.adj q g → 1 ≤ A q → B q % 2 = 1 → ¬ Way G (fun v => B v % 2 = 1) q f := fun q qg aq oq wf => by
                -- Relay `Wf` to `(f, 1)` (leaving `4` pairs in `OddNe`), then `unit_to_hub_door` at `f` (`2 ≤ B' f`, `4` pairs at `e`)!
                have l0 : ¬ Solves (Cart G K2Graph) (two A (fun v => (B v - Wf v) + if v = f then 2 else 0)) (r,0) := by
                  intro hw
                  obtain ⟨E,p,two_f⟩ := dWf
                  obtain ⟨X,px',x1_,_⟩ := reach_lift_fibre G K2Graph 1 p (two (fun _ => 0) Wf) (two_one _ _)
                  have le1 : leBoard (two A (fun v => (B v - Wf v) + if v = f then 2 else 0))
                      (addBoard X (two A (fun v => B v - Wf v))) := fun ⟨v,i⟩ => by
                    by_cases i0 : i = 0
                    · subst i0; simp [Seven.two,addBoard]
                    · have i1 : i = 1 := by omega
                      subst i1
                      by_cases vf : v = f
                      · subst vf; have hf' : X (v,1) = E v := congrFun x1_ v
                        have h10 : (1 : Fin 2) ≠ 0 := by decide
                        simp only [Seven.two,addBoard,if_neg h10,if_true,hf']; omega
                      · simp [Seven.two,addBoard,vf]
                  obtain ⟨Z',qz,hz⟩ := delivers_mono _ le1 hw
                  exact ctx.L.s.bad (delivers_mono _ (A:=addBoard (two (fun _ => 0) Wf) (two A (fun v => B v - Wf v)))
                    (fun ⟨v,i⟩ => by
                      have := leWf v; by_cases i0 : i = 0 <;> simp [Seven.two,addBoard,i0] <;> omega)
                    ⟨Z',reach_trans (reach_add (Cart G K2Graph) px' (.refl _)) qz,hz⟩)
                let B0 : Board V := fun v => (B v - Wf v) + if v = f then 2 else 0
                have b0r : B0 r = 0 := by simp [B0,ctx.C.fr.symm,br]
                have qf : q ≠ f := fun k => ctx.nfg (k ▸ qg)
                have qne : q ≠ e := fun k => by rw [k,ctx.be0] at oq; omega
                have b0_odd : ∀ v, B v % 2 = 1 → B0 v % 2 = 1 := fun v ov => by
                  have vf : v ≠ f := fun k => by rw [k,bf0] at ov; omega
                  have := wf_ev v; have := leWf v; simp only [B0,if_neg vf]; omega
                refine unit_to_hub_door l0 b0r ctx.C.er ctx.eg ctx.gr qg aq (b0_odd q oq) qne qf.symm
                  (by simp [B0]) ctx.C.ne.symm
                  (wf.mono fun v ov => ⟨b0_odd v ov,fun k => by rw [k,ctx.be0] at ov; omega⟩)
                  (F:=fun t => OddNe t ∧ 2 ≤ B t - Wf t)
                  (fun t ht => by
                    have tf : t ≠ f := fun k => by have := ht.1.2; rw [k,bf0] at this; omega
                    have tg : t ≠ g := fun k => by have := ht.1.1.1; rw [k,ctx.bg0] at this; omega
                    have tq : t ≠ q := fun k => ctx.no_pair_g t ht.1.1.1 (k ▸ qg)
                    exact ⟨by simp only [B0,if_neg tf]; exact ht.2,ht.1.1.2,tg,tq,fun k => (tf k).elim⟩) ?_
                have h4 : 4 ≤ total G.verts (fun t => if OddNe t ∧ 2 ≤ B t - Wf t then
                    A t + (if t = f then B0 t - 2 else B0 t) / 2 else 0) := by
                  rw [← rem4_all]
                  refine total_le_total fun t _ => ?_
                  by_cases ht : OddNe t
                  · have tf : t ≠ f := fun k => by have := ht.2; rw [k,bf0] at this; omega
                    rw [if_pos ht]
                    by_cases p2 : 2 ≤ B t - Wf t
                    · rw [if_pos ⟨ht,p2⟩,if_neg tf]; simp only [B0,if_neg tf]; omega
                    · rw [if_neg fun k => p2 k.2]; omega
                  · rw [if_neg ht,if_neg fun k => ht k.1]; omega
                refine Nat.le_trans h4 (Nat.le_trans ?_ (Nat.le_add_left _ _))
                exact Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _)
              have way_to_Sc : ∀ {w c : V}, ¬ Way G (fun v => Sc v ∧ v ≠ c) w x →
                  ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ c) w x := fun {w c} no p =>
                no ((keepTo p).mono fun v hv =>
                  ⟨⟨⟨hv.1.1,fun wr => no_tR x ox.1 (way_join (hv.2.mono fun _ q => q.1) hv.1.1 wr)⟩,
                    fun vg => Nat.eq_zero_of_not_pos fun pos => no_sol_g x v ox vg pos hv.1.1 (hv.2.mono fun _ q => q.1)⟩,
                   hv.1.2⟩)
              have way_to_Sc_f : ∀ {w c1 c2 : V}, ¬ Way G (fun v => (Sc v ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) w x →
                  ¬ Way G (fun v => (B v % 2 = 1 ∨ v = f) ∧ v ≠ c1 ∧ v ≠ c2) w x := fun {w c1 c2} no p => by
                refine no ((keepTo p).mono fun v hv => ⟨?_,hv.1.2.1,hv.1.2.2⟩)
                rcases hv.1.1 with ov | rfl
                · left
                  rcases meet_at f (hv.2.rev) with w1 | w1
                  · have wO : Way G (fun v => B v % 2 = 1) v x := w1.rev.mono fun u hu => hu.1.1.resolve_right hu.2
                    exact ⟨⟨ov,fun wr => no_tR x ox.1 (way_join wO ov wr)⟩,
                      fun vg => Nat.eq_zero_of_not_pos fun pos => no_sol_g x v ox vg pos ov wO⟩
                  · have wO : Way G (fun v => B v % 2 = 1) v f := w1.rev.mono fun u hu => hu.1.1.resolve_right hu.2
                    exact ⟨⟨ov,fun wr => no_fR (way_join wO ov wr)⟩,
                      fun vg => Nat.eq_zero_of_not_pos fun pos => no_sol_g_f v vg pos ov wO⟩
                · exact .inr rfl
              have rem_e : 2 ≤ total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 - single x 2 t else 0) := by
                have hsub : total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 else 0) ≤
                    total G.verts (fun t => if OddNe t then (B t - Wf t) / 2 - single x 2 t else 0) + 2 := by
                  have two : total G.verts (fun t => if t = x then 2 else 0) = 2 := total_ite_eq G.nodup (G.complete x) 2
                  refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.le_of_eq two) _)
                  rw [← total_add]
                  refine total_le_total fun t _ => ?_
                  by_cases ht : OddNe t
                  · rw [if_pos ht,if_pos ht]; by_cases tx : t = x <;> simp [single,tx] <;> omega
                  · rw [if_neg ht,if_neg ht]; omega
                omega
              have wf_zero : ∀ v, ¬ OddNe v → Wf v = 0 := fun v nv =>
                Nat.eq_zero_of_not_pos fun pos => nv (wf_supp v pos).1
              rcases menger_B_cut_gh_k3 ctx.L.s.bad br ctx.C.er ctx.C.fr ctx.eg ctx.gr ctx.hr_ne
                ctx.C.ne ctx.gf.symm ctx.hf_ne.symm ctx.he_ne ctx.hg_ne xe xf xg xh xr px4 bf0 ctx.be0
                (S:=Sc) (fun v hv => ctx.snoR_props hv.1) (ctx.no_pair_g x ox.1.1) (ctx.no_pair_h x ox.1.1)
                ctx.nfg nfh (q_g:=qg)
                (fun v hv vg => uniq_g v ⟨hv.2 vg,Classical.byContradiction fun h1 => ctx.no_pair_g v (by have := hv.1.1; omega) vg⟩ vg)
                ⟨ch,chx,fun p => nwh (p.mono fun v hv => ⟨hv.1.1.1,hv.2⟩)⟩
                (F:=OddNe) (fun t ht => ⟨ht.1.2,fun q => by have := ht.1.1; rw [q,ctx.bg0] at this; omega,
                  fun q => by have := ht.1.1; rw [q,ctx.bh0] at this; omega,
                  fun q => by have := ht.1.1; rw [q,br] at this; omega,
                  fun q => by have := ht.2; rw [q,bf0] at this; omega⟩)
                leWf dWf
                (wf_zero e fun k => by have := k.2; rw [ctx.be0] at this; omega)
                (wf_zero f fun k => by have := k.2; rw [bf0] at this; omega)
                (wf_zero g fun k => by have := k.2; rw [ctx.bg0] at this; omega)
                (wf_zero h fun k => by have := k.2; rw [ctx.bh0] at this; omega)
                (wf_zero r fun k => by have := k.2; rw [br] at this; omega)
                wf_supp wf_ev rem_x (Nat.le_trans rem_e (Nat.le_of_eq (total_congr fun t _ => ite_any _ _ _ _))) (.inl hhr) with
                ⟨c,cx,nwg,nwh'⟩ | ⟨c1,c2,n1,n2,nwg,nwh'⟩
              · exact close_one_cut ox.2 (no_tR x ox.1) cx (way_to_Sc nwg) (fun _ => way_to_Sc nwh')
              · exact close_two_cut_with_f (.inl ox.2) (no_tR x ox.1) n1 n2 (way_to_Sc_f nwg) (fun _ => way_to_Sc_f nwh')
        -- Check whether `qg` is unique at `g` (can `sites Hfree ≥ 2` have TWO free holes at `g`?)!
        by_cases two_g : ∃ q2, Hfree A B q2 ∧ G.adj q2 g ∧ q2 ≠ qg
        · -- `sites Hfree ≥ 2`, `sites OddNe ≥ 1`, and `sites OddNe + sites Hfree = A f + A h + 2 ≤ 4`!
          -- So **`A h = 1`**! And `sites Hfree = 2` (so `Hfree = {qg, q2}`), `A f = 1` (or `B f = 2, A f = 0`)!
          -- Look at `csite_free`: EVERY `O`-neighbor of `h` is in `Hfree = {qg, q2}`.
          -- If NEITHER `qg` nor `q2` is adjacent to `h`: `¬ Way G O h x`, get `cg` cutting `x` from `g` -> `≤ 5` gates -> DEAD.
          -- If `qg ∼ h` (say) and `q2 ≁ h`: `{qg}` cuts `x` from `h`, AND what if `x` reaches BOTH `qg` and `q2`?
          -- Even simpler: `sites OddNe ≤ 2` (`OddNe = {x1}` with `B f = 2`, OR `OddNe = {x1, x2}` with `A f = 1, B f = 0`)!
          -- Case 1: `∃ q ∈ Hfree, G.adj q h` (say `q = qg` or `q2`): no, if `sites Hfree = 2` and `qg, q2 ∼ g`,
          -- AND SINCE `A h = 1`, `Hfree = {qg, q2}` CONTAINS **ALL** `O`-NEIGHBORS OF `h` (`csite_free`.),
          -- Thus `c_g` cuts `x` from both `g` and `h` simultaneously (`close_one_cut`).
          -- If `Hfree = {qg, q2}` with `qg ∼ g` AND `q2 ∼ g` AND `A h = 1`:
          -- Suppose `cg` cuts `x` from `g` in `O` (`¬ Way G (O ∧ ≠ cg) g x`)!
          -- Case analysis on whether `Way G (O ∧ ≠ cg) h x` exists.
          -- Take the last vertex `u ∼ h` on `Way G (O ∧ ≠ cg) h x`:
          -- By `csite_free`, `u ∈ Hfree = {qg, q2}`, SO **`G.adj u g`**.
          -- Therefore replacing the last edge `u ∼ h` with `u ∼ g` gives `Way G (O ∧ ≠ cg) g x`, **CONTRADICTION.**
          obtain ⟨q2,hq2,q2g,n2g⟩ := two_g
          have hf_ge2 : 2 ≤ sites G (Hfree A B) := sites_ge_two (G:=G) n2g hq2 hqg
          have odd_ge1 : 1 ≤ sites G OddNe := by
            obtain ⟨x1,ox1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
            exact sites_ge_one (G:=G) ox1
          have ah1 : A h = 1 := by
            have := ctx.L.one f; have := ctx.L.one h
            by_cases bf2 : 2 ≤ B f
            · have := all_bare f bf2; omega
            · have odd_ge2 : 2 ≤ sites G OddNe := by
                obtain ⟨x1,ox1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
                obtain ⟨x2,px2,n21⟩ := ctx.L.spread x1
                have nx2 := pair_in_Ne x2 px2
                have x2f : x2 ≠ f := fun q => bf2 (q ▸ px2)
                exact sites_ge_two (G:=G) n21.symm ox1 ⟨nx2,odd_of_nef x2 nx2 x2f⟩
              omega
          have hf2 : sites G (Hfree A B) = 2 := by
            have := ctx.L.one f
            by_cases bf2 : 2 ≤ B f
            · have := all_bare f bf2; omega
            · have odd_ge2 : 2 ≤ sites G OddNe := by
                obtain ⟨x1,ox1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
                obtain ⟨x2,px2,n21⟩ := ctx.L.spread x1
                have nx2 := pair_in_Ne x2 px2
                have x2f : x2 ≠ f := fun q => bf2 (q ▸ px2)
                exact sites_ge_two (G:=G) n21.symm ox1 ⟨nx2,odd_of_nef x2 nx2 x2f⟩
              omega
          have all_free : ∀ v, Hfree A B v → v = qg ∨ v = q2 := sites_mem_of_le_two (G:=G) n2g.symm hqg hq2 (by omega)
          -- Get `cg` cutting some `x ∈ OddNe` from `g`!
          have get_cg : ∃ x cg, OddNe x ∧ cg ≠ x ∧ ¬ Way G (fun v => B v % 2 = 1 ∧ v ≠ cg) g x := by
            by_cases stk : ∃ x, OddNe x ∧ 4 ≤ B x
            · obtain ⟨x,ox,px4⟩ := stk
              have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 - single x 2 t else 0) := by
                have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
                    total G.verts (fun t => if Ne G B e t then B t / 2 - single x 2 t else 0) + 2 := by
                  have two : total G.verts (fun t => if t = x then 2 else 0) = 2 := total_ite_eq G.nodup (G.complete x) 2
                  rw [← two,← total_add]
                  refine total_le_total fun t _ => ?_
                  by_cases ht : Ne G B e t
                  · rw [if_pos ht,if_pos ht]; by_cases tx : t = x <;> simp [single,tx] <;> omega
                  · rw [if_neg ht,if_neg ht]; omega
                omega
              obtain ⟨cg,cgx,nwg⟩ := menger_B_stack_cut ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr ctx.gr' px4
                (fun q => by have := ox.1.1; rw [q,ctx.bg0] at this; omega) (adj_ne ox.1.2)
                (fun q => by have := ox.1.1; rw [q,ctx.bg0] at this; omega) (fun q => by have := ox.1.1; rw [q,br] at this; omega)
                (F:=Ne G B e) (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
                  fun q => by have := ht.1; rw [q,br] at this; omega,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega⟩)
                rem4 (S:=SnoR G r B) (fun v hv => have p := ctx.snoR_props hv; ⟨p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.2,p.2.2.2.1⟩) (.inl rfl)
              exact ⟨x,cg,ox,cgx,fun p => nwg ((keepTo p).mono fun v hv =>
                ⟨⟨hv.1.1,fun wr => no_tR x ox.1 (way_join (hv.2.mono fun _ q => q.1) hv.1.1 wr)⟩,hv.1.2⟩)⟩
            · obtain ⟨x1,o1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
              have b1 : B x1 / 2 = 1 := by have : ¬ 4 ≤ B x1 := fun h => stk ⟨x1,o1,h⟩; have := o1.1.1; omega
              obtain ⟨x2,o2,n21,_⟩ := exists_ne_of_total_gt (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (x:=x1) (by omega)
              obtain ⟨cg,hcg⟩ := pair_cut_target o1 o2 n21.symm (.inl rfl)
              rcases hcg with ⟨c1,nw1⟩ | ⟨c2,nw2⟩
              · exact ⟨x1,cg,o1,c1,nw1⟩
              · exact ⟨x2,cg,o2,c2,nw2⟩
          obtain ⟨x,cg,ox,cgx,nwg⟩ := get_cg
          refine close_one_cut ox.2 (no_tR x ox.1) cgx nwg fun _ p => ?_
          obtain ⟨u,uh,hu⟩ := way_last_adj p
          rcases hu with rfl | ⟨⟨ou,ucg⟩,wu⟩
          · exact ctx.no_pair_h _ ox.1.1 uh
          · have ug : G.adj u g := (all_free u (ctx.csite_free hhr ah1 uh ou)).elim (· ▸ qgg) (· ▸ q2g)
            exact nwg (wu.snoc ⟨ou,ucg⟩ ug)
        · exact finish_uniq_qg fun v hv vg => Classical.byContradiction fun ne => two_g ⟨v,hv,vg,ne⟩
      · exact kill_of_no_g fun x ox w => by obtain ⟨q,hq,qg,_⟩ := way_g_ends_free x ox w; exact has_qg ⟨q,hq,qg⟩
    · -- Subcase C1: `¬ G.adj h r` (and `Way G O r h`!) -> `common_gate` on `Z' := ZL ∪ {h}` (size `≤ 5`)!
      let Z' : V → Prop := fun v => ZL r A B v ∨ v = h
      have sZ' : sites G Z' ≤ 5 := by
        have h1 := ctx.far_ZL_card
        have h2 : sites G Z' ≤ sites G (ZL r A B) + sites G (fun v => v = h) := sites_or _ _
        rw [sites_eq h] at h2; omega
      have nZr : ¬ Z' r := fun q => q.elim (fun k => k.1 rfl) ctx.hr_ne.symm
      -- Pick any `x1 ∈ OddNe` (`¬ Z' x1`)!
      obtain ⟨x1,ox1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
      have nZx1 : ¬ Z' x1 := fun q => q.elim (fun k => by have := ox1.1.1; have := k.2.2; omega)
        (fun k => by have := ox1.1.1; rw [k,ctx.bh0] at this; omega)
      have x1r : x1 ≠ r := fun q => by have := ox1.1.1; rw [q,br] at this; omega
      -- Every neighbor `v ∼ r` lies in `Z'`! (Since `e ≁ r, f ≁ r, h ≁ r`, `g ∈ ZL`, and odd `v ∼ r` is in `Hfree ⊆ ZL` by `d1_free`!)
      have nbr_r_in_Z' : ∀ v, G.adj v r → Z' v := fun v vr => by
        by_cases ov : B v % 2 = 1
        · obtain ⟨av0,bv1⟩ := ctx.d1_free vr ov
          exact .inl ⟨adj_ne vr,av0,by omega⟩
        · rcases ctx.even_cases v (by omega) with rfl | rfl | rfl | rfl | rfl
          · exact (G.irrefl _ vr).elim
          · exact (ctx.ner vr).elim
          · exact (ctx.nfr vr).elim
          · exact .inl ⟨ctx.gr',ctx.ag0,by rw [ctx.bg0]; omega⟩
          · exact (hhr vr).elim
      have up : HasRootedUpper G r 1 G.order := by rw [← ctx.L.price]; exact (piRooted_spec G c r 1).1
      rcases common_gate up nZr x1r nZx1 (by omega) with w | ⟨z,hz,w1,w2⟩
      · -- `Way G (¬ Z') r x1`: last vertex `u ∼ r` before `r` contradicts `nbr_r_in_Z'`!
        obtain ⟨u,ur,hu⟩ := way_last_adj w
        rcases hu with rfl | ⟨nzu,_⟩
        · exact ctx.L.off _ ox1.1.1 ur
        · exact nzu (nbr_r_in_Z' u ur)
      · -- `z ∈ Z'` with `Way G (¬ Z') z x1` and `Way G (¬ Z') r z`!
        -- From `Way G (¬ Z') r z`, `z ∼ r` (else last vertex before `r` is in `¬ Z'` contradicting `nbr_r_in_Z'`)!
        have zr : G.adj z r := by
          obtain ⟨u,ur,hu⟩ := way_last_adj w2
          rcases hu with rfl | ⟨nzu,_⟩
          · exact ur
          · exact (nzu (nbr_r_in_Z' u ur)).elim
        by_cases oz : B z % 2 = 1
        · -- `z ∈ H_r`: first eliminate any visit to `r` inside `w1` (since `nbr_r_in_Z'` forbids internal visit to `r`!)
          have w1_nr : Way G (fun v => ¬ Z' v ∧ v ≠ r) z x1 := by
            rcases meet_at r (w1) with wa | wa
            · exact wa
            · exfalso
              obtain ⟨u,ur,hu⟩ := way_last_adj wa
              rcases hu with rfl | ⟨⟨nzu,_⟩,_⟩
              · exact ctx.L.off _ ox1.1.1 ur
              · exact nzu (nbr_r_in_Z' u ur)
          rcases meet_at f (w1_nr.rev) with wa | wa
          · have wO : Way G (fun v => B v % 2 = 1) z x1 := wa.rev.mono fun v hv => by
              apply Classical.byContradiction; intro ev
              rcases ctx.even_cases v (by omega) with rfl | rfl | rfl | rfl | rfl
              · exact hv.1.2 rfl
              · exact hv.1.1 (.inl ⟨ctx.C.er,ae0,by rw [ctx.be0]; omega⟩)
              · exact hv.2 rfl
              · exact hv.1.1 (.inl ⟨ctx.gr',ctx.ag0,by rw [ctx.bg0]; omega⟩)
              · exact hv.1.1 (.inr rfl)
            exact no_tR x1 ox1.1 (wO.snoc oz zr)
          · have wO : Way G (fun v => B v % 2 = 1) z f := wa.rev.mono fun v hv => by
              apply Classical.byContradiction; intro ev
              rcases ctx.even_cases v (by omega) with rfl | rfl | rfl | rfl | rfl
              · exact hv.1.2 rfl
              · exact hv.1.1 (.inl ⟨ctx.C.er,ae0,by rw [ctx.be0]; omega⟩)
              · exact hv.2 rfl
              · exact hv.1.1 (.inl ⟨ctx.gr',ctx.ag0,by rw [ctx.bg0]; omega⟩)
              · exact hv.1.1 (.inr rfl)
            exact no_fR (wO.snoc oz zr)
        · -- `z` is `B`-even and `z ∼ r` -> `z = g` (since `e ≁ r, f ≁ r, h ≁ r`) -> `far_W0_ZL_no_g`!
          rcases ctx.even_cases z (by omega) with rfl | rfl | rfl | rfl | rfl
          · exact (G.irrefl _ zr).elim
          · exact (ctx.ner zr).elim
          · exact (ctx.nfr zr).elim
          · exact ctx.far_W0_ZL_no_g w6 (fun _ k => .inl k) (.inl ⟨ctx.C.er,ae0,by rw [ctx.be0]; omega⟩)
              (.inl ⟨ctx.gr',ctx.ag0,by rw [ctx.bg0]; omega⟩) (.inr rfl) (.inl ox1.1) w1
          · exact (hhr zr).elim
  · -- `¬ (h ∼ r ∨ Way G O r h)`: get `cg` cutting some `x ∈ OddNe` from `g`, then `close_one_cut`!
    by_cases stk : ∃ x, OddNe x ∧ 4 ≤ B x
    · obtain ⟨x,ox,px4⟩ := stk
      have rem4 : 4 ≤ total G.verts (fun t => if Ne G B e t then B t / 2 - single x 2 t else 0) := by
        have hsub : total G.verts (fun t => if Ne G B e t then B t / 2 else 0) ≤
            total G.verts (fun t => if Ne G B e t then B t / 2 - single x 2 t else 0) + 2 := by
          have two : total G.verts (fun t => if t = x then 2 else 0) = 2 := total_ite_eq G.nodup (G.complete x) 2
          rw [← two,← total_add]
          refine total_le_total fun t _ => ?_
          by_cases ht : Ne G B e t
          · rw [if_pos ht,if_pos ht]; by_cases tx : t = x <;> simp [single,tx] <;> omega
          · rw [if_neg ht,if_neg ht]; omega
        omega
      obtain ⟨cg,cgx,nwg⟩ := menger_B_stack_cut ctx.L.s.bad br ctx.C.er ctx.eg ctx.gr ctx.gr' px4
        (fun q => by have := ox.1.1; rw [q,ctx.bg0] at this; omega) (adj_ne ox.1.2)
        (fun q => by have := ox.1.1; rw [q,ctx.bg0] at this; omega) (fun q => by have := ox.1.1; rw [q,br] at this; omega)
        (F:=Ne G B e) (fun t ht => ⟨ht.2,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega,
          fun q => by have := ht.1; rw [q,br] at this; omega,fun q => by have := ht.1; rw [q,ctx.bg0] at this; omega⟩)
        rem4 (S:=SnoR G r B) (fun v hv => have p := ctx.snoR_props hv; ⟨p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.2,p.2.2.2.1⟩) (.inl rfl)
      exact close_one_cut ox.2 (no_tR x ox.1) cgx (fun p => nwg ((keepTo p).mono fun v hv =>
        ⟨⟨hv.1.1,fun wr => no_tR x ox.1 (way_join (hv.2.mono fun _ q => q.1) hv.1.1 wr)⟩,hv.1.2⟩))
        (fun hr _ => h_root hr)
    · obtain ⟨x1,o1,_⟩ := exists_of_total_pos (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (by omega)
      have b1 : B x1 / 2 = 1 := by have : ¬ 4 ≤ B x1 := fun h => stk ⟨x1,o1,h⟩; have := o1.1.1; omega
      obtain ⟨x2,o2,n21,_⟩ := exists_ne_of_total_gt (G:=G) (P:=OddNe) (f:=fun t => B t / 2) (x:=x1) (by omega)
      obtain ⟨cg,hcg⟩ := pair_cut_target o1 o2 n21.symm (.inl rfl)
      rcases hcg with ⟨c1,nw1⟩ | ⟨c2,nw2⟩
      · exact close_one_cut o1.2 (no_tR x1 o1.1) c1 nw1 (fun hr _ => h_root hr)
      · exact close_one_cut o2.2 (no_tR x2 o2.1) c2 nw2 (fun hr _ => h_root hr)

end FarCtx
end Seven

#print axioms Seven.FarCtx.menger_B_cut_gh_k3_Bf2
#print axioms Seven.FarCtx.two_pairs_with_root_B_and_eR
#print axioms Seven.FarCtx.no_e_R_and_pair_g
#print axioms Seven.FarCtx.no_e_R_of_W6
#print axioms Seven.FarCtx.no_f_R
#print axioms Seven.FarCtx.far_ZL_card
#print axioms Seven.FarCtx.far_W0_ZL_no_g
#print axioms Seven.FarCtx.far_W0_false

