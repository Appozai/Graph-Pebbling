import SevenOneJoined
import SevenLoad

/-! # Pushing pebbles in a losing board, and a cut theorem with bounded sinks
    `flow_loss`: a flow in each layer turns a losing board into a losing board. All pushes below are instances.
    `push0`, `push1`: one pebble along a walk through occupied sites, in the root layer or the donor layer. Only one pebble is spent on each inner site.
    `cross_down`: two root-layer pebbles buy one donor pebble at the same site.
    `menger_cap`: the cut theorem in which each sink takes a bounded amount. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- **A flow keeps a losing board losing.** -/
theorem flow_loss (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {l0 l1 : Arcs V} (a0 : ∀ a b, 0 < l0 a b → G.adj a b)
    (a1 : ∀ a b, 0 < l1 a b → G.adj a b) (s0 : ∀ b, l0 r b = 0) (s1 : ∀ b, l1 r b = 0) {A' B' : Board V}
    (h0 : ∀ v, A' v + 2 * outOf G l0 v ≤ A v + into G l0 v) (h1 : ∀ v, B' v + 2 * outOf G l1 v ≤ B v + into G l1 v) :
    ¬ Solves (Cart G K2Graph) (two A' B') (r,0) := fun win => bad (by
  obtain ⟨m0,m1,F⟩ := biFlow_iff.1 win
  refine solves_of_biFlow (m0:=addArcs m0 l0) (m1:=addArcs m1 l1) ⟨fun a b h => ?_,fun a b h => ?_,fun b => ?_,fun b => ?_,?_,fun v vr => ?_,fun v vr => ?_⟩
  · by_cases q : 0 < m0 a b
    · exact F.adj0 a b q
    · exact a0 a b (by simp only [addArcs] at h; omega)
  · by_cases q : 0 < m1 a b
    · exact F.adj1 a b q
    · exact a1 a b (by simp only [addArcs] at h; omega)
  · simp only [addArcs,F.stop0 b,s0 b]
  · simp only [addArcs,F.stop1 b,s1 b]
  · have := F.hit; have := h0 r; have := h1 r
    simp only [into_addArcs]; omega
  · have := F.bal0 v vr; have := h0 v; have := h1 v
    simp only [into_addArcs,outOf_addArcs]; omega
  · have := F.bal1 v vr; have := h0 v; have := h1 v
    simp only [into_addArcs,outOf_addArcs]; omega)

/-- The board after one pebble went from `x` to `w` through the sites `P`. -/
def sent (C : Board V) (x w : V) (P : V → Prop) [DecidablePred P] : Board V := fun v =>
  if v = x then C v - 2 else if v = w then C v + 1 else if P v then C v - 1 else C v

open Classical in
/-- What a walk through sites `S` costs, as arcs. -/
theorem walk_arcs {C : Board V} {S : V → Prop} (hS : ∀ v, S v → 1 ≤ C v) (nr : ¬ S r) {x w : V} (xw : x ≠ w) (xr : x ≠ r) (px : 2 ≤ C x)
    (way : Way G S w x) : ∃ (P : V → Prop) (l : Arcs V), (∀ v, P v → S v ∧ v ≠ x ∧ v ≠ w) ∧ (∀ a b, 0 < l a b → G.adj a b) ∧ (∀ b, l r b = 0) ∧
      ∀ v, sent C x w P v + 2 * outOf G l v ≤ C v + into G l v := by
  obtain ⟨l,W⟩ := way.lane xw
  have ro : outOf G l r = 0 := Nat.eq_zero_of_not_pos fun h => (W.on r h).elim (fun k => xr k.symm) nr
  refine ⟨fun v => v ≠ x ∧ v ≠ w ∧ 0 < outOf G l v,l,fun v h => ⟨(W.on v h.2.2).resolve_left h.1,h.1,h.2.1⟩,W.adj,
    fun b => by have := le_out (G:=G) l r b; omega,fun v => ?_⟩
  have b := W.bal v
  have o := W.one v
  have s := W.start
  have t := W.stop
  unfold sent
  by_cases vx : v = x
  · subst vx; rw [if_pos rfl]; rw [if_pos rfl,if_neg xw] at b; omega
  · by_cases vw : v = w
    · subst vw; rw [if_neg vx,if_pos rfl]; rw [if_neg vx,if_pos rfl] at b; omega
    · rw [if_neg vx,if_neg vw]; rw [if_neg vx,if_neg vw] at b
      by_cases p : 0 < outOf G l v
      · have := hS v ((W.on v p).resolve_left vx)
        rw [if_pos ⟨vx,vw,p⟩]; omega
      · rw [if_neg fun h => p h.2.2]; omega

open Classical in
/-- One pebble along a walk in the donor layer. -/
theorem push1 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {S : V → Prop} (hS : ∀ v, S v → 1 ≤ B v) (nr : ¬ S r) {x w : V} (xw : x ≠ w)
    (xr : x ≠ r) (px : 2 ≤ B x) (way : Way G S w x) :
    ∃ P : V → Prop, (∀ v, P v → S v ∧ v ≠ x ∧ v ≠ w) ∧ ¬ Solves (Cart G K2Graph) (two A (sent B x w P)) (r,0) := by
  obtain ⟨P,l,hP,la,lr,k⟩ := walk_arcs hS nr xw xr px way
  exact ⟨P,hP,flow_loss (l0:=fun _ _ => 0) bad (fun _ _ h => absurd h (Nat.lt_irrefl 0)) la (fun _ => rfl) lr
    (fun v => by rw [out_blank,into_blank]; omega) k⟩

open Classical in
/-- One pebble along a walk in the root layer. -/
theorem push0 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v) (nr : ¬ S r) {x w : V} (xw : x ≠ w)
    (xr : x ≠ r) (px : 2 ≤ A x) (way : Way G S w x) :
    ∃ P : V → Prop, (∀ v, P v → S v ∧ v ≠ x ∧ v ≠ w) ∧ ¬ Solves (Cart G K2Graph) (two (sent A x w P) B) (r,0) := by
  obtain ⟨P,l,hP,la,lr,k⟩ := walk_arcs hS nr xw xr px way
  exact ⟨P,hP,flow_loss (l1:=fun _ _ => 0) bad la (fun _ _ h => absurd h (Nat.lt_irrefl 0)) lr (fun _ => rfl) k
    (fun v => by rw [out_blank,into_blank]; omega)⟩

/-- Two root-layer pebbles buy one donor pebble. -/
theorem cross_down {v : V} (h : 2 ≤ A v) (s : Solves (Cart G K2Graph) (two (less A v 2) (addBoard B (single v 1))) (r,0)) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  refine Solves.of_step ⟨(v,0),(v,1),Or.inl ⟨rfl,show (0 : Fin 2) ≠ 1 by decide⟩,h,?_,?_,?_⟩ s
  · simp [two,less]; omega
  · simp [two,addBoard,single]
  · rintro ⟨x,i⟩ n1 n0
    by_cases i0 : i = 0
    · subst i0
      have : x ≠ v := fun q => n1 (by rw [q])
      simp [two,less,this]
    · have i1 : i = 1 := by omega
      subst i1
      have : x ≠ v := fun q => n0 (by rw [q])
      simp [two,addBoard,single,this]

open Classical in
/-- **Cut theorem with bounded sinks.** As `vertex_menger_supply`, but a sink `w` takes at most `cs w`; the sinks next to the cut count with `cs`. -/
theorem menger_cap (sup cs : V → Nat) (Pass Sink : V → Prop) (k : Nat)
    (sup0 : ∀ v, Sink v → sup v = 0) :
    (∃ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) ∧
      (∀ u, Sink u → ∀ w, m u w = 0) ∧
      total G.verts (fun v => if Sink v then into G m v else 0) = k ∧ (∀ v, Sink v → into G m v ≤ cs v) ∧
      ∀ v, ¬ Sink v → outOf G m v ≤ sup v + into G m v ∧
        (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)) ∨
    (∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sink w then cs w else if Pass w then 1 else 0) else 0) < k) := by
  let totSup := total G.verts sup
  by_cases hbig : totSup < k
  · right
    refine ⟨fun _ => False,fun _ h => h.elim,?_⟩
    dsimp only
    simp only [not_false_eq_true,true_and,false_and,exists_false,and_false,ite_true,ite_false]
    have z : total G.verts (fun _ : V => (0 : Nat)) = 0 := total_zero_of_all_zero fun _ _ => rfl
    rw [z]; change totSup + 0 < k; omega
  let M := totSup + 1
  let cap : SplitNode V → SplitNode V → Nat := fun a b =>
    match a, b with
    | .src, .vout v => if ¬ Sink v then sup v else 0
    | .vin v, .vout w => if v = w ∧ ¬ Sink v ∧ Pass v then 1 else 0
    | .vin v, .snk => if Sink v then cs v else 0
    | .vout u, .vin w => if ¬ Sink u ∧ G.adj u w then M else 0
    | _, _ => 0
  let N : FinNet (SplitNode V) :=
    ⟨splitNodes G.verts,splitNodes_nodup G.nodup,splitNodes_complete G,cap,.src,.snk,by intro h; cases h⟩
  rcases N.maxFlow_minCut k with ⟨f,vf,hf⟩ | ⟨S,hS0,hS1,hcut⟩
  · left
    let m : Arcs V := fun u w => f (.vout u) (.vin w)
    have hcons_in : ∀ v, into G m v = f (.vin v) (.vout v) + f (.vin v) .snk := by
      intro v
      have c := vf.cons (.vin v) (by intro h; cases h) (by intro h; cases h)
      have hi : N.nIn f (.vin v) = into G m v := by
        unfold FinNet.nIn N into m
        rw [total_splitNodes]
        have z1 : f .src (.vin v) = 0 := by have := vf.le .src (.vin v); simp [N,cap] at this; exact this
        have z2 : f .snk (.vin v) = 0 := vf.outSnk _
        have z3 : total G.verts (fun u => f (.vin u) (.vin v)) = 0 :=
          total_zero_of_all_zero fun u _ => by have := vf.le (.vin u) (.vin v); simp [N,cap] at this; exact this
        omega
      have ho : N.nOut f (.vin v) = f (.vin v) (.vout v) + f (.vin v) .snk := by
        unfold FinNet.nOut N
        rw [total_splitNodes]
        have z1 : f (.vin v) .src = 0 := vf.inSrc _
        have z2 : total G.verts (fun w => f (.vin v) (.vin w)) = 0 :=
          total_zero_of_all_zero fun w _ => by have := vf.le (.vin v) (.vin w); simp [N,cap] at this; exact this
        have z3 : total G.verts (fun w => f (.vin v) (.vout w)) = f (.vin v) (.vout v) := by
          have := total_ite_eq G.nodup (G.complete v) (f (.vin v) (.vout v))
          rw [← this]
          refine total_congr fun w _ => ?_
          by_cases h : w = v
          · subst h; simp
          · simp only [if_neg h]; have := vf.le (.vin v) (.vout w); simp [N,cap,Ne.symm h] at this; exact this
        omega
      omega
    have hcons_out : ∀ v, outOf G m v = f .src (.vout v) + f (.vin v) (.vout v) := by
      intro v
      have c := vf.cons (.vout v) (by intro h; cases h) (by intro h; cases h)
      have ho : N.nOut f (.vout v) = outOf G m v := by
        unfold FinNet.nOut N outOf m
        rw [total_splitNodes]
        have z1 : f (.vout v) .src = 0 := vf.inSrc _
        have z2 : f (.vout v) .snk = 0 := by have := vf.le (.vout v) .snk; simp [N,cap] at this; exact this
        have z3 : total G.verts (fun w => f (.vout v) (.vout w)) = 0 :=
          total_zero_of_all_zero fun w _ => by have := vf.le (.vout v) (.vout w); simp [N,cap] at this; exact this
        omega
      have hi : N.nIn f (.vout v) = f .src (.vout v) + f (.vin v) (.vout v) := by
        unfold FinNet.nIn N
        rw [total_splitNodes]
        have z1 : f .snk (.vout v) = 0 := vf.outSnk _
        have z2 : total G.verts (fun u => f (.vout u) (.vout v)) = 0 :=
          total_zero_of_all_zero fun u _ => by have := vf.le (.vout u) (.vout v); simp [N,cap] at this; exact this
        have z3 : total G.verts (fun u => f (.vin u) (.vout v)) = f (.vin v) (.vout v) := by
          have := total_ite_eq G.nodup (G.complete v) (f (.vin v) (.vout v))
          rw [← this]
          refine total_congr fun u _ => ?_
          by_cases h : u = v
          · subst h; simp
          · simp only [if_neg h]; have := vf.le (.vin u) (.vout v); simp [N,cap,h] at this; exact this
        omega
      omega
    have hsnk_eq : N.nIn f .snk = k := by
      have s_all : total N.nodes (N.nOut f) = total N.nodes (N.nIn f) := by
        unfold FinNet.nOut FinNet.nIn; exact swap_total N.nodes N.nodes f
      have e_out : total N.nodes (N.nOut f) = N.val f +
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nOut f v else 0) := by
        have o1 := total_ite_eq N.nodup (N.complete N.src) (N.val f)
        rw [← o1,← total_add]
        refine total_congr fun v _ => ?_
        by_cases h1 : v = N.src
        · subst h1; simp [FinNet.val]
        · by_cases h2 : v = N.snk
          · subst h2; have z : N.nOut f N.snk = 0 := total_zero_of_all_zero fun _ _ => vf.outSnk _
            simp [h1,z]
          · simp [h1,h2]
      have e_in : total N.nodes (N.nIn f) = N.nIn f N.snk +
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nIn f v else 0) := by
        have o1 := total_ite_eq N.nodup (N.complete N.snk) (N.nIn f N.snk)
        rw [← o1,← total_add]
        refine total_congr fun v _ => ?_
        by_cases h2 : v = N.snk
        · subst h2; simp
        · by_cases h1 : v = N.src
          · subst h1; have z : N.nIn f N.src = 0 := total_zero_of_all_zero fun _ _ => vf.inSrc _
            simp [h2,z]
          · simp [h1,h2]
      have mid : total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nOut f v else 0) =
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nIn f v else 0) :=
        total_congr fun v _ => by
          by_cases h : v ≠ N.src ∧ v ≠ N.snk
          · simp [h,vf.cons v h.1 h.2]
          · simp [h]
      have : N.nIn f N.snk = N.val f := by omega
      exact this.trans hf
    have hsnk_sum : N.nIn f .snk = total G.verts (fun v => if Sink v then into G m v else 0) := by
      unfold FinNet.nIn N
      rw [total_splitNodes]
      have z1 : f .src .snk = 0 := by have := vf.le .src .snk; simp [N,cap] at this; exact this
      have z2 : f .snk .snk = 0 := vf.outSnk _
      have z3 : total G.verts (fun v => f (.vout v) .snk) = 0 :=
        total_zero_of_all_zero fun v _ => by have := vf.le (.vout v) .snk; simp [N,cap] at this; exact this
      have z4 : total G.verts (fun v => f (.vin v) .snk) =
          total G.verts (fun v => if Sink v then into G m v else 0) := by
        refine total_congr fun v _ => ?_
        have ci := hcons_in v
        by_cases hs : Sink v
        · have zp : f (.vin v) (.vout v) = 0 := by
            have := vf.le (.vin v) (.vout v); simp [N,cap,hs] at this; exact this
          simp [hs]; omega
        · have zs : f (.vin v) .snk = 0 := by
            have := vf.le (.vin v) .snk; simp [N,cap,hs] at this; exact this
          simp [hs,zs]
      omega
    refine ⟨m,fun a b pos => ?_,fun u hu w => ?_,hsnk_sum.symm.trans hsnk_eq,fun v hv => ?_,fun v hv => ?_⟩
    · have := vf.le (.vout a) (.vin b); simp only [N,cap] at this
      change 0 < f (.vout a) (.vin b) at pos
      by_cases h : ¬ Sink a ∧ G.adj a b
      · exact h.2
      · rw [if_neg h] at this; omega
    · have := vf.le (.vout u) (.vin w); simp [N,cap,hu] at this; exact this
    · have ci := hcons_in v
      have zp : f (.vin v) (.vout v) = 0 := by have := vf.le (.vin v) (.vout v); simp [N,cap,hv] at this; exact this
      have zs := vf.le (.vin v) .snk; simp only [N,cap,if_pos hv] at zs
      omega
    · have ci := hcons_in v; have co := hcons_out v
      have zs : f (.vin v) .snk = 0 := by have := vf.le (.vin v) .snk; simp [N,cap,hv] at this; exact this
      have ls : f .src (.vout v) ≤ sup v := by have := vf.le .src (.vout v); simp [N,cap,hv] at this; exact this
      have lp := vf.le (.vin v) (.vout v); simp only [N,cap,hv,true_and,not_false_eq_true] at lp
      refine ⟨by omega,fun hp => by simp [hp] at lp; omega,fun hp => by simp [hp] at lp; omega⟩
  · right
    have hM : N.cutCap S < M := by omega
    obtain ⟨R,hR⟩ : ∃ R : V → Prop, ∀ v, R v ↔ ¬ Sink v ∧ S (.vout v) := ⟨_,fun _ => Iff.rfl⟩
    have hR0 : ∀ v, R v → ¬ Sink v := fun v h => ((hR v).1 h).1
    have noM : ∀ a b, S a → ¬ S b → N.cap a b < M := by
      intro a b ha hb
      have le1 : (if ¬ S b then N.cap a b else 0) ≤ total N.nodes (fun y => if ¬ S y then N.cap a y else 0) :=
        le_total_of_mem (f := fun y => if ¬ S y then N.cap a y else 0) (N.complete b)
      have le2 : (if S a then total N.nodes (fun y => if ¬ S y then N.cap a y else 0) else 0) ≤ N.cutCap S :=
        le_total_of_mem (f := fun x => if S x then total N.nodes (fun y => if ¬ S y then N.cap x y else 0) else 0)
          (N.complete a)
      rw [if_pos hb] at le1
      rw [if_pos ha] at le2
      exact Nat.lt_of_le_of_lt (Nat.le_trans le1 le2) hM
    have adjS : ∀ u w, R u → G.adj u w → S (.vin w) := by
      intro u w hu adj
      have hu' := (hR u).1 hu
      apply Classical.byContradiction; intro nw
      have := noM (.vout u) (.vin w) hu'.2 nw
      simp [N,cap,hu'.1,adj] at this
    have lb : total G.verts (fun v => if ¬ R v then sup v else 0) +
        total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sink w then cs w else if Pass w then 1 else 0) else 0) ≤ N.cutCap S := by
      unfold FinNet.cutCap N
      rw [total_splitNodes]; dsimp only
      have hsrc : total G.verts (fun v => if ¬ R v then sup v else 0) ≤
          if S .src then total (splitNodes G.verts) (fun b => if ¬ S b then cap .src b else 0) else 0 := by
        rw [if_pos hS0,total_splitNodes]
        have le_v : total G.verts (fun v => if ¬ R v then sup v else 0) ≤
            total G.verts (fun v => if ¬ S (.vout v) then cap .src (.vout v) else 0) := by
          refine total_le_total fun v _ => ?_
          by_cases hs : Sink v
          · simp [sup0 v hs]
          · by_cases sv : S (.vout v)
            · have rv : R v := (hR v).2 ⟨hs,sv⟩; simp [rv]
            · have rv : ¬ R v := fun h => sv ((hR v).1 h).2; simp [rv,sv,cap,hs]
        omega
      have hvin : total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then (if Sink w then cs w else if Pass w then 1 else 0) else 0) ≤
          total G.verts (fun w => if S (.vin w) then
            total (splitNodes G.verts) (fun b => if ¬ S b then cap (.vin w) b else 0) else 0) := by
        refine total_le_total fun w _ => ?_
        by_cases h : ¬ R w ∧ ∃ u, R u ∧ G.adj u w
        · obtain ⟨nrw,u,hu,adj⟩ := h
          have sw : S (.vin w) := adjS u w hu adj
          rw [if_pos ⟨nrw,u,hu,adj⟩,if_pos sw,total_splitNodes]
          by_cases nsw : Sink w
          · have h1 : (if ¬ S .snk then cap (.vin w) .snk else 0) = cs w := by
              have hS1' : ¬ S .snk := hS1
              rw [if_pos hS1']; simp [cap,nsw]
            rw [if_pos nsw]; omega
          · have nsv : ¬ S (.vout w) := fun sv => nrw ((hR w).2 ⟨nsw,sv⟩)
            rw [if_neg nsw]
            by_cases hp : Pass w
            · have lew := le_total_of_mem (f := fun x => if ¬ S (.vout x) then cap (.vin w) (.vout x) else 0) (G.complete w)
              have h1 : (if ¬ S (.vout w) then cap (.vin w) (.vout w) else 0) = 1 := by simp [nsv,cap,nsw,hp]
              rw [h1] at lew
              rw [if_pos hp]; omega
            · rw [if_neg hp]; exact Nat.zero_le _
        · rw [if_neg h]; exact Nat.zero_le _
      omega
    exact ⟨R,hR0,Nat.lt_of_le_of_lt lb hcut⟩
end Seven
#print axioms Seven.flow_loss
#print axioms Seven.push0
#print axioms Seven.push1
#print axioms Seven.cross_down
#print axioms Seven.menger_cap
