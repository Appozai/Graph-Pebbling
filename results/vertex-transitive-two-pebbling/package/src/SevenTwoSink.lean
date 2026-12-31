import SevenCutFlow
import SevenLawPiece

/-! # Two sinks, one unit each
    Two-sink Menger separation lemma (`two_sink_menger_fixed`) for rooted prism
    boards, reconciling decidability instances on the boundary sum in the
    final accounting step. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

open Classical in
/-- **Two-Sink Unit-Capacity Menger Theorem.**
    For two distinct sinks `y₁ ≠ y₂`, supplies `sup` (with `sup y₁ = sup y₂ = 0`), and
    unit-capacity pass vertices `Pass` (with `¬ Pass y₁`, `¬ Pass y₂`), either there is a flow `m`
    delivering `1` to `y₁` and `1` to `y₂` (`out ≤ sup + in`, `in ≤ 1` on `Pass`, `in = 0` outside
    `Pass ∪ {y₁, y₂}`), or there is a cut `R` avoiding `{y₁, y₂}` with
    `sup(V \ R) + |∂R ∩ Pass| + [R touches y₁] + [R touches y₂] ≤ 1`. -/
theorem two_sink_flow (sup : V → Nat) (Pass : V → Prop) {y₁ y₂ : V} (hy : y₁ ≠ y₂)
    (sup1 : sup y₁ = 0) (sup2 : sup y₂ = 0) (p1 : ¬ Pass y₁) (p2 : ¬ Pass y₂) :
    (∃ m : Arcs V, (∀ a b, 0 < m a b → G.adj a b) ∧
      (∀ w, m y₁ w = 0) ∧ (∀ w, m y₂ w = 0) ∧
      into G m y₁ = 1 ∧ into G m y₂ = 1 ∧
      ∀ v, v ≠ y₁ → v ≠ y₂ → outOf G m v ≤ sup v + into G m v ∧
        (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)) ∨
    (∃ R : V → Prop, ¬ R y₁ ∧ ¬ R y₂ ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) +
      (if ∃ u, R u ∧ G.adj u y₁ then 1 else 0) +
      (if ∃ u, R u ∧ G.adj u y₂ then 1 else 0) ≤ 1) := by
  let Sink : V → Prop := fun v => v = y₁ ∨ v = y₂
  let M := total G.verts sup + 3
  let cap : SplitNode V → SplitNode V → Nat := fun a b =>
    match a, b with
    | .src, .vout v => if ¬ Sink v then sup v else 0
    | .vin v, .vout w => if v = w ∧ ¬ Sink v ∧ Pass v then 1 else 0
    | .vin v, .snk => if Sink v then 1 else 0
    | .vout u, .vin w => if ¬ Sink u ∧ G.adj u w then M else 0
    | _, _ => 0
  let N : FinNet (SplitNode V) :=
    ⟨splitNodes G.verts, splitNodes_nodup G.nodup, splitNodes_complete G, cap, .src, .snk,
      by intro h; cases h⟩
  rcases N.maxFlow_minCut 2 with ⟨f, vf, hf⟩ | ⟨S, hS0, hS1, hcut⟩
  · left
    let m : Arcs V := fun u w => f (.vout u) (.vin w)
    have hcons_in : ∀ v, into G m v = f (.vin v) (.vout v) + f (.vin v) .snk := by
      intro v
      have c := vf.cons (.vin v) (by intro h; cases h) (by intro h; cases h)
      have hi : N.nIn f (.vin v) = into G m v := by
        unfold FinNet.nIn N into m
        rw [total_splitNodes]
        have z1 : f .src (.vin v) = 0 := by have := vf.le .src (.vin v); simp [N, cap] at this; exact this
        have z2 : f .snk (.vin v) = 0 := vf.outSnk _
        have z3 : total G.verts (fun u => f (.vin u) (.vin v)) = 0 :=
          total_zero_of_all_zero fun u _ => by have := vf.le (.vin u) (.vin v); simp [N, cap] at this; exact this
        omega
      have ho : N.nOut f (.vin v) = f (.vin v) (.vout v) + f (.vin v) .snk := by
        unfold FinNet.nOut N
        rw [total_splitNodes]
        have z1 : f (.vin v) .src = 0 := vf.inSrc _
        have z2 : total G.verts (fun w => f (.vin v) (.vin w)) = 0 :=
          total_zero_of_all_zero fun w _ => by have := vf.le (.vin v) (.vin w); simp [N, cap] at this; exact this
        have z3 : total G.verts (fun w => f (.vin v) (.vout w)) = f (.vin v) (.vout v) := by
          have := total_ite_eq G.nodup (G.complete v) (f (.vin v) (.vout v))
          rw [← this]
          refine total_congr fun w _ => ?_
          by_cases h : w = v
          · subst h; simp
          · simp only [if_neg h]; have := vf.le (.vin v) (.vout w); simp [N, cap, Ne.symm h] at this; exact this
        omega
      omega
    have hcons_out : ∀ v, outOf G m v = f .src (.vout v) + f (.vin v) (.vout v) := by
      intro v
      have c := vf.cons (.vout v) (by intro h; cases h) (by intro h; cases h)
      have ho : N.nOut f (.vout v) = outOf G m v := by
        unfold FinNet.nOut N outOf m
        rw [total_splitNodes]
        have z1 : f (.vout v) .src = 0 := vf.inSrc _
        have z2 : f (.vout v) .snk = 0 := by have := vf.le (.vout v) .snk; simp [N, cap] at this; exact this
        have z3 : total G.verts (fun w => f (.vout v) (.vout w)) = 0 :=
          total_zero_of_all_zero fun w _ => by have := vf.le (.vout v) (.vout w); simp [N, cap] at this; exact this
        omega
      have hi : N.nIn f (.vout v) = f .src (.vout v) + f (.vin v) (.vout v) := by
        unfold FinNet.nIn N
        rw [total_splitNodes]
        have z1 : f .snk (.vout v) = 0 := vf.outSnk _
        have z2 : total G.verts (fun u => f (.vout u) (.vout v)) = 0 :=
          total_zero_of_all_zero fun u _ => by have := vf.le (.vout u) (.vout v); simp [N, cap] at this; exact this
        have z3 : total G.verts (fun u => f (.vin u) (.vout v)) = f (.vin v) (.vout v) := by
          have := total_ite_eq G.nodup (G.complete v) (f (.vin v) (.vout v))
          rw [← this]
          refine total_congr fun u _ => ?_
          by_cases h : u = v
          · subst h; simp
          · simp only [if_neg h]; have := vf.le (.vin u) (.vout v); simp [N, cap, h] at this; exact this
        omega
      omega
    have hsnk_eq : N.nIn f .snk = 2 := by
      have s_all : total N.nodes (N.nOut f) = total N.nodes (N.nIn f) := by
        unfold FinNet.nOut FinNet.nIn; exact swap_total N.nodes N.nodes f
      have e_out : total N.nodes (N.nOut f) = N.val f +
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nOut f v else 0) := by
        have o1 := total_ite_eq N.nodup (N.complete N.src) (N.val f)
        rw [← o1, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases h1 : v = N.src
        · subst h1; simp [FinNet.val]
        · by_cases h2 : v = N.snk
          · subst h2; have z : N.nOut f N.snk = 0 := total_zero_of_all_zero fun _ _ => vf.outSnk _
            simp [h1, z]
          · simp [h1, h2]
      have e_in : total N.nodes (N.nIn f) = N.nIn f N.snk +
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nIn f v else 0) := by
        have o1 := total_ite_eq N.nodup (N.complete N.snk) (N.nIn f N.snk)
        rw [← o1, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases h2 : v = N.snk
        · subst h2; simp
        · by_cases h1 : v = N.src
          · subst h1; have z : N.nIn f N.src = 0 := total_zero_of_all_zero fun _ _ => vf.inSrc _
            simp [h2, z]
          · simp [h1, h2]
      have mid : total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nOut f v else 0) =
          total N.nodes (fun v => if v ≠ N.src ∧ v ≠ N.snk then N.nIn f v else 0) :=
        total_congr fun v _ => by
          by_cases h : v ≠ N.src ∧ v ≠ N.snk
          · simp [h, vf.cons v h.1 h.2]
          · simp [h]
      have hve : N.nIn f N.snk = N.val f := by omega
      exact hve.trans hf
    have hsnk_sum : N.nIn f .snk = f (.vin y₁) .snk + f (.vin y₂) .snk := by
      unfold FinNet.nIn N
      rw [total_splitNodes]
      have z1 : f .src .snk = 0 := by have := vf.le .src .snk; simp [N, cap] at this; exact this
      have z2 : f .snk .snk = 0 := vf.outSnk _
      have z3 : total G.verts (fun v => f (.vout v) .snk) = 0 :=
        total_zero_of_all_zero fun v _ => by have := vf.le (.vout v) .snk; simp [N, cap] at this; exact this
      have h12 : total G.verts (fun v => f (.vin v) .snk) = f (.vin y₁) .snk + f (.vin y₂) .snk := by
        have o1 := total_ite_eq G.nodup (G.complete y₁) (f (.vin y₁) .snk)
        have o2 := total_ite_eq G.nodup (G.complete y₂) (f (.vin y₂) .snk)
        rw [← o1, ← o2, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases h1 : v = y₁
        · subst h1; simp [hy]
        · by_cases h2 : v = y₂
          · subst h2; simp [Ne.symm hy]
          · have zs : f (.vin v) .snk = 0 := by
              have := vf.le (.vin v) .snk; simp [N, cap, Sink, h1, h2] at this; exact this
            simp [h1, h2, zs]
      omega
    have hle1 : f (.vin y₁) .snk ≤ 1 := by have := vf.le (.vin y₁) .snk; simp [N, cap, Sink] at this; exact this
    have hle2 : f (.vin y₂) .snk ≤ 1 := by have := vf.le (.vin y₂) .snk; simp [N, cap, Sink] at this; exact this
    have hzp1 : f (.vin y₁) (.vout y₁) = 0 := by have := vf.le (.vin y₁) (.vout y₁); simp [N, cap, Sink] at this; exact this
    have hzp2 : f (.vin y₂) (.vout y₂) = 0 := by have := vf.le (.vin y₂) (.vout y₂); simp [N, cap, Sink] at this; exact this
    refine ⟨m, fun a b pos => ?_, fun w => ?_, fun w => ?_, by have := hcons_in y₁; omega,
      by have := hcons_in y₂; omega, fun v hv1 hv2 => ?_⟩
    · have := vf.le (.vout a) (.vin b); simp only [N, cap] at this
      change 0 < f (.vout a) (.vin b) at pos
      by_cases h : ¬ Sink a ∧ G.adj a b
      · exact h.2
      · rw [if_neg h] at this; omega
    · have := vf.le (.vout y₁) (.vin w); simp [N, cap, Sink] at this; exact this
    · have := vf.le (.vout y₂) (.vin w); simp [N, cap, Sink] at this; exact this
    · have ci := hcons_in v; have co := hcons_out v
      have ns : ¬ Sink v := fun h => h.elim hv1 hv2
      have zs : f (.vin v) .snk = 0 := by have := vf.le (.vin v) .snk; simp [N, cap, ns] at this; exact this
      have ls : f .src (.vout v) ≤ sup v := by have := vf.le .src (.vout v); simp [N, cap, ns] at this; exact this
      have lp := vf.le (.vin v) (.vout v); simp only [N, cap, ns, true_and, not_false_eq_true] at lp
      refine ⟨by omega, fun hp => by simp [hp] at lp; omega, fun hp => by simp [hp] at lp; omega⟩
  · right
    have hM : N.cutCap S < M := by omega
    let R : V → Prop := fun v => ¬ Sink v ∧ S (.vout v)
    have hR1 : ¬ R y₁ := fun h => h.1 (Or.inl rfl)
    have hR2 : ¬ R y₂ := fun h => h.1 (Or.inr rfl)
    have noM : ∀ a b, S a → ¬ S b → N.cap a b < M := by
      intro a b ha hb
      have le1 := le_total_of_mem (f := fun y => if ¬ S y then N.cap a y else 0) (N.complete b)
      have le2 := le_total_of_mem (f := fun x => if S x then total N.nodes (fun y => if ¬ S y then N.cap x y else 0) else 0) (N.complete a)
      rw [if_pos hb] at le1; rw [if_pos ha] at le2
      exact Nat.lt_of_le_of_lt (Nat.le_trans le1 le2) hM
    have adjS : ∀ u w, R u → G.adj u w → S (.vin w) := by
      intro u w hu adj
      apply Classical.byContradiction; intro nw
      have := noM (.vout u) (.vin w) hu.2 nw
      simp [N, cap, hu.1, adj] at this
    have lb : total G.verts (fun v => if ¬ R v then sup v else 0) +
        card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) +
        (if ∃ u, R u ∧ G.adj u y₁ then 1 else 0) +
        (if ∃ u, R u ∧ G.adj u y₂ then 1 else 0) ≤ N.cutCap S := by
      unfold FinNet.cutCap N
      rw [total_splitNodes]; dsimp only
      have hsrc : total G.verts (fun v => if ¬ R v then sup v else 0) ≤
          if S .src then total (splitNodes G.verts) (fun b => if ¬ S b then cap .src b else 0) else 0 := by
        rw [if_pos hS0, total_splitNodes]
        have le_v : total G.verts (fun v => if ¬ R v then sup v else 0) ≤
            total G.verts (fun v => if ¬ S (.vout v) then cap .src (.vout v) else 0) := by
          refine total_le_total fun v _ => ?_
          by_cases hs : Sink v
          · rcases hs with rfl | rfl <;> simp [sup1, sup2]
          · by_cases sv : S (.vout v)
            · have rv : R v := ⟨hs, sv⟩; simp [rv]
            · have rv : ¬ R v := fun h => sv h.2; simp [rv, sv, cap, hs]
        omega
      have hvin : card G (fun w => ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w) +
          (if ∃ u, R u ∧ G.adj u y₁ then 1 else 0) +
          (if ∃ u, R u ∧ G.adj u y₂ then 1 else 0) ≤
          total G.verts (fun w => if S (.vin w) then
            total (splitNodes G.verts) (fun b => if ¬ S b then cap (.vin w) b else 0) else 0) := by
        have o1 := total_ite_eq G.nodup (G.complete y₁) (if ∃ u, R u ∧ G.adj u y₁ then 1 else 0)
        have o2 := total_ite_eq G.nodup (G.complete y₂) (if ∃ u, R u ∧ G.adj u y₂ then 1 else 0)
        rw [← o1, ← o2]
        unfold card
        rw [← total_add, ← total_add]
        refine total_le_total fun w _ => ?_
        by_cases hw1 : w = y₁
        · subst hw1
          simp only [p1, hy, if_true, if_false, false_and, and_false, Nat.zero_add, Nat.add_zero]
          by_cases ex : ∃ u, R u ∧ G.adj u w
          · obtain ⟨u, hu, adj⟩ := ex
            have sw : S (.vin w) := adjS u w hu adj
            rw [if_pos ⟨u, hu, adj⟩, if_pos sw, total_splitNodes]
            have hS1' : ¬ S .snk := hS1
            simp [hS1', cap, Sink]; omega
          · rw [if_neg ex]; omega
        · by_cases hw2 : w = y₂
          · subst hw2
            simp only [p2, Ne.symm hy, hw1, if_true, if_false, false_and, and_false, Nat.zero_add, Nat.add_zero]
            by_cases ex : ∃ u, R u ∧ G.adj u w
            · obtain ⟨u, hu, adj⟩ := ex
              have sw : S (.vin w) := adjS u w hu adj
              rw [if_pos ⟨u, hu, adj⟩, if_pos sw, total_splitNodes]
              have hS1' : ¬ S .snk := hS1
              simp [hS1', cap, Sink]; omega
            · rw [if_neg ex]; omega
          · simp only [hw1, hw2, if_false, Nat.add_zero]
            by_cases h : ¬ R w ∧ Pass w ∧ ∃ u, R u ∧ G.adj u w
            · obtain ⟨nrw, hp, u, hu, adj⟩ := h
              have sw : S (.vin w) := adjS u w hu adj
              have nsw : ¬ Sink w := fun s => s.elim hw1 hw2
              have nsv : ¬ S (.vout w) := fun sv => nrw ⟨nsw, sv⟩
              rw [if_pos ⟨nrw, hp, u, hu, adj⟩, if_pos sw, total_splitNodes]
              have lew := le_total_of_mem (f := fun x => if ¬ S (.vout x) then cap (.vin w) (.vout x) else 0)
                (G.complete w)
              have h1 : (if ¬ S (.vout w) then cap (.vin w) (.vout w) else 0) = 1 := by
                simp [nsv, cap, nsw, hp]
              rw [h1] at lew; omega
            · rw [if_neg h]; omega
      omega
    refine ⟨R, hR1, hR2, ?_⟩
    have hlt : _ < 2 := Nat.lt_of_le_of_lt lb hcut
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_of_lt_succ hlt)
    congr 3
    refine total_congr fun v _ => ?_
    congr

end Seven
#print axioms Seven.two_sink_flow
