import DemandMetric
import PaperD_TwoPebbling
import StrongProduct

open GraphPebbling.Core GraphPebbling.PaperD Prepub.Demand Prepub

namespace Prepub.Product

set_option maxHeartbeats 1500000

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}

/-- Every connected graph of order at least 2 admits a 2-coloring (by BFS distance parity)
    in which every vertex has an adjacent vertex of the opposite color. -/
theorem bfs_bipartition (hH : Connected H) (hord : 2 ≤ H.order) :
    ∃ (col : W → Bool) (mate : W → W),
      ∀ w, H.adj w (mate w) ∧ col (mate w) ≠ col w := by
  have hex2 : ∃ a b : W, a ≠ b := by
    cases hv : H.verts with
    | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
    | cons a rest =>
      cases rest with
      | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
      | cons b _ =>
        have hnd := H.nodup; rw [hv, List.nodup_cons] at hnd
        exact ⟨a, b, fun h => hnd.1 (h ▸ List.Mem.head _)⟩
  obtain ⟨v0, v1, hne01⟩ := hex2
  let col : W → Bool := fun w => decide (d hH v0 w % 2 = 0)
  have hwalk_last : ∀ {a b : W} {k : Nat}, WalkLen H a b k → 1 ≤ k →
      ∃ u, H.adj u b ∧ WalkLen H a u (k - 1) := by
    intro a b k w
    induction w with
    | refl _ => intro h1; omega
    | @step x y z m e rest ih =>
      intro _
      cases rest with
      | refl _ => exact ⟨x, e, .refl x⟩
      | @step _ y' _ m' e' rest' =>
        obtain ⟨u, hu, w'⟩ := ih (by omega)
        exact ⟨u, hu, .step e w'⟩
  have hzero : d hH v0 v0 = 0 := dist_eq hH ⟨.refl v0, fun _ _ => Nat.zero_le _⟩
  have hex_mate : ∀ w : W, ∃ u : W, H.adj w u ∧ col u ≠ col w := by
    intro w
    by_cases hw : w = v0
    · subst hw
      have hpos : 1 ≤ d hH w v1 := by
        apply Nat.le_of_not_gt; intro z0
        have eq0 : d hH w v1 = 0 := by omega
        have mw := (metric hH w v1).1
        rw [eq0] at mw; cases mw; exact hne01 rfl
      have hfirst : ∀ {a b : W} {k : Nat}, WalkLen H a b k → 1 ≤ k → ∃ u, H.adj a u := by
        intro a b k ww hk
        cases ww with
        | refl => omega
        | step e _ => exact ⟨_, e⟩
      obtain ⟨u, hu⟩ := hfirst (metric hH w v1).1 hpos
      have du : d hH w u = 1 := by
        apply dist_eq hH
        refine ⟨.step hu (.refl u), fun k wk => ?_⟩
        cases wk with
        | refl => exact False.elim (H.irrefl w hu)
        | step _ _ => omega
      refine ⟨u, hu, ?_⟩
      simp [col, hzero, du]
    · have hpos : 1 ≤ d hH v0 w := by
        apply Nat.le_of_not_gt; intro z0
        have eq0 : d hH v0 w = 0 := by omega
        have mw := (metric hH v0 w).1
        rw [eq0] at mw; cases mw; exact hw rfl
      obtain ⟨u, hu, wu⟩ := hwalk_last (metric hH v0 w).1 hpos
      have du_le : d hH v0 u ≤ d hH v0 w - 1 := (metric hH v0 u).2 _ wu
      have dw_le : d hH v0 w ≤ d hH v0 u + 1 := dist_step hH v0 hu
      have du_eq : d hH v0 u + 1 = d hH v0 w := by omega
      refine ⟨u, H.symm hu, ?_⟩
      unfold col
      have ne_mod : d hH v0 u % 2 ≠ d hH v0 w % 2 := by omega
      by_cases h1 : d hH v0 u % 2 = 0 <;> by_cases h2 : d hH v0 w % 2 = 0 <;> simp_all
  exact ⟨col, fun w => Classical.choose (hex_mate w), fun w => Classical.choose_spec (hex_mate w)⟩

/-- Pushing `k` pairs from `G`-fibre `u` to adjacent `G`-fibre `v` in `Cart G H`. -/
theorem push_pairs_fibre (G : Graph V) (H : Graph W) {u v : W} (e : H.adj u v)
    (C : Board (V × W)) (k : Nat) (hk : k ≤ pairSum G (fibre C u)) :
    ∃ C', Reach (Cart G H) C C' ∧
      mass G (fibre C' u) + 2 * k = mass G (fibre C u) ∧
      mass G (fibre C' v) = mass G (fibre C v) + k ∧
      ∀ w, w ≠ u → w ≠ v → fibre C' w = fibre C w := by
  have huv : u ≠ v := fun h => H.irrefl u (h ▸ e)
  induction k generalizing C with
  | zero => exact ⟨C, .refl C, by simp, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    have hpos : 0 < pairSum G (fibre C u) := by omega
    have hex : ∃ x : V, 2 ≤ C (x, u) := by
      apply Classical.byContradiction; intro no
      have h0 : pairSum G (fibre C u) = 0 := by
        apply total_zero_of_all_zero
        intro x _
        have hlt : ¬ 2 ≤ C (x, u) := fun h => no ⟨x, h⟩
        change C (x, u) / 2 = 0; omega
      omega
    obtain ⟨x, hx⟩ := hex
    let C1 : Board (V × W) := fun p =>
      if p = (x, u) then C (x, u) - 2
      else if p = (x, v) then C (x, v) + 1
      else C p
    have hstep : Step (Cart G H) C C1 := by
      refine ⟨(x, u), (x, v), .inl ⟨rfl, e⟩, hx, ?_, ?_, ?_⟩
      · simp [C1]; omega
      · have hne : (x, v) ≠ (x, u) := fun h => huv (Prod.mk.inj h).2.symm
        simp [C1, hne]
      · intro p hp1 hp2; simp [C1, hp1, hp2]
    have hfib_u : fibre C1 u = fun y => if y = x then C (x, u) - 2 else C (y, u) := by
      funext y
      by_cases hy : y = x
      · subst hy; simp [fibre, C1]
      · have h1 : (y, u) ≠ (x, u) := fun h => hy (Prod.mk.inj h).1
        have h2 : (y, u) ≠ (x, v) := fun h => huv (Prod.mk.inj h).2
        simp [fibre, C1, hy, h1, h2]
    have hfib_v : fibre C1 v = fun y => if y = x then C (x, v) + 1 else C (y, v) := by
      funext y
      by_cases hy : y = x
      · subst hy
        have h1 : (y, v) ≠ (y, u) := fun h => huv (Prod.mk.inj h).2.symm
        simp [fibre, C1, h1]
      · have h1 : (y, v) ≠ (x, u) := fun h => huv (Prod.mk.inj h).2.symm
        have h2 : (y, v) ≠ (x, v) := fun h => hy (Prod.mk.inj h).1
        simp [fibre, C1, hy, h1, h2]
    have hfib_oth : ∀ w, w ≠ u → w ≠ v → fibre C1 w = fibre C w := by
      intro w hwu hwv; funext y
      have h1 : (y, w) ≠ (x, u) := fun h => hwu (Prod.mk.inj h).2
      have h2 : (y, w) ≠ (x, v) := fun h => hwv (Prod.mk.inj h).2
      simp [fibre, C1, h1, h2]
    have hmass_u : mass G (fibre C1 u) + 2 = mass G (fibre C u) := by
      have eq : addBoard (fibre C1 u) (single x 2) = fibre C u := by
        funext y; rw [hfib_u]
        by_cases hy : y = x
        · subst hy; simp [addBoard, single, fibre]; omega
        · simp [addBoard, single, fibre, hy]
      have hm := congrArg (mass G) eq
      rw [mass_add, mass_single] at hm
      exact hm
    have hmass_v : mass G (fibre C1 v) = mass G (fibre C v) + 1 := by
      have eq : fibre C1 v = addBoard (fibre C v) (single x 1) := by
        funext y; rw [hfib_v]
        by_cases hy : y = x
        · subst hy; simp [addBoard, single, fibre]
        · simp [addBoard, single, fibre, hy]
      rw [eq, mass_add, mass_single]
    have hpair_u : pairSum G (fibre C1 u) + 1 = pairSum G (fibre C u) := by
      have eq : addBoard (fun y => fibre C1 u y / 2) (single x 1) = (fun y => fibre C u y / 2) := by
        funext y; rw [hfib_u]
        by_cases hy : y = x
        · subst hy; simp [addBoard, single, fibre]; omega
        · simp [addBoard, single, fibre, hy]
      have hm := congrArg (mass G) eq
      rw [mass_add, mass_single] at hm
      exact hm
    obtain ⟨C', r', mu', mv', moth'⟩ := ih C1 (by omega)
    refine ⟨C', reach_head hstep r', by omega, by omega, ?_⟩
    intro w hwu hwv
    exact (moth' w hwu hwv).trans (hfib_oth w hwu hwv)

/-- Push `f u` pairs from every `u` in a nodup source list `L` to `mate u ∉ L`. -/
theorem push_pairs_list (G : Graph V) (H : Graph W) (mate : W → W) (f : W → Nat)
    (L : List W) (hnd : L.Nodup) (hadj : ∀ u ∈ L, H.adj u (mate u))
    (hdisj : ∀ u ∈ L, mate u ∉ L)
    (C : Board (V × W)) (hcap : ∀ u ∈ L, f u ≤ pairSum G (fibre C u)) :
    ∃ C', Reach (Cart G H) C C' ∧
      (∀ u ∈ L, mass G (fibre C' u) + 2 * f u = mass G (fibre C u)) ∧
      (∀ v, v ∉ L → mass G (fibre C' v) =
        mass G (fibre C v) + total (L.filter (fun u => decide (mate u = v))) f) := by
  induction L generalizing C with
  | nil => exact ⟨C, .refl C, by simp, fun v _ => by simp⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hu_adj := hadj u (.head rest)
    have hu_cap := hcap u (.head rest)
    obtain ⟨C1, r1, mu1, mv1, moth1⟩ := push_pairs_fibre G H hu_adj C (f u) hu_cap
    have hrest_cap : ∀ x ∈ rest, f x ≤ pairSum G (fibre C1 x) := by
      intro x hx
      have hxu : x ≠ u := fun h => hnd.1 (h ▸ hx)
      have hxv : x ≠ mate u := fun h => hdisj u (.head rest) (h ▸ .tail u hx)
      rw [moth1 x hxu hxv]
      exact hcap x (.tail u hx)
    obtain ⟨C', r', hsrc', hdst'⟩ := ih hnd.2
      (fun x hx => hadj x (.tail u hx))
      (fun x hx hm => hdisj x (.tail u hx) (.tail u hm))
      C1 hrest_cap
    refine ⟨C', reach_trans r1 r', ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hnm : ∀ y ∈ rest, mate y ≠ x := fun y hy hm => hdisj y (.tail x hy) (hm ▸ .head rest)
        have hfilt : rest.filter (fun y => decide (mate y = x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp [hnm y hy]
        have hu_after := hdst' x hnd.1
        rw [hfilt, total_nil, Nat.add_zero] at hu_after
        omega
      · have hxu : x ≠ u := fun h => hnd.1 (h ▸ hx')
        have hxv : x ≠ mate u := fun h => hdisj u (.head rest) (h ▸ .tail u hx')
        have := hsrc' x hx'
        rw [moth1 x hxu hxv] at this
        exact this
    · intro v hv
      have hvu : v ≠ u := fun h => hv (h ▸ .head rest)
      have hvr : v ∉ rest := fun h => hv (.tail u h)
      have hv_after := hdst' v hvr
      rw [List.filter_cons]
      by_cases hmv : mate u = v
      · subst hmv
        simp only [decide_true, ↓reduceIte, total_cons]
        omega
      · have hvn : v ≠ mate u := Ne.symm hmv
        simp only [hmv, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [moth1 v hvu hvn] at hv_after
        exact hv_after

omit [DecidableEq V] in
/-- Lifting simultaneous `G`-fibre deliveries across all `w : W` into column `r`. -/
theorem lift_all_fibres (G : Graph V) (H : Graph W) (r : V) {C : Board (V × W)} {Y : Board W}
    (hd : ∀ w, Delivers G (fibre C w) r (Y w)) :
    ∃ D, Reach (Cart G H) C D ∧ leBoard Y (fun w => D (r, w)) := by
  have aux : ∀ (L : List W), L.Nodup → ∀ (B : Board (V × W)),
      (∀ w ∈ L, fibre B w = fibre C w) →
      ∃ D, Reach (Cart G H) B D ∧ (∀ w ∈ L, Y w ≤ D (r, w)) ∧
        ∀ w, w ∉ L → fibre D w = fibre B w := by
    intro L; induction L with
    | nil => intro _ B _; exact ⟨B, .refl B, by simp, fun _ _ => rfl⟩
    | cons w rest ih =>
      intro hnd B hmatch
      rw [List.nodup_cons] at hnd
      obtain ⟨D, rD, hY, hoth⟩ := ih hnd.2 B (fun u hu => hmatch u (.tail w hu))
      obtain ⟨E, rE, hEr⟩ := hd w
      obtain ⟨F, rF, hFw, hFoth⟩ :=
        reach_lift_fibre G H w rE D ((hoth w hnd.1).trans (hmatch w (.head rest)))
      refine ⟨F, reach_trans rD rF, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · change Y u ≤ fibre F u r; rw [hFw]; exact hEr
        · have hne : u ≠ w := fun h => hnd.1 (h ▸ hu')
          change Y u ≤ fibre F u r; rw [hFoth u hne]; exact hY u hu'
      · intro u hu
        rw [List.mem_cons] at hu
        exact (hFoth u (fun h => hu (.inl h))).trans (hoth u (fun h => hu (.inr h)))
  obtain ⟨D, rD, hY, _⟩ := aux H.verts H.nodup C (fun _ _ => rfl)
  exact ⟨D, rD, fun w => hY w (H.complete w)⟩

/-- Lifting a reach in `H` along the single fixed `G`-vertex `r`. -/
theorem reach_lift_right (G : Graph V) (H : Graph W) (r : V)
    {A B : Board W} (hr : Reach H A B) :
    ∀ C : Board (V × W), (∀ w, A w ≤ C (r, w)) →
    ∃ D, Reach (Cart G H) C D ∧ ∀ w, B w ≤ D (r, w) := by
  induction hr with
  | refl => intro C hC; exact ⟨C, .refl C, hC⟩
  | @tail X Y _ hstep ih =>
    intro C hC
    obtain ⟨C1, r1, h1⟩ := ih C hC
    obtain ⟨u, v, e, hge, hu, hv, ho⟩ := hstep
    have huv : u ≠ v := fun h => H.irrefl u (h ▸ e)
    let C2 : Board (V × W) := fun p =>
      if p = (r, u) then C1 (r, u) - 2
      else if p = (r, v) then C1 (r, v) + 1
      else C1 p
    have st : Step (Cart G H) C1 C2 := by
      refine ⟨(r, u), (r, v), .inl ⟨rfl, e⟩, by have := h1 u; omega, ?_, ?_, ?_⟩
      · simp [C2]; have := h1 u; omega
      · have hne : (r, v) ≠ (r, u) := fun h => huv (Prod.mk.inj h).2.symm
        simp [C2, hne]
      · intro p hp1 hp2; simp [C2, hp1, hp2]
    refine ⟨C2, .tail r1 st, fun w => ?_⟩
    by_cases hwu : w = u
    · subst hwu; simp [C2]; have := h1 w; omega
    · by_cases hwv : w = v
      · subst hwv
        have hne : (r, w) ≠ (r, u) := fun h => huv (Prod.mk.inj h).2.symm
        simp [C2, hne]; have := h1 w; omega
      · have h1' : (r, w) ≠ (r, u) := fun h => hwu (Prod.mk.inj h).2
        have h2' : (r, w) ≠ (r, v) := fun h => hwv (Prod.mk.inj h).2
        simp [C2, h1', h2', ho w hwu hwv]; exact h1 w

/-- On any board `C'` failing `(r, s)` in `Cart G H`, the total number of full `p`-blocks
    across all `G`-fibres is strictly less than `q = π(H, s)`. -/
theorem fibre_quotient_lt (hG : Connected G) (hH : Connected H) {r : V} {s : W}
    {C' : Board (V × W)} (fail : ¬ Solves (Cart G H) C' (r, s)) :
    total H.verts (fun w => mass G (fibre C' w) / piRooted G hG r 1) < piRooted H hH s 1 := by
  let p := piRooted G hG r 1
  let q := piRooted H hH s 1
  let Y : Board W := fun w => mass G (fibre C' w) / p
  have hd : ∀ w, Delivers G (fibre C' w) r (Y w) := by
    intro w
    apply (piRooted_spec G hG r (Y w)).1
    exact Nat.le_trans (piRooted_mul_le G hG r (Y w))
      (by rw [Nat.mul_comm]; exact Nat.mul_div_le (mass G (fibre C' w)) p)
  apply Nat.lt_of_not_ge; intro ge
  obtain ⟨D, rD, hDY⟩ := lift_all_fibres G H r hd
  obtain ⟨E, rE, hEs⟩ := (piRooted_spec H hH s 1).1 Y ge
  obtain ⟨F, rF, hFE⟩ := reach_lift_right G H r rE D hDY
  exact fail ⟨F, reach_trans rD rF, Nat.le_trans hEs (hFE s)⟩

/-- Double-sum identity: summing `total (L.filter (mate = v)) f` over all `v` outside `L`
    recovers `total L f` when every `u ∈ L` has `mate u ∈ R`. -/
theorem total_fiber_sum (L R : List W) (hR : R.Nodup) (mate : W → W) (f : W → Nat)
    (hmap : ∀ u ∈ L, mate u ∈ R) :
    total R (fun v => total (L.filter (fun u => decide (mate u = v))) f) = total L f := by
  induction L with
  | nil => simp [total_zero_of_all_zero]
  | cons u rest ih =>
    have hrest := ih (fun x hx => hmap x (.tail u hx))
    have huR : mate u ∈ R := hmap u (.head rest)
    have hstep : ∀ (M : List W), M.Nodup →
        total M (fun v => total ((u :: rest).filter (fun x => decide (mate x = v))) f) =
        total M (fun v => total (rest.filter (fun x => decide (mate x = v))) f) +
        (if mate u ∈ M then f u else 0) := by
      intro M; induction M with
      | nil => intro _; simp
      | cons v ms ihm =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [total_cons]
        rw [ihm hnd.2, List.filter_cons]
        by_cases hmv : mate u = v
        · subst hmv
          simp only [decide_true, ↓reduceIte, total_cons, List.mem_cons, true_or, hnd.1]
          omega
        · simp only [hmv, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, false_or]
          omega
    rw [hstep R hR, hrest, total_cons]
    simp [huR]; omega

omit [DecidableEq V] [DecidableEq W] in
/-- `oddCount (Cart G H) C` equals the sum of `oddCount G (fibre C w)` over `w ∈ H.verts`. -/
theorem oddCount_cart_eq_sum_fibres (G : Graph V) (H : Graph W) (C : Board (V × W)) :
    oddCount (Cart G H) C = total H.verts (fun w => oddCount G (fibre C w)) := by
  have len_eq_total : ∀ {α : Type} (l : List α) (p : α → Bool),
      (l.filter p).length = total l (fun x => if p x then 1 else 0) := by
    intro α l p; induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.filter_cons, total_cons]
      cases p x <;> simp [ih, Nat.add_comm]
  unfold oddCount Cart fibre
  rw [len_eq_total]
  have haux : ∀ (lv : List V) (lw : List W),
      total (lv.flatMap (fun v => lw.map (fun w => (v, w))))
        (fun x => if decide (C x % 2 = 1) then 1 else 0) =
      total lw (fun w => total lv (fun v => if decide (C (v, w) % 2 = 1) then 1 else 0)) := by
    intro lv; induction lv with
    | nil => intro lw; simp [total_zero_of_all_zero (fun _ _ => rfl)]
    | cons a rest ih =>
      intro lw
      rw [List.flatMap_cons, total_append, ih lw]
      have hmap : ∀ l : List W,
          total (l.map (fun w => (a, w))) (fun x => if decide (C x % 2 = 1) then 1 else 0) =
          total l (fun w => if decide (C (a, w) % 2 = 1) then 1 else 0) := by
        intro l; induction l with
        | nil => rfl
        | cons b t iht => simp only [List.map_cons, total_cons, iht]
      rw [hmap lw, ← total_add]; rfl
  rw [haux G.verts H.verts]
  apply total_congr
  intro w _
  exact (len_eq_total G.verts (fun v => decide (C (v, w) % 2 = 1))).symm

/-- **Universal Bipartite-Sweep Cartesian Product Bound (all finite connected `G, H`, `2 ≤ |H|`):**
    On any losing board `C` for `(r, s)` in `G □ H`, setting `p = π(G, r)` and `q = π(H, s)`,
    `4 * mass C ≤ 4 * p * (q - 1) + 3 * |H| * (p - 1) + |H| + oddCount C`. -/
theorem cartesian_bipartite_bound (hG : Connected G) (hH : Connected H) (hord : 2 ≤ H.order)
    {r : V} {s : W} {C : Board (V × W)} (fail : ¬ Solves (Cart G H) C (r, s)) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * mass (Cart G H) C ≤ 4 * p * (q - 1) + 3 * H.order * (p - 1) + H.order + oddCount (Cart G H) C := by
  dsimp only
  let p := piRooted G hG r 1
  let q := piRooted H hH s 1
  have hp_ord : G.order ≤ p := piRooted_ge_order G hG r
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (List.length_pos_of_mem (G.complete r)) hp_ord
  have hq_pos : 0 < q := Nat.lt_of_lt_of_le (List.length_pos_of_mem (H.complete s)) (piRooted_ge_order H hH s)
  obtain ⟨col, mate, hbip⟩ := bfs_bipartition hH hord
  let M : W → Nat := fun w => mass G (fibre C w)
  let a : W → Nat := fun w => M w / p
  let rem : W → Nat := fun w => M w % p
  let f : W → Nat := fun w => if 0 < a w then rem w / 2 else pairSum G (fibre C w)
  have hf_cap : ∀ w, f w ≤ pairSum G (fibre C w) := by
    intro w
    dsimp only [f]
    split
    · next hpos =>
      have hdiv := Nat.div_add_mod (M w) p
      have hmo := mass_eq_two_pairSum_add_odd G (fibre C w)
      have hodd : oddCount G (fibre C w) ≤ G.order := List.length_filter_le _ _
      have hpa : p ≤ p * a w := Nat.le_mul_of_pos_right p hpos
      change p * a w + rem w = M w at hdiv
      change M w = 2 * pairSum G (fibre C w) + oddCount G (fibre C w) at hmo
      omega
    · exact Nat.le_refl _
  have hf_rem : ∀ w, 2 * f w ≤ rem w := by
    intro w
    dsimp only [f]
    split
    · omega
    · next hz =>
      have ha0 : a w = 0 := by omega
      have hdiv := Nat.div_add_mod (M w) p
      have hmo := mass_eq_two_pairSum_add_odd G (fibre C w)
      change p * a w + rem w = M w at hdiv
      change M w = 2 * pairSum G (fibre C w) + oddCount G (fibre C w) at hmo
      rw [ha0, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
  -- One-sided sweep bound for a chosen color `b : Bool`.
  have sweep_side : ∀ b : Bool,
      let L := H.verts.filter (fun w => col w == b)
      let R := H.verts.filter (fun w => !(col w == b))
      p * total H.verts a + total R rem + total L f ≤ p * (q - 1) + R.length * (p - 1) := by
    intro b
    dsimp only
    let L := H.verts.filter (fun w => col w == b)
    let R := H.verts.filter (fun w => !(col w == b))
    have hL_nd : L.Nodup := nodup_filter _ H.nodup
    have hR_nd : R.Nodup := nodup_filter _ H.nodup
    have hdisj : ∀ u ∈ L, mate u ∉ L := by
      intro u hu hm
      have h1 : (col u == b) = true := (List.mem_filter.mp hu).2
      have h2 : (col (mate u) == b) = true := (List.mem_filter.mp hm).2
      have hne := (hbip u).2
      cases hc1 : col u <;> cases hc2 : col (mate u) <;> cases b <;> simp_all
    have hmap : ∀ u ∈ L, mate u ∈ R := by
      intro u hu
      have h1 : (col u == b) = true := (List.mem_filter.mp hu).2
      have hne := (hbip u).2
      rw [List.mem_filter]
      refine ⟨H.complete (mate u), ?_⟩
      cases hc1 : col u <;> cases hc2 : col (mate u) <;> cases b <;> simp_all
    obtain ⟨C', rC', hsrc, hdst⟩ := push_pairs_list G H mate f L hL_nd
      (fun u _ => (hbip u).1) hdisj C (fun u _ => hf_cap u)
    have fail' : ¬ Solves (Cart G H) C' (r, s) := by
      rintro ⟨E, rE, hE⟩
      exact fail ⟨E, reach_trans rC' rE, hE⟩
    have hlt := fibre_quotient_lt hG hH fail'
    have hle_q : total H.verts (fun w => mass G (fibre C' w) / p) ≤ q - 1 := by
      change total H.verts (fun w => mass G (fibre C' w) / p) < q at hlt; omega
    have hsplit_a := total_filter_split H.verts (fun w => col w == b) a
    have hsplit_q := total_filter_split H.verts (fun w => col w == b)
      (fun w => mass G (fibre C' w) / p)
    have hL_ge : total L a ≤ total L (fun w => mass G (fibre C' w) / p) := by
      apply total_le_total
      intro u hu
      have hmu := hsrc u hu
      have hdiv := Nat.div_add_mod (M u) p
      have hfr := hf_rem u
      change p * a u + rem u = mass G (fibre C u) at hdiv
      have hge : p * a u ≤ mass G (fibre C' u) := by omega
      have := Nat.div_le_div_right (c := p) hge
      rwa [Nat.mul_div_cancel_left (a u) hp_pos] at this
    have hR_ge : p * total R a + total R rem + total L f ≤
        p * total R (fun w => mass G (fibre C' w) / p) + R.length * (p - 1) := by
      have hsum_inc := total_fiber_sum L R hR_nd mate f hmap
      rw [← hsum_inc, ← total_scale_left, ← total_scale_left, ← total_const R (p - 1),
          ← total_add, ← total_add, ← total_add]
      apply total_le_total
      intro v hv
      have hv_notL : v ∉ L := by
        intro hmem
        have h1 := (List.mem_filter.mp hv).2
        have h2 := (List.mem_filter.mp hmem).2
        simp_all
      have hmv := hdst v hv_notL
      have hdiv1 := Nat.div_add_mod (M v) p
      have hdiv2 := Nat.div_add_mod (mass G (fibre C' v)) p
      have hmod2 := Nat.mod_lt (mass G (fibre C' v)) hp_pos
      change p * a v + rem v = mass G (fibre C v) at hdiv1
      omega
    have hmul := Nat.mul_le_mul_left p hle_q
    change p * total H.verts (fun w => mass G (fibre C' w) / p) ≤ p * (q - 1) at hmul
    rw [hsplit_q, Nat.mul_add] at hmul
    have hL_mul := Nat.mul_le_mul_left p hL_ge
    change p * total L a ≤ p * total L (fun w => mass G (fibre C' w) / p) at hL_mul
    change p * total (H.verts.filter (fun w => col w == b)) a ≤
        p * total (H.verts.filter (fun w => col w == b)) (fun w => mass G (fibre C' w) / p) at hL_mul
    change p * total (H.verts.filter (fun w => !(col w == b))) a +
        total (H.verts.filter (fun w => !(col w == b))) rem +
        total (H.verts.filter (fun w => col w == b)) f ≤
        p * total (H.verts.filter (fun w => !(col w == b))) (fun w => mass G (fibre C' w) / p) +
        (H.verts.filter (fun w => !(col w == b))).length * (p - 1) at hR_ge
    rw [hsplit_a, Nat.mul_add]
    omega
  have sT := sweep_side true
  have sF := sweep_side false
  dsimp only at sT sF
  -- Relate the two complementary filter partitions of `H.verts`.
  have hcomp_rem : total (H.verts.filter (fun w => !(col w == true))) rem +
      total (H.verts.filter (fun w => !(col w == false))) rem = total H.verts rem := by
    have h1 := total_filter_split H.verts (fun w => col w == true) rem
    have h2 : H.verts.filter (fun w => !(col w == false)) = H.verts.filter (fun w => col w == true) := by
      congr 1; funext w; cases col w <;> rfl
    rw [h2]; omega
  have hcomp_f : total (H.verts.filter (fun w => col w == true)) f +
      total (H.verts.filter (fun w => col w == false)) f = total H.verts f := by
    have h1 := total_filter_split H.verts (fun w => col w == true) f
    have h2 : H.verts.filter (fun w => col w == false) = H.verts.filter (fun w => !(col w == true)) := by
      congr 1; funext w; cases col w <;> rfl
    rw [h2]; omega
  have hcomp_len : (H.verts.filter (fun w => !(col w == true))).length +
      (H.verts.filter (fun w => !(col w == false))).length = H.order := by
    have h1 := total_filter_split H.verts (fun w => col w == true) (fun _ => 1)
    have h2 : H.verts.filter (fun w => !(col w == false)) = H.verts.filter (fun w => col w == true) := by
      congr 1; funext w; cases col w <;> rfl
    rw [total_const, total_const, total_const, Nat.mul_one, Nat.mul_one, Nat.mul_one] at h1
    rw [h2]; unfold Graph.order; omega
  have hboth : 2 * (p * total H.verts a) + total H.verts rem + total H.verts f ≤
      2 * (p * (q - 1)) + H.order * (p - 1) := by
    have hadd := Nat.add_le_add sT sF
    have hlen_mul : (H.verts.filter (fun w => !(col w == true))).length * (p - 1) +
        (H.verts.filter (fun w => !(col w == false))).length * (p - 1) = H.order * (p - 1) := by
      rw [← Nat.add_mul, hcomp_len]
    omega
  -- Relate `rem` to `2 * f + 1 + oddCount`.
  have hrem_le : total H.verts rem ≤
      2 * total H.verts f + H.order + oddCount (Cart G H) C := by
    have hord_tot : H.order = total H.verts (fun _ => 1) := by
      unfold Graph.order; rw [total_const, Nat.mul_one]
    rw [oddCount_cart_eq_sum_fibres, hord_tot, ← total_scale_left, ← total_add, ← total_add]
    apply total_le_total
    intro w _
    dsimp only [f]
    split
    · omega
    · next hz =>
      have ha0 : a w = 0 := by omega
      have hdiv := Nat.div_add_mod (M w) p
      have hmo := mass_eq_two_pairSum_add_odd G (fibre C w)
      change p * a w + rem w = M w at hdiv
      change M w = 2 * pairSum G (fibre C w) + oddCount G (fibre C w) at hmo
      rw [ha0, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
  -- Relate `mass (Cart G H) C = p * total H.verts a + total H.verts rem`, and `total H.verts rem ≤ H.order * (p - 1)`.
  have hmass_eq : mass (Cart G H) C = p * total H.verts a + total H.verts rem := by
    rw [mass_cart_eq_sum_fibres, ← total_scale_left, ← total_add]
    apply total_congr
    intro w _
    exact (Nat.div_add_mod (M w) p).symm
  have hrem_hi : total H.verts rem ≤ H.order * (p - 1) := by
    unfold Graph.order
    rw [← total_const]
    apply total_le_total
    intro w _
    have := Nat.mod_lt (M w) hp_pos
    change rem w < p at this
    omega
  change 4 * mass (Cart G H) C ≤ 4 * p * (q - 1) + 3 * H.order * (p - 1) + H.order + oddCount (Cart G H) C
  rw [Nat.mul_assoc 4 p (q - 1), Nat.mul_assoc 3 H.order (p - 1)]
  omega

/-- **Odd-Count Forcing Bound above `7/4`:**
    On any losing board `C` for `(r, s)` in `G □ H` (`2 ≤ H.order`),
    `4 * mass C < 7 * π(G, r) * π(H, s) + oddCount C`. -/
theorem cartesian_odd_forcing (hG : Connected G) (hH : Connected H) (hord : 2 ≤ H.order)
    {r : V} {s : W} {C : Board (V × W)} (fail : ¬ Solves (Cart G H) C (r, s)) :
    4 * mass (Cart G H) C <
      7 * (piRooted G hG r 1 * piRooted H hH s 1) + oddCount (Cart G H) C := by
  have hb := cartesian_bipartite_bound hG hH hord fail
  dsimp only at hb
  have hp_pos : 1 ≤ piRooted G hG r 1 :=
    Nat.le_trans (List.length_pos_of_mem (G.complete r)) (piRooted_ge_order G hG r)
  have hq_ord : H.order ≤ piRooted H hH s 1 := piRooted_ge_order H hH s
  have h1 : 3 * H.order * (piRooted G hG r 1 - 1) + H.order ≤
      3 * (piRooted G hG r 1 * piRooted H hH s 1) := by
    have hm : 3 * H.order * piRooted G hG r 1 ≤ 3 * piRooted H hH s 1 * piRooted G hG r 1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hq_ord)
    rw [Nat.mul_sub, Nat.mul_one]
    have h3 : 3 * H.order ≤ 3 * H.order * piRooted G hG r 1 :=
      Nat.le_mul_of_pos_right _ hp_pos
    have hcomm : 3 * piRooted H hH s 1 * piRooted G hG r 1 =
        3 * (piRooted G hG r 1 * piRooted H hH s 1) := by ac_rfl
    omega
  have h2 : 4 * piRooted G hG r 1 * (piRooted H hH s 1 - 1) <
      4 * (piRooted G hG r 1 * piRooted H hH s 1) := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_assoc]
    have h4 : 4 * piRooted G hG r 1 ≤ 4 * (piRooted G hG r 1 * piRooted H hH s 1) := by
      have := Nat.le_mul_of_pos_right (piRooted G hG r 1) (show 0 < piRooted H hH s 1 by omega)
      omega
    omega
  omega

/-- **Unconditional Universal `7/4` Bound for All Even-Pile Boards on Arbitrary Cartesian Products:**
    For EVERY pair of finite connected graphs `G, H` (no order or diameter restriction)
    and EVERY board `C` whose piles are all even (`oddCount = 0`),
    mass `≥ (7/4) π(G, r) π(H, s)` solves `(r, s)` in `G □ H`. -/
theorem cartesian_even_7_4 (hG : Connected G) (hH : Connected H)
    {r : V} {s : W} {C : Board (V × W)} (heven : oddCount (Cart G H) C = 0)
    (hbig : 7 * (piRooted G hG r 1 * piRooted H hH s 1) ≤ 4 * mass (Cart G H) C) :
    Solves (Cart G H) C (r, s) := by
  by_cases hord : 2 ≤ H.order
  · apply Classical.byContradiction; intro fail
    have hb := cartesian_odd_forcing hG hH hord fail
    rw [heven, Nat.add_zero] at hb
    omega
  · -- `H.order = 1`: `H.verts = [s]`, so `Cart G H` has a single `G`-fibre `fibre C s`.
    have hmem : s ∈ H.verts := H.complete s
    have hsing : H.verts = [s] := by
      cases hv : H.verts with
      | nil => rw [hv] at hmem; cases hmem
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hv] at hmem
          have hs : s = a := List.mem_singleton.mp hmem
          subst hs; rfl
        | cons b rest' =>
          unfold Graph.order at hord; rw [hv] at hord; simp at hord
    have hmass_s : mass (Cart G H) C = mass G (fibre C s) := by
      rw [mass_cart_eq_sum_fibres, hsing]; simp
    have hq_pos : 1 ≤ piRooted H hH s 1 :=
      Nat.le_trans (List.length_pos_of_mem hmem) (piRooted_ge_order H hH s)
    have hp_le : piRooted G hG r 1 ≤ mass G (fibre C s) := by
      have hmul : piRooted G hG r 1 * 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 :=
        Nat.mul_le_mul_left _ hq_pos
      omega
    obtain ⟨E, rE, hEr⟩ := (piRooted_spec G hG r 1).1 (fibre C s) hp_le
    obtain ⟨F, rF, hFs, _⟩ := reach_lift_fibre G H s rE C rfl
    exact ⟨F, rF, by change 1 ≤ fibre F s r; rw [hFs]; exact hEr⟩

omit [DecidableEq V] [DecidableEq W] in
/-- Every legal reach in `Cart G H` is also a legal reach in `Strong G H`. -/
theorem reach_cart_to_strong (G : Graph V) (H : Graph W) {A B : Board (V × W)}
    (p : Reach (Cart G H) A B) : Reach (Strong G H) A B := by
  induction p with
  | refl => exact .refl _
  | tail _ s ih =>
    obtain ⟨u, v, e, hge, hu, hv, ho⟩ := s
    exact .tail ih ⟨u, v, .inl e, hge, hu, hv, ho⟩

/-- **Strong-Product Bipartite-Sweep Bound (arbitrary connected `G, H`, `2 ≤ |H|`):** -/
theorem strong_bipartite_bound (hG : Connected G) (hH : Connected H) (hord : 2 ≤ H.order)
    {r : V} {s : W} {C : Board (V × W)} (fail : ¬ Solves (Strong G H) C (r, s)) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * mass (Strong G H) C ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + H.order + oddCount (Strong G H) C := by
  have cfail : ¬ Solves (Cart G H) C (r, s) := by
    rintro ⟨E, p, hE⟩
    exact fail ⟨E, reach_cart_to_strong G H p, hE⟩
  exact cartesian_bipartite_bound hG hH hord cfail

/-- **Unconditional Universal `7/4` Bound for All Even-Pile Boards on Arbitrary Strong Products:** -/
theorem strong_even_7_4 (hG : Connected G) (hH : Connected H)
    {r : V} {s : W} {C : Board (V × W)} (heven : oddCount (Strong G H) C = 0)
    (hbig : 7 * (piRooted G hG r 1 * piRooted H hH s 1) ≤ 4 * mass (Strong G H) C) :
    Solves (Strong G H) C (r, s) := by
  obtain ⟨E, p, hE⟩ := cartesian_even_7_4 hG hH heven hbig
  exact ⟨E, reach_cart_to_strong G H p, hE⟩

end Prepub.Product
