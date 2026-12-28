import GateCoverLimit
import BallVolumeBarrier

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.GateRow Prepub.Diagonal Prepub.Charge Prepub.Demand Prepub.Barrier Prepub.Product

namespace Prepub.GateSharp

set_option maxHeartbeats 3000000

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}

/-! ### Part 1: Weighted Strong-Product Master Theory (Rescuing `π(H, s) - |H|`) -/

/-- Total hub weight across a strategy list `L`. -/
def hubTotal {r : V} (L : List (Strategy G r)) : Nat :=
  total L (fun t => t.w t.hub)

theorem hubTotal_le_mass (G : Graph V) {r : V} (L : List (Strategy G r)) :
    hubTotal L ≤ mass G (combined L) := by
  rw [sum_weights]
  apply total_le_total
  intro t _
  exact le_total_of_mem (G.complete t.hub)

/-- **Weighted Sum-of-Strategies Bound (rescuing `(π(H, s) - |H|) * hubTotal L` from `GateEstimate.weighted`):**
    For EVERY connected `H` (`2 ≤ |H|`), EVERY losing board `C` for `(r, s)` in `G ⊠ H`,
    and EVERY strategy list `L`:
    `GateRow.value G H (combined L) C + total L credit ≤ (M - K) * |H| + K * π(H, s)`,
    where `M = mass G (combined L)` and `K = hubTotal L`. -/
theorem sum_weighted_bounds (b : Connected H) (ord : 2 ≤ H.order) {r : V} {s : W}
    {C : Board (V × W)} (bad : Miss (Strong G H) C (r, s))
    (L : List (Strategy G r)) :
    GateRow.value G H (combined L) C + total L credit ≤
      (mass G (combined L) - hubTotal L) * H.order + hubTotal L * piRooted H b s 1 := by
  classical
  have hm := total_le_total (xs := L) (fun t _ => weighted t b ord bad)
  rw [total_add, total_add, total_scale_left, total_scale_left, ← sum_weights] at hm
  change total L (fun t => GateRow.value G H t.w C) + total L credit ≤
    H.order * mass G (combined L) + (piRooted H b s 1 - H.order) * hubTotal L at hm
  have hval : GateRow.value G H (combined L) C = total L (fun t => GateRow.value G H t.w C) := by
    unfold GateRow.value mass
    rw [← transpose (Strong G H).verts L (fun t v => t.w v.1 * C v)]
    apply total_congr
    intro v _
    rw [Nat.mul_comm]
    simp only [Nat.mul_comm _ (C v), total_scale_left, combined]
  rw [← hval] at hm
  have hKM : hubTotal L ≤ mass G (combined L) := hubTotal_le_mass G L
  have hHq : H.order ≤ piRooted H b s 1 := piRooted_ge_order H b s
  have halg : H.order * mass G (combined L) + (piRooted H b s 1 - H.order) * hubTotal L =
      (mass G (combined L) - hubTotal L) * H.order + hubTotal L * piRooted H b s 1 := by
    have h1 : H.order * mass G (combined L) =
        H.order * (mass G (combined L) - hubTotal L) + H.order * hubTotal L := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hKM]
    have h2 : (piRooted H b s 1 - H.order) * hubTotal L + H.order * hubTotal L =
        piRooted H b s 1 * hubTotal L := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hHq]
    rw [h1, Nat.mul_comm H.order (mass G (combined L) - hubTotal L),
        Nat.mul_comm (hubTotal L) (piRooted H b s 1)]
    omega
  rw [halg] at hm
  exact hm

/-- **Weighted Cover Strong-Product Price Theorem:**
    If `L` covers every vertex of `G` with multiplicity at least `u` and has positive root credit,
    then for EVERY connected `H` (`2 ≤ |H|`), `s : W`, and any bound `B` with
    `(M - K) * |H| + K * π(H, s) ≤ u * B`, we have `π(G ⊠ H, (r, s)) ≤ B`. -/
theorem weighted_cover_price (g : Connected G) (b : Connected H) (ord : 2 ≤ H.order)
    {r : V} (s : W) (L : List (Strategy G r)) {u B : Nat}
    (cover : ∀ x, u ≤ combined L x) (cred : 0 < total L credit)
    (hB : (mass G (combined L) - hubTotal L) * H.order + hubTotal L * piRooted H b s 1 ≤ u * B) :
    piRooted (Strong G H) (sc g b) (r, s) 1 ≤ B := by
  apply piRooted_le_of_upper
  intro C hC
  apply Classical.byContradiction
  intro bad
  have h1 := sum_weighted_bounds b ord (C := C) (s := s) bad L
  have h2 : u * mass (Strong G H) C ≤ GateRow.value G H (combined L) C := by
    unfold GateRow.value mass
    rw [← total_scale_left]
    exact total_le_total (fun v _ => Nat.mul_le_mul_right (C v) (cover v.1))
  have h3 : u * B ≤ u * mass (Strong G H) C := Nat.mul_le_mul_left u hC
  omega

/-! ### Part 2: Universal `ecc_G(r) ≤ 3` Strong-Product Theory -/

/-- Build a strategy list indexed by the `L_1(r)` vertices (`d hG r g = 1`) in `l`. -/
noncomputable def mkGateList (hG : Connected G) (r : V)
    (mkT : ∀ g : V, d hG r g = 1 → Strategy G r) : List V → List (Strategy G r)
  | [] => []
  | g :: tl =>
    if hg : d hG r g = 1 then mkT g hg :: mkGateList hG r mkT tl
    else mkGateList hG r mkT tl

omit [DecidableEq V] in
theorem total_mkGateList (hG : Connected G) (r : V)
    (mkT : ∀ g : V, d hG r g = 1 → Strategy G r) (f : Strategy G r → Nat) (l : List V) :
    total (mkGateList hG r mkT l) f =
      total l (fun g => if hg : d hG r g = 1 then f (mkT g hg) else 0) := by
  induction l with
  | nil => rfl
  | cons g tl ih =>
    simp only [mkGateList, total_cons]
    by_cases hg : d hG r g = 1
    · simp only [hg, ↓reduceDIte, total_cons, ih]
    · simp only [hg, ↓reduceDIte, Nat.zero_add, ih]

omit [DecidableEq V] in
theorem adj_of_dist_one (hG : Connected G) {r g : V} (hg : d hG r g = 1) : G.adj g r := by
  have hw := (metric hG r g).1
  rw [hg] at hw
  cases hw with
  | step e hw' => cases hw'; exact G.symm e

omit [DecidableEq V] in
theorem exists_parent_of_dist_succ (hG : Connected G) {r x : V} {k : Nat}
    (hx : d hG r x = k + 1) : ∃ y, G.adj x y ∧ d hG r y = k := by
  have hw := (metric hG x r).1
  rw [dist_symm hG x r, hx] at hw
  cases hw with
  | @step _ y _ _ e hw' =>
    have hle : d hG r y ≤ k := (metric hG r y).2 k (Barrier.walkLen_symm hw')
    have hge : k + 1 ≤ d hG r y + 1 := by
      rw [← hx]; exact dist_step hG r (G.symm e)
    exact ⟨y, e, by omega⟩

omit [DecidableEq V] in
private theorem total_single_mem {l : List V} (hnd : l.Nodup) {x : V} (hx : x ∈ l)
    (f : V → Nat) (hzero : ∀ y ∈ l, y ≠ x → f y = 0) :
    total l f = f x := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hz : total tl f = 0 :=
        total_zero_of_all_zero (fun y hy => hzero y (List.mem_cons_of_mem _ hy) (fun h => hnd.1 (h ▸ hy)))
      omega
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ hmem)
      have hfa : f a = 0 := hzero a List.mem_cons_self hne
      rw [hfa, Nat.zero_add]
      exact ih hnd.2 hmem (fun y hy => hzero y (List.mem_cons_of_mem _ hy))

omit [DecidableEq V] in
private theorem total_pair_mem {l : List V} (hnd : l.Nodup) {x1 x2 : V}
    (hne : x1 ≠ x2) (hx1 : x1 ∈ l) (hx2 : x2 ∈ l)
    (f : V → Nat) (hzero : ∀ y ∈ l, y ≠ x1 → y ≠ x2 → f y = 0) :
    total l f = f x1 + f x2 := by
  induction l with
  | nil => cases hx1
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [total_cons]
    rcases List.mem_cons.mp hx1 with rfl | h1
    · have h2 : x2 ∈ tl := (List.mem_cons.mp hx2).resolve_left (Ne.symm hne)
      rw [total_single_mem hnd.2 h2 f (fun y hy hy2 =>
        hzero y (List.mem_cons_of_mem _ hy) (fun eq => hnd.1 (eq ▸ hy)) hy2)]
    · rcases List.mem_cons.mp hx2 with rfl | h2
      · rw [total_single_mem hnd.2 h1 f (fun y hy hy1 =>
          hzero y (List.mem_cons_of_mem _ hy) hy1 (fun eq => hnd.1 (eq ▸ hy)))]
        omega
      · have ha1 : a ≠ x1 := fun eq => hnd.1 (eq ▸ h1)
        have ha2 : a ≠ x2 := fun eq => hnd.1 (eq ▸ h2)
        rw [hzero a List.mem_cons_self ha1 ha2, Nat.zero_add]
        exact ih hnd.2 h1 h2 (fun y hy => hzero y (List.mem_cons_of_mem _ hy))

/-- **Universal `ecc_G(r) ≤ 3` Weighted Gate Cover (NO 2-connectivity, NO double-gate assumption):**
    For EVERY connected graph `G` with `ecc_G(r) ≤ 3`, there exists a `u = 1` strategy list `L`
    with positive credit, `M = mass G (combined L)`, and `K = hubTotal L` satisfying:
    1. `∀ x, 1 ≤ combined L x` and `0 < total L credit`,
    2. `3 * M ≤ 5 * G.order - 2`,
    3. `K ≤ G.order` and `M - K ≤ 3 * (G.order - K)`. -/
theorem ecc_three_weighted_cover (hG : Connected G) (r : V) (ecc : ∀ v, d hG r v ≤ 3) :
    ∃ L : List (Strategy G r),
      (∀ x, 1 ≤ combined L x) ∧
      0 < total L credit ∧
      3 * mass G (combined L) ≤ 5 * G.order - 2 ∧
      hubTotal L ≤ G.order ∧
      mass G (combined L) - hubTotal L ≤ 3 * (G.order - hubTotal L) := by
  classical
  let par2 : V → V := fun y =>
    if hy : d hG r y = 2 then Classical.choose (exists_parent_of_dist_succ hG hy) else r
  have hpar2 : ∀ y, d hG r y = 2 → G.adj y (par2 y) ∧ d hG r (par2 y) = 1 := by
    intro y hy; simp only [par2, hy, ↓reduceDIte]
    exact Classical.choose_spec (exists_parent_of_dist_succ hG hy)
  let par3 : V → V := fun x =>
    if hx : d hG r x = 3 then Classical.choose (exists_parent_of_dist_succ hG hx) else r
  have hpar3 : ∀ x, d hG r x = 3 → G.adj x (par3 x) ∧ d hG r (par3 x) = 2 := by
    intro x hx; simp only [par3, hx, ↓reduceDIte]
    exact Classical.choose_spec (exists_parent_of_dist_succ hG hx)
  let gate3 : V → V := fun x => par2 (par3 x)
  have hgate3 : ∀ x, d hG r x = 3 → d hG r (gate3 x) = 1 := fun x hx =>
    (hpar2 (par3 x) (hpar3 x hx).2).2
  let hasChild2 : V → Prop := fun y => d hG r y = 2 ∧ ∃ x, d hG r x = 3 ∧ par3 x = y
  let hasChild1 : V → Prop := fun g => d hG r g = 1 ∧ ∃ x, d hG r x = 3 ∧ gate3 x = g
  let Tr : Strategy G r := {
    hub := r
    near := .inl rfl
    w := fun v => if v = r then 1 else 0
    cap := fun x => by by_cases hx : x = r <;> simp [hx]
    up := fun x hpos hnot => by
      by_cases hx : x = r
      · exact False.elim (hnot (.inl hx))
      · simp [hx] at hpos
  }
  let mkT : ∀ g : V, d hG r g = 1 → Strategy G r := fun g hg => {
    hub := g
    near := .inr (adj_of_dist_one hG hg)
    w := fun v =>
      if v = g then (if hasChild1 g then 2 else 1)
      else if d hG r v = 2 ∧ par2 v = g then (if hasChild2 v then 2 else 1)
      else if d hG r v = 3 ∧ gate3 v = g then 1
      else 0
    cap := fun x => by
      by_cases hxg : x = g
      · subst hxg; simp
      · by_cases h2 : d hG r x = 2 ∧ par2 x = g
        · by_cases hc2 : hasChild2 x
          · obtain ⟨_, z, hz3, hzp⟩ := hc2
            have hc1 : hasChild1 g := ⟨hg, z, hz3, by dsimp only [gate3]; rw [hzp, h2.2]⟩
            simp [hxg, h2, hc1]; split <;> omega
          · simp [hxg, h2, hc2]; split <;> omega
        · by_cases h3 : d hG r x = 3 ∧ gate3 x = g
          · simp [hxg, h3]; split <;> omega
          · simp [hxg, h2, h3]
    up := fun x hpos hnot => by
      have hxg : x ≠ g := fun eq => hnot (.inl eq)
      have hnot2 : ¬ (d hG r x = 2 ∧ par2 x = g) := by
        rintro ⟨hx2, hpx⟩
        exact hnot (.inr (hpx ▸ (hpar2 x hx2).1))
      simp only [hxg, hnot2, ↓reduceIte] at hpos
      by_cases h3 : d hG r x = 3 ∧ gate3 x = g
      · let y := par3 x
        have hy_adj : G.adj x y := (hpar3 x h3.1).1
        have hy_d2 : d hG r y = 2 := (hpar3 x h3.1).2
        have hy_p2 : par2 y = g := h3.2
        have hy_ne : y ≠ g := by intro eq; rw [eq, hg] at hy_d2; omega
        have hy_c2 : hasChild2 y := ⟨hy_d2, x, h3.1, rfl⟩
        refine ⟨y, hy_adj, ?_⟩
        simp [hxg, h3, hy_ne, hy_d2, hy_p2, hy_c2]
      · simp [h3] at hpos
  }
  let L : List (Strategy G r) := Tr :: mkGateList hG r mkT G.verts
  have hcomb : ∀ v : V, combined L v =
      if v = r then 1
      else if d hG r v = 1 then (if hasChild1 v then 2 else 1)
      else if d hG r v = 2 then (if hasChild2 v then 2 else 1)
      else 1 := by
    intro v
    unfold combined
    simp only [L, total_cons, total_mkGateList]
    have hdv := ecc v
    by_cases hvr : v = r
    · have hTr : Tr.w v = 1 := by simp [Tr, hvr]
      have hd0 : d hG r v = 0 := by rw [hvr]; exact dist_self hG r
      have hrest : total G.verts (fun g => if hg : d hG r g = 1 then (mkT g hg).w v else 0) = 0 := by
        apply total_zero_of_all_zero; intro g _
        by_cases hg : d hG r g = 1
        · have hvne : v ≠ g := by intro eq; rw [eq] at hd0; omega
          simp [hg, mkT, hvne, hd0]
        · simp [hg]
      rw [hTr, hrest]; simp [hvr]
    · have hTr : Tr.w v = 0 := by simp [Tr, hvr]
      rw [hTr, Nat.zero_add]
      have hdv_pos : 1 ≤ d hG r v := by
        apply Nat.pos_of_ne_zero; intro hz
        exact hvr ((dist_eq_zero_iff hG r v).mp hz).symm
      by_cases hd1 : d hG r v = 1
      · rw [total_single_mem G.nodup (G.complete v)]
        · simp [hvr, hd1, mkT]
        · intro g _ hgv
          by_cases hg : d hG r g = 1
          · simp [hg, mkT, Ne.symm hgv, hd1]
          · simp [hg]
      · by_cases hd2 : d hG r v = 2
        · let g0 := par2 v
          have hg0 : d hG r g0 = 1 := (hpar2 v hd2).2
          rw [total_single_mem G.nodup (G.complete g0)]
          · have hvg0 : v ≠ g0 := by intro eq; rw [eq, hg0] at hd2; omega
            simp [hvr, hd2, hg0, mkT, hvg0, g0]
          · intro g _ hgg0
            by_cases hg : d hG r g = 1
            · have hvg : v ≠ g := by intro eq; rw [eq, hg] at hd2; omega
              have hpg : par2 v ≠ g := fun eq => hgg0 eq.symm
              simp [hg, mkT, hvg, hd2, hpg]
            · simp [hg]
        · have hd3 : d hG r v = 3 := by omega
          let g0 := gate3 v
          have hg0 : d hG r g0 = 1 := hgate3 v hd3
          rw [total_single_mem G.nodup (G.complete g0)]
          · have hvg0 : v ≠ g0 := by intro eq; rw [eq, hg0] at hd3; omega
            simp [hvr, hd3, hg0, mkT, hvg0, g0]
          · intro g _ hgg0
            by_cases hg : d hG r g = 1
            · have hvg : v ≠ g := by intro eq; rw [eq, hg] at hd3; omega
              have hgg : gate3 v ≠ g := fun eq => hgg0 eq.symm
              simp [hg, mkT, hvg, hd3, hgg]
            · simp [hg]
  have hcover : ∀ x, 1 ≤ combined L x := by
    intro x; rw [hcomb x]; split <;> try omega
    split <;> try (split <;> omega)
    split <;> try (split <;> omega)
    omega
  have hcred : 0 < total L credit := by
    simp only [L, total_cons, credit, Tr, ↓reduceIte]; omega
  let n1 := mass G (fun v => if d hG r v = 1 then 1 else 0)
  let n2 := mass G (fun v => if d hG r v = 2 then 1 else 0)
  let n3 := mass G (fun v => if d hG r v = 3 then 1 else 0)
  let a1 := mass G (fun v => if hasChild1 v then 1 else 0)
  let a2 := mass G (fun v => if hasChild2 v then 1 else 0)
  have hlayers : 1 + n1 + n2 + n3 = G.order := by
    have hsum : addBoard (addBoard (addBoard (single r 1)
        (fun v => if d hG r v = 1 then 1 else 0))
        (fun v => if d hG r v = 2 then 1 else 0))
        (fun v => if d hG r v = 3 then 1 else 0) = fun _ => 1 := by
      funext v; have hdv := ecc v
      by_cases hvr : v = r
      · subst hvr; simp [addBoard, single, dist_self hG]
      · have hpos : 1 ≤ d hG r v := by
          apply Nat.pos_of_ne_zero; intro hz
          exact hvr ((dist_eq_zero_iff hG r v).mp hz).symm
        by_cases h1 : d hG r v = 1
        · simp [addBoard, single, hvr, h1]
        · by_cases h2 : d hG r v = 2
          · simp [addBoard, single, hvr, h2]
          · have h3 : d hG r v = 3 := by omega
            simp [addBoard, single, hvr, h3]
    have hm := congrArg (mass G) hsum
    rw [mass_add, mass_add, mass_add, mass_single] at hm
    have hone : mass G (fun _ => 1) = G.order := by
      unfold mass Graph.order; rw [total_const, Nat.mul_one]
    change 1 + n1 + n2 + n3 = mass G (fun _ => 1) at hm
    omega
  have hM_eq : mass G (combined L) = G.order + a1 + a2 := by
    have hsum : combined L = addBoard (addBoard (fun _ => 1)
        (fun v => if hasChild1 v then 1 else 0))
        (fun v => if hasChild2 v then 1 else 0) := by
      funext v; rw [hcomb v]; dsimp only [addBoard]
      by_cases hvr : v = r
      · have hd0 : d hG r v = 0 := by rw [hvr]; exact dist_self hG r
        have hnc1 : ¬ hasChild1 v := fun h => by have := h.1; omega
        have hnc2 : ¬ hasChild2 v := fun h => by have := h.1; omega
        rw [hvr] at hnc1 hnc2
        simp [hvr, hnc1, hnc2]
      · by_cases hd1 : d hG r v = 1
        · have hnc2 : ¬ hasChild2 v := fun h => by have := h.1; omega
          by_cases hc1 : hasChild1 v <;> simp [hvr, hd1, hnc2, hc1]
        · by_cases hd2 : d hG r v = 2
          · have hnc1 : ¬ hasChild1 v := fun h => by have := h.1; omega
            by_cases hc2 : hasChild2 v <;> simp [hvr, hd2, hnc1, hc2]
          · have hnc1 : ¬ hasChild1 v := fun h => by have := h.1; omega
            have hnc2 : ¬ hasChild2 v := fun h => by have := h.1; omega
            simp [hvr, hd1, hd2, hnc1, hnc2]
    rw [hsum, mass_add, mass_add]
    have hone : mass G (fun _ => 1) = G.order := by
      unfold mass Graph.order; rw [total_const, Nat.mul_one]
    rw [hone]
  have hK_eq : hubTotal L = 1 + n1 + a1 := by
    unfold hubTotal
    simp only [L, total_cons, total_mkGateList, Tr, ↓reduceIte]
    have hsum : (fun g => if hg : d hG r g = 1 then (mkT g hg).w (mkT g hg).hub else 0) =
        addBoard (fun g => if d hG r g = 1 then 1 else 0)
          (fun g => if hasChild1 g then 1 else 0) := by
      funext g; dsimp only [addBoard]
      by_cases hg : d hG r g = 1
      · by_cases hc1 : hasChild1 g <;> simp [hg, mkT, hc1]
      · have hnc1 : ¬ hasChild1 g := fun h => hg h.1
        simp [hg, hnc1]
    change 1 + mass G (fun g => if hg : d hG r g = 1 then (mkT g hg).w (mkT g hg).hub else 0) = _
    rw [hsum, mass_add]
    change 1 + (n1 + a1) = 1 + n1 + a1; omega
  have hfilt_eq : ∀ (P : V → Prop) [DecidablePred P],
      (G.verts.filter (fun v => decide (P v))).length = mass G (fun v => if P v then 1 else 0) := by
    intro P _; unfold mass
    have aux : ∀ l : List V, (l.filter (fun v => decide (P v))).length =
        total l (fun v => if P v then 1 else 0) := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filter_cons, total_cons]; rw [← ih]
        by_cases ha : P a
        · rw [decide_eq_true ha]; simp [ha, Nat.add_comm]
        · rw [decide_eq_false ha]; simp [ha]
    exact aux G.verts
  have ha1_le_n1 : a1 ≤ n1 := by
    apply mass_mono G; intro v
    by_cases h1 : hasChild1 v
    · simp [h1, h1.1]
    · simp [h1]
  have ha2_le_n2 : a2 ≤ n2 := by
    apply mass_mono G; intro v
    by_cases h2 : hasChild2 v
    · simp [h2, h2.1]
    · simp [h2]
  have hnodup_inj : ∀ {L1 L2 : List V}, L1.Nodup → ∀ f : V → V,
      (∀ x ∈ L1, f x ∈ L2) → (∀ x ∈ L1, ∀ y ∈ L1, f x = f y → x = y) →
      L1.length ≤ L2.length := by
    intro L1 L2 hnd1 f hmap hinj
    have hmap_nd : (L1.map f).Nodup := by
      induction L1 with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd1
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd1.2 (fun x hx => hmap x (List.mem_cons_of_mem _ hx))
          (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
        intro hmem
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
        exact hnd1.1 ((hinj y (List.mem_cons_of_mem _ hy) a List.mem_cons_self hfy) ▸ hy)
    have hsub : ∀ z ∈ L1.map f, z ∈ L2 := by
      intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact hmap x hx
    have hlen : ∀ (A B : List V), A.Nodup → (∀ z ∈ A, z ∈ B) → A.length ≤ B.length := by
      intro A; induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a tl ih =>
        intro B hnd hmem
        rw [List.nodup_cons] at hnd
        have haB : a ∈ B := hmem a List.mem_cons_self
        let B' := B.erase a
        have htl_mem : ∀ z ∈ tl, z ∈ B' := by
          intro z hz
          have hza : z ≠ a := fun eq => hnd.1 (eq ▸ hz)
          exact List.mem_erase_of_ne hza |>.mpr (hmem z (List.mem_cons_of_mem _ hz))
        have hlt := ih B' hnd.2 htl_mem
        have hlenB : B'.length + 1 = B.length := by
          dsimp only [B']
          have := List.length_erase_of_mem haB
          have hpos : 0 < B.length := List.length_pos_of_mem haB
          omega
        simp only [List.length_cons]; omega
    have := hlen (L1.map f) L2 hmap_nd hsub
    simpa [List.length_map] using this
  have ha1_le_a2 : a1 ≤ a2 := by
    dsimp only [a1, a2]
    rw [← hfilt_eq hasChild1, ← hfilt_eq hasChild2]
    let f12 : V → V := fun g =>
      if h : hasChild1 g then par3 (Classical.choose h.2) else r
    apply hnodup_inj (G.nodup.filter _) f12
    · intro g hg
      have hgc : hasChild1 g := of_decide_eq_true (List.mem_filter.mp hg).2
      let x := Classical.choose hgc.2
      have hx : d hG r x = 3 ∧ gate3 x = g := Classical.choose_spec hgc.2
      have hf : f12 g = par3 x := by simp [f12, hgc, x]
      rw [hf, List.mem_filter]
      exact ⟨G.complete _, decide_eq_true ⟨(hpar3 x hx.1).2, x, hx.1, rfl⟩⟩
    · intro g1 hg1 g2 hg2 heq
      have h1 : hasChild1 g1 := of_decide_eq_true (List.mem_filter.mp hg1).2
      have h2 : hasChild1 g2 := of_decide_eq_true (List.mem_filter.mp hg2).2
      have hf1 : f12 g1 = par3 (Classical.choose h1.2) := by simp [f12, h1]
      have hf2 : f12 g2 = par3 (Classical.choose h2.2) := by simp [f12, h2]
      have hp1 : par2 (f12 g1) = g1 := by rw [hf1]; exact (Classical.choose_spec h1.2).2
      have hp2 : par2 (f12 g2) = g2 := by rw [hf2]; exact (Classical.choose_spec h2.2).2
      rw [← hp1, ← hp2, heq]
  have ha2_le_n3 : a2 ≤ n3 := by
    dsimp only [a2, n3]
    rw [← hfilt_eq hasChild2, ← hfilt_eq (fun v => d hG r v = 3)]
    let f23 : V → V := fun y =>
      if h : hasChild2 y then Classical.choose h.2 else r
    apply hnodup_inj (G.nodup.filter _) f23
    · intro y hy
      have hyc : hasChild2 y := of_decide_eq_true (List.mem_filter.mp hy).2
      have hf : f23 y = Classical.choose hyc.2 := by simp [f23, hyc]
      rw [hf, List.mem_filter]
      exact ⟨G.complete _, decide_eq_true (Classical.choose_spec hyc.2).1⟩
    · intro y1 hy1 y2 hy2 heq
      have h1 : hasChild2 y1 := of_decide_eq_true (List.mem_filter.mp hy1).2
      have h2 : hasChild2 y2 := of_decide_eq_true (List.mem_filter.mp hy2).2
      have hf1 : f23 y1 = Classical.choose h1.2 := by simp [f23, h1]
      have hf2 : f23 y2 = Classical.choose h2.2 := by simp [f23, h2]
      have hp1 : par3 (f23 y1) = y1 := by rw [hf1]; exact (Classical.choose_spec h1.2).2
      have hp2 : par3 (f23 y2) = y2 := by rw [hf2]; exact (Classical.choose_spec h2.2).2
      rw [← hp1, ← hp2, heq]
  exact ⟨L, hcover, hcred, by omega, by omega, by omega⟩

/-- **Universal `< 5/3` Strong-Product Order Bound (`ecc_G(r) ≤ 3`, `2 ≤ |H|`):**
    `3 * π(G ⊠ H, (r, s)) ≤ (5 * |G| - 2) * π(H, s)`. -/
theorem ecc_three_strong_product_order_5_3 (hG : Connected G) (hH : Connected H)
    (ord : 2 ≤ H.order) {r : V} (ecc : ∀ v, d hG r v ≤ 3) (s : W) :
    3 * piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ (5 * G.order - 2) * piRooted H hH s 1 := by
  obtain ⟨L, hcov, hcred, h3M, _, _⟩ := ecc_three_weighted_cover hG r ecc
  have hKM : hubTotal L ≤ mass G (combined L) := hubTotal_le_mass G L
  have hHq : H.order ≤ piRooted H hH s 1 := piRooted_ge_order H hH s
  have hle : (mass G (combined L) - hubTotal L) * H.order + hubTotal L * piRooted H hH s 1 ≤
      mass G (combined L) * piRooted H hH s 1 := by
    have h1 : (mass G (combined L) - hubTotal L) * H.order ≤
        (mass G (combined L) - hubTotal L) * piRooted H hH s 1 := Nat.mul_le_mul_left _ hHq
    have h2 : (mass G (combined L) - hubTotal L) * piRooted H hH s 1 +
        hubTotal L * piRooted H hH s 1 = mass G (combined L) * piRooted H hH s 1 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hKM]
    omega
  have hpi := weighted_cover_price hG hH ord s L (u := 1)
    (B := mass G (combined L) * piRooted H hH s 1) hcov hcred (by simpa using hle)
  have hmul1 : 3 * piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      (3 * mass G (combined L)) * piRooted H hH s 1 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hpi
  have hmul2 : (3 * mass G (combined L)) * piRooted H hH s 1 ≤
      (5 * G.order - 2) * piRooted H hH s 1 := Nat.mul_le_mul_right _ h3M
  omega

/-- **Universal `< 5/3` Strong-Product Ratio Bound (ALL `ecc_G(r) ≤ 3`, ALL connected `H`):**
    No 2-connectivity, no double-gate, no diameter or order restriction on `H`!
    `3 * π(G ⊠ H, (r, s)) < 5 * π(G, r) * π(H, s)`. -/
theorem ecc_three_strong_product_5_3 (hG : Connected G) (hH : Connected H)
    {r : V} (ecc : ∀ v, d hG r v ≤ 3) (s : W) :
    3 * piRooted (Strong G H) (sc hG hH) (r, s) 1 <
      5 * (piRooted G hG r 1 * piRooted H hH s 1) := by
  have hg1 : 1 ≤ G.order := List.length_pos_of_mem (G.complete r)
  have hh1 : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
  have hp_ord : G.order ≤ piRooted G hG r 1 := piRooted_ge_order G hG r
  have hq_ord : H.order ≤ piRooted H hH s 1 := piRooted_ge_order H hH s
  by_cases hord : 2 ≤ H.order
  · have h1 := ecc_three_strong_product_order_5_3 hG hH hord ecc s
    have h2 : 5 * G.order - 2 < 5 * piRooted G hG r 1 := by omega
    have h3 : (5 * G.order - 2) * piRooted H hH s 1 <
        (5 * piRooted G hG r 1) * piRooted H hH s 1 :=
      Nat.mul_lt_mul_of_pos_right h2 (by omega)
    rw [Nat.mul_assoc] at h3
    omega
  · have htr := GateRow.trivial hG hH (by omega) r s
    have h1 : piRooted G hG r 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- **EXACT Graham Strong-Product Bound for ALL `ecc_G(r) ≤ 3` Graphs vs. High-Ratio `H` (`3 |H| ≤ π(H, s)`):**
    Uses the rescued weighted term `(M - K) |H| + K π(H, s)`!
    For EVERY connected `G` with `ecc_G(r) ≤ 3` and EVERY connected `H` (`2 ≤ |H|`) with
    `3 * |H| ≤ π(H, s)`:
    `π(G ⊠ H, (r, s)) ≤ |G| * π(H, s) ≤ π(G, r) * π(H, s)`. -/
theorem ecc_three_strong_product_high_ratio (hG : Connected G) (hH : Connected H)
    (ord : 2 ≤ H.order) {r : V} (ecc : ∀ v, d hG r v ≤ 3) {s : W}
    (hhigh : 3 * H.order ≤ piRooted H hH s 1) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ G.order * piRooted H hH s 1 := by
  obtain ⟨L, hcov, hcred, _, hK_le, hMK⟩ := ecc_three_weighted_cover hG r ecc
  apply weighted_cover_price hG hH ord s L (u := 1) (B := G.order * piRooted H hH s 1) hcov hcred
  rw [Nat.one_mul]
  have h1 : (mass G (combined L) - hubTotal L) * H.order ≤
      (3 * (G.order - hubTotal L)) * H.order := Nat.mul_le_mul_right H.order hMK
  have h2 : (3 * (G.order - hubTotal L)) * H.order =
      (G.order - hubTotal L) * (3 * H.order) := by
    rw [Nat.mul_comm 3 (G.order - hubTotal L), Nat.mul_assoc]
  have h3 : (G.order - hubTotal L) * (3 * H.order) ≤
      (G.order - hubTotal L) * piRooted H hH s 1 := Nat.mul_le_mul_left _ hhigh
  have h4 : (G.order - hubTotal L) * piRooted H hH s 1 + hubTotal L * piRooted H hH s 1 =
      G.order * piRooted H hH s 1 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hK_le]
  omega

/-- **Global `< 5/3` Strong-Product Ratio Bound for ALL Diameter-3 Graphs `G` and ALL Connected `H`:** -/
theorem diam_three_strong_product_global_5_3 (hG : Connected G) (hH : Connected H)
    (hdiam : ∀ u v, d hG u v ≤ 3) :
    3 * piK (Strong G H) (sc hG hH) 1 ≤ 5 * (piK G hG 1 * piK H hH 1) := by
  by_cases hz : piK (Strong G H) (sc hG hH) 1 = 0
  · rw [hz]; omega
  obtain ⟨⟨r, s⟩, C, hC, hfail⟩ := (piK_spec (Strong G H) (sc hG hH) 1).2 (by omega)
  have hlt := piRooted_gt_of_fail (Strong G H) (sc hG hH) (r, s) 1 hfail
  have hbd := ecc_three_strong_product_5_3 hG hH (hdiam r) s
  have hmul : piRooted G hG r 1 * piRooted H hH s 1 ≤ piK G hG 1 * piK H hH 1 :=
    Nat.mul_le_mul (piRooted_le_piK G hG r 1) (piRooted_le_piK H hH s 1)
  omega

/-- **Global EXACT Graham Strong-Product Bound for ALL Diameter-3 Graphs `G` vs. ANY `H` with `3 |H| ≤ π(H)`:** -/
theorem diam_three_strong_product_global_high_ratio (hG : Connected G) (hH : Connected H)
    (hdiam : ∀ u v, d hG u v ≤ 3) (hhigh : 3 * H.order ≤ piK H hH 1) :
    piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 := by
  apply piK_le_of_upper
  rintro ⟨r, s⟩ C hC
  apply (piRooted_spec (Strong G H) (sc hG hH) (r, s) 1).1
  apply Nat.le_trans _ hC
  by_cases hord : 2 ≤ H.order
  · obtain ⟨L, hcov, hcred, _, hK_le, hMK⟩ := ecc_three_weighted_cover hG r (hdiam r)
    have hpi := weighted_cover_price hG hH hord s L (u := 1)
      (B := G.order * piK H hH 1) hcov hcred (by
        rw [Nat.one_mul]
        have h1 : (mass G (combined L) - hubTotal L) * H.order ≤
            (G.order - hubTotal L) * piK H hH 1 := by
          have ha : (mass G (combined L) - hubTotal L) * H.order ≤
              (3 * (G.order - hubTotal L)) * H.order := Nat.mul_le_mul_right H.order hMK
          have hb : (3 * (G.order - hubTotal L)) * H.order =
              (G.order - hubTotal L) * (3 * H.order) := by
            rw [Nat.mul_comm 3 (G.order - hubTotal L), Nat.mul_assoc]
          have hc : (G.order - hubTotal L) * (3 * H.order) ≤
              (G.order - hubTotal L) * piK H hH 1 := Nat.mul_le_mul_left _ hhigh
          omega
        have h2 : hubTotal L * piRooted H hH s 1 ≤ hubTotal L * piK H hH 1 :=
          Nat.mul_le_mul_left _ (piRooted_le_piK H hH s 1)
        have h3 : (G.order - hubTotal L) * piK H hH 1 + hubTotal L * piK H hH 1 =
            G.order * piK H hH 1 := by rw [← Nat.add_mul, Nat.sub_add_cancel hK_le]
        omega)
    have hord_le : G.order ≤ piK G hG 1 :=
      Nat.le_trans (piRooted_ge_order G hG r) (piRooted_le_piK G hG r 1)
    exact Nat.le_trans hpi (Nat.mul_le_mul_right _ hord_le)
  · have htr := GateRow.trivial hG hH (by omega) r s
    have hq1 : 1 ≤ piK H hH 1 := Nat.le_trans (List.length_pos_of_mem (H.complete s))
      (Nat.le_trans (piRooted_ge_order H hH s) (piRooted_le_piK H hH s 1))
    exact Nat.le_trans htr (Nat.le_trans (piRooted_le_piK G hG r 1)
      (Nat.le_mul_of_pos_right _ hq1))

/-! ### Part 3: Universal Double-Gate `ecc_G(r) ≤ 3` Exact Certificate Theorem -/

/-- **Double-Gate `ecc_G(r) ≤ 3` Exact Certificate (`Certificate G r |G|`):**
    If `ecc_G(r) ≤ 3` and there is a gate assignment `par` on `L_2(r)` such that every
    `x ∈ L_3(r)` has two `L_2(r)`-neighbors with distinct `par` values (e.g., `Q_3`, `C_6`,
    `L13`, `G8`, `K(7, 3)`), then `GateRow.Certificate G r G.order` holds (`u = 2`,
    `combined(v) = 2` everywhere, `credit = 2`). -/
theorem double_gate_ecc_three_cert (hG : Connected G) (r : V)
    (ecc : ∀ v, d hG r v ≤ 3) (par : V → V)
    (hpar : ∀ y, d hG r y = 2 → G.adj y (par y) ∧ d hG r (par y) = 1)
    (hdbl : ∀ x, d hG r x = 3 →
      ∃ y1 y2, G.adj x y1 ∧ d hG r y1 = 2 ∧ G.adj x y2 ∧ d hG r y2 = 2 ∧ par y1 ≠ par y2) :
    Certificate G r G.order := by
  classical
  let y1 : V → V := fun x =>
    if hx : d hG r x = 3 then Classical.choose (hdbl x hx) else r
  let y2 : V → V := fun x =>
    if hx : d hG r x = 3 then Classical.choose (Classical.choose_spec (hdbl x hx)) else r
  have hy12 : ∀ x, d hG r x = 3 →
      G.adj x (y1 x) ∧ d hG r (y1 x) = 2 ∧ G.adj x (y2 x) ∧ d hG r (y2 x) = 2 ∧
      par (y1 x) ≠ par (y2 x) := by
    intro x hx
    simp only [y1, y2, hx, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hdbl x hx))
  let g1 : V → V := fun x => par (y1 x)
  let g2 : V → V := fun x => par (y2 x)
  let Tr : Strategy G r := {
    hub := r
    near := .inl rfl
    w := fun v => if v = r then 2 else 0
    cap := fun x => by by_cases hx : x = r <;> simp [hx]
    up := fun x hpos hnot => by
      by_cases hx : x = r
      · exact False.elim (hnot (.inl hx))
      · simp [hx] at hpos
  }
  let mkT : ∀ g : V, d hG r g = 1 → Strategy G r := fun g hg => {
    hub := g
    near := .inr (adj_of_dist_one hG hg)
    w := fun v =>
      if v = g then 2
      else if d hG r v = 2 ∧ par v = g then 2
      else if d hG r v = 3 ∧ (g1 v = g ∨ g2 v = g) then 1
      else 0
    cap := fun x => by
      by_cases hxg : x = g
      · subst hxg; simp
      · simp only [hxg, ↓reduceIte]
        by_cases h2 : d hG r x = 2 ∧ par x = g
        · simp [h2]
        · by_cases h3 : d hG r x = 3 ∧ (g1 x = g ∨ g2 x = g)
          · simp [h3]
          · simp [h2, h3]
    up := fun x hpos hnot => by
      have hxg : x ≠ g := fun eq => hnot (.inl eq)
      have hnot2 : ¬ (d hG r x = 2 ∧ par x = g) := by
        rintro ⟨hx2, hpx⟩
        exact hnot (.inr (hpx ▸ (hpar x hx2).1))
      simp only [hxg, hnot2, ↓reduceIte] at hpos
      by_cases h3 : d hG r x = 3 ∧ (g1 x = g ∨ g2 x = g)
      · obtain ⟨hx3, hgs⟩ := h3
        obtain ⟨e1, d1, e2, d2, _⟩ := hy12 x hx3
        rcases hgs with hg1 | hg2
        · have hyne : y1 x ≠ g := by intro eq; rw [eq, hg] at d1; omega
          have hp1 : par (y1 x) = g := hg1
          refine ⟨y1 x, e1, ?_⟩
          simp [hxg, hx3, hg1, hyne, d1, hp1]
        · have hyne : y2 x ≠ g := by intro eq; rw [eq, hg] at d2; omega
          have hp2 : par (y2 x) = g := hg2
          refine ⟨y2 x, e2, ?_⟩
          simp [hxg, hx3, hg2, hyne, d2, hp2]
      · simp [h3] at hpos
  }
  let L : List (Strategy G r) := Tr :: mkGateList hG r mkT G.verts
  have hcomb : ∀ v : V, combined L v = 2 := by
    intro v
    unfold combined
    simp only [L, total_cons, total_mkGateList]
    have hdv := ecc v
    by_cases hvr : v = r
    · have hTr : Tr.w v = 2 := by simp [Tr, hvr]
      have hd0 : d hG r v = 0 := by rw [hvr]; exact dist_self hG r
      have hrest : total G.verts (fun g => if hg : d hG r g = 1 then (mkT g hg).w v else 0) = 0 := by
        apply total_zero_of_all_zero; intro g _
        by_cases hg : d hG r g = 1
        · have hvne : v ≠ g := by intro eq; rw [eq] at hd0; omega
          simp [hg, mkT, hvne, hd0]
        · simp [hg]
      omega
    · have hTr : Tr.w v = 0 := by simp [Tr, hvr]
      rw [hTr, Nat.zero_add]
      have hdv_pos : 1 ≤ d hG r v := by
        apply Nat.pos_of_ne_zero; intro hz
        exact hvr ((dist_eq_zero_iff hG r v).mp hz).symm
      by_cases hd1 : d hG r v = 1
      · rw [total_single_mem G.nodup (G.complete v)]
        · simp [hd1, mkT]
        · intro g _ hgv
          by_cases hg : d hG r g = 1
          · simp [hg, mkT, Ne.symm hgv, hd1]
          · simp [hg]
      · by_cases hd2 : d hG r v = 2
        · let g0 := par v
          have hg0 : d hG r g0 = 1 := (hpar v hd2).2
          rw [total_single_mem G.nodup (G.complete g0)]
          · have hvg0 : v ≠ g0 := by intro eq; rw [eq, hg0] at hd2; omega
            simp [hd2, hg0, mkT, hvg0, g0]
          · intro g _ hgg0
            by_cases hg : d hG r g = 1
            · have hvg : v ≠ g := by intro eq; rw [eq, hg] at hd2; omega
              have hpg : par v ≠ g := fun eq => hgg0 eq.symm
              simp [hg, mkT, hvg, hd2, hpg]
            · simp [hg]
        · have hd3 : d hG r v = 3 := by omega
          obtain ⟨_, d1, _, d2, hne⟩ := hy12 v hd3
          have hg1 : d hG r (g1 v) = 1 := (hpar (y1 v) d1).2
          have hg2 : d hG r (g2 v) = 1 := (hpar (y2 v) d2).2
          have hne' : g1 v ≠ g2 v := hne
          rw [total_pair_mem G.nodup hne' (G.complete (g1 v)) (G.complete (g2 v))]
          · have hv1 : v ≠ g1 v := by intro eq; rw [eq, hg1] at hd3; omega
            have hv2 : v ≠ g2 v := by intro eq; rw [eq, hg2] at hd3; omega
            simp [hd3, hg1, hg2, mkT, hv1, hv2]
          · intro g _ hne1 hne2
            by_cases hg : d hG r g = 1
            · have hvg : v ≠ g := by intro eq; rw [eq, hg] at hd3; omega
              have h1 : g1 v ≠ g := Ne.symm hne1
              have h2 : g2 v ≠ g := Ne.symm hne2
              simp [hg, mkT, hvg, hd3, h1, h2]
            · simp [hg]
  refine ⟨L, 2, fun x => by rw [hcomb x]; exact Nat.le_refl _, ?_, ?_⟩
  · have hmass : mass G (combined L) = G.order * 2 := by
      unfold mass Graph.order
      have hcon : total G.verts (combined L) = total G.verts (fun _ => 2) :=
        total_congr (fun x _ => hcomb x)
      rw [hcon, total_const]
    rw [hmass, Nat.mul_comm]; exact Nat.le_refl _
  · simp only [L, total_cons, credit, Tr, ↓reduceIte]; omega

/-- **EXACT Graham Strong-Product Bound for Double-Gate `ecc_G(r) ≤ 3` Graphs vs. EVERY Connected `H`:** -/
theorem double_gate_ecc_three_strong_product (hG : Connected G) (hH : Connected H)
    {r : V} (ecc : ∀ v, d hG r v ≤ 3) (par : V → V)
    (hpar : ∀ y, d hG r y = 2 → G.adj y (par y) ∧ d hG r (par y) = 1)
    (hdbl : ∀ x, d hG r x = 3 →
      ∃ y1 y2, G.adj x y1 ∧ d hG r y1 = 2 ∧ G.adj x y2 ∧ d hG r y2 = 2 ∧ par y1 ≠ par y2)
    (s : W) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 := by
  by_cases hord : 2 ≤ H.order
  · have hcert := double_gate_ecc_three_cert hG r ecc par hpar hdbl
    exact Nat.le_trans (strategy_price hG hH hord hcert s)
      (Nat.mul_le_mul_right _ (piRooted_ge_order G hG r))
  · exact Nat.le_trans (GateRow.trivial hG hH (by omega) r s)
      (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (List.length_pos_of_mem (H.complete s))
        (piRooted_ge_order H hH s)))

/-- **Global EXACT Graham Strong-Product Bound when every root of `G` satisfies Double-Gate `ecc ≤ 3`:** -/
theorem double_gate_diam_three_global (hG : Connected G) (hH : Connected H)
    (hall : ∀ r : V, (∀ v, d hG r v ≤ 3) ∧
      ∃ par : V → V,
        (∀ y, d hG r y = 2 → G.adj y (par y) ∧ d hG r (par y) = 1) ∧
        (∀ x, d hG r x = 3 →
          ∃ y1 y2, G.adj x y1 ∧ d hG r y1 = 2 ∧ G.adj x y2 ∧ d hG r y2 = 2 ∧ par y1 ≠ par y2)) :
    piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 := by
  apply strategy_product hG hH
  intro r
  obtain ⟨ecc, par, hpar, hdbl⟩ := hall r
  obtain ⟨L, u, hcov, hmass, hcred⟩ := double_gate_ecc_three_cert hG r ecc par hpar hdbl
  have hord : G.order ≤ piK G hG 1 :=
    Nat.le_trans (piRooted_ge_order G hG r) (piRooted_le_piK G hG r 1)
  exact ⟨L, u, hcov, Nat.le_trans hmass (Nat.mul_le_mul_left u hord), hcred⟩


end Prepub.GateSharp
