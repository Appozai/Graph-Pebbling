import ProductRatioSharp
import TargetSphere

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Demand Prepub.Product

namespace Prepub.Barrier

set_option maxHeartbeats 2500000

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}

/-! ### Part 1: Universal Metric Ball-Volume Tariff Barrier -/

omit [DecidableEq V] in
theorem walkLen_symm {G : Graph V} : ∀ {k : Nat} {x y : V}, WalkLen G x y k → WalkLen G y x k
  | _, _, _, .refl x => .refl x
  | _, _, _, .step e w => walkLen_trans (walkLen_symm w) (.step (G.symm e) (.refl _))

omit [DecidableEq V] in
theorem dist_symm (h : Connected G) (x y : V) : d h x y = d h y x := by
  apply Nat.le_antisymm
  · exact (metric h x y).2 _ (walkLen_symm (metric h y x).1)
  · exact (metric h y x).2 _ (walkLen_symm (metric h x y).1)

omit [DecidableEq V] in
theorem dist_self (h : Connected G) (x : V) : d h x x = 0 :=
  dist_eq h ⟨.refl x, fun _ _ => Nat.zero_le _⟩

omit [DecidableEq V] in
theorem dist_eq_zero_iff (h : Connected G) (x y : V) : d h x y = 0 ↔ x = y := by
  constructor
  · intro hz
    have hw := (metric h x y).1
    rw [hz] at hw
    cases hw; rfl
  · rintro rfl; exact dist_self h x

/-- Number of vertices in the closed metric ball `B_k(u) = {v : d(u, v) ≤ k}`. -/
noncomputable def ballSize (h : Connected G) (u : V) (k : Nat) : Nat := by
  classical
  exact mass G (fun v => if d h u v ≤ k then 1 else 0)

/-- Number of non-root vertices strictly outside `B_k(u)`. -/
noncomputable def outerSize (h : Connected G) (r u : V) (k : Nat) : Nat := by
  classical
  exact mass G (fun v => if v ≠ r ∧ k < d h u v then 1 else 0)

/-- Number of non-root vertices at exact distance `m` from `r`. -/
noncomputable def sphereSize (h : Connected G) (r : V) (m : Nat) : Nat := by
  classical
  exact mass G (fun v => if v ≠ r ∧ d h r v = m then 1 else 0)

theorem ballSize_add_outerSize (h : Connected G) (r u : V) {k : Nat} (hk : k < d h u r) :
    ballSize h u k + outerSize h r u k + 1 = G.order := by
  classical
  have hsum : addBoard (addBoard (fun v => if d h u v ≤ k then 1 else 0)
      (fun v => if v ≠ r ∧ k < d h u v then 1 else 0)) (single r 1) = fun _ => 1 := by
    funext v
    by_cases hvr : v = r
    · subst hvr
      have hnot : ¬ d h u v ≤ k := by omega
      simp [addBoard, single, hnot]
    · by_cases hle : d h u v ≤ k
      · have hnot : ¬ k < d h u v := by omega
        simp [addBoard, single, hvr, hle, hnot]
      · have hgt : k < d h u v := by omega
        simp [addBoard, single, hvr, hle, hgt]
  have hm := congrArg (mass G) hsum
  rw [mass_add, mass_add, mass_single] at hm
  have hone : mass G (fun _ => 1) = G.order := by
    unfold mass Graph.order; rw [total_const, Nat.mul_one]
  change ballSize h u k + outerSize h r u k + 1 = mass G (fun _ => 1) at hm
  omega

/-- **Universal Ball-Volume Tariff Theorem (all finite connected `G`, all `r, u`, all `k < d(u, r)`, all `t ≥ 1`):**
    Placing `t * 2^(k + 1) - 1` pebbles at `u` and `1` pebble on every vertex `v ≠ r` outside
    the closed ball `B_k(u)` cannot deliver `t` pebbles to `r`.
    Strictly generalizes `TargetSphere.far_stack` to arbitrary source `u` and arbitrary radius `k < d(u, r)`. -/
theorem ball_volume_tariff (h : Connected G) (r u : V) {k t : Nat}
    (hk : k < d h u r) (ht : 0 < t) :
    t * 2^(k + 1) + outerSize h r u k ≤ piRooted G h r t := by
  classical
  let f : V → Nat → Nat := fun v j =>
    if v = r then j * 2^(k + 1)
    else if d h u v ≤ k then j * 2^(d h u v)
    else (j - 1) * 2^(k + 1)
  let c : V → Nat := fun v =>
    if v = r then 2 * 2^(k + 1)
    else if d h u v ≤ k then 2 * 2^(d h u v)
    else 2^(k + 1)
  have hpow_le : ∀ {a b : Nat}, a ≤ b → 2^a ≤ 2^b :=
    fun hab => Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hab
  have hpay : ∀ x j, f x j + c x ≤ f x (j + 2) := by
    intro x j
    dsimp only [f, c]
    by_cases hxr : x = r
    · simp only [hxr, ↓reduceIte, Nat.add_mul]; omega
    · by_cases hxk : d h u x ≤ k
      · simp only [hxr, hxk, ↓reduceIte, Nat.add_mul]; omega
      · simp only [hxr, hxk, ↓reduceIte]
        cases j with
        | zero => simp
        | succ j' =>
          have h1 : (j' + 1 - 1) * 2^(k + 1) + 2^(k + 1) = (j' + 1) * 2^(k + 1) := by
            simp only [Nat.add_sub_cancel, Nat.succ_mul]
          have h2 : (j' + 1) * 2^(k + 1) ≤ (j' + 2) * 2^(k + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have h3 : (j' + 1 + 2 - 1) = j' + 2 := by omega
          rw [h3]; omega
  have hedge : ∀ x y, G.adj x y → ∀ j, f y (j + 1) ≤ f y j + c x := by
    intro x y e j
    have hstep_xy : d h u y ≤ d h u x + 1 := dist_step h u e
    have hstep_yx : d h u x ≤ d h u y + 1 := dist_step h u (G.symm e)
    have hfy_diff : f y (j + 1) ≤ f y j + 2^(k + 1) := by
      dsimp only [f]
      by_cases hyr : y = r
      · simp only [hyr, ↓reduceIte, Nat.add_mul, Nat.one_mul]; omega
      · by_cases hyk : d h u y ≤ k
        · simp only [hyr, hyk, ↓reduceIte, Nat.add_mul, Nat.one_mul]
          have := hpow_le (show d h u y ≤ k + 1 by omega)
          omega
        · simp only [hyr, hyk, ↓reduceIte]
          cases j with
          | zero => simp
          | succ j' =>
            have h1 : j' + 1 + 1 - 1 = j' + 1 := by omega
            have h2 : j' + 1 - 1 = j' := by omega
            rw [h1, h2, Nat.succ_mul]
            exact Nat.le_refl _
    by_cases hxr : x = r
    · have hcx : c x = 2 * 2^(k + 1) := by simp [c, hxr]
      rw [hcx]; omega
    · by_cases hxk : d h u x ≤ k
      · have hcx : c x = 2 * 2^(d h u x) := by simp [c, hxr, hxk]
        rw [hcx]
        by_cases hyr : y = r
        · have hdxk : d h u x = k := by subst hyr; omega
          have h2k : 2 * 2^k = 2^(k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hdxk, h2k]; exact hfy_diff
        · by_cases hyk : d h u y ≤ k
          · have h2 : 2^(d h u y) ≤ 2 * 2^(d h u x) := by
              have := hpow_le hstep_xy
              rwa [Nat.pow_succ, Nat.mul_comm] at this
            dsimp only [f]
            simp only [hyr, hyk, ↓reduceIte, Nat.add_mul, Nat.one_mul]
            omega
          · have hdxk : d h u x = k := by omega
            have h2k : 2 * 2^k = 2^(k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [hdxk, h2k]; exact hfy_diff
      · have hcx : c x = 2^(k + 1) := by simp [c, hxr, hxk]
        rw [hcx]; exact hfy_diff
  let m := t * 2^(k + 1) - 1
  let A : Board V := fun v => if v ≠ r ∧ k < d h u v then 1 else 0
  let B : Board V := addBoard (single u m) A
  have hur : u ≠ r := by
    intro eq; subst eq; rw [dist_self h] at hk; omega
  have hstart : (fun v => f v (B v)) = single u m := by
    funext v
    by_cases hvu : v = u
    · subst hvu
      have hdu : d h v v = 0 := dist_self h v
      simp [B, A, f, addBoard, single, hur, hdu]
    · by_cases hvr : v = r
      · subst hvr; simp [B, A, f, addBoard, single, hvu]
      · by_cases hvk : d h u v ≤ k
        · have hlt : ¬ k < d h u v := by omega
          simp [B, A, f, addBoard, single, hvu, hvr, hvk, hlt]
        · have hA1 : v ≠ r ∧ k < d h u v := ⟨hvr, by omega⟩
          simp [B, A, f, addBoard, single, hvu, hvr, hvk, hA1]
  have hloss : ¬ Delivers G B r t := by
    rintro ⟨E, hr, hEr⟩
    have htar := tariff G f c hedge hpay hr
    rw [hstart, show total G.verts (single u m) = m from mass_single G u m] at htar
    have hle := Nat.le_trans (le_total_of_mem (f := fun v => f v (E v)) (G.complete r)) htar
    simp only [f, ↓reduceIte] at hle
    have hmul : t * 2^(k + 1) ≤ E r * 2^(k + 1) := Nat.mul_le_mul_right _ hEr
    have hpos : 0 < t * 2^(k + 1) := Nat.mul_pos ht Nat.one_le_two_pow
    dsimp only [m] at hle; omega
  have hgt := piRooted_gt_of_fail G h r t hloss
  dsimp only [B] at hgt
  rw [mass_add, mass_single] at hgt
  have hpos : 0 < t * 2^(k + 1) := Nat.mul_pos ht Nat.one_le_two_pow
  change m + outerSize h r u k < piRooted G h r t at hgt
  dsimp only [m] at hgt; omega

/-- **Ball-Volume vs. Excess Lower Bound:**
    `t * 2^(k + 1) + |G| ≤ π_t(G, r) + |B_k(u)| + 1` for every `k < d(u, r)` and `t ≥ 1`. -/
theorem ball_volume_lower (h : Connected G) (r u : V) {k t : Nat}
    (hk : k < d h u r) (ht : 0 < t) :
    t * 2^(k + 1) + G.order ≤ piRooted G h r t + ballSize h u k + 1 := by
  have h1 := ball_volume_tariff h r u hk ht
  have h2 := ballSize_add_outerSize h r u hk
  omega

/-- **Universal Class-0 Exponential Ball Growth:**
    On any graph rooted at a Class-0 vertex (`π(G, r) = |G|`), every closed ball `B_k(u)`
    with `k < d(u, r)` has size at least `2^(k + 1) - 1`. -/
theorem class_zero_ball_growth (h : Connected G) (r u : V) {k : Nat}
    (hc0 : piRooted G h r 1 = G.order) (hk : k < d h u r) :
    2^(k + 1) - 1 ≤ ballSize h u k := by
  have h1 := ball_volume_lower h r u hk (t := 1) (by decide)
  rw [Nat.one_mul, hc0] at h1
  omega

/-- **Class-0 Non-Neighbor Minimum Degree 2:**
    On any graph with `π(G, r) = |G|`, every vertex `u` at distance `≥ 2` from `r`
    has `|B_1(u)| ≥ 3`, hence at least two distinct neighbors (no non-neighbor leaves). -/
theorem class_zero_nonneighbor_deg_two (h : Connected G) (r u : V)
    (hc0 : piRooted G h r 1 = G.order) (hfar : 2 ≤ d h u r) :
    3 ≤ ballSize h u 1 ∧ ∃ y1 y2 : V, y1 ≠ y2 ∧ G.adj u y1 ∧ G.adj u y2 := by
  classical
  have hb : 3 ≤ ballSize h u 1 := by
    have := class_zero_ball_growth h r u hc0 (k := 1) (by omega)
    simpa using this
  refine ⟨hb, ?_⟩
  -- Every `v ∈ B_1(u)` with `v ≠ u` is adjacent to `u`.
  have hadj_of_d1 : ∀ v, v ≠ u → d h u v ≤ 1 → G.adj u v := by
    intro v hvu hle
    have hpos : 0 < d h u v := by
      apply Nat.pos_of_ne_zero; intro hz
      exact hvu ((dist_eq_zero_iff h u v).mp hz).symm
    have hd1 : d h u v = 1 := by omega
    have hw := (metric h u v).1; rw [hd1] at hw
    cases hw with
    | step e hw' => cases hw'; exact e
  -- Count neighbors via `G.verts.filter`.
  let N := G.verts.filter (fun v => decide (v ≠ u ∧ d h u v ≤ 1))
  have hlen_aux : ∀ l : List V, (l.filter (fun v => decide (v ≠ u ∧ d h u v ≤ 1))).length =
      total l (fun v => if v ≠ u ∧ d h u v ≤ 1 then 1 else 0) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, total_cons]
      rw [← ih]
      by_cases ha : a ≠ u ∧ d h u a ≤ 1
      · rw [decide_eq_true ha]; simp [ha, Nat.add_comm]
      · rw [decide_eq_false ha]; simp [ha]
  have hsum : addBoard (fun v => if v ≠ u ∧ d h u v ≤ 1 then 1 else 0) (single u 1) =
      fun v => if d h u v ≤ 1 then 1 else 0 := by
    funext v
    by_cases hvu : v = u
    · subst hvu; simp [addBoard, single, dist_self h]
    · by_cases hle : d h u v ≤ 1 <;> simp [addBoard, single, hvu, hle]
  have hm := congrArg (mass G) hsum
  rw [mass_add, mass_single] at hm
  have hN_len : 2 ≤ N.length := by
    change mass G (fun v => if v ≠ u ∧ d h u v ≤ 1 then 1 else 0) + 1 = ballSize h u 1 at hm
    have heq : N.length = mass G (fun v => if v ≠ u ∧ d h u v ≤ 1 then 1 else 0) := hlen_aux G.verts
    omega
  have hnd : N.Nodup := G.nodup.filter _
  cases hN : N with
  | nil => rw [hN] at hN_len; simp at hN_len
  | cons y1 rest =>
    cases rest with
    | nil => rw [hN] at hN_len; simp at hN_len
    | cons y2 tl =>
      rw [hN, List.nodup_cons] at hnd
      have hne : y1 ≠ y2 := fun eq => hnd.1 (eq ▸ List.mem_cons_self)
      have hm1 : y1 ∈ N := by rw [hN]; exact List.mem_cons_self
      have hm2 : y2 ∈ N := by rw [hN]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hp1 : y1 ≠ u ∧ d h u y1 ≤ 1 := of_decide_eq_true (List.mem_filter.mp hm1).2
      have hp2 : y2 ≠ u ∧ d h u y2 ≤ 1 := of_decide_eq_true (List.mem_filter.mp hm2).2
      exact ⟨y1, y2, hne, hadj_of_d1 y1 hp1.1 hp1.2, hadj_of_d1 y2 hp2.1 hp2.2⟩

/-- **Class-0 Distance-3 Ball-2 Lower Bound:**
    If `π(G, r) = |G|` and `d(u, r) ≥ 3`, then `|B_2(u)| ≥ 7`. -/
theorem class_zero_dist_three_ball_two (h : Connected G) (r u : V)
    (hc0 : piRooted G h r 1 = G.order) (hfar : 3 ≤ d h u r) :
    7 ≤ ballSize h u 2 := by
  have := class_zero_ball_growth h r u hc0 (k := 2) (by omega)
  simpa using this

/-- **Universal Outer-Sphere Stacked Lower Bound (via `TargetSphere.far_stack`):**
    If `ecc(r) ≤ m`, `d(r, u) = m`, `1 ≤ m`, and `t ≥ 1`, then
    `t * 2^m + |{v ≠ r : d(r, v) = m}| - 1 ≤ π_t(G, r)`. -/
theorem outer_sphere_stacked_lower (h : Connected G) (r u : V) {m t : Nat}
    (hm : 1 ≤ m) (far : d h r u = m) (cap : ∀ v, d h r v ≤ m) (ht : 0 < t) :
    t * 2^m + sphereSize h r m - 1 ≤ piRooted G h r t := by
  classical
  have hur : u ≠ r := by
    intro eq; subst eq; rw [dist_self h] at far; omega
  let A : Board V := fun v => if d h r v = m ∧ v ≠ u ∧ v ≠ r then 1 else 0
  have hfs := far_stack h r u (m := m) far cap ht A
    (fun v => by dsimp only [A]; split <;> omega)
    (fun v hv => by dsimp only [A] at hv; split at hv <;> simp_all)
  have hsum : addBoard A (single u 1) = fun v => if v ≠ r ∧ d h r v = m then 1 else 0 := by
    funext v
    by_cases hvu : v = u
    · subst hvu; simp [A, addBoard, single, far, hur]
    · by_cases hvr : v = r
      · subst hvr; simp [A, addBoard, single, hvu]
      · by_cases hdm : d h r v = m <;> simp [A, addBoard, single, hvu, hvr, hdm]
  have hm_eq := congrArg (mass G) hsum
  rw [mass_add, mass_single] at hm_eq
  change mass G A + 1 = sphereSize h r m at hm_eq
  omega

/-- **Eccentricity-3 Level-3 Lower Bound:**
    If `ecc(r) ≤ 3`, `d(r, u) = 3`, and `t ≥ 1`, then `8 * t + |L_3(r)| - 1 ≤ π_t(G, r)`. -/
theorem ecc_three_level3_lower (h : Connected G) (r u : V) {t : Nat}
    (far : d h r u = 3) (cap : ∀ v, d h r v ≤ 3) (ht : 0 < t) :
    8 * t + sphereSize h r 3 - 1 ≤ piRooted G h r t := by
  have := outer_sphere_stacked_lower h r u (m := 3) (by decide) far cap ht
  rw [show (2 : Nat)^3 = 8 by decide, Nat.mul_comm t 8] at this
  exact this

/-! ### Part 2: Four-Quadrant Corner-Mass Forcing on `G □ H` -/

/-- Mass of `C` inside the rich-G × rich-H corner (`M_11`). -/
noncomputable def cornerMass (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    (C : Board (V × W)) : Nat := by
  classical
  exact mass (Cart G H) (fun p =>
    if piRooted H hH s 1 ≤ mass H (fibre (swapBoard C) p.1) ∧
       piRooted G hG r 1 ≤ mass G (fibre C p.2) then C p else 0)

/-- Mass of `C` inside the poor-G × poor-H quadrant (`M_00`). -/
noncomputable def poorQuadrantMass (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    (C : Board (V × W)) : Nat := by
  classical
  exact mass (Cart G H) (fun p =>
    if ¬ (piRooted H hH s 1 ≤ mass H (fibre (swapBoard C) p.1)) ∧
       ¬ (piRooted G hG r 1 ≤ mass G (fibre C p.2)) then C p else 0)

/-- Clean gap form of `cartesian_corner_concentration`:
    on any losing board `C` at `(r, s)` (`2 ≤ |G|, |H|`), every rich fibre costs at least
    `|G| - 1` (resp. `|H| - 1`) against `4 (2 p q - |C|)`. -/
theorem cartesian_rich_count_gap (hG : Connected G) (hH : Connected H)
    (hg2 : 2 ≤ G.order) (hh2 : 2 ≤ H.order) {r : V} {s : W} {C : Board (V × W)}
    (fail : ¬ Solves (Cart G H) C (r, s)) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * mass (Cart G H) C + richFibres hG H r C * (G.order - 1) + 4 * p + 3 * H.order ≤
      8 * (p * q) ∧
    4 * mass (Cart G H) C + richFibres hH G s (swapBoard C) * (H.order - 1) + 4 * q + 3 * G.order ≤
      8 * (p * q) := by
  dsimp only
  let p := piRooted G hG r 1
  let q := piRooted H hH s 1
  have hp_ord : G.order ≤ p := piRooted_ge_order G hG r
  have hq_ord : H.order ≤ q := piRooted_ge_order H hH s
  obtain ⟨h1, h2⟩ := cartesian_corner_concentration hG hH hg2 hh2 fail
  have h4pq : 4 * p * (q - 1) + 4 * p = 4 * (p * q) := by
    have hq1 : q = (q - 1) + 1 := by omega
    conv => rhs; rw [hq1, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
  have h4qp : 4 * q * (p - 1) + 4 * q = 4 * (p * q) := by
    have hp1 : p = (p - 1) + 1 := by omega
    rw [Nat.mul_comm p q]
    conv => rhs; rw [hp1, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
  have h3hp : 3 * H.order * (p - 1) + 3 * H.order = 3 * (H.order * p) := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv => rhs; rw [hp1, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
  have h3gq : 3 * G.order * (q - 1) + 3 * G.order = 3 * (G.order * q) := by
    have hq1 : q = (q - 1) + 1 := by omega
    conv => rhs; rw [hq1, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
  have hhp : H.order * p ≤ p * q := by rw [Nat.mul_comm H.order p]; exact Nat.mul_le_mul_left p hq_ord
  have hgq : G.order * q ≤ p * q := Nat.mul_le_mul_right q hp_ord
  have hgh : G.order * H.order ≤ p * q := Nat.mul_le_mul hp_ord hq_ord
  dsimp only [p, q] at h4pq h4qp h3hp h3gq hhp hgq hgh ⊢
  omega

/-- **Four-Quadrant Poor-Block & Corner-Mass Forcing Theorem:**
    For EVERY pair of connected graphs `G, H` (`2 ≤ |H|`) and EVERY losing board `C`
    for `(r, s)` in `G □ H`:
    1. `4 * |C| < 7 p q + M_00(C) + R_G * |H| + |G| * R_H`, and
    2. `5 * |C| < 9 p q + M_11(C)` (exact cancellation of `R_G, R_H`!). -/
theorem cartesian_corner_mass_forcing (hG : Connected G) (hH : Connected H)
    (hh2 : 2 ≤ H.order) {r : V} {s : W} {C : Board (V × W)}
    (fail : ¬ Solves (Cart G H) C (r, s)) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * mass (Cart G H) C <
      7 * (p * q) + poorQuadrantMass hG hH r s C +
        richFibres hH G s (swapBoard C) * H.order + G.order * richFibres hG H r C ∧
    5 * mass (Cart G H) C < 9 * (p * q) + cornerMass hG hH r s C := by
  classical
  dsimp only
  let p := piRooted G hG r 1
  let q := piRooted H hH s 1
  let RG : V → Prop := fun v => q ≤ mass H (fibre (swapBoard C) v)
  let RH : W → Prop := fun w => p ≤ mass G (fibre C w)
  let rG := richFibres hH G s (swapBoard C)
  let rH := richFibres hG H r C
  have hp_ord : G.order ≤ p := piRooted_ge_order G hG r
  have hq_ord : H.order ≤ q := piRooted_ge_order H hH s
  have hg1 : 1 ≤ G.order := List.length_pos_of_mem (G.complete r)
  have hh1 : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
  -- Helper: sums of indicator boards over `Cart G H` factor via `mass_cart_eq_sum_fibres` and `swapBoard_mass`.
  have hRH_prod : mass (Cart G H) (fun x : V × W => if p ≤ mass G (fibre C x.2) then 1 else 0) = G.order * rH := by
    rw [mass_cart_eq_sum_fibres]
    have hcongr : total H.verts (fun w => mass G (fibre (fun x : V × W => if p ≤ mass G (fibre C x.2) then 1 else 0) w)) =
        total H.verts (fun w => G.order * (if p ≤ mass G (fibre C w) then 1 else 0)) := by
      apply total_congr; intro w _
      exact total_const G.verts (if p ≤ mass G (fibre C w) then 1 else 0)
    rw [hcongr, total_scale_left]; rfl
  have hRG_prod : mass (Cart G H) (fun x : V × W => if q ≤ mass H (fibre (swapBoard C) x.1) then 1 else 0) = rG * H.order := by
    have hsw := swapBoard_mass G H (fun x : V × W => if q ≤ mass H (fibre (swapBoard C) x.1) then 1 else 0)
    rw [← hsw, mass_cart_eq_sum_fibres]
    have hcongr : total G.verts (fun v => mass H (fibre (swapBoard (fun x : V × W => if q ≤ mass H (fibre (swapBoard C) x.1) then 1 else 0)) v)) =
        total G.verts (fun v => H.order * (if q ≤ mass H (fibre (swapBoard C) v) then 1 else 0)) := by
      apply total_congr; intro v _
      exact total_const H.verts (if q ≤ mass H (fibre (swapBoard C) v) then 1 else 0)
    rw [hcongr, total_scale_left, Nat.mul_comm]; rfl
  -- Step 1: `oddCount (Cart G H) C ≤ M_00 + rG * |H| + |G| * rH`.
  have hodd_eq : oddCount (Cart G H) C = mass (Cart G H) (fun x => if C x % 2 = 1 then 1 else 0) := by
    unfold oddCount mass
    have aux : ∀ l : List (V × W),
        (l.filter (fun x => decide (C x % 2 = 1))).length =
        total l (fun x => if C x % 2 = 1 then 1 else 0) := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filter_cons, total_cons]
        rw [← ih]
        by_cases ha : C a % 2 = 1
        · simp only [ha, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact aux (Cart G H).verts
  have hodd_le : oddCount (Cart G H) C ≤
      poorQuadrantMass hG hH r s C + rG * H.order + G.order * rH := by
    rw [hodd_eq, ← hRG_prod, ← hRH_prod]
    unfold poorQuadrantMass
    rw [← mass_add, ← mass_add]
    apply mass_mono (Cart G H); intro x
    dsimp only [addBoard, RG, RH, p, q]
    by_cases h1 : piRooted H hH s 1 ≤ mass H (fibre (swapBoard C) x.1)
    · simp only [h1, ↓reduceIte]; split <;> omega
    · by_cases h2 : piRooted G hG r 1 ≤ mass G (fibre C x.2)
      · simp only [h1, h2, ↓reduceIte]; split <;> omega
      · by_cases hodd : C x % 2 = 1
        · simp [h1, h2, hodd]; omega
        · simp [h1, h2, hodd]
  have hforcing := cartesian_odd_forcing hG hH hh2 fail
  have hpart1 : 4 * mass (Cart G H) C <
      7 * (p * q) + poorQuadrantMass hG hH r s C + rG * H.order + G.order * rH := by
    dsimp only [p, q] at hodd_le ⊢
    omega
  -- Step 2: Poor-H total mass `M_poorH ≤ (|H| - rH) * (p - 1)` and Poor-G total mass `M_poorG ≤ (|G| - rG) * (q - 1)`.
  let MpoorH := mass (Cart G H) (fun x : V × W => if ¬ RH x.2 then C x else 0)
  let MpoorG := mass (Cart G H) (fun x : V × W => if ¬ RG x.1 then C x else 0)
  have hrH_le : rH ≤ H.order := by
    dsimp only [rH, richFibres]
    unfold Graph.order; rw [← Nat.mul_one H.verts.length, ← total_const]
    apply total_le_total; intro w _; split <;> omega
  have hrG_le : rG ≤ G.order := by
    dsimp only [rG, richFibres]
    unfold Graph.order; rw [← Nat.mul_one G.verts.length, ← total_const]
    apply total_le_total; intro v _; split <;> omega
  have hMpoorH : MpoorH ≤ (H.order - rH) * (p - 1) := by
    dsimp only [MpoorH]
    rw [mass_cart_eq_sum_fibres]
    have h1 : total H.verts (fun w => mass G (fibre (fun x : V × W => if ¬ RH x.2 then C x else 0) w)) ≤
        total H.verts (fun w => (if ¬ RH w then 1 else 0) * (p - 1)) := by
      apply total_le_total; intro w _
      by_cases hw : RH w
      · simp only [hw, not_true_eq_false, ↓reduceIte, Nat.zero_mul]
        have hz : mass G (fibre (fun x : V × W => if ¬ RH x.2 then C x else 0) w) = 0 := by
          unfold mass; apply total_zero_of_all_zero; intro v _; simp [fibre, hw]
        omega
      · simp only [hw, not_false_eq_true, ↓reduceIte, Nat.one_mul]
        have heq : fibre (fun x : V × W => if ¬ RH x.2 then C x else 0) w = fibre C w := by
          funext v; simp [fibre, hw]
        rw [heq]
        dsimp only [RH] at hw; omega
    have hcnt : total H.verts (fun w => if ¬ RH w then 1 else 0) + rH = H.order := by
      dsimp only [rH, richFibres]
      rw [← total_add]
      have : total H.verts (fun w => (if ¬ RH w then 1 else 0) + (if RH w then 1 else 0)) =
          total H.verts (fun _ => 1) := by
        apply total_congr; intro w _; by_cases hw : RH w <;> simp [hw]
      change total H.verts (fun w => (if ¬ RH w then 1 else 0) + (if RH w then 1 else 0)) = H.order
      rw [this, total_const, Nat.mul_one]; rfl
    have hsc : total H.verts (fun w => (if ¬ RH w then 1 else 0) * (p - 1)) =
        total H.verts (fun w => if ¬ RH w then 1 else 0) * (p - 1) := by
      have : (fun w => (if ¬ RH w then 1 else 0) * (p - 1)) =
          (fun w => (p - 1) * (if ¬ RH w then 1 else 0)) := by
        funext w; exact Nat.mul_comm _ _
      rw [this, total_scale_left, Nat.mul_comm]
    rw [hsc, show total H.verts (fun w => if ¬ RH w then 1 else 0) = H.order - rH by omega] at h1
    exact h1
  have hMpoorG : MpoorG ≤ (G.order - rG) * (q - 1) := by
    dsimp only [MpoorG]
    rw [← swapBoard_mass G H, mass_cart_eq_sum_fibres]
    have h1 : total G.verts (fun v => mass H (fibre (swapBoard (fun x : V × W => if ¬ RG x.1 then C x else 0)) v)) ≤
        total G.verts (fun v => (if ¬ RG v then 1 else 0) * (q - 1)) := by
      apply total_le_total; intro v _
      by_cases hv : RG v
      · simp only [hv, not_true_eq_false, ↓reduceIte, Nat.zero_mul]
        have hz : mass H (fibre (swapBoard (fun x : V × W => if ¬ RG x.1 then C x else 0)) v) = 0 := by
          unfold mass; apply total_zero_of_all_zero; intro w _; simp [fibre, swapBoard, hv]
        omega
      · simp only [hv, not_false_eq_true, ↓reduceIte, Nat.one_mul]
        have heq : fibre (swapBoard (fun x : V × W => if ¬ RG x.1 then C x else 0)) v =
            fibre (swapBoard C) v := by
          funext w; simp [fibre, swapBoard, hv]
        rw [heq]
        dsimp only [RG] at hv; omega
    have hcnt : total G.verts (fun v => if ¬ RG v then 1 else 0) + rG = G.order := by
      dsimp only [rG, richFibres]
      rw [← total_add]
      have : total G.verts (fun v => (if ¬ RG v then 1 else 0) + (if RG v then 1 else 0)) =
          total G.verts (fun _ => 1) := by
        apply total_congr; intro v _; by_cases hv : RG v <;> simp [hv]
      change total G.verts (fun v => (if ¬ RG v then 1 else 0) + (if RG v then 1 else 0)) = G.order
      rw [this, total_const, Nat.mul_one]; rfl
    have hsc : total G.verts (fun v => (if ¬ RG v then 1 else 0) * (q - 1)) =
        total G.verts (fun v => if ¬ RG v then 1 else 0) * (q - 1) := by
      have : (fun v => (if ¬ RG v then 1 else 0) * (q - 1)) =
          (fun v => (q - 1) * (if ¬ RG v then 1 else 0)) := by
        funext v; exact Nat.mul_comm _ _
      rw [this, total_scale_left, Nat.mul_comm]
    rw [hsc, show total G.verts (fun v => if ¬ RG v then 1 else 0) = G.order - rG by omega] at h1
    exact h1
  -- Step 3: Exact four-quadrant identity `mass C + M_00 = MpoorH + MpoorG + M_11`.
  have hquad : mass (Cart G H) C + poorQuadrantMass hG hH r s C =
      MpoorH + MpoorG + cornerMass hG hH r s C := by
    dsimp only [MpoorH, MpoorG, poorQuadrantMass, cornerMass]
    rw [← mass_add, ← mass_add, ← mass_add]
    congr 1; funext x
    dsimp only [addBoard, RG, RH, p, q]
    by_cases h1 : piRooted H hH s 1 ≤ mass H (fibre (swapBoard C) x.1) <;>
      by_cases h2 : piRooted G hG r 1 ≤ mass G (fibre C x.2) <;>
      simp [h1, h2]
  -- Step 4: Exact cancellation `(H.order - rH) * (p - 1) + G.order * rH ≤ p * q`
  --         and `(G.order - rG) * (q - 1) + rG * H.order ≤ p * q`.
  have hcancelH : (H.order - rH) * (p - 1) + G.order * rH ≤ p * q := by
    have h1 : G.order * rH ≤ p * rH := Nat.mul_le_mul_right rH hp_ord
    have h2 : (H.order - rH) * (p - 1) + rH * (p - 1) = H.order * (p - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hrH_le]
    have h3 : rH * (p - 1) + rH = rH * p := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv => rhs; rw [hp1, Nat.mul_succ]
    have h4 : H.order * (p - 1) + H.order = H.order * p := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv => rhs; rw [hp1, Nat.mul_succ]
    have h5 : H.order * p ≤ p * q := by
      rw [Nat.mul_comm H.order p]; exact Nat.mul_le_mul_left p hq_ord
    rw [Nat.mul_comm p rH] at h1
    omega
  have hcancelG : (G.order - rG) * (q - 1) + rG * H.order ≤ p * q := by
    have h1 : rG * H.order ≤ rG * q := Nat.mul_le_mul_left rG hq_ord
    have h2 : (G.order - rG) * (q - 1) + rG * (q - 1) = G.order * (q - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hrG_le]
    have h3 : rG * (q - 1) + rG = rG * q := by
      have hq1 : q = (q - 1) + 1 := by omega
      conv => rhs; rw [hq1, Nat.mul_succ]
    have h4 : G.order * (q - 1) + G.order = G.order * q := by
      have hq1 : q = (q - 1) + 1 := by omega
      conv => rhs; rw [hq1, Nat.mul_succ]
    have h5 : G.order * q ≤ p * q := Nat.mul_le_mul_right q hp_ord
    omega
  refine ⟨hpart1, ?_⟩
  dsimp only [p, q] at hpart1 hMpoorH hMpoorG hcancelH hcancelG
  omega

/-- **Universal `9/5` Bound for Corner-Disjoint Boards on Arbitrary Cartesian Products (`G □ H`):**
    If `2 ≤ |H|` and every rich `G`-fibre misses every rich `H`-fibre (`cornerMass = 0`), then
    any losing board at `(r, s)` satisfies `5 * mass C < 9 * π(G, r) * π(H, s)` (equivalently,
    `9 * π(G, r) * π(H, s) ≤ 5 * mass C` implies `C` solves `(r, s)`). -/
theorem cartesian_disjoint_rich_9_5 (hG : Connected G) (hH : Connected H)
    (hh2 : 2 ≤ H.order) {r : V} {s : W} {C : Board (V × W)}
    (hdisj : cornerMass hG hH r s C = 0)
    (hbig : 9 * (piRooted G hG r 1 * piRooted H hH s 1) ≤ 5 * mass (Cart G H) C) :
    Solves (Cart G H) C (r, s) := by
  apply Classical.byContradiction; intro fail
  have h := (cartesian_corner_mass_forcing hG hH hh2 fail).2
  rw [hdisj, Nat.add_zero] at h
  omega

end Prepub.Barrier
