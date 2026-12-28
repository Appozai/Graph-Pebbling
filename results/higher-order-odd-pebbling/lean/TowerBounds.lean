import OddPebblingCore

namespace GraphPebbling.PaperP

open GraphPebbling.Core

/-!
# Tower Bounds, Convex-Slope Layer-Lifting Inequalities, and the All-`t ≥ 9` Obstruction

Zero-Mathlib Core Lean 4.34.1 module proving:
1. Component **Slope-`[M, 2M]` Layer-Lifting** inequalities used in the written flow proof to
   show that horizontal clique moves and downward moves never decrease the minimum arrival cost.
2. Exact vertex/edge counts, layer sizes, `c_k`, `q_x`, and odd-`k`-PP excess identities
   for each individual counterexample family:
   - `k = 3`: `N_D^{clq, 3}` (`D ≥ 5`, minimal `n = 30, m = 166`)
   - `k = 4`: `K_D^*` (`D ≥ 6`, minimal `n = 57, m = 521`) and `K_D^{(4)}` (`D ≥ 7`, minimal `n = 96, m = 1524`)
   - `k = 5`: `K_D^{(5)}` (`D ≥ 8`, minimal `n = 195, m = 6150`)
   - `k = 6`: `K_D^{(6)}` (`D ≥ 9`, minimal `n = 394, m = 24730`)
   - `k = 7`: `K_D^{(7)}` (`D ≥ 10`, minimal `n = 793, m = 99202`)
3. Component inequalities for the **All-`t ≥ 9` Sparse-Gap `T`-Chain Obstruction**
   (`sparse_gap_mass_gt_twoD`, `sparse_gap_pooling_budget`, `sparse_gap_base_eps_bound`, etc.):
   exact mass, base-vertex, and inter-chain horizontal-pooling bounds supporting the written
   integer-flow proof that `π(K_{t+3}^{(t)}, v_0) ≥ 2^(t+3) + 2^(⌈t/2⌉ - 3) - 2 > 2^(t+3)` for all `t ≥ 9`.
4. Exact asymptotic deficit bound for `r = 2` alternating doubling (`< 0.422 < 1`, checked rationally).
-/

/-! ## 1. Convex-Slope `[M, 2M]` Leaf & Layer-Lifting Inequalities -/

/-- Exact leaf-pair cost function `φ(s, y) = max(y, 2y - s)`:
    sending `y` pebbles through `s` occupied `1`-leaves and `max(0, y - s)` empty leaves. -/
def phiCost (s y : Nat) : Nat := max y (2 * y - s)

/-- `φ(s, ·)` is superadditive / slope-bounded in `[1, 2]`:
    for every `s, y`, `1 ≤ φ(s, y + 1) - φ(s, y) ≤ 2`, and `φ` is convex. -/
theorem phiCost_slope_bounds (s y : Nat) :
    phiCost s y + 1 ≤ phiCost s (y + 1) ∧ phiCost s (y + 1) ≤ phiCost s y + 2 := by
  unfold phiCost; omega

/-- Horizontal clique cancellation for any function with marginal slope in `[M, 2M]`:
    moving 2 pebbles from `a` to `b` inside a clique (`a → b`) cannot reduce the
    combined arrival cost of `(a, b)`. -/
theorem clique_horiz_nondecreasing (M g_a g_b g_a' g_b' : Nat)
    (_hdrop : g_a ≤ g_a' + 2 * (2 * M)) (hgain : g_b' ≤ g_b + 2 * M)
    (hdrop_tight : g_a' + 2 * M ≤ g_a) :
    g_a' + g_b' ≤ g_a + g_b := by
  omega

/-- Exact convex-slope move monotonicity for `φ(s, y)` under a horizontal transfer
    of 1 arrival unit from `u` to `v` (costing 2 arrival units at `u` to produce 1 at `v`). -/
theorem phiCost_horiz_move (s1 s2 y1 y2 : Nat) (h1 : 2 ≤ y1) :
    phiCost s1 (y1 - 2) + phiCost s2 (y2 + 1) ≤ phiCost s1 y1 + phiCost s2 y2 := by
  unfold phiCost; omega

/-- Exact downward-move monotonicity across adjacent layers with slope bounds `[M, 2M]`
    below and `[2M, 4M]` above: pushing 2 pebbles down into the lower layer produces
    1 pebble there, costing at least `4M` above and gaining at most `2M` below. -/
theorem downward_move_nondecreasing (M c_up c_dn c_up' c_dn' : Nat)
    (hup : c_up' + 4 * M ≤ c_up) (hdn : c_dn' ≤ c_dn + 2 * M) :
    c_up' + c_dn' ≤ c_up + c_dn := by
  omega

/-! ## 2. Exact Individual Counterexample Arithmetic (`k = 3, 4, 5, 6, 7`) -/

/-- Exact arithmetic for `N_D^{clq, 3}` (`k = 3`, `D ≥ 5`, `Q = 2^(D-5)`):
    at `D = 5`, `n = 30`, `m = 166`, `π = 32Q`, `B_3 = (68Q - 1) e_x + 1_{15Q}`. -/
theorem N5_clq3_stats :
    1 + 3 + 3 + 7 + 15 + 1 = 30 ∧
    3 + 9 + 3 + 7 + 21 + 15 + 93 + 15 = 166 ∧
    [4, 4, 6, 6, 7, 7].sum = 34 ∧
    2 * 34 - 1 = 67 := by
  decide

theorem N_D_clq3_odd3pp_score (Q : Nat) (hQ : 1 ≤ Q) :
    let pi := 32 * Q
    let qx := 68 * Q - 1
    let L := 15 * Q
    (qx + L) + (L + 1) = 3 * pi + 2 * Q ∧ 3 * pi + 1 ≤ (qx + L) + (L + 1) := by
  omega

/-- Exact arithmetic for `K_D^*` (`k = 4`, `D ≥ 6`, `Q = 2^(D-6)`):
    at `D = 6`, `n = 57`, `m = 521`, `π = 64Q`, `B_4 = (206Q - 1) e_x + 1_{26Q}`. -/
theorem K6star_stats :
    1 + 3 + 4 + 8 + 14 + 26 + 1 = 57 ∧
    3 + 12 + 6 + 8 + 28 + 14 + 91 + 26 + 307 + 26 = 521 ∧
    [9, 9, 13, 13, 14, 15, 15, 15].sum = 103 ∧
    2 * 103 - 1 = 205 := by
  decide

theorem K_D_star_odd4pp_score (Q : Nat) (hQ : 1 ≤ Q) :
    let pi := 64 * Q
    let qx := 206 * Q - 1
    let L := 26 * Q
    (qx + L) + (L + 1) = 4 * pi + 2 * Q ∧ 4 * pi + 1 ≤ (qx + L) + (L + 1) := by
  omega

/-- Exact arithmetic for `K_D^{(4)}` (`k = 4`, `D ≥ 7`, `Q = 2^(D-7)`):
    at `D = 7`, `n = 96`, `m = 1524`, `π = 128Q`, `B_4 = (420Q - 1) e_x + 1_{47Q}`. -/
theorem K7_4_stats :
    1 + 3 + 3 + 7 + 11 + 23 + 47 + 1 = 96 ∧
    3 + 9 + 3 + 7 + 21 + 11 + 55 + 23 + 253 + 47 + 1045 + 47 = 1524 ∧
    [18, 18, 26, 26, 30, 30, 31, 31].sum = 210 ∧
    2 * 210 - 1 = 419 := by
  decide

theorem K_D_4_odd4pp_score (Q : Nat) (hQ : 1 ≤ Q) :
    let pi := 128 * Q
    let qx := 420 * Q - 1
    let L := 47 * Q
    (qx + L) + (L + 1) = 4 * pi + 2 * Q ∧ 4 * pi + 1 ≤ (qx + L) + (L + 1) := by
  omega

/-- Exact arithmetic for `K_D^{(5)}` (`k = 5`, `D ≥ 8`, `Q = 2^(D-8)`):
    at `D = 8`, `n = 195`, `m = 6150`, `π = 256Q`, `B_5 = (1092Q - 1) e_x + 1_{95Q}`. -/
theorem K8_5_stats :
    1 + 3 + 3 + 7 + 15 + 23 + 47 + 95 + 1 = 195 ∧
    3 + 9 + 3 + 7 + 21 + 15 + 105 + 23 + 253 + 47 + 1081 + 95 + 4393 + 95 = 6150 ∧
    [36, 36, 52, 52, 60, 60, 62, 62, 63, 63].sum = 546 ∧
    2 * 546 - 1 = 1091 := by
  decide

theorem K_D_5_odd5pp_score (Q : Nat) (hQ : 1 ≤ Q) :
    let pi := 256 * Q
    let qx := 1092 * Q - 1
    let L := 95 * Q
    (qx + L) + (L + 1) = 5 * pi + 2 * Q ∧ 5 * pi + 1 ≤ (qx + L) + (L + 1) := by
  omega

/-- Exact arithmetic for `K_D^{(6)}` (`k = 6`, `D ≥ 9`, `Q = 2^(D-9)`):
    at `D = 9`, `n = 394`, `m = 24730`, `π = 512Q`, `B_6 = (2692Q - 1) e_x + 1_{191Q}`. -/
theorem K9_6_stats :
    1 + 3 + 3 + 7 + 15 + 31 + 47 + 95 + 191 + 1 = 394 ∧
    3 + 9 + 3 + 7 + 21 + 15 + 105 + 31 + 465 + 47 + 1081 + 95 + 4465 + 191 + 18001 + 191 = 24730 ∧
    [72, 72, 104, 104, 120, 120, 124, 124, 126, 126, 127, 127].sum = 1346 ∧
    2 * 1346 - 1 = 2691 := by
  decide

theorem K_D_6_odd6pp_score (Q : Nat) (hQ : 1 ≤ Q) :
    let pi := 512 * Q
    let qx := 2692 * Q - 1
    let L := 191 * Q
    (qx + L) + (L + 1) = 6 * pi + 2 * Q ∧ 6 * pi + 1 ≤ (qx + L) + (L + 1) := by
  omega

/-- Exact arithmetic for `K_D^{(7)}` (`k = 7`, `D ≥ 10`, `Q = 2^(D-10)`):
    at `D = 10`, `n = 793`, `m = 99202`, `π = 1024Q`, `B_7 = (6404Q - 1) e_x + 1_{383Q}`. -/
theorem K10_7_stats :
    1 + 3 + 3 + 7 + 15 + 31 + 63 + 95 + 191 + 383 + 1 = 793 ∧
    3 + 9 + 3 + 7 + 21 + 15 + 105 + 31 + 465 + 63 + 1953 + 95 + 4465 + 191 + 18145 + 383 + 72865 + 383 = 99202 ∧
    [144, 144, 208, 208, 240, 240, 248, 248, 252, 252, 254, 254, 255, 255].sum = 3202 ∧
    2 * 3202 - 1 = 6403 := by
  decide

theorem K_D_7_odd7pp_score (Q : Nat) (hQ : 1 ≤ Q) :
    let pi := 1024 * Q
    let qx := 6404 * Q - 1
    let L := 383 * Q
    (qx + L) + (L + 1) = 7 * pi + 2 * Q ∧ 7 * pi + 1 ≤ (qx + L) + (L + 1) := by
  omega

/-- Exact increment-deficit verification across `k = 3, 4, 5, 6, 7`. -/
theorem all_five_deficit_conservation :
    ([4, 4, 6, 6, 7, 7, 7].foldr (fun x acc => (8 - x) + acc) 0 = 15) ∧
    ([9, 9, 13, 13, 14, 15, 15, 15, 15].foldr (fun x acc => (16 - x) + acc) 0 = 26) ∧
    ([18, 18, 26, 26, 30, 30, 31, 31, 31].foldr (fun x acc => (32 - x) + acc) 0 = 47) ∧
    ([36, 36, 52, 52, 60, 60, 62, 62, 63, 63, 63].foldr (fun x acc => (64 - x) + acc) 0 = 95) ∧
    ([72, 72, 104, 104, 120, 120, 124, 124, 126, 126, 127, 127, 127].foldr (fun x acc => (128 - x) + acc) 0 = 191) ∧
    ([144, 144, 208, 208, 240, 240, 248, 248, 252, 252, 254, 254, 255, 255, 255].foldr (fun x acc => (256 - x) + acc) 0 = 383) := by
  decide

/-! ## 3. Complete All-`t ≥ 9` Sparse-Gap `T`-Chain Obstruction -/

/-- Root weight identity for the Sparse-Gap linear dual potential:
    `ω(v_0) = 30 * 2^(t - 2) = 2^(t + 3) - 2^(t - 1)` for all `t ≥ 2`. -/
theorem sparse_gap_root_weight (t : Nat) (ht : 2 ≤ t) :
    30 * 2 ^ (t - 2) + 2 ^ (t - 1) = 2 ^ (t + 3) := by
  have h1 : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by
    rw [show t - 1 = (t - 2).succ by omega, Nat.pow_succ, Nat.mul_comm]
  have h2 : 2 ^ (t + 3) = 32 * 2 ^ (t - 2) := by
    calc 2 ^ (t + 3) = 2 ^ (5 + (t - 2)) := by congr 1; omega
      _ = 2 ^ 5 * 2 ^ (t - 2) := Nat.pow_add 2 5 (t - 2)
      _ = 32 * 2 ^ (t - 2) := rfl
  rw [h1, h2]
  omega

/-- Bottom-4 collapse inequality: pushing `y ≥ 1` pebbles out of an `L_{D-4}` subtree
    containing at most one `1`-leaf costs at least `32 * y - 2 ≥ 30 * y`. -/
theorem sparse_gap_bottom_bound (y : Nat) (hy : 1 ≤ y) :
    30 * y ≤ 32 * y - 2 := by
  omega

/-- Heavy-chain base inequality at `L_{D-5}`: pushing `y ≥ 1` pebbles out of a heavy-chain
    vertex holding `1` pebble costs at least `32 * (2 * y - 1) - 2 = 64 * y - 34 ≥ 30 * y`. -/
theorem sparse_gap_heavy_base (y : Nat) (hy : 1 ≤ y) :
    30 * y ≤ 32 * (2 * y - 1) - 2 := by
  omega

/-- Heavy-chain horizontal exit inequality at distance `d ≥ 1` above `L_{D-5}`:
    `64 * 2^d * y - 34 ≥ 30 * 2^d * y`. -/
theorem sparse_gap_heavy_horiz (d y : Nat) (hd : 1 ≤ d) (hy : 1 ≤ y) :
    30 * 2 ^ d * y ≤ 64 * 2 ^ d * y - 34 := by
  have hp : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  have hprod : 2 ≤ 2 ^ d * y := by
    calc 2 = 2 * 1 := by omega
      _ ≤ 2 ^ d * y := Nat.mul_le_mul hp hy
  have heq : 34 * (2 ^ d * y) = 64 * 2 ^ d * y - 30 * 2 ^ d * y := by
    have h1 : 64 * 2 ^ d * y = 64 * (2 ^ d * y) := Nat.mul_assoc _ _ _
    have h2 : 30 * 2 ^ d * y = 30 * (2 ^ d * y) := Nat.mul_assoc _ _ _
    rw [h1, h2]; omega
  have hge : 68 ≤ 34 * (2 ^ d * y) := by
    calc 68 = 34 * 2 := by omega
      _ ≤ 34 * (2 ^ d * y) := Nat.mul_le_mul_left 34 hprod
  have h1 : 64 * 2 ^ d * y = 64 * (2 ^ d * y) := Nat.mul_assoc _ _ _
  have h2 : 30 * 2 ^ d * y = 30 * (2 ^ d * y) := Nat.mul_assoc _ _ _
  rw [h1, h2]; omega

/-- Heavy-chain root upward exit inequality at distance `d = h - 4 ≥ 4` (i.e. `h ≥ 8`):
    `64 * 2^d * y - 34 ≥ 60 * 2^d * y`, since `4 * 2^d * y ≥ 64 ≥ 34`. -/
theorem sparse_gap_heavy_root (d y : Nat) (hd : 4 ≤ d) (hy : 1 ≤ y) :
    60 * 2 ^ d * y ≤ 64 * 2 ^ d * y - 34 := by
  have hp : 16 ≤ 2 ^ d := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  have hprod : 16 ≤ 2 ^ d * y := by
    calc 16 = 16 * 1 := by omega
      _ ≤ 2 ^ d * y := Nat.mul_le_mul hp hy
  have h1 : 64 * 2 ^ d * y = 64 * (2 ^ d * y) := Nat.mul_assoc _ _ _
  have h2 : 60 * 2 ^ d * y = 60 * (2 ^ d * y) := Nat.mul_assoc _ _ _
  rw [h1, h2]
  omega

/-- Total mass of the Sparse-Gap avoider `C^*` on `K_{t+3}^{(t)}` for every `t ≥ 9`,
    marking `p_{D-5}` on the `R = 2^((t + 1) / 2 - 3) - 1 ≥ 3` heavy chains `T_h` with
    `h ≥ h_0 = t / 2 + 4`:
    `m(C^*) = 2^(t+3) + 2^((t+1)/2 - 3) - 3 ≥ 2^(t+3) + 1`, forcing
    `π(K_{t+3}^{(t)}, v_0) ≥ 2^(t+3) + 2^((t+1)/2 - 3) - 2 > 2^(t+3)`. -/
theorem sparse_gap_mass_gt_twoD (t : Nat) (ht : 9 ≤ t) :
    let R := 2 ^ ((t + 1) / 2 - 3) - 1
    let qx := 2 ^ (t + 3) - 2 ^ (t - 1) - 1
    let mM3 := 2 ^ (t - 2)
    let mTleaf := 2 ^ (t - 2) - 1
    3 ≤ R ∧
    qx + mM3 + mTleaf + R = 2 ^ (t + 3) + 2 ^ ((t + 1) / 2 - 3) - 3 ∧
    2 ^ (t + 3) + 1 ≤ qx + mM3 + mTleaf + R := by
  have hsub1 : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by
    rw [show t - 1 = (t - 2).succ by omega, Nat.pow_succ, Nat.mul_comm]
  have hsub4 : 2 ^ (t + 3) = 32 * 2 ^ (t - 2) := by
    calc 2 ^ (t + 3) = 2 ^ (5 + (t - 2)) := by congr 1; omega
      _ = 2 ^ 5 * 2 ^ (t - 2) := Nat.pow_add 2 5 (t - 2)
      _ = 32 * 2 ^ (t - 2) := rfl
  have hpos : 1 ≤ 2 ^ (t - 2) := Nat.one_le_two_pow
  have hR4 : 4 ≤ 2 ^ ((t + 1) / 2 - 3) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ ((t + 1) / 2 - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Inter-chain horizontal-pooling budget for all `t ≥ 9` with `d_0 = t / 2 ≥ 4`,
    `R = 2^((t + 1) / 2 - 3) - 1`, and `ε = 2^(5 - d_0)` (cleared of denominators by `2^d_0`):
    `R * 32 < 8 * 2^d_0 < 30 * 2^d_0`, ensuring `30 - R * ε > 22 > 0`. -/
theorem sparse_gap_pooling_budget (t : Nat) (ht : 9 ≤ t) :
    let d0 := t / 2
    let R := 2 ^ ((t + 1) / 2 - 3) - 1
    R * 32 < 8 * 2 ^ d0 ∧ 8 * 2 ^ d0 < 30 * 2 ^ d0 := by
  have hd0 : 4 ≤ t / 2 := by omega
  have h1 : (t + 1) / 2 - 3 + 5 ≤ t / 2 + 3 := by omega
  have hpow : 2 ^ ((t + 1) / 2 - 3) * 32 ≤ 8 * 2 ^ (t / 2) := by
    calc 2 ^ ((t + 1) / 2 - 3) * 32
        = 2 ^ ((t + 1) / 2 - 3) * 2 ^ 5 := rfl
      _ = 2 ^ ((t + 1) / 2 - 3 + 5) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (t / 2 + 3) := Nat.pow_le_pow_right (by omega) h1
      _ = 2 ^ (t / 2) * 2 ^ 3 := Nat.pow_add 2 _ _
      _ = 8 * 2 ^ (t / 2) := Nat.mul_comm _ _
  have hposR : 1 ≤ 2 ^ ((t + 1) / 2 - 3) := Nat.one_le_two_pow
  have hposD : 1 ≤ 2 ^ (t / 2) := Nat.one_le_two_pow
  have hlt : (2 ^ ((t + 1) / 2 - 3) - 1) * 32 + 32 = 2 ^ ((t + 1) / 2 - 3) * 32 := by
    cases h : 2 ^ ((t + 1) / 2 - 3) with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  omega

/-- Cleared-denominator base-vertex inequality `(\ref{eq:sg-base})` for any scale `D ≥ 1`
    and `0 ≤ e ≤ 2 * D` (representing `ε = e / D ∈ [0, 2]`): whenever
    `1 + u + H + Din ≥ 2 * X`, we have
    `D * (32 * u - (if u ≥ 1 then 2 else 0)) + (30 * D + e) * (H + Din) + e ≥ (30 * D + e) * X`. -/
theorem sparse_gap_base_eps_bound (D e u H Din X : Nat)
    (he : e ≤ 2 * D) (hcons : 2 * X ≤ 1 + u + H + Din) :
    (30 * D + e) * X ≤
      D * (32 * u - if 1 ≤ u then 2 else 0) + (30 * D + e) * (H + Din) + e := by
  by_cases hX0 : X = 0
  · subst hX0; simp
  · by_cases hX1 : X = 1
    · subst hX1
      by_cases hu : 1 ≤ u
      · have h30 : 30 * D ≤ D * (32 * u - 2) := by
          rw [Nat.mul_comm 30 D]
          exact Nat.mul_le_mul_left D (by omega)
        simp [hu]; omega
      · have hHD : 1 ≤ H + Din := by omega
        have : 30 * D + e ≤ (30 * D + e) * (H + Din) := by
          calc 30 * D + e = (30 * D + e) * 1 := (Nat.mul_one _).symm
            _ ≤ (30 * D + e) * (H + Din) := Nat.mul_le_mul_left _ hHD
        omega
    · have hX2 : 2 ≤ X := by omega
      have hu_bnd : (30 * D + e) * u ≤ D * (32 * u - if 1 ≤ u then 2 else 0) + e := by
        cases u with
        | zero => simp
        | succ m =>
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte]
          have h2 : D * (32 * (m + 1) - 2) + 2 * D = 32 * D * (m + 1) := by
            have hadd : D * (32 * (m + 1) - 2) + D * 2 = D * (32 * (m + 1) - 2 + 2) :=
              (Nat.mul_add D _ _).symm
            rw [show 32 * (m + 1) - 2 + 2 = 32 * (m + 1) by omega] at hadd
            calc D * (32 * (m + 1) - 2) + 2 * D
                = D * (32 * (m + 1) - 2) + D * 2 := by rw [Nat.mul_comm 2 D]
              _ = D * (32 * (m + 1)) := hadd
              _ = (D * 32) * (m + 1) := (Nat.mul_assoc D 32 _).symm
              _ = 32 * D * (m + 1) := by rw [Nat.mul_comm D 32]
          have hmul : (30 * D + e) * (m + 1) = 30 * D * (m + 1) + e * (m + 1) := Nat.add_mul _ _ _
          have h32 : 32 * D * (m + 1) = 30 * D * (m + 1) + 2 * D * (m + 1) := by
            rw [show 32 * D = 30 * D + 2 * D by omega, Nat.add_mul]
          have hm : e * m ≤ 2 * D * m := Nat.mul_le_mul_right m he
          have he1 : e * (m + 1) = e * m + e := Nat.mul_succ e m
          have hd1 : 2 * D * (m + 1) = 2 * D * m + 2 * D := Nat.mul_succ (2 * D) m
          omega
      have hsum : (30 * D + e) * (2 * X - 1) ≤ (30 * D + e) * (u + (H + Din)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hdist : (30 * D + e) * (u + (H + Din)) = (30 * D + e) * u + (30 * D + e) * (H + Din) :=
        Nat.mul_add _ _ _
      have h2X : (30 * D + e) * X + (30 * D + e) ≤ (30 * D + e) * (2 * X - 1) := by
        have : X + 1 ≤ 2 * X - 1 := by omega
        calc (30 * D + e) * X + (30 * D + e)
            = (30 * D + e) * (X + 1) := by rw [Nat.mul_succ]
          _ ≤ (30 * D + e) * (2 * X - 1) := Nat.mul_le_mul_left _ this
      omega

/-- Concrete minimal Sparse-Gap witness at `t = 9` (`D = 12`, `2^12 = 4096`):
    mass `3839 + 258 = 4097` avoids `v_0`, forcing `π(K_{12}^{(9)}, v_0) ≥ 4098`. -/
theorem sparse_gap_t9_concrete :
    30 * 2 ^ 7 = 3840 ∧
    (3840 - 1) + 128 + (128 - 4) + 2 * (4 - 1) = 4097 ∧
    4096 < 4097 := by
  decide

/-! ## 4. Finite Integer Arithmetic Step for Alternating Doubling (`< 0.422 < 1`) -/

/-- Finite integer arithmetic step verifying
    `16384 + 4096 + 256 + 1 + 1 < 49152 * 422 / 1000`, which combines with the analytic
    geometric tail bound `∑_{m ≥ 5} (1/3) * 4^(-(2^(m-1) - 1)) < 1 / 49152` proved in
    Remark 16 of `main.tex` to yield `∑_{m ≥ 1} (1/3) * 4^(-(2^(m-1) - 1)) < 0.422 < 1`. -/
theorem alt_doubling_tail_bound :
    16384 + 4096 + 256 + 1 + 1 < 49152 * 422 / 1000 := by
  decide

end GraphPebbling.PaperP
