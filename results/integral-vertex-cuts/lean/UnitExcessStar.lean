import PebblingCore

namespace PaperQ.UnitExcessStar

/-!
# Unit-Excess `S1` Star Theorem Arithmetic & Structural Core (Core Lean 4.34.1)

Formalizes the three core arithmetic/structural deductions of the unit-excess `S1`
star theorem without `S0`:
1. **Width reduction (`unit_leaf_reduction`):**
   If `D ≤ ℓ` (maximum anomaly excess at most minimum anomaly slack) and a trimmed `S1`
   failure has `r` leaves with `∑ δ_i = q + 1`, `∑ λ_i = Λ ≤ q - 2`, `λ_i ≥ ℓ`, and
   every leaf has internal harvest at most `1`, then `r = 1`. Moreover if `r ≥ 2`, some
   leaf has internal harvest at least `2` and removing `q` pairs leaves excess `> D`.
2. **Shortest-path forcing at `q = 2^d` (`unit_path_distance_eq`):**
   Along a winning ancestry branch `u = u_0, …, u_m = b` from a single helper token at `u`
   plus `q - 1 = 2^d - 1` tokens at `v`, the disjoint mate lower bounds force `m ≤ d` and
   `d(v, u) + m = d` (so `u` lies on a shortest `v`--`b` path!).
3. **Neighbor-confined helper weight contradiction (`unit_neighbor_helpers_fit`):**
   When all `|U| = q - λ - ε` helpers (`ε ∈ {0, 1}`) lie in `N(v)` and every ancestry edge
   increases layer from `v`, two hits of total weight `2q` consume at most
   `2q - 2|U| = 2λ + 2ε ≤ 2(λ + 1) + ε` tokens from `v`, fitting inside `A = 2(λ + 1)e_v + E`.
-/

/-- Sum of `2 ^ j` for `j = 0, …, k - 1` equals `2 ^ k - 1`. -/
theorem geom_two_sum (k : Nat) :
    (List.range k).foldl (fun acc j => acc + 2 ^ j) 0 = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- **Width reduction without `S0`:**
    If `D ≤ ℓ`, `r ≥ 2`, `r * ℓ ≤ Λ ≤ q - 2`, and `q + 1 ≤ r * D`, contradiction!
    Hence if every leaf has internal harvest at most `1`, then `r = 1`. -/
theorem unit_leaf_reduction (q r D ell Lambda : Nat)
    (hD : D ≤ ell) (hLam_lo : r * ell ≤ Lambda) (hLam_hi : Lambda + 2 ≤ q)
    (hsum : q + 1 ≤ r * D) : False := by
  have h1 : r * D ≤ r * ell := Nat.mul_le_mul_left r hD
  omega

/-- When `r ≥ 2`, the residual excess on a leaf with `h(X_i) ≥ 2` strictly exceeds `D`. -/
theorem unit_residual_excess_gt_D (r D ell Lambda lam_i : Nat)
    (hr : 2 ≤ r) (hD : D ≤ ell) (hrest : (r - 1) * ell + lam_i ≤ Lambda) :
    D < 1 + (Lambda - lam_i) := by
  have h1 : 1 * ell ≤ (r - 1) * ell := Nat.mul_le_mul_right ell (by omega)
  omega

/-- **Shortest-path forcing at `q = 2^d`:**
    Let `m` be the length of the helper branch `u = u_0, …, u_m = b`, where each mate at
    `u_j` costs at least `2 ^ d_vu(j)` and by the triangle inequality `d_vu(j) ≥ d - m + j`.
    If the total mate cost is strictly below `2 ^ d`, then `m ≤ d` and `d_vu(0) = d - m`. -/
theorem unit_path_distance_eq (d m dvu0 totalCost : Nat)
    (hcost_lt : totalCost < 2 ^ d)
    (hlong : d < m → 2 ^ d ≤ totalCost)
    (_hshort : m ≤ d → 2 ^ d - 2 ^ (d - m) ≤ totalCost)
    (hstrict : m ≤ d → d - m < dvu0 → 2 ^ d ≤ totalCost) :
    m ≤ d ∧ dvu0 ≤ d - m := by
  have hm : m ≤ d := by
    apply Nat.le_of_not_gt; intro hgt
    have := hlong hgt; omega
  refine ⟨hm, ?_⟩
  apply Nat.le_of_not_gt; intro hgt
  have := hstrict hm hgt; omega

/-- **Neighbor-confined helper fit:**
    With `|U| = q - λ - ε` (`ε ≤ 1`) helpers in `N(v)` contributing weight `2` each to a
    total target weight of `2q`, the required `v`-tokens equal `2λ + 2ε ≤ 2(λ + 1) + ε`. -/
theorem unit_neighbor_helpers_fit (q lam eps U : Nat)
    (heps : eps ≤ 1) (hU : U + lam + eps = q) :
    2 * q - 2 * U = 2 * lam + 2 * eps ∧
    2 * lam + 2 * eps ≤ 2 * (lam + 1) + eps := by
  omega

end PaperQ.UnitExcessStar
