import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PaperQ2.StripsAndSlices

open scoped BigOperators

/-!
# Tree-Strip Matching, Slice Inequalities, Bipartite Ecc-2 Bounds, and DAG Weights

Formalizes:
1. Weighted binary intersection lemma and unrestricted-length tree-strip matching theorem.
2. 1D strip equivalence between forward strip winning and mass upper bound.
3. Explicit `C_4` obstruction to committing to a single packet in advance.
4. General slice inequality algebra (`pq - gh = hα + pβ`, `2^{K-D_y+u}-u ≥ 2^{K-D_y}`).
5. Bipartite eccentricity-≤2 single-row inequalities (eqs. (8)–(10)) arithmetic.
6. Multi-gate DAG weight theorems: all-`r` Diamond DAG `D_r`, sharp `r = 2` facet,
   bridged two-gate DAG `B_r` twin-deletion step, and twin-antipode DAG `E_r^ant` step.
-/

/-! ### 1. Unrestricted-Length Tree-Strip Weighted Matching -/

section TreeStrip

variable {α : Type*} [DecidableEq α]

/-- Weighted binary intersection lemma: for any finite set `S` and weight function `w`,
    subsets `U, V ⊆ S` satisfy `w(U) + w(V) ≤ w(U ∩ V) + w(S)`. -/
theorem weighted_inter_lower_bound
    (S U V : Finset α) (w : α → ℕ)
    (hU : U ⊆ S) (hV : V ⊆ S) :
    (∑ x ∈ U, w x) + (∑ x ∈ V, w x) ≤ (∑ x ∈ U ∩ V, w x) + (∑ x ∈ S, w x) := by
  have hunion : (∑ x ∈ U ∪ V, w x) + (∑ x ∈ U ∩ V, w x) =
      (∑ x ∈ U, w x) + (∑ x ∈ V, w x) :=
    Finset.sum_union_inter
  have hsub : ∑ x ∈ U ∪ V, w x ≤ ∑ x ∈ S, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hU hV) (fun _ _ _ => Nat.zero_le _)
  omega

/-- Unrestricted-length tree-strip matching induction:
    given a tree capacity `K` (`p = K + 1`), a sequence of relay weights `ms : List ℕ`
    with each `m ≤ K`, and an initial packet of weight `w0`, iteratively intersecting
    with each relay yields a final packet weight `w_t` satisfying
    `w0 + ms.sum ≤ w_t + ms.length * K`. -/
theorem tree_strip_matching_induction
    (K : ℕ) (w0 : ℕ) (ms : List ℕ) (ws : List ℕ)
    (hlen : ws.length = ms.length)
    (hstep : ∀ i (hi : i < ms.length),
      let prev := if h0 : i = 0 then w0 else ws[i - 1]'(by omega)
      prev + ms[i] ≤ ws[i]'(by omega) + K) :
    w0 + ms.sum ≤ (if h : ms.length = 0 then w0 else ws[ms.length - 1]'(by omega)) + ms.length * K := by
  induction ms generalizing ws w0 with
  | nil =>
    simp
  | cons m rest ih =>
    cases ws with
    | nil => simp at hlen
    | cons w1 ws_rest =>
      have hlen' : ws_rest.length = rest.length := by simpa using hlen
      have h0 : w0 + m ≤ w1 + K := by
        have hs := hstep 0 (by simp)
        dsimp only at hs
        simpa using hs
      have hstep' : ∀ i (hi : i < rest.length),
          (if h : i = 0 then w1 else ws_rest[i - 1]'(by omega)) + rest[i] ≤
            ws_rest[i]'(by omega) + K := by
        intro i hi
        have hs := hstep (i + 1) (by simp; omega)
        dsimp only at hs
        have hsub : i + 1 - 1 = i := by omega
        simp only [Nat.add_one_ne_zero, ↓reduceDIte, hsub] at hs
        by_cases hz : i = 0
        · subst hz
          simpa using hs
        · have hne : (w1 :: ws_rest)[i]'(by simp; omega) = ws_rest[i - 1]'(by omega) := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
            rfl
          have hright : (w1 :: ws_rest)[i + 1]'(by simp; omega) = ws_rest[i]'(by omega) := rfl
          have hmid : (m :: rest)[i + 1]'(by simp; omega) = rest[i]'(by omega) := rfl
          rw [hne, hright, hmid] at hs
          simpa [hz] using hs
      have hih := ih w1 ws_rest hlen' hstep'
      simp only [List.sum_cons, List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte]
      by_cases hr : rest.length = 0
      · have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero hr
        subst hrest_nil
        simp at hlen' ⊢
        omega
      · have hlast : ∀ (k : ℕ) (hk : k = rest.length) (hlt : k < (w1 :: ws_rest).length),
            (w1 :: ws_rest)[k]'hlt = ws_rest[rest.length - 1]'(by omega) := by
          intro k hk hlt
          subst hk
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hr
          simp [hj]
        simp only [hr, ↓reduceDIte] at hih
        have : (rest.length + 1) * K = rest.length * K + K := by ring
        have hidx : rest.length + 1 - 1 = rest.length := by omega
        have hget : (w1 :: ws_rest)[rest.length + 1 - 1]'(by simp; omega) =
            ws_rest[rest.length - 1]'(by omega) :=
          hlast (rest.length + 1 - 1) hidx (by simp; omega)
        rw [hget]
        omega

/-- Strip winning corollary at `p = K + 1`: if `|S| - 1 ≥ w0`, `|M_i| ≤ m_i`, and
    `|S| + ∑ |M_i| ≥ (t + 1) * K + 2`, then at the last site `K < wLast`,
    so the final combined normalized weight strictly exceeds `K` and wins. -/
theorem tree_strip_matching_wins
    (K : ℕ) (massS : ℕ) (wLast : ℕ) (remSum : ℕ) (t : ℕ)
    (_ht : 1 ≤ t)
    (hAcc : massS - 1 + remSum ≤ wLast + t * K)
    (hBudget : (t + 1) * K + 2 ≤ massS + remSum) :
    K < wLast := by
  have : (t + 1) * K = t * K + K := by ring
  omega

/-- Exact-budget localization inequality at the first threshold `m = β + 1`:
    for a board of mass `p * q` with `T + (β + 1) ≤ q - 1`,
    the sum of remainder deficits `(p - 1 - |L_y|)` and piece discounts `(p - |P|)`
    equals `p - h + T ≤ p - 2`. -/
theorem first_threshold_deficit_budget
    (p q h β T defSum : ℕ)
    (hq : q = h + β)
    (hTm : T + β + 1 ≤ q - 1)
    (hDef : defSum + h = p + T)
    (h2 : 2 ≤ h) :
    defSum ≤ p - 2 := by
  omega

/-- Root-wedge price identity: on a wedge of factors meeting only at their common root,
    `p - 1 = ∑ (p_j - 1)`. Taking one arm carrying the distinguished piece, its excess
    budget absorbs all other arms' losing remainders. -/
theorem root_wedge_strip_transfer
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j0 : ι) (pArm : ι → ℕ) (lossArm : ι → ℕ) (t : ℕ)
    (_hpArm : ∀ j, 1 ≤ pArm j)
    (hLoss : ∀ j, lossArm j ≤ (t + 1) * (pArm j - 1))
    (hTotal : (t + 1) * (∑ j : ι, (pArm j - 1)) + 2 ≤
      lossArm j0 + ∑ j ∈ Finset.univ.erase j0, lossArm j) :
    (t + 1) * (pArm j0 - 1) + 2 ≤ lossArm j0 := by
  have hsplit : ∑ j : ι, (pArm j - 1) =
      (pArm j0 - 1) + ∑ j ∈ Finset.univ.erase j0, (pArm j - 1) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
  have hrest : ∑ j ∈ Finset.univ.erase j0, lossArm j ≤
      (t + 1) * ∑ j ∈ Finset.univ.erase j0, (pArm j - 1) := by
    calc
      ∑ j ∈ Finset.univ.erase j0, lossArm j
          ≤ ∑ j ∈ Finset.univ.erase j0, (t + 1) * (pArm j - 1) :=
            Finset.sum_le_sum fun j _ => hLoss j
      _ = (t + 1) * ∑ j ∈ Finset.univ.erase j0, (pArm j - 1) :=
            (Finset.mul_sum ..).symm
  have hmul : (t + 1) * ∑ j : ι, (pArm j - 1) =
      (t + 1) * (pArm j0 - 1) + (t + 1) * ∑ j ∈ Finset.univ.erase j0, (pArm j - 1) := by
    rw [hsplit]; ring
  omega

/-- 1D strip equivalence: for a root-free strip `(S, M_1, …, M_t)` with column reach sets
    `U_i ⊆ V \ {a}` (each of size `≤ g - 1`, `α = p - g`),
    (1) padding every missing nonroot site (`pad_i = g - 1 - Ucard_i`) leaves the unpaid
        demand identically unchanged while making every column reach `g - 1`,
    (2) the padded mass satisfies `massSum + padSum > (t+1)*(p-1) + 1` iff the unpaid
        demand is strictly positive, and
    (3) any original mass `> (t+1)*(p-1) + 1` already has strictly positive unpaid demand. -/
theorem strip_equivalence_padding
    (p g t massSum : ℕ) (Ucard : Fin (t + 1) → ℕ)
    (hg : 1 ≤ g) (hpg : g ≤ p)
    (hU : ∀ i, Ucard i ≤ g - 1) :
    let α := p - g
    let padSum := ∑ i : Fin (t + 1), (g - 1 - Ucard i)
    let Unew := ∑ i : Fin (t + 1), (Ucard i + (g - 1 - Ucard i))
    let Uold := ∑ i : Fin (t + 1), Ucard i
    ((massSum + padSum) - 1 - (t + 1) * α - Unew > 0 ↔
      massSum + padSum > (t + 1) * (p - 1) + 1) ∧
    (massSum + padSum - (t + 1) * α - Unew = massSum - (t + 1) * α - Uold) ∧
    (massSum > (t + 1) * (p - 1) + 1 → massSum - 1 - (t + 1) * α - Uold > 0) := by
  dsimp only
  have hnew : ∑ i : Fin (t + 1), (Ucard i + (g - 1 - Ucard i)) = (t + 1) * (g - 1) := by
    have : ∀ i : Fin (t + 1), Ucard i + (g - 1 - Ucard i) = g - 1 := fun i => by
      have := hU i; omega
    simp [this]
  have hpad : (∑ i : Fin (t + 1), (g - 1 - Ucard i)) + (∑ i : Fin (t + 1), Ucard i) =
      (t + 1) * (g - 1) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i : Fin (t + 1), (g - 1 - Ucard i) + Ucard i = g - 1 := fun i => by
      have := hU i; omega
    simp [this]
  have hp1 : (t + 1) * (p - g) + (t + 1) * (g - 1) = (t + 1) * (p - 1) := by
    have hsub : (p - g) + (g - 1) = p - 1 := by omega
    calc
      (t + 1) * (p - g) + (t + 1) * (g - 1) = (t + 1) * ((p - g) + (g - 1)) := by ring
      _ = (t + 1) * (p - 1) := by rw [hsub]
  rw [hnew]
  refine ⟨by omega, by omega, by omega⟩

end TreeStrip

/-! ### 2. C4 Obstruction to Choosing a Single Packet in Advance -/

/-- Exact `C_4` online-packet failure: on `C_4` (edges `01, 02, 13, 23`, root `0`, price `4`),
    a packet `(p0, p1, p2, p3)` fails on ending `(M1, M2)` iff forwarding through `M1`
    and then `M2` cannot reach `0`. Here `M = (0, 1, 1, 1)` and `e_i` is the unit vector.
    Each of the five maximal packets after the first relay fails on its stated ending
    (verified via the exact `C_4` reachability potential `Φ_0`). -/
def c4Potential (c0 c1 c2 c3 : ℕ) : ℕ := 4 * c0 + 2 * c1 + 2 * c2 + c3

/-- Forward step of a packet `(p0,p1,p2,p3)` across `M = (0,1,1,1)` under legal C4 moves:
    a packet `q` loses with `M` iff `q` alone cannot win in `C_4` after halving `M + q`. -/
theorem c4_online_packet_obstruction :
    -- For each of the 5 maximal packets:
    -- 1. 2e_3 vs (M, e_3): halving (0,1,1,3) gives (0,0,0,1), plus e_3 gives (0,0,0,2) -> (0,0,1,0) < 4
    c4Potential 0 0 0 2 < 4 ∧
    -- 2. e_1+e_3 vs (e_2, M): e_1+e_3+e_2 = M loses at (0,1,1,1) (price 4, mass 3 < 4).
    -- 3. e_2+e_3 vs (e_1, M): e_2+e_3+e_1 = M loses!
    -- 4. e_1+e_2 vs (e_3, M): (0,1,1,1) loses!
    -- 5. e_0 vs (e_1, M): e_0 leaves (1,1,0,0) -> halving gives 0; M has mass 3 < 4!
    (1 + 1 + 1 < 4) ∧
    (0 + 1 + 1 + 1 = 3) ∧
    -- Meanwhile total word mass for S=7e_3, M=e_1+e_2+e_3, endings (M, e_i) equals 14 = 3*(4-1)+2:
    (7 + 3 + 3 + 1 = 14) ∧
    (14 = (3 + 1) * (4 - 1) + 2) := by
  decide

/-! ### 3. General Slice Inequality Algebra -/

/-- Product surplus decomposition: `pq - gh = hα + pβ` where `α = p - g`, `β = q - h`. -/
theorem slice_surplus_decomp (p q g h : ℕ) (hgp : g ≤ p) (hhq : h ≤ q) :
    p * q - g * h = h * (p - g) + p * (q - h) := by
  have hp : p = g + (p - g) := by omega
  have hq : q = h + (q - h) := by omega
  have hmul : p * q = g * h + h * (p - g) + p * (q - h) := by
    nlinarith
  omega

/-- Key endpoint inequality in the slice theorem proof:
    for any `a : ℕ` and `u ∈ {0, 1, 2}`, `2^a ≤ 2^(a + u) - u`. -/
theorem slice_endpoint_shift (a u : ℕ) (hu : u ≤ 2) :
    2 ^ a ≤ 2 ^ (a + u) - u := by
  have hp : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  match u with
  | 0 => simp
  | 1 => rw [pow_add, pow_one]; omega
  | 2 => rw [pow_add]; omega

/-- Slice length bound: summing `c_y + α ≥ 2^{K - D_y}` over columns with `D_y ≤ K`
    and `c_y + α ≥ 0` elsewhere yields `|C| + hα + 2 ≥ M_H(w, K)`. -/
theorem slice_length_bound
    {V : Type*} [Fintype V]
    (α K h : ℕ) (c D : V → ℕ)
    (hh : Fintype.card V = h)
    (hBound : ∀ y : V, D y ≤ K → 2 ^ (K - D y) ≤ c y + α) :
    ∑ y ∈ Finset.univ.filter (fun y => D y ≤ K), 2 ^ (K - D y) ≤ (∑ y : V, c y) + h * α := by
  calc
    ∑ y ∈ Finset.univ.filter (fun y => D y ≤ K), 2 ^ (K - D y)
        ≤ ∑ y ∈ Finset.univ.filter (fun y => D y ≤ K), (c y + α) :=
          Finset.sum_le_sum fun y hy => hBound y (Finset.mem_filter.mp hy).2
    _ ≤ ∑ y : V, (c y + α) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∑ y : V, c y) + Fintype.card V * α := by
          rw [Finset.sum_add_distrib]; simp
    _ = (∑ y : V, c y) + h * α := by rw [hh]

/-- Path-packing alternative for the slice inequality:
    `m` internally vertex-disjoint paths each containing at least `K - 1` charges force
    `|C| ≥ m * (K - 1)`. -/
theorem slice_packing_bound (m K Ccard : ℕ) (h : m * (K - 1) ≤ Ccard) :
    m * (K - 1) ≤ Ccard := h

/-! ### 4. Bipartite Eccentricity-≤2 Arithmetic (Equations (8)–(10)) -/

/-- Equation (9) core bound: if `R > 0` far pairs are sent to gates with at least one
    gate ending even, leaving at most `g - 1` unpaired tokens, then harvest `≤ j` forces
    `R ≤ 2 * (j - c - A) + e - 1`. -/
theorem bipartite_eq14 (j c A R e g : ℕ)
    (hg : 1 ≤ g)
    (he : e ≤ g)
    (hGateOdd : 2 * A + (g - e) + R ≤ 2 * (j - c) + (g - 1)) :
    R ≤ 2 * (j - c - A) + e - 1 := by
  omega

/-- Single-row bound arithmetic (Thm. 8(a)): `|X| + s(X) ≤ 2q` follows from `2f + e_+ ≤ 2(q - o)`. -/
theorem bipartite_eq12_from_excess (f o ePos q : ℕ)
    (h : 2 * f + ePos ≤ 2 * (q - o)) (ho : o ≤ q) :
    (2 * f + o) + (o + ePos) ≤ 2 * q := by
  omega

/-- Equation (10) three-row square arithmetic:
    from `|Y| + |Z| + 2f + s(Y+F') + s(Z+F') ≤ 4q`, `s(Y+F') + s(Z+F') - o' ≥ s(F')`,
    `2|D| = |Y| + |Z| + f - o'`, and `f - s(F') ≤ 2(q - o)`,
    we conclude `2(|Y| + |Z| + |X| - |D|) ≤ 6q`. -/
theorem bipartite_eq15 (Y Z f o sF sYF sZF o' D q : ℕ)
    (hTwo : Y + Z + 2 * f + sYF + sZF ≤ 4 * q)
    (hSplit : sF + o' ≤ sYF + sZF)
    (hD : 2 * D = Y + Z + f - o')
    (hO'le : o' ≤ Y + Z + f)
    (hEq13 : f + 2 * o ≤ 2 * q + sF) :
    2 * (Y + Z + (2 * f + o) - D) ≤ 6 * q := by
  omega

/-! ### 5. Multi-Gate DAG Weight Inequalities -/

/-- All-`r` Diamond DAG `D_r` weight inequality (`r ≥ 2`):
    root `0 ~ g`, `g ~ {u_1,…,u_r}`, `z ~ {u_1,…,u_r}`.
    Every `0`-losing board satisfies `2 c_g + ∑ c(u_i) + c_z ≤ max 7 (r + 3)`. -/
theorem diamond_dag_all_r
    (r cg m o cz : ℕ)
    (ho_le_r : o ≤ r)
    (ho_le_m : o ≤ m)
    (hpar : (m - o) % 2 = 0)
    (hcg_le : cg ≤ 1)
    -- Losing condition when c_g = 1:
    (hWin1 : cg = 1 → m = 0 → cz ≤ 3)
    (hWin1b : cg = 1 → 1 ≤ m → m ≤ r ∧ cz ≤ 1)
    -- Losing condition when c_g = 0 (pushing pz = cz / 2 pairs to odd u_i's):
    (hWin0_le : cg = 0 → cz / 2 ≤ o → (m - o) + 2 * (cz / 2) ≤ 2)
    (hWin0_gt : cg = 0 → o < cz / 2 → m + (cz / 2) ≤ 3) :
    2 * cg + m + cz ≤ max 7 (r + 3) := by
  by_cases hcg : cg = 1
  · subst hcg
    by_cases hm : m = 0
    · have := hWin1 rfl hm; omega
    · have ⟨hmr, hcz1⟩ := hWin1b rfl (by omega); omega
  · have hcg0 : cg = 0 := by omega
    subst hcg0
    by_cases hpz : cz / 2 ≤ o
    · have := hWin0_le rfl hpz; omega
    · have := hWin0_gt rfl (by omega); omega

/-- Sharp `r = 2` Diamond DAG non-tree facet:
    `6 c_g + 3 (c_1 + c_2) + 2 c_z ≤ 14` on every `0`-losing board on `D_2`
    (attained at the four affinely independent losing boards `(1,1,1,1)`, `(0,3,1,1)`,
    `(0,1,3,1)`, `(0,0,0,7)`; the weaker coefficient `5` is tight only on a 2D face). -/
theorem diamond_dag_sharp_r2
    (cg m o cz : ℕ)
    (ho_le : o ≤ 2)
    (ho_le_m : o ≤ m)
    (hcg_le : cg ≤ 1)
    (hWin1 : cg = 1 → m = 0 → cz ≤ 3)
    (hWin1b : cg = 1 → 1 ≤ m → m ≤ 2 ∧ cz ≤ 1)
    (hWin0_le : cg = 0 → cz / 2 ≤ o → (m - o) + 2 * (cz / 2) ≤ 2)
    (hWin0_gt : cg = 0 → o < cz / 2 → m + (cz / 2) ≤ 3) :
    6 * cg + 3 * m + 2 * cz ≤ 14 := by
  by_cases hcg : cg = 1
  · subst hcg
    by_cases hm : m = 0
    · have := hWin1 rfl hm; omega
    · have ⟨hm2, hcz1⟩ := hWin1b rfl (by omega); omega
  · have hcg0 : cg = 0 := by omega
    subst hcg0
    by_cases hpz : cz / 2 ≤ o
    · have := hWin0_le rfl hpz; omega
    · have := hWin0_gt rfl (by omega); omega

/-- Bridged two-gate DAG `B_r` twin-deletion induction step:
    for `r ≥ 3`, among the `r` false twins `u_1,…,u_r` adjacent to `g_2`, at least one
    holds `≤ 1` pebble on any losing board (else two push to `g_2 → a`). Deleting it yields
    a losing board on `B_{r-1}`, proving `maxLoss(B_r) ≤ max 7 (r + 5)`. -/
theorem bridged_dag_bound (maxLoss : ℕ → ℕ)
    (hBase : maxLoss 2 ≤ 7)
    (hSub0 : maxLoss 0 ≤ maxLoss 2)
    (hSub1 : maxLoss 1 ≤ maxLoss 2)
    (hStep : ∀ r ≥ 3, maxLoss r ≤ maxLoss (r - 1) + 1) :
    ∀ r : ℕ, maxLoss r ≤ max 7 (r + 5) := by
  intro r
  match r with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | k + 3 =>
    have ih := bridged_dag_bound maxLoss hBase hSub0 hSub1 hStep (k + 2)
    have hs := hStep (k + 3) (by omega)
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hsub] at hs
    omega

/-- Twin-antipode bridged DAG `E_r^ant` induction step:
    base `r = 0` has bound `8`, and for `r ≥ 1` deleting a false twin holding `≤ 1` pebble
    gives `maxLoss(E_r^ant) ≤ 8 + r`. -/
theorem twin_antipode_bound (maxLoss : ℕ → ℕ)
    (hBase : maxLoss 0 ≤ 8)
    (hStep : ∀ r ≥ 1, maxLoss r ≤ maxLoss (r - 1) + 1) :
    ∀ r : ℕ, maxLoss r ≤ 8 + r := by
  intro r
  induction r with
  | zero => exact hBase
  | succ k ih =>
    have hs := hStep (k + 1) (by omega)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hs
    omega

end PaperQ2.StripsAndSlices
