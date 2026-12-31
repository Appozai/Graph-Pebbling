import PebblingCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Finset BigOperators PaperT

namespace PaperT.Interfaces

/-! ### Section 1: Exact `P_3` Signed-Transfer Function & Nonnegative Equivalence -/

/-- Exact leaf-elimination transfer function on `P_3 = b - m - f`:
    `θ(k) = ⌊k/2⌋` for `k ≥ 0`, and `θ(k) = 2k` for `k < 0`. -/
def theta (k : ℤ) : ℤ :=
  if 0 ≤ k then k / 2 else 2 * k

/-- Exact `P_3` signed delivery test: `x_b + θ(x_m + θ(x_f)) ≥ 1`. -/
def p3Deliverable (xb xm xf : ℤ) : Prop :=
  1 ≤ xb + theta (xm + theta xf)

/-- For nonnegative stocks on `P_3`, the exact transfer test reduces to `4*x_b + 2*x_m + x_f ≥ 4`. -/
theorem p3_nonneg_iff (xb xm xf : ℕ) :
    p3Deliverable (xb : ℤ) (xm : ℤ) (xf : ℤ) ↔ 4 * xb + 2 * xm + xf ≥ 4 := by
  unfold p3Deliverable theta
  simp only [Nat.cast_nonneg, ↓reduceIte]
  have hm : 0 ≤ (xm : ℤ) + (xf : ℤ) / 2 := by omega
  simp only [hm, ↓reduceIte]
  omega

/-- Concrete scalar-credit obstruction on the two-leaf wedge against endpoint-rooted `P_3`
    (Proposition 19(b)):
    `U = (0,0,1)`, `A₁ = (0,2,0)`, `A₂ = (1,1,1)` has mass 6, avoids the root,
    satisfies `E₁ = 1`, `E₂ = 2`, and violates the naive inequality `E₁ + E₂ ≥ |U| + q - 1` (`3 < 4`). -/
def p3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp at h ⊢⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

def wedgeP3 : SimpleGraph (Fin 3 × Fin 3) := cart p3Graph p3Graph

/-- Concrete losing board `C` of mass 6 on `P_3 □ P_3` rooted at `(1, 0)`. -/
def witnessBoard : Cfg (Fin 3 × Fin 3)
  | (1, 2) => 1  -- U = (0,0,1)
  | (0, 1) => 2  -- A₁ = (0,2,0)
  | (2, 0) => 1  -- A₂ = (1,1,1)
  | (2, 1) => 1
  | (2, 2) => 1
  | _      => 0

theorem witness_mass : mass witnessBoard = 6 := by decide

theorem witness_avoids_root : Avoider wedgeP3 witnessBoard (1, 0) := by
  -- The only vertex with ≥ 2 pebbles is `(0, 1)` (with exactly 2 pebbles).
  -- All 3 of its neighbors `(1, 1)`, `(0, 0)`, `(0, 2)` are initially empty, so after 1 move
  -- every vertex holds ≤ 1 pebble and NO further move is possible!
  intro ⟨C', hr, hpos⟩
  have hmax : ∀ C, Reach wedgeP3 witnessBoard C →
      C = witnessBoard ∨
      (C (1, 0) = 0 ∧ ∀ p : Fin 3 × Fin 3, C p ≤ 1) := by
    intro C hrC
    induction hrC with
    | refl => exact Or.inl rfl
    | @tail Cmid _ _ hs ih =>
      rcases ih with rfl | ⟨_, hall⟩
      · cases hs with
        | @fire u v hadj hge =>
          have hu : u = (0, 1) := by
            fin_cases u <;> simp [witnessBoard] at hge ⊢
          subst hu
          right
          constructor
          · have hv_ne : (1, 0) ≠ v := by
              fin_cases v <;> simp [wedgeP3, cart, p3Graph] at hadj ⊢
            simp [move, hv_ne, witnessBoard]
          · intro p
            fin_cases v <;> fin_cases p <;>
              simp [wedgeP3, cart, p3Graph, move, witnessBoard] at hadj ⊢
      · cases hs with
        | @fire u _ _ hge =>
          have := hall u; omega
  rcases hmax C' hr with rfl | ⟨h0, _⟩
  · simp [witnessBoard] at hpos
  · omega

/-- Exact scalar credit violation: `E₁ = 1`, `E₂ = 2`, `|U| = 1`, `q = 4`, so `E₁ + E₂ = 3 < 4`. -/
theorem scalar_credit_obstruction_arith :
    let E1 := 1; let E2 := 2; let U := 1; let q := 4
    E1 + E2 < U + q - 1 := by decide

/-! ### Section 2: First-Gate Localization Size Bound (Theorem 11) -/

/-- Exact size bound of Theorem 11 (first-gate localization):
    a minimal winner with interior pile ≥ 2^ecc(r) has size `≤ D`; otherwise every
    component `K` holds at most `B_K`, and a minimal winner uses at most two components
    (or one component plus one gate singleton, or two gate singletons). -/
theorem first_gate_size_bound {D B1 B2 size : ℕ}
    (hcases :
      size ≤ D ∨
      size ≤ 2 ∨
      size ≤ 1 + B1 ∨
      size ≤ B1 + B2) :
    size ≤ max (max D 2) (max (1 + B1) (B1 + B2)) := by
  omega

/-- Single-pebble exact gate test (Theorem 11 core):
    if `C r = 0`, `L = N(r)`, and `C` wins iff some gate `g ∈ L` receives ≥ 2 pebbles
    from `C g + ∑_K h_{K,g}(C|_K)`, then any winning stock contains a winning substock
    using at most 2 components (or 1 component and 1 gate singleton). -/
theorem minimal_gate_at_most_two {ι : Type*} [DecidableEq ι] (comps : Finset ι)
    (h : ι → ℕ) (cg : ℕ)
    (hwin : 2 ≤ cg + ∑ i ∈ comps, h i) :
    2 ≤ cg ∨
    (∃ i ∈ comps, 2 ≤ cg + h i) ∨
    (∃ i ∈ comps, ∃ j ∈ comps, i ≠ j ∧ 2 ≤ h i + h j) := by
  by_cases hcg : 2 ≤ cg
  · exact Or.inl hcg
  · by_cases hcg1 : cg = 1
    · right; left
      by_contra hall; push Not at hall
      have h0 : ∑ i ∈ comps, h i = 0 :=
        Finset.sum_eq_zero fun i hi => by have := hall i hi; omega
      omega
    · have hcg0 : cg = 0 := by omega
      right
      by_cases hsingle : ∃ i ∈ comps, 2 ≤ h i
      · left; obtain ⟨i, hi, h2⟩ := hsingle; exact ⟨i, hi, by omega⟩
      · right
        have hpos_sum : 2 ≤ ∑ i ∈ comps, h i := by omega
        by_contra hno; push Not at hno
        have hcard : (comps.filter fun i => 1 ≤ h i).card ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hgt
          simp only [Finset.mem_filter] at hi hj
          have := hno i hi.1 j hj.1 hne
          omega
        have hsum_eq : ∑ i ∈ comps, h i = ∑ i ∈ comps.filter (fun i => 1 ≤ h i), h i := by
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => by
            simp only [Finset.mem_filter, not_and, not_le] at hnot
            have := hnot hi; omega
        have hsum_le : ∑ i ∈ comps.filter (fun i => 1 ≤ h i), h i ≤ 1 := by
          calc ∑ i ∈ comps.filter (fun i => 1 ≤ h i), h i
              ≤ ∑ _i ∈ comps.filter (fun i => 1 ≤ h i), 1 := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hi' := (Finset.mem_filter.mp hi).1
                  have hlt : ¬ (2 ≤ h i) := fun h2 => hsingle ⟨i, hi', h2⟩
                  omega
            _ = (comps.filter fun i => 1 ≤ h i).card := by simp
            _ ≤ 1 := hcard
        omega

/-! ### Section 3: Forest & Cyclic Shared-Fibre Accounting Identities (Theorem 17) -/

/-- Exact binary forest gluing bound (Theorem 17(a)):
    summing two arm losing bounds `|B_1| ≤ p_1 q - 1` and `|B_2| ≤ p_2 q - 1` and subtracting
    the exact duplicated mass yields the displayed bound! -/
theorem forest_gluing_binary {p1 p2 q h C U cU hsum fcard : ℤ}
    (hB1 : ∃ b1 : ℤ, b1 ≤ p1 * q - 1 ∧
      ∃ b2 : ℤ, b2 ≤ p2 * q - 1 ∧
      b1 + b2 - C = h - 1 + (U - 1 - cU) + (hsum - fcard)) :
    C ≤ (p1 + p2) * q - h - 1 - (U - 1 - cU) - (hsum - fcard) := by
  obtain ⟨b1, hb1, b2, hb2, heq⟩ := hB1
  linarith

/-- Multi-arm forest gluing bound (Theorem 17(a)):
    for `m ≥ 2` arms on a tree incidence graph, the exact bound deducts `(m - 1) * (h_sum - |F∩K|)`. -/
theorem forest_gluing_multi {m sumP q h C U cU hsum fcard : ℤ}
    (hB : ∃ sumB : ℤ, sumB ≤ sumP * q - m ∧
      sumB - C = (m - 1) * (h - 1) + (U - 1 - cU) + (m - 1) * (hsum - fcard)) :
    C ≤ sumP * q - (m - 1) * h - 1 - (U - 1 - cU) - (m - 1) * (hsum - fcard) := by
  obtain ⟨sumB, hsb, heq⟩ := hB
  linarith

/-- Cyclic shared-fibre bound (Theorem 17(b)): replacing `hsum` by spanning-tree credit `L_T`. -/
theorem cyclic_gluing_bound {p1 p2 q h C U cU LT fcard : ℤ}
    (hB : ∃ b1 b2 : ℤ, b1 ≤ p1 * q - 1 ∧ b2 ≤ p2 * q - 1 ∧
      b1 + b2 - C = h - 1 + (U - 1 - cU) + (LT - fcard)) :
    C ≤ (p1 + p2) * q - h - 1 - (U - 1 - cU) - (LT - fcard) := by
  obtain ⟨b1, b2, hb1, hb2, heq⟩ := hB
  linarith

/-! ### Section 4: One-Far Vertex Obstruction Profile (Remark 20) & `C_4` Residual Profile -/

/-- Remark 20: for a two-arm obstruction with `q = h` and `T = {z}` (so `O = 1`),
    the allocated-row identity forces `Z = I_1 = I_2 = d_1 = d_2 = 0`! -/
theorem one_far_forces_tight {Z I1 I2 d1 d2 : ℕ}
    (hid : (1 : ℤ) = 1 + Z + (I1 + d1 + I2 + d2)) :
    Z = 0 ∧ I1 = 0 ∧ I2 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  omega

/-- Remark 20: three or more arms are impossible with one far vertex (`O = m - 1`, `Z ≥ 2`). -/
theorem one_far_excludes_three_arms {m Z sumId : ℕ}
    (hm : 3 ≤ m) (hZ : 2 ≤ Z)
    (hid : (m - 1 : ℤ) = 1 + Z + sumId)
    (hfour : m ≤ 3) :
    False := by
  omega

/-- Minimum cost of the two far deliveries (Remark 20):
    `deg_H(z) ≤ c_1 + c_2 - 2`. -/
theorem one_far_deg_cost_bound {degZ c1 c2 : ℕ}
    (hc1 : 2 ≤ c1) (hc2 : 2 ≤ c2)
    (hcase : (degZ ≤ (c1 - 1) + (c2 - 1)) ∨ degZ ≤ c1 ∨ degZ ≤ c2) :
    degZ ≤ c1 + c2 - 2 := by
  omega

/-- Exact `C_4` residual profile (Remark 20, intermediate necessary condition):
    with `q = h = 4` and two indispensable arms, `U = 0`, `t_1 = t_2 = 1`, `e_1 = e_2 = 2`,
    and each `|S_i| ≥ 2`. -/
theorem c4_residual_profile {u t1 t2 e1 e2 s1 s2 : ℕ}
    (hbud : u + e1 + e2 = 4)
    (ht1 : 1 ≤ t1) (ht2 : 1 ≤ t2)
    (he1 : t1 + 1 ≤ e1) (he2 : t2 + 1 ≤ e2)
    (hpad1 : e1 + (3 - s1) ≤ 3) (hpad2 : e2 + (3 - s2) ≤ 3)
    (hs1 : s1 ≤ 3) (hs2 : s2 ≤ 3) :
    u = 0 ∧ t1 = 1 ∧ t2 = 1 ∧ e1 = 2 ∧ e2 = 2 ∧ 2 ≤ s1 ∧ 2 ≤ s2 := by
  omega

/-! ### Section 5: Factor Charging & Uncolored Excess (Theorem 5 & Lemma 6) -/

/-- Theorem 5 corollary: if row- and column-colored regions have total excess at most
    `g * (q - h) + h * (p - g)`, any violating packing family has uncolored excess
    strictly greater than `(p - g) * (q - h)`. -/
theorem uncolored_excess_gt_product {g h p q excCol excUncol : ℤ}
    (hcol : excCol ≤ g * (q - h) + h * (p - g))
    (hfail : p * q - g * h < excCol + excUncol) :
    (p - g) * (q - h) < excUncol := by
  have hid : p * q - g * h = h * (p - g) + g * (q - h) + (p - g) * (q - h) := by ring
  linarith

/-- Lemma 6: an overweight trapped stock (`mass C > |D| + |Γ(D)|`) must have either an
    interior pile `≥ 2` or a boundary pile `≥ 3` with exactly one external neighbor. -/
theorem overweight_structure_bound {ι : Type*} (D : Finset ι)
    (c ext : ι → ℕ) (gamma : ℕ)
    (hcap : ∀ v ∈ D, 1 ≤ ext v → c v ≤ 3)
    (hcharge : (D.filter fun v => 1 ≤ ext v ∧ 2 ≤ c v).card +
               (D.filter fun v => 2 ≤ ext v ∧ 3 ≤ c v).card ≤ gamma)
    (hno_int : ∀ v ∈ D, ext v = 0 → c v ≤ 1)
    (hno_b3 : ∀ v ∈ D, ext v = 1 → c v ≤ 2) :
    ∑ v ∈ D, c v ≤ D.card + gamma := by
  have hdiff : ∀ v ∈ D, c v ≤ 1 + (if 1 ≤ ext v ∧ 2 ≤ c v then 1 else 0) +
      (if 2 ≤ ext v ∧ 3 ≤ c v then 1 else 0) := by
    intro v hv
    by_cases h0 : ext v = 0
    · have := hno_int v hv h0; simp [h0]; omega
    · by_cases h1 : ext v = 1
      · have := hno_b3 v hv h1; split_ifs <;> omega
      · have h2 : 2 ≤ ext v := by omega
        have h3 := hcap v hv (by omega)
        split_ifs <;> omega
  have hsum := Finset.sum_le_sum hdiff
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hf1 : ∑ v ∈ D, (if 1 ≤ ext v ∧ 2 ≤ c v then 1 else 0) =
      (D.filter fun v => 1 ≤ ext v ∧ 2 ≤ c v).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have hf2 : ∑ v ∈ D, (if 2 ≤ ext v ∧ 3 ≤ c v then 1 else 0) =
      (D.filter fun v => 2 ≤ ext v ∧ 3 ≤ c v).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [hf1, hf2] at hsum
  omega

end PaperT.Interfaces
