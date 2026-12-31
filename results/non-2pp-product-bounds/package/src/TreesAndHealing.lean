import Core

namespace PaperS

open scoped BigOperators

/-! ### Part 1: Rooted trees and the All-Leaves Tree Identity -/

inductive RTree : Type
  | node (children : List RTree) : RTree

namespace RTree

def isLeaf : RTree → Bool
  | node [] => true
  | node (_ :: _) => false

def size : RTree → ℕ
  | node cs => 1 + (cs.map size).sum

def leafCount : RTree → ℕ
  | node cs => (cs.map (fun c => if c.isLeaf then 1 else c.leafCount)).sum

def pruneLeaves : RTree → RTree
  | node cs => node (cs.filterMap fun c => if c.isLeaf then none else some c.pruneLeaves)

private def extendChild : List ℕ → List ℕ
  | [] => [1]
  | l :: ls => (l + 1) :: ls

private def moveMaxFirst : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    match moveMaxFirst xs with
    | [] => [x]
    | m :: ms => if x ≥ m then x :: m :: ms else m :: x :: ms

/-- Lengths of a greedy maximal edge-disjoint path partition of a rooted tree,
with a longest root-to-leaf path placed first. Every child edge extends that
child's longest path by `1` (or starts `[1]` for a leaf child). -/
def pathLengths : RTree → List ℕ
  | node cs => moveMaxFirst (cs.map (fun c => extendChild (pathLengths c))).flatten

/-- Exact rooted pebbling price of a rooted tree from its greedy path partition:
`π(T, b) = 1 + ∑ (2^ℓ - 1)`. -/
def pathExcess : List ℕ → ℕ
  | [] => 0
  | l :: ls => (2 ^ l - 1) + pathExcess ls

def pebPrice (t : RTree) : ℕ := 1 + pathExcess t.pathLengths

-- Regression tests for branching and unbalanced rooted trees.
private def starTree (n : ℕ) : RTree := node (List.replicate n (node []))

example : (starTree 2).pathLengths = [1, 1] := by
  simp [starTree, List.replicate_succ, pathLengths, extendChild, moveMaxFirst]
example : (starTree 2).pebPrice = 3 := by
  simp [starTree, List.replicate_succ, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst]
example : (starTree 3).pebPrice = 4 := by
  simp [starTree, List.replicate_succ, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst]
example : (starTree 4).pebPrice = 5 := by
  simp [starTree, List.replicate_succ, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst]
example : (starTree 2).pebPrice = 2 * (starTree 2).pruneLeaves.pebPrice + (starTree 2).leafCount - 1 := by
  simp [starTree, List.replicate_succ, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst, pruneLeaves, isLeaf, leafCount]

-- Unbalanced tree: root with child of height 1 (one leaf) and a direct leaf child.
private def unbalancedTree1 : RTree := node [node [node []], node []]
example : unbalancedTree1.pathLengths = [2, 1] := by
  simp [unbalancedTree1, pathLengths, extendChild, moveMaxFirst]
example : unbalancedTree1.pebPrice = 5 := by
  simp [unbalancedTree1, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst]
example : unbalancedTree1.pebPrice = 2 * unbalancedTree1.pruneLeaves.pebPrice + unbalancedTree1.leafCount - 1 := by
  simp [unbalancedTree1, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst, pruneLeaves, isLeaf, leafCount]

-- Root with two height-1 branches (each with one leaf): price 7, pruned K_{1,2} has price 3.
private def twoBranchTree : RTree := node [node [node []], node [node []]]
example : twoBranchTree.pathLengths = [2, 2] := by
  simp [twoBranchTree, pathLengths, extendChild, moveMaxFirst]
example : twoBranchTree.pebPrice = 7 := by
  simp [twoBranchTree, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst]
example : twoBranchTree.pebPrice = 2 * twoBranchTree.pruneLeaves.pebPrice + twoBranchTree.leafCount - 1 := by
  simp [twoBranchTree, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst, pruneLeaves, isLeaf, leafCount]

-- Deeper unbalanced tree: root with (child having a leaf and a height-1 child) plus a leaf.
private def unbalancedTree2 : RTree := node [node [node [], node [node []]], node []]
example : unbalancedTree2.pathLengths = [3, 1, 1] := by
  simp [unbalancedTree2, pathLengths, extendChild, moveMaxFirst]
example : unbalancedTree2.pebPrice = 10 := by
  simp [unbalancedTree2, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst]
example : unbalancedTree2.pebPrice = 2 * unbalancedTree2.pruneLeaves.pebPrice + unbalancedTree2.leafCount - 1 := by
  simp [unbalancedTree2, pebPrice, pathExcess, pathLengths, extendChild, moveMaxFirst, pruneLeaves, isLeaf, leafCount]

/-- Rooted tree path-partition invariants (`(longest, rest)`). -/
def pebWeight : ℕ × List ℕ → ℕ
  | (h, rs) => 1 + (2 ^ h - 1) + pathExcess rs

lemma pathExcess_append (a b : List ℕ) :
    pathExcess (a ++ b) = pathExcess a + pathExcess b := by
  induction a with
  | nil => simp [pathExcess]
  | cons l ls ih => simp [pathExcess, ih]; omega

lemma pebWeight_eq_sum_two_sub_one (h : ℕ) (rs : List ℕ) :
    pebWeight (h, rs) = 2 ^ h + pathExcess rs := by
  simp [pebWeight]
  have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

lemma pebWeight_inc_all (h : ℕ) (rs : List ℕ) :
    pebWeight (h + 1, rs.map (· + 1)) = 2 * pebWeight (h, rs) + rs.length := by
  have hmap : ∀ l : List ℕ, pathExcess (l.map (· + 1)) = 2 * pathExcess l + l.length := by
    intro l
    induction l with
    | nil => simp [pathExcess]
    | cons a as ih =>
      simp only [List.map_cons, pathExcess, List.length_cons, ih]
      have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
  rw [pebWeight_eq_sum_two_sub_one, pebWeight_eq_sum_two_sub_one, hmap]
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  rw [hpow]
  omega

/-- Path-list arithmetic identity corresponding to Theorem 7(a):
given any list `starPaths` of length `≤ totalLeaves`, incrementing each entry by `1`
and appending `totalLeaves - starPaths.length` ones yields `2 * starPrice + totalLeaves - 1`.
(The graph-level partition transformation on `T` and `T*` is proved in the manuscript.) -/
theorem all_leaves_tree_identity (starPaths : List ℕ) (totalLeaves : ℕ)
    (hs : starPaths.length ≤ totalLeaves) :
    let starPrice := 1 + pathExcess starPaths
    let fullPaths := starPaths.map (· + 1) ++ List.replicate (totalLeaves - starPaths.length) 1
    let fullPrice := 1 + pathExcess fullPaths
    fullPrice = 2 * starPrice + totalLeaves - 1 := by
  have hmap : ∀ l : List ℕ, pathExcess (l.map (· + 1)) = 2 * pathExcess l + l.length := by
    intro l
    induction l with
    | nil => simp [pathExcess]
    | cons a as ih =>
      simp only [List.map_cons, pathExcess, List.length_cons, ih]
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
  have hrep : ∀ k : ℕ, pathExcess (List.replicate k 1) = k := by
    intro k
    induction k with
    | zero => simp [pathExcess]
    | succ k ih => simp [List.replicate_succ, pathExcess, ih]; omega
  dsimp only
  rw [pathExcess_append, hmap, hrep]
  omega

/-- Scalar arithmetic inequality `2^(ℓ+2) - 1 + (m - 1) ≥ 2^ℓ - 1 + (m + 2)` for `m, ℓ ≥ 1`.
(The graph-level leaf-pruning theorem, Theorem 7(b)(i), is proved in the manuscript.) -/
theorem branch1_drop_ge (m : ℕ) (hm : 1 ≤ m) (ell : ℕ) (hell : 1 ≤ ell) :
    (2 ^ (ell + 2) - 1) + (m - 1) ≥ (2 ^ ell - 1) + (m + 2) := by
  have h1 : 1 ≤ 2 ^ ell := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ ell := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) hell
  have h4 : 2 ^ (ell + 2) = 4 * 2 ^ ell := by ring
  omega

/-- Path-list arithmetic identity for appending `s0` ones to `starPaths`.
(The graph-level attachment theorem, Theorem 7(b)(ii), is proved in the manuscript.) -/
theorem branch2_price_eq (starPaths : List ℕ) (s0 : ℕ) :
    1 + pathExcess (starPaths ++ List.replicate s0 1) = (1 + pathExcess starPaths) + s0 := by
  have hrep : ∀ k : ℕ, pathExcess (List.replicate k 1) = k := by
    intro k
    induction k with
    | zero => simp [pathExcess]
    | succ k ih => simp [List.replicate_succ, pathExcess, ih]; omega
  rw [pathExcess_append, hrep]
  omega

/-- Exact arithmetic step of the Strong-2PP All-Trees Theorem (Theorem 7(d)):
given `π(T, b) = 2 π(T*, b) + |L(T)| - 1`, the inductive leaf-collapse bound yields `p(π(T, b) - 1)`. -/
theorem strong2pp_tree_induction_step (p starPrice leafCount starBound leafSum : ℕ)
    (hstarPrice : 1 ≤ starPrice)
    (hfull : p * (starPrice - 1) ≥ starBound)
    (hleaf : leafSum ≤ p * (starPrice - 1 + leafCount)) :
    starBound + leafSum ≤ p * (2 * starPrice + leafCount - 2) := by
  have hlin : starPrice - 1 + (starPrice - 1 + leafCount) = 2 * starPrice + leafCount - 2 := by
    omega
  calc starBound + leafSum
      ≤ p * (starPrice - 1) + p * (starPrice - 1 + leafCount) := Nat.add_le_add hfull hleaf
    _ = p * (starPrice - 1 + (starPrice - 1 + leafCount)) := (Nat.mul_add _ _ _).symm
    _ = p * (2 * starPrice + leafCount - 2) := by rw [hlin]

end RTree

/-! ### Part 2: Universal `(S-O2PP)` □ K₂ Lift (Theorem 9(a)) -/

section StrongOdd2PPLift

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem strongOdd2PP_k2_price {G : SimpleGraph V} {a : V} {p : ℕ}
    (hcard : Fintype.card V ≤ p)
    (hprice : SolvesPrice G a p)
    (hs : StrongOdd2PP G a p) :
    SolvesPrice (cartProd G K2) (a, 0) (2 * p) := by
  intro C hC
  let A := slice0 C
  let B := slice1 C
  have hAB : C = pairCfg A B := (pairCfg_slices C).symm
  rw [hAB]
  have hmass : 2 * p ≤ mass A + mass B := by
    rw [hAB, mass_pairCfg] at hC; exact hC
  by_cases hA : p ≤ mass A
  · obtain ⟨A', hm, hr⟩ := hprice A hA
    exact ⟨pairCfg A' B, moves_pairCfg_left B hm, by simp [pairCfg, hr]⟩
  · push_neg at hA
    let k := p - mass A
    have hk : 1 ≤ k := by omega
    by_cases hY : k ≤ floorHalfMass B
    · obtain ⟨E, hEle, hEeven, hEmass⟩ := exists_even_sub_of_le B k hY
      have hm_cross := moves_cross_even_sub G A B E hEle hEeven
      have hfl : mass (floorHalf E) = k := by
        have := two_mul_floorHalf_add_odd E
        have hodd0 : oddCount E = 0 := by
          refine Finset.sum_eq_zero fun v _ => by have := hEeven v; omega
        have hfl_eq : floorHalfMass E = mass (floorHalf E) := rfl
        omega
      have hA' : p ≤ mass (addCfg A (floorHalf E)) := by
        rw [mass_addCfg, hfl]; omega
      obtain ⟨A', hmA, hr⟩ := hprice _ hA'
      exact ⟨pairCfg A' (subCfg B E), moves_trans hm_cross (moves_pairCfg_left _ hmA),
        by simp [pairCfg, hr]⟩
    · push_neg at hY
      have hB_eq := two_mul_floorHalf_add_odd B
      have hosc : 2 * p + 1 ≤ oddScore B := by
        dsimp [oddScore]; omega
      have hB2 : Delivers G a 2 B := hs 1 le_rfl B hosc
      exact delivers_cross_k2 (t := 1) hB2

theorem strongOdd2PP_cartProd_K2 {G : SimpleGraph V} {a : V} {p : ℕ}
    (hcard : Fintype.card V ≤ p)
    (hprice : SolvesPrice G a p)
    (hs : StrongOdd2PP G a p) :
    StrongOdd2PP (cartProd G K2) (a, 0) (2 * p) := by
  intro t ht C hC
  let A := oddize (slice0 C)
  let B := oddize (slice1 C)
  have hle : leCfg (pairCfg A B) C := by
    rw [← pairCfg_slices C]
    exact pairCfg_le (oddize_le _) (oddize_le _)
  have hceil : 2 * ceilHalfMass (pairCfg A B) = oddScore C := by
    rw [oddScore_eq_two_mul_ceilHalf, ← pairCfg_slices C, ceilHalfMass_pairCfg,
        ceilHalfMass_pairCfg, ceilHalfMass_oddize, ceilHalfMass_oddize]
  have hodd_pair : oddScore A + oddScore B ≥ (t + 1) * (2 * p) + 1 := by
    have : oddScore (pairCfg A B) = oddScore A + oddScore B := oddScore_pairCfg A B
    rw [oddScore_eq_two_mul_ceilHalf, hceil] at this
    omega
  refine delivers_mono_cfg hle ?_
  by_cases hAt : t + 1 ≤ mass A ∧ False
  · exact hAt.2.elim
  -- Compute maximal integer r ≤ t with Delivers G a r A
  classical
  have hex : ∃ r : ℕ, r ≤ t + 1 ∧ Delivers G a r A := ⟨0, Nat.zero_le _, delivers_zero G a A⟩
  by_cases hwin : Delivers G a (t + 1) A
  · obtain ⟨A', hm, hr⟩ := hwin
    exact ⟨pairCfg A' B, moves_pairCfg_left B hm, by simp [pairCfg, hr]⟩
  · -- Pick maximal r with Delivers G a r A, so r ≤ t and ¬ Delivers G a (r+1) A
    let r := Nat.find (show ∃ m, ¬ Delivers G a (m + 1) A from ⟨t, hwin⟩)
    have hnot_r1 : ¬ Delivers G a (r + 1) A := Nat.find_spec (show ∃ m, ¬ Delivers G a (m + 1) A from ⟨t, hwin⟩)
    have hr_le : r ≤ t := Nat.find_min' _ hwin
    have hdel_r : Delivers G a r A := by
      cases hr : r with
      | zero => exact delivers_zero G a A
      | succ r' =>
        have hlt : r' < Nat.find (show ∃ m, ¬ Delivers G a (m + 1) A from ⟨t, hwin⟩) := by omega
        have := Nat.find_min _ hlt
        push_neg at this
        exact this
    by_cases hr_pos : 1 ≤ r
    · have hAbnd : oddScore A ≤ (r + 1) * p := by
        rw [oddScore_eq_two_mul_ceilHalf]
        exact strongOdd2PP_ceil_bound hs hr_pos hnot_r1
      have hBsc : (2 * (t + 1 - r)) * p + 1 ≤ oddScore B := by
        have h1 : (t + 1) * (2 * p) = (2 * t + 2) * p := by ring
        have h2 : (r + 1) * p + 2 * (t + 1 - r) * p ≤ (2 * t + 2) * p := by
          have hlin : (r + 1) + 2 * (t + 1 - r) ≤ 2 * t + 2 := by omega
          calc (r + 1) * p + 2 * (t + 1 - r) * p
              = ((r + 1) + 2 * (t + 1 - r)) * p := (Nat.add_mul _ _ _).symm
            _ ≤ (2 * t + 2) * p := Nat.mul_le_mul_right p hlin
        omega
      have hs' : 1 ≤ 2 * (t + 1 - r) - 1 := by omega
      have hBdel : Delivers G a (2 * (t + 1 - r)) B := by
        have h := hs (2 * (t + 1 - r) - 1) hs' B (by
          have : 2 * (t + 1 - r) - 1 + 1 = 2 * (t + 1 - r) := by omega
          rwa [this])
        have : 2 * (t + 1 - r) - 1 + 1 = 2 * (t + 1 - r) := by omega
        rwa [this] at h
      have hboth := delivers_cart_pair_both hdel_r hBdel
      exact delivers_mono_target (by omega) hboth
    · -- Case r = 0: A loses at 1, so mass A ≤ p - 1; push k = p - mass A pairs from B to A!
      have hr0 : r = 0 := by omega
      have hA_lose : ¬ Delivers G a 1 A := by simpa [hr0] using hnot_r1
      have hA_mass : mass A + 1 ≤ p := by
        by_contra hlt; push_neg at hlt
        exact hA_lose (hprice A (by omega))
      let k := p - mass A
      have hk_pos : 1 ≤ k := by omega
      have hA_odd : oddCount A = supportCount A ∧ oddScore A = 2 * ceilHalfMass A := by
        have h := mass_odd_eq_two_ceil_sub_odd (oddize_odd_or_zero (slice0 C))
        exact ⟨h.1, oddScore_eq_two_mul_ceilHalf A⟩
      have hA_sc : oddScore A ≤ 2 * mass A := by
        have := oddCount_le_supportCount A
        have := supportCount_le_card A
        dsimp [oddScore]
        have hle_m : ∀ v : V, A v % 2 ≤ A v := fun v => by omega
        have hsum : oddCount A ≤ mass A := Finset.sum_le_sum fun v _ => hle_m v
        omega
      have hB_odd : oddCount B ≤ p := le_trans (oddCount_le_card B) hcard
      have hB_eq := two_mul_floorHalf_add_odd B
      have hk_le_floor : k ≤ floorHalfMass B := by
        dsimp [oddScore] at hodd_pair hA_sc
        have hlin : (t + 1) * (2 * p) ≥ 4 * p := by
          have : 2 ≤ t + 1 := by omega
          calc (t + 1) * (2 * p) ≥ 2 * (2 * p) := Nat.mul_le_mul_right _ this
            _ = 4 * p := by ring
        omega
      obtain ⟨E, hEle, hEeven, hEmass⟩ := exists_even_sub_of_le B k hk_le_floor
      have hfl_E : mass (floorHalf E) = k := by
        have h1 := two_mul_floorHalf_add_odd E
        have h0 : oddCount E = 0 := Finset.sum_eq_zero fun v _ => by have := hEeven v; omega
        have h2 : floorHalfMass E = mass (floorHalf E) := rfl
        omega
      have hm_cross := moves_cross_even_sub G A B E hEle hEeven
      have hA'_del : Delivers G a 1 (addCfg A (floorHalf E)) :=
        hprice _ (by rw [mass_addCfg, hfl_E]; omega)
      have hB'_odd : oddCount (subCfg B E) = oddCount B := oddCount_sub_even hEle hEeven
      have hB'_mass : mass (subCfg B E) + 2 * k = mass B := by
        rw [← hEmass]; exact mass_subCfg_of_le hEle
      have hB'_sc : (2 * t) * p + 1 ≤ oddScore (subCfg B E) := by
        dsimp [oddScore] at hodd_pair hA_sc ⊢
        rw [hB'_odd]
        have hlin : (t + 1) * (2 * p) = (2 * t) * p + 2 * p := by ring
        omega
      have hs' : 1 ≤ 2 * t - 1 := by omega
      have hB'_del : Delivers G a (2 * t) (subCfg B E) := by
        have heq : 2 * t - 1 + 1 = 2 * t := by omega
        have h := hs (2 * t - 1) hs' (subCfg B E) (by rwa [heq])
        rwa [heq] at h
      refine delivers_of_move hm_cross ?_
      have hboth := delivers_cart_pair_both hA'_del hB'_del
      exact delivers_mono_target (by omega) hboth

end StrongOdd2PPLift

/-! ### Part 3: Wedge Sum & Complete `(T-O2PP)` Recursive Universe (Theorem 9(b)) -/

section TO2PPUniverse

/-- Root-empty restriction predicate: slice at `b` is identically zero. -/
def RootEmpty {V W : Type*} (b : W) (D : Config (V × W)) : Prop :=
  ∀ u : V, D (u, b) = 0

/-- Wedge sum of two rooted graphs `(H₁, b₁)` and `(H₂, b₂)` identifying `b₁` and `b₂` as `none`. -/
def wedgeGraph {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (b₁ : W₁)
    (H₂ : SimpleGraph W₂) (b₂ : W₂) :
    SimpleGraph (Option ({v : W₁ // v ≠ b₁} ⊕ {v : W₂ // v ≠ b₂})) where
  Adj x y := match x, y with
    | none, some (Sum.inl v) => H₁.Adj b₁ v.1
    | some (Sum.inl v), none => H₁.Adj v.1 b₁
    | none, some (Sum.inr v) => H₂.Adj b₂ v.1
    | some (Sum.inr v), none => H₂.Adj v.1 b₂
    | some (Sum.inl u), some (Sum.inl v) => H₁.Adj u.1 v.1
    | some (Sum.inr u), some (Sum.inr v) => H₂.Adj u.1 v.1
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x with
    | none => cases y with | none => exact h | some p => cases p with | inl v => exact h.symm | inr v => exact h.symm
    | some p => cases p with
      | inl u => cases y with | none => exact h.symm | some q => cases q with | inl v => exact h.symm | inr v => exact h
      | inr u => cases y with | none => exact h.symm | some q => cases q with | inl v => exact h | inr v => exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some p => cases p with | inl v => exact h.ne rfl | inr v => exact h.ne rfl⟩

/-- The triple invariant `(T-O2PP)` over a base rooted graph `(G, a)` of price `p`:
- `(I)` `G □ H` has rooted price `≤ p * q` and satisfies `(S-O2PP)` at `p * q`;
- `(II)` any root-empty `(a, b)`-losing config satisfies `2 * ceilHalfMass D ≤ 2 * p * (q - 1)`;
- `(III)` any `(a, b)`-losing config admits an `a`-losing `B` on `G` with `|D| ≤ |B| + p * (q - 1)`.
  (Note: the written proof of Theorem 9(b) strengthens `(III)` to `(III⁺)` requiring `B` to be
  covered on `G × {b}` by legal moves on `G □ H`, which is essential for wedge composition.) -/
structure TO2PP {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (a : V) (p : ℕ) (H : SimpleGraph W) (b : W) (q : ℕ) : Prop where
  q_pos : 1 ≤ q
  price : SolvesPrice (cartProd G H) (a, b) (p * q)
  so2pp : StrongOdd2PP (cartProd G H) (a, b) (p * q)
  rootEmpty : ∀ D : Config (V × W), RootEmpty b D →
    ¬ Delivers (cartProd G H) (a, b) 1 D → 2 * ceilHalfMass D ≤ 2 * p * (q - 1)
  nonRootMass : ∀ D : Config (V × W),
    ¬ Delivers (cartProd G H) (a, b) 1 D →
    ∃ B : Config V, ¬ Delivers G a 1 B ∧ mass D ≤ mass B + p * (q - 1)

/-- Base case: the one-vertex graph `K₁` satisfies `(T-O2PP)` with `q = 1`. -/
theorem to2pp_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {p : ℕ}
    (hprice : SolvesPrice G a p) (hs : StrongOdd2PP G a p) :
    TO2PP G a p (⊥ : SimpleGraph (Fin 1)) 0 1 where
  q_pos := le_rfl
  price := by
    intro D hD
    let A : Config V := fun u => D (u, 0)
    have hA : p ≤ mass A := by
      have hm : mass D = mass A := by
        simp [mass, A, Fintype.sum_prod_type]
      have : p * 1 = p := Nat.mul_one p
      omega
    obtain ⟨A', hm, hr⟩ := hprice A hA
    have hEq : D = embedRowCfg (0 : Fin 1) A := by
      funext ⟨u, i⟩; fin_cases i; simp [embedRowCfg, A]
    rw [hEq]
    exact ⟨embedRowCfg 0 A', moves_embedRow G ⊥ 0 hm, by simp [embedRowCfg, hr]⟩
  so2pp := by
    intro s hpos D hD
    let A : Config V := fun u => D (u, 0)
    have hsc : (s + 1) * p + 1 ≤ oddScore A := by
      have : oddScore D = oddScore A := by
        simp [oddScore, mass, oddCount, A, Fintype.sum_prod_type]
      have h1 : p * 1 = p := Nat.mul_one p
      rw [h1] at hD
      omega
    obtain ⟨A', hm, hr⟩ := hs s hpos A hsc
    have hEq : D = embedRowCfg (0 : Fin 1) A := by
      funext ⟨u, i⟩; fin_cases i; simp [embedRowCfg, A]
    rw [hEq]
    exact ⟨embedRowCfg 0 A', moves_embedRow G ⊥ 0 hm, by simp [embedRowCfg, hr]⟩
  rootEmpty := by
    intro D hE _
    have h0 : D = zeroCfg := by funext ⟨u, i⟩; fin_cases i; exact hE u
    simp [h0, ceilHalfMass, zeroCfg]
  nonRootMass := by
    intro D hlose
    refine ⟨fun u => D (u, 0), ?_, ?_⟩
    · intro hd
      apply hlose
      have hEq : D = embedRowCfg (0 : Fin 1) (fun u => D (u, 0)) := by
        funext ⟨u, i⟩; fin_cases i; simp [embedRowCfg]
      rw [hEq]
      exact delivers_embedRow hd
    · have hm : mass D = mass (fun u => D (u, 0)) := by
        simp [mass, Fintype.sum_prod_type]
      omega

/-- Prism / hypercube closure step (Theorem 9(b)(i)):
`(H, b) ↦ (H □ K₂, (b, 0))` preserves `(T-O2PP)` with price `2 * q`. -/
theorem to2pp_cartProd_K2 {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {a : V} {p : ℕ} {H : SimpleGraph W} {b : W} {q : ℕ}
    (hcard : Fintype.card V * Fintype.card W ≤ p * q)
    (ht : TO2PP G a p H b q) :
    TO2PP G a p (cartProd H K2) (b, 0) (2 * q) := by
  -- Reassociate (V × (W × Fin 2)) ≃ ((V × W) × Fin 2)
  let e : (V × (W × Fin 2)) ≃ ((V × W) × Fin 2) :=
    { toFun := fun ⟨u, w, i⟩ => ((u, w), i)
      invFun := fun ⟨⟨u, w⟩, i⟩ => (u, w, i)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hadj_iff : ∀ x y : V × (W × Fin 2),
      (cartProd G (cartProd H K2)).Adj x y ↔ (cartProd (cartProd G H) K2).Adj (e x) (e y) := by
    rintro ⟨u1, w1, i1⟩ ⟨u2, w2, i2⟩
    dsimp [cartProd, e]
    constructor
    · rintro (⟨hwi, hu⟩ | ⟨hu, ⟨hi, hw⟩ | ⟨hw, hi⟩⟩)
      · cases hwi; exact Or.inl ⟨rfl, Or.inl ⟨rfl, hu⟩⟩
      · exact Or.inl ⟨hi, Or.inr ⟨hu, hw⟩⟩
      · subst hu hw; exact Or.inr ⟨rfl, hi⟩
    · rintro (⟨hi, ⟨hw, hu⟩ | ⟨hu, hw⟩⟩ | ⟨huw, hi⟩)
      · exact Or.inl ⟨Prod.ext hw hi, hu⟩
      · exact Or.inr ⟨hu, Or.inl ⟨hi, hw⟩⟩
      · cases huw; exact Or.inr ⟨rfl, Or.inr ⟨rfl, hi⟩⟩
  have hpush_moves : ∀ {D D' : Config (V × (W × Fin 2))},
      Moves (cartProd G (cartProd H K2)) D D' ↔
      Moves (cartProd (cartProd G H) K2) (D ∘ e.symm) (D' ∘ e.symm) := by
    intro D D'
    constructor
    · intro hm
      induction hm with
      | refl _ => exact Moves.refl _
      | @step C1 C2 C3 hs _ ih =>
        cases hs with
        | @move x y hadj C1 h2 =>
          have hst : Step (cartProd (cartProd G H) K2) (C1 ∘ e.symm) (fire (e x) (e y) (C1 ∘ e.symm)) :=
            Step.move ((hadj_iff x y).mp hadj) (by simpa using h2)
          have hfire : fire (e x) (e y) (C1 ∘ e.symm) = fire x y C1 ∘ e.symm := by
            funext z; dsimp [fire, Function.comp]
            by_cases h1 : z = e x
            · subst h1; simp
            · by_cases h2' : z = e y
              · subst h2'; simp [e.symm_apply_apply]
              · have h1' : e.symm z ≠ x := fun h => h1 (by rw [← h, e.apply_symm_apply])
                have h2'' : e.symm z ≠ y := fun h => h2' (by rw [← h, e.apply_symm_apply])
                simp [h1, h2', h1', h2'']
          rw [hfire] at hst
          exact Moves.step hst ih
    · intro hm
      have hconv : ∀ {X Y : Config ((V × W) × Fin 2)},
          Moves (cartProd (cartProd G H) K2) X Y →
          Moves (cartProd G (cartProd H K2)) (X ∘ e) (Y ∘ e) := by
        intro X Y h
        induction h with
        | refl _ => exact Moves.refl _
        | @step C1 C2 C3 hs _ ih =>
          cases hs with
          | @move x y hadj C1 h2 =>
            have hst : Step (cartProd G (cartProd H K2)) (C1 ∘ e) (fire (e.symm x) (e.symm y) (C1 ∘ e)) :=
              Step.move ((hadj_iff (e.symm x) (e.symm y)).mpr (by simpa using hadj)) (by simpa using h2)
            have hfire : fire (e.symm x) (e.symm y) (C1 ∘ e) = fire x y C1 ∘ e := by
              funext z; dsimp [fire, Function.comp]
              by_cases h1 : z = e.symm x
              · subst h1; simp
              · by_cases h2' : z = e.symm y
                · subst h2'; simp
                · have h1' : e z ≠ x := fun h => h1 (by rw [← h, e.symm_apply_apply])
                  have h2'' : e z ≠ y := fun h => h2' (by rw [← h, e.symm_apply_apply])
                  simp [h1, h2', h1', h2'']
            rw [hfire] at hst
            exact Moves.step hst ih
      have := hconv hm
      convert this using 2 <;> (funext z; simp)
  have hdel_iff : ∀ (D : Config (V × (W × Fin 2))) (t : ℕ),
      Delivers (cartProd G (cartProd H K2)) (a, (b, 0)) t D ↔
      Delivers (cartProd (cartProd G H) K2) ((a, b), 0) t (D ∘ e.symm) := by
    intro D t
    constructor
    · rintro ⟨D', hm, hr⟩
      exact ⟨D' ∘ e.symm, hpush_moves.mp hm, by simpa [e] using hr⟩
    · rintro ⟨D', hm, hr⟩
      exact ⟨D' ∘ e, hpush_moves.mpr (by convert hm using 2; funext z; simp), by simpa [e] using hr⟩
  have hmass_eq : ∀ D : Config (V × (W × Fin 2)), mass (D ∘ e.symm) = mass D := fun D =>
    Fintype.sum_equiv e.symm (fun z => D (e.symm z)) D (fun _ => rfl)
  have hceil_eq : ∀ D : Config (V × (W × Fin 2)), ceilHalfMass (D ∘ e.symm) = ceilHalfMass D := fun D =>
    Fintype.sum_equiv e.symm (fun z => (D (e.symm z) + 1) / 2) (fun z => (D z + 1) / 2) (fun _ => rfl)
  have hodd_eq : ∀ D : Config (V × (W × Fin 2)), oddScore (D ∘ e.symm) = oddScore D := fun D => by
    rw [oddScore_eq_two_mul_ceilHalf, oddScore_eq_two_mul_ceilHalf, hceil_eq]
  have hcard' : Fintype.card (V × W) ≤ p * q := by simpa [Fintype.card_prod] using hcard
  have hprice_k2 : SolvesPrice (cartProd (cartProd G H) K2) ((a, b), 0) (2 * (p * q)) :=
    strongOdd2PP_k2_price hcard' ht.price ht.so2pp
  have hso2pp_k2 : StrongOdd2PP (cartProd (cartProd G H) K2) ((a, b), 0) (2 * (p * q)) :=
    strongOdd2PP_cartProd_K2 hcard' ht.price ht.so2pp
  have hmul : p * (2 * q) = 2 * (p * q) := by ring
  refine ⟨by have := ht.q_pos; omega, ?_, ?_, ?_, ?_⟩
  · intro D hD
    rw [hdel_iff]
    exact hprice_k2 _ (by rw [hmass_eq]; omega)
  · intro s hs D hD
    rw [hdel_iff]
    exact hso2pp_k2 s hs _ (by rw [hodd_eq]; rw [← hmul]; exact hD)
  · intro D hE hlose
    rw [hdel_iff] at hlose
    let D0 := slice0 (D ∘ e.symm)
    let D1 := slice1 (D ∘ e.symm)
    have hD0_E : RootEmpty b D0 := fun u => hE u
    have hD0_lose : ¬ Delivers (cartProd G H) (a, b) 1 D0 := fun h =>
      hlose (by
        rw [← pairCfg_slices (D ∘ e.symm)]
        exact delivers_mono_cfg (pairCfg_le (leCfg_refl _) (fun _ => Nat.zero_le _)) (by
          obtain ⟨A', hm, hr⟩ := h
          exact ⟨pairCfg A' zeroCfg, moves_pairCfg_left zeroCfg hm, by simp [pairCfg, hr]⟩))
    have hD1_lose : ¬ Delivers (cartProd G H) (a, b) 2 D1 := fun h =>
      hlose (by
        rw [← pairCfg_slices (D ∘ e.symm)]
        exact delivers_cross_k2 (t := 1) h)
    have h0 := ht.rootEmpty D0 hD0_E hD0_lose
    have h1 := strongOdd2PP_ceil_bound ht.so2pp (s := 1) le_rfl hD1_lose
    have hceil_split : ceilHalfMass D = ceilHalfMass D0 + ceilHalfMass D1 := by
      rw [← hceil_eq, ← pairCfg_slices (D ∘ e.symm), ceilHalfMass_pairCfg]
    rw [hceil_split]
    have hlin : 2 * p * (q - 1) + 2 * (p * q) = 2 * p * (2 * q - 1) := by
      have := ht.q_pos
      have : 2 * (q - 1) + 2 * q = 2 * (2 * q - 1) := by omega
      calc 2 * p * (q - 1) + 2 * (p * q)
          = p * (2 * (q - 1) + 2 * q) := by ring
        _ = p * (2 * (2 * q - 1)) := by rw [this]
        _ = 2 * p * (2 * q - 1) := by ring
    omega
  · intro D hlose
    rw [hdel_iff] at hlose
    let D0 := slice0 (D ∘ e.symm)
    let D1 := slice1 (D ∘ e.symm)
    have hD1_lose : ¬ Delivers (cartProd G H) (a, b) 2 D1 := fun h =>
      hlose (by
        rw [← pairCfg_slices (D ∘ e.symm)]
        exact delivers_cross_k2 (t := 1) h)
    have h1 := strongOdd2PP_ceil_bound ht.so2pp (s := 1) le_rfl hD1_lose
    have hDtilde_lose : ¬ Delivers (cartProd G H) (a, b) 1 (addCfg D0 (floorHalf D1)) := by
      intro hd
      apply hlose
      rw [← pairCfg_slices (D ∘ e.symm)]
      have hcross := moves_cross_even_sub (cartProd G H) D0 D1 (fun v => 2 * (D1 v / 2))
        (fun v => by dsimp only; omega) (fun v => Nat.mul_mod_right 2 (D1 v / 2))
      have hfl_eq : floorHalf (fun v => 2 * (D1 v / 2)) = floorHalf D1 := by
        funext v; dsimp [floorHalf]; omega
      rw [hfl_eq] at hcross
      refine delivers_of_move hcross ?_
      obtain ⟨A', hm, hr⟩ := hd
      exact ⟨pairCfg A' _, moves_pairCfg_left _ hm, by simp [pairCfg, hr]⟩
    obtain ⟨B, hBlose, hBbound⟩ := ht.nonRootMass (addCfg D0 (floorHalf D1)) hDtilde_lose
    refine ⟨B, hBlose, ?_⟩
    have hmass_split : mass D = mass D0 + mass D1 := by
      rw [← hmass_eq, ← pairCfg_slices (D ∘ e.symm), mass_pairCfg]
    have hD1_eq := mass_eq_floor_add_ceil D1
    have hfl_eq : mass (floorHalf D1) = floorHalfMass D1 := rfl
    rw [mass_addCfg, hfl_eq] at hBbound
    have hlin : p * (q - 1) + p * q = p * (2 * q - 1) := by
      have hq := ht.q_pos
      have : (q - 1) + q = 2 * q - 1 := by omega
      rw [← Nat.mul_add, this]
    omega

/-- Spanning-tight supergraph closure (Theorem 9(b)(iii)):
adding edges to `H` without changing its rooted price `q` preserves `(T-O2PP)`. -/
theorem to2pp_mono_spanning {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {a : V} {p : ℕ} {H₀ H : SimpleGraph W} {b : W} {q : ℕ}
    (hle : H₀ ≤ H) (ht : TO2PP G a p H₀ b q) :
    TO2PP G a p H b q where
  q_pos := ht.q_pos
  price := solvesPrice_mono_graph (cartProd_mono le_rfl hle) ht.price
  so2pp := fun s hs D hD =>
    delivers_mono_graph (cartProd_mono le_rfl hle) (ht.so2pp s hs D hD)
  rootEmpty := fun D hE hlose =>
    ht.rootEmpty D hE (fun h => hlose (delivers_mono_graph (cartProd_mono le_rfl hle) h))
  nonRootMass := fun D hlose =>
    ht.nonRootMass D (fun h => hlose (delivers_mono_graph (cartProd_mono le_rfl hle) h))

/-- Arithmetic core of the Root Wedge-Sum closure (Theorem 9(b)(ii)):
proves all `(S-O2PP)` subcases when `H = H₁ ∨_b H₂` with `q₁, q₂ ≥ 2` and `q = q₁ + q₂ - 1`.
Note that `h(A) = 0` yields `cA ≤ 2p - 2` (since `|A| ≤ p - 1`), and we pass the combined
nonnegative surplus bound directly via `hr12 : r₁ + r₂ ≤ t` and `hr12' : r₁' + r₂' ≤ t`. -/
theorem wedge_so2pp_arith (p q₁ q₂ t r₁ r₂ r₁' r₂' cA cB₁ cB₂ : ℕ)
    (hp : 1 ≤ p) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (ht : 1 ≤ t)
    (hsum1 : r₁ + r₂ ≤ t) (hsum2 : r₁' + r₂' ≤ t)
    (hmono1 : r₁' ≤ r₁) (hmono2 : r₂ ≤ r₂')
    (hAB1 : 1 ≤ r₁ → cA + cB₁ ≤ (r₁ + 1) * (p * q₁))
    (hAB2 : 1 ≤ r₂' → cA + cB₂ ≤ (r₂' + 1) * (p * q₂))
    (hB1_pos : 1 ≤ r₁' → cB₁ ≤ (r₁' + 1) * (p * q₁))
    (hB2_pos : 1 ≤ r₂ → cB₂ ≤ (r₂ + 1) * (p * q₂))
    (hB1_0 : r₁' = 0 → cB₁ ≤ 2 * p * (q₁ - 1))
    (hB2_0 : r₂ = 0 → cB₂ ≤ 2 * p * (q₂ - 1))
    (hA_0 : r₁ = 0 → r₂' = 0 → cA ≤ 2 * p - 2) :
    cA + cB₁ + cB₂ ≤ (t + 1) * (p * (q₁ + q₂ - 1)) := by
  by_cases h1 : 1 ≤ r₁
  · by_cases h2 : 1 ≤ r₂
    · have hB2 := hB2_pos h2
      have hlin : (r₁ + 1) * q₁ + (r₂ + 1) * q₂ ≤ (t + 1) * (q₁ + q₂ - 1) := by
        zify [show 1 ≤ q₁ + q₂ by omega]
        nlinarith [show (r₁ : ℤ) + r₂ ≤ t by omega,
                   show (2 : ℤ) ≤ q₁ by omega, show (2 : ℤ) ≤ q₂ by omega,
                   show (1 : ℤ) ≤ r₁ by omega, show (1 : ℤ) ≤ r₂ by omega]
      calc cA + cB₁ + cB₂
          ≤ (r₁ + 1) * (p * q₁) + (r₂ + 1) * (p * q₂) := Nat.add_le_add (hAB1 h1) hB2
        _ = p * ((r₁ + 1) * q₁ + (r₂ + 1) * q₂) := by ring
        _ ≤ p * ((t + 1) * (q₁ + q₂ - 1)) := Nat.mul_le_mul_left p hlin
        _ = (t + 1) * (p * (q₁ + q₂ - 1)) := by ring
    · have hr2 : r₂ = 0 := by omega
      have h1' := hAB1 h1
      have h2' := hB2_0 hr2
      have hlin : (r₁ + 1) * q₁ + 2 * (q₂ - 1) ≤ (t + 1) * (q₁ + q₂ - 1) := by
        zify [show 1 ≤ q₁ by omega, show 1 ≤ q₂ by omega, show 1 ≤ q₁ + q₂ by omega]
        nlinarith [show (r₁ : ℤ) ≤ t by omega, show (2 : ℤ) ≤ q₁ by omega,
                   show (2 : ℤ) ≤ q₂ by omega, show (1 : ℤ) ≤ r₁ by omega]
      calc cA + cB₁ + cB₂
          ≤ (r₁ + 1) * (p * q₁) + 2 * p * (q₂ - 1) := Nat.add_le_add h1' h2'
        _ = p * ((r₁ + 1) * q₁ + 2 * (q₂ - 1)) := by ring
        _ ≤ p * ((t + 1) * (q₁ + q₂ - 1)) := Nat.mul_le_mul_left p hlin
        _ = (t + 1) * (p * (q₁ + q₂ - 1)) := by ring
  · have hr1 : r₁ = 0 := by omega
    by_cases h2' : 1 ≤ r₂'
    · by_cases h1' : 1 ≤ r₁'
      · have hB1 := hB1_pos h1'
        have hlin : (r₁' + 1) * q₁ + (r₂' + 1) * q₂ ≤ (t + 1) * (q₁ + q₂ - 1) := by
          zify [show 1 ≤ q₁ + q₂ by omega]
          nlinarith [show (r₁' : ℤ) + r₂' ≤ t by omega,
                     show (2 : ℤ) ≤ q₁ by omega, show (2 : ℤ) ≤ q₂ by omega,
                     show (1 : ℤ) ≤ r₁' by omega, show (1 : ℤ) ≤ r₂' by omega]
        calc cA + cB₁ + cB₂
            ≤ (r₁' + 1) * (p * q₁) + (r₂' + 1) * (p * q₂) := by
              have := Nat.add_le_add hB1 (hAB2 h2'); omega
          _ = p * ((r₁' + 1) * q₁ + (r₂' + 1) * q₂) := by ring
          _ ≤ p * ((t + 1) * (q₁ + q₂ - 1)) := Nat.mul_le_mul_left p hlin
          _ = (t + 1) * (p * (q₁ + q₂ - 1)) := by ring
      · have hr1' : r₁' = 0 := by omega
        have hA2 := hAB2 h2'
        have hB1 := hB1_0 hr1'
        have hlin : (r₂' + 1) * q₂ + 2 * (q₁ - 1) ≤ (t + 1) * (q₁ + q₂ - 1) := by
          zify [show 1 ≤ q₁ by omega, show 1 ≤ q₂ by omega, show 1 ≤ q₁ + q₂ by omega]
          nlinarith [show (r₂' : ℤ) ≤ t by omega, show (2 : ℤ) ≤ q₁ by omega,
                     show (2 : ℤ) ≤ q₂ by omega, show (1 : ℤ) ≤ r₂' by omega]
        calc cA + cB₁ + cB₂
            ≤ (r₂' + 1) * (p * q₂) + 2 * p * (q₁ - 1) := by have := Nat.add_le_add hA2 hB1; omega
          _ = p * ((r₂' + 1) * q₂ + 2 * (q₁ - 1)) := by ring
          _ ≤ p * ((t + 1) * (q₁ + q₂ - 1)) := Nat.mul_le_mul_left p hlin
          _ = (t + 1) * (p * (q₁ + q₂ - 1)) := by ring
    · have hr2' : r₂' = 0 := by omega
      have hA := hA_0 hr1 hr2'
      have hB1_0' := hB1_0 (by omega)
      have hB2_0' := hB2_0 (by omega)
      -- When A is root-empty and h(B₁) = h(B₂) = 0, both r₁' and r₂ vanish.
      have hlin : 2 + 2 * (q₁ - 1) + 2 * (q₂ - 1) ≤ (t + 1) * (q₁ + q₂ - 1) := by
        zify [show 1 ≤ q₁ by omega, show 1 ≤ q₂ by omega, show 1 ≤ q₁ + q₂ by omega]
        nlinarith [show (1 : ℤ) ≤ t by omega, show (2 : ℤ) ≤ q₁ by omega, show (2 : ℤ) ≤ q₂ by omega]
      calc cA + cB₁ + cB₂
          ≤ (2 * p - 2) + 2 * p * (q₁ - 1) + 2 * p * (q₂ - 1) := by omega
        _ ≤ 2 * p + 2 * p * (q₁ - 1) + 2 * p * (q₂ - 1) := by omega
        _ = p * (2 + 2 * (q₁ - 1) + 2 * (q₂ - 1)) := by ring
        _ ≤ p * ((t + 1) * (q₁ + q₂ - 1)) := Nat.mul_le_mul_left p hlin
        _ = (t + 1) * (p * (q₁ + q₂ - 1)) := by ring

end TO2PPUniverse

/-! ### Part 4: Prism Strong-2PP Healing Implication (Theorem 8) -/

section PrismHealing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Abstract `P₉` pair-collapse healing theorem (Theorem 8):
If `(G₁, r)` has rooted price `≤ 2p`, satisfies `t = 1` odd-2PP (`h_r(D) ≤ 1 → ceil(D/2) ≤ 2p`),
and every minimal winning piece satisfies `ceil(P/2) ≤ p + 1` with any two pieces attaining `p + 1`
collapsing to contain a winning piece with `ceil(P*/2) ≤ p`, then `(G₁, r)` satisfies
Strong Odd-2PP for ALL `t ≥ 1`: `h_r(D) ≤ t → ceil(D/2) ≤ p * (t + 1)`. -/
theorem strongOdd2PP_of_pair_collapse {G₁ : SimpleGraph V} {r : V} {p : ℕ}
    (hp : 1 ≤ p)
    (hprice : SolvesPrice G₁ r (2 * p))
    (ht1 : ∀ D : Config V, ¬ Delivers G₁ r 2 D → ceilHalfMass D ≤ 2 * p)
    (P9 : Config V → Prop)
    (hpiece : ∀ D : Config V, Delivers G₁ r 1 D →
      (∃ P : Config V, leCfg P D ∧ Delivers G₁ r 1 P ∧
        (ceilHalfMass P ≤ p ∨ (ceilHalfMass P = p + 1 ∧ P9 P))))
    (hcollapse : ∀ Q₁ Q₂ : Config V, P9 Q₁ → P9 Q₂ →
      ∃ Pstar : Config V, leCfg Pstar (addCfg Q₁ Q₂) ∧ Delivers G₁ r 1 Pstar ∧
        ceilHalfMass Pstar ≤ p) :
    StrongOdd2PP G₁ r (2 * p) := by
  have hceil : ∀ t : ℕ, 1 ≤ t → ∀ D : Config V, ¬ Delivers G₁ r (t + 1) D →
      ceilHalfMass D ≤ p * (t + 1) := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
      intro D hlose
      by_cases hk : k = 0
      · subst hk; simpa [Nat.mul_comm] using ht1 D hlose
      · have hk1 : 1 ≤ k := by omega
        by_cases hprev : ¬ Delivers G₁ r (k + 1) D
        · have hb := ih hk1 D hprev
          calc ceilHalfMass D ≤ p * (k + 1) := hb
            _ ≤ p * (k + 2) := Nat.mul_le_mul_left p (by omega)
        · push_neg at hprev
          have hd1 : Delivers G₁ r 1 D := delivers_mono_target (by omega) hprev
          obtain ⟨P, hPle, hPwin, hPcase⟩ := hpiece D hd1
          rcases hPcase with hsmall | ⟨heq, hP9⟩
          · -- P has ceil ≤ p; remainder D - P fails (k+1) delivery
            have hrem_lose : ¬ Delivers G₁ r (k + 1) (subCfg D P) := fun h =>
              hlose (by
                have hadd := delivers_of_sub hPle hPwin h
                exact delivers_mono_target (by omega) hadd)
            have hrem_b := ih hk1 (subCfg D P) hrem_lose
            have hsplit : ceilHalfMass D ≤ ceilHalfMass (subCfg D P) + ceilHalfMass P := by
              have h := ceilHalfMass_add_le (subCfg D P) P
              rwa [addCfg_subCfg_of_le hPle] at h
            calc ceilHalfMass D ≤ p * (k + 1) + p := by omega
              _ = p * (k + 2) := by ring
          · -- P ∈ P₉: peel P and check D' = D - P
            let D' := subCfg D P
            by_cases hD'win : Delivers G₁ r 1 D'
            · obtain ⟨P', hP'le, hP'win, hP'case⟩ := hpiece D' hD'win
              rcases hP'case with hsmall' | ⟨_, hP'9⟩
              · have hrem_lose : ¬ Delivers G₁ r (k + 1) (subCfg D P') := fun h =>
                  hlose (by
                    have hP'leD : leCfg P' D := leCfg_trans hP'le (fun v => Nat.sub_le _ _)
                    have hadd := delivers_of_sub hP'leD hP'win h
                    exact delivers_mono_target (by omega) hadd)
                have hrem_b := ih hk1 (subCfg D P') hrem_lose
                have hP'leD : leCfg P' D := leCfg_trans hP'le (fun v => Nat.sub_le _ _)
                have hsplit : ceilHalfMass D ≤ ceilHalfMass (subCfg D P') + ceilHalfMass P' := by
                  have h := ceilHalfMass_add_le (subCfg D P') P'
                  rwa [addCfg_subCfg_of_le hP'leD] at h
                calc ceilHalfMass D ≤ p * (k + 1) + p := by omega
                  _ = p * (k + 2) := by ring
              · -- Both P and P' are in P₉: collapse P + P' ≤ D to P* with ceil ≤ p!
                obtain ⟨Pstar, hSle, hSwin, hSsmall⟩ := hcollapse P P' hP9 hP'9
                have hSleD : leCfg Pstar D := fun v => by
                  have h1 := hSle v
                  have h2 := hPle v
                  have h3 := hP'le v
                  dsimp [addCfg, D', subCfg] at h1 h3
                  omega
                have hrem_lose : ¬ Delivers G₁ r (k + 1) (subCfg D Pstar) := fun h =>
                  hlose (by
                    have hadd := delivers_of_sub hSleD hSwin h
                    exact delivers_mono_target (by omega) hadd)
                have hrem_b := ih hk1 (subCfg D Pstar) hrem_lose
                have hsplit : ceilHalfMass D ≤ ceilHalfMass (subCfg D Pstar) + ceilHalfMass Pstar := by
                  have h := ceilHalfMass_add_le (subCfg D Pstar) Pstar
                  rwa [addCfg_subCfg_of_le hSleD] at h
                calc ceilHalfMass D ≤ p * (k + 1) + p := by omega
                  _ = p * (k + 2) := by ring
            · -- D' loses at 1, so mass D' ≤ 2p - 1, giving ceil D ≤ (2p - 1) + (p + 1) = 3p ≤ p(k+2)!
              have hD'_mass : mass D' + 1 ≤ 2 * p := by
                by_contra hlt; push_neg at hlt
                exact hD'win (hprice D' (by omega))
              have hD'_ceil : ceilHalfMass D' ≤ 2 * p - 1 := by
                have := ceilHalfMass_le_mass D'; omega
              have hsplit : ceilHalfMass D ≤ ceilHalfMass D' + ceilHalfMass P := by
                have h := ceilHalfMass_add_le D' P
                rwa [addCfg_subCfg_of_le hPle] at h
              have h3p : 3 * p ≤ p * (k + 2) := by
                have : 3 ≤ k + 2 := by omega
                calc 3 * p = p * 3 := by ring
                  _ ≤ p * (k + 2) := Nat.mul_le_mul_left p this
              change ceilHalfMass D ≤ p * (k + 2)
              omega
  intro s hs D hD
  by_contra hnot
  have hb := hceil s hs D hnot
  rw [oddScore_eq_two_mul_ceilHalf] at hD
  have : (s + 1) * (2 * p) = 2 * (p * (s + 1)) := by ring
  omega

end PrismHealing

end PaperS
