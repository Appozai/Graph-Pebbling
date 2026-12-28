import PebblingCore

namespace GraphPebbling.PaperP

open GraphPebbling.Core

/-!
# Core Definitions and Arbitrary-Move Lemmas for Higher-Order Odd-Pebbling

Zero-Mathlib Core Lean 4.34.1 module providing:
1. Rooted odd-`k`-pebbling (`HasRootedOddKPP`) and standard `k`-pebbling (`HasRootedStdKPP`),
   matching Paper D's convention: `|B| + o(B) > k * p ⇒ Delivers G B r k`.
2. Proof that `oddCount ≤ supportSize`, so any failure of odd-`k`-PP also fails standard `k`-PP.
3. General linear-weight potential monotonicity under **arbitrary** legal pebbling moves.
4. General vertexwise-additive potential monotonicity under **arbitrary** moves,
   yielding the Universal Layer-Capacity Law `piRooted ≥ 2^(D-1) + |L_j|`.
5. General **Pool Dominance Lemma** (`pool_dominance_delivers`): replacing two pebbles at a
   leaf `u` by two pebbles at an adjacent apex `x` (with `¬ G.adj x r`) never makes delivery
   easier under arbitrary legal moves, whenever every `v ∈ N(x)` satisfies `u ~ v` or `N(v) ⊆ N(u)`.
6. Exact deficit-conservation and increment-counting identity for tree-layered clique towers.
-/

/-! ## 1. Rooted Odd-`k` and Standard-`k` Pebbling Properties -/

/-- Rooted odd-`k`-pebbling property at `(r, p)`:
    every board `B` with `|B| + o(B) ≥ k * p + 1` delivers `k` pebbles to `r`. -/
def HasRootedOddKPP {V : Type} (G : Graph V) (r : V) (p k : Nat) : Prop :=
  ∀ B : Board V, k * p + 1 ≤ mass G B + oddCount G B → Delivers G B r k

/-- Rooted standard `k`-pebbling property at `(r, p)`:
    every board `B` with `|B| + s(B) ≥ k * p + 1` delivers `k` pebbles to `r`. -/
def HasRootedStdKPP {V : Type} (G : Graph V) (r : V) (p k : Nat) : Prop :=
  ∀ B : Board V, k * p + 1 ≤ mass G B + supportSize G B → Delivers G B r k

/-- A rooted odd-`k`-pebbling failure witness at `(r, p)`. -/
def IsOddKPPFailure {V : Type} (G : Graph V) (r : V) (p k : Nat) (B : Board V) : Prop :=
  ¬ Delivers G B r k ∧ k * p + 1 ≤ mass G B + oddCount G B

private theorem length_filter_le_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq : q a = true := h a hp
      simp [hq]; omega

/-- Every odd pile is nonempty, so `o(B) ≤ s(B)` on every finite graph. -/
theorem oddCount_le_supportSize {V : Type} (G : Graph V) (B : Board V) :
    oddCount G B ≤ supportSize G B := by
  unfold oddCount supportSize support
  exact length_filter_le_of_imp G.verts
    (fun v => decide (B v % 2 = 1))
    (fun v => decide (0 < B v))
    (fun v hv => by
      have hmod : B v % 2 = 1 := of_decide_eq_true hv
      exact decide_eq_true (by omega))

/-- Every odd-`k`-pebbling failure is automatically a standard-`k`-pebbling failure. -/
theorem oddKPP_failure_implies_std_failure {V : Type} (G : Graph V)
    {r : V} {p k : Nat} {B : Board V} (h : IsOddKPPFailure G r p k B) :
    ¬ Delivers G B r k ∧ k * p + 1 ≤ mass G B + supportSize G B :=
  ⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left (oddCount_le_supportSize G B) _)⟩

theorem not_stdKPP_of_not_oddKPP {V : Type} (G : Graph V) {r : V} {p k : Nat}
    (h : ¬ HasRootedOddKPP G r p k) : ¬ HasRootedStdKPP G r p k := by
  intro hstd
  apply h
  intro B hscore
  exact hstd B (Nat.le_trans hscore (Nat.add_le_add_left (oddCount_le_supportSize G B) _))

/-! ## 2. General Linear-Weight Potential Under Arbitrary Legal Moves -/

/-- If `w : V → Nat` satisfies `w v ≤ 2 * w u` along every edge `u ~ v`,
    then `∑ B(v) * w v` is nonincreasing along every unrestricted pebbling move. -/
theorem weighted_potential_step {V : Type} [DecidableEq V] (G : Graph V) (w : V → Nat)
    (hwt : ∀ {u v}, G.adj u v → w v ≤ 2 * w u)
    {B B' : Board V} (hs : Step G B B') :
    total G.verts (fun x => B' x * w x) ≤ total G.verts (fun x => B x * w x) := by
  rcases hs with ⟨u, v, hadj, _, hu, hv, hoth⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  have hedge : w v ≤ 2 * w u := hwt hadj
  have haux : ∀ l : List V, l.Nodup →
      total l (fun x => B' x * w x) + (if u ∈ l then 2 * w u else 0) =
      total l (fun x => B x * w x) + (if v ∈ l then w v else 0) := by
    intro l hnd; induction l with
    | nil => simp
    | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [total_cons]
      have ih' := ih hnd.2
      by_cases hxu : x = u
      · subst hxu
        have hvx : v ≠ x := Ne.symm huv
        have hu_r : x ∉ rest := hnd.1
        simp only [List.mem_cons, true_or, ↓reduceIte, hu_r, hvx, false_or] at ih' ⊢
        have hbu : B' x * w x + 2 * w x = B x * w x := by
          rw [← Nat.add_mul, hu]
        omega
      · by_cases hxv : x = v
        · subst hxv
          have hux : u ≠ x := huv
          have hv_r : x ∉ rest := hnd.1
          simp only [List.mem_cons, hux, false_or, true_or, ↓reduceIte, hv_r] at ih' ⊢
          have hbv : B' x * w x = B x * w x + w x := by
            rw [hv, Nat.add_mul, Nat.one_mul]
          omega
        · have hx_eq : B' x = B x := hoth x hxu hxv
          have hux : u ≠ x := Ne.symm hxu
          have hvx : v ≠ x := Ne.symm hxv
          simp only [List.mem_cons, hux, hvx, false_or] at ih' ⊢
          rw [hx_eq]; omega
  have hfull := haux G.verts G.nodup
  simp only [G.complete u, G.complete v, ↓reduceIte] at hfull
  omega

theorem weighted_potential_reach {V : Type} [DecidableEq V] (G : Graph V) (w : V → Nat)
    (hwt : ∀ {u v}, G.adj u v → w v ≤ 2 * w u)
    {A B : Board V} (hr : Reach G A B) :
    total G.verts (fun x => B x * w x) ≤ total G.verts (fun x => A x * w x) := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (weighted_potential_step G w hwt hs) ih

theorem weighted_potential_no_deliver {V : Type} [DecidableEq V] (G : Graph V) (w : V → Nat)
    (hwt : ∀ {u v}, G.adj u v → w v ≤ 2 * w u)
    {A : Board V} {r : V} {k : Nat}
    (hlt : total G.verts (fun x => A x * w x) < k * w r) :
    ¬ Delivers G A r k := by
  intro ⟨E, hr, hkr⟩
  have hpot := weighted_potential_reach G w hwt hr
  have hterm : E r * w r ≤ total G.verts (fun x => E x * w x) :=
    le_total_of_mem (f := fun x => E x * w x) (G.complete r)
  have hmul : k * w r ≤ E r * w r := Nat.mul_le_mul_right (w r) hkr
  omega

/-! ## 3. General Vertexwise-Additive Potential & Universal Layer-Capacity Law -/

/-- General vertexwise-additive potential monotonicity for arbitrary functions `Φ : V → Nat → Nat`
    satisfying the move inequality `Φ u (a - 2) + Φ v (b + 1) ≤ Φ u a + Φ v b` on every edge. -/
theorem additive_potential_step {V : Type} [DecidableEq V] (G : Graph V)
    (Φ : V → Nat → Nat)
    (hdec : ∀ {u v a b}, G.adj u v → 2 ≤ a → Φ u (a - 2) + Φ v (b + 1) ≤ Φ u a + Φ v b)
    {B B' : Board V} (hs : Step G B B') :
    total G.verts (fun x => Φ x (B' x)) ≤ total G.verts (fun x => Φ x (B x)) := by
  rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  have hbu : B' u = B u - 2 := by omega
  have hbv : B' v = B v + 1 := hv
  have haux : ∀ l : List V, l.Nodup →
      total l (fun x => Φ x (B' x)) + (if u ∈ l then Φ u (B u) else 0) + (if v ∈ l then Φ v (B v) else 0) =
      total l (fun x => Φ x (B x)) + (if u ∈ l then Φ u (B u - 2) else 0) + (if v ∈ l then Φ v (B v + 1) else 0) := by
    intro l hnd; induction l with
    | nil => simp
    | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [total_cons]
      have ih' := ih hnd.2
      by_cases hxu : x = u
      · subst hxu
        have hvx : v ≠ x := Ne.symm huv
        have hu_r : x ∉ rest := hnd.1
        simp only [List.mem_cons, true_or, ↓reduceIte, hu_r, hvx, false_or] at ih' ⊢
        rw [hbu]; omega
      · by_cases hxv : x = v
        · subst hxv
          have hux : u ≠ x := huv
          have hv_r : x ∉ rest := hnd.1
          simp only [List.mem_cons, hux, false_or, true_or, ↓reduceIte, hv_r] at ih' ⊢
          rw [hbv]; omega
        · have hx_eq : B' x = B x := hoth x hxu hxv
          have hux : u ≠ x := Ne.symm hxu
          have hvx : v ≠ x := Ne.symm hxv
          simp only [List.mem_cons, hux, hvx, false_or] at ih' ⊢
          rw [hx_eq]; omega
  have hfull := haux G.verts G.nodup
  simp only [G.complete u, G.complete v, ↓reduceIte] at hfull
  have hmv := hdec hadj hge (b := B v)
  omega

theorem additive_potential_reach {V : Type} [DecidableEq V] (G : Graph V)
    (Φ : V → Nat → Nat)
    (hdec : ∀ {u v a b}, G.adj u v → 2 ≤ a → Φ u (a - 2) + Φ v (b + 1) ≤ Φ u a + Φ v b)
    {A B : Board V} (hr : Reach G A B) :
    total G.verts (fun x => Φ x (B x)) ≤ total G.verts (fun x => Φ x (A x)) := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (additive_potential_step G Φ hdec hs) ih

/-- Per-vertex contribution of the Layer-Capacity potential `Φ̃_j` on layer `i = dist(v, v_0)`
    for fixed depth `D` and critical layer `j` (`1 ≤ j ≤ D - 1`). -/
def layerCapVertex (D j i a : Nat) : Nat :=
  if i < j then a * 2 ^ (D - i)
  else if i = j then (a / 2) * 2 ^ (D - j + 1)
  else a * 2 ^ (D - i + 1)

/-- Every legal move across adjacent BFS layers (`|i - i'| ≤ 1`) is nonincreasing
    under `layerCapVertex D j`. -/
theorem layerCapVertex_step (D j i i' a b : Nat)
    (hD : j < D) (h1 : i ≤ D) (h2 : i' ≤ D)
    (hlip : i ≤ i' + 1 ∧ i' ≤ i + 1) (ha : 2 ≤ a) :
    layerCapVertex D j i (a - 2) + layerCapVertex D j i' (b + 1) ≤
    layerCapVertex D j i a + layerCapVertex D j i' b := by
  unfold layerCapVertex
  by_cases hi1 : i < j <;> by_cases hi2 : i' < j
  · simp only [hi1, hi2, ↓reduceIte]
    have hpow : 2 ^ (D - i') ≤ 2 * 2 ^ (D - i) := by
      have hle : D - i' ≤ (D - i) + 1 := by omega
      calc 2 ^ (D - i') ≤ 2 ^ ((D - i) + 1) := Nat.pow_le_pow_right (by omega) hle
        _ = 2 * 2 ^ (D - i) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hsub : (a - 2) * 2 ^ (D - i) + 2 * 2 ^ (D - i) = a * 2 ^ (D - i) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ha]
    have hadd : (b + 1) * 2 ^ (D - i') = b * 2 ^ (D - i') + 2 ^ (D - i') := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · by_cases hi2e : i' = j
    · subst hi2e
      simp only [hi1, ↓reduceIte, Nat.lt_irrefl]
      have hdiv : (b + 1) / 2 ≤ b / 2 + 1 := by omega
      have hdrop : (a - 2) * 2 ^ (D - i) + 2 * 2 ^ (D - i) = a * 2 ^ (D - i) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel ha]
      have hinc : ((b + 1) / 2) * 2 ^ (D - i' + 1) ≤
          (b / 2) * 2 ^ (D - i' + 1) + 2 ^ (D - i' + 1) := by
        calc ((b + 1) / 2) * 2 ^ (D - i' + 1)
            ≤ (b / 2 + 1) * 2 ^ (D - i' + 1) := Nat.mul_le_mul_right _ hdiv
          _ = (b / 2) * 2 ^ (D - i' + 1) + 2 ^ (D - i' + 1) := by rw [Nat.add_mul, Nat.one_mul]
      have hpow : 2 ^ (D - i' + 1) ≤ 2 * 2 ^ (D - i) := by
        have hle : D - i' + 1 ≤ (D - i) + 1 := by omega
        calc 2 ^ (D - i' + 1) ≤ 2 ^ ((D - i) + 1) := Nat.pow_le_pow_right (by omega) hle
          _ = 2 * 2 ^ (D - i) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · exfalso; omega
  · by_cases hi1e : i = j
    · subst hi1e
      simp only [hi1, ↓reduceIte, hi2]
      have hdiv : (a - 2) / 2 + 1 = a / 2 := by omega
      have hdrop : ((a - 2) / 2) * 2 ^ (D - i + 1) + 2 ^ (D - i + 1) =
          (a / 2) * 2 ^ (D - i + 1) := by
        calc ((a - 2) / 2) * 2 ^ (D - i + 1) + 2 ^ (D - i + 1)
            = ((a - 2) / 2 + 1) * 2 ^ (D - i + 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = (a / 2) * 2 ^ (D - i + 1) := by rw [hdiv]
      have hadd : (b + 1) * 2 ^ (D - i') = b * 2 ^ (D - i') + 2 ^ (D - i') := by
        rw [Nat.add_mul, Nat.one_mul]
      have hpow : 2 ^ (D - i') = 2 ^ (D - i + 1) := by congr 1; omega
      rw [hpow] at hadd ⊢; omega
    · exfalso; omega
  · simp only [hi1, hi2, ↓reduceIte]
    by_cases hi1e : i = j <;> by_cases hi2e : i' = j
    · subst i; subst i'
      simp only [↓reduceIte]
      have hdiv1 : (a - 2) / 2 + 1 = a / 2 := by omega
      have hdiv2 : (b + 1) / 2 ≤ b / 2 + 1 := by omega
      have hdrop : ((a - 2) / 2) * 2 ^ (D - j + 1) + 2 ^ (D - j + 1) =
          (a / 2) * 2 ^ (D - j + 1) := by
        calc ((a - 2) / 2) * 2 ^ (D - j + 1) + 2 ^ (D - j + 1)
            = ((a - 2) / 2 + 1) * 2 ^ (D - j + 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = (a / 2) * 2 ^ (D - j + 1) := by rw [hdiv1]
      have hinc : ((b + 1) / 2) * 2 ^ (D - j + 1) ≤
          (b / 2) * 2 ^ (D - j + 1) + 2 ^ (D - j + 1) := by
        calc ((b + 1) / 2) * 2 ^ (D - j + 1)
            ≤ (b / 2 + 1) * 2 ^ (D - j + 1) := Nat.mul_le_mul_right _ hdiv2
          _ = (b / 2) * 2 ^ (D - j + 1) + 2 ^ (D - j + 1) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · subst hi1e
      simp only [hi2e, ↓reduceIte]
      have hdiv : (a - 2) / 2 + 1 = a / 2 := by omega
      have hdrop : ((a - 2) / 2) * 2 ^ (D - i + 1) + 2 ^ (D - i + 1) =
          (a / 2) * 2 ^ (D - i + 1) := by
        calc ((a - 2) / 2) * 2 ^ (D - i + 1) + 2 ^ (D - i + 1)
            = ((a - 2) / 2 + 1) * 2 ^ (D - i + 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = (a / 2) * 2 ^ (D - i + 1) := by rw [hdiv]
      have hadd : (b + 1) * 2 ^ (D - i' + 1) = b * 2 ^ (D - i' + 1) + 2 ^ (D - i' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hpow : 2 ^ (D - i' + 1) ≤ 2 ^ (D - i + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · subst hi2e
      simp only [hi1e, ↓reduceIte]
      have hdrop : (a - 2) * 2 ^ (D - i + 1) + 2 * 2 ^ (D - i + 1) = a * 2 ^ (D - i + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel ha]
      have hdiv : (b + 1) / 2 ≤ b / 2 + 1 := by omega
      have hinc : ((b + 1) / 2) * 2 ^ (D - i' + 1) ≤
          (b / 2) * 2 ^ (D - i' + 1) + 2 ^ (D - i' + 1) := by
        calc ((b + 1) / 2) * 2 ^ (D - i' + 1)
            ≤ (b / 2 + 1) * 2 ^ (D - i' + 1) := Nat.mul_le_mul_right _ hdiv
          _ = (b / 2) * 2 ^ (D - i' + 1) + 2 ^ (D - i' + 1) := by rw [Nat.add_mul, Nat.one_mul]
      have hpow : 2 ^ (D - i' + 1) ≤ 2 * 2 ^ (D - i + 1) := by
        have hle : D - i' + 1 ≤ (D - i + 1) + 1 := by omega
        calc 2 ^ (D - i' + 1) ≤ 2 ^ ((D - i + 1) + 1) := Nat.pow_le_pow_right (by omega) hle
          _ = 2 * 2 ^ (D - i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · simp only [hi1e, hi2e, ↓reduceIte]
      have hdrop : (a - 2) * 2 ^ (D - i + 1) + 2 * 2 ^ (D - i + 1) = a * 2 ^ (D - i + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel ha]
      have hpow : 2 ^ (D - i' + 1) ≤ 2 * 2 ^ (D - i + 1) := by
        have hle : D - i' + 1 ≤ (D - i + 1) + 1 := by omega
        calc 2 ^ (D - i' + 1) ≤ 2 ^ ((D - i + 1) + 1) := Nat.pow_le_pow_right (by omega) hle
          _ = 2 * 2 ^ (D - i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hadd2 : (b + 1) * 2 ^ (D - i' + 1) = b * 2 ^ (D - i' + 1) + 2 ^ (D - i' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Arithmetic core of the Layer-Capacity Law: `(2^(D-1) - 1) * 2 < 2^D`. -/
theorem layer_capacity_potential_lt {D : Nat} (hD : 2 ≤ D) :
    (2 ^ (D - 1) - 1) * 2 < 2 ^ D := by
  have h1 : 1 ≤ 2 ^ (D - 1) := Nat.one_le_pow (D - 1) 2 (by omega)
  have h2 : 2 ^ (D - 1) * 2 = 2 ^ D := by
    rw [← Nat.pow_succ, show (D - 1).succ = D by omega]
  omega

/-- Complete Universal Layer-Capacity Law for any graph with a BFS layer map `dist : V → Nat`
    satisfying `dist r = 0`, `dist x = D`, and `|dist u - dist v| ≤ 1` along edges. -/
theorem layer_capacity_no_solve {V : Type} [DecidableEq V] (G : Graph V)
    (D j : Nat) (hj : 1 ≤ j) (hjD : j < D) (dist : V → Nat) (r x : V)
    (hr : dist r = 0) (hx : dist x = D) (hbd : ∀ v, dist v ≤ D)
    (hlip : ∀ {u v}, G.adj u v → dist u ≤ dist v + 1 ∧ dist v ≤ dist u + 1)
    (A : Board V)
    (hA_lt : ∀ v, dist v < j → A v = 0)
    (hA_eq : ∀ v, dist v = j → A v ≤ 1)
    (hA_gt : ∀ v, j < dist v → v ≠ x → A v = 0)
    (hAx : A x ≤ 2 ^ (D - 1) - 1) :
    ¬ Solves G A r := by
  let Φ : V → Nat → Nat := fun v a => layerCapVertex D j (dist v) a
  have hdec : ∀ {u v a b}, G.adj u v → 2 ≤ a → Φ u (a - 2) + Φ v (b + 1) ≤ Φ u a + Φ v b :=
    fun hadj ha => layerCapVertex_step D j _ _ _ _ hjD (hbd _) (hbd _) (hlip hadj) ha
  have hzero : ∀ v ∈ G.verts, Φ v (A v) = if v = x then A x * 2 else 0 := by
    intro v _
    dsimp only [Φ, layerCapVertex]
    by_cases hlt : dist v < j
    · have hne : v ≠ x := by intro heq; subst heq; omega
      simp [hlt, hne, hA_lt v hlt]
    · by_cases heq : dist v = j
      · have hne : v ≠ x := by intro h; subst h; omega
        have hle1 := hA_eq v heq
        have hdiv : A v / 2 = 0 := by omega
        simp [heq, hne, hdiv]
      · have hgt : j < dist v := by omega
        by_cases hvx : v = x
        · subst hvx
          have hnotlt : ¬ D < j := by omega
          have hnoteq : ¬ D = j := by omega
          simp [hx, hnotlt, hnoteq]
        · simp [hlt, heq, hvx, hA_gt v hgt hvx]
  intro ⟨E, hreach, hEr⟩
  have hpot := additive_potential_reach G Φ hdec hreach
  have hinit : total G.verts (fun v => Φ v (A v)) = A x * 2 := by
    rw [total_congr hzero, total_ite_eq G.nodup (G.complete x) (A x * 2)]
  have hterm : Φ r (E r) ≤ total G.verts (fun v => Φ v (E v)) :=
    le_total_of_mem (f := fun v => Φ v (E v)) (G.complete r)
  have hrval : 2 ^ D ≤ Φ r (E r) := by
    dsimp only [Φ, layerCapVertex]
    simp only [hr, show 0 < j by omega, ↓reduceIte, Nat.sub_zero]
    simpa [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ D) hEr
  have hlt_top : A x * 2 < 2 ^ D := by
    have h1 : 1 ≤ 2 ^ (D - 1) := Nat.one_le_pow (D - 1) 2 (by omega)
    have h2 : 2 ^ (D - 1) * 2 = 2 ^ D := by
      rw [← Nat.pow_succ, show (D - 1).succ = D by omega]
    omega
  omega

/-! ## 4. General Pool Dominance Lemma Under Arbitrary Legal Moves -/

def addSingle {V : Type} [DecidableEq V] (B : Board V) (v : V) (k : Nat) : Board V :=
  fun w => if w = v then B w + k else B w

def subSingle {V : Type} [DecidableEq V] (B : Board V) (v : V) (k : Nat) : Board V :=
  fun w => if w = v then B w - k else B w

/-- **Pool Dominance Lemma (arbitrary legal moves).**
    If `r ∉ {u, x}`, `¬ G.adj x r`, `x ~ u`, and every neighbor `v` of `x` satisfies either
    `u ~ v` or `N(v) ⊆ N(u)`, then replacing `2 e_u` by `2 e_x` never makes delivering `k`
    pebbles to `r` easier under unrestricted pebbling moves. -/
theorem pool_dominance_delivers {V : Type} [DecidableEq V] (G : Graph V)
    {r u x : V} (hur : u ≠ r) (hxr : x ≠ r) (hnotxr : ¬ G.adj x r) (hxu : G.adj x u)
    (hdom : ∀ v, G.adj x v → G.adj u v ∨ ∀ y, G.adj v y → G.adj u y)
    {C : Board V} (hCu : 2 ≤ C u) {k : Nat}
    (hdel : Delivers G (addSingle (subSingle C u 2) x 2) r k) :
    Delivers G C r k := by
  have hux : u ≠ x := fun h => G.irrefl x (h ▸ hxu)
  let Inv : Board V → Board V → Prop := fun S R =>
    leBoard S R ∨
    (2 ≤ R u ∧
      (leBoard S (addSingle (subSingle R u 2) x 2) ∨
       ∃ v, v ≠ r ∧ (∀ y, G.adj v y → G.adj u y) ∧
         leBoard S (addSingle (subSingle R u 2) v 1)))
  have hstep : ∀ {S S' R}, Inv S R → Step G S S' → ∃ R', Reach G R R' ∧ Inv S' R' := by
    intro S S' R hinv hs
    rcases hinv with hle | ⟨hRu2, hred⟩
    · rcases reach_mono G hle (reach_step hs) with ⟨R', hr', hle'⟩
      exact ⟨R', hr', Or.inl hle'⟩
    · rcases hs with ⟨a, b, hab, hSa2, hS'a, hS'b, hS'oth⟩
      have hab_ne : a ≠ b := fun h => G.irrefl a (h ▸ hab)
      rcases hred with hxred | ⟨v, hvr, hsub, hvred⟩
      · by_cases hax : a = x
        · subst a
          by_cases hR0x : 2 ≤ subSingle R u 2 x
          · have hRx2 : 2 ≤ R x := by
              have hux' : x ≠ u := Ne.symm hux
              dsimp only [subSingle] at hR0x
              simp only [hux', ↓reduceIte] at hR0x; exact hR0x
            let R' : Board V := fun w => if w = x then R w - 2 else if w = b then R w + 1 else R w
            have hst : Step G R R' := ⟨x, b, hab, hRx2,
              by dsimp only [R']; simp; omega,
              by dsimp only [R']; simp [Ne.symm hab_ne],
              by intro w h1 h2; dsimp only [R']; simp [h1, h2]⟩
            refine ⟨R', reach_step hst, Or.inr ⟨?_, Or.inl ?_⟩⟩
            · dsimp only [R']
              by_cases hbu : b = u
              · subst hbu; simp [hux]; omega
              · simp [hux, Ne.symm hbu]; exact hRu2
            · intro w
              have hw := hxred w
              dsimp only [R', addSingle, subSingle] at hw ⊢
              by_cases h1 : w = x <;> by_cases h2 : w = b <;> by_cases h3 : w = u <;>
                simp_all <;> omega
          · have hbr : b ≠ r := fun h => hnotxr (h ▸ hab)
            rcases hdom b hab with hub | hsub_b
            · have hub_ne : u ≠ b := fun h => G.irrefl u (h ▸ hub)
              let R' : Board V := fun w => if w = u then R w - 2 else if w = b then R w + 1 else R w
              have hst : Step G R R' := ⟨u, b, hub, hRu2,
                by dsimp only [R']; simp; omega,
                by dsimp only [R']; simp [Ne.symm hub_ne],
                by intro w h1 h2; dsimp only [R']; simp [h1, h2]⟩
              refine ⟨R', reach_step hst, Or.inl ?_⟩
              intro w
              have hw := hxred w
              dsimp only [R', addSingle, subSingle] at hw ⊢
              by_cases h1 : w = x <;> by_cases h2 : w = b <;> by_cases h3 : w = u <;>
                simp_all <;> omega
            · refine ⟨R, .refl R, Or.inr ⟨hRu2, Or.inr ⟨b, hbr, hsub_b, ?_⟩⟩⟩
              intro w
              have hw := hxred w
              dsimp only [addSingle, subSingle] at hw ⊢
              by_cases h1 : w = x <;> by_cases h2 : w = b <;> by_cases h3 : w = u <;>
                simp_all <;> omega
        · have hRa2 : 2 ≤ R a := by
            have ha := hxred a
            dsimp only [addSingle, subSingle] at ha
            by_cases hau : a = u <;> simp_all <;> omega
          let R' : Board V := fun w => if w = a then R w - 2 else if w = b then R w + 1 else R w
          have hst : Step G R R' := ⟨a, b, hab, hRa2,
            by dsimp only [R']; simp; omega,
            by dsimp only [R']; simp [Ne.symm hab_ne],
            by intro w h1 h2; dsimp only [R']; simp [h1, h2]⟩
          refine ⟨R', reach_step hst, Or.inr ⟨?_, Or.inl ?_⟩⟩
          · have ha := hxred a
            dsimp only [R', addSingle, subSingle] at ha ⊢
            by_cases hau : u = a
            · subst hau; simp_all; omega
            · by_cases hbu : u = b
              · subst hbu; simp [Ne.symm hab_ne]; omega
              · simp [hau, hbu]; exact hRu2
          · intro w
            have hw := hxred w
            dsimp only [R', addSingle, subSingle] at hw ⊢
            by_cases h1 : w = a <;> by_cases h2 : w = b <;> by_cases h3 : w = u <;>
              by_cases h4 : w = x <;> simp_all <;> omega
      · by_cases hav : a = v
        · subst hav
          by_cases hRv2 : 2 ≤ subSingle R u 2 a
          · have hRa2 : 2 ≤ R a := by
              dsimp only [subSingle] at hRv2
              by_cases h : a = u <;> simp_all <;> omega
            let R' : Board V := fun w => if w = a then R w - 2 else if w = b then R w + 1 else R w
            have hst : Step G R R' := ⟨a, b, hab, hRa2,
              by dsimp only [R']; simp; omega,
              by dsimp only [R']; simp [Ne.symm hab_ne],
              by intro w h1 h2; dsimp only [R']; simp [h1, h2]⟩
            refine ⟨R', reach_step hst, Or.inr ⟨?_, Or.inr ⟨a, hvr, hsub, ?_⟩⟩⟩
            · dsimp only [R', subSingle] at hRv2 ⊢
              by_cases hau : u = a
              · subst hau; simp_all
              · by_cases hbu : u = b
                · subst hbu; simp [Ne.symm hab_ne]; omega
                · simp [hau, hbu]; exact hRu2
            · intro w
              have hw := hvred w
              dsimp only [R', addSingle, subSingle] at hw ⊢
              by_cases h1 : w = a <;> by_cases h2 : w = b <;> by_cases h3 : w = u <;>
                simp_all <;> omega
          · have hub : G.adj u b := hsub b hab
            have hub_ne : u ≠ b := fun h => G.irrefl u (h ▸ hub)
            let R' : Board V := fun w => if w = u then R w - 2 else if w = b then R w + 1 else R w
            have hst : Step G R R' := ⟨u, b, hub, hRu2,
              by dsimp only [R']; simp; omega,
              by dsimp only [R']; simp [Ne.symm hub_ne],
              by intro w h1 h2; dsimp only [R']; simp [h1, h2]⟩
            refine ⟨R', reach_step hst, Or.inl ?_⟩
            intro w
            have hw := hvred w
            dsimp only [R', addSingle, subSingle] at hw hRv2 ⊢
            by_cases h1 : w = a <;> by_cases h2 : w = b <;> by_cases h3 : w = u <;>
              simp_all <;> omega
        · have hRa2 : 2 ≤ R a := by
            have ha := hvred a
            dsimp only [addSingle, subSingle] at ha
            by_cases hau : a = u <;> simp_all <;> omega
          let R' : Board V := fun w => if w = a then R w - 2 else if w = b then R w + 1 else R w
          have hst : Step G R R' := ⟨a, b, hab, hRa2,
            by dsimp only [R']; simp; omega,
            by dsimp only [R']; simp [Ne.symm hab_ne],
            by intro w h1 h2; dsimp only [R']; simp [h1, h2]⟩
          refine ⟨R', reach_step hst, Or.inr ⟨?_, Or.inr ⟨v, hvr, hsub, ?_⟩⟩⟩
          · have ha := hvred a
            dsimp only [R', addSingle, subSingle] at ha ⊢
            by_cases hau : u = a
            · subst hau; simp_all; omega
            · by_cases hbu : u = b
              · subst hbu; simp [Ne.symm hab_ne]; omega
              · simp [hau, hbu]; exact hRu2
          · intro w
            have hw := hvred w
            dsimp only [R', addSingle, subSingle] at hw ⊢
            by_cases h1 : w = a <;> by_cases h2 : w = b <;> by_cases h3 : w = u <;>
              by_cases h4 : w = v <;> simp_all <;> omega
  have hreach : ∀ {S E}, Reach G S E → ∀ {R}, Inv S R → ∃ R', Reach G R R' ∧ Inv E R' := by
    intro S E hr
    induction hr with
    | refl => intro R hinv; exact ⟨R, .refl R, hinv⟩
    | tail _ hs ih =>
      intro R hinv
      rcases ih hinv with ⟨R1, hr1, hinv1⟩
      rcases hstep hinv1 hs with ⟨R2, hr2, hinv2⟩
      exact ⟨R2, reach_trans hr1 hr2, hinv2⟩
  rcases hdel with ⟨E, hrE, hkE⟩
  rcases hreach hrE (Or.inr ⟨hCu, Or.inl (leBoard_refl _)⟩) with ⟨R', hrR', hinv'⟩
  refine ⟨R', hrR', ?_⟩
  rcases hinv' with hle | ⟨_, hxred | ⟨v, hvr, _, hvred⟩⟩
  · exact Nat.le_trans hkE (hle r)
  · have := hxred r
    dsimp only [addSingle, subSingle] at this
    simp only [Ne.symm hxr, Ne.symm hur, ↓reduceIte] at this
    omega
  · have := hvred r
    dsimp only [addSingle, subSingle] at this
    simp only [Ne.symm hvr, Ne.symm hur, ↓reduceIte] at this
    omega

/-! ## 5. Exact Deficit-Conservation and Odd-Score Excess Identity -/

/-- For a list of increments `incs` each `≤ M`, the sum of deficits `(M - x)` plus the
    sum of increments equals `incs.length * M` (additive conservation identity). -/
theorem deficit_sum_eq (M : Nat) :
    ∀ (incs : List Nat), (∀ x ∈ incs, x ≤ M) →
      incs.foldr (fun x acc => (M - x) + acc) 0 + incs.sum = incs.length * M
  | [], _ => by simp
  | x :: xs, hle => by
    have hx : x ≤ M := hle x (List.Mem.head xs)
    have ih := deficit_sum_eq M xs (fun y hy => hle y (List.Mem.tail x hy))
    simp only [List.foldr_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Exact odd-score excess identity for donor `B_k = (2 * c_k - 1) e_x + 1_{L_{D-1}}`
    on a depth-`D` tower with `2^D = 4 * M` (`M = 2^(D-2)`), `|L_{D-1}| = L`, and
    `c_k + L = 2 * k * M + deficit_tail`:
    `|B_k| + o(B_k) = k * 2^D + 2 * deficit_tail`. -/
theorem odd_score_excess_identity (M L k c_k deficit_tail : Nat)
    (hc : 1 ≤ c_k) (hbal : c_k + L = 2 * k * M + deficit_tail) :
    ((2 * c_k - 1) + L) + (L + 1) = k * (4 * M) + 2 * deficit_tail := by
  have h1 : 2 * k * M * 2 = k * (4 * M) := by
    calc 2 * k * M * 2 = 2 * (2 * k * M) := Nat.mul_comm _ _
      _ = (2 * 2) * (k * M) := by rw [Nat.mul_assoc 2 k M, ← Nat.mul_assoc 2 2 (k * M)]
      _ = 4 * (k * M) := rfl
      _ = k * (4 * M) := by rw [← Nat.mul_assoc 4 k M, Nat.mul_comm 4 k, Nat.mul_assoc k 4 M]
  omega

end GraphPebbling.PaperP
