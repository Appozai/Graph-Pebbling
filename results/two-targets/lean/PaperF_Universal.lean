import PebblingCore
import Splitting

/-!
# Paper F — Universal Target-Pebbling Lemmas, PDLL Disproof, and Infinite Class Closures (`PaperF_Universal.lean`)

Zero-dependency Lean 4.34.1 formalization of Paper F preliminaries, splitting bounds,
PDLL disproofs, and infinite-class closures:

## Part 1 — Exclusion Test, Universal Algebraic Lemmas, and PDLL Disproof
1. `tpc_exclusion_of_piK_eq_mul`: If `π_t(G) = t * π(G)`, then `π(G, D) ≤ π_t(G)` for all `|D| = t`.
2. Re-exported universal algebraic lemmas from `Splitting.lean`:
   - `coversDist_split`, `piRooted_add_two_gap`, `piK_add_two_gap`, `piRooted_ge_n_add_2t_sub_2`,
   - `stack_lift_fails`, `piRooted_stack_lift`, `high_stack_kill`.
3. `theta_degree_lower_bound`: Exact integer potential `Θ_{w,r}` giving
   `π_t(G, r) ≥ n + 4t - 2 - deg(w)` for all non-adjacent `(w, r)` and `t ≥ 1`.
4. `petersen_pdll_disproof`, `grid2x2_pdll_disproof`, `grid2x2_exact_dist_price_13`:
   Disproof of Weak & Strong Pointwise Dual-Lifting on the Petersen graph `K(5, 2)` (`mass = 8`)
   and on `Grid2x2_K4_X0` (`mass = 12 = π(G, e_0 + e_1) - 1`, with exact maximality proved!).

## Part 2 — Universal Theorems & Dominating-Support Bounds
5. `forced_empty_target` & `minimal_delivery_cost`.
6. `thm_dominating_support_master`, `cor_dominating_pair_tpc`,
   `cor_dominating_support_inductive`,
   `cor_minimal_tpc_counterexample_support`: least-demand counterexample satisfies `s(D) ≤ n - δ - 1`,
   plus explicit `p4_dominance_not_hereditary` witness showing dominance is not hereditary under `D - e_v`.
7. `thm_cone_upper_bound`, `thm_cone_with_leaf_stc`: Exact STC for all cones with a leaf (`n ≥ 3`):
   `π_t(G) = n + 4t - 3` and `π(G, D) ≤ π_t(G) - s(D) + 1`.
8. `thm_Kn_stc`, `thm_Kn_minus_matching_stc`: Separate complete graphs `K_n` (`n ≥ 2`) and
   `K_n - M` (`n ≥ 4`, nonempty matching `M`): `π_t(K_n - M) = max(n + 2t - 2, 4t)` and
   `π(K_n - M, D) ≤ π_t(K_n - M) - s(D) + 1`.
9. Theorem 3 (`thm_diam2_class1_piK`, `thm_diam2_plus4`, `cor_diam2_prelim_closures`):
   Universal diameter-2 bound `π(G, e_{r₁} + e_{r₂}) ≤ π(G) + 4`, Class-1 `π_t(G) ≥ n + 4t - 3`,
   and preliminary closures for Class-1 and `δ ≤ 2` diameter-2 graphs.
-/

namespace GraphPebbling.PaperF

open GraphPebbling.Core

/-! ## 0. Graph Degree, Neighborhood, and Helper Utilities -/

noncomputable def deg {V : Type} [DecidableEq V] (G : Graph V) (w : V) : Nat :=
  (G.verts.filter (fun v => @decide (G.adj w v) (Classical.propDecidable _))).length

noncomputable def minDeg {V : Type} [DecidableEq V] (G : Graph V) : Nat :=
  G.verts.foldl (fun acc v => min acc (deg G v)) G.order

theorem deg_le_order_sub_one {V : Type} [DecidableEq V] (G : Graph V) (w : V) :
    deg G w + 1 ≤ G.order := by
  classical
  have haux : ∀ l : List V, l.Nodup → w ∈ l →
      (l.filter (fun v => @decide (G.adj w v) (Classical.propDecidable _))).length + 1 ≤ l.length := by
    intro l hnd hw; induction l with
    | nil => cases hw
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hw with rfl | hwr
      · have hirr : ¬ G.adj w w := G.irrefl w
        simp [hirr]
        have hle := List.length_filter_le (fun v => @decide (G.adj w v) (Classical.propDecidable _)) rest
        omega
      · have ih' := ih hnd.2 hwr
        split <;> simp <;> omega
  exact haux G.verts G.nodup (G.complete w)

theorem minDeg_le_deg {V : Type} [DecidableEq V] (G : Graph V) (w : V) :
    minDeg G ≤ deg G w := by
  have hfold : ∀ (l : List V) (acc : Nat),
      l.foldl (fun a v => min a (deg G v)) acc ≤ acc ∧
      ∀ v ∈ l, l.foldl (fun a x => min a (deg G x)) acc ≤ deg G v := by
    intro l; induction l with
    | nil => intro acc; exact ⟨Nat.le_refl acc, by simp⟩
    | cons a rest ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 := ih (min acc (deg G a))
      refine ⟨Nat.le_trans h1.1 (Nat.min_le_left _ _), fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hvr
      · exact Nat.le_trans h1.1 (Nat.min_le_right _ _)
      · exact h1.2 v hvr
  exact (hfold G.verts G.order).2 w (G.complete w)

def IsDominating {V : Type} (G : Graph V) (S : V → Prop) : Prop :=
  ∀ u : V, S u ∨ ∃ v : V, S v ∧ G.adj u v

def HasDiamAtMostTwo {V : Type} (G : Graph V) : Prop :=
  ∀ u v : V, u = v ∨ G.adj u v ∨ ∃ w : V, G.adj u w ∧ G.adj w v

/-- Executing a single pebbling step `u → v` on a board `B` with `2 ≤ B u`. -/
def afterStep {V : Type} [DecidableEq V] (B : Board V) (u v : V) : Board V :=
  fun w => if w = u then B u - 2 else if w = v then B v + 1 else B w

theorem step_afterStep {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} {u v : V}
    (hadj : G.adj u v) (hge : 2 ≤ B u) : Step G B (afterStep B u v) := by
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  refine ⟨u, v, hadj, hge, ?_, ?_, ?_⟩
  · simp [afterStep]; omega
  · simp [afterStep, Ne.symm huv]
  · intro w hwu hwv; simp [afterStep, hwu, hwv]

/-- Executing `k` parallel steps `u → v` (`2 * k ≤ B u`). -/
def afterBatch {V : Type} [DecidableEq V] (B : Board V) (u v : V) (k : Nat) : Board V :=
  fun w => if w = u then B u - 2 * k else if w = v then B v + k else B w

theorem reach_afterBatch {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} {u v : V}
    (hadj : G.adj u v) (k : Nat) (hge : 2 * k ≤ B u) : Reach G B (afterBatch B u v k) := by
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  induction k with
  | zero =>
    have heq : afterBatch B u v 0 = B := by
      funext w; unfold afterBatch; by_cases h1 : w = u; · subst h1; simp
      · by_cases h2 : w = v; · subst h2; simp [h1]
        · simp [h1, h2]
    rw [heq]; exact .refl B
  | succ m ih =>
    have hr1 := ih (by omega)
    have hge2 : 2 ≤ afterBatch B u v m u := by simp [afterBatch]; omega
    have hs := step_afterStep hadj hge2
    have heq : afterStep (afterBatch B u v m) u v = afterBatch B u v (m + 1) := by
      funext w; unfold afterStep afterBatch
      by_cases h1 : w = u
      · subst h1; simp; omega
      · by_cases h2 : w = v
        · subst h2; simp [h1]; omega
        · simp [h1, h2]
    rw [← heq]; exact .tail hr1 hs

/-- Freeze `1` pebble at `v` when `1 ≤ B v` and `1 ≤ D v`: if `B - e_v` covers `D - e_v`, then `B` covers `D`. -/
def decAt {V : Type} [DecidableEq V] (B : Board V) (v : V) : Board V :=
  fun w => if w = v then B v - 1 else B w

theorem mass_decAt {V : Type} [DecidableEq V] (G : Graph V) {B : Board V} {v : V} (hBv : 1 ≤ B v) :
    mass G (decAt B v) + 1 = mass G B := by
  have heq : B = addBoard (decAt B v) (single v 1) := by
    funext w; unfold addBoard decAt single
    by_cases h : w = v; · subst h; simp; omega
    · simp [h]
  have h1 := congrArg (mass G) heq
  rw [mass_add, mass_single] at h1
  exact h1.symm

theorem coversDist_of_decAt {V : Type} [DecidableEq V] (G : Graph V) {B D : Board V} {v : V}
    (hBv : 1 ≤ B v) (hDv : 1 ≤ D v) (hcov : CoversDist G (decAt B v) (decAt D v)) :
    CoversDist G B D := by
  have hB : B = addBoard (decAt B v) (single v 1) := by
    funext w; unfold addBoard decAt single
    by_cases h : w = v; · subst h; simp; omega
    · simp [h]
  have hD : D = addBoard (decAt D v) (single v 1) := by
    funext w; unfold addBoard decAt single
    by_cases h : w = v; · subst h; simp; omega
    · simp [h]
  rw [hB, hD]
  exact coversDist_add G hcov ⟨single v 1, .refl _, leBoard_refl _⟩

theorem supportSize_decAt_ge {V : Type} [DecidableEq V] (G : Graph V) (D : Board V) (v : V) :
    supportSize G D ≤ supportSize G (decAt D v) + 1 := by
  have haux : ∀ l : List V, l.Nodup →
      (l.filter (fun x => decide (0 < D x))).length ≤
      (l.filter (fun x => decide (0 < decAt D v x))).length + (if v ∈ l then 1 else 0) := by
    intro l hnd; induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      simp only [List.filter_cons, List.mem_cons]
      by_cases hav : a = v
      · subst hav
        have hnr : a ∉ rest := hnd.1
        simp only [true_or, ↓reduceIte, hnr] at ih' ⊢
        cases decide (0 < D a) <;> cases decide (0 < decAt D a a) <;> simp <;> omega
      · have hne : v ≠ a := Ne.symm hav
        simp only [hne, false_or]
        have hdec : decAt D v a = D a := by simp [decAt, hav]
        rw [hdec]
        cases decide (0 < D a) <;> simp <;> omega
  have := haux G.verts G.nodup
  simp only [G.complete v, ↓reduceIte] at this
  exact this

theorem filter_len_add_complement {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem total_eq_two_mul_div_add_odd {V : Type} (l : List V) (B : Board V) :
    total l B = 2 * total l (fun v => B v / 2) + (l.filter (fun v => decide (B v % 2 = 1))).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [total_cons, List.filter_cons]
    by_cases hodd : B a % 2 = 1
    · simp only [hodd, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Generic potential invariance helper for vertex-additive potentials `Φ(B) = ∑_v f v (B v)`. -/
theorem additive_potential_step {V : Type} [DecidableEq V] {G : Graph V}
    (f : V → Nat → Nat)
    (hstep : ∀ u v : V, G.adj u v → ∀ x y : Nat, 2 ≤ x → f u (x - 2) + f v (y + 1) ≤ f u x + f v y)
    {A B : Board V} (hs : Step G A B) :
    total G.verts (fun v => f v (B v)) ≤ total G.verts (fun v => f v (A v)) := by
  rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  have hBu : B u = A u - 2 := by omega
  have haux : ∀ l : List V, l.Nodup →
      total l (fun w => f w (B w)) + (if u ∈ l then f u (A u) else 0) + (if v ∈ l then f v (A v) else 0) =
      total l (fun w => f w (A w)) + (if u ∈ l then f u (B u) else 0) + (if v ∈ l then f v (B v) else 0) := by
    intro l hnd; induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      simp only [total_cons, List.mem_cons]
      by_cases hau : a = u
      · subst hau
        have hvu : v ≠ a := Ne.symm huv
        have hnr : a ∉ rest := hnd.1
        simp only [true_or, ↓reduceIte, hnr, hvu, false_or] at ih' ⊢
        omega
      · by_cases hav : a = v
        · subst hav
          have huv' : u ≠ a := huv
          have hnr : a ∉ rest := hnd.1
          simp only [huv', false_or, true_or, ↓reduceIte, hnr] at ih' ⊢
          omega
        · have h1 : u ≠ a := Ne.symm hau
          have h2 : v ≠ a := Ne.symm hav
          have hBa : B a = A a := hoth a hau hav
          simp only [h1, h2, false_or, hBa] at ih' ⊢
          omega
  have hfull := haux G.verts G.nodup
  simp only [G.complete u, G.complete v, ↓reduceIte] at hfull
  have hdrop := hstep u v hadj (A u) (A v) hge
  rw [hBu, hv] at hfull
  omega

theorem additive_potential_reach {V : Type} [DecidableEq V] {G : Graph V}
    (f : V → Nat → Nat)
    (hstep : ∀ u v : V, G.adj u v → ∀ x y : Nat, 2 ≤ x → f u (x - 2) + f v (y + 1) ≤ f u x + f v y)
    {A B : Board V} (hr : Reach G A B) :
    total G.verts (fun v => f v (B v)) ≤ total G.verts (fun v => f v (A v)) := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (additive_potential_step f hstep hs) ih

/-! ## 1. Exclusion Test, Universal Lemmas, and Degree Potential `Θ_{w,r}` -/

/-- **Exclusion Test:**
    For EVERY connected graph `G` and EVERY target distribution `D`,
    `π(G, D) ≤ |D| * π(G)`. Consequently, whenever `π_t(G) = t * π(G)`, TPC holds for all `|D| = t`! -/
theorem piDist_le_mass_mul_pi {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D : Board V) :
    piDist G hconn D ≤ mass G D * piK G hconn 1 := by
  have hgen : ∀ (m : Nat) (D : Board V), mass G D = m → piDist G hconn D ≤ m * piK G hconn 1 := by
    intro m; induction m with
    | zero =>
      intro D hD0
      rw [Nat.zero_mul]
      apply piDist_le_of_upper
      intro B _
      refine ⟨B, .refl B, fun v => ?_⟩
      have hDv : D v = 0 := (total_eq_zero_iff.mp hD0) v (G.complete v)
      rw [hDv]; exact Nat.zero_le _
    | succ r ih =>
      intro D hDm
      have hex : ∃ v ∈ G.verts, 1 ≤ D v := by
        apply Classical.byContradiction; intro hno
        have hz : mass G D = 0 := total_zero_of_all_zero fun v hv => by
          by_cases h1 : 1 ≤ D v
          · exact absurd ⟨v, hv, h1⟩ hno
          · omega
        omega
      rcases hex with ⟨v, _, hDv⟩
      have hDeq : D = addBoard (decAt D v) (single v 1) := by
        funext w; unfold addBoard decAt single
        by_cases h : w = v; · subst h; simp; omega
        · simp [h]
      have hm' : mass G (decAt D v) = r := by
        have := mass_decAt G hDv; omega
      have h1 := piDist_add_le G hconn (decAt D v) (single v 1)
      rw [← hDeq, piDist_single_eq_piRooted] at h1
      have h2 := ih (decAt D v) hm'
      have h3 := piRooted_le_piK G hconn v 1
      rw [Nat.add_mul, Nat.one_mul]
      omega
  exact hgen (mass G D) D rfl

theorem tpc_exclusion_of_piK_eq_mul {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (t : Nat) (heq : piK G hconn t = t * piK G hconn 1)
    (D : Board V) (hD : mass G D = t) :
    piDist G hconn D ≤ piK G hconn t := by
  rw [heq, ← hD]; exact piDist_le_mass_mul_pi G hconn D

/-- Global `+2` gap corollary: `π_{t+1}(G) ≥ π_t(G) + 2` for connected `G` (`n ≥ 2`). -/
theorem piK_add_two_gap {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) (t : Nat) (ht : 1 ≤ t) :
    piK G hconn t + 2 ≤ piK G hconn (t + 1) := by
  have hpos : 0 < piK G hconn t := by
    have hne : ∃ r : V, r ∈ G.verts := by
      cases hv : G.verts with
      | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
      | cons r _ => exact ⟨r, List.Mem.head _⟩
    rcases hne with ⟨r, _⟩
    have h1 := piRooted_ge_n_add_2t_sub_2 G hconn hord r t ht
    have h2 := piRooted_le_piK G hconn r t
    omega
  rcases (piK_spec G hconn t).2 hpos with ⟨r, B, hBm, hfail⟩
  have hr_ge : piK G hconn t ≤ piRooted G hconn r t := by
    have := piRooted_gt_of_fail G hconn r t hfail; omega
  have hgap := piRooted_add_two_gap G hconn hord r t ht
  have hle := piRooted_le_piK G hconn r (t + 1)
  omega

/-- Global minimum bound corollary: `π_t(G) ≥ n + 2t - 2`. -/
theorem piK_ge_n_add_2t_sub_2 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) (t : Nat) (ht : 1 ≤ t) :
    G.order + 2 * t - 2 ≤ piK G hconn t := by
  have hne : ∃ r : V, r ∈ G.verts := by
    cases hv : G.verts with
    | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
    | cons r _ => exact ⟨r, List.Mem.head _⟩
  rcases hne with ⟨r, _⟩
  exact Nat.le_trans (piRooted_ge_n_add_2t_sub_2 G hconn hord r t ht) (piRooted_le_piK G hconn r t)

/-- Stack-Lift corollary: `π_t(G, r) ≥ |C_0| + (t - 1)(C_0 w + 1) + 1`. -/
theorem piRooted_stack_lift {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    {C0 : Board V} {r w : V} (hfail : ¬ Solves G C0 r) (t : Nat) (ht : 1 ≤ t) :
    mass G C0 + (t - 1) * (C0 w + 1) + 1 ≤ piRooted G hconn r t := by
  have hf := stack_lift_fails (w := w) G hfail t ht
  have hgt := piRooted_gt_of_fail G hconn r t hf
  rw [mass_add, mass_single] at hgt
  omega

/-- **Exact Integer Potential `Θ_{w,r}` Degree Bound:**
    For every connected graph `G` of order `n`, every non-adjacent pair `(w, r)` (`w ≠ r` and `¬ G.adj w r`),
    and every `t ≥ 1`,
      `π_t(G, r) ≥ n + 4t - 2 - deg(w)`. -/
theorem theta_degree_lower_bound {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    {w r : V} (hne : w ≠ r) (hnadj : ¬ G.adj w r) (t : Nat) (ht : 1 ≤ t) :
    G.order + 4 * t - 2 - deg G w ≤ piRooted G hconn r t := by
  classical
  -- Potential `f v c`: `4c` at `r`, `2*(c/2)` at `w`, `2c` on `N(w)`, `4*(c/2)` on `R`.
  let f : V → Nat → Nat := fun v c =>
    if v = r then 4 * c
    else if v = w then 2 * (c / 2)
    else if @decide (G.adj w v) (Classical.propDecidable _) then 2 * c
    else 4 * (c / 2)
  have hf_step : ∀ u v : V, G.adj u v → ∀ x y : Nat, 2 ≤ x → f u (x - 2) + f v (y + 1) ≤ f u x + f v y := by
    intro u v hadj x y hx
    have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
    dsimp only [f]
    by_cases hur : u = r
    · subst hur
      have hvr : v ≠ u := Ne.symm huv
      have hvw : v ≠ w := fun h => hnadj (h ▸ G.symm hadj)
      simp only [↓reduceIte, hvr, hvw]
      split <;> omega
    · by_cases huw : u = w
      · subst huw
        have hvr : v ≠ r := fun h => hnadj (h ▸ hadj)
        have hvw : v ≠ u := Ne.symm huv
        have hv_adj : G.adj u v := hadj
        simp only [hur, ↓reduceIte, hvr, hvw, hv_adj, decide_true]
        omega
      · by_cases hu_adj : G.adj w u
        · simp only [hur, huw, hu_adj, decide_true, ↓reduceIte]
          by_cases hvr : v = r
          · subst hvr; simp only [↓reduceIte]; omega
          · by_cases hvw : v = w
            · subst hvw; simp only [hvr, ↓reduceIte]; omega
            · simp only [hvr, hvw, ↓reduceIte]; split <;> omega
        · simp only [hur, huw, hu_adj, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hvr : v = r
          · subst hvr; simp only [↓reduceIte]; omega
          · by_cases hvw : v = w
            · subst hvw; exact absurd (G.symm hadj) hu_adj
            · simp only [hvr, hvw, ↓reduceIte]; split <;> omega
  -- Board `C`: `4t - 1` at `w`, `0` at `r` and `N(w)`, `1` on `R`!
  let C : Board V := fun v =>
    if v = w then 4 * t - 1
    else if v = r then 0
    else if @decide (G.adj w v) (Classical.propDecidable _) then 0
    else 1
  have hCm : mass G C + deg G w + 2 = G.order + 4 * t - 1 := by
    have haux : ∀ l : List V, l.Nodup →
        total l C + (l.filter (fun v => @decide (G.adj w v) (Classical.propDecidable _))).length +
          (if r ∈ l then 1 else 0) + (if w ∈ l then 1 else 0) =
        l.length + (if w ∈ l then 4 * t - 1 else 0) := by
      intro l hnd; induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        have ih' := ih hnd.2
        simp only [total_cons, List.filter_cons, List.length_cons, List.mem_cons]
        by_cases haw : a = w
        · subst haw
          have hirr : ¬ G.adj a a := G.irrefl a
          have hra : r ≠ a := Ne.symm hne
          have hnr : a ∉ rest := hnd.1
          simp only [C, hirr, decide_false, Bool.false_eq_true, ↓reduceIte, true_or, hra, false_or, hnr] at ih' ⊢
          omega
        · by_cases har : a = r
          · subst har
            have hwa : w ≠ a := hne
            have hnr : a ∉ rest := hnd.1
            simp only [C, haw, hnadj, decide_false, Bool.false_eq_true, ↓reduceIte, true_or, hwa, false_or, hnr] at ih' ⊢
            omega
          · have hwa : w ≠ a := Ne.symm haw
            have hra : r ≠ a := Ne.symm har
            simp only [hwa, hra, false_or]
            by_cases hadj : G.adj w a
            · have hCa : C a = 0 := by simp [C, haw, har, hadj]
              rw [hCa]; simp only [hadj, decide_true, ↓reduceIte, List.length_cons]; omega
            · have hCa : C a = 1 := by simp [C, haw, har, hadj]
              rw [hCa]; simp only [hadj, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    have hfull := haux G.verts G.nodup
    simp only [G.complete r, G.complete w, ↓reduceIte] at hfull
    unfold mass deg Graph.order; omega
  have hPhiC : total G.verts (fun v => f v (C v)) = 4 * t - 2 := by
    have hcongr : total G.verts (fun v => f v (C v)) =
        total G.verts (fun v => if v = w then 4 * t - 2 else 0) := by
      apply total_congr; intro v _
      by_cases hvw : v = w
      · subst hvw; simp only [f, C, hne, ↓reduceIte]; omega
      · by_cases hvr : v = r
        · subst hvr; simp [f, C, hvw]
        · by_cases hadj : G.adj w v
          · simp [f, C, hvw, hvr, hadj]
          · simp [f, C, hvw, hvr, hadj]
    rw [hcongr, total_ite_eq G.nodup (G.complete w)]
  have hfail : ¬ Delivers G C r t := by
    rintro ⟨E, hr, hEt⟩
    have h1 := additive_potential_reach f hf_step hr
    have h2 : f r (E r) ≤ total G.verts (fun v => f v (E v)) :=
      le_total_of_mem (f := fun v => f v (E v)) (G.complete r)
    have hfr : f r (E r) = 4 * E r := by simp [f]
    omega
  have hgt := piRooted_gt_of_fail G hconn r t hfail
  omega

/-! ## 2. Disproof of Weak & Strong PDLL on Petersen `K(5, 2)` and `Grid2x2_K4_X0` -/

/-- Exact 10-vertex Petersen graph `K(5, 2)`:
    - `0 = {0,1}` (`r₁`), `1 = {2,3}` (`r₂`),
    - `2 = {3,4}` (`C₂ ∈ N(r₁)`), `3 = {2,4}` (`C₃ ∈ N(r₁)`),
    - `4 = {1,4}` (`R₀ ∈ N(r₂)`), `5 = {0,4}` (`R₁ ∈ N(r₂)`),
    - `6 = {0,2}`, `7 = {1,2}`, `8 = {0,3}`, `9 = {1,3}` (the 2×2 grid `S`). -/
def petersenPair : Fin 10 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (2, 3)
  | ⟨2, _⟩ => (3, 4)
  | ⟨3, _⟩ => (2, 4)
  | ⟨4, _⟩ => (1, 4)
  | ⟨5, _⟩ => (0, 4)
  | ⟨6, _⟩ => (0, 2)
  | ⟨7, _⟩ => (1, 2)
  | ⟨8, _⟩ => (0, 3)
  | ⟨9, _⟩ => (1, 3)

def petersenAdjB (u v : Fin 10) : Bool :=
  let (a, b) := petersenPair u
  let (c, d) := petersenPair v
  decide (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)

def allFin10 : List (Fin 10) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
   ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩]

theorem allFin10_nodup : allFin10.Nodup := by decide
theorem allFin10_complete (v : Fin 10) : v ∈ allFin10 := by
  have hk9 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨
      v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 := by omega
  rcases hk9 with h | h | h | h | h | h | h | h | h | h
  · have : v = ⟨0, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨1, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨2, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨3, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨4, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨5, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨6, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨7, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨8, by decide⟩ := Fin.ext h; subst this; decide
  · have : v = ⟨9, by decide⟩ := Fin.ext h; subst this; decide

def PetersenGraph : Graph (Fin 10) where
  verts := allFin10
  nodup := allFin10_nodup
  complete := allFin10_complete
  adj u v := petersenAdjB u v = true
  irrefl u := by
    have h : allFin10.all (fun x => !petersenAdjB x x) = true := by decide
    have h1 := List.all_eq_true.mp h u (allFin10_complete u)
    simp at h1; simp [h1]
  symm := by
    have h : allFin10.all (fun u => allFin10.all (fun v => !petersenAdjB u v || petersenAdjB v u)) = true := by decide
    intro u v huv
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h u (allFin10_complete u)) v (allFin10_complete v)
    simp [huv] at h1; exact h1

instance instDecPetersenAdj (u v : Fin 10) : Decidable (PetersenGraph.adj u v) :=
  inferInstanceAs (Decidable (petersenAdjB u v = true))

theorem petersen_is_3regular : ∀ v : Fin 10,
    (allFin10.filter (fun w => petersenAdjB v w)).length = 3 := by
  have h : allFin10.all (fun v => (allFin10.filter (fun w => petersenAdjB v w)).length == 3) = true := by decide
  intro v
  have h1 := List.all_eq_true.mp h v (allFin10_complete v)
  simp at h1; exact h1

theorem petersen_diam_le_2 : HasDiamAtMostTwo PetersenGraph := by
  have h : allFin10.all (fun u => allFin10.all (fun v =>
      (u == v) || petersenAdjB u v || allFin10.any (fun w => petersenAdjB u w && petersenAdjB w v))) = true := by decide
  intro u v
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h u (allFin10_complete u)) v (allFin10_complete v)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h1
  rcases h1 with (rfl | hadj) | ⟨w, _, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hadj)
  · exact Or.inr (Or.inr ⟨w, h1, h2⟩)

theorem petersen_connected : Connected PetersenGraph := fun u v => by
  rcases petersen_diam_le_2 u v with rfl | h1 | ⟨w, h1, h2⟩
  · exact ⟨0, .refl _⟩
  · exact ⟨1, .step h1 (.refl _)⟩
  · exact ⟨2, .step h1 (.step h2 (.refl _))⟩

/-- Helper: execute a finite list of directed moves `(u, v)` on a board. -/
def execMoves {V : Type} [DecidableEq V] (B : Board V) : List (V × V) → Board V
  | [] => B
  | (u, v) :: rest => execMoves (afterStep B u v) rest

def validMoves {V : Type} [DecidableEq V] (G : Graph V) (B : Board V) : List (V × V) → Prop
  | [] => True
  | (u, v) :: rest => G.adj u v ∧ 2 ≤ B u ∧ validMoves G (afterStep B u v) rest

theorem reach_execMoves {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} (ms : List (V × V))
    (h : validMoves G B ms) : Reach G B (execMoves B ms) := by
  induction ms generalizing B with
  | nil => exact .refl B
  | cons mv rest ih =>
    rcases mv with ⟨u, v⟩
    exact reach_head (step_afterStep h.1 h.2.1) (ih h.2.2)

/-- The 8-pebble PDLL counterexample board on Petersen `K(5, 2)`:
    `2` pebbles on each of the four grid vertices `6={0,2}, 7={1,2}, 8={0,3}, 9={1,3}`. -/
def petersenPDLLBoard : Board (Fin 10) :=
  fun v => if 6 ≤ v.val then 2 else 0

/-- Shared obstruction for both `PetersenGraph` (`C = 2` on `{6,7,8,9}`) and `Grid2x2_K4_X0` (`C = 3` on `{6,7,8,9}`):
    if `G` has `h` weights `(2,2, 1,1,1,1, 0,0,0,0)` where `{6,7} → 2`, `{8,9} → 3`, `{6,8} → 4`, `{7,9} → 5`,
    `{2,3} → 0`, `{4,5} → 1`, and a board with `0` on `0..5` and `≤ 3` on `6..9` only makes strict potential-preserving moves,
    it CANNOT cover `e_0 + e_1`! -/
private theorem grid2x2_no_joint_delivery
    (G : Graph (Fin 10))
    (hzero_edge : ∀ u v : Fin 10, G.adj u v →
      (u.val ≥ 6 → v.val = 0 ∨ v.val = 1 → False) ∧
      (u.val = 2 ∨ u.val = 3 → v.val = 1 → False) ∧
      (u.val = 4 ∨ u.val = 5 → v.val = 0 → False) ∧
      (u.val = 6 → v.val = 3 ∨ v.val = 5 → False) ∧
      (u.val = 7 → v.val = 3 ∨ v.val = 4 → False) ∧
      (u.val = 8 → v.val = 2 ∨ v.val = 5 → False) ∧
      (u.val = 9 → v.val = 2 ∨ v.val = 4 → False))
    (C : Board (Fin 10))
    (hC_lo : ∀ v : Fin 10, v.val < 6 → C v = 0)
    (hC_hi : ∀ v : Fin 10, 6 ≤ v.val → C v ≤ 3)
    (hno_int_or_even : (∀ u v : Fin 10, G.adj u v → 6 ≤ u.val → 6 ≤ v.val → False) ∨
      (∀ v : Fin 10, 6 ≤ v.val → C v % 2 = 0)) :
    ¬ CoversDist G C (addBoard (single ⟨0, by decide⟩ 1) (single ⟨1, by decide⟩ 1)) := by
  -- Potential `Ψ(X) = 2*(X 0 + X 1) + (X 2 + X 3 + X 4 + X 5) + ∑_{s ≥ 6} (X s / 2)`!
  -- Every legal move satisfies `Ψ(B) ≤ Ψ(A)`, AND if `Ψ(B) = Ψ(A)` then the move MUST be
  -- `s ∈ {6..9} → h ∈ {2..5}` OR `h ∈ {2,3} → 0` OR `h ∈ {4,5} → 1`!
  let potF : Fin 10 → Nat → Nat := fun v c =>
    if v.val < 2 then 2 * c else if v.val < 6 then c else c / 2
  let Ψ : Board (Fin 10) → Nat := fun B => total allFin10 (fun v => potF v (B v))
  have hpot_step : ∀ u v : Fin 10, G.adj u v → ∀ x y : Nat, 2 ≤ x →
      potF u (x - 2) + potF v (y + 1) ≤ potF u x + potF v y := by
    intro u v hadj x y hx
    have h0 := (hzero_edge u v hadj).1
    dsimp only [potF]
    by_cases hu2 : u.val < 2
    · simp only [hu2, ↓reduceIte]
      split
      · omega
      · split <;> omega
    · by_cases hu6 : u.val < 6
      · simp only [hu2, hu6, ↓reduceIte]
        split
        · omega
        · split <;> omega
      · have hv2 : ¬ v.val < 2 := fun h => h0 (by omega) (by omega)
        simp only [hu2, hu6, hv2, ↓reduceIte]; split <;> omega
  -- If `Ψ` is preserved (`Ψ B = Ψ A`), then no move enters `6..9`, no move goes between `2..5`,
  -- and no move leaves `0, 1`!
  -- Track an invariant over `Reach G C B` whenever `Ψ B ≥ 4` (which holds along ANY path to `E ≥ e_0 + e_1`!):
  -- Specifically, define `active S(B)`: for each cell `s ∈ {6..9}`, `used s := if B s ≤ 1 then 1 else 0`,
  -- wait: track exact move-budget invariant:
  -- `B 2 + B 3 + 2 * B 0 ≤ (1 - B 6/2) + (1 - B 7/2) + (1 - B 8/2) + (1 - B 9/2)`?
  -- Even cleaner! Track the 2×2-row-vs-column linear invariant directly on ANY `Ψ`-preserving step!
  -- Actually, since `Ψ(C) ≤ 4` and `Ψ(E) ≥ 4`, EVERY step along `C →* E` has `Ψ(B) = Ψ(A) = 4`!
  -- Characterize ANY `Ψ`-preserving step `A → B` (with `G.verts = allFin10`? Wait: `G` is arbitrary on `Fin 10`!):
  have hΨ_eq : ∀ B : Board (Fin 10), total G.verts (fun v => potF v (B v)) = Ψ B :=
    fun B => total_nodup_perm_eq G.verts allFin10 G.nodup allFin10_nodup (fun a => ⟨fun _ => allFin10_complete a, fun _ => G.complete a⟩) _
  -- Exact strict-drop check: for any `Step G A B` with `Ψ A ≤ Ψ B`, the move `(u, v)` satisfies:
  -- `(6 ≤ u.val ∧ 2 ≤ v.val ∧ v.val < 6) ∨ ((u.val = 2 ∨ u.val = 3) ∧ v.val = 0) ∨ ((u.val = 4 ∨ u.val = 5) ∧ v.val = 1)`!
  have hstrict : ∀ {A B : Board (Fin 10)}, Step G A B → Ψ A ≤ Ψ B →
      (∀ u v : Fin 10, G.adj u v → 6 ≤ u.val → 6 ≤ v.val → A v % 2 = 0) →
      ∃ u v : Fin 10, G.adj u v ∧ 2 ≤ A u ∧ B u + 2 = A u ∧ B v = A v + 1 ∧
        (∀ w, w ≠ u → w ≠ v → B w = A w) ∧
        ((6 ≤ u.val ∧ 2 ≤ v.val ∧ v.val < 6) ∨
         ((u.val = 2 ∨ u.val = 3) ∧ v.val = 0) ∨
         ((u.val = 4 ∨ u.val = 5) ∧ v.val = 1)) := by
    intro A B hs hgeΨ hA_even
    rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
    have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
    have hBu : B u = A u - 2 := by omega
    have haux : ∀ l : List (Fin 10), l.Nodup →
        total l (fun w => potF w (B w)) + (if u ∈ l then potF u (A u) else 0) + (if v ∈ l then potF v (A v) else 0) =
        total l (fun w => potF w (A w)) + (if u ∈ l then potF u (B u) else 0) + (if v ∈ l then potF v (B v) else 0) := by
      intro l hnd; induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd; have ih' := ih hnd.2
        simp only [total_cons, List.mem_cons]
        by_cases hau : a = u
        · subst hau; simp only [true_or, ↓reduceIte, hnd.1, Ne.symm huv, false_or] at ih' ⊢; omega
        · by_cases hav : a = v
          · subst hav; simp only [huv, false_or, true_or, ↓reduceIte, hnd.1] at ih' ⊢; omega
          · simp only [Ne.symm hau, Ne.symm hav, false_or, hoth a hau hav] at ih' ⊢; omega
    have hfull := haux allFin10 allFin10_nodup
    simp only [allFin10_complete u, allFin10_complete v, ↓reduceIte] at hfull
    have hEqPot : potF u (A u) + potF v (A v) ≤ potF u (B u) + potF v (B v) := by
      change Ψ B + potF u (A u) + potF v (A v) = Ψ A + potF u (B u) + potF v (B v) at hfull; omega
    refine ⟨u, v, hadj, hge, hu, hv, hoth, ?_⟩
    have hze := hzero_edge u v hadj
    dsimp only [potF] at hEqPot
    by_cases hu2 : u.val < 2
    · simp only [hu2, ↓reduceIte] at hEqPot
      split at hEqPot
      · omega
      · split at hEqPot <;> omega
    · by_cases hu6 : u.val < 6
      · simp only [hu2, hu6, ↓reduceIte] at hEqPot
        by_cases hv2 : v.val < 2
        · simp only [hv2, ↓reduceIte] at hEqPot
          by_cases hu23 : u.val = 2 ∨ u.val = 3
          · have hv0 : v.val = 0 := by
              by_cases hv1 : v.val = 1; · exact absurd hv1 (hze.2.1 hu23)
              · omega
            exact Or.inr (Or.inl ⟨hu23, hv0⟩)
          · have hu45 : u.val = 4 ∨ u.val = 5 := by omega
            have hv1 : v.val = 1 := by
              by_cases hv0 : v.val = 0; · exact absurd hv0 (hze.2.2.1 hu45)
              · omega
            exact Or.inr (Or.inr ⟨hu45, hv1⟩)
        · simp only [hv2, ↓reduceIte] at hEqPot
          split at hEqPot <;> omega
      · have hv2 : ¬ v.val < 2 := fun h => hze.1 (by omega) (by omega)
        simp only [hu2, hu6, hv2, ↓reduceIte] at hEqPot
        by_cases hv6 : v.val < 6
        · exact Or.inl ⟨by omega, by omega, hv6⟩
        · have hev : A v % 2 = 0 := hA_even u v hadj (by omega) (by omega)
          simp only [hv6, ↓reduceIte] at hEqPot; omega
  let Inv (B : Board (Fin 10)) : Prop :=
    (∀ s : Fin 10, 6 ≤ s.val → B s ≤ 3) ∧
    (∀ u v : Fin 10, G.adj u v → 6 ≤ u.val → 6 ≤ v.val → B v % 2 = 0) ∧
    ∃ (a62 a64 a72 a75 a83 a84 a93 a95 f02 f03 f14 f15 : Nat),
      a62 + a64 + B ⟨6, by decide⟩ / 2 ≤ 1 ∧
      a72 + a75 + B ⟨7, by decide⟩ / 2 ≤ 1 ∧
      a83 + a84 + B ⟨8, by decide⟩ / 2 ≤ 1 ∧
      a93 + a95 + B ⟨9, by decide⟩ / 2 ≤ 1 ∧
      B ⟨0, by decide⟩ = f02 + f03 ∧
      B ⟨1, by decide⟩ = f14 + f15 ∧
      B ⟨2, by decide⟩ + 2 * f02 = a62 + a72 ∧
      B ⟨3, by decide⟩ + 2 * f03 = a83 + a93 ∧
      B ⟨4, by decide⟩ + 2 * f14 = a64 + a84 ∧
      B ⟨5, by decide⟩ + 2 * f15 = a75 + a95
  have hΨ_C : Ψ C ≤ 4 := by
    have hle : total allFin10 (fun v => potF v (C v)) ≤
        total allFin10 (fun v => if 6 ≤ v.val then 1 else 0) := by
      apply total_le_total; intro v _
      by_cases hv6 : 6 ≤ v.val
      · have h1 := hC_hi v hv6; simp only [potF, hv6, show ¬ v.val < 2 by omega, show ¬ v.val < 6 by omega, ↓reduceIte]; omega
      · have h0 := hC_lo v (by omega); simp only [potF, hv6, h0, ↓reduceIte]
        split
        · omega
        · split <;> omega
    have h4 : total allFin10 (fun v => if 6 ≤ v.val then 1 else 0) = 4 := by decide
    change total allFin10 (fun v => potF v (C v)) ≤ 4; omega
  have hInv_C : Inv C := by
    refine ⟨hC_hi, fun u v hadj hu hv => by
        rcases hno_int_or_even with hno | hev
        · exact absurd hv (fun hv' => hno u v hadj hu hv')
        · exact hev v hv,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
    have h0 := hC_lo ⟨0, by decide⟩ (by decide)
    have h1 := hC_lo ⟨1, by decide⟩ (by decide)
    have h2 := hC_lo ⟨2, by decide⟩ (by decide)
    have h3 := hC_lo ⟨3, by decide⟩ (by decide)
    have h4 := hC_lo ⟨4, by decide⟩ (by decide)
    have h5 := hC_lo ⟨5, by decide⟩ (by decide)
    have h6 := hC_hi ⟨6, by decide⟩ (by decide)
    have h7 := hC_hi ⟨7, by decide⟩ (by decide)
    have h8 := hC_hi ⟨8, by decide⟩ (by decide)
    have h9 := hC_hi ⟨9, by decide⟩ (by decide)
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hInv_reach : ∀ {B : Board (Fin 10)}, Reach G C B → 4 ≤ Ψ B → Inv B := by
    intro B hr
    induction hr with
    | refl => intro _; exact hInv_C
    | @tail A B hrA hs ih =>
      intro hΨB
      have hAB : Ψ B ≤ Ψ A := by
        rw [← hΨ_eq B, ← hΨ_eq A]; exact additive_potential_step potF hpot_step hs
      have hAC : Ψ A ≤ Ψ C := by
        rw [← hΨ_eq A, ← hΨ_eq C]; exact additive_potential_reach potF hpot_step hrA
      have hΨA_eq : Ψ A = 4 := by omega
      have hInvA := ih (by omega)
      rcases hInvA with ⟨hAle, hAev, a62, a64, a72, a75, a83, a84, a93, a95, f02, f03, f14, f15,
        h6, h7, h8, h9, h0, h1, h2, h3, h4, h5⟩
      rcases hstrict hs (by omega) hAev with ⟨u, v, hadj, hge, hu, hv, hoth, hcase⟩
      have hze := hzero_edge u v hadj
      have hBle : ∀ s : Fin 10, 6 ≤ s.val → B s ≤ 3 := by
        intro s hs6
        have hvs : s ≠ v := by
          rcases hcase with ⟨_, _, hv6⟩ | ⟨_, hv0⟩ | ⟨_, hv1⟩ <;> (intro heq; subst heq; omega)
        by_cases hus : s = u
        · subst hus; have := hAle s hs6; omega
        · rw [hoth s hus hvs]; exact hAle s hs6
      have hBev : ∀ x y : Fin 10, G.adj x y → 6 ≤ x.val → 6 ≤ y.val → B y % 2 = 0 := by
        intro x y hxy hx6 hy6
        have hvy : y ≠ v := by
          rcases hcase with ⟨_, _, hv6⟩ | ⟨_, hv0⟩ | ⟨_, hv1⟩ <;> (intro heq; subst heq; omega)
        have hAy := hAev x y hxy hx6 hy6
        by_cases huy : y = u
        · subst huy; omega
        · rw [hoth y huy hvy]; exact hAy
      refine ⟨hBle, hBev, ?_⟩
      have hBu_eq : B u = A u - 2 := by omega
      rcases hcase with ⟨hu6, hv2, hv6⟩ | ⟨hu23, hv0⟩ | ⟨hu45, hv1⟩
      · -- `u ∈ {6,7,8,9}` and `v ∈ {2,3,4,5}`:
        have hu_cases : u = ⟨6, by decide⟩ ∨ u = ⟨7, by decide⟩ ∨ u = ⟨8, by decide⟩ ∨ u = ⟨9, by decide⟩ := by
          have := u.isLt; rcases (by omega : u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9) with h | h | h | h
          · left; exact Fin.ext h
          · right; left; exact Fin.ext h
          · right; right; left; exact Fin.ext h
          · right; right; right; exact Fin.ext h
        have hv_cases : v = ⟨2, by decide⟩ ∨ v = ⟨3, by decide⟩ ∨ v = ⟨4, by decide⟩ ∨ v = ⟨5, by decide⟩ := by
          rcases (by omega : v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5) with h | h | h | h
          · left; exact Fin.ext h
          · right; left; exact Fin.ext h
          · right; right; left; exact Fin.ext h
          · right; right; right; exact Fin.ext h
        rcases hu_cases with rfl | rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl | rfl | rfl
        · exact ⟨a62 + 1, a64, a72, a75, a83, a84, a93, a95, f02, f03, f14, f15,
            by rw [hBu_eq]; omega, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hv]; omega, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
        · exact absurd (Or.inl rfl) (hze.2.2.2.1 rfl)
        · exact ⟨a62, a64 + 1, a72, a75, a83, a84, a93, a95, f02, f03, f14, f15,
            by rw [hBu_eq]; omega, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hv]; omega, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
        · exact absurd (Or.inr rfl) (hze.2.2.2.1 rfl)
        · exact ⟨a62, a64, a72 + 1, a75, a83, a84, a93, a95, f02, f03, f14, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hBu_eq]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hv]; omega, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
        · exact absurd (Or.inl rfl) (hze.2.2.2.2.1 rfl)
        · exact absurd (Or.inr rfl) (hze.2.2.2.2.1 rfl)
        · exact ⟨a62, a64, a72, a75 + 1, a83, a84, a93, a95, f02, f03, f14, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hBu_eq]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hv]; omega⟩
        · exact absurd (Or.inl rfl) (hze.2.2.2.2.2.1 rfl)
        · exact ⟨a62, a64, a72, a75, a83 + 1, a84, a93, a95, f02, f03, f14, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hBu_eq]; omega, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hv]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
        · exact ⟨a62, a64, a72, a75, a83, a84 + 1, a93, a95, f02, f03, f14, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hBu_eq]; omega, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hv]; omega, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
        · exact absurd (Or.inr rfl) (hze.2.2.2.2.2.1 rfl)
        · exact absurd (Or.inl rfl) (hze.2.2.2.2.2.2 rfl)
        · exact ⟨a62, a64, a72, a75, a83, a84, a93 + 1, a95, f02, f03, f14, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hBu_eq]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hv]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
        · exact absurd (Or.inr rfl) (hze.2.2.2.2.2.2 rfl)
        · exact ⟨a62, a64, a72, a75, a83, a84, a93, a95 + 1, f02, f03, f14, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hBu_eq]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hv]; omega⟩
      · -- `u ∈ {2, 3}`, `v = 0`
        have hv_eq : v = ⟨0, by decide⟩ := Fin.ext hv0
        subst hv_eq
        rcases hu23 with hu2 | hu3
        · have hu_eq : u = ⟨2, by decide⟩ := Fin.ext hu2; subst hu_eq
          exact ⟨a62, a64, a72, a75, a83, a84, a93, a95, f02 + 1, f03, f14, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hv]; omega, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hBu_eq]; omega, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
        · have hu_eq : u = ⟨3, by decide⟩ := Fin.ext hu3; subst hu_eq
          exact ⟨a62, a64, a72, a75, a83, a84, a93, a95, f02, f03 + 1, f14, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hv]; omega, by rw [hoth _ (by decide) (by decide)]; exact h1,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hBu_eq]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
      · -- `u ∈ {4, 5}`, `v = 1`
        have hv_eq : v = ⟨1, by decide⟩ := Fin.ext hv1
        subst hv_eq
        rcases hu45 with hu4 | hu5
        · have hu_eq : u = ⟨4, by decide⟩ := Fin.ext hu4; subst hu_eq
          exact ⟨a62, a64, a72, a75, a83, a84, a93, a95, f02, f03, f14 + 1, f15,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hv]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hBu_eq]; omega, by rw [hoth _ (by decide) (by decide)]; exact h5⟩
        · have hu_eq : u = ⟨5, by decide⟩ := Fin.ext hu5; subst hu_eq
          exact ⟨a62, a64, a72, a75, a83, a84, a93, a95, f02, f03, f14, f15 + 1,
            by rw [hoth _ (by decide) (by decide)]; exact h6, by rw [hoth _ (by decide) (by decide)]; exact h7,
            by rw [hoth _ (by decide) (by decide)]; exact h8, by rw [hoth _ (by decide) (by decide)]; exact h9,
            by rw [hoth _ (by decide) (by decide)]; exact h0, by rw [hv]; omega,
            by rw [hoth _ (by decide) (by decide)]; exact h2, by rw [hoth _ (by decide) (by decide)]; exact h3,
            by rw [hoth _ (by decide) (by decide)]; exact h4, by rw [hBu_eq]; omega⟩
  -- Now assume `C` covers `e_0 + e_1`, get `E` with `E 0 ≥ 1` and `E 1 ≥ 1`!
  rintro ⟨E, hrE, hEcov⟩
  have hE0 : 1 ≤ E ⟨0, by decide⟩ := by have := hEcov ⟨0, by decide⟩; unfold addBoard single at this; simp at this; exact this
  have hE1 : 1 ≤ E ⟨1, by decide⟩ := by have := hEcov ⟨1, by decide⟩; unfold addBoard single at this; simp at this; exact this
  have hΨE : 4 ≤ Ψ E := by
    have hE0' : 1 ≤ E 0 := hE0
    have hE1' : 1 ≤ E 1 := hE1
    simp [Ψ, allFin10, total, potF]; omega
  rcases hInv_reach hrE hΨE with ⟨_, _, a62, a64, a72, a75, a83, a84, a93, a95, f02, f03, f14, f15,
    h6, h7, h8, h9, h0, h1, h2, h3, h4, h5⟩
  omega

/-- **Petersen `K(5, 2)` Disproof of Weak and Strong PDLL:**
    On the Petersen graph `K(5, 2)` with adjacent targets `r₁ = 0 ({0,1})` and `r₂ = 1 ({2,3})`,
    the 8-pebble board `petersenPDLLBoard` solves `2e_{r₁}` (and `C + e_{r₂} → 2e_{r₁}`),
    solves `2e_{r₂}` (and `C + e_{r₁} → 2e_{r₂}`), yet FAILS `e_{r₁} + e_{r₂}`! -/
theorem petersen_pdll_disproof :
    let r1 : Fin 10 := ⟨0, by decide⟩
    let r2 : Fin 10 := ⟨1, by decide⟩
    let C := petersenPDLLBoard
    PetersenGraph.adj r1 r2 ∧
    mass PetersenGraph C = 8 ∧
    C r1 = 0 ∧ C r2 = 0 ∧
    Delivers PetersenGraph C r1 2 ∧
    Delivers PetersenGraph C r2 2 ∧
    Delivers PetersenGraph (addBoard C (single r2 1)) r1 2 ∧
    Delivers PetersenGraph (addBoard C (single r1 1)) r2 2 ∧
    ¬ CoversDist PetersenGraph C (addBoard (single r1 1) (single r2 1)) := by
  let r1 : Fin 10 := ⟨0, by decide⟩
  let r2 : Fin 10 := ⟨1, by decide⟩
  let C := petersenPDLLBoard
  have hdel1 : Delivers PetersenGraph C r1 2 := by
    let ms : List (Fin 10 × Fin 10) :=
      [(⟨6, by decide⟩, ⟨2, by decide⟩), (⟨7, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩),
       (⟨8, by decide⟩, ⟨3, by decide⟩), (⟨9, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨0, by decide⟩)]
    have hv : validMoves PetersenGraph C ms := by
      dsimp only [ms, validMoves, PetersenGraph, C, petersenPDLLBoard, afterStep]
      repeat (refine ⟨by decide, by decide, ?_⟩)
      trivial
    exact ⟨execMoves C ms, reach_execMoves ms hv, by decide⟩
  have hdel2 : Delivers PetersenGraph C r2 2 := by
    let ms : List (Fin 10 × Fin 10) :=
      [(⟨6, by decide⟩, ⟨4, by decide⟩), (⟨8, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨1, by decide⟩),
       (⟨7, by decide⟩, ⟨5, by decide⟩), (⟨9, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨1, by decide⟩)]
    have hv : validMoves PetersenGraph C ms := by
      dsimp only [ms, validMoves, PetersenGraph, C, petersenPDLLBoard, afterStep]
      repeat (refine ⟨by decide, by decide, ?_⟩)
      trivial
    exact ⟨execMoves C ms, reach_execMoves ms hv, by decide⟩
  have hfail : ¬ CoversDist PetersenGraph C (addBoard (single r1 1) (single r2 1)) := by
    let condB (u v : Fin 10) : Bool :=
      (!(6 ≤ u.val) || !(v.val == 0 || v.val == 1)) &&
      (!(u.val == 2 || u.val == 3) || !(v.val == 1)) &&
      (!(u.val == 4 || u.val == 5) || !(v.val == 0)) &&
      (!(u.val == 6) || !(v.val == 3 || v.val == 5)) &&
      (!(u.val == 7) || !(v.val == 3 || v.val == 4)) &&
      (!(u.val == 8) || !(v.val == 2 || v.val == 5)) &&
      (!(u.val == 9) || !(v.val == 2 || v.val == 4))
    have hcheck : allFin10.all (fun u => allFin10.all (fun v => !petersenAdjB u v || condB u v)) = true := by decide
    have hze : ∀ u v : Fin 10, PetersenGraph.adj u v →
        (u.val ≥ 6 → v.val = 0 ∨ v.val = 1 → False) ∧
        (u.val = 2 ∨ u.val = 3 → v.val = 1 → False) ∧
        (u.val = 4 ∨ u.val = 5 → v.val = 0 → False) ∧
        (u.val = 6 → v.val = 3 ∨ v.val = 5 → False) ∧
        (u.val = 7 → v.val = 3 ∨ v.val = 4 → False) ∧
        (u.val = 8 → v.val = 2 ∨ v.val = 5 → False) ∧
        (u.val = 9 → v.val = 2 ∨ v.val = 4 → False) := by
      intro u v hadj
      dsimp only [PetersenGraph] at hadj
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcheck u (allFin10_complete u)) v (allFin10_complete v)
      simp only [hadj, Bool.not_true, Bool.false_or, condB, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h1
      omega
    have hlo : ∀ v : Fin 10, v.val < 6 → C v = 0 := fun v hv => by simp [C, petersenPDLLBoard, show ¬ 6 ≤ v.val by omega]
    have hhi : ∀ v : Fin 10, 6 ≤ v.val → C v ≤ 3 := fun v hv => by simp [C, petersenPDLLBoard, hv]
    exact grid2x2_no_joint_delivery PetersenGraph hze C hlo hhi (Or.inr fun v hv => by simp [C, petersenPDLLBoard, hv])
  refine ⟨by decide, by decide, rfl, rfl, hdel1, hdel2,
    delivers_mono PetersenGraph (fun v => Nat.le_add_right _ _) hdel1,
    delivers_mono PetersenGraph (fun v => Nat.le_add_right _ _) hdel2, hfail⟩

/-- `Grid2x2_K4_X0` (10-vertex graph with central `K_4` and 4 degree-2 outer vertices):
    Same 10 vertices (`0=r₁`, `1=r₂`, `{2,3} ~ 0`, `{4,5} ~ 1`, `{2,3,4,5} = K_4`, `0 ~ 1`,
    and `6~{2,4}, 7~{2,5}, 8~{3,4}, 9~{3,5}` with NO edges inside `{6,7,8,9}`). -/
def grid2x2AdjB (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 1 && (b == 4 || b == 5)) ||
  (2 ≤ a && a < b && b ≤ 5) ||
  (a == 2 && (b == 6 || b == 7)) ||
  (a == 3 && (b == 8 || b == 9)) ||
  (a == 4 && (b == 6 || b == 8)) ||
  (a == 5 && (b == 7 || b == 9))

def Grid2x2Graph : Graph (Fin 10) where
  verts := allFin10
  nodup := allFin10_nodup
  complete := allFin10_complete
  adj u v := grid2x2AdjB u v = true
  irrefl u := by
    have h : allFin10.all (fun x => !grid2x2AdjB x x) = true := by decide
    have h1 := List.all_eq_true.mp h u (allFin10_complete u)
    simp at h1; simp [h1]
  symm := by
    have h : allFin10.all (fun u => allFin10.all (fun v => !grid2x2AdjB u v || grid2x2AdjB v u)) = true := by decide
    intro u v huv
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h u (allFin10_complete u)) v (allFin10_complete v)
    simp [huv] at h1; exact h1

instance instDecGrid2x2Adj (u v : Fin 10) : Decidable (Grid2x2Graph.adj u v) :=
  inferInstanceAs (Decidable (grid2x2AdjB u v = true))

def grid2x2PDLLBoard : Board (Fin 10) :=
  fun v => if 6 ≤ v.val then 3 else 0

/-- **`Grid2x2_K4_X0` Maximum-Mass PDLL Counterexample:**
    On `Grid2x2Graph`, `C3 = [0,0,0,0,0,0,3,3,3,3]` (mass `12`) solves `2e_0`, solves `2e_1`,
    fails `e_0 + e_1`, AND has MAXIMUM losing mass: `HasExactDistPrice Grid2x2Graph (e_0 + e_1) 13`! -/
theorem grid2x2_pdll_disproof_and_exact_price :
    let r1 : Fin 10 := ⟨0, by decide⟩
    let r2 : Fin 10 := ⟨1, by decide⟩
    let C := grid2x2PDLLBoard
    mass Grid2x2Graph C = 12 ∧
    Delivers Grid2x2Graph C r1 2 ∧
    Delivers Grid2x2Graph C r2 2 ∧
    ¬ CoversDist Grid2x2Graph C (addBoard (single r1 1) (single r2 1)) ∧
    HasExactDistPrice Grid2x2Graph (addBoard (single r1 1) (single r2 1)) 13 := by
  let r1 : Fin 10 := ⟨0, by decide⟩
  let r2 : Fin 10 := ⟨1, by decide⟩
  let C := grid2x2PDLLBoard
  have hdel1 : Delivers Grid2x2Graph C r1 2 := by
    let ms : List (Fin 10 × Fin 10) :=
      [(⟨6, by decide⟩, ⟨2, by decide⟩), (⟨7, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩),
       (⟨8, by decide⟩, ⟨3, by decide⟩), (⟨9, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨0, by decide⟩)]
    have hv : validMoves Grid2x2Graph C ms := by
      dsimp only [ms, validMoves, Grid2x2Graph, C, grid2x2PDLLBoard, afterStep]
      repeat (refine ⟨by decide, by decide, ?_⟩)
      trivial
    exact ⟨execMoves C ms, reach_execMoves ms hv, by decide⟩
  have hdel2 : Delivers Grid2x2Graph C r2 2 := by
    let ms : List (Fin 10 × Fin 10) :=
      [(⟨6, by decide⟩, ⟨4, by decide⟩), (⟨8, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨1, by decide⟩),
       (⟨7, by decide⟩, ⟨5, by decide⟩), (⟨9, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨1, by decide⟩)]
    have hv : validMoves Grid2x2Graph C ms := by
      dsimp only [ms, validMoves, Grid2x2Graph, C, grid2x2PDLLBoard, afterStep]
      repeat (refine ⟨by decide, by decide, ?_⟩)
      trivial
    exact ⟨execMoves C ms, reach_execMoves ms hv, by decide⟩
  have hfail : ¬ CoversDist Grid2x2Graph C (addBoard (single r1 1) (single r2 1)) := by
    let condB (u v : Fin 10) : Bool :=
      (!(6 ≤ u.val) || !(v.val == 0 || v.val == 1)) &&
      (!(u.val == 2 || u.val == 3) || !(v.val == 1)) &&
      (!(u.val == 4 || u.val == 5) || !(v.val == 0)) &&
      (!(u.val == 6) || !(v.val == 3 || v.val == 5)) &&
      (!(u.val == 7) || !(v.val == 3 || v.val == 4)) &&
      (!(u.val == 8) || !(v.val == 2 || v.val == 5)) &&
      (!(u.val == 9) || !(v.val == 2 || v.val == 4))
    have hcheck : allFin10.all (fun u => allFin10.all (fun v => !grid2x2AdjB u v || condB u v)) = true := by decide
    have hze : ∀ u v : Fin 10, Grid2x2Graph.adj u v →
        (u.val ≥ 6 → v.val = 0 ∨ v.val = 1 → False) ∧
        (u.val = 2 ∨ u.val = 3 → v.val = 1 → False) ∧
        (u.val = 4 ∨ u.val = 5 → v.val = 0 → False) ∧
        (u.val = 6 → v.val = 3 ∨ v.val = 5 → False) ∧
        (u.val = 7 → v.val = 3 ∨ v.val = 4 → False) ∧
        (u.val = 8 → v.val = 2 ∨ v.val = 5 → False) ∧
        (u.val = 9 → v.val = 2 ∨ v.val = 4 → False) := by
      intro u v hadj
      dsimp only [Grid2x2Graph] at hadj
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcheck u (allFin10_complete u)) v (allFin10_complete v)
      simp only [hadj, Bool.not_true, Bool.false_or, condB, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h1
      omega
    have hlo : ∀ v : Fin 10, v.val < 6 → C v = 0 := fun v hv => by simp [C, grid2x2PDLLBoard, show ¬ 6 ≤ v.val by omega]
    have hhi : ∀ v : Fin 10, 6 ≤ v.val → C v ≤ 3 := fun v hv => by simp [C, grid2x2PDLLBoard, hv]
    have hno_int : ∀ u v : Fin 10, Grid2x2Graph.adj u v → 6 ≤ u.val → 6 ≤ v.val → False := by
      have hc : allFin10.all (fun u => allFin10.all (fun v => !grid2x2AdjB u v || !(6 ≤ u.val && 6 ≤ v.val))) = true := by decide
      intro u v hadj hu hv
      dsimp only [Grid2x2Graph] at hadj
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc u (allFin10_complete u)) v (allFin10_complete v)
      simp [hadj, hu, hv] at h1
    exact grid2x2_no_joint_delivery Grid2x2Graph hze C hlo hhi (Or.inl hno_int)
  -- Upper bound `HasDistUpper Grid2x2Graph (e_0 + e_1) 13`:
  have hsol_root : ∀ (B : Board (Fin 10)), 12 ≤ mass Grid2x2Graph B →
      Solves Grid2x2Graph B r1 ∧ Solves Grid2x2Graph B r2 := by
    intro B hBm
    have hsum : B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 + B 8 + B 9 = mass Grid2x2Graph B := by
      have hm : mass Grid2x2Graph B = B 0 + (B 1 + (B 2 + (B 3 + (B 4 + (B 5 + (B 6 + (B 7 + (B 8 + (B 9 + 0))))))))) := rfl
      omega
    have h0_fast : ∀ X : Board (Fin 10),
        1 ≤ X 0 ∨ 2 ≤ X 1 ∨ 2 ≤ X 2 ∨ 2 ≤ X 3 ∨ 4 ≤ X 4 ∨ 4 ≤ X 5 → Solves Grid2x2Graph X r1 := by
      intro X h
      rcases h with h | h | h | h | h | h
      · exact ⟨X, .refl X, h⟩
      · exact ⟨afterStep X 1 r1, reach_step (step_afterStep (by decide) h), by simp [afterStep, r1]⟩
      · exact ⟨afterStep X 2 r1, reach_step (step_afterStep (by decide) h), by simp [afterStep, r1]⟩
      · exact ⟨afterStep X 3 r1, reach_step (step_afterStep (by decide) h), by simp [afterStep, r1]⟩
      · let X1 := afterBatch X 4 2 2
        have hr1 := reach_afterBatch (G := Grid2x2Graph) (u := (4 : Fin 10)) (v := (2 : Fin 10)) (by decide) 2 (by omega)
        have hX12 : 2 ≤ X1 2 := by simp [X1, afterBatch]
        exact ⟨afterStep X1 2 r1, .tail hr1 (step_afterStep (by decide) hX12), by simp [afterStep, r1]⟩
      · let X1 := afterBatch X 5 2 2
        have hr1 := reach_afterBatch (G := Grid2x2Graph) (u := (5 : Fin 10)) (v := (2 : Fin 10)) (by decide) 2 (by omega)
        have hX12 : 2 ≤ X1 2 := by simp [X1, afterBatch]
        exact ⟨afterStep X1 2 r1, .tail hr1 (step_afterStep (by decide) hX12), by simp [afterStep, r1]⟩
    have h1_fast : ∀ X : Board (Fin 10),
        1 ≤ X 1 ∨ 2 ≤ X 0 ∨ 2 ≤ X 4 ∨ 2 ≤ X 5 ∨ 4 ≤ X 2 ∨ 4 ≤ X 3 → Solves Grid2x2Graph X r2 := by
      intro X h
      rcases h with h | h | h | h | h | h
      · exact ⟨X, .refl X, h⟩
      · exact ⟨afterStep X 0 r2, reach_step (step_afterStep (by decide) h), by simp [afterStep, r2]⟩
      · exact ⟨afterStep X 4 r2, reach_step (step_afterStep (by decide) h), by simp [afterStep, r2]⟩
      · exact ⟨afterStep X 5 r2, reach_step (step_afterStep (by decide) h), by simp [afterStep, r2]⟩
      · let X1 := afterBatch X 2 4 2
        have hr1 := reach_afterBatch (G := Grid2x2Graph) (u := (2 : Fin 10)) (v := (4 : Fin 10)) (by decide) 2 (by omega)
        have hX14 : 2 ≤ X1 4 := by simp [X1, afterBatch]
        exact ⟨afterStep X1 4 r2, .tail hr1 (step_afterStep (by decide) hX14), by simp [afterStep, r2]⟩
      · let X1 := afterBatch X 3 4 2
        have hr1 := reach_afterBatch (G := Grid2x2Graph) (u := (3 : Fin 10)) (v := (4 : Fin 10)) (by decide) 2 (by omega)
        have hX14 : 2 ≤ X1 4 := by simp [X1, afterBatch]
        exact ⟨afterStep X1 4 r2, .tail hr1 (step_afterStep (by decide) hX14), by simp [afterStep, r2]⟩
    constructor
    · let B1 := afterBatch B 6 2 (B 6 / 2)
      let B2 := afterBatch B1 7 2 (B1 7 / 2)
      let B3 := afterBatch B2 8 3 (B2 8 / 2)
      let B4 := afterBatch B3 9 3 (B3 9 / 2)
      have hr : Reach Grid2x2Graph B B4 :=
        reach_trans (reach_trans (reach_afterBatch (by decide) _ (Nat.mul_div_le _ 2))
          (reach_afterBatch (by decide) _ (Nat.mul_div_le _ 2)))
          (reach_trans (reach_afterBatch (by decide) _ (Nat.mul_div_le _ 2))
          (reach_afterBatch (by decide) _ (Nat.mul_div_le _ 2)))
      by_cases hf : 1 ≤ B4 0 ∨ 2 ≤ B4 1 ∨ 2 ≤ B4 2 ∨ 2 ≤ B4 3 ∨ 4 ≤ B4 4 ∨ 4 ≤ B4 5
      · rcases h0_fast B4 hf with ⟨E, hrE, hE⟩; exact ⟨E, reach_trans hr hrE, hE⟩
      · have hB4_vals : B4 0 = B 0 ∧ B4 1 = B 1 ∧ B4 4 = B 4 ∧ B4 5 = B 5 ∧
            B4 2 = B 2 + B 6 / 2 + B 7 / 2 ∧ B4 3 = B 3 + B 8 / 2 + B 9 / 2 := by
          simp only [B4, B3, B2, B1, afterBatch]; simp
        by_cases h42 : 2 ≤ B4 4 ∧ 1 ≤ B4 2
        · let B5 := afterStep B4 4 2
          rcases h0_fast B5 (Or.inr (Or.inr (Or.inl (by simp [B5, afterStep]; omega)))) with ⟨E, hrE, hE⟩
          exact ⟨E, reach_trans (.tail hr (step_afterStep (by decide) h42.1)) hrE, hE⟩
        · by_cases h43 : 2 ≤ B4 4 ∧ 1 ≤ B4 3
          · let B5 := afterStep B4 4 3
            rcases h0_fast B5 (Or.inr (Or.inr (Or.inr (Or.inl (by simp [B5, afterStep]; omega))))) with ⟨E, hrE, hE⟩
            exact ⟨E, reach_trans (.tail hr (step_afterStep (by decide) h43.1)) hrE, hE⟩
          · by_cases h52 : 2 ≤ B4 5 ∧ 1 ≤ B4 2
            · let B5 := afterStep B4 5 2
              rcases h0_fast B5 (Or.inr (Or.inr (Or.inl (by simp [B5, afterStep]; omega)))) with ⟨E, hrE, hE⟩
              exact ⟨E, reach_trans (.tail hr (step_afterStep (by decide) h52.1)) hrE, hE⟩
            · by_cases h53 : 2 ≤ B4 5 ∧ 1 ≤ B4 3
              · let B5 := afterStep B4 5 3
                rcases h0_fast B5 (Or.inr (Or.inr (Or.inr (Or.inl (by simp [B5, afterStep]; omega))))) with ⟨E, hrE, hE⟩
                exact ⟨E, reach_trans (.tail hr (step_afterStep (by decide) h53.1)) hrE, hE⟩
              · by_cases h45 : 2 ≤ B4 4 ∧ 2 ≤ B4 5
                · let B5 := afterStep B4 4 2
                  let B6 := afterStep B5 5 2
                  have hr56 : Reach Grid2x2Graph B4 B6 :=
                    .tail (reach_step (step_afterStep (by decide) h45.1))
                          (step_afterStep (by decide) (by simp [afterStep]; omega))
                  rcases h0_fast B6 (Or.inr (Or.inr (Or.inl (by simp [B6, B5, afterStep])))) with ⟨E, hrE, hE⟩
                  exact ⟨E, reach_trans (reach_trans hr hr56) hrE, hE⟩
                · exfalso; omega
    · let B1 := afterBatch B 6 4 (B 6 / 2)
      let B2 := afterBatch B1 8 4 (B1 8 / 2)
      let B3 := afterBatch B2 7 5 (B2 7 / 2)
      let B4 := afterBatch B3 9 5 (B3 9 / 2)
      have hr : Reach Grid2x2Graph B B4 :=
        reach_trans (reach_trans (reach_afterBatch (by decide) _ (Nat.mul_div_le _ 2))
          (reach_afterBatch (by decide) _ (Nat.mul_div_le _ 2)))
          (reach_trans (reach_afterBatch (by decide) _ (Nat.mul_div_le _ 2))
          (reach_afterBatch (by decide) _ (Nat.mul_div_le _ 2)))
      by_cases hf : 1 ≤ B4 1 ∨ 2 ≤ B4 0 ∨ 2 ≤ B4 4 ∨ 2 ≤ B4 5 ∨ 4 ≤ B4 2 ∨ 4 ≤ B4 3
      · rcases h1_fast B4 hf with ⟨E, hrE, hE⟩; exact ⟨E, reach_trans hr hrE, hE⟩
      · have hB4_vals : B4 0 = B 0 ∧ B4 1 = B 1 ∧ B4 2 = B 2 ∧ B4 3 = B 3 ∧
            B4 4 = B 4 + B 6 / 2 + B 8 / 2 ∧ B4 5 = B 5 + B 7 / 2 + B 9 / 2 := by
          simp only [B4, B3, B2, B1, afterBatch]; simp
        by_cases h24 : 2 ≤ B4 2 ∧ 1 ≤ B4 4
        · let B5 := afterStep B4 2 4
          rcases h1_fast B5 (Or.inr (Or.inr (Or.inl (by simp [B5, afterStep]; omega)))) with ⟨E, hrE, hE⟩
          exact ⟨E, reach_trans (.tail hr (step_afterStep (by decide) h24.1)) hrE, hE⟩
        · by_cases h25 : 2 ≤ B4 2 ∧ 1 ≤ B4 5
          · let B5 := afterStep B4 2 5
            rcases h1_fast B5 (Or.inr (Or.inr (Or.inr (Or.inl (by simp [B5, afterStep]; omega))))) with ⟨E, hrE, hE⟩
            exact ⟨E, reach_trans (.tail hr (step_afterStep (by decide) h25.1)) hrE, hE⟩
          · by_cases h34 : 2 ≤ B4 3 ∧ 1 ≤ B4 4
            · let B5 := afterStep B4 3 4
              rcases h1_fast B5 (Or.inr (Or.inr (Or.inl (by simp [B5, afterStep]; omega)))) with ⟨E, hrE, hE⟩
              exact ⟨E, reach_trans (.tail hr (step_afterStep (by decide) h34.1)) hrE, hE⟩
            · by_cases h35 : 2 ≤ B4 3 ∧ 1 ≤ B4 5
              · let B5 := afterStep B4 3 5
                rcases h1_fast B5 (Or.inr (Or.inr (Or.inr (Or.inl (by simp [B5, afterStep]; omega))))) with ⟨E, hrE, hE⟩
                exact ⟨E, reach_trans (.tail hr (step_afterStep (by decide) h35.1)) hrE, hE⟩
              · by_cases h23 : 2 ≤ B4 2 ∧ 2 ≤ B4 3
                · let B5 := afterStep B4 2 4
                  let B6 := afterStep B5 3 4
                  have hr56 : Reach Grid2x2Graph B4 B6 :=
                    .tail (reach_step (step_afterStep (by decide) h23.1))
                          (step_afterStep (by decide) (by simp [afterStep]; omega))
                  rcases h1_fast B6 (Or.inr (Or.inr (Or.inl (by simp [B6, B5, afterStep])))) with ⟨E, hrE, hE⟩
                  exact ⟨E, reach_trans (reach_trans hr hr56) hrE, hE⟩
                · exfalso; omega
  -- Now prove `HasDistUpper Grid2x2Graph (e_0 + e_1) 13`!
  have hup13 : HasDistUpper Grid2x2Graph (addBoard (single r1 1) (single r2 1)) 13 := by
    intro B hBm
    have hsum : B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 + B 8 + B 9 = mass Grid2x2Graph B := by
      have hm : mass Grid2x2Graph B = B 0 + (B 1 + (B 2 + (B 3 + (B 4 + (B 5 + (B 6 + (B 7 + (B 8 + (B 9 + 0))))))))) := rfl
      omega
    by_cases h0 : 1 ≤ B r1
    · have hcov := (hsol_root (decAt B r1) (by have := mass_decAt Grid2x2Graph h0; omega)).2
      exact (coversDist_split Grid2x2Graph B (single r1 1) (single r2 1)).mpr
        ⟨single r1 1, decAt B r1, fun v => by
          by_cases hv : v = r1
          · subst hv; simp [addBoard, single, decAt]; omega
          · simp [addBoard, single, decAt, hv],
         ⟨single r1 1, .refl _, leBoard_refl _⟩, delivers_iff_coversDist_single.mp hcov⟩
    · by_cases h1 : 1 ≤ B r2
      · have hcov := (hsol_root (decAt B r2) (by have := mass_decAt Grid2x2Graph h1; omega)).1
        exact (coversDist_split Grid2x2Graph B (single r1 1) (single r2 1)).mpr
          ⟨decAt B r2, single r2 1, fun v => by
            by_cases hv : v = r2
            · subst hv; simp [addBoard, single, decAt]; omega
            · simp [addBoard, single, decAt, hv],
           delivers_iff_coversDist_single.mp hcov, ⟨single r2 1, .refl _, leBoard_refl _⟩⟩
      · have hB0_eq : B 0 = 0 := by change B r1 = 0; omega
        have hB1_eq : B 1 = 0 := by change B r2 = 0; omega
        have hK4_cover : ∀ Y : Board (Fin 10),
            ((2 ≤ Y 2 ∨ 2 ≤ Y 3) ∧ (2 ≤ Y 4 ∨ 2 ≤ Y 5)) ∨ 7 ≤ Y 2 + Y 3 + Y 4 + Y 5 →
            CoversDist Grid2x2Graph Y (addBoard (single r1 1) (single r2 1)) := by
          intro Y hY
          have hdirect : ∀ Z : Board (Fin 10), (2 ≤ Z 2 ∨ 2 ≤ Z 3) → (2 ≤ Z 4 ∨ 2 ≤ Z 5) →
              CoversDist Grid2x2Graph Z (addBoard (single r1 1) (single r2 1)) := by
            intro Z h23 h45
            rcases h23 with h2 | h3 <;> rcases h45 with h4 | h5
            · let Z1 := afterStep Z 2 r1
              let Z2 := afterStep Z1 4 r2
              refine ⟨Z2, .tail (reach_step (step_afterStep (by decide) h2))
                (step_afterStep (by decide) (by simp [afterStep, r1]; omega)), fun v => ?_⟩
              by_cases hv0 : v = r1
              · subst hv0; simp [Z2, Z1, afterStep, addBoard, single, r1, r2]
              · by_cases hv1 : v = r2
                · subst hv1; simp [Z2, Z1, afterStep, addBoard, single, r1, r2]
                · simp [addBoard, single, hv0, hv1]
            · let Z1 := afterStep Z 2 r1
              let Z2 := afterStep Z1 5 r2
              refine ⟨Z2, .tail (reach_step (step_afterStep (by decide) h2))
                (step_afterStep (by decide) (by simp [afterStep, r1]; omega)), fun v => ?_⟩
              by_cases hv0 : v = r1
              · subst hv0; simp [Z2, Z1, afterStep, addBoard, single, r1, r2]
              · by_cases hv1 : v = r2
                · subst hv1; simp [Z2, Z1, afterStep, addBoard, single, r1, r2]
                · simp [addBoard, single, hv0, hv1]
            · let Z1 := afterStep Z 3 r1
              let Z2 := afterStep Z1 4 r2
              refine ⟨Z2, .tail (reach_step (step_afterStep (by decide) h3))
                (step_afterStep (by decide) (by simp [afterStep, r1]; omega)), fun v => ?_⟩
              by_cases hv0 : v = r1
              · subst hv0; simp [Z2, Z1, afterStep, addBoard, single, r1, r2]
              · by_cases hv1 : v = r2
                · subst hv1; simp [Z2, Z1, afterStep, addBoard, single, r1, r2]
                · simp [addBoard, single, hv0, hv1]
            · let Z1 := afterStep Z 3 r1
              let Z2 := afterStep Z1 5 r2
              refine ⟨Z2, .tail (reach_step (step_afterStep (by decide) h3))
                (step_afterStep (by decide) (by simp [afterStep, r1]; omega)), fun v => ?_⟩
              by_cases hv0 : v = r1
              · subst hv0; simp [Z2, Z1, afterStep, addBoard, single, r1, r2]
              · by_cases hv1 : v = r2
                · subst hv1; simp [Z2, Z1, afterStep, addBoard, single, r1, r2]
                · simp [addBoard, single, hv0, hv1]
          rcases hY with ⟨h23, h45⟩ | h7
          · exact hdirect Y h23 h45
          · by_cases h23 : 2 ≤ Y 2 ∨ 2 ≤ Y 3
            · by_cases h45 : 2 ≤ Y 4 ∨ 2 ≤ Y 5
              · exact hdirect Y h23 h45
              · by_cases h2_6 : 6 ≤ Y 2
                · let Y1 := afterBatch Y 2 4 2
                  rcases hdirect Y1 (Or.inl (by simp [Y1, afterBatch]; omega)) (Or.inl (by simp [Y1, afterBatch])) with ⟨E, hrE, hE⟩
                  exact ⟨E, reach_trans (reach_afterBatch (by decide) 2 (by omega)) hrE, hE⟩
                · by_cases h3_6 : 6 ≤ Y 3
                  · let Y1 := afterBatch Y 3 4 2
                    rcases hdirect Y1 (Or.inr (by simp [Y1, afterBatch]; omega)) (Or.inl (by simp [Y1, afterBatch])) with ⟨E, hrE, hE⟩
                    exact ⟨E, reach_trans (reach_afterBatch (by decide) 2 (by omega)) hrE, hE⟩
                  · by_cases h24 : 4 ≤ Y 2 ∧ 2 ≤ Y 3
                    · let Y1 := afterBatch Y 2 4 2
                      rcases hdirect Y1 (Or.inr (by simp [Y1, afterBatch]; omega)) (Or.inl (by simp [Y1, afterBatch])) with ⟨E, hrE, hE⟩
                      exact ⟨E, reach_trans (reach_afterBatch (by decide) 2 (by omega)) hrE, hE⟩
                    · by_cases h34 : 4 ≤ Y 3 ∧ 2 ≤ Y 2
                      · let Y1 := afterBatch Y 3 4 2
                        rcases hdirect Y1 (Or.inl (by simp [Y1, afterBatch]; omega)) (Or.inl (by simp [Y1, afterBatch])) with ⟨E, hrE, hE⟩
                        exact ⟨E, reach_trans (reach_afterBatch (by decide) 2 (by omega)) hrE, hE⟩
                      · have h45_1 : 1 ≤ Y 4 ∨ 1 ≤ Y 5 := by omega
                        have hpick : ∀ h : Fin 10, (h = 4 ∨ h = 5) → 1 ≤ Y h →
                            CoversDist Grid2x2Graph Y (addBoard (single r1 1) (single r2 1)) := by
                          intro h hh hYh
                          have hadj2h : Grid2x2Graph.adj 2 h := by rcases hh with rfl | rfl <;> decide
                          have hadj3h : Grid2x2Graph.adj 3 h := by rcases hh with rfl | rfl <;> decide
                          by_cases h2_4 : 4 ≤ Y 2
                          · let Y1 := afterStep Y 2 h
                            have h1_45 : 2 ≤ Y1 4 ∨ 2 ≤ Y1 5 := by
                              rcases hh with rfl | rfl
                              · left; simp [Y1, afterStep]; omega
                              · right; simp [Y1, afterStep]; omega
                            rcases hdirect Y1 (Or.inl (by simp [Y1, afterStep]; omega)) h1_45 with ⟨E, hrE, hE⟩
                            exact ⟨E, reach_head (step_afterStep hadj2h (by omega)) hrE, hE⟩
                          · by_cases h3_4 : 4 ≤ Y 3
                            · let Y1 := afterStep Y 3 h
                              have h1_45 : 2 ≤ Y1 4 ∨ 2 ≤ Y1 5 := by
                                rcases hh with rfl | rfl
                                · left; simp [Y1, afterStep]; omega
                                · right; simp [Y1, afterStep]; omega
                              rcases hdirect Y1 (Or.inr (by simp [Y1, afterStep]; omega)) h1_45 with ⟨E, hrE, hE⟩
                              exact ⟨E, reach_head (step_afterStep hadj3h (by omega)) hrE, hE⟩
                            · have h22 : 2 ≤ Y 2 ∧ 2 ≤ Y 3 := by omega
                              let Y1 := afterStep Y 2 h
                              have h1_45 : 2 ≤ Y1 4 ∨ 2 ≤ Y1 5 := by
                                rcases hh with rfl | rfl
                                · left; simp [Y1, afterStep]; omega
                                · right; simp [Y1, afterStep]; omega
                              have h1_3 : 2 ≤ Y1 3 := by
                                rcases hh with rfl | rfl <;> simp [Y1, afterStep] <;> omega
                              rcases hdirect Y1 (Or.inr h1_3) h1_45 with ⟨E, hrE, hE⟩
                              exact ⟨E, reach_head (step_afterStep hadj2h h22.1) hrE, hE⟩
                        rcases h45_1 with h4 | h5
                        · exact hpick 4 (Or.inl rfl) h4
                        · exact hpick 5 (Or.inr rfl) h5
            · by_cases h4_6 : 6 ≤ Y 4
              · let Y1 := afterBatch Y 4 2 2
                rcases hdirect Y1 (Or.inl (by simp [Y1, afterBatch])) (Or.inl (by simp [Y1, afterBatch]; omega)) with ⟨E, hrE, hE⟩
                exact ⟨E, reach_trans (reach_afterBatch (by decide) 2 (by omega)) hrE, hE⟩
              · by_cases h5_6 : 6 ≤ Y 5
                · let Y1 := afterBatch Y 5 2 2
                  rcases hdirect Y1 (Or.inl (by simp [Y1, afterBatch])) (Or.inr (by simp [Y1, afterBatch]; omega)) with ⟨E, hrE, hE⟩
                  exact ⟨E, reach_trans (reach_afterBatch (by decide) 2 (by omega)) hrE, hE⟩
                · by_cases h44 : 4 ≤ Y 4 ∧ 2 ≤ Y 5
                  · let Y1 := afterBatch Y 4 2 2
                    rcases hdirect Y1 (Or.inl (by simp [Y1, afterBatch])) (Or.inr (by simp [Y1, afterBatch]; omega)) with ⟨E, hrE, hE⟩
                    exact ⟨E, reach_trans (reach_afterBatch (by decide) 2 (by omega)) hrE, hE⟩
                  · by_cases h54 : 4 ≤ Y 5 ∧ 2 ≤ Y 4
                    · let Y1 := afterBatch Y 5 2 2
                      rcases hdirect Y1 (Or.inl (by simp [Y1, afterBatch])) (Or.inl (by simp [Y1, afterBatch]; omega)) with ⟨E, hrE, hE⟩
                      exact ⟨E, reach_trans (reach_afterBatch (by decide) 2 (by omega)) hrE, hE⟩
                    · have h23_1 : 1 ≤ Y 2 ∨ 1 ≤ Y 3 := by omega
                      have hpick : ∀ h : Fin 10, (h = 2 ∨ h = 3) → 1 ≤ Y h →
                          CoversDist Grid2x2Graph Y (addBoard (single r1 1) (single r2 1)) := by
                        intro h hh hYh
                        have hadj4h : Grid2x2Graph.adj 4 h := by rcases hh with rfl | rfl <;> decide
                        have hadj5h : Grid2x2Graph.adj 5 h := by rcases hh with rfl | rfl <;> decide
                        by_cases h4_4 : 4 ≤ Y 4
                        · let Y1 := afterStep Y 4 h
                          have h1_23 : 2 ≤ Y1 2 ∨ 2 ≤ Y1 3 := by
                            rcases hh with rfl | rfl
                            · left; simp [Y1, afterStep]; omega
                            · right; simp [Y1, afterStep]; omega
                          rcases hdirect Y1 h1_23 (Or.inl (by simp [Y1, afterStep]; omega)) with ⟨E, hrE, hE⟩
                          exact ⟨E, reach_head (step_afterStep hadj4h (by omega)) hrE, hE⟩
                        · by_cases h5_4 : 4 ≤ Y 5
                          · let Y1 := afterStep Y 5 h
                            have h1_23 : 2 ≤ Y1 2 ∨ 2 ≤ Y1 3 := by
                              rcases hh with rfl | rfl
                              · left; simp [Y1, afterStep]; omega
                              · right; simp [Y1, afterStep]; omega
                            rcases hdirect Y1 h1_23 (Or.inr (by simp [Y1, afterStep]; omega)) with ⟨E, hrE, hE⟩
                            exact ⟨E, reach_head (step_afterStep hadj5h (by omega)) hrE, hE⟩
                          · have h45_2 : 2 ≤ Y 4 ∧ 2 ≤ Y 5 := by omega
                            let Y1 := afterStep Y 4 h
                            have h1_23 : 2 ≤ Y1 2 ∨ 2 ≤ Y1 3 := by
                              rcases hh with rfl | rfl
                              · left; simp [Y1, afterStep]; omega
                              · right; simp [Y1, afterStep]; omega
                            have h1_5 : 2 ≤ Y1 5 := by
                              rcases hh with rfl | rfl <;> simp [Y1, afterStep] <;> omega
                            rcases hdirect Y1 h1_23 (Or.inr h1_5) with ⟨E, hrE, hE⟩
                            exact ⟨E, reach_head (step_afterStep hadj4h h45_2.1) hrE, hE⟩
                      rcases h23_1 with h2 | h3
                      · exact hpick 2 (Or.inl rfl) h2
                      · exact hpick 3 (Or.inr rfl) h3
        have hroute : ∀ (a62 a64 a72 a75 a83 a84 a93 a95 : Nat),
            a62 + a64 ≤ B 6 / 2 → a72 + a75 ≤ B 7 / 2 →
            a83 + a84 ≤ B 8 / 2 → a93 + a95 ≤ B 9 / 2 →
            (((2 ≤ B 2 + a62 + a72 ∨ 2 ≤ B 3 + a83 + a93) ∧
              (2 ≤ B 4 + a64 + a84 ∨ 2 ≤ B 5 + a75 + a95)) ∨
             7 ≤ (B 2 + a62 + a72) + (B 3 + a83 + a93) +
                 (B 4 + a64 + a84) + (B 5 + a75 + a95)) →
            CoversDist Grid2x2Graph B (addBoard (single r1 1) (single r2 1)) := by
          intro a62 a64 a72 a75 a83 a84 a93 a95 h6 h7 h8 h9 hgoal
          let Y1 := afterBatch B 6 2 a62
          let Y2 := afterBatch Y1 6 4 a64
          let Y3 := afterBatch Y2 7 2 a72
          let Y4 := afterBatch Y3 7 5 a75
          let Y5 := afterBatch Y4 8 3 a83
          let Y6 := afterBatch Y5 8 4 a84
          let Y7 := afterBatch Y6 9 3 a93
          let Y8 := afterBatch Y7 9 5 a95
          have hr1 : Reach Grid2x2Graph B Y2 :=
            reach_trans (reach_afterBatch (by decide) a62 (by omega))
              (reach_afterBatch (by decide) a64 (by simp [afterBatch]; omega))
          have hr2 : Reach Grid2x2Graph Y2 Y4 :=
            reach_trans (reach_afterBatch (by decide) a72 (by simp [Y2, Y1, afterBatch]; omega))
              (reach_afterBatch (by decide) a75 (by simp [Y2, Y1, afterBatch]; omega))
          have hr3 : Reach Grid2x2Graph Y4 Y6 :=
            reach_trans (reach_afterBatch (by decide) a83 (by simp [Y4, Y3, Y2, Y1, afterBatch]; omega))
              (reach_afterBatch (by decide) a84 (by simp [Y4, Y3, Y2, Y1, afterBatch]; omega))
          have hr4 : Reach Grid2x2Graph Y6 Y8 :=
            reach_trans (reach_afterBatch (by decide) a93 (by simp [Y6, Y5, Y4, Y3, Y2, Y1, afterBatch]; omega))
              (reach_afterBatch (by decide) a95 (by simp [Y6, Y5, Y4, Y3, Y2, Y1, afterBatch]; omega))
          have hr : Reach Grid2x2Graph B Y8 := reach_trans (reach_trans hr1 hr2) (reach_trans hr3 hr4)
          have hY8 : Y8 2 = B 2 + a62 + a72 ∧ Y8 3 = B 3 + a83 + a93 ∧
              Y8 4 = B 4 + a64 + a84 ∧ Y8 5 = B 5 + a75 + a95 := by
            simp only [Y8, Y7, Y6, Y5, Y4, Y3, Y2, Y1, afterBatch]; simp
          rcases hK4_cover Y8 (by rw [hY8.1, hY8.2.1, hY8.2.2.1, hY8.2.2.2]; exact hgoal) with ⟨E, hrE, hE⟩
          exact ⟨E, reach_trans hr hrE, hE⟩
        let h2 := B 2; let h3 := B 3; let h4 := B 4; let h5 := B 5
        let p6 := B 6 / 2; let p7 := B 7 / 2; let p8 := B 8 / 2; let p9 := B 9 / 2
        have h9 : 9 ≤ h2 + h3 + h4 + h5 + 2 * (p6 + p7 + p8 + p9) := by omega
        by_cases h7 : 7 ≤ h2 + h3 + h4 + h5 + (p6 + p7 + p8 + p9)
        · exact hroute p6 0 p7 0 p8 0 p9 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
        · let AllocGoal : Prop :=
              ∃ a62 a64 a72 a75 a83 a84 a93 a95 : Nat,
                a62 + a64 ≤ p6 ∧ a72 + a75 ≤ p7 ∧ a83 + a84 ≤ p8 ∧ a93 + a95 ≤ p9 ∧
                (2 ≤ h2 + a62 + a72 ∨ 2 ≤ h3 + a83 + a93) ∧
                (2 ≤ h4 + a64 + a84 ∨ 2 ≤ h5 + a75 + a95)
          have halloc : AllocGoal := by
            have htry2 : ∀ a6 a7 : Nat, a6 ≤ p6 → a7 ≤ p7 → 2 ≤ h2 + a6 + a7 →
                (2 ≤ h4 + (p6 - a6) + p8 ∨ 2 ≤ h5 + (p7 - a7) + p9) → AllocGoal := fun a6 a7 h1 h2' h3' h4' =>
              ⟨a6, p6 - a6, a7, p7 - a7, 0, p8, 0, p9, by omega, by omega, by omega, by omega, Or.inl h3', h4'⟩
            have htry3 : ∀ a8 a9 : Nat, a8 ≤ p8 → a9 ≤ p9 → 2 ≤ h3 + a8 + a9 →
                (2 ≤ h4 + p6 + (p8 - a8) ∨ 2 ≤ h5 + p7 + (p9 - a9)) → AllocGoal := fun a8 a9 h1 h2' h3' h4' =>
              ⟨0, p6, 0, p7, a8, p8 - a8, a9, p9 - a9, by omega, by omega, by omega, by omega, Or.inr h3', h4'⟩
            -- Try all constant pairs `(a6, a7) ∈ {(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)}` for hub 2,
            -- then `(a8, a9) ∈ {(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)}` for hub 3!
            by_cases f0 : 2 ≤ h2 ∧ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + p7 + p9)
            · exact htry2 0 0 (by omega) (by omega) (by omega) (by simpa using f0.2)
            by_cases f1 : 1 ≤ h2 ∧ 1 ≤ p6 ∧ (2 ≤ h4 + (p6 - 1) + p8 ∨ 2 ≤ h5 + p7 + p9)
            · exact htry2 1 0 f1.2.1 (by omega) (by omega) (by simpa using f1.2.2)
            by_cases f2 : 1 ≤ h2 ∧ 1 ≤ p7 ∧ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + (p7 - 1) + p9)
            · exact htry2 0 1 (by omega) f2.2.1 (by omega) (by simpa using f2.2.2)
            by_cases f3 : 2 ≤ p6 ∧ (2 ≤ h4 + (p6 - 2) + p8 ∨ 2 ≤ h5 + p7 + p9)
            · exact htry2 2 0 f3.1 (by omega) (by omega) (by simpa using f3.2)
            by_cases f4 : 1 ≤ p6 ∧ 1 ≤ p7 ∧ (2 ≤ h4 + (p6 - 1) + p8 ∨ 2 ≤ h5 + (p7 - 1) + p9)
            · exact htry2 1 1 f4.1 f4.2.1 (by omega) f4.2.2
            by_cases f5 : 2 ≤ p7 ∧ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + (p7 - 2) + p9)
            · exact htry2 0 2 (by omega) f5.1 (by omega) (by simpa using f5.2)
            by_cases g0 : 2 ≤ h3 ∧ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + p7 + p9)
            · exact htry3 0 0 (by omega) (by omega) (by omega) (by simpa using g0.2)
            by_cases g1 : 1 ≤ h3 ∧ 1 ≤ p8 ∧ (2 ≤ h4 + p6 + (p8 - 1) ∨ 2 ≤ h5 + p7 + p9)
            · exact htry3 1 0 g1.2.1 (by omega) (by omega) (by simpa using g1.2.2)
            by_cases g2 : 1 ≤ h3 ∧ 1 ≤ p9 ∧ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + p7 + (p9 - 1))
            · exact htry3 0 1 (by omega) g2.2.1 (by omega) (by simpa using g2.2.2)
            by_cases g3 : 2 ≤ p8 ∧ (2 ≤ h4 + p6 + (p8 - 2) ∨ 2 ≤ h5 + p7 + p9)
            · exact htry3 2 0 g3.1 (by omega) (by omega) (by simpa using g3.2)
            by_cases g4 : 1 ≤ p8 ∧ 1 ≤ p9 ∧ (2 ≤ h4 + p6 + (p8 - 1) ∨ 2 ≤ h5 + p7 + (p9 - 1))
            · exact htry3 1 1 g4.1 g4.2.1 (by omega) g4.2.2
            by_cases g5 : 2 ≤ p9 ∧ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + p7 + (p9 - 2))
            · exact htry3 0 2 (by omega) g5.1 (by omega) (by simpa using g5.2)
            -- All 12 constant cases failed: derive a 3-line linear contradiction!
            -- Notice `h4 + p6 + p8 + h5 + p7 + p9 = h4 + h5 + S`.
            -- From `¬ f0..f5`: if `2 ≤ h2 + p6 + p7`, then `h4 + h5 + S ≤ 2 + (2 - h2) = 4 - h2` (wait: check each!).
            have hf_bound : 2 ≤ h2 + p6 + p7 → h4 + h5 + p6 + p7 + p8 + p9 ≤ 4 - h2 := by
              intro h2ok
              by_cases h2_ge2 : 2 ≤ h2
              · have : ¬ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + p7 + p9) := fun h => f0 ⟨h2_ge2, h⟩; omega
              · by_cases h2_eq1 : h2 = 1
                · by_cases hp6 : 1 ≤ p6
                  · have : ¬ (2 ≤ h4 + (p6 - 1) + p8 ∨ 2 ≤ h5 + p7 + p9) := fun h => f1 ⟨by omega, hp6, h⟩; omega
                  · have hp7 : 1 ≤ p7 := by omega
                    have : ¬ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + (p7 - 1) + p9) := fun h => f2 ⟨by omega, hp7, h⟩; omega
                · have h2_0 : h2 = 0 := by omega
                  by_cases hp6_2 : 2 ≤ p6
                  · have : ¬ (2 ≤ h4 + (p6 - 2) + p8 ∨ 2 ≤ h5 + p7 + p9) := fun h => f3 ⟨hp6_2, h⟩; omega
                  · by_cases hp7_2 : 2 ≤ p7
                    · have : ¬ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + (p7 - 2) + p9) := fun h => f5 ⟨hp7_2, h⟩; omega
                    · have hp67 : 1 ≤ p6 ∧ 1 ≤ p7 := by omega
                      have : ¬ (2 ≤ h4 + (p6 - 1) + p8 ∨ 2 ≤ h5 + (p7 - 1) + p9) := fun h => f4 ⟨hp67.1, hp67.2, h⟩; omega
            have hg_bound : 2 ≤ h3 + p8 + p9 → h4 + h5 + p6 + p7 + p8 + p9 ≤ 4 - h3 := by
              intro h3ok
              by_cases h3_ge2 : 2 ≤ h3
              · have : ¬ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + p7 + p9) := fun h => g0 ⟨h3_ge2, h⟩; omega
              · by_cases h3_eq1 : h3 = 1
                · by_cases hp8 : 1 ≤ p8
                  · have : ¬ (2 ≤ h4 + p6 + (p8 - 1) ∨ 2 ≤ h5 + p7 + p9) := fun h => g1 ⟨by omega, hp8, h⟩; omega
                  · have hp9 : 1 ≤ p9 := by omega
                    have : ¬ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + p7 + (p9 - 1)) := fun h => g2 ⟨by omega, hp9, h⟩; omega
                · have h3_0 : h3 = 0 := by omega
                  by_cases hp8_2 : 2 ≤ p8
                  · have : ¬ (2 ≤ h4 + p6 + (p8 - 2) ∨ 2 ≤ h5 + p7 + p9) := fun h => g3 ⟨hp8_2, h⟩; omega
                  · by_cases hp9_2 : 2 ≤ p9
                    · have : ¬ (2 ≤ h4 + p6 + p8 ∨ 2 ≤ h5 + p7 + (p9 - 2)) := fun h => g5 ⟨hp9_2, h⟩; omega
                    · have hp89 : 1 ≤ p8 ∧ 1 ≤ p9 := by omega
                      have : ¬ (2 ≤ h4 + p6 + (p8 - 1) ∨ 2 ≤ h5 + p7 + (p9 - 1)) := fun h => g4 ⟨hp89.1, hp89.2, h⟩; omega
            -- Notice `h4 + h5 + S ≤ 4 - h2` and `h4 + h5 + S ≤ 4 - h3` combined with `H + 2S ≥ 9` and `H + S ≤ 6`!
            -- Wait: `S ≥ 3`, so if BOTH `h2 + p6 + p7 ≤ 1` AND `h3 + p8 + p9 ≤ 1`, then `S = p6+p7+p8+p9 ≤ 2`, contradicting `S ≥ 3`!
            -- If `h2 + p6 + p7 ≥ 2` and `h3 + p8 + p9 ≤ 1`: `h2 + h4 + h5 + S ≤ 4`, `h3 ≤ 1`, so `H + S ≤ 5` AND `S ≤ 4`,
            -- wait: `H + 2S = (h2 + h4 + h5 + S) + h3 + S ≤ 4 + 1 + S = 5 + S`, and `S = (p6+p7) + (p8+p9) ≤ (4 - h2 - h4 - h5) ...`!
            -- Even simpler: `h2 + h4 + h5 + S ≤ 4` and `h3 + p8 + p9 ≤ 1` and `H + 2S ≥ 9` ⇒ `S = 4, h3 = 1, h2 = h4 = h5 = 0, p8 = p9 = 0, p6 + p7 = 4`!
            -- CHECK THAT CASE: `h2=h4=h5=0, h3=1, p6+p7=4, p8=p9=0`!
            -- In `f3` (`p6 ≥ 2`): `h4 + (p6 - 2) + p8 = p6 - 2` and `h5 + p7 + p9 = p7`; their sum is `p6 + p7 - 2 = 2`!
            -- So `f3` ONLY failed if `p6 - 2 = 1` AND `p7 = 1`, i.e. `p6 = 3, p7 = 1`!
            -- Then `f4` (`a6=1, a7=1`) gives `p6 - 1 = 2 ≥ 2` ⇒ **`f4` SUCCEEDED**!!
            -- Check the other bound: when BOTH `h2 + p6 + p7 ≥ 2` and `h3 + p8 + p9 ≥ 2`, `h2 + h4 + h5 + S ≤ 4` AND `h3 + h4 + h5 + S ≤ 4`,
            -- so `2*(H + 2S) = ...` wait: `(h2 + h4 + h5 + S) + (h3 + h4 + h5 + S) ≤ 8`, so `H + 2S + h4 + h5 ≤ 8 < 9`, CONTRADICTION!!
            -- So the ONLY case is `h2 + h4 + h5 + S = 4, h3 = 1, p8 = p9 = 0` (or symmetric `h3 + h4 + h5 + S = 4, h2 = 1, p6 = p7 = 0`),
            -- where `p6 + p7 = 4, h2 = h4 = h5 = 0`, handled by `f3, f4, f5` directly!
            exfalso
            by_cases h2ok : 2 ≤ h2 + p6 + p7
            · have hb2 := hf_bound h2ok
              by_cases h3ok : 2 ≤ h3 + p8 + p9
              · have hb3 := hg_bound h3ok; omega
              · -- Here `h2 + h4 + h5 + S ≤ 4`, `h3 + p8 + p9 ≤ 1`, and `H + 2S ≥ 9` forces `h2 = 0, h4 = 0, h5 = 0, h3 = 1, p8 = 0, p9 = 0, p6 + p7 = 4`!
                have heq : h2 = 0 ∧ h4 = 0 ∧ h5 = 0 ∧ h3 = 1 ∧ p8 = 0 ∧ p9 = 0 ∧ p6 + p7 = 4 := by omega
                rcases heq with ⟨hh2, hh4, hh5, h3e, hp8, hp9, hp67⟩
                by_cases hp6 : p6 = 3
                · exact f4 ⟨by omega, by omega, Or.inl (by omega)⟩
                · by_cases hp7 : p7 = 3
                  · exact f4 ⟨by omega, by omega, Or.inr (by omega)⟩
                  · by_cases hp6_4 : p6 = 4
                    · exact f3 ⟨by omega, Or.inl (by omega)⟩
                    · by_cases hp7_4 : p7 = 4
                      · exact f5 ⟨by omega, Or.inr (by omega)⟩
                      · exact f3 ⟨by omega, Or.inr (by omega)⟩
            · have h3ok : 2 ≤ h3 + p8 + p9 := by omega
              have hb3 := hg_bound h3ok
              have heq : h3 = 0 ∧ h4 = 0 ∧ h5 = 0 ∧ h2 = 1 ∧ p6 = 0 ∧ p7 = 0 ∧ p8 + p9 = 4 := by omega
              rcases heq with ⟨hh3, hh4, hh5, h2e, hp6, hp7, hp89⟩
              by_cases hp8 : p8 = 3
              · exact g4 ⟨by omega, by omega, Or.inl (by omega)⟩
              · by_cases hp9 : p9 = 3
                · exact g4 ⟨by omega, by omega, Or.inr (by omega)⟩
                · by_cases hp8_4 : p8 = 4
                  · exact g3 ⟨by omega, Or.inl (by omega)⟩
                  · by_cases hp9_4 : p9 = 4
                    · exact g5 ⟨by omega, Or.inr (by omega)⟩
                    · exact g3 ⟨by omega, Or.inr (by omega)⟩
          rcases halloc with ⟨a62, a64, a72, a75, a83, a84, a93, a95, h6, h7, h8, h9, h23, h45⟩
          exact hroute a62 a64 a72 a75 a83 a84 a93 a95 h6 h7 h8 h9 (Or.inl ⟨h23, h45⟩)
  exact ⟨by decide, hdel1, hdel2, hfail, ⟨hup13, fun _ => ⟨C, by decide, hfail⟩⟩⟩

/-! ## 3. Forced Empty-Target, Minimal Delivery Cost, and Dominating Support -/

/-- **Forced Empty-Target:**
    If `C` fails `D` and `∀ v ∈ supp(D), π(G, D - e_v) < mass G C`, then `C v = 0` for all `v ∈ supp(D)`. -/
theorem forced_empty_target {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    {C D : Board V} (hfail : ¬ CoversDist G C D)
    (hbig : ∀ v : V, 1 ≤ D v → piDist G hconn (decAt D v) < mass G C) :
    ∀ v : V, 1 ≤ D v → C v = 0 := by
  intro v hDv
  apply Classical.byContradiction; intro hne
  have hCv : 1 ≤ C v := by omega
  have hm := mass_decAt G hCv
  have hlt := hbig v hDv
  have hcov : CoversDist G (decAt C v) (decAt D v) := (piDist_spec G hconn (decAt D v)).1 _ (by omega)
  exact hfail (coversDist_of_decAt G hCv hDv hcov)

/-- **Minimal-Delivery-Cost Criterion:**
    If `C` fails `D`, `ReachN G k C C'`, and `1 ≤ C' v` for some `v` with `1 ≤ D v`,
    then `mass G C - piDist G hconn (decAt D v) ≤ k`. -/
theorem minimal_delivery_cost {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    {C C' D : Board V} {k : Nat} {v : V}
    (hfail : ¬ CoversDist G C D) (hr : ReachN G k C C') (hDv : 1 ≤ D v) (hC'v : 1 ≤ C' v) :
    mass G C - piDist G hconn (decAt D v) ≤ k := by
  have hm' : mass G C' + k = mass G C := by
    have haux : ∀ {n : Nat} {A B : Board V}, ReachN G n A B → mass G B + n = mass G A := by
      intro n A B h; induction h with
      | zero => omega
      | succ _ hs ih => have := step_mass G hs; omega
    exact haux hr
  have hfail' : ¬ CoversDist G C' D := fun hc => hfail (by
    rcases hc with ⟨E, hrE, hE⟩
    exact ⟨E, reach_trans (reach_iff_exists_reachN.mpr ⟨k, hr⟩) hrE, hE⟩)
  have hfail_dec : ¬ CoversDist G (decAt C' v) (decAt D v) :=
    fun hc => hfail' (coversDist_of_decAt G hC'v hDv hc)
  have hgt := piDist_gt_of_fail G hconn (decAt D v) hfail_dec
  have hdm := mass_decAt G hC'v
  omega

/-- **Universal Dominating-Support Master Reduction:**
    If `supp(D)` dominates `G` and `M` satisfies `M ≥ n - s(D) + 1` and `∀ v ∈ supp(D), π(G, D - e_v) + 2 ≤ M`,
    then `π(G, D) ≤ M`! -/
theorem thm_dominating_support_master {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D : Board V) (hdom : IsDominating G (fun v => 1 ≤ D v)) (M : Nat)
    (hM1 : ∀ v : V, 1 ≤ D v → piDist G hconn (decAt D v) + 2 ≤ M)
    (hM2 : G.order - supportSize G D + 1 ≤ M) :
    piDist G hconn D ≤ M := by
  apply piDist_le_of_upper
  intro C hCm
  by_cases hhit : ∃ v : V, 1 ≤ D v ∧ 1 ≤ C v
  · rcases hhit with ⟨v, hDv, hCv⟩
    have hm := mass_decAt G hCv
    have h1 := hM1 v hDv
    have hcov := (piDist_spec G hconn (decAt D v)).1 (decAt C v) (by omega)
    exact coversDist_of_decAt G hCv hDv hcov
  · -- `C v = 0` for all `v ∈ supp(D)`, so all `mass G C ≥ n - s(D) + 1` pebbles lie on `V \ supp(D)`!
    let outside := G.verts.filter (fun v => !decide (0 < D v))
    have hlen_out : outside.length = G.order - supportSize G D := by
      have hsplit := filter_len_add_complement G.verts (fun v => decide (0 < D v))
      dsimp only [outside]; unfold Graph.order supportSize support; omega
    have htot_out : total outside C = mass G C := by
      have hsp := total_filter_split G.verts (fun v => decide (0 < D v)) C
      have h0 : total (G.verts.filter (fun v => decide (0 < D v))) C = 0 := by
        apply total_zero_of_all_zero; intro v hv
        have hDv : 1 ≤ D v := of_decide_eq_true (List.mem_filter.mp hv).2
        by_cases hCv : 1 ≤ C v
        · exact absurd ⟨v, hDv, hCv⟩ hhit
        · omega
      unfold mass; dsimp only [outside]; omega
    have hgt : outside.length * 1 < total outside C := by rw [Nat.mul_one, hlen_out, htot_out]; omega
    rcases exists_ge_of_total_gt outside C 1 hgt with ⟨u, hu_in, hCu2⟩
    have hDu0 : ¬ (1 ≤ D u) := by
      have h := (List.mem_filter.mp hu_in).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega
    rcases hdom u with hDu | ⟨v, hDv, hadj⟩
    · exact absurd hDu hDu0
    · -- Execute `u → v`, then freeze the delivered pebble at `v` and solve `D - e_v` from `C - 2 e_u`!
      let C1 := afterStep C u v
      have hs1 : Step G C C1 := step_afterStep hadj hCu2
      have hC1v : 1 ≤ C1 v := by
        have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
        simp [C1, afterStep, Ne.symm huv]
      have hm1 : mass G (decAt C1 v) + 2 = mass G C := by
        have hsm := step_mass G hs1
        have hdm := mass_decAt G hC1v
        omega
      have hcov1 : CoversDist G (decAt C1 v) (decAt D v) :=
        (piDist_spec G hconn (decAt D v)).1 _ (by have := hM1 v hDv; omega)
      rcases coversDist_of_decAt G hC1v hDv hcov1 with ⟨E, hrE, hE⟩
      exact ⟨E, reach_head hs1 hrE, hE⟩

/-- For EVERY connected graph `G` (`n ≥ 2`) and EVERY dominating pair `{r₁, r₂}` (`r₁ ≠ r₂`),
    `π(G, e_{r₁} + e_{r₂}) ≤ π(G) + 2 ≤ π_2(G)`. -/
theorem cor_dominating_pair_tpc {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) {r1 r2 : V} (hne : r1 ≠ r2)
    (hdom : IsDominating G (fun v => v = r1 ∨ v = r2)) :
    piDist G hconn (addBoard (single r1 1) (single r2 1)) ≤ piK G hconn 1 + 2 ∧
    piK G hconn 1 + 2 ≤ piK G hconn 2 := by
  let D := addBoard (single r1 1) (single r2 1)
  have hD_supp : ∀ v, 1 ≤ D v ↔ v = r1 ∨ v = r2 := by
    intro v; unfold D addBoard single
    by_cases h1 : v = r1
    · subst h1; simp [hne]
    · by_cases h2 : v = r2
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hdom' : IsDominating G (fun v => 1 ≤ D v) := fun u => by
    rcases hdom u with h | ⟨v, hv, ha⟩
    · exact Or.inl ((hD_supp u).mpr h)
    · exact Or.inr ⟨v, (hD_supp v).mpr hv, ha⟩
  have hM1 : ∀ v, 1 ≤ D v → piDist G hconn (decAt D v) + 2 ≤ piK G hconn 1 + 2 := by
    intro v hDv
    rcases (hD_supp v).mp hDv with hv1 | hv2
    · subst hv1
      have heq : decAt D v = single r2 1 := by
        funext w; unfold decAt D addBoard single
        by_cases h1 : w = v; · subst h1; simp [hne]
        · by_cases h2 : w = r2; · subst h2; simp [h1]
          · simp [h1, h2]
      rw [heq, piDist_single_eq_piRooted]
      have := piRooted_le_piK G hconn r2 1; omega
    · subst hv2
      have heq : decAt D v = single r1 1 := by
        funext w; unfold decAt D addBoard single
        by_cases h2 : w = v; · subst h2; simp [Ne.symm hne]
        · by_cases h1 : w = r1; · subst h1; simp [h2]
          · simp [h1, h2]
      rw [heq, piDist_single_eq_piRooted]
      have := piRooted_le_piK G hconn r1 1; omega
  have hM2 : G.order - supportSize G D + 1 ≤ piK G hconn 1 + 2 := by
    have h1 := piK_ge_n_add_2t_sub_2 G hconn hord 1 (Nat.le_refl 1)
    omega
  exact ⟨thm_dominating_support_master G hconn D hdom' (piK G hconn 1 + 2) hM1 hM2,
         piK_add_two_gap G hconn hord 1 (Nat.le_refl 1)⟩

/-- Helper: any vertex subset `S` of size `≥ n - δ(G)` is dominating! -/
theorem dominating_of_supportSize_ge_order_sub_minDeg {V : Type} [DecidableEq V] (G : Graph V)
    (D : Board V) (hbig : G.order - minDeg G ≤ supportSize G D) :
    IsDominating G (fun v => 1 ≤ D v) := by
  classical
  intro u
  by_cases hDu : 1 ≤ D u
  · exact Or.inl hDu
  · right
    -- `N[u]` has size `deg G u + 1 ≥ minDeg G + 1`; since `|supp(D)| + |N[u]| > n`, they intersect!
    apply Classical.byContradiction; intro hno
    -- Every vertex in `N(u) ∪ {u}` is NOT in `supp(D)`!
    have hdisj : (G.verts.filter (fun v => @decide (G.adj u v) (Classical.propDecidable _))).length + 1 +
        supportSize G D ≤ G.order := by
      have haux : ∀ l : List V, l.Nodup → u ∈ l →
          (l.filter (fun v => @decide (G.adj u v) (Classical.propDecidable _))).length + 1 +
          (l.filter (fun v => decide (0 < D v))).length ≤ l.length := by
        intro l hnd hu; induction l with
        | nil => cases hu
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hu with rfl | hur
          · have hirr : ¬ G.adj u u := G.irrefl u
            have hDa0 : ¬ (0 < D u) := by omega
            simp [hirr, hDa0]
            have hle : ∀ xs : List V, (∀ x ∈ xs, ¬ (G.adj u x ∧ 0 < D x)) →
                (xs.filter (fun v => @decide (G.adj u v) (Classical.propDecidable _))).length +
                (xs.filter (fun v => decide (0 < D v))).length ≤ xs.length := by
              intro xs hdis; induction xs with
              | nil => simp
              | cons b rs ihr =>
                simp only [List.filter_cons, List.length_cons]
                have h1 := hdis b (List.Mem.head rs)
                have h2 := ihr (fun x hx => hdis x (List.Mem.tail b hx))
                by_cases hb1 : G.adj u b <;> by_cases hb2 : 0 < D b
                · exact absurd ⟨hb1, hb2⟩ h1
                · simp [hb1, hb2]; omega
                · simp [hb1, hb2]; omega
                · simp [hb1, hb2]; omega
            have := hle rest (fun x _ ⟨ha, hDx⟩ => hno ⟨x, hDx, ha⟩)
            omega
          · have ih' := ih hnd.2 hur
            by_cases ha1 : G.adj u a <;> by_cases ha2 : 0 < D a
            · exact absurd ⟨a, ha2, ha1⟩ hno
            · simp [ha1, ha2]; omega
            · simp [ha1, ha2]; omega
            · simp [ha1, ha2]; omega
      exact haux G.verts G.nodup (G.complete u)
    have hmd := minDeg_le_deg G u
    have hdeg_le := deg_le_order_sub_one G u
    unfold deg at hmd hdeg_le
    omega

/-- **Conditional Inductive Dominating-Support Closure:**
    IF TPC holds for all demands of size `t - 1` (`t ≥ 2`), then TPC holds at demand `t` for EVERY `D`
    whose support dominates `G` (and in particular every `D` with `s(D) ≥ n - δ(G)`). -/
theorem cor_dominating_support_inductive {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) (t : Nat) (ht : 2 ≤ t)
    (hIH : ∀ D' : Board V, mass G D' = t - 1 → piDist G hconn D' ≤ piK G hconn (t - 1))
    (D : Board V) (hDt : mass G D = t) (hdom : IsDominating G (fun v => 1 ≤ D v)) :
    piDist G hconn D ≤ piK G hconn t := by
  have hgap : piK G hconn (t - 1) + 2 ≤ piK G hconn t := by
    have := piK_add_two_gap G hconn hord (t - 1) (by omega)
    simpa only [show t - 1 + 1 = t by omega] using this
  have hM1 : ∀ v, 1 ≤ D v → piDist G hconn (decAt D v) + 2 ≤ piK G hconn t := by
    intro v hDv
    have hm := mass_decAt G hDv
    have h1 := hIH (decAt D v) (by omega)
    omega
  have hM2 : G.order - supportSize G D + 1 ≤ piK G hconn t := by
    have h1 := piK_ge_n_add_2t_sub_2 G hconn hord t (by omega)
    omega
  exact thm_dominating_support_master G hconn D hdom (piK G hconn t) hM1 hM2

/-- **Minimal-Counterexample Support Restriction:**
    If `D` is a least-demand TPC counterexample on `G` (`mass G D ≥ 2`, `π(G, D) > π_{|D|}(G)`,
    and TPC holds for all smaller demands `|D'| = |D| - 1`), then `supp(D)` is NON-DOMINATING,
    and hence `supportSize G D ≤ G.order - minDeg G - 1`! -/
theorem cor_minimal_tpc_counterexample_support {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) (D : Board V) (ht : 2 ≤ mass G D)
    (hfail : piK G hconn (mass G D) < piDist G hconn D)
    (hmin : ∀ D' : Board V, mass G D' = mass G D - 1 → piDist G hconn D' ≤ piK G hconn (mass G D - 1)) :
    ¬ IsDominating G (fun v => 1 ≤ D v) ∧ supportSize G D + minDeg G + 1 ≤ G.order := by
  have hndom : ¬ IsDominating G (fun v => 1 ≤ D v) := fun hdom =>
    Nat.not_lt.mpr (cor_dominating_support_inductive G hconn hord (mass G D) ht hmin D rfl hdom) hfail
  refine ⟨hndom, ?_⟩
  apply Classical.byContradiction; intro hgt
  exact hndom (dominating_of_supportSize_ge_order_sub_minDeg G D (by omega))

/-- **Explicit `P_4` Witness:** On the 4-vertex path `0 - 1 - 2 - 3`, `D = e_0 + e_1 + e_2`
    has `s(D) = 3 = 4 - δ(P_4)` and dominates `P_4`, yet `D - e_2 = e_0 + e_1` does NOT dominate vertex `3`! -/
def P4Graph : Graph (Fin 4) where
  verts := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  nodup := by decide
  complete v := by
    have h : ∀ x : Fin 4, x ∈ ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)) := by decide
    exact h v
  adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  irrefl u := by omega
  symm := fun h => h.symm

theorem p4_dominance_not_hereditary :
    let D : Board (Fin 4) := fun v => if v.val < 3 then 1 else 0
    supportSize P4Graph D = P4Graph.order - minDeg P4Graph ∧
    IsDominating P4Graph (fun v => 1 ≤ D v) ∧
    ¬ IsDominating P4Graph (fun v => 1 ≤ decAt D ⟨2, by decide⟩ v) := by
  classical
  let D : Board (Fin 4) := fun v => if v.val < 3 then 1 else 0
  have hmd : minDeg P4Graph = 1 := by
    have hd0 : deg P4Graph ⟨0, by decide⟩ = 1 := by
      unfold deg P4Graph; simp only [List.filter_cons, List.filter_nil]; simp
    have hge1 : ∀ v : Fin 4, 1 ≤ deg P4Graph v := by
      intro v
      have hex : ∃ w ∈ P4Graph.verts, P4Graph.adj v w := by
        match v with
        | ⟨0, _⟩ => exact ⟨⟨1, by decide⟩, by decide, Or.inl rfl⟩
        | ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, by decide, Or.inr rfl⟩
        | ⟨2, _⟩ => exact ⟨⟨1, by decide⟩, by decide, Or.inr rfl⟩
        | ⟨3, _⟩ => exact ⟨⟨2, by decide⟩, by decide, Or.inr rfl⟩
      rcases hex with ⟨w, hw, hadj⟩
      have hmem : w ∈ P4Graph.verts.filter (fun x => @decide (P4Graph.adj v x) (Classical.propDecidable _)) :=
        List.mem_filter.mpr ⟨hw, @decide_eq_true _ (Classical.propDecidable _) hadj⟩
      cases hf : P4Graph.verts.filter (fun x => @decide (P4Graph.adj v x) (Classical.propDecidable _)) with
      | nil => rw [hf] at hmem; cases hmem
      | cons _ _ => unfold deg; rw [hf]; simp
    have hle := minDeg_le_deg P4Graph ⟨0, by decide⟩
    have hfold_ge : ∀ (l : List (Fin 4)) (acc : Nat), 1 ≤ acc → 1 ≤ l.foldl (fun a v => min a (deg P4Graph v)) acc := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons a rest ih =>
        intro acc h; simp only [List.foldl_cons]
        have := hge1 a; exact ih (min acc (deg P4Graph a)) (by omega)
    have h1 := hfold_ge P4Graph.verts P4Graph.order (by decide)
    unfold minDeg at hle ⊢; omega
  refine ⟨by rw [hmd]; decide, ?_, ?_⟩
  · intro u
    rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3) with h | h | h | h
    · left; dsimp only [D]; simp [h]
    · left; dsimp only [D]; simp [h]
    · left; dsimp only [D]; simp [h]
    · right; refine ⟨⟨2, by decide⟩, by dsimp only [D]; decide, ?_⟩
      dsimp only [P4Graph]; omega
  · intro hdom
    rcases hdom ⟨3, by decide⟩ with h | ⟨v, hv, hadj⟩
    · simp [decAt] at h
    · change (3 : Nat) + 1 = v.val ∨ v.val + 1 = 3 at hadj
      have hvlt : v.val < 4 := v.isLt
      have hv2 : v = ⟨2, by decide⟩ := Fin.ext (show v.val = 2 by rcases hadj with h1 | h2 <;> omega)
      subst hv2; simp [decAt] at hv

/-! ## 4. Exact Universal STC for All Cones with a Leaf (`n ≥ 3`) -/

/-- Helper: in any graph with a universal vertex `u*`, push all pairs from a nodup list `xs` (disjoint from `u*`) into `u*`! -/
private theorem push_pairs_to_hub {V : Type} [DecidableEq V] {G : Graph V} (u : V)
    (xs : List V) (hnd : xs.Nodup) (hadj : ∀ x ∈ xs, G.adj x u) (B : Board V) :
    ∃ B', Reach G B B' ∧
      B' u = B u + total xs (fun x => B x / 2) ∧
      ∀ v, v ≠ u → v ∉ xs → B' v = B v := by
  induction xs generalizing B with
  | nil => exact ⟨B, .refl B, by simp, fun _ _ _ => rfl⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have hau : G.adj a u := hadj a (List.Mem.head rest)
    have hne : a ≠ u := fun h => G.irrefl a (h ▸ hau)
    let B1 := afterBatch B a u (B a / 2)
    have hr1 : Reach G B B1 := reach_afterBatch hau (B a / 2) (by omega)
    rcases ih hnd.2 (fun x hx => hadj x (List.Mem.tail a hx)) B1 with ⟨B2, hr2, hB2u, hB2oth⟩
    refine ⟨B2, reach_trans hr1 hr2, ?_, ?_⟩
    · have hB1u : B1 u = B u + B a / 2 := by simp [B1, afterBatch, Ne.symm hne]
      have htot : total rest (fun x => B1 x / 2) = total rest (fun x => B x / 2) := by
        apply total_congr; intro x hx
        have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
        have hxu : x ≠ u := fun h => G.irrefl u (h ▸ hadj x (List.Mem.tail a hx))
        simp [B1, afterBatch, hxa, hxu]
      rw [hB2u, hB1u, htot, total_cons]; omega
    · intro v hvu hv_not
      have hva : v ≠ a := fun h => hv_not (h ▸ List.Mem.head rest)
      have hvr : v ∉ rest := fun h => hv_not (List.Mem.tail a h)
      rw [hB2oth v hvu hvr]
      simp [B1, afterBatch, hva, hvu]

/-- Distribute `D v` pebbles from hub `u` to every `v ∈ xs` (`u ∉ xs`, `u ~ v`) when `2 * ∑_{v ∈ xs} D v ≤ B u`,
    preserving exact remainder `E u = B u - 2 * ∑_{v ∈ xs} D v` and leaving vertices outside `{u} ∪ xs` untouched. -/
private theorem distribute_from_hub_aux {V : Type} [DecidableEq V] {G : Graph V} (u : V)
    (xs : List V) (hnd : xs.Nodup) (hadj : ∀ x ∈ xs, G.adj u x) (D B : Board V)
    (hrem : 2 * total xs D ≤ B u) :
    ∃ E, Reach G B E ∧ E u = B u - 2 * total xs D ∧
      (∀ x ∈ xs, D x ≤ E x) ∧ (∀ y, y ≠ u → y ∉ xs → E y = B y) := by
  induction xs generalizing B with
  | nil =>
    simp only [total_nil, Nat.mul_zero, Nat.sub_zero]
    exact ⟨B, .refl B, rfl, by simp, fun _ _ _ => rfl⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [total_cons, Nat.mul_add] at hrem ⊢
    have hua : G.adj u a := hadj a (List.Mem.head rest)
    have hne : u ≠ a := fun h => G.irrefl u (h ▸ hua)
    let B1 := afterBatch B u a (D a)
    have hr1 : Reach G B B1 := reach_afterBatch hua (D a) (by omega)
    have hB1u : B1 u = B u - 2 * D a := by simp [B1, afterBatch]
    rcases ih hnd.2 (fun x hx => hadj x (List.Mem.tail a hx)) B1 (by omega) with ⟨E, hr2, hEu, hErest, hEoth⟩
    refine ⟨E, reach_trans hr1 hr2, ?_, ?_, ?_⟩
    · rw [hEu, hB1u]; omega
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
      · rw [hEoth x (Ne.symm hne) hnd.1]; simp [B1, afterBatch, Ne.symm hne]
      · exact hErest x hxr
    · intro y hyu hyn
      have hya : y ≠ a := fun h => hyn (h ▸ List.Mem.head rest)
      have hyr : y ∉ rest := fun h => hyn (List.Mem.tail a h)
      rw [hEoth y hyu hyr]; simp [B1, afterBatch, hyu, hya]

/-- **Upper Bound for Every Cone `G = H' ∨ K_1`:**
    If `u*` is universal (`∀ v ≠ u*, G.adj u* v`), then for EVERY `t ≥ 1` and EVERY `D` with `mass G D = t`:
      `π(G, D) ≤ n + 4t - s(D) - 2`. -/
theorem thm_cone_upper_bound {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (u : V) (huniv : ∀ v : V, v ≠ u → G.adj u v) (t : Nat) (ht : 1 ≤ t)
    (D : Board V) (hDt : mass G D = t) :
    piDist G hconn D ≤ G.order + 4 * t - supportSize G D - 2 := by
  have hgen : ∀ (m : Nat) (_hm : 1 ≤ m) (D : Board V), mass G D = m →
      piDist G hconn D ≤ G.order + 4 * m - supportSize G D - 2 := by
    intro m; induction m with
    | zero => intro h0; omega
    | succ r ih =>
      intro _ D hDm
      apply piDist_le_of_upper
      intro C hCm
      -- First check if some `v ∈ supp(D)` already has `C v ≥ 1`:
      by_cases hhit : ∃ v : V, 1 ≤ D v ∧ 1 ≤ C v
      · rcases hhit with ⟨v, hDv, hCv⟩
        by_cases hr0 : r = 0
        · -- `mass G D = 1` and `1 ≤ D v`, so `D = single v 1`, already covered!
          refine ⟨C, .refl C, fun w => ?_⟩
          by_cases hwv : w = v
          · subst hwv
            have hle : D w ≤ mass G D := le_total_of_mem (G.complete w)
            omega
          · have hDw0 : D w = 0 := by
              have h2 := mass_decAt G hDv
              have h0 : mass G (decAt D v) = 0 := by omega
              have := (total_eq_zero_iff.mp h0) w (G.complete w)
              simpa [decAt, hwv] using this
            omega
        · have hm' : mass G (decAt D v) = r := by have := mass_decAt G hDv; omega
          have hs' := supportSize_decAt_ge G D v
          have hIH := ih (by omega) (decAt D v) hm'
          have hCm' := mass_decAt G hCv
          -- `G.order + 4*r - s(D - e_v) - 2 ≤ G.order + 4*(r+1) - s(D) - 3 ≤ mass G (decAt C v)`!
          have hs_le : supportSize G D ≤ G.order := List.length_filter_le _ _
          have hcov := (piDist_spec G hconn (decAt D v)).1 (decAt C v) (by omega)
          exact coversDist_of_decAt G hCv hDv hcov
      · -- `C v = 0` for all `v ∈ supp(D)`!
        have hC_zero_supp : ∀ v, 1 ≤ D v → C v = 0 := fun v hDv => by
          by_cases hCv : 1 ≤ C v; · exact absurd ⟨v, hDv, hCv⟩ hhit
          · omega
        let Slist := G.verts.filter (fun v => decide (0 < D v ∧ v ≠ u))
        let PushList := G.verts.filter (fun v => decide (D v = 0 ∧ v ≠ u))
        have hPush_nd : PushList.Nodup := G.nodup.filter _
        have hS_nd : Slist.Nodup := G.nodup.filter _
        have hPush_adj : ∀ x ∈ PushList, G.adj x u := fun x hx =>
          G.symm (huniv x (of_decide_eq_true (List.mem_filter.mp hx).2).2)
        have hS_adj : ∀ x ∈ Slist, G.adj u x := fun x hx =>
          huniv x (of_decide_eq_true (List.mem_filter.mp hx).2).2
        rcases push_pairs_to_hub u PushList hPush_nd hPush_adj C with ⟨C1, hr1, hC1u, _⟩
        -- Count `C1 u = C u + total PushList (C · / 2)`!
        have htot_C : mass G C = C u + total PushList C := by
          have haux : ∀ l : List V, l.Nodup → u ∈ l → (∀ v ∈ l, 1 ≤ D v → C v = 0) →
              total l C = C u + total (l.filter (fun v => decide (D v = 0 ∧ v ≠ u))) C := by
            intro l hnd hu h0; induction l with
            | nil => cases hu
            | cons a rest ihr =>
              rw [List.nodup_cons] at hnd
              simp only [total_cons, List.filter_cons]
              rcases List.mem_cons.mp hu with rfl | hur
              · have h1 : decide (D u = 0 ∧ u ≠ u) = false := by simp
                simp only [h1, Bool.false_eq_true, ↓reduceIte]
                have hrest : total rest C = total (rest.filter (fun v => decide (D v = 0 ∧ v ≠ u))) C := by
                  have haux2 : ∀ xs : List V, u ∉ xs → (∀ v ∈ xs, 1 ≤ D v → C v = 0) →
                      total xs C = total (xs.filter (fun v => decide (D v = 0 ∧ v ≠ u))) C := by
                    intro xs hna h0x; induction xs with
                    | nil => rfl
                    | cons b rs ihx =>
                      have hba : b ≠ u := fun h => hna (h ▸ List.Mem.head rs)
                      have ihx' := ihx (fun h => hna (List.Mem.tail b h)) (fun v hv => h0x v (List.Mem.tail b hv))
                      simp only [total_cons, List.filter_cons]
                      by_cases hDb : D b = 0
                      · have hc : decide (D b = 0 ∧ b ≠ u) = true := decide_eq_true ⟨hDb, hba⟩
                        simp only [hc, ↓reduceIte, total_cons]; omega
                      · have hc : decide (D b = 0 ∧ b ≠ u) = false := decide_eq_false (fun h => hDb h.1)
                        have hCb := h0x b (List.Mem.head rs) (by omega)
                        simp only [hc, Bool.false_eq_true, ↓reduceIte, hCb, Nat.zero_add]; exact ihx'
                  exact haux2 rest hnd.1 (fun v hv => h0 v (List.Mem.tail u hv))
                rw [hrest]
              · have hau : a ≠ u := fun h => hnd.1 (h ▸ hur)
                have ih' := ihr hnd.2 hur (fun v hv => h0 v (List.Mem.tail a hv))
                by_cases hDa : D a = 0
                · have hc : decide (D a = 0 ∧ a ≠ u) = true := decide_eq_true ⟨hDa, hau⟩
                  simp only [hc, ↓reduceIte, total_cons]; omega
                · have hc : decide (D a = 0 ∧ a ≠ u) = false := decide_eq_false (fun h => hDa h.1)
                  have hCa := h0 a (List.Mem.head rest) (by omega)
                  simp only [hc, Bool.false_eq_true, ↓reduceIte, hCa, Nat.zero_add]; exact ih'
          exact haux G.verts G.nodup (G.complete u) (fun v _ => hC_zero_supp v)
        have hPush_len : PushList.length + supportSize G D + (if D u = 0 then 1 else 0) = G.order := by
          have haux : ∀ l : List V, l.Nodup → u ∈ l →
              (l.filter (fun v => decide (D v = 0 ∧ v ≠ u))).length +
              (l.filter (fun v => decide (0 < D v))).length + (if D u = 0 then 1 else 0) = l.length := by
            intro l hnd hu; induction l with
            | nil => cases hu
            | cons a rest ihr =>
              rw [List.nodup_cons] at hnd
              simp only [List.filter_cons, List.length_cons]
              rcases List.mem_cons.mp hu with rfl | hur
              · have hrest : ∀ xs : List V, u ∉ xs →
                    (xs.filter (fun v => decide (D v = 0 ∧ v ≠ u))).length +
                    (xs.filter (fun v => decide (0 < D v))).length = xs.length := by
                  intro xs hna; induction xs with
                  | nil => simp
                  | cons b rs ihx =>
                    have hba : b ≠ u := fun h => hna (h ▸ List.Mem.head rs)
                    have ihx' := ihx (fun h => hna (List.Mem.tail b h))
                    simp only [List.filter_cons, List.length_cons]
                    by_cases hDb : D b = 0
                    · have hc1 : decide (D b = 0 ∧ b ≠ u) = true := decide_eq_true ⟨hDb, hba⟩
                      have hc2 : decide (0 < D b) = false := decide_eq_false (by omega)
                      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                    · have hc1 : decide (D b = 0 ∧ b ≠ u) = false := decide_eq_false (fun h => hDb h.1)
                      have hc2 : decide (0 < D b) = true := decide_eq_true (by omega)
                      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                have h1 := hrest rest hnd.1
                have hc0 : decide (D u = 0 ∧ u ≠ u) = false := decide_eq_false (fun h => h.2 rfl)
                by_cases hDa : D u = 0
                · have hc2 : decide (0 < D u) = false := decide_eq_false (by omega)
                  rw [hc0, hc2]; simp only [hDa, Bool.false_eq_true, ↓reduceIte]; omega
                · have hc2 : decide (0 < D u) = true := decide_eq_true (by omega)
                  rw [hc0, hc2]; simp only [hDa, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              · have hau : a ≠ u := fun h => hnd.1 (h ▸ hur)
                have ih' := ihr hnd.2 hur
                by_cases hDa : D a = 0
                · have hc1 : decide (D a = 0 ∧ a ≠ u) = true := decide_eq_true ⟨hDa, hau⟩
                  have hc2 : decide (0 < D a) = false := decide_eq_false (by omega)
                  simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                · have hc1 : decide (D a = 0 ∧ a ≠ u) = false := decide_eq_false (fun h => hDa h.1)
                  have hc2 : decide (0 < D a) = true := decide_eq_true (by omega)
                  simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          exact haux G.verts G.nodup (G.complete u)
        have htot_D : total Slist D + D u = mass G D := by
          have haux : ∀ l : List V, l.Nodup → u ∈ l →
              total (l.filter (fun v => decide (0 < D v ∧ v ≠ u))) D + D u = total l D := by
            intro l hnd hu; induction l with
            | nil => cases hu
            | cons a rest ihr =>
              rw [List.nodup_cons] at hnd
              simp only [List.filter_cons, total_cons]
              rcases List.mem_cons.mp hu with rfl | hur
              · have h1 : decide (0 < D u ∧ u ≠ u) = false := by simp
                simp only [h1, Bool.false_eq_true, ↓reduceIte]
                have hrest : ∀ xs : List V, u ∉ xs →
                    total (xs.filter (fun v => decide (0 < D v ∧ v ≠ u))) D = total xs D := by
                  intro xs hna; induction xs with
                  | nil => rfl
                  | cons b rs ihx =>
                    have hba : b ≠ u := fun h => hna (h ▸ List.Mem.head rs)
                    have ihx' := ihx (fun h => hna (List.Mem.tail b h))
                    simp only [List.filter_cons, total_cons]
                    by_cases hpos : 0 < D b
                    · have hc : decide (0 < D b ∧ b ≠ u) = true := decide_eq_true ⟨hpos, hba⟩
                      simp only [hc, ↓reduceIte, total_cons]; omega
                    · have hc : decide (0 < D b ∧ b ≠ u) = false := decide_eq_false (fun h => hpos h.1)
                      have h0 : D b = 0 := by omega
                      rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, h0, Nat.zero_add]; exact ihx'
                rw [hrest rest hnd.1]; omega
              · have hau : a ≠ u := fun h => hnd.1 (h ▸ hur)
                have ih' := ihr hnd.2 hur
                by_cases hpos : 0 < D a
                · have hc : decide (0 < D a ∧ a ≠ u) = true := decide_eq_true ⟨hpos, hau⟩
                  simp only [hc, ↓reduceIte, total_cons]; omega
                · have hc : decide (0 < D a ∧ a ≠ u) = false := decide_eq_false (fun h => hpos h.1)
                  have h0 : D a = 0 := by omega
                  rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, h0, Nat.zero_add]; omega
          exact haux G.verts G.nodup (G.complete u)
        have hodd := total_eq_two_mul_div_add_odd PushList C
        have hodd_le : (PushList.filter (fun v => decide (C v % 2 = 1))).length ≤ PushList.length :=
          List.length_filter_le _ _
        -- Check `2 * total Slist D + D u ≤ C1 u` in both subcases `D u = 0` and `1 ≤ D u`!
        have hsup_ge1 : 1 ≤ supportSize G D := by
          have hex : ∃ v ∈ G.verts, 0 < D v := by
            apply Classical.byContradiction; intro hno
            have hz : mass G D = 0 := total_zero_of_all_zero fun v hv => by
              by_cases h : 0 < D v; · exact absurd ⟨v, hv, h⟩ hno
              · omega
            omega
          rcases hex with ⟨v, hv, hDv⟩
          have hm : v ∈ support G D := List.mem_filter.mpr ⟨hv, decide_eq_true hDv⟩
          cases hf : support G D with
          | nil => rw [hf] at hm; cases hm
          | cons _ _ => unfold supportSize; rw [hf]; simp
        have hsup_le : supportSize G D ≤ G.order := List.length_filter_le _ _
        have hC1u_ge : 2 * total Slist D + D u ≤ C1 u := by
          by_cases hDu0 : D u = 0
          · simp only [hDu0, ↓reduceIte] at hPush_len
            -- `2 * C1 u = 2 * C u + total PushList C - odd = mass G C + C u - odd ≥ (n + 4(r+1) - s - 2) + C u - (n - s - 1) = 4(r+1) - 1 + C u`!
            -- Since `2 * C1 u` is even and `≥ 4(r+1) - 1`, `C1 u ≥ 2*(r+1)`!
            omega
          · have hDu1 : 1 ≤ D u := by omega
            have hCu0 : C u = 0 := hC_zero_supp u hDu1
            simp only [hDu0, ↓reduceIte] at hPush_len
            -- `2 * C1 u = mass G C - odd ≥ (n + 4(r+1) - s - 2) - (n - s) = 4(r+1) - 2`,
            -- so `C1 u ≥ 2*(r+1) - 1 ≥ 2*(r+1) - D u = 2 * total Slist D + D u`!
            omega
        rcases distribute_from_hub_aux u Slist hS_nd hS_adj D C1 (by omega) with ⟨E, hr2, hEu, hES, _⟩
        refine ⟨E, reach_trans hr1 hr2, fun w => ?_⟩
        by_cases hwu : w = u
        · subst hwu; omega
        · by_cases hDw : 0 < D w
          · exact hES w (List.mem_filter.mpr ⟨G.complete w, decide_eq_true ⟨hDw, hwu⟩⟩)
          · omega
  exact hgen t ht D hDt

/-- **Exact Universal STC for All Cones with a Degree-1 Vertex:**
    For EVERY connected graph `G` of order `n ≥ 3` with a universal vertex `u*` and a leaf `y` (`deg G y = 1`),
    and every `t ≥ 1` and target distribution `D` with `mass G D = t`:
    1. `π_t(G) = n + 4t - 3`, AND
    2. `π(G, D) ≤ n + 4t - s(D) - 2 = π_t(G) - s(D) + 1`. -/
theorem thm_cone_with_leaf_stc {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 3 ≤ G.order) (u y : V)
    (huniv : ∀ v : V, v ≠ u → G.adj u v) (hleaf : deg G y = 1)
    (t : Nat) (ht : 1 ≤ t) :
    piK G hconn t = G.order + 4 * t - 3 ∧
    ∀ D : Board V, mass G D = t →
      piDist G hconn D ≤ piK G hconn t - supportSize G D + 1 := by
  have hyu : y ≠ u := by
    intro h; subst h
    have hdu : deg G y = G.order - 1 := by
      have haux : ∀ l : List V, l.Nodup → y ∈ l →
          (l.filter (fun v => @decide (G.adj y v) (Classical.propDecidable _))).length + 1 = l.length := by
        intro l hnd hy; induction l with
        | nil => cases hy
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hy with rfl | hyr
          · have hirr : @decide (G.adj y y) (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) (G.irrefl y)
            simp only [hirr, Bool.false_eq_true, ↓reduceIte]
            have hfeq : rest.filter (fun v => @decide (G.adj y v) (Classical.propDecidable _)) = rest :=
              List.filter_eq_self.mpr fun x hx => @decide_eq_true _ (Classical.propDecidable _) (huniv x (fun h => hnd.1 (h ▸ hx)))
            rw [hfeq]
          · have hay : a ≠ y := fun h => hnd.1 (h ▸ hyr)
            have hadj : @decide (G.adj y a) (Classical.propDecidable _) = true :=
              @decide_eq_true _ (Classical.propDecidable _) (huniv a hay)
            simp only [hadj, ↓reduceIte, List.length_cons]; have := ih hnd.2 hyr; omega
      have := haux G.verts G.nodup (G.complete y)
      unfold deg Graph.order; omega
    omega
  -- Pick a third vertex `r ∉ {u, y}` (exists since `G.order ≥ 3`)!
  have hex_r : ∃ r : V, r ≠ u ∧ r ≠ y := by
    cases hv : G.verts with
    | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
    | cons a l1 =>
      cases l1 with
      | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
      | cons b l2 =>
        cases l2 with
        | nil => unfold Graph.order at hord; rw [hv] at hord; simp at hord
        | cons c l3 =>
          have hnd := G.nodup; rw [hv, List.nodup_cons] at hnd
          have hnd2 := hnd.2; rw [List.nodup_cons] at hnd2
          have hab : a ≠ b := fun h => hnd.1 (h ▸ List.Mem.head _)
          have hac : a ≠ c := fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.head _))
          have hbc : b ≠ c := fun h => hnd2.1 (h ▸ List.Mem.head _)
          by_cases ha1 : a ≠ u ∧ a ≠ y
          · exact ⟨a, ha1⟩
          · by_cases hb1 : b ≠ u ∧ b ≠ y
            · exact ⟨b, hb1⟩
            · refine ⟨c, ?_, ?_⟩
              · intro hcu; subst hcu
                by_cases hay : a = y
                · subst hay; exact hb1 ⟨fun h => hbc h, fun h => hab h.symm⟩
                · exact ha1 ⟨fun h => hac h, hay⟩
              · intro hcy; subst hcy
                by_cases hau : a = u
                · subst hau; exact hb1 ⟨fun h => hab h.symm, fun h => hbc h⟩
                · exact ha1 ⟨hau, fun h => hac h⟩
  rcases hex_r with ⟨r, hru, hry⟩
  -- Since `y ~ u` and `deg G y = 1`, `¬ G.adj y r`!
  have hnadj : ¬ G.adj y r := by
    intro hyr
    have hu_in : u ∈ G.verts.filter (fun v => @decide (G.adj y v) (Classical.propDecidable _)) :=
      List.mem_filter.mpr ⟨G.complete u, @decide_eq_true _ (Classical.propDecidable _) (G.symm (huniv y hyu))⟩
    have hr_in : r ∈ G.verts.filter (fun v => @decide (G.adj y v) (Classical.propDecidable _)) :=
      List.mem_filter.mpr ⟨G.complete r, @decide_eq_true _ (Classical.propDecidable _) hyr⟩
    cases hf : G.verts.filter (fun v => @decide (G.adj y v) (Classical.propDecidable _)) with
    | nil => rw [hf] at hu_in; cases hu_in
    | cons a rest =>
      cases rest with
      | cons _ _ => unfold deg at hleaf; rw [hf] at hleaf; simp at hleaf
      | nil =>
        rw [hf, List.mem_singleton] at hu_in hr_in
        exact hru (hr_in.trans hu_in.symm)
  have hlow : G.order + 4 * t - 3 ≤ piK G hconn t := by
    have h1 := theta_degree_lower_bound G hconn (Ne.symm hry) hnadj t ht
    rw [hleaf] at h1
    exact Nat.le_trans (by omega) (Nat.le_trans h1 (piRooted_le_piK G hconn r t))
  have hup : piK G hconn t ≤ G.order + 4 * t - 3 := by
    apply piK_le_of_upper
    intro x B hBm
    have h1 := thm_cone_upper_bound G hconn u huniv t ht (single x t) (mass_single G x t)
    have hsup1 : supportSize G (single x t) = 1 := by
      have haux : ∀ l : List V, l.Nodup → x ∈ l →
          (l.filter (fun v => decide (0 < single x t v))).length = 1 := by
        intro l hnd hx; induction l with
        | nil => cases hx
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
          rcases List.mem_cons.mp hx with rfl | hxr
          · have hpos : 0 < single x t x := by simp [single]; omega
            simp only [hpos, decide_true, ↓reduceIte, List.length_cons]
            have hnil : rest.filter (fun v => decide (0 < single x t v)) = [] := by
              have haux2 : ∀ xs : List V, x ∉ xs → xs.filter (fun v => decide (0 < single x t v)) = [] := by
                intro xs hna; induction xs with
                | nil => rfl
                | cons b rs ihx =>
                  have hba : b ≠ x := fun h => hna (h ▸ List.Mem.head rs)
                  simp only [List.filter_cons, single, hba, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.false_eq_true]
                  exact ihx (fun h => hna (List.Mem.tail b h))
              exact haux2 rest hnd.1
            rw [hnil]; rfl
          · have hax : a ≠ x := fun h => hnd.1 (h ▸ hxr)
            simp only [single, hax, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.false_eq_true]
            exact ih hnd.2 hxr
      exact haux G.verts G.nodup (G.complete x)
    rw [hsup1, piDist_single_eq_piRooted] at h1
    exact (piRooted_spec G hconn x t).1 B (by omega)
  have hpi : piK G hconn t = G.order + 4 * t - 3 := Nat.le_antisymm hup hlow
  refine ⟨hpi, fun D hDt => ?_⟩
  have h1 := thm_cone_upper_bound G hconn u huniv t ht D hDt
  have hs_le : supportSize G D ≤ G.order := List.length_filter_le _ _
  rw [hpi]; omega

/-! ## 5. Exact Universal STC for Complete Graphs `K_n` and `K_n - M` -/

/-- **Complete Graphs `K_n` (`n ≥ 2`):**
    If `G` is complete (`∀ u ≠ v, G.adj u v`) of order `n ≥ 2`, then for every `t ≥ 1` and `D` (`|D| = t`):
      `π_t(K_n) = n + 2t - 2` and `π(K_n, D) ≤ n + 2t - s(D) - 1 = π_t(K_n) - s(D) + 1`! -/
theorem thm_Kn_stc {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) (hcomp : ∀ u v : V, u ≠ v → G.adj u v) (t : Nat) (ht : 1 ≤ t) :
    piK G hconn t = G.order + 2 * t - 2 ∧
    ∀ D : Board V, mass G D = t →
      piDist G hconn D ≤ piK G hconn t - supportSize G D + 1 := by
  have hupper_dist : ∀ (m : Nat) (_hm : 1 ≤ m) (D : Board V), mass G D = m →
      piDist G hconn D ≤ G.order + 2 * m - supportSize G D - 1 := by
    intro m; induction m with
    | zero => intro h0; omega
    | succ r ih =>
      intro _ D hDm
      apply piDist_le_of_upper
      intro C hCm
      by_cases hhit : ∃ v : V, 1 ≤ D v ∧ 1 ≤ C v
      · rcases hhit with ⟨v, hDv, hCv⟩
        by_cases hr0 : r = 0
        · refine ⟨C, .refl C, fun w => ?_⟩
          by_cases hwv : w = v
          · subst hwv; have hle : D w ≤ mass G D := le_total_of_mem (G.complete w); omega
          · have h2 := mass_decAt G hDv
            have h0 : mass G (decAt D v) = 0 := by omega
            have := (total_eq_zero_iff.mp h0) w (G.complete w)
            simp [decAt, hwv] at this; omega
        · have hm' : mass G (decAt D v) = r := by have := mass_decAt G hDv; omega
          have hs' := supportSize_decAt_ge G D v
          have hIH := ih (by omega) (decAt D v) hm'
          have hCm' := mass_decAt G hCv
          have hs_le : supportSize G D ≤ G.order := List.length_filter_le _ _
          exact coversDist_of_decAt G hCv hDv ((piDist_spec G hconn (decAt D v)).1 _ (by omega))
      · -- `C|_S = 0`: `out = {v : D v = 0}` has `out.length = n - s(D)` and `total out C ≥ n - s(D) + 2(r+1) - 1`,
        -- so `total out (C · / 2) ≥ r + 1 = mass G D`, and in `K_n` every pair on `out` moves directly to `supp(D)`!
        have hC_zero_S : ∀ v, 1 ≤ D v → C v = 0 := fun v hDv => by
          by_cases h : 1 ≤ C v; · exact absurd ⟨v, hDv, h⟩ hhit
          · omega
        let out := G.verts.filter (fun v => decide (D v = 0))
        have hout_nd : out.Nodup := G.nodup.filter _
        have hout_len : out.length + supportSize G D = G.order := by
          have hsp := filter_len_add_complement G.verts (fun v => decide (0 < D v))
          have heq : out = G.verts.filter (fun v => !decide (0 < D v)) := by
            apply List.filter_congr; intro v _; by_cases h : 0 < D v <;> simp [h] <;> omega
          rw [heq]; unfold Graph.order supportSize support; omega
        have hout_tot : total out C = mass G C := by
          have hsp := total_filter_split G.verts (fun v => decide (0 < D v)) C
          have h0 : total (G.verts.filter (fun v => decide (0 < D v))) C = 0 :=
            total_zero_of_all_zero fun v hv => hC_zero_S v (of_decide_eq_true (List.mem_filter.mp hv).2)
          have heq : out = G.verts.filter (fun v => !decide (0 < D v)) := by
            apply List.filter_congr; intro v _; by_cases h : 0 < D v <;> simp [h] <;> omega
          rw [heq]; unfold mass; omega
        have hodd := total_eq_two_mul_div_add_odd out C
        have hodd_le : (out.filter (fun v => decide (C v % 2 = 1))).length ≤ out.length := List.length_filter_le _ _
        have hs_le : supportSize G D ≤ G.order := List.length_filter_le _ _
        have hP_ge : r + 1 ≤ total out (fun u => C u / 2) := by omega
        have hkn_match : ∀ (k : Nat) (D' C' : Board V),
            mass G D' = k → (∀ u ∈ out, D' u = 0) → k ≤ total out (fun u => C' u / 2) →
            CoversDist G C' D' := by
          intro k; induction k with
          | zero =>
            intro D' C' hD0 _ _
            refine ⟨C', .refl C', fun v => ?_⟩
            have := (total_eq_zero_iff.mp hD0) v (G.complete v); omega
          | succ q ihq =>
            intro D' C' hDq hDout hP
            have hex_v : ∃ v : V, 1 ≤ D' v := by
              apply Classical.byContradiction; intro hno
              have hz : mass G D' = 0 := total_zero_of_all_zero fun v _ => by
                by_cases h : 1 ≤ D' v; · exact absurd ⟨v, h⟩ hno
                · omega
              omega
            rcases hex_v with ⟨v0, hDv0⟩
            have hex_u : ∃ u ∈ out, 2 ≤ C' u := by
              apply Classical.byContradiction; intro hno
              have hz : total out (fun u => C' u / 2) = 0 := total_zero_of_all_zero fun u hu => by
                by_cases h2 : 2 ≤ C' u; · exact absurd ⟨u, hu, h2⟩ hno
                · omega
              omega
            rcases hex_u with ⟨u0, hu0, hCu0⟩
            have hu0v0 : u0 ≠ v0 := fun h => by have := hDout u0 hu0; subst h; omega
            let C1 : Board V := fun w => if w = u0 then C' u0 - 2 else C' w
            have hstep_dec : afterStep C' u0 v0 = addBoard C1 (single v0 1) := funext fun w => by
              unfold afterStep addBoard C1 single
              by_cases h1 : w = u0; · subst h1; simp [hu0v0]
              · by_cases h2 : w = v0; · subst h2; simp [h1]
                · simp [h1, h2]
            have hP_drop : ∀ (l : List V), l.Nodup →
                total l (fun u => C1 u / 2) + (if u0 ∈ l then 1 else 0) = total l (fun u => C' u / 2) := by
              intro l hnd; induction l with
              | nil => simp
              | cons a rs ihr =>
                rw [List.nodup_cons] at hnd; have ih' := ihr hnd.2
                simp only [total_cons, List.mem_cons]
                by_cases ha : a = u0
                · subst ha; simp only [C1, ↓reduceIte, true_or, hnd.1] at ih' ⊢; omega
                · simp only [C1, ha, ↓reduceIte, Ne.symm ha, false_or] at ih' ⊢; omega
            have hP1 : q ≤ total out (fun u => C1 u / 2) := by
              have h1 := hP_drop out hout_nd; simp only [hu0, ↓reduceIte] at h1; omega
            have hD1out : ∀ u ∈ out, decAt D' v0 u = 0 := fun u hu => by
              have := hDout u hu
              by_cases h : u = v0; · subst h; simp [decAt]; omega
              · simp [decAt, h, this]
            rcases ihq (decAt D' v0) C1 (by have := mass_decAt G hDv0; omega) hD1out hP1 with ⟨E1, hrE1, hE1⟩
            have hadd : Reach G (afterStep C' u0 v0) (addBoard E1 (single v0 1)) := by
              rw [hstep_dec]; exact reach_add G hrE1 (.refl _)
            refine ⟨addBoard E1 (single v0 1), reach_head (step_afterStep (hcomp u0 v0 hu0v0) hCu0) hadd, fun v => ?_⟩
            unfold addBoard single
            by_cases hvv0 : v = v0
            · subst hvv0; have := hE1 v; simp [decAt] at this ⊢; omega
            · have := hE1 v; simp [decAt, hvv0] at this ⊢; exact this
        exact hkn_match (r + 1) D C hDm (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2) hP_ge
  have hlow := piK_ge_n_add_2t_sub_2 G hconn hord t ht
  have hup : piK G hconn t ≤ G.order + 2 * t - 2 := by
    apply piK_le_of_upper; intro x B hBm
    have h1 := hupper_dist t ht (single x t) (mass_single G x t)
    have hs1 : supportSize G (single x t) = 1 := by
      have haux : ∀ l : List V, l.Nodup → x ∈ l → (l.filter (fun v => decide (0 < single x t v))).length = 1 := by
        intro l hnd hx; induction l with
        | nil => cases hx
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
          rcases List.mem_cons.mp hx with rfl | hxr
          · have hc : decide (0 < single x t x) = true := decide_eq_true (by simp [single]; omega)
            simp only [hc, ↓reduceIte, List.length_cons]
            have hnil : rest.filter (fun v => decide (0 < single x t v)) = [] := by
              have haux2 : ∀ xs : List V, x ∉ xs → xs.filter (fun v => decide (0 < single x t v)) = [] := by
                intro xs hna; induction xs with
                | nil => rfl
                | cons b rs ihx =>
                  have hba : b ≠ x := fun h => hna (h ▸ List.Mem.head rs)
                  have hc2 : decide (0 < single x t b) = false := decide_eq_false (by simp [single, hba])
                  simp only [List.filter_cons, hc2, Bool.false_eq_true, ↓reduceIte]
                  exact ihx (fun h => hna (List.Mem.tail b h))
              exact haux2 rest hnd.1
            rw [hnil]; rfl
          · have hax : a ≠ x := fun h => hnd.1 (h ▸ hxr)
            have hc : decide (0 < single x t a) = false := decide_eq_false (by simp [single, hax])
            simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2 hxr
      exact haux G.verts G.nodup (G.complete x)
    rw [hs1, piDist_single_eq_piRooted] at h1
    exact (piRooted_spec G hconn x t).1 B (by omega)
  have hpi : piK G hconn t = G.order + 2 * t - 2 := Nat.le_antisymm hup hlow
  refine ⟨hpi, fun D hDt => ?_⟩
  have h1 := hupper_dist t ht D hDt
  have hs_le : supportSize G D ≤ G.order := List.length_filter_le _ _
  rw [hpi]; omega

/-- Concrete operational lemma for `K_n - M` top-up delivery:
    Given `x ≠ y`, nodup `zs` disjoint from `{x, y}` adjacent to both `y` and `x`:
    we reach `E` leaving all vertices outside `{x, y} ∪ zs` untouched and placing on `x` at least:
    - `B x + total zs (fun z => B z / 2) + B y / 2` when `B y / 2 ≤ o` (`o = odd count in zs`), AND
    - `B x + total zs (fun z => B z / 2) + o + (B y - 2 * o) / 4` when `o ≤ B y / 2` and `zs ≠ []`! -/
private theorem kn_minus_m_topup_reach {V : Type} [DecidableEq V] {G : Graph V}
    (x y : V) (hxy : x ≠ y) (zs : List V) (hnd : zs.Nodup)
    (hx_not : x ∉ zs) (hy_not : y ∉ zs)
    (hadj_y : ∀ z ∈ zs, G.adj y z) (hadj_x : ∀ z ∈ zs, G.adj z x)
    (B : Board V) :
    let o := (zs.filter (fun z => decide (B z % 2 = 1))).length
    ∃ E, Reach G B E ∧
      (∀ w, w ≠ x → w ≠ y → w ∉ zs → E w = B w) ∧
      (B y / 2 ≤ o → B x + total zs (fun z => B z / 2) + B y / 2 ≤ E x) ∧
      (o ≤ B y / 2 → zs ≠ [] → B x + total zs (fun z => B z / 2) + o + (B y - 2 * o) / 4 ≤ E x) := by
  -- Step 1: Inductively top up odd vertices in `zs` from `y` as long as `2 ≤ B y`!
  have hstep1 : ∀ (ls : List V) (hndL : ls.Nodup) (_hxl : x ∉ ls) (_hyl : y ∉ ls)
      (_hy : ∀ z ∈ ls, G.adj y z) (_hx : ∀ z ∈ ls, G.adj z x) (C : Board V),
      let oL := (ls.filter (fun z => decide (C z % 2 = 1))).length
      let q := min (C y / 2) oL
      ∃ C1, Reach G C C1 ∧
        C1 x = C x + total ls (fun z => C z / 2) + q ∧
        C1 y = C y - 2 * q ∧
        (∀ w, w ≠ x → w ≠ y → w ∉ ls → C1 w = C w) := by
    intro ls; induction ls with
    | nil =>
      intro _ _ _ _ _ C
      exact ⟨C, .refl C, by simp, by simp, fun _ _ _ _ => rfl⟩
    | cons a rest ih =>
      intro hndL hxl hyl hy hx C
      rw [List.nodup_cons] at hndL
      have hxa : x ≠ a := fun h => hxl (h ▸ List.Mem.head rest)
      have hya : y ≠ a := fun h => hyl (h ▸ List.Mem.head rest)
      have hxr : x ∉ rest := fun h => hxl (List.Mem.tail a h)
      have hyr : y ∉ rest := fun h => hyl (List.Mem.tail a h)
      have hay : G.adj y a := hy a (List.Mem.head rest)
      have hax : G.adj a x := hx a (List.Mem.head rest)
      by_cases hodd : C a % 2 = 1 ∧ 2 ≤ C y
      · -- Move 1 pair `y → a` (making `a` even with `(C a / 2) + 1` pairs), then push all pairs `a → x`!
        let C1 := afterStep C y a
        let C2 := afterBatch C1 a x (C a / 2 + 1)
        have hr1 : Reach G C C2 :=
          reach_head (step_afterStep hay hodd.2)
            (reach_afterBatch hax (C a / 2 + 1) (by simp [afterStep, Ne.symm hya]; omega))
        have hC2x : C2 x = C x + C a / 2 + 1 := by simp [C2, C1, afterBatch, afterStep, hxa, hxy]; omega
        have hC2y : C2 y = C y - 2 := by simp [C2, C1, afterBatch, afterStep, hya, Ne.symm hxy]
        have hC2r : ∀ z ∈ rest, C2 z = C z := fun z hz => by
          have hza : z ≠ a := fun h => hndL.1 (h ▸ hz)
          have hzx : z ≠ x := fun h => hxr (h ▸ hz)
          have hzy : z ≠ y := fun h => hyr (h ▸ hz)
          simp [C2, C1, afterBatch, afterStep, hza, hzx, hzy]
        rcases ih hndL.2 hxr hyr (fun z hz => hy z (List.Mem.tail a hz))
            (fun z hz => hx z (List.Mem.tail a hz)) C2 with ⟨C3, hr3, h3x, h3y, h3oth⟩
        have htot_r : total rest (fun z => C2 z / 2) = total rest (fun z => C z / 2) :=
          total_congr fun z hz => by rw [hC2r z hz]
        have hfilt_r : (rest.filter (fun z => decide (C2 z % 2 = 1))).length =
            (rest.filter (fun z => decide (C z % 2 = 1))).length := by
          congr 1; apply List.filter_congr; intro z hz; rw [hC2r z hz]
        refine ⟨C3, reach_trans hr1 hr3, ?_, ?_, ?_⟩
        · simp only [List.filter_cons, hodd.1, decide_true, ↓reduceIte, List.length_cons, total_cons]
          rw [h3x, hC2x, hC2y, htot_r, hfilt_r]; omega
        · simp only [List.filter_cons, hodd.1, decide_true, ↓reduceIte, List.length_cons]
          rw [h3y, hC2y, hfilt_r]; omega
        · intro w hwx hwy hwn
          have hwa : w ≠ a := fun h => hwn (h ▸ List.Mem.head rest)
          have hwr : w ∉ rest := fun h => hwn (List.Mem.tail a h)
          rw [h3oth w hwx hwy hwr]; simp [C2, C1, afterBatch, afterStep, hwa, hwx, hwy]
      · -- Either `C a % 2 = 0` or `C y < 2`: just push `C a / 2` pairs `a → x`!
        let C1 := afterBatch C a x (C a / 2)
        have hr1 : Reach G C C1 := reach_afterBatch hax (C a / 2) (by omega)
        have hC1x : C1 x = C x + C a / 2 := by simp [C1, afterBatch, hxa]
        have hC1y : C1 y = C y := by simp [C1, afterBatch, hya, Ne.symm hxy]
        have hC1r : ∀ z ∈ rest, C1 z = C z := fun z hz => by
          have hza : z ≠ a := fun h => hndL.1 (h ▸ hz)
          have hzx : z ≠ x := fun h => hxr (h ▸ hz)
          simp [C1, afterBatch, hza, hzx]
        rcases ih hndL.2 hxr hyr (fun z hz => hy z (List.Mem.tail a hz))
            (fun z hz => hx z (List.Mem.tail a hz)) C1 with ⟨C2, hr2, h2x, h2y, h2oth⟩
        have htot_r : total rest (fun z => C1 z / 2) = total rest (fun z => C z / 2) :=
          total_congr fun z hz => by rw [hC1r z hz]
        have hfilt_r : (rest.filter (fun z => decide (C1 z % 2 = 1))).length =
            (rest.filter (fun z => decide (C z % 2 = 1))).length := by
          congr 1; apply List.filter_congr; intro z hz; rw [hC1r z hz]
        refine ⟨C2, reach_trans hr1 hr2, ?_, ?_, ?_⟩
        · rw [h2x, hC1x, hC1y, htot_r, hfilt_r]
          simp only [List.filter_cons, total_cons]
          by_cases h1 : C a % 2 = 1
          · have hCy1 : C y < 2 := by omega
            simp only [h1, decide_true, ↓reduceIte, List.length_cons]; omega
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        · rw [h2y, hC1y, hfilt_r]
          simp only [List.filter_cons]
          by_cases h1 : C a % 2 = 1
          · have hCy1 : C y < 2 := by omega
            simp only [h1, decide_true, ↓reduceIte, List.length_cons]; omega
          · have hc : decide (C a % 2 = 1) = false := decide_eq_false h1
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
        · intro w hwx hwy hwn
          have hwa : w ≠ a := fun h => hwn (h ▸ List.Mem.head rest)
          have hwr : w ∉ rest := fun h => hwn (List.Mem.tail a h)
          rw [h2oth w hwx hwy hwr]; simp [C1, afterBatch, hwa, hwx]
  rcases hstep1 zs hnd hx_not hy_not hadj_y hadj_x B with ⟨C1, hr1, h1x, h1y, h1oth⟩
  cases hzs : zs with
  | nil =>
    subst hzs
    refine ⟨C1, hr1, h1oth, ?_, fun _ hne => absurd rfl hne⟩
    intro hle; simp at hle h1x ⊢; omega
  | cons z0 zrest =>
    subst hzs
    let k4 := C1 y / 4
    let C2 := afterBatch C1 y z0 (2 * k4)
    let C3 := afterBatch C2 z0 x k4
    have hz0y : G.adj y z0 := hadj_y z0 (List.Mem.head zrest)
    have hz0x : G.adj z0 x := hadj_x z0 (List.Mem.head zrest)
    have hxz0 : x ≠ z0 := fun h => hx_not (h ▸ List.Mem.head zrest)
    have hyz0 : y ≠ z0 := fun h => hy_not (h ▸ List.Mem.head zrest)
    have hr2 : Reach G C1 C3 :=
      reach_trans (reach_afterBatch hz0y (2 * k4) (by omega))
        (reach_afterBatch hz0x k4 (by simp [afterBatch, Ne.symm hyz0]))
    have hC3x : C3 x = C1 x + k4 := by simp [C3, C2, afterBatch, hxz0, hxy]
    refine ⟨C3, reach_trans hr1 hr2, ?_, ?_, ?_⟩
    · intro w hwx hwy hwn
      have hwz0 : w ≠ z0 := fun h => hwn (h ▸ List.Mem.head zrest)
      rw [show C3 w = C1 w by simp [C3, C2, afterBatch, hwx, hwy, hwz0]]
      exact h1oth w hwx hwy hwn
    · intro hle; rw [hC3x, h1x]; omega
    · intro hge _
      rw [hC3x, h1x]
      have hk4 : k4 = (B y - 2 * ((z0 :: zrest).filter (fun z => decide (B z % 2 = 1))).length) / 4 := by
        dsimp only [k4]; rw [h1y]; congr 1; omega
      rw [hk4]; omega

/-- **Exact Universal STC for `K_n - M` (`n ≥ 4`, nonempty matching `M`):**
    Let `G` be a connected graph on `n ≥ 4` vertices where every vertex misses at most one other vertex
    (`∀ u v w, u ≠ v → u ≠ w → ¬ G.adj u v → ¬ G.adj u w → v = w`, i.e., `G = K_n - M` for a matching `M`),
    and `M` is nonempty (`∃ x y, x ≠ y ∧ ¬ G.adj x y`). Then for every `t ≥ 1` and every `D` (`|D| = t`):
    1. `π_t(G) = max (n + 2t - 2) (4 * t)`, AND
    2. `π(G, D) ≤ π_t(G) - s(D) + 1`. -/
theorem thm_Kn_minus_matching_stc {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 4 ≤ G.order)
    (hmatch : ∀ u v w : V, u ≠ v → u ≠ w → ¬ G.adj u v → ¬ G.adj u w → v = w)
    (hnonempty : ∃ x y : V, x ≠ y ∧ ¬ G.adj x y)
    (t : Nat) (ht : 1 ≤ t) :
    piK G hconn t = max (G.order + 2 * t - 2) (4 * t) ∧
    ∀ D : Board V, mass G D = t →
      piDist G hconn D ≤ piK G hconn t - supportSize G D + 1 := by
  -- Reusable list-filter splitting helpers (clean, zero repetition):
  have hfilt_le : ∀ (l : List V) (p q : V → Bool), (∀ z ∈ l, p z = true → q z = true) →
      (l.filter p).length ≤ (l.filter q).length := by
    intro l p q h; induction l with
    | nil => simp
    | cons a rs ih =>
      simp only [List.filter_cons]
      have ih' := ih (fun z hz => h z (List.Mem.tail a hz))
      cases hp : p a
      · cases hq : q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have hq : q a = true := h a (List.Mem.head rs) hp
        simp only [hq, ↓reduceIte, List.length_cons]; omega
  have hne1_len : ∀ (l : List V) (x : V), l.Nodup → x ∈ l →
      (l.filter (fun z => decide (z ≠ x))).length + 1 = l.length := by
    intro l x hnd hx; induction l with
    | nil => cases hx
    | cons a rs ih =>
      rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | hxr
      · have hc : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hfeq : rs.filter (fun z => decide (z ≠ x)) = rs :=
          List.filter_eq_self.mpr fun z hz => decide_eq_true (fun h => hnd.1 (h ▸ hz))
        rw [hfeq]
      · have hax : a ≠ x := fun h => hnd.1 (h ▸ hxr)
        have hc : decide (a ≠ x) = true := decide_eq_true hax
        simp only [hc, ↓reduceIte, List.length_cons]; have := ih hnd.2 hxr; omega
  have hne1_tot : ∀ (l : List V) (x : V) (f : V → Nat), l.Nodup → x ∈ l →
      total (l.filter (fun z => decide (z ≠ x))) f + f x = total l f := by
    intro l x f hnd hx; induction l with
    | nil => cases hx
    | cons a rs ih =>
      rw [List.nodup_cons] at hnd; simp only [List.filter_cons, total_cons]
      rcases List.mem_cons.mp hx with rfl | hxr
      · have hc : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hfeq : rs.filter (fun z => decide (z ≠ x)) = rs :=
          List.filter_eq_self.mpr fun z hz => decide_eq_true (fun h => hnd.1 (h ▸ hz))
        rw [hfeq]; omega
      · have hax : a ≠ x := fun h => hnd.1 (h ▸ hxr)
        have hc : decide (a ≠ x) = true := decide_eq_true hax
        simp only [hc, ↓reduceIte, total_cons]; have := ih hnd.2 hxr; omega
  have hne2_len : ∀ (l : List V) (x y : V), l.Nodup → x ≠ y → x ∈ l → y ∈ l →
      (l.filter (fun z => decide (z ≠ x ∧ z ≠ y))).length + 2 = l.length := by
    intro l x y hnd hxy hx hy
    have h1 := hne1_len l x hnd hx
    have hy' : y ∈ l.filter (fun z => decide (z ≠ x)) := List.mem_filter.mpr ⟨hy, decide_eq_true (Ne.symm hxy)⟩
    have h2 := hne1_len (l.filter (fun z => decide (z ≠ x))) y (hnd.filter _) hy'
    have hfeq : (l.filter (fun z => decide (z ≠ x))).filter (fun z => decide (z ≠ y)) =
        l.filter (fun z => decide (z ≠ x ∧ z ≠ y)) := by
      rw [List.filter_filter]; apply List.filter_congr; intro z _
      by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy]
    rw [hfeq] at h2; omega
  have hne2_tot : ∀ (l : List V) (x y : V) (f : V → Nat), l.Nodup → x ≠ y → x ∈ l → y ∈ l →
      total (l.filter (fun z => decide (z ≠ x ∧ z ≠ y))) f + f x + f y = total l f := by
    intro l x y f hnd hxy hx hy
    have h1 := hne1_tot l x f hnd hx
    have hy' : y ∈ l.filter (fun z => decide (z ≠ x)) := List.mem_filter.mpr ⟨hy, decide_eq_true (Ne.symm hxy)⟩
    have h2 := hne1_tot (l.filter (fun z => decide (z ≠ x))) y f (hnd.filter _) hy'
    have hfeq : (l.filter (fun z => decide (z ≠ x))).filter (fun z => decide (z ≠ y)) =
        l.filter (fun z => decide (z ≠ x ∧ z ≠ y)) := by
      rw [List.filter_filter]; apply List.filter_congr; intro z _
      by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy]
    rw [hfeq] at h2; omega
  -- Part 1: Exact `piK G hconn t = max (n + 2t - 2) (4t)`!
  have hlow_n : G.order + 2 * t - 2 ≤ piK G hconn t := piK_ge_n_add_2t_sub_2 G hconn (by omega) t ht
  have hlow_4t : 4 * t ≤ piK G hconn t := by
    rcases hnonempty with ⟨x, y, hxy, hnadj⟩
    have h1 := theta_degree_lower_bound G hconn (Ne.symm hxy) (fun h => hnadj (G.symm h)) t ht
    have hdegy : deg G y ≤ G.order - 2 := by
      have hle := hfilt_le G.verts (fun v => @decide (G.adj y v) (Classical.propDecidable _))
        (fun z => decide (z ≠ x ∧ z ≠ y)) fun z _ hz => by
          have hadj : G.adj y z := @of_decide_eq_true _ (Classical.propDecidable _) hz
          exact decide_eq_true ⟨fun h => hnadj (h ▸ G.symm hadj), fun h => G.irrefl y (h ▸ hadj)⟩
      have hlen := hne2_len G.verts x y G.nodup hxy (G.complete x) (G.complete y)
      unfold deg Graph.order; omega
    exact Nat.le_trans (by omega) (Nat.le_trans h1 (piRooted_le_piK G hconn x t))
  have hup_single : ∀ (m : Nat) (_hm : 1 ≤ m) (x : V),
      HasRootedUpper G x m (max (G.order + 2 * m - 2) (4 * m)) := by
    intro m hm x B hBm
    by_cases hex_non : ∃ y : V, y ≠ x ∧ ¬ G.adj x y
    · rcases hex_non with ⟨y, hyx, hnadj⟩
      let zs := G.verts.filter (fun z => decide (z ≠ x ∧ z ≠ y))
      have hzs_nd : zs.Nodup := G.nodup.filter _
      have hx_not : x ∉ zs := fun h => (of_decide_eq_true (List.mem_filter.mp h).2).1 rfl
      have hy_not : y ∉ zs := fun h => (of_decide_eq_true (List.mem_filter.mp h).2).2 rfl
      have hadj_y : ∀ z ∈ zs, G.adj y z := fun z hz => by
        have h := of_decide_eq_true (List.mem_filter.mp hz).2
        apply Classical.byContradiction; intro hna
        exact h.1 (hmatch y z x (Ne.symm h.2) hyx hna (fun h1 => hnadj (G.symm h1)))
      have hadj_x : ∀ z ∈ zs, G.adj z x := fun z hz => by
        have h := of_decide_eq_true (List.mem_filter.mp hz).2
        apply Classical.byContradiction; intro hna
        exact h.2 (hmatch x z y (Ne.symm h.1) (Ne.symm hyx) (fun h1 => hna (G.symm h1)) hnadj)
      have hzs_len : zs.length + 2 = G.order :=
        hne2_len G.verts x y G.nodup (Ne.symm hyx) (G.complete x) (G.complete y)
      have htot_B : mass G B = B x + B y + total zs B := by
        have := hne2_tot G.verts x y B G.nodup (Ne.symm hyx) (G.complete x) (G.complete y)
        dsimp only [zs]; unfold mass; omega
      have hzs_ne : zs ≠ [] := by intro h; rw [h] at hzs_len; simp at hzs_len; omega
      rcases kn_minus_m_topup_reach x y (Ne.symm hyx) zs hzs_nd hx_not hy_not hadj_y hadj_x B with ⟨E, hrE, _, hle_o, hge_o⟩
      let o := (zs.filter (fun z => decide (B z % 2 = 1))).length
      have ho_le : o ≤ zs.length := List.length_filter_le _ _
      have hodd := total_eq_two_mul_div_add_odd zs B
      refine ⟨E, hrE, ?_⟩
      by_cases hcmp : B y / 2 ≤ o
      · have h1 := hle_o hcmp; omega
      · have h1 := hge_o (by omega) hzs_ne; omega
    · let rest := G.verts.filter (fun z => decide (z ≠ x))
      have hrest_nd : rest.Nodup := G.nodup.filter _
      have hadj_x : ∀ z ∈ rest, G.adj z x := fun z hz => by
        have hzx : z ≠ x := of_decide_eq_true (List.mem_filter.mp hz).2
        apply Classical.byContradiction; intro hna
        exact hex_non ⟨z, hzx, fun h => hna (G.symm h)⟩
      rcases push_pairs_to_hub x rest hrest_nd hadj_x B with ⟨E, hrE, hEx, _⟩
      have htot_B : mass G B = B x + total rest B := by
        have := hne1_tot G.verts x B G.nodup (G.complete x); dsimp only [rest]; unfold mass; omega
      have hlen_r : rest.length + 1 = G.order := hne1_len G.verts x G.nodup (G.complete x)
      have hodd := total_eq_two_mul_div_add_odd rest B
      have hodd_le : (rest.filter (fun z => decide (B z % 2 = 1))).length ≤ rest.length := List.length_filter_le _ _
      exact ⟨E, hrE, by omega⟩
  have hpi : piK G hconn t = max (G.order + 2 * t - 2) (4 * t) :=
    Nat.le_antisymm (piK_le_of_upper G hconn t (fun x => hup_single t ht x)) (Nat.max_le.mpr ⟨hlow_n, hlow_4t⟩)
  -- Part 2: Prove `∀ m ≥ 1, ∀ D, mass G D = m → piDist G hconn D ≤ max (n + 2m - 2) (4m) - s(D) + 1` by induction on `m`!
  have hdist_stc : ∀ (m : Nat) (_hm : 1 ≤ m) (D : Board V), mass G D = m →
      piDist G hconn D ≤ max (G.order + 2 * m - 2) (4 * m) - supportSize G D + 1 := by
    intro m; induction m with
    | zero => intro h0; omega
    | succ r ih =>
      intro _ D hDm
      let M0 := max (G.order + 2 * (r + 1) - 2) (4 * (r + 1)) - supportSize G D + 1
      apply piDist_le_of_upper
      intro C hCm
      have hs_le : supportSize G D ≤ G.order := List.length_filter_le _ _
      have hs_ge1 : 1 ≤ supportSize G D := by
        have hex : ∃ v ∈ G.verts, 0 < D v := by
          apply Classical.byContradiction; intro hno
          have hz : mass G D = 0 := total_zero_of_all_zero fun v hv => by
            by_cases h : 0 < D v; · exact absurd ⟨v, hv, h⟩ hno
            · omega
          omega
        rcases hex with ⟨v, hv, hDv⟩
        have hm : v ∈ support G D := List.mem_filter.mpr ⟨hv, decide_eq_true hDv⟩
        cases hf : support G D with
        | nil => rw [hf] at hm; cases hm
        | cons _ _ => unfold supportSize; rw [hf]; simp
      by_cases hs1 : supportSize G D = 1
      · have hex_x : ∃ x : V, D = single x (r + 1) := by
          cases hf : support G D with
          | nil => unfold supportSize at hs1; rw [hf] at hs1; simp at hs1
          | cons x rest =>
            cases rest with
            | cons _ _ => unfold supportSize at hs1; rw [hf] at hs1; simp at hs1
            | nil =>
              refine ⟨x, funext fun w => ?_⟩
              by_cases hwx : w = x
              · subst hwx
                have hzero : ∀ y ∈ G.verts, y ≠ w → D y = 0 := fun y hy hyw => by
                  by_cases hp : 0 < D y
                  · have hm : y ∈ support G D := List.mem_filter.mpr ⟨hy, decide_eq_true hp⟩
                    rw [hf, List.mem_singleton] at hm; exact absurd hm hyw
                  · omega
                have htot : mass G D = D w := by
                  have hcon : total G.verts D = total G.verts (fun y => if y = w then D w else 0) :=
                    total_congr fun y hy => by
                      by_cases h : y = w; · subst h; simp
                      · simp [h, hzero y hy h]
                  unfold mass; rw [hcon, total_ite_eq G.nodup (G.complete w)]
                simp [single]; omega
              · simp only [single, hwx, ↓reduceIte]
                by_cases hp : 0 < D w
                · have hm : w ∈ support G D := List.mem_filter.mpr ⟨G.complete w, decide_eq_true hp⟩
                  rw [hf, List.mem_singleton] at hm; exact absurd hm hwx
                · omega
        rcases hex_x with ⟨x, rfl⟩
        rw [hs1] at hCm
        exact delivers_iff_coversDist_single.mp (hup_single (r + 1) (by omega) x C (by omega))
      · have hr_pos : 1 ≤ r := by
          have hle_m : supportSize G D ≤ mass G D := by
            have haux : ∀ l : List V, (l.filter (fun v => decide (0 < D v))).length ≤ total l D := by
              intro l; induction l with
              | nil => simp
              | cons a rest ihx =>
                simp only [List.filter_cons, total_cons]
                by_cases h : 0 < D a
                · have hc : decide (0 < D a) = true := decide_eq_true h
                  simp only [hc, ↓reduceIte, List.length_cons]; omega
                · have hc : decide (0 < D a) = false := decide_eq_false h
                  simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
            exact haux G.verts
          omega
        by_cases hhit : ∃ v : V, 1 ≤ D v ∧ 1 ≤ C v
        · rcases hhit with ⟨v, hDv, hCv⟩
          have hm' : mass G (decAt D v) = r := by have := mass_decAt G hDv; omega
          have hs' := supportSize_decAt_ge G D v
          have hIH := ih hr_pos (decAt D v) hm'
          have hCm' := mass_decAt G hCv
          exact coversDist_of_decAt G hCv hDv ((piDist_spec G hconn (decAt D v)).1 _ (by omega))
        · have hC_zero_S : ∀ v, 1 ≤ D v → C v = 0 := fun v hDv => by
            by_cases h : 1 ≤ C v; · exact absurd ⟨v, hDv, h⟩ hhit
            · omega
          let out := G.verts.filter (fun v => decide (D v = 0))
          have hout_nd : out.Nodup := G.nodup.filter _
          have hout_len : out.length + supportSize G D = G.order := by
            have hsp := filter_len_add_complement G.verts (fun v => decide (0 < D v))
            have heq : out = G.verts.filter (fun v => !decide (0 < D v)) := by
              apply List.filter_congr; intro v _; by_cases h : 0 < D v <;> simp [h] <;> omega
            rw [heq]; unfold Graph.order supportSize support; omega
          have hout_tot : total out C = mass G C := by
            have hsp := total_filter_split G.verts (fun v => decide (0 < D v)) C
            have h0 : total (G.verts.filter (fun v => decide (0 < D v))) C = 0 :=
              total_zero_of_all_zero fun v hv => hC_zero_S v (of_decide_eq_true (List.mem_filter.mp hv).2)
            have heq : out = G.verts.filter (fun v => !decide (0 < D v)) := by
              apply List.filter_congr; intro v _; by_cases h : 0 < D v <;> simp [h] <;> omega
            rw [heq]; unfold mass; omega
          have hout_pos : 1 ≤ out.length := by
            cases ho : out with
            | nil => rw [ho] at hout_tot; simp at hout_tot; omega
            | cons _ _ => simp
          -- Subcase A: `out.length = 1` (`s(D) = n - 1`), so `out = [u]` and `C u = mass G C ≥ M0`!
          by_cases hout1 : out.length = 1
          · cases ho : out with
            | nil => rw [ho] at hout1; simp at hout1
            | cons u rest =>
              cases rest with
              | cons _ _ => rw [ho] at hout1; simp at hout1
              | nil =>
                have hCu : C u = mass G C := by rw [← hout_tot, ho]; simp
                let Sadj := G.verts.filter (fun v => @decide (v ≠ u ∧ G.adj u v) (Classical.propDecidable _))
                have hSadj_nd : Sadj.Nodup := G.nodup.filter _
                have hSadj_adj : ∀ x ∈ Sadj, G.adj u x := fun x hx =>
                  (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hx).2).2
                have hu_out : u ∈ out := by rw [ho]; exact List.Mem.head _
                have hDu0 : D u = 0 := of_decide_eq_true (List.mem_filter.mp hu_out).2
                by_cases hnon : ∃ vstar : V, vstar ≠ u ∧ ¬ G.adj u vstar
                · rcases hnon with ⟨vstar, hvu, hnadj⟩
                  have hSadj_eq : Sadj = G.verts.filter (fun v => decide (v ≠ u ∧ v ≠ vstar)) := by
                    apply List.filter_congr; intro v _
                    by_cases h1 : v = u
                    · subst h1
                      rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => h.1 rfl),
                          decide_eq_false (fun h => h.1 rfl)]
                    · by_cases h2 : v = vstar
                      · subst h2
                        rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hnadj h.2),
                            decide_eq_false (fun h => h.2 rfl)]
                      · have hadj_uv : G.adj u v := Classical.byContradiction fun hna =>
                          h2 (hmatch u v vstar (Ne.symm h1) (Ne.symm hvu) hna hnadj)
                        rw [@decide_eq_true _ (Classical.propDecidable _) ⟨h1, hadj_uv⟩,
                            decide_eq_true ⟨h1, h2⟩]
                  have hSadj_len : Sadj.length + 2 = G.order := by
                    rw [hSadj_eq]; exact hne2_len G.verts u vstar G.nodup (Ne.symm hvu) (G.complete u) (G.complete vstar)
                  have htot_split : total Sadj D + D vstar = mass G D := by
                    rw [hSadj_eq]
                    have := hne2_tot G.verts u vstar D G.nodup (Ne.symm hvu) (G.complete u) (G.complete vstar)
                    unfold mass; omega
                  have hex_z : ∃ z ∈ Sadj, z ≠ vstar := by
                    cases hfl : Sadj with
                    | nil => rw [hfl] at hSadj_len; simp at hSadj_len; omega
                    | cons z _ =>
                      have hzS : z ∈ Sadj := by rw [hfl]; exact List.Mem.head _
                      have hzv : z ≠ vstar := by
                        rw [hSadj_eq] at hzS; exact (of_decide_eq_true (List.mem_filter.mp hzS).2).2
                      exact ⟨z, List.Mem.head _, hzv⟩
                  rcases hex_z with ⟨z, hzS, hzv⟩
                  have hadj_uz : G.adj u z := hSadj_adj z hzS
                  have hadj_zv : G.adj z vstar := Classical.byContradiction fun hna =>
                    (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hzS).2).1
                      (hmatch vstar z u (Ne.symm hzv) hvu (fun h => hna (G.symm h)) (fun h => hnadj (G.symm h)))
                  have hSadj_ge1 : ∀ w ∈ Sadj, 1 ≤ D w := fun w hw => by
                    have hwu : w ≠ u := (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hw).2).1
                    by_cases h0 : D w = 0
                    · have hm : w ∈ out := List.mem_filter.mpr ⟨G.complete w, decide_eq_true h0⟩
                      rw [ho, List.mem_singleton] at hm; exact absurd hm hwu
                    · omega
                  have hSadj_tot_ge : Sadj.length ≤ total Sadj D := by
                    have h1 : total Sadj (fun _ => 1) ≤ total Sadj D := total_le_total hSadj_ge1
                    rw [total_const, Nat.mul_one] at h1; exact h1
                  have hbudget : 4 * D vstar + 2 * total Sadj D ≤ C u := by omega
                  let C1 := afterBatch C u z (2 * D vstar)
                  let C2 := afterBatch C1 z vstar (D vstar)
                  have huz : u ≠ z := fun h => G.irrefl u (h ▸ hadj_uz)
                  have hr12 : Reach G C C2 :=
                    reach_trans (reach_afterBatch hadj_uz (2 * D vstar) (by omega))
                      (reach_afterBatch hadj_zv (D vstar) (by simp [afterBatch, Ne.symm huz]))
                  have hC2u : 2 * total Sadj D ≤ C2 u := by
                    simp [C2, C1, afterBatch, huz, Ne.symm hvu]; omega
                  rcases distribute_from_hub_aux u Sadj hSadj_nd hSadj_adj D C2 hC2u with ⟨E, hr3, hEu, hES, hEoth⟩
                  refine ⟨E, reach_trans hr12 hr3, fun w => ?_⟩
                  by_cases hwu : w = u
                  · subst hwu; rw [hDu0]; exact Nat.zero_le _
                  · by_cases hwv : w = vstar
                    · subst hwv
                      have hnot : w ∉ Sadj := fun h => hnadj (hSadj_adj w h)
                      rw [hEoth w hwu hnot]; simp [C2, C1, afterBatch, hwu, Ne.symm hzv]
                    · have hadj_uw : G.adj u w := Classical.byContradiction fun hna =>
                        hwv (hmatch u w vstar (Ne.symm hwu) (Ne.symm hvu) hna hnadj)
                      exact hES w (List.mem_filter.mpr ⟨G.complete w, @decide_eq_true _ (Classical.propDecidable _) ⟨hwu, hadj_uw⟩⟩)
                · have hSadj_eq : Sadj = G.verts.filter (fun v => decide (v ≠ u)) := by
                    apply List.filter_congr; intro v _
                    by_cases h1 : v = u
                    · subst h1
                      rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => h.1 rfl),
                          decide_eq_false (fun h => h rfl)]
                    · have hadj_uv : G.adj u v := Classical.byContradiction fun hna => hnon ⟨v, h1, hna⟩
                      rw [@decide_eq_true _ (Classical.propDecidable _) ⟨h1, hadj_uv⟩, decide_eq_true h1]
                  have htot_all : total Sadj D = mass G D := by
                    rw [hSadj_eq]
                    have := hne1_tot G.verts u D G.nodup (G.complete u)
                    unfold mass; omega
                  have hCu_ge : 2 * total Sadj D ≤ C u := by rw [htot_all, hDm]; omega
                  rcases distribute_from_hub_aux u Sadj hSadj_nd hSadj_adj D C hCu_ge with ⟨E, hrE, hEu, hES, _⟩
                  refine ⟨E, hrE, fun w => ?_⟩
                  by_cases hwu : w = u
                  · subst hwu; rw [hDu0]; exact Nat.zero_le _
                  · have hadj_uw : G.adj u w := Classical.byContradiction fun hna => hnon ⟨w, hwu, hna⟩
                    exact hES w (List.mem_filter.mpr ⟨G.complete w, @decide_eq_true _ (Classical.propDecidable _) ⟨hwu, hadj_uw⟩⟩)
          · -- Subcase B: `2 ≤ out.length` (`2 ≤ s(D) ≤ n - 2`)!
            have hodd := total_eq_two_mul_div_add_odd out C
            have hodd_le : (out.filter (fun v => decide (C v % 2 = 1))).length ≤ out.length := List.length_filter_le _ _
            have hP_ge : r + 1 ≤ total out (fun u => C u / 2) := by omega
            have hmatching_hall : ∀ (k : Nat) (D' C' : Board V),
                mass G D' = k →
                (∀ u ∈ out, D' u = 0) →
                (∀ v, 1 ≤ D' v → v ∉ out) →
                k ≤ total out (fun u => C' u / 2) →
                (∀ v : V, 1 ≤ D' v → D' v ≤ total (out.filter (fun u => @decide (G.adj u v) (Classical.propDecidable _))) (fun u => C' u / 2)) →
                ∃ E, Reach G C' E ∧ ∀ v : V, D' v ≤ E v := by
              intro k; induction k with
              | zero =>
                intro D' C' hD0 _ _ _ _
                refine ⟨C', .refl C', fun v => ?_⟩
                have := (total_eq_zero_iff.mp hD0) v (G.complete v); omega
              | succ q ihq =>
                intro D' C' hDq hDout hDnot hP hHall
                let avail (B : Board V) (v : V) : Nat :=
                  total (out.filter (fun u => @decide (G.adj u v) (Classical.propDecidable _))) (fun u => B u / 2)
                have havail_split : ∀ (B : Board V) (v : V),
                    avail B v + total (out.filter (fun u => !@decide (G.adj u v) (Classical.propDecidable _))) (fun u => B u / 2) =
                    total out (fun u => B u / 2) := fun B v =>
                  (total_filter_split out (fun u => @decide (G.adj u v) (Classical.propDecidable _)) (fun u => B u / 2)).symm
                have hex_v0 : ∃ v0 : V, 1 ≤ D' v0 ∧
                    (D' v0 = avail C' v0 ∨ ∀ w : V, 1 ≤ D' w → D' w < avail C' w) := by
                  by_cases ht : ∃ v : V, 1 ≤ D' v ∧ D' v = avail C' v
                  · rcases ht with ⟨v, hv, heq⟩; exact ⟨v, hv, Or.inl heq⟩
                  · have hex : ∃ v ∈ G.verts, 1 ≤ D' v := by
                      apply Classical.byContradiction; intro hno
                      have hz : mass G D' = 0 := total_zero_of_all_zero fun v hv => by
                        by_cases h : 1 ≤ D' v; · exact absurd ⟨v, hv, h⟩ hno
                        · omega
                      omega
                    rcases hex with ⟨v, _, hv⟩
                    refine ⟨v, hv, Or.inr fun w hw => ?_⟩
                    have hle := hHall w hw
                    by_cases heq : D' w = avail C' w
                    · exact absurd ⟨w, hw, heq⟩ ht
                    · dsimp only [avail] at heq ⊢; omega
                rcases hex_v0 with ⟨v0, hDv0, hv0_spec⟩
                have hav0_pos : 1 ≤ avail C' v0 := Nat.le_trans hDv0 (hHall v0 hDv0)
                have hex_u : ∃ u ∈ out, G.adj u v0 ∧ 2 ≤ C' u := by
                  apply Classical.byContradiction; intro hno
                  have hz : avail C' v0 = 0 := total_zero_of_all_zero fun u hu => by
                    have hm := List.mem_filter.mp hu
                    have hadj : G.adj u v0 := @of_decide_eq_true _ (Classical.propDecidable _) hm.2
                    by_cases h2 : 2 ≤ C' u
                    · exact absurd ⟨u, hm.1, hadj, h2⟩ hno
                    · omega
                  omega
                rcases hex_u with ⟨u0, hu0_out, hu0_adj, hCu0_2⟩
                have hu0v0 : u0 ≠ v0 := fun h => G.irrefl u0 (h ▸ hu0_adj)
                let C1 : Board V := fun w => if w = u0 then C' u0 - 2 else C' w
                have hstep_dec : ∀ w, afterStep C' u0 v0 w = addBoard C1 (single v0 1) w := fun w => by
                  unfold afterStep addBoard C1 single
                  by_cases h1 : w = u0; · subst h1; simp [hu0v0]
                  · by_cases h2 : w = v0; · subst h2; simp [h1]
                    · simp [h1, h2]
                have hP_drop : ∀ (l : List V), l.Nodup →
                    total l (fun u => C1 u / 2) + (if u0 ∈ l then 1 else 0) = total l (fun u => C' u / 2) := by
                  intro l hnd; induction l with
                  | nil => simp
                  | cons a rs ihr =>
                    rw [List.nodup_cons] at hnd; have ih' := ihr hnd.2
                    simp only [total_cons, List.mem_cons]
                    by_cases ha : a = u0
                    · subst ha; simp only [C1, ↓reduceIte, true_or, hnd.1] at ih' ⊢; omega
                    · simp only [C1, ha, ↓reduceIte, Ne.symm ha, false_or] at ih' ⊢; omega
                have hP1 : q ≤ total out (fun u => C1 u / 2) := by
                  have h1 := hP_drop out hout_nd; simp only [hu0_out, ↓reduceIte] at h1; omega
                have hHall1 : ∀ w : V, 1 ≤ decAt D' v0 w → decAt D' v0 w ≤ avail C1 w := by
                  intro w hDw
                  have h1 := hP_drop (out.filter (fun u => @decide (G.adj u w) (Classical.propDecidable _))) (hout_nd.filter _)
                  by_cases hwv : w = v0
                  · subst hwv
                    have hdec : decAt D' w w = D' w - 1 := by simp [decAt]
                    rw [hdec]
                    have := hHall w hDv0
                    have hite : (if u0 ∈ out.filter (fun u => @decide (G.adj u w) (Classical.propDecidable _)) then 1 else 0) ≤ 1 := by
                      split <;> omega
                    dsimp only [avail] at h1 this ⊢; omega
                  · have hdec : decAt D' v0 w = D' w := by simp [decAt, hwv]
                    rw [hdec] at hDw ⊢
                    by_cases hu0w : u0 ∈ out.filter (fun u => @decide (G.adj u w) (Classical.propDecidable _))
                    · have hlt_w : D' w < avail C' w := by
                        rcases hv0_spec with htight | hall_lt
                        · apply Classical.byContradiction; intro hnlt
                          have hweq : D' w = avail C' w := by
                            have := hHall w hDw; dsimp only [avail] at hnlt ⊢; omega
                          have hdisj : total (out.filter (fun u => !@decide (G.adj u v0) (Classical.propDecidable _))) (fun u => C' u / 2) +
                              total (out.filter (fun u => !@decide (G.adj u w) (Classical.propDecidable _))) (fun u => C' u / 2) + 1 ≤
                              total out (fun u => C' u / 2) := by
                            have hu0w_adj : G.adj u0 w := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hu0w).2
                            have haux : ∀ l : List V, l.Nodup → u0 ∈ l → (∀ x ∈ l, x ≠ v0 ∧ x ≠ w) →
                                total (l.filter (fun u => !@decide (G.adj u v0) (Classical.propDecidable _))) (fun u => C' u / 2) +
                                total (l.filter (fun u => !@decide (G.adj u w) (Classical.propDecidable _))) (fun u => C' u / 2) + 1 ≤
                                total l (fun u => C' u / 2) := by
                              intro l hnd hu hne_vw; induction l with
                              | nil => cases hu
                              | cons a rs ihr =>
                                rw [List.nodup_cons] at hnd; simp only [List.filter_cons, total_cons]
                                rcases List.mem_cons.mp hu with rfl | hur
                                · have hc1 : @decide (G.adj u0 v0) (Classical.propDecidable _) = true :=
                                    @decide_eq_true _ (Classical.propDecidable _) hu0_adj
                                  have hc2 : @decide (G.adj u0 w) (Classical.propDecidable _) = true :=
                                    @decide_eq_true _ (Classical.propDecidable _) hu0w_adj
                                  simp only [hc1, hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  have h2 : ∀ xs : List V, (∀ x ∈ xs, x ≠ v0 ∧ x ≠ w) →
                                      total (xs.filter (fun u => !@decide (G.adj u v0) (Classical.propDecidable _))) (fun u => C' u / 2) +
                                      total (xs.filter (fun u => !@decide (G.adj u w) (Classical.propDecidable _))) (fun u => C' u / 2) ≤
                                      total xs (fun u => C' u / 2) := by
                                    intro xs hdis; induction xs with
                                    | nil => simp
                                    | cons b bs ihx =>
                                      simp only [List.filter_cons, total_cons]
                                      have h1 := hdis b (List.Mem.head bs)
                                      have h2 := ihx (fun x hx => hdis x (List.Mem.tail b hx))
                                      by_cases hb1 : G.adj b v0 <;> by_cases hb2 : G.adj b w
                                      · have c1 := @decide_eq_true _ (Classical.propDecidable _) hb1
                                        have c2 := @decide_eq_true _ (Classical.propDecidable _) hb2
                                        simp only [c1, c2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
                                      · have c1 := @decide_eq_true _ (Classical.propDecidable _) hb1
                                        have c2 := @decide_eq_false _ (Classical.propDecidable _) hb2
                                        simp only [c1, c2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, total_cons]; omega
                                      · have c1 := @decide_eq_false _ (Classical.propDecidable _) hb1
                                        have c2 := @decide_eq_true _ (Classical.propDecidable _) hb2
                                        simp only [c1, c2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, total_cons]; omega
                                      · exact absurd (hmatch b v0 w h1.1 h1.2 hb1 hb2) (Ne.symm hwv)
                                  have h3 := h2 rs (fun x hx => hne_vw x (List.Mem.tail u0 hx))
                                  omega
                                · have h1 := hne_vw a (List.Mem.head rs)
                                  have ih' := ihr hnd.2 hur (fun x hx => hne_vw x (List.Mem.tail a hx))
                                  by_cases ha1 : G.adj a v0 <;> by_cases ha2 : G.adj a w
                                  · have c1 := @decide_eq_true _ (Classical.propDecidable _) ha1
                                    have c2 := @decide_eq_true _ (Classical.propDecidable _) ha2
                                    simp only [c1, c2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
                                  · have c1 := @decide_eq_true _ (Classical.propDecidable _) ha1
                                    have c2 := @decide_eq_false _ (Classical.propDecidable _) ha2
                                    simp only [c1, c2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, total_cons]; omega
                                  · have c1 := @decide_eq_false _ (Classical.propDecidable _) ha1
                                    have c2 := @decide_eq_true _ (Classical.propDecidable _) ha2
                                    simp only [c1, c2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, total_cons]; omega
                                  · exact absurd (hmatch a v0 w h1.1 h1.2 ha1 ha2) (Ne.symm hwv)
                            exact haux out hout_nd hu0_out (fun x hx => ⟨fun h => hDnot v0 hDv0 (h ▸ hx), fun h => hDnot w hDw (h ▸ hx)⟩)
                          have hsp1 := havail_split C' v0
                          have hsp2 := havail_split C' w
                          have hsum_vw : D' v0 + D' w ≤ mass G D' := by
                            have h1 : total G.verts (fun x => (if x = v0 then D' v0 else 0) + (if x = w then D' w else 0)) ≤ mass G D' :=
                              total_le_total fun x _ => by
                                by_cases hx1 : x = v0; · subst hx1; simp [Ne.symm hwv]
                                · by_cases hx2 : x = w; · subst hx2; simp [hx1]
                                  · simp [hx1, hx2]
                            rw [total_add, total_ite_eq G.nodup (G.complete v0), total_ite_eq G.nodup (G.complete w)] at h1
                            exact h1
                          omega
                        · exact hall_lt w hDw
                      simp only [hu0w, ↓reduceIte] at h1
                      dsimp only [avail] at h1 hlt_w ⊢; omega
                    · simp only [hu0w, ↓reduceIte, Nat.add_zero] at h1
                      have := hHall w hDw; dsimp only [avail] at h1 this ⊢; omega
                rcases ihq (decAt D' v0) C1 (by have := mass_decAt G hDv0; omega)
                    (fun u hu => by
                      have := hDout u hu
                      by_cases h : u = v0; · subst h; simp [decAt]; omega
                      · simp [decAt, h, this])
                    (fun v hv => hDnot v (by
                      by_cases h : v = v0; · subst h; omega
                      · simp [decAt, h] at hv; exact hv))
                    hP1 hHall1 with ⟨E1, hrE1, hE1⟩
                have hadd : Reach G (afterStep C' u0 v0) (addBoard E1 (single v0 1)) := by
                  have hbe : afterStep C' u0 v0 = addBoard C1 (single v0 1) := funext hstep_dec
                  rw [hbe]; exact reach_add G hrE1 (.refl _)
                refine ⟨addBoard E1 (single v0 1), reach_head (step_afterStep hu0_adj hCu0_2) hadd, fun v => ?_⟩
                unfold addBoard single
                by_cases hvv0 : v = v0
                · subst hvv0; have := hE1 v; simp [decAt] at this ⊢; omega
                · have := hE1 v; simp [decAt, hvv0] at this ⊢; exact this
            by_cases hob : ∃ vstar : V, 1 ≤ D vstar ∧
                total (out.filter (fun u => @decide (G.adj u vstar) (Classical.propDecidable _))) (fun u => C u / 2) < D vstar
            · rcases hob with ⟨vstar, hDvstar, hlt_vstar⟩
              have hex_u : ∃ ustar ∈ out, ¬ G.adj ustar vstar := by
                apply Classical.byContradiction; intro hno
                have hfeq : out.filter (fun u => @decide (G.adj u vstar) (Classical.propDecidable _)) = out :=
                  List.filter_eq_self.mpr fun u hu => @decide_eq_true _ (Classical.propDecidable _) (Classical.byContradiction fun hna => hno ⟨u, hu, hna⟩)
                rw [hfeq] at hlt_vstar
                have hle : D vstar ≤ mass G D := le_total_of_mem (G.complete vstar)
                omega
              rcases hex_u with ⟨ustar, hu_out, hnadj⟩
              have hne_uv : ustar ≠ vstar := fun h => by
                have h0 : D ustar = 0 := of_decide_eq_true (List.mem_filter.mp hu_out).2
                subst h; omega
              let Sother := G.verts.filter (fun v => decide (0 < D v ∧ v ≠ vstar))
              have hSo_nd : Sother.Nodup := G.nodup.filter _
              have hSo_adj : ∀ v ∈ Sother, G.adj ustar v := fun v hv => by
                have h := of_decide_eq_true (List.mem_filter.mp hv).2
                have hvu : v ≠ ustar := fun heq => by
                  have h0 : D ustar = 0 := of_decide_eq_true (List.mem_filter.mp hu_out).2
                  subst heq; omega
                exact Classical.byContradiction fun hna => h.2 (hmatch ustar v vstar (Ne.symm hvu) hne_uv hna hnadj)
              have hSo_eq_filt : Sother = (support G D).filter (fun v => decide (v ≠ vstar)) := by
                unfold support; rw [List.filter_filter]; apply List.filter_congr; intro v _
                by_cases h1 : 0 < D v <;> by_cases h2 : v = vstar <;> simp [h1, h2]
              have htot_So : total Sother D + D vstar = mass G D := by
                have h1 := hne1_tot (support G D) vstar D (G.nodup.filter _)
                  (List.mem_filter.mpr ⟨G.complete vstar, decide_eq_true (by omega)⟩)
                have hsp := total_filter_split G.verts (fun v => decide (0 < D v)) D
                have h0 : total (G.verts.filter (fun v => !decide (0 < D v))) D = 0 :=
                  total_zero_of_all_zero fun v hv => by
                    have := (List.mem_filter.mp hv).2; simp at this; omega
                rw [hSo_eq_filt]; unfold support at h1 ⊢; unfold mass; omega
              let zs := out.filter (fun z => decide (z ≠ ustar))
              have hzs_nd : zs.Nodup := hout_nd.filter _
              have hzs_len : zs.length + 1 = out.length := hne1_len out ustar hout_nd hu_out
              have hzs_ne : zs ≠ [] := by intro h; rw [h] at hzs_len; simp at hzs_len; omega
              have hzs_adj_v : ∀ z ∈ zs, G.adj z vstar := fun z hz => by
                have hm := List.mem_filter.mp hz
                have hzu : z ≠ ustar := of_decide_eq_true hm.2
                have hzv : z ≠ vstar := fun h => by
                  have h0 : D z = 0 := of_decide_eq_true (List.mem_filter.mp hm.1).2
                  subst h; omega
                exact Classical.byContradiction fun hna =>
                  hzu (hmatch vstar z ustar (Ne.symm hzv) (Ne.symm hne_uv) (fun h => hna (G.symm h)) (fun h => hnadj (G.symm h)))
              have hzs_adj_u : ∀ z ∈ zs, G.adj ustar z := fun z hz => by
                have hm := List.mem_filter.mp hz
                have hzu : z ≠ ustar := of_decide_eq_true hm.2
                have hzv : z ≠ vstar := fun h => by
                  have h0 : D z = 0 := of_decide_eq_true (List.mem_filter.mp hm.1).2
                  subst h; omega
                exact Classical.byContradiction fun hna => hzv (hmatch ustar z vstar (Ne.symm hzu) hne_uv hna hnadj)
              have hzs_eq_filt : zs = out.filter (fun u => @decide (G.adj u vstar) (Classical.propDecidable _)) := by
                apply List.filter_congr; intro z hz
                by_cases hzu : z = ustar
                · subst hzu
                  rw [decide_eq_false (fun h => h rfl), @decide_eq_false _ (Classical.propDecidable _) hnadj]
                · have hadj : G.adj z vstar := hzs_adj_v z (List.mem_filter.mpr ⟨hz, decide_eq_true hzu⟩)
                  rw [decide_eq_true hzu, @decide_eq_true _ (Classical.propDecidable _) hadj]
              have htot_out_split : total out (fun u => C u / 2) = C ustar / 2 + total zs (fun z => C z / 2) := by
                have := hne1_tot out ustar (fun u => C u / 2) hout_nd hu_out; dsimp only [zs]; omega
              have htot_C_split : total out C = C ustar + total zs C := by
                have := hne1_tot out ustar C hout_nd hu_out; dsimp only [zs]; omega
              have hDustar0 : D ustar = 0 := of_decide_eq_true (List.mem_filter.mp hu_out).2
              have hCu_ge_So : 2 * total Sother D ≤ C ustar := by
                rw [← hzs_eq_filt] at hlt_vstar; omega
              rcases distribute_from_hub_aux ustar Sother hSo_nd hSo_adj D C hCu_ge_So with ⟨C1, hr1, hC1u, hC1_So, hC1_oth⟩
              have hv_not_zs : vstar ∉ zs := fun hm => by
                have h0 : D vstar = 0 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hm).1).2
                omega
              have hu_not_zs : ustar ∉ zs := fun hm => (of_decide_eq_true (List.mem_filter.mp hm).2) rfl
              have hC1_zs : ∀ z ∈ zs, C1 z = C z := fun z hz => by
                have hzu : z ≠ ustar := of_decide_eq_true (List.mem_filter.mp hz).2
                have hzS : z ∉ Sother := fun h => by
                  have hp : 0 < D z := (of_decide_eq_true (List.mem_filter.mp h).2).1
                  have h0 : D z = 0 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hz).1).2
                  omega
                exact hC1_oth z hzu hzS
              have hC1_vstar : C1 vstar = C vstar := hC1_oth vstar (Ne.symm hne_uv)
                (fun h => (of_decide_eq_true (List.mem_filter.mp h).2).2 rfl)
              rcases kn_minus_m_topup_reach vstar ustar (Ne.symm hne_uv) zs hzs_nd hv_not_zs hu_not_zs
                  hzs_adj_u hzs_adj_v C1 with ⟨E, hr2, hE_oth, hE_le, hE_ge⟩
              have htot_C1z : total zs C1 = total zs C := total_congr hC1_zs
              have htot_C1z2 : total zs (fun z => C1 z / 2) = total zs (fun z => C z / 2) :=
                total_congr fun z hz => by rw [hC1_zs z hz]
              have hodd_z := total_eq_two_mul_div_add_odd zs C1
              have hSo_len : Sother.length + 1 = supportSize G D := by
                rw [hSo_eq_filt]
                exact hne1_len (support G D) vstar (G.nodup.filter _)
                  (List.mem_filter.mpr ⟨G.complete vstar, decide_eq_true (by omega)⟩)
              have hSo_ge : Sother.length ≤ total Sother D := by
                have h1 : total Sother (fun _ => 1) ≤ total Sother D :=
                  total_le_total fun v hv => (of_decide_eq_true (List.mem_filter.mp hv).2).1
                rw [total_const, Nat.mul_one] at h1; exact h1
              have hE_vstar : D vstar ≤ E vstar := by
                let o' := (zs.filter (fun z => decide (C1 z % 2 = 1))).length
                by_cases hcmp : C1 ustar / 2 ≤ o'
                · have h1 := hE_le hcmp; omega
                · have h1 := hE_ge (by omega) hzs_ne; omega
              refine ⟨E, reach_trans hr1 hr2, fun w => ?_⟩
              by_cases hwv : w = vstar
              · subst hwv; exact hE_vstar
              · by_cases hDw : 0 < D w
                · have hwSo : w ∈ Sother := List.mem_filter.mpr ⟨G.complete w, decide_eq_true ⟨hDw, hwv⟩⟩
                  have hwu : w ≠ ustar := fun h => by subst h; omega
                  have hwzs : w ∉ zs := fun h => by
                    have h0 : D w = 0 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2
                    omega
                  rw [hE_oth w hwv hwu hwzs]
                  exact hC1_So w hwSo
                · omega
            · rcases hmatching_hall (r + 1) D C hDm
                (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2)
                (fun v hv hm => by have := of_decide_eq_true (List.mem_filter.mp hm).2; omega)
                hP_ge
                (fun v hv => Classical.byContradiction fun hlt => hob ⟨v, hv, by omega⟩) with ⟨E, hrE, hE⟩
              exact ⟨E, hrE, hE⟩
  exact ⟨hpi, fun D hDt => by rw [hpi]; exact hdist_stc t ht D hDt⟩

end GraphPebbling.PaperF
