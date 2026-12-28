import KneserProducts

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.KneserClassZero Prepub.KneserProd Prepub.Demand Prepub.GateRow
open scoped Classical

namespace Prepub.WeightBarrier

set_option maxHeartbeats 2500000

/-!
# Universal Weight-Function & Gate-Cover Certificate Obstructions

This module proves **universal, graph-level necessary conditions** for BOTH:
- Hurlbert's Weight-Function Method (`WeakCert G r p`: any list of `WeakStrategy G r`
  covering `V \ {r}` with scale `u > 0` and total weight `≤ u * (p - 1)`), and
- Strong-product Gate-Cover Certificates (`GateRow.Certificate G r p`).

## Main Universal Theorems (Zero Enumeration, Zero Casework)
1. **Soundness (`piRooted_le_of_weakCert`)**:
   `WeakCert G r p → piRooted G hG r 1 ≤ p`.
2. **Gate-Distance Decay (`weakStrategy_gate_decay`) & Pointwise Barrier (`weakCert_gate_distance_sum`)**:
   For ANY connected graph `G`, root `r`, `WeakCert G r p` (`L, u`), distance cap `D`, and `v ≠ r`:
   `2 ^ D * u ≤ total (N_G(r)) (fun g => 2 ^ (D - d hG v g) * S_L g)`.
3. **Universal Eccentricity-Degree Price Lower Bound (`weakCert_ecc_price_lower`)**:
   For ANY connected graph `G`, root `r`, and vertex `v` with `1 ≤ d hG v r`:
   `WeakCert G r p → G.order + 2 ^ (d hG v r - 1) ≤ p + deg(r)`.
   In particular, whenever `deg(r) < 2 ^ (d hG v r - 1)` (e.g. ALL hypercubes `Q_d` with `d ≥ 3`!),
   `¬ WeakCert G r G.order` (NO Hurlbert weight-function certificate can prove Class 0!).
4. **Universal `GateRow.Certificate` Eccentricity-Degree Lower Bound (`gateCert_ecc_price_lower`)**:
   For ANY connected graph `G`, root `r`, and vertex `v` with `2 ≤ d hG v r`:
   `GateRow.Certificate G r p → G.order + 2 ^ (d hG v r - 2) ≤ p + (deg(r) + 1)`.
   In particular, whenever `deg(r) + 1 < 2 ^ (d hG v r - 2)` (generalizing the 5-cube `Q_5`
   obstruction in `GateCoverPrice.lean` to ALL `Q_d` with `d ≥ 5` and EVERY Class-0 graph
   with `deg(r) + 1 < 2 ^ (ecc(r) - 2)`!), `¬ GateRow.Certificate G r G.order`!
5. **Universal Kneser Walk-Overlap Distance Lower Bound (`kneser_walk_overlap_bounds`, `kneser_dist_lower`)**:
   Along EVERY edge `y ~ z` of `K(2k + s, k)`, `k - s ≤ |v ∩ y| + |v ∩ z| ≤ k`, forcing
   - `d(v, r) ≥ k` on ALL Odd graphs `K(2k + 1, k)` (`a = k / 2`),
   - `d(v, r) ≥ 2 * ((k / 2) / s)` on ALL connected Kneser graphs `K(2k + s, k)`.
6. **Universal Odd-Graph & Sparse-Kneser Impossibility**:
   - `odd_graph_weakCert_price_lower`: For EVERY Odd graph `K(2k + 1, k)` (`1 ≤ k`),
     `WeakCert G r p → G.order + 2 ^ (k - 1) ≤ p + (k + 1)`.
   - `odd_graph_no_class_zero_weakCert`: For EVERY Odd graph `K(2k + 1, k)` with `4 ≤ k`,
     `¬ WeakCert G r G.order` (exponential price gap `p - |G| ≥ 2^(k-1) - k - 1`, explaining
     e.g. why `K(9,4)` weight certificates fail at 126!).
   - `odd_graph_k3_no_const_weakCert`: Even at `k = 3` (`K(7, 3)`), NO constant-sum `WeakStrategy`
     certificate exists (`8 ≤ 6` contradiction via exact `b ∈ {1, 2}` overlap counts!).
   - `odd_graph_gateCert_price_lower` & `odd_graph_no_class_zero_gateCert`: For EVERY Odd graph
     with `5 ≤ k`, `GateRow.Certificate G r p → G.order + 2 ^ (k - 2) ≤ p + (k + 2)` and
     `¬ GateRow.Certificate G r G.order`!
   - `kneser_sparse_weakCert_price_lower` & `kneser_sparse_no_class_zero_weakCert`:
     For EVERY `K(2k + s, k)` (`1 ≤ s`, `2 * s ≤ k`),
     `WeakCert G r p → G.order + 2 ^ (2 * ((k / 2) / s) - 1) ≤ p + choose (k + s) s`,
     so `¬ WeakCert G r G.order` whenever `choose (k + s) s < 2 ^ (2 * ((k / 2) / s) - 1)`
     (asymptotically `k ≳ 2 s^2 log_2 s`, matching `KneserClassZero.lean`'s positive `k ~ 1.44 s^2`
     threshold up to a `log s` factor!).
-/

section Helpers

variable {V : Type} [DecidableEq V]

private theorem total_transpose' {α β : Type} (L : List α) (M : List β) (f : α → β → Nat) :
    total L (fun a => total M (fun b => f a b)) =
    total M (fun b => total L (fun a => f a b)) := by
  induction L with
  | nil =>
    simp only [total_nil]
    exact (total_zero_of_all_zero (fun _ _ => rfl)).symm
  | cons a rest ih =>
    simp only [total_cons, ih]
    rw [← total_add]

private theorem total_filter_decide' {α : Type} (L : List α) (p : α → Prop) [DecidablePred p]
    (f : α → Nat) :
    total (L.filter (fun x => decide (p x))) f = total L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => simp [total_nil]
  | cons x rest ih =>
    by_cases hp : p x
    · simp [hp, total_cons, ih]
    · simp [hp, total_cons, ih]

private theorem filter_len_eq_total' {α : Type} (L : List α) (p : α → Prop) [DecidablePred p] :
    (L.filter (fun x => decide (p x))).length = total L (fun x => if p x then 1 else 0) := by
  induction L with
  | nil => simp [total_nil]
  | cons x rest ih =>
    by_cases hp : p x
    · simp [hp, total_cons, ih]; omega
    · simp [hp, total_cons, ih]

/-- Degree of vertex `r` in `G` (count of neighbors `g` with `G.adj g r`). -/
noncomputable def deg (G : Graph V) (r : V) : Nat :=
  (G.verts.filter (fun g => decide (G.adj g r))).length

omit [DecidableEq V] in
private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add]
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  calc 2 ^ a = 2 ^ a * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ a * 2 ^ d := Nat.mul_le_mul_left _ h1

omit [DecidableEq V] in
private theorem dist_triangle {G : Graph V} (hG : Connected G) (x y z : V) :
    d hG x z ≤ d hG x y + d hG y z :=
  (metric hG x z).2 _ (walkLen_trans (metric hG x y).1 (metric hG y z).1)

omit [DecidableEq V] in
private theorem dist_adj_le_one {G : Graph V} (hG : Connected G) {x y : V} (e : G.adj x y) :
    d hG x y ≤ 1 :=
  (metric hG x y).2 1 (.step e (.refl y))

omit [DecidableEq V] in
private theorem dist_near_le_one {G : Graph V} (hG : Connected G) {x y : V} (hn : Near G x y) :
    d hG x y ≤ 1 := by
  rcases hn with rfl | e
  · exact Nat.le_trans ((metric hG x x).2 0 (.refl x)) (by decide)
  · exact dist_adj_le_one hG e

private theorem total_mul_right {α : Type} (L : List α) (f : α → Nat) (c : Nat) :
    total L (fun x => f x * c) = total L f * c := by
  have heq : total L (fun x => f x * c) = total L (fun x => c * f x) :=
    total_congr (fun x _ => Nat.mul_comm (f x) c)
  rw [heq, total_scale_left, Nat.mul_comm]

private theorem total_if_eq (G : Graph V) (r : V) (c : Nat) :
    total G.verts (fun x => if x = r then c else 0) = c := by
  have h1 : total G.verts (fun x => if x = r then c else 0) = mass G (single r c) := by
    unfold mass single
    apply total_congr; intro x _
    by_cases h : x = r <;> simp [h]
  rw [h1, mass_single]

private theorem deg_add_one_le_order (G : Graph V) (r : V) : deg G r + 1 ≤ G.order := by
  unfold deg Graph.order
  rw [filter_len_eq_total']
  have hsplit : total G.verts (fun g => if G.adj g r then 1 else 0) +
      total G.verts (fun g => if g = r then 1 else 0) ≤ total G.verts (fun _ => 1) := by
    rw [← total_add]
    apply total_le_total; intro x _
    by_cases hxr : x = r
    · subst hxr
      have hna : ¬ G.adj x x := G.irrefl x
      simp [hna]
    · by_cases ha : G.adj x r <;> simp [hxr, ha]
  have hr1 : total G.verts (fun g => if g = r then 1 else 0) = 1 := total_if_eq G r 1
  rw [hr1, total_const, Nat.mul_one] at hsplit
  exact hsplit

end Helpers

/-! ### Part 1: Universal Hurlbert `WeakStrategy` Certificate & Gate-Distance Barrier -/

section WeakCertBarrier

variable {V : Type} [DecidableEq V]

/-- A Hurlbert Weight-Function certificate `WeakCert G r p`: a list `L` of valid `WeakStrategy G r`
    and a positive integer scale `u` covering every non-root vertex with total weight `≤ u * (p - 1)`. -/
def WeakCert (G : Graph V) (r : V) (p : Nat) : Prop :=
  ∃ (L : List (Board V)) (u : Nat),
    0 < u ∧
    (∀ w ∈ L, WeakStrategy G r w) ∧
    (∀ v, v ≠ r → u ≤ total L (fun w => w v)) ∧
    mass G (fun v => total L (fun w => w v)) ≤ u * (p - 1)

/-- **Soundness of `WeakCert`:** Every `WeakCert G r p` (`1 ≤ p`) certifies `piRooted G hG r 1 ≤ p`. -/
theorem piRooted_le_of_weakCert {G : Graph V} (hG : Connected G) {r : V} {p : Nat}
    (hp : 1 ≤ p) (hc : WeakCert G r p) : piRooted G hG r 1 ≤ p := by
  obtain ⟨L, u, hupos, hvalid, hcover, hbudget⟩ := hc
  apply piRooted_le_of_upper; intro C hC
  apply Classical.byContradiction; intro hfail
  have hCr : C r = 0 := by
    apply Classical.byContradiction; intro hne
    exact hfail ⟨C, .refl C, by omega⟩
  have h1 : u * mass G C ≤
      total L (fun w => mass G (fun v => w v * C v)) := by
    unfold mass
    rw [← total_scale_left, total_transpose']
    apply total_le_total; intro v _
    by_cases hvr : v = r
    · subst hvr; simp [hCr]
    · have hcov := hcover v hvr
      have hmul : total L (fun w => w v * C v) = total L (fun w => w v) * C v :=
        total_mul_right L (fun w => w v) (C v)
      rw [hmul]
      exact Nat.mul_le_mul_right (C v) hcov
  have h2 : total L (fun w => mass G (fun v => w v * C v)) ≤
      total L (fun w => mass G w) := by
    apply total_le_total; intro w hw
    exact weakStrategy_bound (hvalid w hw) hfail
  have h3 : total L (fun w => mass G w) = mass G (fun v => total L (fun w => w v)) := by
    unfold mass; exact total_transpose' L G.verts (fun w v => w v)
  have h4 : u * mass G C ≤ u * (p - 1) :=
    Nat.le_trans h1 (Nat.le_trans h2 (h3 ▸ hbudget))
  have hle : mass G C ≤ p - 1 := Nat.le_of_mul_le_mul_left h4 hupos
  omega

/-- Any constant-sum `WeakStrategy` certificate immediately builds `WeakCert G r G.order`. -/
theorem weakCert_of_constant_sum {G : Graph V} {r : V} {L : List (Board V)} {M : Nat}
    (hM : 0 < M) (hvalid : ∀ w ∈ L, WeakStrategy G r w)
    (hconst : ∀ x, x ≠ r → total L (fun w => w x) = M) :
    WeakCert G r G.order := by
  refine ⟨L, M, hM, hvalid, fun v hv => by rw [hconst v hv]; exact Nat.le_refl _, ?_⟩
  have hroot : total L (fun w => w r) = 0 :=
    total_zero_of_all_zero (fun w hw => (hvalid w hw).root)
  have hmass : mass G (fun v => total L (fun w => w v)) + M = M * G.order := by
    have h1 : total G.verts (fun v => total L (fun w => w v)) +
        total G.verts (fun v => if v = r then M else 0) =
        total G.verts (fun _ => M) := by
      rw [← total_add]
      apply total_congr; intro x _
      by_cases hxr : x = r
      · subst hxr; simp [hroot]
      · simp [hxr, hconst x hxr]
    have hrM : total G.verts (fun v => if v = r then M else 0) = M := total_if_eq G r M
    rw [hrM, total_const, Nat.mul_comm G.verts.length M] at h1
    exact h1
  have hord : 1 ≤ G.order := by
    have hm := G.complete r; unfold Graph.order
    cases hvs : G.verts with
    | nil => rw [hvs] at hm; simp at hm
    | cons _ _ => simp
  have hsub : M * (G.order - 1) + M = M * G.order := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hord]
  omega

omit [DecidableEq V] in
/-- **Master Gate-Distance Decay Lemma:**
    In ANY `WeakStrategy G r w`, every positive vertex `x` has a walk of length `m` to some
    gate `g` (`G.adj g r`) with `2 ^ m * w x ≤ w g`. -/
theorem weakStrategy_gate_decay {G : Graph V} {r : V} {w : Board V}
    (hw : WeakStrategy G r w) (x : V) :
    w x = 0 ∨ ∃ g : V, ∃ m : Nat, G.adj g r ∧ WalkLen G x g m ∧ 2 ^ m * w x ≤ w g := by
  let B := mass G w
  have hrec : ∀ n : Nat, ∀ z : V, B - w z ≤ n →
      w z = 0 ∨ ∃ g : V, ∃ m : Nat, G.adj g r ∧ WalkLen G z g m ∧ 2 ^ m * w z ≤ w g := by
    intro n
    induction n with
    | zero =>
      intro z hle
      by_cases hz : w z = 0
      · exact .inl hz
      · obtain ⟨y, hadj, hy⟩ := hw.parent z (by omega)
        rcases hy with rfl | h2
        · exact .inr ⟨z, 0, hadj, .refl z, by simp⟩
        · have hzB : w z ≤ B := le_total_of_mem (G.complete z)
          have hyB : w y ≤ B := le_total_of_mem (G.complete y)
          omega
    | succ n ih =>
      intro z hle
      by_cases hz : w z = 0
      · exact .inl hz
      · obtain ⟨y, hadj, hy⟩ := hw.parent z (by omega)
        rcases hy with rfl | h2
        · exact .inr ⟨z, 0, hadj, .refl z, by simp⟩
        · have hzB : w z ≤ B := le_total_of_mem (G.complete z)
          have hyB : w y ≤ B := le_total_of_mem (G.complete y)
          have hsub : B - w y ≤ n := by omega
          rcases ih y hsub with hy0 | ⟨g, m, hgr, hwalk, hpow⟩
          · omega
          · refine .inr ⟨g, m + 1, hgr, .step hadj hwalk, ?_⟩
            calc 2 ^ (m + 1) * w z = 2 ^ m * (2 * w z) := by
                  rw [Nat.pow_succ, Nat.mul_assoc]
              _ ≤ 2 ^ m * w y := Nat.mul_le_mul_left _ h2
              _ ≤ w g := hpow
  exact hrec (B - w x) x (Nat.le_refl _)

omit [DecidableEq V] in
/-- **Universal Pointwise Gate-Distance Barrier for `WeakStrategy` Lists:**
    For ANY connected `G`, root `r`, valid list `L` of `WeakStrategy G r`, scale `u` covering `v ≠ r`,
    and distance cap `D` with `∀ g, G.adj g r → d hG v g ≤ D`:
    `2 ^ D * u ≤ total (N_G(r)) (fun g => 2 ^ (D - d hG v g) * S_L g)`. -/
theorem weakCert_gate_distance_sum {G : Graph V} (hG : Connected G) {r : V}
    {L : List (Board V)} {u : Nat} (hvalid : ∀ w ∈ L, WeakStrategy G r w)
    (D : Nat) {v : V} (hcov : u ≤ total L (fun w => w v))
    (hD : ∀ g, G.adj g r → d hG v g ≤ D) :
    2 ^ D * u ≤
      total (G.verts.filter (fun g => decide (G.adj g r)))
        (fun g => 2 ^ (D - d hG v g) * total L (fun w => w g)) := by
  have h1 : 2 ^ D * u ≤ total L (fun w => 2 ^ D * w v) := by
    rw [total_scale_left]
    exact Nat.mul_le_mul_left (2 ^ D) hcov
  have h2 : total L (fun w => 2 ^ D * w v) ≤
      total L (fun w => total (G.verts.filter (fun g => decide (G.adj g r)))
        (fun g => 2 ^ (D - d hG v g) * w g)) := by
    apply total_le_total; intro w hw
    rcases weakStrategy_gate_decay (hvalid w hw) v with hv0 | ⟨g, m, hgr, hwalk, hpow⟩
    · simp [hv0]
    · have hdm : d hG v g ≤ m := (metric hG v g).2 m hwalk
      have hdD : d hG v g ≤ D := hD g hgr
      have hgmem : g ∈ G.verts.filter (fun g => decide (G.adj g r)) :=
        List.mem_filter.mpr ⟨G.complete g, decide_eq_true hgr⟩
      have hterm : 2 ^ D * w v ≤ 2 ^ (D - d hG v g) * w g := by
        calc 2 ^ D * w v = 2 ^ ((D - d hG v g) + d hG v g) * w v := by
              rw [Nat.sub_add_cancel hdD]
          _ = 2 ^ (D - d hG v g) * (2 ^ d hG v g * w v) := by
              rw [Nat.pow_add, Nat.mul_assoc]
          _ ≤ 2 ^ (D - d hG v g) * (2 ^ m * w v) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pow2_mono hdm))
          _ ≤ 2 ^ (D - d hG v g) * w g := Nat.mul_le_mul_left _ hpow
      exact Nat.le_trans hterm
        (le_total_of_mem (f := fun g => 2 ^ (D - d hG v g) * w g) hgmem)
  have h3 : total L (fun w => total (G.verts.filter (fun g => decide (G.adj g r)))
        (fun g => 2 ^ (D - d hG v g) * w g)) =
      total (G.verts.filter (fun g => decide (G.adj g r)))
        (fun g => 2 ^ (D - d hG v g) * total L (fun w => w g)) := by
    rw [total_transpose']
    apply total_congr; intro g _
    rw [total_scale_left]
  exact Nat.le_trans h1 (h3 ▸ h2)

/-- **Universal Eccentricity-Degree Price Lower Bound for Hurlbert's Weight Function Method:**
    For ANY connected graph `G`, root `r`, and vertex `v` with `1 ≤ d hG v r`:
    Every `WeakCert G r p` must satisfy `G.order + 2 ^ (d hG v r - 1) ≤ p + deg G r`! -/
theorem weakCert_ecc_price_lower {G : Graph V} (hG : Connected G) {r v : V} {p : Nat}
    (hd : 1 ≤ d hG v r) (hc : WeakCert G r p) :
    G.order + 2 ^ (d hG v r - 1) ≤ p + deg G r := by
  obtain ⟨L, u, hupos, hvalid, hcover, hbudget⟩ := hc
  have hvr : v ≠ r := by
    intro eq; subst eq
    have h0 : d hG v v = 0 := Nat.le_zero.mp ((metric hG v v).2 0 (.refl v))
    omega
  let S : Board V := fun x => total L (fun w => w x)
  -- Step 1: `2 ^ (d(v, r) - 1) * u ≤ ∑_{g ∈ N(r)} S(g)`
  have hgates : 2 ^ (d hG v r - 1) * u ≤
      total (G.verts.filter (fun g => decide (G.adj g r))) S := by
    have h1 : 2 ^ (d hG v r - 1) * u ≤ total L (fun w => 2 ^ (d hG v r - 1) * w v) := by
      rw [total_scale_left]
      exact Nat.mul_le_mul_left _ (hcover v hvr)
    have h2 : total L (fun w => 2 ^ (d hG v r - 1) * w v) ≤
        total L (fun w => total (G.verts.filter (fun g => decide (G.adj g r))) w) := by
      apply total_le_total; intro w hw
      rcases weakStrategy_gate_decay (hvalid w hw) v with hv0 | ⟨g, m, hgr, hwalk, hpow⟩
      · simp [hv0]
      · have hdm : d hG v r - 1 ≤ m := by
          have htri := dist_triangle hG v g r
          have hdg1 := dist_adj_le_one hG hgr
          have hdvg := (metric hG v g).2 m hwalk
          omega
        have hgmem : g ∈ G.verts.filter (fun g => decide (G.adj g r)) :=
          List.mem_filter.mpr ⟨G.complete g, decide_eq_true hgr⟩
        exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (pow2_mono hdm)) hpow)
          (le_total_of_mem (f := w) hgmem)
    have h3 : total L (fun w => total (G.verts.filter (fun g => decide (G.adj g r))) w) =
        total (G.verts.filter (fun g => decide (G.adj g r))) S :=
      total_transpose' _ _ _
    exact Nat.le_trans h1 (h3 ▸ h2)
  -- Step 2: `∑_{x ∉ N[r]} S(x) ≥ (|G| - 1 - deg r) * u`
  have hout : (G.order - 1 - deg G r) * u ≤
      total (G.verts.filter (fun x => decide (x ≠ r ∧ ¬ G.adj x r))) S := by
    have hlen : (G.verts.filter (fun x => decide (x ≠ r ∧ ¬ G.adj x r))).length =
        G.order - 1 - deg G r := by
      have hdeg := deg_add_one_le_order G r
      have hsum : (G.verts.filter (fun x => decide (x ≠ r ∧ ¬ G.adj x r))).length +
          deg G r + 1 = G.order := by
        unfold deg Graph.order
        rw [filter_len_eq_total', filter_len_eq_total']
        have hr1 : total G.verts (fun x => if x = r then 1 else 0) = 1 := total_if_eq G r 1
        have htot : total G.verts (fun x => if x ≠ r ∧ ¬ G.adj x r then 1 else 0) +
            total G.verts (fun g => if G.adj g r then 1 else 0) +
            total G.verts (fun x => if x = r then 1 else 0) = total G.verts (fun _ => 1) := by
          rw [← total_add, ← total_add]
          apply total_congr; intro x _
          by_cases hxr : x = r
          · subst hxr; simp [G.irrefl x]
          · by_cases ha : G.adj x r <;> simp [hxr, ha]
        rw [hr1, total_const, Nat.mul_one] at htot
        exact htot
      omega
    rw [← hlen, ← total_const]
    apply total_le_total; intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact hcover x hx.2.1
  -- Step 3: Disjoint sum inside `mass G S ≤ u * (p - 1)`
  have hsum_le : total (G.verts.filter (fun g => decide (G.adj g r))) S +
      total (G.verts.filter (fun x => decide (x ≠ r ∧ ¬ G.adj x r))) S ≤ mass G S := by
    unfold mass
    rw [total_filter_decide', total_filter_decide', ← total_add]
    apply total_le_total; intro x _
    by_cases hxr : x = r
    · subst hxr; simp [G.irrefl x]
    · by_cases ha : G.adj x r <;> simp [hxr, ha]
  have hdeg_le := deg_add_one_le_order G r
  have hcomb : (2 ^ (d hG v r - 1) + (G.order - 1 - deg G r)) * u ≤ u * (p - 1) := by
    rw [Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add hgates hout) (Nat.le_trans hsum_le hbudget)
  rw [Nat.mul_comm u (p - 1)] at hcomb
  have hcancel : 2 ^ (d hG v r - 1) + (G.order - 1 - deg G r) ≤ p - 1 :=
    Nat.le_of_mul_le_mul_right hcomb hupos
  have hpow_pos : 1 ≤ 2 ^ (d hG v r - 1) := Nat.one_le_pow _ 2 (by decide)
  omega

/-- **Universal Class-0 Weight-Function Impossibility:**
    Whenever ANY vertex `v` has `deg G r < 2 ^ (d hG v r - 1)` (in particular whenever
    `deg G r < 2 ^ (ecc(r) - 1)`, such as ALL hypercubes `Q_d` with `d ≥ 3`!),
    NO Hurlbert weight-function certificate can prove Class 0 (`¬ WeakCert G r G.order`)! -/
theorem no_class_zero_weakCert_of_deg_lt_pow {G : Graph V} (hG : Connected G) {r v : V}
    (hd : 1 ≤ d hG v r) (hlt : deg G r < 2 ^ (d hG v r - 1)) :
    ¬ WeakCert G r G.order := by
  intro hc
  have h := weakCert_ecc_price_lower hG hd hc
  omega

end WeakCertBarrier

/-! ### Part 2: Universal `GateRow.Certificate` Eccentricity-Degree Obstruction -/

section GateCertBarrier

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- **GateRow Distance Decay:**
    In ANY `GateRow.Strategy G r T`, every positive vertex `x` has a walk of length `m` to
    some vertex `z` with `Near G z T.hub` satisfying `2 ^ m * T.w x ≤ T.w T.hub`. -/
theorem gateStrategy_hub_decay {G : Graph V} {r : V} (T : Strategy G r) (x : V) :
    T.w x = 0 ∨ ∃ z : V, ∃ m : Nat, Near G z T.hub ∧ WalkLen G x z m ∧ 2 ^ m * T.w x ≤ T.w T.hub := by
  let B := mass G T.w
  have hrec : ∀ n : Nat, ∀ y : V, B - T.w y ≤ n →
      T.w y = 0 ∨ ∃ z : V, ∃ m : Nat, Near G z T.hub ∧ WalkLen G y z m ∧ 2 ^ m * T.w y ≤ T.w T.hub := by
    intro n
    induction n with
    | zero =>
      intro y hle
      by_cases hy0 : T.w y = 0
      · exact .inl hy0
      · by_cases hn : Near G y T.hub
        · exact .inr ⟨y, 0, hn, .refl y, by simpa using T.cap y⟩
        · obtain ⟨u, hadj, h2⟩ := T.up y (by omega) hn
          have hyB : T.w y ≤ B := le_total_of_mem (G.complete y)
          have huB : T.w u ≤ B := le_total_of_mem (G.complete u)
          omega
    | succ n ih =>
      intro y hle
      by_cases hy0 : T.w y = 0
      · exact .inl hy0
      · by_cases hn : Near G y T.hub
        · exact .inr ⟨y, 0, hn, .refl y, by simpa using T.cap y⟩
        · obtain ⟨u, hadj, h2⟩ := T.up y (by omega) hn
          have hyB : T.w y ≤ B := le_total_of_mem (G.complete y)
          have huB : T.w u ≤ B := le_total_of_mem (G.complete u)
          rcases ih u (by omega) with hu0 | ⟨z, m, hzn, hwalk, hpow⟩
          · omega
          · refine .inr ⟨z, m + 1, hzn, .step hadj hwalk, ?_⟩
            calc 2 ^ (m + 1) * T.w y = 2 ^ m * (2 * T.w y) := by
                  rw [Nat.pow_succ, Nat.mul_assoc]
              _ ≤ 2 ^ m * T.w u := Nat.mul_le_mul_left _ h2
              _ ≤ T.w T.hub := hpow
  exact hrec (B - T.w x) x (Nat.le_refl _)

/-- **Universal `GateRow.Certificate` Eccentricity-Degree Price Lower Bound:**
    For ANY connected graph `G`, root `r`, and vertex `v` with `2 ≤ d hG v r`:
    Every `GateRow.Certificate G r p` must satisfy:
    `G.order + 2 ^ (d hG v r - 2) ≤ p + (deg G r + 1)`!
    (Generalizes the 5-cube `Q_5` failure in `GateCoverPrice.lean` to ALL `Q_d` with `d ≥ 5`
    and EVERY graph with `deg(r) + 1 < 2 ^ (ecc(r) - 2)`!) -/
theorem gateCert_ecc_price_lower {G : Graph V} (hG : Connected G) {r v : V} {p : Nat}
    (hd : 2 ≤ d hG v r) (hcert : Certificate G r p) :
    G.order + 2 ^ (d hG v r - 2) ≤ p + (deg G r + 1) := by
  obtain ⟨L, u, hcov, hmass, hcred⟩ := hcert
  have hupos : 0 < u := by
    have h1 : total L credit ≤ combined L r := by
      apply total_le_total; intro t _; unfold credit
      split
      · next h => rw [h]; exact Nat.le_refl _
      · exact Nat.zero_le _
    have h2 : combined L r ≤ mass G (combined L) := le_total_of_mem (G.complete r)
    by_cases hu0 : u = 0
    · rw [hu0, Nat.zero_mul] at hmass; omega
    · omega
  -- Step 1: `2 ^ (d(v, r) - 2) * u ≤ ∑_{h ∈ N[r]} combined L h`
  have hball : 2 ^ (d hG v r - 2) * u ≤
      total (G.verts.filter (fun h => decide (Near G h r))) (combined L) := by
    have h1 : 2 ^ (d hG v r - 2) * u ≤ total L (fun T => 2 ^ (d hG v r - 2) * T.w v) := by
      rw [total_scale_left]
      exact Nat.mul_le_mul_left _ (hcov v)
    have h2 : total L (fun T => 2 ^ (d hG v r - 2) * T.w v) ≤
        total L (fun T => total (G.verts.filter (fun h => decide (Near G h r))) T.w) := by
      apply total_le_total; intro T _
      rcases gateStrategy_hub_decay T v with hv0 | ⟨z, m, hzn, hwalk, hpow⟩
      · simp [hv0]
      · have hdm : d hG v r - 2 ≤ m := by
          have ht1 := dist_triangle hG v z r
          have ht2 := dist_triangle hG z T.hub r
          have hdzh := dist_near_le_one hG hzn
          have hdhr := dist_near_le_one hG T.near
          have hdvz := (metric hG v z).2 m hwalk
          omega
        have hhmem : T.hub ∈ G.verts.filter (fun h => decide (Near G h r)) :=
          List.mem_filter.mpr ⟨G.complete T.hub, decide_eq_true T.near⟩
        exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (pow2_mono hdm)) hpow)
          (le_total_of_mem (f := T.w) hhmem)
    have h3 : total L (fun T => total (G.verts.filter (fun h => decide (Near G h r))) T.w) =
        total (G.verts.filter (fun h => decide (Near G h r))) (combined L) := by
      unfold combined; exact total_transpose' L _ (fun T h => T.w h)
    exact Nat.le_trans h1 (h3 ▸ h2)
  -- Step 2: `∑_{x ∉ N[r]} combined L x ≥ (|G| - (deg r + 1)) * u`
  have hout : (G.order - (deg G r + 1)) * u ≤
      total (G.verts.filter (fun x => decide (¬ Near G x r))) (combined L) := by
    have hlen : (G.verts.filter (fun x => decide (¬ Near G x r))).length =
        G.order - (deg G r + 1) := by
      have hdeg := deg_add_one_le_order G r
      have hsum : (G.verts.filter (fun x => decide (¬ Near G x r))).length +
          (deg G r + 1) = G.order := by
        unfold deg Graph.order
        rw [filter_len_eq_total', filter_len_eq_total']
        have hr1 : total G.verts (fun x => if x = r then 1 else 0) = 1 := total_if_eq G r 1
        have htot : total G.verts (fun x => if ¬ Near G x r then 1 else 0) +
            total G.verts (fun g => if G.adj g r then 1 else 0) +
            total G.verts (fun x => if x = r then 1 else 0) = total G.verts (fun _ => 1) := by
          rw [← total_add, ← total_add]
          apply total_congr; intro x _
          by_cases hxr : x = r
          · subst hxr
            have hn : Near G x x := .inl rfl
            simp [hn, G.irrefl x]
          · by_cases ha : G.adj x r
            · have hn : Near G x r := .inr ha
              simp [hxr, ha, hn]
            · have hnn : ¬ Near G x r := fun h => h.elim hxr ha
              simp [hxr, ha, hnn]
        rw [hr1, total_const, Nat.mul_one] at htot
        omega
      omega
    rw [← hlen, ← total_const]
    apply total_le_total; intro x _
    exact hcov x
  -- Step 3: Disjoint partition of `mass G (combined L) ≤ u * p`
  have hpart : total (G.verts.filter (fun h => decide (Near G h r))) (combined L) +
      total (G.verts.filter (fun x => decide (¬ Near G x r))) (combined L) =
      mass G (combined L) := by
    unfold mass
    rw [total_filter_decide', total_filter_decide', ← total_add]
    apply total_congr; intro x _
    by_cases hn : Near G x r <;> simp [hn]
  have hdeg_le := deg_add_one_le_order G r
  have hcomb : (2 ^ (d hG v r - 2) + (G.order - (deg G r + 1))) * u ≤ u * p := by
    rw [Nat.add_mul]
    have hle := Nat.add_le_add hball hout
    rw [hpart] at hle
    exact Nat.le_trans hle hmass
  rw [Nat.mul_comm u p] at hcomb
  have hcancel := Nat.le_of_mul_le_mul_right hcomb hupos
  omega

/-- **Universal Class-0 `GateRow.Certificate` Impossibility:**
    Whenever `deg G r + 1 < 2 ^ (d hG v r - 2)` (e.g. ALL hypercubes `Q_d` with `d ≥ 5`,
    and ALL Odd graphs `K(2k + 1, k)` with `k ≥ 5`!), `¬ GateRow.Certificate G r G.order`! -/
theorem no_class_zero_gateCert_of_deg_lt_pow {G : Graph V} (hG : Connected G) {r v : V}
    (hd : 2 ≤ d hG v r) (hlt : deg G r + 1 < 2 ^ (d hG v r - 2)) :
    ¬ Certificate G r G.order := by
  intro hc
  have h := gateCert_ecc_price_lower hG hd hc
  omega

end GateCertBarrier

/-! ### Part 3: Universal Kneser Distance Lower Bound & Odd-Graph / Sparse-Kneser Barriers -/

section KneserBarrier

variable {V U : Type} [DecidableEq V] [DecidableEq U]

/-- Overlap size `|x ∩ y|` in the Kneser incidence model. -/
def ov {G : Graph V} {A : Graph U} {k : Nat} (K : KneserSets G A k) (x y : V) : Nat :=
  total A.verts (fun u => if K.set x u = 1 ∧ K.set y u = 1 then 1 else 0)

omit [DecidableEq V] [DecidableEq U] in
/-- **Fundamental Kneser Edge-Overlap Invariant:**
    Along EVERY edge `y ~ z` of `K(2k + s, k)` and for EVERY vertex `v`:
    `k - s ≤ |v ∩ y| + |v ∩ z| ≤ k`. -/
theorem kneser_edge_overlap_bounds {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s)
    (v : V) {y z : V} (hyz : G.adj y z) :
    k ≤ ov K v y + ov K v z + s ∧ ov K v y + ov K v z ≤ k := by
  have hdisj := (K.edge y z).mp hyz
  have hupper : ov K v y + ov K v z ≤ mass A (K.set v) := by
    unfold ov mass; rw [← total_add]
    apply total_le_total; intro u _
    have hv := K.bit v u; have hy := K.bit y u; have hz := K.bit z u
    rcases hdisj u with hy0 | hz0
    · by_cases hv1 : K.set v u = 1 <;> by_cases hz1 : K.set z u = 1 <;> simp [hy0, hv1, hz1] <;> omega
    · by_cases hv1 : K.set v u = 1 <;> by_cases hy1 : K.set y u = 1 <;> simp [hz0, hv1, hy1] <;> omega
  have hfree : total A.verts (fun u => if K.set y u = 0 ∧ K.set z u = 0 then 1 else 0) = s := by
    have hall : total A.verts (fun u => if K.set y u = 0 ∧ K.set z u = 0 then 1 else 0) +
        mass A (K.set y) + mass A (K.set z) = A.order := by
      unfold mass Graph.order
      rw [← total_add, ← total_add, ← Nat.mul_one A.verts.length, ← total_const]
      apply total_congr; intro u _
      have hy := K.bit y u; have hz := K.bit z u
      rcases hdisj u with hy0 | hz0
      · by_cases hz0' : K.set z u = 0 <;> simp [hy0, hz0'] <;> omega
      · by_cases hy0' : K.set y u = 0 <;> simp [hz0, hy0'] <;> omega
    have hky := K.size y; have hkz := K.size z; omega
  have hlower : mass A (K.set v) ≤ ov K v y + ov K v z +
      total A.verts (fun u => if K.set y u = 0 ∧ K.set z u = 0 then 1 else 0) := by
    unfold ov mass; rw [← total_add, ← total_add]
    apply total_le_total; intro u _
    have hv := K.bit v u; have hy := K.bit y u; have hz := K.bit z u
    rcases hdisj u with hy0 | hz0
    · by_cases hv1 : K.set v u = 1 <;> by_cases hz1 : K.set z u = 1 <;>
        by_cases hz0 : K.set z u = 0 <;> simp [hy0, hv1, hz1, hz0] <;> omega
    · by_cases hv1 : K.set v u = 1 <;> by_cases hy1 : K.set y u = 1 <;>
        by_cases hy0 : K.set y u = 0 <;> simp [hz0, hv1, hy1, hy0] <;> omega
  have hkv := K.size v
  omega

omit [DecidableEq V] [DecidableEq U] in
private theorem kneser_walk_overlap_aux {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s)
    {x y : V} {n : Nat} (hw : WalkLen G x y n) :
    (n % 2 = 0 → k ≤ ov K y x + (n / 2) * s) ∧
    (n % 2 = 1 → ov K y x ≤ (n / 2) * s) := by
  induction hw with
  | refl u =>
    refine ⟨fun _ => ?_, fun h => by omega⟩
    have heq : ov K u u = mass A (K.set u) := by
      unfold ov mass; apply total_congr; intro z _
      have := K.bit u z; by_cases h1 : K.set u z = 1 <;> simp [h1] <;> omega
    have hku := K.size u
    omega
  | @step a b c n' hab _ ih =>
    have heb := kneser_edge_overlap_bounds K hord c hab
    constructor
    · intro heven
      have hodd : n' % 2 = 1 := by omega
      have hsub := ih.2 hodd
      have hdiv : (n' + 1) / 2 = n' / 2 + 1 := by omega
      rw [hdiv, Nat.add_mul, Nat.one_mul]
      omega
    · intro hodd
      have heven : n' % 2 = 0 := by omega
      have hsub := ih.1 heven
      have hdiv : (n' + 1) / 2 = n' / 2 := by omega
      rw [hdiv]
      omega

omit [DecidableEq V] [DecidableEq U] in
/-- **Universal Kneser Walk-Overlap Bounds:**
    For EVERY walk `WalkLen G v w m` in `K(2k + s, k)`:
    - If `m` is even (`m % 2 = 0`), then `k ≤ ov K v w + (m / 2) * s`.
    - If `m` is odd (`m % 2 = 1`), then `ov K v w ≤ (m / 2) * s`. -/
theorem kneser_walk_overlap_bounds {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s)
    {v w : V} {m : Nat} (hw : WalkLen G v w m) :
    (m % 2 = 0 → k ≤ ov K v w + (m / 2) * s) ∧
    (m % 2 = 1 → ov K v w ≤ (m / 2) * s) :=
  kneser_walk_overlap_aux K hord (walkLen_symm hw)

omit [DecidableEq V] in
/-- Existence of a Kneser vertex `v` with prescribed overlap `a ≤ k` with `r`. -/
theorem exists_kneser_overlap {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s)
    (r : V) (a : Nat) (ha : a ≤ k) :
    ∃ v : V, ov K v r = a := by
  let L1 := A.verts.filter (fun u => decide (K.set r u = 1))
  let L2 := A.verts.filter (fun u => decide (K.set r u = 0))
  have hnd1 : L1.Nodup := A.nodup.filter _
  have hnd2 : L2.Nodup := A.nodup.filter _
  have hdisj : ∀ u ∈ L1, u ∉ L2 := by
    intro u h1 h2
    simp only [L1, List.mem_filter, decide_eq_true_eq] at h1
    simp only [L2, List.mem_filter, decide_eq_true_eq] at h2
    omega
  have hlen1 : L1.length = k := by
    unfold L1; rw [filter_len_eq_total']
    have heq : total A.verts (fun u => if K.set r u = 1 then 1 else 0) = mass A (K.set r) := by
      unfold mass; apply total_congr; intro u _
      have := K.bit r u; by_cases h1 : K.set r u = 1 <;> simp [h1] <;> omega
    rw [heq]; exact K.size r
  have hlen2 : L2.length = k + s := by
    have hsum : L1.length + L2.length = A.order := by
      unfold L1 L2 Graph.order
      rw [filter_len_eq_total', filter_len_eq_total', ← total_add, ← Nat.mul_one A.verts.length, ← total_const]
      apply total_congr; intro u _
      have := K.bit r u; by_cases h1 : K.set r u = 1 <;> simp [h1] <;> omega
    omega
  have hS1 : 0 < (subboards L1 a).length := by rw [subboards_length, hlen1]; exact choose_pos ha
  have hS2 : 0 < (subboards L2 (k - a)).length := by rw [subboards_length, hlen2]; exact choose_pos (by omega)
  obtain ⟨B1, hB1⟩ : ∃ B, B ∈ subboards L1 a := by
    cases h : subboards L1 a with | nil => rw [h] at hS1; simp at hS1 | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨B2, hB2⟩ : ∃ B, B ∈ subboards L2 (k - a) := by
    cases h : subboards L2 (k - a) with | nil => rw [h] at hS2; simp at hS2 | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨hb1, hz1, ht1⟩ := (mem_subboards_iff hnd1).mp hB1
  obtain ⟨hb2, hz2, ht2⟩ := (mem_subboards_iff hnd2).mp hB2
  let B := addBoard B1 B2
  have hBbit : ∀ u, B u ≤ 1 := by
    intro u; unfold B addBoard
    by_cases hu1 : u ∈ L1
    · rw [hz2 u (hdisj u hu1), Nat.add_zero]; exact hb1 u
    · rw [hz1 u hu1, Nat.zero_add]; exact hb2 u
  have hBmass : mass A B = k := by
    unfold B
    rw [mass_add]
    unfold mass
    have hm1 : total A.verts B1 = a := by
      have h1 : total L1 B1 = total A.verts B1 := by
        unfold L1; rw [total_filter_decide']
        apply total_congr; intro u _
        by_cases h1' : K.set r u = 1
        · simp [h1']
        · have hnot : u ∉ L1 := by simp [L1, h1']
          simp [h1', hz1 u hnot]
      rw [← h1, ht1]
    have hm2 : total A.verts B2 = k - a := by
      have h2 : total L2 B2 = total A.verts B2 := by
        unfold L2; rw [total_filter_decide']
        apply total_congr; intro u _
        by_cases h0 : K.set r u = 0
        · simp [h0]
        · have hnot : u ∉ L2 := by simp [L2, h0]
          simp [h0, hz2 u hnot]
      rw [← h2, ht2]
    omega
  obtain ⟨v, hv⟩ := K.full B hBbit hBmass
  refine ⟨v, ?_⟩
  unfold ov
  have h1 : total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) = total L1 B1 := by
    unfold L1; rw [total_filter_decide']
    apply total_congr; intro u _
    rw [hv]; unfold B addBoard
    by_cases hr1 : K.set r u = 1
    · have hu1 : u ∈ L1 := by simp [L1, A.complete u, hr1]
      have hz2u := hz2 u (hdisj u hu1)
      have hb1u := hb1 u
      by_cases h1' : B1 u = 1 <;> simp [hr1, hz2u, h1'] <;> omega
    · simp [hr1]
  rw [h1, ht1]

omit [DecidableEq V] in
/-- **Universal Odd-Graph Distance Lower Bound (`diam(K(2k + 1, k)) ≥ k`):**
    On ANY Odd graph `K(2k + 1, k)` (`1 ≤ k`) and ANY root `r`, there exists a vertex `v`
    with `k ≤ d hG v r`. -/
theorem odd_graph_exists_dist_ge_k {G : Graph V} {A : Graph U} {k : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + 1) (hG : Connected G) (r : V) :
    ∃ v : V, k ≤ d hG v r := by
  obtain ⟨v, hv⟩ := exists_kneser_overlap K hord r (k / 2) (by omega)
  refine ⟨v, ?_⟩
  have hwalk := (metric hG v r).1
  have hbd := kneser_walk_overlap_bounds K hord hwalk
  rw [hv] at hbd
  by_cases hev : d hG v r % 2 = 0
  · have h := hbd.1 hev; omega
  · have h := hbd.2 (by omega); omega

/-- **Universal Odd-Graph Weight-Function Price Lower Bound:**
    For EVERY Odd graph `K(2k + 1, k)` (`1 ≤ k`), root `r`, and EVERY Hurlbert weight-function
    certificate `WeakCert G r p`:
    `G.order + 2 ^ (k - 1) ≤ p + (k + 1)`! -/
theorem odd_graph_weakCert_price_lower {G : Graph V} {A : Graph U} {k : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + 1) (hk : 1 ≤ k) (hG : Connected G)
    {r : V} {p : Nat} (hc : WeakCert G r p) :
    G.order + 2 ^ (k - 1) ≤ p + (k + 1) := by
  obtain ⟨v, hv⟩ := odd_graph_exists_dist_ge_k K hord hG r
  have hlow := weakCert_ecc_price_lower hG (by omega : 1 ≤ d hG v r) hc
  have hdeg : deg G r = k + 1 := by
    unfold deg
    rw [kneser_deg_eq K hord r, choose_one_right]
  have hpow : 2 ^ (k - 1) ≤ 2 ^ (d hG v r - 1) := pow2_mono (by omega)
  omega

/-- **Universal Odd-Graph Weight-Function Impossibility (ALL `k ≥ 4`):**
    For EVERY Odd graph `K(2k + 1, k)` with `4 ≤ k` (`K(9,4)`, `K(11,5)`, `K(13,6)`, ...),
    NO Hurlbert weight-function certificate can prove Class 0 (`¬ WeakCert G r G.order`)! -/
theorem odd_graph_no_class_zero_weakCert {G : Graph V} {A : Graph U} {k : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + 1) (hk : 4 ≤ k) (hG : Connected G) (r : V) :
    ¬ WeakCert G r G.order := by
  intro hc
  have hlow := odd_graph_weakCert_price_lower K hord (by omega) hG hc
  have hgt : ∀ n : Nat, 4 ≤ n → n + 1 < 2 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n' ih =>
      by_cases h4 : n' = 3
      · subst h4; decide
      · have ih' := ih (by omega)
        have hsub : n' + 1 - 1 = (n' - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        omega
  have := hgt k hk
  omega

/-- **Exact `k = 3` (`K(7, 3)`) Constant-Sum Weight-Function Impossibility:**
    Even for `K(7, 3)`, NO constant-sum `WeakStrategy` certificate (`∀ x ≠ r, ∑ w(x) = M > 0`)
    can prove Class 0 (`8 * M ≤ 6 * M` contradiction via exact `b ∈ {1, 2}` overlap counts)! -/
theorem odd_graph_k3_no_const_weakCert {G : Graph V} {A : Graph U}
    (K : KneserSets G A 3) (hord : A.order = 7) (r : V)
    {L : List (Board V)} {M : Nat} (hM : 0 < M)
    (hvalid : ∀ w ∈ L, WeakStrategy G r w)
    (hconst : ∀ x, x ≠ r → total L (fun w => w x) = M) : False := by
  obtain ⟨v, hv⟩ := exists_kneser_overlap K (s := 1) hord r 1 (by decide)
  have hvr : v ≠ r := by
    intro eq; subst eq
    have heq : ov K v v = mass A (K.set v) := by
      unfold ov mass; apply total_congr; intro u _
      have := K.bit v u; by_cases h1 : K.set v u = 1 <;> simp [h1] <;> omega
    have hkv := K.size v; omega
  let gates := G.verts.filter (fun g => decide (G.adj g r))
  -- For EVERY gate `g ∈ gates`, `ov K v g = 1 ∨ ov K v g = 2`.
  have hgov : ∀ g, G.adj g r → ov K v g = 1 ∨ ov K v g = 2 := by
    intro g hgr
    have heb := kneser_edge_overlap_bounds K (s := 1) hord v hgr
    have hcomm : ov K v g + ov K v r ≤ 3 ∧ 3 ≤ ov K v g + ov K v r + 1 := ⟨heb.2, heb.1⟩
    rw [hv] at hcomm
    omega
  -- For EVERY `w ∈ L`: `8 * w v ≤ ∑_{g ∈ gates} (if ov K v g = 2 then 2 else 1) * w g`
  have hstep : ∀ w ∈ L,
      8 * w v ≤ total gates (fun g => (if ov K v g = 2 then 2 else 1) * w g) := by
    intro w hw
    rcases weakStrategy_gate_decay (hvalid w hw) v with hv0 | ⟨g, m, hgr, hwalk, hpow⟩
    · simp [hv0]
    · have hbd := kneser_walk_overlap_bounds K (s := 1) hord hwalk
      have hgmem : g ∈ gates := List.mem_filter.mpr ⟨G.complete g, decide_eq_true hgr⟩
      rcases hgov g hgr with h1 | h2
      · -- `ov K v g = 1`: `m ≥ 3`! (Check: `m = 0 ⇒ ov = 3`; `m = 1 ⇒ ov = 0`; `m = 2 ⇒ 3 ≤ 1 + 1`, false!)
        have hm3 : 3 ≤ m := by
          by_cases hm0 : m = 0
          · have := hbd.1 (by omega); omega
          · by_cases hm1 : m = 1
            · have := hbd.2 (by omega); omega
            · by_cases hm2 : m = 2
              · have := hbd.1 (by omega); omega
              · omega
        have h8 : 8 * w v ≤ w g := by
          have := pow2_mono hm3
          calc 8 * w v = 2 ^ 3 * w v := rfl
            _ ≤ 2 ^ m * w v := Nat.mul_le_mul_right _ this
            _ ≤ w g := hpow
        have hterm : (if ov K v g = 2 then 2 else 1) * w g = w g := by simp [h1]
        exact Nat.le_trans h8 (hterm ▸ le_total_of_mem (f := fun g => (if ov K v g = 2 then 2 else 1) * w g) hgmem)
      · -- `ov K v g = 2`: `m ≥ 2`! (`m = 0 ⇒ ov = 3`; `m = 1 ⇒ ov = 0`)
        have hm2 : 2 ≤ m := by
          by_cases hm0 : m = 0
          · have := hbd.1 (by omega); omega
          · by_cases hm1 : m = 1
            · have := hbd.2 (by omega); omega
            · omega
        have h4 : 8 * w v ≤ 2 * w g := by
          have := pow2_mono hm2
          calc 8 * w v = 2 * (2 ^ 2 * w v) := by omega
            _ ≤ 2 * (2 ^ m * w v) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ this)
            _ ≤ 2 * w g := Nat.mul_le_mul_left 2 hpow
        have hterm : (if ov K v g = 2 then 2 else 1) * w g = 2 * w g := by simp [h2]
        exact Nat.le_trans h4 (hterm ▸ le_total_of_mem (f := fun g => (if ov K v g = 2 then 2 else 1) * w g) hgmem)
  -- Sum over `L` and transpose!
  have hsum : 8 * M ≤ total gates (fun g => (if ov K v g = 2 then 2 else 1) * M) := by
    have hL := total_le_total hstep
    rw [total_scale_left, hconst v hvr, total_transpose'] at hL
    have heq : total gates (fun g => total L (fun w => (if ov K v g = 2 then 2 else 1) * w g)) =
        total gates (fun g => (if ov K v g = 2 then 2 else 1) * M) := by
      apply total_congr; intro g hg
      have hgr : G.adj g r := (of_decide_eq_true (List.mem_filter.mp hg).2)
      have hgnr : g ≠ r := fun eq => G.irrefl r (eq ▸ hgr)
      rw [total_scale_left, hconst g hgnr]
    exact heq ▸ hL
  -- Count `gates` with `ov K v g = 2` (equals 2) and total `gates` (equals 4)!
  have hcnt2 : (G.verts.filter (fun g => decide (G.adj g r ∧ ov K v g = 2))).length = 2 := by
    have hc2 := kneser_gate_overlap_count K (s := 1) hord r v 2
    dsimp only at hc2
    have hvr_comm : total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) = 1 := hv
    rw [hvr_comm] at hc2
    have hfilt : G.verts.filter (fun g => decide (G.adj g r ∧ ov K v g = 2)) =
        G.verts.filter (fun g => decide (G.adj g r ∧
          total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = 2)) := by
      congr 1; funext g; congr 1; apply propext
      have hcomm : ov K v g = total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) := by
        unfold ov; apply total_congr; intro u _
        by_cases h1 : K.set v u = 1 <;> by_cases h2 : K.set g u = 1 <;> simp [h1, h2]
      rw [hcomm]
    rw [hfilt, hc2]; decide
  have hdeg4 : gates.length = 4 := by
    unfold gates; rw [kneser_deg_eq K (s := 1) hord r]; decide
  have htot_eval : total gates (fun g => (if ov K v g = 2 then 2 else 1) * M) = 6 * M := by
    rw [total_mul_right]
    have hsum_coeff : total gates (fun g => if ov K v g = 2 then 2 else 1) =
        gates.length + (G.verts.filter (fun g => decide (G.adj g r ∧ ov K v g = 2))).length := by
      unfold gates
      rw [total_filter_decide', filter_len_eq_total', filter_len_eq_total', ← total_add]
      apply total_congr; intro g _
      by_cases hgr : G.adj g r <;> by_cases ho2 : ov K v g = 2 <;> simp [hgr, ho2]
    rw [hsum_coeff, hdeg4, hcnt2]
  rw [htot_eval] at hsum
  omega

/-- **Universal Odd-Graph `GateRow.Certificate` Price Lower Bound:**
    For EVERY Odd graph `K(2k + 1, k)` (`2 ≤ k`), root `r`, and EVERY `GateRow.Certificate G r p`:
    `G.order + 2 ^ (k - 2) ≤ p + (k + 2)`! -/
theorem odd_graph_gateCert_price_lower {G : Graph V} {A : Graph U} {k : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + 1) (hk : 2 ≤ k) (hG : Connected G)
    {r : V} {p : Nat} (hcert : Certificate G r p) :
    G.order + 2 ^ (k - 2) ≤ p + (k + 2) := by
  obtain ⟨v, hv⟩ := odd_graph_exists_dist_ge_k K hord hG r
  have hlow := gateCert_ecc_price_lower hG (by omega : 2 ≤ d hG v r) hcert
  have hdeg : deg G r = k + 1 := by
    unfold deg; rw [kneser_deg_eq K hord r, choose_one_right]
  have hpow : 2 ^ (k - 2) ≤ 2 ^ (d hG v r - 2) := pow2_mono (by omega)
  omega

/-- **Universal Odd-Graph `GateRow.Certificate` Impossibility (ALL `k ≥ 5`):**
    For EVERY Odd graph `K(2k + 1, k)` with `5 ≤ k`, `¬ GateRow.Certificate G r G.order`! -/
theorem odd_graph_no_class_zero_gateCert {G : Graph V} {A : Graph U} {k : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + 1) (hk : 5 ≤ k) (hG : Connected G) (r : V) :
    ¬ Certificate G r G.order := by
  intro hc
  have hlow := odd_graph_gateCert_price_lower K hord (by omega) hG hc
  have hgt : ∀ n : Nat, 5 ≤ n → n + 2 < 2 ^ (n - 2) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n' ih =>
      by_cases h5 : n' = 4
      · subst h5; decide
      · have ih' := ih (by omega)
        have hsub : n' + 1 - 2 = (n' - 2) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        omega
  have := hgt k hk
  omega

omit [DecidableEq V] in
/-- **Universal General Kneser Distance Lower Bound:**
    On ANY connected `K(2k + s, k)` (`1 ≤ s`), for ANY root `r`, there exists `v`
    with `2 * ((k / 2) / s) ≤ d hG v r`. -/
theorem kneser_exists_dist_ge {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (_hs : 1 ≤ s) (hG : Connected G) (r : V) :
    ∃ v : V, 2 * ((k / 2) / s) ≤ d hG v r := by
  obtain ⟨v, hv⟩ := exists_kneser_overlap K hord r (k / 2) (by omega)
  refine ⟨v, ?_⟩
  have hwalk := (metric hG v r).1
  have hbd := kneser_walk_overlap_bounds K hord hwalk
  rw [hv] at hbd
  have hdiv_le : ∀ q : Nat, k / 2 ≤ q * s → (k / 2) / s ≤ q := by
    intro q hq
    exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
  by_cases hev : d hG v r % 2 = 0
  · have h := hbd.1 hev
    have hq := hdiv_le (d hG v r / 2) (by omega)
    omega
  · have h := hbd.2 (by omega)
    have hq := hdiv_le (d hG v r / 2) (by omega)
    omega

/-- **Universal Sparse-Kneser Weight-Function Price Lower Bound:**
    For EVERY connected Kneser graph `K(2k + s, k)` (`1 ≤ s`, `2 * s ≤ k`) and EVERY
    Hurlbert weight-function certificate `WeakCert G r p`:
    `G.order + 2 ^ (2 * ((k / 2) / s) - 1) ≤ p + choose (k + s) s`! -/
theorem kneser_sparse_weakCert_price_lower {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hs : 1 ≤ s) (hk : 2 * s ≤ k)
    (hG : Connected G) {r : V} {p : Nat} (hc : WeakCert G r p) :
    G.order + 2 ^ (2 * ((k / 2) / s) - 1) ≤ p + choose (k + s) s := by
  obtain ⟨v, hv⟩ := kneser_exists_dist_ge K hord hs hG r
  have hq1 : 1 ≤ (k / 2) / s := by
    have : 1 * s ≤ k / 2 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hlow := weakCert_ecc_price_lower hG (by omega : 1 ≤ d hG v r) hc
  have hdeg : deg G r = choose (k + s) s := by
    unfold deg; exact kneser_deg_eq K hord r
  have hpow : 2 ^ (2 * ((k / 2) / s) - 1) ≤ 2 ^ (d hG v r - 1) := pow2_mono (by omega)
  omega

/-- **Universal Sparse-Kneser Weight-Function Impossibility:**
    Whenever `choose (k + s) s < 2 ^ (2 * ((k / 2) / s) - 1)` (asymptotically `k ≳ 2 s^2 log_2 s`,
    tight up to `log s` against `KneserClassZero.lean`'s positive `k ~ 1.44 s^2` regime!),
    NO Hurlbert weight-function certificate can prove Class 0 (`¬ WeakCert G r G.order`)! -/
theorem kneser_sparse_no_class_zero_weakCert {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hs : 1 ≤ s) (hk : 2 * s ≤ k)
    (hG : Connected G) (r : V) (hgap : choose (k + s) s < 2 ^ (2 * ((k / 2) / s) - 1)) :
    ¬ WeakCert G r G.order := by
  intro hc
  have hlow := kneser_sparse_weakCert_price_lower K hord hs hk hG hc
  omega

end KneserBarrier

end Prepub.WeightBarrier
