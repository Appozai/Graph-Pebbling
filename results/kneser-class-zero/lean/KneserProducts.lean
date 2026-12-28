import KneserClassZero
import StrongProductSharp
import PrismRatio

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE GraphPebbling.PaperF
open Prepub Prepub.KneserClassZero Prepub.StrongSharp ThreeOrder

namespace Prepub.KneserProd

set_option maxHeartbeats 2500000

/-!
# Arbitrary-Diameter Kneser Multi-Pebbling, Products (`< 3/2`), and Sharp Prism Bounds

1. **Multi-Pebble Weight-Function Lemma (`weakStrategy_single_gate_t_bound`) & Kneser `t`-Pebbling
   (`kneser_t_pebbling_bound`):**
   Extends the single-gate weight strategy of `KneserClassZero.lean` to arbitrary `t ≥ 1`:
   for EVERY Kneser graph `G = K(2k + s, k)` with `1 ≤ k`, `3 ≤ s`, and
   `4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s` (in particular ALL
   `k ≤ s^2 + s - 1`, arbitrarily large diameter!),
   `piK G _ t ≤ G.order + 2 * (t - 1) * choose (k + s) s`!
2. **Arbitrary-Diameter Class-0 × Arbitrary-Diameter Class-0 Product Bounds
   (`kneser_cartesian_product_bound`, `kneser_cartesian_3_2`, `kneser_strong_3_2`):**
   - `piK (Cart G H) _ 1 ≤ H.order * (G.order - 1) + 2 * choose (k + s) s * (piK H hH 1 - 1) + 1`.
   - Whenever `3 ≤ s ≤ k` (the entire `diam ≥ 3` Kneser regime with `4 * choose M s ≤ choose (M + s) s`),
     we prove `4 * choose (k + s) s ≤ choose (2 * k + s) k = G.order`, yielding:
     **`2 * piK (Cart G H) _ 1 < 3 * (piK G _ 1 * piK H hH 1)`** (`< 3/2`!) and
     **`2 * piK (Strong G H) _ 1 < 3 * (piK G _ 1 * piK H hH 1)`**
     for **EVERY** nonempty connected partner `H` (EVEN Class-0 `H` of ARBITRARY diameter!).
   - Exact Graham `piK (Cart G H) _ 1 ≤ piK G _ 1 * piK H hH 1` whenever
     `2 * choose (k + s) s * (piK H hH 1 - 1) ≤ (piK H hH 1 - H.order) * (G.order - 1)`.
3. **Diameter-3 & 2-Connected `ecc ≤ 3` Sharp Prism Bounds:**
   - `diam_three_prism_9_4_rooted` / `diam_three_prism_9_4_global`:
     For EVERY connected `G` (`2 ≤ G.order`) with `Short G` (`diam(G) ≤ 3`, NO 2-connectivity!):
     `4 * piRooted (Cart G K2Graph) _ (r, 0) 1 ≤ max (8 * piRooted G hG r 1) (4 * piRooted G hG r 1 + 5 * G.order + 16)`
     and globally `4 * piK (Cart G K2Graph) _ 1 ≤ 9 * piK G hG 1 + 16` (asymptotic `9/4`, beating `5/2`!).
   - `ecc_three_two_conn_prism_plus_4`:
     For EVERY 2-connected `G` with rooted `Within G r` and `2 * G.order ≤ piRooted G hG r 1 + 13`:
     `piRooted (Cart G K2Graph) _ (r, 0) 1 ≤ 2 * piRooted G hG r 1 + 4`.
-/

section KneserMultiPebble

open scoped Classical

variable {V U : Type} [DecidableEq V] [DecidableEq U]

private theorem wt_step_le' {G : Graph V} {w C B : Board V} {x y : V}
    (ha : B x + 2 = C x) (hb : B y = C y + 1) (ho : ∀ v, v ≠ x → v ≠ y → B v = C v)
    (hne : x ≠ y) (hle : 2 * w x ≤ w y) :
    mass G (fun v => w v * C v) ≤ mass G (fun v => w v * B v) := by
  have hle_pt : leBoard (addBoard (fun v => w v * C v) (single y (2 * w x)))
      (addBoard (fun v => w v * B v) (single x (2 * w x))) := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      simp only [addBoard, single, hne, ↓reduceIte, Nat.add_zero]
      rw [← ha, Nat.mul_add, Nat.mul_comm (w v) 2]; exact Nat.le_refl _
    · by_cases hvy : v = y
      · subst hvy
        simp only [addBoard, single, hvx, ↓reduceIte, Nat.add_zero, hb, Nat.mul_add, Nat.mul_one]
        omega
      · simp only [addBoard, single, hvx, hvy, ↓reduceIte, Nat.add_zero, ho v hvx hvy]
        exact Nat.le_refl _
  have hm := mass_mono G hle_pt
  rw [mass_add, mass_add, mass_single, mass_single] at hm
  omega

/-- **Single-Gate `t`-Pebble Weight-Function Lemma:**
    If `w` is a weak weight strategy rooted at `r` whose ONLY vertex allowed to push directly
    to `r` is a single gate `g ∈ N(r)` (every other `x ≠ g` with `1 ≤ w x` has a neighbor `y ≠ r`
    with `2 * w x ≤ w y`), then for ANY `t ≥ 1` and ANY board `C` failing `Delivers G C r t`:
    `mass G (fun v => w v * C v) ≤ mass G w + 2 * (t - 1) * w g`! -/
theorem weakStrategy_single_gate_t_bound {G : Graph V} {r g : V} {w : Board V}
    (hgr : G.adj g r) (_hroot : w r = 0)
    (hpar : ∀ x, x ≠ g → 1 ≤ w x → ∃ y, G.adj x y ∧ y ≠ r ∧ 2 * w x ≤ w y)
    {t : Nat} (ht : 1 ≤ t) {C : Board V} (hfail : ¬ Delivers G C r t) :
    mass G (fun v => w v * C v) ≤ mass G w + 2 * (t - 1) * w g := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases hex : ∃ x, x ≠ g ∧ 1 ≤ w x ∧ 2 ≤ C x
    · obtain ⟨x, hxg, hwx, h2x⟩ := hex
      obtain ⟨y, hadj, _, h2w⟩ := hpar x hxg hwx
      have hne : x ≠ y := fun eq => G.irrefl y (eq ▸ hadj)
      let B : Board V := fun v => if v = x then C x - 2 else if v = y then C y + 1 else C v
      have ha : B x + 2 = C x := by simp only [B, ↓reduceIte]; omega
      have hb : B y = C y + 1 := by simp [B, Ne.symm hne]
      have ho : ∀ v, v ≠ x → v ≠ y → B v = C v := fun v hx hy => by simp [B, hx, hy]
      have hst : Step G C B := ⟨x, y, hadj, h2x, ha, hb, ho⟩
      have hfailB : ¬ Delivers G B r t := fun ⟨F, hrc, hFr⟩ => hfail ⟨F, reach_head hst hrc, hFr⟩
      have hms := step_mass G hst
      have hih := ih (mass G B) (by omega) hfailB rfl
      exact Nat.le_trans (wt_step_le' ha hb ho hne h2w) hih
    · -- Terminal board: every `v ≠ g` with `1 ≤ w v` has `C v ≤ 1`, and `C g ≤ 2 * t - 1`!
      have hCg : C g ≤ 2 * t - 1 := by
        apply Nat.le_of_not_gt; intro h2t
        exact hfail (delivers_of_walkLen G (.step hgr (.refl r)) (by simpa using (by omega : t * 2 ^ 1 ≤ C g)))
      have hle : leBoard (fun v => w v * C v) (addBoard w (single g (2 * (t - 1) * w g))) := by
        intro v
        by_cases hvg : v = g
        · subst hvg
          simp only [addBoard, single, ↓reduceIte]
          have h1 : w v * C v ≤ w v * (2 * t - 1) := Nat.mul_le_mul_left (w v) hCg
          have h2 : w v + 2 * (t - 1) * w v = w v * (2 * t - 1) := by
            rw [Nat.add_comm (w v), Nat.mul_comm (2 * (t - 1)) (w v), ← Nat.mul_add_one (w v) (2 * (t - 1))]
            congr 1; omega
          omega
        · simp only [addBoard, single, hvg, ↓reduceIte, Nat.add_zero]
          by_cases hw0 : w v = 0
          · simp [hw0]
          · have hle1 : C v ≤ 1 := Nat.le_of_not_gt fun h2 => hex ⟨v, hvg, by omega, h2⟩
            simpa [Nat.mul_one] using Nat.mul_le_mul_left (w v) hle1
      have hm := mass_mono G hle
      rw [mass_add, mass_single] at hm
      exact hm

/-- In `kneserWeight K s r g`, every positive vertex `x ≠ g` has a parent `y ≠ r` with `2 * w x ≤ w y`. -/
private theorem kneserWeight_parent_ne_r {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hbinom : 4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s)
    {r g : V} (hgr : G.adj g r) :
    ∀ x, x ≠ g → 1 ≤ kneserWeight K s r g x →
      ∃ y, G.adj x y ∧ y ≠ r ∧ 2 * kneserWeight K s r g x ≤ kneserWeight K s r g y := by
  intro x hxg hwx
  have hstrat := kneserWeight_valid K hord hk hs hbinom hgr
  obtain ⟨y, hxy, hpar⟩ := hstrat.parent x hwx
  rcases hpar with hyr | h2w
  · exfalso
    rw [hyr] at hxy
    have hxr : x ≠ r := fun eq => G.irrefl r (eq ▸ hxy)
    have ha0 : total A.verts (fun u => if K.set x u = 1 ∧ K.set r u = 1 then 1 else 0) = 0 := by
      have hdisj := (K.edge x r).mp hxy
      apply total_zero_of_all_zero; intro u _
      rcases hdisj u with h1 | h2
      · simp [h1]
      · simp [h2]
    have hz : kneserWeight K s r g x = 0 := by
      simp only [kneserWeight, hxr, hxg, ↓reduceIte, ha0]
      unfold kneserWeightVal; simp
    omega
  · have hyr : y ≠ r := by
      intro eq; rw [eq] at h2w
      have hwr : kneserWeight K s r g r = 0 := by simp [kneserWeight]
      omega
    exact ⟨y, hxy, hyr, h2w⟩

/-- Exact degree of every vertex `r` in `K(2k + s, k)` equals `choose (k + s) s`. -/
theorem kneser_deg_eq {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (r : V) :
    (G.verts.filter (fun g => decide (G.adj g r))).length = choose (k + s) s := by
  have hcnt := kneser_gate_overlap_count K hord r r 0
  dsimp only at hcnt
  have ha_eq : total A.verts (fun u => if K.set r u = 1 ∧ K.set r u = 1 then 1 else 0) = k := by
    have heq : total A.verts (fun u => if K.set r u = 1 ∧ K.set r u = 1 then 1 else 0) =
        mass A (K.set r) := by
      unfold mass; apply total_congr; intro u _
      have := K.bit r u; by_cases h1 : K.set r u = 1 <;> simp [h1] <;> omega
    rw [heq]; exact K.size r
  rw [ha_eq] at hcnt
  have hfilt : G.verts.filter (fun g => decide (G.adj g r)) =
      G.verts.filter (fun g => decide (G.adj g r ∧
        total A.verts (fun u => if K.set g u = 1 ∧ K.set r u = 1 then 1 else 0) = 0)) := by
    have hgen : ∀ (xs : List V), xs.filter (fun g => decide (G.adj g r)) =
        xs.filter (fun g => decide (G.adj g r ∧
          total A.verts (fun u => if K.set g u = 1 ∧ K.set r u = 1 then 1 else 0) = 0)) := by
      intro xs; induction xs with
      | nil => rfl
      | cons g rest ih =>
        by_cases hgr : G.adj g r
        · have hov : total A.verts (fun u => if K.set g u = 1 ∧ K.set r u = 1 then 1 else 0) = 0 := by
            have hdisj := (K.edge g r).mp hgr
            apply total_zero_of_all_zero; intro u _
            rcases hdisj u with h1 | h2
            · simp [h1]
            · simp [h2]
          simp [hgr, hov, ih]
        · simp [hgr, ih]
    exact hgen G.verts
  rw [hfilt, hcnt, Nat.sub_self, choose_zero_right, Nat.one_mul, Nat.sub_zero,
      choose_symm (by omega : k ≤ k + s), show k + s - k = s by omega]

omit [DecidableEq V] in
/-- Exact order of `K(2k + s, k)` equals `choose (2 * k + s) k`. -/
theorem kneser_order_eq {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) :
    G.order = choose (2 * k + s) k := by
  let S := subboards A.verts k
  have hSlen : S.length = choose (2 * k + s) k := by
    dsimp only [S]; rw [subboards_length]; unfold Graph.order at hord; rw [hord]
  have hSnd : S.Nodup := subboards_nodup A.nodup k
  have hfwd : ∀ v ∈ G.verts, K.set v ∈ S := fun v _ =>
    (mem_subboards_iff A.nodup).mpr ⟨K.bit v, fun u hu => False.elim (hu (A.complete u)), K.size v⟩
  have hbwd : ∀ B ∈ S, ∃ v ∈ G.verts, K.set v = B := by
    intro B hB
    obtain ⟨hbit, _, htot⟩ := (mem_subboards_iff A.nodup).mp hB
    obtain ⟨v, hv⟩ := K.full B hbit htot
    exact ⟨v, G.complete v, hv⟩
  have hle1 : G.verts.length ≤ S.length := by
    -- Injectivity `G.verts → S` via `K.set`
    have hrec : ∀ {α β : Type} (L1 : List α) (L2 : List β), L1.Nodup → (f : α → β) →
        (∀ a1 ∈ L1, ∀ a2 ∈ L1, f a1 = f a2 → a1 = a2) → (∀ a ∈ L1, f a ∈ L2) →
        L1.length ≤ L2.length := by
      intro α β L1 L2 hnd1 f hinj himg
      induction L1 generalizing L2 with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd1
        have ha2 := himg a (by simp)
        let L2' := L2.filter (fun y => decide (y ≠ f a))
        have hlen : L2'.length + 1 ≤ L2.length := by
          clear ih hnd1 hinj himg
          induction L2 with
          | nil => simp at ha2
          | cons b bs ihb =>
            simp only [List.mem_cons] at ha2
            by_cases hba : b = f a
            · subst hba
              have hle := List.length_filter_le (fun y => decide (y ≠ f a)) bs
              have hfa : ¬(f a ≠ f a) := fun h => h rfl
              simp only [L2', List.filter_cons, decide_eq_false hfa,
                Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
            · have habs : f a ∈ bs := ha2.resolve_left (Ne.symm hba)
              have hih := ihb habs
              have hba' : b ≠ f a := hba
              simp only [L2', List.filter_cons, decide_eq_true hba',
                ↓reduceIte, List.length_cons] at hih ⊢
              omega
        have hsub := ih L2' hnd1.2
          (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
          (fun x hx => by
            simp only [L2', List.mem_filter, decide_eq_true_eq]
            refine ⟨himg x (List.mem_cons_of_mem a hx), fun eq => hnd1.1 ?_⟩
            exact (hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self eq) ▸ hx)
        simp only [List.length_cons]; omega
    exact hrec G.verts S G.nodup K.set (fun _ _ _ _ eq => K.inj _ _ eq) hfwd
  have hle2 : S.length ≤ G.verts.length := by
    have hrec : ∀ {α β : Type} (L1 : List α) (L2 : List β), L1.Nodup → (f : α → β) →
        (∀ a1 ∈ L1, ∀ a2 ∈ L1, f a1 = f a2 → a1 = a2) → (∀ a ∈ L1, f a ∈ L2) →
        L1.length ≤ L2.length := by
      intro α β L1 L2 hnd1 f hinj himg
      induction L1 generalizing L2 with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd1
        have ha2 := himg a (by simp)
        let L2' := L2.filter (fun y => decide (y ≠ f a))
        have hlen : L2'.length + 1 ≤ L2.length := by
          clear ih hnd1 hinj himg
          induction L2 with
          | nil => simp at ha2
          | cons b bs ihb =>
            simp only [List.mem_cons] at ha2
            by_cases hba : b = f a
            · subst hba
              have hle := List.length_filter_le (fun y => decide (y ≠ f a)) bs
              have hfa : ¬(f a ≠ f a) := fun h => h rfl
              simp only [L2', List.filter_cons, decide_eq_false hfa,
                Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
            · have habs : f a ∈ bs := ha2.resolve_left (Ne.symm hba)
              have hih := ihb habs
              have hba' : b ≠ f a := hba
              simp only [L2', List.filter_cons, decide_eq_true hba',
                ↓reduceIte, List.length_cons] at hih ⊢
              omega
        have hsub := ih L2' hnd1.2
          (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
          (fun x hx => by
            simp only [L2', List.mem_filter, decide_eq_true_eq]
            refine ⟨himg x (List.mem_cons_of_mem a hx), fun eq => hnd1.1 ?_⟩
            exact (hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self eq) ▸ hx)
        simp only [List.length_cons]; omega
    have hne : ∃ v0 : V, True := by
      have hmass1 : mass A (fun _ => 1) = A.order := by
        unfold Graph.order mass; rw [total_const, Nat.mul_one]
      obtain ⟨B, hle, hmk⟩ := trim_board A (fun _ => 1) k (by omega)
      obtain ⟨v0, _⟩ := K.full B hle hmk
      exact ⟨v0, trivial⟩
    obtain ⟨v0, _⟩ := hne
    let inv : Board U → V := fun B => if h : B ∈ S then Classical.choose (hbwd B h) else v0
    apply hrec S G.verts hSnd inv
    · intro B1 h1 B2 h2 heq
      have hc1 := Classical.choose_spec (hbwd B1 h1)
      have hc2 := Classical.choose_spec (hbwd B2 h2)
      have hce : Classical.choose (hbwd B1 h1) = Classical.choose (hbwd B2 h2) := by
        simpa [inv, h1, h2] using heq
      rw [← hc1.2, ← hc2.2, hce]
    · intro B hB; simpa [inv, hB] using (Classical.choose_spec (hbwd B hB)).1
  unfold Graph.order; omega

private theorem list_transpose' {α β : Type} (L : List α) (M : List β) (f : α → β → Nat) :
    total L (fun a => total M (fun b => f a b)) =
    total M (fun b => total L (fun a => f a b)) := by
  induction L with
  | nil => simp only [total_nil]; exact (total_zero_of_all_zero (fun _ _ => rfl)).symm
  | cons a rest ih => simp only [total_cons, ih]; rw [← total_add]

private theorem foldl_mul_pos' {α : Type} (L : List α) (f : α → Nat) (init : Nat)
    (hinit : 1 ≤ init) (hf : ∀ x ∈ L, 1 ≤ f x) :
    1 ≤ L.foldl (fun acc x => acc * f x) init := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (init * f a) (Nat.mul_pos hinit (hf a (by simp))) (fun x hx => hf x (by simp [hx]))

private theorem ladderDenom_pos' (k s : Nat) : 1 ≤ ladderDenom k s := by
  unfold ladderDenom
  let d1 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x s)) 2
  let d2 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x (s - 1))) d1
  let d3 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x k)) d2
  let d4 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 x) d3
  have h1 : 1 ≤ d1 := foldl_mul_pos' _ _ 2 (by omega) (fun _ _ => by omega)
  have h2 : 1 ≤ d2 := foldl_mul_pos' _ _ d1 h1 (fun _ _ => by omega)
  have h3 : 1 ≤ d3 := foldl_mul_pos' _ _ d2 h2 (fun _ _ => by omega)
  have h4 : 1 ≤ d4 := foldl_mul_pos' _ _ d3 h3 (fun _ _ => by omega)
  show 1 ≤ 2 * d4; omega

/-- **Multi-Pebble Kneser Bound (Arbitrary `t ≥ 1`, Arbitrary Diameter!):**
    For EVERY Kneser graph `G = K(2k + s, k)` with `1 ≤ k`, `3 ≤ s`, and
    `4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s`
    (in particular ALL `k ≤ s^2 + s - 1`):
    `∀ t ≥ 1, piK G hcon t ≤ G.order + 2 * (t - 1) * choose (k + s) s`! -/
theorem kneser_t_pebbling_bound {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hbinom : 4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s)
    (hcon : Connected G) {t : Nat} (ht : 1 ≤ t) :
    piK G hcon t ≤ G.order + 2 * (t - 1) * choose (k + s) s := by
  apply piK_le_of_upper
  intro r C hC
  apply Classical.byContradiction; intro hfail
  let gates : List V := G.verts.filter (fun g => decide (G.adj g r))
  let D := ladderDenom k s
  have hDpos : 1 ≤ D := ladderDenom_pos' k s
  have hdeg : gates.length = choose (k + s) s := kneser_deg_eq K hord r
  have hCr_lt : C r < t := by
    apply Nat.lt_of_not_ge; intro hge
    exact hfail ⟨C, .refl C, hge⟩
  -- on `C' = fun v => if v = r then 0 else C v`, `C'` fails `Delivers G C' r (t - C r)`!
  let C' : Board V := fun v => if v = r then 0 else C v
  have hfail' : ¬ Delivers G C' r (t - C r) := by
    intro ⟨F, hrc, hFr⟩
    have hsplit : addBoard C' (single r (C r)) = C := by
      funext v; by_cases hvr : v = r <;> simp [C', addBoard, single, hvr]
    have hrc' := reach_add_right G (single r (C r)) hrc
    rw [hsplit] at hrc'
    apply hfail
    refine ⟨addBoard F (single r (C r)), hrc', ?_⟩
    simp only [addBoard, single, ↓reduceIte]; omega
  have hmC' : mass G C' + C r = mass G C := by
    have hsplit : addBoard C' (single r (C r)) = C := by
      funext v; by_cases hvr : v = r <;> simp [C', addBoard, single, hvr]
    have := mass_add G C' (single r (C r))
    rw [hsplit, mass_single] at this; omega
  have hsum : total gates (fun g => mass G (fun x => kneserWeight K s r g x * C' x)) ≤
      total gates (fun g => mass G (kneserWeight K s r g) + 2 * (t - C r - 1) * D) := by
    apply total_le_total; intro g hg
    have hgr : G.adj g r := of_decide_eq_true (List.mem_filter.mp hg).2
    have hgr_ne : g ≠ r := fun eq => G.irrefl r (eq ▸ hgr)
    have hwg : kneserWeight K s r g g = D := by simp [kneserWeight, hgr_ne, D]
    have hbd := weakStrategy_single_gate_t_bound hgr (by simp [kneserWeight])
      (kneserWeight_parent_ne_r K hord hk hs hbinom hgr) (t := t - C r) (by omega) hfail'
    rwa [hwg] at hbd
  have hL_eq : total gates (fun g => mass G (fun x => kneserWeight K s r g x * C' x)) =
      D * mass G C' := by
    unfold mass
    rw [list_transpose' gates G.verts (fun g x => kneserWeight K s r g x * C' x), ← total_scale_left]
    apply total_congr; intro x _
    by_cases hxr : x = r
    · subst hxr; simp only [C', ↓reduceIte, Nat.mul_zero]
      exact total_zero_of_all_zero (fun _ _ => rfl)
    · have hfac : total gates (fun g => kneserWeight K s r g x * C' x) =
          total gates (fun g => kneserWeight K s r g x) * C' x := by
        have h1 := total_scale_left gates (C' x) (fun g => kneserWeight K s r g x)
        rw [Nat.mul_comm, ← h1]
        apply total_congr; intro g _; exact Nat.mul_comm _ _
      rw [hfac, kneserWeight_sum_const K hord hk hs r x hxr]
  have hR_base : total gates (fun g => mass G (kneserWeight K s r g)) + D = D * G.order := by
    unfold mass Graph.order
    rw [list_transpose' gates G.verts (fun g x => kneserWeight K s r g x)]
    have h1 : total G.verts (fun x => if x = r then D else 0) = D := by
      have hm := mass_single G r D; unfold mass single at hm; exact hm
    have htot : total G.verts (fun x => total gates (fun g => kneserWeight K s r g x)) + D =
        total G.verts (fun x => total gates (fun g => kneserWeight K s r g x) + if x = r then D else 0) := by
      rw [total_add, h1]
    rw [htot, Nat.mul_comm, ← total_const]
    apply total_congr; intro x _
    by_cases hxr : x = r
    · rw [hxr]
      have hz : total gates (fun g => kneserWeight K s r g r) = 0 :=
        total_zero_of_all_zero (fun g _ => by simp [kneserWeight])
      simp [hz]
    · simp only [hxr, ↓reduceIte, Nat.add_zero]
      exact kneserWeight_sum_const K hord hk hs r x hxr
  have hR_add : total gates (fun g => mass G (kneserWeight K s r g) + 2 * (t - C r - 1) * D) =
      total gates (fun g => mass G (kneserWeight K s r g)) + gates.length * (2 * (t - C r - 1) * D) := by
    rw [total_add, total_const]
  rw [hL_eq, hR_add, hdeg] at hsum
  -- Now `D * mass G C' + D ≤ D * G.order + choose (k + s) s * (2 * (t - C r - 1) * D)`!
  -- And `C r ≤ 2 * C r * choose (k + s) s` (since `1 ≤ choose (k + s) s`)!
  have hdeg_pos : 1 ≤ choose (k + s) s := choose_pos (by omega)
  have hRHS_eq : D * G.order + choose (k + s) s * (2 * (t - C r - 1) * D) =
      D * (G.order + 2 * (t - C r - 1) * choose (k + s) s) := by
    rw [Nat.mul_add]
    congr 1
    rw [Nat.mul_comm (choose (k + s) s), Nat.mul_assoc (2 * (t - C r - 1)),
        Nat.mul_comm D (choose (k + s) s), ← Nat.mul_assoc, Nat.mul_comm _ D]
  have hle_D : D * (mass G C' + 1) ≤ D * (G.order + 2 * (t - C r - 1) * choose (k + s) s) := by
    rw [Nat.mul_add, Nat.mul_one, ← hRHS_eq]; omega
  have hle_C' := Nat.le_of_mul_le_mul_left hle_D hDpos
  have hCr_le : C r ≤ 2 * C r * choose (k + s) s := by
    have := Nat.mul_le_mul_left (2 * C r) hdeg_pos; omega
  have hsplit_t : 2 * (t - C r - 1) * choose (k + s) s + 2 * C r * choose (k + s) s =
      2 * (t - 1) * choose (k + s) s := by
    rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
  omega

/-- **Kneser × Arbitrary Partner Cartesian Product Bound:**
    For EVERY Kneser graph `G = K(2k + s, k)` in the quadratic Class-0 regime and EVERY connected `H`
    (ARBITRARY diameter, EVEN Class 0!):
    `piK (Cart G H) _ 1 ≤ H.order * (G.order - 1) + 2 * choose (k + s) s * (piK H hH 1 - 1) + 1`. -/
theorem kneser_cartesian_product_bound {G : Graph V} {A : Graph U} {W : Type} [DecidableEq W]
    {H : Graph W} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hbinom : 4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s)
    (hG : Connected G) (hH : Connected H) :
    piK (Cart G H) (Cart_connected hG hH) 1 ≤
      H.order * (G.order - 1) + 2 * choose (k + s) s * (piK H hH 1 - 1) + 1 := by
  apply piK_le_of_upper
  intro ⟨r, t⟩
  exact Prepub.Cartesian.affine G H hG hH (p := G.order) (a := 2 * choose (k + s) s)
    (fun n => by
      have h := kneser_t_pebbling_bound K hord hk hs hbinom hG (t := n + 1) (by omega)
      simpa [Nat.mul_comm (2 * n), Nat.mul_assoc] using
        (by
          have heq : 2 * (n + 1 - 1) * choose (k + s) s = 2 * choose (k + s) s * n := by
            rw [Nat.add_sub_cancel, Nat.mul_assoc 2, Nat.mul_comm n, ← Nat.mul_assoc]
          omega : piK G hG (n + 1) ≤ G.order + 2 * choose (k + s) s * n))
    r t

/-- **Kneser × Arbitrary Partner Exact Graham under Partner Slack:** -/
theorem kneser_cartesian_exact_of_slack {G : Graph V} {A : Graph U} {W : Type} [DecidableEq W]
    {H : Graph W} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hbinom : 4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s)
    (hG : Connected G) (hH : Connected H) (s0 : W)
    (hsl : 2 * choose (k + s) s * (piK H hH 1 - 1) ≤ (piK H hH 1 - H.order) * (G.order - 1)) :
    piK (Cart G H) (Cart_connected hG hH) 1 ≤ piK G hG 1 * piK H hH 1 := by
  have hbd := kneser_cartesian_product_bound K hord hk hs hbinom hG hH
  have hhq : H.order ≤ piK H hH 1 :=
    Nat.le_trans (piRooted_ge_order H hH s0) (piRooted_le_piK H hH s0 1)
  have hq1 : 1 ≤ piK H hH 1 := Nat.le_trans (List.length_pos_of_mem (H.complete s0)) hhq
  have hordG : 1 ≤ G.order := by
    rw [kneser_order_eq K hord]; exact choose_pos (by omega)
  have hgp : G.order ≤ piK G hG 1 := by
    have hm : mass A (fun _ => 1) = A.order := by unfold Graph.order mass; rw [total_const, Nat.mul_one]
    obtain ⟨B, hle, hmk⟩ := trim_board A (fun _ => 1) k (by omega)
    obtain ⟨v0, _⟩ := K.full B hle hmk
    exact Nat.le_trans (piRooted_ge_order G hG v0) (piRooted_le_piK G hG v0 1)
  have hsum : H.order * (G.order - 1) + (piK H hH 1 - H.order) * (G.order - 1) =
      piK H hH 1 * (G.order - 1) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hhq]
  have hprod : piK H hH 1 * (G.order - 1) + piK H hH 1 = G.order * piK H hH 1 := by
    have := (Nat.mul_add (piK H hH 1) (G.order - 1) 1).symm
    rw [Nat.mul_one, Nat.sub_add_cancel hordG, Nat.mul_comm (piK H hH 1) G.order] at this; exact this
  have hmul := Nat.mul_le_mul_right (piK H hH 1) hgp
  omega

/-- Elementary binomial inequality: for ALL `3 ≤ s ≤ k`, `4 * choose (k + s) s ≤ choose (2 * k + s) k`. -/
theorem kneser_deg_quarter_order {k s : Nat} (hs : 3 ≤ s) (hsk : s ≤ k) :
    4 * choose (k + s) s ≤ choose (2 * k + s) k := by
  by_cases hk3 : k = 3
  · subst hk3
    have hs3 : s = 3 := by omega
    subst hs3
    decide
  · have hk4 : 4 ≤ k := by omega
    -- First show `3 ^ j * choose (s + j) j ≤ 2 ^ j * choose (k + s + j) j` for ALL `j ≤ k`!
    have hstep : ∀ j, j ≤ k → 3 ^ j * choose (s + j) j ≤ 2 ^ j * choose (k + s + j) j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hjk
        have hih := ih (by omega)
        have hA : (j + 1) * choose (s + (j + 1)) (j + 1) = (s + j + 1) * choose (s + j) j := by
          have := add_one_mul_choose_eq (s + j) j
          rw [show s + (j + 1) = s + j + 1 by omega, Nat.mul_comm (j + 1), ← this]
        have hB : (j + 1) * choose (k + s + (j + 1)) (j + 1) =
            (k + s + j + 1) * choose (k + s + j) j := by
          have := add_one_mul_choose_eq (k + s + j) j
          rw [show k + s + (j + 1) = k + s + j + 1 by omega, Nat.mul_comm (j + 1), ← this]
        have hlin : 3 * (s + j + 1) ≤ 2 * (k + s + j + 1) := by omega
        have hprod := Nat.mul_le_mul hlin hih
        have hL : (j + 1) * (3 ^ (j + 1) * choose (s + (j + 1)) (j + 1)) =
            (3 * (s + j + 1)) * (3 ^ j * choose (s + j) j) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (j + 1) (3 ^ j),
              Nat.mul_left_comm (j + 1) 3, hA, Nat.mul_left_comm (3 ^ j) 3,
              Nat.mul_left_comm (3 ^ j) (s + j + 1), ← Nat.mul_assoc 3]
        have hR : (j + 1) * (2 ^ (j + 1) * choose (k + s + (j + 1)) (j + 1)) =
            (2 * (k + s + j + 1)) * (2 ^ j * choose (k + s + j) j) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (j + 1) (2 ^ j),
              Nat.mul_left_comm (j + 1) 2, hB, Nat.mul_left_comm (2 ^ j) 2,
              Nat.mul_left_comm (2 ^ j) (k + s + j + 1), ← Nat.mul_assoc 2]
        rw [← hL, ← hR] at hprod
        exact Nat.le_of_mul_le_mul_left hprod (Nat.succ_pos j)
    have hpow : ∀ n, 4 ≤ n → 4 * 2 ^ n ≤ 3 ^ n := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hn
        by_cases hn4 : 4 ≤ n
        · have h1 := ih hn4
          rw [Nat.pow_succ 2, Nat.pow_succ 3]
          omega
        · have hn3 : n = 3 := by omega
          subst hn3; decide
    have hpowk := hpow k hk4
    have hjk := hstep k (Nat.le_refl k)
    rw [show s + k = k + s by omega, show k + s + k = 2 * k + s by omega,
        choose_symm (by omega : k ≤ k + s), show k + s - k = s by omega] at hjk
    have h1 : (4 * 2 ^ k) * choose (k + s) s ≤ 3 ^ k * choose (k + s) s :=
      Nat.mul_le_mul_right _ hpowk
    have h2 : 2 ^ k * (4 * choose (k + s) s) ≤ 2 ^ k * choose (2 * k + s) k := by
      have heq : 2 ^ k * (4 * choose (k + s) s) = (4 * 2 ^ k) * choose (k + s) s := by
        rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      rw [heq]; exact Nat.le_trans h1 hjk
    exact Nat.le_of_mul_le_mul_left h2 Nat.one_le_two_pow

/-- **Arbitrary-Diameter Class-0 × Arbitrary-Diameter Class-0 `< 3/2` Product Theorem!**
    For EVERY Kneser graph `G = K(2k + s, k)` with `3 ≤ s ≤ k` and
    `4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s`
    (in particular ALL `3 ≤ s ≤ k ≤ s^2 + s - 1`, arbitrarily large diameter Class 0!)
    and **EVERY** nonempty connected partner `H` (ARBITRARY diameter, EVEN Class 0!):
    - `2 * piK (Cart G H) _ 1 < 3 * (piK G _ 1 * piK H hH 1)`, AND
    - `2 * piK (Strong G H) _ 1 < 3 * (piK G _ 1 * piK H hH 1)`! -/
theorem kneser_products_3_2 {G : Graph V} {A : Graph U} {W : Type} [DecidableEq W]
    {H : Graph W} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hs : 3 ≤ s) (hsk : s ≤ k)
    (hbinom : 4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s)
    (hG : Connected G) (hH : Connected H) (s0 : W) :
    2 * piK (Cart G H) (Cart_connected hG hH) 1 < 3 * (piK G hG 1 * piK H hH 1) ∧
    2 * piK (Strong G H) (sc hG hH) 1 < 3 * (piK G hG 1 * piK H hH 1) := by
  have hbd := kneser_cartesian_product_bound K hord (by omega) hs hbinom hG hH
  have hqtr : 4 * choose (k + s) s ≤ G.order := by
    rw [kneser_order_eq K hord]; exact kneser_deg_quarter_order hs hsk
  have hgp : G.order ≤ piK G hG 1 := by
    have hm : mass A (fun _ => 1) = A.order := by unfold Graph.order mass; rw [total_const, Nat.mul_one]
    obtain ⟨B, hle, hmk⟩ := trim_board A (fun _ => 1) k (by omega)
    obtain ⟨v0, _⟩ := K.full B hle hmk
    exact Nat.le_trans (piRooted_ge_order G hG v0) (piRooted_le_piK G hG v0 1)
  have hhq : H.order ≤ piK H hH 1 :=
    Nat.le_trans (piRooted_ge_order H hH s0) (piRooted_le_piK H hH s0 1)
  have hordH : 1 ≤ H.order := List.length_pos_of_mem (H.complete s0)
  have hordG : 4 ≤ G.order := by
    have := choose_pos (show s ≤ k + s by omega); omega
  have h1 : 2 * (H.order * (G.order - 1)) ≤ 2 * (piK G hG 1 * piK H hH 1) - 2 * H.order := by
    have hmul := Nat.mul_le_mul hhq (show G.order - 1 ≤ piK G hG 1 - 1 by omega)
    have hpe : piK H hH 1 * (piK G hG 1 - 1) + piK H hH 1 = piK G hG 1 * piK H hH 1 := by
      have := (Nat.mul_add (piK H hH 1) (piK G hG 1 - 1) 1).symm
      rw [Nat.mul_one, show piK G hG 1 - 1 + 1 = piK G hG 1 by omega,
          Nat.mul_comm (piK H hH 1) (piK G hG 1)] at this
      exact this
    omega
  have h2 : 2 * (2 * choose (k + s) s * (piK H hH 1 - 1)) ≤ piK G hG 1 * piK H hH 1 - piK G hG 1 := by
    have hmul := Nat.mul_le_mul (show 4 * choose (k + s) s ≤ piK G hG 1 by omega)
      (Nat.le_refl (piK H hH 1 - 1))
    have hL : 2 * (2 * choose (k + s) s * (piK H hH 1 - 1)) =
        (4 * choose (k + s) s) * (piK H hH 1 - 1) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hR : piK G hG 1 * (piK H hH 1 - 1) + piK G hG 1 = piK G hG 1 * piK H hH 1 := by
      have := (Nat.mul_add (piK G hG 1) (piK H hH 1 - 1) 1).symm
      rw [Nat.mul_one, show piK H hH 1 - 1 + 1 = piK H hH 1 by omega] at this; exact this
    omega
  have hP_le : piK G hG 1 ≤ piK G hG 1 * piK H hH 1 := Nat.le_mul_of_pos_right _ (by omega)
  have hH_le : H.order ≤ piK G hG 1 * piK H hH 1 :=
    Nat.le_trans hhq (Nat.le_mul_of_pos_left _ (by omega))
  have hcart : 2 * piK (Cart G H) (Cart_connected hG hH) 1 < 3 * (piK G hG 1 * piK H hH 1) := by
    omega
  have hstr := strong_piK_le_cart hG hH 1
  exact ⟨hcart, by omega⟩

end KneserMultiPebble

/-! ### Part 2: Sharp Diameter-3 & 2-Connected `ecc ≤ 3` Prism Bounds -/

section SharpPrism

open PrismObstruction

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem connected_isOneConnected {G : Graph V} (h : Connected G) (hord : 2 ≤ G.order) :
    IsKConnected G 1 := by
  refine ⟨hord, fun S hS u v hu hv => ?_⟩
  have hS0 : S = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hS0
  obtain ⟨k, hw⟩ := h u v
  clear hu hv
  induction hw with
  | refl x => exact .refl (by simp)
  | step hadj _ ih => exact .step (by simp) hadj ih

/-- **Universal Diameter-3 Prism `9/4` Bound (Rooted, NO 2-Connectivity!):**
    For EVERY connected `G` (`2 ≤ G.order`) with `Short G` (`diam(G) ≤ 3`):
    `4 * piRooted (Cart G K2Graph) _ (r, 0) 1 ≤ max (8 * piRooted G hG r 1) (4 * piRooted G hG r 1 + 5 * G.order + 16)`,
    and in particular `4 * piRooted (Cart G K2Graph) _ (r, 0) 1 ≤ 9 * piRooted G hG r 1 + 16`!
    (Asymptotic ratio **`9/4 = 2.25`**, improving `PrismRatio.any_root`'s `5/2` by a full `1/4`!) -/
theorem diam_three_prism_9_4_rooted {G : Graph V} (hG : Connected G) (hord : 2 ≤ G.order)
    (hshort : Short G) (r : V) :
    4 * piRooted (Cart G K2Graph) (Cart_connected hG edge_connected) (r, 0) 1 ≤
      max (8 * piRooted G hG r 1) (4 * piRooted G hG r 1 + 5 * G.order + 16) ∧
    4 * piRooted (Cart G K2Graph) (Cart_connected hG edge_connected) (r, 0) 1 ≤
      9 * piRooted G hG r 1 + 16 := by
  have h1c := connected_isOneConnected hG hord
  have hpb := PrismRatio.price_bound hG (κ := 1) (by decide) h1c r
  have h2p := rooted_order_bound hG hshort r (t := 2) (by decide)
  have hp := piRooted_ge_order G hG r
  exact ⟨by omega, by omega⟩

/-- **Universal Diameter-3 Prism `9/4` Bound (Global, NO 2-Connectivity!):** -/
theorem diam_three_prism_9_4_global {G : Graph V} (hG : Connected G) (hord : 2 ≤ G.order)
    (hshort : Short G) :
    4 * piK (Cart G K2Graph) (Cart_connected hG edge_connected) 1 ≤
      9 * piK G hG 1 + 16 := by
  let a := Cart_connected hG edge_connected
  by_cases hz : piK (Cart G K2Graph) a 1 = 0
  · rw [hz]; exact Nat.zero_le _
  · obtain ⟨⟨v, i⟩, D, hm, hno⟩ := (piK_spec _ a 1).2 (by omega)
    have hlo : mass (Cart G K2Graph) D < piRooted (Cart G K2Graph) a (v, 0) 1 := by
      by_cases hi : i = 0
      · subst hi; exact piRooted_gt_of_fail _ a _ _ hno
      · have hi1 : i = 1 := by omega
        subst hi1
        let f := PrismRatio.exchange G
        have hbad : ¬ Delivers (Cart G K2Graph) (f.mapBoard D) (v, 0) 1 := by
          intro hw
          have hb := f.symm.map_delivers hw
          have heq : f.symm.mapBoard (f.mapBoard D) = D := by
            funext j; change D (f.invFun (f.toFun j)) = D j; rw [f.left_inv]
          rw [heq] at hb; exact hno hb
        rw [← f.mapBoard_mass D]
        exact piRooted_gt_of_fail _ a _ _ hbad
    have h94 := (diam_three_prism_9_4_rooted hG hord hshort v).2
    have hvp := piRooted_le_piK G hG v 1
    omega

/-- **2-Connected Rooted `ecc ≤ 3` Additive-4 Prism Bound:**
    For EVERY 2-connected `G` with rooted `Within G r` (`ecc_G(r) ≤ 3`) and
    `2 * G.order ≤ piRooted G hG r 1 + 13`:
    `piRooted (Cart G K2Graph) _ (r, 0) 1 ≤ 2 * piRooted G hG r 1 + 4`! -/
theorem ecc_three_two_conn_prism_plus_4 {G : Graph V} (hG : Connected G)
    (hnear : Prepub.Prism.Within G r) (h2c : IsKConnected G 2)
    (hnon : 2 * G.order ≤ piRooted G hG r 1 + 13) :
    piRooted (Cart G K2Graph) (Cart_connected hG edge_connected) (r, 0) 1 ≤
      2 * piRooted G hG r 1 + 4 := by
  have hpb := PrismRatio.price_bound hG (κ := 2) (by decide) h2c r
  have h2p := Prepub.Prism.two_price hG hnear h2c
  have hp := piRooted_ge_order G hG r
  omega

end SharpPrism

end Prepub.KneserProd
