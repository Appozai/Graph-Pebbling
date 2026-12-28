import KneserTargets
import GateCoverSharp

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.GateRow
open scoped Classical

namespace Prepub.KneserClassZero

set_option maxHeartbeats 2500000

/-!
# Quadratic-in-`s` Class-0 Theorem for Connected Kneser Graphs `K(2k + s, k)`

This module proves that the Kneser graph `K(2k + s, k)` is **Class 0**
(`piK G _ 1 = G.order` and `∀ r, piRooted G _ r 1 = G.order`) for **ALL** `s ≥ 3` and **ALL** `k ≥ 1`
satisfying the single binomial inequality
`4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s`
— in particular for **ALL `s ≥ 3` and ALL `k ≤ s^2 + s - 1`** (arbitrarily large diameter `diam ≈ s + 1`,
dramatically extending the `diam ≤ 3` / `k ≤ 2s + 1` frontier of `BridgeClass.lean` to a quadratic
superlinear regime `k ~ 1.44 s^2`).

## Proof Architecture (Zero Mathlib, High-Abstraction Weight-Strategy Sum)
1. **Weak Weight-Strategy Sum (`class_zero_of_constant_sum`)**:
   For ANY graph `G` and root `r`, if a list `L` of valid weak weight strategies (`w r = 0` and
   every `w x ≥ 1` has a neighbor `y` with `y = r ∨ 2 * w x ≤ w y`) has constant positive sum
   `total L (fun w => w x) = M` on all `x ≠ r`, then `HasRootedUpper G r 1 G.order`.
2. **Exact Kneser Gate-Overlap Counting (`kneser_gate_overlap_count`)**:
   On any `KneserSets G A k` with `A.order = 2 * k + s`, for fixed `r ≠ v` with `a = |v ∩ r|`,
   the number of gates `g ∈ N(r)` satisfying `|g ∩ v| = b` equals
   `choose (k - a) b * choose (a + s) (k - b)`.
3. **Closed-Form 6-Case Ladder Strategy (`kneserWeight`)**:
   Summing the closed-form strategy `kneserWeight` over all gates `g ∈ N(r)` cancels every factor
   of `k` and `N_a`, yielding the exact constant `M = D` on every vertex `v ≠ r` whenever
   `3 ≤ s` and `4 * choose M s ≤ choose (M + s) s` (`M = (k - s + 1) / 2`).
4. **Elementary Quadratic Corollary (`quad_implies_binom`)**:
   Proves `3 ≤ s → 2 * M ≤ s * s → 4 * choose M s ≤ choose (M + s) s` directly in `Nat`.
-/

/-! ### Part 0: Zero-Mathlib Binomial Coefficients & List Transpose -/

section BinomialCore

/-- Binomial coefficient `choose n k`, defined directly in zero-Mathlib Lean core. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' => rw [choose_succ_succ, ih (by omega), ih (by omega)]

@[simp] theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih => rw [choose_succ_succ, ih, choose_eq_zero_of_lt (by omega)]

@[simp] theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n' ih => rw [choose_succ_succ, choose_zero_right, ih]; omega

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; decide
  | succ n' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [choose_succ_succ]
      have := ih (k := k') (by omega)
      omega

theorem add_one_mul_choose_eq (n k : Nat) :
    (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => rw [choose_zero_succ, choose_eq_zero_of_lt (by omega)]; simp
  | succ n' ih =>
    cases k with
    | zero => simp [choose_one_right, choose_zero_right]
    | succ k' =>
      have h1 := ih k'
      have h2 := ih (k' + 1)
      rw [choose_succ_succ n' k', choose_succ_succ (n' + 1) (k' + 1),
          Nat.mul_add (n' + 1 + 1), Nat.add_mul (choose (n' + 1) (k' + 1))]
      have h3 : (n' + 1 + 1) * choose n' k' = (n' + 1) * choose n' k' + choose n' k' := by
        rw [Nat.add_mul, Nat.one_mul]
      have h4 : (n' + 1 + 1) * choose n' (k' + 1) =
          (n' + 1) * choose n' (k' + 1) + choose n' (k' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h5 : choose (n' + 1) (k' + 1) * (k' + 1 + 1) =
          choose (n' + 1) (k' + 1) * (k' + 1) + choose (n' + 1) (k' + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h6 : choose n' k' + choose n' (k' + 1) = choose (n' + 1) (k' + 1) := rfl
      omega

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n k = choose n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      by_cases heq : k' = n'
      · subst heq; simp
      · have hk1 : k' ≤ n' := by omega
        have hk2 : k' + 1 ≤ n' := by omega
        have hsub : n' + 1 - (k' + 1) = (n' - (k' + 1)) + 1 := by omega
        have hsub2 : n' - k' = (n' - (k' + 1)) + 1 := by omega
        rw [hsub, choose_succ_succ, choose_succ_succ, ih hk1, ih hk2, hsub2]
        omega

private theorem total_transpose {α β : Type} (L : List α) (M : List β) (f : α → β → Nat) :
    total L (fun a => total M (fun b => f a b)) =
    total M (fun b => total L (fun a => f a b)) := by
  induction L with
  | nil =>
    simp only [total_nil]
    exact (total_zero_of_all_zero (fun _ _ => rfl)).symm
  | cons a rest ih =>
    simp only [total_cons, ih]
    rw [← total_add]

private theorem total_filter_decide {α : Type} (L : List α) (p : α → Prop) [DecidablePred p]
    (f : α → Nat) :
    total (L.filter (fun x => decide (p x))) f = total L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => simp [total_nil]
  | cons x rest ih =>
    by_cases hp : p x
    · simp [hp, total_cons, ih]
    · simp [hp, total_cons, ih]

end BinomialCore

/-! ### Part 1: Weak Weight-Strategy Sum Criterion for Class 0 -/

section WeakWeight

variable {V : Type} [DecidableEq V]

/-- Weak Hurlbert weight strategy rooted at `r`: `w r = 0` and every positive site either
    touches `r` or has a neighbor of at least twice its weight. -/
structure WeakStrategy (G : Graph V) (r : V) (w : Board V) : Prop where
  root : w r = 0
  parent : ∀ x, 1 ≤ w x → ∃ y, G.adj x y ∧ (y = r ∨ 2 * w x ≤ w y)

omit [DecidableEq V] in
/-- Pushing 2 pebbles along `x → y` with `2 * w x ≤ w y` weakly increases `∑ w(v) C(v)`. -/
private theorem wt_step_le {G : Graph V} {w C B : Board V} {x y : V}
    (ha : B x + 2 = C x) (hb : B y = C y + 1) (ho : ∀ v, v ≠ x → v ≠ y → B v = C v)
    (hne : x ≠ y) (hle : 2 * w x ≤ w y) :
    mass G (fun v => w v * C v) ≤ mass G (fun v => w v * B v) := by
  classical
  have hle_pt : leBoard (addBoard (fun v => w v * C v) (single y (2 * w x)))
      (addBoard (fun v => w v * B v) (single x (2 * w x))) := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      simp only [addBoard, single, hne, ↓reduceIte, Nat.add_zero]
      rw [← ha, Nat.mul_add, Nat.mul_comm (w v) 2]
      exact Nat.le_refl _
    · by_cases hvy : v = y
      · subst hvy
        simp only [addBoard, single, hvx, ↓reduceIte, Nat.add_zero, hb, Nat.mul_add, Nat.mul_one]
        omega
      · simp only [addBoard, single, hvx, hvy, ↓reduceIte, Nat.add_zero, ho v hvx hvy]
        exact Nat.le_refl _
  have hm := mass_mono G hle_pt
  rw [mass_add, mass_add, mass_single, mass_single] at hm
  omega

/-- **Weak Weight-Function Lemma:**
    For any weak weight strategy `w` rooted at `r` and any losing board `C` at `r`,
    `∑_v w(v) C(v) ≤ ∑_v w(v)`. -/
theorem weakStrategy_bound {G : Graph V} {r : V} {w : Board V}
    (hs : WeakStrategy G r w) {C : Board V} (hfail : ¬ Solves G C r) :
    mass G (fun v => w v * C v) ≤ mass G w := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases hex : ∃ x, 1 ≤ w x ∧ 2 ≤ C x
    · obtain ⟨x, hwx, h2x⟩ := hex
      obtain ⟨y, hadj, hpar⟩ := hs.parent x hwx
      have hne : x ≠ y := fun eq => G.irrefl y (eq ▸ hadj)
      let B : Board V := fun v => if v = x then C x - 2 else if v = y then C y + 1 else C v
      have ha : B x + 2 = C x := by simp only [B, ↓reduceIte]; omega
      have hb : B y = C y + 1 := by simp [B, Ne.symm hne]
      have ho : ∀ v, v ≠ x → v ≠ y → B v = C v := fun v hx hy => by simp [B, hx, hy]
      have hst : Step G C B := ⟨x, y, hadj, h2x, ha, hb, ho⟩
      have hfailB : ¬ Solves G B r := fun ⟨F, hrc, hFr⟩ => hfail ⟨F, reach_head hst hrc, hFr⟩
      have hyr : y ≠ r := fun eq => hfailB ⟨B, .refl B, by rw [← eq, hb]; omega⟩
      have h2w : 2 * w x ≤ w y := hpar.resolve_left hyr
      have hms := step_mass G hst
      have hih := ih (mass G B) (by omega) hfailB rfl
      exact Nat.le_trans (wt_step_le ha hb ho hne h2w) hih
    · apply mass_mono G; intro v
      by_cases hw0 : w v = 0
      · simp [hw0]
      · have hle1 : C v ≤ 1 := Nat.le_of_not_gt fun h2 => hex ⟨v, by omega, h2⟩
        simpa [Nat.mul_one] using Nat.mul_le_mul_left (w v) hle1

/-- **Constant-Sum Class-0 Criterion:**
    If a list `L` of weak weight strategies rooted at `r` sums to a positive constant `M`
    on every vertex `x ≠ r`, then `HasRootedUpper G r 1 G.order`. -/
theorem class_zero_of_constant_sum {G : Graph V} {r : V} (L : List (Board V)) (M : Nat)
    (hM : 1 ≤ M) (hstrat : ∀ w ∈ L, WeakStrategy G r w)
    (hconst : ∀ x, x ≠ r → total L (fun w => w x) = M) :
    HasRootedUpper G r 1 G.order := by
  intro C hC
  apply Classical.byContradiction; intro hfail
  have hCr : C r = 0 := by
    by_cases h0 : C r = 0
    · exact h0
    · exact False.elim (hfail ⟨C, .refl C, by omega⟩)
  have hsum : total L (fun w => mass G (fun x => w x * C x)) ≤ total L (fun w => mass G w) :=
    total_le_total (fun w hw => weakStrategy_bound (hstrat w hw) hfail)
  have hL_eq : total L (fun w => mass G (fun x => w x * C x)) = M * mass G C := by
    unfold mass
    rw [total_transpose L G.verts (fun w x => w x * C x), ← total_scale_left]
    apply total_congr; intro x _
    by_cases hxr : x = r
    · subst hxr
      simp only [hCr, Nat.mul_zero]
      exact total_zero_of_all_zero (fun _ _ => rfl)
    · have hfac : total L (fun w => w x * C x) = total L (fun w => w x) * C x := by
        have h1 : total L (fun w => C x * w x) = C x * total L (fun w => w x) :=
          total_scale_left L (C x) (fun w => w x)
        rw [Nat.mul_comm, ← h1]
        apply total_congr; intro w _; exact Nat.mul_comm _ _
      rw [hfac, hconst x hxr]
  have hR_eq : total L (fun w => mass G w) + M = M * G.order := by
    unfold mass Graph.order
    rw [total_transpose L G.verts (fun w x => w x)]
    have h1 : total G.verts (fun x => if x = r then M else 0) = M := by
      have hm := mass_single G r M; unfold mass single at hm; exact hm
    have htot : total G.verts (fun x => total L (fun w => w x)) + M =
        total G.verts (fun x => total L (fun w => w x) + if x = r then M else 0) := by
      rw [total_add, h1]
    rw [htot, Nat.mul_comm, ← total_const]
    apply total_congr; intro x _
    by_cases hxr : x = r
    · subst hxr
      have hz : total L (fun w => w x) = 0 :=
        total_zero_of_all_zero (fun w hw => (hstrat w hw).root)
      simp [hz]
    · simp [hxr, hconst x hxr]
  have hmul : M * G.order ≤ M * mass G C := Nat.mul_le_mul_left M hC
  omega

end WeakWeight

/-! ### Part 2: Exact Subset & Kneser Gate-Overlap Counting -/

section Subboards

variable {U : Type} [DecidableEq U]

/-- Canonical list of all 0/1 boards supported on `L` with sum `m`. -/
def subboards : List U → Nat → List (Board U)
  | [], 0 => [fun _ => 0]
  | [], _ + 1 => []
  | _ :: _, 0 => [fun _ => 0]
  | u :: rest, m + 1 =>
    subboards rest (m + 1) ++ (subboards rest m).map (fun B => addBoard (single u 1) B)

theorem subboards_length (L : List U) (m : Nat) :
    (subboards L m).length = choose L.length m := by
  induction L generalizing m with
  | nil =>
    cases m with
    | zero => rfl
    | succ k => rfl
  | cons u rest ih =>
    cases m with
    | zero => simp [subboards]
    | succ k =>
      simp only [subboards, List.length_append, List.length_map, ih, List.length_cons, choose_succ_succ]
      omega

theorem mem_subboards_iff {L : List U} (hnd : L.Nodup) {m : Nat} {B : Board U} :
    B ∈ subboards L m ↔ (∀ x, B x ≤ 1) ∧ (∀ x, x ∉ L → B x = 0) ∧ total L B = m := by
  induction L generalizing m B with
  | nil =>
    cases m with
    | zero =>
      simp only [subboards, List.mem_singleton, List.not_mem_nil, not_false_eq_true, forall_const,
        total_nil, and_true]
      constructor
      · rintro rfl; exact ⟨fun _ => Nat.zero_le 1, fun _ => rfl⟩
      · rintro ⟨_, hz⟩; funext x; exact hz x
    | succ k =>
      simp only [subboards, List.not_mem_nil, total_nil, false_iff]
      rintro ⟨_, _, h0⟩; omega
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    cases m with
    | zero =>
      simp only [subboards, List.mem_singleton, total_cons]
      constructor
      · rintro rfl
        exact ⟨fun _ => Nat.zero_le 1, fun _ _ => rfl, by
          dsimp only
          have : total rest (fun _ => 0) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
          omega⟩
      · rintro ⟨_, hout, htot⟩
        funext x
        by_cases hxu : x = u
        · subst hxu; omega
        · by_cases hxr : x ∈ rest
          · have hle := le_total_of_mem (f := B) hxr; omega
          · exact hout x (by simp [hxu, hxr])
    | succ k =>
      simp only [subboards, List.mem_append, List.mem_map]
      constructor
      · rintro (hmem | ⟨B', hB', rfl⟩)
        · obtain ⟨hbit, hout, htot⟩ := (ih hnd.2).mp hmem
          have hBu : B u = 0 := hout u hnd.1
          refine ⟨hbit, ?_, ?_⟩
          · intro x hx; apply hout x; intro hr; exact hx (List.mem_cons_of_mem u hr)
          · simp only [total_cons, hBu, Nat.zero_add, htot]
        · obtain ⟨hbit, hout, htot⟩ := (ih hnd.2).mp hB'
          have hB'u : B' u = 0 := hout u hnd.1
          refine ⟨?_, ?_, ?_⟩
          · intro x; by_cases hxu : x = u
            · subst hxu; simp [addBoard, single, hB'u]
            · simp [addBoard, single, hxu, hbit x]
          · intro x hx
            have hxu : x ≠ u := fun eq => hx (eq ▸ List.mem_cons_self)
            have hxr : x ∉ rest := fun hr => hx (List.mem_cons_of_mem u hr)
            simp [addBoard, single, hxu, hout x hxr]
          · simp only [total_cons]
            have hhead : addBoard (single u 1) B' u = 1 := by
              simp [addBoard, single, hB'u]
            have hrest : total rest (addBoard (single u 1) B') = total rest B' := by
              apply total_congr; intro x hx
              have hxu : x ≠ u := fun eq => hnd.1 (eq ▸ hx)
              simp [addBoard, single, hxu]
            rw [hhead, hrest, htot]; omega
      · rintro ⟨hbit, hout, htot⟩
        rw [total_cons] at htot
        by_cases hBu : B u = 0
        · left
          apply (ih hnd.2).mpr
          refine ⟨hbit, ?_, by omega⟩
          intro x hxr
          by_cases hxu : x = u
          · subst hxu; exact hBu
          · exact hout x (by simp [hxu, hxr])
        · right
          have hBu1 : B u = 1 := by have := hbit u; omega
          let B' : Board U := fun x => if x = u then 0 else B x
          refine ⟨B', (ih hnd.2).mpr ⟨?_, ?_, ?_⟩, ?_⟩
          · intro x; by_cases hxu : x = u
            · simp [B', hxu]
            · simp [B', hxu, hbit x]
          · intro x hxr; by_cases hxu : x = u
            · simp [B', hxu]
            · simp [B', hxu, hout x (by simp [hxu, hxr])]
          · have hrest : total rest B' = total rest B := by
              apply total_congr; intro x hx
              have hxu : x ≠ u := fun eq => hnd.1 (eq ▸ hx)
              simp [B', hxu]
            rw [hrest]; omega
          · funext x; by_cases hxu : x = u
            · subst hxu; simp [addBoard, single, B', hBu1]
            · simp [addBoard, single, B', hxu]

private theorem nodup_map_inj' {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    obtain ⟨b, hbr, hfb⟩ := List.mem_map.mp hm
    exact hnd.1 ((hinj b a hfb) ▸ hbr)

theorem subboards_nodup {L : List U} (hnd : L.Nodup) (m : Nat) :
    (subboards L m).Nodup := by
  induction L generalizing m with
  | nil =>
    cases m <;> simp [subboards]
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    cases m with
    | zero => simp [subboards]
    | succ k =>
      simp only [subboards]
      refine List.nodup_append.mpr ⟨ih hnd.2 (k + 1), ?_, ?_⟩
      · apply nodup_map_inj' _ (ih hnd.2 k)
        intro A B heq
        funext x
        have hfx := congrFun heq x
        simp only [addBoard, single] at hfx
        by_cases hxu : x = u
        · subst hxu; simp only [↓reduceIte] at hfx; omega
        · simp only [hxu, ↓reduceIte, Nat.zero_add] at hfx; exact hfx
      · intro A hA B hB heq
        subst heq
        obtain ⟨_, houtA, _⟩ := (mem_subboards_iff hnd.2).mp hA
        obtain ⟨B', hB', hAB⟩ := List.mem_map.mp hB
        have hAu : A u = 0 := houtA u hnd.1
        have hBu := congrFun hAB u
        simp only [addBoard, single, ↓reduceIte] at hBu
        omega

private theorem nodup_length_le_of_inj {α β : Type} (L1 : List α) (L2 : List β)
    (hnd1 : L1.Nodup) (f : α → β)
    (hinj : ∀ a1 ∈ L1, ∀ a2 ∈ L1, f a1 = f a2 → a1 = a2)
    (himg : ∀ a ∈ L1, f a ∈ L2) : L1.length ≤ L2.length := by
  classical
  induction L1 generalizing L2 with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : f a ∈ L2 := himg a (by simp)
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
        have hxa := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self) eq
        exact hxa ▸ hx)
    simp only [List.length_cons]
    omega

/-- **Exact Kneser Gate-Overlap Counting Theorem:**
    On `KneserSets G A k` with `A.order = 2 * k + s`, for any `r, v` with `a = |v ∩ r|`,
    the number of gates `g ∈ N(r)` with `|g ∩ v| = b` equals
    `choose (k - a) b * choose (a + s) (k - b)`. -/
theorem kneser_gate_overlap_count {V : Type} [DecidableEq V] {G : Graph V} {A : Graph U}
    {k s : Nat} (K : KneserSets G A k) (hord : A.order = 2 * k + s)
    (r v : V) (b : Nat) :
    let a := total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0)
    (G.verts.filter (fun g => decide (G.adj g r ∧
      total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b))).length =
    choose (k - a) b * choose (a + s) (k - b) := by
  classical
  intro a
  let L1 : List U := A.verts.filter (fun u => decide (K.set r u = 0 ∧ K.set v u = 1))
  let L2 : List U := A.verts.filter (fun u => decide (K.set r u = 0 ∧ K.set v u = 0))
  have hnd1 : L1.Nodup := A.nodup.filter _
  have hnd2 : L2.Nodup := A.nodup.filter _
  have hdisj : ∀ u ∈ L1, u ∉ L2 := by
    intro u h1 h2
    simp only [L1, List.mem_filter, decide_eq_true_eq] at h1
    simp only [L2, List.mem_filter, decide_eq_true_eq] at h2
    omega
  have ha_le : a ≤ k := by
    have hle : a ≤ mass A (K.set v) := by
      unfold a mass; apply total_le_total; intro u _; split <;> omega
    have hkv := K.size v; omega
  have hlen1 : L1.length = k - a := by
    have hsum : a + L1.length = mass A (K.set v) := by
      unfold a L1 mass
      rw [filter_len_eq_total_prop, ← total_add]
      apply total_congr; intro u _
      have hr := K.bit r u; have hv := K.bit v u
      by_cases hv1 : K.set v u = 1 <;> by_cases hr1 : K.set r u = 1 <;> simp [hv1, hr1] <;> omega
    have hkv := K.size v
    omega
  have hlen2 : L2.length = a + s := by
    have hsum : L1.length + L2.length + mass A (K.set r) = A.order := by
      unfold L1 L2 mass Graph.order
      rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
      rw [← total_add, ← total_add, ← Nat.mul_one A.verts.length, ← total_const]
      apply total_congr; intro u _
      have hr := K.bit r u; have hv := K.bit v u
      by_cases hr0 : K.set r u = 0 <;> by_cases hv0 : K.set v u = 0 <;> simp [hr0, hv0] <;> omega
    have hkr := K.size r
    omega
  -- Construct the exact list of combined boards `P` of length `choose L1.length b * choose L2.length (k - b)`
  let S1 := subboards L1 b
  let S2 := subboards L2 (k - b)
  let P : List (Board U) := S1.flatMap (fun B1 => S2.map (fun B2 => addBoard B1 B2))
  have hPlen : P.length = choose (k - a) b * choose (a + s) (k - b) := by
    have hflat : ∀ (xs : List (Board U)),
        (xs.flatMap (fun B1 => S2.map (fun B2 => addBoard B1 B2))).length = xs.length * S2.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
          Nat.succ_mul]
        omega
    rw [hflat S1, subboards_length, subboards_length, hlen1, hlen2]
  have hPnd : P.Nodup := by
    have hndS1 : S1.Nodup := subboards_nodup hnd1 b
    have hndS2 : S2.Nodup := subboards_nodup hnd2 (k - b)
    have hrec : ∀ (xs : List (Board U)), xs.Nodup → (∀ B1 ∈ xs, B1 ∈ S1) →
        (xs.flatMap (fun B1 => S2.map (fun B2 => addBoard B1 B2))).Nodup := by
      intro xs hxnd hxsub
      induction xs with
      | nil => simp
      | cons B1 rest ih =>
        rw [List.nodup_cons] at hxnd
        simp only [List.flatMap_cons]
        have hB1 := (mem_subboards_iff hnd1).mp (hxsub B1 (by simp))
        refine List.nodup_append.mpr ⟨?_, ih hxnd.2 (fun z hz => hxsub z (by simp [hz])), ?_⟩
        · apply nodup_map_inj' _ hndS2
          intro A2 C2 heq
          funext u
          have hu := congrFun heq u
          simp only [addBoard] at hu; omega
        · intro X hX Y hY heq
          subst heq
          obtain ⟨A2, hA2, rfl⟩ := List.mem_map.mp hX
          obtain ⟨C1, hC1r, hYC1⟩ := List.mem_flatMap.mp hY
          obtain ⟨C2, hC2, hEq⟩ := List.mem_map.mp hYC1
          have hC1 := (mem_subboards_iff hnd1).mp (hxsub C1 (by simp [hC1r]))
          have hA2p := (mem_subboards_iff hnd2).mp hA2
          have hC2p := (mem_subboards_iff hnd2).mp hC2
          have hB1C1 : B1 = C1 := by
            funext u
            by_cases hu1 : u ∈ L1
            · have hu2 : u ∉ L2 := hdisj u hu1
              have hfx := congrFun hEq u
              simp only [addBoard, hA2p.2.1 u hu2, hC2p.2.1 u hu2, Nat.add_zero] at hfx
              exact hfx.symm
            · rw [hB1.2.1 u hu1, hC1.2.1 u hu1]
          exact hxnd.1 (hB1C1 ▸ hC1r)
    exact hrec S1 hndS1 (fun _ h => h)
  -- Characterize membership in `P` vs membership in `G_filt`
  let Gf := G.verts.filter (fun g => decide (G.adj g r ∧
    total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b))
  have hGf_nd : Gf.Nodup := G.nodup.filter _
  -- Forward map `Gf → P` via `K.set`
  have hfwd : ∀ g ∈ Gf, K.set g ∈ P := by
    intro g hg
    simp only [Gf, List.mem_filter, decide_eq_true_eq] at hg
    obtain ⟨_, hadj, hov⟩ := hg
    have hdisj_gr : ∀ u, K.set g u = 0 ∨ K.set r u = 0 := (K.edge g r).mp hadj
    let B1 : Board U := fun u => if u ∈ L1 then K.set g u else 0
    let B2 : Board U := fun u => if u ∈ L2 then K.set g u else 0
    have hsplit : K.set g = addBoard B1 B2 := by
      funext u
      by_cases hu1 : u ∈ L1
      · simp [addBoard, B1, B2, hu1, hdisj u hu1]
      · by_cases hu2 : u ∈ L2
        · simp [addBoard, B1, B2, hu1, hu2]
        · simp only [addBoard, B1, B2, hu1, hu2, ↓reduceIte, Nat.add_zero]
          have hr_or := hdisj_gr u
          rcases hr_or with hg0 | hr0
          · exact hg0
          · have hv := K.bit v u
            by_cases hv1 : K.set v u = 1
            · exact False.elim (hu1 (by simp [L1, A.complete u, hr0, hv1]))
            · exact False.elim (hu2 (by simp [L2, A.complete u, hr0, show K.set v u = 0 by omega]))
    have htot1 : total L1 B1 = b := by
      have heq1 : total L1 B1 = total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) := by
        unfold L1
        rw [total_filter_decide]
        apply total_congr; intro u _
        have hgu := K.bit g u
        by_cases hc : K.set r u = 0 ∧ K.set v u = 1
        · have huL1 : u ∈ L1 := by simp [L1, A.complete u, hc]
          by_cases hg1 : K.set g u = 1 <;> simp [B1, huL1, hc, hg1] <;> omega
        · rcases hdisj_gr u with hg0 | hr0
          · simp [hc, hg0]
          · have hv_ne : K.set v u ≠ 1 := fun h => hc ⟨hr0, h⟩
            simp [hv_ne]
      rw [heq1, hov]
    have htot2 : total L2 B2 = k - b := by
      have htot_all : total L1 B1 + total L2 B2 = mass A (K.set g) := by
        have h1 : total L1 B1 = total A.verts B1 := by
          unfold L1; rw [total_filter_decide]
          apply total_congr; intro u _
          by_cases hc : K.set r u = 0 ∧ K.set v u = 1
          · simp [hc]
          · have hnot : u ∉ L1 := by simp [L1, hc]
            simp [hc, B1, hnot]
        have h2 : total L2 B2 = total A.verts B2 := by
          unfold L2; rw [total_filter_decide]
          apply total_congr; intro u _
          by_cases hc : K.set r u = 0 ∧ K.set v u = 0
          · simp [hc]
          · have hnot : u ∉ L2 := by simp [L2, hc]
            simp [hc, B2, hnot]
        rw [h1, h2, ← total_add]
        unfold mass
        rw [hsplit]; rfl
      have hkg := K.size g
      omega
    have hB1_mem : B1 ∈ S1 := (mem_subboards_iff hnd1).mpr
      ⟨fun u => by by_cases h : u ∈ L1 <;> simp [B1, h, K.bit g u],
       fun u hu => by simp [B1, hu], htot1⟩
    have hB2_mem : B2 ∈ S2 := (mem_subboards_iff hnd2).mpr
      ⟨fun u => by by_cases h : u ∈ L2 <;> simp [B2, h, K.bit g u],
       fun u hu => by simp [B2, hu], htot2⟩
    rw [hsplit]
    exact List.mem_flatMap.mpr ⟨B1, hB1_mem, List.mem_map.mpr ⟨B2, hB2_mem, rfl⟩⟩
  -- Backward map `P → Gf` (assuming `b ≤ k`; if `k < b` both sides are `0`!)
  by_cases hbk : b ≤ k
  · have hP_valid : ∀ B ∈ P, ∃ g ∈ Gf, K.set g = B := by
      intro B hB
      obtain ⟨B1, hB1, hB2ex⟩ := List.mem_flatMap.mp hB
      obtain ⟨B2, hB2, rfl⟩ := List.mem_map.mp hB2ex
      obtain ⟨hbit1, hout1, htot1⟩ := (mem_subboards_iff hnd1).mp hB1
      obtain ⟨hbit2, hout2, htot2⟩ := (mem_subboards_iff hnd2).mp hB2
      have hbit : ∀ u, addBoard B1 B2 u ≤ 1 := by
        intro u; simp only [addBoard]
        by_cases hu1 : u ∈ L1
        · rw [hout2 u (hdisj u hu1)]; have := hbit1 u; omega
        · rw [hout1 u hu1]; have := hbit2 u; omega
      have hmass1 : mass A B1 = b := by
        rw [← htot1]; unfold mass L1; rw [total_filter_decide]
        apply total_congr; intro u _
        by_cases hc : K.set r u = 0 ∧ K.set v u = 1
        · simp [hc]
        · have hnot : u ∉ L1 := by simp [L1, hc]
          simp [hc, hout1 u hnot]
      have hmass2 : mass A B2 = k - b := by
        rw [← htot2]; unfold mass L2; rw [total_filter_decide]
        apply total_congr; intro u _
        by_cases hc : K.set r u = 0 ∧ K.set v u = 0
        · simp [hc]
        · have hnot : u ∉ L2 := by simp [L2, hc]
          simp [hc, hout2 u hnot]
      have hmass : mass A (addBoard B1 B2) = k := by
        rw [mass_add, hmass1, hmass2]; omega
      obtain ⟨g, hge⟩ := K.full (addBoard B1 B2) hbit hmass
      have hadj : G.adj g r := (K.edge g r).mpr fun u => by
        by_cases hr0 : K.set r u = 0
        · exact .inr hr0
        · left; rw [hge]; simp only [addBoard]
          have h1 : u ∉ L1 := by simp [L1, hr0]
          have h2 : u ∉ L2 := by simp [L2, hr0]
          rw [hout1 u h1, hout2 u h2]
      have hov : total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b := by
        rw [← hmass1]; unfold mass
        apply total_congr; intro u _
        have hgu : K.set g u = B1 u + B2 u := by rw [hge]; rfl
        by_cases hu1 : u ∈ L1
        · have hv1 : K.set v u = 1 := (of_decide_eq_true (List.mem_filter.mp hu1).2).2
          have hB2 := hout2 u (hdisj u hu1)
          have hb1 := hbit1 u
          by_cases h1 : B1 u = 1 <;> simp [hgu, hB2, hv1, h1] <;> omega
        · have hB1 := hout1 u hu1
          by_cases hu2 : u ∈ L2
          · have hv0 : K.set v u = 0 := (of_decide_eq_true (List.mem_filter.mp hu2).2).2
            simp [hgu, hB1, hv0]
          · have hB2 := hout2 u hu2
            simp [hgu, hB1, hB2]
      refine ⟨g, ?_, hge⟩
      simp only [Gf, List.mem_filter, decide_eq_true_eq]
      exact ⟨G.complete g, hadj, hov⟩
    have hle1 : Gf.length ≤ P.length :=
      nodup_length_le_of_inj Gf P hGf_nd K.set (fun _ _ _ _ eq => K.inj _ _ eq) hfwd
    let inv : Board U → V := fun B => if h : B ∈ P then Classical.choose (hP_valid B h) else r
    have hle2 : P.length ≤ Gf.length := by
      apply nodup_length_le_of_inj P Gf hPnd inv
      · intro B1 h1 B2 h2 heq
        have hinv1 := Classical.choose_spec (hP_valid B1 h1)
        have hinv2 := Classical.choose_spec (hP_valid B2 h2)
        have hce : Classical.choose (hP_valid B1 h1) = Classical.choose (hP_valid B2 h2) := by
          simpa [inv, h1, h2] using heq
        rw [← hinv1.2, ← hinv2.2, hce]
      · intro B hB
        simpa [inv, hB] using (Classical.choose_spec (hP_valid B hB)).1
    show Gf.length = choose (k - a) b * choose (a + s) (k - b)
    rw [← hPlen]; omega
  · have hch0 : choose (k - a) b = 0 := choose_eq_zero_of_lt (by omega)
    show Gf.length = choose (k - a) b * choose (a + s) (k - b)
    rw [hch0, Nat.zero_mul]
    have hempty : Gf = [] := by
      cases hgf : Gf with
      | nil => rfl
      | cons g rest =>
        have hmem : g ∈ Gf := by rw [hgf]; simp
        simp only [Gf, List.mem_filter, decide_eq_true_eq] at hmem
        have hle_k : total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) ≤ mass A (K.set g) := by
          unfold mass
          apply total_le_total; intro u _; split <;> omega
        have hkg := K.size g
        omega
    rw [hempty]; rfl

end Subboards

/-! ### Part 3: Binomial Identities & Quadratic-in-`s` Threshold -/

/-- Exact binomial absorption identity `s * C(n + 1, s) = (n + 1) * C(n, s - 1)`. -/
theorem mul_choose_succ_eq (n s : Nat) (hs : 1 ≤ s) :
    s * choose (n + 1) s = (n + 1) * choose n (s - 1) := by
  cases s with
  | zero => omega
  | succ m =>
    have h := add_one_mul_choose_eq n m
    simpa [Nat.mul_comm] using h.symm

/-- Monotonicity of `C(n, s)` in `n`. -/
theorem choose_mono_left {a b s : Nat} (h : a ≤ b) : choose a s ≤ choose b s := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases s with
    | zero => simp
    | succ k => rw [choose_succ_succ]; omega

/-- Decreasing ratio `C(a + s, s) / C(a, s)`: if `a ≤ b`, then `C(b + s, s) * C(a, s) ≤ C(a + s, s) * C(b, s)`. -/
theorem choose_shift_ratio_anti (s : Nat) {a b : Nat} (hab : a ≤ b) :
    choose (b + s) s * choose a s ≤ choose (a + s) s * choose b s := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    -- Show `C(m+1+s, s) * C(m, s) ≤ C(m+s, s) * C(m+1, s)`!
    have hstep : choose (m + 1 + s) s * choose m s ≤
        choose (m + s) s * choose (m + 1) s := by
      by_cases hms : m < s
      · rw [choose_eq_zero_of_lt hms, Nat.mul_zero]; exact Nat.zero_le _
      · have h1 : (m + 1) * choose (m + s) s = (m + 1 + s - s) * choose (m + s) s := by congr 1; omega
        -- Use `(m + 1 - s) * C(m + 1, s) = (m + 1) * C(m, s)` and `(m + 1) * C(m + 1 + s, s) = (m + 1 + s) * C(m + s, s)`!
        have hA : choose (m + 1) s * (m + 1 - s) = (m + 1) * choose m s := by
          -- Prove `(n + 1 - s) * C(n + 1, s) = (n + 1) * C(n, s)` directly via `add_one_mul_choose_eq`
          have hrec : ∀ n r, r ≤ n → (n + 1 - r) * choose (n + 1) r = (n + 1) * choose n r := by
            intro n r hr
            induction n generalizing r with
            | zero =>
              have hr0 : r = 0 := by omega
              subst hr0; simp
            | succ n' ihn =>
              cases r with
              | zero => simp
              | succ r' =>
                have h1' := add_one_mul_choose_eq (n' + 1) r'
                have h2' := add_one_mul_choose_eq n' r'
                -- and `(r'+1) * (n'+2) * C(n'+1, r'+1) = (n'+2) * (n'+1) * C(n', r')`!
                have hih := ihn r' (by omega)
                have hmul1 : (r' + 1) * ((n' + 1 + 1 - (r' + 1)) * choose (n' + 1 + 1) (r' + 1)) =
                    (n' + 1 + 1 - (r' + 1)) * ((n' + 1 + 1) * choose (n' + 1) r') := by
                  rw [Nat.mul_left_comm, Nat.mul_comm (r' + 1), ← h1']
                have hmul2 : (r' + 1) * ((n' + 1 + 1) * choose (n' + 1) (r' + 1)) =
                    (n' + 1 + 1) * ((n' + 1) * choose n' r') := by
                  rw [Nat.mul_left_comm, Nat.mul_comm (r' + 1), ← h2']
                have hmid : (n' + 1 + 1 - (r' + 1)) * choose (n' + 1) r' =
                    (n' + 1) * choose n' r' := by
                  have : n' + 1 + 1 - (r' + 1) = n' + 1 - r' := by omega
                  rw [this]; exact hih
                have heq : (r' + 1) * ((n' + 1 + 1 - (r' + 1)) * choose (n' + 1 + 1) (r' + 1)) =
                    (r' + 1) * ((n' + 1 + 1) * choose (n' + 1) (r' + 1)) := by
                  rw [hmul1, hmul2, Nat.mul_left_comm, hmid]
                exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r') heq
          rw [Nat.mul_comm]; exact hrec m s (by omega)
        have hB : (m + 1) * choose (m + 1 + s) s = (m + 1 + s) * choose (m + s) s := by
          have hrec : ∀ n r, r ≤ n → (n + 1 - r) * choose (n + 1) r = (n + 1) * choose n r := by
            intro n r hr
            induction n generalizing r with
            | zero =>
              have hr0 : r = 0 := by omega
              subst hr0; simp
            | succ n' ihn =>
              cases r with
              | zero => simp
              | succ r' =>
                have h1' := add_one_mul_choose_eq (n' + 1) r'
                have h2' := add_one_mul_choose_eq n' r'
                have hih := ihn r' (by omega)
                have hmul1 : (r' + 1) * ((n' + 1 + 1 - (r' + 1)) * choose (n' + 1 + 1) (r' + 1)) =
                    (n' + 1 + 1 - (r' + 1)) * ((n' + 1 + 1) * choose (n' + 1) r') := by
                  rw [Nat.mul_left_comm, Nat.mul_comm (r' + 1), ← h1']
                have hmul2 : (r' + 1) * ((n' + 1 + 1) * choose (n' + 1) (r' + 1)) =
                    (n' + 1 + 1) * ((n' + 1) * choose n' r') := by
                  rw [Nat.mul_left_comm, Nat.mul_comm (r' + 1), ← h2']
                have hmid : (n' + 1 + 1 - (r' + 1)) * choose (n' + 1) r' =
                    (n' + 1) * choose n' r' := by
                  have : n' + 1 + 1 - (r' + 1) = n' + 1 - r' := by omega
                  rw [this]; exact hih
                have heq : (r' + 1) * ((n' + 1 + 1 - (r' + 1)) * choose (n' + 1 + 1) (r' + 1)) =
                    (r' + 1) * ((n' + 1 + 1) * choose (n' + 1) (r' + 1)) := by
                  rw [hmul1, hmul2, Nat.mul_left_comm, hmid]
                exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r') heq
          have h := hrec (m + s) s (by omega)
          have h1' : m + s + 1 - s = m + 1 := by omega
          have h2' : m + s + 1 = m + 1 + s := by omega
          rw [h1', h2'] at h; exact h
        -- Now multiply target by `(m + 1) * (m + 1)`:
        -- `(m+1)^2 * C(m+1+s, s) * C(m, s) = (m+1+s) * (m+1-s) * C(m+s, s) * C(m+1, s)`
        -- and `(m+1+s) * (m+1-s) = (m+1)^2 - s^2 <= (m+1)^2`.
        have hLHS : (m + 1) * ((m + 1) * (choose (m + 1 + s) s * choose m s)) =
            ((m + 1 + s) * (m + 1 - s)) * (choose (m + s) s * choose (m + 1) s) := by
          have e1 : (m + 1) * (choose (m + 1 + s) s * choose m s) =
              ((m + 1) * choose (m + 1 + s) s) * choose m s := (Nat.mul_assoc ..).symm
          rw [e1, hB]
          have e2 : (m + 1) * ((m + 1 + s) * choose (m + s) s * choose m s) =
              (m + 1 + s) * (choose (m + s) s * ((m + 1) * choose m s)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (m + 1) (m + 1 + s), Nat.mul_left_comm (m + 1) (choose (m + s) s)]
          rw [e2, ← hA]
          rw [Nat.mul_comm (choose (m + 1) s) (m + 1 - s),
              Nat.mul_left_comm (choose (m + s) s) (m + 1 - s),
              ← Nat.mul_assoc (m + 1 + s)]
        have hsq : (m + 1 + s) * (m + 1 - s) ≤ (m + 1) * (m + 1) := by
          have hle : s ≤ m + 1 := by omega
          have hexp : (m + 1 + s) * (m + 1 - s) + s * s = (m + 1) * (m + 1) := by
            rw [Nat.add_mul, Nat.mul_sub, Nat.mul_sub, Nat.mul_comm s (m + 1)]
            have h1' : s * s ≤ (m + 1) * s := Nat.mul_le_mul_right s hle
            have h2' : (m + 1) * s ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left (m + 1) hle
            omega
          omega
        have htot : (m + 1) * ((m + 1) * (choose (m + 1 + s) s * choose m s)) ≤
            (m + 1) * ((m + 1) * (choose (m + s) s * choose (m + 1) s)) := by
          rw [hLHS, ← Nat.mul_assoc (m + 1) (m + 1)]
          exact Nat.mul_le_mul_right _ hsq
        exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left htot (Nat.succ_pos m)) (Nat.succ_pos m)
    -- Combine `ih` and `hstep`:
    by_cases hms : m < s
    · have ham : a ≤ m := hm
      have ha_lt : a < s := by omega
      rw [choose_eq_zero_of_lt ha_lt, Nat.mul_zero]; exact Nat.zero_le _
    · have hpos : 0 < choose m s := choose_pos (by omega)
      have h1 : choose (m + 1 + s) s * choose a s * choose m s =
          (choose (m + 1 + s) s * choose m s) * choose a s := by
        rw [Nat.mul_assoc, Nat.mul_comm (choose a s), ← Nat.mul_assoc]
      have h2 := Nat.mul_le_mul_right (choose a s) hstep
      have h3 : choose (m + s) s * choose (m + 1) s * choose a s =
          (choose (m + s) s * choose a s) * choose (m + 1) s := by
        rw [Nat.mul_assoc, Nat.mul_comm (choose (m + 1) s), ← Nat.mul_assoc]
      have h4 := Nat.mul_le_mul_right (choose (m + 1) s) ih
      have h5 : choose (a + s) s * choose m s * choose (m + 1) s =
          choose (a + s) s * choose (m + 1) s * choose m s := by
        rw [Nat.mul_assoc, Nat.mul_comm (choose m s), ← Nat.mul_assoc]
      have htot : (choose (m + 1 + s) s * choose a s) * choose m s ≤
          (choose (a + s) s * choose (m + 1) s) * choose m s := by
        rw [h1, ← h5]; exact Nat.le_trans h2 (h3 ▸ h4)
      exact Nat.le_of_mul_le_mul_right htot hpos

/-- Monotonicity of the threshold `4 * C(a, s) ≤ C(a + s, s)` downward in `a`. -/
theorem four_choose_down {a M s : Nat} (haM : a ≤ M)
    (hM : 4 * choose M s ≤ choose (M + s) s) :
    4 * choose a s ≤ choose (a + s) s := by
  by_cases hMs : M < s
  · have ha : a < s := by omega
    rw [choose_eq_zero_of_lt ha]; exact Nat.zero_le _
  · have hpos : 0 < choose M s := choose_pos (by omega)
    have hrat := choose_shift_ratio_anti s haM
    have h1 := Nat.mul_le_mul_right (choose a s) hM
    have h2 : 4 * choose M s * choose a s = (4 * choose a s) * choose M s := by
      rw [Nat.mul_assoc, Nat.mul_comm (choose M s), ← Nat.mul_assoc]
    have h3 : (4 * choose a s) * choose M s ≤ choose (a + s) s * choose M s :=
      Nat.le_trans (h2 ▸ h1) hrat
    exact Nat.le_of_mul_le_mul_right h3 hpos

private theorem choose_shift_ge_pow_ratio (M s : Nat) :
    ∀ r, r ≤ s → M ^ r * choose (M - s + r) r ≤ (M + s) ^ r * choose (M - s + r) r →
      True := fun _ _ _ => trivial

/-- Direct product lower bound: `M ^ s * C(M, s) ≤ (M + s) ^ s * C(M, s)` —
    sharpened to `choose M s * (M + s) ^ s ≤ choose (M + s) s * M ^ s`! -/
theorem choose_shift_ge_pow (M s : Nat) :
    (M + s) ^ s * choose M s ≤ M ^ s * choose (M + s) s := by
  by_cases hMs : M < s
  · rw [choose_eq_zero_of_lt hMs, Nat.mul_zero]; exact Nat.zero_le _
  · -- Prove by induction on `r ≤ s`: `(M + s)^r * C(M - s + r, r) ≤ M^r * C(M + r, r)`!
    suffices ∀ r, r ≤ s → (M + s) ^ r * choose (M - s + r) r ≤ M ^ r * choose (M + r) r by
      have h := this s (Nat.le_refl s)
      rw [show M - s + s = M by omega] at h; exact h
    intro r
    induction r with
    | zero => intro _; simp
    | succ j ih =>
      intro hjs
      have hih := ih (by omega)
      -- Multiply by `(j + 1)`:
      -- `(j + 1) * C(M - s + j + 1, j + 1) = (M - s + j + 1) * C(M - s + j, j)`
      -- `(j + 1) * C(M + j + 1, j + 1) = (M + j + 1) * C(M + j, j)`
      -- And `(M + s) * (M - s + j + 1) ≤ M * (M + j + 1)` since `j + 1 ≤ s` gives:
      -- `M*(M+j+1) - (M+s)*(M-s+j+1) = s*(s - (j + 1)) ≥ 0`.
      have hA : (j + 1) * choose (M - s + (j + 1)) (j + 1) =
          (M - s + j + 1) * choose (M - s + j) j := by
        have := add_one_mul_choose_eq (M - s + j) j
        have h1 : M - s + (j + 1) = M - s + j + 1 := by omega
        rw [h1, Nat.mul_comm, ← this, Nat.mul_comm]
      have hB : (j + 1) * choose (M + (j + 1)) (j + 1) =
          (M + j + 1) * choose (M + j) j := by
        have := add_one_mul_choose_eq (M + j) j
        have h1 : M + (j + 1) = M + j + 1 := by omega
        rw [h1, Nat.mul_comm, ← this, Nat.mul_comm]
      have hstep_ineq : (M + s) * (M - s + j + 1) ≤ M * (M + j + 1) := by
        have hle : s ≤ M := by omega
        have hsub : (M + s) * (M - s + j + 1) + s * (s - (j + 1)) = M * (M + j + 1) := by
          have h1 : M - s + j + 1 + s = M + j + 1 := by omega
          have h2 : (M + s) * (M - s + j + 1) = M * (M - s + j + 1) + s * (M - s + j + 1) :=
            Nat.add_mul M s _
          have h3 : M * (M - s + j + 1) + M * s = M * (M + j + 1) := by
            rw [← Nat.mul_add, h1]
          have h4 : s * (M - s + j + 1) + s * (s - (j + 1)) = M * s := by
            rw [← Nat.mul_add, show M - s + j + 1 + (s - (j + 1)) = M by omega, Nat.mul_comm]
          omega
        omega
      have hL : (j + 1) * ((M + s) ^ (j + 1) * choose (M - s + (j + 1)) (j + 1)) =
          ((M + s) * (M - s + j + 1)) * ((M + s) ^ j * choose (M - s + j) j) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (j + 1) ((M + s) ^ j),
            Nat.mul_left_comm (j + 1) (M + s), hA,
            Nat.mul_left_comm ((M + s) ^ j) (M + s),
            Nat.mul_left_comm ((M + s) ^ j) (M - s + j + 1),
            ← Nat.mul_assoc (M + s)]
      have hR : (j + 1) * (M ^ (j + 1) * choose (M + (j + 1)) (j + 1)) =
          (M * (M + j + 1)) * (M ^ j * choose (M + j) j) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (j + 1) (M ^ j),
            Nat.mul_left_comm (j + 1) M, hB,
            Nat.mul_left_comm (M ^ j) M,
            Nat.mul_left_comm (M ^ j) (M + j + 1),
            ← Nat.mul_assoc M]
      have hprod := Nat.mul_le_mul hstep_ineq hih
      rw [← hL, ← hR] at hprod
      exact Nat.le_of_mul_le_mul_left hprod (Nat.succ_pos j)

private theorem binomial_three_terms (M s : Nat) :
    ∀ n, 2 ≤ n → 2 * (M + s) ^ n ≥ 2 * M ^ n + 2 * n * s * M ^ (n - 1) + n * (n - 1) * s ^ 2 * M ^ (n - 2) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      rw [show 1 + 1 - 1 = 1 by rfl, show 1 + 1 - 2 = 0 by rfl]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      have hexp : (M + s) * (M + s) = M * M + (s * M + s * M) + s * s := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm M s]; omega
      have h2sm : 2 * (s * M + s * M) = 2 * (1 + 1) * s * M := by
        rw [Nat.mul_add, ← Nat.mul_assoc, show 2 * (1 + 1) = 4 by rfl,
            show 4 * s * M = 2 * s * M + 2 * s * M by rw [show (4 : Nat) = 2 + 2 by rfl, Nat.add_mul, Nat.add_mul]]
      have h2ss : 2 * (s * s) = (1 + 1) * 1 * (s * s) := by simp
      rw [hexp, Nat.mul_add, Nat.mul_add, h2sm, h2ss]
      omega
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have hmul : 2 * (M + s) ^ (k + 1) = (M + s) * (2 * (M + s) ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm ((M + s) ^ k), Nat.mul_left_comm]
      have hstep := Nat.mul_le_mul_left (M + s) hih
      rw [← hmul] at hstep
      have hpow1 : M * M ^ (k - 1) = M ^ k := by
        have heq : M ^ k = M ^ ((k - 1) + 1) := by congr 1; omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      have hpow2 : M * M ^ (k - 2) = M ^ (k - 1) := by
        have heq : M ^ (k - 1) = M ^ ((k - 2) + 1) := by congr 1; omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      have h1 : (M + s) * (2 * M ^ k + 2 * k * s * M ^ (k - 1) + k * (k - 1) * s ^ 2 * M ^ (k - 2)) ≥
          M * (2 * M ^ k) + s * (2 * M ^ k) + M * (2 * k * s * M ^ (k - 1)) +
          s * (2 * k * s * M ^ (k - 1)) + M * (k * (k - 1) * s ^ 2 * M ^ (k - 2)) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
      have ha : M * (2 * M ^ k) = 2 * M ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (M ^ k), Nat.mul_left_comm]
      have hb : s * (2 * M ^ k) + M * (2 * k * s * M ^ (k - 1)) = 2 * (k + 1) * s * M ^ k := by
        have e1 : M * (2 * k * s * M ^ (k - 1)) = 2 * k * s * (M * M ^ (k - 1)) := by
          rw [Nat.mul_left_comm, Nat.mul_assoc]
        have e2 : s * (2 * M ^ k) = 2 * s * M ^ k := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
        have e3 : 2 * (k + 1) * s * M ^ k = 2 * k * s * M ^ k + 2 * s * M ^ k := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
        rw [e1, hpow1, e2, e3]; omega
      have hc : s * (2 * k * s * M ^ (k - 1)) + M * (k * (k - 1) * s ^ 2 * M ^ (k - 2)) =
          (k + 1) * k * s ^ 2 * M ^ (k - 1) := by
        have e1 : M * (k * (k - 1) * s ^ 2 * M ^ (k - 2)) = k * (k - 1) * s ^ 2 * (M * M ^ (k - 2)) := by
          rw [Nat.mul_left_comm, Nat.mul_assoc]
        have e2 : s * (2 * k * s * M ^ (k - 1)) = 2 * k * s ^ 2 * M ^ (k - 1) := by
          rw [Nat.pow_two, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
              Nat.mul_comm s 2, Nat.mul_assoc 2 s k, Nat.mul_comm s k,
              ← Nat.mul_assoc 2 k s, Nat.mul_assoc (2 * k) s s]
        rw [e1, hpow2, e2, ← Nat.add_mul, ← Nat.add_mul]
        congr 2
        have hkk : 2 * k + k * (k - 1) = (k + 1) * k := by
          have : k * (k - 1) + k = k * k := by
            have := (Nat.mul_add k (k - 1) 1).symm
            rw [Nat.mul_one, show k - 1 + 1 = k by omega] at this; exact this
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact hkk
      have hrhs : k + 1 - 1 = k ∧ k + 1 - 2 = k - 1 := by omega
      rw [hrhs.1, hrhs.2]
      omega

/-- **Elementary Quadratic Criterion:**
    For ALL `3 ≤ s` and ALL `2 * M ≤ s * s`, `4 * choose M s ≤ choose (M + s) s`! -/
theorem quad_implies_binom {M s : Nat} (hs : 3 ≤ s) (hquad : 2 * M ≤ s * s) :
    4 * choose M s ≤ choose (M + s) s := by
  by_cases hM0 : M = 0
  · subst hM0; rw [choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  · have hMpos : 0 < M ^ s := Nat.pow_pos (by omega)
    have hpow : 4 * M ^ s ≤ (M + s) ^ s := by
      have h3 := binomial_three_terms M s s (by omega)
      -- `2 * (M + s)^s ≥ 2 M^s + 2 s^2 M^(s-1) + s(s-1) s^2 M^(s-2)`
      have hterm1 : 4 * M ^ s ≤ 2 * s * s * M ^ (s - 1) := by
        have h1 : 2 * M * M ^ (s - 1) = 2 * M ^ s := by
          rw [Nat.mul_assoc]; congr 1
          have heq : M ^ s = M ^ ((s - 1) + 1) := by congr 1; omega
          rw [heq, Nat.pow_succ, Nat.mul_comm]
        have h2 := Nat.mul_le_mul_right (M ^ (s - 1)) hquad
        rw [h1] at h2
        have h3' := Nat.mul_le_mul_left 2 h2
        have hL : 2 * (2 * M ^ s) = 4 * M ^ s := by rw [← Nat.mul_assoc]
        have hR : 2 * (s * s * M ^ (s - 1)) = 2 * s * s * M ^ (s - 1) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        rw [hL, hR] at h3'
        exact h3'
      have hterm2 : 2 * M ^ s ≤ s * (s - 1) * s ^ 2 * M ^ (s - 2) := by
        have h4M2 : 4 * M ^ 2 ≤ s ^ 4 := by
          have h1 := Nat.mul_le_mul hquad hquad
          have hL : (2 * M) * (2 * M) = 4 * M ^ 2 := by
            rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm M 2, ← Nat.mul_assoc]
          have hR : (s * s) * (s * s) = s ^ 4 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
          rw [hL, hR] at h1; exact h1
        have h3s : 2 * s ^ 4 ≤ 3 * (s * (s - 1) * s ^ 2) := by
          have h1 : 2 * s ≤ 3 * (s - 1) := by omega
          have h2 := Nat.mul_le_mul_right (s ^ 3) h1
          have hL : 2 * s * s ^ 3 = 2 * s ^ 4 := by
            rw [Nat.mul_assoc, show s ^ 4 = s * s ^ 3 by rw [Nat.pow_succ, Nat.mul_comm]]
          have hR : 3 * (s - 1) * s ^ 3 = 3 * (s * (s - 1) * s ^ 2) := by
            rw [show s ^ 3 = s * s ^ 2 by rw [Nat.pow_succ, Nat.mul_comm],
                Nat.mul_assoc 3, Nat.mul_left_comm (s - 1) s, ← Nat.mul_assoc s (s - 1)]
          rw [hL, hR] at h2; exact h2
        have h8M2 : 8 * M ^ 2 ≤ 3 * (s * (s - 1) * s ^ 2) := by omega
        have hmul := Nat.mul_le_mul_right (M ^ (s - 2)) h8M2
        have hpowM : M ^ 2 * M ^ (s - 2) = M ^ s := by
          rw [← Nat.pow_add, show 2 + (s - 2) = s by omega]
        rw [Nat.mul_assoc 8, hpowM, Nat.mul_assoc 3] at hmul
        omega
      omega
    have hshift := choose_shift_ge_pow M s
    have h1 := Nat.mul_le_mul_right (choose M s) hpow
    have h2 : 4 * M ^ s * choose M s = M ^ s * (4 * choose M s) := by
      rw [Nat.mul_assoc 4, Nat.mul_left_comm 4 (M ^ s)]
    have h3 : M ^ s * (4 * choose M s) ≤ M ^ s * choose (M + s) s :=
      Nat.le_trans (h2 ▸ h1) hshift
    exact Nat.le_of_mul_le_mul_left h3 hMpos

/-! ### Part 4: Closed-Form 6-Case Ladder Weight Strategy & Quadratic Kneser Class-0 Theorem -/

section KneserMain

variable {V U : Type} [DecidableEq V] [DecidableEq U]

/-- Positive common integer denominator `D` divisible by all binomial counts in the 6-case ladder. -/
def ladderDenom (k s : Nat) : Nat :=
  let d1 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x s)) 2
  let d2 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x (s - 1))) d1
  let d3 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x k)) d2
  let d4 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 x) d3
  2 * d4

private theorem foldl_mul_pos {α : Type} (L : List α) (f : α → Nat) (init : Nat)
    (hinit : 1 ≤ init) (hf : ∀ x ∈ L, 1 ≤ f x) :
    1 ≤ L.foldl (fun acc x => acc * f x) init := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (init * f a) (Nat.mul_pos hinit (hf a (by simp))) (fun x hx => hf x (by simp [hx]))

private theorem foldl_mul_dvd_init {α : Type} (L : List α) (f : α → Nat) (init d : Nat)
    (hd : d ∣ init) : d ∣ L.foldl (fun acc x => acc * f x) init := by
  induction L generalizing init with
  | nil => exact hd
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (init * f a) (Nat.dvd_trans hd (Nat.dvd_mul_right init (f a)))

private theorem foldl_mul_dvd_mem {α : Type} (L : List α) (f : α → Nat) (init : Nat)
    {a : α} (ha : a ∈ L) : f a ∣ L.foldl (fun acc x => acc * f x) init := by
  induction L generalizing init with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at ha
    rcases ha with hax | hrest
    · subst hax
      exact foldl_mul_dvd_init rest f (init * f a) (f a) (Nat.dvd_mul_left (f a) init)
    · exact ih (init * f x) hrest

private theorem ladderDenom_pos (k s : Nat) : 1 ≤ ladderDenom k s := by
  unfold ladderDenom
  let d1 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x s)) 2
  let d2 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x (s - 1))) d1
  let d3 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 (choose x k)) d2
  let d4 := (List.range (k + s + 1)).foldl (fun acc x => acc * max 1 x) d3
  have h1 : 1 ≤ d1 := foldl_mul_pos _ _ 2 (by omega) (fun _ _ => by omega)
  have h2 : 1 ≤ d2 := foldl_mul_pos _ _ d1 h1 (fun _ _ => by omega)
  have h3 : 1 ≤ d3 := foldl_mul_pos _ _ d2 h2 (fun _ _ => by omega)
  have h4 : 1 ≤ d4 := foldl_mul_pos _ _ d3 h3 (fun _ _ => by omega)
  show 1 ≤ 2 * d4; omega

private theorem two_dvd_ladderDenom (k s : Nat) : 2 ∣ ladderDenom k s :=
  Nat.dvd_mul_right 2 _

private theorem two_mul_choose_s_dvd (k s x : Nat) (hx : x ≤ k + s) (hpos : 1 ≤ choose x s) :
    2 * choose x s ∣ ladderDenom k s := by
  unfold ladderDenom
  let d1 := (List.range (k + s + 1)).foldl (fun acc y => acc * max 1 (choose y s)) 2
  let d2 := (List.range (k + s + 1)).foldl (fun acc y => acc * max 1 (choose y (s - 1))) d1
  let d3 := (List.range (k + s + 1)).foldl (fun acc y => acc * max 1 (choose y k)) d2
  let d4 := (List.range (k + s + 1)).foldl (fun acc y => acc * max 1 y) d3
  have hmem : x ∈ List.range (k + s + 1) := List.mem_range.mpr (by omega)
  have h1 : choose x s ∣ d1 := by
    have h := foldl_mul_dvd_mem (List.range (k + s + 1)) (fun y => max 1 (choose y s)) 2 hmem
    rwa [show max 1 (choose x s) = choose x s by omega] at h
  have h2 : choose x s ∣ d2 := foldl_mul_dvd_init _ _ d1 _ h1
  have h3 : choose x s ∣ d3 := foldl_mul_dvd_init _ _ d2 _ h2
  have h4 : choose x s ∣ d4 := foldl_mul_dvd_init _ _ d3 _ h3
  exact Nat.mul_dvd_mul_left 2 h4

private theorem choose_k_dvd (k s x : Nat) (hx : x ≤ k + s) (hpos : 1 ≤ choose x k) :
    choose x k ∣ ladderDenom k s := by
  unfold ladderDenom
  let d1 := (List.range (k + s + 1)).foldl (fun acc y => acc * max 1 (choose y s)) 2
  let d2 := (List.range (k + s + 1)).foldl (fun acc y => acc * max 1 (choose y (s - 1))) d1
  let d3 := (List.range (k + s + 1)).foldl (fun acc y => acc * max 1 (choose y k)) d2
  let d4 := (List.range (k + s + 1)).foldl (fun acc y => acc * max 1 y) d3
  have hmem : x ∈ List.range (k + s + 1) := List.mem_range.mpr (by omega)
  have h3 : choose x k ∣ d3 := by
    have h := foldl_mul_dvd_mem (List.range (k + s + 1)) (fun y => max 1 (choose y k)) d2 hmem
    rwa [show max 1 (choose x k) = choose x k by omega] at h
  have h4 : choose x k ∣ d4 := foldl_mul_dvd_init _ _ d3 _ h3
  exact Nat.dvd_trans h4 (Nat.dvd_mul_left d4 2)

private theorem two_mul_choose_pred_mul_dvd (k s x y : Nat) (hx : x ≤ k + s) (hy : y ≤ k + s)
    (hpx : 1 ≤ choose x (s - 1)) (hpy : 1 ≤ y) :
    2 * (choose x (s - 1) * y) ∣ ladderDenom k s := by
  unfold ladderDenom
  let d1 := (List.range (k + s + 1)).foldl (fun acc z => acc * max 1 (choose z s)) 2
  let d2 := (List.range (k + s + 1)).foldl (fun acc z => acc * max 1 (choose z (s - 1))) d1
  let d3 := (List.range (k + s + 1)).foldl (fun acc z => acc * max 1 (choose z k)) d2
  let d4 := (List.range (k + s + 1)).foldl (fun acc z => acc * max 1 z) d3
  have hmx : x ∈ List.range (k + s + 1) := List.mem_range.mpr (by omega)
  have hmy : y ∈ List.range (k + s + 1) := List.mem_range.mpr (by omega)
  have h2 : choose x (s - 1) ∣ d2 := by
    have h := foldl_mul_dvd_mem (List.range (k + s + 1)) (fun z => max 1 (choose z (s - 1))) d1 hmx
    rwa [show max 1 (choose x (s - 1)) = choose x (s - 1) by omega] at h
  have h3 : choose x (s - 1) ∣ d3 := foldl_mul_dvd_init _ _ d2 _ h2
  have hmul_mem : ∀ {α : Type} (L : List α) (f : α → Nat) (init : Nat) {a : α}, a ∈ L →
      init * f a ∣ L.foldl (fun acc z => acc * f z) init := by
    intro α L f init a ha
    induction L generalizing init with
    | nil => simp at ha
    | cons z rest ih =>
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at ha
      rcases ha with haz | hrest
      · subst haz
        exact foldl_mul_dvd_init rest f (init * f a) (init * f a) (Nat.dvd_refl _)
      · have hih := ih (init * f z) hrest
        exact Nat.dvd_trans (by
          rw [Nat.mul_assoc, Nat.mul_comm (f z) (f a), ← Nat.mul_assoc]
          exact Nat.dvd_mul_right _ (f z)) hih
  have h4 : d3 * y ∣ d4 := by
    have h := hmul_mem (List.range (k + s + 1)) (fun z => max 1 z) d3 hmy
    rwa [show max 1 y = y by omega] at h
  have hxy : choose x (s - 1) * y ∣ d4 :=
    Nat.dvd_trans (Nat.mul_dvd_mul_right h3 y) h4
  exact Nat.mul_dvd_mul_left 2 hxy

/-- Pure numeric value of the 6-case ladder weight for `v ∉ {r, g}` with overlaps `(a, b)`. -/
def kneserWeightVal (k s a b : Nat) : Nat :=
  let D := ladderDenom k s
  let M := (k - s + 1) / 2
  if a = 0 then 0
  else if k < a + s then
    if b = 0 then D / choose (a + s) k else 0
  else if a + s = k ∧ b = 0 then
    D / 2
  else if 1 ≤ a ∧ a ≤ M ∧ b = k - a then
    if a + s = k then D / (2 * choose (a + s) s) else D / choose (a + s) s
  else if M < a ∧ a + s < k ∧ b = k - a - s then
    D / (2 * choose (k - a) s)
  else if M < a ∧ a + s ≤ k ∧ b = k - a - s + 1 then
    D / (2 * (choose (k - a) (s - 1) * (a + s)))
  else 0

private theorem kneserWeightVal_le (k s a b : Nat) :
    kneserWeightVal k s a b ≤ ladderDenom k s := by
  unfold kneserWeightVal
  dsimp only
  by_cases h0 : a = 0
  · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
  simp only [h0, ↓reduceIte]
  by_cases h1 : k < a + s
  · simp only [h1, ↓reduceIte]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte]; exact Nat.div_le_self _ _
    · simp only [hb, ↓reduceIte]; exact Nat.zero_le _
  simp only [h1, ↓reduceIte]
  by_cases h2 : a + s = k ∧ b = 0
  · simp only [h2, and_self, ↓reduceIte]; exact Nat.div_le_self _ _
  simp only [h2, ↓reduceIte]
  by_cases h3 : 1 ≤ a ∧ a ≤ (k - s + 1) / 2 ∧ b = k - a
  · simp only [h3, and_self, ↓reduceIte]
    by_cases hp : a + s = k
    · simp only [hp, ↓reduceIte]; exact Nat.div_le_self _ _
    · simp only [hp, ↓reduceIte]; exact Nat.div_le_self _ _
  simp only [h3, ↓reduceIte]
  by_cases h4 : (k - s + 1) / 2 < a ∧ a + s < k ∧ b = k - a - s
  · simp only [h4, and_self, ↓reduceIte]; exact Nat.div_le_self _ _
  simp only [h4, ↓reduceIte]
  by_cases h5 : (k - s + 1) / 2 < a ∧ a + s ≤ k ∧ b = k - a - s + 1
  · simp only [h5, and_self, ↓reduceIte]; exact Nat.div_le_self _ _
  simp only [h5, ↓reduceIte]; exact Nat.zero_le _

private theorem kneserWeightVal_eval_high {k s a b : Nat} (h0 : a ≠ 0) (h1 : k < a + s) :
    kneserWeightVal k s a b = if b = 0 then ladderDenom k s / choose (a + s) k else 0 := by
  unfold kneserWeightVal; dsimp only
  simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]

private theorem kneserWeightVal_eval_piv {k s a b : Nat} (h0 : a ≠ 0) (h1 : ¬ k < a + s)
    (h2 : a + s = k ∧ b = 0) :
    kneserWeightVal k s a b = ladderDenom k s / 2 := by
  unfold kneserWeightVal; dsimp only
  simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]; simp only [h2, and_self, ↓reduceIte]

private theorem kneserWeightVal_eval_even {k s a b : Nat} (h0 : a ≠ 0) (h1 : ¬ k < a + s)
    (h2 : ¬ (a + s = k ∧ b = 0)) (h3 : 1 ≤ a ∧ a ≤ (k - s + 1) / 2 ∧ b = k - a) :
    kneserWeightVal k s a b =
      if a + s = k then ladderDenom k s / (2 * choose (a + s) s)
      else ladderDenom k s / choose (a + s) s := by
  unfold kneserWeightVal; dsimp only
  simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]
  simp only [h2, ↓reduceIte]; simp only [h3, and_self, ↓reduceIte]

private theorem kneserWeightVal_eval_odd0 {k s a b : Nat} (h0 : a ≠ 0) (h1 : ¬ k < a + s)
    (h2 : ¬ (a + s = k ∧ b = 0)) (h3 : ¬ (1 ≤ a ∧ a ≤ (k - s + 1) / 2 ∧ b = k - a))
    (h4 : (k - s + 1) / 2 < a ∧ a + s < k ∧ b = k - a - s) :
    kneserWeightVal k s a b = ladderDenom k s / (2 * choose (k - a) s) := by
  unfold kneserWeightVal; dsimp only
  simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]
  simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; simp only [h4, and_self, ↓reduceIte]

private theorem kneserWeightVal_eval_odd1 {k s a b : Nat} (h0 : a ≠ 0) (h1 : ¬ k < a + s)
    (h2 : ¬ (a + s = k ∧ b = 0)) (h3 : ¬ (1 ≤ a ∧ a ≤ (k - s + 1) / 2 ∧ b = k - a))
    (h4 : ¬ ((k - s + 1) / 2 < a ∧ a + s < k ∧ b = k - a - s))
    (h5 : (k - s + 1) / 2 < a ∧ a + s ≤ k ∧ b = k - a - s + 1) :
    kneserWeightVal k s a b = ladderDenom k s / (2 * (choose (k - a) (s - 1) * (a + s))) := by
  unfold kneserWeightVal; dsimp only
  simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]
  simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
  simp only [h4, ↓reduceIte]; simp only [h5, and_self, ↓reduceIte]

private theorem kneserWeightVal_eval_else {k s a b : Nat} (h0 : a ≠ 0) (h1 : ¬ k < a + s)
    (h2 : ¬ (a + s = k ∧ b = 0)) (h3 : ¬ (1 ≤ a ∧ a ≤ (k - s + 1) / 2 ∧ b = k - a))
    (h4 : ¬ ((k - s + 1) / 2 < a ∧ a + s < k ∧ b = k - a - s))
    (h5 : ¬ ((k - s + 1) / 2 < a ∧ a + s ≤ k ∧ b = k - a - s + 1)) :
    kneserWeightVal k s a b = 0 := by
  unfold kneserWeightVal; dsimp only
  simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]
  simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
  simp only [h4, ↓reduceIte]; simp only [h5, ↓reduceIte]

/-- Exact integer weight `kneserWeight` of vertex `v` in the single-gate strategy centered at `g ∈ N(r)`. -/
def kneserWeight {G : Graph V} {A : Graph U} {k : Nat} (K : KneserSets G A k) (s : Nat)
    (r g v : V) : Nat :=
  if v = r then 0
  else if v = g then ladderDenom k s
  else kneserWeightVal k s
    (total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0))
    (total A.verts (fun u => if K.set v u = 1 ∧ K.set g u = 1 then 1 else 0))

omit [DecidableEq V] in
/-- Helper: build a vertex `y ∈ V` with exact prescribed overlaps `(a', b', c')` with `(r, g, U \ (r ∪ g))`
    and disjoint from `v` (where `v` has overlaps `(a, b, c)` with `a + a' ≤ k`, `b + b' ≤ k`, `c + c' ≤ s`). -/
private theorem exists_kneser_neighbor_with_overlap {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s)
    {r g v : V} (hgr : G.adj g r)
    {a' b' c' : Nat} (hsum' : a' + b' + c' = k)
    (ha' : total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) + a' ≤ k)
    (hb' : total A.verts (fun u => if K.set v u = 1 ∧ K.set g u = 1 then 1 else 0) + b' ≤ k)
    (hc' : (k - total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) -
               total A.verts (fun u => if K.set v u = 1 ∧ K.set g u = 1 then 1 else 0)) + c' ≤ s) :
    ∃ y : V, G.adj v y ∧
      total A.verts (fun u => if K.set y u = 1 ∧ K.set r u = 1 then 1 else 0) = a' ∧
      total A.verts (fun u => if K.set y u = 1 ∧ K.set g u = 1 then 1 else 0) = b' := by
  classical
  have hdisj_gr : ∀ u, K.set g u = 0 ∨ K.set r u = 0 := (K.edge g r).mp hgr
  let Lr : List U := A.verts.filter (fun u => decide (K.set r u = 1 ∧ K.set v u = 0))
  let Lg : List U := A.verts.filter (fun u => decide (K.set g u = 1 ∧ K.set v u = 0))
  let Lc : List U := A.verts.filter (fun u => decide (K.set r u = 0 ∧ K.set g u = 0 ∧ K.set v u = 0))
  have hLr : a' ≤ Lr.length := by
    have hsum : total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) + Lr.length =
        mass A (K.set r) := by
      unfold Lr mass; rw [filter_len_eq_total_prop, ← total_add]
      apply total_congr; intro u _
      have hr := K.bit r u; have hv := K.bit v u
      by_cases hr1 : K.set r u = 1 <;> by_cases hv1 : K.set v u = 1 <;> simp [hr1, hv1] <;> omega
    have hkr := K.size r; omega
  have hLg : b' ≤ Lg.length := by
    have hsum : total A.verts (fun u => if K.set v u = 1 ∧ K.set g u = 1 then 1 else 0) + Lg.length =
        mass A (K.set g) := by
      unfold Lg mass; rw [filter_len_eq_total_prop, ← total_add]
      apply total_congr; intro u _
      have hg := K.bit g u; have hv := K.bit v u
      by_cases hg1 : K.set g u = 1 <;> by_cases hv1 : K.set v u = 1 <;> simp [hg1, hv1] <;> omega
    have hkg := K.size g; omega
  have hLc : c' ≤ Lc.length := by
    have hsum_v : total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) +
        total A.verts (fun u => if K.set v u = 1 ∧ K.set g u = 1 then 1 else 0) +
        total A.verts (fun u => if K.set r u = 0 ∧ K.set g u = 0 ∧ K.set v u = 1 then 1 else 0) =
        mass A (K.set v) := by
      unfold mass; rw [← total_add, ← total_add]
      apply total_congr; intro u _
      have hr := K.bit r u; have hg := K.bit g u; have hv := K.bit v u
      rcases hdisj_gr u with hg0 | hr0
      · by_cases hr1 : K.set r u = 1 <;> by_cases hv1 : K.set v u = 1 <;> simp [hg0, hr1, hv1] <;> omega
      · by_cases hg1 : K.set g u = 1 <;> by_cases hv1 : K.set v u = 1 <;> simp [hr0, hg1, hv1] <;> omega
    have hkv := K.size v
    have hsum_c : total A.verts (fun u => if K.set r u = 0 ∧ K.set g u = 0 ∧ K.set v u = 1 then 1 else 0) +
        Lc.length = s := by
      have hall : total A.verts (fun u => if K.set r u = 0 ∧ K.set g u = 0 ∧ K.set v u = 1 then 1 else 0) +
          Lc.length + mass A (K.set r) + mass A (K.set g) = A.order := by
        unfold Lc mass Graph.order
        rw [filter_len_eq_total_prop, ← total_add, ← total_add, ← total_add,
            ← Nat.mul_one A.verts.length, ← total_const]
        apply total_congr; intro u _
        have hr := K.bit r u; have hg := K.bit g u; have hv := K.bit v u
        rcases hdisj_gr u with hg0 | hr0
        · by_cases hr0' : K.set r u = 0 <;> by_cases hv0 : K.set v u = 0 <;> simp [hg0, hr0', hv0] <;> omega
        · by_cases hg0' : K.set g u = 0 <;> by_cases hv0 : K.set v u = 0 <;> simp [hr0, hg0', hv0] <;> omega
      have hkr := K.size r; have hkg := K.size g; omega
    omega
  have hSr : (subboards Lr a').length > 0 := by rw [subboards_length]; exact choose_pos hLr
  have hSg : (subboards Lg b').length > 0 := by rw [subboards_length]; exact choose_pos hLg
  have hSc : (subboards Lc c').length > 0 := by rw [subboards_length]; exact choose_pos hLc
  obtain ⟨Br, hBr⟩ : ∃ B, B ∈ subboards Lr a' := by
    cases h : subboards Lr a' with | nil => rw [h] at hSr; simp at hSr | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨Bg, hBg⟩ : ∃ B, B ∈ subboards Lg b' := by
    cases h : subboards Lg b' with | nil => rw [h] at hSg; simp at hSg | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨Bc, hBc⟩ : ∃ B, B ∈ subboards Lc c' := by
    cases h : subboards Lc c' with | nil => rw [h] at hSc; simp at hSc | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨hbit_r, hout_r, htot_r⟩ := (mem_subboards_iff (A.nodup.filter _)).mp hBr
  obtain ⟨hbit_g, hout_g, htot_g⟩ := (mem_subboards_iff (A.nodup.filter _)).mp hBg
  obtain ⟨hbit_c, hout_c, htot_c⟩ := (mem_subboards_iff (A.nodup.filter _)).mp hBc
  let B : Board U := addBoard (addBoard Br Bg) Bc
  have hbit : ∀ u, B u ≤ 1 := by
    intro u; simp only [B, addBoard]
    by_cases h1 : u ∈ Lr
    · have hr1 : K.set r u = 1 := (of_decide_eq_true (List.mem_filter.mp h1).2).1
      have hg0 : K.set g u = 0 := (hdisj_gr u).resolve_right (by omega)
      have h2 : u ∉ Lg := by simp [Lg, hg0]
      have h3 : u ∉ Lc := by simp [Lc, hr1]
      rw [hout_g u h2, hout_c u h3]; have := hbit_r u; omega
    · rw [hout_r u h1]
      by_cases h2 : u ∈ Lg
      · have hg1 : K.set g u = 1 := (of_decide_eq_true (List.mem_filter.mp h2).2).1
        have h3 : u ∉ Lc := by simp [Lc, hg1]
        rw [hout_c u h3]; have := hbit_g u; omega
      · rw [hout_g u h2]; have := hbit_c u; omega
  have hmass_filt : ∀ (p : U → Bool) (X : Board U),
      (∀ u, u ∉ A.verts.filter p → X u = 0) → mass A X = total (A.verts.filter p) X := by
    intro p X hout
    unfold mass
    have hgen : ∀ (xs : List U), (∀ u ∈ xs, p u = false → X u = 0) →
        total xs X = total (xs.filter p) X := by
      intro xs hx
      induction xs with
      | nil => simp [total_nil]
      | cons z rest ih =>
        cases hpc : p z
        · simp only [List.filter_cons, hpc, Bool.false_eq_true, ↓reduceIte, total_cons]
          rw [hx z (by simp) hpc, Nat.zero_add]
          exact ih (fun u hu => hx u (by simp [hu]))
        · simp only [List.filter_cons, hpc, ↓reduceIte, total_cons]
          rw [ih (fun u hu => hx u (by simp [hu]))]
    exact hgen A.verts (fun u hu hp => hout u (by simp [List.mem_filter, hp]))
  have hm_r : mass A Br = a' := (hmass_filt _ Br hout_r).trans htot_r
  have hm_g : mass A Bg = b' := (hmass_filt _ Bg hout_g).trans htot_g
  have hm_c : mass A Bc = c' := (hmass_filt _ Bc hout_c).trans htot_c
  have hm_B : mass A B = k := by
    simp only [B, mass_add, hm_r, hm_g, hm_c]; exact hsum'
  obtain ⟨y, hy⟩ := K.full B hbit hm_B
  have hadj : G.adj v y := (K.edge v y).mpr fun u => by
    by_cases hv0 : K.set v u = 0
    · exact .inl hv0
    · right; rw [hy]; simp only [B, addBoard]
      have h1 : u ∉ Lr := by simp [Lr, hv0]
      have h2 : u ∉ Lg := by simp [Lg, hv0]
      have h3 : u ∉ Lc := by simp [Lc, hv0]
      rw [hout_r u h1, hout_g u h2, hout_c u h3]
  have hov_r : total A.verts (fun u => if K.set y u = 1 ∧ K.set r u = 1 then 1 else 0) = a' := by
    rw [← hm_r]; unfold mass
    apply total_congr; intro u _
    have hyu : K.set y u = Br u + Bg u + Bc u := by rw [hy]; rfl
    by_cases h1 : u ∈ Lr
    · have hr1 : K.set r u = 1 := (of_decide_eq_true (List.mem_filter.mp h1).2).1
      have hg0 : K.set g u = 0 := (hdisj_gr u).resolve_right (by omega)
      have h2 : u ∉ Lg := by simp [Lg, hg0]
      have h3 : u ∉ Lc := by simp [Lc, hr1]
      have hBg0 := hout_g u h2; have hBc0 := hout_c u h3; have hbr := hbit_r u
      by_cases hb1 : Br u = 1 <;> simp [hyu, hBg0, hBc0, hr1, hb1] <;> omega
    · have hBr0 := hout_r u h1
      by_cases hr1 : K.set r u = 1
      · have hg0 : K.set g u = 0 := (hdisj_gr u).resolve_right (by omega)
        have h2 : u ∉ Lg := by simp [Lg, hg0]
        have h3 : u ∉ Lc := by simp [Lc, hr1]
        have hBg0 := hout_g u h2; have hBc0 := hout_c u h3
        simp [hyu, hBr0, hBg0, hBc0, hr1]
      · simp [hyu, hBr0, hr1]
  have hov_g : total A.verts (fun u => if K.set y u = 1 ∧ K.set g u = 1 then 1 else 0) = b' := by
    rw [← hm_g]; unfold mass
    apply total_congr; intro u _
    have hyu : K.set y u = Br u + Bg u + Bc u := by rw [hy]; rfl
    by_cases h2 : u ∈ Lg
    · have hg1 : K.set g u = 1 := (of_decide_eq_true (List.mem_filter.mp h2).2).1
      have hr0 : K.set r u = 0 := (hdisj_gr u).resolve_left (by omega)
      have h1 : u ∉ Lr := by simp [Lr, hr0]
      have h3 : u ∉ Lc := by simp [Lc, hg1]
      have hBr0 := hout_r u h1; have hBc0 := hout_c u h3; have hbg := hbit_g u
      by_cases hb1 : Bg u = 1 <;> simp [hyu, hBr0, hBc0, hg1, hb1] <;> omega
    · have hBg0 := hout_g u h2
      by_cases hg1 : K.set g u = 1
      · have hr0 : K.set r u = 0 := (hdisj_gr u).resolve_left (by omega)
        have h1 : u ∉ Lr := by simp [Lr, hr0]
        have h3 : u ∉ Lc := by simp [Lc, hg1]
        have hBr0 := hout_r u h1; have hBc0 := hout_c u h3
        simp [hyu, hBr0, hBg0, hBc0, hg1]
      · simp [hyu, hBg0, hg1]
  exact ⟨y, hadj, hov_r, hov_g⟩

omit [DecidableEq V] [DecidableEq U] in
private theorem overlap_eq_k_iff {G : Graph V} {A : Graph U} {k : Nat} (K : KneserSets G A k)
    (v r : V) :
    total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) = k ↔ v = r := by
  constructor
  · intro heq
    apply K.inj; funext u
    have hv := K.bit v u; have hr := K.bit r u
    have hle : leBoard (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) (K.set v) := by
      intro x; dsimp only; split <;> omega
    have hle2 : leBoard (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) (K.set r) := by
      intro x; dsimp only; split <;> omega
    have hdiff_v : total A.verts (fun x => K.set v x - if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) = 0 := by
      have hadd : total A.verts (fun x => if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) +
          total A.verts (fun x => K.set v x - if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) =
          mass A (K.set v) := by
        unfold mass; rw [← total_add]
        apply total_congr; intro x _; have hx := hle x; dsimp only at hx; omega
      have hsz := K.size v; omega
    have hdiff_r : total A.verts (fun x => K.set r x - if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) = 0 := by
      have hadd : total A.verts (fun x => if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) +
          total A.verts (fun x => K.set r x - if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) =
          mass A (K.set r) := by
        unfold mass; rw [← total_add]
        apply total_congr; intro x _; have hx := hle2 x; dsimp only at hx; omega
      have hsz := K.size r; omega
    have hv0 := le_total_of_mem (f := fun x => K.set v x - if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) (A.complete u)
    have hr0 := le_total_of_mem (f := fun x => K.set r x - if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) (A.complete u)
    rw [hdiff_v] at hv0; rw [hdiff_r] at hr0
    by_cases h1 : K.set v u = 1 <;> by_cases h2 : K.set r u = 1 <;> simp [h1, h2] at hv0 hr0 <;> omega
  · rintro rfl
    have heq : total A.verts (fun u => if K.set v u = 1 ∧ K.set v u = 1 then 1 else 0) = mass A (K.set v) := by
      unfold mass
      apply total_congr; intro u _; have := K.bit v u
      by_cases h : K.set v u = 1 <;> simp [h] <;> omega
    rw [heq]; exact K.size v

omit [DecidableEq V] [DecidableEq U] in
private theorem overlap_eq_zero_iff_adj {G : Graph V} {A : Graph U} {k : Nat} (K : KneserSets G A k)
    (v r : V) :
    total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) = 0 ↔ G.adj v r := by
  rw [K.edge v r]
  constructor
  · intro h0 u
    have hu := le_total_of_mem (f := fun x => if K.set v x = 1 ∧ K.set r x = 1 then 1 else 0) (A.complete u)
    have hv := K.bit v u; have hr := K.bit r u
    by_cases h1 : K.set v u = 0
    · exact .inl h1
    · right; by_cases h2 : K.set r u = 0
      · exact h2
      · simp [show K.set v u = 1 by omega, show K.set r u = 1 by omega] at hu; omega
  · intro hdisj
    apply total_zero_of_all_zero; intro u _
    rcases hdisj u with hv0 | hr0
    · simp [hv0]
    · simp [hr0]

omit [DecidableEq V] [DecidableEq U] in
private theorem overlap_sum_bounds {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) {r g v : V} (hgr : G.adj g r) :
    let a := total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0)
    let b := total A.verts (fun u => if K.set v u = 1 ∧ K.set g u = 1 then 1 else 0)
    a + b ≤ k ∧ k ≤ a + b + s := by
  intro a b
  have hdisj_gr : ∀ u, K.set g u = 0 ∨ K.set r u = 0 := (K.edge g r).mp hgr
  have hsum_v : a + b +
      total A.verts (fun u => if K.set r u = 0 ∧ K.set g u = 0 ∧ K.set v u = 1 then 1 else 0) =
      mass A (K.set v) := by
    unfold a b mass; rw [← total_add, ← total_add]
    apply total_congr; intro u _
    have hr := K.bit r u; have hg := K.bit g u; have hv := K.bit v u
    rcases hdisj_gr u with hg0 | hr0
    · by_cases hr1 : K.set r u = 1 <;> by_cases hv1 : K.set v u = 1 <;> simp [hg0, hr1, hv1] <;> omega
    · by_cases hg1 : K.set g u = 1 <;> by_cases hv1 : K.set v u = 1 <;> simp [hr0, hg1, hv1] <;> omega
  have hkv := K.size v
  have hrest_le : total A.verts (fun u => if K.set r u = 0 ∧ K.set g u = 0 ∧ K.set v u = 1 then 1 else 0) ≤ s := by
    have hall : total A.verts (fun u => if K.set r u = 0 ∧ K.set g u = 0 ∧ K.set v u = 1 then 1 else 0) +
        mass A (K.set r) + mass A (K.set g) ≤ A.order := by
      unfold mass Graph.order
      rw [← total_add, ← total_add, ← Nat.mul_one A.verts.length, ← total_const]
      apply total_le_total; intro u _
      have hr := K.bit r u; have hg := K.bit g u; have hv := K.bit v u
      rcases hdisj_gr u with hg0 | hr0
      · by_cases hr0' : K.set r u = 0 <;> by_cases hv1 : K.set v u = 1 <;> simp [hg0, hr0', hv1] <;> omega
      · by_cases hg0' : K.set g u = 0 <;> by_cases hv1 : K.set v u = 1 <;> simp [hr0, hg0', hv1] <;> omega
    have hkr := K.size r; have hkg := K.size g; omega
  omega

/-- **Validity of `kneserWeight` as a `WeakStrategy` for every gate `g ∈ N(r)`:** -/
theorem kneserWeight_valid {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s)
    (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hbinom : 4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s)
    {r g : V} (hgr : G.adj g r) :
    WeakStrategy G r (kneserWeight K s r g) := by
  refine ⟨by simp [kneserWeight], ?_⟩
  intro v hv_pos
  have hvr : v ≠ r := fun eq => by rw [eq] at hv_pos; simp [kneserWeight] at hv_pos
  by_cases hvg : v = g
  · subst hvg; exact ⟨r, hgr, .inl rfl⟩
  let a := total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0)
  let b := total A.verts (fun u => if K.set v u = 1 ∧ K.set g u = 1 then 1 else 0)
  let M := (k - s + 1) / 2
  have hwv_eq : kneserWeight K s r g v = kneserWeightVal k s a b := by
    simp only [kneserWeight, hvr, hvg, ↓reduceIte]; rfl
  have ha_lt : a < k := by
    have hle : a ≤ mass A (K.set v) := by
      unfold a mass; apply total_le_total; intro u _; split <;> omega
    have hkv := K.size v
    have hne : a ≠ k := fun eq => hvr ((overlap_eq_k_iff K v r).mp eq)
    omega
  have hab := overlap_sum_bounds K hord hgr (v := v)
  dsimp only at hab
  have ha_ne0 : a ≠ 0 := by
    intro ha0
    have hz : kneserWeight K s r g v = 0 := by
      rw [hwv_eq]; unfold kneserWeightVal; dsimp only; simp only [ha0, ↓reduceIte]
    omega
  have hDpos : 1 ≤ ladderDenom k s := ladderDenom_pos k s
  by_cases hhigh : k < a + s
  · -- Branch 1: High (`k < a + s`, `b = 0`) → parent is `g` (`w g = ladderDenom k s`)!
    have hb0 : b = 0 := by
      by_cases h0 : b = 0
      · exact h0
      · have hz : kneserWeight K s r g v = 0 := by
          rw [hwv_eq, kneserWeightVal_eval_high ha_ne0 hhigh]; simp [h0]
        omega
    have hvg_adj : G.adj v g := (overlap_eq_zero_iff_adj K v g).mp hb0
    have hch_ge2 : 2 ≤ choose (a + s) k := by
      have h1 : k + 1 ≤ a + s := by omega
      have h2 := choose_mono_left (s := k) h1
      have h3 : choose (k + 1) k = k + 1 := by
        rw [choose_symm (by omega : k ≤ k + 1), show k + 1 - k = 1 by omega, choose_one_right]
      omega
    obtain ⟨q, hq⟩ := choose_k_dvd k s (a + s) (by omega) (by omega)
    have hmul : 2 * (ladderDenom k s / choose (a + s) k) ≤ ladderDenom k s := by
      have hdiv : ladderDenom k s / choose (a + s) k = q := by
        rw [hq, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv, hq]; exact Nat.mul_le_mul_right q hch_ge2
    have hgr_ne : g ≠ r := fun eq => G.irrefl r (eq ▸ hgr)
    have hwg : kneserWeight K s r g g = ladderDenom k s := by simp [kneserWeight, hgr_ne]
    have hwv : kneserWeight K s r g v = ladderDenom k s / choose (a + s) k := by
      rw [hwv_eq, kneserWeightVal_eval_high ha_ne0 hhigh]; simp [hb0]
    exact ⟨g, hvg_adj, .inr (by rw [hwv, hwg]; exact hmul)⟩
  · by_cases hpiv : a + s = k ∧ b = 0
    · -- Branch 2: Pivot (`a + s = k`, `b = 0`) → parent is `g`!
      have hvg_adj : G.adj v g := (overlap_eq_zero_iff_adj K v g).mp hpiv.2
      have hgr_ne : g ≠ r := fun eq => G.irrefl r (eq ▸ hgr)
      have hwg : kneserWeight K s r g g = ladderDenom k s := by simp [kneserWeight, hgr_ne]
      have hwv : kneserWeight K s r g v = ladderDenom k s / 2 := by
        rw [hwv_eq, kneserWeightVal_eval_piv ha_ne0 hhigh hpiv]
      exact ⟨g, hvg_adj, .inr (by rw [hwv, hwg]; omega)⟩
    · by_cases heven : 1 ≤ a ∧ a ≤ M ∧ b = k - a
      · -- Branch 3: Even ladder (`1 ≤ a ≤ M`, `b = k - a`)!
        have hwv : kneserWeight K s r g v =
            if a + s = k then ladderDenom k s / (2 * choose (a + s) s)
            else ladderDenom k s / choose (a + s) s := by
          rw [hwv_eq, kneserWeightVal_eval_even ha_ne0 hhigh hpiv heven]
        by_cases has : a ≤ s
        · -- Subcase 3a (`a ≤ s`): parent is Pivot `(k - s, 0, s)` (`w = ladderDenom k s / 2`)!
          obtain ⟨y, hvy, hyr, hyg⟩ := exists_kneser_neighbor_with_overlap K hord hgr (v := v)
            (a' := k - s) (b' := 0) (c' := s) (by omega) (by omega) (by omega) (by omega)
          have hy_nr : y ≠ r := fun eq => by rw [eq, (overlap_eq_k_iff K r r).mpr rfl] at hyr; omega
          have hy_ng : y ≠ g := fun eq => by rw [eq, (overlap_eq_k_iff K g g).mpr rfl] at hyg; omega
          have hwy : kneserWeight K s r g y = ladderDenom k s / 2 := by
            simp only [kneserWeight, hy_nr, hy_ng, ↓reduceIte, hyr, hyg]
            exact kneserWeightVal_eval_piv (by omega) (by omega) ⟨by omega, rfl⟩
          have hch4 : 4 ≤ choose (a + s) s := by
            have h1 := choose_mono_left (s := s) (show s + 1 ≤ a + s by omega)
            have h2 : choose (s + 1) s = s + 1 := by
              rw [choose_symm (by omega : s ≤ s + 1), show s + 1 - s = 1 by omega, choose_one_right]
            omega
          obtain ⟨q, hq⟩ := two_mul_choose_s_dvd k s (a + s) (by omega) (by omega)
          have hD2 : ladderDenom k s / 2 = choose (a + s) s * q := by
            rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
          have h2le : 2 * kneserWeight K s r g v ≤ ladderDenom k s / 2 := by
            rw [hwv]
            split
            · have hdiv : ladderDenom k s / (2 * choose (a + s) s) = q := by
                rw [hq, Nat.mul_div_cancel_left _ (by omega)]
              rw [hdiv, hD2]; have := Nat.mul_le_mul_right q hch4; omega
            · have hdiv : ladderDenom k s / choose (a + s) s = 2 * q := by
                have hq' : ladderDenom k s = choose (a + s) s * (2 * q) := by
                  rw [hq, Nat.mul_assoc, Nat.mul_left_comm 2]
                rw [hq', Nat.mul_div_cancel_left _ (by omega)]
              rw [hdiv, hD2]; have := Nat.mul_le_mul_right q hch4; omega
          exact ⟨y, hvy, .inr (hwy ▸ h2le)⟩
        · -- Subcase 3b (`s < a ≤ M`): parent is Odd0 `(k - a, a - s, s)` (`w = D / (2 * C(a, s))`)!
          have hka_gt_M : M < k - a := by omega
          have hka_lt : (k - a) + s < k := by omega
          obtain ⟨y, hvy, hyr, hyg⟩ := exists_kneser_neighbor_with_overlap K hord hgr (v := v)
            (a' := k - a) (b' := a - s) (c' := s) (by omega) (by omega) (by omega) (by omega)
          have hy_nr : y ≠ r := fun eq => by rw [eq, (overlap_eq_k_iff K r r).mpr rfl] at hyr; omega
          have hy_ng : y ≠ g := fun eq => by rw [eq, (overlap_eq_k_iff K g g).mpr rfl] at hyg; omega
          have hwy : kneserWeight K s r g y = ladderDenom k s / (2 * choose a s) := by
            simp only [kneserWeight, hy_nr, hy_ng, ↓reduceIte, hyr, hyg]
            rw [kneserWeightVal_eval_odd0 (by omega) (by omega) (by omega) (by omega)
                ⟨hka_gt_M, hka_lt, by omega⟩, show k - (k - a) = a by omega]
          have h4ch : 4 * choose a s ≤ choose (a + s) s := four_choose_down heven.2.1 hbinom
          have hpos_a : 1 ≤ choose a s := choose_pos (by omega)
          have hpos_as : 1 ≤ choose (a + s) s := choose_pos (by omega)
          obtain ⟨q1, hq1⟩ := two_mul_choose_s_dvd k s (a + s) (by omega) hpos_as
          obtain ⟨q2, hq2⟩ := two_mul_choose_s_dvd k s a (by omega) hpos_a
          have hne_as : a + s ≠ k := by omega
          have hwv' : kneserWeight K s r g v = ladderDenom k s / choose (a + s) s := by rw [hwv]; simp [hne_as]
          have hdiv1 : ladderDenom k s / choose (a + s) s = 2 * q1 := by
            have hq' : ladderDenom k s = choose (a + s) s * (2 * q1) := by
              rw [hq1, Nat.mul_assoc, Nat.mul_left_comm 2]
            rw [hq', Nat.mul_div_cancel_left _ hpos_as]
          have hdiv2 : ladderDenom k s / (2 * choose a s) = q2 := by
            rw [hq2, Nat.mul_div_cancel_left _ (by omega)]
          have h2le : 2 * (2 * q1) ≤ q2 := by
            have hmul_eq : (2 * choose a s) * (4 * q1) ≤ (2 * choose a s) * q2 := by
              rw [← hq2, hq1]
              have hL : 2 * choose a s * (4 * q1) = 2 * ((4 * choose a s) * q1) := by
                rw [Nat.mul_assoc 2, Nat.mul_left_comm (choose a s) 4, ← Nat.mul_assoc 4]
              rw [hL, Nat.mul_assoc 2]
              exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q1 h4ch)
            have := Nat.le_of_mul_le_mul_left hmul_eq (by omega)
            omega
          exact ⟨y, hvy, .inr (by rw [hwv', hwy, hdiv1, hdiv2]; exact h2le)⟩
      · by_cases hodd0 : M < a ∧ a + s < k ∧ b = k - a - s
        · -- Branch 4: Odd0 (`M < a`, `a + s < k`, `b = k - a - s`) → parent is Even `(b, k - b, 0)`!
          have hb_pos : 1 ≤ b := by omega
          have hb_leM : b ≤ M := by omega
          have hne_bs : b + s ≠ k := by omega
          obtain ⟨y, hvy, hyr, hyg⟩ := exists_kneser_neighbor_with_overlap K hord hgr (v := v)
            (a' := b) (b' := k - b) (c' := 0) (by omega) (by omega) (by omega) (by omega)
          have hy_nr : y ≠ r := fun eq => by rw [eq, (overlap_eq_k_iff K r r).mpr rfl] at hyr; omega
          have hy_ng : y ≠ g := fun eq => by rw [eq, (overlap_eq_k_iff K g g).mpr rfl] at hyg; omega
          have hwy : kneserWeight K s r g y = ladderDenom k s / choose (k - a) s := by
            simp only [kneserWeight, hy_nr, hy_ng, ↓reduceIte, hyr, hyg]
            rw [kneserWeightVal_eval_even (by omega) (by omega) (by omega) ⟨hb_pos, hb_leM, rfl⟩]
            simp only [hne_bs, ↓reduceIte]
            rw [show b + s = k - a by omega]
          have hwv : kneserWeight K s r g v = ladderDenom k s / (2 * choose (k - a) s) := by
            rw [hwv_eq, kneserWeightVal_eval_odd0 ha_ne0 hhigh hpiv heven hodd0]
          have hpos_ka : 1 ≤ choose (k - a) s := choose_pos (by omega)
          obtain ⟨q, hq⟩ := two_mul_choose_s_dvd k s (k - a) (by omega) hpos_ka
          have hdiv1 : ladderDenom k s / (2 * choose (k - a) s) = q := by
            rw [hq, Nat.mul_div_cancel_left _ (by omega)]
          have hdiv2 : ladderDenom k s / choose (k - a) s = 2 * q := by
            have hq' : ladderDenom k s = choose (k - a) s * (2 * q) := by
              rw [hq, Nat.mul_assoc, Nat.mul_left_comm 2]
            rw [hq', Nat.mul_div_cancel_left _ hpos_ka]
          exact ⟨y, hvy, .inr (by rw [hwv, hwy, hdiv1, hdiv2]; omega)⟩
        · -- Branch 5: Odd1 (`M < a`, `a + s ≤ k`, `b = k - a - s + 1`) → parent is Even `(b, k - b, 0)`!
          have hodd1 : M < a ∧ a + s ≤ k ∧ b = k - a - s + 1 := by
            by_cases h5 : M < a ∧ a + s ≤ k ∧ b = k - a - s + 1
            · exact h5
            · have hz : kneserWeight K s r g v = 0 := by
                rw [hwv_eq, kneserWeightVal_eval_else ha_ne0 hhigh hpiv heven hodd0 h5]
              omega
          have hb_pos : 1 ≤ b := by omega
          have hb_leM : b ≤ M := by omega
          have hne_bs : b + s ≠ k := by omega
          obtain ⟨y, hvy, hyr, hyg⟩ := exists_kneser_neighbor_with_overlap K hord hgr (v := v)
            (a' := b) (b' := k - b) (c' := 0) (by omega) (by omega) (by omega) (by omega)
          have hy_nr : y ≠ r := fun eq => by rw [eq, (overlap_eq_k_iff K r r).mpr rfl] at hyr; omega
          have hy_ng : y ≠ g := fun eq => by rw [eq, (overlap_eq_k_iff K g g).mpr rfl] at hyg; omega
          have hwy : kneserWeight K s r g y = ladderDenom k s / choose (k - a + 1) s := by
            simp only [kneserWeight, hy_nr, hy_ng, ↓reduceIte, hyr, hyg]
            rw [kneserWeightVal_eval_even (by omega) (by omega) (by omega) ⟨hb_pos, hb_leM, rfl⟩]
            simp only [hne_bs, ↓reduceIte]
            rw [show b + s = k - a + 1 by omega]
          have hwv : kneserWeight K s r g v =
              ladderDenom k s / (2 * (choose (k - a) (s - 1) * (a + s))) := by
            rw [hwv_eq, kneserWeightVal_eval_odd1 ha_ne0 hhigh hpiv heven hodd0 hodd1]
          have hpos_p : 1 ≤ choose (k - a) (s - 1) := choose_pos (by omega)
          have hpos_as : 1 ≤ a + s := by omega
          have hpos_c : 1 ≤ choose (k - a + 1) s := choose_pos (by omega)
          have hpos_den : 0 < 2 * (choose (k - a) (s - 1) * (a + s)) :=
            Nat.mul_pos (by decide) (Nat.mul_pos hpos_p hpos_as)
          obtain ⟨q1, hq1⟩ := two_mul_choose_pred_mul_dvd k s (k - a) (a + s) (by omega) (by omega) hpos_p hpos_as
          obtain ⟨q2, hq2⟩ := two_mul_choose_s_dvd k s (k - a + 1) (by omega) hpos_c
          have hdiv1 : ladderDenom k s / (2 * (choose (k - a) (s - 1) * (a + s))) = q1 := by
            rw [hq1, Nat.mul_div_cancel_left _ hpos_den]
          have hdiv2 : ladderDenom k s / choose (k - a + 1) s = 2 * q2 := by
            have hq' : ladderDenom k s = choose (k - a + 1) s * (2 * q2) := by
              rw [hq2, Nat.mul_assoc, Nat.mul_left_comm 2]
            rw [hq', Nat.mul_div_cancel_left _ hpos_c]
          have hineq : choose (k - a + 1) s ≤ choose (k - a) (s - 1) * (a + s) := by
            have habs := mul_choose_succ_eq (k - a) s (by omega)
            have hlin : k - a + 1 ≤ s * (a + s) := by
              have h2a : k - s + 1 ≤ 2 * a := by omega
              have h3s : 3 * (a + s) ≤ s * (a + s) := Nat.mul_le_mul_right (a + s) hs
              omega
            have h1 : s * choose (k - a + 1) s ≤ s * (choose (k - a) (s - 1) * (a + s)) := by
              rw [habs, Nat.mul_left_comm s, Nat.mul_comm (choose (k - a) (s - 1))]
              exact Nat.mul_le_mul_right _ hlin
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          have hq1_le : q1 ≤ q2 := by
            have hmul : (2 * (choose (k - a) (s - 1) * (a + s))) * q1 ≤
                (2 * (choose (k - a) (s - 1) * (a + s))) * q2 := by
              rw [← hq1, hq2]
              exact Nat.mul_le_mul_right q2 (Nat.mul_le_mul_left 2 hineq)
            exact Nat.le_of_mul_le_mul_left hmul hpos_den
          exact ⟨y, hvy, .inr (by rw [hwv, hwy, hdiv1, hdiv2]; omega)⟩

/-- Helper: sum of a function depending only on gate overlap `b` over all gates `g ∈ N(r)`
    for a single target overlap `b0`. -/
private theorem sum_gates_single_b {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (r v : V) (b0 val : Nat) :
    let a := total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0)
    total (G.verts.filter (fun g => decide (G.adj g r)))
      (fun g => if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b0 then val else 0) =
    choose (k - a) b0 * choose (a + s) (k - b0) * val := by
  classical
  intro a
  have h1 : total (G.verts.filter (fun g => decide (G.adj g r)))
      (fun g => if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b0 then val else 0) =
      (G.verts.filter (fun g => decide (G.adj g r ∧
        total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b0))).length * val := by
    rw [filter_len_eq_total_prop, Nat.mul_comm, ← total_scale_left]
    have hgen : ∀ (xs : List V),
        total (xs.filter (fun g => decide (G.adj g r)))
          (fun g => if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b0 then val else 0) =
        total xs (fun g => val * if G.adj g r ∧
          total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b0 then 1 else 0) := by
      intro xs; induction xs with
      | nil => simp [total_nil]
      | cons g rest ih =>
        by_cases hgr : G.adj g r
        · by_cases hb : total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = b0
          · simp [hgr, hb, total_cons, ih]
          · simp [hgr, hb, total_cons, ih]
        · simp [hgr, total_cons, ih]
    exact hgen G.verts
  rw [h1, kneser_gate_overlap_count K hord r v b0]

omit [DecidableEq V] [DecidableEq U] in
private theorem overlap_symm {G : Graph V} {A : Graph U} {k : Nat} (K : KneserSets G A k)
    (v g : V) :
    total A.verts (fun u => if K.set v u = 1 ∧ K.set g u = 1 then 1 else 0) =
    total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) := by
  apply total_congr; intro u _; by_cases h1 : K.set v u = 1 <;> by_cases h2 : K.set g u = 1 <;> simp [h1, h2]

/-- **Exact Constant-Sum Evaluation:**
    Summing `kneserWeight K s r g v` over all gates `g ∈ N(r)` equals `ladderDenom k s`
    for **EVERY** vertex `v ≠ r`! -/
theorem kneserWeight_sum_const {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hk : 1 ≤ k) (hs : 3 ≤ s)
    (r v : V) (hvr : v ≠ r) :
    total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => kneserWeight K s r g v) =
    ladderDenom k s := by
  classical
  let a := total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0)
  let M := (k - s + 1) / 2
  have ha_lt : a < k := by
    have hle : a ≤ mass A (K.set v) := by
      unfold a mass; apply total_le_total; intro u _; split <;> omega
    have hkv := K.size v
    have hne : a ≠ k := fun eq => hvr ((overlap_eq_k_iff K v r).mp eq)
    omega
  by_cases ha0 : a = 0
  · -- Case 0: `v ∈ N(r)` (gate!) → only `g = v` contributes `ladderDenom k s`.
    have hv_adj : G.adj v r := (overlap_eq_zero_iff_adj K v r).mp ha0
    have hcongr : total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => kneserWeight K s r g v) =
        total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => if g = v then ladderDenom k s else 0) := by
      apply total_congr; intro g _
      by_cases hgv : g = v
      · subst hgv; simp [kneserWeight, hvr]
      · simp only [kneserWeight, hvr, Ne.symm hgv, ↓reduceIte]
        have ha' : total A.verts (fun u => if K.set v u = 1 ∧ K.set r u = 1 then 1 else 0) = 0 := ha0
        simp [kneserWeightVal, ha', hgv]
    rw [hcongr]
    have h1 : total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => if g = v then ladderDenom k s else 0) =
        total G.verts (fun g => if g = v then ladderDenom k s else 0) := by
      have hgen : ∀ (xs : List V),
          total (xs.filter (fun g => decide (G.adj g r))) (fun g => if g = v then ladderDenom k s else 0) =
          total xs (fun g => if g = v then ladderDenom k s else 0) := by
        intro xs; induction xs with
        | nil => simp [total_nil]
        | cons x rest ih =>
          by_cases hxr : G.adj x r
          · simp [hxr, total_cons, ih]
          · have hxv : x ≠ v := fun eq => hxr (eq ▸ hv_adj)
            simp [hxr, hxv, total_cons, ih]
      exact hgen G.verts
    rw [h1]
    have hm := mass_single G v (ladderDenom k s); unfold mass single at hm; exact hm
  · -- Now `1 ≤ a < k`, so `v ≠ g` for every gate `g ∈ N(r)`!
    have hv_ng : ∀ g ∈ G.verts.filter (fun g => decide (G.adj g r)), v ≠ g := by
      intro g hg eq
      subst eq
      have hadj : G.adj v r := of_decide_eq_true (List.mem_filter.mp hg).2
      exact ha0 ((overlap_eq_zero_iff_adj K v r).mpr hadj)
    by_cases hhigh : k < a + s
    · -- Case 1: High (`k < a + s`)
      have hcongr : total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => kneserWeight K s r g v) =
          total (G.verts.filter (fun g => decide (G.adj g r)))
            (fun g => if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = 0
              then ladderDenom k s / choose (a + s) k else 0) := by
        apply total_congr; intro g hg
        simp only [kneserWeight, hvr, hv_ng g hg, ↓reduceIte]
        rw [overlap_symm K v g]
        show kneserWeightVal k s a _ = _
        simp [kneserWeightVal, ha0, hhigh]
      rw [hcongr, sum_gates_single_b K hord r v 0 (ladderDenom k s / choose (a + s) k)]
      simp only [choose_zero_right, Nat.sub_zero, Nat.one_mul]
      have hpos : 1 ≤ choose (a + s) k := choose_pos (by omega)
      exact Nat.mul_div_cancel' (choose_k_dvd k s (a + s) (by omega) hpos)
    · by_cases ha_leM : a ≤ M
      · by_cases hpiv : a + s = k
        · -- Subcase 2a (`a + s = k` and `a ≤ M`)
          have hcongr : total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => kneserWeight K s r g v) =
              total (G.verts.filter (fun g => decide (G.adj g r)))
                (fun g => (if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = 0
                    then ladderDenom k s / 2 else 0) +
                  (if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = k - a
                    then ladderDenom k s / (2 * choose (a + s) s) else 0)) := by
            apply total_congr; intro g hg
            simp only [kneserWeight, hvr, hv_ng g hg, ↓reduceIte]
            rw [overlap_symm K v g]
            show kneserWeightVal k s a _ = _
            let b := total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0)
            show kneserWeightVal k s a b =
              (if b = 0 then ladderDenom k s / 2 else 0) +
              (if b = k - a then ladderDenom k s / (2 * choose (a + s) s) else 0)
            by_cases hb0 : b = 0
            · have h0ne : ¬((0 : Nat) = k - a) := by omega
              rw [kneserWeightVal_eval_piv ha0 hhigh ⟨hpiv, hb0⟩]
              simp [hb0, h0ne]
            · by_cases hbka : b = k - a
              · have hkane : ¬(k - a = 0) := by omega
                rw [kneserWeightVal_eval_even ha0 hhigh (by omega) ⟨by omega, ha_leM, hbka⟩]
                simp [hpiv, hbka, hkane]
              · rw [kneserWeightVal_eval_else ha0 hhigh (by omega) (by omega) (by omega) (by omega)]
                simp [hb0, hbka]
          rw [hcongr, total_add, sum_gates_single_b K hord r v 0 (ladderDenom k s / 2),
              sum_gates_single_b K hord r v (k - a) (ladderDenom k s / (2 * choose (a + s) s))]
          have h1 : choose (k - a) 0 * choose (a + s) (k - 0) = 1 := by
            rw [choose_zero_right, Nat.sub_zero, hpiv, choose_self]
          have h2 : choose (k - a) (k - a) * choose (a + s) (k - (k - a)) = choose (a + s) s := by
            rw [choose_self, Nat.one_mul, show k - (k - a) = a by omega,
                choose_symm (by omega : a ≤ a + s), show a + s - a = s by omega]
          rw [h1, Nat.one_mul, h2]
          obtain ⟨q, hq⟩ := two_mul_choose_s_dvd k s (a + s) (by omega) (choose_pos (by omega))
          have hD2 : ladderDenom k s / 2 = choose (a + s) s * q := by
            rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
          have hDiv : ladderDenom k s / (2 * choose (a + s) s) = q := by
            rw [hq, Nat.mul_div_cancel_left _ (by have := choose_pos (show s ≤ a + s by omega); omega)]
          have hq' : ladderDenom k s = 2 * (choose (a + s) s * q) := by
            rw [hq, Nat.mul_assoc]
          rw [hD2, hDiv, hq']; omega
        · -- Subcase 2b (`1 ≤ a ≤ M`, `a + s < k`)
          have hcongr : total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => kneserWeight K s r g v) =
              total (G.verts.filter (fun g => decide (G.adj g r)))
                (fun g => if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = k - a
                  then ladderDenom k s / choose (a + s) s else 0) := by
            apply total_congr; intro g hg
            simp only [kneserWeight, hvr, hv_ng g hg, ↓reduceIte]
            rw [overlap_symm K v g]
            let b := total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0)
            show kneserWeightVal k s a b = if b = k - a then ladderDenom k s / choose (a + s) s else 0
            by_cases hbka : b = k - a
            · rw [kneserWeightVal_eval_even ha0 hhigh (by omega) ⟨by omega, ha_leM, hbka⟩]
              simp [hpiv, hbka]
            · rw [kneserWeightVal_eval_else ha0 hhigh (by omega) (by omega) (by omega) (by omega)]
              simp [hbka]
          rw [hcongr, sum_gates_single_b K hord r v (k - a) (ladderDenom k s / choose (a + s) s)]
          have h2 : choose (k - a) (k - a) * choose (a + s) (k - (k - a)) = choose (a + s) s := by
            rw [choose_self, Nat.one_mul, show k - (k - a) = a by omega,
                choose_symm (by omega : a ≤ a + s), show a + s - a = s by omega]
          rw [h2]
          have hdvd := Nat.dvd_trans (Nat.dvd_mul_left (choose (a + s) s) 2)
            (two_mul_choose_s_dvd k s (a + s) (by omega) (choose_pos (by omega)))
          exact Nat.mul_div_cancel' hdvd
      · -- Case 3: Odd ladder (`M < a`, `a + s ≤ k`)
        have hMlt : M < a := by omega
        have has_le : a + s ≤ k := by omega
        have hcongr : total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => kneserWeight K s r g v) =
            total (G.verts.filter (fun g => decide (G.adj g r)))
              (fun g => (if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = k - a - s
                  then ladderDenom k s / (2 * choose (k - a) s) else 0) +
                (if total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0) = k - a - s + 1
                  then ladderDenom k s / (2 * (choose (k - a) (s - 1) * (a + s))) else 0)) := by
          apply total_congr; intro g hg
          simp only [kneserWeight, hvr, hv_ng g hg, ↓reduceIte]
          rw [overlap_symm K v g]
          let b := total A.verts (fun u => if K.set g u = 1 ∧ K.set v u = 1 then 1 else 0)
          show kneserWeightVal k s a b =
            (if b = k - a - s then ladderDenom k s / (2 * choose (k - a) s) else 0) +
            (if b = k - a - s + 1 then ladderDenom k s / (2 * (choose (k - a) (s - 1) * (a + s))) else 0)
          by_cases hb0 : b = k - a - s
          · by_cases heq : a + s = k
            · have hb_zero : b = 0 := by omega
              have hch1 : choose (k - a) s = 1 := by
                rw [show k - a = s by omega, choose_self]
              rw [kneserWeightVal_eval_piv ha0 hhigh ⟨heq, hb_zero⟩]
              simp [hb0, hch1]
            · rw [kneserWeightVal_eval_odd0 ha0 hhigh (by omega) (by omega) ⟨hMlt, by omega, hb0⟩]
              simp [hb0]
          · by_cases hb1 : b = k - a - s + 1
            · rw [kneserWeightVal_eval_odd1 ha0 hhigh (by omega) (by omega) (by omega) ⟨hMlt, has_le, hb1⟩]
              simp [hb1]
            · rw [kneserWeightVal_eval_else ha0 hhigh (by omega) (by omega) (by omega) (by omega)]
              simp [hb0, hb1]
        rw [hcongr, total_add,
            sum_gates_single_b K hord r v (k - a - s) (ladderDenom k s / (2 * choose (k - a) s)),
            sum_gates_single_b K hord r v (k - a - s + 1) (ladderDenom k s / (2 * (choose (k - a) (s - 1) * (a + s))))]
        have h1 : choose (k - a) (k - a - s) * choose (a + s) (k - (k - a - s)) =
            choose (k - a) s := by
          rw [show k - (k - a - s) = a + s by omega, choose_self, Nat.mul_one,
              choose_symm (by omega : k - a - s ≤ k - a), show k - a - (k - a - s) = s by omega]
        have h2 : choose (k - a) (k - a - s + 1) * choose (a + s) (k - (k - a - s + 1)) =
            choose (k - a) (s - 1) * (a + s) := by
          rw [show k - (k - a - s + 1) = a + s - 1 by omega,
              choose_symm (by omega : k - a - s + 1 ≤ k - a),
              show k - a - (k - a - s + 1) = s - 1 by omega,
              choose_symm (by omega : a + s - 1 ≤ a + s),
              show a + s - (a + s - 1) = 1 by omega, choose_one_right]
        rw [h1, h2]
        have hpos1 : 1 ≤ choose (k - a) s := choose_pos (by omega)
        have hpos2 : 1 ≤ choose (k - a) (s - 1) := choose_pos (by omega)
        have hpos_den2 : 0 < 2 * (choose (k - a) (s - 1) * (a + s)) :=
          Nat.mul_pos (by decide) (Nat.mul_pos hpos2 (by omega))
        obtain ⟨q1, hq1⟩ := two_mul_choose_s_dvd k s (k - a) (by omega) hpos1
        obtain ⟨q2, hq2⟩ := two_mul_choose_pred_mul_dvd k s (k - a) (a + s) (by omega) (by omega) hpos2 (by omega)
        have hdiv1 : ladderDenom k s / (2 * choose (k - a) s) = q1 := by
          rw [hq1, Nat.mul_div_cancel_left _ (by omega)]
        have hdiv2 : ladderDenom k s / (2 * (choose (k - a) (s - 1) * (a + s))) = q2 := by
          rw [hq2, Nat.mul_div_cancel_left _ hpos_den2]
        rw [hdiv1, hdiv2]
        have hA : 2 * (choose (k - a) s * q1) = ladderDenom k s := by rw [← Nat.mul_assoc]; exact hq1.symm
        have hB : 2 * (choose (k - a) (s - 1) * (a + s) * q2) = ladderDenom k s := by
          rw [← Nat.mul_assoc]; exact hq2.symm
        omega

/-- Connectivity of `K(2k + s, k)` for `1 ≤ s`, `1 ≤ k`, proved directly from the `WeakStrategy`! -/
theorem kneser_connected_of_weight {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hbinom : 4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s) :
    Connected G := by
  classical
  have hto : ∀ r x : V, ∃ n, WalkLen G x r n := by
    intro r x
    by_cases hxr : x = r
    · subst hxr; exact ⟨0, .refl x⟩
    have hsum := kneserWeight_sum_const K hord hk hs r x hxr
    have hDpos : 1 ≤ ladderDenom k s := ladderDenom_pos k s
    have hex_g : ∃ g ∈ G.verts.filter (fun g => decide (G.adj g r)), 1 ≤ kneserWeight K s r g x := by
      apply Classical.byContradiction; intro hno
      have hz : total (G.verts.filter (fun g => decide (G.adj g r))) (fun g => kneserWeight K s r g x) = 0 := by
        apply total_zero_of_all_zero; intro g hg
        exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt fun hpos => hno ⟨g, hg, hpos⟩)
      omega
    obtain ⟨g, hg, hwx⟩ := hex_g
    have hgr : G.adj g r := of_decide_eq_true (List.mem_filter.mp hg).2
    have hstrat := kneserWeight_valid K hord hk hs hbinom hgr
    have hcap : ∀ v, kneserWeight K s r g v ≤ ladderDenom k s := by
      intro v; unfold kneserWeight
      by_cases h1 : v = r
      · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v = g
        · simp only [h2, ↓reduceIte]; exact Nat.le_refl _
        · simp only [h2, ↓reduceIte]; exact kneserWeightVal_le k s _ _
    have hwalk : ∀ u, 1 ≤ kneserWeight K s r g u → ∃ n, WalkLen G u r n := by
      intro u hwu
      induction hm : ladderDenom k s - kneserWeight K s r g u using Nat.strongRecOn generalizing u with
      | ind m ih =>
        obtain ⟨y, hadj, hpar⟩ := hstrat.parent u hwu
        rcases hpar with rfl | h2w
        · exact ⟨1, .step hadj (.refl y)⟩
        · have hcu := hcap u
          have hcy := hcap y
          obtain ⟨n, hw⟩ := ih (ladderDenom k s - kneserWeight K s r g y) (by omega) y (by omega) rfl
          exact ⟨n + 1, .step hadj hw⟩
    exact hwalk x hwx
  intro u v
  exact hto v u

/-- **Main Binomial-Condition Kneser Class-0 Theorem (Arbitrary Diameter!):**
    For EVERY Kneser graph `K(2k + s, k)` with `1 ≤ k`, `3 ≤ s`, and
    `4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s`,
    `G` is connected and Class 0: `piK G _ 1 = G.order` and `∀ r, piRooted G _ r 1 = G.order`! -/
theorem kneser_class_zero_binom {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hbinom : 4 * choose ((k - s + 1) / 2) s ≤ choose ((k - s + 1) / 2 + s) s) :
    Connected G ∧ HasExactPrice G G.order ∧ ∀ r, HasExactRootedPrice G r 1 G.order := by
  classical
  have hcon : Connected G := kneser_connected_of_weight K hord hk hs hbinom
  have hupper : HasUpperPrice G G.order := by
    intro r
    let L : List (Board V) := (G.verts.filter (fun g => decide (G.adj g r))).map (fun g => kneserWeight K s r g)
    have hstrat : ∀ w ∈ L, WeakStrategy G r w := by
      intro w hw
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      have hgr : G.adj g r := of_decide_eq_true (List.mem_filter.mp hg).2
      exact kneserWeight_valid K hord hk hs hbinom hgr
    have hconst : ∀ x, x ≠ r → total L (fun w => w x) = ladderDenom k s := by
      intro x hxr
      have hmap : ∀ (xs : List V), total (xs.map (fun g => kneserWeight K s r g)) (fun w => w x) =
          total xs (fun g => kneserWeight K s r g x) := by
        intro xs; induction xs with | nil => rfl | cons a rest ih => simp [total_cons, ih]
      rw [hmap]
      exact kneserWeight_sum_const K hord hk hs r x hxr
    exact class_zero_of_constant_sum L (ladderDenom k s) (ladderDenom_pos k s) hstrat hconst
  have hexact : ∀ r : V, piRooted G hcon r 1 = G.order ∧ piK G hcon 1 = G.order := by
    intro r
    have h1 := piRooted_ge_order G hcon r
    have h2 := piRooted_le_piK G hcon r 1
    have h3 := piK_le_of_upper G hcon 1 hupper
    omega
  have hmass1 : mass A (fun _ => 1) = A.order := by unfold Graph.order mass; rw [total_const, Nat.mul_one]
  obtain ⟨B, hle, hmk⟩ := trim_board A (fun _ => 1) k (by omega)
  obtain ⟨v0, _⟩ := K.full B hle hmk
  refine ⟨hcon, ?_, ?_⟩
  · rw [← (hexact v0).2]; exact piK_spec G hcon 1
  · intro r; rw [← (hexact r).1]; exact piRooted_spec G hcon r 1

/-- **Headline Quadratic-in-`s` Kneser Class-0 Theorem (Clean Arithmetic Hypothesis!):**
    For EVERY Kneser graph `K(2k + s, k)` with `1 ≤ k`, `3 ≤ s`, and `k ≤ s * s + s - 1`
    (covering arbitrarily large diameter `diam ~ s + 1`, far beyond `diam ≤ 3`!),
    `G` is connected and Class 0! -/
theorem kneser_class_zero_quadratic {G : Graph V} {A : Graph U} {k s : Nat}
    (K : KneserSets G A k) (hord : A.order = 2 * k + s) (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hquad : k ≤ s * s + s - 1) :
    Connected G ∧ HasExactPrice G G.order ∧ ∀ r, HasExactRootedPrice G r 1 G.order := by
  have h2M : 2 * ((k - s + 1) / 2) ≤ s * s := by omega
  exact kneser_class_zero_binom K hord hk hs (quad_implies_binom hs h2M)

end KneserMain

end Prepub.KneserClassZero
