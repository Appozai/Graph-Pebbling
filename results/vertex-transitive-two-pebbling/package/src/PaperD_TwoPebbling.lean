import PebblingCore
import Splitting

/-!
# Paper D · Part 1: Two-Pebbling, Odd Two-Pebbling, Connectivity, and `L_13`

Zero-Mathlib, core Lean 4.34.1 formalization of:
- **Definitions:** Rooted & global 2PP, odd-2PP, odd-`t`-PP, `PZL-2PP`, `ZL-2PP`,
  `k`-step `PZL-2PP`, true-twin freedom, `k`-connectivity, exact parity/hole/pair identities.
- **Universal Arc-Flow Equivalence:** `coversDist_iff_flowCovers` (`CoversDist G C D ↔ FlowCovers G C D`).
- **Universal Structural Theorems:**
  - Odd-2PP failure structure (`c_min`, distance-1/2 exclusions, `ecc ≤ 2 ⇒ rooted odd-2PP`)
  - `thm_diam2_two_common_nbrs_class0` (reusable Class-0 theorem for `ecc ≤ 2` roots with `≥ 2` common neighbors)
  - Odd-`t`-PP peeling for `t ≥ 4` & even composition of rooted odd-2PP
  - `F_0` pair-mass monotonicity barrier & full `2PP → odd-2PP → 1-step PZL → PZL → ZL → prism ≤ 2p` hierarchy
  - Universal connectivity hole bound (`h(B) ≥ κ(G)`, `|⌊B/2⌋| ≥ κ+1`, sharpened `μ_odd` & `c_min`) via split-vertex 2-flow augmentation
  - `μ_odd > 3/2 p` lifts to `G □ K_{1,m}` and `G □ K_n`, plus `h_u(B_2) ≥ 2` `K_2 → K_n` lift
  - Rooted odd-2PP closure of leaf-rooted claw `G □ K_{1,3}` (`π ≤ 5π`)
  - Exact single-graph signed-transfer prism duality on `G □ K_2`
- **Sharpness Example:** Literal 8-vertex 13-edge `L13_Graph`: `|V \ N[1]| = 5`, `HasExactRootedPrice L13_Graph 1 1 8`,
  and `C_2 = [0,0,0,1,9,1,1,1]` fails `2 e_1`.
-/

namespace GraphPebbling.PaperD

open GraphPebbling.Core

/-! ## 0. Small Core List Helpers (Zero Mathlib) -/

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases p a
    · exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

theorem nodup_sub_length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.Mem.head rest)
    let p : α → Bool := fun z => decide (z ≠ a)
    let ys' := ys.filter p
    have hlt : ys'.length < ys.length := by
      have haux : ∀ l : List α, a ∈ l → (l.filter p).length < l.length := by
        intro l hl; induction l with
        | nil => cases hl
        | cons b t iht =>
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hl with rfl | ht
          · have hpa : p a = false := by simp [p]
            rw [hpa]; simp only [Bool.false_eq_true, ↓reduceIte]
            have := List.length_filter_le p t; omega
          · have hrec := iht ht
            cases hpb : p b
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte, List.length_cons]; omega
      exact haux ys ha
    have hsub' : ∀ x ∈ rest, x ∈ ys' := fun x hx =>
      List.mem_filter.mpr ⟨hsub x (List.Mem.tail a hx), decide_eq_true (fun h => hnd.1 (h ▸ hx))⟩
    have := ih hnd.2 hsub'
    simp only [List.length_cons]; omega

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

theorem filter_len_eq_total_prop {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.filter (fun x => decide (P x))).length = total l (fun x => if P x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, total_cons]
    by_cases h : P a
    · simp only [h, decide_true, ↓reduceIte, List.length_cons, ih]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]

/-! ## 1. Definitions & Exact Parity / Hole / Pair Identities -/

def zeroCount {V : Type} (G : Graph V) (B : Board V) : Nat :=
  (G.verts.filter (fun v => decide (B v = 0))).length

def evenPileCount {V : Type} (G : Graph V) (B : Board V) : Nat :=
  (G.verts.filter (fun v => decide (2 ≤ B v ∧ B v % 2 = 0))).length

def ceilHalfMass {V : Type} (G : Graph V) (B : Board V) : Nat :=
  total G.verts (fun v => (B v + 1) / 2)

/-- Standard Chung rooted 2-pebbling property at `(G, r)`:
    `|B| + |supp(B)| ≥ 2 π(G, r) + 1 ⇒ Delivers G B r 2`. -/
def HasRooted2PP {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) (r : V) : Prop :=
  ∀ B : Board V, 2 * piRooted G hconn r 1 + 1 ≤ mass G B + supportSize G B → Delivers G B r 2

/-- Global standard 2-pebbling property:
    `∀ r, |B| + |supp(B)| ≥ 2 π(G) + 1 ⇒ Delivers G B r 2`. -/
def HasGlobal2PP {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) : Prop :=
  ∀ r : V, ∀ B : Board V, 2 * piK G hconn 1 + 1 ≤ mass G B + supportSize G B → Delivers G B r 2

/-- Rooted odd-`t`-pebbling property at `(r, p)` (`p ≥ π(G, r)`):
    `|B| + o(B) ≥ t * p + 1 ⇒ Delivers G B r t`. -/
def HasRootedOddTPP {V : Type} (G : Graph V) (r : V) (p t : Nat) : Prop :=
  ∀ B : Board V, t * p + 1 ≤ mass G B + oddCount G B → Delivers G B r t

/-- Rooted standard `t`-pebbling property at `(r, p)`. -/
def HasRootedStdTPP {V : Type} (G : Graph V) (r : V) (p t : Nat) : Prop :=
  ∀ B : Board V, t * p + 1 ≤ mass G B + supportSize G B → Delivers G B r t

/-- Wang's rooted odd 2-pebbling property at `(G, r)`:
    `|B| + o(B) ≥ 2 π(G, r) + 1 ⇒ Delivers G B r 2`. -/
def HasRootedOdd2PP {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) (r : V) : Prop :=
  HasRootedOddTPP G r (piRooted G hconn r 1) 2

/-- Global odd 2-pebbling property:
    `∀ r, |B| + o(B) ≥ 2 π(G) + 1 ⇒ Delivers G B r 2`. -/
def HasGlobalOdd2PP {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) : Prop :=
  ∀ r : V, HasRootedOddTPP G r (piK G hconn 1) 2

/-- A rooted odd-2PP failure at `(r, p)`: `¬ Delivers G B r 2` and `|B| + o(B) ≥ 2p + 1`. -/
def IsOdd2PPFailure {V : Type} (G : Graph V) (r : V) (p : Nat) (B : Board V) : Prop :=
  ¬ Delivers G B r 2 ∧ 2 * p + 1 ≤ mass G B + oddCount G B

/-- Half-deficit `k(B) = ⌈B/2⌉ - p`. -/
def halfDeficit {V : Type} (G : Graph V) (p : Nat) (B : Board V) : Nat :=
  ceilHalfMass G B - p

/-- Single-pebble repair set `S_1(B, r)`. -/
def repairSet1 {V : Type} [DecidableEq V] (G : Graph V) (r : V) (B : Board V) (u : V) : Prop :=
  Delivers G (addBoard B (single u 1)) r 2

/-- True twin: adjacent pair `u ~ v` with identical closed neighborhoods. -/
def HasTrueTwin {V : Type} (G : Graph V) : Prop :=
  ∃ u v : V, G.adj u v ∧ ∀ w : V, (w = u ∨ G.adj w u) ↔ (w = v ∨ G.adj w v)

def IsTrueTwinFree {V : Type} (G : Graph V) : Prop := ¬ HasTrueTwin G

/-- Walk avoiding a forbidden vertex list `S`. -/
inductive WalkAvoid {V : Type} (G : Graph V) (S : List V) : V → V → Prop where
  | refl {u : V} : u ∉ S → WalkAvoid G S u u
  | step {u v w : V} : u ∉ S → G.adj u v → WalkAvoid G S v w → WalkAvoid G S u w

theorem walkAvoid_trans {V : Type} {G : Graph V} {S : List V} {u v w : V}
    (h1 : WalkAvoid G S u v) (h2 : WalkAvoid G S v w) : WalkAvoid G S u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hadj _ ih => exact .step hu hadj (ih h2)

theorem walkAvoid_symm {V : Type} {G : Graph V} {S : List V} {u v : V}
    (h : WalkAvoid G S u v) : WalkAvoid G S v u := by
  induction h with
  | refl hu => exact .refl hu
  | @step a b c ha hadj hbc ih =>
    have hb : b ∉ S := by cases hbc with | refl h' => exact h' | step h' _ _ => exact h'
    exact walkAvoid_trans ih (.step hb (G.symm hadj) (.refl ha))

/-- Standard vertex `k`-connectivity: `k + 1 ≤ |V|` and deleting any `< k` vertices leaves a connected graph. -/
def IsKConnected {V : Type} (G : Graph V) (k : Nat) : Prop :=
  k + 1 ≤ G.order ∧
  ∀ S : List V, S.length < k → ∀ u v : V, u ∉ S → v ∉ S → WalkAvoid G S u v

/-- Root eccentricity at most 2. -/
def HasRootEccAtMostTwo {V : Type} (G : Graph V) (r : V) : Prop :=
  ∀ u : V, u = r ∨ G.adj u r ∨ ∃ w : V, G.adj u w ∧ G.adj w r

/-- Zero-loss step: a legal pebbling move `u → v` landing on an odd vertex `B v % 2 = 1`. -/
def ZeroLossStep {V : Type} (G : Graph V) (B B' : Board V) : Prop :=
  ∃ u v : V, G.adj u v ∧ 2 ≤ B u ∧ B v % 2 = 1 ∧
    B' u + 2 = B u ∧ B' v = B v + 1 ∧ ∀ w, w ≠ u → w ≠ v → B' w = B w

theorem zeroLossStep_is_step {V : Type} {G : Graph V} {B B' : Board V}
    (h : ZeroLossStep G B B') : Step G B B' := by
  rcases h with ⟨u, v, hadj, hge, _, hu, hv, hoth⟩
  exact ⟨u, v, hadj, hge, hu, hv, hoth⟩

inductive ZeroLossReach {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | refl (B : Board V) : ZeroLossReach G B B
  | tail {A B C : Board V} : ZeroLossReach G A B → ZeroLossStep G B C → ZeroLossReach G A C

inductive ZeroLossReachN {V : Type} (G : Graph V) : Nat → Board V → Board V → Prop where
  | zero (B : Board V) : ZeroLossReachN G 0 B B
  | succ {t : Nat} {A B C : Board V} :
      ZeroLossReachN G t A B → ZeroLossStep G B C → ZeroLossReachN G (t + 1) A C

theorem zeroLossReachN_to_zeroLossReach {V : Type} {G : Graph V} {t : Nat} {A B : Board V}
    (h : ZeroLossReachN G t A B) : ZeroLossReach G A B := by
  induction h with
  | zero => exact .refl _
  | succ _ hs ih => exact .tail ih hs

theorem zeroLossReach_to_reach {V : Type} {G : Graph V} {A B : Board V}
    (h : ZeroLossReach G A B) : Reach G A B := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (zeroLossStep_is_step hs)

def halfFloor {V : Type} (B : Board V) : Board V := fun v => B v / 2

def HasPZL2PP {V : Type} (G : Graph V) (r : V) (p : Nat) : Prop :=
  ∀ A B : Board V, IsOdd2PPFailure G r p B → A r = 0 → mass G A + mass G B = 2 * p →
    ∃ B' : Board V, ZeroLossReach G B B' ∧ Solves G (addBoard A (halfFloor B')) r

def HasKStepPZL2PP {V : Type} (G : Graph V) (r : V) (p k : Nat) : Prop :=
  ∀ A B : Board V, IsOdd2PPFailure G r p B → A r = 0 → mass G A + mass G B = 2 * p →
    ∃ t : Nat, t ≤ k ∧ ∃ B' : Board V, ZeroLossReachN G t B B' ∧ Solves G (addBoard A (halfFloor B')) r

def HasZL2PP {V : Type} [DecidableEq V] (G : Graph V) (r : V) (p : Nat) : Prop :=
  ∀ A B : Board V, IsOdd2PPFailure G r p B → A r = 0 → mass G A + mass G B = 2 * p →
    (∀ u, repairSet1 G r B u → A u ≤ 1) →
    ∃ B' : Board V, ZeroLossReach G B B' ∧ Solves G (addBoard A (halfFloor B')) r

/-! ### Exact Parity, Support, Hole, and Pair-Sum Identities -/

theorem odd_zero_evenPile_sum {V : Type} (G : Graph V) (B : Board V) :
    oddCount G B + zeroCount G B + evenPileCount G B = G.order := by
  unfold oddCount zeroCount evenPileCount Graph.order
  rw [filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop]
  have haux : ∀ l : List V,
      total l (fun v => if B v % 2 = 1 then 1 else 0) +
      total l (fun v => if B v = 0 then 1 else 0) +
      total l (fun v => if 2 ≤ B v ∧ B v % 2 = 0 then 1 else 0) = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [total_cons, List.length_cons]
      have hx : (if B x % 2 = 1 then 1 else 0) + (if B x = 0 then 1 else 0) +
                (if 2 ≤ B x ∧ B x % 2 = 0 then 1 else 0) = 1 := by
        by_cases h0 : B x = 0
        · simp [h0]
        · by_cases hodd : B x % 2 = 1
          · simp [h0, hodd]
          · have hev : B x % 2 = 0 := by omega
            have hge2 : 2 ≤ B x := by omega
            simp [h0, hev, hge2]
      omega
  exact haux G.verts

theorem support_zero_sum {V : Type} (G : Graph V) (B : Board V) :
    supportSize G B + zeroCount G B = G.order := by
  unfold supportSize support zeroCount Graph.order
  rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
  have haux : ∀ l : List V,
      total l (fun v => if 0 < B v then 1 else 0) +
      total l (fun v => if B v = 0 then 1 else 0) = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [total_cons, List.length_cons]
      have hx : (if 0 < B x then 1 else 0) + (if B x = 0 then 1 else 0) = 1 := by
        by_cases h0 : B x = 0
        · simp [h0]
        · have hpos : 0 < B x := by omega
          simp [h0, hpos]
      omega
  exact haux G.verts

theorem odd_le_support {V : Type} (G : Graph V) (B : Board V) :
    oddCount G B ≤ supportSize G B := by
  have h1 := odd_zero_evenPile_sum G B
  have h2 := support_zero_sum G B
  omega

theorem mass_eq_two_pairSum_add_odd {V : Type} (G : Graph V) (B : Board V) :
    mass G B = 2 * pairSum G B + oddCount G B := by
  unfold mass pairSum oddCount
  rw [filter_len_eq_total_prop, ← total_scale_left]
  have haux : ∀ l : List V,
      total l B = total l (fun v => 2 * (B v / 2)) +
        total l (fun v => if B v % 2 = 1 then 1 else 0) := by
    intro l; induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [total_cons]
      have hx : B x = 2 * (B x / 2) + (if B x % 2 = 1 then 1 else 0) := by
        by_cases hodd : B x % 2 = 1 <;> simp [hodd] <;> omega
      omega
  exact haux G.verts

theorem ceilHalfMass_eq_pairSum_add_odd {V : Type} (G : Graph V) (B : Board V) :
    ceilHalfMass G B = pairSum G B + oddCount G B := by
  unfold ceilHalfMass pairSum oddCount
  rw [filter_len_eq_total_prop]
  have haux : ∀ l : List V,
      total l (fun v => (B v + 1) / 2) =
      total l (fun v => B v / 2) + total l (fun v => if B v % 2 = 1 then 1 else 0) := by
    intro l; induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [total_cons]
      have hx : (B x + 1) / 2 = B x / 2 + (if B x % 2 = 1 then 1 else 0) := by
        by_cases hodd : B x % 2 = 1 <;> simp [hodd] <;> omega
      omega
  exact haux G.verts

theorem mass_add_odd_eq_two_ceilHalf {V : Type} (G : Graph V) (B : Board V) :
    mass G B + oddCount G B = 2 * ceilHalfMass G B := by
  have h1 := mass_eq_two_pairSum_add_odd G B
  have h2 := ceilHalfMass_eq_pairSum_add_odd G B
  omega

theorem odd2PP_threshold_iff {V : Type} (G : Graph V) (p : Nat) (B : Board V) :
    (2 * p + 1 ≤ mass G B + oddCount G B) ↔ p + 1 ≤ ceilHalfMass G B := by
  have h := mass_add_odd_eq_two_ceilHalf G B
  omega

theorem rooted2PP_imp_rootedOdd2PP {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (h : HasRooted2PP G hconn r) : HasRootedOdd2PP G hconn r := by
  intro B hB
  have ho := odd_le_support G B
  exact h B (by omega)

theorem global2PP_imp_globalOdd2PP {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (h : HasGlobal2PP G hconn) : HasGlobalOdd2PP G hconn := by
  intro r B hB
  have ho := odd_le_support G B
  exact h r B (by omega)

theorem mass_all_ones_except {V : Type} [DecidableEq V] (G : Graph V) (r : V) :
    mass G (fun v => if v = r then 0 else 1) = G.order - 1 := by
  unfold mass Graph.order
  have haux : ∀ l : List V, l.Nodup →
      total l (fun v => if v = r then 0 else 1) + (if r ∈ l then 1 else 0) = l.length := by
    intro l hnd; induction l with
    | nil => simp
    | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [total_cons, List.length_cons]
      have ih' := ih hnd.2
      by_cases hxr : x = r
      · subst hxr
        have hnr : x ∉ rest := hnd.1
        simp only [↓reduceIte, List.mem_cons, true_or, hnr] at ih' ⊢
        omega
      · have hrx : r ≠ x := Ne.symm hxr
        simp only [hxr, ↓reduceIte, List.mem_cons, hrx, false_or] at ih' ⊢
        omega
  have hf := haux G.verts G.nodup
  simp only [G.complete r, ↓reduceIte] at hf
  omega

theorem piRooted_ge_order {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) (r : V) :
    G.order ≤ piRooted G hconn r 1 := by
  let B : Board V := fun v => if v = r then 0 else 1
  have hBm : mass G B = G.order - 1 := mass_all_ones_except G r
  have hfail : ¬ Delivers G B r 1 := by
    rintro ⟨E, hr, hEr⟩
    have hstay : ∀ {X : Board V}, Reach G B X → X = B := by
      intro X hBX; induction hBX with
      | refl => rfl
      | tail _ hs ih =>
        subst ih; rcases hs with ⟨u, _, _, hge, _, _, _⟩
        dsimp only [B] at hge; split at hge <;> omega
    rw [hstay hr] at hEr; simp [B] at hEr
  have hgt := piRooted_gt_of_fail G hconn r 1 hfail
  omega

/-! ## 2. Universal Arc-Flow Characterization of Graph Pebbling -/

def FlowCovers {V : Type} (G : Graph V) (C D : Board V) : Prop :=
  ∃ y : V → V → Nat,
    (∀ u v, 0 < y u v → G.adj u v) ∧
    (∀ v, D v + 2 * total G.verts (fun w => y v w) ≤ C v + total G.verts (fun u => y u v))

theorem reach_exists_flow {V : Type} [DecidableEq V] (G : Graph V) {C E : Board V}
    (hr : Reach G C E) :
    ∃ y : V → V → Nat,
      (∀ u v, 0 < y u v → G.adj u v) ∧
      (∀ v, E v + 2 * total G.verts (fun w => y v w) = C v + total G.verts (fun u => y u v)) := by
  induction hr with
  | refl =>
    refine ⟨fun _ _ => 0, fun _ _ h => absurd h (Nat.not_lt_zero 0), fun v => ?_⟩
    have hz : total G.verts (fun _ : V => 0) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
    rw [hz]
  | @tail B E' _ hs ih =>
    rcases ih with ⟨y, hadj_y, hbal⟩
    rcases hs with ⟨u₀, v₀, hadj₀, _, hu₀, hv₀, hoth⟩
    have huv₀ : u₀ ≠ v₀ := fun h => G.irrefl u₀ (h ▸ hadj₀)
    let y' : V → V → Nat := fun a b => y a b + (if a = u₀ ∧ b = v₀ then 1 else 0)
    refine ⟨y', ?_, ?_⟩
    · intro a b hpos
      dsimp only [y'] at hpos
      by_cases hab : a = u₀ ∧ b = v₀
      · rcases hab with ⟨rfl, rfl⟩; exact hadj₀
      · simp only [hab, ↓reduceIte, Nat.add_zero] at hpos; exact hadj_y a b hpos
    · intro v
      have hout : total G.verts (fun w => y' v w) =
          total G.verts (fun w => y v w) + (if v = u₀ then 1 else 0) := by
        dsimp only [y']; rw [total_add]; congr 1
        by_cases hvu : v = u₀
        · subst hvu
          have hc : total G.verts (fun w => if v = v ∧ w = v₀ then 1 else 0) =
              total G.verts (fun w => if w = v₀ then 1 else 0) := total_congr (fun _ _ => by simp only [true_and])
          rw [hc, total_ite_eq G.nodup (G.complete v₀) 1]; simp only [↓reduceIte]
        · simp only [hvu, ↓reduceIte]; exact total_zero_of_all_zero (fun _ _ => by simp only [false_and, ↓reduceIte])
      have hin : total G.verts (fun u => y' u v) =
          total G.verts (fun u => y u v) + (if v = v₀ then 1 else 0) := by
        dsimp only [y']; rw [total_add]; congr 1
        by_cases hvv : v = v₀
        · subst hvv
          have hc : total G.verts (fun u => if u = u₀ ∧ v = v then 1 else 0) =
              total G.verts (fun u => if u = u₀ then 1 else 0) := total_congr (fun _ _ => by simp only [and_true])
          rw [hc, total_ite_eq G.nodup (G.complete u₀) 1]; simp only [↓reduceIte]
        · simp only [hvv, ↓reduceIte]; exact total_zero_of_all_zero (fun _ _ => by simp only [and_false, ↓reduceIte])
      rw [hout, hin]
      have hbv := hbal v
      by_cases hvu : v = u₀
      · subst hvu; simp only [↓reduceIte, huv₀]; omega
      · by_cases hvv : v = v₀
        · subst hvv; simp only [hvu, ↓reduceIte]; omega
        · have heq := hoth v hvu hvv
          simp only [hvu, hvv, ↓reduceIte]; omega

private def flowWeight {V : Type} (G : Graph V) (y : V → V → Nat) : Nat :=
  total G.verts (fun u => total G.verts (fun v => y u v))

/-- **Universal Flow Characterization of Graph Pebbling (`coversDist_iff_flowCovers`)**:
    `CoversDist G C D ↔ FlowCovers G C D`. -/
theorem coversDist_iff_flowCovers {V : Type} [DecidableEq V] (G : Graph V) (C D : Board V) :
    CoversDist G C D ↔ FlowCovers G C D := by
  constructor
  · rintro ⟨E, hr, hDE⟩
    rcases reach_exists_flow G hr with ⟨y, hadj, hbal⟩
    refine ⟨y, hadj, fun v => ?_⟩
    have h1 := hDE v; have h2 := hbal v; omega
  · rintro ⟨y, hadj, hbal⟩
    have hstrong : ∀ (W : Nat) (C : Board V) (y : V → V → Nat),
        flowWeight G y ≤ W →
        (∀ u v, 0 < y u v → G.adj u v) →
        (∀ v, D v + 2 * total G.verts (fun w => y v w) ≤ C v + total G.verts (fun u => y u v)) →
        CoversDist G C D := by
      intro W; induction W with
      | zero =>
        intro C y hW _ hbal
        have hy0 : ∀ u v, y u v = 0 := by
          intro u v
          have h1 := le_total_of_mem (f := fun x => total G.verts (fun w => y x w)) (G.complete u)
          have h2 := le_total_of_mem (f := fun w => y u w) (G.complete v)
          unfold flowWeight at hW; omega
        refine ⟨C, .refl C, fun v => ?_⟩
        have hb := hbal v
        rw [total_zero_of_all_zero (fun w _ => hy0 v w),
            total_zero_of_all_zero (fun u _ => hy0 u v)] at hb
        omega
      | succ W ih =>
        intro C y hW hadj hbal
        by_cases hW0 : flowWeight G y = 0
        · exact ih C y (by omega) hadj hbal
        · have hex_out : ∃ u : V, 0 < total G.verts (fun w => y u w) := by
            apply Classical.byContradiction; intro h
            apply hW0; unfold flowWeight
            exact total_zero_of_all_zero (fun u _ => by
              apply Classical.byContradiction; intro hnz; exact h ⟨u, by omega⟩)
          by_cases hfire : ∃ u : V, 2 ≤ C u ∧ 0 < total G.verts (fun w => y u w)
          · rcases hfire with ⟨u₀, hCu₀, hout₀⟩
            have hex_v : ∃ v₀ : V, 0 < y u₀ v₀ := by
              apply Classical.byContradiction; intro h
              have hz : total G.verts (fun w => y u₀ w) = 0 :=
                total_zero_of_all_zero (fun w _ => by
                  apply Classical.byContradiction; intro hnz; exact h ⟨w, by omega⟩)
              omega
            rcases hex_v with ⟨v₀, hyv₀⟩
            have hadj₀ : G.adj u₀ v₀ := hadj u₀ v₀ hyv₀
            have huv₀ : u₀ ≠ v₀ := fun h => G.irrefl u₀ (h ▸ hadj₀)
            let C' : Board V := fun w => if w = u₀ then C u₀ - 2 else if w = v₀ then C v₀ + 1 else C w
            let y' : V → V → Nat := fun a b => if a = u₀ ∧ b = v₀ then y u₀ v₀ - 1 else y a b
            have hstep : Step G C C' := by
              refine ⟨u₀, v₀, hadj₀, hCu₀, ?_, ?_, ?_⟩
              · simp [C']; omega
              · simp [C', Ne.symm huv₀]
              · intro w hwu hwv; simp [C', hwu, hwv]
            have hbal_out : ∀ v, total G.verts (fun w => y' v w) + (if v = u₀ then 1 else 0) =
                total G.verts (fun w => y v w) := by
              intro v
              by_cases hvu : v = u₀
              · subst hvu; simp only [↓reduceIte]
                have hsplit : ∀ l : List V, l.Nodup →
                    total l (fun w => y' v w) + (if v₀ ∈ l then 1 else 0) = total l (fun w => y v w) := by
                  intro l hnd; induction l with
                  | nil => simp
                  | cons x rest ih' =>
                    rw [List.nodup_cons] at hnd; simp only [total_cons]
                    have hrec := ih' hnd.2
                    by_cases hxv : x = v₀
                    · subst hxv; simp only [y', ↓reduceIte, true_and, List.mem_cons, true_or, hnd.1] at hrec ⊢; omega
                    · have hvx : v₀ ≠ x := Ne.symm hxv
                      simp only [y', hxv, and_false, ↓reduceIte, List.mem_cons, hvx, false_or] at hrec ⊢; omega
                have hf := hsplit G.verts G.nodup
                simp only [G.complete v₀, ↓reduceIte] at hf; exact hf
              · simp only [hvu, ↓reduceIte, Nat.add_zero]
                exact total_congr (fun w _ => by simp [y', hvu])
            have hbal_in : ∀ v, total G.verts (fun u => y' u v) + (if v = v₀ then 1 else 0) =
                total G.verts (fun u => y u v) := by
              intro v
              by_cases hvv : v = v₀
              · subst hvv; simp only [↓reduceIte]
                have hsplit : ∀ l : List V, l.Nodup →
                    total l (fun u => y' u v) + (if u₀ ∈ l then 1 else 0) = total l (fun u => y u v) := by
                  intro l hnd; induction l with
                  | nil => simp
                  | cons x rest ih' =>
                    rw [List.nodup_cons] at hnd; simp only [total_cons]
                    have hrec := ih' hnd.2
                    by_cases hxu : x = u₀
                    · subst hxu; simp only [y', ↓reduceIte, and_true, List.mem_cons, true_or, hnd.1] at hrec ⊢; omega
                    · have hux : u₀ ≠ x := Ne.symm hxu
                      simp only [y', hxu, false_and, ↓reduceIte, List.mem_cons, hux, false_or] at hrec ⊢; omega
                have hf := hsplit G.verts G.nodup
                simp only [G.complete u₀, ↓reduceIte] at hf; exact hf
              · simp only [hvv, ↓reduceIte, Nat.add_zero]
                exact total_congr (fun u _ => by simp [y', hvv])
            have hW' : flowWeight G y' + 1 = flowWeight G y := by
              unfold flowWeight
              have hsum := total_add G.verts (fun v => total G.verts (fun w => y' v w))
                (fun v => if v = u₀ then 1 else 0)
              have hc : total G.verts (fun v => total G.verts (fun w => y' v w) + (if v = u₀ then 1 else 0)) =
                  total G.verts (fun v => total G.verts (fun w => y v w)) :=
                total_congr (fun v _ => hbal_out v)
              rw [hc, total_ite_eq G.nodup (G.complete u₀) 1] at hsum; omega
            have hadj' : ∀ a b, 0 < y' a b → G.adj a b := by
              intro a b hpos; dsimp only [y'] at hpos
              split at hpos
              · next hab => rcases hab with ⟨rfl, rfl⟩; exact hadj₀
              · exact hadj a b hpos
            have hbal' : ∀ v, D v + 2 * total G.verts (fun w => y' v w) ≤ C' v + total G.verts (fun u => y' u v) := by
              intro v; have ho := hbal_out v; have hi := hbal_in v; have hb := hbal v
              dsimp only [C']
              by_cases hvu : v = u₀
              · subst hvu; simp only [↓reduceIte, huv₀] at ho hi ⊢; omega
              · by_cases hvv : v = v₀
                · subst hvv; simp only [hvu, ↓reduceIte] at ho hi ⊢; omega
                · simp only [hvu, hvv, ↓reduceIte] at ho hi ⊢; omega
            rcases ih C' y' (by omega) hadj' hbal' with ⟨E, hrE, hDE⟩
            exact ⟨E, reach_head hstep hrE, hDE⟩
          · classical
            rcases hex_out with ⟨u_start, hu_start⟩
            have hex_pred : ∀ u : V, 0 < total G.verts (fun w => y u w) → ∃ p : V, 0 < y p u := by
              intro u hout
              have hCu : C u ≤ 1 := by
                apply Classical.byContradiction; intro hge; exact hfire ⟨u, by omega, hout⟩
              have hb := hbal u
              have hin : 0 < total G.verts (fun p => y p u) := by omega
              apply Classical.byContradiction; intro hnone
              have hz : total G.verts (fun p => y p u) = 0 :=
                total_zero_of_all_zero (fun p _ => by
                  apply Classical.byContradiction; intro hnz; exact hnone ⟨p, by omega⟩)
              omega
            let pred : V → V := fun u =>
              if h : 0 < total G.verts (fun w => y u w) then Classical.choose (hex_pred u h) else u
            have hpred_pos : ∀ u, 0 < total G.verts (fun w => y u w) → 0 < y (pred u) u := by
              intro u hu; dsimp only [pred]; simp only [hu, ↓reduceDIte]
              exact Classical.choose_spec (hex_pred u hu)
            have hpred_out : ∀ u, 0 < total G.verts (fun w => y u w) →
                0 < total G.verts (fun w => y (pred u) w) := by
              intro u hu
              have h1 := hpred_pos u hu
              have h2 := le_total_of_mem (f := fun w => y (pred u) w) (G.complete u)
              omega
            let seq : Nat → V := fun k => Nat.rec u_start (fun _ x => pred x) k
            have hstep_seq : ∀ k, seq (k + 1) = pred (seq k) := fun _ => rfl
            have hstay : ∀ k, 0 < total G.verts (fun w => y (seq k) w) := by
              intro k; induction k with
              | zero => exact hu_start
              | succ m ihm => exact hpred_out _ ihm
            have hdup_range : ∀ (m : Nat) (f : Nat → V), ¬ ((List.range m).map f).Nodup →
                ∃ a b, a < b ∧ b < m ∧ f a = f b := by
              intro m f; induction m with
              | zero => intro h; exact absurd List.nodup_nil h
              | succ k ihk =>
                intro h
                by_cases hk : ((List.range k).map f).Nodup
                · have hmem : f k ∈ (List.range k).map f := by
                    apply Classical.byContradiction; intro hnm; apply h
                    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
                    refine ⟨hk, by simp, fun x hx y hy => ?_⟩
                    simp only [List.mem_singleton] at hy; subst hy; intro heq; subst heq; exact hnm hx
                  rcases List.mem_map.mp hmem with ⟨a, ha, heq⟩; rw [List.mem_range] at ha
                  exact ⟨a, k, ha, by omega, heq⟩
                · rcases ihk hk with ⟨a, b, hab, hbk, heq⟩; exact ⟨a, b, hab, by omega, heq⟩
            have hcol : ∃ i j : Nat, i < j ∧ seq i = seq j := by
              have hnotnd : ¬ ((List.range (G.order + 1)).map seq).Nodup := by
                intro hnd
                have hle := nodup_sub_length_le hnd (fun x _ => G.complete x)
                simp only [List.length_map, List.length_range] at hle; unfold Graph.order at hle; omega
              rcases hdup_range (G.order + 1) seq hnotnd with ⟨i, j, hij, _, heq⟩
              exact ⟨i, j, hij, heq⟩
            have hexL : ∃ L : Nat, 0 < L ∧ ∃ i, seq i = seq (i + L) := by
              rcases hcol with ⟨i, j, hij, heq⟩
              exact ⟨j - i, by omega, i, by rwa [show i + (j - i) = j by omega]⟩
            rcases nat_least (fun L => 0 < L ∧ ∃ i, seq i = seq (i + L)) hexL with ⟨L, ⟨hLpos, i₀, hseq_eq⟩, hLmin⟩
            let cyc : List V := (List.range L).map (fun t => seq (i₀ + t))
            have hclen : cyc.length = L := by simp [cyc]
            have hcne : cyc ≠ [] := by intro h; rw [h] at hclen; simp at hclen; omega
            have hcnd : cyc.Nodup := by
              apply Classical.byContradiction; intro hnot
              rcases hdup_range L (fun t => seq (i₀ + t)) hnot with ⟨a, b, hab, hbL, heq⟩
              exact hLmin (b - a) (by omega) ⟨by omega, i₀ + a, by
                have : i₀ + a + (b - a) = i₀ + b := by omega
                rw [this]; exact heq⟩
            have hcout : ∀ v ∈ cyc, 0 < total G.verts (fun w => y v w) := by
              intro v hv; rcases List.mem_map.mp hv with ⟨t, _, rfl⟩; exact hstay (i₀ + t)
            have hcpred : ∀ idx : Nat, (hidx : idx < cyc.length) →
                pred (cyc[idx]'hidx) = cyc[(idx + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
              intro idx hidx
              have hidxL : idx < L := by rw [hclen] at hidx; exact hidx
              have hget : ∀ (k : Nat) (hk : k < cyc.length), cyc[k]'hk = seq (i₀ + k) := fun k hk => by simp [cyc]
              rw [hget idx hidx, hget ((idx + 1) % cyc.length) _, hclen]
              by_cases hlast : idx + 1 < L
              · rw [Nat.mod_eq_of_lt hlast, ← Nat.add_assoc, hstep_seq]
              · have heqL : idx + 1 = L := by omega
                rw [heqL, Nat.mod_self, Nat.add_zero, ← hstep_seq, show i₀ + idx + 1 = i₀ + L by omega, ← hseq_eq]
            have hpred_mem : ∀ v ∈ cyc, pred v ∈ cyc := by
              intro v hv; rcases List.getElem_of_mem hv with ⟨idx, hidx, rfl⟩
              rw [hcpred idx hidx]; exact List.getElem_mem _
            have hpred_inj : ∀ u ∈ cyc, ∀ v ∈ cyc, pred u = pred v → u = v := by
              intro u hu v hv heq
              rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
              rcases List.getElem_of_mem hv with ⟨j, hj, rfl⟩
              rw [hcpred i hi, hcpred j hj] at heq
              have hmod : (i + 1) % cyc.length = (j + 1) % cyc.length :=
                nodup_getElem_inj hcnd (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
              have hij : i = j := by
                by_cases hi1 : i + 1 < cyc.length <;> by_cases hj1 : j + 1 < cyc.length
                · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
                · have hjL : j + 1 = cyc.length := by omega
                  rw [Nat.mod_eq_of_lt hi1, hjL, Nat.mod_self] at hmod; omega
                · have hiL : i + 1 = cyc.length := by omega
                  rw [hiL, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
                · omega
              subst hij; rfl
            have hpred_surj : ∀ w ∈ cyc, ∃ u ∈ cyc, pred u = w := by
              intro w hw; rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
              by_cases hj0 : j = 0
              · subst hj0
                refine ⟨cyc[cyc.length - 1]'(by omega), List.getElem_mem _, ?_⟩
                rw [hcpred (cyc.length - 1) (by omega)]
                have heq : (cyc.length - 1 + 1) % cyc.length = 0 := by
                  rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
                simp [heq]
              · refine ⟨cyc[j - 1]'(by omega), List.getElem_mem _, ?_⟩
                rw [hcpred (j - 1) (by omega)]
                have heq : (j - 1 + 1) % cyc.length = j := by
                  rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
                simp [heq]
            let isCycArc : V → V → Bool := fun a b => decide (b ∈ cyc ∧ pred b = a)
            let y' : V → V → Nat := fun a b => if isCycArc a b then y a b - 1 else y a b
            have harc_pos : ∀ a b, isCycArc a b = true → 0 < y a b := by
              intro a b h; simp only [isCycArc, decide_eq_true_eq] at h
              rcases h with ⟨hb, rfl⟩; exact hpred_pos b (hcout b hb)
            have hbal_in : ∀ v, total G.verts (fun a => y' a v) + (if v ∈ cyc then 1 else 0) =
                total G.verts (fun a => y a v) := by
              intro v
              by_cases hv : v ∈ cyc
              · simp only [hv, ↓reduceIte]
                have hpos := hpred_pos v (hcout v hv)
                have haux : ∀ l : List V, l.Nodup →
                    total l (fun a => y' a v) + (if pred v ∈ l then 1 else 0) = total l (fun a => y a v) := by
                  intro l hnd; induction l with
                  | nil => simp
                  | cons x rest ihr =>
                    rw [List.nodup_cons] at hnd; simp only [total_cons]
                    have hrec := ihr hnd.2
                    by_cases hxp : x = pred v
                    · subst hxp
                      simp only [y', isCycArc, hv, true_and, decide_true, ↓reduceIte,
                        List.mem_cons, true_or, hnd.1] at hrec ⊢; omega
                    · have hpx : pred v ≠ x := Ne.symm hxp
                      simp only [y', isCycArc, hv, true_and, hpx, decide_false, Bool.false_eq_true,
                        ↓reduceIte, List.mem_cons, false_or] at hrec ⊢; omega
                have hf := haux G.verts G.nodup
                simp only [G.complete (pred v), ↓reduceIte] at hf; exact hf
              · simp only [hv, ↓reduceIte, Nat.add_zero]
                exact total_congr (fun a _ => by simp [y', isCycArc, hv])
            have hbal_out : ∀ v, total G.verts (fun b => y' v b) + (if v ∈ cyc then 1 else 0) =
                total G.verts (fun b => y v b) := by
              intro v
              by_cases hv : v ∈ cyc
              · simp only [hv, ↓reduceIte]
                rcases hpred_surj v hv with ⟨u₀, hu₀, hpu₀⟩
                have hpos : 0 < y v u₀ := by rw [← hpu₀]; exact hpred_pos u₀ (hcout u₀ hu₀)
                have haux : ∀ l : List V, l.Nodup →
                    total l (fun b => y' v b) + (if u₀ ∈ l then 1 else 0) = total l (fun b => y v b) := by
                  intro l hnd; induction l with
                  | nil => simp
                  | cons x rest ihr =>
                    rw [List.nodup_cons] at hnd; simp only [total_cons]
                    have hrec := ihr hnd.2
                    by_cases hxu : x = u₀
                    · subst hxu
                      simp only [y', isCycArc, hu₀, hpu₀, and_self, decide_true, ↓reduceIte,
                        List.mem_cons, true_or, hnd.1] at hrec ⊢; omega
                    · have hux : u₀ ≠ x := Ne.symm hxu
                      have hnf : ¬ (x ∈ cyc ∧ pred x = v) := by
                        rintro ⟨hx, hpx⟩; exact hxu (hpred_inj x hx u₀ hu₀ (by rw [hpx, hpu₀]))
                      simp only [y', isCycArc, hnf, decide_false, Bool.false_eq_true, ↓reduceIte,
                        List.mem_cons, hux, false_or] at hrec ⊢; omega
                have hf := haux G.verts G.nodup
                simp only [G.complete u₀, ↓reduceIte] at hf; exact hf
              · simp only [hv, ↓reduceIte, Nat.add_zero]
                apply total_congr; intro b _
                have hnf : ¬ (b ∈ cyc ∧ pred b = v) := by
                  rintro ⟨hb, hpb⟩; exact hv (hpb ▸ hpred_mem b hb)
                simp [y', isCycArc, hnf]
            have hW_drop : flowWeight G y' + 1 ≤ flowWeight G y := by
              unfold flowWeight
              have hsum := total_add G.verts (fun v => total G.verts (fun b => y' v b))
                (fun v => if v ∈ cyc then 1 else 0)
              have hc : total G.verts (fun v => total G.verts (fun b => y' v b) + (if v ∈ cyc then 1 else 0)) =
                  total G.verts (fun v => total G.verts (fun b => y v b)) :=
                total_congr (fun v _ => hbal_out v)
              rw [hc] at hsum
              rcases List.exists_mem_of_ne_nil cyc hcne with ⟨v₀, hv₀⟩
              have hpos_c : 1 ≤ total G.verts (fun v => if v ∈ cyc then 1 else 0) := by
                have := le_total_of_mem (f := fun v => if v ∈ cyc then 1 else 0) (G.complete v₀)
                simp only [hv₀, ↓reduceIte] at this; exact this
              omega
            have hadj' : ∀ a b, 0 < y' a b → G.adj a b := by
              intro a b hpos; dsimp only [y'] at hpos
              split at hpos
              · next hca => exact hadj a b (harc_pos a b hca)
              · exact hadj a b hpos
            have hbal' : ∀ v, D v + 2 * total G.verts (fun w => y' v w) ≤ C v + total G.verts (fun u => y' u v) := by
              intro v; have ho := hbal_out v; have hi := hbal_in v; have hb := hbal v
              by_cases hv : v ∈ cyc <;> simp only [hv, ↓reduceIte] at ho hi <;> omega
            exact ih C y' (by omega) hadj' hbal'
    exact hstrong (flowWeight G y) C y (Nat.le_refl _) hadj hbal

/-! ## 3. Odd-2PP Structure & `ecc ≤ 2 ⇒ Rooted Odd-2PP` -/

theorem exact_pair_and_mass_identities {V : Type} (G : Graph V) (p : Nat) (B : Board V)
    (hfail : 2 * p + 1 ≤ mass G B + oddCount G B) :
    pairSum G B + G.order = p + halfDeficit G p B + zeroCount G B + evenPileCount G B ∧
    mass G B + G.order = 2 * p + 2 * halfDeficit G p B + zeroCount G B + evenPileCount G B := by
  have h1 := odd_zero_evenPile_sum G B
  have h2 := mass_eq_two_pairSum_add_odd G B
  have h3 := ceilHalfMass_eq_pairSum_add_odd G B
  have h4 := (odd2PP_threshold_iff G p B).mp hfail
  unfold halfDeficit; omega

theorem thm_odd2pp_failure_structure_part1 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (p : Nat) (hp : piRooted G hconn r 1 ≤ p) (B : Board V)
    (hfail : IsOdd2PPFailure G r p B) :
    Solves G B r ∧
    2 * p + 2 * halfDeficit G p B ≤ mass G B + G.order ∧
    pairSum G B < piRooted G hconn r 1 := by
  have hord := piRooted_ge_order G hconn r
  have hceil : p + 1 ≤ ceilHalfMass G B := (odd2PP_threshold_iff G p B).mp hfail.2
  have hk : 1 ≤ halfDeficit G p B := by unfold halfDeficit; omega
  have hid := exact_pair_and_mass_identities G p B hfail.2
  have hsol : Solves G B r := (piRooted_spec G hconn r 1).1 B (by omega)
  have hpair_lt : pairSum G B < piRooted G hconn r 1 := by
    let Bhi : Board V := fun v => (B v + 1) / 2
    let Blo : Board V := fun v => B v / 2
    have hsplit : B = addBoard Bhi Blo := by funext v; unfold addBoard Bhi Blo; omega
    have hhi_sol : Solves G Bhi r :=
      (piRooted_spec G hconn r 1).1 Bhi (by unfold mass; change piRooted G hconn r 1 ≤ ceilHalfMass G B; omega)
    have hlo_fail : ¬ Solves G Blo r := by
      intro hlo
      have h2 : Delivers G B r 2 := by
        rw [hsplit]
        exact (delivers_split G (addBoard Bhi Blo) r 1 1).mpr ⟨Bhi, Blo, leBoard_refl _, hhi_sol, hlo⟩
      exact hfail.1 h2
    exact piRooted_gt_of_fail G hconn r 1 hlo_fail
  exact ⟨hsol, by omega, hpair_lt⟩

theorem thm_odd2pp_failure_structure_part2 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (p : Nat) (hp : piRooted G hconn r 1 ≤ p) (B W : Board V)
    (hfail : IsOdd2PPFailure G r p B) (hWB : leBoard W B) (hWsol : Solves G W r) :
    2 * (p - piRooted G hconn r 1) + 2 * halfDeficit G p B + 1 +
      (piRooted G hconn r 1 - G.order) + zeroCount G B + evenPileCount G B ≤ mass G W := by
  have hord := piRooted_ge_order G hconn r
  have hid := exact_pair_and_mass_identities G p B hfail.2
  let R : Board V := fun v => B v - W v
  have hBeq : B = addBoard W R := by funext v; unfold addBoard R; have := hWB v; omega
  have hRfail : ¬ Solves G R r := by
    intro hR
    have h2 : Delivers G B r 2 := by
      rw [hBeq]
      exact (delivers_split G (addBoard W R) r 1 1).mpr ⟨W, R, leBoard_refl _, hWsol, hR⟩
    exact hfail.1 h2
  have hRlt : mass G R < piRooted G hconn r 1 := piRooted_gt_of_fail G hconn r 1 hRfail
  have hsum : mass G B = mass G W + mass G R := by rw [hBeq, mass_add]
  omega

theorem thm_odd2pp_failure_structure_part3 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (p : Nat) (hp : piRooted G hconn r 1 ≤ p) (B : Board V)
    (hfail : IsOdd2PPFailure G r p B) :
    B r = 0 ∧ 1 ≤ zeroCount G B ∧ ∀ w : V, G.adj w r → B w ≤ 1 := by
  have hceil : p + 1 ≤ ceilHalfMass G B := (odd2PP_threshold_iff G p B).mp hfail.2
  have hk : 1 ≤ halfDeficit G p B := by unfold halfDeficit; omega
  have hBr : B r = 0 := by
    by_cases h0 : B r = 0
    · exact h0
    · have hle : leBoard (single r 1) B := fun v => by
        unfold single; split
        · next h => subst h; omega
        · exact Nat.zero_le _
      have hsol : Solves G (single r 1) r := ⟨single r 1, .refl _, by simp [single]⟩
      have hc := thm_odd2pp_failure_structure_part2 G hconn r p hp B (single r 1) hfail hle hsol
      rw [mass_single] at hc; omega
  have hzero1 : 1 ≤ zeroCount G B := by
    unfold zeroCount; rw [filter_len_eq_total_prop]
    have h1 := le_total_of_mem (f := fun v => if B v = 0 then 1 else 0) (G.complete r)
    simp only [hBr, ↓reduceIte] at h1; exact h1
  have hnbr : ∀ w : V, G.adj w r → B w ≤ 1 := by
    intro w hadj
    by_cases hle1 : B w ≤ 1
    · exact hle1
    · have hle : leBoard (single w 2) B := fun v => by
        unfold single; split
        · next h => subst h; omega
        · exact Nat.zero_le _
      have hsol : Solves G (single w 2) r :=
        delivers_of_walkLen G (.step hadj (.refl r)) (by simp [single])
      have hc := thm_odd2pp_failure_structure_part2 G hconn r p hp B (single w 2) hfail hle hsol
      rw [mass_single] at hc; omega
  exact ⟨hBr, hzero1, hnbr⟩

theorem thm_odd2pp_failure_structure_part4 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (p : Nat) (hp : piRooted G hconn r 1 ≤ p) (B : Board V)
    (hfail : IsOdd2PPFailure G r p B) :
    (∀ u w : V, G.adj u w → G.adj w r → B u ≤ 3) ∧
    (∀ u w : V, G.adj u w → G.adj w r → 2 ≤ B u → B w = 0) ∧
    (∀ u₁ u₂ w : V, u₁ ≠ u₂ → G.adj u₁ w → G.adj u₂ w → G.adj w r → 2 ≤ B u₁ → B u₂ ≤ 1) := by
  have hceil : p + 1 ≤ ceilHalfMass G B := (odd2PP_threshold_iff G p B).mp hfail.2
  have hk : 1 ≤ halfDeficit G p B := by unfold halfDeficit; omega
  have hp3 := thm_odd2pp_failure_structure_part3 G hconn r p hp B hfail
  have hBw0 : ∀ u w : V, G.adj u w → G.adj w r → 2 ≤ B u → B w = 0 := by
    intro u w huw hwr hBu
    have hne_uw : u ≠ w := fun h => G.irrefl u (h ▸ huw)
    by_cases h0 : B w = 0
    · exact h0
    · let W := addBoard (single u 2) (single w 1)
      have hWB : leBoard W B := fun v => by
        unfold W addBoard single
        by_cases hvu : v = u
        · subst hvu; simp [hne_uw]; omega
        · by_cases hvw : v = w
          · subst hvw; simp [hvu]; omega
          · simp [hvu, hvw]
      have hWsol : Solves G W r := by
        have hs2 : Reach G W (single w 2) := by
          have h2 : addBoard (single w 1) (single w 1) = single w 2 := by
            funext x; unfold addBoard single; split <;> omega
          rw [← h2]; exact reach_add_right G (single w 1) (reach_edge_push G huw 1)
        exact ⟨single r 1, reach_trans hs2 (reach_edge_push G hwr 1), by simp [single]⟩
      have hc := thm_odd2pp_failure_structure_part2 G hconn r p hp B W hfail hWB hWsol
      have hWm : mass G W = 3 := by unfold W; rw [mass_add, mass_single, mass_single]
      omega
  have hzero2 : ∀ w : V, G.adj w r → B w = 0 → 2 ≤ zeroCount G B := by
    intro w hwr hBw
    have hne : w ≠ r := fun h => G.irrefl w (h ▸ hwr)
    unfold zeroCount; rw [filter_len_eq_total_prop]
    have hge : total G.verts (fun v => (if v = r then 1 else 0) + (if v = w then 1 else 0)) ≤
        total G.verts (fun v => if B v = 0 then 1 else 0) := by
      apply total_le_total; intro v _
      by_cases hvr : v = r
      · subst hvr; simp [Ne.symm hne, hp3.1]
      · by_cases hvw : v = w
        · subst hvw; simp [hne, hBw]
        · simp [hvr, hvw]
    rw [total_add, total_ite_eq G.nodup (G.complete r) 1, total_ite_eq G.nodup (G.complete w) 1] at hge
    exact hge
  refine ⟨?_, hBw0, ?_⟩
  · intro u w huw hwr
    by_cases hle3 : B u ≤ 3
    · exact hle3
    · have hhz := hzero2 w hwr (hBw0 u w huw hwr (by omega))
      have hle : leBoard (single u 4) B := fun v => by
        unfold single; split
        · next h => subst h; omega
        · exact Nat.zero_le _
      have hsol : Solves G (single u 4) r :=
        delivers_of_walkLen G (.step huw (.step hwr (.refl r))) (by simp [single])
      have hc := thm_odd2pp_failure_structure_part2 G hconn r p hp B (single u 4) hfail hle hsol
      rw [mass_single] at hc; omega
  · intro u₁ u₂ w hne hu1w hu2w hwr hBu1
    by_cases hle1 : B u₂ ≤ 1
    · exact hle1
    · have hhz := hzero2 w hwr (hBw0 u₁ w hu1w hwr hBu1)
      let W := addBoard (single u₁ 2) (single u₂ 2)
      have hWB : leBoard W B := fun v => by
        unfold W addBoard single
        by_cases hv1 : v = u₁
        · subst hv1; simp [hne]; omega
        · by_cases hv2 : v = u₂
          · subst hv2; simp [hv1]; omega
          · simp [hv1, hv2]
      have hWsol : Solves G W r := by
        have h3 : Reach G W (single w 2) := by
          have heq : addBoard (single w 1) (single w 1) = single w 2 := by
            funext x; unfold addBoard single; split <;> omega
          rw [← heq]; exact reach_add G (reach_edge_push G hu1w 1) (reach_edge_push G hu2w 1)
        exact ⟨single r 1, reach_trans h3 (reach_edge_push G hwr 1), by simp [single]⟩
      have hc := thm_odd2pp_failure_structure_part2 G hconn r p hp B W hfail hWB hWsol
      have hWm : mass G W = 4 := by unfold W; rw [mass_add, mass_single, mass_single]
      omega

/-- Every root of eccentricity at most 2 satisfies rooted odd-2PP. -/
theorem thm_ecc_le_2_rooted_odd2pp {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (hecc : HasRootEccAtMostTwo G r) : HasRootedOdd2PP G hconn r := by
  classical
  intro B hB
  apply Classical.byContradiction; intro hnd
  have hfail : IsOdd2PPFailure G r (piRooted G hconn r 1) B := ⟨hnd, hB⟩
  have hp3 := thm_odd2pp_failure_structure_part3 G hconn r _ (Nat.le_refl _) B hfail
  have hp4 := thm_odd2pp_failure_structure_part4 G hconn r _ (Nat.le_refl _) B hfail
  have hgate_ex : ∀ u : V, 2 ≤ B u → ∃ w : V, G.adj u w ∧ G.adj w r := by
    intro u hBu
    rcases hecc u with rfl | hadj | hex
    · omega
    · have := hp3.2.2 u hadj; omega
    · exact hex
  let U : List V := G.verts.filter (fun u => decide (2 ≤ B u))
  let gate : V → V := fun u =>
    if h : 2 ≤ B u then Classical.choose (hgate_ex u h) else r
  have hgate_spec : ∀ u, 2 ≤ B u → G.adj u (gate u) ∧ G.adj (gate u) r := by
    intro u hu; dsimp only [gate]; simp only [hu, ↓reduceDIte]
    exact Classical.choose_spec (hgate_ex u hu)
  have hgate_zero : ∀ u, 2 ≤ B u → B (gate u) = 0 := by
    intro u hu; rcases hgate_spec u hu with ⟨h1, h2⟩; exact hp4.2.1 u (gate u) h1 h2 hu
  have hgate_inj : ∀ u₁ u₂, 2 ≤ B u₁ → 2 ≤ B u₂ → gate u₁ = gate u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    apply Classical.byContradiction; intro hne
    rcases hgate_spec u₁ h1 with ⟨ha1, hb1⟩
    rcases hgate_spec u₂ h2 with ⟨ha2, _⟩
    rw [← heq] at ha2
    have := hp4.2.2 u₁ u₂ (gate u₁) hne ha1 ha2 hb1 h1
    omega
  have hU_le_holes : U.length + 1 ≤ zeroCount G B := by
    let Z : List V := G.verts.filter (fun v => decide (B v = 0))
    have hsub : ∀ v ∈ r :: U.map gate, v ∈ Z := by
      intro v hv
      rcases List.mem_cons.mp hv with hvr | hvg
      · subst hvr; exact List.mem_filter.mpr ⟨G.complete v, decide_eq_true hp3.1⟩
      · rcases List.mem_map.mp hvg with ⟨u, hu, rfl⟩
        have hBu : 2 ≤ B u := of_decide_eq_true (List.mem_filter.mp hu).2
        exact List.mem_filter.mpr ⟨G.complete (gate u), decide_eq_true (hgate_zero u hBu)⟩
    have hnd_rU : (r :: U.map gate).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hrm
        rcases List.mem_map.mp hrm with ⟨u, hu, hgu⟩
        have hBu : 2 ≤ B u := of_decide_eq_true (List.mem_filter.mp hu).2
        have hgr := (hgate_spec u hBu).2
        rw [hgu] at hgr; exact G.irrefl r hgr
      · have hUnd : U.Nodup := nodup_filter _ G.nodup
        have haux : ∀ l : List V, l.Nodup → (∀ u ∈ l, 2 ≤ B u) → (l.map gate).Nodup := by
          intro l hnd hall; induction l with
          | nil => exact List.nodup_nil
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hnd.2 (fun x hx => hall x (List.Mem.tail a hx))⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨b, hb, hgb⟩
            have hab := hgate_inj b a (hall b (List.Mem.tail a hb)) (hall a (List.Mem.head rest)) hgb
            subst hab; exact hnd.1 hb
        exact haux U hUnd (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2)
    have hle := nodup_sub_length_le hnd_rU hsub
    simp only [List.length_cons, List.length_map] at hle; exact hle
  have hceil_bound : ceilHalfMass G B + zeroCount G B ≤ G.order + U.length := by
    unfold ceilHalfMass zeroCount Graph.order U
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
    have haux : ∀ l : List V,
        total l (fun v => (B v + 1) / 2) + total l (fun v => if B v = 0 then 1 else 0) ≤
        l.length + total l (fun v => if 2 ≤ B v then 1 else 0) := by
      intro l; induction l with
      | nil => simp
      | cons x rest ih =>
        simp only [total_cons, List.length_cons]
        have hx : (B x + 1) / 2 + (if B x = 0 then 1 else 0) ≤
            1 + (if 2 ≤ B x then 1 else 0) := by
          by_cases h0 : B x = 0
          · simp [h0]
          · by_cases h2 : 2 ≤ B x
            · rcases hgate_ex x h2 with ⟨w, hxw, hwr⟩
              have hle3 := hp4.1 x w hxw hwr
              simp [h0, h2]; omega
            · simp [h0, h2]; omega
        omega
    exact haux G.verts
  have hceil_ge : piRooted G hconn r 1 + 1 ≤ ceilHalfMass G B :=
    (odd2PP_threshold_iff G _ B).mp hB
  have hord := piRooted_ge_order G hconn r
  omega

/-- Universal Class-0 theorem for `ecc ≤ 2` roots whose non-neighbors each have `≥ 2` common neighbors with `r`. -/
theorem thm_diam2_two_common_nbrs_class0 {V : Type} [DecidableEq V] (G : Graph V)
    (_hconn : Connected G) (r : V)
    (hecc : HasRootEccAtMostTwo G r)
    (h2nbr : ∀ u : V, u ≠ r → ¬ G.adj u r →
      ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.adj u w₁ ∧ G.adj w₁ r ∧ G.adj u w₂ ∧ G.adj w₂ r) :
    HasExactRootedPrice G r 1 G.order := by
  classical
  refine ⟨?_, ?_⟩
  · intro B hBm
    apply Classical.byContradiction; intro hns
    have hBr : B r = 0 := by
      by_cases h0 : B r = 0; exact h0; exact absurd ⟨B, .refl B, by omega⟩ hns
    have hnbr : ∀ w, G.adj w r → B w ≤ 1 := fun w hwr => by
      by_cases h1 : B w ≤ 1; exact h1; exact absurd (delivers_of_walkLen G (.step hwr (.refl r)) (by omega)) hns
    have hdist2 : ∀ u w, G.adj u w → G.adj w r → B u ≤ 3 := fun u w huw hwr => by
      by_cases h3 : B u ≤ 3; exact h3; exact absurd (delivers_of_walkLen G (.step huw (.step hwr (.refl r))) (by omega)) hns
    have hgate0 : ∀ u w, G.adj u w → G.adj w r → 2 ≤ B u → B w = 0 := fun u w huw hwr hBu => by
      by_cases h0 : B w = 0; exact h0
      have hne : u ≠ w := fun h => G.irrefl u (h ▸ huw)
      have hle : leBoard (addBoard (single u 2) (single w 1)) B := fun v => by
        unfold addBoard single
        by_cases hvu : v = u; subst hvu; simp [hne]; omega
        by_cases hvw : v = w; subst hvw; simp [hvu]; omega; simp [hvu, hvw]
      have hr1 : Reach G (addBoard (single u 2) (single w 1)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by
          funext x; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right G (single w 1) (reach_edge_push G huw 1)
      exact absurd (delivers_mono G hle ⟨single r 1, reach_trans hr1 (reach_edge_push G hwr 1), by simp [single]⟩) hns
    have hdisj : ∀ u₁ u₂ w, u₁ ≠ u₂ → G.adj u₁ w → G.adj u₂ w → G.adj w r → 2 ≤ B u₁ → B u₂ ≤ 1 :=
      fun u₁ u₂ w hne h1 h2 hwr hBu1 => by
      by_cases hle1 : B u₂ ≤ 1; exact hle1
      have hle : leBoard (addBoard (single u₁ 2) (single u₂ 2)) B := fun v => by
        unfold addBoard single
        by_cases hv1 : v = u₁; subst hv1; simp [hne]; omega
        by_cases hv2 : v = u₂; subst hv2; simp [hv1]; omega; simp [hv1, hv2]
      have hr1 : Reach G (addBoard (single u₁ 2) (single u₂ 2)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by
          funext x; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add G (reach_edge_push G h1 1) (reach_edge_push G h2 1)
      exact absurd (delivers_mono G hle ⟨single r 1, reach_trans hr1 (reach_edge_push G hwr 1), by simp [single]⟩) hns
    let U : List V := G.verts.filter (fun u => decide (2 ≤ B u))
    have hU_dist2 : ∀ u ∈ U, u ≠ r ∧ ¬ G.adj u r := fun u hu => by
      have hBu : 2 ≤ B u := of_decide_eq_true (List.mem_filter.mp hu).2
      exact ⟨fun h => by subst h; omega, fun hadj => by have := hnbr u hadj; omega⟩
    let pairGates : V → List V := fun u =>
      if h : u ≠ r ∧ ¬ G.adj u r then
        let w₁ := Classical.choose (h2nbr u h.1 h.2)
        let w₂ := Classical.choose (Classical.choose_spec (h2nbr u h.1 h.2))
        [w₁, w₂]
      else []
    have hpg_spec : ∀ u, (h : u ≠ r ∧ ¬ G.adj u r) →
        ∃ w₁ w₂, pairGates u = [w₁, w₂] ∧ w₁ ≠ w₂ ∧ G.adj u w₁ ∧ G.adj w₁ r ∧ G.adj u w₂ ∧ G.adj w₂ r := by
      intro u h
      have heq : pairGates u = [Classical.choose (h2nbr u h.1 h.2), Classical.choose (Classical.choose_spec (h2nbr u h.1 h.2))] := by
        dsimp only [pairGates]
        rw [dite_eq_left_of_eq_true (eq_true h)]
      exact ⟨_, _, heq, Classical.choose_spec (Classical.choose_spec (h2nbr u h.1 h.2))⟩
    let allHoles : List V := r :: U.flatMap pairGates
    have hnd_all : allHoles.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hrm
        rcases List.mem_flatMap.mp hrm with ⟨u, hu, hrp⟩
        rcases hpg_spec u (hU_dist2 u hu) with ⟨w₁, w₂, heq, _, _, h1r, _, h2r⟩
        rw [heq] at hrp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrp
        rcases hrp with rfl | rfl
        · exact G.irrefl r h1r
        · exact G.irrefl r h2r
      · have hUnd : U.Nodup := nodup_filter _ G.nodup
        have haux : ∀ l : List V, l.Nodup → (∀ u ∈ l, 2 ≤ B u ∧ u ≠ r ∧ ¬ G.adj u r) →
            (l.flatMap pairGates).Nodup := by
          intro l hnd hall; induction l with
          | nil => exact List.nodup_nil
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
            have ha := hall a (List.Mem.head rest)
            rcases hpg_spec a ha.2 with ⟨w₁, w₂, heq, hne12, haw1, hw1r, haw2, hw2r⟩
            refine ⟨?_, ih hnd.2 (fun x hx => hall x (List.Mem.tail a hx)), ?_⟩
            · rw [heq]; simp [hne12]
            · intro x hx y hy heqxy; subst heqxy
              rw [heq] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
              have hneab : a ≠ b := fun h => hnd.1 (h ▸ hb)
              have hbh := hall b (List.Mem.tail a hb)
              rcases hpg_spec b hbh.2 with ⟨z₁, z₂, heqb, _, hbz1, hz1r, hbz2, hz2r⟩
              rw [heqb] at hxb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
              rcases hx with rfl | rfl <;> rcases hxb with rfl | rfl
              · have := hdisj a b x hneab haw1 hbz1 hw1r ha.1; omega
              · have := hdisj a b x hneab haw1 hbz2 hw1r ha.1; omega
              · have := hdisj a b x hneab haw2 hbz1 hw2r ha.1; omega
              · have := hdisj a b x hneab haw2 hbz2 hw2r ha.1; omega
        exact haux U hUnd (fun u hu => ⟨of_decide_eq_true (List.mem_filter.mp hu).2, hU_dist2 u hu⟩)
    have hsub_Z : ∀ v ∈ allHoles, v ∈ G.verts.filter (fun z => decide (B z = 0)) := by
      intro v hv
      refine List.mem_filter.mpr ⟨G.complete v, decide_eq_true ?_⟩
      rcases List.mem_cons.mp hv with hvr | hvf
      · subst hvr; exact hBr
      · rcases List.mem_flatMap.mp hvf with ⟨u, hu, hvu⟩
        have hBu : 2 ≤ B u := of_decide_eq_true (List.mem_filter.mp hu).2
        rcases hpg_spec u (hU_dist2 u hu) with ⟨w₁, w₂, heq, _, huw1, hw1r, huw2, hw2r⟩
        rw [heq] at hvu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvu
        rcases hvu with hvw1 | hvw2
        · subst hvw1; exact hgate0 u v huw1 hw1r hBu
        · subst hvw2; exact hgate0 u v huw2 hw2r hBu
    have hall_len : allHoles.length = 1 + 2 * U.length := by
      dsimp only [allHoles]; rw [List.length_cons]
      have haux : ∀ l : List V, (∀ u ∈ l, u ≠ r ∧ ¬ G.adj u r) → (l.flatMap pairGates).length = 2 * l.length := by
        intro l hall; induction l with
        | nil => simp
        | cons a rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons,
            ih (fun x hx => hall x (List.Mem.tail a hx))]
          rcases hpg_spec a (hall a (List.Mem.head rest)) with ⟨w₁, w₂, heq, _⟩
          rw [heq]; simp; omega
      rw [haux U hU_dist2]; omega
    have h2U : 1 + 2 * U.length ≤ zeroCount G B := by
      have := nodup_sub_length_le hnd_all hsub_Z
      rw [hall_len] at this; exact this
    have hmass_ub : mass G B + zeroCount G B ≤ G.order + 2 * U.length := by
      unfold mass zeroCount Graph.order U
      rw [filter_len_eq_total_prop, filter_len_eq_total_prop, ← total_scale_left]
      have haux : ∀ l : List V,
          total l B + total l (fun v => if B v = 0 then 1 else 0) ≤
          l.length + total l (fun v => 2 * (if 2 ≤ B v then 1 else 0)) := by
        intro l; induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [total_cons, List.length_cons]
          have hx : B x + (if B x = 0 then 1 else 0) ≤ 1 + 2 * (if 2 ≤ B x then 1 else 0) := by
            by_cases h0 : B x = 0
            · simp [h0]
            · by_cases h2 : 2 ≤ B x
              · have hne : x ≠ r := fun h => by subst h; omega
                have hna : ¬ G.adj x r := fun hadj => by have := hnbr x hadj; omega
                rcases h2nbr x hne hna with ⟨w₁, _, _, hxw1, hw1r, _, _⟩
                have hle3 := hdist2 x w₁ hxw1 hw1r
                simp [h0, h2]; omega
              · simp [h0, h2]; omega
          omega
      exact haux G.verts
    omega
  · intro _
    let B : Board V := fun v => if v = r then 0 else 1
    refine ⟨B, mass_all_ones_except G r, ?_⟩
    rintro ⟨E, hr, hEr⟩
    have hstay : ∀ {X : Board V}, Reach G B X → X = B := by
      intro X hBX; induction hBX with
      | refl => rfl
      | tail _ hs ih =>
        subst ih; rcases hs with ⟨u, _, _, hge, _, _, _⟩; dsimp only [B] at hge; split at hge <;> omega
    rw [hstay hr] at hEr; simp [B] at hEr

/-! ## 4. Odd-`t`-PP Peeling & Even Composition of Rooted Odd-2PP -/

theorem peel_even_subboard {V : Type} [DecidableEq V] (G : Graph V) (C : Board V) (m : Nat)
    (hm : m ≤ pairSum G C) :
    ∃ E : Board V, leBoard E C ∧ mass G E = 2 * m ∧
      (∀ v, E v % 2 = 0) ∧ oddCount G (fun v => C v - E v) = oddCount G C := by
  let P : Board V := fun v => C v / 2
  rcases trim_board G P m hm with ⟨Q, hQP, hQm⟩
  let E : Board V := fun v => 2 * Q v
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro v; have := hQP v; dsimp only [P, E] at this ⊢; omega
  · unfold mass E; rw [total_scale_left]; exact congrArg (2 * ·) hQm
  · intro v; dsimp only [E]; omega
  · unfold oddCount; rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
    apply total_congr; intro v _
    have hle : 2 * Q v ≤ C v := by have := hQP v; dsimp only [P] at this; omega
    dsimp only [E]
    by_cases hodd : C v % 2 = 1
    · have h1 : (C v - 2 * Q v) % 2 = 1 := by omega
      simp [hodd, h1]
    · have h1 : (C v - 2 * Q v) % 2 ≠ 1 := by omega
      simp [hodd, h1]

theorem thm_odd_tpp_peeling_ge4 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (p t : Nat) (hp : piRooted G hconn r 1 ≤ p) (ht : 4 ≤ t)
    (hprev : HasRootedOddTPP G r p (t - 2)) :
    HasRootedOddTPP G r p t := by
  intro C hC
  have hord := piRooted_ge_order G hconn r
  have ho_le : oddCount G C ≤ G.order := by have := odd_zero_evenPile_sum G C; omega
  have hmass_eq := mass_eq_two_pairSum_add_odd G C
  have hp_le_pair : p ≤ pairSum G C := by
    have hmul : 4 * p ≤ t * p := Nat.mul_le_mul_right p ht
    omega
  rcases peel_even_subboard G C p hp_le_pair with ⟨E, hEC, hEm, _, hodd_rem⟩
  let R : Board V := fun v => C v - E v
  have hCeq : C = addBoard E R := by funext v; unfold addBoard R; have := hEC v; omega
  have hE_del : Delivers G E r 2 := by
    have h2le := piRooted_mul_le G hconn r 2
    exact (piRooted_spec G hconn r 2).1 E (by omega)
  have hR_thr : (t - 2) * p + 1 ≤ mass G R + oddCount G R := by
    have hsum : mass G C = mass G E + mass G R := by rw [hCeq, mass_add]
    have hoddR : oddCount G R = oddCount G C := hodd_rem
    have hmul : (t - 2) * p + 2 * p = t * p := by
      rw [← Nat.add_mul, show t - 2 + 2 = t by omega]
    omega
  have hR_del : Delivers G R r (t - 2) := hprev R hR_thr
  have hcomb : Delivers G (addBoard E R) r (2 + (t - 2)) :=
    (delivers_split G (addBoard E R) r 2 (t - 2)).mpr ⟨E, R, leBoard_refl _, hE_del, hR_del⟩
  rw [← hCeq, show 2 + (t - 2) = t by omega] at hcomb
  exact hcomb

theorem thm_odd2pp_even_composition {V : Type} [DecidableEq V] (G : Graph V)
    (hconn : Connected G) (r : V) (hodd : HasRootedOdd2PP G hconn r) :
    ∀ k : Nat, 1 ≤ k → HasRootedOddTPP G r (piRooted G hconn r 1) (2 * k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; exact hodd
    · have hih := ih (by omega)
      have hpeel := thm_odd_tpp_peeling_ge4 G hconn r (piRooted G hconn r 1) (2 * (m + 1))
        (Nat.le_refl _) (by omega) (by simpa [show 2 * (m + 1) - 2 = 2 * m by omega] using hih)
      exact hpeel

/-! ## 5. `F_0` Barrier, Prism Hierarchy, Connectivity Bounds, Lifts, and Signed-Transfer Duality -/

def CompleteGraph (n : Nat) : Graph (Fin n) where
  verts := List.finRange n
  nodup := List.nodup_finRange n
  complete := fun v => List.mem_finRange v
  adj := fun u v => u ≠ v
  irrefl := fun _ h => h rfl
  symm := fun h => h.symm

def K2Graph : Graph (Fin 2) := CompleteGraph 2

theorem CompleteGraph_connected (n : Nat) : Connected (CompleteGraph n) := by
  intro u v
  by_cases h : u = v
  · subst h; exact ⟨0, .refl u⟩
  · exact ⟨1, .step h (.refl v)⟩

def StarGraph (m : Nat) : Graph (Fin (m + 1)) where
  verts := List.finRange (m + 1)
  nodup := List.nodup_finRange (m + 1)
  complete := fun v => List.mem_finRange v
  adj := fun u v => (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  irrefl := by intro v h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  symm := by intro u v h; rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2

theorem StarGraph_connected (m : Nat) : Connected (StarGraph m) := by
  intro u v
  by_cases huv : u = v
  · subst huv; exact ⟨0, .refl u⟩
  · by_cases hu0 : u.val = 0
    · have hv0 : v.val ≠ 0 := fun h => huv (Fin.ext (by omega))
      exact ⟨1, .step (Or.inl ⟨hu0, hv0⟩) (.refl v)⟩
    · by_cases hv0 : v.val = 0
      · exact ⟨1, .step (Or.inr ⟨hv0, hu0⟩) (.refl v)⟩
      · exact ⟨2, .step (v := (0 : Fin (m + 1))) (Or.inr ⟨rfl, hu0⟩) (.step (Or.inl ⟨rfl, hv0⟩) (.refl v))⟩

def fibre {V W : Type} (C : Board (V × W)) (i : W) : Board V := fun v => C (v, i)

theorem mass_cart_eq_sum_fibres {V W : Type} (G : Graph V) (H : Graph W) (C : Board (V × W)) :
    mass (Cart G H) C = total H.verts (fun w => mass G (fibre C w)) := by
  unfold mass Cart fibre
  have haux : ∀ (lv : List V) (lw : List W),
      total (lv.flatMap (fun v => lw.map (fun w => (v, w)))) C =
      total lw (fun w => total lv (fun v => C (v, w))) := by
    intro lv; induction lv with
    | nil => intro lw; simp [total_zero_of_all_zero (fun _ _ => rfl)]
    | cons a rest ih =>
      intro lw
      rw [List.flatMap_cons, total_append, ih lw]
      have hmap : ∀ l : List W, total (l.map (fun w => (a, w))) C = total l (fun w => C (a, w)) := by
        intro l; induction l with
        | nil => rfl
        | cons b t iht => simp [total_cons, iht]
      rw [hmap lw, ← total_add]; rfl
  exact haux G.verts H.verts

theorem mass_cart_K2 {V : Type} (G : Graph V) (C : Board (V × Fin 2)) :
    mass (Cart G K2Graph) C = mass G (fibre C 0) + mass G (fibre C 1) := by
  rw [mass_cart_eq_sum_fibres]
  change total (List.finRange 2) (fun w => mass G (fibre C w)) = _
  have hfr : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  rw [hfr]; simp only [total_cons, total_nil, Nat.add_zero]

def F0_prism {V : Type} (G : Graph V) (C : Board (V × Fin 2)) : Nat :=
  mass G (fibre C 0) + pairSum G (fibre C 1)

theorem thm_F0_step_noninc {V : Type} [DecidableEq V] (G : Graph V)
    {C C' : Board (V × Fin 2)} (hs : Step (Cart G K2Graph) C C') :
    F0_prism G C' ≤ F0_prism G C := by
  rcases hs with ⟨⟨u, i⟩, ⟨v, j⟩, hadj, hge, hu, hv, hoth⟩
  have hsum_single : ∀ (f g : V → Nat) (a : V) (delta_f delta_g : Nat),
      g a + delta_f = f a + delta_g →
      (∀ w, w ≠ a → g w = f w) →
      total G.verts g + delta_f = total G.verts f + delta_g := by
    intro f g a df dg ha hrest
    have haux : ∀ l : List V, l.Nodup →
        total l g + (if a ∈ l then df else 0) = total l f + (if a ∈ l then dg else 0) := by
      intro l hnd; induction l with
      | nil => simp
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd; simp only [total_cons]
        have hrec := ih hnd.2
        by_cases hxa : x = a
        · subst hxa; simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1] at hrec ⊢; omega
        · have hax : a ≠ x := Ne.symm hxa
          have hgx := hrest x hxa
          simp only [List.mem_cons, hax, false_or] at hrec ⊢; omega
    have hf := haux G.verts G.nodup; simp only [G.complete a, ↓reduceIte] at hf; exact hf
  rcases hadj with ⟨huv_eq, hij⟩ | ⟨hij_eq, huv⟩
  · dsimp only at huv_eq hij; subst huv_eq
    have hi_cases : i = 0 ∨ i = 1 := by rcases i with ⟨val, hlt⟩; omega
    have hj_cases : j = 0 ∨ j = 1 := by rcases j with ⟨val, hlt⟩; omega
    rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
    · exact absurd rfl hij
    · have h0 : mass G (fibre C' 0) + 2 = mass G (fibre C 0) := by
        have := hsum_single (fibre C 0) (fibre C' 0) u 2 0 (by simpa [fibre] using hu)
          (fun w hwu => hoth (w, 0) (fun h => hwu (congrArg Prod.fst h)) (by intro h; cases h))
        unfold mass; omega
      have h1 : pairSum G (fibre C' 1) ≤ pairSum G (fibre C 1) + 1 := by
        have hv1 : C' (u, 1) = C (u, 1) + 1 := hv
        let d := C' (u, 1) / 2 - C (u, 1) / 2
        have hd : d ≤ 1 := by dsimp only [d]; omega
        have heq := hsum_single (fun w => fibre C 1 w / 2) (fun w => fibre C' 1 w / 2) u 0 d
          (by dsimp only [d, fibre]; omega)
          (fun w hwu => congrArg (· / 2) (hoth (w, 1) (by intro h; cases h) (fun h => hwu (congrArg Prod.fst h))))
        unfold pairSum; omega
      unfold F0_prism; omega
    · have h0 : mass G (fibre C' 0) = mass G (fibre C 0) + 1 := by
        have := hsum_single (fibre C 0) (fibre C' 0) u 0 1 (by simpa [fibre] using hv)
          (fun w hwu => hoth (w, 0) (by intro h; cases h) (fun h => hwu (congrArg Prod.fst h)))
        unfold mass; omega
      have h1 : pairSum G (fibre C' 1) + 1 = pairSum G (fibre C 1) := by
        have hu1 : C' (u, 1) + 2 = C (u, 1) := hu
        have := hsum_single (fun w => fibre C 1 w / 2) (fun w => fibre C' 1 w / 2) u 1 0
          (by dsimp only [fibre]; omega)
          (fun w hwu => congrArg (· / 2) (hoth (w, 1) (fun h => hwu (congrArg Prod.fst h)) (by intro h; cases h)))
        unfold pairSum; omega
      unfold F0_prism; omega
    · exact absurd rfl hij
  · dsimp only at hij_eq huv; subst hij_eq
    have hne : u ≠ v := fun h => G.irrefl u (h ▸ huv)
    have hi_cases : i = 0 ∨ i = 1 := by rcases i with ⟨val, hlt⟩; omega
    rcases hi_cases with rfl | rfl
    · have hstep0 : Step G (fibre C 0) (fibre C' 0) :=
        ⟨u, v, huv, hge, hu, hv, fun w hwu hwv =>
          hoth (w, 0) (fun h => hwu (congrArg Prod.fst h)) (fun h => hwv (congrArg Prod.fst h))⟩
      have hm0 := step_mass G hstep0
      have hp1 : pairSum G (fibre C' 1) = pairSum G (fibre C 1) := by
        unfold pairSum; apply total_congr; intro w _
        exact congrArg (· / 2) (hoth (w, 1) (by intro h; cases h) (by intro h; cases h))
      unfold F0_prism; omega
    · have hu1 : C' (u, 1) + 2 = C (u, 1) := hu
      have hv1 : C' (v, 1) = C (v, 1) + 1 := hv
      have hm0 : mass G (fibre C' 0) = mass G (fibre C 0) := by
        unfold mass; apply total_congr; intro w _
        exact hoth (w, 0) (by intro h; cases h) (by intro h; cases h)
      have hpair_le : pairSum G (fibre C' 1) ≤ pairSum G (fibre C 1) := by
        have haux : ∀ l : List V, l.Nodup →
            total l (fun w => fibre C' 1 w / 2) + (if u ∈ l then 1 else 0) ≤
            total l (fun w => fibre C 1 w / 2) + (if v ∈ l then 1 else 0) := by
          intro l hnd; induction l with
          | nil => simp
          | cons x rest ih =>
            rw [List.nodup_cons] at hnd; simp only [total_cons]
            have hrec := ih hnd.2
            by_cases hxu : x = u
            · subst hxu; have hvx : v ≠ x := Ne.symm hne
              simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1, hvx, false_or] at hrec ⊢
              change C' (x, 1) / 2 + total rest (fun w => fibre C' 1 w / 2) + 1 ≤
                     C (x, 1) / 2 + total rest (fun w => fibre C 1 w / 2) + (if v ∈ rest then 1 else 0)
              omega
            · by_cases hxv : x = v
              · subst hxv; have hux : u ≠ x := hne
                simp only [List.mem_cons, hux, false_or, true_or, ↓reduceIte, hnd.1] at hrec ⊢
                change C' (x, 1) / 2 + total rest (fun w => fibre C' 1 w / 2) + (if u ∈ rest then 1 else 0) ≤
                       C (x, 1) / 2 + total rest (fun w => fibre C 1 w / 2) + 1
                omega
              · have hux : u ≠ x := Ne.symm hxu; have hvx : v ≠ x := Ne.symm hxv
                have hxeq : C' (x, 1) = C (x, 1) :=
                  hoth (x, 1) (fun h => hxu (congrArg Prod.fst h)) (fun h => hxv (congrArg Prod.fst h))
                simp only [List.mem_cons, hux, hvx, false_or] at hrec ⊢
                change C' (x, 1) / 2 + total rest (fun w => fibre C' 1 w / 2) + (if u ∈ rest then 1 else 0) ≤
                       C (x, 1) / 2 + total rest (fun w => fibre C 1 w / 2) + (if v ∈ rest then 1 else 0)
                rw [hxeq]; omega
        have hf := haux G.verts G.nodup; simp only [G.complete u, G.complete v, ↓reduceIte] at hf
        unfold pairSum; omega
      unfold F0_prism; omega

theorem thm_F0_reach_noninc {V : Type} [DecidableEq V] (G : Graph V)
    {C E : Board (V × Fin 2)} (hr : Reach (Cart G K2Graph) C E) :
    F0_prism G E ≤ F0_prism G C := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (thm_F0_step_noninc G hs) ih

theorem thm_F0_barrier {V : Type} [DecidableEq V] (G : Graph V) (r : V) (p : Nat)
    (C E : Board (V × Fin 2))
    (hmass : mass (Cart G K2Graph) C = 2 * p)
    (hfail : IsOdd2PPFailure G r p (fibre C 1))
    (hr : Reach (Cart G K2Graph) C E) :
    mass G (fibre E 0) < p := by
  have hm := mass_cart_K2 G C
  have h1 := mass_eq_two_pairSum_add_odd G (fibre C 1)
  have h2 := ceilHalfMass_eq_pairSum_add_odd G (fibre C 1)
  have hceil := (odd2PP_threshold_iff G p (fibre C 1)).mp hfail.2
  have hF0_C : F0_prism G C < p := by unfold F0_prism; omega
  have hF0_E := thm_F0_reach_noninc G hr
  unfold F0_prism at hF0_E; omega

theorem reach_lift_fibre {V W : Type} [DecidableEq W] (G : Graph V) (H : Graph W) (i : W)
    {A B : Board V} (hr : Reach G A B) (C : Board (V × W)) (hC : fibre C i = A) :
    ∃ C' : Board (V × W), Reach (Cart G H) C C' ∧
      fibre C' i = B ∧ ∀ j, j ≠ i → fibre C' j = fibre C j := by
  induction hr generalizing C with
  | refl => exact ⟨C, .refl C, hC, fun _ _ => rfl⟩
  | @tail M N _ hs ih =>
    rcases ih C hC with ⟨CM, hrM, hMi, hMoth⟩
    rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
    let CN : Board (V × W) := fun p => if p.2 = i then N p.1 else CM p
    have hstep : Step (Cart G H) CM CN := by
      refine ⟨(u, i), (v, i), Or.inr ⟨rfl, hadj⟩, ?_, ?_, ?_, ?_⟩
      · have : CM (u, i) = M u := congrFun hMi u; omega
      · have : CM (u, i) = M u := congrFun hMi u; simp [CN, hu, this]
      · have : CM (v, i) = M v := congrFun hMi v; simp [CN, hv, this]
      · intro ⟨w, j⟩ h1 h2; dsimp only [CN]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
          have hwu : w ≠ u := fun h => h1 (by rw [h])
          have hwv : w ≠ v := fun h => h2 (by rw [h])
          have hMw : CM (w, j) = M w := congrFun hMi w
          rw [hMw]; exact hoth w hwu hwv
        · simp [hji]
    refine ⟨CN, .tail hrM hstep, ?_, ?_⟩
    · funext w; simp [fibre, CN]
    · intro j hji; funext w; simp [fibre, CN, hji]; exact congrFun (hMoth j hji) w

theorem reach_sweep_fibre {V W : Type} [DecidableEq V] [DecidableEq W] (G : Graph V) (H : Graph W)
    {i j : W} (hij : H.adj i j) (C : Board (V × W)) :
    ∃ C' : Board (V × W), Reach (Cart G H) C C' ∧
      leBoard (addBoard (fibre C j) (halfFloor (fibre C i))) (fibre C' j) ∧
      ∀ k, k ≠ i → k ≠ j → fibre C' k = fibre C k := by
  have hne : i ≠ j := fun h => H.irrefl i (h ▸ hij)
  have haux : ∀ l : List V, l.Nodup →
      ∀ D : Board (V × W),
      ∃ D' : Board (V × W), Reach (Cart G H) D D' ∧
        (∀ v, D' (v, j) = D (v, j) + (if v ∈ l then D (v, i) / 2 else 0)) ∧
        (∀ v, v ∉ l → D' (v, i) = D (v, i)) ∧
        (∀ k, k ≠ i → k ≠ j → fibre D' k = fibre D k) := by
    intro l; induction l with
    | nil => intro _ D; exact ⟨D, .refl D, fun v => by simp, fun _ _ => rfl, fun _ _ _ => rfl⟩
    | cons a rest ih =>
      intro hnd D; rw [List.nodup_cons] at hnd
      let q := D (a, i) / 2
      have hadj_ai : (Cart G H).adj (a, i) (a, j) := Or.inl ⟨rfl, hij⟩
      have hpush : Reach (Cart G H) (single (a, i) (2 * q)) (single (a, j) q) :=
        reach_edge_push (Cart G H) hadj_ai q
      let rem : Board (V × W) := fun p => if p = (a, i) then D (a, i) - 2 * q else D p
      have hDeq : D = addBoard (single (a, i) (2 * q)) rem := by
        funext p; unfold addBoard single rem
        by_cases hp : p = (a, i)
        · subst hp; simp only [↓reduceIte, q]; omega
        · simp [hp]
      let D1 := addBoard (single (a, j) q) rem
      have hr1 : Reach (Cart G H) D D1 := by
        rw [hDeq]; exact reach_add_right (Cart G H) rem hpush
      rcases ih hnd.2 D1 with ⟨D', hr2, hj', hi', hoth'⟩
      refine ⟨D', reach_trans hr1 hr2, ?_, ?_, ?_⟩
      · intro v; rw [hj' v]
        by_cases hva : v = a
        · subst hva
          have h1 : D1 (v, j) = D (v, j) + q := by
            unfold D1 addBoard single rem
            have hne_p : (v, j) ≠ (v, i) := fun h => hne (congrArg Prod.snd h).symm
            simp [hne_p, Nat.add_comm]
          simp [hnd.1, h1, q]
        · have hne1 : (v, j) ≠ (a, j) := fun h => hva (congrArg Prod.fst h)
          have hne2 : (v, j) ≠ (a, i) := fun h => hva (congrArg Prod.fst h)
          have hne3 : (v, i) ≠ (a, j) := fun h => hva (congrArg Prod.fst h)
          have hne4 : (v, i) ≠ (a, i) := fun h => hva (congrArg Prod.fst h)
          have hD1j : D1 (v, j) = D (v, j) := by unfold D1 addBoard single rem; simp [hne1, hne2]
          have hD1i : D1 (v, i) = D (v, i) := by unfold D1 addBoard single rem; simp [hne3, hne4]
          simp [hva, hD1j, hD1i]
      · intro v hv
        have hva : v ≠ a := fun h => hv (h ▸ List.Mem.head rest)
        have hvr : v ∉ rest := fun h => hv (List.Mem.tail a h)
        rw [hi' v hvr]; unfold D1 addBoard single rem
        have hne1 : (v, i) ≠ (a, j) := fun h => hva (congrArg Prod.fst h)
        have hne2 : (v, i) ≠ (a, i) := fun h => hva (congrArg Prod.fst h)
        simp [hne1, hne2]
      · intro k hki hkj; rw [hoth' k hki hkj]
        funext v; unfold fibre D1 addBoard single rem
        have hne1 : (v, k) ≠ (a, j) := fun h => hkj (congrArg Prod.snd h)
        have hne2 : (v, k) ≠ (a, i) := fun h => hki (congrArg Prod.snd h)
        simp [hne1, hne2]
  rcases haux G.verts G.nodup C with ⟨C', hr, hj', _, hoth⟩
  refine ⟨C', hr, fun v => ?_, hoth⟩
  unfold addBoard halfFloor fibre
  have := hj' v; simp only [G.complete v, ↓reduceIte] at this; omega

/-- **Complete Prism Hierarchy:**
    `HasRootedOddTPP 2 → HasKStepPZL2PP 1 → HasPZL2PP → HasZL2PP → π(G □ K_2, (r, 0)) ≤ 2p`. -/
theorem thm_pzl_hierarchy {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (p : Nat) (hp : piRooted G hconn r 1 ≤ p) :
    (HasRootedOddTPP G r p 2 → HasKStepPZL2PP G r p 1) ∧
    (∀ k, HasKStepPZL2PP G r p k → HasPZL2PP G r p) ∧
    (HasPZL2PP G r p → HasZL2PP G r p) ∧
    (HasZL2PP G r p → HasRootedUpper (Cart G K2Graph) (r, 0) 1 (2 * p)) := by
  have h10 : K2Graph.adj 1 0 := show (1 : Fin 2) ≠ 0 by decide
  have h01 : K2Graph.adj 0 1 := show (0 : Fin 2) ≠ 1 by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hodd A B hfail _ _; exact absurd (hodd B hfail.2) hfail.1
  · intro k hk A B hfail hAr hmass
    rcases hk A B hfail hAr hmass with ⟨_, _, B', hzl, hsol⟩
    exact ⟨B', zeroLossReachN_to_zeroLossReach hzl, hsol⟩
  · intro hpzl A B hfail hAr hmass _; exact hpzl A B hfail hAr hmass
  · intro hzl C hCmass
    rcases trim_board (Cart G K2Graph) C (2 * p) hCmass with ⟨C0, hC0C, hC0m⟩
    suffices hwin : Solves (Cart G K2Graph) C0 (r, 0) from solves_mono _ hC0C hwin
    let A := fibre C0 0
    let B := fibre C0 1
    have hABm : mass G A + mass G B = 2 * p := by rw [← mass_cart_K2]; exact hC0m
    by_cases hAr : 1 ≤ A r
    · exact ⟨C0, .refl C0, hAr⟩
    · have hAr0 : A r = 0 := by omega
      by_cases hB2 : Delivers G B r 2
      · rcases hB2 with ⟨E1, hr1, hE1⟩
        rcases reach_lift_fibre G K2Graph 1 hr1 C0 rfl with ⟨C1, hrC1, hC1_1, _⟩
        have hge2 : 2 ≤ C1 (r, 1) := by have := congrFun hC1_1 r; dsimp only [fibre] at this; omega
        have hadj_r : (Cart G K2Graph).adj (r, (1 : Fin 2)) (r, (0 : Fin 2)) := Or.inl ⟨rfl, h10⟩
        have hstep := reach_edge_push (Cart G K2Graph) hadj_r 1
        have hle : leBoard (single (r, (1 : Fin 2)) 2) C1 := fun x => by
          unfold single; split
          · next h => subst h; exact hge2
          · exact Nat.zero_le _
        rcases reach_mono (Cart G K2Graph) hle hstep with ⟨E, hrE, hE⟩
        exact ⟨E, reach_trans hrC1 hrE, by have := hE (r, 0); simp [single] at this; exact this⟩
      · by_cases hceil : ceilHalfMass G B ≤ p
        · rcases reach_sweep_fibre G K2Graph h10 C0 with ⟨C1, hr1, hle1, _⟩
          have hmass0 : p ≤ mass G (fibre C1 0) := by
            have h1 := mass_mono G hle1; rw [mass_add] at h1
            have h2 := mass_eq_two_pairSum_add_odd G B
            have h3 := ceilHalfMass_eq_pairSum_add_odd G B
            have hpf : mass G (halfFloor B) = pairSum G B := rfl
            change mass G A + mass G (halfFloor B) ≤ mass G (fibre C1 0) at h1
            omega
          rcases (piRooted_spec G hconn r 1).1 (fibre C1 0) (Nat.le_trans hp hmass0) with ⟨E0, hrE0, hE0r⟩
          rcases reach_lift_fibre G K2Graph 0 hrE0 C1 rfl with ⟨C2, hr2, hC2_0, _⟩
          exact ⟨C2, reach_trans hr1 hr2, by have := congrFun hC2_0 r; dsimp only [fibre] at this; omega⟩
        · have hfail : IsOdd2PPFailure G r p B := ⟨hB2, (odd2PP_threshold_iff G p B).mpr (by omega)⟩
          by_cases hrep : ∃ u : V, repairSet1 G r B u ∧ 2 ≤ A u
          · rcases hrep with ⟨u, hru, hAu2⟩
            have hC0u : 2 ≤ C0 (u, 0) := hAu2
            let C1 : Board (V × Fin 2) := fun x =>
              if x = (u, 0) then C0 (u, 0) - 2 else if x = (u, 1) then C0 (u, 1) + 1 else C0 x
            have hadj_u : (Cart G K2Graph).adj (u, (0 : Fin 2)) (u, (1 : Fin 2)) := Or.inl ⟨rfl, h01⟩
            have hst : Step (Cart G K2Graph) C0 C1 := by
              refine ⟨(u, 0), (u, 1), hadj_u, hC0u, ?_, ?_, ?_⟩
              · simp [C1]; omega
              · simp [C1]
              · intro x h1 h2; simp [C1, h1, h2]
            have hleB : leBoard (addBoard B (single u 1)) (fibre C1 1) := fun w => by
              unfold addBoard single fibre C1
              change B w + (if w = u then 1 else 0) ≤ _
              have hBw : B w = C0 (w, 1) := rfl
              rw [hBw]
              by_cases hwu : w = u
              · subst hwu; simp
              · have hne1 : (w, (1 : Fin 2)) ≠ (u, 0) := by intro h; cases h
                have hne2 : (w, (1 : Fin 2)) ≠ (u, 1) := fun h => hwu (congrArg Prod.fst h)
                simp [hwu, hne1, hne2]
            rcases delivers_mono G hleB hru with ⟨E1, hr1, hE1⟩
            rcases reach_lift_fibre G K2Graph 1 hr1 C1 rfl with ⟨C2, hr2, hC2_1, _⟩
            have hge2 : 2 ≤ C2 (r, 1) := by have := congrFun hC2_1 r; dsimp only [fibre] at this; omega
            have hadj_r : (Cart G K2Graph).adj (r, (1 : Fin 2)) (r, (0 : Fin 2)) := Or.inl ⟨rfl, h10⟩
            have hstep := reach_edge_push (Cart G K2Graph) hadj_r 1
            have hle : leBoard (single (r, (1 : Fin 2)) 2) C2 := fun x => by
              unfold single; split
              · next h => subst h; exact hge2
              · exact Nat.zero_le _
            rcases reach_mono (Cart G K2Graph) hle hstep with ⟨E, hrE, hE⟩
            exact ⟨E, reach_trans (reach_head hst hr2) hrE, by have := hE (r, 0); simp [single] at this; exact this⟩
          · have hA_le : ∀ u, repairSet1 G r B u → A u ≤ 1 := fun u hru => by
              apply Classical.byContradiction; intro hgt; exact hrep ⟨u, hru, by omega⟩
            rcases hzl A B hfail hAr0 hABm hA_le with ⟨B', hzlB, hsol0⟩
            rcases reach_lift_fibre G K2Graph 1 (zeroLossReach_to_reach hzlB) C0 rfl with ⟨C1, hr1, hC1_1, hC1_oth⟩
            rcases reach_sweep_fibre G K2Graph h10 C1 with ⟨C2, hr2, hle2, _⟩
            have hC1_0 : fibre C1 0 = A := hC1_oth 0 (by decide)
            rw [hC1_0, hC1_1] at hle2
            rcases solves_mono G hle2 hsol0 with ⟨E0, hrE0, hE0r⟩
            rcases reach_lift_fibre G K2Graph 0 hrE0 C2 rfl with ⟨C3, hr3, hC3_0, _⟩
            exact ⟨C3, reach_trans (reach_trans hr1 hr2) hr3,
              by have := congrFun hC3_0 r; dsimp only [fibre] at this; omega⟩

/-! ### Split-Vertex 2-Flow Augmentation (`k = 2` Menger) & Connectivity Hole Bounds -/

private inductive WalkAvoidLen {V : Type} (G : Graph V) (S : List V) : V → V → Nat → Prop where
  | refl {a : V} : a ∉ S → WalkAvoidLen G S a a 0
  | step {a b c : V} {k : Nat} : a ∉ S → G.adj a b → WalkAvoidLen G S b c k → WalkAvoidLen G S a c (k + 1)

private def IsSimpleAdjList {V : Type} (G : Graph V) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => G.adj x y ∧ IsSimpleAdjList G (y :: rest)

private theorem walkAvoid_to_simpleList {V : Type} [DecidableEq V] (G : Graph V) {S : List V}
    {u v : V} (hw : WalkAvoid G S u v) (hne : u ≠ v) :
    ∃ P : List V, P.Nodup ∧ ∃ h2 : 2 ≤ P.length,
      P[0]'(by omega) = u ∧ P[P.length - 1]'(by omega) = v ∧
      (∀ x ∈ P, x ∉ S) ∧
      (∀ i : Nat, (hi : i + 1 < P.length) → G.adj (P[i]'(by omega)) (P[i + 1]'hi)) := by
  have htoL : ∀ {a b : V}, WalkAvoid G S a b → ∃ k, WalkAvoidLen G S a b k := by
    intro a b h; induction h with
    | refl ha => exact ⟨0, .refl ha⟩
    | step ha hadj _ ih => rcases ih with ⟨k, hk⟩; exact ⟨k + 1, .step ha hadj hk⟩
  rcases nat_least (fun k => WalkAvoidLen G S u v k) (htoL hw) with ⟨L, hL, hmin⟩
  have hbuild : ∀ (k : Nat) (a : V), WalkAvoidLen G S a v k → a ≠ v →
      (∀ k', k' < k → ¬ WalkAvoidLen G S a v k') →
      ∃ P : List V, P.Nodup ∧ P.length = k + 1 ∧
        P.head? = some a ∧ P.getLast? = some v ∧
        (∀ x ∈ P, x ∉ S) ∧ IsSimpleAdjList G P ∧
        (∀ x ∈ P, ∃ d, d ≤ k ∧ WalkAvoidLen G S x v d) := by
    intro k; induction k with
    | zero => intro a h0 hne'; cases h0; exact absurd rfl hne'
    | succ m ih =>
      intro a hsucc hne' hmin'
      cases hsucc with
      | @step _ b _ _ ha hadj hbv =>
        by_cases hbv_eq : b = v
        · subst hbv_eq
          have hm0 : m = 0 := by
            cases hbv with
            | refl _ => rfl
            | @step _ c _ m' hb' _ _ =>
              exact absurd (.step ha hadj (.refl hb')) (hmin' 1 (by omega))
          subst hm0
          have hvS : b ∉ S := by cases hbv with | refl h => exact h
          refine ⟨[a, b], by simp [hne'], rfl, rfl, rfl, ?_, ⟨hadj, trivial⟩, ?_⟩
          · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl; exact ha; exact hvS
          · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨1, Nat.le_refl 1, .step ha hadj (.refl hvS)⟩
            · exact ⟨0, by omega, .refl hvS⟩
        · have hbmin : ∀ k', k' < m → ¬ WalkAvoidLen G S b v k' := fun k' hk' hwk' =>
            hmin' (k' + 1) (by omega) (.step ha hadj hwk')
          rcases ih b hbv hbv_eq hbmin with ⟨Q, hQnd, hQlen, hQhd, hQlast, hQS, hQadj, hQdist⟩
          have hanQ : a ∉ Q := fun haQ => by
            rcases hQdist a haQ with ⟨d, hdm, hda⟩; exact hmin' d (by omega) hda
          cases Q with
          | nil => simp at hQhd
          | cons q0 qs =>
            simp at hQhd; subst hQhd
            refine ⟨a :: q0 :: qs, List.nodup_cons.mpr ⟨hanQ, hQnd⟩, by simp at hQlen ⊢; omega,
              rfl, by simpa using hQlast, ?_, ⟨hadj, hQadj⟩, ?_⟩
            · intro x hx; rcases List.mem_cons.mp hx with rfl | hxq; exact ha; exact hQS x hxq
            · intro x hx; rcases List.mem_cons.mp hx with rfl | hxq
              · exact ⟨m + 1, Nat.le_refl _, .step ha hadj hbv⟩
              · rcases hQdist x hxq with ⟨d, hdm, hdx⟩; exact ⟨d, by omega, hdx⟩
  rcases hbuild L u hL hne hmin with ⟨P, hPnd, hPlen, hPhd, hPlast, hPS, hPadj, _⟩
  have hLpos : 1 ≤ L := by cases L with | zero => cases hL; exact absurd rfl hne | succ _ => omega
  have hlen2 : 2 ≤ P.length := by omega
  have h0 : P[0]'(by omega) = u := by cases P with | nil => simp at hlen2 | cons a _ => simp at hPhd; exact hPhd
  have hlast : P[P.length - 1]'(by omega) = v := by
    have haux : ∀ l : List V, (hl : 1 ≤ l.length) → l.getLast? = some v → l[l.length - 1]'(by omega) = v := by
      intro l; induction l with
      | nil => intro hl; simp at hl
      | cons a rest ih =>
        intro _ hgl
        cases rest with
        | nil => simp at hgl; exact hgl
        | cons b rs => exact ih (by simp) (by simpa using hgl)
    exact haux P (by omega) hPlast
  have hstep : ∀ (l : List V), IsSimpleAdjList G l →
      ∀ i : Nat, (hi : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'hi) := by
    intro l; induction l with
    | nil => intro _ i hi; simp at hi
    | cons a rest ih =>
      intro hadj i hi
      cases rest with
      | nil => simp at hi
      | cons b rs =>
        cases i with
        | zero => exact hadj.1
        | succ j => exact ih hadj.2 j (by simp at hi ⊢; omega)
  exact ⟨P, hPnd, hlen2, h0, hlast, hPS, hstep P hPadj⟩

private inductive GenReach {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : GenReach R x x
  | tail {x y z : α} : GenReach R x y → R y z → GenReach R x z

private theorem genReach_to_simpleList {α : Type} [DecidableEq α] {R : α → α → Prop}
    {s t : α} (hr : GenReach R s t) :
    ∃ Q : List α, Q.Nodup ∧ ∃ h1 : 1 ≤ Q.length,
      Q[0]'(by omega) = s ∧ Q[Q.length - 1]'(by omega) = t ∧
      ∀ i : Nat, (hi : i + 1 < Q.length) → R (Q[i]'(by omega)) (Q[i + 1]'hi) := by
  have hraw : ∃ Q : List α, ∃ h1 : 1 ≤ Q.length,
      Q[0]'(by omega) = s ∧ Q[Q.length - 1]'(by omega) = t ∧
      ∀ i : Nat, (hi : i + 1 < Q.length) → R (Q[i]'(by omega)) (Q[i + 1]'hi) := by
    induction hr with
    | refl => exact ⟨[s], by simp, rfl, rfl, fun i hi => by simp at hi⟩
    | @tail y z _ hstep ih =>
      rcases ih with ⟨Q, hQ1, hQ0, hQlast, hQadj⟩
      refine ⟨Q ++ [z], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]; exact hQ0
      · have hlen : (Q ++ [z]).length - 1 = Q.length := by simp
        simp only [hlen, List.getElem_append_right (Nat.le_refl Q.length), Nat.sub_self, List.getElem_singleton]
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < Q.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hQadj i hlt
        · have heq : i = Q.length - 1 := by omega
          have hi1 : i + 1 = Q.length := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have h1 : Q[i]'(by omega) = y := by simpa [heq] using hQlast
          have h2 : ([z] : List α)[i + 1 - Q.length]'(by simp; omega) = z := by simp [hi1]
          rw [h1, h2]; exact hstep
  have hcut : ∀ (n : Nat) (Q : List α), Q.length ≤ n → (h1 : 1 ≤ Q.length) →
      Q[0]'(by omega) = s → Q[Q.length - 1]'(by omega) = t →
      (∀ i : Nat, (hi : i + 1 < Q.length) → R (Q[i]'(by omega)) (Q[i + 1]'hi)) →
      ∃ Q' : List α, Q'.Nodup ∧ ∃ h1' : 1 ≤ Q'.length,
        Q'[0]'(by omega) = s ∧ Q'[Q'.length - 1]'(by omega) = t ∧
        ∀ i : Nat, (hi : i + 1 < Q'.length) → R (Q'[i]'(by omega)) (Q'[i + 1]'hi) := by
    intro n; induction n with
    | zero => intro Q hle h1; omega
    | succ m ih =>
      intro Q hle h1 h0 hlast hadj
      by_cases hnd : Q.Nodup
      · exact ⟨Q, hnd, h1, h0, hlast, hadj⟩
      · have hex_dup : ∃ a b : Nat, ∃ hab : a < b, ∃ (hb : b < Q.length), Q[a]'(by omega) = Q[b]'hb := by
          have haux : ∀ (l : List α), ¬ l.Nodup →
              ∃ a b : Nat, ∃ hab : a < b, ∃ (hb : b < l.length), l[a]'(by omega) = l[b]'hb := by
            intro l; induction l with
            | nil => intro h; exact absurd List.nodup_nil h
            | cons x rest ihr =>
              intro h
              by_cases hxr : x ∈ rest
              · rcases List.getElem_of_mem hxr with ⟨j, hj, hxj⟩
                exact ⟨0, j + 1, by omega, by simp; omega, by simpa using hxj.symm⟩
              · have hnr : ¬ rest.Nodup := fun hnd' => h (List.nodup_cons.mpr ⟨hxr, hnd'⟩)
                rcases ihr hnr with ⟨a, b, hab, hb, heq⟩
                exact ⟨a + 1, b + 1, by omega, by simp; omega, by simpa using heq⟩
          exact haux Q hnd
        rcases hex_dup with ⟨a, b, hab, hb, heq⟩
        let Q1 := Q.take a ++ Q.drop b
        have hQ1len : Q1.length = a + (Q.length - b) := by
          simp [Q1, List.length_take, List.length_drop]; omega
        have hQ1_ge1 : 1 ≤ Q1.length := by omega
        have hQ1_get : ∀ i (hi : i < Q1.length),
            Q1[i]'hi = if h : i < a then Q[i]'(by omega) else Q[b + (i - a)]'(by omega) := by
          intro i hi; dsimp only [Q1]
          have hta : (Q.take a).length = a := by rw [List.length_take]; omega
          by_cases hia : i < a
          · rw [List.getElem_append_left (by omega), List.getElem_take]; simp only [hia, ↓reduceDIte]
          · rw [List.getElem_append_right (by omega), List.getElem_drop]
            have hidx : b + (i - (Q.take a).length) = b + (i - a) := by omega
            simp only [hia, ↓reduceDIte, hidx]
        have hQ1_0 : Q1[0]'(by omega) = s := by
          rw [hQ1_get 0 (by omega)]
          by_cases ha0 : 0 < a
          · simp only [ha0, ↓reduceDIte]; exact h0
          · have haeq : a = 0 := by omega
            simp only [ha0, ↓reduceDIte]; subst haeq; simpa [← heq] using h0
        have hQ1_last : Q1[Q1.length - 1]'(by omega) = t := by
          rw [hQ1_get (Q1.length - 1) (by omega)]
          have hna : ¬ (Q1.length - 1 < a) := by omega
          simp only [hna, ↓reduceDIte]
          have hidx : b + (Q1.length - 1 - a) = Q.length - 1 := by omega
          simpa [hidx] using hlast
        have hQ1_adj : ∀ i (hi : i + 1 < Q1.length), R (Q1[i]'(by omega)) (Q1[i + 1]'hi) := by
          intro i hi
          rw [hQ1_get i (by omega), hQ1_get (i + 1) hi]
          by_cases h1' : i + 1 < a
          · have h0' : i < a := by omega
            simp only [h0', h1', ↓reduceDIte]; exact hadj i (by omega)
          · by_cases h0' : i < a
            · have hi_eq : i + 1 = a := by omega
              simp only [h0', h1', ↓reduceDIte]
              have hidx : b + (i + 1 - a) = b := by omega
              have hstep := hadj i (by omega)
              have hrhs : Q[b + (i + 1 - a)]'(by omega) = Q[i + 1]'(by omega) := by
                simp only [hidx]; rw [← heq]; congr 1; exact hi_eq.symm
              rw [hrhs]; exact hstep
            · simp only [h0', h1', ↓reduceDIte]
              have hidx : b + (i + 1 - a) = (b + (i - a)) + 1 := by omega
              simpa [hidx] using hadj (b + (i - a)) (by omega)
        exact ih Q1 (by omega) hQ1_ge1 hQ1_0 hQ1_last hQ1_adj
  rcases hraw with ⟨Q, h1, h0, hlast, hadj⟩
  exact hcut Q.length Q (Nat.le_refl _) h1 h0 hlast hadj

private theorem ite_true_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- Indicator 1-flow along consecutive edges of a vertex list `P`. -/
private noncomputable def pathFlow {V : Type} [DecidableEq V] (P : List V) (x w : V) : Nat :=
  open Classical in
  if ∃ i : Nat, ∃ hi : i + 1 < P.length, P[i]'(by omega) = x ∧ P[i + 1]'hi = w then 1 else 0

private theorem pathFlow_adj {V : Type} [DecidableEq V] {G : Graph V} (P : List V)
    (hadj : ∀ i : Nat, (hi : i + 1 < P.length) → G.adj (P[i]'(by omega)) (P[i + 1]'hi))
    {x w : V} (hpos : 0 < pathFlow P x w) : G.adj x w := by
  classical
  unfold pathFlow at hpos
  split at hpos
  · next h => rcases h with ⟨i, hi, rfl, rfl⟩; exact hadj i hi
  · omega

private theorem pathFlow_out {V : Type} [DecidableEq V] (G : Graph V) (P : List V)
    (hnd : P.Nodup) (hlen2 : 2 ≤ P.length) (v : V) :
    total G.verts (fun w => pathFlow P v w) =
      if v ∈ P ∧ v ≠ P[P.length - 1]'(by omega) then 1 else 0 := by
  classical
  by_cases hv : v ∈ P ∧ v ≠ P[P.length - 1]'(by omega)
  · rw [ite_true_eq hv]
    rcases List.getElem_of_mem hv.1 with ⟨i, hi, rfl⟩
    have hi1 : i + 1 < P.length := by
      by_cases hlt : i + 1 < P.length; exact hlt
      have heq : i = P.length - 1 := by omega
      exact absurd (by congr 1) hv.2
    have hcongr : total G.verts (fun w => pathFlow P (P[i]'hi) w) =
        total G.verts (fun w => if w = P[i + 1]'hi1 then 1 else 0) := by
      apply total_congr; intro w _; unfold pathFlow
      by_cases hw : w = P[i + 1]'hi1
      · subst hw; rw [ite_true_eq rfl]; exact ite_true_eq ⟨i, hi1, rfl, rfl⟩
      · rw [ite_false_eq hw]
        apply ite_false_eq; rintro ⟨j, hj, hji, hjw⟩
        have heqij : j = i := nodup_getElem_inj hnd (by omega) hi hji
        subst heqij; exact absurd hjw.symm hw
    rw [hcongr, total_ite_eq G.nodup (G.complete _)]
  · rw [ite_false_eq hv]
    apply total_zero_of_all_zero; intro w _; unfold pathFlow
    apply ite_false_eq; rintro ⟨i, hi, rfl, rfl⟩
    apply hv; refine ⟨List.getElem_mem _, fun heq => ?_⟩
    have := nodup_getElem_inj hnd (by omega) (by omega) heq; omega

private theorem pathFlow_in {V : Type} [DecidableEq V] (G : Graph V) (P : List V)
    (hnd : P.Nodup) (hlen2 : 2 ≤ P.length) (v : V) :
    total G.verts (fun x => pathFlow P x v) =
      if v ∈ P ∧ v ≠ P[0]'(by omega) then 1 else 0 := by
  classical
  by_cases hv : v ∈ P ∧ v ≠ P[0]'(by omega)
  · rw [ite_true_eq hv]
    rcases List.getElem_of_mem hv.1 with ⟨j, hj, rfl⟩
    have hjpos : 1 ≤ j := by cases j with | zero => exact absurd rfl hv.2 | succ _ => omega
    have hcongr : total G.verts (fun x => pathFlow P x (P[j]'hj)) =
        total G.verts (fun x => if x = P[j - 1]'(by omega) then 1 else 0) := by
      apply total_congr; intro x _; unfold pathFlow
      by_cases hx : x = P[j - 1]'(by omega)
      · subst hx; rw [ite_true_eq rfl]
        exact ite_true_eq ⟨j - 1, by omega, rfl, by congr 1; omega⟩
      · rw [ite_false_eq hx]
        apply ite_false_eq; rintro ⟨i, hi, hix, hij⟩
        have heq : i + 1 = j := nodup_getElem_inj hnd hi hj hij
        have heq' : i = j - 1 := by omega
        subst heq'; exact absurd hix.symm hx
    rw [hcongr, total_ite_eq G.nodup (G.complete _)]
  · rw [ite_false_eq hv]
    apply total_zero_of_all_zero; intro x _; unfold pathFlow
    apply ite_false_eq; rintro ⟨i, hi, rfl, rfl⟩
    apply hv; refine ⟨List.getElem_mem _, fun heq => ?_⟩
    have := nodup_getElem_inj hnd hi (by omega) heq; omega

/-- Split-vertex residual graph step relative to a simple path `P` from `u₁` to `a` avoiding `S`. -/
private def SplitResStep {V : Type} [DecidableEq V] (G : Graph V) (S P : List V)
    (a u₁ u₂ : V) (s t : V × Bool) : Prop :=
  (s.2 = false ∧ t.2 = true ∧ G.adj s.1 t.1 ∧ s.1 ∉ S ∧ t.1 ∉ S ∧
    t.1 ≠ u₁ ∧ t.1 ≠ u₂ ∧ pathFlow P s.1 t.1 = 0) ∨
  (s.2 = true ∧ t.2 = false ∧ pathFlow P t.1 s.1 = 1) ∨
  (s.2 = true ∧ t.2 = false ∧ s.1 = t.1 ∧ s.1 ∉ S ∧ s.1 ≠ u₁ ∧ s.1 ≠ u₂ ∧ s.1 ≠ a ∧
    ¬ (s.1 ∈ P ∧ s.1 ≠ u₁ ∧ s.1 ≠ a)) ∨
  (s.2 = false ∧ t.2 = true ∧ s.1 = t.1 ∧ (s.1 ∈ P ∧ s.1 ≠ u₁ ∧ s.1 ≠ a))

/-- Part 1 of 2-flow augmentation: 2-connectivity forces `(a, true)` reachable from `(u₂, false)`. -/
private theorem splitRes_reach_target {V : Type} [DecidableEq V] (G : Graph V) (S P : List V)
    (a u₁ u₂ : V) (hu1a : u₁ ≠ a) (hu2a : u₂ ≠ a)
    (hPnd : P.Nodup) (hP3 : 3 ≤ P.length)
    (hP0 : P[0]'(by omega) = u₁) (hPlast : P[P.length - 1]'(by omega) = a)
    (hu2_not_P : u₁ ≠ u₂ → u₂ ∉ P)
    (h2c : ∀ z : V, z ≠ u₂ → z ≠ a → WalkAvoid G (z :: S) u₂ a) :
    GenReach (SplitResStep G S P a u₁ u₂) (u₂, false) (a, true) := by
  classical
  let R := SplitResStep G S P a u₁ u₂
  let m := P.length - 1
  have hm_eq : m = P.length - 1 := rfl
  have hm2 : 2 ≤ m := by omega
  have hPint_ne_u2 : ∀ w, (w ∈ P ∧ w ≠ u₁ ∧ w ≠ a) → w ≠ u₂ := fun w hw heq => by
    subst heq
    by_cases h12 : u₁ = w; exact hw.2.1 h12.symm; exact hu2_not_P h12 hw.1
  have hmk_pint : ∀ (t : Nat) (_ht1 : 1 ≤ t) (htm : t < m), P[t]'(by omega) ∈ P ∧ P[t]'(by omega) ≠ u₁ ∧ P[t]'(by omega) ≠ a := by
    intro t ht1 htm
    refine ⟨List.getElem_mem _, ?_, ?_⟩
    · intro h; rw [← hP0] at h; have := nodup_getElem_inj hPnd (by omega) (by omega) h; omega
    · intro h; rw [← hPlast] at h; have := nodup_getElem_inj hPnd (by omega) (by omega) h; omega
  apply Classical.byContradiction; intro hnot
  have hpm1_pint := hmk_pint (m - 1) (by omega) (by omega)
  have hpm1_not : ¬ GenReach R (u₂, false) (P[m - 1]'(by omega), false) := by
    intro hr
    have hne_start : (P[m - 1]'(by omega), false) ≠ (u₂, false) := fun heq =>
      hPint_ne_u2 _ hpm1_pint (congrArg Prod.fst heq)
    cases hr with
    | refl => exact hne_start rfl
    | @tail prev _ hr_prev hstep =>
      rcases hstep with h1 | h2 | h3 | h4
      · exact Bool.noConfusion h1.2.1
      · have hf1 := h2.2.2; unfold pathFlow at hf1
        split at hf1
        · next hex =>
          rcases hex with ⟨i, hi, hi1, hi2⟩
          have hieq : i = m - 1 := nodup_getElem_inj hPnd (by omega) (by omega) hi1
          have hi1eq : i + 1 = P.length - 1 := by omega
          have hpa : prev.1 = a := by rw [← hi2, ← hPlast]; congr 1
          have hprev_eq : prev = (a, true) := Prod.ext hpa h2.1
          rw [hprev_eq] at hr_prev; exact hnot hr_prev
        · omega
      · have h3eq := h3.2.2.1; dsimp only at h3eq; rw [← h3eq] at hpm1_pint; exact h3.2.2.2.2.2.2.2 hpm1_pint
      · exact Bool.noConfusion h4.2.1
  have hbwd : ∀ (t : Nat) (_ht1 : 1 ≤ t) (htm : t < m),
      GenReach R (u₂, false) (P[t]'(by omega), false) →
      GenReach R (u₂, false) (P[t - 1]'(by omega), false) := by
    intro t ht1 htm hrt
    have hs1 : R (P[t]'(by omega), false) (P[t]'(by omega), true) :=
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hmk_pint t ht1 htm⟩))
    have hf1 : pathFlow P (P[t - 1]'(by omega)) (P[t]'(by omega)) = 1 := by
      unfold pathFlow; exact ite_true_eq ⟨t - 1, by omega, rfl, by congr 1; omega⟩
    exact .tail (.tail hrt hs1) (Or.inr (Or.inl ⟨rfl, rfl, hf1⟩))
  by_cases hex_i : ∃ i : Nat, ∃ hi : i < m, GenReach R (u₂, false) (P[i]'(by omega), false)
  · have hex_d : ∃ d : Nat, d < m ∧ GenReach R (u₂, false) (P[m - 1 - d]'(by omega), false) := by
      rcases hex_i with ⟨i, hi, hri⟩
      refine ⟨m - 1 - i, by omega, ?_⟩
      have hidx : P[m - 1 - (m - 1 - i)]'(by omega) = P[i]'(by omega) := by congr 1; omega
      rw [hidx]; exact hri
    rcases nat_least (fun d => d < m ∧ GenReach R (u₂, false) (P[m - 1 - d]'(by omega), false)) hex_d
      with ⟨d, ⟨hdm, hrd⟩, hdmin⟩
    let j := m - 1 - d
    have hj_eq : j = m - 1 - d := rfl
    have hjm : j < m := by omega
    have hrj : GenReach R (u₂, false) (P[j]'(by omega), false) := hrd
    have hjmax : ∀ (k : Nat) (hk : k < m), j < k → ¬ GenReach R (u₂, false) (P[k]'(by omega), false) := by
      intro k hk hjk hrk
      have hidx : P[m - 1 - (m - 1 - k)]'(by omega) = P[k]'(by omega) := by congr 1; omega
      exact hdmin (m - 1 - k) (by omega) ⟨by omega, by rw [hidx]; exact hrk⟩
    have hjm1 : j + 1 < m := by
      by_cases hlt : j + 1 < m; exact hlt
      have hidx : P[j]'(by omega) = P[m - 1]'(by omega) := by congr 1; omega
      rw [hidx] at hrj; exact absurd hrj hpm1_not
    have hdown : ∀ (t : Nat) (ht : t ≤ j), GenReach R (u₂, false) (P[t]'(by omega), false) := by
      have haux : ∀ (r : Nat) (hr : r ≤ j), GenReach R (u₂, false) (P[j - r]'(by omega), false) := by
        intro r; induction r with
        | zero =>
          intro _
          have hidx : P[j - 0]'(by omega) = P[j]'(by omega) := by congr 1
          rw [hidx]; exact hrj
        | succ r' ihr =>
          intro hrle
          have hstep := hbwd (j - r') (by omega) (by omega) (ihr (by omega))
          have hidx : P[j - r' - 1]'(by omega) = P[j - (r' + 1)]'(by omega) := by congr 1
          rw [hidx] at hstep; exact hstep
      intro t ht
      have hidx : P[j - (j - t)]'(by omega) = P[t]'(by omega) := by congr 1; omega
      have h := haux (j - t) (by omega); rw [hidx] at h; exact h
    let z := P[j + 1]'(by omega)
    have hzpint := hmk_pint (j + 1) (by omega) hjm1
    have hwalk := h2c z (hPint_ne_u2 z hzpint) hzpint.2.2
    have hwalk_reach : ∀ {x w : V}, WalkAvoid G (z :: S) x w → w = a →
        x ≠ a → GenReach R (u₂, false) (x, false) → GenReach R (u₂, false) (a, true) := by
      intro x w hw'; induction hw' with
      | refl _ => intro hwa hne; exact absurd hwa hne
      | @step x y w hxZS hxy hya ih =>
        intro hwa _ hrx; subst w
        have hxS : x ∉ S := fun h => hxZS (List.Mem.tail z h)
        have hyZS : y ∉ z :: S := by cases hya with | refl h => exact h | step h _ _ => exact h
        have hyz : y ≠ z := fun h => hyZS (h ▸ List.Mem.head S)
        have hyS : y ∉ S := fun h => hyZS (List.Mem.tail z h)
        by_cases hyu2 : y = u₂
        · subst hyu2; exact ih rfl hu2a (GenReach.refl _)
        · by_cases hyu1 : y = u₁
          · subst hyu1; exact ih rfl hu1a (by rw [← hP0]; exact hdown 0 (Nat.zero_le j))
          · by_cases hfxy : pathFlow P x y = 1
            · unfold pathFlow at hfxy; split at hfxy
              · next hex =>
                rcases hex with ⟨t, ht, htx, hty⟩
                have htlej : t ≤ j := by
                  by_cases hle : t ≤ j; exact hle
                  exact absurd (by rw [htx]; exact hrx) (hjmax t (by omega) (by omega))
                have ht1lej : t + 1 ≤ j := by
                  by_cases heq : t = j
                  · subst heq; exact absurd hty.symm hyz
                  · omega
                have hya_ne : y ≠ a := fun h => by
                  rw [← hty, ← hPlast] at h; have := nodup_getElem_inj hPnd ht (by omega) h; omega
                exact ih rfl hya_ne (by rw [← hty]; exact hdown (t + 1) ht1lej)
              · omega
            · have hf0 : pathFlow P x y = 0 := by
                unfold pathFlow at hfxy ⊢; split
                · next h => rw [ite_true_eq h] at hfxy; exact absurd rfl hfxy
                · rfl
              have hryt : GenReach R (u₂, false) (y, true) :=
                GenReach.tail hrx (Or.inl ⟨rfl, rfl, hxy, hxS, hyS, hyu1, hyu2, hf0⟩)
              by_cases hya_eq : y = a
              · subst hya_eq; exact hryt
              · by_cases hypint : y ∈ P ∧ y ≠ u₁ ∧ y ≠ a
                · rcases List.getElem_of_mem hypint.1 with ⟨t, ht, rfl⟩
                  have htpos : 1 ≤ t := by cases t with | zero => exact absurd hP0 hypint.2.1 | succ _ => omega
                  have htm : t < m := by
                    by_cases hlt : t < m; exact hlt
                    have hidx : P[t]'ht = P[P.length - 1]'(by omega) := by congr 1; omega
                    rw [hidx] at hypint; exact absurd hPlast hypint.2.2
                  by_cases htlej : t ≤ j
                  · exact ih rfl hya_eq (hdown t htlej)
                  · have hgt : j + 1 < t := by
                      by_cases heq : t = j + 1
                      · subst heq; exact absurd rfl hyz
                      · omega
                    have hf1 : pathFlow P (P[t - 1]'(by omega)) (P[t]'ht) = 1 := by
                      unfold pathFlow; exact ite_true_eq ⟨t - 1, by omega, rfl, by congr 1; omega⟩
                    exact absurd (GenReach.tail hryt (Or.inr (Or.inl ⟨rfl, rfl, hf1⟩))) (hjmax (t - 1) (by omega) (by omega))
                · exact ih rfl hya_eq (GenReach.tail hryt (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hyS, hyu1, hyu2, hya_eq, hypint⟩))))
    exact hnot (hwalk_reach hwalk rfl hu2a (GenReach.refl _))
  · have hu1ne2 : u₁ ≠ u₂ := fun heq => hex_i ⟨0, by omega, by rw [hP0, heq]; exact GenReach.refl _⟩
    have hwalk := h2c u₁ hu1ne2 hu1a
    have hwalk_reach : ∀ {x w : V}, WalkAvoid G (u₁ :: S) x w → w = a →
        x ≠ a → GenReach R (u₂, false) (x, false) → GenReach R (u₂, false) (a, true) := by
      intro x w hw'; induction hw' with
      | refl _ => intro hwa hne; exact absurd hwa hne
      | @step x y w hxUS hxy hya ih =>
        intro hwa _ hrx; subst w
        have hxS : x ∉ S := fun h => hxUS (List.Mem.tail u₁ h)
        have hyUS : y ∉ u₁ :: S := by cases hya with | refl h => exact h | step h _ _ => exact h
        have hyu1 : y ≠ u₁ := fun h => hyUS (h ▸ List.Mem.head S)
        have hyS : y ∉ S := fun h => hyUS (List.Mem.tail u₁ h)
        by_cases hyu2 : y = u₂
        · subst hyu2; exact ih rfl hu2a (GenReach.refl _)
        · have hf0 : pathFlow P x y = 0 := by
            unfold pathFlow; apply ite_false_eq
            rintro ⟨t, ht, htx, _⟩; exact hex_i ⟨t, by omega, by rw [htx]; exact hrx⟩
          have hryt : GenReach R (u₂, false) (y, true) :=
            GenReach.tail hrx (Or.inl ⟨rfl, rfl, hxy, hxS, hyS, hyu1, hyu2, hf0⟩)
          by_cases hya_eq : y = a
          · subst hya_eq; exact hryt
          · by_cases hypint : y ∈ P ∧ y ≠ u₁ ∧ y ≠ a
            · rcases List.getElem_of_mem hypint.1 with ⟨t, ht, rfl⟩
              have htpos : 1 ≤ t := by cases t with | zero => exact absurd hP0 hypint.2.1 | succ _ => omega
              have htm : t < m := by
                by_cases hlt : t < m; exact hlt
                have hidx : P[t]'ht = P[P.length - 1]'(by omega) := by congr 1; omega
                rw [hidx] at hypint; exact absurd hPlast hypint.2.2
              have hf1 : pathFlow P (P[t - 1]'(by omega)) (P[t]'ht) = 1 := by
                unfold pathFlow; exact ite_true_eq ⟨t - 1, by omega, rfl, by congr 1; omega⟩
              exact absurd ⟨t - 1, by omega, GenReach.tail hryt (Or.inr (Or.inl ⟨rfl, rfl, hf1⟩))⟩ hex_i
            · exact ih rfl hya_eq (GenReach.tail hryt (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hyS, hyu1, hyu2, hya_eq, hypint⟩))))
    exact hnot (hwalk_reach hwalk rfl hu2a (GenReach.refl _))

/-- Helper: directed step indicator on a Nodup state list `Q`. -/
private noncomputable def stateStep {α : Type} [DecidableEq α] (Q : List α) (s t : α) : Nat :=
  open Classical in
  if ∃ i : Nat, ∃ hi : i + 1 < Q.length, Q[i]'(by omega) = s ∧ Q[i + 1]'hi = t then 1 else 0

private theorem stateStep_le1 {α : Type} [DecidableEq α] (Q : List α) (s t : α) :
    stateStep Q s t ≤ 1 := by
  classical unfold stateStep; split <;> omega

/-- Part 2 of 2-flow augmentation: given a simple residual path `Q`, produce `FlowCovers G B (single a 2)`. -/
private theorem splitRes_augment_flow {V : Type} [DecidableEq V] (G : Graph V) (S P : List V)
    (a u₁ u₂ : V) (hu2S : u₂ ∉ S) (hu1a : u₁ ≠ a) (hu2a : u₂ ≠ a)
    (hPnd : P.Nodup) (hP2 : 2 ≤ P.length)
    (hP0 : P[0]'(by omega) = u₁) (hPlast : P[P.length - 1]'(by omega) = a)
    (hPS : ∀ x ∈ P, x ∉ S) (hu2_not_P : u₁ ≠ u₂ → u₂ ∉ P)
    (hPadj : ∀ i : Nat, (hi : i + 1 < P.length) → G.adj (P[i]'(by omega)) (P[i + 1]'hi))
    (Q : List (V × Bool)) (hQnd : Q.Nodup) (hQ1 : 1 ≤ Q.length)
    (hQ0 : Q[0]'(by omega) = (u₂, false)) (hQlast : Q[Q.length - 1]'(by omega) = (a, true))
    (hQadj : ∀ i : Nat, (hi : i + 1 < Q.length) →
      SplitResStep G S P a u₁ u₂ (Q[i]'(by omega)) (Q[i + 1]'hi))
    (B : Board V) (hB_ge1 : ∀ v, v ∉ S → v ≠ a → 1 ≤ B v)
    (hBu1 : 2 ≤ B u₁) (hBu2 : 2 ≤ B u₂) (hBeq : u₁ = u₂ → 4 ≤ B u₁) :
    FlowCovers G B (single a 2) := by
  classical
  let f2 : V → V → Nat := fun x w =>
    if x = w then 0 else pathFlow P x w + stateStep Q (x, false) (w, true) - stateStep Q (w, true) (x, false)
  have hqR : ∀ s t, stateStep Q s t = 1 → SplitResStep G S P a u₁ u₂ s t := fun s t h => by
    unfold stateStep at h; split at h
    · next hex => rcases hex with ⟨i, hi, rfl, rfl⟩; exact hQadj i hi
    · omega
  have hf2_adj : ∀ x w, 0 < f2 x w → G.adj x w := by
    intro x w hpos; dsimp only [f2] at hpos
    by_cases hxw : x = w
    · simp [hxw] at hpos
    · simp only [hxw, ↓reduceIte] at hpos
      by_cases hq : stateStep Q (x, false) (w, true) = 1
      · rcases hqR _ _ hq with h1 | h2 | h3 | h4
        · exact h1.2.2.1
        · cases h2.1
        · cases h3.1
        · exact absurd h4.2.2.1 hxw
      · have hq0 : stateStep Q (x, false) (w, true) = 0 := by have := stateStep_le1 Q (x, false) (w, true); omega
        rw [hq0] at hpos; exact pathFlow_adj P hPadj (by omega)
  have hQ_out_f : ∀ v : V,
      total G.verts (fun w => stateStep Q (v, false) (w, true)) = if (v, false) ∈ Q then 1 else 0 := by
    intro v; by_cases hs : (v, false) ∈ Q
    · simp only [hs, ↓reduceIte]
      rcases List.getElem_of_mem hs with ⟨i, hi, hi_eq⟩
      have hi1 : i + 1 < Q.length := by
        by_cases hlt : i + 1 < Q.length; exact hlt
        have heq : i = Q.length - 1 := by omega
        have h1 : Q[i]'hi = (a, true) := by simpa [heq] using hQlast
        rw [hi_eq] at h1; cases h1
      let nxt := Q[i + 1]'hi1
      have hnxt_t : nxt.2 = true := by
        have hst := hQadj i hi1; rw [hi_eq] at hst
        rcases hst with h1 | h2 | h3 | h4; exact h1.2.1; cases h2.1; cases h3.1; exact h4.2.1
      have hc : total G.verts (fun w => stateStep Q (v, false) (w, true)) =
          total G.verts (fun w => if w = nxt.1 then 1 else 0) := by
        apply total_congr; intro w _; unfold stateStep
        by_cases hw : w = nxt.1
        · subst hw; rw [ite_true_eq rfl]
          have heq : (nxt.1, true) = nxt := Prod.ext rfl hnxt_t.symm
          exact ite_true_eq ⟨i, hi1, hi_eq, heq.symm⟩
        · rw [ite_false_eq hw]; apply ite_false_eq; rintro ⟨j, hj, hji, hjw⟩
          have heqij : j = i := nodup_getElem_inj hQnd (by omega) hi (hji.trans hi_eq.symm)
          subst heqij; exact hw (congrArg Prod.fst hjw).symm
      rw [hc, total_ite_eq G.nodup (G.complete nxt.1) 1]
    · rw [ite_false_eq hs]; apply total_zero_of_all_zero; intro w _; unfold stateStep
      apply ite_false_eq; rintro ⟨i, hi, h1, _⟩; exact hs (h1 ▸ List.getElem_mem _)
  have hQ_in_f : ∀ v : V,
      total G.verts (fun x => stateStep Q (x, true) (v, false)) = if (v, false) ∈ Q ∧ v ≠ u₂ then 1 else 0 := by
    intro v; by_cases hs : (v, false) ∈ Q ∧ v ≠ u₂
    · rw [ite_true_eq hs]
      rcases List.getElem_of_mem hs.1 with ⟨j, hj, hj_eq⟩
      have hjpos : 1 ≤ j := by
        cases j with
        | zero => rw [hQ0] at hj_eq; exact absurd (congrArg Prod.fst hj_eq).symm hs.2
        | succ _ => omega
      let prv := Q[j - 1]'(by omega)
      have hprv_t : prv.2 = true := by
        have hst := hQadj (j - 1) (by omega)
        have h1 : Q[j - 1 + 1]'(by omega) = (v, false) := by simpa [show j - 1 + 1 = j by omega] using hj_eq
        rw [h1] at hst
        rcases hst with h1' | h2 | h3 | h4; cases h1'.2.1; exact h2.1; exact h3.1; cases h4.2.1
      have hc : total G.verts (fun x => stateStep Q (x, true) (v, false)) =
          total G.verts (fun x => if x = prv.1 then 1 else 0) := by
        apply total_congr; intro x _; unfold stateStep
        by_cases hx : x = prv.1
        · subst hx; rw [ite_true_eq rfl]
          have heq : (prv.1, true) = prv := Prod.ext rfl hprv_t.symm
          exact ite_true_eq ⟨j - 1, by omega, heq.symm, by simpa [show j - 1 + 1 = j by omega] using hj_eq⟩
        · rw [ite_false_eq hx]; apply ite_false_eq; rintro ⟨i, hi, his, hij⟩
          have heqij : i + 1 = j := nodup_getElem_inj hQnd hi hj (hij.trans hj_eq.symm)
          have heq' : i = j - 1 := by omega
          subst heq'; exact hx (congrArg Prod.fst his).symm
      rw [hc, total_ite_eq G.nodup (G.complete prv.1) 1]
    · rw [ite_false_eq hs]; apply total_zero_of_all_zero; intro x _; unfold stateStep
      apply ite_false_eq; rintro ⟨i, hi, _, h2⟩
      apply hs; refine ⟨h2 ▸ List.getElem_mem _, fun heq => ?_⟩
      subst heq; have := nodup_getElem_inj hQnd hi (by omega) (h2.trans hQ0.symm); omega
  have hQ_out_t : ∀ v : V,
      total G.verts (fun w => stateStep Q (v, true) (w, false)) = if (v, true) ∈ Q ∧ v ≠ a then 1 else 0 := by
    intro v; by_cases hs : (v, true) ∈ Q ∧ v ≠ a
    · rw [ite_true_eq hs]
      rcases List.getElem_of_mem hs.1 with ⟨i, hi, hi_eq⟩
      have hi1 : i + 1 < Q.length := by
        by_cases hlt : i + 1 < Q.length; exact hlt
        have heq : i = Q.length - 1 := by omega
        have h1 : Q[i]'hi = (a, true) := by simpa [heq] using hQlast
        rw [hi_eq] at h1; exact absurd (congrArg Prod.fst h1) hs.2
      let nxt := Q[i + 1]'hi1
      have hnxt_f : nxt.2 = false := by
        have hst := hQadj i hi1; rw [hi_eq] at hst
        rcases hst with h1 | h2 | h3 | h4; cases h1.1; exact h2.2.1; exact h3.2.1; cases h4.1
      have hc : total G.verts (fun w => stateStep Q (v, true) (w, false)) =
          total G.verts (fun w => if w = nxt.1 then 1 else 0) := by
        apply total_congr; intro w _; unfold stateStep
        by_cases hw : w = nxt.1
        · subst hw; rw [ite_true_eq rfl]
          have heq : (nxt.1, false) = nxt := Prod.ext rfl hnxt_f.symm
          exact ite_true_eq ⟨i, hi1, hi_eq, heq.symm⟩
        · rw [ite_false_eq hw]; apply ite_false_eq; rintro ⟨j, hj, hji, hjw⟩
          have heqij : j = i := nodup_getElem_inj hQnd (by omega) hi (hji.trans hi_eq.symm)
          subst heqij; exact hw (congrArg Prod.fst hjw).symm
      rw [hc, total_ite_eq G.nodup (G.complete nxt.1) 1]
    · rw [ite_false_eq hs]; apply total_zero_of_all_zero; intro w _; unfold stateStep
      apply ite_false_eq; rintro ⟨i, hi, h1, _⟩
      apply hs; refine ⟨h1 ▸ List.getElem_mem _, fun heq => ?_⟩
      subst heq; have := nodup_getElem_inj hQnd (by omega) (by omega) (h1.trans hQlast.symm); omega
  have hQ_in_t : ∀ v : V,
      total G.verts (fun x => stateStep Q (x, false) (v, true)) = if (v, true) ∈ Q then 1 else 0 := by
    intro v; by_cases hs : (v, true) ∈ Q
    · rw [ite_true_eq hs]
      rcases List.getElem_of_mem hs with ⟨j, hj, hj_eq⟩
      have hjpos : 1 ≤ j := by cases j with | zero => rw [hQ0] at hj_eq; cases hj_eq | succ _ => omega
      let prv := Q[j - 1]'(by omega)
      have hprv_f : prv.2 = false := by
        have hst := hQadj (j - 1) (by omega)
        have h1 : Q[j - 1 + 1]'(by omega) = (v, true) := by simpa [show j - 1 + 1 = j by omega] using hj_eq
        rw [h1] at hst
        rcases hst with h1' | h2 | h3 | h4; exact h1'.1; cases h2.2.1; cases h3.2.1; exact h4.1
      have hc : total G.verts (fun x => stateStep Q (x, false) (v, true)) =
          total G.verts (fun x => if x = prv.1 then 1 else 0) := by
        apply total_congr; intro x _; unfold stateStep
        by_cases hx : x = prv.1
        · subst hx; rw [ite_true_eq rfl]
          have heq : (prv.1, false) = prv := Prod.ext rfl hprv_f.symm
          exact ite_true_eq ⟨j - 1, by omega, heq.symm, by simpa [show j - 1 + 1 = j by omega] using hj_eq⟩
        · rw [ite_false_eq hx]; apply ite_false_eq; rintro ⟨i, hi, his, hij⟩
          have heqij : i + 1 = j := nodup_getElem_inj hQnd hi hj (hij.trans hj_eq.symm)
          have heq' : i = j - 1 := by omega
          subst heq'; exact hx (congrArg Prod.fst his).symm
      rw [hc, total_ite_eq G.nodup (G.complete prv.1) 1]
    · rw [ite_false_eq hs]; apply total_zero_of_all_zero; intro x _; unfold stateStep
      apply ite_false_eq; rintro ⟨i, hi, _, h2⟩; exact hs (h2 ▸ List.getElem_mem _)
  have hf2_out : ∀ v : V,
      total G.verts (fun w => f2 v w) + stateStep Q (v, false) (v, true) =
      total G.verts (fun w => pathFlow P v w) + stateStep Q (v, true) (v, false) + (if v = u₂ then 1 else 0) := by
    intro v
    have hpt : ∀ w, f2 v w + (if w = v then 0 else stateStep Q (w, true) (v, false)) =
        pathFlow P v w + (if w = v then 0 else stateStep Q (v, false) (w, true)) := fun w => by
      dsimp only [f2]
      by_cases hvw : v = w
      · subst hvw
        have hf10 : pathFlow P v v = 0 := by
          by_cases h : 0 < pathFlow P v v; exact absurd (pathFlow_adj P hPadj h) (G.irrefl v); omega
        simp [hf10]
      · have hwv : w ≠ v := Ne.symm hvw; simp only [hvw, hwv, ↓reduceIte]
        by_cases hqb : stateStep Q (w, true) (v, false) = 1
        · rcases hqR _ _ hqb with h1 | h2 | h3 | h4
          · cases h1.1
          · have hpf := h2.2.2; dsimp only at hpf; omega
          · exact absurd h3.2.2.1 hwv
          · cases h4.1
        · have hqb0 : stateStep Q (w, true) (v, false) = 0 := by have := stateStep_le1 Q (w, true) (v, false); omega
          omega
    have hsum1 : total G.verts (fun w => f2 v w) +
        total G.verts (fun w => if w = v then 0 else stateStep Q (w, true) (v, false)) =
        total G.verts (fun w => pathFlow P v w) +
        total G.verts (fun w => if w = v then 0 else stateStep Q (v, false) (w, true)) := by
      rw [← total_add, ← total_add]; exact total_congr (fun w _ => hpt w)
    have hs1 : total G.verts (fun w => if w = v then 0 else stateStep Q (v, false) (w, true)) +
        stateStep Q (v, false) (v, true) = total G.verts (fun w => stateStep Q (v, false) (w, true)) := by
      have hc : total G.verts (fun w => (if w = v then 0 else stateStep Q (v, false) (w, true)) +
          (if w = v then stateStep Q (v, false) (v, true) else 0)) =
          total G.verts (fun w => stateStep Q (v, false) (w, true)) :=
        total_congr (fun w _ => by by_cases h : w = v <;> simp [h])
      rw [total_add, total_ite_eq G.nodup (G.complete v)] at hc; exact hc
    have hs2 : total G.verts (fun w => if w = v then 0 else stateStep Q (w, true) (v, false)) +
        stateStep Q (v, true) (v, false) = total G.verts (fun w => stateStep Q (w, true) (v, false)) := by
      have hc : total G.verts (fun w => (if w = v then 0 else stateStep Q (w, true) (v, false)) +
          (if w = v then stateStep Q (v, true) (v, false) else 0)) =
          total G.verts (fun w => stateStep Q (w, true) (v, false)) :=
        total_congr (fun w _ => by by_cases h : w = v <;> simp [h])
      rw [total_add, total_ite_eq G.nodup (G.complete v)] at hc; exact hc
    have hoQ := hQ_out_f v; have hiQ := hQ_in_f v
    have hu2Q : (u₂, false) ∈ Q := by rw [← hQ0]; exact List.getElem_mem _
    by_cases hvu2 : v = u₂
    · subst hvu2; simp only [hu2Q, ↓reduceIte, ne_eq, not_true_eq_false, and_false] at hoQ hiQ ⊢; omega
    · by_cases hvf : (v, false) ∈ Q
      · simp only [hvu2, hvf, ↓reduceIte, ne_eq, not_false_eq_true, and_self] at hoQ hiQ ⊢; omega
      · simp only [hvu2, hvf, ↓reduceIte, false_and] at hoQ hiQ ⊢; omega
  have hf2_in : ∀ v : V,
      total G.verts (fun x => f2 x v) + stateStep Q (v, false) (v, true) =
      total G.verts (fun x => pathFlow P x v) + stateStep Q (v, true) (v, false) + (if v = a then 1 else 0) := by
    intro v
    have hpt : ∀ x, f2 x v + (if x = v then 0 else stateStep Q (v, true) (x, false)) =
        pathFlow P x v + (if x = v then 0 else stateStep Q (x, false) (v, true)) := fun x => by
      dsimp only [f2]
      by_cases hxv : x = v
      · subst hxv
        have hf10 : pathFlow P x x = 0 := by
          by_cases h : 0 < pathFlow P x x; exact absurd (pathFlow_adj P hPadj h) (G.irrefl x); omega
        simp [hf10]
      · simp only [hxv, ↓reduceIte]
        by_cases hqb : stateStep Q (v, true) (x, false) = 1
        · rcases hqR _ _ hqb with h1 | h2 | h3 | h4
          · cases h1.1
          · have hpf := h2.2.2; dsimp only at hpf; omega
          · exact absurd h3.2.2.1 (Ne.symm hxv)
          · cases h4.1
        · have hqb0 : stateStep Q (v, true) (x, false) = 0 := by have := stateStep_le1 Q (v, true) (x, false); omega
          omega
    have hsum1 : total G.verts (fun x => f2 x v) +
        total G.verts (fun x => if x = v then 0 else stateStep Q (v, true) (x, false)) =
        total G.verts (fun x => pathFlow P x v) +
        total G.verts (fun x => if x = v then 0 else stateStep Q (x, false) (v, true)) := by
      rw [← total_add, ← total_add]; exact total_congr (fun x _ => hpt x)
    have hs1 : total G.verts (fun x => if x = v then 0 else stateStep Q (v, true) (x, false)) +
        stateStep Q (v, true) (v, false) = total G.verts (fun x => stateStep Q (v, true) (x, false)) := by
      have hc : total G.verts (fun x => (if x = v then 0 else stateStep Q (v, true) (x, false)) +
          (if x = v then stateStep Q (v, true) (v, false) else 0)) =
          total G.verts (fun x => stateStep Q (v, true) (x, false)) :=
        total_congr (fun x _ => by by_cases h : x = v <;> simp [h])
      rw [total_add, total_ite_eq G.nodup (G.complete v)] at hc; exact hc
    have hs2 : total G.verts (fun x => if x = v then 0 else stateStep Q (x, false) (v, true)) +
        stateStep Q (v, false) (v, true) = total G.verts (fun x => stateStep Q (x, false) (v, true)) := by
      have hc : total G.verts (fun x => (if x = v then 0 else stateStep Q (x, false) (v, true)) +
          (if x = v then stateStep Q (v, false) (v, true) else 0)) =
          total G.verts (fun x => stateStep Q (x, false) (v, true)) :=
        total_congr (fun x _ => by by_cases h : x = v <;> simp [h])
      rw [total_add, total_ite_eq G.nodup (G.complete v)] at hc; exact hc
    have hoQ := hQ_out_t v; have hiQ := hQ_in_t v
    have haQ : (a, true) ∈ Q := by rw [← hQlast]; exact List.getElem_mem _
    by_cases hva : v = a
    · subst hva; simp only [haQ, ↓reduceIte, ne_eq, not_true_eq_false, and_false] at hoQ hiQ ⊢; omega
    · by_cases hvt : (v, true) ∈ Q
      · simp only [hva, hvt, ↓reduceIte, ne_eq, not_false_eq_true, and_self] at hoQ hiQ ⊢; omega
      · simp only [hva, hvt, ↓reduceIte, false_and] at hoQ hiQ ⊢; omega
  have hfwd_only : ∀ v, stateStep Q (v, true) (v, false) = 1 →
      v ∉ S ∧ v ≠ u₁ ∧ v ≠ u₂ ∧ v ≠ a ∧ ¬ (v ∈ P ∧ v ≠ u₁ ∧ v ≠ a) := fun v h => by
    rcases hqR _ _ h with h1 | h2 | h3 | h4
    · cases h1.1
    · have hpf := h2.2.2; dsimp only at hpf; exact absurd (pathFlow_adj P hPadj (by omega)) (G.irrefl v)
    · exact ⟨h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩
    · cases h4.1
  have hbwd_only : ∀ v, stateStep Q (v, false) (v, true) = 1 → (v ∈ P ∧ v ≠ u₁ ∧ v ≠ a) := fun v h => by
    rcases hqR _ _ h with h1 | h2 | h3 | h4
    · exact absurd h1.2.2.1 (G.irrefl v)
    · cases h2.1
    · cases h3.1
    · exact h4.2.2.2
  have hPint_ne_u2 : ∀ w, (w ∈ P ∧ w ≠ u₁ ∧ w ≠ a) → w ≠ u₂ := fun w hw heq => by
    subst heq; by_cases h12 : u₁ = w; exact hw.2.1 h12.symm; exact hu2_not_P h12 hw.1
  refine ⟨f2, hf2_adj, fun v => ?_⟩
  have ho := hf2_out v; have hi := hf2_in v
  rw [pathFlow_out G P hPnd hP2 v, hPlast] at ho
  rw [pathFlow_in G P hPnd hP2 v, hP0] at hi
  have hle_fwd := stateStep_le1 Q (v, true) (v, false)
  have hle_bwd := stateStep_le1 Q (v, false) (v, true)
  have hu1P : u₁ ∈ P := by rw [← hP0]; exact List.getElem_mem _
  have haP : a ∈ P := by rw [← hPlast]; exact List.getElem_mem _
  unfold single
  by_cases hva : v = a
  · subst hva
    have hf0 : stateStep Q (v, true) (v, false) = 0 := by
      by_cases h : stateStep Q (v, true) (v, false) = 1; exact absurd rfl (hfwd_only v h).2.2.2.1; omega
    have hb0 : stateStep Q (v, false) (v, true) = 0 := by
      by_cases h : stateStep Q (v, false) (v, true) = 1; exact absurd rfl (hbwd_only v h).2.2; omega
    simp only [↓reduceIte, hf0, hb0, haP, Ne.symm hu1a, Ne.symm hu2a, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true] at ho hi ⊢
    omega
  · simp only [hva, ↓reduceIte, Nat.zero_add] at hi ⊢
    by_cases hvS : v ∈ S
    · have hvnP : v ∉ P := fun h => hPS v h hvS
      have hvu2 : v ≠ u₂ := fun h => hu2S (h ▸ hvS)
      have hf0 : stateStep Q (v, true) (v, false) = 0 := by
        by_cases h : stateStep Q (v, true) (v, false) = 1; exact absurd hvS (hfwd_only v h).1; omega
      have hb0 : stateStep Q (v, false) (v, true) = 0 := by
        by_cases h : stateStep Q (v, false) (v, true) = 1; exact absurd (hbwd_only v h).1 hvnP; omega
      simp only [hvnP, false_and, ↓reduceIte, hf0, hb0, hvu2] at ho hi; omega
    · by_cases hvu1 : v = u₁
      · subst hvu1
        have hf0 : stateStep Q (v, true) (v, false) = 0 := by
          by_cases h : stateStep Q (v, true) (v, false) = 1; exact absurd rfl (hfwd_only v h).2.1; omega
        have hb0 : stateStep Q (v, false) (v, true) = 0 := by
          by_cases h : stateStep Q (v, false) (v, true) = 1; exact absurd rfl (hbwd_only v h).2.1; omega
        by_cases h12 : v = u₂
        · subst h12; have h4 := hBeq rfl
          simp only [hu1P, hva, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, ↓reduceIte, hf0, hb0] at ho hi; omega
        · simp only [hu1P, hva, h12, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true, ↓reduceIte, hf0, hb0] at ho hi; omega
      · by_cases hvu2 : v = u₂
        · subst hvu2
          have hf0 : stateStep Q (v, true) (v, false) = 0 := by
            by_cases h : stateStep Q (v, true) (v, false) = 1; exact absurd rfl (hfwd_only v h).2.2.1; omega
          have hb0 : stateStep Q (v, false) (v, true) = 0 := by
            by_cases h : stateStep Q (v, false) (v, true) = 1; exact absurd rfl (hPint_ne_u2 v (hbwd_only v h)); omega
          have hvnP : v ∉ P := hu2_not_P (Ne.symm hvu1)
          simp only [hvnP, false_and, ↓reduceIte, hf0, hb0] at ho hi; omega
        · have hBv1 := hB_ge1 v hvS hva
          by_cases hvP : v ∈ P
          · have hf0 : stateStep Q (v, true) (v, false) = 0 := by
              by_cases h : stateStep Q (v, true) (v, false) = 1; exact absurd ⟨hvP, hvu1, hva⟩ (hfwd_only v h).2.2.2.2; omega
            simp only [hvP, hva, hvu1, hvu2, ne_eq, not_false_eq_true, and_true, ↓reduceIte, hf0] at ho hi; omega
          · have hb0 : stateStep Q (v, false) (v, true) = 0 := by
              by_cases h : stateStep Q (v, false) (v, true) = 1; exact absurd (hbwd_only v h).1 hvP; omega
            simp only [hvP, false_and, ↓reduceIte, hb0, hvu2] at ho hi; omega

/-- **Unified 2-Flow Augmentation Lemma (Elementary `k = 2` Menger via Split-Vertex Residual Graph).** -/
theorem exists_two_delivery_2conn {V : Type} [DecidableEq V] (G : Graph V) (S : List V)
    (a u₁ u₂ : V) (haS : a ∉ S) (hu1S : u₁ ∉ S) (hu2S : u₂ ∉ S)
    (hu1a : u₁ ≠ a) (hu2a : u₂ ≠ a)
    (hw1 : WalkAvoid G (if u₁ = u₂ then S else u₂ :: S) u₁ a)
    (h2c : ∀ z : V, z ≠ u₂ → z ≠ a → WalkAvoid G (z :: S) u₂ a)
    (B : Board V)
    (hB_ge1 : ∀ v, v ∉ S → v ≠ a → 1 ≤ B v)
    (hBu1 : 2 ≤ B u₁) (hBu2 : 2 ≤ B u₂) (hBeq : u₁ = u₂ → 4 ≤ B u₁) :
    Delivers G B a 2 := by
  classical
  rw [delivers_iff_coversDist_single, coversDist_iff_flowCovers]
  by_cases hadj1 : G.adj u₁ a
  · by_cases heq12 : u₁ = u₂
    · subst heq12
      refine ⟨fun x w => if x = u₁ ∧ w = a then 2 else 0, ?_, ?_⟩
      · intro x w h; dsimp only at h
        by_cases h1 : x = u₁ ∧ w = a
        · rcases h1 with ⟨rfl, rfl⟩; exact hadj1
        · rw [ite_false_eq h1] at h; omega
      · intro v
        have hout : total G.verts (fun w => if v = u₁ ∧ w = a then 2 else 0) = if v = u₁ then 2 else 0 := by
          by_cases hvu : v = u₁
          · subst hvu
            have hc : total G.verts (fun w => if v = v ∧ w = a then 2 else 0) =
                total G.verts (fun w => if w = a then 2 else 0) := total_congr (fun _ _ => by simp)
            rw [hc, total_ite_eq G.nodup (G.complete a) 2]; simp
          · simp only [hvu, ↓reduceIte]; exact total_zero_of_all_zero (fun _ _ => by simp only [false_and, ↓reduceIte])
        have hin : total G.verts (fun x => if x = u₁ ∧ v = a then 2 else 0) = if v = a then 2 else 0 := by
          by_cases hva : v = a
          · subst hva
            have hc : total G.verts (fun x => if x = u₁ ∧ v = v then 2 else 0) =
                total G.verts (fun x => if x = u₁ then 2 else 0) := total_congr (fun _ _ => by simp)
            rw [hc, total_ite_eq G.nodup (G.complete u₁) 2]; simp
          · simp only [hva, ↓reduceIte]; exact total_zero_of_all_zero (fun _ _ => by simp only [and_false, ↓reduceIte])
        rw [hout, hin]; unfold single; have h4 := hBeq rfl
        by_cases hva : v = a
        · subst hva; simp [Ne.symm hu1a]
        · by_cases hvu : v = u₁; subst hvu; simp [hva]; omega; simp [hva, hvu]
    · rcases walkAvoid_to_simpleList G (h2c u₁ heq12 hu1a) hu2a with
        ⟨Q, hQnd, hQ2, hQ0, hQlast, hQS, hQadj⟩
      let y : V → V → Nat := fun x w => (if x = u₁ ∧ w = a then 1 else 0) + pathFlow Q x w
      refine ⟨y, ?_, ?_⟩
      · intro x w hpos; dsimp only [y] at hpos
        by_cases h1 : x = u₁ ∧ w = a
        · rcases h1 with ⟨rfl, rfl⟩; exact hadj1
        · simp only [h1, ↓reduceIte, Nat.zero_add] at hpos; exact pathFlow_adj Q hQadj hpos
      · intro v
        have hout : total G.verts (fun w => y v w) =
            (if v = u₁ then 1 else 0) + (if v ∈ Q ∧ v ≠ a then 1 else 0) := by
          dsimp only [y]; rw [total_add, pathFlow_out G Q hQnd hQ2 v, hQlast]; congr 1
          by_cases hvu : v = u₁
          · subst hvu
            have hc : total G.verts (fun w => if v = v ∧ w = a then 1 else 0) =
                total G.verts (fun w => if w = a then 1 else 0) := total_congr (fun _ _ => by simp)
            rw [hc, total_ite_eq G.nodup (G.complete a) 1]; simp
          · simp only [hvu, ↓reduceIte]; exact total_zero_of_all_zero (fun _ _ => by simp only [false_and, ↓reduceIte])
        have hin : total G.verts (fun x => y x v) =
            (if v = a then 1 else 0) + (if v ∈ Q ∧ v ≠ u₂ then 1 else 0) := by
          dsimp only [y]; rw [total_add, pathFlow_in G Q hQnd hQ2 v, hQ0]; congr 1
          by_cases hva : v = a
          · subst hva
            have hc : total G.verts (fun x => if x = u₁ ∧ v = v then 1 else 0) =
                total G.verts (fun x => if x = u₁ then 1 else 0) := total_congr (fun _ _ => by simp)
            rw [hc, total_ite_eq G.nodup (G.complete u₁) 1]; simp
          · simp only [hva, ↓reduceIte]; exact total_zero_of_all_zero (fun _ _ => by simp only [and_false, ↓reduceIte])
        rw [hout, hin]; unfold single
        have haQ : a ∈ Q := by rw [← hQlast]; exact List.getElem_mem _
        by_cases hva : v = a
        · subst hva; simp [Ne.symm hu1a, haQ, Ne.symm hu2a]
        · by_cases hvu1 : v = u₁
          · subst hvu1; have hu1nQ : v ∉ Q := fun h => hQS v h (List.Mem.head S)
            simp [hva, hu1nQ]; omega
          · by_cases hvu2 : v = u₂
            · subst hvu2
              have hvQ : v ∈ Q := by rw [← hQ0]; exact List.getElem_mem _
              simp [hva, hvu1, hvQ]; omega
            · by_cases hvQ : v ∈ Q
              · have hvS : v ∉ S := fun h => hQS v hvQ (List.Mem.tail u₁ h)
                have h1 := hB_ge1 v hvS hva; simp [hva, hvu1, hvu2, hvQ]; omega
              · simp [hva, hvu1, hvu2, hvQ]
  · by_cases hadj2 : G.adj u₂ a
    · have heq12 : u₁ ≠ u₂ := fun h => hadj1 (h ▸ hadj2)
      simp only [heq12, ↓reduceIte] at hw1
      rcases walkAvoid_to_simpleList G hw1 hu1a with ⟨P, hPnd, hP2, hP0, hPlast, hPS, hPadj⟩
      let y : V → V → Nat := fun x w => (if x = u₂ ∧ w = a then 1 else 0) + pathFlow P x w
      refine ⟨y, ?_, ?_⟩
      · intro x w hpos; dsimp only [y] at hpos
        by_cases h1 : x = u₂ ∧ w = a
        · rcases h1 with ⟨rfl, rfl⟩; exact hadj2
        · simp only [h1, ↓reduceIte, Nat.zero_add] at hpos; exact pathFlow_adj P hPadj hpos
      · intro v
        have hout : total G.verts (fun w => y v w) =
            (if v = u₂ then 1 else 0) + (if v ∈ P ∧ v ≠ a then 1 else 0) := by
          dsimp only [y]; rw [total_add, pathFlow_out G P hPnd hP2 v, hPlast]; congr 1
          by_cases hvu : v = u₂
          · subst hvu
            have hc : total G.verts (fun w => if v = v ∧ w = a then 1 else 0) =
                total G.verts (fun w => if w = a then 1 else 0) := total_congr (fun _ _ => by simp)
            rw [hc, total_ite_eq G.nodup (G.complete a) 1]; simp
          · simp only [hvu, ↓reduceIte]; exact total_zero_of_all_zero (fun _ _ => by simp only [false_and, ↓reduceIte])
        have hin : total G.verts (fun x => y x v) =
            (if v = a then 1 else 0) + (if v ∈ P ∧ v ≠ u₁ then 1 else 0) := by
          dsimp only [y]; rw [total_add, pathFlow_in G P hPnd hP2 v, hP0]; congr 1
          by_cases hva : v = a
          · subst hva
            have hc : total G.verts (fun x => if x = u₂ ∧ v = v then 1 else 0) =
                total G.verts (fun x => if x = u₂ then 1 else 0) := total_congr (fun _ _ => by simp)
            rw [hc, total_ite_eq G.nodup (G.complete u₂) 1]; simp
          · simp only [hva, ↓reduceIte]; exact total_zero_of_all_zero (fun _ _ => by simp only [and_false, ↓reduceIte])
        rw [hout, hin]; unfold single
        have haP : a ∈ P := by rw [← hPlast]; exact List.getElem_mem _
        by_cases hva : v = a
        · subst hva; simp [Ne.symm hu2a, haP, Ne.symm hu1a]
        · by_cases hvu2 : v = u₂
          · subst hvu2; have hu2nP : v ∉ P := fun h => hPS v h (List.Mem.head S)
            simp [hva, hu2nP]; omega
          · by_cases hvu1 : v = u₁
            · subst hvu1
              have hvP : v ∈ P := by rw [← hP0]; exact List.getElem_mem _
              simp [hva, hvu2, hvP]; omega
            · by_cases hvP : v ∈ P
              · have hvS : v ∉ S := fun h => hPS v hvP (List.Mem.tail u₂ h)
                have h1 := hB_ge1 v hvS hva; simp [hva, hvu1, hvu2, hvP]; omega
              · simp [hva, hvu1, hvu2, hvP]
    · rcases walkAvoid_to_simpleList G hw1 hu1a with ⟨P, hPnd, hP2, hP0, hPlast, hPS', hPadj⟩
      have hPS : ∀ x ∈ P, x ∉ S := fun x hx => by
        have := hPS' x hx
        by_cases heq : u₁ = u₂
        · simp only [heq, ↓reduceIte] at this; exact this
        · simp only [heq, ↓reduceIte] at this; exact fun h => this (List.Mem.tail u₂ h)
      have hu2_not_P : u₁ ≠ u₂ → u₂ ∉ P := fun hne hmem => by
        have := hPS' u₂ hmem; simp only [hne, ↓reduceIte] at this; exact this (List.Mem.head S)
      have hP3 : 3 ≤ P.length := by
        by_cases hlen : P.length = 2
        · have h1 := hPadj 0 (by omega)
          have h2 : P[0]'(by omega) = u₁ := hP0
          have h3 : P[1]'(by omega) = a := by simpa [hlen] using hPlast
          rw [h2, h3] at h1; exact absurd h1 hadj1
        · omega
      have hreach := splitRes_reach_target G S P a u₁ u₂ hu1a hu2a hPnd hP3 hP0 hPlast hu2_not_P h2c
      rcases genReach_to_simpleList hreach with ⟨Q, hQnd, hQ1, hQ0, hQlast, hQadj⟩
      exact splitRes_augment_flow G S P a u₁ u₂ hu2S hu1a hu2a hPnd hP2 hP0 hPlast hPS hu2_not_P hPadj
        Q hQnd hQ1 hQ0 hQlast hQadj B hB_ge1 hBu1 hBu2 hBeq

/-- **Universal Connectivity Hole & Pair-Count Bounds.** -/
theorem thm_connectivity_hole_bound {V : Type} [DecidableEq V] (G : Graph V)
    (hconn : Connected G) (κ : Nat) (_hκpos : 1 ≤ κ) (hκ : IsKConnected G κ)
    (a : V) (p : Nat) (hp : piRooted G hconn a 1 ≤ p) (B : Board V)
    (hfail : IsOdd2PPFailure G a p B) :
    κ ≤ zeroCount G B ∧
    (p - G.order) + halfDeficit G p B + κ + evenPileCount G B ≤ pairSum G B ∧
    κ + 1 ≤ pairSum G B ∧
    2 * p + 2 * halfDeficit G p B + κ + evenPileCount G B ≤ mass G B + G.order := by
  have hord := piRooted_ge_order G hconn a
  have hceil : p + 1 ≤ ceilHalfMass G B := (odd2PP_threshold_iff G p B).mp hfail.2
  have hk : 1 ≤ halfDeficit G p B := by unfold halfDeficit; omega
  have hp3 := thm_odd2pp_failure_structure_part3 G hconn a p hp B hfail
  have hid := exact_pair_and_mass_identities G p B hfail.2
  have hholes : κ ≤ zeroCount G B := by
    by_cases hκ1 : κ = 1
    · omega
    · apply Classical.byContradiction; intro hlt
      let S : List V := (G.verts.filter (fun v => decide (B v = 0))).filter (fun v => decide (v ≠ a))
      have haS : a ∉ S := by intro h; simp [S] at h
      have hSlen : S.length + 1 = zeroCount G B := by
        unfold zeroCount S
        let Z := G.verts.filter (fun v => decide (B v = 0))
        have haZ : a ∈ Z := List.mem_filter.mpr ⟨G.complete a, decide_eq_true hp3.1⟩
        have hZnd : Z.Nodup := nodup_filter _ G.nodup
        let pne : V → Bool := fun v => decide (v ≠ a)
        have haux : ∀ l : List V, l.Nodup → a ∈ l → (l.filter pne).length + 1 = l.length := by
          intro l hnd hal; induction l with
          | nil => cases hal
          | cons x rest ih =>
            rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.length_cons]
            rcases List.mem_cons.mp hal with hxa | har
            · have hpa : pne x = false := by simp [pne, hxa]
              rw [hpa]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hself : rest.filter pne = rest :=
                List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun h => hnd.1 (hxa ▸ h ▸ hy)))
              rw [hself]
            · have hpx : pne x = true := decide_eq_true (fun h => hnd.1 (h ▸ har))
              rw [hpx]; simp only [↓reduceIte, List.length_cons]
              have := ih hnd.2 har; omega
        exact haux Z hZnd haZ
      have hB_ge1 : ∀ v, v ∉ S → v ≠ a → 1 ≤ B v := fun v hvS hva => by
        by_cases h0 : B v = 0
        · exfalso; apply hvS
          exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨G.complete v, decide_eq_true h0⟩, decide_eq_true hva⟩
        · omega
      have hpairs2 : 2 ≤ pairSum G B := by omega
      have hex_src : ∃ u₁ u₂ : V, u₁ ∉ S ∧ u₂ ∉ S ∧ u₁ ≠ a ∧ u₂ ≠ a ∧
          2 ≤ B u₁ ∧ 2 ≤ B u₂ ∧ (u₁ = u₂ → 4 ≤ B u₁) := by
        by_cases h4 : ∃ u : V, 4 ≤ B u
        · rcases h4 with ⟨u, hBu4⟩
          have hua : u ≠ a := fun h => by subst h; omega
          have huS : u ∉ S := by intro h; simp [S] at h; omega
          exact ⟨u, u, huS, huS, hua, hua, by omega, by omega, fun _ => hBu4⟩
        · have hle1 : ∀ v, B v / 2 ≤ 1 := fun v => by
            by_cases h : 4 ≤ B v; exact absurd ⟨v, h⟩ h4; omega
          have hex1 : ∃ u₁ : V, 2 ≤ B u₁ := by
            apply Classical.byContradiction; intro h
            have h0 : pairSum G B = 0 := total_zero_of_all_zero (fun v _ => by
              have hlt2 : B v < 2 := by apply Classical.byContradiction; intro hge; exact h ⟨v, by omega⟩
              omega)
            omega
          rcases hex1 with ⟨u₁, hBu1⟩
          have hex2 : ∃ u₂ : V, u₂ ≠ u₁ ∧ 2 ≤ B u₂ := by
            apply Classical.byContradiction; intro h
            have hle_sum : pairSum G B ≤ 1 := by
              have hc : pairSum G B ≤ total G.verts (fun v => if v = u₁ then 1 else 0) := by
                apply total_le_total; intro v _
                by_cases hv : v = u₁
                · subst hv; simp [hle1 v]
                · have hlt2 : B v < 2 := by apply Classical.byContradiction; intro hge; exact h ⟨v, hv, by omega⟩
                  simp [hv]; omega
              rw [total_ite_eq G.nodup (G.complete u₁) 1] at hc; exact hc
            omega
          rcases hex2 with ⟨u₂, hne12, hBu2⟩
          have hu1a : u₁ ≠ a := fun h => by subst h; omega
          have hu2a : u₂ ≠ a := fun h => by subst h; omega
          have hu1S : u₁ ∉ S := by intro h; simp [S] at h; omega
          have hu2S : u₂ ∉ S := by intro h; simp [S] at h; omega
          exact ⟨u₁, u₂, hu1S, hu2S, hu1a, hu2a, hBu1, hBu2, fun h => absurd h.symm hne12⟩
      rcases hex_src with ⟨u₁, u₂, hu1S, hu2S, hu1a, hu2a, hBu1, hBu2, hBeq⟩
      have hw1 : WalkAvoid G (if u₁ = u₂ then S else u₂ :: S) u₁ a := by
        by_cases h12 : u₁ = u₂
        · simp only [h12, ↓reduceIte]; exact hκ.2 S (by omega) u₂ a hu2S haS
        · simp only [h12, ↓reduceIte]
          exact hκ.2 (u₂ :: S) (by simp; omega) u₁ a
            (fun h => by rcases List.mem_cons.mp h with rfl | h'; exact h12 rfl; exact hu1S h')
            (fun h => by rcases List.mem_cons.mp h with rfl | h'; exact hu2a rfl; exact haS h')
      have h2c : ∀ z : V, z ≠ u₂ → z ≠ a → WalkAvoid G (z :: S) u₂ a := fun z hzu2 hza =>
        hκ.2 (z :: S) (by simp; omega) u₂ a
          (fun h => by rcases List.mem_cons.mp h with rfl | h'; exact hzu2 rfl; exact hu2S h')
          (fun h => by rcases List.mem_cons.mp h with rfl | h'; exact hza rfl; exact haS h')
      exact hfail.1 (exists_two_delivery_2conn G S a u₁ u₂ haS hu1S hu2S hu1a hu2a hw1 h2c B hB_ge1 hBu1 hBu2 hBeq)
  exact ⟨hholes, by omega, by omega, by omega⟩

theorem thm_connectivity_mu_and_cmin {V : Type} [DecidableEq V] (G : Graph V)
    (hconn : Connected G) (κ : Nat) (hκpos : 1 ≤ κ) (hκ : IsKConnected G κ)
    (a : V) (p : Nat) (hp : piRooted G hconn a 1 ≤ p) (B : Board V)
    (hfail : IsOdd2PPFailure G a p B) :
    (piRooted G hconn a 1 + (piRooted G hconn a 1 - G.order) + κ + 2 + evenPileCount G B ≤ mass G B) ∧
    (∀ W : Board V, leBoard W B → Solves G W a →
      2 * (p - piRooted G hconn a 1) + 2 * halfDeficit G p B + 1 +
        (piRooted G hconn a 1 - G.order) + κ + evenPileCount G B ≤ mass G W) := by
  have hord := piRooted_ge_order G hconn a
  have hceil : p + 1 ≤ ceilHalfMass G B := (odd2PP_threshold_iff G p B).mp hfail.2
  have hk : 1 ≤ halfDeficit G p B := by unfold halfDeficit; omega
  have hw1 := thm_connectivity_hole_bound G hconn κ hκpos hκ a p hp B hfail
  refine ⟨by omega, fun W hWB hWsol => ?_⟩
  have hc := thm_odd2pp_failure_structure_part2 G hconn a p hp B W hfail hWB hWsol
  omega

/-! ### `μ_odd > 3/2 p` Lifts & `K_2 → K_n` Lift -/

theorem cart_star_peel_nonfail {V : Type} [DecidableEq V] (G : Graph V) (m : Nat)
    (C : Board (V × Fin (m + 1))) (j : Fin (m + 1)) (hj : j.val ≠ 0) :
    ∃ C' : Board (V × Fin (m + 1)), Reach (Cart G (StarGraph m)) C C' ∧
      leBoard (addBoard (fibre C 0) (halfFloor (fibre C j))) (fibre C' 0) ∧
      ∀ k, k ≠ j → k ≠ 0 → fibre C' k = fibre C k :=
  reach_sweep_fibre G (StarGraph m) (Or.inr ⟨rfl, hj⟩) C

theorem thm_mu_odd_star_lift {V : Type} [DecidableEq V] (G : Graph V)
    (a : V) (p : Nat)
    (hprism : HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p))
    (hmu : ∀ B : Board V, IsOdd2PPFailure G a p B → 3 * p < 2 * mass G B) :
    ∀ m : Nat, 1 ≤ m → HasRootedUpper (Cart G (StarGraph m)) (a, 0) 1 ((m + 1) * p) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; intro C hCm
      let hiso : GraphIso (StarGraph 1) K2Graph := {
        toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_adj := fun {u v} h => by
          rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
          · simp [StarGraph] at h
          · show (0 : Fin 2) ≠ 1; decide
          · show (1 : Fin 2) ≠ 0; decide
          · simp [StarGraph] at h
        inv_adj := fun {u v} h => by
          rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
          · exact absurd rfl h
          · exact Or.inl ⟨rfl, by decide⟩
          · exact Or.inr ⟨rfl, by decide⟩
          · exact absurd rfl h
      }
      let hisoP : GraphIso (Cart G (StarGraph 1)) (Cart G K2Graph) := {
        toFun := fun p => (p.1, hiso.toFun p.2), invFun := fun p => (p.1, hiso.invFun p.2),
        left_inv := fun p => Prod.ext rfl (hiso.left_inv p.2),
        right_inv := fun p => Prod.ext rfl (hiso.right_inv p.2),
        map_adj := fun {x y} h => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, hiso.map_adj h2⟩
          · exact Or.inr ⟨congrArg hiso.toFun h1, h2⟩
        inv_adj := fun {x y} h => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, hiso.inv_adj h2⟩
          · exact Or.inr ⟨congrArg hiso.invFun h1, h2⟩
      }
      have hC'm : 2 * p ≤ mass (Cart G K2Graph) (hisoP.mapBoard C) := by
        rw [hisoP.mapBoard_mass]; simpa using hCm
      have hback := hisoP.symm.map_delivers (hprism (hisoP.mapBoard C) hC'm)
      have heq : hisoP.symm.mapBoard (hisoP.mapBoard C) = C := by
        funext x; simp only [GraphIso.symm, GraphIso.mapBoard]; exact congrArg C (hisoP.left_inv x)
      rw [heq] at hback
      have htgt : hisoP.symm.toFun (a, (0 : Fin 2)) = (a, 0) := rfl
      rw [htgt] at hback; exact hback
    · have hih := ih (by omega)
      intro C_raw hCm_raw
      rcases trim_board (Cart G (StarGraph (k + 1))) C_raw ((k + 1 + 1) * p) hCm_raw with ⟨C, hCC, hCeq⟩
      suffices hsol : Solves (Cart G (StarGraph (k + 1))) C (a, 0) from solves_mono _ hCC hsol
      by_cases hgood : ∃ j : Fin (k + 2), j.val ≠ 0 ∧ ceilHalfMass G (fibre C j) ≤ p
      · rcases hgood with ⟨j, hj0, hceil_j⟩
        rcases cart_star_peel_nonfail G (k + 1) C j hj0 with ⟨C1, hr1, hle0, hoth⟩
        let emb : Fin (k + 1) → Fin (k + 2) := fun i =>
          if h : i.val < j.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hemb0 : emb 0 = 0 := by
          dsimp only [emb]; have hjpos : 0 < j.val := by omega
          simp only [Fin.val_zero, hjpos, ↓reduceDIte]; rfl
        have hemb_ne_j : ∀ i, emb i ≠ j := fun i h => by
          dsimp only [emb] at h
          by_cases hi : i.val < j.val
          · rw [dite_eq_left_of_eq_true (eq_true hi)] at h
            have := congrArg Fin.val h; dsimp only at this; omega
          · rw [dite_eq_right_of_eq_false (eq_false hi)] at h
            have := congrArg Fin.val h; dsimp only at this; omega
        have hemb_inj : ∀ i₁ i₂, emb i₁ = emb i₂ → i₁ = i₂ := fun i₁ i₂ h => by
          dsimp only [emb] at h
          by_cases h1 : i₁.val < j.val <;> by_cases h2 : i₂.val < j.val
          · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at h
            have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
          · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at h
            have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
          · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at h
            have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
          · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)] at h
            have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
        have hemb_adj : ∀ {x y : Fin (k + 1)}, (StarGraph k).adj x y → (StarGraph (k + 1)).adj (emb x) (emb y) := by
          intro x y h; dsimp only [StarGraph, emb] at h ⊢
          have hjpos : 0 < j.val := by omega
          rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
          · left
            have hxlt : x.val < j.val := by omega
            simp only [hxlt, ↓reduceDIte]
            by_cases hylt : y.val < j.val
            · simp only [hylt, ↓reduceDIte]; exact ⟨hx, hy⟩
            · simp only [hylt, ↓reduceDIte]; exact ⟨hx, by omega⟩
          · right
            have hylt : y.val < j.val := by omega
            simp only [hylt, ↓reduceDIte]
            by_cases hxlt : x.val < j.val
            · simp only [hxlt, ↓reduceDIte]; exact ⟨hy, hx⟩
            · simp only [hxlt, ↓reduceDIte]; exact ⟨hy, by omega⟩
        let Csub : Board (V × Fin (k + 1)) := fun p => C1 (p.1, emb p.2)
        have hsub_mass : (k + 1) * p ≤ mass (Cart G (StarGraph k)) Csub := by
          rw [mass_cart_eq_sum_fibres]
          have hCsum := mass_cart_eq_sum_fibres G (StarGraph (k + 1)) C
          have hfin_split : total (List.finRange (k + 2)) (fun w => mass G (fibre C w)) =
              mass G (fibre C j) + total (List.finRange (k + 1)) (fun i => mass G (fibre C (emb i))) := by
            have hperm := total_nodup_perm_eq (List.finRange (k + 2))
              (j :: (List.finRange (k + 1)).map emb) (List.nodup_finRange (k + 2))
              (by
                rw [List.nodup_cons]
                refine ⟨fun h => ?_, ?_⟩
                · rcases List.mem_map.mp h with ⟨i, _, hi⟩; exact hemb_ne_j i hi
                · have haux : ∀ l : List (Fin (k + 1)), l.Nodup → (l.map emb).Nodup := by
                    intro l hl; induction l with
                    | nil => exact List.nodup_nil
                    | cons x rs ihr =>
                      rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
                      refine ⟨fun hm => ?_, ihr hl.2⟩
                      rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
                      exact hl.1 (hemb_inj y x hyx ▸ hy)
                  exact haux _ (List.nodup_finRange (k + 1)))
              (fun w => by
                simp only [List.mem_finRange, true_iff, List.mem_cons, List.mem_map, true_and]
                by_cases hwj : w = j
                · exact Or.inl hwj
                · right
                  by_cases hlt : w.val < j.val
                  · refine ⟨⟨w.val, by omega⟩, ?_⟩; dsimp only [emb]; simp only [hlt, ↓reduceDIte]
                  · refine ⟨⟨w.val - 1, by omega⟩, ?_⟩
                    have hgt : j.val < w.val := by have : w.val ≠ j.val := fun h => hwj (Fin.ext h); omega
                    dsimp only [emb]; simp only [show ¬ (w.val - 1 < j.val) by omega, ↓reduceDIte]
                    apply Fin.ext; dsimp only; omega)
              (fun w => mass G (fibre C w))
            rw [hperm, total_cons]; congr 1
            have hmap : ∀ l : List (Fin (k + 1)),
                total (l.map emb) (fun w => mass G (fibre C w)) =
                total l (fun i => mass G (fibre C (emb i))) := by
              intro l; induction l with | nil => rfl | cons x rs ihr => simp [total_cons, ihr]
            exact hmap (List.finRange (k + 1))
          have hstep_sub : total (List.finRange (k + 1)) (fun i => mass G (fibre C (emb i))) + pairSum G (fibre C j) ≤
              total (List.finRange (k + 1)) (fun i => mass G (fibre Csub i)) := by
            have hpt : ∀ i : Fin (k + 1),
                mass G (fibre C (emb i)) + (if i = 0 then pairSum G (fibre C j) else 0) ≤
                mass G (fibre Csub i) := fun i => by
              by_cases hi0 : i = 0
              · subst hi0; simp only [↓reduceIte, hemb0]
                have hm0 := mass_mono G hle0; rw [mass_add] at hm0
                have hpf : mass G (halfFloor (fibre C j)) = pairSum G (fibre C j) := rfl
                have hfeq : fibre Csub 0 = fibre C1 0 := by funext v; simp [fibre, Csub, hemb0]
                rw [hfeq]; omega
              · simp only [hi0, ↓reduceIte, Nat.add_zero]
                have hne0 : emb i ≠ 0 := fun h => hi0 (hemb_inj i 0 (by rw [h, hemb0]))
                have hfeq : fibre Csub i = fibre C (emb i) := by
                  funext v; have := congrFun (hoth (emb i) (hemb_ne_j i) hne0) v
                  simpa [fibre, Csub] using this
                rw [hfeq]; exact Nat.le_refl _
            have htot := total_le_total (xs := List.finRange (k + 1)) (fun i _ => hpt i)
            rw [total_add, total_ite_eq (List.nodup_finRange (k + 1)) (List.mem_finRange 0)] at htot
            exact htot
          have hceil_eq := mass_eq_two_pairSum_add_odd G (fibre C j)
          have hceil_eq2 := ceilHalfMass_eq_pairSum_add_odd G (fibre C j)
          have hmul : (k + 1 + 1) * p = (k + 1) * p + p := by rw [Nat.add_mul, Nat.one_mul]
          rw [show (StarGraph (k + 1)).verts = List.finRange (k + 2) from rfl] at hCsum
          rw [hfin_split] at hCsum
          rw [show (StarGraph k).verts = List.finRange (k + 1) from rfl]
          omega
        rcases hih Csub hsub_mass with ⟨Esub, hrsub, hEsub⟩
        have hlift_emb : ∀ {X Y : Board (V × Fin (k + 1))}, Reach (Cart G (StarGraph k)) X Y →
            ∀ D : Board (V × Fin (k + 2)), (∀ v i, X (v, i) ≤ D (v, emb i)) →
            ∃ D' : Board (V × Fin (k + 2)), Reach (Cart G (StarGraph (k + 1))) D D' ∧
              ∀ v i, Y (v, i) ≤ D' (v, emb i) := by
          intro X Y hXY; induction hXY with
          | refl => intro D hle; exact ⟨D, .refl D, hle⟩
          | @tail A B _ hs ih =>
            intro D hle; rcases ih D hle with ⟨DA, hrDA, hAle⟩
            rcases hs with ⟨⟨u, i⟩, ⟨v, l⟩, hadj, hge, hu, hv, hoth⟩
            have hadj' : (Cart G (StarGraph (k + 1))).adj (u, emb i) (v, emb l) := by
              rcases hadj with ⟨rfl, h1⟩ | ⟨rfl, h2⟩; exact Or.inl ⟨rfl, hemb_adj h1⟩; exact Or.inr ⟨rfl, h2⟩
            have hne' : (u, emb i) ≠ (v, emb l) := fun h => (Cart G (StarGraph (k + 1))).irrefl _ (h ▸ hadj')
            let DB : Board (V × Fin (k + 2)) := fun x =>
              if x = (u, emb i) then DA (u, emb i) - 2 else if x = (v, emb l) then DA (v, emb l) + 1 else DA x
            have hge' := Nat.le_trans hge (hAle u i)
            have hst' : Step (Cart G (StarGraph (k + 1))) DA DB := by
              refine ⟨(u, emb i), (v, emb l), hadj', hge', ?_, ?_, ?_⟩
              · simp only [DB, ↓reduceIte]; omega
              · simp [DB, Ne.symm hne']
              · intro x h1 h2; simp [DB, h1, h2]
            refine ⟨DB, .tail hrDA hst', fun w q => ?_⟩
            dsimp only [DB]
            by_cases h1 : (w, emb q) = (u, emb i)
            · have hwu : w = u := congrArg Prod.fst h1
              have hqi : q = i := hemb_inj q i (congrArg Prod.snd h1)
              subst hwu; subst hqi; simp only [↓reduceIte]; have := hAle w q; omega
            · by_cases h2 : (w, emb q) = (v, emb l)
              · have hwv : w = v := congrArg Prod.fst h2
                have hql : q = l := hemb_inj q l (congrArg Prod.snd h2)
                subst hwv; subst hql; simp only [h1, ↓reduceIte]; have := hAle w q; omega
              · simp only [h1, h2, ↓reduceIte]
                have h1' : (w, q) ≠ (u, i) := fun h => h1 (by cases h; rfl)
                have h2' : (w, q) ≠ (v, l) := fun h => h2 (by cases h; rfl)
                rw [hoth (w, q) h1' h2']; exact hAle w q
        rcases hlift_emb hrsub C1 (fun _ _ => Nat.le_refl _) with ⟨E, hrE, hEle⟩
        refine ⟨E, reach_trans hr1 hrE, ?_⟩
        have := hEle a 0; rw [hemb0] at this; omega
      · by_cases hwin : ∃ j : Fin (k + 2), j.val ≠ 0 ∧ Delivers G (fibre C j) a 2
        · rcases hwin with ⟨j, hj0, ⟨Ej, hrj, hEj⟩⟩
          rcases reach_lift_fibre G (StarGraph (k + 1)) j hrj C rfl with ⟨C1, hr1, hC1j, _⟩
          have hge2 : 2 ≤ C1 (a, j) := by have := congrFun hC1j a; dsimp only [fibre] at this; omega
          have hadj_j : (Cart G (StarGraph (k + 1))).adj (a, j) (a, 0) := Or.inl ⟨rfl, Or.inr ⟨rfl, hj0⟩⟩
          have hstep := reach_edge_push (Cart G (StarGraph (k + 1))) hadj_j 1
          have hle : leBoard (single (a, j) 2) C1 := fun x => by
            unfold single; split
            · next h => subst h; exact hge2
            · exact Nat.zero_le _
          rcases reach_mono (Cart G (StarGraph (k + 1))) hle hstep with ⟨E, hrE, hE⟩
          exact ⟨E, reach_trans hr1 hrE, by have := hE (a, 0); simp [single] at this; exact this⟩
        · exfalso
          have hleaf_mass : ∀ j : Fin (k + 2), j.val ≠ 0 → 3 * p + 1 ≤ 2 * mass G (fibre C j) := by
            intro j hj0
            have hceil : p + 1 ≤ ceilHalfMass G (fibre C j) := by
              apply Classical.byContradiction; intro hle; exact hgood ⟨j, hj0, by omega⟩
            have hnd : ¬ Delivers G (fibre C j) a 2 := fun hd => hwin ⟨j, hj0, hd⟩
            have hgt := hmu (fibre C j) ⟨hnd, (odd2PP_threshold_iff G p (fibre C j)).mpr hceil⟩
            omega
          have hsum_leaves : (k + 1) * (3 * p + 1) ≤ 2 * mass (Cart G (StarGraph (k + 1))) C := by
            rw [mass_cart_eq_sum_fibres, ← total_scale_left, show (StarGraph (k + 1)).verts = List.finRange (k + 2) from rfl]
            have htot_ge : total (List.finRange (k + 2)) (fun j => if j.val ≠ 0 then 3 * p + 1 else 0) ≤
                total (List.finRange (k + 2)) (fun j => 2 * mass G (fibre C j)) := by
              apply total_le_total; intro j _
              by_cases hj0 : j.val = 0
              · simp [hj0]
              · simp only [hj0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hleaf_mass j hj0
            have htot_eq : total (List.finRange (k + 2)) (fun j => if j.val ≠ 0 then 3 * p + 1 else 0) =
                (k + 1) * (3 * p + 1) := by
              have hsplit : total (List.finRange (k + 2)) (fun j => (if j.val ≠ 0 then 3 * p + 1 else 0) +
                  (if j = (0 : Fin (k + 2)) then 3 * p + 1 else 0)) =
                  total (List.finRange (k + 2)) (fun _ => 3 * p + 1) := by
                apply total_congr; intro j _
                by_cases hj : j = 0
                · subst hj; simp
                · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [hj, hv]
              rw [total_add, total_ite_eq (List.nodup_finRange (k + 2)) (List.mem_finRange 0),
                  total_const, List.length_finRange] at hsplit
              have hmul : (k + 2) * (3 * p + 1) = (k + 1) * (3 * p + 1) + (3 * p + 1) := by
                rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
              omega
            exact htot_eq ▸ htot_ge
          have hk1 : 1 ≤ k := by omega
          have h1 : (k + 1) * (3 * p + 1) = 3 * (k * p) + 3 * p + k + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc,
                Nat.mul_comm k 3, Nat.mul_assoc]; omega
          have h2 : 2 * ((k + 1 + 1) * p) = 2 * (k * p) + 4 * p := by
            rw [show k + 1 + 1 = k + 2 by omega, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]; omega
          have hkp : p ≤ k * p := by have := Nat.mul_le_mul_right p hk1; simpa using this
          omega

theorem solves_of_subgraph {V : Type} {G H : Graph V} (hsub : ∀ {u v}, G.adj u v → H.adj u v)
    {B : Board V} {t : V} (hsol : Solves G B t) : Solves H B t := by
  rcases hsol with ⟨E, hr, hEt⟩
  have hrm : ∀ {A B : Board V}, Reach G A B → Reach H A B := by
    intro A B h; induction h with
    | refl => exact .refl _
    | tail _ hs ih =>
      rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
      exact .tail ih ⟨u, v, hsub hadj, hge, hu, hv, hoth⟩
  exact ⟨E, hrm hr, hEt⟩

theorem thm_mu_odd_Kn_lift {V : Type} [DecidableEq V] (G : Graph V)
    (a : V) (p : Nat)
    (hprism : HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p))
    (hmu : ∀ B : Board V, IsOdd2PPFailure G a p B → 3 * p < 2 * mass G B) :
    ∀ n : Nat, (hn : 2 ≤ n) → HasRootedUpper (Cart G (CompleteGraph n)) (a, ⟨0, by omega⟩) 1 (n * p) := by
  intro n hn C hCm
  cases n with
  | zero => omega
  | succ m =>
    have hstar := thm_mu_odd_star_lift G a p hprism hmu m (by omega) C hCm
    apply solves_of_subgraph (G := Cart G (StarGraph m)) (H := Cart G (CompleteGraph (m + 1)))
    · intro x y hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; refine ⟨h1, fun heq => ?_⟩
        rw [heq] at h2; dsimp only [StarGraph] at h2
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact hb ha
      · exact Or.inr ⟨h1, h2⟩
    · exact hstar

theorem thm_repaired_Kn_lift {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (a : V) (p : Nat) (_hp : piRooted G hconn a 1 ≤ p)
    (hprism : HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p))
    (hrep : ∀ B₁ B₂ : Board V, IsOdd2PPFailure G a p B₁ → IsOdd2PPFailure G a p B₂ →
      ∃ u : V, repairSet1 G a B₁ u ∧ Delivers G B₂ u 2) :
    ∀ n : Nat, (hn : 2 ≤ n) → HasRootedUpper (Cart G (CompleteGraph n)) (a, ⟨0, by omega⟩) 1 (n * p) := by
  intro n hn C hCm
  let r0 : Fin n := ⟨0, by omega⟩
  by_cases htwo : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ r0 ∧ i₂ ≠ r0 ∧
      p + 1 ≤ ceilHalfMass G (fibre C i₁) ∧ p + 1 ≤ ceilHalfMass G (fibre C i₂)
  · rcases htwo with ⟨i₁, i₂, hne12, hi10, hi20, hc1, hc2⟩
    by_cases hd1 : Delivers G (fibre C i₁) a 2
    · rcases hd1 with ⟨E1, hr1, hE1⟩
      rcases reach_lift_fibre G (CompleteGraph n) i₁ hr1 C rfl with ⟨C1, hrC1, hC1, _⟩
      have hge2 : 2 ≤ C1 (a, i₁) := by have := congrFun hC1 a; dsimp only [fibre] at this; omega
      have hadj1 : (Cart G (CompleteGraph n)).adj (a, i₁) (a, r0) := Or.inl ⟨rfl, hi10⟩
      have hle : leBoard (single (a, i₁) 2) C1 := fun x => by
        unfold single; split
        · next h => subst h; exact hge2
        · exact Nat.zero_le _
      rcases reach_mono (Cart G (CompleteGraph n)) hle (reach_edge_push _ hadj1 1) with ⟨E, hrE, hE⟩
      exact ⟨E, reach_trans hrC1 hrE, by have := hE (a, r0); simp [single] at this; exact this⟩
    · by_cases hd2 : Delivers G (fibre C i₂) a 2
      · rcases hd2 with ⟨E2, hr2, hE2⟩
        rcases reach_lift_fibre G (CompleteGraph n) i₂ hr2 C rfl with ⟨C1, hrC1, hC1, _⟩
        have hge2 : 2 ≤ C1 (a, i₂) := by have := congrFun hC1 a; dsimp only [fibre] at this; omega
        have hadj2 : (Cart G (CompleteGraph n)).adj (a, i₂) (a, r0) := Or.inl ⟨rfl, hi20⟩
        have hle : leBoard (single (a, i₂) 2) C1 := fun x => by
          unfold single; split
          · next h => subst h; exact hge2
          · exact Nat.zero_le _
        rcases reach_mono (Cart G (CompleteGraph n)) hle (reach_edge_push _ hadj2 1) with ⟨E, hrE, hE⟩
        exact ⟨E, reach_trans hrC1 hrE, by have := hE (a, r0); simp [single] at this; exact this⟩
      · have hf1 : IsOdd2PPFailure G a p (fibre C i₁) := ⟨hd1, (odd2PP_threshold_iff G p _).mpr hc1⟩
        have hf2 : IsOdd2PPFailure G a p (fibre C i₂) := ⟨hd2, (odd2PP_threshold_iff G p _).mpr hc2⟩
        rcases hrep (fibre C i₁) (fibre C i₂) hf1 hf2 with ⟨u, hru, ⟨Eu, hru2, hEu2⟩⟩
        rcases reach_lift_fibre G (CompleteGraph n) i₂ hru2 C rfl with ⟨C1, hr1, hC1_i2, hC1_oth⟩
        have hC1_i1 : fibre C1 i₁ = fibre C i₁ := hC1_oth i₁ hne12
        have hC1_u : 2 ≤ C1 (u, i₂) := by have := congrFun hC1_i2 u; dsimp only [fibre] at this; omega
        let C2 : Board (V × Fin n) := fun x =>
          if x = (u, i₂) then C1 (u, i₂) - 2 else if x = (u, i₁) then C1 (u, i₁) + 1 else C1 x
        have hadj_u : (Cart G (CompleteGraph n)).adj (u, i₂) (u, i₁) := Or.inl ⟨rfl, Ne.symm hne12⟩
        have hst2 : Step (Cart G (CompleteGraph n)) C1 C2 := by
          refine ⟨(u, i₂), (u, i₁), hadj_u, hC1_u, ?_, ?_, ?_⟩
          · simp [C2]; omega
          · simp [C2, hne12]
          · intro x h1 h2; simp [C2, h1, h2]
        have hle_i1 : leBoard (addBoard (fibre C i₁) (single u 1)) (fibre C2 i₁) := fun w => by
          unfold addBoard single fibre C2
          have hw1 : C1 (w, i₁) = C (w, i₁) := congrFun hC1_i1 w
          by_cases hwu : w = u
          · subst hwu; simp [hne12, hw1]
          · have h1 : (w, i₁) ≠ (u, i₂) := fun h => hne12 (congrArg Prod.snd h)
            have h2 : (w, i₁) ≠ (u, i₁) := fun h => hwu (congrArg Prod.fst h)
            simp [hwu, h1, h2, hw1]
        rcases delivers_mono G hle_i1 hru with ⟨Ea, hra, hEa⟩
        rcases reach_lift_fibre G (CompleteGraph n) i₁ hra C2 rfl with ⟨C3, hr3, hC3_i1, _⟩
        have hge2 : 2 ≤ C3 (a, i₁) := by have := congrFun hC3_i1 a; dsimp only [fibre] at this; omega
        have hadj1 : (Cart G (CompleteGraph n)).adj (a, i₁) (a, r0) := Or.inl ⟨rfl, hi10⟩
        have hle : leBoard (single (a, i₁) 2) C3 := fun x => by
          unfold single; split
          · next h => subst h; exact hge2
          · exact Nat.zero_le _
        rcases reach_mono (Cart G (CompleteGraph n)) hle (reach_edge_push _ hadj1 1) with ⟨E, hrE, hE⟩
        exact ⟨E, reach_trans (reach_trans hr1 (reach_head hst2 hr3)) hrE,
          by have := hE (a, r0); simp [single] at this; exact this⟩
  · have hex_star : ∃ iStar : Fin n, iStar ≠ r0 ∧
        ∀ j : Fin n, j ≠ r0 → j ≠ iStar → ceilHalfMass G (fibre C j) ≤ p := by
      by_cases hex1 : ∃ i₁ : Fin n, i₁ ≠ r0 ∧ p + 1 ≤ ceilHalfMass G (fibre C i₁)
      · rcases hex1 with ⟨i₁, hi10, hc1⟩
        refine ⟨i₁, hi10, fun j hj0 hji => ?_⟩
        apply Classical.byContradiction; intro hgt
        exact htwo ⟨i₁, j, Ne.symm hji, hi10, hj0, hc1, by omega⟩
      · refine ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp [r0] at this, fun j hj0 _ => ?_⟩
        apply Classical.byContradiction; intro hgt; exact hex1 ⟨j, hj0, by omega⟩
    rcases hex_star with ⟨iStar, hiStar0, hothers⟩
    let sweepList := (List.finRange n).filter (fun j => decide (j ≠ r0 ∧ j ≠ iStar))
    have hsw_nd : sweepList.Nodup := nodup_filter _ (List.nodup_finRange n)
    have hsw_all : ∀ j ∈ sweepList, j ≠ r0 ∧ j ≠ iStar := fun j hj =>
      of_decide_eq_true (List.mem_filter.mp hj).2
    have hsweep_many : ∀ (l : List (Fin n)), l.Nodup → (∀ j ∈ l, j ≠ r0 ∧ j ≠ iStar) →
        ∀ D : Board (V × Fin n),
        ∃ D' : Board (V × Fin n), Reach (Cart G (CompleteGraph n)) D D' ∧
          mass G (fibre D r0) + total l (fun j => pairSum G (fibre D j)) ≤ mass G (fibre D' r0) ∧
          fibre D' iStar = fibre D iStar := by
      intro l; induction l with
      | nil => intro _ _ D; exact ⟨D, .refl D, by simp, rfl⟩
      | cons j rest ih =>
        intro hnd hall D; rw [List.nodup_cons] at hnd
        have hj := hall j (List.Mem.head rest)
        rcases reach_sweep_fibre G (CompleteGraph n) (i := j) (j := r0) hj.1 D with ⟨D1, hr1, hle0, hoth⟩
        rcases ih hnd.2 (fun x hx => hall x (List.Mem.tail j hx)) D1 with ⟨D2, hr2, hm2, hiS2⟩
        refine ⟨D2, reach_trans hr1 hr2, ?_, ?_⟩
        · have hm0 : mass G (fibre D r0) + pairSum G (fibre D j) ≤ mass G (fibre D1 r0) := by
            have := mass_mono G hle0; rw [mass_add] at this; exact this
          have hrest_eq : total rest (fun x => pairSum G (fibre D1 x)) =
              total rest (fun x => pairSum G (fibre D x)) := by
            apply total_congr; intro x hx
            have hxj : x ≠ j := fun h => hnd.1 (h ▸ hx)
            rw [hoth x hxj (hall x (List.Mem.tail j hx)).1]
          rw [hrest_eq] at hm2; simp only [total_cons]; omega
        · rw [hiS2, hoth iStar (Ne.symm hj.2) hiStar0]
    rcases hsweep_many sweepList hsw_nd hsw_all C with ⟨C1, hr1, hm1, hiS1⟩
    have h2p : 2 * p ≤ mass G (fibre C1 r0) + mass G (fibre C1 iStar) := by
      have hCsum := mass_cart_eq_sum_fibres G (CompleteGraph n) C
      rw [show (CompleteGraph n).verts = List.finRange n from rfl] at hCsum
      have hnd3 : (r0 :: iStar :: sweepList).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨fun h => ?_, fun h => (hsw_all iStar h).2 rfl, hsw_nd⟩
        rcases List.mem_cons.mp h with heq | hs
        · exact hiStar0 heq.symm
        · exact (hsw_all r0 hs).1 rfl
      have hiff3 : ∀ x : Fin n, x ∈ List.finRange n ↔ x ∈ r0 :: iStar :: sweepList := fun x => by
        simp only [List.mem_finRange, true_iff, List.mem_cons, sweepList, List.mem_filter, true_and, decide_eq_true_eq]
        by_cases h1 : x = r0
        · exact Or.inl h1
        · by_cases h2 : x = iStar; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨h1, h2⟩)
      have hperm := total_nodup_perm_eq (List.finRange n) (r0 :: iStar :: sweepList)
        (List.nodup_finRange n) hnd3 hiff3 (fun x => mass G (fibre C x))
      rw [hperm, total_cons, total_cons] at hCsum
      have hsw_len : sweepList.length + 2 = n := by
        have h1 := total_nodup_perm_eq (List.finRange n) (r0 :: iStar :: sweepList)
          (List.nodup_finRange n) hnd3 hiff3 (fun _ => 1)
        simp only [total_const, List.length_finRange, List.length_cons, Nat.mul_one] at h1; exact h1.symm
      have hsw_bound : total sweepList (fun j => mass G (fibre C j)) ≤
          total sweepList (fun j => pairSum G (fibre C j)) + sweepList.length * p := by
        have hle := total_le_total (xs := sweepList) (f := fun j => mass G (fibre C j))
          (g := fun j => pairSum G (fibre C j) + p) (fun j hj => by
            have h1 := hothers j (hsw_all j hj).1 (hsw_all j hj).2
            have h2 := mass_eq_two_pairSum_add_odd G (fibre C j)
            have h3 := ceilHalfMass_eq_pairSum_add_odd G (fibre C j); omega)
        rw [total_add, total_const] at hle; exact hle
      have hmul : n * p = sweepList.length * p + 2 * p :=
        (congrArg (· * p) hsw_len.symm).trans (Nat.add_mul sweepList.length 2 p)
      rw [hiS1]; omega
    let emb2 : Fin 2 → Fin n := fun b => if b = 0 then r0 else iStar
    let Csub : Board (V × Fin 2) := fun x => C1 (x.1, emb2 x.2)
    have hsub_mass : 2 * p ≤ mass (Cart G K2Graph) Csub := by
      rw [mass_cart_K2]
      have h0 : fibre Csub 0 = fibre C1 r0 := by funext v; simp [fibre, Csub, emb2]
      have h1 : fibre Csub 1 = fibre C1 iStar := by funext v; simp [fibre, Csub, emb2]
      rw [h0, h1]; exact h2p
    rcases hprism Csub hsub_mass with ⟨Esub, hrsub, hEsub⟩
    have hemb2_inj : ∀ b₁ b₂ : Fin 2, emb2 b₁ = emb2 b₂ → b₁ = b₂ := by
      intro b₁ b₂ h
      rcases fin2_cases b₁ with rfl | rfl <;> rcases fin2_cases b₂ with rfl | rfl
      · rfl
      · exact absurd (by simpa [emb2] using h.symm) hiStar0
      · exact absurd (by simpa [emb2] using h) hiStar0
      · rfl
    have hlift2 : ∀ {X Y : Board (V × Fin 2)}, Reach (Cart G K2Graph) X Y →
        ∀ D : Board (V × Fin n), (∀ v b, X (v, b) ≤ D (v, emb2 b)) →
        ∃ D' : Board (V × Fin n), Reach (Cart G (CompleteGraph n)) D D' ∧
          ∀ v b, Y (v, b) ≤ D' (v, emb2 b) := by
      intro X Y hXY; induction hXY with
      | refl => intro D hle; exact ⟨D, .refl D, hle⟩
      | @tail A B _ hs ih =>
        intro D hle; rcases ih D hle with ⟨DA, hrDA, hAle⟩
        rcases hs with ⟨⟨u, b₁⟩, ⟨v, b₂⟩, hadj, hge, hu, hv, hoth⟩
        have hadj' : (Cart G (CompleteGraph n)).adj (u, emb2 b₁) (v, emb2 b₂) := by
          rcases hadj with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
          · exact Or.inl ⟨rfl, fun h => h1 (hemb2_inj b₁ b₂ h)⟩
          · exact Or.inr ⟨rfl, h2⟩
        have hne' : (u, emb2 b₁) ≠ (v, emb2 b₂) := fun h => (Cart G (CompleteGraph n)).irrefl _ (h ▸ hadj')
        let DB : Board (V × Fin n) := fun x =>
          if x = (u, emb2 b₁) then DA (u, emb2 b₁) - 2 else if x = (v, emb2 b₂) then DA (v, emb2 b₂) + 1 else DA x
        have hge' := Nat.le_trans hge (hAle u b₁)
        have hst' : Step (Cart G (CompleteGraph n)) DA DB := by
          refine ⟨(u, emb2 b₁), (v, emb2 b₂), hadj', hge', ?_, ?_, ?_⟩
          · simp only [DB, ↓reduceIte]; omega
          · simp [DB, Ne.symm hne']
          · intro x h1 h2; simp [DB, h1, h2]
        refine ⟨DB, .tail hrDA hst', fun w q => ?_⟩
        dsimp only [DB]
        by_cases h1 : (w, emb2 q) = (u, emb2 b₁)
        · have hwu : w = u := congrArg Prod.fst h1
          have hqb : q = b₁ := hemb2_inj q b₁ (congrArg Prod.snd h1)
          subst hwu; subst hqb; simp only [↓reduceIte]; have := hAle w q; omega
        · by_cases h2 : (w, emb2 q) = (v, emb2 b₂)
          · have hwv : w = v := congrArg Prod.fst h2
            have hqb : q = b₂ := hemb2_inj q b₂ (congrArg Prod.snd h2)
            subst hwv; subst hqb; simp only [h1, ↓reduceIte]; have := hAle w q; omega
          · simp only [h1, h2, ↓reduceIte]
            have h1' : (w, q) ≠ (u, b₁) := fun h => h1 (by cases h; rfl)
            have h2' : (w, q) ≠ (v, b₂) := fun h => h2 (by cases h; rfl)
            rw [hoth (w, q) h1' h2']; exact hAle w q
    rcases hlift2 hrsub C1 (fun _ _ => Nat.le_refl _) with ⟨E, hrE, hEle⟩
    refine ⟨E, reach_trans hr1 hrE, ?_⟩
    have h0 := hEle a 0; simp only [emb2, ↓reduceIte] at h0; exact Nat.le_trans hEsub h0

/-! ### Rooted Odd-2PP Closure of Leaf-Rooted Claw `G □ K_{1,3}` -/

theorem thm_odd2pp_K13 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (a : V) (hodd : HasRootedOdd2PP G hconn a) :
    HasRootedUpper (Cart G (StarGraph 3)) (a, (1 : Fin 4)) 1 (5 * piRooted G hconn a 1) := by
  let p := piRooted G hconn a 1
  have hprism : HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p) :=
    (thm_pzl_hierarchy G hconn a p (Nat.le_refl _)).2.2.2
      ((thm_pzl_hierarchy G hconn a p (Nat.le_refl _)).2.2.1
        ((thm_pzl_hierarchy G hconn a p (Nat.le_refl _)).2.1 1
          ((thm_pzl_hierarchy G hconn a p (Nat.le_refl _)).1 hodd)))
  have hodd4 : HasRootedOddTPP G a p 4 := by
    have := thm_odd2pp_even_composition G hconn a hodd 2 (by omega)
    simpa using this
  have hP3 : ∀ (j : Fin 4), j = 2 ∨ j = 3 → ∀ D : Board (V × Fin 4),
      4 * p ≤ mass G (fibre D 1) + mass G (fibre D 0) + mass G (fibre D j) →
      Solves (Cart G (StarGraph 3)) D (a, 1) := by
    intro j hj D hDm
    have hj0 : j.val ≠ 0 := by rcases hj with rfl | rfl <;> decide
    have hj1 : j ≠ 1 := by rcases hj with rfl | rfl <;> decide
    by_cases hbig : 2 * p + 1 ≤ ceilHalfMass G (fibre D j)
    · have hthr : 4 * p + 1 ≤ mass G (fibre D j) + oddCount G (fibre D j) := by
        have := mass_add_odd_eq_two_ceilHalf G (fibre D j); omega
      rcases hodd4 (fibre D j) hthr with ⟨Ej, hrj, hEj⟩
      rcases reach_lift_fibre G (StarGraph 3) j hrj D rfl with ⟨D1, hr1, hD1j, _⟩
      have hge4 : 4 ≤ D1 (a, j) := by have := congrFun hD1j a; dsimp only [fibre] at this; omega
      have hadj_j0 : (Cart G (StarGraph 3)).adj (a, j) (a, (0 : Fin 4)) := Or.inl ⟨rfl, Or.inr ⟨rfl, hj0⟩⟩
      have hadj_01 : (Cart G (StarGraph 3)).adj (a, (0 : Fin 4)) (a, (1 : Fin 4)) := Or.inl ⟨rfl, Or.inl ⟨rfl, show (1 : Fin 4).val ≠ 0 by decide⟩⟩
      have hw : WalkLen (Cart G (StarGraph 3)) (a, j) (a, 1) 2 := .step hadj_j0 (.step hadj_01 (.refl _))
      rcases delivers_of_walkLen (Cart G (StarGraph 3)) hw (k := 1) (by omega) with ⟨E, hrE, hE⟩
      exact ⟨E, reach_trans hr1 hrE, hE⟩
    · rcases reach_sweep_fibre G (StarGraph 3) (i := j) (j := 0) (Or.inr ⟨rfl, hj0⟩) D
        with ⟨D1, hr1, hle0, hoth⟩
      have h1eq : fibre D1 1 = fibre D 1 := hoth 1 (Ne.symm hj1) (by decide)
      have h2p : 2 * p ≤ mass G (fibre D1 1) + mass G (fibre D1 0) := by
        have hm0 := mass_mono G hle0; rw [mass_add] at hm0
        have h1 := mass_eq_two_pairSum_add_odd G (fibre D j)
        have h2 := ceilHalfMass_eq_pairSum_add_odd G (fibre D j)
        have hpf : mass G (halfFloor (fibre D j)) = pairSum G (fibre D j) := rfl
        rw [h1eq]; omega
      let emb : Fin 2 → Fin 4 := fun b => if b = 0 then 1 else 0
      let Dsub : Board (V × Fin 2) := fun x => D1 (x.1, emb x.2)
      have hsub_m : 2 * p ≤ mass (Cart G K2Graph) Dsub := by
        rw [mass_cart_K2]
        have he0 : fibre Dsub 0 = fibre D1 1 := by funext v; simp [fibre, Dsub, emb]
        have he1 : fibre Dsub 1 = fibre D1 0 := by funext v; simp [fibre, Dsub, emb]
        rw [he0, he1]; exact h2p
      rcases hprism Dsub hsub_m with ⟨Esub, hrsub, hEsub⟩
      have hemb_inj : ∀ b₁ b₂ : Fin 2, emb b₁ = emb b₂ → b₁ = b₂ := by
        intro b₁ b₂ h; rcases fin2_cases b₁ with rfl | rfl <;> rcases fin2_cases b₂ with rfl | rfl
        · rfl
        · simp [emb] at h
        · simp [emb] at h
        · rfl
      have hlift : ∀ {X Y : Board (V × Fin 2)}, Reach (Cart G K2Graph) X Y →
          ∀ Z : Board (V × Fin 4), (∀ v b, X (v, b) ≤ Z (v, emb b)) →
          ∃ Z' : Board (V × Fin 4), Reach (Cart G (StarGraph 3)) Z Z' ∧
            ∀ v b, Y (v, b) ≤ Z' (v, emb b) := by
        intro X Y hXY; induction hXY with
        | refl => intro Z hle; exact ⟨Z, .refl Z, hle⟩
        | @tail A B _ hs ih =>
          intro Z hle; rcases ih Z hle with ⟨ZA, hrZA, hAle⟩
          rcases hs with ⟨⟨u, b₁⟩, ⟨v, b₂⟩, hadj, hge, hu, hv, hoth'⟩
          have hadj' : (Cart G (StarGraph 3)).adj (u, emb b₁) (v, emb b₂) := by
            rcases hadj with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
            · left; refine ⟨rfl, ?_⟩
              rcases fin2_cases b₁ with rfl | rfl <;> rcases fin2_cases b₂ with rfl | rfl
              · exact absurd rfl h1
              · exact Or.inr ⟨rfl, show (1 : Fin 4).val ≠ 0 by decide⟩
              · exact Or.inl ⟨rfl, show (1 : Fin 4).val ≠ 0 by decide⟩
              · exact absurd rfl h1
            · exact Or.inr ⟨rfl, h2⟩
          have hne' : (u, emb b₁) ≠ (v, emb b₂) := fun h => (Cart G (StarGraph 3)).irrefl _ (h ▸ hadj')
          let ZB : Board (V × Fin 4) := fun x =>
            if x = (u, emb b₁) then ZA (u, emb b₁) - 2 else if x = (v, emb b₂) then ZA (v, emb b₂) + 1 else ZA x
          have hge' := Nat.le_trans hge (hAle u b₁)
          have hst' : Step (Cart G (StarGraph 3)) ZA ZB := by
            refine ⟨(u, emb b₁), (v, emb b₂), hadj', hge', ?_, ?_, ?_⟩
            · simp only [ZB, ↓reduceIte]; omega
            · simp [ZB, Ne.symm hne']
            · intro x h1 h2; simp [ZB, h1, h2]
          refine ⟨ZB, .tail hrZA hst', fun w q => ?_⟩
          dsimp only [ZB]
          by_cases h1 : (w, emb q) = (u, emb b₁)
          · have hwu : w = u := congrArg Prod.fst h1
            have hqb : q = b₁ := hemb_inj q b₁ (congrArg Prod.snd h1)
            subst hwu; subst hqb; simp only [↓reduceIte]; have := hAle w q; omega
          · by_cases h2 : (w, emb q) = (v, emb b₂)
            · have hwv : w = v := congrArg Prod.fst h2
              have hqb : q = b₂ := hemb_inj q b₂ (congrArg Prod.snd h2)
              subst hwv; subst hqb; simp only [h1, ↓reduceIte]; have := hAle w q; omega
            · simp only [h1, h2, ↓reduceIte]
              have h1' : (w, q) ≠ (u, b₁) := fun h => h1 (by cases h; rfl)
              have h2' : (w, q) ≠ (v, b₂) := fun h => h2 (by cases h; rfl)
              rw [hoth' (w, q) h1' h2']; exact hAle w q
      rcases hlift hrsub D1 (fun _ _ => Nat.le_refl _) with ⟨E, hrE, hEle⟩
      refine ⟨E, reach_trans hr1 hrE, ?_⟩
      have := hEle a 0; simp [emb] at this; omega
  intro C hCm
  have hCsum : mass (Cart G (StarGraph 3)) C =
      mass G (fibre C 0) + mass G (fibre C 1) + mass G (fibre C 2) + mass G (fibre C 3) := by
    rw [mass_cart_eq_sum_fibres]
    change total (List.finRange 4) (fun w => mass G (fibre C w)) = _
    have hfr : List.finRange 4 = [(0 : Fin 4), 1, 2, 3] := by decide
    rw [hfr]; simp only [total_cons, total_nil]; omega
  by_cases hc2 : ceilHalfMass G (fibre C 2) ≤ p
  · rcases reach_sweep_fibre G (StarGraph 3) (i := (2 : Fin 4)) (j := 0) (Or.inr ⟨rfl, by decide⟩) C
      with ⟨C1, hr1, hle0, hoth⟩
    have hm1 : 4 * p ≤ mass G (fibre C1 1) + mass G (fibre C1 0) + mass G (fibre C1 3) := by
      have hm0 := mass_mono G hle0; rw [mass_add] at hm0
      have h1 := mass_eq_two_pairSum_add_odd G (fibre C 2)
      have h2 := ceilHalfMass_eq_pairSum_add_odd G (fibre C 2)
      have hpf : mass G (halfFloor (fibre C 2)) = pairSum G (fibre C 2) := rfl
      rw [hoth 1 (by decide) (by decide), hoth 3 (by decide) (by decide)]; omega
    rcases hP3 3 (Or.inr rfl) C1 hm1 with ⟨E, hrE, hE⟩
    exact ⟨E, reach_trans hr1 hrE, hE⟩
  · by_cases hc3 : ceilHalfMass G (fibre C 3) ≤ p
    · rcases reach_sweep_fibre G (StarGraph 3) (i := (3 : Fin 4)) (j := 0) (Or.inr ⟨rfl, by decide⟩) C
        with ⟨C1, hr1, hle0, hoth⟩
      have hm1 : 4 * p ≤ mass G (fibre C1 1) + mass G (fibre C1 0) + mass G (fibre C1 2) := by
        have hm0 := mass_mono G hle0; rw [mass_add] at hm0
        have h1 := mass_eq_two_pairSum_add_odd G (fibre C 3)
        have h2 := ceilHalfMass_eq_pairSum_add_odd G (fibre C 3)
        have hpf : mass G (halfFloor (fibre C 3)) = pairSum G (fibre C 3) := rfl
        rw [hoth 1 (by decide) (by decide), hoth 2 (by decide) (by decide)]; omega
      rcases hP3 2 (Or.inl rfl) C1 hm1 with ⟨E, hrE, hE⟩
      exact ⟨E, reach_trans hr1 hrE, hE⟩
    · rcases hodd (fibre C 2) ((odd2PP_threshold_iff G p _).mpr (by omega)) with ⟨E2, hr2, hE2⟩
      rcases hodd (fibre C 3) ((odd2PP_threshold_iff G p _).mpr (by omega)) with ⟨E3, hr3, hE3⟩
      rcases reach_lift_fibre G (StarGraph 3) 2 hr2 C rfl with ⟨C1, hrC1, hC1_2, hC1_oth⟩
      rcases reach_lift_fibre G (StarGraph 3) 3 hr3 C1 (hC1_oth 3 (by decide)) with ⟨C2, hrC2, hC2_3, hC2_oth⟩
      have hge2 : 2 ≤ C2 (a, 2) := by
        have := congrFun (hC2_oth 2 (by decide)) a; have := congrFun hC1_2 a; dsimp only [fibre] at *; omega
      have hge3 : 2 ≤ C2 (a, 3) := by have := congrFun hC2_3 a; dsimp only [fibre] at this; omega
      have hle_both : leBoard (addBoard (single (a, (2 : Fin 4)) 2) (single (a, (3 : Fin 4)) 2)) C2 := fun x => by
        unfold addBoard single
        by_cases h1 : x = (a, 2); subst h1; simp; omega
        by_cases h2 : x = (a, 3); subst h2; simp [h1]; omega; simp [h1, h2]
      have hadj20 : (Cart G (StarGraph 3)).adj (a, (2 : Fin 4)) (a, (0 : Fin 4)) := Or.inl ⟨rfl, Or.inr ⟨rfl, show (2 : Fin 4).val ≠ 0 by decide⟩⟩
      have hadj30 : (Cart G (StarGraph 3)).adj (a, (3 : Fin 4)) (a, (0 : Fin 4)) := Or.inl ⟨rfl, Or.inr ⟨rfl, show (3 : Fin 4).val ≠ 0 by decide⟩⟩
      have hadj01 : (Cart G (StarGraph 3)).adj (a, (0 : Fin 4)) (a, (1 : Fin 4)) := Or.inl ⟨rfl, Or.inl ⟨rfl, show (1 : Fin 4).val ≠ 0 by decide⟩⟩
      have hcomb : Reach (Cart G (StarGraph 3))
          (addBoard (single (a, (2 : Fin 4)) 2) (single (a, (3 : Fin 4)) 2))
          (single (a, (1 : Fin 4)) 1) := by
        have h2eq : addBoard (single (a, (0 : Fin 4)) 1) (single (a, (0 : Fin 4)) 1) = single (a, (0 : Fin 4)) 2 := by
          funext x; unfold addBoard single; split <;> omega
        exact reach_trans (h2eq ▸ reach_add _ (reach_edge_push _ hadj20 1) (reach_edge_push _ hadj30 1))
          (reach_edge_push _ hadj01 1)
      rcases reach_mono _ hle_both hcomb with ⟨E, hrE, hE⟩
      exact ⟨E, reach_trans (reach_trans hrC1 hrC2) hrE, by have := hE (a, 1); simp [single] at this; exact this⟩

/-! ### Exact Single-Graph Signed-Transfer Prism Duality -/

theorem thm_signed_transfer_duality {V : Type} [DecidableEq V] (G : Graph V) (a : V)
    (C : Board (V × Fin 2)) :
    Solves (Cart G K2Graph) C (a, 0) ↔
    ∃ zPlus zMinus : Board V,
      (∀ v, zPlus v = 0 ∨ zMinus v = 0) ∧
      CoversDist G (addBoard (fibre C 1) zMinus) (fun v => 2 * zPlus v) ∧
      CoversDist G (addBoard (fibre C 0) zPlus) (addBoard (fun v => 2 * zMinus v) (single a 1)) := by
  have hsum_cart : ∀ f : (V × Fin 2) → Nat,
      total (Cart G K2Graph).verts f =
      total G.verts (fun v => f (v, 0)) + total G.verts (fun v => f (v, 1)) := fun f => by
    have h := mass_cart_K2 G f; exact h
  rw [solves_iff_delivers_one, delivers_iff_coversDist_single, coversDist_iff_flowCovers]
  constructor
  · rintro ⟨y, hadj, hbal⟩
    let rPlus : Board V := fun v => y (v, 1) (v, 0)
    let rMinus : Board V := fun v => y (v, 0) (v, 1)
    let zPlus : Board V := fun v => rPlus v - rMinus v
    let zMinus : Board V := fun v => rMinus v - rPlus v
    refine ⟨zPlus, zMinus, fun v => by dsimp only [zPlus, zMinus]; omega, ?_, ?_⟩
    · rw [coversDist_iff_flowCovers]
      refine ⟨fun u v => y (u, 1) (v, 1), ?_, fun v => ?_⟩
      · intro u v hpos
        rcases hadj (u, 1) (v, 1) hpos with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd rfl h
        · exact h
      · have hb := hbal (v, 1); rw [hsum_cart, hsum_cart] at hb
        have hcross_out : total G.verts (fun w => y (v, 1) (w, 0)) = rPlus v := by
          have hc : total G.verts (fun w => y (v, 1) (w, 0)) =
              total G.verts (fun w => if w = v then rPlus v else 0) := by
            apply total_congr; intro w _
            by_cases hwv : w = v
            · subst hwv; simp [rPlus]
            · simp only [hwv, ↓reduceIte]
              by_cases hpos : 0 < y (v, 1) (w, 0)
              · rcases hadj (v, 1) (w, 0) hpos with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1.symm hwv
                · cases h2
              · omega
          rw [hc, total_ite_eq G.nodup (G.complete v)]
        have hcross_in : total G.verts (fun u => y (u, 0) (v, 1)) = rMinus v := by
          have hc : total G.verts (fun u => y (u, 0) (v, 1)) =
              total G.verts (fun u => if u = v then rMinus v else 0) := by
            apply total_congr; intro u _
            by_cases huv : u = v
            · subst huv; simp [rMinus]
            · simp only [huv, ↓reduceIte]
              by_cases hpos : 0 < y (u, 0) (v, 1)
              · rcases hadj (u, 0) (v, 1) hpos with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 huv
                · cases h2
              · omega
          rw [hc, total_ite_eq G.nodup (G.complete v)]
        rw [hcross_out, hcross_in] at hb; dsimp only [addBoard, fibre, zPlus, zMinus, rPlus, rMinus] at hb ⊢; omega
    · rw [coversDist_iff_flowCovers]
      refine ⟨fun u v => y (u, 0) (v, 0), ?_, fun v => ?_⟩
      · intro u v hpos
        rcases hadj (u, 0) (v, 0) hpos with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd rfl h
        · exact h
      · have hb := hbal (v, 0); rw [hsum_cart, hsum_cart] at hb
        have hcross_out : total G.verts (fun w => y (v, 0) (w, 1)) = rMinus v := by
          have hc : total G.verts (fun w => y (v, 0) (w, 1)) =
              total G.verts (fun w => if w = v then rMinus v else 0) := by
            apply total_congr; intro w _
            by_cases hwv : w = v
            · subst hwv; simp [rMinus]
            · simp only [hwv, ↓reduceIte]
              by_cases hpos : 0 < y (v, 0) (w, 1)
              · rcases hadj (v, 0) (w, 1) hpos with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1.symm hwv
                · cases h2
              · omega
          rw [hc, total_ite_eq G.nodup (G.complete v)]
        have hcross_in : total G.verts (fun u => y (u, 1) (v, 0)) = rPlus v := by
          have hc : total G.verts (fun u => y (u, 1) (v, 0)) =
              total G.verts (fun u => if u = v then rPlus v else 0) := by
            apply total_congr; intro u _
            by_cases huv : u = v
            · subst huv; simp [rPlus]
            · simp only [huv, ↓reduceIte]
              by_cases hpos : 0 < y (u, 1) (v, 0)
              · rcases hadj (u, 1) (v, 0) hpos with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 huv
                · cases h2
              · omega
          rw [hc, total_ite_eq G.nodup (G.complete v)]
        rw [hcross_out, hcross_in] at hb
        have hsing : single (a, (0 : Fin 2)) 1 (v, 0) = single a 1 v := by
          unfold single; by_cases h : v = a <;> simp [h]
        rw [hsing] at hb; dsimp only [addBoard, fibre, zPlus, zMinus, rPlus, rMinus] at hb ⊢; omega
  · rintro ⟨zPlus, zMinus, _, hc1, hc0⟩
    rw [coversDist_iff_flowCovers] at hc1 hc0
    rcases hc1 with ⟨y1, hadj1, hbal1⟩
    rcases hc0 with ⟨y0, hadj0, hbal0⟩
    let y : (V × Fin 2) → (V × Fin 2) → Nat := fun p q =>
      if p.2 = 0 ∧ q.2 = 0 then y0 p.1 q.1
      else if p.2 = 1 ∧ q.2 = 1 then y1 p.1 q.1
      else if p.2 = 1 ∧ q.2 = 0 ∧ p.1 = q.1 then zPlus p.1
      else if p.2 = 0 ∧ q.2 = 1 ∧ p.1 = q.1 then zMinus p.1
      else 0
    refine ⟨y, ?_, ?_⟩
    · intro ⟨u, i⟩ ⟨v, j⟩ hpos; dsimp only [y] at hpos
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp at hpos; exact Or.inr ⟨rfl, hadj0 u v hpos⟩
      · by_cases huv : u = v
        · subst huv; exact Or.inl ⟨rfl, show (0 : Fin 2) ≠ 1 by decide⟩
        · simp [huv] at hpos
      · by_cases huv : u = v
        · subst huv; exact Or.inl ⟨rfl, show (1 : Fin 2) ≠ 0 by decide⟩
        · simp [huv] at hpos
      · simp at hpos; exact Or.inr ⟨rfl, hadj1 u v hpos⟩
    · intro ⟨v, i⟩; rw [hsum_cart, hsum_cart]
      rcases fin2_cases i with rfl | rfl
      · have ho0 : total G.verts (fun w => y (v, 0) (w, 0)) = total G.verts (fun w => y0 v w) :=
          total_congr (fun w _ => by simp [y])
        have ho1 : total G.verts (fun w => y (v, 0) (w, 1)) = zMinus v := by
          have hc : total G.verts (fun w => y (v, 0) (w, 1)) =
              total G.verts (fun w => if w = v then zMinus v else 0) :=
            total_congr (fun w _ => by by_cases h : w = v <;> simp [y, h, Ne.symm])
          rw [hc, total_ite_eq G.nodup (G.complete v)]
        have hi0 : total G.verts (fun u => y (u, 0) (v, 0)) = total G.verts (fun u => y0 u v) :=
          total_congr (fun u _ => by simp [y])
        have hi1 : total G.verts (fun u => y (u, 1) (v, 0)) = zPlus v := by
          have hc : total G.verts (fun u => y (u, 1) (v, 0)) =
              total G.verts (fun u => if u = v then zPlus v else 0) :=
            total_congr (fun u _ => by by_cases h : u = v <;> simp [y, h])
          rw [hc, total_ite_eq G.nodup (G.complete v)]
        rw [ho0, ho1, hi0, hi1]
        have hsing : single (a, (0 : Fin 2)) 1 (v, 0) = single a 1 v := by
          unfold single; by_cases h : v = a <;> simp [h]
        rw [hsing]; have hb := hbal0 v; dsimp only [addBoard, fibre] at hb ⊢; omega
      · have ho0 : total G.verts (fun w => y (v, 1) (w, 0)) = zPlus v := by
          have hc : total G.verts (fun w => y (v, 1) (w, 0)) =
              total G.verts (fun w => if w = v then zPlus v else 0) :=
            total_congr (fun w _ => by by_cases h : w = v <;> simp [y, h, Ne.symm])
          rw [hc, total_ite_eq G.nodup (G.complete v)]
        have ho1 : total G.verts (fun w => y (v, 1) (w, 1)) = total G.verts (fun w => y1 v w) :=
          total_congr (fun w _ => by simp [y])
        have hi0 : total G.verts (fun u => y (u, 0) (v, 1)) = zMinus v := by
          have hc : total G.verts (fun u => y (u, 0) (v, 1)) =
              total G.verts (fun u => if u = v then zMinus v else 0) :=
            total_congr (fun u _ => by by_cases h : u = v <;> simp [y, h])
          rw [hc, total_ite_eq G.nodup (G.complete v)]
        have hi1 : total G.verts (fun u => y (u, 1) (v, 1)) = total G.verts (fun u => y1 u v) :=
          total_congr (fun u _ => by simp [y])
        rw [ho0, ho1, hi0, hi1]
        have hsing : single (a, (0 : Fin 2)) 1 (v, 1) = 0 := by unfold single; simp
        rw [hsing]; have hb := hbal1 v; dsimp only [addBoard, fibre] at hb ⊢; omega

/-! ## 6. Sharpness: Literal `L13_Graph` Five-Nonneighbor Odd-2PP Failure -/

def l13AdjBool (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 6)) ||
  (a == 1 && b == 2) ||
  (a == 2 && (b == 3 || b == 5 || b == 7)) ||
  (a == 3 && (b == 4 || b == 6)) ||
  (a == 4 && (b == 5 || b == 6 || b == 7)) ||
  (a == 5 && b == 6) ||
  (a == 6 && b == 7)

def L13_Graph : Graph (Fin 8) where
  verts := List.finRange 8
  nodup := List.nodup_finRange 8
  complete := fun v => List.mem_finRange v
  adj := fun u v => l13AdjBool u v = true
  irrefl := fun v => by revert v; decide
  symm := by
    have hall : ∀ u v : Fin 8, l13AdjBool u v = l13AdjBool v u := by decide
    intro u v h; rw [hall]; exact h

instance (u v : Fin 8) : Decidable (L13_Graph.adj u v) :=
  inferInstanceAs (Decidable (l13AdjBool u v = true))

theorem L13_Graph_order : L13_Graph.order = 8 := by decide

theorem L13_Graph_edge_count :
    total L13_Graph.verts (fun u => total L13_Graph.verts (fun v => if l13AdjBool u v then 1 else 0)) = 26 := by
  decide

theorem L13_Graph_nonneighbors_root1 :
    (L13_Graph.verts.filter (fun v => decide (v ≠ 1 ∧ ¬ l13AdjBool v 1))).length = 5 := by
  decide

theorem L13_Graph_connected : Connected L13_Graph := by
  intro u v
  have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  have h1 : ∀ x : Fin 8, ∃ d, WalkLen L13_Graph x 1 d := fun x => by
    rcases hfin8 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, .step (by decide) (.refl _)⟩
    · exact ⟨0, .refl _⟩
    · exact ⟨1, .step (by decide) (.refl _)⟩
    · exact ⟨2, .step (v := 2) (by decide) (.step (by decide) (.refl _))⟩
    · exact ⟨3, .step (v := 3) (by decide) (.step (v := 2) (by decide) (.step (by decide) (.refl _)))⟩
    · exact ⟨2, .step (v := 2) (by decide) (.step (by decide) (.refl _))⟩
    · exact ⟨2, .step (v := 0) (by decide) (.step (by decide) (.refl _))⟩
    · exact ⟨2, .step (v := 2) (by decide) (.step (by decide) (.refl _))⟩
  rcases h1 u with ⟨d1, hw1⟩
  rcases h1 v with ⟨d2, hw2⟩
  exact ⟨d1 + d2, walkLen_trans hw1 (walkLen_symm hw2)⟩

private theorem l13_mass_eq (B : Board (Fin 8)) :
    mass L13_Graph B = B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 := by
  unfold mass; change total (List.finRange 8) B = _
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hfr]; simp only [total_cons, total_nil]; omega

private theorem l13_root1_arith (b0 b2 b3 b4 b5 b6 b7 : Nat)
    (hsum : 8 ≤ b0 + b2 + b3 + b4 + b5 + b6 + b7)
    (hb0 : b0 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 3) (hb5 : b5 ≤ 3) (hb6 : b6 ≤ 3) (hb7 : b7 ≤ 3) (hb4 : b4 ≤ 7)
    (h32 : 2 ≤ b3 → b2 = 0) (h52 : 2 ≤ b5 → b2 = 0) (h72 : 2 ≤ b7 → b2 = 0) (h60 : 2 ≤ b6 → b0 = 0)
    (h35 : 2 ≤ b3 → b5 ≤ 1) (h37 : 2 ≤ b3 → b7 ≤ 1) (h57 : 2 ≤ b5 → b7 ≤ 1)
    (h4w0 : 4 ≤ b4 → b0 = 0) (h4w2 : 4 ≤ b4 → b2 = 0)
    (h4c3 : 2 ≤ b4 → 1 ≤ b2 → b3 = 0) (h4c5 : 2 ≤ b4 → 1 ≤ b2 → b5 = 0) (h4c7 : 2 ≤ b4 → 1 ≤ b2 → b7 = 0)
    (h4c6 : 2 ≤ b4 → 1 ≤ b0 → b6 = 0)
    (h6c3 : 2 ≤ b6 → 1 ≤ b2 → b3 = 0) (h6c5 : 2 ≤ b6 → 1 ≤ b2 → b5 = 0) (h6c7 : 2 ≤ b6 → 1 ≤ b2 → b7 = 0)
    (h06_3 : 1 ≤ b0 → 1 ≤ b6 → b3 ≤ 1) (h06_5 : 1 ≤ b0 → 1 ≤ b6 → b5 ≤ 1)
    (h06_7 : 1 ≤ b0 → 1 ≤ b6 → b7 ≤ 1) (h06_4 : 1 ≤ b0 → 1 ≤ b6 → b4 ≤ 1)
    (h04_3 : 1 ≤ b0 → 2 ≤ b4 → b3 ≤ 1) (h04_5 : 1 ≤ b0 → 2 ≤ b4 → b5 ≤ 1) (h04_7 : 1 ≤ b0 → 2 ≤ b4 → b7 ≤ 1)
    (h246 : 1 ≤ b2 → 2 ≤ b6 → b4 ≤ 1)
    (h46_3 : 6 ≤ b4 → b3 = 0) (h46_5 : 6 ≤ b4 → b5 = 0) (h46_6 : 6 ≤ b4 → b6 = 0) (h46_7 : 6 ≤ b4 → b7 = 0)
    (h44_3 : 4 ≤ b4 → b3 ≤ 1) (h44_5 : 4 ≤ b4 → b5 ≤ 1) (h44_6 : 4 ≤ b4 → b6 ≤ 1) (h44_7 : 4 ≤ b4 → b7 ≤ 1)
    (h44_35 : 4 ≤ b4 → 1 ≤ b3 → b5 = 0) (h44_37 : 4 ≤ b4 → 1 ≤ b3 → b7 = 0) (h44_57 : 4 ≤ b4 → 1 ≤ b5 → b7 = 0)
    (h42_3 : 2 ≤ b4 → b3 ≤ 2) (h42_5 : 2 ≤ b4 → b5 ≤ 2) (h42_6 : 2 ≤ b4 → b6 ≤ 2) (h42_7 : 2 ≤ b4 → b7 ≤ 2)
    (h62_3 : 2 ≤ b6 → b3 ≤ 2) (h62_5 : 2 ≤ b6 → b5 ≤ 2) (h62_7 : 2 ≤ b6 → b7 ≤ 2)
    (h32_6 : 2 ≤ b3 → b6 ≤ 2) (h52_6 : 2 ≤ b5 → b6 ≤ 2) (h72_6 : 2 ≤ b7 → b6 ≤ 2)
    (h42_35 : 2 ≤ b4 → 2 ≤ b3 → b5 = 0) (h42_37 : 2 ≤ b4 → 2 ≤ b3 → b7 = 0)
    (h42_53 : 2 ≤ b4 → 2 ≤ b5 → b3 = 0) (h42_57 : 2 ≤ b4 → 2 ≤ b5 → b7 = 0)
    (h42_73 : 2 ≤ b4 → 2 ≤ b7 → b3 = 0) (h42_75 : 2 ≤ b4 → 2 ≤ b7 → b5 = 0)
    (h62_35 : 2 ≤ b6 → 2 ≤ b3 → b5 = 0) (h62_37 : 2 ≤ b6 → 2 ≤ b3 → b7 = 0)
    (h62_53 : 2 ≤ b6 → 2 ≤ b5 → b3 = 0) (h62_57 : 2 ≤ b6 → 2 ≤ b5 → b7 = 0)
    (h62_73 : 2 ≤ b6 → 2 ≤ b7 → b3 = 0) (h62_75 : 2 ≤ b6 → 2 ≤ b7 → b5 = 0)
    (h46_11_35 : 2 ≤ b4 → 2 ≤ b6 → 1 ≤ b3 → b5 = 0)
    (h46_11_37 : 2 ≤ b4 → 2 ≤ b6 → 1 ≤ b3 → b7 = 0)
    (h46_11_57 : 2 ≤ b4 → 2 ≤ b6 → 1 ≤ b5 → b7 = 0) : False := by
  by_cases h0 : b0 = 1
  · have h6le : b6 ≤ 1 := by by_cases h : 2 ≤ b6; have := h60 h; omega; omega
    have h4le3 : b4 ≤ 3 := by by_cases h : 4 ≤ b4; have := h4w0 h; omega; omega
    by_cases h2 : b2 = 1
    · have h3le : b3 ≤ 1 := by by_cases h : 2 ≤ b3; have := h32 h; omega; omega
      have h5le : b5 ≤ 1 := by by_cases h : 2 ≤ b5; have := h52 h; omega; omega
      have h7le : b7 ≤ 1 := by by_cases h : 2 ≤ b7; have := h72 h; omega; omega
      by_cases h4g : 2 ≤ b4
      · have := h4c3 h4g (by omega); have := h4c5 h4g (by omega)
        have := h4c7 h4g (by omega); have := h4c6 h4g (by omega); omega
      · omega
    · by_cases h6 : b6 = 1
      · have := h06_3 (by omega) (by omega); have := h06_5 (by omega) (by omega)
        have := h06_7 (by omega) (by omega); have := h06_4 (by omega) (by omega); omega
      · by_cases h4g : 2 ≤ b4
        · have := h04_3 (by omega) h4g; have := h04_5 (by omega) h4g; have := h04_7 (by omega) h4g; omega
        · by_cases h3g : 2 ≤ b3
          · have := h35 h3g; have := h37 h3g; omega
          · by_cases h5g : 2 ≤ b5
            · have := h57 h5g; omega
            · omega
  · by_cases h2 : b2 = 1
    · have h3le : b3 ≤ 1 := by by_cases h : 2 ≤ b3; have := h32 h; omega; omega
      have h5le : b5 ≤ 1 := by by_cases h : 2 ≤ b5; have := h52 h; omega; omega
      have h7le : b7 ≤ 1 := by by_cases h : 2 ≤ b7; have := h72 h; omega; omega
      have h4le3 : b4 ≤ 3 := by by_cases h : 4 ≤ b4; have := h4w2 h; omega; omega
      by_cases h6g : 2 ≤ b6
      · have := h6c3 h6g (by omega); have := h6c5 h6g (by omega)
        have := h6c7 h6g (by omega); have := h246 (by omega) h6g; omega
      · by_cases h4g : 2 ≤ b4
        · have := h4c3 h4g (by omega); have := h4c5 h4g (by omega); have := h4c7 h4g (by omega); omega
        · omega
    · by_cases h4g6 : 6 ≤ b4
      · have := h46_3 h4g6; have := h46_5 h4g6; have := h46_6 h4g6; have := h46_7 h4g6; omega
      · by_cases h4g4 : 4 ≤ b4
        · have := h44_3 h4g4; have := h44_5 h4g4; have := h44_6 h4g4; have := h44_7 h4g4
          by_cases h3p : 1 ≤ b3
          · have := h44_35 h4g4 h3p; have := h44_37 h4g4 h3p; omega
          · by_cases h5p : 1 ≤ b5
            · have := h44_57 h4g4 h5p; omega
            · omega
        · by_cases h4g2 : 2 ≤ b4
          · have := h42_3 h4g2; have := h42_5 h4g2; have := h42_6 h4g2; have := h42_7 h4g2
            by_cases h3g : 2 ≤ b3
            · have := h42_35 h4g2 h3g; have := h42_37 h4g2 h3g; omega
            · by_cases h5g : 2 ≤ b5
              · have := h42_53 h4g2 h5g; have := h42_57 h4g2 h5g; omega
              · by_cases h7g : 2 ≤ b7
                · have := h42_73 h4g2 h7g; have := h42_75 h4g2 h7g; omega
                · by_cases h6g : 2 ≤ b6
                  · by_cases h3p : 1 ≤ b3
                    · have := h46_11_35 h4g2 h6g h3p; have := h46_11_37 h4g2 h6g h3p; omega
                    · by_cases h5p : 1 ≤ b5
                      · have := h46_11_57 h4g2 h6g h5p; omega
                      · omega
                  · omega
          · by_cases h6g : 2 ≤ b6
            · have := h62_3 h6g; have := h62_5 h6g; have := h62_7 h6g
              by_cases h3g : 2 ≤ b3
              · have := h32_6 h3g; have := h62_35 h6g h3g; have := h62_37 h6g h3g; omega
              · by_cases h5g : 2 ≤ b5
                · have := h52_6 h5g; have := h62_53 h6g h5g; have := h62_57 h6g h5g; omega
                · by_cases h7g : 2 ≤ b7
                  · have := h72_6 h7g; have := h62_73 h6g h7g; have := h62_75 h6g h7g; omega
                  · omega
            · by_cases h3g : 2 ≤ b3
              · have := h35 h3g; have := h37 h3g; omega
              · by_cases h5g : 2 ≤ b5
                · have := h57 h5g; omega
                · omega

/-- Pure-Lean analytic proof of `HasExactRootedPrice L13_Graph 1 1 8` (fast, zero enumeration!). -/
theorem L13_Graph_root1_price : HasExactRootedPrice L13_Graph 1 1 8 := by
  refine ⟨?_, ?_⟩
  · intro B hBm
    rw [l13_mass_eq] at hBm
    apply Classical.byContradiction; intro hns
    have win_edge : ∀ u : Fin 8, L13_Graph.adj u 1 → B u ≤ 1 := fun u hadj => by
      by_cases h : B u ≤ 1; exact h
      exact absurd (delivers_of_walkLen L13_Graph (.step hadj (.refl 1)) (by omega)) hns
    have win_2path : ∀ u w : Fin 8, L13_Graph.adj u w → L13_Graph.adj w 1 →
        B u ≤ 3 ∧ (2 ≤ B u → B w = 0) := fun u w huw hw1 => by
      have hne : u ≠ w := fun h => L13_Graph.irrefl u (h ▸ huw)
      refine ⟨?_, ?_⟩
      · by_cases h : B u ≤ 3; exact h
        exact absurd (delivers_of_walkLen L13_Graph (.step huw (.step hw1 (.refl 1))) (by omega)) hns
      · intro hBu; by_cases h0 : B w = 0; exact h0
        have hle : leBoard (addBoard (single u 2) (single w 1)) B := fun x => by
          unfold addBoard single; by_cases hx1 : x = u; subst hx1; simp [hne]; omega
          by_cases hx2 : x = w; subst hx2; simp [hx1]; omega; simp [hx1, hx2]
        have hr1 : Reach L13_Graph (addBoard (single u 2) (single w 1)) (single w 2) := by
          have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext x; unfold addBoard single; split <;> omega
          rw [← heq]; exact reach_add_right L13_Graph (single w 1) (reach_edge_push L13_Graph huw 1)
        exact absurd (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans hr1 (reach_edge_push L13_Graph hw1 1), by simp [single]⟩) hns
    have win_3chain : ∀ x u w : Fin 8, x ≠ u → u ≠ w → x ≠ w →
        L13_Graph.adj x u → L13_Graph.adj u w → L13_Graph.adj w 1 →
        2 ≤ B x → 1 ≤ B u → 1 ≤ B w → False := fun x u w hxu huw hxw h1 h2 h3 hBx hBu hBw => by
      have hle : leBoard (addBoard (single x 2) (addBoard (single u 1) (single w 1))) B := fun v => by
        unfold addBoard single
        by_cases hvx : v = x; subst hvx; simp [hxu, hxw]; omega
        by_cases hvu : v = u; subst hvu; simp [hvx, huw]; omega
        by_cases hvw : v = w; subst hvw; simp [hvx, hvu]; omega; simp [hvx, hvu, hvw]
      have hr1 : Reach L13_Graph (addBoard (single x 2) (addBoard (single u 1) (single w 1))) (addBoard (single u 2) (single w 1)) := by
        have heq : addBoard (single u 1) (addBoard (single u 1) (single w 1)) = addBoard (single u 2) (single w 1) := by
          funext v; unfold addBoard single; by_cases hv : v = u <;> simp [hv] <;> omega
        rw [← heq]; exact reach_add_right L13_Graph _ (reach_edge_push L13_Graph h1 1)
      have hr2 : Reach L13_Graph (addBoard (single u 2) (single w 1)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext v; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right L13_Graph _ (reach_edge_push L13_Graph h2 1)
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans (reach_trans hr1 hr2) (reach_edge_push L13_Graph h3 1), by simp [single]⟩)
    have win_2merge : ∀ x y w : Fin 8, x ≠ y →
        L13_Graph.adj x w → L13_Graph.adj y w → L13_Graph.adj w 1 →
        2 ≤ B x → 2 ≤ B y → False := fun x y w hxy hx hy hw hBx hBy => by
      have hle : leBoard (addBoard (single x 2) (single y 2)) B := fun v => by
        unfold addBoard single
        by_cases hvx : v = x; subst hvx; simp [hxy]; omega
        by_cases hvy : v = y; subst hvy; simp [hvx]; omega; simp [hvx, hvy]
      have hr1 : Reach L13_Graph (addBoard (single x 2) (single y 2)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext v; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add L13_Graph (reach_edge_push L13_Graph hx 1) (reach_edge_push L13_Graph hy 1)
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans hr1 (reach_edge_push L13_Graph hw 1), by simp [single]⟩)
    have win_3merge : ∀ x y u w : Fin 8, x ≠ y → L13_Graph.adj x u → L13_Graph.adj y u →
        L13_Graph.adj u w → L13_Graph.adj w 1 → 2 ≤ B x → 2 ≤ B y → 1 ≤ B w → False :=
      fun x y u w hxy hxu hyu huw hw1 hBx hBy hBw => by
      have hxw : x ≠ w := fun h => by subst h; exact hns (delivers_of_walkLen L13_Graph (.step hw1 (.refl 1)) (by omega))
      have hyw : y ≠ w := fun h => by subst h; exact hns (delivers_of_walkLen L13_Graph (.step hw1 (.refl 1)) (by omega))
      have hle : leBoard (addBoard (addBoard (single x 2) (single y 2)) (single w 1)) B := fun v => by
        unfold addBoard single
        by_cases hvx : v = x; subst hvx; simp [hxy, hxw]; omega
        by_cases hvy : v = y; subst hvy; simp [hvx, hyw]; omega
        by_cases hvw : v = w; subst hvw; simp [hvx, hvy]; omega; simp [hvx, hvy, hvw]
      have hr1 : Reach L13_Graph (addBoard (single x 2) (single y 2)) (single u 2) := by
        have heq : addBoard (single u 1) (single u 1) = single u 2 := by funext v; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add L13_Graph (reach_edge_push L13_Graph hxu 1) (reach_edge_push L13_Graph hyu 1)
      have hr2 : Reach L13_Graph (addBoard (single u 2) (single w 1)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext v; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right L13_Graph _ (reach_edge_push L13_Graph huw 1)
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans (reach_trans (reach_add_right L13_Graph _ hr1) hr2) (reach_edge_push L13_Graph hw1 1), by simp [single]⟩)
    have win_4w : ∀ u w : Fin 8, L13_Graph.adj 4 u → L13_Graph.adj u w → L13_Graph.adj w 1 →
        4 ≤ B 4 → 1 ≤ B w → False := fun u w h4u huw hw1 hB4 hBw => by
      have h4w : (4 : Fin 8) ≠ w := fun h => by subst h; exact hns (delivers_of_walkLen L13_Graph (.step hw1 (.refl 1)) (by omega))
      have hle : leBoard (addBoard (single 4 4) (single w 1)) B := fun v => by
        unfold addBoard single
        by_cases hv4 : v = 4; subst hv4; simp [h4w]; omega
        by_cases hvw : v = w; subst hvw; simp [hv4]; omega; simp [hv4, hvw]
      have hr1 : Reach L13_Graph (single 4 4) (single u 2) := reach_edge_push L13_Graph h4u 2
      have hr2 : Reach L13_Graph (addBoard (single u 2) (single w 1)) (single w 2) := by
        have heq : addBoard (single w 1) (single w 1) = single w 2 := by funext v; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right L13_Graph _ (reach_edge_push L13_Graph huw 1)
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans (reach_trans (reach_add_right L13_Graph _ hr1) hr2) (reach_edge_push L13_Graph hw1 1), by simp [single]⟩)
    have win_6_1 : ∀ u w : Fin 8, L13_Graph.adj 4 u → L13_Graph.adj u w → L13_Graph.adj w 1 →
        6 ≤ B 4 → 1 ≤ B u → False := fun u w h4u huw hw1 h4 hBu => by
      have hne : (4 : Fin 8) ≠ u := fun h => L13_Graph.irrefl 4 (h ▸ h4u)
      have hle : leBoard (addBoard (single 4 6) (single u 1)) B := fun v => by
        unfold addBoard single
        by_cases hv4 : v = 4; subst hv4; simp [hne]; omega
        by_cases hvu : v = u; subst hvu; simp [hv4]; omega; simp [hv4, hvu]
      have hr1 : Reach L13_Graph (addBoard (single 4 6) (single u 1)) (single u 4) := by
        have heq : addBoard (single u 3) (single u 1) = single u 4 := by funext v; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right L13_Graph _ (reach_edge_push L13_Graph h4u 3)
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans hr1 (reach_trans (reach_edge_push L13_Graph huw 2) (reach_edge_push L13_Graph hw1 1)), by simp [single]⟩)
    have win_4_2 : ∀ u w : Fin 8, L13_Graph.adj 4 u → L13_Graph.adj u w → L13_Graph.adj w 1 →
        4 ≤ B 4 → 2 ≤ B u → False := fun u w h4u huw hw1 h4 hBu => by
      have hne : (4 : Fin 8) ≠ u := fun h => L13_Graph.irrefl 4 (h ▸ h4u)
      have hle : leBoard (addBoard (single 4 4) (single u 2)) B := fun v => by
        unfold addBoard single
        by_cases hv4 : v = 4; subst hv4; simp [hne]; omega
        by_cases hvu : v = u; subst hvu; simp [hv4]; omega; simp [hv4, hvu]
      have hr1 : Reach L13_Graph (addBoard (single 4 4) (single u 2)) (single u 4) := by
        have heq : addBoard (single u 2) (single u 2) = single u 4 := by funext v; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right L13_Graph _ (reach_edge_push L13_Graph h4u 2)
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans hr1 (reach_trans (reach_edge_push L13_Graph huw 2) (reach_edge_push L13_Graph hw1 1)), by simp [single]⟩)
    have win_4_11 : ∀ u v : Fin 8, u ≠ v → L13_Graph.adj 4 u → L13_Graph.adj 4 v →
        L13_Graph.adj u 2 → L13_Graph.adj v 2 → 4 ≤ B 4 → 1 ≤ B u → 1 ≤ B v → False :=
      fun u v huv h4u h4v hu2 hv2 h4 hBu hBv => by
      have h4u_ne : (4 : Fin 8) ≠ u := fun h => L13_Graph.irrefl 4 (h ▸ h4u)
      have h4v_ne : (4 : Fin 8) ≠ v := fun h => L13_Graph.irrefl 4 (h ▸ h4v)
      have hle : leBoard (addBoard (addBoard (single 4 2) (single u 1)) (addBoard (single 4 2) (single v 1))) B := fun x => by
        unfold addBoard single
        by_cases hx4 : x = 4; subst hx4; simp [h4u_ne, h4v_ne]; omega
        by_cases hxu : x = u; subst hxu; simp [hx4, huv]; omega
        by_cases hxv : x = v; subst hxv; simp [hx4, hxu]; omega; simp [hx4, hxu, hxv]
      have ha : Reach L13_Graph (addBoard (single 4 2) (single u 1)) (single 2 1) := by
        have heq : addBoard (single u 1) (single u 1) = single u 2 := by funext x; unfold addBoard single; split <;> omega
        exact reach_trans (heq ▸ reach_add_right L13_Graph _ (reach_edge_push L13_Graph h4u 1)) (reach_edge_push L13_Graph hu2 1)
      have hb : Reach L13_Graph (addBoard (single 4 2) (single v 1)) (single 2 1) := by
        have heq : addBoard (single v 1) (single v 1) = single v 2 := by funext x; unfold addBoard single; split <;> omega
        exact reach_trans (heq ▸ reach_add_right L13_Graph _ (reach_edge_push L13_Graph h4v 1)) (reach_edge_push L13_Graph hv2 1)
      have heq2 : addBoard (single 2 1) (single 2 1) = single (2 : Fin 8) 2 := by funext x; unfold addBoard single; split <;> omega
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans (heq2 ▸ reach_add L13_Graph ha hb) (reach_edge_push L13_Graph (by decide : L13_Graph.adj 2 1) 1), by simp [single]⟩)
    have win_2_3 : ∀ x u w : Fin 8, x ≠ u → L13_Graph.adj x u → L13_Graph.adj u w → L13_Graph.adj w 1 →
        2 ≤ B x → 3 ≤ B u → False := fun x u w hxu ha hb hc hBx hBu => by
      have hle : leBoard (addBoard (single x 2) (single u 3)) B := fun v => by
        unfold addBoard single
        by_cases hvx : v = x; subst hvx; simp [hxu]; omega
        by_cases hvu : v = u; subst hvu; simp [hvx]; omega; simp [hvx, hvu]
      have hr1 : Reach L13_Graph (addBoard (single x 2) (single u 3)) (single u 4) := by
        have heq : addBoard (single u 1) (single u 3) = single u 4 := by funext v; unfold addBoard single; split <;> omega
        rw [← heq]; exact reach_add_right L13_Graph _ (reach_edge_push L13_Graph ha 1)
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans hr1 (reach_trans (reach_edge_push L13_Graph hb 2) (reach_edge_push L13_Graph hc 1)), by simp [single]⟩)
    have win_2_2_1 : ∀ x u v : Fin 8, x ≠ u → x ≠ v → u ≠ v →
        L13_Graph.adj x v → L13_Graph.adj u 2 → L13_Graph.adj v 2 →
        2 ≤ B x → 2 ≤ B u → 1 ≤ B v → False := fun x u v hxu hxv huv hxvA hu2 hv2 hBx hBu hBv => by
      have hle : leBoard (addBoard (single u 2) (addBoard (single x 2) (single v 1))) B := fun z => by
        unfold addBoard single
        by_cases hzu : z = u; subst hzu; simp [Ne.symm hxu, huv]; omega
        by_cases hzx : z = x; subst hzx; simp [hzu, hxv]; omega
        by_cases hzv : z = v; subst hzv; simp [hzu, hzx]; omega; simp [hzu, hzx, hzv]
      have hr_v : Reach L13_Graph (addBoard (single x 2) (single v 1)) (single 2 1) := by
        have heq : addBoard (single v 1) (single v 1) = single v 2 := by funext z; unfold addBoard single; split <;> omega
        exact reach_trans (heq ▸ reach_add_right L13_Graph _ (reach_edge_push L13_Graph hxvA 1)) (reach_edge_push L13_Graph hv2 1)
      have heq2 : addBoard (single 2 1) (single 2 1) = single (2 : Fin 8) 2 := by funext z; unfold addBoard single; split <;> omega
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans (heq2 ▸ reach_add L13_Graph (reach_edge_push L13_Graph hu2 1) hr_v) (reach_edge_push L13_Graph (by decide : L13_Graph.adj 2 1) 1), by simp [single]⟩)
    have win_46_11 : ∀ u v : Fin 8, u ≠ v → L13_Graph.adj 4 u → L13_Graph.adj 6 v →
        L13_Graph.adj u 2 → L13_Graph.adj v 2 → 2 ≤ B 4 → 2 ≤ B 6 → 1 ≤ B u → 1 ≤ B v → False :=
      fun u v huv h4u h6v hu2 hv2 h4 h6 hBu hBv => by
      have h46 : (4 : Fin 8) ≠ 6 := by decide
      have h4u_ne : (4 : Fin 8) ≠ u := fun h => L13_Graph.irrefl 4 (h ▸ h4u)
      have h6v_ne : (6 : Fin 8) ≠ v := fun h => L13_Graph.irrefl 6 (h ▸ h6v)
      have h4v_ne : (4 : Fin 8) ≠ v := fun h => by subst h; exact absurd hv2 (by decide)
      have h6u_ne : (6 : Fin 8) ≠ u := fun h => by subst h; exact absurd hu2 (by decide)
      have hle : leBoard (addBoard (addBoard (single 4 2) (single u 1)) (addBoard (single 6 2) (single v 1))) B := fun z => by
        unfold addBoard single
        by_cases hz4 : z = 4; subst hz4; simp [h4u_ne, h46, h4v_ne]; omega
        by_cases hzu : z = u; subst hzu; simp [hz4, Ne.symm h6u_ne, huv]; omega
        by_cases hz6 : z = 6; subst hz6; simp [hz4, hzu, h6v_ne]; omega
        by_cases hzv : z = v; subst hzv; simp [hz4, hzu, hz6]; omega; simp [hz4, hzu, hz6, hzv]
      have ha : Reach L13_Graph (addBoard (single 4 2) (single u 1)) (single 2 1) := by
        have heq : addBoard (single u 1) (single u 1) = single u 2 := by funext z; unfold addBoard single; split <;> omega
        exact reach_trans (heq ▸ reach_add_right L13_Graph _ (reach_edge_push L13_Graph h4u 1)) (reach_edge_push L13_Graph hu2 1)
      have hb : Reach L13_Graph (addBoard (single 6 2) (single v 1)) (single 2 1) := by
        have heq : addBoard (single v 1) (single v 1) = single v 2 := by funext z; unfold addBoard single; split <;> omega
        exact reach_trans (heq ▸ reach_add_right L13_Graph _ (reach_edge_push L13_Graph h6v 1)) (reach_edge_push L13_Graph hv2 1)
      have heq2 : addBoard (single 2 1) (single 2 1) = single (2 : Fin 8) 2 := by funext z; unfold addBoard single; split <;> omega
      exact hns (delivers_mono L13_Graph hle ⟨single 1 1, reach_trans (heq2 ▸ reach_add L13_Graph ha hb) (reach_edge_push L13_Graph (by decide : L13_Graph.adj 2 1) 1), by simp [single]⟩)
    have hB1 : B 1 = 0 := by by_cases h : B 1 = 0; exact h; exact absurd ⟨B, .refl B, by omega⟩ hns
    have hB0 : B 0 ≤ 1 := win_edge 0 (by decide)
    have hB2 : B 2 ≤ 1 := win_edge 2 (by decide)
    have hB3 := win_2path 3 2 (by decide) (by decide)
    have hB5 := win_2path 5 2 (by decide) (by decide)
    have hB7 := win_2path 7 2 (by decide) (by decide)
    have hB6 := win_2path 6 0 (by decide) (by decide)
    have hB4 : B 4 ≤ 7 := by
      by_cases h : B 4 ≤ 7; exact h
      have hw : WalkLen L13_Graph 4 1 3 :=
        .step (v := 3) (by decide) (.step (v := 2) (by decide) (.step (by decide) (.refl 1)))
      exact absurd (delivers_of_walkLen L13_Graph hw (by omega)) hns
    exact l13_root1_arith (B 0) (B 2) (B 3) (B 4) (B 5) (B 6) (B 7) (by omega)
      hB0 hB2 hB3.1 hB5.1 hB6.1 hB7.1 hB4 hB3.2 hB5.2 hB7.2 hB6.2
      (fun h3 => by by_cases h : B 5 ≤ 1; exact h; exact False.elim (win_2merge 3 5 2 (by decide) (by decide) (by decide) (by decide) h3 (by omega)))
      (fun h3 => by by_cases h : B 7 ≤ 1; exact h; exact False.elim (win_2merge 3 7 2 (by decide) (by decide) (by decide) (by decide) h3 (by omega)))
      (fun h5 => by by_cases h : B 7 ≤ 1; exact h; exact False.elim (win_2merge 5 7 2 (by decide) (by decide) (by decide) (by decide) h5 (by omega)))
      (fun h4 => by by_cases h : B 0 = 0; exact h; exact False.elim (win_4w 6 0 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 2 = 0; exact h; exact False.elim (win_4w 3 2 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 h2 => by by_cases h : B 3 = 0; exact h; exact False.elim (win_3chain 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 (by omega) h2))
      (fun h4 h2 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_3chain 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 (by omega) h2))
      (fun h4 h2 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_3chain 4 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 (by omega) h2))
      (fun h4 h0 => by by_cases h : B 6 = 0; exact h; exact False.elim (win_3chain 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 (by omega) h0))
      (fun h6 h2 => by by_cases h : B 3 = 0; exact h; exact False.elim (win_3chain 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 (by omega) h2))
      (fun h6 h2 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_3chain 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 (by omega) h2))
      (fun h6 h2 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_3chain 6 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 (by omega) h2))
      (fun h0 h6 => by by_cases h : B 3 ≤ 1; exact h; exact False.elim (win_3chain 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h6 h0))
      (fun h0 h6 => by by_cases h : B 5 ≤ 1; exact h; exact False.elim (win_3chain 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h6 h0))
      (fun h0 h6 => by by_cases h : B 7 ≤ 1; exact h; exact False.elim (win_3chain 7 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h6 h0))
      (fun h0 h6 => by by_cases h : B 4 ≤ 1; exact h; exact False.elim (win_3chain 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h6 h0))
      (fun h0 h4 => by by_cases h : B 3 ≤ 1; exact h; exact False.elim (win_3merge 4 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) h4 (by omega) h0))
      (fun h0 h4 => by by_cases h : B 5 ≤ 1; exact h; exact False.elim (win_3merge 4 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) h4 (by omega) h0))
      (fun h0 h4 => by by_cases h : B 7 ≤ 1; exact h; exact False.elim (win_3merge 4 7 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) h4 (by omega) h0))
      (fun h2 h6 => by by_cases h : B 4 ≤ 1; exact h; exact False.elim (win_3merge 4 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h6 h2))
      (fun h4 => by by_cases h : B 3 = 0; exact h; exact False.elim (win_6_1 3 2 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_6_1 5 2 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 6 = 0; exact h; exact False.elim (win_6_1 6 0 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_6_1 7 2 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 3 ≤ 1; exact h; exact False.elim (win_4_2 3 2 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 5 ≤ 1; exact h; exact False.elim (win_4_2 5 2 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 6 ≤ 1; exact h; exact False.elim (win_4_2 6 0 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 7 ≤ 1; exact h; exact False.elim (win_4_2 7 2 (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 h3 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_4_11 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) h4 h3 (by omega)))
      (fun h4 h3 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_4_11 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) h4 h3 (by omega)))
      (fun h4 h5 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_4_11 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) h4 h5 (by omega)))
      (fun h4 => by by_cases h : B 3 ≤ 2; exact h; exact False.elim (win_2_3 4 3 2 (by decide) (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 5 ≤ 2; exact h; exact False.elim (win_2_3 4 5 2 (by decide) (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 6 ≤ 2; exact h; exact False.elim (win_2_3 4 6 0 (by decide) (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h4 => by by_cases h : B 7 ≤ 2; exact h; exact False.elim (win_2_3 4 7 2 (by decide) (by decide) (by decide) (by decide) h4 (by omega)))
      (fun h6 => by by_cases h : B 3 ≤ 2; exact h; exact False.elim (win_2_3 6 3 2 (by decide) (by decide) (by decide) (by decide) h6 (by omega)))
      (fun h6 => by by_cases h : B 5 ≤ 2; exact h; exact False.elim (win_2_3 6 5 2 (by decide) (by decide) (by decide) (by decide) h6 (by omega)))
      (fun h6 => by by_cases h : B 7 ≤ 2; exact h; exact False.elim (win_2_3 6 7 2 (by decide) (by decide) (by decide) (by decide) h6 (by omega)))
      (fun h3 => by by_cases h : B 6 ≤ 2; exact h; exact False.elim (win_2_3 3 6 0 (by decide) (by decide) (by decide) (by decide) h3 (by omega)))
      (fun h5 => by by_cases h : B 6 ≤ 2; exact h; exact False.elim (win_2_3 5 6 0 (by decide) (by decide) (by decide) (by decide) h5 (by omega)))
      (fun h7 => by by_cases h : B 6 ≤ 2; exact h; exact False.elim (win_2_3 7 6 0 (by decide) (by decide) (by decide) (by decide) h7 (by omega)))
      (fun h4 h3 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_2_2_1 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 h3 (by omega)))
      (fun h4 h3 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_2_2_1 4 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 h3 (by omega)))
      (fun h4 h5 => by by_cases h : B 3 = 0; exact h; exact False.elim (win_2_2_1 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 h5 (by omega)))
      (fun h4 h5 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_2_2_1 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 h5 (by omega)))
      (fun h4 h7 => by by_cases h : B 3 = 0; exact h; exact False.elim (win_2_2_1 4 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 h7 (by omega)))
      (fun h4 h7 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_2_2_1 4 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 h7 (by omega)))
      (fun h6 h3 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_2_2_1 6 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h3 (by omega)))
      (fun h6 h3 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_2_2_1 6 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h3 (by omega)))
      (fun h6 h5 => by by_cases h : B 3 = 0; exact h; exact False.elim (win_2_2_1 6 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h5 (by omega)))
      (fun h6 h5 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_2_2_1 6 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h5 (by omega)))
      (fun h6 h7 => by by_cases h : B 3 = 0; exact h; exact False.elim (win_2_2_1 6 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h7 (by omega)))
      (fun h6 h7 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_2_2_1 6 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h7 (by omega)))
      (fun h4 h6 h3 => by by_cases h : B 5 = 0; exact h; exact False.elim (win_46_11 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) h4 h6 h3 (by omega)))
      (fun h4 h6 h3 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_46_11 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) h4 h6 h3 (by omega)))
      (fun h4 h6 h5 => by by_cases h : B 7 = 0; exact h; exact False.elim (win_46_11 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) h4 h6 h5 (by omega)))
  · intro _
    let B : Board (Fin 8) := fun v => if v = 1 then 0 else 1
    refine ⟨B, by rw [l13_mass_eq]; decide, ?_⟩
    rintro ⟨E, hr, hE⟩
    have hstay : ∀ {X : Board (Fin 8)}, Reach L13_Graph B X → X = B := by
      intro X h; induction h with
      | refl => rfl
      | tail _ hs ih =>
        subst ih; rcases hs with ⟨u, _, _, hge, _, _, _⟩
        dsimp only [B] at hge; split at hge <;> omega
    rw [hstay hr] at hE; simp [B] at hE

def L13_C2 : Board (Fin 8)
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 9 | 5 => 1 | 6 => 1 | 7 => 1

/-- **Weighted Flow Slack Identity:** for any vertex weight `w : V → Nat` satisfying the
2-for-1 pebbling inequality `w v ≤ 2 * w u` along every edge `(u, v)`, any reachable
pebbling flow `y` from `B` to `E` obeys exact conservation of weighted mass plus edge slack
`(2 * w u - w v) * y u v`. -/
theorem flow_weighted_identity {V : Type} [DecidableEq V] (G : Graph V)
    {B E : Board V} {y : V → V → Nat}
    (hadj : ∀ u v, 0 < y u v → G.adj u v)
    (hbal : ∀ v, E v + 2 * total G.verts (fun w => y v w) = B v + total G.verts (fun u => y u v))
    (w : V → Nat) (hw : ∀ u v, G.adj u v → w v ≤ 2 * w u) :
    total G.verts (fun v => w v * E v) +
      total G.verts (fun u => total G.verts (fun v => (2 * w u - w v) * y u v)) =
    total G.verts (fun v => w v * B v) := by
  have hswap : ∀ (l₁ l₂ : List V) (f : V → V → Nat),
      total l₁ (fun a => total l₂ (fun b => f a b)) =
      total l₂ (fun b => total l₁ (fun a => f a b)) := by
    intro l₁; induction l₁ with
    | nil => intro l₂ f; simp [total_zero_of_all_zero]
    | cons x rs ih =>
      intro l₂ f; rw [total_cons, ih l₂ f]
      have hcongr : total l₂ (fun b => f x b + total rs (fun a => f a b)) =
          total l₂ (fun b => f x b) + total l₂ (fun b => total rs (fun a => f a b)) := total_add _ _ _
      rw [← hcongr]; exact total_congr (fun b _ => by rw [total_cons])
  have hsum : total G.verts (fun v => w v * E v + w v * (2 * total G.verts (fun u => y v u))) =
      total G.verts (fun v => w v * B v + w v * total G.verts (fun u => y u v)) := by
    apply total_congr; intro v _
    rw [← Nat.mul_add, hbal v, Nat.mul_add]
  rw [total_add, total_add] at hsum
  have hout : total G.verts (fun v => w v * (2 * total G.verts (fun u => y v u))) =
      total G.verts (fun u => total G.verts (fun v => (2 * w u - w v) * y u v)) +
      total G.verts (fun u => total G.verts (fun v => w v * y u v)) := by
    rw [← total_add]
    apply total_congr; intro u _
    rw [← Nat.mul_assoc, Nat.mul_comm (w u) 2, ← total_scale_left, ← total_add]
    apply total_congr; intro v _
    by_cases hy : y u v = 0
    · simp [hy]
    · have hle := hw u v (hadj u v (by omega))
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have hin : total G.verts (fun v => w v * total G.verts (fun u => y u v)) =
      total G.verts (fun u => total G.verts (fun v => w v * y u v)) := by
    have h1 : total G.verts (fun v => w v * total G.verts (fun u => y u v)) =
        total G.verts (fun v => total G.verts (fun u => w v * y u v)) :=
      total_congr (fun v _ => (total_scale_left _ _ _).symm)
    rw [h1, hswap]
  rw [hout, hin] at hsum; omega

/-- **Five-Nonneighbor Odd-2PP Failure on `L13_Graph` at root `1`.** -/
theorem thm_L13_five_nonneighbor_failure :
    mass L13_Graph L13_C2 = 13 ∧
    oddCount L13_Graph L13_C2 = 5 ∧
    supportSize L13_Graph L13_C2 = 5 ∧
    ¬ Delivers L13_Graph L13_C2 1 2 ∧
    ¬ HasRootedOdd2PP L13_Graph L13_Graph_connected 1 ∧
    ¬ HasRooted2PP L13_Graph L13_Graph_connected 1 := by
  have hm : mass L13_Graph L13_C2 = 13 := by decide
  have ho : oddCount L13_Graph L13_C2 = 5 := by decide
  have hs : supportSize L13_Graph L13_C2 = 5 := by decide
  have hfail : ¬ Delivers L13_Graph L13_C2 1 2 := by
    rintro ⟨E, hr, hE1⟩
    rcases reach_exists_flow L13_Graph hr with ⟨y, hadj, hbal⟩
    let w : Fin 8 → Nat
      | 0 => 4 | 1 => 8 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2
    have hw : ∀ u v : Fin 8, L13_Graph.adj u v → w v ≤ 2 * w u := by decide
    have hid := flow_weighted_identity L13_Graph hadj hbal w hw
    have hfr : L13_Graph.verts = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    have hRHS : total L13_Graph.verts (fun v => w v * L13_C2 v) = 17 := by decide
    rw [hRHS] at hid
    have hEv : total L13_Graph.verts (fun v => w v * E v) =
        4 * E 0 + 8 * E 1 + 4 * E 2 + 2 * E 3 + E 4 + 2 * E 5 + 2 * E 6 + 2 * E 7 := by
      rw [hfr]; simp only [total_cons, total_nil, w]; omega
    have hslack_le : total L13_Graph.verts (fun u => total L13_Graph.verts (fun v => (2 * w u - w v) * y u v)) ≤ 1 := by
      omega
    have hE_tight : E 0 = 0 ∧ E 2 = 0 ∧ E 3 = 0 ∧ E 4 ≤ 1 ∧ E 5 = 0 ∧ E 6 = 0 ∧ E 7 = 0 := by omega
    have hslack_pt : ∀ u v : Fin 8, (2 * w u - w v) * y u v ≤ 1 := fun u v => by
      have h1 : (2 * w u - w v) * y u v ≤ total L13_Graph.verts (fun v' => (2 * w u - w v') * y u v') :=
        le_total_of_mem (f := fun v' => (2 * w u - w v') * y u v') (L13_Graph.complete v)
      have h2 : total L13_Graph.verts (fun v' => (2 * w u - w v') * y u v') ≤
          total L13_Graph.verts (fun u' => total L13_Graph.verts (fun v' => (2 * w u' - w v') * y u' v')) :=
        le_total_of_mem (f := fun u' => total L13_Graph.verts (fun v' => (2 * w u' - w v') * y u' v')) (L13_Graph.complete u)
      omega
    have hy0 : ∀ u v : Fin 8, (¬ L13_Graph.adj u v ∨ 2 ≤ 2 * w u - w v) → y u v = 0 := fun u v h => by
      rcases h with hna | hge
      · by_cases h0 : y u v = 0; exact h0; exact absurd (hadj u v (by omega)) hna
      · have hle := hslack_pt u v
        by_cases h0 : y u v = 0; exact h0
        have : 2 * 1 ≤ (2 * w u - w v) * y u v := Nat.mul_le_mul hge (by omega)
        omega
    -- Only zero-slack edges `(4→3,5,6,7)`, `(3,5,7→2)`, `(6→0)`, `(0,2→1)` can carry flow!
    have hbal_eval : ∀ v : Fin 8,
        E v + 2 * (y v 0 + y v 1 + y v 2 + y v 3 + y v 4 + y v 5 + y v 6 + y v 7) =
        L13_C2 v + (y 0 v + y 1 v + y 2 v + y 3 v + y 4 v + y 5 v + y 6 v + y 7 v) := fun v => by
      have h := hbal v; rw [hfr] at h; simp only [total_cons, total_nil] at h; omega
    have hzero_pair : ∀ u v : Fin 8,
        (u, v) ≠ (4, 3) → (u, v) ≠ (4, 5) → (u, v) ≠ (4, 6) → (u, v) ≠ (4, 7) →
        (u, v) ≠ (3, 2) → (u, v) ≠ (5, 2) → (u, v) ≠ (7, 2) → (u, v) ≠ (6, 0) →
        (u, v) ≠ (0, 1) → (u, v) ≠ (2, 1) → y u v = 0 := by
      have hcond : ∀ u v : Fin 8,
          (u, v) ≠ (4, 3) → (u, v) ≠ (4, 5) → (u, v) ≠ (4, 6) → (u, v) ≠ (4, 7) →
          (u, v) ≠ (3, 2) → (u, v) ≠ (5, 2) → (u, v) ≠ (7, 2) → (u, v) ≠ (6, 0) →
          (u, v) ≠ (0, 1) → (u, v) ≠ (2, 1) → ¬ L13_Graph.adj u v ∨ 2 ≤ 2 * w u - w v := by decide
      intro u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact hy0 u v (hcond u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    have h4 : E 4 + 2 * (y 4 3 + y 4 5 + y 4 6 + y 4 7) = 9 := by
      have hb := hbal_eval 4; dsimp only [L13_C2] at hb
      have hz := fun u v => hzero_pair u v
      simp only [hz 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        Nat.add_zero, Nat.zero_add] at hb; exact hb
    have h3 : 2 * y 3 2 = 1 + y 4 3 := by
      have hb := hbal_eval 3; dsimp only [L13_C2] at hb; rw [hE_tight.2.2.1] at hb
      have hz := fun u v => hzero_pair u v
      simp only [hz 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        Nat.add_zero, Nat.zero_add] at hb; exact hb
    have h5 : 2 * y 5 2 = 1 + y 4 5 := by
      have hb := hbal_eval 5; dsimp only [L13_C2] at hb; rw [hE_tight.2.2.2.2.1] at hb
      have hz := fun u v => hzero_pair u v
      simp only [hz 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        Nat.add_zero, Nat.zero_add] at hb; exact hb
    have h6 : 2 * y 6 0 = 1 + y 4 6 := by
      have hb := hbal_eval 6; dsimp only [L13_C2] at hb; rw [hE_tight.2.2.2.2.2.1] at hb
      have hz := fun u v => hzero_pair u v
      simp only [hz 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        Nat.add_zero, Nat.zero_add] at hb; exact hb
    have h7 : 2 * y 7 2 = 1 + y 4 7 := by
      have hb := hbal_eval 7; dsimp only [L13_C2] at hb; rw [hE_tight.2.2.2.2.2.2] at hb
      have hz := fun u v => hzero_pair u v
      simp only [hz 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        Nat.add_zero, Nat.zero_add] at hb; exact hb
    have h0 : 2 * y 0 1 = y 6 0 := by
      have hb := hbal_eval 0; dsimp only [L13_C2] at hb; rw [hE_tight.1] at hb
      have hz := fun u v => hzero_pair u v
      simp only [hz 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hz 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        Nat.add_zero, Nat.zero_add] at hb; exact hb
    omega
  have hpi : piRooted L13_Graph L13_Graph_connected 1 1 = 8 :=
    exactRootedPrice_unique (piRooted_spec L13_Graph L13_Graph_connected 1 1) L13_Graph_root1_price
  have hnodd : ¬ HasRootedOdd2PP L13_Graph L13_Graph_connected 1 := fun h =>
    hfail (h L13_C2 (by rw [hpi, hm, ho]; omega))
  have hn2pp : ¬ HasRooted2PP L13_Graph L13_Graph_connected 1 := fun h =>
    hnodd (rooted2PP_imp_rootedOdd2PP L13_Graph L13_Graph_connected 1 h)
  exact ⟨hm, ho, hs, hfail, hnodd, hn2pp⟩

end GraphPebbling.PaperD
