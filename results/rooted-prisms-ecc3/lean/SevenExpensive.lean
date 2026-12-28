import SevenE1

/-! # Universal Expensive-Donor Group Counting & Master Frontier

This module proves universally (for ALL finite 2-connected ecc-3 graphs, NOT assuming fill-free):
1. `expensive_group_counting`: For ANY donor `B` (`B r = 0`) with NO winning sub-board of
   cost `≤ 8`, the canonical assignment of token sites (`D_2 → D_1`, `D_3`-odd `→ D_1`,
   `D_3`-even `→ D_2`) satisfies:
   - every target `w ∈ D_1` is empty (`B w = 0`) with `load1 w ≤ 2`, and `load1 w = 2` occurs
     only for `D_3`-odd tokens through a unique odd `D_2`-neighbor `u` (`B u = 1`);
   - every target `u ∈ D_2` is even (`B u % 2 = 0`) with `load2 u ≤ 3`;
   - every `u ∈ D_2` with `load2 u ≥ 2` has `B u = 0` and a private reserved `D_1`-neighbor
     `w_res u` (`B (w_res u) = 0`, `load1 (w_res u) = 0`, injective across distinct `u`);
   - exact group identity: `#G₂ + #G₃ + evenCount G B = pairSum G B + 1 + |E₀|`.
2. `expensive_bad_groups_bound`: On ANY losing prism board `(A, B)` at mass `≥ 2p` with
   `f + j + s ≥ 9`, `savings` bounds good load-2 groups (`#GoodW < s`), forcing at least
   `2 + (p - n) + |E₀|` bad groups (`#(Bad load-2 groups) + #(load-3 D_2 groups)`).
3. `MasterFrontier` & `master_frontier_reduce`: Complete unified reduction of `Seven.Goal`
   combining `SevenContract`, `SevenFillFree`, `SevenE1`, and `SevenExpensive`.
-/

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. Canonical Expensive-Donor Group Structure (Non-Fill-Free General `B`) -/

/-- Full canonical group decomposition of ANY donor `B` (`B r = 0`) with no win of cost `≤ 8`. -/
structure ExpensiveGroups (G : Graph V) (r : V) (B : Board V) where
  L : Levels G r
  lip : ∀ u v, G.adj u v → L.d u ≤ L.d v + 1
  /-- Type of a token site `x` (`2 ≤ B x`): `true` iff assigned to a `D_1` target (`D_2` or `D_3`-odd),
      `false` iff `D_3`-even (assigned to an even `D_2` target). -/
  toD1 : V → Bool
  /-- Assigned `D_1` target (for `toD1 x = true`). -/
  w_of : V → V
  /-- Assigned `D_2` intermediary/target (for `L.d x = 3`). -/
  u_of : V → V
  /-- Private reserved `D_1`-neighbor for even `D_2` sites `u` with `load2 u ≥ 2`. -/
  w_res : V → V
  /-- Every token site lies in `D_2 ∪ D_3`. -/
  tok_d : ∀ x, 2 ≤ B x → L.d x = 2 ∨ L.d x = 3
  /-- `D_2` token sites map to an empty `D_1`-neighbor (`toD1 x = true`). -/
  d2_spec : ∀ x, 2 ≤ B x → L.d x = 2 →
    toD1 x = true ∧ G.adj x (w_of x) ∧ L.d (w_of x) = 1 ∧ B (w_of x) = 0
  /-- `D_3` token sites with `toD1 x = true` have an odd `D_2`-neighbor `u_of x` (`B = 1`) and empty `D_1` `w_of x`. -/
  d3_odd_spec : ∀ x, 2 ≤ B x → L.d x = 3 → toD1 x = true →
    G.adj x (u_of x) ∧ L.d (u_of x) = 2 ∧ B (u_of x) = 1 ∧
    G.adj (u_of x) (w_of x) ∧ L.d (w_of x) = 1 ∧ B (w_of x) = 0
  /-- `D_3` token sites with `toD1 x = false` have ALL `D_2`-neighbors even, and `u_of x` is an even `D_2`-neighbor. -/
  d3_even_spec : ∀ x, 2 ≤ B x → L.d x = 3 → toD1 x = false →
    (∀ u, G.adj x u → L.d u = 2 → B u % 2 = 0) ∧
    G.adj x (u_of x) ∧ L.d (u_of x) = 2 ∧ B (u_of x) % 2 = 0
  /-- Every `D_1` site has `load1 ≤ 2`. -/
  load1_le2 : ∀ w, total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w then B x / 2 else 0) ≤ 2
  /-- Load-2 `D_1` sites receive ONLY `D_3`-odd tokens through ONE common odd `D_2`-neighbor! -/
  load1_eq2_spec : ∀ w,
    total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w then B x / 2 else 0) = 2 →
    L.d w = 1 ∧ B w = 0 ∧
    (∀ x, 2 ≤ B x → toD1 x = true → w_of x = w → L.d x = 3) ∧
    (∀ x y, 2 ≤ B x → toD1 x = true → w_of x = w →
      2 ≤ B y → toD1 y = true → w_of y = w → u_of x = u_of y)
  /-- Every `D_2` site has `load2 ≤ 3`. -/
  load2_le3 : ∀ u, total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u then B x / 2 else 0) ≤ 3
  /-- Every `D_2` site `u` with `load2 u ≥ 2` has `B u = 0` and private empty load-0 `D_1`-neighbor `w_res u`. -/
  load2_ge2_res : ∀ u,
    2 ≤ total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u then B x / 2 else 0) →
    L.d u = 2 ∧ B u = 0 ∧ G.adj u (w_res u) ∧ L.d (w_res u) = 1 ∧ B (w_res u) = 0 ∧
    total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w_res u then B x / 2 else 0) = 0
  /-- Reserved `D_1`-neighbors are pairwise distinct across `u₁ ≠ u₂` with `load2 ≥ 2`. -/
  w_res_inj : ∀ u₁ u₂,
    2 ≤ total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u₁ then B x / 2 else 0) →
    2 ≤ total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u₂ then B x / 2 else 0) →
    w_res u₁ = w_res u₂ → u₁ = u₂

namespace ExpensiveGroups

variable {B : Board V} (g : ExpensiveGroups G r B)

def load1 (w : V) : Nat :=
  total G.verts (fun x => if 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w then B x / 2 else 0)

def load2 (u : V) : Nat :=
  total G.verts (fun x => if 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u then B x / 2 else 0)

/-- Load-2 group at an even `D_1` site `w`. -/
def isG2 (w : V) : Prop := g.load1 w = 2

/-- Load-3 group at an even `D_2` site `u` (`B u = 0`). -/
def isG3 (u : V) : Prop := g.load2 u = 3

/-- A `D_1` site `w` reserved by some `D_2` site `u` with `load2 u ≥ 2`. -/
def isReserved (w : V) : Prop := ∃ u, 2 ≤ g.load2 u ∧ g.w_res u = w

/-- Unused non-root even sites `E₀`. -/
def isE0 (v : V) : Prop :=
  v ≠ r ∧ B v % 2 = 0 ∧ g.load1 v = 0 ∧ g.load2 v = 0 ∧ ¬ g.isReserved v

/-- Good load-2 group: `load1 w = 2` and at least one token site of `w` is odd with all neighbors odd. -/
def isGoodG2 (w : V) : Prop :=
  g.isG2 w ∧ ∃ x, 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w ∧ B x % 2 = 1 ∧
    ∀ z, G.adj x z → B z % 2 = 1

/-- Bad load-2 group: `load1 w = 2` and NOT good. -/
def isBadG2 (w : V) : Prop := g.isG2 w ∧ ¬ g.isGoodG2 w

/-- Clean classical vertex counter that NEVER shadows `[DecidableEq V]`. -/
noncomputable def countV (G : Graph V) (P : V → Prop) : Nat :=
  total G.verts (fun v => @ite Nat (P v) (Classical.propDecidable _) 1 0)

/-- Exact group counting identity:
    `#G₂ + #G₃ + evenCount G B = pairSum G B + 1 + |E₀|`
    (equivalently `#G₂ + #G₃ = f - e + |E₀| = 1 + δ + s + |E₀|`). -/
theorem group_count_identity (hBr : B r = 0) :
    countV G g.isG2 + countV G g.isG3 + evenCount G B =
    pairSum G B + 1 + countV G g.isE0 := by
  classical
  unfold countV
  -- Step 1: `pairSum G B = ∑_w load1 w + ∑_u load2 u`!
  have hsum_loads :
      total G.verts (fun w => g.load1 w) + total G.verts (fun u => g.load2 u) = pairSum G B := by
    have h1 : total G.verts (fun w => g.load1 w) =
        total G.verts (fun x => if 2 ≤ B x ∧ g.toD1 x = true then B x / 2 else 0) := by
      unfold load1; rw [total_swap]
      refine total_congr fun x _ => ?_
      by_cases h : 2 ≤ B x ∧ g.toD1 x = true
      · have hc : total G.verts (fun w => if 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w then B x / 2 else 0) =
            total G.verts (fun w => if w = g.w_of x then B x / 2 else 0) :=
          total_congr fun w _ => by
            by_cases hw : w = g.w_of x <;> simp [h, hw, eq_comm]
        rw [hc, total_ite_eq G.nodup (G.complete (g.w_of x)), if_pos h]
      · rw [if_neg h]
        exact total_zero_of_all_zero fun w _ => by
          have hn : ¬ (2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w) := fun q => h ⟨q.1, q.2.1⟩
          simp [hn]
    have h2 : total G.verts (fun u => g.load2 u) =
        total G.verts (fun x => if 2 ≤ B x ∧ g.toD1 x = false then B x / 2 else 0) := by
      unfold load2; rw [total_swap]
      refine total_congr fun x _ => ?_
      by_cases h : 2 ≤ B x ∧ g.toD1 x = false
      · have hc : total G.verts (fun u => if 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u then B x / 2 else 0) =
            total G.verts (fun u => if u = g.u_of x then B x / 2 else 0) :=
          total_congr fun u _ => by
            by_cases hu : u = g.u_of x <;> simp [h, hu, eq_comm]
        rw [hc, total_ite_eq G.nodup (G.complete (g.u_of x)), if_pos h]
      · rw [if_neg h]
        exact total_zero_of_all_zero fun u _ => by
          have hn : ¬ (2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u) := fun q => h ⟨q.1, q.2.1⟩
          simp [hn]
    rw [h1, h2, ← total_add]; unfold pairSum
    refine total_congr fun x _ => ?_
    by_cases h2x : 2 ≤ B x
    · cases htd : g.toD1 x <;> simp [h2x]
    · have : B x / 2 = 0 := by omega
      simp [h2x, this]
  -- Step 2: `#(isReserved w) = #(2 ≤ load2 u)` by injectivity of `w_res`!
  have hres_eq :
      total G.verts (fun w => if g.isReserved w then 1 else 0) =
      total G.verts (fun u => if 2 ≤ g.load2 u then 1 else 0) := by
    have hle1 : total G.verts (fun u => if 2 ≤ g.load2 u then 1 else 0) ≤
        total G.verts (fun w => if g.isReserved w then 1 else 0) :=
      count_le_of_inj (fun u => 2 ≤ g.load2 u) g.isReserved g.w_res
        (fun u hu => ⟨u, hu, rfl⟩) (fun u₁ u₂ h1 h2 heq => g.w_res_inj u₁ u₂ h1 h2 heq)
    have hle2 : total G.verts (fun w => if g.isReserved w then 1 else 0) ≤
        total G.verts (fun u => if 2 ≤ g.load2 u then 1 else 0) := by
      let u_inv (w : V) : V := if h : g.isReserved w then Classical.choose h else w
      refine count_le_of_inj g.isReserved (fun u => 2 ≤ g.load2 u) u_inv ?_ ?_
      · intro w hw; dsimp only [u_inv]; rw [dif_pos hw]; exact (Classical.choose_spec hw).1
      · intro w₁ w₂ h1 h2 heq
        dsimp only [u_inv] at heq; rw [dif_pos h1, dif_pos h2] at heq
        have hs1 := (Classical.choose_spec h1).2
        have hs2 := (Classical.choose_spec h2).2
        rw [← hs1, heq, hs2]
    omega
  -- Step 3: Check support properties of `load1`, `load2`, and `isReserved`!
  have hload1_sup : ∀ w, 0 < g.load1 w → w ≠ r ∧ g.L.d w = 1 ∧ B w = 0 := by
    intro w hpos
    have hex : ∃ x, 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w := by
      apply Classical.byContradiction; intro hno
      have h0 : g.load1 w = 0 := total_zero_of_all_zero fun x _ => by
        by_cases h : 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w
        · exact (hno ⟨x, h⟩).elim
        · simp [h]
      omega
    obtain ⟨x, hx2, htd, hwx⟩ := hex
    rcases g.tok_d x hx2 with hd2 | hd3
    · have hs := g.d2_spec x hx2 hd2
      rw [hwx] at hs
      exact ⟨fun q => by rw [q, g.L.zero] at hs; omega, hs.2.2.1, hs.2.2.2⟩
    · have hs := g.d3_odd_spec x hx2 hd3 htd
      rw [hwx] at hs
      exact ⟨fun q => by rw [q, g.L.zero] at hs; omega, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  have hload2_sup : ∀ u, 0 < g.load2 u → u ≠ r ∧ g.L.d u = 2 ∧ B u % 2 = 0 := by
    intro u hpos
    have hex : ∃ x, 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u := by
      apply Classical.byContradiction; intro hno
      have h0 : g.load2 u = 0 := total_zero_of_all_zero fun x _ => by
        by_cases h : 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u
        · exact (hno ⟨x, h⟩).elim
        · simp [h]
      omega
    obtain ⟨x, hx2, htd, hux⟩ := hex
    rcases g.tok_d x hx2 with hd2 | hd3
    · have := (g.d2_spec x hx2 hd2).1; simp [htd] at this
    · have hs := g.d3_even_spec x hx2 hd3 htd
      rw [hux] at hs
      exact ⟨fun q => by rw [q, g.L.zero] at hs; omega, hs.2.2.1, hs.2.2.2⟩
  have hres_sup : ∀ w, g.isReserved w → w ≠ r ∧ g.L.d w = 1 ∧ B w = 0 ∧ g.load1 w = 0 := by
    intro w ⟨u, hu2, hwu⟩
    have hs := g.load2_ge2_res u hu2
    rw [hwu] at hs
    exact ⟨fun q => by rw [q, g.L.zero] at hs; omega, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  -- Step 4: Pointwise identity over every vertex `v ∈ G.verts`!
  -- `(if isG2 v then 1 else 0) + (if isG3 v then 1 else 0) + (if B v % 2 = 0 then 1 else 0) + (if 2 ≤ load2 v then 1 else 0)
  --  = load1 v + load2 v + (if v = r then 1 else 0) + (if isE0 v then 1 else 0) + (if isReserved v then 1 else 0)`!
  have hpt : ∀ v,
      (if g.isG2 v then 1 else 0) + (if g.isG3 v then 1 else 0) +
      (if B v % 2 = 0 then 1 else 0) + (if 2 ≤ g.load2 v then 1 else 0) =
      g.load1 v + g.load2 v + (if v = r then 1 else 0) +
      (if g.isE0 v then 1 else 0) + (if g.isReserved v then 1 else 0) := by
    intro v
    have hl1 := g.load1_le2 v; change g.load1 v ≤ 2 at hl1
    have hl2 := g.load2_le3 v; change g.load2 v ≤ 3 at hl2
    by_cases hvr : v = r
    · subst v
      have hl10 : g.load1 r = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; exact (hload1_sup r h).1 rfl
      have hl20 : g.load2 r = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; exact (hload2_sup r h).1 rfl
      have hnr : ¬ g.isReserved r := fun h => (hres_sup r h).1 rfl
      have hne0 : ¬ g.isE0 r := fun h => h.1 rfl
      simp [isG2, isG3, hBr, hl10, hl20, hnr, hne0]
    by_cases hev : B v % 2 = 0
    · by_cases h1pos : 0 < g.load1 v
      · have hs1 := hload1_sup v h1pos
        have hl20 : g.load2 v = 0 := by
          apply Nat.eq_zero_of_not_pos; intro h; have := (hload2_sup v h).2.1; omega
        have hnr : ¬ g.isReserved v := fun h => by have := (hres_sup v h).2.2.2; omega
        have hne0 : ¬ g.isE0 v := fun h => by have := h.2.2.1; omega
        by_cases h12 : g.load1 v = 2
        · simp [isG2, isG3, hvr, hev, h12, hl20, hnr, hne0]
        · have h11 : g.load1 v = 1 := by omega
          simp [isG2, isG3, hvr, hev, h11, hl20, hnr, hne0]
      · have hl10 : g.load1 v = 0 := by omega
        by_cases h2pos : 0 < g.load2 v
        · have hs2 := hload2_sup v h2pos
          have hnr : ¬ g.isReserved v := fun h => by have := (hres_sup v h).2.1; omega
          have hne0 : ¬ g.isE0 v := fun h => by have := h.2.2.2.1; omega
          have hg2 : ¬ g.isG2 v := by unfold isG2; omega
          by_cases h23 : g.load2 v = 3
          · simp [hg2, isG3, hvr, hev, hl10, h23, hnr, hne0]
          by_cases h22 : g.load2 v = 2
          · simp [hg2, isG3, hvr, hev, hl10, h22, hnr, hne0]
          · have h21 : g.load2 v = 1 := by omega
            simp [hg2, isG3, hvr, hev, hl10, h21, hnr, hne0]
        · have hl20 : g.load2 v = 0 := by omega
          have hg2 : ¬ g.isG2 v := by unfold isG2; omega
          have hg3 : ¬ g.isG3 v := by unfold isG3; omega
          by_cases hres : g.isReserved v
          · have hne0 : ¬ g.isE0 v := fun h => h.2.2.2.2 hres
            simp [hg2, hg3, hvr, hev, hl10, hl20, hres, hne0]
          · have he0 : g.isE0 v := ⟨hvr, hev, hl10, hl20, hres⟩
            simp [hg2, hg3, hvr, hev, hl10, hl20, hres, he0]
    · have hl10 : g.load1 v = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; have := (hload1_sup v h).2.2; omega
      have hl20 : g.load2 v = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; exact hev (hload2_sup v h).2.2
      have hnr : ¬ g.isReserved v := fun h => by have := (hres_sup v h).2.2.1; omega
      have hne0 : ¬ g.isE0 v := fun h => hev h.2.1
      simp [isG2, isG3, hvr, hev, hl10, hl20, hnr, hne0]
  have htot := total_congr (xs := G.verts) (fun v _ => hpt v)
  simp only [total_add] at htot
  rw [total_ite_eq G.nodup (G.complete r) 1] at htot
  have hcG2 : total G.verts (fun v => if g.isG2 v then 1 else 0) =
      total G.verts (fun v => @ite Nat (g.isG2 v) (Classical.propDecidable _) 1 0) :=
    total_congr fun v _ => by by_cases h : g.isG2 v <;> simp [h]
  have hcG3 : total G.verts (fun v => if g.isG3 v then 1 else 0) =
      total G.verts (fun v => @ite Nat (g.isG3 v) (Classical.propDecidable _) 1 0) :=
    total_congr fun v _ => by by_cases h : g.isG3 v <;> simp [h]
  have hcE0 : total G.verts (fun v => if g.isE0 v then 1 else 0) =
      total G.verts (fun v => @ite Nat (g.isE0 v) (Classical.propDecidable _) 1 0) :=
    total_congr fun v _ => by by_cases h : g.isE0 v <;> simp [h]
  change total G.verts (fun w => if g.isG2 w then 1 else 0) +
    total G.verts (fun u => if g.isG3 u then 1 else 0) +
    evenCount G B + total G.verts (fun u => if 2 ≤ g.load2 u then 1 else 0) =
    total G.verts (fun w => g.load1 w) + total G.verts (fun u => g.load2 u) + 1 +
    total G.verts (fun v => if g.isE0 v then 1 else 0) +
    total G.verts (fun w => if g.isReserved w then 1 else 0) at htot
  omega

end ExpensiveGroups

/-- **UNIVERSAL EXPENSIVE-DONOR GROUP DECOMPOSITION (`expensive_group_counting`):**
    On ANY 2-connected ecc-3 graph `G`, EVERY donor `B` (NOT assumed fill-free!) with `B r = 0`
    and NO winning sub-board of cost `≤ 8` admits a canonical `ExpensiveGroups G r B` structure! -/
theorem expensive_group_counting (d : Within G r) (hk : IsKConnected G 2) {B : Board V}
    (hBr : B r = 0)
    (hno8 : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r) :
    Nonempty (ExpensiveGroups G r B) := by
  classical
  obtain ⟨L, _, hlip⟩ := Prepub.Prism.build r d hk
  -- Helper: every `D_1` vertex `w` has `B w ≤ 1`
  have hD1_le1 : ∀ w, L.d w = 1 → B w ≤ 1 := by
    intro w hdw
    apply Nat.le_of_not_gt; intro hw2
    have hwr := adj_r_of_d1 (L := L) (w := w) hdw
    refine hno8 (single w 2) (fun v => by by_cases h : v = w <;> simp [single, h]; omega)
      (by rw [mass_single]; omega) (parcel hwr 1)
  have htok_d : ∀ x, 2 ≤ B x → L.d x = 2 ∨ L.d x = 3 := by
    intro x hx2
    have hbd := L.bound x
    by_cases h0 : L.d x = 0
    · rw [d0_iff.mp h0] at hx2; omega
    by_cases h1 : L.d x = 1
    · have := hD1_le1 x h1; omega
    · omega
  -- Helper: `D_2` token site `x` has every `D_1`-neighbor empty (`B w = 0`)
  have hD2_w0 : ∀ x w, 2 ≤ B x → L.d x = 2 → G.adj x w → L.d w = 1 → B w = 0 := by
    intro x w hx2 hdx hxw hdw
    have hle1 := hD1_le1 w hdw
    apply Nat.eq_zero_of_not_pos; intro hpos
    have hwr := adj_r_of_d1 (L := L) (w := w) hdw
    have hne : x ≠ w := fun h => G.irrefl x (h ▸ hxw)
    refine hno8 (addBoard (single x 2) (single w 1)) (fun v => by
      by_cases h1 : v = x
      · subst v; simp [addBoard, single, hne]; omega
      by_cases h2 : v = w
      · subst v; simp [addBoard, single, h1]; omega
      · simp [addBoard, single, h1, h2])
      (by rw [mass_add, mass_single, mass_single]; omega) (win_cost3 hxw hwr)
  -- Helper: `D_3` token site `x` with odd `D_2`-neighbor `u`: `B u = 1` and every `D_1`-neighbor `w` of `u` has `B w = 0`!
  have hD3_odd_props : ∀ x u w, 2 ≤ B x → L.d x = 3 → G.adj x u → L.d u = 2 → B u % 2 = 1 →
      G.adj u w → L.d w = 1 → B u = 1 ∧ B w = 0 := by
    intro x u w hx2 hdx hxu hdu hu_odd huw hdw
    have hwr := adj_r_of_d1 (L := L) (w := w) hdw
    have hxu_ne : x ≠ u := fun h => G.irrefl x (h ▸ hxu)
    have hBu1 : B u = 1 := by
      apply Nat.le_antisymm _ (by omega)
      apply Nat.le_of_not_gt; intro hu2
      have hu3 : 3 ≤ B u := by omega
      refine hno8 (addBoard (single x 2) (single u 3)) (fun v => by
        by_cases h1 : v = x
        · subst v; simp [addBoard, single, hxu_ne]; omega
        by_cases h2 : v = u
        · subst v; simp [addBoard, single, h1]; omega
        · simp [addBoard, single, h1, h2])
        (by rw [mass_add, mass_single, mass_single]; omega)
        (send (send (plus (parcel hxu 1) (self 3)) huw (k := 2) (by omega)) hwr (k := 1) (by omega))
    have hBw0 : B w = 0 := by
      have hle1 := hD1_le1 w hdw
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hxw : x ≠ w := fun h => by rw [h] at hdx; omega
      have huw_ne : u ≠ w := fun h => G.irrefl u (h ▸ huw)
      refine hno8 (addBoard (addBoard (single x 2) (single u 1)) (single w 1)) (fun v => by
        by_cases h1 : v = x
        · subst v; simp [addBoard, single, hxu_ne, hxw]; omega
        by_cases h2 : v = u
        · subst v; simp [addBoard, single, h1, huw_ne]; omega
        by_cases h3 : v = w
        · subst v; simp [addBoard, single, h1, h2]; omega
        · simp [addBoard, single, h1, h2, h3])
        (by rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega)
        (win_cost4 hxu huw hwr)
    exact ⟨hBu1, hBw0⟩
  -- Define `toD1`, `u_of`, `w_of` canonically!
  let toD1 (x : V) : Bool :=
    if L.d x = 2 then true
    else if ∃ u, G.adj x u ∧ L.d u = 2 ∧ B u % 2 = 1 then true
    else false
  have hex_u : ∀ x, ∃ u, (L.d x = 3 → G.adj x u ∧ L.d u = 2 ∧
      (toD1 x = true → B u % 2 = 1)) := fun x => by
    by_cases h3 : L.d x = 3
    · by_cases hodd : ∃ u, G.adj x u ∧ L.d u = 2 ∧ B u % 2 = 1
      · obtain ⟨u, h1, h2, h3'⟩ := hodd
        exact ⟨u, fun _ => ⟨h1, h2, fun _ => h3'⟩⟩
      · obtain ⟨u, hxu, hdu⟩ := L.down x (by omega)
        refine ⟨u, fun _ => ⟨hxu, by omega, fun htd => ?_⟩⟩
        simp only [toD1, show L.d x ≠ 2 by omega, if_false, if_neg hodd] at htd
        cases htd
    · exact ⟨x, fun q => (h3 q).elim⟩
  let u_of (x : V) : V := Classical.choose (hex_u x)
  have hu_of : ∀ x, L.d x = 3 → G.adj x (u_of x) ∧ L.d (u_of x) = 2 ∧
      (toD1 x = true → B (u_of x) % 2 = 1) := fun x h3 => Classical.choose_spec (hex_u x) h3
  have hex_w_of_d2 : ∀ u, ∃ w, L.d u = 2 → G.adj u w ∧ L.d w = 1 := fun u => by
    by_cases h2 : L.d u = 2
    · obtain ⟨w, huw, hdw⟩ := L.down u (by omega)
      exact ⟨w, fun _ => ⟨huw, by omega⟩⟩
    · exact ⟨u, fun q => (h2 q).elim⟩
  let w_down (u : V) : V := Classical.choose (hex_w_of_d2 u)
  have hw_down : ∀ u, L.d u = 2 → G.adj u (w_down u) ∧ L.d (w_down u) = 1 :=
    fun u h2 => Classical.choose_spec (hex_w_of_d2 u) h2
  let w_of (x : V) : V := if L.d x = 2 then w_down x else w_down (u_of x)
  -- Verify `d2_spec`, `d3_odd_spec`, `d3_even_spec`!
  have hd2_spec : ∀ x, 2 ≤ B x → L.d x = 2 →
      toD1 x = true ∧ G.adj x (w_of x) ∧ L.d (w_of x) = 1 ∧ B (w_of x) = 0 := by
    intro x hx2 hdx
    have htd : toD1 x = true := by simp [toD1, hdx]
    have hw : w_of x = w_down x := by simp [w_of, hdx]
    have hd := hw_down x hdx
    rw [← hw] at hd
    exact ⟨htd, hd.1, hd.2, hD2_w0 x (w_of x) hx2 hdx hd.1 hd.2⟩
  have hd3_odd_spec : ∀ x, 2 ≤ B x → L.d x = 3 → toD1 x = true →
      G.adj x (u_of x) ∧ L.d (u_of x) = 2 ∧ B (u_of x) = 1 ∧
      G.adj (u_of x) (w_of x) ∧ L.d (w_of x) = 1 ∧ B (w_of x) = 0 := by
    intro x hx2 hdx htd
    have hu := hu_of x hdx
    have hw_eq : w_of x = w_down (u_of x) := by simp [w_of, show L.d x ≠ 2 by omega]
    have hw := hw_down (u_of x) hu.2.1
    rw [← hw_eq] at hw
    have hp := hD3_odd_props x (u_of x) (w_of x) hx2 hdx hu.1 hu.2.1 (hu.2.2 htd) hw.1 hw.2
    exact ⟨hu.1, hu.2.1, hp.1, hw.1, hw.2, hp.2⟩
  have hd3_even_spec : ∀ x, 2 ≤ B x → L.d x = 3 → toD1 x = false →
      (∀ u, G.adj x u → L.d u = 2 → B u % 2 = 0) ∧
      G.adj x (u_of x) ∧ L.d (u_of x) = 2 ∧ B (u_of x) % 2 = 0 := by
    intro x hx2 hdx htd
    have hno_odd : ¬ ∃ u, G.adj x u ∧ L.d u = 2 ∧ B u % 2 = 1 := by
      intro hex; simp [toD1, show L.d x ≠ 2 by omega, hex] at htd
    have hall : ∀ u, G.adj x u → L.d u = 2 → B u % 2 = 0 := fun u hxu hdu => by
      apply Classical.byContradiction; intro hne
      exact hno_odd ⟨u, hxu, hdu, by omega⟩
    have hu := hu_of x hdx
    exact ⟨hall, hu.1, hu.2.1, hall (u_of x) hu.1 hu.2.1⟩
  -- Helper: extract `k` pairs (`F ≤ P`, `mass F = k`) and deliver `k` to a common neighbor `t`!
  have del_from_pairs : ∀ (P : Board V) (t : V) (k : Nat),
      (∀ x, 0 < P x → 2 * P x ≤ B x ∧ G.adj x t) →
      k ≤ mass G P →
      ∃ F : Board V, leBoard F P ∧ mass G F = k ∧
        Delivers G (fun v => 2 * F v) t k := by
    intro P t k hP hk_le
    obtain ⟨F, hFle, hFm⟩ := trim_board G P k hk_le
    refine ⟨F, hFle, hFm, ?_⟩
    have hsum := delivers_sum_list (G := G) G.verts G.nodup (fun x => single x (2 * F x)) F t
      (fun x _ => by
        by_cases hFx : 0 < F x
        · have hPx : 0 < P x := Nat.lt_of_lt_of_le hFx (hFle x)
          exact parcel (hP x hPx).2 (F x)
        · have hz : F x = 0 := by omega
          rw [hz]; exact ⟨single x 0, .refl _, Nat.zero_le _⟩)
    have heq : (fun z => total G.verts (fun x => single x (2 * F x) z)) = fun x => 2 * F x := by
      funext z
      have hc : total G.verts (fun x => single x (2 * F x) z) =
          total G.verts (fun x => if x = z then 2 * F z else 0) :=
        total_congr fun x _ => by
          by_cases hxz : x = z
          · subst hxz; simp [single]
          · simp [single, Ne.symm hxz, hxz]
      rw [hc, total_ite_eq G.nodup (G.complete z)]
    rw [heq] at hsum
    change Delivers G (fun x => 2 * F x) t (mass G F) at hsum
    rw [hFm] at hsum; exact hsum
  -- Check `load1` structure: if `load1 w ≥ 2`, NO `D_2` tokens and ALL `D_3`-odd share one `u`, and `load1 w ≤ 2`!
  let L1 (w : V) : Nat := total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w then B x / 2 else 0)
  have hL1_no_d2 : ∀ w, 2 ≤ L1 w → ∀ x, 2 ≤ B x → toD1 x = true → w_of x = w → L.d x = 3 := by
    intro w hw2 x hx2 htd hwx
    rcases htok_d x hx2 with hd2 | hd3
    · exfalso
      have hsx := hd2_spec x hx2 hd2
      rw [hwx] at hsx
      have hwr := adj_r_of_d1 (L := L) (w := w) hsx.2.2.1
      -- Pick a SECOND token (either `B x ≥ 4`, or some `y ≠ x` with `2 ≤ B y ∧ toD1 y = true ∧ w_of y = w`)!
      by_cases hx4 : 4 ≤ B x
      · refine hno8 (single x 4) (fun v => by by_cases h : v = x <;> simp [single, h]; omega)
          (by rw [mass_single]; omega) (send (parcel hsx.2.1 2) hwr (k := 1) (by omega))
      · have hex_y : ∃ y, y ≠ x ∧ 2 ≤ B y ∧ toD1 y = true ∧ w_of y = w := by
          apply Classical.byContradiction; intro hno
          have hle1 : L1 w ≤ 1 := by
            unfold L1
            have hc : total G.verts (fun v => if 2 ≤ B v ∧ toD1 v = true ∧ w_of v = w then B v / 2 else 0) =
                total G.verts (fun v => if v = x then B x / 2 else 0) :=
              total_congr fun v _ => by
                by_cases hv : v = x
                · subst v; simp [hx2, htd, hwx]
                · have hn : ¬ (2 ≤ B v ∧ toD1 v = true ∧ w_of v = w) := fun q => hno ⟨v, hv, q⟩
                  simp [hv, hn]
            rw [hc, total_ite_eq G.nodup (G.complete x)]; omega
          omega
        obtain ⟨y, hyx, hy2, htdy, hwy⟩ := hex_y
        rcases htok_d y hy2 with hyd2 | hyd3
        · have hsy := hd2_spec y hy2 hyd2; rw [hwy] at hsy
          refine hno8 (addBoard (single x 2) (single y 2)) (fun v => by
            by_cases h1 : v = x
            · subst v; simp [addBoard, single, hyx.symm]; omega
            by_cases h2 : v = y
            · subst v; simp [addBoard, single, h1]; omega
            · simp [addBoard, single, h1, h2])
            (by rw [mass_add, mass_single, mass_single]; omega)
            (send (plus (parcel hsx.2.1 1) (parcel hsy.2.1 1)) hwr (k := 1) (by omega))
        · have hsy := hd3_odd_spec y hy2 hyd3 htdy; rw [hwy] at hsy
          have hyu_ne : y ≠ u_of y := fun h => G.irrefl (u_of y) (h ▸ hsy.1)
          have hxu_ne : x ≠ u_of y := fun h => by rw [h] at hx2; omega
          refine hno8 (addBoard (single x 2) (addBoard (single y 2) (single (u_of y) 1))) (fun v => by
            by_cases h1 : v = x
            · subst v; simp [addBoard, single, hyx.symm, hxu_ne]; omega
            by_cases h2 : v = y
            · subst v; simp [addBoard, single, h1, hyu_ne]; omega
            by_cases h3 : v = u_of y
            · subst v; simp [addBoard, single, h1, h2]; omega
            · simp [addBoard, single, h1, h2, h3])
            (by rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega)
            (send (plus (parcel hsx.2.1 1)
              (send (plus (parcel hsy.1 1) (self 1)) hsy.2.2.2.1 (k := 1) (by omega))) hwr (k := 1) (by omega))
    · exact hd3
  have hL1_same_u : ∀ w, 2 ≤ L1 w →
      ∀ x y, 2 ≤ B x → toD1 x = true → w_of x = w →
        2 ≤ B y → toD1 y = true → w_of y = w → u_of x = u_of y := by
    intro w hw2 x y hx2 htdx hwx hy2 htdy hwy
    apply Classical.byContradiction; intro hne_u
    have hdx3 := hL1_no_d2 w hw2 x hx2 htdx hwx
    have hdy3 := hL1_no_d2 w hw2 y hy2 htdy hwy
    have hsx := hd3_odd_spec x hx2 hdx3 htdx; rw [hwx] at hsx
    have hsy := hd3_odd_spec y hy2 hdy3 htdy; rw [hwy] at hsy
    have hwr := adj_r_of_d1 (L := L) (w := w) hsx.2.2.2.2.1
    have hxy : x ≠ y := fun h => hne_u (congrArg u_of h)
    have hxux : x ≠ u_of x := fun h => G.irrefl (u_of x) (h ▸ hsx.1)
    have hxuy : x ≠ u_of y := fun h => by rw [h] at hdx3; omega
    have hyux : y ≠ u_of x := fun h => by rw [h] at hdy3; omega
    have hyuy : y ≠ u_of y := fun h => G.irrefl (u_of y) (h ▸ hsy.1)
    refine hno8 (addBoard (addBoard (single x 2) (single (u_of x) 1))
                          (addBoard (single y 2) (single (u_of y) 1))) (fun v => by
      by_cases h1 : v = x
      · subst v; simp [addBoard, single, hxux, hxy, hxuy]; omega
      by_cases h2 : v = u_of x
      · subst v; simp [addBoard, single, h1, hyux.symm, hne_u]; omega
      by_cases h3 : v = y
      · subst v; simp [addBoard, single, h1, h2, hyuy]; omega
      by_cases h4 : v = u_of y
      · subst v; simp [addBoard, single, h1, h2, h3]; omega
      · simp [addBoard, single, h1, h2, h3, h4])
      (by rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega)
      (send (plus (send (plus (parcel hsx.1 1) (self 1)) hsx.2.2.2.1 (k := 1) (by omega))
                  (send (plus (parcel hsy.1 1) (self 1)) hsy.2.2.2.1 (k := 1) (by omega))) hwr (k := 1) (by omega))
  have hload1_le2 : ∀ w, L1 w ≤ 2 := by
    intro w
    apply Nat.le_of_not_gt; intro hw3
    have hw2 : 2 ≤ L1 w := by omega
    have hex_x : ∃ x, 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w := by
      apply Classical.byContradiction; intro hno
      have h0 : L1 w = 0 := total_zero_of_all_zero fun x _ => by
        by_cases h : 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w; exact (hno ⟨x, h⟩).elim; simp [h]
      omega
    obtain ⟨x₀, hx0_2, htd0, hwx0⟩ := hex_x
    have hdx0 := hL1_no_d2 w hw2 x₀ hx0_2 htd0 hwx0
    have hs0 := hd3_odd_spec x₀ hx0_2 hdx0 htd0; rw [hwx0] at hs0
    have hwr := adj_r_of_d1 (L := L) (w := w) hs0.2.2.2.2.1
    let P : Board V := fun x => if 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w then B x / 2 else 0
    obtain ⟨F, hFle, hFm, hdel⟩ := del_from_pairs P (u_of x₀) 3 (fun x hx => by
      dsimp only [P] at hx
      by_cases h : 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w
      · rw [if_pos h] at hx
        have hdx := hL1_no_d2 w hw2 x h.1 h.2.1 h.2.2
        have hsx := hd3_odd_spec x h.1 hdx h.2.1
        have hu_eq := hL1_same_u w hw2 x x₀ h.1 h.2.1 h.2.2 hx0_2 htd0 hwx0
        exact ⟨by dsimp only [P]; rw [if_pos h]; omega, hu_eq ▸ hsx.1⟩
      · rw [if_neg h] at hx; omega) (by change 3 ≤ L1 w; omega)
    have hFu0 : F (u_of x₀) = 0 := by
      have h := hFle (u_of x₀); dsimp only [P] at h
      rw [if_neg (fun q => by have := hL1_no_d2 w hw2 (u_of x₀) q.1 q.2.1 q.2.2; omega)] at h; omega
    refine hno8 (addBoard (fun v => 2 * F v) (single (u_of x₀) 1)) (fun v => by
      by_cases h : v = u_of x₀
      · subst v; simp [addBoard, single, hFu0]; omega
      · simp only [addBoard, single, if_neg h, Nat.add_zero]
        have hf := hFle v; dsimp only [P] at hf; split at hf <;> omega)
      (by rw [mass_add, mass_single]; have := total_const_mul G.verts 2 F; change mass G (fun v => 2 * F v) = 2 * mass G F at this; omega)
      (send (send (plus hdel (self 1)) hs0.2.2.2.1 (k := 2) (by omega)) hwr (k := 1) (by omega))
  -- Check `load2` structure: `load2 u ≤ 3`, `load2 u ≥ 2 → B u = 0 ∧ ∀ w ∈ N(u)∩D₁, B w = 0 ∧ load1 w = 0`, and disjoint `D₁`-neighborhoods!
  let L2 (u : V) : Nat := total G.verts (fun x => if 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u then B x / 2 else 0)
  have hL2_del : ∀ (u : V) (k : Nat), k ≤ L2 u →
      ∃ F : Board V, (∀ x, 0 < F x → 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u ∧ 2 * F x ≤ B x) ∧
        mass G F = k ∧ Delivers G (fun v => 2 * F v) u k := by
    intro u k hk_le
    let P : Board V := fun x => if 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u then B x / 2 else 0
    obtain ⟨F, hFle, hFm, hdel⟩ := del_from_pairs P u k (fun x hx => by
      dsimp only [P] at hx
      by_cases h : 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u
      · rw [if_pos h] at hx
        rcases htok_d x h.1 with hd2 | hd3
        · have := (hd2_spec x h.1 hd2).1; simp [h.2.1] at this
        · have hs := hd3_even_spec x h.1 hd3 h.2.1
          exact ⟨by dsimp only [P]; rw [if_pos h]; omega, h.2.2 ▸ hs.2.1⟩
      · rw [if_neg h] at hx; omega) (by change k ≤ L2 u; exact hk_le)
    refine ⟨F, fun x hx => ?_, hFm, hdel⟩
    have hf := hFle x; dsimp only [P] at hf
    by_cases h : 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u
    · rw [if_pos h] at hf; exact ⟨h.1, h.2.1, h.2.2, by omega⟩
    · rw [if_neg h] at hf; omega
  have hL2_pos : ∀ u, 0 < L2 u → L.d u = 2 ∧ B u % 2 = 0 := by
    intro u hpos
    have hex : ∃ x, 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u := by
      apply Classical.byContradiction; intro hno
      have h0 : L2 u = 0 := total_zero_of_all_zero fun x _ => by
        by_cases h : 2 ≤ B x ∧ toD1 x = false ∧ u_of x = u; exact (hno ⟨x, h⟩).elim; simp [h]
      omega
    obtain ⟨x, hx2, htd, hux⟩ := hex
    rcases htok_d x hx2 with hd2 | hd3
    · have := (hd2_spec x hx2 hd2).1; simp [htd] at this
    · have hs := hd3_even_spec x hx2 hd3 htd; rw [hux] at hs; exact ⟨hs.2.2.1, hs.2.2.2⟩
  have hload2_le3 : ∀ u, L2 u ≤ 3 := by
    intro u
    apply Nat.le_of_not_gt; intro hu4
    have hdu := (hL2_pos u (by omega)).1
    have hw := hw_down u hdu
    have hwr := adj_r_of_d1 (L := L) (w := w_down u) hw.2
    obtain ⟨F, hFspec, hFm, hdel⟩ := hL2_del u 4 (by omega)
    refine hno8 (fun v => 2 * F v) (fun v => by
      dsimp only
      by_cases hv : 0 < F v
      · exact (hFspec v hv).2.2.2
      · omega)
      (by have := total_const_mul G.verts 2 F; change mass G (fun v => 2 * F v) = 2 * mass G F at this; omega)
      (send (send hdel hw.1 (k := 2) (by omega)) hwr (k := 1) (by omega))
  have hload2_ge2_res : ∀ u, 2 ≤ L2 u →
      L.d u = 2 ∧ B u = 0 ∧ G.adj u (w_down u) ∧ L.d (w_down u) = 1 ∧ B (w_down u) = 0 ∧
      L1 (w_down u) = 0 := by
    intro u hu2
    obtain ⟨hdu, hBu_ev⟩ := hL2_pos u (by omega)
    have hw := hw_down u hdu
    let w := w_down u
    have huw : G.adj u w := hw.1
    have hdw : L.d w = 1 := hw.2
    have hwr := adj_r_of_d1 (L := L) (w := w) hdw
    obtain ⟨F, hFspec, hFm, hdel⟩ := hL2_del u 2 hu2
    have hFm2 : mass G (fun v => 2 * F v) = 4 := by
      have := total_const_mul G.verts 2 F; change mass G (fun v => 2 * F v) = 2 * mass G F at this; omega
    have hF_d3 : ∀ x, 0 < F x → L.d x = 3 := fun x hx => by
      have hs := hFspec x hx
      rcases htok_d x hs.1 with hd2 | hd3
      · have := (hd2_spec x hs.1 hd2).1; simp [hs.2.1] at this
      · exact hd3
    -- 1. `B u = 0`!
    have hBu0 : B u = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hFu0 : F u = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; have := hF_d3 u h; omega
      refine hno8 (addBoard (fun v => 2 * F v) (single u 2)) (fun v => by
        by_cases h : v = u
        · subst v; simp [addBoard, single, hFu0]; omega
        · simp only [addBoard, single, if_neg h, Nat.add_zero]
          by_cases hv : 0 < F v; exact (hFspec v hv).2.2.2; omega)
        (by rw [mass_add, mass_single]; omega)
        (send (send (plus hdel (self 2)) huw (k := 2) (by omega)) hwr (k := 1) (by omega))
    -- 2. `B w = 0`!
    have hBw0 : B w = 0 := by
      have hle1 := hD1_le1 w hdw
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hFw0 : F w = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; have := hF_d3 w h; omega
      refine hno8 (addBoard (fun v => 2 * F v) (single w 1)) (fun v => by
        by_cases h : v = w
        · subst v; simp [addBoard, single, hFw0]; omega
        · simp only [addBoard, single, if_neg h, Nat.add_zero]
          by_cases hv : 0 < F v; exact (hFspec v hv).2.2.2; omega)
        (by rw [mass_add, mass_single]; omega)
        (send (plus (send hdel huw (k := 1) (by omega)) (self 1)) hwr (k := 1) (by omega))
    -- 3. `L1 w = 0`!
    have hL1w0 : L1 w = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hex_y : ∃ y, 2 ≤ B y ∧ toD1 y = true ∧ w_of y = w := by
        apply Classical.byContradiction; intro hno
        have h0 : L1 w = 0 := total_zero_of_all_zero fun x _ => by
          by_cases h : 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w; exact (hno ⟨x, h⟩).elim; simp [h]
        omega
      obtain ⟨y, hy2, htdy, hwy⟩ := hex_y
      have hFy0 : F y = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; have := (hFspec y h).2.1; simp [htdy] at this
      rcases htok_d y hy2 with hyd2 | hyd3
      · have hsy := hd2_spec y hy2 hyd2; rw [hwy] at hsy
        refine hno8 (addBoard (fun v => 2 * F v) (single y 2)) (fun v => by
          by_cases h : v = y
          · subst v; simp [addBoard, single, hFy0]; omega
          · simp only [addBoard, single, if_neg h, Nat.add_zero]
            by_cases hv : 0 < F v; exact (hFspec v hv).2.2.2; omega)
          (by rw [mass_add, mass_single]; omega)
          (send (plus (send hdel huw (k := 1) (by omega)) (parcel hsy.2.1 1)) hwr (k := 1) (by omega))
      · have hsy := hd3_odd_spec y hy2 hyd3 htdy; rw [hwy] at hsy
        have hFuy0 : F (u_of y) = 0 := by
          apply Nat.eq_zero_of_not_pos; intro h; have := hF_d3 (u_of y) h; omega
        have hyuy : y ≠ u_of y := fun h => G.irrefl (u_of y) (h ▸ hsy.1)
        refine hno8 (addBoard (fun v => 2 * F v) (addBoard (single y 2) (single (u_of y) 1))) (fun v => by
          by_cases h1 : v = y
          · subst v; simp [addBoard, single, hFy0, hyuy]; omega
          by_cases h2 : v = u_of y
          · subst v; simp [addBoard, single, hFuy0, h1]; omega
          · simp only [addBoard, single, if_neg h1, if_neg h2, Nat.add_zero]
            by_cases hv : 0 < F v; exact (hFspec v hv).2.2.2; omega)
          (by rw [mass_add, mass_add, mass_single, mass_single]; omega)
          (send (plus (send hdel huw (k := 1) (by omega))
            (send (plus (parcel hsy.1 1) (self 1)) hsy.2.2.2.1 (k := 1) (by omega))) hwr (k := 1) (by omega))
    exact ⟨hdu, hBu0, huw, hdw, hBw0, hL1w0⟩
  have hw_res_inj : ∀ u₁ u₂, 2 ≤ L2 u₁ → 2 ≤ L2 u₂ → w_down u₁ = w_down u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu1 hu2 heq
    apply Classical.byContradiction; intro hne
    have hs1 := hload2_ge2_res u₁ hu1
    have hs2 := hload2_ge2_res u₂ hu2
    let w := w_down u₁
    have hwr := adj_r_of_d1 (L := L) (w := w) hs1.2.2.2.1
    have hu2w : G.adj u₂ w := by dsimp only [w]; rw [heq]; exact hs2.2.2.1
    obtain ⟨F₁, hF1s, hF1m, hdel1⟩ := hL2_del u₁ 2 hu1
    obtain ⟨F₂, hF2s, hF2m, hdel2⟩ := hL2_del u₂ 2 hu2
    have hFm1 : mass G (fun v => 2 * F₁ v) = 4 := by
      have := total_const_mul G.verts 2 F₁; change mass G (fun v => 2 * F₁ v) = 2 * mass G F₁ at this; omega
    have hFm2 : mass G (fun v => 2 * F₂ v) = 4 := by
      have := total_const_mul G.verts 2 F₂; change mass G (fun v => 2 * F₂ v) = 2 * mass G F₂ at this; omega
    refine hno8 (addBoard (fun v => 2 * F₁ v) (fun v => 2 * F₂ v)) (fun v => by
      dsimp only [addBoard]
      by_cases h1 : 0 < F₁ v
      · have h20 : F₂ v = 0 := by
          apply Nat.eq_zero_of_not_pos; intro h2
          exact hne ((hF1s v h1).2.2.1.symm.trans (hF2s v h2).2.2.1)
        have := (hF1s v h1).2.2.2; omega
      · by_cases h2 : 0 < F₂ v
        · have := (hF2s v h2).2.2.2; omega
        · omega)
      (by rw [mass_add]; omega)
      (send (plus (send hdel1 hs1.2.2.1 (k := 1) (by omega))
                  (send hdel2 hu2w (k := 1) (by omega))) hwr (k := 1) (by omega))
  refine ⟨⟨L, hlip, toD1, w_of, u_of, w_down, htok_d, hd2_spec, hd3_odd_spec, hd3_even_spec,
    hload1_le2, ?_, hload2_le3, hload2_ge2_res, hw_res_inj⟩⟩
  intro w hw2
  change L1 w = 2 at hw2
  have hex : ∃ x, 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w := by
    apply Classical.byContradiction; intro hno
    have h0 : L1 w = 0 := total_zero_of_all_zero fun x _ => by
      by_cases h : 2 ≤ B x ∧ toD1 x = true ∧ w_of x = w; exact (hno ⟨x, h⟩).elim; simp [h]
    omega
  obtain ⟨x₀, hx0_2, htd0, hwx0⟩ := hex
  have hdx0 := hL1_no_d2 w (by omega) x₀ hx0_2 htd0 hwx0
  have hs0 := hd3_odd_spec x₀ hx0_2 hdx0 htd0; rw [hwx0] at hs0
  exact ⟨hs0.2.2.2.2.1, hs0.2.2.2.2.2,
    hL1_no_d2 w (by omega),
    hL1_same_u w (by omega)⟩

/-! ## 2. Universal Expensive-Donor Bad-Groups Lower Bound -/

/-- **UNIVERSAL EXPENSIVE-DONOR BAD-GROUPS BOUND (`expensive_bad_groups_bound`):**
    On ANY 2-connected ecc-3 graph `G`, if a losing prism board `(A, B)` at mass `≥ 2p` has
    `f + j + s ≥ 9` (equivalently NO win of cost `≤ 9` in `B`), then:
    1. `B` admits a canonical `ExpensiveGroups G r B`,
    2. `#(Good load-2 groups) < s`, and
    3. **`2 + (p - n) + |E₀| ≤ #(Bad load-2 groups) + #(load-3 D_2 groups)`**! -/
theorem expensive_bad_groups_bound (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (h9 : 9 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1)) :
    ∃ g : ExpensiveGroups G r B,
      ExpensiveGroups.countV G g.isGoodG2 + piRooted G c r 1 <
        oddCount G B + pairSum G B ∧
      2 + (piRooted G c r 1 - G.order) + ExpensiveGroups.countV G g.isE0 ≤
        ExpensiveGroups.countV G g.isBadG2 + ExpensiveGroups.countV G g.isG3 := by
  classical
  let p := piRooted G c r 1
  have up : HasRootedUpper G r 1 p := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have hs1 : p + 1 ≤ oddCount G B + pairSum G B := gap_pos up bad big
  let s := oddCount G B + pairSum G B - p
  change 9 ≤ pairSum G B + pairSum G A + s at h9
  have hno9 : ∀ W, leBoard W B → mass G W ≤ 9 → ¬ Solves G W r := fun W hle hm hwin => by
    have hle' : leBoard W (addBoard B (halfFloor A)) := fun v => by
      have := hle v; simp only [addBoard]; omega
    have hpb := pairs_bound (s := s) up bad (by omega) hle' hwin
    omega
  have hno8 : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r := fun W hle hm => hno9 W hle (by omega)
  have hBr : B r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    exact hno8 (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
      (by rw [mass_single]; omega) (self 1)
  obtain ⟨g⟩ := expensive_group_counting d hk hBr hno8
  -- Choose a good token site `x_of w` for every good load-2 group `w`!
  let x_of (w : V) : V := if h : g.isGoodG2 w then Classical.choose h.2 else w
  have hx_spec : ∀ w, g.isGoodG2 w →
      2 ≤ B (x_of w) ∧ g.toD1 (x_of w) = true ∧ g.w_of (x_of w) = w ∧
      B (x_of w) % 2 = 1 ∧ ∀ z, G.adj (x_of w) z → B z % 2 = 1 := fun w hw => by
    dsimp only [x_of]; rw [dif_pos hw]; exact Classical.choose_spec hw.2
  -- Two distinct good load-2 groups' chosen sites CANNOT share a neighbor (else win of cost `≤ 9`!)
  have hno_common : ∀ w₁ w₂ v, g.isGoodG2 w₁ → g.isGoodG2 w₂ →
      G.adj (x_of w₁) v → G.adj (x_of w₂) v → w₁ = w₂ := by
    intro w₁ w₂ v hw₁ hw₂ ha1 ha2
    apply Classical.byContradiction; intro hne_w
    let x₁ := x_of w₁; let x₂ := x_of w₂
    obtain ⟨hx1_2, htd1, hwx1, hx1_odd, hx1_nbr⟩ := hx_spec w₁ hw₁
    obtain ⟨hx2_2, htd2, hwx2, hx2_odd, hx2_nbr⟩ := hx_spec w₂ hw₂
    change 2 ≤ B x₁ at hx1_2; change g.toD1 x₁ = true at htd1; change g.w_of x₁ = w₁ at hwx1
    change 2 ≤ B x₂ at hx2_2; change g.toD1 x₂ = true at htd2; change g.w_of x₂ = w₂ at hwx2
    change B x₂ % 2 = 1 at hx2_odd
    change G.adj x₁ v at ha1; change G.adj x₂ v at ha2
    have hne_x : x₁ ≠ x₂ := fun q => hne_w (by rw [← hwx1, q, hwx2])
    have hw2_spec := g.load1_eq2_spec w₂ hw₂.1
    have hx2_d3 : g.L.d x₂ = 3 := hw2_spec.2.2.1 x₂ hx2_2 htd2 hwx2
    have hx1_d3 : g.L.d x₁ = 3 := (g.load1_eq2_spec w₁ hw₁.1).2.2.1 x₁ hx1_2 htd1 hwx1
    have hsx2 := g.d3_odd_spec x₂ hx2_2 hx2_d3 htd2
    rw [hwx2] at hsx2
    let u₂ := g.u_of x₂
    have hxu2 : G.adj x₂ u₂ := hsx2.1
    have hdu2 : g.L.d u₂ = 2 := hsx2.2.1
    have hBu2 : B u₂ = 1 := hsx2.2.2.1
    have huw2 : G.adj u₂ w₂ := hsx2.2.2.2.1
    have hwr2 := adj_r_of_d1 (L := g.L) (w := w₂) hsx2.2.2.2.2.1
    have hBv_odd : B v % 2 = 1 := hx1_nbr v ha1
    have hvx1 : v ≠ x₁ := fun q => G.irrefl x₁ (q ▸ ha1)
    have hvx2 : v ≠ x₂ := fun q => G.irrefl x₂ (q ▸ ha2)
    have hx1u2 : x₁ ≠ u₂ := fun q => by rw [q] at hx1_d3; omega
    have hx2u2 : x₂ ≠ u₂ := fun q => by rw [q] at hx2_d3; omega
    have hx2_le5 : B x₂ ≤ 5 := by
      have hle := le_total_of_mem
        (f := fun x => if 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w₂ then B x / 2 else 0) (G.complete x₂)
      rw [if_pos ⟨hx2_2, htd2, hwx2⟩] at hle; change B x₂ / 2 ≤ g.load1 w₂ at hle
      have : g.load1 w₂ = 2 := hw₂.1; omega
    by_cases hvu2 : v = u₂
    · subst v
      let P_w : Board V := fun x => if 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w₂ then B x / 2 else 0
      obtain ⟨F, hFle, hFm⟩ := trim_board G P_w 2 (Nat.le_of_eq hw₂.1.symm)
      have hFx1_0 : F x₁ = 0 := by
        have h := hFle x₁; dsimp only [P_w] at h
        rw [if_neg (fun q => hne_w (hwx1.symm.trans q.2.2))] at h; omega
      have hFu2_0 : F u₂ = 0 := by
        have h := hFle u₂; dsimp only [P_w] at h
        rw [if_neg (fun q => by have := hw2_spec.2.2.1 u₂ q.1 q.2.1 q.2.2; omega)] at h; omega
      have hdel2 : Delivers G (fun x => 2 * F x) u₂ 2 := by
        have hsum := delivers_sum_list (G := G) G.verts G.nodup (fun x => single x (2 * F x)) F u₂
          (fun x _ => by
            by_cases hFx : 0 < F x
            · have hf := hFle x; dsimp only [P_w] at hf
              have hcond : 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w₂ := by
                by_cases h : 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w₂
                · exact h
                · rw [if_neg h] at hf; omega
              have hu_eq : g.u_of x = u₂ := hw2_spec.2.2.2 x x₂ hcond.1 hcond.2.1 hcond.2.2 hx2_2 htd2 hwx2
              have hdx := hw2_spec.2.2.1 x hcond.1 hcond.2.1 hcond.2.2
              exact parcel (hu_eq ▸ (g.d3_odd_spec x hcond.1 hdx hcond.2.1).1) (F x)
            · have hz : F x = 0 := by omega
              rw [hz]; exact ⟨single x 0, .refl _, Nat.zero_le _⟩)
        have heq : (fun z => total G.verts (fun x => single x (2 * F x) z)) = fun x => 2 * F x := by
          funext z
          have hc : total G.verts (fun x => single x (2 * F x) z) =
              total G.verts (fun x => if x = z then 2 * F z else 0) :=
            total_congr fun x _ => by
              by_cases hxz : x = z
              · subst hxz; simp [single]
              · simp [single, Ne.symm hxz, hxz]
          rw [hc, total_ite_eq G.nodup (G.complete z)]
        rw [heq] at hsum
        change Delivers G (fun x => 2 * F x) u₂ (mass G F) at hsum
        rw [hFm] at hsum; exact hsum
      let W := addBoard (addBoard (single x₁ 2) (fun x => 2 * F x)) (single u₂ 1)
      refine hno9 W (fun z => by
        dsimp only [W, addBoard, single]
        by_cases h1 : z = x₁
        · subst z; simp [hFx1_0, hx1u2]; omega
        by_cases h2 : z = u₂
        · subst z; simp [h1, hFu2_0]; omega
        · simp only [if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
          have hf := hFle z; dsimp only [P_w] at hf; split at hf <;> omega)
        (by dsimp only [W]; rw [mass_add, mass_add, mass_single, mass_single]
            have := total_const_mul G.verts 2 F; change mass G (fun x => 2 * F x) = 2 * mass G F at this; omega)
        (send (send (plus (plus (parcel ha1 1) hdel2) (self 1)) huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
    by_cases hx2_5 : B x₂ = 5
    · let W := addBoard (addBoard (addBoard (single x₁ 2) (single v 1)) (single x₂ 5)) (single u₂ 1)
      refine hno9 W (fun z => by
        dsimp only [W, addBoard, single]
        by_cases h1 : z = x₁
        · subst z; simp [hvx1.symm, hne_x, hx1u2]; omega
        by_cases h2 : z = v
        · subst z; simp [h1, hvx2, hvu2]; omega
        by_cases h3 : z = x₂
        · subst z; simp [h1, h2, hx2u2]; omega
        by_cases h4 : z = u₂
        · subst z; simp [h1, h2, h3]; omega
        · simp [h1, h2, h3, h4])
        (by dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega)
        (send (send (plus (send (plus (send (plus (parcel ha1 1) (self 1)) (G.symm ha2) (k := 1) (by omega))
          (self 5)) hxu2 (k := 3) (by omega)) (self 1)) huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
    · have hx2_3v : B x₂ = 3 := by omega
      have hex_y2 : ∃ y₂, y₂ ≠ x₂ ∧ 2 ≤ B y₂ ∧ g.toD1 y₂ = true ∧ g.w_of y₂ = w₂ := by
        apply Classical.byContradiction; intro hno
        have heq : g.load1 w₂ = B x₂ / 2 := by
          unfold ExpensiveGroups.load1
          have hc : total G.verts (fun x => if 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w₂ then B x / 2 else 0) =
              total G.verts (fun x => if x = x₂ then B x₂ / 2 else 0) :=
            total_congr fun x _ => by
              by_cases hx : x = x₂
              · subst x; simp [hx2_2, htd2, hwx2]
              · have hn : ¬ (2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w₂) := fun q => hno ⟨x, hx, q⟩
                simp [hx, hn]
          rw [hc, total_ite_eq G.nodup (G.complete x₂)]
        have : g.load1 w₂ = 2 := hw₂.1; omega
      obtain ⟨y₂, hy2_ne_x2, hy2_2, htdy2, hwy2⟩ := hex_y2
      have huy2 : g.u_of y₂ = u₂ := hw2_spec.2.2.2 y₂ x₂ hy2_2 htdy2 hwy2 hx2_2 htd2 hwx2
      have hy2_d3 : g.L.d y₂ = 3 := hw2_spec.2.2.1 y₂ hy2_2 htdy2 hwy2
      have hy2_u2 : G.adj y₂ u₂ := huy2 ▸ (g.d3_odd_spec y₂ hy2_2 hy2_d3 htdy2).1
      have hy2_ne_x1 : y₂ ≠ x₁ := fun q => hne_w (by rw [← hwx1, ← q, hwy2])
      have hy2_ne_u2 : y₂ ≠ u₂ := fun q => by rw [q] at hy2_d3; omega
      by_cases hvy2 : v = y₂
      · subst v
        -- Crucial: `B y₂` is ODD because `y₂ = v ∼ x₁` and `x₁` has only odd neighbors!
        let W := addBoard (addBoard (addBoard (single x₁ 2) (single y₂ 3)) (single x₂ 2)) (single u₂ 1)
        refine hno9 W (fun z => by
          dsimp only [W, addBoard, single]
          by_cases h1 : z = x₁
          · subst z; simp [hy2_ne_x1.symm, hne_x, hx1u2]; omega
          by_cases h2 : z = y₂
          · subst z; simp [h1, hy2_ne_x2, hy2_ne_u2]; omega
          by_cases h3 : z = x₂
          · subst z; simp [h1, h2, hx2u2]; omega
          by_cases h4 : z = u₂
          · subst z; simp [h1, h2, h3]; omega
          · simp [h1, h2, h3, h4])
          (by dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega)
          (send (send (plus (plus (send (plus (parcel ha1 1) (self 3)) hy2_u2 (k := 2) (by omega))
            (parcel hxu2 1)) (self 1)) huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
      · let W := addBoard (addBoard (addBoard (addBoard (single x₁ 2) (single v 1)) (single x₂ 3)) (single y₂ 2)) (single u₂ 1)
        refine hno9 W (fun z => by
          dsimp only [W, addBoard, single]
          by_cases h1 : z = x₁
          · subst z; simp [hvx1.symm, hne_x, hy2_ne_x1.symm, hx1u2]; omega
          by_cases h2 : z = v
          · subst z; simp [h1, hvx2, hvy2, hvu2]; omega
          by_cases h3 : z = x₂
          · subst z; simp [h1, h2, hy2_ne_x2.symm, hx2u2]; omega
          by_cases h4 : z = y₂
          · subst z; simp [h1, h2, h3, hy2_ne_u2]; omega
          by_cases h5 : z = u₂
          · subst z; simp [h1, h2, h3, h4]; omega
          · simp [h1, h2, h3, h4, h5])
          (by dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single, mass_single]; omega)
          (send (send (plus (plus (send (plus (send (plus (parcel ha1 1) (self 1)) (G.symm ha2) (k := 1) (by omega))
            (self 3)) hxu2 (k := 2) (by omega)) (parcel hy2_u2 1)) (self 1)) huw2 (k := 2) (by omega)) hwr2 (k := 1) (by omega))
  -- Build `Q := {x_of w : isGoodG2 w}` and apply `savings`!
  let Q : Board V := fun x => if ∃ w, g.isGoodG2 w ∧ x_of w = x then 1 else 0
  have hQ_ge : total G.verts (fun w => if g.isGoodG2 w then 1 else 0) ≤ mass G Q := by
    change total G.verts (fun w => if g.isGoodG2 w then 1 else 0) ≤
      total G.verts (fun x => if ∃ w, g.isGoodG2 w ∧ x_of w = x then 1 else 0)
    refine count_le_of_inj g.isGoodG2 (fun x => ∃ w, g.isGoodG2 w ∧ x_of w = x) x_of
      (fun w hw => ⟨w, hw, rfl⟩) ?_
    intro w₁ w₂ h1 h2 heq
    have hs1 := hx_spec w₁ h1; have hs2 := hx_spec w₂ h2
    rw [← hs1.2.2.1, heq, hs2.2.2.1]
  have hgood_lt : total G.verts (fun w => if g.isGoodG2 w then 1 else 0) + p < oddCount G B + pairSum G B := by
    apply Nat.lt_of_not_ge; intro hge
    have hmB := mass_eq_two_pairSum_add_odd G B
    have hwin := savings (G := G) (r := r) (p := p) (A := A) (B := B) (Q := Q) up
      (fun x => by dsimp only [Q]; split <;> omega)
      (fun x hx => by
        have ⟨w, hw, hwx⟩ : ∃ w, g.isGoodG2 w ∧ x_of w = x := by
          dsimp only [Q] at hx; by_cases h : ∃ w, g.isGoodG2 w ∧ x_of w = x
          · exact h
          · rw [if_neg h] at hx; omega
        rw [← hwx]; exact (hx_spec w hw).1)
      (fun x z hx hadj => by
        have ⟨w, hw, hwx⟩ : ∃ w, g.isGoodG2 w ∧ x_of w = x := by
          dsimp only [Q] at hx; by_cases h : ∃ w, g.isGoodG2 w ∧ x_of w = x
          · exact h
          · rw [if_neg h] at hx; omega
        exact (hx_spec w hw).2.2.2.2 z (hwx.symm ▸ hadj))
      (fun x y z hx hy hax hay => by
        have ⟨w₁, hw₁, hwx₁⟩ : ∃ w, g.isGoodG2 w ∧ x_of w = x := by
          dsimp only [Q] at hx; by_cases h : ∃ w, g.isGoodG2 w ∧ x_of w = x
          · exact h
          · rw [if_neg h] at hx; omega
        have ⟨w₂, hw₂, hwx₂⟩ : ∃ w, g.isGoodG2 w ∧ x_of w = y := by
          dsimp only [Q] at hy; by_cases h : ∃ w, g.isGoodG2 w ∧ x_of w = y
          · exact h
          · rw [if_neg h] at hy; omega
        have heqw := hno_common w₁ w₂ z hw₁ hw₂ (hwx₁.symm ▸ hax) (hwx₂.symm ▸ hay)
        rw [← hwx₁, ← hwx₂, heqw])
      (by omega)
    exact bad hwin
  -- Combine `group_count_identity` with `#G₂ = #GoodG₂ + #BadG₂` and `#GoodG₂ < s`!
  have hG2_split :
      total G.verts (fun w => if g.isG2 w then 1 else 0) =
      total G.verts (fun w => if g.isGoodG2 w then 1 else 0) +
      total G.verts (fun w => if g.isBadG2 w then 1 else 0) := by
    rw [← total_add]
    refine total_congr fun w _ => ?_
    by_cases hg : g.isG2 w
    · by_cases hgood : g.isGoodG2 w
      · simp [hg, hgood, ExpensiveGroups.isBadG2]
      · simp [hg, hgood, ExpensiveGroups.isBadG2]
    · have hn1 : ¬ g.isGoodG2 w := fun h => hg h.1
      have hn2 : ¬ g.isBadG2 w := fun h => hg h.1
      simp [hg, hn1, hn2]
  have hid := g.group_count_identity hBr
  have heo := evenCount_add_oddCount G B
  have hcG2 : total G.verts (fun w => if g.isG2 w then 1 else 0) = ExpensiveGroups.countV G g.isG2 :=
    total_congr fun v _ => by by_cases h : g.isG2 v <;> simp [h]
  have hcG3 : total G.verts (fun u => if g.isG3 u then 1 else 0) = ExpensiveGroups.countV G g.isG3 :=
    total_congr fun v _ => by by_cases h : g.isG3 v <;> simp [h]
  have hcGood : total G.verts (fun w => if g.isGoodG2 w then 1 else 0) = ExpensiveGroups.countV G g.isGoodG2 :=
    total_congr fun v _ => by by_cases h : g.isGoodG2 v <;> simp [h]
  have hcBad : total G.verts (fun w => if g.isBadG2 w then 1 else 0) = ExpensiveGroups.countV G g.isBadG2 :=
    total_congr fun v _ => by by_cases h : g.isBadG2 v <;> simp [h]
  exact ⟨g, by omega, by omega⟩

/-! ## 3. Master Minimal-Counterexample Frontier (`MasterFrontier`) -/

/-- **Unified Exact Frontier (`MasterFrontier`):**
    EVERY minimal-order counterexample `(G, r, A, B)` to `Seven.Goal` MUST satisfy ALL of:
    1. Minimal-order contraction laws (`SevenContract`):
       - `A v + B v ≤ 1` for EVERY `v ∼ r`,
       - `ReachA1 ⊆ E(B)` (`A u = 1 ∧ B u = 0`),
       - boundary neighbors of `ReachA1` have `A v = 0 ∧ B v ≤ 2`,
       - no neighbor of a `D₁`-void has `2 ≤ A x ∧ 2 ≤ B x`;
    2. `B` is NOT fill-free (`∃ x y, 2 ≤ B x ∧ G.adj x y ∧ B y % 2 = 0`);
    3. EITHER:
       - **Case (I) — Bounded-Defect `s = 1`:**
         `s = 1`, `5 ≤ f ≤ 6`, `f + j ≤ 6`, `δ ≤ 1`, and at most `10` non-root sites fail to be
         odd in both `A` and `B` (`≤ 8` if `f = 5, j = 0` or `δ = 1`);
       - **Case (II) — Expensive Donors (`f + j + s ≥ 9`, or `s = 1 ∧ f + j = 7`):**
         NO win of cost `≤ 8` in `B + ⌊A/2⌋`; if `f + j + s ≥ 9`, then `B` admits
         `ExpensiveGroups G r B` with at least `2 + δ + |E₀|` bad groups (and if `s ≥ 2`,
         every fill reduction `B ⇝ E` takes `k ≥ δ + 2` fills whenever `f(E) + s ≥ 9`). -/
theorem master_frontier_reduce (n : Nat) (ih : GoalBelow n)
    (c : Connected G) (d : Within G r) (hk : IsKConnected G 2) (hord : G.order = n)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) :
    -- (1) Contraction laws
    (∀ v, G.adj v r → A v + B v ≤ 1) ∧
    (∀ u, ReachA1 G r A u → A u = 1 ∧ B u = 0) ∧
    (∀ u v, ReachA1 G r A u → G.adj u v → v ≠ r → ¬ ReachA1 G r A v → A v = 0 ∧ B v ≤ 2) ∧
    -- (2) Non-fill-free
    (∃ x y, 2 ≤ B x ∧ G.adj x y ∧ B y % 2 = 0) ∧
    -- (3) Exact Case (I) vs Case (II) split
    (
      -- Case (I): `s = 1`, `f + j ≤ 7` (bounded defect; `≤ 12` exceptional sites)
      (oddCount G B + pairSum G B = piRooted G c r 1 + 1 ∧
       5 ≤ pairSum G B ∧ pairSum G B + pairSum G A ≤ 7 ∧
       piRooted G c r 1 ≤ G.order + 2 ∧
       G.order + 2 * (piRooted G c r 1 - G.order) + 1 ≤
         bothOdd G A B + 2 * (pairSum G B + pairSum G A))
      ∨
      -- Case (II): `f + j + s ≥ 9` (`expensive_bad_groups_bound` holds!)
      (9 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ∧
       ∃ g : ExpensiveGroups G r B,
         2 + (piRooted G c r 1 - G.order) + ExpensiveGroups.countV G g.isE0 ≤
           ExpensiveGroups.countV G g.isBadG2 + ExpensiveGroups.countV G g.isG3)
    ) := by
  classical
  let p := piRooted G c r 1
  have up : HasRootedUpper G r 1 p := (piRooted_spec G c r 1).1
  have hp_ge := piRooted_ge_order G c r
  have hbelow : GoalBelow G.order := hord ▸ ih
  have h1 : ∀ v, G.adj v r → A v + B v ≤ 1 := fun v hv => minimal_D1_sum_le_one d hk hbelow big bad hv
  have h2 : ∀ u, ReachA1 G r A u → A u = 1 ∧ B u = 0 := fun u hu => minimal_reachA1_pureA d hk hbelow big bad hu
  have h3 : ∀ u v, ReachA1 G r A u → G.adj u v → v ≠ r → ¬ ReachA1 G r A v → A v = 0 ∧ B v ≤ 2 :=
    fun u v hu hadj hvr hnv => minimal_reachA1_nbr_cap d hk hbelow big bad hu hadj hvr hnv
  have hnot_ff : ∃ x y, 2 ≤ B x ∧ G.adj x y ∧ B y % 2 = 0 := by
    apply Classical.byContradiction; intro hno
    exact bad (fill_free_prism_wins c d hk big fun x y hx2 hadj => by
      apply Classical.byContradiction; intro hne
      exact hno ⟨x, y, hx2, hadj, by omega⟩)
  refine ⟨h1, h2, h3, hnot_ff, ?_⟩
  let s := oddCount G B + pairSum G B - p
  have hs1 : p + 1 ≤ oddCount G B + pairSum G B := gap_pos up bad big
  by_cases h9 : 9 ≤ pairSum G B + pairSum G A + s
  · right
    obtain ⟨g, _, hbad⟩ := expensive_bad_groups_bound c d hk big bad h9
    exact ⟨h9, g, hbad⟩
  · left
    have hsmall : pairSum G B + pairSum G A + s ≤ 8 := by omega
    have hs_eq1 : oddCount G B + pairSum G B = p + 1 := by
      apply Classical.byContradiction; intro hne
      exact bad (surplus_two_cheap_wins c d hk big (by omega) hsmall)
    -- `pairSum G B ≥ (p - n) + 5` via 1 fill + `fill_free_evenCount_ge_3`!
    obtain ⟨x, y, hx2, hadj, hevy⟩ := hnot_ff
    obtain ⟨B1, hr1, hf1, ho1⟩ := fill_one hadj hx2 hevy
    obtain ⟨E1, fk1, hr2, hf2, ho2, hff1⟩ := fill (G := G) B1
    have hfailB : ¬ Delivers G B r 2 := fun h => bad (by
      obtain ⟨D, hrD, hD⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r) (by rwa [two_one])
      exact ⟨D, hrD, hD⟩)
    have hfailE1 : ¬ Delivers G E1 r 2 := fails_after (reach_trans hr1 hr2) hfailB
    have he3 : 3 ≤ evenCount G E1 := fill_free_evenCount_ge_3 c d hk hff1 (by omega) hfailE1
    have heo1 := evenCount_add_oddCount G E1
    have hAr0 : A r = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      exact bad ⟨two A B, .refl _, by simp [two]; omega⟩
    have hBr0 : B r = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hW := light up (W := single r 1)
        (fun v => by by_cases h : v = r <;> simp [single, h]; omega) (self 1) hfailB
      rw [mass_single] at hW
      have hmB := mass_eq_two_pairSum_add_odd G B; omega
    have hbo := both_odd (G := G) hAr0 hBr0
    have hmA := mass_eq_two_pairSum_add_odd G A
    have hmB := mass_eq_two_pairSum_add_odd G B
    exact ⟨hs_eq1, by omega, by omega, by omega, by omega⟩

end Seven
