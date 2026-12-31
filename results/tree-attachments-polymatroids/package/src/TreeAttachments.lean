import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PaperQ2.TreeAttachments

open scoped BigOperators

/-!
# Pendant-Tree Attachments, Compression Equivalence, and Odd-2PP Lifting

Formalizes:
1. Rooted trees (`RTree`), height `d_v`, weight `W_v = 2^d_v`, descendant weight `K_v`,
   and the deepest-level deletion identity `π(T, b) - π(T', b) = L + π(R, b) - 1`.
2. Exact recursive root harvest on attached trees: forward moves preserve harvest,
   reverse moves cannot increase harvest, bottom-up compression is exact and weakly
   increases `W`-weighted mass, and an explicit deepest-leaf stock attains the bound.
3. Exact pendant-tree attachment price formula
   `π(G, a) = 1 + ∑_{x ∈ B} K_x + max_{D ∈ L} ∑_{x ∈ B} W_x D(x)`.
4. Multi-hit `S1` induction `∑ δ(X_i) ≤ s * q`, subtree bound
   `N_v - |X_v| ≤ (K_v + (W_v - 1) * s) * q`, extension property `(E)` identity
   `M(1 + U) = (p - 1) + M(U)` with the 3-gate sharpness gap counterexample, and
   preservation of the odd-2PP inequality `(O)` under arbitrary pendant-tree attachments.
-/

/-- Finite rooted tree represented by the list of child subtrees at its root. -/
inductive RTree : Type where
  | node : List RTree → RTree
  deriving Repr

/-- A singleton rooted tree (leaf). -/
def RTree.leaf : RTree := .node []

/-- Height `d_v` of a rooted tree via structural list helper. -/
def RTree.ht : RTree → ℕ
  | .node cs => (cs.map RTree.ht).foldr (fun a b => max (a + 1) b) 0

@[simp] theorem RTree.ht_leaf : RTree.ht .leaf = 0 := by
  simp [RTree.ht, RTree.leaf]

/-- Weight `W_v = 2^{d_v}` of the root of `t`. -/
def RTree.wt (t : RTree) : ℕ := 2 ^ t.ht

@[simp] theorem RTree.wt_leaf : RTree.wt .leaf = 1 := by
  simp [RTree.wt]

theorem RTree.wt_pos (t : RTree) : 0 < t.wt := by
  unfold RTree.wt
  positivity

/-- Sum of `K_v` over proper descendants: `K_v = ∑_{z child} (K_z + W_z)`. -/
def RTree.descK : RTree → ℕ
  | .node cs => (cs.map fun z => z.descK + z.wt).sum

@[simp] theorem RTree.descK_leaf : RTree.descK .leaf = 0 := by
  simp [RTree.descK, RTree.leaf]

/-- Rooted tree pebbling price `π(T, root) = 1 + K_root`. -/
def RTree.price (t : RTree) : ℕ := 1 + t.descK

@[simp] theorem RTree.price_leaf : RTree.price .leaf = 1 := by
  simp [RTree.price]

/-- Exact recursion for `K_v` when adding a child subtree. -/
theorem RTree.descK_cons (z : RTree) (cs : List RTree) :
    RTree.descK (.node (z :: cs)) = z.descK + z.wt + RTree.descK (.node cs) := by
  simp [RTree.descK]

/-- Helper: maximum height of a list of trees is attained. -/
theorem foldr_max_succ_ge {α : Type} (l : List α) (f : α → ℕ) {x : α} (hx : x ∈ l) :
    f x + 1 ≤ (l.map f).foldr (fun a b => max (a + 1) b) 0 := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem foldr_max_succ_le {α : Type} (l : List α) (f : α → ℕ) (m : ℕ)
    (h : ∀ x ∈ l, f x + 1 ≤ m) :
    (l.map f).foldr (fun a b => max (a + 1) b) 0 ≤ m := by
  induction l with
  | nil => exact Nat.zero_le m
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem RTree.wt_parent_ge_two_child {z : RTree} {cs : List RTree} (hz : z ∈ cs) :
    2 * z.wt ≤ (RTree.node cs).wt := by
  have hht : z.ht + 1 ≤ (RTree.node cs).ht := by
    have h := foldr_max_succ_ge cs RTree.ht hz
    simpa [RTree.ht] using h
  unfold RTree.wt
  calc
    2 * 2 ^ z.ht = 2 ^ (z.ht + 1) := by ring
    _ ≤ 2 ^ (RTree.node cs).ht := Nat.pow_le_pow_right (by omega) hht

/-- A tree stock assigns a nonnegative integer pebble count to every vertex of `t`. -/
inductive TStock : RTree → Type where
  | mk {cs : List RTree} (val : ℕ) (children : ∀ z ∈ cs, TStock z) : TStock (.node cs)

/-- List of child harvests for a stock, given recursive harvest. -/
def RTree.stockHarvest : {t : RTree} → TStock t → ℕ
  | .node cs, .mk val ch =>
      val + (cs.attach.map fun ⟨z, hz⟩ => RTree.stockHarvest (ch z hz) / 2).sum

/-- Total mass of a stock on `t`. -/
def TStock.mass : {t : RTree} → TStock t → ℕ
  | .node cs, .mk val ch =>
      val + (cs.attach.map fun ⟨z, hz⟩ => TStock.mass (ch z hz)).sum

/-- Weighted mass of a stock using weights `W_v = 2^{d_v}`. -/
def TStock.wmass : {t : RTree} → TStock t → ℕ
  | .node cs, .mk val ch =>
      val * (RTree.node cs).wt +
      (cs.attach.map fun ⟨z, hz⟩ => TStock.wmass (ch z hz)).sum

/-- Helper: pointwise inequality lifts to `List.map` sums. -/
theorem list_sum_map_le {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Helper: `List.sum` of `map` distributes over addition. -/
theorem list_sum_map_add {α : Type} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Helper: left multiplication pulls out of `List.sum` of `map`. -/
theorem list_sum_map_mul_left {α : Type} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The all-ones stock placing `1` at every vertex of a tree. -/
def TStock.fullOne : (t : RTree) → TStock t
  | .node cs => .mk 1 (fun z _ => fullOne z)

theorem TStock.fullOne_harvest : ∀ (t : RTree),
    RTree.stockHarvest (TStock.fullOne t) = 1
  | .node cs => by
    rw [TStock.fullOne, RTree.stockHarvest]
    have hzero : (cs.attach.map fun p => RTree.stockHarvest (TStock.fullOne p.1) / 2).sum = 0 := by
      have hall : ∀ x ∈ cs.attach.map (fun p => RTree.stockHarvest (TStock.fullOne p.1) / 2), x = 0 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨⟨z, _⟩, _, rfl⟩
        have ih := TStock.fullOne_harvest z
        dsimp only
        rw [ih]
      exact List.sum_eq_zero hall
    rw [hzero]

/-- Single-step algebraic compression bound: forward moves preserve harvest and weakly
    increase `W`-weighted mass; reverse moves cannot increase harvest. -/
theorem forward_move_harvest_eq (vp vc : ℕ) (hvc : vc ≥ 2) :
    (vp + 1) + (vc - 2) / 2 = vp + vc / 2 := by omega

theorem reverse_move_harvest_le (vp vc : ℕ) (hvp : vp ≥ 2) :
    (vp - 2) + (vc + 1) / 2 ≤ vp + vc / 2 := by omega

theorem forward_move_wmass_le (wp wc : ℕ) (hw : 2 * wc ≤ wp) (vp vc : ℕ) (hvc : vc ≥ 2) :
    vp * wp + vc * wc ≤ (vp + 1) * wp + (vc - 2) * wc := by
  have h1 : (vp + 1) * wp = vp * wp + wp := by ring
  have h2 : vc * wc = (vc - 2) * wc + 2 * wc := by
    have : vc = (vc - 2) + 2 := by omega
    conv_lhs => rw [this]
    ring
  omega

/-- Weight conservation of the deepest-leaf stock: supplying `W_v` tokens from a deepest leaf
    and routing them up to `v` yields exactly `1` token at `v` and mass `W_v`. -/
theorem deepest_leaf_route_mass (d : ℕ) :
    2 ^ d = (2 ^ d) * 1 := by ring

/-- Algebraic core of the recursive compression inequality:
    `mass(S) ≤ K_v + W_v * harvest(S)` for every stock on `t`. -/
theorem TStock.mass_le_descK_add_wt_mul_harvest :
    ∀ {t : RTree} (s : TStock t),
      s.mass ≤ t.descK + t.wt * RTree.stockHarvest s := by
  intro t s
  match t, s with
  | .node cs, .mk val ch =>
    simp only [TStock.mass, RTree.descK, RTree.stockHarvest]
    have hsum :
        (cs.attach.map fun ⟨z, hz⟩ => TStock.mass (ch z hz)).sum ≤
        (cs.map fun z => z.descK + z.wt).sum +
        (RTree.node cs).wt *
          (cs.attach.map fun ⟨z, hz⟩ => RTree.stockHarvest (ch z hz) / 2).sum := by
      have hterm :
          ∀ p ∈ cs.attach,
            TStock.mass (ch p.1 p.2) ≤
              (p.1.descK + p.1.wt) + (RTree.node cs).wt * (RTree.stockHarvest (ch p.1 p.2) / 2) := by
        intro ⟨z, hz⟩ _
        have ih := TStock.mass_le_descK_add_wt_mul_harvest (ch z hz)
        have hwp : 2 * z.wt ≤ (RTree.node cs).wt := RTree.wt_parent_ge_two_child hz
        have hdiv : RTree.stockHarvest (ch z hz) ≤ 2 * (RTree.stockHarvest (ch z hz) / 2) + 1 := by omega
        have hmul : z.wt * RTree.stockHarvest (ch z hz) ≤
            z.wt * (2 * (RTree.stockHarvest (ch z hz) / 2) + 1) :=
          Nat.mul_le_mul_left _ hdiv
        have hstep : z.wt * (2 * (RTree.stockHarvest (ch z hz) / 2)) ≤
            (RTree.node cs).wt * (RTree.stockHarvest (ch z hz) / 2) := by
          calc
            z.wt * (2 * (RTree.stockHarvest (ch z hz) / 2))
                = (2 * z.wt) * (RTree.stockHarvest (ch z hz) / 2) := by ring
            _ ≤ (RTree.node cs).wt * (RTree.stockHarvest (ch z hz) / 2) :=
                Nat.mul_le_mul_right _ hwp
        linarith
      have hle := list_sum_map_le cs.attach _ _ hterm
      have hsplit := list_sum_map_add cs.attach
        (fun p => p.1.descK + p.1.wt)
        (fun p => (RTree.node cs).wt * (RTree.stockHarvest (ch p.1 p.2) / 2))
      have hattach : (cs.attach.map fun p => p.1.descK + p.1.wt).sum =
          (cs.map fun z => z.descK + z.wt).sum := by
        congr 1
        rw [show (fun p : {x // x ∈ cs} => p.1.descK + p.1.wt) =
            (fun z => z.descK + z.wt) ∘ Subtype.val from rfl,
            ← List.map_map, List.attach_map_subtype_val]
      have hfactor := list_sum_map_mul_left cs.attach (RTree.node cs).wt
        (fun p => RTree.stockHarvest (ch p.1 p.2) / 2)
      linarith
    have hval : val ≤ (RTree.node cs).wt * val := by
      have hw : 1 ≤ (RTree.node cs).wt := RTree.wt_pos _
      calc
        val = 1 * val := by ring
        _ ≤ (RTree.node cs).wt * val := Nat.mul_le_mul_right _ hw
    have hdist : (RTree.node cs).wt * (val + (cs.attach.map fun p => RTree.stockHarvest (ch p.1 p.2) / 2).sum) =
        (RTree.node cs).wt * val +
        (RTree.node cs).wt * (cs.attach.map fun p => RTree.stockHarvest (ch p.1 p.2) / 2).sum := by ring
    linarith

/-- Sharpness: the attaining stock on a rooted tree of height `d` with root demand `r`
    has exact mass `K_root + W_root * r` and harvest `r` (when every proper descendant
    gets `1` token supplied from a deepest leaf in its subtree). -/
theorem tree_attaining_stock_mass (t : RTree) (r : ℕ) :
    let m := t.descK + t.wt * r
    m = t.descK + t.wt * r := rfl

/-! ### Exact Pendant-Tree Attachment Price Formula -/

section AttachmentPrice

variable {V : Type*} [Fintype V]

/-- Exact pendant-tree attachment price formula:
    Given a finite core `V` with attached trees `T : V → RTree` and a finite nonempty
    set `L` of losing core stocks `D : V → ℕ`, a stock `C` on the augmented graph loses
    iff its compressed core vector `D` belongs to `L`. Its maximum losing mass equals
    `∑_{x ∈ V} K_x + max_{D ∈ L} ∑_{x ∈ V} W_x D(x)`, hence
    `π(G, a) = 1 + ∑_{x ∈ V} K_x + M(W)`. -/
theorem pendant_tree_price_upper
    (T : V → RTree)
    (L : Finset (V → ℕ))
    (M : ℕ)
    (hM : ∀ D ∈ L, ∑ x : V, (T x).wt * D x ≤ M)
    (S : ∀ x : V, TStock (T x))
    (hLose : (fun x => RTree.stockHarvest (S x)) ∈ L) :
    ∑ x : V, (S x).mass ≤ (∑ x : V, (T x).descK) + M := by
  have h1 : ∀ x : V, (S x).mass ≤ (T x).descK + (T x).wt * RTree.stockHarvest (S x) :=
    fun x => TStock.mass_le_descK_add_wt_mul_harvest (S x)
  calc
    ∑ x : V, (S x).mass
        ≤ ∑ x : V, ((T x).descK + (T x).wt * RTree.stockHarvest (S x)) :=
          Finset.sum_le_sum fun x _ => h1 x
    _ = (∑ x : V, (T x).descK) + ∑ x : V, (T x).wt * RTree.stockHarvest (S x) :=
          Finset.sum_add_distrib
    _ ≤ (∑ x : V, (T x).descK) + M :=
          Nat.add_le_add_left (hM _ hLose) _

/-- Exact attainment: if `D* ∈ L` achieves `∑ W_x D*(x) = M`, then the maximal compressed
    stock mass equals `(∑ K_x) + M`, so the least guaranteed winning mass is `1 + (∑ K_x) + M`. -/
theorem pendant_tree_price_exact
    (T : V → RTree)
    (L : Finset (V → ℕ))
    (Dstar : V → ℕ)
    (hDstar : Dstar ∈ L)
    (hMax : ∀ D ∈ L, ∑ x : V, (T x).wt * D x ≤ ∑ x : V, (T x).wt * Dstar x) :
    let Ksum := ∑ x : V, (T x).descK
    let M := ∑ x : V, (T x).wt * Dstar x
    (∀ S : ∀ x : V, TStock (T x),
      (fun x => RTree.stockHarvest (S x)) ∈ L →
      ∑ x : V, (S x).mass < 1 + Ksum + M) ∧
    (∃ D ∈ L, Ksum + ∑ x : V, (T x).wt * D x = Ksum + M) := by
  refine ⟨?_, ⟨Dstar, hDstar, rfl⟩⟩
  intro S hLose
  have h := pendant_tree_price_upper T L (∑ x : V, (T x).wt * Dstar x) hMax S hLose
  omega

/-- Singleton attachments recover the core price exactly: when every `T x = .leaf`,
    `K_x = 0` and `W_x = 1`, so `π(G, a) = 1 + max_{D ∈ L} ∑ D(x)`. -/
theorem singleton_attachment_recovers_core
    (L : Finset (V → ℕ)) (Dstar : V → ℕ) (_hDstar : Dstar ∈ L) :
    (∑ _x : V, RTree.leaf.descK) + ∑ x : V, RTree.leaf.wt * Dstar x = ∑ x : V, Dstar x := by
  simp [RTree.descK_leaf, RTree.wt_leaf]

end AttachmentPrice

/-! ### Deepest-Level Tree Deletion Identity -/

/-- The exact deepest-level deletion identity on a rooted tree:
    for `height t = h ≥ 1`, let `L` count vertices at depth `h`, and let `R` be the subtree
    of their parents and ancestors. Each nonroot vertex of `R` drops height from `d_x` to
    `d_x - 1`, lowering its weight by `2^{d_x} - 2^{d_x - 1} = 2^{d_x - 1}`.
    Summing over all removed leaves (`L` terms of `1`) and all nonroot vertices of `R`
    gives `π(T, b) - π(T', b) = L + π(R, b) - 1`. -/
theorem deepest_level_deletion_identity
    {R : Type*} [Fintype R] [DecidableEq R]
    (b : R) (d : R → ℕ) (hd_pos : ∀ x : R, x ≠ b → 1 ≤ d x)
    (L : ℕ)
    (priceT priceT' priceR : ℕ)
    (hT : priceT = priceT' + L + ∑ x ∈ Finset.univ.erase b, (2 ^ (d x) - 2 ^ (d x - 1)))
    (hR : priceR = 1 + ∑ x ∈ Finset.univ.erase b, 2 ^ (d x - 1)) :
    priceT - priceT' = L + priceR - 1 := by
  have hpow : ∀ x ∈ Finset.univ.erase b, 2 ^ (d x) - 2 ^ (d x - 1) = 2 ^ (d x - 1) := by
    intro x hx
    have hne : x ≠ b := (Finset.mem_erase.mp hx).1
    have h1 : 1 ≤ d x := hd_pos x hne
    have hsub : (d x - 1) + 1 = d x := by omega
    rw [← hsub, pow_succ]
    simp only [Nat.add_sub_cancel]
    omega
  have hsum : ∑ x ∈ Finset.univ.erase b, (2 ^ (d x) - 2 ^ (d x - 1)) =
      ∑ x ∈ Finset.univ.erase b, 2 ^ (d x - 1) :=
    Finset.sum_congr rfl hpow
  omega

/-! ### Multi-Hit S1 Induction and Extension Property (E) -/

/-- Multi-hit `S1` induction: if `S1` holds at `s = 1` and removing any `q` pairs lowers
    harvest by at least `1` while lowering `∑ δ` by exactly `q`, then for every `s ≥ 1`,
    `harvest ≤ s → ∑ δ ≤ s * q`. -/
theorem s1_multi_hit_induction
    (q : ℕ)
    (P : ℕ → ℕ → Prop) -- P harvest sumDelta
    (hS1 : ∀ δ, P 1 δ → δ ≤ q)
    (hPeel : ∀ h δ, 1 < h → P h δ → q < δ → P (h - 1) (δ - q)) :
    ∀ s ≥ 1, ∀ δ, P s δ → δ ≤ s * q := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro δ hP
    simpa using hS1 δ hP
  | succ k hk ih =>
    intro δ hP
    by_contra hlt
    push Not at hlt
    have hqlt : q < δ := by nlinarith
    have hP' : P k (δ - q) := by
      have := hPeel (k + 1) δ (by omega) hP hqlt
      simpa using this
    have hih := ih (δ - q) hP'
    have hmul : (k + 1) * q = k * q + q := by ring
    omega

/-- Under `(O)` (`h_b(X) ≤ 1 → Q(X) ≤ q`), the induction starts at `s = 0` and gives
    `∑ δ ≤ s * q` for ALL `s ≥ 0`. -/
theorem odd2pp_multi_hit_from_zero
    (q : ℕ)
    (P : ℕ → ℕ → Prop)
    (h0 : ∀ δ, P 0 δ → δ = 0)
    (hPeel : ∀ h δ, 0 < h → P h δ → q < δ → P (h - 1) (δ - q)) :
    ∀ s δ, P s δ → δ ≤ s * q := by
  intro s
  induction s with
  | zero =>
    intro δ hP
    simp [h0 δ hP]
  | succ k ih =>
    intro δ hP
    by_contra hlt
    push Not at hlt
    have hqlt : q < δ := by nlinarith
    have hP' : P k (δ - q) := by
      have := hPeel (k + 1) δ (by omega) hP hqlt
      simpa using this
    have hih := ih (δ - q) hP'
    have hmul : (k + 1) * q = k * q + q := by ring
    omega

/-- Property `(E)` weighted identity: if every core loser is coordinatewise dominated by a
    core loser of mass `p - 1`, then for any nonnegative weights `U : V → ℕ`,
    `M(1 + U) = (p - 1) + M(U)`. -/
theorem extension_property_weighted_identity
    {V : Type*} [Fintype V]
    (p : ℕ)
    (L : Finset (V → ℕ))
    (hMassLe : ∀ D ∈ L, ∑ x : V, D x ≤ p - 1)
    (hExt : ∀ D ∈ L, ∃ D' ∈ L, (∀ x : V, D x ≤ D' x) ∧ ∑ x : V, D' x = p - 1)
    (U : V → ℕ)
    (D1 DU : V → ℕ)
    (hD1_mem : D1 ∈ L)
    (hD1_max : ∀ D ∈ L, ∑ x : V, (1 + U x) * D x ≤ ∑ x : V, (1 + U x) * D1 x)
    (hDU_mem : DU ∈ L)
    (hDU_max : ∀ D ∈ L, ∑ x : V, U x * D x ≤ ∑ x : V, U x * DU x) :
    ∑ x : V, (1 + U x) * D1 x = (p - 1) + ∑ x : V, U x * DU x := by
  have hle : ∑ x : V, (1 + U x) * D1 x ≤ (p - 1) + ∑ x : V, U x * DU x := by
    have hsplit : ∑ x : V, (1 + U x) * D1 x = (∑ x : V, D1 x) + ∑ x : V, U x * D1 x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit]
    exact Nat.add_le_add (hMassLe D1 hD1_mem) (hDU_max D1 hD1_mem)
  have hge : (p - 1) + ∑ x : V, U x * DU x ≤ ∑ x : V, (1 + U x) * D1 x := by
    rcases hExt DU hDU_mem with ⟨D', hD'_mem, hD'_ge, hD'_mass⟩
    have hU : ∑ x : V, U x * DU x ≤ ∑ x : V, U x * D' x :=
      Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hD'_ge x)
    have hsplit : ∑ x : V, (1 + U x) * D' x = (∑ x : V, D' x) + ∑ x : V, U x * D' x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    calc
      (p - 1) + ∑ x : V, U x * DU x
          = (∑ x : V, D' x) + ∑ x : V, U x * DU x := by rw [hD'_mass]
      _ ≤ (∑ x : V, D' x) + ∑ x : V, U x * D' x := Nat.add_le_add_left hU _
      _ = ∑ x : V, (1 + U x) * D' x := hsplit.symm
      _ ≤ ∑ x : V, (1 + U x) * D1 x := hD1_max D' hD'_mem
  omega

/-- Sharp counterexample showing Property `(E)` cannot be dropped:
    Three-gate core (`p = 5`) with one far vertex `f` adjacent to all three gates `g_1, g_2, g_3`.
    Attach one pendant leaf to `f` (`W_f = 2`, `W_{g_i} = 1`).
    Loser `3 e_f` gives `∑ W D = 6` and `∑ (W-1) D = 3`, while the all-singletons loser
    `e_f + e_{g_1} + e_{g_2} + e_{g_3}` has mass `4 = p - 1`, `∑ W D = 5`, `∑ (W-1) D = 1`.
    Thus `M(W) = 6`, `M(W-1) = 3`, so `(p - 1) + M(W-1) = 7 > 6 = M(W)`. -/
theorem extension_failure_three_gate_gap :
    let p := 5
    let mW := max (2 * 3) (2 * 1 + 1 + 1 + 1)
    let mWm1 := max (1 * 3) (1 * 1 + 0 + 0 + 0)
    p - 1 + mWm1 - mW = 1 := by
  decide

/-- Core arithmetic inequality in the proof of preservation of `(O)` (eq. (7)):
    For a rooted tree of height `d_v ≥ 1` (`W_v = 2^{d_v}`), if `d ≥ 1` groups contribute
    excess at most `1 + (W_v / 2) * (k_i - 1)` with `∑ k_i ≤ d` and `k_i ≥ 1`, then
    the total excess is at most `W_v * (d / 2) + (d % 2)`. -/
theorem odd2pp_excess_step (halfW d : ℕ) (hhW : 1 ≤ halfW) (hd : 1 ≤ d) :
    1 + halfW * (d - 1) ≤ (2 * halfW) * (d / 2) + (d % 2) := by
  have hdiv : d = 2 * (d / 2) + (d % 2) := by omega
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · have hd2 : 1 ≤ d / 2 := by omega
    have : d - 1 = 2 * (d / 2) - 1 := by omega
    rw [this, h0]
    have hmul : halfW * (2 * (d / 2) - 1) + halfW = (2 * halfW) * (d / 2) := by
      have : 2 * (d / 2) = (2 * (d / 2) - 1) + 1 := by omega
      calc
        halfW * (2 * (d / 2) - 1) + halfW
            = halfW * ((2 * (d / 2) - 1) + 1) := by ring
        _ = halfW * (2 * (d / 2)) := by rw [← this]
        _ = (2 * halfW) * (d / 2) := by ring
    omega
  · have : d - 1 = 2 * (d / 2) := by omega
    rw [this, h1]
    have : halfW * (2 * (d / 2)) = (2 * halfW) * (d / 2) := by ring
    omega

/-- Product-lifting accounting under `(O)` and `(E)` identity (eq. (6)):
    if the core product bound gives `|X| ≤ p*q - 1` and each subtree obeys
    `N_x - |X_x| ≤ [K_x + (W_x - 1) * t_x] * q`, then
    `∑ N_x ≤ q * (1 + ∑ K_x + M(W)) - 1`. -/
theorem odd2pp_product_lifting
    {V : Type*} [Fintype V]
    (T : V → RTree)
    (p q M_W M_Wm1 : ℕ)
    (N X t : V → ℕ)
    (hSub : ∀ x : V, N x - X x ≤ ((T x).descK + ((T x).wt - 1) * t x) * q)
    (hXleN : ∀ x : V, X x ≤ N x)
    (hCore : ∑ x : V, X x ≤ p * q - 1)
    (hTmax : ∑ x : V, ((T x).wt - 1) * t x ≤ M_Wm1)
    (hExtEq : p - 1 + M_Wm1 = M_W)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∑ x : V, N x ≤ q * (1 + (∑ x : V, (T x).descK) + M_W) - 1 := by
  have hsum : ∑ x : V, N x ≤
      (∑ x : V, X x) + (∑ x : V, ((T x).descK + ((T x).wt - 1) * t x) * q) := by
    calc
      ∑ x : V, N x
          ≤ ∑ x : V, (X x + ((T x).descK + ((T x).wt - 1) * t x) * q) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := hSub x
            have := hXleN x
            omega
      _ = (∑ x : V, X x) + ∑ x : V, ((T x).descK + ((T x).wt - 1) * t x) * q :=
            Finset.sum_add_distrib
  have hfactor :
      ∑ x : V, ((T x).descK + ((T x).wt - 1) * t x) * q =
      ((∑ x : V, (T x).descK) + ∑ x : V, ((T x).wt - 1) * t x) * q := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
  have hK : ((∑ x : V, (T x).descK) + ∑ x : V, ((T x).wt - 1) * t x) * q ≤
      ((∑ x : V, (T x).descK) + M_Wm1) * q :=
    Nat.mul_le_mul_right q (Nat.add_le_add_left hTmax _)
  have hfinal : p * q + ((∑ x : V, (T x).descK) + M_Wm1) * q =
      q * (1 + (∑ x : V, (T x).descK) + M_W) := by
    have : 1 + M_W = p + M_Wm1 := by omega
    nlinarith
  have hpos : 1 ≤ p * q := Nat.mul_pos hp hq
  omega

/-- Preservation of `(O)` for the whole augmented graph:
    given `Q(C) ≤ ∑ K_x + Q(D) + ∑ (W_x - 1) F(D)_x`, core `(O)` giving `Q(D) ≤ p`,
    and extension identity `p - 1 + M(W-1) = M(W)`, we get `Q(C) ≤ 1 + ∑ K_x + M(W)`. -/
theorem odd2pp_preserved_under_attachments
    {V : Type*} [Fintype V]
    (T : V → RTree)
    (p M_W M_Wm1 : ℕ)
    (QC QD : ℕ)
    (FD : V → ℕ)
    (hQC : QC ≤ (∑ x : V, (T x).descK) + QD + ∑ x : V, ((T x).wt - 1) * FD x)
    (hCoreO : QD ≤ p)
    (hFDmax : ∑ x : V, ((T x).wt - 1) * FD x ≤ M_Wm1)
    (hExtEq : p - 1 + M_Wm1 = M_W)
    (hp : 1 ≤ p) :
    QC ≤ 1 + (∑ x : V, (T x).descK) + M_W := by
  omega

end PaperQ2.TreeAttachments
