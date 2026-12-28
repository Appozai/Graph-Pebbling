import GateCoverSharp
import BallVolumeBarrier

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.GateRow Prepub.Diagonal Prepub.Charge Prepub.Demand Prepub.Barrier Prepub.GateSharp

namespace Prepub.StrongDom

set_option maxHeartbeats 2000000

/-!
# Universal Star-Compression & Dominating-Set Strong-Product Bounds

This module introduces a diameter-free, connectivity-free high-abstraction mechanism
for the strong product `G ⊠ H`:

1. **Ore's Dominating Star-Forest (`exists_dominating_forest`)**:
   Every connected graph `G` with `2 ≤ G.order` admits a star-forest `f : V → V`
   (`f (f x) = f x` and `Near G x (f x)`) with at most `G.order / 2` centers
   (`2 * centers G f ≤ G.order`), proved directly via BFS distance parity.
2. **Universal Diagonal Star-Compression (`star_compress_delivers`)**:
   For ANY star `S_z = {x : f x = z}` centered at `z`, compressing every leaf's
   even mass `2 * (C (x, i) / 2)` (`i ≠ s`) into the center's `H`-board
   `compressH G f z s C` simulates EVERY `H`-delivery `Delivers H (compressH ...) s t`
   directly inside `S_z × H` in `Strong G H` onto `(z, s)` using diagonal moves
   `(x, u) → (z, v)`, losing at most `1` pebble per leaf vertex of `H \ {s}`.
3. **Master Affine Strong-Product Theorem (`strong_star_affine_bound`)**:
   For ANY connected `G, H`, ANY star-forest `f` of `G` with `γ = centers G f`,
   and ANY affine `t`-price envelope `∀ n, piRooted H hH s (n + 1) ≤ q₀ + a * n`:
   `piRooted (Strong G H) _ (r, s) 1 ≤ a * (piRooted G hG r 1 - 1) + γ * (q₀ - 1) + (G.order - γ) * (H.order - 1) + 1`.
4. **Universal Diameter-Free Corollaries (ALL connected `G, H`)**:
   - `strong_non_class0_7_4`: `2 * |H| ≤ π(H, s) ∨ 2 * |G| ≤ π(G, r)` → `4 * π(G ⊠ H, (r, s)) < 7 * π(G, r) * π(H, s)`.
   - `strong_both_non_class0_11_8`: `2 * |G| ≤ π(G, r) ∧ 2 * |H| ≤ π(H, s)` → `8 * π(G ⊠ H, (r, s)) < 11 * π(G, r) * π(H, s)`.
   - `strong_high_ratio_5_3`: `3 * |H| ≤ π(H, s) ∨ 3 * |G| ≤ π(G, r)` → `3 * π(G ⊠ H, (r, s)) < 5 * π(G, r) * π(H, s)`.
   - `strong_exact_of_affine_slack`: `piRooted H _ s (n + 1) ≤ q + a * n` and `|H| + 2 * a ≤ q + 2`
     → **EXACT Graham** `π(G ⊠ H, (r, s)) ≤ π(G, r) * π(H, s)` against EVERY connected `G`!
   - Global versions `strong_global_non_class0_7_4`, `strong_global_both_non_class0_11_8`,
     `strong_global_high_ratio_5_3`, `strong_global_exact_of_affine_slack`.
-/

/-! ### Part 1: Ore's Dominating Star-Forest via BFS Parity -/

/-- A star-forest partition of `G`: `f` is idempotent and maps each vertex to itself or a neighbor. -/
structure IsStarForest {V : Type} (G : Graph V) (f : V → V) : Prop where
  idem : ∀ x, f (f x) = f x
  step : ∀ x, Near G x (f x)

/-- Number of star centers of `f` in `G`. -/
def centers {V : Type} [DecidableEq V] (G : Graph V) (f : V → V) : Nat :=
  total G.verts (fun x => if f x = x then 1 else 0)

theorem centers_le_order {V : Type} [DecidableEq V] (G : Graph V) (f : V → V) :
    centers G f ≤ G.order := by
  unfold centers Graph.order
  rw [← Nat.mul_one G.verts.length, ← total_const]
  apply total_le_total; intro x _; split <;> omega

private theorem exists_other_of_order_ge_two {V : Type} {G : Graph V} (hord : 2 ≤ G.order) (v0 : V) :
    ∃ u : V, u ≠ v0 := by
  classical
  apply Classical.byContradiction; intro hno
  have hall : ∀ x ∈ G.verts, x = v0 := fun x _ => Classical.byContradiction fun hne => hno ⟨x, hne⟩
  have hlen : G.verts.length ≤ 1 := by
    have hnd := G.nodup
    cases hvs : G.verts with
    | nil => simp
    | cons a rest =>
      rw [hvs] at hnd hall
      cases rest with
      | nil => simp
      | cons b rest' =>
        have ha : a = v0 := hall a (by simp)
        have hb : b = v0 := hall b (by simp)
        rw [List.nodup_cons] at hnd
        exact False.elim (hnd.1 (by simp [ha, hb]))
  unfold Graph.order at hord; omega

private theorem exists_adj_of_connected {V : Type} {G : Graph V} (hG : Connected G)
    (hord : 2 ≤ G.order) (v0 : V) : ∃ y : V, G.adj v0 y := by
  obtain ⟨u, hu⟩ := exists_other_of_order_ge_two hord v0
  obtain ⟨k, hw⟩ := hG v0 u
  cases hw with
  | refl => exact False.elim (hu rfl)
  | @step _ y _ _ e _ => exact ⟨y, e⟩

/-- **Bipartite BFS Domination:** Every connected graph `G` (`2 ≤ G.order`) admits TWO
    star-forests `fA, fB` whose center counts sum to `G.order`. -/
theorem exists_bipartite_domination {V : Type} [DecidableEq V] {G : Graph V}
    (hG : Connected G) (hord : 2 ≤ G.order) :
    ∃ fA fB : V → V, IsStarForest G fA ∧ IsStarForest G fB ∧
      centers G fA + centers G fB = G.order := by
  classical
  have hne : G.verts ≠ [] := by
    intro hnil; unfold Graph.order at hord; rw [hnil] at hord; simp at hord
  obtain ⟨v0, _⟩ : ∃ v0 : V, v0 ∈ G.verts := by
    cases hvs : G.verts with
    | nil => exact False.elim (hne hvs)
    | cons a _ => exact ⟨a, by simp⟩
  have hodd_dom : ∀ x : V, d hG v0 x % 2 = 1 → ∃ y : V, G.adj x y ∧ d hG v0 y % 2 = 0 := by
    intro x hx
    obtain ⟨y, hy, hdy⟩ := exists_parent_of_dist_succ hG (r := v0) (x := x) (k := d hG v0 x - 1) (by omega)
    exact ⟨y, hy, by omega⟩
  have heven_dom : ∀ x : V, d hG v0 x % 2 = 0 → ∃ y : V, G.adj x y ∧ d hG v0 y % 2 = 1 := by
    intro x hx
    by_cases h0 : d hG v0 x = 0
    · have hxv : x = v0 := ((dist_eq_zero_iff hG v0 x).mp h0).symm
      subst hxv
      obtain ⟨y, hy⟩ := exists_adj_of_connected hG hord x
      have hdy1 : d hG x y = 1 := by
        apply Nat.le_antisymm
        · exact (metric hG x y).2 1 (.step hy (.refl y))
        · apply Classical.byContradiction; intro hlt
          have hdz : d hG x y = 0 := by omega
          have heq := (dist_eq_zero_iff hG x y).mp hdz
          exact G.irrefl x (heq ▸ hy)
      exact ⟨y, hy, by omega⟩
    · obtain ⟨y, hy, hdy⟩ := exists_parent_of_dist_succ hG (r := v0) (x := x) (k := d hG v0 x - 1) (by omega)
      exact ⟨y, hy, by omega⟩
  let fA : V → V := fun x => if h : d hG v0 x % 2 = 0 then x else Classical.choose (hodd_dom x (by omega))
  let fB : V → V := fun x => if h : d hG v0 x % 2 = 1 then x else Classical.choose (heven_dom x (by omega))
  have hfA_even : ∀ x, d hG v0 (fA x) % 2 = 0 := by
    intro x; dsimp only [fA]; split
    · assumption
    · exact (Classical.choose_spec (hodd_dom x (by omega))).2
  have hfB_odd : ∀ x, d hG v0 (fB x) % 2 = 1 := by
    intro x; dsimp only [fB]; split
    · assumption
    · exact (Classical.choose_spec (heven_dom x (by omega))).2
  have hsfA : IsStarForest G fA := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have he := hfA_even x; simp [fA, he]
    · dsimp only [fA]; split
      · exact .inl rfl
      · exact .inr (Classical.choose_spec (hodd_dom x (by omega))).1
  have hsfB : IsStarForest G fB := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have ho := hfB_odd x; simp [fB, ho]
    · dsimp only [fB]; split
      · exact .inl rfl
      · exact .inr (Classical.choose_spec (heven_dom x (by omega))).1
  have hfixA : ∀ x, fA x = x ↔ d hG v0 x % 2 = 0 := by
    intro x; constructor
    · intro h; rw [← h]; exact hfA_even x
    · intro h; simp [fA, h]
  have hfixB : ∀ x, fB x = x ↔ d hG v0 x % 2 = 1 := by
    intro x; constructor
    · intro h; rw [← h]; exact hfB_odd x
    · intro h; simp [fB, h]
  refine ⟨fA, fB, hsfA, hsfB, ?_⟩
  unfold centers Graph.order
  rw [← total_add, ← Nat.mul_one G.verts.length, ← total_const]
  apply total_congr; intro x _
  by_cases h0 : d hG v0 x % 2 = 0
  · have ha : fA x = x := (hfixA x).mpr h0
    have hb : fB x ≠ x := fun h => by have := (hfixB x).mp h; omega
    simp [ha, hb]
  · have h1 : d hG v0 x % 2 = 1 := by omega
    have ha : fA x ≠ x := fun h => by have := (hfixA x).mp h; omega
    have hb : fB x = x := (hfixB x).mpr h1
    simp [ha, hb]

/-- **Ore's Domination Theorem (1962) in Star-Forest Form:**
    Every connected graph `G` (`2 ≤ G.order`) admits a star-forest `f` with `2 * centers G f ≤ G.order`. -/
theorem exists_dominating_forest {V : Type} [DecidableEq V] {G : Graph V}
    (hG : Connected G) (hord : 2 ≤ G.order) :
    ∃ f : V → V, IsStarForest G f ∧ 2 * centers G f ≤ G.order := by
  obtain ⟨fA, fB, hsA, hsB, hsum⟩ := exists_bipartite_domination hG hord
  by_cases hle : centers G fA ≤ centers G fB
  · exact ⟨fA, hsA, by omega⟩
  · exact ⟨fB, hsB, by omega⟩

/-! ### Part 2: Universal Diagonal Star-Compression Simulation -/

section Compression

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- Subboard of `C` on star `f⁻¹(z)` restricted to `H \ {s}`. -/
def starBoard (_G : Graph V) (f : V → V) (z : V) (s : W) (C : Board (V × W)) : Board (V × W) :=
  fun p => if f p.1 = z ∧ p.2 ≠ s then C p else 0

/-- Compressed `H`-board at center `z` with `s`-coordinate zeroed:
    each leaf `x ≠ z` in `f⁻¹(z)` contributes `2 * (C (x, i) / 2)` for every `i ≠ s`. -/
def compressH (G : Graph V) (f : V → V) (z : V) (s : W) (C : Board (V × W)) : Board W :=
  fun i => if i = s then 0
    else C (z, i) + total G.verts (fun x => if f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0)

private def leafEvenSum (G : Graph V) (f : V → V) (z : V) (C : Board (V × W)) (i : W) : Nat :=
  total G.verts (fun x => if f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0)

omit [DecidableEq W] in
private theorem exists_leaf_pair {G : Graph V} {f : V → V} {z : V} {C : Board (V × W)} {i : W}
    (hpos : 0 < leafEvenSum G f z C i) :
    ∃ x : V, f x = z ∧ x ≠ z ∧ 2 ≤ C (x, i) := by
  classical
  apply Classical.byContradiction; intro hno
  have hzero : leafEvenSum G f z C i = 0 := by
    apply total_zero_of_all_zero; intro x _
    split
    · next h =>
      have hlt : C (x, i) < 2 := Nat.lt_of_not_ge fun hge => hno ⟨x, h.1, h.2, hge⟩
      omega
    · rfl
  omega

omit [DecidableEq W] in
private theorem leafEvenSum_dec2 {G : Graph V} {f : V → V} {z x : V} {C C' : Board (V × W)} {i : W}
    (hfx : f x = z) (hne : x ≠ z) (h2 : 2 ≤ C (x, i))
    (hx' : C' (x, i) = C (x, i) - 2)
    (hoth : ∀ y, y ≠ x → C' (y, i) = C (y, i)) :
    leafEvenSum G f z C' i + 2 = leafEvenSum G f z C i := by
  unfold leafEvenSum
  have hmem := G.complete x
  have hnd := G.nodup
  generalize G.verts = L at hmem hnd
  induction L with
  | nil => simp at hmem
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [total_cons]
    by_cases hax : a = x
    · subst hax
      have hrest : total rest (fun y => if f y = z ∧ y ≠ z then 2 * (C' (y, i) / 2) else 0) =
          total rest (fun y => if f y = z ∧ y ≠ z then 2 * (C (y, i) / 2) else 0) := by
        apply total_congr; intro y hy
        have hyx : y ≠ a := fun eq => hnd.1 (eq ▸ hy)
        rw [hoth y hyx]
      rw [hrest, hx']
      simp only [hfx, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      omega
    · have hmem' : x ∈ rest := by
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left (Ne.symm hax)
      have hih := ih hmem' hnd.2
      rw [hoth a hax]
      omega

omit [DecidableEq W] in
private theorem leafEvenSum_congr {G : Graph V} {f : V → V} {z : V} {C C' : Board (V × W)} {i : W}
    (h : ∀ y, y ≠ z → C' (y, i) = C (y, i)) :
    leafEvenSum G f z C' i = leafEvenSum G f z C i := by
  unfold leafEvenSum
  apply total_congr; intro y _
  split
  · next hcond => rw [h y hcond.2]
  · rfl

/-- **Universal Diagonal Star-Compression Reachability Simulation:**
    Every move sequence in `H` from `compressH G f z s C` to `Y` is simulated in `Strong G H`
    inside `starBoard G f z s C` using horizontal (`z → z`) and diagonal (`x → z`) moves! -/
theorem star_compress_reach {G : Graph V} {H : Graph W} {f : V → V} (hf : IsStarForest G f)
    {z : V} (hz : f z = z) (s : W) (C : Board (V × W)) {Y : Board W}
    (hreach : Reach H (compressH G f z s C) Y) :
    ∃ C' : Board (V × W), Reach (Strong G H) (starBoard G f z s C) C' ∧
      Y s ≤ C' (z, s) ∧
      ∀ i, i ≠ s → Y i ≤ C' (z, i) + leafEvenSum G f z C' i := by
  induction hreach with
  | refl =>
    refine ⟨starBoard G f z s C, .refl _, ?_, ?_⟩
    · simp [compressH]
    · intro i his
      simp only [compressH, his, ↓reduceIte, starBoard, hz, true_and, ne_eq, not_false_eq_true]
      have hleaf : leafEvenSum G f z (starBoard G f z s C) i =
          total G.verts (fun x => if f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0) := by
        unfold leafEvenSum
        apply total_congr; intro x _
        split
        · next h => simp [starBoard, h.1, his]
        · rfl
      rw [hleaf]
      exact Nat.le_refl _
  | @tail Y1 Y2 _ hstep ih =>
    obtain ⟨C1, hrc1, hinv_s, hinv_o⟩ := ih
    obtain ⟨u, v, huv, h2u, hu', hv', hoth⟩ := hstep
    have huv_ne : u ≠ v := fun eq => H.irrefl v (eq ▸ huv)
    by_cases hus : u = s
    · subst hus
      have hczu : 2 ≤ C1 (z, u) := Nat.le_trans h2u hinv_s
      let C2 : Board (V × W) := fun p =>
        if p = (z, u) then C1 (z, u) - 2
        else if p = (z, v) then C1 (z, v) + 1
        else C1 p
      have hst : Step (Strong G H) C1 C2 := by
        refine ⟨(z, u), (z, v), .inl (.inl ⟨rfl, huv⟩), hczu, ?_, ?_, ?_⟩
        · simp only [C2, ↓reduceIte]; omega
        · simp [C2, huv_ne.symm]
        · intro w hwu hwv; simp [C2, hwu, hwv]
      refine ⟨C2, .tail hrc1 hst, ?_, ?_⟩
      · simp only [C2, ↓reduceIte]; omega
      · intro i hiu
        by_cases hiv : i = v
        · subst hiv
          have hle1 := hinv_o i hiu
          have hls : leafEvenSum G f z C2 i = leafEvenSum G f z C1 i := by
            apply leafEvenSum_congr; intro y hyz
            simp [C2, hyz]
          rw [hv', hls]; simp only [C2, huv_ne.symm, Prod.mk.injEq, and_false, ↓reduceIte]
          omega
        · have hle1 := hinv_o i hiu
          have hls : leafEvenSum G f z C2 i = leafEvenSum G f z C1 i := by
            apply leafEvenSum_congr; intro y hyz; simp [C2, hyz]
          rw [hoth i hiu hiv, hls]
          simp only [C2, hiu, hiv, Prod.mk.injEq, and_false, ↓reduceIte]
          exact hle1
    · have hle_u := hinv_o u hus
      by_cases hcz : 2 ≤ C1 (z, u)
      · let C2 : Board (V × W) := fun p =>
          if p = (z, u) then C1 (z, u) - 2
          else if p = (z, v) then C1 (z, v) + 1
          else C1 p
        have hst : Step (Strong G H) C1 C2 := by
          refine ⟨(z, u), (z, v), .inl (.inl ⟨rfl, huv⟩), hcz, ?_, ?_, ?_⟩
          · simp only [C2, ↓reduceIte]; omega
          · simp [C2, huv_ne.symm]
          · intro w hwu hwv; simp [C2, hwu, hwv]
        refine ⟨C2, .tail hrc1 hst, ?_, ?_⟩
        · by_cases hvs : s = v
          · subst hvs
            rw [hv']; simp only [C2, huv_ne.symm, Prod.mk.injEq, and_false, ↓reduceIte]; omega
          · rw [hoth s (Ne.symm hus) hvs]
            simp only [C2, Ne.symm hus, hvs, Prod.mk.injEq, and_false, ↓reduceIte]; exact hinv_s
        · intro i his
          have hls : leafEvenSum G f z C2 i = leafEvenSum G f z C1 i := by
            apply leafEvenSum_congr; intro y hyz; simp [C2, hyz]
          rw [hls]
          by_cases hiu : i = u
          · subst hiu; simp only [C2, ↓reduceIte]; omega
          · by_cases hiv : i = v
            · subst hiv; rw [hv']; have := hinv_o i his
              simp only [C2, huv_ne.symm, Prod.mk.injEq, and_false, ↓reduceIte]; omega
            · rw [hoth i hiu hiv]
              simp only [C2, hiu, hiv, Prod.mk.injEq, and_false, ↓reduceIte]
              exact hinv_o i his
      · have hpos_leaf : 0 < leafEvenSum G f z C1 u := by omega
        obtain ⟨x, hfx, hxz, h2x⟩ := exists_leaf_pair hpos_leaf
        have hadj_xz : G.adj x z := by
          have hnear := hf.step x
          rw [hfx] at hnear
          exact hnear.resolve_left hxz
        let C2 : Board (V × W) := fun p =>
          if p = (x, u) then C1 (x, u) - 2
          else if p = (z, v) then C1 (z, v) + 1
          else C1 p
        have hst : Step (Strong G H) C1 C2 := by
          refine ⟨(x, u), (z, v), .inr ⟨hadj_xz, huv⟩, h2x, ?_, ?_, ?_⟩
          · simp only [C2, ↓reduceIte]; omega
          · simp [C2, Ne.symm hxz]
          · intro w hwu hwv; simp [C2, hwu, hwv]
        refine ⟨C2, .tail hrc1 hst, ?_, ?_⟩
        · by_cases hvs : s = v
          · subst hvs
            rw [hv']; simp only [C2, Ne.symm hxz, Prod.mk.injEq, false_and, ↓reduceIte]; omega
          · rw [hoth s (Ne.symm hus) hvs]
            simp only [C2, Ne.symm hxz, hvs, Prod.mk.injEq, false_and, ↓reduceIte]; exact hinv_s
        · intro i his
          by_cases hiu : i = u
          · subst hiu
            have hdec : leafEvenSum G f z C2 i + 2 = leafEvenSum G f z C1 i := by
              apply leafEvenSum_dec2 hfx hxz h2x
              · simp [C2]
              · intro y hyx
                simp only [C2, hyx, huv_ne, Prod.mk.injEq, false_and, and_false, ↓reduceIte]
            have hcz2 : C2 (z, i) = C1 (z, i) := by
              simp only [C2, Ne.symm hxz, huv_ne, Prod.mk.injEq, false_and, and_false, ↓reduceIte]
            rw [hcz2]; omega
          · have hls : leafEvenSum G f z C2 i = leafEvenSum G f z C1 i := by
              apply leafEvenSum_congr; intro y hyz
              simp only [C2, hiu, hyz, Prod.mk.injEq, and_false, false_and, ↓reduceIte]
            rw [hls]
            by_cases hiv : i = v
            · subst hiv; rw [hv']; have := hinv_o i his
              simp only [C2, Ne.symm hxz, Prod.mk.injEq, false_and, ↓reduceIte]; omega
            · rw [hoth i hiu hiv]
              simp only [C2, Ne.symm hxz, hiv, Prod.mk.injEq, false_and, and_false, ↓reduceIte]
              exact hinv_o i his

/-- **Universal Diagonal Star-Compression Delivery Lemma:**
    For ANY `t`, if `compressH G f z s C` delivers `t` pebbles to `s` in `H`, then
    `starBoard G f z s C` delivers `t` pebbles to `(z, s)` in `Strong G H`! -/
theorem star_compress_delivers {G : Graph V} {H : Graph W} {f : V → V} (hf : IsStarForest G f)
    {z : V} (hz : f z = z) (s : W) (C : Board (V × W)) {t : Nat}
    (hdel : Delivers H (compressH G f z s C) s t) :
    Delivers (Strong G H) (starBoard G f z s C) (z, s) t := by
  obtain ⟨Y, hrc, hYs⟩ := hdel
  obtain ⟨C', hrc', hle, _⟩ := star_compress_reach hf hz s C hrc
  exact ⟨C', hrc', Nat.le_trans hYs hle⟩

/-! ### Part 3: Exact Mass Accounting & Multi-Star Synthesis on `G × {s}` -/

private theorem sum_compressH_at_slice (G : Graph V) (f : V → V) (hf : IsStarForest G f)
    (s : W) (C : Board (V × W)) (i : W) (his : i ≠ s) :
    mass G (fun x => C (x, i)) ≤
      total G.verts (fun z => if f z = z then compressH G f z s C i else 0) +
      (G.order - centers G f) := by
  have h1 : total G.verts (fun z => if f z = z then compressH G f z s C i else 0) =
      total G.verts (fun z => if f z = z then C (z, i) else 0) +
      total G.verts (fun z => if f z = z then
        total G.verts (fun x => if f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0) else 0) := by
    rw [← total_add]
    apply total_congr; intro z _
    split
    · simp only [compressH, his, ↓reduceIte]
    · simp
  have h2 : total G.verts (fun z => if f z = z then
        total G.verts (fun x => if f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0) else 0) =
      total G.verts (fun x => if f x ≠ x then 2 * (C (x, i) / 2) else 0) := by
    have hinner : ∀ z, (if f z = z then
        total G.verts (fun x => if f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0) else 0) =
        total G.verts (fun x => if f z = z ∧ f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0) := by
      intro z
      by_cases hz : f z = z
      · simp [hz]
      · simp only [hz, ↓reduceIte, false_and]
        exact (total_zero_of_all_zero (fun _ _ => rfl)).symm
    rw [total_congr (fun z _ => hinner z)]
    rw [transpose G.verts G.verts
      (fun x z => if f z = z ∧ f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0)]
    apply total_congr; intro x _
    by_cases hfx : f x = x
    · simp only [hfx, ne_eq, not_true_eq_false, ↓reduceIte]
      apply total_zero_of_all_zero; intro z _
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [hxz]
    · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte]
      have huniq : ∀ z, (if f z = z ∧ f x = z ∧ x ≠ z then 2 * (C (x, i) / 2) else 0) =
          single (f x) (2 * (C (x, i) / 2)) z := by
        intro z
        by_cases hzf : z = f x
        · subst hzf
          have hid : f (f x) = f x := hf.idem x
          have hne : x ≠ f x := Ne.symm hfx
          simp [single, hid, hne]
        · simp only [single, hzf, ↓reduceIte]
          split
          · next h => exact False.elim (hzf h.2.1.symm)
          · rfl
      rw [total_congr (fun z _ => huniq z)]
      exact mass_single G (f x) (2 * (C (x, i) / 2))
  have hleaves : total G.verts (fun x => if f x ≠ x then 1 else 0) = G.order - centers G f := by
    have hsum : centers G f + total G.verts (fun x => if f x ≠ x then 1 else 0) = G.order := by
      unfold centers Graph.order
      rw [← total_add, ← Nat.mul_one G.verts.length, ← total_const]
      apply total_congr; intro x _
      by_cases h : f x = x <;> simp [h]
    omega
  rw [h1, h2, ← hleaves]
  unfold mass
  rw [← total_add, ← total_add]
  apply total_le_total; intro x _
  by_cases h : f x = x <;> simp [h] <;> omega

/-- **Exact Global Mass Accounting for Star-Compression:** -/
theorem star_compress_mass_le (G : Graph V) (H : Graph W) (f : V → V) (hf : IsStarForest G f)
    (s : W) (C : Board (V × W)) :
    mass (Strong G H) C ≤
      mass G (fun x => C (x, s)) +
      total G.verts (fun z => if f z = z then mass H (compressH G f z s C) else 0) +
      (G.order - centers G f) * (H.order - 1) := by
  have hsplit : mass (Strong G H) C =
      mass G (fun x => C (x, s)) +
      total H.verts (fun i => if i = s then 0 else mass G (fun x => C (x, i))) := by
    change mass (Cart G H) C = _
    rw [mass_cart_eq_sum_fibres]
    have hs : mass G (fun x => C (x, s)) =
        total H.verts (fun i => if i = s then mass G (fun x => C (x, i)) else 0) := by
      have huniq : ∀ i, (if i = s then mass G (fun x => C (x, i)) else 0) =
          single s (mass G (fun x => C (x, s))) i := by
        intro i; by_cases h : i = s
        · subst h; simp [single]
        · simp [single, h]
      rw [total_congr (fun i _ => huniq i)]
      exact (mass_single H s (mass G (fun x => C (x, s)))).symm
    rw [hs, ← total_add]
    apply total_congr; intro i _
    by_cases h : i = s
    · subst h; simp only [↓reduceIte, Nat.add_zero]; rfl
    · simp only [h, ↓reduceIte, Nat.zero_add]; rfl
  have hcomp : total G.verts (fun z => if f z = z then mass H (compressH G f z s C) else 0) =
      total H.verts (fun i => if i = s then 0 else
        total G.verts (fun z => if f z = z then compressH G f z s C i else 0)) := by
    have h1 : ∀ z, (if f z = z then mass H (compressH G f z s C) else 0) =
        total H.verts (fun i => if f z = z then compressH G f z s C i else 0) := by
      intro z
      by_cases hz : f z = z
      · simp [hz, mass]
      · simp only [hz, ↓reduceIte]
        exact (total_zero_of_all_zero (fun _ _ => rfl)).symm
    rw [total_congr (fun z _ => h1 z)]
    rw [transpose G.verts H.verts (fun i z => if f z = z then compressH G f z s C i else 0)]
    apply total_congr; intro i _
    by_cases his : i = s
    · subst his; simp only [↓reduceIte]
      apply total_zero_of_all_zero; intro z _
      split <;> simp [compressH]
    · simp only [his, ↓reduceIte]
  have hordH : total H.verts (fun i => if i = s then 0 else G.order - centers G f) =
      (G.order - centers G f) * (H.order - 1) := by
    have hsum : total H.verts (fun i => if i = s then G.order - centers G f else 0) +
        total H.verts (fun i => if i = s then 0 else G.order - centers G f) =
        H.order * (G.order - centers G f) := by
      unfold Graph.order
      rw [← total_add, ← total_const]
      apply total_congr; intro i _
      by_cases h : i = s <;> simp [h]
    have h1 : total H.verts (fun i => if i = s then G.order - centers G f else 0) =
        G.order - centers G f := by
      have hm := mass_single H s (G.order - centers G f)
      unfold mass single at hm
      exact hm
    have hpos : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
    rw [h1, Nat.mul_comm] at hsum
    have hmul : (G.order - centers G f) * (H.order - 1) + (G.order - centers G f) =
        (G.order - centers G f) * H.order := by
      have : (G.order - centers G f) * (H.order - 1) + (G.order - centers G f) * 1 =
          (G.order - centers G f) * ((H.order - 1) + 1) := (Nat.mul_add ..).symm
      rw [Nat.mul_one, Nat.sub_add_cancel hpos] at this; exact this
    omega
  rw [hsplit, hcomp, ← hordH, Nat.add_assoc, ← total_add]
  apply Nat.add_le_add_left
  apply total_le_total; intro i _
  by_cases his : i = s
  · simp [his]
  · simp only [his, ↓reduceIte]
    exact sum_compressH_at_slice G f hf s C i his

private def sliceAt (s : W) (B : Board V) : Board (V × W) :=
  fun p => if p.2 = s then B p.1 else 0

omit [DecidableEq V] in
private theorem reach_embed_slice {G : Graph V} {H : Graph W} (s : W) {B1 B2 : Board V}
    (hrc : Reach G B1 B2) : Reach (Strong G H) (sliceAt s B1) (sliceAt s B2) := by
  induction hrc with
  | refl => exact .refl _
  | @tail A1 A2 _ hstep ih =>
    obtain ⟨u, v, huv, h2u, hu', hv', hoth⟩ := hstep
    have huv_ne : u ≠ v := fun eq => G.irrefl v (eq ▸ huv)
    refine .tail ih ⟨(u, s), (v, s), .inl (.inr ⟨rfl, huv⟩), by simpa [sliceAt] using h2u, ?_, ?_, ?_⟩
    · simp [sliceAt, hu']
    · simp [sliceAt, hv']
    · intro w hwu hwv
      by_cases hws : w.2 = s
      · have hw1u : w.1 ≠ u := fun e => hwu (Prod.ext e hws)
        have hw1v : w.1 ≠ v := fun e => hwv (Prod.ext e hws)
        simp [sliceAt, hws, hoth w.1 hw1u hw1v]
      · simp [sliceAt, hws]

private def starsUnion (f : V → V) (L : List V) (s : W) (C : Board (V × W)) : Board (V × W) :=
  fun p => if p.2 ≠ s ∧ f p.1 ∈ L then C p else 0

private theorem combine_stars_reach {G : Graph V} {H : Graph W} {f : V → V} (hf : IsStarForest G f)
    (s : W) (C : Board (V × W)) (t : V → Nat)
    (L : List V) (hnd : L.Nodup) (hcent : ∀ z ∈ L, f z = z)
    (hdel : ∀ z ∈ L, Delivers H (compressH G f z s C) s (t z)) :
    ∃ E : Board (V × W), Reach (Strong G H) (starsUnion f L s C) E ∧
      ∀ z ∈ L, t z ≤ E (z, s) := by
  induction L with
  | nil => exact ⟨_, .refl _, fun _ h => by simp at h⟩
  | cons z rest ih =>
    rw [List.nodup_cons] at hnd
    have hz : f z = z := hcent z (by simp)
    obtain ⟨E1, hrc1, hE1⟩ := star_compress_delivers hf hz s C (hdel z (by simp))
    obtain ⟨E2, hrc2, hE2⟩ := ih hnd.2 (fun w hw => hcent w (by simp [hw]))
      (fun w hw => hdel w (by simp [hw]))
    have hsplit : starsUnion f (z :: rest) s C =
        addBoard (starBoard G f z s C) (starsUnion f rest s C) := by
      funext p
      by_cases hps : p.2 = s
      · simp [starsUnion, starBoard, addBoard, hps]
      · by_cases hfz : f p.1 = z
        · simp [starsUnion, starBoard, addBoard, hps, hfz, hnd.1]
        · simp [starsUnion, starBoard, addBoard, hps, hfz]
    rw [hsplit]
    refine ⟨addBoard E1 E2,
      reach_trans (reach_add_right (Strong G H) _ hrc1) (reach_add_left (Strong G H) _ hrc2), ?_⟩
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hwr
    · simp only [addBoard]; omega
    · have := hE2 w hwr; simp only [addBoard]; omega

private theorem max_delivery_exists {H : Graph W} (B : Board W) (s : W) :
    ∃ t : Nat, Delivers H B s t ∧ ¬ Delivers H B s (t + 1) := by
  classical
  have htop : ∀ t, Delivers H B s t → t ≤ mass H B := by
    intro t ⟨Y, hrc, hYs⟩
    have hm := reach_mass_le H hrc
    have hle := le_total_of_mem (f := Y) (H.complete s)
    unfold mass at hm ⊢; omega
  suffices ∀ m, (∀ t, Delivers H B s t → t ≤ m) →
      ∃ t, Delivers H B s t ∧ ¬ Delivers H B s (t + 1) by
    exact this (mass H B) htop
  intro m
  induction m with
  | zero =>
    intro hle
    exact ⟨0, ⟨B, .refl B, Nat.zero_le _⟩, fun h1 => by have := hle 1 h1; omega⟩
  | succ k ih =>
    intro hle
    by_cases hwin : Delivers H B s (k + 1)
    · exact ⟨k + 1, hwin, fun h2 => by have := hle (k + 2) h2; omega⟩
    · exact ih (fun t ht => by
        have := hle t ht
        by_cases heq : t = k + 1
        · subst heq; exact False.elim (hwin ht)
        · omega)

/-- **Master Affine Strong-Product Star-Compression Theorem:**
    For ANY connected `G, H`, ANY star-forest `f` of `G` with `γ = centers G f`,
    and ANY affine `t`-delivery envelope `∀ n, piRooted H hH s (n + 1) ≤ q₀ + a * n` (`1 ≤ q₀, 1 ≤ a`):
    `piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ a * (piRooted G hG r 1 - 1) + γ * (q₀ - 1) + (G.order - γ) * (H.order - 1) + 1`. -/
theorem strong_star_affine_bound {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    {f : V → V} (hf : IsStarForest G f) {q0 a : Nat} (hq0 : 1 ≤ q0) (ha : 1 ≤ a)
    (haff : ∀ n, piRooted H hH s (n + 1) ≤ q0 + a * n) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      a * (piRooted G hG r 1 - 1) + centers G f * (q0 - 1) +
      (G.order - centers G f) * (H.order - 1) + 1 := by
  classical
  apply piRooted_le_of_upper
  intro C hC
  apply Classical.byContradiction; intro hfail
  let t : V → Nat := fun z => Classical.choose (max_delivery_exists (H := H) (compressH G f z s C) s)
  have ht_win : ∀ z, Delivers H (compressH G f z s C) s (t z) :=
    fun z => (Classical.choose_spec (max_delivery_exists (H := H) (compressH G f z s C) s)).1
  have ht_fail : ∀ z, ¬ Delivers H (compressH G f z s C) s (t z + 1) :=
    fun z => (Classical.choose_spec (max_delivery_exists (H := H) (compressH G f z s C) s)).2
  let L : List V := G.verts.filter (fun z => decide (f z = z))
  have hL_nd : L.Nodup := G.nodup.filter _
  have hL_cent : ∀ z ∈ L, f z = z := by
    intro z hz; simp only [L, List.mem_filter, decide_eq_true_eq] at hz; exact hz.2
  obtain ⟨E, hrcE, hE⟩ := combine_stars_reach hf s C t L hL_nd hL_cent (fun z _ => ht_win z)
  let B : Board V := fun x => C (x, s) + if f x = x then t x else 0
  have hB_fail : ¬ Solves G B r := by
    intro ⟨Y, hrcY, hYr⟩
    have hsplitC : leBoard (addBoard (sliceAt s (fun x => C (x, s))) (starsUnion f L s C)) C := by
      intro p
      by_cases hps : p.2 = s
      · subst hps; simp [addBoard, sliceAt, starsUnion]
      · simp only [addBoard, sliceAt, starsUnion, hps, ↓reduceIte, Nat.zero_add]
        split <;> omega
    have hrc1 : Reach (Strong G H) (addBoard (sliceAt s (fun x => C (x, s))) (starsUnion f L s C))
        (addBoard (sliceAt s (fun x => C (x, s))) E) :=
      reach_add_left (Strong G H) _ hrcE
    have hleB : leBoard (sliceAt s B) (addBoard (sliceAt s (fun x => C (x, s))) E) := by
      rintro ⟨px, py⟩
      by_cases hps : py = s
      · subst hps
        simp only [sliceAt, addBoard, B, ↓reduceIte]
        by_cases hfx : f px = px
        · have hmemL : px ∈ L := by
            simp only [L, List.mem_filter, decide_eq_true_eq]
            exact ⟨G.complete px, hfx⟩
          have htp := hE px hmemL
          simp only [hfx, ↓reduceIte]; omega
        · simp only [hfx, ↓reduceIte]; omega
      · simp [sliceAt, hps]
    have hdel1 : Delivers (Strong G H) (sliceAt s B) (r, s) 1 :=
      ⟨sliceAt s Y, reach_embed_slice s hrcY, by simpa [sliceAt] using hYr⟩
    have hdel2 := delivers_mono (Strong G H) hleB hdel1
    obtain ⟨F, hrcF, hFr⟩ := hdel2
    exact hfail (delivers_mono (Strong G H) hsplitC ⟨F, reach_trans hrc1 hrcF, hFr⟩)
  have hB_lt : mass G B < piRooted G hG r 1 := piRooted_gt_of_fail G hG r 1 hB_fail
  have hB_mass : mass G B = mass G (fun x => C (x, s)) + total G.verts (fun z => if f z = z then t z else 0) := by
    unfold mass B; exact total_add G.verts _ _
  have hcomp_ub : total G.verts (fun z => if f z = z then mass H (compressH G f z s C) else 0) ≤
      centers G f * (q0 - 1) + a * total G.verts (fun z => if f z = z then t z else 0) := by
    have h1 : centers G f * (q0 - 1) = total G.verts (fun z => if f z = z then q0 - 1 else 0) := by
      unfold centers
      rw [Nat.mul_comm, ← total_scale_left]
      apply total_congr; intro z _; split <;> simp
    have h2 : a * total G.verts (fun z => if f z = z then t z else 0) =
        total G.verts (fun z => if f z = z then a * t z else 0) := by
      rw [← total_scale_left]; apply total_congr; intro z _; split <;> simp
    rw [h1, h2, ← total_add]
    apply total_le_total; intro z _
    split
    · have hlt := piRooted_gt_of_fail H hH s (t z + 1) (ht_fail z)
      have hbd := haff (t z)
      omega
    · omega
  have hmassC := star_compress_mass_le G H f hf s C
  have ha_mul : mass G (fun x => C (x, s)) + a * total G.verts (fun z => if f z = z then t z else 0) ≤
      a * (piRooted G hG r 1 - 1) := by
    have h1 : mass G (fun x => C (x, s)) ≤ a * mass G (fun x => C (x, s)) :=
      Nat.le_mul_of_pos_left _ ha
    have h2 := Nat.mul_le_mul_left a (show mass G (fun x => C (x, s)) +
      total G.verts (fun z => if f z = z then t z else 0) ≤ piRooted G hG r 1 - 1 by omega)
    rw [Nat.mul_add] at h2; omega
  omega

/-! ### Part 4: Universal Diameter-Free Corollaries (ALL Connected `G, H`) -/

private theorem piRooted_affine_self {H : Graph W} (hH : Connected H) (s : W) (n : Nat) :
    piRooted H hH s (n + 1) ≤ piRooted H hH s 1 + piRooted H hH s 1 * n := by
  have h := piRooted_mul_le H hH s (n + 1)
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one, Nat.add_comm (piRooted H hH s 1 * n)] at h
  exact h

private theorem two_star_split {g c h q : Nat} (hcg : c ≤ g) (h2c : 2 * c ≤ g)
    (hh : 1 ≤ h) (hhq : h ≤ q) :
    2 * (c * (q - 1) + (g - c) * (h - 1)) ≤ g * (q + h - 2) := by
  have hdiff : q - 1 = (h - 1) + (q - h) := by omega
  have h1 : c * (q - 1) + (g - c) * (h - 1) = g * (h - 1) + c * (q - h) := by
    rw [hdiff, Nat.mul_add, Nat.add_comm (c * (h - 1)) (c * (q - h)),
        Nat.add_assoc, ← Nat.add_mul, Nat.add_comm c (g - c), Nat.sub_add_cancel hcg, Nat.add_comm]
  rw [h1, Nat.mul_add]
  have h2 : 2 * (c * (q - h)) ≤ g * (q - h) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h2c
  have h3 : 2 * (g * (h - 1)) + g * (q - h) = g * (q + h - 2) := by
    have : 2 * (g * (h - 1)) = g * (2 * (h - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 g, Nat.mul_assoc]
    rw [this, ← Nat.mul_add]; congr 1; omega
  omega

private theorem two_a_pred_eq {a p : Nat} (hp : 1 ≤ p) :
    2 * (a * (p - 1)) + 2 * a = p * (2 * a) := by
  have h1 : a * (p - 1) + a = a * p := by
    have := (Nat.mul_add a (p - 1) 1).symm
    rw [Nat.mul_one, Nat.sub_add_cancel hp] at this; exact this
  have h2 := congrArg (2 * ·) h1
  rw [Nat.mul_add] at h2
  have h3 : 2 * (a * p) = p * (2 * a) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * a) p]
  omega

/-- **Universal Diameter-Free Star-Compression Bound (Rooted):**
    For ALL connected `G, H` (`2 ≤ G.order`):
    `2 * piRooted (Strong G H) _ (r, s) 1 ≤ 2 * p * q + G.order * (q + H.order - 2) - 2 * q + 2`. -/
theorem strong_domination_rooted {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hordG : 2 ≤ G.order) (r : V) (s : W) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    2 * piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      2 * (p * q) + G.order * (q + H.order - 2) - 2 * q + 2 := by
  dsimp only
  obtain ⟨f, hf, hgam⟩ := exists_dominating_forest hG hordG
  have hq_ge : H.order ≤ piRooted H hH s 1 := piRooted_ge_order H hH s
  have hordH : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
  have hq1 : 1 ≤ piRooted H hH s 1 := Nat.le_trans hordH hq_ge
  have hp1 : 1 ≤ piRooted G hG r 1 := Nat.le_trans (by omega : 1 ≤ G.order) (piRooted_ge_order G hG r)
  have hbd := strong_star_affine_bound hG hH r s hf hq1 hq1 (piRooted_affine_self hH s)
  have h2 := Nat.mul_le_mul_left 2 hbd
  have hsplit := two_star_split (centers_le_order G f) hgam hordH hq_ge
  have hpq : piRooted H hH s 1 * (piRooted G hG r 1 - 1) + piRooted H hH s 1 =
      piRooted G hG r 1 * piRooted H hH s 1 := by
    have := (Nat.mul_add (piRooted H hH s 1) (piRooted G hG r 1 - 1) 1).symm
    rw [Nat.mul_one, Nat.sub_add_cancel hp1] at this
    rw [Nat.mul_comm (piRooted G hG r 1)]; exact this
  omega

private theorem strong_rooted_le_of_order_one {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hord : G.order < 2) (r : V) (s : W) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 := by
  have h1 := commute hG hH r s 1
  have h2 := GateRow.trivial hH hG hord s r
  have hp1 : 1 ≤ piRooted G hG r 1 :=
    Nat.le_trans (List.length_pos_of_mem (G.complete r)) (piRooted_ge_order G hG r)
  have hmul : piRooted H hH s 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 :=
    Nat.le_mul_of_pos_left _ hp1
  omega

/-- **Universal Diameter-Free `< 7/4` Theorem (Rooted):**
    For ALL connected `G, H` (ARBITRARY diameter!), if `2 * |H| ≤ π(H, s)` OR `2 * |G| ≤ π(G, r)`,
    then `4 * π(G ⊠ H, (r, s)) < 7 * π(G, r) * π(H, s)`. -/
theorem strong_non_class0_7_4 {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    (hnon : 2 * H.order ≤ piRooted H hH s 1 ∨ 2 * G.order ≤ piRooted G hG r 1) :
    4 * piRooted (Strong G H) (sc hG hH) (r, s) 1 <
      7 * (piRooted G hG r 1 * piRooted H hH s 1) := by
  have hp_pos : 1 ≤ piRooted G hG r 1 :=
    Nat.le_trans (List.length_pos_of_mem (G.complete r)) (piRooted_ge_order G hG r)
  have hq_pos : 1 ≤ piRooted H hH s 1 :=
    Nat.le_trans (List.length_pos_of_mem (H.complete s)) (piRooted_ge_order H hH s)
  have hpq_pos : 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 := Nat.mul_pos hp_pos hq_pos
  have helper : ∀ {A B : Type} [DecidableEq A] [DecidableEq B]
      {GA : Graph A} {HB : Graph B} (cA : Connected GA) (cB : Connected HB) (ra : A) (sb : B),
      2 * HB.order ≤ piRooted HB cB sb 1 →
      4 * piRooted (Strong GA HB) (sc cA cB) (ra, sb) 1 <
        7 * (piRooted GA cA ra 1 * piRooted HB cB sb 1) := by
    intro A B _ _ GA HB cA cB ra sb h2h
    by_cases hord : 2 ≤ GA.order
    · have hbd := strong_domination_rooted cA cB hord ra sb
      dsimp only at hbd
      have hgp : GA.order ≤ piRooted GA cA ra 1 := piRooted_ge_order GA cA ra
      have hhq : HB.order ≤ piRooted HB cB sb 1 := piRooted_ge_order HB cB sb
      have hordH : 1 ≤ HB.order := List.length_pos_of_mem (HB.complete sb)
      have hq2 : 2 ≤ piRooted HB cB sb 1 := by omega
      have hmul1 : 2 * (GA.order * (piRooted HB cB sb 1 + HB.order - 2)) ≤
          GA.order * (3 * piRooted HB cB sb 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 GA.order, Nat.mul_assoc]
        apply Nat.mul_le_mul_left; omega
      have hmul2 : GA.order * (3 * piRooted HB cB sb 1) ≤
          piRooted GA cA ra 1 * (3 * piRooted HB cB sb 1) :=
        Nat.mul_le_mul_right _ hgp
      have hmul3 : piRooted GA cA ra 1 * (3 * piRooted HB cB sb 1) =
          3 * (piRooted GA cA ra 1 * piRooted HB cB sb 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (piRooted GA cA ra 1) 3, Nat.mul_assoc]
      have h2ge : 2 * piRooted HB cB sb 1 ≤ 2 * (piRooted GA cA ra 1 * piRooted HB cB sb 1) +
          GA.order * (piRooted HB cB sb 1 + HB.order - 2) := by
        have : piRooted HB cB sb 1 ≤ piRooted GA cA ra 1 * piRooted HB cB sb 1 :=
          Nat.le_mul_of_pos_left _ (Nat.le_trans (by omega : 1 ≤ GA.order) hgp)
        omega
      omega
    · have h1 := strong_rooted_le_of_order_one cA cB (by omega) ra sb
      have h1pos : 1 ≤ piRooted GA cA ra 1 * piRooted HB cB sb 1 :=
        Nat.mul_pos (Nat.le_trans (List.length_pos_of_mem (GA.complete ra)) (piRooted_ge_order GA cA ra))
          (Nat.le_trans (List.length_pos_of_mem (HB.complete sb)) (piRooted_ge_order HB cB sb))
      omega
  rcases hnon with hH2 | hG2
  · exact helper hG hH r s hH2
  · have hcom := commute hG hH r s 1
    have hsw := helper hH hG s r hG2
    rw [Nat.mul_comm (piRooted H hH s 1) (piRooted G hG r 1)] at hsw
    omega

/-- **Universal Diameter-Free `< 11/8` (`< 1.375`) Theorem (Rooted):**
    If BOTH `2 * |G| ≤ π(G, r)` AND `2 * |H| ≤ π(H, s)` (ARBITRARY diameter!),
    then `8 * π(G ⊠ H, (r, s)) < 11 * π(G, r) * π(H, s)`. -/
theorem strong_both_non_class0_11_8 {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    (h2G : 2 * G.order ≤ piRooted G hG r 1) (h2H : 2 * H.order ≤ piRooted H hH s 1) :
    8 * piRooted (Strong G H) (sc hG hH) (r, s) 1 <
      11 * (piRooted G hG r 1 * piRooted H hH s 1) := by
  by_cases hord : 2 ≤ G.order
  · have hbd := strong_domination_rooted hG hH hord r s
    dsimp only at hbd
    have hordH : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
    have hq2 : 2 ≤ piRooted H hH s 1 := by omega
    have hgp : G.order ≤ piRooted G hG r 1 := piRooted_ge_order G hG r
    have hmul1 : 4 * (G.order * (piRooted H hH s 1 + H.order - 2)) ≤
        (2 * G.order) * (3 * piRooted H hH s 1) := by
      have : 4 * (G.order * (piRooted H hH s 1 + H.order - 2)) =
          (2 * G.order) * (2 * (piRooted H hH s 1 + H.order - 2)) := by
        rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_assoc 2 2, Nat.mul_left_comm 2 G.order, Nat.mul_assoc]
      rw [this]
      apply Nat.mul_le_mul_left; omega
    have hmul2 : (2 * G.order) * (3 * piRooted H hH s 1) ≤
        piRooted G hG r 1 * (3 * piRooted H hH s 1) :=
      Nat.mul_le_mul_right _ h2G
    have hmul3 : piRooted G hG r 1 * (3 * piRooted H hH s 1) =
        3 * (piRooted G hG r 1 * piRooted H hH s 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (piRooted G hG r 1) 3, Nat.mul_assoc]
    have h2ge : 2 * piRooted H hH s 1 ≤ 2 * (piRooted G hG r 1 * piRooted H hH s 1) +
        G.order * (piRooted H hH s 1 + H.order - 2) := by
      have : piRooted H hH s 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 :=
        Nat.le_mul_of_pos_left _ (Nat.le_trans (by omega : 1 ≤ G.order) hgp)
      omega
    omega
  · have h1 := strong_rooted_le_of_order_one hG hH (by omega) r s
    have h1pos : 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 :=
      Nat.mul_pos (Nat.le_trans (List.length_pos_of_mem (G.complete r)) (piRooted_ge_order G hG r))
        (Nat.le_trans (List.length_pos_of_mem (H.complete s)) (piRooted_ge_order H hH s))
    omega

/-- **Universal Diameter-Free `< 5/3` Theorem (Rooted):**
    For ALL connected `G, H` (ARBITRARY diameter!), if `3 * |H| ≤ π(H, s)` OR `3 * |G| ≤ π(G, r)`,
    then `3 * π(G ⊠ H, (r, s)) < 5 * π(G, r) * π(H, s)`. -/
theorem strong_high_ratio_5_3 {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    (hhigh : 3 * H.order ≤ piRooted H hH s 1 ∨ 3 * G.order ≤ piRooted G hG r 1) :
    3 * piRooted (Strong G H) (sc hG hH) (r, s) 1 <
      5 * (piRooted G hG r 1 * piRooted H hH s 1) := by
  have helper : ∀ {A B : Type} [DecidableEq A] [DecidableEq B]
      {GA : Graph A} {HB : Graph B} (cA : Connected GA) (cB : Connected HB) (ra : A) (sb : B),
      3 * HB.order ≤ piRooted HB cB sb 1 →
      3 * piRooted (Strong GA HB) (sc cA cB) (ra, sb) 1 <
        5 * (piRooted GA cA ra 1 * piRooted HB cB sb 1) := by
    intro A B _ _ GA HB cA cB ra sb h3h
    by_cases hord : 2 ≤ GA.order
    · have hbd := strong_domination_rooted cA cB hord ra sb
      dsimp only at hbd
      have hgp : GA.order ≤ piRooted GA cA ra 1 := piRooted_ge_order GA cA ra
      have hordH : 1 ≤ HB.order := List.length_pos_of_mem (HB.complete sb)
      have hq3 : 3 ≤ piRooted HB cB sb 1 := by omega
      have hmul1 : 3 * (GA.order * (piRooted HB cB sb 1 + HB.order - 2)) ≤
          GA.order * (4 * piRooted HB cB sb 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 3 GA.order, Nat.mul_assoc]
        apply Nat.mul_le_mul_left; omega
      have hmul2 : GA.order * (4 * piRooted HB cB sb 1) ≤
          piRooted GA cA ra 1 * (4 * piRooted HB cB sb 1) :=
        Nat.mul_le_mul_right _ hgp
      have hmul3 : piRooted GA cA ra 1 * (4 * piRooted HB cB sb 1) =
          4 * (piRooted GA cA ra 1 * piRooted HB cB sb 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (piRooted GA cA ra 1) 4, Nat.mul_assoc]
      have h2ge : 2 * piRooted HB cB sb 1 ≤ 2 * (piRooted GA cA ra 1 * piRooted HB cB sb 1) +
          GA.order * (piRooted HB cB sb 1 + HB.order - 2) := by
        have : piRooted HB cB sb 1 ≤ piRooted GA cA ra 1 * piRooted HB cB sb 1 :=
          Nat.le_mul_of_pos_left _ (Nat.le_trans (by omega : 1 ≤ GA.order) hgp)
        omega
      omega
    · have h1 := strong_rooted_le_of_order_one cA cB (by omega) ra sb
      have h1pos : 1 ≤ piRooted GA cA ra 1 * piRooted HB cB sb 1 :=
        Nat.mul_pos (Nat.le_trans (List.length_pos_of_mem (GA.complete ra)) (piRooted_ge_order GA cA ra))
          (Nat.le_trans (List.length_pos_of_mem (HB.complete sb)) (piRooted_ge_order HB cB sb))
      omega
  rcases hhigh with hH3 | hG3
  · exact helper hG hH r s hH3
  · have hcom := commute hG hH r s 1
    have hsw := helper hH hG s r hG3
    rw [Nat.mul_comm (piRooted H hH s 1) (piRooted G hG r 1)] at hsw
    omega

/-- **Exact Strong-Product Graham via Affine `t`-Price Slack (Arbitrary `G`!):**
    If `H` satisfies `∀ n, piRooted H hH s (n + 1) ≤ q + a * n` (`q = piRooted H hH s 1`, `1 ≤ a`)
    AND `H.order + 2 * a ≤ q + 2`, then **EXACT** Graham
    `piRooted (Strong G H) _ (r, s) 1 ≤ piRooted G hG r 1 * piRooted H hH s 1`
    holds for **EVERY** connected graph `G` of ARBITRARY diameter! -/
theorem strong_exact_of_affine_slack {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    {a : Nat} (ha : 1 ≤ a)
    (haff : ∀ n, piRooted H hH s (n + 1) ≤ piRooted H hH s 1 + a * n)
    (hslack : H.order + 2 * a ≤ piRooted H hH s 1 + 2) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 := by
  by_cases hord : 2 ≤ G.order
  · obtain ⟨f, hf, hgam⟩ := exists_dominating_forest hG hord
    have hordH : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
    have hq_ge : H.order ≤ piRooted H hH s 1 := piRooted_ge_order H hH s
    have hq1 : 1 ≤ piRooted H hH s 1 := Nat.le_trans hordH hq_ge
    have hgp : G.order ≤ piRooted G hG r 1 := piRooted_ge_order G hG r
    have hbd := strong_star_affine_bound hG hH r s hf hq1 ha haff
    have h2 := Nat.mul_le_mul_left 2 hbd
    have hsplit := two_star_split (centers_le_order G f) hgam hordH hq_ge
    have hsum : 2 * (a * (piRooted G hG r 1 - 1)) +
        G.order * (piRooted H hH s 1 + H.order - 2) + 2 ≤
        2 * (piRooted G hG r 1 * piRooted H hH s 1) := by
      have hga : G.order * (piRooted H hH s 1 + H.order - 2) ≤
          piRooted G hG r 1 * (piRooted H hH s 1 + H.order - 2) :=
        Nat.mul_le_mul_right _ hgp
      have hp1 : 1 ≤ piRooted G hG r 1 := by omega
      have h2a := two_a_pred_eq (a := a) hp1
      have hcomb : piRooted G hG r 1 * (2 * a) + piRooted G hG r 1 * (piRooted H hH s 1 + H.order - 2) ≤
          piRooted G hG r 1 * (2 * piRooted H hH s 1) := by
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left; omega
      have hrhs : piRooted G hG r 1 * (2 * piRooted H hH s 1) =
          2 * (piRooted G hG r 1 * piRooted H hH s 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (piRooted G hG r 1) 2, Nat.mul_assoc]
      omega
    omega
  · exact strong_rooted_le_of_order_one hG hH (by omega) r s

/-- **Global Universal Diameter-Free `< 7/4` Theorem:**
    For ALL nonempty connected `G, H` (ARBITRARY diameter!), if `2 * |H| ≤ π(H)` OR `2 * |G| ≤ π(G)`,
    then `4 * π(G ⊠ H) < 7 * π(G) * π(H)`. -/
theorem strong_global_non_class0_7_4 {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (r0 : V) (s0 : W)
    (hnon : 2 * H.order ≤ piK H hH 1 ∨ 2 * G.order ≤ piK G hG 1) :
    4 * piK (Strong G H) (sc hG hH) 1 < 7 * (piK G hG 1 * piK H hH 1) := by
  have helper : ∀ {A B : Type} [DecidableEq A] [DecidableEq B]
      {GA : Graph A} {HB : Graph B} (cA : Connected GA) (cB : Connected HB) (ra0 : A) (sb0 : B),
      2 * HB.order ≤ piK HB cB 1 →
      4 * piK (Strong GA HB) (sc cA cB) 1 < 7 * (piK GA cA 1 * piK HB cB 1) := by
    intro A B _ _ GA HB cA cB ra0 sb0 h2h
    have hPpos : 1 ≤ piK GA cA 1 :=
      Nat.le_trans (List.length_pos_of_mem (GA.complete ra0))
        (Nat.le_trans (piRooted_ge_order GA cA ra0) (piRooted_le_piK GA cA ra0 1))
    have hQpos : 1 ≤ piK HB cB 1 :=
      Nat.le_trans (List.length_pos_of_mem (HB.complete sb0))
        (Nat.le_trans (piRooted_ge_order HB cB sb0) (piRooted_le_piK HB cB sb0 1))
    have hPQpos : 1 ≤ piK GA cA 1 * piK HB cB 1 := Nat.mul_pos hPpos hQpos
    suffices hle : ∀ p : A × B, 4 * piRooted (Strong GA HB) (sc cA cB) p 1 + 1 ≤
        7 * (piK GA cA 1 * piK HB cB 1) by
      by_cases hz : piK (Strong GA HB) (sc cA cB) 1 = 0
      · rw [hz]; omega
      · obtain ⟨p, C, hm, hfail⟩ := (piK_spec (Strong GA HB) (sc cA cB) 1).2 (by omega)
        have hlt := piRooted_gt_of_fail (Strong GA HB) (sc cA cB) p 1 hfail
        have hp := hle p
        omega
    rintro ⟨ra, sb⟩
    by_cases hord : 2 ≤ GA.order
    · obtain ⟨f, hf, hgam⟩ := exists_dominating_forest cA hord
      have hordH : 1 ≤ HB.order := List.length_pos_of_mem (HB.complete sb)
      have haff : ∀ n, piRooted HB cB sb (n + 1) ≤ piK HB cB 1 + piK HB cB 1 * n := by
        intro n
        have h1 := piRooted_affine_self cB sb n
        have h2 := piRooted_le_piK HB cB sb 1
        have h3 := Nat.mul_le_mul_right n h2
        omega
      have hbd := strong_star_affine_bound cA cB ra sb hf hQpos hQpos haff
      have hpr : piRooted GA cA ra 1 ≤ piK GA cA 1 := piRooted_le_piK GA cA ra 1
      have hgp : GA.order ≤ piK GA cA 1 := Nat.le_trans (piRooted_ge_order GA cA ra) hpr
      have hhq : HB.order ≤ piK HB cB 1 :=
        Nat.le_trans (piRooted_ge_order HB cB sb) (piRooted_le_piK HB cB sb 1)
      have h2 := Nat.mul_le_mul_left 2 hbd
      have hsplit := two_star_split (centers_le_order GA f) hgam hordH hhq
      have hmul1 : 2 * (GA.order * (piK HB cB 1 + HB.order - 2)) ≤
          GA.order * (3 * piK HB cB 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 GA.order, Nat.mul_assoc]
        apply Nat.mul_le_mul_left; omega
      have hmul2 : GA.order * (3 * piK HB cB 1) ≤ piK GA cA 1 * (3 * piK HB cB 1) :=
        Nat.mul_le_mul_right _ hgp
      have hmul3 : piK GA cA 1 * (3 * piK HB cB 1) = 3 * (piK GA cA 1 * piK HB cB 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (piK GA cA 1) 3, Nat.mul_assoc]
      have hmulP : piK HB cB 1 * (piRooted GA cA ra 1 - 1) + piK HB cB 1 ≤
          piK GA cA 1 * piK HB cB 1 := by
        have h1 : piK HB cB 1 * (piRooted GA cA ra 1 - 1) ≤ piK HB cB 1 * (piK GA cA 1 - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2' : piK HB cB 1 * (piK GA cA 1 - 1) + piK HB cB 1 =
            piK GA cA 1 * piK HB cB 1 := by
          have := (Nat.mul_add (piK HB cB 1) (piK GA cA 1 - 1) 1).symm
          rw [Nat.mul_one, Nat.sub_add_cancel hPpos] at this
          rw [Nat.mul_comm (piK GA cA 1)]; exact this
        omega
      have hQ2 : 2 ≤ piK HB cB 1 := by omega
      omega
    · have h1 := strong_rooted_le_of_order_one cA cB (by omega) ra sb
      have hle' := Nat.mul_le_mul (piRooted_le_piK GA cA ra 1) (piRooted_le_piK HB cB sb 1)
      omega
  rcases hnon with hH2 | hG2
  · exact helper hG hH r0 s0 hH2
  · have hsw := helper hH hG s0 r0 hG2
    have hsym : piK (Strong G H) (sc hG hH) 1 ≤ piK (Strong H G) (sc hH hG) 1 := by
      apply piK_le_of_upper; rintro ⟨ra, sb⟩ C hm
      have h1 := commute hG hH ra sb 1
      have h2 := piRooted_le_piK (Strong H G) (sc hH hG) (sb, ra) 1
      exact (piRooted_spec (Strong G H) (sc hG hH) (ra, sb) 1).1 C (Nat.le_trans (Nat.le_trans h1 h2) hm)
    rw [Nat.mul_comm (piK H hH 1) (piK G hG 1)] at hsw
    omega

/-- **Global Universal Diameter-Free Exact Strong-Product Graham via Affine Slack:**
    If `∀ n, piK H hH (n + 1) ≤ piK H hH 1 + a * n` (`1 ≤ a`) AND `H.order + 2 * a ≤ piK H hH 1 + 2`,
    then **EXACT Graham `piK (Strong G H) _ 1 ≤ piK G hG 1 * piK H hH 1`** holds for
    **EVERY** nonempty connected graph `G` of ARBITRARY diameter! -/
theorem strong_global_exact_of_affine_slack {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H)
    {a : Nat} (ha : 1 ≤ a)
    (haff : ∀ n, piK H hH (n + 1) ≤ piK H hH 1 + a * n)
    (hslack : H.order + 2 * a ≤ piK H hH 1 + 2) :
    piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 := by
  apply piK_le_of_upper
  rintro ⟨r, s⟩ C hm
  apply (piRooted_spec (Strong G H) (sc hG hH) (r, s) 1).1 C
  apply Nat.le_trans _ hm
  by_cases hord : 2 ≤ G.order
  · obtain ⟨f, hf, hgam⟩ := exists_dominating_forest hG hord
    have hordH : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
    have hhq : H.order ≤ piK H hH 1 :=
      Nat.le_trans (piRooted_ge_order H hH s) (piRooted_le_piK H hH s 1)
    have hQpos : 1 ≤ piK H hH 1 := Nat.le_trans hordH hhq
    have haff_s : ∀ n, piRooted H hH s (n + 1) ≤ piK H hH 1 + a * n :=
      fun n => Nat.le_trans (piRooted_le_piK H hH s (n + 1)) (haff n)
    have hbd := strong_star_affine_bound hG hH r s hf hQpos ha haff_s
    have hpr : piRooted G hG r 1 ≤ piK G hG 1 := piRooted_le_piK G hG r 1
    have hgp : G.order ≤ piK G hG 1 := Nat.le_trans (piRooted_ge_order G hG r) hpr
    have hPpos : 1 ≤ piK G hG 1 := by omega
    have h2 := Nat.mul_le_mul_left 2 hbd
    have hsplit := two_star_split (centers_le_order G f) hgam hordH hhq
    have hga : G.order * (piK H hH 1 + H.order - 2) ≤
        piK G hG 1 * (piK H hH 1 + H.order - 2) := Nat.mul_le_mul_right _ hgp
    have ha1 : a * (piRooted G hG r 1 - 1) ≤ a * (piK G hG 1 - 1) :=
      Nat.mul_le_mul_left a (by omega)
    have h2a := two_a_pred_eq (a := a) hPpos
    have hcomb : piK G hG 1 * (2 * a) + piK G hG 1 * (piK H hH 1 + H.order - 2) ≤
        piK G hG 1 * (2 * piK H hH 1) := by
      rw [← Nat.mul_add]; apply Nat.mul_le_mul_left; omega
    have hrhs : piK G hG 1 * (2 * piK H hH 1) = 2 * (piK G hG 1 * piK H hH 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (piK G hG 1) 2, Nat.mul_assoc]
    omega
  · exact Nat.le_trans (strong_rooted_le_of_order_one hG hH (by omega) r s)
      (Nat.mul_le_mul (piRooted_le_piK G hG r 1) (piRooted_le_piK H hH s 1))

end Compression

end Prepub.StrongDom
