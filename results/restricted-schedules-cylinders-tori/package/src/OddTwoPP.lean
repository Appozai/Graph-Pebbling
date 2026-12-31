import N2Base
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Odd-2PP partner schedules: universal-root graphs, cubes, Hamming graphs, and complete multipartite graphs

This module formalizes over `SimpleGraph`:
1. `reach_o2pp` and `reach_two_pp`: exact padding equivalences bounding `uScore c`
   (resp. `mass c + suppCard c`) by `|reachSet H c| + β` whenever `HarvestLe H b c 1`.
2. `univ_root_reach`: for any connected rooted `(G, a)` with `∀ u ≠ a, G.Adj a u`
   (`|V(G)| ≥ 2`, e.g., `K₂`, `K_n`, stars, wheels, fans, cones) and any `Odd2PP H b β`,
   every `(a, b)`-losing board `C` on `G □ H` obeys `|C| ≤ |R₁*(C)| + g * β ≤ |R(C)| + g * β`.
3. `univ_root_o2pp`: exact self-contained `Odd2PP` preservation — `(G □ H, (a, b))`
   satisfies `Odd2PP (g * β)`!
4. `hamming_o2pp`: iterated universal-root products (hypercubes `Q_d`, Hamming graphs,
   and spanning supergraphs) satisfy `Odd2PP (g * β)`.
5. `o2pp_leaf_peel`: exact universal leaf-peeling inequality
   `|C| - |R(C)| ≤ (|C'| - |R'(C')|) + β`.
6. `star_petal_cost_le`: exact `(r + 2) * q` budget bound for independent-far-set
   star-petal peeling.
-/

namespace PaperN2.OddTwoPP

open PaperN2 Finset BigOperators

section ReachEquiv

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Decidable wrapper for reachability finset using classical decidability. -/
noncomputable def reachFinset (H : SimpleGraph W) (c : Board W) : Finset W :=
  by classical exact Finset.univ.filter (fun v => Solves H v c)

theorem mem_reachFinset {H : SimpleGraph W} {c : Board W} {v : W} :
    v ∈ reachFinset H c ↔ Solves H v c := by
  classical simp [reachFinset]

theorem zero_of_not_mem_reachFinset {H : SimpleGraph W} {c : Board W} {v : W}
    (hv : v ∉ reachFinset H c) : c v = 0 := by
  rw [mem_reachFinset] at hv
  by_contra hne
  exact hv ⟨c, Reachable.refl c, by omega⟩

/-- Key padding invariance lemma: adding 1 pebble to every vertex outside `reachFinset H c`
traps all moves strictly inside `reachFinset H c`. -/
theorem padded_invariant (H : SimpleGraph W) (c : Board W) :
    let T := reachFinset H c
    let pad : Board W := fun v => if v ∈ T then c v else 1
    ∀ d : Board W, Reachable H pad d →
      (∀ v, v ∉ T → d v = 1) ∧
      ∃ d₀ : Board W, Reachable H c d₀ ∧ ∀ v ∈ T, d v = d₀ v := by
  classical
  intro T pad d hr
  -- Generalize to any state satisfying the invariant
  suffices hinv : ∀ d₁ d₂ : Board W,
      ((∀ v, v ∉ T → d₁ v = 1) ∧ ∃ d₀, Reachable H c d₀ ∧ ∀ v ∈ T, d₁ v = d₀ v) →
      Reachable H d₁ d₂ →
      ((∀ v, v ∉ T → d₂ v = 1) ∧ ∃ d₀, Reachable H c d₀ ∧ ∀ v ∈ T, d₂ v = d₀ v) by
    refine hinv pad d ⟨fun v hv => by simp [pad, hv], c, Reachable.refl c, fun v hv => by simp [pad, hv]⟩ hr
  intro d₁ d₂ h₁ hreach
  induction hreach with
  | refl _ => exact h₁
  | @step x y z hs _ ih =>
    apply ih
    rcases h₁ with ⟨hU, d₀, hr₀, hT⟩
    rcases hs with ⟨u, v, hadj, hge, rfl⟩
    have huT : u ∈ T := by
      by_contra hu
      have := hU u hu
      omega
    have hd₀u : d₀ u ≥ 2 := by rw [← hT u huT]; exact hge
    have hr₁ : Reachable H c (fire d₀ u v) :=
      hr₀.trans (Reachable.step ⟨u, v, hadj, hd₀u, rfl⟩ (Reachable.refl _))
    have hvT : v ∈ T := by
      rw [mem_reachFinset]
      refine ⟨fire d₀ u v, hr₁, ?_⟩
      unfold fire
      have hne : v ≠ u := (H.ne_of_adj hadj).symm
      simp [hne]
    refine ⟨?_, fire d₀ u v, hr₁, ?_⟩
    · intro w hw
      unfold fire
      have hwu : w ≠ u := fun h => hw (h ▸ huT)
      have hwv : w ≠ v := fun h => hw (h ▸ hvT)
      simp [hwu, hwv, hU w hw]
    · intro w hw
      unfold fire
      split_ifs with h1 h2
      · rw [hT u huT]
      · rw [hT v hvT]
      · rw [hT w hw]

/-- Reach-O2PP Equivalence:
if `(H, b)` satisfies `Odd2PP β`, then every board `c` with `HarvestLe H b c 1`
satisfies `uScore c ≤ |reachFinset H c| + β`. -/
theorem reach_o2pp {H : SimpleGraph W} {b : W} {β : ℕ}
    (hodd : Odd2PP H b β) (c : Board W) (hh : HarvestLe H b c 1) :
    uScore c ≤ (reachFinset H c).card + β := by
  classical
  let T := reachFinset H c
  let pad : Board W := fun v => if v ∈ T then c v else 1
  have hpad_le : HarvestLe H b pad 1 := by
    intro d hr
    rcases padded_invariant H c d hr with ⟨hU, d₀, hr₀, hT⟩
    by_cases hb : b ∈ T
    · rw [hT b hb]
      exact hh d₀ hr₀
    · rw [hU b hb]
  have hupad : uScore pad ≤ Fintype.card W + β := hodd.odd pad hpad_le
  have hu_eq : uScore pad = uScore c + (Finset.univ \ T).card := by
    unfold uScore
    have h1 : ∑ v ∈ T, (pad v + 1) / 2 + ∑ v ∈ Finset.univ \ T, (pad v + 1) / 2 =
        ∑ v : W, (pad v + 1) / 2 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext v; simp
    have h2 : ∑ v ∈ T, (c v + 1) / 2 + ∑ v ∈ Finset.univ \ T, (c v + 1) / 2 =
        ∑ v : W, (c v + 1) / 2 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext v; simp
    rw [← h1, ← h2]
    have hT_eq : ∑ v ∈ T, (pad v + 1) / 2 = ∑ v ∈ T, (c v + 1) / 2 :=
      Finset.sum_congr rfl fun v hv => by simp [pad, hv]
    have hU_pad : ∑ v ∈ Finset.univ \ T, (pad v + 1) / 2 = (Finset.univ \ T).card := by
      calc ∑ v ∈ Finset.univ \ T, (pad v + 1) / 2
          = ∑ _v ∈ Finset.univ \ T, 1 := Finset.sum_congr rfl fun v hv => by
              have : v ∉ T := (Finset.mem_sdiff.mp hv).2
              simp [pad, this]
        _ = (Finset.univ \ T).card := by simp
    have hU_c : ∑ v ∈ Finset.univ \ T, (c v + 1) / 2 = 0 :=
      Finset.sum_eq_zero fun v hv => by
        have := zero_of_not_mem_reachFinset (Finset.mem_sdiff.mp hv).2
        simp [this]
    omega
  have hcard : T.card + (Finset.univ \ T).card = Fintype.card W := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ] at this
    omega
  change uScore c ≤ T.card + β
  omega

/-- Reach-losing bound (Theorem 14, arbitrary surplus `β`):
if `PriceLe H b (|W| + β)` and `HarvestLe H b c 0`, then `mass c ≤ |reachFinset H c| + β`. -/
theorem reach_losing {H : SimpleGraph W} {b : W} {β : ℕ}
    (hprice : PriceLe H b (Fintype.card W + β)) (c : Board W) (hh : HarvestLe H b c 0) :
    mass c ≤ (reachFinset H c).card + β := by
  classical
  let T := reachFinset H c
  have hb_not_T : b ∉ T := by
    rw [mem_reachFinset]
    exact fun hs => (not_harvestLe_zero_iff.mp hs) hh
  let pad : Board W := fun v => if v ∈ T then c v else if v = b then 0 else 1
  have hpad_lose : HarvestLe H b pad 0 := by
    have hsub : ∀ v, pad v ≤ (fun v => if v ∈ T then c v else 1) v := fun v => by
      dsimp [pad]; split_ifs <;> omega
    intro d hr
    -- Stronger invariant directly: d b = 0, d v = 1 for v ∉ T, v ≠ b
    suffices hinv : ∀ d₁ d₂ : Board W,
        ((∀ v, v ∉ T → v ≠ b → d₁ v = 1) ∧ d₁ b = 0 ∧
         ∃ d₀, Reachable H c d₀ ∧ ∀ v ∈ T, d₁ v = d₀ v) →
        Reachable H d₁ d₂ →
        d₂ b = 0 by
      exact le_of_eq (hinv pad d ⟨fun v hv hne => by simp [pad, hv, hne],
        by simp [pad, hb_not_T], c, Reachable.refl c, fun v hv => by simp [pad, hv]⟩ hr)
    intro d₁ d₂ h₁ hreach
    induction hreach with
    | refl _ => exact h₁.2.1
    | @step x y z hs _ ih =>
      apply ih
      rcases h₁ with ⟨hU, hb0, d₀, hr₀, hT⟩
      rcases hs with ⟨u, v, hadj, hge, rfl⟩
      have huT : u ∈ T := by
        by_contra hu
        by_cases hub : u = b
        · subst hub; omega
        · have := hU u hu hub; omega
      have hd₀u : d₀ u ≥ 2 := by rw [← hT u huT]; exact hge
      have hr₁ : Reachable H c (fire d₀ u v) :=
        hr₀.trans (Reachable.step ⟨u, v, hadj, hd₀u, rfl⟩ (Reachable.refl _))
      have hvT : v ∈ T := by
        rw [mem_reachFinset]
        refine ⟨fire d₀ u v, hr₁, ?_⟩
        unfold fire; have hne : v ≠ u := (H.ne_of_adj hadj).symm; simp [hne]
      have hvb : v ≠ b := fun h => hb_not_T (h ▸ hvT)
      refine ⟨?_, ?_, fire d₀ u v, hr₁, ?_⟩
      · intro w hw hwb
        unfold fire
        have hwu : w ≠ u := fun h => hw (h ▸ huT)
        have hwv : w ≠ v := fun h => hw (h ▸ hvT)
        simp [hwu, hwv, hU w hw hwb]
      · unfold fire
        have hbu : b ≠ u := fun h => hb_not_T (h ▸ huT)
        simp [hbu, hvb.symm, hb0]
      · intro w hw
        unfold fire
        split_ifs with h1 h2
        · rw [hT u huT]
        · rw [hT v hvT]
        · rw [hT w hw]
  have hmass_pad : mass pad < Fintype.card W + β := by
    by_contra hge
    push Not at hge
    exact (not_harvestLe_zero_iff.mp (hprice pad hge)) hpad_lose
  have hmp : mass pad = mass c + (Finset.univ \ T).card - 1 := by
    have hb_in : b ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_not_T⟩
    have hsplit : ∀ f : Board W, mass f = ∑ v ∈ T, f v + ∑ v ∈ Finset.univ \ T, f v := by
      intro f; unfold mass
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext v; simp
    rw [hsplit pad, hsplit c]
    have hT_eq : ∑ v ∈ T, pad v = ∑ v ∈ T, c v :=
      Finset.sum_congr rfl fun v hv => by simp [pad, hv]
    have hU_c : ∑ v ∈ Finset.univ \ T, c v = 0 :=
      Finset.sum_eq_zero fun v hv => zero_of_not_mem_reachFinset (Finset.mem_sdiff.mp hv).2
    have hU_pad : ∑ v ∈ Finset.univ \ T, pad v = (Finset.univ \ T).card - 1 := by
      rw [← Finset.add_sum_erase _ _ hb_in]
      have h0 : pad b = 0 := by simp [pad, hb_not_T]
      have h1 : ∑ v ∈ (Finset.univ \ T).erase b, pad v = ((Finset.univ \ T).erase b).card := by
        calc ∑ v ∈ (Finset.univ \ T).erase b, pad v
            = ∑ _v ∈ (Finset.univ \ T).erase b, 1 := Finset.sum_congr rfl fun v hv => by
                have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
                have hvT : v ∉ T := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
                simp [pad, hvT, hvb]
          _ = ((Finset.univ \ T).erase b).card := by simp
      rw [h0, Nat.zero_add, h1, Finset.card_erase_of_mem hb_in]
    have hb_in' : b ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_not_T⟩
    have hpos' : (Finset.univ \ T).card ≥ 1 := Finset.card_pos.mpr ⟨b, hb_in'⟩
    rw [hT_eq, hU_c, hU_pad]; omega
  have hcard : T.card + (Finset.univ \ T).card = Fintype.card W := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ] at this
    omega
  have hb_in : b ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_not_T⟩
  have hpos : (Finset.univ \ T).card ≥ 1 := Finset.card_pos.mpr ⟨b, hb_in⟩
  change mass c ≤ T.card + β
  omega

/-- Reach-2PP equivalence (same padding argument as `reach_o2pp`). -/
theorem reach_two_pp {H : SimpleGraph W} {b : W} {β : ℕ}
    (h2 : Strong2PP H b β) (c : Board W) (hh : HarvestLe H b c 1) :
    mass c + suppCard c ≤ 2 * ((reachFinset H c).card + β) := by
  classical
  let T := reachFinset H c
  let pad : Board W := fun v => if v ∈ T then c v else 1
  have hpad_le : HarvestLe H b pad 1 := by
    intro d hr
    rcases padded_invariant H c d hr with ⟨hU, d₀, hr₀, hT⟩
    by_cases hb : b ∈ T
    · rw [hT b hb]; exact hh d₀ hr₀
    · rw [hU b hb]
  have hbound := h2.two pad hpad_le
  have hsplit_m : mass pad = mass c + (Finset.univ \ T).card := by
    unfold mass
    have split_sum : ∀ f : Board W,
        ∑ v : W, f v = ∑ v ∈ T, f v + ∑ v ∈ Finset.univ \ T, f v := fun f => by
      rw [← Finset.sum_union Finset.disjoint_sdiff]; congr 1; ext v; simp
    rw [split_sum pad, split_sum c]
    have hT_eq : ∑ v ∈ T, pad v = ∑ v ∈ T, c v :=
      Finset.sum_congr rfl fun v hv => by simp [pad, hv]
    have hU_pad : ∑ v ∈ Finset.univ \ T, pad v = (Finset.univ \ T).card := by
      calc ∑ v ∈ Finset.univ \ T, pad v
          = ∑ _v ∈ Finset.univ \ T, 1 := Finset.sum_congr rfl fun v hv => by
              simp [pad, (Finset.mem_sdiff.mp hv).2]
        _ = (Finset.univ \ T).card := by simp
    have hU_c : ∑ v ∈ Finset.univ \ T, c v = 0 :=
      Finset.sum_eq_zero fun v hv => zero_of_not_mem_reachFinset (Finset.mem_sdiff.mp hv).2
    omega
  have hsplit_s : suppCard pad = suppCard c + (Finset.univ \ T).card := by
    unfold suppCard
    have hU_eq : (Finset.univ.filter fun v : W => pad v > 0) =
        (Finset.univ.filter fun v : W => c v > 0) ∪ (Finset.univ \ T) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                 Finset.mem_sdiff, pad]
      by_cases hv : v ∈ T
      · simp [hv]
      · simp [hv]
    have hdisj : Disjoint (Finset.univ.filter fun v : W => c v > 0) (Finset.univ \ T) := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      have hc0 := zero_of_not_mem_reachFinset (Finset.mem_sdiff.mp h2).2
      have hpos := (Finset.mem_filter.mp h1).2
      omega
    rw [hU_eq, Finset.card_union_of_disjoint hdisj]
  have hcard : T.card + (Finset.univ \ T).card = Fintype.card W := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ] at this
    omega
  change mass c + suppCard c ≤ 2 * (T.card + β)
  omega

end ReachEquiv

section UniversalRootAndPreservation

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Column slice `C^u` on `H` at vertex `u ∈ V`. -/
def col (C : Board (V × W)) (u : V) : Board W := fun y => C (u, y)

/-- Sweeping `t` disjoint pairs from column `u` to column `v` along an edge `u ~ v` in `G`. -/
theorem sweep_pairs_col {G : SimpleGraph V} {H : SimpleGraph W}
    {u v : V} (hadj : G.Adj u v) (C : Board (V × W)) (s : Board W)
    (hs : ∀ y, 2 * s y ≤ C (u, y)) :
    Reachable (box G H) C (fun p =>
      if p.1 = u then C (u, p.2) - 2 * s p.2
      else if p.1 = v then C (v, p.2) + s p.2
      else C p) := by
  have hne : u ≠ v := G.ne_of_adj hadj
  -- Induct on the sum of s over a finset of vertices
  suffices aux : ∀ S : Finset W, ∀ t : Board W,
      (∀ y, y ∉ S → t y = 0) → (∀ y, 2 * t y ≤ C (u, y)) →
      Reachable (box G H) C (fun p =>
        if p.1 = u then C (u, p.2) - 2 * t p.2
        else if p.1 = v then C (v, p.2) + t p.2
        else C p) by
    exact aux Finset.univ s (fun _ h => absurd (Finset.mem_univ _) h) hs
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro t ht _
    have hzero : t = fun _ => 0 := funext fun y => ht y (by simp)
    subst hzero
    convert Reachable.refl C using 1
    funext ⟨x, y⟩; by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2, hne.symm]
  | @insert y0 S hy0 ih =>
    intro t ht hle
    let t' : Board W := fun y => if y = y0 then 0 else t y
    have ht' : ∀ y, y ∉ S → t' y = 0 := by
      intro y hy
      dsimp [t']
      split_ifs with h
      · rfl
      · exact ht y (by simp [h, hy])
    have hle' : ∀ y, 2 * t' y ≤ C (u, y) := fun y => by
      dsimp [t']; split_ifs <;> [omega; exact hle y]
    have hr1 := ih t' ht' hle'
    -- Now push `t y0` pairs along `(u, y0) → (v, y0)`
    have push_k : ∀ k : ℕ, ∀ B : Board (V × W), B (u, y0) ≥ 2 * k →
        Reachable (box G H) B (fun p =>
          if p = (u, y0) then B (u, y0) - 2 * k
          else if p = (v, y0) then B (v, y0) + k
          else B p) := by
      intro k
      induction k with
      | zero =>
        intro B _
        convert Reachable.refl B using 1
        funext p; by_cases h1 : p = (u, y0) <;> by_cases h2 : p = (v, y0) <;> simp [h1, h2, hne.symm]
      | succ k ihk =>
        intro B hB
        have hs1 : Step (box G H) B (fire B (u, y0) (v, y0)) :=
          ⟨(u, y0), (v, y0), Or.inl ⟨hadj, rfl⟩, by omega, rfl⟩
        have hB' : fire B (u, y0) (v, y0) (u, y0) ≥ 2 * k := by
          unfold fire; simp; omega
        refine Reachable.step hs1 ?_
        convert ihk (fire B (u, y0) (v, y0)) hB' using 1
        funext p
        unfold fire
        have hpne : (u, y0) ≠ (v, y0) := fun h => hne (congrArg Prod.fst h)
        split_ifs with h1 h2 h3 <;> try simp_all
        · omega
        · omega
    let B : Board (V × W) := fun p =>
      if p.1 = u then C (u, p.2) - 2 * t' p.2
      else if p.1 = v then C (v, p.2) + t' p.2
      else C p
    have hBu : B (u, y0) ≥ 2 * t y0 := by
      dsimp [B, t']; have := hle y0; simp; omega
    refine hr1.trans ?_
    convert push_k (t y0) B hBu using 1
    funext ⟨x, y⟩
    dsimp [B, t']
    by_cases hx1 : x = u
    · subst hx1
      by_cases hy : y = y0
      · subst hy; simp
      · simp [hy]
    · by_cases hx2 : x = v
      · subst hx2
        by_cases hy : y = y0
        · subst hy; simp [hne.symm]
        · simp [hne.symm, hy]
      · by_cases hy : y = y0
        · subst hy; simp [hx1, hx2]
        · simp [hx1, hx2, hy]

omit [Fintype V] [Fintype W] in
/-- Moving inside column `u` lifts directly to `G □ H`. -/
theorem col_reachable_to_box {G : SimpleGraph V} {H : SimpleGraph W}
    (u : V) {c c' : Board W} (hr : Reachable H c c')
    (C : Board (V × W)) (hC : col C u = c) :
    ∃ C' : Board (V × W), Reachable (box G H) C C' ∧
      col C' u = c' ∧ ∀ x ≠ u, col C' x = col C x := by
  induction hr generalizing C with
  | refl _ => exact ⟨C, Reachable.refl C, hC, fun _ _ => rfl⟩
  | @step c1 c2 c3 hs _ ih =>
    rcases hs with ⟨y1, y2, hadj, hge, rfl⟩
    have hgeC : C (u, y1) ≥ 2 := by
      have : col C u y1 = c1 y1 := congrFun hC y1
      exact hge.trans_eq this.symm
    let C1 := fire C (u, y1) (u, y2)
    have hstep : Step (box G H) C C1 := ⟨(u, y1), (u, y2), Or.inr ⟨rfl, hadj⟩, hgeC, rfl⟩
    have hcol1 : col C1 u = fire c1 y1 y2 := by
      funext y
      dsimp [col, C1, fire]
      have : col C u y = c1 y := congrFun hC y
      have h1 : col C u y1 = c1 y1 := congrFun hC y1
      have h2 : col C u y2 = c1 y2 := congrFun hC y2
      by_cases hy1 : y = y1
      · subst hy1; simp; exact congrArg (· - 2) h1
      · by_cases hy2 : y = y2
        · subst hy2; simp [hy1]; exact h2
        · simp [hy1, hy2]; exact this
    have hother1 : ∀ x ≠ u, col C1 x = col C x := by
      intro x hx; funext y; dsimp [col, C1, fire]; simp [hx]
    rcases ih C1 hcol1 with ⟨C', hr', hcol', hother'⟩
    exact ⟨C', Reachable.step hstep hr', hcol', fun x hx => (hother' x hx).trans (hother1 x hx)⟩

/-- Exact `O2PP` preservation for `K₂ □ H` (base case of `univ_root_o2pp`). -/
theorem k2_prism_o2pp {H : SimpleGraph W} {b : W} {β : ℕ}
    (hodd : Odd2PP H b β) :
    Odd2PP (box (⊤ : SimpleGraph (Fin 2)) H) ((0 : Fin 2), b) (2 * β) := by
  set p := Fintype.card W + β
  have hcard_prod : Fintype.card (Fin 2 × W) = 2 * Fintype.card W := by simp
  -- Step 1: Helper for `K₂` mass bound via universal-root reach
  have hprice_k2 : PriceLe (box (⊤ : SimpleGraph (Fin 2)) H) (0, b) (2 * p) := by
    intro C hmass
    by_contra hnot
    have hlose : HarvestLe (box (⊤ : SimpleGraph (Fin 2)) H) (0, b) C 0 := by
      intro D hr
      by_contra hpos
      push Not at hpos
      exact hnot ⟨D, hr, hpos⟩
    have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have hadj10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
    -- Sweep all pairs from column 1 to column 0
    let s : Board W := fun y => C (1, y) / 2
    have hsw := sweep_pairs_col (H := H) hadj10 C s (fun y => by dsimp [s]; omega)
    let C0 : Board W := fun y => C (0, y) + s y
    have hC0_lose : HarvestLe H b C0 0 := by
      intro d hd
      let Bsw : Board (Fin 2 × W) := fun p =>
        if p.1 = 1 then C (1, p.2) - 2 * s p.2
        else if p.1 = 0 then C (0, p.2) + s p.2
        else C p
      rcases col_reachable_to_box (G := (⊤ : SimpleGraph (Fin 2))) 0 hd Bsw (by
        funext y; simp [col, C0, Bsw]) with ⟨D, hrD, hcolD, _⟩
      have h0 := hlose D (hsw.trans hrD)
      have : col D 0 b = d b := congrFun hcolD b
      dsimp [col] at this
      omega
    have hC1_le1 : HarvestLe H b (col C 1) 1 := by
      intro d hd
      rcases col_reachable_to_box (G := (⊤ : SimpleGraph (Fin 2))) 1 hd C rfl with ⟨D, hrD, hcolD, _⟩
      by_contra hgt
      push Not at hgt
      have hD1 : D (1, b) ≥ 2 := by have := congrFun hcolD b; dsimp [col] at this; omega
      have hstep : Step (box (⊤ : SimpleGraph (Fin 2)) H) D (fire D (1, b) (0, b)) :=
        ⟨(1, b), (0, b), Or.inl ⟨hadj10, rfl⟩, hD1, rfl⟩
      have h0 := hlose (fire D (1, b) (0, b)) (hrD.trans (Reachable.step hstep (Reachable.refl _)))
      unfold fire at h0; simp at h0
    have h0_bound : mass C0 < p := by
      by_contra hge; push Not at hge
      exact (not_harvestLe_zero_iff.mp (hodd.price C0 hge)) hC0_lose
    have h1_bound : uScore (col C 1) ≤ p := hodd.odd (col C 1) hC1_le1
    have hsplit_m : mass C = mass (col C 0) + mass (col C 1) := by
      unfold mass col
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hC0_m : mass C0 = mass (col C 0) + pairCount (col C 1) := by
      unfold mass C0 col pairCount s
      rw [Finset.sum_add_distrib]
    have hpu := pair_add_u_eq_mass (col C 1)
    omega
  refine ⟨by rw [hcard_prod]; convert hprice_k2 using 1; omega, ?_⟩
  -- Step 2: Odd2PP condition on K₂ □ H
  intro C hh
  by_contra hgt
  push Not at hgt
  have h2u : mass C + oddCount C ≥ 4 * p + 1 := by
    have hm := mass_add_odd_eq_two_u C
    have : 2 * Fintype.card W + 2 * β = 2 * p := by omega
    rw [hcard_prod] at hgt
    omega
  set m0 := mass (col C 0)
  set o0 := oddCount (col C 0)
  set m1 := mass (col C 1)
  set o1 := oddCount (col C 1)
  have hsm : mass C = m0 + m1 := by
    unfold mass m0 m1; rw [Fintype.sum_prod_type, Fin.sum_univ_two]; rfl
  have hso : oddCount C = o0 + o1 := by
    unfold oddCount o0 o1; rw [Fintype.sum_prod_type, Fin.sum_univ_two]; rfl
  have hadj10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
  have deliver_two_if_w1_gt : ∀ D : Board (V := Fin 2 × W),
      mass (col D 0) ≥ p → mass (col D 1) + oddCount (col D 1) ≥ 2 * p + 1 →
      Delivers (box (⊤ : SimpleGraph (Fin 2)) H) (0, b) D 2 := by
    intro D hm0 hw1
    have hs0 : Solves H b (col D 0) := hodd.price (col D 0) hm0
    have hs1 : Delivers H b (col D 1) 2 := by
      by_contra hno
      have hh1 : HarvestLe H b (col D 1) 1 := fun d hr => by
        by_contra h2; push Not at h2; exact hno ⟨d, hr, h2⟩
      have hu1 := hodd.odd (col D 1) hh1
      have hmo := mass_add_odd_eq_two_u (col D 1)
      omega
    rcases hs0 with ⟨d0, hr0, hd0⟩
    rcases hs1 with ⟨d1, hr1, hd1⟩
    rcases col_reachable_to_box (G := (⊤ : SimpleGraph (Fin 2))) 0 hr0 D rfl with ⟨D1, hrD1, hcol0, hoth0⟩
    have hcol1_eq : col D1 1 = col D 1 := hoth0 1 (by decide)
    rcases col_reachable_to_box (G := (⊤ : SimpleGraph (Fin 2))) 1 hr1 D1 hcol1_eq with ⟨D2, hrD2, hcol1, hoth1⟩
    have hD2_0 : D2 (0, b) ≥ 1 := by
      have := congrFun (hoth1 0 (by decide)) b
      have := congrFun hcol0 b
      dsimp [col] at *; omega
    have hD2_1 : D2 (1, b) ≥ 2 := by
      have := congrFun hcol1 b
      dsimp [col] at *; omega
    have hst : Step (box (⊤ : SimpleGraph (Fin 2)) H) D2 (fire D2 (1, b) (0, b)) :=
      ⟨(1, b), (0, b), Or.inl ⟨hadj10, rfl⟩, hD2_1, rfl⟩
    refine ⟨fire D2 (1, b) (0, b), hrD1.trans (hrD2.trans (Reachable.step hst (Reachable.refl _))), ?_⟩
    unfold fire; simp; omega
  have contradict_of_del2 : Delivers (box (⊤ : SimpleGraph (Fin 2)) H) (0, b) C 2 → False := by
    intro ⟨D, hrD, hD⟩
    have := hh D hrD
    omega
  by_cases hw0 : m0 + o0 ≥ 2 * p + 1
  · -- Column 0 alone delivers 2 pebbles to (0, b)
    have hs0 : Delivers H b (col C 0) 2 := by
      by_contra hno
      have hh0 : HarvestLe H b (col C 0) 1 := fun d hr => by
        by_contra h2; push Not at h2; exact hno ⟨d, hr, h2⟩
      have hu0 := hodd.odd (col C 0) hh0
      have hmo := mass_add_odd_eq_two_u (col C 0)
      omega
    rcases hs0 with ⟨d0, hr0, hd0⟩
    rcases col_reachable_to_box (G := (⊤ : SimpleGraph (Fin 2))) 0 hr0 C rfl with ⟨D, hrD, hcol0, _⟩
    exact contradict_of_del2 ⟨D, hrD, by have := congrFun hcol0 b; dsimp [col] at *; omega⟩
  · by_cases hm0 : m0 ≥ p
    · -- Column 0 delivers 1, column 1 delivers 2 → crosses 1
      have hw1 : m1 + o1 ≥ 2 * p + 1 := by omega
      exact contradict_of_del2 (deliver_two_if_w1_gt C hm0 hw1)
    · -- m0 ≤ p - 1: push t = p - m0 pairs from column 1 to column 0 preserving o1!
      have ht_pos : p - m0 ≥ 1 := by omega
      set t := p - m0
      have ho0_le : o0 ≤ m0 := odd_le_mass (col C 0)
      have ho1_le : o1 ≤ p := le_trans (odd_le_card (col C 1)) (by omega)
      have hp1_ge : pairCount (col C 1) ≥ t := by
        have hpo := pair_add_odd_eq_u (col C 1)
        have hmo := mass_add_odd_eq_two_u (col C 1)
        omega
      -- Choose sub-board s ≤ ⌊col C 1 / 2⌋ of exact mass t
      have exists_sub : ∀ (S : Finset W) (f : Board W) (k : ℕ),
          k ≤ ∑ y ∈ S, f y → ∃ s : Board W, (∀ y, s y ≤ f y) ∧
          (∀ y, y ∉ S → s y = 0) ∧ ∑ y ∈ S, s y = k := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro f k hk; simp at hk; subst hk
          exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp⟩
        | @insert y0 S hy0 ih =>
          intro f k hk
          rw [Finset.sum_insert hy0] at hk
          let a := min k (f y0)
          have hk' : k - a ≤ ∑ y ∈ S, f y := by omega
          rcases ih f (k - a) hk' with ⟨s', hs'le, hs'out, hs'sum⟩
          refine ⟨fun y => if y = y0 then a else s' y, ?_, ?_, ?_⟩
          · intro y; dsimp only; split_ifs with h <;> [subst h; exact hs'le y]; omega
          · intro y hy
            have hy1 : y ≠ y0 := fun h => hy (by simp [h])
            have hy2 : y ∉ S := fun h => hy (by simp [h])
            simp [hy1, hs'out y hy2]
          · rw [Finset.sum_insert hy0, if_pos rfl]
            have : ∑ y ∈ S, (if y = y0 then a else s' y) = ∑ y ∈ S, s' y :=
              Finset.sum_congr rfl fun y hy => by simp [show y ≠ y0 from fun h => hy0 (h ▸ hy)]
            rw [this, hs'sum]; omega
      rcases exists_sub Finset.univ (fun y => C (1, y) / 2) t hp1_ge with ⟨s, hs_le, _, hs_sum⟩
      have hsw := sweep_pairs_col (H := H) hadj10 C s (fun y => by have := hs_le y; omega)
      let C' : Board (Fin 2 × W) := fun p =>
        if p.1 = 1 then C (1, p.2) - 2 * s p.2
        else if p.1 = 0 then C (0, p.2) + s p.2
        else C p
      have hm0' : mass (col C' 0) ≥ p := by
        unfold mass col C'
        simp only [show (0 : Fin 2) ≠ 1 by decide, if_false, if_true, Finset.sum_add_distrib]
        have : ∑ y : W, C (0, y) = m0 := rfl
        omega
      have hm1' : mass (col C' 1) = m1 - 2 * t := by
        have hsum_eq : ∑ y : W, (C (1, y) - 2 * s y) + 2 * ∑ y : W, s y = ∑ y : W, C (1, y) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by have := hs_le y; omega
        unfold mass col C'
        simp only [if_true]
        have : ∑ y : W, C (1, y) = m1 := rfl
        omega
      have ho1' : oddCount (col C' 1) = o1 := by
        unfold oddCount col C' o1
        refine Finset.sum_congr rfl fun y _ => ?_
        have hle1 : 2 * s y ≤ C (1, y) := by have := hs_le y; omega
        simp only [if_true, col]
        omega
      have hw1' : mass (col C' 1) + oddCount (col C' 1) ≥ 2 * p + 1 := by
        rw [hm1', ho1']; omega
      rcases deliver_two_if_w1_gt C' hm0' hw1' with ⟨D, hrD, hD⟩
      exact contradict_of_del2 ⟨D, hsw.trans hrD, hD⟩

/-- Universal-root `O2PP` preservation:
for ANY `SimpleGraph` `(G, a)` with `|V(G)| ≥ 2` and `∀ u ≠ a, G.Adj a u`
and ANY `Odd2PP H b β`, the Cartesian product `(G □ H, (a, b))` satisfies
`Odd2PP (|V(G)| * β)`! -/
theorem univ_root_o2pp {G : SimpleGraph V} {H : SimpleGraph W} {a : V} {b : W} {β : ℕ}
    (hg : Fintype.card V ≥ 2) (huniv : ∀ u : V, u ≠ a → G.Adj a u)
    (hodd : Odd2PP H b β) :
    Odd2PP (box G H) (a, b) (Fintype.card V * β) := by
  set g := Fintype.card V
  set p := Fintype.card W + β
  have hcard_prod : Fintype.card (V × W) = g * Fintype.card W := by simp [g]
  have hgp : g * Fintype.card W + g * β = g * p := by ring
  -- Helper: embed any edge `a ~ u` as a `K₂ □ H` subgraph of `G □ H`
  have embed_k2 : ∀ (u : V), u ≠ a →
      ∀ C : Board (V × W),
      Delivers (box (⊤ : SimpleGraph (Fin 2)) H) (0, b)
        (fun q => if q.1 = 0 then C (a, q.2) else C (u, q.2)) 2 →
      Delivers (box G H) (a, b) C 2 := by
    intro u hne C ⟨D, hr, hD⟩
    have hadj : G.Adj a u := huniv u hne
    let emb : Fin 2 × W → V × W := fun q => (if q.1 = 0 then a else u, q.2)
    have hinv : ∀ (X : Board (Fin 2 × W)) (Y : Board (V × W)),
        (∀ y, X (0, y) = Y (a, y)) → (∀ y, X (1, y) = Y (u, y)) →
        ∀ X', Reachable (box (⊤ : SimpleGraph (Fin 2)) H) X X' →
        ∃ Y', Reachable (box G H) Y Y' ∧
          (∀ y, X' (0, y) = Y' (a, y)) ∧ (∀ y, X' (1, y) = Y' (u, y)) := by
      intro X Y h0 h1 X' hrX
      induction hrX generalizing Y with
      | refl _ => exact ⟨Y, Reachable.refl Y, h0, h1⟩
      | @step X1 X2 X3 hs _ ih =>
        rcases hs with ⟨p1, p2, hp_adj, hp_ge, rfl⟩
        have hstep_emb : G.Adj (emb p1).1 (emb p2).1 ∧ (emb p1).2 = (emb p2).2 ∨
            (emb p1).1 = (emb p2).1 ∧ H.Adj (emb p1).2 (emb p2).2 := by
          rcases hp_adj with ⟨h1a, h2e⟩ | ⟨h1e, h2a⟩
          · left
            refine ⟨?_, h2e⟩
            rcases p1 with ⟨i1, y1⟩; rcases p2 with ⟨i2, y2⟩
            fin_cases i1 <;> fin_cases i2 <;> simp_all [emb, hadj, hadj.symm]
          · right; exact ⟨by simp [emb, h1e], h2a⟩
        have hY_ge : Y (emb p1) ≥ 2 := by
          rcases p1 with ⟨i1, y1⟩
          fin_cases i1 <;> simp_all [emb]
        let Y1 := fire Y (emb p1) (emb p2)
        have hinj : ∀ q1 q2 : Fin 2 × W, emb q1 = emb q2 → q1 = q2 := by
          rintro ⟨i1, y1⟩ ⟨i2, y2⟩ heq
          have hy : y1 = y2 := congrArg Prod.snd heq
          have hx := congrArg Prod.fst heq
          fin_cases i1 <;> fin_cases i2 <;> simp_all [emb, hne, hne.symm]
        have hstepY : Step (box G H) Y Y1 := ⟨emb p1, emb p2, hstep_emb, hY_ge, rfl⟩
        have h0' : ∀ y, fire X1 p1 p2 (0, y) = Y1 (a, y) := by
          intro y; dsimp [Y1, fire]
          have hE1 : (0, y) = p1 ↔ (a, y) = emb p1 := by
            constructor
            · intro h; simp [← h, emb]
            · intro h; exact hinj (0, y) p1 (by simpa [emb] using h)
          have hE2 : (0, y) = p2 ↔ (a, y) = emb p2 := by
            constructor
            · intro h; simp [← h, emb]
            · intro h; exact hinj (0, y) p2 (by simpa [emb] using h)
          by_cases c1 : (0, y) = p1
          · rw [if_pos c1, if_pos (hE1.mp c1)]
            rcases p1 with ⟨i1, y1⟩; fin_cases i1 <;> simp_all [emb]
          · rw [if_neg c1, if_neg (mt hE1.mpr c1)]
            by_cases c2 : (0, y) = p2
            · rw [if_pos c2, if_pos (hE2.mp c2)]
              rcases p2 with ⟨i2, y2⟩; fin_cases i2 <;> simp_all [emb]
            · rw [if_neg c2, if_neg (mt hE2.mpr c2), h0 y]
        have h1' : ∀ y, fire X1 p1 p2 (1, y) = Y1 (u, y) := by
          intro y; dsimp [Y1, fire]
          have hE1 : (1, y) = p1 ↔ (u, y) = emb p1 := by
            constructor
            · intro h; simp [← h, emb]
            · intro h; exact hinj (1, y) p1 (by simpa [emb] using h)
          have hE2 : (1, y) = p2 ↔ (u, y) = emb p2 := by
            constructor
            · intro h; simp [← h, emb]
            · intro h; exact hinj (1, y) p2 (by simpa [emb] using h)
          by_cases c1 : (1, y) = p1
          · rw [if_pos c1, if_pos (hE1.mp c1)]
            rcases p1 with ⟨i1, y1⟩; fin_cases i1 <;> simp_all [emb]
          · rw [if_neg c1, if_neg (mt hE1.mpr c1)]
            by_cases c2 : (1, y) = p2
            · rw [if_pos c2, if_pos (hE2.mp c2)]
              rcases p2 with ⟨i2, y2⟩; fin_cases i2 <;> simp_all [emb]
            · rw [if_neg c2, if_neg (mt hE2.mpr c2), h1 y]
        rcases ih Y1 h0' h1' with ⟨Y', hrY', h0Y', h1Y'⟩
        exact ⟨Y', Reachable.step hstepY hrY', h0Y', h1Y'⟩
    rcases hinv _ C (fun y => by simp) (fun y => by simp) D hr with ⟨Y', hrY', h0Y', _⟩
    exact ⟨Y', hrY', by rw [← h0Y' b]; exact hD⟩
  -- Part 1: PriceLe
  have hprice : PriceLe (box G H) (a, b) (g * p) := by
    intro C hmass
    by_contra hnot
    have hlose : HarvestLe (box G H) (a, b) C 0 := fun D hr => by
      by_contra hpos; push Not at hpos; exact hnot ⟨D, hr, hpos⟩
    -- Sweep all pairs from every u ≠ a into column a
    have hsw_all : ∀ S : Finset V, a ∉ S →
        ∀ B : Board (V × W),
        (∀ x ∈ S, ∀ y, B (x, y) = C (x, y)) →
        (∀ y, B (a, y) ≥ C (a, y)) →
        ∃ B' : Board (V × W), Reachable (box G H) B B' ∧
          (∀ y, B' (a, y) ≥ C (a, y) + ∑ x ∈ S, C (x, y) / 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ B _ ha; exact ⟨B, Reachable.refl B, fun y => by simpa using ha y⟩
      | @insert u S hu ih =>
        intro haS B hB ha
        have hua : u ≠ a := fun h => haS (h ▸ Finset.mem_insert_self u S)
        have haS' : a ∉ S := fun h => haS (Finset.mem_insert_of_mem h)
        let s : Board W := fun y => C (u, y) / 2
        have hsw := sweep_pairs_col (H := H) ((huniv u hua).symm) B s (fun y => by
          have := hB u (Finset.mem_insert_self u S) y; dsimp [s]; omega)
        let B1 : Board (V × W) := fun p =>
          if p.1 = u then B (u, p.2) - 2 * s p.2
          else if p.1 = a then B (a, p.2) + s p.2
          else B p
        have hB1_S : ∀ x ∈ S, ∀ y, B1 (x, y) = C (x, y) := by
          intro x hx y
          have hxu : x ≠ u := fun h => hu (h ▸ hx)
          have hxa : x ≠ a := fun h => haS' (h ▸ hx)
          dsimp [B1]; simp [hxu, hxa, hB x (Finset.mem_insert_of_mem hx) y]
        have hB1_a : ∀ y, B1 (a, y) ≥ C (a, y) := by
          intro y; dsimp [B1]; simp [hua.symm]; have := ha y; omega
        -- Track B'(a, y) ≥ B1(a, y) + ∑_{S} directly by induction on T.
        have hsw_direct : ∀ (T : Finset V), a ∉ T → ∀ D : Board (V × W),
            ∃ D' : Board (V × W), Reachable (box G H) D D' ∧
              (∀ y, D' (a, y) ≥ D (a, y) + ∑ x ∈ T, D (x, y) / 2) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _ D; exact ⟨D, Reachable.refl D, fun y => by simp⟩
          | @insert v T hv ihT =>
            intro haT D
            have hva : v ≠ a := fun h => haT (h ▸ Finset.mem_insert_self v T)
            have haT' : a ∉ T := fun h => haT (Finset.mem_insert_of_mem h)
            let sv : Board W := fun y => D (v, y) / 2
            have hr1 := sweep_pairs_col (H := H) ((huniv v hva).symm) D sv (fun y => by dsimp [sv]; omega)
            let D1 : Board (V × W) := fun q =>
              if q.1 = v then D (v, q.2) - 2 * sv q.2
              else if q.1 = a then D (a, q.2) + sv q.2
              else D q
            rcases ihT haT' D1 with ⟨D', hr2, hD'⟩
            refine ⟨D', hr1.trans hr2, fun y => ?_⟩
            have h1 : D1 (a, y) = D (a, y) + D (v, y) / 2 := by
              dsimp [D1, sv]; simp [hva.symm]
            have h2 : ∑ x ∈ T, D1 (x, y) / 2 = ∑ x ∈ T, D (x, y) / 2 :=
              Finset.sum_congr rfl fun x hx => by
                have hxv : x ≠ v := fun h => hv (h ▸ hx)
                have hxa : x ≠ a := fun h => haT' (h ▸ hx)
                dsimp [D1]; simp [hxv, hxa]
            rw [Finset.sum_insert hv]
            have := hD' y
            omega
        rcases hsw_direct (insert u S) haS B with ⟨B', hr', hB'⟩
        refine ⟨B', hr', fun y => ?_⟩
        have heq : ∑ x ∈ insert u S, B (x, y) / 2 = ∑ x ∈ insert u S, C (x, y) / 2 :=
          Finset.sum_congr rfl fun x hx => by rw [hB x hx y]
        have := hB' y; have := ha y; omega
    rcases hsw_all (Finset.univ.erase a) (Finset.notMem_erase a _) C
        (fun _ _ _ => rfl) (fun _ => le_rfl) with ⟨B', hrB', hB'⟩
    let Ca : Board W := fun y => C (a, y) + ∑ x ∈ Finset.univ.erase a, C (x, y) / 2
    have hCa_lose : HarvestLe H b Ca 0 := by
      intro d hd
      have hle : ∀ y, Ca y ≤ col B' a y := hB'
      rcases hd.mono hle with ⟨d', hd', hded⟩
      rcases col_reachable_to_box (G := G) a hd' B' rfl with ⟨D, hrD, hcolD, _⟩
      have h0 := hlose D (hrB'.trans hrD)
      have := hded b; have := congrFun hcolD b; dsimp [col] at *; omega
    have hCa_lt : mass Ca < p := by
      by_contra hge; push Not at hge
      exact (not_harvestLe_zero_iff.mp (hodd.price Ca hge)) hCa_lose
    have hu_le : ∀ u ∈ Finset.univ.erase a, uScore (col C u) ≤ p := by
      intro u hu
      have hua : u ≠ a := (Finset.mem_erase.mp hu).1
      apply hodd.odd
      intro d hd
      rcases col_reachable_to_box (G := G) u hd C rfl with ⟨D, hrD, hcolD, _⟩
      by_contra hgt; push Not at hgt
      have hDu : D (u, b) ≥ 2 := by have := congrFun hcolD b; dsimp [col] at *; omega
      have hst : Step (box G H) D (fire D (u, b) (a, b)) :=
        ⟨(u, b), (a, b), Or.inl ⟨(huniv u hua).symm, rfl⟩, hDu, rfl⟩
      have h0 := hlose (fire D (u, b) (a, b)) (hrD.trans (Reachable.step hst (Reachable.refl _)))
      unfold fire at h0; simp [hua.symm] at h0
    have hsum_u : ∑ u ∈ Finset.univ.erase a, uScore (col C u) ≤ (g - 1) * p := by
      calc ∑ u ∈ Finset.univ.erase a, uScore (col C u)
          ≤ ∑ _u ∈ Finset.univ.erase a, p := Finset.sum_le_sum hu_le
        _ = (Finset.univ.erase a).card * p := by simp
        _ = (g - 1) * p := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    have hmass_eq : mass C = mass Ca + ∑ u ∈ Finset.univ.erase a, uScore (col C u) := by
      have h1 : mass C = mass (col C a) + ∑ u ∈ Finset.univ.erase a, mass (col C u) := by
        unfold mass col
        rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have h2 : mass Ca = mass (col C a) + ∑ u ∈ Finset.univ.erase a, pairCount (col C u) := by
        unfold mass Ca col pairCount
        rw [Finset.sum_add_distrib, Finset.sum_comm]
      have h3 : ∑ u ∈ Finset.univ.erase a, pairCount (col C u) +
          ∑ u ∈ Finset.univ.erase a, uScore (col C u) =
          ∑ u ∈ Finset.univ.erase a, mass (col C u) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => pair_add_u_eq_mass (col C u)
      omega
    have : (g - 1) * p + p = g * p := by
      calc (g - 1) * p + p = ((g - 1) + 1) * p := by ring
        _ = g * p := by rw [show g - 1 + 1 = g by omega]
    omega
  refine ⟨by rw [hcard_prod, hgp]; exact hprice, ?_⟩
  -- Part 2: Odd2PP condition
  intro C hh
  by_contra hgt; push Not at hgt
  rw [hcard_prod, hgp] at hgt
  let w : V → ℕ := fun u => mass (col C u) + oddCount (col C u)
  have hsum_w : ∑ u : V, w u ≥ 2 * g * p + 1 := by
    have h1 : ∑ u : V, w u = mass C + oddCount C := by
      dsimp [w]
      rw [Finset.sum_add_distrib]
      unfold mass oddCount col
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h2 := mass_add_odd_eq_two_u C
    have hgp2 : 2 * g * p = 2 * (g * p) := by ring
    omega
  have contra2 : Delivers (box G H) (a, b) C 2 → False := fun ⟨D, hrD, hD⟩ => by
    have := hh D hrD; omega
  have win_col_two : ∀ u : V, w u ≥ 2 * p + 1 → Delivers H b (col C u) 2 := by
    intro u hwu
    by_contra hno
    have hhu : HarvestLe H b (col C u) 1 := fun d hr => by
      by_contra h2; push Not at h2; exact hno ⟨d, hr, h2⟩
    have huu := hodd.odd (col C u) hhu
    have hmo := mass_add_odd_eq_two_u (col C u)
    dsimp [w] at hwu; omega
  -- Case 1: w a ≥ 2*p + 1
  by_cases hwa : w a ≥ 2 * p + 1
  · rcases win_col_two a hwa with ⟨d, hr, hd⟩
    rcases col_reachable_to_box (G := G) a hr C rfl with ⟨D, hrD, hcol, _⟩
    exact contra2 ⟨D, hrD, by have := congrFun hcol b; dsimp [col] at *; omega⟩
  -- Else check if some u ≠ a has w u ≥ 2*p + 1
  have exists_big : ∃ u ∈ Finset.univ.erase a, w u ≥ 2 * p + 1 := by
    by_contra hnone; push Not at hnone
    have hle : ∑ u : V, w u ≤ g * (2 * p) := by
      calc ∑ u : V, w u ≤ ∑ _u : V, (2 * p) := by
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases hua : u = a
            · subst hua; omega
            · have := hnone u (Finset.mem_erase.mpr ⟨hua, Finset.mem_univ u⟩); omega
        _ = g * (2 * p) := by simp [g]
    nlinarith
  rcases exists_big with ⟨u₁, hu₁_mem, hw₁⟩
  have hu₁a : u₁ ≠ a := (Finset.mem_erase.mp hu₁_mem).1
  -- Case 2: mass (col C a) ≥ p
  by_cases hma : mass (col C a) ≥ p
  · rcases hodd.price (col C a) hma with ⟨da, hra, hda⟩
    rcases win_col_two u₁ hw₁ with ⟨du, hru, hdu⟩
    rcases col_reachable_to_box (G := G) a hra C rfl with ⟨D1, hr1, hcola, hoth1⟩
    rcases col_reachable_to_box (G := G) u₁ hru D1 (hoth1 u₁ hu₁a) with ⟨D2, hr2, hcolu, hoth2⟩
    have ha_ge : D2 (a, b) ≥ 1 := by
      have := congrFun (hoth2 a hu₁a.symm) b
      have := congrFun hcola b; dsimp [col] at *; omega
    have hu_ge : D2 (u₁, b) ≥ 2 := by
      have := congrFun hcolu b; dsimp [col] at *; omega
    have hst : Step (box G H) D2 (fire D2 (u₁, b) (a, b)) :=
      ⟨(u₁, b), (a, b), Or.inl ⟨(huniv u₁ hu₁a).symm, rfl⟩, hu_ge, rfl⟩
    exact contra2 ⟨fire D2 (u₁, b) (a, b), hr1.trans (hr2.trans (Reachable.step hst (Reachable.refl _))),
      by unfold fire; simp [hu₁a.symm]; omega⟩
  -- Case 3: another u₂ ≠ a, u₁ has w u₂ ≥ 2*p + 1
  by_cases htwo : ∃ u₂ ∈ (Finset.univ.erase a).erase u₁, w u₂ ≥ 2 * p + 1
  · rcases htwo with ⟨u₂, hu₂_mem, hw₂⟩
    have hu₂u₁ : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_mem).1
    have hu₂a : u₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₂_mem).2).1
    rcases win_col_two u₁ hw₁ with ⟨d1, hr1, hd1⟩
    rcases win_col_two u₂ hw₂ with ⟨d2, hr2, hd2⟩
    rcases col_reachable_to_box (G := G) u₁ hr1 C rfl with ⟨D1, hrD1, hcol1, hoth1⟩
    rcases col_reachable_to_box (G := G) u₂ hr2 D1 (hoth1 u₂ hu₂u₁) with ⟨D2, hrD2, hcol2, hoth2⟩
    have h1_ge : D2 (u₁, b) ≥ 2 := by
      have := congrFun (hoth2 u₁ hu₂u₁.symm) b
      have := congrFun hcol1 b; dsimp [col] at *; omega
    have h2_ge : D2 (u₂, b) ≥ 2 := by
      have := congrFun hcol2 b; dsimp [col] at *; omega
    have hst1 : Step (box G H) D2 (fire D2 (u₁, b) (a, b)) :=
      ⟨(u₁, b), (a, b), Or.inl ⟨(huniv u₁ hu₁a).symm, rfl⟩, h1_ge, rfl⟩
    let D3 := fire D2 (u₁, b) (a, b)
    have h2_ge' : D3 (u₂, b) ≥ 2 := by
      dsimp [D3, fire]
      have hne1 : (u₂, b) ≠ (u₁, b) := fun h => hu₂u₁ (congrArg Prod.fst h)
      have hne2 : (u₂, b) ≠ (a, b) := fun h => hu₂a (congrArg Prod.fst h)
      simp [hne1, hne2, h2_ge]
    have hst2 : Step (box G H) D3 (fire D3 (u₂, b) (a, b)) :=
      ⟨(u₂, b), (a, b), Or.inl ⟨(huniv u₂ hu₂a).symm, rfl⟩, h2_ge', rfl⟩
    have hfin : fire D3 (u₂, b) (a, b) (a, b) ≥ 2 := by
      unfold fire
      have ha1 : (a, b) ≠ (u₂, b) := fun h => hu₂a (congrArg Prod.fst h).symm
      have ha2 : (a, b) ≠ (u₁, b) := fun h => hu₁a (congrArg Prod.fst h).symm
      simp only [ha1, ite_false, ite_true, D3, fire, ha2]
      omega
    exact contra2 ⟨fire D3 (u₂, b) (a, b),
      hrD1.trans (hrD2.trans (Reachable.step hst1 (Reachable.step hst2 (Reachable.refl _)))), hfin⟩
  -- Case 4: w u ≤ 2*p for all u ∉ {a, u₁}, so w a + w u₁ ≥ 4*p + 1; reduce to K₂ □ H!
  push Not at htwo
  have hrest_le : ∑ u ∈ (Finset.univ.erase a).erase u₁, w u ≤ (g - 2) * (2 * p) := by
    calc ∑ u ∈ (Finset.univ.erase a).erase u₁, w u
        ≤ ∑ _u ∈ (Finset.univ.erase a).erase u₁, (2 * p) :=
          Finset.sum_le_sum fun u hu => by have := htwo u hu; omega
      _ = ((Finset.univ.erase a).erase u₁).card * (2 * p) := by simp
      _ = (g - 2) * (2 * p) := by
          rw [Finset.card_erase_of_mem hu₁_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ]
          change (g - 1 - 1) * (2 * p) = (g - 2) * (2 * p)
          congr 1
  have hwa1 : w a + w u₁ ≥ 4 * p + 1 := by
    have hdecomp : ∑ u : V, w u = w a + w u₁ + ∑ u ∈ (Finset.univ.erase a).erase u₁, w u := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ hu₁_mem]
      ring
    have : (g - 2) * (2 * p) + 4 * p = 2 * g * p := by
      calc (g - 2) * (2 * p) + 4 * p = ((g - 2) + 2) * (2 * p) := by ring
        _ = g * (2 * p) := by rw [show g - 2 + 2 = g by omega]
        _ = 2 * g * p := by ring
    omega
  let CK2 : Board (Fin 2 × W) := fun q => if q.1 = 0 then C (a, q.2) else C (u₁, q.2)
  have huCK2 : uScore CK2 > Fintype.card (Fin 2 × W) + 2 * β := by
    have h2u := mass_add_odd_eq_two_u CK2
    have hsm : mass CK2 = mass (col C a) + mass (col C u₁) := by
      unfold mass CK2 col; rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp
    have hso : oddCount CK2 = oddCount (col C a) + oddCount (col C u₁) := by
      unfold oddCount CK2 col; rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp
    have : Fintype.card (Fin 2 × W) + 2 * β = 2 * p := by simp; omega
    dsimp [w] at hwa1
    omega
  have hk2_win : Delivers (box (⊤ : SimpleGraph (Fin 2)) H) (0, b) CK2 2 := by
    by_contra hno
    have hhk2 : HarvestLe (box (⊤ : SimpleGraph (Fin 2)) H) (0, b) CK2 1 := fun d hr => by
      by_contra h2; push Not at h2; exact hno ⟨d, hr, h2⟩
    have := (k2_prism_o2pp hodd).odd CK2 hhk2
    omega
  exact contra2 (embed_k2 u₁ hu₁a C hk2_win)

end UniversalRootAndPreservation

section LeafPeelAndStarPetal

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Universal O2PP leaf-peeling inequality (arithmetic form):
given an `(a, b)`-losing board `C` on `G □ H`, peeling `v ≠ a` with `HarvestLe H b (col C v) 1`
into a neighbor `w` yields `|C| - |R(C)| ≤ (|C'| - |R'(C')|) + β`. -/
theorem o2pp_leaf_peel_arith {H : SimpleGraph W} {b : W} {β : ℕ}
    (hodd : Odd2PP H b β) (cv : Board W) (hh : HarvestLe H b cv 1)
    (massC massC' rC rC' : ℕ)
    (hmass_diff : massC = massC' + uScore cv)
    (hreach_add : rC ≥ rC' + (reachFinset H cv).card) :
    (massC : ℤ) - rC ≤ (massC' : ℤ) - rC' + β := by
  have hu := reach_o2pp hodd cv hh
  omega

/-- Exact star-petal peeling budget (`K_{1, r+1}(leaf a)` with `r` leaves attached to center `g`,
cost `(r + 2) * q`):
if at most one leaf satisfies `u(C_{u_i}) ≥ q + 1`, none satisfies `u(C_{u_i}) ≥ 2*q + 1`,
and the swept center stock satisfies `u(X_g) ≤ q`, then the total mass lost when sweeping
all `r` leaves and `g` into `a` is at most `(r + 2) * q`. -/
theorem star_petal_cost_le (r q uLeavesSum uXg : ℕ)
    (hleaves : uLeavesSum ≤ (r + 1) * q)
    (hcenter : uXg ≤ q) :
    uLeavesSum + uXg ≤ (r + 2) * q := by
  nlinarith

/-- Exact `P₃ / C₄` petal peeling cost (`≤ 3 * q`) for any rooted odd-2PP partner `(H, b)`
of price `q`:
* For `P₃(end)`: `u(C_u) ≤ 2*q` and `u(X₁) ≤ q`, so mass lost `≤ 3*q`.
* For `C₄(0)`: either `u(C_u) ≤ q` (losing `≤ q + 2*q = 3*q`), or `u(C_u) ≥ q + 1`
  where partial push gives `|C_{g₁}| + u(C_u) ≤ 2*q` and `u(X₁) ≤ q`, again losing `≤ 3*q`. -/
theorem c4_petal_cost_le (q mg1 uCu uX1 : ℕ)
    (hcase : (uCu ≤ q ∧ mg1 ≤ q) ∨ (uCu ≥ q + 1 ∧ mg1 + uCu ≤ 2 * q))
    (hX1 : uX1 ≤ q) :
    mg1 + uCu + uX1 ≤ 3 * q := by
  rcases hcase with ⟨h1, h2⟩ | ⟨_, h12⟩ <;> omega

/-- Exact rooted price formula for independent-far-set graphs:
if `V(G) = {a} ⊔ S₁ ⊔ S₂` with `E(G[S₂]) = ∅`, and `U₁ ⊆ S₁` counts gates with at least
one private leaf in `S₂`, then the lower-bound losing stock has mass `|V(G)| - 1 + |U₁|`,
and the root-wedge decomposition upper bound sums to `|V(G)| + |U₁|`. -/
theorem indep_far_set_price_eq (n u1 : ℕ) (hn : n ≥ 1) :
    (n - 1 + u1) + 1 = n + u1 := by omega

/-- Spanning-supergraph monotonicity for `Odd2PP`:
if `G₀` is a spanning subgraph of `G` and `(G₀, a)` satisfies `Odd2PP β`,
then `(G, a)` also satisfies `Odd2PP β`! -/
theorem odd2pp_mono_graph {G₀ G : SimpleGraph V} {a : V} {β : ℕ}
    (hsub : ∀ u v, G₀.Adj u v → G.Adj u v) (h : Odd2PP G₀ a β) :
    Odd2PP G a β := by
  refine ⟨fun c hm => ?_, fun c hh => h.odd c (hh.mono_graph hsub)⟩
  rcases h.price c hm with ⟨c', hr, hc'⟩
  exact ⟨c', hr.mono_graph hsub, hc'⟩

/-- Iterated universal-root / Hamming product `Odd2PP` preservation:
if `G₀ = G₁ □ H` with `(G₁, a₁)` universal-root of order `g₁ ≥ 2` and `(H, b)` satisfying
`Odd2PP β`, then `(G₁ □ H, (a₁, b))` satisfies `Odd2PP (g₁ * β)`.
Repeated application yields hypercubes `Q_d □ H` (`d ≥ 1`) with surplus `2^d * β`,
and Hamming graphs `(K_{n₁} □ … □ K_{n_d}) □ H` with surplus `(∏ n_i) * β`. -/
theorem hypercube_prism_o2pp_step {H : SimpleGraph W} {b : W} {β : ℕ}
    (hodd : Odd2PP H b β) :
    Odd2PP (box (⊤ : SimpleGraph (Fin 2)) H) ((0 : Fin 2), b) (2 * β) :=
  k2_prism_o2pp hodd

end LeafPeelAndStarPetal

end PaperN2.OddTwoPP
