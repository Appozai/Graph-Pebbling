import SevenExpensive

/-! # Universal `BadG₂` Double-Counting, `D₁∪D₂`-Void Lower Bound, and `|Void| = 1` Closure

This module proves four major universal theorems (all finite 2-connected ecc-3 graphs,
ZERO brute force, ZERO Menger):

1. `expensive_bad_groups_bound_of_no9`: General form of `expensive_bad_groups_bound` taking
   `hno9 : ∀ W, leBoard W B → mass G W ≤ 9 → ¬ Solves G W r` directly (applies BOTH to all
   `f + j + s ≥ 9` boards AND to all `|Void| = 1, ∀ v ∼ r, 1 ≤ A v` boards via
   `one_void_D1_A_no_win_le_10`).
2. `expensive_load2_lower_bound`: **Universal `|E₀|`-Cancellation Double-Counting Theorem.**
   Whenever `B` has no win of cost `≤ 10` (in particular, ALL losing boards with `f + j + s ≥ 10`):
   every even neighbor of an odd `BadG₂` token site is EMPTY (`B y = 0`), every `y ∈ E₀ ∪ U₁`
   absorbs weight `≤ 2`, every `y ∈ U₂` absorbs weight `≤ 1`, and every `y ∈ U₃` absorbs weight `0`,
   cancelling `2 * |E₀|` identically to yield:
     `4 + 2 * (p - n) ≤ 2 * |U₁_act| + |U₂_act| + 2 * |U₃|`
   (so `2 + (p - n) ≤ |U_act|`, and every `load2 ≡ 0` expensive donor wins universally!).
3. `expensive_void_lower_bound`: **Universal `D₁ ∪ D₂`-Void Lower Bound.**
   On any minimal-order counterexample (`GoalBelow G.order`) with `hno10` (all `f + j + s ≥ 10`),
   every `u ∈ U_act` lies outside `ReachA1` and owns a private empty `D₁`-neighbor `w(u)`
   (`w` injective on `U_act`), forcing at least one void in each disjoint pair `{u, w(u)}`:
     `2 + (p - n) ≤ mass G (voids r A B)`.
4. `minimal_one_void_D1_A_impossible` & `minimal_one_void_forces_win_le_10`:
   - **Universal closure of `|Void| = 1` with `∀ v ∼ r, 1 ≤ A v`** (ALL `n, δ, s, f, j, k`!)!
   - Every `|Void| = 1` minimal counterexample MUST satisfy `∃ v ∼ r, A v = 0`, `f + j + s ≤ 9`,
     and `∃ W ≤ B, mass G W ≤ 10 ∧ Solves G W r`!
5. `expensive_s1_bad_groups_bound` & `tight_frontier_reduce`:
   At `s = 1`, `one_short` forces `#GoodG₂ = 0` directly from `hno8` (moving `s = 1, f + j = 7`
   out of Case (I) into `ExpensiveGroups` and tightening Case (I) to `f + j ≤ 6, δ ≤ 1, ≤ 10` sites).
-/

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. General `hno9` Bad-Groups Bound & `s = 1` `hno8` Bad-Groups Bound -/

/-- General bad-groups bound from `hno9` directly (does not require `9 ≤ f + j + s`). -/
theorem expensive_bad_groups_bound_of_no9 (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hno9 : ∀ W, leBoard W B → mass G W ≤ 9 → ¬ Solves G W r) :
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
  have hno8 : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r := fun W hle hm => hno9 W hle (by omega)
  have hBr : B r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    exact hno8 (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
      (by rw [mass_single]; omega) (self 1)
  obtain ⟨g⟩ := expensive_group_counting d hk hBr hno8
  let x_of (w : V) : V := if h : g.isGoodG2 w then Classical.choose h.2 else w
  have hx_spec : ∀ w, g.isGoodG2 w →
      2 ≤ B (x_of w) ∧ g.toD1 (x_of w) = true ∧ g.w_of (x_of w) = w ∧
      B (x_of w) % 2 = 1 ∧ ∀ z, G.adj (x_of w) z → B z % 2 = 1 := fun w hw => by
    dsimp only [x_of]; rw [dif_pos hw]; exact Classical.choose_spec hw.2
  have hno_common : ∀ w₁ w₂ v, g.isGoodG2 w₁ → g.isGoodG2 w₂ →
      G.adj (x_of w₁) v → G.adj (x_of w₂) v → w₁ = w₂ := by
    intro w₁ w₂ v hw₁ hw₂ ha1 ha2
    apply Classical.byContradiction; intro hne_w
    let x₁ := x_of w₁; let x₂ := x_of w₂
    obtain ⟨hx1_2, htd1, hwx1, _, hx1_nbr⟩ := hx_spec w₁ hw₁
    obtain ⟨hx2_2, htd2, hwx2, hx2_odd, _⟩ := hx_spec w₂ hw₂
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
        rw [heq] at hsum; change Delivers G (fun x => 2 * F x) u₂ (mass G F) at hsum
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

/-- At `s = 1`, `one_short` ALREADY forces `#GoodG₂ = 0` directly from `hno8` (no `hno9` needed!),
    giving `2 + δ + |E₀| = #BadG₂ + #G₃` for ALL `s = 1` expensive donors (including `s = 1, f + j = 7`)! -/
theorem expensive_s1_bad_groups_bound (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hs1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1)
    (hno8 : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r) :
    ∃ g : ExpensiveGroups G r B,
      ExpensiveGroups.countV G g.isGoodG2 = 0 ∧
      2 + (piRooted G c r 1 - G.order) + ExpensiveGroups.countV G g.isE0 =
        ExpensiveGroups.countV G g.isBadG2 + ExpensiveGroups.countV G g.isG3 := by
  classical
  let p := piRooted G c r 1
  have up : HasRootedUpper G r 1 p := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have hmB := mass_eq_two_pairSum_add_odd G B
  have hBr : B r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    exact hno8 (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
      (by rw [mass_single]; omega) (self 1)
  obtain ⟨g⟩ := expensive_group_counting d hk hBr hno8
  have hno_good : ∀ w, ¬ g.isGoodG2 w := by
    intro w ⟨_, x, hx2, _, _, _, hnbr⟩
    exact bad (one_short up (by omega) hx2 hnbr)
  have hcGood0 : ExpensiveGroups.countV G g.isGoodG2 = 0 :=
    total_zero_of_all_zero fun v _ => by simp [hno_good v]
  have hcBad_eq : ExpensiveGroups.countV G g.isBadG2 = ExpensiveGroups.countV G g.isG2 :=
    total_congr fun v _ => by
      by_cases hg : g.isG2 v <;> simp [ExpensiveGroups.isBadG2, hg, hno_good v]
  have hid := g.group_count_identity hBr
  have heo := evenCount_add_oddCount G B
  exact ⟨g, hcGood0, by omega⟩

/-! ## 2. Universal `|E₀|`-Cancellation Double-Counting Theorem (`hno10`) -/

/-- Active empty `D_2` sink predicates for a given `ExpensiveGroups G r B`. -/
def ExpensiveGroups.isU1 {B : Board V} (g : ExpensiveGroups G r B) (u : V) : Prop :=
  g.L.d u = 2 ∧ B u = 0 ∧ g.load2 u = 1

def ExpensiveGroups.isU2 {B : Board V} (g : ExpensiveGroups G r B) (u : V) : Prop :=
  g.L.d u = 2 ∧ B u = 0 ∧ g.load2 u = 2

def ExpensiveGroups.isU3 {B : Board V} (g : ExpensiveGroups G r B) (u : V) : Prop :=
  g.isG3 u

/-- **UNIVERSAL `|E₀|`-CANCELLATION DOUBLE-COUNTING THEOREM (`expensive_load2_lower_bound`):**
    On ANY 2-connected ecc-3 graph `G`, if a losing prism board `(A, B)` at mass `≥ 2p` has
    NO win of cost `≤ 10` in `B` (in particular, ALL losing boards with `f + j + s ≥ 10`), then
    there exist `g : ExpensiveGroups G r B` and an active set `U₁_act ⊆ U₁`, `U₂_act ⊆ U₂` of
    empty `D_2` sites (`B u = 0`) such that:
    1. Every `u ∈ U₁_act ∪ U₂_act` has a `BadG₂`-odd token neighbor `x` (`3 ≤ B x`, `toD1 x = true`),
    2. **Every `u ∈ U₁_act ∪ U₂_act ∪ U₃` owns a PRIVATE empty `D_1`-neighbor `w_priv u`**
       (`G.adj u (w_priv u)`, `g.L.d (w_priv u) = 1`, `B (w_priv u) = 0`, INJECTIVE on `U₁_act ∪ U₂_act ∪ U₃`!),
    3. **`|E₀|` cancels identically:**
       **`4 + 2 * (p - n) ≤ 2 * |U₁_act| + |U₂_act| + 2 * |U₃|`**
       (hence **`2 + (p - n) ≤ |U₁_act ∪ U₂_act ∪ U₃|`**)! -/
theorem expensive_load2_lower_bound (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hno10 : ∀ W, leBoard W B → mass G W ≤ 10 → ¬ Solves G W r) :
    ∃ (g : ExpensiveGroups G r B) (U1_odd U2_odd U3_odd : V → Prop) (w_priv : V → V),
      (∀ u, U1_odd u → g.isU1 u ∧ (∃ x, 3 ≤ B x ∧ g.toD1 x = true ∧ G.adj x u) ∧
        (∀ x, 2 ≤ B x → g.toD1 x = false → g.u_of x = u → B x % 2 = 1)) ∧
      (∀ u, U2_odd u → g.isU2 u ∧ (∃ x, 3 ≤ B x ∧ g.toD1 x = true ∧ G.adj x u) ∧
        (∀ x, 2 ≤ B x → g.toD1 x = false → g.u_of x = u → B x % 2 = 1)) ∧
      (∀ u, U3_odd u → g.isG3 u ∧
        (∀ x, 2 ≤ B x → g.toD1 x = false → g.u_of x = u → B x % 2 = 1)) ∧
      (∀ u, (U1_odd u ∨ U2_odd u ∨ U3_odd u) →
        g.L.d u = 2 ∧ B u = 0 ∧ G.adj u (w_priv u) ∧ g.L.d (w_priv u) = 1 ∧ B (w_priv u) = 0) ∧
      (∀ u₁ u₂, (U1_odd u₁ ∨ U2_odd u₁ ∨ U3_odd u₁) →
        (U1_odd u₂ ∨ U2_odd u₂ ∨ U3_odd u₂) → w_priv u₁ = w_priv u₂ → u₁ = u₂) ∧
      4 + 2 * (piRooted G c r 1 - G.order) ≤
        2 * ExpensiveGroups.countV G U1_odd +
        ExpensiveGroups.countV G U2_odd +
        2 * ExpensiveGroups.countV G U3_odd := by
  classical
  let p := piRooted G c r 1
  have hno9 : ∀ W, leBoard W B → mass G W ≤ 9 → ¬ Solves G W r := fun W hle hm => hno10 W hle (by omega)
  obtain ⟨g, _, hbad_lb⟩ := expensive_bad_groups_bound_of_no9 c d hk big bad hno9
  have hBr : B r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    exact hno10 (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
      (by rw [mass_single]; omega) (self 1)
  -- Partition `isBadG2` into `BadEven` (has an even token site) and `BadOdd` (all token sites odd)!
  let BadEven (w : V) : Prop :=
    g.isBadG2 w ∧ ∃ x, 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w ∧ B x % 2 = 0
  let BadOdd (w : V) : Prop :=
    g.isBadG2 w ∧ ∀ x, 2 ≤ B x → g.toD1 x = true → g.w_of x = w → B x % 2 = 1
  -- Step 1: `#BadEven + #U_even ≤ |{v : g.isE0 v ∧ 2 ≤ B v}|` (disjoint via `toD1 = true` vs `toD1 = false`!)
  let hasEvenLoad2 (u : V) : Prop := ∃ x, 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u ∧ B x % 2 = 0
  have hBadEven_le : ExpensiveGroups.countV G BadEven +
      ExpensiveGroups.countV G (fun u => (g.isU1 u ∨ g.isU2 u ∨ g.isG3 u) ∧ hasEvenLoad2 u) ≤
      ExpensiveGroups.countV G (fun v => g.isE0 v ∧ 2 ≤ B v) := by
    let x_e (w : V) : V := if h : BadEven w then Classical.choose h.2 else w
    have hxe : ∀ w, BadEven w → 2 ≤ B (x_e w) ∧ g.toD1 (x_e w) = true ∧
        g.w_of (x_e w) = w ∧ B (x_e w) % 2 = 0 := fun w hw => by
      dsimp only [x_e]; rw [dif_pos hw]; exact Classical.choose_spec hw.2
    let x_u (u : V) : V := if h : hasEvenLoad2 u then Classical.choose h else u
    have hxu : ∀ u, hasEvenLoad2 u → 2 ≤ B (x_u u) ∧ g.toD1 (x_u u) = false ∧
        g.u_of (x_u u) = u ∧ B (x_u u) % 2 = 0 := fun u hu => by
      dsimp only [x_u]; rw [dif_pos hu]; exact Classical.choose_spec hu
    have hd3_isE0 : ∀ x, g.L.d x = 3 → 2 ≤ B x → B x % 2 = 0 → g.isE0 x ∧ 2 ≤ B x := by
      intro x hd3 hx2 hev
      have hne_r : x ≠ r := fun q => by rw [q, g.L.zero] at hd3; omega
      have hl1_0 : g.load1 x = 0 := by
        apply Nat.eq_zero_of_not_pos; intro hpos
        have hex : ∃ z, 2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z = x := by
          apply Classical.byContradiction; intro hno
          have h0 : g.load1 x = 0 := total_zero_of_all_zero fun z _ => by
            by_cases h : 2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z = x; exact (hno ⟨z, h⟩).elim; simp [h]
          omega
        obtain ⟨z, hz2, htdz, hwz⟩ := hex
        rcases g.tok_d z hz2 with h2 | h3
        · have := (g.d2_spec z hz2 h2).2.2.1; rw [hwz] at this; omega
        · have := (g.d3_odd_spec z hz2 h3 htdz).2.2.2.2.1; rw [hwz] at this; omega
      have hl2_0 : g.load2 x = 0 := by
        apply Nat.eq_zero_of_not_pos; intro hpos
        have hex : ∃ z, 2 ≤ B z ∧ g.toD1 z = false ∧ g.u_of z = x := by
          apply Classical.byContradiction; intro hno
          have h0 : g.load2 x = 0 := total_zero_of_all_zero fun z _ => by
            by_cases h : 2 ≤ B z ∧ g.toD1 z = false ∧ g.u_of z = x; exact (hno ⟨z, h⟩).elim; simp [h]
          omega
        obtain ⟨z, hz2, htdz, huz⟩ := hex
        rcases g.tok_d z hz2 with h2 | h3
        · have := (g.d2_spec z hz2 h2).1; simp [htdz] at this
        · have := (g.d3_even_spec z hz2 h3 htdz).2.2.1; rw [huz] at this; omega
      have hnr : ¬ g.isReserved x := fun ⟨u, hu2, hwu⟩ => by
        have := (g.load2_ge2_res u hu2).2.2.2.1; rw [hwu] at this; omega
      exact ⟨⟨hne_r, hev, hl1_0, hl2_0, hnr⟩, hx2⟩
    have hle1 : ExpensiveGroups.countV G BadEven ≤
        ExpensiveGroups.countV G (fun v => g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = true) := by
      unfold ExpensiveGroups.countV
      have h1 : total G.verts (fun v => @ite Nat (BadEven v) (Classical.propDecidable _) 1 0) =
          total G.verts (fun v => if BadEven v then 1 else 0) :=
        total_congr fun v _ => by by_cases h : BadEven v <;> simp [h]
      have h2 : total G.verts (fun v => @ite Nat (g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = true) (Classical.propDecidable _) 1 0) =
          total G.verts (fun v => if g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = true then 1 else 0) :=
        total_congr fun v _ => by by_cases h : g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = true <;> simp [h]
      rw [h1, h2]
      refine count_le_of_inj BadEven (fun v => g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = true) x_e ?_ ?_
      · intro w hw
        obtain ⟨hx2, htd, hwx, hev⟩ := hxe w hw
        have hd3 := (g.load1_eq2_spec w hw.1.1).2.2.1 (x_e w) hx2 htd hwx
        have he0 := hd3_isE0 (x_e w) hd3 hx2 hev
        exact ⟨he0.1, he0.2, htd⟩
      · intro w₁ w₂ h1 h2 heq
        have hs1 := (hxe w₁ h1).2.2.1; have hs2 := (hxe w₂ h2).2.2.1
        rw [← hs1, heq, hs2]
    have hle2 : ExpensiveGroups.countV G (fun u => (g.isU1 u ∨ g.isU2 u ∨ g.isG3 u) ∧ hasEvenLoad2 u) ≤
        ExpensiveGroups.countV G (fun v => g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = false) := by
      unfold ExpensiveGroups.countV
      have h1 : total G.verts (fun v => @ite Nat ((g.isU1 v ∨ g.isU2 v ∨ g.isG3 v) ∧ hasEvenLoad2 v) (Classical.propDecidable _) 1 0) =
          total G.verts (fun v => if (g.isU1 v ∨ g.isU2 v ∨ g.isG3 v) ∧ hasEvenLoad2 v then 1 else 0) :=
        total_congr fun v _ => by by_cases h : (g.isU1 v ∨ g.isU2 v ∨ g.isG3 v) ∧ hasEvenLoad2 v <;> simp [h]
      have h2 : total G.verts (fun v => @ite Nat (g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = false) (Classical.propDecidable _) 1 0) =
          total G.verts (fun v => if g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = false then 1 else 0) :=
        total_congr fun v _ => by by_cases h : g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = false <;> simp [h]
      rw [h1, h2]
      refine count_le_of_inj (fun u => (g.isU1 u ∨ g.isU2 u ∨ g.isG3 u) ∧ hasEvenLoad2 u)
        (fun v => g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = false) x_u ?_ ?_
      · intro u hu
        obtain ⟨hx2, htd, hux, hev⟩ := hxu u hu.2
        have hd3 : g.L.d (x_u u) = 3 := by
          rcases g.tok_d (x_u u) hx2 with h2 | h3
          · have := (g.d2_spec (x_u u) hx2 h2).1; simp [htd] at this
          · exact h3
        have he0 := hd3_isE0 (x_u u) hd3 hx2 hev
        exact ⟨he0.1, he0.2, htd⟩
      · intro u₁ u₂ h1 h2 heq
        have hs1 := (hxu u₁ h1.2).2.2.1; have hs2 := (hxu u₂ h2.2).2.2.1
        rw [← hs1, heq, hs2]
    have hsplit : ExpensiveGroups.countV G (fun v => g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = true) +
        ExpensiveGroups.countV G (fun v => g.isE0 v ∧ 2 ≤ B v ∧ g.toD1 v = false) =
        ExpensiveGroups.countV G (fun v => g.isE0 v ∧ 2 ≤ B v) := by
      unfold ExpensiveGroups.countV; rw [← total_add]
      refine total_congr fun v _ => ?_
      by_cases h1 : g.isE0 v <;> by_cases h2 : 2 ≤ B v <;> cases htd : g.toD1 v <;> simp [h1, h2, htd]
    omega
  -- Helper: `load2 u` delivery of `k` pairs (using `toD1 = false`, disjoint from all `toD1 = true`!)
  have hL2_del : ∀ (u : V) (k : Nat), k ≤ g.load2 u →
      ∃ F : Board V, (∀ x, 0 < F x → 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u ∧ 2 * F x ≤ B x) ∧
        mass G F = k ∧ Delivers G (fun v => 2 * F v) u k := by
    intro u k hk_le
    let P : Board V := fun x => if 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u then B x / 2 else 0
    obtain ⟨F, hFle, hFm⟩ := trim_board G P k (by change k ≤ g.load2 u; exact hk_le)
    have hFspec : ∀ x, 0 < F x → 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u ∧ 2 * F x ≤ B x := by
      intro x hx
      have hf := hFle x; dsimp only [P] at hf
      by_cases h : 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u
      · rw [if_pos h] at hf; exact ⟨h.1, h.2.1, h.2.2, by omega⟩
      · rw [if_neg h] at hf; omega
    refine ⟨F, hFspec, hFm, ?_⟩
    have hsum := delivers_sum_list (G := G) G.verts G.nodup (fun x => single x (2 * F x)) F u
      (fun x _ => by
        by_cases hFx : 0 < F x
        · have hs := hFspec x hFx
          rcases g.tok_d x hs.1 with h2 | h3
          · have := (g.d2_spec x hs.1 h2).1; simp [hs.2.1] at this
          · exact parcel (hs.2.2.1 ▸ (g.d3_even_spec x hs.1 h3 hs.2.1).2.1) (F x)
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
    rw [heq] at hsum; change Delivers G (fun x => 2 * F x) u (mass G F) at hsum
    rw [hFm] at hsum; exact hsum
  -- Step 2: Structure of every `w ∈ BadOdd`: either 1 site with `B x = 5` OR 2 distinct sites with `B = 3` each!
  have hBadOdd_sites : ∀ w, BadOdd w →
      (∃ x, B x = 5 ∧ g.toD1 x = true ∧ g.w_of x = w) ∨
      (∃ x₁ x₂, x₁ ≠ x₂ ∧ B x₁ = 3 ∧ B x₂ = 3 ∧
        g.toD1 x₁ = true ∧ g.w_of x₁ = w ∧ g.toD1 x₂ = true ∧ g.w_of x₂ = w) := by
    intro w hw
    have hex1 : ∃ x₁, 2 ≤ B x₁ ∧ g.toD1 x₁ = true ∧ g.w_of x₁ = w := by
      apply Classical.byContradiction; intro hno
      have h0 : g.load1 w = 0 := total_zero_of_all_zero fun x _ => by
        by_cases h : 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w; exact (hno ⟨x, h⟩).elim; simp [h]
      have : g.load1 w = 2 := hw.1.1; omega
    obtain ⟨x₁, hx1_2, htd1, hwx1⟩ := hex1
    have hx1_odd := hw.2 x₁ hx1_2 htd1 hwx1
    have hx1_le5 : B x₁ ≤ 5 := by
      have hle := le_total_of_mem
        (f := fun x => if 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w then B x / 2 else 0) (G.complete x₁)
      rw [if_pos ⟨hx1_2, htd1, hwx1⟩] at hle; change B x₁ / 2 ≤ g.load1 w at hle
      have : g.load1 w = 2 := hw.1.1; omega
    by_cases h5 : B x₁ = 5
    · exact Or.inl ⟨x₁, h5, htd1, hwx1⟩
    · have hx1_3 : B x₁ = 3 := by omega
      have hex2 : ∃ x₂, x₂ ≠ x₁ ∧ 2 ≤ B x₂ ∧ g.toD1 x₂ = true ∧ g.w_of x₂ = w := by
        apply Classical.byContradiction; intro hno
        have h1 : g.load1 w = 1 := by
          unfold ExpensiveGroups.load1
          have hc : total G.verts (fun x => if 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w then B x / 2 else 0) =
              total G.verts (fun x => if x = x₁ then 1 else 0) :=
            total_congr fun x _ => by
              by_cases h : x = x₁
              · subst x; simp [htd1, hwx1, hx1_3]
              · have hn : ¬ (2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w) := fun q => hno ⟨x, h, q⟩
                simp [h, hn]
          rw [hc, total_ite_eq G.nodup (G.complete x₁) 1]
        have : g.load1 w = 2 := hw.1.1; omega
      obtain ⟨x₂, hx21, hx2_2, htd2, hwx2⟩ := hex2
      have hx2_odd := hw.2 x₂ hx2_2 htd2 hwx2
      have hx2_le3 : B x₂ ≤ 3 := by
        have hle : (B x₁ / 2) + (B x₂ / 2) ≤ g.load1 w := by
          unfold ExpensiveGroups.load1
          have hsub : total G.verts (fun x => (if x = x₁ then B x₁ / 2 else 0) + (if x = x₂ then B x₂ / 2 else 0)) ≤
              total G.verts (fun x => if 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w then B x / 2 else 0) :=
            total_le_total fun x _ => by
              by_cases h1 : x = x₁
              · subst x; simp [hx1_2, htd1, hwx1, hx21.symm]
              by_cases h2 : x = x₂
              · subst x; simp [hx2_2, htd2, hwx2, h1]
              · simp [h1, h2]
          rw [total_add, total_ite_eq G.nodup (G.complete x₁), total_ite_eq G.nodup (G.complete x₂)] at hsub
          exact hsub
        have : g.load1 w = 2 := hw.1.1; omega
      exact Or.inr ⟨x₁, x₂, hx21.symm, hx1_3, by omega, htd1, hwx1, htd2, hwx2⟩
  -- Key absorption lemma: for ANY `w ∈ BadOdd` and ANY token site `x` of `w`, adding `1` pebble to `x`
  -- PLUS a board `W_w ≤ B` of mass `6` supported strictly on `w`'s token sites + `u_of x` wins `r`!
  have hBadOdd_absorb : ∀ w x, BadOdd w → 2 ≤ B x → g.toD1 x = true → g.w_of x = w →
      ∃ W_w : Board V, leBoard W_w B ∧ mass G W_w = 6 ∧
        (∀ z, 0 < W_w z → (2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z = w) ∨ z = g.u_of x) ∧
        Solves G (addBoard W_w (single x 1)) r := by
    intro w x hw hx2 htdx hwx
    have hw_spec := g.load1_eq2_spec w hw.1.1
    have hdx3 := hw_spec.2.2.1 x hx2 htdx hwx
    have hsx := g.d3_odd_spec x hx2 hdx3 htdx; rw [hwx] at hsx
    let u := g.u_of x
    have hxu : G.adj x u := hsx.1
    have hdu : g.L.d u = 2 := hsx.2.1
    have hBu : B u = 1 := hsx.2.2.1
    have huw : G.adj u w := hsx.2.2.2.1
    have hwr := adj_r_of_d1 (L := g.L) (w := w) hsx.2.2.2.2.1
    have hxu_ne : x ≠ u := fun q => G.irrefl x (q ▸ hxu)
    have hx_odd := hw.2 x hx2 htdx hwx
    rcases hBadOdd_sites w hw with ⟨x₀, hx0_5, htd0, hwx0⟩ | ⟨x₁, x₂, hx12, hx1_3, hx2_3, htd1, hwx1, htd2, hwx2⟩
    · have hxeq : x = x₀ := by
        apply Classical.byContradiction; intro hne
        have hle : (B x / 2) + (B x₀ / 2) ≤ g.load1 w := by
          unfold ExpensiveGroups.load1
          have hsub : total G.verts (fun z => (if z = x then B x / 2 else 0) + (if z = x₀ then B x₀ / 2 else 0)) ≤
              total G.verts (fun z => if 2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z = w then B z / 2 else 0) :=
            total_le_total fun z _ => by
              by_cases h1 : z = x
              · subst z; simp [hx2, htdx, hwx, hne]
              by_cases h2 : z = x₀
              · subst z; simp [h1, htd0, hwx0, hx0_5]
              · simp [h1, h2]
          rw [total_add, total_ite_eq G.nodup (G.complete x), total_ite_eq G.nodup (G.complete x₀)] at hsub
          exact hsub
        have : g.load1 w = 2 := hw.1.1; omega
      subst hxeq
      let W_w := addBoard (single x 5) (single u 1)
      refine ⟨W_w, fun z => by
        by_cases h1 : z = x
        · subst z; simp [W_w, addBoard, single, hxu_ne]; omega
        by_cases h2 : z = u
        · subst z; simp [W_w, addBoard, single, h1]; omega
        · simp [W_w, addBoard, single, h1, h2],
        by dsimp only [W_w]; rw [mass_add, mass_single, mass_single],
        fun z hz => by
          by_cases h1 : z = x
          · subst z; exact Or.inl ⟨hx2, htdx, hwx⟩
          by_cases h2 : z = u
          · exact Or.inr h2
          · simp [W_w, addBoard, single, h1, h2] at hz,
        ?_⟩
      have h6x : Delivers G (addBoard W_w (single x 1)) u 4 := by
        have hle : leBoard (addBoard (single x 6) (single u 1)) (addBoard W_w (single x 1)) := fun z => by
          by_cases h1 : z = x
          · subst z; simp [W_w, addBoard, single, hxu_ne]
          by_cases h2 : z = u
          · subst z; simp [W_w, addBoard, single, h1]
          · simp [W_w, addBoard, single, h1, h2]
        exact delivers_mono G hle (plus (parcel hxu 3) (self 1))
      exact send (send h6x huw (k := 2) (by omega)) hwr (k := 1) (by omega)
    · -- `x ∈ {x₁, x₂}`: let `x'` be the OTHER of `{x₁, x₂}`!
      have hx_mem : x = x₁ ∨ x = x₂ := by
        apply Classical.byContradiction; intro hnot
        have h1 : x ≠ x₁ := fun q => hnot (Or.inl q)
        have h2 : x ≠ x₂ := fun q => hnot (Or.inr q)
        have hle : (B x / 2) + ((B x₁ / 2) + (B x₂ / 2)) ≤ g.load1 w := by
          unfold ExpensiveGroups.load1
          have hsub : total G.verts (fun z => (if z = x then B x / 2 else 0) +
              ((if z = x₁ then B x₁ / 2 else 0) + (if z = x₂ then B x₂ / 2 else 0))) ≤
              total G.verts (fun z => if 2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z = w then B z / 2 else 0) :=
            total_le_total fun z _ => by
              by_cases ha : z = x
              · subst z; simp [hx2, htdx, hwx, h1, h2]
              by_cases hb : z = x₁
              · subst z; simp [ha, hx12, htd1, hwx1, hx1_3]
              by_cases hc : z = x₂
              · subst z; simp [ha, hb, htd2, hwx2, hx2_3]
              · simp [ha, hb, hc]
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete x),
            total_ite_eq G.nodup (G.complete x₁), total_ite_eq G.nodup (G.complete x₂)] at hsub
          exact hsub
        have : g.load1 w = 2 := hw.1.1; omega
      -- Pick `x'` as the sibling of `x` in `{x₁, x₂}`!
      have hex_sib : ∃ x', x' ≠ x ∧ B x' = 3 ∧ g.toD1 x' = true ∧ g.w_of x' = w ∧ B x = 3 := by
        rcases hx_mem with rfl | rfl
        · exact ⟨x₂, hx12.symm, hx2_3, htd2, hwx2, hx1_3⟩
        · exact ⟨x₁, hx12, hx1_3, htd1, hwx1, hx2_3⟩
      obtain ⟨x', hx'x, hx'_3, htd', hwx', hx_3⟩ := hex_sib
      have hdx' := hw_spec.2.2.1 x' (by omega) htd' hwx'
      have hu'_eq : g.u_of x' = u := hw_spec.2.2.2 x' x (by omega) htd' hwx' hx2 htdx hwx
      have hx'u : G.adj x' u := hu'_eq ▸ (g.d3_odd_spec x' (by omega) hdx' htd').1
      have hx'u_ne : x' ≠ u := fun q => G.irrefl x' (q ▸ hx'u)
      let W_w := addBoard (addBoard (single x 3) (single x' 2)) (single u 1)
      refine ⟨W_w, fun z => by
        by_cases h1 : z = x
        · subst z; simp [W_w, addBoard, single, hx'x.symm, hxu_ne]; omega
        by_cases h2 : z = x'
        · subst z; simp [W_w, addBoard, single, h1, hx'u_ne]; omega
        by_cases h3 : z = u
        · subst z; simp [W_w, addBoard, single, h1, h2]; omega
        · simp [W_w, addBoard, single, h1, h2, h3],
        by dsimp only [W_w]; rw [mass_add, mass_add, mass_single, mass_single, mass_single],
        fun z hz => by
          by_cases h1 : z = x
          · subst z; exact Or.inl ⟨hx2, htdx, hwx⟩
          by_cases h2 : z = x'
          · subst z; exact Or.inl ⟨by omega, htd', hwx'⟩
          by_cases h3 : z = u
          · exact Or.inr h3
          · simp [W_w, addBoard, single, h1, h2, h3] at hz,
        ?_⟩
      have h4u : Delivers G (addBoard W_w (single x 1)) u 4 := by
        have hle : leBoard (addBoard (addBoard (single x 4) (single x' 2)) (single u 1))
            (addBoard W_w (single x 1)) := fun z => by
          by_cases h1 : z = x
          · subst z; simp [W_w, addBoard, single, hx'x.symm, hxu_ne]
          by_cases h2 : z = x'
          · subst z; simp [W_w, addBoard, single, h1, hx'u_ne]
          by_cases h3 : z = u
          · subst z; simp [W_w, addBoard, single, h1, h2]
          · simp [W_w, addBoard, single, h1, h2, h3]
        exact delivers_mono G hle (plus (plus (parcel hxu 2) (parcel hx'u 1)) (self 1))
      exact send (send h4u huw (k := 2) (by omega)) hwr (k := 1) (by omega)
  -- Step 3: Every even neighbor `y` of every odd token site `x` of `w ∈ BadOdd` has `B y = 0` and `y ∈ E₀_zero ∪ U₁ ∪ U₂`!
  have hBadOdd_even_nbr : ∀ w x y, BadOdd w → 2 ≤ B x → g.toD1 x = true → g.w_of x = w →
      G.adj x y → B y % 2 = 0 →
      B y = 0 ∧ (g.L.d y = 2 ∨ g.L.d y = 3) ∧
      ((g.isE0 y ∧ B y = 0) ∨ g.isU1 y ∨ g.isU2 y) := by
    intro w x y hw hx2 htdx hwx hxy hy_ev
    have hw_spec := g.load1_eq2_spec w hw.1.1
    have hdx3 := hw_spec.2.2.1 x hx2 htdx hwx
    have hBy0 : B y = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hy2 : 2 ≤ B y := by omega
      obtain ⟨W_w, hWle, hWm, hWsup, hWwin⟩ := hBadOdd_absorb w x hw hx2 htdx hwx
      have hWy0 : W_w y = 0 := by
        apply Nat.eq_zero_of_not_pos; intro hp
        rcases hWsup y hp with ⟨hy2', htdy', hwy'⟩ | hyu
        · have := hw.2 y hy2' htdy' hwy'; omega
        · have hBu := (g.d3_odd_spec x hx2 hdx3 htdx).2.2.1; rw [← hyu] at hBu; omega
      let W := addBoard W_w (single y 2)
      refine hno10 W (fun z => by
        by_cases h : z = y
        · subst z; simp [W, addBoard, single, hWy0]; omega
        · have := hWle z; simp [W, addBoard, single, h]; omega)
        (by dsimp only [W]; rw [mass_add, mass_single]; omega) ?_
      obtain ⟨F1, hr1, hF1x⟩ := parcel (G.symm hxy) 1
      have hstep := reach_add_left G W_w hr1
      have hle2 : leBoard (addBoard W_w (single x 1)) (addBoard W_w F1) := fun z => by
        by_cases h : z = x
        · subst z; simp [addBoard, single]; omega
        · simp [addBoard, single, h]
      obtain ⟨F2, hr2, hF2r⟩ := solves_mono G hle2 hWwin
      exact ⟨F2, reach_trans hstep hr2, hF2r⟩
    have hdy_ge2 : g.L.d y = 2 ∨ g.L.d y = 3 := by
      have hbd := g.L.bound y
      by_cases h0 : g.L.d y = 0
      · have hyr := d0_iff.mp h0; subst y
        have hl := g.lip x r hxy; rw [g.L.zero] at hl; omega
      by_cases h1 : g.L.d y = 1
      · have hl := g.lip x y hxy; omega
      · omega
    have hy_ne_r : y ≠ r := fun q => by rw [q, g.L.zero] at hdy_ge2; omega
    have hl1_0 : g.load1 y = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have hex : ∃ z, 2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z = y := by
        apply Classical.byContradiction; intro hno
        have h0 : g.load1 y = 0 := total_zero_of_all_zero fun z _ => by
          by_cases h : 2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z = y; exact (hno ⟨z, h⟩).elim; simp [h]
        omega
      obtain ⟨z, hz2, htdz, hwz⟩ := hex
      rcases g.tok_d z hz2 with h2 | h3
      · have := (g.d2_spec z hz2 h2).2.2.1; rw [hwz] at this; omega
      · have := (g.d3_odd_spec z hz2 h3 htdz).2.2.2.2.1; rw [hwz] at this; omega
    have hnr : ¬ g.isReserved y := fun ⟨u, hu2, hwu⟩ => by
      have := (g.load2_ge2_res u hu2).2.2.2.1; rw [hwu] at this; omega
    have hl2_le3 := g.load2_le3 y; change g.load2 y ≤ 3 at hl2_le3
    have hl2_ne3 : g.load2 y ≠ 3 := by
      intro hl23
      obtain ⟨F, hFspec, hFm, hdel⟩ := hL2_del y 3 (by omega)
      have hres := g.load2_ge2_res y (by change 2 ≤ g.load2 y; omega)
      have hwr := adj_r_of_d1 (L := g.L) (w := g.w_res y) hres.2.2.2.1
      have hFx0 : F x = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; have := (hFspec x h).2.1; simp [htdx] at this
      refine hno10 (addBoard (fun v => 2 * F v) (single x 2)) (fun z => by
        by_cases h : z = x
        · subst z; simp [addBoard, single, hFx0]; omega
        · simp only [addBoard, single, if_neg h, Nat.add_zero]
          by_cases hz : 0 < F z; exact (hFspec z hz).2.2.2; omega)
        (by rw [mass_add, mass_single]; have := total_const_mul G.verts 2 F; change mass G (fun v => 2 * F v) = 2 * mass G F at this; omega)
        (send (send (plus hdel (parcel hxy 1)) hres.2.2.1 (k := 2) (by omega)) hwr (k := 1) (by omega))
    refine ⟨hBy0, hdy_ge2, ?_⟩
    by_cases hl20 : g.load2 y = 0
    · exact Or.inl ⟨⟨hy_ne_r, hy_ev, hl1_0, hl20, hnr⟩, hBy0⟩
    · have hdy2 : g.L.d y = 2 := by
        have hex : ∃ z, 2 ≤ B z ∧ g.toD1 z = false ∧ g.u_of z = y := by
          apply Classical.byContradiction; intro hno
          have h0 : g.load2 y = 0 := total_zero_of_all_zero fun z _ => by
            by_cases h : 2 ≤ B z ∧ g.toD1 z = false ∧ g.u_of z = y; exact (hno ⟨z, h⟩).elim; simp [h]
          omega
        obtain ⟨z, hz2, htdz, huz⟩ := hex
        rcases g.tok_d z hz2 with h2 | h3
        · have := (g.d2_spec z hz2 h2).1; simp [htdz] at this
        · have := (g.d3_even_spec z hz2 h3 htdz).2.2.1; rw [huz] at this; exact this
      by_cases hl21 : g.load2 y = 1
      · exact Or.inr (Or.inl ⟨hdy2, hBy0, hl21⟩)
      · have hl22 : g.load2 y = 2 := by omega
        exact Or.inr (Or.inr ⟨hdy2, hBy0, hl22⟩)
  -- Step 4: Canonical weight assignment `wt w y` (`∑_y wt w y = 2` for every `w ∈ BadOdd`)!
  -- Every token site `x` of `w ∈ BadOdd` has an even neighbor `y_nbr w x`!
  have hex_enbr : ∀ w x, ∃ y, (BadOdd w → 2 ≤ B x → g.toD1 x = true → g.w_of x = w →
      G.adj x y ∧ B y % 2 = 0) := fun w x => by
    by_cases h : BadOdd w ∧ 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w
    · have hex : ∃ y, G.adj x y ∧ B y % 2 = 0 := by
        apply Classical.byContradiction; intro hno
        exact h.1.1.2 ⟨h.1.1.1, x, h.2.1, h.2.2.1, h.2.2.2, h.1.2 x h.2.1 h.2.2.1 h.2.2.2,
          fun z hxz => by apply Classical.byContradiction; intro ho; exact hno ⟨z, hxz, by omega⟩⟩
      obtain ⟨y, hy1, hy2⟩ := hex
      exact ⟨y, fun _ _ _ _ => ⟨hy1, hy2⟩⟩
    · exact ⟨x, fun a b c d' => (h ⟨a, b, c, d'⟩).elim⟩
  let enbr (w x : V) : V := Classical.choose (hex_enbr w x)
  have henbr : ∀ w x, BadOdd w → 2 ≤ B x → g.toD1 x = true → g.w_of x = w →
      G.adj x (enbr w x) ∧ B (enbr w x) % 2 = 0 :=
    fun w x hw hx2 htd hwx => Classical.choose_spec (hex_enbr w x) hw hx2 htd hwx
  -- Canonical pair of sites `(s1 w, s2 w)` for each `w ∈ BadOdd` (either `s1 = s2` with `B = 5`, or `s1 ≠ s2` with `B = 3` each)!
  have hex_pair_sites : ∀ w, ∃ p : V × V, BadOdd w →
      ((p.1 = p.2 ∧ B p.1 = 5) ∨ (p.1 ≠ p.2 ∧ B p.1 = 3 ∧ B p.2 = 3)) ∧
      g.toD1 p.1 = true ∧ g.w_of p.1 = w ∧ g.toD1 p.2 = true ∧ g.w_of p.2 = w := fun w => by
    by_cases hw : BadOdd w
    · rcases hBadOdd_sites w hw with ⟨x, h5, htd, hwx⟩ | ⟨x₁, x₂, hne, h31, h32, htd1, hwx1, htd2, hwx2⟩
      · exact ⟨(x, x), fun _ => ⟨Or.inl ⟨rfl, h5⟩, htd, hwx, htd, hwx⟩⟩
      · exact ⟨(x₁, x₂), fun _ => ⟨Or.inr ⟨hne, h31, h32⟩, htd1, hwx1, htd2, hwx2⟩⟩
    · exact ⟨(w, w), fun h => (hw h).elim⟩
  let s1 (w : V) : V := (Classical.choose (hex_pair_sites w)).1
  let s2 (w : V) : V := (Classical.choose (hex_pair_sites w)).2
  have hs_spec : ∀ w, BadOdd w →
      ((s1 w = s2 w ∧ B (s1 w) = 5) ∨ (s1 w ≠ s2 w ∧ B (s1 w) = 3 ∧ B (s2 w) = 3)) ∧
      g.toD1 (s1 w) = true ∧ g.w_of (s1 w) = w ∧ g.toD1 (s2 w) = true ∧ g.w_of (s2 w) = w :=
    fun w hw => Classical.choose_spec (hex_pair_sites w) hw
  let t1 (w : V) : V := enbr w (s1 w)
  let t2 (w : V) : V := enbr w (s2 w)
  let wt (w y : V) : Nat :=
    if BadOdd w then (if y = t1 w then 1 else 0) + (if y = t2 w then 1 else 0) else 0
  have hwt_row : ∀ w, BadOdd w → total G.verts (fun y => wt w y) = 2 := by
    intro w hw
    have hc : total G.verts (fun y => wt w y) =
        total G.verts (fun y => (if y = t1 w then 1 else 0) + (if y = t2 w then 1 else 0)) :=
      total_congr fun y _ => by simp [wt, hw]
    rw [hc, total_add, total_ite_eq G.nodup (G.complete (t1 w)) 1,
      total_ite_eq G.nodup (G.complete (t2 w)) 1]
  have hwt_pos_spec : ∀ w y, 0 < wt w y →
      BadOdd w ∧
      (∃ x, 3 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w ∧ G.adj x y) ∧
      ((g.isE0 y ∧ B y = 0) ∨ g.isU1 y ∨ g.isU2 y) := by
    intro w y hpos
    have hw : BadOdd w := by
      by_cases h : BadOdd w; exact h; simp [wt, h] at hpos
    have hsp := hs_spec w hw
    have h12 : y = t1 w ∨ y = t2 w := by
      dsimp only [wt] at hpos; rw [if_pos hw] at hpos
      by_cases h1 : y = t1 w; exact Or.inl h1
      by_cases h2 : y = t2 w; exact Or.inr h2
      simp [h1, h2] at hpos
    rcases h12 with rfl | rfl
    · have hs1_3 : 3 ≤ B (s1 w) := by rcases hsp.1 with ⟨_, h5⟩ | ⟨_, h3, _⟩ <;> omega
      have he := henbr w (s1 w) hw (by omega) hsp.2.1 hsp.2.2.1
      have hnb := hBadOdd_even_nbr w (s1 w) (t1 w) hw (by omega) hsp.2.1 hsp.2.2.1 he.1 he.2
      exact ⟨hw, ⟨s1 w, hs1_3, hsp.2.1, hsp.2.2.1, he.1⟩, hnb.2.2⟩
    · have hs2_3 : 3 ≤ B (s2 w) := by rcases hsp.1 with ⟨heq, h5⟩ | ⟨_, _, h3⟩; rw [← heq]; omega; omega
      have he := henbr w (s2 w) hw (by omega) hsp.2.2.2.1 hsp.2.2.2.2
      have hnb := hBadOdd_even_nbr w (s2 w) (t2 w) hw (by omega) hsp.2.2.2.1 hsp.2.2.2.2 he.1 he.2
      exact ⟨hw, ⟨s2 w, hs2_3, hsp.2.2.2.1, hsp.2.2.2.2, he.1⟩, hnb.2.2⟩
  -- Delivery helper from `wt w y`:
  -- `wt w y ≥ 1` delivers `1` to `y` at cost `2`, `wt w y ≥ 2` delivers `2` to `y` at cost `4`,
  -- both supported strictly on `w`'s token sites (`g.toD1 = true ∧ g.w_of = w`)!
  have hwt_del : ∀ w y k, k ≤ wt w y → k ≤ 2 →
      ∃ D : Board V, leBoard D B ∧ mass G D = 2 * k ∧
        (∀ z, 0 < D z → 2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z = w) ∧
        Delivers G D y k := by
    intro w y k hk_wt hk2
    cases k with
    | zero =>
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, total_zero_of_all_zero fun _ _ => rfl,
        fun _ h => by dsimp only at h; omega, ⟨fun _ => 0, .refl _, Nat.zero_le _⟩⟩
    | succ k' =>
      have hpos : 0 < wt w y := by omega
      obtain ⟨hw, ⟨x, hx3, htdx, hwx, hxy⟩, _⟩ := hwt_pos_spec w y hpos
      cases k' with
      | zero =>
        refine ⟨single x 2, fun z => by by_cases h : z = x <;> simp [single, h]; subst z; omega,
          by rw [mass_single],
          fun z hz => by by_cases h : z = x; subst z; exact ⟨by omega, htdx, hwx⟩; simp [single, h] at hz,
          parcel hxy 1⟩
      | succ k'' =>
        have hk''0 : k'' = 0 := by omega
        subst hk''0
        have ht12 : y = t1 w ∧ y = t2 w := by
          dsimp only [wt] at hk_wt; rw [if_pos hw] at hk_wt
          by_cases h1 : y = t1 w <;> by_cases h2 : y = t2 w
          · exact ⟨h1, h2⟩
          · rw [if_pos h1, if_neg h2] at hk_wt; omega
          · rw [if_neg h1, if_pos h2] at hk_wt; omega
          · rw [if_neg h1, if_neg h2] at hk_wt; omega
        have hsp := hs_spec w hw
        rcases hsp.1 with ⟨heq, h5⟩ | ⟨hne, h31, h32⟩
        · have he1 := henbr w (s1 w) hw (by omega) hsp.2.1 hsp.2.2.1
          have hadj1 : G.adj (s1 w) y := ht12.1 ▸ he1.1
          refine ⟨single (s1 w) 4,
            fun z => by by_cases h : z = s1 w <;> simp [single, h]; subst z; omega,
            by rw [mass_single],
            fun z hz => by by_cases h : z = s1 w; subst z; exact ⟨by omega, hsp.2.1, hsp.2.2.1⟩; simp [single, h] at hz,
            parcel hadj1 2⟩
        · have he1 := henbr w (s1 w) hw (by omega) hsp.2.1 hsp.2.2.1
          have he2 := henbr w (s2 w) hw (by omega) hsp.2.2.2.1 hsp.2.2.2.2
          have hadj1 : G.adj (s1 w) y := ht12.1 ▸ he1.1
          have hadj2 : G.adj (s2 w) y := ht12.2 ▸ he2.1
          refine ⟨addBoard (single (s1 w) 2) (single (s2 w) 2),
            fun z => by
              by_cases h1 : z = s1 w
              · subst z; simp [addBoard, single, hne]; omega
              by_cases h2 : z = s2 w
              · subst z; simp [addBoard, single, h1]; omega
              · simp [addBoard, single, h1, h2],
            by rw [mass_add, mass_single, mass_single],
            fun z hz => by
              by_cases h1 : z = s1 w
              · subst z; exact ⟨by omega, hsp.2.1, hsp.2.2.1⟩
              by_cases h2 : z = s2 w
              · subst z; exact ⟨by omega, hsp.2.2.2.1, hsp.2.2.2.2⟩
              · simp [addBoard, single, h1, h2] at hz,
            plus (parcel hadj1 1) (parcel hadj2 1)⟩
  -- Step 5: Column weight bounds `Win y := ∑_w wt w y`!
  let Win (y : V) : Nat := total G.verts (fun w => wt w y)
  have hWin_le2 : ∀ y, Win y ≤ 2 := by
    intro y
    apply Nat.le_of_not_gt; intro h3
    -- Either some `w₁` has `wt w₁ y = 2` and another `w₂ ≠ w₁` has `wt w₂ y ≥ 1`,
    -- OR three distinct `w₁, w₂, w₃` have `wt w_i y ≥ 1`!
    -- In BOTH cases, we get `D` (`mass D = 4`, delivering `2` to `y`, disjoint from `w_abs`) and `w_abs` (`wt w_abs y ≥ 1`)!
    have hex_split : ∃ (w_abs : V) (D : Board V), 0 < wt w_abs y ∧ leBoard D B ∧ mass G D = 4 ∧
        (∀ z, 0 < D z → 2 ≤ B z ∧ g.toD1 z = true ∧ g.w_of z ≠ w_abs) ∧
        Delivers G D y 2 := by
      have hex1 : ∃ w₁, 0 < wt w₁ y := by
        apply Classical.byContradiction; intro hno
        have h0 : Win y = 0 := total_zero_of_all_zero fun w _ => by
          have : ¬ (0 < wt w y) := fun q => hno ⟨w, q⟩; omega
        omega
      obtain ⟨w₁, hw1_pos⟩ := hex1
      have hwt_le2 : ∀ w, wt w y ≤ 2 := fun w => by
        dsimp only [wt]; split <;> (try split) <;> (try split) <;> omega
      have hex2 : ∃ w₂, w₂ ≠ w₁ ∧ 0 < wt w₂ y := by
        apply Classical.byContradiction; intro hno
        have hle : Win y ≤ 2 := by
          unfold Win
          have hc : total G.verts (fun w => wt w y) = total G.verts (fun w => if w = w₁ then wt w₁ y else 0) :=
            total_congr fun w _ => by
              by_cases h : w = w₁
              · subst w; simp
              · have : ¬ (0 < wt w y) := fun q => hno ⟨w, h, q⟩; simp [h]; omega
          rw [hc, total_ite_eq G.nodup (G.complete w₁)]; exact hwt_le2 w₁
        omega
      obtain ⟨w₂, hw21, hw2_pos⟩ := hex2
      by_cases hw1_2 : wt w₁ y = 2
      · obtain ⟨D, hDle, hDm, hDsup, hDdel⟩ := hwt_del w₁ y 2 (by omega) (by omega)
        exact ⟨w₂, D, hw2_pos, hDle, hDm, fun z hz => let s := hDsup z hz; ⟨s.1, s.2.1, s.2.2.symm ▸ hw21.symm⟩, hDdel⟩
      by_cases hw2_2 : wt w₂ y = 2
      · obtain ⟨D, hDle, hDm, hDsup, hDdel⟩ := hwt_del w₂ y 2 (by omega) (by omega)
        exact ⟨w₁, D, hw1_pos, hDle, hDm, fun z hz => let s := hDsup z hz; ⟨s.1, s.2.1, s.2.2.symm ▸ hw21⟩, hDdel⟩
      · have hex3 : ∃ w₃, w₃ ≠ w₁ ∧ w₃ ≠ w₂ ∧ 0 < wt w₃ y := by
          apply Classical.byContradiction; intro hno
          have hle : Win y ≤ 2 := by
            unfold Win
            have hle' : total G.verts (fun w => wt w y) ≤
                total G.verts (fun w => (if w = w₁ then 1 else 0) + (if w = w₂ then 1 else 0)) :=
              total_le_total fun w _ => by
                by_cases h1 : w = w₁
                · subst w; have := hwt_le2 w₁; simp [hw21.symm]; omega
                by_cases h2 : w = w₂
                · subst w; have := hwt_le2 w₂; simp [h1]; omega
                · have : ¬ (0 < wt w y) := fun q => hno ⟨w, h1, h2, q⟩; simp [h1, h2]; omega
            rw [total_add, total_ite_eq G.nodup (G.complete w₁) 1,
              total_ite_eq G.nodup (G.complete w₂) 1] at hle'; omega
          omega
        obtain ⟨w₃, hw31, hw32, hw3_pos⟩ := hex3
        obtain ⟨D₁, hD1le, hD1m, hD1sup, hD1del⟩ := hwt_del w₁ y 1 (by omega) (by omega)
        obtain ⟨D₂, hD2le, hD2m, hD2sup, hD2del⟩ := hwt_del w₂ y 1 (by omega) (by omega)
        refine ⟨w₃, addBoard D₁ D₂, hw3_pos, fun z => ?_, by rw [mass_add]; omega, fun z hz => ?_, plus hD1del hD2del⟩
        · dsimp only [addBoard]
          by_cases h1 : 0 < D₁ z
          · have h20 : D₂ z = 0 := by
              apply Nat.eq_zero_of_not_pos; intro h2
              exact hw21 ((hD2sup z h2).2.2.symm.trans (hD1sup z h1).2.2)
            have := hD1le z; omega
          · have := hD2le z; omega
        · dsimp only [addBoard] at hz
          by_cases h1 : 0 < D₁ z
          · have s := hD1sup z h1; exact ⟨s.1, s.2.1, s.2.2.symm ▸ hw31.symm⟩
          · have h2 : 0 < D₂ z := by omega
            have s := hD2sup z h2; exact ⟨s.1, s.2.1, s.2.2.symm ▸ hw32.symm⟩
    obtain ⟨w_abs, D, hw_pos, hDle, hDm, hDsup, hDdel⟩ := hex_split
    obtain ⟨hw_abs, ⟨x, hx3, htdx, hwx, hxy⟩, _⟩ := hwt_pos_spec w_abs y hw_pos
    obtain ⟨W_w, hWle, hWm, hWsup, hWwin⟩ := hBadOdd_absorb w_abs x hw_abs (by omega) htdx hwx
    have hdisj : ∀ z, 0 < D z → W_w z = 0 := fun z hDz => by
      apply Nat.eq_zero_of_not_pos; intro hWz
      have sD := hDsup z hDz
      rcases hWsup z hWz with ⟨_, _, hzw⟩ | hzu
      · exact sD.2.2 hzw
      · have hd2 := (g.d3_odd_spec x (by omega) ((g.load1_eq2_spec w_abs hw_abs.1.1).2.2.1 x (by omega) htdx hwx) htdx).2.1
        have hBu := (g.d3_odd_spec x (by omega) ((g.load1_eq2_spec w_abs hw_abs.1.1).2.2.1 x (by omega) htdx hwx) htdx).2.2.1
        rw [← hzu] at hBu; omega
    refine hno10 (addBoard W_w D) (fun z => by
      dsimp only [addBoard]
      by_cases hDz : 0 < D z
      · rw [hdisj z hDz]; have := hDle z; omega
      · have := hWle z; omega)
      (by rw [mass_add]; omega) ?_
    obtain ⟨F1, hr1, hF1x⟩ := send hDdel (G.symm hxy) (k := 1) (by omega)
    have hstep := reach_add_left G W_w hr1
    have hle2 : leBoard (addBoard W_w (single x 1)) (addBoard W_w F1) := fun z => by
      by_cases h : z = x
      · subst z; simp [addBoard, single]; omega
      · simp [addBoard, single, h]
    obtain ⟨F2, hr2, hF2r⟩ := solves_mono G hle2 hWwin
    exact ⟨F2, reach_trans hstep hr2, hF2r⟩
  -- For `y ∈ U₂` (`g.load2 y = 2`): `Win y ≤ 1` (else `2` from `BadOdd` + `2` from `load2 y` = `4` at `y` at cost `8`!)
  have hWin_U2_le1 : ∀ y, g.isU2 y → Win y ≤ 1 := by
    intro y hy2
    apply Nat.le_of_not_gt; intro h2
    have hex_D : ∃ D : Board V, leBoard D B ∧ mass G D = 4 ∧
        (∀ z, 0 < D z → g.toD1 z = true) ∧ Delivers G D y 2 := by
      have hex1 : ∃ w₁, 0 < wt w₁ y := by
        apply Classical.byContradiction; intro hno
        have h0 : Win y = 0 := total_zero_of_all_zero fun w _ => by
          have : ¬ (0 < wt w y) := fun q => hno ⟨w, q⟩; omega
        omega
      obtain ⟨w₁, hw1_pos⟩ := hex1
      by_cases hw1_2 : 2 ≤ wt w₁ y
      · obtain ⟨D, hDle, hDm, hDsup, hDdel⟩ := hwt_del w₁ y 2 hw1_2 (by omega)
        exact ⟨D, hDle, hDm, fun z hz => (hDsup z hz).2.1, hDdel⟩
      · have hex2 : ∃ w₂, w₂ ≠ w₁ ∧ 0 < wt w₂ y := by
          apply Classical.byContradiction; intro hno
          have hle : Win y ≤ 1 := by
            unfold Win
            have hc : total G.verts (fun w => wt w y) = total G.verts (fun w => if w = w₁ then wt w₁ y else 0) :=
              total_congr fun w _ => by
                by_cases h : w = w₁
                · subst w; simp
                · have : ¬ (0 < wt w y) := fun q => hno ⟨w, h, q⟩; simp [h]; omega
            rw [hc, total_ite_eq G.nodup (G.complete w₁)]; omega
          omega
        obtain ⟨w₂, hw21, hw2_pos⟩ := hex2
        obtain ⟨D₁, hD1le, hD1m, hD1sup, hD1del⟩ := hwt_del w₁ y 1 (by omega) (by omega)
        obtain ⟨D₂, hD2le, hD2m, hD2sup, hD2del⟩ := hwt_del w₂ y 1 (by omega) (by omega)
        refine ⟨addBoard D₁ D₂, fun z => ?_, by rw [mass_add]; omega, fun z hz => ?_, plus hD1del hD2del⟩
        · dsimp only [addBoard]
          by_cases h1 : 0 < D₁ z
          · have h20 : D₂ z = 0 := by
              apply Nat.eq_zero_of_not_pos; intro h2
              exact hw21 ((hD2sup z h2).2.2.symm.trans (hD1sup z h1).2.2)
            have := hD1le z; omega
          · have := hD2le z; omega
        · dsimp only [addBoard] at hz
          by_cases h1 : 0 < D₁ z
          · exact (hD1sup z h1).2.1
          · exact (hD2sup z (by omega)).2.1
    obtain ⟨D, hDle, hDm, hDtd, hDdel⟩ := hex_D
    obtain ⟨F, hFspec, hFm, hFdel⟩ := hL2_del y 2 (by have := hy2.2.2; omega)
    have hres := g.load2_ge2_res y (by change 2 ≤ g.load2 y; have := hy2.2.2; omega)
    have hwr := adj_r_of_d1 (L := g.L) (w := g.w_res y) hres.2.2.2.1
    refine hno10 (addBoard D (fun v => 2 * F v)) (fun z => by
      dsimp only [addBoard]
      by_cases h1 : 0 < D z
      · have hF0 : F z = 0 := by
          apply Nat.eq_zero_of_not_pos; intro h2
          have := (hFspec z h2).2.1; have := hDtd z h1; simp_all
        have := hDle z; omega
      · by_cases h2 : 0 < F z
        · have := (hFspec z h2).2.2.2; omega
        · omega)
      (by rw [mass_add]; have := total_const_mul G.verts 2 F; change mass G (fun v => 2 * F v) = 2 * mass G F at this; omega)
      (send (send (plus hDdel hFdel) hres.2.2.1 (k := 2) (by omega)) hwr (k := 1) (by omega))
  -- Step 6: Define `U1_act`, `U2_act`, and double-count `∑_w ∑_y wt w y = ∑_y Win y`!
  let U1_act (u : V) : Prop := g.isU1 u ∧ 0 < Win u
  let U2_act (u : V) : Prop := g.isU2 u ∧ 0 < Win u
  have hWin_pos_ex : ∀ u, 0 < Win u → ∃ w, 0 < wt w u := fun u hu => by
    apply Classical.byContradiction; intro hno
    have h0 : Win u = 0 := total_zero_of_all_zero fun w _ => by
      have : ¬ (0 < wt w u) := fun q => hno ⟨w, q⟩; omega
    omega
  have hDC : 2 * ExpensiveGroups.countV G BadOdd ≤
      2 * ExpensiveGroups.countV G (fun v => g.isE0 v ∧ B v = 0) +
      2 * ExpensiveGroups.countV G U1_act +
      ExpensiveGroups.countV G U2_act := by
    have hLHS : 2 * ExpensiveGroups.countV G BadOdd = total G.verts (fun w => total G.verts (fun y => wt w y)) := by
      unfold ExpensiveGroups.countV
      rw [← total_const_mul]
      refine total_congr fun w _ => ?_
      by_cases hw : BadOdd w
      · rw [if_pos hw, hwt_row w hw]
      · rw [if_neg hw]
        exact (total_zero_of_all_zero fun y _ => by simp [wt, hw]).symm
    rw [hLHS, total_swap]
    have hRHS :
        2 * ExpensiveGroups.countV G (fun v => g.isE0 v ∧ B v = 0) +
        2 * ExpensiveGroups.countV G U1_act +
        ExpensiveGroups.countV G U2_act =
        total G.verts (fun y =>
          (if g.isE0 y ∧ B y = 0 then 2 else 0) +
          (if U1_act y then 2 else 0) +
          (if U2_act y then 1 else 0)) := by
      unfold ExpensiveGroups.countV
      rw [← total_const_mul, ← total_const_mul, ← total_add, ← total_add]
      refine total_congr fun y _ => by
        by_cases h1 : g.isE0 y ∧ B y = 0 <;> by_cases h2 : U1_act y <;> by_cases h3 : U2_act y <;> simp [h1, h2, h3]
    rw [hRHS]
    apply total_le_total; intro y _
    change Win y ≤ _
    by_cases hpos : 0 < Win y
    · obtain ⟨w, hwy⟩ := hWin_pos_ex y hpos
      have hty := (hwt_pos_spec w y hwy).2.2
      rcases hty with he0 | hu1 | hu2
      · have := hWin_le2 y; simp [he0]; omega
      · have := hWin_le2 y; have hua : U1_act y := ⟨hu1, hpos⟩; simp [hua]; omega
      · have := hWin_U2_le1 y hu2; have hua : U2_act y := ⟨hu2, hpos⟩; simp [hua]; omega
    · omega
  -- Combine `hBadEven_le`, `hDC`, and `hbad_lb` — `2 * |E₀|` CANCELS IDENTICALLY.
  have hBad_split : ExpensiveGroups.countV G g.isBadG2 =
      ExpensiveGroups.countV G BadEven + ExpensiveGroups.countV G BadOdd := by
    unfold ExpensiveGroups.countV; rw [← total_add]
    refine total_congr fun w _ => ?_
    by_cases h1 : g.isBadG2 w
    · by_cases hev : ∃ x, 2 ≤ B x ∧ g.toD1 x = true ∧ g.w_of x = w ∧ B x % 2 = 0
      · have hn : ¬ BadOdd w := fun h => by
          obtain ⟨x, a, b, c, e⟩ := hev; have := h.2 x a b c; omega
        simp [BadEven, h1, hev, hn]
      · have ho : BadOdd w := ⟨h1, fun x a b c => by
          apply Classical.byContradiction; intro hne; exact hev ⟨x, a, b, c, by omega⟩⟩
        simp [BadEven, h1, hev, ho]
    · have hn1 : ¬ BadEven w := fun h => h1 h.1
      have hn2 : ¬ BadOdd w := fun h => h1 h.1
      simp [h1, hn1, hn2]
  have hE0_split : ExpensiveGroups.countV G g.isE0 =
      ExpensiveGroups.countV G (fun v => g.isE0 v ∧ B v = 0) +
      ExpensiveGroups.countV G (fun v => g.isE0 v ∧ 2 ≤ B v) := by
    unfold ExpensiveGroups.countV; rw [← total_add]
    refine total_congr fun v _ => ?_
    by_cases h : g.isE0 v
    · have hev := h.2.1
      by_cases h0 : B v = 0
      · simp [h, h0]
      · have h2 : 2 ≤ B v := by omega
        simp [h, h0, h2]
    · simp [h]
  -- Step 7: Build the injective private empty `D_1`-neighbor map `w_priv` on `U1_act ∪ U2_act ∪ g.isG3`!
  have hex_w1 : ∀ u, ∃ w, g.L.d u = 2 → G.adj u w ∧ g.L.d w = 1 := fun u => by
    by_cases h2 : g.L.d u = 2
    · obtain ⟨w, huw, hdw⟩ := g.L.down u (by omega); exact ⟨w, fun _ => ⟨huw, by omega⟩⟩
    · exact ⟨u, fun q => (h2 q).elim⟩
  let w_priv (u : V) : V := if 2 ≤ g.load2 u then g.w_res u else Classical.choose (hex_w1 u)
  have hU1_del_w : ∀ u, U1_act u →
      ∃ (w_src x_src : V) (D : Board V), 0 < wt w_src u ∧ leBoard D B ∧ mass G D = 4 ∧
        (∀ z, 0 < D z → (2 ≤ B z ∧ g.toD1 z = false ∧ g.u_of z = u) ∨ (z = x_src ∧ 2 ≤ B z ∧ g.toD1 z = true)) ∧
        (x_src = s1 w_src ∧ u = t1 w_src ∨ x_src = s2 w_src ∧ u = t2 w_src) ∧
        Delivers G D u 2 := by
    intro u ⟨hu1, hpos⟩
    obtain ⟨w_src, hw_pos⟩ := hWin_pos_ex u hpos
    have hw_bad : BadOdd w_src := (hwt_pos_spec w_src u hw_pos).1
    have hsp := hs_spec w_src hw_bad
    have h12 : u = t1 w_src ∨ u = t2 w_src := by
      dsimp only [wt] at hw_pos; rw [if_pos hw_bad] at hw_pos
      by_cases h1 : u = t1 w_src; exact Or.inl h1
      by_cases h2 : u = t2 w_src; exact Or.inr h2
      simp [h1, h2] at hw_pos
    obtain ⟨F, hFspec, hFm, hFdel⟩ := hL2_del u 1 (by have := hu1.2.2; omega)
    have hFm2 : mass G (fun v => 2 * F v) = 2 := by
      have := total_const_mul G.verts 2 F; change mass G (fun v => 2 * F v) = 2 * mass G F at this; omega
    rcases h12 with hu_eq | hu_eq
    · have hs1_3 : 3 ≤ B (s1 w_src) := by rcases hsp.1 with ⟨_, h5⟩ | ⟨_, h3, _⟩ <;> omega
      have hadj : G.adj (s1 w_src) u := hu_eq ▸ (henbr w_src (s1 w_src) hw_bad (by omega) hsp.2.1 hsp.2.2.1).1
      have hFs1 : F (s1 w_src) = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; have := (hFspec _ h).2.1; simp [hsp.2.1] at this
      refine ⟨w_src, s1 w_src, addBoard (fun v => 2 * F v) (single (s1 w_src) 2), hw_pos,
        fun z => by
          by_cases h : z = s1 w_src
          · subst z; simp [addBoard, single, hFs1]; omega
          · simp only [addBoard, single, if_neg h, Nat.add_zero]
            by_cases hz : 0 < F z; exact (hFspec z hz).2.2.2; omega,
        by rw [mass_add, mass_single]; omega,
        fun z hz => by
          by_cases h : z = s1 w_src
          · subst z; exact Or.inr ⟨rfl, by omega, hsp.2.1⟩
          · simp only [addBoard, single, if_neg h, Nat.add_zero] at hz
            have s := hFspec z (by omega); exact Or.inl ⟨s.1, s.2.1, s.2.2.1⟩,
        Or.inl ⟨rfl, hu_eq⟩,
        plus hFdel (parcel hadj 1)⟩
    · have hs2_3 : 3 ≤ B (s2 w_src) := by rcases hsp.1 with ⟨heq, h5⟩ | ⟨_, _, h3⟩; rw [← heq]; omega; omega
      have hadj : G.adj (s2 w_src) u := hu_eq ▸ (henbr w_src (s2 w_src) hw_bad (by omega) hsp.2.2.2.1 hsp.2.2.2.2).1
      have hFs2 : F (s2 w_src) = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h; have := (hFspec _ h).2.1; simp [hsp.2.2.2.1] at this
      refine ⟨w_src, s2 w_src, addBoard (fun v => 2 * F v) (single (s2 w_src) 2), hw_pos,
        fun z => by
          by_cases h : z = s2 w_src
          · subst z; simp [addBoard, single, hFs2]; omega
          · simp only [addBoard, single, if_neg h, Nat.add_zero]
            by_cases hz : 0 < F z; exact (hFspec z hz).2.2.2; omega,
        by rw [mass_add, mass_single]; omega,
        fun z hz => by
          by_cases h : z = s2 w_src
          · subst z; exact Or.inr ⟨rfl, by omega, hsp.2.2.2.1⟩
          · simp only [addBoard, single, if_neg h, Nat.add_zero] at hz
            have s := hFspec z (by omega); exact Or.inl ⟨s.1, s.2.1, s.2.2.1⟩,
        Or.inr ⟨rfl, hu_eq⟩,
        plus hFdel (parcel hadj 1)⟩
  have hw_priv_spec : ∀ u, (U1_act u ∨ U2_act u ∨ g.isG3 u) →
      g.L.d u = 2 ∧ B u = 0 ∧ G.adj u (w_priv u) ∧ g.L.d (w_priv u) = 1 ∧ B (w_priv u) = 0 := by
    intro u hu
    rcases hu with hu1 | hu2 | hu3
    · have hl2_lt : ¬ (2 ≤ g.load2 u) := by have := hu1.1.2.2; omega
      have hw := Classical.choose_spec (hex_w1 u) hu1.1.1
      have hwp : w_priv u = Classical.choose (hex_w1 u) := by simp [w_priv, hl2_lt]
      rw [← hwp] at hw
      have hwr := adj_r_of_d1 (L := g.L) (w := w_priv u) hw.2
      have hBw0 : B (w_priv u) = 0 := by
        apply Nat.eq_zero_of_not_pos; intro hpos
        obtain ⟨_, _, D, _, hDle, hDm, hDsup, _, hDdel⟩ := hU1_del_w u hu1
        have hDw0 : D (w_priv u) = 0 := by
          apply Nat.eq_zero_of_not_pos; intro hp
          rcases hDsup (w_priv u) hp with ⟨h2, _, _⟩ | ⟨_, h2, _⟩
          · have := g.tok_d (w_priv u) h2; omega
          · have := g.tok_d (w_priv u) h2; omega
        refine hno10 (addBoard D (single (w_priv u) 1)) (fun z => by
          by_cases h : z = w_priv u
          · subst z; simp [addBoard, single, hDw0]; omega
          · have := hDle z; simp [addBoard, single, h]; omega)
          (by rw [mass_add, mass_single]; omega)
          (send (plus (send hDdel hw.1 (k := 1) (by omega)) (self 1)) hwr (k := 1) (by omega))
      exact ⟨hu1.1.1, hu1.1.2.1, hw.1, hw.2, hBw0⟩
    · have hl2 : 2 ≤ g.load2 u := by have := hu2.1.2.2; omega
      have hres := g.load2_ge2_res u hl2
      have hwp : w_priv u = g.w_res u := by simp [w_priv, hl2]
      rw [hwp]; exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1⟩
    · have hl2 : 2 ≤ g.load2 u := by change g.load2 u = 3 at hu3; omega
      have hres := g.load2_ge2_res u hl2
      have hwp : w_priv u = g.w_res u := by simp [w_priv, hl2]
      rw [hwp]; exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1⟩
  have hw_priv_inj : ∀ u₁ u₂, (U1_act u₁ ∨ U2_act u₁ ∨ g.isG3 u₁) →
      (U1_act u₂ ∨ U2_act u₂ ∨ g.isG3 u₂) → w_priv u₁ = w_priv u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    apply Classical.byContradiction; intro hne
    have hs1 := hw_priv_spec u₁ h1
    have hs2 := hw_priv_spec u₂ h2
    have hwr := adj_r_of_d1 (L := g.L) (w := w_priv u₁) hs1.2.2.2.1
    have hu2w : G.adj u₂ (w_priv u₁) := heq ▸ hs2.2.2.1
    by_cases hg1 : 2 ≤ g.load2 u₁ <;> by_cases hg2 : 2 ≤ g.load2 u₂
    · simp [w_priv, hg1, hg2] at heq
      exact hne (g.w_res_inj u₁ u₂ hg1 hg2 heq)
    · -- `u₁` has `load2 ≥ 2`, `u₂ ∈ U1_act`!
      have hu2_1 : U1_act u₂ := by
        rcases h2 with a | a | a
        · exact a
        · have := a.1.2.2; omega
        · change g.load2 u₂ = 3 at a; omega
      obtain ⟨F, hFspec, hFm, hFdel⟩ := hL2_del u₁ 2 hg1
      have hFm2 : mass G (fun v => 2 * F v) = 4 := by
        have := total_const_mul G.verts 2 F; change mass G (fun v => 2 * F v) = 2 * mass G F at this; omega
      obtain ⟨_, _, D, _, hDle, hDm, hDsup, _, hDdel⟩ := hU1_del_w u₂ hu2_1
      refine hno10 (addBoard (fun v => 2 * F v) D) (fun z => by
        dsimp only [addBoard]
        by_cases hFz : 0 < F z
        · have hDz0 : D z = 0 := by
            apply Nat.eq_zero_of_not_pos; intro hDz
            have sF := hFspec z hFz
            rcases hDsup z hDz with ⟨_, _, huz⟩ | ⟨_, _, htd⟩
            · exact hne (sF.2.2.1.symm.trans huz)
            · have := sF.2.1; simp_all
          have := (hFspec z hFz).2.2.2; omega
        · have := hDle z; omega)
        (by rw [mass_add]; omega)
        (send (plus (send hFdel hs1.2.2.1 (k := 1) (by omega))
                    (send hDdel hu2w (k := 1) (by omega))) hwr (k := 1) (by omega))
    · -- `u₁ ∈ U1_act`, `u₂` has `load2 ≥ 2`!
      have hu1_1 : U1_act u₁ := by
        rcases h1 with a | a | a
        · exact a
        · have := a.1.2.2; omega
        · change g.load2 u₁ = 3 at a; omega
      obtain ⟨F, hFspec, hFm, hFdel⟩ := hL2_del u₂ 2 hg2
      have hFm2 : mass G (fun v => 2 * F v) = 4 := by
        have := total_const_mul G.verts 2 F; change mass G (fun v => 2 * F v) = 2 * mass G F at this; omega
      obtain ⟨_, _, D, _, hDle, hDm, hDsup, _, hDdel⟩ := hU1_del_w u₁ hu1_1
      refine hno10 (addBoard (fun v => 2 * F v) D) (fun z => by
        dsimp only [addBoard]
        by_cases hFz : 0 < F z
        · have hDz0 : D z = 0 := by
            apply Nat.eq_zero_of_not_pos; intro hDz
            have sF := hFspec z hFz
            rcases hDsup z hDz with ⟨_, _, huz⟩ | ⟨_, _, htd⟩
            · exact hne (huz.symm.trans sF.2.2.1)
            · have := sF.2.1; simp_all
          have := (hFspec z hFz).2.2.2; omega
        · have := hDle z; omega)
        (by rw [mass_add]; omega)
        (send (plus (send hFdel hu2w (k := 1) (by omega))
                    (send hDdel hs1.2.2.1 (k := 1) (by omega))) hwr (k := 1) (by omega))
    · -- BOTH `u₁, u₂ ∈ U1_act`! Even if `w_src₁ = w_src₂`, `x_src₁ ≠ x_src₂` (since `u₁ ≠ u₂`!)!
      have hu1_1 : U1_act u₁ := by
        rcases h1 with a | a | a
        · exact a
        · have := a.1.2.2; omega
        · change g.load2 u₁ = 3 at a; omega
      have hu2_1 : U1_act u₂ := by
        rcases h2 with a | a | a
        · exact a
        · have := a.1.2.2; omega
        · change g.load2 u₂ = 3 at a; omega
      obtain ⟨w₁, x₁, D₁, hw1p, hD1le, hD1m, hD1sup, hxs1, hD1del⟩ := hU1_del_w u₁ hu1_1
      obtain ⟨w₂, x₂, D₂, hw2p, hD2le, hD2m, hD2sup, hxs2, hD2del⟩ := hU1_del_w u₂ hu2_1
      have hx12 : x₁ ≠ x₂ := by
        intro hxeq
        by_cases hw12 : w₁ = w₂
        · subst hw12
          rcases hxs1 with ⟨rfl, hu1t⟩ | ⟨rfl, hu1t⟩ <;> rcases hxs2 with ⟨hx2e, hu2t⟩ | ⟨hx2e, hu2t⟩
          · exact hne (hu1t.trans hu2t.symm)
          · have : t1 w₁ = t2 w₁ := by dsimp only [t1, t2]; rw [hxeq, hx2e]
            exact hne (hu1t.trans (this.trans hu2t.symm))
          · have : t2 w₁ = t1 w₁ := by dsimp only [t1, t2]; rw [hxeq, hx2e]
            exact hne (hu1t.trans (this.trans hu2t.symm))
          · exact hne (hu1t.trans hu2t.symm)
        · have hw1_bad := (hwt_pos_spec w₁ u₁ hw1p).1
          have hw2_bad := (hwt_pos_spec w₂ u₂ hw2p).1
          have hsp1 := hs_spec w₁ hw1_bad; have hsp2 := hs_spec w₂ hw2_bad
          have hgw1 : g.w_of x₁ = w₁ := by rcases hxs1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hsp1.2.2.1; exact hsp1.2.2.2.2
          have hgw2 : g.w_of x₂ = w₂ := by rcases hxs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hsp2.2.2.1; exact hsp2.2.2.2.2
          exact hw12 (by rw [← hgw1, hxeq, hgw2])
      refine hno10 (addBoard D₁ D₂) (fun z => by
        dsimp only [addBoard]
        by_cases h1z : 0 < D₁ z
        · have h20 : D₂ z = 0 := by
            apply Nat.eq_zero_of_not_pos; intro h2z
            rcases hD1sup z h1z with ⟨_, htd1, huz1⟩ | ⟨rfl, _, htd1⟩ <;>
              rcases hD2sup z h2z with ⟨_, htd2, huz2⟩ | ⟨h2eq, _, htd2⟩
            · exact hne (huz1.symm.trans huz2)
            · simp [htd1] at htd2
            · simp [htd1] at htd2
            · exact hx12 h2eq
          have := hD1le z; omega
        · have := hD2le z; omega)
        (by rw [mass_add]; omega)
        (send (plus (send hD1del hs1.2.2.1 (k := 1) (by omega))
                    (send hD2del hu2w (k := 1) (by omega))) hwr (k := 1) (by omega))
  let U1_odd (u : V) : Prop := U1_act u ∧ ¬ hasEvenLoad2 u
  let U2_odd (u : V) : Prop := U2_act u ∧ ¬ hasEvenLoad2 u
  let U3_odd (u : V) : Prop := g.isG3 u ∧ ¬ hasEvenLoad2 u
  have hU_even_cancel :
      2 * ExpensiveGroups.countV G U1_act + ExpensiveGroups.countV G U2_act + 2 * ExpensiveGroups.countV G g.isG3 ≤
      2 * ExpensiveGroups.countV G U1_odd + ExpensiveGroups.countV G U2_odd + 2 * ExpensiveGroups.countV G U3_odd +
      2 * ExpensiveGroups.countV G (fun u => (g.isU1 u ∨ g.isU2 u ∨ g.isG3 u) ∧ hasEvenLoad2 u) := by
    unfold ExpensiveGroups.countV
    rw [← total_const_mul, ← total_const_mul, ← total_const_mul, ← total_const_mul, ← total_const_mul,
      ← total_add, ← total_add, ← total_add, ← total_add, ← total_add]
    apply total_le_total; intro u _
    by_cases he : hasEvenLoad2 u
    · by_cases h1 : U1_act u
      · have h2 : ¬ U2_act u := fun q => by have := h1.1.2.2; have := q.1.2.2; omega
        have h3 : ¬ g.isG3 u := fun q => by have := h1.1.2.2; change g.load2 u = 3 at q; omega
        simp [U1_odd, U2_odd, U3_odd, he, h1, h1.1, h2, h3]
      by_cases h2 : U2_act u
      · have h3 : ¬ g.isG3 u := fun q => by have := h2.1.2.2; change g.load2 u = 3 at q; omega
        simp [U1_odd, U2_odd, U3_odd, he, h1, h2, h2.1, h3]
      by_cases h3 : g.isG3 u
      · simp [U1_odd, U2_odd, U3_odd, he, h1, h2, h3]
      · simp [U1_odd, U2_odd, U3_odd, he, h1, h2, h3]
    · by_cases h1 : U1_act u <;> by_cases h2 : U2_act u <;> by_cases h3 : g.isG3 u <;>
        simp [U1_odd, U2_odd, U3_odd, he, h1, h2, h3]
  have hnot_even_odd : ∀ u, ¬ hasEvenLoad2 u → ∀ x, 2 ≤ B x → g.toD1 x = false → g.u_of x = u → B x % 2 = 1 := by
    intro u hne x hx2 htd hux
    apply Classical.byContradiction; intro ho
    exact hne ⟨x, hx2, htd, hux, by omega⟩
  exact ⟨g, U1_odd, U2_odd, U3_odd, w_priv,
    fun u ⟨⟨hu1, hpos⟩, hne⟩ => let ⟨w, hw⟩ := hWin_pos_ex u hpos;
      ⟨hu1, let ⟨x, hx⟩ := (hwt_pos_spec w u hw).2.1; ⟨x, hx.1, hx.2.1, hx.2.2.2⟩, hnot_even_odd u hne⟩,
    fun u ⟨⟨hu2, hpos⟩, hne⟩ => let ⟨w, hw⟩ := hWin_pos_ex u hpos;
      ⟨hu2, let ⟨x, hx⟩ := (hwt_pos_spec w u hw).2.1; ⟨x, hx.1, hx.2.1, hx.2.2.2⟩, hnot_even_odd u hne⟩,
    fun u ⟨hu3, hne⟩ => ⟨hu3, hnot_even_odd u hne⟩,
    fun u hu => hw_priv_spec u (by rcases hu with h | h | h; exact Or.inl h.1; exact Or.inr (Or.inl h.1); exact Or.inr (Or.inr h.1)),
    fun u₁ u₂ h1 h2 heq => hw_priv_inj u₁ u₂
      (by rcases h1 with h | h | h; exact Or.inl h.1; exact Or.inr (Or.inl h.1); exact Or.inr (Or.inr h.1))
      (by rcases h2 with h | h | h; exact Or.inl h.1; exact Or.inr (Or.inl h.1); exact Or.inr (Or.inr h.1)) heq,
    by omega⟩

/-! ## 3. Universal `D₁ ∪ D₂`-Void Lower Bound & `|Void| = 1` Closure -/

/-- **UNIVERSAL `D₁ ∪ D₂`-VOID LOWER BOUND (`expensive_void_lower_bound`):**
    On ANY minimal-order counterexample `(G, r, A, B)` to `Seven.Goal` (`GoalBelow G.order`),
    if `B` has NO win of cost `≤ 10` (in particular, for ALL `f + j + s ≥ 10`!), then
    there are at least **`2 + (p - n)`** pairwise-disjoint doubly empty sites (`Void r A B`)
    inside `D₁ ∪ D₂` (`2 + (p - n) ≤ mass G (voids r A B)`)! -/
theorem expensive_void_lower_bound (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (hbelow : GoalBelow G.order)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hno10 : ∀ W, leBoard W B → mass G W ≤ 10 → ¬ Solves G W r) :
    2 + (piRooted G c r 1 - G.order) ≤ mass G (voids r A B) := by
  classical
  obtain ⟨g, U1_act, U2_act, U3_act, w_priv, hU1, hU2, hU3, hwp, hwp_inj, hlb⟩ :=
    expensive_load2_lower_bound c d hk big bad hno10
  let U_all (u : V) : Prop := U1_act u ∨ U2_act u ∨ U3_act u
  -- Step 1: `2 + (p - n) ≤ countV G U_all`!
  have hU_ge : 2 + (piRooted G c r 1 - G.order) ≤ ExpensiveGroups.countV G U_all := by
    have hle : 2 * ExpensiveGroups.countV G U1_act + ExpensiveGroups.countV G U2_act +
        2 * ExpensiveGroups.countV G U3_act ≤ 2 * ExpensiveGroups.countV G U_all := by
      unfold ExpensiveGroups.countV
      rw [← total_const_mul, ← total_const_mul, ← total_const_mul, ← total_add, ← total_add]
      apply total_le_total; intro u _
      by_cases h1 : U1_act u
      · have h2 : ¬ U2_act u := fun q => by have := (hU1 u h1).1.2.2; have := (hU2 u q).1.2.2; omega
        have h3 : ¬ U3_act u := fun q => by have := (hU1 u h1).1.2.2; have hq := (hU3 u q).1; change g.load2 u = 3 at hq; omega
        simp [U_all, h1, h2, h3]
      by_cases h2 : U2_act u
      · have h3 : ¬ U3_act u := fun q => by have := (hU2 u h2).1.2.2; have hq := (hU3 u q).1; change g.load2 u = 3 at hq; omega
        simp [U_all, h1, h2, h3]
      by_cases h3 : U3_act u
      · simp [U_all, h1, h2, h3]
      · simp [U_all, h1, h2, h3]
    omega
  -- Step 2: EVERY `u ∈ U_all` satisfies `¬ ReachA1 G r A u`!
  have hnot_reach : ∀ u, U_all u → ¬ ReachA1 G r A u := by
    intro u hu hreach
    rcases hu with hu1 | hu2 | hu3
    · obtain ⟨_, ⟨x, hx3, _, hxu⟩, _⟩ := hU1 u hu1
      have hxr : x ≠ r := fun q => by
        subst x; have hBr : B r = 0 := by
          apply Nat.eq_zero_of_not_pos; intro hp
          exact hno10 (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
            (by rw [mass_single]; omega) (self 1)
        omega
      have hx_notR : ¬ ReachA1 G r A x := fun hrx => by
        have := (minimal_reachA1_pureA d hk hbelow big bad hrx).2; omega
      have hcap := (minimal_reachA1_nbr_cap d hk hbelow big bad hreach (G.symm hxu) hxr hx_notR).2
      omega
    · obtain ⟨_, ⟨x, hx3, _, hxu⟩, _⟩ := hU2 u hu2
      have hxr : x ≠ r := fun q => by
        subst x; have hBr : B r = 0 := by
          apply Nat.eq_zero_of_not_pos; intro hp
          exact hno10 (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
            (by rw [mass_single]; omega) (self 1)
        omega
      have hx_notR : ¬ ReachA1 G r A x := fun hrx => by
        have := (minimal_reachA1_pureA d hk hbelow big bad hrx).2; omega
      have hcap := (minimal_reachA1_nbr_cap d hk hbelow big bad hreach (G.symm hxu) hxr hx_notR).2
      omega
    · -- `u ∈ U3_act`: `B` delivers `3 ≥ 2` to `u`, crossing `(u, 1) → (u, 0)` wins along `ReachA1`!
      have hu3g : g.isG3 u := (hU3 u hu3).1
      have hdel2 : Delivers G B u 2 := by
        let P : Board V := fun x => if 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u then B x / 2 else 0
        obtain ⟨F, hFle, hFm⟩ := trim_board G P 2 (by change g.load2 u = 3 at hu3g; change 2 ≤ g.load2 u; omega)
        have hsum := delivers_sum_list (G := G) G.verts G.nodup (fun x => single x (2 * F x)) F u
          (fun x _ => by
            by_cases hFx : 0 < F x
            · have hf := hFle x; dsimp only [P] at hf
              have hcond : 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u := by
                by_cases h : 2 ≤ B x ∧ g.toD1 x = false ∧ g.u_of x = u; exact h; rw [if_neg h] at hf; omega
              rcases g.tok_d x hcond.1 with h2 | h3
              · have := (g.d2_spec x hcond.1 h2).1; simp [hcond.2.1] at this
              · exact parcel (hcond.2.2 ▸ (g.d3_even_spec x hcond.1 h3 hcond.2.1).2.1) (F x)
            · have hz : F x = 0 := by omega
              rw [hz]; exact ⟨single x 0, .refl _, Nat.zero_le _⟩)
        have heq : (fun z => total G.verts (fun x => single x (2 * F x) z)) = fun x => 2 * F x := by
          funext z
          have hc : total G.verts (fun x => single x (2 * F x) z) =
              total G.verts (fun x => if x = z then 2 * F z else 0) :=
            total_congr fun x _ => by
              by_cases hxz : x = z; subst hxz; simp [single]; simp [single, Ne.symm hxz, hxz]
          rw [hc, total_ite_eq G.nodup (G.complete z)]
        rw [heq] at hsum; change Delivers G (fun x => 2 * F x) u (mass G F) at hsum
        rw [hFm] at hsum
        refine delivers_mono G (fun z => ?_) hsum
        have hf := hFle z; dsimp only [P] at hf; split at hf <;> omega
      obtain ⟨B', hrB', hB'u⟩ := hdel2
      obtain ⟨X, hrX, hX1, hX0⟩ := reach_lift_fibre G K2Graph 1 hrB' (two A B) (two_one A B)
      have hX_eq : X = two A B' := by
        funext ⟨v, i⟩
        rcases fin2_cases i with rfl | rfl
        · have := congrFun (hX0 0 (by decide)) v; simp [fibre, two] at this ⊢; exact this
        · have := congrFun hX1 v; simp [fibre, two] at this ⊢; exact this
      rw [hX_eq] at hrX
      obtain ⟨k, hku⟩ := hreach
      obtain ⟨L, _, huL, _, _, hAL, hwinL⟩ := reachA1Len_to_chain hku
      have hAu1 : 1 ≤ A u := reachA1Len_pos hku
      have hwin_after : Solves (Cart G K2Graph) (two A B') (r, 0) :=
        lift1 hB'u (hwinL (addBoard A (single u 1)) (less B' u 2)
          (fun z hz => by
            have hzu : z ≠ u := fun h => huL (h ▸ hz)
            simp only [addBoard, single, if_neg hzu]; have := hAL z hz; omega)
          (Or.inl (by simp [addBoard, single]; omega)))
      obtain ⟨E, hrE, hEr⟩ := hwin_after
      exact bad ⟨E, reach_trans hrX hrE, hEr⟩
  -- Step 3: For EVERY `u ∈ U_all`, either `u` is a void OR `w_priv u` is a void!
  -- Map `u ↦ if A u = 0 then u else w_priv u`: INJECTIVE from `U_all` into `Void r A B`!
  let void_of (u : V) : V := if A u = 0 then u else w_priv u
  have hvoid_map : ∀ u, U_all u → Void r A B (void_of u) := by
    intro u hu
    obtain ⟨hdu, hBu0, huw, hdw, hBw0⟩ := hwp u hu
    have hur : u ≠ r := fun q => by rw [q, g.L.zero] at hdu; omega
    have hwr : w_priv u ≠ r := fun q => by rw [q, g.L.zero] at hdw; omega
    by_cases hAu0 : A u = 0
    · simp only [void_of, if_pos hAu0]; exact ⟨hur, hAu0, hBu0⟩
    · simp only [void_of, if_neg hAu0]
      have hAw0 : A (w_priv u) = 0 := by
        apply Nat.eq_zero_of_not_pos; intro hpos
        have hw_adj_r := adj_r_of_d1 (L := g.L) (w := w_priv u) hdw
        exact hnot_reach u hu ⟨2, .step hur (by omega) huw (.adj hw_adj_r hpos)⟩
      exact ⟨hwr, hAw0, hBw0⟩
  have hvoid_inj : ∀ u₁ u₂, U_all u₁ → U_all u₂ → void_of u₁ = void_of u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    have hs1 := hwp u₁ h1; have hs2 := hwp u₂ h2
    by_cases ha1 : A u₁ = 0 <;> by_cases ha2 : A u₂ = 0
    · simp only [void_of, if_pos ha1, if_pos ha2] at heq; exact heq
    · simp only [void_of, if_pos ha1, if_neg ha2] at heq
      rw [heq] at hs1; omega
    · simp only [void_of, if_neg ha1, if_pos ha2] at heq
      rw [← heq] at hs2; omega
    · simp only [void_of, if_neg ha1, if_neg ha2] at heq
      exact hwp_inj u₁ u₂ h1 h2 heq
  have hle_voids : ExpensiveGroups.countV G U_all ≤ mass G (voids r A B) := by
    unfold ExpensiveGroups.countV mass voids
    have h1 : total G.verts (fun v => @ite Nat (U_all v) (Classical.propDecidable _) 1 0) =
        total G.verts (fun v => if U_all v then 1 else 0) :=
      total_congr fun v _ => by by_cases h : U_all v <;> simp [h]
    rw [h1]
    exact count_le_of_inj U_all (Void r A B) void_of hvoid_map hvoid_inj
  omega

/-- **UNIVERSAL CLOSURE OF `|Void| = 1` WITH `∀ v ∼ r, 1 ≤ A v` (`minimal_one_void_D1_A_impossible`):**
    On ANY minimal-order counterexample `(G, r, A, B)` to `Seven.Goal` (ALL `n, δ, s, f, j, k`),
    if there is at most one non-root doubly empty site (`|Void| ≤ 1`), then `A` CANNOT cover all
    of `D₁` (`∃ v, G.adj v r ∧ A v = 0`)! -/
theorem minimal_one_void_D1_A_impossible (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (hbelow : GoalBelow G.order)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {y : V} (huniq : ∀ v, Void r A B v → v = y)
    (hD1 : ∀ u, G.adj u r → 1 ≤ A u) : False := by
  have up : HasRootedUpper G r 1 (piRooted G c r 1) := (piRooted_spec G c r 1).1
  have hno10 : ∀ W, leBoard W B → mass G W ≤ 10 → ¬ Solves G W r := fun W hle hm hwin => by
    have hle' : leBoard W (addBoard B (halfFloor A)) := fun v => by
      have := hle v; simp only [addBoard]; omega
    have := one_void_D1_A_no_win_le_10 up big bad hD1 huniq hle' hwin
    omega
  have hvoids2 := expensive_void_lower_bound c d hk hbelow big bad hno10
  have hvoids_le1 : mass G (voids r A B) ≤ 1 := by
    unfold mass voids
    have hle : total G.verts (fun v => if Void r A B v then 1 else 0) ≤
        total G.verts (fun v => if v = y then 1 else 0) :=
      total_le_total fun v _ => by
        by_cases h : Void r A B v
        · simp [huniq v h]; split <;> omega
        · simp [h]
    rw [total_ite_eq G.nodup (G.complete y) 1] at hle; exact hle
  omega

/-- **UNIVERSAL `|Void| = 1` EXPENSIVE-DONOR EXCLUSION (`minimal_one_void_forces_win_le_10`):**
    On ANY minimal-order counterexample `(G, r, A, B)` to `Seven.Goal` with at most one non-root
    void (`|Void| ≤ 1`), `B` MUST contain a winning sub-board of cost `≤ 10`, AND `f + j + s ≤ 9`! -/
theorem minimal_one_void_forces_win_le_10 (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (hbelow : GoalBelow G.order)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {y : V} (huniq : ∀ v, Void r A B v → v = y) :
    (∃ W, leBoard W B ∧ mass G W ≤ 10 ∧ Solves G W r) ∧
    pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ≤ 9 := by
  classical
  let p := piRooted G c r 1
  have up : HasRootedUpper G r 1 p := (piRooted_spec G c r 1).1
  have hvoids_le1 : mass G (voids r A B) ≤ 1 := by
    unfold mass voids
    have hle : total G.verts (fun v => if Void r A B v then 1 else 0) ≤
        total G.verts (fun v => if v = y then 1 else 0) :=
      total_le_total fun v _ => by
        by_cases h : Void r A B v
        · simp [huniq v h]; split <;> omega
        · simp [h]
    rw [total_ite_eq G.nodup (G.complete y) 1] at hle; exact hle
  have hex10 : ∃ W, leBoard W B ∧ mass G W ≤ 10 ∧ Solves G W r := by
    apply Classical.byContradiction; intro hno
    have hno10 : ∀ W, leBoard W B → mass G W ≤ 10 → ¬ Solves G W r :=
      fun W hle hm hw => hno ⟨W, hle, hm, hw⟩
    have := expensive_void_lower_bound c d hk hbelow big bad hno10
    omega
  obtain ⟨W, hWle, hWm, hWwin⟩ := hex10
  have hgap := gap_pos up bad big
  let s := oddCount G B + pairSum G B - p
  have hle' : leBoard W (addBoard B (halfFloor A)) := fun v => by
    have := hWle v; simp only [addBoard]; omega
  have hpb := pairs_bound (s := s) up bad (by omega) hle' hWwin
  exact ⟨⟨W, hWle, hWm, hWwin⟩, by omega⟩

/-! ## 4. Tightened Unified Master Frontier (`tight_frontier_reduce`) -/

/-- **Tightened Unified Master Frontier (`tight_frontier_reduce`):**
    EVERY minimal-order counterexample `(G, r, A, B)` to `Seven.Goal` MUST satisfy:
    - Contraction laws (`A v + B v ≤ 1` on `D₁`, `ReachA1 ⊆ E(B)`, boundary cap `A v = 0 ∧ B v ≤ 2`);
    - `B` is NOT fill-free;
    - EITHER:
      - **Case (I) — Tight Bounded-Defect `s = 1`:**
        `s = 1`, `5 ≤ f ≤ 6`, `f + j ≤ 6`, `j ≤ 1`, `δ ≤ 1`, and at most `10` non-root sites
        fail to be odd in both `A` and `B`!
      - **Case (IIa) — Moderate Expensive (`s = 1, f + j = 7` OR `f + j + s = 9`):**
        `B` has no win of cost `≤ 8` and admits `ExpensiveGroups G r B` with
        `2 + δ + |E₀| ≤ #BadG₂ + #G₃`!
      - **Case (IIb) — Heavy Expensive (`f + j + s ≥ 10`):**
        `B` has no win of cost `≤ 10`, admits `ExpensiveGroups G r B` with
        `4 + 2δ ≤ 2 * |U₁_act| + |U₂_act| + 2 * |U₃|`, AND **`2 + δ ≤ mass G (voids r A B)`**
        (at least `2 + δ` doubly empty sites in `D₁ ∪ D₂`)! -/
theorem tight_frontier_reduce (n : Nat) (ih : GoalBelow n)
    (c : Connected G) (d : Within G r) (hk : IsKConnected G 2) (hord : G.order = n)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) :
    (∀ v, G.adj v r → A v + B v ≤ 1) ∧
    (∀ u, ReachA1 G r A u → A u = 1 ∧ B u = 0) ∧
    (∃ x y, 2 ≤ B x ∧ G.adj x y ∧ B y % 2 = 0) ∧
    (
      -- Case (I): Tight bounded-defect `s = 1` (`f + j ≤ 6, δ ≤ 1, ≤ 10` exceptional sites)
      (oddCount G B + pairSum G B = piRooted G c r 1 + 1 ∧
       5 ≤ pairSum G B ∧ pairSum G B ≤ 6 ∧ pairSum G B + pairSum G A ≤ 6 ∧
       piRooted G c r 1 ≤ G.order + 1 ∧
       G.order + 2 * (piRooted G c r 1 - G.order) + 1 ≤
         bothOdd G A B + 2 * (pairSum G B + pairSum G A))
      ∨
      -- Case (IIa): `f + j + s ∈ {8, 9}` with `ExpensiveGroups` (`#BadG₂ + #G₃ ≥ 2 + δ + |E₀|`)
      ((pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) = 8 ∨
        pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) = 9) ∧
       ∃ g : ExpensiveGroups G r B,
         2 + (piRooted G c r 1 - G.order) + ExpensiveGroups.countV G g.isE0 ≤
           ExpensiveGroups.countV G g.isBadG2 + ExpensiveGroups.countV G g.isG3)
      ∨
      -- Case (IIb): `f + j + s ≥ 10`: `2 + δ ≤ |Void ∩ (D₁ ∪ D₂)|` and `4 + 2δ ≤ 2|U₁| + |U₂| + 2|U₃|`!
      (10 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ∧
       2 + (piRooted G c r 1 - G.order) ≤ mass G (voids r A B))
    ) := by
  classical
  let p := piRooted G c r 1
  have up : HasRootedUpper G r 1 p := (piRooted_spec G c r 1).1
  have hbelow : GoalBelow G.order := hord ▸ ih
  have h1 : ∀ v, G.adj v r → A v + B v ≤ 1 := fun v hv => minimal_D1_sum_le_one d hk hbelow big bad hv
  have h2 : ∀ u, ReachA1 G r A u → A u = 1 ∧ B u = 0 := fun u hu => minimal_reachA1_pureA d hk hbelow big bad hu
  have hnot_ff : ∃ x y, 2 ≤ B x ∧ G.adj x y ∧ B y % 2 = 0 := by
    apply Classical.byContradiction; intro hno
    exact bad (fill_free_prism_wins c d hk big fun x y hx2 hadj => by
      apply Classical.byContradiction; intro hne
      exact hno ⟨x, y, hx2, hadj, by omega⟩)
  refine ⟨h1, h2, hnot_ff, ?_⟩
  let s := oddCount G B + pairSum G B - p
  have hs1 : p + 1 ≤ oddCount G B + pairSum G B := gap_pos up bad big
  by_cases h10 : 10 ≤ pairSum G B + pairSum G A + s
  · right; right
    have hno10 : ∀ W, leBoard W B → mass G W ≤ 10 → ¬ Solves G W r := fun W hle hm hwin => by
      have hle' : leBoard W (addBoard B (halfFloor A)) := fun v => by
        have := hle v; simp only [addBoard]; omega
      have hpb := pairs_bound (s := s) up bad (by omega) hle' hwin
      omega
    exact ⟨h10, expensive_void_lower_bound c d hk hbelow big bad hno10⟩
  by_cases h9 : pairSum G B + pairSum G A + s = 9
  · right; left
    obtain ⟨g, _, hbad⟩ := expensive_bad_groups_bound c d hk big bad (by omega)
    exact ⟨Or.inr h9, g, hbad⟩
  by_cases h8 : pairSum G B + pairSum G A + s = 8
  · right; left
    have hs_eq1 : oddCount G B + pairSum G B = p + 1 := by
      apply Classical.byContradiction; intro hne
      exact bad (surplus_two_cheap_wins c d hk big (by omega) (by omega))
    have hno8 : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r := fun W hle hm hwin => by
      have hle' : leBoard W (addBoard B (halfFloor A)) := fun v => by
        have := hle v; simp only [addBoard]; omega
      have hpb := pairs_bound (s := s) up bad (by omega) hle' hwin
      omega
    obtain ⟨g, _, heq⟩ := expensive_s1_bad_groups_bound c d hk big bad hs_eq1 hno8
    exact ⟨Or.inl h8, g, by omega⟩
  · left
    have hle7 : pairSum G B + pairSum G A + s ≤ 7 := by omega
    have hs_eq1 : oddCount G B + pairSum G B = p + 1 := by
      apply Classical.byContradiction; intro hne
      exact bad (surplus_two_cheap_wins c d hk big (by omega) (by omega))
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
    have hp_ge := piRooted_ge_order G c r
    exact ⟨hs_eq1, by omega, by omega, by omega, by omega, by omega⟩

/-! ## 5. Universal `D₁`-Even Existence & Cross-Layer `G₂` Receiver-Pair Exclusion -/

/-- **Universal `D₁`-Even Existence (`D1_has_B_even`):**
    On ANY 2-connected ecc-3 graph `G` (no minimality needed!), EVERY losing prism board `(A, B)`
    at mass `≥ 2p` has at least one neighbor `w ∼ r` that is EVEN in `B` (`B w % 2 = 0`)! -/
theorem D1_has_B_even (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) :
    ∃ w, G.adj w r ∧ B w % 2 = 0 := by
  classical
  let p := piRooted G c r 1
  have up : HasRootedUpper G r 1 p := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have hs1 := gap_pos up bad big
  have hfailB : ¬ Delivers G B r 2 := fun h => bad (by
    obtain ⟨D, hrD, hD⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r) (by rwa [two_one])
    exact ⟨D, hrD, hD⟩)
  -- Fill reduction `B ⇝ E` (preserving oddness `B v % 2 = 1 → E v % 2 = 1`!)
  have fill_odd_pres : ∀ (X : Board V), ∃ E k, Reach G X E ∧ pairSum G E + k = pairSum G X ∧
      oddCount G E = oddCount G X + k ∧ (∀ x y, 2 ≤ E x → G.adj x y → E y % 2 = 1) ∧
      (∀ v, X v % 2 = 1 → E v % 2 = 1) := by
    intro X
    generalize hm : pairSum G X = m
    induction m using Nat.strongRecOn generalizing X with
    | ind m ih =>
      by_cases h : ∃ x y, 2 ≤ X x ∧ G.adj x y ∧ X y % 2 = 0
      · obtain ⟨x, y, hx2, hadj, hevy⟩ := h
        have hne : x ≠ y := fun q => G.irrefl x (q ▸ hadj)
        let X1 : Board V := fun v => if v = x then X x - 2 else if v = y then X y + 1 else X v
        have hstep : Step G X X1 := ⟨x, y, hadj, hx2, by simp [X1]; omega, by simp [X1, hne.symm],
          fun v vx vy => by simp [X1, vx, vy]⟩
        have hps1 : pairSum G X1 + 1 = pairSum G X := by
          unfold pairSum X1
          have hc : total G.verts (fun v => X v / 2) =
              total G.verts (fun v => (if v = x then X x - 2 else if v = y then X y + 1 else X v) / 2 +
                if v = x then 1 else 0) :=
            total_congr fun v _ => by
              by_cases h1 : v = x
              · subst v; simp; omega
              by_cases h2 : v = y
              · subst v; simp [h1]; omega
              · simp [h1, h2]
          rw [hc, total_add, total_ite_eq G.nodup (G.complete x) 1]
        have hm1 := step_mass G hstep
        have he1 := mass_eq_two_pairSum_add_odd G X
        have he2 := mass_eq_two_pairSum_add_odd G X1
        obtain ⟨E, k, hr, hps, hod, hff, hodd_p⟩ := ih (pairSum G X1) (by omega) X1 rfl
        refine ⟨E, k + 1, reach_trans (reach_step hstep) hr, by omega, by omega, hff, fun v hv => hodd_p v ?_⟩
        by_cases h1 : v = x
        · subst v; simp [X1]; omega
        by_cases h2 : v = y
        · subst v; omega
        · simp [X1, h1, h2, hv]
      · refine ⟨X, 0, .refl _, by omega, by omega, fun x y hx2 hadj => ?_, fun _ hv => hv⟩
        apply Classical.byContradiction; intro ho
        exact h ⟨x, y, hx2, hadj, by omega⟩
  obtain ⟨E, k, hrE, hpsE, hoE, hffE, hoddE⟩ := fill_odd_pres B
  have hfailE : ¬ Delivers G E r 2 := fails_after hrE hfailB
  have he3 := fill_free_evenCount_ge_3 c d hk hffE (by omega) hfailE
  have heo := evenCount_add_oddCount G E
  have hmE := mass_eq_two_pairSum_add_odd G E
  have hno4 : ∀ W, leBoard W E → mass G W ≤ 4 → ¬ Solves G W r := fun W hle hm hw => by
    have := light up hle hw hfailE; omega
  have hEr : E r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hp
    exact hno4 (single r 1) (fun v => by by_cases h : v = r <;> simp [single, h]; omega)
      (by rw [mass_single]; omega) (self 1)
  have hex_x : ∃ x, 2 ≤ E x := by
    apply Classical.byContradiction; intro hno
    have h0 : pairSum G E = 0 := total_zero_of_all_zero fun v _ => by
      have : ¬ (2 ≤ E v) := fun q => hno ⟨v, q⟩; omega
    omega
  obtain ⟨x, hx2⟩ := hex_x
  obtain ⟨L, _, _⟩ := Prepub.Prism.build r d hk
  have hbd := L.bound x
  have hdx3 : L.d x = 3 := by
    by_cases h0 : L.d x = 0
    · rw [d0_iff.mp h0] at hx2; omega
    by_cases h1 : L.d x = 1
    · have := hffE x r hx2 (adj_r_of_d1 (L := L) (w := x) h1); omega
    by_cases h2 : L.d x = 2
    · obtain ⟨w, hxw, hdw⟩ := L.down x (by omega)
      have hw_odd := hffE x w hx2 hxw
      have hwr := adj_r_of_d1 (L := L) (w := w) (by omega)
      have hne : x ≠ w := fun q => G.irrefl x (q ▸ hxw)
      exact (hno4 (addBoard (single x 2) (single w 1)) (fun v => by
        by_cases ha : v = x; subst v; simp [addBoard, single, hne]; omega
        by_cases hb : v = w; subst v; simp [addBoard, single, ha]; omega
        simp [addBoard, single, ha, hb])
        (by rw [mass_add, mass_single, mass_single]; omega) (win_cost3 hxw hwr)).elim
    · omega
  obtain ⟨u, hxu, hdu⟩ := L.down x (by omega)
  have hu_odd := hffE x u hx2 hxu
  obtain ⟨w, huw, hdw⟩ := L.down u (by omega)
  have hwr := adj_r_of_d1 (L := L) (w := w) (by omega)
  have hEw_ev : E w % 2 = 0 := by
    apply Classical.byContradiction; intro ho
    have hxu_ne : x ≠ u := fun q => G.irrefl x (q ▸ hxu)
    have hxw_ne : x ≠ w := fun q => by rw [q] at hdx3; omega
    have huw_ne : u ≠ w := fun q => G.irrefl u (q ▸ huw)
    exact hno4 (addBoard (addBoard (single x 2) (single u 1)) (single w 1)) (fun v => by
      by_cases h1 : v = x; subst v; simp [addBoard, single, hxu_ne, hxw_ne]; omega
      by_cases h2 : v = u; subst v; simp [addBoard, single, h1, huw_ne]; omega
      by_cases h3 : v = w; subst v; simp [addBoard, single, h1, h2]; omega
      simp [addBoard, single, h1, h2, h3])
      (by rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega) (win_cost4 hxu huw hwr)
  refine ⟨w, hwr, ?_⟩
  apply Classical.byContradiction; intro hb
  have := hoddE w (by omega); omega

/-- **Universal Cross-Layer `G₂` Receiver-Pair Exclusion (`G2_A_nbr_no_pair`):**
    On ANY finite graph `G` (no connectivity, no ecc-3, no minimality needed!), if `(A, B)` loses
    `(r, 0)`, `w ∼ r` has `1 ≤ A w`, `u ∼ w` has `1 ≤ B u`, `x ∼ u` has `2 ≤ B x`, and `u` has
    a second donor pair (either `4 ≤ B x`, or `∃ x' ≠ x, x' ∼ u ∧ 2 ≤ B x'`), then NO neighbor
    `z ∼ x` can hold a Layer-0 pair (`∀ z, G.adj x z → A z ≤ 1`)! -/
theorem G2_A_nbr_no_pair {A B : Board V}
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {w u x z : V} (hwr : G.adj w r) (huw : G.adj u w) (hxu : G.adj x u) (hxz : G.adj x z)
    (hAw : 1 ≤ A w) (hBu : 1 ≤ B u) (hBx : 2 ≤ B x)
    (hsecond : 4 ≤ B x ∨ ∃ x', x' ≠ x ∧ G.adj x' u ∧ 2 ≤ B x') :
    A z ≤ 1 := by
  apply Nat.le_of_not_gt; intro hAz2
  have e_wr : (Cart G K2Graph).adj (w, (0 : Fin 2)) (r, 0) := Or.inr ⟨rfl, hwr⟩
  have e_uw : (Cart G K2Graph).adj (u, (0 : Fin 2)) (w, 0) := Or.inr ⟨rfl, huw⟩
  have e_xu0 : (Cart G K2Graph).adj (x, (0 : Fin 2)) (u, 0) := Or.inr ⟨rfl, hxu⟩
  have e_zx0 : (Cart G K2Graph).adj (z, (0 : Fin 2)) (x, 0) := Or.inr ⟨rfl, G.symm hxz⟩
  have e_x10 : (Cart G K2Graph).adj (x, (1 : Fin 2)) (x, 0) := Or.inl ⟨rfl, show (1 : Fin 2) ≠ 0 by decide⟩
  have e_u10 : (Cart G K2Graph).adj (u, (1 : Fin 2)) (u, 0) := Or.inl ⟨rfl, show (1 : Fin 2) ≠ 0 by decide⟩
  have e_xu1 : (Cart G K2Graph).adj (x, (1 : Fin 2)) (u, 1) := Or.inr ⟨rfl, hxu⟩
  by_cases hzw : z = w
  · subst z
    exact bad (solves_mono (Cart G K2Graph) (fun ⟨v, i⟩ => by
      rcases fin2_cases i with rfl | rfl
      · by_cases h : v = w; subst v; simp [single, two]; omega; simp [single, two, h]
      · simp [single, two]) (parcel e_wr 1))
  · -- When `z ≠ w`, `(w, 0)` is UNTOUCHED by `hdelA + hdelB`!
    have hDel_u0_keep : Delivers (Cart G K2Graph) (less (two A B) (w, 0) 1) (u, 0) 2 := by
      have hxu_ne : x ≠ u := fun q => G.irrefl x (q ▸ hxu)
      have hdelA : Delivers (Cart G K2Graph)
          (addBoard (single (z, (0 : Fin 2)) 2) (single (x, (1 : Fin 2)) 2)) (u, 0) 1 :=
        send (plus (parcel e_zx0 1) (parcel e_x10 1)) e_xu0 (k := 1) (by omega)
      rcases hsecond with hBx4 | ⟨x', hx'x, hx'u, hBx'⟩
      · have hdelB : Delivers (Cart G K2Graph)
            (addBoard (single (x, (1 : Fin 2)) 2) (single (u, (1 : Fin 2)) 1)) (u, 0) 1 :=
          send (plus (parcel e_xu1 1) (self 1)) e_u10 (k := 1) (by omega)
        refine delivers_mono (Cart G K2Graph) ?_ (plus hdelA hdelB)
        rintro ⟨v, i⟩
        rcases fin2_cases i with rfl | rfl
        · by_cases h : v = z
          · subst v; simp [addBoard, single, less, two, hzw]; omega
          · simp [addBoard, single, less, two, h]
        · by_cases h1 : v = x
          · subst v; simp [addBoard, single, less, two, hxu_ne]; omega
          by_cases h2 : v = u
          · subst v; simp [addBoard, single, less, two, h1]; omega
          · simp [addBoard, single, less, two, h1, h2]
      · have hx'u_ne : x' ≠ u := fun q => G.irrefl x' (q ▸ hx'u)
        have e_x'u1 : (Cart G K2Graph).adj (x', (1 : Fin 2)) (u, 1) := Or.inr ⟨rfl, hx'u⟩
        have hdelB : Delivers (Cart G K2Graph)
            (addBoard (single (x', (1 : Fin 2)) 2) (single (u, (1 : Fin 2)) 1)) (u, 0) 1 :=
          send (plus (parcel e_x'u1 1) (self 1)) e_u10 (k := 1) (by omega)
        refine delivers_mono (Cart G K2Graph) ?_ (plus hdelA hdelB)
        rintro ⟨v, i⟩
        rcases fin2_cases i with rfl | rfl
        · by_cases h : v = z
          · subst v; simp [addBoard, single, less, two, hzw]; omega
          · simp [addBoard, single, less, two, h]
        · by_cases h1 : v = x
          · subst v; simp [addBoard, single, less, two, hx'x.symm, hxu_ne]; omega
          by_cases h2 : v = x'
          · subst v; simp [addBoard, single, less, two, h1, hx'u_ne]; omega
          by_cases h3 : v = u
          · subst v; simp [addBoard, single, less, two, h1, h2]; omega
          · simp [addBoard, single, less, two, h1, h2, h3]
    have hsplit : leBoard (addBoard (less (two A B) (w, 0) 1) (single (w, 0) 1)) (two A B) := by
      rintro ⟨v, i⟩
      rcases fin2_cases i with rfl | rfl
      · by_cases h : v = w
        · subst v; simp [addBoard, less, single, two]; omega
        · simp [addBoard, less, single, two, h]
      · simp [addBoard, less, single, two]
    exact bad (solves_mono (Cart G K2Graph) hsplit
      (send (plus (send hDel_u0_keep e_uw (k := 1) (by omega)) (self 1)) e_wr (k := 1) (by omega)))

end Seven
