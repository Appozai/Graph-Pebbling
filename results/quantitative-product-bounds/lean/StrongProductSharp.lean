import StrongDomination
import OrderComplete
import PrismPrice
import CartesianRatio
import PrismThreeBound

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE GraphPebbling.PaperF
open Prepub Prepub.StrongDom ThreeOrder

namespace Prepub.StrongSharp

set_option maxHeartbeats 2000000

/-!
# Sharp Universal Strong-Product Theorems via Star Compression + Affine Envelopes

Combines `StrongDomination.strong_star_affine_bound` (universal Ore star-forest diagonal
compression for ARBITRARY connected `G`) with three sharp affine `t`-pebbling envelopes on `H`:
1. **`ThreeOrder.order_bound` (`diam(H) ≤ 3`, NO 2-connectivity, slope `a = 8`, `q₀ = 3|H|/2 + 2`):**
   - `4 * π(G ⊠ H) ≤ 5 * |G| * |H| + 32 * π(G) - 28` (asymptotic ratio **`5/4 = 1.25`**!)
   - **EXACT Graham** `π(G ⊠ H) ≤ π(G) * π(H)` whenever `5 * |H| + 32 ≤ 4 * π(H)` (sharpening
     `GateCoverSharp`'s `3|H| ≤ π(H)` to `1.25|H| + 8` and eliminating ALL diameter assumptions on `G`!)
   - **`< 3/2`** whenever `32 ≤ π(H)`, **`< 7/4`** whenever `16 ≤ π(H)`, and unconditional
     **`< 39/20`** for ALL nonempty connected `G, H` with `Short G ∨ Short H` (via `Cart ⊆ Strong`).
2. **`Prepub.Prism.many_price` (2-connected `H` with rooted `ecc_H(s) ≤ 3`, slope `a = 11`):**
   - Asymptotic ratio **`3/2`** and **`< 7/4`** whenever `36 ≤ π(H, s)` (even when BOTH `G, H` are Class 0!).
   - **EXACT Graham** `π(G ⊠ H, (r, s)) ≤ π(G, r) * π(H, s)` whenever `2 * |H| ≤ π(H, s) + 2`
     and `|H| + 20 ≤ π(H, s)`, for EVERY connected `G` of arbitrary diameter.
3. **`Prepub.Cartesian.four` (`Shared H`, slope `a = 4`):**
   - **EXACT Graham** `π(G ⊠ H) ≤ π(G) * π(H)` whenever `|H| + 6 ≤ π(H)` for EVERY connected `G`.
   - Linear excess `π(G ⊠ H) ≤ π(G) * π(H) + 3 * (π(G) - 1)` for ALL `Shared H` (even Class 0).
-/

section Helpers

variable {V W : Type} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
/-- Every Cartesian-product step is a valid Strong-product step (`Cart G H ⊆ Strong G H`). -/
theorem cart_step_strong {G : Graph V} {H : Graph W} {C1 C2 : Board (V × W)}
    (hst : Step (Cart G H) C1 C2) : Step (Strong G H) C1 C2 := by
  obtain ⟨u, v, hadj, h2, ha, hb, ho⟩ := hst
  exact ⟨u, v, .inl hadj, h2, ha, hb, ho⟩

omit [DecidableEq V] [DecidableEq W] in
theorem cart_reach_strong {G : Graph V} {H : Graph W} {C1 C2 : Board (V × W)}
    (hrc : Reach (Cart G H) C1 C2) : Reach (Strong G H) C1 C2 := by
  induction hrc with
  | refl => exact .refl _
  | tail _ hst ih => exact .tail ih (cart_step_strong hst)

theorem strong_piRooted_le_cart {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (p : V × W) (t : Nat) :
    piRooted (Strong G H) (sc hG hH) p t ≤ piRooted (Cart G H) (Cart_connected hG hH) p t := by
  apply piRooted_le_of_upper
  intro C hC
  obtain ⟨F, hrc, hFp⟩ := (piRooted_spec (Cart G H) (Cart_connected hG hH) p t).1 C hC
  exact ⟨F, cart_reach_strong hrc, hFp⟩

theorem strong_piK_le_cart {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (t : Nat) :
    piK (Strong G H) (sc hG hH) t ≤ piK (Cart G H) (Cart_connected hG hH) t := by
  apply piK_le_of_upper
  intro p C hC
  obtain ⟨F, hrc, hFp⟩ := (piK_spec (Cart G H) (Cart_connected hG hH) t).1 p C hC
  exact ⟨F, cart_reach_strong hrc, hFp⟩

private theorem two_star_split' {g c h q : Nat} (hcg : c ≤ g) (h2c : 2 * c ≤ g)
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

private theorem strong_rooted_le_of_order_one' {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hord : G.order < 2) (r : V) (s : W) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 := by
  have h1 := Prepub.Diagonal.commute hG hH r s 1
  have h2 := GateRow.trivial hH hG hord s r
  have hp1 : 1 ≤ piRooted G hG r 1 :=
    Nat.le_trans (List.length_pos_of_mem (G.complete r)) (piRooted_ge_order G hG r)
  have hmul : piRooted H hH s 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 :=
    Nat.le_mul_of_pos_left _ hp1
  omega

private theorem strong_piK_comm {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (t : Nat) :
    piK (Strong G H) (sc hG hH) t ≤ piK (Strong H G) (sc hH hG) t := by
  apply piK_le_of_upper
  rintro ⟨r, s⟩ C hC
  have h1 := Prepub.Diagonal.commute hG hH r s t
  have h2 := piRooted_le_piK (Strong H G) (sc hH hG) (s, r) t
  exact (piRooted_spec (Strong G H) (sc hG hH) (r, s) t).1 C (Nat.le_trans (Nat.le_trans h1 h2) hC)

end Helpers

/-! ### Part 1: Diameter-3 Partner `H` (`Short H`, NO 2-Connectivity, ARBITRARY `G`) -/

section DiamThreeStrong

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- **Universal Diameter-3 Strong-Product `5/4` Bound (Rooted):**
    For EVERY connected `G` (`2 ≤ |G|`, ARBITRARY diameter!) and EVERY connected `H` with `diam(H) ≤ 3`
    (NO 2-connectivity required):
    `4 * π(G ⊠ H, (r, s)) ≤ 5 * |G| * |H| + 32 * π(G, r) - 28`. -/
theorem diam_three_strong_product_5_4_rooted {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hordG : 2 ≤ G.order) (hshort : Short H)
    (r : V) (s : W) :
    4 * piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      5 * (G.order * H.order) + 32 * piRooted G hG r 1 - 28 := by
  obtain ⟨f, hf, hgam⟩ := exists_dominating_forest hG hordG
  have hordH : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
  have hp1 : 1 ≤ piRooted G hG r 1 :=
    Nat.le_trans (by omega : 1 ≤ G.order) (piRooted_ge_order G hG r)
  let q0 : Nat := 3 * H.order / 2 + 2
  have haff : ∀ n, piRooted H hH s (n + 1) ≤ q0 + 8 * n := by
    intro n
    have h := rooted_order_bound hH hshort s (t := n + 1) (by omega)
    dsimp only [q0]; omega
  have hbd := strong_star_affine_bound hG hH r s hf (q0 := q0) (a := 8) (by dsimp only [q0]; omega)
    (by decide) haff
  have hsplit := two_star_split' (centers_le_order G f) hgam hordH (by dsimp only [q0]; omega : H.order ≤ q0)
  have h2q : 2 * (G.order * (q0 + H.order - 2)) ≤ 5 * (G.order * H.order) := by
    have h1 : 2 * (q0 + H.order - 2) ≤ 5 * H.order := by dsimp only [q0]; omega
    have h2 := Nat.mul_le_mul_left G.order h1
    have hL : 2 * (G.order * (q0 + H.order - 2)) = G.order * (2 * (q0 + H.order - 2)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 G.order, Nat.mul_assoc]
    have hR : 5 * (G.order * H.order) = G.order * (5 * H.order) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 5 G.order, Nat.mul_assoc]
    rw [hL, hR]; exact h2
  have h4 := Nat.mul_le_mul_left 4 hbd
  omega

/-- **Universal Diameter-3 Strong-Product `5/4` Bound (Global):**
    For EVERY connected `G` (`2 ≤ |G|`, ARBITRARY diameter!) and EVERY connected `H` with `diam(H) ≤ 3`:
    `4 * π(G ⊠ H) ≤ 5 * |G| * |H| + 32 * π(G) - 28`. -/
theorem diam_three_strong_product_5_4_global {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hordG : 2 ≤ G.order) (hshort : Short H) :
    4 * piK (Strong G H) (sc hG hH) 1 ≤
      5 * (G.order * H.order) + 32 * piK G hG 1 - 28 := by
  by_cases hz : piK (Strong G H) (sc hG hH) 1 = 0
  · rw [hz]; exact Nat.zero_le _
  · obtain ⟨⟨r, s⟩, C, hm, hfail⟩ := (piK_spec (Strong G H) (sc hG hH) 1).2 (by omega)
    have hlt := piRooted_gt_of_fail (Strong G H) (sc hG hH) (r, s) 1 hfail
    have hrt := diam_three_strong_product_5_4_rooted hG hH hordG hshort r s
    have hpr := piRooted_le_piK G hG r 1
    omega

/-- **Exact Strong-Product Graham for Diameter-3 Partner (`5|H| + 32 ≤ 4π(H, s)`, Rooted):**
    For EVERY connected `G` (ALL orders, ARBITRARY diameter!) and EVERY connected `H` with
    `diam(H) ≤ 3` and `5 * |H| + 32 ≤ 4 * π(H, s)`, **EXACT Graham** holds! -/
theorem diam_three_strong_product_exact_5_4_rooted {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hshort : Short H) (r : V) (s : W)
    (hsl : 5 * H.order + 32 ≤ 4 * piRooted H hH s 1) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 := by
  by_cases hordG : 2 ≤ G.order
  · have h54 := diam_three_strong_product_5_4_rooted hG hH hordG hshort r s
    have hgp := piRooted_ge_order G hG r
    have h1 : 5 * (G.order * H.order) ≤ piRooted G hG r 1 * (5 * H.order) := by
      have := Nat.mul_le_mul_right (5 * H.order) hgp
      rw [← Nat.mul_assoc, Nat.mul_comm 5 G.order, Nat.mul_assoc]; exact this
    have h2 : piRooted G hG r 1 * (5 * H.order) + 32 * piRooted G hG r 1 ≤
        4 * (piRooted G hG r 1 * piRooted H hH s 1) := by
      have := Nat.mul_le_mul_left (piRooted G hG r 1) hsl
      rw [Nat.mul_add, Nat.mul_comm (piRooted G hG r 1) 32, Nat.mul_left_comm (piRooted G hG r 1) 4] at this
      exact this
    omega
  · exact strong_rooted_le_of_order_one' hG hH (by omega) r s

/-- **Exact Strong-Product Graham for Diameter-3 Partner (`5|H| + 32 ≤ 4π(H)`, Global):**
    For EVERY connected `G` (ALL orders, ARBITRARY diameter!) and EVERY connected `H` with
    `diam(H) ≤ 3` and `5 * |H| + 32 ≤ 4 * π(H)`, **EXACT Graham** `π(G ⊠ H) ≤ π(G) * π(H)` holds! -/
theorem diam_three_strong_product_exact_5_4_global {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hshort : Short H)
    (hsl : 5 * H.order + 32 ≤ 4 * piK H hH 1) :
    piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 := by
  by_cases hordG : 2 ≤ G.order
  · by_cases hz : piK (Strong G H) (sc hG hH) 1 = 0
    · rw [hz]; exact Nat.zero_le _
    · obtain ⟨⟨r, s⟩, C, hm, hfail⟩ := (piK_spec (Strong G H) (sc hG hH) 1).2 (by omega)
      have hlt := piRooted_gt_of_fail (Strong G H) (sc hG hH) (r, s) 1 hfail
      have h54 := diam_three_strong_product_5_4_rooted hG hH hordG hshort r s
      have hgp : G.order ≤ piK G hG 1 :=
        Nat.le_trans (piRooted_ge_order G hG r) (piRooted_le_piK G hG r 1)
      have hpr := piRooted_le_piK G hG r 1
      have h1 : 5 * (G.order * H.order) ≤ piK G hG 1 * (5 * H.order) := by
        have := Nat.mul_le_mul_right (5 * H.order) hgp
        rw [← Nat.mul_assoc, Nat.mul_comm 5 G.order, Nat.mul_assoc]; exact this
      have h2 : piK G hG 1 * (5 * H.order) + 32 * piK G hG 1 ≤
          4 * (piK G hG 1 * piK H hH 1) := by
        have := Nat.mul_le_mul_left (piK G hG 1) hsl
        rw [Nat.mul_add, Nat.mul_comm (piK G hG 1) 32, Nat.mul_left_comm (piK G hG 1) 4] at this
        exact this
      omega
  · apply piK_le_of_upper
    rintro ⟨r, s⟩ C hm
    apply (piRooted_spec (Strong G H) (sc hG hH) (r, s) 1).1 C
    exact Nat.le_trans (Nat.le_trans (strong_rooted_le_of_order_one' hG hH (by omega) r s)
      (Nat.mul_le_mul (piRooted_le_piK G hG r 1) (piRooted_le_piK H hH s 1))) hm

/-- **Universal Diameter-3 Strong-Product `< 3/2` Theorem (`32 ≤ π(H)`):**
    For EVERY connected `G` (ARBITRARY diameter!) and EVERY connected `H` with `diam(H) ≤ 3`
    and `32 ≤ π(H)` (in particular `32 ≤ |H|`), `2 * π(G ⊠ H) < 3 * π(G) * π(H)`. -/
theorem diam_three_strong_product_3_2 {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hshort : Short H) (r0 : V) (s0 : W)
    (hbig : 32 ≤ piK H hH 1) :
    2 * piK (Strong G H) (sc hG hH) 1 < 3 * (piK G hG 1 * piK H hH 1) := by
  have hPpos : 1 ≤ piK G hG 1 :=
    Nat.le_trans (List.length_pos_of_mem (G.complete r0))
      (Nat.le_trans (piRooted_ge_order G hG r0) (piRooted_le_piK G hG r0 1))
  have hQpos : 1 ≤ piK H hH 1 := by omega
  have hPQ : 1 ≤ piK G hG 1 * piK H hH 1 := Nat.mul_pos hPpos hQpos
  by_cases hordG : 2 ≤ G.order
  · have h54 := diam_three_strong_product_5_4_global hG hH hordG hshort
    have hgp : G.order ≤ piK G hG 1 :=
      Nat.le_trans (piRooted_ge_order G hG r0) (piRooted_le_piK G hG r0 1)
    have hhq : H.order ≤ piK H hH 1 :=
      Nat.le_trans (piRooted_ge_order H hH s0) (piRooted_le_piK H hH s0 1)
    have h1 : G.order * H.order ≤ piK G hG 1 * piK H hH 1 := Nat.mul_le_mul hgp hhq
    have h2 : 32 * piK G hG 1 ≤ piK G hG 1 * piK H hH 1 := by
      rw [Nat.mul_comm 32]; exact Nat.mul_le_mul_left _ hbig
    omega
  · have hle : piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 := by
      apply piK_le_of_upper; rintro ⟨r, s⟩ C hm
      apply (piRooted_spec (Strong G H) (sc hG hH) (r, s) 1).1 C
      exact Nat.le_trans (Nat.le_trans (strong_rooted_le_of_order_one' hG hH (by omega) r s)
        (Nat.mul_le_mul (piRooted_le_piK G hG r 1) (piRooted_le_piK H hH s 1))) hm
    omega

/-- **Universal Diameter-3 Strong-Product `< 7/4` Theorem (`16 ≤ π(H)`):**
    For EVERY connected `G` (ARBITRARY diameter!) and EVERY connected `H` with `diam(H) ≤ 3`
    and `16 ≤ π(H)` (in particular `16 ≤ |H|`), `4 * π(G ⊠ H) < 7 * π(G) * π(H)`. -/
theorem diam_three_strong_product_7_4 {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hshort : Short H) (r0 : V) (s0 : W)
    (hbig : 16 ≤ piK H hH 1) :
    4 * piK (Strong G H) (sc hG hH) 1 < 7 * (piK G hG 1 * piK H hH 1) := by
  have hPpos : 1 ≤ piK G hG 1 :=
    Nat.le_trans (List.length_pos_of_mem (G.complete r0))
      (Nat.le_trans (piRooted_ge_order G hG r0) (piRooted_le_piK G hG r0 1))
  have hQpos : 1 ≤ piK H hH 1 := by omega
  have hPQ : 1 ≤ piK G hG 1 * piK H hH 1 := Nat.mul_pos hPpos hQpos
  by_cases hordG : 2 ≤ G.order
  · have h54 := diam_three_strong_product_5_4_global hG hH hordG hshort
    have hgp : G.order ≤ piK G hG 1 :=
      Nat.le_trans (piRooted_ge_order G hG r0) (piRooted_le_piK G hG r0 1)
    have hhq : H.order ≤ piK H hH 1 :=
      Nat.le_trans (piRooted_ge_order H hH s0) (piRooted_le_piK H hH s0 1)
    have h1 : G.order * H.order ≤ piK G hG 1 * piK H hH 1 := Nat.mul_le_mul hgp hhq
    have h2 : 32 * piK G hG 1 ≤ 2 * (piK G hG 1 * piK H hH 1) := by
      have := Nat.mul_le_mul_left (piK G hG 1) (show 32 ≤ 2 * piK H hH 1 by omega)
      rw [Nat.mul_comm (piK G hG 1) 32, ← Nat.mul_assoc,
          Nat.mul_comm (piK G hG 1) 2, Nat.mul_assoc] at this
      exact this
    omega
  · have hle : piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 := by
      apply piK_le_of_upper; rintro ⟨r, s⟩ C hm
      apply (piRooted_spec (Strong G H) (sc hG hH) (r, s) 1).1 C
      exact Nat.le_trans (Nat.le_trans (strong_rooted_le_of_order_one' hG hH (by omega) r s)
        (Nat.mul_le_mul (piRooted_le_piK G hG r 1) (piRooted_le_piK H hH s 1))) hm
    omega

/-- **Unconditional Diameter-3 Strong-Product `< 39/20` Theorem (ZERO Size Bound!):**
    For ALL nonempty connected `G, H` with `Short G ∨ Short H` (NO 2-connectivity, NO size bound,
    ARBITRARY diameter on the other factor!), `20 * π(G ⊠ H) < 39 * π(G) * π(H)`. -/
theorem diam_three_strong_product_uniform_39_20 {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (x : V) (y : W)
    (hshort : Short G ∨ Short H) :
    20 * piK (Strong G H) (sc hG hH) 1 < 39 * (piK G hG 1 * piK H hH 1) := by
  rcases hshort with hSG | hSH
  · have h1 := strong_piK_le_cart hG hH 1
    have h2 := PrismRatio.uniform_ratio hG hH hSG x y
    omega
  · have h1 := strong_piK_comm hG hH 1
    have h2 := strong_piK_le_cart hH hG 1
    have h3 := PrismRatio.uniform_ratio hH hG hSH y x
    rw [Nat.mul_comm (piK H hH 1) (piK G hG 1)] at h3
    omega

end DiamThreeStrong

/-! ### Part 2: Rooted `ecc_H(s) ≤ 3`, 2-Connected Partner `H` (ARBITRARY `G`) -/

section EccThreeTwoConnStrong

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- **Universal Rooted `ecc_H(s) ≤ 3`, 2-Connected Strong-Product Bound:**
    For EVERY connected `G` (`2 ≤ |G|`, ARBITRARY diameter!) and EVERY 2-connected `H` with
    rooted `ecc_H(s) ≤ 3` (`Prepub.Far.Within H s`):
    `2 * π(G ⊠ H, (r, s)) ≤ 22 * π(G, r) + |G| * (max π(H, s) (2|H| - 2) + |H| - 2) - 20`. -/
theorem ecc_three_two_conn_strong_rooted {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hordG : 2 ≤ G.order)
    (r : V) (s : W) (hnear : Prepub.Prism.Within H s) (h2conn : IsKConnected H 2) :
    2 * piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      22 * piRooted G hG r 1 +
        G.order * (max (piRooted H hH s 1) (2 * H.order - 2) + H.order - 2) - 20 := by
  obtain ⟨f, hf, hgam⟩ := exists_dominating_forest hG hordG
  have hordH : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
  have hq_ge : H.order ≤ piRooted H hH s 1 := piRooted_ge_order H hH s
  have hp1 : 1 ≤ piRooted G hG r 1 :=
    Nat.le_trans (by omega : 1 ≤ G.order) (piRooted_ge_order G hG r)
  let q0 : Nat := max (piRooted H hH s 1) (2 * H.order - 2)
  have haff : ∀ n, piRooted H hH s (n + 1) ≤ q0 + 11 * n := by
    intro n
    have h := Prepub.Prism.many_price hH hnear h2conn n
    dsimp only [q0]; omega
  have hbd := strong_star_affine_bound hG hH r s hf (q0 := q0) (a := 11)
    (by dsimp only [q0]; omega) (by decide) haff
  have hsplit := two_star_split' (centers_le_order G f) hgam hordH
    (by dsimp only [q0]; omega : H.order ≤ q0)
  dsimp only [q0] at hbd hsplit
  have h2 := Nat.mul_le_mul_left 2 hbd
  omega

/-- **Exact Strong-Product Graham for 2-Connected `ecc_H(s) ≤ 3` Partner (ARBITRARY `G`!):**
    If `H` is 2-connected with rooted `ecc_H(s) ≤ 3`, `2 * |H| ≤ π(H, s) + 2`, and
    `|H| + 20 ≤ π(H, s)` (e.g., `2 * |H| ≤ π(H, s)` and `20 ≤ |H|`), then **EXACT Graham**
    `π(G ⊠ H, (r, s)) ≤ π(G, r) * π(H, s)` holds for **EVERY** connected `G`! -/
theorem ecc_three_two_conn_strong_exact {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    (hnear : Prepub.Prism.Within H s) (h2conn : IsKConnected H 2)
    (h2h : 2 * H.order ≤ piRooted H hH s 1 + 2)
    (hsl : H.order + 20 ≤ piRooted H hH s 1) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 := by
  by_cases hordG : 2 ≤ G.order
  · have hbd := ecc_three_two_conn_strong_rooted hG hH hordG r s hnear h2conn
    have hmax : max (piRooted H hH s 1) (2 * H.order - 2) = piRooted H hH s 1 := by omega
    rw [hmax] at hbd
    have hgp := piRooted_ge_order G hG r
    have h1 : G.order * (piRooted H hH s 1 + H.order - 2) ≤
        piRooted G hG r 1 * (piRooted H hH s 1 + H.order - 2) :=
      Nat.mul_le_mul_right _ hgp
    have h2 : 22 * piRooted G hG r 1 + piRooted G hG r 1 * (piRooted H hH s 1 + H.order - 2) ≤
        2 * (piRooted G hG r 1 * piRooted H hH s 1) := by
      have h3 : 22 + (piRooted H hH s 1 + H.order - 2) ≤ 2 * piRooted H hH s 1 := by omega
      have h4 := Nat.mul_le_mul_left (piRooted G hG r 1) h3
      rw [Nat.mul_add, Nat.mul_comm (piRooted G hG r 1) 22, ← Nat.mul_assoc,
          Nat.mul_comm (piRooted G hG r 1) 2, Nat.mul_assoc] at h4
      exact h4
    omega
  · exact strong_rooted_le_of_order_one' hG hH (by omega) r s

/-- **Universal `< 7/4` (Asymptotic `3/2`) Even When BOTH `G, H` Are Class 0!**
    For EVERY connected `G` (ARBITRARY diameter!) and EVERY 2-connected `H` with rooted
    `ecc_H(s) ≤ 3` and `36 ≤ π(H, s)` (in particular `36 ≤ |H|`),
    `4 * π(G ⊠ H, (r, s)) < 7 * π(G, r) * π(H, s)`. -/
theorem ecc_three_two_conn_strong_7_4 {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    (hnear : Prepub.Prism.Within H s) (h2conn : IsKConnected H 2)
    (hbig : 36 ≤ piRooted H hH s 1) :
    4 * piRooted (Strong G H) (sc hG hH) (r, s) 1 <
      7 * (piRooted G hG r 1 * piRooted H hH s 1) := by
  have hp1 : 1 ≤ piRooted G hG r 1 :=
    Nat.le_trans (List.length_pos_of_mem (G.complete r)) (piRooted_ge_order G hG r)
  have hpq : 1 ≤ piRooted G hG r 1 * piRooted H hH s 1 := Nat.mul_pos hp1 (by omega)
  by_cases hordG : 2 ≤ G.order
  · have hbd := ecc_three_two_conn_strong_rooted hG hH hordG r s hnear h2conn
    have hgp := piRooted_ge_order G hG r
    have hhq := piRooted_ge_order H hH s
    have hordH : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
    have hq0 : max (piRooted H hH s 1) (2 * H.order - 2) + H.order - 2 ≤ 3 * piRooted H hH s 1 - 4 := by
      omega
    have h1 : G.order * (max (piRooted H hH s 1) (2 * H.order - 2) + H.order - 2) ≤
        piRooted G hG r 1 * (3 * piRooted H hH s 1 - 4) :=
      Nat.le_trans (Nat.mul_le_mul_left G.order hq0) (Nat.mul_le_mul_right _ hgp)
    have h2 : 2 * (22 * piRooted G hG r 1 + piRooted G hG r 1 * (3 * piRooted H hH s 1 - 4)) ≤
        7 * (piRooted G hG r 1 * piRooted H hH s 1) := by
      have h3 : 2 * (22 + (3 * piRooted H hH s 1 - 4)) ≤ 7 * piRooted H hH s 1 := by omega
      have h4 := Nat.mul_le_mul_left (piRooted G hG r 1) h3
      have hL : piRooted G hG r 1 * (2 * (22 + (3 * piRooted H hH s 1 - 4))) =
          2 * (22 * piRooted G hG r 1 + piRooted G hG r 1 * (3 * piRooted H hH s 1 - 4)) := by
        rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_comm (piRooted G hG r 1) 22]
      have hR : piRooted G hG r 1 * (7 * piRooted H hH s 1) =
          7 * (piRooted G hG r 1 * piRooted H hH s 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (piRooted G hG r 1) 7, Nat.mul_assoc]
      rw [← hL, ← hR]; exact h4
    omega
  · have h1 := strong_rooted_le_of_order_one' hG hH (by omega) r s
    omega

end EccThreeTwoConnStrong

/-! ### Part 3: `Shared H` Partner (`CartesianRatio.four`, slope `a = 4`, ARBITRARY `G`) -/

section SharedStrong

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- **Exact Strong-Product Graham for `Shared H` with Additive Slack (`|H| + 6 ≤ π(H)`):**
    For EVERY connected `G` (ARBITRARY diameter!) and EVERY `Shared H` (`2 ≤ |H|`) with
    `|H| + 6 ≤ π(H)`, **EXACT Graham** `π(G ⊠ H) ≤ π(G) * π(H)` holds! -/
theorem strong_shared_exact {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hordH : 2 ≤ H.order) (hsh : Shared H)
    (hsl : H.order + 6 ≤ piK H hH 1) :
    piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 :=
  strong_global_exact_of_affine_slack hG hH (a := 4) (by decide)
    (Prepub.Cartesian.four H hH hordH hsh) (by omega)

/-- **Linear-Excess Strong-Product Bound for ALL `Shared H` (Even Class 0!):**
    For EVERY connected `G` (ARBITRARY diameter!) and EVERY `Shared H` (`2 ≤ |H|`):
    `π(G ⊠ H) ≤ π(G) * π(H) + 3 * (π(G) - 1)`. -/
theorem strong_shared_linear {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) (hordH : 2 ≤ H.order) (hsh : Shared H) :
    piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 + 3 * (piK G hG 1 - 1) := by
  by_cases hordG : 2 ≤ G.order
  · apply piK_le_of_upper
    rintro ⟨r, s⟩ C hm
    apply (piRooted_spec (Strong G H) (sc hG hH) (r, s) 1).1 C
    apply Nat.le_trans _ hm
    obtain ⟨f, hf, hgam⟩ := exists_dominating_forest hG hordG
    have hhq : H.order ≤ piK H hH 1 :=
      Nat.le_trans (piRooted_ge_order H hH s) (piRooted_le_piK H hH s 1)
    have haff : ∀ n, piRooted H hH s (n + 1) ≤ piK H hH 1 + 4 * n :=
      fun n => Nat.le_trans (piRooted_le_piK H hH s (n + 1)) (Prepub.Cartesian.four H hH hordH hsh n)
    have hbd := strong_star_affine_bound hG hH r s hf (by omega) (by decide) haff
    have hsplit := two_star_split' (centers_le_order G f) hgam (by omega) hhq
    have hpr := piRooted_le_piK G hG r 1
    have hgp : G.order ≤ piK G hG 1 := Nat.le_trans (piRooted_ge_order G hG r) hpr
    have h1 : G.order * (piK H hH 1 + H.order - 2) ≤ piK G hG 1 * (2 * piK H hH 1 - 2) :=
      Nat.le_trans (Nat.mul_le_mul_left G.order (by omega)) (Nat.mul_le_mul_right _ hgp)
    have h2 : piK G hG 1 * (2 * piK H hH 1 - 2) + 2 * piK G hG 1 =
        2 * (piK G hG 1 * piK H hH 1) := by
      have hsub : 2 * piK H hH 1 - 2 + 2 = 2 * piK H hH 1 := by omega
      have := congrArg (piK G hG 1 * ·) hsub
      rw [Nat.mul_add, Nat.mul_comm (piK G hG 1) 2, ← Nat.mul_assoc,
          Nat.mul_comm (piK G hG 1) 2, Nat.mul_assoc] at this
      exact this
    have h2bd := Nat.mul_le_mul_left 2 hbd
    omega
  · have hle : piK (Strong G H) (sc hG hH) 1 ≤ piK G hG 1 * piK H hH 1 := by
      apply piK_le_of_upper; rintro ⟨r, s⟩ C hm
      apply (piRooted_spec (Strong G H) (sc hG hH) (r, s) 1).1 C
      exact Nat.le_trans (Nat.le_trans (strong_rooted_le_of_order_one' hG hH (by omega) r s)
        (Nat.mul_le_mul (piRooted_le_piK G hG r 1) (piRooted_le_piK H hH s 1))) hm
    omega

end SharedStrong

end Prepub.StrongSharp
