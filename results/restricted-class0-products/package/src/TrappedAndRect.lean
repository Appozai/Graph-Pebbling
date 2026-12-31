import PebblingProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset BigOperators PaperT2

namespace PaperT2.Trapped

/-! ### 1. Minimal-counterexample rigidity (Theorem 8(1)–(4)) -/

/-- A root-fixed maximum-support avoider at budget `M` on `G`. -/
def IsMaxSuppAvoider {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (M : ℕ) (D : Cfg V) : Prop :=
  mass D = M ∧ Avoider G D r ∧
  ∀ C : Cfg V, mass C = M → Avoider G C r → (supp C).card ≤ (supp D).card

/-- Pointwise substock relation `A ≤ D`. -/
def Substock {V : Type*} (A D : Cfg V) : Prop := ∀ v, A v ≤ D v

/-- Pointwise difference `D - A`. -/
def cfgSub {V : Type*} (D A : Cfg V) : Cfg V := fun v => D v - A v

/-- Number of vertices where removing `A` completely empties the pile of `D`. -/
def emptiedCount {V : Type*} [Fintype V] (D A : Cfg V) : ℕ :=
  (Finset.univ.filter fun v => 0 < A v ∧ A v = D v).card

lemma reach_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B C : Cfg V} (hBC : Substock B C) :
    ∀ B', Reach G B B' → ∃ C', Reach G C C' ∧ Substock B' C' := by
  intro B' hr
  induction hr with
  | refl => exact ⟨C, reach_refl G C, hBC⟩
  | @tail Bm Bn _ hs ih =>
    obtain ⟨Cm, hCm, hle⟩ := ih
    cases hs with
    | @fire u v hadj hge =>
      have hge' : 2 ≤ Cm u := le_trans hge (hle u)
      refine ⟨move Cm u v, Relation.ReflTransGen.tail hCm (Step.fire hadj hge'), ?_⟩
      intro x
      by_cases hx : x = u
      · subst hx; simp [move]; have := hle x; omega
      · by_cases hy : x = v
        · subst hy; simp [move, hx]; have := hle x; omega
        · simp [move, hx, hy]; exact hle x

lemma avoider_of_substock {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B D : Cfg V} {r : V} (hBD : Substock B D) (hav : Avoider G D r) :
    Avoider G B r := by
  intro ⟨B', hr, hge⟩
  obtain ⟨D', hDr, hle⟩ := reach_mono hBD B' hr
  exact hav ⟨D', hDr, le_trans hge (hle r)⟩

/-- Adding `1` pebble on each vertex of `P ⊆ V \ (R(B) ∪ {r})` preserves avoidance of `r`. -/
lemma add_ones_unreachable_avoider {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B : Cfg V} {r : V} {P : Finset V}
    (hB_av : Avoider G B r)
    (hP_unreach : ∀ v ∈ P, v ∉ reachSet G B)
    (hr_not_P : r ∉ P) :
    Avoider G (fun v => if v ∈ P then 1 else B v) r := by
  classical
  let C' : Cfg V := fun v => if v ∈ P then 1 else B v
  have hB_zero_P : ∀ v ∈ P, B v = 0 := by
    intro v hv
    by_contra hpos
    apply hP_unreach v hv
    rw [mem_reachSet_iff]
    exact ⟨B, reach_refl G B, Nat.pos_of_ne_zero hpos⟩
  have hsim : ∀ C1 C2, ReachFrom G ((P : Set V)ᶜ) C1 C2 →
      ∀ D1, (∀ v ∉ P, D1 v = C1 v) →
      ∃ D2, ReachFrom G ((P : Set V)ᶜ) D1 D2 ∧
        (∀ v ∉ P, D2 v = C2 v) ∧
        (∀ v ∈ P, D2 v + C1 v = D1 v + C2 v) := by
    intro C1 C2 h
    induction h with
    | refl => intro D1 hD1; exact ⟨D1, Relation.ReflTransGen.refl, hD1, fun _ _ => by omega⟩
    | @tail Cm Cn _ hs ih =>
      intro D1 hD1
      obtain ⟨Dm, hDm, hagree, hdiff⟩ := ih D1 hD1
      cases hs with
      | @fire x y hx hadj hge =>
        have hxP : x ∉ P := hx
        have hge' : 2 ≤ Dm x := by rw [hagree x hxP]; exact hge
        refine ⟨move Dm x y, Relation.ReflTransGen.tail hDm (StepFrom.fire hx hadj hge'), ?_, ?_⟩
        · intro v hv
          by_cases hvx : v = x
          · subst hvx; simp [move, hagree v hv]
          · by_cases hvy : v = y
            · subst hvy; simp [move, hvx, hagree v hv]
            · simp [move, hvx, hvy, hagree v hv]
        · intro v hv
          have hne_x : v ≠ x := fun heq => hxP (heq ▸ hv)
          by_cases hvy : v = y
          · subst hvy
            have hd := hdiff v hv
            rw [move_dst Dm hne_x, move_dst Cm hne_x]; omega
          · rw [move_other Dm hne_x hvy, move_other Cm hne_x hvy]; exact hdiff v hv
  have hno_dep : ∀ C0 u, ReachFrom G ((P : Set V)ᶜ) C' C0 → u ∉ ((P : Set V)ᶜ) → C0 u ≤ 1 := by
    intro C0 u hrf hu
    have huP : u ∈ P := by simpa using hu
    obtain ⟨D0, hD0, _, hdiff⟩ := hsim C' C0 hrf B (fun v hv => by simp [C', hv])
    have hBu : B u = 0 := hB_zero_P u huP
    have hD0u : D0 u = 0 := by
      by_contra hpos
      apply hP_unreach u huP
      rw [mem_reachSet_iff]
      exact ⟨D0, reachFrom_to_reach hD0, Nat.pos_of_ne_zero hpos⟩
    have hd := hdiff u huP
    have hC'u : C' u = 1 := by simp [C', huP]
    omega
  intro ⟨Cend, hr, hge⟩
  have hrf := stay_inside_of_no_departure hno_dep Cend hr
  obtain ⟨Dend, hDend, hagree, _⟩ := hsim C' Cend hrf B (fun v hv => by simp [C', hv])
  exact hB_av ⟨Dend, reachFrom_to_reach hDend, by rw [hagree r hr_not_P]; exact hge⟩

/-- **Theorem 8(1) (Global Unreachable-Set Bound).**
    For any root-fixed maximum-support avoider `D` at budget `M`, and any substock `A ≤ D`
    with `emptiedCount D A < |A|` (in particular containing a pile of size ≥ 2),
    the number of vertices unreachable from `D - A` is at most `|A|`. -/
theorem global_unreachable_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {M : ℕ} {D A : Cfg V}
    (hmax : IsMaxSuppAvoider G r M D)
    (hsub : Substock A D)
    (hemp : emptiedCount D A < mass A) :
    (Finset.univ \ reachSet G (cfgSub D A)).card ≤ mass A := by
  classical
  let B := cfgSub D A
  let U := Finset.univ \ reachSet G B
  have hB_av : Avoider G B r := avoider_of_substock (fun v => Nat.sub_le (D v) (A v)) hmax.2.1
  have hr_in_U : r ∈ U := by
    simp only [U, mem_sdiff, mem_univ, true_and, mem_reachSet_iff]
    exact hB_av
  by_contra hbig
  push Not at hbig
  have hsub_card : mass A ≤ (U.erase r).card := by
    rw [Finset.card_erase_of_mem hr_in_U]
    change mass A < U.card at hbig
    omega
  obtain ⟨P, hPU, hPcard⟩ := Finset.exists_subset_card_eq hsub_card
  have hr_not_P : r ∉ P := fun h => (Finset.mem_erase.mp (hPU h)).1 rfl
  have hP_unreach : ∀ v ∈ P, v ∉ reachSet G B :=
    fun v hv => (Finset.mem_sdiff.mp (Finset.erase_subset r U (hPU hv))).2
  let C' : Cfg V := fun v => if v ∈ P then 1 else B v
  have hC'_av : Avoider G C' r := add_ones_unreachable_avoider hB_av hP_unreach hr_not_P
  have hB_zero_P : ∀ v ∈ P, B v = 0 := by
    intro v hv; by_contra hp; apply hP_unreach v hv
    rw [mem_reachSet_iff]
    exact ⟨B, reach_refl G B, Nat.pos_of_ne_zero hp⟩
  have hC'_mass : mass C' = M := by
    have hsplit : mass C' = (∑ v ∈ P, 1) + ∑ v ∈ Finset.univ \ P, B v := by
      simp only [mass, C']
      rw [← Finset.sum_sdiff (Finset.subset_univ P), add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun v hv => by simp [hv]
      · exact Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
    have hB_mass : mass B = ∑ v ∈ Finset.univ \ P, B v := by
      simp only [mass]
      rw [← Finset.sum_sdiff (Finset.subset_univ P)]
      have hz : ∑ v ∈ P, B v = 0 := Finset.sum_eq_zero hB_zero_P
      omega
    have hBA : mass B + mass A = mass D := by
      simp only [mass, B, cfgSub, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hsub v)
    rw [hsplit, Finset.sum_const, smul_eq_mul, mul_one, hPcard, ← hB_mass]
    have := hmax.1; omega
  have hC'_supp : (supp C').card = (supp B).card + mass A := by
    have hdisj : Disjoint P (supp B) := by
      rw [Finset.disjoint_left]
      intro v hvP hvB
      simp only [supp, mem_filter, mem_univ, true_and] at hvB
      rw [hB_zero_P v hvP] at hvB; omega
    have heq : supp C' = P ∪ supp B := by
      ext v
      simp only [supp, mem_filter, mem_univ, true_and, mem_union, C']
      by_cases hv : v ∈ P
      · simp [hv]
      · simp [hv]
    rw [heq, Finset.card_union_of_disjoint hdisj, hPcard]; omega
  have hD_supp : (supp B).card + emptiedCount D A = (supp D).card := by
    have hdisj : Disjoint (supp B) (Finset.univ.filter fun v => 0 < A v ∧ A v = D v) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [supp, B, cfgSub, mem_filter, mem_univ, true_and] at h1 h2
      omega
    have heq : supp D = supp B ∪ (Finset.univ.filter fun v => 0 < A v ∧ A v = D v) := by
      ext v
      simp only [supp, B, cfgSub, mem_filter, mem_univ, true_and, mem_union]
      have := hsub v
      omega
    rw [heq, Finset.card_union_of_disjoint hdisj]; rfl
  have hle := hmax.2.2 C' hC'_mass hC'_av
  omega

/-- **Theorem 8(2) (Single-Pebble Pile Drop).**
    Removing one pebble from any pile of size ≥ 2 in a maximum-support avoider
    leaves every vertex except `r` individually reachable. -/
theorem pile_drop_reaches_all_nonroot {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r x : V} {M : ℕ} {D : Cfg V}
    (hmax : IsMaxSuppAvoider G r M D) (hpile : 2 ≤ D x) :
    reachSet G (cfgSub D (single x)) = Finset.univ.erase r := by
  have hsub : Substock (single x) D := fun v => by
    simp only [single]; split_ifs with h
    · subst h; omega
    · exact Nat.zero_le _
  have hmassA : mass (single x) = 1 := by simp [mass, single]
  have hemp : emptiedCount D (single x) = 0 := by
    rw [emptiedCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    simp only [single]
    split_ifs with h
    · subst h; omega
    · omega
  have hcard : (Finset.univ \ reachSet G (cfgSub D (single x))).card ≤ 1 := by
    have := global_unreachable_bound hmax hsub (by omega)
    omega
  have hr_out : r ∉ reachSet G (cfgSub D (single x)) := by
    rw [mem_reachSet_iff]
    exact avoider_of_substock (fun v => Nat.sub_le (D v) (single x v)) hmax.2.1
  have hr_in : r ∈ Finset.univ \ reachSet G (cfgSub D (single x)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr_out⟩
  ext v
  simp only [mem_erase, mem_univ, and_true]
  constructor
  · intro hv heq; subst heq; exact hr_out hv
  · intro hne
    by_contra hv_out
    have hv_in : v ∈ Finset.univ \ reachSet G (cfgSub D (single x)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_out⟩
    have h2 : 2 ≤ (Finset.univ \ reachSet G (cfgSub D (single x))).card := by
      have : ({r, v} : Finset V) ⊆ Finset.univ \ reachSet G (cfgSub D (single x)) := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      calc 2 = ({r, v} : Finset V).card := by simp [hne.symm]
        _ ≤ _ := Finset.card_le_card this
    omega

/-- **Theorem 8(3) (Sub-Pile Hole-Reachability Lower Bound — arithmetic identity).**
    When `M = n + Δ`, total excess is `h + 1 + Δ`, and Theorem 8(1) gives
    `|H ∩ R(B_Q)| ≥ exc_D(Q) - Δ`. -/
theorem subpile_hole_reach_lb_arith {Δ h excTotal excQ hReach : ℕ}
    (hex : excTotal = h + 1 + Δ)
    (hQ : excQ ≤ excTotal)
    (hd1 : 1 + h - hReach ≤ excTotal - excQ)
    (hH : hReach ≤ h) :
    excQ ≤ hReach + Δ := by
  omega

/-- **Edge-Criticality in an Edge-Minimal Counterexample.**
    If `(G, H)` violates Graham's inequality and deleting a non-bridge `e` preserves `π(G)`,
    then `(G - e, H)` is also a counterexample (contradicting edge-minimality). -/
theorem edge_critical_strict {piG piGe piH piProd piProdDel : ℕ}
    (hmonoG : piG ≤ piGe)
    (hmonoProd : piProd ≤ piProdDel)
    (hce : piG * piH < piProd)
    (hmin : piGe = piG → piProdDel ≤ piGe * piH) :
    piG < piGe := by
  by_contra h
  have heq : piGe = piG := by omega
  have := hmin heq
  rw [heq] at this
  omega

/-- **Theorem 8(4) (Geodesic-Interval Pile Cap — arithmetic core).**
    Given `|L_{≥j}| ≥ 2^d - 2^j + 1` and the reserve-trigger cap (`|L_{≥j}| ≤ k` when `D(z) ≥ k = 2^d - 2^j`),
    we must have `D(z) ≤ 2^d - 2^j - 1`. -/
theorem geodesic_interval_pile_cap_arith {d j Dz Lsize : ℕ}
    (hL : 2 ^ d - 2 ^ j + 1 ≤ Lsize)
    (hA1 : 2 ^ d - 2 ^ j ≤ Dz → Lsize ≤ 2 ^ d - 2 ^ j) :
    Dz ≤ 2 ^ d - 2 ^ j - 1 := by
  by_contra h
  have hge : 2 ^ d - 2 ^ j ≤ Dz := by omega
  have := hA1 hge
  omega

/-! ### 2. All-order Class-0 axis-avoiding factor-rectangle closure -/

/-- **All-order Class-0 zero-target-fibre closure (core theorem).**
    Let `D` be trapped in `G □ H` such that `N_X[D]` avoids the target row `V(G) × {b}`.
    Then for every vertex `u ∈ V(G)`, `(u, b) ∉ R_X(C)`. Combined with a Class-0 slice
    partition giving `|C| ≤ ∑_u |Z_u|` and `{u} × R_H(Z_u) ⊆ R_X(C)`, every column stock
    `Z_u` avoids `b` and satisfies `|Z_u| ≤ |R_H(Z_u)| + β`, yielding
    `|C| ≤ |R_X(C)| + |V(G)| · β ≤ |N_X[D]| + |V(G)| · β`. -/
theorem trapped_zero_target_row_bound {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (b : W) (β : ℕ)
    (D : Finset (V × W)) (C : Cfg (V × W))
    (hH : IsRootedPebblingBound H b (Fintype.card W + β))
    (htrap : IsTrapped (cartProd G H) D C)
    (havoid : ∀ u : V, (u, b) ∉ closedNhd (cartProd G H) D)
    (Z : V → Cfg W)
    (hC_le_sumZ : mass C ≤ ∑ u : V, mass (Z u))
    (hcol_reach : ∀ u : V, ∀ v ∈ reachSet H (Z u), (u, v) ∈ reachSet (cartProd G H) C) :
    mass C ≤ (closedNhd (cartProd G H) D).card + Fintype.card V * β := by
  have hRsub : reachSet (cartProd G H) C ⊆ closedNhd (cartProd G H) D :=
    trapped_reachSet_subset_closedNhd htrap
  have hZ_avoid : ∀ u : V, Avoider H (Z u) b := by
    intro u hsol
    have hb_in : b ∈ reachSet H (Z u) := by
      rw [mem_reachSet_iff]; exact hsol
    exact havoid u (hRsub (hcol_reach u b hb_in))
  have hZ_bound : ∀ u : V, mass (Z u) ≤ (reachSet H (Z u)).card + β :=
    fun u => mass_le_reachSet_add_surplus hH (hZ_avoid u)
  let U : Finset (V × W) := Finset.univ.biUnion fun u : V => ({u} : Finset V) ×ˢ reachSet H (Z u)
  have hU_sub : U ⊆ reachSet (cartProd G H) C := by
    intro ⟨u, v⟩ h
    simp only [U, mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at h
    obtain ⟨u', heq, hv⟩ := h
    rw [← heq] at hv
    exact hcol_reach u v hv
  have hU_card : U.card = ∑ u : V, (reachSet H (Z u)).card := by
    simp only [U]
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ => by simp
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  calc mass C ≤ ∑ u : V, mass (Z u) := hC_le_sumZ
    _ ≤ ∑ u : V, ((reachSet H (Z u)).card + β) := Finset.sum_le_sum fun u _ => hZ_bound u
    _ = (∑ u : V, (reachSet H (Z u)).card) + Fintype.card V * β := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ]
    _ = U.card + Fintype.card V * β := by rw [← hU_card]
    _ ≤ (reachSet (cartProd G H) C).card + Fintype.card V * β :=
        Nat.add_le_add_right (Finset.card_le_card hU_sub) _
    _ ≤ (closedNhd (cartProd G H) D).card + Fintype.card V * β :=
        Nat.add_le_add_right (Finset.card_le_card hRsub) _

/-- **All-order Class-0 axis-avoiding factor-rectangle corollary.**
    For `D = V(G) × A` with `b ∉ N_H[A]`, the axis-avoidance condition holds automatically,
    giving `|C| ≤ |N_X[D]|` when `(H, b)` is Class 0 (`β = 0`), and `|C| ≤ |N_X[D]| + |V(G)| · β`
    in general. -/
theorem factor_rect_axis_avoiding_bound {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (b : W) (A : Finset W) (C : Cfg (V × W))
    (hH0 : IsRootedClass0 H b)
    (hb_out : b ∉ closedNhd H A)
    (htrap : IsTrapped (cartProd G H) (Finset.univ ×ˢ A) C)
    (Z : V → Cfg W)
    (hC_le_sumZ : mass C ≤ ∑ u : V, mass (Z u))
    (hcol_reach : ∀ u : V, ∀ v ∈ reachSet H (Z u), (u, v) ∈ reachSet (cartProd G H) C) :
    mass C ≤ (closedNhd (cartProd G H) (Finset.univ ×ˢ A)).card := by
  have hH : IsRootedPebblingBound H b (Fintype.card W + 0) := by
    simpa [IsRootedClass0] using hH0
  have havoid : ∀ u : V, (u, b) ∉ closedNhd (cartProd G H) (Finset.univ ×ˢ A) := by
    intro u hmem
    rw [closedNhd_factor_rect] at hmem
    simp only [mem_product, mem_univ, true_and] at hmem
    exact hb_out hmem
  have := trapped_zero_target_row_bound G H b 0 (Finset.univ ×ˢ A) C hH htrap havoid Z hC_le_sumZ hcol_reach
  simpa using this

/-! ### 3. Universal `r`-quad sharpness on stars `K_{1, 3r+1}` -/

/-- Star graph `K_{1, m}` with hub `0 : Fin (m + 1)` and leaves `1..m`. -/
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Sharp leaf-adjusted potential `Φ(C) = C(0) + ∑_{i≠0} (C(i)/2 + (C(i) - 3))` on `K_{1, m}`. -/
def starQuadPot {m : ℕ} (C : Cfg (Fin (m + 1))) : ℕ :=
  C 0 + ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (C i / 2 + (C i - 3))

lemma starQuadPot_step_le {m : ℕ} {C C' : Cfg (Fin (m + 1))}
    (hs : Step (starGraph m) C C') :
    starQuadPot C' ≤ starQuadPot C := by
  cases hs with
  | @fire u v hadj hge =>
    rcases hadj with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · subst hu
      have hv_mem : v ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
        Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
      have h0 : move C 0 v 0 = C 0 - 2 := move_src C 0 v
      simp only [starQuadPot, h0]
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ (fun i => C i / 2 + (C i - 3)) hv_mem]
      have hrest : ∑ x ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase v,
          (move C 0 v x / 2 + (move C 0 v x - 3)) =
          ∑ x ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase v, (C x / 2 + (C x - 3)) :=
        Finset.sum_congr rfl fun x hx => by
          rw [move_other C (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            (Finset.mem_erase.mp hx).1]
      rw [hrest, move_dst C hv]; omega
    · subst hv
      have hu_mem : u ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
        Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
      have h0 : move C u 0 0 = C 0 + 1 := move_dst C hu.symm
      simp only [starQuadPot, h0]
      rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ (fun i => C i / 2 + (C i - 3)) hu_mem]
      have hrest : ∑ x ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase u,
          (move C u 0 x / 2 + (move C u 0 x - 3)) =
          ∑ x ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase u, (C x / 2 + (C x - 3)) :=
        Finset.sum_congr rfl fun x hx => by
          rw [move_other C (Finset.mem_erase.mp hx).1
            (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
      rw [hrest, move_src C u 0]; omega

lemma starQuadPot_reach_le {m : ℕ} {C C' : Cfg (Fin (m + 1))}
    (hr : Reach (starGraph m) C C') :
    starQuadPot C' ≤ starQuadPot C := by
  induction hr with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans (starQuadPot_step_le hs) ih

/-- **Exact sharpness of `6r + 2` on `K_{1, 3r+1}`.**
    With 1 pebble at the hub and 3 pebbles at each of the `3r + 1` leaves,
    the excess is `6r + 2`, yet no legal sequence can produce `r + 1` simultaneous quads:
    `∑_v ⌊C'(v)/4⌋ ≤ r` for every reachable state `C'`. -/
theorem star_sharpness_exact_r_quads {r : ℕ} :
    let m := 3 * r + 1
    let C0 : Cfg (Fin (m + 1)) := fun i => if i = 0 then 1 else 3
    mass C0 = m + 1 + (6 * r + 2) ∧
    ∀ C' : Cfg (Fin (m + 1)), Reach (starGraph m) C0 C' →
      ∑ v : Fin (m + 1), (C' v / 4) ≤ r := by
  intro m C0
  have hsum_leaves : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), C0 i = 3 * m := by
    calc ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), C0 i
        = ∑ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), 3 :=
          Finset.sum_congr rfl fun i hi => by simp [C0, (Finset.mem_erase.mp hi).1]
      _ = 3 * m := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
  have hinit_pot : starQuadPot C0 = 3 * r + 2 := by
    simp only [starQuadPot]
    have hl : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (C0 i / 2 + (C0 i - 3)) = m := by
      calc ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (C0 i / 2 + (C0 i - 3))
          = ∑ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), 1 :=
            Finset.sum_congr rfl fun i hi => by simp [C0, (Finset.mem_erase.mp hi).1]
        _ = m := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]; omega
    rw [hl]; simp [C0, m]; ring
  refine ⟨?_, ?_⟩
  · simp only [mass]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), hsum_leaves]
    simp [C0, m]; ring
  · intro C' hr
    have hpot : starQuadPot C' ≤ 3 * r + 2 := by
      rw [← hinit_pot]; exact starQuadPot_reach_le hr
    have h3 : 3 * ∑ v : Fin (m + 1), (C' v / 4) ≤ starQuadPot C' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), Nat.mul_add]
      simp only [starQuadPot]
      apply Nat.add_le_add
      · omega
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by omega
    omega

/-- Arithmetic summary of the universal `r`-quad bound `min(6r + 2, 4r + 2ℓ - 2)`. -/
theorem r_quad_min_bound_mono {r ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (ℓ ≤ r + 2 → 4 * r + 2 * ℓ - 2 ≤ 6 * r + 2) ∧
    (r + 2 ≤ ℓ → 6 * r + 2 ≤ 4 * r + 2 * ℓ - 2) := by
  constructor <;> intro h <;> omega

end PaperT2.Trapped
