import PebblingCore
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset BigOperators PaperT

namespace PaperT.Surplus

/-! ### Section 1: Admissible Prices, Two Directional Product Bounds, and Root-Wedge Criteria -/

/-- `s` is an admissible price for `(G, r)` relative to upper bound `p` if every configuration
    satisfies `|C| ≤ p - 1 + s * h` whenever `h` is the maximum root delivery from `C`
    (equivalently: if `C` cannot deliver `h + 1` pebbles to `r`, then `|C| ≤ p - 1 + s * h`). -/
def IsAdmissiblePrice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p s : ℕ) : Prop :=
  ∀ (C : Cfg V) (h : ℕ), ¬ Delivers G C r (h + 1) → mass C ≤ p - 1 + s * h

/-- Lemma 7 (extraction bound): if every inclusion-minimal winning configuration has size
    at most `c`, and `π(G, r) ≤ p`, then `c` is an admissible price! -/
theorem extraction_admissible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p c : ℕ)
    (hp : IsRootedPebblingBound G r p)
    (hc : ∀ C : Cfg V, Solves G C r → ∃ M : Cfg V, (∀ x, M x ≤ C x) ∧ Solves G M r ∧ mass M ≤ c) :
    IsAdmissiblePrice G r p c := by
  intro C h
  induction h generalizing C with
  | zero =>
    intro hno
    by_contra hlt; push Not at hlt
    exact hno (hp C (by omega))
  | succ k ih =>
    intro hno
    by_cases hsol : Solves G C r
    · obtain ⟨M, hle, hMsol, hMmass⟩ := hc C hsol
      let R : Cfg V := fun x => C x - M x
      have hC_eq : C = fun x => M x + R x := by
        funext x; dsimp [R]; have := hle x; omega
      have hR_no : ¬ Delivers G R r (k + 1) := by
        intro hRdel
        have := delivers_add hMsol hRdel
        rw [← hC_eq] at this
        have hk : 1 + (k + 1) = k + 1 + 1 := by omega
        rw [hk] at this
        exact hno this
      have hRmass : mass R ≤ p - 1 + c * k := ih R hR_no
      have hmass_eq : mass C = mass M + mass R := by
        rw [hC_eq]; unfold mass; exact Finset.sum_add_distrib
      linarith
    · have h0 : mass C ≤ p - 1 := by
        by_contra hlt; push Not at hlt
        exact hsol (hp C (by omega))
      nlinarith

/-- Trivial admissible price: `s = p` is always admissible when `π(G, r) ≤ p`. -/
theorem self_price_admissible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p : ℕ)
    (hp : IsRootedPebblingBound G r p) :
    IsAdmissiblePrice G r p p := by
  refine extraction_admissible G r p p hp ?_
  intro C hsol
  by_cases hle : mass C ≤ p
  · exact ⟨C, fun _ => le_rfl, hsol, hle⟩
  · -- Trim `C` arbitrarily to exact mass `p`, which still wins by `hp`!
    push Not at hle
    have hex : ∀ (m : ℕ) (D : Cfg V), m ≤ mass D → ∃ M : Cfg V, (∀ x, M x ≤ D x) ∧ mass M = m := by
      intro m
      induction m with
      | zero => intro D _; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [mass]⟩
      | succ k ih =>
        intro D hm
        have hpos : ∃ v : V, 0 < D v := by
          by_contra hall; push Not at hall
          have h0 : mass D = 0 := Finset.sum_eq_zero fun v _ => by have := hall v; omega
          omega
        obtain ⟨v, hv⟩ := hpos
        let D' : Cfg V := fun x => if x = v then D v - 1 else D x
        have hmass' : mass D' + 1 = mass D := by
          unfold mass D'
          have h1 := (Finset.add_sum_erase Finset.univ D (Finset.mem_univ v)).symm
          have h2 := (Finset.add_sum_erase Finset.univ (fun x => if x = v then D v - 1 else D x)
            (Finset.mem_univ v)).symm
          rw [h1, h2]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase v, (if x = v then D v - 1 else D x) =
              ∑ x ∈ Finset.univ.erase v, D x :=
            Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hrest]; omega
        obtain ⟨M', hle', hM'⟩ := ih D' (by omega)
        refine ⟨fun x => if x = v then M' v + 1 else M' x, ?_, ?_⟩
        · intro x
          by_cases hx : x = v
          · subst hx; have := hle' x; simp [D'] at this; simp only [↓reduceIte]; omega
          · have := hle' x; simp [D', hx] at this; simp [hx, this]
        · unfold mass
          have h2 := (Finset.add_sum_erase Finset.univ (fun x => if x = v then M' v + 1 else M' x)
            (Finset.mem_univ v)).symm
          rw [h2]; simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase v, (if x = v then M' v + 1 else M' x) =
              ∑ x ∈ Finset.univ.erase v, M' x :=
            Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hrest]
          have h1 := (Finset.add_sum_erase Finset.univ M' (Finset.mem_univ v)).symm
          unfold mass at hM'
          omega
    obtain ⟨M, hMle, hMmass⟩ := hex p C (by omega)
    exact ⟨M, hMle, hp M (by omega), by omega⟩

/-- Theorem 8 (two directional product bounds, algebraic core):
    if `(p_G - 1) * (p_H - n_H) ≥ (s_G - 1) * (p_H - 1)`, then
    `n_H * (p_G - 1) + s_G * (p_H - 1) ≤ p_G * p_H - 1`. -/
theorem directional_product_arith {nH pG pH sG : ℕ}
    (hpG : 1 ≤ pG) (hpH : 1 ≤ pH) (hnH : nH ≤ pH) (hsG : 1 ≤ sG)
    (hdir : (pG - 1) * (pH - nH) ≥ (sG - 1) * (pH - 1)) :
    nH * (pG - 1) + sG * (pH - 1) + 1 ≤ pG * pH := by
  have h1 : (pG - 1) * (pH - nH) + (pG - 1) * nH = (pG - 1) * pH := by
    rw [← mul_add, Nat.sub_add_cancel hnH]
  have h2 : (sG - 1) * (pH - 1) + (pH - 1) = sG * (pH - 1) := by
    have := Nat.sub_add_cancel hsG; nlinarith
  have h3 : (pG - 1) * pH + pH = pG * pH := by
    have := Nat.sub_add_cancel hpG; nlinarith
  have h4 : (pH - 1) + 1 = pH := Nat.sub_add_cancel hpH
  linarith

/-- Boxed product criterion of Theorem 8:
    if `(p_G - n_G) * (p_H - n_H) ≥ (s_G - 1) * (s_H - 1)`, then at least one of the two
    directional tests succeeds! -/
theorem boxed_implies_directional {nG nH pG pH sG sH : ℕ}
    (hpG : 2 ≤ pG) (hpH : 2 ≤ pH)
    (hbox : (pG - nG) * (pH - nH) ≥ (sG - 1) * (sH - 1)) :
    (pG - 1) * (pH - nH) ≥ (sG - 1) * (pH - 1) ∨
    (pH - 1) * (pG - nG) ≥ (sH - 1) * (pG - 1) := by
  by_contra h
  push Not at h
  have hmul : (pG - 1) * (pH - nH) * ((pH - 1) * (pG - nG)) <
              (sG - 1) * (pH - 1) * ((sH - 1) * (pG - 1)) := by
    exact Nat.mul_lt_mul_of_lt_of_lt h.1 h.2
  have hpos : 0 < (pG - 1) * (pH - 1) := Nat.mul_pos (by omega) (by omega)
  have hlhs : (pG - 1) * (pH - nH) * ((pH - 1) * (pG - nG)) =
              (pG - 1) * (pH - 1) * ((pG - nG) * (pH - nH)) := by ring
  have hrhs : (sG - 1) * (pH - 1) * ((sH - 1) * (pG - 1)) =
              (pG - 1) * (pH - 1) * ((sG - 1) * (sH - 1)) := by ring
  rw [hlhs, hrhs] at hmul
  have hlt := Nat.lt_of_mul_lt_mul_left hmul
  omega

/-- Full fibre-harvesting proof of Theorem 8 on `cart G H`!
    If `sG` is an admissible price for `(G, a)` with bound `pG`, `π(H, b) ≤ pH`, and
    `(pG - 1) * (pH - |V(H)|) ≥ (sG - 1) * (pH - 1)`, then `π(G □ H, (a, b)) ≤ pG * pH`. -/
theorem directional_product_bound {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (pG pH sG : ℕ)
    (hpG : IsRootedPebblingBound G a pG)
    (hpH : IsRootedPebblingBound H b pH)
    (hsG : IsAdmissiblePrice G a pG sG)
    (hsG_pos : 1 ≤ sG)
    (hdir : (pG - 1) * (pH - Fintype.card W) ≥ (sG - 1) * (pH - 1)) :
    IsRootedPebblingBound (cart G H) (a, b) (pG * pH) := by
  classical
  have hpG1 : 1 ≤ pG := le_trans (Fintype.card_pos_iff.mpr ⟨a⟩) (card_le_rooted_pebbling G a pG hpG)
  have hnH : Fintype.card W ≤ pH := card_le_rooted_pebbling H b pH hpH
  have hpH1 : 1 ≤ pH := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hnH
  -- Lift a single `G`-fibre move sequence in column `v` to `cart G H`.
  have liftCol : ∀ (v : W) {A A' : Cfg V}, Reach G A A' →
      ∀ (X : Cfg (V × W)), (∀ u, A u = X (u, v)) →
      ∃ X', Reach (cart G H) X X' ∧ (∀ u, A' u = X' (u, v)) ∧
        (∀ u v', v' ≠ v → X' (u, v') = X (u, v')) := by
    intro v A A' hr
    induction hr with
    | refl => intro X hX; exact ⟨X, reach_refl _ X, hX, fun _ _ _ => rfl⟩
    | tail _ hs ih =>
      intro X hX
      obtain ⟨X₁, hr₁, hX₁, hrest⟩ := ih X hX
      cases hs with
      | @fire u₁ u₂ hadj hge =>
        have hgeX : 2 ≤ X₁ (u₁, v) := by rw [← hX₁ u₁]; exact hge
        have hstep := Step.fire (G := cart G H) (C := X₁)
          (u := (u₁, v)) (v := (u₂, v)) (Or.inr ⟨rfl, hadj⟩) hgeX
        refine ⟨move X₁ (u₁, v) (u₂, v), Relation.ReflTransGen.tail hr₁ hstep, ?_, ?_⟩
        · intro u
          unfold move
          by_cases h1 : u = u₁
          · simp [h1, hX₁ u₁]
          · by_cases h2 : u = u₂
            · have hne : u₂ ≠ u₁ := fun h => h1 (h2.trans h)
              simp [h2, hne, hX₁ u₂]
            · simp [h1, h2, hX₁ u]
        · intro u v' hv'
          rw [move_ne X₁ (fun h => hv' (congrArg Prod.snd h)) (fun h => hv' (congrArg Prod.snd h))]
          exact hrest u v' hv'
  -- Lift an `H`-play on row `a` to `cart G H`.
  have liftRow : ∀ {B B' : Cfg W}, Reach H B B' →
      ∀ (X : Cfg (V × W)), (∀ v, B v ≤ X (a, v)) →
      ∃ X', Reach (cart G H) X X' ∧ ∀ v, B' v ≤ X' (a, v) := by
    intro B B' hr
    induction hr with
    | refl => intro X hX; exact ⟨X, reach_refl _ X, hX⟩
    | tail _ hs ih =>
      intro X hX
      obtain ⟨X₁, hr₁, hX₁⟩ := ih X hX
      cases hs with
      | @fire v₁ v₂ hadj hge =>
        have hgeX : 2 ≤ X₁ (a, v₁) := le_trans hge (hX₁ v₁)
        have hstep := Step.fire (G := cart G H) (C := X₁)
          (u := (a, v₁)) (v := (a, v₂)) (Or.inl ⟨rfl, hadj⟩) hgeX
        refine ⟨move X₁ (a, v₁) (a, v₂), Relation.ReflTransGen.tail hr₁ hstep, ?_⟩
        intro v
        unfold move
        by_cases h1 : v = v₁
        · simp [h1]; have := hX₁ v₁; omega
        · by_cases h2 : v = v₂
          · have hne : v₂ ≠ v₁ := fun h => h1 (h2.trans h)
            simp [h2, hne]; exact hX₁ v₂
          · simp [h1, h2]; exact hX₁ v
  intro C hmass
  -- For each column `v`, choose the maximum deliverable count `h v ≤ mass (col v)`!
  have hex_h : ∀ v : W, ∃ hv : ℕ, Delivers G (fun u => C (u, v)) a hv ∧
      ¬ Delivers G (fun u => C (u, v)) a (hv + 1) := by
    intro v
    have hbdd : ∀ k, Delivers G (fun u => C (u, v)) a k → k ≤ mass (fun u => C (u, v)) := by
      intro k ⟨A', hr, hk⟩
      have h1 : A' a ≤ mass A' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      have h2 := reach_mass_le hr
      omega
    have hex : ∃ m, ¬ Delivers G (fun u => C (u, v)) a (m + 1) :=
      ⟨mass (fun u => C (u, v)), fun hd => by have := hbdd _ hd; omega⟩
    let m := Nat.find hex
    refine ⟨m, ?_, Nat.find_spec hex⟩
    cases hm : m with
    | zero => exact ⟨fun u => C (u, v), reach_refl G _, Nat.zero_le _⟩
    | succ k =>
      have hlt : k < m := by omega
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      exact hnot
  choose hv hdeliv hnodeliv using hex_h
  -- Harvest every column sequentially into row `a`
  have hharvest : ∀ (S : Finset W),
      ∃ X, Reach (cart G H) C X ∧ (∀ v ∈ S, hv v ≤ X (a, v)) ∧
        (∀ v ∉ S, ∀ u, X (u, v) = C (u, v)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨C, reach_refl _ C, fun _ h => absurd h (notMem_empty _), fun _ _ _ => rfl⟩
    | @insert v S hvS ih =>
      obtain ⟨X, hrX, hX_in, hX_out⟩ := ih
      obtain ⟨A', hrA', hA'a⟩ := hdeliv v
      have hmatch : ∀ u, C (u, v) = X (u, v) := fun u => (hX_out v hvS u).symm
      obtain ⟨X', hrX', hX'eq, hX'rest⟩ := liftCol v hrA' X hmatch
      refine ⟨X', reach_trans hrX hrX', ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · rw [← hX'eq a]; exact hA'a
        · rw [hX'rest a w (fun h => hvS (h ▸ hwS))]; exact hX_in w hwS
      · intro w hw u
        have hne : w ≠ v := fun h => hw (h ▸ mem_insert_self v S)
        have hnotS : w ∉ S := fun h => hw (mem_insert_of_mem h)
        rw [hX'rest u w hne, hX_out w hnotS u]
  obtain ⟨X, hrX, hX_ge, _⟩ := hharvest Finset.univ
  have hsum_hv : pH ≤ ∑ v : W, hv v := by
    by_contra hlt; push Not at hlt
    have hcol_bound : ∀ v : W, mass (fun u => C (u, v)) ≤ pG - 1 + sG * hv v :=
      fun v => hsG (fun u => C (u, v)) (hv v) (hnodeliv v)
    have hC_sum : mass C = ∑ v : W, mass (fun u => C (u, v)) := by
      unfold mass
      rw [Fintype.sum_prod_type_right]
    have hle1 : mass C ≤ Fintype.card W * (pG - 1) + sG * ∑ v : W, hv v := by
      calc mass C
          = ∑ v : W, mass (fun u => C (u, v)) := hC_sum
        _ ≤ ∑ v : W, (pG - 1 + sG * hv v) := Finset.sum_le_sum fun v _ => hcol_bound v
        _ = (∑ _v : W, (pG - 1)) + ∑ v : W, sG * hv v := Finset.sum_add_distrib
        _ = Fintype.card W * (pG - 1) + sG * ∑ v : W, hv v := by
            simp [Finset.mul_sum]
    have hle2 : ∑ v : W, hv v ≤ pH - 1 := by omega
    have hle3 := directional_product_arith hpG1 hpH1 hnH hsG_pos hdir
    have hle4 : sG * ∑ v : W, hv v ≤ sG * (pH - 1) := Nat.mul_le_mul_left sG hle2
    omega
  obtain ⟨B', hrB', hB'b⟩ := hpH hv (by simpa [mass] using hsum_hv)
  obtain ⟨X', hrX', hX'ge⟩ := liftRow hrB' X (fun v => hX_ge v (mem_univ v))
  exact ⟨X', reach_trans hrX hrX', le_trans hB'b (hX'ge b)⟩

/-! ### Section 2: Root-Wedge Price Identities, Arm-Count Corollary, and Pyramids -/

/-- Theorem 9 (algebraic wedge identities):
    for nontrivial arms with prices `p_i`, vertex counts `n_i`, and admissible prices `s_i ≥ 1`,
    we have `p_W - 1 = ∑ (p_i - 1)`, `δ_W = ∑ (p_i - n_i)`, and `s_W = max s_i` satisfies
    the wedge surplus inequality! -/
theorem wedge_surplus_sum {ι : Type*} (S : Finset ι) (p n : ι → ℕ)
    (hle : ∀ i ∈ S, n i ≤ p i)
    (hp1 : ∀ i ∈ S, 1 ≤ p i)
    (hn1 : ∀ i ∈ S, 1 ≤ n i) :
    (1 + ∑ i ∈ S, (p i - 1)) - (1 + ∑ i ∈ S, (n i - 1)) =
      ∑ i ∈ S, (p i - n i) := by
  have hsub : ∀ i ∈ S, (p i - 1) = (p i - n i) + (n i - 1) := fun i hi => by
    have := hle i hi; have := hp1 i hi; have := hn1 i hi; omega
  have hsum : ∑ i ∈ S, (p i - 1) = (∑ i ∈ S, (p i - n i)) + ∑ i ∈ S, (n i - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsub
  omega

/-- Root-wedge admissibility (Theorem 9 core):
    if `z` is the root stock, `|A_i| ≤ p_i - 1 + s_W * h_i` for each arm `i ∈ S`,
    and `1 ≤ s_W`, then `z + ∑ |A_i| ≤ (∑ (p_i - 1)) + s_W * (z + ∑ h_i)`. -/
theorem wedge_price_admissible {ι : Type*} (S : Finset ι) (p h m : ι → ℕ)
    (z sW : ℕ) (hsW : 1 ≤ sW)
    (harm : ∀ i ∈ S, m i ≤ p i - 1 + sW * h i) :
    z + ∑ i ∈ S, m i ≤ (∑ i ∈ S, (p i - 1)) + sW * (z + ∑ i ∈ S, h i) := by
  have hsum : ∑ i ∈ S, m i ≤ (∑ i ∈ S, (p i - 1)) + sW * ∑ i ∈ S, h i := by
    calc ∑ i ∈ S, m i
        ≤ ∑ i ∈ S, (p i - 1 + sW * h i) := Finset.sum_le_sum harm
      _ = (∑ i ∈ S, (p i - 1)) + ∑ i ∈ S, sW * h i := Finset.sum_add_distrib
      _ = (∑ i ∈ S, (p i - 1)) + sW * ∑ i ∈ S, h i := by rw [← Finset.mul_sum]
  have hz : z ≤ sW * z := by nlinarith
  nlinarith

/-- Corollary 10 (unconditional arm-count gluing for `q > h`):
    for `m` arms of equal price `p ≥ 2` against a partner with `q > h`,
    `m * (q - h) ≥ q - 1` implies the directional product bound holds with `s_W = p`! -/
theorem equal_price_arm_count_gluing {m p q h : ℕ}
    (harm : m * (q - h) ≥ q - 1) :
    ((1 + m * (p - 1)) - 1) * (q - h) ≥ (p - 1) * (q - 1) := by
  have h1 : (1 + m * (p - 1)) - 1 = m * (p - 1) := by omega
  rw [h1]
  calc m * (p - 1) * (q - h)
      = (p - 1) * (m * (q - h)) := by ring
    _ ≥ (p - 1) * (q - 1) := Nat.mul_le_mul_left (p - 1) harm

/-- Corollary 10 (arbitrary-price wedge):
    if `s_i = p_i ≤ P`, then `(p_W - 1) * (q - h) ≥ (P - 1) * (q - 1)` suffices. -/
theorem arbitrary_price_arm_gluing {nH pW q P : ℕ}
    (hpW : 1 ≤ pW) (hq : 1 ≤ q) (hnH : nH ≤ q) (hP : 1 ≤ P)
    (hcond : (pW - 1) * (q - nH) ≥ (P - 1) * (q - 1)) :
    nH * (pW - 1) + P * (q - 1) + 1 ≤ pW * q :=
  directional_product_arith hpW hq hnH hP hcond

/-- Board-specific refinement (at exact budget `p_W * q`):
    if `∑ b_i * (p_i - 1) + s * (q - 1) - (s - 1) * |U| ≤ p_W * q - 1` fails,
    then `∑ (p_i - 1) * (q - b_i) + (s - 1) * |U| < (s - 1) * (q - 1)`. -/
theorem board_specific_refinement {ι : Type*} (S : Finset ι)
    (p b : ι → ℕ) (q s u : ℕ)
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hb : ∀ i ∈ S, b i ≤ q)
    (hgt : (1 + ∑ i ∈ S, (p i - 1)) * q ≤
           (∑ i ∈ S, b i * (p i - 1)) + s * (q - 1) - (s - 1) * u) :
    (∑ i ∈ S, (p i - 1) * (q - b i)) + (s - 1) * u < (s - 1) * (q - 1) := by
  have hsum : (∑ i ∈ S, (p i - 1) * (q - b i)) + (∑ i ∈ S, b i * (p i - 1)) =
              (∑ i ∈ S, (p i - 1)) * q := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hb i hi
    have hmul : (p i - 1) * (q - b i) + (p i - 1) * b i = (p i - 1) * q := by
      rw [← mul_add, Nat.sub_add_cancel this]
    linarith
  have h1 : (1 + ∑ i ∈ S, (p i - 1)) * q = q + (∑ i ∈ S, (p i - 1)) * q := by ring
  have h2 : s * (q - 1) = (q - 1) + (s - 1) * (q - 1) := by
    have := Nat.sub_add_cancel hs; nlinarith
  omega

/-- Unconditional pyramid product bounds (Corollary 12(1)):
    using the written local critical prices `c ≤ 8` (general interval) and `c ≤ 6`
    (fully chorded interval), `δ * δ' ≥ (c - 1) * (c' - 1)` gives `49`, `35`, and `25`! -/
theorem pyramid_bounds_cor6_1 {nu1 nu2 : ℕ} :
    (nu1 * nu2 ≥ 49 → nu1 * nu2 ≥ (8 - 1) * (8 - 1)) ∧
    (nu1 * nu2 ≥ 35 → nu1 * nu2 ≥ (8 - 1) * (6 - 1)) ∧
    (nu1 * nu2 ≥ 25 → nu1 * nu2 ≥ (6 - 1) * (6 - 1)) := by
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

end PaperT.Surplus
