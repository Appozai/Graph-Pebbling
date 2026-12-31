import PebblingProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset BigOperators PaperT2

namespace PaperT2.DepthTwo

/-! ### 1. Depth-two connectivity sufficiency: κ ≥ 105 and κ ≥ 58 (Theorem 19) -/

/-- Exact discrete maximum for Theorem 19: `max_{1 ≤ p ≤ 6} (7(6 - p) + 7p(7 - p)) = 105`. -/
theorem depth2_conn_const_105 (p : ℕ) (hp1 : 1 ≤ p) (hp6 : p ≤ 6) :
    7 * (6 - p) + 7 * p * (7 - p) ≤ 105 := by
  have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Sharpness of `105`, attained at `p = 3` (and `p = 4` gives `98`). -/
theorem depth2_conn_const_105_attained :
    7 * (6 - 3) + 7 * 3 * (7 - 3) = 105 := by decide

/-- Exact discrete maximum for deep-positive depth two: `max_{1 ≤ p ≤ 6} (7(6 - p) + 3p(7 - p)) = 58`. -/
theorem depth2_conn_const_58 (p : ℕ) (hp1 : 1 ≤ p) (hp6 : p ≤ 6) :
    7 * (6 - p) + 3 * p * (7 - p) ≤ 58 := by
  have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Sharpness of `58`, attained at `p = 2` (`7 · 4 + 3 · 2 · 5 = 58`). -/
theorem depth2_conn_const_58_attained :
    7 * (6 - 2) + 3 * 2 * (7 - 2) = 58 := by decide

/-- **Theorem 19 (Connectivity suffices at depth two).**
    From the prefix-counting inequality `∑_{s ∈ P₀} (k_s - |S_s|) ≤ |Γ| + L |Z| + 6 ∑_{s ∈ P₀} |S_s|`,
    `E ≤ ∑_{s ∈ P₀} p_s (1 + |S_s|)`, `|S_s| ≤ 6 - p_s`, `1 ≤ p_s ≤ 6`, and `k_s ≥ κ`:
    - If `L = 7` and `κ ≥ 105`, then `E ≤ |Γ| + |Z|` (i.e., `|C| ≤ |N[D]|`).
    - If `L = 3` (every deep site occupied) and `κ ≥ 58`, then `E ≤ |Γ| + |Z|`. -/
theorem depth2_connectivity_sufficiency {ι : Type*}
    (P0 : Finset ι) (L κ Γ Z E : ℕ)
    (p S k : ι → ℕ)
    (hp_lo : ∀ s ∈ P0, 1 ≤ p s)
    (hp_hi : ∀ s ∈ P0, p s ≤ 6)
    (hS_hi : ∀ s ∈ P0, S s ≤ 6 - p s)
    (hk_ge : ∀ s ∈ P0, κ ≤ k s)
    (hE_le : E ≤ ∑ s ∈ P0, p s * (1 + S s))
    (hpref : ∑ s ∈ P0, k s ≤ Γ + L * Z + 7 * ∑ s ∈ P0, S s)
    (hLκ : (L = 7 ∧ 105 ≤ κ) ∨ (L = 3 ∧ 58 ≤ κ)) :
    E ≤ Γ + Z := by
  by_contra hbig
  push Not at hbig
  have hL_pos : 1 ≤ L := by rcases hLκ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hsum_le : ∑ s ∈ P0, k s < ∑ s ∈ P0, (7 * S s + L * (p s * (1 + S s))) := by
    have h1 : Γ + L * Z < L * E := by
      have : Γ + Z < E := hbig
      nlinarith
    have h2 : L * E ≤ ∑ s ∈ P0, L * (p s * (1 + S s)) := by
      rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left L hE_le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    omega
  have hpt : ∀ s ∈ P0, 7 * S s + L * (p s * (1 + S s)) ≤ k s := by
    intro s hs
    have h1 := hp_lo s hs
    have h2 := hp_hi s hs
    have h3 := hS_hi s hs
    have h4 := hk_ge s hs
    have hmono : 7 * S s + L * (p s * (1 + S s)) ≤
        7 * (6 - p s) + L * p s * (7 - p s) := by
      have hterm1 : 7 * S s ≤ 7 * (6 - p s) := Nat.mul_le_mul_left 7 h3
      have hterm2 : L * (p s * (1 + S s)) ≤ L * p s * (7 - p s) := by
        rw [Nat.mul_assoc]
        apply Nat.mul_le_mul_left L
        exact Nat.mul_le_mul_left (p s) (by omega)
      omega
    rcases hLκ with ⟨rfl, hκ⟩ | ⟨rfl, hκ⟩
    · exact le_trans hmono (le_trans (depth2_conn_const_105 (p s) h1 h2) (le_trans hκ h4))
    · exact le_trans hmono (le_trans (depth2_conn_const_58 (p s) h1 h2) (le_trans hκ h4))
  have hsum_ge : ∑ s ∈ P0, (7 * S s + L * (p s * (1 + S s))) ≤ ∑ s ∈ P0, k s :=
    Finset.sum_le_sum hpt
  omega

/-! ### 2. Depth-two excess-7/8/9 frontier accounting (Theorem 22) -/

/-- Excess-7/8/9 layout classification from `E > |Γ| + |Z|`, `|Γ| ≥ 4`, and progressive
    closure of `|Z| = 0` (Theorem 3), `|Γ| = 4` (universal/ecc-2), `E ≤ 7` (Theorem 22),
    and `E ≤ 8` (Theorem 22). -/
theorem depth2_excess_layers_frontier {E Γ Z : ℕ}
    (hΓ : 4 ≤ Γ) (hover : Γ + Z < E)
    (hpos_closed : Z = 0 → E ≤ Γ)
    (h4_closed : Γ = 4 → E ≤ 4 + Z)
    (h7_closed : Γ + Z ≤ 6 → E ≤ 7)
    (h8_closed : Γ + Z ≤ 7 → E ≤ 8) :
    (E = 7 → Γ = 5 ∧ Z = 1) ∧
    (E = 8 → (Γ = 5 ∧ Z = 2) ∨ (Γ = 6 ∧ Z = 1)) ∧
    (E = 9 → (Γ = 5 ∧ Z = 3) ∨ (Γ = 6 ∧ Z = 2) ∨ (Γ = 7 ∧ Z = 1)) := by
  have hZ : 1 ≤ Z := by
    by_contra h0; push Not at h0
    have := hpos_closed (by omega); omega
  have hΓ5 : 5 ≤ Γ := by
    by_contra h4; push Not at h4
    have := h4_closed (by omega); omega
  refine ⟨fun h => by omega, fun h => ?_, fun h => ?_⟩
  · have h7 : 7 ≤ Γ + Z := by
      by_contra hle; have := h7_closed (by omega); omega
    omega
  · have h8 : 8 ≤ Γ + Z := by
      by_contra hle; have := h8_closed (by omega); omega
    omega

/-! ### 3. Admissible price-4 product & deficit gluing bounds (Theorems 24 & 25) -/

/-- **Theorem 24 (two target fibres — scalar sufficient condition).**
    If `(α + 1)(β + 1) ≥ (s_G - 1)(s_H - 1)` with `s_G, s_H ≥ 1`, then the failure system
    `(s_H - 1) x ≥ α(q - 1) + y + 1`, `(s_G - 1) y ≥ β(p - 1) + x + 1` has NO solution
    with `0 ≤ x ≤ p - 1`, `0 ≤ y ≤ q - 1`. -/
theorem product_two_fibres_no_failure {p q g h sG sH x y : ℕ}
    (hg : g ≤ p) (hh : h ≤ q)
    (hx : x ≤ p - 1) (hy : y ≤ q - 1)
    (hsG : 1 ≤ sG) (hsH : 1 ≤ sH)
    (hsuff : (sG - 1) * (sH - 1) ≤ (p - g + 1) * (q - h + 1))
    (hineq1 : (p - g) * (q - 1) + y + 1 ≤ (sH - 1) * x)
    (hineq2 : (q - h) * (p - 1) + x + 1 ≤ (sG - 1) * y) :
    False := by
  have hx_pos : 1 ≤ x := by
    by_contra h0; have : x = 0 := by omega
    rw [this, mul_zero] at hineq1; omega
  have hy_pos : 1 ≤ y := by
    by_contra h0; have : y = 0 := by omega
    rw [this, mul_zero] at hineq2; omega
  have h1 : (p - g + 1) * y < (sH - 1) * x := by
    have : (p - g) * y ≤ (p - g) * (q - 1) := Nat.mul_le_mul_left _ hy
    calc (p - g + 1) * y = (p - g) * y + y := by ring
      _ < (p - g) * (q - 1) + y + 1 := by omega
      _ ≤ (sH - 1) * x := hineq1
  have h2 : (q - h + 1) * x < (sG - 1) * y := by
    have : (q - h) * x ≤ (q - h) * (p - 1) := Nat.mul_le_mul_left _ hx
    calc (q - h + 1) * x = (q - h) * x + x := by ring
      _ < (q - h) * (p - 1) + x + 1 := by omega
      _ ≤ (sG - 1) * y := hineq2
  have hmul : ((p - g + 1) * (q - h + 1)) * (x * y) < ((sG - 1) * (sH - 1)) * (x * y) := by
    have := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    linarith
  have hxy_pos : 0 < x * y := Nat.mul_pos hx_pos hy_pos
  have hlt : (p - g + 1) * (q - h + 1) < (sG - 1) * (sH - 1) :=
    Nat.lt_of_mul_lt_mul_right hmul
  omega

/-- **Price-4 specialization of Theorem 24:** when both factors admit admissible price `4`
    (explicit premise!), `(α + 1)(β + 1) ≥ 9` suffices. In particular, Class 0 (`α = 0`) against
    surplus `β ≥ 8` suffices. -/
theorem price4_product_suff {α β : ℕ} (h : 9 ≤ (α + 1) * (β + 1)) :
    (4 - 1) * (4 - 1) ≤ (α + 1) * (β + 1) := by
  omega

/-- **Theorem 24 prism consequence (`H = K₂`, price `2`):** failure forces `s_G ≥ α + 4`,
    so `s_G ≤ α + 3` suffices for the rooted prism. -/
theorem prism_price_suff {p g sG x y : ℕ}
    (hg : g ≤ p) (hsG : 1 ≤ sG) (hx : x ≤ p - 1) (hy : y ≤ 1)
    (hineq1 : (p - g) * 1 + y + 1 ≤ (2 - 1) * x)
    (hineq2 : 0 * (p - 1) + x + 1 ≤ (sG - 1) * y) :
    p - g + 4 ≤ sG := by
  have hy1 : y = 1 := by
    by_contra h0; have : y = 0 := by omega
    rw [this, mul_zero] at hineq2; omega
  subst hy1; omega

/-- **Theorem 25 uniform price-4 gluing corollary:**
    When every arm admits admissible price `4` and `|J| ≥ 16` (`b` plus at least `15` cheap
    neighbors of price `≤ q` admitting price `4`), each arm misses at most `8` sites of `J`
    (since `⌊(3e - 4) / ⌈e / 3⌉⌋ ≤ 8`), and `(m - 1) |J| + 1 > 8 m` for all `m ≥ 2`. -/
theorem price4_sixteen_cheap_neighbors_gluing {m J : ℕ} (hm : 2 ≤ m) (hJ : 16 ≤ J) :
    8 * m < (m - 1) * J + 1 := by
  have h1 : 16 * (m - 1) ≤ (m - 1) * J := by
    rw [mul_comm]; exact Nat.mul_le_mul_left (m - 1) hJ
  omega

/-- Exact per-arm miss cap in Theorem 25 under the explicit price-4 premise:
    for every `e ≥ 1`, `3e - 4 < 9 * ⌈e / 3⌉`, so `⌊(3e - 4) / ⌈e / 3⌉⌋ ≤ 8`. -/
theorem price4_arm_miss_cap {e : ℕ} (he : 1 ≤ e) :
    3 * e - 4 < 9 * ((e + 2) / 3) := by
  omega

/-! ### 4. Sharpness witness Example 23 on `Q₄ □ K₃` (refuting naive local Hall matching) -/

/-- The 4-cube `Q₄` on `Fin 16`: vertices adjacent iff their binary representations
    differ in a single bit (`u ^^^ v ∈ {1, 2, 4, 8}`). -/
def Q4 : SimpleGraph (Fin 16) where
  Adj u v := let d := u.val ^^^ v.val; d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8
  symm := ⟨fun u v h => by dsimp at h ⊢; rw [Nat.xor_comm]; exact h⟩
  loopless := ⟨fun u h => by dsimp at h; rw [Nat.xor_self] at h; omega⟩

instance Q4DecidableAdj : DecidableRel Q4.Adj :=
  fun u v => inferInstanceAs (Decidable (let d := u.val ^^^ v.val; d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8))

/-- The triangle `K₃` on `Fin 3`. -/
def K3 : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance K3DecidableAdj : DecidableRel K3.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- The product graph `Q₄ □ K₃` on `Fin 16 × Fin 3`. -/
abbrev Q4K3 : SimpleGraph (Fin 16 × Fin 3) := cartProd Q4 K3

/-- The 10-vertex subset `A = {0,1,2,3,4,5,6,8,9,10} ⊆ V(Q₄)`. -/
def q4A : Finset (Fin 16) :=
  {0, 1, 2, 3, 4, 5, 6, 8, 9, 10}

/-- Region `D = A × V(K₃)` in `Q₄ □ K₃` (`|D| = 30`, `|Γ(D)| = 15`, `|N[D]| = 45`). -/
def q4k3D : Finset (Fin 16 × Fin 3) := q4A ×ˢ Finset.univ

/-- The trapped stock `C`: 3 pebbles at `(0, 0)` and 1 at each of its 6 neighbors. -/
def q4k3Cfg : Cfg (Fin 16 × Fin 3) := fun p =>
  if p = (0, 0) then 3
  else if p = (1, 0) ∨ p = (2, 0) ∨ p = (4, 0) ∨ p = (8, 0) ∨ p = (0, 1) ∨ p = (0, 2) then 1
  else 0

/-- Pair-count potential `Φ(C) = ∑_v ⌊C(v)/2⌋`. -/
def pairPot {V : Type*} [Fintype V] (C : Cfg V) : ℕ :=
  ∑ v : V, C v / 2

/-- Every legal move never increases the pair-count potential `Φ`. -/
lemma pairPot_step_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C C' : Cfg V} (hs : Step G C C') :
    pairPot C' ≤ pairPot C := by
  cases hs with
  | @fire u v hadj hge =>
    have hne : u ≠ v := hadj.ne
    simp only [pairPot]
    have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    have hv : v ∈ (Finset.univ : Finset V).erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ (fun x => C x / 2) hu]
    rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ (fun x => C x / 2) hv]
    have hrest : ∑ x ∈ ((Finset.univ : Finset V).erase u).erase v, move C u v x / 2 =
        ∑ x ∈ ((Finset.univ : Finset V).erase u).erase v, C x / 2 :=
      Finset.sum_congr rfl fun x hx => by
        rw [move_other C (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          (Finset.mem_erase.mp hx).1]
    rw [hrest, move_src C u v, move_dst C hne.symm]; omega

lemma pairPot_reach_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C C' : Cfg V} (hr : Reach G C C') :
    pairPot C' ≤ pairPot C := by
  induction hr with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans (pairPot_step_le hs) ih

lemma pairPot_move_zero_drop {V : Type*} [Fintype V] [DecidableEq V]
    (C : Cfg V) {u v : V} (hne : u ≠ v) (hge : 2 ≤ C u) (hv0 : C v = 0) :
    pairPot (move C u v) + 1 ≤ pairPot C := by
  simp only [pairPot]
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hv : v ∈ (Finset.univ : Finset V).erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ (fun x => C x / 2) hu]
  rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ (fun x => C x / 2) hv]
  have hrest : ∑ x ∈ ((Finset.univ : Finset V).erase u).erase v, move C u v x / 2 =
      ∑ x ∈ ((Finset.univ : Finset V).erase u).erase v, C x / 2 :=
    Finset.sum_congr rfl fun x hx => by
      rw [move_other C (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1]
  rw [hrest, move_src C u v, move_dst C hne.symm, hv0]; omega

lemma pairPot_pos_of_two {V : Type*} [Fintype V] {C : Cfg V} {u : V} (hge : 2 ≤ C u) :
    1 ≤ pairPot C := by
  calc 1 ≤ C u / 2 := by omega
    _ ≤ pairPot C := Finset.single_le_sum (f := fun x => C x / 2)
        (fun x _ => Nat.zero_le (C x / 2)) (Finset.mem_univ u)

/-- **Example 23 — Complete formal verification on `Q₄ □ K₃`.**
    1. `mass q4k3Cfg = 9`;
    2. `|N[D]| = 45` (`|D| = 30`, `|Γ(D)| = 15`);
    3. Root `(15, 0)` lies outside `N[D]`;
    4. `q4k3Cfg` is trapped in `D`: `pairPot q4k3Cfg = 1`, every guard starts at `0`, so the first move into a guard raises it from `0` to `1` and drops `pairPot` from `1` to `0`, after which no further move is legal.
    5. `(12, 0)` is the **unique** guard in `Γ(D)` at graph distance ≤ 2 from `(0, 0)`
       (certifying Hall shortfall `2 - 1 = 1` in the naive local resource graph!). -/
theorem q4k3_sharpness_witness :
    mass q4k3Cfg = 9 ∧
    (closedNhd Q4K3 q4k3D).card = 45 ∧
    ((15, 0) : Fin 16 × Fin 3) ∉ closedNhd Q4K3 q4k3D ∧
    IsTrapped Q4K3 q4k3D q4k3Cfg ∧
    ∀ g ∈ bdry Q4K3 q4k3D,
      (Q4K3.Adj (0, 0) g ∨ ∃ m : Fin 16 × Fin 3, Q4K3.Adj (0, 0) m ∧ Q4K3.Adj m g) →
      g = (12, 0) := by
  have hq4_nhd : closedNhd Q4 q4A = Finset.univ.erase (15 : Fin 16) := by
    have hmem : ∀ u : Fin 16, (u ∈ q4A ∨ ∃ w ∈ q4A, Q4.Adj w u) ↔ u ≠ 15 := by decide
    ext u
    simp only [closedNhd, mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact hmem u
  have hclosed_eq : closedNhd Q4K3 q4k3D = (Finset.univ.erase (15 : Fin 16)) ×ˢ Finset.univ := by
    have h1 : ∀ p : Fin 16 × Fin 3, p ∈ closedNhd Q4K3 q4k3D ↔ p.1 ∈ closedNhd Q4 q4A := by
      intro ⟨u, v⟩
      simp only [closedNhd, q4k3D, mem_filter, mem_univ, true_and, mem_product, and_true]
      constructor
      · rintro (hu | ⟨⟨u', v'⟩, hu', hadj⟩)
        · exact Or.inl hu
        · rcases hadj with ⟨heq, _⟩ | ⟨_, hq⟩
          · dsimp at heq; exact Or.inl (heq ▸ hu')
          · exact Or.inr ⟨u', hu', hq⟩
      · rintro (hu | ⟨u', hu', hq⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨(u', v), hu', Or.inr ⟨rfl, hq⟩⟩
    ext ⟨u, v⟩
    rw [h1, hq4_nhd]
    simp
  have hclosed : (closedNhd Q4K3 q4k3D).card = 45 := by
    rw [hclosed_eq, Finset.card_product]
    decide
  have hroot : ((15, 0) : Fin 16 × Fin 3) ∉ closedNhd Q4K3 q4k3D := by
    rw [hclosed_eq]; simp
  let S7 : Finset (Fin 16 × Fin 3) := {(0, 0), (1, 0), (2, 0), (4, 0), (8, 0), (0, 1), (0, 2)}
  have hcfg_out : ∀ p ∉ S7, q4k3Cfg p = 0 := by
    intro p hp
    simp only [S7, mem_insert, mem_singleton, not_or] at hp
    simp only [q4k3Cfg]
    simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2]
  have hmass : mass q4k3Cfg = 9 := by
    simp only [mass]
    rw [← Finset.sum_subset (Finset.subset_univ S7) (fun p _ hp => hcfg_out p hp)]
    decide
  have hpair_init : pairPot q4k3Cfg = 1 := by
    simp only [pairPot]
    rw [← Finset.sum_subset (Finset.subset_univ S7) (fun p _ hp => by rw [hcfg_out p hp]; rfl)]
    decide
  have hsupp : ∀ v ∉ q4k3D, q4k3Cfg v = 0 := by
    intro v hv
    apply hcfg_out v
    intro hvS
    apply hv
    simp only [S7, mem_insert, mem_singleton] at hvS
    rcases hvS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbdry_first : ∀ g ∈ bdry Q4K3 q4k3D, g.1 ∈ ({7, 11, 12, 13, 14} : Finset (Fin 16)) := by
    intro ⟨u, v⟩ hg
    rw [bdry, hclosed_eq] at hg
    simp only [q4k3D, mem_sdiff, mem_product, mem_univ, and_true, mem_erase] at hg
    obtain ⟨hne15, hnotA⟩ := hg
    have : ∀ x : Fin 16, x ≠ 15 → x ∉ q4A → x ∈ ({7, 11, 12, 13, 14} : Finset (Fin 16)) := by decide
    exact this u hne15 hnotA
  have huniq : ∀ g ∈ bdry Q4K3 q4k3D,
      (Q4K3.Adj (0, 0) g ∨ ∃ m : Fin 16 × Fin 3, Q4K3.Adj (0, 0) m ∧ Q4K3.Adj m g) →
      g = (12, 0) := by
    intro ⟨u, v⟩ hg hdist
    have hu : u ∈ ({7, 11, 12, 13, 14} : Finset (Fin 16)) := hbdry_first (u, v) hg
    have hq4_not1 : ¬ Q4.Adj 0 u := by
      have : ∀ x ∈ ({7, 11, 12, 13, 14} : Finset (Fin 16)), ¬ Q4.Adj 0 x := by decide
      exact this u hu
    have hq4_ne0 : u ≠ 0 := by
      have : ∀ x ∈ ({7, 11, 12, 13, 14} : Finset (Fin 16)), x ≠ 0 := by decide
      exact this u hu
    have hq4_2step : ∀ x ∈ ({7, 11, 12, 13, 14} : Finset (Fin 16)),
        (∃ w : Fin 16, Q4.Adj 0 w ∧ Q4.Adj w x) → x = 12 := by decide
    rcases hdist with h1 | ⟨⟨mw, mv⟩, hm1, hm2⟩
    · rcases h1 with ⟨h0u, _⟩ | ⟨_, hq⟩
      · exact absurd h0u.symm hq4_ne0
      · exact absurd hq hq4_not1
    · rcases hm1 with ⟨h0w, _⟩ | ⟨h0mv, hq1⟩
      · dsimp at h0w; subst h0w
        rcases hm2 with ⟨h0u, _⟩ | ⟨_, hq2⟩
        · dsimp at h0u; exact absurd h0u.symm hq4_ne0
        · exact absurd hq2 hq4_not1
      · dsimp at h0mv; subst h0mv
        rcases hm2 with ⟨hwu, _⟩ | ⟨h0v, hq2⟩
        · dsimp at hwu; subst hwu; exact absurd hq1 hq4_not1
        · dsimp at h0v; subst h0v
          have heq12 : u = 12 := hq4_2step u hu ⟨mw, hq1, hq2⟩
          subst heq12; rfl
  -- Prove trapping: no move sequence from `q4k3Cfg` can put ≥ 2 pebbles on any vertex outside `D`.
  have hnot_deliv : ∀ g ∈ bdry Q4K3 q4k3D, ¬ DeliversFrom Q4K3 (q4k3D : Set _) q4k3Cfg g 2 := by
    intro g hg ⟨Cend, hr, hge⟩
    have hg_not_D : g ∉ q4k3D := (Finset.mem_sdiff.mp hg).2
    -- Prove by induction on ReachFrom: if `pairPot C ≤ 1`, then `C g ≤ 1` unless `g` was already ≥ 2.
    -- Even stronger: for any `C'` reachable from `q4k3Cfg`, either `C' g = 0` or `pairPot C' = 0`!
    have hinv : ∀ C', ReachFrom Q4K3 (q4k3D : Set _) q4k3Cfg C' →
        C' g = 0 ∨ (C' g = 1 ∧ pairPot C' = 0) := by
      intro C' h
      induction h with
      | refl => exact Or.inl (hsupp g hg_not_D)
      | @tail Cm Cn hpre hs ih =>
        have hpot_m : pairPot Cm ≤ 1 := by
          rw [← hpair_init]; exact pairPot_reach_le (reachFrom_to_reach hpre)
        cases hs with
        | @fire u v hu hadj hge_u =>
          have hpot_pos : 1 ≤ pairPot Cm := pairPot_pos_of_two hge_u
          rcases ih with hg0 | ⟨_, hp0⟩
          · have hne_ug : g ≠ u := fun heq => hg_not_D (heq ▸ hu)
            by_cases hvg : g = v
            · subst hvg
              right
              have hgv : move Cm u g g = 1 := by rw [move_dst Cm hne_ug, hg0]
              have hpot_drop : pairPot (move Cm u g) + 1 ≤ pairPot Cm :=
                pairPot_move_zero_drop Cm hne_ug.symm hge_u hg0
              exact ⟨hgv, by omega⟩
            · left; rw [move_other Cm hne_ug hvg, hg0]
          · omega
    rcases hinv Cend hr with h0 | ⟨h1, _⟩ <;> omega
  exact ⟨hmass, hclosed, hroot, ⟨hsupp, hnot_deliv⟩, huniq⟩

end PaperT2.DepthTwo
