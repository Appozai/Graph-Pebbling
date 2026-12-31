import WeightedOnset
import Mathlib.Tactic.FinCases

/-!
# Small Weighted Graph Examples

Concrete edge-weighted graphs illustrating exact pebbling prices,
unequal-cost shortcuts, and root-slope variation:
1. `K_1` (one-vertex boundary case): `R = 1`, `T = 2`, `π_t = t` for all `t`.
2. Weighted `K_2` with edge weight `a ≥ 2`: `R = a`, `T = 10 + 2(a - 1)`,
   `π_t = a t` for all `t ≥ 0` (zero additive offset).
3. Weighted `K_3` with edge weights `w(0,1) = w(1,2) = 2`, `w(0,2) = 5`:
   the direct edge `(0,2)` of cost `5` is strictly suboptimal to the path
   `0 - 1 - 2` of product `2 * 2 = 4`, so `cost 2 0 = 4`.
4. Weighted `P_3` with path `0 - 1 - 2` and edge weights `w(0,1) = 2`,
   `w(1,2) = 3`: center root `1` has slope `3`, while endpoint roots
   `0` and `2` have slope `6`.
-/

namespace WeightedPebbling.Examples

private lemma sum_fin2 (f : Fin 2 → ℕ) : (∑ i : Fin 2, f i) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- The one-vertex graph `K_1`. -/
def K1 : WeightedGraph (Fin 1) where
  graph := ⊥
  conn := by
    refine ⟨fun u v => ⟨by
      have : u = v := Subsingleton.elim u v
      subst this
      exact SimpleGraph.Walk.nil⟩⟩
  wt _ _ := 2
  wt_symm _ _ := rfl
  wt_ge_two _ _ h := False.elim h

theorem K1_summary :
    R_glob K1 = 1 ∧ Tglob K1 = 2 ∧ (∀ t : ℕ, piGlob K1 t = t) :=
  one_vertex_price K1 (by simp)

/-- Weighted `K_2` with edge weight `a ≥ 2`. -/
def K2 (a : ℕ) (ha : 2 ≤ a) : WeightedGraph (Fin 2) where
  graph := ⊤
  conn := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons (by simpa using h) SimpleGraph.Walk.nil⟩
  wt _ _ := a
  wt_symm _ _ := rfl
  wt_ge_two _ _ _ := ha

theorem K2_cost (a : ℕ) (ha : 2 ≤ a) (y v : Fin 2) :
    cost (K2 a ha) y v = if v = y then 1 else a := by
  by_cases h : v = y
  · subst h; simp [cost_self]
  · simp only [h, ↓reduceIte]
    apply le_antisymm
    · have hadj : (K2 a ha).graph.Adj v y := by simpa [K2] using h
      have := cost_le_walkCost (K2 a ha) (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      simpa [walkCost, K2] using this
    · rcases cost_attained (K2 a ha) y v with ⟨p, hp⟩
      rw [← hp]
      cases p with
      | nil => exact absurd rfl h
      | cons _ q =>
        have hq := walkCost_pos (K2 a ha) q
        simp only [walkCost, K2]
        exact Nat.le_mul_of_pos_right a hq

theorem K2_R_root (a : ℕ) (ha : 2 ≤ a) (y : Fin 2) : R_root (K2 a ha) y = a := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun v _ => ?_
    rw [K2_cost]
    by_cases h : v = y <;> simp [h]; omega
  · have hne : (1 - y : Fin 2) ≠ y := by fin_cases y <;> decide
    have h := cost_le_R_root (K2 a ha) y (1 - y)
    rw [K2_cost] at h
    simpa [hne] using h

theorem K2_R_glob (a : ℕ) (ha : 2 ≤ a) : R_glob (K2 a ha) = a := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun y _ => by rw [K2_R_root]
  · have := R_root_le_R_glob (K2 a ha) 0
    rwa [K2_R_root] at this

/-- On weighted `K_2` with weight `a ≥ 2`, `π_t(K_2, a, y) = a * t` for all `t ≥ 0`. -/
theorem K2_piRoot_exact (a : ℕ) (ha : 2 ≤ a) (y : Fin 2) (t : ℕ) :
    piRoot (K2 a ha) y t = a * t := by
  let x : Fin 2 := 1 - y
  have hxy : x ≠ y := by fin_cases y <;> decide
  apply le_antisymm
  · rw [piRoot_le_iff]
    intro B hB
    rw [delivers_iff_le_mu]
    have hsum : B y + B x = mass B := by
      unfold mass
      rw [sum_fin2]
      fin_cases y <;> simp [x, Nat.add_comm]
    have hge : B y + B x / a ≤ mu (K2 a ha) y B := by
      have h := sum_div_cost_le_mu (K2 a ha) y B
      have hsplit : ∑ v : Fin 2, B v / cost (K2 a ha) y v = B y + B x / a := by
        rw [sum_fin2]
        fin_cases y <;> simp [x, K2_cost, Nat.add_comm]
      linarith
    by_cases hBy : B y = 0
    · have hBx : a * t ≤ B x := by omega
      have : t ≤ B x / a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by linarith)
      omega
    · have hBy_pos : 1 ≤ B y := Nat.pos_of_ne_zero hBy
      have hdiv : B x = a * (B x / a) + B x % a := (Nat.div_add_mod (B x) a).symm
      have hmod : B x % a ≤ a - 1 := by have := Nat.mod_lt (B x) (by omega : 0 < a); omega
      have hmul : a * t ≤ a * (B y + B x / a) + (a - 1) := by
        rw [Nat.mul_add]
        have : a * B y ≥ B y + (a - 1) * B y := by
          have : a = 1 + (a - 1) := by omega
          nlinarith
        have hstep : (a - 1) * B y ≥ a - 1 := Nat.le_mul_of_pos_right _ hBy_pos
        omega
      have hle : t ≤ B y + B x / a := by
        by_contra hlt
        push Not at hlt
        have : B y + B x / a + 1 ≤ t := hlt
        have : a * (B y + B x / a) + a ≤ a * t := by nlinarith
        omega
      exact hle.trans hge
  · have h := piRoot_ge_mul_R_root (K2 a ha) y t
    rw [K2_R_root] at h
    linarith

theorem K2_piGlob_exact (a : ℕ) (ha : 2 ≤ a) (t : ℕ) :
    piGlob (K2 a ha) t = a * t := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun y _ => by rw [K2_piRoot_exact]
  · have := piRoot_le_piGlob (K2 a ha) 0 t
    rwa [K2_piRoot_exact] at this

/-- Weighted `K_3` with edge weights `w(0,1) = 2`, `w(1,2) = 2`, `w(0,2) = 5`:
    the direct edge `(0,2)` of cost `5` is strictly suboptimal to the path `0-1-2` of cost `4`. -/
def K3Shortcut : WeightedGraph (Fin 3) where
  graph := ⊤
  conn := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons (by simpa using h) SimpleGraph.Walk.nil⟩
  wt u v :=
    if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 5 else 2
  wt_symm u v := by
    by_cases h1 : u = 0 ∧ v = 2 <;> by_cases h2 : u = 2 ∧ v = 0 <;> simp_all [and_comm, or_comm]
  wt_ge_two u v _ := by
    split_ifs <;> omega

theorem K3Shortcut_cost_0_2 : cost K3Shortcut 2 0 = 4 := by
  apply le_antisymm
  · have h01 : K3Shortcut.graph.Adj 0 1 := by simp [K3Shortcut]
    have h12 : K3Shortcut.graph.Adj 1 2 := by simp [K3Shortcut]
    have h := cost_le_walkCost K3Shortcut
      (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil))
    simpa [walkCost, K3Shortcut] using h
  · rcases cost_attained K3Shortcut 2 0 with ⟨p, hp⟩
    rw [← hp]
    cases p with
    | @cons _ w _ hadj q =>
      have hne0 : w ≠ 0 := (hadj : (0 : Fin 3) ≠ w).symm
      have hw : w = 1 ∨ w = 2 := by fin_cases w <;> simp_all
      rcases hw with rfl | rfl
      · cases q with
        | @cons _ z _ hadj2 r =>
          have hwt1 : K3Shortcut.wt 0 1 = 2 := by simp [K3Shortcut]
          have hwt2 : K3Shortcut.wt 1 z = 2 := by simp [K3Shortcut]
          have hr : 1 ≤ walkCost K3Shortcut r := walkCost_pos K3Shortcut r
          simp only [walkCost, hwt1, hwt2]
          nlinarith
      · have hwt : K3Shortcut.wt 0 2 = 5 := by simp [K3Shortcut]
        have hq : 1 ≤ walkCost K3Shortcut q := walkCost_pos K3Shortcut q
        simp only [walkCost, hwt]
        omega

/-- Weighted `P_3` with path `0 - 1 - 2` and edge weights `w(0,1) = 2`, `w(1,2) = 3`:
    center root `1` has slope `3`, while endpoint roots `0` and `2` have slope `6`. -/
def P3_23 : WeightedGraph (Fin 3) where
  graph := {
    Adj := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
    symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
    loopless := ⟨fun u h => by fin_cases u <;> simp_all⟩
  }
  conn := by
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨.cons (show (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 ∨ _ by simp) .nil⟩
    · exact ⟨.cons (show (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 ∨ _ by simp)
        (.cons (show (1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1 ∨ _ by simp) .nil)⟩
    · exact ⟨.cons (show (1 : Fin 3) = 0 ∧ (0 : Fin 3) = 1 ∨ _ by simp) .nil⟩
    · exact ⟨.nil⟩
    · exact ⟨.cons (show (1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1 ∨ _ by simp) .nil⟩
    · exact ⟨.cons (show (2 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 ∨ _ by simp)
        (.cons (show (1 : Fin 3) = 0 ∧ (0 : Fin 3) = 1 ∨ _ by simp) .nil)⟩
    · exact ⟨.cons (show (2 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 ∨ _ by simp) .nil⟩
    · exact ⟨.nil⟩
  wt u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2 else 3
  wt_symm u v := by
    by_cases h1 : u = 0 ∧ v = 1 <;> by_cases h2 : u = 1 ∧ v = 0 <;> simp_all [and_comm, or_comm]
  wt_ge_two u v _ := by
    split_ifs <;> omega

private lemma P3_23_wt_01 : P3_23.wt 0 1 = 2 := by simp [P3_23]
private lemma P3_23_wt_10 : P3_23.wt 1 0 = 2 := by simp [P3_23]
private lemma P3_23_wt_12 : P3_23.wt 1 2 = 3 := by simp [P3_23]
private lemma P3_23_wt_21 : P3_23.wt 2 1 = 3 := by simp [P3_23]

private lemma P3_23_adj_0 {w : Fin 3} (h : P3_23.graph.Adj 0 w) : w = 1 := by
  fin_cases w <;> simp_all [P3_23]

private lemma P3_23_adj_2 {w : Fin 3} (h : P3_23.graph.Adj 2 w) : w = 1 := by
  fin_cases w <;> simp_all [P3_23]

private lemma P3_23_adj_1 {w : Fin 3} (h : P3_23.graph.Adj 1 w) : w = 0 ∨ w = 2 := by
  fin_cases w <;> simp_all [P3_23]

theorem P3_23_R_roots :
    R_root P3_23 1 = 3 ∧ R_root P3_23 0 = 6 ∧ R_root P3_23 2 = 6 ∧ R_glob P3_23 = 6 := by
  have hc10 : cost P3_23 1 0 = 2 := by
    apply le_antisymm
    · have h := cost_le_walkCost P3_23
        (SimpleGraph.Walk.cons (show P3_23.graph.Adj 0 1 by simp [P3_23]) .nil)
      simpa [walkCost, P3_23_wt_01] using h
    · rcases cost_attained P3_23 1 0 with ⟨p, hp⟩
      rw [← hp]
      cases p with
      | @cons _ w _ hadj q =>
        have hw := P3_23_adj_0 hadj; subst hw
        have hq := walkCost_pos P3_23 q
        simp only [walkCost, P3_23_wt_01]; nlinarith
  have hc12 : cost P3_23 1 2 = 3 := by
    apply le_antisymm
    · have h := cost_le_walkCost P3_23
        (SimpleGraph.Walk.cons (show P3_23.graph.Adj 2 1 by simp [P3_23]) .nil)
      simpa [walkCost, P3_23_wt_21] using h
    · rcases cost_attained P3_23 1 2 with ⟨p, hp⟩
      rw [← hp]
      cases p with
      | @cons _ w _ hadj q =>
        have hw := P3_23_adj_2 hadj; subst hw
        have hq := walkCost_pos P3_23 q
        simp only [walkCost, P3_23_wt_21]; nlinarith
  have hc01 : cost P3_23 0 1 = 2 := by
    apply le_antisymm
    · have h := cost_le_walkCost P3_23
        (SimpleGraph.Walk.cons (show P3_23.graph.Adj 1 0 by simp [P3_23]) .nil)
      simpa [walkCost, P3_23_wt_10] using h
    · rcases cost_attained P3_23 0 1 with ⟨p, hp⟩
      rw [← hp]
      cases p with
      | @cons _ w _ hadj q =>
        rcases P3_23_adj_1 hadj with rfl | rfl
        · have hq := walkCost_pos P3_23 q
          simp only [walkCost, P3_23_wt_10]; nlinarith
        · have hq := walkCost_pos P3_23 q
          simp only [walkCost, P3_23_wt_12]; nlinarith
  have hc02 : cost P3_23 0 2 = 6 := by
    apply le_antisymm
    · have h := cost_le_walkCost P3_23
        (SimpleGraph.Walk.cons (show P3_23.graph.Adj 2 1 by simp [P3_23])
          (SimpleGraph.Walk.cons (show P3_23.graph.Adj 1 0 by simp [P3_23]) .nil))
      simpa [walkCost, P3_23_wt_21, P3_23_wt_10] using h
    · rcases cost_attained P3_23 0 2 with ⟨p, hp⟩
      rw [← hp]
      cases p with
      | @cons _ w _ hadj q =>
        have hw := P3_23_adj_2 hadj; subst hw
        cases q with
        | @cons _ z _ hadj2 r =>
          have hr := walkCost_pos P3_23 r
          rcases P3_23_adj_1 hadj2 with rfl | rfl
          · simp only [walkCost, P3_23_wt_21, P3_23_wt_10]; nlinarith
          · simp only [walkCost, P3_23_wt_21, P3_23_wt_12]; nlinarith
  have hc21 : cost P3_23 2 1 = 3 := by
    apply le_antisymm
    · have h := cost_le_walkCost P3_23
        (SimpleGraph.Walk.cons (show P3_23.graph.Adj 1 2 by simp [P3_23]) .nil)
      simpa [walkCost, P3_23_wt_12] using h
    · rcases cost_attained P3_23 2 1 with ⟨p, hp⟩
      rw [← hp]
      cases p with
      | @cons _ w _ hadj q =>
        rcases P3_23_adj_1 hadj with rfl | rfl
        · cases q with
          | @cons _ z _ hadj2 r =>
            have hz := P3_23_adj_0 hadj2; subst hz
            have hr := walkCost_pos P3_23 r
            simp only [walkCost, P3_23_wt_10, P3_23_wt_01]; nlinarith
        · have hq := walkCost_pos P3_23 q
          simp only [walkCost, P3_23_wt_12]; nlinarith
  have hc20 : cost P3_23 2 0 = 6 := by
    apply le_antisymm
    · have h := cost_le_walkCost P3_23
        (SimpleGraph.Walk.cons (show P3_23.graph.Adj 0 1 by simp [P3_23])
          (SimpleGraph.Walk.cons (show P3_23.graph.Adj 1 2 by simp [P3_23]) .nil))
      simpa [walkCost, P3_23_wt_01, P3_23_wt_12] using h
    · rcases cost_attained P3_23 2 0 with ⟨p, hp⟩
      rw [← hp]
      cases p with
      | @cons _ w _ hadj q =>
        have hw := P3_23_adj_0 hadj; subst hw
        cases q with
        | @cons _ z _ hadj2 r =>
          have hr := walkCost_pos P3_23 r
          rcases P3_23_adj_1 hadj2 with rfl | rfl
          · cases r with
            | @cons _ z2 _ hadj3 s =>
              have hz2 := P3_23_adj_0 hadj3; subst hz2
              have hs := walkCost_pos P3_23 s
              simp only [walkCost, P3_23_wt_01, P3_23_wt_10]; nlinarith
          · simp only [walkCost, P3_23_wt_01, P3_23_wt_12]; nlinarith
  have hR1 : R_root P3_23 1 = 3 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun v _ => by
        fin_cases v <;> simp [hc10, cost_self, hc12]
    · have := cost_le_R_root P3_23 1 2; rwa [hc12] at this
  have hR0 : R_root P3_23 0 = 6 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun v _ => by
        fin_cases v <;> simp [cost_self, hc01, hc02]
    · have := cost_le_R_root P3_23 0 2; rwa [hc02] at this
  have hR2 : R_root P3_23 2 = 6 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun v _ => by
        fin_cases v <;> simp [hc20, hc21, cost_self]
    · have := cost_le_R_root P3_23 2 0; rwa [hc20] at this
  have hRg : R_glob P3_23 = 6 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun y _ => by fin_cases y <;> simp [hR0, hR1, hR2]
    · have := R_root_le_R_glob P3_23 0; rwa [hR0] at this
  exact ⟨hR1, hR0, hR2, hRg⟩

end WeightedPebbling.Examples
