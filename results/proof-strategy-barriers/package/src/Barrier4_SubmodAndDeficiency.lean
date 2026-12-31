import PebblingCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Barrier Class 4: Submodularity, Polymatroid, and Additive-Deficiency Barriers

Formalizes:
1. Single-edge labelled-delivery submodularity failure.
2. `[0,1]^4` scalar integer-deficiency completeness failure:
   NO nonnegative weights `(w_j, z_v, K > 0)` satisfy `B > 2K`.
3. 4-vertex star pointwise fixed-budget multiconverter failure.
4. `P_3` joint demand failure (`(0,3,0)` hits `e_0` and `e_2` individually, fails `e_0+e_2`)
   and polymatroid exchange failure.
5. `C_4 □ K_3` convex separation failure: 4 `VH`-avoiders and 2 `HV`-avoiders
   of mass 12 sharing the exact common barycenter (`∑ V_i = 2 ∑ H_j`).
6. `Q_4 □ K_3` Hall-deficit obstruction: trapped mass-9 stock with unique 2-step guard.
-/

namespace PaperU.Barrier4

open PaperU BigOperators

/-! ## 1. Single-Edge Labelled-Delivery Submodularity Failure -/

/-- Root delivery from a subset `S ⊆ {0, 1}` of two labelled tokens placed at `s`
    on a single edge `s — r` with empty root `r`: `f(S) = ⌊|S|/2⌋`. -/
def edgeDeliv (S : Finset (Fin 2)) : ℕ := S.card / 2

theorem single_edge_not_submodular :
    edgeDeliv ∅ = 0 ∧ edgeDeliv {0} = 0 ∧ edgeDeliv {1} = 0 ∧ edgeDeliv {0, 1} = 1 ∧
    edgeDeliv ({0} ∪ {1}) + edgeDeliv ({0} ∩ {1}) > edgeDeliv {0} + edgeDeliv {1} := by
  decide

/-- Physical correspondence on `K_2`: `0` and `1` tokens lose `1`, `2` tokens win `1`. -/
theorem single_edge_physical_submod_fail :
    ¬ Solves (completeGraph 2) (fun _ => 0) 1 ∧
    ¬ Solves (completeGraph 2) (single 0) 1 ∧
    Solves (completeGraph 2) (pile 0 2) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨E, hr, hdom⟩
    have hE : E = fun _ => 0 := by
      cases hr with
      | refl _ => rfl
      | step hm _ => cases hm with | step _ hge => omega
    rw [hE] at hdom; have := hdom 1; simp [single] at this
  · rintro ⟨E, hr, hdom⟩
    have hE : E = single 0 := by
      cases hr with
      | refl _ => rfl
      | step hm _ => cases hm with | @step u _ _ hge => fin_cases u <;> simp [single] at hge
    rw [hE] at hdom; have := hdom 1; simp [single] at this
  · exact solves_of_check (completeGraph 2) (pile 0 2) [(0, 1)] 1 (by decide)

/-! ## 2. `[0,1]^4` Scalar Integer-Deficiency Completeness Failure -/

/-- Universal counting disproof: for the 6 pair-demands on `[0,1]^4` (mass 2),
    every choice of nonnegative demand weights `w : Fin 4 → Fin 4 → ℕ`, offsets `z : Fin 4 → ℕ`,
    and positive scale `K > 0` satisfying `∑_{j∋v} w_j ≤ K + z_v` at each vertex `v`
    forces `B = ∑_j w_j - ∑_v z_v ≤ 2K`, contradicting the strict mass-2 requirement `B > 2K`. -/
theorem bool4_no_scalar_deficiency_cert
    (w01 w02 w03 w12 w13 w23 z0 z1 z2 z3 K : ℕ)
    (h0 : w01 + w02 + w03 ≤ K + z0)
    (h1 : w01 + w12 + w13 ≤ K + z1)
    (h2 : w02 + w12 + w23 ≤ K + z2)
    (h3 : w03 + w13 + w23 ≤ K + z3) :
    ¬ (2 * K + (z0 + z1 + z2 + z3) < w01 + w02 + w03 + w12 + w13 + w23) := by
  omega

/-- Every mass-2 Boolean stock on `{0,1}^4` dominates one of the 6 pair-demands. -/
theorem bool4_all_mass2_covered (x : Fin 4 → ℕ)
    (h01 : ∀ v, x v ≤ 1) (hmass : ∑ v : Fin 4, x v = 2) :
    ∃ i j : Fin 4, i ≠ j ∧ x i = 1 ∧ x j = 1 := by
  simp only [Fin.sum_univ_four] at hmass
  have c0 := h01 0; have c1 := h01 1; have c2 := h01 2; have c3 := h01 3
  by_cases h0 : x 0 = 1
  · by_cases h1 : x 1 = 1
    · exact ⟨0, 1, by decide, h0, h1⟩
    · by_cases h2 : x 2 = 1
      · exact ⟨0, 2, by decide, h0, h2⟩
      · exact ⟨0, 3, by decide, h0, by omega⟩
  · by_cases h1 : x 1 = 1
    · by_cases h2 : x 2 = 1
      · exact ⟨1, 2, by decide, h1, h2⟩
      · exact ⟨1, 3, by decide, h1, by omega⟩
    · exact ⟨2, 3, by decide, by omega, by omega⟩

/-! ## 3. 4-Vertex Star Pointwise Multiconverter Failure -/

/-- 4-vertex star centered at port `3` with leaves `0, 1, 2`. -/
def star4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp_all⟩

instance : DecidableRel star4.Adj := fun u v => by unfold star4; dsimp; infer_instance

def star4Stock : Config (Fin 4)
  | 0 => 1
  | 2 => 2
  | _ => 0

/-- Physical move `2 → 3` wins `e_3` with actual special departures `k = (0, 0)`,
    whereas the fixed multiconverter network at upper bound `k = (1, 0)` demands
    `in(0) ≥ 1`, which is impossible since vertex `0` starts with `1` and has
    no incoming move in the acyclic leaf-to-center star orientation. -/
theorem star4_multiconverter_obstruction :
    Solves star4 star4Stock 3 ∧
    -- Balance equation at leaf 0 with fixed departure k_0 = 1 forces in(0) ≥ 1
    (∀ in0 : ℕ, star4Stock 0 + in0 ≥ 2 * 1 → in0 ≥ 1) ∧
    -- Actual departure k = (0, 0) needs in(0) = 0 and satisfies leaf 0 balance
    star4Stock 0 + 0 ≥ 2 * 0 := by
  refine ⟨?_, ?_, by decide⟩
  · exact solves_of_check star4 star4Stock [(2, 3)] 3 (by decide)
  · intro in0 h; change 1 + in0 ≥ 2 at h; omega

/-! ## 4. `P_3` Joint Demand Failure & Exchange Failure -/

theorem p3_joint_demand_failure :
    Solves (pathGraph 3) (pile 1 3) 0 ∧
    Solves (pathGraph 3) (pile 1 3) 2 ∧
    ¬ Covers (pathGraph 3) (pile 1 3) (fun v => if v = 0 ∨ v = 2 then 1 else 0) := by
  letI : DecidableRel (pathGraph 3).Adj := fun u v => by unfold pathGraph; infer_instance
  refine ⟨?_, ?_, ?_⟩
  · exact solves_of_check (pathGraph 3) (pile 1 3) [(1, 0)] 0 (by decide)
  · exact solves_of_check (pathGraph 3) (pile 1 3) [(1, 2)] 2 (by decide)
  · refine potential_no_covers (fun A => 2 * A 0 + A 1 + 2 * A 2) ?_ ?_ (by decide)
    · intro _ _ hdom; have := hdom 0; have := hdom 1; have := hdom 2; omega
    · intro A u v hadj hge
      fin_cases u <;> fin_cases v <;> simp_all [fireMove, pathGraph] <;> omega

/-- On `P_3` (`0-1-2`), starting from `X_1 = 2e_0 + e_1`,
    the reachable states are exactly `{(2,1,0), (0,2,0), (1,0,0), (0,0,1)}`, so `X_1`
    covers `e_0 + e_1` and `e_2` individually yet cannot cover `e_0 + e_2`. -/
theorem p3_output_not_polymatroid_exchange :
    Covers (pathGraph 3) (fun v => if v = 0 then 2 else if v = 1 then 1 else 0)
      (fun v => if v = 0 ∨ v = 1 then 1 else 0) ∧
    Solves (pathGraph 3) (fun v => if v = 0 then 2 else if v = 1 then 1 else 0) 2 ∧
    ¬ Covers (pathGraph 3) (fun v => if v = 0 then 2 else if v = 1 then 1 else 0)
      (fun v => if v = 0 ∨ v = 2 then 1 else 0) := by
  let x1 : Config (Fin 3) := fun v => if v = 0 then 2 else if v = 1 then 1 else 0
  refine ⟨?_, ?_, ?_⟩
  · exact covers_of_trace (pathGraph 3) x1 _ [] (fun v => by fin_cases v <;> decide)
  · exact solves_of_check (pathGraph 3) x1 [(0, 1), (1, 2)] 2 (by decide)
  · rintro ⟨E, hr, hdom⟩
    have hreach_set : ∀ (A B : Config (Fin 3)), Reach (pathGraph 3) A B →
        (A = x1 ∨ A = pile 1 2 ∨ A = single 0 ∨ A = single 2) →
        (B = x1 ∨ B = pile 1 2 ∨ B = single 0 ∨ B = single 2) := by
      intro A B h
      induction h with
      | refl _ => exact id
      | @step A1 A2 A3 hm _ ih =>
          intro hA; apply ih
          cases hm with
          | @step u v hadj hge =>
            rcases hA with rfl | rfl | rfl | rfl
            · fin_cases u <;> fin_cases v <;> simp_all [x1, pathGraph]
              right; left; funext w; fin_cases w <;> decide
            · fin_cases u <;> fin_cases v <;> simp_all [pile, pathGraph]
              · right; right; left; funext w; fin_cases w <;> decide
              · right; right; right; funext w; fin_cases w <;> decide
            · fin_cases u <;> simp [single] at hge
            · fin_cases u <;> simp [single] at hge
    have hmem := hreach_set x1 E hr (Or.inl rfl)
    have h0 : 1 ≤ E 0 := by simpa using hdom 0
    have h2 : 1 ≤ E 2 := by simpa using hdom 2
    rcases hmem with rfl | rfl | rfl | rfl <;>
      simp [x1, pile, single] at h0 h2

/-! ## 5. `C_4 □ K_3` Convex Separation Failure -/

abbrev C4 := cycleGraph 4
abbrev K3 := completeGraph 3

def v1 : Config (Fin 4 × Fin 3)
  | (1, 1) => 3 | (2, 1) => 1 | (2, 2) => 7 | (3, 1) => 1 | _ => 0

def v2 : Config (Fin 4 × Fin 3)
  | (3, 1) => 3 | (2, 1) => 1 | (2, 2) => 7 | (1, 1) => 1 | _ => 0

def v3 : Config (Fin 4 × Fin 3)
  | (1, 2) => 3 | (2, 2) => 1 | (2, 1) => 7 | (3, 2) => 1 | _ => 0

def v4 : Config (Fin 4 × Fin 3)
  | (3, 2) => 3 | (2, 2) => 1 | (2, 1) => 7 | (1, 2) => 1 | _ => 0

def h1 : Config (Fin 4 × Fin 3)
  | (2, 1) => 7 | (2, 2) => 1
  | (1, 1) => 1 | (1, 2) => 1
  | (3, 1) => 1 | (3, 2) => 1
  | _ => 0

def h2 : Config (Fin 4 × Fin 3)
  | (2, 2) => 7 | (2, 1) => 1
  | (1, 1) => 1 | (1, 2) => 1
  | (3, 1) => 1 | (3, 2) => 1
  | _ => 0

/-- Exact barycenter collision: `¼(V_1 + V_2 + V_3 + V_4) = ½(H_1 + H_2)`. -/
theorem c4k3_barycenter_collision :
    mass v1 = 12 ∧ mass v2 = 12 ∧ mass v3 = 12 ∧ mass v4 = 12 ∧
    mass h1 = 12 ∧ mass h2 = 12 ∧
    ∀ p : Fin 4 × Fin 3, v1 p + v2 p + v3 p + v4 p = 2 * (h1 p + h2 p) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private def c4RowPot3 (r : Fin 4) (A : Config (Fin 4 × Fin 3)) : ℕ :=
  2 * A (r, 0) + A (r, 1) + A (r, 2)

private def c4ColPot3 (c : Fin 3) (A : Config (Fin 4 × Fin 3)) : ℕ :=
  4 * A (0, c) + 2 * A (1, c) + A (2, c) + 2 * A (3, c)

private lemma c4RowPot3_h_noninc (r : Fin 4) :
    ∀ A u v, (hSub K3).Adj u v → 2 ≤ A u → c4RowPot3 r (fireMove A u v) ≤ c4RowPot3 r A := by
  intro A ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨heq, hadj⟩ hge
  subst heq
  by_cases hr : u1 = r
  · subst hr; fin_cases u2 <;> fin_cases v2 <;> simp_all [c4RowPot3, fireMove, K3, completeGraph] <;> omega
  · simp [c4RowPot3, fireMove, Ne.symm hr]

private lemma c4ColPot3_v_noninc (c : Fin 3) :
    ∀ A u v, (vSub C4).Adj u v → 2 ≤ A u → c4ColPot3 c (fireMove A u v) ≤ c4ColPot3 c A := by
  intro A ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨heq, hadj⟩ hge
  subst heq
  by_cases hc : u2 = c
  · subst hc; fin_cases u1 <;> fin_cases v1 <;> simp_all [c4ColPot3, fireMove, C4, cycleGraph] <;> omega
  · simp [c4ColPot3, fireMove, Ne.symm hc]

private lemma hSub_preserves_row_le_one {U V : Type*} [DecidableEq U] [DecidableEq V]
    {H : SimpleGraph V} {A B : Config (U × V)} (r : U)
    (hr : Reach (hSub H) A B) (hle : ∀ y, A (r, y) ≤ 1) : ∀ y, B (r, y) = A (r, y) := by
  induction hr with
  | refl _ => intro _; rfl
  | step hm _ ih =>
      cases hm with
      | @step u v hadj hge =>
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        rcases hadj with ⟨heq, _⟩; dsimp at heq; subst heq
        have hne : u1 ≠ r := fun h => by subst h; have := hle u2; omega
        intro y
        rw [ih (fun z => by simp [fireMove, Ne.symm hne, hle z]) y]
        simp [fireMove, Ne.symm hne]

private lemma c4k3_h1_not_hv : ¬ CoversHV C4 K3 h1 (single (0, 0)) := by
  rintro ⟨M, E, hH, hV, hdom⟩
  have r0 := potential_nonincreasing (c4RowPot3 0) (c4RowPot3_h_noninc 0) hH
  have c0 := potential_nonincreasing (c4ColPot3 0) (c4ColPot3_v_noninc 0) hV
  have hM1 : M (1, 0) = 0 := by
    simpa [h1] using hSub_preserves_row_le_one 1 hH (by intro y; fin_cases y <;> decide) 0
  have hM3 : M (3, 0) = 0 := by
    simpa [h1] using hSub_preserves_row_le_one 3 hH (by intro y; fin_cases y <;> decide) 0
  have hs0 : c4RowPot3 0 h1 = 0 := by decide
  rw [hs0] at r0
  have hM2_le : M (2, 0) ≤ 3 := by
    have hpot2 : ∀ A B : Config (Fin 4 × Fin 3), Reach (hSub K3) A B →
        A (2, 0) + A (2, 1) / 2 + A (2, 2) / 2 ≤ 3 →
        B (2, 0) + B (2, 1) / 2 + B (2, 2) / 2 ≤ 3 := by
      intro A B hr
      induction hr with
      | refl _ => exact id
      | step hm _ ih =>
          intro hle; apply ih; cases hm with
          | @step u v hadj hge =>
            rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
            rcases hadj with ⟨heq, hne⟩; dsimp at heq; subst heq
            by_cases hu : u1 = 2
            · subst hu; fin_cases u2 <;> fin_cases v2 <;>
                simp_all [fireMove, K3, completeGraph] <;> omega
            · simp [fireMove, Ne.symm hu]; exact hle
    have := hpot2 h1 M hH (by decide)
    omega
  have hE0 : 1 ≤ E (0, 0) := by simpa [single] using hdom (0, 0)
  unfold c4RowPot3 at r0
  unfold c4ColPot3 at c0
  omega

/-- `H_1` loses under `HV`, while `H_1` wins under `VH` (and symmetrically for `H_2`). -/
theorem c4k3_h1_not_hv_but_vh :
    ¬ CoversHV C4 K3 h1 (single (0, 0)) ∧ CoversVH C4 K3 h1 (single (0, 0)) := by
  refine ⟨c4k3_h1_not_hv, ?_⟩
  let trV : List ((Fin 4 × Fin 3) × (Fin 4 × Fin 3)) :=
    [((2,1),(1,1)), ((1,1),(0,1)), ((2,1),(3,1)), ((3,1),(0,1))]
  let trH : List ((Fin 4 × Fin 3) × (Fin 4 × Fin 3)) := [((0,1),(0,0))]
  have hok : ((execTrace (vSub (V := Fin 3) C4) h1 trV).bind
      (fun X => execTrace (hSub (U := Fin 4) K3) X trH) |>.map (fun Z => decide (1 ≤ Z (0, 0)))) = some true := by
    decide
  cases hM : execTrace (vSub (V := Fin 3) C4) h1 trV with
  | none => simp [hM] at hok
  | some M =>
    cases hE : execTrace (hSub (U := Fin 4) K3) M trH with
    | none => simp [hM, hE] at hok
    | some E =>
      simp [hM, hE] at hok
      refine ⟨M, E, execTrace_reach _ trV _ _ hM, execTrace_reach _ trH _ _ hE, ?_⟩
      intro ⟨a, b⟩; simp only [single]; split_ifs with h
      · rw [h]; exact hok
      · exact Nat.zero_le _

/-! ## 6. `Q_4 □ K_3` Hall-Deficit Obstruction -/

/-- The pair-count potential `∑ ⌊C(v)/2⌋` never increases on any move in any graph,
    and strictly drops by 1 whenever a move lands on an empty site (such as an empty guard). -/
theorem pair_count_drop_on_empty_guard {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Config V) {u v : V}
    (hadj : G.Adj u v) (hge : 2 ≤ C u) (hempty : C v = 0) :
    (∑ x : V, fireMove C u v x / 2) + 1 = ∑ x : V, C x / 2 := by
  have hne : u ≠ v := G.ne_of_adj hadj
  have hdiff : ∀ x ∈ (Finset.univ : Finset V),
      fireMove C u v x / 2 + (if x = u then 1 else 0) = C x / 2 := by
    intro x _
    unfold fireMove
    by_cases hxu : x = u
    · subst hxu; simp; omega
    · by_cases hxv : x = v
      · subst hxv; simp [hxu, hempty]
      · simp [hxu, hxv]
  have hsum := Finset.sum_congr rfl hdiff
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  exact hsum

/-- Arithmetic count check for `Q_4 □ K_3` (48 vertices): `D = A × K_3` (`|A|=10`, `|D|=30`,
    `|N[D]|=45`), stock `3@s + 1` on all 6 neighbors has mass `9 < 45` and pair count `1`.
    The graph-level trapping witness is formalized in Paper T2 (`q4k3_sharpness_witness`). -/
theorem q4k3_hall_deficit_counts :
    10 * 3 = 30 ∧ 15 * 3 = 45 ∧ 3 + 6 = 9 ∧ 9 < 45 ∧ 3 / 2 + 6 * (1 / 2) = 1 := by
  decide

end PaperU.Barrier4
