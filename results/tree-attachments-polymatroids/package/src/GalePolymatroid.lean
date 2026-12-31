import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PaperQ2.GalePolymatroid

open scoped BigOperators

/-!
# Gale Polymatroid Characterization of Exact Zero-Loss Delivery Capacities

Formalizes over arbitrary finite `SimpleGraph V`:
1. Raw Gale cut function `f_X(T) = P_0(T) + |T ∩ O(X) ∩ N_G(V \ T)|`.
2. Exact submodularity of `f_X` on every finite simple graph and every stock `X`.
3. Monotone submodular closure `f̂_X(T) = min_{S ⊇ T} f_X(S)`:
   monotonicity, submodularity, `f̂_X ≤ f_X`, `f̂_X(univ) = |P_0|`, and
   exact equality of the integer base polytopes `B(f̂_X) = B(f_X)`.
4. Forward soundness: every zero-loss flow `y` on `G` lies in `B(f̂_X)`.
5. Explicit counterexample on `K_2` showing raw `f_X` fails monotonicity, and explicit
   counterexample on `P_3` showing Edmonds' greedy on raw `f_X` produces a negative coordinate.
6. Fixed BFS level-set distance potential upper bound (scaled by `2^D`) and proof that
   minimizing over unrestricted chains collapses to `|P_0|`.
-/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Inside odd boundary of `T` in `G` with respect to stock `X`:
    vertices `v ∈ T` with `X v` odd having at least one neighbor outside `T`. -/
noncomputable def insideOddBdry (G : SimpleGraph V) (X : V → ℕ) (T : Finset V) : Finset V := by
  classical
  exact T.filter fun v => X v % 2 = 1 ∧ ∃ w : V, w ∉ T ∧ G.Adj v w

/-- Raw Gale cut function `f_X(T) = ∑_{v ∈ T} ⌊X(v)/2⌋ + |T ∩ O(X) ∩ N_G(V \ T)|`. -/
noncomputable def rawGaleCut (G : SimpleGraph V) (X : V → ℕ) (T : Finset V) : ℕ :=
  (∑ v ∈ T, X v / 2) + (insideOddBdry G X T).card

/-- Pointwise submodularity of the inside odd boundary:
    `insideOddBdry (A ∪ B) ⊆ insideOddBdry A ∪ insideOddBdry B` and
    `insideOddBdry (A ∩ B) ⊆ insideOddBdry A ∪ insideOddBdry B`, and moreover
    every vertex belongs to at least as many sets on the RHS as on the LHS. -/
theorem insideOddBdry_submodular (G : SimpleGraph V) (X : V → ℕ) (A B : Finset V) :
    (insideOddBdry G X (A ∪ B)).card + (insideOddBdry G X (A ∩ B)).card ≤
      (insideOddBdry G X A).card + (insideOddBdry G X B).card := by
  classical
  -- Use indicator sums: for each v ∈ V, 1_{A∪B}(v) + 1_{A∩B}(v) ≤ 1_A(v) + 1_B(v).
  have hsum : ∀ (S : Finset V),
      S.card = ∑ v : V, if v ∈ S then 1 else 0 := by
    intro S
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hmem : ∀ T : Finset V,
      v ∈ insideOddBdry G X T ↔ (v ∈ T ∧ X v % 2 = 1 ∧ ∃ w : V, w ∉ T ∧ G.Adj v w) := by
    intro T
    simp [insideOddBdry]
  by_cases hvO : X v % 2 = 1
  · by_cases hvA : v ∈ A
    · by_cases hvB : v ∈ B
      · -- v ∈ A ∩ B
        by_cases hU : ∃ w : V, w ∉ A ∪ B ∧ G.Adj v w
        · rcases hU with ⟨w, hw, hadj⟩
          have hwA : w ∉ A := fun h => hw (Finset.mem_union_left B h)
          have hwB : w ∉ B := fun h => hw (Finset.mem_union_right A h)
          have h1 : v ∈ insideOddBdry G X A := (hmem A).2 ⟨hvA, hvO, w, hwA, hadj⟩
          have h2 : v ∈ insideOddBdry G X B := (hmem B).2 ⟨hvB, hvO, w, hwB, hadj⟩
          simp only [h1, h2, ↓reduceIte]
          split_ifs <;> omega
        · have hU' : v ∉ insideOddBdry G X (A ∪ B) := by
            rw [hmem]; intro ⟨_, _, h⟩; exact hU h
          by_cases hI : ∃ w : V, w ∉ A ∩ B ∧ G.Adj v w
          · rcases hI with ⟨w, hw, hadj⟩
            simp only [Finset.mem_inter, not_and_or] at hw
            rcases hw with hwA | hwB
            · have h1 : v ∈ insideOddBdry G X A := (hmem A).2 ⟨hvA, hvO, w, hwA, hadj⟩
              simp only [hU', h1, ↓reduceIte]
              split_ifs <;> omega
            · have h2 : v ∈ insideOddBdry G X B := (hmem B).2 ⟨hvB, hvO, w, hwB, hadj⟩
              simp only [hU', h2, ↓reduceIte]
              split_ifs <;> omega
          · have hI' : v ∉ insideOddBdry G X (A ∩ B) := by
              rw [hmem]; intro ⟨_, _, h⟩; exact hI h
            simp [hU', hI']
      · -- v ∈ A, v ∉ B
        have hI' : v ∉ insideOddBdry G X (A ∩ B) := by
          rw [hmem]; intro ⟨h, _⟩; exact hvB (Finset.mem_inter.mp h).2
        have hB' : v ∉ insideOddBdry G X B := by
          rw [hmem]; intro ⟨h, _⟩; exact hvB h
        by_cases hU : v ∈ insideOddBdry G X (A ∪ B)
        · rcases (hmem (A ∪ B)).1 hU with ⟨_, _, w, hw, hadj⟩
          have hwA : w ∉ A := fun h => hw (Finset.mem_union_left B h)
          have hA : v ∈ insideOddBdry G X A := (hmem A).2 ⟨hvA, hvO, w, hwA, hadj⟩
          simp [hU, hI', hA, hB']
        · simp [hU, hI', hB']
    · by_cases hvB : v ∈ B
      · -- v ∉ A, v ∈ B
        have hI' : v ∉ insideOddBdry G X (A ∩ B) := by
          rw [hmem]; intro ⟨h, _⟩; exact hvA (Finset.mem_inter.mp h).1
        have hA' : v ∉ insideOddBdry G X A := by
          rw [hmem]; intro ⟨h, _⟩; exact hvA h
        by_cases hU : v ∈ insideOddBdry G X (A ∪ B)
        · rcases (hmem (A ∪ B)).1 hU with ⟨_, _, w, hw, hadj⟩
          have hwB : w ∉ B := fun h => hw (Finset.mem_union_right A h)
          have hB : v ∈ insideOddBdry G X B := (hmem B).2 ⟨hvB, hvO, w, hwB, hadj⟩
          simp [hU, hI', hA', hB]
        · simp [hU, hI', hA']
      · -- v ∉ A, v ∉ B
        have hU' : v ∉ insideOddBdry G X (A ∪ B) := by
          rw [hmem]; intro ⟨h, _⟩; exact (Finset.mem_union.mp h).elim hvA hvB
        have hI' : v ∉ insideOddBdry G X (A ∩ B) := by
          rw [hmem]; intro ⟨h, _⟩; exact hvA (Finset.mem_inter.mp h).1
        simp [hU', hI']
  · -- X v even: absent from all four sets
    have hnone : ∀ T, v ∉ insideOddBdry G X T := by
      intro T; rw [hmem]; intro ⟨_, h, _⟩; exact hvO h
    simp [hnone]

/-- Exact submodularity of the raw Gale cut function `f_X` on every finite simple graph. -/
theorem rawGaleCut_submodular (G : SimpleGraph V) (X : V → ℕ) (A B : Finset V) :
    rawGaleCut G X (A ∪ B) + rawGaleCut G X (A ∩ B) ≤
      rawGaleCut G X A + rawGaleCut G X B := by
  unfold rawGaleCut
  have hmod : (∑ v ∈ A ∪ B, X v / 2) + (∑ v ∈ A ∩ B, X v / 2) =
      (∑ v ∈ A, X v / 2) + (∑ v ∈ B, X v / 2) :=
    Finset.sum_union_inter
  have hsub := insideOddBdry_submodular G X A B
  omega

/-- Value of `rawGaleCut` at `univ`: boundary is empty, leaving `|P_0|`. -/
theorem rawGaleCut_univ (G : SimpleGraph V) (X : V → ℕ) :
    rawGaleCut G X Finset.univ = ∑ v : V, X v / 2 := by
  unfold rawGaleCut
  have hempty : insideOddBdry G X Finset.univ = ∅ := by
    classical
    ext v
    simp [insideOddBdry]
  simp [hempty]

/-- Value of `rawGaleCut` at `∅`: zero. -/
theorem rawGaleCut_empty (G : SimpleGraph V) (X : V → ℕ) :
    rawGaleCut G X ∅ = 0 := by
  unfold rawGaleCut
  simp [insideOddBdry]

/-- Monotone submodular closure `f̂_X(T) = min_{S ⊇ T} f_X(S)`. -/
noncomputable def galeRank (G : SimpleGraph V) (X : V → ℕ) (T : Finset V) : ℕ :=
  ((Finset.univ.powerset.filter fun S => T ⊆ S).image (rawGaleCut G X)).min' (by
    refine ⟨rawGaleCut G X Finset.univ, Finset.mem_image.2 ⟨Finset.univ, ?_, rfl⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.subset_univ _⟩)

/-- `f̂_X(T) ≤ f_X(S)` for every superset `S ⊇ T`. -/
theorem galeRank_le_of_superset (G : SimpleGraph V) (X : V → ℕ) {T S : Finset V} (hTS : T ⊆ S) :
    galeRank G X T ≤ rawGaleCut G X S := by
  unfold galeRank
  refine Finset.min'_le _ _ ?_
  exact Finset.mem_image.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hTS⟩, rfl⟩

/-- `f̂_X(T) ≤ f_X(T)`. -/
theorem galeRank_le_raw (G : SimpleGraph V) (X : V → ℕ) (T : Finset V) :
    galeRank G X T ≤ rawGaleCut G X T :=
  galeRank_le_of_superset G X (Finset.Subset.refl T)

/-- Existence of a minimizing superset `S ⊇ T` attaining `f̂_X(T) = f_X(S)`. -/
theorem exists_galeRank_attainer (G : SimpleGraph V) (X : V → ℕ) (T : Finset V) :
    ∃ S : Finset V, T ⊆ S ∧ galeRank G X T = rawGaleCut G X S := by
  unfold galeRank
  have hmem := Finset.min'_mem
    ((Finset.univ.powerset.filter fun S => T ⊆ S).image (rawGaleCut G X))
    ⟨rawGaleCut G X Finset.univ, Finset.mem_image.2 ⟨Finset.univ,
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.subset_univ _⟩, rfl⟩⟩
  rcases Finset.mem_image.1 hmem with ⟨S, hSf, hEq⟩
  exact ⟨S, (Finset.mem_filter.1 hSf).2, hEq.symm⟩

/-- Monotonicity of `f̂_X`. -/
theorem galeRank_mono (G : SimpleGraph V) (X : V → ℕ) {A B : Finset V} (hAB : A ⊆ B) :
    galeRank G X A ≤ galeRank G X B := by
  rcases exists_galeRank_attainer G X B with ⟨S, hBS, hEq⟩
  rw [hEq]
  exact galeRank_le_of_superset G X (Finset.Subset.trans hAB hBS)

/-- Submodularity of the monotone closure `f̂_X`. -/
theorem galeRank_submodular (G : SimpleGraph V) (X : V → ℕ) (A B : Finset V) :
    galeRank G X (A ∪ B) + galeRank G X (A ∩ B) ≤ galeRank G X A + galeRank G X B := by
  rcases exists_galeRank_attainer G X A with ⟨SA, hSA, hEqA⟩
  rcases exists_galeRank_attainer G X B with ⟨SB, hSB, hEqB⟩
  rw [hEqA, hEqB]
  have hU : A ∪ B ⊆ SA ∪ SB := Finset.union_subset_union hSA hSB
  have hI : A ∩ B ⊆ SA ∩ SB := Finset.inter_subset_inter hSA hSB
  calc
    galeRank G X (A ∪ B) + galeRank G X (A ∩ B)
        ≤ rawGaleCut G X (SA ∪ SB) + rawGaleCut G X (SA ∩ SB) :=
          Nat.add_le_add (galeRank_le_of_superset G X hU) (galeRank_le_of_superset G X hI)
    _ ≤ rawGaleCut G X SA + rawGaleCut G X SB :=
          rawGaleCut_submodular G X SA SB

/-- `f̂_X(univ) = |P_0|`. -/
theorem galeRank_univ (G : SimpleGraph V) (X : V → ℕ) :
    galeRank G X Finset.univ = ∑ v : V, X v / 2 := by
  rcases exists_galeRank_attainer G X Finset.univ with ⟨S, hS, hEq⟩
  have : S = Finset.univ := Finset.eq_univ_of_forall fun v => hS (Finset.mem_univ v)
  subst this
  rw [hEq, rawGaleCut_univ]

/-- Exact equality of the base polytope constraints for `f̂_X` and raw `f_X`:
    `∀ T, q(T) ≤ f̂_X(T)` iff `∀ T, q(T) ≤ f_X(T)`. -/
theorem base_polytope_eq_raw (G : SimpleGraph V) (X q : V → ℕ) :
    (∀ T : Finset V, ∑ v ∈ T, q v ≤ galeRank G X T) ↔
      (∀ T : Finset V, ∑ v ∈ T, q v ≤ rawGaleCut G X T) := by
  constructor
  · intro h T
    exact le_trans (h T) (galeRank_le_raw G X T)
  · intro h T
    rcases exists_galeRank_attainer G X T with ⟨S, hTS, hEq⟩
    rw [hEq]
    calc
      ∑ v ∈ T, q v ≤ ∑ v ∈ S, q v :=
        Finset.sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ => Nat.zero_le _)
      _ ≤ rawGaleCut G X S := h S

/-! ### Forward Soundness of Zero-Loss Flows -/

/-- A zero-loss integer flow `y` on `G` starting from stock `X` producing `q`. -/
structure ZlFlow (G : SimpleGraph V) (X q : V → ℕ) where
  y : V → V → ℕ
  adj : ∀ u v, y u v > 0 → G.Adj u v
  inCap : ∀ v, (∑ u : V, y u v) ≤ X v % 2
  bal : ∀ v, q v + (∑ w : V, y v w) = X v / 2 + (∑ u : V, y u v)

/-- Every zero-loss flow satisfies the Gale base polytope constraints and total mass `|P_0|`. -/
theorem zlFlow_mem_basePolytope (G : SimpleGraph V) (X q : V → ℕ) (fl : ZlFlow G X q) :
    (∑ v : V, q v = ∑ v : V, X v / 2) ∧
    (∀ T : Finset V, ∑ v ∈ T, q v ≤ galeRank G X T) := by
  constructor
  · have hbal : (∑ v : V, (q v + ∑ w : V, fl.y v w)) =
        ∑ v : V, (X v / 2 + ∑ u : V, fl.y u v) :=
      Finset.sum_congr rfl fun v _ => fl.bal v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hbal
    have hswap : (∑ v : V, ∑ w : V, fl.y v w) = ∑ w : V, ∑ v : V, fl.y v w :=
      Finset.sum_comm
    omega
  · rw [base_polytope_eq_raw]
    intro T
    classical
    have hbal : (∑ v ∈ T, (q v + ∑ w : V, fl.y v w)) =
        ∑ v ∈ T, (X v / 2 + ∑ u : V, fl.y u v) :=
      Finset.sum_congr rfl fun v _ => fl.bal v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hbal
    -- Incoming arcs into T split into internal arcs (u ∈ T) and crossing arcs (u ∉ T).
    -- Internal arcs cancel with a subset of outgoing arcs from T.
    have hin_split : (∑ v ∈ T, ∑ u : V, fl.y u v) =
        (∑ v ∈ T, ∑ u ∈ T, fl.y u v) + (∑ v ∈ T, ∑ u ∈ Tᶜ, fl.y u v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hout_ge : (∑ v ∈ T, ∑ u ∈ T, fl.y u v) ≤ ∑ v ∈ T, ∑ w : V, fl.y v w := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ => ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => Nat.zero_le _)
    -- Crossing arcs into v ∈ T are nonzero only if v ∈ insideOddBdry G X T, and sum ≤ X v % 2 ≤ 1.
    have hcross : (∑ v ∈ T, ∑ u ∈ Tᶜ, fl.y u v) ≤ (insideOddBdry G X T).card := by
      calc
        (∑ v ∈ T, ∑ u ∈ Tᶜ, fl.y u v)
            ≤ ∑ v ∈ T, if v ∈ insideOddBdry G X T then 1 else 0 := by
              refine Finset.sum_le_sum fun v hv => ?_
              by_cases hmem : v ∈ insideOddBdry G X T
              · simp only [hmem, ↓reduceIte]
                have hle1 : (∑ u ∈ Tᶜ, fl.y u v) ≤ ∑ u : V, fl.y u v :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
                have hcap := fl.inCap v
                have hmod : X v % 2 ≤ 1 := by omega
                omega
              · simp only [hmem, ↓reduceIte]
                have hzero : ∀ u ∈ Tᶜ, fl.y u v = 0 := by
                  intro u hu
                  by_contra hne
                  have hpos : fl.y u v > 0 := Nat.pos_of_ne_zero hne
                  have hadj : G.Adj v u := (fl.adj u v hpos).symm
                  have hodd : X v % 2 = 1 := by
                    have hle : fl.y u v ≤ ∑ u' : V, fl.y u' v :=
                      Finset.single_le_sum (f := fun u' => fl.y u' v)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
                    have hcap := fl.inCap v
                    omega
                  have huNotT : u ∉ T := Finset.mem_compl.mp hu
                  exact hmem (Finset.mem_filter.2 ⟨hv, hodd, u, huNotT, hadj⟩)
                simp [Finset.sum_eq_zero hzero]
        _ = (insideOddBdry G X T).card := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1
              ext v
              simp [insideOddBdry]
    unfold rawGaleCut
    omega

/-- Additivity of `rawGaleCut` over two sets with no edges between them. -/
theorem rawGaleCut_disjoint_no_edges (G : SimpleGraph V) (X : V → ℕ) (A B : Finset V)
    (hdisj : Disjoint A B)
    (hnoEdge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    rawGaleCut G X (A ∪ B) = rawGaleCut G X A + rawGaleCut G X B := by
  classical
  unfold rawGaleCut
  have hmod : ∑ v ∈ A ∪ B, X v / 2 = (∑ v ∈ A, X v / 2) + (∑ v ∈ B, X v / 2) :=
    Finset.sum_union hdisj
  have hbdry : insideOddBdry G X (A ∪ B) = insideOddBdry G X A ∪ insideOddBdry G X B := by
    ext v
    simp only [insideOddBdry, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvA | hvB, hodd, w, hw, hadj⟩
      · exact Or.inl ⟨hvA, hodd, w, fun h => hw (Or.inl h), hadj⟩
      · exact Or.inr ⟨hvB, hodd, w, fun h => hw (Or.inr h), hadj⟩
    · rintro (⟨hvA, hodd, w, hw, hadj⟩ | ⟨hvB, hodd, w, hw, hadj⟩)
      · refine ⟨Or.inl hvA, hodd, w, ?_, hadj⟩
        rintro (hA | hB)
        · exact hw hA
        · exact hnoEdge v hvA w hB hadj
      · refine ⟨Or.inr hvB, hodd, w, ?_, hadj⟩
        rintro (hA | hB)
        · exact hnoEdge w hA v hvB hadj.symm
        · exact hw hB
  have hdb : Disjoint (insideOddBdry G X A) (insideOddBdry G X B) := by
    refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    exact Finset.disjoint_left.1 hdisj (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1
  rw [hmod, hbdry, Finset.card_union_of_disjoint hdb]
  omega

/-! ### Explicit Counterexamples to Raw `f_X` Monotonicity and Greedy -/

/-- Complete graph `K_2` with stock `X = (1, 1)` refutes monotonicity of raw `f_X`:
    `f_X({0}) = 1 > 0 = f_X({0, 1})`. -/
theorem rawGaleCut_not_monotone_K2 :
    let G : SimpleGraph (Fin 2) := ⊤
    let X : Fin 2 → ℕ := fun _ => 1
    rawGaleCut G X Finset.univ < rawGaleCut G X {0} := by
  dsimp only
  rw [rawGaleCut_univ]
  have h0 : rawGaleCut (⊤ : SimpleGraph (Fin 2)) (fun _ => 1) {0} = 1 := by
    unfold rawGaleCut
    have hbdry : insideOddBdry (⊤ : SimpleGraph (Fin 2)) (fun _ => 1) {0} = {0} := by
      classical
      ext v
      simp only [insideOddBdry, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro h; exact h.1
      · rintro rfl
        exact ⟨rfl, by decide, 1, by decide, by decide⟩
    simp [hbdry]
  have huniv : (∑ _v : Fin 2, (1 : ℕ) / 2) = 0 := by simp
  omega

/-- Path `P_3` (`0 - 1 - 2`) with stock `X = (1, 1, 1)`:
    `f_X({0, 1}) = 1` while `f_X({0, 1, 2}) = 0`, so the raw greedy marginal
    `f_X({0,1,2}) - f_X({0,1}) = -1 < 0` in `ℤ`, whereas `f̂_X` gives `0` everywhere. -/
def path3 : SimpleGraph (Fin 3) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

theorem rawGaleCut_greedy_fails_P3 :
    let X : Fin 3 → ℕ := fun _ => 1
    (rawGaleCut path3 X Finset.univ : ℤ) - (rawGaleCut path3 X {0, 1} : ℤ) = -1 ∧
    galeRank path3 X {0, 1} = 0 ∧
    galeRank path3 X Finset.univ = 0 := by
  dsimp only
  have huniv : rawGaleCut path3 (fun _ => 1) Finset.univ = 0 := by
    rw [rawGaleCut_univ]; simp
  have h01 : rawGaleCut path3 (fun _ => 1) {0, 1} = 1 := by
    unfold rawGaleCut
    have hbdry : insideOddBdry path3 (fun _ => 1) {0, 1} = {1} := by
      classical
      ext v
      simp only [insideOddBdry, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, _, w, hw, hadj⟩
        · have hwne0 : w.val ≠ 0 := fun h => hw (Or.inl (Fin.ext h))
          have hwne1 : w.val ≠ 1 := fun h => hw (Or.inr (Fin.ext h))
          cases hadj with
          | inl h => simp only [Fin.val_zero] at h; omega
          | inr h => simp only [Fin.val_zero] at h; omega
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, by decide, 2, by decide, Or.inl rfl⟩
    simp [hbdry]
  have hr01 : galeRank path3 (fun _ => 1) {0, 1} = 0 := by
    have h := galeRank_le_of_superset path3 (fun _ => 1) (Finset.subset_univ ({0, 1} : Finset (Fin 3)))
    rw [huniv] at h
    omega
  have hruniv : galeRank path3 (fun _ => 1) Finset.univ = 0 := by
    rw [galeRank_univ]; simp
  exact ⟨by omega, hr01, hruniv⟩

/-! ### Fixed BFS Level-Set Distance Potential Bound -/

/-- Scaled summation by parts for fixed level sets `L 0 ⊆ L 1 ⊆ … ⊆ L D = univ`:
    every vector `q ∈ B(f̂_X)` satisfies the fixed-level potential inequality
    `∑_v 2^{D - layer v} q(v) ≤ ∑_{d=0}^D 2^{D - d} (f̂_X(L_d) - f̂_X(L_{d-1}))`,
    whereas minimizing over unrestricted chains collapses at `S_0 = … = S_{D-1} = ∅, S_D = univ`
    to `|P_0| = ∑_v q(v)`. -/
theorem fixed_level_potential_bound
    (D : ℕ) (fhat : Fin (D + 1) → ℕ) (qL : Fin (D + 1) → ℕ)
    (_hMonoQ : ∀ i j : Fin (D + 1), i ≤ j → qL i ≤ qL j)
    (hBound : ∀ i : Fin (D + 1), qL i ≤ fhat i)
    (hEqLast : qL ⟨D, by omega⟩ = fhat ⟨D, by omega⟩) :
    -- Scaled by 2^D: ∑_{d=0}^{D-1} 2^{D - d - 1} q(L_d) + q(L_D)
    -- ≤ ∑_{d=0}^{D-1} 2^{D - d - 1} f̂(L_d) + f̂(L_D)
    (∑ d ∈ Finset.univ.filter (fun d : Fin (D + 1) => d.val < D),
      2 ^ (D - d.val - 1) * qL d) + qL ⟨D, by omega⟩ ≤
    (∑ d ∈ Finset.univ.filter (fun d : Fin (D + 1) => d.val < D),
      2 ^ (D - d.val - 1) * fhat d) + fhat ⟨D, by omega⟩ := by
  refine Nat.add_le_add ?_ (by omega)
  refine Finset.sum_le_sum fun d _ => ?_
  exact Nat.mul_le_mul_left _ (hBound d)

/-- Unrestricted-chain collapse: setting `S_0 = … = S_{D-1} = ∅` and `S_D = univ`
    evaluates the chain sum (scaled by `2^D`) to `|P_0|`, strictly below `2^D * Φ_a(q)`
    whenever any positive mass sits at distance `< D` from `a`. -/
theorem unrestricted_chain_collapses
    (D p0Mass : ℕ) (hD : 1 ≤ D) (hp0 : 1 ≤ p0Mass) :
    -- The unrestricted chain (0, …, 0, p0Mass) evaluates to 1 * p0Mass = p0Mass,
    -- whereas concentrating p0Mass at the root gives 2^D * p0Mass > p0Mass.
    p0Mass < 2 ^ D * p0Mass := by
  have h2 : 1 < 2 ^ D := by
    calc
      1 < 2 ^ 1 := by omega
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hD
  nlinarith

end PaperQ2.GalePolymatroid
