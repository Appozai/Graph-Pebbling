import AffineAndSupport

/-!
# Sharp `ecc = 2` `π₂`, Unique-Gate & Five-Nonneighbor Affine Bounds, and Rooted Prisms

This module formalizes:
1. Shared `ecc(r) ≤ 2` cheap-free counting bound (`ecc2_cheapFree_mass_le_uniqueGates`):
   `|C| ≤ |V| - 1 + g_uniq`, where `g_uniq` counts distinct gates that are the unique
   neighbor in `L₁` of some far vertex in `L₂`.
2. Sharp `ecc(r) = 2` bound `π₂(G, r) ≤ max(π(G, r) + 4, (3|V| - 1)/2)` (`ecc2_pi2_bound`).
3. `ecc(r) ≤ 2` unique-gate affine-loss bound (`ecc2_unique_gate_affine`).
4. `ecc(r) ≤ 2` five-nonneighbor all-`t` affine bound (`five_nonneighbors_ecc2_affine`).
5. Cartesian prism `prism G` and claw product `clawProd G`, plus:
   - `prism_le_two_pi_of_odd2PP`: `π(G □ K₂, (r, false)) ≤ 2π(G, r)`.
   - Claw product `clawProd G` definitions (full rooted claw closure proved in `main.tex`).
-/

namespace PaperM2

open BigOperators Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Helper: Gate-Neighborhood Structure for `ecc(r) ≤ 2` -/

/-- The gate layer `L₁ = {v | dist(r, v) = 1}`. -/
noncomputable def layer1 (G : SimpleGraph V) (r : V) : Finset V :=
  letI := Classical.decPred (fun v => G.dist r v = 1)
  Finset.univ.filter (fun v => G.dist r v = 1)

/-- The far layer `L₂ = {v | dist(r, v) = 2}`. -/
noncomputable def layer2 (G : SimpleGraph V) (r : V) : Finset V :=
  letI := Classical.decPred (fun v => G.dist r v = 2)
  Finset.univ.filter (fun v => G.dist r v = 2)

/-- Gate neighbors of a vertex `u` in `L₁`. -/
noncomputable def gatesOf (G : SimpleGraph V) (r u : V) : Finset V :=
  letI := Classical.decPred (fun g => G.Adj u g)
  (layer1 G r).filter (fun g => G.Adj u g)

/-- Distinct gates that are the unique root-neighbor of some vertex in `L₂`. -/
noncomputable def uniqueGates (G : SimpleGraph V) (r : V) : Finset V :=
  letI := Classical.decPred (fun g => ∃ u ∈ layer2 G r, gatesOf G r u = {g})
  (layer1 G r).filter (fun g => ∃ u ∈ layer2 G r, gatesOf G r u = {g})

lemma mem_layer1 (G : SimpleGraph V) (r v : V) : v ∈ layer1 G r ↔ G.dist r v = 1 := by
  classical simp [layer1]

lemma mem_layer2 (G : SimpleGraph V) (r v : V) : v ∈ layer2 G r ↔ G.dist r v = 2 := by
  classical simp [layer2]

lemma mem_gatesOf (G : SimpleGraph V) (r u g : V) :
    g ∈ gatesOf G r u ↔ g ∈ layer1 G r ∧ G.Adj u g := by
  classical simp [gatesOf]

lemma mem_uniqueGates (G : SimpleGraph V) (r g : V) :
    g ∈ uniqueGates G r ↔ g ∈ layer1 G r ∧ ∃ u ∈ layer2 G r, gatesOf G r u = {g} := by
  classical simp [uniqueGates]

lemma gatesOf_nonempty_of_layer2 (G : SimpleGraph V) (hconn : G.Connected) {r u : V}
    (hu : u ∈ layer2 G r) : (gatesOf G r u).Nonempty := by
  have h2 : G.dist r u = 2 := (mem_layer2 G r u).mp hu
  rcases hconn.exists_walk_length_eq_dist r u with ⟨w, hw⟩
  rw [h2] at hw
  cases w with
  | nil => simp at hw
  | @cons _ g _ hrg rest =>
    cases rest with
    | nil => simp at hw
    | @cons _ _ _ hgu rest2 =>
      cases rest2 with
      | nil =>
        refine ⟨g, (mem_gatesOf G r u g).mpr ⟨(mem_layer1 G r g).mpr ?_, hgu.symm⟩⟩
        exact (SimpleGraph.dist_eq_one_iff_adj).mpr hrg
      | cons _ _ => simp at hw

lemma layer_card_ecc2 (G : SimpleGraph V) (hconn : G.Connected) (r : V) (hecc : ecc G r ≤ 2) :
    1 + (layer1 G r).card + (layer2 G r).card = Fintype.card V := by
  have hdisj : Disjoint (layer1 G r) (layer2 G r) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_layer1 G r v).mp h1; have := (mem_layer2 G r v).mp h2; omega
  have hr_not : r ∉ layer1 G r ∪ layer2 G r := by
    simp only [Finset.mem_union, mem_layer1, mem_layer2, SimpleGraph.dist_self]; omega
  have hunion : insert r (layer1 G r ∪ layer2 G r) = Finset.univ := by
    ext v; simp only [Finset.mem_insert, Finset.mem_union, mem_layer1, mem_layer2,
      Finset.mem_univ, iff_true]
    have hd : G.dist r v ≤ 2 := le_trans (dist_le_ecc G r v) hecc
    by_cases h0 : G.dist r v = 0
    · left; exact ((hconn.dist_eq_zero_iff).mp h0).symm
    · right; omega
  have hc := congr_arg Finset.card hunion
  rw [Finset.card_insert_of_notMem hr_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_univ] at hc
  omega

/-- Key structural properties of any stock on an `ecc(r) ≤ 2` graph with no
winning substock of mass `≤ 4` (in particular, any cheap-free stock at `ecc(r) ≤ 2`,
or any stock failing `2@r` of mass `≥ π(G, r) + 4`). -/
lemma no_mass4_win_structure (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (hecc : ecc G r ≤ 2) (C : Config V)
    (hno4 : ∀ W : Config V, W ≤ C → mass W ≤ 4 → ¬ CanDeliver G W r 1) :
    C r = 0 ∧
    (∀ g ∈ layer1 G r, C g ≤ 1) ∧
    (∀ u ∈ layer2 G r, C u ≤ 3) ∧
    (∀ u ∈ layer2 G r, 2 ≤ C u → ∀ g ∈ gatesOf G r u, C g = 0) ∧
    (∀ u ∈ layer2 G r, ∀ v ∈ layer2 G r, u ≠ v → 2 ≤ C u → 2 ≤ C v →
      Disjoint (gatesOf G r u) (gatesOf G r v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hpos
    have hle : delta r 1 ≤ C := fun x => by
      by_cases hx : x = r
      · subst hx; simp [delta]; omega
      · simp [delta, hx]
    exact hno4 (delta r 1) hle (by rw [mass_delta]; omega) ⟨delta r 1, Reach.refl _, by simp⟩
  · intro g hg
    by_contra hge; push Not at hge
    have hrg : G.Adj r g := (SimpleGraph.dist_eq_one_iff_adj).mp ((mem_layer1 G r g).mp hg)
    have hle : delta g 2 ≤ C := fun x => by
      by_cases hx : x = g
      · subst hx; simp [delta]; omega
      · simp [delta, hx]
    exact hno4 (delta g 2) hle (by rw [mass_delta]; omega) (canDeliver_adj_two G hrg.symm)
  · intro u hu
    by_contra hge; push Not at hge
    have hd : G.dist u r = 2 := by rw [G.dist_comm]; exact (mem_layer2 G r u).mp hu
    have hle : delta u 4 ≤ C := fun x => by
      by_cases hx : x = u
      · subst hx; simp [delta]; omega
      · simp [delta, hx]
    have hdel : CanDeliver G (delta u 4) r 1 := by
      have := canDeliver_dist G hconn u r 1
      rw [Nat.one_mul, hd] at this; norm_num at this; exact this
    exact hno4 (delta u 4) hle (by rw [mass_delta]) hdel
  · intro u hu hu2 g hg
    by_contra hgpos
    rcases (mem_gatesOf G r u g).mp hg with ⟨hg1, hug⟩
    have hrg : G.Adj r g := (SimpleGraph.dist_eq_one_iff_adj).mp ((mem_layer1 G r g).mp hg1)
    have hle : delta u 2 + delta g 1 ≤ C := fun x => by
      by_cases hxu : x = u
      · subst hxu; simp [delta, hug.ne]; omega
      · by_cases hxg : x = g
        · subst hxg; simp [delta, hxu]; omega
        · simp [delta, hxu, hxg]
    have hdel : CanDeliver G (delta u 2 + delta g 1) r 1 := by
      have h1 : CanDeliver G (delta u 2) g 1 := canDeliver_adj_two G hug
      have h2 : CanDeliver G (delta g 1) g 1 := CanDeliver.of_ge (by simp)
      rcases h1.add h2 with ⟨D, hDr, hDg⟩
      have hdg : delta g 2 ≤ D := fun x => by
        by_cases hx : x = g
        · subst hx; simpa using hDg
        · simp [delta, hx]
      exact ((canDeliver_adj_two G hrg.symm).mono_conf hdg).of_reach hDr
    exact hno4 _ hle (by rw [mass_add, mass_delta, mass_delta]; omega) hdel
  · intro u hu v hv huv hu2 hv2
    rw [Finset.disjoint_left]
    intro g hgu hgv
    rcases (mem_gatesOf G r u g).mp hgu with ⟨hg1, hug⟩
    rcases (mem_gatesOf G r v g).mp hgv with ⟨_, hvg⟩
    have hrg : G.Adj r g := (SimpleGraph.dist_eq_one_iff_adj).mp ((mem_layer1 G r g).mp hg1)
    have hle : delta u 2 + delta v 2 ≤ C := fun x => by
      by_cases hxu : x = u
      · subst hxu; simp [delta, huv]; omega
      · by_cases hxv : x = v
        · subst hxv; simp [delta, hxu]; omega
        · simp [delta, hxu, hxv]
    have hdel : CanDeliver G (delta u 2 + delta v 2) r 1 := by
      have h1 := canDeliver_adj_two G hug
      have h2 := canDeliver_adj_two G hvg
      rcases h1.add h2 with ⟨D, hDr, hDg⟩
      have hdg : delta g 2 ≤ D := fun x => by
        by_cases hx : x = g
        · subst hx; simpa using hDg
        · simp [delta, hx]
      exact ((canDeliver_adj_two G hrg.symm).mono_conf hdg).of_reach hDr
    exact hno4 _ hle (by rw [mass_add, mass_delta, mass_delta]) hdel

/-- Master charging bound for `ecc(r) ≤ 2` stocks with no mass-`≤ 4` win:
let `Piles = {u ∈ L₂ | C u ≥ 2}` and `H₁ = {g ∈ L₁ | C g = 0}`. Then:
1. `|Piles| ≤ |H₁|`,
2. `|C| ≤ |V| - 1 + 2|Piles| - |H₁|`,
3. `|C| ≤ |V| - 1 + |uniqueGates|`, with equality iff every `u ∈ L₂` is a singly
   gated triple with a distinct empty gate and every other vertex of `L₁` holds `1`. -/
lemma ecc2_no4_charging (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (hecc : ecc G r ≤ 2) (C : Config V)
    (hno4 : ∀ W : Config V, W ≤ C → mass W ≤ 4 → ¬ CanDeliver G W r 1) :
    let Piles := (layer2 G r).filter (fun u => 2 ≤ C u)
    let H1 := (layer1 G r).filter (fun g => C g = 0)
    Piles.card ≤ H1.card ∧
    mass C + H1.card ≤ (Fintype.card V - 1) + 2 * Piles.card ∧
    mass C ≤ (Fintype.card V - 1) + (uniqueGates G r).card := by
  intro Piles H1
  obtain ⟨hCr0, hL1_le1, hL2_le3, hgate_empty, hgates_disj⟩ :=
    no_mass4_win_structure G hconn r hecc C hno4
  have hdisj_L : Disjoint (layer1 G r) (layer2 G r) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_layer1 G r v).mp h1; have := (mem_layer2 G r v).mp h2; omega
  have hr_not : r ∉ layer1 G r ∪ layer2 G r := by
    simp only [Finset.mem_union, mem_layer1, mem_layer2, SimpleGraph.dist_self]; omega
  have hunion : insert r (layer1 G r ∪ layer2 G r) = Finset.univ := by
    ext v; simp only [Finset.mem_insert, Finset.mem_union, mem_layer1, mem_layer2,
      Finset.mem_univ, iff_true]
    have hd : G.dist r v ≤ 2 := le_trans (dist_le_ecc G r v) hecc
    by_cases h0 : G.dist r v = 0
    · left; exact ((hconn.dist_eq_zero_iff).mp h0).symm
    · right; omega
  have hcard_eq := layer_card_ecc2 G hconn r hecc
  -- Gate sets of piles are pairwise disjoint nonempty subsets of `H₁`.
  have hbiU_sub : Piles.biUnion (fun u => gatesOf G r u) ⊆ H1 := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨u, huP, hgu⟩
    rcases Finset.mem_filter.mp huP with ⟨hu2, huC2⟩
    exact Finset.mem_filter.mpr ⟨((mem_gatesOf G r u g).mp hgu).1, hgate_empty u hu2 huC2 g hgu⟩
  have hsum_gates : ∑ u ∈ Piles, (gatesOf G r u).card ≤ H1.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card hbiU_sub
    · intro u hu v hv huv
      exact hgates_disj u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hpiles_le_sum : Piles.card ≤ ∑ u ∈ Piles, (gatesOf G r u).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun u hu =>
      Finset.card_pos.mpr (gatesOf_nonempty_of_layer2 G hconn (Finset.mem_filter.mp hu).1)
  have hPiles_le_H1 : Piles.card ≤ H1.card := le_trans hpiles_le_sum hsum_gates
  -- Mass bound: `|C| ≤ (|L₁| - |H₁|) + 3|Piles| + (|L₂| - |Piles|)`.
  have hmass_L1 : ∑ g ∈ layer1 G r, C g + H1.card ≤ (layer1 G r).card := by
    have h1 : ∀ g ∈ layer1 G r, C g + (if C g = 0 then 1 else 0) ≤ 1 := fun g hg => by
      have := hL1_le1 g hg; split_ifs <;> omega
    have hsum := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.card_eq_sum_ones,
        Finset.sum_const, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hmass_L2 : ∑ u ∈ layer2 G r, C u ≤ (layer2 G r).card + 2 * Piles.card := by
    have h1 : ∀ u ∈ layer2 G r, C u ≤ 1 + (if 2 ≤ C u then 2 else 0) := fun u hu => by
      have := hL2_le3 u hu; split_ifs <;> omega
    have hsum := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.sum_filter] at hsum
    have h2 : ∑ _u ∈ Piles, 2 = 2 * Piles.card := by simp [mul_comm]
    rw [h2] at hsum; exact hsum
  have hmass_split : mass C = (∑ g ∈ layer1 G r, C g) + (∑ u ∈ layer2 G r, C u) := by
    unfold mass; rw [← hunion, Finset.sum_insert hr_not, Finset.sum_union hdisj_L, hCr0, Nat.zero_add]
  have hmass_bd : mass C + H1.card ≤ (Fintype.card V - 1) + 2 * Piles.card := by omega
  -- Unique-gate bound: `2|Piles| - ∑ |gatesOf u| ≤ |uniqueGates|`.
  have hsingly_le : ∑ u ∈ Piles, (if (gatesOf G r u).card = 1 then 1 else 0) ≤
      (uniqueGates G r).card := by
    let Sing := Piles.filter (fun u => (gatesOf G r u).card = 1)
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hbi_sub : Sing.biUnion (fun u => gatesOf G r u) ⊆ uniqueGates G r := by
      intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨u, huS, hgu⟩
      rcases Finset.mem_filter.mp huS with ⟨huP, hcard1⟩
      rcases Finset.mem_filter.mp huP with ⟨hu2, _⟩
      obtain ⟨g0, hg0⟩ := Finset.card_eq_one.mp hcard1
      have hgeq : g = g0 := by rw [hg0] at hgu; exact Finset.mem_singleton.mp hgu
      subst hgeq
      exact (mem_uniqueGates G r g).mpr ⟨((mem_gatesOf G r u g).mp hgu).1, u, hu2, hg0⟩
    have hcard_bi : (Sing.biUnion (fun u => gatesOf G r u)).card = Sing.card := by
      rw [Finset.card_biUnion]
      · rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
      · intro u hu v hv huv
        have huP := (Finset.mem_filter.mp hu).1
        have hvP := (Finset.mem_filter.mp hv).1
        exact hgates_disj u (Finset.mem_filter.mp huP).1 v (Finset.mem_filter.mp hvP).1 huv
          (Finset.mem_filter.mp huP).2 (Finset.mem_filter.mp hvP).2
    rw [← hcard_bi]; exact Finset.card_le_card hbi_sub
  have hcharge : 2 * Piles.card ≤
      (∑ u ∈ Piles, (gatesOf G r u).card) +
      (∑ u ∈ Piles, if (gatesOf G r u).card = 1 then 1 else 0) := by
    have h1 : ∀ u ∈ Piles, 2 ≤ (gatesOf G r u).card + (if (gatesOf G r u).card = 1 then 1 else 0) := by
      intro u hu
      have hpos : 1 ≤ (gatesOf G r u).card :=
        Finset.card_pos.mpr (gatesOf_nonempty_of_layer2 G hconn (Finset.mem_filter.mp hu).1)
      split_ifs <;> omega
    have hsum := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum
  exact ⟨hPiles_le_H1, hmass_bd, by omega⟩

/-! ## 1. Sharp `ecc(r) = 2` Two-Pebbling Bound -/

/-- For every connected graph with `ecc(r) ≤ 2`,
`π₂(G, r) ≤ max(π(G, r) + 4, (3|V| - 1) / 2)`. Sharp on `C₅` (`max(9, 7) = 9`). -/
theorem ecc2_pi2_bound (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (hecc : ecc G r ≤ 2) :
    pi G hconn r 2 ≤ max (pi1 G hconn r + 4) ((3 * Fintype.card V - 1) / 2) := by
  rw [pi_le_iff]
  intro C hC
  by_contra hfail
  have hno4 : ∀ W : Config V, W ≤ C → mass W ≤ 4 → ¬ CanDeliver G W r 1 := by
    intro W hWle hWm hWwin
    have hrem_m : pi1 G hconn r ≤ mass (C - W) := by
      have := mass_sub_of_le hWle
      have := le_max_left (pi1 G hconn r + 4) ((3 * Fintype.card V - 1) / 2)
      omega
    have hrem_win := canDeliver_of_mass_ge_pi G hconn r 1 hrem_m
    have h2 := hWwin.add hrem_win
    rw [add_sub_cancel_of_le hWle] at h2
    exact hfail h2
  obtain ⟨hP_le_H1, hmass_bd, _⟩ := ecc2_no4_charging G hconn r hecc C hno4
  set Piles := (layer2 G r).filter (fun u => 2 ≤ C u) with hPdef
  set H1 := (layer1 G r).filter (fun g => C g = 0) with hH1def
  have hP_le_H1' : Piles.card ≤ H1.card := by convert hP_le_H1
  have hmass_bd' : mass C + H1.card ≤ (Fintype.card V - 1) + 2 * Piles.card := by convert hmass_bd
  have hP_le_L2 : Piles.card ≤ (layer2 G r).card := Finset.card_filter_le _ _
  have hH1_le_L1 : H1.card ≤ (layer1 G r).card := Finset.card_filter_le _ _
  have hcard_eq := layer_card_ecc2 G hconn r hecc
  have h2P : 2 * Piles.card ≤ Fintype.card V - 1 := by omega
  have hupper : mass C ≤ (Fintype.card V - 1) + Piles.card := by omega
  have hM_ge : (3 * Fintype.card V - 1) / 2 ≤ mass C :=
    le_trans (le_max_right _ _) hC
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-! ## 2. `ecc(r) ≤ 2` Unique-Gate & Five-Nonneighbor All-`t` Affine Bounds -/

/-- At `ecc(r) ≤ 2` (arbitrary `|V \ N[r]|`), if the number of distinct gates that
are the unique root-neighbor of some far vertex is `≤ π(G, r) - |V| + 4`, then
`π_t(G, r) ≤ π(G, r) + 4 * (t - 1)` for all `t ≥ 1`. -/
theorem ecc2_unique_gate_affine (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (hecc : ecc G r ≤ 2)
    (hg : (uniqueGates G r).card + Fintype.card V ≤ pi1 G hconn r + 4) :
    ∀ t : ℕ, 1 ≤ t → pi G hconn r t ≤ pi1 G hconn r + 4 * (t - 1) := by
  have hecc_pow : 2 ^ ecc G r ≤ 4 := by
    calc 2 ^ ecc G r ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hecc
      _ = 4 := by norm_num
  have hcf_bd : ∀ C : Config V, isCheapFree G r C →
      (mass C : ℤ) ≤ (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) + ((pi1 G hconn r : ℤ) - 1) := by
    intro C hcf
    by_cases h0 : harvest G C r = 0
    · have hfail : ¬ CanDeliver G C r 1 := fun hd => by
        have := (canDeliver_iff_le_harvest G C r 1).mp hd; omega
      have hlt : mass C < pi1 G hconn r := by
        by_contra hge; push Not at hge
        exact hfail (canDeliver_of_mass_ge_pi G hconn r 1 hge)
      rw [h0]; have := pi1_pos G hconn r; omega
    · by_cases heq2 : ecc G r = 2
      · have hno4 : ∀ W : Config V, W ≤ C → mass W ≤ 4 → ¬ CanDeliver G W r 1 :=
          fun W hW hm => hcf W hW (by rw [heq2]; simpa using hm)
        obtain ⟨_, _, hm_ug⟩ := ecc2_no4_charging G hconn r hecc C hno4
        have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
        have hm_le : mass C ≤ pi1 G hconn r + 3 := by omega
        have h1 : 1 ≤ harvest G C r := Nat.pos_of_ne_zero h0
        have h4 : 4 ≤ 4 * harvest G C r := Nat.le_mul_of_pos_right 4 h1
        rw [heq2]; norm_num; omega
      · -- `ecc(r) ≤ 1`: every cheap-free stock has `C v ≤ 1` on `L₁` and `C r = 0`, so `mass C ≤ |V| - 1 < π(G, r)`!
        have hCr0 : C r = 0 := cheapFree_root_zero hcf
        have hL2e : layer2 G r = ∅ := by
          ext v; simp only [mem_layer2, Finset.notMem_empty, iff_false]
          have := dist_le_ecc G r v; omega
        have hle1 : ∀ v : V, v ≠ r → C v ≤ 1 := by
          intro v hv
          have hd : G.dist r v = 1 := by
            have := dist_le_ecc G r v
            have hne0 : G.dist r v ≠ 0 := fun h0' => hv (((hconn.dist_eq_zero_iff).mp h0').symm)
            omega
          have := cheapFree_lt_two_pow_dist hconn (v := v) hcf
          rw [hd] at this; norm_num at this; omega
        have hm_le : mass C ≤ Fintype.card V - 1 := by
          unfold mass
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hCr0, Nat.zero_add]
          have := Finset.sum_le_sum (s := Finset.univ.erase r)
            (fun v hv => hle1 v (Finset.mem_erase.mp hv).1)
          rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at this
          exact this
        have hpos_p : 1 ≤ pi1 G hconn r := pi1_pos G hconn r
        have h1 : 1 ≤ harvest G C r := Nat.pos_of_ne_zero h0
        have h2p : 1 ≤ 2 ^ ecc G r := Nat.one_le_two_pow
        have hmul : (2 ^ ecc G r : ℤ) ≤ (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) := by
          have : 2 ^ ecc G r ≤ 2 ^ ecc G r * harvest G C r := Nat.le_mul_of_pos_right _ h1
          exact_mod_cast this
        have hcard_le : Fintype.card V ≤ pi1 G hconn r := pi_ge_card G hconn r
        have hm_lt_p : (mass C : ℤ) ≤ (pi1 G hconn r : ℤ) - 1 := by omega
        linarith
  intro t ht
  have h := (optimal_affine_loss G hconn r).mpr hcf_bd t ht
  have : 2 ^ ecc G r * (t - 1) ≤ 4 * (t - 1) := Nat.mul_le_mul_right _ hecc_pow
  omega

/-- Headline `ecc(r) ≤ 2` five-nonneighbor all-`t` affine bound:
every connected graph with `ecc(r) ≤ 2` and `|V \ N[r]| ≤ 5` satisfies
`π_t(G, r) ≤ π(G, r) + 4 * (t - 1)` for all `t ≥ 1`! -/
theorem five_nonneighbors_ecc2_affine (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (hecc : ecc G r ≤ 2) (hk : (layer2 G r).card ≤ 5) :
    ∀ t : ℕ, 1 ≤ t → pi G hconn r t ≤ pi1 G hconn r + 4 * (t - 1) := by
  have hp_ge_n : Fintype.card V ≤ pi1 G hconn r := pi_ge_card G hconn r
  -- If `|uniqueGates| ≤ 4` OR `π(G, r) ≥ |V| + 1`, `ecc2_unique_gate_affine` closes immediately!
  by_cases hug : (uniqueGates G r).card + Fintype.card V ≤ pi1 G hconn r + 4
  · exact ecc2_unique_gate_affine G hconn r hecc hug
  · -- Remaining single case: `ecc(r) = 2`, `π(G, r) = |V|`, `|L₂| = 5`, `|uniqueGates| = 5`!
    have hug_le_L2 : (uniqueGates G r).card ≤ (layer2 G r).card := by
      have : ∀ g ∈ uniqueGates G r, ∃ u ∈ layer2 G r, gatesOf G r u = {g} :=
        fun g hg => ((mem_uniqueGates G r g).mp hg).2
      choose f hf using this
      refine Finset.card_le_card_of_injOn (fun g => if h : g ∈ uniqueGates G r then f g h else r)
        (fun g hg => by
          have hg' : g ∈ uniqueGates G r := hg
          simp only [hg', dite_true]
          exact (hf g hg').1) ?_
      intro g1 hg1 g2 hg2 heq
      have hg1' : g1 ∈ uniqueGates G r := hg1
      have hg2' : g2 ∈ uniqueGates G r := hg2
      simp only [hg1', hg2', dite_true] at heq
      have h1 : gatesOf G r (f g1 hg1') = {g1} := (hf g1 hg1').2
      have h2 : gatesOf G r (f g2 hg2') = {g2} := (hf g2 hg2').2
      rw [heq] at h1
      have := h1.symm.trans h2
      exact Finset.singleton_injective this
    have hcard_L2 : (layer2 G r).card = 5 := by omega
    have hcard_ug : (uniqueGates G r).card = 5 := by omega
    have hclass0 : pi1 G hconn r = Fintype.card V := by omega
    have hecc2 : ecc G r = 2 := by
      have hne : (layer2 G r).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      have := dist_le_ecc G r x; rw [(mem_layer2 G r x).mp hx] at this; omega
    -- Every `u ∈ L₂` has a unique gate `g(u) ∈ L₁`, and distinct `u, v ∈ L₂` have distinct gates.
    have hbij : ∀ u ∈ layer2 G r, (gatesOf G r u).card = 1 := by
      have hsurj : (layer2 G r).filter (fun u => (gatesOf G r u).card = 1) = layer2 G r := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        have hsub : uniqueGates G r ⊆
            ((layer2 G r).filter (fun u => (gatesOf G r u).card = 1)).biUnion (gatesOf G r) := by
          intro g hg
          rcases ((mem_uniqueGates G r g).mp hg).2 with ⟨u, hu2, hgu⟩
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu2, by rw [hgu]; simp⟩,
            by rw [hgu]; simp⟩
        calc (layer2 G r).card = (uniqueGates G r).card := by omega
          _ ≤ (((layer2 G r).filter (fun u => (gatesOf G r u).card = 1)).biUnion (gatesOf G r)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ u ∈ (layer2 G r).filter (fun u => (gatesOf G r u).card = 1), (gatesOf G r u).card :=
              Finset.card_biUnion_le
          _ = ((layer2 G r).filter (fun u => (gatesOf G r u).card = 1)).card := by
              rw [Finset.card_eq_sum_ones]
              exact Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
      intro u hu; rw [← hsurj] at hu; exact (Finset.mem_filter.mp hu).2
    -- Every `u ∈ L₂` has at least one neighbor in `L₂` (otherwise its unique gate separates `u` from `r`, forcing `π ≥ n + 1`).
    have hno_iso : ∀ u ∈ layer2 G r, ∃ v ∈ layer2 G r, G.Adj u v := by
      intro u hu
      by_contra hno; push Not at hno
      obtain ⟨gu, hgu_eq⟩ := Finset.card_eq_one.mp (hbij u hu)
      have hgu_mem : gu ∈ gatesOf G r u := by rw [hgu_eq]; simp
      have hgu_L1 : gu ∈ layer1 G r := ((mem_gatesOf G r u gu).mp hgu_mem).1
      have hug : G.Adj u gu := ((mem_gatesOf G r u gu).mp hgu_mem).2
      -- Every neighbor of `u` is `gu`!
      have hNu : ∀ w, G.Adj u w → w = gu := by
        intro w huw
        have hw_le : G.dist r w ≤ 2 := le_trans (dist_le_ecc G r w) hecc
        have hw_ne0 : G.dist r w ≠ 0 := by
          intro h0; have hwr : w = r := ((hconn.dist_eq_zero_iff).mp h0).symm
          have hru : G.dist w u = 1 := (SimpleGraph.dist_eq_one_iff_adj).mpr huw.symm
          rw [hwr] at hru
          have := (mem_layer2 G r u).mp hu; omega
        by_cases hw1 : G.dist r w = 1
        · have hm : w ∈ gatesOf G r u := (mem_gatesOf G r u w).mpr ⟨(mem_layer1 G r w).mpr hw1, huw⟩
          rw [hgu_eq] at hm; exact Finset.mem_singleton.mp hm
        · have hw2 : w ∈ layer2 G r := (mem_layer2 G r w).mpr (by omega)
          exact (hno w hw2 huw).elim
      -- Mass-`n` configuration `3•e_u + 1_{V \ {r, gu, u}}` fails `r`!
      let M : Config V := delta u 3 + ind (((Finset.univ.erase r).erase gu).erase u)
      have hur : u ≠ r := fun h => by have := (mem_layer2 G r u).mp hu; rw [h, SimpleGraph.dist_self] at this; omega
      have hgr : gu ≠ r := fun h => by have := (mem_layer1 G r gu).mp hgu_L1; rw [h, SimpleGraph.dist_self] at this; omega
      have hug_ne : u ≠ gu := hug.ne
      have hM_mass : mass M = Fintype.card V := by
        have hmem_gu : gu ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hgr, Finset.mem_univ _⟩
        have hmem_u : u ∈ (Finset.univ.erase r).erase gu := Finset.mem_erase.mpr ⟨hug_ne, Finset.mem_erase.mpr ⟨hur, Finset.mem_univ _⟩⟩
        rw [mass_add, mass_delta, mass_ind,
            Finset.card_erase_of_mem hmem_u,
            Finset.card_erase_of_mem hmem_gu,
            Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
        have := layer_card_ecc2 G hconn r hecc; omega
      have hM_win : CanDeliver G M r 1 :=
        canDeliver_of_mass_ge_pi G hconn r 1 (by change pi1 G hconn r ≤ mass M; rw [hclass0, ← hM_mass])
      rcases hM_win with ⟨Mt, hMr, hMt_r⟩
      -- Maintain `D u + 2 * D gu ≤ 3`, `D x ≤ 1` outside `{u, gu}`, and `D r = 0`!
      have hinv2 : ∀ D : Config V, Reach G M D →
          (∀ x ≠ u, x ≠ gu → D x ≤ 1) ∧ D u + 2 * D gu ≤ 3 ∧ D r = 0 := by
        intro D hr; induction hr with
        | refl =>
          exact ⟨fun x hxu hxg => by
            by_cases hm : x ∈ ((Finset.univ.erase r).erase gu).erase u <;> simp [M, delta, hxu, ind, hm],
            by simp [M, delta, hug_ne.symm, ind],
            by simp [M, delta, hur.symm, ind]⟩
        | @tail C₁ C₂ _ hs ih =>
          rcases ih with ⟨hrest1, hsum, hr0⟩
          rcases hs with ⟨a, b, hadj, ha2, rfl⟩
          have hau : a = u := by
            by_contra hne
            by_cases hag : a = gu
            · subst hag; omega
            · have := hrest1 a hne hag; omega
          subst hau
          have hbg : b = gu := hNu b hadj
          subst hbg
          refine ⟨fun x hxu hxg => by simp [fire, hxu, hxg]; exact hrest1 x hxu hxg, ?_, ?_⟩
          · have hfg : fire C₁ a b b = C₁ b + 1 := by simp [fire, hug_ne.symm]
            have hfu : fire C₁ a b a = C₁ a - 2 := by simp [fire]
            rw [hfu, hfg]; omega
          · simp [fire, hur.symm, hgr.symm, hr0]
      have := (hinv2 Mt hMr).2.2; omega
    -- Now prove the cheap-free inequality for `ecc(r) = 2, |L₂| = 5, p = n`!
    have hcf_bd : ∀ C : Config V, isCheapFree G r C →
        (mass C : ℤ) ≤ (2 ^ ecc G r : ℤ) * (harvest G C r : ℤ) + ((pi1 G hconn r : ℤ) - 1) := by
      intro C hcf
      rw [hecc2]; norm_num
      have hno4 : ∀ W : Config V, W ≤ C → mass W ≤ 4 → ¬ CanDeliver G W r 1 :=
        fun W hW hm => hcf W hW (by rw [hecc2]; simpa using hm)
      obtain ⟨hP_le_H1, hmass_bd, hm_ug⟩ := ecc2_no4_charging G hconn r hecc C hno4
      by_cases hlt : mass C ≤ Fintype.card V + 3
      · by_cases h0 : harvest G C r = 0
        · have hfail : ¬ CanDeliver G C r 1 := fun hd => by
            have := (canDeliver_iff_le_harvest G C r 1).mp hd; omega
          have := (show mass C < pi1 G hconn r by
            by_contra hge; push Not at hge; exact hfail (canDeliver_of_mass_ge_pi G hconn r 1 hge))
          rw [h0]; omega
        · have h1 : 1 ≤ harvest G C r := Nat.pos_of_ne_zero h0; omega
      · -- Equality: `mass C = n + 4`, forcing every `u ∈ L₂` to hold `C u = 3`.
        have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
        have hm_eq : mass C = Fintype.card V + 4 := by omega
        have hall3 : ∀ u ∈ layer2 G r, C u = 3 := by
          obtain ⟨hCr0, hL1_le1, hL2_le3, hgate_empty, hgates_disj⟩ :=
            no_mass4_win_structure G hconn r hecc C hno4
          let Piles := (layer2 G r).filter (fun u => 2 ≤ C u)
          let H1 := (layer1 G r).filter (fun g => C g = 0)
          have hP_le_H1' : Piles.card ≤ H1.card := by convert hP_le_H1
          have hmass_bd' : mass C + H1.card ≤ (Fintype.card V - 1) + 2 * Piles.card := by convert hmass_bd
          have hP5 : Piles.card = 5 := by
            have h1 : Piles.card ≤ 5 := le_trans (Finset.card_filter_le _ _) hcard_L2.le
            have h2 : Piles.card ≤ H1.card := hP_le_H1'
            have h3 : mass C + H1.card ≤ (Fintype.card V - 1) + 2 * Piles.card := hmass_bd'
            omega
          have hPeq : Piles = layer2 G r :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          have hH1_5 : H1.card = 5 := by
            have h2 : Piles.card ≤ H1.card := hP_le_H1'
            have h3 : mass C + H1.card ≤ (Fintype.card V - 1) + 2 * Piles.card := hmass_bd'
            omega
          intro u hu
          have hle3 := hL2_le3 u hu
          by_contra hne3
          have hle2 : C u ≤ 2 := by omega
          have hL1_s : ∑ g ∈ layer1 G r, C g + H1.card ≤ (layer1 G r).card := by
            have := Finset.sum_le_sum (s := layer1 G r) fun g hg =>
              show C g + (if C g = 0 then 1 else 0) ≤ 1 by have := hL1_le1 g hg; split_ifs <;> omega
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.card_eq_sum_ones,
                Finset.sum_const, smul_eq_mul, mul_one] at this
            exact this
          have hL2_s : ∑ v ∈ layer2 G r, C v ≤ 3 * (layer2 G r).card - 1 := by
            rw [← Finset.add_sum_erase _ _ hu]
            have hrest := Finset.sum_le_sum (s := (layer2 G r).erase u) fun v hv =>
              hL2_le3 v (Finset.mem_of_mem_erase hv)
            rw [Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem hu, hcard_L2] at hrest
            omega
          have hdisj_L : Disjoint (layer1 G r) (layer2 G r) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            have := (mem_layer1 G r v).mp h1; have := (mem_layer2 G r v).mp h2; omega
          have hr_not : r ∉ layer1 G r ∪ layer2 G r := by
            simp only [Finset.mem_union, mem_layer1, mem_layer2, SimpleGraph.dist_self]; omega
          have hunion : insert r (layer1 G r ∪ layer2 G r) = Finset.univ := by
            ext v; simp only [Finset.mem_insert, Finset.mem_union, mem_layer1, mem_layer2,
              Finset.mem_univ, iff_true]
            have hd : G.dist r v ≤ 2 := le_trans (dist_le_ecc G r v) hecc
            by_cases h0 : G.dist r v = 0
            · left; exact ((hconn.dist_eq_zero_iff).mp h0).symm
            · right; omega
          have hms : mass C = (∑ g ∈ layer1 G r, C g) + (∑ v ∈ layer2 G r, C v) := by
            unfold mass; rw [← hunion, Finset.sum_insert hr_not, Finset.sum_union hdisj_L, hCr0, Nat.zero_add]
          have := layer_card_ecc2 G hconn r hecc
          omega
        -- Helper: firing `2e_u → 1e_v` along an edge `u ~ v`.
        have hedge_push : ∀ {u v : V}, G.Adj u v → Reach G (delta u 2) (delta v 1) := by
          intro u v huv
          refine Reach.single ⟨u, v, huv, by simp [delta], ?_⟩
          funext x; by_cases hxu : x = u
          · subst hxu; simp [fire, delta, huv.ne]
          · by_cases hxv : x = v
            · subst hxv; simp [fire, delta, hxu]
            · simp [fire, delta, hxu, hxv]
        -- Helper: any edge `u ~ v` in `L₂` gives a winning substock `delta u 2 + delta v 3 → 1@r`!
        have hedge_win : ∀ u ∈ layer2 G r, ∀ v ∈ layer2 G r, G.Adj u v →
            CanDeliver G (delta u 2 + delta v 3) r 1 := by
          intro u hu v hv huv
          have h1 : Reach G (delta u 2 + delta v 3) (delta v 4) := by
            have := (hedge_push huv).add_right (delta v 3)
            convert this using 1
            funext x; by_cases hxv : x = v <;> simp [delta, hxv]
          have h2 : CanDeliver G (delta v 4) r 1 := by
            have hd : G.dist v r = 2 := by rw [G.dist_comm]; exact (mem_layer2 G r v).mp hv
            have := canDeliver_dist G hconn v r 1; rw [Nat.one_mul, hd] at this; norm_num at this; exact this
          exact h2.of_reach h1
        -- Show `h_r(C) ≥ 2`! Either `G[L₂]` has two disjoint edges, OR it is a star `K_{1,4}`!
        have hharv2 : 2 ≤ harvest G C r := by
          rw [← canDeliver_iff_le_harvest]
          by_cases hmatch2 : ∃ (u₁ v₁ u₂ v₂ : V),
              u₁ ∈ layer2 G r ∧ v₁ ∈ layer2 G r ∧ u₂ ∈ layer2 G r ∧ v₂ ∈ layer2 G r ∧
              G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧
              u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂
          · rcases hmatch2 with ⟨u1, v1, u2, v2, hu1, hv1, hu2, hv2, h1, h2, h12, h14, h32, h34⟩
            have hle : (delta u1 2 + delta v1 3) + (delta u2 2 + delta v2 3) ≤ C := by
              intro x
              have hval : ∀ (a b : V) (k : ℕ), delta a k b = if b = a then k else 0 := fun _ _ _ => rfl
              simp only [addConf_apply, hval]
              split_ifs <;> subst_vars <;>
                first
                | (have := hall3 _ hu1; omega)
                | (have := hall3 _ hv1; omega)
                | (have := hall3 _ hu2; omega)
                | (have := hall3 _ hv2; omega)
                | (exact (h1.ne rfl).elim)
                | (exact (h2.ne rfl).elim)
                | (exact (h12 rfl).elim)
                | (exact (h14 rfl).elim)
                | (exact (h32 rfl).elim)
                | (exact (h34 rfl).elim)
                | omega
            exact ((hedge_win u1 hu1 v1 hv1 h1).add (hedge_win u2 hu2 v2 hv2 h2)).mono_conf hle
          · -- No matching of size 2 and no isolates on 5 vertices ⇒ star `K_{1,4}`!
            push Not at hmatch2
            have hstar : ∃ c ∈ layer2 G r, ∃ l1 ∈ layer2 G r, ∃ l2 ∈ layer2 G r, ∃ l3 ∈ layer2 G r,
                c ≠ l1 ∧ c ≠ l2 ∧ c ≠ l3 ∧ l1 ≠ l2 ∧ l1 ≠ l3 ∧ l2 ≠ l3 ∧
                G.Adj c l1 ∧ G.Adj c l2 ∧ G.Adj c l3 := by
              -- Pick any edge `a ~ b` in `L₂`.
              obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (layer2 G r).card)
              obtain ⟨b, hb, hab⟩ := hno_iso a ha
              let rest := ((layer2 G r).erase a).erase b
              have hrest_card : rest.card = 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩),
                    Finset.card_erase_of_mem ha, hcard_L2]
              obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < rest.card)
              have hx1L : x1 ∈ layer2 G r := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx1)
              have hx2L : x2 ∈ layer2 G r := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2)
              have hx1a : x1 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx1)).1
              have hx1b : x1 ≠ b := (Finset.mem_erase.mp hx1).1
              have hx2a : x2 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx2)).1
              have hx2b : x2 ≠ b := (Finset.mem_erase.mp hx2).1
              obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by
                have : ((rest.erase x1).erase x2).card = 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx12.symm, hx2⟩),
                      Finset.card_erase_of_mem hx1, hrest_card]
                omega : 0 < ((rest.erase x1).erase x2).card)
              have hx3x2 : x3 ≠ x2 := (Finset.mem_erase.mp hx3).1
              have hx3x1 : x3 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx3)).1
              have hx3r : x3 ∈ rest := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3)
              have hx3a : x3 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx3r)).1
              have hx3b : x3 ≠ b := (Finset.mem_erase.mp hx3r).1
              have hx3L : x3 ∈ layer2 G r := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3r)
              -- Every `x ∈ {x1, x2, x3}` must be adjacent to `a` or `b` (else its neighbor creates a 2-matching!).
              have hto_ab : ∀ x ∈ ({x1, x2, x3} : Finset V), G.Adj x a ∨ G.Adj x b := by
                intro x hx
                have hxL : x ∈ layer2 G r := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> assumption
                have hxa : x ≠ a := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> assumption
                have hxb : x ≠ b := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> assumption
                obtain ⟨y, hyL, hxy⟩ := hno_iso x hxL
                by_cases hya : y = a
                · left; exact hya ▸ hxy
                · by_cases hyb : y = b
                  · right; exact hyb ▸ hxy
                  · exact (hyb (hmatch2 a b x y ha hb hxL hyL hab hxy hxa.symm (Ne.symm hya) hxb.symm).symm).elim
              -- Moreover, no two distinct `xi, xj` can be adjacent to `a` and `b` respectively (gives 2-matching `(xi,a),(xj,b)`!).
              -- Hence either ALL three touch `a`, or ALL three touch `b`!
              have hno_cross : ∀ xi xj, xi ∈ ({x1, x2, x3} : Finset V) → xj ∈ ({x1, x2, x3} : Finset V) →
                  xi ≠ xj → G.Adj xi a → G.Adj xj b → False := by
                intro xi xj hi hj hij hia hjb
                have hxiL : xi ∈ layer2 G r := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                  rcases hi with rfl | rfl | rfl <;> assumption
                have hxjL : xj ∈ layer2 G r := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                  rcases hj with rfl | rfl | rfl <;> assumption
                have hia' : xi ≠ a := hia.ne
                have hja' : xj ≠ a := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                  rcases hj with rfl | rfl | rfl <;> assumption
                have hib' : xi ≠ b := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                  rcases hi with rfl | rfl | rfl <;> assumption
                have hjb' : xj ≠ b := hjb.ne
                exact hab.ne (hmatch2 xi a xj b hxiL ha hxjL hb hia hjb hij hib' (Ne.symm hja'))
              have h1ab := hto_ab x1 (by simp)
              have h2ab := hto_ab x2 (by simp)
              have h3ab := hto_ab x3 (by simp)
              by_cases h1a : G.Adj x1 a
              · have h2a : G.Adj x2 a := h2ab.resolve_right (fun h => hno_cross x1 x2 (by simp) (by simp) hx12 h1a h)
                have h3a : G.Adj x3 a := h3ab.resolve_right (fun h => hno_cross x1 x3 (by simp) (by simp) hx3x1.symm h1a h)
                exact ⟨a, ha, x1, hx1L, x2, hx2L, x3, hx3L,
                  hx1a.symm, hx2a.symm, hx3a.symm, hx12, hx3x1.symm, hx3x2.symm,
                  h1a.symm, h2a.symm, h3a.symm⟩
              · have h1b : G.Adj x1 b := h1ab.resolve_left h1a
                have h2b : G.Adj x2 b := h2ab.resolve_left (fun h => hno_cross x2 x1 (by simp) (by simp) hx12.symm h h1b)
                have h3b : G.Adj x3 b := h3ab.resolve_left (fun h => hno_cross x3 x1 (by simp) (by simp) hx3x1 h h1b)
                exact ⟨b, hb, x1, hx1L, x2, hx2L, x3, hx3L,
                  hx1b.symm, hx2b.symm, hx3b.symm, hx12, hx3x1.symm, hx3x2.symm,
                  h1b.symm, h2b.symm, h3b.symm⟩
            rcases hstar with ⟨c, hc, l1, hl1, l2, hl2, l3, hl3,
              hcl1, hcl2, hcl3, h12, h13, h23, ha1, ha2, ha3⟩
            -- In `K_{1,4}` with `3` at `c, l1, l2, l3`:
            -- `2e_c → e_{l1}` gives `4e_{l1} → 1@r`; `2e_{l2} → e_c` gives `2e_c → e_{l3}` giving `4e_{l3} → 1@r`!
            have hle : delta c 3 + delta l1 3 + delta l2 3 + delta l3 3 ≤ C := by
              intro x
              have hval : ∀ (a b : V) (k : ℕ), delta a k b = if b = a then k else 0 := fun _ _ _ => rfl
              simp only [addConf_apply, hval]
              split_ifs <;> subst_vars <;>
                first
                | (have := hall3 _ hc; omega)
                | (have := hall3 _ hl1; omega)
                | (have := hall3 _ hl2; omega)
                | (have := hall3 _ hl3; omega)
                | (exact (hcl1 rfl).elim)
                | (exact (hcl2 rfl).elim)
                | (exact (hcl3 rfl).elim)
                | (exact (h12 rfl).elim)
                | (exact (h13 rfl).elim)
                | (exact (h23 rfl).elim)
                | omega
            have hplay1 : Reach G (delta c 2 + delta l1 3) (delta l1 4) := by
              have := (hedge_push ha1).add_right (delta l1 3)
              convert this using 1; funext x; by_cases hx : x = l1 <;> simp [delta, hx]
            have hplay2 : Reach G (delta l2 2 + delta c 1 + delta l3 3) (delta l3 4) := by
              have hstep1 : Reach G (delta l2 2 + delta c 1) (delta c 2) := by
                have := (hedge_push ha2.symm).add_right (delta c 1)
                convert this using 1; funext x; by_cases hx : x = c <;> simp [delta, hx]
              have hstep2 : Reach G (delta c 2 + delta l3 3) (delta l3 4) := by
                have := (hedge_push ha3).add_right (delta l3 3)
                convert this using 1; funext x; by_cases hx : x = l3 <;> simp [delta, hx]
              exact (hstep1.add_right (delta l3 3)).trans hstep2
            have hd1 : CanDeliver G (delta l1 4) r 1 := by
              have hd : G.dist l1 r = 2 := by rw [G.dist_comm]; exact (mem_layer2 G r l1).mp hl1
              have := canDeliver_dist G hconn l1 r 1; rw [Nat.one_mul, hd] at this; norm_num at this; exact this
            have hd2 : CanDeliver G (delta l3 4) r 1 := by
              have hd : G.dist l3 r = 2 := by rw [G.dist_comm]; exact (mem_layer2 G r l3).mp hl3
              have := canDeliver_dist G hconn l3 r 1; rw [Nat.one_mul, hd] at this; norm_num at this; exact this
            have hcomb_eq : (delta c 2 + delta l1 3) + (delta l2 2 + delta c 1 + delta l3 3) ≤
                delta c 3 + delta l1 3 + delta l2 3 + delta l3 3 := by
              intro x
              by_cases hxc : x = c
              · subst hxc; simp [delta, hcl1, hcl2, hcl3]
              · by_cases hx1 : x = l1
                · subst hx1; simp [delta, hxc, h12, h13]
                · by_cases hx2 : x = l2
                  · subst hx2; simp [delta, hxc, hx1, h23]
                  · by_cases hx3 : x = l3
                    · subst hx3; simp [delta, hxc, hx1, hx2]
                    · simp [delta, hxc, hx1, hx2, hx3]
            exact ((hd1.of_reach hplay1).add (hd2.of_reach hplay2)).mono_conf (leConf_trans hcomb_eq hle)
        omega
    intro t ht
    have h := (optimal_affine_loss G hconn r).mpr hcf_bd t ht
    have : 2 ^ ecc G r * (t - 1) ≤ 4 * (t - 1) := by
      rw [hecc2]; norm_num
    omega

/-! ## 3. Cartesian Prism `G □ K₂` and Leaf-Rooted Claw `G □ K₁,₃` -/

/-- Cartesian prism `G □ K₂`. -/
def prism (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 rfl
    · exact G.loopless.irrefl p.1 h2⟩

lemma prism_connected {G : SimpleGraph V} (hconn : G.Connected) : (prism G).Connected := by
  have hreach : ∀ p q : V × Bool, (prism G).Reachable p q := by
    intro ⟨u, i⟩ ⟨v, j⟩
    have hhoriz : ∀ {a c : V} (w : G.Walk a c) (b : Bool), (prism G).Reachable (a, b) (c, b) := by
      intro a c w b; induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ _ hadj _ ih =>
        have hstep : (prism G).Adj (a₁, b) (a₂, b) := Or.inr ⟨rfl, hadj⟩
        exact hstep.reachable.trans ih
    rcases hconn.exists_walk_length_eq_dist u v with ⟨w, _⟩
    have h1 := hhoriz w i
    by_cases hij : i = j
    · subst hij; exact h1
    · have h2 : (prism G).Adj (v, i) (v, j) := Or.inl ⟨rfl, hij⟩
      exact h1.trans h2.reachable
  haveI : Nonempty (V × Bool) := ⟨(hconn.nonempty.some, false)⟩
  exact SimpleGraph.Connected.mk hreach

/-- Lift a legal sequence on `G` into fibre `b` of `prism G`. -/
lemma reach_in_prism_fibre {G : SimpleGraph V} (b : Bool) (A : Config V)
    {C₁ C₂ : Config V} (hr : Reach G C₁ C₂) :
    Reach (prism G)
      (fun p => if p.2 = b then C₁ p.1 else A p.1)
      (fun p => if p.2 = b then C₂ p.1 else A p.1) := by
  induction hr with
  | refl => exact Reach.refl _
  | @tail X Y _ hs ih =>
    rcases hs with ⟨u, v, hadj, hu, rfl⟩
    refine Reach.tail ih ⟨(u, b), (v, b), Or.inr ⟨rfl, hadj⟩, by simp [hu], ?_⟩
    funext ⟨x, c⟩
    by_cases hcb : c = b
    · subst hcb
      by_cases hxu : x = u
      · subst hxu; simp [fire]
      · by_cases hxv : x = v
        · subst hxv; simp [fire, hxu]
        · simp [fire, hxu, hxv]
    · simp [fire, hcb]

/-- Push all `⌊B(v)/2⌋` vertical pairs from fibre `true` to fibre `false` in `prism G`. -/
lemma reach_prism_vertical_drop {G : SimpleGraph V} (A B : Config V) :
    Reach (prism G)
      (fun p => if p.2 = false then A p.1 else B p.1)
      (fun p => if p.2 = false then A p.1 + B p.1 / 2 else B p.1 % 2) := by
  have hgen : ∀ S : Finset V,
      Reach (prism G)
        (fun p => if p.2 = false then A p.1 else B p.1)
        (fun p => if p.2 = false then A p.1 + (if p.1 ∈ S then B p.1 / 2 else 0)
                  else (if p.1 ∈ S then B p.1 % 2 else B p.1)) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      refine Eq.subst (motive := fun f => Reach (prism G) _ f) ?_ (Reach.refl _)
      funext ⟨x, c⟩; cases c <;> simp
    | @insert v s hv ih =>
      have hpush_v : ∀ (k : ℕ) (X : Config (V × Bool)),
          2 * k ≤ X (v, true) →
          Reach (prism G) X (fun p =>
            if p = (v, true) then X (v, true) - 2 * k
            else if p = (v, false) then X (v, false) + k
            else X p) := by
        intro k; induction k with
        | zero =>
          intro X _
          convert Reach.refl X using 1
          funext p; by_cases h1 : p = (v, true)
          · subst h1; simp
          · by_cases h2 : p = (v, false) <;> simp [h1, h2]
        | succ k ihk =>
          intro X hX
          have hstep : Step (prism G) X (fire X (v, true) (v, false)) :=
            ⟨(v, true), (v, false), Or.inl ⟨rfl, by simp⟩, by omega, rfl⟩
          refine Reach.head hstep ?_
          have hnext := ihk (fire X (v, true) (v, false)) (by simp [fire]; omega)
          convert hnext using 1
          funext p; by_cases h1 : p = (v, true)
          · subst h1; simp [fire]; omega
          · by_cases h2 : p = (v, false)
            · subst h2; simp [fire, h1]; omega
            · simp [fire, h1, h2]
      refine ih.trans ?_
      have h := hpush_v (B v / 2)
        (fun p => if p.2 = false then A p.1 + (if p.1 ∈ s then B p.1 / 2 else 0)
                  else (if p.1 ∈ s then B p.1 % 2 else B p.1))
        (by simp [hv]; exact Nat.mul_div_le (B v) 2)
      refine Eq.subst (motive := fun f => Reach (prism G) _ f) ?_ h
      funext ⟨x, c⟩
      cases c <;> by_cases hxv : x = v <;> simp [hxv, hv] <;> omega
  have h := hgen Finset.univ
  convert h using 1
  funext ⟨x, c⟩; cases c <;> simp

/-- Complete rooted prism closure for any connected graph satisfying rooted odd-2PP
(in particular every connected graph with `ecc(r) ≤ 2`, Theorem 12 in `main.tex`):
`π(G □ K₂, (r, false)) ≤ 2 * π(G, r)`. -/
theorem prism_le_two_pi_of_odd2PP (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (hodd : isRootedOdd2PP G hconn r) :
    pi (prism G) (prism_connected hconn) (r, false) 1 ≤ 2 * pi1 G hconn r := by
  rw [pi_le_iff]
  intro C hC
  let A : Config V := fun v => C (v, false)
  let B : Config V := fun v => C (v, true)
  have hC_eq : C = fun p => if p.2 = false then A p.1 else B p.1 := by
    funext ⟨x, c⟩; cases c <;> rfl
  have hmass_eq : mass A + mass B = mass C := by
    unfold mass
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ x : V, ∑ b : Bool, C (x, b) = ∑ x : V, (C (x, false) + C (x, true)) :=
      Finset.sum_congr rfl fun x _ => by simp [Nat.add_comm]
    rw [hsplit, Finset.sum_add_distrib]
  have hAB : 2 * pi1 G hconn r ≤ mass A + mass B := by omega
  by_cases hAr : 1 ≤ A r
  · exact ⟨C, Reach.refl C, hAr⟩
  · by_cases hBr2 : 2 ≤ B r
    · refine ⟨fire C (r, true) (r, false),
        Reach.single ⟨(r, true), (r, false), Or.inl ⟨rfl, by simp⟩, hBr2, rfl⟩, ?_⟩
      simp [fire]
    · by_cases hdrop : pi1 G hconn r ≤ mass A + pairCount B
      · have hreach := reach_prism_vertical_drop (G := G) A B
        have hwinA : CanDeliver G (A + halfConf B) r 1 :=
          canDeliver_of_mass_ge_pi G hconn r 1 (by rw [mass_add, mass_halfConf]; exact hdrop)
        rcases hwinA with ⟨D, hDr, hDr1⟩
        have hlift := reach_in_prism_fibre (G := G) false (fun v => B v % 2) hDr
        rw [hC_eq]
        exact ⟨_, hreach.trans hlift, by simpa using hDr1⟩
      · -- `mass A + pairCount B ≤ p - 1`, so `ceilMass B ≥ p + 1`!
        have hceil_ge : pi1 G hconn r + 1 ≤ ceilMass B := by
          have := mass_eq_pairCount_add_ceilMass B; omega
        by_cases hBr0 : B r = 0
        · -- `B r = 0` and `mass B + oddCount B = 2 * ceilMass B ≥ 2p + 2 > 2p`, so `h_r(B) ≥ 2`!
          have h2B : CanDeliver G B r 2 := by
            rw [canDeliver_iff_le_harvest]
            by_contra hlt; push Not at hlt
            have hbd := hodd B (by omega)
            have := mass_add_oddCount B; omega
          rcases h2B with ⟨D, hDr, hDr2⟩
          have hlift := reach_in_prism_fibre (G := G) true A hDr
          have hC_eq' : C = fun p => if p.2 = true then B p.1 else A p.1 := by
            funext ⟨x, c⟩; cases c <;> rfl
          rw [hC_eq']
          refine ⟨fire _ (r, true) (r, false),
            Reach.tail hlift ⟨(r, true), (r, false), Or.inl ⟨rfl, by simp⟩, by simpa using hDr2, rfl⟩, ?_⟩
          simp [fire]
        · -- `B r = 1`: remove `e_r` from `B`, giving `mass (B - e_r) ≥ p` ⇒ `h_r(B - e_r) ≥ 1`,
          -- leaving the initial pebble at `(r, true)` untouched to form `2@(r, true) → 1@(r, false)`!
          have hBr1 : B r = 1 := by omega
          let B' : Config V := B - delta r 1
          have hB'_ge_p : pi1 G hconn r ≤ mass B' := by
            have h3 : ceilMass B' ≤ mass B' := ceilMass_le_mass B'
            have h4 : ceilMass B = ceilMass B' + 1 := by
              unfold ceilMass
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
                  ← Finset.add_sum_erase _ (fun v => (B' v + 1) / 2) (Finset.mem_univ r)]
              have hr_eq : (B r + 1) / 2 = (B' r + 1) / 2 + 1 := by simp [B', delta, hBr1]
              have hrest : ∑ v ∈ Finset.univ.erase r, (B v + 1) / 2 =
                  ∑ v ∈ Finset.univ.erase r, (B' v + 1) / 2 :=
                Finset.sum_congr rfl fun v hv => by simp [B', delta, (Finset.mem_erase.mp hv).1]
              rw [hr_eq, hrest]; omega
            omega
          have hwinB' : CanDeliver G B' r 1 := canDeliver_of_mass_ge_pi G hconn r 1 hB'_ge_p
          have hB_eq : B = B' + delta r 1 := by
            funext v; by_cases hv : v = r
            · subst hv; simp [B', delta, hBr1]
            · simp [B', delta, hv]
          rcases hwinB' with ⟨D', hDr', hD'r1⟩
          have h2B : Reach G B (D' + delta r 1) := by rw [hB_eq]; exact hDr'.add_right _
          have hlift := reach_in_prism_fibre (G := G) true A h2B
          have hC_eq' : C = fun p => if p.2 = true then B p.1 else A p.1 := by
            funext ⟨x, c⟩; cases c <;> rfl
          rw [hC_eq']
          refine ⟨fire _ (r, true) (r, false),
            Reach.tail hlift ⟨(r, true), (r, false), Or.inl ⟨rfl, by simp⟩,
              by simp; omega, rfl⟩, ?_⟩
          simp [fire]

end PaperM2
