import WeightedTable

/-!
# Explicit Eventual Linearity in Edge-Weighted Graph Pebbling

For an `n`-vertex connected simple graph with symmetric integer edge weights
`a u v ≥ 2`, define `M = n^2`, `A = n * (M + 1)`, and for each root `y`:
`T_y = A + n * (R_y - 1)`. Globally put `R = max_y R_y` and `T = A + n * (R - 1)`.

This module establishes:
1. Residual reduction `reduceBoard` and the finite residual formula for
   `piRoot W y t` whenever `t ≥ A`.
2. Rooted explicit eventual linearity (`rooted_eventual_linear`) with exact
   slope `R_y`, onset `T_y`, offset bound `0 ≤ γ_y ≤ (n - 1) * (R_y - 1)`,
   and a persistent worst-source witness (`rooted_persistent_witness`).
3. Global explicit eventual linearity (`global_eventual_linear`) with exact
   slope `R`, onset `T`, offset bound `0 ≤ γ ≤ (n - 1) * (R - 1)`, and a
   persistent worst-root/source witness (`global_persistent_witness`).
4. Explicit verification of the one-vertex boundary case (`one_vertex_price`).
-/

open scoped BigOperators

namespace WeightedPebbling

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M = n^2`. -/
def Mparam (V : Type*) [Fintype V] : ℕ :=
  Fintype.card V * Fintype.card V

/-- `A = n * (M + 1) = n * (n^2 + 1)`. -/
def Aparam (V : Type*) [Fintype V] : ℕ :=
  Fintype.card V * (Mparam V + 1)

/-- Rooted onset threshold `T_y = n * (n^2 + 1) + n * (R_y - 1)`. -/
noncomputable def Troot (W : WeightedGraph V) (y : V) : ℕ :=
  Aparam V + Fintype.card V * (R_root W y - 1)

/-- Global onset threshold `T = n * (n^2 + 1) + n * (R - 1)`. -/
noncomputable def Tglob (W : WeightedGraph V) : ℕ :=
  Aparam V + Fintype.card V * (R_glob W - 1)

lemma card_pos (W : WeightedGraph V) : 1 ≤ Fintype.card V :=
  Fintype.card_pos_iff.mpr W.conn.nonempty

lemma Aparam_pos (W : WeightedGraph V) : 1 ≤ Aparam V := by
  unfold Aparam
  have hn := card_pos W
  exact Nat.mul_pos hn (Nat.succ_pos _)

lemma Aparam_le_Troot (W : WeightedGraph V) (y : V) : Aparam V ≤ Troot W y :=
  Nat.le_add_right _ _

lemma Troot_le_Tglob (W : WeightedGraph V) (y : V) : Troot W y ≤ Tglob W := by
  unfold Troot Tglob
  have h := R_root_le_R_glob W y
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-! ### Residual boards and coordinatewise reduction -/

/-- Residual board condition: `U v < (M + 1) * cost W y v` for every vertex `v`. -/
def IsResidual (W : WeightedGraph V) (y : V) (U : Board V) : Prop :=
  ∀ v : V, U v < (Mparam V + 1) * cost W y v

/-- Coordinate `v` is eligible on `U` if `M * cost W y v ≤ U v`. -/
def Eligible (W : WeightedGraph V) (y : V) (U : Board V) (v : V) : Prop :=
  Mparam V * cost W y v ≤ U v

/-- Number of groups of size `cost W y v` stripped from coordinate `v`. -/
noncomputable def stripCount (W : WeightedGraph V) (y : V) (B : Board V) (v : V) : ℕ :=
  if (Mparam V + 1) * cost W y v ≤ B v then
    B v / cost W y v - Mparam V
  else
    0

/-- Residual board obtained by repeatedly subtracting `cost W y v` while stock `≥ (M + 1) * cost W y v`. -/
noncomputable def reduceBoard (W : WeightedGraph V) (y : V) (B : Board V) : Board V :=
  fun v => B v - stripCount W y B v * cost W y v

lemma reduceBoard_isResidual (W : WeightedGraph V) (y : V) (B : Board V) :
    IsResidual W y (reduceBoard W y B) := by
  intro v
  unfold reduceBoard stripCount
  have hc := cost_pos W y v
  by_cases h : (Mparam V + 1) * cost W y v ≤ B v
  · simp only [h, ↓reduceIte]
    have hdiv_ge : Mparam V + 1 ≤ B v / cost W y v :=
      (Nat.le_div_iff_mul_le hc).mpr h
    have heq : B v = (B v / cost W y v) * cost W y v + B v % cost W y v := by
      have := Nat.div_add_mod (B v) (cost W y v)
      linarith
    have hmod : B v % cost W y v < cost W y v := Nat.mod_lt _ hc
    have hsub : B v - (B v / cost W y v - Mparam V) * cost W y v
        = Mparam V * cost W y v + B v % cost W y v := by
      have hmul : (B v / cost W y v - Mparam V) * cost W y v + Mparam V * cost W y v
          = (B v / cost W y v) * cost W y v := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [hsub, Nat.add_mul, Nat.one_mul]
    omega
  · simp only [h, ↓reduceIte, Nat.zero_mul, Nat.sub_zero]
    omega

lemma stripCount_pos_eligible (W : WeightedGraph V) (y : V) (B : Board V) (v : V)
    (hpos : 0 < stripCount W y B v) : Eligible W y (reduceBoard W y B) v := by
  unfold Eligible reduceBoard
  unfold stripCount at hpos ⊢
  have hc := cost_pos W y v
  by_cases h : (Mparam V + 1) * cost W y v ≤ B v
  · simp only [h, ↓reduceIte] at hpos ⊢
    have hdiv_ge : Mparam V + 1 ≤ B v / cost W y v :=
      (Nat.le_div_iff_mul_le hc).mpr h
    have hle : (B v / cost W y v) * cost W y v ≤ B v := Nat.div_mul_le_self _ _
    have hmul : (B v / cost W y v - Mparam V) * cost W y v + Mparam V * cost W y v
        = (B v / cost W y v) * cost W y v := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  · simp [h] at hpos

lemma stripCount_mul_le (W : WeightedGraph V) (y : V) (B : Board V) (v : V) :
    stripCount W y B v * cost W y v ≤ B v := by
  unfold stripCount
  by_cases h : (Mparam V + 1) * cost W y v ≤ B v
  · simp only [h, ↓reduceIte]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _)
  · simp [h]

lemma mass_reduceBoard_add (W : WeightedGraph V) (y : V) (B : Board V) :
    mass (reduceBoard W y B) + (∑ v : V, stripCount W y B v * cost W y v) = mass B := by
  unfold mass reduceBoard
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (stripCount_mul_le W y B v)

/-- Coordinate periodicity implies `mu B = mu (reduceBoard B) + ∑ stripCount B v`. -/
lemma mu_eq_mu_reduceBoard_add (W : WeightedGraph V) (y : V) (B : Board V) :
    mu W y B = mu W y (reduceBoard W y B) + ∑ v : V, stripCount W y B v := by
  set U := reduceBoard W y B
  set q := stripCount W y B
  have hgen : ∀ S : Finset V,
      mu W y (fun v => U v + if v ∈ S then q v * cost W y v else 0)
        = mu W y U + ∑ v ∈ S, q v := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      let B_s : Board V := fun v => U v + if v ∈ s then q v * cost W y v else 0
      have heq : (fun v => U v + if v ∈ insert a s then q v * cost W y v else 0)
          = addAt B_s a (q a * cost W y a) := by
        funext v
        by_cases hva : v = a
        · subst hva; simp [B_s, addAt, ha]
        · simp [B_s, addAt, hva]
      rw [heq]
      by_cases hqa : q a = 0
      · rw [hqa, Nat.zero_mul, addAt_zero, Nat.zero_add]
        exact ih
      · have helig : Mparam V * cost W y a ≤ B_s a := by
          have h := stripCount_pos_eligible W y B a (Nat.pos_of_ne_zero hqa)
          unfold Eligible at h
          simp only [B_s, ha, ↓reduceIte, Nat.add_zero]
          exact h
        rw [mu_add_mul_cost_eq W y a B_s (q a) helig, ih]
        omega
  have hfull : (fun v => U v + if v ∈ (Finset.univ : Finset V) then q v * cost W y v else 0)
      = B := by
    funext v
    simp only [Finset.mem_univ, ↓reduceIte, U, q, reduceBoard]
    exact Nat.sub_add_cancel (stripCount_mul_le W y B v)
  have h := hgen Finset.univ
  rw [hfull] at h
  exact h

/-- Every residual board has `mu W y U < A = n * (n^2 + 1)`. -/
lemma mu_lt_Aparam_of_isResidual (W : WeightedGraph V) (y : V) {U : Board V}
    (hU : IsResidual W y U) : mu W y U < Aparam V := by
  have hpot := delivers_mul_costProd_le_pot (delivers_mu W y U)
  have hLpos : 0 < costProd W y := costProd_pos W y
  have hlt : pot W y U < Aparam V * costProd W y := by
    unfold pot Aparam
    have hsum_lt : ∑ v : V, U v * potWt W y v < ∑ _v : V, (Mparam V + 1) * costProd W y := by
      refine Finset.sum_lt_sum ?_ ⟨y, Finset.mem_univ y, ?_⟩
      · intro v _
        have hv := le_of_lt (hU v)
        calc U v * potWt W y v
            ≤ (Mparam V + 1) * cost W y v * potWt W y v := Nat.mul_le_mul_right _ hv
          _ = (Mparam V + 1) * (cost W y v * potWt W y v) := by ring
          _ = (Mparam V + 1) * costProd W y := by rw [cost_mul_potWt]
      · have hy := hU y
        have hwp : 0 < potWt W y y := potWt_pos W y y
        calc U y * potWt W y y
            < (Mparam V + 1) * cost W y y * potWt W y y := Nat.mul_lt_mul_of_pos_right hy hwp
          _ = (Mparam V + 1) * (cost W y y * potWt W y y) := by ring
          _ = (Mparam V + 1) * costProd W y := by rw [cost_mul_potWt]
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_assoc] using hsum_lt
  have hmul_lt : mu W y U * costProd W y < Aparam V * costProd W y := lt_of_le_of_lt hpot hlt
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- Direct mass bound for residual boards: `mass U + 1 ≤ A * R_y`. -/
lemma mass_add_one_le_Aparam_mul_R_root (W : WeightedGraph V) (y : V) {U : Board V}
    (hU : IsResidual W y U) : mass U + 1 ≤ Aparam V * R_root W y := by
  have hsum : mass U ≤ ∑ _v : V, ((Mparam V + 1) * R_root W y - 1) := by
    unfold mass
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := hU v
    have hc := cost_le_R_root W y v
    have hmul : (Mparam V + 1) * cost W y v ≤ (Mparam V + 1) * R_root W y :=
      Nat.mul_le_mul_left _ hc
    omega
  have hcard := card_pos W
  have hMR_pos : 1 ≤ (Mparam V + 1) * R_root W y :=
    Nat.mul_pos (Nat.succ_pos _) (R_root_pos W y)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have heq : Fintype.card V * ((Mparam V + 1) * R_root W y - 1) + Fintype.card V
      = Aparam V * R_root W y := by
    unfold Aparam
    have h1 : Fintype.card V * ((Mparam V + 1) * R_root W y - 1) + Fintype.card V
        = Fintype.card V * (((Mparam V + 1) * R_root W y - 1) + 1) := by ring
    rw [h1, Nat.sub_add_cancel hMR_pos]
    ring
  omega

/-- Key slope-dominance estimate for any residual board and eligible vertex with slope `< R_y`. -/
lemma line_le_mul_R_root (W : WeightedGraph V) (y : V) {U : Board V}
    (hU : IsResidual W y U) {v : V} {t : ℕ}
    (ht : Troot W y ≤ t) (hr : cost W y v < R_root W y) :
    mass U + 1 + (t - 1 - mu W y U) * cost W y v ≤ t * R_root W y := by
  set R := R_root W y
  set r := cost W y v
  set m := mu W y U
  have hm_lt : m < Aparam V := mu_lt_Aparam_of_isResidual W y hU
  have hr_pos : 1 ≤ r := cost_pos W y v
  have hmass := mass_le_R_root_mul_mu_add W y U
  have ht_ge_A : Aparam V ≤ t := (Aparam_le_Troot W y).trans ht
  have hstep1 : (t - 1 - m) * r + m * R + 1 ≤ t * r + (R - r) * m := by
    have ht1 : m + 1 ≤ t := by omega
    have heq1 : (t - 1 - m) + (m + 1) = t := by omega
    have hR : r + (R - r) = R := by omega
    have hcalc : (t - 1 - m) * r + m * R + r = t * r + (R - r) * m := by nlinarith
    omega
  have hdiff_ge : 1 ≤ R - r := by omega
  have hstep2 : (R - r) * m + Fintype.card V * (R - 1) ≤ (R - r) * t := by
    unfold Troot at ht
    nlinarith
  have hmass' : mass U ≤ m * R + Fintype.card V * (R - 1) := by
    rw [Nat.mul_comm]; exact hmass
  have hRsum : t * r + (R - r) * t = t * R := by
    have hR : r + (R - r) = R := by omega
    nlinarith
  have hgoal : mass U + 1 + (t - 1 - m) * r ≤ t * R := by omega
  exact hgoal

/-- Exact finite residual formula (lower bound from any residual board). -/
lemma residual_const_le_piRoot (W : WeightedGraph V) (y : V) {U : Board V}
    (hU : IsResidual W y U) {t : ℕ} (ht : Aparam V ≤ t) :
    mass U + 1 ≤ piRoot W y t := by
  have hm := mu_lt_Aparam_of_isResidual W y hU
  refine mass_add_one_le_piRoot_of_not_delivers ?_
  rw [delivers_iff_le_mu]
  omega

/-- Exact finite residual formula (lower bound from any residual board and eligible vertex). -/
lemma residual_line_le_piRoot (W : WeightedGraph V) (y : V) {U : Board V}
    (hU : IsResidual W y U) {v : V} (hv : Eligible W y U v) {t : ℕ} (ht : Aparam V ≤ t) :
    mass U + 1 + (t - 1 - mu W y U) * cost W y v ≤ piRoot W y t := by
  have hm := mu_lt_Aparam_of_isResidual W y hU
  set k := t - 1 - mu W y U
  have hmu : mu W y (addAt U v (k * cost W y v)) = t - 1 := by
    rw [mu_add_mul_cost_eq W y v U k hv]
    omega
  have hnot : ¬ Delivers W (addAt U v (k * cost W y v)) y t := by
    rw [delivers_iff_le_mu, hmu]
    omega
  have h := mass_add_one_le_piRoot_of_not_delivers hnot
  rw [mass_addAt] at h
  linarith

/-- Exact finite residual formula for `piRoot W y t` whenever `t ≥ A = n * (n^2 + 1)`. -/
theorem piRoot_eq_finite_residual (W : WeightedGraph V) (y : V) {t : ℕ}
    (ht : Aparam V ≤ t) :
    (∀ U : Board V, IsResidual W y U → mass U + 1 ≤ piRoot W y t) ∧
    (∀ U : Board V, IsResidual W y U → ∀ v : V, Eligible W y U v →
      mass U + 1 + (t - 1 - mu W y U) * cost W y v ≤ piRoot W y t) ∧
    (∃ U : Board V, IsResidual W y U ∧
      (piRoot W y t = mass U + 1 ∨
       ∃ v : V, Eligible W y U v ∧
         piRoot W y t = mass U + 1 + (t - 1 - mu W y U) * cost W y v)) := by
  classical
  refine ⟨fun U hU => residual_const_le_piRoot W y hU ht,
          fun U hU v hv => residual_line_le_piRoot W y hU hv ht, ?_⟩
  -- Since piRoot ≥ 1, there is a losing board B of mass piRoot - 1.
  have hpi_pos : 1 ≤ piRoot W y t := by
    have hR := R_root_pos W y
    have hA := Aparam_pos W
    have hge := piRoot_ge_mul_R_root W y t
    exact le_trans (Nat.mul_pos (by omega) hR) hge
  have hex_lose : ∃ B : Board V, mass B = piRoot W y t - 1 ∧ ¬ Delivers W B y t := by
    by_contra hnone
    push Not at hnone
    have hle : piRoot W y t ≤ piRoot W y t - 1 := by
      rw [piRoot_le_iff]
      intro B hB
      -- Take a subboard of mass exactly piRoot - 1.
      have hsub_exists : ∀ (m : ℕ) (C : Board V), m ≤ mass C →
          ∃ C' : Board V, bLe C' C ∧ mass C' = m := by
        intro m
        induction m with
        | zero => intro C _; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, mass_zero⟩
        | succ m ihm =>
          intro C hC
          rcases ihm C (by omega) with ⟨C', hle', hm'⟩
          have hexv : ∃ v : V, C' v < C v := by
            by_contra hall
            push Not at hall
            have : mass C ≤ mass C' := Finset.sum_le_sum fun v _ => hall v
            omega
          rcases hexv with ⟨v, hv⟩
          refine ⟨addAt C' v 1, ?_, ?_⟩
          · intro u
            by_cases huv : u = v
            · subst huv; simp [addAt]; omega
            · simp [addAt, huv, hle' u]
          · rw [mass_addAt, hm']
      rcases hsub_exists (piRoot W y t - 1) B hB with ⟨B', hle', hm'⟩
      exact delivers_mono_board (hnone B' hm') hle'
    omega
  rcases hex_lose with ⟨B, hmassB, hnotB⟩
  let U := reduceBoard W y B
  let q := stripCount W y B
  have hU_res : IsResidual W y U := reduceBoard_isResidual W y B
  have hmu_eq : mu W y B = mu W y U + ∑ v : V, q v := mu_eq_mu_reduceBoard_add W y B
  have hmu_lt : mu W y B < t := by
    rw [delivers_iff_le_mu] at hnotB; omega
  have hsum_q_le : (∑ v : V, q v) ≤ t - 1 - mu W y U := by omega
  have hmass_eq : mass U + ∑ v : V, q v * cost W y v = mass B :=
    mass_reduceBoard_add W y B
  refine ⟨U, hU_res, ?_⟩
  let eligSet : Finset V := Finset.univ.filter (fun v => Eligible W y U v)
  by_cases hemp : eligSet.Nonempty
  · rcases Finset.exists_mem_eq_sup' hemp (fun v => cost W y v) with ⟨vstar, hvstar_mem, hvstar_eq⟩
    have hvstar_elig : Eligible W y U vstar := (Finset.mem_filter.mp hvstar_mem).2
    have hsum_le : ∑ v : V, q v * cost W y v ≤ (∑ v : V, q v) * cost W y vstar := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hqv : q v = 0
      · simp [hqv]
      · have hv_mem : v ∈ eligSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            stripCount_pos_eligible W y B v (Nat.pos_of_ne_zero hqv)⟩
        have hcle : cost W y v ≤ cost W y vstar := by
          rw [← hvstar_eq]; exact Finset.le_sup' (fun v => cost W y v) hv_mem
        exact Nat.mul_le_mul_left _ hcle
    have hupper : piRoot W y t ≤ mass U + 1 + (t - 1 - mu W y U) * cost W y vstar := by
      have h1 : (∑ v : V, q v) * cost W y vstar ≤ (t - 1 - mu W y U) * cost W y vstar :=
        Nat.mul_le_mul_right _ hsum_q_le
      omega
    have hlower := residual_line_le_piRoot W y hU_res hvstar_elig ht
    exact Or.inr ⟨vstar, hvstar_elig, le_antisymm hupper hlower⟩
  · have hall_zero : ∀ v : V, q v = 0 := by
      intro v
      by_contra hne
      have hv_elig := stripCount_pos_eligible W y B v (Nat.pos_of_ne_zero hne)
      exact hemp ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_elig⟩⟩
    have hsum_zero : ∑ v : V, q v * cost W y v = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hall_zero v]
    have hupper : piRoot W y t ≤ mass U + 1 := by omega
    have hlower := residual_const_le_piRoot W y hU_res ht
    exact Or.inl (le_antisymm hupper hlower)

/-- The canonical nonnegative additive offset `γ_y` for root `y`:
    `max (0, max_{U residual, v eligible, cost v = R_y} ((mass U + 1) - (mu U + 1) * R_y))`. -/
noncomputable def offsetRoot (W : WeightedGraph V) (y : V) : ℕ :=
  piRoot W y (Troot W y) - Troot W y * R_root W y

/-- Exact formula expressing the excess over `t * R_y` for any residual board and max-slope vertex. -/
private lemma residual_excess_eq (W : WeightedGraph V) (y : V) {U : Board V}
    (hU : IsResidual W y U) {t : ℕ} (ht : Aparam V ≤ t) :
    mass U + 1 + (t - 1 - mu W y U) * R_root W y
      ≤ t * R_root W y + ((mass U + 1) - (mu W y U + 1) * R_root W y) := by
  have hm := mu_lt_Aparam_of_isResidual W y hU
  have heq : (t - 1 - mu W y U) + (mu W y U + 1) = t := by omega
  have hmul : (t - 1 - mu W y U) * R_root W y + (mu W y U + 1) * R_root W y
      = t * R_root W y := by
    rw [← Nat.add_mul, heq]
  omega

/-- Rooted explicit eventual linearity (**Theorem 1**):
    For every root `y`, putting `R_y = R_root W y` and `T_y = n * (n^2 + 1) + n * (R_y - 1)`,
    there is an offset `γ_y` with `0 ≤ γ_y ≤ (n - 1) * (R_y - 1)` such that
    `piRoot W y t = t * R_y + γ_y` for all `t ≥ T_y`. -/
theorem rooted_eventual_linear (W : WeightedGraph V) (y : V) :
    (∀ t : ℕ, Troot W y ≤ t →
      piRoot W y t = t * R_root W y + offsetRoot W y) ∧
    offsetRoot W y ≤ (Fintype.card V - 1) * (R_root W y - 1) := by
  set R := R_root W y
  set T := Troot W y
  -- Auxiliary: for every t ≥ T, the difference `piRoot W y t - t * R` equals the supremum
  -- of `(mass U + 1) - (mu U + 1) * R` over residual U with an eligible max-slope vertex.
  have hchar : ∀ t : ℕ, T ≤ t →
      (∀ U : Board V, IsResidual W y U → ∀ v : V, Eligible W y U v → cost W y v = R →
        (mass U + 1) - (mu W y U + 1) * R ≤ piRoot W y t - t * R) ∧
      (piRoot W y t - t * R = 0 ∨
        ∃ (U : Board V) (v : V), IsResidual W y U ∧ Eligible W y U v ∧ cost W y v = R ∧
          piRoot W y t = mass U + 1 + (t - 1 - mu W y U) * R ∧
          piRoot W y t - t * R = (mass U + 1) - (mu W y U + 1) * R) := by
    intro t ht
    have htA : Aparam V ≤ t := (Aparam_le_Troot W y).trans ht
    rcases piRoot_eq_finite_residual W y htA with ⟨_, hline, hach⟩
    constructor
    · intro U hU v hv hcv
      have hl := hline U hU v hv
      rw [hcv] at hl
      have hm := mu_lt_Aparam_of_isResidual W y hU
      have hmul : (t - 1 - mu W y U) * R + (mu W y U + 1) * R = t * R := by
        rw [← Nat.add_mul]; congr 1; omega
      have hge := piRoot_ge_mul_R_root W y t
      change t * R ≤ piRoot W y t at hge
      omega
    · rcases hach with ⟨U, hU, hcase⟩
      rcases hcase with hconst | ⟨v, hv, hline_eq⟩
      · left
        have h1 : mass U + 1 ≤ Aparam V * R := mass_add_one_le_Aparam_mul_R_root W y hU
        have h2 : Aparam V * R ≤ t * R := Nat.mul_le_mul_right R htA
        omega
      · by_cases hlt : cost W y v < R
        · left
          have h1 : mass U + 1 + (t - 1 - mu W y U) * cost W y v ≤ t * R :=
            line_le_mul_R_root W y hU ht hlt
          omega
        · have heq : cost W y v = R := le_antisymm (cost_le_R_root W y v) (by omega)
          rw [heq] at hline_eq
          have hm := mu_lt_Aparam_of_isResidual W y hU
          have hmul : (t - 1 - mu W y U) * R + (mu W y U + 1) * R = t * R := by
            rw [← Nat.add_mul]; congr 1; omega
          have hge := piRoot_ge_mul_R_root W y t
          right
          refine ⟨U, v, hU, hv, heq, hline_eq, ?_⟩
          omega
  have hconst : ∀ t : ℕ, T ≤ t → piRoot W y t - t * R = offsetRoot W y := by
    intro t ht
    unfold offsetRoot
    apply le_antisymm
    · rcases (hchar t ht).2 with h0 | ⟨U, v, hU, hv, hcv, _, hdiff⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hdiff]; exact (hchar T le_rfl).1 U hU v hv hcv
    · rcases (hchar T le_rfl).2 with h0 | ⟨U, v, hU, hv, hcv, _, hdiff⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hdiff]; exact (hchar t ht).1 U hU v hv hcv
  refine ⟨?_, ?_⟩
  · intro t ht
    have hge : t * R ≤ piRoot W y t := piRoot_ge_mul_R_root W y t
    have hsub := hconst t ht
    omega
  · rcases (hchar T le_rfl).2 with h0 | ⟨U, v, hU, _, _, _, hdiff⟩
    · unfold offsetRoot
      change piRoot W y T - T * R ≤ _
      omega
    · unfold offsetRoot
      change piRoot W y T - T * R ≤ _
      rw [hdiff]
      have hmass : mass U ≤ R * mu W y U + Fintype.card V * (R - 1) :=
        mass_le_R_root_mul_mu_add W y U
      have hn := card_pos W
      have hR := R_root_pos W y
      have hexp : Fintype.card V * (R - 1) + 1 = (Fintype.card V - 1) * (R - 1) + R := by
        have h1 : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
        calc Fintype.card V * (R - 1) + 1
            = ((Fintype.card V - 1) + 1) * (R - 1) + 1 := by rw [← h1]
          _ = (Fintype.card V - 1) * (R - 1) + ((R - 1) + 1) := by ring
          _ = (Fintype.card V - 1) * (R - 1) + R := by rw [Nat.sub_add_cancel hR]
      have hmuR : (mu W y U + 1) * R = R * mu W y U + R := by ring
      omega

/-- Rooted persistent witness: for every `t ≥ T_y`, there exist a source `x` with `cost W y x = R_y`
    and a losing board `C` of mass `piRoot W y t - 1` such that `C + k * R_y e_x` fails to deliver
    `t + k` pebbles to `y` for every `k ≥ 0`. -/
theorem rooted_persistent_witness (W : WeightedGraph V) (y : V) {t : ℕ}
    (ht : Troot W y ≤ t) :
    ∃ (x : V) (C : Board V),
      cost W y x = R_root W y ∧
      mass C = piRoot W y t - 1 ∧
      ∀ k : ℕ, ¬ Delivers W (addAt C x (k * R_root W y)) y (t + k) := by
  set R := R_root W y
  have hlin := (rooted_eventual_linear W y).1
  have htA : Aparam V ≤ t := (Aparam_le_Troot W y).trans ht
  by_cases hoff : offsetRoot W y = 0
  · rcases not_delivers_pile W y t (by have := Aparam_pos W; omega) with ⟨x, hx, _⟩
    refine ⟨x, addAt (fun _ => 0) x (t * R - 1), hx, ?_, ?_⟩
    · rw [hlin t ht, hoff, Nat.add_zero, mass_addAt, mass_zero, Nat.zero_add]
    · intro k
      have hpos : 1 ≤ t * R := Nat.mul_pos (by have := Aparam_pos W; omega) (R_root_pos W y)
      have hpile : addAt (addAt (fun _ => 0) x (t * R - 1)) x (k * R)
          = addAt (fun _ => 0) x ((t + k) * R - 1) := by
        rw [addAt_add]
        congr 1
        rw [Nat.add_mul]
        omega
      rw [hpile]
      intro hdel
      have hpot := delivers_mul_costProd_le_pot hdel
      have heval : pot W y (addAt (fun _ => 0) x ((t + k) * R - 1))
          = ((t + k) * R - 1) * potWt W y x := by
        unfold pot addAt; simp
      rw [heval] at hpot
      have hL : costProd W y = R * potWt W y x := by
        change costProd W y = R_root W y * potWt W y x
        rw [← hx, cost_mul_potWt]
      rw [hL, ← Nat.mul_assoc] at hpot
      have hle := Nat.le_of_mul_le_mul_right hpot (potWt_pos W y x)
      have hpos_tk : 1 ≤ (t + k) * R :=
        Nat.mul_pos (by have := Aparam_pos W; omega) (R_root_pos W y)
      omega
  · -- offsetRoot > 0: extract the maximizing residual board U and eligible max-slope vertex v.
    rcases (piRoot_eq_finite_residual W y htA).2.2 with ⟨U, hU, hcase⟩
    rcases hcase with hconst | ⟨v, hv, hline_eq⟩
    · exfalso
      have h1 : mass U + 1 ≤ Aparam V * R := mass_add_one_le_Aparam_mul_R_root W y hU
      have h2 : Aparam V * R ≤ t * R := Nat.mul_le_mul_right R htA
      have h3 : piRoot W y t = t * R + offsetRoot W y := hlin t ht
      omega
    · have hcv : cost W y v = R := by
        by_contra hne
        have hlt : cost W y v < R := lt_of_le_of_ne (cost_le_R_root W y v) hne
        have h1 : mass U + 1 + (t - 1 - mu W y U) * cost W y v ≤ t * R :=
          line_le_mul_R_root W y hU ht hlt
        have h3 : piRoot W y t = t * R + offsetRoot W y := hlin t ht
        omega
      rw [hcv] at hline_eq
      have hm := mu_lt_Aparam_of_isResidual W y hU
      refine ⟨v, addAt U v ((t - 1 - mu W y U) * R), hcv, ?_, ?_⟩
      · rw [mass_addAt]; omega
      · intro k
        have heq : addAt (addAt U v ((t - 1 - mu W y U) * R)) v (k * R)
            = addAt U v ((t + k - 1 - mu W y U) * R) := by
          rw [addAt_add]; congr 1; rw [← Nat.add_mul]; congr 1; omega
        rw [heq, delivers_iff_le_mu]
        have hmu : mu W y (addAt U v ((t + k - 1 - mu W y U) * R))
            = mu W y U + (t + k - 1 - mu W y U) := by
          rw [← hcv]
          exact mu_add_mul_cost_eq W y v U _ hv
        rw [hmu]
        omega

/-- Global additive offset `γ = piGlob W (Tglob W) - Tglob W * R_glob W`. -/
noncomputable def offsetGlob (W : WeightedGraph V) : ℕ :=
  piGlob W (Tglob W) - Tglob W * R_glob W

/-- Global explicit eventual linearity (**Theorem 2**):
    Putting `R = max_{x, y} cost W y x` and `T = n * (n^2 + 1) + n * (R - 1)`,
    we have `piGlob W t = t * R + offsetGlob W` for all `t ≥ T`, with
    `offsetGlob W ≤ (n - 1) * (R - 1)`. -/
theorem global_eventual_linear (W : WeightedGraph V) :
    (∀ t : ℕ, Tglob W ≤ t →
      piGlob W t = t * R_glob W + offsetGlob W) ∧
    offsetGlob W ≤ (Fintype.card V - 1) * (R_glob W - 1) := by
  set R := R_glob W
  set T := Tglob W
  let maxRoots : Finset V := Finset.univ.filter (fun y => R_root W y = R)
  have hmax_ne : maxRoots.Nonempty := by
    rcases exists_R_root_eq_R_glob W with ⟨y, hy⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
  have hglob_eq_sup : ∀ t : ℕ, T ≤ t →
      piGlob W t = t * R + maxRoots.sup' hmax_ne (fun y => offsetRoot W y) := by
    intro t ht
    apply le_antisymm
    · rcases exists_piRoot_eq_piGlob W t with ⟨y, hy⟩
      rw [← hy]
      by_cases hRy : R_root W y = R
      · have hlin := (rooted_eventual_linear W y).1 t ((Troot_le_Tglob W y).trans ht)
        rw [hlin, hRy]
        have hmem : y ∈ maxRoots := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hRy⟩
        exact Nat.add_le_add_left (Finset.le_sup' (fun z => offsetRoot W z) hmem) _
      · have hlt : R_root W y < R := lt_of_le_of_ne (R_root_le_R_glob W y) hRy
        have hwin := piRoot_le_window W y t
        have hle_tR : t * R_root W y + Fintype.card V * (R_root W y - 1) ≤ t * R := by
          have ht_ge : Fintype.card V * (R - 1) ≤ t := by
            change Aparam V + Fintype.card V * (R - 1) ≤ t at ht; omega
          have h1 : Fintype.card V * (R_root W y - 1) ≤ Fintype.card V * (R - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hdiff : 1 ≤ R - R_root W y := by omega
          nlinarith
        exact le_trans (hwin.trans hle_tR) (Nat.le_add_right _ _)
    · rcases Finset.exists_mem_eq_sup' hmax_ne (fun y => offsetRoot W y) with ⟨y, hymem, hyeq⟩
      have hRy : R_root W y = R := (Finset.mem_filter.mp hymem).2
      rw [hyeq]
      have hlin := (rooted_eventual_linear W y).1 t ((Troot_le_Tglob W y).trans ht)
      rw [← hRy, ← hlin]
      exact piRoot_le_piGlob W y t
  have hoff_eq : offsetGlob W = maxRoots.sup' hmax_ne (fun y => offsetRoot W y) := by
    unfold offsetGlob
    change piGlob W T - T * R = _
    rw [hglob_eq_sup T le_rfl]
    omega
  refine ⟨fun t ht => by rw [hglob_eq_sup t ht, hoff_eq], ?_⟩
  rw [hoff_eq]
  rcases Finset.exists_mem_eq_sup' hmax_ne (fun y => offsetRoot W y) with ⟨y, hymem, hyeq⟩
  have hRy : R_root W y = R := (Finset.mem_filter.mp hymem).2
  rw [hyeq, ← hRy]
  exact (rooted_eventual_linear W y).2

/-- Global persistent witness: for every `t ≥ T`, there exist a root `y`, a source `x`
    with `cost W y x = R`, and a losing board `C` of mass `piGlob W t - 1` certifying
    `piRoot W y (t + k) = piGlob W (t + k) = piGlob W t + k * R` for all `k ≥ 0`. -/
theorem global_persistent_witness (W : WeightedGraph V) {t : ℕ} (ht : Tglob W ≤ t) :
    ∃ (y x : V) (C : Board V),
      R_root W y = R_glob W ∧
      cost W y x = R_glob W ∧
      mass C = piGlob W t - 1 ∧
      (∀ k : ℕ, ¬ Delivers W (addAt C x (k * R_glob W)) y (t + k)) ∧
      (∀ k : ℕ, piRoot W y (t + k) = piGlob W (t + k) ∧
        piGlob W (t + k) = piGlob W t + k * R_glob W) := by
  set R := R_glob W
  let maxRoots : Finset V := Finset.univ.filter (fun y => R_root W y = R)
  have hmax_ne : maxRoots.Nonempty := by
    rcases exists_R_root_eq_R_glob W with ⟨y, hy⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
  rcases Finset.exists_mem_eq_sup' hmax_ne (fun y => offsetRoot W y) with ⟨y, hymem, hyeq⟩
  have hRy : R_root W y = R := (Finset.mem_filter.mp hymem).2
  have hpi_eq : ∀ k : ℕ, piRoot W y (t + k) = piGlob W (t + k) ∧
      piGlob W (t + k) = piGlob W t + k * R := by
    intro k
    have htk : Tglob W ≤ t + k := le_trans ht (Nat.le_add_right t k)
    have hgk := (global_eventual_linear W).1 (t + k) htk
    have hg0 := (global_eventual_linear W).1 t ht
    have hrk := (rooted_eventual_linear W y).1 (t + k) ((Troot_le_Tglob W y).trans htk)
    have hoff_eq : offsetGlob W = offsetRoot W y := by
      unfold offsetGlob
      have h0 := (global_eventual_linear W).1 (Tglob W) le_rfl
      -- Compute directly via the sup' equality at t
      have hsup : ∀ s : ℕ, Tglob W ≤ s →
          piGlob W s = s * R + maxRoots.sup' hmax_ne (fun z => offsetRoot W z) := by
        intro s hs
        apply le_antisymm
        · rcases exists_piRoot_eq_piGlob W s with ⟨z, hz⟩
          rw [← hz]
          by_cases hRz : R_root W z = R
          · rw [(rooted_eventual_linear W z).1 s ((Troot_le_Tglob W z).trans hs), hRz]
            exact Nat.add_le_add_left
              (Finset.le_sup' (fun w => offsetRoot W w)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hRz⟩)) _
          · have hlt : R_root W z < R := lt_of_le_of_ne (R_root_le_R_glob W z) hRz
            have hwin := piRoot_le_window W z s
            have hs_ge : Fintype.card V * (R - 1) ≤ s := by
              change Aparam V + Fintype.card V * (R - 1) ≤ s at hs; omega
            have h1 : Fintype.card V * (R_root W z - 1) ≤ Fintype.card V * (R - 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have hdiff : 1 ≤ R - R_root W z := by omega
            have hle_sR : s * R_root W z + Fintype.card V * (R_root W z - 1) ≤ s * R := by
              nlinarith
            exact le_trans (hwin.trans hle_sR) (Nat.le_add_right _ _)
        · rw [hyeq, ← hRy, ← (rooted_eventual_linear W y).1 s ((Troot_le_Tglob W y).trans hs)]
          exact piRoot_le_piGlob W y s
      change piGlob W (Tglob W) - Tglob W * R = offsetRoot W y
      rw [hsup (Tglob W) le_rfl, hyeq]
      omega
    constructor
    · rw [hrk, hgk, hRy, hoff_eq]
    · rw [hgk, hg0, Nat.add_mul]
      change t * R + k * R + offsetGlob W = t * R + offsetGlob W + k * R
      omega
  rcases rooted_persistent_witness W y ((Troot_le_Tglob W y).trans ht) with ⟨x, C, hx, hmass, hfail⟩
  refine ⟨y, x, C, hRy, hRy ▸ hx, ?_, ?_, hpi_eq⟩
  · have h0 := (hpi_eq 0).1
    simpa using h0 ▸ hmass
  · intro k
    simpa [hRy] using hfail k

/-- One-vertex boundary case: when `|V| = 1`, `R = 1`, `T = 2`, and `piGlob W t = t` for all `t`. -/
theorem one_vertex_price (W : WeightedGraph V) (hcard : Fintype.card V = 1) :
    R_glob W = 1 ∧ Tglob W = 2 ∧ (∀ t : ℕ, piGlob W t = t) := by
  have huniq : ∀ u v : V, u = v := (Fintype.card_eq_one_iff.mp hcard) |> fun ⟨a, ha⟩ u v =>
    (ha u).trans (ha v).symm
  have hcost : ∀ y v : V, cost W y v = 1 := by
    intro y v; rw [huniq v y, cost_self]
  have hRroot : ∀ y : V, R_root W y = 1 := by
    intro y
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun v _ => by rw [hcost]
    · exact R_root_pos W y
  have hRglob : R_glob W = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun y _ => by rw [hRroot]
    · exact R_glob_pos W
  have hTglob : Tglob W = 2 := by
    unfold Tglob Aparam Mparam
    rw [hcard, hRglob]
  have hpi : ∀ t : ℕ, piGlob W t = t := by
    intro t
    apply le_antisymm
    · rcases exists_piRoot_eq_piGlob W t with ⟨y, hy⟩
      rw [← hy]
      have h := piRoot_le_window W y t
      simpa [hRroot y] using h
    · have h := piGlob_ge_mul_R_glob W t
      simpa [hRglob] using h
  exact ⟨hRglob, hTglob, hpi⟩

end WeightedPebbling
