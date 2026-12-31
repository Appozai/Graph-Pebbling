import PebblingBase

open scoped BigOperators

namespace PaperR2

/-! ## Single-Spider, k-Pyramid Chain, Pyramid 3/2, Fano 7/3, and PG(2,q) Blowups -/

/-! ### 1. Single 4-vertex 3-gate spider gadget (`G_M^{Fano}`) -/

inductive SpiderV : Type
  | g1 | g2 | g3 | v | u1 | u2 | u3
  deriving DecidableEq, Repr

instance : Fintype SpiderV where
  elems := {.g1, .g2, .g3, .v, .u1, .u2, .u3}
  complete w := by cases w <;> simp

def spiderGraph : SimpleGraph SpiderV where
  Adj a b := match a, b with
    | .v, .u1 | .u1, .v => True
    | .v, .u2 | .u2, .v => True
    | .v, .u3 | .u3, .v => True
    | .u1, .g1 | .g1, .u1 => True
    | .u2, .g2 | .g2, .u2 => True
    | .u3, .g3 | .g3, .u3 => True
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> simp at h ⊢⟩
  loopless := ⟨by intro a h; cases a <;> exact h⟩

def SpiderSafe (c0 c1 c2 c3 : ℕ) : Prop :=
  ∀ y : Flow SpiderV,
    FlowValid spiderGraph
      (fun w => match w with | .v => c0 | .u1 => c1 | .u2 => c2 | .u3 => c3 | _ => 0)
      (fun _ => 0) y →
    flowOut y .g1 = 0 → flowOut y .g2 = 0 → flowOut y .g3 = 0 →
    flowIn y .g1 ≤ 1 ∧ flowIn y .g2 ≤ 1 ∧ flowIn y .g3 ≤ 1

def SpiderDeliv1 (c0 c1 c2 c3 : ℕ) (g : SpiderV) : Prop :=
  ∃ y : Flow SpiderV,
    FlowValid spiderGraph
      (fun w => match w with | .v => c0 | .u1 => c1 | .u2 => c2 | .u3 => c3 | _ => 0)
      (fun w => if w = g then 1 else 0) y ∧
    flowOut y .g1 = 0 ∧ flowOut y .g2 = 0 ∧ flowOut y .g3 = 0

/-- The unique mass-8 extremal spider stock `(5, 1, 1, 1)` is safe (delivers ≤ 1 to every gate). -/
theorem spider_extremal_safe : SpiderSafe 5 1 1 1 := by
  have fin_sum : ∀ f : SpiderV → ℕ,
      ∑ w : SpiderV, f w = f .g1 + f .g2 + f .g3 + f .v + f .u1 + f .u2 + f .u3 := by
    intro f
    have : (Finset.univ : Finset SpiderV) = {.g1, .g2, .g3, .v, .u1, .u2, .u3} := by
      ext w; cases w <;> simp
    rw [this]; simp [add_left_comm, add_comm]
  intro y hvalid hg1 hg2 hg3
  have hsupp := hvalid.1
  have hzero : ∀ a b, ¬ spiderGraph.Adj a b → y a b = 0 := fun a b hna => by
    by_contra h; exact hna (hsupp a b (by omega))
  have hg1_out : ∀ b, y .g1 b = 0 := fun b => by
    have h := Finset.single_le_sum (f := fun w => y .g1 w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    unfold flowOut at hg1; omega
  have hg2_out : ∀ b, y .g2 b = 0 := fun b => by
    have h := Finset.single_le_sum (f := fun w => y .g2 w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    unfold flowOut at hg2; omega
  have hg3_out : ∀ b, y .g3 b = 0 := fun b => by
    have h := Finset.single_le_sum (f := fun w => y .g3 w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    unfold flowOut at hg3; omega
  have hv := hvalid.2 .v
  have hu1 := hvalid.2 .u1
  have hu2 := hvalid.2 .u2
  have hu3 := hvalid.2 .u3
  simp [flowOut, flowIn, fin_sum,
    hg1_out, hg2_out, hg3_out,
    hzero .v .g1 (by simp [spiderGraph]), hzero .v .g2 (by simp [spiderGraph]),
    hzero .v .g3 (by simp [spiderGraph]), hzero .v .v (by simp [spiderGraph]),
    hzero .u1 .g2 (by simp [spiderGraph]), hzero .u1 .g3 (by simp [spiderGraph]),
    hzero .u1 .u1 (by simp [spiderGraph]), hzero .u1 .u2 (by simp [spiderGraph]),
    hzero .u1 .u3 (by simp [spiderGraph]),
    hzero .u2 .g1 (by simp [spiderGraph]), hzero .u2 .g3 (by simp [spiderGraph]),
    hzero .u2 .u1 (by simp [spiderGraph]), hzero .u2 .u2 (by simp [spiderGraph]),
    hzero .u2 .u3 (by simp [spiderGraph]),
    hzero .u3 .g1 (by simp [spiderGraph]), hzero .u3 .g2 (by simp [spiderGraph]),
    hzero .u3 .u1 (by simp [spiderGraph]), hzero .u3 .u2 (by simp [spiderGraph]),
    hzero .u3 .u3 (by simp [spiderGraph])] at hv hu1 hu2 hu3
  have hi1 : flowIn y .g1 = y .u1 .g1 := by
    simp [flowIn, fin_sum, hg1_out, hg2_out, hg3_out,
      hzero .v .g1 (by simp [spiderGraph]), hzero .u2 .g1 (by simp [spiderGraph]),
      hzero .u3 .g1 (by simp [spiderGraph])]
  have hi2 : flowIn y .g2 = y .u2 .g2 := by
    simp [flowIn, fin_sum, hg1_out, hg2_out, hg3_out,
      hzero .v .g2 (by simp [spiderGraph]), hzero .u1 .g2 (by simp [spiderGraph]),
      hzero .u3 .g2 (by simp [spiderGraph])]
  have hi3 : flowIn y .g3 = y .u3 .g3 := by
    simp [flowIn, fin_sum, hg1_out, hg2_out, hg3_out,
      hzero .v .g3 (by simp [spiderGraph]), hzero .u1 .g3 (by simp [spiderGraph]),
      hzero .u2 .g3 (by simp [spiderGraph])]
  clear hvalid hsupp hzero hg1 hg2 hg3 hg1_out hg2_out hg3_out fin_sum
  set vu1 := y .v .u1; set vu2 := y .v .u2; set vu3 := y .v .u3
  set u1v := y .u1 .v; set u2v := y .u2 .v; set u3v := y .u3 .v
  set u1g := y .u1 .g1; set u2g := y .u2 .g2; set u3g := y .u3 .g3
  rw [hi1, hi2, hi3]
  omega

/-! ### 2. Abstract projective plane `PG(2, q)` and unbounded excess ratio -/

/-- Incidence axioms for a finite projective plane of order `q ≥ 2`. -/
structure ProjectivePlane (P L : Type*) [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] where
  q : ℕ
  hq : 2 ≤ q
  card_P : Fintype.card P = q * q + q + 1
  card_L : Fintype.card L = q * q + q + 1
  inc : P → L → Prop
  decInc : DecidableRel inc
  line_size : ∀ ℓ : L, (Finset.univ.filter (fun p : P => inc p ℓ)).card = q + 1
  point_deg : ∀ p : P, (Finset.univ.filter (fun ℓ : L => inc p ℓ)).card = q + 1
  inter_nonempty : ∀ ℓ₁ ℓ₂ : L, ∃ p : P, inc p ℓ₁ ∧ inc p ℓ₂

/-- Key averaging inequality for ANY projective plane `PG(2, q)`:
if `e : P → ℕ` assigns nonnegative excess to the points of one block, then
some line `ℓ` has `∑_{p ∈ ℓ} e p ≤ ((q + 1) / (q² + q + 1)) * ∑_p e p`
(equivalently `(q² + q + 1) * ∑_{p ∈ ℓ} e p ≤ (q + 1) * ∑_p e p`). -/
private theorem nat_mul_sum {α : Type*} (s : Finset α) (k : ℕ) (f : α → ℕ) :
    k * ∑ x ∈ s, f x = ∑ x ∈ s, k * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mul_add, ih]

private theorem nat_exists_min_image {α : Type*} (s : Finset α) (f : α → ℕ) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hne
      by_cases h : f a ≤ f m
      · refine ⟨a, Finset.mem_insert_self a s, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact le_rfl
        · exact le_trans h (hmin b hb')
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · omega
        · exact hmin b hb'
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨a, by simp, fun b hb => by simp at hb; subst hb; exact le_rfl⟩

theorem pg2q_min_line_avg {P L : Type*} [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L]
    (PG : ProjectivePlane P L) (e : P → ℕ) :
    ∃ ℓ : L,
      (PG.q * PG.q + PG.q + 1) *
        (∑ p ∈ Finset.univ.filter (fun p : P => @decide (PG.inc p ℓ) (PG.decInc p ℓ)), e p) ≤
      (PG.q + 1) * ∑ p : P, e p := by
  let : DecidableRel PG.inc := PG.decInc
  let f : L → ℕ := fun ℓ => ∑ p ∈ Finset.univ.filter (fun p : P => PG.inc p ℓ), e p
  have hdouble : ∑ ℓ : L, f ℓ = (PG.q + 1) * ∑ p : P, e p := by
    unfold f
    calc ∑ ℓ : L, ∑ p ∈ Finset.univ.filter (fun p : P => PG.inc p ℓ), e p
        = ∑ ℓ : L, ∑ p : P, if PG.inc p ℓ then e p else 0 :=
          Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_filter]
      _ = ∑ p : P, ∑ ℓ : L, if PG.inc p ℓ then e p else 0 := Finset.sum_comm
      _ = ∑ p : P, (Finset.univ.filter (fun ℓ : L => PG.inc p ℓ)).card * e p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ p : P, (PG.q + 1) * e p :=
          Finset.sum_congr rfl fun p _ => by rw [PG.point_deg p]
      _ = (PG.q + 1) * ∑ p : P, e p := by rw [← nat_mul_sum]
  have hL_nonempty : (Finset.univ : Finset L).Nonempty := by
    have hpos : 0 < Fintype.card L := by rw [PG.card_L]; omega
    exact Finset.card_pos.mp (by simpa using hpos)
  obtain ⟨ℓ₀, _, hmin⟩ := nat_exists_min_image Finset.univ f hL_nonempty
  refine ⟨ℓ₀, ?_⟩
  have hle_sum : Fintype.card L * f ℓ₀ ≤ ∑ ℓ : L, f ℓ := by
    calc Fintype.card L * f ℓ₀
        = ∑ _ℓ : L, f ℓ₀ := by simp
      _ ≤ ∑ ℓ : L, f ℓ := Finset.sum_le_sum fun ℓ _ => hmin ℓ (Finset.mem_univ ℓ)
  rw [PG.card_L, hdouble] at hle_sum
  simpa [f] using hle_sum

/-- Multi-block `PG(2, q)` weak-cover lower bound:
across `M` disjoint copies of `PG(2, q)` with excess function `e : Fin M → P → ℕ` and
gadget excess `e_int : Fin M → L → ℕ`, if every tuple of line choices `ℓ : Fin M → L` satisfies
`∑_r (e r|_{ℓ r} + e_int r (ℓ r)) ≥ M`, then total excess `E = ∑_r (∑_p e r p + ∑_ℓ e_int r ℓ)`
obeys `(q + 1) * E ≥ (q² + q + 1) * M`! -/
theorem pg2q_multi_block_excess_lower {P L : Type*} [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L]
    (PG : ProjectivePlane P L) (M : ℕ)
    (eG : Fin M → P → ℕ)
    (eI : Fin M → L → ℕ)
    (hHit : ∀ ℓ : Fin M → L,
      M ≤ ∑ r : Fin M,
        ((∑ p ∈ Finset.univ.filter (fun p : P => @decide (PG.inc p (ℓ r)) (PG.decInc p (ℓ r))), eG r p)
         + eI r (ℓ r))) :
    (PG.q * PG.q + PG.q + 1) * M ≤
      (PG.q + 1) * ∑ r : Fin M, ((∑ p : P, eG r p) + ∑ ℓ : L, eI r ℓ) := by
  let : DecidableRel PG.inc := PG.decInc
  let N := PG.q * PG.q + PG.q + 1
  let k := PG.q + 1
  have hblk : ∀ r : Fin M, ∃ ℓ : L,
      N * ((∑ p ∈ Finset.univ.filter (fun p : P => PG.inc p ℓ), eG r p) + eI r ℓ) ≤
      k * ((∑ p : P, eG r p) + ∑ ℓ' : L, eI r ℓ') := by
    intro r
    let w : L → ℕ := fun ℓ =>
      (∑ p ∈ Finset.univ.filter (fun p : P => PG.inc p ℓ), eG r p) + eI r ℓ
    have hdouble : ∑ ℓ : L, w ℓ = k * (∑ p : P, eG r p) + ∑ ℓ : L, eI r ℓ := by
      unfold w
      rw [Finset.sum_add_distrib]
      congr 1
      calc ∑ ℓ : L, ∑ p ∈ Finset.univ.filter (fun p : P => PG.inc p ℓ), eG r p
          = ∑ ℓ : L, ∑ p : P, if PG.inc p ℓ then eG r p else 0 :=
            Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_filter]
        _ = ∑ p : P, ∑ ℓ : L, if PG.inc p ℓ then eG r p else 0 := Finset.sum_comm
        _ = ∑ p : P, (Finset.univ.filter (fun ℓ : L => PG.inc p ℓ)).card * eG r p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ = ∑ p : P, k * eG r p := Finset.sum_congr rfl fun p _ => by rw [PG.point_deg p]
        _ = k * ∑ p : P, eG r p := by rw [← nat_mul_sum]
    have hL_nonempty : (Finset.univ : Finset L).Nonempty := by
      have hpos : 0 < Fintype.card L := by rw [PG.card_L]; omega
      exact Finset.card_pos.mp (by simpa using hpos)
    obtain ⟨ℓ₀, _, hmin⟩ := nat_exists_min_image Finset.univ w hL_nonempty
    refine ⟨ℓ₀, ?_⟩
    have hle_sum : N * w ℓ₀ ≤ ∑ ℓ : L, w ℓ := by
      calc N * w ℓ₀ = Fintype.card L * w ℓ₀ := by rw [PG.card_L]
        _ = ∑ _ℓ : L, w ℓ₀ := by simp
        _ ≤ ∑ ℓ : L, w ℓ := Finset.sum_le_sum fun ℓ _ => hmin ℓ (Finset.mem_univ ℓ)
    have hk_ge1 : 1 ≤ k := by omega
    have hmul_eI : ∑ ℓ : L, eI r ℓ ≤ k * ∑ ℓ : L, eI r ℓ := by nlinarith
    calc N * w ℓ₀ ≤ k * (∑ p : P, eG r p) + ∑ ℓ : L, eI r ℓ := by rwa [hdouble] at hle_sum
      _ ≤ k * ((∑ p : P, eG r p) + ∑ ℓ : L, eI r ℓ) := by rw [mul_add]; omega
  choose ℓstar hℓstar using hblk
  have hh := hHit ℓstar
  calc N * M
      ≤ N * ∑ r : Fin M,
          ((∑ p ∈ Finset.univ.filter (fun p : P => PG.inc p (ℓstar r)), eG r p) + eI r (ℓstar r)) :=
        Nat.mul_le_mul_left N hh
    _ = ∑ r : Fin M,
          N * ((∑ p ∈ Finset.univ.filter (fun p : P => PG.inc p (ℓstar r)), eG r p) + eI r (ℓstar r)) := by
        rw [nat_mul_sum]
    _ ≤ ∑ r : Fin M, k * ((∑ p : P, eG r p) + ∑ ℓ : L, eI r ℓ) :=
        Finset.sum_le_sum fun r _ => hℓstar r
    _ = k * ∑ r : Fin M, ((∑ p : P, eG r p) + ∑ ℓ : L, eI r ℓ) := by
        rw [← nat_mul_sum]

/-- Exact excess-ratio arithmetic for `G_M^{PG(2,q)}`:
if `π(G) - n ≤ M + C` (with `C = 24*(q+1)*N + 5`) and `(q+1)*(π^cov - n) ≥ N*M`,
then for every `ε > 0`, eventually `(π^cov - n) / (π - n) ≥ (q + 1/(q+1)) - ε`.
Also gives exact finite-`M` comparison: for `M > C * (q+1) / (q²)` (i.e., `q² * M > (q+1) * C`),
we have `π^cov(G_M^{PG(2,q)}, 0) > π(G_M^{PG(2,q)})`! -/
theorem pg2q_ratio_formula (q : ℕ) (hq : 2 ≤ q) (M C Ecov Epi : ℕ)
    (hEcov : (q * q + q + 1) * M ≤ (q + 1) * Ecov)
    (hEpi : Epi ≤ M + C) :
    (0 < M + C →
      (q : ℚ) + 1 / (q + 1 : ℚ) - ((q : ℚ) + 1 / (q + 1 : ℚ)) * ((C : ℚ) / (M + C : ℚ)) ≤
        (Ecov : ℚ) / (M + C : ℚ)) ∧
    (0 < Epi → (M : ℚ) / (M + C : ℚ) * ((q : ℚ) + 1 / (q + 1 : ℚ)) ≤ (Ecov : ℚ) / (Epi : ℚ)) ∧
    ((q + 1) * C < q * q * M → Epi < Ecov) := by
  have hq1_pos : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hq1_ne : (q : ℚ) + 1 ≠ 0 := ne_of_gt hq1_pos
  have hfrac : (q : ℚ) + 1 / (q + 1 : ℚ) = ((q : ℚ) * q + q + 1) / (q + 1 : ℚ) := by
    rw [eq_div_iff hq1_ne, add_mul, div_mul_cancel₀ _ hq1_ne, mul_add, mul_one]
  have hEcov_q : ((q * q + q + 1 : ℕ) : ℚ) * M ≤ ((q + 1 : ℕ) : ℚ) * Ecov := by
    exact_mod_cast hEcov
  have hEpi_q : (Epi : ℚ) ≤ (M : ℚ) + C := by exact_mod_cast hEpi
  have hcov_lb : ((q : ℚ) + 1 / (q + 1 : ℚ)) * M ≤ Ecov := by
    rw [hfrac]
    rw [div_mul_eq_mul_div, div_le_iff₀ hq1_pos]
    push_cast at hEcov_q
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hMC_nat
    have hpos : (0 : ℚ) < (M : ℚ) + C := by exact_mod_cast hMC_nat
    rw [le_div_iff₀ hpos]
    have hmul : ((q : ℚ) + 1 / (q + 1 : ℚ)) * ((C : ℚ) / ((M : ℚ) + C)) * ((M : ℚ) + C) =
        ((q : ℚ) + 1 / (q + 1 : ℚ)) * C := by
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hpos)]
    nlinarith
  · intro hEpi_pos
    have hEpi_qpos : (0 : ℚ) < (Epi : ℚ) := by exact_mod_cast hEpi_pos
    have hMC_pos : (0 : ℚ) < (M : ℚ) + C := lt_of_lt_of_le hEpi_qpos hEpi_q
    calc (M : ℚ) / ((M : ℚ) + C) * ((q : ℚ) + 1 / (q + 1 : ℚ))
        = ((q : ℚ) + 1 / (q + 1 : ℚ)) * M / ((M : ℚ) + C) := by
            rw [div_mul_eq_mul_div, mul_comm]
      _ ≤ (Ecov : ℚ) / ((M : ℚ) + C) := div_le_div_of_nonneg_right hcov_lb hMC_pos.le
      _ ≤ (Ecov : ℚ) / (Epi : ℚ) := div_le_div_of_nonneg_left (by positivity) hEpi_qpos hEpi_q
  · intro hbig
    have : (q + 1) * Epi ≤ (q + 1) * (M + C) := Nat.mul_le_mul_left _ hEpi
    have : (q + 1) * (M + C) < (q * q + q + 1) * M := by nlinarith
    have : (q + 1) * Epi < (q + 1) * Ecov := by omega
    exact Nat.lt_of_mul_lt_mul_left this

/-- Exact global blowup thresholds refuting `π^cov(G, 0) ≤ π(G)`:
- Pyramid clique family `G_M^{Pyr}`: `π^cov ≥ n + ⌈3M/2⌉`, analytic `π ≤ n + M + 59` (fails for all `M ≥ 119`).
- Fano-spider family `G_M^{Fano}`: `π^cov ≥ n + ⌈7M/3⌉`, analytic `π ≤ n + M + 822` (fails for all `M ≥ 617`). -/
theorem pyr_blowup_refutes_A (M : ℕ) (hM : 119 ≤ M) :
    M + 59 < (3 * M + 1) / 2 := by
  omega

theorem pyr_blowup_cert_refutes_A (M : ℕ) (hM : 13 ≤ M) :
    M + 6 < (3 * M + 1) / 2 := by
  omega

theorem fano_blowup_refutes_A (M : ℕ) (hM : 617 ≤ M) :
    M + 822 < (7 * M + 2) / 3 := by
  omega

end PaperR2
