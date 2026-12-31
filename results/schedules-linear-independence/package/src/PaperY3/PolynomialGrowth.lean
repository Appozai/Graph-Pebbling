import PaperY3.GrowthUpper

/-!
# Exact Polynomial Growth Lower Bounds (Theorem 15)

Complete 4-stage lower-bound construction (handling disconnected multi-component graphs)
with injective alternating-edge padding:
- Stage 1: triangular geometric blocks recovering `x` uniquely from `D`.
- Stage 2: componentwise hub distribution leaving `≥ 2nL` at every nonisolated vertex
  without raising `D`.
- Stage 3: `n` rationally independent edge shifts (two opposite edges of a root edge per
  component, plus one outward shortest-path parent edge per remaining vertex) recovering
  `y` uniquely from `Δ`.
- Stage 4: pigeonhole over length `≤ C_G L` + injective alternating-edge padding, yielding
  `a_ℓ = Ω_G(ℓ^{2n-1})` for every `ℓ ≥ C_G` and `dim_K 𝒜_M = Ω_G(M^{2n})` for every
  `M ≥ 4 C_G` over every field `K`.
-/

set_option linter.unusedSectionVars false

namespace PaperY3

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Explicit growth constant `H_n = 2 n^2 2^n`. -/
def growthH (n : ℕ) : ℕ := 2 * n ^ 2 * 2 ^ n

/-- Explicit growth constant `C_n = (H_n + 1) 4^n + 2 n^2 2^n + n`. -/
def growthC (n : ℕ) : ℕ := (growthH n + 1) * 4 ^ n + 2 * n ^ 2 * 2 ^ n + n

theorem growthH_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ growthH n := by
  unfold growthH
  have h1 : 1 ≤ n ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  nlinarith

theorem growthC_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ growthC n := by
  unfold growthC; omega

/-- Concatenate a list of repeated-edge blocks `(edge, count)`. -/
def repeatBlocks : List ((V × V) × ℕ) → List (V × V)
  | [] => []
  | (e, m) :: rest => List.replicate m e ++ repeatBlocks rest

theorem repeatBlocks_append (a b : List ((V × V) × ℕ)) :
    repeatBlocks (a ++ b) = repeatBlocks a ++ repeatBlocks b := by
  induction a with
  | nil => simp [repeatBlocks]
  | cons x xs ih => simp [repeatBlocks, ih, List.append_assoc]

theorem repeatBlocks_acceptedEdges (G : SimpleGraph V) (bs : List ((V × V) × ℕ))
    (h : ∀ b ∈ bs, G.Adj b.1.1 b.1.2) : AcceptedEdges G (repeatBlocks bs) := by
  induction bs with
  | nil => exact acceptedEdges_nil G
  | cons b rest ih =>
      simp only [repeatBlocks]
      apply acceptedEdges_append
      · intro e he
        have : e = b.1 := (List.mem_replicate.mp he).2
        simpa [this] using h b (by simp)
      · exact ih fun b' hb' => h b' (by simp [hb'])

theorem repeatBlocks_length (bs : List ((V × V) × ℕ)) :
    (repeatBlocks bs).length = (bs.map Prod.snd).sum := by
  induction bs with
  | nil => simp [repeatBlocks]
  | cons b rest ih => simp [repeatBlocks, ih]

theorem repeatBlocks_delta (bs : List ((V × V) × ℕ)) (w : V) :
    scheduleDelta (repeatBlocks bs) w =
      (bs.map fun b => (b.2 : ℤ) * moveDelta b.1 w).sum := by
  induction bs with
  | nil => simp [repeatBlocks]
  | cons b rest ih =>
      simp [repeatBlocks, scheduleDelta_append, scheduleDelta_replicate, ih]

theorem repeatBlocks_take_split (bs : List ((V × V) × ℕ)) (m : ℕ) :
    (∃ k, ∃ hk : k < bs.length, ∃ r ≤ (bs[k]'hk).2,
      (repeatBlocks bs).take m = repeatBlocks (bs.take k) ++ List.replicate r (bs[k]'hk).1) ∨
    (repeatBlocks bs).take m = repeatBlocks bs := by
  induction bs generalizing m with
  | nil => right; simp [repeatBlocks]
  | cons b rest ih =>
      by_cases hm : m ≤ b.2
      · left
        refine ⟨0, by simp, m, by simpa using hm, ?_⟩
        simp only [repeatBlocks, List.take_zero, List.getElem_cons_zero, List.nil_append]
        rw [List.take_append_of_le_length (by simpa using hm), List.take_replicate,
          Nat.min_eq_left hm]
      · rcases ih (m - b.2) with ⟨k, hk, r, hr, heq⟩ | hfull
        · left
          refine ⟨k + 1, by simpa using hk, r, by simpa using hr, ?_⟩
          simp only [repeatBlocks, List.take_succ_cons, List.getElem_cons_succ, List.append_assoc]
          rw [List.take_append, List.take_of_length_le (by simp; omega),
            List.length_replicate, heq]
        · right
          simp only [repeatBlocks]
          rw [List.take_append, List.take_of_length_le (by simp; omega),
            List.length_replicate, hfull]

/-! ### Stage 1: Triangular Geometric Blocks -/

theorem sum_pow_four_mul_three (k : ℕ) : 3 * (∑ j ∈ Finset.range k, 4 ^ j) + 1 = 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Exact demand, positivity, residual, and length bound for Stage 1. -/
theorem stage1_interface (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : 2 ≤ n) (idx : Fin n ≃ { w : V // w ∈ nonisoSet G })
    (nbr : Fin n → Fin n) (hnbr : ∀ i, G.Adj (idx i).1 (idx (nbr i)).1)
    {L : ℕ} (hL : 1 ≤ L) (x : Fin n → ℕ)
    (hx_lo : ∀ i : Fin n, growthH n * 4 ^ i.val * L ≤ x i)
    (hx_hi : ∀ i : Fin n, x i < growthH n * 4 ^ i.val * L + L) :
    let S1 : List (V × V) :=
      repeatBlocks (List.ofFn fun i : Fin n => (((idx i).1, (idx (nbr i)).1), x i))
    AcceptedEdges G S1 ∧
    (∀ i : Fin n,
      (prefixNeed S1 (idx i).1 : ℤ) =
        2 * (x i : ℤ) - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ)) ∧
    (∀ i : Fin n, 1 ≤ prefixNeed S1 (idx i).1) ∧
    (∀ i : Fin n,
      (prefixNeed S1 (idx i).1 : ℤ) + scheduleDelta S1 (idx i).1 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val ∧ nbr j = i), (x j : ℤ)) ∧
    S1.length ≤ (growthH n + 1) * 4 ^ n * L := by
  classical
  intro S1
  have hHpos : 1 ≤ growthH n := growthH_pos hn
  have hidx_ne : ∀ {i j : Fin n}, i ≠ j → (idx i).1 ≠ (idx j).1 := fun h heq =>
    h (idx.injective (Subtype.ext heq))
  let bs : List ((V × V) × ℕ) := List.ofFn fun i : Fin n => (((idx i).1, (idx (nbr i)).1), x i)
  have hbs_len : bs.length = n := List.length_ofFn
  have hedges : AcceptedEdges G S1 := by
    apply repeatBlocks_acceptedEdges G
    intro b hb; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb; exact hnbr i
  -- Geometric spacing: ∑_{j < i} x j < x i
  have hgeom : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j) < x i := by
    intro i
    have hterm : ∀ j : Fin n, x j ≤ 2 * growthH n * L * 4 ^ j.val := by
      intro j
      have hj := hx_hi j
      have hp : 1 ≤ 4 ^ j.val := Nat.one_le_pow _ _ (by omega)
      have h1 : L ≤ growthH n * 4 ^ j.val * L := by
        have hpos : 1 ≤ growthH n * 4 ^ j.val := Nat.mul_pos hHpos (by omega)
        calc L = 1 * L := (one_mul L).symm
          _ ≤ (growthH n * 4 ^ j.val) * L := Nat.mul_le_mul_right L hpos
      nlinarith
    have hfilt_le :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), 4 ^ j.val ≤
          ∑ m ∈ Finset.range i.val, 4 ^ m := by
      have hsub : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).image Fin.val ⊆
          Finset.range i.val := by
        intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), 4 ^ j.val
            = ∑ m ∈ (Finset.univ.filter (fun j : Fin n => j.val < i.val)).image Fin.val, 4 ^ m := by
              rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
        _ ≤ ∑ m ∈ Finset.range i.val, 4 ^ m := Finset.sum_le_sum_of_subset hsub
    have hstep :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j ≤
          2 * growthH n * L * (∑ m ∈ Finset.range i.val, 4 ^ m) := by
      calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
                (2 * growthH n * L * 4 ^ j.val) := Finset.sum_le_sum fun j _ => hterm j
        _ = 2 * growthH n * L *
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), 4 ^ j.val :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * growthH n * L * (∑ m ∈ Finset.range i.val, 4 ^ m) :=
              Nat.mul_le_mul_left _ hfilt_le
    have hpow := sum_pow_four_mul_three i.val
    have h2lt3 : 2 * (∑ m ∈ Finset.range i.val, 4 ^ m) < 4 ^ i.val := by omega
    have hHL_pos : 0 < growthH n * L := Nat.mul_pos hHpos hL
    have hlt_pow : 2 * growthH n * L * (∑ m ∈ Finset.range i.val, 4 ^ m) <
        growthH n * 4 ^ i.val * L := by nlinarith
    exact lt_of_lt_of_le (lt_of_le_of_lt hstep hlt_pow) (hx_lo i)
  have hdelta_move : ∀ (j i : Fin n),
      moveDelta ((idx j).1, (idx (nbr j)).1) (idx i).1 =
        (if j = i then -2 else 0) + (if nbr j = i then 1 else 0) := by
    intro j i
    have hne : j ≠ nbr j := fun heq => by
      have hadj := hnbr j
      rw [← heq] at hadj
      exact G.loopless.irrefl _ hadj
    unfold moveDelta
    by_cases hji : j = i
    · rw [hji]; simp only [↓reduceIte, Ne.symm (hji ▸ hne)]; simp
    · have hne1 : (idx i).1 ≠ (idx j).1 := hidx_ne (Ne.symm hji)
      by_cases hni : nbr j = i
      · rw [hni]; simp [hne1, hji]
      · have hne2 : (idx i).1 ≠ (idx (nbr j)).1 := hidx_ne (Ne.symm hni)
        simp [hne1, hne2, hji, hni]
  -- Exact delta after the first `k` blocks
  have hdelta_blocks : ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n),
      scheduleDelta (repeatBlocks (bs.take k)) (idx i).1 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k ∧ nbr j = i), (x j : ℤ)) -
        (if i.val < k then 2 * (x i : ℤ) else 0) := by
    intro k hk i
    rw [repeatBlocks_delta]
    have htake : bs.take k =
        (List.finRange k).map fun t => (((idx ⟨t.val, by omega⟩).1,
          (idx (nbr ⟨t.val, by omega⟩)).1), x ⟨t.val, by omega⟩) := by
      apply List.ext_getElem
      · simp [hbs_len, Nat.min_eq_left hk]
      · intro t h1 h2; simp [bs]
    rw [htake, List.map_map]
    have hl : ((List.finRange k).map (fun t : Fin k => (x ⟨t.val, by omega⟩ : ℤ) *
          moveDelta ((idx ⟨t.val, by omega⟩).1, (idx (nbr ⟨t.val, by omega⟩)).1) (idx i).1)).sum =
        ∑ t : Fin k, (x ⟨t.val, by omega⟩ : ℤ) *
          moveDelta ((idx ⟨t.val, by omega⟩).1, (idx (nbr ⟨t.val, by omega⟩)).1) (idx i).1 :=
      (Fin.sum_univ_def _).symm
    change ((List.finRange k).map (fun t : Fin k => (x ⟨t.val, by omega⟩ : ℤ) *
          moveDelta ((idx ⟨t.val, by omega⟩).1, (idx (nbr ⟨t.val, by omega⟩)).1) (idx i).1)).sum = _
    rw [hl]
    have hbij :
        ∑ t : Fin k, (x ⟨t.val, by omega⟩ : ℤ) *
          moveDelta ((idx ⟨t.val, by omega⟩).1, (idx (nbr ⟨t.val, by omega⟩)).1) (idx i).1 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          (x j : ℤ) * moveDelta ((idx j).1, (idx (nbr j)).1) (idx i).1 := by
      symm
      apply Finset.sum_bij (fun (j : Fin n) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
      · intro _ _; exact Finset.mem_univ _
      · intro j1 _ j2 _ heq
        apply Fin.ext
        have := congrArg (fun x : Fin k => x.val) heq
        simpa using this
      · intro t _
        exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hrewrite :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          (x j : ℤ) * moveDelta ((idx j).1, (idx (nbr j)).1) (idx i).1 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k ∧ nbr j = i), (x j : ℤ)) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k ∧ j = i), 2 * (x j : ℤ)) := by
      have : ∀ j : Fin n, (x j : ℤ) * moveDelta ((idx j).1, (idx (nbr j)).1) (idx i).1 =
          (if nbr j = i then (x j : ℤ) else 0) - (if j = i then 2 * (x j : ℤ) else 0) := by
        intro j; rw [hdelta_move j i]; split_ifs <;> ring
      calc
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
              ((if nbr j = i then (x j : ℤ) else 0) - (if j = i then 2 * (x j : ℤ) else 0)) :=
            Finset.sum_congr rfl fun j _ => this j
        _ = (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
              if nbr j = i then (x j : ℤ) else 0) -
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
              if j = i then 2 * (x j : ℤ) else 0) := Finset.sum_sub_distrib _ _
        _ = _ := by
            congr 1 <;> rw [← Finset.sum_filter] <;> simp [Finset.filter_filter]
    rw [hrewrite]; congr 1
    by_cases hi : i.val < k
    · rw [ite_eq_left hi]
      have hset : Finset.univ.filter (fun j : Fin n => j.val < k ∧ j = i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
      rw [hset, Finset.sum_singleton]
    · rw [ite_eq_right hi]
      have hset : Finset.univ.filter (fun j : Fin n => j.val < k ∧ j = i) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; exact hi h1
      rw [hset, Finset.sum_empty]
  -- Lower bound on all prefixes of `S1`
  have hprefix_lb : ∀ (m : ℕ), m ≤ S1.length → ∀ (i : Fin n),
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ)) -
        2 * (x i : ℤ) ≤
      scheduleDelta (S1.take m) (idx i).1 := by
    intro m _ i
    change _ ≤ scheduleDelta ((repeatBlocks bs).take m) (idx i).1
    rcases repeatBlocks_take_split bs m with ⟨k, hk, r, hr, heq⟩ | hfull
    · have hkn : k < n := by omega
      rw [heq, scheduleDelta_append, scheduleDelta_replicate, hdelta_blocks k (by omega) i]
      have hget : bs[k]'hk = (((idx ⟨k, hkn⟩).1, (idx (nbr ⟨k, hkn⟩)).1), x ⟨k, hkn⟩) := by
        simp [bs]
      have hr_le : r ≤ x ⟨k, hkn⟩ := by rwa [hget] at hr
      rw [hget, hdelta_move ⟨k, hkn⟩ i]
      by_cases hki : k < i.val
      · have hne : (⟨k, hkn⟩ : Fin n) ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right (by omega : ¬ i.val < k), sub_zero, ite_eq_right hne, zero_add]
        have hsum_le :
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), x j ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j :=
          Finset.sum_le_sum_of_subset fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
        have hlt_xi :
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ) <
              (x i : ℤ) := by exact_mod_cast lt_of_le_of_lt hsum_le (hgeom i)
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k ∧ nbr j = i), (x j : ℤ) :=
          Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
        have hr_nn : 0 ≤ (r : ℤ) * (if nbr ⟨k, hkn⟩ = i then 1 else 0) := by
          split_ifs <;> omega
        linarith
      · by_cases hkeq : k = i.val
        · have hfi : (⟨k, hkn⟩ : Fin n) = i := Fin.ext hkeq
          have hni : nbr ⟨k, hkn⟩ ≠ i := fun he => by
            have hadj := hnbr ⟨k, hkn⟩
            rw [he, hfi] at hadj
            exact G.loopless.irrefl _ hadj
          rw [ite_eq_right (by omega : ¬ i.val < k), sub_zero, ite_eq_left hfi, ite_eq_right hni, add_zero]
          have hfilt_eq :
              Finset.univ.filter (fun j : Fin n => j.val < k ∧ nbr j = i) =
              Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i) := by
            subst hkeq; rfl
          rw [hfilt_eq]
          have hrx : (r : ℤ) ≤ (x i : ℤ) := by exact_mod_cast (show r ≤ x i by simpa [hfi] using hr_le)
          linarith
        · have hne : (⟨k, hkn⟩ : Fin n) ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [ite_eq_left (by omega : i.val < k), ite_eq_right hne, zero_add]
          have hsub_sum :
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ) ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k ∧ nbr j = i), (x j : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2.1; omega,
                 (Finset.mem_filter.mp hj).2.2⟩)
              (fun _ _ _ => Int.natCast_nonneg _)
          have hr_nn : 0 ≤ (r : ℤ) * (if nbr ⟨k, hkn⟩ = i then 1 else 0) := by
            split_ifs <;> omega
          omega
    · rw [hfull, show repeatBlocks bs = repeatBlocks (bs.take n) by rw [← hbs_len, List.take_length]]
      rw [hdelta_blocks n (Nat.le_refl n) i, ite_eq_left i.isLt]
      have hsub_sum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n ∧ nbr j = i), (x j : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2.2⟩)
          (fun _ _ _ => Int.natCast_nonneg _)
      omega
  -- Exact demand formula
  have hD_exact : ∀ i : Fin n,
      (prefixNeed S1 (idx i).1 : ℤ) =
        2 * (x i : ℤ) - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ) := by
    intro i
    have hsum_le :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), x j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j :=
      Finset.sum_le_sum_of_subset fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    have hlt_xi :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ) <
          (x i : ℤ) := by exact_mod_cast lt_of_le_of_lt hsum_le (hgeom i)
    apply le_antisymm
    · set Dval := Int.toNat (2 * (x i : ℤ) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ))
      have hle : prefixNeed S1 (idx i).1 ≤ Dval := by
        rw [prefixNeed_le_iff]; intro m hm; have := hprefix_lb m hm i; omega
      omega
    · have happ : S1 = repeatBlocks (bs.take (i.val + 1)) ++ repeatBlocks (bs.drop (i.val + 1)) := by
        change repeatBlocks bs = _
        rw [← repeatBlocks_append, List.take_append_drop]
      have hlen_take : (repeatBlocks (bs.take (i.val + 1))).length ≤ S1.length := by
        rw [happ, List.length_append]; omega
      have hpre := (prefixNeed_le_iff S1 (idx i).1 (prefixNeed S1 (idx i).1)).mp
        (Nat.le_refl _) (repeatBlocks (bs.take (i.val + 1))).length hlen_take
      have htake_eq : S1.take (repeatBlocks (bs.take (i.val + 1))).length =
          repeatBlocks (bs.take (i.val + 1)) := by rw [happ, List.take_left]
      rw [htake_eq, hdelta_blocks (i.val + 1) (by omega) i, ite_eq_left (by omega)] at hpre
      have hfilt_eq :
          Finset.univ.filter (fun j : Fin n => j.val < i.val + 1 ∧ nbr j = i) =
          Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          have hne : j ≠ i := fun he => by
            have hadj := hnbr j
            rw [h2, he] at hadj
            exact G.loopless.irrefl _ hadj
          have hval_ne : j.val ≠ i.val := fun hv => hne (Fin.ext hv)
          exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      rw [hfilt_eq] at hpre
      omega
  have hD_pos : ∀ i : Fin n, 1 ≤ prefixNeed S1 (idx i).1 := by
    intro i
    have hd := hD_exact i
    have hsum_le :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), x j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j :=
      Finset.sum_le_sum_of_subset fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    have hxi : 1 ≤ x i := le_trans (by
      have hp : 1 ≤ 4 ^ i.val := Nat.one_le_pow _ _ (by omega)
      calc 1 ≤ growthH n * 4 ^ i.val := Nat.mul_pos hHpos hp
        _ ≤ (growthH n * 4 ^ i.val) * L := Nat.le_mul_of_pos_right _ hL) (hx_lo i)
    have hlt_xi :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ) <
          (x i : ℤ) := by exact_mod_cast lt_of_le_of_lt hsum_le (hgeom i)
    omega
  have hres : ∀ i : Fin n,
      (prefixNeed S1 (idx i).1 : ℤ) + scheduleDelta S1 (idx i).1 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val ∧ nbr j = i), (x j : ℤ) := by
    intro i
    have hfull : scheduleDelta S1 (idx i).1 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n ∧ nbr j = i), (x j : ℤ)) -
        2 * (x i : ℤ) := by
      have heq : S1 = repeatBlocks (bs.take n) := by
        change repeatBlocks bs = _; rw [← hbs_len, List.take_length]
      rw [heq, hdelta_blocks n (Nat.le_refl n) i, ite_eq_left i.isLt]
    rw [hD_exact i, hfull]
    have hpart :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n ∧ nbr j = i), (x j : ℤ) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val ∧ nbr j = i), (x j : ℤ)) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i))
          (Finset.univ.filter (fun j : Fin n => i.val < j.val ∧ nbr j = i)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have a := (Finset.mem_filter.mp h1).2.1
        have b := (Finset.mem_filter.mp h2).2.1
        omega
      rw [← Finset.sum_union hdisj]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨_, hnb⟩
        have hne : j ≠ i := fun he => by
          have hadj := hnbr j
          rw [hnb, he] at hadj
          exact G.loopless.irrefl _ hadj
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact Or.inl ⟨hlt, hnb⟩
        · exact Or.inr ⟨hgt, hnb⟩
      · rintro (⟨_, hnb⟩ | ⟨_, hnb⟩) <;> exact ⟨j.isLt, hnb⟩
    rw [hpart]; omega
  have hlen_ub : S1.length ≤ (growthH n + 1) * 4 ^ n * L := by
    change (repeatBlocks bs).length ≤ _
    rw [repeatBlocks_length]
    have hmap : (bs.map Prod.snd).sum = ∑ i : Fin n, x i := by
      rw [show bs.map Prod.snd = List.ofFn x by simp [bs, List.map_ofFn, Function.comp_def]]
      rw [Fin.sum_univ_def, List.ofFn_eq_map]
    rw [hmap]
    have h4sum := sum_pow_four_mul_three n
    calc
      ∑ i : Fin n, x i
          ≤ ∑ i : Fin n, ((growthH n + 1) * L * 4 ^ i.val) := by
            apply Finset.sum_le_sum; intro i _
            have hi := hx_hi i
            have hp : 1 ≤ 4 ^ i.val := Nat.one_le_pow _ _ (by omega)
            nlinarith
      _ = (growthH n + 1) * L * ∑ i : Fin n, 4 ^ i.val := (Finset.mul_sum _ _ _).symm
      _ = (growthH n + 1) * L * ∑ m ∈ Finset.range n, 4 ^ m := by
          congr 1; exact Fin.sum_univ_eq_sum_range (fun m => 4 ^ m) n
      _ ≤ (growthH n + 1) * L * 4 ^ n := Nat.mul_le_mul_left _ (by omega)
      _ = (growthH n + 1) * 4 ^ n * L := by ring
  exact ⟨hedges, hD_exact, hD_pos, hres, hlen_ub⟩

/-- Recovering `x` uniquely from `D_1` by strong induction on `i.val`. -/
theorem stage1_recover_x {n : ℕ} (nbr : Fin n → Fin n)
    {x x' : Fin n → ℕ} {D : Fin n → ℤ}
    (h1 : ∀ i : Fin n, D i = 2 * (x i : ℤ) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ))
    (h2 : ∀ i : Fin n, D i = 2 * (x' i : ℤ) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x' j : ℤ)) :
    x = x' := by
  funext i
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
      subst hk
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x j : ℤ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ nbr j = i), (x' j : ℤ) :=
        Finset.sum_congr rfl fun j hj => by rw [ih j.val (Finset.mem_filter.mp hj).2.1 j rfl]
      have e1 := h1 i; have e2 := h2 i
      rw [hsum] at e1
      omega

/-! ### Theorem 15 — Exact Polynomial Lower Bounds -/

/-- Exact-length lower bound: `a_ℓ = Ω_G(ℓ^{2n-1})` for every `ℓ ≥ C_G`. -/
theorem growthCount_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedge : ∃ a b, G.Adj a b) :
    let n := nonisoCard G
    let C := growthC n
    ∀ ℓ ≥ C, (C + 1) * (2 * C) ^ (2 * n - 1) * growthCount G ℓ ≥ ℓ ^ (2 * n - 1) := by
  classical
  intro n C ℓ hℓ
  obtain ⟨a₀, b₀, hab₀⟩ := hedge
  have hn : 2 ≤ n := nonisoCard_ge_two_of_has_edge G hab₀
  have hCpos : 1 ≤ C := growthC_pos hn
  have hHpos : 1 ≤ growthH n := growthH_pos hn
  set L : ℕ := ℓ / C
  have hL : 1 ≤ L := Nat.div_pos hℓ hCpos
  have hCL_le : C * L ≤ ℓ := Nat.mul_div_le ℓ C
  have hℓ_le_2CL : ℓ ≤ 2 * C * L := by
    have hmod := Nat.div_add_mod ℓ C
    have hlt := Nat.mod_lt ℓ hCpos
    calc ℓ = C * L + ℓ % C := hmod.symm
      _ ≤ C * L + C := by omega
      _ ≤ C * L + C * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right C hL) _
      _ = 2 * C * L := by ring
  let idx : Fin n ≃ { w : V // w ∈ nonisoSet G } :=
    (Fintype.equivFinOfCardEq (by simp [n, nonisoCard])).symm
  have hnbr_ex : ∀ i : Fin n, ∃ j : Fin n, G.Adj (idx i).1 (idx j).1 := by
    intro i
    obtain ⟨w, hw⟩ := (mem_nonisoSet_iff G (idx i).1).mp (idx i).2
    refine ⟨idx.symm ⟨w, (mem_nonisoSet_iff G w).mpr ⟨(idx i).1, hw.symm⟩⟩, by simpa using hw⟩
  choose nbr hnbr using hnbr_ex
  let compOf (w : V) : G.ConnectedComponent := G.connectedComponentMk w
  let activeComps : Finset G.ConnectedComponent := (nonisoSet G).image compOf
  have hmax_ex : ∀ c ∈ activeComps,
      ∃ m : Fin n, compOf (idx m).1 = c ∧
        ∀ j : Fin n, compOf (idx j).1 = c → j.val ≤ m.val := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    let S : Finset (Fin n) := Finset.univ.filter fun j => compOf (idx j).1 = compOf w
    have hSne : S.Nonempty := ⟨idx.symm ⟨w, hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S Fin.val hSne
    exact ⟨m, (Finset.mem_filter.mp hmS).2, fun j hj => hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  let hubOf (c : G.ConnectedComponent) : V :=
    if hc : c ∈ activeComps then (idx (nbr (Classical.choose (hmax_ex c hc)))).1 else a₀
  have hhub_comp : ∀ c ∈ activeComps, compOf (hubOf c) = c := by
    intro c hc
    have hhub_eq : hubOf c = (idx (nbr (Classical.choose (hmax_ex c hc)))).1 := dite_eq_left hc
    rw [hhub_eq]
    have hm := (Classical.choose_spec (hmax_ex c hc)).1
    exact (SimpleGraph.ConnectedComponent.eq.mpr (hnbr _).reachable.symm).trans hm
  have hhub_lt : ∀ (c : G.ConnectedComponent) (hc : c ∈ activeComps),
      let m := Classical.choose (hmax_ex c hc)
      (idx (nbr m)).1 = hubOf c ∧ (nbr m).val < m.val := by
    intro c hc
    dsimp only
    set m := Classical.choose (hmax_ex c hc) with hm_def
    refine ⟨by simp [hubOf, dite_eq_left hc, ← hm_def], ?_⟩
    have hm_spec := Classical.choose_spec (hmax_ex c hc)
    rw [← hm_def] at hm_spec
    have hcomp_nbr : compOf (idx (nbr m)).1 = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr (hnbr m).reachable.symm).trans hm_spec.1
    have hle := hm_spec.2 (nbr m) hcomp_nbr
    have hne : nbr m ≠ m := fun he => by
      have hadj := hnbr m
      rw [he] at hadj
      exact G.loopless.irrefl _ hadj
    exact lt_of_le_of_ne hle fun h => hne (Fin.ext h)
  -- Stage 2: hub distribution word `S2`
  have hpath_ex : ∀ w : V, w ∈ nonisoSet G → w ≠ hubOf (compOf w) →
      ∃ vs : List V, vs.IsChain G.Adj ∧ vs.Nodup ∧
        vs.head? = some (hubOf (compOf w)) ∧
        (∀ (hn : vs ≠ []), vs.getLast hn = w) ∧
        2 ≤ vs.length ∧ vs.length ≤ n := by
    intro w hw hne
    have hcw : compOf w ∈ activeComps := Finset.mem_image_of_mem _ hw
    exact exists_short_path_in_noniso G hne.symm
      (SimpleGraph.ConnectedComponent.eq.mp (hhub_comp (compOf w) hcw))
  let deliverOne (w : V) : List (V × V) :=
    if hw : w ∈ nonisoSet G then
      if hne : w ≠ hubOf (compOf w) then
        pathDeliver (2 * n * L) (Classical.choose (hpath_ex w hw hne))
      else []
    else []
  let S2 : List (V × V) := (nonisoSet G).toList.flatMap deliverOne
  have hS2_edges : AcceptedEdges G S2 := by
    intro e he
    obtain ⟨w, _, hw_mem⟩ := List.mem_flatMap.mp he
    unfold deliverOne at hw_mem
    split_ifs at hw_mem with hw hne
    · exact pathDeliver_acceptedEdges G _ _ (Classical.choose_spec (hpath_ex w hw hne)).1 e hw_mem
    · cases hw_mem
    · cases hw_mem
  have hS2_len : S2.length ≤ 2 * n ^ 2 * 2 ^ n * L := by
    have hsingle : ∀ w : V, (deliverOne w).length ≤ 2 * n * 2 ^ n * L := by
      intro w; unfold deliverOne
      split_ifs with hw hne
      · rw [pathDeliver_length]
        have hlen := (Classical.choose_spec (hpath_ex w hw hne)).2.2.2.2.2
        have hpow : 2 ^ ((Classical.choose (hpath_ex w hw hne)).length - 1) - 1 ≤ 2 ^ n :=
          le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (by omega))
        calc
          2 * n * L * (2 ^ ((Classical.choose (hpath_ex w hw hne)).length - 1) - 1)
              ≤ 2 * n * L * 2 ^ n := Nat.mul_le_mul_left _ hpow
          _ = 2 * n * 2 ^ n * L := by ring
      · simp
      · simp
    have hsum_le : ∀ (l : List V),
        (l.map fun w => (deliverOne w).length).sum ≤ l.length * (2 * n * 2 ^ n * L) := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          linarith [hsingle x]
    have hlen_eq : (nonisoSet G).toList.length = n := by
      simp [Finset.length_toList, n, nonisoCard]
    calc
      S2.length = ((nonisoSet G).toList.map fun w => (deliverOne w).length).sum := by
        simp [S2, List.length_flatMap]
      _ ≤ (nonisoSet G).toList.length * (2 * n * 2 ^ n * L) := hsum_le _
      _ = n * (2 * n * 2 ^ n * L) := by rw [hlen_eq]
      _ = 2 * n ^ 2 * 2 ^ n * L := by ring
  have hS2_exec : ∀ (C : Config V),
      (∀ c ∈ activeComps, growthH n * L ≤ C (hubOf c)) →
      ∃ D2, execMoves G C S2 = some D2 ∧ ∀ w ∈ nonisoSet G, 2 * n * L ≤ D2 w := by
    intro C hChub
    let stepCost := 2 * n * L * 2 ^ (n - 1)
    have hrun : ∀ (l : List V), l.Nodup → (∀ x ∈ l, x ∈ nonisoSet G) →
        ∀ (B : Config V) (seen : Finset V),
          (∀ c ∈ activeComps, (l.length + 1) * stepCost ≤ B (hubOf c)) →
          (∀ x ∈ seen, 2 * n * L ≤ B x) →
          (∀ x ∈ l, x ∉ seen) →
          ∃ E, execMoves G B (l.flatMap deliverOne) = some E ∧
            (∀ x ∈ seen, 2 * n * L ≤ E x) ∧
            (∀ x ∈ l, 2 * n * L ≤ E x) ∧
            (∀ c ∈ activeComps, 2 * n * L ≤ E (hubOf c)) := by
      intro l
      induction l with
      | nil =>
          intro _ _ B seen hBhub hBseen _
          refine ⟨B, rfl, hBseen, (fun _ h => by cases h), fun c hc => ?_⟩
          have hp : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
          have h1 := hBhub c hc
          simp only [List.length_nil, zero_add, one_mul, stepCost] at h1
          have : 2 * n * L ≤ 2 * n * L * 2 ^ (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
          exact le_trans this h1
      | cons w rest ih =>
          intro hnd hsub B seen hBhub hBseen hdisj
          have hw_mem : w ∈ nonisoSet G := hsub w (by simp)
          have hcw : compOf w ∈ activeComps := Finset.mem_image_of_mem _ hw_mem
          have hnd_p := List.nodup_cons.mp hnd
          have hrest_sub : ∀ x ∈ rest, x ∈ nonisoSet G := fun x hx => hsub x (by simp [hx])
          by_cases hne : w ≠ hubOf (compOf w)
          · have hspec := Classical.choose_spec (hpath_ex w hw_mem hne)
            generalize hvs : Classical.choose (hpath_ex w hw_mem hne) = vs at hspec
            cases vs with
            | nil => have := hspec.2.2.1; simp at this
            | cons u tail =>
                have hu_eq : u = hubOf (compOf w) := by simpa using hspec.2.2.1
                have htail_len : tail.length ≤ n - 1 := by
                  have := hspec.2.2.2.2.2; simp only [List.length_cons] at this; omega
                have hcost_le : 2 * n * L * 2 ^ tail.length ≤ stepCost :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) htail_len)
                have hBu_big : (rest.length + 2) * stepCost ≤ B u := by
                  rw [hu_eq]; simpa [List.length_cons, Nat.add_assoc] using hBhub (compOf w) hcw
                have hBu : 2 * n * L * 2 ^ tail.length ≤ B u :=
                  le_trans hcost_le (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hBu_big)
                obtain ⟨B1, hB1, hB1_inv⟩ := pathDeliver_exec G (2 * n * L) u tail w
                  hspec.1 hspec.2.1 (hspec.2.2.2.1 (by simp)) B hBu
                have hB1_hub : ∀ c ∈ activeComps, (rest.length + 1) * stepCost ≤ B1 (hubOf c) := by
                  intro c hc
                  have hi := hB1_inv (hubOf c)
                  have h1 : (rest.length + 2) * stepCost ≤ B (hubOf c) := by
                    simpa [List.length_cons, Nat.add_assoc] using hBhub c hc
                  have hstep_cast : (2 * n * L * 2 ^ tail.length : ℤ) ≤ (stepCost : ℤ) := by
                    exact_mod_cast hcost_le
                  have hadd_nn : 0 ≤ (if hubOf c = w then ((2 * n * L : ℕ) : ℤ) else 0) := by
                    split_ifs <;> omega
                  have hsub_le : (if hubOf c = u then ((2 * n * L * 2 ^ tail.length : ℕ) : ℤ) else 0) ≤ (stepCost : ℤ) := by
                    split_ifs
                    · exact hstep_cast
                    · exact Int.natCast_nonneg _
                  have hbig : ((rest.length + 1) * stepCost : ℤ) + (stepCost : ℤ) ≤ (B (hubOf c) : ℤ) := by
                    have : (rest.length + 1) * stepCost + stepCost = (rest.length + 2) * stepCost := by ring
                    exact_mod_cast (this ▸ h1)
                  have hi' : (B1 (hubOf c) : ℤ) = (B (hubOf c) : ℤ) +
                      (if hubOf c = w then ((2 * n * L : ℕ) : ℤ) else 0) -
                      (if hubOf c = u then ((2 * n * L * 2 ^ tail.length : ℕ) : ℤ) else 0) := by
                    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hi
                  have hfinal : ((rest.length + 1) * stepCost : ℤ) ≤ (B1 (hubOf c) : ℤ) := by linarith
                  exact_mod_cast hfinal
                have hB1_seen : ∀ x ∈ insert w seen, 2 * n * L ≤ B1 x := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hxs
                  · have hi := hB1_inv x
                    have hne_xu : x ≠ u := by rw [hu_eq]; exact hne
                    simp only [↓reduceIte, hne_xu, sub_zero] at hi
                    have hfinal : ((2 * n * L : ℕ) : ℤ) ≤ (B1 x : ℤ) := by linarith
                    exact_mod_cast hfinal
                  · have hi := hB1_inv x
                    have hxs_le := hBseen x hxs
                    have hadd_nn : 0 ≤ (if x = w then ((2 * n * L : ℕ) : ℤ) else 0) := by
                      split_ifs <;> omega
                    by_cases hxu : x = u
                    · rw [hxu] at hi ⊢
                      have hstep_le : 2 * n * L ≤ stepCost :=
                        Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
                      have hbig : 2 * stepCost ≤ B u :=
                        le_trans (Nat.mul_le_mul_right stepCost (by omega : 2 ≤ rest.length + 2)) hBu_big
                      simp only [↓reduceIte] at hi
                      have h1z : (2 * n * L * 2 ^ tail.length : ℤ) ≤ (stepCost : ℤ) := by exact_mod_cast hcost_le
                      have h2z : (2 * n * L : ℤ) ≤ (stepCost : ℤ) := by exact_mod_cast hstep_le
                      have h3z : 2 * (stepCost : ℤ) ≤ (B u : ℤ) := by exact_mod_cast hbig
                      have hiz : (B1 u : ℤ) = (B u : ℤ) + (if u = w then (2 * n * L : ℤ) else 0) -
                          (2 * n * L * 2 ^ tail.length : ℤ) := by
                        simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hi
                      have hnn : 0 ≤ (if u = w then (2 * n * L : ℤ) else 0) := by
                        split_ifs
                        · exact_mod_cast Nat.zero_le (2 * n * L)
                        · exact le_refl 0
                      have hfinal : ((2 * n * L : ℕ) : ℤ) ≤ (B1 u : ℤ) := by
                        push_cast at h1z h2z ⊢; linarith
                      exact_mod_cast hfinal
                    · simp only [hxu, ↓reduceIte, sub_zero] at hi
                      have hz : ((2 * n * L : ℕ) : ℤ) ≤ (B x : ℤ) := by exact_mod_cast hxs_le
                      have hfinal : ((2 * n * L : ℕ) : ℤ) ≤ (B1 x : ℤ) := by linarith
                      exact_mod_cast hfinal
                have hdisj' : ∀ x ∈ rest, x ∉ insert w seen := by
                  intro x hx hm
                  rcases Finset.mem_insert.mp hm with rfl | hxs
                  · exact hnd_p.1 hx
                  · exact hdisj x (List.mem_cons_of_mem w hx) hxs
                obtain ⟨E, hE, hEseen, hErest, hEhub⟩ :=
                  ih hnd_p.2 hrest_sub B1 (insert w seen) hB1_hub hB1_seen hdisj'
                refine ⟨E, ?_, fun x hx => hEseen x (Finset.mem_insert_of_mem hx), ?_, hEhub⟩
                · simp only [List.flatMap_cons, deliverOne, dif_pos hw_mem, dif_pos hne, hvs]
                  rw [execMoves_append, hB1]; exact hE
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hxr
                  · exact hEseen x (Finset.mem_insert_self x seen)
                  · exact hErest x hxr
          · push Not at hne
            have hB_hub' : ∀ c ∈ activeComps, (rest.length + 1) * stepCost ≤ B (hubOf c) := by
              intro c hc
              have h1 : (rest.length + 2) * stepCost ≤ B (hubOf c) := by
                simpa [List.length_cons, Nat.add_assoc] using hBhub c hc
              exact le_trans (Nat.mul_le_mul_right stepCost (by omega)) h1
            obtain ⟨E, hE, hEseen, hErest, hEhub⟩ :=
              ih hnd_p.2 hrest_sub B seen hB_hub' hBseen
                (fun x hx => hdisj x (List.mem_cons_of_mem w hx))
            refine ⟨E, ?_, hEseen, ?_, hEhub⟩
            · simp only [List.flatMap_cons, deliverOne, dif_pos hw_mem, dif_neg (not_not.mpr hne),
                List.nil_append]
              exact hE
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxr
              · rw [hne]; exact hEhub (compOf x) hcw
              · exact hErest x hxr
    have hbudget : ∀ c ∈ activeComps,
        ((nonisoSet G).toList.length + 1) * stepCost ≤ C (hubOf c) := by
      intro c hc
      have hlen_l : (nonisoSet G).toList.length = n := by
        simp [Finset.length_toList, n, nonisoCard]
      rw [hlen_l]
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
        have h1 : 2 ^ (n - 1 + 1) = 2 * 2 ^ (n - 1) := pow_succ' 2 (n - 1)
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub] at h1; linarith
      have hle : (n + 1) * stepCost ≤ growthH n * L := by
        unfold growthH stepCost
        calc
          (n + 1) * (2 * n * L * 2 ^ (n - 1))
              = (n + 1) * n * (2 * 2 ^ (n - 1)) * L := by ring
          _ = (n + 1) * n * 2 ^ n * L := by rw [hpow]
          _ ≤ 2 * n ^ 2 * 2 ^ n * L := by
              have hnn : (n + 1) * n ≤ 2 * n ^ 2 := by nlinarith
              exact Nat.mul_le_mul_right L (Nat.mul_le_mul_right (2 ^ n) hnn)
      exact le_trans hle (hChub c hc)
    obtain ⟨D2, hD2, _, hD2_all, _⟩ := hrun (nonisoSet G).toList (Finset.nodup_toList _)
      (fun _ hw => Finset.mem_toList.mp hw) C ∅ hbudget (fun _ h => by cases h)
      (fun _ _ h => by cases h)
    exact ⟨D2, hD2, fun w hw => hD2_all w (Finset.mem_toList.mpr hw)⟩
  -- Stage 3: rationally independent edge shifts
  have hroot_ex : ∀ c ∈ activeComps, ∃ u v : V, compOf u = c ∧ G.Adj u v := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v, huv⟩ := (mem_nonisoSet_iff G u).mp hu
    exact ⟨u, v, rfl, huv⟩
  let rootU (c : G.ConnectedComponent) : V :=
    if hc : c ∈ activeComps then Classical.choose (hroot_ex c hc) else a₀
  let rootV (c : G.ConnectedComponent) : V :=
    if hc : c ∈ activeComps then Classical.choose (Classical.choose_spec (hroot_ex c hc)) else b₀
  have hroot_spec : ∀ c ∈ activeComps, compOf (rootU c) = c ∧ G.Adj (rootU c) (rootV c) := by
    intro c hc; simp only [rootU, rootV, dif_pos hc]
    exact Classical.choose_spec (Classical.choose_spec (hroot_ex c hc))
  let score (w : V) : ℕ :=
    if hw : w ∈ nonisoSet G then
      let c := compOf w
      if w = rootU c ∨ w = rootV c then 0
      else sdist G (rootU c) w
        (SimpleGraph.ConnectedComponent.eq.mp (hroot_spec c (Finset.mem_image_of_mem _ hw)).1)
    else 0
  have hpar_ex : ∀ (w : V) (hw : w ∈ nonisoSet G),
      let c := compOf w
      w ≠ rootU c → w ≠ rootV c →
      ∃ z ∈ nonisoSet G, G.Adj z w ∧ compOf z = c ∧ score z < score w := by
    intro w hw c hneU hneV
    have hc : c ∈ activeComps := Finset.mem_image_of_mem _ hw
    have hreach : G.Reachable (rootU c) w :=
      SimpleGraph.ConnectedComponent.eq.mp (hroot_spec c hc).1
    obtain ⟨z, hzw, hrz, hlt⟩ := exists_parent_sdist_lt G hreach hneU.symm
    have hz_mem : z ∈ nonisoSet G := (mem_nonisoSet_iff G z).mpr ⟨w, hzw⟩
    have hz_comp : compOf z = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr hrz.symm).trans (hroot_spec c hc).1
    refine ⟨z, hz_mem, hzw, hz_comp, ?_⟩
    simp only [score, dif_pos hz_mem, dif_pos hw, hz_comp]
    rw [ite_eq_right (show ¬ (w = rootU c ∨ w = rootV c) by tauto)]
    split_ifs with hz_r
    · by_contra h0
      have hsz0 : sdist G (rootU c) w hreach = 0 := Nat.eq_zero_of_not_pos (by omega)
      exact hneU ((sdist_eq_zero_iff G hreach).mp hsz0).symm
    · exact hlt
  let edge3 (w : V) : V × V :=
    if hw : w ∈ nonisoSet G then
      let c := compOf w
      if hU : w = rootU c then (rootU c, rootV c)
      else if hV : w = rootV c then (rootV c, rootU c)
      else (Classical.choose (hpar_ex w hw hU hV), w)
    else (a₀, b₀)
  have hedge3_adj : ∀ w ∈ nonisoSet G, G.Adj (edge3 w).1 (edge3 w).2 := by
    intro w hw
    have hc : compOf w ∈ activeComps := Finset.mem_image_of_mem _ hw
    simp only [edge3, dif_pos hw]
    split_ifs with hU hV
    · exact (hroot_spec _ hc).2
    · exact (hroot_spec _ hc).2.symm
    · exact (Classical.choose_spec (hpar_ex w hw hU hV)).2.1
  have hedge3_comp1 : ∀ w (hw : w ∈ nonisoSet G), compOf (edge3 w).1 = compOf w := by
    intro w hw
    have hc : compOf w ∈ activeComps := Finset.mem_image_of_mem _ hw
    simp only [edge3, dif_pos hw]
    split_ifs with hU hV
    · exact (hroot_spec _ hc).1
    · exact (SimpleGraph.ConnectedComponent.eq.mpr (hroot_spec _ hc).2.symm.reachable).trans
        (hroot_spec _ hc).1
    · exact (Classical.choose_spec (hpar_ex w hw hU hV)).2.2.1
  have hedge3_comp2 : ∀ w (hw : w ∈ nonisoSet G), compOf (edge3 w).2 = compOf w := by
    intro w hw
    exact (SimpleGraph.ConnectedComponent.eq.mpr (hedge3_adj w hw).symm.reachable).trans
      (hedge3_comp1 w hw)
  -- Helper: injectivity of `y ↦ ∑ w, y w * moveDelta (edge3 w)`
  have hS3_inj : ∀ (y y' : { w : V // w ∈ nonisoSet G } → ℕ),
      (∀ v : V,
        ∑ w : { w : V // w ∈ nonisoSet G }, (y w : ℤ) * moveDelta (edge3 w.1) v =
        ∑ w : { w : V // w ∈ nonisoSet G }, (y' w : ℤ) * moveDelta (edge3 w.1) v) →
      y = y' := by
    intro y y' heq
    have hscore_le : ∀ w : { w : V // w ∈ nonisoSet G }, score w.1 ≤ n := by
      intro w
      simp only [score, dif_pos w.2]
      split_ifs
      · exact Nat.zero_le _
      · exact sdist_lt_nonisoCard G _
    -- Prove equality by strong induction on `d = n - score w`
    have hall : ∀ d : ℕ, ∀ w : { w : V // w ∈ nonisoSet G }, n - score w.1 = d → y w = y' w := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
          intro w hdw
          have hgt_eq : ∀ z : { w : V // w ∈ nonisoSet G }, score w.1 < score z.1 → y z = y' z := by
            intro z hz
            have hsz := hscore_le z; have hsw := hscore_le w
            exact ih (n - score z.1) (by omega) z rfl
          have hroot_pair : ∀ (c : G.ConnectedComponent) (hc : c ∈ activeComps),
              score w.1 = 0 →
              let wu : { x : V // x ∈ nonisoSet G } :=
                ⟨rootU c, (mem_nonisoSet_iff G _).mpr ⟨rootV c, (hroot_spec c hc).2⟩⟩
              let wv : { x : V // x ∈ nonisoSet G } :=
                ⟨rootV c, (mem_nonisoSet_iff G _).mpr ⟨rootU c, (hroot_spec c hc).2.symm⟩⟩
              y wu = y' wu ∧ y wv = y' wv := by
            intro c hc hsw0 wu wv
            have hc_u : compOf (rootU c) = c := (hroot_spec c hc).1
            have hc_v : compOf (rootV c) = c :=
              (SimpleGraph.ConnectedComponent.eq.mpr (hroot_spec c hc).2.symm.reachable).trans hc_u
            have hne_rr : rootU c ≠ rootV c := G.ne_of_adj (hroot_spec c hc).2
            have hne_uv : wu ≠ wv := fun h => hne_rr (congrArg Subtype.val h)
            have hdiff_v : ∀ (t : V), compOf t = c →
                (y wu : ℤ) * moveDelta (edge3 wu.1) t + (y wv : ℤ) * moveDelta (edge3 wv.1) t =
                (y' wu : ℤ) * moveDelta (edge3 wu.1) t + (y' wv : ℤ) * moveDelta (edge3 wv.1) t := by
              intro t hct
              have hfull := heq t
              have hsplit (f : { x : V // x ∈ nonisoSet G } → ℕ) :
                  ∑ z : { x : V // x ∈ nonisoSet G }, (f z : ℤ) * moveDelta (edge3 z.1) t =
                  (f wu : ℤ) * moveDelta (edge3 wu.1) t +
                  (f wv : ℤ) * moveDelta (edge3 wv.1) t +
                  ∑ z ∈ (Finset.univ.erase wu).erase wv, (f z : ℤ) * moveDelta (edge3 z.1) t := by
                have hmem : wv ∈ Finset.univ.erase wu :=
                  Finset.mem_erase.mpr ⟨hne_uv.symm, Finset.mem_univ _⟩
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ wu),
                    ← Finset.add_sum_erase (Finset.univ.erase wu) _ hmem]
                ring
              rw [hsplit y, hsplit y'] at hfull
              have hsum_eq :
                  ∑ z ∈ (Finset.univ.erase wu).erase wv, (y z : ℤ) * moveDelta (edge3 z.1) t =
                  ∑ z ∈ (Finset.univ.erase wu).erase wv, (y' z : ℤ) * moveDelta (edge3 z.1) t := by
                apply Finset.sum_congr rfl
                intro z hz
                have hzv := (Finset.mem_erase.mp hz).1
                have hzu := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
                by_cases hcz : compOf z.1 = c
                · have hne1 : z.1 ≠ rootU (compOf z.1) := by
                    rw [hcz]; exact fun h => hzu (Subtype.ext h)
                  have hne2 : z.1 ≠ rootV (compOf z.1) := by
                    rw [hcz]; exact fun h => hzv (Subtype.ext h)
                  have hsz_pos : 0 < score z.1 := by
                    simp only [score, dif_pos z.2]
                    rw [ite_eq_right (show ¬ (z.1 = rootU (compOf z.1) ∨ z.1 = rootV (compOf z.1)) by tauto)]
                    by_contra h0
                    have hr : G.Reachable (rootU (compOf z.1)) z.1 :=
                      SimpleGraph.ConnectedComponent.eq.mp
                        (hroot_spec _ (Finset.mem_image_of_mem _ z.2)).1
                    exact hne1 ((sdist_eq_zero_iff G hr).mp (by omega)).symm
                  rw [hgt_eq z (by omega)]
                · have hne1 : t ≠ (edge3 z.1).1 := fun h => hcz (by rw [← hedge3_comp1 z.1 z.2, ← h, hct])
                  have hne2 : t ≠ (edge3 z.1).2 := fun h => hcz (by rw [← hedge3_comp2 z.1 z.2, ← h, hct])
                  simp [moveDelta, hne1, hne2]
              omega
            have heU := hdiff_v (rootU c) hc_u
            have heV := hdiff_v (rootV c) hc_v
            have he3u : edge3 wu.1 = (rootU c, rootV c) := by
              simp [edge3, wu, dif_pos wu.2, hc_u]
            have he3v : edge3 wv.1 = (rootV c, rootU c) := by
              simp [edge3, wv, dif_pos wv.2, hc_v, hne_rr.symm]
            rw [he3u, he3v] at heU heV
            simp only [moveDelta, ↓reduceIte, hne_rr, hne_rr.symm] at heU heV
            omega
          have hc : compOf w.1 ∈ activeComps := Finset.mem_image_of_mem _ w.2
          by_cases hU : w.1 = rootU (compOf w.1)
          · have hsw0 : score w.1 = 0 := by
              change (if hw : w.1 ∈ nonisoSet G then _ else 0) = 0
              rw [dite_eq_left w.2, ite_eq_left (Or.inl hU)]
            have h := (hroot_pair (compOf w.1) hc hsw0).1
            have hw_eq : w = ⟨rootU (compOf w.1),
                (mem_nonisoSet_iff G _).mpr ⟨rootV (compOf w.1), (hroot_spec _ hc).2⟩⟩ :=
              Subtype.ext hU
            rwa [hw_eq]
          · by_cases hV : w.1 = rootV (compOf w.1)
            · have hsw0 : score w.1 = 0 := by
                change (if hw : w.1 ∈ nonisoSet G then _ else 0) = 0
                rw [dite_eq_left w.2, ite_eq_left (Or.inr hV)]
              have h := (hroot_pair (compOf w.1) hc hsw0).2
              have hw_eq : w = ⟨rootV (compOf w.1),
                  (mem_nonisoSet_iff G _).mpr ⟨rootU (compOf w.1), (hroot_spec _ hc).2.symm⟩⟩ :=
                Subtype.ext hV
              rwa [hw_eq]
            · have hfull := heq w.1
              have hrest_eq : ∀ z : { x : V // x ∈ nonisoSet G }, z ≠ w →
                  (y z : ℤ) * moveDelta (edge3 z.1) w.1 = (y' z : ℤ) * moveDelta (edge3 z.1) w.1 := by
                intro z hzw
                by_cases hmd : moveDelta (edge3 z.1) w.1 = 0
                · simp [hmd]
                · have hz_cases : w.1 = (edge3 z.1).1 ∨ w.1 = (edge3 z.1).2 := by
                    by_contra hno; push Not at hno; exact hmd (by simp [moveDelta, hno.1, hno.2])
                  have hlt_score : score w.1 < score z.1 := by
                    have hcz_eq : compOf z.1 = compOf w.1 := by
                      rcases hz_cases with hw1 | hw2
                      · rw [hw1, hedge3_comp1 z.1 z.2]
                      · rw [hw2, hedge3_comp2 z.1 z.2]
                    simp only [edge3, dif_pos z.2] at hz_cases
                    split_ifs at hz_cases with hzU hzV
                    · rcases hz_cases with hw1 | hw2
                      · exact False.elim (hU (hcz_eq ▸ hw1))
                      · exact False.elim (hV (hcz_eq ▸ hw2))
                    · rcases hz_cases with hw1 | hw2
                      · exact False.elim (hV (hcz_eq ▸ hw1))
                      · exact False.elim (hU (hcz_eq ▸ hw2))
                    · rcases hz_cases with hw1 | hw2
                      · rw [hw1]; exact (Classical.choose_spec (hpar_ex z.1 z.2 hzU hzV)).2.2.2
                      · exact False.elim (hzw (Subtype.ext hw2.symm))
                  rw [hgt_eq z hlt_score]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)] at hfull
              have hsum_eq :
                  ∑ z ∈ Finset.univ.erase w, (y z : ℤ) * moveDelta (edge3 z.1) w.1 =
                  ∑ z ∈ Finset.univ.erase w, (y' z : ℤ) * moveDelta (edge3 z.1) w.1 :=
                Finset.sum_congr rfl fun z hz => hrest_eq z (Finset.mem_erase.mp hz).1
              have he3w : edge3 w.1 = (Classical.choose (hpar_ex w.1 w.2 hU hV), w.1) := by
                simp [edge3, dif_pos w.2, hU, hV]
              have hne_pw : w.1 ≠ Classical.choose (hpar_ex w.1 w.2 hU hV) :=
                (G.ne_of_adj (Classical.choose_spec (hpar_ex w.1 w.2 hU hV)).2.1).symm
              rw [he3w] at hfull
              simp only [moveDelta, ↓reduceIte, hne_pw] at hfull
              have hsum_eq' :
                  ∑ z ∈ Finset.univ.erase w, (y z : ℤ) * moveDelta (edge3 z.1) w.1 =
                  ∑ z ∈ Finset.univ.erase w, (y' z : ℤ) * moveDelta (edge3 z.1) w.1 := hsum_eq
              have h1 : (y w : ℤ) + ∑ z ∈ Finset.univ.erase w, (y z : ℤ) * moveDelta (edge3 z.1) w.1 =
                  (y' w : ℤ) + ∑ z ∈ Finset.univ.erase w, (y' z : ℤ) * moveDelta (edge3 z.1) w.1 := by
                have hm1 : (y w : ℤ) * 1 = (y w : ℤ) := mul_one _
                have hm2 : (y' w : ℤ) * 1 = (y' w : ℤ) := mul_one _
                rwa [hm1, hm2] at hfull
              have h2 : (y w : ℤ) = (y' w : ℤ) := by linarith
              exact_mod_cast h2
    funext w; exact hall (n - score w.1) w rfl
  -- Assemble the `L^(2n)` words
  let Param := (Fin n → Fin L) × (Fin n → Fin L)
  let mkX (p : Param) (i : Fin n) : ℕ := growthH n * 4 ^ i.val * L + (p.1 i).val
  let mkY (p : Param) (i : Fin n) : ℕ := (p.2 i).val
  let mkS1 (p : Param) : List (V × V) :=
    repeatBlocks (List.ofFn fun i : Fin n => (((idx i).1, (idx (nbr i)).1), mkX p i))
  let mkS3 (p : Param) : List (V × V) :=
    repeatBlocks (List.ofFn fun i : Fin n => (edge3 (idx i).1, mkY p i))
  let mkW (p : Param) : List (V × V) := mkS1 p ++ S2 ++ mkS3 p
  have hmkS3_edges : ∀ p : Param, AcceptedEdges G (mkS3 p) := fun p =>
    repeatBlocks_acceptedEdges G _ fun b hb => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb; exact hedge3_adj (idx i).1 (idx i).2
  have hmkS3_len : ∀ p : Param, (mkS3 p).length ≤ n * L := fun p => by
    rw [repeatBlocks_length]
    have hmap : ((List.ofFn fun i : Fin n => (edge3 (idx i).1, mkY p i)).map Prod.snd).sum =
        ∑ i : Fin n, mkY p i := by
      rw [show (List.ofFn fun i : Fin n => (edge3 (idx i).1, mkY p i)).map Prod.snd =
        List.ofFn (mkY p) by simp [List.map_ofFn, Function.comp_def]]
      rw [Fin.sum_univ_def, List.ofFn_eq_map]
    rw [hmap]
    calc
      ∑ i : Fin n, mkY p i ≤ ∑ _i : Fin n, L :=
        Finset.sum_le_sum fun i _ => Nat.le_of_lt (p.2 i).isLt
      _ = n * L := by simp
  have hmkW_valid : ∀ p : Param, AcceptedEdges G (mkW p) := fun p =>
    acceptedEdges_append (acceptedEdges_append
      (stage1_interface G hn idx nbr hnbr hL (mkX p)
        (fun _ => Nat.le_add_right _ _)
        (fun i => Nat.add_lt_add_left (p.1 i).isLt _)).1
      hS2_edges) (hmkS3_edges p)
  have hmkW_len : ∀ p : Param, (mkW p).length ≤ C * L := fun p => by
    have hs1_len := (stage1_interface G hn idx nbr hnbr hL (mkX p)
      (fun _ => Nat.le_add_right _ _)
      (fun i => Nat.add_lt_add_left (p.1 i).isLt _)).2.2.2.2
    have hs3_len := hmkS3_len p
    have hCeq : C * L = (growthH n + 1) * 4 ^ n * L + 2 * n ^ 2 * 2 ^ n * L + n * L := by
      simp [C, growthC]; ring
    change (mkS1 p ++ S2 ++ mkS3 p).length ≤ C * L
    rw [List.length_append, List.length_append, hCeq]
    exact Nat.add_le_add (Nat.add_le_add hs1_len hS2_len) hs3_len
  have hmkW_dem_eq : ∀ p : Param, prefixRequirement (mkW p) = prefixRequirement (mkS1 p) := by
    intro p
    obtain ⟨hs1_edges, _, _, hs1_res, _⟩ := stage1_interface G hn idx nbr hnbr hL (mkX p)
      (fun _ => Nat.le_add_right _ _) (fun i => Nat.add_lt_add_left (p.1 i).isLt _)
    apply configLe_antisymm
    · rw [← execMoves_some_iff_prefixRequirement G (mkW p) _ (hmkW_valid p)]
      obtain ⟨D1, hD1⟩ := prefixRequirement_self_executes G (mkS1 p) hs1_edges
      have hD1_hub : ∀ c ∈ activeComps, growthH n * L ≤ D1 (hubOf c) := by
        intro c hc
        let m := Classical.choose (hmax_ex c hc)
        obtain ⟨heq_hub, hlt_m⟩ := hhub_lt c hc
        rw [← heq_hub]
        have hinv := execMoves_inventory G _ D1 (mkS1 p) hD1 (idx (nbr m)).1
        have hres := hs1_res (nbr m)
        have hmem_m : m ∈ Finset.univ.filter (fun j : Fin n => (nbr m).val < j.val ∧ nbr j = nbr m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_m, rfl⟩
        have hxm_le : mkX p m ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => (nbr m).val < j.val ∧ nbr j = nbr m), mkX p j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem_m
        have hxm_lo : growthH n * L ≤ mkX p m := by
          have hp : 1 ≤ 4 ^ m.val := Nat.one_le_pow _ _ (by omega)
          have h1 : growthH n * L ≤ (growthH n * 4 ^ m.val) * L :=
            Nat.mul_le_mul_right L (Nat.le_mul_of_pos_right (growthH n) (by omega))
          exact le_trans h1 (Nat.le_add_right _ _)
        have hsum_cast :
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => (nbr m).val < j.val ∧ nbr j = nbr m), (mkX p j : ℤ)) =
            ↑(∑ j ∈ Finset.univ.filter (fun j : Fin n => (nbr m).val < j.val ∧ nbr j = nbr m), mkX p j) := by
          push_cast; rfl
        have hinv' : (D1 (idx (nbr m)).1 : ℤ) =
            (prefixNeed (mkS1 p) (idx (nbr m)).1 : ℤ) + scheduleDelta (mkS1 p) (idx (nbr m)).1 := hinv
        have hres' : (prefixNeed (mkS1 p) (idx (nbr m)).1 : ℤ) + scheduleDelta (mkS1 p) (idx (nbr m)).1 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => (nbr m).val < j.val ∧ nbr j = nbr m), (mkX p j : ℤ) := hres
        have hle_z : (growthH n * L : ℤ) ≤
            ↑(∑ j ∈ Finset.univ.filter (fun j : Fin n => (nbr m).val < j.val ∧ nbr j = nbr m), mkX p j) := by
          exact_mod_cast le_trans hxm_lo hxm_le
        have hfin : (growthH n * L : ℤ) ≤ (D1 (idx (nbr m)).1 : ℤ) := by linarith
        exact_mod_cast hfin
      obtain ⟨D2, hD2, hD2_noniso⟩ := hS2_exec D1 hD1_hub
      have hD2_s3 : ConfigLe (prefixRequirement (mkS3 p)) D2 := by
        intro w
        by_cases hw : w ∈ nonisoSet G
        · have hspend := prefixNeed_le_two_length (mkS3 p) w
          have hs3_len := hmkS3_len p
          have h2len : 2 * (mkS3 p).length ≤ 2 * n * L := by
            calc 2 * (mkS3 p).length ≤ 2 * (n * L) := Nat.mul_le_mul_left 2 hs3_len
              _ = 2 * n * L := by ring
          exact le_trans (le_trans hspend h2len) (hD2_noniso w hw)
        · have hz : prefixNeed (mkS3 p) w = 0 := by
            apply prefixNeed_eq_zero_of_unused; intro e he
            have hadj := hmkS3_edges p e he
            exact ⟨fun h => hw ((mem_nonisoSet_iff G w).mpr ⟨e.2, h ▸ hadj⟩),
                   fun h => hw ((mem_nonisoSet_iff G w).mpr ⟨e.1, h ▸ hadj.symm⟩)⟩
          change prefixNeed (mkS3 p) w ≤ D2 w
          rw [hz]; exact Nat.zero_le _
      obtain ⟨D3, hD3⟩ := (execMoves_some_iff_prefixRequirement G (mkS3 p) D2 (hmkS3_edges p)).mpr hD2_s3
      refine ⟨D3, ?_⟩
      change execMoves G _ (mkS1 p ++ S2 ++ mkS3 p) = some D3
      rw [execMoves_append, execMoves_append, hD1]; dsimp only
      rw [hD2]; exact hD3
    · intro w
      have hcomp := scheduleInterface_append G (mkS1 p) (S2 ++ mkS3 p) hs1_edges
        (acceptedEdges_append hS2_edges (hmkS3_edges p))
      have hD := congrFun (congrArg ScheduleInterface.demand hcomp) w
      change prefixNeed (mkS1 p ++ (S2 ++ mkS3 p)) w = _ at hD
      change prefixNeed (mkS1 p) w ≤ prefixNeed (mkS1 p ++ S2 ++ mkS3 p) w
      rw [List.append_assoc, hD]
      exact Nat.le_max_left _ _
  have hmkW_pos : ∀ p : Param, 1 ≤ prefixNeed (mkW p) a₀ ∧ 1 ≤ prefixNeed (mkW p) b₀ := by
    intro p
    have hd := hmkW_dem_eq p
    have hpos := (stage1_interface G hn idx nbr hnbr hL (mkX p)
      (fun _ => Nat.le_add_right _ _) (fun i => Nat.add_lt_add_left (p.1 i).isLt _)).2.2.1
    have ha_mem : a₀ ∈ nonisoSet G := (mem_nonisoSet_iff G a₀).mpr ⟨b₀, hab₀⟩
    have hb_mem : b₀ ∈ nonisoSet G := (mem_nonisoSet_iff G b₀).mpr ⟨a₀, hab₀.symm⟩
    have ha_eq : prefixNeed (mkW p) a₀ = prefixNeed (mkS1 p) a₀ := congrFun hd a₀
    have hb_eq : prefixNeed (mkW p) b₀ = prefixNeed (mkS1 p) b₀ := congrFun hd b₀
    rw [ha_eq, hb_eq]
    exact ⟨by simpa using hpos (idx.symm ⟨a₀, ha_mem⟩), by simpa using hpos (idx.symm ⟨b₀, hb_mem⟩)⟩
  have hmkW_inj : Function.Injective (fun p : Param => scheduleInterface (mkW p)) := by
    intro p q heq
    have hD_eq : prefixRequirement (mkS1 p) = prefixRequirement (mkS1 q) := by
      rw [← hmkW_dem_eq p, ← hmkW_dem_eq q]; exact congrArg ScheduleInterface.demand heq
    have hp1 := (stage1_interface G hn idx nbr hnbr hL (mkX p)
      (fun _ => Nat.le_add_right _ _) (fun i => Nat.add_lt_add_left (p.1 i).isLt _)).2.1
    have hq1 := (stage1_interface G hn idx nbr hnbr hL (mkX q)
      (fun _ => Nat.le_add_right _ _) (fun i => Nat.add_lt_add_left (q.1 i).isLt _)).2.1
    have hx_eq : mkX p = mkX q := stage1_recover_x nbr
      (D := fun i => (prefixNeed (mkS1 p) (idx i).1 : ℤ)) hp1
      (fun i => by
        rw [show prefixNeed (mkS1 p) (idx i).1 = prefixNeed (mkS1 q) (idx i).1 from
          congrFun hD_eq (idx i).1]
        exact hq1 i)
    have hp1_eq : p.1 = q.1 := funext fun i => Fin.ext (by
      have := congrFun hx_eq i; dsimp [mkX] at this; omega)
    have hs1_eq : mkS1 p = mkS1 q := by dsimp [mkS1]; rw [hx_eq]
    have hΔ_s3 : ∀ v : V, scheduleDelta (mkS3 p) v = scheduleDelta (mkS3 q) v := by
      intro v
      have hΔ := congrFun (congrArg ScheduleInterface.net heq) v
      change scheduleDelta (mkS1 p ++ S2 ++ mkS3 p) v =
        scheduleDelta (mkS1 q ++ S2 ++ mkS3 q) v at hΔ
      rw [scheduleDelta_append, scheduleDelta_append, scheduleDelta_append, scheduleDelta_append,
        hs1_eq] at hΔ
      omega
    have hy_sum : ∀ v : V,
        ∑ w : { w : V // w ∈ nonisoSet G }, (mkY p (idx.symm w) : ℤ) * moveDelta (edge3 w.1) v =
        ∑ w : { w : V // w ∈ nonisoSet G }, (mkY q (idx.symm w) : ℤ) * moveDelta (edge3 w.1) v := by
      intro v
      have hd := hΔ_s3 v
      dsimp [mkS3] at hd
      rw [repeatBlocks_delta, repeatBlocks_delta] at hd
      have hconv (r : Param) :
          ((List.ofFn fun i : Fin n => (edge3 (idx i).1, mkY r i)).map
            fun b => (b.2 : ℤ) * moveDelta b.1 v).sum =
          ∑ w : { w : V // w ∈ nonisoSet G }, (mkY r (idx.symm w) : ℤ) * moveDelta (edge3 w.1) v := by
        have h1 : ((List.ofFn fun i : Fin n => (edge3 (idx i).1, mkY r i)).map
            fun b => (b.2 : ℤ) * moveDelta b.1 v).sum =
            ∑ i : Fin n, (mkY r i : ℤ) * moveDelta (edge3 (idx i).1) v := by
          rw [List.map_ofFn, Fin.sum_univ_def, List.ofFn_eq_map]
          rfl
        rw [h1]
        exact Fintype.sum_equiv idx _ _ fun i => by simp
      rw [hconv p, hconv q] at hd
      exact hd
    have hy_eq := hS3_inj (fun w => mkY p (idx.symm w)) (fun w => mkY q (idx.symm w)) hy_sum
    have hp2_eq : p.2 = q.2 := funext fun i => Fin.ext (by
      have := congrFun hy_eq (idx i); simpa [mkY] using this)
    exact Prod.ext hp1_eq hp2_eq
  -- Stage 4: Pigeonhole + injective alternating-edge padding
  have hpig : ∃ ℓ₀ : Fin (C * L + 1),
      L ^ (2 * n) ≤ (C * L + 1) * (Finset.univ.filter fun p : Param => (mkW p).length = ℓ₀.val).card := by
    have hsum :
        ∑ ℓ₀ : Fin (C * L + 1), (Finset.univ.filter fun p : Param => (mkW p).length = ℓ₀.val).card =
          Fintype.card Param := by
      rw [← Finset.card_biUnion]
      · have heq : (Finset.univ.biUnion fun ℓ₀ : Fin (C * L + 1) =>
            Finset.univ.filter fun p : Param => (mkW p).length = ℓ₀.val) = Finset.univ := by
          ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
          exact ⟨⟨(mkW p).length, by have := hmkW_len p; omega⟩, rfl⟩
        rw [heq, Finset.card_univ]
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hij (Fin.ext (by
          rw [← (Finset.mem_filter.mp h1).2, ← (Finset.mem_filter.mp h2).2]))
    have hcard_param : Fintype.card Param = L ^ (2 * n) := by
      simp [Param, Fintype.card_prod, Fintype.card_fin]
      ring
    by_contra hall
    push Not at hall
    have hlt_sum :
        ∑ ℓ₀ : Fin (C * L + 1), (C * L + 1) * (Finset.univ.filter fun p : Param => (mkW p).length = ℓ₀.val).card <
        ∑ _ℓ₀ : Fin (C * L + 1), L ^ (2 * n) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun ℓ₀ _ => hall ℓ₀)
    rw [← Finset.mul_sum, hsum, hcard_param] at hlt_sum
    simp at hlt_sum
  obtain ⟨ℓ₀, hℓ₀⟩ := hpig
  set kpad := ℓ - ℓ₀.val
  have hk_add : kpad + ℓ₀.val = ℓ := by have := ℓ₀.isLt; omega
  let fib := Finset.univ.filter fun p : Param => (mkW p).length = ℓ₀.val
  let padIf (p : Param) : ScheduleInterface V := scheduleInterface (altPad a₀ b₀ kpad ++ mkW p)
  have hfib_sub : fib.image padIf ⊆ interfacesOfLength G ℓ := by
    intro I hI
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    have hlen_p := (Finset.mem_filter.mp hp).2
    refine (mem_interfacesOfLength_iff G ℓ _).mpr ⟨altPad a₀ b₀ kpad ++ mkW p, ?_, ?_, rfl⟩
    · simp [List.length_append, hlen_p, hk_add]
    · exact acceptedEdges_append (altPad_acceptedEdges G hab₀ kpad) (hmkW_valid p)
  have hfib_inj : Set.InjOn padIf fib := fun p₁ _ p₂ _ heq =>
    hmkW_inj (altPad_padding_injective G hab₀ kpad (hmkW_valid p₁) (hmkW_valid p₂)
      (hmkW_pos p₁).1 (hmkW_pos p₁).2 (hmkW_pos p₂).1 (hmkW_pos p₂).2 heq)
  have hfib_le_a : fib.card ≤ growthCount G ℓ := by
    calc
      fib.card = (fib.image padIf).card := (Finset.card_image_of_injOn hfib_inj).symm
      _ ≤ (interfacesOfLength G ℓ).card := Finset.card_le_card hfib_sub
  have hL_lb : L ^ (2 * n - 1) ≤ (C + 1) * growthCount G ℓ := by
    have h1 : L ^ (2 * n) ≤ (C * L + 1) * growthCount G ℓ :=
      le_trans hℓ₀ (Nat.mul_le_mul_left _ hfib_le_a)
    have h2 : C * L + 1 ≤ (C + 1) * L := by nlinarith
    have h3 : L * L ^ (2 * n - 1) = L ^ (2 * n) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : L * L ^ (2 * n - 1) ≤ L * ((C + 1) * growthCount G ℓ) := by
      calc
        L * L ^ (2 * n - 1) = L ^ (2 * n) := h3
        _ ≤ (C * L + 1) * growthCount G ℓ := h1
        _ ≤ ((C + 1) * L) * growthCount G ℓ := Nat.mul_le_mul_right _ h2
        _ = L * ((C + 1) * growthCount G ℓ) := by ring
    exact Nat.le_of_mul_le_mul_left h4 hL
  calc
    ℓ ^ (2 * n - 1) ≤ (2 * C * L) ^ (2 * n - 1) := Nat.pow_le_pow_left hℓ_le_2CL _
    _ = (2 * C) ^ (2 * n - 1) * L ^ (2 * n - 1) := Nat.mul_pow _ _ _
    _ ≤ (2 * C) ^ (2 * n - 1) * ((C + 1) * growthCount G ℓ) := Nat.mul_le_mul_left _ hL_lb
    _ = (C + 1) * (2 * C) ^ (2 * n - 1) * growthCount G ℓ := by ring

/-- Exact algebra-dimension lower bound: `dim_K 𝒜_M = Ω_G(M^{2n})` uniformly over every field `K`. -/
theorem finrank_schedAlgebra_lower_bound (K : Type v) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hedge : ∃ a b, G.Adj a b) :
    let n := nonisoCard G
    let C := growthC n
    ∀ M ≥ 4 * C,
      (C + 1) * (16 * C) ^ (2 * n) * Module.finrank K (schedAlgebra K G M) ≥ M ^ (2 * n) := by
  classical
  intro n C M hM
  obtain ⟨a₀, b₀, hab₀⟩ := hedge
  have hn : 2 ≤ n := nonisoCard_ge_two_of_has_edge G hab₀
  have hCpos : 1 ≤ C := growthC_pos hn
  let visIfs : Finset (ScheduleInterface V) :=
    (Finset.range (M / 2 + 1)).biUnion (fun ℓ => interfacesOfLength G ℓ)
  have hvis_valid : ∀ I ∈ visIfs, ValidInterface I := fun I hI => by
    obtain ⟨ℓ, _, hℓI⟩ := Finset.mem_biUnion.mp hI
    exact interfacesOfLength_valid G hℓI
  have hvis_mass : ∀ I ∈ visIfs, mass I.demand ≤ M := fun I hI => by
    obtain ⟨ℓ, hℓ, hℓI⟩ := Finset.mem_biUnion.mp hI
    obtain ⟨P, hlen, edges, rfl⟩ := (mem_interfacesOfLength_iff G ℓ I).mp hℓI
    have hm := mass_prefixRequirement_le_two_length P edges
    simp only [Finset.mem_range] at hℓ
    change mass (prefixRequirement P) ≤ M
    omega
  have hvis_mem : ∀ I ∈ visIfs, interfaceOp K M I ∈ schedAlgebra K G M := fun I hI => by
    obtain ⟨ℓ, _, hℓI⟩ := Finset.mem_biUnion.mp hI
    obtain ⟨P, _, edges, rfl⟩ := (mem_interfacesOfLength_iff G ℓ I).mp hℓI
    rw [← compJumpOp_eq_interfaceOp K G M P edges]
    exact compJumpOp_mem_schedAlgebra K G M P edges
  -- Work directly on the submodule `W := (schedAlgebra K G M).toSubmodule`
  let W : Submodule K (OccSpace K V M →ₗ[K] OccSpace K V M) := (schedAlgebra K G M).toSubmodule
  let f : { I : ScheduleInterface V // I ∈ visIfs } → W :=
    fun I => ⟨interfaceOp K M I.1, hvis_mem I.1 I.2⟩
  have hlin : LinearIndependent K f := by
    apply (Fintype.linearIndependent_iff (R := K) (v := f)).mpr
    intro g hg
    have hsum : (∑ I ∈ visIfs, (if h : I ∈ visIfs then g ⟨I, h⟩ else 0) • interfaceOp K M I) = 0 := by
      have hsub : (∑ I : { I // I ∈ visIfs }, g I • interfaceOp K M I.1) = 0 := by
        have := congrArg Subtype.val hg
        simpa [f] using this
      rw [← hsub]
      calc
        ∑ I ∈ visIfs, (if h : I ∈ visIfs then g ⟨I, h⟩ else 0) • interfaceOp K M I
            = ∑ I ∈ visIfs.attach, (if h : I.1 ∈ visIfs then g ⟨I.1, h⟩ else 0) • interfaceOp K M I.1 :=
              (Finset.sum_attach visIfs _).symm
        _ = ∑ I : { I // I ∈ visIfs }, g I • interfaceOp K M I.1 := by
              apply Finset.sum_congr rfl
              intro I _; simp [I.2]
    intro I
    have := interfaceOp_linearIndependent K visIfs hvis_valid hvis_mass
      (fun J => if h : J ∈ visIfs then g ⟨J, h⟩ else 0) hsum I.1 I.2
    simpa [I.2] using this
  have hdim_ge_card : visIfs.card ≤ Module.finrank K W := by
    have h := LinearIndependent.fintype_card_le_finrank hlin
    simpa [Fintype.card_coe] using h
  have hcard_eq : visIfs.card = ∑ ℓ ∈ Finset.range (M / 2 + 1), growthCount G ℓ :=
    Finset.card_biUnion fun _ _ _ _ hij => interfacesOfLength_disjoint G hij
  let lo := M / 4
  let hi := M / 2 + 1
  have hlo_ge_C : C ≤ lo := by omega
  have hsub : Finset.Ico lo hi ⊆ Finset.range (M / 2 + 1) := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
  have hcount_iv : (hi - lo) * lo ^ (2 * n - 1) ≤
      (C + 1) * (2 * C) ^ (2 * n - 1) * ∑ ℓ ∈ Finset.Ico lo hi, growthCount G ℓ := by
    rw [Finset.mul_sum]
    calc
      (hi - lo) * lo ^ (2 * n - 1)
          = ∑ _ℓ ∈ Finset.Ico lo hi, lo ^ (2 * n - 1) := by simp [Nat.card_Ico]
      _ ≤ ∑ ℓ ∈ Finset.Ico lo hi, (C + 1) * (2 * C) ^ (2 * n - 1) * growthCount G ℓ := by
          apply Finset.sum_le_sum; intro ℓ hℓ
          have hℓ_lo : lo ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
          exact le_trans (Nat.pow_le_pow_left hℓ_lo _)
            (growthCount_lower_bound G ⟨a₀, b₀, hab₀⟩ ℓ (le_trans hlo_ge_C hℓ_lo))
  have hM_le_8lo : M ≤ 8 * lo := by omega
  have hlo_le_hlen : lo ≤ hi - lo := by omega
  have hdim_sum : ∑ ℓ ∈ Finset.Ico lo hi, growthCount G ℓ ≤ Module.finrank K W :=
    le_trans (Finset.sum_le_sum_of_subset hsub) (hcard_eq ▸ hdim_ge_card)
  have hconst_le : 8 ^ (2 * n) * (2 * C) ^ (2 * n - 1) ≤ (16 * C) ^ (2 * n) := by
    calc
      8 ^ (2 * n) * (2 * C) ^ (2 * n - 1)
          ≤ 8 ^ (2 * n) * (2 * C) ^ (2 * n) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (8 * (2 * C)) ^ (2 * n) := (Nat.mul_pow _ _ _).symm
      _ = (16 * C) ^ (2 * n) := by congr 1; ring
  change M ^ (2 * n) ≤ (C + 1) * (16 * C) ^ (2 * n) * Module.finrank K W
  calc
    M ^ (2 * n) ≤ (8 * lo) ^ (2 * n) := Nat.pow_le_pow_left hM_le_8lo _
    _ = 8 ^ (2 * n) * (lo * lo ^ (2 * n - 1)) := by
        rw [Nat.mul_pow, ← pow_succ']; congr 2; omega
    _ ≤ 8 ^ (2 * n) * ((hi - lo) * lo ^ (2 * n - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlo_le_hlen)
    _ ≤ 8 ^ (2 * n) * ((C + 1) * (2 * C) ^ (2 * n - 1) * Module.finrank K W) :=
        Nat.mul_le_mul_left _ (le_trans hcount_iv (Nat.mul_le_mul_left _ hdim_sum))
    _ = (C + 1) * (8 ^ (2 * n) * (2 * C) ^ (2 * n - 1)) * Module.finrank K W := by ring
    _ ≤ (C + 1) * (16 * C) ^ (2 * n) * Module.finrank K W :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hconst_le)

end PaperY3
