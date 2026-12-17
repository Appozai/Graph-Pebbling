/-
Self-contained Lean 4.34.1 formalization of the Cartesian square
counterexample obstruction, Half-Coverage Lemma, Path-Pushing Identity,
and exact 48×48 hyperbolic incidence grid & parameter certificates.

Dependencies: Core Lean 4 (`Init`) ONLY.
Zero imports from Mathlib or external libraries.
Zero `native_decide`, zero compiler trust axioms, zero warnings.
-/

namespace IncidenceSquare

-- ============================================================================
-- Section 0: Small list helper lemmas (pure Init)
-- ============================================================================

section ListHelpers

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hlen_erase : (l₂.erase a).length + 1 = l₂.length := by
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
      rw [List.length_erase_of_mem ha_mem]
      omega
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd_cons.1 (h ▸ hx)
      have hx2 : x ∈ l₂ := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hne).mpr hx2
    have hle := ih hnd_cons.2 hsub'
    simp only [List.length_cons]
    omega

theorem nodup_append_of_disjoint {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  exact ⟨h1, h2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩

theorem nodup_singleton' {α : Type} (x : α) : ([x] : List α).Nodup := by
  simp [List.Nodup]

theorem nodup_of_map {α β : Type} (f : α → β) {l : List α} (hnd : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.nodup_cons]
    exact ⟨fun ha => h.1 (List.mem_map_of_mem ha), ih h.2⟩

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    exact h.1 (hinj b a hfab ▸ hb)

theorem nodup_flatMap_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.flatMap_cons]
    apply nodup_append_of_disjoint
    · exact hf a (List.mem_cons_self ..)
    · exact ih h.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc)
    · intro x hxa hxt
      rcases List.mem_flatMap.mp hxt with ⟨b, hbt, hxb⟩
      have hne : a ≠ b := fun he => h.1 (he ▸ hbt)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbt) hne x hxa hxb

theorem length_flatMap_eq_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem filter_flatMap_eq {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_append, ih]

end ListHelpers

-- ============================================================================
-- Section 1: Exact Hyperbolic Incidence Grid (General n & n = 48 Certificates)
-- ============================================================================

section GridCert

/-- Row `i` of the hyperbolic grid `{(i, j) : 1 ≤ i, j ≤ n, i * j ≤ n}`,
    constructed directly as `[(i, 1), ..., (i, n / i)]`. -/
def rowCells (n i : Nat) : List (Nat × Nat) :=
  (List.range' 1 (n / i)).map (fun j => (i, j))

def gridCells (n : Nat) : List (Nat × Nat) :=
  (List.range' 1 n).flatMap (rowCells n)

/-- Convenience equivalence for 1-based ranges `List.range' 1 n`. -/
theorem mem_range'_1_iff (n x : Nat) : x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem mem_rowCells_iff {n i : Nat} (hi : 1 ≤ i) (p : Nat × Nat) :
    p ∈ rowCells n i ↔ p.1 = i ∧ 1 ≤ p.2 ∧ i * p.2 ≤ n := by
  rcases p with ⟨a, b⟩
  simp only [rowCells, List.mem_map, mem_range'_1_iff]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hpair⟩
    have ha : i = a := congrArg Prod.fst hpair
    have hb : j = b := congrArg Prod.snd hpair
    subst ha; subst hb
    refine ⟨rfl, hj1, ?_⟩
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mp hj2
    rw [Nat.mul_comm]
    exact hmul
  · rintro ⟨rfl, hb1, hmul⟩
    refine ⟨b, ⟨hb1, ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by rw [Nat.mul_comm]; exact hmul)

theorem mem_gridCells_iff (n : Nat) (p : Nat × Nat) :
    p ∈ gridCells n ↔ 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n ∧ p.1 * p.2 ≤ n := by
  rcases p with ⟨a, b⟩
  simp only [gridCells, List.mem_flatMap, mem_range'_1_iff]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, hmem⟩
    have hrc := (mem_rowCells_iff hi1 (a, b)).mp hmem
    rcases hrc with ⟨rfl, hb1, hmul⟩
    have hb2 : b ≤ n := by
      calc b = 1 * b := (Nat.one_mul b).symm
        _ ≤ a * b := Nat.mul_le_mul_right b hi1
        _ ≤ n := hmul
    exact ⟨hi1, hi2, hb1, hb2, hmul⟩
  · rintro ⟨ha1, ha2, hb1, _, hmul⟩
    refine ⟨a, ⟨ha1, ha2⟩, ?_⟩
    exact (mem_rowCells_iff ha1 (a, b)).mpr ⟨rfl, hb1, hmul⟩

theorem gridCells_nodup (n : Nat) : (gridCells n).Nodup := by
  unfold gridCells
  apply nodup_flatMap_disjoint
  · exact List.nodup_range'
  · intro i _
    exact nodup_map_inj (fun x y h => congrArg Prod.snd h) List.nodup_range'
  · intro i hi j hj hne p hpi hpj
    have hi1 : 1 ≤ i := ((mem_range'_1_iff n i).mp hi).1
    have hj1 : 1 ≤ j := ((mem_range'_1_iff n j).mp hj).1
    have h1 := ((mem_rowCells_iff hi1 p).mp hpi).1
    have h2 := ((mem_rowCells_iff hj1 p).mp hpj).1
    exact hne (h1.symm.trans h2)

theorem gridCells_length (n : Nat) :
    (gridCells n).length = ((List.range' 1 n).map (fun i => n / i)).sum := by
  unfold gridCells
  rw [length_flatMap_eq_sum]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [rowCells]

theorem gridCells_row_degree (n i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    ((gridCells n).filter (fun p => p.1 == i)).length = n / i := by
  unfold gridCells
  rw [filter_flatMap_eq, length_flatMap_eq_sum]
  have hrow : ∀ r ∈ List.range' 1 n,
      ((rowCells n r).filter (fun p => p.1 == i)).length = if r = i then n / i else 0 := by
    intro r _
    by_cases hri : r = i
    · subst hri
      have hall : (rowCells n r).filter (fun p => p.1 == r) = rowCells n r := by
        rw [List.filter_eq_self]
        intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        simp
      rw [hall]; simp [rowCells]
    · have hnil : (rowCells n r).filter (fun p => p.1 == i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        simp [hri]
      rw [hnil]; simp [hri]
  have hsum : ∀ (l : List Nat), l.Nodup → i ∈ l →
      (l.map (fun r => if r = i then n / i else 0)).sum = n / i := by
    intro l hnd him
    induction l with
    | nil => cases him
    | cons r rs ih =>
      have hnd' := List.nodup_cons.mp hnd
      by_cases hri : r = i
      · subst hri
        have hzero : (rs.map (fun x => if x = r then n / r else 0)).sum = 0 := by
          have hne_all : ∀ x ∈ rs, (if x = r then n / r else 0) = 0 := fun x hx => by
            have hne : x ≠ r := fun he => hnd'.1 (he ▸ hx)
            simp [hne]
          clear ih him hnd hnd'
          induction rs with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons,
              hne_all y (List.mem_cons_self ..), Nat.zero_add]
            exact ihy (fun x hx => hne_all x (List.mem_cons_of_mem y hx))
        simp [hzero]
      · have hirs : i ∈ rs := by
          rcases List.mem_cons.mp him with rfl | h
          · exact False.elim (hri rfl)
          · exact h
        simp [hri, ih hnd'.2 hirs]
  rw [List.map_congr_left hrow]
  exact hsum _ List.nodup_range' ((mem_range'_1_iff n i).mpr ⟨hi1, hi2⟩)

theorem gridCells_col_degree (n j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    ((gridCells n).filter (fun p => p.2 == j)).length = n / j := by
  have hswap_sub : ∀ p ∈ (gridCells n).filter (fun p => p.2 == j),
      Prod.swap p ∈ (gridCells n).filter (fun p => p.1 == j) := by
    intro p hp
    rw [List.mem_filter] at hp ⊢
    rcases hp with ⟨hmem, heq⟩
    have hp2 : p.2 = j := eq_of_beq heq
    have hm := (mem_gridCells_iff n p).mp hmem
    refine ⟨(mem_gridCells_iff n (Prod.swap p)).mpr ?_, by simp [hp2]⟩
    exact ⟨hm.2.2.1, hm.2.2.2.1, hm.1, hm.2.1, by rw [Nat.mul_comm]; exact hm.2.2.2.2⟩
  have hswap_sub2 : ∀ p ∈ (gridCells n).filter (fun p => p.1 == j),
      Prod.swap p ∈ (gridCells n).filter (fun p => p.2 == j) := by
    intro p hp
    rw [List.mem_filter] at hp ⊢
    rcases hp with ⟨hmem, heq⟩
    have hp1 : p.1 = j := eq_of_beq heq
    have hm := (mem_gridCells_iff n p).mp hmem
    refine ⟨(mem_gridCells_iff n (Prod.swap p)).mpr ?_, by simp [hp1]⟩
    exact ⟨hm.2.2.1, hm.2.2.2.1, hm.1, hm.2.1, by rw [Nat.mul_comm]; exact hm.2.2.2.2⟩
  have hsw_inj : ∀ x y : Nat × Nat, Prod.swap x = Prod.swap y → x = y := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp [Prod.swap] at h
    exact Prod.ext h.2 h.1
  have hle1 : ((gridCells n).filter (fun p => p.2 == j)).length ≤
      ((gridCells n).filter (fun p => p.1 == j)).length := by
    have hnd : (((gridCells n).filter (fun p => p.2 == j)).map Prod.swap).Nodup :=
      nodup_map_inj hsw_inj ((gridCells_nodup n).filter (fun p : Nat × Nat => p.2 == j))
    have hle := nodup_length_le_of_subset hnd (fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hswap_sub p hp)
    simpa [List.length_map] using hle
  have hle2 : ((gridCells n).filter (fun p => p.1 == j)).length ≤
      ((gridCells n).filter (fun p => p.2 == j)).length := by
    have hnd : (((gridCells n).filter (fun p => p.1 == j)).map Prod.swap).Nodup :=
      nodup_map_inj hsw_inj ((gridCells_nodup n).filter (fun p : Nat × Nat => p.1 == j))
    have hle := nodup_length_le_of_subset hnd (fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hswap_sub2 p hp)
    simpa [List.length_map] using hle
  have hrow := gridCells_row_degree n j hj1 hj2
  omega

-- Exact n = 48 certificates (instantaneous kernel reduction!)
theorem grid48_count : (gridCells 48).length = 198 := by
  rw [gridCells_length]
  decide

theorem grid48_nodup : (gridCells 48).Nodup := gridCells_nodup 48

theorem hyperbola48_identity :
    2 * ((List.range' 1 6).map (fun i => 48 / i)).sum - 6 * 6 = 198 := by decide

theorem strict_obstruction_48 : 4 * 49 = 196 ∧ 4 * 49 + 2 = 198 := by decide

-- Elementary baseline (L = 128, D = 255) parameter bounds using ONLY F ≤ 2^47
def F_crude_48 : Nat := 2 ^ 47
def N_crude_48 : Nat := 2 + 127 * (48 + F_crude_48)

theorem baseline_N_lt_pow54 : N_crude_48 < 2 ^ 54 := by
  unfold N_crude_48 F_crude_48
  omega

theorem baseline_N_sq_lt_pow127 : N_crude_48 ^ 2 < 2 ^ 127 := by
  have h1 : N_crude_48 < 2 ^ 54 := baseline_N_lt_pow54
  have h2 : N_crude_48 ^ 2 < (2 ^ 54) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_lt_mul'' h1 h1
  have h3 : (2 ^ 54) ^ 2 = 2 ^ 108 := by rw [← Nat.pow_mul]
  have h4 : 2 ^ 108 < 2 ^ 127 := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem baseline_concentration_cutoff : N_crude_48 ≤ 2 ^ 127 - 1 := by
  have h1 : N_crude_48 < 2 ^ 54 := baseline_N_lt_pow54
  have h2 : 2 ^ 54 < 2 ^ 127 := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem baseline_internal_slack : 4 * N_crude_48 + 4 < 2 ^ 255 := by
  have h1 : N_crude_48 < 2 ^ 54 := baseline_N_lt_pow54
  have h2 : 4 * N_crude_48 + 4 < 2 ^ 57 := by omega
  have h3 : 2 ^ 57 < 2 ^ 255 := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem baseline_grid_slack : 4 * 198 ≤ 2 ^ 128 := by
  have h1 : 4 * 198 ≤ 2 ^ 10 := by decide
  have h2 : 2 ^ 10 ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

-- Compact variant (L = 100, D = 199) exact integer inequalities
def F_exact_48 : Nat := 5894679808950
def N_compact_100 : Nat := 2 + 99 * (48 + F_exact_48)
def N_compact_99 : Nat := 2 + 98 * (48 + F_exact_48)

theorem compact_100_valid :
    N_compact_100 ^ 2 < 2 ^ 99 ∧ 4 * 198 ≤ 2 ^ 100 ∧ 4 * N_compact_100 + 4 < 2 ^ 199 := by
  unfold N_compact_100 F_exact_48
  refine ⟨?_, ?_, ?_⟩
  · decide
  · have h1 : 4 * 198 ≤ 2 ^ 10 := by decide
    have h2 : 2 ^ 10 ≤ 2 ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have h1 : 4 * (2 + 99 * (48 + 5894679808950)) + 4 < 2 ^ 52 := by decide
    have h2 : 2 ^ 52 < 2 ^ 199 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega

theorem compact_99_fails : 2 ^ 98 ≤ N_compact_99 ^ 2 := by
  unfold N_compact_99 F_exact_48
  decide

private theorem sq_succ_eq (m : Nat) : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

-- Uniform Family (L(n) = 3n): elementary exponential bounds for ALL n ≥ 10
theorem uniform_quad_lt_pow_sub1 : ∀ n, 10 ≤ n → 3 * n ^ 2 - n + 2 < 2 ^ (n - 1) := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = 10 + d := ⟨n - 10, by omega⟩
  induction d with
  | zero => decide
  | succ k ih =>
    have hk : 10 ≤ 10 + k := by omega
    have hprev := ih hk
    have hpow : 2 ^ (10 + (k + 1) - 1) = 2 * 2 ^ (10 + k - 1) := by
      have heq : 10 + (k + 1) - 1 = (10 + k - 1) + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hstep : 3 * (10 + (k + 1)) ^ 2 - (10 + (k + 1)) + 2 ≤
        2 * (3 * (10 + k) ^ 2 - (10 + k) + 2) := by
      have hsq1 : (10 + (k + 1)) ^ 2 = (10 + k) * (10 + k) + 2 * (10 + k) + 1 := by
        have : 10 + (k + 1) = (10 + k) + 1 := by omega
        rw [this, sq_succ_eq]
      have hsq2 : (10 + k) ^ 2 = (10 + k) * (10 + k) := Nat.pow_two _
      rw [hsq1, hsq2]
      have hkk : 10 * (10 + k) ≤ (10 + k) * (10 + k) := Nat.mul_le_mul_right _ hk
      omega
    omega

theorem uniform_nine_sq_lt_pow_add1 : ∀ n, 10 ≤ n → 9 * n ^ 2 < 2 ^ (n + 1) := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = 10 + d := ⟨n - 10, by omega⟩
  induction d with
  | zero => decide
  | succ k ih =>
    have hk : 10 ≤ 10 + k := by omega
    have hprev := ih hk
    have hpow : 2 ^ (10 + (k + 1) + 1) = 2 * 2 ^ (10 + k + 1) := by
      have heq : 10 + (k + 1) + 1 = (10 + k + 1) + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hstep : 9 * (10 + (k + 1)) ^ 2 ≤ 2 * (9 * (10 + k) ^ 2) := by
      have hsq1 : (10 + (k + 1)) ^ 2 = (10 + k) * (10 + k) + 2 * (10 + k) + 1 := by
        have : 10 + (k + 1) = (10 + k) + 1 := by omega
        rw [this, sq_succ_eq]
      have hsq2 : (10 + k) ^ 2 = (10 + k) * (10 + k) := Nat.pow_two _
      rw [hsq1, hsq2]
      have hkk : 10 * (10 + k) ≤ (10 + k) * (10 + k) := Nat.mul_le_mul_right _ hk
      omega
    omega

end GridCert

-- ============================================================================
-- Section 2: General Half-Coverage Lemma (for ALL n ≥ 1)
-- ============================================================================

section HalfCoverage

def weight (n : Nat) (A : List Nat) : Nat :=
  (A.map (fun i => n / i)).sum

def chooseMask (n : Nat) (S : List Nat) : List Nat :=
  let A0 := S.drop (S.length / 2)
  if n ∈ A0 then A0 else A0 ++ [n]

/-- Every element at 0-based index `idx` of a strictly increasing positive list is ≥ `idx + 1`. -/
theorem sorted_pos_lower_bound (S : List Nat)
    (hinc : S.Pairwise (· < ·)) (hpos : ∀ x ∈ S, 1 ≤ x) :
    ∀ (idx : Nat) (h : idx < S.length), idx + 1 ≤ S[idx] := by
  have hshift : ∀ (L : List Nat) (lo : Nat),
      L.Pairwise (· < ·) → (∀ x ∈ L, lo < x) →
      ∀ (r : Nat) (hr : r < L.length), lo + r + 1 ≤ L[r] := by
    intro L
    induction L with
    | nil => intro lo _ _ r hr; simp at hr
    | cons b rest ihL =>
      intro lo hp hlo r hr
      have hp' := List.pairwise_cons.mp hp
      cases r with
      | zero =>
        have hb : lo < b := hlo b (List.mem_cons_self ..)
        simp only [List.getElem_cons_zero]
        omega
      | succ r' =>
        have hr' : r' < rest.length := by simpa using hr
        have hrec := ihL b hp'.2 hp'.1 r' hr'
        have hb : lo < b := hlo b (List.mem_cons_self ..)
        simp only [List.getElem_cons_succ]
        omega
  intro idx h
  have h0 : ∀ x ∈ S, 0 < x := fun x hx => by have := hpos x hx; omega
  have hres := hshift S 0 hinc h0 idx h
  omega

/-- Pure-integer weight bound on any list whose elements are all ≥ m + 1. -/
theorem mul_weight_le_of_all_ge (n m : Nat) (A : List Nat)
    (hge : ∀ x ∈ A, m + 1 ≤ x) :
    (m + 1) * weight n A ≤ A.length * n := by
  induction A with
  | nil => simp [weight]
  | cons a t ih =>
    have ha : m + 1 ≤ a := hge a (List.mem_cons_self ..)
    have hterm : (m + 1) * (n / a) ≤ n := by
      calc
        (m + 1) * (n / a) ≤ a * (n / a) := Nat.mul_le_mul_right (n / a) ha
        _ ≤ n := Nat.mul_div_le n a
    have hrest : (m + 1) * weight n t ≤ t.length * n :=
      ih (fun x hx => hge x (List.mem_cons_of_mem a hx))
    have hcons : weight n (a :: t) = n / a + weight n t := by
      simp [weight]
    have hdist : (m + 1) * weight n (a :: t) = (m + 1) * (n / a) + (m + 1) * weight n t := by
      rw [hcons, Nat.mul_add]
    have hlen : (a :: t).length * n = n + t.length * n := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem half_cover_mask_contains_n (n : Nat) (S : List Nat) : n ∈ chooseMask n S := by
  unfold chooseMask
  dsimp only
  split
  · assumption
  · simp

theorem half_cover_mask_nodup (n : Nat) (S : List Nat) (hinc : S.Pairwise (· < ·)) :
    (chooseMask n S).Nodup := by
  have hndS : S.Nodup := hinc.imp (fun h => Nat.ne_of_lt h)
  have hnd0 : (S.drop (S.length / 2)).Nodup := hndS.sublist (List.drop_sublist ..)
  unfold chooseMask
  dsimp only
  split
  · exact hnd0
  · rename_i hnot
    exact nodup_append_of_disjoint hnd0 (nodup_singleton' n)
      (fun x hx hx' => hnot ((List.mem_singleton.mp hx') ▸ hx))

theorem half_cover_mask_in_range (n : Nat) (hn : 1 ≤ n) (S : List Nat)
    (hrange : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n) :
    ∀ x ∈ chooseMask n S, 1 ≤ x ∧ x ≤ n := by
  unfold chooseMask
  dsimp only
  split
  · intro x hx
    exact hrange x (List.mem_of_mem_drop hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx0 | hxn
    · exact hrange x (List.mem_of_mem_drop hx0)
    · rw [List.mem_singleton.mp hxn]
      exact ⟨hn, Nat.le_refl n⟩

theorem half_cover_mask_weight_le (n : Nat) (hn : 1 ≤ n) (S : List Nat)
    (hinc : S.Pairwise (· < ·)) (hpos : ∀ x ∈ S, 1 ≤ x) :
    weight n (chooseMask n S) ≤ n + 1 := by
  let m := S.length / 2
  let A0 := S.drop m
  have hge : ∀ x ∈ A0, m + 1 ≤ x := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨r, hr, rfl⟩
    have hr' : m + r < S.length := by
      have hlen : A0.length = S.length - m := List.length_drop
      omega
    have hget : A0[r] = S[m + r] := List.getElem_drop
    rw [hget]
    have hlb := sorted_pos_lower_bound S hinc hpos (m + r) hr'
    omega
  have hmul := mul_weight_le_of_all_ge n m A0 hge
  have hlenA0 : A0.length ≤ m + 1 := by
    have : A0.length = S.length - m := List.length_drop
    omega
  have hmul2 : (m + 1) * weight n A0 ≤ (m + 1) * n := by
    calc
      (m + 1) * weight n A0 ≤ A0.length * n := hmul
      _ ≤ (m + 1) * n := Nat.mul_le_mul_right n hlenA0
  have hw0 : weight n A0 ≤ n := Nat.le_of_mul_le_mul_left hmul2 (Nat.succ_pos m)
  unfold chooseMask
  dsimp only
  split
  · exact Nat.le_trans hw0 (Nat.le_succ n)
  · have hdiv : n / n = 1 := Nat.div_self (by omega)
    have happ : weight n (A0 ++ [n]) = weight n A0 + 1 := by
      simp [weight, hdiv]
    change weight n (A0 ++ [n]) ≤ n + 1
    rw [happ]
    omega

theorem half_cover_mask_half_cover (n : Nat) (S : List Nat) (hinc : S.Pairwise (· < ·)) :
    S.length ≤ 2 * (S.filter (fun x => decide (x ∈ chooseMask n S))).length := by
  let m := S.length / 2
  let A0 := S.drop m
  have hsubA0 : ∀ x ∈ A0, x ∈ chooseMask n S := by
    intro x hx
    unfold chooseMask
    dsimp only
    split
    · exact hx
    · exact List.mem_append_left [n] hx
  have hndS : S.Nodup := hinc.imp (fun h => Nat.ne_of_lt h)
  have hndA0 : A0.Nodup := hndS.sublist (List.drop_sublist ..)
  have hsub_filt : ∀ x ∈ A0, x ∈ S.filter (fun x => decide (x ∈ chooseMask n S)) := by
    intro x hx
    rw [List.mem_filter]
    exact ⟨List.mem_of_mem_drop hx, decide_eq_true (hsubA0 x hx)⟩
  have hle : A0.length ≤ (S.filter (fun x => decide (x ∈ chooseMask n S))).length :=
    nodup_length_le_of_subset hndA0 hsub_filt
  have hlenA0 : A0.length = S.length - m := List.length_drop
  omega

end HalfCoverage

-- ============================================================================
-- Section 3: Unrestricted Multiset Pebbling, Live-Token Invariant & Last Move
-- ============================================================================

section ProductObstruction

/-- Abstract weighted-incidence design (covers the 48-arm baseline,
    the compact D = 199 variant, and the general incidence theorem). -/
structure IncidenceSystem where
  Arm : Type
  Mask : Type
  [decArm : DecidableEq Arm]
  [decMask : DecidableEq Mask]
  L : Nat
  hL : 2 ≤ L
  b : Nat
  inMask : Arm → Mask → Bool
  M : List (Arm × Arm)
  M_nodup : M.Nodup
  row_cap : ∀ A : Mask, (M.filter (fun p => inMask p.1 A)).length ≤ b
  col_cap : ∀ A : Mask, (M.filter (fun p => inMask p.2 A)).length ≤ b
  grid_small : 4 * M.length ≤ 2 ^ L

attribute [instance] IncidenceSystem.decArm IncidenceSystem.decMask

namespace IncidenceSystem

variable (S : IncidenceSystem)

def D : Nat := 2 * S.L - 1

/-- Explicit vertex set of the layered graph J(S). -/
inductive JVert where
  | x : JVert
  | v (i : S.Arm) (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ S.L - 1) : JVert
  | a (A : S.Mask) (j : Nat) (hj1 : S.L ≤ j) (hj2 : j ≤ S.D - 1) : JVert
  | s : JVert
  deriving DecidableEq

def jLevel : S.JVert → Nat
  | .x => 0
  | .v _ j _ _ => j
  | .a _ j _ _ => j
  | .s => S.D

def jEligible (u : S.JVert) (r : S.Arm) : Bool :=
  match u with
  | .x => false
  | .v i _ _ _ => decide (r = i)
  | .a A _ _ _ => S.inMask r A
  | .s => true

/-- Rising directed edge in J (increasing level by exactly 1). -/
def JRising (u w : S.JVert) : Prop :=
  match u, w with
  | .x, .v _ j _ _ => j = 1
  | .v i j _ _, .v i' j' _ _ => i = i' ∧ j' = j + 1
  | .v i j _ _, .a A j' _ _ => j = S.L - 1 ∧ j' = S.L ∧ S.inMask i A = true
  | .a A j _ _, .a A' j' _ _ => A = A' ∧ j' = j + 1
  | .a _ j _ _, .s => j = S.D - 1
  | _, _ => False

/-- Simple undirected edge in J: level cliques + symmetric rising edges. -/
def JEdge (u w : S.JVert) : Prop :=
  (u ≠ w ∧ S.jLevel u = S.jLevel w) ∨ S.JRising u w ∨ S.JRising w u

theorem jRising_level {u w : S.JVert} (h : S.JRising u w) :
    S.jLevel w = S.jLevel u + 1 := by
  have hL := S.hL
  cases u <;> cases w <;> simp only [JRising, jLevel, D] at h ⊢ <;> omega

theorem jEdge_ne {u w : S.JVert} (h : S.JEdge u w) : u ≠ w := by
  rcases h with ⟨hne, _⟩ | hr | hr
  · exact hne
  · intro heq; subst heq; have := S.jRising_level hr; omega
  · intro heq; subst heq; have := S.jRising_level hr; omega

theorem jRising_eligible_mono {u w : S.JVert} (h : S.JRising u w) (r : S.Arm) :
    S.jEligible u r = true → S.jEligible w r = true := by
  cases u <;> cases w <;> simp [JRising, jEligible] at h ⊢
  · rcases h with ⟨rfl, _⟩; intro hr; exact hr
  · rcases h with ⟨_, _, hin⟩; intro hr; subst hr; exact hin
  · rcases h with ⟨rfl, _⟩; intro hr; exact hr

abbrev SqVert := S.JVert × S.JVert

def sqLevel (z : S.SqVert) : Nat := S.jLevel z.1 + S.jLevel z.2

def W (z : S.SqVert) : Nat := 2 ^ (S.sqLevel z)

def SqEdge (z₁ z₂ : S.SqVert) : Prop :=
  (z₁.1 = z₂.1 ∧ S.JEdge z₁.2 z₂.2) ∨ (z₁.2 = z₂.2 ∧ S.JEdge z₁.1 z₂.1)

theorem sqEdge_ne {z₁ z₂ : S.SqVert} (h : S.SqEdge z₁ z₂) : z₁ ≠ z₂ := by
  intro heq; subst heq
  rcases h with ⟨_, he⟩ | ⟨_, he⟩
  · exact S.jEdge_ne he rfl
  · exact S.jEdge_ne he rfl

/-- Level changes by at most 1 along any edge of J □ J. -/
theorem sqEdge_level_step {z₁ z₂ : S.SqVert} (h : S.SqEdge z₁ z₂) :
    S.sqLevel z₂ ≤ S.sqLevel z₁ + 1 := by
  have hJ : ∀ {u w : S.JVert}, S.JEdge u w → S.jLevel w ≤ S.jLevel u + 1 := by
    intro u w he
    rcases he with ⟨_, hEq⟩ | hr | hr
    · omega
    · have := S.jRising_level hr; omega
    · have := S.jRising_level hr; omega
  rcases h with ⟨h1, he⟩ | ⟨h2, he⟩
  · have := hJ he; simp [sqLevel, h1]; omega
  · have := hJ he; simp [sqLevel, h2]; omega

/-- Eligible cell predicate and list R(z) = M ∩ (B(u) × B(v)). -/
def sqEligible (z : S.SqVert) (c : S.Arm × S.Arm) : Bool :=
  S.jEligible z.1 c.1 && S.jEligible z.2 c.2

def RList (z : S.SqVert) : List (S.Arm × S.Arm) :=
  S.M.filter (S.sqEligible z)

/-- Lemma 3.1: On every rising edge z → z' in J □ J, R(z) ⊆ R(z') and W(z') = 2 W(z). -/
theorem rising_edge_R_subset {z z' : S.SqVert}
    (he : S.SqEdge z z') (hrise : S.sqLevel z' = S.sqLevel z + 1) :
    (∀ c, c ∈ S.RList z → c ∈ S.RList z') ∧ S.W z' = 2 * S.W z := by
  have hW : S.W z' = 2 * S.W z := by
    unfold W
    rw [hrise, Nat.pow_succ, Nat.mul_comm]
  refine ⟨?_, hW⟩
  intro c hc
  rw [RList, List.mem_filter] at hc ⊢
  refine ⟨hc.1, ?_⟩
  have hcb := Bool.and_eq_true_iff.mp hc.2
  rw [sqEligible, Bool.and_eq_true_iff]
  rcases he with ⟨h1, he2⟩ | ⟨h2, he1⟩
  · have hlv : S.jLevel z'.2 = S.jLevel z.2 + 1 := by
      simp [sqLevel, h1] at hrise; omega
    have hr2 : S.JRising z.2 z'.2 := by
      rcases he2 with ⟨_, hEq⟩ | hr | hr
      · omega
      · exact hr
      · have := S.jRising_level hr; omega
    exact ⟨h1 ▸ hcb.1, S.jRising_eligible_mono hr2 c.2 hcb.2⟩
  · have hlv : S.jLevel z'.1 = S.jLevel z.1 + 1 := by
      simp [sqLevel, h2] at hrise; omega
    have hr1 : S.JRising z.1 z'.1 := by
      rcases he1 with ⟨_, hEq⟩ | hr | hr
      · omega
      · exact hr
      · have := S.jRising_level hr; omega
    exact ⟨S.jRising_eligible_mono hr1 c.1 hcb.1, h2 ▸ hcb.2⟩

/-- Lemma 3.2: At EVERY product vertex z ∈ V(J □ J), 4 |R(z)| ≤ W(z). -/
theorem four_mul_R_le_W (z : S.SqVert) : 4 * (S.RList z).length ≤ S.W z := by
  have hL := S.hL
  have hg := S.grid_small
  rcases z with ⟨u, v⟩
  cases u with
  | x =>
    have hnil : S.RList (.x, v) = [] := by
      rw [RList, List.filter_eq_nil_iff]
      intro c _; simp [sqEligible, jEligible]
    rw [hnil]; simp [W]
  | v i j hj1 hj2 =>
    cases v with
    | x =>
      have hnil : S.RList (.v i j hj1 hj2, .x) = [] := by
        rw [RList, List.filter_eq_nil_iff]
        intro c _; simp [sqEligible, jEligible]
      rw [hnil]; simp [W]
    | v i' j' hj1' hj2' =>
      have hsub : ∀ c ∈ S.RList (.v i j hj1 hj2, .v i' j' hj1' hj2'), c ∈ [(i, i')] := by
        intro c hc
        rw [RList, List.mem_filter] at hc
        simp [sqEligible, jEligible] at hc
        rcases c with ⟨c1, c2⟩
        simp at hc ⊢
        exact hc.2
      have hnd : (S.RList (.v i j hj1 hj2, .v i' j' hj1' hj2')).Nodup :=
        S.M_nodup.filter _
      have hlen : (S.RList (.v i j hj1 hj2, .v i' j' hj1' hj2')).length ≤ 1 :=
        nodup_length_le_of_subset hnd hsub
      have hW : 4 ≤ S.W (.v i j hj1 hj2, .v i' j' hj1' hj2') := by
        simp only [W, sqLevel, jLevel]
        calc
          4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (j + j') := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    | a A j' hj1' hj2' =>
      have hlen : (S.RList (.v i j hj1 hj2, .a A j' hj1' hj2')).length ≤ S.M.length :=
        List.length_filter_le ..
      have hW : 2 ^ S.L ≤ S.W (.v i j hj1 hj2, .a A j' hj1' hj2') := by
        simp only [W, sqLevel, jLevel]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    | s =>
      have hlen : (S.RList (.v i j hj1 hj2, .s)).length ≤ S.M.length :=
        List.length_filter_le ..
      have hW : 2 ^ S.L ≤ S.W (.v i j hj1 hj2, .s) := by
        simp only [W, sqLevel, jLevel, D]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
  | a A j hj1 hj2 =>
    have hlen : (S.RList (.a A j hj1 hj2, v)).length ≤ S.M.length :=
      List.length_filter_le ..
    have hW : 2 ^ S.L ≤ S.W (.a A j hj1 hj2, v) := by
      simp only [W, sqLevel, jLevel]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  | s =>
    have hlen : (S.RList (.s, v)).length ≤ S.M.length :=
      List.length_filter_le ..
    have hW : 2 ^ S.L ≤ S.W (.s, v) := by
      simp only [W, sqLevel, jLevel, D]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Lemma 3.3: Every neighbor z of t = (s, s) has 2 W(z) = 2^(2D) and |R(z)| ≤ b. -/
theorem neighbor_of_target_bounds {z : S.SqVert} (he : S.SqEdge z (.s, .s)) :
    2 * S.W z = 2 ^ (2 * S.D) ∧ (S.RList z).length ≤ S.b := by
  have hL := S.hL
  have hDpos : 1 ≤ S.D := by unfold D; omega
  have hJs : ∀ {u : S.JVert}, S.JEdge u .s → ∃ A hj1 hj2, u = .a A (S.D - 1) hj1 hj2 := by
    intro u heu
    rcases heu with ⟨hne, hlv⟩ | hr | hr
    · cases u with
      | x => simp only [jLevel, D] at hlv; omega
      | v _ j _ hj2 => simp only [jLevel, D] at hlv; omega
      | a _ j _ hj2 => simp only [jLevel] at hlv; omega
      | s => exact False.elim (hne rfl)
    · cases u with
      | a A j hj1 hj2 =>
        simp only [JRising] at hr
        subst hr
        exact ⟨A, hj1, hj2, rfl⟩
      | x => simp [JRising] at hr
      | v _ _ _ _ => simp [JRising] at hr
      | s => simp [JRising] at hr
    · cases u <;> simp [JRising] at hr
  rcases z with ⟨u, v⟩
  rcases he with ⟨hu, hev⟩ | ⟨hv, heu⟩
  · dsimp only at hu hev
    subst hu
    rcases hJs hev with ⟨A, hj1, hj2, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [W, sqLevel, jLevel]
      have hexp : S.D + (S.D - 1) + 1 = 2 * S.D := by omega
      rw [← hexp, Nat.pow_succ, Nat.mul_comm]
    · have hfilt : S.RList (.s, .a A (S.D - 1) hj1 hj2) =
          S.M.filter (fun p => S.inMask p.2 A) := by
        unfold RList
        apply List.filter_congr
        intro p _
        simp [sqEligible, jEligible]
      rw [hfilt]
      exact S.col_cap A
  · dsimp only at hv heu
    subst hv
    rcases hJs heu with ⟨A, hj1, hj2, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [W, sqLevel, jLevel]
      have hexp : (S.D - 1) + S.D + 1 = 2 * S.D := by omega
      rw [← hexp, Nat.pow_succ, Nat.mul_comm]
    · have hfilt : S.RList (.a A (S.D - 1) hj1 hj2, .s) =
          S.M.filter (fun p => S.inMask p.1 A) := by
        unfold RList
        apply List.filter_congr
        intro p _
        simp [sqEligible, jEligible]
      rw [hfilt]
      exact S.row_cap A

-- ----------------------------------------------------------------------------
-- Unrestricted ordinary multiset pebbling on J □ J
-- ----------------------------------------------------------------------------

abbrev Config := S.SqVert → Nat

/-- One legal ordinary pebbling move: remove 2 pebbles from z, add 1 at neighbor z'. -/
def PebbleStep (C C' : S.Config) : Prop :=
  ∃ z z', S.SqEdge z z' ∧ 2 ≤ C z ∧
    C' z = C z - 2 ∧
    C' z' = C z' + 1 ∧
    ∀ w, w ≠ z → w ≠ z' → C' w = C w

/-- Reflexive-transitive closure of ordinary pebbling moves. -/
inductive Reachable : S.Config → S.Config → Prop where
  | refl (C : S.Config) : Reachable C C
  | step {C₁ C₂ C₃ : S.Config} :
      Reachable C₁ C₂ → S.PebbleStep C₂ C₃ → Reachable C₁ C₃

def Solvable (C₀ : S.Config) (t : S.SqVert) : Prop :=
  ∃ C, S.Reachable C₀ C ∧ 1 ≤ C t

-- ----------------------------------------------------------------------------
-- Live-token proof annotations and forward invariant
-- ----------------------------------------------------------------------------

structure Token where
  z : S.SqVert
  p : Nat
  T : List (S.Arm × S.Arm)

def tokensAt (L : List S.Token) (w : S.SqVert) : Nat :=
  (L.filter (fun τ => decide (τ.z = w))).length

def Realizes (L : List S.Token) (C : S.Config) : Prop :=
  ∀ w, S.tokensAt L w = C w

def pileSum (L : List S.Token) : Nat :=
  (L.map (fun τ => τ.p)).sum

def allCredits (L : List S.Token) : List (S.Arm × S.Arm) :=
  L.flatMap (fun τ => τ.T)

/-- The complete 4-clause live-token invariant:
    1. Total pile count ≤ P₀
    2. Credit lists across all live tokens are pairwise disjoint & internally nodup
    3. Every token's credits lie in `R(τ.z)`
    4. Every token satisfies `τ.p + 4 * τ.T.length ≥ W(τ.z)` -/
structure Invariant (P0 : Nat) (L : List S.Token) : Prop where
  pile_le : S.pileSum L ≤ P0
  credits_nodup : (S.allCredits L).Nodup
  eligible : ∀ τ ∈ L, ∀ c ∈ τ.T, c ∈ S.RList τ.z
  weight_ok : ∀ τ ∈ L, S.W τ.z ≤ τ.p + 4 * τ.T.length

theorem extract_one_at {L : List S.Token} {z : S.SqVert} (h : 1 ≤ S.tokensAt L z) :
    ∃ (τ : S.Token) (rest : List S.Token),
      τ.z = z ∧
      τ ∈ L ∧
      (∀ x ∈ rest, x ∈ L) ∧
      (∀ w, S.tokensAt L w = (if w = z then 1 else 0) + S.tokensAt rest w) ∧
      S.pileSum L = τ.p + S.pileSum rest ∧
      ((S.allCredits L).Nodup → (τ.T ++ S.allCredits rest).Nodup) := by
  induction L with
  | nil => simp [tokensAt] at h
  | cons a xs ih =>
    by_cases haz : a.z = z
    · refine ⟨a, xs, haz, List.mem_cons_self .., fun x hx => List.mem_cons_of_mem a hx, ?_, ?_, ?_⟩
      · intro w
        unfold tokensAt
        by_cases hw : w = z
        · subst hw; simp [haz]; omega
        · have hne : a.z ≠ w := fun he => hw (he.symm.trans haz)
          simp [hw, hne]
      · simp [pileSum]
      · intro hnd; simpa [allCredits] using hnd
    · have hxs : 1 ≤ S.tokensAt xs z := by
        unfold tokensAt at h ⊢
        simp [haz] at h
        exact h
      rcases ih hxs with ⟨τ, rest, hτz, hτmem, hrest_sub, htok, hpile, hnd_split⟩
      refine ⟨τ, a :: rest, hτz, List.mem_cons_of_mem a hτmem, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hrest_sub x hx')
      · intro w
        have htw := htok w
        unfold tokensAt at htw ⊢
        by_cases haw : a.z = w
        · simp [haw] at htw ⊢; omega
        · simp [haw] at htw ⊢; omega
      · simp only [pileSum, List.map_cons, List.sum_cons] at hpile ⊢
        omega
      · intro hnd
        have hnd' : (a.T ++ S.allCredits xs).Nodup := by simpa [allCredits] using hnd
        rw [List.nodup_append] at hnd'
        have hnd_τrest := hnd_split hnd'.2.1
        rw [List.nodup_append] at hnd_τrest
        have hmem_back : ∀ c, c ∈ τ.T ++ S.allCredits rest → c ∈ S.allCredits xs := by
          intro c hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact List.mem_flatMap.mpr ⟨τ, hτmem, hc1⟩
          · rcases List.mem_flatMap.mp hc2 with ⟨x, hx, hcx⟩
            exact List.mem_flatMap.mpr ⟨x, hrest_sub x hx, hcx⟩
        have hnd_a_rest : (a.T ++ S.allCredits rest).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd'.1, hnd_τrest.2.1, fun x hx y hy hxy => ?_⟩
          exact hnd'.2.2 x hx y (hmem_back y (List.mem_append_right _ hy)) hxy
        rw [allCredits, List.flatMap_cons, List.nodup_append]
        refine ⟨hnd_τrest.1, hnd_a_rest, fun x hx y hy hxy => ?_⟩
        rcases List.mem_append.mp hy with hya | hyr
        · exact hnd'.2.2 y hya x (hmem_back x (List.mem_append_left _ hx)) hxy.symm
        · exact hnd_τrest.2.2 x hx y hyr hxy

theorem extract_two_at {L : List S.Token} {z : S.SqVert} (h : 2 ≤ S.tokensAt L z) :
    ∃ (τ₁ τ₂ : S.Token) (rest : List S.Token),
      τ₁.z = z ∧ τ₂.z = z ∧
      τ₁ ∈ L ∧ τ₂ ∈ L ∧
      (∀ x ∈ rest, x ∈ L) ∧
      (∀ w, S.tokensAt L w = (if w = z then 2 else 0) + S.tokensAt rest w) ∧
      S.pileSum L = τ₁.p + τ₂.p + S.pileSum rest ∧
      ((S.allCredits L).Nodup → (τ₁.T ++ τ₂.T ++ S.allCredits rest).Nodup) := by
  have h1 : 1 ≤ S.tokensAt L z := by omega
  rcases S.extract_one_at h1 with ⟨τ₁, rest₁, h1z, h1m, hr1_sub, htok1, hp1, hnd1⟩
  have h2 : 1 ≤ S.tokensAt rest₁ z := by
    have := htok1 z; simp at this; omega
  rcases S.extract_one_at h2 with ⟨τ₂, rest₂, h2z, h2m, hr2_sub, htok2, hp2, hnd2⟩
  refine ⟨τ₁, τ₂, rest₂, h1z, h2z, h1m, hr1_sub τ₂ h2m,
    fun x hx => hr1_sub x (hr2_sub x hx), ?_, ?_, ?_⟩
  · intro w
    have a1 := htok1 w
    have a2 := htok2 w
    by_cases hw : w = z <;> simp [hw] at a1 a2 ⊢ <;> omega
  · omega
  · intro hnd
    have hndA := hnd1 hnd
    rw [List.nodup_append] at hndA
    have hndB := hnd2 hndA.2.1
    rw [List.nodup_append] at hndB
    have hmem_back : ∀ c, c ∈ τ₂.T ++ S.allCredits rest₂ → c ∈ S.allCredits rest₁ := by
      intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact List.mem_flatMap.mpr ⟨τ₂, h2m, hc1⟩
      · rcases List.mem_flatMap.mp hc2 with ⟨x, hx, hcx⟩
        exact List.mem_flatMap.mpr ⟨x, hr2_sub x hx, hcx⟩
    rw [List.append_assoc, List.nodup_append]
    refine ⟨hndA.1, ?_, fun x hx y hy hxy => hndA.2.2 x hx y (hmem_back y hy) hxy⟩
    rw [List.nodup_append]
    exact hndB

/-- Forward inductive step: every legal pebbling move (rising, lateral, or backward)
    preserves the live-token invariant! -/
theorem invariant_step {P0 : Nat} {L : List S.Token} {C C' : S.Config}
    (hreal : S.Realizes L C) (hinv : S.Invariant P0 L) (hstep : S.PebbleStep C C') :
    ∃ L', S.Realizes L' C' ∧ S.Invariant P0 L' := by
  rcases hstep with ⟨z, z', hedge, hge2, hCz, hCz', hCother⟩
  have hne : z ≠ z' := S.sqEdge_ne hedge
  have htok2 : 2 ≤ S.tokensAt L z := by rw [hreal z]; exact hge2
  rcases S.extract_two_at htok2 with
    ⟨τ₁, τ₂, rest, h1z, h2z, h1m, h2m, hrest_sub, htok_eq, hpile_eq, hnd_split⟩
  have hnd_all : (τ₁.T ++ τ₂.T ++ S.allCredits rest).Nodup := hnd_split hinv.credits_nodup
  have hnd_pair : (τ₁.T ++ τ₂.T).Nodup := (List.nodup_append.mp hnd_all).1
  -- Helper: realizing counts for any new token at z' prepended to rest
  have hreal_cons : ∀ pNew TNew, S.Realizes ({ z := z', p := pNew, T := TNew } :: rest) C' := by
    intro pNew TNew w
    have hw_old := htok_eq w
    rw [hreal w] at hw_old
    by_cases hwz' : w = z'
    · rw [hwz'] at hw_old ⊢
      have hne' : z' ≠ z := hne.symm
      simp only [hne', ↓reduceIte, Nat.zero_add] at hw_old
      have hcons : S.tokensAt ({ z := z', p := pNew, T := TNew } :: rest) z' =
          1 + S.tokensAt rest z' := by
        unfold tokensAt; simp; omega
      rw [hcons, hCz']
      omega
    · by_cases hwz : w = z
      · rw [hwz] at hw_old ⊢
        simp only [↓reduceIte] at hw_old
        have hcons : S.tokensAt ({ z := z', p := pNew, T := TNew } :: rest) z =
            S.tokensAt rest z := by
          unfold tokensAt; simp [hne.symm]
        rw [hcons, hCz]
        omega
      · simp only [hwz, ↓reduceIte, Nat.zero_add] at hw_old
        have hcons : S.tokensAt ({ z := z', p := pNew, T := TNew } :: rest) w =
            S.tokensAt rest w := by
          unfold tokensAt; simp [Ne.symm hwz']
        rw [hcons, hCother w hwz hwz']
        exact hw_old.symm
  have hlv_le := S.sqEdge_level_step hedge
  by_cases hrise : S.sqLevel z' = S.sqLevel z + 1
  · -- Case A: Rising move -> sum pile counts and append disjoint credit lists
    let τNew : S.Token := { z := z', p := τ₁.p + τ₂.p, T := τ₁.T ++ τ₂.T }
    refine ⟨τNew :: rest, hreal_cons _ _, ?_⟩
    rcases S.rising_edge_R_subset hedge hrise with ⟨hRsub, hW2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hp := hinv.pile_le
      have hcons_p : S.pileSum (τNew :: rest) = τ₁.p + τ₂.p + S.pileSum rest := by
        simp [pileSum, τNew]
      omega
    · simpa [allCredits, τNew, List.append_assoc] using hnd_all
    · intro τ hτ c hc
      rcases List.mem_cons.mp hτ with rfl | hτr
      · rcases List.mem_append.mp hc with hc1 | hc2
        · exact hRsub c (h1z ▸ hinv.eligible τ₁ h1m c hc1)
        · exact hRsub c (h2z ▸ hinv.eligible τ₂ h2m c hc2)
      · exact hinv.eligible τ (hrest_sub τ hτr) c hc
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτr
      · have hw1 : S.W z ≤ τ₁.p + 4 * τ₁.T.length := h1z ▸ hinv.weight_ok τ₁ h1m
        have hw2 : S.W z ≤ τ₂.p + 4 * τ₂.T.length := h2z ▸ hinv.weight_ok τ₂ h2m
        simp only [τNew, List.length_append]
        omega
      · exact hinv.weight_ok τ (hrest_sub τ hτr)
  · -- Case B: Non-rising move (lateral or backward) -> keep pile sum, discard credits!
    let τNew : S.Token := { z := z', p := τ₁.p + τ₂.p, T := [] }
    refine ⟨τNew :: rest, hreal_cons _ _, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hp := hinv.pile_le
      have hcons_p : S.pileSum (τNew :: rest) = τ₁.p + τ₂.p + S.pileSum rest := by
        simp [pileSum, τNew]
      omega
    · have hnd_rest : (S.allCredits rest).Nodup := (List.nodup_append.mp hnd_all).2.1
      simpa [allCredits, τNew] using hnd_rest
    · intro τ hτ c hc
      rcases List.mem_cons.mp hτ with rfl | hτr
      · simp [τNew] at hc
      · exact hinv.eligible τ (hrest_sub τ hτr) c hc
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτr
      · have hw1 : S.W z ≤ τ₁.p + 4 * τ₁.T.length := h1z ▸ hinv.weight_ok τ₁ h1m
        have hw2 : S.W z ≤ τ₂.p + 4 * τ₂.T.length := h2z ▸ hinv.weight_ok τ₂ h2m
        have hsub_R : ∀ c ∈ τ₁.T ++ τ₂.T, c ∈ S.RList z := by
          intro c hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact h1z ▸ hinv.eligible τ₁ h1m c hc1
          · exact h2z ▸ hinv.eligible τ₂ h2m c hc2
        have hlen_le : (τ₁.T ++ τ₂.T).length ≤ (S.RList z).length :=
          nodup_length_le_of_subset hnd_pair hsub_R
        have h4R : 4 * (S.RList z).length ≤ S.W z := S.four_mul_R_le_W z
        have hWz' : S.W z' ≤ S.W z := by
          unfold W
          exact Nat.pow_le_pow_right (by omega) (by omega)
        simp only [τNew, List.length_nil]
        rw [List.length_append] at hlen_le
        omega
      · exact hinv.weight_ok τ (hrest_sub τ hτr)

theorem invariant_reachable {P0 : Nat} {L₀ : List S.Token} {C₀ C : S.Config}
    (hreal : S.Realizes L₀ C₀) (hinv : S.Invariant P0 L₀) (hreach : S.Reachable C₀ C) :
    ∃ L, S.Realizes L C ∧ S.Invariant P0 L := by
  induction hreach with
  | refl => exact ⟨L₀, hreal, hinv⟩
  | step _ hstep ih =>
    rcases ih with ⟨L, hLreal, hLinv⟩
    exact S.invariant_step hLreal hLinv hstep

/-- Initial product configuration: P0 pebbles at (x, x) and 1 at each (v_{i,1}, v_{j,1}) for (i,j) ∈ M. -/
def helperVert (c : S.Arm × S.Arm) : S.SqVert :=
  (.v c.1 1 (Nat.le_refl 1) (by have := S.hL; omega),
   .v c.2 1 (Nat.le_refl 1) (by have := S.hL; omega))

def initTokens (P0 : Nat) : List S.Token :=
  List.replicate P0 { z := (.x, .x), p := 1, T := [] } ++
  S.M.map (fun c => { z := S.helperVert c, p := 0, T := [c] })

def initConfig (P0 : Nat) : S.Config :=
  fun w => S.tokensAt (S.initTokens P0) w

theorem initConfig_target_zero (P0 : Nat) : S.initConfig P0 (.s, .s) = 0 := by
  unfold initConfig tokensAt initTokens
  rw [List.filter_append, List.length_append]
  have h1 : (List.replicate P0 { z := (.x, .x), p := 1, T := [] : S.Token }).filter
      (fun τ => decide (τ.z = (.s, .s))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro τ hτ
    rcases List.mem_replicate.mp hτ with ⟨_, rfl⟩
    simp
  have h2 : (S.M.map (fun c => { z := S.helperVert c, p := 0, T := [c] : S.Token })).filter
      (fun τ => decide (τ.z = (.s, .s))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨c, _, rfl⟩
    simp [helperVert]
  rw [h1, h2]
  rfl

theorem initConfig_invariant (P0 : Nat) : S.Invariant P0 (S.initTokens P0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- pileSum = P0
    unfold pileSum initTokens
    rw [List.map_append, List.sum_append]
    have h1 : ((List.replicate P0 { z := (.x, .x), p := 1, T := [] : S.Token }).map
        (fun τ => τ.p)).sum = P0 := by
      induction P0 with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]
        dsimp only
        omega
    have h2 : ((S.M.map (fun c => { z := S.helperVert c, p := 0, T := [c] : S.Token })).map
        (fun τ => τ.p)).sum = 0 := by
      have hzero : ∀ l : List (S.Arm × S.Arm),
          ((l.map (fun c => { z := S.helperVert c, p := 0, T := [c] : S.Token })).map
            (fun τ => τ.p)).sum = 0 := by
        intro l
        induction l with
        | nil => simp
        | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, Nat.zero_add]
          exact ih
      exact hzero S.M
    omega
  · -- allCredits = M, which is Nodup
    unfold allCredits initTokens
    rw [List.flatMap_append]
    have h1 : (List.replicate P0 { z := (.x, .x), p := 1, T := [] : S.Token }).flatMap
        (fun τ => τ.T) = [] := by
      induction P0 with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
    have h2 : (S.M.map (fun c => { z := S.helperVert c, p := 0, T := [c] : S.Token })).flatMap
        (fun τ => τ.T) = S.M := by
      have hflat : ∀ l : List (S.Arm × S.Arm),
          (l.map (fun c => { z := S.helperVert c, p := 0, T := [c] : S.Token })).flatMap
            (fun τ => τ.T) = l := by
        intro l; induction l with
        | nil => simp
        | cons _ _ ih => simp [ih]
      exact hflat S.M
    rw [h1, h2, List.nil_append]
    exact S.M_nodup
  · -- Eligibility of every initial token
    intro τ hτ c hc
    unfold initTokens at hτ
    rcases List.mem_append.mp hτ with hrep | hmap
    · rcases (List.mem_replicate.mp hrep) with ⟨_, rfl⟩
      simp at hc
    · rcases List.mem_map.mp hmap with ⟨c₀, hc₀M, rfl⟩
      rw [List.mem_singleton.mp hc]
      rw [RList, List.mem_filter]
      exact ⟨hc₀M, by simp [sqEligible, jEligible, helperVert]⟩
  · -- Weight inequality for every initial token
    intro τ hτ
    unfold initTokens at hτ
    rcases List.mem_append.mp hτ with hrep | hmap
    · rcases (List.mem_replicate.mp hrep) with ⟨_, rfl⟩
      simp [W, sqLevel, jLevel]
    · rcases List.mem_map.mp hmap with ⟨c₀, _, rfl⟩
      simp [W, sqLevel, jLevel, helperVert]

theorem initConfig_total_pebbles (P0 : Nat) :
    (S.initTokens P0).length = P0 + S.M.length := by
  simp [initTokens]

theorem initConfig_at_origin (P0 : Nat) : S.initConfig P0 (.x, .x) = P0 := by
  unfold initConfig tokensAt initTokens
  rw [List.filter_append, List.length_append]
  have h1 : ((List.replicate P0 { z := (.x, .x), p := 1, T := [] : S.Token }).filter
      (fun τ => decide (τ.z = (.x, .x)))).length = P0 := by
    induction P0 with
    | zero => simp
    | succ k ih => simp [List.replicate_succ]
  have h2 : (S.M.map (fun c => { z := S.helperVert c, p := 0, T := [c] : S.Token })).filter
      (fun τ => decide (τ.z = (.x, .x))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨c, _, rfl⟩
    simp [helperVert]
  rw [h1, h2]; simp

theorem initConfig_at_helper (P0 : Nat) (c : S.Arm × S.Arm) (hc : c ∈ S.M) :
    S.initConfig P0 (S.helperVert c) = 1 := by
  unfold initConfig tokensAt initTokens
  rw [List.filter_append, List.length_append]
  have h1 : (List.replicate P0 { z := (.x, .x), p := 1, T := [] : S.Token }).filter
      (fun τ => decide (τ.z = S.helperVert c)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro τ hτ
    rcases List.mem_replicate.mp hτ with ⟨_, rfl⟩
    simp [helperVert]
  have hinj : ∀ c₁ c₂ : S.Arm × S.Arm, S.helperVert c₁ = S.helperVert c₂ → c₁ = c₂ := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp [helperVert] at h
    exact Prod.ext h.1 h.2
  have h2 : ∀ l : List (S.Arm × S.Arm), l.Nodup → c ∈ l →
      ((l.map (fun d => { z := S.helperVert d, p := 0, T := [d] : S.Token })).filter
        (fun τ => decide (τ.z = S.helperVert c))).length = 1 := by
    intro l hnd hcl
    induction l with
    | nil => cases hcl
    | cons d ds ih =>
      have hnd' := List.nodup_cons.mp hnd
      by_cases hdc : d = c
      · subst hdc
        have hnil : (ds.map (fun e => { z := S.helperVert e, p := 0, T := [e] : S.Token })).filter
            (fun τ => decide (τ.z = S.helperVert d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro τ hτ
          rcases List.mem_map.mp hτ with ⟨e, he, rfl⟩
          simp only [decide_eq_true_eq]
          intro heq
          exact hnd'.1 (hinj e d heq ▸ he)
        simp [hnil]
      · have hne : S.helperVert d ≠ S.helperVert c := fun h => hdc (hinj d c h)
        have hcds : c ∈ ds := by
          rcases List.mem_cons.mp hcl with rfl | h
          · exact False.elim (hdc rfl)
          · exact h
        simp [hne, ih hnd'.2 hcds]
  rw [h1, h2 S.M S.M_nodup hc]; simp

/-- Extract the FIRST step entering target t from a sequence starting with C₀ t = 0. -/
theorem exists_first_hit {C₀ C : S.Config} {t : S.SqVert}
    (h0 : C₀ t = 0) (hreach : S.Reachable C₀ C) (hhit : 1 ≤ C t) :
    ∃ C_pre z, S.Reachable C₀ C_pre ∧ S.SqEdge z t ∧ 2 ≤ C_pre z := by
  induction hreach with
  | refl => omega
  | step hpre hstep ih =>
    rename_i C₂ C₃
    by_cases h2 : 1 ≤ C₂ t
    · exact ih h2
    · rcases hstep with ⟨z, z', hedge, hge2, hCz, hCz', hCother⟩
      by_cases hzt : z' = t
      · subst hzt
        exact ⟨C₂, z, hpre, hedge, hge2⟩
      · by_cases hzt0 : t = z
        · subst hzt0; omega
        · have := hCother t hzt0 (Ne.symm hzt); omega

/-- MAIN PRODUCT OBSTRUCTION THEOREM (General Weighted-Incidence Criterion):
    If `P0 + 4 * b < 2 ^ (2 * D)`, NO unrestricted legal pebbling move sequence
    from `initConfig P0` can ever place a pebble on `(s, s)`. -/
theorem product_unsolvable_of_pile_lt (P0 : Nat) (hgap : P0 + 4 * S.b < 2 ^ (2 * S.D)) :
    ¬ S.Solvable (S.initConfig P0) (.s, .s) := by
  intro ⟨C, hreach, hhit⟩
  rcases S.exists_first_hit (S.initConfig_target_zero P0) hreach hhit with
    ⟨C_pre, z, hpre, hedge, hge2⟩
  rcases S.invariant_reachable (fun _ => rfl) (S.initConfig_invariant P0) hpre with
    ⟨L_pre, hreal, hinv⟩
  have htok2 : 2 ≤ S.tokensAt L_pre z := by rw [hreal z]; exact hge2
  rcases S.extract_two_at htok2 with
    ⟨τ₁, τ₂, rest, h1z, h2z, h1m, h2m, _, _, hpile_eq, hnd_split⟩
  have hnd_all := hnd_split hinv.credits_nodup
  have hnd_pair : (τ₁.T ++ τ₂.T).Nodup := (List.nodup_append.mp hnd_all).1
  have hsub_R : ∀ c ∈ τ₁.T ++ τ₂.T, c ∈ S.RList z := by
    intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact h1z ▸ hinv.eligible τ₁ h1m c hc1
    · exact h2z ▸ hinv.eligible τ₂ h2m c hc2
  have hlen_R : (τ₁.T ++ τ₂.T).length ≤ (S.RList z).length :=
    nodup_length_le_of_subset hnd_pair hsub_R
  rcases S.neighbor_of_target_bounds hedge with ⟨h2W, hRb⟩
  have hw1 : S.W z ≤ τ₁.p + 4 * τ₁.T.length := h1z ▸ hinv.weight_ok τ₁ h1m
  have hw2 : S.W z ≤ τ₂.p + 4 * τ₂.T.length := h2z ▸ hinv.weight_ok τ₂ h2m
  have hp_le : τ₁.p + τ₂.p ≤ P0 := by have := hinv.pile_le; omega
  rw [List.length_append] at hlen_R
  omega

end IncidenceSystem

end ProductObstruction

-- ============================================================================
-- Section 4: Concrete Instantiation for the 48-Arm Hyperbolic Graph J_48
--            (Baseline L = 128, D = 255 AND Compact Variant L = 100, D = 199)
-- ============================================================================

section Hyperbolic48Instance

/-- Represent arms as `Fin 48` (indices `0..47` corresponding to arms `1..48`) and masks
    as `Fin 48 → Bool` containing arm 48 (index 47) with degree weight ≤ 49. -/
abbrev Arm48 := Fin 48

private def fn48Eq (f g : Fin 48 → Bool) : Bool :=
  (List.finRange 48).all (fun i => f i == g i)

private theorem fn48Eq_iff (f g : Fin 48 → Bool) : fn48Eq f g = true ↔ f = g := by
  unfold fn48Eq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact eq_of_beq (h i (List.mem_finRange i))
  · intro h i _
    rw [h]
    simp

def maskWeight48 (mem : Fin 48 → Bool) : Nat :=
  (((List.finRange 48).filter mem).map (fun i => 48 / (i.val + 1))).sum

structure Mask48 where
  mem : Fin 48 → Bool
  has48 : mem ⟨47, by omega⟩ = true
  weight_le : maskWeight48 mem ≤ 49

instance : DecidableEq Mask48 := fun a b =>
  if h : fn48Eq a.mem b.mem = true then
    isTrue (by
      have heq := (fn48Eq_iff a.mem b.mem).mp h
      cases a; cases b; cases heq; rfl)
  else
    isFalse (fun hab => h ((fn48Eq_iff a.mem b.mem).mpr (by cases hab; rfl)))

/-- Convert `gridCells 48` (pairs in `{1..48}^2`) bijectively to `List (Fin 48 × Fin 48)`. -/
def toFin48Pair (p : Nat × Nat) : Option (Arm48 × Arm48) :=
  if h : 1 ≤ p.1 ∧ p.1 ≤ 48 ∧ 1 ≤ p.2 ∧ p.2 ≤ 48 then
    some (⟨p.1 - 1, by omega⟩, ⟨p.2 - 1, by omega⟩)
  else
    none

def M48 : List (Arm48 × Arm48) :=
  (gridCells 48).filterMap toFin48Pair

private def fromFin48Pair (q : Arm48 × Arm48) : Nat × Nat :=
  (q.1.val + 1, q.2.val + 1)

private theorem toFin48Pair_some_of_mem {p : Nat × Nat} (hp : p ∈ gridCells 48) :
    ∃ q : Arm48 × Arm48, toFin48Pair p = some q ∧ fromFin48Pair q = p := by
  have hm := (mem_gridCells_iff 48 p).mp hp
  have hcond : 1 ≤ p.1 ∧ p.1 ≤ 48 ∧ 1 ≤ p.2 ∧ p.2 ≤ 48 := ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  refine ⟨(⟨p.1 - 1, by omega⟩, ⟨p.2 - 1, by omega⟩), ?_, ?_⟩
  · unfold toFin48Pair; simp [hcond]
  · rcases p with ⟨a, b⟩; simp [fromFin48Pair]; omega

private theorem M48_map_from : M48.map fromFin48Pair = gridCells 48 := by
  unfold M48
  suffices ∀ l : List (Nat × Nat), (∀ p ∈ l, ∃ q, toFin48Pair p = some q ∧ fromFin48Pair q = p) →
      (l.filterMap toFin48Pair).map fromFin48Pair = l by
    exact this (gridCells 48) (fun p hp => toFin48Pair_some_of_mem hp)
  intro l hl
  induction l with
  | nil => simp
  | cons p ps ih =>
    rcases hl p (List.mem_cons_self ..) with ⟨q, hq, hfq⟩
    simp only [List.filterMap_cons, hq, List.map_cons, hfq]
    congr 1
    exact ih (fun x hx => hl x (List.mem_cons_of_mem p hx))

theorem M48_length : M48.length = 198 := by
  have hlen : M48.length = (gridCells 48).length := by
    rw [← M48_map_from, List.length_map]
  rw [hlen, grid48_count]

theorem M48_nodup : M48.Nodup := by
  have hnd : (M48.map fromFin48Pair).Nodup := by rw [M48_map_from]; exact grid48_nodup
  exact nodup_of_map fromFin48Pair hnd

def inMask48Nat (i : Nat) (A : Mask48) : Bool :=
  if h : 1 ≤ i ∧ i ≤ 48 then A.mem ⟨i - 1, by omega⟩ else false

private theorem filter_grid48_eq_sum (P : Nat → Bool)
    (key : Nat × Nat → Nat) (hkey_range : ∀ p ∈ gridCells 48, 1 ≤ key p ∧ key p ≤ 48)
    (hkey_deg : ∀ i, 1 ≤ i → i ≤ 48 →
      ((gridCells 48).filter (fun p => key p == i)).length = 48 / i) :
    ((gridCells 48).filter (fun p => P (key p))).length =
    (((List.range' 1 48).filter P).map (fun i => 48 / i)).sum := by
  have hpart : ∀ (l : List (Nat × Nat)),
      (∀ p ∈ l, 1 ≤ key p ∧ key p ≤ 48) →
      (l.filter (fun p => P (key p))).length =
      (((List.range' 1 48).filter P).map
        (fun i => (l.filter (fun p => key p == i)).length)).sum := by
    intro l hl
    induction l with
    | nil =>
      have hzero : ∀ ks : List Nat, (ks.map (fun _ => (0 : Nat))).sum = 0 := by
        intro ks; induction ks with
        | nil => simp
        | cons _ _ ihk => simp [ihk]
      simp [hzero]
    | cons x xs ih =>
      have hx_rng := hl x (List.mem_cons_self ..)
      have ih' := ih (fun p hp => hl p (List.mem_cons_of_mem x hp))
      have hstep : ∀ (ks : List Nat), ks.Nodup →
          (ks.map (fun i => ((x :: xs).filter (fun p => key p == i)).length)).sum =
          (if key x ∈ ks then 1 else 0) +
          (ks.map (fun i => (xs.filter (fun p => key p == i)).length)).sum := by
        intro ks hnd
        induction ks with
        | nil => simp
        | cons k rest ihk =>
          have hnd' := List.nodup_cons.mp hnd
          have hrec := ihk hnd'.2
          rw [List.map_cons, List.sum_cons, hrec, List.map_cons, List.sum_cons]
          by_cases hkx : key x = k
          · have hhead : ((x :: xs).filter (fun p => key p == k)).length =
                (xs.filter (fun p => key p == k)).length + 1 := by
              rw [List.filter_cons, beq_iff_eq.mpr hkx]; simp
            rw [hhead]
            simp [hkx, hnd'.1]
            omega
          · have hhead : ((x :: xs).filter (fun p => key p == k)).length =
                (xs.filter (fun p => key p == k)).length := by
              rw [List.filter_cons, beq_false_of_ne hkx]; simp
            rw [hhead]
            simp [hkx]
            omega
      have hnd_filt : ((List.range' 1 48).filter P).Nodup := (List.nodup_range').filter P
      rw [hstep _ hnd_filt]
      have hmem : key x ∈ (List.range' 1 48).filter P ↔ P (key x) = true := by
        rw [List.mem_filter, mem_range'_1_iff]
        exact ⟨fun h => h.2, fun h => ⟨hx_rng, h⟩⟩
      by_cases hPx : P (key x) = true
      · have hmem' : key x ∈ (List.range' 1 48).filter P := hmem.mpr hPx
        simp [hPx, hmem', ih']; omega
      · have hnot' : key x ∉ (List.range' 1 48).filter P := fun hm => hPx (hmem.mp hm)
        have hfalse : P (key x) = false := Bool.eq_false_iff.mpr hPx
        simp [hfalse, hnot', ih']
  rw [hpart (gridCells 48) hkey_range]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_rng := (mem_range'_1_iff 48 i).mp (List.mem_filter.mp hi).1
  exact hkey_deg i hi_rng.1 hi_rng.2

private theorem mask48_sum_eq (A : Mask48) :
    (((List.range' 1 48).filter (fun i => inMask48Nat i A)).map (fun i => 48 / i)).sum =
    maskWeight48 A.mem := by
  unfold maskWeight48
  have hmap : List.range' 1 48 = (List.finRange 48).map (fun i : Fin 48 => i.val + 1) := by
    decide
  rw [hmap, List.filter_map, List.map_map]
  have hcomp : ((fun i => inMask48Nat i A) ∘ fun i : Fin 48 => i.val + 1) = A.mem := by
    funext i
    simp only [Function.comp_apply, inMask48Nat]
    have h1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 48 := ⟨by omega, by omega⟩
    simp only [h1, and_self, ↓reduceDIte]
    congr 1
  rw [hcomp]
  rfl

theorem M48_row_cap (A : Mask48) :
    (M48.filter (fun p => A.mem p.1)).length ≤ 49 := by
  have hfilt_eq : M48.filter (fun p => A.mem p.1) =
      M48.filter ((fun p => inMask48Nat p.1 A) ∘ fromFin48Pair) := by
    apply List.filter_congr
    intro q _
    simp only [Function.comp_apply, fromFin48Pair, inMask48Nat]
    have h1 : 1 ≤ q.1.val + 1 ∧ q.1.val + 1 ≤ 48 := ⟨by omega, by omega⟩
    simp only [h1, and_self, ↓reduceDIte]
    have hfin : (⟨q.1.val + 1 - 1, by omega⟩ : Fin 48) = q.1 := Fin.ext (by simp)
    rw [hfin]
  have heq : (M48.filter (fun p => A.mem p.1)).length =
      ((gridCells 48).filter (fun p => inMask48Nat p.1 A)).length := by
    rw [hfilt_eq, ← M48_map_from, List.filter_map, List.length_map]
  rw [heq, filter_grid48_eq_sum (fun i => inMask48Nat i A) Prod.fst
    (fun p hp => by have h := (mem_gridCells_iff 48 p).mp hp; exact ⟨h.1, h.2.1⟩)
    (fun i h1 h2 => gridCells_row_degree 48 i h1 h2), mask48_sum_eq A]
  exact A.weight_le

theorem M48_col_cap (A : Mask48) :
    (M48.filter (fun p => A.mem p.2)).length ≤ 49 := by
  have hfilt_eq : M48.filter (fun p => A.mem p.2) =
      M48.filter ((fun p => inMask48Nat p.2 A) ∘ fromFin48Pair) := by
    apply List.filter_congr
    intro q _
    simp only [Function.comp_apply, fromFin48Pair, inMask48Nat]
    have h1 : 1 ≤ q.2.val + 1 ∧ q.2.val + 1 ≤ 48 := ⟨by omega, by omega⟩
    simp only [h1, and_self, ↓reduceDIte]
    have hfin : (⟨q.2.val + 1 - 1, by omega⟩ : Fin 48) = q.2 := Fin.ext (by simp)
    rw [hfin]
  have heq : (M48.filter (fun p => A.mem p.2)).length =
      ((gridCells 48).filter (fun p => inMask48Nat p.2 A)).length := by
    rw [hfilt_eq, ← M48_map_from, List.filter_map, List.length_map]
  rw [heq, filter_grid48_eq_sum (fun i => inMask48Nat i A) Prod.snd
    (fun p hp => by have h := (mem_gridCells_iff 48 p).mp hp; exact ⟨h.2.2.1, h.2.2.2.1⟩)
    (fun j h1 h2 => gridCells_col_degree 48 j h1 h2), mask48_sum_eq A]
  exact A.weight_le

/-- The exact 48-arm baseline incidence system (Arm = Fin 48, L = 128, D = 255). -/
def Sys48_Base : IncidenceSystem where
  Arm := Arm48
  Mask := Mask48
  L := 128
  hL := by omega
  b := 49
  inMask := fun i A => A.mem i
  M := M48
  M_nodup := M48_nodup
  row_cap := M48_row_cap
  col_cap := M48_col_cap
  grid_small := by rw [M48_length]; exact baseline_grid_slack

private theorem le_sq_pow2_of_ge4 {k : Nat} (hk : 4 ≤ k) : 198 ≤ (2 ^ k) ^ 2 := by
  have h1 : 198 ≤ (2 ^ 4) ^ 2 := by decide
  have h2 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h3 : (2 ^ 4) ^ 2 ≤ (2 ^ k) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul h2 h2
  exact Nat.le_trans h1 h3

private theorem two_pow_two_mul (k : Nat) : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by
  rw [Nat.mul_comm, Nat.pow_mul]

/-- Exact-budget (Q^2 = (2^255)^2) unsolvability on J_48 □ J_48 at target (s, s). -/
theorem square48_base_exact_budget_loses :
    (Sys48_Base.initTokens ((2 ^ 255) ^ 2 - 198)).length = (2 ^ 255) ^ 2 ∧
    ¬ Sys48_Base.Solvable (Sys48_Base.initConfig ((2 ^ 255) ^ 2 - 198)) (.s, .s) := by
  have hD : Sys48_Base.D = 255 := rfl
  have hbig : 198 ≤ (2 ^ 255) ^ 2 := le_sq_pow2_of_ge4 (by decide)
  refine ⟨?_, ?_⟩
  · rw [Sys48_Base.initConfig_total_pebbles, show Sys48_Base.M.length = 198 from M48_length]
  · apply Sys48_Base.product_unsolvable_of_pile_lt
    rw [two_pow_two_mul, hD]
    have hb : Sys48_Base.b = 49 := rfl
    rw [hb]
    generalize ((2 ^ 255) ^ 2 : Nat) = P at hbig ⊢
    omega

/-- One-extra-pebble (Q^2 + 1 = (2^255)^2 + 1) unsolvability on J_48 □ J_48 at target (s, s),
    yielding π(J_48 □ J_48, (s, s)) ≥ (2^255)^2 + 2. -/
theorem square48_base_plus_one_loses :
    (Sys48_Base.initTokens ((2 ^ 255) ^ 2 - 197)).length = (2 ^ 255) ^ 2 + 1 ∧
    ¬ Sys48_Base.Solvable (Sys48_Base.initConfig ((2 ^ 255) ^ 2 - 197)) (.s, .s) := by
  have hD : Sys48_Base.D = 255 := rfl
  have hbig : 198 ≤ (2 ^ 255) ^ 2 := le_sq_pow2_of_ge4 (by decide)
  refine ⟨?_, ?_⟩
  · rw [Sys48_Base.initConfig_total_pebbles, show Sys48_Base.M.length = 198 from M48_length]
  · apply Sys48_Base.product_unsolvable_of_pile_lt
    rw [two_pow_two_mul, hD]
    have hb : Sys48_Base.b = 49 := rfl
    rw [hb]
    generalize ((2 ^ 255) ^ 2 : Nat) = P at hbig ⊢
    omega

/-- Compact Variant (L = 100, D = 199): unsolvability at Q^2 + 1 = (2^199)^2 + 1. -/
def Sys48_Compact : IncidenceSystem where
  Arm := Arm48
  Mask := Mask48
  L := 100
  hL := by omega
  b := 49
  inMask := fun i A => A.mem i
  M := M48
  M_nodup := M48_nodup
  row_cap := M48_row_cap
  col_cap := M48_col_cap
  grid_small := by rw [M48_length]; exact compact_100_valid.2.1

theorem square48_compact_plus_one_loses :
    (Sys48_Compact.initTokens ((2 ^ 199) ^ 2 - 197)).length = (2 ^ 199) ^ 2 + 1 ∧
    ¬ Sys48_Compact.Solvable (Sys48_Compact.initConfig ((2 ^ 199) ^ 2 - 197)) (.s, .s) := by
  have hD : Sys48_Compact.D = 199 := rfl
  have hbig : 198 ≤ (2 ^ 199) ^ 2 := le_sq_pow2_of_ge4 (by decide)
  refine ⟨?_, ?_⟩
  · rw [Sys48_Compact.initConfig_total_pebbles, show Sys48_Compact.M.length = 198 from M48_length]
  · apply Sys48_Compact.product_unsolvable_of_pile_lt
    rw [two_pow_two_mul, hD]
    have hb : Sys48_Compact.b = 49 := rfl
    rw [hb]
    generalize ((2 ^ 199) ^ 2 : Nat) = P at hbig ⊢
    omega

end Hyperbolic48Instance

-- ============================================================================
-- Section 5: Path-Pushing Floor Identity (exact integer equality)
-- ============================================================================

section PathPushing

/-- Greedy forward push on a path represented by vertex counts `[c₀, c₁, ..., c_b]`. -/
def pathPushEnd : List Nat → Nat
  | [] => 0
  | [c] => c
  | c₀ :: c₁ :: rest => pathPushEnd ((c₁ + c₀ / 2) :: rest)

def pathWeightedSum : List Nat → Nat
  | [] => 0
  | c :: rest => c + 2 * pathWeightedSum rest

theorem pathPushEnd_eq_div_pow (cs : List Nat) (hne : cs ≠ []) :
    pathPushEnd cs = pathWeightedSum cs / 2 ^ (cs.length - 1) := by
  match cs with
  | [] => exact False.elim (hne rfl)
  | [c] => simp [pathPushEnd, pathWeightedSum]
  | c₀ :: c₁ :: tail =>
    simp only [pathPushEnd, List.length_cons, Nat.add_sub_cancel]
    have ih := pathPushEnd_eq_div_pow ((c₁ + c₀ / 2) :: tail) (by simp)
    rw [ih]
    simp only [List.length_cons, Nat.add_sub_cancel, pathWeightedSum]
    have hdiv : (c₀ + 2 * (c₁ + 2 * pathWeightedSum tail)) / 2 =
        c₁ + c₀ / 2 + 2 * pathWeightedSum tail := by
      omega
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ tail.length) 2, ← Nat.div_div_eq_div_mul, hdiv]
termination_by cs.length

end PathPushing

-- ============================================================================
-- Section 6: Complete Factor Pebbling Theory
-- ============================================================================

section FactorTheory

/-- Helper: complete `Nodup` enumeration of `Fin k → Bool` of length `2 ^ k`
    (symbolic existence proof; never evaluated at runtime for large `k`). -/
private def extBool {k : Nat} (b : Bool) (f : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then f ⟨i.val, h⟩ else b

private theorem extBool_inj {k : Nat} (b : Bool) (f₁ f₂ : Fin k → Bool)
    (h : extBool b f₁ = extBool b f₂) : f₁ = f₂ := by
  funext i
  have hi := congrFun h ⟨i.val, by omega⟩
  simp only [extBool, i.isLt, ↓reduceDIte] at hi
  exact hi

private theorem extBool_false_ne_true {k : Nat} (f₁ f₂ : Fin k → Bool) :
    extBool false f₁ ≠ extBool true f₂ := by
  intro h
  have hk := congrFun h ⟨k, Nat.lt_succ_self k⟩
  simp [extBool] at hk

theorem exists_allBoolFns : ∀ k : Nat,
    ∃ l : List (Fin k → Bool), l.Nodup ∧ (∀ f, f ∈ l) ∧ l.length = 2 ^ k
  | 0 =>
    ⟨[fun i => Fin.elim0 i], nodup_singleton' _,
      fun f => by
        rw [List.mem_singleton]
        funext i; exact Fin.elim0 i,
      by simp⟩
  | k + 1 => by
    rcases exists_allBoolFns k with ⟨l, hnd, hmem, hlen⟩
    let l0 := l.map (extBool false)
    let l1 := l.map (extBool true)
    refine ⟨l0 ++ l1,
      nodup_append_of_disjoint
        (nodup_map_inj (extBool_inj false) hnd)
        (nodup_map_inj (extBool_inj true) hnd)
        (fun x hx0 hx1 => by
          rcases List.mem_map.mp hx0 with ⟨f₁, _, rfl⟩
          rcases List.mem_map.mp hx1 with ⟨f₂, _, heq⟩
          exact extBool_false_ne_true f₁ f₂ heq.symm),
      fun g => by
        let f : Fin k → Bool := fun i => g ⟨i.val, by omega⟩
        have hrec : g = extBool (g ⟨k, Nat.lt_succ_self k⟩) f := by
          funext i
          unfold extBool
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte, f]
          · simp only [hi, ↓reduceDIte]
            have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; simp; omega)
            rw [hik]
        rw [hrec]
        cases hb : g ⟨k, Nat.lt_succ_self k⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨f, hmem f, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨f, hmem f, rfl⟩),
      by
        simp only [l0, l1, List.length_append, List.length_map, hlen, Nat.pow_succ]
        omega⟩

/-- Full weighted-incidence factor system (adds finite arm/mask enumerations,
    common arm, unweighted half-coverage, and the size inequality `N^2 < 2^(L-1)`). -/
structure FactorSystem extends IncidenceSystem where
  topArm : Arm
  arms : List Arm
  arms_nodup : arms.Nodup
  arms_complete : ∀ i : Arm, i ∈ arms
  masks : List Mask
  masks_nodup : masks.Nodup
  masks_complete : ∀ A : Mask, A ∈ masks
  top_in_all : ∀ A : Mask, inMask topArm A = true
  half_cover : ∀ (S : List Arm), S.Nodup →
    ∃ A : Mask, S.length ≤ 2 * (S.filter (fun i => inMask i A)).length
  hL3 : 3 ≤ L
  N_sq_lt : (2 + (L - 1) * (arms.length + masks.length)) ^ 2 < 2 ^ (L - 1)

namespace FactorSystem

variable (F : FactorSystem)

def N : Nat := 2 + (F.L - 1) * (F.arms.length + F.masks.length)

theorem jEdge_symm {u w : F.JVert} (h : F.JEdge u w) : F.JEdge w u := by
  rcases h with ⟨hne, hlv⟩ | hr | hr
  · exact Or.inl ⟨hne.symm, hlv.symm⟩
  · exact Or.inr (Or.inr hr)
  · exact Or.inr (Or.inl hr)

/-- Every individual arm belongs to some mask (by half-coverage on `[i]`). -/
theorem arm_has_mask (i : F.Arm) : ∃ A : F.Mask, F.inMask i A = true := by
  rcases F.half_cover [i] (nodup_singleton' i) with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  cases h : F.inMask i A
  · simp [h] at hA
  · rfl

/-- At least one mask exists (by half-coverage on `[]`). -/
theorem exists_mask : Nonempty F.Mask := by
  rcases F.half_cover [] List.nodup_nil with ⟨A, _⟩
  exact ⟨A⟩

/-- Complete `Nodup` enumeration of `V(J(F))` of exact order `F.N`. -/
def lowerVerts : List F.JVert :=
  (List.range' 1 (F.L - 1)).attach.flatMap fun ⟨j, hj⟩ =>
    let hr := (mem_range'_1_iff (F.L - 1) j).mp hj
    F.arms.map fun i => .v i j hr.1 hr.2

def upperVerts : List F.JVert :=
  (List.range' F.L (F.L - 1)).attach.flatMap fun ⟨j, hj⟩ =>
    have hr : F.L ≤ j ∧ j ≤ F.D - 1 := by
      rcases List.mem_range'.mp hj with ⟨r, hr, rfl⟩
      unfold IncidenceSystem.D; have := F.hL; omega
    F.masks.map fun A => .a A j hr.1 hr.2

def allVerts : List F.JVert :=
  [.x] ++ F.lowerVerts ++ F.upperVerts ++ [.s]

theorem lowerVerts_nodup : F.lowerVerts.Nodup := by
  unfold lowerVerts
  apply nodup_flatMap_disjoint
  · exact nodup_of_map Subtype.val (by simp [List.nodup_range'])
  · intro ⟨j, hj⟩ _
    exact nodup_map_inj (fun i₁ i₂ h => by injection h) F.arms_nodup
  · intro ⟨j₁, h₁⟩ _ ⟨j₂, h₂⟩ _ hne u hu1 hu2
    rcases List.mem_map.mp hu1 with ⟨i₁, _, rfl⟩
    rcases List.mem_map.mp hu2 with ⟨i₂, _, heq⟩
    injection heq with _ hj_eq
    exact hne (Subtype.ext hj_eq.symm)

theorem upperVerts_nodup : F.upperVerts.Nodup := by
  unfold upperVerts
  apply nodup_flatMap_disjoint
  · exact nodup_of_map Subtype.val (by simp [List.nodup_range'])
  · intro ⟨j, hj⟩ _
    exact nodup_map_inj (fun A₁ A₂ h => by injection h) F.masks_nodup
  · intro ⟨j₁, h₁⟩ _ ⟨j₂, h₂⟩ _ hne u hu1 hu2
    rcases List.mem_map.mp hu1 with ⟨A₁, _, rfl⟩
    rcases List.mem_map.mp hu2 with ⟨A₂, _, heq⟩
    injection heq with _ hj_eq
    exact hne (Subtype.ext hj_eq.symm)

theorem allVerts_nodup : F.allVerts.Nodup := by
  unfold allVerts
  have h1 : (([IncidenceSystem.JVert.x] : List F.JVert) ++ F.lowerVerts).Nodup :=
    nodup_append_of_disjoint (nodup_singleton' (IncidenceSystem.JVert.x : F.JVert)) F.lowerVerts_nodup (fun u hu1 hu2 => by
      rw [List.mem_singleton.mp hu1] at hu2
      unfold lowerVerts at hu2
      rcases List.mem_flatMap.mp hu2 with ⟨⟨j, hj⟩, _, hm⟩
      rcases List.mem_map.mp hm with ⟨i, _, heq⟩
      cases heq)
  have h2 : (([IncidenceSystem.JVert.x] : List F.JVert) ++ F.lowerVerts ++ F.upperVerts).Nodup :=
    nodup_append_of_disjoint h1 F.upperVerts_nodup (fun u hu1 hu2 => by
      unfold upperVerts at hu2
      rcases List.mem_flatMap.mp hu2 with ⟨⟨j, hj⟩, _, hm⟩
      rcases List.mem_map.mp hm with ⟨A, _, rfl⟩
      rcases List.mem_append.mp hu1 with hux | hul
      · have := List.mem_singleton.mp hux; cases this
      · unfold lowerVerts at hul
        rcases List.mem_flatMap.mp hul with ⟨⟨j', hj'⟩, _, hm'⟩
        rcases List.mem_map.mp hm' with ⟨i, _, heq⟩
        cases heq)
  exact nodup_append_of_disjoint h2 (nodup_singleton' (IncidenceSystem.JVert.s : F.JVert)) (fun u hu1 hu2 => by
    rw [List.mem_singleton.mp hu2] at hu1
    rcases List.mem_append.mp hu1 with hu12 | huu
    · rcases List.mem_append.mp hu12 with hux | hul
      · have := List.mem_singleton.mp hux; cases this
      · unfold lowerVerts at hul
        rcases List.mem_flatMap.mp hul with ⟨⟨j', hj'⟩, _, hm'⟩
        rcases List.mem_map.mp hm' with ⟨i, _, heq⟩
        cases heq
    · unfold upperVerts at huu
      rcases List.mem_flatMap.mp huu with ⟨⟨j', hj'⟩, _, hm'⟩
      rcases List.mem_map.mp hm' with ⟨A, _, heq⟩
      cases heq)

theorem allVerts_complete (u : F.JVert) : u ∈ F.allVerts := by
  unfold allVerts
  cases u with
  | x => simp
  | s => simp
  | v i j hj1 hj2 =>
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    unfold lowerVerts
    have hj : j ∈ List.range' 1 (F.L - 1) := (mem_range'_1_iff (F.L - 1) j).mpr ⟨hj1, hj2⟩
    exact List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_attach _ _,
      List.mem_map.mpr ⟨i, F.arms_complete i, rfl⟩⟩
  | a A j hj1 hj2 =>
    apply List.mem_append_left
    apply List.mem_append_right
    unfold upperVerts
    have hj : j ∈ List.range' F.L (F.L - 1) := by
      rw [List.mem_range']
      refine ⟨j - F.L, ?_, ?_⟩ <;> (unfold IncidenceSystem.D at hj2; have := F.hL; omega)
    exact List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_attach _ _,
      List.mem_map.mpr ⟨A, F.masks_complete A, rfl⟩⟩

theorem allVerts_length : F.allVerts.length = F.N := by
  unfold allVerts lowerVerts upperVerts N
  simp only [List.length_append, List.length_singleton, length_flatMap_eq_sum]
  have hsum_const : ∀ {α : Type} (l : List α) (c : Nat),
      (l.map (fun _ => c)).sum = l.length * c := by
    intro α l c
    induction l with
    | nil => simp
    | cons _ t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have h1 : ((List.range' 1 (F.L - 1)).attach.map
      (fun x => (F.arms.map fun i =>
        IncidenceSystem.JVert.v i x.val
          ((mem_range'_1_iff (F.L - 1) x.val).mp x.property).1
          ((mem_range'_1_iff (F.L - 1) x.val).mp x.property).2).length)).sum =
      (F.L - 1) * F.arms.length := by
    have hcongr : List.map (fun x : { x // x ∈ List.range' 1 (F.L - 1) } =>
        (F.arms.map fun i =>
          IncidenceSystem.JVert.v i x.val
            ((mem_range'_1_iff (F.L - 1) x.val).mp x.property).1
            ((mem_range'_1_iff (F.L - 1) x.val).mp x.property).2).length)
        (List.range' 1 (F.L - 1)).attach =
        (List.range' 1 (F.L - 1)).attach.map (fun _ => F.arms.length) := by
      apply List.map_congr_left
      intro _ _; simp
    rw [hcongr, hsum_const, List.length_attach, List.length_range']
  have h2 : ((List.range' F.L (F.L - 1)).attach.map
      (fun x => (F.masks.map fun A =>
        IncidenceSystem.JVert.a A x.val
          (by rcases List.mem_range'.mp x.property with ⟨r, hr, hxval⟩; have := F.hL; omega)
          (by rcases List.mem_range'.mp x.property with ⟨r, hr, hxval⟩; unfold IncidenceSystem.D; have := F.hL; omega)).length)).sum =
      (F.L - 1) * F.masks.length := by
    have hcongr : List.map (fun x : { x // x ∈ List.range' F.L (F.L - 1) } =>
        (F.masks.map fun A =>
          IncidenceSystem.JVert.a A x.val
            (by rcases List.mem_range'.mp x.property with ⟨r, hr, hxval⟩; have := F.hL; omega)
            (by rcases List.mem_range'.mp x.property with ⟨r, hr, hxval⟩; unfold IncidenceSystem.D; have := F.hL; omega)).length)
        (List.range' F.L (F.L - 1)).attach =
        (List.range' F.L (F.L - 1)).attach.map (fun _ => F.masks.length) := by
      apply List.map_congr_left
      intro _ _; simp
    rw [hcongr, hsum_const, List.length_attach, List.length_range']
  rw [h1, h2, Nat.mul_add]
  omega

theorem N_ge_four : 4 ≤ F.N := by
  unfold N
  have hL := F.hL3
  have ha : 1 ≤ F.arms.length := List.length_pos_of_mem (F.arms_complete F.topArm)
  rcases F.exists_mask with ⟨A⟩
  have hm : 1 ≤ F.masks.length := List.length_pos_of_mem (F.masks_complete A)
  have hmul : 2 * 2 ≤ (F.L - 1) * (F.arms.length + F.masks.length) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem N_derived_bounds :
    F.N ^ 2 < 2 ^ (F.L - 1) ∧
    F.N ≤ 2 ^ (F.L - 1) - 1 ∧
    4 * F.N + 4 < 2 ^ F.D := by
  have hsq : F.N ^ 2 < 2 ^ (F.L - 1) := F.N_sq_lt
  have hN4 : 4 ≤ F.N := F.N_ge_four
  have hN_lt_sq : F.N + 1 ≤ F.N ^ 2 := by
    rw [Nat.pow_two]
    have : 4 * F.N ≤ F.N * F.N := Nat.mul_le_mul_right F.N hN4
    omega
  have hD : F.D = (F.L - 1) + (F.L - 1) + 1 := by unfold IncidenceSystem.D; have := F.hL3; omega
  have hpowD : 2 ^ F.D = 2 * (2 ^ (F.L - 1)) ^ 2 := by
    rw [hD, Nat.pow_succ, Nat.pow_add, Nat.pow_two, Nat.mul_comm _ 2]
  have hpow_ge : 16 ≤ 2 ^ (F.L - 1) := by
    have : 4 * 4 ≤ F.N * F.N := Nat.mul_le_mul hN4 hN4
    rw [Nat.pow_two] at hsq
    omega
  have hpow_sq : 16 * 2 ^ (F.L - 1) ≤ (2 ^ (F.L - 1)) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ hpow_ge
  refine ⟨hsq, by omega, ?_⟩
  omega

-- ----------------------------------------------------------------------------
-- Connectedness & Simple Geodesic Paths
-- ----------------------------------------------------------------------------

inductive JConnected : F.JVert → F.JVert → Prop where
  | refl (u : F.JVert) : JConnected u u
  | step {u v w : F.JVert} : JConnected u v → F.JEdge v w → JConnected u w

theorem jConnected_symm {u w : F.JVert} (h : F.JConnected u w) : F.JConnected w u := by
  induction h with
  | refl => exact .refl _
  | step _ he ih =>
    have htrans : ∀ {a b c : F.JVert}, F.JConnected a b → F.JConnected b c → F.JConnected a c := by
      intro a b c h1 h2
      induction h2 with
      | refl => exact h1
      | step _ he' ih2 => exact .step ih2 he'
    exact htrans (.step (.refl _) (F.jEdge_symm he)) ih

theorem jConnected_trans {u v w : F.JVert} (h1 : F.JConnected u v) (h2 : F.JConnected v w) :
    F.JConnected u w := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact .step ih he

theorem jConnected_x_to_v (i : F.Arm) (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ F.L - 1) :
    F.JConnected .x (.v i j hj1 hj2) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = 1 + d := ⟨j - 1, by omega⟩
  induction d with
  | zero =>
    exact .step (.refl .x) (Or.inr (Or.inl rfl))
  | succ k ih =>
    have hk1 : 1 ≤ 1 + k := by omega
    have hk2 : 1 + k ≤ F.L - 1 := by omega
    have hprev := ih hk1 hk2
    have hedge : F.JEdge (.v i (1 + k) hk1 hk2) (.v i (1 + (k + 1)) hj1 hj2) :=
      Or.inr (Or.inl ⟨rfl, by omega⟩)
    exact .step hprev hedge

theorem jConnected_x_to_a (A : F.Mask) (j : Nat) (hj1 : F.L ≤ j) (hj2 : j ≤ F.D - 1) :
    F.JConnected .x (.a A j hj1 hj2) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = F.L + d := ⟨j - F.L, by omega⟩
  induction d with
  | zero =>
    have hL1 : 1 ≤ F.L - 1 := by have := F.hL3; omega
    have hv := F.jConnected_x_to_v F.topArm (F.L - 1) hL1 (Nat.le_refl _)
    have hcross : F.JEdge (.v F.topArm (F.L - 1) hL1 (Nat.le_refl _)) (.a A (F.L + 0) hj1 hj2) :=
      Or.inr (Or.inl ⟨rfl, by omega, F.top_in_all A⟩)
    exact .step hv hcross
  | succ k ih =>
    have hk1 : F.L ≤ F.L + k := by omega
    have hk2 : F.L + k ≤ F.D - 1 := by omega
    have hprev := ih hk1 hk2
    have hedge : F.JEdge (.a A (F.L + k) hk1 hk2) (.a A (F.L + (k + 1)) hj1 hj2) :=
      Or.inr (Or.inl ⟨rfl, by omega⟩)
    exact .step hprev hedge

theorem j_connected (u w : F.JVert) : F.JConnected u w := by
  have hx : ∀ z : F.JVert, F.JConnected .x z := by
    intro z
    cases z with
    | x => exact .refl .x
    | v i j hj1 hj2 => exact F.jConnected_x_to_v i j hj1 hj2
    | a A j hj1 hj2 => exact F.jConnected_x_to_a A j hj1 hj2
    | s =>
      rcases F.exists_mask with ⟨A⟩
      have h1 : F.L ≤ F.D - 1 := by unfold IncidenceSystem.D; have := F.hL3; omega
      have ha := F.jConnected_x_to_a A (F.D - 1) h1 (Nat.le_refl _)
      exact .step ha (Or.inr (Or.inl rfl))
  exact F.jConnected_trans (F.jConnected_symm (hx u)) (hx w)

-- ----------------------------------------------------------------------------
-- Unrestricted Ordinary Pebbling on Factor Graph J(F)
-- ----------------------------------------------------------------------------

abbrev FConfig := F.JVert → Nat

def fSingle (v : F.JVert) (k : Nat) : F.FConfig := fun w => if w = v then k else 0
def fAdd (C₁ C₂ : F.FConfig) : F.FConfig := fun w => C₁ w + C₂ w
def fLe (C₁ C₂ : F.FConfig) : Prop := ∀ w, C₁ w ≤ C₂ w

def fMass (C : F.FConfig) : Nat := (F.allVerts.map C).sum

def FPebbleStep (C C' : F.FConfig) : Prop :=
  ∃ u w, F.JEdge u w ∧ 2 ≤ C u ∧
    C' u = C u - 2 ∧
    C' w = C w + 1 ∧
    ∀ z, z ≠ u → z ≠ w → C' z = C z

inductive FReachable : F.FConfig → F.FConfig → Prop where
  | refl (C : F.FConfig) : FReachable C C
  | step {C₁ C₂ C₃ : F.FConfig} : FReachable C₁ C₂ → F.FPebbleStep C₂ C₃ → FReachable C₁ C₃

def FSolvable (C : F.FConfig) (t : F.JVert) : Prop :=
  ∃ C', F.FReachable C C' ∧ 1 ≤ C' t

theorem fReachable_trans {C₁ C₂ C₃ : F.FConfig}
    (h1 : F.FReachable C₁ C₂) (h2 : F.FReachable C₂ C₃) : F.FReachable C₁ C₃ := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact .step ih hs

/-- Disjoint-stock superposition (right addition). -/
theorem fReachable_add_right {C₁ C₂ D₁ : F.FConfig}
    (h : F.FReachable C₁ D₁) : F.FReachable (F.fAdd C₁ C₂) (F.fAdd D₁ C₂) := by
  induction h with
  | refl => exact .refl _
  | step _ hs ih =>
    rcases hs with ⟨u, w, he, hge2, hu, hw, hoth⟩
    refine .step ih ⟨u, w, he, ?_, ?_, ?_, ?_⟩
    · simp only [fAdd]; omega
    · simp only [fAdd, hu]; omega
    · simp only [fAdd, hw]; omega
    · intro z hzu hzw; simp only [fAdd, hoth z hzu hzw]

theorem fReachable_add {C₁ C₂ D₁ D₂ : F.FConfig}
    (h1 : F.FReachable C₁ D₁) (h2 : F.FReachable C₂ D₂) :
    F.FReachable (F.fAdd C₁ C₂) (F.fAdd D₁ D₂) := by
  have hstep1 := F.fReachable_add_right (C₂ := C₂) h1
  have hcomm1 : F.fAdd D₁ C₂ = F.fAdd C₂ D₁ := funext fun z => Nat.add_comm _ _
  have hcomm2 : F.fAdd D₂ D₁ = F.fAdd D₁ D₂ := funext fun z => Nat.add_comm _ _
  have hstep2 := F.fReachable_add_right (C₂ := D₁) h2
  rw [hcomm1] at hstep1
  rw [hcomm2] at hstep2
  exact F.fReachable_trans hstep1 hstep2

theorem fReachable_mono {C C' D : F.FConfig} (hle : F.fLe C C') (hr : F.FReachable C D) :
    ∃ D', F.FReachable C' D' ∧ F.fLe D D' := by
  let diff : F.FConfig := fun z => C' z - C z
  have hdecomp : C' = F.fAdd C diff := funext fun z => by
    simp only [fAdd, diff]; have := hle z; omega
  refine ⟨F.fAdd D diff, hdecomp ▸ F.fReachable_add_right hr, fun z => by simp [fAdd]⟩

theorem fSolvable_mono {C C' : F.FConfig} {t : F.JVert} (hle : F.fLe C C')
    (hsolv : F.FSolvable C t) : F.FSolvable C' t := by
  rcases hsolv with ⟨D, hr, hDt⟩
  rcases F.fReachable_mono hle hr with ⟨D', hr', hle'⟩
  exact ⟨D', hr', Nat.le_trans hDt (hle' t)⟩

/-- Execute `k` pebbling moves along a single edge `u → w`. -/
def edgeTransfer (C : F.FConfig) (u w : F.JVert) (k : Nat) : F.FConfig :=
  fun z => if z = u then C u - 2 * k else if z = w then C w + k else C z

theorem fReachable_edge_moves {u w : F.JVert} (he : F.JEdge u w)
    (C : F.FConfig) (k : Nat) (hk : 2 * k ≤ C u) :
    F.FReachable C (F.edgeTransfer C u w k) := by
  have hne : u ≠ w := F.jEdge_ne he
  induction k with
  | zero =>
    have heq : F.edgeTransfer C u w 0 = C := by
      funext z; unfold edgeTransfer
      by_cases h1 : z = u
      · subst h1; simp
      · by_cases h2 : z = w
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [heq]; exact .refl C
  | succ m ih =>
    have hprev := ih (by omega)
    refine .step hprev ⟨u, w, he, ?_, ?_, ?_, ?_⟩
    · simp only [edgeTransfer, ↓reduceIte]; omega
    · simp only [edgeTransfer, ↓reduceIte]; omega
    · simp only [edgeTransfer, hne.symm, ↓reduceIte]; omega
    · intro z hzu hzw; simp only [edgeTransfer, hzu, hzw, ↓reduceIte]

/-- Simple path predicate on `J(F)`. -/
def IsSimplePath (P : List F.JVert) : Prop :=
  P.Nodup ∧ ∀ (idx : Nat) (h : idx + 1 < P.length), F.JEdge P[idx] P[idx + 1]

/-- Path-pushing identity executed on actual `FReachable` pebbling moves. -/
theorem fReachable_path_push (P : List F.JVert) (hne : P ≠ []) (hp : F.IsSimplePath P)
    (C : F.FConfig) :
    ∃ C', F.FReachable C C' ∧
      pathWeightedSum (P.map C) / 2 ^ (P.length - 1) ≤ C' (P.getLast hne) := by
  have hlen_map : (P.map C).length = P.length := List.length_map C
  have hne_map : P.map C ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  rw [← hlen_map, ← pathPushEnd_eq_div_pow (P.map C) hne_map]
  suffices ∀ (Q : List F.JVert) (hqne : Q ≠ []) (hqp : F.IsSimplePath Q) (C₀ : F.FConfig),
      ∃ C', F.FReachable C₀ C' ∧ pathPushEnd (Q.map C₀) ≤ C' (Q.getLast hqne) by
    exact this P hne hp C
  intro Q
  induction Q with
  | nil => intro hqne; exact False.elim (hqne rfl)
  | cons u rest ih =>
    cases rest with
    | nil =>
      intro _ _ C₀
      exact ⟨C₀, .refl C₀, by simp [pathPushEnd]⟩
    | cons v tail =>
      intro _ hqp C₀
      have he : F.JEdge u v := hqp.2 0 (by simp)
      have hnd := List.nodup_cons.mp hqp.1
      have hne_uv : u ≠ v := F.jEdge_ne he
      have hqp_tail : F.IsSimplePath (v :: tail) :=
        ⟨hnd.2, fun idx hidx => hqp.2 (idx + 1) (by simpa using hidx)⟩
      let k := C₀ u / 2
      have hk : 2 * k ≤ C₀ u := by omega
      let C₁ := F.edgeTransfer C₀ u v k
      have hstep1 : F.FReachable C₀ C₁ := F.fReachable_edge_moves he C₀ k hk
      rcases ih (by simp) hqp_tail C₁ with ⟨C', hstep2, hbound⟩
      have hmap_eq : (v :: tail).map C₁ = (C₀ v + C₀ u / 2) :: tail.map C₀ := by
        simp only [List.map_cons]
        congr 1
        · simp [C₁, edgeTransfer, hne_uv.symm, k]
        · apply List.map_congr_left
          intro z hz
          have hzu : z ≠ u := fun h => hnd.1 (h ▸ List.mem_cons_of_mem v hz)
          have hnd_v := List.nodup_cons.mp hnd.2
          have hzv : z ≠ v := fun h => hnd_v.1 (h ▸ hz)
          simp [C₁, edgeTransfer, hzu, hzv]
      have hpush : pathPushEnd ((u :: v :: tail).map C₀) = pathPushEnd ((v :: tail).map C₁) := by
        simp only [List.map_cons, pathPushEnd, hmap_eq]
      refine ⟨C', F.fReachable_trans hstep1 hstep2, ?_⟩
      rw [hpush]
      exact hbound

-- ----------------------------------------------------------------------------
-- Factor Lower Bound π(J(F), s) ≥ 2^D (pure integer potential)
-- ----------------------------------------------------------------------------

def sPotential (C : F.FConfig) : Nat :=
  (F.allVerts.map (fun v => C v * 2 ^ F.jLevel v)).sum

theorem jEdge_level_step {u w : F.JVert} (h : F.JEdge u w) :
    F.jLevel w ≤ F.jLevel u + 1 := by
  rcases h with ⟨_, hEq⟩ | hr | hr
  · omega
  · have := F.jRising_level hr; omega
  · have := F.jRising_level hr; omega

private theorem list_sum_modify_two {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (u w : α) (hu : u ∈ l) (hw : w ∈ l) (hne : u ≠ w)
    (f f' : α → Nat) (hoth : ∀ z, z ≠ u → z ≠ w → f' z = f z) :
    (l.map f').sum + f u + f w = (l.map f).sum + f' u + f' w := by
  induction l with
  | nil => cases hu
  | cons a xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hau : a = u
    · subst hau
      have hws : w ∈ xs := by
        rcases List.mem_cons.mp hw with rfl | h
        · exact False.elim (hne rfl)
        · exact h
      have hrest : (xs.map f').sum + f w = (xs.map f).sum + f' w := by
        have hnd2 := hnd'.2
        have hnotu : a ∉ xs := hnd'.1
        clear ih hu hw hnd hnd'
        induction xs with
        | nil => cases hws
        | cons b ys ihy =>
          have hbnd := List.nodup_cons.mp hnd2
          simp only [List.map_cons, List.sum_cons]
          by_cases hbw : b = w
          · subst hbw
            have heq_ys : ys.map f' = ys.map f := by
              apply List.map_congr_left
              intro z hz
              exact hoth z (fun h => hnotu (List.mem_cons_of_mem b (h ▸ hz)))
                (fun h => hbnd.1 (h ▸ hz))
            rw [heq_ys]; omega
          · have hwy : w ∈ ys := by
              rcases List.mem_cons.mp hws with rfl | h
              · exact False.elim (hbw rfl)
              · exact h
            have hbu : b ≠ a := fun h => hnotu (h ▸ List.mem_cons_self ..)
            have hfb : f' b = f b := hoth b hbu hbw
            have hrec := ihy hwy hbnd.2 (fun h => hnotu (List.mem_cons_of_mem b h))
            omega
      omega
    · by_cases haw : a = w
      · subst haw
        have hus : u ∈ xs := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact False.elim (hne rfl)
          · exact h
        have hrest : (xs.map f').sum + f u = (xs.map f).sum + f' u := by
          have hnd2 := hnd'.2
          have hnotw : a ∉ xs := hnd'.1
          clear ih hu hw hnd hnd'
          induction xs with
          | nil => cases hus
          | cons b ys ihy =>
            have hbnd := List.nodup_cons.mp hnd2
            simp only [List.map_cons, List.sum_cons]
            by_cases hbu : b = u
            · subst hbu
              have heq_ys : ys.map f' = ys.map f := by
                apply List.map_congr_left
                intro z hz
                exact hoth z (fun h => hbnd.1 (h ▸ hz))
                  (fun h => hnotw (List.mem_cons_of_mem b (h ▸ hz)))
              rw [heq_ys]; omega
            · have huy : u ∈ ys := by
                rcases List.mem_cons.mp hus with rfl | h
                · exact False.elim (hbu rfl)
                · exact h
              have hbw : b ≠ a := fun h => hnotw (h ▸ List.mem_cons_self ..)
              have hfb : f' b = f b := hoth b hbu hbw
              have hrec := ihy huy hbnd.2 (fun h => hnotw (List.mem_cons_of_mem b h))
              omega
        omega
      · have hus : u ∈ xs := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact False.elim (hau rfl)
          · exact h
        have hws : w ∈ xs := by
          rcases List.mem_cons.mp hw with rfl | h
          · exact False.elim (haw rfl)
          · exact h
        have hfa : f' a = f a := hoth a hau haw
        have hrec := ih hnd'.2 hus hws
        omega

theorem sPotential_step_le {C C' : F.FConfig} (hstep : F.FPebbleStep C C') :
    F.sPotential C' ≤ F.sPotential C := by
  rcases hstep with ⟨u, w, he, hge2, hu, hw, hoth⟩
  have hne : u ≠ w := F.jEdge_ne he
  have hlv : F.jLevel w ≤ F.jLevel u + 1 := F.jEdge_level_step he
  have hpow : 2 ^ F.jLevel w ≤ 2 * 2 ^ F.jLevel u := by
    calc
      2 ^ F.jLevel w ≤ 2 ^ (F.jLevel u + 1) := Nat.pow_le_pow_right (by omega) hlv
      _ = 2 * 2 ^ F.jLevel u := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsum := list_sum_modify_two F.allVerts F.allVerts_nodup u w
    (F.allVerts_complete u) (F.allVerts_complete w) hne
    (fun v => C v * 2 ^ F.jLevel v) (fun v => C' v * 2 ^ F.jLevel v)
    (fun z hzu hzw => by simp [hoth z hzu hzw])
  have hu_mul : C' u * 2 ^ F.jLevel u + 2 * 2 ^ F.jLevel u = C u * 2 ^ F.jLevel u := by
    rw [hu, ← Nat.add_mul, Nat.sub_add_cancel hge2]
  have hw_mul : C' w * 2 ^ F.jLevel w = C w * 2 ^ F.jLevel w + 2 ^ F.jLevel w := by
    rw [hw, Nat.add_mul, Nat.one_mul]
  unfold sPotential
  omega

theorem sPotential_reachable_le {C C' : F.FConfig} (hr : F.FReachable C C') :
    F.sPotential C' ≤ F.sPotential C := by
  induction hr with
  | refl => exact Nat.le_refl _
  | step _ hs ih => exact Nat.le_trans (F.sPotential_step_le hs) ih

theorem fMass_single (v : F.JVert) (k : Nat) : F.fMass (F.fSingle v k) = k := by
  unfold fMass
  have hsum : ∀ (l : List F.JVert), l.Nodup → v ∈ l → (l.map (F.fSingle v k)).sum = k := by
    intro l hnd hv
    induction l with
    | nil => cases hv
    | cons a xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hav : a = v
      · subst hav
        have hzero : (xs.map (F.fSingle a k)).sum = 0 := by
          have hne_all : ∀ z ∈ xs, F.fSingle a k z = 0 := fun z hz => by
            have hza : z ≠ a := fun h => hnd'.1 (h ▸ hz)
            simp [fSingle, hza]
          clear ih hv hnd hnd'
          induction xs with
          | nil => simp
          | cons b ys ihy =>
            simp only [List.map_cons, List.sum_cons, hne_all b (List.mem_cons_self ..), Nat.zero_add]
            exact ihy (fun z hz => hne_all z (List.mem_cons_of_mem b hz))
        simp [fSingle, hzero]
      · have hvs : v ∈ xs := by
          rcases List.mem_cons.mp hv with rfl | h
          · exact False.elim (hav rfl)
          · exact h
        simp [fSingle, hav, ih hnd'.2 hvs]
  exact hsum F.allVerts F.allVerts_nodup (F.allVerts_complete v)

/-- Lower bound `π(J(F), s) ≥ 2 ^ D`. -/
theorem factor_lower_bound_s :
    F.fMass (F.fSingle .x (2 ^ F.D - 1)) = 2 ^ F.D - 1 ∧
    ¬ F.FSolvable (F.fSingle .x (2 ^ F.D - 1)) .s := by
  refine ⟨F.fMass_single .x _, ?_⟩
  intro ⟨C', hr, hs⟩
  have hpot := F.sPotential_reachable_le hr
  have hpot0 : F.sPotential (F.fSingle .x (2 ^ F.D - 1)) = 2 ^ F.D - 1 := by
    unfold sPotential
    have hcongr : F.allVerts.map (fun v => F.fSingle .x (2 ^ F.D - 1) v * 2 ^ F.jLevel v) =
        F.allVerts.map (F.fSingle .x (2 ^ F.D - 1)) := by
      apply List.map_congr_left
      intro v _
      by_cases hvx : v = .x
      · subst hvx; simp [fSingle, IncidenceSystem.jLevel]
      · simp [fSingle, hvx]
    rw [hcongr]
    exact F.fMass_single .x (2 ^ F.D - 1)
  have hs_le : C' .s * 2 ^ F.D ≤ F.sPotential C' := by
    unfold sPotential
    have hmem : C' .s * 2 ^ F.D ∈ F.allVerts.map (fun v => C' v * 2 ^ F.jLevel v) :=
      List.mem_map.mpr ⟨.s, F.allVerts_complete .s, rfl⟩
    have hle_sum : ∀ {x : Nat} {l : List Nat}, x ∈ l → x ≤ l.sum := by
      intro x l hx
      induction l with
      | nil => cases hx
      | cons a t ih =>
        simp only [List.sum_cons]
        rcases List.mem_cons.mp hx with rfl | ht
        · omega
        · have := ih ht; omega
    exact hle_sum hmem
  have hmul : 2 ^ F.D ≤ C' .s * 2 ^ F.D := by
    calc 2 ^ F.D = 1 * 2 ^ F.D := (Nat.one_mul _).symm
      _ ≤ C' .s * 2 ^ F.D := Nat.mul_le_mul_right _ hs
  have hpos : 1 ≤ 2 ^ F.D := Nat.one_le_two_pow
  omega

-- ----------------------------------------------------------------------------
-- Section 6B: Geodesics, Level Projection, Interior and Pole Targets, and General Criterion
-- ----------------------------------------------------------------------------

/-- Finite sum `∑_{r = 0}^{n - 1} f r`. -/
def finSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ r, r < n → f r = g r) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih (fun r hr => h r (by omega)), h k (by omega)]

theorem finSum_le {n : Nat} {f g : Nat → Nat} (h : ∀ r, r < n → f r ≤ g r) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h k (by omega)
    omega

theorem finSum_add (n : Nat) (f g : Nat → Nat) :
    finSum n (fun r => f r + g r) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih]; omega

theorem finSum_mul_left (c n : Nat) (f : Nat → Nat) :
    c * finSum n f = finSum n (fun r => c * f r) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, Nat.mul_add, ih]

theorem finSum_succ_shift (n : Nat) (f : Nat → Nat) :
    finSum (n + 1) f = f 0 + finSum n (fun r => f (r + 1)) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    change finSum (k + 1) f + f (k + 1) = f 0 + (finSum k (fun r => f (r + 1)) + f (k + 1))
    rw [ih]; omega

theorem finSum_split (a b : Nat) (f : Nat → Nat) :
    finSum (a + b) f = finSum a f + finSum b (fun r => f (a + r)) := by
  induction b with
  | zero => simp [finSum]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [finSum, ih]
    omega

theorem finSum_single_le {n j : Nat} (hj : j < n) (f : Nat → Nat) :
    f j ≤ finSum n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    by_cases hjk : j = k
    · subst hjk; omega
    · have := ih (by omega); omega

theorem finSum_eq_sum_range (n : Nat) (f : Nat → Nat) :
    finSum n f = ((List.range n).map f).sum := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp only [finSum, ih]

theorem finSum_rev (m : Nat) (f : Nat → Nat) :
    finSum m (fun r => f (m - 1 - r)) = finSum m f := by
  induction m generalizing f with
  | zero => simp [finSum]
  | succ s ihs =>
    rw [finSum_succ_shift]
    simp only [finSum, Nat.add_sub_cancel, Nat.sub_zero]
    have hcongr : finSum s (fun r => f (s - (r + 1))) = finSum s (fun r => f (s - 1 - r)) := by
      apply finSum_congr; intro r _; congr 1; omega
    rw [hcongr, ihs f]; omega

theorem finSum_delta (n d c : Nat) (hd : d < n) :
    finSum n (fun j => if j = d then c else 0) = c := by
  induction n with
  | zero => omega
  | succ m ihm =>
    simp only [finSum]
    by_cases hdm : d = m
    · subst hdm
      have hzero : finSum d (fun j => if j = d then c else 0) = 0 := by
        have hle : finSum d (fun j => if j = d then c else 0) ≤ finSum d (fun _ => 0) :=
          finSum_le (fun j hj => by
            have hne : j ≠ d := by omega
            simp only [hne, ↓reduceIte, Nat.le_refl])
        have h0 : ∀ t : Nat, finSum t (fun _ => 0) = 0 := by
          intro t; induction t with
          | zero => rfl
          | succ s ihs => simp [finSum, ihs]
        have := h0 d
        omega
      simp [hzero]
    · have hmd : m ≠ d := Ne.symm hdm
      simp only [hmd, ↓reduceIte, Nat.add_zero]
      exact ihm (by omega)

theorem sum_nodup_eq {α : Type} [DecidableEq α] (f : α → Nat) {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    (l₁.map f).sum = (l₂.map f).sum := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons a _ => have := (hiff a).mpr (List.mem_cons_self ..); cases this
  | cons a t iht =>
    have h1' := List.nodup_cons.mp h1
    have ha2 : a ∈ l₂ := (hiff a).mp (List.mem_cons_self ..)
    have herase : (l₂.map f).sum = f a + ((l₂.erase a).map f).sum := by
      clear iht hiff h1 h1'
      induction l₂ with
      | nil => cases ha2
      | cons b ys ihy =>
        have hbnd := List.nodup_cons.mp h2
        by_cases hba : b = a
        · subst hba; simp
        · have hay : a ∈ ys := by
            rcases List.mem_cons.mp ha2 with rfl | h
            · exact False.elim (hba rfl)
            · exact h
          rw [List.erase_cons, beq_false_of_ne hba]
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ihy hbnd.2 hay]
          omega
    have hnot_er : a ∉ l₂.erase a := by
      clear iht hiff h1 h1' herase
      induction l₂ with
      | nil => simp
      | cons b ys ihy =>
        have hbnd := List.nodup_cons.mp h2
        by_cases hba : b = a
        · subst hba; simpa using hbnd.1
        · have hay : a ∈ ys := by
            rcases List.mem_cons.mp ha2 with rfl | h
            · exact False.elim (hba rfl)
            · exact h
          rw [List.erase_cons, beq_false_of_ne hba]
          simp [Ne.symm hba, ihy hbnd.2 hay]
    have hiff' : ∀ x, x ∈ t ↔ x ∈ l₂.erase a := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        exact ⟨fun hm => False.elim (h1'.1 hm), fun hm => False.elim (hnot_er hm)⟩
      · rw [List.mem_erase_of_ne hxa, ← hiff x]
        exact ⟨fun hm => List.mem_cons_of_mem a hm, fun hm => by
          rcases List.mem_cons.mp hm with rfl | ht
          · exact False.elim (hxa rfl)
          · exact ht⟩
    simp only [List.map_cons, List.sum_cons, herase, iht h1'.2 (h2.sublist (List.erase_sublist ..)) hiff']

theorem pathWeightedSum_range (m : Nat) (g : Nat → Nat) :
    pathWeightedSum ((List.range (m + 1)).map g) = finSum (m + 1) (fun r => 2 ^ r * g r) := by
  induction m generalizing g with
  | zero => simp [pathWeightedSum, finSum, List.range_succ]
  | succ k ih =>
    have hrange : ∀ t : Nat, List.range (t + 1) = 0 :: (List.range t).map (· + 1) := by
      intro t
      induction t with
      | zero => rfl
      | succ s ihs =>
        calc List.range (s + 2)
            = List.range (s + 1) ++ [s + 1] := List.range_succ
          _ = (0 :: (List.range s).map (· + 1)) ++ [s + 1] := by rw [ihs]
          _ = 0 :: ((List.range s).map (· + 1) ++ [s + 1]) := rfl
          _ = 0 :: (List.range s ++ [s]).map (· + 1) := by rw [List.map_append, List.map_singleton]
          _ = 0 :: (List.range (s + 1)).map (· + 1) := by rw [List.range_succ]
    rw [hrange (k + 1), List.map_cons, List.map_map, pathWeightedSum]
    have hcomp : g ∘ (· + 1) = fun r => g (r + 1) := rfl
    rw [hcomp, ih (fun r => g (r + 1)), finSum_mul_left]
    have hcongr : finSum (k + 1) (fun r => 2 * (2 ^ r * g (r + 1))) =
        finSum (k + 1) (fun r => 2 ^ (r + 1) * g (r + 1)) := by
      apply finSum_congr
      intro r _
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
    rw [hcongr]
    have hshift := finSum_succ_shift (k + 1) (fun r => 2 ^ r * g r)
    rw [hshift]
    simp

theorem jLevel_le_D (u : F.JVert) : F.jLevel u ≤ F.D := by
  cases u with
  | x => simp [IncidenceSystem.jLevel]
  | v _ j _ hj2 => simp only [IncidenceSystem.jLevel, IncidenceSystem.D]; have := F.hL; omega
  | a _ j _ hj2 => simp only [IncidenceSystem.jLevel]; omega
  | s => simp [IncidenceSystem.jLevel]

theorem eq_x_of_jLevel_zero {u : F.JVert} (h : F.jLevel u = 0) : u = .x := by
  cases u with
  | x => rfl
  | v _ j hj1 _ => simp [IncidenceSystem.jLevel] at h; omega
  | a _ j hj1 _ => simp [IncidenceSystem.jLevel] at h; have := F.hL; omega
  | s => simp [IncidenceSystem.jLevel, IncidenceSystem.D] at h; have := F.hL; omega

theorem eq_s_of_jLevel_D {u : F.JVert} (h : F.jLevel u = F.D) : u = .s := by
  have hDdef : F.D = 2 * F.L - 1 := rfl
  have hL := F.hL
  cases u with
  | x => simp [IncidenceSystem.jLevel] at h; omega
  | v _ j _ hj2 => simp [IncidenceSystem.jLevel] at h; omega
  | a _ j _ hj2 => simp [IncidenceSystem.jLevel] at h; omega
  | s => rfl

/-- A full level-increasing geodesic path from `x` (level `0`) to `s` (level `D`). -/
structure GeoPath where
  atLvl : (j : Nat) → j ≤ F.D → F.JVert
  lvl_eq : ∀ j (h : j ≤ F.D), F.jLevel (atLvl j h) = j
  rising : ∀ j (h : j + 1 ≤ F.D), F.JRising (atLvl j (by omega)) (atLvl (j + 1) h)

def mkGeoPath (i : F.Arm) (A : F.Mask) (hin : F.inMask i A = true) : F.GeoPath where
  atLvl j hj :=
    if h0 : j = 0 then .x
    else if hlo : j ≤ F.L - 1 then .v i j (by omega) hlo
    else if hhi : j ≤ F.D - 1 then .a A j (by omega) hhi
    else .s
  lvl_eq j hj := by
    by_cases h0 : j = 0
    · simp [h0, IncidenceSystem.jLevel]
    · by_cases hlo : j ≤ F.L - 1
      · simp [h0, hlo, IncidenceSystem.jLevel]
      · by_cases hhi : j ≤ F.D - 1
        · simp [h0, hlo, hhi, IncidenceSystem.jLevel]
        · simp only [h0, hlo, hhi, ↓reduceDIte, IncidenceSystem.jLevel]; omega
  rising j hj := by
    have hL := F.hL3
    have hDdef : F.D = 2 * F.L - 1 := rfl
    by_cases h0 : j = 0
    · subst h0
      have h1lo : 1 ≤ F.L - 1 := by omega
      simp [h1lo, IncidenceSystem.JRising]
    · by_cases hlo : j ≤ F.L - 1
      · by_cases hlo' : j + 1 ≤ F.L - 1
        · simp [h0, hlo, hlo', IncidenceSystem.JRising]
        · have hjL : j = F.L - 1 := by omega
          have hhi' : j + 1 ≤ F.D - 1 := by omega
          have hne0' : j + 1 ≠ 0 := by omega
          simp only [h0, hlo, hne0', hlo', hhi', ↓reduceDIte, IncidenceSystem.JRising]
          exact ⟨hjL, by omega, hin⟩
      · by_cases hhi : j ≤ F.D - 1
        · by_cases hhi' : j + 1 ≤ F.D - 1
          · have hlo' : ¬ j + 1 ≤ F.L - 1 := by omega
            have hne0' : j + 1 ≠ 0 := by omega
            simp only [h0, hlo, hhi, hne0', hlo', hhi', ↓reduceDIte, IncidenceSystem.JRising]
            simp
          · have hlo' : ¬ j + 1 ≤ F.L - 1 := by omega
            have hne0' : j + 1 ≠ 0 := by omega
            have hjD : j = F.D - 1 := by omega
            simp only [h0, hlo, hhi, hne0', hlo', hhi', ↓reduceDIte, IncidenceSystem.JRising]
            exact hjD
        · omega

theorem exists_geoPath_through (u : F.JVert) :
    ∃ G : F.GeoPath, G.atLvl (F.jLevel u) (F.jLevel_le_D u) = u := by
  have hL := F.hL3
  cases u with
  | x =>
    rcases F.exists_mask with ⟨A⟩
    refine ⟨F.mkGeoPath F.topArm A (F.top_in_all A), ?_⟩
    simp [mkGeoPath, IncidenceSystem.jLevel]
  | v i j hj1 hj2 =>
    rcases F.arm_has_mask i with ⟨A, hin⟩
    refine ⟨F.mkGeoPath i A hin, ?_⟩
    have h0 : j ≠ 0 := by omega
    simp [mkGeoPath, IncidenceSystem.jLevel, h0, hj2]
  | a A j hj1 hj2 =>
    refine ⟨F.mkGeoPath F.topArm A (F.top_in_all A), ?_⟩
    have h0 : j ≠ 0 := by omega
    have hlo : ¬ j ≤ F.L - 1 := by omega
    simp [mkGeoPath, IncidenceSystem.jLevel, h0, hlo, hj2]
  | s =>
    rcases F.exists_mask with ⟨A⟩
    refine ⟨F.mkGeoPath F.topArm A (F.top_in_all A), ?_⟩
    have hDdef : F.D = 2 * F.L - 1 := rfl
    have h0 : F.D ≠ 0 := by omega
    have hlo : ¬ F.D ≤ F.L - 1 := by omega
    have hhi : ¬ F.D ≤ F.D - 1 := by omega
    simp [mkGeoPath, IncidenceSystem.jLevel, h0, hlo, hhi]

/-- Ascending segment `[G(lo), ..., G(lo + len)]`. -/
def GeoPath.segAsc {F : FactorSystem} (G : F.GeoPath) (lo len : Nat) (hhi : lo + len ≤ F.D) : List F.JVert :=
  (List.range (len + 1)).attach.map fun ⟨r, hr⟩ =>
    G.atLvl (lo + r) (by have := List.mem_range.mp hr; omega)

/-- Descending segment `[G(hi), G(hi - 1), ..., G(hi - len)]`. -/
def GeoPath.segDesc {F : FactorSystem} (G : F.GeoPath) (hi len : Nat) (hlo : len ≤ hi) (hhi : hi ≤ F.D) : List F.JVert :=
  (List.range (len + 1)).attach.map fun ⟨r, hr⟩ =>
    G.atLvl (hi - r) (by have := List.mem_range.mp hr; omega)

private theorem segAsc_length (G : F.GeoPath) (lo len : Nat) (hhi : lo + len ≤ F.D) :
    (G.segAsc lo len hhi).length = len + 1 := by
  simp [GeoPath.segAsc]

private theorem segDesc_length (G : F.GeoPath) (hi len : Nat) (hlo : len ≤ hi) (hhi : hi ≤ F.D) :
    (G.segDesc hi len hlo hhi).length = len + 1 := by
  simp [GeoPath.segDesc]

private theorem segAsc_getElem (G : F.GeoPath) (lo len : Nat) (hhi : lo + len ≤ F.D)
    (r : Nat) (hr : r < (G.segAsc lo len hhi).length) :
    (G.segAsc lo len hhi)[r] = G.atLvl (lo + r) (by rw [segAsc_length] at hr; omega) := by
  have hr' : r < len + 1 := by rw [segAsc_length] at hr; exact hr
  simp [GeoPath.segAsc]

private theorem segDesc_getElem (G : F.GeoPath) (hi len : Nat) (hlo : len ≤ hi) (hhi : hi ≤ F.D)
    (r : Nat) (hr : r < (G.segDesc hi len hlo hhi).length) :
    (G.segDesc hi len hlo hhi)[r] = G.atLvl (hi - r) (by rw [segDesc_length] at hr; omega) := by
  have hr' : r < len + 1 := by rw [segDesc_length] at hr; exact hr
  simp [GeoPath.segDesc]

private theorem segAsc_simple (G : F.GeoPath) (lo len : Nat) (hhi : lo + len ≤ F.D) :
    F.IsSimplePath (G.segAsc lo len hhi) := by
  refine ⟨?_, ?_⟩
  · apply nodup_of_map F.jLevel
    have hmap : (G.segAsc lo len hhi).map F.jLevel = (List.range (len + 1)).map (fun r => lo + r) := by
      apply List.ext_getElem
      · simp [GeoPath.segAsc]
      · intro r h1 h2
        simp only [List.getElem_map, segAsc_getElem, G.lvl_eq, List.getElem_range]
    rw [hmap]
    exact nodup_map_inj (fun a b h => by omega) List.nodup_range
  · intro idx hidx
    rw [segAsc_getElem, segAsc_getElem]
    have hidx' : idx + 1 < len + 1 := by rw [segAsc_length] at hidx; exact hidx
    have hadd : lo + (idx + 1) = (lo + idx) + 1 := by omega
    have hrise := G.rising (lo + idx) (by omega)
    have hconv : G.atLvl (lo + (idx + 1)) (by omega) = G.atLvl ((lo + idx) + 1) (by omega) := by
      congr 1
    rw [hconv]
    exact Or.inr (Or.inl hrise)

private theorem segDesc_simple (G : F.GeoPath) (hi len : Nat) (hlo : len ≤ hi) (hhi : hi ≤ F.D) :
    F.IsSimplePath (G.segDesc hi len hlo hhi) := by
  refine ⟨?_, ?_⟩
  · apply nodup_of_map F.jLevel
    have hmap : (G.segDesc hi len hlo hhi).map F.jLevel = (List.range (len + 1)).map (fun r => hi - r) := by
      apply List.ext_getElem
      · simp [GeoPath.segDesc]
      · intro r h1 h2
        simp only [List.getElem_map, segDesc_getElem, G.lvl_eq, List.getElem_range]
    rw [hmap]
    -- Show ((List.range (len + 1)).map (fun r => hi - r)).Nodup directly via Pairwise (· > ·)!
    have hgt : ∀ (m : Nat), m ≤ hi + 1 → ((List.range m).map (fun r => hi - r)).Pairwise (· > ·) := by
      intro m hm
      induction m with
      | zero => simp
      | succ s ihs =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.pairwise_append]
        refine ⟨ihs (by omega), by simp, fun x hx y hy => ?_⟩
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        rw [List.mem_singleton.mp hy]
        have hr' := List.mem_range.mp hr
        omega
    exact (hgt (len + 1) (by omega)).imp (fun h => Nat.ne_of_gt h)
  · intro idx hidx
    rw [segDesc_getElem, segDesc_getElem]
    have hidx' : idx + 1 < len + 1 := by rw [segDesc_length] at hidx; exact hidx
    have hrise := G.rising (hi - (idx + 1)) (by omega)
    have hconv : G.atLvl (hi - idx) (by omega) = G.atLvl ((hi - (idx + 1)) + 1) (by omega) := by
      congr 1; omega
    rw [hconv]
    exact Or.inr (Or.inr hrise)

/-- Push along ascending segment `[G(lo), ..., G(lo + len)]` from `C`:
    returns `C'` with `finSum (len + 1) (fun r => 2^r * C (G(lo + r))) / 2^len ≤ C' (G(lo + len))`. -/
theorem push_segAsc (G : F.GeoPath) (lo len : Nat) (hhi : lo + len ≤ F.D) (C : F.FConfig) :
    ∃ C', F.FReachable C C' ∧
      finSum (len + 1) (fun r => 2 ^ r * (if h : lo + r ≤ F.D then C (G.atLvl (lo + r) h) else 0)) / 2 ^ len ≤
      C' (G.atLvl (lo + len) hhi) := by
  have hne : G.segAsc lo len hhi ≠ [] := by
    intro h; have := congrArg List.length h; rw [segAsc_length] at this; simp at this
  rcases F.fReachable_path_push (G.segAsc lo len hhi) hne (F.segAsc_simple G lo len hhi) C with
    ⟨C', hr, hbound⟩
  have hlast : (G.segAsc lo len hhi).getLast hne = G.atLvl (lo + len) hhi := by
    rw [List.getLast_eq_getElem]
    have hlen := segAsc_length F G lo len hhi
    rw [segAsc_getElem]
    congr 1; omega
  have hmap : (G.segAsc lo len hhi).map C =
      (List.range (len + 1)).map (fun r => if h : lo + r ≤ F.D then C (G.atLvl (lo + r) h) else 0) := by
    apply List.ext_getElem
    · simp [GeoPath.segAsc]
    · intro r h1 h2
      have hr : r < len + 1 := by simpa using h2
      simp only [List.getElem_map, segAsc_getElem, List.getElem_range]
      have hle : lo + r ≤ F.D := by omega
      simp [hle]
  rw [hlast, hmap, pathWeightedSum_range, segAsc_length] at hbound
  exact ⟨C', hr, by simpa using hbound⟩

/-- Push along descending segment `[G(hi), ..., G(hi - len)]` from `C`. -/
theorem push_segDesc (G : F.GeoPath) (hi len : Nat) (hlo : len ≤ hi) (hhi : hi ≤ F.D) (C : F.FConfig) :
    ∃ C', F.FReachable C C' ∧
      finSum (len + 1) (fun r => 2 ^ r * (if h : hi - r ≤ F.D then C (G.atLvl (hi - r) h) else 0)) / 2 ^ len ≤
      C' (G.atLvl (hi - len) (by omega)) := by
  have hne : G.segDesc hi len hlo hhi ≠ [] := by
    intro h; have := congrArg List.length h; rw [segDesc_length] at this; simp at this
  rcases F.fReachable_path_push (G.segDesc hi len hlo hhi) hne (F.segDesc_simple G hi len hlo hhi) C with
    ⟨C', hr, hbound⟩
  have hlast : (G.segDesc hi len hlo hhi).getLast hne = G.atLvl (hi - len) (by omega) := by
    rw [List.getLast_eq_getElem]
    have hlen := segDesc_length F G hi len hlo hhi
    rw [segDesc_getElem]
    congr 1; omega
  have hmap : (G.segDesc hi len hlo hhi).map C =
      (List.range (len + 1)).map (fun r => if h : hi - r ≤ F.D then C (G.atLvl (hi - r) h) else 0) := by
    apply List.ext_getElem
    · simp [GeoPath.segDesc]
    · intro r h1 h2
      have hr : r < len + 1 := by simpa using h2
      simp only [List.getElem_map, segDesc_getElem, List.getElem_range]
      have hle : hi - r ≤ F.D := by omega
      simp [hle]
  rw [hlast, hmap, pathWeightedSum_range, segDesc_length] at hbound
  exact ⟨C', hr, by simpa using hbound⟩

-- ----------------------------------------------------------------------------
-- Level Projection Lemma (used for interior and pole targets)
-- ----------------------------------------------------------------------------

def GeoPath.onPath {F : FactorSystem} (G : F.GeoPath) (v : F.JVert) : Bool :=
  decide (v = G.atLvl (F.jLevel v) (F.jLevel_le_D v))

private theorem list_sum_partition {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a
    · simp [hp, ih]; omega
    · simp [hp, ih]; omega

private theorem list_sum_by_level (l : List F.JVert) (f : F.JVert → Nat) :
    (l.map f).sum = finSum (F.D + 1) (fun j => ((l.filter (fun v => F.jLevel v == j)).map f).sum) := by
  induction l with
  | nil =>
    have h0 : finSum (F.D + 1) (fun _ => 0) = 0 := by
      clear f; induction F.D + 1 with
      | zero => rfl
      | succ k ih => simp [finSum, ih]
    simpa using h0.symm
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hstep : ∀ (n : Nat),
        finSum n (fun j => (((v :: vs).filter (fun w => F.jLevel w == j)).map f).sum) =
        (if F.jLevel v < n then f v else 0) +
        finSum n (fun j => ((vs.filter (fun w => F.jLevel w == j)).map f).sum) := by
      intro n
      induction n with
      | zero => simp [finSum]
      | succ k ihk =>
        simp only [finSum, ihk]
        by_cases hvk : F.jLevel v = k
        · have hlt : F.jLevel v < k + 1 := by omega
          have hnlt : ¬ F.jLevel v < k := by omega
          rw [List.filter_cons, beq_iff_eq.mpr hvk]
          simp [hlt, hnlt]; omega
        · have hbeq : (F.jLevel v == k) = false := beq_false_of_ne hvk
          rw [List.filter_cons, hbeq]
          by_cases hlt : F.jLevel v < k
          · have hlt' : F.jLevel v < k + 1 := by omega
            simp [hlt, hlt']; omega
          · have hnlt' : ¬ F.jLevel v < k + 1 := by omega
            simp [hlt, hnlt']
    rw [hstep (F.D + 1)]
    have hlt : F.jLevel v < F.D + 1 := Nat.lt_succ_of_le (F.jLevel_le_D v)
    simp [hlt]

/-- Project all off-path vertices laterally onto `G`, preserving exact integer accounting! -/
theorem level_project (G : F.GeoPath) (C : F.FConfig) :
    ∃ (C' : F.FConfig) (b : Nat → Nat) (U : Nat),
      F.FReachable C C' ∧
      b 0 = 0 ∧ b F.D = 0 ∧
      U < F.N ∧
      (∀ j (hj : j ≤ F.D), C' (G.atLvl j hj) = C (G.atLvl j hj) + b j) ∧
      finSum (F.D + 1) (fun j => (if hj : j ≤ F.D then C (G.atLvl j hj) else 0) + 2 * b j) + U = F.fMass C := by
  let off := F.allVerts.filter (fun v => !G.onPath v)
  have hoff_nd : off.Nodup := F.allVerts_nodup.filter _
  have hoff_prop : ∀ v ∈ off, G.onPath v = false := by
    intro v hv
    have := (List.mem_filter.mp hv).2
    simpa using this
  -- Induct on any Nodup list `xs` of off-path vertices
  have hpush : ∀ (xs : List F.JVert), xs.Nodup → (∀ v ∈ xs, G.onPath v = false) →
      ∃ C', F.FReachable C C' ∧
        (∀ j (hj : j ≤ F.D), C' (G.atLvl j hj) =
          C (G.atLvl j hj) + ((xs.filter (fun v => F.jLevel v == j)).map (fun v => C v / 2)).sum) ∧
        (∀ w, G.onPath w = false → w ∉ xs → C' w = C w) := by
    intro xs hnd hxs
    induction xs with
    | nil =>
      exact ⟨C, .refl C, fun j hj => by simp, fun w _ _ => rfl⟩
    | cons v vs ih =>
      have hnd' := List.nodup_cons.mp hnd
      rcases ih hnd'.2 (fun w hw => hxs w (List.mem_cons_of_mem v hw)) with ⟨C₁, hr1, hpath1, hoff1⟩
      have hv_off : G.onPath v = false := hxs v (List.mem_cons_self ..)
      have hv_ne : v ≠ G.atLvl (F.jLevel v) (F.jLevel_le_D v) := by
        unfold GeoPath.onPath at hv_off
        simpa using hv_off
      have hedge : F.JEdge v (G.atLvl (F.jLevel v) (F.jLevel_le_D v)) :=
        Or.inl ⟨hv_ne, (G.lvl_eq (F.jLevel v) (F.jLevel_le_D v)).symm⟩
      have hC1v : C₁ v = C v := hoff1 v hv_off hnd'.1
      let tgt := G.atLvl (F.jLevel v) (F.jLevel_le_D v)
      let k := C v / 2
      have hk : 2 * k ≤ C₁ v := by omega
      let C₂ := F.edgeTransfer C₁ v tgt k
      refine ⟨C₂, F.fReachable_trans hr1 (F.fReachable_edge_moves hedge C₁ k hk), ?_, ?_⟩
      · intro j hj
        have hne_v : G.atLvl j hj ≠ v := by
          intro heq
          have h1 : G.onPath (G.atLvl j hj) = true := by
            unfold GeoPath.onPath
            have hlv := G.lvl_eq j hj
            simp only [decide_eq_true_eq]
            congr 1; exact hlv.symm
          rw [heq] at h1; rw [hv_off] at h1; cases h1
        by_cases hjv : F.jLevel v = j
        · have heqt : G.atLvl j hj = tgt := by
            simp only [tgt]; congr 1; exact hjv.symm
          have hne_tv : tgt ≠ v := hv_ne.symm
          have hC2 : C₂ (G.atLvl j hj) = C₁ (G.atLvl j hj) + k := by
            rw [heqt]; simp [C₂, edgeTransfer, hne_tv]
          rw [hC2, hpath1 j hj, List.filter_cons, beq_iff_eq.mpr hjv]
          simp [k]; omega
        · have hnet : G.atLvl j hj ≠ tgt := by
            intro heq
            have h1 := congrArg F.jLevel heq
            rw [G.lvl_eq j hj, G.lvl_eq (F.jLevel v) (F.jLevel_le_D v)] at h1
            exact hjv h1.symm
          have hC2 : C₂ (G.atLvl j hj) = C₁ (G.atLvl j hj) := by
            simp [C₂, edgeTransfer, hne_v, hnet]
          rw [hC2, hpath1 j hj, List.filter_cons, beq_false_of_ne hjv]
          simp
      · intro w hw_off hw_not
        have hne_v : w ≠ v := fun h => hw_not (h ▸ List.mem_cons_self ..)
        have hne_t : w ≠ tgt := by
          intro heq
          have h1 : G.onPath tgt = true := by
            unfold GeoPath.onPath
            have hlv : F.jLevel tgt = F.jLevel v := G.lvl_eq (F.jLevel v) (F.jLevel_le_D v)
            simp only [decide_eq_true_eq]
            simp only [tgt]; congr 1; exact hlv.symm
          rw [← heq, hw_off] at h1; cases h1
        have hnot_vs : w ∉ vs := fun h => hw_not (List.mem_cons_of_mem v h)
        simp only [C₂, edgeTransfer, hne_v, hne_t, ↓reduceIte]
        exact hoff1 w hw_off hnot_vs
  rcases hpush off hoff_nd hoff_prop with ⟨C', hr', hpath', _⟩
  let b : Nat → Nat := fun j => ((off.filter (fun v => F.jLevel v == j)).map (fun v => C v / 2)).sum
  let U : Nat := (off.map (fun v => C v % 2)).sum
  -- Prove b 0 = 0 and b D = 0
  have hb0 : b 0 = 0 := by
    have hnil : off.filter (fun v => F.jLevel v == 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      simp only [beq_iff_eq]
      intro hlv0
      have hvx : v = .x := F.eq_x_of_jLevel_zero hlv0
      have hgx : G.atLvl 0 (by omega) = .x := F.eq_x_of_jLevel_zero (G.lvl_eq 0 (by omega))
      have hon : G.onPath v = true := by
        unfold GeoPath.onPath
        simp only [decide_eq_true_eq, hvx]
        have : F.jLevel (.x : F.JVert) = 0 := rfl
        have heq : G.atLvl (F.jLevel (.x : F.JVert)) (F.jLevel_le_D .x) = G.atLvl 0 (by omega) := by
          congr 1
        rw [heq, hgx]
      have hoffv := hoff_prop v hv
      rw [hon] at hoffv; cases hoffv
    simp [b, hnil]
  have hbD : b F.D = 0 := by
    have hnil : off.filter (fun v => F.jLevel v == F.D) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      simp only [beq_iff_eq]
      intro hlvD
      have hvs : v = .s := F.eq_s_of_jLevel_D hlvD
      have hgs : G.atLvl F.D (Nat.le_refl F.D) = .s := F.eq_s_of_jLevel_D (G.lvl_eq F.D (Nat.le_refl F.D))
      have hon : G.onPath v = true := by
        unfold GeoPath.onPath
        simp only [decide_eq_true_eq, hvs]
        have : F.jLevel (.s : F.JVert) = F.D := rfl
        have heq : G.atLvl (F.jLevel (.s : F.JVert)) (F.jLevel_le_D .s) = G.atLvl F.D (Nat.le_refl F.D) := by
          congr 1
        rw [heq, hgs]
      have hoffv := hoff_prop v hv
      rw [hon] at hoffv; cases hoffv
    simp [b, hnil]
  -- Prove U < N
  have hU_lt : U < F.N := by
    have hU_le : U ≤ off.length := by
      have hle_len : ∀ (l : List F.JVert), (l.map (fun v => C v % 2)).sum ≤ l.length := by
        intro l; induction l with
        | nil => simp
        | cons a t ihl => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact hle_len off
    have hx_on : G.onPath .x = true := by
      unfold GeoPath.onPath
      simp only [decide_eq_true_eq]
      have hgx : G.atLvl 0 (by omega) = .x := F.eq_x_of_jLevel_zero (G.lvl_eq 0 (by omega))
      have heq : G.atLvl (F.jLevel (.x : F.JVert)) (F.jLevel_le_D .x) = G.atLvl 0 (by omega) := by
        congr 1
      rw [heq, hgx]
    have hx_not_off : (.x : F.JVert) ∉ off := by
      intro hmem
      have := hoff_prop .x hmem
      rw [hx_on] at this; cases this
    have hoff_sub : ∀ v ∈ off, v ∈ F.allVerts.erase .x := by
      intro v hv
      have hne : v ≠ .x := fun h => hx_not_off (h ▸ hv)
      exact (List.mem_erase_of_ne hne).mpr (List.mem_filter.mp hv).1
    have hlen_lt : off.length ≤ (F.allVerts.erase .x).length :=
      nodup_length_le_of_subset hoff_nd hoff_sub
    have herase : (F.allVerts.erase .x).length + 1 = F.allVerts.length := by
      have hm := F.allVerts_complete .x
      have hpos := List.length_pos_of_mem hm
      rw [List.length_erase_of_mem hm]; omega
    rw [F.allVerts_length] at herase
    omega
  -- Prove exact mass accounting identity
  have hmass_eq : finSum (F.D + 1) (fun j => (if hj : j ≤ F.D then C (G.atLvl j hj) else 0) + 2 * b j) + U = F.fMass C := by
    have hpart := list_sum_partition F.allVerts G.onPath C
    unfold fMass
    rw [hpart]
    -- First part: on-path vertices sum to finSum (D+1) (C (G.atLvl j))
    have hon_sum : ((F.allVerts.filter G.onPath).map C).sum =
        finSum (F.D + 1) (fun j => if hj : j ≤ F.D then C (G.atLvl j hj) else 0) := by
      rw [F.list_sum_by_level]
      apply finSum_congr
      intro j hj
      have hjD : j ≤ F.D := by omega
      simp only [hjD, ↓reduceDIte]
      have hfilt_eq : (F.allVerts.filter G.onPath).filter (fun v => F.jLevel v == j) = [G.atLvl j hjD] := by
        have hnd := (F.allVerts_nodup.filter G.onPath).filter (fun v => F.jLevel v == j)
        have hmem_iff : ∀ v, v ∈ (F.allVerts.filter G.onPath).filter (fun v => F.jLevel v == j) ↔ v = G.atLvl j hjD := by
          intro v
          rw [List.mem_filter, List.mem_filter, beq_iff_eq]
          constructor
          · rintro ⟨⟨_, hon⟩, hlv⟩
            unfold GeoPath.onPath at hon
            simp only [decide_eq_true_eq] at hon
            rw [hon]; congr 1
          · rintro rfl
            refine ⟨⟨F.allVerts_complete _, ?_⟩, G.lvl_eq j hjD⟩
            unfold GeoPath.onPath
            simp only [decide_eq_true_eq]
            congr 1; exact (G.lvl_eq j hjD).symm
        cases hl : (F.allVerts.filter G.onPath).filter (fun v => F.jLevel v == j) with
        | nil =>
          have := (hmem_iff (G.atLvl j hjD)).mpr rfl
          rw [hl] at this; cases this
        | cons a t =>
          have ha : a = G.atLvl j hjD := (hmem_iff a).mp (by rw [hl]; exact List.mem_cons_self ..)
          subst ha
          cases t with
          | nil => rfl
          | cons b rest =>
            have hb : b = G.atLvl j hjD := (hmem_iff b).mp (by rw [hl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [hl] at hnd
            have hnd' := List.nodup_cons.mp hnd
            exact False.elim (hnd'.1 (hb ▸ List.mem_cons_self ..))
      rw [hfilt_eq]; simp
    -- Second part: off-path vertices sum to 2 * ∑ b j + U
    have hoff_sum : (off.map C).sum = finSum (F.D + 1) (fun j => 2 * b j) + U := by
      have hdivmod : ∀ (l : List F.JVert),
          (l.map C).sum = 2 * (l.map (fun v => C v / 2)).sum + (l.map (fun v => C v % 2)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ihl => simp only [List.map_cons, List.sum_cons]; omega
      rw [hdivmod off, F.list_sum_by_level off (fun v => C v / 2), finSum_mul_left]
    rw [hon_sum, hoff_sum, finSum_add]
    omega
  exact ⟨C', b, U, hr', hb0, hbD, hU_lt, hpath', hmass_eq⟩

-- ----------------------------------------------------------------------------
-- All Internal Targets (1 ≤ jLevel t ≤ D - 1)
-- ----------------------------------------------------------------------------

theorem factor_internal_solvable (t : F.JVert) (h1 : 1 ≤ F.jLevel t) (h2 : F.jLevel t ≤ F.D - 1)
    (C : F.FConfig) (hmass : F.fMass C = 2 ^ F.D) : F.FSolvable C t := by
  have hbounds := F.N_derived_bounds
  have hDge5 : 5 ≤ F.D := by unfold IncidenceSystem.D; have := F.hL3; omega
  rcases F.exists_geoPath_through t with ⟨G, hGt⟩
  let k := F.jLevel t
  rcases F.level_project G C with ⟨C', b, U, hr', hb0, hbD, hU_lt, hC'eq, hmass_eq⟩
  -- If target already has a pebble after projection, done immediately!
  by_cases hhit : 1 ≤ C' t
  · exact ⟨C', hr', hhit⟩
  have hC't0 : C' t = 0 := by omega
  have hCt0 : C t = 0 ∧ b k = 0 := by
    have := hC'eq k (F.jLevel_le_D t)
    rw [hGt] at this
    omega
  -- Helper: a j = C (G.atLvl j _)
  let a : Nat → Nat := fun j => if hj : j ≤ F.D then C (G.atLvl j hj) else 0
  have hC'val : ∀ j (hj : j ≤ F.D), C' (G.atLvl j hj) = a j + b j := by
    intro j hj; simp only [a, hj, ↓reduceDIte]; exact hC'eq j hj
  -- Case split on k = 1, k = D - 1, or 2 ≤ k ≤ D - 2
  by_cases hk1 : k = 1
  · -- Case k = 1: if C .x ≥ 2, one direct move .x → t wins!
    by_cases hx2 : 2 ≤ C .x
    · have hed : F.JEdge .x t := by
        have hrise := G.rising 0 (by omega)
        have h0x : G.atLvl 0 (by omega) = .x := F.eq_x_of_jLevel_zero (G.lvl_eq 0 (by omega))
        have h1t : G.atLvl 1 (by omega) = t := by
          have : G.atLvl k (F.jLevel_le_D t) = t := hGt
          simpa [hk1] using this
        rw [h0x, h1t] at hrise
        exact Or.inr (Or.inl hrise)
      refine ⟨F.edgeTransfer C .x t 1, F.fReachable_edge_moves hed C 1 (by omega), ?_⟩
      have hne : (.x : F.JVert) ≠ t := F.jEdge_ne hed
      simp [edgeTransfer, hne.symm]
    · -- C .x ≤ 1: push along right side [G(D), ..., G(1)] (length D - 1)
      have ha0 : a 0 ≤ 1 := by
        have h0x : G.atLvl 0 (by omega) = .x := F.eq_x_of_jLevel_zero (G.lvl_eq 0 (by omega))
        simp only [a, Nat.zero_le, ↓reduceDIte, h0x]; omega
      rcases F.push_segDesc G F.D (F.D - 1) (by omega) (Nat.le_refl F.D) C' with ⟨C₂, hr2, hpush⟩
      have htarget : G.atLvl (F.D - (F.D - 1)) (by omega) = t := by
        have : G.atLvl k (F.jLevel_le_D t) = t := hGt
        have heq : F.D - (F.D - 1) = k := by omega
        simpa [heq] using this
      rw [htarget] at hpush
      -- Show rightSum ≥ finSum (D - 1) (fun r => a (D - r) + 2 * b (D - r)) = Q - U - a 0 ≥ 2^(D - 1)
      have hright_ge : finSum (F.D - 1) (fun r => a (F.D - r) + 2 * b (F.D - r)) ≤
          finSum ((F.D - 1) + 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0)) := by
        have hsplit : finSum ((F.D - 1) + 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0)) =
            finSum (F.D - 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0)) +
            2 ^ (F.D - 1) * (if h : F.D - (F.D - 1) ≤ F.D then C' (G.atLvl (F.D - (F.D - 1)) h) else 0) := rfl
        rw [hsplit]
        have hle := finSum_le (n := F.D - 1)
          (f := fun r => a (F.D - r) + 2 * b (F.D - r))
          (g := fun r => 2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0))
          (fun r hr => by
            have hleD : F.D - r ≤ F.D := Nat.sub_le ..
            simp only [hleD, ↓reduceDIte, hC'val (F.D - r) hleD]
            by_cases hr0 : r = 0
            · subst hr0; simp [hbD]
            · have hpow2 : 2 ≤ 2 ^ r := by
                calc 2 = 2 ^ 1 := rfl
                  _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
              have hmul : 2 * (a (F.D - r) + b (F.D - r)) ≤ 2 ^ r * (a (F.D - r) + b (F.D - r)) :=
                Nat.mul_le_mul_right _ hpow2
              omega)
        omega
      -- Reindex finSum (D-1) (F.D - r) = finSum (D-1) (2 + r)
      have hreindex : finSum (F.D - 1) (fun r => a (F.D - r) + 2 * b (F.D - r)) =
          finSum (F.D - 1) (fun r => a (2 + r) + 2 * b (2 + r)) := by
        have h1 : finSum (F.D - 1) (fun r => a (F.D - r) + 2 * b (F.D - r)) =
            finSum (F.D - 1) (fun r => (fun t => a (2 + t) + 2 * b (2 + t)) ((F.D - 1) - 1 - r)) := by
          apply finSum_congr; intro r hr
          have heq : 2 + (F.D - 1 - 1 - r) = F.D - r := by omega
          dsimp only; rw [heq]
        exact h1.trans (finSum_rev (F.D - 1) (fun t => a (2 + t) + 2 * b (2 + t)))
      have htotal_split : finSum (F.D + 1) (fun j => a j + 2 * b j) =
          (a 0 + 2 * b 0) + (a 1 + 2 * b 1) + finSum (F.D - 1) (fun r => a (2 + r) + 2 * b (2 + r)) := by
        have hEq : F.D + 1 = 2 + (F.D - 1) := by omega
        rw [hEq, finSum_split]
        simp [finSum]
      have ha1 : a 1 = 0 ∧ b 1 = 0 := by
        have h1t : a 1 = C t := by
          have h1D : 1 ≤ F.D := by omega
          simp only [a, h1D, ↓reduceDIte]
          have hG1 : G.atLvl 1 h1D = t := by
            have : G.atLvl k (F.jLevel_le_D t) = t := hGt
            have hconv : G.atLvl 1 h1D = G.atLvl k (F.jLevel_le_D t) := by congr 1; exact hk1.symm
            rw [hconv, this]
          rw [hG1]
        exact ⟨h1t.trans hCt0.1, hk1 ▸ hCt0.2⟩
      have hpowD : 2 ^ F.D = 2 * 2 ^ (F.D - 1) := by
        have : F.D = (F.D - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      have hmass_a : finSum (F.D + 1) (fun j => a j + 2 * b j) + U = 2 ^ F.D := by
        rw [← hmass]; exact hmass_eq
      have hge_pow : 2 ^ (F.D - 1) ≤
          finSum ((F.D - 1) + 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0)) := by
        omega
      have hdiv1 : 1 ≤ finSum ((F.D - 1) + 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0)) / 2 ^ (F.D - 1) :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge_pow)
      exact ⟨C₂, F.fReachable_trans hr' hr2, Nat.le_trans hdiv1 hpush⟩
  · by_cases hkD : k = F.D - 1
    · -- Case k = D - 1: exact reversal! If C .s ≥ 2, direct move .s → t wins!
      by_cases hs2 : 2 ≤ C .s
      · have hed : F.JEdge .s t := by
          have hrise := G.rising (F.D - 1) (by omega)
          have hDs : G.atLvl F.D (Nat.le_refl F.D) = .s := F.eq_s_of_jLevel_D (G.lvl_eq F.D (Nat.le_refl F.D))
          have hkt : G.atLvl (F.D - 1) (by omega) = t := by
            have : G.atLvl k (F.jLevel_le_D t) = t := hGt
            simpa [hkD] using this
          have hconv : G.atLvl (F.D - 1 + 1) (by omega) = .s := by
            have : F.D - 1 + 1 = F.D := by omega
            simpa [this] using hDs
          rw [hkt, hconv] at hrise
          exact Or.inr (Or.inr hrise)
        refine ⟨F.edgeTransfer C .s t 1, F.fReachable_edge_moves hed C 1 (by omega), ?_⟩
        have hne : (.s : F.JVert) ≠ t := F.jEdge_ne hed
        simp [edgeTransfer, hne.symm]
      · -- C .s ≤ 1: push along left side [G(0), ..., G(D-1)] (length D - 1)
        have haD : a F.D ≤ 1 := by
          have hDs : G.atLvl F.D (Nat.le_refl F.D) = .s := F.eq_s_of_jLevel_D (G.lvl_eq F.D (Nat.le_refl F.D))
          simp only [a, Nat.le_refl, ↓reduceDIte, hDs]; omega
        rcases F.push_segAsc G 0 (F.D - 1) (by omega) C' with ⟨C₂, hr2, hpush⟩
        have htarget : G.atLvl (0 + (F.D - 1)) (by omega) = t := by
          have : G.atLvl k (F.jLevel_le_D t) = t := hGt
          simpa [hkD] using this
        rw [htarget] at hpush
        have hleft_ge : finSum (F.D - 1) (fun j => a j + 2 * b j) ≤
            finSum ((F.D - 1) + 1) (fun r => 2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0)) := by
          have hsplit : finSum ((F.D - 1) + 1) (fun r => 2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0)) =
              finSum (F.D - 1) (fun r => 2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0)) +
              2 ^ (F.D - 1) * (if h : 0 + (F.D - 1) ≤ F.D then C' (G.atLvl (0 + (F.D - 1)) h) else 0) := rfl
          rw [hsplit]
          have hle := finSum_le (n := F.D - 1)
            (f := fun j => a j + 2 * b j)
            (g := fun r => 2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0))
            (fun r hr => by
              have hleD : 0 + r ≤ F.D := by omega
              have hC'r : (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0) = a r + b r := by
                simp only [hleD, ↓reduceDIte]
                have heq : G.atLvl (0 + r) hleD = G.atLvl r (by omega) := by congr 1; omega
                rw [heq]; exact hC'val r (by omega)
              rw [hC'r]
              by_cases hr0 : r = 0
              · subst hr0; simp [hb0]
              · have hpow2 : 2 ≤ 2 ^ r := by
                  calc 2 = 2 ^ 1 := rfl
                    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
                have hmul : 2 * (a r + b r) ≤ 2 ^ r * (a r + b r) := Nat.mul_le_mul_right _ hpow2
                omega)
          omega
        have htotal_split : finSum (F.D + 1) (fun j => a j + 2 * b j) =
            finSum (F.D - 1) (fun j => a j + 2 * b j) + (a (F.D - 1) + 2 * b (F.D - 1)) + (a F.D + 2 * b F.D) := by
          have hEq : F.D + 1 = (F.D - 1) + 2 := by omega
          rw [hEq, finSum_split]
          have h2 : finSum 2 (fun r => a (F.D - 1 + r) + 2 * b (F.D - 1 + r)) =
              (a (F.D - 1) + 2 * b (F.D - 1)) + (a F.D + 2 * b F.D) := by
            simp only [finSum, Nat.add_zero]
            have : F.D - 1 + 1 = F.D := by omega
            rw [this]; omega
          rw [h2]; omega
        have haDm1 : a (F.D - 1) = 0 ∧ b (F.D - 1) = 0 := by
          have hkt : a (F.D - 1) = C t := by
            have hD1 : F.D - 1 ≤ F.D := Nat.sub_le ..
            simp only [a, hD1, ↓reduceDIte]
            have hconv : G.atLvl (F.D - 1) hD1 = G.atLvl k (F.jLevel_le_D t) := by congr 1; exact hkD.symm
            rw [hconv, hGt]
          exact ⟨hkt.trans hCt0.1, hkD ▸ hCt0.2⟩
        have hpowD : 2 ^ F.D = 2 * 2 ^ (F.D - 1) := by
          have : F.D = (F.D - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
        have hmass_a : finSum (F.D + 1) (fun j => a j + 2 * b j) + U = 2 ^ F.D := by
          rw [← hmass]; exact hmass_eq
        have hge_pow : 2 ^ (F.D - 1) ≤
            finSum ((F.D - 1) + 1) (fun r => 2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0)) := by
          omega
        have hdiv1 : 1 ≤ finSum ((F.D - 1) + 1) (fun r => 2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0)) / 2 ^ (F.D - 1) :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge_pow)
        exact ⟨C₂, F.fReachable_trans hr' hr2, Nat.le_trans hdiv1 hpush⟩
    · -- Case 2 ≤ k ≤ D - 2: compare left side and right side as alternative integer schedules!
      have hk_lo : 2 ≤ k := by omega
      have hk_hi : k ≤ F.D - 2 := by omega
      let leftSum := finSum (k + 1) (fun r => 2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0))
      let rightSum := finSum (F.D - k + 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0))
      by_cases hLwin : 2 ^ k ≤ leftSum
      · rcases F.push_segAsc G 0 k (by omega) C' with ⟨C₂, hr2, hpush⟩
        have htarget : G.atLvl (0 + k) (by omega) = t := by simpa using hGt
        rw [htarget] at hpush
        have hdiv1 : 1 ≤ leftSum / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hLwin)
        exact ⟨C₂, F.fReachable_trans hr' hr2, Nat.le_trans hdiv1 hpush⟩
      · by_cases hRwin : 2 ^ (F.D - k) ≤ rightSum
        · rcases F.push_segDesc G F.D (F.D - k) (by omega) (Nat.le_refl F.D) C' with ⟨C₂, hr2, hpush⟩
          have htarget : G.atLvl (F.D - (F.D - k)) (by omega) = t := by
            have heq : F.D - (F.D - k) = k := by omega
            simpa [heq] using hGt
          rw [htarget] at hpush
          have hdiv1 : 1 ≤ rightSum / 2 ^ (F.D - k) :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hRwin)
          exact ⟨C₂, F.fReachable_trans hr' hr2, Nat.le_trans hdiv1 hpush⟩
        · -- Both fail -> impossible! Cleared-denominator sum gives Q - U < 2^(D - 1), contradicting Q > 4N + 4!
          exfalso
          have hL_ge : finSum k (fun j => a j + 2 * b j) ≤ 2 ^ (F.D - 2 - k) * leftSum := by
            rw [finSum_mul_left]
            have hsplit : finSum (k + 1) (fun r => 2 ^ (F.D - 2 - k) * (2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0))) =
                finSum k (fun r => 2 ^ (F.D - 2 - k) * (2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0))) +
                2 ^ (F.D - 2 - k) * (2 ^ k * (if h : 0 + k ≤ F.D then C' (G.atLvl (0 + k) h) else 0)) := rfl
            rw [hsplit]
            have hle := finSum_le (n := k)
              (f := fun j => a j + 2 * b j)
              (g := fun r => 2 ^ (F.D - 2 - k) * (2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0)))
              (fun r hr => by
                have hleD : 0 + r ≤ F.D := by omega
                have hC'r : (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0) = a r + b r := by
                  simp only [hleD, ↓reduceDIte]
                  have heq : G.atLvl (0 + r) hleD = G.atLvl r (by omega) := by congr 1; omega
                  rw [heq]; exact hC'val r (by omega)
                rw [hC'r]
                have hp1 : 1 ≤ 2 ^ (F.D - 2 - k) := Nat.one_le_two_pow
                by_cases hr0 : r = 0
                · subst hr0; simp only [hb0, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.one_mul]
                  calc a 0 = 1 * a 0 := (Nat.one_mul _).symm
                    _ ≤ 2 ^ (F.D - 2 - k) * a 0 := Nat.mul_le_mul_right _ hp1
                · have hpow2 : 2 ≤ 2 ^ r := by
                    calc 2 = 2 ^ 1 := rfl
                      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
                  have h1 : 2 * (a r + b r) ≤ 2 ^ r * (a r + b r) := Nat.mul_le_mul_right _ hpow2
                  have h2 : 2 ^ r * (a r + b r) ≤ 2 ^ (F.D - 2 - k) * (2 ^ r * (a r + b r)) := by
                    calc 2 ^ r * (a r + b r) = 1 * (2 ^ r * (a r + b r)) := (Nat.one_mul _).symm
                      _ ≤ 2 ^ (F.D - 2 - k) * (2 ^ r * (a r + b r)) := Nat.mul_le_mul_right _ hp1
                  omega)
            omega
          have hR_ge : finSum (F.D - k) (fun r => a (F.D - r) + 2 * b (F.D - r)) ≤ 2 ^ (k - 2) * rightSum := by
            rw [finSum_mul_left]
            have hsplit : finSum (F.D - k + 1) (fun r => 2 ^ (k - 2) * (2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0))) =
                finSum (F.D - k) (fun r => 2 ^ (k - 2) * (2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0))) +
                2 ^ (k - 2) * (2 ^ (F.D - k) * (if h : F.D - (F.D - k) ≤ F.D then C' (G.atLvl (F.D - (F.D - k)) h) else 0)) := rfl
            rw [hsplit]
            have hle := finSum_le (n := F.D - k)
              (f := fun r => a (F.D - r) + 2 * b (F.D - r))
              (g := fun r => 2 ^ (k - 2) * (2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0)))
              (fun r hr => by
                have hleD : F.D - r ≤ F.D := Nat.sub_le ..
                simp only [hleD, ↓reduceDIte, hC'val (F.D - r) hleD]
                have hp1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
                by_cases hr0 : r = 0
                · subst hr0; simp only [Nat.sub_zero, hbD, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.one_mul]
                  calc a F.D = 1 * a F.D := (Nat.one_mul _).symm
                    _ ≤ 2 ^ (k - 2) * a F.D := Nat.mul_le_mul_right _ hp1
                · have hpow2 : 2 ≤ 2 ^ r := by
                    calc 2 = 2 ^ 1 := rfl
                      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
                  have h1 : 2 * (a (F.D - r) + b (F.D - r)) ≤ 2 ^ r * (a (F.D - r) + b (F.D - r)) :=
                    Nat.mul_le_mul_right _ hpow2
                  have h2 : 2 ^ r * (a (F.D - r) + b (F.D - r)) ≤ 2 ^ (k - 2) * (2 ^ r * (a (F.D - r) + b (F.D - r))) := by
                    calc _ = 1 * _ := (Nat.one_mul _).symm
                      _ ≤ _ := Nat.mul_le_mul_right _ hp1
                  omega)
            omega
          -- Reindex right sum to (k + 1 .. D)
          have hR_reindex : finSum (F.D - k) (fun r => a (F.D - r) + 2 * b (F.D - r)) =
              finSum (F.D - k) (fun r => a (k + 1 + r) + 2 * b (k + 1 + r)) := by
            have h1 : finSum (F.D - k) (fun r => a (F.D - r) + 2 * b (F.D - r)) =
                finSum (F.D - k) (fun r => (fun t => a (k + 1 + t) + 2 * b (k + 1 + t)) ((F.D - k) - 1 - r)) := by
              apply finSum_congr; intro r hr
              have heq : k + 1 + (F.D - k - 1 - r) = F.D - r := by omega
              dsimp only; rw [heq]
            exact h1.trans (finSum_rev (F.D - k) (fun t => a (k + 1 + t) + 2 * b (k + 1 + t)))
          have htotal_split : finSum (F.D + 1) (fun j => a j + 2 * b j) =
              finSum k (fun j => a j + 2 * b j) + (a k + 2 * b k) +
              finSum (F.D - k) (fun r => a (k + 1 + r) + 2 * b (k + 1 + r)) := by
            have hEq : F.D + 1 = (k + 1) + (F.D - k) := by omega
            rw [hEq, finSum_split]
            simp only [finSum]
          have hak0 : a k = 0 ∧ b k = 0 := by
            have hkD_le : k ≤ F.D := F.jLevel_le_D t
            have hak : a k = C t := by simp only [a, hkD_le, ↓reduceDIte]; exact congrArg C hGt
            exact ⟨hak.trans hCt0.1, hCt0.2⟩
          have hL_lt : 2 ^ (F.D - 2 - k) * leftSum < 2 ^ (F.D - 2) := by
            have hlt : leftSum < 2 ^ k := by omega
            have hmul := Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos (F.D - 2 - k))
            rw [← Nat.pow_add] at hmul
            have hexp : F.D - 2 - k + k = F.D - 2 := by omega
            rw [hexp] at hmul
            exact hmul
          have hR_lt : 2 ^ (k - 2) * rightSum < 2 ^ (F.D - 2) := by
            have hlt : rightSum < 2 ^ (F.D - k) := by omega
            have hmul := Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos (k - 2))
            rw [← Nat.pow_add] at hmul
            have hexp : k - 2 + (F.D - k) = F.D - 2 := by omega
            rw [hexp] at hmul
            exact hmul
          have hpow4 : 2 ^ F.D = 4 * 2 ^ (F.D - 2) := by
            have : F.D = (F.D - 2) + 2 := by omega
            conv => lhs; rw [this, Nat.pow_add]
            have : 2 ^ 2 = 4 := rfl
            rw [this, Nat.mul_comm]
          have hmass_a : finSum (F.D + 1) (fun j => a j + 2 * b j) + U = 2 ^ F.D := by
            rw [← hmass]; exact hmass_eq
          omega

-- ----------------------------------------------------------------------------
-- Pole Concentration (for both endpoints s and x)
-- ----------------------------------------------------------------------------

private theorem sum_off_pole_lt_pow (pole : F.JVert) (C : F.FConfig)
    (hbound : ∀ v, v ≠ pole → C v < F.N) :
    ((F.allVerts.filter (fun v => v != pole)).map C).sum < 2 ^ (F.L - 1) := by
  have hle_each : ∀ (l : List F.JVert), (∀ v ∈ l, v ≠ pole) →
      (l.map C).sum ≤ l.length * (F.N - 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : C a ≤ F.N - 1 := by have := hbound a (hl a (List.mem_cons_self ..)); omega
      have ht := ih (fun v hv => hl v (List.mem_cons_of_mem a hv))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  let l := F.allVerts.filter (fun v => v != pole)
  have h1 := hle_each l (fun v hv => by
    have := (List.mem_filter.mp hv).2; simpa using this)
  have hlen : l.length ≤ F.N := by
    calc l.length ≤ F.allVerts.length := List.length_filter_le ..
      _ = F.N := F.allVerts_length
  have hmul : l.length * (F.N - 1) ≤ F.N * F.N :=
    Nat.mul_le_mul hlen (Nat.sub_le ..)
  have hsq : F.N * F.N < 2 ^ (F.L - 1) := by
    have := F.N_sq_lt; rw [Nat.pow_two] at this; exact this
  change (l.map C).sum < 2 ^ (F.L - 1)
  omega

theorem pole_concentration_s (C : F.FConfig) (hmass : F.fMass C = 2 ^ F.D)
    (hfail : ¬ F.FSolvable C .s) :
    (∀ v, v ≠ .x → (2 ^ F.jLevel v - 1) * C v < F.N) ∧
    (∀ v, v ≠ .x → 0 < C v → F.jLevel v ≤ F.L - 2) ∧
    ((F.allVerts.filter (fun v => v != .x)).map C).sum < 2 ^ (F.L - 1) := by
  have hcore : ∀ v, v ≠ .x → (2 ^ F.jLevel v - 1) * C v < F.N := by
    intro v hvx
    by_cases hvs : v = .s
    · subst hvs
      by_cases hCs : C .s = 0
      · simp [hCs]; have := F.N_ge_four; omega
      · exact False.elim (hfail ⟨C, .refl C, by omega⟩)
    · have hd1 : 1 ≤ F.jLevel v := by
        cases hv0 : F.jLevel v with
        | zero => exact False.elim (hvx (F.eq_x_of_jLevel_zero hv0))
        | succ _ => omega
      have hdD : F.jLevel v ≤ F.D - 1 := by
        have hle := F.jLevel_le_D v
        by_cases hEq : F.jLevel v = F.D
        · exact False.elim (hvs (F.eq_s_of_jLevel_D hEq))
        · omega
      rcases F.exists_geoPath_through v with ⟨G, hGv⟩
      rcases F.level_project G C with ⟨C', b, U, hr', hb0, _, hU_lt, hC'eq, hmass_eq⟩
      rcases F.push_segAsc G 0 F.D (by omega) C' with ⟨C₂, hr2, hpush⟩
      have hlast_s : G.atLvl (0 + F.D) (by omega) = .s :=
        F.eq_s_of_jLevel_D (by have := G.lvl_eq (0 + F.D) (by omega); omega)
      rw [hlast_s] at hpush
      -- Since C fails at .s, fullSum < 2^D!
      let fullSum := finSum (F.D + 1) (fun r => 2 ^ r * (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0))
      have hfull_lt : fullSum < 2 ^ F.D :=
        Classical.byContradiction fun hge => by
          have hdiv1 : 1 ≤ fullSum / 2 ^ F.D :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
          exact hfail ⟨C₂, F.fReachable_trans hr' hr2, Nat.le_trans hdiv1 hpush⟩
      -- Compare fullSum termwise with (a_j + 2 b_j) + extra (2^d - 1) C v at j = d!
      let d := F.jLevel v
      let a : Nat → Nat := fun j => if hj : j ≤ F.D then C (G.atLvl j hj) else 0
      have hterm_ge : finSum (F.D + 1) (fun j => a j + 2 * b j + (if j = d then (2 ^ d - 1) * C v else 0)) ≤ fullSum := by
        apply finSum_le
        intro r hr
        have hrD : r ≤ F.D := by omega
        have h0r : 0 + r ≤ F.D := by omega
        have hC'r : (if h : 0 + r ≤ F.D then C' (G.atLvl (0 + r) h) else 0) = C (G.atLvl r hrD) + b r := by
          simp only [h0r, ↓reduceDIte]
          have heq : G.atLvl (0 + r) h0r = G.atLvl r hrD := by congr 1; omega
          rw [heq]; exact hC'eq r hrD
        rw [hC'r]
        simp only [a, hrD, ↓reduceDIte]
        by_cases hr0 : r = 0
        · subst hr0
          have h0d : (0 : Nat) ≠ d := by omega
          simp [hb0, h0d]
        · have hpow2 : 2 ≤ 2 ^ r := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          have hb_le : 2 * b r ≤ 2 ^ r * b r := Nat.mul_le_mul_right _ hpow2
          rw [Nat.mul_add]
          by_cases hrd : r = d
          · subst hrd
            have hCv : C (G.atLvl d hrD) = C v := by rw [hGv]
            rw [hCv]
            have h1pow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            have hsplit : C v + (2 ^ d - 1) * C v = 2 ^ d * C v := by
              calc C v + (2 ^ d - 1) * C v = 1 * C v + (2 ^ d - 1) * C v := by rw [Nat.one_mul]
                _ = (1 + (2 ^ d - 1)) * C v := (Nat.add_mul ..).symm
                _ = 2 ^ d * C v := by rw [Nat.add_sub_cancel' h1pow]
            simp only [↓reduceIte]
            omega
          · have ha_le : C (G.atLvl r hrD) ≤ 2 ^ r * C (G.atLvl r hrD) := by
              calc C (G.atLvl r hrD) = 1 * C (G.atLvl r hrD) := (Nat.one_mul _).symm
                _ ≤ 2 ^ r * C (G.atLvl r hrD) := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
            simp only [hrd, ↓reduceIte, Nat.add_zero]
            omega
      rw [finSum_add, finSum_delta (F.D + 1) d ((2 ^ d - 1) * C v) (by omega)] at hterm_ge
      have hmass_a : finSum (F.D + 1) (fun j => a j + 2 * b j) + U = 2 ^ F.D := by
        rw [← hmass]; exact hmass_eq
      change (2 ^ d - 1) * C v < F.N
      omega
  refine ⟨hcore, ?_, ?_⟩
  · intro v hvx hpos
    have hlt := hcore v hvx
    have hmul : 2 ^ F.jLevel v - 1 ≤ (2 ^ F.jLevel v - 1) * C v := by
      calc 2 ^ F.jLevel v - 1 = (2 ^ F.jLevel v - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (2 ^ F.jLevel v - 1) * C v := Nat.mul_le_mul_left _ hpos
    have hNle := F.N_derived_bounds.2.1
    exact Classical.byContradiction fun hgt => by
      have hge : F.L - 1 ≤ F.jLevel v := by omega
      have hpow : 2 ^ (F.L - 1) ≤ 2 ^ F.jLevel v := Nat.pow_le_pow_right (by omega) hge
      omega
  · apply F.sum_off_pole_lt_pow .x C
    intro v hvx
    have hlt := hcore v hvx
    have hd1 : 1 ≤ F.jLevel v := by
      cases hv0 : F.jLevel v with
      | zero => exact False.elim (hvx (F.eq_x_of_jLevel_zero hv0))
      | succ _ => omega
    have hpow2 : 2 ≤ 2 ^ F.jLevel v := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ F.jLevel v := Nat.pow_le_pow_right (by omega) hd1
    have hle : C v ≤ (2 ^ F.jLevel v - 1) * C v := by
      calc C v = 1 * C v := (Nat.one_mul _).symm
        _ ≤ (2 ^ F.jLevel v - 1) * C v := Nat.mul_le_mul_right _ (by omega)
    omega

theorem pole_concentration_x (C : F.FConfig) (hmass : F.fMass C = 2 ^ F.D)
    (hfail : ¬ F.FSolvable C .x) :
    (∀ v, v ≠ .s → (2 ^ (F.D - F.jLevel v) - 1) * C v < F.N) ∧
    (∀ v, v ≠ .s → 0 < C v → F.L + 1 ≤ F.jLevel v) ∧
    ((F.allVerts.filter (fun v => v != .s)).map C).sum < 2 ^ (F.L - 1) := by
  have hcore : ∀ v, v ≠ .s → (2 ^ (F.D - F.jLevel v) - 1) * C v < F.N := by
    intro v hvs
    by_cases hvx : v = .x
    · subst hvx
      by_cases hCx : C .x = 0
      · simp [hCx]; have := F.N_ge_four; omega
      · exact False.elim (hfail ⟨C, .refl C, by omega⟩)
    · have hlv_le := F.jLevel_le_D v
      have hd1 : 1 ≤ F.D - F.jLevel v := by
        by_cases hEq : F.jLevel v = F.D
        · exact False.elim (hvs (F.eq_s_of_jLevel_D hEq))
        · omega
      rcases F.exists_geoPath_through v with ⟨G, hGv⟩
      rcases F.level_project G C with ⟨C', b, U, hr', _, hbD, hU_lt, hC'eq, hmass_eq⟩
      rcases F.push_segDesc G F.D F.D (Nat.le_refl F.D) (Nat.le_refl F.D) C' with ⟨C₂, hr2, hpush⟩
      have hlast_x : G.atLvl (F.D - F.D) (by omega) = .x :=
        F.eq_x_of_jLevel_zero (G.lvl_eq (F.D - F.D) (by omega) |> fun h => by omega)
      rw [hlast_x] at hpush
      let fullSum := finSum (F.D + 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then C' (G.atLvl (F.D - r) h) else 0))
      have hfull_lt : fullSum < 2 ^ F.D :=
        Classical.byContradiction fun hge => by
          have hdiv1 : 1 ≤ fullSum / 2 ^ F.D :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
          exact hfail ⟨C₂, F.fReachable_trans hr' hr2, Nat.le_trans hdiv1 hpush⟩
      let d := F.D - F.jLevel v
      let a : Nat → Nat := fun j => if hj : j ≤ F.D then C (G.atLvl j hj) else 0
      have hterm_ge : finSum (F.D + 1) (fun r => a (F.D - r) + 2 * b (F.D - r) + (if r = d then (2 ^ d - 1) * C v else 0)) ≤ fullSum := by
        apply finSum_le
        intro r hr
        have hrD : F.D - r ≤ F.D := Nat.sub_le ..
        simp only [hrD, ↓reduceDIte, hC'eq (F.D - r) hrD]
        simp only [a, hrD, ↓reduceDIte]
        by_cases hr0 : r = 0
        · subst hr0
          have h0d : (0 : Nat) ≠ d := by omega
          simp [hbD, h0d]
        · have hpow2 : 2 ≤ 2 ^ r := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          have hb_le : 2 * b (F.D - r) ≤ 2 ^ r * b (F.D - r) := Nat.mul_le_mul_right _ hpow2
          rw [Nat.mul_add]
          by_cases hrd : r = d
          · subst hrd
            have heqv : F.D - d = F.jLevel v := by omega
            have hCv : C (G.atLvl (F.D - d) hrD) = C v := by
              have : G.atLvl (F.D - d) hrD = G.atLvl (F.jLevel v) (F.jLevel_le_D v) := by congr 1
              rw [this, hGv]
            rw [hCv]
            have h1pow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            have hsplit : C v + (2 ^ d - 1) * C v = 2 ^ d * C v := by
              calc C v + (2 ^ d - 1) * C v = 1 * C v + (2 ^ d - 1) * C v := by rw [Nat.one_mul]
                _ = (1 + (2 ^ d - 1)) * C v := (Nat.add_mul ..).symm
                _ = 2 ^ d * C v := by rw [Nat.add_sub_cancel' h1pow]
            simp only [↓reduceIte]
            omega
          · have ha_le : C (G.atLvl (F.D - r) hrD) ≤ 2 ^ r * C (G.atLvl (F.D - r) hrD) := by
              calc _ = 1 * _ := (Nat.one_mul _).symm
                _ ≤ _ := Nat.mul_le_mul_right _ Nat.one_le_two_pow
            simp only [hrd, ↓reduceIte, Nat.add_zero]
            omega
      rw [finSum_add, finSum_delta (F.D + 1) d ((2 ^ d - 1) * C v) (by omega)] at hterm_ge
      have hrev_ab : finSum (F.D + 1) (fun r => a (F.D - r) + 2 * b (F.D - r)) =
          finSum (F.D + 1) (fun j => a j + 2 * b j) := by
        simpa using finSum_rev (F.D + 1) (fun j => a j + 2 * b j)
      have hmass_a : finSum (F.D + 1) (fun j => a j + 2 * b j) + U = 2 ^ F.D := by
        rw [← hmass]; exact hmass_eq
      rw [hrev_ab] at hterm_ge
      change (2 ^ d - 1) * C v < F.N
      omega
  refine ⟨hcore, ?_, ?_⟩
  · intro v hvs hpos
    have hlt := hcore v hvs
    have hmul : 2 ^ (F.D - F.jLevel v) - 1 ≤ (2 ^ (F.D - F.jLevel v) - 1) * C v := by
      calc _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hpos
    have hNle := F.N_derived_bounds.2.1
    have hDdef : F.D = 2 * F.L - 1 := rfl
    have hL := F.hL3
    exact Classical.byContradiction fun hltL => by
      have hge : F.L - 1 ≤ F.D - F.jLevel v := by omega
      have hpow : 2 ^ (F.L - 1) ≤ 2 ^ (F.D - F.jLevel v) := Nat.pow_le_pow_right (by omega) hge
      omega
  · apply F.sum_off_pole_lt_pow .s C
    intro v hvs
    have hlt := hcore v hvs
    have hlv_le := F.jLevel_le_D v
    have hd1 : 1 ≤ F.D - F.jLevel v := by
      by_cases hEq : F.jLevel v = F.D
      · exact False.elim (hvs (F.eq_s_of_jLevel_D hEq))
      · omega
    have hpow2 : 2 ≤ 2 ^ (F.D - F.jLevel v) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (F.D - F.jLevel v) := Nat.pow_le_pow_right (by omega) hd1
    have hle : C v ≤ (2 ^ (F.D - F.jLevel v) - 1) * C v := by
      calc C v = 1 * C v := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega

-- ----------------------------------------------------------------------------
-- Delivery Budget Lemma
-- ----------------------------------------------------------------------------

def sumConfigs : List F.FConfig → F.FConfig
  | [] => fun _ => 0
  | c :: cs => F.fAdd c (sumConfigs cs)

/-- Stack a list of disjoint deliveries at a common meeting vertex `w`. -/
theorem stack_deliveries (o' w : F.JVert) (ds : List (F.FConfig × Nat))
    (hdeliv : ∀ d ∈ ds, ∃ D, F.FReachable (F.fAdd d.1 (F.fSingle o' d.2)) D ∧ 1 ≤ D w) :
    ∃ D, F.FReachable (F.fAdd (F.sumConfigs (ds.map Prod.fst)) (F.fSingle o' (ds.map Prod.snd).sum)) D ∧
      ds.length ≤ D w := by
  induction ds with
  | nil =>
    exact ⟨fun _ => 0, by
      have heq : F.fAdd (F.sumConfigs []) (F.fSingle o' 0) = fun _ => 0 := by
        funext z; simp [fAdd, sumConfigs, fSingle]
      simpa [heq] using FReachable.refl (fun _ => 0), Nat.le_refl 0⟩
  | cons d rest ih =>
    rcases hdeliv d (List.mem_cons_self ..) with ⟨D₁, hr₁, hw₁⟩
    rcases ih (fun x hx => hdeliv x (List.mem_cons_of_mem d hx)) with ⟨D₂, hr₂, hw₂⟩
    have hadd := F.fReachable_add hr₁ hr₂
    have heq : F.fAdd (F.fAdd d.1 (F.fSingle o' d.2))
        (F.fAdd (F.sumConfigs (rest.map Prod.fst)) (F.fSingle o' (rest.map Prod.snd).sum)) =
        F.fAdd (F.sumConfigs ((d :: rest).map Prod.fst)) (F.fSingle o' ((d :: rest).map Prod.snd).sum) := by
      funext z
      simp only [fAdd, sumConfigs, fSingle, List.map_cons, List.sum_cons]
      by_cases hzo : z = o' <;> simp [hzo] <;> omega
    rw [heq] at hadd
    refine ⟨F.fAdd D₁ D₂, hadd, ?_⟩
    simp only [fAdd, List.length_cons]
    omega

/-- General delivery-budget theorem at a fixed meeting vertex `w`. -/
theorem delivery_budget_win (o' w t' : F.JVert) (C : F.FConfig) (M : Nat)
    (hM_eq : C o' + M = 2 ^ F.D)
    (hpure : ∃ D, F.FReachable (F.fSingle o' (2 ^ F.L)) D ∧ 1 ≤ D w)
    (hfinal : ∃ D, F.FReachable (F.fSingle w (2 ^ (F.L - 1))) D ∧ 1 ≤ D t')
    (ds : List (F.FConfig × Nat))
    (hdeliv : ∀ d ∈ ds, ∃ D, F.FReachable (F.fAdd d.1 (F.fSingle o' d.2)) D ∧ 1 ≤ D w)
    (hdisj : ∀ v, v ≠ o' → F.sumConfigs (ds.map Prod.fst) v ≤ C v)
    (hno_pole : F.sumConfigs (ds.map Prod.fst) o' = 0)
    (hslots : ds.length ≤ 2 ^ (F.L - 1))
    (hsaving : (ds.map Prod.snd).sum + M ≤ ds.length * 2 ^ F.L) :
    F.FSolvable C t' := by
  let rem := 2 ^ (F.L - 1) - ds.length
  let pureDs : List (F.FConfig × Nat) := List.replicate rem (fun _ => 0, 2 ^ F.L)
  let allDs := ds ++ pureDs
  have hall_deliv : ∀ d ∈ allDs, ∃ D, F.FReachable (F.fAdd d.1 (F.fSingle o' d.2)) D ∧ 1 ≤ D w := by
    intro d hd
    rcases List.mem_append.mp hd with hd1 | hd2
    · exact hdeliv d hd1
    · rcases List.mem_replicate.mp hd2 with ⟨_, rfl⟩
      rcases hpure with ⟨D, hr, hw⟩
      have heq : F.fAdd (fun _ => 0) (F.fSingle o' (2 ^ F.L)) = F.fSingle o' (2 ^ F.L) := by
        funext z; simp [fAdd]
      refine ⟨D, ?_, hw⟩
      dsimp only
      rw [heq]
      exact hr
  rcases F.stack_deliveries o' w allDs hall_deliv with ⟨D_mid, hr_mid, hw_mid⟩
  have hlen_all : allDs.length = 2 ^ (F.L - 1) := by
    simp only [allDs, pureDs, List.length_append, List.length_replicate, rem]
    omega
  rw [hlen_all] at hw_mid
  -- Show starting stock of `allDs` is pointwise ≤ C!
  have hsum_pure_cfg : ∀ (k : Nat) (z : F.JVert),
      F.sumConfigs ((List.replicate k ((fun _ => 0 : F.FConfig), 2 ^ F.L)).map Prod.fst) z = 0 := by
    intro k z
    induction k with
    | zero => simp [sumConfigs]
    | succ m ihm =>
      rw [List.replicate_succ, List.map_cons, sumConfigs, fAdd, ihm]
  have hsum_pure_pile : ∀ (k : Nat),
      ((List.replicate k ((fun _ => 0 : F.FConfig), 2 ^ F.L)).map Prod.snd).sum = k * 2 ^ F.L := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [List.replicate_succ, List.map_cons, List.sum_cons, ihm, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hsum_append_cfg : ∀ (l₁ l₂ : List F.FConfig) (z : F.JVert),
      F.sumConfigs (l₁ ++ l₂) z = F.sumConfigs l₁ z + F.sumConfigs l₂ z := by
    intro l₁ l₂ z
    induction l₁ with
    | nil => simp [sumConfigs]
    | cons a t ihl => simp [sumConfigs, fAdd, ihl]; omega
  have hpowD : 2 ^ F.D = 2 ^ (F.L - 1) * 2 ^ F.L := by
    have hD : F.D = (F.L - 1) + F.L := by unfold IncidenceSystem.D; have := F.hL3; omega
    rw [hD, Nat.pow_add]
  have hpile_le : (allDs.map Prod.snd).sum ≤ C o' := by
    simp only [allDs, pureDs, List.map_append, List.sum_append, hsum_pure_pile]
    have hmul : ds.length * 2 ^ F.L + rem * 2 ^ F.L = 2 ^ (F.L - 1) * 2 ^ F.L := by
      rw [← Nat.add_mul]
      have : ds.length + rem = 2 ^ (F.L - 1) := by omega
      rw [this]
    omega
  have hle_C : F.fLe (F.fAdd (F.sumConfigs (allDs.map Prod.fst)) (F.fSingle o' (allDs.map Prod.snd).sum)) C := by
    intro z
    simp only [fAdd, allDs, pureDs, List.map_append, hsum_append_cfg, hsum_pure_cfg, Nat.add_zero]
    by_cases hzo : z = o'
    · subst hzo; simp only [hno_pole, Nat.zero_add, fSingle, ↓reduceIte]
      simpa [allDs, pureDs] using hpile_le
    · simp only [fSingle, hzo, ↓reduceIte, Nat.add_zero]
      exact hdisj z hzo
  -- Combine: C → D_mid' (≥ 2^(L-1) at w) → D_end (≥ 1 at t')
  rcases F.fReachable_mono hle_C hr_mid with ⟨D_mid', hr_mid', hle_mid⟩
  have hw_mid' : 2 ^ (F.L - 1) ≤ D_mid' w := Nat.le_trans hw_mid (hle_mid w)
  have hle_final : F.fLe (F.fSingle w (2 ^ (F.L - 1))) D_mid' := by
    intro z
    by_cases hzw : z = w
    · subst hzw; simp [fSingle, hw_mid']
    · simp [fSingle, hzw]
  rcases hfinal with ⟨D_end, hr_end, ht_end⟩
  rcases F.fReachable_mono hle_final hr_end with ⟨D_end', hr_end', hle_end⟩
  exact ⟨D_end', F.fReachable_trans hr_mid' hr_end', Nat.le_trans ht_end (hle_end t')⟩

-- ----------------------------------------------------------------------------
-- Target x (pile at s)
-- ----------------------------------------------------------------------------

theorem factor_target_x_solvable (C : F.FConfig) (hmass : F.fMass C = 2 ^ F.D) :
    F.FSolvable C .x := by
  refine Classical.byContradiction fun hfail => ?_
  rcases F.pole_concentration_x C hmass hfail with ⟨_, hlv_hi, hM_lt⟩
  let offS := F.allVerts.filter (fun v => v != .s)
  let M := (offS.map C).sum
  have hM_eq : C .s + M = 2 ^ F.D := by
    have hpart := list_sum_partition F.allVerts (fun v => v == .s) C
    have hs_part : ((F.allVerts.filter (fun v => v == .s)).map C).sum = C .s := by
      have hfilt : F.allVerts.filter (fun v => v == .s) = [.s] := by
        have hnd := F.allVerts_nodup.filter (fun v => v == .s)
        have hm : ∀ v, v ∈ F.allVerts.filter (fun v => v == .s) ↔ v = .s := by
          intro v; rw [List.mem_filter, beq_iff_eq]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ F.allVerts_complete .s, h⟩⟩
        cases hl : F.allVerts.filter (fun v => v == .s) with
        | nil => have := (hm .s).mpr rfl; rw [hl] at this; cases this
        | cons a t =>
          have ha := (hm a).mp (by rw [hl]; exact List.mem_cons_self ..)
          subst ha
          cases t with
          | nil => rfl
          | cons b _ =>
            have hb := (hm b).mp (by rw [hl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [hl] at hnd; exact False.elim ((List.nodup_cons.mp hnd).1 (hb ▸ List.mem_cons_self ..))
      rw [hfilt]; simp
    have hnot : F.allVerts.filter (fun v => !(v == .s)) = offS := by
      apply List.filter_congr; intro v _; simp [bne]
    unfold fMass at hmass
    rw [hpart, hs_part, hnot] at hmass
    exact hmass
  have hL := F.hL3
  let w : F.JVert := .v F.topArm (F.L - 1) (by omega) (Nat.le_refl _)
  rcases F.exists_mask with ⟨A₀⟩
  let G₀ := F.mkGeoPath F.topArm A₀ (F.top_in_all A₀)
  have hG0w : G₀.atLvl (F.L - 1) (by unfold IncidenceSystem.D; omega) = w := by
    have h0 : F.L - 1 ≠ 0 := by omega
    simp [G₀, mkGeoPath, h0, w]
  have hG0s : G₀.atLvl F.D (Nat.le_refl F.D) = .s :=
    F.eq_s_of_jLevel_D (G₀.lvl_eq F.D (Nat.le_refl F.D))
  have hG0x : G₀.atLvl 0 (by omega) = .x :=
    F.eq_x_of_jLevel_zero (G₀.lvl_eq 0 (by omega))
  -- Pure pile delivery s → w (length L)
  have hpure : ∃ D, F.FReachable (F.fSingle .s (2 ^ F.L)) D ∧ 1 ≤ D w := by
    rcases F.push_segDesc G₀ F.D F.L (by unfold IncidenceSystem.D; omega) (Nat.le_refl F.D)
        (F.fSingle .s (2 ^ F.L)) with ⟨D, hr, hbound⟩
    have hDw : F.D - F.L = F.L - 1 := by unfold IncidenceSystem.D; omega
    have hw_eq : G₀.atLvl (F.D - F.L) (by omega) = w := by
      have : G₀.atLvl (F.D - F.L) (by omega) = G₀.atLvl (F.L - 1) (by unfold IncidenceSystem.D; omega) := by
        congr 1
      rw [this, hG0w]
    rw [hw_eq] at hbound
    have hterm0 : 2 ^ F.L ≤ finSum (F.L + 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then F.fSingle .s (2 ^ F.L) (G₀.atLvl (F.D - r) h) else 0)) := by
      have h0 := finSum_single_le (n := F.L + 1) (j := 0) (by omega)
        (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then F.fSingle .s (2 ^ F.L) (G₀.atLvl (F.D - r) h) else 0))
      simpa [hG0s, fSingle] using h0
    have hdiv1 : 1 ≤ finSum (F.L + 1) (fun r => 2 ^ r * (if h : F.D - r ≤ F.D then F.fSingle .s (2 ^ F.L) (G₀.atLvl (F.D - r) h) else 0)) / 2 ^ F.L :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hterm0)
    exact ⟨D, hr, Nat.le_trans hdiv1 hbound⟩
  -- Final push w → x (length L - 1)
  have hfinal : ∃ D, F.FReachable (F.fSingle w (2 ^ (F.L - 1))) D ∧ 1 ≤ D .x := by
    rcases F.push_segDesc G₀ (F.L - 1) (F.L - 1) (Nat.le_refl _) (by unfold IncidenceSystem.D; omega)
        (F.fSingle w (2 ^ (F.L - 1))) with ⟨D, hr, hbound⟩
    have hx_eq : G₀.atLvl (F.L - 1 - (F.L - 1)) (by omega) = .x := by
      have : F.L - 1 - (F.L - 1) = 0 := Nat.sub_self _
      simpa [this] using hG0x
    rw [hx_eq] at hbound
    let termF : Nat → Nat := fun r => 2 ^ r * (if h : F.L - 1 - r ≤ F.D then F.fSingle w (2 ^ (F.L - 1)) (G₀.atLvl (F.L - 1 - r) h) else 0)
    have hterm0 : 2 ^ (F.L - 1) ≤ finSum (F.L - 1 + 1) termF := by
      have h0 := finSum_single_le (n := F.L - 1 + 1) (j := 0) (by omega) termF
      have hFL : F.L - 1 - 0 ≤ F.D := by unfold IncidenceSystem.D; omega
      have ht0_val : termF 0 = 2 ^ (F.L - 1) := by
        simp only [termF, Nat.pow_zero, Nat.one_mul, hFL, ↓reduceDIte]
        have heq : G₀.atLvl (F.L - 1 - 0) hFL = w := by simpa using hG0w
        rw [heq]; simp [fSingle]
      omega
    have hdiv1 : 1 ≤ finSum (F.L - 1 + 1) termF / 2 ^ (F.L - 1) :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hterm0)
    exact ⟨D, hr, Nat.le_trans hdiv1 hbound⟩
  -- Build one delivery per individual helper pebble!
  let ds : List (F.FConfig × Nat) :=
    offS.flatMap fun v => List.replicate (C v) (F.fSingle v 1, 2 ^ F.L - 2 ^ (F.D - F.jLevel v))
  have hdeliv : ∀ d ∈ ds, ∃ D, F.FReachable (F.fAdd d.1 (F.fSingle .s d.2)) D ∧ 1 ≤ D w := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨v, hv_off, hv_rep⟩
    rcases List.mem_replicate.mp hv_rep with ⟨hCv_ne, rfl⟩
    have hvs : v ≠ .s := by have := (List.mem_filter.mp hv_off).2; simpa using this
    have hCv_pos : 0 < C v := by omega
    have hv_hi : F.L + 1 ≤ F.jLevel v := hlv_hi v hvs hCv_pos
    have hv_le := F.jLevel_le_D v
    have hDdef : F.D = 2 * F.L - 1 := rfl
    cases hv : v with
    | x => simp [hv, IncidenceSystem.jLevel] at hv_hi
    | v _ j _ hj2 => simp [hv, IncidenceSystem.jLevel] at hv_hi; omega
    | s => exact False.elim (hvs hv)
    | a A ℓ hℓ1 hℓ2 =>
      let G := F.mkGeoPath F.topArm A (F.top_in_all A)
      have hGs : G.atLvl F.D (Nat.le_refl F.D) = .s :=
        F.eq_s_of_jLevel_D (G.lvl_eq F.D (Nat.le_refl F.D))
      have hGw : G.atLvl (F.L - 1) (by omega) = w := by
        have h0 : F.L - 1 ≠ 0 := by omega
        simp [G, mkGeoPath, h0, w]
      have hGv : G.atLvl ℓ (by omega) = .a A ℓ hℓ1 hℓ2 := by
        have h0 : ℓ ≠ 0 := by omega
        have hlo : ¬ ℓ ≤ F.L - 1 := by omega
        simp [G, mkGeoPath, h0, hlo, hℓ2]
      let j := F.D - ℓ
      have hj1 : 1 ≤ j := by omega
      have hjL : j < F.L := by simp [hv, IncidenceSystem.jLevel] at hv_hi; omega
      let cfg := F.fAdd (F.fSingle (.a A ℓ hℓ1 hℓ2) 1) (F.fSingle .s (2 ^ F.L - 2 ^ j))
      rcases F.push_segDesc G F.D F.L (by omega) (Nat.le_refl F.D) cfg with ⟨D, hr, hbound⟩
      have hw_eq : G.atLvl (F.D - F.L) (by omega) = w := by
        have : G.atLvl (F.D - F.L) (by omega) = G.atLvl (F.L - 1) (by omega) := by congr 1; omega
        rw [this, hGw]
      rw [hw_eq] at hbound
      let termFn : Nat → Nat := fun r => 2 ^ r * (if h : F.D - r ≤ F.D then cfg (G.atLvl (F.D - r) h) else 0)
      have h0j_le : termFn 0 + termFn j ≤ finSum (F.L + 1) termFn := by
        have hsplit := finSum_succ_shift F.L termFn
        have hjs : termFn j ≤ finSum F.L (fun r => termFn (r + 1)) := by
          have hs := finSum_single_le (n := F.L) (j := j - 1) (by omega) (fun r => termFn (r + 1))
          have heq : j - 1 + 1 = j := by omega
          simpa [heq] using hs
        omega
      have ht0 : 2 ^ F.L - 2 ^ j ≤ termFn 0 := by
        simp only [termFn, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, Nat.le_refl, ↓reduceDIte, hGs, cfg, fAdd, fSingle, ↓reduceIte]
        omega
      have htj : 2 ^ j ≤ termFn j := by
        have hDj : F.D - j = ℓ := by omega
        have hGj : G.atLvl (F.D - j) (by omega) = .a A ℓ hℓ1 hℓ2 := by
          have : G.atLvl (F.D - j) (by omega) = G.atLvl ℓ (by omega) := by congr 1
          rw [this, hGv]
        have hleD : F.D - j ≤ F.D := Nat.sub_le ..
        simp only [termFn, hleD, ↓reduceDIte, hGj, cfg, fAdd, fSingle, ↓reduceIte]
        have h1le : 1 ≤ 1 + (if IncidenceSystem.JVert.a A ℓ hℓ1 hℓ2 = .s then 2 ^ F.L - 2 ^ j else 0) := by omega
        calc 2 ^ j = 2 ^ j * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ j * _ := Nat.mul_le_mul_left _ h1le
      have hpow_le : 2 ^ j ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
      have hsum_ge : 2 ^ F.L ≤ finSum (F.L + 1) termFn := by omega
      have hdiv1 : 1 ≤ finSum (F.L + 1) termFn / 2 ^ F.L :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hsum_ge)
      exact ⟨D, hr, Nat.le_trans hdiv1 hbound⟩
  -- Check lengths, disjointness, and savings!
  have hds_len : ds.length = M := by
    simp only [ds, M, length_flatMap_eq_sum]
    congr 1; apply List.map_congr_left; intro v _; simp
  have hsum_cfgs : ∀ z, F.sumConfigs (ds.map Prod.fst) z = if z = .s then 0 else C z := by
    have hflat_cfg : ∀ (l : List F.JVert) (z : F.JVert), l.Nodup →
        F.sumConfigs ((l.flatMap fun v => List.replicate (C v) (F.fSingle v 1, 2 ^ F.L - 2 ^ (F.D - F.jLevel v))).map Prod.fst) z =
        if z ∈ l then C z else 0 := by
      intro l z hnd
      induction l with
      | nil => simp [sumConfigs]
      | cons v vs ih =>
        have hnd' := List.nodup_cons.mp hnd
        have hsum_app : ∀ (a b : List F.FConfig), F.sumConfigs (a ++ b) z = F.sumConfigs a z + F.sumConfigs b z := by
          intro a b; induction a with
          | nil => simp [sumConfigs]
          | cons _ _ iha => simp [sumConfigs, fAdd, iha]; omega
        have hrep_sum : ∀ (k : Nat),
            F.sumConfigs ((List.replicate k (F.fSingle v 1, 2 ^ F.L - 2 ^ (F.D - F.jLevel v))).map Prod.fst) z =
            if z = v then k else 0 := by
          intro k; induction k with
          | zero => simp [sumConfigs]
          | succ m ihm =>
            rw [List.replicate_succ, List.map_cons, sumConfigs, fAdd, ihm]
            by_cases hzv : z = v <;> simp [fSingle, hzv] <;> omega
        rw [List.flatMap_cons, List.map_append, hsum_app, hrep_sum, ih hnd'.2]
        by_cases hzv : z = v
        · subst hzv; simp [hnd'.1]
        · simp [hzv]
    intro z
    rw [hflat_cfg offS z (F.allVerts_nodup.filter _)]
    have hmem : z ∈ offS ↔ z ≠ .s := by
      simp only [offS, List.mem_filter, bne_iff_ne]
      exact ⟨fun h => h.2, fun h => ⟨F.allVerts_complete z, h⟩⟩
    by_cases hzs : z = .s
    · subst hzs
      have hnot : (.s : F.JVert) ∉ offS := fun hm => (hmem.mp hm) rfl
      simp [hnot]
    · have hyes : z ∈ offS := hmem.mpr hzs
      simp [hzs, hyes]
  have hsaving : (ds.map Prod.snd).sum + M ≤ ds.length * 2 ^ F.L := by
    -- Every element of ds has snd = 2^L - 2^(D - jLevel v) ≤ 2^L - 2, so snd + 2 ≤ 2^L!
    have hstep : ∀ (l : List F.JVert), (∀ v ∈ l, v ≠ .s) →
        ((l.flatMap fun v => List.replicate (C v) (F.fSingle v 1, 2 ^ F.L - 2 ^ (F.D - F.jLevel v))).map Prod.snd).sum +
        (l.map C).sum ≤ (l.map C).sum * 2 ^ F.L := by
      intro l hl
      induction l with
      | nil => simp
      | cons v vs ih =>
        have hvs := hl v (List.mem_cons_self ..)
        have hrec := ih (fun w hw => hl w (List.mem_cons_of_mem v hw))
        have hrep_p : ∀ (k a : Nat),
            ((List.replicate k (F.fSingle v 1, a)).map Prod.snd).sum = k * a := by
          intro k a; induction k with
          | zero => simp
          | succ m ihm =>
            rw [List.replicate_succ, List.map_cons, List.sum_cons, ihm, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [List.flatMap_cons, List.map_append, List.sum_append, hrep_p]
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        by_cases hCv : C v = 0
        · simp only [hCv, Nat.zero_mul, Nat.zero_add]; omega
        · have hv_hi := hlv_hi v hvs (by omega)
          have hDdef : F.D = 2 * F.L - 1 := rfl
          have hj1 : 1 ≤ F.D - F.jLevel v := by
            have := F.jLevel_le_D v
            by_cases hEq : F.jLevel v = F.D
            · exact False.elim (hvs (F.eq_s_of_jLevel_D hEq))
            · omega
          have hjL : F.D - F.jLevel v < F.L := by omega
          have h2le : 2 ≤ 2 ^ (F.D - F.jLevel v) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (F.D - F.jLevel v) := Nat.pow_le_pow_right (by omega) hj1
          have hpowle : 2 ^ (F.D - F.jLevel v) ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
          have hone : (2 ^ F.L - 2 ^ (F.D - F.jLevel v)) + 1 ≤ 2 ^ F.L := by omega
          have hmul : C v * (2 ^ F.L - 2 ^ (F.D - F.jLevel v)) + C v ≤ C v * 2 ^ F.L := by
            calc _ = C v * ((2 ^ F.L - 2 ^ (F.D - F.jLevel v)) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ C v * 2 ^ F.L := Nat.mul_le_mul_left _ hone
          omega
    rw [hds_len]
    exact hstep offS (fun v hv => by have := (List.mem_filter.mp hv).2; simpa using this)
  exact hfail (F.delivery_budget_win .s w .x C M hM_eq hpure hfinal ds hdeliv
    (fun v hvs => by rw [hsum_cfgs]; simp [hvs])
    (by rw [hsum_cfgs]; simp)
    (by rw [hds_len]; exact Nat.le_of_lt hM_lt)
    hsaving)

-- ----------------------------------------------------------------------------
-- Target s (pile at x) — Single-arm pairing + Half-Coverage Lemma
-- ----------------------------------------------------------------------------

/-- Partition any list of levels into consecutive pairs plus at most one leftover singleton. -/
def pairUp : List Nat → List (Nat × Nat) × Option Nat
  | [] => ([], none)
  | [a] => ([], some a)
  | a :: b :: rest =>
    let res := pairUp rest
    ((a, b) :: res.1, res.2)

theorem pairUp_count (ls : List Nat) :
    2 * (pairUp ls).1.length + (if (pairUp ls).2.isSome then 1 else 0) = ls.length := by
  match ls with
  | [] => simp [pairUp]
  | [_] => simp [pairUp]
  | a :: b :: rest =>
    have ih := pairUp_count rest
    have h1 : (pairUp (a :: b :: rest)).1.length = (pairUp rest).1.length + 1 := by
      simp [pairUp]
    have h2 : (pairUp (a :: b :: rest)).2 = (pairUp rest).2 := by
      simp [pairUp]
    rw [h1, h2, List.length_cons, List.length_cons]
    omega
termination_by ls.length

theorem pairUp_ordered (ls : List Nat) (hord : ls.Pairwise (· ≤ ·)) :
    ∀ p ∈ (pairUp ls).1, p.1 ≤ p.2 := by
  match ls with
  | [] => intro p hp; simp [pairUp] at hp
  | [_] => intro p hp; simp [pairUp] at hp
  | a :: b :: rest =>
    have h1 := List.pairwise_cons.mp hord
    have h2 := List.pairwise_cons.mp h1.2
    have ih := pairUp_ordered rest h2.2
    intro p hp
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hpr
    · exact h1.1 b (List.mem_cons_self ..)
    · exact ih p hpr
termination_by ls.length

theorem pairUp_mem_in (ls : List Nat) (P : Nat → Prop) (hP : ∀ x ∈ ls, P x) :
    (∀ p ∈ (pairUp ls).1, P p.1 ∧ P p.2) ∧ (∀ s, (pairUp ls).2 = some s → P s) := by
  match ls with
  | [] => simp [pairUp]
  | [a] =>
    simp only [pairUp, List.not_mem_nil, false_implies, implies_true, Option.some.injEq, true_and]
    intro s hs; subst hs; exact hP a (List.mem_cons_self ..)
  | a :: b :: rest =>
    have ih := pairUp_mem_in rest P (fun x hx => hP x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [pairUp, List.mem_cons] at hp
      rcases hp with rfl | hpr
      · exact ⟨hP a (List.mem_cons_self ..), hP b (List.mem_cons_of_mem a (List.mem_cons_self ..))⟩
      · exact ih.1 p hpr
    · intro s hs
      exact ih.2 s hs
termination_by ls.length

/-- Multiset conservation of `pairUp`: counting occurrences of any `ℓ` across all pairs
    and the optional singleton equals `ls.count ℓ`! -/
theorem pairUp_freq (ls : List Nat) (ℓ : Nat) :
    ((pairUp ls).1.map (fun p => (if ℓ = p.1 then 1 else 0) + (if ℓ = p.2 then 1 else 0))).sum +
    (match (pairUp ls).2 with | some s => if ℓ = s then 1 else 0 | none => 0) =
    ls.count ℓ := by
  match ls with
  | [] => simp [pairUp]
  | [a] =>
    simp only [pairUp, List.map_nil, List.sum_nil, Nat.zero_add]
    by_cases h : ℓ = a
    · subst h; simp
    · simp [h, List.count_cons_of_ne (Ne.symm h)]
  | a :: b :: rest =>
    have ih := pairUp_freq rest ℓ
    simp only [pairUp, List.map_cons, List.sum_cons]
    have hc1 : (a :: b :: rest).count ℓ = (if ℓ = a then 1 else 0) + (b :: rest).count ℓ := by
      by_cases h : ℓ = a
      · subst h; simp; omega
      · simp [h, List.count_cons_of_ne (Ne.symm h)]
    have hc2 : (b :: rest).count ℓ = (if ℓ = b then 1 else 0) + rest.count ℓ := by
      by_cases h : ℓ = b
      · subst h; simp; omega
      · simp [h, List.count_cons_of_ne (Ne.symm h)]
    omega
termination_by ls.length

/-- Single-arm pair delivery to `w = a_{A, L}` using `2^L - 2^ℓ₁` pile pebbles. -/
theorem pair_delivery_to_mask (A : F.Mask) (r : F.Arm)
    (ℓ₁ ℓ₂ : Nat) (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ ≤ ℓ₂) (h2 : ℓ₂ ≤ F.L - 2) :
    let hL := F.hL3
    let v1 : F.JVert := .v r ℓ₁ h1 (by omega)
    let v2 : F.JVert := .v r ℓ₂ (by omega) (by omega)
    let w : F.JVert := .a A F.L (Nat.le_refl _) (by unfold IncidenceSystem.D; omega)
    ∃ D, F.FReachable
      (F.fAdd (F.fAdd (F.fSingle v1 1) (F.fSingle v2 1)) (F.fSingle .x (2 ^ F.L - 2 ^ ℓ₁))) D ∧
      1 ≤ D w := by
  intro hL v1 v2 w
  -- Split pile: pa = 2^ℓ₂ - 2^ℓ₁, pb = 2^L - 2^ℓ₂
  let pa := 2 ^ ℓ₂ - 2 ^ ℓ₁
  let pb := 2 ^ F.L - 2 ^ ℓ₂
  have hpow12 : 2 ^ ℓ₁ ≤ 2 ^ ℓ₂ := Nat.pow_le_pow_right (by omega) h12
  have hpow2L : 2 ^ ℓ₂ ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
  have hp_split : 2 ^ F.L - 2 ^ ℓ₁ = pa + pb := by omega
  have hdecomp : F.fAdd (F.fAdd (F.fSingle v1 1) (F.fSingle v2 1)) (F.fSingle .x (2 ^ F.L - 2 ^ ℓ₁)) =
      F.fAdd (F.fAdd (F.fAdd (F.fSingle v1 1) (F.fSingle v2 1)) (F.fSingle .x pa)) (F.fSingle .x pb) := by
    funext z; simp only [fAdd, fSingle, hp_split]; by_cases hz : z = .x <;> simp [hz] <;> omega
  -- Phase 1: concentrate 2 pebbles at v2 using arm r geodesic!
  rcases F.arm_has_mask r with ⟨Ar, hin_r⟩
  let Gr := F.mkGeoPath r Ar hin_r
  have hGrx : Gr.atLvl 0 (by omega) = .x := F.eq_x_of_jLevel_zero (Gr.lvl_eq 0 (by omega))
  have hGr1 : Gr.atLvl ℓ₁ (by unfold IncidenceSystem.D; omega) = v1 := by
    have h0 : ℓ₁ ≠ 0 := by omega
    have hlo : ℓ₁ ≤ F.L - 1 := by omega
    simp [Gr, mkGeoPath, h0, hlo, v1]
  have hGr2 : Gr.atLvl ℓ₂ (by unfold IncidenceSystem.D; omega) = v2 := by
    have h0 : ℓ₂ ≠ 0 := by omega
    have hlo : ℓ₂ ≤ F.L - 1 := by omega
    simp [Gr, mkGeoPath, h0, hlo, v2]
  let cfg1 := F.fAdd (F.fAdd (F.fSingle v1 1) (F.fSingle v2 1)) (F.fSingle .x pa)
  rcases F.push_segAsc Gr 0 ℓ₂ (by unfold IncidenceSystem.D; omega) cfg1 with ⟨D₁, hr₁, hbound1⟩
  have hGr2' : Gr.atLvl (0 + ℓ₂) (by unfold IncidenceSystem.D; omega) = v2 := by simpa using hGr2
  rw [hGr2'] at hbound1
  let term1 : Nat → Nat := fun j => 2 ^ j * (if h : 0 + j ≤ F.D then cfg1 (Gr.atLvl (0 + j) h) else 0)
  have hsum1_ge : 2 * 2 ^ ℓ₂ ≤ finSum (ℓ₂ + 1) term1 := by
    by_cases heq : ℓ₁ = ℓ₂
    · subst heq
      have hlast := finSum_single_le (n := ℓ₁ + 1) (j := ℓ₁) (by omega) term1
      have hv_eq : v1 = v2 := rfl
      have h0ℓ : 0 + ℓ₁ ≤ F.D := by unfold IncidenceSystem.D; omega
      have hval : 2 * 2 ^ ℓ₁ ≤ term1 ℓ₁ := by
        have hG2' : Gr.atLvl (0 + ℓ₁) h0ℓ = v2 := by simpa using hGr2
        simp only [term1, h0ℓ, ↓reduceDIte, hG2', cfg1, fAdd, fSingle, hv_eq, ↓reduceIte]
        have h2le : 2 ≤ 1 + 1 + (if v2 = .x then pa else 0) := by omega
        calc 2 * 2 ^ ℓ₁ = 2 ^ ℓ₁ * 2 := Nat.mul_comm ..
          _ ≤ 2 ^ ℓ₁ * _ := Nat.mul_le_mul_left _ h2le
      omega
    · have hlt : ℓ₁ < ℓ₂ := by omega
      have hsplit1 : finSum (ℓ₂ + 1) term1 = finSum ℓ₂ term1 + term1 ℓ₂ := rfl
      have hsplit0 := finSum_succ_shift (ℓ₂ - 1) term1
      have hℓ2_eq : (ℓ₂ - 1) + 1 = ℓ₂ := by omega
      rw [hℓ2_eq] at hsplit0
      have ht1_le : term1 ℓ₁ ≤ finSum (ℓ₂ - 1) (fun j => term1 (j + 1)) := by
        have hs := finSum_single_le (n := ℓ₂ - 1) (j := ℓ₁ - 1) (by omega) (fun j => term1 (j + 1))
        have hidx : ℓ₁ - 1 + 1 = ℓ₁ := by omega
        simpa [hidx] using hs
      have ht0 : pa ≤ term1 0 := by
        simp only [term1, Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.zero_le, ↓reduceDIte, hGrx, cfg1, fAdd, fSingle, ↓reduceIte]
        omega
      have ht1 : 2 ^ ℓ₁ ≤ term1 ℓ₁ := by
        have h0ℓ : 0 + ℓ₁ ≤ F.D := by unfold IncidenceSystem.D; omega
        have hG1' : Gr.atLvl (0 + ℓ₁) h0ℓ = v1 := by simpa using hGr1
        simp only [term1, h0ℓ, ↓reduceDIte, hG1', cfg1, fAdd, fSingle, ↓reduceIte]
        have h1le : 1 ≤ 1 + (if v1 = v2 then 1 else 0) + (if v1 = .x then pa else 0) := by omega
        calc 2 ^ ℓ₁ = 2 ^ ℓ₁ * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ ℓ₁ * _ := Nat.mul_le_mul_left _ h1le
      have ht2 : 2 ^ ℓ₂ ≤ term1 ℓ₂ := by
        have h0ℓ : 0 + ℓ₂ ≤ F.D := by unfold IncidenceSystem.D; omega
        have hG2' : Gr.atLvl (0 + ℓ₂) h0ℓ = v2 := by simpa using hGr2
        simp only [term1, h0ℓ, ↓reduceDIte, hG2', cfg1, fAdd, fSingle, ↓reduceIte]
        have h1le : 1 ≤ (if v2 = v1 then 1 else 0) + 1 + (if v2 = .x then pa else 0) := by omega
        calc 2 ^ ℓ₂ = 2 ^ ℓ₂ * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ ℓ₂ * _ := Nat.mul_le_mul_left _ h1le
      omega
  have h2_at_v2 : 2 ≤ D₁ v2 := by
    have hdiv2 : 2 ≤ finSum (ℓ₂ + 1) term1 / 2 ^ ℓ₂ :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hsum1_ge
    exact Nat.le_trans hdiv2 hbound1
  -- Phase 2a: Lateral move v2 → v_{topArm, ℓ₂} if r ≠ topArm, else keep 1 at v_{topArm, ℓ₂}!
  let vTop : F.JVert := .v F.topArm ℓ₂ (by omega) (by omega)
  have hphase2a : ∃ D₂, F.FReachable D₁ D₂ ∧ 1 ≤ D₂ vTop := by
    by_cases hr_top : r = F.topArm
    · subst hr_top
      exact ⟨D₁, .refl D₁, by change 1 ≤ D₁ v2; omega⟩
    · have hne : v2 ≠ vTop := by intro h; injection h with h1; exact hr_top h1
      have hlat : F.JEdge v2 vTop := Or.inl ⟨hne, rfl⟩
      refine ⟨F.edgeTransfer D₁ v2 vTop 1, F.fReachable_edge_moves hlat D₁ 1 (by omega), ?_⟩
      simp [edgeTransfer, hne.symm]
  rcases hphase2a with ⟨D₂, hr₂, hvTop⟩
  -- Phase 2b: Combine 1 at vTop with pb = 2^L - 2^ℓ₂ at x along topArm → a_{A, L}!
  let Gtop := F.mkGeoPath F.topArm A (F.top_in_all A)
  have hGtx : Gtop.atLvl 0 (by omega) = .x := F.eq_x_of_jLevel_zero (Gtop.lvl_eq 0 (by omega))
  have hGtv : Gtop.atLvl ℓ₂ (by unfold IncidenceSystem.D; omega) = vTop := by
    have h0 : ℓ₂ ≠ 0 := by omega
    have hlo : ℓ₂ ≤ F.L - 1 := by omega
    simp [Gtop, mkGeoPath, h0, hlo, vTop]
  have hGtw : Gtop.atLvl F.L (by unfold IncidenceSystem.D; omega) = w := by
    have h0 : F.L ≠ 0 := by omega
    have hlo : ¬ F.L ≤ F.L - 1 := by omega
    have hhi : F.L ≤ F.D - 1 := by unfold IncidenceSystem.D; omega
    simp [Gtop, mkGeoPath, h0, hlo, hhi, w]
  let cfg2 := F.fAdd (F.fSingle vTop 1) (F.fSingle .x pb)
  rcases F.push_segAsc Gtop 0 F.L (by unfold IncidenceSystem.D; omega) cfg2 with ⟨D₃, hr₃, hbound3⟩
  have hGtw' : Gtop.atLvl (0 + F.L) (by unfold IncidenceSystem.D; omega) = w := by simpa using hGtw
  rw [hGtw'] at hbound3
  let term2 : Nat → Nat := fun j => 2 ^ j * (if h : 0 + j ≤ F.D then cfg2 (Gtop.atLvl (0 + j) h) else 0)
  have h0v_le : term2 0 + term2 ℓ₂ ≤ finSum (F.L + 1) term2 := by
    have hsplit0 := finSum_succ_shift F.L term2
    have hv_le : term2 ℓ₂ ≤ finSum F.L (fun j => term2 (j + 1)) := by
      have hs := finSum_single_le (n := F.L) (j := ℓ₂ - 1) (by omega) (fun j => term2 (j + 1))
      have hidx : ℓ₂ - 1 + 1 = ℓ₂ := by omega
      simpa [hidx] using hs
    omega
  have ht2_0 : pb ≤ term2 0 := by
    simp only [term2, Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.zero_le, ↓reduceDIte, hGtx, cfg2, fAdd, fSingle, ↓reduceIte]
    omega
  have ht2_v : 2 ^ ℓ₂ ≤ term2 ℓ₂ := by
    have h0ℓ : 0 + ℓ₂ ≤ F.D := by unfold IncidenceSystem.D; omega
    have hGv' : Gtop.atLvl (0 + ℓ₂) h0ℓ = vTop := by simpa using hGtv
    simp only [term2, h0ℓ, ↓reduceDIte, hGv', cfg2, fAdd, fSingle, ↓reduceIte]
    have h1le : 1 ≤ 1 + (if vTop = .x then pb else 0) := by omega
    calc 2 ^ ℓ₂ = 2 ^ ℓ₂ * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ ℓ₂ * _ := Nat.mul_le_mul_left _ h1le
  have hsum2_ge : 2 ^ F.L ≤ finSum (F.L + 1) term2 := by omega
  have hw3 : 1 ≤ D₃ w := by
    have hdiv1 : 1 ≤ finSum (F.L + 1) term2 / 2 ^ F.L :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hsum2_ge)
    exact Nat.le_trans hdiv1 hbound3
  -- Assemble Phase 1 + Phase 2a (with pb held untouched at x) + Phase 2b via monotonicity!
  have hr12 : F.FReachable (F.fAdd cfg1 (F.fSingle .x pb)) (F.fAdd D₂ (F.fSingle .x pb)) :=
    F.fReachable_add_right (F.fReachable_trans hr₁ hr₂)
  have hle2 : F.fLe cfg2 (F.fAdd D₂ (F.fSingle .x pb)) := by
    intro z
    simp only [cfg2, fAdd, fSingle]
    by_cases hzv : z = vTop
    · subst hzv; simp [hvTop]
    · simp [hzv]
  rcases F.fReachable_mono hle2 hr₃ with ⟨D_final, hr_final, hle_final⟩
  rw [hdecomp]
  exact ⟨D_final, F.fReachable_trans hr12 hr_final, Nat.le_trans hw3 (hle_final w)⟩

/-- Singleton delivery on a selected arm `r` (`inMask r A = true`) using `2^L - 2^ℓ` pile pebbles. -/
theorem singleton_delivery_to_mask (A : F.Mask) (r : F.Arm) (hin : F.inMask r A = true)
    (ℓ : Nat) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ F.L - 2) :
    let hL := F.hL3
    let v : F.JVert := .v r ℓ h1 (by omega)
    let w : F.JVert := .a A F.L (Nat.le_refl _) (by unfold IncidenceSystem.D; omega)
    ∃ D, F.FReachable (F.fAdd (F.fSingle v 1) (F.fSingle .x (2 ^ F.L - 2 ^ ℓ))) D ∧ 1 ≤ D w := by
  intro hL v w
  let G := F.mkGeoPath r A hin
  have hGx : G.atLvl 0 (by omega) = .x := F.eq_x_of_jLevel_zero (G.lvl_eq 0 (by omega))
  have hGv : G.atLvl ℓ (by unfold IncidenceSystem.D; omega) = v := by
    have h0 : ℓ ≠ 0 := by omega
    have hlo : ℓ ≤ F.L - 1 := by omega
    simp [G, mkGeoPath, h0, hlo, v]
  have hGw : G.atLvl F.L (by unfold IncidenceSystem.D; omega) = w := by
    have h0 : F.L ≠ 0 := by omega
    have hlo : ¬ F.L ≤ F.L - 1 := by omega
    have hhi : F.L ≤ F.D - 1 := by unfold IncidenceSystem.D; omega
    simp [G, mkGeoPath, h0, hlo, hhi, w]
  let cfg := F.fAdd (F.fSingle v 1) (F.fSingle .x (2 ^ F.L - 2 ^ ℓ))
  rcases F.push_segAsc G 0 F.L (by unfold IncidenceSystem.D; omega) cfg with ⟨D, hr, hbound⟩
  have hGw' : G.atLvl (0 + F.L) (by unfold IncidenceSystem.D; omega) = w := by simpa using hGw
  rw [hGw'] at hbound
  let term : Nat → Nat := fun j => 2 ^ j * (if h : 0 + j ≤ F.D then cfg (G.atLvl (0 + j) h) else 0)
  have h0v_le : term 0 + term ℓ ≤ finSum (F.L + 1) term := by
    have hsplit0 := finSum_succ_shift F.L term
    have hv_le : term ℓ ≤ finSum F.L (fun j => term (j + 1)) := by
      have hs := finSum_single_le (n := F.L) (j := ℓ - 1) (by omega) (fun j => term (j + 1))
      have hidx : ℓ - 1 + 1 = ℓ := by omega
      simpa [hidx] using hs
    omega
  have ht0 : 2 ^ F.L - 2 ^ ℓ ≤ term 0 := by
    simp only [term, Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.zero_le, ↓reduceDIte, hGx, cfg, fAdd, fSingle, ↓reduceIte]
    omega
  have htv : 2 ^ ℓ ≤ term ℓ := by
    have h0ℓ : 0 + ℓ ≤ F.D := by unfold IncidenceSystem.D; omega
    have hGv' : G.atLvl (0 + ℓ) h0ℓ = v := by simpa using hGv
    simp only [term, h0ℓ, ↓reduceDIte, hGv', cfg, fAdd, fSingle, ↓reduceIte]
    have h1le : 1 ≤ 1 + (if v = .x then 2 ^ F.L - 2 ^ ℓ else 0) := by omega
    calc 2 ^ ℓ = 2 ^ ℓ * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ ℓ * _ := Nat.mul_le_mul_left _ h1le
  have hpow_le : 2 ^ ℓ ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
  have hsum_ge : 2 ^ F.L ≤ finSum (F.L + 1) term := by omega
  have hdiv1 : 1 ≤ finSum (F.L + 1) term / 2 ^ F.L :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hsum_ge)
  exact ⟨D, hr, Nat.le_trans hdiv1 hbound⟩

/-- Target `s` is solvable from any configuration of mass `2 ^ D`. -/
theorem factor_target_s_solvable (C : F.FConfig) (hmass : F.fMass C = 2 ^ F.D) :
    F.FSolvable C .s := by
  refine Classical.byContradiction fun hfail => ?_
  rcases F.pole_concentration_s C hmass hfail with ⟨_, hlv_lo, hM_lt⟩
  have hL := F.hL3
  let offX := F.allVerts.filter (fun v => v != .x)
  let M := (offX.map C).sum
  have hM_eq : C .x + M = 2 ^ F.D := by
    have hpart := list_sum_partition F.allVerts (fun v => v == .x) C
    have hx_part : ((F.allVerts.filter (fun v => v == .x)).map C).sum = C .x := by
      have hfilt : F.allVerts.filter (fun v => v == .x) = [.x] := by
        have hnd := F.allVerts_nodup.filter (fun v => v == .x)
        have hm : ∀ v, v ∈ F.allVerts.filter (fun v => v == .x) ↔ v = .x := by
          intro v; rw [List.mem_filter, beq_iff_eq]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ F.allVerts_complete .x, h⟩⟩
        cases hl : F.allVerts.filter (fun v => v == .x) with
        | nil => have := (hm .x).mpr rfl; rw [hl] at this; cases this
        | cons a t =>
          have ha := (hm a).mp (by rw [hl]; exact List.mem_cons_self ..)
          subst ha
          cases t with
          | nil => rfl
          | cons b _ =>
            have hb := (hm b).mp (by rw [hl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [hl] at hnd; exact False.elim ((List.nodup_cons.mp hnd).1 (hb ▸ List.mem_cons_self ..))
      rw [hfilt]; simp
    have hnot : F.allVerts.filter (fun v => !(v == .x)) = offX := by
      apply List.filter_congr; intro v _; simp [bne]
    unfold fMass at hmass
    rw [hpart, hx_part, hnot] at hmass
    exact hmass
  -- Step 1: Build already-sorted helper level list on each arm r (levels 1..L-2)!
  let armLevels (r : F.Arm) : List Nat :=
    (List.range' 1 (F.L - 2)).attach.flatMap fun ⟨ℓ, hℓ⟩ =>
      let hr := (mem_range'_1_iff (F.L - 2) ℓ).mp hℓ
      List.replicate (C (.v r ℓ hr.1 (by omega))) ℓ
  have harm_sorted : ∀ r, (armLevels r).Pairwise (· ≤ ·) := by
    intro r
    -- Prove flatMap of replicates along range' 1 k is Pairwise (· ≤ ·)
    have hfm : ∀ (l : List { x // x ∈ List.range' 1 (F.L - 2) }),
        l.Pairwise (fun a b => a.val ≤ b.val) →
        (l.flatMap fun ⟨ℓ, hℓ⟩ =>
          let hr := (mem_range'_1_iff (F.L - 2) ℓ).mp hℓ
          List.replicate (C (.v r ℓ hr.1 (by omega))) ℓ).Pairwise (· ≤ ·) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have hpa := List.pairwise_cons.mp hl
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hpa.2, ?_⟩
        · -- replicate is pairwise (· ≤ ·)
          have hrep : ∀ (k x : Nat), (List.replicate k x).Pairwise (· ≤ ·) := by
            intro k x; induction k with
            | zero => simp
            | succ m ihm =>
              rw [List.replicate_succ, List.pairwise_cons]
              exact ⟨fun y hy => by rw [(List.mem_replicate.mp hy).2]; exact Nat.le_refl _, ihm⟩
          exact hrep _ _
        · intro x hx y hy
          have hx_eq : x = a.val := (List.mem_replicate.mp hx).2
          rcases List.mem_flatMap.mp hy with ⟨b, hbt, hyb⟩
          have hy_eq : y = b.val := (List.mem_replicate.mp hyb).2
          rw [hx_eq, hy_eq]
          exact hpa.1 b hbt
    apply hfm
    -- range' 1 (L - 2) is pairwise (<), hence attached is pairwise (≤)
    have hlt : (List.range' 1 (F.L - 2)).Pairwise (· < ·) := by
      clear armLevels
      have hgen : ∀ (s len : Nat), (List.range' s len).Pairwise (· < ·) := by
        intro s len
        induction len generalizing s with
        | zero => simp
        | succ k ihk =>
          rw [List.range'_succ, List.pairwise_cons]
          refine ⟨fun y hy => ?_, ihk (s + 1)⟩
          rcases List.mem_range'.mp hy with ⟨i, _, rfl⟩
          omega
      exact hgen 1 (F.L - 2)
    have hpair_map : ∀ {α β : Type} {f : α → β} {R : β → β → Prop} {l : List α},
        (l.map f).Pairwise R → l.Pairwise (fun a b => R (f a) (f b)) := by
      intro α β f R l h
      induction l with
      | nil => simp
      | cons a t ihl =>
        have h' := List.pairwise_cons.mp h
        rw [List.pairwise_cons]
        exact ⟨fun b hb => h'.1 (f b) (List.mem_map_of_mem hb), ihl h'.2⟩
    have hle_map : ((List.range' 1 (F.L - 2)).attach.map Subtype.val).Pairwise (· ≤ ·) := by
      simpa using hlt.imp (fun h => Nat.le_of_lt h)
    exact hpair_map hle_map
  have harm_range : ∀ r ℓ, ℓ ∈ armLevels r → 1 ≤ ℓ ∧ ℓ ≤ F.L - 2 := by
    intro r ℓ hℓ
    rcases List.mem_flatMap.mp hℓ with ⟨⟨j, hj⟩, _, hrep⟩
    rw [(List.mem_replicate.mp hrep).2]
    exact (mem_range'_1_iff (F.L - 2) j).mp hj
  have harm_count : ∀ (r : F.Arm) (ℓ : Nat) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ F.L - 2),
      (armLevels r).count ℓ = C (.v r ℓ h1 (by omega)) := by
    intro r ℓ h1 h2
    -- Count occurrences of ℓ in flatMap of replicates over range' 1 (L - 2)
    have hcf : ∀ (l : List { x // x ∈ List.range' 1 (F.L - 2) }),
        l.Nodup →
        (l.flatMap fun ⟨j, hj⟩ =>
          let hr := (mem_range'_1_iff (F.L - 2) j).mp hj
          List.replicate (C (.v r j hr.1 (by omega))) j).count ℓ =
        if h : ∃ hj, (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) ∈ l then
          C (.v r ℓ h1 (by omega))
        else 0 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a t iht =>
        have hnd' := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.count_append, iht hnd'.2]
        have hrep_cnt : ∀ (k x : Nat), (List.replicate k x).count ℓ = if x = ℓ then k else 0 := by
          intro k x; induction k with
          | zero => simp
          | succ m ihm =>
            rw [List.replicate_succ]
            by_cases hx : x = ℓ
            · subst hx; simp [ihm]
            · simp [hx, ihm]
        rw [hrep_cnt]
        by_cases haℓ : a.val = ℓ
        · have hnot : ¬ ∃ hj, (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) ∈ t := by
            rintro ⟨hj, hmem⟩
            have heq : (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) = a := Subtype.ext haℓ.symm
            exact hnd'.1 (heq ▸ hmem)
          have hyes : ∃ hj, (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) ∈ a :: t :=
            ⟨haℓ ▸ a.property, by
              have heq : (⟨ℓ, haℓ ▸ a.property⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) = a := Subtype.ext haℓ.symm
              rw [heq]; exact List.mem_cons_self ..⟩
          simp only [haℓ, ↓reduceIte, hnot, ↓reduceDIte, hyes, Nat.add_zero]
        · have hiff : (∃ hj, (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) ∈ a :: t) ↔
              (∃ hj, (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) ∈ t) := by
            constructor
            · rintro ⟨hj, hmem⟩
              rcases List.mem_cons.mp hmem with heq | ht
              · exact False.elim (haℓ (congrArg Subtype.val heq).symm)
              · exact ⟨hj, ht⟩
            · rintro ⟨hj, ht⟩
              exact ⟨hj, List.mem_cons_of_mem a ht⟩
          simp only [haℓ, ↓reduceIte, Nat.zero_add]
          by_cases hte : ∃ hj, (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) ∈ t
          · have hyes := hiff.mpr hte
            simp only [hte, hyes, ↓reduceDIte]
          · have hno : ¬ ∃ hj, (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) ∈ a :: t :=
              fun h => hte (hiff.mp h)
            simp only [hte, hno, ↓reduceDIte]
    have hnd_att : (List.range' 1 (F.L - 2)).attach.Nodup :=
      nodup_of_map Subtype.val (by simp [List.nodup_range'])
    rw [hcf _ hnd_att]
    have hmem : ℓ ∈ List.range' 1 (F.L - 2) := (mem_range'_1_iff (F.L - 2) ℓ).mpr ⟨h1, h2⟩
    have hyes : ∃ hj, (⟨ℓ, hj⟩ : { x // x ∈ List.range' 1 (F.L - 2) }) ∈ (List.range' 1 (F.L - 2)).attach :=
      ⟨hmem, List.mem_attach _ _⟩
    simp only [hyes, ↓reduceDIte]
  -- Prove total length of all armLevels equals M!
  have hM_arms : (F.arms.map (fun r => (armLevels r).length)).sum = M := by
    -- Every nonzero vertex in offX is a lower-arm vertex at level 1..L-2!
    let lowerGood : List F.JVert :=
      F.arms.flatMap fun r =>
        (List.range' 1 (F.L - 2)).attach.map fun ⟨ℓ, hℓ⟩ =>
          let hr := (mem_range'_1_iff (F.L - 2) ℓ).mp hℓ
          .v r ℓ hr.1 (by omega)
    have hlg_nd : lowerGood.Nodup := by
      apply nodup_flatMap_disjoint F.arms_nodup
      · intro r _
        apply nodup_map_inj (fun a b h => by injection h with _ h2; exact Subtype.ext h2)
        exact nodup_of_map Subtype.val (by simp [List.nodup_range'])
      · intro r₁ _ r₂ _ hne v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨_, _, heq⟩
        injection heq with h1
        exact hne h1.symm
    have hlg_sum : (lowerGood.map C).sum = (F.arms.map (fun r => (armLevels r).length)).sum := by
      unfold lowerGood
      have hfm_sum : ∀ {α β : Type} (l : List α) (f : α → List β) (g : β → Nat),
          ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
        intro α β l f g; induction l with
        | nil => simp
        | cons a t ihl => simp [List.flatMap_cons, List.map_append, List.sum_append, ihl]
      rw [hfm_sum]
      congr 1; apply List.map_congr_left; intro r _
      simp only [armLevels, length_flatMap_eq_sum, List.map_map]
      congr 1; apply List.map_congr_left; intro ⟨ℓ, hℓ⟩ _; simp
    rw [← hlg_sum]
    -- Show (offX.map C).sum = (lowerGood.map C).sum by partitioning offX into (∈ lowerGood) and (∉ lowerGood)
    have hpart_off := list_sum_partition offX (fun v => decide (v ∈ lowerGood)) C
    have hzero_rest : ((offX.filter (fun v => !decide (v ∈ lowerGood))).map C).sum = 0 := by
      have hall0 : ∀ v ∈ offX.filter (fun v => !decide (v ∈ lowerGood)), C v = 0 := by
        intro v hv
        rcases List.mem_filter.mp hv with ⟨hv_off, hnot⟩
        have hvx : v ≠ .x := by have := (List.mem_filter.mp hv_off).2; simpa using this
        have hnot_lg : v ∉ lowerGood := by simpa using hnot
        exact Classical.byContradiction fun hne0 => by
          have hlv := hlv_lo v hvx (by omega)
          cases v with
          | x => exact hvx rfl
          | a _ j hj1 _ => simp [IncidenceSystem.jLevel] at hlv; omega
          | s => simp [IncidenceSystem.jLevel, IncidenceSystem.D] at hlv; omega
          | v r ℓ hℓ1 hℓ2 =>
            simp only [IncidenceSystem.jLevel] at hlv
            have hmem_ℓ : ℓ ∈ List.range' 1 (F.L - 2) := (mem_range'_1_iff (F.L - 2) ℓ).mpr ⟨hℓ1, hlv⟩
            have hmem_lg : IncidenceSystem.JVert.v r ℓ hℓ1 hℓ2 ∈ lowerGood :=
              List.mem_flatMap.mpr ⟨r, F.arms_complete r,
                List.mem_map.mpr ⟨⟨ℓ, hmem_ℓ⟩, List.mem_attach _ _, rfl⟩⟩
            exact hnot_lg hmem_lg
      clear hpart_off hlg_sum
      generalize offX.filter (fun v => !decide (v ∈ lowerGood)) = zs at hall0
      induction zs with
      | nil => simp
      | cons a t ihz =>
        simp only [List.map_cons, List.sum_cons, hall0 a (List.mem_cons_self ..), Nat.zero_add]
        exact ihz (fun v hv => hall0 v (List.mem_cons_of_mem a hv))
    have hiff_lg : ∀ v, v ∈ lowerGood ↔ v ∈ offX.filter (fun v => decide (v ∈ lowerGood)) := by
      intro v
      rw [List.mem_filter]
      constructor
      · intro hv
        have hvx : v ≠ .x := by
          rcases List.mem_flatMap.mp hv with ⟨_, _, hm⟩
          rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
          intro h; cases h
        exact ⟨List.mem_filter.mpr ⟨F.allVerts_complete v, by simp [hvx]⟩, decide_eq_true hv⟩
      · rintro ⟨_, hdec⟩; exact of_decide_eq_true hdec
    have heq_main := sum_nodup_eq C hlg_nd ((F.allVerts_nodup.filter _).filter _) hiff_lg
    simp only [M, hpart_off, hzero_rest, Nat.add_zero]
    exact heq_main
  -- Step 2: Set S of arms with an odd helper count, choose mask A by half_cover!
  let S_arms : List F.Arm := F.arms.filter (fun r => (pairUp (armLevels r)).2.isSome)
  have hS_nd : S_arms.Nodup := F.arms_nodup.filter _
  rcases F.half_cover S_arms hS_nd with ⟨A, hA_cover⟩
  let w : F.JVert := .a A F.L (Nat.le_refl _) (by unfold IncidenceSystem.D; omega)
  -- Pure pile delivery x → w (length L) and final push w → s (length L - 1)
  let Gtop := F.mkGeoPath F.topArm A (F.top_in_all A)
  have hGtx : Gtop.atLvl 0 (by omega) = .x := F.eq_x_of_jLevel_zero (Gtop.lvl_eq 0 (by omega))
  have hGtw : Gtop.atLvl F.L (by unfold IncidenceSystem.D; omega) = w := by
    have h0 : F.L ≠ 0 := by omega
    have hlo : ¬ F.L ≤ F.L - 1 := by omega
    have hhi : F.L ≤ F.D - 1 := by unfold IncidenceSystem.D; omega
    simp [Gtop, mkGeoPath, h0, hlo, hhi, w]
  have hGts : Gtop.atLvl F.D (Nat.le_refl F.D) = .s :=
    F.eq_s_of_jLevel_D (Gtop.lvl_eq F.D (Nat.le_refl F.D))
  have hpure : ∃ D, F.FReachable (F.fSingle .x (2 ^ F.L)) D ∧ 1 ≤ D w := by
    rcases F.push_segAsc Gtop 0 F.L (by unfold IncidenceSystem.D; omega)
        (F.fSingle .x (2 ^ F.L)) with ⟨D, hr, hbound⟩
    have hw' : Gtop.atLvl (0 + F.L) (by unfold IncidenceSystem.D; omega) = w := by simpa using hGtw
    rw [hw'] at hbound
    let termP : Nat → Nat := fun r => 2 ^ r * (if h : 0 + r ≤ F.D then F.fSingle .x (2 ^ F.L) (Gtop.atLvl (0 + r) h) else 0)
    have h0' : 2 ^ F.L ≤ finSum (F.L + 1) termP := by
      have ht0 := finSum_single_le (n := F.L + 1) (j := 0) (by omega) termP
      have h0val : termP 0 = 2 ^ F.L := by
        simp only [termP, Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.zero_le, ↓reduceDIte, hGtx, fSingle, ↓reduceIte]
      omega
    have hdiv1 : 1 ≤ finSum (F.L + 1) termP / 2 ^ F.L :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using h0')
    exact ⟨D, hr, Nat.le_trans hdiv1 hbound⟩
  have hfinal : ∃ D, F.FReachable (F.fSingle w (2 ^ (F.L - 1))) D ∧ 1 ≤ D .s := by
    rcases F.push_segAsc Gtop F.L (F.L - 1) (by unfold IncidenceSystem.D; omega)
        (F.fSingle w (2 ^ (F.L - 1))) with ⟨D, hr, hbound⟩
    have hs' : Gtop.atLvl (F.L + (F.L - 1)) (by unfold IncidenceSystem.D; omega) = .s := by
      have heq : F.L + (F.L - 1) = F.D := by unfold IncidenceSystem.D; omega
      simpa [heq] using hGts
    rw [hs'] at hbound
    let termF : Nat → Nat := fun r => 2 ^ r * (if h : F.L + r ≤ F.D then F.fSingle w (2 ^ (F.L - 1)) (Gtop.atLvl (F.L + r) h) else 0)
    have h0' : 2 ^ (F.L - 1) ≤ finSum (F.L - 1 + 1) termF := by
      have ht0 := finSum_single_le (n := F.L - 1 + 1) (j := 0) (by omega) termF
      have hFL : F.L + 0 ≤ F.D := by unfold IncidenceSystem.D; omega
      have h0val : termF 0 = 2 ^ (F.L - 1) := by
        simp only [termF, Nat.pow_zero, Nat.one_mul, hFL, ↓reduceDIte]
        have heq : Gtop.atLvl (F.L + 0) hFL = w := by simpa using hGtw
        rw [heq]; simp [fSingle]
      omega
    have hdiv1 : 1 ≤ finSum (F.L - 1 + 1) termF / 2 ^ (F.L - 1) :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using h0')
    exact ⟨D, hr, Nat.le_trans hdiv1 hbound⟩
  -- Step 3: Build pair deliveries + selected singleton deliveries!
  let armPairDs (r : F.Arm) : List (F.FConfig × Nat) :=
    (pairUp (armLevels r)).1.attach.map fun ⟨p, hp⟩ =>
      have hmem := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).1 p hp
      let v1 : F.JVert := .v r p.1 hmem.1.1 (by omega)
      let v2 : F.JVert := .v r p.2 hmem.2.1 (by omega)
      (F.fAdd (F.fSingle v1 1) (F.fSingle v2 1), 2 ^ F.L - 2 ^ p.1)
  let armSingDs (r : F.Arm) : List (F.FConfig × Nat) :=
    if hin : F.inMask r A = true then
      match hopt : (pairUp (armLevels r)).2 with
      | none => []
      | some ℓ =>
        have hmem := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).2 ℓ hopt
        [(F.fSingle (.v r ℓ hmem.1 (by omega)) 1, 2 ^ F.L - 2 ^ ℓ)]
    else []
  let ds : List (F.FConfig × Nat) := F.arms.flatMap (fun r => armPairDs r ++ armSingDs r)
  -- Verify every delivery in ds succeeds!
  have hdeliv : ∀ d ∈ ds, ∃ D, F.FReachable (F.fAdd d.1 (F.fSingle .x d.2)) D ∧ 1 ≤ D w := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨r, _, hdr⟩
    rcases List.mem_append.mp hdr with hdp | hds
    · rcases List.mem_map.mp hdp with ⟨⟨p, hp⟩, _, rfl⟩
      have hord := pairUp_ordered (armLevels r) (harm_sorted r) p hp
      have hmem := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).1 p hp
      exact F.pair_delivery_to_mask A r p.1 p.2 hmem.1.1 hord hmem.2.2
    · unfold armSingDs at hds
      by_cases hin : F.inMask r A = true
      · simp only [hin, ↓reduceDIte] at hds
        split at hds
        · simp at hds
        · rename_i ℓ hopt
          simp only [List.mem_singleton] at hds
          subst hds
          have hmem := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).2 ℓ hopt
          exact F.singleton_delivery_to_mask A r hin ℓ hmem.1 hmem.2
      · simp [hin] at hds
  -- Verify per-arm stock conservation (disjointness & zero at x)
  have hsum_app : ∀ (a b : List F.FConfig) (z : F.JVert),
      F.sumConfigs (a ++ b) z = F.sumConfigs a z + F.sumConfigs b z := by
    intro a b z; induction a with
    | nil => simp [sumConfigs]
    | cons _ _ iha => simp [sumConfigs, fAdd, iha]; omega
  have harm_stock_le : ∀ (r : F.Arm) (z : F.JVert),
      F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) z ≤
      match z with
      | .v r' ℓ h1 h2 => if r' = r ∧ ℓ ≤ F.L - 2 then C (.v r ℓ h1 h2) else 0
      | _ => 0 := by
    intro r z
    rw [List.map_append, hsum_app]
    cases z with
    | x =>
      have hp0 : F.sumConfigs ((armPairDs r).map Prod.fst) .x = 0 := by
        have hzero : ∀ (l : List (F.FConfig × Nat)), (∀ d ∈ l, d.1 .x = 0) → F.sumConfigs (l.map Prod.fst) .x = 0 := by
          intro l hl; induction l with
          | nil => simp [sumConfigs]
          | cons d t ihl => simp [sumConfigs, fAdd, hl d (List.mem_cons_self ..), ihl (fun x hx => hl x (List.mem_cons_of_mem d hx))]
        apply hzero; intro d hd
        rcases List.mem_map.mp hd with ⟨⟨p, hp⟩, _, rfl⟩
        simp [fAdd, fSingle]
      have hs0 : F.sumConfigs ((armSingDs r).map Prod.fst) .x = 0 := by
        unfold armSingDs; split
        · split <;> simp [sumConfigs, fAdd, fSingle]
        · simp [sumConfigs]
      omega
    | a A' j' hj1' hj2' =>
      have hp0 : F.sumConfigs ((armPairDs r).map Prod.fst) (.a A' j' hj1' hj2') = 0 := by
        have hzero : ∀ (l : List (F.FConfig × Nat)) (w' : F.JVert), (∀ d ∈ l, d.1 w' = 0) → F.sumConfigs (l.map Prod.fst) w' = 0 := by
          intro l w' hl; induction l with
          | nil => simp [sumConfigs]
          | cons d t ihl => simp [sumConfigs, fAdd, hl d (List.mem_cons_self ..), ihl (fun x hx => hl x (List.mem_cons_of_mem d hx))]
        apply hzero; intro d hd
        rcases List.mem_map.mp hd with ⟨⟨p, hp⟩, _, rfl⟩
        simp [fAdd, fSingle]
      have hs0 : F.sumConfigs ((armSingDs r).map Prod.fst) (.a A' j' hj1' hj2') = 0 := by
        unfold armSingDs; split
        · split <;> simp [sumConfigs, fAdd, fSingle]
        · simp [sumConfigs]
      omega
    | s =>
      have hp0 : F.sumConfigs ((armPairDs r).map Prod.fst) .s = 0 := by
        have hzero : ∀ (l : List (F.FConfig × Nat)), (∀ d ∈ l, d.1 .s = 0) → F.sumConfigs (l.map Prod.fst) .s = 0 := by
          intro l hl; induction l with
          | nil => simp [sumConfigs]
          | cons d t ihl => simp [sumConfigs, fAdd, hl d (List.mem_cons_self ..), ihl (fun x hx => hl x (List.mem_cons_of_mem d hx))]
        apply hzero; intro d hd
        rcases List.mem_map.mp hd with ⟨⟨p, hp⟩, _, rfl⟩
        simp [fAdd, fSingle]
      have hs0 : F.sumConfigs ((armSingDs r).map Prod.fst) .s = 0 := by
        unfold armSingDs; split
        · split <;> simp [sumConfigs, fAdd, fSingle]
        · simp [sumConfigs]
      omega
    | v r' ℓ h1 h2 =>
      by_cases hcond : r' = r ∧ ℓ ≤ F.L - 2
      · rcases hcond with ⟨rfl, hℓ_le⟩
        simp only [true_and, hℓ_le, ↓reduceIte]
        have hpair_val : F.sumConfigs ((armPairDs r').map Prod.fst) (.v r' ℓ h1 h2) =
            ((pairUp (armLevels r')).1.map (fun p => (if ℓ = p.1 then 1 else 0) + (if ℓ = p.2 then 1 else 0))).sum := by
          have hgen : ∀ (ps : List { p // p ∈ (pairUp (armLevels r')).1 }),
              F.sumConfigs (ps.map fun ⟨p, hp⟩ =>
                let hmem := (pairUp_mem_in (armLevels r') (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r')).1 p hp
                F.fAdd (F.fSingle (.v r' p.1 hmem.1.1 (by omega)) 1) (F.fSingle (.v r' p.2 hmem.2.1 (by omega)) 1)) (.v r' ℓ h1 h2) =
              (ps.map fun ⟨p, _⟩ => (if ℓ = p.1 then 1 else 0) + (if ℓ = p.2 then 1 else 0)).sum := by
            intro ps; induction ps with
            | nil => simp [sumConfigs]
            | cons a t ihp =>
              rcases a with ⟨p, hp⟩
              have hmem := (pairUp_mem_in (armLevels r') (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r')).1 p hp
              simp only [List.map_cons, sumConfigs, fAdd, fSingle, List.sum_cons, ihp]
              have h1eq : (IncidenceSystem.JVert.v r' ℓ h1 h2 = IncidenceSystem.JVert.v r' p.1 hmem.1.1 (by omega)) ↔ ℓ = p.1 := by
                constructor
                · intro h; injection h
                · intro h; subst h; rfl
              have h2eq : (IncidenceSystem.JVert.v r' ℓ h1 h2 = IncidenceSystem.JVert.v r' p.2 hmem.2.1 (by omega)) ↔ ℓ = p.2 := by
                constructor
                · intro h; injection h
                · intro h; subst h; rfl
              simp [h1eq, h2eq]
          have hmap_eq : (armPairDs r').map Prod.fst =
              (pairUp (armLevels r')).1.attach.map fun ⟨p, hp⟩ =>
                let hmem := (pairUp_mem_in (armLevels r') (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r')).1 p hp
                F.fAdd (F.fSingle (.v r' p.1 hmem.1.1 (by omega)) 1) (F.fSingle (.v r' p.2 hmem.2.1 (by omega)) 1) := by
            simp only [armPairDs, List.map_map]; rfl
          rw [hmap_eq, hgen]
          have hfun : (fun x : { p // p ∈ (pairUp (armLevels r')).1 } =>
              match x with | ⟨p, _⟩ => (if ℓ = p.1 then 1 else 0) + (if ℓ = p.2 then 1 else 0)) =
              (fun p => (if ℓ = p.1 then 1 else 0) + (if ℓ = p.2 then 1 else 0)) ∘ Subtype.val := by
            funext ⟨p, _⟩; rfl
          rw [hfun, ← List.map_map]
          have hattach : (pairUp (armLevels r')).1.attach.map Subtype.val = (pairUp (armLevels r')).1 := by
            simp [List.map_attach_eq_pmap]
          rw [hattach]
        have hsing_le : F.sumConfigs ((armSingDs r').map Prod.fst) (.v r' ℓ h1 h2) ≤
            match (pairUp (armLevels r')).2 with | some s => if ℓ = s then 1 else 0 | none => 0 := by
          unfold armSingDs
          by_cases hin : F.inMask r' A = true
          · simp only [hin, ↓reduceDIte]
            split
            · simp [sumConfigs]
            · rename_i s hopt
              have hs_mem := (pairUp_mem_in (armLevels r') (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r')).2 s hopt
              simp only [List.map_singleton, sumConfigs, fAdd, fSingle, Nat.add_zero]
              have heq : (IncidenceSystem.JVert.v r' ℓ h1 h2 = IncidenceSystem.JVert.v r' s hs_mem.1 (by omega)) ↔ ℓ = s := by
                constructor
                · intro h; injection h
                · intro h; subst h; rfl
              simp [heq, hopt]
          · simp [hin, sumConfigs]
        have hfreq := pairUp_freq (armLevels r') ℓ
        rw [harm_count r' ℓ h1 hℓ_le] at hfreq
        omega
      · simp only [hcond, ↓reduceIte]
        have hpair0 : F.sumConfigs ((armPairDs r).map Prod.fst) (.v r' ℓ h1 h2) = 0 := by
          have hzero : ∀ (l : List (F.FConfig × Nat)), (∀ d ∈ l, d.1 (.v r' ℓ h1 h2) = 0) →
              F.sumConfigs (l.map Prod.fst) (.v r' ℓ h1 h2) = 0 := by
            intro l hl; induction l with
            | nil => simp [sumConfigs]
            | cons d t ihl => simp [sumConfigs, fAdd, hl d (List.mem_cons_self ..), ihl (fun x hx => hl x (List.mem_cons_of_mem d hx))]
          apply hzero; intro d hd
          rcases List.mem_map.mp hd with ⟨⟨p, hp⟩, _, rfl⟩
          have hmem := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).1 p hp
          have hne1 : IncidenceSystem.JVert.v r' ℓ h1 h2 ≠ .v r p.1 hmem.1.1 (by omega) := by
            intro h; injection h with h1' h2'; exact hcond ⟨h1', h2' ▸ hmem.1.2⟩
          have hne2 : IncidenceSystem.JVert.v r' ℓ h1 h2 ≠ .v r p.2 hmem.2.1 (by omega) := by
            intro h; injection h with h1' h2'; exact hcond ⟨h1', h2' ▸ hmem.2.2⟩
          simp [fAdd, fSingle, hne1, hne2]
        have hsing0 : F.sumConfigs ((armSingDs r).map Prod.fst) (.v r' ℓ h1 h2) = 0 := by
          unfold armSingDs; split
          · split
            · simp [sumConfigs]
            · rename_i s hopt
              have hmem := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).2 s hopt
              have hne : IncidenceSystem.JVert.v r' ℓ h1 h2 ≠ .v r s hmem.1 (by omega) := by
                intro h; injection h with h1' h2'; exact hcond ⟨h1', h2' ▸ hmem.2⟩
              simp [sumConfigs, fAdd, fSingle, hne]
          · simp [sumConfigs]
        omega
  -- Sum per-arm stock bounds over all arms r ∈ F.arms!
  have hsum_flatMap_cfg : ∀ (rs : List F.Arm) (z : F.JVert),
      F.sumConfigs ((rs.flatMap (fun r => armPairDs r ++ armSingDs r)).map Prod.fst) z =
      (rs.map (fun r => F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) z)).sum := by
    intro rs z; induction rs with
    | nil => simp [sumConfigs]
    | cons r t ihr =>
      rw [List.flatMap_cons, List.map_append, hsum_app, ihr, List.map_cons, List.sum_cons]
  have hno_pole : F.sumConfigs (ds.map Prod.fst) .x = 0 := by
    rw [hsum_flatMap_cfg]
    have h0 : ∀ rs : List F.Arm, (rs.map (fun r => F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) .x)).sum = 0 := by
      intro rs; induction rs with
      | nil => simp
      | cons r t ihr =>
        have hr0 : F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) .x = 0 := by
          have := harm_stock_le r .x; dsimp only at this; omega
        rw [List.map_cons, List.sum_cons, hr0, ihr]
    exact h0 F.arms
  have hdisj : ∀ v, v ≠ .x → F.sumConfigs (ds.map Prod.fst) v ≤ C v := by
    intro v _
    rw [hsum_flatMap_cfg]
    cases v with
    | x => have := hno_pole; rw [hsum_flatMap_cfg] at this; omega
    | a A' j' h1' h2' =>
      have h0 : ∀ rs : List F.Arm, (rs.map (fun r => F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) (.a A' j' h1' h2'))).sum = 0 := by
        intro rs; induction rs with
        | nil => simp
        | cons r t ihr =>
          have hr0 : F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) (.a A' j' h1' h2') = 0 := by
            have := harm_stock_le r (.a A' j' h1' h2'); dsimp only at this; omega
          rw [List.map_cons, List.sum_cons, hr0, ihr]
      rw [h0 F.arms]; exact Nat.zero_le _
    | s =>
      have h0 : ∀ rs : List F.Arm, (rs.map (fun r => F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) .s)).sum = 0 := by
        intro rs; induction rs with
        | nil => simp
        | cons r t ihr =>
          have hr0 : F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) .s = 0 := by
            have := harm_stock_le r .s; dsimp only at this; omega
          rw [List.map_cons, List.sum_cons, hr0, ihr]
      rw [h0 F.arms]; exact Nat.zero_le _
    | v r' ℓ h1 h2 =>
      have hbound_rs : ∀ (rs : List F.Arm), rs.Nodup →
          (rs.map (fun r => F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) (.v r' ℓ h1 h2))).sum ≤
          if r' ∈ rs then C (.v r' ℓ h1 h2) else 0 := by
        intro rs hnd
        induction rs with
        | nil => simp
        | cons r t ihr =>
          have hnd' := List.nodup_cons.mp hnd
          have hrec := ihr hnd'.2
          have hle_r := harm_stock_le r (.v r' ℓ h1 h2)
          dsimp only at hle_r
          rw [List.map_cons, List.sum_cons]
          by_cases hrr : r' = r
          · subst hrr
            have hle' : F.sumConfigs ((armPairDs r' ++ armSingDs r').map Prod.fst) (.v r' ℓ h1 h2) ≤ C (.v r' ℓ h1 h2) := by
              by_cases hℓ : ℓ ≤ F.L - 2
              · simp only [true_and, hℓ, ↓reduceIte] at hle_r; exact hle_r
              · simp only [true_and, hℓ, ↓reduceIte] at hle_r; omega
            have hmem_c : r' ∈ r' :: t := List.mem_cons_self ..
            simp only [hnd'.1, ↓reduceIte] at hrec
            simp only [hmem_c, ↓reduceIte]
            omega
          · have h0r : F.sumConfigs ((armPairDs r ++ armSingDs r).map Prod.fst) (.v r' ℓ h1 h2) = 0 := by
              simp only [hrr, false_and, ↓reduceIte] at hle_r; omega
            have hmem_iff : (r' ∈ r :: t) ↔ (r' ∈ t) := by simp [hrr]
            rw [h0r, Nat.zero_add]
            by_cases ht : r' ∈ t
            · have hc : r' ∈ r :: t := hmem_iff.mpr ht
              simp only [ht, hc, ↓reduceIte] at hrec ⊢; exact hrec
            · have hnc : r' ∉ r :: t := fun hm => ht (hmem_iff.mp hm)
              simp only [ht, hnc, ↓reduceIte] at hrec ⊢; exact hrec
      have hfin := hbound_rs F.arms F.arms_nodup
      simp only [F.arms_complete r', ↓reduceIte] at hfin
      exact hfin
  -- Step 4: Count slots b = b₂ + |S ∩ A| ≤ M < 2^(L-1) and total saving ≥ 2*b₂ + 2*|S ∩ A| ≥ M!
  let b₂ := (F.arms.map (fun r => (pairUp (armLevels r)).1.length)).sum
  let sHit := (S_arms.filter (fun r => F.inMask r A)).length
  have hS_len : S_arms.length = (F.arms.map (fun r => if (pairUp (armLevels r)).2.isSome then 1 else 0)).sum := by
    have hflt : ∀ (rs : List F.Arm) (p : F.Arm → Bool),
        (rs.filter p).length = (rs.map (fun r => if p r then 1 else 0)).sum := by
      intro rs p; induction rs with
      | nil => simp
      | cons r t ihr => cases hp : p r <;> simp [hp, ihr] <;> omega
    exact hflt F.arms _
  have hsHit_eq : sHit = (F.arms.map (fun r => (armSingDs r).length)).sum := by
    have hlen_s : ∀ r, (armSingDs r).length =
        if (pairUp (armLevels r)).2.isSome = true ∧ F.inMask r A = true then 1 else 0 := by
      intro r
      unfold armSingDs
      by_cases hin : F.inMask r A = true
      · simp only [hin, ↓reduceDIte, and_true]
        split
        · rename_i hopt; simp [hopt]
        · rename_i ℓ hopt; simp [hopt]
      · simp [hin]
    have hflt2 : ∀ (rs : List F.Arm),
        ((rs.filter (fun r => (pairUp (armLevels r)).2.isSome)).filter (fun r => F.inMask r A)).length =
        (rs.map (fun r => (armSingDs r).length)).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r t ihr =>
        rw [List.map_cons, List.sum_cons, hlen_s r]
        cases hopt : (pairUp (armLevels r)).2.isSome <;> cases hin : F.inMask r A
        · simp only [List.filter_cons, hopt, Bool.false_eq_true, ↓reduceIte, false_and, Nat.zero_add]
          exact ihr
        · simp only [List.filter_cons, hopt, Bool.false_eq_true, ↓reduceIte, false_and, Nat.zero_add]
          exact ihr
        · simp only [List.filter_cons, hopt, hin, Bool.false_eq_true, ↓reduceIte, and_false, Nat.zero_add]
          exact ihr
        · simp only [List.filter_cons, hopt, hin, ↓reduceIte, and_self, List.length_cons]
          omega
    exact hflt2 F.arms
  have hM_decomp : 2 * b₂ + S_arms.length = M := by
    rw [← hM_arms, hS_len]
    have hadd : ∀ (rs : List F.Arm),
        2 * (rs.map (fun r => (pairUp (armLevels r)).1.length)).sum +
        (rs.map (fun r => if (pairUp (armLevels r)).2.isSome then 1 else 0)).sum =
        (rs.map (fun r => (armLevels r).length)).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r t ihr =>
        have hc := pairUp_count (armLevels r)
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hadd F.arms
  have hds_len : ds.length = b₂ + sHit := by
    rw [hsHit_eq]
    simp only [ds, b₂, length_flatMap_eq_sum]
    have hadd : ∀ (rs : List F.Arm),
        (rs.map (fun r => (armPairDs r ++ armSingDs r).length)).sum =
        (rs.map (fun r => (pairUp (armLevels r)).1.length)).sum +
        (rs.map (fun r => (armSingDs r).length)).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r t ihr =>
        have hpl : (armPairDs r).length = (pairUp (armLevels r)).1.length := by simp [armPairDs]
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.length_append, hpl, ihr]
        omega
    exact hadd F.arms
  have hslots : ds.length ≤ 2 ^ (F.L - 1) := by
    have hhit_le : sHit ≤ S_arms.length := List.length_filter_le ..
    have hM_lt' : M < 2 ^ (F.L - 1) := hM_lt
    omega
  -- Every delivery in ds has pile cost ≤ 2^L - 2 (saving ≥ 2)!
  have heach_save2 : ∀ d ∈ ds, d.2 + 2 ≤ 2 ^ F.L := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨r, _, hdr⟩
    rcases List.mem_append.mp hdr with hdp | hds
    · rcases List.mem_map.mp hdp with ⟨⟨p, hp⟩, _, rfl⟩
      have hmem := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).1 p hp
      have h2le : 2 ≤ 2 ^ p.1 := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by omega) hmem.1.1
      have hpow_le : 2 ^ p.1 ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only; omega
    · unfold armSingDs at hds
      by_cases hin : F.inMask r A = true
      · simp only [hin, ↓reduceDIte] at hds
        split at hds
        · simp at hds
        · rename_i ℓ hopt
          simp only [List.mem_singleton] at hds
          subst hds
          have hmem := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).2 ℓ hopt
          have h2le : 2 ≤ 2 ^ ℓ := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hmem.1
          have hpow_le : 2 ^ ℓ ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
          dsimp only; omega
      · simp [hin] at hds
  have hsaving : (ds.map Prod.snd).sum + M ≤ ds.length * 2 ^ F.L := by
    have hsum2 : ∀ (l : List (F.FConfig × Nat)), (∀ d ∈ l, d.2 + 2 ≤ 2 ^ F.L) →
        (l.map Prod.snd).sum + 2 * l.length ≤ l.length * 2 ^ F.L := by
      intro l hl
      induction l with
      | nil => simp
      | cons d t ihd =>
        have h1 := hl d (List.mem_cons_self ..)
        have h2 := ihd (fun x hx => hl x (List.mem_cons_of_mem d hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    have h2ds := hsum2 ds heach_save2
    have hcov : S_arms.length ≤ 2 * sHit := hA_cover
    omega
  exact hfail (F.delivery_budget_win .x w .s C M hM_eq hpure hfinal ds hdeliv hdisj hno_pole hslots hsaving)

/-- Complete Factor Upper Bound: EVERY target `t ∈ V(J(F))` is solvable from ANY configuration
    of total mass `2 ^ D`! -/
theorem factor_all_targets_solvable (t : F.JVert) (C : F.FConfig) (hmass : F.fMass C = 2 ^ F.D) :
    F.FSolvable C t := by
  cases t with
  | x => exact F.factor_target_x_solvable C hmass
  | s => exact F.factor_target_s_solvable C hmass
  | v i j hj1 hj2 =>
    exact F.factor_internal_solvable (.v i j hj1 hj2) hj1
      (by simp only [IncidenceSystem.jLevel, IncidenceSystem.D]; have := F.hL3; omega) C hmass
  | a A j hj1 hj2 =>
    exact F.factor_internal_solvable (.a A j hj1 hj2)
      (by simp only [IncidenceSystem.jLevel]; have := F.hL3; omega) hj2 C hmass

-- ----------------------------------------------------------------------------
-- Exact Product Mass Identity & General Weighted-Incidence Square Theorem
-- ----------------------------------------------------------------------------

def allSqVerts : List F.SqVert :=
  F.allVerts.flatMap fun u => F.allVerts.map fun v => (u, v)

def sqMass (C : F.Config) : Nat :=
  (F.allSqVerts.map C).sum

theorem allSqVerts_nodup : F.allSqVerts.Nodup := by
  unfold allSqVerts
  apply nodup_flatMap_disjoint F.allVerts_nodup
  · intro u _; exact nodup_map_inj (fun a b h => congrArg Prod.snd h) F.allVerts_nodup
  · intro u₁ _ u₂ _ hne z hz1 hz2
    rcases List.mem_map.mp hz1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hz2 with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

theorem allSqVerts_complete (z : F.SqVert) : z ∈ F.allSqVerts := by
  rcases z with ⟨u, v⟩
  exact List.mem_flatMap.mpr ⟨u, F.allVerts_complete u, List.mem_map.mpr ⟨v, F.allVerts_complete v, rfl⟩⟩

theorem sqMass_initConfig (P0 : Nat) :
    F.sqMass (F.initConfig P0) = P0 + F.M.length := by
  unfold sqMass IncidenceSystem.initConfig
  have hsum_tokens : ∀ (toks : List F.Token),
      (F.allSqVerts.map (fun w => F.tokensAt toks w)).sum = toks.length := by
    intro toks
    induction toks with
    | nil =>
      have h0 : ∀ l : List F.SqVert, (l.map (fun _ => (0 : Nat))).sum = 0 := by
        intro l; induction l with
        | nil => simp
        | cons _ _ ih => simp [ih]
      simp [IncidenceSystem.tokensAt, h0]
    | cons τ rest ih =>
      have hstep : ∀ (l : List F.SqVert), l.Nodup →
          (l.map (fun w => F.tokensAt (τ :: rest) w)).sum =
          (if τ.z ∈ l then 1 else 0) + (l.map (fun w => F.tokensAt rest w)).sum := by
        intro l hnd
        induction l with
        | nil => simp
        | cons w ws ihw =>
          have hnd' := List.nodup_cons.mp hnd
          have hrec := ihw hnd'.2
          simp only [List.map_cons, List.sum_cons]
          by_cases hzw : τ.z = w
          · have htw : F.tokensAt (τ :: rest) w = 1 + F.tokensAt rest w := by
              unfold IncidenceSystem.tokensAt; simp [hzw]; omega
            simp [hzw, hnd'.1] at hrec ⊢; omega
          · have htw : F.tokensAt (τ :: rest) w = F.tokensAt rest w := by
              unfold IncidenceSystem.tokensAt; simp [hzw]
            simp [hzw] at hrec ⊢; omega
      rw [hstep F.allSqVerts F.allSqVerts_nodup, ih]
      simp [F.allSqVerts_complete τ.z]; omega
  rw [hsum_tokens, F.initConfig_total_pebbles]

/-- GENERAL WEIGHTED-INCIDENCE SQUARE THEOREM:
    For ANY finite weighted-incidence system `F` with `4 * b < |M|`:
    1. `J(F)` is finite (`allVerts.length = F.N`) and connected (`∀ u w, F.JConnected u w`),
    2. `π(J(F)) = 2 ^ F.D` (all targets solvable at `2^D`, and `s` unsolvable at `2^D - 1`),
    3. On `J(F) □ J(F)`, both exact budget `(2^D)^2` AND enlarged budget
       `(2^D)^2 + (|M| - 4b - 1)` fail at `(s, s)`, proving
       `π(J(F) □ J(F), (s, s)) ≥ π(J(F))^2 + (|M| - 4b)`! -/
theorem general_weighted_incidence_square_disproof (hgap : 4 * F.b < F.M.length) :
    (∀ u w : F.JVert, F.JConnected u w) ∧
    (∀ t : F.JVert, ∀ C : F.FConfig, F.fMass C = 2 ^ F.D → F.FSolvable C t) ∧
    (∃ C : F.FConfig, F.fMass C = 2 ^ F.D - 1 ∧ ¬ F.FSolvable C .s) ∧
    (∃ C_exact : F.Config, F.sqMass C_exact = (2 ^ F.D) ^ 2 ∧ ¬ F.Solvable C_exact (.s, .s)) ∧
    (∃ C_max : F.Config,
      F.sqMass C_max = (2 ^ F.D) ^ 2 + (F.M.length - 4 * F.b - 1) ∧
      ¬ F.Solvable C_max (.s, .s)) := by
  have hM_le_sq : F.M.length ≤ (2 ^ F.D) ^ 2 := by
    have hg := F.grid_small
    have hLD : F.L ≤ F.D := by unfold IncidenceSystem.D; have := F.hL3; omega
    have h1 : 2 ^ F.L ≤ 2 ^ F.D := Nat.pow_le_pow_right (by omega) hLD
    have h2 : 2 ^ F.D ≤ (2 ^ F.D) ^ 2 := by
      rw [Nat.pow_two]; calc 2 ^ F.D = 1 * 2 ^ F.D := (Nat.one_mul _).symm
        _ ≤ 2 ^ F.D * 2 ^ F.D := Nat.mul_le_mul_right _ Nat.one_le_two_pow
    omega
  refine ⟨F.j_connected, F.factor_all_targets_solvable,
    ⟨F.fSingle .x (2 ^ F.D - 1), F.factor_lower_bound_s⟩, ?_, ?_⟩
  · refine ⟨F.initConfig ((2 ^ F.D) ^ 2 - F.M.length), ?_, ?_⟩
    · rw [F.sqMass_initConfig]; omega
    · apply F.product_unsolvable_of_pile_lt
      rw [two_pow_two_mul]
      omega
  · refine ⟨F.initConfig ((2 ^ F.D) ^ 2 - 4 * F.b - 1), ?_, ?_⟩
    · rw [F.sqMass_initConfig]; omega
    · apply F.product_unsolvable_of_pile_lt
      rw [two_pow_two_mul]
      omega

end FactorSystem

-- ============================================================================
-- Section 7: Concrete Instantiation Factor48_Base & End-to-End Disproof of
--            Ordinary Graham's Pebbling Conjecture on J_48 □ J_48!
-- ============================================================================

section Concrete48Factor

private def lift47 (f : Fin 47 → Bool) : Fin 48 → Bool :=
  fun i => if h : i.val < 47 then f ⟨i.val, h⟩ else true

private theorem lift47_has48 (f : Fin 47 → Bool) : lift47 f ⟨47, by omega⟩ = true := by
  simp [lift47]

private def mkMask48Opt (f : Fin 47 → Bool) : Option Mask48 :=
  if h : maskWeight48 (lift47 f) ≤ 49 then
    some ⟨lift47 f, lift47_has48 f, h⟩
  else
    none

private theorem mkMask48Opt_inj {f₁ f₂ : Fin 47 → Bool} {A : Mask48}
    (h1 : mkMask48Opt f₁ = some A) (h2 : mkMask48Opt f₂ = some A) : f₁ = f₂ := by
  unfold mkMask48Opt at h1 h2
  split at h1
  · split at h2
    · injection h1 with hA1
      injection h2 with hA2
      have hmem : lift47 f₁ = lift47 f₂ := congrArg Mask48.mem (hA1.trans hA2.symm)
      funext i
      have hi := congrFun hmem ⟨i.val, by omega⟩
      simp only [lift47, i.isLt, ↓reduceDIte] at hi
      exact hi
    · cases h2
  · cases h1

noncomputable def allBoolFns47 : List (Fin 47 → Bool) :=
  Classical.choose (exists_allBoolFns 47)

theorem allBoolFns47_spec :
    allBoolFns47.Nodup ∧ (∀ f, f ∈ allBoolFns47) ∧ allBoolFns47.length = 2 ^ 47 :=
  Classical.choose_spec (exists_allBoolFns 47)

noncomputable def allMasks48 : List Mask48 :=
  allBoolFns47.filterMap mkMask48Opt

theorem allMasks48_nodup : allMasks48.Nodup := by
  unfold allMasks48
  have hnd : allBoolFns47.Nodup := allBoolFns47_spec.1
  have hgen : ∀ (l : List (Fin 47 → Bool)), l.Nodup → (l.filterMap mkMask48Opt).Nodup := by
    intro l hndl
    induction l with
    | nil => simp
    | cons f fs ih =>
      have hnd' := List.nodup_cons.mp hndl
      rw [List.filterMap_cons]
      cases hopt : mkMask48Opt f with
      | none => exact ih hnd'.2
      | some A =>
        rw [List.nodup_cons]
        refine ⟨?_, ih hnd'.2⟩
        intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨g, hg, hoptg⟩
        exact hnd'.1 ((mkMask48Opt_inj hopt hoptg) ▸ hg)
  exact hgen _ hnd

theorem allMasks48_complete (A : Mask48) : A ∈ allMasks48 := by
  let f : Fin 47 → Bool := fun i => A.mem ⟨i.val, by omega⟩
  have hlift : lift47 f = A.mem := by
    funext i
    unfold lift47
    by_cases hi : i.val < 47
    · simp [hi, f]
    · simp only [hi, ↓reduceDIte]
      have hi47 : i = ⟨47, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
      rw [hi47, A.has48]
  have hopt : mkMask48Opt f = some A := by
    unfold mkMask48Opt
    have hw : maskWeight48 (lift47 f) ≤ 49 := hlift ▸ A.weight_le
    simp only [hw, ↓reduceDIte]
    congr 1
    cases A; simp only [Mask48.mk.injEq]; exact hlift
  exact List.mem_filterMap.mpr ⟨f, allBoolFns47_spec.2.1 f, hopt⟩

theorem allMasks48_length_le : allMasks48.length ≤ 2 ^ 47 := by
  unfold allMasks48
  have hlen : allBoolFns47.length = 2 ^ 47 := allBoolFns47_spec.2.2
  have hfm : ∀ {α β : Type} (l : List α) (f : α → Option β), (l.filterMap f).length ≤ l.length := by
    intro α β l f; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.filterMap_cons]; cases f a <;> simp <;> omega
  exact Nat.le_trans (hfm _ _) (Nat.le_of_eq hlen)

/-- Connect General Half-Coverage Lemma directly to `Mask48`. -/
theorem mask48_half_cover (S : List Arm48) (hnd : S.Nodup) :
    ∃ A : Mask48, S.length ≤ 2 * (S.filter (fun i => A.mem i)).length := by
  let S_nat : List Nat := (List.range' 1 48).filter (fun k => decide (∃ hk : k - 1 < 48, (⟨k - 1, hk⟩ : Arm48) ∈ S))
  have hrange_inc : (List.range' 1 48).Pairwise (· < ·) := by
    have hgen : ∀ (s len : Nat), (List.range' s len).Pairwise (· < ·) := by
      intro s len; induction len generalizing s with
      | zero => simp
      | succ m ihm =>
        rw [List.range'_succ, List.pairwise_cons]
        refine ⟨fun y hy => ?_, ihm (s + 1)⟩
        rcases List.mem_range'.mp hy with ⟨r, _, rfl⟩; omega
    exact hgen 1 48
  have hS_inc : S_nat.Pairwise (· < ·) := hrange_inc.filter _
  have hS_pos : ∀ x ∈ S_nat, 1 ≤ x := fun x hx => ((mem_range'_1_iff 48 x).mp (List.mem_filter.mp hx).1).1
  have hS_rng : ∀ x ∈ S_nat, 1 ≤ x ∧ x ≤ 48 := fun x hx => (mem_range'_1_iff 48 x).mp (List.mem_filter.mp hx).1
  let A_list := chooseMask 48 S_nat
  have h48_in : 48 ∈ A_list := half_cover_mask_contains_n 48 S_nat
  have hA_nd : A_list.Nodup := half_cover_mask_nodup 48 S_nat hS_inc
  have hA_rng := half_cover_mask_in_range 48 (by omega) S_nat hS_rng
  have hA_wt : weight 48 A_list ≤ 49 := half_cover_mask_weight_le 48 (by omega) S_nat hS_inc hS_pos
  have hA_cov : S_nat.length ≤ 2 * (S_nat.filter (fun x => decide (x ∈ A_list))).length :=
    half_cover_mask_half_cover 48 S_nat hS_inc
  let memA : Fin 48 → Bool := fun i => decide (i.val + 1 ∈ A_list)
  have hhas48 : memA ⟨47, by omega⟩ = true := decide_eq_true h48_in
  have hwt_eq : maskWeight48 memA = weight 48 A_list := by
    unfold maskWeight48 weight
    have hnd_f : ((List.finRange 48).filter memA).Nodup := (List.nodup_finRange 48).filter memA
    have hmap_nd : (((List.finRange 48).filter memA).map (fun i : Fin 48 => i.val + 1)).Nodup :=
      nodup_map_inj (fun a b h => Fin.ext (by omega)) hnd_f
    have hiff : ∀ x, x ∈ ((List.finRange 48).filter memA).map (fun i : Fin 48 => i.val + 1) ↔ x ∈ A_list := by
      intro x
      constructor
      · intro hx
        rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hi).2
      · intro hx
        have hr := hA_rng x hx
        refine List.mem_map.mpr ⟨⟨x - 1, by omega⟩, ?_, by show x - 1 + 1 = x; omega⟩
        rw [List.mem_filter]
        refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
        simpa [Nat.sub_add_cancel hr.1] using hx
    have hcomp : ((List.finRange 48).filter memA).map (fun i : Fin 48 => 48 / (i.val + 1)) =
        (((List.finRange 48).filter memA).map (fun i : Fin 48 => i.val + 1)).map (fun k => 48 / k) := by
      rw [List.map_map]; rfl
    rw [hcomp]
    exact FactorSystem.sum_nodup_eq (fun i => 48 / i) hmap_nd hA_nd hiff
  let A : Mask48 := ⟨memA, hhas48, hwt_eq.symm ▸ hA_wt⟩
  refine ⟨A, ?_⟩
  have hS_len_eq : S_nat.length = S.length := by
    have hnd_Sn : S_nat.Nodup := hS_inc.imp (fun h => Nat.ne_of_lt h)
    have hnd_Sm : (S.map (fun i : Arm48 => i.val + 1)).Nodup :=
      nodup_map_inj (fun a b h => Fin.ext (by omega)) hnd
    have hiff : ∀ k, k ∈ S_nat ↔ k ∈ S.map (fun i : Arm48 => i.val + 1) := by
      intro k
      constructor
      · intro hk
        rcases List.mem_filter.mp hk with ⟨hr, hdec⟩
        rcases of_decide_eq_true hdec with ⟨hkl, hmem⟩
        have hr' := (mem_range'_1_iff 48 k).mp hr
        exact List.mem_map.mpr ⟨⟨k - 1, hkl⟩, hmem, by show k - 1 + 1 = k; omega⟩
      · intro hk
        rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
        rw [List.mem_filter]
        refine ⟨(mem_range'_1_iff 48 (i.val + 1)).mpr ⟨by omega, by omega⟩, decide_eq_true ⟨by omega, ?_⟩⟩
        simpa using hi
    have h1 := nodup_length_le_of_subset hnd_Sn (fun k hk => (hiff k).mp hk)
    have h2 := nodup_length_le_of_subset hnd_Sm (fun k hk => (hiff k).mpr hk)
    rw [List.length_map] at h1 h2
    omega
  have hhit_eq : (S_nat.filter (fun x => decide (x ∈ A_list))).length = (S.filter (fun i => A.mem i)).length := by
    have hnd_1 : (S_nat.filter (fun x => decide (x ∈ A_list))).Nodup :=
      (hS_inc.imp (fun h => Nat.ne_of_lt h)).filter _
    have hnd_2 : ((S.filter (fun i => A.mem i)).map (fun i : Arm48 => i.val + 1)).Nodup :=
      nodup_map_inj (fun a b h => Fin.ext (by omega)) (hnd.filter _)
    have hiff : ∀ k, k ∈ S_nat.filter (fun x => decide (x ∈ A_list)) ↔
        k ∈ (S.filter (fun i => A.mem i)).map (fun i : Arm48 => i.val + 1) := by
      intro k
      constructor
      · intro hk
        rcases List.mem_filter.mp hk with ⟨hkS, hkA⟩
        rcases List.mem_filter.mp hkS with ⟨hr, hdec⟩
        rcases of_decide_eq_true hdec with ⟨hkl, hmem⟩
        have hr' := (mem_range'_1_iff 48 k).mp hr
        refine List.mem_map.mpr ⟨⟨k - 1, hkl⟩, List.mem_filter.mpr ⟨hmem, ?_⟩, by show k - 1 + 1 = k; omega⟩
        change decide ((k - 1) + 1 ∈ A_list) = true
        rw [Nat.sub_add_cancel hr'.1]
        exact hkA
      · intro hk
        rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
        rcases List.mem_filter.mp hi with ⟨hiS, hiA⟩
        rw [List.mem_filter]
        refine ⟨List.mem_filter.mpr ⟨(mem_range'_1_iff 48 (i.val + 1)).mpr ⟨by omega, by omega⟩,
          decide_eq_true ⟨by omega, by simpa using hiS⟩⟩, hiA⟩
    have h1 := nodup_length_le_of_subset hnd_1 (fun k hk => (hiff k).mp hk)
    have h2 := nodup_length_le_of_subset hnd_2 (fun k hk => (hiff k).mpr hk)
    rw [List.length_map] at h1 h2
    omega
  rw [← hS_len_eq, ← hhit_eq]
  exact hA_cov

/-- The COMPLETE 48-arm baseline FactorSystem (`L = 128, D = 255, Q = 2^255, |M| = 198, b = 49`). -/
noncomputable def Factor48_Base : FactorSystem where
  toIncidenceSystem := Sys48_Base
  topArm := ⟨47, by omega⟩
  arms := List.finRange 48
  arms_nodup := List.nodup_finRange 48
  arms_complete := List.mem_finRange
  masks := allMasks48
  masks_nodup := allMasks48_nodup
  masks_complete := allMasks48_complete
  top_in_all := fun A => A.has48
  half_cover := mask48_half_cover
  hL3 := by change 3 ≤ 128; omega
  N_sq_lt := by
    have hlen_a : (List.finRange 48).length = 48 := List.length_finRange
    have hlen_m : allMasks48.length ≤ 2 ^ 47 := allMasks48_length_le
    have hN_le : 2 + (128 - 1) * ((List.finRange 48).length + allMasks48.length) ≤ N_crude_48 := by
      unfold N_crude_48 F_crude_48
      rw [hlen_a]
      omega
    have hsq_le : (2 + (128 - 1) * ((List.finRange 48).length + allMasks48.length)) ^ 2 ≤ N_crude_48 ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_le_mul hN_le hN_le
    exact Nat.lt_of_le_of_lt hsq_le baseline_N_sq_lt_pow127

/-- GRAND END-TO-END MACHINE-CHECKED DISPROOF OF ORDINARY GRAHAM'S PEBBLING CONJECTURE
    ON THE CARTESIAN SQUARE `J_48 □ J_48` (L = 128, D = 255, Q = 2^255)!

    Proves from bare pebbling definitions, with zero external dependencies:
    1. `J_48` is finite (`N < 2^54`) and connected (`∀ u w, JConnected u w`).
    2. `π(J_48) = 2 ^ 255`:
       - Every configuration on `J_48` of total mass `2 ^ 255` solves EVERY target `t ∈ V(J_48)`.
       - There exists a configuration on `J_48` of total mass `2 ^ 255 - 1` failing at `s`.
    3. Exact-budget disproof: there exists a configuration on `J_48 □ J_48` of total mass
       `(2 ^ 255) ^ 2 = π(J_48)^2` failing at `(s, s)`.
    4. Enlarged (+1) disproof: there exists a configuration on `J_48 □ J_48` of total mass
       `(2 ^ 255) ^ 2 + 1` failing at `(s, s)`, proving `π(J_48 □ J_48, (s, s)) ≥ (2 ^ 255) ^ 2 + 2`! -/
theorem graham_disproved_on_J48_square :
    Factor48_Base.N < 2 ^ 54 ∧
    (∀ u w : Factor48_Base.JVert, Factor48_Base.JConnected u w) ∧
    (∀ t : Factor48_Base.JVert, ∀ C : Factor48_Base.FConfig,
      Factor48_Base.fMass C = 2 ^ 255 → Factor48_Base.FSolvable C t) ∧
    (∃ C : Factor48_Base.FConfig,
      Factor48_Base.fMass C = 2 ^ 255 - 1 ∧ ¬ Factor48_Base.FSolvable C .s) ∧
    (∃ C_exact : Factor48_Base.Config,
      Factor48_Base.sqMass C_exact = (2 ^ 255) ^ 2 ∧ ¬ Factor48_Base.Solvable C_exact (.s, .s)) ∧
    (∃ C_plus1 : Factor48_Base.Config,
      Factor48_Base.sqMass C_plus1 = (2 ^ 255) ^ 2 + 1 ∧ ¬ Factor48_Base.Solvable C_plus1 (.s, .s)) := by
  have hD : Factor48_Base.D = 255 := rfl
  have hM : Factor48_Base.M.length = 198 := M48_length
  have hb : Factor48_Base.b = 49 := rfl
  have hgap : 4 * Factor48_Base.b < Factor48_Base.M.length := by rw [hb, hM]; decide
  have hN_lt : Factor48_Base.N < 2 ^ 54 := by
    have hlen_a : Factor48_Base.arms.length = 48 := List.length_finRange
    have hlen_m : Factor48_Base.masks.length ≤ 2 ^ 47 := allMasks48_length_le
    have hN_le : Factor48_Base.N ≤ N_crude_48 := by
      unfold FactorSystem.N N_crude_48 F_crude_48
      change 2 + (128 - 1) * (Factor48_Base.arms.length + Factor48_Base.masks.length) ≤ _
      rw [hlen_a]; omega
    exact Nat.lt_of_le_of_lt hN_le baseline_N_lt_pow54
  rcases Factor48_Base.general_weighted_incidence_square_disproof hgap with
    ⟨hconn, hall, hlow, hexact, hmax⟩
  rw [hD] at hall hlow hexact hmax
  rw [hM, hb] at hmax
  exact ⟨hN_lt, hconn, hall, hlow, hexact, hmax⟩

end Concrete48Factor

-- ============================================================================
-- Section 7b: Uniform Constructive Family J_n (n ≥ 48, L(n) = 3n)
--             and Unbounded Additive Gaps π(J_n □ J_n) - π(J_n)^2 → ∞!
-- ============================================================================

section UniformFamily

private theorem range'_add_len (s a b : Nat) :
    List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
  induction a generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.range'_succ, List.range'_succ, List.cons_append, ih (s + 1)]
    have heq : s + 1 + m = s + (m + 1) := by omega
    rw [heq]

private theorem list_sum_ge_mul_const {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, c ≤ f x) : l.length * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Pure-integer dyadic lower bound on the Dirichlet divisor sum `|M_n|`:
    For EVERY `n ≥ 1` and `k ≥ 0` with `2^k ≤ n`,
    `k * n + k + 2 ≤ 2 * (gridCells n).length`. -/
theorem dyadic_gridCount_bound (n k : Nat) (hk : 2 ^ k ≤ n) :
    k * n + k + 2 ≤ 2 * (gridCells n).length := by
  have hdyad : ∀ m, 2 ^ m ≤ n →
      2 * n + m * (n + 1) ≤
      2 * ((List.range' 1 (2 ^ m)).map (fun i => n / i)).sum + (2 ^ (m + 1) - 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 : List.range' 1 (2 ^ 0) = [1] := rfl
      rw [h1]
      simp [Nat.div_one]
    | succ r ihr =>
      intro hr
      have hpow_le : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hprev := ihr (Nat.le_trans hpow_le hr)
      have hsplit : List.range' 1 (2 ^ (r + 1)) =
          List.range' 1 (2 ^ r) ++ List.range' (1 + 2 ^ r) (2 ^ r) := by
        have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
        rw [h2, range'_add_len]
      rw [hsplit, List.map_append, List.sum_append]
      have hblk_min : ∀ i ∈ List.range' (1 + 2 ^ r) (2 ^ r), n / 2 ^ (r + 1) ≤ n / i := by
        intro i hi
        rcases List.mem_range'.mp hi with ⟨t, ht, rfl⟩
        simp only [Nat.one_mul]
        have hi_pos : 0 < 1 + 2 ^ r + t := by omega
        have hi_le : 1 + 2 ^ r + t ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        exact Nat.div_le_div_left hi_le hi_pos
      have hblk := list_sum_ge_mul_const _ (fun i => n / i) (n / 2 ^ (r + 1)) hblk_min
      rw [List.length_range'] at hblk
      have hmul2 : 2 ^ (r + 1) * (n / 2 ^ (r + 1)) ≤
          2 * ((List.range' (1 + 2 ^ r) (2 ^ r)).map (fun i => n / i)).sum := by
        have h2pow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        calc 2 ^ (r + 1) * (n / 2 ^ (r + 1))
            = 2 * (2 ^ r * (n / 2 ^ (r + 1))) := by rw [← Nat.mul_assoc, ← h2pow]
          _ ≤ 2 * ((List.range' (1 + 2 ^ r) (2 ^ r)).map (fun i => n / i)).sum :=
              Nat.mul_le_mul_left 2 hblk
      have hdiv_rem : n + 1 ≤ 2 ^ (r + 1) * (n / 2 ^ (r + 1)) + 2 ^ (r + 1) := by
        have hpos : 0 < 2 ^ (r + 1) := Nat.pow_pos (by omega)
        have hmod : n % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt n hpos
        have hdm : 2 ^ (r + 1) * (n / 2 ^ (r + 1)) + n % 2 ^ (r + 1) = n := Nat.div_add_mod n (2 ^ (r + 1))
        omega
      have hpow_ge2 : 2 ≤ 2 ^ (r + 1) := by
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      have hpow_succ2 : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
      have hmul_succ : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have hmain := hdyad k hk
  have hsub : ((List.range' 1 (2 ^ k)).map (fun i => n / i)).sum ≤ (gridCells n).length := by
    rw [gridCells_length]
    have hsp : List.range' 1 n = List.range' 1 (2 ^ k) ++ List.range' (1 + 2 ^ k) (n - 2 ^ k) := by
      rw [← range'_add_len]
      congr 1; omega
    rw [hsp, List.map_append, List.sum_append]
    omega
  have h2k : 2 ^ (k + 1) ≤ 2 * n := by rw [Nat.pow_succ]; omega
  have h2k_ge2 : 2 ≤ 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have hkmul : k * (n + 1) = k * n + k := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Immediate corollary: for EVERY `n ≥ 256`, `4 * (n + 1) < |M_n|`. -/
theorem gridCount_gap_all_ge_256 (n : Nat) (hn : 256 ≤ n) :
    4 * (n + 1) < (gridCells n).length := by
  have h := dyadic_gridCount_bound n 8 (by change 256 ≤ n; exact hn)
  omega

/-- General Dirichlet hyperbola lower bound: for any `s` with `s * s ≤ n`,
    `2 * ∑_{i=1}^s ⌊n/i⌋ ≤ |M_n| + s^2`. -/
theorem hyperbola_le_gridCells (n s : Nat) (hs : s * s ≤ n) :
    2 * ((List.range' 1 s).map (fun i => n / i)).sum ≤ (gridCells n).length + s * s := by
  let L1 : List (Nat × Nat) := (List.range' 1 s).flatMap (rowCells n)
  let L2 : List (Nat × Nat) := (List.range' 1 s).flatMap fun j =>
    (List.range' (s + 1) (n / j - s)).map fun i => (i, j)
  have hnd1 : L1.Nodup := by
    apply nodup_flatMap_disjoint List.nodup_range'
    · intro i _; exact nodup_map_inj (fun x y h => congrArg Prod.snd h) List.nodup_range'
    · intro i hi j hj hne p hp1 hp2
      have hi1 := ((mem_range'_1_iff s i).mp hi).1
      have hj1 := ((mem_range'_1_iff s j).mp hj).1
      exact hne (((mem_rowCells_iff hi1 p).mp hp1).1.symm.trans ((mem_rowCells_iff hj1 p).mp hp2).1)
  have hnd2 : L2.Nodup := by
    apply nodup_flatMap_disjoint List.nodup_range'
    · intro j _; exact nodup_map_inj (fun x y h => congrArg Prod.fst h) List.nodup_range'
    · intro j₁ _ j₂ _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨i₁, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨i₂, _, heq⟩
      exact hne (congrArg Prod.snd heq).symm
  have hdisj : ∀ p ∈ L1, ∀ q ∈ L2, p ≠ q := by
    intro p hp q hq heq
    subst heq
    rcases List.mem_flatMap.mp hp with ⟨i, hi, hp1⟩
    rcases List.mem_flatMap.mp hq with ⟨j, _, hq2⟩
    have hir := (mem_range'_1_iff s i).mp hi
    have hp1_eq := ((mem_rowCells_iff hir.1 p).mp hp1).1
    rcases List.mem_map.mp hq2 with ⟨i', hi', hpair⟩
    rcases List.mem_range'.mp hi' with ⟨t, _, rfl⟩
    simp only [Nat.one_mul] at hpair
    have : p.1 = s + 1 + t := (congrArg Prod.fst hpair).symm
    omega
  have hsub : ∀ p ∈ L1 ++ L2, p ∈ gridCells n := by
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · rcases List.mem_flatMap.mp hp1 with ⟨i, hi, hrow⟩
      have hir := (mem_range'_1_iff s i).mp hi
      have hrc := (mem_rowCells_iff hir.1 p).mp hrow
      have hi_le_n : i ≤ n := by
        calc i ≤ s := hir.2
          _ ≤ s * s := by
            cases s with
            | zero => omega
            | succ m =>
              calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
                _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ n := hs
      have hp2_le : p.2 ≤ n := by
        calc p.2 = 1 * p.2 := (Nat.one_mul _).symm
          _ ≤ i * p.2 := Nat.mul_le_mul_right _ hir.1
          _ ≤ n := hrc.2.2
      exact (mem_gridCells_iff n p).mpr ⟨hrc.1.symm ▸ hir.1, hrc.1.symm ▸ hi_le_n, hrc.2.1, hp2_le, hrc.1.symm ▸ hrc.2.2⟩
    · rcases List.mem_flatMap.mp hp2 with ⟨j, hj, hcol⟩
      have hjr := (mem_range'_1_iff s j).mp hj
      rcases List.mem_map.mp hcol with ⟨i, hi, rfl⟩
      rcases List.mem_range'.mp hi with ⟨t, ht, rfl⟩
      simp only [Nat.one_mul]
      have hmul : (s + 1 + t) * j ≤ n := by
        have hle : s + 1 + t ≤ n / j := by omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < j)).mp hle
      have hj_le_n : j ≤ n := by
        calc j = 1 * j := (Nat.one_mul _).symm
          _ ≤ (s + 1 + t) * j := Nat.mul_le_mul_right _ (by omega)
          _ ≤ n := hmul
      have hi_le_n : s + 1 + t ≤ n := by
        calc s + 1 + t = (s + 1 + t) * 1 := (Nat.mul_one _).symm
          _ ≤ (s + 1 + t) * j := Nat.mul_le_mul_left _ hjr.1
          _ ≤ n := hmul
      exact (mem_gridCells_iff n (s + 1 + t, j)).mpr ⟨by omega, hi_le_n, hjr.1, hj_le_n, hmul⟩
  have hle := nodup_length_le_of_subset (nodup_append_of_disjoint hnd1 hnd2 (fun p hp hq => hdisj p hp p hq rfl)) hsub
  rw [List.length_append] at hle
  have hlen1 : L1.length = ((List.range' 1 s).map (fun i => n / i)).sum := by
    unfold L1; rw [length_flatMap_eq_sum]
    congr 1; apply List.map_congr_left; intro i _; simp [rowCells]
  have hlen2_sum : L2.length + s * s = ((List.range' 1 s).map (fun j => n / j)).sum := by
    unfold L2; rw [length_flatMap_eq_sum]
    have hcongr : (List.range' 1 s).map (fun j => ((List.range' (s + 1) (n / j - s)).map (fun i => (i, j))).length) =
        (List.range' 1 s).map (fun j => n / j - s) := by
      apply List.map_congr_left; intro j _; simp
    rw [hcongr]
    have hadd : ∀ l : List Nat, (∀ j ∈ l, s ≤ n / j) →
        (l.map (fun j => n / j - s)).sum + l.length * s = (l.map (fun j => n / j)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha := hl a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    have hge : ∀ j ∈ List.range' 1 s, s ≤ n / j := by
      intro j hj
      have hjr := (mem_range'_1_iff s j).mp hj
      exact (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr
        (Nat.le_trans (Nat.mul_le_mul_left s hjr.2) hs)
    have res := hadd (List.range' 1 s) hge
    rw [List.length_range'] at res
    exact res
  omega

private def stepSqrt (m : Nat) : Nat :=
  if m < 49 then 6
  else if m < 64 then 7
  else if m < 81 then 8
  else if m < 100 then 9
  else if m < 121 then 10
  else if m < 144 then 11
  else if m < 169 then 12
  else if m < 196 then 13
  else if m < 225 then 14
  else 15

private theorem stepSqrt_sq_le (m : Nat) (h1 : 48 ≤ m) : stepSqrt m * stepSqrt m ≤ m := by
  unfold stepSqrt
  repeat (split; · omega)
  omega

/-- Finite base check for `48 ≤ n ≤ 255` via the fast Dirichlet hyperbola lower bound
    (only `≤ 14` divisions per `n`). -/
private theorem gap_base_48_to_255 :
    (List.range' 48 208).all (fun m =>
      let s := stepSqrt m
      decide (4 * (m + 1) + s * s < 2 * ((List.range' 1 s).map (fun i => m / i)).sum)) = true := by
  decide

/-- For EVERY integer `n ≥ 48`, the hyperbolic grid strictly exceeds `4 * (n + 1)`. -/
theorem gridCount_gap_all_ge_48 (n : Nat) (hn : 48 ≤ n) :
    4 * (n + 1) < (gridCells n).length := by
  by_cases hbig : 256 ≤ n
  · exact gridCount_gap_all_ge_256 n hbig
  · have hmem : n ∈ List.range' 48 208 := by
      rw [List.mem_range']; exact ⟨n - 48, by omega, by omega⟩
    have hall := List.all_eq_true.mp gap_base_48_to_255 n hmem
    have hdec := of_decide_eq_true hall
    have hhyp := hyperbola_le_gridCells n (stepSqrt n) (stepSqrt_sq_le n hn)
    omega

/-- Unbounded additive gap: for EVERY `G : Nat`, there exists `n ≥ 48` with
    `|M_n| - 4 * (n + 1) ≥ G`. -/
theorem gridCount_gap_unbounded (G : Nat) :
    ∃ n, 48 ≤ n ∧ G ≤ (gridCells n).length - 4 * (n + 1) := by
  let n := max 512 (2 * G)
  have h512 : 2 ^ 9 ≤ n := by change 512 ≤ max 512 (2 * G); exact Nat.le_max_left ..
  have h2G : 2 * G ≤ n := Nat.le_max_right ..
  have hdy := dyadic_gridCount_bound n 9 h512
  exact ⟨n, by omega, by omega⟩

-- Generic `n`-arm hyperbolic FactorSystem (`n ≥ 48`, `L(n) = 3 * n`, `D(n) = 6 * n - 1`)

private def fnNEq (n : Nat) (f g : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => f i == g i)

private theorem fnNEq_iff (n : Nat) (f g : Fin n → Bool) : fnNEq n f g = true ↔ f = g := by
  unfold fnNEq
  rw [List.all_eq_true]
  constructor
  · intro h; funext i; exact eq_of_beq (h i (List.mem_finRange i))
  · intro h i _; rw [h]; simp

def maskWeightN (n : Nat) (mem : Fin n → Bool) : Nat :=
  (((List.finRange n).filter mem).map (fun i => n / (i.val + 1))).sum

structure MaskN (n : Nat) (hn : 1 ≤ n) where
  mem : Fin n → Bool
  hasTop : mem ⟨n - 1, by omega⟩ = true
  weight_le : maskWeightN n mem ≤ n + 1

instance (n : Nat) (hn : 1 ≤ n) : DecidableEq (MaskN n hn) := fun a b =>
  if h : fnNEq n a.mem b.mem = true then
    isTrue (by
      have heq := (fnNEq_iff n a.mem b.mem).mp h
      cases a; cases b; cases heq; rfl)
  else
    isFalse (fun hab => h ((fnNEq_iff n a.mem b.mem).mpr (by cases hab; rfl)))

def toFinNPair (n : Nat) (p : Nat × Nat) : Option (Fin n × Fin n) :=
  if h : 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n then
    some (⟨p.1 - 1, by omega⟩, ⟨p.2 - 1, by omega⟩)
  else none

def MN (n : Nat) : List (Fin n × Fin n) :=
  (gridCells n).filterMap (toFinNPair n)

private def fromFinNPair {n : Nat} (q : Fin n × Fin n) : Nat × Nat :=
  (q.1.val + 1, q.2.val + 1)

private theorem toFinNPair_some_of_mem {n : Nat} {p : Nat × Nat} (hp : p ∈ gridCells n) :
    ∃ q : Fin n × Fin n, toFinNPair n p = some q ∧ fromFinNPair q = p := by
  have hm := (mem_gridCells_iff n p).mp hp
  have hcond : 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n := ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  refine ⟨(⟨p.1 - 1, by omega⟩, ⟨p.2 - 1, by omega⟩), ?_, ?_⟩
  · unfold toFinNPair; simp [hcond]
  · rcases p with ⟨a, b⟩; simp [fromFinNPair]; omega

private theorem MN_map_from (n : Nat) : (MN n).map fromFinNPair = gridCells n := by
  unfold MN
  suffices ∀ l : List (Nat × Nat), (∀ p ∈ l, ∃ q, toFinNPair n p = some q ∧ fromFinNPair q = p) →
      (l.filterMap (toFinNPair n)).map fromFinNPair = l by
    exact this (gridCells n) (fun p hp => toFinNPair_some_of_mem hp)
  intro l hl
  induction l with
  | nil => simp
  | cons p ps ih =>
    rcases hl p (List.mem_cons_self ..) with ⟨q, hq, hfq⟩
    simp only [List.filterMap_cons, hq, List.map_cons, hfq]
    congr 1; exact ih (fun x hx => hl x (List.mem_cons_of_mem p hx))

theorem MN_length (n : Nat) : (MN n).length = (gridCells n).length := by
  rw [← MN_map_from n, List.length_map]

theorem MN_nodup (n : Nat) : (MN n).Nodup := by
  have hnd : ((MN n).map fromFinNPair).Nodup := by rw [MN_map_from n]; exact gridCells_nodup n
  exact nodup_of_map fromFinNPair hnd

private theorem filter_gridN_eq_sum (n : Nat) (P : Nat → Bool)
    (key : Nat × Nat → Nat) (hkey_range : ∀ p ∈ gridCells n, 1 ≤ key p ∧ key p ≤ n)
    (hkey_deg : ∀ i, 1 ≤ i → i ≤ n →
      ((gridCells n).filter (fun p => key p == i)).length = n / i) :
    ((gridCells n).filter (fun p => P (key p))).length =
    (((List.range' 1 n).filter P).map (fun i => n / i)).sum := by
  have hpart : ∀ (l : List (Nat × Nat)),
      (∀ p ∈ l, 1 ≤ key p ∧ key p ≤ n) →
      (l.filter (fun p => P (key p))).length =
      (((List.range' 1 n).filter P).map
        (fun i => (l.filter (fun p => key p == i)).length)).sum := by
    intro l hl
    induction l with
    | nil =>
      have h0 : ∀ ks : List Nat, (ks.map (fun _ => (0 : Nat))).sum = 0 := by
        intro ks; induction ks with | nil => simp | cons _ _ ih => simp [ih]
      simp [h0]
    | cons p ps ih =>
      have hp := hl p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      have hstep : ∀ (ks : List Nat), ks.Nodup →
          (ks.map (fun i => ((p :: ps).filter (fun q => key q == i)).length)).sum =
          (if key p ∈ ks then 1 else 0) +
          (ks.map (fun i => (ps.filter (fun q => key q == i)).length)).sum := by
        intro ks hnd
        induction ks with
        | nil => simp
        | cons k kt ihk =>
          have hnd' := List.nodup_cons.mp hnd
          have hrec := ihk hnd'.2
          simp only [List.map_cons, List.sum_cons]
          by_cases hk : key p = k
          · simp only [List.filter_cons, hk, beq_self_eq_true, ↓reduceIte, List.length_cons,
              List.mem_cons, true_or] at hrec ⊢
            simp only [hnd'.1, ↓reduceIte, Nat.zero_add] at hrec
            omega
          · have hne : (key p == k) = false := beq_false_of_ne hk
            simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, hk, false_or] at hrec ⊢
            omega
      rw [hstep _ ((List.nodup_range').filter P)]
      by_cases hPp : P (key p) = true
      · have hmem : key p ∈ (List.range' 1 n).filter P :=
          List.mem_filter.mpr ⟨(mem_range'_1_iff n (key p)).mpr hp, hPp⟩
        simp only [List.filter_cons, hPp, ↓reduceIte, List.length_cons, hmem, hps]; omega
      · have hnot : key p ∉ (List.range' 1 n).filter P := fun hm => hPp (List.mem_filter.mp hm).2
        have hPpf : P (key p) = false := by cases h : P (key p) <;> simp_all
        simp only [List.filter_cons, hPpf, Bool.false_eq_true, ↓reduceIte, hnot, Nat.zero_add, hps]
  rw [hpart (gridCells n) hkey_range]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hir := (mem_range'_1_iff n i).mp (List.mem_filter.mp hi).1
  exact hkey_deg i hir.1 hir.2

private theorem maskWeightN_eq_range (n : Nat) (mem : Fin n → Bool) :
    maskWeightN n mem =
    (((List.range' 1 n).filter (fun i => if h : 1 ≤ i ∧ i ≤ n then mem ⟨i - 1, by omega⟩ else false)).map
      (fun i => n / i)).sum := by
  unfold maskWeightN
  have hmap_range : (List.finRange n).map (fun i : Fin n => i.val + 1) = List.range' 1 n := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp; omega
  rw [← hmap_range, List.filter_map, List.map_map]
  have hf_eq : (List.finRange n).filter
      ((fun i => if h : 1 ≤ i ∧ i ≤ n then mem ⟨i - 1, by omega⟩ else false) ∘ fun i : Fin n => i.val + 1) =
      (List.finRange n).filter mem := by
    apply List.filter_congr
    intro i _
    simp only [Function.comp]
    split
    · congr 1
    · omega
  rw [hf_eq]; rfl

private theorem MN_row_cap (n : Nat) (hn : 1 ≤ n) (A : MaskN n hn) :
    ((MN n).filter (fun p => A.mem p.1)).length ≤ n + 1 := by
  let inN : Nat → Bool := fun i => if h : 1 ≤ i ∧ i ≤ n then A.mem ⟨i - 1, by omega⟩ else false
  have hmap : ((MN n).filter (fun p => A.mem p.1)).map fromFinNPair =
      (gridCells n).filter (fun p => inN p.1) := by
    rw [← MN_map_from n, List.filter_map]
    congr 1; apply List.filter_congr; intro q _
    simp only [Function.comp, fromFinNPair, inN]
    split
    · congr 1
    · omega
  have hlen : ((MN n).filter (fun p => A.mem p.1)).length =
      ((gridCells n).filter (fun p => inN p.1)).length := by
    rw [← hmap, List.length_map]
  rw [hlen, filter_gridN_eq_sum n inN Prod.fst
    (fun p hp => let hm := (mem_gridCells_iff n p).mp hp; ⟨hm.1, hm.2.1⟩)
    (fun i h1 h2 => gridCells_row_degree n i h1 h2)]
  rw [← maskWeightN_eq_range n A.mem]
  exact A.weight_le

private theorem MN_col_cap (n : Nat) (hn : 1 ≤ n) (A : MaskN n hn) :
    ((MN n).filter (fun p => A.mem p.2)).length ≤ n + 1 := by
  let inN : Nat → Bool := fun i => if h : 1 ≤ i ∧ i ≤ n then A.mem ⟨i - 1, by omega⟩ else false
  have hmap : ((MN n).filter (fun p => A.mem p.2)).map fromFinNPair =
      (gridCells n).filter (fun p => inN p.2) := by
    rw [← MN_map_from n, List.filter_map]
    congr 1; apply List.filter_congr; intro q _
    simp only [Function.comp, fromFinNPair, inN]
    split
    · congr 1
    · omega
  have hlen : ((MN n).filter (fun p => A.mem p.2)).length =
      ((gridCells n).filter (fun p => inN p.2)).length := by
    rw [← hmap, List.length_map]
  rw [hlen, filter_gridN_eq_sum n inN Prod.snd
    (fun p hp => let hm := (mem_gridCells_iff n p).mp hp; ⟨hm.2.2.1, hm.2.2.2.1⟩)
    (fun j h1 h2 => gridCells_col_degree n j h1 h2)]
  rw [← maskWeightN_eq_range n A.mem]
  exact A.weight_le

private theorem gridCells_length_le_sq (n : Nat) : (gridCells n).length ≤ n * n := by
  rw [gridCells_length]
  have hbound : ∀ l : List Nat, (∀ i ∈ l, n / i ≤ n) → (l.map (fun i => n / i)).sum ≤ l.length * n := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      have ha := hl a (List.mem_cons_self ..)
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  have res := hbound (List.range' 1 n) (fun i _ => Nat.div_le_self n i)
  rw [List.length_range'] at res
  exact res

def SysUnif (n : Nat) (hn : 48 ≤ n) : IncidenceSystem where
  Arm := Fin n
  Mask := MaskN n (by omega)
  L := 3 * n
  hL := by omega
  b := n + 1
  inMask := fun i A => A.mem i
  M := MN n
  M_nodup := MN_nodup n
  row_cap := MN_row_cap n (by omega)
  col_cap := MN_col_cap n (by omega)
  grid_small := by
    rw [MN_length]
    have hsq := gridCells_length_le_sq n
    have h9 := uniform_nine_sq_lt_pow_add1 n (by omega)
    have hpow : 2 ^ (n + 1) ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_two] at h9
    omega

private def liftN (n : Nat) (f : Fin (n - 1) → Bool) : Fin n → Bool :=
  fun i => if h : i.val < n - 1 then f ⟨i.val, h⟩ else true

private def mkMaskNOpt (n : Nat) (hn : 1 ≤ n) (f : Fin (n - 1) → Bool) : Option (MaskN n hn) :=
  if h : maskWeightN n (liftN n f) ≤ n + 1 then
    some ⟨liftN n f, by unfold liftN; simp, h⟩
  else none

private theorem mkMaskNOpt_inj {n : Nat} {hn : 1 ≤ n} {f₁ f₂ : Fin (n - 1) → Bool} {A : MaskN n hn}
    (h1 : mkMaskNOpt n hn f₁ = some A) (h2 : mkMaskNOpt n hn f₂ = some A) : f₁ = f₂ := by
  unfold mkMaskNOpt at h1 h2
  split at h1
  · split at h2
    · injection h1 with hA1; injection h2 with hA2
      have hmem : liftN n f₁ = liftN n f₂ := congrArg MaskN.mem (hA1.trans hA2.symm)
      funext i
      have hi := congrFun hmem ⟨i.val, by omega⟩
      simp only [liftN, i.isLt, ↓reduceDIte] at hi
      exact hi
    · cases h2
  · cases h1

noncomputable def allBoolFnsN (k : Nat) : List (Fin k → Bool) :=
  Classical.choose (exists_allBoolFns k)

theorem allBoolFnsN_spec (k : Nat) :
    (allBoolFnsN k).Nodup ∧ (∀ f, f ∈ allBoolFnsN k) ∧ (allBoolFnsN k).length = 2 ^ k :=
  Classical.choose_spec (exists_allBoolFns k)

noncomputable def allMasksN (n : Nat) (hn : 1 ≤ n) : List (MaskN n hn) :=
  (allBoolFnsN (n - 1)).filterMap (mkMaskNOpt n hn)

theorem allMasksN_nodup (n : Nat) (hn : 1 ≤ n) : (allMasksN n hn).Nodup := by
  unfold allMasksN
  have hgen : ∀ (l : List (Fin (n - 1) → Bool)), l.Nodup → (l.filterMap (mkMaskNOpt n hn)).Nodup := by
    intro l hndl
    induction l with
    | nil => simp
    | cons f fs ih =>
      have hnd' := List.nodup_cons.mp hndl
      rw [List.filterMap_cons]
      cases hopt : mkMaskNOpt n hn f with
      | none => exact ih hnd'.2
      | some A =>
        rw [List.nodup_cons]
        refine ⟨?_, ih hnd'.2⟩
        intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨g, hg, hoptg⟩
        exact hnd'.1 ((mkMaskNOpt_inj hopt hoptg) ▸ hg)
  exact hgen _ (allBoolFnsN_spec (n - 1)).1

theorem allMasksN_complete (n : Nat) (hn : 1 ≤ n) (A : MaskN n hn) : A ∈ allMasksN n hn := by
  let f : Fin (n - 1) → Bool := fun i => A.mem ⟨i.val, by omega⟩
  have hlift : liftN n f = A.mem := by
    funext i
    unfold liftN
    by_cases hi : i.val < n - 1
    · simp [hi, f]
    · simp only [hi, ↓reduceDIte]
      have hiTop : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
      rw [hiTop, A.hasTop]
  have hopt : mkMaskNOpt n hn f = some A := by
    unfold mkMaskNOpt
    have hw : maskWeightN n (liftN n f) ≤ n + 1 := hlift ▸ A.weight_le
    simp only [hw, ↓reduceDIte]
    congr 1; cases A; simp only [MaskN.mk.injEq]; exact hlift
  exact List.mem_filterMap.mpr ⟨f, (allBoolFnsN_spec (n - 1)).2.1 f, hopt⟩

theorem allMasksN_length_le (n : Nat) (hn : 1 ≤ n) : (allMasksN n hn).length ≤ 2 ^ (n - 1) := by
  unfold allMasksN
  have hlen : (allBoolFnsN (n - 1)).length = 2 ^ (n - 1) := (allBoolFnsN_spec (n - 1)).2.2
  have hfm : ∀ {α β : Type} (l : List α) (f : α → Option β), (l.filterMap f).length ≤ l.length := by
    intro α β l f; induction l with
    | nil => simp
    | cons a t ih => rw [List.filterMap_cons]; cases f a <;> simp <;> omega
  exact Nat.le_trans (hfm _ _) (Nat.le_of_eq hlen)

theorem maskN_half_cover (n : Nat) (hn : 1 ≤ n) (S : List (Fin n)) (hnd : S.Nodup) :
    ∃ A : MaskN n hn, S.length ≤ 2 * (S.filter (fun i => A.mem i)).length := by
  let S_nat : List Nat := (List.range' 1 n).filter (fun k => decide (∃ hk : k - 1 < n, (⟨k - 1, hk⟩ : Fin n) ∈ S))
  have hrange_inc : (List.range' 1 n).Pairwise (· < ·) := by
    have hgen : ∀ (s len : Nat), (List.range' s len).Pairwise (· < ·) := by
      intro s len; induction len generalizing s with
      | zero => simp
      | succ m ihm =>
        rw [List.range'_succ, List.pairwise_cons]
        refine ⟨fun y hy => ?_, ihm (s + 1)⟩
        rcases List.mem_range'.mp hy with ⟨r, _, rfl⟩; omega
    exact hgen 1 n
  have hS_inc : S_nat.Pairwise (· < ·) := hrange_inc.filter _
  have hS_pos : ∀ x ∈ S_nat, 1 ≤ x := fun x hx => ((mem_range'_1_iff n x).mp (List.mem_filter.mp hx).1).1
  have hS_rng : ∀ x ∈ S_nat, 1 ≤ x ∧ x ≤ n := fun x hx => (mem_range'_1_iff n x).mp (List.mem_filter.mp hx).1
  let A_list := chooseMask n S_nat
  have htop_in : n ∈ A_list := half_cover_mask_contains_n n S_nat
  have hA_nd : A_list.Nodup := half_cover_mask_nodup n S_nat hS_inc
  have hA_rng := half_cover_mask_in_range n hn S_nat hS_rng
  have hA_wt : weight n A_list ≤ n + 1 := half_cover_mask_weight_le n hn S_nat hS_inc hS_pos
  have hA_cov : S_nat.length ≤ 2 * (S_nat.filter (fun x => decide (x ∈ A_list))).length :=
    half_cover_mask_half_cover n S_nat hS_inc
  let memA : Fin n → Bool := fun i => decide (i.val + 1 ∈ A_list)
  have hhasTop : memA ⟨n - 1, by omega⟩ = true := decide_eq_true (by simpa [Nat.sub_add_cancel hn] using htop_in)
  have hwt_eq : maskWeightN n memA = weight n A_list := by
    unfold maskWeightN weight
    have hnd_f : ((List.finRange n).filter memA).Nodup := (List.nodup_finRange n).filter memA
    have hmap_nd : (((List.finRange n).filter memA).map (fun i : Fin n => i.val + 1)).Nodup :=
      nodup_map_inj (fun a b h => Fin.ext (by omega)) hnd_f
    have hiff : ∀ x, x ∈ ((List.finRange n).filter memA).map (fun i : Fin n => i.val + 1) ↔ x ∈ A_list := by
      intro x; constructor
      · intro hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hi).2
      · intro hx
        have hr := hA_rng x hx
        refine List.mem_map.mpr ⟨⟨x - 1, by omega⟩, ?_, by show x - 1 + 1 = x; omega⟩
        rw [List.mem_filter]
        refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
        simpa [Nat.sub_add_cancel hr.1] using hx
    have hcomp : ((List.finRange n).filter memA).map (fun i : Fin n => n / (i.val + 1)) =
        (((List.finRange n).filter memA).map (fun i : Fin n => i.val + 1)).map (fun k => n / k) := by
      rw [List.map_map]; rfl
    rw [hcomp]
    exact FactorSystem.sum_nodup_eq (fun i => n / i) hmap_nd hA_nd hiff
  let A : MaskN n hn := ⟨memA, hhasTop, hwt_eq.symm ▸ hA_wt⟩
  refine ⟨A, ?_⟩
  have hS_len_eq : S_nat.length = S.length := by
    have hnd_Sn : S_nat.Nodup := hS_inc.imp (fun h => Nat.ne_of_lt h)
    have hnd_Sm : (S.map (fun i : Fin n => i.val + 1)).Nodup :=
      nodup_map_inj (fun a b h => Fin.ext (by omega)) hnd
    have hiff : ∀ k, k ∈ S_nat ↔ k ∈ S.map (fun i : Fin n => i.val + 1) := by
      intro k; constructor
      · intro hk
        rcases List.mem_filter.mp hk with ⟨hr, hdec⟩
        rcases of_decide_eq_true hdec with ⟨hkl, hmem⟩
        have hr' := (mem_range'_1_iff n k).mp hr
        exact List.mem_map.mpr ⟨⟨k - 1, hkl⟩, hmem, by show k - 1 + 1 = k; omega⟩
      · intro hk
        rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
        rw [List.mem_filter]
        refine ⟨(mem_range'_1_iff n (i.val + 1)).mpr ⟨by omega, by omega⟩, decide_eq_true ⟨by omega, ?_⟩⟩
        simpa using hi
    have h1 := nodup_length_le_of_subset hnd_Sn (fun k hk => (hiff k).mp hk)
    have h2 := nodup_length_le_of_subset hnd_Sm (fun k hk => (hiff k).mpr hk)
    rw [List.length_map] at h1 h2; omega
  have hhit_eq : (S_nat.filter (fun x => decide (x ∈ A_list))).length = (S.filter (fun i => A.mem i)).length := by
    have hnd_1 : (S_nat.filter (fun x => decide (x ∈ A_list))).Nodup :=
      (hS_inc.imp (fun h => Nat.ne_of_lt h)).filter _
    have hnd_2 : ((S.filter (fun i => A.mem i)).map (fun i : Fin n => i.val + 1)).Nodup :=
      nodup_map_inj (fun a b h => Fin.ext (by omega)) (hnd.filter _)
    have hiff : ∀ k, k ∈ S_nat.filter (fun x => decide (x ∈ A_list)) ↔
        k ∈ (S.filter (fun i => A.mem i)).map (fun i : Fin n => i.val + 1) := by
      intro k; constructor
      · intro hk
        rcases List.mem_filter.mp hk with ⟨hkS, hkA⟩
        rcases List.mem_filter.mp hkS with ⟨hr, hdec⟩
        rcases of_decide_eq_true hdec with ⟨hkl, hmem⟩
        have hr' := (mem_range'_1_iff n k).mp hr
        refine List.mem_map.mpr ⟨⟨k - 1, hkl⟩, List.mem_filter.mpr ⟨hmem, ?_⟩, by show k - 1 + 1 = k; omega⟩
        change decide ((k - 1) + 1 ∈ A_list) = true
        rw [Nat.sub_add_cancel hr'.1]; exact hkA
      · intro hk
        rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
        rcases List.mem_filter.mp hi with ⟨hiS, hiA⟩
        rw [List.mem_filter]
        refine ⟨List.mem_filter.mpr ⟨(mem_range'_1_iff n (i.val + 1)).mpr ⟨by omega, by omega⟩,
          decide_eq_true ⟨by omega, by simpa using hiS⟩⟩, hiA⟩
    have h1 := nodup_length_le_of_subset hnd_1 (fun k hk => (hiff k).mp hk)
    have h2 := nodup_length_le_of_subset hnd_2 (fun k hk => (hiff k).mpr hk)
    rw [List.length_map] at h1 h2; omega
  rw [← hS_len_eq, ← hhit_eq]; exact hA_cov

/-- The uniform family `FactorUnif n` for EVERY `n ≥ 48` with `L(n) = 3n, D(n) = 6n - 1`. -/
noncomputable def FactorUnif (n : Nat) (hn : 48 ≤ n) : FactorSystem where
  toIncidenceSystem := SysUnif n hn
  topArm := ⟨n - 1, by omega⟩
  arms := List.finRange n
  arms_nodup := List.nodup_finRange n
  arms_complete := List.mem_finRange
  masks := allMasksN n (by omega)
  masks_nodup := allMasksN_nodup n (by omega)
  masks_complete := allMasksN_complete n (by omega)
  top_in_all := fun A => A.hasTop
  half_cover := maskN_half_cover n (by omega)
  hL3 := by change 3 ≤ 3 * n; omega
  N_sq_lt := by
    have hlen_a : (List.finRange n).length = n := List.length_finRange
    have hlen_m : (allMasksN n (by omega)).length ≤ 2 ^ (n - 1) := allMasksN_length_le n (by omega)
    have hq := uniform_quad_lt_pow_sub1 n (by omega)
    have h9 := uniform_nine_sq_lt_pow_add1 n (by omega)
    have hN_lt : 2 + (3 * n - 1) * ((List.finRange n).length + (allMasksN n (by omega)).length) <
        3 * n * 2 ^ (n - 1) := by
      rw [hlen_a, Nat.mul_add]
      have h3n : 3 * n = (3 * n - 1) + 1 := by omega
      have h1 : 2 + (3 * n - 1) * n = 3 * n ^ 2 - n + 2 := by
        rw [Nat.pow_two]
        have hmul : 3 * n * n = (3 * n - 1) * n + n := by
          calc 3 * n * n = ((3 * n - 1) + 1) * n := by rw [← h3n]
            _ = (3 * n - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
        have h3assoc : 3 * (n * n) = 3 * n * n := (Nat.mul_assoc 3 n n).symm
        omega
      have h2 : (3 * n - 1) * (allMasksN n (by omega)).length ≤ (3 * n - 1) * 2 ^ (n - 1) :=
        Nat.mul_le_mul_left _ hlen_m
      have h3 : 3 * n * 2 ^ (n - 1) = (3 * n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) := by
        calc 3 * n * 2 ^ (n - 1) = ((3 * n - 1) + 1) * 2 ^ (n - 1) := by rw [← h3n]
          _ = (3 * n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsq_lt : (2 + (3 * n - 1) * ((List.finRange n).length + (allMasksN n (by omega)).length)) ^ 2 <
        (3 * n * 2 ^ (n - 1)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_lt_mul_of_lt_of_lt hN_lt hN_lt
    have hrhs_eq : (3 * n * 2 ^ (n - 1)) ^ 2 = (9 * n ^ 2) * 2 ^ (2 * n - 2) := by
      rw [Nat.pow_two, Nat.pow_two]
      have hexp : 2 ^ (n - 1) * 2 ^ (n - 1) = 2 ^ (2 * n - 2) := by
        rw [← Nat.pow_add]; congr 1; omega
      calc 3 * n * 2 ^ (n - 1) * (3 * n * 2 ^ (n - 1))
          = (3 * n * (3 * n)) * (2 ^ (n - 1) * 2 ^ (n - 1)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = (9 * (n * n)) * 2 ^ (2 * n - 2) := by
            rw [hexp]; congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hpow_final : (9 * n ^ 2) * 2 ^ (2 * n - 2) < 2 ^ (3 * n - 1) := by
      have hexp : 2 ^ (3 * n - 1) = 2 ^ (n + 1) * 2 ^ (2 * n - 2) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hexp]
      exact Nat.mul_lt_mul_of_pos_right h9 (Nat.pow_pos (by omega))
    exact Nat.lt_trans (hrhs_eq ▸ hsq_lt) hpow_final

/-- THEOREM (UNIFORM CONSTRUCTIVE FAMILY):
    For EVERY integer `n ≥ 48`, `J_n = FactorUnif n` (`L = 3n, D = 6n - 1`) is a
    finite connected graph with `π(J_n) = 2^(6n - 1)` whose Cartesian square violates
    Graham's Conjecture by an additive gap of at least `|M_n| - 4(n + 1) ≥ 1`. -/
theorem uniform_family_disproof_all_ge_48 (n : Nat) (hn : 48 ≤ n) :
    let F := FactorUnif n hn
    4 * (n + 1) < (gridCells n).length ∧
    (∀ u w : F.JVert, F.JConnected u w) ∧
    (∀ t : F.JVert, ∀ C : F.FConfig, F.fMass C = 2 ^ (6 * n - 1) → F.FSolvable C t) ∧
    (∃ C : F.FConfig, F.fMass C = 2 ^ (6 * n - 1) - 1 ∧ ¬ F.FSolvable C .s) ∧
    (∃ C_exact : F.Config, F.sqMass C_exact = (2 ^ (6 * n - 1)) ^ 2 ∧ ¬ F.Solvable C_exact (.s, .s)) ∧
    (∃ C_max : F.Config,
      F.sqMass C_max = (2 ^ (6 * n - 1)) ^ 2 + ((gridCells n).length - 4 * (n + 1) - 1) ∧
      ¬ F.Solvable C_max (.s, .s)) := by
  dsimp only
  have hD : (FactorUnif n hn).D = 6 * n - 1 := by
    change 2 * (3 * n) - 1 = 6 * n - 1; omega
  have hM : (FactorUnif n hn).M.length = (gridCells n).length := MN_length n
  have hb : (FactorUnif n hn).b = n + 1 := rfl
  have hgap_gc : 4 * (n + 1) < (gridCells n).length := gridCount_gap_all_ge_48 n hn
  have hgap : 4 * (FactorUnif n hn).b < (FactorUnif n hn).M.length := by rw [hb, hM]; exact hgap_gc
  rcases (FactorUnif n hn).general_weighted_incidence_square_disproof hgap with
    ⟨hconn, hall, hlow, hexact, hmax⟩
  rw [hD] at hall hlow hexact hmax
  rw [hM, hb] at hmax
  exact ⟨hgap_gc, hconn, hall, hlow, hexact, hmax⟩

/-- THEOREM (UNBOUNDED ADDITIVE GAP):
    For EVERY natural number `G`, there exists `n ≥ 48` such that the finite connected
    graph `J_n` (`π(J_n) = 2^(6n - 1)`) admits an unsolvable configuration on
    `J_n □ J_n` at target `(s, s)` of total mass `π(J_n)^2 + G`, proving
    `π(J_n □ J_n, (s, s)) - π(J_n)^2 ≥ G + 1 → ∞` as `n → ∞`! -/
theorem unbounded_additive_gap_square_disproof (G : Nat) :
    ∃ (n : Nat) (hn : 48 ≤ n),
      let F := FactorUnif n hn
      (∀ u w : F.JVert, F.JConnected u w) ∧
      (∀ t : F.JVert, ∀ C : F.FConfig, F.fMass C = 2 ^ (6 * n - 1) → F.FSolvable C t) ∧
      (∃ C : F.FConfig, F.fMass C = 2 ^ (6 * n - 1) - 1 ∧ ¬ F.FSolvable C .s) ∧
      (∃ C_gap : F.Config,
        F.sqMass C_gap = (2 ^ (6 * n - 1)) ^ 2 + G ∧
        ¬ F.Solvable C_gap (.s, .s)) := by
  rcases gridCount_gap_unbounded (G + 1) with ⟨n, hn, hgap_ge⟩
  refine ⟨n, hn, ?_⟩
  dsimp only
  rcases uniform_family_disproof_all_ge_48 n hn with ⟨hgap_pos, hconn, hall, hlow, _, _⟩
  refine ⟨hconn, hall, hlow, ?_⟩
  let F := FactorUnif n hn
  have hD : F.D = 6 * n - 1 := by change 2 * (3 * n) - 1 = 6 * n - 1; omega
  have hM : F.M.length = (gridCells n).length := MN_length n
  have hb : F.b = n + 1 := rfl
  have hM_le_sq : F.M.length ≤ (2 ^ F.D) ^ 2 := by
    have hg := F.grid_small
    have hLD : F.L ≤ F.D := by unfold IncidenceSystem.D; have := F.hL3; omega
    have h1 : 2 ^ F.L ≤ 2 ^ F.D := Nat.pow_le_pow_right (by omega) hLD
    have h2 : 2 ^ F.D ≤ (2 ^ F.D) ^ 2 := by
      rw [Nat.pow_two]; calc 2 ^ F.D = 1 * 2 ^ F.D := (Nat.one_mul _).symm
        _ ≤ 2 ^ F.D * 2 ^ F.D := Nat.mul_le_mul_right _ Nat.one_le_two_pow
    omega
  refine ⟨F.initConfig ((2 ^ (6 * n - 1)) ^ 2 + G - F.M.length), ?_, ?_⟩
  · rw [F.sqMass_initConfig]
    rw [hD] at hM_le_sq
    omega
  · apply F.product_unsolvable_of_pile_lt
    rw [two_pow_two_mul, hD, hM, hb]
    rw [hD, hM] at hM_le_sq
    omega

end UniformFamily

-- ============================================================================
-- Section 7c: Compact Variant (L = 100, D = 199, Q = 2^199)
--             Unconditional exact count F = |A_48| = 5,894,679,808,950 via DP
-- ============================================================================

section CompactVariant100

private local instance instDecEqFinBool (k : Nat) : DecidableEq (Fin k → Bool) := fun f g =>
  if h : fnNEq k f g = true then isTrue ((fnNEq_iff k f g).mp h)
  else isFalse (fun heq => h ((fnNEq_iff k f g).mpr heq))

private def subsetWeight (k : Nat) (w : Nat → Nat) (f : Fin k → Bool) : Nat :=
  (((List.finRange k).filter f).map (fun i => w i.val)).sum

private def dpStep (wk : Nat) (dp : List Nat) : List Nat :=
  dp.take wk ++ List.zipWith (· + ·) (dp.drop wk) dp

private def dpRun (w : Nat → Nat) : Nat → List Nat
  | 0 => List.replicate 49 1
  | k + 1 => dpStep (w k) (dpRun w k)

private theorem dpStep_length (wk : Nat) (dp : List Nat) : (dpStep wk dp).length = dp.length := by
  unfold dpStep
  simp only [List.length_append, List.length_take, List.length_zipWith, List.length_drop]
  omega

private theorem dpRun_length (w : Nat → Nat) (k : Nat) : (dpRun w k).length = 49 := by
  induction k with
  | zero => simp [dpRun]
  | succ m ih => rw [dpRun, dpStep_length, ih]

private theorem dpStep_getElem (wk : Nat) (dp : List Nat) (c : Nat) (hc : c < dp.length) :
    (dpStep wk dp)[c]'(by rw [dpStep_length]; exact hc) =
    dp[c]'hc + if h : wk ≤ c then dp[c - wk]'(by omega) else 0 := by
  unfold dpStep
  by_cases hlt : c < wk
  · have hnot : ¬ wk ≤ c := by omega
    have hlt_take : c < (dp.take wk).length := by simp only [List.length_take]; omega
    rw [List.getElem_append_left hlt_take, List.getElem_take]
    simp only [hnot, ↓reduceDIte, Nat.add_zero]
  · have hge : wk ≤ c := by omega
    have htake_len : (dp.take wk).length = wk := by simp only [List.length_take]; omega
    rw [List.getElem_append_right (by omega)]
    simp only [htake_len, List.getElem_zipWith, List.getElem_drop, hge, ↓reduceDIte]
    have hadd : wk + (c - wk) = c := by omega
    simp only [hadd]

private theorem nodup_map_inj_on {α β : Type} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih ha.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    exact ha.1 ((hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hba.symm) ▸ hb)

private theorem list_filter_split_bool {α : Type} (l : List α) (P Q : α → Bool) :
    (l.filter P).length =
    (l.filter (fun x => P x && !Q x)).length + (l.filter (fun x => P x && Q x)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hP : P a <;> cases hQ : Q a <;> simp <;> omega

private theorem finRange_succ_last (k : Nat) :
    List.finRange (k + 1) = (List.finRange k).map (fun i => ⟨i.val, by omega⟩) ++ [⟨k, Nat.lt_succ_self k⟩] := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.length_finRange] at h1
    by_cases hlt : idx < k
    · have hlen1 : ((List.finRange k).map (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 1)))).length = k := by simp
      rw [List.getElem_append_left (by omega)]
      apply Fin.ext; simp
    · have hidx : idx = k := by omega
      have hlen1 : ((List.finRange k).map (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 1)))).length = k := by simp
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      apply Fin.ext; simp [hidx]

private theorem subsetWeight_succ (k : Nat) (w : Nat → Nat) (g : Fin (k + 1) → Bool) :
    subsetWeight (k + 1) w g =
    subsetWeight k w (fun i => g ⟨i.val, by omega⟩) + (if g ⟨k, Nat.lt_succ_self k⟩ then w k else 0) := by
  unfold subsetWeight
  rw [finRange_succ_last k, List.filter_append, List.map_append, List.sum_append]
  have h1 : ((List.finRange k).map (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 1)))).filter g =
      ((List.finRange k).filter (fun i => g ⟨i.val, by omega⟩)).map (fun i => ⟨i.val, by omega⟩) := by
    rw [List.filter_map]; rfl
  rw [h1, List.map_map]
  have hcomp : ((fun i : Fin (k + 1) => w i.val) ∘ fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 1))) =
      fun i : Fin k => w i.val := rfl
  rw [hcomp]
  cases hg : g ⟨k, Nat.lt_succ_self k⟩ <;> simp [hg]

private theorem nodup_complete_filter_length_eq {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (h1 : l₁.Nodup) (hc1 : ∀ x, x ∈ l₁) (h2 : l₂.Nodup) (hc2 : ∀ x, x ∈ l₂) (P : α → Bool) :
    (l₁.filter P).length = (l₂.filter P).length := by
  have ha := nodup_length_le_of_subset (h1.filter P) (fun x hx =>
    List.mem_filter.mpr ⟨hc2 x, (List.mem_filter.mp hx).2⟩)
  have hb := nodup_length_le_of_subset (h2.filter P) (fun x hx =>
    List.mem_filter.mpr ⟨hc1 x, (List.mem_filter.mp hx).2⟩)
  omega

private theorem dpRun_spec (w : Nat → Nat) (k : Nat) :
    ∀ (c : Nat) (hc : c < 49), (dpRun w k)[c]'(by rw [dpRun_length]; exact hc) =
      ((allBoolFnsN k).filter (fun f => decide (subsetWeight k w f ≤ c))).length := by
  induction k with
  | zero =>
    intro c hc
    have h0 : (dpRun w 0)[c]'(by rw [dpRun_length]; exact hc) = 1 := by
      exact List.getElem_replicate ..
    rw [h0]
    have hall : (allBoolFnsN 0).filter (fun f => decide (subsetWeight 0 w f ≤ c)) = allBoolFnsN 0 := by
      rw [List.filter_eq_self]
      intro f _
      apply decide_eq_true
      simp [subsetWeight]
    rw [hall, (allBoolFnsN_spec 0).2.2]
  | succ m ih =>
    intro c hc
    have hlen : (dpRun w m).length = 49 := dpRun_length w m
    have hc_m : c < (dpRun w m).length := by omega
    have hstep : (dpRun w (m + 1))[c]'(by rw [dpRun_length]; exact hc) =
        (dpRun w m)[c]'hc_m + if h : w m ≤ c then (dpRun w m)[c - w m]'(by omega) else 0 :=
      dpStep_getElem (w m) (dpRun w m) c hc_m
    rw [hstep, ih c hc]
    have hsplit := list_filter_split_bool (allBoolFnsN (m + 1))
      (fun g => decide (subsetWeight (m + 1) w g ≤ c)) (fun g => g ⟨m, Nat.lt_succ_self m⟩)
    rw [hsplit]
    let rest : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun g i => g ⟨i.val, by omega⟩
    let extB (b : Bool) (f : Fin m → Bool) : Fin (m + 1) → Bool :=
      fun i => if h : i.val < m then f ⟨i.val, h⟩ else b
    have hext_rest : ∀ (b : Bool) (g : Fin (m + 1) → Bool), g ⟨m, Nat.lt_succ_self m⟩ = b → extB b (rest g) = g := by
      intro b g hgm; funext i; unfold extB rest
      by_cases hi : i.val < m
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hm : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; simp; omega)
        rw [hm, hgm]
    have hrest_ext : ∀ (b : Bool) (f : Fin m → Bool), rest (extB b f) = f := by
      intro b f; funext i; simp [rest, extB, i.isLt]
    have hext_last : ∀ (b : Bool) (f : Fin m → Bool), extB b f ⟨m, Nat.lt_succ_self m⟩ = b := by
      intro b f; simp [extB]
    have hspec_m := allBoolFnsN_spec m
    have hspec_s := allBoolFnsN_spec (m + 1)
    have hfalse : ((allBoolFnsN (m + 1)).filter (fun g =>
        decide (subsetWeight (m + 1) w g ≤ c) && !g ⟨m, Nat.lt_succ_self m⟩)).length =
        ((allBoolFnsN m).filter (fun f => decide (subsetWeight m w f ≤ c))).length := by
      let L1 := (allBoolFnsN (m + 1)).filter (fun g =>
        decide (subsetWeight (m + 1) w g ≤ c) && !g ⟨m, Nat.lt_succ_self m⟩)
      let L2 := (allBoolFnsN m).filter (fun f => decide (subsetWeight m w f ≤ c))
      have hnd1 : L1.Nodup := hspec_s.1.filter _
      have hnd2 : L2.Nodup := hspec_m.1.filter _
      have h12 : L1.length ≤ L2.length := by
        have hinj : ∀ g₁ ∈ L1, ∀ g₂ ∈ L1, rest g₁ = rest g₂ → g₁ = g₂ := by
          intro g₁ hg₁ g₂ hg₂ hr
          have hb1 : g₁ ⟨m, Nat.lt_succ_self m⟩ = false := by
            have h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg₁).2).2
            cases hv : g₁ ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
          have hb2 : g₂ ⟨m, Nat.lt_succ_self m⟩ = false := by
            have h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg₂).2).2
            cases hv : g₂ ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
          rw [← hext_rest false g₁ hb1, ← hext_rest false g₂ hb2, hr]
        have hnd_map : (L1.map rest).Nodup := nodup_map_inj_on rest L1 hnd1 hinj
        have hsub : ∀ f ∈ L1.map rest, f ∈ L2 := by
          intro f hf
          rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
          have hcond := Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2
          have hbf : g ⟨m, Nat.lt_succ_self m⟩ = false := by cases hv : g ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
          have hwt := of_decide_eq_true hcond.1
          rw [subsetWeight_succ, hbf] at hwt
          exact List.mem_filter.mpr ⟨hspec_m.2.1 _, decide_eq_true (by simpa [rest] using hwt)⟩
        have hle := nodup_length_le_of_subset hnd_map hsub
        simpa [List.length_map] using hle
      have h21 : L2.length ≤ L1.length := by
        have hinj : ∀ f₁ f₂, extB false f₁ = extB false f₂ → f₁ = f₂ := fun f₁ f₂ h => by
          rw [← hrest_ext false f₁, ← hrest_ext false f₂, h]
        have hnd_map : (L2.map (extB false)).Nodup := nodup_map_inj hinj hnd2
        have hsub : ∀ g ∈ L2.map (extB false), g ∈ L1 := by
          intro g hg
          rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
          have hwt := of_decide_eq_true (List.mem_filter.mp hf).2
          refine List.mem_filter.mpr ⟨hspec_s.2.1 _, Bool.and_eq_true_iff.mpr ⟨?_, by simp [hext_last]⟩⟩
          apply decide_eq_true
          rw [subsetWeight_succ, hext_last]
          have hreq : (fun i : Fin m => extB false f ⟨i.val, by omega⟩) = f := hrest_ext false f
          rw [hreq]; simpa using hwt
        have hle := nodup_length_le_of_subset hnd_map hsub
        simpa [List.length_map] using hle
      exact Nat.le_antisymm h12 h21
    have htrue : ((allBoolFnsN (m + 1)).filter (fun g =>
        decide (subsetWeight (m + 1) w g ≤ c) && g ⟨m, Nat.lt_succ_self m⟩)).length =
        if h : w m ≤ c then (dpRun w m)[c - w m]'(by omega) else 0 := by
      by_cases hwm : w m ≤ c
      · simp only [hwm, ↓reduceDIte]
        rw [ih (c - w m) (by omega)]
        let L1 := (allBoolFnsN (m + 1)).filter (fun g =>
          decide (subsetWeight (m + 1) w g ≤ c) && g ⟨m, Nat.lt_succ_self m⟩)
        let L2 := (allBoolFnsN m).filter (fun f => decide (subsetWeight m w f ≤ c - w m))
        have hnd1 : L1.Nodup := hspec_s.1.filter _
        have hnd2 : L2.Nodup := hspec_m.1.filter _
        have h12 : L1.length ≤ L2.length := by
          have hinj : ∀ g₁ ∈ L1, ∀ g₂ ∈ L1, rest g₁ = rest g₂ → g₁ = g₂ := by
            intro g₁ hg₁ g₂ hg₂ hr
            have hb1 := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg₁).2).2
            have hb2 := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg₂).2).2
            rw [← hext_rest true g₁ hb1, ← hext_rest true g₂ hb2, hr]
          have hnd_map : (L1.map rest).Nodup := nodup_map_inj_on rest L1 hnd1 hinj
          have hsub : ∀ f ∈ L1.map rest, f ∈ L2 := by
            intro f hf
            rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
            have hcond := Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2
            have hwt := of_decide_eq_true hcond.1
            rw [subsetWeight_succ, hcond.2] at hwt
            simp only [↓reduceIte] at hwt
            have hwt' : subsetWeight m w (rest g) + w m ≤ c := hwt
            exact List.mem_filter.mpr ⟨hspec_m.2.1 _, decide_eq_true (by omega)⟩
          have hle := nodup_length_le_of_subset hnd_map hsub
          simpa [List.length_map] using hle
        have h21 : L2.length ≤ L1.length := by
          have hinj : ∀ f₁ f₂, extB true f₁ = extB true f₂ → f₁ = f₂ := fun f₁ f₂ h => by
            rw [← hrest_ext true f₁, ← hrest_ext true f₂, h]
          have hnd_map : (L2.map (extB true)).Nodup := nodup_map_inj hinj hnd2
          have hsub : ∀ g ∈ L2.map (extB true), g ∈ L1 := by
            intro g hg
            rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
            have hwt := of_decide_eq_true (List.mem_filter.mp hf).2
            refine List.mem_filter.mpr ⟨hspec_s.2.1 _, Bool.and_eq_true_iff.mpr ⟨?_, hext_last true f⟩⟩
            apply decide_eq_true
            rw [subsetWeight_succ, hext_last]
            have hreq : (fun i : Fin m => extB true f ⟨i.val, by omega⟩) = f := hrest_ext true f
            rw [hreq]; simp only [↓reduceIte]; omega
          have hle := nodup_length_le_of_subset hnd_map hsub
          simpa [List.length_map] using hle
        exact Nat.le_antisymm h12 h21
      · simp only [hwm, ↓reduceDIte]
        have hnil : (allBoolFnsN (m + 1)).filter (fun g =>
            decide (subsetWeight (m + 1) w g ≤ c) && g ⟨m, Nat.lt_succ_self m⟩) = [] := by
          rw [List.filter_eq_nil_iff]
          intro g _ hcond
          have hc' := Bool.and_eq_true_iff.mp hcond
          have hwt := of_decide_eq_true hc'.1
          rw [subsetWeight_succ, hc'.2] at hwt
          simp only [↓reduceIte] at hwt
          omega
        rw [hnil]; rfl
    rw [hfalse, htrue]

private theorem dp48_eval :
    (dpRun (fun i => 48 / (i + 1)) 47)[48]'(by rw [dpRun_length]; omega) = F_exact_48 := by
  decide

/-- Exact machine-checked count of the 48-arm mask family:
    `|A_48| = 5,894,679,808,950`! -/
theorem allMasks48_exact_length : allMasks48.length = F_exact_48 := by
  have hdp := dpRun_spec (fun i => 48 / (i + 1)) 47 48 (by omega)
  rw [dp48_eval] at hdp
  have hmw : ∀ f : Fin 47 → Bool,
      maskWeight48 (lift47 f) = subsetWeight 47 (fun i => 48 / (i + 1)) f + 1 := by
    intro f
    unfold maskWeight48 subsetWeight
    rw [finRange_succ_last 47, List.filter_append, List.map_append, List.sum_append]
    have h1 : ((List.finRange 47).map (fun i : Fin 47 => (⟨i.val, by omega⟩ : Fin 48))).filter (lift47 f) =
        ((List.finRange 47).filter f).map (fun i => ⟨i.val, by omega⟩) := by
      rw [List.filter_map]
      congr 1
    rw [h1, List.map_map]
    simp
    rfl
  have hfm_len : allMasks48.length =
      (allBoolFns47.filter (fun f => decide (maskWeight48 (lift47 f) ≤ 49))).length := by
    unfold allMasks48
    have hgen : ∀ l : List (Fin 47 → Bool),
        (l.filterMap mkMask48Opt).length =
        (l.filter (fun f => decide (maskWeight48 (lift47 f) ≤ 49))).length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.filterMap_cons, List.filter_cons]
        by_cases hw : maskWeight48 (lift47 a) ≤ 49
        · have hopt : mkMask48Opt a = some ⟨lift47 a, lift47_has48 a, hw⟩ := by
            unfold mkMask48Opt; simp only [hw, ↓reduceDIte]
          simp only [hopt, hw, decide_true, ↓reduceIte, List.length_cons, ih]
        · have hopt : mkMask48Opt a = none := by
            unfold mkMask48Opt; simp only [hw, ↓reduceDIte]
          simp only [hopt, hw, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    exact hgen allBoolFns47
  have hfilt_congr : allBoolFns47.filter (fun f => decide (maskWeight48 (lift47 f) ≤ 49)) =
      allBoolFns47.filter (fun f => decide (subsetWeight 47 (fun i => 48 / (i + 1)) f ≤ 48)) := by
    apply List.filter_congr; intro f _
    rw [hmw f]
    by_cases h : subsetWeight 47 (fun i => 48 / (i + 1)) f ≤ 48
    · have h' : subsetWeight 47 (fun i => 48 / (i + 1)) f + 1 ≤ 49 := by omega
      simp [h, h']
    · have h' : ¬ subsetWeight 47 (fun i => 48 / (i + 1)) f + 1 ≤ 49 := by omega
      simp [h, h']
  have heq_lists := nodup_complete_filter_length_eq allBoolFns47 (allBoolFnsN 47)
    allBoolFns47_spec.1 allBoolFns47_spec.2.1
    (allBoolFnsN_spec 47).1 (allBoolFnsN_spec 47).2.1
    (fun f => decide (subsetWeight 47 (fun i => 48 / (i + 1)) f ≤ 48))
  rw [hfm_len, hfilt_congr, heq_lists, ← hdp]

/-- Complete Compact FactorSystem (`L = 100, D = 199, N = 583,573,301,090,804`). -/
noncomputable def Factor48_Compact : FactorSystem where
  toIncidenceSystem := Sys48_Compact
  topArm := ⟨47, by omega⟩
  arms := List.finRange 48
  arms_nodup := List.nodup_finRange 48
  arms_complete := List.mem_finRange
  masks := allMasks48
  masks_nodup := allMasks48_nodup
  masks_complete := allMasks48_complete
  top_in_all := fun A => A.has48
  half_cover := mask48_half_cover
  hL3 := by change 3 ≤ 100; omega
  N_sq_lt := by
    have ha : (List.finRange 48).length = 48 := List.length_finRange
    have hm : allMasks48.length = F_exact_48 := allMasks48_exact_length
    change (2 + (100 - 1) * ((List.finRange 48).length + allMasks48.length)) ^ 2 < 2 ^ (100 - 1)
    rw [ha, hm]
    exact compact_100_valid.1

/-- THEOREM (COMPACT VARIANT, UNCONDITIONAL):
    At the exact minimum full-family junction level `L = 100` (`D = 199, Q = 2^199`),
    `J_48^(100)` has exact order `N = 583,573,301,090,804`, satisfies `π(J_48^(100)) = 2^199`,
    and fails at `(s, s)` on `J_48^(100) □ J_48^(100)` at both `(2^199)^2` and `(2^199)^2 + 1`! -/
theorem graham_disproved_on_J48_compact :
    Factor48_Compact.N = 583573301090804 ∧
    (∀ u w : Factor48_Compact.JVert, Factor48_Compact.JConnected u w) ∧
    (∀ t : Factor48_Compact.JVert, ∀ C : Factor48_Compact.FConfig,
      Factor48_Compact.fMass C = 2 ^ 199 → Factor48_Compact.FSolvable C t) ∧
    (∃ C : Factor48_Compact.FConfig,
      Factor48_Compact.fMass C = 2 ^ 199 - 1 ∧ ¬ Factor48_Compact.FSolvable C .s) ∧
    (∃ C_exact : Factor48_Compact.Config,
      Factor48_Compact.sqMass C_exact = (2 ^ 199) ^ 2 ∧ ¬ Factor48_Compact.Solvable C_exact (.s, .s)) ∧
    (∃ C_plus1 : Factor48_Compact.Config,
      Factor48_Compact.sqMass C_plus1 = (2 ^ 199) ^ 2 + 1 ∧ ¬ Factor48_Compact.Solvable C_plus1 (.s, .s)) := by
  have hN : Factor48_Compact.N = 583573301090804 := by
    unfold FactorSystem.N
    change 2 + (100 - 1) * ((List.finRange 48).length + allMasks48.length) = 583573301090804
    rw [List.length_finRange, allMasks48_exact_length]
    rfl
  have hD : Factor48_Compact.D = 199 := rfl
  have hM : Factor48_Compact.M.length = 198 := M48_length
  have hb : Factor48_Compact.b = 49 := rfl
  have hgap : 4 * Factor48_Compact.b < Factor48_Compact.M.length := by rw [hb, hM]; decide
  rcases Factor48_Compact.general_weighted_incidence_square_disproof hgap with
    ⟨hconn, hall, hlow, hexact, hmax⟩
  rw [hD] at hall hlow hexact hmax
  rw [hM, hb] at hmax
  exact ⟨hN, hconn, hall, hlow, hexact, hmax⟩

end CompactVariant100

end FactorTheory

end IncidenceSquare

-- ============================================================================
-- Section 8: Exact Axiom Audit (must stay within {propext, Classical.choice, Quot.sound})
-- ============================================================================

#print axioms IncidenceSquare.grid48_count
#print axioms IncidenceSquare.grid48_nodup
#print axioms IncidenceSquare.gridCells_row_degree
#print axioms IncidenceSquare.gridCells_col_degree
#print axioms IncidenceSquare.hyperbola48_identity
#print axioms IncidenceSquare.strict_obstruction_48
#print axioms IncidenceSquare.baseline_N_sq_lt_pow127
#print axioms IncidenceSquare.compact_100_valid
#print axioms IncidenceSquare.compact_99_fails
#print axioms IncidenceSquare.uniform_quad_lt_pow_sub1
#print axioms IncidenceSquare.uniform_nine_sq_lt_pow_add1
#print axioms IncidenceSquare.half_cover_mask_contains_n
#print axioms IncidenceSquare.half_cover_mask_nodup
#print axioms IncidenceSquare.half_cover_mask_in_range
#print axioms IncidenceSquare.half_cover_mask_half_cover
#print axioms IncidenceSquare.half_cover_mask_weight_le
#print axioms IncidenceSquare.IncidenceSystem.rising_edge_R_subset
#print axioms IncidenceSquare.IncidenceSystem.four_mul_R_le_W
#print axioms IncidenceSquare.IncidenceSystem.neighbor_of_target_bounds
#print axioms IncidenceSquare.IncidenceSystem.invariant_step
#print axioms IncidenceSquare.IncidenceSystem.initConfig_at_origin
#print axioms IncidenceSquare.IncidenceSystem.initConfig_at_helper
#print axioms IncidenceSquare.IncidenceSystem.product_unsolvable_of_pile_lt
#print axioms IncidenceSquare.square48_base_exact_budget_loses
#print axioms IncidenceSquare.square48_base_plus_one_loses
#print axioms IncidenceSquare.square48_compact_plus_one_loses
#print axioms IncidenceSquare.pathPushEnd_eq_div_pow
#print axioms IncidenceSquare.FactorSystem.j_connected
#print axioms IncidenceSquare.FactorSystem.fReachable_path_push
#print axioms IncidenceSquare.FactorSystem.level_project
#print axioms IncidenceSquare.FactorSystem.factor_internal_solvable
#print axioms IncidenceSquare.FactorSystem.pole_concentration_s
#print axioms IncidenceSquare.FactorSystem.pole_concentration_x
#print axioms IncidenceSquare.FactorSystem.delivery_budget_win
#print axioms IncidenceSquare.FactorSystem.factor_target_x_solvable
#print axioms IncidenceSquare.FactorSystem.factor_target_s_solvable
#print axioms IncidenceSquare.FactorSystem.factor_all_targets_solvable
#print axioms IncidenceSquare.FactorSystem.factor_lower_bound_s
#print axioms IncidenceSquare.FactorSystem.general_weighted_incidence_square_disproof
#print axioms IncidenceSquare.graham_disproved_on_J48_square
#print axioms IncidenceSquare.dyadic_gridCount_bound
#print axioms IncidenceSquare.hyperbola_le_gridCells
#print axioms IncidenceSquare.gridCount_gap_all_ge_48
#print axioms IncidenceSquare.gridCount_gap_unbounded
#print axioms IncidenceSquare.uniform_family_disproof_all_ge_48
#print axioms IncidenceSquare.unbounded_additive_gap_square_disproof
#print axioms IncidenceSquare.allMasks48_exact_length
#print axioms IncidenceSquare.graham_disproved_on_J48_compact
