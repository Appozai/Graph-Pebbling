import PaperL3.ConditionE

/-!
# Corollaries, adjacent-target analysis, and boundary counterexamples

Covers:
1. Variant dropping minimality of `b`.
2. Surplus-free and odd-surplus parity properties of Condition E.
3. Exact analysis of adjacent targets `r ∈ N(z)`: unit-demand sufficiency,
   exact pendant-neighbor equivalence, and the `K_3` witness showing that
   non-pendant adjacent targets require non-unit minimal demands.
4. Sharpness of `supp(C) ⊆ N[z]`: concrete counterexamples on `P_4` (both
   one-move and synergistic) and `P_3` (with `r ∈ N(z)`).
5. Multi-neighbor separation on `C_4`.
-/

namespace PaperL3.Corollaries

open PaperL3 PaperL3.Outpost PaperL3.ConditionE

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Condition E also holds with minimality of `b` dropped: the existence of
any winning demand supported on `N(z)` in `G - E(z)` satisfying the budget
inequality is equivalent to reachability. -/
theorem ordinary_winner_iff_sourceDeleted_demand_conditionE
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r : V) (hzr : z ≠ r) (C : Config V)
    (hsupport : SupportedOnClosedNbhd G z C) :
    Reachable G C r ↔
      ∃ b : Config V,
        Reachable (sourceDeletedGraph G z) b r ∧
        (∀ v, G.Adj z v ∨ b v = 0) ∧
        2 * ∑ v ∈ G.neighborFinset z, (b v - C v) ≤
          C z + ∑ v ∈ G.neighborFinset z, (C v - b v) / 2 := by
  constructor
  · intro hreach
    obtain ⟨b, hbmin, hbSupp, hcond⟩ :=
      (ordinary_winner_iff_minimal_neighborhood_conditionE G z r hzr C hsupport).1 hreach
    exact ⟨b, hbmin.1, hbSupp, hcond⟩
  · rintro ⟨b, hbWin, hbSupp, hcond⟩
    exact conditionE_sufficiency_unrestricted G z r C b hbSupp hbWin hcond

omit [DecidableEq V] in
/-- Surplus-free specialization: if `C ≤ b` on `N(z)`, Condition E reduces to
`2 * ∑ (b_v - C_v) ≤ C_z`. -/
theorem conditionE_no_surplus_budget
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (C b : Config V)
    (hle : ∀ v ∈ G.neighborFinset z, C v ≤ b v) :
    (2 * ∑ v ∈ G.neighborFinset z, (b v - C v) ≤
        C z + ∑ v ∈ G.neighborFinset z, (C v - b v) / 2) ↔
    2 * ∑ v ∈ G.neighborFinset z, (b v - C v) ≤ C z := by
  have hzero : ∑ v ∈ G.neighborFinset z, (C v - b v) / 2 = 0 :=
    Finset.sum_eq_zero fun v hv => by have := hle v hv; omega
  rw [hzero, Nat.add_zero]

/-- Odd-surplus parity rule: if `a ≥ b` and `a - b` is even, adding one pebble
at that neighbor leaves the local floor credit `⌊(a - b) / 2⌋` unchanged. -/
theorem surplus_credit_even_plus_one (a b : ℕ) (hba : b ≤ a) (heven : (a - b) % 2 = 0) :
    ((a + 1) - b) / 2 = (a - b) / 2 := by
  omega

/-! ### Adjacent targets `r ∈ N(z)` -/

omit [Fintype V] in
/-- When `r` is adjacent to `z`, the unit demand `oneAt r` is a minimal winning
demand at `r` in `G - E(z)` and is supported on `N(z)`. -/
theorem adjacent_target_unitDemand_minimal
    (G : SimpleGraph V) {z r : V} (hadj : G.Adj z r) :
    IsMinimalDemand (sourceDeletedGraph G z) r (oneAt r) ∧
      ∀ v, G.Adj z v ∨ oneAt r v = 0 := by
  refine ⟨unitDemand_is_minimal (sourceDeletedGraph G z) r, fun v => ?_⟩
  by_cases hv : v = r
  · subst v; exact Or.inl hadj
  · exact Or.inr (by simp [oneAt, purePile, hv])

/-- Unit-demand sufficient criterion for any adjacent target `r ∈ N(z)`
(valid for every initial stock `C`, even outside `N[z]`). -/
theorem adjacent_target_unitDemand_sufficient
    (G : SimpleGraph V) [DecidableRel G.Adj] {z r : V} (hadj : G.Adj z r)
    (C : Config V)
    (h : 1 ≤ C r ∨ 2 ≤ C z + ∑ v ∈ (G.neighborFinset z).erase r, C v / 2) :
    Reachable G C r := by
  obtain ⟨hmin, hbSupp⟩ := adjacent_target_unitDemand_minimal G hadj
  have hrMem : r ∈ G.neighborFinset z := (G.mem_neighborFinset z r).2 hadj
  have hdef : ∑ v ∈ G.neighborFinset z, (oneAt r v - C v) = 1 - C r := by
    rw [Finset.sum_eq_single r]
    · simp [oneAt]
    · intro v _ hvr; simp [oneAt, purePile, hvr]
    · intro hn; exact (hn hrMem).elim
  have hres : ∑ v ∈ G.neighborFinset z, (C v - oneAt r v) / 2 =
      (C r - 1) / 2 + ∑ v ∈ (G.neighborFinset z).erase r, C v / 2 := by
    rw [← Finset.add_sum_erase _ _ hrMem]
    congr 1
    · simp [oneAt]
    · exact Finset.sum_congr rfl fun v hv => by
        have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
        simp [oneAt, purePile, hvr]
  apply conditionE_sufficiency_unrestricted G z r C (oneAt r) hbSupp hmin.1
  rw [hdef, hres]
  rcases h with h1 | h2
  · rw [show 1 - C r = 0 by omega]; omega
  · omega

omit [Fintype V] [DecidableEq V] in
private theorem steps_preserve_isolated_vertex
    (H : SimpleGraph V) {r : V} (hiso : ∀ u, ¬ H.Adj u r)
    {C D : Config V} (h : Steps H C D) : D r = C r := by
  induction h with
  | refl _ => rfl
  | step first _ ih =>
    rw [ih]
    cases first with
    | move u v _ _ hadj _ hsrc hdst hoth =>
      have hvr : v ≠ r := fun heq => hiso u (heq ▸ hadj)
      have hur : u ≠ r := fun heq => hiso v (heq ▸ hadj.symm)
      exact hoth r hur.symm hvr.symm

/-- For a pendant neighbor `r ∈ N(z)` (no neighbor in `G` other than `z`),
vertex `r` is isolated in `G - E(z)`, so `oneAt r` is the unique minimal winning
demand at `r` in `G - E(z)` and the unit-demand criterion is exact on `N[z]`. -/
theorem pendant_adjacent_target_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] {z r : V}
    (hadj : G.Adj z r) (hpendant : ∀ u, G.Adj u r → u = z)
    (C : Config V) (hsupport : SupportedOnClosedNbhd G z C) :
    Reachable G C r ↔
      1 ≤ C r ∨ 2 ≤ C z + ∑ v ∈ (G.neighborFinset z).erase r, C v / 2 := by
  constructor
  · intro hreach
    have hzr : z ≠ r := G.ne_of_adj hadj
    obtain ⟨b, hbmin, _, hcond⟩ :=
      (ordinary_winner_iff_minimal_neighborhood_conditionE G z r hzr C hsupport).1 hreach
    have hiso : ∀ u, ¬ (sourceDeletedGraph G z).Adj u r := by
      intro u hu
      exact hu.1 (hpendant u hu.2.2)
    have hbr : 1 ≤ b r := by
      obtain ⟨D, hst, hDr⟩ := hbmin.1
      rw [steps_preserve_isolated_vertex _ hiso hst] at hDr
      exact hDr
    have hrMem : r ∈ G.neighborFinset z := (G.mem_neighborFinset z r).2 hadj
    have hdef : 1 - C r ≤ ∑ v ∈ G.neighborFinset z, (b v - C v) := by
      calc 1 - C r ≤ b r - C r := Nat.sub_le_sub_right hbr (C r)
        _ ≤ ∑ v ∈ G.neighborFinset z, (b v - C v) :=
          Finset.single_le_sum (f := fun v => b v - C v) (fun _ _ => Nat.zero_le _) hrMem
    have hres : ∑ v ∈ G.neighborFinset z, (C v - b v) / 2 ≤
        (C r - 1) / 2 + ∑ v ∈ (G.neighborFinset z).erase r, C v / 2 := by
      rw [← Finset.add_sum_erase _ _ hrMem]
      apply Nat.add_le_add
      · exact Nat.div_le_div_right (Nat.sub_le_sub_left hbr (C r))
      · exact Finset.sum_le_sum fun v _ => Nat.div_le_div_right (Nat.sub_le _ _)
    by_cases hCr : 1 ≤ C r
    · exact Or.inl hCr
    · right
      have hCr0 : C r = 0 := by omega
      rw [hCr0] at hdef hres
      omega
  · exact adjacent_target_unitDemand_sufficient G hadj C

/-! ### Helper potential lemma for exact impossibility proofs -/

private theorem potential_step_le
    (H : SimpleGraph V) (w : V → ℕ) (hstep_le : ∀ u v, H.Adj u v → w v ≤ 2 * w u)
    {C D : Config V} (h : PebblingStep H C D) :
    (∑ v, D v * w v) ≤ ∑ v, C v * w v := by
  cases h with
  | move u v _ _ hadj stock hsrc hdst hoth =>
    have hne : u ≠ v := H.ne_of_adj hadj
    have hsplit : ∀ f : Config V,
        (∑ x, f x * w x) = f u * w u + f v * w v +
          ∑ x ∈ (Finset.univ.erase u).erase v, f x * w x := by
      intro f
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
      omega
    rw [hsplit D, hsplit C]
    have hrest :
        (∑ x ∈ (Finset.univ.erase u).erase v, D x * w x) =
          ∑ x ∈ (Finset.univ.erase u).erase v, C x * w x :=
      Finset.sum_congr rfl fun x hx => by
        rw [hoth x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1]
    rw [hrest, hsrc, hdst]
    have hw := hstep_le u v hadj
    have hsub : (C u - 2) * w u + 2 * w u = C u * w u := by
      rw [← Nat.add_mul, Nat.sub_add_cancel stock]
    apply Nat.add_le_add_right
    calc (C u - 2) * w u + (C v + 1) * w v
        = (C u - 2) * w u + C v * w v + w v := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ (C u - 2) * w u + C v * w v + 2 * w u := by omega
      _ = C u * w u + C v * w v := by omega

private theorem potential_steps_le
    (H : SimpleGraph V) (w : V → ℕ) (hstep_le : ∀ u v, H.Adj u v → w v ≤ 2 * w u)
    {C D : Config V} (h : Steps H C D) :
    (∑ v, D v * w v) ≤ ∑ v, C v * w v := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step first _ ih => exact ih.trans (potential_step_le H w hstep_le first)

theorem reachable_potential_lower
    (H : SimpleGraph V) (w : V → ℕ) (hstep_le : ∀ u v, H.Adj u v → w v ≤ 2 * w u)
    {C : Config V} {r : V} (hreach : Reachable H C r) :
    w r ≤ ∑ v, C v * w v := by
  obtain ⟨D, hst, hDr⟩ := hreach
  have hmono := potential_steps_le H w hstep_le hst
  have hterm : w r ≤ D r * w r := Nat.le_mul_of_pos_left _ (by omega)
  have hsum : D r * w r ≤ ∑ v, D v * w v :=
    Finset.single_le_sum (f := fun v => D v * w v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  exact hterm.trans (hsum.trans hmono)

private theorem sum_fin3 (g : Fin 3 → ℕ) : (∑ v : Fin 3, g v) = g 0 + g 1 + g 2 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hu]; simp [Nat.add_assoc]

private theorem sum_fin4 (g : Fin 4 → ℕ) : (∑ v : Fin 4, g v) = g 0 + g 1 + g 2 + g 3 := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu]; simp [Nat.add_assoc]

instance instDecidableSourceDeleted (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    DecidableRel (sourceDeletedGraph G z).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ z ∧ v ≠ z ∧ G.Adj u v))

/-! ### Concrete graphs: `K_3`, `P_3`, `P_4`, `C_4` -/

/-- Complete graph `K_3` on `Fin 3`. -/
def K3 : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel K3.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- On `K_3` with `z = 0` and adjacent target `r = 1`, `C = (0, 0, 2)` is
supported on `N[0]` and reaches `1`, even though the unit-demand criterion
(`b = oneAt 1`) fails. The non-unit minimal demand `b = purePile 2 2` succeeds. -/
theorem triangle_adjacent_other_minimal_demand :
    let C : Config (Fin 3) := fun v => if v = 2 then 2 else 0
    SupportedOnClosedNbhd K3 0 C ∧
    Reachable K3 C 1 ∧
    ¬ (1 ≤ C 1 ∨ 2 ≤ C 0 + ∑ v ∈ (K3.neighborFinset 0).erase 1, C v / 2) ∧
    (IsMinimalDemand (sourceDeletedGraph K3 0) 1 (purePile 2 2) ∧
      ∀ v, K3.Adj 0 v ∨ purePile 2 2 v = 0) := by
  intro C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; by_cases h : v = 0
    · exact (hv h).elim
    · exact Or.inl (Ne.symm h)
  · have hmove : PebblingStep K3 C (stepUpdate C 2 1) :=
      stepUpdate_legal K3 C (by decide : K3.Adj 2 1) (by decide)
    exact ⟨stepUpdate C 2 1, Steps.single hmove, by decide⟩
  · have hsum : ∑ v ∈ (K3.neighborFinset 0).erase 1, C v / 2 = 1 := by decide
    rw [hsum]; decide
  · refine ⟨?_, ?_⟩
    · have hmove : PebblingStep (sourceDeletedGraph K3 0) (purePile 2 2)
          (stepUpdate (purePile 2 2) 2 1) :=
        stepUpdate_legal _ _ ⟨by decide, by decide, by decide⟩ (by decide)
      exact ⟨stepUpdate (purePile 2 2) 2 1, Steps.single hmove, by decide⟩
    · intro u hu hle
      have hpot := reachable_potential_lower (sourceDeletedGraph K3 0)
        (fun v => if v = 1 then 2 else if v = 2 then 1 else 0)
        (by decide) hu
      have h0 : u 0 = 0 := by have := hle 0; simp [purePile] at this; exact this
      have h1 : u 1 = 0 := by have := hle 1; simp [purePile] at this; exact this
      rw [sum_fin3] at hpot
      simp [h0, h1] at hpot
      intro v
      match v with
      | 0 => simp [purePile]
      | 1 => simp [purePile]
      | 2 => simp [purePile]; omega
  · intro v
    match v with
    | 0 => right; simp [purePile]
    | 1 => left; decide
    | 2 => left; decide

/-- Path graph `P_3` (`0 - 1 - 2`) on `Fin 3`. -/
def P3 : SimpleGraph (Fin 3) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel P3.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)))

/-- Counterexample with adjacent target `r = 1 ∈ N(0)` and initial stock
outside `N[0]`: `C = (0, 0, 2)` on `P_3` reaches `1`, yet Condition E fails. -/
theorem p3_adjacent_counterexample_outside_closed_nbhd :
    let C : Config (Fin 3) := purePile 2 2
    ¬ SupportedOnClosedNbhd P3 0 C ∧
    Reachable P3 C 1 ∧
    ¬ ∃ b : Config (Fin 3),
        IsMinimalDemand (sourceDeletedGraph P3 0) 1 b ∧
        (∀ v, P3.Adj 0 v ∨ b v = 0) ∧
        2 * ∑ v ∈ P3.neighborFinset 0, (b v - C v) ≤
          C 0 + ∑ v ∈ P3.neighborFinset 0, (C v - b v) / 2 := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h 2 (by decide) with hadj | h0
    · exact absurd hadj (by decide)
    · simp [C] at h0
  · exact ⟨stepUpdate C 2 1,
      Steps.single (stepUpdate_legal P3 C (by decide : P3.Adj 2 1) (by decide)),
      by decide⟩
  · rintro ⟨b, hbmin, hbSupp, hcond⟩
    have hb0 : b 0 = 0 := (hbSupp 0).resolve_left (by decide)
    have hb2 : b 2 = 0 := (hbSupp 2).resolve_left (by decide)
    have hpot := reachable_potential_lower (sourceDeletedGraph P3 0)
      (fun v => if v = 1 then 2 else if v = 2 then 1 else 0)
      (by decide) hbmin.1
    rw [sum_fin3] at hpot
    simp [hb0, hb2] at hpot
    have hnb : P3.neighborFinset 0 = {1} := by decide
    rw [hnb] at hcond
    simp [C, purePile] at hcond
    omega

/-- Path graph `P_4` (`0 - 1 - 2 - 3`) on `Fin 4`. -/
def P4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel P4.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)))

private theorem p4_nbhd_zero : P4.neighborFinset 0 = {1} := by decide

private theorem p4_nbhd_demand_ge_four (b : Config (Fin 4))
    (hbSupp : ∀ v, P4.Adj 0 v ∨ b v = 0)
    (hbWin : Reachable (sourceDeletedGraph P4 0) b 3) : 4 ≤ b 1 := by
  have hb0 : b 0 = 0 := (hbSupp 0).resolve_left (by decide)
  have hb2 : b 2 = 0 := (hbSupp 2).resolve_left (by decide)
  have hb3 : b 3 = 0 := (hbSupp 3).resolve_left (by decide)
  have hpot := reachable_potential_lower (sourceDeletedGraph P4 0)
    (fun v => 2 ^ v.val)
    (by decide) hbWin
  rw [sum_fin4] at hpot
  simp [hb0, hb2, hb3] at hpot
  omega

/-- Minimal counterexample to necessity of Condition E outside `N[z]`:
on `P_4` (`0-1-2-3`) with `z = 0`, `r = 3`, `C = (0, 0, 2, 0)` reaches `3`,
yet every winning demand supported on `N(0) = {1}` violates Condition E. -/
theorem p4_counterexample_outside_closed_nbhd :
    let C : Config (Fin 4) := purePile 2 2
    ¬ SupportedOnClosedNbhd P4 0 C ∧
    Reachable P4 C 3 ∧
    ¬ ∃ b : Config (Fin 4),
        IsMinimalDemand (sourceDeletedGraph P4 0) 3 b ∧
        (∀ v, P4.Adj 0 v ∨ b v = 0) ∧
        2 * ∑ v ∈ P4.neighborFinset 0, (b v - C v) ≤
          C 0 + ∑ v ∈ P4.neighborFinset 0, (C v - b v) / 2 := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h 2 (by decide) with hadj | h0
    · exact absurd hadj (by decide)
    · simp [C] at h0
  · exact ⟨stepUpdate C 2 3,
      Steps.single (stepUpdate_legal P4 C (by decide : P4.Adj 2 3) (by decide)),
      by decide⟩
  · rintro ⟨b, hbmin, hbSupp, hcond⟩
    have hb1 : 4 ≤ b 1 := p4_nbhd_demand_ge_four b hbSupp hbmin.1
    rw [p4_nbhd_zero] at hcond
    simp [C, purePile] at hcond
    omega

/-- Synergistic counterexample outside `N[z]`: on `P_4` with `z = 0`, `r = 3`,
`C = (2, 1, 1, 0)` has neither `C|_{N[0]}` nor `C|_{V \ N[0]}` solving `3`,
yet `C` reaches `3` via `0→1, 1→2, 2→3`, while Condition E fails. -/
theorem p4_synergistic_counterexample :
    let C : Config (Fin 4) := fun v => if v = 0 then 2 else if v = 1 then 1 else if v = 2 then 1 else 0
    let C_in : Config (Fin 4) := fun v => if v = 0 then 2 else if v = 1 then 1 else 0
    let C_out : Config (Fin 4) := fun v => if v = 2 then 1 else 0
    ¬ SupportedOnClosedNbhd P4 0 C ∧
    ¬ Reachable P4 C_in 3 ∧
    ¬ Reachable P4 C_out 3 ∧
    Reachable P4 C 3 ∧
    ¬ ∃ b : Config (Fin 4),
        IsMinimalDemand (sourceDeletedGraph P4 0) 3 b ∧
        (∀ v, P4.Adj 0 v ∨ b v = 0) ∧
        2 * ∑ v ∈ P4.neighborFinset 0, (b v - C v) ≤
          C 0 + ∑ v ∈ P4.neighborFinset 0, (C v - b v) / 2 := by
  intro C C_in C_out
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases h 2 (by decide) with hadj | h0
    · exact absurd hadj (by decide)
    · simp [C] at h0
  · intro h
    have hpot := reachable_potential_lower P4 (fun v => 2 ^ v.val) (by decide) h
    have hval : ∑ v : Fin 4, C_in v * 2 ^ v.val = 4 := by decide
    rw [hval] at hpot
    change 8 ≤ 4 at hpot; omega
  · intro h
    have hpot := reachable_potential_lower P4 (fun v => 2 ^ v.val) (by decide) h
    have hval : ∑ v : Fin 4, C_out v * 2 ^ v.val = 4 := by decide
    rw [hval] at hpot
    change 8 ≤ 4 at hpot; omega
  · let C1 := stepUpdate C 0 1
    let C2 := stepUpdate C1 1 2
    let C3 := stepUpdate C2 2 3
    have s1 := stepUpdate_legal P4 C (by decide : P4.Adj 0 1) (by decide)
    have s2 := stepUpdate_legal P4 C1 (by decide : P4.Adj 1 2) (by decide)
    have s3 := stepUpdate_legal P4 C2 (by decide : P4.Adj 2 3) (by decide)
    exact ⟨C3, Steps.step s1 (Steps.step s2 (Steps.single s3)), by decide⟩
  · rintro ⟨b, hbmin, hbSupp, hcond⟩
    have hb1 : 4 ≤ b 1 := p4_nbhd_demand_ge_four b hbSupp hbmin.1
    rw [p4_nbhd_zero] at hcond
    simp [C] at hcond
    omega

/-- Cycle graph `C_4` (`0 - 1 - 2 - 3 - 0`) on `Fin 4`. -/
def C4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    match u with
    | 0 | 1 | 2 | 3 => simp at h⟩

instance : DecidableRel C4.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

/-- Multi-neighbor exact separation on `C_4` (`z = 0`, `r = 2`, `N(0) = {1, 3}`):
`C_win = (2, 1, 0, 1)` reaches `2`, while `C_lose = (1, 1, 0, 1)` does not. -/
theorem c4_multi_neighbor_example :
    let C_win : Config (Fin 4) := fun v => if v = 0 then 2 else if v = 2 then 0 else 1
    let C_lose : Config (Fin 4) := fun v => if v = 2 then 0 else 1
    Reachable C4 C_win 2 ∧ ¬ Reachable C4 C_lose 2 := by
  intro C_win C_lose
  constructor
  · let b : Config (Fin 4) := purePile 1 2
    have hbSupp : ∀ v, C4.Adj 0 v ∨ b v = 0 := by
      intro v
      match v with
      | 0 => right; simp [b, purePile]
      | 1 => left; decide
      | 2 => right; simp [b, purePile]
      | 3 => left; decide
    have hbWin : Reachable (sourceDeletedGraph C4 0) b 2 :=
      ⟨stepUpdate b 1 2,
        Steps.single (stepUpdate_legal _ b ⟨by decide, by decide, by decide⟩ (by decide)),
        by decide⟩
    exact conditionE_sufficiency_unrestricted C4 0 2 C_win b hbSupp hbWin (by decide)
  · intro h
    have hsupp : SupportedOnClosedNbhd C4 0 C_lose := by
      intro v hv
      match v with
      | 0 => exact (hv rfl).elim
      | 1 => left; decide
      | 2 => right; simp [C_lose]
      | 3 => left; decide
    obtain ⟨b, hbmin, hbSupp, hcond⟩ :=
      (ordinary_winner_iff_minimal_neighborhood_conditionE C4 0 2 (by decide) C_lose hsupp).1 h
    have hb0 : b 0 = 0 := (hbSupp 0).resolve_left (by decide)
    have hb2 : b 2 = 0 := (hbSupp 2).resolve_left (by decide)
    have hpot := reachable_potential_lower (sourceDeletedGraph C4 0)
      (fun v => if v = 2 then 2 else if v = 1 ∨ v = 3 then 1 else 0)
      (by decide) hbmin.1
    rw [sum_fin4] at hpot
    simp [hb0, hb2] at hpot
    have hnb : C4.neighborFinset 0 = {1, 3} := by decide
    rw [hnb] at hcond
    have hcond' : 2 * ((b 1 - 1) + (b 3 - 1)) ≤ 1 + ((1 - b 1) / 2 + (1 - b 3) / 2) := by
      simpa [C_lose] using hcond
    have hnot11 : ¬ (b 1 = 1 ∧ b 3 = 1) := by
      rintro ⟨h1, h3⟩
      obtain ⟨D, hst, hD2⟩ := hbmin.1
      have hstays : ∀ {X Y : Config (Fin 4)}, Steps (sourceDeletedGraph C4 0) X Y →
          (∀ v, X v ≤ 1) → Y = X := by
        intro X Y hX hle
        cases hX with
        | refl _ => rfl
        | step first _ =>
          cases first with
          | move u _ _ _ _ stock _ _ _ =>
            have := hle u; omega
      have hb_le1 : ∀ v, b v ≤ 1 := by
        intro v
        match v with
        | 0 | 1 | 2 | 3 => omega
      rw [hstays hst hb_le1, hb2] at hD2
      omega
    omega

end PaperL3.Corollaries
