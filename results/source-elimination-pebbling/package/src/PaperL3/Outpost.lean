import PaperL3.Basic

/-!
# Constructive sufficiency for Condition E via single-edge neighbor dispatches

Proves that given a source stock `C z`, helper stock `C` on `N(z)`, and a
winning demand `b` supported on `N(z)` in `G - E(z)` satisfying Condition E,
there is an explicit legal sequence of neighbor-to-`z` donor moves,
`z`-to-neighbor deficit dispatches, and `G - E(z)` moves reaching target `r`.
-/

namespace PaperL3.Outpost

open PaperL3

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Collect `⌊(C_v - b_v)_+ / 2⌋` pebbles at `z` from every neighbor `v ∈ S`,
leaving baseline `min(C_v, b_v)` and any additive reserve `R` untouched. -/
theorem donor_collect_finset (G : SimpleGraph V) (z : V)
    (S : Finset V) (hS : ∀ v ∈ S, G.Adj z v) (C b : Config V) (R : Config V) :
    ∃ D, Steps G (configAdd (fun v => if v ∈ S then C v - b v else 0) R) D ∧
      ConfigLe (configAdd R (purePile z (∑ v ∈ S, (C v - b v) / 2))) D := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    refine ⟨R, ?_, fun v => by simp [configAdd, purePile]⟩
    have h0 : configAdd (fun _ => 0) R = R := by funext v; simp [configAdd]
    simpa [h0] using Steps.refl R
  | @insert x s hxs ih =>
    have hadj : G.Adj x z := (hS x (Finset.mem_insert_self x s)).symm
    have hsAdj : ∀ v ∈ s, G.Adj z v := fun v hv => hS v (Finset.mem_insert_of_mem hv)
    let k := (C x - b x) / 2
    let surpRest : Config V := fun v => if v ∈ s then C v - b v else 0
    let start : Config V := configAdd (fun v => if v ∈ insert x s then C v - b v else 0) R
    have hstock : 2 * k ≤ start x := by
      simp only [start, configAdd_apply, Finset.mem_insert_self, ↓reduceIte, k]; omega
    obtain ⟨D1, h1, hx1, hz1, hoth1⟩ := edge_fire_many G hadj start k hstock
    let R1 : Config V := configAdd R (purePile z k)
    have hle1 : ConfigLe (configAdd surpRest R1) D1 := by
      intro w
      by_cases hwx : w = x
      · subst w
        have hxz : x ≠ z := G.ne_of_adj hadj
        simp [surpRest, R1, hxs, purePile, hxz]
        have hstart_le : R x ≤ start x - 2 * k := by
          simp only [start, configAdd_apply, Finset.mem_insert_self, ↓reduceIte, k]; omega
        rw [hx1]; exact hstart_le
      · by_cases hwz : w = z
        · subst w
          have hzn : z ∉ s := fun h => G.loopless.irrefl z (hsAdj z h)
          rw [hz1]
          simp [surpRest, R1, hzn, purePile, start, hwx, configAdd]
        · rw [hoth1 w hwx hwz]
          simp [surpRest, R1, purePile, hwz, start, hwx, configAdd]
    obtain ⟨D2, h2, hbound2⟩ := ih hsAdj R1
    obtain ⟨D3, h2', hle3⟩ := steps_monotone G h2 hle1
    refine ⟨D3, Steps.trans h1 h2', ?_⟩
    rw [Finset.sum_insert hxs]
    have hEq : configAdd R1 (purePile z (∑ v ∈ s, (C v - b v) / 2)) =
        configAdd R (purePile z (k + ∑ v ∈ s, (C v - b v) / 2)) := by
      funext v
      by_cases hv : v = z <;> simp [R1, configAdd, purePile, hv]; omega
    rw [← hEq]
    exact configLe_trans hbound2 hle3

omit [Fintype V] in
/-- Dispatch `(b_v - C_v)_+` pebbles from `z` to every neighbor `v ∈ S`,
spending `2 * ∑_{v ∈ S} (b_v - C_v)_+` pebbles at `z` and leaving `R` untouched. -/
theorem deficit_dispatch_finset (G : SimpleGraph V) (z : V)
    (S : Finset V) (hS : ∀ v ∈ S, G.Adj z v) (C b : Config V) (R : Config V) :
    ∃ D, Steps G (configAdd (purePile z (2 * ∑ v ∈ S, (b v - C v))) R) D ∧
      ConfigLe (configAdd R (fun v => if v ∈ S then b v - C v else 0)) D := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    refine ⟨R, ?_, fun v => by simp [configAdd]⟩
    have h0 : configAdd (purePile z 0) R = R := by
      funext v; by_cases hv : v = z <;> simp [configAdd, purePile, hv]
    simpa [h0] using Steps.refl R
  | @insert x s hxs ih =>
    have hadj : G.Adj z x := hS x (Finset.mem_insert_self x s)
    have hsAdj : ∀ v ∈ s, G.Adj z v := fun v hv => hS v (Finset.mem_insert_of_mem hv)
    let k := b x - C x
    let restSum := ∑ v ∈ s, (b v - C v)
    let start : Config V := configAdd (purePile z (2 * ∑ v ∈ insert x s, (b v - C v))) R
    have hstock : 2 * k ≤ start z := by
      simp only [start, configAdd_apply, purePile_self, Finset.sum_insert hxs, k]; omega
    obtain ⟨D1, h1, hz1, hx1, hoth1⟩ := edge_fire_many G hadj start k hstock
    let R1 : Config V := configAdd R (purePile x k)
    have hle1 : ConfigLe (configAdd (purePile z (2 * restSum)) R1) D1 := by
      intro w
      by_cases hwz : w = z
      · subst w
        have hzx : z ≠ x := G.ne_of_adj hadj
        rw [hz1]
        simp [R1, purePile, hzx, start, Finset.sum_insert hxs, k, restSum, configAdd]
        omega
      · by_cases hwx : w = x
        · subst w
          rw [hx1]
          simp [R1, purePile, hwz, start, k, configAdd]
        · rw [hoth1 w hwz hwx]
          simp [R1, purePile, hwz, hwx, start, configAdd]
    obtain ⟨D2, h2, hbound2⟩ := ih hsAdj R1
    obtain ⟨D3, h2', hle3⟩ := steps_monotone G h2 hle1
    refine ⟨D3, Steps.trans h1 h2', ?_⟩
    have hEq : configAdd R1 (fun v => if v ∈ s then b v - C v else 0) =
        configAdd R (fun v => if v ∈ insert x s then b v - C v else 0) := by
      funext v
      by_cases hvx : v = x
      · subst v; simp [R1, configAdd, purePile, hxs, k]
      · simp [R1, configAdd, purePile, hvx]
    rw [← hEq]
    exact configLe_trans hbound2 hle3

/-- Sufficiency of Condition E holds unconditionally (without even requiring
`supp(C) ⊆ N[z]` or `b` minimal) by additive reserve monotonicity. -/
theorem conditionE_sufficiency_unrestricted
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r : V) (C b : Config V)
    (hbSupport : ∀ v, G.Adj z v ∨ b v = 0)
    (hbWin : Reachable (sourceDeletedGraph G z) b r)
    (hcond : 2 * ∑ v ∈ G.neighborFinset z, (b v - C v) ≤
      C z + ∑ v ∈ G.neighborFinset z, (C v - b v) / 2) :
    Reachable G C r := by
  let S := G.neighborFinset z
  have hS : ∀ v ∈ S, G.Adj z v := fun v hv => (G.mem_neighborFinset z v).1 hv
  let surp : Config V := fun v => if v ∈ S then C v - b v else 0
  let base : Config V := fun v =>
    if v = z then 0 else if v ∈ S then min (C v) (b v) else C v
  let initR : Config V := configAdd (purePile z (C z)) base
  have hsplit : ConfigLe (configAdd surp initR) C := by
    intro v
    by_cases hvz : v = z
    · subst v
      have hzn : z ∉ S := fun h => G.loopless.irrefl z (hS z h)
      simp [surp, initR, base, hzn]
    · by_cases hvS : v ∈ S
      · simp [surp, initR, base, purePile, hvz, hvS]
      · simp [surp, initR, base, purePile, hvz, hvS]
  obtain ⟨D1, h1, hle1⟩ := donor_collect_finset G z S hS C b initR
  have hdispatch_le :
      ConfigLe (configAdd (purePile z (2 * ∑ v ∈ S, (b v - C v))) base) D1 := by
    intro v
    have hv := hle1 v
    by_cases hvz : v = z
    · subst v
      simp only [configAdd_apply, initR, purePile_self, base, ite_true, Nat.add_zero] at hv ⊢
      dsimp only [S] at hv ⊢
      omega
    · simp only [configAdd_apply, initR, purePile_ne hvz, Nat.zero_add] at hv ⊢
      exact hv
  obtain ⟨D2, h2, hle2⟩ := deficit_dispatch_finset G z S hS C b base
  obtain ⟨D3, h2', hle3⟩ := steps_monotone G h2 hdispatch_le
  have hb_le_D3 : ConfigLe b D3 := by
    intro v
    have h2v := configLe_trans hle2 hle3 v
    by_cases hvS : v ∈ S
    · have hvz : v ≠ z := fun h => G.loopless.irrefl z (h ▸ hS v hvS)
      simp only [configAdd_apply, base, hvz, hvS, ite_false, ite_true] at h2v
      omega
    · have hnotAdj : ¬ G.Adj z v := fun h => hvS ((G.mem_neighborFinset z v).2 h)
      have hb0 : b v = 0 := (hbSupport v).resolve_left hnotAdj
      rw [hb0]; exact Nat.zero_le _
  have hreach_b : Reachable G b r := reachable_of_sourceDeleted G z r hbWin
  have hreach_D3 : Reachable G D3 r := reachable_mono hreach_b hb_le_D3
  have hreach_add : Reachable G (configAdd surp initR) r := by
    obtain ⟨Df, hf, hrf⟩ := hreach_D3
    exact ⟨Df, Steps.trans h1 (Steps.trans h2' hf), hrf⟩
  exact reachable_mono hreach_add hsplit

end PaperL3.Outpost
