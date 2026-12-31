import Core
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
Rooted dyadic metric weights and geodesic single-pile delivery on Mathlib `SimpleGraph`s.
-/
namespace PaperR4.Metric

noncomputable section

universe u
variable {V : Type u}

/-- Scaled dyadic metric weight `2^(D - dist(x, r))` when all root distances are at most `D`. -/
def metricWeight (G : SimpleGraph V) (r : V) (D : ℕ) : V → ℕ :=
  fun x => 2 ^ (D - G.dist x r)

/-- Total rooted dyadic metric potential of a configuration. -/
def metricPotential [Fintype V] (G : SimpleGraph V) (r : V) (D : ℕ) (C : Config V) : ℕ :=
  weightedPotential (metricWeight G r D) C

theorem metricWeight_root (G : SimpleGraph V) (r : V) (D : ℕ) :
    metricWeight G r D r = 2 ^ D := by
  simp [metricWeight]

theorem metricWeight_adj_le (G : SimpleGraph V) (r : V) (D : ℕ)
    (hD : ∀ x, G.dist x r ≤ D) {u v : V} (hadj : G.Adj u v) :
    metricWeight G r D v ≤ 2 * metricWeight G r D u := by
  have hcases := hadj.diff_dist_adj (u := r)
  have hu : G.dist r u ≤ D := by simpa only [SimpleGraph.dist_comm] using hD u
  have hv : G.dist r v ≤ D := by simpa only [SimpleGraph.dist_comm] using hD v
  have hcases' : G.dist v r = G.dist u r ∨
      G.dist v r = G.dist u r + 1 ∨ G.dist v r = G.dist u r - 1 := by
    simpa only [SimpleGraph.dist_comm] using hcases
  rcases hcases' with heq | hplus | hminus
  · have he : metricWeight G r D v = metricWeight G r D u := by simp [metricWeight, heq]
    rw [he]; omega
  · have hexp : D - G.dist v r ≤ D - G.dist u r := by omega
    have hp : metricWeight G r D v ≤ metricWeight G r D u :=
      Nat.pow_le_pow_right (by decide) hexp
    omega
  · by_cases hzero : G.dist r u = 0
    · have hzu : G.dist u r = 0 := by simpa only [SimpleGraph.dist_comm] using hzero
      have hvz : G.dist v r = 0 := by simpa [hzu] using hminus
      have hzv : G.dist r v = 0 := by simpa only [SimpleGraph.dist_comm] using hvz
      have he : metricWeight G r D v = metricWeight G r D u := by
        simp [metricWeight, SimpleGraph.dist_comm, hzero, hzv]
      rw [he]; omega
    · have hzu : G.dist u r ≠ 0 := by
        intro hz; apply hzero; simpa only [SimpleGraph.dist_comm] using hz
      have hdu : G.dist u r ≤ D := hD u
      have hdv : G.dist v r ≤ D := hD v
      have hexp : D - G.dist v r = (D - G.dist u r) + 1 := by omega
      simp only [metricWeight]
      rw [hexp, pow_succ, Nat.mul_comm]

theorem metricPotential_canReachK [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (D k : ℕ) (hD : ∀ x, G.dist x r ≤ D)
    (C : Config V) (hreach : CanReachK G C r k) :
    k * 2 ^ D ≤ metricPotential G r D C := by
  have hbase := weightedPotential_canReachK G (metricWeight G r D) C r k
    (fun _ _ hadj => metricWeight_adj_le G r D hD hadj) hreach
  simpa [metricPotential, metricWeight_root] using hbase

/-- A single-vertex pile must hold at least `2^dist(z, x)` pebbles to deliver one pebble to `x`. -/
theorem purePile_reach_lower_bound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {z x : V} (n : ℕ)
    (hreach : CanReachK G (purePile z n) x 1) :
    2 ^ G.dist z x ≤ n := by
  let N : ℕ := Finset.univ.sup (fun y : V => G.dist y x)
  have hN : ∀ y : V, G.dist y x ≤ N := fun y =>
    Finset.le_sup (f := fun y : V => G.dist y x) (Finset.mem_univ y)
  have hx : G.dist z x ≤ N := hN z
  have hpotential := metricPotential_canReachK G x N 1 hN (purePile z n) hreach
  have hpotential' : 2 ^ N ≤ weightedPotential (metricWeight G x N) (purePile z n) := by
    simpa [metricPotential] using hpotential
  have hsource : weightedPotential (metricWeight G x N) (purePile z n) =
      n * 2 ^ (N - G.dist z x) := by
    rw [purePile_potential]
    simp [metricWeight]
  rw [hsource] at hpotential'
  have hexp : G.dist z x + (N - G.dist z x) = N := Nat.add_sub_of_le hx
  have hpow : 2 ^ N = 2 ^ G.dist z x * 2 ^ (N - G.dist z x) := by
    rw [← pow_add, hexp]
  rw [hpow] at hpotential'
  exact le_of_mul_le_mul_right hpotential' (Nat.pow_pos (by decide))

end

/-- Fire an oriented edge `k` times, adding `k` pebbles at `v`. -/
theorem edge_fire_many [DecidableEq V] (G : SimpleGraph V) {u v : V}
    (adj : G.Adj u v) (C : Config V) (k : ℕ) (stock : 2 * k ≤ C u) :
    ∃ D, Steps G C D ∧ D v = C v + k := by
  induction k generalizing C with
  | zero => exact ⟨C, Steps.refl C, by simp⟩
  | succ k ih =>
    let C' := stepUpdate C u v
    have firstStock : 2 ≤ C u := by omega
    have nextStock : 2 * k ≤ C' u := by
      simp only [C', stepUpdate_source]
      omega
    obtain ⟨D, rest, target⟩ := ih C' nextStock
    refine ⟨D, Steps.step (stepUpdate_legal G C adj firstStock) rest, ?_⟩
    rw [target, show C' v = C v + 1 from stepUpdate_target C (adj_ne G adj)]
    omega

/-- Deliver `k` pebbles along a finite walk of length `p.length` at cost `k * 2^p.length`. -/
theorem walk_delivery [DecidableEq V] (G : SimpleGraph V) {u r : V}
    (p : G.Walk u r) (C : Config V) (k : ℕ)
    (stock : k * 2 ^ p.length ≤ C u) : CanReachK G C r k := by
  induction p generalizing C with
  | nil =>
    exact canReachK_of_stock G C _ k (by simpa using stock)
  | @cons u v r adj tail ih =>
    have edgeStock : 2 * (k * 2 ^ tail.length) ≤ C u := by
      simpa [SimpleGraph.Walk.length_cons, pow_succ, mul_assoc, mul_comm,
        mul_left_comm] using stock
    obtain ⟨D, first, delivered⟩ := edge_fire_many G adj C (k * 2 ^ tail.length) edgeStock
    have tailStock : k * 2 ^ tail.length ≤ D v := by omega
    obtain ⟨E, rest, final⟩ := ih D tailStock
    exact ⟨E, Steps.trans first rest, final⟩

/-- Geodesic single-pile delivery for any reachable pair `(u, r)`. -/
theorem geodesic_delivery [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    (u r : V) (connected : G.Reachable u r) (k : ℕ)
    (stock : k * 2 ^ G.dist u r ≤ C u) : CanReachK G C r k := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist
  apply walk_delivery G p C k
  simpa [hp] using stock

end PaperR4.Metric
