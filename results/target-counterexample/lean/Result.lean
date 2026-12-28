import Loss
import Upper
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 1300000
theorem demand_mass : mass G demand = 2 := by
  simp [demand,mass_add,mass_single]
theorem demand_support : supportSize G demand = 2 := by
  have p : (support G demand).Perm [dest false,dest true] := by
    apply (List.perm_ext_iff_of_nodup (G.nodup.filter _) (by decide)).mpr
    intro v
    by_cases a : v = dest false
    · subst v; simp [G.complete,demand,addBoard,single]
    by_cases b : v = dest true
    · subst v; simp [G.complete,demand,addBoard,single]
    simp [G.complete,demand,addBoard,single,a,b]
  exact p.length_eq

theorem prices : piK G conn 2 ≤ 388 * 2^55 ∧ 391 * 2^55 < piDist G conn demand :=
  ⟨price_bound,strict_lower⟩

theorem separation : piK G conn (mass G demand) + 3 * 2^55 + 1 ≤ piDist G conn demand := by
  rw [demand_mass]
  have h := prices; omega

theorem exact_budget_failure :
    ∃ C : Board V, mass G C = piK G conn (mass G demand) ∧ ¬ CoversDist G C demand := by
  rw [demand_mass]
  have h : piK G conn 2 ≤ mass G stock := by
    rw [stock_mass]; exact Nat.le_trans price_bound (by decide)
  obtain ⟨C,t,s⟩ := trim_board G stock _ h
  exact ⟨C,s,fun p => loss (coversDist_mono G t p)⟩

theorem counterexample :
    mass G demand = 2 ∧ supportSize G demand = 2 ∧
    piK G conn (mass G demand) < piDist G conn demand ∧
    piK G conn (mass G demand) + 1 < piDist G conn demand + supportSize G demand := by
  have h := separation; have e := demand_support
  exact ⟨demand_mass,e,by omega,by omega⟩

theorem refute_target :
    ¬ (∀ (X : Type) [DecidableEq X] (H : Graph X) (h : Connected H) (D : Board X),
       0 < mass H D → piDist H h D ≤ piK H h (mass H D)) := by
  intro p
  exact Nat.not_le_of_lt counterexample.2.2.1
    (p V G conn demand (by rw [demand_mass]; decide))

theorem refute_strong_target :
    ¬ (∀ (X : Type) [DecidableEq X] (H : Graph X) (h : Connected H) (D : Board X),
       0 < mass H D → piDist H h D + supportSize H D ≤ piK H h (mass H D) + 1) := by
  intro p
  exact Nat.not_le_of_lt counterexample.2.2.2
    (p V G conn demand (by rw [demand_mass]; decide))
end Five
