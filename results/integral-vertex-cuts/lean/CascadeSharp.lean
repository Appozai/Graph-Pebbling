import ZeroCascade
import PaperE_PositiveProducts_Part1
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE
namespace Prepub.Returned

/-- The stronger `κ + 2 ≤ 2 * pairSum G C` bound fails already at `κ = 1` (on `P₃` with `C = 3e₂`),
    showing that the `κ + 1` bound proved in `ZeroCascade.k_connected_order_pair_lower` is sharp. -/
theorem path_three :
    let G := PathGraph 3
    let C := single (2 : Fin 3) 3
    IsKConnected G 1 ∧ mass G C = G.order ∧ ¬ Solves G C 0 ∧
      2 * pairSum G C = 2 ∧ ¬ (1 + 2 ≤ 2 * pairSum G C) := by
  dsimp only
  refine ⟨?_,rfl,?_,rfl,by decide⟩
  · refine ⟨by decide,?_⟩
    intro S len u v _ _
    have eq : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst S
    have to_mid (x : Fin 3) : WalkAvoid (PathGraph 3) [] x 1 := by
      by_cases h : x = 1
      · subst x; exact .refl (by simp)
      · have a : (PathGraph 3).adj x 1 := by
          change x.val + 1 = 1 ∨ 1 + 1 = x.val
          omega
        exact .step (by simp) a (.refl (by simp))
    exact walkAvoid_trans (to_mid u) (walkAvoid_symm (to_mid v))
  · rintro ⟨E,p,got⟩
    let w := fun i : Fin 3 => [4,2,1].getD i.val 0
    have e : ∀ u v, (PathGraph 3).adj u v → w v ≤ 2*w u := by
      change ∀ u v : Fin 3, (u.val+1 = v.val ∨ v.val+1 = u.val) → w v ≤ 2*w u
      unfold w; decide
    have q := tariff (PathGraph 3) (fun i j => j*w i) (fun i => 2*w i)
      (by intro u v a j; rw [Nat.succ_mul]; exact Nat.add_le_add_left (e _ _ a) _)
      (by intro u j; rw [Nat.add_mul]; exact Nat.le_refl _) p
    have b := Nat.le_trans (le_total_of_mem (f:=fun i => E i*w i) ((PathGraph 3).complete 0)) q
    change E 0 * 4 ≤ 3 at b
    omega
end Prepub.Returned
