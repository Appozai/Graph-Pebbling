import PairSelect
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} {G : Graph V} [DecidableEq V] {C D : Board V}
    {r a : Nat}

/-- Preserve the full coefficient on routed units in the cut estimate.
    The marked sites and the relay capacities are counted jointly. -/
theorem cut_credit (h : Connected G) (p : 0 < mass G D)
    (empty : ∀ x, 0 < D x → C x = 0)
    (dt : r ≤ mass G D) (pp : r ≤ mass G (pairs C))
    (cost : r + piK G h (mass G D) + 2 + 2*mass G (pairs C) ≤
      4*mass G D + mass G C + supportSize G D)
    : Valid G (pairs C) (spare C) D r := by
  intro c
  by_cases x : ∃ v, c.a v = true
  · obtain ⟨v,hv⟩ := x
    by_cases y : ∃ u, c.b u = false
    · obtain ⟨u,hu⟩ := y
      have b := sep_lower h c hv hu p
      have w := count_out c C D empty
      have m := decomp G C
      unfold cap; omega
    have eq : part G c.b D = mass G D := by
      apply total_congr; intro z _
      have zz : c.b z = true := by cases g : c.b z <;> first | rfl | exact False.elim (y ⟨z,g⟩)
      simp [zz]
    unfold cap; omega
  have eq : part G (outside G c) (pairs C) = mass G (pairs C) := by
    apply total_congr; intro z _
    have zz : c.a z = false := by cases g : c.a z <;> first | rfl | exact False.elim (x ⟨z,g⟩)
    simp [outside,zz]
  unfold cap; omega

theorem routing_bound (h : Connected G) (p : 0 < mass G D)
    (empty : ∀ x, 0 < D x → C x = 0)
    (sel : SelectsFor G D a)
    (room : mass G (pairs C) + a + piK G h (mass G D) + 2 ≤
      mass G C + supportSize G D + 2*mass G D)
    (enough : mass G D ≤ mass G (pairs C)) :
    CoversDist G C D := by
  let r := min (mass G D) (2 * mass G D + a - mass G (pairs C))
  have dt : r ≤ mass G D := Nat.min_le_left .. 
  have val : Valid G (pairs C) (spare C) D r := by
    by_cases z : r = 0
    · rw [z]; exact fun _ => Nat.zero_le _
    exact cut_credit h p empty dt (Nat.le_trans dt enough)
      (by unfold r at *; omega)
  have e : pile (pairs C) (spare C) (fun _ => 0) = C := by
    funext i; simp only [pile,pairs,spare]; omega
  rw [←e]
  apply with_reserve _ val
  intro A E s m n
  have z : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
  by_cases g : r = mass G D
  · exact noDemand G _ (by omega)
  exact select_play (restricted sel s) (by unfold r at *; omega)

theorem enough_pairs (h : Connected G) (ord : 2 ≤ G.order) (p : 0 < mass G D)
    (empty : ∀ x, 0 < D x → C x = 0)
    (cash : piK G h (mass G D)+1 ≤ mass G C + supportSize G D) :
    mass G D ≤ mass G (pairs C) := by
  have m := decomp G C
  have low := piK_ge_n_add_2t_sub_2 G h ord _ p
  have bound : mass G (spare C) + supportSize G D ≤ G.order := by
    rw [support_count]
    unfold Graph.order mass
    rw [← total_add]
    have z := total_const G.verts 1
    rw [Nat.mul_one] at z
    rw [← z]
    apply total_le_total
    intro v _
    by_cases e : 0 < D v
    · have := empty v e
      simp [spare,e,this]
    simp [spare,e]; omega
  omega

end Prepub.Payment
