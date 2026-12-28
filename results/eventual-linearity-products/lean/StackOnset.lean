import SparseRemoval
open GraphPebbling.Core
namespace Prepub.Table
open Prepub.Demand
variable {V : Type} {G : Graph V} {C : Board V} {x y : V} {m t : Nat} [DecidableEq V]

def onset (n : Nat) := n * (3*n)

omit [DecidableEq V] in
theorem many (G : Graph V) (y : V) (large : onset G.order ≤ t) : 2*G.order ≤ t := by
  have a : 0 < G.order := List.length_pos_of_mem (G.complete y)
  have b := Nat.le_mul_of_pos_left (3*G.order) a
  unfold onset at large; omega

theorem cap_stack (h : Connected G) (cap : ∀ x, d h x y ≤ m) (t : Nat) :
    HasRootedUpper G y t (t*2^m + G.order*(2^m-1)) := by
  have a : ∀ x, bill G (cost h) (single y t) x ≤ t*2^m := by
    intro x; rw [single_bill]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (cap x))
  have b := budget_upper (cost_pos h) (path_cost h) (fun _ => 2^m-1) (single y t)
    (fun x z hz => by
      have e : z=y := by
        apply Classical.byContradiction; intro k; simp [single,k] at hz
      subst z
      exact Nat.le_trans (Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (cap x)) (by omega)) a
  unfold mass at b
  rw [total_const] at b
  intro B g
  exact delivers_iff_coversDist_single.mpr (b B g)

/-- More than enough near stock pays for 2n deliveries at half price.
    The rest can then afford all per-site rounding losses. -/
theorem near_hit (h : Connected G) (cap : ∀ x, d h x y ≤ m)
    (near : d h x y < m) (pile : G.order*2^m ≤ C x)
    (massive : t*2^m ≤ mass G C+1) (enough : 2*G.order ≤ t) :
    Delivers G C y t := by
  have n : 0 < G.order := List.length_pos_of_mem (G.complete y)
  have a : 2*cost h x y ≤ 2^m := by
    have := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide)
      (show d h x y + 1 ≤ m from near)
    rw [Nat.pow_succ,Nat.mul_comm] at this; exact this
  have b : 2*G.order*cost h x y ≤ G.order*2^m := by
    rw [Nat.mul_comm 2 G.order,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ a
  obtain ⟨B,e,_,s⟩ := take_pile G pile
  have p : Delivers G (single x (G.order*2^m)) y (2*G.order) := by
    apply delivers_iff_coversDist_single.mpr
    exact from_pile h _ x _ (by rw [single_bill]; simpa [single] using b)
  have l : Delivers G B y (t-2*G.order) := by
    apply cap_stack h cap
    have u := Nat.mul_le_mul_right (2^m) enough
    rw [Nat.sub_mul,Nat.mul_assoc 2,Nat.mul_sub,Nat.mul_one]
    rw [Nat.mul_assoc 2] at u
    have := Nat.le_mul_of_pos_right G.order (show 0 < 2^m from Nat.one_le_two_pow)
    omega
  have d := (delivers_split G C y (t-2*G.order) (2*G.order)).mpr
    ⟨B,_,by rw [← e]; exact leBoard_refl _,l,p⟩
  rwa [Nat.sub_add_cancel enough] at d

omit [DecidableEq V] in
theorem large_pile (G : Graph V) (y : V)
    (large : onset G.order ≤ t) (massive : t*2^m ≤ mass G C+1) :
    ∃ x, 3*G.order*2^m ≤ C x + 1 := by
  have n : 0 < G.order := List.length_pos_of_mem (G.complete y)
  have p : 0 < 2^m := Nat.one_le_two_pow
  have k : 0 < 3*G.order*2^m := Nat.mul_pos (by omega) p
  have a := Nat.mul_le_mul_right (2^m) large
  unfold onset at a
  rw [Nat.mul_assoc] at a
  have l : G.order*(3*G.order*2^m-2) < mass G C := by
    rw [Nat.mul_sub]
    have l := Nat.le_mul_of_pos_right G.order k
    have r : 3 ≤ 3*G.order*2^m := by have := Nat.le_mul_of_pos_right (3*G.order) p; omega
    have := Nat.mul_le_mul_left G.order r
    omega
  obtain ⟨u,_,b⟩ := exists_ge_of_total_gt G.verts C _ l
  exact ⟨u,by omega⟩
end Prepub.Table
