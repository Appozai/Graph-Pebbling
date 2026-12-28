import GateEstimate
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.GateRow
open Diagonal Charge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x z : V} {s i j : W}
  {C D : Board (V × W)} {U Y : Board W} {F : V → Bool}

def Certificate (G : Graph V) (r : V) (p : Nat) :=
  ∃ (L : List (Strategy G r)) (u : Nat),
    (∀ x, u ≤ combined L x) ∧ mass G (combined L) ≤ u*p ∧ 0 < total L credit

theorem strategy_bound (b : Connected H) (ord : 2 ≤ H.order)
    (bad : Miss (Strong G H) C (r,s)) (L : List (Strategy G r)) {u : Nat}
    (cover : ∀ x, u ≤ combined L x) :
    u * mass (Strong G H) C + total L credit ≤
      piRooted H b s 1 * mass G (combined L) := by
  apply Nat.le_trans _ (sum_bounds b ord bad L)
  apply Nat.add_le_add_right
  unfold mass
  rw [← total_scale_left]
  exact total_le_total (fun v _ => Nat.mul_le_mul_right (C v) (cover v.1))

theorem strategy_price (g : Connected G) (b : Connected H) (ord : 2 ≤ H.order) {p : Nat}
    (t : Certificate G r p) (s : W) :
    piRooted (Strong G H) (sc g b) (r,s) 1 ≤ p * piRooted H b s 1 := by
  obtain ⟨L,u,w,v,d⟩ := t
  apply piRooted_le_of_upper
  intro C h
  apply Classical.byContradiction
  intro bad
  have a := strategy_bound b ord (C:=C) (s:=s) bad L w
  have y := Nat.mul_le_mul_left (piRooted H b s 1) v
  have z := Nat.mul_le_mul_left u h
  rw [Nat.mul_comm (piRooted H b s 1) (u*p), Nat.mul_assoc] at y
  omega

theorem strategy_product (g : Connected G) (b : Connected H)
    (ok : ∀ r, Certificate G r (piK G g 1)) :
    piK (Strong G H) (sc g b) 1 ≤ piK G g 1 * piK H b 1 := by
  apply piK_le_of_upper
  rintro ⟨r,s⟩ C v
  apply (piRooted_spec _ (sc g b) (r,s) 1).1
  have y := Nat.mul_le_mul_left (piK G g 1) (piRooted_le_piK H b s 1)
  apply Nat.le_trans _ (Nat.le_trans y v)
  by_cases h : 2 ≤ H.order
  · exact strategy_price g b h (ok r) s
  apply Nat.le_trans (trivial g b (by omega) r s)
  exact Nat.le_trans (piRooted_le_piK G g r 1) (Nat.le_mul_of_pos_right _
    (Nat.lt_of_lt_of_le (List.length_pos_of_mem (H.complete s)) (piRooted_ge_order H b s)))

theorem exclusions (g : Connected G) (b : Connected H)
    (bad : piK G g 1 * piK H b 1 < piK (Strong G H) (sc g b) 1) :
    ∃ r s, ¬ RadiusTwo G r ∧ ¬ RadiusTwo H s ∧
      ¬ Certificate G r (piK G g 1) ∧ ¬ Certificate H s (piK H b 1) ∧
      piK G g 1 * piK H b 1 < piRooted (Strong G H) (sc g b) (r,s) 1 := by
  obtain ⟨r,s,n,m,t⟩ := necessary g b bad
  have large {X : Type} [DecidableEq X] {J : Graph X} {i : X}
      (no : ¬ RadiusTwo J i) : 2 ≤ J.order := by
    apply Nat.le_of_not_gt
    intro h
    apply no
    intro x
    have k := J.complete x
    have l := J.complete i
    have e : x=i := by
      unfold Graph.order at h
      generalize J.verts = L at *
      cases L with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil => simp at k l; exact k.trans l.symm
        | cons => simp at h; omega
    exact ⟨i,.inl e,.inl rfl⟩
  refine ⟨r,s,n,m,fun a => ?_,fun a => ?_,t⟩
  · have := strategy_price g b (large m) a s
    have := Nat.mul_le_mul_left (piK G g 1) (piRooted_le_piK H b s 1)
    omega
  have u := Nat.le_trans (commute g b r s 1) (strategy_price b g (large n) a r)
  have := Nat.mul_le_mul_left (piK H b 1) (piRooted_le_piK G g r 1)
  rw [Nat.mul_comm] at t
  omega

end Prepub.GateRow
