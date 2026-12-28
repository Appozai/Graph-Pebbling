import PentFinish
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperE GraphPebbling.PaperF
open Prepub.TwoFar Prepub.Far
namespace Prepub.Cycle
set_option maxHeartbeats 1600000
variable {A B C D E : R}

theorem Bad.single (h : Bad A B C D E) (l : 25≤m A+m B+m C+m D+m E)
    (p : m A≤1) (u : C 0=1) (v : D 0=0) : False := by
  have t := h.side (by omega) (by omega)
  have s := h.flip.side (by omega) (by omega)
  rw [u,v] at t s
  have := h.far_mass
  exact marked t s (fun k => h.flip.cross (by omega) (by omega)) (by omega) (by omega)

theorem Bad.clear (h : Bad A B C D E) (l : 25≤m A+m B+m C+m D+m E)
    (a : m A≤1) : A 0+B 0+C 0+D 0+E 0=0 := by
  have := h.sparse l (by omega)
  have := h.root
  have := h.empty_gate l
  have := h.flip.empty_gate (by omega)
  by_cases z : C 0=1
  · exact (h.single l a z (by omega)).elim
  by_cases y : D 0=1
  · exact (h.flip.single (by omega) a y (by omega)).elim
  omega

theorem Bad.impossible (h : Bad A B C D E) (l : 25≤m A+m B+m C+m D+m E)
    (a : m A=0) : False := by
  have := h.clear l (by omega)
  have t := h.side (by omega) (by omega)
  have s := h.flip.side (by omega) (by omega)
  rw [show C 0=0 by omega,show D 0=0 by omega] at t s
  have := h.far_mass
  exact unmarked t s (by omega) (by omega)

def axis0 (X : M) := m (rowFibre X 0)
def transpose (X : M) : M := fun z => X (z.2,z.1)
def Lose (X : M) := 25≤mass box X ∧ ¬ Solves box X (0,0)

theorem Lose.flip {X : M} (h : Lose X) : Lose (transpose X) := by
  let S := cartSwapIso pent pent
  refine ⟨?_,fun l => h.2 (S.map_delivers l)⟩
  change 25≤mass box (S.mapBoard X)
  rw [S.mapBoard_mass]; exact h.1

theorem Lose.drop {X : M} (h : Lose X) :
    axis0 (transpose X)≤3 ∧ (axis0 X≤3 → axis0 (transpose X)≤1) ∧
    (axis0 X≤1 → axis0 (transpose X)=0) ∧ axis0 X≠0 := by
  have b : Bad (rowFibre X 0) (rowFibre X 1) (rowFibre X 2) (rowFibre X 3) (rowFibre X 4) := by
    unfold Bad; rw [reconstruct]; exact h.2
  have l := h.1; rw [amount] at l
  unfold axis0; rw [total5 (rowFibre (transpose X) 0)]
  exact ⟨b.axis l,b.sparse l,b.clear l,b.impossible l⟩

theorem square25 : Square25 := by
  intro X mX
  apply Classical.byContradiction
  intro loss
  have t : Lose X := ⟨mX,loss⟩
  have u := t.drop
  have v := t.flip.drop
  exact u.2.2.2 (v.2.2.1 (u.2.1 v.1))

theorem pent_square_exact :
    piRooted box (Cart_connected pent_con pent_con) (0,0) 1 = 25 :=
  Nat.le_antisymm (piRooted_le_of_upper _ _ _ _ square25)
    (piRooted_ge_order box (Cart_connected pent_con pent_con) (0,0))
end Prepub.Cycle

namespace Prepub.TwoFar
theorem small_products : SmallProducts := iff_square.mpr Cycle.square25
variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}

theorem rooted (c : Connected G) (d : Connected H) (r : V) (b : W)
    (u : (far G r).length ≤ 2) (v : (far H b).length ≤ 2) :
    piRooted (Cart G H) (Cart_connected c d) (r,b) 1 ≤
      piRooted G c r 1 * piRooted H d b 1 :=
  piRooted_le_of_upper _ _ _ _ (small_products c d r b u v)

omit [DecidableEq V] in
theorem few (u : sparseComplement G 2) (r : V) : (far G r).length ≤ 2 := by
  classical
  obtain ⟨f,b,a⟩ := u r
  apply Nat.le_trans _ b
  unfold far mass; rw [filter_len_eq_total_prop]
  apply total_le_total; intro v _
  split
  · rename_i h
    exact a v (Ne.symm h.1) (fun e => h.2 (G.symm e))
  exact Nat.zero_le _

theorem global_product (c : Connected G) (d : Connected H)
    (u : sparseComplement G 2) (v : sparseComplement H 2) :
    piK (Cart G H) (Cart_connected c d) 1 ≤ piK G c 1 * piK H d 1 := by
  apply piK_le_of_upper
  rintro ⟨r,b⟩ B l
  exact small_products c d r b (few u r) (few v b) B
    (Nat.le_trans (Nat.mul_le_mul (piRooted_le_piK G c r 1) (piRooted_le_piK H d b 1)) l)

#print axioms Prepub.Cycle.square25
#print axioms Prepub.Cycle.pent_square_exact
#print axioms small_products
#print axioms rooted
#print axioms global_product
end Prepub.TwoFar
