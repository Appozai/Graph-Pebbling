import TwoPPSquare
import PaperE_PositiveProducts_Part1

namespace WordBridge
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperE

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}
  {f : V → W}

/-- A surjective weak homomorphism can only decrease a global price. -/
theorem project_price (hc : Connected G) (hd : Connected H)
    (hf : IsWeakCover G H f) (k : Nat) :
    piK H hd k ≤ piK G hc k :=
  piK_le_of_upper _ _ _ (thm_weakCover_global_upper hf (piK_spec G hc k).1)

/-- A price-preserving cover transfers failure of the square product inequality. -/
theorem project_gap (hc : Connected G) (hd : Connected H)
    (hf : IsWeakCover G H f) (he : piK G hc 1 = piK H hd 1) {R : Nat}
    (hg : piK H hd 1 * piK H hd 1 + R < piK (Cart H H) (Cart_connected hd hd) 1) :
    piK G hc 1 * piK G hc 1 + R < piK (Cart G G) (Cart_connected hc hc) 1 := by
  rw [he]
  exact Nat.lt_of_lt_of_le hg
    (project_price (Cart_connected hc hc) (Cart_connected hd hd) (hf.cart hf) 1)

open BipartiteSquare (JGraph JVert FParam L_ge_2pow21_bounds)

/-- Precise remaining interface. A cover of order F with the all-root upper bound
would have Class 0 and inherit the square obstruction. -/
theorem class_zero_transfer (R : Nat) {L : Nat} (hl : L = R + 2^21) (hL : 4 ≤ L)
    (hc : Connected G) {g : V → JVert L} (hf : IsWeakCover G (graph (JGraph L hL)) g)
    (hn : G.order = FParam L) (hu : HasUpperPrice G G.order) :
    piK G hc 1 = G.order ∧
    G.order * G.order + R < piK (Cart G G) (Cart_connected hc hc) 1 := by
  have hd := connected (BipartiteSquare.JGraph_connected hL)
  have hp := exact_one hL hd
  have hle := piK_le_of_upper G hc 1 hu
  have hlo := project_price hc hd hf 1
  have he : piK G hc 1 = G.order := by omega
  refine ⟨he, ?_⟩
  rw [← he]
  apply project_gap hc hd hf (by omega)
  have h21 : 2 ^ 21 ≤ L := by omega
  obtain ⟨_,_,_,hm,_,hloss⟩ := BipartiteSquare.main_parametric_bipartite_square_disproof L h21
  let J := JGraph L hL
  have hf' : ¬ Delivers (graph (BipartiteSquare.Cart J J))
      (BipartiteSquare.X0 hL) (BipartiteSquare.pD L,BipartiteSquare.pD L) 1 :=
    fun hw => hloss (delivers_iff.mp hw)
  have hgt := piK_gt_of_fail _ (Cart_connected hd hd) 1 hf'
  change mass (graph (BipartiteSquare.Cart J J)) (BipartiteSquare.X0 hL) < _ at hgt
  rw [mass_eq] at hgt
  rw [hp]
  apply Nat.lt_of_le_of_lt _ hgt
  have hB : 1 ≤ BipartiteSquare.BParam L := BipartiteSquare.two_pow_pos _
  have hU : BipartiteSquare.UParam = 65536 := rfl
  have h1 : R + 1 ≤ 3 * L - 24 * BipartiteSquare.UParam := by omega
  have h2 := Nat.mul_le_mul_left (3 * L - 24 * BipartiteSquare.UParam) hB
  rw [Nat.mul_one] at h2
  unfold J
  rw [hm]
  omega

end WordBridge
