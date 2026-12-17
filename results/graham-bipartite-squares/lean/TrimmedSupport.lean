import Main

/- Supplement to the exact-budget clause of Corollary 1.2(i).
   Imported definitions and the full proof of unreachability stay unchanged. -/
namespace BipartiteSquare

theorem trimmed_origin_lower (L : Nat) (hL21 : 2 ^ 21 ≤ L) :
    3 ≤ 2 ^ (2 * DParam L) - 3 * (L * BParam L) := by
  have h := L_ge_2pow21_bounds hL21
  have hb := two_pow_pos (L - 1)
  have hm : 1 ≤ L * BParam L := Nat.mul_le_mul (by have := h.1; omega : 1 ≤ L) hb
  have ht := h.2.2.2.1
  unfold UParam at ht
  have hp : 2 ^ (2 * DParam L - 3) ≤ 2 ^ (2 * DParam L) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem trimmed_no_small_piles (L : Nat) (hL21 : 2 ^ 21 ≤ L) (p : PVert L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    X0Exact hL p = 0 ∨ 3 ≤ X0Exact hL p := by
  dsimp only
  unfold X0Exact
  split
  · exact Or.inr (trimmed_origin_lower L hL21)
  · split
    · exact Or.inr (Nat.le_refl 3)
    · exact Or.inl rfl

theorem main_exact_budget_with_support (L : Nat) (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    Connected (JGraph L hL) ∧
    Bipartite (JGraph L hL) ∧
    HasExactPrice (JGraph L hL) (FParam L) ∧
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) = FParam L * FParam L ∧
    (∀ p, X0Exact hL p = 0 ∨ 3 ≤ X0Exact hL p) ∧
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) (pD L, pD L) := by
  rcases main_exact_budget_disproof L hL21 with ⟨hc,hb,hp,hm,hn⟩
  exact ⟨hc,hb,hp,hm,trimmed_no_small_piles L hL21,hn⟩

#print axioms trimmed_origin_lower
#print axioms trimmed_no_small_piles
#print axioms main_exact_budget_with_support
end BipartiteSquare
