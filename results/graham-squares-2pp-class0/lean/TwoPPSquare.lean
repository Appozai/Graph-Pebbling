import WordBridge

namespace WordBridge
open GraphPebbling GraphPebbling.Core
open BipartiteSquare (JGraph FParam JVert pD L_ge_2pow21_bounds UParam BParam)

/-- A fixed legal parameter gives an exact-budget losing board, in Core. -/
theorem exact_square (L : Nat) (hl : 2^21 ≤ L) :
    let h := (L_ge_2pow21_bounds hl).1
    let G := graph (JGraph L h)
    ∃ hc : Connected G, PaperD.HasGlobal2PP G hc ∧
      ∃ X : Board (JVert L × JVert L),
        mass (Cart G G) X = piK G hc 1 * piK G hc 1 ∧
        ¬ Delivers (Cart G G) X (pD L,pD L) 1 := by
  let h := (L_ge_2pow21_bounds hl).1
  have hc := connected (BipartiteSquare.JGraph_connected h)
  obtain ⟨_,_,_,hm,hn⟩ := BipartiteSquare.main_exact_budget_disproof L hl
  refine ⟨hc,global_two h hc,BipartiteSquare.X0Exact h,?_,?_⟩
  · change mass (graph (BipartiteSquare.Cart (JGraph L h) (JGraph L h))) _ =
      piK (graph (JGraph L h)) hc 1 * piK (graph (JGraph L h)) hc 1
    rw [mass_eq,exact_one h hc]
    exact hm
  · intro hwin
    exact hn ((delivers_iff (G := BipartiteSquare.Cart (JGraph L h) (JGraph L h))).mp hwin)

/-- The same graph works throughout a prescribed finite range. The parameter
and the failing stock are from Paper A, Many.simultaneous_range. -/
theorem simultaneous (N R : Nat) :
    ∃ (V : Type) (_ : DecidableEq V) (G : Graph V) (hc : Connected G),
      (∃ col : V → Bool, ∀ u v, G.adj u v → col u ≠ col v) ∧
      PaperD.HasGlobal2PP G hc ∧
      (∀ k, 2 ≤ k → ∀ r, PaperD.HasRootedStdTPP G r (piK G hc 1) k) ∧
      (∀ k, 1 ≤ k → piK G hc k = k * piK G hc 1) ∧
      ∀ s t : Nat, 1 ≤ s → 1 ≤ t → s * t ≤ N →
        piK G hc s * piK G hc t + R < piK (Cart G G) (Cart_connected hc hc) (s * t) := by
  let L := 2^21 + 8 * UParam * N + R
  have hl : 2^21 ≤ L := by unfold L; omega
  let h := (L_ge_2pow21_bounds hl).1
  have hc := connected (BipartiteSquare.JGraph_connected h)
  refine ⟨JVert L, inferInstance, graph (JGraph L h), hc, BipartiteSquare.JGraph_bipartite h,
    global_two h hc, fun _ hk => standard h hc hk, ?_, ?_⟩
  · intro k hk
    rw [exact_one h hc, exact_global h hc hk]
  intro s t hs ht hst
  have hK : 1 ≤ s * t := Nat.mul_le_mul hs ht
  let J := JGraph L h
  let X := BipartiteSquare.Many.stock (s*t) h
  have hfail : ¬ Delivers (graph (BipartiteSquare.Cart J J)) X (pD L,pD L) (s*t) :=
    fun hw => BipartiteSquare.Many.stock_not_solves (s*t) hl hK (delivers_iff.mp hw)
  have hgt := piK_gt_of_fail (graph (BipartiteSquare.Cart J J)) (Cart_connected hc hc) (s*t) hfail
  rw [mass_eq] at hgt
  rw [exact_global h hc hs, exact_global h hc ht]
  apply Nat.lt_of_le_of_lt _ hgt
  rw [BipartiteSquare.Many.square_product_identity]
  have hcoef : 24 * UParam * (s * t) + (R + 1) ≤ 3 * L := by
    unfold L UParam
    omega
  have hmul := Nat.mul_le_mul_right (BParam L) hcoef
  rw [Nat.add_mul] at hmul
  have hb : R + 1 ≤ (R + 1) * BParam L := by
    have hb1 : 1 ≤ BParam L := BipartiteSquare.two_pow_pos _
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hb1)
  have hm := BipartiteSquare.Many.exact_margin hl (s*t) hK
  dsimp only at hm
  unfold J X
  omega

/-- In particular there is no uniform additive repair to the inequality. -/
theorem unbounded (R : Nat) :
    ∃ (V : Type) (_ : DecidableEq V) (G : Graph V) (hc : Connected G),
      (∃ col : V → Bool, ∀ u v, G.adj u v → col u ≠ col v) ∧
      PaperD.HasGlobal2PP G hc ∧
      piK G hc 1 * piK G hc 1 + R < piK (Cart G G) (Cart_connected hc hc) 1 := by
  obtain ⟨V,inst,G,hc,hb,h2,_,_,h⟩ := simultaneous 1 R
  exact ⟨V,inst,G,hc,hb,h2,h 1 1 (by decide) (by decide) (by decide)⟩

def GrahamForGlobalTwo : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (G : Graph V) (H : Graph W)
    (hc : Connected G) (hd : Connected H),
    PaperD.HasGlobal2PP G hc → PaperD.HasGlobal2PP H hd →
      piK (Cart G H) (Cart_connected hc hd) 1 ≤ piK G hc 1 * piK H hd 1

theorem refutes_graham_for_global_two : ¬ GrahamForGlobalTwo := by
  intro h
  obtain ⟨V,inst,G,hc,_,h2,hgt⟩ := unbounded 0
  exact Nat.not_le_of_gt hgt (h V V G G hc hc h2 h2)

end WordBridge
