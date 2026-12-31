import PebblingBase

open scoped BigOperators

namespace PaperR2

/-! ## Diameter-2 Sharp Safe-Clone and Class-0 Completion Theorem -/

/-- A graph `G` has diameter at most 2 if every pair of distinct nonadjacent vertices
shares a common neighbor. -/
def HasDiamLe2 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v

/-- Structure of a mass-`M ≥ n` `r`-avoider in a diameter-2 graph:
every vertex `x` with `D x ≥ 2` sits at distance 2 from `r` and has `D x ∈ {2, 3}`,
its root-neighbor set `A_x = N(x) ∩ N(r)` is empty and pairwise disjoint from all other `A_y`. -/
theorem diam_two_pile_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} (hd : HasDiamLe2 G)
    {D : Stock V} (hav : Avoids G D r) :
    D r = 0 ∧
    (∀ u : V, G.Adj u r → D u ≤ 1) ∧
    (∀ x : V, x ≠ r → ¬ G.Adj x r → D x ≤ 3) ∧
    (∀ x y : V, x ≠ y → 2 ≤ D x → 2 ≤ D y →
      ∀ a : V, G.Adj a r → ¬ (G.Adj x a ∧ G.Adj y a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    have hr1 : 1 ≤ D r := by omega
    exact hav ⟨D, Relation.ReflTransGen.refl, hr1⟩
  · intro u hur
    by_contra h
    have hge2 : 2 ≤ D u := by omega
    refine hav ⟨_, Relation.ReflTransGen.single (Move.step hur hge2), ?_⟩
    have hne : u ≠ r := G.ne_of_adj hur
    simp [hne.symm]
  · intro x hxr hnxr
    obtain ⟨a, hxa, har⟩ := hd x r hxr hnxr
    by_contra h
    have hge4 : 4 ≤ D x := by omega
    have hxa_ne : x ≠ a := G.ne_of_adj hxa
    have har_ne : a ≠ r := G.ne_of_adj har
    let D1 : Stock V := fun w => if w = x then D x - 2 else if w = a then D a + 1 else D w
    have hm1 : Move G D D1 := Move.step hxa (by omega)
    have hD1x : 2 ≤ D1 x := by dsimp [D1]; simp; omega
    let D2 : Stock V := fun w => if w = x then D1 x - 2 else if w = a then D1 a + 1 else D1 w
    have hm2 : Move G D1 D2 := Move.step hxa hD1x
    have hD2a : 2 ≤ D2 a := by dsimp [D2, D1]; simp [hxa_ne.symm]
    let D3 : Stock V := fun w => if w = a then D2 a - 2 else if w = r then D2 r + 1 else D2 w
    have hm3 : Move G D2 D3 := Move.step har hD2a
    refine hav ⟨D3, ((Relation.ReflTransGen.single hm1).tail hm2).tail hm3, ?_⟩
    dsimp [D3, D2, D1]
    simp [har_ne.symm]
  · intro x y hxy hx2 hy2 a har ⟨hxa, hya⟩
    have hxa_ne : x ≠ a := G.ne_of_adj hxa
    have hya_ne : y ≠ a := G.ne_of_adj hya
    have har_ne : a ≠ r := G.ne_of_adj har
    let D1 : Stock V := fun w => if w = x then D x - 2 else if w = a then D a + 1 else D w
    have hm1 : Move G D D1 := Move.step hxa hx2
    have hD1y : 2 ≤ D1 y := by dsimp [D1]; simp [hxy.symm, hya_ne]; omega
    let D2 : Stock V := fun w => if w = y then D1 y - 2 else if w = a then D1 a + 1 else D1 w
    have hm2 : Move G D1 D2 := Move.step hya hD1y
    have hD2a : 2 ≤ D2 a := by dsimp [D2, D1]; simp [hxa_ne.symm, hya_ne.symm]
    let D3 : Stock V := fun w => if w = a then D2 a - 2 else if w = r then D2 r + 1 else D2 w
    have hm3 : Move G D2 D3 := Move.step har hD2a
    refine hav ⟨D3, ((Relation.ReflTransGen.single hm1).tail hm2).tail hm3, ?_⟩
    dsimp [D3, D2, D1]
    simp [har_ne.symm]

/-- Core combinatorial inequality for Diameter-2 Sharp Safe-Clone:
If `p = |P_3|` counts the 3-piles, `q = |P_2|` counts the 2-piles, `h_out` counts the
non-gate holes, and `sum_excess = ∑_{x ∈ P_3 ∪ P_2} (|A_x| - 1)`, then:
1. Mass `M = (n - 1 - h_out - (p + q + sum_excess)) + 2p + q` gives
   `h_out + sum_excess + (M - n) = p - 1`.
2. When `M ≥ n` and `C(p, 2) ≤ h_out` (because every pair of 3-piles shares a distinct
   common neighbor in `H_out`, and no vertex in `H_out` touches three 3-piles),
   we must have `M = n`, `p ≤ 2`, and at `p = 2`: `h_out = 1` and `sum_excess = 0`! -/
theorem diam_two_counting_bound (p h_out sum_excess excess_M : ℕ)
    (hmass : h_out + sum_excess + excess_M + 1 = p)
    (hpairs : p * (p - 1) / 2 ≤ h_out) :
    p ≤ 2 ∧ excess_M = 0 ∧ (p = 2 → h_out = 1 ∧ sum_excess = 0) := by
  have hp_le : p ≤ 2 := by
    by_contra h
    have hp3 : 3 ≤ p := by omega
    have hquad : p ≤ p * (p - 1) / 2 := by
      have : p * 2 ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
      omega
    omega
  refine ⟨hp_le, ?_, ?_⟩
  · by_cases h0 : p = 0
    · omega
    · by_cases h1 : p = 1
      · omega
      · have h2 : p = 2 := by omega
        subst h2
        have : 1 ≤ h_out := by omega
        omega
  · intro h2
    subst h2
    have : 1 ≤ h_out := by omega
    omega

/-- In a diameter-2 graph, any two 3-piles `x, y` in an `r`-avoider `D` must be nonadjacent
and every common neighbor `c` of `x` and `y` must be empty (`D c = 0`), since `D c ≥ 1`
allows `x → c → y` (putting `4` on `y`) followed by `y → a_y` twice and `a_y → r`. -/
theorem diam_two_three_pile_common_nbr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} (hd : HasDiamLe2 G)
    {D : Stock V} (hav : Avoids G D r)
    {x y : V} (hxy : x ≠ y) (hx3 : 3 ≤ D x) (hy3 : 3 ≤ D y)
    (hxr : x ≠ r) (hnxr : ¬ G.Adj x r) :
    ¬ G.Adj x y ∧
    ∀ c : V, G.Adj x c → G.Adj y c → D c = 0 := by
  obtain ⟨a, hxa, har⟩ := hd x r hxr hnxr
  have hxa_ne : x ≠ a := G.ne_of_adj hxa
  have har_ne : a ≠ r := G.ne_of_adj har
  constructor
  · intro hadj_xy
    let D1 : Stock V := fun w => if w = y then D y - 2 else if w = x then D x + 1 else D w
    have hm1 : Move G D D1 := Move.step hadj_xy.symm (by omega)
    have hD1x : 4 ≤ D1 x := by dsimp [D1]; simp [hxy]; omega
    let D2 : Stock V := fun w => if w = x then D1 x - 2 else if w = a then D1 a + 1 else D1 w
    have hm2 : Move G D1 D2 := Move.step hxa (by omega)
    have hD2x : 2 ≤ D2 x := by dsimp [D2]; simp; omega
    let D3 : Stock V := fun w => if w = x then D2 x - 2 else if w = a then D2 a + 1 else D2 w
    have hm3 : Move G D2 D3 := Move.step hxa hD2x
    have hD3a : 2 ≤ D3 a := by dsimp [D3, D2, D1]; simp [hxa_ne.symm]
    let D4 : Stock V := fun w => if w = a then D3 a - 2 else if w = r then D3 r + 1 else D3 w
    have hm4 : Move G D3 D4 := Move.step har hD3a
    refine hav ⟨D4, (((Relation.ReflTransGen.single hm1).tail hm2).tail hm3).tail hm4, ?_⟩
    dsimp [D4, D3, D2, D1]; simp [har_ne.symm]
  · intro c hxc hyc
    by_contra hDc
    have hDc1 : 1 ≤ D c := by omega
    have hcx_ne : c ≠ x := (G.ne_of_adj hxc).symm
    have hcy_ne : c ≠ y := (G.ne_of_adj hyc).symm
    have hya_ne : y ≠ a := fun h => by
      subst h; exact hav ⟨_, Relation.ReflTransGen.single (Move.step har (by omega)), by simp [har_ne.symm]⟩
    -- Play `y → c` (`c ≥ 2`), `c → x` (`x ≥ 4`), `x → a` twice (`a ≥ 2`), `a → r`!
    let D1 : Stock V := fun w => if w = y then D y - 2 else if w = c then D c + 1 else D w
    have hm1 : Move G D D1 := Move.step hyc (by omega)
    have hD1c : 2 ≤ D1 c := by dsimp [D1]; simp [hcy_ne]; omega
    let D2 : Stock V := fun w => if w = c then D1 c - 2 else if w = x then D1 x + 1 else D1 w
    have hm2 : Move G D1 D2 := Move.step hxc.symm hD1c
    have hD2x : 4 ≤ D2 x := by dsimp [D2, D1]; simp [hcx_ne.symm, hxy]; omega
    let D3 : Stock V := fun w => if w = x then D2 x - 2 else if w = a then D2 a + 1 else D2 w
    have hm3 : Move G D2 D3 := Move.step hxa (by omega)
    have hD3x : 2 ≤ D3 x := by dsimp [D3]; simp; omega
    let D4 : Stock V := fun w => if w = x then D3 x - 2 else if w = a then D3 a + 1 else D3 w
    have hm4 : Move G D3 D4 := Move.step hxa hD3x
    have hD4a : 2 ≤ D4 a := by dsimp [D4, D3, D2, D1]; simp [hxa_ne.symm]
    let D5 : Stock V := fun w => if w = a then D4 a - 2 else if w = r then D4 r + 1 else D4 w
    have hm5 : Move G D4 D5 := Move.step har hD4a
    refine hav ⟨D5, ((((Relation.ReflTransGen.single hm1).tail hm2).tail hm3).tail hm4).tail hm5, ?_⟩
    dsimp [D5, D4, D3, D2, D1]; simp [har_ne.symm]

end PaperR2
