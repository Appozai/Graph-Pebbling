import CutTight
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {B T : Board V} {r : V} {k : Nat} {F : TokenFrame G r}

/-- In a tight loss a donor of another row is never adjacent to the emptied feeder `l`:
it would refill `l` after the row fires. -/
theorem no_refill (conn : IsKConnected G k) (bad : ¬ Delivers G B r 2)
    (hr : B r = 0) (near : ∀ v, G.adj v r → B v ≤ 1) (four : ∀ v, B v ≤ 4)
    {x l y g z : V} (ly : G.adj l y) (xy : G.adj x y) (yg : G.adj y g) (gr : G.adj g r)
    (zl : G.adj z l) (zx : z ≠ x) (zne : z ≠ l) (zy : z ≠ y) (bz : 3 ≤ B z) (bx : 3 ≤ B x) (by1 : 1 ≤ B y)
    (l0 : 0 < B l) (even : B l % 2 = 0) (hg : B g = 0)
    (stock : sites G (Gate G r B) + 4 ≤ mass G (fun t => B t / 2)) : k + 1 ≤ zeroCount G B := by
  classical
  have gn : g ≠ r := fun i => G.irrefl _ (i ▸ gr)
  have a1 : y ≠ l := fun i => G.irrefl l (i ▸ ly)
  have a2 : y ≠ x := fun i => G.irrefl x (i ▸ xy)
  have a3 : g ≠ y := fun i => G.irrefl y (i ▸ yg)
  have a4 : g ≠ l := fun i => by rw [i] at hg; omega
  have a5 : g ≠ x := fun i => by rw [i] at hg; omega
  have a6 : g ≠ z := fun i => by rw [i] at hg; omega
  have := four l
  have := four z
  by_cases big : B l = 4
  · refine fill conn bad (T := fun t => if t = z then B z - 2 else if t = l then 1 else if t = g then 1 else B t)
      ?_ hr near hg gn (by simp [a4, a6]) ?_ ?_ (addBoard (single z 1) (single l 2)) ?_
      (by rw [mass_add, mass_single, mass_single, ite_eq_left gr]; omega)
    · refine cover_step ly (by omega) (cover_step ly (by simp [mv]; try omega)
        (cover_step yg ?_ (cover_step zl ?_ (cover_done ?_))))
      · simp [mv, a1]; try omega
      · simp [mv, zy, zne, Ne.symm a6]; try omega
      · intro t
        by_cases i : t = z
        · subst i; simp [mv, zy, zne, Ne.symm a6]
        by_cases j : t = l
        · subst j; simp [mv, i, Ne.symm a1, Ne.symm a4]
        by_cases m : t = g
        · subst m; simp [mv, a3, a4, a6]
        by_cases n : t = y
        · subst n; simp [mv, a1, Ne.symm a3, Ne.symm zy]; try omega
        simp [mv, i, j, m, n]
    · intro t i; split
      · intro; omega
      · split
        · intro; omega
        · simp [i]
    · intro t i; split
      · next j => rw [j]; omega
      · split
        · next j => rw [j]; omega
        · simp [i]
    · intro t; simp only [single, addBoard]; split
      · next j => rw [j]; omega
      · split
        · next j => rw [j]; omega
        · split
          · next j => rw [j]; omega
          · omega
  · have two : B l = 2 := by omega
    have a7 : x ≠ l := fun i => by rw [i] at bx; omega
    refine fill conn bad (T := fun t => if t = z then B z - 2 else if t = l then 1 else if t = x then B x - 2
        else if t = g then 1 else B t)
      ?_ hr near hg gn (by simp [a4, a5, a6]) ?_ ?_ (addBoard (single z 1) (addBoard (single l 1) (single x 1))) ?_
      (by rw [mass_add, mass_add, mass_single, mass_single, mass_single, ite_eq_left gr]; omega)
    · refine cover_step ly (by omega) (cover_step xy (by simp [mv, a7, Ne.symm a2]; try omega)
        (cover_step yg ?_ (cover_step zl ?_ (cover_done ?_))))
      · simp [mv, a1, a2]; try omega
      · simp [mv, zy, zne, zx, Ne.symm a6]; try omega
      · intro t
        by_cases i : t = z
        · subst i; simp [mv, zy, zne, zx, Ne.symm a6]
        by_cases j : t = l
        · subst j; simp [mv, i, Ne.symm a1, Ne.symm a4, Ne.symm a7]
        by_cases o : t = x
        · subst o; simp [mv, i, a7, Ne.symm a2, Ne.symm a5]
        by_cases m : t = g
        · subst m; simp [mv, a3, a4, a5, a6]
        by_cases n : t = y
        · subst n; simp [mv, a1, a2, Ne.symm a3, Ne.symm zy]; try omega
        simp [mv, i, j, m, n, o]
    · intro t i; split
      · intro; omega
      · split
        · intro; omega
        · split
          · intro; omega
          · simp [i]
    · intro t i; split
      · next j => rw [j]; omega
      · split
        · next j => rw [j]; omega
        · split
          · next j => rw [j]; omega
          · simp [i]
    · intro t; simp only [single, addBoard]; split
      · next j => rw [j]; omega
      · split
        · next j => rw [j]; omega
        · split
          · next j => rw [j]; omega
          · split
            · next j => rw [j]; omega
            · omega

/-- **Degree nine at the unit deficit, tight case.** The empty sites equal the connectivity. -/
theorem nine_tight (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (three : 3 ≤ k) (high : 9 ≤ k + (piK G c 1 - G.order))
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (p : Packed G B) (F : TokenFrame G r) (tight : zeroCount G B ≤ k) :
    (∀ q, B q ≤ 4) ∧ 3 ≤ sites G (Hot F B) ∧
    ∀ y, Hot F B y →
      (∀ a b, G.adj a y → G.adj b y → 3 ≤ B a → 3 ≤ B b → a = b) ∧
      ∀ j z, Donor F B y j z → ∀ l, Lost F B y l → ¬ G.adj z l ∧
        ∃ q, G.adj q y ∧ (B q = 0 ∨ q = l) ∧ ∃ u, G.adj z u ∧ G.adj u q ∧ 1 ≤ B u := by
  classical
  have lo := (ordinary_holes c conn sc bad).1
  have z3 : 3 ≤ zeroCount G B := by omega
  have out := beyond c tr d conn high sc bad p
  have hr := root_empty c sc bad
  have near := gates_low c sc bad (by omega)
  have four := tight_four c conn d sc bad p z3 out tight
  obtain ⟨hot, rows⟩ := nine_rows c tr d conn high sc bad p F
  have evens : 3 ≤ sites G (fun v => 0 < B v ∧ B v % 2 = 0) := by
    refine Nat.le_trans hot (inject_sites (fun y l => Lost F B y l) (fun y h => ?_) ?_)
    · obtain ⟨_, _, _, l, t, _⟩ := rows y h
      exact ⟨l, t.2, t⟩
    · intro x v w _ _ a b
      exact a.1.2.symm.trans b.1.2
  have split := holes_split (G := G) hr
  have ev := pairs_even G B
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  have stock : sites G (Gate G r B) + 4 ≤ mass G (fun t => B t / 2) := by omega
  refine ⟨four, hot, fun y h => ?_⟩
  obtain ⟨one, _, _, l0, t0, only, cov⟩ := rows y h
  obtain ⟨yg, gr⟩ := F.mid y h.1
  have uniq : ∀ a b, G.adj a y → G.adj b y → 3 ≤ B a → 3 ≤ B b → a = b := fun a b ay by' ba bb =>
    tight_private c conn sc bad z3 out tight ay by' yg gr ba bb (by omega)
  refine ⟨uniq, fun j z dz l t => ?_⟩
  have ex : AtGate.Expensive G r B := fun W le w => by
    have := no_cheap c sc bad le w; omega
  obtain ⟨x, fx, bx⟩ := (AtGate.info ex p h).2.2.1
  have xy : G.adj x y := by have := (F.outer x fx.1).1; rwa [fx.2] at this
  have ly : G.adj l y := by have := (F.outer l t.1.1).1; rwa [t.1.2] at this
  have zy : z ≠ y := fun i => TokenFrame.not_outer_of_mid h.1 (i ▸ dz.feed.1)
  have zx : z ≠ x := fun i => dz.other (dz.feed.2.symm.trans (by rw [i]; exact fx.2))
  have zl : z ≠ l := fun i => dz.other (dz.feed.2.symm.trans (by rw [i]; exact t.1.2))
  have hg := gate_empty c sc bad z3 xy yg gr (by omega) (by omega)
  have far : ¬ G.adj z l := fun e => by
    have := no_refill conn bad hr near four ly xy yg gr e zx zl zy dz.large bx (by omega) t.2.1 t.2.2 hg stock
    omega
  have el : l0 = l := (only l t).symm
  subst el
  exact ⟨far, cov j z dz far y (.inl rfl)⟩

end Cut
#print axioms Cut.no_refill
#print axioms Cut.nine_tight
