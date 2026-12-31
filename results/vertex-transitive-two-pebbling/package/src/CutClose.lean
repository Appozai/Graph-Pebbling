import CutLone
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {B T : Board V} {r : V} {k : Nat} {F : TokenFrame G r}

theorem sites_split (P Q : V → Prop) :
    sites G P = sites G (fun v => P v ∧ Q v) + sites G (fun v => P v ∧ ¬ Q v) := by
  classical
  unfold sites
  rw [← total_add]
  apply total_congr; intro v _
  by_cases a : P v <;> by_cases b : Q v <;> simp [a, b]

/-- A loss whose far side is one vertex `p` keeps every pile on `p` and the border. -/
theorem far_one (c : Connected G) (conn : IsKConnected G k)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (lone : Lonely G r (zeroCount G B)) :
    ∃ (p : V) (T : V → Prop), 2 ≤ B p ∧ (∀ v, G.adj v p → T v) ∧ (∀ q, 2 ≤ B q → q = p ∨ T q) ∧
      k ≤ sites G (fun v => G.adj v p) ∧ sites G T ≤ zeroCount G B ∧ (∀ v, Outside G r B v → T v) := by
  obtain ⟨X, x, free, half, hole, b, p, bp, o, n⟩ := loss_cut c sc bad
  have one := lone X ⟨x, half, p, o, n⟩ (by omega)
  have nb : ∀ v, G.adj v p → Border G X v := by
    intro v e
    have xv : ¬ X v := fun xv => n ⟨o, v, xv, G.symm e⟩
    apply Classical.byContradiction; intro h
    exact G.irrefl p (one v p xv h o n ▸ e)
  refine ⟨p, Border G X, bp, nb, fun q bq => ?_, ?_, by omega, fun v h => ?_⟩
  · have xq : ¬ X q := fun h => by have := free q h; omega
    by_cases e : Border G X q
    · exact .inr e
    · exact .inl (one q p xq e o n)
  · have pr : p ≠ r := fun i => o (i ▸ x)
    have far : ¬ Border G (fun v => v = p) r := by
      rintro ⟨_, u, e, a⟩
      exact n ⟨o, r, x, e ▸ G.symm a⟩
    refine Nat.le_trans (border_large conn (X := fun v => v = p) (r := p) (q := r) rfl (Ne.symm pr) far)
      (sites_mono ?_)
    rintro v ⟨_, u, e, a⟩
    exact e ▸ a
  · have xv : ¬ X v := fun t => (hole v t h.2.2).elim h.1 h.2.1
    apply Classical.byContradiction; intro e
    have := one v p xv e o n
    have := h.2.2
    subst v; omega

/-- Spare pairs at the unit deficit. -/
theorem nine_stock (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (high : 9 ≤ k + (piK G c 1 - G.order))
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (p : Packed G B) (F : TokenFrame G r) : sites G (Gate G r B) + 4 ≤ mass G (fun t => B t / 2) := by
  classical
  have out := beyond c tr d conn high sc bad p
  have hr := root_empty c sc bad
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
  omega

/-- **Closure at the unit deficit.** A vertex-transitive graph of diameter at most three with
`k + (price - order) = 9` has two-pebbling as soon as every root side with at most
`10 - (price - order)` border sites leaves a single vertex beyond its border. -/
theorem close_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (three : 3 ≤ k) (high : 9 ≤ k + (piK G c 1 - G.order))
    (lone : Lonely G r (10 - (piK G c 1 - G.order))) : HasGlobal2PP G c := by
  classical
  apply (one_root_iff c r tr).mpr
  intro B0 sc0
  apply Classical.byContradiction; intro bad0
  have diam := all_centers tr d
  obtain ⟨B, sc, bad, pk, top, _⟩ := small_loss c diam sc0 bad0
  obtain ⟨F⟩ := exists_frame d
  have nine := (TenBridge.at_nine c diam conn high sc bad pk).2.1
  have lo := (ordinary_holes c conn sc bad).1
  have hr := root_empty c sc bad
  have near := gates_low c sc bad (by omega)
  obtain ⟨hot, rows⟩ := nine_rows c tr d conn high sc bad pk F
  have out := beyond c tr d conn high sc bad pk
  obtain ⟨p, T, bp, nbT, pileT, deg, sizeT, outT⟩ := far_one c conn sc bad
    (fun X s le => lone X s (by omega))
  have cutT := sites_split (G := G) T (fun v => G.adj v p)
  have inT : sites G (fun v => G.adj v p) ≤ sites G (fun v => T v ∧ G.adj v p) :=
    sites_mono fun v h => ⟨nbT v h, h⟩
  have ex : AtGate.Expensive G r B := fun W le w => by
    have := no_cheap c sc bad le w; omega
  -- all but `1 + (zeroCount - k)` piles are next to `p`
  have mostly : ∀ S : V → Prop, (∀ q, S q → 2 ≤ B q) →
      sites G S + k ≤ sites G (fun q => S q ∧ G.adj q p) + 1 + zeroCount G B := by
    intro S hS
    have a := sites_split (G := G) S (fun v => G.adj v p)
    have b : sites G (fun v => S v ∧ ¬ G.adj v p) ≤ sites G (fun v => T v ∧ ¬ G.adj v p) + 1 := by
      rw [← sites_eq (G := G) p]
      unfold sites; rw [← total_add]
      apply total_le_total; intro v _
      by_cases s : S v ∧ ¬ G.adj v p
      · rcases pileT v (hS v s.1) with e | e
        · rw [ite_eq_left s, ite_eq_left e]; omega
        · rw [ite_eq_left s, ite_eq_left (show T v ∧ ¬ G.adj v p from ⟨e, s.2⟩)]; omega
      · rw [ite_eq_right s]; omega
    omega
  have big : 3 ≤ sites G (fun x => 3 ≤ B x ∧ ∃ y, Hot F B y ∧ Feed F y x) := by
    refine Nat.le_trans hot (inject_sites (fun y x => Feed F y x) (fun y h => ?_) ?_)
    · obtain ⟨x, f, b⟩ := (AtGate.info ex pk h).2.2.1
      exact ⟨x, ⟨b, y, h, f⟩, f⟩
    · intro x v w _ _ a b
      exact a.2.symm.trans b.2
  have big' : sites G (fun x => 3 ≤ B x ∧ ∃ y, Hot F B y ∧ Feed F y x) + k ≤
      sites G (fun q => (3 ≤ B q ∧ ∃ y, Hot F B y ∧ Feed F y q) ∧ G.adj q p) + 1 + zeroCount G B := mostly (fun x => 3 ≤ B x ∧ ∃ y, Hot F B y ∧ Feed F y x) (fun q h => by have := h.1; omega)
  by_cases tight : zeroCount G B ≤ k
  · -- tight: two big piles share `p`, and `p` is next to a hole
    obtain ⟨a, ha⟩ := sites_some (G := G)
      (p := fun q => (3 ≤ B q ∧ ∃ y, Hot F B y ∧ Feed F y q) ∧ G.adj q p) (by omega)
    obtain ⟨b, hb, ne⟩ := sites_two (G := G)
      (p := fun q => (3 ≤ B q ∧ ∃ y, Hot F B y ∧ Feed F y q) ∧ G.adj q p) (by omega) a
    obtain ⟨v, hv⟩ := sites_some (G := G) (p := Outside G r B) (by omega)
    have vp : G.adj v p := Classical.byContradiction fun n => by
      have := sites_drop (G := G) (p := fun v => T v ∧ ¬ G.adj v p) (a := v) ⟨outT v hv, n⟩
      omega
    have stock := nine_stock c tr d conn high sc bad pk F
    have := shared conn bad hr near ne hb.2 ha.2 (G.symm vp) hb.1.1 ha.1.1 (by omega) hv.2.2 hv.1 (by omega)
    omega
  -- one spare hole: wins of cost at most eleven are forbidden
  obtain ⟨x, ⟨bx, y, hy, fx⟩, xp⟩ := sites_some (G := G)
    (p := fun q => (3 ≤ B q ∧ ∃ y, Hot F B y ∧ Feed F y q) ∧ G.adj q p) (by omega)
  obtain ⟨one, _, _, l, t, _⟩ := rows y hy
  obtain ⟨yg, gr⟩ := F.mid y hy.1
  have xy : G.adj x y := by have := (F.outer x fx.1).1; rwa [fx.2] at this
  have ly : G.adj l y := by have := (F.outer l t.1.1).1; rwa [t.1.2] at this
  have five := piles_five c d sc bad pk (by omega) (by omega)
  have many : 6 ≤ sites G (fun q => 2 ≤ B q) := by
    have e : mass G B ≤ supportSize G B + 4 * sites G (fun q => 2 ≤ B q) := by
      rw [support_count]
      unfold mass sites
      rw [← total_scale_left, ← total_add]
      apply total_le_total; intro v _
      have := five v
      by_cases a : 2 ≤ B v
      · rw [ite_eq_left a, ite_eq_left (show 0 < B v by omega)]; omega
      · rw [ite_eq_right a]; split <;> omega
    have := piRooted_le_piK G c r 1
    have := piRooted_ge_order G c r
    have := support_zero_sum G B
    omega
  have many' : sites G (fun q => 2 ≤ B q) + k ≤
      sites G (fun q => 2 ≤ B q ∧ G.adj q p) + 1 + zeroCount G B := mostly (fun q => 2 ≤ B q) (fun q h => h)
  have rest := sites_drop (G := G) (p := fun q => 2 ≤ B q ∧ G.adj q p) (a := x) ⟨by omega, xp⟩
  obtain ⟨a, ha, ax⟩ := sites_some (G := G) (p := fun q => (2 ≤ B q ∧ G.adj q p) ∧ q ≠ x) (by omega)
  obtain ⟨b, ⟨hb, bx'⟩, ne⟩ := sites_two (G := G)
    (p := fun q => (2 ≤ B q ∧ G.adj q p) ∧ q ≠ x) (by omega) a
  by_cases f : 4 ≤ B x
  · exact row_four c sc bad (by omega) (G.symm xp) xy yg gr ha.2 hb.2 (Ne.symm ne) ax bx' bp f one ha.1 hb.1
  have lx : l ≠ x := fun i => by have := t.2.2; rw [i] at this; omega
  have bl : 2 ≤ B l := by have := t.2; omega
  by_cases lp : l = p
  · subst lp
    exact row_self c sc bad (by omega) (G.symm xp) xy yg gr ly ha.2 hb.2 (Ne.symm ne) ax bx' bp bx one ha.1 hb.1
  · exact row_three c sc bad (by omega) (G.symm xp) xy yg gr ly lx lp bp bx one bl

end Cut
#print axioms Cut.far_one
#print axioms Cut.close_nine
