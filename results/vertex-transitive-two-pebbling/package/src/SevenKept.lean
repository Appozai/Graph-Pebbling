import SevenLeafOne

/-! # Seven donor pairs, with the receiver layer kept
    In a loss with surplus one every donor pile has an even neighbour (`fill_needed`). This is not a property of the donor
    layer alone, and the one-layer leaf forgets it. Together with `one_spare`: a loss with exactly seven donor pairs has
    price equal to the order. So `Wide` only has to be shown for eight or more donor pairs, or for seven with `p = n`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- One layer: surplus one, seven pairs, at most five even sites, and a pile next to an even site give two wins. -/
theorem seven_spare (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {C : Board V} {x y : V} (root : C r = 0)
    (s1 : oddCount G C + pairSum G C = piRooted G c r 1 + 1) (seven : pairSum G C = 7) (few : evenCount G C ≤ 5)
    (px : 2 ≤ C x) (a : G.adj x y) (ey : C y % 2 = 0) : Delivers G C r 2 := by
  have up := (piRooted_spec G c r 1).1
  have e := mass_eq_two_pairSum_add_odd G C
  apply Classical.byContradiction
  intro no
  exact no (one_spare k d seven root (fun L le => up L (by omega)) (costly_of_big up (by omega) no) few
    (fun ff => by have := ff.2 x y px a; omega))

/-- **Seven donor pairs force `p = n`.** Any surplus, any number of receiver pairs. -/
theorem seven_order (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (seven : pairSum G B = 7)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) : piRooted G c r 1 = G.order := by
  have up := (piRooted_spec G c r 1).1
  have n := piRooted_ge_order G c r
  have gap := gap_pos up bad big
  have hi := prism_loss_lean c d big bad (by omega)
  have ev := evenCount_add_oddCount G B
  have e := mass_eq_two_pairSum_add_odd G B
  have root := B_root_zero up big bad
  have no : ¬ Delivers G B r 2 := fun q => bad (solves1 q)
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,px⟩ : ∃ x, 2 ≤ B x := by
    apply Classical.byContradiction
    intro h
    have : pairSum G B = 0 := total_zero_of_all_zero (fun v _ => by
      have : ¬ 2 ≤ B v := fun q => h ⟨v,q⟩
      show B v / 2 = 0
      omega)
    omega
  by_cases s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1
  · obtain ⟨y,a,ey⟩ := fill_needed up bad (by omega) px
    exact no (seven_spare c d k root s1 seven (by omega) px a ey)
  -- surplus two: spend one pebble so that a pile is next to an even site
  have spend : ∀ z, B z % 2 = 1 → (∃ y, G.adj x y ∧ less B z 1 y % 2 = 0) → 2 ≤ less B z 1 x → False := by
    intro z oz ⟨y,a,ey⟩ px'
    have p1 := pair_less_odd (G := G) oz
    have m1 := mass_less (G := G) (X := B) (x := z) (by omega)
    have e1 := mass_eq_two_pairSum_add_odd G (less B z 1)
    have v1 := evenCount_add_oddCount G (less B z 1)
    have r1 : less B z 1 r = 0 := by have := less_le (C := B) (x := z) (k := 1) r; omega
    exact no (delivers_mono (G := G) less_le
      (seven_spare c d k r1 (by omega) (by omega) (by omega) px' a ey))
  have heavy : mass G B < 2 * piRooted G c r 1 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨W,le,m⟩ := trim_board G B (piRooted G c r 1) (by omega)
    have := light up le (up W (by omega)) no
    omega
  have xr : x ≠ r := fun q => by rw [q] at px; omega
  obtain ⟨y,a⟩ : ∃ y, G.adj x y := by
    obtain ⟨l,_,w⟩ := d x
    cases w with
    | refl => exact absurd rfl xr
    | step a _ => exact ⟨_,a⟩
  have xy : x ≠ y := fun q => G.irrefl x (by rw [← q] at a; exact a)
  by_cases oy : B y % 2 = 1
  · refine spend y oy ⟨y,a,?_⟩ ?_
    · simp only [less,if_true]; omega
    · simp only [less,if_neg xy]; exact px
  by_cases ox : B x % 2 = 1
  · refine spend x ox ⟨y,a,?_⟩ ?_
    · simp only [less,if_neg (Ne.symm xy)]; omega
    · simp only [less,if_true]; omega
  obtain ⟨z,oz⟩ : ∃ z, B z % 2 = 1 := by
    apply Classical.byContradiction
    intro h
    have none : oddCount G B = 0 := by
      show (G.verts.filter (fun v => decide (B v % 2 = 1))).length = 0
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro v _ q
      exact h ⟨v,of_decide_eq_true q⟩
    omega
  refine spend z oz ⟨y,a,?_⟩ ?_
  · have : y ≠ z := fun q => oy (by rw [q]; exact oz)
    simp only [less,if_neg this]; omega
  · have : x ≠ z := fun q => ox (by rw [q]; exact oz)
    simp only [less,if_neg this]; exact px

/-- The leaf has at least five even sites. -/
theorem leaf_high {C : Board V} (k : IsKConnected G 2) (d : Within G r) (seven : pairSum G C = 7) (root : C r = 0)
    (all : Priced G r C) (co : Costly G r C) (few : evenCount G C ≤ 4) : Delivers G C r 2 := by
  by_cases ff : FillFree G C
  · have F := Filled.start root co
    obtain ⟨q,H⟩ := F.shape ff d
    have a := (F.doors H).1
    have b := even_empty (G := G) root ff.1
    exact absurd a (by omega)
  · exact one_spare k d seven root all co (by omega) ff

/-- **Many pairs against few even sites, any number of pairs.** If a board has seven or more pairs, at least three more
    than even sites (the root counts), and cannot put two pebbles on the root, then some board of at least
    `odd + pairs - 1` pebbles cannot put one there. The descent keeps `pairs - even sites`. -/
theorem law_high (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {C : Board V} (f : 7 ≤ pairSum G C)
    (many : evenCount G C + 3 ≤ pairSum G C) (no : ¬ Delivers G C r 2) :
    ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1 := by
  have main : ∀ m, ∀ (G : Graph V), Connected G → Within G r → IsKConnected G 2 →
      ∀ C : Board V, pairSum G C = m → 7 ≤ m → evenCount G C + 3 ≤ m → ¬ Delivers G C r 2 →
        ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro G c d k C f big many no
      apply Classical.byContradiction
      intro none
      obtain ⟨H,x,sat⟩ := exists_edgeMaximal (fun H => Delivers H C r 2) G no
      have cH := x.connected c
      have dH := x.within d
      have kH := x.kConnected k
      have fH : pairSum H C = m := (x.pairSum C).trans f
      have oH := x.oddCount C
      have nH : H.order = G.order := x.order
      have evG := evenCount_add_oddCount G C
      have evH := evenCount_add_oddCount H C
      have all : ∀ L : Board V, oddCount H C + pairSum H C ≤ mass H L + 1 → Solves H L r := by
        intro L le
        apply Classical.byContradiction
        intro bad
        rw [x.mass L] at le
        exact none ⟨L,fun w => bad (x.solves w),by omega⟩
      have up : HasRootedUpper H r 1 (oddCount H C + pairSum H C - 1) := by
        intro L le
        exact all L (by omega)
      have e := mass_eq_two_pairSum_add_odd H C
      have cost : ∀ W, leBoard W C → Solves H W r → pairSum H C + 2 ≤ mass H W := by
        intro W le win
        have := light up le win sat.1
        omega
      have co : Costly H r C := fun W le win => by have := cost W le win; omega
      have root := costly_root co
      by_cases seven : m = 7
      · exact sat.1 (leaf_high kH dH (by omega) root all co (by omega))
      have less_f : ∀ D : Board V, ¬ Delivers H D r 2 → pairSum H D + 1 = pairSum H C →
          oddCount H D + pairSum H D = oddCount H C + pairSum H C → False := by
        intro D nD a b
        have ev := evenCount_add_oddCount H D
        obtain ⟨L,bad,l⟩ := ih (pairSum H D) (by omega) H cH dH kH D rfl (by omega) (by omega) nD
        exact bad (all L (by omega))
      have odd : ∀ v, C v = 0 ∨ C v % 2 = 1 := by
        intro v
        apply Classical.byContradiction
        intro z
        have a := pair_less_even (G := H) (C := C) (x := v) (by omega) (by omega)
        have b := mass_less (G := H) (X := C) (x := v) (by omega)
        have t := mass_eq_two_pairSum_add_odd H (less C v 1)
        exact less_f (less C v 1) (fun h => sat.1 (delivers_mono H less_le h)) a (by omega)
      have ff : ∀ u v, 2 ≤ C u → H.adj u v → C v % 2 = 1 := by
        intro u v p a
        apply Classical.byContradiction
        intro z
        obtain ⟨E,w,g,o⟩ := fill_one a p (by omega)
        exact less_f E (fails_after w sat.1) g (by omega)
      obtain ⟨lo,hi⟩ := pairs_band cH dH (by omega) all sat.1
      exact leafSeparate V H r cH dH kH C (by omega) root all cost ⟨odd,ff⟩ (pile_shape dH co ⟨odd,ff⟩) lo hi
        (many_full dH all root cost ⟨odd,ff⟩ sat.1 (by omega)) sat
  exact main _ G c d k C rfl f many no

/-- **Surplus and price together.** Every prism loss of the range of `Wide` has `(p - n) + s ≤ 2`. -/
theorem loss_slack (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (wide : 8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1))
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) : oddCount G B + pairSum G B ≤ G.order + 2 := by
  have up := (piRooted_spec G c r 1).1
  have n := piRooted_ge_order G c r
  have gap := gap_pos up bad big
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have e' := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  have h := halves_mono (G := G) le
  have no := drop_fails bad
  have ev := evenCount_add_oddCount G (addBoard B (halfFloor A))
  apply Classical.byContradiction
  intro far
  by_cases f : 7 ≤ pairSum G (addBoard B (halfFloor A))
  · obtain ⟨L,lose,l⟩ := law_high c d k f (by omega) no
    exact lose (up L (by omega))
  · obtain ⟨E,j,w,g,o,ff⟩ := fill (G := G) (addBoard B (halfFloor A))
    have noE := fails_after w no
    have evE := evens_ge_three (C := E) c d k (by omega) noE
    have sE := evenCount_add_oddCount G E
    have t := fill_free_pairs c d
      (s := oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) - piRooted G c r 1)
      ff (by omega) (by omega) noE
    omega

/-- Intermediate branch predicate: `Wide` with both restrictions: `(p - n) + s ≤ 2`, and exactly seven donor pairs only with `p = n`. -/
def WideRest : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
      piRooted G c r 1 + 1 ≤ oddCount G B + pairSum G B →
      8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) →
      oddCount G B + pairSum G B ≤ G.order + 2 →
      (pairSum G B = 7 → piRooted G c r 1 = G.order) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem wide_iff_rest : Wide ↔ WideRest :=
  ⟨fun h V _ G c r d k below A B big a b e _ => h V G c r d k below A B big a b
      (by have := piRooted_ge_order G c r; omega),
   fun h V _ G c r d k below A B big a b _ sat =>
    h V G c r d k below A B big a b (loss_slack c d k big b sat.1)
      (fun seven => seven_order c d k big seven sat.1) sat⟩

/-- The exact gap, with these cases taken out. -/
theorem goal_iff_wideRest_and_coreSix : Goal ↔ WideRest ∧ CoreSix :=
  goal_iff_wide_and_coreSix.trans (and_congr wide_iff_rest Iff.rfl)
end Seven
#print axioms Seven.seven_order
#print axioms Seven.law_high
#print axioms Seven.loss_slack
#print axioms Seven.goal_iff_wideRest_and_coreSix
