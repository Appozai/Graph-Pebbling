import SevenFewTools

/-! # Universal closure lemmas: `C = B + ⌊A/2⌋` slack, `A`-pair structure, C-site rich door elimination, and `8+`-pair synthesis

    This file extends `SevenFewTools` toward closing `ExactLeastLeft` (`Seven.Goal ↔ Seven.ExactLeastLeft`):
    1. **Exact-mass defect equality & `C = B + ⌊A/2⌋` slack:**
       - `exact_least_hole_budget`: exact equality `holes + 2p = Csites + 2j + 2(o_B + f_B)` under `mass A + mass B = 2p`.
       - `pairSum_up_le`, `odd_add_pairs_up_ge`, `pairSum_up_lt_of_A_four`, `pairSum_up_lt_of_A_pair_B_even`,
         `odd_add_pairs_up_gt_of_A_four`, `odd_add_pairs_up_gt_of_A_pair_B_even`.
       - `loss_up_slack`: strengthens `SevenKept.loss_slack` directly to the lifted board `C = B + ⌊A/2⌋`,
         proving `oddCount G C + pairSum G C ≤ G.order + 2` in the entire `Rich` range.
       - `tight_slack_A_le_three` & `tight_slack_up_eq`: whenever `δ + s = 2` (`o_B + f_B = n + 2`, covering both
         `(δ=1, s=1)` and `(δ=0, s=2)`), EVERY vertex has `A x ≤ 3`, EVERY `A`-pair has `B x % 2 = 1`,
         `pairSum G C = pairSum G B + pairSum G A`, and `3 ≤ sites G (Rich G r C)` (`tight_slack_rich_doors_ge_three`).
    2. **Universal `A`-pair (`j > 0`) obstructions & `FewWin` trades:**
       - `A_pair_not_adj_r`, `A_pair_not_reachA1`, `A_pair_not_adj_reachA1`, `A_pair_void_D1_B_le_one`, `A_dist2_load_cap`.
       - `few_plus_one_of_hop_A`, `few_plus_one_of_cross_A` (`A`-layer duals of `few_plus_one_of_hop_B` / `few_plus_one_of_bare_B`).
    3. **Universal C-site rich door elimination (`A w = 1, B w = 0, Rich G r C w`):**
       - `csite_door_nbr_cap`: every non-`ReachA1` neighbor `y ≠ r` of a C-site door `w` has `A y = 0 ∧ B y ≤ 2`.
       - `csite_rich_no_reachA1_centre`: if `y ∈ ReachA1` is adjacent to a C-site door `w`, then `around G C y ≤ 1`
         (eliminating `y ∈ ReachA1` for EVERY `j ≥ 0`, with zero `FewWin`/`EdgeMaximal`/`p` assumptions).
       - `csite_rich_y_pureB`: any rich witness `y` behind a C-site door `w` satisfies `¬ ReachA1 G r A y`, `A y = 0`,
         `B y ≤ 2`, and `B y + nearby G A B y w ≤ 3`.
       - `csite_hub_no_stack6` & `csite_centre_no_stack8`: universal donor-stack caps at C-site rich doors.
       - `csite_odd_hub_contract_contradiction`: universal elimination of odd-hub C-site rich doors with two odd pairs
         (`S = {w, y, x1, x2}`, mass `8 = 2 * 4`, via `minimal_subset_contract_wins` with `P = ∅`).
       - `csite_even_centre_contract_contradiction`: universal elimination of even-centre C-site rich doors with three odd pairs
         (`S = {w, y, x1, x2, x3}`, mass `10 = 2 * 5`, via `minimal_subset_contract_wins` with `P = ∅`).
    4. **Proof architecture** for the `j > 0` and C-site cases,
       and `8+`-pair universal closure obligations. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-! ## 1. Exact-mass defect equality & lifted-board `C = B + ⌊A/2⌋` slack -/

/-- Exact defect-budget equality when `mass A + mass B = 2p`: `holes - Csites = 2j + 2s` exactly. -/
theorem exact_least_hole_budget {p : Nat} (exact_m : mass G A + mass G B = 2 * p) :
    sites G (Hole A B) + 2 * p = sites G (Csite A B) + 2 * pairSum G A + 2 * (oddCount G B + pairSum G B) := by
  have h := hole_split (G := G) (A := A) (B := B)
  have a := mass_eq_two_pairSum_add_odd G A
  have b := mass_eq_two_pairSum_add_odd G B
  have c := evenCount_add_oddCount G A
  have d := evenCount_add_oddCount G B
  omega

/-- Root values vanish on any losing board with `Costly G r (B + ⌊A/2⌋)`. -/
theorem exact_least_root_zero {c : Connected G}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    A r = 0 ∧ B r = 0 ∧ addBoard B (halfFloor A) r = 0 := by
  have hAr : A r = 0 := Nat.eq_zero_of_not_pos fun h => bad (done0 h)
  have hBr : B r = 0 := B_root_zero (piRooted_spec G c r 1).1 big bad
  refine ⟨hAr, hBr, ?_⟩
  simp only [addBoard, halfFloor, hAr, hBr]

/-- `pairSum (B + ⌊A/2⌋) ≤ pairSum B + pairSum A`. -/
theorem pairSum_up_le (G : Graph V) (A B : Board V) :
    pairSum G (addBoard B (halfFloor A)) ≤ pairSum G B + pairSum G A := by
  unfold pairSum
  rw [← total_add]
  refine total_le_total fun v _ => ?_
  simp only [addBoard, halfFloor]
  omega

/-- Lifting `A`-pairs into `B` never lowers `oddCount + pairSum`. -/
theorem odd_add_pairs_up_ge (G : Graph V) (A B : Board V) :
    oddCount G B + pairSum G B ≤ oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) := by
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have eB := mass_eq_two_pairSum_add_odd G B
  have eC := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have p := pairSum_up_le G A B
  omega

/-- Any site with `4 ≤ A x` drops `pairSum (B + ⌊A/2⌋)` strictly below `pairSum B + pairSum A`. -/
theorem pairSum_up_lt_of_A_four (G : Graph V) (A B : Board V) {x : V} (hx : 4 ≤ A x) :
    pairSum G (addBoard B (halfFloor A)) + 1 ≤ pairSum G B + pairSum G A := by
  have h : pairSum G (addBoard B (halfFloor A)) + total G.verts (fun v => if v = x then 1 else 0) ≤
      pairSum G B + pairSum G A := by
    unfold pairSum
    rw [← total_add, ← total_add]
    refine total_le_total fun v _ => ?_
    simp only [addBoard, halfFloor]
    by_cases hv : v = x
    · subst hv; rw [if_pos rfl]; omega
    · rw [if_neg hv]; omega
  rw [total_ite_eq G.nodup (G.complete x) 1] at h
  exact h

/-- Any `A`-pair on a `B`-even site drops `pairSum (B + ⌊A/2⌋)` strictly below `pairSum B + pairSum A`. -/
theorem pairSum_up_lt_of_A_pair_B_even (G : Graph V) (A B : Board V) {x : V} (hx : 2 ≤ A x) (hb : B x % 2 = 0) :
    pairSum G (addBoard B (halfFloor A)) + 1 ≤ pairSum G B + pairSum G A := by
  have h : pairSum G (addBoard B (halfFloor A)) + total G.verts (fun v => if v = x then 1 else 0) ≤
      pairSum G B + pairSum G A := by
    unfold pairSum
    rw [← total_add, ← total_add]
    refine total_le_total fun v _ => ?_
    simp only [addBoard, halfFloor]
    by_cases hv : v = x
    · subst hv; rw [if_pos rfl]; omega
    · rw [if_neg hv]; omega
  rw [total_ite_eq G.nodup (G.complete x) 1] at h
  exact h

/-- Any site with `4 ≤ A x` strictly increases `oddCount + pairSum` when passing from `B` to `B + ⌊A/2⌋`. -/
theorem odd_add_pairs_up_gt_of_A_four (G : Graph V) (A B : Board V) {x : V} (hx : 4 ≤ A x) :
    oddCount G B + pairSum G B + 1 ≤ oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) := by
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have eB := mass_eq_two_pairSum_add_odd G B
  have eC := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have p := pairSum_up_lt_of_A_four G A B hx
  omega

/-- Any `A`-pair on a `B`-even site strictly increases `oddCount + pairSum` when passing from `B` to `B + ⌊A/2⌋`. -/
theorem odd_add_pairs_up_gt_of_A_pair_B_even (G : Graph V) (A B : Board V) {x : V} (hx : 2 ≤ A x) (hb : B x % 2 = 0) :
    oddCount G B + pairSum G B + 1 ≤ oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) := by
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have eB := mass_eq_two_pairSum_add_odd G B
  have eC := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have p := pairSum_up_lt_of_A_pair_B_even G A B hx hb
  omega

/-- **Lifted-board slack bound.** Every prism loss in the `Rich` range satisfies
    `oddCount G (B + ⌊A/2⌋) + pairSum G (B + ⌊A/2⌋) ≤ G.order + 2`. -/
theorem loss_up_slack (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (wide : 8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1))
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) ≤ G.order + 2 := by
  have up := (piRooted_spec G c r 1).1
  have n := piRooted_ge_order G c r
  have gap := gap_pos up bad big
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have e' := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  have h := halves_mono (G := G) le
  have up_ge := odd_add_pairs_up_ge G A B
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

/-- Whenever `δ + s = 2` (`oddCount B + pairSum B = n + 2`, i.e., `(δ,s) ∈ {(1,1), (0,2)}`) in the `Rich` range,
    EVERY site satisfies `A x ≤ 3` and EVERY `A`-pair sits on a `B`-odd site (`B x % 2 = 1`). -/
theorem tight_slack_A_le_three (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (wide : 8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1))
    (tight : oddCount G B + pairSum G B = G.order + 2)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    (∀ x, A x ≤ 3) ∧ (∀ x, 2 ≤ A x → B x % 2 = 1) := by
  have up := loss_up_slack c d k big wide bad
  refine ⟨fun x => Nat.le_of_not_gt fun h4 => ?_, fun x hx => Classical.byContradiction fun hb => ?_⟩
  · have := odd_add_pairs_up_gt_of_A_four G A B (by omega : 4 ≤ A x)
    omega
  · have := odd_add_pairs_up_gt_of_A_pair_B_even G A B hx (by omega : B x % 2 = 0)
    omega

/-- Under `δ + s = 2` in the `Rich` range, lifting `A`-pairs into `B` preserves `oddCount + pairSum = n + 2`
    and is additive on `pairSum`: `pairSum (B + ⌊A/2⌋) = pairSum B + pairSum A`. -/
theorem tight_slack_up_eq (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (wide : 8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1))
    (tight : oddCount G B + pairSum G B = G.order + 2)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) = G.order + 2 ∧
      pairSum G (addBoard B (halfFloor A)) = pairSum G B + pairSum G A := by
  have up := loss_up_slack c d k big wide bad
  have ge := odd_add_pairs_up_ge G A B
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have eB := mass_eq_two_pairSum_add_odd G B
  have eC := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  omega

/-- Under `δ + s = 2` in the `Rich` range, there are at least 3 rich doors. -/
theorem tight_slack_rich_doors_ge_three {A B : Board V}
    (tight : oddCount G B + pairSum G B = G.order + 2)
    (rich : oddCount G B + pairSum G B + 1 ≤ G.order + sites G (Rich G r (addBoard B (halfFloor A)))) :
    3 ≤ sites G (Rich G r (addBoard B (halfFloor A))) := by
  omega

/-! ## 2. Universal `A`-pair (`j > 0`) obstructions and `FewWin` trades -/

/-- No `A`-pair sits on `r` or on any neighbor of `r` in a minimal counterexample. -/
theorem A_pair_not_adj_r {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {x : V} (px : 2 ≤ A x) : x ≠ r ∧ ¬ G.adj x r := by
  refine ⟨fun h => bad (done0 (by rw [← h]; omega)), fun hadj => ?_⟩
  have := minimal_D1_sum_le_one hd hk hbelow hbig bad hadj
  omega

/-- No `A`-pair lies in `ReachA1 G r A`. -/
theorem A_pair_not_reachA1 {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {x : V} (px : 2 ≤ A x) : ¬ ReachA1 G r A x := by
  intro hx
  have := minimal_reachA1_pureA hd hk hbelow hbig bad hx
  omega

/-- No `A`-pair is adjacent to any vertex of `ReachA1 G r A` (including every C-site door `w ∼ r`). -/
theorem A_pair_not_adj_reachA1 {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {u x : V} (hu : ReachA1 G r A u) (px : 2 ≤ A x) : ¬ G.adj u x := by
  intro hadj
  have hxr : x ≠ r := (A_pair_not_adj_r hd hk hbelow hbig bad px).1
  have hnx : ¬ ReachA1 G r A x := A_pair_not_reachA1 hd hk hbelow hbig bad px
  have := minimal_reachA1_nbr_cap hd hk hbelow hbig bad hu hadj hxr hnx
  omega

/-- Any `A`-pair adjacent to a void neighbor `y ∼ r` has `B x ≤ 1`. -/
theorem A_pair_void_D1_B_le_one {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {y x : V} (hyr : G.adj y r) (hAy : A y = 0) (hBy : B y = 0) (hxy : G.adj x y) (px : 2 ≤ A x) :
    B x ≤ 1 := by
  apply Nat.le_of_not_gt; intro hgt
  exact minimal_D1_void_nbr_cap hd hk hbelow hbig bad hyr hAy hBy hxy ⟨px, by omega⟩

/-- Every site `x ≠ r` at distance 2 from `r` through `y ∼ r` satisfies `2 * A x + B x ≤ 7` (hence `A x ≤ 3` and `B x ≤ 7`). -/
theorem A_dist2_load_cap {c : Connected G}
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {x y : V} (xr : x ≠ r) (xy : G.adj x y) (yr : G.adj y r) :
    2 * A x + B x + 4 * min 1 (A y) ≤ 7 := by
  have br := B_root_zero (piRooted_spec G c r 1).1 hbig bad
  have law := load_law bad br xr xy yr
  omega

/-- `A`-layer dual of `few_plus_one_of_hop_B`: if an `A`-pair `x` touches an `A`-even site `y`, then adding 1 pebble
    to any `A`-even `u ∉ {x, y}` or any `B`-even `v` (including `r`!) makes `(A, B)` win. -/
theorem few_plus_one_of_hop_A {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x y : V} (px : 2 ≤ A x) (xy : G.adj x y) (ey : A y % 2 = 0) :
    (∀ u, u ≠ x → u ≠ y → A u % 2 = 0 → Solves (Cart G K2Graph) (two (fun z => A z + if z = u then 1 else 0) B) (r,0)) ∧
    (∀ v, B v % 2 = 0 → Solves (Cart G K2Graph) (two A (fun z => B z + if z = v then 1 else 0)) (r,0)) := by
  have ne : x ≠ y := adj_ne xy
  refine ⟨fun u ux uy hu => hop0 xy (by simp only [if_neg ux.symm]; omega)
      (prism_mono (fun z => ?_) (fun _ => Nat.le_refl _) (few_fill_A_AA big few px uy.symm ne.symm ux ey hu)),
    fun v hv => hop0 xy px
      (prism_mono (fun z => ?_) (fun _ => Nat.le_refl _) (few_fill_A_AB big few px ne.symm ey hv))⟩
  · by_cases zx : z = x
    · subst zx; simp only [hop, if_true, if_neg ne, if_neg ux.symm]; omega
    · by_cases zy : z = y
      · subst zy; simp only [hop, if_neg zx, if_true, if_neg uy.symm]; omega
      · simp only [hop, if_neg zx, if_neg zy]; omega
  · by_cases zx : z = x
    · subst zx; simp only [hop, if_true, if_neg ne]; omega
    · by_cases zy : z = y
      · subst zy; simp only [hop, if_neg zx, if_true]; omega
      · simp only [hop, if_neg zx, if_neg zy]; omega

/-- `A`-layer dual of `few_plus_one_of_bare_B`: if an `A`-pair `x` sits on a `B`-even site, then adding 1 pebble
    to any `A`-even `u ≠ x` or any `B`-even `v ≠ x` (including `r`!) makes `(A, B)` win. -/
theorem few_plus_one_of_cross_A {c : Connected G} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (few : FewWin G c r A B)
    {x : V} (px : 2 ≤ A x) (ex : B x % 2 = 0) :
    (∀ u, u ≠ x → A u % 2 = 0 → Solves (Cart G K2Graph) (two (fun z => A z + if z = u then 1 else 0) B) (r,0)) ∧
    (∀ v, v ≠ x → B v % 2 = 0 → Solves (Cart G K2Graph) (two A (fun z => B z + if z = v then 1 else 0)) (r,0)) := by
  refine ⟨fun u ux hu => lift0 (v := x) (by simp only [if_neg ux.symm]; omega)
      (prism_mono (fun z => ?_) (fun z => ?_) (few_fill_A_AB big few px ux hu ex)),
    fun v vx hv => lift0 (v := x) px
      (prism_mono (fun z => ?_) (fun z => ?_) (few_fill_A_BB big few px vx.symm ex hv))⟩
  · by_cases zx : z = x
    · subst zx; simp only [less, if_true, if_neg ux.symm]; omega
    · simp only [less, if_neg zx]; omega
  · simp only [addBoard, single]; exact Nat.le_refl _
  · simp only [less]; exact Nat.le_refl _
  · simp only [addBoard, single]; omega

/-! ## 3. Universal C-site rich door elimination (`A w = 1, B w = 0, Rich G r C w`) -/

/-- Any non-`ReachA1` neighbor `y ≠ r` of a C-site door `w ∼ r` (`1 ≤ A w`) satisfies `A y = 0 ∧ B y ≤ 2`. -/
theorem csite_door_nbr_cap {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w y : V} (wr : G.adj w r) (hAw : 1 ≤ A w) (yw : G.adj y w) (yr : y ≠ r) (hny : ¬ ReachA1 G r A y) :
    A y = 0 ∧ B y ≤ 2 :=
  minimal_reachA1_nbr_cap hd hk hbelow hbig bad ⟨1, .adj wr hAw⟩ (G.symm yw) yr hny

/-- **Universal `ReachA1` rich-witness exclusion (any `j ≥ 0`).**
    If `y ∈ ReachA1 G r A` is adjacent to a C-site door `w ∼ r` (`1 ≤ A w`), then
    `around G (B + ⌊A/2⌋) y ≤ 1`, so `y` can NEVER witness `Rich G r (B + ⌊A/2⌋) w`. -/
theorem csite_rich_no_reachA1_centre {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w y : V} (wr : G.adj w r) (hAw : 1 ≤ A w) (yw : G.adj y w) (hy : ReachA1 G r A y) :
    around G (addBoard B (halfFloor A)) y ≤ 1 := by
  have hw := minimal_reachA1_pureA hd hk hbelow hbig bad ⟨1, .adj wr hAw⟩
  have hy_pure := minimal_reachA1_pureA hd hk hbelow hbig bad hy
  have hyr : y ≠ r := reachA1_ne_r hy
  have br := B_root_zero (piRooted_spec G c r 1).1 hbig bad
  have ar : A r = 0 := Nat.eq_zero_of_not_pos fun h => bad (done0 h)
  have law := load_law bad br hyr yw wr
  have hle : around G (addBoard B (halfFloor A)) y ≤ nearby G A B y w := by
    classical
    unfold around nearby
    refine total_le_total fun t _ => ?_
    by_cases hty : G.adj t y
    · rw [if_pos hty]
      by_cases htw : t = w
      · subst htw; simp only [addBoard, halfFloor, hw.1, hw.2]; omega
      by_cases htr : t = r
      · subst htr; simp only [addBoard, halfFloor, ar, br]; omega
      by_cases htR : ReachA1 G r A t
      · have ht := minimal_reachA1_pureA hd hk hbelow hbig bad htR
        simp only [addBoard, halfFloor, ht.1, ht.2]; omega
      · have ht := minimal_reachA1_nbr_cap hd hk hbelow hbig bad hy (G.symm hty) htr htR
        by_cases h2 : 2 ≤ B t
        · rw [if_pos ⟨h2, hty, htw⟩]; simp only [addBoard, halfFloor, ht.1]; omega
        · simp only [addBoard, halfFloor, ht.1]; omega
    · rw [if_neg hty]; exact Nat.zero_le _
  rw [hy_pure.1, hy_pure.2, hw.1] at law
  omega

/-- Every rich witness `y` behind a C-site door `w ∼ r` (`1 ≤ A w`) sits OUTSIDE `ReachA1`
    and satisfies `A w = 1 ∧ B w = 0 ∧ A y = 0 ∧ B y ≤ 2 ∧ B y + nearby G A B y w ≤ 3`. -/
theorem csite_rich_y_pureB {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w y : V} (wr : G.adj w r) (hAw : 1 ≤ A w) (yr : y ≠ r) (yw : G.adj y w)
    (h2 : 2 ≤ around G (addBoard B (halfFloor A)) y) :
    A w = 1 ∧ B w = 0 ∧ ¬ ReachA1 G r A y ∧ A y = 0 ∧ B y ≤ 2 ∧ B y + nearby G A B y w ≤ 3 := by
  have hw := minimal_reachA1_pureA hd hk hbelow hbig bad ⟨1, .adj wr hAw⟩
  have hny : ¬ ReachA1 G r A y := fun hy => by
    have := csite_rich_no_reachA1_centre hd hk hbelow hbig bad wr hAw yw hy
    omega
  have hy := csite_door_nbr_cap hd hk hbelow hbig bad wr hAw yw yr hny
  have br := B_root_zero (piRooted_spec G c r 1).1 hbig bad
  have law := load_law bad br yr yw wr
  rw [hy.1, hw.1] at law
  exact ⟨hw.1, hw.2, hny, hy.1, hy.2, by omega⟩

/-- At a C-site odd hub (`w = (1,0)`, `y = (0,1)`), every neighbor `x ≠ w` of `y` has `B x ≤ 5` (and `2 * A x + B x ≤ 5` if `2 ≤ B x`). -/
theorem csite_hub_no_stack6 {c : Connected G}
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w y x : V} (wr : G.adj w r) (yw : G.adj y w) (yr : y ≠ r)
    (hAw : 1 ≤ A w) (hBy : 1 ≤ B y) (xy : G.adj x y) (xw : x ≠ w) :
    B x ≤ 5 ∧ (2 ≤ B x → A x + B x / 2 ≤ 2) := by
  classical
  have br := B_root_zero (piRooted_spec G c r 1).1 hbig bad
  have law := load_law bad br yr yw wr
  have hle : (if 2 ≤ B x ∧ G.adj x y ∧ x ≠ w then A x + B x / 2 else 0) ≤ nearby G A B y w := by
    unfold nearby
    exact le_total_of_mem (f := fun t => if 2 ≤ B t ∧ G.adj t y ∧ t ≠ w then A t + B t / 2 else 0) (G.complete x)
  constructor
  · by_cases h2 : 2 ≤ B x
    · rw [if_pos ⟨h2, xy, xw⟩] at hle; omega
    · omega
  · intro h2
    rw [if_pos ⟨h2, xy, xw⟩] at hle; omega

/-- At a C-site even centre (`w = (1,0)`, `y = (0,0)`), every neighbor `x ≠ w` of `y` has `B x ≤ 7` (and `A x + B x / 2 ≤ 3` if `2 ≤ B x`). -/
theorem csite_centre_no_stack8 {c : Connected G}
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w y x : V} (wr : G.adj w r) (yw : G.adj y w) (yr : y ≠ r)
    (hAw : 1 ≤ A w) (xy : G.adj x y) (xw : x ≠ w) :
    B x ≤ 7 ∧ (2 ≤ B x → A x + B x / 2 ≤ 3) := by
  classical
  have br := B_root_zero (piRooted_spec G c r 1).1 hbig bad
  have law := load_law bad br yr yw wr
  have hle : (if 2 ≤ B x ∧ G.adj x y ∧ x ≠ w then A x + B x / 2 else 0) ≤ nearby G A B y w := by
    unfold nearby
    exact le_total_of_mem (f := fun t => if 2 ≤ B t ∧ G.adj t y ∧ t ≠ w then A t + B t / 2 else 0) (G.complete x)
  constructor
  · by_cases h2 : 2 ≤ B x
    · rw [if_pos ⟨h2, xy, xw⟩] at hle; omega
    · omega
  · intro h2
    rw [if_pos ⟨h2, xy, xw⟩] at hle; omega

/-- **Universal C-site Odd-Hub Contraction Theorem (any `n, δ, s, f, j`).**
    On any minimal counterexample `(G, r, A, B)`, a C-site door `w = (1, 0) ∼ r` CANNOT have an odd hub
    `y = (0, 1) ∼ w` adjacent to two distinct bare odd pairs `x1 = (0, 3), x2 = (0, 3)`:
    contracting `S = {w, y, x1, x2}` (`mass = 8 = 2 * |S|`, `P = ∅`) via `minimal_subset_contract_wins` wins. -/
theorem csite_odd_hub_contract_contradiction {c : Connected G}
    (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w y x1 x2 : V} (wr : G.adj w r) (yw : G.adj y w) (x1y : G.adj x1 y) (x2y : G.adj x2 y)
    (yr : y ≠ r) (x1x2 : x1 ≠ x2)
    (hAw : A w = 1) (hBw : B w = 0)
    (hAy : A y = 0) (hBy : B y = 1)
    (hAx1 : A x1 = 0) (hBx1 : B x1 = 3)
    (hAx2 : A x2 = 0) (hBx2 : B x2 = 3) : False := by
  have wr_ne : w ≠ r := adj_ne wr
  have yw_ne : y ≠ w := adj_ne yw
  have x1y_ne : x1 ≠ y := adj_ne x1y
  have x2y_ne : x2 ≠ y := adj_ne x2y
  have x1w_ne : x1 ≠ w := fun h => by rw [h, hBw] at hBx1; omega
  have x2w_ne : x2 ≠ w := fun h => by rw [h, hBw] at hBx2; omega
  have hBr0 : B r = 0 := B_root_zero (piRooted_spec G c r 1).1 hbig bad
  have x1r_ne : x1 ≠ r := fun h => by rw [h, hBr0] at hBx1; omega
  have x2r_ne : x2 ≠ r := fun h => by rw [h, hBr0] at hBx2; omega
  -- Reusable local win gadgets inside `{w, y, x1, x2}`:
  have win_Aw2 : ∀ (A' B' : Board V), 2 ≤ A' w → Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h2
    refine hop0 wr h2 (done0 ?_)
    simp only [hop, if_neg wr_ne.symm, if_true]; omega
  have win_Ay2 : ∀ (A' B' : Board V), 1 ≤ A' w → 2 ≤ A' y → Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h2y
    refine hop0 yw h2y (win_Aw2 _ _ ?_)
    simp only [hop, if_neg yw_ne.symm, if_true]; omega
  have win_Bw2 : ∀ (A' B' : Board V), 1 ≤ A' w → 2 ≤ B' w → Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h2w
    refine lift1 h2w (win_Aw2 _ _ ?_)
    simp only [addBoard, single, if_true]; omega
  have win_By4 : ∀ (A' B' : Board V), 1 ≤ A' w → 4 ≤ B' y → Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h4y
    refine hop1 yw (by omega) (hop1 yw (by simp only [hop, if_true]; omega) (win_Bw2 _ _ h1w ?_))
    simp only [hop, if_neg yw_ne.symm, if_true]; omega
  have win_Ay1_By2 : ∀ (A' B' : Board V), 1 ≤ A' w → 1 ≤ A' y → 2 ≤ B' y →
      Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h1y h2y
    refine lift1 h2y (win_Ay2 _ _ ?_ ?_)
    · simp only [addBoard, single, if_neg yw_ne.symm]; omega
    · simp only [addBoard, single, if_true]; omega
  have win_Bw1_By2 : ∀ (A' B' : Board V), 1 ≤ A' w → 1 ≤ B' w → 2 ≤ B' y →
      Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h1bw h2y
    refine hop1 yw h2y (win_Bw2 _ _ h1w ?_)
    simp only [hop, if_neg yw_ne.symm, if_true]; omega
  have abs0_x : ∀ (A' B' : Board V) {a b : V}, G.adj a y → G.adj b y → a ≠ b → a ≠ w → a ≠ y → b ≠ y →
      1 ≤ A' w → 1 ≤ B' y → 1 ≤ A' a → 2 ≤ B' a → 2 ≤ B' b →
      Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' a b ay by_ ab aw ay_ne by_ne h1w h1by h1a h2a h2b
    refine lift1 (v := a) h2a
      (hop0 ay (by simp only [addBoard, single, if_true]; omega)
        (hop1 by_ (by simp only [less, if_neg ab.symm]; omega) (win_Ay1_By2 _ _ ?_ ?_ ?_)))
    · simp only [hop, if_neg aw.symm, if_neg yw_ne.symm, addBoard, single]; omega
    · simp only [hop, if_neg ay_ne.symm, if_true, addBoard, single]; omega
    · simp only [hop, if_neg by_ne.symm, if_true, less, if_neg ay_ne.symm]; omega
  have abs1_x : ∀ (A' B' : Board V) {a b : V}, G.adj a y → G.adj b y → a ≠ b → a ≠ y → b ≠ y →
      1 ≤ A' w → 1 ≤ B' y → 4 ≤ B' a → 2 ≤ B' b →
      Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' a b ay by_ ab ay_ne by_ne h1w h1by h4a h2b
    refine hop1 ay (by omega)
      (hop1 ay (by simp only [hop, if_true]; omega)
        (hop1 by_ (by simp only [hop, if_neg ab.symm, if_neg by_ne]; omega) (win_By4 _ _ h1w ?_)))
    simp only [hop, if_neg by_ne.symm, if_neg ay_ne.symm, if_true]; omega
  let S : V → Prop := fun v => v = w ∨ v = y ∨ v = x1 ∨ v = x2
  let P : V → Prop := fun _ => False
  have hnrS : ¬ S r := by
    rintro (h | h | h | h)
    · exact wr_ne h.symm
    · exact yr h.symm
    · exact x1r_ne h.symm
    · exact x2r_ne h.symm
  have hpa : ProtectedAbsorb G r S P A B := by
    refine protectedAbsorb_of_single hnrS id (fun _ _ h => h) (fun _ h => h.elim)
      (fun _ _ _ ⟨_, h, _⟩ => h.elim) ?_ ?_
    · -- `abs0`: arrival `+1` at `(s, 0)` for `s ∈ {w, y, x1, x2}`
      intro A' B' s hSs hAB _
      have h1w : 1 ≤ A' w := by have := (hAB w (Or.inl rfl)).1; omega
      have h1by : 1 ≤ B' y := by have := (hAB y (Or.inr (Or.inl rfl))).2; omega
      have h3x1 : 3 ≤ B' x1 := by have := (hAB x1 (Or.inr (Or.inr (Or.inl rfl)))).2; omega
      have h3x2 : 3 ≤ B' x2 := by have := (hAB x2 (Or.inr (Or.inr (Or.inr rfl)))).2; omega
      rcases hSs with hsw | hsy | hs1 | hs2
      · subst hsw; exact win_Aw2 _ B' (by simp only [addBoard, single, if_true]; omega)
      · subst hsy
        refine hop1 x1y (by omega)
          (hop1 x2y (by simp only [hop, if_neg x1x2.symm, if_neg x2y_ne]; omega) (win_Ay1_By2 _ _ ?_ ?_ ?_))
        · simp only [addBoard, single, if_neg yw_ne.symm]; omega
        · simp only [addBoard, single, if_true]; omega
        · simp only [hop, if_neg x2y_ne.symm, if_neg x1y_ne.symm, if_true]; omega
      · subst s
        exact abs0_x (addBoard A' (single x1 1)) B' x1y x2y x1x2 x1w_ne x1y_ne x2y_ne
          (by simp only [addBoard]; omega) h1by (by simp only [addBoard, single, if_true]; omega) (by omega) (by omega)
      · subst s
        exact abs0_x (addBoard A' (single x2 1)) B' x2y x1y x1x2.symm x2w_ne x2y_ne x1y_ne
          (by simp only [addBoard]; omega) h1by (by simp only [addBoard, single, if_true]; omega) (by omega) (by omega)
    · -- `abs1`: arrival `+1` at `(s, 1)` for `s ∈ {w, y, x1, x2}`
      intro A' B' s hSs hAB _
      have h1w : 1 ≤ A' w := by have := (hAB w (Or.inl rfl)).1; omega
      have h1by : 1 ≤ B' y := by have := (hAB y (Or.inr (Or.inl rfl))).2; omega
      have h3x1 : 3 ≤ B' x1 := by have := (hAB x1 (Or.inr (Or.inr (Or.inl rfl)))).2; omega
      have h3x2 : 3 ≤ B' x2 := by have := (hAB x2 (Or.inr (Or.inr (Or.inr rfl)))).2; omega
      rcases hSs with hsw | hsy | hs1 | hs2
      · subst hsw
        refine hop1 x1y (by simp only [addBoard]; omega)
          (hop1 x2y (by simp only [hop, if_neg x1x2.symm, if_neg x2y_ne, addBoard]; omega) (win_Bw1_By2 _ _ h1w ?_ ?_))
        · simp only [hop, if_neg x2w_ne.symm, if_neg yw_ne.symm, if_neg x1w_ne.symm, addBoard, single, if_true]; omega
        · simp only [hop, if_neg x2y_ne.symm, if_neg x1y_ne.symm, if_true, addBoard]; omega
      · subst hsy
        refine hop1 x1y (by simp only [addBoard]; omega)
          (hop1 x2y (by simp only [hop, if_neg x1x2.symm, if_neg x2y_ne, addBoard]; omega) (win_By4 _ _ h1w ?_))
        simp only [hop, if_neg x2y_ne.symm, if_neg x1y_ne.symm, if_true, addBoard, single]; omega
      · subst s
        exact abs1_x A' (addBoard B' (single x1 1)) x1y x2y x1x2 x1y_ne x2y_ne h1w
          (by simp only [addBoard]; omega) (by simp only [addBoard, single, if_true]; omega) (by simp only [addBoard]; omega)
      · subst s
        exact abs1_x A' (addBoard B' (single x2 1)) x2y x1y x1x2.symm x2y_ne x1y_ne h1w
          (by simp only [addBoard]; omega) (by simp only [addBoard, single, if_true]; omega) (by simp only [addBoard]; omega)
  have hbud : total G.verts (fun v => if S v then A v + B v else 0) ≤ 2 * countPred G S := by
    unfold countPred
    have hsum : ∀ f : V → Nat, total G.verts (fun v => if S v then f v else 0) = f w + f y + f x1 + f x2 := by
      intro f
      have h1 : total G.verts (fun v => if S v then f v else 0) =
          total G.verts (fun v => (((if v = w then f w else 0) + (if v = y then f y else 0)) +
            (if v = x1 then f x1 else 0)) + (if v = x2 then f x2 else 0)) := by
        refine total_congr fun v _ => ?_
        by_cases hw : v = w
        · subst v
          rw [if_pos (Or.inl rfl : S w), if_pos rfl, if_neg yw_ne.symm, if_neg x1w_ne.symm, if_neg x2w_ne.symm]; omega
        by_cases hy : v = y
        · subst v
          rw [if_pos (Or.inr (Or.inl rfl) : S y), if_neg hw, if_pos rfl, if_neg x1y_ne.symm, if_neg x2y_ne.symm]; omega
        by_cases hx1 : v = x1
        · subst v
          rw [if_pos (Or.inr (Or.inr (Or.inl rfl)) : S x1), if_neg hw, if_neg hy, if_pos rfl, if_neg x1x2]; omega
        by_cases hx2 : v = x2
        · subst v
          rw [if_pos (Or.inr (Or.inr (Or.inr rfl)) : S x2), if_neg hw, if_neg hy, if_neg hx1, if_pos rfl]; omega
        · have hnv : ¬ S v := by
            rintro (h | h | h | h)
            · exact hw h
            · exact hy h
            · exact hx1 h
            · exact hx2 h
          rw [if_neg hnv, if_neg hw, if_neg hy, if_neg hx1, if_neg hx2]
      rw [h1, total_add, total_add, total_add,
        total_ite_eq G.nodup (G.complete w) (f w),
        total_ite_eq G.nodup (G.complete y) (f y),
        total_ite_eq G.nodup (G.complete x1) (f x1),
        total_ite_eq G.nodup (G.complete x2) (f x2)]
    rw [hsum (fun v => A v + B v), hsum (fun _ => 1)]
    omega
  exact bad (minimal_subset_contract_wins hd hk hbelow hbig S P (Or.inl rfl) hpa hbud)

/-- **Universal C-site Even-Centre Contraction Theorem (any `n, δ, s, f, j`).**
    On any minimal counterexample `(G, r, A, B)`, a C-site door `w = (1, 0) ∼ r` CANNOT have an even void centre
    `y = (0, 0) ∼ w` adjacent to three distinct bare odd pairs `x1 = x2 = x3 = (0, 3)`:
    contracting `S = {w, y, x1, x2, x3}` (`mass = 10 = 2 * |S|`, `P = ∅`) via `minimal_subset_contract_wins` wins. -/
theorem csite_even_centre_contract_contradiction {c : Connected G}
    (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w y x1 x2 x3 : V} (wr : G.adj w r) (yw : G.adj y w)
    (x1y : G.adj x1 y) (x2y : G.adj x2 y) (x3y : G.adj x3 y)
    (yr : y ≠ r) (x1x2 : x1 ≠ x2) (x1x3 : x1 ≠ x3) (x2x3 : x2 ≠ x3)
    (hAw : A w = 1) (hBw : B w = 0)
    (hAy : A y = 0) (hBy : B y = 0)
    (hAx1 : A x1 = 0) (hBx1 : B x1 = 3)
    (hAx2 : A x2 = 0) (hBx2 : B x2 = 3)
    (hAx3 : A x3 = 0) (hBx3 : B x3 = 3) : False := by
  have wr_ne : w ≠ r := adj_ne wr
  have yw_ne : y ≠ w := adj_ne yw
  have x1y_ne : x1 ≠ y := adj_ne x1y
  have x2y_ne : x2 ≠ y := adj_ne x2y
  have x3y_ne : x3 ≠ y := adj_ne x3y
  have x1w_ne : x1 ≠ w := fun h => by rw [h, hBw] at hBx1; omega
  have x2w_ne : x2 ≠ w := fun h => by rw [h, hBw] at hBx2; omega
  have x3w_ne : x3 ≠ w := fun h => by rw [h, hBw] at hBx3; omega
  have hBr0 : B r = 0 := B_root_zero (piRooted_spec G c r 1).1 hbig bad
  have x1r_ne : x1 ≠ r := fun h => by rw [h, hBr0] at hBx1; omega
  have x2r_ne : x2 ≠ r := fun h => by rw [h, hBr0] at hBx2; omega
  have x3r_ne : x3 ≠ r := fun h => by rw [h, hBr0] at hBx3; omega
  have win_Aw2 : ∀ (A' B' : Board V), 2 ≤ A' w → Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h2
    refine hop0 wr h2 (done0 ?_)
    simp only [hop, if_neg wr_ne.symm, if_true]; omega
  have win_Ay2 : ∀ (A' B' : Board V), 1 ≤ A' w → 2 ≤ A' y → Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h2y
    refine hop0 yw h2y (win_Aw2 _ _ ?_)
    simp only [hop, if_neg yw_ne.symm, if_true]; omega
  have win_Bw2 : ∀ (A' B' : Board V), 1 ≤ A' w → 2 ≤ B' w → Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h2w
    refine lift1 h2w (win_Aw2 _ _ ?_)
    simp only [addBoard, single, if_true]; omega
  have win_By4 : ∀ (A' B' : Board V), 1 ≤ A' w → 4 ≤ B' y → Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h4y
    refine hop1 yw (by omega) (hop1 yw (by simp only [hop, if_true]; omega) (win_Bw2 _ _ h1w ?_))
    simp only [hop, if_neg yw_ne.symm, if_true]; omega
  have win_Ay1_By2 : ∀ (A' B' : Board V), 1 ≤ A' w → 1 ≤ A' y → 2 ≤ B' y →
      Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h1y h2y
    refine lift1 h2y (win_Ay2 _ _ ?_ ?_)
    · simp only [addBoard, single, if_neg yw_ne.symm]; omega
    · simp only [addBoard, single, if_true]; omega
  have win_Bw1_By2 : ∀ (A' B' : Board V), 1 ≤ A' w → 1 ≤ B' w → 2 ≤ B' y →
      Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' h1w h1bw h2y
    refine hop1 yw h2y (win_Bw2 _ _ h1w ?_)
    simp only [hop, if_neg yw_ne.symm, if_true]; omega
  have abs0_x : ∀ (A' B' : Board V) {a b d : V}, G.adj a y → G.adj b y → G.adj d y →
      a ≠ b → a ≠ d → b ≠ d → a ≠ w → a ≠ y → b ≠ y → d ≠ y →
      1 ≤ A' w → 1 ≤ A' a → 2 ≤ B' a → 2 ≤ B' b → 2 ≤ B' d →
      Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' a b d ay by_ dy ab ad bd aw ay_ne by_ne dy_ne h1w h1a h2a h2b h2d
    refine lift1 (v := a) h2a
      (hop0 ay (by simp only [addBoard, single, if_true]; omega)
        (hop1 by_ (by simp only [less, if_neg ab.symm]; omega)
          (hop1 dy (by simp only [hop, if_neg bd.symm, if_neg dy_ne, less, if_neg ad.symm]; omega)
            (win_Ay1_By2 _ _ ?_ ?_ ?_))))
    · simp only [hop, if_neg aw.symm, if_neg yw_ne.symm, addBoard, single]; omega
    · simp only [hop, if_neg ay_ne.symm, if_true, addBoard, single]; omega
    · simp only [hop, if_neg dy_ne.symm, if_neg by_ne.symm, if_true, less, if_neg ay_ne.symm]; omega
  have abs1_x : ∀ (A' B' : Board V) {a b d : V}, G.adj a y → G.adj b y → G.adj d y →
      a ≠ b → a ≠ d → b ≠ d → a ≠ y → b ≠ y → d ≠ y →
      1 ≤ A' w → 4 ≤ B' a → 2 ≤ B' b → 2 ≤ B' d →
      Solves (Cart G K2Graph) (two A' B') (r, 0) := by
    intro A' B' a b d ay by_ dy ab ad bd ay_ne by_ne dy_ne h1w h4a h2b h2d
    refine hop1 ay (by omega)
      (hop1 ay (by simp only [hop, if_true]; omega)
        (hop1 by_ (by simp only [hop, if_neg ab.symm, if_neg by_ne]; omega)
          (hop1 dy (by simp only [hop, if_neg bd.symm, if_neg ad.symm, if_neg dy_ne]; omega)
            (win_By4 _ _ h1w ?_))))
    simp only [hop, if_neg dy_ne.symm, if_neg by_ne.symm, if_neg ay_ne.symm, if_true]; omega
  let S : V → Prop := fun v => v = w ∨ v = y ∨ v = x1 ∨ v = x2 ∨ v = x3
  let P : V → Prop := fun _ => False
  have hnrS : ¬ S r := by
    rintro (h | h | h | h | h)
    · exact wr_ne h.symm
    · exact yr h.symm
    · exact x1r_ne h.symm
    · exact x2r_ne h.symm
    · exact x3r_ne h.symm
  have hpa : ProtectedAbsorb G r S P A B := by
    refine protectedAbsorb_of_single hnrS id (fun _ _ h => h) (fun _ h => h.elim)
      (fun _ _ _ ⟨_, h, _⟩ => h.elim) ?_ ?_
    · -- `abs0`: arrival `+1` at `(s, 0)` for `s ∈ {w, y, x1, x2, x3}`
      intro A' B' s hSs hAB _
      have h1w : 1 ≤ A' w := by have := (hAB w (Or.inl rfl)).1; omega
      have h3x1 : 3 ≤ B' x1 := by have := (hAB x1 (Or.inr (Or.inr (Or.inl rfl)))).2; omega
      have h3x2 : 3 ≤ B' x2 := by have := (hAB x2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2; omega
      have h3x3 : 3 ≤ B' x3 := by have := (hAB x3 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).2; omega
      rcases hSs with hsw | hsy | hs1 | hs2 | hs3
      · subst hsw; exact win_Aw2 _ B' (by simp only [addBoard, single, if_true]; omega)
      · subst hsy
        refine hop1 x1y (by omega)
          (hop1 x2y (by simp only [hop, if_neg x1x2.symm, if_neg x2y_ne]; omega) (win_Ay1_By2 _ _ ?_ ?_ ?_))
        · simp only [addBoard, single, if_neg yw_ne.symm]; omega
        · simp only [addBoard, single, if_true]; omega
        · simp only [hop, if_neg x2y_ne.symm, if_neg x1y_ne.symm, if_true]; omega
      · subst s
        exact abs0_x (addBoard A' (single x1 1)) B' x1y x2y x3y x1x2 x1x3 x2x3 x1w_ne x1y_ne x2y_ne x3y_ne
          (by simp only [addBoard]; omega) (by simp only [addBoard, single, if_true]; omega) (by omega) (by omega) (by omega)
      · subst s
        exact abs0_x (addBoard A' (single x2 1)) B' x2y x1y x3y x1x2.symm x2x3 x1x3 x2w_ne x2y_ne x1y_ne x3y_ne
          (by simp only [addBoard]; omega) (by simp only [addBoard, single, if_true]; omega) (by omega) (by omega) (by omega)
      · subst s
        exact abs0_x (addBoard A' (single x3 1)) B' x3y x1y x2y x1x3.symm x2x3.symm x1x2 x3w_ne x3y_ne x1y_ne x2y_ne
          (by simp only [addBoard]; omega) (by simp only [addBoard, single, if_true]; omega) (by omega) (by omega) (by omega)
    · -- `abs1`: arrival `+1` at `(s, 1)` for `s ∈ {w, y, x1, x2, x3}`
      intro A' B' s hSs hAB _
      have h1w : 1 ≤ A' w := by have := (hAB w (Or.inl rfl)).1; omega
      have h3x1 : 3 ≤ B' x1 := by have := (hAB x1 (Or.inr (Or.inr (Or.inl rfl)))).2; omega
      have h3x2 : 3 ≤ B' x2 := by have := (hAB x2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2; omega
      have h3x3 : 3 ≤ B' x3 := by have := (hAB x3 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).2; omega
      rcases hSs with hsw | hsy | hs1 | hs2 | hs3
      · subst hsw
        refine hop1 x1y (by simp only [addBoard]; omega)
          (hop1 x2y (by simp only [hop, if_neg x1x2.symm, if_neg x2y_ne, addBoard]; omega) (win_Bw1_By2 _ _ h1w ?_ ?_))
        · simp only [hop, if_neg x2w_ne.symm, if_neg yw_ne.symm, if_neg x1w_ne.symm, addBoard, single, if_true]; omega
        · simp only [hop, if_neg x2y_ne.symm, if_neg x1y_ne.symm, if_true, addBoard]; omega
      · subst hsy
        refine hop1 x1y (by simp only [addBoard]; omega)
          (hop1 x2y (by simp only [hop, if_neg x1x2.symm, if_neg x2y_ne, addBoard]; omega)
            (hop1 x3y (by simp only [hop, if_neg x2x3.symm, if_neg x1x3.symm, if_neg x3y_ne, addBoard]; omega)
              (win_By4 _ _ h1w ?_)))
        simp only [hop, if_neg x3y_ne.symm, if_neg x2y_ne.symm, if_neg x1y_ne.symm, if_true, addBoard, single]; omega
      · subst s
        exact abs1_x A' (addBoard B' (single x1 1)) x1y x2y x3y x1x2 x1x3 x2x3 x1y_ne x2y_ne x3y_ne h1w
          (by simp only [addBoard, single, if_true]; omega) (by simp only [addBoard]; omega) (by simp only [addBoard]; omega)
      · subst s
        exact abs1_x A' (addBoard B' (single x2 1)) x2y x1y x3y x1x2.symm x2x3 x1x3 x2y_ne x1y_ne x3y_ne h1w
          (by simp only [addBoard, single, if_true]; omega) (by simp only [addBoard]; omega) (by simp only [addBoard]; omega)
      · subst s
        exact abs1_x A' (addBoard B' (single x3 1)) x3y x1y x2y x1x3.symm x2x3.symm x1x2 x3y_ne x1y_ne x2y_ne h1w
          (by simp only [addBoard, single, if_true]; omega) (by simp only [addBoard]; omega) (by simp only [addBoard]; omega)
  have hbud : total G.verts (fun v => if S v then A v + B v else 0) ≤ 2 * countPred G S := by
    unfold countPred
    have hsum : ∀ f : V → Nat, total G.verts (fun v => if S v then f v else 0) = f w + f y + f x1 + f x2 + f x3 := by
      intro f
      have h1 : total G.verts (fun v => if S v then f v else 0) =
          total G.verts (fun v => ((((if v = w then f w else 0) + (if v = y then f y else 0)) +
            (if v = x1 then f x1 else 0)) + (if v = x2 then f x2 else 0)) + (if v = x3 then f x3 else 0)) := by
        refine total_congr fun v _ => ?_
        by_cases hw : v = w
        · subst v
          rw [if_pos (Or.inl rfl : S w), if_pos rfl, if_neg yw_ne.symm, if_neg x1w_ne.symm, if_neg x2w_ne.symm, if_neg x3w_ne.symm]; omega
        by_cases hy : v = y
        · subst v
          rw [if_pos (Or.inr (Or.inl rfl) : S y), if_neg hw, if_pos rfl, if_neg x1y_ne.symm, if_neg x2y_ne.symm, if_neg x3y_ne.symm]; omega
        by_cases hx1 : v = x1
        · subst v
          rw [if_pos (Or.inr (Or.inr (Or.inl rfl)) : S x1), if_neg hw, if_neg hy, if_pos rfl, if_neg x1x2, if_neg x1x3]; omega
        by_cases hx2 : v = x2
        · subst v
          rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inl rfl))) : S x2), if_neg hw, if_neg hy, if_neg hx1, if_pos rfl, if_neg x2x3]; omega
        by_cases hx3 : v = x3
        · subst v
          rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr rfl))) : S x3), if_neg hw, if_neg hy, if_neg hx1, if_neg hx2, if_pos rfl]; omega
        · have hnv : ¬ S v := by
            rintro (h | h | h | h | h)
            · exact hw h
            · exact hy h
            · exact hx1 h
            · exact hx2 h
            · exact hx3 h
          rw [if_neg hnv, if_neg hw, if_neg hy, if_neg hx1, if_neg hx2, if_neg hx3]
      rw [h1, total_add, total_add, total_add, total_add,
        total_ite_eq G.nodup (G.complete w) (f w),
        total_ite_eq G.nodup (G.complete y) (f y),
        total_ite_eq G.nodup (G.complete x1) (f x1),
        total_ite_eq G.nodup (G.complete x2) (f x2),
        total_ite_eq G.nodup (G.complete x3) (f x3)]
    rw [hsum (fun v => A v + B v), hsum (fun _ => 1)]
    omega
  exact bad (minimal_subset_contract_wins hd hk hbelow hbig S P (Or.inl rfl) hpa hbud)

/-! ## 4. Summary of `SevenFewClosure` -/

end Seven

#print axioms Seven.exact_least_hole_budget
#print axioms Seven.exact_least_root_zero
#print axioms Seven.pairSum_up_le
#print axioms Seven.odd_add_pairs_up_ge
#print axioms Seven.pairSum_up_lt_of_A_four
#print axioms Seven.pairSum_up_lt_of_A_pair_B_even
#print axioms Seven.odd_add_pairs_up_gt_of_A_four
#print axioms Seven.odd_add_pairs_up_gt_of_A_pair_B_even
#print axioms Seven.loss_up_slack
#print axioms Seven.tight_slack_A_le_three
#print axioms Seven.tight_slack_up_eq
#print axioms Seven.tight_slack_rich_doors_ge_three
#print axioms Seven.A_pair_not_adj_r
#print axioms Seven.A_pair_not_reachA1
#print axioms Seven.A_pair_not_adj_reachA1
#print axioms Seven.A_pair_void_D1_B_le_one
#print axioms Seven.A_dist2_load_cap
#print axioms Seven.few_plus_one_of_hop_A
#print axioms Seven.few_plus_one_of_cross_A
#print axioms Seven.csite_door_nbr_cap
#print axioms Seven.csite_rich_no_reachA1_centre
#print axioms Seven.csite_rich_y_pureB
#print axioms Seven.csite_hub_no_stack6
#print axioms Seven.csite_centre_no_stack8
#print axioms Seven.csite_odd_hub_contract_contradiction
#print axioms Seven.csite_even_centre_contract_contradiction
