import SevenFewTools
import SevenBudget
import SevenContract

/-! # Target 1 (Near–Near `SixLoss`): Structural Foundations, Universal Killers, Shared-Door & C-Site-Door Eliminations, and Stage 1 Holes Closure

    This module builds on the compiled `SevenFewTools` + `SevenBudget` + `SevenContract` stack to
    attack the near–near case of `SixLoss` (`TwoCentres G r B e f`, `Close G r e`, `Close G r f`,
    `¬ ∃ e x0, OneCentre G r B e x0`) on a minimal 2-connected eccentricity-3 counterexample
    (`Within G r`, `IsKConnected G 2`, `GoalBelow G.order`, NO `FewWin` or `EdgeMaximal` required!).

    ## Contents (all proved with zero `sorry`/`axiom`/`native_decide`, standard axioms only)
    1. **Universal near–near foundations:**
       - `sixLoss_big`, `sixLoss_pair_near_centre`
       - `near_even_pile_cap`: at any near centre `f`, `B f ≤ 2`, and `2 ≤ B f` forces `∑_{t ∼ f} B t / 2 ≤ 1`.
       - `near_not_both_piles`: not both `2 ≤ B e` and `2 ≤ B f`.
       - `near_both_heavy`: **both `Heavy G B e` and `Heavy G B f` always hold** in near–near `SixLoss`.
       - `near_doors_exist`: `¬ G.adj e r`, `¬ G.adj f r`, and even zero-donor doors `e ∼ w ∼ r`, `f ∼ w' ∼ r`.
       - `near_csite_door_centre_zero`: a C-site door `A w = 1` forces `¬ ReachA1 G r A e` and `A e = 0`.
       - `near_hole_eq`, `near_A_zeros_eq_six` (`|Z_A| = 6`!), `near_csite_le_two_distinct`.
    2. **Universal flow, stack, hole, and centre-feed killers:**
       - `remWeight`: stack-aware remaining centre weight after spending `2` donor pebbles from `x`.
       - `odd_way_to_centre_cap` (K1: `remWeight ≤ 6`), `odd_way_to_pair_cap` (K1b: `remWeight ≤ 6`),
         `odd_way_to_solid_nbr_cap` (K2: `remWeight ≤ 5`) — all pass through arbitrary free holes.
       - `hole_root_kill` (K4a) & `hole_door_kill` (K4b): an `O`-way from `y` and an `A ≥ 1`-way from `x`
         (`x ≠ y ∨ 4 ≤ B x`) to a free hole at `r` or at a door `w'` win (even if the two ways share vertices!).
       - `stack_send_11` & `stack_send_3` (K4c via `biFlow_iff`), plus corollaries `stack_to_door_kill` (S1),
         `stack_to_hole_root_kill`, `stack_to_hole_door_kill`, `stack_to_centre_kill`.
    3. **Shared-door (`w = w'`) universal eliminations:**
       - `shared_door_no_even_pile` (`B e = 0 ∧ B f = 0`),
       - `shared_door_not_csite` (`A w = 0`),
       - `shared_door_biflow` (fractional stack splitting between `e` and `f` via `BiFlow`),
       - `shared_door_heavy_6` (`A f = 1` with 4 donor pairs disjoint from `Heavy e`).
    4. **Stage 1 Closure (`near_shut_holes`), `claim_Z1` (`|Z_A| = 6`), Double-C-Site Door Closure, & `H_r` Collapse:**
       - `near_shut_holes`: directly extends `near_shut` to **arbitrary free holes with at most one harmful hole**,
         stack-aware `remWeight`, and `ReachA1`/`D₁`-empty `R_sol`.
       - `claim_Z1`: universal `Z_A` (`|Z_A| = 6`) two-layer gate dichotomy for any plain pair `x`.
       - `near_two_csite_doors_false`: **complete universal closure of `A w = 1 ∧ A w' = 1`** (all stacks & holes).
       - `near_Hr_no_two_pair_live` & `near_Hr_no_pair_with_four`: key pieces of Master `H_r` Collapse.
    5. **Structured roadmap** (commented) for the remaining near–near integration into `sixLoss_elim_of_near_and_far`. -/

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-! ## 1. Universal Near–Near Foundations -/

/-- A `SixLoss` board has exact mass `2 * piRooted G c r 1`. -/
theorem sixLoss_big {c : Connected G} (L : SixLoss G c r A B) :
    2 * piRooted G c r 1 ≤ mass G A + mass G B := by
  have hp := L.price; have hA := L.massA; have hB := L.massB; omega

/-- Every pair in `TwoCentres G r B e f` is either on `{e, f}` or adjacent to `{e, f}`. -/
theorem sixLoss_pair_near_centre {c : Connected G} (L : SixLoss G c r A B) {e f : V}
    (C : TwoCentres G r B e f) {x : V} (px : 2 ≤ B x) :
    x = e ∨ x = f ∨ G.adj x e ∨ G.adj x f := by
  by_cases ev : B x % 2 = 0
  · rcases C.pile x px ev with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · obtain ⟨y, xy, ey⟩ := fill_needed L.s.up L.s.bad L.s.size px
    rcases C.only x y px xy ey with rfl | rfl
    · exact .inr (.inr (.inl xy))
    · exact .inr (.inr (.inr xy))

open Classical in
/-- Auxiliary: if `total G.verts f ≥ 2` for `f t = if P t then B t / 2 else 0`, then either some `t`
    has `P t ∧ 4 ≤ B t` or two distinct `t1 ≠ t2` have `P t1 ∧ P t2 ∧ 2 ≤ B t1 ∧ 2 ≤ B t2`. -/
theorem two_pairs_of_sum_ge_two {P : V → Prop} [DecidablePred P]
    (h : 2 ≤ total G.verts (fun t => if P t then B t / 2 else 0)) :
    (∃ t, P t ∧ 4 ≤ B t) ∨ (∃ t1 t2, t1 ≠ t2 ∧ P t1 ∧ P t2 ∧ 2 ≤ B t1 ∧ 2 ≤ B t2) := by
  classical
  by_cases hbig : ∃ t, P t ∧ 4 ≤ B t
  · exact .inl hbig
  · right
    have hle1 : ∀ t, (if P t then B t / 2 else 0) ≤ if P t ∧ 2 ≤ B t then 1 else 0 := by
      intro t
      by_cases hp : P t
      · have hlt : B t < 4 := Nat.lt_of_not_ge fun h4 => hbig ⟨t, hp, h4⟩
        by_cases h2 : 2 ≤ B t
        · rw [if_pos hp, if_pos ⟨hp, h2⟩]; omega
        · rw [if_pos hp, if_neg (fun q => h2 q.2)]; omega
      · rw [if_neg hp, if_neg (fun q => hp q.1)]; exact Nat.le_refl _
    have hs : 2 ≤ sites G (fun t => P t ∧ 2 ≤ B t) :=
      Nat.le_trans h (total_le_total fun t _ => by
        have h1 := hle1 t
        by_cases hp : P t <;> by_cases h2 : 2 ≤ B t <;> simp [hp, h2] at h1 ⊢ <;> omega)
    obtain ⟨t1, ht1⟩ := sites_some (G := G) (p := fun t => P t ∧ 2 ≤ B t) (by omega)
    have kd := sites_drop (G := G) (p := fun t => P t ∧ 2 ≤ B t) ht1
    obtain ⟨t2, ht2⟩ := sites_some (G := G) (p := fun t => (P t ∧ 2 ≤ B t) ∧ t ≠ t1) (by omega)
    exact ⟨t1, t2, ht2.2.symm, ht1.1, ht2.1.1, ht1.2, ht2.1.2⟩

open Classical in
/-- **Even-pile cap at a near centre (`Cost8`).**
    If `f` is within distance 2 of `r` and `B f % 2 = 0`, then:
    1. `B f ≤ 2` (since `B f ≥ 4` delivers 2 to `w` for mass `4 < 8`), and
    2. if `2 ≤ B f`, then `∑_{t: 2 ≤ B t ∧ t ∼ f} B t / 2 ≤ 1` (since 2 extra donor pairs
       plus `single f 2` deliver 4 to `f`, hence 2 to `w`, for mass `6 < 8`). -/
theorem near_even_pile_cap {c : Connected G} (L : SixLoss G c r A B) {f : V}
    (fr : f ≠ r) (ef : B f % 2 = 0) (cf : Close G r f) :
    B f ≤ 2 ∧ (2 ≤ B f → total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) ≤ 1) := by
  have co := L.cost
  have hle2 : B f ≤ 2 := by
    apply Classical.byContradiction; intro hgt
    have bf4 : 4 ≤ B f := by omega
    rcases cf with adj_r | ⟨w, fw, wr⟩
    · exact co.off (by omega) adj_r
    · refine co.two (W := single f 4) (fun v => by unfold single; split <;> simp_all <;> omega) wr
        (pass_two fw (lone f 4)) (by rw [mass_single]; omega)
  refine ⟨hle2, fun bf2 => ?_⟩
  have nfr : ¬ G.adj f r := co.off bf2
  obtain ⟨w, fw, wr⟩ := cf.resolve_left nfr
  apply Classical.byContradiction; intro hgt
  rcases two_pairs_of_sum_ge_two (G := G) (B := B) (P := fun t => 2 ≤ B t ∧ G.adj t f) (by omega) with
    ⟨t, ⟨pt, tf⟩, bt4⟩ | ⟨t1, t2, n12, ⟨p1, a1⟩, ⟨p2, a2⟩, _, _⟩
  · have tnf : t ≠ f := adj_ne tf
    refine co.two (W := addBoard (single f 2) (single t 4)) (fun v => ?_) wr
      (pass_two fw (delivers_plus (i := 2) (j := 2) (lone f 2) (pass_two tf (lone t 4))))
      (by rw [mass_add, mass_single, mass_single]; omega)
    simp only [addBoard, single]
    by_cases h1 : v = f
    · subst h1; simp [tnf.symm]; omega
    · by_cases h2 : v = t
      · subst h2; simp [h1]; omega
      · simp [h1, h2]
  · have n1f : t1 ≠ f := adj_ne a1
    have n2f : t2 ≠ f := adj_ne a2
    refine co.two (W := addBoard (single f 2) (addBoard (single t1 2) (single t2 2))) (fun v => ?_) wr
      (pass_two fw (delivers_plus (i := 2) (j := 2) (lone f 2) (plus_two (pass_one a1 (lone t1 2)) (pass_one a2 (lone t2 2)))))
      (by rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega)
    simp only [addBoard, single]
    by_cases h0 : v = f
    · subst h0; simp [n1f.symm, n2f.symm]; omega
    · by_cases h1 : v = t1
      · subst h1; simp [h0, n12]; omega
      · by_cases h2 : v = t2
        · subst h2; simp [h0, h1]; omega
        · simp [h0, h1, h2]

open Classical in
/-- Auxiliary: `pairSum G B` is bounded by the sum of `B e / 2`, `B f / 2`, and the pairs adjacent
    to `e` plus the pairs adjacent to `f`. -/
theorem pairSum_le_centres {c : Connected G} (L : SixLoss G c r A B) {e f : V}
    (C : TwoCentres G r B e f) :
    pairSum G B ≤ B e / 2 + B f / 2 +
      total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) +
      total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) := by
  have he := total_ite_eq G.nodup (G.complete e) (B e / 2)
  have hf := total_ite_eq G.nodup (G.complete f) (B f / 2)
  rw [← he, ← hf, ← total_add, ← total_add, ← total_add]
  refine total_le_total fun v _ => ?_
  by_cases pv : 2 ≤ B v
  · rcases sixLoss_pair_near_centre L C pv with rfl | rfl | ve | vf
    · rw [if_pos rfl]; omega
    · rw [if_pos rfl]; omega
    · rw [if_pos (show 2 ≤ B v ∧ G.adj v e from ⟨pv, ve⟩)]; omega
    · rw [if_pos (show 2 ≤ B v ∧ G.adj v f from ⟨pv, vf⟩)]; omega
  · show B v / 2 ≤ _; omega

/-- Two near centres cannot both carry an even donor pile (`2 ≤ B e ∧ 2 ≤ B f` gives ≤ 4 pairs < 6). -/
theorem near_not_both_piles {c : Connected G} (L : SixLoss G c r A B) {e f : V}
    (C : TwoCentres G r B e f) (ce : Close G r e) (cf : Close G r f) :
    ¬ (2 ≤ B e ∧ 2 ≤ B f) := by
  rintro ⟨be2, bf2⟩
  obtain ⟨he1, he2⟩ := near_even_pile_cap L C.er C.ee ce
  obtain ⟨hf1, hf2⟩ := near_even_pile_cap L C.fr C.ef cf
  have hsum := pairSum_le_centres L C
  have h6 := L.six
  have := he2 be2; have := hf2 bf2
  omega

open Classical in
/-- **Both near centres are heavy.** If `¬ Heavy e`, then `2 ≤ B f` by `heavy_or`, so `f` holds ≤ 2
    pairs by `near_even_pile_cap`, leaving ≥ 4 pairs on/adjacent to `e`, contradicting `¬ Heavy e`. -/
theorem near_both_heavy {c : Connected G} (L : SixLoss G c r A B) {e f : V}
    (C : TwoCentres G r B e f) (none : ¬ ∃ e x0, OneCentre G r B e x0)
    (ce : Close G r e) (cf : Close G r f) :
    Heavy G B e ∧ Heavy G B f := by
  have one_side : ∀ {e f : V}, TwoCentres G r B e f → Close G r e → Close G r f → Heavy G B e := by
    intro e f C ce cf
    rcases L.heavy_or C none with he | bf2
    · exact he
    · apply Classical.byContradiction; intro nhe
      obtain ⟨a, pa, ae⟩ := C.one
      obtain ⟨be1, ba3, only_e⟩ := light_of nhe pa ae
      obtain ⟨hf1, hf2⟩ := near_even_pile_cap L C.fr C.ef cf
      have hf_sum := hf2 bf2
      have he_sum : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) ≤ 1 := by
        have hle : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) ≤
            total G.verts (fun t => if t = a then 1 else 0) := total_le_total fun t _ => by
          by_cases h : 2 ≤ B t ∧ G.adj t e
          · have eq := only_e t h.1 h.2
            subst eq; rw [if_pos h, if_pos rfl]; omega
          · rw [if_neg h]; exact Nat.zero_le _
        rw [total_ite_eq G.nodup (G.complete a) 1] at hle; exact hle
      have hsum := pairSum_le_centres L C
      have h6 := L.six
      omega
  exact ⟨one_side C ce cf, one_side C.symm cf ce⟩

/-- **Near–near doors exist and are zero in `B`.** -/
theorem near_doors_exist {c : Connected G}
    (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) {e f : V} (C : TwoCentres G r B e f)
    (none : ¬ ∃ e x0, OneCentre G r B e x0) (ce : Close G r e) (cf : Close G r f) :
    ¬ G.adj e r ∧ ¬ G.adj f r ∧
      ∃ w w', G.adj e w ∧ G.adj w r ∧ B w = 0 ∧ G.adj f w' ∧ G.adj w' r ∧ B w' = 0 := by
  obtain ⟨he, hf⟩ := near_both_heavy L C none ce cf
  have ner := L.cost.heavy_near he
  have nfr := L.cost.heavy_near hf
  obtain ⟨w, ew, wr⟩ := ce.resolve_left ner
  obtain ⟨w', fw', wr'⟩ := cf.resolve_left nfr
  have bw_ev := L.cost.heavy_door he ew wr
  have bw'_ev := L.cost.heavy_door hf fw' wr'
  have hbig := sixLoss_big L
  have dw := minimal_D1_sum_le_one d hk below hbig L.s.bad wr
  have dw' := minimal_D1_sum_le_one d hk below hbig L.s.bad wr'
  exact ⟨ner, nfr, w, w', ew, wr, by omega, fw', wr', by omega⟩

open Classical in
/-- **C-site door forces its near centre to have `A = 0` and lie outside `ReachA1`.**
    If `A w = 1` and `e ∈ ReachA1`, then `A e = 1, B e = 0`, and every neighbor `x` of `e` with
    `2 ≤ B x` satisfies `x ∉ ReachA1`, so `B x = 2` (`x = f`) by `minimal_reachA1_nbr_cap`, forcing
    all remaining 5 pairs onto `f` and contradicting `near_even_pile_cap`. -/
theorem near_csite_door_centre_zero {c : Connected G}
    (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) {e f w : V} (C : TwoCentres G r B e f)
    (cf : Close G r f) (ew : G.adj e w) (wr : G.adj w r) (aw : A w = 1) :
    ¬ ReachA1 G r A e ∧ A e = 0 := by
  have hbig := sixLoss_big L
  have hw_reach : ReachA1 G r A w := ⟨1, .adj wr (by omega)⟩
  have hne : ¬ ReachA1 G r A e := by
    intro he_reach
    have he_pure := minimal_reachA1_pureA d hk below hbig L.s.bad he_reach
    obtain ⟨a, pa, ae⟩ := C.one
    have ha_nr : ¬ ReachA1 G r A a := fun h => by
      have := minimal_reachA1_pureA d hk below hbig L.s.bad h; omega
    have ha_r : a ≠ r := fun h => by rw [h, L.s.br] at pa; omega
    have ha_cap := minimal_reachA1_nbr_cap d hk below hbig L.s.bad he_reach (G.symm ae) ha_r ha_nr
    have ha_eq2 : B a = 2 := by omega
    have ha_f : a = f := (C.pile a pa (by omega)).resolve_left (adj_ne ae)
    subst ha_f
    -- Every pair `t ∼ e` has `t = a` (by the exact same `minimal_reachA1_nbr_cap` + `C.pile`)!
    have only_f : ∀ t, 2 ≤ B t → G.adj t e → t = a := by
      intro t pt te
      have ht_nr : ¬ ReachA1 G r A t := fun h => by
        have := minimal_reachA1_pureA d hk below hbig L.s.bad h; omega
      have ht_r : t ≠ r := fun h => by rw [h, L.s.br] at pt; omega
      have ht_cap := minimal_reachA1_nbr_cap d hk below hbig L.s.bad he_reach (G.symm te) ht_r ht_nr
      exact (C.pile t pt (by omega)).resolve_left (adj_ne te)
    have he_sum : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) ≤ 1 := by
      have hle : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) ≤
          total G.verts (fun t => if t = a then 1 else 0) := total_le_total fun t _ => by
        by_cases h : 2 ≤ B t ∧ G.adj t e
        · have eq := only_f t h.1 h.2; subst eq; rw [if_pos h, if_pos rfl]; omega
        · rw [if_neg h]; exact Nat.zero_le _
      rw [total_ite_eq G.nodup (G.complete a) 1] at hle; exact hle
    obtain ⟨hf1, hf2⟩ := near_even_pile_cap L C.fr C.ef cf
    have hf_sum := hf2 (by omega)
    have hsum := pairSum_le_centres L C
    have h6 := L.six
    omega
  have hcap := minimal_reachA1_nbr_cap d hk below hbig L.s.bad hw_reach (G.symm ew) C.er hne
  exact ⟨hne, hcap.1⟩

/-- **Exact hole count and exact non-root `A`-zero count (`|Z_A| = 6`) in `SixLoss`.** -/
theorem near_hole_eq {c : Connected G} (L : SixLoss G c r A B) :
    sites G (Hole A B) = sites G (Csite A B) + 2 ∧
    sites G (fun v => A v = 0 ∧ v ≠ r) = 6 := by
  classical
  have hs := hole_split (G := G) (A := A) (B := B)
  have h5 := L.five
  have hA := L.massA
  have h1 := L.one
  have hevA : evenCount G A = 7 := by
    have hsum : evenCount G A + mass G A = G.order := by
      have hpa : pairSum G A = 0 := total_zero_of_all_zero fun v _ => by have := h1 v; omega
      have hma := mass_eq_two_pairSum_add_odd G A
      have hea := evenCount_add_oddCount G A
      omega
    omega
  have hhole : sites G (Hole A B) = sites G (Csite A B) + 2 := by omega
  have hzA : sites G (fun v => A v = 0) = 7 := by
    have eq : sites G (fun v => A v = 0) = evenCount G A := total_congr fun v _ => by
      have := h1 v; by_cases h : A v = 0 <;> simp [h] <;> omega
    omega
  have hdrop := sites_drop (G := G) (p := fun v => A v = 0) (a := r) L.s.ar
  exact ⟨hhole, by omega⟩

open Classical in
/-- With distinct doors `w ≠ w'`, every C-site lies in `{e, f, w, w'}` and `A e + A w ≤ 1`,
    `A f + A w' ≤ 1`, so `sites G (Csite A B) ≤ 2`! -/
theorem near_csite_le_two_distinct {c : Connected G}
    (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) {e f w w' : V} (C : TwoCentres G r B e f)
    (ce : Close G r e) (cf : Close G r f)
    (ew : G.adj e w) (wr : G.adj w r) (fw' : G.adj f w') (wr' : G.adj w' r)
    (bw : B w = 0) (bw' : B w' = 0) (ne_w : w ≠ w') (we : w ≠ e) (wf : w ≠ f) (we' : w' ≠ e) (wf' : w' ≠ f) :
    sites G (Csite A B) = A e + A f + A w + A w' ∧ sites G (Csite A B) ≤ 2 := by
  have evens : ∀ v, B v % 2 = 0 → v = r ∨ v = e ∨ v = f ∨ v = w ∨ v = w' := fun v hv => by
    apply Classical.byContradiction; intro no
    have twoM := L.two_more C
    have k1 := sites_drop (G := G) (p := fun z => ((B z % 2 = 0 ∧ z ≠ r) ∧ z ≠ e) ∧ z ≠ f) (a := w)
      ⟨⟨⟨by omega, adj_ne wr⟩, we⟩, wf⟩
    have k2 := sites_drop (G := G) (p := fun z => (((B z % 2 = 0 ∧ z ≠ r) ∧ z ≠ e) ∧ z ≠ f) ∧ z ≠ w) (a := w')
      ⟨⟨⟨⟨by omega, adj_ne wr'⟩, we'⟩, wf'⟩, ne_w.symm⟩
    have k3 := sites_drop (G := G)
      (p := fun z => ((((B z % 2 = 0 ∧ z ≠ r) ∧ z ≠ e) ∧ z ≠ f) ∧ z ≠ w) ∧ z ≠ w') (a := v)
      ⟨⟨⟨⟨⟨hv, fun q => no (.inl q)⟩, fun q => no (.inr (.inl q))⟩, fun q => no (.inr (.inr (.inl q)))⟩,
        fun q => no (.inr (.inr (.inr (.inl q))))⟩, fun q => no (.inr (.inr (.inr (.inr q))))⟩
    omega
  have heq : sites G (Csite A B) = A e + A f + A w + A w' := by
    have s1 := total_ite_eq G.nodup (G.complete e) (A e)
    have s2 := total_ite_eq G.nodup (G.complete f) (A f)
    have s3 := total_ite_eq G.nodup (G.complete w) (A w)
    have s4 := total_ite_eq G.nodup (G.complete w') (A w')
    rw [← s1, ← s2, ← s3, ← s4, ← total_add, ← total_add, ← total_add]
    refine total_congr fun v _ => ?_
    have hv1 := L.one v
    by_cases hC : Csite A B v
    · rw [if_pos hC]
      rcases evens v hC.2 with rfl | rfl | rfl | rfl | rfl
      · have := L.s.ar; have := hC.1; omega
      · simp [C.ne, we.symm, we'.symm]; have := hC.1; omega
      · simp [C.ne.symm, wf.symm, wf'.symm]; have := hC.1; omega
      · simp [we, wf, ne_w]; have := hC.1; omega
      · simp [we', wf', ne_w.symm]; have := hC.1; omega
    · rw [if_neg hC]
      by_cases h1 : v = e
      · subst h1; have : A v = 0 := by
          apply Classical.byContradiction; intro nz; exact hC ⟨by omega, C.ee⟩
        simp [C.ne, we.symm, we'.symm, this]
      · by_cases h2 : v = f
        · subst h2; have : A v = 0 := by
            apply Classical.byContradiction; intro nz; exact hC ⟨by omega, C.ef⟩
          simp [h1, wf.symm, wf'.symm, this]
        · by_cases h3 : v = w
          · subst h3; have : A v = 0 := by
              apply Classical.byContradiction; intro nz; exact hC ⟨by omega, by omega⟩
            simp [h1, h2, ne_w, this]
          · by_cases h4 : v = w'
            · subst h4; have : A v = 0 := by
                apply Classical.byContradiction; intro nz; exact hC ⟨by omega, by omega⟩
              simp [h1, h2, h3, this]
            · simp [h1, h2, h3, h4]
  have haw : A e + A w ≤ 1 := by
    have h1 := L.one e; have h2 := L.one w
    by_cases hw1 : A w = 1
    · have := (near_csite_door_centre_zero d hk below L C cf ew wr hw1).2; omega
    · omega
  have haw' : A f + A w' ≤ 1 := by
    have h1 := L.one f; have h2 := L.one w'
    by_cases hw1 : A w' = 1
    · have := (near_csite_door_centre_zero d hk below L C.symm ce fw' wr' hw1).2; omega
    · omega
  exact ⟨heq, by omega⟩

/-! ## 2. Universal Flow, Stack, Hole, and Centre-Feed Killers -/

open Classical in
/-- Stack-aware remaining weight of centre `f` (with door `w'`) after subtracting `2` donor pebbles
    from pair `x` (keeping `A x + (B x - 2) / 2` whenever `4 ≤ B x`). -/
noncomputable def remWeight (G : Graph V) (A B : Board V) (f w' x : V) : Nat :=
  2 * A f + B f + 4 * min 1 (A w') +
    total G.verts fun t =>
      if 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x ∨ 4 ≤ B x) then
        A t + (if t = x then B t - 2 else B t) / 2
      else 0

open Classical in
/-- **Lemma K1 (`odd_way_to_centre_cap`).**
    If a pair `x` has an odd way (passing through arbitrary free holes!) directly to a centre `f`,
    then `remWeight G A B f w' x ≤ 6`. In particular, `remWeight ≥ 7` forbids `K(x)` from touching `f`. -/
theorem odd_way_to_centre_cap (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {f w' x : V} (fr : f ≠ r) (fw' : G.adj f w') (w'r : G.adj w' r)
    (xf : x ≠ f) (xw' : x ≠ w') (px : 2 ≤ B x)
    (w : Way G (fun v => B v % 2 = 1) f x) :
    remWeight G A B f w' x ≤ 6 := by
  obtain ⟨P, hP, lost⟩ := odd_walk_in bad br (S := fun v => B v % 2 = 1) (fun _ h => h) xf px w
  have rx : r ≠ x := fun q => by rw [← q, br] at px; omega
  have law := load_law lost (by simp [rx, fr.symm, br]) fr fw' w'r
  simp only [if_neg xf.symm, if_true] at law
  have hsum : total G.verts (fun t =>
      if 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x ∨ 4 ≤ B x) then
        A t + (if t = x then B t - 2 else B t) / 2
      else 0) ≤
      nearby G A (fun v => if v = x then B v - 2 else if v = f then B v + 1 else if P v then B v - 1 else B v) f w' :=
    total_le_total fun t _ => by
      by_cases h : 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x ∨ 4 ≤ B x)
      · have tf : t ≠ f := adj_ne h.2.1
        rw [if_pos h]
        by_cases tx : t = x
        · subst tx
          have b4 : 4 ≤ B t := h.2.2.2.resolve_left (fun q => q rfl)
          simp only [if_true]
          rw [if_pos (show 2 ≤ B t - 2 ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, h.2.1, h.2.2.1⟩)]
          exact Nat.le_refl _
        · simp only [if_neg tx, if_neg tf]
          by_cases pt : P t
          · have ot := (hP t pt).1
            rw [if_pos pt]
            rw [if_pos (show 2 ≤ B t - 1 ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, h.2.1, h.2.2.1⟩)]
            omega
          · rw [if_neg pt]
            rw [if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' from ⟨h.1, h.2.1, h.2.2.1⟩)]
            exact Nat.le_refl _
      · rw [if_neg h]; exact Nat.zero_le _
  unfold remWeight
  omega

open Classical in
/-- **Lemma K1b (`odd_way_to_pair_cap`).**
    If a pair `x` has an odd way (through arbitrary free holes!) to another odd pair `z ∼ f` (`z ≠ x`),
    then `remWeight G A B f w' x ≤ 6` (boosting `B z / 2` by `+1`). -/
theorem odd_way_to_pair_cap (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {f w' x z : V} (fr : f ≠ r) (fw' : G.adj f w') (w'r : G.adj w' r)
    (zf : G.adj z f) (zw' : z ≠ w') (pz : 2 ≤ B z) (oz : B z % 2 = 1)
    (xz : x ≠ z) (xf : x ≠ f) (px : 2 ≤ B x) (ef : B f % 2 = 0)
    (w : Way G (fun v => B v % 2 = 1) z x) :
    remWeight G A B f w' x ≤ 6 := by
  obtain ⟨P, hP, lost⟩ := odd_walk_in bad br (S := fun v => B v % 2 = 1) (fun _ h => h) xz px w
  have rx : r ≠ x := fun q => by rw [← q, br] at px; omega
  have rz : r ≠ z := fun q => by rw [← q, br] at pz; omega
  have nf : ¬ P f := fun h => by have := (hP f h).1; omega
  have zf' : z ≠ f := adj_ne zf
  have law := load_law lost (by simp [rx, rz, br]) fr fw' w'r
  simp only [if_neg xf.symm, if_neg zf'.symm, if_neg nf] at law
  have hgain : total G.verts (fun t =>
      (if 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x ∨ 4 ≤ B x) then
        A t + (if t = x then B t - 2 else B t) / 2
      else 0) + if t = z then 1 else 0) ≤
      nearby G A (fun v => if v = x then B v - 2 else if v = z then B v + 1 else if P v then B v - 1 else B v) f w' :=
    total_le_total fun t _ => by
      by_cases tz : t = z
      · subst tz
        have hz : 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x ∨ 4 ≤ B x) := ⟨pz, zf, zw', .inl xz.symm⟩
        simp only [if_pos hz, if_true, if_neg xz.symm]
        rw [if_pos (show 2 ≤ B t + 1 ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, zf, zw'⟩)]; omega
      · rw [if_neg tz, Nat.add_zero]
        by_cases h : 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x ∨ 4 ≤ B x)
        · rw [if_pos h]
          by_cases tx : t = x
          · subst tx
            have b4 : 4 ≤ B t := h.2.2.2.resolve_left (fun q => q rfl)
            simp only [if_true]
            rw [if_pos (show 2 ≤ B t - 2 ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, h.2.1, h.2.2.1⟩)]
            exact Nat.le_refl _
          · simp only [if_neg tx, if_neg tz]
            by_cases pt : P t
            · have ot := (hP t pt).1
              rw [if_pos pt]
              rw [if_pos (show 2 ≤ B t - 1 ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, h.2.1, h.2.2.1⟩)]; omega
            · rw [if_neg pt]
              rw [if_pos (show 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' from ⟨h.1, h.2.1, h.2.2.1⟩)]
              exact Nat.le_refl _
        · rw [if_neg h]; exact Nat.zero_le _
  rw [total_add, total_ite_eq G.nodup (G.complete z) 1] at hgain
  unfold remWeight
  omega

open Classical in
/-- **Lemma K2 (`odd_way_to_solid_nbr_cap`).**
    If a pair `x` has an odd way (through arbitrary free holes!) to a solid `B = 1` neighbor `z ∼ f`,
    then `remWeight G A B f w' x ≤ 5` (since `z` crosses onto `f` and adds `+2` to `2 * A f`). -/
theorem odd_way_to_solid_nbr_cap (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {f w' x z : V} (fr : f ≠ r) (fw' : G.adj f w') (w'r : G.adj w' r)
    (zf : G.adj z f) (zw' : z ≠ w') (az : 1 ≤ A z) (bz : B z = 1)
    (xf : x ≠ f) (px : 2 ≤ B x) (ef : B f % 2 = 0)
    (w : Way G (fun v => B v % 2 = 1) z x) :
    remWeight G A B f w' x ≤ 5 := by
  have xz : x ≠ z := fun q => by rw [q] at px; omega
  obtain ⟨P, hP, l1⟩ := odd_walk_in bad br (S := fun v => B v % 2 = 1) (fun _ h => h) xz px w
  have rx : r ≠ x := fun q => by rw [← q, br] at px; omega
  have rz : r ≠ z := fun q => by rw [← q, br] at bz; omega
  have nf : ¬ P f := fun h => by have := (hP f h).1; omega
  have zf' : z ≠ f := adj_ne zf
  have c := cross_loss l1 zf (T := fun _ => False) (fun _ h => h.elim)
    (by simp only [if_neg xz.symm, if_true]; omega)
  let A' : Board V := fun v => (if v = z then 0 else A v) + if v = f then 1 else 0
  let B' : Board V := fun v => if v = z then 0 else if v = x then B v - 2 else if v = z then B v + 1 else if P v then B v - 1 else B v
  have c' : ¬ Solves (Cart G K2Graph) (two A' B') (r, 0) := fun h =>
    c (prism_mono (fun v => by simp only [A', or_false]; exact Nat.le_refl _)
      (fun v => by simp only [B', or_false]; exact Nat.le_refl _) h)
  have law := load_law c' (by simp [B', rz, rx, br]) fr fw' w'r
  have af_eq : A' f = A f + 1 := by simp [A', zf'.symm]
  have aw'_eq : A' w' = A w' := by simp [A', zw'.symm, (adj_ne fw').symm]
  have bf_eq : B' f = B f := by simp [B', zf'.symm, xf.symm, nf]
  rw [af_eq, aw'_eq, bf_eq] at law
  have hsum : total G.verts (fun t =>
      if 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x ∨ 4 ≤ B x) then
        A t + (if t = x then B t - 2 else B t) / 2
      else 0) ≤ nearby G A' B' f w' := total_le_total fun t _ => by
    by_cases h : 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x ∨ 4 ≤ B x)
    · have tz : t ≠ z := fun q => by rw [q] at h; omega
      have tf : t ≠ f := adj_ne h.2.1
      rw [if_pos h]
      have hat : A' t = A t := by simp [A', tz, tf]
      by_cases tx : t = x
      · subst tx
        have b4 : 4 ≤ B t := h.2.2.2.resolve_left (fun q => q rfl)
        have hbt : B' t = B t - 2 := by simp [B', tz]
        simp only [if_true]
        rw [if_pos (show 2 ≤ B' t ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, h.2.1, h.2.2.1⟩), hat, hbt]
        exact Nat.le_refl _
      · simp only [if_neg tx]
        by_cases pt : P t
        · have ot := (hP t pt).1
          have hbt : B' t = B t - 1 := by simp [B', tz, tx, pt]
          rw [if_pos (show 2 ≤ B' t ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, h.2.1, h.2.2.1⟩), hat, hbt]; omega
        · have hbt : B' t = B t := by simp [B', tz, tx, pt]
          rw [if_pos (show 2 ≤ B' t ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, h.2.1, h.2.2.1⟩), hat, hbt]
          exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.zero_le _
  unfold remWeight
  omega

open Classical in
/-- **Lemma K4a (`hole_root_kill`).**
    If a free hole `q ∼ r` (`B q % 2 = 1`) is reached by an `O`-way from pair `y` AND by an
    `A ≥ 1`-way from plain pair `x` (`x ≠ y ∨ 4 ≤ B x`), then the board wins — EVEN IF the two
    ways share every single vertex! -/
theorem hole_root_kill (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {q y x : V} (qr : G.adj q r) (oq : B q % 2 = 1)
    (yq : y ≠ q) (py : 2 ≤ B y) (wy : Way G (fun v => B v % 2 = 1) q y)
    (xq : x ≠ q) (ax : 1 ≤ A x) (px : 2 ≤ B x) (hxy : x ≠ y ∨ 4 ≤ B x)
    (wx : Way G (fun v => 1 ≤ A v ∧ v ≠ r) q x) : False := by
  obtain ⟨P, hP, l1⟩ := odd_walk_in bad br (S := fun v => B v % 2 = 1) (fun _ h => h) yq py wy
  let B1 : Board V := fun v => if v = y then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v
  have b1x : 2 ≤ B1 x := by
    by_cases xy : x = y
    · subst xy
      have b4 : 4 ≤ B x := hxy.resolve_left (fun q => q rfl)
      simp only [B1, if_true]; omega
    · simp only [B1, if_neg xy, if_neg xq]
      by_cases p : P x
      · have ox := (hP x p).1; rw [if_pos p]; omega
      · rw [if_neg p]; exact px
  have b1q : 2 ≤ B1 q := by simp only [B1, if_neg yq.symm, if_true]; omega
  have l2 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single x 1)) (less B1 x 2)) (r, 0) :=
    fun h => l1 (lift1 (v := x) b1x h)
  obtain ⟨Q, _, _, l3⟩ := walk_loss l2 xq (by simp only [addBoard, single, if_true]; omega)
    (S := fun v => 1 ≤ A v ∧ v ≠ r) (fun v h => by simp only [addBoard, single]; omega) wx
  have b2q : 2 ≤ less B1 x 2 q := by simp only [less, if_neg xq.symm]; exact b1q
  refine cross_loss l3 qr (T := fun _ => False) (fun _ h => h.elim) (by simp only [if_true]; omega) (root_wins ?_)
  simp only [if_true]; omega

open Classical in
/-- **Lemma K4b (`hole_door_kill`).**
    Same as `hole_root_kill`, targeting a free hole `q ∼ w' ∼ r` adjacent to door `w'` of centre `f`
    (wins whenever `1 ≤ A w'` OR `f` keeps weight `≥ 4` on `F` after `y` and `x` each lose `2`). -/
theorem hole_door_kill (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {f w' q y x : V} {F : V → Prop}
    (fr : f ≠ r) (fw' : G.adj f w') (w'r : G.adj w' r) (ef : B f % 2 = 0)
    (qw' : G.adj q w') (oq : B q % 2 = 1) (qf : q ≠ f)
    (yq : y ≠ q) (yf : y ≠ f) (py : 2 ≤ B y) (wy : Way G (fun v => B v % 2 = 1) q y)
    (xq : x ≠ q) (xf : x ≠ f) (xw' : x ≠ w') (ax : 1 ≤ A x) (px : 2 ≤ B x) (hxy : x ≠ y ∨ 4 ≤ B x)
    (wx : Way G (fun v => 1 ≤ A v ∧ v ≠ r ∧ v ≠ f ∧ v ≠ w' ∧ ¬ F v) q x)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ t ≠ q ∧ t ≠ x ∧ (t = y → 4 ≤ B y))
    (hwin : 1 ≤ A w' ∨
      4 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + (if t = y then B t - 2 else B t) / 2 else 0)) :
    False := by
  obtain ⟨P, hP, l1⟩ := odd_walk_in bad br (S := fun v => B v % 2 = 1) (fun _ h => h) yq py wy
  let B1 : Board V := fun v => if v = y then B v - 2 else if v = q then B v + 1 else if P v then B v - 1 else B v
  have b1x : 2 ≤ B1 x := by
    by_cases xy : x = y
    · subst xy
      have b4 : 4 ≤ B x := hxy.resolve_left (fun q => q rfl)
      simp only [B1, if_true]; omega
    · simp only [B1, if_neg xy, if_neg xq]
      by_cases p : P x
      · have ox := (hP x p).1; rw [if_pos p]; omega
      · rw [if_neg p]; exact px
  have b1q : 2 ≤ B1 q := by simp only [B1, if_neg yq.symm, if_true]; omega
  have l2 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single x 1)) (less B1 x 2)) (r, 0) :=
    fun h => l1 (lift1 (v := x) b1x h)
  obtain ⟨Q, hQ, _, l3⟩ := walk_loss l2 xq (by simp only [addBoard, single, if_true]; omega)
    (S := fun v => 1 ≤ A v ∧ v ≠ r ∧ v ≠ f ∧ v ≠ w' ∧ ¬ F v)
    (fun v h => by simp only [addBoard, single]; omega) wx
  have b2q : 2 ≤ less B1 x 2 q := by simp only [less, if_neg xq.symm]; exact b1q
  have c := cross_loss l3 qw' (T := fun _ => False) (fun _ h => h.elim) (by simp only [if_true]; omega)
  let A3 : Board V := fun v => (if v = q then 0 else (if Q v then 0 else addBoard A (single x 1) v) + if v = q then 1 else 0) + if v = w' then 1 else 0
  let B3 : Board V := fun v => if v = q then 0 else less B1 x 2 v
  have c' : ¬ Solves (Cart G K2Graph) (two A3 B3) (r, 0) := fun h =>
    c (prism_mono (fun v => by simp only [A3, or_false]; exact Nat.le_refl _)
      (fun v => by simp only [B3, or_false]; exact Nat.le_refl _) h)
  have rq : r ≠ q := fun h => by rw [← h, br] at oq; omega
  have rx : r ≠ x := fun h => by rw [← h, br] at px; omega
  have ry : r ≠ y := fun h => by rw [← h, br] at py; omega
  have nPr : ¬ P r := fun h => by have := (hP r h).1; omega
  have b3r : B3 r = 0 := by simp [B3, less, B1, rq, rx, ry, nPr, br]
  have nQw' : ¬ Q w' := fun h => (hQ w' h).elim xw'.symm fun s => s.2.2.2.1 rfl
  have qw'ne : q ≠ w' := adj_ne qw'
  have aw'3 : A3 w' = A w' + 1 := by simp [A3, qw'ne.symm, nQw', addBoard, single, xw'.symm]
  rcases hwin with haw1 | four
  · have dl := door_law c' b3r w'r
    rw [aw'3] at dl; omega
  · have law := load_law c' b3r fr fw' w'r
    have nQf : ¬ Q f := fun h => (hQ f h).elim xf.symm fun s => s.2.2.1 rfl
    have nPf : ¬ P f := fun h => by have := (hP f h).1; omega
    have fw'ne : f ≠ w' := adj_ne fw'
    have af3 : A3 f = A f := by simp [A3, qf.symm, nQf, addBoard, single, xf.symm, fw'ne]
    have bf3 : B3 f = B f := by simp [B3, qf.symm, less, xf.symm, B1, yf.symm, nPf]
    rw [af3, bf3, aw'3] at law
    have hsum : total G.verts (fun t => if F t then A t + (if t = y then B t - 2 else B t) / 2 else 0) ≤
        nearby G A3 B3 f w' := total_le_total fun t _ => by
      by_cases h : F t
      · have ht := hF t h
        have nQt : ¬ Q t := fun k => (hQ t k).elim ht.2.2.2.2.1 fun s => s.2.2.2.2 h
        have hat : A3 t = A t := by simp [A3, ht.2.2.2.1, nQt, addBoard, single, ht.2.2.2.2.1, ht.2.2.1]
        rw [if_pos h]
        by_cases ty : t = y
        · subst ty
          have b4 := ht.2.2.2.2.2 rfl
          have hbt : B3 t = B t - 2 := by simp [B3, ht.2.2.2.1, less, ht.2.2.2.2.1, B1]
          simp only [if_true]
          rw [if_pos (show 2 ≤ B3 t ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, ht.2.1, ht.2.2.1⟩), hat, hbt]
          exact Nat.le_refl _
        · simp only [if_neg ty]
          by_cases pt : P t
          · have ot := (hP t pt).1
            have hbt : B3 t = B t - 1 := by simp [B3, ht.2.2.2.1, less, ht.2.2.2.2.1, B1, ty, pt]
            rw [if_pos (show 2 ≤ B3 t ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, ht.2.1, ht.2.2.1⟩), hat, hbt]; omega
          · have hbt : B3 t = B t := by simp [B3, ht.2.2.2.1, less, ht.2.2.2.2.1, B1, ty, pt]
            rw [if_pos (show 2 ≤ B3 t ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, ht.2.1, ht.2.2.1⟩), hat, hbt]
            exact Nat.le_refl _
      · rw [if_neg h]; exact Nat.zero_le _
    omega

open Classical in
/-- **Lemma K4c (`stack_send_11`).**
    Any stack `y` with `(1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y` sends `(1, 1)` along any solid way `w` to `z`
    (provided either `1 ≤ A y ∧ 4 ≤ B y`, OR `w` has at least one inner solid vertex, i.e. `¬ G.adj y z`
    or `w` passes through `S`), producing a losing board with `A' z = A z + 1, B' z = B z + 1` spending
    only `P ⊆ {y} ∪ S`. Proved in one shot via `biFlow_iff`. -/
theorem stack_send_11 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {y z : V} (yz : y ≠ z) (yr : y ≠ r) (hy : (1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ y ∧ v ≠ z ∧ v ≠ r)
    (w : Way G S z y) (hlen : (1 ≤ A y ∧ 4 ≤ B y) ∨ ¬ G.adj y z) :
    ∃ P : V → Prop, (∀ v, P v → v = y ∨ S v) ∧ ¬ P z ∧
      ¬ Solves (Cart G K2Graph)
        (two (fun v => (if P v then 0 else A v) + if v = z then 1 else 0)
             (fun v => (if P v then 0 else B v) + if v = z then 1 else 0)) (r, 0) := by
  obtain ⟨l, W⟩ := w.lane yz
  let P : V → Prop := fun v => v = y ∨ 0 < outOf G l v
  have hP : ∀ v, P v → v = y ∨ S v := fun v h => h.elim .inl (W.on v)
  have nPz : ¬ P z := fun h => h.elim yz.symm fun k => by have := W.stop; omega
  have nPr : ¬ P r := fun h => h.elim yr.symm fun k => (W.on r k).elim yr.symm fun s => (hS r s).2.2.2.2 rfl
  have out_r : outOf G l r = 0 := Nat.eq_zero_of_not_pos fun k => nPr (.inr k)
  refine ⟨P, hP, nPz, fun win => bad ?_⟩
  obtain ⟨m0, m1, F⟩ := biFlow_iff.1 win
  by_cases hplain : 1 ≤ A y ∧ 4 ≤ B y
  · obtain ⟨ay1, by4⟩ := hplain
    -- Plain stack `(1, 4+)`: add `l` to BOTH `m0` and `m1`!
    refine biFlow_iff.2 ⟨addArcs m0 l, addArcs m1 l,
      fun a b h => by
        by_cases q : 0 < m0 a b
        · exact F.adj0 a b q
        · exact W.adj a b (by simp only [addArcs] at h; omega),
      fun a b h => by
        by_cases q : 0 < m1 a b
        · exact F.adj1 a b q
        · exact W.adj a b (by simp only [addArcs] at h; omega),
      fun b => by have := F.stop0 b; have := le_out (G := G) l r b; simp only [addArcs]; omega,
      fun b => by have := F.stop1 b; have := le_out (G := G) l r b; simp only [addArcs]; omega,
      ?_, fun v vr => ?_, fun v vr => ?_⟩
    · have fh := F.hit; have wb := W.bal r; rw [into_addArcs, into_addArcs]
      by_cases rz : r = z
      · subst rz; simp only [if_neg nPr, if_true] at fh; rw [if_pos rfl, if_neg yr.symm] at wb; omega
      · simp only [if_neg nPr, if_neg rz] at fh; omega
    all_goals
      have f0 := F.bal0 v vr; have f1 := F.bal1 v vr
      have wb := W.bal v; have wo := W.one v
      rw [outOf_addArcs, outOf_addArcs, into_addArcs, into_addArcs]
      by_cases vy : v = y
      · subst vy
        have py' : P v := .inl rfl
        simp only [if_pos py', if_neg yz] at f0 f1
        rw [if_neg yz, if_pos rfl] at wb; omega
      · by_cases vz : v = z
        · subst vz
          have wst := W.stop
          simp only [if_neg nPz, if_true] at f0 f1
          rw [if_pos rfl, if_neg vy] at wb; omega
        · rw [if_neg vz, if_neg vy] at wb
          by_cases pv : P v
          · have sv : S v := (hP v pv).resolve_left vy
            have hs := hS v sv
            simp only [if_pos pv, if_neg vz] at f0 f1; omega
          · have o0 : outOf G l v = 0 := Nat.eq_zero_of_not_pos fun k => pv (.inr k)
            simp only [if_neg pv, if_neg vz] at f0 f1; omega
  · -- Bare stack `6 ≤ B y` with length ≥ 2: send `3` from `y` in `m1`, then `(1, 1)` along the rest!
    have by6 : 6 ≤ B y := hy.resolve_left hplain
    have nadj : ¬ G.adj y z := hlen.resolve_left hplain
    let l0 : Arcs V := fun a b => if a = y then 0 else l a b
    let l1 : Arcs V := fun a b => if a = y then 3 * l a b else l a b
    have out_l0 : ∀ v, outOf G l0 v = if v = y then 0 else outOf G l v := fun v => by
      by_cases vy : v = y
      · subst vy; rw [if_pos rfl]; exact total_zero_of_all_zero fun b _ => by simp [l0]
      · rw [if_neg vy]; exact total_congr fun b _ => by simp [l0, vy]
    have out_l1 : ∀ v, outOf G l1 v = if v = y then 3 * outOf G l v else outOf G l v := fun v => by
      by_cases vy : v = y
      · subst vy; rw [if_pos rfl]; unfold outOf
        have h3 : ∀ xs : List V, total xs (fun b => 3 * l v b) = 3 * total xs (fun b => l v b) := by
          intro xs; induction xs with
          | nil => rfl
          | cons a t ih => simp only [total] at *; omega
        have eq : total G.verts (fun b => l1 v b) = total G.verts (fun b => 3 * l v b) :=
          total_congr fun b _ => by simp [l1]
        rw [eq, h3]
      · rw [if_neg vy]; exact total_congr fun b _ => by simp [l1, vy]
    have in_l0 : ∀ v, into G l0 v + l y v = into G l v := fun v => by
      have eq := total_ite_eq G.nodup (G.complete y) (l y v)
      rw [← eq]; unfold into; rw [← total_add]
      exact total_congr fun a _ => by by_cases h : a = y <;> simp [l0, h]
    have in_l1 : ∀ v, into G l1 v = into G l v + 2 * l y v := fun v => by
      have eq := total_ite_eq G.nodup (G.complete y) (2 * l y v)
      rw [← eq]; unfold into; rw [← total_add]
      exact total_congr fun a _ => by by_cases h : a = y <;> simp [l1, h] <;> omega
    have ly_le_in : ∀ v, l y v ≤ into G l v := fun v =>
      le_total_of_mem (f := fun a => l a v) (G.complete y)
    have lyz0 : l y z = 0 := Nat.eq_zero_of_not_pos fun h => nadj (W.adj y z h)
    have lyr0 : l y r = 0 := Nat.eq_zero_of_not_pos fun h => by
      have := ly_le_in r; have := W.bal r
      by_cases rz : r = z
      · subst rz; exact nadj (W.adj y r h)
      · rw [if_neg rz, if_neg yr.symm] at this; omega
    refine biFlow_iff.2 ⟨addArcs m0 l0, addArcs m1 l1,
      fun a b h => by
        by_cases q : 0 < m0 a b
        · exact F.adj0 a b q
        · have : 0 < l0 a b := by simp only [addArcs] at h; omega
          simp only [l0] at this; split at this
          · omega
          · exact W.adj a b this,
      fun a b h => by
        by_cases q : 0 < m1 a b
        · exact F.adj1 a b q
        · have : 0 < l1 a b := by simp only [addArcs] at h; omega
          simp only [l1] at this; split at this
          · exact W.adj a b (by omega)
          · exact W.adj a b this,
      fun b => by
        have := F.stop0 b; have hle := le_out (G := G) l0 r b
        rw [out_l0, if_neg yr.symm, out_r] at hle; simp only [addArcs]; omega,
      fun b => by
        have := F.stop1 b; have hle := le_out (G := G) l1 r b
        rw [out_l1, if_neg yr.symm, out_r] at hle; simp only [addArcs]; omega,
      ?_, fun v vr => ?_, fun v vr => ?_⟩
    · have fh := F.hit; have wb := W.bal r; have h0 := in_l0 r; have h1 := in_l1 r
      rw [into_addArcs, into_addArcs]
      by_cases rz : r = z
      · subst rz; simp only [if_neg nPr, if_true] at fh; rw [if_pos rfl, if_neg yr.symm] at wb; omega
      · simp only [if_neg nPr, if_neg rz] at fh; omega
    all_goals
      have f0 := F.bal0 v vr; have f1 := F.bal1 v vr
      have wb := W.bal v; have wo := W.one v
      have h0 := in_l0 v; have h1 := in_l1 v; have hly := ly_le_in v
      rw [outOf_addArcs, outOf_addArcs, into_addArcs, into_addArcs, out_l0, out_l1]
      by_cases vy : v = y
      · subst vy
        have py' : P v := .inl rfl
        simp only [if_pos py', if_neg yz] at f0 f1
        rw [if_neg yz, if_pos rfl] at wb
        simp only [if_true]; omega
      · by_cases vz : v = z
        · subst vz
          have wst := W.stop
          simp only [if_neg nPz, if_true] at f0 f1
          rw [if_pos rfl, if_neg vy] at wb
          simp only [if_neg vy]; omega
        · rw [if_neg vz, if_neg vy] at wb
          simp only [if_neg vy]
          by_cases pv : P v
          · have sv : S v := (hP v pv).resolve_left vy
            have hs := hS v sv
            simp only [if_pos pv, if_neg vz] at f0 f1; omega
          · have o0 : outOf G l v = 0 := Nat.eq_zero_of_not_pos fun k => pv (.inr k)
            simp only [if_neg pv, if_neg vz] at f0 f1; omega

open Classical in
/-- Direct edge version of `stack_send_11` for a bare stack `6 ≤ B y` adjacent to `z`:
    sends `3` donor pebbles along `y ∼ z`, leaving `B' z = B z + 3` while spending only `y`. -/
theorem stack_send_3 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {y z : V} (yz : G.adj y z) (yr : y ≠ r) (by6 : 6 ≤ B y) :
    ¬ Solves (Cart G K2Graph)
      (two (fun v => if v = y then 0 else A v)
           (fun v => (if v = y then 0 else B v) + if v = z then 3 else 0)) (r, 0) := by
  intro win
  obtain ⟨m0, m1, F⟩ := biFlow_iff.1 win
  have ne : y ≠ z := adj_ne yz
  refine bad (biFlow_iff.2 ⟨m0, addArcs m1 (copies 3 y z), F.adj0,
    fun a b h => by
      by_cases q : 0 < m1 a b
      · exact F.adj1 a b q
      · exact copies_adj (n := 3) yz (by simp only [addArcs] at h; omega),
    F.stop0,
    fun b => by simp only [addArcs, F.stop1 b, copies_stop yr],
    ?_, fun v vr => ?_, fun v vr => ?_⟩)
  · have fh := F.hit; rw [into_addArcs, into_copies]
    by_cases rz : r = z
    · subst rz; simp only [if_neg yr.symm, if_true] at fh ⊢; omega
    · simp only [if_neg yr.symm, if_neg rz] at fh ⊢; omega
  all_goals
    have f0 := F.bal0 v vr; have f1 := F.bal1 v vr
    rw [outOf_addArcs, into_addArcs, out_copies, into_copies]
    by_cases vy : v = y
    · subst vy; simp only [if_true, if_neg ne] at f0 f1 ⊢; omega
    · by_cases vz : v = z
      · subst vz; simp only [if_neg vy, if_true] at f0 f1 ⊢; omega
      · simp only [if_neg vy, if_neg vz] at f0 f1 ⊢; omega

open Classical in
/-- **Theorem S1 (`stack_to_door_kill`).**
    A stack `y` with `(1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y` has NO solid way to a door `w' ∼ r`
    of a disjoint `Heavy` centre `f` (even if `W(f) = 2` or `3`!) or a C-site door `1 ≤ A w'`. -/
theorem stack_to_door_kill (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {f w' y : V} (fr : f ≠ r) (fw' : G.adj f w') (w'r : G.adj w' r)
    (yw' : y ≠ w') (nyw' : ¬ G.adj y w') (hy : (1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ y ∧ v ≠ w' ∧ v ≠ r)
    (w : Way G S w' y)
    (hheavy : 1 ≤ A w' ∨
      ∃ W : Board V, leBoard W B ∧ Delivers G W f 2 ∧ W y = 0 ∧ W w' = 0 ∧ ∀ v, S v → W v = 0) : False := by
  have yr : y ≠ r := fun h => by rcases hy with ⟨_, h4⟩ | h6 <;> rw [h, br] at * <;> omega
  obtain ⟨P, hP, nPw', l1⟩ := stack_send_11 bad yw' yr hy hS w (.inr nyw')
  rcases hheavy with aw1 | ⟨W, hle, hd, wy0, ww'0, wS0⟩
  · have dl := door_law l1 (by
      have nPr : ¬ P r := fun h => (hP r h).elim yr.symm fun s => (hS r s).2.2.2.2 rfl
      simp [nPr, (adj_ne w'r).symm, br]) w'r
    simp only [if_neg nPw', if_true] at dl; omega
  · have l2 := heavy_to_neighbor l1 (W := W) (y := f) (z := w') (fun v => by
      by_cases pv : P v
      · rcases hP v pv with rfl | sv
        · rw [wy0]; exact Nat.zero_le _
        · rw [wS0 v sv]; exact Nat.zero_le _
      · dsimp only; rw [if_neg pv]; have := hle v; omega) hd fw'
    have nPr : ¬ P r := fun h => (hP r h).elim yr.symm fun s => (hS r s).2.2.2.2 rfl
    have dl := door_law l2 (by simp [nPr, (adj_ne w'r).symm, br]) w'r
    simp only [if_neg nPw', if_true, ww'0] at dl; omega

open Classical in
/-- Any stack `y` with `(1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y` has NO solid way (even length 1!) to a free hole `q ∼ r`. -/
theorem stack_to_hole_root_kill (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {q y : V} (qr : G.adj q r) (oq : B q % 2 = 1) (yq : y ≠ q)
    (hy : (1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ y ∧ v ≠ q ∧ v ≠ r)
    (w : Way G S q y) : False := by
  have yr : y ≠ r := fun h => by rcases hy with ⟨_, h4⟩ | h6 <;> rw [h, br] at * <;> omega
  by_cases hlen : (1 ≤ A y ∧ 4 ≤ B y) ∨ ¬ G.adj y q
  · obtain ⟨P, _, nPq, l1⟩ := stack_send_11 bad yq yr hy hS w hlen
    refine cross_loss l1 qr (T := fun _ => False) (fun _ h => h.elim)
      (by simp only [if_neg nPq, if_true]; omega) (root_wins ?_)
    simp only [if_true]; omega
  · have hyq : G.adj y q := Classical.byContradiction fun h => hlen (.inr h)
    have by6 : 6 ≤ B y := hy.elim (fun h => (hlen (.inl h)).elim) id
    have l1 := stack_send_3 bad hyq yr by6
    refine cross_loss l1 qr (T := fun _ => False) (fun _ h => h.elim)
      (by simp only [if_neg yq.symm, if_true]; omega) (root_wins ?_)
    simp only [if_true]; omega

open Classical in
/-- Any stack `y` with `(1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y` has NO solid way (even length 1!) to a free hole
    `q ∼ w' ∼ r` when `1 ≤ A w'` or `f` keeps weight `≥ 4` on `F` disjoint from `{y} ∪ S`. -/
theorem stack_to_hole_door_kill (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {f w' q y : V} {F : V → Prop}
    (fr : f ≠ r) (fw' : G.adj f w') (w'r : G.adj w' r) (qw' : G.adj q w')
    (oq : B q % 2 = 1) (qf : q ≠ f) (yq : y ≠ q) (yf : y ≠ f) (yw' : y ≠ w')
    (hy : (1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ y ∧ v ≠ q ∧ v ≠ r ∧ v ≠ f ∧ v ≠ w' ∧ ¬ F v)
    (w : Way G S q y)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ t ≠ q ∧ t ≠ y)
    (hwin : 1 ≤ A w' ∨ 4 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + B t / 2 else 0)) :
    False := by
  have yr : y ≠ r := fun h => by rcases hy with ⟨_, h4⟩ | h6 <;> rw [h, br] at * <;> omega
  have rq : r ≠ q := fun h => by rw [← h, br] at oq; omega
  have qw'ne : q ≠ w' := adj_ne qw'
  have fw'ne : f ≠ w' := adj_ne fw'
  have finish : ∀ (A1 B1 : Board V), ¬ Solves (Cart G K2Graph) (two A1 B1) (r, 0) →
      B1 r = 0 → 4 ≤ 2 * A1 q + B1 q → A1 w' = A w' → A1 f = A f → B1 f = B f →
      (∀ t, F t → A1 t = A t ∧ B1 t = B t) → False := by
    intro A1 B1 l1 b1r q4 aw1 af1 bf1 hFt
    have c := cross_loss l1 qw' (T := fun _ => False) (fun _ h => h.elim) (by omega)
    let A2 : Board V := fun v => (if v = q then 0 else A1 v) + if v = w' then 1 else 0
    let B2 : Board V := fun v => if v = q then 0 else B1 v
    have c' : ¬ Solves (Cart G K2Graph) (two A2 B2) (r, 0) := fun h =>
      c (prism_mono (fun v => by simp only [A2, or_false]; exact Nat.le_refl _)
        (fun v => by simp only [B2, or_false]; exact Nat.le_refl _) h)
    have b2r : B2 r = 0 := by simp [B2, rq, b1r]
    have aw2 : A2 w' = A w' + 1 := by simp [A2, qw'ne.symm, aw1]
    rcases hwin with haw1 | four
    · have dl := door_law c' b2r w'r; rw [aw2] at dl; omega
    · have law := load_law c' b2r fr fw' w'r
      have af2 : A2 f = A f := by simp [A2, qf.symm, fw'ne, af1]
      have bf2 : B2 f = B f := by simp [B2, qf.symm, bf1]
      rw [af2, bf2, aw2] at law
      have hsum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A2 B2 f w' :=
        total_le_total fun t _ => by
          by_cases h : F t
          · have ht := hF t h; obtain ⟨hat, hbt⟩ := hFt t h
            rw [if_pos h]
            have ha2 : A2 t = A t := by simp [A2, ht.2.2.2.1, ht.2.2.1, hat]
            have hb2 : B2 t = B t := by simp [B2, ht.2.2.2.1, hbt]
            rw [if_pos (show 2 ≤ B2 t ∧ G.adj t f ∧ t ≠ w' from ⟨by omega, ht.2.1, ht.2.2.1⟩), ha2, hb2]
            exact Nat.le_refl _
          · rw [if_neg h]; exact Nat.zero_le _
      omega
  by_cases hlen : (1 ≤ A y ∧ 4 ≤ B y) ∨ ¬ G.adj y q
  · obtain ⟨P, hP, nPq, l1⟩ := stack_send_11 bad yq yr hy
      (fun v s => ⟨(hS v s).1, (hS v s).2.1, (hS v s).2.2.1, (hS v s).2.2.2.1, (hS v s).2.2.2.2.1⟩) w hlen
    have nPr : ¬ P r := fun h => (hP r h).elim yr.symm fun s => (hS r s).2.2.2.2.1 rfl
    have nPf : ¬ P f := fun h => (hP f h).elim yf.symm fun s => (hS f s).2.2.2.2.2.1 rfl
    have nPw' : ¬ P w' := fun h => (hP w' h).elim yw'.symm fun s => (hS w' s).2.2.2.2.2.2.1 rfl
    refine finish _ _ l1 (by simp [nPr, rq, br]) (by simp only [if_neg nPq, if_true]; omega)
      (by simp [nPw', qw'ne.symm]) (by simp [nPf, qf.symm]) (by simp [nPf, qf.symm]) fun t ht => ?_
    have nPt : ¬ P t := fun h => (hP t h).elim (hF t ht).2.2.2.2 fun s => (hS t s).2.2.2.2.2.2.2 ht
    exact ⟨by simp [nPt, (hF t ht).2.2.2.1], by simp [nPt, (hF t ht).2.2.2.1]⟩
  · have hyq : G.adj y q := Classical.byContradiction fun h => hlen (.inr h)
    have by6 : 6 ≤ B y := hy.elim (fun h => (hlen (.inl h)).elim) id
    have l1 := stack_send_3 bad hyq yr by6
    refine finish _ _ l1 (by simp [yr.symm, rq, br]) (by simp only [if_neg yq.symm, if_true]; omega)
      (by simp [yw'.symm]) (by simp [yf.symm]) (by simp [yf.symm, qf.symm]) fun t ht =>
      ⟨by simp [(hF t ht).2.2.2.2], by simp [(hF t ht).2.2.2.2, (hF t ht).2.2.2.1]⟩

open Classical in
/-- Any stack `y` with `(1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y` has NO solid way (with length ≥ 2 or `1 ≤ A y ∧ 4 ≤ B y`)
    to a centre `f` (`f ∼ w' ∼ r`) whose disjoint weight on `F` is `≥ 5` (`5 + 3 = 8 > 7`). -/
theorem stack_to_centre_kill (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {f w' y : V} {F : V → Prop}
    (fr : f ≠ r) (fw' : G.adj f w') (w'r : G.adj w' r) (yf : y ≠ f) (yw' : y ≠ w')
    (hy : (1 ≤ A y ∧ 4 ≤ B y) ∨ 6 ≤ B y)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ y ∧ v ≠ f ∧ v ≠ r ∧ v ≠ w' ∧ ¬ F v)
    (w : Way G S f y) (hlen : (1 ≤ A y ∧ 4 ≤ B y) ∨ ¬ G.adj y f)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ t ≠ y)
    (five : 5 ≤ 2 * A f + B f + 4 * min 1 (A w') + total G.verts (fun t => if F t then A t + B t / 2 else 0)) :
    False := by
  have yr : y ≠ r := fun h => by rcases hy with ⟨_, h4⟩ | h6 <;> rw [h, br] at * <;> omega
  obtain ⟨P, hP, nPf, l1⟩ := stack_send_11 bad yf yr hy
    (fun v s => ⟨(hS v s).1, (hS v s).2.1, (hS v s).2.2.1, (hS v s).2.2.2.1, (hS v s).2.2.2.2.1⟩) w hlen
  have nPr : ¬ P r := fun h => (hP r h).elim yr.symm fun s => (hS r s).2.2.2.2.1 rfl
  have nPw' : ¬ P w' := fun h => (hP w' h).elim yw'.symm fun s => (hS w' s).2.2.2.2.2.1 rfl
  have law := load_law l1 (by simp [nPr, fr.symm, br]) fr fw' w'r
  have fw'ne : f ≠ w' := adj_ne fw'
  simp only [if_neg nPf, if_neg nPw', if_true, if_neg fw'ne.symm, Nat.add_zero] at law
  have hsum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤
      nearby G (fun v => (if P v then 0 else A v) + if v = f then 1 else 0)
               (fun v => (if P v then 0 else B v) + if v = f then 1 else 0) f w' :=
    total_le_total fun t _ => by
      by_cases h : F t
      · have ht := hF t h
        have tf : t ≠ f := adj_ne ht.2.1
        have nPt : ¬ P t := fun k => (hP t k).elim ht.2.2.2 fun s => (hS t s).2.2.2.2.2.2 h
        rw [if_pos h]
        rw [if_pos (show 2 ≤ (if P t then 0 else B t) + (if t = f then 1 else 0) ∧ G.adj t f ∧ t ≠ w'
          from ⟨by simp [nPt, tf, ht.1], ht.2.1, ht.2.2.1⟩)]
        simp [nPt, tf]
      · rw [if_neg h]; exact Nat.zero_le _
  omega

/-! ## 3. Shared-Door (`w = w'`) Universal Eliminations -/

open Classical in
/-- **Theorem C1 (`shared_door_no_even_pile`).**
    If `e` and `f` share a door `w ∼ r`, then `B e = 0 ∧ B f = 0` (since an even pile `B e = 2`
    delivers 1 to `w` for mass 2 while `f` holds ≥ 4 odd pairs disjoint from `e` delivering 1 to `w`
    for mass 4, total mass `6 < 8`). -/
theorem shared_door_no_even_pile {c : Connected G} (L : SixLoss G c r A B) {e f w : V}
    (C : TwoCentres G r B e f) (ew : G.adj e w) (fw : G.adj f w) (wr : G.adj w r) :
    B e = 0 ∧ B f = 0 := by
  have one_side : ∀ {e f : V}, TwoCentres G r B e f → G.adj e w → G.adj f w → B e = 0 := by
    intro e f C ew fw
    apply Classical.byContradiction; intro nz
    have be2 : 2 ≤ B e := by have := C.ee; omega
    have nbf2 : ¬ 2 ≤ B f := fun bf2 => near_not_both_piles L C (.inr ⟨w, ew, wr⟩) (.inr ⟨w, fw, wr⟩) ⟨be2, bf2⟩
    have bf0 : B f = 0 := by have := C.ef; omega
    obtain ⟨he1, he2⟩ := near_even_pile_cap L C.er C.ee (.inr ⟨w, ew, wr⟩)
    have he_sum := he2 be2
    have hsum := pairSum_le_centres L C
    have h6 := L.six
    have hf_sum : 3 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) := by omega
    have hf_ne : 2 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f ∧ t ≠ e then B t / 2 else 0) := by
      have hsplit : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) ≤
          total G.verts (fun t => (if 2 ≤ B t ∧ G.adj t f ∧ t ≠ e then B t / 2 else 0) +
            if t = e then B e / 2 else 0) := total_le_total fun t _ => by
        by_cases h : 2 ≤ B t ∧ G.adj t f
        · by_cases te : t = e
          · subst te; rw [if_pos h, if_pos rfl]; omega
          · rw [if_pos h, if_pos ⟨h.1, h.2, te⟩, if_neg te]; omega
        · rw [if_neg h]; exact Nat.zero_le _
      rw [total_add, total_ite_eq G.nodup (G.complete e) (B e / 2)] at hsplit; omega
    rcases two_pairs_of_sum_ge_two (G := G) (B := B) (P := fun t => 2 ≤ B t ∧ G.adj t f ∧ t ≠ e) hf_ne with
      ⟨t, ⟨pt, tf, te⟩, bt4⟩ | ⟨t1, t2, n12, ⟨p1, a1, e1⟩, ⟨p2, a2, e2⟩, _, _⟩
    · refine L.cost.two (W := addBoard (single e 2) (single t 4)) (fun v => ?_) wr
        (plus_two (pass_one ew (lone e 2)) (pass_one fw (pass_two tf (lone t 4))))
        (by rw [mass_add, mass_single, mass_single]; omega)
      simp only [addBoard, single]
      by_cases h1 : v = e
      · subst h1; simp [te.symm]; omega
      · by_cases h2 : v = t
        · subst h2; simp [h1]; omega
        · simp [h1, h2]
    · refine L.cost.two (W := addBoard (single e 2) (addBoard (single t1 2) (single t2 2))) (fun v => ?_) wr
        (plus_two (pass_one ew (lone e 2)) (pass_one fw (plus_two (pass_one a1 (lone t1 2)) (pass_one a2 (lone t2 2)))))
        (by rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega)
      simp only [addBoard, single]
      by_cases h0 : v = e
      · subst h0; simp [e1.symm, e2.symm]; omega
      · by_cases h1 : v = t1
        · subst h1; simp [h0, n12]; omega
        · by_cases h2 : v = t2
          · subst h2; simp [h0, h1]; omega
          · simp [h0, h1, h2]
  exact ⟨one_side C ew fw, one_side C.symm fw ew⟩

open Classical in
/-- **Subcase I.1 (`shared_door_not_csite`).**
    A shared door `w ∼ r` (`e ∼ w`, `f ∼ w`) can NEVER be a C-site (`A w = 0`)!
    Proof: `A w = 1` forces `A e = A f = 0`, `B e = B f = 0`, `nearby e w = nearby f w = 3` (disjoint!),
    so disjoint `W_e, W_f` deliver `2` donor pebbles to `w` where `A w = 1`, winning via `lift1` + `hop0`. -/
theorem shared_door_not_csite {c : Connected G}
    (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) {e f w : V} (C : TwoCentres G r B e f)
    (ew : G.adj e w) (fw : G.adj f w) (wr : G.adj w r) (bw : B w = 0) :
    A w = 0 := by
  apply Classical.byContradiction; intro nz
  have aw1 : A w = 1 := by have := L.one w; omega
  obtain ⟨be0, bf0⟩ := shared_door_no_even_pile L C ew fw wr
  have ae0 := (near_csite_door_centre_zero d hk below L C (.inr ⟨w, fw, wr⟩) ew wr aw1).2
  have af0 := (near_csite_door_centre_zero d hk below L C.symm (.inr ⟨w, ew, wr⟩) fw wr aw1).2
  have le_e := load_law L.s.bad L.s.br C.er ew wr
  have le_f := load_law L.s.bad L.s.br C.fr fw wr
  rw [ae0, be0, aw1] at le_e
  rw [af0, bf0, aw1] at le_f
  -- `nearby e w ≤ 3` and `nearby f w ≤ 3`, while `pairSum B = 6` forces `3` disjoint pairs on each side!
  have hpe : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) ≤ 3 := by
    have hle : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) ≤ nearby G A B e w :=
      total_le_total fun t _ => by
        by_cases h : 2 ≤ B t ∧ G.adj t e
        · have tw : t ≠ w := fun q => by rw [q, bw] at h; omega
          rw [if_pos h, if_pos ⟨h.1, h.2, tw⟩]; omega
        · rw [if_neg h]; exact Nat.zero_le _
    omega
  have hpf : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) ≤ 3 := by
    have hle : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) ≤ nearby G A B f w :=
      total_le_total fun t _ => by
        by_cases h : 2 ≤ B t ∧ G.adj t f
        · have tw : t ≠ w := fun q => by rw [q, bw] at h; omega
          rw [if_pos h, if_pos ⟨h.1, h.2, tw⟩]; omega
        · rw [if_neg h]; exact Nat.zero_le _
    omega
  have hsum := pairSum_le_centres L C
  have h6 := L.six
  have hpe3 : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) = 3 := by omega
  have hpf3 : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) = 3 := by omega
  -- No pair is shared between `e` and `f`!
  have hdisj : ∀ t, 2 ≤ B t → G.adj t e → ¬ G.adj t f := by
    intro t pt te tf
    have hboth : pairSum G B + B t / 2 ≤
        total G.verts (fun v => if 2 ≤ B v ∧ G.adj v e then B v / 2 else 0) +
        total G.verts (fun v => if 2 ≤ B v ∧ G.adj v f then B v / 2 else 0) := by
      have eq := total_ite_eq G.nodup (G.complete t) (B t / 2)
      rw [← eq]; unfold pairSum; rw [← total_add, ← total_add]
      refine total_le_total fun v _ => ?_
      by_cases vt : v = t
      · subst vt; rw [if_pos rfl, if_pos (show 2 ≤ B v ∧ G.adj v e from ⟨pt, te⟩),
          if_pos (show 2 ≤ B v ∧ G.adj v f from ⟨pt, tf⟩)]; exact Nat.le_refl _
      · rw [if_neg vt, Nat.add_zero]
        by_cases pv : 2 ≤ B v
        · rcases sixLoss_pair_near_centre L C pv with rfl | rfl | ve | vf
          · omega
          · omega
          · rw [if_pos (show 2 ≤ B v ∧ G.adj v e from ⟨pv, ve⟩)]; omega
          · rw [if_pos (show 2 ≤ B v ∧ G.adj v f from ⟨pv, vf⟩)]; omega
        · show B v / 2 ≤ _; omega
    omega
  -- Extract disjoint `W_e` (mass ≤ 4) and `W_f` (mass ≤ 4) delivering `1 + 1 = 2` to `w` in layer 1!
  have mk_W : ∀ {c0 : V}, 2 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t c0 then B t / 2 else 0) →
      ∃ W : Board V, leBoard W B ∧ Delivers G W c0 2 ∧ ∀ v, 0 < W v → 2 ≤ B v ∧ G.adj v c0 := by
    intro c0 h2
    rcases two_pairs_of_sum_ge_two (G := G) (B := B) (P := fun t => 2 ≤ B t ∧ G.adj t c0) h2 with
      ⟨t, ⟨pt, tc⟩, bt4⟩ | ⟨t1, t2, n12, ⟨p1, a1⟩, ⟨p2, a2⟩, _, _⟩
    · exact ⟨single t 4, fun v => by unfold single; split <;> simp_all <;> omega,
        pass_two tc (lone t 4), fun v h => by unfold single at h; split at h <;> simp_all⟩
    · refine ⟨addBoard (single t1 2) (single t2 2), fun v => ?_,
        plus_two (pass_one a1 (lone t1 2)) (pass_one a2 (lone t2 2)), fun v h => ?_⟩
      · simp only [addBoard, single]
        by_cases h1 : v = t1
        · subst h1; simp [n12]; omega
        · by_cases h2 : v = t2
          · subst h2; simp [h1]; omega
          · simp [h1, h2]
      · simp only [addBoard, single] at h
        by_cases h1 : v = t1
        · subst h1; exact ⟨p1, a1⟩
        · by_cases h2 : v = t2
          · subst h2; exact ⟨p2, a2⟩
          · simp [h1, h2] at h
  obtain ⟨We, leWe, dWe, supWe⟩ := mk_W (by omega : 2 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0))
  obtain ⟨Wf, leWf, dWf, supWf⟩ := mk_W (by omega : 2 ≤ total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0))
  have l1 := heavy_to_neighbor L.s.bad leWe dWe ew
  have l2 := heavy_to_neighbor l1 (W := Wf) (y := f) (z := w) (fun v => by
    by_cases h : 0 < Wf v
    · have := supWf v h
      have zwe : We v = 0 := Nat.eq_zero_of_not_pos fun k => hdisj v (supWe v k).1 (supWe v k).2 this.2
      dsimp only; rw [zwe]; have := leWf v; omega
    · omega) dWf fw
  have bw2 : 2 ≤ ((B w - We w) + if w = w then 1 else 0) - Wf w + if w = w then 1 else 0 := by
    have zwe : We w = 0 := Nat.eq_zero_of_not_pos fun k => by have := (supWe w k).1; omega
    have zwf : Wf w = 0 := Nat.eq_zero_of_not_pos fun k => by have := (supWf w k).1; omega
    simp [zwe, zwf]
  exact l2 (lift1 (v := w) bw2 (hop0 wr (by simp [addBoard, single, aw1]) (root_wins (by simp [hop, (adj_ne wr).symm]))))

open Classical in
/-- **Fractional stack-aware `shared_door` (`shared_door_biflow`).**
    If `e ∼ w ∼ r` and `f ∼ w ∼ r` (`B e = B f = 0`), and `m0e, m1e` (to `e`) and `m0f, m1f` (to `f`)
    are valid per-site allocations from pairs delivering weight `≥ 4` to `e` and weight `≥ 4` to `f`,
    then the board wins immediately via `biFlow_iff`. -/
theorem shared_door_biflow (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {e f w : V} (ef : e ≠ f) (er : e ≠ r) (fr : f ≠ r) (ew : G.adj e w) (fw : G.adj f w) (wr : G.adj w r)
    (m0e m1e m0f m1f : V → Nat)
    (h0e : ∀ t, 0 < m0e t → G.adj t e ∧ t ≠ w ∧ t ≠ f ∧ t ≠ r)
    (h1e : ∀ t, 0 < m1e t → G.adj t e ∧ t ≠ w ∧ t ≠ f ∧ t ≠ r)
    (h0f : ∀ t, 0 < m0f t → G.adj t f ∧ t ≠ w ∧ t ≠ e ∧ t ≠ r)
    (h1f : ∀ t, 0 < m1f t → G.adj t f ∧ t ≠ w ∧ t ≠ e ∧ t ≠ r)
    (hb0 : ∀ t, 4 * (m0e t + m0f t) + 2 * (m1e t + m1f t) ≤ 2 * A t + B t)
    (hb1 : ∀ t, 2 * (m0e t + m0f t) + 4 * (m1e t + m1f t) ≤ A t + 2 * B t)
    (we4 : 4 ≤ 2 * A e + B e + 2 * total G.verts m0e + total G.verts m1e)
    (wf4 : 4 ≤ 2 * A f + B f + 2 * total G.verts m0f + total G.verts m1f) : False := by
  have ew' : e ≠ w := adj_ne ew
  have fw' : f ≠ w := adj_ne fw
  have wr' : w ≠ r := adj_ne wr
  let a0e : Arcs V := fun a b => if b = e then m0e a else 0
  let a0f : Arcs V := fun a b => if b = f then m0f a else 0
  let a1e : Arcs V := fun a b => if b = e then m1e a else 0
  let a1f : Arcs V := fun a b => if b = f then m1f a else 0
  let m0 : Arcs V := addArcs (addArcs a0e a0f) (addArcs (addArcs (copies 1 e w) (copies 1 f w)) (copies 1 w r))
  let m1 : Arcs V := addArcs a1e a1f
  have out_to : ∀ (g : V → Nat) (c0 : V) (v : V), outOf G (fun a b => if b = c0 then g a else 0) v = g v := by
    intro g c0 v; unfold outOf; exact total_ite_eq G.nodup (G.complete c0) (g v)
  have in_to : ∀ (g : V → Nat) (c0 : V) (v : V), into G (fun a b => if b = c0 then g a else 0) v =
      if v = c0 then total G.verts g else 0 := by
    intro g c0 v
    by_cases h : v = c0
    · subst h; rw [if_pos rfl]; exact total_congr fun a _ => by simp
    · rw [if_neg h]; exact total_zero_of_all_zero fun a _ => by simp [h]
  have z_at : ∀ (g : V → Nat) (c0 : V), (∀ t, 0 < g t → t ≠ c0) → g c0 = 0 := fun g c0 h =>
    Nat.eq_zero_of_not_pos fun k => h c0 k rfl
  have hm0e_e : m0e e = 0 := z_at m0e e fun t h => adj_ne (h0e t h).1
  have hm1e_e : m1e e = 0 := z_at m1e e fun t h => adj_ne (h1e t h).1
  have hm0f_e : m0f e = 0 := z_at m0f e fun t h => (h0f t h).2.2.1
  have hm1f_e : m1f e = 0 := z_at m1f e fun t h => (h1f t h).2.2.1
  have hm0e_f : m0e f = 0 := z_at m0e f fun t h => (h0e t h).2.2.1
  have hm1e_f : m1e f = 0 := z_at m1e f fun t h => (h1e t h).2.2.1
  have hm0f_f : m0f f = 0 := z_at m0f f fun t h => adj_ne (h0f t h).1
  have hm1f_f : m1f f = 0 := z_at m1f f fun t h => adj_ne (h1f t h).1
  have hm0e_w : m0e w = 0 := z_at m0e w fun t h => (h0e t h).2.1
  have hm1e_w : m1e w = 0 := z_at m1e w fun t h => (h1e t h).2.1
  have hm0f_w : m0f w = 0 := z_at m0f w fun t h => (h0f t h).2.1
  have hm1f_w : m1f w = 0 := z_at m1f w fun t h => (h1f t h).2.1
  have hm0e_r : m0e r = 0 := z_at m0e r fun t h => (h0e t h).2.2.2
  have hm1e_r : m1e r = 0 := z_at m1e r fun t h => (h1e t h).2.2.2
  have hm0f_r : m0f r = 0 := z_at m0f r fun t h => (h0f t h).2.2.2
  have hm1f_r : m1f r = 0 := z_at m1f r fun t h => (h1f t h).2.2.2
  refine bad (biFlow_iff.2 ⟨m0, m1, fun a b h => ?_, fun a b h => ?_, fun b => ?_, fun b => ?_, ?_,
    fun v vr => ?_, fun v vr => ?_⟩)
  · simp only [m0, addArcs, a0e, a0f] at h
    by_cases q1 : 0 < (if b = e then m0e a else 0)
    · split at q1
      · next hb => subst hb; exact (h0e a q1).1
      · omega
    · by_cases q2 : 0 < (if b = f then m0f a else 0)
      · split at q2
        · next hb => subst hb; exact (h0f a q2).1
        · omega
      · by_cases q3 : 0 < copies 1 e w a b
        · exact copies_adj ew q3
        · by_cases q4 : 0 < copies 1 f w a b
          · exact copies_adj fw q4
          · exact copies_adj (n := 1) wr (by omega)
  · simp only [m1, addArcs, a1e, a1f] at h
    by_cases q1 : 0 < (if b = e then m1e a else 0)
    · split at q1
      · next hb => subst hb; exact (h1e a q1).1
      · omega
    · have q2 : 0 < (if b = f then m1f a else 0) := by omega
      split at q2
      · next hb => subst hb; exact (h1f a q2).1
      · omega
  · simp only [m0, addArcs, a0e, a0f, hm0e_r, hm0f_r, copies_stop er, copies_stop fr, copies_stop wr']
    split <;> split <;> omega
  · simp only [m1, addArcs, a1e, a1f, hm1e_r, hm1f_r]
    split <;> split <;> omega
  · simp only [m0, into_addArcs, into_copies, if_true]; omega
  all_goals
    simp only [m0, m1, outOf_addArcs, into_addArcs, a0e, a0f, a1e, a1f, out_to, in_to, out_copies, into_copies]
    by_cases ve : v = e
    · subst ve
      simp only [if_true, if_neg ef, if_neg ew', if_neg er, hm0e_e, hm0f_e, hm1e_e, hm1f_e]
      omega
    · by_cases vf : v = f
      · subst vf
        simp only [if_neg ve, if_true, if_neg fw', if_neg fr, hm0e_f, hm0f_f, hm1e_f, hm1f_f]
        omega
      · by_cases vw : v = w
        · subst vw
          simp only [if_neg ve, if_neg vf, if_true, if_neg wr', hm0e_w, hm0f_w, hm1e_w, hm1f_w]
          omega
        · simp only [if_neg ve, if_neg vf, if_neg vw, if_neg vr]
          have h0 := hb0 v; have h1 := hb1 v; omega

open Classical in
/-- **`shared_door_heavy_6`.**
    When `e ∼ w ∼ r` and `f ∼ w ∼ r` (`w = w'`), if `A f = 1` and `f` has `4` donor pairs on neighbors
    disjoint from a `Heavy e` sub-board `We`, then `f` sends `(m0, m1) = (1, 1)` to `w` and `We` sends
    `m1 = 1` to `w`, giving `in0(w) = 1, in1(w) = 2` → `m0(w, r) = 1` → immediate win! -/
theorem shared_door_heavy_6 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {e f w : V} (ef : e ≠ f) (fr : f ≠ r) (ew : G.adj e w) (fw : G.adj f w) (wr : G.adj w r)
    (af1 : 1 ≤ A f) {We : Board V} (leWe : leBoard We B) (dWe : Delivers G We e 2) (we_f : We f = 0)
    (we_w : We w = 0)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t f ∧ t ≠ w ∧ t ≠ r ∧ We t = 0)
    (fourF : 4 ≤ total G.verts (fun t => if F t then B t / 2 else 0)) : False := by
  have l1 := heavy_to_neighbor bad leWe dWe ew
  let B1 : Board V := fun v => (B v - We v) + if v = w then 1 else 0
  have fw' : f ≠ w := adj_ne fw
  have wr' : w ≠ r := adj_ne wr
  let mF : Arcs V := fun a b => if F a ∧ b = f then B a / 2 else 0
  let m0 : Arcs V := addArcs (copies 1 f w) (copies 1 w r)
  let m1 : Arcs V := addArcs mF (copies 1 f w)
  have outF : ∀ v, outOf G mF v = if F v then B v / 2 else 0 := fun v => by
    by_cases h : F v
    · rw [if_pos h]
      have eq : (fun b => mF v b) = fun b => if b = f then B v / 2 else 0 := by funext b; simp only [mF, h, true_and]
      unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete f) _
    · rw [if_neg h]; exact total_zero_of_all_zero fun b _ => by simp only [mF, h, false_and, if_false]
  have inFf : into G mF f = total G.verts (fun t => if F t then B t / 2 else 0) :=
    total_congr fun t _ => by by_cases h : F t <;> simp [mF, h]
  have inFne : ∀ v, v ≠ f → into G mF v = 0 := fun v vf =>
    total_zero_of_all_zero fun a _ => by simp only [mF, vf, and_false, if_false]
  have Ff : ¬ F f := fun h => G.irrefl f (hF f h).1
  have Fw : ¬ F w := fun h => (hF w h).2.1 rfl
  have Fr : ¬ F r := fun h => (hF r h).2.2.1 rfl
  refine l1 (biFlow_iff.2 ⟨m0, m1, fun a b h => ?_, fun a b h => ?_, fun b => ?_, fun b => ?_, ?_,
    fun v vr => ?_, fun v vr => ?_⟩)
  · by_cases q : 0 < copies 1 f w a b
    · exact copies_adj fw q
    · exact copies_adj (n := 1) wr (by simp only [m0, addArcs] at h; omega)
  · by_cases q : 0 < mF a b
    · have : F a ∧ b = f := by
        simp only [mF] at q; split at q
        · assumption
        · omega
      rw [this.2]; exact (hF a this.1).1
    · exact copies_adj (n := 1) fw (by simp only [m1, addArcs] at h; omega)
  · simp only [m0, addArcs, copies_stop fr, copies_stop wr']
  · have zF : mF r b = 0 := by simp only [mF, Fr, false_and, if_false]
    simp only [m1, addArcs, zF, copies_stop fr]
  · simp only [m0, into_addArcs, into_copies, if_true]; omega
  all_goals
    simp only [m0, m1, outOf_addArcs, into_addArcs, outF, out_copies, into_copies]
    by_cases vf : v = f
    · subst vf; simp only [inFf, if_neg Ff, if_true, if_neg fw', if_neg fr]; omega
    · by_cases vw : v = w
      · subst vw
        simp only [inFne v vf, if_neg Fw, if_neg vf, if_true, if_neg wr', B1, we_w]; omega
      · simp only [inFne v vf, if_neg vf, if_neg vw, if_neg vr]
        by_cases fv : F v
        · have wt0 := (hF v fv).2.2.2
          simp only [if_pos fv, B1, wt0, if_neg vw]; omega
        · simp only [if_neg fv]; omega

/-! ## 4. Stage 1 Closure (`near_shut_holes`), `claim_Z1` (`|Z_A| = 6`), Double-C-Site Doors, & `H_r` Collapse -/

open Classical in
/-- **Target 1 Stage 1 (`near_shut_holes`): arbitrary free holes with at most one harmful hole.**
    Extends `near_shut` to arbitrary free holes (`A v = 0, B v = 1`), stack-aware `remWeight`,
    C-site doors (`A w = 1` or `A w' = 1`), and at most one harmful hole `q` (`H_bad`: free holes
    adjacent to `{r, w, w'}`). Either `q ≁ r` (placed in layer 2) or `q ∼ r` and `K(x)` avoids `q`
    (placed in layer 4). Total gates `≤ |{e, f, w, w', q}| = 5 < 6`. -/
theorem near_shut_holes {c : Connected G}
    (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) {e f w w' x q : V} (C : TwoCentres G r B e f)
    (ew : G.adj e w) (wr : G.adj w r) (fw' : G.adj f w') (wr' : G.adj w' r)
    (bw : B w = 0) (bw' : B w' = 0) (ne_w : w ≠ w')
    (er : ¬ G.adj e r) (fr : ¬ G.adj f r)
    (px : 2 ≤ B x) (ox : B x % 2 = 1) (xq : x ≠ q)
    (re : A w = 1 ∨ 4 ≤ remWeight G A B e w x)
    (rf : A w' = 1 ∨ 4 ≤ remWeight G A B f w' x)
    (h_one : ∀ v, B v % 2 = 1 → A v = 0 → (G.adj v r ∨ G.adj v w ∨ G.adj v w') → v = q)
    (h_q_safe : ¬ G.adj q r ∨
      ¬ ∃ u, (B u % 2 = 1 ∧ u ≠ q) ∧ (u = x ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ q) u x) ∧ G.adj u q) :
    False := by
  have bad := L.s.bad
  have br := L.s.br
  have hbig := sixLoss_big L
  have we : w ≠ e := fun h => er (h ▸ wr)
  have wf : w ≠ f := fun h => fr (h ▸ wr)
  have we' : w' ≠ e := fun h => er (h ▸ wr')
  have wf' : w' ≠ f := fun h => fr (h ▸ wr')
  have evens : ∀ v, B v % 2 = 0 → v = r ∨ v = e ∨ v = f ∨ v = w ∨ v = w' := fun v hv => by
    apply Classical.byContradiction; intro no
    have twoM := L.two_more C
    have k1 := sites_drop (G := G) (p := fun z => ((B z % 2 = 0 ∧ z ≠ r) ∧ z ≠ e) ∧ z ≠ f) (a := w)
      ⟨⟨⟨by omega, adj_ne wr⟩, we⟩, wf⟩
    have k2 := sites_drop (G := G) (p := fun z => (((B z % 2 = 0 ∧ z ≠ r) ∧ z ≠ e) ∧ z ≠ f) ∧ z ≠ w) (a := w')
      ⟨⟨⟨⟨by omega, adj_ne wr'⟩, we'⟩, wf'⟩, ne_w.symm⟩
    have k3 := sites_drop (G := G)
      (p := fun z => ((((B z % 2 = 0 ∧ z ≠ r) ∧ z ≠ e) ∧ z ≠ f) ∧ z ≠ w) ∧ z ≠ w') (a := v)
      ⟨⟨⟨⟨⟨hv, fun h => no (.inl h)⟩, fun h => no (.inr (.inl h))⟩, fun h => no (.inr (.inr (.inl h)))⟩,
        fun h => no (.inr (.inr (.inr (.inl h))))⟩, fun h => no (.inr (.inr (.inr (.inr h))))⟩
    omega
  let S_K : V → Prop := fun v => B v % 2 = 1 ∧ v ≠ q
  have hxK : S_K x := ⟨ox, xq⟩
  -- No site of `K` is adjacent to `r` (every odd neighbor of `r` has `A = 0` by `minimal_D1_sum_le_one`, hence `= q`)
  have no_K_r : ∀ u v, S_K u → (u = x ∨ Way G S_K u x) → G.adj u v → v ≠ r := by
    intro u v hu _ huv hvr
    subst hvr
    have hd1 := minimal_D1_sum_le_one d hk below hbig bad huv
    have au0 : A u = 0 := by omega
    exact hu.2 (h_one u hu.1 au0 (.inl huv))
  -- No site of `K` is adjacent to a door `g ∈ {w, w'}`
  have no_K_door : ∀ {c0 g u : V}, B c0 % 2 = 0 → c0 ≠ r → G.adj c0 g → G.adj g r → B g = 0 →
      g ≠ e → g ≠ f → (A g = 1 ∨ 4 ≤ remWeight G A B c0 g x) →
      S_K u → (u = x ∨ Way G S_K u x) → G.adj u g → False := by
    intro c0 g u bc0 c0r c0g gr bg ge gf h4 hu hway ug
    have np : ¬ 2 ≤ B u := fun pu => (C.only u g pu ug (by omega)).elim ge gf
    have au1 : 1 ≤ A u := by
      apply Classical.byContradiction; intro no
      have au0 : A u = 0 := by omega
      have : g = w ∨ g = w' := by
        rcases evens g (by omega) with rfl | rfl | rfl | rfl | rfl
        · exact (adj_ne gr rfl).elim
        · exact (ge rfl).elim
        · exact (gf rfl).elim
        · exact .inl rfl
        · exact .inr rfl
      exact hu.2 (h_one u hu.1 au0 (this.elim (fun h => .inr (.inl (h ▸ ug))) fun h => .inr (.inr (h ▸ ug))))
    have xu : x ≠ u := fun h => np (h ▸ px)
    have wu : Way G (fun v => B v % 2 = 1 ∧ v ≠ c0) u x :=
      (hway.resolve_left xu.symm).mono fun v sv => ⟨sv.1, fun h => by rw [h] at sv; omega⟩
    have xg : x ≠ g := fun h => by rw [h, bg] at px; omega
    rcases h4 with ag1 | rw4
    · exact unit_to_csite_door bad br gr (by omega) ug au1 hu.1 xu px xg
        ((hway.resolve_left xu.symm).mono fun v sv => ⟨sv.1, fun h => by have := sv.1; rw [h, bg] at this; omega⟩)
    · have ag0 : A g = 0 := by
        have h1 := L.one g
        by_cases h : A g = 1
        · exact (unit_to_csite_door bad br gr (by omega) ug au1 hu.1 xu px xg
            ((hway.resolve_left xu.symm).mono fun v sv => ⟨sv.1, fun h => by have := sv.1; rw [h, bg] at this; omega⟩)).elim
        · omega
      have uc0 : u ≠ c0 := fun h => by rw [h] at hu; omega
      have xc0 : x ≠ c0 := fun h => by rw [h] at ox; omega
      obtain ⟨F, hF⟩ : ∃ F : V → Prop, ∀ t, F t ↔ 2 ≤ B t ∧ G.adj t c0 ∧ t ≠ g ∧ (t ≠ x ∨ 4 ≤ B x) :=
        ⟨_, fun _ => Iff.rfl⟩
      have same : total G.verts (fun t =>
          if 2 ≤ B t ∧ G.adj t c0 ∧ t ≠ g ∧ (t ≠ x ∨ 4 ≤ B x) then
            A t + (if t = x then B t - 2 else B t) / 2
          else 0) =
          total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0) :=
        total_congr fun t _ => by
          by_cases h : F t
          · rw [if_pos h, if_pos ((hF t).1 h)]
          · rw [if_neg h, if_neg (fun k => h ((hF t).2 k))]
      unfold remWeight at rw4
      rw [ag0, same] at rw4
      refine unit_to_hub_door bad br (F := F) c0r c0g gr ug au1 hu.1 uc0 xu px xc0 wu (fun t ht => ?_) (by omega)
      obtain ⟨pt, tc0, tg, hx4⟩ := (hF t).1 ht
      exact ⟨pt, tc0, tg, fun h => np (h ▸ pt), fun h => hx4.resolve_left (fun k => k h)⟩
  -- Apply `two_layer_gates` with `T0 = {r}`, `S_K`, `S_R = False`!
  have hG := two_layer_gates (L.price ▸ L.s.up) (fun v => v = r) S_K (fun _ => False) rfl
    (fun v hv hs => by have := hs.1; rw [hv, br] at this; omega) (fun _ h => h.elim) hxK
    no_K_r (fun _ _ _ h => h.elim) (fun z v nz nr ⟨u, hu, hw, uz⟩ hv zv => by
      have vr : v = r := hv.resolve_right fun h => h.1.elim
      subst vr
      by_cases oz : B z % 2 = 1
      · have zq : z = q := Classical.byContradiction fun h => nz ⟨oz, h⟩
        subst zq
        exact h_q_safe.elim (fun h => h zv) fun h => h ⟨u, hu, hw, uz⟩
      · rcases evens z (by omega) with rfl | rfl | rfl | rfl | rfl
        · exact nr rfl
        · exact er zv
        · exact fr zv
        · exact no_K_door C.ee C.er ew wr bw we wf re hu hw uz
        · exact no_K_door C.ef C.fr fw' wr' bw' we' wf' rf hu hw uz)
  -- Every gate in `G1 ∪ G2` lies in `{e, f, w, w', q}` (at most 5 vertices)!
  have hsub : sites G (fun z =>
      (¬ S_K z ∧ ¬ z = r ∧ ∃ u, S_K u ∧ (u = x ∨ Way G S_K u x) ∧ G.adj u z) ∨
      (¬ False ∧ ¬ z = r ∧ ¬ (S_K z ∧ (z = x ∨ Way G S_K z x)) ∧
        ∃ v, (v = r ∨ (False ∧ ∃ t, t = r ∧ Way G (fun _ => False) t v)) ∧ G.adj z v)) ≤
      sites G (fun z => z = e ∨ z = f ∨ z = w ∨ z = w' ∨ z = q) := sites_mono fun z hz => by
    rcases hz with ⟨nS, zr, _⟩ | ⟨_, zr, _, v, hv, zv⟩
    · by_cases oz : B z % 2 = 1
      · have zq : z = q := Classical.byContradiction fun h => nS ⟨oz, h⟩
        exact .inr (.inr (.inr (.inr zq)))
      · rcases evens z (by omega) with rfl | rfl | rfl | rfl | rfl
        · exact (zr rfl).elim
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))
    · have vr : v = r := hv.resolve_right fun h => h.1.elim
      subst vr
      by_cases oz : B z % 2 = 1
      · have hd1 := minimal_D1_sum_le_one d hk below hbig bad zv
        exact .inr (.inr (.inr (.inr (h_one z oz (by omega) (.inl zv)))))
      · rcases evens z (by omega) with rfl | rfl | rfl | rfl | rfl
        · exact (zr rfl).elim
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))
  have hle5 : sites G (fun z => z = e ∨ z = f ∨ z = w ∨ z = w' ∨ z = q) ≤ 5 := by
    have hle : sites G (fun z => z = e ∨ z = f ∨ z = w ∨ z = w' ∨ z = q) ≤
        total G.verts (fun z => (if z = e then 1 else 0) + (if z = f then 1 else 0) +
          (if z = w then 1 else 0) + (if z = w' then 1 else 0) + if z = q then 1 else 0) :=
      total_le_total fun z _ => by
        by_cases h1 : z = e <;> by_cases h2 : z = f <;> by_cases h3 : z = w <;>
          by_cases h4 : z = w' <;> by_cases h5 : z = q <;> simp [h1, h2, h3, h4, h5] <;> omega
    rw [total_add, total_add, total_add, total_add,
        total_ite_eq G.nodup (G.complete e) 1, total_ite_eq G.nodup (G.complete f) 1,
        total_ite_eq G.nodup (G.complete w) 1, total_ite_eq G.nodup (G.complete w') 1,
        total_ite_eq G.nodup (G.complete q) 1] at hle
    exact hle
  omega

open Classical in
/-- **Claim Z1 (`claim_Z1`): Universal `Z_A` (`|Z_A| = 6`) two-layer gate dichotomy.**
    Let `T0 = {r} ∪ ReachA1`, `S_A = {v | A v = 1 ∧ ¬ ReachA1 v}`, `Z_A = {v | A v = 0 ∧ v ≠ r}`
    (`|Z_A| = 6`!). For ANY `x ∈ S_A`, if `K_A(x)` does NOT touch `N0 = {z ∈ Z_A | ∃ v ∈ T0, z ∼ v}`,
    then `∂K_A(x) ∪ N0` must cover ALL 6 sites of `Z_A` — missing even ONE site `z₀ ∈ Z_A` yields `False`! -/
theorem claim_Z1 {c : Connected G}
    (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) {x z0 : V}
    (ax : A x = 1) (nx : ¬ ReachA1 G r A x)
    (az0 : A z0 = 0) (z0r : z0 ≠ r)
    (no_G1_N0 : ∀ z v, A z = 0 → z ≠ r →
      (∃ u, (A u = 1 ∧ ¬ ReachA1 G r A u) ∧ (u = x ∨ Way G (fun t => A t = 1 ∧ ¬ ReachA1 G r A t) u x) ∧ G.adj u z) →
      (v = r ∨ ReachA1 G r A v) → ¬ G.adj z v)
    (miss_K : ¬ ∃ u, (A u = 1 ∧ ¬ ReachA1 G r A u) ∧
      (u = x ∨ Way G (fun t => A t = 1 ∧ ¬ ReachA1 G r A t) u x) ∧ G.adj u z0)
    (miss_N0 : ∀ v, (v = r ∨ ReachA1 G r A v) → ¬ G.adj z0 v) : False := by
  let T0 : V → Prop := fun v => v = r ∨ ReachA1 G r A v
  let S_A : V → Prop := fun v => A v = 1 ∧ ¬ ReachA1 G r A v
  have hdis : ∀ v, T0 v → ¬ S_A v := fun v ht hs =>
    ht.elim (fun h => by have := hs.1; rw [h, L.s.ar] at this; omega) hs.2
  have no_K_T0 : ∀ u v, S_A u → (u = x ∨ Way G S_A u x) → G.adj u v → ¬ T0 v := by
    intro u v hu _ huv hv
    rcases hv with rfl | ⟨k, hk'⟩
    · exact hu.2 ⟨1, .adj huv (by omega)⟩
    · have ur : u ≠ r := fun h => by have := hu.1; rw [h, L.s.ar] at this; omega
      exact hu.2 ⟨k + 1, .step ur (by omega) huv hk'⟩
  have hG := two_layer_gates (L.price ▸ L.s.up) T0 S_A (fun _ => False) (.inl rfl)
    hdis (fun _ h => h.elim) ⟨ax, nx⟩ no_K_T0 (fun _ _ _ h => h.elim) (fun z v nS nT hK hV zv => by
      have zr : z ≠ r := fun h => nT (.inl h)
      have az0' : A z = 0 := by
        have h1 := L.one z
        apply Classical.byContradiction; intro nz
        exact nS ⟨by omega, fun hr => nT (.inr hr)⟩
      exact no_G1_N0 z v az0' zr hK (hV.resolve_right fun h => h.1.elim) zv)
  have hsub : sites G (fun z =>
      (¬ S_A z ∧ ¬ T0 z ∧ ∃ u, S_A u ∧ (u = x ∨ Way G S_A u x) ∧ G.adj u z) ∨
      (¬ False ∧ ¬ T0 z ∧ ¬ (S_A z ∧ (z = x ∨ Way G S_A z x)) ∧
        ∃ v, (T0 v ∨ (False ∧ ∃ t, T0 t ∧ Way G (fun _ => False) t v)) ∧ G.adj z v)) ≤
      sites G (fun z => (A z = 0 ∧ z ≠ r) ∧ z ≠ z0) := sites_mono fun z hz => by
    have az_nr : A z = 0 ∧ z ≠ r := by
      rcases hz with ⟨nS, nT, _⟩ | ⟨_, nT, _, v, hv, zv⟩
      · have zr : z ≠ r := fun h => nT (.inl h)
        have h1 := L.one z
        exact ⟨Classical.byContradiction fun nz => nS ⟨by omega, fun hr => nT (.inr hr)⟩, zr⟩
      · have zr : z ≠ r := fun h => nT (.inl h)
        have h1 := L.one z
        refine ⟨Classical.byContradiction fun nz => nT (.inr ?_), zr⟩
        rcases hv.resolve_right (fun h => h.1.elim) with rfl | ⟨k, hk'⟩
        · exact ⟨1, .adj zv (by omega)⟩
        · exact ⟨k + 1, .step zr (by omega) zv hk'⟩
    refine ⟨az_nr, fun hzz => ?_⟩
    subst hzz
    rcases hz with ⟨_, _, hK⟩ | ⟨_, _, _, v, hv, zv⟩
    · exact miss_K hK
    · exact miss_N0 v (hv.resolve_right fun h => h.1.elim) zv
  have h6 := (near_hole_eq L).2
  have hdrop := sites_drop (G := G) (p := fun z => A z = 0 ∧ z ≠ r) (a := z0) ⟨az0, z0r⟩
  omega

open Classical in
/-- **Universal closure of double C-site doors (`A w = 1 ∧ A w' = 1`).**
    Eliminates `A w = 1 ∧ A w' = 1` completely (for all stacks, bare pairs, and arbitrary free holes!):
    - `load_law` forces `B e = B f = A e = A f = 0`, 3 bare pairs on `e`, 3 disjoint bare pairs on `f`,
      and `sites G (Hole A B) = 4`.
    - If `#BarePairs ≥ 3`, then `#FreeHoles ≤ 1` and `near_shut_holes` closes immediately!
    - If `#BarePairs = 2`, then `e` has a single stack `x = (0, 7)` and `f` has `y = (0, 7)` with
      `2` free holes. By `hk : IsKConnected G 2`, removing `e` leaves a solid exit from `x` to
      `{r, w, w', f, y, h1, h2}`: every hit in `{r, w, w', f, y}` or `H_bad` wins via
      `minimal_reachA1_nbr_cap` / `odd_way_to_pair_cap` / `stack_to_hole_*_kill`, leaving an internal
      hole (`|H_bad| ≤ 1`) which again closes by `near_shut_holes`! -/
theorem near_two_csite_doors_false {c : Connected G}
    (d : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    (L : SixLoss G c r A B) {e f w w' : V} (C : TwoCentres G r B e f)
    (none : ¬ ∃ e x0, OneCentre G r B e x0) (ce : Close G r e) (cf : Close G r f)
    (ew : G.adj e w) (wr : G.adj w r) (fw' : G.adj f w') (wr' : G.adj w' r)
    (bw : B w = 0) (bw' : B w' = 0) (aw : A w = 1) (aw' : A w' = 1) : False := by
  have hbig := sixLoss_big L
  have bad := L.s.bad
  have br := L.s.br
  have ne_w : w ≠ w' := fun h => by
    subst h; have := shared_door_not_csite d hk below L C ew fw' wr bw; omega
  obtain ⟨he, hf⟩ := near_both_heavy L C none ce cf
  have er := L.cost.heavy_near he
  have fr := L.cost.heavy_near hf
  have we : w ≠ e := fun h => er (h ▸ wr)
  have wf : w ≠ f := fun h => fr (h ▸ wr)
  have we' : w' ≠ e := fun h => er (h ▸ wr')
  have wf' : w' ≠ f := fun h => fr (h ▸ wr')
  have ae0 := (near_csite_door_centre_zero d hk below L C cf ew wr aw).2
  have af0 := (near_csite_door_centre_zero d hk below L C.symm ce fw' wr' aw').2
  have le_e := load_law bad br C.er ew wr
  have le_f := load_law bad br C.fr fw' wr'
  rw [ae0, aw] at le_e
  rw [af0, aw'] at le_f
  -- `B e + nearby e w ≤ 3` and `B f + nearby f w' ≤ 3`, while `pairSum B = 6` forces equality everywhere!
  have hpe_le : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) ≤ nearby G A B e w :=
    total_le_total fun t _ => by
      by_cases h : 2 ≤ B t ∧ G.adj t e
      · have tw : t ≠ w := fun q => by rw [q, bw] at h; omega
        rw [if_pos h, if_pos ⟨h.1, h.2, tw⟩]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  have hpf_le : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) ≤ nearby G A B f w' :=
    total_le_total fun t _ => by
      by_cases h : 2 ≤ B t ∧ G.adj t f
      · have tw : t ≠ w' := fun q => by rw [q, bw'] at h; omega
        rw [if_pos h, if_pos ⟨h.1, h.2, tw⟩]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  have hsum := pairSum_le_centres L C
  have h6 := L.six
  have be0 : B e = 0 := by have := C.ee; omega
  have bf0 : B f = 0 := by have := C.ef; omega
  have hne3 : nearby G A B e w = 3 := by omega
  have hnf3 : nearby G A B f w' = 3 := by omega
  have hpe3 : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) = 3 := by omega
  have hpf3 : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t f then B t / 2 else 0) = 3 := by omega
  -- Every pair is odd, bare (`A = 0`), and belongs exclusively to `e` or to `f`!
  have hall_bare : ∀ t, 2 ≤ B t → A t = 0 ∧ B t % 2 = 1 := by
    intro t pt
    have ot : B t % 2 = 1 := by
      apply Classical.byContradiction; intro ev
      rcases C.pile t pt (by omega) with rfl | rfl <;> omega
    refine ⟨?_, ot⟩
    apply Classical.byContradiction; intro na
    rcases sixLoss_pair_near_centre L C pt with rfl | rfl | te | tf
    · omega
    · omega
    · have tw : t ≠ w := fun q => by rw [q, bw] at pt; omega
      have hlt : total G.verts (fun v => if 2 ≤ B v ∧ G.adj v e then B v / 2 else 0) < nearby G A B e w :=
        total_lt (fun v _ => by
          by_cases h : 2 ≤ B v ∧ G.adj v e
          · have vw : v ≠ w := fun q => by rw [q, bw] at h; omega
            rw [if_pos h, if_pos ⟨h.1, h.2, vw⟩]; omega
          · rw [if_neg h]; exact Nat.zero_le _) (G.complete t) (by
            rw [if_pos ⟨pt, te⟩, if_pos ⟨pt, te, tw⟩]; omega)
      omega
    · have tw' : t ≠ w' := fun q => by rw [q, bw'] at pt; omega
      have hlt : total G.verts (fun v => if 2 ≤ B v ∧ G.adj v f then B v / 2 else 0) < nearby G A B f w' :=
        total_lt (fun v _ => by
          by_cases h : 2 ≤ B v ∧ G.adj v f
          · have vw : v ≠ w' := fun q => by rw [q, bw'] at h; omega
            rw [if_pos h, if_pos ⟨h.1, h.2, vw⟩]; omega
          · rw [if_neg h]; exact Nat.zero_le _) (G.complete t) (by
            rw [if_pos ⟨pt, tf⟩, if_pos ⟨pt, tf, tw'⟩]; omega)
      omega
  have hdisj : ∀ t, 2 ≤ B t → G.adj t e → ¬ G.adj t f := by
    intro t pt te tf
    have hboth : pairSum G B + B t / 2 ≤
        total G.verts (fun v => if 2 ≤ B v ∧ G.adj v e then B v / 2 else 0) +
        total G.verts (fun v => if 2 ≤ B v ∧ G.adj v f then B v / 2 else 0) := by
      have eq := total_ite_eq G.nodup (G.complete t) (B t / 2)
      rw [← eq]; unfold pairSum; rw [← total_add, ← total_add]
      refine total_le_total fun v _ => ?_
      by_cases vt : v = t
      · subst vt; rw [if_pos rfl, if_pos (show 2 ≤ B v ∧ G.adj v e from ⟨pt, te⟩),
          if_pos (show 2 ≤ B v ∧ G.adj v f from ⟨pt, tf⟩)]; exact Nat.le_refl _
      · rw [if_neg vt, Nat.add_zero]
        by_cases pv : 2 ≤ B v
        · rcases sixLoss_pair_near_centre L C pv with rfl | rfl | ve | vf
          · omega
          · omega
          · rw [if_pos (show 2 ≤ B v ∧ G.adj v e from ⟨pv, ve⟩)]; omega
          · rw [if_pos (show 2 ≤ B v ∧ G.adj v f from ⟨pv, vf⟩)]; omega
        · show B v / 2 ≤ _; omega
    omega
  -- Exact hole budget: `sites G (Hole A B) = 4`, splitting into `BarePairs` and `FreeHoles`.
  have hcs := (near_csite_le_two_distinct d hk below L C ce cf ew wr fw' wr' bw bw' ne_w we wf we' wf').1
  have hhole4 : sites G (Hole A B) = 4 := by have := (near_hole_eq L).1; omega
  have hsplit_hole : sites G (fun v => 2 ≤ B v) + sites G (fun v => B v = 1 ∧ A v = 0) = 4 := by
    rw [← hhole4]; unfold sites; rw [← total_add]
    refine total_congr fun v _ => ?_
    by_cases pv : 2 ≤ B v
    · obtain ⟨av0, ov⟩ := hall_bare v pv
      have hH : Hole A B v := ⟨by omega, ov⟩
      rw [if_pos pv, if_neg (fun h => by omega), if_pos hH]
    · by_cases hf : B v = 1 ∧ A v = 0
      · have hH : Hole A B v := ⟨by omega, by omega⟩
        rw [if_neg pv, if_pos hf, if_pos hH]
      · have nH : ¬ Hole A B v := fun h => by
          have := L.one v; have := h.1; have := h.2
          exact hf ⟨by omega, by omega⟩
        rw [if_neg pv, if_neg hf, if_neg nH]
  -- Helper: if at most 1 free hole is adjacent to `{r, w, w'}`, `near_shut_holes` closes!
  have close_le1 : ∀ q, (∀ v, B v % 2 = 1 → A v = 0 → (G.adj v r ∨ G.adj v w ∨ G.adj v w') → v = q) →
      (∃ x, 2 ≤ B x ∧ B x % 2 = 1 ∧ x ≠ q ∧ (¬ G.adj q r ∨
        ¬ ∃ u, (B u % 2 = 1 ∧ u ≠ q) ∧ (u = x ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ q) u x) ∧ G.adj u q)) →
      False := fun q h1 ⟨x, px, ox, xq, hs⟩ =>
    near_shut_holes d hk below L C ew wr fw' wr' bw bw' ne_w er fr px ox xq (.inl aw) (.inl aw') h1 hs
  -- Helper: if `∃ q ∼ r` with `B q = 1, A q = 0` AND `x1 ≠ x2` both reach `q`? No, check `#FreeHoles` directly!
  obtain ⟨x0, px0, x0e⟩ := C.one
  obtain ⟨y0, py0, y0f⟩ := C.two
  have ox0 : B x0 % 2 = 1 := (hall_bare x0 px0).2
  have oy0 : B y0 % 2 = 1 := (hall_bare y0 py0).2
  have x0y0 : x0 ≠ y0 := fun h => hdisj x0 px0 x0e (h ▸ y0f)
  -- Case split on whether there exist two distinct harmful free holes `h1 ≠ h2`!
  by_cases h2harm : ∃ h1 h2, h1 ≠ h2 ∧ (B h1 = 1 ∧ A h1 = 0 ∧ (G.adj h1 r ∨ G.adj h1 w ∨ G.adj h1 w')) ∧
      (B h2 = 1 ∧ A h2 = 0 ∧ (G.adj h2 r ∨ G.adj h2 w ∨ G.adj h2 w'))
  · obtain ⟨h1, h2, h12, ⟨bh1, ah1, adj1⟩, ⟨bh2, ah2, adj2⟩⟩ := h2harm
    -- Then `sites FreeHoles ≥ 2`, so `sites BarePairs ≤ 2`, forcing `BarePairs = {x0, y0}` and `B x0 = B y0 = 7`!
    have hfree_ge2 : 2 ≤ sites G (fun v => B v = 1 ∧ A v = 0) := by
      have k1 := sites_drop (G := G) (p := fun v => B v = 1 ∧ A v = 0) (a := h1) ⟨bh1, ah1⟩
      have k2 := sites_drop (G := G) (p := fun v => (B v = 1 ∧ A v = 0) ∧ v ≠ h1) (a := h2) ⟨⟨bh2, ah2⟩, h12.symm⟩
      omega
    have hpair_ge2 : 2 ≤ sites G (fun v => 2 ≤ B v) := by
      have k1 := sites_drop (G := G) (p := fun v => 2 ≤ B v) (a := x0) px0
      have k2 := sites_drop (G := G) (p := fun v => 2 ≤ B v ∧ v ≠ x0) (a := y0) ⟨py0, x0y0.symm⟩
      omega
    have hfree2 : sites G (fun v => B v = 1 ∧ A v = 0) = 2 := by omega
    have hpair2 : sites G (fun v => 2 ≤ B v) = 2 := by omega
    have all_pairs : ∀ v, 2 ≤ B v → v = x0 ∨ v = y0 := fun v pv => by
      apply Classical.byContradiction; intro no
      have k1 := sites_drop (G := G) (p := fun z => 2 ≤ B z) (a := x0) px0
      have k2 := sites_drop (G := G) (p := fun z => 2 ≤ B z ∧ z ≠ x0) (a := y0) ⟨py0, x0y0.symm⟩
      have k3 := sites_drop (G := G) (p := fun z => (2 ≤ B z ∧ z ≠ x0) ∧ z ≠ y0) (a := v)
        ⟨⟨pv, fun h => no (.inl h)⟩, fun h => no (.inr h)⟩
      omega
    have all_free : ∀ v, B v = 1 ∧ A v = 0 → v = h1 ∨ v = h2 := fun v hv => by
      apply Classical.byContradiction; intro no
      have k1 := sites_drop (G := G) (p := fun z => B z = 1 ∧ A z = 0) (a := h1) ⟨bh1, ah1⟩
      have k2 := sites_drop (G := G) (p := fun z => (B z = 1 ∧ A z = 0) ∧ z ≠ h1) (a := h2) ⟨⟨bh2, ah2⟩, h12.symm⟩
      have k3 := sites_drop (G := G) (p := fun z => ((B z = 1 ∧ A z = 0) ∧ z ≠ h1) ∧ z ≠ h2) (a := v)
        ⟨⟨hv, fun h => no (.inl h)⟩, fun h => no (.inr h)⟩
      omega
    -- Hence `B x0 / 2 = 3` (`B x0 = 7`) and `B y0 / 2 = 3` (`B y0 = 7`)!
    have bx0_7 : 6 ≤ B x0 := by
      have eq : total G.verts (fun t => if 2 ≤ B t ∧ G.adj t e then B t / 2 else 0) = B x0 / 2 := by
        rw [← total_ite_eq G.nodup (G.complete x0) (B x0 / 2)]
        refine total_congr fun t _ => ?_
        by_cases h : 2 ≤ B t ∧ G.adj t e
        · rcases all_pairs t h.1 with ht | ht
          · subst t; simp [h]
          · subst t; exact (hdisj y0 py0 h.2 y0f).elim
        · rw [if_neg h]
          by_cases tx : t = x0
          · subst tx; exact (h ⟨px0, x0e⟩).elim
          · rw [if_neg tx]
      omega
    -- By 2-connectivity (`G \ {e}`), `x0` has a walk avoiding `e` to `r`!
    -- Take the first vertex `z` along that walk NOT in `S_sol := {v | B v = 1 ∧ A v = 1}`.
    have x0r : x0 ≠ r := fun h => by rw [h, br] at px0; omega
    have x0e' : x0 ≠ e := adj_ne x0e
    have walk : WalkAvoid G [e] x0 r := hk.2 [e] (by simp) x0 r (by simpa using x0e') (by simpa using C.er.symm)
    -- Extract a first exit `z` from `S_sol` along `walk` (so `Way G S_sol z x0`, `z ≠ x0`, `z ≠ e`, `¬ S_sol z`).
    let S_sol : V → Prop := fun v => B v = 1 ∧ A v = 1
    have exit_sol : ∀ {u : V}, WalkAvoid G [e] u r → (u = x0 ∨ S_sol u) →
        ∃ z, z ≠ e ∧ ¬ S_sol z ∧ z ≠ x0 ∧ Way G S_sol z x0 := by
      -- Walk forward from `x0` along `walk` keeping `x0 = x0 ∨ Way G S_sol u x0`
      intro _ _ _
      have aux : ∀ {u : V}, WalkAvoid G [e] u r → (u = x0 ∨ (S_sol u ∧ Way G S_sol u x0)) →
          ∃ z, z ≠ e ∧ ¬ S_sol z ∧ z ≠ x0 ∧ Way G S_sol z x0 := by
        intro u wk
        generalize hz : r = tgt at wk
        induction wk with
        | refl h =>
          subst hz; intro hu
          rcases hu with rfl | ⟨hs, _⟩
          · exact (x0r rfl).elim
          · have := hs.1; rw [br] at this; omega
        | @step a b tgt ha ab wtail ih =>
          intro ha_in
          have hstep : Way G S_sol b x0 := ha_in.elim (fun h => .edge (h ▸ ab)) fun ⟨sa, wa⟩ => wa.snoc sa ab
          by_cases hb : S_sol b
          · exact ih hz (.inr ⟨hb, hstep⟩)
          · by_cases hbx : b = x0
            · exact ih hz (.inl hbx)
            · have bne : b ≠ e := by
                cases wtail with
                | refl h => exact fun q => h (by simp [q])
                | step h _ _ => exact fun q => h (by simp [q])
              exact ⟨b, bne, hb, hbx, hstep⟩
      exact aux walk (.inl rfl)
    obtain ⟨z, zne, nsz, z_ne_x0, wz⟩ := exit_sol walk (.inl rfl)
    have hS_sol : ∀ v, S_sol v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ x0 ∧ v ≠ z ∧ v ≠ r := fun v sv =>
      ⟨by omega, by omega, fun h => by have := sv.1; rw [h] at this; omega, fun h => nsz (h ▸ sv),
        fun h => by have := sv.1; rw [h, br] at this; omega⟩
    -- Classify `z`: even site `{r, f, w, w'}`, or pair `y0`, or free hole `{h1, h2}` — EVERY ONE IS IMPOSSIBLE!
    by_cases oz : B z % 2 = 1
    · by_cases pz : 2 ≤ B z
      · -- `z = y0`: `odd_way_to_pair_cap` gives `remWeight f w' x0 ≤ 6`, contradicting `4 + 3 = 7`!
        have zy0 : z = y0 := (all_pairs z pz).resolve_left z_ne_x0
        subst zy0
        have cap := odd_way_to_pair_cap bad br C.fr fw' wr' y0f (fun h => by rw [h, bw'] at py0; omega)
          py0 oy0 x0y0 (fun h => by rw [h, bf0] at px0; omega) px0 C.ef (wz.mono fun _ s => by omega)
        have rw7 : 7 ≤ remWeight G A B f w' x0 := by
          unfold remWeight; rw [af0, bf0, aw']
          have hge : 3 ≤ total G.verts (fun t =>
              if 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x0 ∨ 4 ≤ B x0) then
                A t + (if t = x0 then B t - 2 else B t) / 2
              else 0) := by
            rw [← hpf3]
            refine total_le_total fun t _ => ?_
            by_cases h : 2 ≤ B t ∧ G.adj t f
            · have tw' : t ≠ w' := fun q => by rw [q, bw'] at h; omega
              have tx0 : t ≠ x0 := fun q => hdisj x0 px0 x0e (q ▸ h.2)
              rw [if_pos h, if_pos ⟨h.1, h.2, tw', .inl tx0⟩, if_neg tx0]; omega
            · rw [if_neg h]; exact Nat.zero_le _
          omega
        omega
      · -- `B z = 1 ∧ A z = 0`: `z ∈ {h1, h2}`, adjacent to `r`, `w`, or `w'` — killed by `stack_to_hole_*_kill`!
        have az0 : A z = 0 := by have := L.one z; apply Classical.byContradiction; intro h; exact nsz ⟨by omega, by omega⟩
        have hz_adj : G.adj z r ∨ G.adj z w ∨ G.adj z w' :=
          (all_free z ⟨by omega, az0⟩).elim (fun h => h ▸ adj1) (fun h => h ▸ adj2)
        rcases hz_adj with zr | zw | zw'
        · exact stack_to_hole_root_kill bad br zr oz z_ne_x0.symm (.inr bx0_7) hS_sol wz
        · exact stack_to_hole_door_kill bad br (F := fun _ => False) C.er ew wr zw oz zne
            z_ne_x0.symm x0e' (fun h => by rw [h, bw] at px0; omega) (.inr bx0_7)
            (fun v s => ⟨by omega, by omega, fun h => by have := s.1; rw [h] at this; omega, fun h => nsz (h ▸ s),
              fun h => by have := s.1; rw [h, br] at this; omega, fun h => by have := s.1; rw [h, be0] at this; omega,
              fun h => by have := s.1; rw [h, bw] at this; omega, fun k => k⟩) wz (fun _ h => h.elim) (.inl (by omega))
        · exact stack_to_hole_door_kill bad br (F := fun _ => False) C.fr fw' wr' zw' oz
            (fun h => by rw [h, bf0] at oz; omega) z_ne_x0.symm (fun h => by rw [h, bf0] at px0; omega)
            (fun h => by rw [h, bw'] at px0; omega) (.inr bx0_7)
            (fun v s => ⟨by omega, by omega, fun h => by have := s.1; rw [h] at this; omega, fun h => nsz (h ▸ s),
              fun h => by have := s.1; rw [h, br] at this; omega, fun h => by have := s.1; rw [h, bf0] at this; omega,
              fun h => by have := s.1; rw [h, bw'] at this; omega, fun k => k⟩) wz (fun _ h => h.elim) (.inl (by omega))
    · -- Even site `z ∈ {r, f, w, w'}`!
      have evens : ∀ v, B v % 2 = 0 → v = r ∨ v = e ∨ v = f ∨ v = w ∨ v = w' := fun v hv => by
        apply Classical.byContradiction; intro no
        have twoM := L.two_more C
        have k1 := sites_drop (G := G) (p := fun t => ((B t % 2 = 0 ∧ t ≠ r) ∧ t ≠ e) ∧ t ≠ f) (a := w)
          ⟨⟨⟨by omega, adj_ne wr⟩, we⟩, wf⟩
        have k2 := sites_drop (G := G) (p := fun t => (((B t % 2 = 0 ∧ t ≠ r) ∧ t ≠ e) ∧ t ≠ f) ∧ t ≠ w) (a := w')
          ⟨⟨⟨⟨by omega, adj_ne wr'⟩, we'⟩, wf'⟩, ne_w.symm⟩
        have k3 := sites_drop (G := G)
          (p := fun t => ((((B t % 2 = 0 ∧ t ≠ r) ∧ t ≠ e) ∧ t ≠ f) ∧ t ≠ w) ∧ t ≠ w') (a := v)
          ⟨⟨⟨⟨⟨hv, fun h => no (.inl h)⟩, fun h => no (.inr (.inl h))⟩, fun h => no (.inr (.inr (.inl h)))⟩,
            fun h => no (.inr (.inr (.inr (.inl h))))⟩, fun h => no (.inr (.inr (.inr (.inr h))))⟩
        omega
      rcases evens z (by omega) with hzr | hze | hzf | hzw | hzw'
      · subst z
        cases wz.rev with
        | edge h => exact L.off x0 px0 (G.symm h)
        | @step _ s hs ss _ =>
          have := minimal_D1_sum_le_one d hk below hbig bad (G.symm hs); omega
      · exact zne hze
      · subst z
        have cap := odd_way_to_centre_cap bad br C.fr fw' wr'
          (fun h => by rw [h, bf0] at px0; omega) (fun h => by rw [h, bw'] at px0; omega) px0
          (wz.mono fun _ s => by omega)
        have rw7 : 7 ≤ remWeight G A B f w' x0 := by
          unfold remWeight; rw [af0, bf0, aw']
          have hge : 3 ≤ total G.verts (fun t =>
              if 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x0 ∨ 4 ≤ B x0) then
                A t + (if t = x0 then B t - 2 else B t) / 2
              else 0) := by
            rw [← hpf3]
            refine total_le_total fun t _ => ?_
            by_cases h : 2 ≤ B t ∧ G.adj t f
            · have tw' : t ≠ w' := fun q => by rw [q, bw'] at h; omega
              have tx0 : t ≠ x0 := fun q => hdisj x0 px0 x0e (q ▸ h.2)
              rw [if_pos h, if_pos ⟨h.1, h.2, tw', .inl tx0⟩, if_neg tx0]; omega
            · rw [if_neg h]; exact Nat.zero_le _
          omega
        omega
      · subst z
        cases wz.rev with
        | edge h => exact (C.only x0 w px0 (G.symm h) (by omega)).elim we wf
        | @step _ s hs ss _ =>
          have hs_nr : ¬ ReachA1 G r A s := fun k => by
            have := minimal_reachA1_pureA d hk below hbig bad k; omega
          have hs_r : s ≠ r := fun k => by have := ss.1; rw [k, br] at this; omega
          have := minimal_reachA1_nbr_cap d hk below hbig bad ⟨1, .adj wr (by omega)⟩ hs hs_r hs_nr
          omega
      · subst z
        cases wz.rev with
        | edge h => exact (C.only x0 w' px0 (G.symm h) (by omega)).elim we' wf'
        | @step _ s hs ss _ =>
          have hs_nr : ¬ ReachA1 G r A s := fun k => by
            have := minimal_reachA1_pureA d hk below hbig bad k; omega
          have hs_r : s ≠ r := fun k => by have := ss.1; rw [k, br] at this; omega
          have := minimal_reachA1_nbr_cap d hk below hbig bad ⟨1, .adj wr' (by omega)⟩ hs hs_r hs_nr
          omega
  · -- At most ONE harmful free hole!
    by_cases h1harm : ∃ q, B q = 1 ∧ A q = 0 ∧ (G.adj q r ∨ G.adj q w ∨ G.adj q w')
    · obtain ⟨q, bq, aq, hq_adj⟩ := h1harm
      have huniq : ∀ v, B v % 2 = 1 → A v = 0 → (G.adj v r ∨ G.adj v w ∨ G.adj v w') → v = q := by
        intro v ov av0 hadj
        apply Classical.byContradiction; intro vq
        have bv1 : B v = 1 := by
          apply Classical.byContradiction; intro h
          have pv : 2 ≤ B v := by omega
          rcases hadj with vr | vw | vw'
          · exact L.off v pv vr
          · exact (C.only v w pv vw (by omega)).elim we wf
          · exact (C.only v w' pv vw' (by omega)).elim we' wf'
        exact h2harm ⟨q, v, Ne.symm vq, ⟨bq, aq, hq_adj⟩, ⟨bv1, av0, hadj⟩⟩
      by_cases qr : G.adj q r
      · by_cases hx0q : ∃ u, (B u % 2 = 1 ∧ u ≠ q) ∧ (u = x0 ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ q) u x0) ∧ G.adj u q
        · have ny0q : ¬ ∃ u, (B u % 2 = 1 ∧ u ≠ q) ∧ (u = y0 ∨ Way G (fun v => B v % 2 = 1 ∧ v ≠ q) u y0) ∧ G.adj u q := by
            rintro ⟨u2, hu2, hw2, u2q⟩
            obtain ⟨u1, hu1, hw1, u1q⟩ := hx0q
            have wx : Way G (fun v => B v % 2 = 1 ∧ v ≠ q) q x0 :=
              hw1.elim (fun h => .edge (h ▸ u1q)) fun w1 => w1.snoc hu1 u1q
            have wy : Way G (fun v => B v % 2 = 1) y0 q :=
              (hw2.elim (fun h => .edge (h ▸ u2q)) fun w2 => w2.snoc hu2 u2q).rev.mono fun _ s => s.1
            have wxy : Way G (fun v => B v % 2 = 1) y0 x0 :=
              ((wx.mono fun _ s => s.1).append (by omega : B q % 2 = 1) wy).mono fun _ h => h.elim id id
            have cap := odd_way_to_pair_cap bad br C.fr fw' wr' y0f (fun h => by rw [h, bw'] at py0; omega)
              py0 oy0 x0y0 (fun h => by rw [h, bf0] at px0; omega) px0 C.ef wxy
            have rw7 : 7 ≤ remWeight G A B f w' x0 := by
              unfold remWeight; rw [af0, bf0, aw']
              have hge : 3 ≤ total G.verts (fun t =>
                  if 2 ≤ B t ∧ G.adj t f ∧ t ≠ w' ∧ (t ≠ x0 ∨ 4 ≤ B x0) then
                    A t + (if t = x0 then B t - 2 else B t) / 2
                  else 0) := by
                rw [← hpf3]
                refine total_le_total fun t _ => ?_
                by_cases h : 2 ≤ B t ∧ G.adj t f
                · have tw' : t ≠ w' := fun k => by rw [k, bw'] at h; omega
                  have tx0 : t ≠ x0 := fun k => hdisj x0 px0 x0e (k ▸ h.2)
                  rw [if_pos h, if_pos ⟨h.1, h.2, tw', .inl tx0⟩, if_neg tx0]; omega
                · rw [if_neg h]; exact Nat.zero_le _
              omega
            omega
          exact close_le1 q huniq ⟨y0, py0, oy0, fun h => by rw [h] at py0; omega, .inr ny0q⟩
        · exact close_le1 q huniq ⟨x0, px0, ox0, fun h => by rw [h] at px0; omega, .inr hx0q⟩
      · exact close_le1 q huniq ⟨x0, px0, ox0, fun h => by rw [h] at px0; omega, .inl qr⟩
    · -- ZERO harmful free holes! Pick `q = r` (never adjacent to `r`, `x0 ≠ r`)!
      exact close_le1 r (fun v ov av0 hadj => by
        exfalso
        have bv1 : B v = 1 := by
          apply Classical.byContradiction; intro h
          have pv : 2 ≤ B v := by omega
          rcases hadj with vr | vw | vw'
          · exact L.off v pv vr
          · exact (C.only v w pv vw (by omega)).elim we wf
          · exact (C.only v w' pv vw' (by omega)).elim we' wf'
        exact h1harm ⟨v, bv1, av0, hadj⟩)
        ⟨x0, px0, ox0, fun h => by rw [h, br] at px0; omega, .inl (G.irrefl r)⟩

open Classical in
/-- **Master `H_r` Collapse (Piece 1): No two distinct `O`-components of `H_r` can both contain a pair.**
    Immediate from `root_B_of_hole_way` + `no_hole_way_with_root_B`. -/
theorem near_Hr_no_two_pair_live (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {q1 q2 x1 x2 : V}
    (q1r : G.adj q1 r) (oq1 : B q1 % 2 = 1) (q2r : G.adj q2 r) (oq2 : B q2 % 2 = 1)
    (px1 : 2 ≤ B x1) (ox1 : B x1 % 2 = 1) (x1q1 : x1 ≠ q1) (w1 : Way G (fun v => B v % 2 = 1) q1 x1)
    (px2 : 2 ≤ B x2) (ox2 : B x2 % 2 = 1) (x2q2 : x2 ≠ q2) (w2 : Way G (fun v => B v % 2 = 1) q2 x2)
    (disj : ¬ Way G (fun v => B v % 2 = 1) q2 q1 ∧ q1 ≠ q2) : False := by
  -- Use `S1 := Comp_O(q1)` so `odd_walk_in` only modifies vertices in `Comp_O(q1)`, leaving `Comp_O(q2)` untouched!
  let C1 : V → Prop := fun v => B v % 2 = 1 ∧ (v = q1 ∨ Way G (fun u => B u % 2 = 1) q1 v)
  have w1' : Way G C1 q1 x1 := w1.keep.mono fun v h => ⟨h.1, .inr h.2⟩
  obtain ⟨P, hP, l1⟩ := odd_walk_in bad br (S := C1) (fun _ h => h.1) x1q1 px1 w1'
  let B1 : Board V := fun v => if v = x1 then B v - 2 else if v = q1 then B v + 1 else if P v then B v - 1 else B v
  have b1q1 : 2 ≤ B1 q1 := by simp only [B1, if_neg x1q1.symm, if_true]; omega
  have l2 : ¬ Solves (Cart G K2Graph) (two A (hop B1 q1 r)) (r, 0) := fun h => l1 (hop1 q1r b1q1 h)
  have q1r' : q1 ≠ r := adj_ne q1r
  have hbr1 : 1 ≤ hop B1 q1 r r := by simp only [hop, if_neg q1r'.symm, if_true]; omega
  -- Every vertex in `C2 := Comp_O(q2)` is disjoint from `C1` (and `x1`, `q1`, `r`), hence unchanged in `hop B1 q1 r`!
  let C2 : V → Prop := fun v => B v % 2 = 1 ∧ (v = q2 ∨ Way G (fun u => B u % 2 = 1) q2 v)
  have c2_disj : ∀ v, C2 v → v ≠ x1 ∧ v ≠ q1 ∧ v ≠ r ∧ ¬ P v := fun v hv => by
    have wq2 : v = q2 ∨ Way G (fun u => B u % 2 = 1) q2 v := hv.2
    have vq1 : v ≠ q1 := fun h => by
      subst h; rcases wq2 with rfl | wq
      · exact disj.2 rfl
      · exact disj.1 wq
    have nC1 : ¬ C1 v := fun hc1 => by
      rcases hc1.2 with rfl | wv1
      · exact vq1 rfl
      · rcases wq2 with rfl | wv2
        · exact disj.1 wv1.rev
        · exact disj.1 ((wv1.rev.append hv.1 wv2).mono fun _ h => h.elim id id)
    have vx1 : v ≠ x1 := fun h => by
      subst h
      rcases wq2 with rfl | wv2
      · exact disj.1 w1.rev
      · exact disj.1 ((w1.rev.append ox1 wv2).mono fun _ h => h.elim id id)
    have vr : v ≠ r := fun h => by have := hv.1; rw [h, br] at this; omega
    exact ⟨vx1, vq1, vr, fun hp => nC1 (hP v hp).1⟩
  have eq_on_C2 : ∀ v, C2 v → hop B1 q1 r v = B v := fun v hv => by
    obtain ⟨a, b, c, d⟩ := c2_disj v hv
    simp [hop, B1, a, b, c, d]
  have x2_C2 : C2 x2 := ⟨ox2, .inr w2⟩
  have w2' : Way G C2 q2 x2 := w2.keep.mono fun v h => ⟨h.1, .inr h.2⟩
  have x2r : x2 ≠ r := fun h => by rw [h, br] at px2; omega
  refine no_hole_way_with_root_B l2 hbr1 (S := C2)
    (fun v hv => ⟨by rw [eq_on_C2 v hv]; exact hv.1, (c2_disj v hv).2.2.1⟩)
    x2r x2q2 (by rw [eq_on_C2 x2 x2_C2]; exact px2) q2r
    (by rw [eq_on_C2 q2 ⟨oq2, .inl rfl⟩]; exact oq2) w2'

open Classical in
/-- **Master `H_r` Collapse (Piece 2): If `f` holds 4 pairs disjoint from `x`, then `x` cannot
    reach any `q ∼ r` in `O`!** Immediate from `root_B_of_hole_way` + `four_pairs_with_root_B`. -/
theorem near_Hr_no_pair_with_four (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) (br : B r = 0)
    {f w' q x : V} (fr : f ≠ r) (ef : B f % 2 = 0) (fw' : G.adj f w') (w'r : G.adj w' r)
    (qr : G.adj q r) (oq : B q % 2 = 1) (xq : x ≠ q) (px : 2 ≤ B x) (xf : x ≠ f)
    (w : Way G (fun v => B v % 2 = 1) q x)
    {F : V → Prop} (hF : ∀ t, F t → G.adj t f ∧ t ≠ w' ∧ t ≠ r ∧ t ≠ x ∧ t ≠ q)
    (four : 4 ≤ B f / 2 + total G.verts (fun t => if F t then B t / 2 else 0)) : False := by
  obtain ⟨B', l', br1, hge⟩ := root_B_of_hole_way bad br (S := fun v => B v % 2 = 1) (fun _ h => h) xq px qr oq w
  have qf : f ≠ q := fun h => by rw [h] at ef; omega
  have hBf : B f / 2 ≤ B' f / 2 := hge f xf.symm qf fr
  have hsum : total G.verts (fun t => if F t then B t / 2 else 0) ≤
      total G.verts (fun t => if F t then B' t / 2 else 0) := total_le_total fun t _ => by
    by_cases h : F t
    · have ht := hF t h
      rw [if_pos h, if_pos h]; exact hge t ht.2.2.2.1 ht.2.2.2.2 ht.2.2.1
    · rw [if_neg h]; exact Nat.zero_le _
  exact four_pairs_with_root_B l' br1 fr fw' w'r (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1, (hF t ht).2.2.1⟩) (by omega)

/-! ## 5. Structured Roadmap for Remaining Target 1 Integration (`sixLoss_near_near`)

    The theorems proved above give the full near–near foundation (`near_both_heavy`, `near_doors_exist`,
    `near_even_pile_cap`, `near_csite_door_centre_zero`, `near_hole_eq`, `near_csite_le_two_distinct`),
    the complete flow/stack/hole/centre-feed killer suite (`odd_way_to_centre_cap`, `odd_way_to_pair_cap`,
    `odd_way_to_solid_nbr_cap`, `hole_root_kill`, `hole_door_kill`, `stack_send_11`, `stack_send_3`,
    `stack_to_door_kill`, `stack_to_hole_root_kill`, `stack_to_hole_door_kill`, `stack_to_centre_kill`),
    Stage 1 (`near_shut_holes`), `claim_Z1` (`|Z_A| = 6`), the shared-door killers (`shared_door_no_even_pile`,
    `shared_door_not_csite`, `shared_door_biflow`, `shared_door_heavy_6`), the full double-C-site-door
    closure (`near_two_csite_doors_false`), and `H_r` collapse pieces (`near_Hr_no_two_pair_live`,
    `near_Hr_no_pair_with_four`).

    ### Complete Case Tree to Assemble `sixLoss_near_near` (feeds `sixLoss_elim_of_near_and_far` in `SevenFarShut.lean`)

    1. **Shared door (`w = w'`):**
       - Already proved: `B e = B f = 0`, `A w = 0`. Let `u` be the 4th non-root even site (`B u = 0`, no pairs).
       - `shared_door_biflow` kills every board where `U_tot ≥ 8 ∧ W(e) ≥ 4 ∧ W(f) ≥ 4` except the single
         parity-obstruction `U_e = 3, U_f = 3, M = {(1,3)}` (`W(e) = W(f) = 5`, `#Csites = A u ≤ 1`,
         `#FreeHoles ≤ 2`, closed by `near_shut_holes` / `stack_to_hole_*_kill` / `H_r` collapse since only
         ONE door `w` serves both `e` and `f`, blocked by `remWeight ≥ 4` on the opposite centre!).
       - `shared_door_heavy_6` kills `pairs(e) = 2, pairs(f) = 4` with `A f = 1` (and with `A f = 0`, ≥ 2 plain
         pairs on `f`).
       - Remaining `w = w'` cases (`U_tot ≤ 7` or `W(e) ≤ 3`): `A e = 0`, `#FreeHoles ≤ 2`; `w` is blocked by
         `W(f) ≥ 4` (or `stack_to_door_kill` when `(0,7)+(0,7)`), and `u` (if `u ∼ r`) is blocked by
         `unit_to_csite_door` (if `A u = 1`) or `pairs_door_cut` / `stack_door_cut` (if `A u = 0`, which forces
         `#Csites ≤ 1` and gives ≤ 5 gates).

    2. **Distinct doors (`w ≠ w'`), single C-site door (`A w = 1, A w' = 0`):**
       - Already proved: `A e = 0`, `#Csites = 1 + A f ≤ 2`, `B e + nearby e w ≤ 3`.
       - `pairs(e) = 3`: `B e = B f = 0`, all pairs of `e` bare, `4*A w + nearby e w = 7` (so by K1/K1b,
         `e ∉ G1(y)` for every pair `y` of `f`!). Close `#BarePairs ≥ 2` (`#FreeHoles ≤ 1` or `2` with `e ∉ G1`)
         via `near_shut_holes` / `stack_door_cut`, and `#BarePairs = 1` (`e` has `(0,7)`, `f` all plain) via
         2-connectivity on `K_sol(x)` + `stack_to_hole_*_kill`.
       - `pairs(e) ≤ 2` (`pairs(f) ≥ 4, B f = 0, W(f) ≥ 4`): by `near_Hr_no_pair_with_four`, NO `x ≁ f` and
         NOT `e` can touch `H_r`! Close via `near_shut_holes` (`|H_bad| ≤ 1`), K1/K2 (`f ∉ G1` or `e ∉ G1`
         when `|H_bad| = 2`), and 2-connectivity on `K_sol(x_e)` + `K_sol(y)` (`stack_through_hole_to_pair_kill`
         when `#FreeHoles = 3` or `4` forces `|H_bad| ≤ 2`).

    3. **Distinct doors (`w ≠ w'`), void doors (`A w = A w' = 0`):**
       - **`A e = A f = 0` (`#Csites = 0`, `#FreeHoles + #BarePairs = 2`):**
         * `#FreeHoles = 2, #BarePairs = 0`: `six_plain` rules out all-single pairs; otherwise a plain stack `x`
           exists and `claim_Z1` (`Z_A = {e, f, w, w', h1, h2}`, `S_A = S_sol`) + `hole_root_kill` +
           `hole_door_kill` + `stack_to_door_kill` + disjoint/intersecting `(p_x, p_y)` kills every case!
         * `#FreeHoles = 1, #BarePairs = 1`: `|H_bad| ≤ 1`, closed by `near_shut_holes` + `hole_root_kill` +
           `stack_send_11` (turning bare `b` into `(1, 4+)` if reached from a plain stack or two plain pairs) +
           disjoint/intersecting `(p_x, p_y)` when `W(e) ≤ 3`.
         * `#FreeHoles = 0, #BarePairs = 2`: `near_shut_holes` + `stack_door_cut` / `pairs_door_cut` (5 gates)
           + disjoint/intersecting `(p_x, p_y)` for `(0, 7) + (0, 7)` (gives `f ∉ G1(x)`, 5 gates).
       - **`A e = 1, A f = 0` (`#Csites = 1`, `W(e) ≥ 4`, `#FreeHoles + #BarePairs = 3`):**
         * `#FreeHoles ≤ 1`: `near_shut_holes` + `stack_door_cut` / `pairs_door_cut` + K1/K2.
         * `#FreeHoles = 2, #BarePairs = 1`: `|H_bad| ≤ 1` as above; `|H_bad| = 2` (zero internal holes) uses
           K1/K2 + `stack_to_centre_kill` + local two-layer gates / Menger cut to `H_d(w')` (eliminating even
           the tightest case `A e = 1, b = (0,5), y = (1,9), h1 ∼ w', h2 ∼ w'`).
         * `#FreeHoles = 3, #BarePairs = 0`: `W(e) ≥ 5`, plain stack on `e` or `f`; 2-connectivity forces
           internal free hole(s), dropping `|H_bad| ≤ 2`, then K1/K2 + `local_two_layer_gates`.
       - **`A e = 1, A f = 1` (`#Csites = 2`, `W(e) ≥ 4, W(f) ≥ 4`, `#FreeHoles + #BarePairs = 4`):**
         * Every pair on a zero-bare-pair centre satisfies `remWeight ≥ 4` AND `W ≥ 5`.
         * `centre_cross_send_11` (generalizing `no_touch` to arbitrary target `z`) + `stack_send_11` force
           disjoint internal holes `h_e ≠ h_f` (by 2-connectivity + `stack_through_hole_to_pair_kill`),
           or local two-layer gates (`G1(y) = {f, h}`, `G2 = {w'}`, only 3 gates < 6!), closing all `#FreeHoles ≤ 4`. -/

end Seven

#print axioms Seven.sixLoss_big
#print axioms Seven.sixLoss_pair_near_centre
#print axioms Seven.near_even_pile_cap
#print axioms Seven.near_not_both_piles
#print axioms Seven.near_both_heavy
#print axioms Seven.near_doors_exist
#print axioms Seven.near_csite_door_centre_zero
#print axioms Seven.near_hole_eq
#print axioms Seven.near_csite_le_two_distinct
#print axioms Seven.odd_way_to_centre_cap
#print axioms Seven.odd_way_to_pair_cap
#print axioms Seven.odd_way_to_solid_nbr_cap
#print axioms Seven.hole_root_kill
#print axioms Seven.hole_door_kill
#print axioms Seven.stack_send_11
#print axioms Seven.stack_send_3
#print axioms Seven.stack_to_door_kill
#print axioms Seven.stack_to_hole_root_kill
#print axioms Seven.stack_to_hole_door_kill
#print axioms Seven.stack_to_centre_kill
#print axioms Seven.shared_door_no_even_pile
#print axioms Seven.shared_door_not_csite
#print axioms Seven.shared_door_biflow
#print axioms Seven.shared_door_heavy_6
#print axioms Seven.near_shut_holes
#print axioms Seven.claim_Z1
#print axioms Seven.near_two_csite_doors_false
#print axioms Seven.near_Hr_no_two_pair_live
#print axioms Seven.near_Hr_no_pair_with_four
