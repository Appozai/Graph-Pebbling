import SevenFewTools
import SevenCommonGate
import SevenHubFamily

/-! # Target 3: Many-Pairs / Rich-Door Universal Closure Toolkit & Theorems

    Universal Lean 4.34.1 proofs (Core Lean, no Mathlib, `autoImplicit false`, standard axioms only)
    for the Many-Pairs / Rich branch of `Seven.LeastLeft`:

    1. **Exact Mass, Exact Hole Budget, Empty `R_sol`, & `rich_groups_disjoint`**:
       - `few_exact_mass`: `FewWin` + `fill_free_prism_wins` forces `mass A + mass B = 2 * p`.
       - `exact_hole_budget`: exact equality `|Hole| + 2p = |Csite| + 2j + 2(o(B) + f)`.
       - `no_solid_odd_way_to_r`: `R_sol = ∅` on every minimal counterexample (`minimal_D1_sum_le_one`).
       - `rich_groups_disjoint` & `rich_groups_disjoint_B`: sharpens `rich_count` on `C = B + halfFloor A`
         to eliminate **shared hubs** (Point 5), producing pairwise-disjoint rich groups `(w_i, y_i, T_i)`
         with exact `Unused` slack (`|RE| + |RO| ≥ (δ + s + 1) + |Unused|`), `C y_i ≤ 1`, `C w_i = 0`,
         `around C e = 3`, `around C (hb w) = 2`, no pair touching any rich door or two rich hubs/centres,
         and no rich hub/centre touching an odd door (`C q % 2 = 1`).
    2. **Odd-Hub, `j > 0`, `OneCentre`, Hole-at-`r`/Door/Centre, & C-Site Contraction Killers**:
       - `unit_to_door_through`: odd-hub `unit_to_door` allowing the `B`-odd walk to pass right through `f` (`W ≥ 5`).
       - `no_pair_to_weight6_centre` & `no_rich_to_solid_nbr_of_6`: no pair or heavy group reaches a solid neighbor
         of any weight-≥6 centre/hub (even or odd) through `B`-odd sites (arbitrary free holes allowed).
       - `unit_cross_centre_to_door`: kills `OneCentre` (`load = 1`) bridges into protected doors.
       - `no_touch_centre_any`: `restWeight ≥ 4` group has no solid way to a solid neighbor of a weight-≥5 centre/hub.
       - `double_push_to_hole`, `no_hole_at_r_of_rest4`, `no_hole_at_door_of_rest4`, `no_hole_at_centre_of_rest4`,
         `no_hole_at_r_of_stack`, `no_hole_at_r_of_hub`: forbids `B`-occupied sites touching `r`, weight-≥4 doors,
         or weight-≥6 centres from touching solid components of rich groups / stacks / hubs.
       - `fullLoad_law` & `fullUnit_ge_half_C`: generalizes `load_law` to `j > 0` (`A`-pairs `2 ≤ A t`).
       - `c_site_rich_even_odd3_absurd` & `c_site_rich_odd_odd2_absurd`: closes C-site rich doors with bare odd pairs
         via `closed_wins` (`minimal_subset_contract_wins`).
    3. **Multi-Group Portal & Shared-Hole Killers**:
       - `hole_bridge_and_heavy`, `two_holes_feed_K`, `three_groups_one_site`, `two_disjoint_odd_to_r_absurd`.
    4. **Universal Closure Theorems for Target 3**:
       - `defect_charging_contradiction`: zero-fraction involution double-counting proving `(3 - δ) * |I| ≤ 2 * |H|`,
         closing all three regimes `(δ, s) ∈ {(0,1), (1,1), (0,2)}` uniformly for any `f ≥ 7`.
       - `seven_pairs_no_free_hole_shut`: `common_gate` closure for `p + evenCount B ≤ n + 6` (covering all
         `f = 7, j = 0`, both `s = 1` and `s = 2`) with no free holes and protected even doors.
       - `rich_weight7_shut`: complete end-to-end universal closure of all `W(y_i) ≥ 7` rich-group configurations
         across all `(δ, s) ∈ {(0,1), (1,1), (0,2)}`, all `f ≥ 7`, arbitrary free holes, solid odd hubs,
         stacked even centres, and C-site even centres. -/

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-! ## 1. Exact Mass, Exact Hole Budget, Empty `R_sol`, and Disjoint Rich Groups -/

/-- Under `FewWin`, every losing board of mass `≥ 2p` on a 2-connected ecc-3 graph has exact mass `2p`. -/
theorem few_exact_mass {c : Connected G} (d : Within G r) (hk : IsKConnected G 2)
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (few : FewWin G c r A B) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    mass G A + mass G B = 2 * piRooted G c r 1 := by
  apply Classical.byContradiction; intro ne
  obtain ⟨_,_,_,_,hff,_⟩ := few_no_fill_if_slack bad (by omega) few
  exact bad (fill_free_prism_wins c d hk big hff)

/-- Exact hole budget whenever `mass A + mass B = 2p`. -/
theorem exact_hole_budget {p : Nat} (eqm : mass G A + mass G B = 2 * p) :
    sites G (Hole A B) + 2 * p = sites G (Csite A B) + 2 * pairSum G A + 2 * (oddCount G B + pairSum G B) := by
  have h := hole_split (G:=G) (A:=A) (B:=B)
  have a := mass_eq_two_pairSum_add_odd G A
  have b := mass_eq_two_pairSum_add_odd G B
  have c := evenCount_add_oddCount G A
  have d := evenCount_add_oddCount G B
  omega

/-- On every minimal counterexample (`GoalBelow`), `R_sol` is empty: no solid odd site has a solid odd way to `r`. -/
theorem no_solid_odd_way_to_r {c : Connected G} (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {v : V}
    (ov : B v % 2 = 1) (av : 1 ≤ A v) :
    ¬ Way G (fun u => B u % 2 = 1 ∧ 1 ≤ A u) r v := by
  intro w
  cases w.rev with
  | edge h =>
    have := minimal_D1_sum_le_one d hk below big bad (G.symm h)
    omega
  | step h s _ =>
    have := minimal_D1_sum_le_one d hk below big bad (G.symm h)
    omega

open Classical in
/-- Helper: the image of `P` under `f` has at most `sites G P` sites. -/
private theorem sites_image_le {P : V → Prop} (f : V → V) :
    sites G (fun v => ∃ e, P e ∧ f e = v) ≤ sites G P := by
  have ex : ∀ v, ∃ e, (∃ e', P e' ∧ f e' = v) → P e ∧ f e = v := fun v => by
    by_cases h : ∃ e', P e' ∧ f e' = v
    · obtain ⟨e,he⟩ := h; exact ⟨e,fun _ => he⟩
    · exact ⟨v,fun q => absurd q h⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice ex
  exact sites_inj g (fun v hv => (hg v hv).1) fun a b ha hb eq => by
    have sa := (hg a ha).2; have sb := (hg b hb).2; rw [← sa,eq,sb]

open Classical in
/-- Helper: if `loadOn G C T = 2` and every `x ∈ T` has `2 ≤ C x`, then `T` has at most two distinct sites. -/
private theorem load_two_at_most_two {C : Board V} {T : V → Prop} (hT : ∀ x, T x → 2 ≤ C x)
    (h2 : loadOn G C T = 2) {x x' : V} (tx : T x) (tx' : T x') (ne : x ≠ x') :
    ∀ v, T v → v = x ∨ v = x' := by
  intro v tv
  apply Classical.byContradiction; intro no
  have vx : v ≠ x := fun q => no (.inl q)
  have vx' : v ≠ x' := fun q => no (.inr q)
  have ge3 : total G.verts (fun u => (if u = x then 1 else 0) + (if u = x' then 1 else 0) + if u = v then 1 else 0) ≤
      loadOn G C T := total_le_total fun u _ => by
    by_cases q1 : u = x
    · subst q1; have := hT u tx; simp only [if_pos tx,if_true,if_neg ne,if_neg vx.symm]; omega
    · by_cases q2 : u = x'
      · subst q2; have := hT u tx'; simp only [if_pos tx',if_neg q1,if_true,if_neg vx'.symm]; omega
      · by_cases q3 : u = v
        · subst q3; have := hT u tv; simp only [if_pos tv,if_neg q1,if_neg q2,if_true]; omega
        · simp only [if_neg q1,if_neg q2,if_neg q3]; exact Nat.zero_le _
  rw [total_add,total_add,total_ite_eq G.nodup (G.complete x) 1,total_ite_eq G.nodup (G.complete x') 1,
    total_ite_eq G.nodup (G.complete v) 1] at ge3
  omega

open Classical in
/-- **Disjoint rich groups with exact `Unused` slack (eliminates shared hubs universally).**
    Refines `rich_count` on any `Costly` board `C` (`C r = 0`, `Within G r`):
    - `RE` = even centres (`C e = 0, ¬ e ∼ r, around C e = 3`) with injective private doors `dl e ∼ r`;
    - `RO` = odd-hub doors (`w ∼ r, C w = 0`) with injective private odd hubs `hb w ∼ w` (`C (hb w) = 1, around C (hb w) = 2`);
    - `Unused` = unused nonroot even sites (`C v % 2 = 0, v ≠ r`), disjoint from `RE, dl(RE), RO, hb(RO)`;
    - Exact slack count: `pairSum C + 1 + |Unused| ≤ evenCount C + |RE| + |RO|`;
    - No pair of `C` touches any rich door or two distinct rich hubs/centres, and no rich hub/centre touches an odd door. -/
theorem rich_groups_disjoint {C : Board V} (d : Within G r) (co : Costly G r C) (cr : C r = 0) :
    ∃ (RE RO Unused : V → Prop) (dl hb : V → V),
      pairSum G C + 1 + sites G Unused ≤ evenCount G C + sites G RE + sites G RO ∧
      (∀ e, RE e → C e = 0 ∧ e ≠ r ∧ ¬ G.adj e r ∧ G.adj e (dl e) ∧ G.adj (dl e) r ∧ C (dl e) = 0 ∧
        around G C e = 3 ∧ (∀ x, 2 ≤ C x → ¬ G.adj x (dl e)) ∧ (∀ q, G.adj e q → G.adj q r → C q % 2 = 0)) ∧
      (∀ e1 e2, RE e1 → RE e2 → dl e1 = dl e2 → e1 = e2) ∧
      (∀ w, RO w → G.adj w r ∧ C w = 0 ∧ hb w ≠ r ∧ G.adj (hb w) w ∧ C (hb w) = 1 ∧
        around G C (hb w) = 2 ∧ (∀ x, 2 ≤ C x → ¬ G.adj x w) ∧ (∀ q, G.adj (hb w) q → G.adj q r → C q % 2 = 0)) ∧
      (∀ w1 w2, RO w1 → RO w2 → hb w1 = hb w2 → w1 = w2) ∧
      (∀ e w, RE e → RO w → dl e ≠ w ∧ e ≠ hb w ∧ e ≠ w ∧ dl e ≠ hb w) ∧
      (∀ x, 2 ≤ C x →
        (∀ e1 e2, RE e1 → RE e2 → G.adj x e1 → G.adj x e2 → e1 = e2) ∧
        (∀ w1 w2, RO w1 → RO w2 → G.adj x (hb w1) → G.adj x (hb w2) → w1 = w2) ∧
        (∀ e w, RE e → RO w → G.adj x e → ¬ G.adj x (hb w))) ∧
      (∀ v, Unused v → C v % 2 = 0 ∧ v ≠ r ∧ (∀ e, RE e → v ≠ e ∧ v ≠ dl e) ∧ (∀ w, RO w → v ≠ w ∧ v ≠ hb w)) := by
  have c8 := co.cost8
  obtain ⟨key,hk⟩ : ∃ key : V → V, ∀ x, 2 ≤ C x → Key G r C x (key x) := by
    refine Classical.axiomOfChoice (r:=fun x e => 2 ≤ C x → Key G r C x e) fun x => ?_
    by_cases q : 2 ≤ C x
    · obtain ⟨e,h⟩ := exists_key d c8 cr q; exact ⟨e,fun _ => h⟩
    · exact ⟨x,fun k => (q k).elim⟩
  let T : V → V → Prop := fun e x => 2 ≤ C x ∧ key x = e
  let load : V → Nat := fun e => loadOn G C (T e)
  have key_of : ∀ e, 1 ≤ load e → ∃ x, 2 ≤ C x ∧ key x = e ∧ Key G r C x e := fun e h => by
    obtain ⟨x,t,p⟩ := load_some (G:=G) (C:=C) (T:=T e) h
    exact ⟨x,p,t.2,t.2 ▸ hk x p⟩
  obtain ⟨dl,hd⟩ : ∃ dl : V → V, ∀ e, 1 ≤ load e → ¬ G.adj e r → G.adj e (dl e) ∧ G.adj (dl e) r := by
    refine Classical.axiomOfChoice (r:=fun e w => 1 ≤ load e → ¬ G.adj e r → G.adj e w ∧ G.adj w r) fun e => ?_
    by_cases q : 1 ≤ load e ∧ ¬ G.adj e r
    · obtain ⟨x,_,_,K⟩ := key_of e q.1
      rcases K.2.2 with D | ⟨_,_,w,h⟩
      · exact (q.2 D.1).elim
      · exact ⟨w,fun _ _ => h⟩
    · exact ⟨e,fun a b => (q ⟨a,b⟩).elim⟩
  let exc : V → Nat := fun e => if G.adj e r then 0 else load e - 1
  let sum : V → Nat := fun w => total G.verts fun e => if w = dl e then exc e else 0
  have h1 : total G.verts load = pairSum G C := by
    have sw := total_swap G.verts G.verts (fun x e => if e = key x then C x / 2 else 0)
    have l : total G.verts load = total G.verts (fun e => total G.verts fun x => if e = key x then C x / 2 else 0) :=
      total_congr fun e _ => total_congr fun x _ => by
        by_cases p : 2 ≤ C x
        · by_cases q : e = key x
          · rw [if_pos (show T e x from ⟨p,q.symm⟩),if_pos q]
          · rw [if_neg (fun t : T e x => q t.2.symm),if_neg q]
        · rw [if_neg (fun t : T e x => p t.1)]; split <;> omega
    rw [l,← sw]
    exact total_congr fun x _ => total_ite_eq G.nodup (G.complete (key x)) _
  have h2 : total G.verts sum = total G.verts exc := by
    have sw := total_swap G.verts G.verts (fun e w => if w = dl e then exc e else 0)
    show total G.verts (fun w => total G.verts fun e => if w = dl e then exc e else 0) = _
    rw [← sw]
    exact total_congr fun e _ => total_ite_eq G.nodup (G.complete (dl e)) _
  have mid : ∀ {e x}, ¬ G.adj e r → T e x → G.adj x e := fun {e x} n t => by
    rcases (t.2 ▸ hk x t.1 : Key G r C x e).2.2 with D | D
    · exact (n D.1).elim
    · exact D.2.1
  have even_of : ∀ e, 1 ≤ load e → C e % 2 = 0 ∧ e ≠ r := fun e h => by
    obtain ⟨x,_,_,K⟩ := key_of e h; exact ⟨K.1,K.2.1⟩
  have heavy : ∀ e, 1 ≤ exc e → ¬ G.adj e r ∧ G.adj e (dl e) ∧ G.adj (dl e) r ∧ load e ≤ 3 ∧ C (dl e) % 2 = 0 ∧ load (dl e) = 0 ∧
      ∀ e', 1 ≤ exc e' → dl e' = dl e → e' = e := fun e h => by
    have n : ¬ G.adj e r := fun a => by simp only [exc,if_pos a] at h; omega
    have h2l : 2 ≤ load e := by simp only [exc,if_neg n] at h; omega
    obtain ⟨a,b⟩ := hd e (by omega) n
    obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=T e) (e:=e) (fun x t => mid n t) 2 h2l
    have one := pass_one a D
    refine ⟨n,a,b,?_,?_,?_,fun e' h' same => ?_⟩
    · apply Classical.byContradiction; intro big
      obtain ⟨W,le,m,D,_⟩ := pull_in (C:=C) (T:=T e) (e:=e) (fun x t => mid n t) 4 (by omega : 4 ≤ load e)
      exact co.two le b (pass_two a D) (by omega)
    · apply Classical.byContradiction; intro o
      refine co.two (W:=addBoard W (single (dl e) 1)) (fun v => ?_) b (plus_two one (lone _ 1)) (by rw [mass_add,mass_single]; omega)
      have l := le v; have p := (s v).1
      simp only [addBoard,single]; split
      · next q => subst q; omega
      · omega
    · apply Nat.eq_zero_of_not_pos; intro k
      obtain ⟨x,px,kx,K⟩ := key_of _ k
      have D' : Door1 G r C x (dl e) := by
        rcases K.2.2 with D | D
        · exact D
        · exact (D.1 b).elim
      have wx : W x = 0 := Nat.eq_zero_of_not_pos fun q => by
        have := ((s x).2 q).2; rw [kx] at this; exact n (this ▸ b)
      obtain ⟨_,c | ⟨y,oy,c,c'⟩⟩ := D'
      · refine co.two (W:=addBoard W (single x 2)) (fun v => ?_) b (plus_two one (pass_one c (lone x 2))) (by rw [mass_add,mass_single]; omega)
        have l := le v
        simp only [addBoard,single]; split
        · next q => subst q; omega
        · omega
      · have xy := adj_ne c
        refine co.two (W:=addBoard W (addBoard (single x 2) (single y 1))) (fun v => ?_) b
          (plus_two one (pass_one c' (plus_two (pass_one c (lone x 2)) (lone y 1)))) (by simp only [mass_add,mass_single]; omega)
        have l := le v; have p := (s v).1
        simp only [addBoard,single]
        by_cases q : v = x
        · subst q; rw [if_pos rfl,if_neg xy]; omega
        · rw [if_neg q]; split
          · next q => subst q; omega
          · omega
    · apply Classical.byContradiction; intro ne
      have n' : ¬ G.adj e' r := fun a => by simp only [exc,if_pos a] at h'; omega
      have h2l' : 2 ≤ load e' := by simp only [exc,if_neg n'] at h'; omega
      obtain ⟨a',_⟩ := hd e' (by omega) n'
      obtain ⟨W',le',m',D',s'⟩ := pull_in (C:=C) (T:=T e') (e:=e') (fun x t => mid n' t) 2 h2l'
      refine co.two (W:=addBoard W W') (fun v => ?_) b (plus_two one (same ▸ pass_one a' D')) (by rw [mass_add]; omega)
      have l := le v; have l' := le' v
      have : W v = 0 ∨ W' v = 0 := by
        by_cases q : 0 < W v
        · right; exact Nat.eq_zero_of_not_pos fun q' => ne (((s' v).2 q').2.symm.trans ((s v).2 q).2)
        · left; omega
      simp only [addBoard]; omega
  let RE : V → Prop := fun e => ¬ G.adj e r ∧ load e = 3
  let D_RE : V → Prop := fun v => ∃ e, RE e ∧ dl e = v
  let RO : V → Prop := fun w => G.adj w r ∧ load w = 2
  let Unused : V → Prop := fun v => C v % 2 = 0 ∧ v ≠ r ∧ load v = 0 ∧ sum v = 0
  have hRE_exc : ∀ e, RE e → 1 ≤ exc e := fun e h => by simp only [exc,if_neg h.1,h.2]; omega
  have hD_RE_sum : ∀ e, RE e → 1 ≤ sum (dl e) := fun e h => by
    have := le_total_of_mem (f:=fun u => if dl e = dl u then exc u else 0) (G.complete e)
    rw [if_pos rfl] at this; have := hRE_exc e h; dsimp only [sum]; omega
  have point : ∀ v, load v + sum v + (if Unused v then 1 else 0) ≤
      ((if C v % 2 = 0 ∧ v ≠ r then 1 else 0) + (if D_RE v then 1 else 0) + if RO v then 1 else 0) + exc v := fun v => by
    by_cases a : G.adj v r
    · have ev : exc v = 0 := by simp only [exc,if_pos a]
      by_cases some : ∃ e, 1 ≤ exc e ∧ dl e = v
      · obtain ⟨e,he,ee⟩ := some
        obtain ⟨n,_,_,l3,cv,lv,uniq⟩ := heavy e he
        rw [ee] at cv lv uniq
        have hsum_pos : 1 ≤ sum v := by
          have := le_total_of_mem (f:=fun u => if v = dl u then exc u else 0) (G.complete e)
          rw [if_pos ee.symm] at this; dsimp only [sum]; omega
        have nUn : ¬ Unused v := fun q => by omega
        have nRO : ¬ RO v := fun q => by omega
        have es : sum v ≤ load e - 1 := by
          have : sum v ≤ total G.verts (fun u => if u = e then load e - 1 else 0) := total_le_total fun u _ => by
            by_cases q : v = dl u
            · rw [if_pos q]
              by_cases z : 1 ≤ exc u
              · have := uniq u z q.symm; subst this
                rw [if_pos rfl]; simp only [exc,if_neg n]; exact Nat.le_refl _
              · have : exc u = 0 := by omega
                rw [this]; exact Nat.zero_le _
            · rw [if_neg q]; exact Nat.zero_le _
          rw [total_ite_eq G.nodup (G.complete e)] at this; exact this
        rw [if_neg nUn,if_pos ⟨cv,adj_ne a⟩,if_neg nRO,lv,ev]
        by_cases three : load e = 3
        · have hD : D_RE v := ⟨e,⟨n,three⟩,ee⟩
          rw [if_pos hD]; omega
        · omega
      · have z : sum v = 0 := total_zero_of_all_zero fun u _ => by
          by_cases q : v = dl u
          · rw [if_pos q]; exact Nat.eq_zero_of_not_pos fun h => some ⟨u,h,q.symm⟩
          · rw [if_neg q]
        have nD : ¬ D_RE v := fun ⟨e,hre,ee⟩ => some ⟨e,hRE_exc e hre,ee⟩
        rw [ev,if_neg nD]
        have door : ∀ x, T v x → 2 ≤ C x ∧ Door1 G r C x v := fun x t => ⟨t.1,by
          rcases (t.2 ▸ hk x t.1 : Key G r C x v).2.2 with D | D
          · exact D
          · exact (D.1 a).elim⟩
        have le2 : load v ≤ 2 := by
          have := c8.doors_weight (T:=T v) (D:=fun u => u = v) fun x t => ⟨(door x t).1,v,rfl,(door x t).2⟩
          have s1 : sites G (fun u => u = v) = 1 := by
            rw [← total_ite_eq G.nodup (G.complete v) 1]; exact total_congr fun u _ => by by_cases q : u = v <;> simp [q]
          rw [s1] at this; exact this
        by_cases l0 : load v = 0
        · have nRO : ¬ RO v := fun q => by omega
          rw [if_neg nRO]
          by_cases ce : C v % 2 = 0
          · have hU : Unused v := ⟨ce,adj_ne a,l0,z⟩
            rw [if_pos hU,if_pos ⟨ce,adj_ne a⟩,l0,z]; omega
          · have nU : ¬ Unused v := fun q => ce q.1
            rw [if_neg nU,l0,z]; omega
        · have nU : ¬ Unused v := fun q => l0 q.2.2.1
          rw [if_neg nU,if_pos (even_of v (by omega)),z]
          by_cases l2 : load v = 2
          · rw [if_pos (show RO v from ⟨a,l2⟩)]; omega
          · omega
    · have z : sum v = 0 := total_zero_of_all_zero fun u _ => by
        by_cases q : v = dl u
        · rw [if_pos q]; exact Nat.eq_zero_of_not_pos fun h => a (q ▸ (heavy u h).2.2.1)
        · rw [if_neg q]
      have nRO : ¬ RO v := fun q => a q.1
      have nD : ¬ D_RE v := fun ⟨e,hre,ee⟩ => a (ee ▸ (heavy e (hRE_exc e hre)).2.2.1)
      have ev : exc v = load v - 1 := by simp only [exc,if_neg a]
      rw [if_neg nRO,if_neg nD]
      by_cases l0 : load v = 0
      · by_cases ce : C v % 2 = 0 ∧ v ≠ r
        · have hU : Unused v := ⟨ce.1,ce.2,l0,z⟩
          rw [if_pos hU,if_pos ce,l0,z,ev]; omega
        · have nU : ¬ Unused v := fun q => ce ⟨q.1,q.2.1⟩
          rw [if_neg nU,l0,z,ev]; omega
      · have nU : ¬ Unused v := fun q => l0 q.2.2.1
        rw [if_neg nU,if_pos (even_of v (by omega)),z,ev]; omega
  have all := total_le_total (xs:=G.verts) fun v _ => point v
  rw [total_add,total_add,total_add,total_add,total_add,h1,h2] at all
  have sEv : sites G (fun v => C v % 2 = 0 ∧ v ≠ r) = total G.verts (fun v => if C v % 2 = 0 ∧ v ≠ r then 1 else 0) :=
    total_congr fun v _ => by by_cases h : C v % 2 = 0 ∧ v ≠ r <;> simp [h]
  have sUn : sites G Unused = total G.verts (fun v => if Unused v then 1 else 0) :=
    total_congr fun v _ => by by_cases h : Unused v <;> simp [h]
  have sDRE : sites G D_RE = total G.verts (fun v => if D_RE v then 1 else 0) :=
    total_congr fun v _ => by by_cases h : D_RE v <;> simp [h]
  have sRO : sites G RO = total G.verts (fun v => if RO v then 1 else 0) :=
    total_congr fun v _ => by by_cases h : RO v <;> simp [h]
  have hDRE_le : sites G D_RE ≤ sites G RE := sites_image_le dl
  have hdrop := sites_drop (G:=G) (p:=fun v => C v % 2 = 0) (a:=r) (by rw [cr])
  rw [sites_evens] at hdrop
  have hcount : pairSum G C + 1 + sites G Unused ≤ evenCount G C + sites G RE + sites G RO := by omega
  have hRE_props : ∀ e, RE e → C e = 0 ∧ e ≠ r ∧ ¬ G.adj e r ∧ G.adj e (dl e) ∧ G.adj (dl e) r ∧ C (dl e) = 0 ∧
      around G C e = 3 ∧ (∀ x, 2 ≤ C x → ¬ G.adj x (dl e)) ∧ (∀ q, G.adj e q → G.adj q r → C q % 2 = 0) := by
    intro e hre
    obtain ⟨n,a,b,_,cdl,_,_⟩ := heavy e (hRE_exc e hre)
    obtain ⟨ce_ev,er⟩ := even_of e (by omega : 1 ≤ load e)
    have hce0 : C e = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have h2e : 2 ≤ C e := by omega
      obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=T e) (e:=e) (fun x t => mid n t) 2 (by have : loadOn G C (T e) = 3 := hre.2; omega)
      have we0 : W e = 0 := Nat.eq_zero_of_not_pos fun q => G.irrefl e (mid n ((s e).2 q))
      refine co.two (W:=addBoard W (single e 2)) (fun v => ?_) b (pass_two a (delivers_plus (i:=2) (j:=2) D (lone e 2)))
        (by rw [mass_add,mass_single]; omega)
      have lv := le v; simp only [addBoard,single]; split
      · next q => subst q; omega
      · omega
    have hcdl0 : C (dl e) = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      have h2d : 2 ≤ C (dl e) := by omega
      exact co.two (W:=single (dl e) 2) (fun v => by by_cases q : v = dl e <;> simp [single,q] <;> omega)
        b (lone (dl e) 2) (by rw [mass_single]; omega)
    have har_ge : 3 ≤ around G C e := by
      rw [← hre.2]
      refine total_le_total fun x _ => ?_
      by_cases tx : T e x
      · rw [if_pos tx,if_pos (mid n tx)]; exact Nat.le_refl _
      · rw [if_neg tx]; exact Nat.zero_le _
    have har_le : around G C e ≤ 3 := by
      apply Nat.le_of_not_gt; intro h4
      obtain ⟨W,le,m,D,_⟩ := pull_in (C:=C) (T:=fun x => G.adj x e) (e:=e) (fun _ h => h) 4 h4
      exact co.two le b (pass_two a D) (by omega)
    have hno_dl : ∀ x, 2 ≤ C x → ¬ G.adj x (dl e) := fun x px xdl => by
      by_cases h4x : 4 ≤ C x
      · exact co.two (W:=single x 4) (fun v => by by_cases q : v = x <;> simp [single,q] <;> omega)
          b (pass_two xdl (lone x 4)) (by rw [mass_single]; omega)
      · have hx1 : C x / 2 = 1 := by omega
        have h2rest : 2 ≤ loadOn G C (fun v => T e v ∧ v ≠ x) := by
          have hsp : load e ≤ loadOn G C (fun v => T e v ∧ v ≠ x) + total G.verts (fun v => if v = x then C x / 2 else 0) := by
            unfold load loadOn; rw [← total_add]
            refine total_le_total fun v _ => ?_
            by_cases vx : v = x
            · subst vx; by_cases tv : T e v <;> simp [tv]
            · by_cases tv : T e v <;> simp [tv,vx]
          rw [total_ite_eq G.nodup (G.complete x)] at hsp; omega
        obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=fun v => T e v ∧ v ≠ x) (e:=e) (fun v h => mid n h.1) 2 h2rest
        have wx0 : W x = 0 := Nat.eq_zero_of_not_pos fun q => ((s x).2 q).2 rfl
        refine co.two (W:=addBoard W (single x 2)) (fun v => ?_) b (plus_two (pass_one a D) (pass_one xdl (lone x 2)))
          (by rw [mass_add,mass_single]; omega)
        have lv := le v; simp only [addBoard,single]; split
        · next q => subst q; omega
        · omega
    have hno_odd_door : ∀ q, G.adj e q → G.adj q r → C q % 2 = 0 := fun q eq qr => by
      apply Classical.byContradiction; intro oq
      obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=T e) (e:=e) (fun v t => mid n t) 2 (by have : loadOn G C (T e) = 3 := hre.2; omega)
      refine co.two (W:=addBoard W (single q 1)) (fun v => ?_) qr (plus_two (pass_one eq D) (lone q 1))
        (by rw [mass_add,mass_single]; omega)
      have lv := le v; have pv := (s v).1
      simp only [addBoard,single]; split
      · next h => subst h; omega
      · omega
    exact ⟨hce0,er,n,a,b,hcdl0,by omega,hno_dl,hno_odd_door⟩
  have hex_hb : ∀ w, ∃ h, RO w → h ≠ r ∧ G.adj h w ∧ C h = 1 ∧ (∀ x, T w x → G.adj x h) ∧ around G C h = 2 := by
    intro w
    by_cases hro : RO w
    · have door : ∀ x, T w x → 2 ≤ C x ∧ Door1 G r C x w := fun x t => ⟨t.1,by
        rcases (t.2 ▸ hk x t.1 : Key G r C x w).2.2 with D | D
        · exact D
        · exact (D.1 hro.1).elim⟩
      obtain ⟨x,tx,px⟩ := load_some (G:=G) (C:=C) (T:=T w) (by omega : 1 ≤ load w)
      have hhub : ∃ h, C h % 2 = 1 ∧ G.adj h w ∧ ∀ v, T w v → G.adj v h := by
        by_cases more : ∃ x', x' ≠ x ∧ T w x'
        · obtain ⟨x',ne,tx'⟩ := more
          obtain ⟨h,oh,xh,x'h,hw,_⟩ := c8.door_two ne.symm px (door x' tx').1 (door x tx).2 (door x' tx').2
          refine ⟨h,oh,hw,fun v tv => ?_⟩
          rcases load_two_at_most_two (fun u tu => tu.1) hro.2 tx tx' ne.symm v tv with rfl | rfl
          · exact xh
          · exact x'h
        · have only : ∀ v, T w v → v = x := fun v tv => Classical.byContradiction fun q => more ⟨v,q,tv⟩
          have h4x : 4 ≤ C x := by
            have : load w ≤ total G.verts (fun v => if v = x then C x / 2 else 0) := total_le_total fun v _ => by
              by_cases tv : T w v
              · rw [if_pos tv,if_pos (only v tv),only v tv]; exact Nat.le_refl _
              · rw [if_neg tv]; exact Nat.zero_le _
            rw [total_ite_eq G.nodup (G.complete x)] at this; omega
          rcases (door x tx).2.2 with xw | ⟨h,oh,xh,hw⟩
          · exact (co.two (W:=single x 4) (fun v => by by_cases q : v = x <;> simp [single,q] <;> omega)
              hro.1 (pass_two xw (lone x 4)) (by rw [mass_single]; omega)).elim
          · exact ⟨h,oh,hw,fun v tv => only v tv ▸ xh⟩
      obtain ⟨h,oh,hw,hall⟩ := hhub
      have hr : h ≠ r := fun q => by rw [q,cr] at oh; omega
      have har_ge : 2 ≤ around G C h := by
        rw [← hro.2]
        refine total_le_total fun v _ => ?_
        by_cases tv : T w v
        · rw [if_pos tv,if_pos (hall v tv)]; exact Nat.le_refl _
        · rw [if_neg tv]; exact Nat.zero_le _
      have har_le : around G C h ≤ 2 := by
        apply Nat.le_of_not_gt; intro h3
        obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=fun v => G.adj v h) (e:=h) (fun _ a => a) 3 h3
        have wh0 : W h = 0 := Nat.eq_zero_of_not_pos fun q => G.irrefl h ((s h).2 q)
        refine co.two (W:=addBoard W (single h 1)) (fun v => ?_) hro.1 (pass_two hw (delivers_plus (i:=3) (j:=1) D (lone h 1)))
          (by rw [mass_add,mass_single]; omega)
        have lv := le v; simp only [addBoard,single]; split
        · next q => subst q; omega
        · omega
      have hch1 : C h = 1 := by
        apply Nat.le_antisymm (Nat.le_of_not_gt fun h2 => ?_) (by omega)
        have h3h : 3 ≤ C h := by omega
        obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=fun v => G.adj v h) (e:=h) (fun _ a => a) 2 har_ge
        have wh0 : W h = 0 := Nat.eq_zero_of_not_pos fun q => G.irrefl h ((s h).2 q)
        refine co.two (W:=addBoard W (single h 2)) (fun v => ?_) hro.1 (pass_two hw (delivers_plus (i:=2) (j:=2) D (lone h 2)))
          (by rw [mass_add,mass_single]; omega)
        have lv := le v; simp only [addBoard,single]; split
        · next q => subst q; omega
        · omega
      exact ⟨h,fun _ => ⟨hr,hw,hch1,hall,by omega⟩⟩
    · exact ⟨w,fun q => (hro q).elim⟩
  obtain ⟨hb,hhb⟩ := Classical.axiomOfChoice hex_hb
  have hRO_props : ∀ w, RO w → G.adj w r ∧ C w = 0 ∧ hb w ≠ r ∧ G.adj (hb w) w ∧ C (hb w) = 1 ∧
      around G C (hb w) = 2 ∧ (∀ x, 2 ≤ C x → ¬ G.adj x w) ∧ (∀ q, G.adj (hb w) q → G.adj q r → C q % 2 = 0) := by
    intro w hro
    obtain ⟨hr,hw,hch1,hall,har2⟩ := hhb w hro
    have cw_ev : C w % 2 = 0 := (even_of w (by omega)).1
    have hcw0 : C w = 0 := by
      apply Nat.eq_zero_of_not_pos; intro hpos
      exact co.two (W:=single w 2) (fun v => by by_cases q : v = w <;> simp [single,q] <;> omega)
        hro.1 (lone w 2) (by rw [mass_single]; omega)
    have hno_w : ∀ x, 2 ≤ C x → ¬ G.adj x w := fun x px xw => by
      by_cases h4x : 4 ≤ C x
      · exact co.two (W:=single x 4) (fun v => by by_cases q : v = x <;> simp [single,q] <;> omega)
          hro.1 (pass_two xw (lone x 4)) (by rw [mass_single]; omega)
      · have hx1 : C x / 2 = 1 := by omega
        have h1rest : 1 ≤ loadOn G C (fun v => G.adj v (hb w) ∧ v ≠ x) := by
          have hsp : around G C (hb w) ≤ loadOn G C (fun v => G.adj v (hb w) ∧ v ≠ x) +
              total G.verts (fun v => if v = x then C x / 2 else 0) := by
            unfold around loadOn; rw [← total_add]
            refine total_le_total fun v _ => ?_
            by_cases vx : v = x
            · subst vx; by_cases av : G.adj v (hb w) <;> simp [av]
            · by_cases av : G.adj v (hb w) <;> simp [av,vx]
          rw [total_ite_eq G.nodup (G.complete x)] at hsp; omega
        obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=fun v => G.adj v (hb w) ∧ v ≠ x) (e:=hb w) (fun _ h => h.1) 1 h1rest
        have wx0 : W x = 0 := Nat.eq_zero_of_not_pos fun q => ((s x).2 q).2 rfl
        have wh0 : W (hb w) = 0 := Nat.eq_zero_of_not_pos fun q => G.irrefl (hb w) ((s (hb w)).2 q).1
        have xhb : x ≠ hb w := fun q => by rw [q] at px; omega
        refine co.two (W:=addBoard (addBoard W (single (hb w) 1)) (single x 2)) (fun v => ?_) hro.1
          (plus_two (pass_one hw (plus_two D (lone (hb w) 1))) (pass_one xw (lone x 2)))
          (by simp only [mass_add,mass_single]; omega)
        have lv := le v; simp only [addBoard,single]
        by_cases q1 : v = hb w
        · subst q1; rw [if_pos rfl,if_neg xhb.symm]; omega
        · by_cases q2 : v = x
          · subst q2; rw [if_neg q1,if_pos rfl]; omega
          · rw [if_neg q1,if_neg q2]; omega
    have hno_odd_door : ∀ q, G.adj (hb w) q → G.adj q r → C q % 2 = 0 := fun q hq qr => by
      apply Classical.byContradiction; intro oq
      obtain ⟨W,le,m,D,s⟩ := pull_in (C:=C) (T:=fun v => G.adj v (hb w)) (e:=hb w) (fun _ a => a) 1 (by
        have h2' : loadOn G C (fun v => G.adj v (hb w)) = 2 :=
          (total_congr fun v _ => by by_cases a : G.adj v (hb w) <;> simp [a]).trans har2
        omega)
      have wh0 : W (hb w) = 0 := Nat.eq_zero_of_not_pos fun k => G.irrefl (hb w) ((s (hb w)).2 k)
      have hqne : hb w ≠ q := adj_ne hq
      refine co.two (W:=addBoard (addBoard W (single (hb w) 1)) (single q 1)) (fun v => ?_) qr
        (plus_two (pass_one hq (plus_two D (lone (hb w) 1))) (lone q 1))
        (by simp only [mass_add,mass_single]; omega)
      have lv := le v; have pv := (s v).1
      simp only [addBoard,single]
      by_cases q1 : v = hb w
      · subst q1; rw [if_pos rfl,if_neg hqne]; omega
      · by_cases q2 : v = q
        · subst q2; rw [if_neg q1,if_pos rfl]; omega
        · rw [if_neg q1,if_neg q2]; omega
    exact ⟨hro.1,hcw0,hr,hw,hch1,har2,hno_w,hno_odd_door⟩
  have hhb_inj : ∀ w1 w2, RO w1 → RO w2 → hb w1 = hb w2 → w1 = w2 := fun w1 w2 r1 r2 eq => by
    apply Classical.byContradiction; intro ne
    obtain ⟨_,_,_,hall1,har1⟩ := hhb w1 r1
    obtain ⟨_,_,_,hall2,_⟩ := hhb w2 r2
    have h4 : load w1 + load w2 ≤ around G C (hb w1) := by
      unfold load loadOn around; rw [← total_add]
      refine total_le_total fun v _ => ?_
      by_cases t1 : T w1 v
      · have nt2 : ¬ T w2 v := fun t2 => ne (t1.2.symm.trans t2.2)
        rw [if_pos t1,if_neg nt2,if_pos (hall1 v t1)]; omega
      · by_cases t2 : T w2 v
        · rw [if_neg t1,if_pos t2,if_pos (eq ▸ hall2 v t2)]; omega
        · rw [if_neg t1,if_neg t2]; exact Nat.zero_le _
    omega
  have hRE_only : ∀ e x, RE e → 2 ≤ C x → G.adj x e → key x = e := fun e x hre px xe => by
    apply Classical.byContradiction; intro ne
    have har := (hRE_props e hre).2.2.2.2.2.2.1
    have hge : load e + total G.verts (fun v => if v = x then C x / 2 else 0) ≤ around G C e := by
      unfold load loadOn around; rw [← total_add]
      refine total_le_total fun v _ => ?_
      by_cases tv : T e v
      · have vx : v ≠ x := fun q => ne (q ▸ tv.2)
        rw [if_pos tv,if_neg vx,if_pos (mid hre.1 tv)]; omega
      · by_cases vx : v = x
        · subst vx; rw [if_neg tv,if_pos rfl,if_pos xe]; omega
        · rw [if_neg tv,if_neg vx]; exact Nat.zero_le _
    rw [total_ite_eq G.nodup (G.complete x)] at hge; omega
  have hRO_only : ∀ w x, RO w → 2 ≤ C x → G.adj x (hb w) → key x = w := fun w x hro px xh => by
    apply Classical.byContradiction; intro ne
    obtain ⟨_,_,_,hall,har⟩ := hhb w hro
    have hge : load w + total G.verts (fun v => if v = x then C x / 2 else 0) ≤ around G C (hb w) := by
      unfold load loadOn around; rw [← total_add]
      refine total_le_total fun v _ => ?_
      by_cases tv : T w v
      · have vx : v ≠ x := fun q => ne (q ▸ tv.2)
        rw [if_pos tv,if_neg vx,if_pos (hall v tv)]; omega
      · by_cases vx : v = x
        · subst vx; rw [if_neg tv,if_pos rfl,if_pos xh]; omega
        · rw [if_neg tv,if_neg vx]; exact Nat.zero_le _
    rw [total_ite_eq G.nodup (G.complete x)] at hge; omega
  refine ⟨RE,RO,Unused,dl,hb,hcount,hRE_props,
    fun e1 e2 h1 h2 eq => (heavy e1 (hRE_exc e1 h1)).2.2.2.2.2.2 e2 (hRE_exc e2 h2) eq.symm |> Eq.symm,
    hRO_props,hhb_inj,fun e w hre hro => ?_,fun x px => ?_,fun v hv => ?_⟩
  · have hdl0 := (heavy e (hRE_exc e hre)).2.2.2.2.2.1
    have hce0 := (hRE_props e hre).1
    have hcdl0 := (hRE_props e hre).2.2.2.2.2.1
    have hch1 := (hRO_props w hro).2.2.2.2.1
    exact ⟨fun q => by rw [q] at hdl0; omega, fun q => by rw [q] at hce0; omega,
      fun q => hre.1 (q ▸ hro.1), fun q => by rw [q] at hcdl0; omega⟩
  · refine ⟨fun e1 e2 h1 h2 a1 a2 => (hRE_only e1 x h1 px a1).symm.trans (hRE_only e2 x h2 px a2),
      fun w1 w2 h1 h2 a1 a2 => (hRO_only w1 x h1 px a1).symm.trans (hRO_only w2 x h2 px a2),
      fun e w hre hro ae ah => hre.1 (((hRE_only e x hre px ae).symm.trans (hRO_only w x hro px ah)) ▸ hro.1)⟩
  · refine ⟨hv.1,hv.2.1,fun e hre => ⟨fun q => by rw [q] at hv; omega, fun q => by have := hD_RE_sum e hre; rw [q] at hv; omega⟩,
      fun w hro => ⟨fun q => by rw [q] at hv; omega, fun q => by have := (hRO_props w hro).2.2.2.2.1; rw [q] at hv; omega⟩⟩

open Classical in
/-- `B`-side count corollary of `rich_groups_disjoint` for `C = addBoard B (halfFloor A)`. -/
theorem rich_groups_disjoint_B (d : Within G r) (co : Costly G r (addBoard B (halfFloor A))) :
    ∃ (RE RO Unused : V → Prop) (dl hb : V → V),
      oddCount G B + pairSum G B + 1 + sites G Unused ≤ G.order + sites G RE + sites G RO ∧
      (∀ e, RE e → addBoard B (halfFloor A) e = 0 ∧ e ≠ r ∧ ¬ G.adj e r ∧ G.adj e (dl e) ∧ G.adj (dl e) r ∧
        addBoard B (halfFloor A) (dl e) = 0 ∧ around G (addBoard B (halfFloor A)) e = 3 ∧
        (∀ x, 2 ≤ addBoard B (halfFloor A) x → ¬ G.adj x (dl e)) ∧
        (∀ q, G.adj e q → G.adj q r → addBoard B (halfFloor A) q % 2 = 0)) ∧
      (∀ e1 e2, RE e1 → RE e2 → dl e1 = dl e2 → e1 = e2) ∧
      (∀ w, RO w → G.adj w r ∧ addBoard B (halfFloor A) w = 0 ∧ hb w ≠ r ∧ G.adj (hb w) w ∧
        addBoard B (halfFloor A) (hb w) = 1 ∧ around G (addBoard B (halfFloor A)) (hb w) = 2 ∧
        (∀ x, 2 ≤ addBoard B (halfFloor A) x → ¬ G.adj x w) ∧
        (∀ q, G.adj (hb w) q → G.adj q r → addBoard B (halfFloor A) q % 2 = 0)) ∧
      (∀ w1 w2, RO w1 → RO w2 → hb w1 = hb w2 → w1 = w2) ∧
      (∀ e w, RE e → RO w → dl e ≠ w ∧ e ≠ hb w ∧ e ≠ w ∧ dl e ≠ hb w) ∧
      (∀ x, 2 ≤ addBoard B (halfFloor A) x →
        (∀ e1 e2, RE e1 → RE e2 → G.adj x e1 → G.adj x e2 → e1 = e2) ∧
        (∀ w1 w2, RO w1 → RO w2 → G.adj x (hb w1) → G.adj x (hb w2) → w1 = w2) ∧
        (∀ e w, RE e → RO w → G.adj x e → ¬ G.adj x (hb w))) ∧
      (∀ v, Unused v → addBoard B (halfFloor A) v % 2 = 0 ∧ v ≠ r ∧
        (∀ e, RE e → v ≠ e ∧ v ≠ dl e) ∧ (∀ w, RO w → v ≠ w ∧ v ≠ hb w)) := by
  obtain ⟨RE,RO,Unused,dl,hb,hcnt,h1,h2,h3,h4,h5,h6,h7⟩ := rich_groups_disjoint d co (costly_root co)
  have hm := halves_mono (G:=G) (C:=addBoard B (halfFloor A)) (fun v => Nat.le_add_right (B v) (halfFloor A v))
  have ev := evenCount_add_oddCount G (addBoard B (halfFloor A))
  exact ⟨RE,RO,Unused,dl,hb,by omega,h1,h2,h3,h4,h5,h6,h7⟩

/-! ## 2. Odd-Hub, `j > 0`, `OneCentre`, Hole-at-`r`/Door/Centre, & C-Site Contraction Killers -/

open Classical in
/-- **Odd-hub `unit_to_door` through `f`.** When an odd hub `f` has weight `≥ 5`, no pair has ANY `B`-odd way
    (even passing right through `f`!) to a solid neighbor `z ≠ f` of `f`'s door `g ∼ r`. -/
theorem unit_to_door_through (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {f g z x : V} {F : V → Prop}
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r)
    (of : B f % 2 = 1) (zg : G.adj z g) (hA : 1 ≤ A z) (oz : B z % 2 = 1) (zf : z ≠ f)
    (xz : x ≠ z) (px : 2 ≤ B x) (xf : x ≠ f)
    (w : Way G (fun v => B v % 2 = 1) z x)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ z ∧ (t = x → 4 ≤ B x))
    (five : 5 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0)) :
    False := by
  obtain ⟨P,hP,lost⟩ := odd_walk bad br xz px w
  have rz : r ≠ z := fun q => by rw [← q,br] at oz; omega
  have rx : r ≠ x := fun q => by rw [← q,br] at px; omega
  have nPr : ¬ P r := fun h => by have := (hP r h).1; omega
  let A1 : Board V := fun v => (if v = z then 0 else A v) + if v = g then 1 else 0
  let B1 : Board V := fun v => if v = z then 0 else if v = x then B v - 2 else if v = z then B v + 1 else if P v then B v - 1 else B v
  have c0 := cross_loss lost zg (T:=fun _ => False) (fun _ h => h.elim) (by rw [if_neg (Ne.symm xz),if_pos rfl]; omega)
  have c : ¬ Solves (Cart G K2Graph) (two A1 B1) (r,0) := fun h => c0 (prism_mono (fun v => by
    dsimp only [A1]; simp only [or_false]; exact Nat.le_refl _) (fun v => by
    dsimp only [B1]; simp only [or_false]; exact Nat.le_refl _) h)
  have b1r : B1 r = 0 := by dsimp only [B1]; rw [if_neg rz,if_neg rx,if_neg rz,if_neg nPr,br]
  have law := load_law c b1r fr fg gr
  have fg' : f ≠ g := adj_ne fg
  have hAf : A1 f = A f := by dsimp only [A1]; rw [if_neg zf.symm,if_neg fg']; omega
  have hAg : 1 ≤ A1 g := by dsimp only [A1]; rw [if_pos rfl]; omega
  have hBf : B f - 1 ≤ B1 f := by
    dsimp only [B1]; rw [if_neg zf.symm,if_neg xf.symm,if_neg zf.symm]
    by_cases pf : P f <;> simp [pf] <;> omega
  have sum : total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0) ≤ nearby G A1 B1 f g :=
    total_le_total fun t _ => by
      by_cases h : F t
      · have y := hF t h
        have hAt : A1 t = A t := by dsimp only [A1]; rw [if_neg y.2.2.2.1,if_neg y.2.2.1]; omega
        by_cases tx : t = x
        · subst tx
          have b4 := y.2.2.2.2 rfl
          have hBt : B1 t = B t - 2 := by dsimp only [B1]; rw [if_neg y.2.2.2.1,if_pos rfl]
          rw [if_pos h,if_pos rfl,if_pos (show 2 ≤ B1 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt]; exact Nat.le_refl _
        · have hBt : 2 ≤ B1 t ∧ B t / 2 ≤ B1 t / 2 := by
            dsimp only [B1]; rw [if_neg y.2.2.2.1,if_neg tx,if_neg y.2.2.2.1]
            by_cases pt : P t
            · have ot := (hP t pt).1; rw [if_pos pt]; omega
            · rw [if_neg pt]; omega
          rw [if_pos h,if_neg tx,if_pos (show 2 ≤ B1 t ∧ G.adj t f ∧ t ≠ g from ⟨hBt.1,y.2.1,y.2.2.1⟩),hAt]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  omega

open Classical in
/-- **No pair reaches a solid neighbor of any weight-≥6 centre/hub** (even or odd) through `B`-odd sites
    (arbitrary free holes allowed!). -/
theorem no_pair_to_weight6_centre (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {f g z x : V} {F : V → Prop}
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r)
    (zf : G.adj z f) (zg : z ≠ g) (az : 1 ≤ A z) (oz : B z % 2 = 1)
    (xz : x ≠ z) (px : 2 ≤ B x) (xf : x ≠ f) (xg : x ≠ g)
    (w : Way G (fun v => B v % 2 = 1 ∧ v ≠ f) z x)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ z ∧ (t = x → 4 ≤ B x))
    (six : 6 ≤ 2 * A f + B f + 4 * min 1 (A g) +
      total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0)) : False := by
  obtain ⟨P,hP,lost⟩ := odd_walk_in bad br (fun _ h => h.1) xz px w
  have rz : r ≠ z := fun q => by rw [← q,br] at oz; omega
  have rx : r ≠ x := fun q => by rw [← q,br] at px; omega
  have nPr : ¬ P r := fun h => by have := (hP r h).1.1; omega
  have nPf : ¬ P f := fun h => (hP f h).1.2 rfl
  have zf' : z ≠ f := adj_ne zf
  have fg' : f ≠ g := adj_ne fg
  let A1 : Board V := fun v => (if v = z then 0 else A v) + if v = f then 1 else 0
  let B1 : Board V := fun v => if v = z then 0 else if v = x then B v - 2 else if v = z then B v + 1 else if P v then B v - 1 else B v
  have c0 := cross_loss lost zf (T:=fun _ => False) (fun _ h => h.elim) (by rw [if_neg (Ne.symm xz),if_pos rfl]; omega)
  have c : ¬ Solves (Cart G K2Graph) (two A1 B1) (r,0) := fun h => c0 (prism_mono (fun v => by
    dsimp only [A1]; simp only [or_false]; exact Nat.le_refl _) (fun v => by
    dsimp only [B1]; simp only [or_false]; exact Nat.le_refl _) h)
  have b1r : B1 r = 0 := by dsimp only [B1]; rw [if_neg rz,if_neg rx,if_neg rz,if_neg nPr,br]
  have law := load_law c b1r fr fg gr
  have hAf : A1 f = A f + 1 := by dsimp only [A1]; rw [if_neg zf'.symm,if_pos rfl]
  have hAg : A1 g = A g := by dsimp only [A1]; rw [if_neg zg.symm,if_neg fg'.symm]; omega
  have hBf : B1 f = B f := by dsimp only [B1]; rw [if_neg zf'.symm,if_neg xf.symm,if_neg zf'.symm,if_neg nPf]
  have sum : total G.verts (fun t => if F t then A t + (if t = x then B t - 2 else B t) / 2 else 0) ≤ nearby G A1 B1 f g :=
    total_le_total fun t _ => by
      by_cases h : F t
      · have y := hF t h
        have tf : t ≠ f := adj_ne y.2.1
        have hAt : A1 t = A t := by dsimp only [A1]; rw [if_neg y.2.2.2.1,if_neg tf]; omega
        by_cases tx : t = x
        · subst tx
          have b4 := y.2.2.2.2 rfl
          have hBt : B1 t = B t - 2 := by dsimp only [B1]; rw [if_neg y.2.2.2.1,if_pos rfl]
          rw [if_pos h,if_pos rfl,if_pos (show 2 ≤ B1 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt]; exact Nat.le_refl _
        · have hBt : 2 ≤ B1 t ∧ B t / 2 ≤ B1 t / 2 := by
            dsimp only [B1]; rw [if_neg y.2.2.2.1,if_neg tx,if_neg y.2.2.2.1]
            by_cases pt : P t
            · have ot := (hP t pt).1.1; rw [if_pos pt]; omega
            · rw [if_neg pt]; omega
          rw [if_pos h,if_neg tx,if_pos (show 2 ≤ B1 t ∧ G.adj t f ∧ t ≠ g from ⟨hBt.1,y.2.1,y.2.2.1⟩),hAt]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  omega

open Classical in
/-- **No heavy group reaches a solid neighbor of a disjoint weight-≥6 centre/hub** through `B`-odd sites. -/
theorem no_rich_to_solid_nbr_of_6 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {y1 z1 f g z2 : V} {W1 : Board V} {F : V → Prop}
    (le1 : leBoard W1 B) (d1 : Delivers G W1 y1 2) (yz1 : G.adj y1 z1)
    (w1_z1 : W1 z1 = 0) (oz1 : B z1 % 2 = 1) (w1_z2 : W1 z2 = 0) (w1_f : W1 f = 0) (w1_F : ∀ t, F t → W1 t = 0)
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r)
    (z2f : G.adj z2 f) (z2g : z2 ≠ g) (az2 : 1 ≤ A z2) (oz2 : B z2 % 2 = 1)
    (z1f : z1 ≠ f) (z1g : z1 ≠ g)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ z2 ∧ t ≠ z1)
    (six : 6 ≤ 2 * A f + B f + 4 * min 1 (A g) + total G.verts (fun t => if F t then A t + B t / 2 else 0))
    (way : z1 = z2 ∨ (z1 ≠ z2 ∧ Way G (fun v => B v % 2 = 1 ∧ W1 v = 0 ∧ v ≠ f) z2 z1)) : False := by
  have l0 := heavy_to_neighbor bad le1 d1 yz1
  let B0 : Board V := fun v => (B v - W1 v) + if v = z1 then 1 else 0
  have z1r : z1 ≠ r := fun q => by rw [q,br] at oz1; omega
  have b0r : B0 r = 0 := by dsimp only [B0]; rw [br,if_neg z1r.symm]; omega
  have b0_z1 : 2 ≤ B0 z1 := by dsimp only [B0]; rw [w1_z1,if_pos rfl]; omega
  have b0_f : B0 f = B f := by dsimp only [B0]; rw [w1_f,if_neg z1f.symm]; omega
  have b0_F : ∀ t, F t → B0 t = B t := fun t ht => by
    dsimp only [B0]; rw [w1_F t ht,if_neg (hF t ht).2.2.2.2]; omega
  rcases way with rfl | ⟨z1z2,w⟩
  · have c0 := cross_loss (A:=A) (B:=B0) l0 z2f (T:=fun _ => False) (fun _ h => h.elim) (by omega)
    let A1 : Board V := fun v => (if v = z1 then 0 else A v) + if v = f then 1 else 0
    let B1 : Board V := fun v => if v = z1 then 0 else B0 v
    have c : ¬ Solves (Cart G K2Graph) (two A1 B1) (r,0) := fun h => c0 (prism_mono (fun v => by
      dsimp only [A1]; simp only [or_false]; exact Nat.le_refl _) (fun v => by
      dsimp only [B1]; simp only [or_false]; exact Nat.le_refl _) h)
    have b1r : B1 r = 0 := by dsimp only [B1]; rw [if_neg z1r.symm,b0r]
    have law := load_law c b1r fr fg gr
    have fg' : f ≠ g := adj_ne fg
    have hAf : A1 f = A f + 1 := by dsimp only [A1]; rw [if_neg z1f.symm,if_pos rfl]
    have hAg : A1 g = A g := by dsimp only [A1]; rw [if_neg z1g.symm,if_neg fg'.symm]; omega
    have hBf : B1 f = B f := by dsimp only [B1]; rw [if_neg z1f.symm,b0_f]
    have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A1 B1 f g :=
      total_le_total fun t _ => by
        by_cases h : F t
        · have y := hF t h; have tf : t ≠ f := adj_ne y.2.1
          have hAt : A1 t = A t := by dsimp only [A1]; rw [if_neg y.2.2.2.1,if_neg tf]; omega
          have hBt : B1 t = B t := by dsimp only [B1]; rw [if_neg y.2.2.2.1,b0_F t h]
          rw [if_pos h,if_pos (show 2 ≤ B1 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt]; omega
        · rw [if_neg h]; exact Nat.zero_le _
    omega
  · have b0_z2 : B0 z2 = B z2 := by dsimp only [B0]; rw [w1_z2,if_neg z1z2.symm]; omega
    have w' : Way G (fun v => B0 v % 2 = 1 ∧ v ≠ f) z2 z1 := w.simple.mono fun v h => by
      refine ⟨?_,h.1.2.2⟩
      dsimp only [B0]; rw [h.1.2.1,if_neg h.2]; have := h.1.1; omega
    refine no_pair_to_weight6_centre (A:=A) (B:=B0) l0 b0r fr fg gr z2f z2g az2 (by rw [b0_z2]; exact oz2)
      z1z2 b0_z1 z1f z1g w' (fun t ht => ⟨by rw [b0_F t ht]; exact (hF t ht).1,(hF t ht).2.1,(hF t ht).2.2.1,
        (hF t ht).2.2.2.1,fun q => ((hF t ht).2.2.2.2 q).elim⟩) ?_
    have eqS : total G.verts (fun t => if F t then A t + (if t = z1 then B0 t - 2 else B0 t) / 2 else 0) =
        total G.verts (fun t => if F t then A t + B t / 2 else 0) := total_congr fun t _ => by
      by_cases h : F t
      · rw [if_pos h,if_pos h,if_neg (hF t h).2.2.2.2,b0_F t h]
      · rw [if_neg h,if_neg h]
    rw [b0_f,eqS]; exact six

open Classical in
/-- **`OneCentre` relay to door:** if pair `x` reaches solid `u ∼ v` (`v` has pair `z ∼ v` with
    `2 ≤ 2 A v + B v + (A z + B z / 2)` and `v ∼ d`), we obtain a losing board `(A', B')` with `A' d = A d + 1`
    and all weights off `{u, v, z, x}` preserved. Kills `OneCentre` bridges into any weight-≥4 door or half-door. -/
theorem unit_cross_centre_to_door (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {x u v z d : V}
    (uv : G.adj u v) (vd : G.adj v d) (ud : u ≠ d)
    (au : 1 ≤ A u) (ou : B u % 2 = 1) (xu : x ≠ u) (px : 2 ≤ B x) (xv : x ≠ v) (xd : x ≠ d)
    (w : Way G (fun s => B s % 2 = 1 ∧ s ≠ v ∧ s ≠ d) u x)
    (zv : G.adj z v) (pz : 2 ≤ B z) (zu : z ≠ u) (zx : z ≠ x) (zd : z ≠ d)
    (two_z : 2 ≤ 2 * A v + B v + (A z + B z / 2)) :
    ∃ A' B' : Board V, ¬ Solves (Cart G K2Graph) (two A' B') (r,0) ∧ B' r = 0 ∧
      A' d = A d + 1 ∧ B' d = B d ∧
      (∀ t, t ≠ u → t ≠ v → t ≠ z → t ≠ d → A' t = A t) ∧
      (∀ t, t ≠ u → t ≠ v → t ≠ z → t ≠ x → (2 ≤ B t → 2 ≤ B' t) ∧ B t / 2 ≤ B' t / 2 ∧ (B t % 2 = 0 → B' t = B t)) ∧
      (x ≠ v → x ≠ z → 4 ≤ B x → 2 ≤ B' x ∧ (B x - 2) / 2 ≤ B' x / 2) := by
  obtain ⟨P,hP,l1⟩ := odd_walk_in bad br (fun _ h => h.1) xu px w
  have ur : u ≠ r := fun q => by rw [q,br] at ou; omega
  have xr : x ≠ r := fun q => by rw [q,br] at px; omega
  have nPr : ¬ P r := fun h => by have := (hP r h).1.1; omega
  have nPv : ¬ P v := fun h => (hP v h).1.2.1 rfl
  have nPd : ¬ P d := fun h => (hP d h).1.2.2 rfl
  have uv' : u ≠ v := adj_ne uv
  have vd' : v ≠ d := adj_ne vd
  have zv' : z ≠ v := adj_ne zv
  let B1 : Board V := fun s => if s = x then B s - 2 else if s = u then B s + 1 else if P s then B s - 1 else B s
  have b1u : 2 ≤ B1 u := by dsimp only [B1]; rw [if_neg xu.symm,if_pos rfl]; omega
  have b1v : B1 v = B v := by dsimp only [B1]; rw [if_neg xv.symm,if_neg uv'.symm,if_neg nPv]
  have b1d : B1 d = B d := by dsimp only [B1]; rw [if_neg xd.symm,if_neg ud.symm,if_neg nPd]
  have b1z : 2 ≤ B1 z ∧ B z / 2 ≤ B1 z / 2 := by
    dsimp only [B1]; rw [if_neg zx,if_neg zu]
    by_cases pz' : P z
    · have oz := (hP z pz').1.1; rw [if_pos pz']; omega
    · rw [if_neg pz']; omega
  have c1_0 := cross_loss (A:=A) (B:=B1) l1 uv (T:=fun _ => False) (fun _ h => h.elim) (by omega)
  let A2 : Board V := fun s => (if s = u then 0 else A s) + if s = v then 1 else 0
  let B2 : Board V := fun s => if s = u then 0 else B1 s
  have c1 : ¬ Solves (Cart G K2Graph) (two A2 B2) (r,0) := fun h => c1_0 (prism_mono (fun s => by
    dsimp only [A2]; simp only [or_false]; exact Nat.le_refl _) (fun s => by
    dsimp only [B2]; simp only [or_false]; exact Nat.le_refl _) h)
  have a2v : A2 v = A v + 1 := by dsimp only [A2]; rw [if_neg uv'.symm,if_pos rfl]
  have b2v : B2 v = B v := by dsimp only [B2]; rw [if_neg uv'.symm,b1v]
  have a2z : A2 z = A z := by dsimp only [A2]; rw [if_neg zu,if_neg zv']; omega
  have b2z : B2 z = B1 z := by dsimp only [B2]; rw [if_neg zu]
  have c2_0 := cross_loss c1 vd (T:=fun t => t = z) (fun t ht => by subst ht; exact ⟨by omega,zv,zd⟩) (by
    refine Nat.le_trans (by rw [a2v,b2v,a2z,b2z]; omega : 4 ≤ 2 * A2 v + B2 v + (A2 z + B2 z / 2))
      (Nat.add_le_add_left ?_ _)
    have h1 : total G.verts (fun t => if t = z then A2 z + B2 z / 2 else 0) = A2 z + B2 z / 2 :=
      total_ite_eq G.nodup (G.complete z) _
    rw [← h1]
    exact Nat.le_of_eq (total_congr fun t _ => by by_cases h : t = z <;> simp [h]))
  let A3 : Board V := fun s => (if s = v ∨ s = z then 0 else A2 s) + if s = d then 1 else 0
  let B3 : Board V := fun s => if s = v ∨ s = z then 0 else B2 s
  have c2 : ¬ Solves (Cart G K2Graph) (two A3 B3) (r,0) := fun h => c2_0 (prism_mono (fun s => by
    by_cases q : s = v ∨ s = z <;> simp [A3,q]) (fun s => by
    by_cases q : s = v ∨ s = z <;> simp [B3,q]) h)
  refine ⟨A3,B3,c2,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [B3,B2,B1]
    by_cases hv : r = v ∨ r = z
    · rw [if_pos hv]
    · rw [if_neg hv,if_neg ur.symm,if_neg xr.symm,if_neg ur.symm,if_neg nPr,br]
  · simp [A3,A2,vd'.symm,zd.symm,ud.symm]
  · dsimp only [B3,B2]
    have nd : ¬ (d = v ∨ d = z) := fun h => h.elim vd'.symm zd.symm
    rw [if_neg nd,if_neg ud.symm,b1d]
  · intro t tu tv tz td
    dsimp only [A3,A2]
    have nt : ¬ (t = v ∨ t = z) := fun h => h.elim tv tz
    rw [if_neg nt,if_neg tu,if_neg tv,if_neg td]; omega
  · intro t tu tv tz tx
    dsimp only [B3,B2,B1]
    have nt : ¬ (t = v ∨ t = z) := fun h => h.elim tv tz
    rw [if_neg nt,if_neg tu,if_neg tx,if_neg tu]
    by_cases pt : P t
    · have ot := (hP t pt).1.1; rw [if_pos pt]; refine ⟨fun h => by omega,by omega,fun h => by omega⟩
    · rw [if_neg pt]; exact ⟨id,Nat.le_refl _,fun _ => rfl⟩
  · intro hxv hxz h4x
    dsimp only [B3,B2,B1]
    have nx : ¬ (x = v ∨ x = z) := fun h => h.elim hxv hxz
    rw [if_neg nx,if_neg xu,if_pos rfl]; omega

open Classical in
/-- **`no_touch` for weight-≥5 centres/hubs (even or odd):** a solid pair `x ∼ e` (`restWeight(e, x) ≥ 4`)
    has no solid way to any solid neighbor `z ∼ f` (`z ∉ F, z ≠ g`) of a disjoint weight-≥5 centre/hub `f`. -/
theorem no_touch_centre_any (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e f g x z : V} {T F : V → Prop}
    (ex : G.adj e x) (px : 2 ≤ B x) (ax : 1 ≤ A x)
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r)
    (zf : G.adj z f) (zg : z ≠ g) (az : 1 ≤ A z) (bz : 1 ≤ B z) (zr : z ≠ r)
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ x ∧ t ≠ f ∧ t ≠ g ∧ t ≠ z ∧ ¬ F t)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ e ∧ t ≠ x ∧ t ≠ z)
    (ef : e ≠ f) (eg : e ≠ g) (ez : e ≠ z) (xf : x ≠ f) (xg : x ≠ g)
    (four : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (five : 5 ≤ 2 * A f + B f + 4 * min 1 (A g) + total G.verts (fun t => if F t then A t + B t / 2 else 0))
    (way : x = z ∨ (x ≠ z ∧ ∃ S : V → Prop,
      (∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e ∧ v ≠ f ∧ v ≠ g ∧ v ≠ z ∧ ¬ T v ∧ ¬ F v) ∧ Way G S z x)) : False := by
  have xe : x ≠ e := (adj_ne ex).symm
  have Tx : ¬ T x := fun h => (hT x h).2.2.1 rfl
  have l1 := cross_loss bad ex (T:=T) (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1⟩) four
  have nf : ¬ (f = e ∨ T f) := fun h => h.elim ef.symm fun q => (hT f q).2.2.2.1 rfl
  have ng : ¬ (g = e ∨ T g) := fun h => h.elim eg.symm fun q => (hT g q).2.2.2.2.1 rfl
  have nz : ¬ (z = e ∨ T z) := fun h => h.elim ez.symm fun q => (hT z q).2.2.2.2.2.1 rfl
  rcases way with rfl | ⟨xz,S,hS,w⟩
  · let A1 : Board V := fun v => (if v = e ∨ T v then 0 else A v) + if v = x then 1 else 0
    let B1 : Board V := fun v => if v = e ∨ T v then 0 else B v
    have l1' : ¬ Solves (Cart G K2Graph) (two A1 B1) (r,0) := l1
    have b1r : B1 r = 0 := by by_cases h : r = e ∨ T r <;> simp [B1,h,br]
    have law := load_law l1' b1r fr fg gr
    have hAf : A1 f = A f := by dsimp only [A1]; rw [if_neg nf,if_neg xf.symm]; omega
    have hBf : B1 f = B f := by dsimp only [B1]; rw [if_neg nf]
    have hAg : A1 g = A g := by dsimp only [A1]; rw [if_neg ng,if_neg xg.symm]; omega
    have sum : total G.verts (fun t => (if F t then A t + B t / 2 else 0) + if t = x then 3 else 0) ≤ nearby G A1 B1 f g :=
      total_le_total fun t _ => by
        by_cases h : F t
        · have y := hF t h
          have nt : ¬ (t = e ∨ T t) := fun q => q.elim y.2.2.2.1 fun k => (hT t k).2.2.2.2.2.2 h
          have hAt : A1 t = A t := by dsimp only [A1]; rw [if_neg nt,if_neg y.2.2.2.2.1]; omega
          have hBt : B1 t = B t := by dsimp only [B1]; rw [if_neg nt]
          rw [if_pos h,if_neg y.2.2.2.2.1,if_pos (show 2 ≤ B1 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt]; omega
        · by_cases tx : t = x
          · subst tx
            have hAt : A1 t = A t + 1 := by dsimp only [A1]; rw [if_neg nz,if_pos rfl]
            have hBt : B1 t = B t := by dsimp only [B1]; rw [if_neg nz]
            rw [if_neg h,if_pos rfl,if_pos (show 2 ≤ B1 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,zf,zg⟩),hAt,hBt]; omega
          · rw [if_neg h,if_neg tx]; exact Nat.zero_le _
    rw [total_add,total_ite_eq G.nodup (G.complete x) 3] at sum
    omega
  · obtain ⟨P,hP,nPz,l2⟩ := walk_loss l1 xz (by simp only [if_true]; rw [if_neg (fun h => h.elim xe Tx)]; omega) (S:=S)
      (fun v h => by have s := hS v h; rw [if_neg (fun k => k.elim s.2.2.1 s.2.2.2.2.2.2.1)]; omega) w
    obtain ⟨Q,hQ,nQz,l3⟩ := walk_donor l2 xz (by rw [if_neg (fun h => h.elim xe Tx)]; exact px) (S:=S)
      (fun v h => by have s := hS v h; rw [if_neg (fun k => k.elim s.2.2.1 s.2.2.2.2.2.2.1)]; omega) w
    let A3 : Board V := fun v => (if P v then 0 else (if v = e ∨ T v then 0 else A v) + if v = x then 1 else 0) + if v = z then 1 else 0
    let B3 : Board V := fun v => (if Q v then 0 else if v = e ∨ T v then 0 else B v) + if v = z then 1 else 0
    have l3' : ¬ Solves (Cart G K2Graph) (two A3 B3) (r,0) := l3
    have b3r : B3 r = 0 := by by_cases h1 : Q r <;> by_cases h2 : r = e ∨ T r <;> simp [B3,zr.symm,h1,h2,br]
    have law := load_law l3' b3r fr fg gr
    have nPf : ¬ P f := fun h => (hP f h).elim xf.symm fun s => (hS f s).2.2.2.1 rfl
    have nQf : ¬ Q f := fun h => (hQ f h).elim xf.symm fun s => (hS f s).2.2.2.1 rfl
    have nPg : ¬ P g := fun h => (hP g h).elim xg.symm fun s => (hS g s).2.2.2.2.1 rfl
    have zf' : z ≠ f := adj_ne zf
    have hAf : A3 f = A f := by dsimp only [A3]; rw [if_neg nPf,if_neg nf,if_neg xf.symm,if_neg zf'.symm]; omega
    have hBf : B3 f = B f := by dsimp only [B3]; rw [if_neg nQf,if_neg nf,if_neg zf'.symm]; omega
    have hAg : A3 g = A g := by dsimp only [A3]; rw [if_neg nPg,if_neg ng,if_neg xg.symm,if_neg zg.symm]; omega
    have sum : total G.verts (fun t => (if F t then A t + B t / 2 else 0) + if t = z then 3 else 0) ≤ nearby G A3 B3 f g :=
      total_le_total fun t _ => by
        by_cases h : F t
        · have y := hF t h
          have nt : ¬ (t = e ∨ T t) := fun q => q.elim y.2.2.2.1 fun k => (hT t k).2.2.2.2.2.2 h
          have nPt : ¬ P t := fun q => (hP t q).elim y.2.2.2.2.1 fun s => (hS t s).2.2.2.2.2.2.2 h
          have nQt : ¬ Q t := fun q => (hQ t q).elim y.2.2.2.2.1 fun s => (hS t s).2.2.2.2.2.2.2 h
          have hAt : A3 t = A t := by dsimp only [A3]; rw [if_neg nPt,if_neg nt,if_neg y.2.2.2.2.1,if_neg y.2.2.2.2.2]; omega
          have hBt : B3 t = B t := by dsimp only [B3]; rw [if_neg nQt,if_neg nt,if_neg y.2.2.2.2.2]; omega
          rw [if_pos h,if_neg y.2.2.2.2.2,if_pos (show 2 ≤ B3 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt]; omega
        · by_cases tz : t = z
          · subst tz
            have hAt : A3 t = A t + 1 := by dsimp only [A3]; rw [if_neg nPz,if_neg nz,if_neg xz.symm,if_pos rfl]
            have hBt : B3 t = B t + 1 := by dsimp only [B3]; rw [if_neg nQz,if_neg nz,if_pos rfl]
            rw [if_neg h,if_pos rfl,if_pos (show 2 ≤ B3 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,zf,zg⟩),hAt,hBt]; omega
          · rw [if_neg h,if_neg tz]; exact Nat.zero_le _
    rw [total_add,total_ite_eq G.nodup (G.complete z) 3] at sum
    omega

open Classical in
/-- **Double-push to a site `q`:** from `2 ≤ A x ∧ 2 ≤ B x` and a solid way to `q ≠ x`, puts `+1` in BOTH
    layers on `q`, keeping all vertices off `{x} ∪ S ∪ {q}` unchanged. -/
theorem double_push_to_hole (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {x q : V} (xq : x ≠ q) (ax2 : 2 ≤ A x) (bx2 : 2 ≤ B x)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ q) (w : Way G S q x) :
    ∃ P Q : V → Prop, (∀ v, P v → v = x ∨ S v) ∧ ¬ P q ∧ (∀ v, Q v → v = x ∨ S v) ∧ ¬ Q q ∧
      ¬ Solves (Cart G K2Graph) (two
        (fun v => (if P v then 0 else A v) + if v = q then 1 else 0)
        (fun v => (if Q v then 0 else B v) + if v = q then 1 else 0)) (r,0) := by
  obtain ⟨P,hP,nPq,l1⟩ := walk_loss bad xq ax2 (S:=S) (fun v h => (hS v h).1) w
  obtain ⟨Q,hQ,nQq,l2⟩ := walk_donor l1 xq bx2 (S:=S) (fun v h => (hS v h).2.1) w
  exact ⟨P,Q,hP,nPq,hQ,nQq,l2⟩

open Classical in
/-- No `B`-occupied site `q ∼ r` (e.g. a free hole `(0,1)`) has a solid way from a solid pair `x`
    of a `restWeight ≥ 4` group `(e, T)`. -/
theorem no_hole_at_r_of_rest4 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e x q : V} {T : V → Prop}
    (ex : G.adj e x) (px : 2 ≤ B x) (ax : 1 ≤ A x) (qr : G.adj q r) (bq : 1 ≤ B q)
    (xq : x ≠ q) (eq : e ≠ q)
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ x ∧ t ≠ q)
    (four : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e ∧ ¬ T v ∧ v ≠ q)
    (w : Way G S q x) : False := by
  have xe : x ≠ e := (adj_ne ex).symm
  have Tx : ¬ T x := fun h => (hT x h).2.2.1 rfl
  have nq : ¬ (q = e ∨ T q) := fun h => h.elim eq.symm fun k => (hT q k).2.2.2 rfl
  have qr' : q ≠ r := adj_ne qr
  have l1 := cross_loss bad ex (T:=T) (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1⟩) four
  let A1 : Board V := fun v => (if v = e ∨ T v then 0 else A v) + if v = x then 1 else 0
  let B1 : Board V := fun v => if v = e ∨ T v then 0 else B v
  have ax2 : 2 ≤ A1 x := by dsimp only [A1]; rw [if_neg (fun h => h.elim xe Tx),if_pos rfl]; omega
  have bx2 : 2 ≤ B1 x := by dsimp only [B1]; rw [if_neg (fun h => h.elim xe Tx)]; exact px
  obtain ⟨P,Q,_,_,_,nQq,l2⟩ := double_push_to_hole (A:=A1) (B:=B1) l1 xq ax2 bx2
    (S:=S) (fun v hv => by
      have s := hS v hv; have nv : ¬ (v = e ∨ T v) := fun h => h.elim s.2.2.1 s.2.2.2.1
      refine ⟨by dsimp only [A1]; rw [if_neg nv]; omega,by dsimp only [B1]; rw [if_neg nv]; exact s.2.1,s.2.2.2.2⟩) w
  have b2r : (if Q r then 0 else B1 r) + (if r = q then 1 else 0) = 0 := by
    by_cases h1 : Q r <;> by_cases h2 : r = e ∨ T r <;> simp [B1,qr'.symm,h1,h2,br]
  have law := door_law l2 b2r qr
  have hBq : B1 q = B q := by dsimp only [B1]; rw [if_neg nq]
  simp only [if_true,if_neg nQq,hBq] at law
  omega

open Classical in
/-- No `B`-occupied site `q` adjacent to a weight-≥4 group's door `g ∼ r` has a solid way from a solid pair `x`
    of a disjoint `restWeight ≥ 4` group `(e, T)`. -/
theorem no_hole_at_door_of_rest4 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e f g x q : V} {T F : V → Prop}
    (ex : G.adj e x) (px : 2 ≤ B x) (ax : 1 ≤ A x)
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r) (qg : G.adj q g) (bq : 1 ≤ B q) (qr : q ≠ r)
    (xq : x ≠ q) (eq : e ≠ q) (ef : e ≠ f) (eg : e ≠ g) (xf : x ≠ f) (xg : x ≠ g) (qf : q ≠ f)
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ x ∧ t ≠ q ∧ t ≠ f ∧ t ≠ g ∧ ¬ F t)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ e ∧ t ≠ x ∧ t ≠ q)
    (four_e : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (four_f : 4 ≤ 2 * A f + B f + total G.verts (fun t => if F t then A t + B t / 2 else 0))
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e ∧ ¬ T v ∧ v ≠ q ∧ v ≠ f ∧ v ≠ g ∧ ¬ F v)
    (w : Way G S q x) : False := by
  have xe : x ≠ e := (adj_ne ex).symm
  have Tx : ¬ T x := fun h => (hT x h).2.2.1 rfl
  have nq : ¬ (q = e ∨ T q) := fun h => h.elim eq.symm fun k => (hT q k).2.2.2.1 rfl
  have nf : ¬ (f = e ∨ T f) := fun h => h.elim ef.symm fun k => (hT f k).2.2.2.2.1 rfl
  have fg' : f ≠ g := adj_ne fg
  have l1 := cross_loss bad ex (T:=T) (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1⟩) four_e
  let A1 : Board V := fun v => (if v = e ∨ T v then 0 else A v) + if v = x then 1 else 0
  let B1 : Board V := fun v => if v = e ∨ T v then 0 else B v
  have ax2 : 2 ≤ A1 x := by dsimp only [A1]; rw [if_neg (fun h => h.elim xe Tx),if_pos rfl]; omega
  have bx2 : 2 ≤ B1 x := by dsimp only [B1]; rw [if_neg (fun h => h.elim xe Tx)]; exact px
  obtain ⟨P,Q,hP,nPq,hQ,nQq,l2⟩ := double_push_to_hole (A:=A1) (B:=B1) l1 xq ax2 bx2
    (S:=S) (fun v hv => by
      have s := hS v hv; have nv : ¬ (v = e ∨ T v) := fun h => h.elim s.2.2.1 s.2.2.2.1
      refine ⟨by dsimp only [A1]; rw [if_neg nv]; omega,by dsimp only [B1]; rw [if_neg nv]; exact s.2.1,s.2.2.2.2.1⟩) w
  have c0 := cross_loss l2 qg (T:=fun _ => False) (fun _ h => h.elim) (by
    simp only [if_true,if_neg nQq]; dsimp only [B1]; rw [if_neg nq]; omega)
  let A3 : Board V := fun v => (if v = q then 0 else (if P v then 0 else A1 v) + if v = q then 1 else 0) + if v = g then 1 else 0
  let B3 : Board V := fun v => if v = q then 0 else (if Q v then 0 else B1 v) + if v = q then 1 else 0
  have c : ¬ Solves (Cart G K2Graph) (two A3 B3) (r,0) := fun h => c0 (prism_mono (fun v => by
    dsimp only [A3]; simp only [or_false]; exact Nat.le_refl _) (fun v => by
    dsimp only [B3]; simp only [or_false]; exact Nat.le_refl _) h)
  have b3r : B3 r = 0 := by
    by_cases h1 : Q r <;> by_cases h2 : r = e ∨ T r <;> simp [B3,B1,qr.symm,h1,h2,br]
  have law := load_law c b3r fr fg gr
  have nPf : ¬ P f := fun h => (hP f h).elim xf.symm fun s => (hS f s).2.2.2.2.2.1 rfl
  have nQf : ¬ Q f := fun h => (hQ f h).elim xf.symm fun s => (hS f s).2.2.2.2.2.1 rfl
  have hAf : A3 f = A f := by dsimp only [A3,A1]; rw [if_neg qf.symm,if_neg nPf,if_neg nf,if_neg xf.symm,if_neg qf.symm,if_neg fg']; omega
  have hBf : B3 f = B f := by dsimp only [B3,B1]; rw [if_neg qf.symm,if_neg nQf,if_neg nf,if_neg qf.symm]; omega
  have hAg : 1 ≤ A3 g := by dsimp only [A3]; rw [if_pos rfl]; omega
  have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A3 B3 f g :=
    total_le_total fun t _ => by
      by_cases h : F t
      · have y := hF t h
        have nt : ¬ (t = e ∨ T t) := fun k => k.elim y.2.2.2.1 fun m => (hT t m).2.2.2.2.2.2 h
        have nPt : ¬ P t := fun k => (hP t k).elim y.2.2.2.2.1 fun s => (hS t s).2.2.2.2.2.2.2 h
        have nQt : ¬ Q t := fun k => (hQ t k).elim y.2.2.2.2.1 fun s => (hS t s).2.2.2.2.2.2.2 h
        have hAt : A3 t = A t := by dsimp only [A3,A1]; rw [if_neg y.2.2.2.2.2,if_neg nPt,if_neg nt,if_neg y.2.2.2.2.1,if_neg y.2.2.2.2.2,if_neg y.2.2.1]; omega
        have hBt : B3 t = B t := by dsimp only [B3,B1]; rw [if_neg y.2.2.2.2.2,if_neg nQt,if_neg nt,if_neg y.2.2.2.2.2]; omega
        rw [if_pos h,if_pos (show 2 ≤ B3 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  omega

open Classical in
/-- No `B`-occupied site `q` adjacent to a weight-≥6 centre/hub `f` has a solid way from a solid pair `x`
    of a disjoint `restWeight ≥ 4` group `(e, T)`. -/
theorem no_hole_at_centre_of_rest4 (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e f g x q : V} {T F : V → Prop}
    (ex : G.adj e x) (px : 2 ≤ B x) (ax : 1 ≤ A x)
    (fr : f ≠ r) (fg : G.adj f g) (gr : G.adj g r) (qf : G.adj q f) (qg : q ≠ g) (bq : 1 ≤ B q) (qr : q ≠ r)
    (xq : x ≠ q) (eq : e ≠ q) (ef : e ≠ f) (eg : e ≠ g) (xf : x ≠ f) (xg : x ≠ g)
    (hT : ∀ t, T t → 2 ≤ B t ∧ G.adj t e ∧ t ≠ x ∧ t ≠ q ∧ t ≠ f ∧ t ≠ g ∧ ¬ F t)
    (hF : ∀ t, F t → 2 ≤ B t ∧ G.adj t f ∧ t ≠ g ∧ t ≠ e ∧ t ≠ x ∧ t ≠ q)
    (four_e : 4 ≤ 2 * A e + B e + total G.verts (fun t => if T t then A t + B t / 2 else 0))
    (six_f : 6 ≤ 2 * A f + B f + 4 * min 1 (A g) + total G.verts (fun t => if F t then A t + B t / 2 else 0))
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e ∧ ¬ T v ∧ v ≠ q ∧ v ≠ f ∧ v ≠ g ∧ ¬ F v)
    (w : Way G S q x) : False := by
  have xe : x ≠ e := (adj_ne ex).symm
  have Tx : ¬ T x := fun h => (hT x h).2.2.1 rfl
  have nq : ¬ (q = e ∨ T q) := fun h => h.elim eq.symm fun k => (hT q k).2.2.2.1 rfl
  have nf : ¬ (f = e ∨ T f) := fun h => h.elim ef.symm fun k => (hT f k).2.2.2.2.1 rfl
  have ng : ¬ (g = e ∨ T g) := fun h => h.elim eg.symm fun k => (hT g k).2.2.2.2.2.1 rfl
  have qf' : q ≠ f := adj_ne qf
  have fg' : f ≠ g := adj_ne fg
  have l1 := cross_loss bad ex (T:=T) (fun t h => ⟨(hT t h).1,(hT t h).2.1,(hT t h).2.2.1⟩) four_e
  let A1 : Board V := fun v => (if v = e ∨ T v then 0 else A v) + if v = x then 1 else 0
  let B1 : Board V := fun v => if v = e ∨ T v then 0 else B v
  have ax2 : 2 ≤ A1 x := by dsimp only [A1]; rw [if_neg (fun h => h.elim xe Tx),if_pos rfl]; omega
  have bx2 : 2 ≤ B1 x := by dsimp only [B1]; rw [if_neg (fun h => h.elim xe Tx)]; exact px
  obtain ⟨P,Q,hP,nPq,hQ,nQq,l2⟩ := double_push_to_hole (A:=A1) (B:=B1) l1 xq ax2 bx2
    (S:=S) (fun v hv => by
      have s := hS v hv; have nv : ¬ (v = e ∨ T v) := fun h => h.elim s.2.2.1 s.2.2.2.1
      refine ⟨by dsimp only [A1]; rw [if_neg nv]; omega,by dsimp only [B1]; rw [if_neg nv]; exact s.2.1,s.2.2.2.2.1⟩) w
  have c0 := cross_loss l2 qf (T:=fun _ => False) (fun _ h => h.elim) (by
    simp only [if_true,if_neg nQq]; dsimp only [B1]; rw [if_neg nq]; omega)
  let A3 : Board V := fun v => (if v = q then 0 else (if P v then 0 else A1 v) + if v = q then 1 else 0) + if v = f then 1 else 0
  let B3 : Board V := fun v => if v = q then 0 else (if Q v then 0 else B1 v) + if v = q then 1 else 0
  have c : ¬ Solves (Cart G K2Graph) (two A3 B3) (r,0) := fun h => c0 (prism_mono (fun v => by
    dsimp only [A3]; simp only [or_false]; exact Nat.le_refl _) (fun v => by
    dsimp only [B3]; simp only [or_false]; exact Nat.le_refl _) h)
  have b3r : B3 r = 0 := by
    by_cases h1 : Q r <;> by_cases h2 : r = e ∨ T r <;> simp [B3,B1,qr.symm,h1,h2,br]
  have law := load_law c b3r fr fg gr
  have nPf : ¬ P f := fun h => (hP f h).elim xf.symm fun s => (hS f s).2.2.2.2.2.1 rfl
  have nQf : ¬ Q f := fun h => (hQ f h).elim xf.symm fun s => (hS f s).2.2.2.2.2.1 rfl
  have nPg : ¬ P g := fun h => (hP g h).elim xg.symm fun s => (hS g s).2.2.2.2.2.2.1 rfl
  have hAf : A3 f = A f + 1 := by dsimp only [A3,A1]; rw [if_neg qf'.symm,if_neg nPf,if_neg nf,if_neg xf.symm,if_neg qf'.symm,if_pos rfl]
  have hBf : B3 f = B f := by dsimp only [B3,B1]; rw [if_neg qf'.symm,if_neg nQf,if_neg nf,if_neg qf'.symm]; omega
  have hAg : A3 g = A g := by dsimp only [A3,A1]; rw [if_neg qg.symm,if_neg nPg,if_neg ng,if_neg xg.symm,if_neg qg.symm,if_neg fg'.symm]; omega
  have sum : total G.verts (fun t => if F t then A t + B t / 2 else 0) ≤ nearby G A3 B3 f g :=
    total_le_total fun t _ => by
      by_cases h : F t
      · have y := hF t h; have tf : t ≠ f := adj_ne y.2.1
        have nt : ¬ (t = e ∨ T t) := fun k => k.elim y.2.2.2.1 fun m => (hT t m).2.2.2.2.2.2 h
        have nPt : ¬ P t := fun k => (hP t k).elim y.2.2.2.2.1 fun s => (hS t s).2.2.2.2.2.2.2 h
        have nQt : ¬ Q t := fun k => (hQ t k).elim y.2.2.2.2.1 fun s => (hS t s).2.2.2.2.2.2.2 h
        have hAt : A3 t = A t := by dsimp only [A3,A1]; rw [if_neg y.2.2.2.2.2,if_neg nPt,if_neg nt,if_neg y.2.2.2.2.1,if_neg y.2.2.2.2.2,if_neg tf]; omega
        have hBt : B3 t = B t := by dsimp only [B3,B1]; rw [if_neg y.2.2.2.2.2,if_neg nQt,if_neg nt,if_neg y.2.2.2.2.2]; omega
        rw [if_pos h,if_pos (show 2 ≤ B3 t ∧ G.adj t f ∧ t ≠ g from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt]; omega
      · rw [if_neg h]; exact Nat.zero_le _
  omega

open Classical in
/-- No `B`-occupied site `q ∼ r` has a solid way from a solid stack `1 ≤ A x ∧ 4 ≤ B x`. -/
theorem no_hole_at_r_of_stack (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {x q : V} (ax : 1 ≤ A x) (bx : 4 ≤ B x) (qr : G.adj q r) (bq : 1 ≤ B q) (xq : x ≠ q)
    {S : V → Prop} (hS : ∀ v, S v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ x ∧ v ≠ q) (w : Way G S q x) : False := by
  have l1 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single x 1)) (less B x 2)) (r,0) :=
    fun h => bad (lift1 (v:=x) (by omega) h)
  have qr' : q ≠ r := adj_ne qr
  have xr : x ≠ r := fun k => by rw [k,br] at bx; omega
  obtain ⟨P,Q,_,_,_,nQq,l2⟩ := double_push_to_hole l1 xq
    (by simp only [addBoard,single,if_true]; omega) (by simp only [less,if_true]; omega)
    (S:=S) (fun v hv => by
      have s := hS v hv
      exact ⟨by simp only [addBoard]; omega,by simp only [less,if_neg s.2.2.1]; exact s.2.1,s.2.2.2⟩) w
  have b2r : (if Q r then 0 else less B x 2 r) + (if r = q then 1 else 0) = 0 := by
    by_cases h1 : Q r <;> simp [less,qr'.symm,xr.symm,h1,br]
  have law := door_law l2 b2r qr
  have hBq : less B x 2 q = B q := by simp only [less,if_neg xq.symm]
  simp only [if_true,if_neg nQq,hBq] at law
  omega

open Classical in
/-- No `B`-occupied site `q ∼ r` has solid ways from two distinct solid pairs `x1 ≠ x2`. -/
theorem no_hole_at_r_of_hub (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {x1 x2 q : V} (n12 : x1 ≠ x2) (a1 : 1 ≤ A x1) (b1 : 2 ≤ B x1) (b2 : 2 ≤ B x2)
    (qr : G.adj q r) (bq : 1 ≤ B q) (x1q : x1 ≠ q) (x2q : x2 ≠ q)
    {S1 S2 : V → Prop}
    (hS1 : ∀ v, S1 v → 1 ≤ A v ∧ v ≠ q) (w1 : Way G S1 q x1)
    (hS2 : ∀ v, S2 v → 1 ≤ B v ∧ v ≠ x1 ∧ v ≠ q) (w2 : Way G S2 q x2) : False := by
  have l1 : ¬ Solves (Cart G K2Graph) (two (addBoard A (single x1 1)) (less B x1 2)) (r,0) :=
    fun h => bad (lift1 (v:=x1) b1 h)
  have qr' : q ≠ r := adj_ne qr
  have x1r : x1 ≠ r := fun k => by rw [k,br] at b1; omega
  obtain ⟨P,_,_,l2⟩ := walk_loss l1 x1q (by simp only [addBoard,single,if_true]; omega) (S:=S1)
    (fun v hv => by simp only [addBoard]; have := (hS1 v hv).1; omega) w1
  obtain ⟨Q,_,nQq,l3⟩ := walk_donor l2 x2q (by simp only [less,if_neg n12.symm]; exact b2) (S:=S2)
    (fun v hv => by simp only [less,if_neg (hS2 v hv).2.1]; exact (hS2 v hv).1) w2
  have b3r : (if Q r then 0 else less B x1 2 r) + (if r = q then 1 else 0) = 0 := by
    by_cases h1 : Q r <;> simp [less,qr'.symm,x1r.symm,h1,br]
  have law := door_law l3 b3r qr
  have hBq : less B x1 2 q = B q := by simp only [less,if_neg x1q.symm]
  simp only [if_true,if_neg nQq,hBq] at law
  omega

/-! ### Generalized `j > 0` Load Law (`fullLoad_law`) -/

/-- Full unit contribution of a pair site `t` (counting `A`-pairs `2 ≤ A t` even when `B t ≤ 1`). -/
def fullUnit (A B : Board V) (t : V) : Nat :=
  if 2 ≤ B t then A t + B t / 2 else 2 * (A t / 2)

open Classical in
/-- Total units of all `B`-pairs and `A`-pairs next to `y`, excluding door `g`. -/
noncomputable def fullNearby (G : Graph V) (A B : Board V) (y g : V) : Nat :=
  total G.verts fun t => if (2 ≤ B t ∨ 2 ≤ A t) ∧ G.adj t y ∧ t ≠ g then fullUnit A B t else 0

/-- Every pair of `C = B + halfFloor A` contributes at least `C t / 2` units, and `≥ C t / 2 + 1` when `1 ≤ A t`. -/
theorem fullUnit_ge_half_C (A B : Board V) (t : V) (h2 : 2 ≤ addBoard B (halfFloor A) t) :
    (2 ≤ B t ∨ 2 ≤ A t) ∧
    addBoard B (halfFloor A) t / 2 ≤ fullUnit A B t ∧
    (1 ≤ A t → addBoard B (halfFloor A) t / 2 + 1 ≤ fullUnit A B t) := by
  simp only [addBoard,halfFloor] at h2 ⊢
  unfold fullUnit
  by_cases hb : 2 ≤ B t
  · rw [if_pos hb]; exact ⟨.inl hb,by omega,fun _ => by omega⟩
  · rw [if_neg hb]; exact ⟨.inr (by omega),by omega,fun _ => by omega⟩

open Classical in
/-- **Generalized `j > 0` Load Law.** Counts BOTH `B`-pairs (`2 ≤ B t`) and `A`-pairs (`2 ≤ A t`) next to `y`. -/
theorem fullLoad_law (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {y g : V} (yr : y ≠ r) (yg : G.adj y g) (gr : G.adj g r) :
    2 * A y + B y + 4 * min 1 (A g) + fullNearby G A B y g ≤ 7 := by
  apply Classical.byContradiction; intro no
  have ar : A r = 0 := Nat.eq_zero_of_not_pos fun h => bad (done0 h)
  have gy : g ≠ y := (adj_ne yg).symm
  have gR : g ≠ r := adj_ne gr
  let T : V → Prop := fun t => (2 ≤ B t ∨ 2 ≤ A t) ∧ G.adj t y ∧ t ≠ g
  have nTr : ¬ T r := fun h => by rcases h.1 with hb | ha <;> omega
  have nTy : ¬ T y := fun h => G.irrefl y h.2.1
  have nTg : ¬ T g := fun h => h.2.2 rfl
  let mF : Arcs V := fun a b => if T a ∧ b = y then (if 2 ≤ B a then (A a + B a / 2 + 1) / 2 else A a / 2) else 0
  let kF : Arcs V := fun a b => if T a ∧ b = y then (if 2 ≤ B a then (A a + B a / 2) % 2 else 0) else 0
  let j : Nat := 2 - min 1 (A g)
  let m : Arcs V := addArcs mF (addArcs (copies j y g) (copies 1 g r))
  have out_mF : ∀ v, outOf G mF v = if T v then (if 2 ≤ B v then (A v + B v / 2 + 1) / 2 else A v / 2) else 0 := fun v => by
    by_cases h : T v
    · rw [if_pos h]
      have eq : (fun b => mF v b) = fun b => if b = y then (if 2 ≤ B v then (A v + B v / 2 + 1) / 2 else A v / 2) else 0 := by
        funext b; simp only [mF,h,true_and]
      unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete y) _
    · rw [if_neg h]; exact total_zero_of_all_zero fun b _ => by simp only [mF,h,false_and,if_false]
  have out_kF : ∀ v, outOf G kF v = if T v then (if 2 ≤ B v then (A v + B v / 2) % 2 else 0) else 0 := fun v => by
    by_cases h : T v
    · rw [if_pos h]
      have eq : (fun b => kF v b) = fun b => if b = y then (if 2 ≤ B v then (A v + B v / 2) % 2 else 0) else 0 := by
        funext b; simp only [kF,h,true_and]
      unfold outOf; rw [eq]; exact total_ite_eq G.nodup (G.complete y) _
    · rw [if_neg h]; exact total_zero_of_all_zero fun b _ => by simp only [kF,h,false_and,if_false]
  have in_mF_ne : ∀ v, v ≠ y → into G mF v = 0 := fun v h =>
    total_zero_of_all_zero fun a _ => by simp only [mF,h,and_false,if_false]
  have in_kF_ne : ∀ v, v ≠ y → into G kF v = 0 := fun v h =>
    total_zero_of_all_zero fun a _ => by simp only [kF,h,and_false,if_false]
  have sum_y : 2 * into G mF y = fullNearby G A B y g + into G kF y := by
    unfold into fullNearby
    rw [← total_scale_left,← total_add]
    refine total_congr fun t _ => ?_
    by_cases h : T t
    · have h' : (2 ≤ B t ∨ 2 ≤ A t) ∧ G.adj t y ∧ t ≠ g := h
      simp only [mF,kF,if_pos (show T t ∧ y = y from ⟨h,rfl⟩),if_pos h',fullUnit]
      by_cases hb : 2 ≤ B t <;> simp [hb] <;> omega
    · have h' : ¬ ((2 ≤ B t ∨ 2 ≤ A t) ∧ G.adj t y ∧ t ≠ g) := h
      simp only [mF,kF,if_neg (show ¬ (T t ∧ y = y) from fun q => h q.1),if_neg h']
  refine bad (win_of (m:=m) (k:=kF) (fun a b h => ?_) (fun b => ?_) ?_ (fun a b => ?_) (in_kF_ne r yr.symm)
    (fun v vr => ?_) fun v vr => ?_)
  · by_cases q1 : 0 < mF a b
    · have : T a ∧ b = y := by dsimp only [mF] at q1; split at q1 <;> first | assumption | omega
      rw [this.2]; exact this.1.2.1
    · by_cases q2 : 0 < copies j y g a b
      · exact copies_adj yg q2
      · refine copies_adj (n:=1) gr ?_
        simp only [m,addArcs] at h; omega
  · have z0 : mF r b = 0 := by simp only [mF,nTr,false_and,if_false]
    simp only [m,addArcs,z0,copies_stop yr,copies_stop gR]
  · simp only [m,into_addArcs,into_copies,if_true]; omega
  · simp only [m,addArcs,mF,kF]
    by_cases h : T a ∧ b = y
    · simp only [if_pos h]; by_cases hb : 2 ≤ B a <;> simp [hb] <;> omega
    · simp only [if_neg h]; omega
  all_goals
    simp only [m,outOf_addArcs,into_addArcs,out_mF,out_kF,out_copies,into_copies,if_neg vr]
    by_cases vy : v = y
    · subst vy; simp only [if_neg nTy,if_neg gy.symm,if_pos (rfl : v = v),if_true]; omega
    · rw [in_mF_ne v vy,in_kF_ne v vy]; simp only [if_neg vy]
      by_cases vg : v = g
      · subst vg; simp only [if_neg nTg,if_pos (rfl : v = v),if_true]; omega
      · simp only [if_neg vg]
        by_cases tv : T v
        · simp only [if_pos tv]
          by_cases hb : 2 ≤ B v
          · simp only [if_pos hb]; omega
          · simp only [if_neg hb]; omega
        · simp only [if_neg tv]; omega

/-! ### C-Site Rich Doors with Bare Odd Pairs (Contraction via `closed_wins`) -/

open Classical in
/-- **C-site rich even centre with 3 bare odd pairs `(0, 3)` cannot exist on a minimal counterexample.** -/
theorem c_site_rich_even_odd3_absurd {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w e x1 x2 x3 : V} (wr : G.adj w r) (ew : G.adj e w) (er : e ≠ r)
    (e1 : G.adj x1 e) (e2 : G.adj x2 e) (e3 : G.adj x3 e)
    (n12 : x1 ≠ x2) (n13 : x1 ≠ x3) (n23 : x2 ≠ x3)
    (n1w : x1 ≠ w) (n2w : x2 ≠ w) (n3w : x3 ≠ w)
    (n1r : x1 ≠ r) (n2r : x2 ≠ r) (n3r : x3 ≠ r)
    (hw : A w = 1 ∧ B w = 0) (he : A e = 0 ∧ B e = 0)
    (h1 : A x1 = 0 ∧ B x1 = 3) (h2 : A x2 = 0 ∧ B x2 = 3) (h3 : A x3 = 0 ∧ B x3 = 3) : False := by
  have wr' : w ≠ r := adj_ne wr
  have ew' : e ≠ w := adj_ne ew
  have n1e : x1 ≠ e := adj_ne e1
  have n2e : x2 ≠ e := adj_ne e2
  have n3e : x3 ≠ e := adj_ne e3
  let S : V → Prop := fun v => v = w ∨ v = e ∨ v = x1 ∨ v = x2 ∨ v = x3
  refine bad (closed_wins hd hk below big S ?_ ⟨w,.inl rfl⟩ ?_ ?_)
  · rintro (h | h | h | h | h)
    · exact wr' h.symm
    · exact er h.symm
    · exact n1r h.symm
    · exact n2r h.symm
    · exact n3r h.symm
  · intro A' B' o s hs more
    have hAw : 1 ≤ A' w := by have := (o w (.inl rfl)).1; omega
    have hB1 : 3 ≤ B' x1 := by have := (o x1 (.inr (.inr (.inl rfl)))).2; omega
    have hB2 : 3 ≤ B' x2 := by have := (o x2 (.inr (.inr (.inr (.inl rfl))))).2; omega
    have hB3 : 3 ≤ B' x3 := by have := (o x3 (.inr (.inr (.inr (.inr rfl))))).2; omega
    have load_win : 8 ≤ 2 * A' e + B' e + 4 * min 1 (A' w) +
        ((A' x1 + B' x1 / 2) + (A' x2 + B' x2 / 2) + (A' x3 + B' x3 / 2)) →
        Solves (Cart G K2Graph) (two A' B') (r,0) := fun h8 => by
      let B'' : Board V := fun v => if v = r then 0 else B' v
      refine prism_mono (A:=A') (B:=B'') (A':=A') (B':=B') (fun _ => Nat.le_refl _) (fun v => by dsimp only [B'']; split <;> omega) ?_
      apply Classical.byContradiction; intro bad'
      have law := load_law bad' (by dsimp only [B'']; rw [if_pos rfl]) er ew wr
      have hBe : B'' e = B' e := by dsimp only [B'']; rw [if_neg er]
      have hB1' : B'' x1 = B' x1 := by dsimp only [B'']; rw [if_neg n1r]
      have hB2' : B'' x2 = B' x2 := by dsimp only [B'']; rw [if_neg n2r]
      have hB3' : B'' x3 = B' x3 := by dsimp only [B'']; rw [if_neg n3r]
      have sum : total G.verts (fun t =>
          (if t = x1 then A' x1 + B' x1 / 2 else 0) + (if t = x2 then A' x2 + B' x2 / 2 else 0) +
          if t = x3 then A' x3 + B' x3 / 2 else 0) ≤ nearby G A' B'' e w := total_le_total fun t _ => by
        by_cases q1 : t = x1
        · subst q1; rw [if_pos rfl,if_neg n12,if_neg n13,if_pos (show 2 ≤ B'' t ∧ G.adj t e ∧ t ≠ w from ⟨by omega,e1,n1w⟩),hB1']; omega
        · by_cases q2 : t = x2
          · subst q2; rw [if_neg q1,if_pos rfl,if_neg n23,if_pos (show 2 ≤ B'' t ∧ G.adj t e ∧ t ≠ w from ⟨by omega,e2,n2w⟩),hB2']; omega
          · by_cases q3 : t = x3
            · subst q3; rw [if_neg q1,if_neg q2,if_pos rfl,if_pos (show 2 ≤ B'' t ∧ G.adj t e ∧ t ≠ w from ⟨by omega,e3,n3w⟩),hB3']; omega
            · rw [if_neg q1,if_neg q2,if_neg q3]; exact Nat.zero_le _
      rw [total_add,total_add,total_ite_eq G.nodup (G.complete x1),total_ite_eq G.nodup (G.complete x2),
        total_ite_eq G.nodup (G.complete x3)] at sum
      omega
    rcases hs with hsw | hse | hs1 | hs2 | hs3
    · subst s
      rcases more with mA | mB
      · exact hop0 wr (by omega) (done0 (by simp only [hop,if_neg wr'.symm,if_true]; omega))
      · refine hop1 e1 (by omega : 2 ≤ B' x1)
          (hop1 e2 (by simp only [hop,if_neg n12.symm,if_neg n2e]; omega)
            (hop1 ew (by simp only [hop,if_neg n2e.symm,if_neg n1e.symm,if_true]; omega)
              (lift1 (v:=w) (by simp only [hop,if_neg ew'.symm,if_neg n2w.symm,if_neg n1w.symm,if_true]; omega)
                (hop0 wr (by simp only [addBoard,single,if_true]; omega)
                  (done0 (by simp only [hop,if_neg wr'.symm,if_true]; omega))))))
    · subst s; exact load_win (by omega)
    · subst s; exact load_win (by omega)
    · subst s; exact load_win (by omega)
    · subst s; exact load_win (by omega)
  · have hsum : heldOn G A B S ≤ total G.verts (fun v =>
        (if v = w then 1 else 0) + (if v = x1 then 3 else 0) + (if v = x2 then 3 else 0) + if v = x3 then 3 else 0) :=
      total_le_total fun v _ => by
        by_cases qw : v = w
        · subst qw; rw [if_pos (show S v from .inl rfl),if_pos rfl,if_neg n1w.symm,if_neg n2w.symm,if_neg n3w.symm,hw.1,hw.2]; omega
        · by_cases qe : v = e
          · subst qe; rw [if_pos (show S v from .inr (.inl rfl)),if_neg qw,if_neg n1e.symm,if_neg n2e.symm,if_neg n3e.symm,he.1,he.2]; omega
          · by_cases q1 : v = x1
            · subst q1; rw [if_pos (show S v from .inr (.inr (.inl rfl))),if_neg qw,if_pos rfl,if_neg n12,if_neg n13,h1.1,h1.2]; omega
            · by_cases q2 : v = x2
              · subst q2; rw [if_pos (show S v from .inr (.inr (.inr (.inl rfl)))),if_neg qw,if_neg q1,if_pos rfl,if_neg n23,h2.1,h2.2]; omega
              · by_cases q3 : v = x3
                · subst q3; rw [if_pos (show S v from .inr (.inr (.inr (.inr rfl)))),if_neg qw,if_neg q1,if_neg q2,if_pos rfl,h3.1,h3.2]; omega
                · have nS : ¬ S v := by rintro (h | h | h | h | h) <;> contradiction
                  rw [if_neg nS]; exact Nat.zero_le _
    rw [total_add,total_add,total_add,total_ite_eq G.nodup (G.complete w),total_ite_eq G.nodup (G.complete x1),
      total_ite_eq G.nodup (G.complete x2),total_ite_eq G.nodup (G.complete x3)] at hsum
    have hcard : total G.verts (fun v =>
        (if v = w then 1 else 0) + (if v = e then 1 else 0) + (if v = x1 then 1 else 0) +
        (if v = x2 then 1 else 0) + if v = x3 then 1 else 0) ≤ sites G S := total_le_total fun v _ => by
      by_cases qw : v = w
      · subst qw; rw [if_pos (show S v from .inl rfl),if_pos rfl,if_neg ew'.symm,if_neg n1w.symm,if_neg n2w.symm,if_neg n3w.symm]; omega
      · by_cases qe : v = e
        · subst qe; rw [if_pos (show S v from .inr (.inl rfl)),if_neg qw,if_pos rfl,if_neg n1e.symm,if_neg n2e.symm,if_neg n3e.symm]; omega
        · by_cases q1 : v = x1
          · subst q1; rw [if_pos (show S v from .inr (.inr (.inl rfl))),if_neg qw,if_neg qe,if_pos rfl,if_neg n12,if_neg n13]; omega
          · by_cases q2 : v = x2
            · subst q2; rw [if_pos (show S v from .inr (.inr (.inr (.inl rfl)))),if_neg qw,if_neg qe,if_neg q1,if_pos rfl,if_neg n23]; omega
            · by_cases q3 : v = x3
              · subst q3; rw [if_pos (show S v from .inr (.inr (.inr (.inr rfl)))),if_neg qw,if_neg qe,if_neg q1,if_neg q2,if_pos rfl]; omega
              · rw [if_neg qw,if_neg qe,if_neg q1,if_neg q2,if_neg q3]; exact Nat.zero_le _
    rw [total_add,total_add,total_add,total_add,total_ite_eq G.nodup (G.complete w),total_ite_eq G.nodup (G.complete e),
      total_ite_eq G.nodup (G.complete x1),total_ite_eq G.nodup (G.complete x2),total_ite_eq G.nodup (G.complete x3)] at hcard
    omega

open Classical in
/-- **C-site rich odd hub `(0, 1)` with 2 bare odd pairs `(0, 3)` cannot exist on a minimal counterexample.** -/
theorem c_site_rich_odd_odd2_absurd {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    {w h x1 x2 : V} (wr : G.adj w r) (hw_adj : G.adj h w) (hr : h ≠ r)
    (e1 : G.adj x1 h) (e2 : G.adj x2 h) (n12 : x1 ≠ x2)
    (n1w : x1 ≠ w) (n2w : x2 ≠ w) (n1r : x1 ≠ r) (n2r : x2 ≠ r)
    (hw : A w = 1 ∧ B w = 0) (hh : A h = 0 ∧ B h = 1)
    (h1 : A x1 = 0 ∧ B x1 = 3) (h2 : A x2 = 0 ∧ B x2 = 3) : False := by
  have wr' : w ≠ r := adj_ne wr
  have hw' : h ≠ w := adj_ne hw_adj
  have n1h : x1 ≠ h := adj_ne e1
  have n2h : x2 ≠ h := adj_ne e2
  let S : V → Prop := fun v => v = w ∨ v = h ∨ v = x1 ∨ v = x2
  refine bad (closed_wins hd hk below big S ?_ ⟨w,.inl rfl⟩ ?_ ?_)
  · rintro (q | q | q | q)
    · exact wr' q.symm
    · exact hr q.symm
    · exact n1r q.symm
    · exact n2r q.symm
  · intro A' B' o s hs more
    have hAw : 1 ≤ A' w := by have := (o w (.inl rfl)).1; omega
    have hBh : 1 ≤ B' h := by have := (o h (.inr (.inl rfl))).2; omega
    have hB1 : 3 ≤ B' x1 := by have := (o x1 (.inr (.inr (.inl rfl)))).2; omega
    have hB2 : 3 ≤ B' x2 := by have := (o x2 (.inr (.inr (.inr rfl)))).2; omega
    have load_win : 8 ≤ 2 * A' h + B' h + 4 * min 1 (A' w) + ((A' x1 + B' x1 / 2) + (A' x2 + B' x2 / 2)) →
        Solves (Cart G K2Graph) (two A' B') (r,0) := fun h8 => by
      let B'' : Board V := fun v => if v = r then 0 else B' v
      refine prism_mono (A:=A') (B:=B'') (A':=A') (B':=B') (fun _ => Nat.le_refl _) (fun v => by dsimp only [B'']; split <;> omega) ?_
      apply Classical.byContradiction; intro bad'
      have law := load_law bad' (by dsimp only [B'']; rw [if_pos rfl]) hr hw_adj wr
      have hBh' : B'' h = B' h := by dsimp only [B'']; rw [if_neg hr]
      have hB1' : B'' x1 = B' x1 := by dsimp only [B'']; rw [if_neg n1r]
      have hB2' : B'' x2 = B' x2 := by dsimp only [B'']; rw [if_neg n2r]
      have sum : total G.verts (fun t =>
          (if t = x1 then A' x1 + B' x1 / 2 else 0) + if t = x2 then A' x2 + B' x2 / 2 else 0) ≤
          nearby G A' B'' h w := total_le_total fun t _ => by
        by_cases q1 : t = x1
        · subst q1; rw [if_pos rfl,if_neg n12,if_pos (show 2 ≤ B'' t ∧ G.adj t h ∧ t ≠ w from ⟨by omega,e1,n1w⟩),hB1']; omega
        · by_cases q2 : t = x2
          · subst q2; rw [if_neg q1,if_pos rfl,if_pos (show 2 ≤ B'' t ∧ G.adj t h ∧ t ≠ w from ⟨by omega,e2,n2w⟩),hB2']; omega
          · rw [if_neg q1,if_neg q2]; exact Nat.zero_le _
      rw [total_add,total_ite_eq G.nodup (G.complete x1),total_ite_eq G.nodup (G.complete x2)] at sum
      omega
    rcases hs with hsw | hsh | hs1 | hs2
    · subst s
      rcases more with mA | mB
      · exact hop0 wr (by omega) (done0 (by simp only [hop,if_neg wr'.symm,if_true]; omega))
      · refine hop1 e1 (by omega : 2 ≤ B' x1)
          (hop1 hw_adj (by simp only [hop,if_neg n1h.symm,if_true]; omega)
            (lift1 (v:=w) (by simp only [hop,if_neg hw'.symm,if_neg n1w.symm,if_true]; omega)
              (hop0 wr (by simp only [addBoard,single,if_true]; omega)
                (done0 (by simp only [hop,if_neg wr'.symm,if_true]; omega)))))
    · subst s; exact load_win (by omega)
    · subst s; exact load_win (by omega)
    · subst s; exact load_win (by omega)
  · have hsum : heldOn G A B S ≤ total G.verts (fun v =>
        (if v = w then 1 else 0) + (if v = h then 1 else 0) + (if v = x1 then 3 else 0) + if v = x2 then 3 else 0) :=
      total_le_total fun v _ => by
        by_cases qw : v = w
        · subst qw; rw [if_pos (show S v from .inl rfl),if_pos rfl,if_neg hw'.symm,if_neg n1w.symm,if_neg n2w.symm,hw.1,hw.2]; omega
        · by_cases qh : v = h
          · subst qh; rw [if_pos (show S v from .inr (.inl rfl)),if_neg qw,if_pos rfl,if_neg n1h.symm,if_neg n2h.symm,hh.1,hh.2]; omega
          · by_cases q1 : v = x1
            · subst q1; rw [if_pos (show S v from .inr (.inr (.inl rfl))),if_neg qw,if_neg qh,if_pos rfl,if_neg n12,h1.1,h1.2]; omega
            · by_cases q2 : v = x2
              · subst q2; rw [if_pos (show S v from .inr (.inr (.inr rfl))),if_neg qw,if_neg qh,if_neg q1,if_pos rfl,h2.1,h2.2]; omega
              · have nS : ¬ S v := by rintro (q | q | q | q) <;> contradiction
                rw [if_neg nS]; exact Nat.zero_le _
    rw [total_add,total_add,total_add,total_ite_eq G.nodup (G.complete w),total_ite_eq G.nodup (G.complete h),
      total_ite_eq G.nodup (G.complete x1),total_ite_eq G.nodup (G.complete x2)] at hsum
    have hcard : total G.verts (fun v =>
        (if v = w then 1 else 0) + (if v = h then 1 else 0) + (if v = x1 then 1 else 0) + if v = x2 then 1 else 0) ≤
        sites G S := total_le_total fun v _ => by
      by_cases qw : v = w
      · subst qw; rw [if_pos (show S v from .inl rfl),if_pos rfl,if_neg hw'.symm,if_neg n1w.symm,if_neg n2w.symm]; omega
      · by_cases qh : v = h
        · subst qh; rw [if_pos (show S v from .inr (.inl rfl)),if_neg qw,if_pos rfl,if_neg n1h.symm,if_neg n2h.symm]; omega
        · by_cases q1 : v = x1
          · subst q1; rw [if_pos (show S v from .inr (.inr (.inl rfl))),if_neg qw,if_neg qh,if_pos rfl,if_neg n12]; omega
          · by_cases q2 : v = x2
            · subst q2; rw [if_pos (show S v from .inr (.inr (.inr rfl))),if_neg qw,if_neg qh,if_neg q1,if_pos rfl]; omega
            · rw [if_neg qw,if_neg qh,if_neg q1,if_neg q2]; exact Nat.zero_le _
    rw [total_add,total_add,total_add,total_ite_eq G.nodup (G.complete w),total_ite_eq G.nodup (G.complete h),
      total_ite_eq G.nodup (G.complete x1),total_ite_eq G.nodup (G.complete x2)] at hcard
    omega

/-! ## 3. Multi-Group Portal & Shared-Hole Killers -/

open Classical in
/-- Helper: a `restWeight ≥ 4` group `(e0, T0, x0)` pushes `(1, 1)` to a `B`-occupied site `q`, then `q`
    crosses onto `u2` and walks in Layer 0 to `x2' ∈ F2`, raising `A x2'` by `+1` and leaving `B` on `G2` intact. -/
private theorem hole_bridge_stage2 {B1 : Board V}
    (l1 : ¬ Solves (Cart G K2Graph) (two A B1) (r,0)) (b1r : B1 r = 0)
    {e2 w2 x2' u2 q e0 x0 : V} {F2 T0 S0 : V → Prop}
    (e2r : e2 ≠ r) (e2w : G.adj e2 w2) (w2r : G.adj w2 r)
    (hF2 : ∀ t, F2 t → 2 ≤ B1 t ∧ G.adj t e2 ∧ t ≠ w2) (Fx2' : F2 x2')
    (seven : 7 ≤ 2 * A e2 + B1 e2 + 4 * min 1 (A w2) + total G.verts (fun t => if F2 t then A t + B1 t / 2 else 0))
    (e0x0 : G.adj e0 x0) (ax0 : 1 ≤ A x0) (bx0 : 2 ≤ B1 x0) (bq : 1 ≤ B1 q) (qr : q ≠ r)
    (x0q : x0 ≠ q) (e0q : e0 ≠ q) (e0e2 : e0 ≠ e2) (e0w2 : e0 ≠ w2) (e0F2 : ¬ F2 e0)
    (x0e2 : x0 ≠ e2) (x0w2 : x0 ≠ w2) (x0F2 : ¬ F2 x0) (qe2 : q ≠ e2) (qw2 : q ≠ w2) (qF2 : ¬ F2 q)
    (hT0 : ∀ t, T0 t → 2 ≤ B1 t ∧ G.adj t e0 ∧ t ≠ x0 ∧ t ≠ q ∧ t ≠ e2 ∧ t ≠ w2 ∧ ¬ F2 t)
    (four0 : 4 ≤ 2 * A e0 + B1 e0 + total G.verts (fun t => if T0 t then A t + B1 t / 2 else 0))
    (hS0 : ∀ v, S0 v → 1 ≤ A v ∧ 1 ≤ B1 v ∧ v ≠ e0 ∧ ¬ T0 v ∧ v ≠ q ∧ v ≠ e2 ∧ v ≠ w2 ∧ ¬ F2 v)
    (w0 : Way G S0 q x0) (qu2 : G.adj q u2)
    (wayK : u2 = x2' ∨ (u2 ≠ x2' ∧ 1 ≤ A u2 ∧ u2 ≠ q ∧ u2 ≠ e0 ∧ ¬ T0 u2 ∧ u2 ≠ x0 ∧ u2 ≠ e2 ∧ u2 ≠ w2 ∧ ¬ F2 u2 ∧ ¬ S0 u2 ∧
      Way G (fun v => 1 ≤ A v ∧ v ≠ q ∧ v ≠ e0 ∧ ¬ T0 v ∧ v ≠ x0 ∧ v ≠ e2 ∧ v ≠ w2 ∧ ¬ F2 v ∧ ¬ S0 v) x2' u2)) : False := by
  have x0e0 : x0 ≠ e0 := (adj_ne e0x0).symm
  have nT0x0 : ¬ T0 x0 := fun h => (hT0 x0 h).2.2.1 rfl
  have nq : ¬ (q = e0 ∨ T0 q) := fun h => h.elim e0q.symm fun k => (hT0 q k).2.2.2.1 rfl
  have ne2 : ¬ (e2 = e0 ∨ T0 e2) := fun h => h.elim e0e2.symm fun k => (hT0 e2 k).2.2.2.2.1 rfl
  have nw2 : ¬ (w2 = e0 ∨ T0 w2) := fun h => h.elim e0w2.symm fun k => (hT0 w2 k).2.2.2.2.2.1 rfl
  have c0 := cross_loss l1 e0x0 (T:=T0) (fun t h => ⟨(hT0 t h).1,(hT0 t h).2.1,(hT0 t h).2.2.1⟩) four0
  let A2 : Board V := fun v => (if v = e0 ∨ T0 v then 0 else A v) + if v = x0 then 1 else 0
  let B2 : Board V := fun v => if v = e0 ∨ T0 v then 0 else B1 v
  have ax2 : 2 ≤ A2 x0 := by dsimp only [A2]; rw [if_neg (fun h => h.elim x0e0 nT0x0),if_pos rfl]; omega
  have bx2 : 2 ≤ B2 x0 := by dsimp only [B2]; rw [if_neg (fun h => h.elim x0e0 nT0x0)]; exact bx0
  obtain ⟨P0,Q0,hP0,nP0q,hQ0,nQ0q,l2⟩ := double_push_to_hole (A:=A2) (B:=B2) c0 x0q ax2 bx2 (S:=S0) (fun v hv => by
    have s := hS0 v hv; have nv : ¬ (v = e0 ∨ T0 v) := fun h => h.elim s.2.2.1 s.2.2.2.1
    exact ⟨by dsimp only [A2]; rw [if_neg nv]; omega,by dsimp only [B2]; rw [if_neg nv]; exact s.2.1,s.2.2.2.2.1⟩) w0
  have c1_0 := cross_loss l2 qu2 (T:=fun _ => False) (fun _ h => h.elim) (by
    simp only [if_true,if_neg nQ0q]; dsimp only [B2]; rw [if_neg nq]; omega)
  let A3 : Board V := fun v => (if v = q then 0 else (if P0 v then 0 else A2 v) + if v = q then 1 else 0) + if v = u2 then 1 else 0
  let B3 : Board V := fun v => if v = q then 0 else (if Q0 v then 0 else B2 v) + if v = q then 1 else 0
  have c1 : ¬ Solves (Cart G K2Graph) (two A3 B3) (r,0) := fun h => c1_0 (prism_mono (fun v => by
    dsimp only [A3]; simp only [or_false]; exact Nat.le_refl _) (fun v => by
    dsimp only [B3]; simp only [or_false]; exact Nat.le_refl _) h)
  have b3r : B3 r = 0 := by
    by_cases h1 : Q0 r <;> by_cases h2 : r = e0 ∨ T0 r <;> simp [B3,B2,qr.symm,h1,h2,b1r]
  have nP0e2 : ¬ P0 e2 := fun h => (hP0 e2 h).elim x0e2.symm fun s => (hS0 e2 s).2.2.2.2.2.1 rfl
  have nQ0e2 : ¬ Q0 e2 := fun h => (hQ0 e2 h).elim x0e2.symm fun s => (hS0 e2 s).2.2.2.2.2.1 rfl
  have nP0w2 : ¬ P0 w2 := fun h => (hP0 w2 h).elim x0w2.symm fun s => (hS0 w2 s).2.2.2.2.2.2.1 rfl
  have hB3e2 : B3 e2 = B1 e2 := by dsimp only [B3,B2]; rw [if_neg qe2.symm,if_neg nQ0e2,if_neg ne2,if_neg qe2.symm]; omega
  have hB3F : ∀ t, F2 t → B3 t = B1 t := fun t ht => by
    have nt : ¬ (t = e0 ∨ T0 t) := fun h => h.elim (fun k => e0F2 (k ▸ ht)) fun k => (hT0 t k).2.2.2.2.2.2 ht
    have tx0 : t ≠ x0 := fun k => x0F2 (k ▸ ht)
    have tq : t ≠ q := fun k => qF2 (k ▸ ht)
    have nQt : ¬ Q0 t := fun h => (hQ0 t h).elim tx0 fun s => (hS0 t s).2.2.2.2.2.2.2 ht
    dsimp only [B3,B2]; rw [if_neg tq,if_neg nQt,if_neg nt,if_neg tq]; omega
  have hA3_base : ∀ v, v ≠ q → v ≠ e0 → ¬ T0 v → v ≠ x0 → ¬ S0 v → A3 v = A v + if v = u2 then 1 else 0 := fun v vq ve0 nTv vx0 nSv => by
    have nPv : ¬ P0 v := fun h => (hP0 v h).elim vx0 nSv
    dsimp only [A3,A2]; rw [if_neg vq,if_neg nPv,if_neg (fun h => h.elim ve0 nTv),if_neg vx0,if_neg vq]; omega
  have gainF : total G.verts (fun t => (if F2 t then A t + B1 t / 2 else 0) + if t = x2' then 1 else 0) =
      total G.verts (fun t => if F2 t then A t + B1 t / 2 else 0) + 1 := by
    rw [total_add,total_ite_eq G.nodup (G.complete x2') 1]
  rcases wayK with rfl | ⟨u2x2',au2,u2q,u2e0,nT0u2,u2x0,u2e2,u2w2,u2F2,nS0u2,wK⟩
  · have law := load_law c1 b3r e2r e2w w2r
    have u2e2 : u2 ≠ e2 := adj_ne (hF2 u2 Fx2').2.1
    have u2w2 : u2 ≠ w2 := (hF2 u2 Fx2').2.2
    have hAe2 : A3 e2 = A e2 := by
      dsimp only [A3,A2]; rw [if_neg qe2.symm,if_neg nP0e2,if_neg ne2,if_neg x0e2.symm,if_neg qe2.symm,if_neg u2e2.symm]; omega
    have hAw2 : A3 w2 = A w2 := by
      dsimp only [A3,A2]; rw [if_neg qw2.symm,if_neg nP0w2,if_neg nw2,if_neg x0w2.symm,if_neg qw2.symm,if_neg u2w2.symm]; omega
    have sum : total G.verts (fun t => (if F2 t then A t + B1 t / 2 else 0) + if t = u2 then 1 else 0) ≤ nearby G A3 B3 e2 w2 :=
      total_le_total fun t _ => by
        by_cases h : F2 t
        · have y := hF2 t h
          have nt : ¬ (t = e0 ∨ T0 t) := fun k => k.elim (fun m => e0F2 (m ▸ h)) fun m => (hT0 t m).2.2.2.2.2.2 h
          have tq : t ≠ q := fun k => qF2 (k ▸ h)
          have tx0 : t ≠ x0 := fun k => x0F2 (k ▸ h)
          have nPt : ¬ P0 t := fun k => (hP0 t k).elim tx0 fun s => (hS0 t s).2.2.2.2.2.2.2 h
          have hBt := hB3F t h
          have hAt : A3 t = A t + if t = u2 then 1 else 0 := by
            dsimp only [A3,A2]; rw [if_neg tq,if_neg nPt,if_neg nt,if_neg tx0,if_neg tq]; omega
          rw [if_pos h,if_pos (show 2 ≤ B3 t ∧ G.adj t e2 ∧ t ≠ w2 from ⟨by omega,y.2.1,y.2.2⟩),hAt,hBt]; omega
        · have tu : t ≠ u2 := fun k => h (k ▸ Fx2')
          rw [if_neg h,if_neg tu]; exact Nat.zero_le _
    omega
  · have au2_2 : 2 ≤ A3 u2 := by rw [hA3_base u2 u2q u2e0 nT0u2 u2x0 nS0u2,if_pos rfl]; omega
    obtain ⟨PK,hPK,_,l4⟩ := walk_loss c1 u2x2' au2_2
      (S:=fun v => 1 ≤ A v ∧ v ≠ q ∧ v ≠ e0 ∧ ¬ T0 v ∧ v ≠ x0 ∧ v ≠ e2 ∧ v ≠ w2 ∧ ¬ F2 v ∧ ¬ S0 v)
      (fun v hv => by rw [hA3_base v hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.2.2.2]; omega) wK
    let A4 : Board V := fun v => (if PK v then 0 else A3 v) + if v = x2' then 1 else 0
    have l4' : ¬ Solves (Cart G K2Graph) (two A4 B3) (r,0) := l4
    have law := load_law l4' b3r e2r e2w w2r
    have nPKe2 : ¬ PK e2 := fun h => (hPK e2 h).elim u2e2.symm fun s => s.2.2.2.2.2.1 rfl
    have nPKw2 : ¬ PK w2 := fun h => (hPK w2 h).elim u2w2.symm fun s => s.2.2.2.2.2.2.1 rfl
    have x2'e2 : e2 ≠ x2' := (adj_ne (hF2 x2' Fx2').2.1).symm
    have x2'w2 : w2 ≠ x2' := (hF2 x2' Fx2').2.2.symm
    have hAe2 : A4 e2 = A e2 := by
      dsimp only [A4,A3,A2]
      rw [if_neg nPKe2,if_neg qe2.symm,if_neg nP0e2,if_neg ne2,if_neg x0e2.symm,if_neg qe2.symm,if_neg u2e2.symm,if_neg x2'e2]; omega
    have hAw2 : A4 w2 = A w2 := by
      dsimp only [A4,A3,A2]
      rw [if_neg nPKw2,if_neg qw2.symm,if_neg nP0w2,if_neg nw2,if_neg x0w2.symm,if_neg qw2.symm,if_neg u2w2.symm,if_neg x2'w2]; omega
    have sum : total G.verts (fun t => (if F2 t then A t + B1 t / 2 else 0) + if t = x2' then 1 else 0) ≤ nearby G A4 B3 e2 w2 :=
      total_le_total fun t _ => by
        by_cases h : F2 t
        · have y := hF2 t h
          have nt : ¬ (t = e0 ∨ T0 t) := fun k => k.elim (fun m => e0F2 (m ▸ h)) fun m => (hT0 t m).2.2.2.2.2.2 h
          have tq : t ≠ q := fun k => qF2 (k ▸ h)
          have tx0 : t ≠ x0 := fun k => x0F2 (k ▸ h)
          have tu2 : t ≠ u2 := fun k => u2F2 (k ▸ h)
          have nPt : ¬ P0 t := fun k => (hP0 t k).elim tx0 fun s => (hS0 t s).2.2.2.2.2.2.2 h
          have nPKt : ¬ PK t := fun k => (hPK t k).elim tu2 fun s => s.2.2.2.2.2.2.2.1 h
          have hBt := hB3F t h
          have hAt : A4 t = A t + if t = x2' then 1 else 0 := by
            dsimp only [A4,A3,A2]; rw [if_neg nPKt,if_neg tq,if_neg nPt,if_neg nt,if_neg tx0,if_neg tq,if_neg tu2]; omega
          rw [if_pos h,if_pos (show 2 ≤ B3 t ∧ G.adj t e2 ∧ t ≠ w2 from ⟨by omega,y.2.1,y.2.2⟩),hAt,hBt]; omega
        · have tx' : t ≠ x2' := fun k => h (k ▸ Fx2')
          rw [if_neg h,if_neg tx']; exact Nat.zero_le _
    omega

open Classical in
/-- **Hole bridge + heavy feed rules out a weight-≥6 centre/hub:**
    A weight-≥6 centre/hub `(e2, w2, F2)` cannot be fed in Layer 1 by a disjoint heavy sub-board `(W1, y1, z1)`
    AND bridged across a `B`-occupied site `q` from a disjoint `restWeight ≥ 4` group `(e0, T0, x0)`. -/
theorem hole_bridge_and_heavy (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e2 w2 x2 x2' u2 q e0 x0 y1 z1 : V} {F2 T0 S0 : V → Prop} {W1 : Board V}
    (e2r : e2 ≠ r) (e2w : G.adj e2 w2) (w2r : G.adj w2 r)
    (hF2 : ∀ t, F2 t → 2 ≤ B t ∧ G.adj t e2 ∧ t ≠ w2) (Fx2 : F2 x2) (ox2 : B x2 % 2 = 1) (Fx2' : F2 x2')
    (six : 6 ≤ 2 * A e2 + B e2 + 4 * min 1 (A w2) + total G.verts (fun t => if F2 t then A t + B t / 2 else 0))
    (le1 : leBoard W1 B) (d1 : Delivers G W1 y1 2) (yz1 : G.adj y1 z1)
    (w1_e2 : W1 e2 = 0) (w1_F2 : ∀ t, F2 t → W1 t = 0) (w1_z1 : W1 z1 = 0) (oz1 : B z1 % 2 = 1)
    (z1_e2 : z1 ≠ e2) (z1_w2 : z1 ≠ w2) (w1_e0 : W1 e0 = 0) (w1_x0 : W1 x0 = 0) (w1_q : W1 q = 0)
    (w1_T0 : ∀ t, T0 t → W1 t = 0) (w1_S0 : ∀ v, S0 v → W1 v = 0)
    (way1 : z1 = x2 ∨ (z1 ≠ x2 ∧ ∃ S1 : V → Prop,
      (∀ v, S1 v → B v % 2 = 1 ∧ W1 v = 0 ∧ v ≠ e2 ∧ v ≠ w2 ∧ v ≠ e0 ∧ v ≠ x0 ∧ v ≠ q ∧ ¬ T0 v ∧ ¬ S0 v) ∧
      Way G S1 x2 z1))
    (e0x0 : G.adj e0 x0) (ax0 : 1 ≤ A x0) (bx0 : 2 ≤ B x0) (bq : 1 ≤ B q) (qr : q ≠ r)
    (x0q : x0 ≠ q) (e0q : e0 ≠ q) (e0e2 : e0 ≠ e2) (e0w2 : e0 ≠ w2) (e0F2 : ¬ F2 e0)
    (x0e2 : x0 ≠ e2) (x0w2 : x0 ≠ w2) (x0F2 : ¬ F2 x0) (qe2 : q ≠ e2) (qw2 : q ≠ w2) (qF2 : ¬ F2 q)
    (e0z1 : e0 ≠ z1) (x0z1 : x0 ≠ z1) (qz1 : q ≠ z1)
    (hT0 : ∀ t, T0 t → 2 ≤ B t ∧ G.adj t e0 ∧ t ≠ x0 ∧ t ≠ q ∧ t ≠ e2 ∧ t ≠ w2 ∧ ¬ F2 t ∧ t ≠ z1)
    (four0 : 4 ≤ 2 * A e0 + B e0 + total G.verts (fun t => if T0 t then A t + B t / 2 else 0))
    (hS0 : ∀ v, S0 v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e0 ∧ ¬ T0 v ∧ v ≠ q ∧ v ≠ e2 ∧ v ≠ w2 ∧ ¬ F2 v ∧ v ≠ z1)
    (w0 : Way G S0 q x0) (qu2 : G.adj q u2)
    (wayK : u2 = x2' ∨ (u2 ≠ x2' ∧ 1 ≤ A u2 ∧ u2 ≠ q ∧ u2 ≠ e0 ∧ ¬ T0 u2 ∧ u2 ≠ x0 ∧ u2 ≠ e2 ∧ u2 ≠ w2 ∧ ¬ F2 u2 ∧ ¬ S0 u2 ∧
      Way G (fun v => 1 ≤ A v ∧ v ≠ q ∧ v ≠ e0 ∧ ¬ T0 v ∧ v ≠ x0 ∧ v ≠ e2 ∧ v ≠ w2 ∧ ¬ F2 v ∧ ¬ S0 v) x2' u2)) : False := by
  have stage1 : ∃ B1 : Board V, ¬ Solves (Cart G K2Graph) (two A B1) (r,0) ∧ B1 r = 0 ∧
      B1 e2 = B e2 ∧ B1 e0 = B e0 ∧ B1 x0 = B x0 ∧ B1 q = B q ∧
      (∀ t, T0 t → B1 t = B t) ∧ (∀ v, S0 v → B1 v = B v) ∧
      (∀ t, F2 t → 2 ≤ B1 t ∧ B t / 2 + (if t = x2 then 1 else 0) ≤ B1 t / 2) := by
    have l0 := heavy_to_neighbor bad le1 d1 yz1
    let B0 : Board V := fun v => (B v - W1 v) + if v = z1 then 1 else 0
    have z1r : z1 ≠ r := fun k => by rw [k,br] at oz1; omega
    have b0r : B0 r = 0 := by dsimp only [B0]; rw [br,if_neg z1r.symm]; omega
    rcases way1 with rfl | ⟨z1x2,S1,hS1,w1⟩
    · refine ⟨B0,l0,b0r,
        by dsimp only [B0]; rw [w1_e2,if_neg z1_e2.symm]; omega,
        by dsimp only [B0]; rw [w1_e0,if_neg e0z1]; omega,
        by dsimp only [B0]; rw [w1_x0,if_neg x0z1]; omega,
        by dsimp only [B0]; rw [w1_q,if_neg qz1]; omega,
        fun t ht => by dsimp only [B0]; rw [w1_T0 t ht,if_neg (hT0 t ht).2.2.2.2.2.2.2]; omega,
        fun v hv => by dsimp only [B0]; rw [w1_S0 v hv,if_neg (hS0 v hv).2.2.2.2.2.2.2.2]; omega,
        fun t ht => ?_⟩
      have wt := w1_F2 t ht; have bt := (hF2 t ht).1
      by_cases tx : t = z1
      · subst tx; dsimp only [B0]; rw [wt,if_pos rfl]; omega
      · dsimp only [B0]; rw [wt,if_neg tx]; omega
    · have b0_z1 : 2 ≤ B0 z1 := by dsimp only [B0]; rw [w1_z1,if_pos rfl]; omega
      obtain ⟨P1,hP1,l1⟩ := odd_walk_in l0 b0r (S:=fun v => S1 v ∧ v ≠ z1) (fun v hv => by
        have s := hS1 v hv.1; rw [s.2.1,if_neg hv.2]; omega) z1x2 b0_z1 w1.simple
      have x2r : x2 ≠ r := fun k => by rw [k,br] at ox2; omega
      have x2e2 : x2 ≠ e2 := adj_ne (hF2 x2 Fx2).2.1
      have x2e0 : x2 ≠ e0 := fun k => e0F2 (k ▸ Fx2)
      have x2x0 : x2 ≠ x0 := fun k => x0F2 (k ▸ Fx2)
      have x2q : x2 ≠ q := fun k => qF2 (k ▸ Fx2)
      have nP1r : ¬ P1 r := fun h => by have := (hS1 r (hP1 r h).1.1).1; omega
      have nP1e2 : ¬ P1 e2 := fun h => (hS1 e2 (hP1 e2 h).1.1).2.2.1 rfl
      have nP1e0 : ¬ P1 e0 := fun h => (hS1 e0 (hP1 e0 h).1.1).2.2.2.2.1 rfl
      have nP1x0 : ¬ P1 x0 := fun h => (hS1 x0 (hP1 x0 h).1.1).2.2.2.2.2.1 rfl
      have nP1q : ¬ P1 q := fun h => (hS1 q (hP1 q h).1.1).2.2.2.2.2.2.1 rfl
      refine ⟨_,l1,
        by rw [if_neg z1r.symm,if_neg x2r.symm,if_neg nP1r,br,if_neg z1r.symm]; omega,
        by rw [if_neg z1_e2.symm,if_neg x2e2.symm,if_neg nP1e2,w1_e2,if_neg z1_e2.symm]; omega,
        by rw [if_neg e0z1,if_neg x2e0.symm,if_neg nP1e0,w1_e0,if_neg e0z1]; omega,
        by rw [if_neg x0z1,if_neg x2x0.symm,if_neg nP1x0,w1_x0,if_neg x0z1]; omega,
        by rw [if_neg qz1,if_neg x2q.symm,if_neg nP1q,w1_q,if_neg qz1]; omega,
        fun t ht => by
          have tx2 : t ≠ x2 := fun k => (hT0 t ht).2.2.2.2.2.2.1 (k ▸ Fx2)
          have nPt : ¬ P1 t := fun h => (hS1 t (hP1 t h).1.1).2.2.2.2.2.2.2.1 ht
          rw [if_neg (hT0 t ht).2.2.2.2.2.2.2,if_neg tx2,if_neg nPt,w1_T0 t ht,if_neg (hT0 t ht).2.2.2.2.2.2.2]; omega,
        fun v hv => by
          have vx2 : v ≠ x2 := fun k => (hS0 v hv).2.2.2.2.2.2.2.1 (k ▸ Fx2)
          have nPv : ¬ P1 v := fun h => (hS1 v (hP1 v h).1.1).2.2.2.2.2.2.2.2 hv
          rw [if_neg (hS0 v hv).2.2.2.2.2.2.2.2,if_neg vx2,if_neg nPv,w1_S0 v hv,if_neg (hS0 v hv).2.2.2.2.2.2.2.2]; omega,
        fun t ht => ?_⟩
      have wt := w1_F2 t ht; have bt := (hF2 t ht).1
      by_cases tz : t = z1
      · subst tz; simp only [wt,if_pos rfl,if_true,if_neg z1x2]; omega
      · by_cases tx : t = x2
        · subst tx; simp only [wt,if_neg tz,if_pos rfl,if_true]; omega
        · simp only [wt,if_neg tz,if_neg tx]
          by_cases pt : P1 t
          · have ot := (hS1 t (hP1 t pt).1.1).1; simp only [if_pos pt]; omega
          · simp only [if_neg pt]; omega
  obtain ⟨B1,l1,b1r,b1e2,b1e0,b1x0,b1q,b1T0,b1S0,b1F2⟩ := stage1
  have hseven : 7 ≤ 2 * A e2 + B1 e2 + 4 * min 1 (A w2) + total G.verts (fun t => if F2 t then A t + B1 t / 2 else 0) := by
    have hle : total G.verts (fun t => (if F2 t then A t + B t / 2 else 0) + if t = x2 then 1 else 0) ≤
        total G.verts (fun t => if F2 t then A t + B1 t / 2 else 0) := total_le_total fun t _ => by
      by_cases h : F2 t
      · have hb := (b1F2 t h).2; rw [if_pos h,if_pos h]
        by_cases tx : t = x2 <;> simp [tx] at hb ⊢ <;> omega
      · have tx : t ≠ x2 := fun k => h (k ▸ Fx2)
        rw [if_neg h,if_neg tx]; exact Nat.zero_le _
    rw [total_add,total_ite_eq G.nodup (G.complete x2) 1] at hle
    omega
  have hfour0 : 4 ≤ 2 * A e0 + B1 e0 + total G.verts (fun t => if T0 t then A t + B1 t / 2 else 0) := by
    have eqT : total G.verts (fun t => if T0 t then A t + B1 t / 2 else 0) =
        total G.verts (fun t => if T0 t then A t + B t / 2 else 0) := total_congr fun t _ => by
      by_cases h : T0 t
      · rw [if_pos h,if_pos h,b1T0 t h]
      · rw [if_neg h,if_neg h]
    rw [b1e0,eqT]; exact four0
  exact hole_bridge_stage2 l1 b1r e2r e2w w2r
    (fun t h => ⟨(b1F2 t h).1,(hF2 t h).2.1,(hF2 t h).2.2⟩) Fx2' hseven
    e0x0 ax0 (by omega) (by omega) qr x0q e0q e0e2 e0w2 e0F2 x0e2 x0w2 x0F2 qe2 qw2 qF2
    (fun t h => ⟨by rw [b1T0 t h]; exact (hT0 t h).1,(hT0 t h).2.1,(hT0 t h).2.2.1,(hT0 t h).2.2.2.1,
      (hT0 t h).2.2.2.2.1,(hT0 t h).2.2.2.2.2.1,(hT0 t h).2.2.2.2.2.2.1⟩)
    hfour0 (fun v hv => ⟨(hS0 v hv).1,by rw [b1S0 v hv]; exact (hS0 v hv).2.1,(hS0 v hv).2.2.1,(hS0 v hv).2.2.2.1,
      (hS0 v hv).2.2.2.2.1,(hS0 v hv).2.2.2.2.2.1,(hS0 v hv).2.2.2.2.2.2.1,(hS0 v hv).2.2.2.2.2.2.2.1⟩) w0 qu2 wayK

open Classical in
/-- **Two-hole feed rules out a weight-≥6 centre/hub:**
    A weight-≥6 centre/hub `(e1, w1, F1)` cannot receive a `B`-odd walk from an external pair `z3`
    (passing through a first hole `q1`) AND be bridged across a second `B`-occupied site `q2` from
    a disjoint `restWeight ≥ 4` group `(e2, T2, x2)`. -/
theorem two_holes_feed_K (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {e1 w1 x1 x1' u1 q2 e2 x2 z3 : V} {F1 T2 S2 S3 : V → Prop}
    (e1r : e1 ≠ r) (e1w : G.adj e1 w1) (w1r : G.adj w1 r)
    (hF1 : ∀ t, F1 t → 2 ≤ B t ∧ G.adj t e1 ∧ t ≠ w1) (Fx1 : F1 x1) (ox1 : B x1 % 2 = 1) (Fx1' : F1 x1')
    (six : 6 ≤ 2 * A e1 + B e1 + 4 * min 1 (A w1) + total G.verts (fun t => if F1 t then A t + B t / 2 else 0))
    -- External pair `z3` walks in `S3` (`B`-odd) to `x1`
    (pz3 : 2 ≤ B z3) (z3x1 : z3 ≠ x1) (z3e1 : z3 ≠ e1) (z3w1 : z3 ≠ w1) (z3F1 : ¬ F1 z3)
    (z3e2 : z3 ≠ e2) (z3x2 : z3 ≠ x2) (z3q2 : z3 ≠ q2) (z3T2 : ¬ T2 z3) (z3S2 : ¬ S2 z3)
    (hS3 : ∀ v, S3 v → B v % 2 = 1 ∧ v ≠ e1 ∧ v ≠ w1 ∧ v ≠ e2 ∧ v ≠ x2 ∧ v ≠ q2 ∧ ¬ T2 v ∧ ¬ S2 v)
    (w3 : Way G S3 x1 z3)
    -- Disjoint `restWeight ≥ 4` group `(e2, T2, x2)` bridges across `q2` to `u1` -> `x1'`
    (e2x2 : G.adj e2 x2) (ax2 : 1 ≤ A x2) (bx2 : 2 ≤ B x2) (bq2 : 1 ≤ B q2) (q2r : q2 ≠ r)
    (x2q2 : x2 ≠ q2) (e2q2 : e2 ≠ q2) (e2e1 : e2 ≠ e1) (e2w1 : e2 ≠ w1) (e2F1 : ¬ F1 e2)
    (x2e1 : x2 ≠ e1) (x2w1 : x2 ≠ w1) (x2F1 : ¬ F1 x2) (q2e1 : q2 ≠ e1) (q2w1 : q2 ≠ w1) (q2F1 : ¬ F1 q2)
    (hT2 : ∀ t, T2 t → 2 ≤ B t ∧ G.adj t e2 ∧ t ≠ x2 ∧ t ≠ q2 ∧ t ≠ e1 ∧ t ≠ w1 ∧ ¬ F1 t)
    (four2 : 4 ≤ 2 * A e2 + B e2 + total G.verts (fun t => if T2 t then A t + B t / 2 else 0))
    (hS2 : ∀ v, S2 v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e2 ∧ ¬ T2 v ∧ v ≠ q2 ∧ v ≠ e1 ∧ v ≠ w1 ∧ ¬ F1 v)
    (w2 : Way G S2 q2 x2) (q2u1 : G.adj q2 u1)
    (wayK : u1 = x1' ∨ (u1 ≠ x1' ∧ 1 ≤ A u1 ∧ u1 ≠ q2 ∧ u1 ≠ e2 ∧ ¬ T2 u1 ∧ u1 ≠ x2 ∧ u1 ≠ e1 ∧ u1 ≠ w1 ∧ ¬ F1 u1 ∧ ¬ S2 u1 ∧
      Way G (fun v => 1 ≤ A v ∧ v ≠ q2 ∧ v ≠ e2 ∧ ¬ T2 v ∧ v ≠ x2 ∧ v ≠ e1 ∧ v ≠ w1 ∧ ¬ F1 v ∧ ¬ S2 v) x1' u1)) : False := by
  obtain ⟨P3,hP3,l1⟩ := odd_walk_in bad br (fun v hv => (hS3 v hv).1) z3x1 pz3 w3
  let B1 : Board V := fun v => if v = z3 then B v - 2 else if v = x1 then B v + 1 else if P3 v then B v - 1 else B v
  have z3r : z3 ≠ r := fun k => by rw [k,br] at pz3; omega
  have x1r : x1 ≠ r := fun k => by rw [k,br] at ox1; omega
  have x1e1 : x1 ≠ e1 := adj_ne (hF1 x1 Fx1).2.1
  have x1e2 : x1 ≠ e2 := fun k => e2F1 (k ▸ Fx1)
  have x1x2 : x1 ≠ x2 := fun k => x2F1 (k ▸ Fx1)
  have x1q2 : x1 ≠ q2 := fun k => q2F1 (k ▸ Fx1)
  have nP3r : ¬ P3 r := fun h => by have := (hS3 r (hP3 r h).1).1; omega
  have nP3e1 : ¬ P3 e1 := fun h => (hS3 e1 (hP3 e1 h).1).2.1 rfl
  have nP3e2 : ¬ P3 e2 := fun h => (hS3 e2 (hP3 e2 h).1).2.2.2.1 rfl
  have nP3x2 : ¬ P3 x2 := fun h => (hS3 x2 (hP3 x2 h).1).2.2.2.2.1 rfl
  have nP3q2 : ¬ P3 q2 := fun h => (hS3 q2 (hP3 q2 h).1).2.2.2.2.2.1 rfl
  have b1r : B1 r = 0 := by dsimp only [B1]; rw [if_neg z3r.symm,if_neg x1r.symm,if_neg nP3r,br]
  have b1e1 : B1 e1 = B e1 := by dsimp only [B1]; rw [if_neg z3e1.symm,if_neg x1e1.symm,if_neg nP3e1]
  have b1e2 : B1 e2 = B e2 := by dsimp only [B1]; rw [if_neg z3e2.symm,if_neg x1e2.symm,if_neg nP3e2]
  have b1x2 : B1 x2 = B x2 := by dsimp only [B1]; rw [if_neg z3x2.symm,if_neg x1x2.symm,if_neg nP3x2]
  have b1q2 : B1 q2 = B q2 := by dsimp only [B1]; rw [if_neg z3q2.symm,if_neg x1q2.symm,if_neg nP3q2]
  have b1T2 : ∀ t, T2 t → B1 t = B t := fun t ht => by
    have tz3 : t ≠ z3 := fun k => z3T2 (k ▸ ht)
    have tx1 : t ≠ x1 := fun k => (hT2 t ht).2.2.2.2.2.2 (k ▸ Fx1)
    have nPt : ¬ P3 t := fun h => (hS3 t (hP3 t h).1).2.2.2.2.2.2.1 ht
    dsimp only [B1]; rw [if_neg tz3,if_neg tx1,if_neg nPt]
  have b1S2 : ∀ v, S2 v → B1 v = B v := fun v hv => by
    have vz3 : v ≠ z3 := fun k => z3S2 (k ▸ hv)
    have vx1 : v ≠ x1 := fun k => (hS2 v hv).2.2.2.2.2.2.2 (k ▸ Fx1)
    have nPv : ¬ P3 v := fun h => (hS3 v (hP3 v h).1).2.2.2.2.2.2.2 hv
    dsimp only [B1]; rw [if_neg vz3,if_neg vx1,if_neg nPv]
  have b1F1 : ∀ t, F1 t → 2 ≤ B1 t ∧ B t / 2 + (if t = x1 then 1 else 0) ≤ B1 t / 2 := fun t ht => by
    have tz3 : t ≠ z3 := fun k => z3F1 (k ▸ ht)
    have bt := (hF1 t ht).1
    dsimp only [B1]; rw [if_neg tz3]
    by_cases tx : t = x1
    · subst tx; rw [if_pos rfl,if_pos rfl]; omega
    · rw [if_neg tx,if_neg tx]
      by_cases pt : P3 t
      · have ot := (hS3 t (hP3 t pt).1).1; rw [if_pos pt]; omega
      · rw [if_neg pt]; omega
  have hseven : 7 ≤ 2 * A e1 + B1 e1 + 4 * min 1 (A w1) + total G.verts (fun t => if F1 t then A t + B1 t / 2 else 0) := by
    have hle : total G.verts (fun t => (if F1 t then A t + B t / 2 else 0) + if t = x1 then 1 else 0) ≤
        total G.verts (fun t => if F1 t then A t + B1 t / 2 else 0) := total_le_total fun t _ => by
      by_cases h : F1 t
      · have hb := (b1F1 t h).2; rw [if_pos h,if_pos h]
        by_cases tx : t = x1 <;> simp [tx] at hb ⊢ <;> omega
      · have tx : t ≠ x1 := fun k => h (k ▸ Fx1)
        rw [if_neg h,if_neg tx]; exact Nat.zero_le _
    rw [total_add,total_ite_eq G.nodup (G.complete x1) 1] at hle
    omega
  have hfour2 : 4 ≤ 2 * A e2 + B1 e2 + total G.verts (fun t => if T2 t then A t + B1 t / 2 else 0) := by
    have eqT : total G.verts (fun t => if T2 t then A t + B1 t / 2 else 0) =
        total G.verts (fun t => if T2 t then A t + B t / 2 else 0) := total_congr fun t _ => by
      by_cases h : T2 t
      · rw [if_pos h,if_pos h,b1T2 t h]
      · rw [if_neg h,if_neg h]
    rw [b1e2,eqT]; exact four2
  exact hole_bridge_stage2 (B1:=B1) l1 b1r e1r e1w w1r
    (fun t h => ⟨(b1F1 t h).1,(hF1 t h).2.1,(hF1 t h).2.2⟩) Fx1' hseven
    e2x2 ax2 (by omega) (by omega) q2r x2q2 e2q2 e2e1 e2w1 e2F1 x2e1 x2w1 x2F1 q2e1 q2w1 q2F1
    (fun t h => ⟨by rw [b1T2 t h]; exact (hT2 t h).1,(hT2 t h).2.1,(hT2 t h).2.2.1,(hT2 t h).2.2.2.1,
      (hT2 t h).2.2.2.2.1,(hT2 t h).2.2.2.2.2.1,(hT2 t h).2.2.2.2.2.2⟩)
    hfour2 (fun v hv => ⟨(hS2 v hv).1,by rw [b1S2 v hv]; exact (hS2 v hv).2.1,(hS2 v hv).2.2.1,(hS2 v hv).2.2.2.1,
      (hS2 v hv).2.2.2.2.1,(hS2 v hv).2.2.2.2.2.1,(hS2 v hv).2.2.2.2.2.2.1,(hS2 v hv).2.2.2.2.2.2.2⟩) w2 q2u1 wayK

open Classical in
/-- **No site `q` (hole, void, or C-site!) can be touched by THREE pairwise disjoint rich groups:**
    `G1` and `G3` (`restWeight ≥ 4`) each push `(1, 1)` onto `q`, making `A q ≥ 2, B q ≥ 2`,
    and `q` pushes `(1, 1)` along `S2` into an odd pair `x2 ∈ F2` of weight-≥6 group `G2` (`6 + 2 = 8 > 7`). -/
theorem three_groups_one_site (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {q e1 x1 e3 x3 e2 w2 x2 : V} {T1 S1 T3 S3 F2 S2 : V → Prop}
    (qr : q ≠ r)
    -- Group 1 (`restWeight ≥ 4`) -> `q`
    (e1x1 : G.adj e1 x1) (ax1 : 1 ≤ A x1) (bx1 : 2 ≤ B x1) (x1q : x1 ≠ q) (e1q : e1 ≠ q)
    (hT1 : ∀ t, T1 t → 2 ≤ B t ∧ G.adj t e1 ∧ t ≠ x1 ∧ t ≠ q ∧ t ≠ e3 ∧ t ≠ x3 ∧ ¬ T3 t ∧ ¬ S3 t ∧ t ≠ e2 ∧ t ≠ w2 ∧ ¬ F2 t ∧ ¬ S2 t)
    (four1 : 4 ≤ 2 * A e1 + B e1 + total G.verts (fun t => if T1 t then A t + B t / 2 else 0))
    (hS1 : ∀ v, S1 v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e1 ∧ ¬ T1 v ∧ v ≠ q ∧ v ≠ e3 ∧ v ≠ x3 ∧ ¬ T3 v ∧ ¬ S3 v ∧ v ≠ e2 ∧ v ≠ w2 ∧ ¬ F2 v ∧ ¬ S2 v)
    (w1 : Way G S1 q x1)
    -- Group 3 (`restWeight ≥ 4`, disjoint from Group 1) -> `q`
    (e3x3 : G.adj e3 x3) (ax3 : 1 ≤ A x3) (bx3 : 2 ≤ B x3) (x3q : x3 ≠ q) (e3q : e3 ≠ q)
    (e3e1 : e3 ≠ e1) (e3x1 : e3 ≠ x1) (x3e1 : x3 ≠ e1) (x3x1 : x3 ≠ x1)
    (hT3 : ∀ t, T3 t → 2 ≤ B t ∧ G.adj t e3 ∧ t ≠ x3 ∧ t ≠ q ∧ t ≠ e1 ∧ t ≠ x1 ∧ t ≠ e2 ∧ t ≠ w2 ∧ ¬ F2 t ∧ ¬ S2 t)
    (four3 : 4 ≤ 2 * A e3 + B e3 + total G.verts (fun t => if T3 t then A t + B t / 2 else 0))
    (hS3 : ∀ v, S3 v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e3 ∧ ¬ T3 v ∧ v ≠ q ∧ v ≠ e1 ∧ v ≠ x1 ∧ v ≠ e2 ∧ v ≠ w2 ∧ ¬ F2 v ∧ ¬ S2 v)
    (w3 : Way G S3 q x3)
    -- Group 2 (weight ≥ 6, disjoint from Groups 1 & 3) <- `q`
    (e2r : e2 ≠ r) (e2w : G.adj e2 w2) (w2r : G.adj w2 r)
    (e2e1 : e2 ≠ e1) (e2x1 : e2 ≠ x1) (e2e3 : e2 ≠ e3) (e2x3 : e2 ≠ x3) (e2q : e2 ≠ q)
    (w2e1 : w2 ≠ e1) (w2x1 : w2 ≠ x1) (w2e3 : w2 ≠ e3) (w2x3 : w2 ≠ x3) (w2q : w2 ≠ q)
    (hF2 : ∀ t, F2 t → 2 ≤ B t ∧ G.adj t e2 ∧ t ≠ w2 ∧ t ≠ e1 ∧ t ≠ x1 ∧ t ≠ e3 ∧ t ≠ x3 ∧ t ≠ q)
    (Fx2 : F2 x2) (ox2 : B x2 % 2 = 1)
    (six2 : 6 ≤ 2 * A e2 + B e2 + 4 * min 1 (A w2) + total G.verts (fun t => if F2 t then A t + B t / 2 else 0))
    (hS2 : ∀ v, S2 v → 1 ≤ A v ∧ 1 ≤ B v ∧ v ≠ e1 ∧ v ≠ x1 ∧ v ≠ e3 ∧ v ≠ x3 ∧ v ≠ q ∧ v ≠ e2 ∧ v ≠ w2 ∧ ¬ F2 v)
    (way2 : Way G S2 x2 q) : False := by
  -- Stage 1: Group 1 pushes `(1, 1)` onto `q`
  have x1e1 : x1 ≠ e1 := (adj_ne e1x1).symm
  have nT1x1 : ¬ T1 x1 := fun h => (hT1 x1 h).2.2.1 rfl
  have c1 := cross_loss bad e1x1 (T:=T1) (fun t h => ⟨(hT1 t h).1,(hT1 t h).2.1,(hT1 t h).2.2.1⟩) four1
  let A1 : Board V := fun v => (if v = e1 ∨ T1 v then 0 else A v) + if v = x1 then 1 else 0
  let B1 : Board V := fun v => if v = e1 ∨ T1 v then 0 else B v
  have ax1_2 : 2 ≤ A1 x1 := by dsimp only [A1]; rw [if_neg (fun h => h.elim x1e1 nT1x1),if_pos rfl]; omega
  have bx1_2 : 2 ≤ B1 x1 := by dsimp only [B1]; rw [if_neg (fun h => h.elim x1e1 nT1x1)]; exact bx1
  obtain ⟨P1,Q1,hP1,nP1q,hQ1,nQ1q,l1⟩ := double_push_to_hole (A:=A1) (B:=B1) c1 x1q ax1_2 bx1_2 (S:=S1) (fun v hv => by
    have s := hS1 v hv; have nv : ¬ (v = e1 ∨ T1 v) := fun h => h.elim s.2.2.1 s.2.2.2.1
    exact ⟨by dsimp only [A1]; rw [if_neg nv]; omega,by dsimp only [B1]; rw [if_neg nv]; exact s.2.1,s.2.2.2.2.1⟩) w1
  let A2 : Board V := fun v => (if P1 v then 0 else A1 v) + if v = q then 1 else 0
  let B2 : Board V := fun v => (if Q1 v then 0 else B1 v) + if v = q then 1 else 0
  have off1 : ∀ v, v ≠ e1 → ¬ T1 v → v ≠ x1 → ¬ S1 v → A2 v = A v + (if v = q then 1 else 0) ∧ B2 v = B v + (if v = q then 1 else 0) :=
    fun v ve1 nTv vx1 nSv => by
      have nPv : ¬ P1 v := fun h => (hP1 v h).elim vx1 nSv
      have nQv : ¬ Q1 v := fun h => (hQ1 v h).elim vx1 nSv
      have nv : ¬ (v = e1 ∨ T1 v) := fun h => h.elim ve1 nTv
      exact ⟨by dsimp only [A2,A1]; rw [if_neg nPv,if_neg nv,if_neg vx1]; omega,
        by dsimp only [B2,B1]; rw [if_neg nQv,if_neg nv]⟩
  have h1q : 1 ≤ A2 q ∧ 1 ≤ B2 q := by dsimp only [A2,B2]; rw [if_pos rfl]; omega
  have h2e3 : A2 e3 = A e3 ∧ B2 e3 = B e3 := by
    have h := off1 e3 e3e1 (fun k => (hT1 e3 k).2.2.2.2.1 rfl) e3x1 (fun k => (hS1 e3 k).2.2.2.2.2.1 rfl)
    rw [if_neg e3q] at h; omega
  have h2x3 : A2 x3 = A x3 ∧ B2 x3 = B x3 := by
    have h := off1 x3 x3e1 (fun k => (hT1 x3 k).2.2.2.2.2.1 rfl) x3x1 (fun k => (hS1 x3 k).2.2.2.2.2.2.1 rfl)
    rw [if_neg x3q] at h; omega
  have h2T3 : ∀ t, T3 t → A2 t = A t ∧ B2 t = B t := fun t ht => by
    have y := hT3 t ht
    have h := off1 t y.2.2.2.2.1 (fun k => (hT1 t k).2.2.2.2.2.2.1 ht) y.2.2.2.2.2.1 (fun k => (hS1 t k).2.2.2.2.2.2.2.1 ht)
    rw [if_neg y.2.2.2.1] at h; omega
  have h2S3 : ∀ v, S3 v → A2 v = A v ∧ B2 v = B v := fun v hv => by
    have s := hS3 v hv
    have h := off1 v s.2.2.2.2.2.1 (fun k => (hT1 v k).2.2.2.2.2.2.2.1 hv) s.2.2.2.2.2.2.1 (fun k => (hS1 v k).2.2.2.2.2.2.2.2.1 hv)
    rw [if_neg s.2.2.2.2.1] at h; omega
  -- Stage 2: Group 3 pushes a second `(1, 1)` onto `q`, giving `2 ≤ A4 q ∧ 2 ≤ B4 q`
  have x3e3 : x3 ≠ e3 := (adj_ne e3x3).symm
  have nT3x3 : ¬ T3 x3 := fun h => (hT3 x3 h).2.2.1 rfl
  have nT3q : ¬ T3 q := fun h => (hT3 q h).2.2.2.1 rfl
  have hfour3 : 4 ≤ 2 * A2 e3 + B2 e3 + total G.verts (fun t => if T3 t then A2 t + B2 t / 2 else 0) := by
    have eqT : total G.verts (fun t => if T3 t then A2 t + B2 t / 2 else 0) =
        total G.verts (fun t => if T3 t then A t + B t / 2 else 0) := total_congr fun t _ => by
      by_cases h : T3 t
      · rw [if_pos h,if_pos h,(h2T3 t h).1,(h2T3 t h).2]
      · rw [if_neg h,if_neg h]
    rw [h2e3.1,h2e3.2,eqT]; exact four3
  have c3 := cross_loss (A:=A2) (B:=B2) l1 e3x3 (T:=T3) (fun t h => ⟨by rw [(h2T3 t h).2]; exact (hT3 t h).1,(hT3 t h).2.1,(hT3 t h).2.2.1⟩) hfour3
  let A3 : Board V := fun v => (if v = e3 ∨ T3 v then 0 else A2 v) + if v = x3 then 1 else 0
  let B3 : Board V := fun v => if v = e3 ∨ T3 v then 0 else B2 v
  have ax3_2 : 2 ≤ A3 x3 := by dsimp only [A3]; rw [if_neg (fun h => h.elim x3e3 nT3x3),if_pos rfl,h2x3.1]; omega
  have bx3_2 : 2 ≤ B3 x3 := by dsimp only [B3]; rw [if_neg (fun h => h.elim x3e3 nT3x3),h2x3.2]; exact bx3
  obtain ⟨P3,Q3,hP3,nP3q,hQ3,nQ3q,l3⟩ := double_push_to_hole (A:=A3) (B:=B3) c3 x3q ax3_2 bx3_2 (S:=S3) (fun v hv => by
    have s := hS3 v hv; have nv : ¬ (v = e3 ∨ T3 v) := fun h => h.elim s.2.2.1 s.2.2.2.1
    exact ⟨by dsimp only [A3]; rw [if_neg nv,(h2S3 v hv).1]; omega,by dsimp only [B3]; rw [if_neg nv,(h2S3 v hv).2]; exact s.2.1,s.2.2.2.2.1⟩) w3
  let A4 : Board V := fun v => (if P3 v then 0 else A3 v) + if v = q then 1 else 0
  let B4 : Board V := fun v => (if Q3 v then 0 else B3 v) + if v = q then 1 else 0
  have off2 : ∀ v, v ≠ e1 → ¬ T1 v → v ≠ x1 → ¬ S1 v → v ≠ e3 → ¬ T3 v → v ≠ x3 → ¬ S3 v → v ≠ q →
      A4 v = A v ∧ B4 v = B v := fun v ve1 nT1v vx1 nS1v ve3 nT3v vx3 nS3v vq => by
    have nP3v : ¬ P3 v := fun h => (hP3 v h).elim vx3 nS3v
    have nQ3v : ¬ Q3 v := fun h => (hQ3 v h).elim vx3 nS3v
    have nv3 : ¬ (v = e3 ∨ T3 v) := fun h => h.elim ve3 nT3v
    have h1 := off1 v ve1 nT1v vx1 nS1v
    rw [if_neg vq] at h1
    exact ⟨by dsimp only [A4,A3]; rw [if_neg nP3v,if_neg nv3,if_neg vx3,if_neg vq]; omega,
      by dsimp only [B4,B3]; rw [if_neg nQ3v,if_neg nv3,if_neg vq]; omega⟩
  have aq2 : 2 ≤ A4 q := by
    have nq3 : ¬ (q = e3 ∨ T3 q) := fun h => h.elim e3q.symm nT3q
    dsimp only [A4,A3]; rw [if_neg nP3q,if_neg nq3,if_pos rfl]; omega
  have bq2 : 2 ≤ B4 q := by
    have nq3 : ¬ (q = e3 ∨ T3 q) := fun h => h.elim e3q.symm nT3q
    dsimp only [B4,B3]; rw [if_neg nQ3q,if_neg nq3,if_pos rfl]; omega
  -- Stage 3: `q` double-pushes `(1, 1)` along `S2` onto odd pair `x2 ∈ F2` (`6 + 2 = 8 > 7`)
  have qx2 : q ≠ x2 := (hF2 x2 Fx2).2.2.2.2.2.2.2.symm
  have x2r : x2 ≠ r := fun k => by have := (hF2 x2 Fx2).1; rw [k,br] at this; omega
  obtain ⟨P2,Q2,hP2,nP2x2,hQ2,nQ2x2,l5⟩ := double_push_to_hole (A:=A4) (B:=B4) l3 qx2 aq2 bq2 (S:=S2) (fun v hv => by
    have s := hS2 v hv
    have ho := off2 v s.2.2.1 (fun k => (hT1 v k).2.2.2.2.2.2.2.2.2.2.2 hv) s.2.2.2.1 (fun k => (hS1 v k).2.2.2.2.2.2.2.2.2.2.2.2 hv)
      s.2.2.2.2.1 (fun k => (hT3 v k).2.2.2.2.2.2.2.2.2 hv) s.2.2.2.2.2.1 (fun k => (hS3 v k).2.2.2.2.2.2.2.2.2.2 hv) s.2.2.2.2.2.2.1
    exact ⟨by omega,by omega,fun k => s.2.2.2.2.2.2.2.2.2 (k ▸ Fx2)⟩) way2
  let A5 : Board V := fun v => (if P2 v then 0 else A4 v) + if v = x2 then 1 else 0
  let B5 : Board V := fun v => (if Q2 v then 0 else B4 v) + if v = x2 then 1 else 0
  have l5' : ¬ Solves (Cart G K2Graph) (two A5 B5) (r,0) := l5
  have b5r : B5 r = 0 := by
    by_cases h1 : Q2 r <;> by_cases h2 : Q3 r <;> by_cases h3 : r = e3 ∨ T3 r <;>
      by_cases h4 : Q1 r <;> by_cases h5 : r = e1 ∨ T1 r <;>
      simp [B5,B4,B3,B2,B1,x2r.symm,qr.symm,h1,h2,h3,h4,h5,br]
  have law := load_law l5' b5r e2r e2w w2r
  have x2e2 : e2 ≠ x2 := (adj_ne (hF2 x2 Fx2).2.1).symm
  have x2w2 : w2 ≠ x2 := (hF2 x2 Fx2).2.2.1.symm
  have nP2e2 : ¬ P2 e2 := fun h => (hP2 e2 h).elim e2q fun s => (hS2 e2 s).2.2.2.2.2.2.2.1 rfl
  have nQ2e2 : ¬ Q2 e2 := fun h => (hQ2 e2 h).elim e2q fun s => (hS2 e2 s).2.2.2.2.2.2.2.1 rfl
  have nP2w2 : ¬ P2 w2 := fun h => (hP2 w2 h).elim w2q fun s => (hS2 w2 s).2.2.2.2.2.2.2.2.1 rfl
  have ho_e2 := off2 e2 e2e1 (fun k => (hT1 e2 k).2.2.2.2.2.2.2.2.1 rfl) e2x1 (fun k => (hS1 e2 k).2.2.2.2.2.2.2.2.2.1 rfl)
    e2e3 (fun k => (hT3 e2 k).2.2.2.2.2.2.1 rfl) e2x3 (fun k => (hS3 e2 k).2.2.2.2.2.2.2.1 rfl) e2q
  have ho_w2 := off2 w2 w2e1 (fun k => (hT1 w2 k).2.2.2.2.2.2.2.2.2.1 rfl) w2x1 (fun k => (hS1 w2 k).2.2.2.2.2.2.2.2.2.2.1 rfl)
    w2e3 (fun k => (hT3 w2 k).2.2.2.2.2.2.2.1 rfl) w2x3 (fun k => (hS3 w2 k).2.2.2.2.2.2.2.2.1 rfl) w2q
  have hAe2 : A5 e2 = A e2 := by dsimp only [A5]; rw [if_neg nP2e2,if_neg x2e2,ho_e2.1]; omega
  have hBe2 : B5 e2 = B e2 := by dsimp only [B5]; rw [if_neg nQ2e2,if_neg x2e2,ho_e2.2]; omega
  have hAw2 : A5 w2 = A w2 := by dsimp only [A5]; rw [if_neg nP2w2,if_neg x2w2,ho_w2.1]; omega
  have sum : total G.verts (fun t => (if F2 t then A t + B t / 2 else 0) + if t = x2 then 2 else 0) ≤ nearby G A5 B5 e2 w2 :=
    total_le_total fun t _ => by
      by_cases h : F2 t
      · have y := hF2 t h
        have ho := off2 t y.2.2.2.1 (fun k => (hT1 t k).2.2.2.2.2.2.2.2.2.2.1 h) y.2.2.2.2.1 (fun k => (hS1 t k).2.2.2.2.2.2.2.2.2.2.2.1 h)
          y.2.2.2.2.2.1 (fun k => (hT3 t k).2.2.2.2.2.2.2.2.1 h) y.2.2.2.2.2.2.1 (fun k => (hS3 t k).2.2.2.2.2.2.2.2.2.1 h) y.2.2.2.2.2.2.2
        have nPt : ¬ P2 t := fun k => (hP2 t k).elim y.2.2.2.2.2.2.2 fun s => (hS2 t s).2.2.2.2.2.2.2.2.2 h
        have nQt : ¬ Q2 t := fun k => (hQ2 t k).elim y.2.2.2.2.2.2.2 fun s => (hS2 t s).2.2.2.2.2.2.2.2.2 h
        have hAt : A5 t = A t + if t = x2 then 1 else 0 := by dsimp only [A5]; rw [if_neg nPt,ho.1]
        have hBt : B5 t = B t + if t = x2 then 1 else 0 := by dsimp only [B5]; rw [if_neg nQt,ho.2]
        by_cases tx : t = x2
        · subst tx; rw [if_pos h,if_pos rfl,if_pos (show 2 ≤ B5 t ∧ G.adj t e2 ∧ t ≠ w2 from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt,if_pos rfl]; omega
        · rw [if_pos h,if_neg tx,if_pos (show 2 ≤ B5 t ∧ G.adj t e2 ∧ t ≠ w2 from ⟨by omega,y.2.1,y.2.2.1⟩),hAt,hBt,if_neg tx]; omega
      · have tx : t ≠ x2 := fun k => h (k ▸ Fx2)
        rw [if_neg h,if_neg tx]; exact Nat.zero_le _
  rw [total_add,total_ite_eq G.nodup (G.complete x2) 2] at sum
  omega

open Classical in
/-- **No two disjoint `B`-odd ways from pairs `x1, x2` to `B`-odd neighbors `q1, q2 ∼ r`.**
    Stage 1 walks `x1` along `S1` to `q1 ∼ r` and hops `q1 → r`, placing `1 ≤ B' r` without modifying
    `{x2, q2} ∪ S2`; Stage 2 kills `x2` along `S2` to `q2 ∼ r` via `no_hole_way_with_root_B`. -/
theorem two_disjoint_odd_to_r_absurd (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0)
    {x1 q1 x2 q2 : V} {S1 S2 : V → Prop}
    (x1q1 : x1 ≠ q1) (p1 : 2 ≤ B x1) (q1r : G.adj q1 r) (oq1 : B q1 % 2 = 1)
    (hS1 : ∀ v, S1 v → B v % 2 = 1 ∧ v ≠ x2 ∧ v ≠ q2 ∧ ¬ S2 v) (w1 : Way G S1 q1 x1)
    (x2q2 : x2 ≠ q2) (p2 : 2 ≤ B x2) (q2r : G.adj q2 r) (oq2 : B q2 % 2 = 1)
    (n_x2_x1 : x2 ≠ x1) (n_x2_q1 : x2 ≠ q1) (n_q2_x1 : q2 ≠ x1) (n_q2_q1 : q2 ≠ q1)
    (hS2 : ∀ v, S2 v → B v % 2 = 1 ∧ v ≠ x1 ∧ v ≠ q1) (w2 : Way G S2 q2 x2) : False := by
  obtain ⟨P1,hP1,l1⟩ := odd_walk_in bad br (fun v hv => (hS1 v hv).1) x1q1 p1 w1
  let B1 : Board V := fun v => if v = x1 then B v - 2 else if v = q1 then B v + 1 else if P1 v then B v - 1 else B v
  have b1q1 : 2 ≤ B1 q1 := by dsimp only [B1]; rw [if_neg x1q1.symm,if_pos rfl]; omega
  have l2 : ¬ Solves (Cart G K2Graph) (two A (hop B1 q1 r)) (r,0) := fun h => l1 (hop1 q1r b1q1 h)
  have q1r' : q1 ≠ r := adj_ne q1r
  have br1 : 1 ≤ hop B1 q1 r r := by simp only [hop,if_neg q1r'.symm,if_true]; omega
  have x2r : x2 ≠ r := fun k => by rw [k,br] at p2; omega
  have q2r' : q2 ≠ r := adj_ne q2r
  have eq_off : ∀ v, v ≠ x1 → v ≠ q1 → v ≠ r → ¬ P1 v → hop B1 q1 r v = B v := fun v vx1 vq1 vr nPv => by
    simp only [hop,if_neg vq1,if_neg vr,B1,if_neg vx1,if_neg nPv]
  have hBx2 : hop B1 q1 r x2 = B x2 := eq_off x2 n_x2_x1 n_x2_q1 x2r (fun h => (hS1 x2 (hP1 x2 h).1).2.1 rfl)
  have hBq2 : hop B1 q1 r q2 = B q2 := eq_off q2 n_q2_x1 n_q2_q1 q2r' (fun h => (hS1 q2 (hP1 q2 h).1).2.2.1 rfl)
  refine no_hole_way_with_root_B l2 br1 (S:=S2) (fun v hv => ?_) x2r x2q2 (by rw [hBx2]; exact p2) q2r (by rw [hBq2]; exact oq2) w2
  have vr : v ≠ r := fun k => by have := (hS2 v hv).1; rw [k,br] at this; omega
  have nPv : ¬ P1 v := fun h => (hS1 v (hP1 v h).1).2.2.2 hv
  rw [eq_off v (hS2 v hv).2.1 (hS2 v hv).2.2 vr nPv]
  exact ⟨(hS2 v hv).1,vr⟩

/-! ## 4. Universal Closure Theorems for Target 3 -/

open Classical in
/-- Helper: reindexing a `total` over `I` by an involution `partner : V → V` on `I`. -/
private theorem total_involution {I : V → Prop} (partner : V → V) (f : V → Nat)
    (h_in : ∀ i, I i → I (partner i)) (h_inv : ∀ i, I i → partner (partner i) = i) :
    total G.verts (fun i => if I i then f (partner i) else 0) =
    total G.verts (fun i => if I i then f i else 0) := by
  have sw := total_swap G.verts G.verts (fun i j => if I i ∧ j = partner i then f j else 0)
  have lhs : total G.verts (fun i => total G.verts (fun j => if I i ∧ j = partner i then f j else 0)) =
      total G.verts (fun i => if I i then f (partner i) else 0) := total_congr fun i _ => by
    by_cases hi : I i
    · rw [if_pos hi]
      have eq : (fun j => if I i ∧ j = partner i then f j else 0) = fun j => if j = partner i then f (partner i) else 0 := by
        funext j; by_cases q : j = partner i <;> simp [hi,q]
      rw [eq,total_ite_eq G.nodup (G.complete (partner i))]
    · rw [if_neg hi]; exact total_zero_of_all_zero fun j _ => if_neg fun q => hi q.1
  have rhs : total G.verts (fun j => total G.verts (fun i => if I i ∧ j = partner i then f j else 0)) =
      total G.verts (fun j => if I j then f j else 0) := total_congr fun j _ => by
    by_cases hj : I j
    · rw [if_pos hj]
      have eq : (fun i => if I i ∧ j = partner i then f j else 0) = fun i => if i = partner j then f j else 0 := by
        funext i; by_cases q : i = partner j
        · subst q; rw [if_pos ⟨h_in j hj,(h_inv j hj).symm⟩,if_pos rfl]
        · rw [if_neg (fun h => q (by rw [h.2,h_inv i h.1])),if_neg q]
      rw [eq,total_ite_eq G.nodup (G.complete (partner j))]
    · rw [if_neg hj]; exact total_zero_of_all_zero fun i _ => if_neg fun h => hj (by rw [h.2]; exact h_in i h.1)
  rw [← lhs,sw,rhs]

open Classical in
/-- **Zero-fraction involution double-counting bound.**
    If every defect `h ∈ H` is touched by at most `cap` groups in `I`, and an involution `partner` on `I`
    satisfies `d_pair ≤ deg(i) + deg(partner i)` for all `i ∈ I`, then `d_pair * |I| ≤ 2 * cap * |H|`. -/
theorem defect_charging_bound {I H : V → Prop} {Adj : V → V → Prop} {cap d_pair : Nat}
    (partner : V → V)
    (hcap : ∀ h, H h → sites G (fun i => I i ∧ Adj i h) ≤ cap)
    (h_in : ∀ i, I i → I (partner i)) (h_inv : ∀ i, I i → partner (partner i) = i)
    (h_lb : ∀ i, I i → d_pair ≤ sites G (fun h => H h ∧ Adj i h) + sites G (fun h => H h ∧ Adj (partner i) h)) :
    d_pair * sites G I ≤ 2 * cap * sites G H := by
  let deg : V → Nat := fun i => sites G (fun h => H h ∧ Adj i h)
  have hsum_lb : d_pair * sites G I ≤ total G.verts (fun i => if I i then deg i else 0) +
      total G.verts (fun i => if I i then deg (partner i) else 0) := by
    unfold sites
    rw [← total_scale_left,← total_add]
    refine total_le_total fun i _ => ?_
    by_cases hi : I i
    · rw [if_pos hi,if_pos hi,if_pos hi,Nat.mul_one]; exact h_lb i hi
    · rw [if_neg hi,if_neg hi,if_neg hi]; omega
  rw [total_involution partner deg h_in h_inv] at hsum_lb
  have hswap : total G.verts (fun i => if I i then deg i else 0) =
      total G.verts (fun h => if H h then sites G (fun i => I i ∧ Adj i h) else 0) := by
    have sw := total_swap G.verts G.verts (fun i h => if I i ∧ H h ∧ Adj i h then 1 else 0)
    have l : total G.verts (fun i => if I i then deg i else 0) =
        total G.verts (fun i => total G.verts (fun h => if I i ∧ H h ∧ Adj i h then 1 else 0)) :=
      total_congr fun i _ => by
        by_cases hi : I i
        · rw [if_pos hi]; unfold deg sites; exact total_congr fun h _ => by by_cases q : H h ∧ Adj i h <;> simp [hi,q]
        · rw [if_neg hi]; exact (total_zero_of_all_zero fun h _ => if_neg fun q => hi q.1).symm
    have r_eq : total G.verts (fun h => total G.verts (fun i => if I i ∧ H h ∧ Adj i h then 1 else 0)) =
        total G.verts (fun h => if H h then sites G (fun i => I i ∧ Adj i h) else 0) :=
      total_congr fun h _ => by
        by_cases hh : H h
        · rw [if_pos hh]; unfold sites
          refine total_congr fun i _ => ?_
          by_cases q : I i ∧ Adj i h
          · rw [if_pos ⟨q.1,hh,q.2⟩,if_pos q]
          · rw [if_neg (fun k => q ⟨k.1,k.2.2⟩),if_neg q]
        · rw [if_neg hh]; exact total_zero_of_all_zero fun i _ => if_neg fun q => hh q.2.1
    rw [l,sw,r_eq]
  have hcap_sum : total G.verts (fun h => if H h then sites G (fun i => I i ∧ Adj i h) else 0) ≤ cap * sites G H := by
    unfold sites; rw [← total_scale_left]
    refine total_le_total fun h _ => ?_
    by_cases hh : H h
    · rw [if_pos hh,if_pos hh,Nat.mul_one]; exact hcap h hh
    · rw [if_neg hh,if_neg hh]; omega
  have hassoc : 2 * (cap * sites G H) = 2 * cap * sites G H := (Nat.mul_assoc 2 cap (sites G H)).symm
  omega

open Classical in
/-- **Universal defect-charging closure for all three `(δ, s) ∈ {(0,1), (1,1), (0,2)}` regimes.**
    When `|I| ≥ δ + s + 1`, `|H| ≤ 2 * s`, every defect in `H` is touched by at most 2 groups in `I`
    (cf. `three_groups_one_site`), and an involution `partner` on `I` satisfies
    `2 * (3 - δ) ≤ deg(i) + deg(partner i)`, we get `False` uniformly for all `f ≥ 7`. -/
theorem defect_charging_contradiction {I H : V → Prop} {Adj : V → V → Prop} {δ s : Nat}
    (regime : (δ = 0 ∧ s = 1) ∨ (δ = 1 ∧ s = 1) ∨ (δ = 0 ∧ s = 2))
    (hI : δ + s + 1 ≤ sites G I) (hH : sites G H ≤ 2 * s)
    (partner : V → V)
    (hcap : ∀ h, H h → sites G (fun i => I i ∧ Adj i h) ≤ 2)
    (h_in : ∀ i, I i → I (partner i)) (h_inv : ∀ i, I i → partner (partner i) = i)
    (h_lb : ∀ i, I i → 2 * (3 - δ) ≤ sites G (fun h => H h ∧ Adj i h) + sites G (fun h => H h ∧ Adj (partner i) h)) :
    False := by
  have hb := defect_charging_bound (G:=G) (I:=I) (H:=H) (Adj:=Adj) (cap:=2) (d_pair:=2 * (3 - δ))
    partner hcap h_in h_inv h_lb
  rcases regime with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- On a minimal counterexample without free holes adjacent to `r`, NO neighbor of `r` is `B`-odd. -/
theorem no_odd_root_nbr_of_no_free_hole {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (no_free_r : ∀ u, G.adj u r → B u = 1 → 1 ≤ A u) {u : V} (ur : G.adj u r) : B u % 2 = 0 := by
  have hle := minimal_D1_sum_le_one hd hk below big bad ur
  by_cases h1 : B u = 1
  · have := no_free_r u ur h1; omega
  · omega

open Classical in
/-- **`common_gate` closure for `f ≤ 7` (all `p`, both `s = 1` and `s = 2`) with no free hole at `N(r)`:**
    If `p + evenCount B ≤ n + 6` (automatic for every `f ≤ 7, s ≥ 1`!), no neighbor of `r` is a free hole
    `(0, 1)`, and every `B`-even door `w ∼ r` is protected from `B`-odd walks from `B`-odd pair `x`,
    then `False` (even with arbitrary free holes away from `N(r)`!). -/
theorem seven_pairs_no_free_hole_shut {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (f_le7 : pairSum G B ≤ 7)
    (no_free_r : ∀ u, G.adj u r → B u = 1 → 1 ≤ A u)
    {x : V} (ox : B x % 2 = 1) (px : 2 ≤ B x)
    (hdoor : ∀ w, G.adj w r → B w % 2 = 0 → ¬ Way G (fun v => B v % 2 = 1) w x) : False := by
  have up := (piRooted_spec G c r 1).1
  have br := B_root_zero up big bad
  have gap := gap_pos up bad big
  have ev := evenCount_add_oddCount G B
  have xr : x ≠ r := fun k => by rw [k,br] at ox; omega
  have no_odd_r : ∀ u, G.adj u r → B u % 2 = 0 := fun u hu =>
    no_odd_root_nbr_of_no_free_hole hd hk below big bad no_free_r hu
  let Z : V → Prop := fun v => B v % 2 = 0 ∧ v ≠ r
  have sZ : sites G Z + 1 = evenCount G B := by
    have hdrop := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) (a:=r) (by rw [br])
    rw [sites_evens] at hdrop; dsimp only [Z]; omega
  have no_way_r : ∀ a, B a % 2 = 1 → ¬ Way G (fun v => B v % 2 = 1) r a := fun a oa w => by
    cases w.rev with
    | edge h => have := no_odd_r a (G.symm h); omega
    | step h sv _ => have := no_odd_r _ (G.symm h); omega
  have odd_of_nZr : ∀ v, ¬ Z v ∧ v ≠ r → B v % 2 = 1 := fun v hv => by
    by_cases h : B v % 2 = 0
    · exact (hv.1 ⟨h,hv.2⟩).elim
    · omega
  rcases common_gate up (Z:=Z) (fun h => h.2 rfl) xr (fun h => by omega) (by omega) with w | ⟨z,hz,w1,w2⟩
  · rcases w.meet (P:=fun v => v = r) with w' | ⟨y,rfl,w'⟩
    · exact no_way_r x ox (w'.mono odd_of_nZr)
    · exact no_way_r x ox (w'.mono odd_of_nZr)
  · have w2' : Way G (fun v => B v % 2 = 1) r z := by
      rcases w2.meet (P:=fun v => v = r) with q | ⟨y,rfl,q⟩
      · exact q.mono odd_of_nZr
      · exact q.mono odd_of_nZr
    cases w2'.rev with
    | edge h =>
      rcases w1.meet (P:=fun v => v = r) with q | ⟨y,rfl,q⟩
      · exact hdoor z (G.symm h) hz.1 (q.mono odd_of_nZr)
      · exact no_way_r x ox (q.mono odd_of_nZr)
    | step h sv _ =>
      have := no_odd_r _ (G.symm h); omega

open Classical in
/-- **Universal closure for `W ≥ 7` rich-group configurations across all `(δ, s) ∈ {(0,1), (1,1), (0,2)}`
    and all `f ≥ 7` (arbitrary free holes, solid odd hubs, stacked even centres, and C-site even centres).**
    If `|I| ≥ δ + s + 1` rich groups each admit a two-layer barrier `k i` whose gates lie in `{y i, w i} ∪ O i`
    with pairwise-disjoint `O i ⊆ Hole A B`, `mass A + mass B = 2p`, `pairSum A = 0`, and `|Csite| ≤ 2 * |I|`,
    then `price_gates_sharp` + `exact_hole_budget` yield `False`. -/
theorem rich_weight7_shut {p δ s : Nat} (up : HasRootedUpper G r 1 p)
    (hδ : p = G.order + δ) (hs : oddCount G B + pairSum G B = p + s)
    (regime : (δ = 0 ∧ s = 1) ∨ (δ = 1 ∧ s = 1) ∨ (δ = 0 ∧ s = 2))
    (eqm : mass G A + mass G B = 2 * p) (j0 : pairSum G A = 0)
    {I : V → Prop} (hI : δ + s + 1 ≤ sites G I)
    (hCsite : sites G (Csite A B) ≤ 2 * sites G I)
    (y w x : V → V) (k : V → V → Nat) (O : V → V → Prop)
    (hkr : ∀ i, I i → k i r = 0) (hkx : ∀ i, I i → k i (x i) = 1)
    (hone : ∀ i, I i → ∀ u v, G.adj u v → k i u = 1 → k i v = 1 ∨ k i v = 2)
    (hmid : ∀ i, I i → ∀ u v, G.adj u v → k i u = 2 ∨ k i u = 3 → k i v = 1 ∨ k i v = 2 ∨ k i v = 3 ∨ k i v = 4)
    (hcap : ∀ i, I i → ∀ v, k i v ≤ 4)
    (hgates : ∀ i, I i → ∀ v, (k i v = 2 ∨ k i v = 4) → v = y i ∨ v = w i ∨ O i v)
    (hO_hole : ∀ i, I i → ∀ v, O i v → Hole A B v)
    (hO_disj : ∀ i j v, I i → I j → O i v → O j v → i = j) : False := by
  have hO_lb : ∀ i, I i → 4 - δ ≤ sites G (fun h => Hole A B h ∧ O i h) := fun i hi => by
    have hp := price_gates_sharp up (k i) (hkr i hi) (hkx i hi) (hone i hi) (hmid i hi) (hcap i hi)
    have h1 : sites G (fun v => k i v = 2 ∨ k i v = 4) ≤ sites G (fun v => v = y i ∨ v = w i ∨ O i v) :=
      sites_mono (hgates i hi)
    have h2 : sites G (fun v => v = y i ∨ v = w i ∨ O i v) ≤ sites G (fun v => v = y i) + sites G (fun v => v = w i ∨ O i v) :=
      sites_or _ _
    have h3 : sites G (fun v => v = w i ∨ O i v) ≤ sites G (fun v => v = w i) + sites G (O i) :=
      sites_or _ _
    have h4 : sites G (O i) ≤ sites G (fun h => Hole A B h ∧ O i h) :=
      sites_mono fun v hv => ⟨hO_hole i hi v hv,hv⟩
    rw [sites_eq (y i)] at h2
    rw [sites_eq (w i)] at h3
    omega
  have hcap1 : ∀ h, Hole A B h → sites G (fun i => I i ∧ O i h) ≤ 1 := fun h _ => by
    by_cases ex : ∃ i, I i ∧ O i h
    · obtain ⟨i,hi⟩ := ex
      have hle : sites G (fun j => I j ∧ O j h) ≤ sites G (fun j => j = i) :=
        sites_mono fun j hj => hO_disj j i h hj.1 hi.1 hj.2 hi.2
      rw [sites_eq i] at hle; exact hle
    · have : sites G (fun j => I j ∧ O j h) = 0 := total_zero_of_all_zero fun j _ => if_neg fun q => ex ⟨j,q⟩
      omega
  have hb := defect_charging_bound (G:=G) (I:=I) (H:=Hole A B) (Adj:=O) (cap:=1) (d_pair:=2 * (4 - δ))
    id hcap1 (fun _ h => h) (fun _ _ => rfl) (fun i hi => by dsimp only [id]; have := hO_lb i hi; omega)
  have hbud := exact_hole_budget (G:=G) (A:=A) (B:=B) eqm
  rcases regime with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-! ## Target 3 Architecture & Remaining Integration Notes (for Coordinator Continuation)

    **What is proved above (zero `sorry`, standard axioms only):**
    1. **Shared hubs eliminated completely** (`rich_groups_disjoint`, `rich_groups_disjoint_B`):
       produces disjoint `RE`, `RO`, `Unused`, injective private doors/hubs, exact slack
       `|RE| + |RO| ≥ (δ + s + 1) + |Unused|`, no pair touching any rich door or two rich hubs/centres,
       and no rich hub/centre touching an odd door.
    2. **Odd hubs, `j > 0`, `OneCentre`, & C-site contractions:**
       `unit_to_door_through`, `no_pair_to_weight6_centre`, `no_rich_to_solid_nbr_of_6`,
       `unit_cross_centre_to_door`, `no_touch_centre_any`, `double_push_to_hole`,
       `no_hole_at_r_of_rest4`, `no_hole_at_door_of_rest4`, `no_hole_at_centre_of_rest4`,
       `no_hole_at_r_of_stack`, `no_hole_at_r_of_hub`, `fullLoad_law`, `fullUnit_ge_half_C`,
       `c_site_rich_even_odd3_absurd`, `c_site_rich_odd_odd2_absurd`.
    3. **Multi-group shared-hole & double-root killers:**
       `hole_bridge_and_heavy`, `two_holes_feed_K`, `three_groups_one_site`,
       `two_disjoint_odd_to_r_absurd`.
    4. **Universal closure theorems:**
       - `defect_charging_bound` & `defect_charging_contradiction`: zero-fraction involution double-counting
         closing `(δ, s) ∈ {(0,1), (1,1), (0,2)}` universally for all `f ≥ 7`.
       - `no_odd_root_nbr_of_no_free_hole` & `seven_pairs_no_free_hole_shut`: `common_gate` closure for
         all `f ≤ 7` (both `s = 1` and `s = 2`, any `p`) whenever no neighbor of `r` is a free hole `(0,1)`.
       - `rich_weight7_shut`: universal closure for all `W(y_i) ≥ 7` rich-group configurations across all
         three `(δ, s)` regimes and all `f ≥ 7` (even with up to 2 C-sites per rich group).

    **Remaining wiring to connect into `ExactLeastLeft` (Rich branch):**
    - Instantiate the two-layer barrier `k_i` per rich group `i ∈ RE ∪ RO` (using `unit_to_hub_door` +
      `unit_to_door_through` + `unit_cross_centre_to_door` + `no_solid_odd_way_to_r` + `few_fill_*` for
      `j > 0`, stacks, and `W = 6` bare-pair groups), and handle:
      (a) `f = 7` with a free hole at `N(r)` (at most one `B`-odd way to `N(r)` by `two_disjoint_odd_to_r_absurd`,
          leaving `common_gate` on `Z ∪ {q_r}` or `price_gates_sharp`);
      (b) `W = 6` rich groups sharing holes via `three_groups_one_site` + `two_holes_feed_K` + `hole_bridge_and_heavy`
          into `defect_charging_contradiction`;
      (c) `j > 0` (`pairSum A ≥ 1`) via `fullLoad_law` + `few_fill_A_*` (`SevenFewTools.lean`) and `Unused` C-sites
          paid by the `+ sites G Unused` term in `rich_groups_disjoint_B`. -/

end Seven

#print axioms Seven.few_exact_mass
#print axioms Seven.exact_hole_budget
#print axioms Seven.no_solid_odd_way_to_r
#print axioms Seven.rich_groups_disjoint
#print axioms Seven.rich_groups_disjoint_B
#print axioms Seven.unit_to_door_through
#print axioms Seven.no_pair_to_weight6_centre
#print axioms Seven.no_rich_to_solid_nbr_of_6
#print axioms Seven.unit_cross_centre_to_door
#print axioms Seven.no_touch_centre_any
#print axioms Seven.double_push_to_hole
#print axioms Seven.no_hole_at_r_of_rest4
#print axioms Seven.no_hole_at_door_of_rest4
#print axioms Seven.no_hole_at_centre_of_rest4
#print axioms Seven.no_hole_at_r_of_stack
#print axioms Seven.no_hole_at_r_of_hub
#print axioms Seven.fullUnit_ge_half_C
#print axioms Seven.fullLoad_law
#print axioms Seven.c_site_rich_even_odd3_absurd
#print axioms Seven.c_site_rich_odd_odd2_absurd
#print axioms Seven.hole_bridge_and_heavy
#print axioms Seven.two_holes_feed_K
#print axioms Seven.three_groups_one_site
#print axioms Seven.two_disjoint_odd_to_r_absurd
#print axioms Seven.defect_charging_bound
#print axioms Seven.defect_charging_contradiction
#print axioms Seven.no_odd_root_nbr_of_no_free_hole
#print axioms Seven.seven_pairs_no_free_hole_shut
#print axioms Seven.rich_weight7_shut
