import SevenManyDouble

/-! # Core engine for `LeafSix` and universal reduction of `ManyTight`

    1. `LeafSix`: seven pairs, six even sites counting the root (`p = n`), `Costly`, 2-connected, `Within G r`.
    2. `law_one`: universal 1-layer descent for ALL `pairSum G C ≥ 7` with `evenCount G C + 1 ≤ pairSum G C`,
       reducing all `m ≥ 8` via `SevenRigid.leafSeparate` + `SevenLeafFive.leafFive_proved` to `LeafSix`.
    3. `manyTight_of_leafSix`, `manySharp_of_leafSix`, `leafLast_of_leafSix`, `leafSeven_of_leafSix`,
       `wide_of_leafSix`: `LeafSix` closes `ManyTight` for EVERY `f + j ≥ 7` (all `j ≥ 0`, stacks, holes, C-sites)
       as well as `LeafLast`, `LeafSeven`, and `Wide`.
    4. `Filled.finish5`: smart fill descent stopping at `FillFree` with `pairSum ∈ {5, 6, 7}` OR one step above
       a 4-pair `FillFree` board (`pairSum = 5`, `¬ FillFree`).
    5. `UpN` barrier wrappers (`upN_of_priced`, `upN_barrier`, `upN_two_layers`, `upN_region_open`,
       `upN_common_gate`, `upN_two_pairs`).
    6. `menger_cap` → `Can` / `Delivers G B r 2` bridges:
       `can_of_menger_cap`, `menger_two_doors`, `menger_three_doors`, `menger_hub_door`, `menger_two_hubs`.
    7. `hub_three_win`: two pairs adjacent to an odd hub `h ~ d ~ r` plus a third pair reaching `h` through
       odd sites deliver 1 pebble to `r` inside that region. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-! ## 1. `LeafSix`, universal descent `law_one`, and reductions -/

/-- Intermediate branch predicate (closed via `SevenSparePair.lean` and `SevenSixGoal.lean`). Seven pairs, six even sites counting `r`, `Priced`, `Costly`. -/
def LeafSix : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, pairSum G C = 7 → C r = 0 → Priced G r C → Costly G r C →
      evenCount G C = 6 → ¬ EdgeMaximal (fun H => Delivers H C r 2) G

/-- **Universal 1-layer tight descent (`law_one`).**
    With `LeafSix`, every board `C` with `7 ≤ pairSum G C`, `evenCount G C + 1 ≤ pairSum G C`,
    and `¬ Delivers G C r 2` admits a losing board `L` with `oddCount G C + pairSum G C ≤ mass G L + 1`. -/
theorem law_one (six : LeafSix) (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {C : Board V}
    (f : 7 ≤ pairSum G C) (many : evenCount G C + 1 ≤ pairSum G C) (no : ¬ Delivers G C r 2) :
    ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1 := by
  have main : ∀ m, ∀ (G : Graph V), Connected G → Within G r → IsKConnected G 2 →
      ∀ C : Board V, pairSum G C = m → 7 ≤ m → evenCount G C + 1 ≤ m → ¬ Delivers G C r 2 →
        ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro G c d k C f big many no
      apply Classical.byContradiction
      intro none
      obtain ⟨H, x, sat⟩ := exists_edgeMaximal (fun H => Delivers H C r 2) G no
      have cH := x.connected c
      have dH := x.within d
      have kH := x.kConnected k
      have fH : pairSum H C = m := (x.pairSum C).trans f
      have oH := x.oddCount C
      have nH : H.order = G.order := x.order
      have evG := evenCount_add_oddCount G C
      have evH := evenCount_add_oddCount H C
      have all : Priced H r C := by
        intro L le
        apply Classical.byContradiction
        intro bad
        rw [x.mass L] at le
        exact none ⟨L, fun w => bad (x.solves w), by omega⟩
      have up : HasRootedUpper H r 1 (oddCount H C + pairSum H C - 1) := fun L le => all L (by omega)
      have e := mass_eq_two_pairSum_add_odd H C
      have cost : ∀ W, leBoard W C → Solves H W r → pairSum H C + 2 ≤ mass H W := by
        intro W le win
        have := light up le win sat.1
        omega
      have co : Costly H r C := fun W le win => by have := cost W le win; omega
      have root := costly_root co
      by_cases seven : m = 7
      · by_cases four : evenCount H C ≤ 4
        · exact sat.1 (leaf_high kH dH (by omega) root all co four)
        by_cases five : evenCount H C = 5
        · by_cases ff : FillFree H C
          · refine leafFive_proved V H r cH dH kH C (by omega) root all co five ff ?_ sat
            obtain ⟨A, B, y, w, y', w', a, b, le, cc⟩ := seven_joined kH dH (by omega) root all co ff (by omega) sat.1
            exact ⟨A, B, y, w, y', w', a, b, le, cc, fun off doors =>
              joined_five (by omega) root all ff.1 sat.1 a b le cc off doors⟩
          · exact sat.1 (one_spare kH dH (by omega) root all co (by omega) ff)
        · exact six V H r cH dH kH C (by omega) root all co (by omega) sat
      have less_f : ∀ D : Board V, ¬ Delivers H D r 2 → pairSum H D + 1 = pairSum H C →
          oddCount H D + pairSum H D = oddCount H C + pairSum H C → False := by
        intro D nD a b
        have ev := evenCount_add_oddCount H D
        obtain ⟨L, bad, l⟩ := ih (pairSum H D) (by omega) H cH dH kH D rfl (by omega) (by omega) nD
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
        obtain ⟨E, w, g, o⟩ := fill_one a p (by omega)
        exact less_f E (fails_after w sat.1) g (by omega)
      obtain ⟨lo, hi⟩ := pairs_band cH dH (by omega) all sat.1
      exact leafSeparate V H r cH dH kH C (by omega) root all cost ⟨odd, ff⟩ (pile_shape dH co ⟨odd, ff⟩) lo hi
        (many_full dH all root cost ⟨odd, ff⟩ sat.1 (by omega)) sat
  exact main _ G c d k C rfl f many no

/-- **`LeafSix` closes `ManyTight` universally for all `f + j ≥ 7`.** -/
theorem manyTight_of_leafSix (six : LeafSix) : ManyTight := by
  intro V _ G c r d k _ A B pn m _ s f _ _ sat
  have sh := manyTight_A_shape d k pn m s f sat.1
  have up := (piRooted_spec G c r 1).1
  have no := drop_fails sat.1
  have ev := evenCount_add_oddCount G (addBoard B (halfFloor A))
  obtain ⟨L, bad, l⟩ := law_one six c d k (by omega) (by omega) no
  exact bad (up L (by omega))

theorem manySharp_of_leafSix (six : LeafSix) : ManySharp :=
  manyTight_iff.1 (manyTight_of_leafSix six)

theorem leafLast_of_leafSix (six : LeafSix) : LeafLast := by
  intro V _ G r c d k C seven root all co h j sat
  rcases h with sixE | ⟨fiveE, ff⟩
  · exact six V G r c d k C seven root all co sixE sat
  · exact leafFive_proved V G r c d k C seven root all co fiveE ff (j ff) sat

theorem leafSeven_of_leafSix (six : LeafSix) : LeafSeven :=
  leafJoined_iff_last.2 (leafLast_of_leafSix six) |> leafSeven_iff_joined.2

theorem wide_of_leafSix (six : LeafSix) : Wide :=
  wide_of_lossCore (lossCore_iff_seven.2 (leafSeven_of_leafSix six))

/-! ## 2. Smart fill descent `Filled.finish5` -/

/-- A `Filled` board with `pairSum = 4` and `evenCount = 3` (`evenCount + 1 = pairSum`) is automatically `FillFree`. -/
theorem Filled.fillFree_of_four {C D : Board V} (d : Within G r) (F : Filled G r C D)
    (four : pairSum G D = 4) (ev : evenCount G D = 3) : FillFree G D := by
  apply Classical.byContradiction
  intro nf
  obtain ⟨D', F', e⟩ := F.next nf
  obtain ⟨E, F'', ff, le⟩ := Filled.finish (pairSum G D') D' rfl F'
  obtain ⟨q, H⟩ := F''.shape ff d
  have a := (F''.doors H).1
  have b := even_empty (G := G) F''.root ff.1
  have n := F''.num
  have n0 := F.num
  omega

/-- Run fill moves starting from `pairSum D ≥ 5` (with `evenCount D + 1 = pairSum D`), stopping at
    EITHER a `FillFree` board with `5 ≤ pairSum E ≤ n`, OR a non-`FillFree` 5-pair board `E`
    whose single `Filled.next` step reaches a `FillFree` 4-pair board `D₀`. -/
theorem Filled.finish5 (d : Within G r) {C : Board V} :
    ∀ (n : Nat) (D : Board V), pairSum G D = n → 5 ≤ n → evenCount G D + 1 = n → Filled G r C D →
      (∃ E, Filled G r C E ∧ FillFree G E ∧ 5 ≤ pairSum G E ∧ pairSum G E ≤ n ∧ evenCount G E + 1 = pairSum G E) ∨
      (∃ E D₀, Filled G r C E ∧ pairSum G E = 5 ∧ evenCount G E = 4 ∧ ¬ FillFree G E ∧
        Filled G r C D₀ ∧ FillFree G D₀ ∧ pairSum G D₀ = 4 ∧ evenCount G D₀ = 3 ∧
        ((∃ x, E x % 2 = 0 ∧ 2 ≤ E x ∧ D₀ = fun v => if v = x then E v - 1 else E v) ∨
         ((∀ v, E v = 0 ∨ E v % 2 = 1) ∧ ∃ x y, 2 ≤ E x ∧ G.adj x y ∧ E y = 0 ∧ D₀ = hop E x y)))
  | n, D, hn, h5, hev, F => by
    classical
    by_cases ff : FillFree G D
    · exact .inl ⟨D, F, ff, by omega, Nat.le_of_eq hn, by omega⟩
    · by_cases h6 : 6 ≤ n
      · obtain ⟨D', F', e⟩ := F.next ff
        have nF := F.num; have nF' := F'.num
        have hev' : evenCount G D' + 1 = pairSum G D' := by omega
        rcases Filled.finish5 d (pairSum G D') D' rfl (by omega) hev' F' with
          ⟨E, FE, ffE, h5E, leE, evE⟩ | h
        · exact .inl ⟨E, FE, ffE, h5E, by omega, evE⟩
        · exact .inr h
      · have hn5 : pairSum G D = 5 := by omega
        have hev4 : evenCount G D = 4 := by omega
        by_cases ex : ∃ x, D x % 2 = 0 ∧ 2 ≤ D x
        · obtain ⟨x, ex_ev, ex_2⟩ := ex
          have xr : x ≠ r := fun e => by rw [e, F.root] at ex_2; omega
          let D₀ : Board V := fun v => if v = x then D v - 1 else D v
          have le : leBoard D₀ D := fun v => by dsimp only [D₀]; split <;> omega
          have c := counts (G := G) (D := D) (D' := D₀) (x := x) (y := x)
            (fun v => by
              dsimp only [D₀]
              by_cases e : v = x
              · subst e; simp only [if_true]; omega
              · simp only [if_neg e]; omega)
            (fun v => by
              dsimp only [D₀]
              by_cases e : v = x
              · subst e; simp only [if_true]; rw [if_pos ex_ev, if_neg (by omega)]
              · simp only [if_neg e]; omega)
          have F₀ : Filled G r C D₀ := by
            refine ⟨fun v h => F.pile v (Nat.le_trans h (le v)), fun v h => ?_, ?_,
              fun W l s => F.cost W (fun v => Nat.le_trans (l v) (le v)) s,
              fun h => F.up (delivers_mono (G := G) le h), ?_⟩
            · apply F.zero v
              dsimp only [D₀] at h
              by_cases e : v = x
              · subst e; simp only [if_true] at h; omega
              · simpa only [if_neg e] using h
            · show (if r = x then D r - 1 else D r) = 0; rw [if_neg xr.symm]; exact F.root
            · have := F.num; omega
          have ff₀ : FillFree G D₀ := F₀.fillFree_of_four d (by omega) (by omega)
          exact .inr ⟨D, D₀, F, hn5, hev4, ff, F₀, ff₀, by omega, by omega, .inl ⟨x, ex_ev, ex_2, rfl⟩⟩
        · have odd : ∀ v, D v = 0 ∨ D v % 2 = 1 := fun v => by
            by_cases h : D v % 2 = 0
            · exact .inl (Classical.byContradiction fun hne => ex ⟨v, h, by omega⟩)
            · exact .inr (by omega)
          have fm : ∃ x y, 2 ≤ D x ∧ G.adj x y ∧ D y = 0 := by
            apply Classical.byContradiction; intro no
            exact ff ⟨odd, fun x y a b => (odd y).resolve_left fun z => no ⟨x, y, a, b, z⟩⟩
          obtain ⟨x, y, two, a, z⟩ := fm
          have cx := F.pile x two; have cy := F.zero y z
          have xy : x ≠ y := fun e => by rw [e] at two; omega
          have xr : x ≠ r := fun e => by rw [e, F.root] at two; omega
          have yr : y ≠ r := by
            intro e
            refine F.cheap (W := single x 2) (T := single x 2) (fun v => ?_) (near_two (e ▸ a) (lone x 2))
              (by rw [mass_single]; omega) (fun v => ?_)
            · by_cases h : v = x
              · subst h; simp only [single, if_true]; exact two
              · simp only [single, if_neg h]; omega
            · by_cases h : v = x
              · subst h; simp only [dear, single, if_true]; rw [if_neg (by omega)]; omega
              · simp only [dear, single, if_neg h]; simp
          let D₀ := hop D x y
          have c := counts (G := G) (D := D) (D' := D₀) (x := x) (y := y)
            (fun v => by
              dsimp only [D₀, hop]
              by_cases e : v = x
              · subst e; simp only [if_true]; omega
              · by_cases e' : v = y
                · subst e'; simp only [if_neg e, if_true]; omega
                · simp only [if_neg e, if_neg e']; omega)
            (fun v => by
              dsimp only [D₀, hop]
              by_cases e : v = x
              · subst e; simp only [if_true, if_neg xy]
                have : (D v - 2) % 2 = D v % 2 := by omega
                rw [this]; omega
              · by_cases e' : v = y
                · subst e'; simp only [if_neg e, if_true]; rw [if_pos (by omega), if_neg (by omega)]
                · simp only [if_neg e, if_neg e']; omega)
          have F₀ : Filled G r C D₀ := by
            refine ⟨fun v h => ?_, fun v h => ?_, ?_, fun W l s => ?_, fun h => F.up ?_, ?_⟩
            · dsimp only [D₀, hop] at h
              by_cases e : v = x
              · subst e; exact cx
              · by_cases e' : v = y
                · subst e'; simp only [if_neg e, if_true] at h; omega
                · simp only [if_neg e, if_neg e'] at h; exact F.pile v h
            · dsimp only [D₀, hop] at h
              by_cases e : v = x
              · subst e; simp only [if_true] at h; have := odd v; omega
              · by_cases e' : v = y
                · subst e'; exact cy
                · simp only [if_neg e, if_neg e'] at h; exact F.zero v h
            · dsimp only [D₀, hop]; rw [if_neg xr.symm, if_neg yr.symm]; exact F.root
            · by_cases wy : W y = 0
              · refine F.cost W (fun v => ?_) s
                have := l v; dsimp only [D₀, hop] at this
                by_cases e : v = x
                · subst e; simp only [if_true] at this; omega
                · by_cases e' : v = y
                  · subst e'; omega
                  · simp only [if_neg e, if_neg e'] at this; exact this
              · have wy1 : W y = 1 := by
                  have := l y; dsimp only [D₀, hop] at this; simp only [if_neg xy.symm, if_true] at this; omega
                let W' : Board V := fun v => if v = x then W v + 2 else if v = y then 0 else W v
                have back : hop W' x y = W := by
                  funext v; dsimp only [W', hop]
                  by_cases e : v = x
                  · subst e; simp only [if_true]; omega
                  · by_cases e' : v = y
                    · subst e'; simp only [if_neg e, if_true]; omega
                    · simp only [if_neg e, if_neg e']
                have st : Step G W' W := back ▸ hop_step a (by simp only [W', if_true]; omega)
                have got := F.cost W' (fun v => by
                  have := l v; dsimp only [D₀, hop] at this
                  by_cases e : v = x
                  · subst e; simp only [if_true] at this; simp only [W', if_true]; omega
                  · by_cases e' : v = y
                    · subst e'; simp only [W', if_neg e, if_true]; omega
                    · simp only [if_neg e, if_neg e'] at this; simp only [W', if_neg e, if_neg e']; exact this)
                  (Solves.of_step st s)
                have same : addBoard (dear C W') (single y 2) = addBoard (dear C W) (single x 2) := by
                  funext v
                  by_cases e : v = x
                  · subst e; simp only [addBoard, dear, single, W', if_true, if_neg xy]
                    rw [if_neg (by omega), if_neg (by omega)]
                  · by_cases e' : v = y
                    · subst e'; simp only [addBoard, dear, single, W', if_neg e, if_true]
                      rw [if_neg (by omega), if_pos (by omega)]; omega
                    · simp only [addBoard, dear, single, W', if_neg e, if_neg e']
                have m := congrArg (mass G) same
                rw [mass_add, mass_add, mass_single, mass_single] at m; omega
            · obtain ⟨E, p, q⟩ := h
              exact ⟨E, reach_trans (reach_step (hop_step a two)) p, q⟩
            · have := F.num; omega
          have ff₀ : FillFree G D₀ := F₀.fillFree_of_four d (by omega) (by omega)
          exact .inr ⟨D, D₀, F, hn5, hev4, ff, F₀, ff₀, by omega, by omega, .inr ⟨odd, x, y, two, a, z, rfl⟩⟩
  termination_by n => n
  decreasing_by omega

/-! ## 3. `UpN` (`π(G, r) = n`) barrier wrappers -/

/-- Every board of mass at least `G.order` solves `r`. -/
abbrev UpN (G : Graph V) (r : V) : Prop := HasRootedUpper G r 1 G.order

theorem upN_of_priced {C : Board V} (all : Priced G r C) (h : evenCount G C + 1 = pairSum G C) : UpN G r := by
  intro L hL
  have ev := evenCount_add_oddCount G C
  exact all L (by omega)

open Classical in
/-- General barrier at `π(G, r) = n`: any `U` pairs win against any `Z` (`r ∉ Z`) with `|Z| + 1 ≤ 2 * mass U`. -/
theorem upN_barrier (up : UpN G r) (U : Board V) (Z : V → Prop) (zr : ¬ Z r)
    (few : sites G Z + 1 ≤ 2 * mass G U) :
    Solves G (fun v => (if v = r ∨ Z v then 0 else 1) + 2 * U v) r := by
  refine up _ ?_
  have sZ : sites G (fun v => v = r ∨ Z v) = 1 + sites G Z := by
    rw [sites_drop (G := G) (p := fun v => v = r ∨ Z v) (a := r) (.inl rfl)]
    congr 1
    exact Nat.le_antisymm
      (sites_mono fun v h => h.1.resolve_left h.2)
      (sites_mono fun v h => ⟨.inr h, fun e => zr (e ▸ h)⟩)
  have comp : total G.verts (fun v => if v = r ∨ Z v then 0 else 1) +
      sites G (fun v => v = r ∨ Z v) = G.order := by
    unfold sites
    rw [← total_add]
    refine (total_congr fun v _ => ?_).trans LeafFiveProof.FFFH.total_ones_eq_order
    by_cases h : v = r ∨ Z v <;> simp [h]
  have mU : total G.verts (fun v => 2 * U v) = 2 * mass G U := mass_double U
  unfold mass
  rw [total_add, mU]
  omega

open Classical in
/-- Two pairs on `x` win against `r` and any `≤ 3` non-root empty sites `Z`. -/
theorem upN_two_pairs (up : UpN G r) {Z : V → Prop} (zr : ¬ Z r) (few : sites G Z ≤ 3) (x : V) :
    Solves G (fun v => (if v = r ∨ Z v then 0 else 1) + if v = x then 4 else 0) r := by
  have h := upN_barrier up (single x 2) Z zr (by rw [mass_single]; omega)
  refine Eq.mp (congrArg (fun B => Solves G B r) ?_) h
  funext v; by_cases e : v = x <;> simp [single, e]

open Classical in
/-- Three pairs on `x` win against `r` and any `≤ 5` non-root empty sites `Z`. -/
theorem upN_three_pairs (up : UpN G r) {Z : V → Prop} (zr : ¬ Z r) (few : sites G Z ≤ 5) (x : V) :
    Solves G (fun v => (if v = r ∨ Z v then 0 else 1) + if v = x then 6 else 0) r := by
  have h := upN_barrier up (single x 3) Z zr (by rw [mass_single]; omega)
  refine Eq.mp (congrArg (fun B => Solves G B r) ?_) h
  funext v; by_cases e : v = x <;> simp [single, e]

open Classical in
/-- Split three-pair barrier: `2` pairs on `a`, `1` pair on `b` win against `r` and any `≤ 5` non-root empty sites `Z`. -/
theorem upN_split_three (up : UpN G r) {Z : V → Prop} (zr : ¬ Z r) (few : sites G Z ≤ 5) (a b : V) :
    Solves G (fun v => (if v = r ∨ Z v then 0 else 1) + (if v = a then 4 else 0) + if v = b then 2 else 0) r := by
  have h := upN_barrier up (addBoard (single a 2) (single b 1)) Z zr
    (by rw [mass_add, mass_single, mass_single]; omega)
  refine Eq.mp (congrArg (fun B => Solves G B r) ?_) h
  funext v; simp only [addBoard, single]
  by_cases ha : v = a <;> by_cases hb : v = b
  · rw [if_pos ha, if_pos hb, if_pos ha, if_pos hb]
  · rw [if_pos ha, if_neg hb, if_pos ha, if_neg hb]
  · rw [if_neg ha, if_pos hb, if_neg ha, if_pos hb]
  · rw [if_neg ha, if_neg hb, if_neg ha, if_neg hb]

open Classical in
/-- Two-layer gate count directly from `UpN`: at least 6 gates around any `x`. -/
theorem upN_two_layers (up : UpN G r) (k : V → Nat) (kr : k r = 0) {x : V} (kx : k x = 1)
    (one : ∀ u v, G.adj u v → k u = 1 → k v = 1 ∨ k v = 2)
    (mid : ∀ u v, G.adj u v → k u = 2 ∨ k u = 3 → k v = 1 ∨ k v = 2 ∨ k v = 3 ∨ k v = 4)
    (cap : ∀ v, k v ≤ 4) : 6 ≤ sites G (fun v => k v = 2 ∨ k v = 4) := by
  have h := price_gates_sharp up k kr kx one mid cap
  omega

open Classical in
/-- Open regions directly from `UpN`: if `|H| + |Q| ≤ 5` (`r ∉ R, r ∉ Q, H ⊆ R`), every `x ∈ R \ H` reaches `Q`. -/
theorem upN_region_open (up : UpN G r) {R H Q : V → Prop} {x : V} (hx : R x) (nx : ¬ H x)
    (exit : ∀ u v, R u → G.adj u v → R v ∨ Q v) (hR : ∀ v, H v → R v) (rR : ¬ R r) (rQ : ¬ Q r)
    (few : sites G H + sites G Q ≤ 5) :
    ∃ t q, Comp G (onSet fun v => R v ∧ ¬ H v) x t ∧ G.adj t q ∧ Q q := by
  apply Classical.byContradiction
  intro no
  let P : V → Prop := Comp G (onSet fun v => R v ∧ ¬ H v) x
  have inside : ∀ v, P v → R v ∧ ¬ H v := fun v h =>
    (onSet_pos (S := fun v => R v ∧ ¬ H v)).1 (Comp.right (show Comp G (onSet fun v => R v ∧ ¬ H v) x v from h))
  let k : V → Nat := fun v => if P v then 1 else if H v then 2 else if R v then 3 else if Q v then 4 else 0
  have k1 : ∀ v, k v = 1 ↔ P v := fun v => by
    simp only [k]; split; simp_all; split; simp_all; split; simp_all; split <;> simp_all
  have k24 : ∀ v, k v = 2 ∨ k v = 4 → H v ∨ Q v := fun v => by
    simp only [k]; split; simp; split; simp_all; split; simp; split <;> simp_all
  have kin : ∀ v, k v = 2 ∨ k v = 3 → R v := fun v => by
    simp only [k]; split; simp; split; next h => exact fun _ => hR v h
    split; simp_all; split <;> simp
  have kR : ∀ v, R v ∨ Q v → 1 ≤ k v := fun v h => by
    simp only [k]; split; simp; split; simp; split; simp; split; simp; simp_all
  have cap : ∀ v, k v ≤ 4 := fun v => by
    simp only [k]; split; omega; split; omega; split; omega; split <;> omega
  have kr : k r = 0 := by
    have a : ¬ P r := fun h => rR (inside r h).1
    have b : ¬ H r := fun h => rR (hR r h)
    simp only [k, if_neg a, if_neg b, if_neg rR, if_neg rQ]
  have kx : k x = 1 := (k1 x).2 (Comp.refl (onSet_pos.2 ⟨hx, nx⟩))
  have big := upN_two_layers up k kr kx (fun u v a h => by
    have pu := (k1 u).1 h
    rcases exit u v (inside u pu).1 a with rv | qv
    · by_cases hv : H v
      · right; have : ¬ P v := fun p => (inside v p).2 hv
        simp only [k, if_neg this, if_pos hv]
      · left; exact (k1 v).2 (Comp.trans pu (.step (Comp.right pu) a (.refl (onSet_pos.2 ⟨rv, hv⟩))))
    · exact absurd ⟨u, v, pu, a, qv⟩ no) (fun u v a h => by
    have := kR v (exit u v (kin u h) a); have := cap v; omega) cap
  have small : sites G (fun v => k v = 2 ∨ k v = 4) ≤ sites G H + sites G Q :=
    Nat.le_trans (sites_mono k24) (sites_or H Q)
  omega

/-- Common gate directly from `UpN`: for any `Z` with `r ∉ Z` and `|Z| ≤ 5`, every `x ∉ {r} ∪ Z`
    has a `¬Z`-way to `r` or a `z ∈ Z` with `¬Z`-ways `x → z` and `z → r`. -/
theorem upN_common_gate (up : UpN G r) {Z : V → Prop} (zr : ¬ Z r) {x : V} (xr : x ≠ r) (zx : ¬ Z x)
    (few : sites G Z ≤ 5) :
    Way G (fun v => ¬ Z v) r x ∨ ∃ z, Z z ∧ Way G (fun v => ¬ Z v) z x ∧ Way G (fun v => ¬ Z v) r z :=
  common_gate up zr xr zx (by omega)

/-! ## 4. `menger_cap` → pebbling play bridges -/

open Classical in
/-- Convert ANY `menger_cap` flow `m` into a pebbling reach on `B`, leaving `B v + into G m v` on every sink `v`. -/
theorem can_of_menger_cap {B : Board V} {sup : V → Nat} {Pass Sink : V → Prop} {m : Arcs V}
    (adj : ∀ a b, 0 < m a b → G.adj a b)
    (stop : ∀ u, Sink u → ∀ w, m u w = 0)
    (bal : ∀ v, ¬ Sink v → outOf G m v ≤ sup v + into G m v ∧ (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0))
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Can G B (fun v => if Sink v then B v + into G m v else 0) := by
  refine reach_of_flow (G := G) (C := B) (T := fun v => if Sink v then B v + into G m v else 0) (m := m)
    ⟨adj, fun v => ?_⟩
  by_cases hs : Sink v
  · have ho : outOf G m v = 0 := total_zero_of_all_zero fun w _ => stop v hs w
    simp only [if_pos hs, ho]; omega
  · simp only [if_neg hs]
    obtain ⟨bo, hp, hnp⟩ := bal v hs
    have hb := hB v hs
    by_cases pv : Pass v
    · have := hp pv; simp only [if_pos pv] at hb; omega
    · have := hnp pv; simp only [if_neg pv] at hb; omega

/-- Helper: if `E` holds `a` pebbles on `r`, plus for every `v` in a list of distinct sinks `L`,
    a sink `v` turns `E v` pebbles into `f v (E v)` pebbles on `r`, then `E` delivers `sum` to `r`.
    Simple specialized combinators for the exact sink patterns we use. -/
theorem delivers_of_sink_sum {B : Board V} {S : V → Prop} (Sdec : DecidablePred S) {g : V → Nat}
    (step : ∀ v, S v → Delivers G (single v (B v)) r (g v)) :
    Delivers G B r (total G.verts (fun v => if S v then g v else 0)) := by
  have hsum := delivers_sum_list (G := G) G.verts G.nodup
    (fun v => if S v then single v (B v) else fun _ => 0)
    (fun v => if S v then g v else 0) r (fun v _ => by
      by_cases h : S v
      · simp only [if_pos h]; exact step v h
      · simp only [if_neg h]; exact ⟨fun _ => 0, .refl _, Nat.zero_le _⟩)
  refine dmono (fun u => ?_) hsum
  have hc : total G.verts (fun v => (if S v then single v (B v) else fun _ => 0) u) =
      total G.verts (fun v => if v = u then (if S u then B u else 0) else 0) :=
    total_congr fun v _ => by
      by_cases e : v = u
      · subst e; by_cases hs : S v <;> simp [single, hs]
      · by_cases hs : S v <;> simp [single, hs, Ne.symm e, e]
  rw [hc, total_ite_eq G.nodup (G.complete u)]
  split <;> omega

/-- An odd neighbor `u ~ r` with `B u ≥ 1` and `1` arrival puts `1` pebble on `r` (and `2` with `3` arrivals). -/
theorem odd_door_delivers {u : V} (ur : G.adj u r) (n : Nat) :
    Delivers G (single u n) r (n / 2) :=
  move_one (k := n / 2) ur (dmono (fun v => by by_cases e : v = u <;> simp [single, e] <;> omega) (lone u (2 * (n / 2))))

/-- An odd hub `h ~ d ~ r` with `4` pebbles puts `1` pebble on `r` (`single h 4 → single d 2 → r`). -/
theorem hub_four_delivers {h d : V} (hd : G.adj h d) (dr : G.adj d r) :
    Delivers G (single h 4) r 1 :=
  near_two dr (move_one (k := 2) hd (lone h 4))

open Classical in
/-- **`menger_cap` with two empty doors `d₁ ≠ d₂` (`cap 2` each) and odd neighbors of `r` (`cap 1`), `k = 4`.**
    Either `B` delivers 2 pebbles to `r`, OR there is a cut region `R` outside `Sink` of value `< 4`. -/
theorem menger_two_doors {B : Board V} {sup : V → Nat} {Pass : V → Prop} {d₁ d₂ : V}
    (d₁r : G.adj d₁ r) (d₂r : G.adj d₂ r) (d₁₂ : d₁ ≠ d₂)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = d₁ ∨ v = d₂ ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = d₁ ∨ w = d₂ then 2 else 1) else if Pass w then 1 else 0) else 0) < 4 := by
  let cs : V → Nat := fun w => if w = d₁ ∨ w = d₂ then 2 else 1
  rcases menger_cap (G := G) sup cs Pass Sink 4 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have hdel : Delivers G E r (total G.verts (fun v => if Sink v then
        (if v = d₁ ∨ v = d₂ then (into G m v) / 2 else into G m v) else 0)) := by
      refine delivers_of_sink_sum (B := E) (S := Sink) (fun v => Classical.propDecidable (Sink v)) fun v hv => ?_
      have hEv : E v = B v + into G m v := by simp only [E, if_pos hv]
      rw [hEv]
      by_cases hd : v = d₁ ∨ v = d₂
      · rw [if_pos hd]
        have vr : G.adj v r := hd.elim (fun e => e ▸ d₁r) (fun e => e ▸ d₂r)
        exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (odd_door_delivers vr (into G m v))
      · rw [if_neg hd]
        have hvr : G.adj v r ∧ 1 ≤ B v := ((hSink v).1 hv).resolve_left (fun e => hd (.inl e)) |>.resolve_left (fun e => hd (.inr e))
        have hle1 : into G m v ≤ 1 := by have := cap v hv; dsimp only [cs] at this; rw [if_neg hd] at this; exact this
        rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
        · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
        · rw [h1]
          exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    -- Arithmetic: `4 = ∑_{Sink} into ≤ 2 * (win count) + 2`? Check!
    -- For `v ∈ {d₁, d₂}`: `into ≤ 2`, so `into ≤ 2 * (into / 2) + 1` (at most 1 wasted per door!).
    -- For `v ∉ {d₁, d₂}` in `Sink`: `into ≤ 1`, so `into ≤ 1 * (into)`.
    -- If `v ∉ {d₁, d₂}` gets `t` total: `t ≤ wins ≤ 1`.
    -- If `t = 0`: `into d₁ + into d₂ = 4` with `into d₁ ≤ 2, into d₂ ≤ 2`, so `into d₁ = 2` and `into d₂ = 2`, hence `wins ≥ 2`!
    -- If `t = 1`: `into d₁ + into d₂ = 3` with `into ≤ 2`, so one of them is `2`, hence `wins ≥ 1 + 1 = 2`!
    have hge2 : 2 ≤ total G.verts (fun v => if Sink v then
        (if v = d₁ ∨ v = d₂ then (into G m v) / 2 else into G m v) else 0) := by
      have ht : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => if Sink v ∧ ¬ (v = d₁ ∨ v = d₂) then into G m v else 0) +
          (if Sink d₁ then into G m d₁ else 0) + (if Sink d₂ then into G m d₂ else 0) := by
        rw [← total_ite_eq G.nodup (G.complete d₁) (if Sink d₁ then into G m d₁ else 0),
          ← total_ite_eq G.nodup (G.complete d₂) (if Sink d₂ then into G m d₂ else 0), ← total_add, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases e1 : v = d₁
        · subst e1; by_cases hs : Sink v <;> simp [hs, d₁₂]
        · by_cases e2 : v = d₂
          · subst e2; by_cases hs : Sink v <;> simp [hs, e1]
          · by_cases hs : Sink v <;> simp [hs, e1, e2]
      have hw : total G.verts (fun v => if Sink v then
            (if v = d₁ ∨ v = d₂ then (into G m v) / 2 else into G m v) else 0) =
          total G.verts (fun v => if Sink v ∧ ¬ (v = d₁ ∨ v = d₂) then into G m v else 0) +
          (if Sink d₁ then (into G m d₁) / 2 else 0) + (if Sink d₂ then (into G m d₂) / 2 else 0) := by
        rw [← total_ite_eq G.nodup (G.complete d₁) (if Sink d₁ then (into G m d₁) / 2 else 0),
          ← total_ite_eq G.nodup (G.complete d₂) (if Sink d₂ then (into G m d₂) / 2 else 0), ← total_add, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases e1 : v = d₁
        · subst e1; by_cases hs : Sink v <;> simp [hs, d₁₂]
        · by_cases e2 : v = d₂
          · subst e2; by_cases hs : Sink v <;> simp [hs, e1]
          · by_cases hs : Sink v <;> simp [hs, e1, e2]
      have c1 : (if Sink d₁ then into G m d₁ else 0) ≤ 2 := by
        by_cases hs : Sink d₁
        · rw [if_pos hs]; have := cap d₁ hs; simp [cs] at this; exact this
        · simp [hs]
      have c2 : (if Sink d₂ then into G m d₂ else 0) ≤ 2 := by
        by_cases hs : Sink d₂
        · rw [if_pos hs]; have := cap d₂ hs; simp [cs] at this; exact this
        · simp [hs]
      rw [hit] at ht
      by_cases s1 : Sink d₁ <;> by_cases s2 : Sink d₂ <;> simp only [s1, s2, ite_true, ite_false] at ht hw c1 c2 <;> omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hdel hge2)))
  · exact .inr hcut

open Classical in
/-- **`menger_cap` with two distinct odd hubs `h₁ ≠ h₂` (`cap 3` each, `B hᵢ ≥ 1`, `hᵢ ~ dᵢ ~ r`) and odd `N(r)` (`cap 1`), `k = 6`.**
    Either `B` delivers 2 pebbles to `r`, OR there is a cut region `R` outside `Sink` of value `< 6`. -/
theorem menger_two_hubs {B : Board V} {sup : V → Nat} {Pass : V → Prop} {h₁ d₁ h₂ d₂ : V}
    (hd₁ : G.adj h₁ d₁) (dr₁ : G.adj d₁ r) (bh₁ : 1 ≤ B h₁)
    (hd₂ : G.adj h₂ d₂) (dr₂ : G.adj d₂ r) (bh₂ : 1 ≤ B h₂) (h₁₂ : h₁ ≠ h₂)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = h₁ ∨ v = h₂ ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = h₁ ∨ w = h₂ then 3 else 1) else if Pass w then 1 else 0) else 0) < 6 := by
  let cs : V → Nat := fun w => if w = h₁ ∨ w = h₂ then 3 else 1
  rcases menger_cap (G := G) sup cs Pass Sink 6 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have hdel : Delivers G E r (total G.verts (fun v => if Sink v then
        (if v = h₁ ∨ v = h₂ then (into G m v) / 3 else into G m v) else 0)) := by
      refine delivers_of_sink_sum (B := E) (S := Sink) (fun v => Classical.propDecidable (Sink v)) fun v hv => ?_
      have hEv : E v = B v + into G m v := by simp only [E, if_pos hv]
      rw [hEv]
      by_cases hh : v = h₁ ∨ v = h₂
      · rw [if_pos hh]
        have hle3 : into G m v ≤ 3 := by have := cap v hv; dsimp only [cs] at this; rw [if_pos hh] at this; exact this
        by_cases h3 : into G m v = 3
        · rw [h3]
          rcases hh with rfl | rfl
          · exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (hub_four_delivers hd₁ dr₁)
          · exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (hub_four_delivers hd₂ dr₂)
        · have : into G m v / 3 = 0 := by omega
          rw [this]; exact ⟨_, .refl _, Nat.zero_le _⟩
      · rw [if_neg hh]
        have hvr : G.adj v r ∧ 1 ≤ B v := ((hSink v).1 hv).resolve_left (fun e => hh (.inl e)) |>.resolve_left (fun e => hh (.inr e))
        have hle1 : into G m v ≤ 1 := by have := cap v hv; dsimp only [cs] at this; rw [if_neg hh] at this; exact this
        rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
        · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
        · rw [h1]
          exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    have hge2 : 2 ≤ total G.verts (fun v => if Sink v then
        (if v = h₁ ∨ v = h₂ then (into G m v) / 3 else into G m v) else 0) := by
      have ht : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => if Sink v ∧ ¬ (v = h₁ ∨ v = h₂) then into G m v else 0) +
          (if Sink h₁ then into G m h₁ else 0) + (if Sink h₂ then into G m h₂ else 0) := by
        rw [← total_ite_eq G.nodup (G.complete h₁) (if Sink h₁ then into G m h₁ else 0),
          ← total_ite_eq G.nodup (G.complete h₂) (if Sink h₂ then into G m h₂ else 0), ← total_add, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases e1 : v = h₁
        · subst e1; by_cases hs : Sink v <;> simp [hs, h₁₂]
        · by_cases e2 : v = h₂
          · subst e2; by_cases hs : Sink v <;> simp [hs, e1]
          · by_cases hs : Sink v <;> simp [hs, e1, e2]
      have hw : total G.verts (fun v => if Sink v then
            (if v = h₁ ∨ v = h₂ then (into G m v) / 3 else into G m v) else 0) =
          total G.verts (fun v => if Sink v ∧ ¬ (v = h₁ ∨ v = h₂) then into G m v else 0) +
          (if Sink h₁ then (into G m h₁) / 3 else 0) + (if Sink h₂ then (into G m h₂) / 3 else 0) := by
        rw [← total_ite_eq G.nodup (G.complete h₁) (if Sink h₁ then (into G m h₁) / 3 else 0),
          ← total_ite_eq G.nodup (G.complete h₂) (if Sink h₂ then (into G m h₂) / 3 else 0), ← total_add, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases e1 : v = h₁
        · subst e1; by_cases hs : Sink v <;> simp [hs, h₁₂]
        · by_cases e2 : v = h₂
          · subst e2; by_cases hs : Sink v <;> simp [hs, e1]
          · by_cases hs : Sink v <;> simp [hs, e1, e2]
      have c1 : (if Sink h₁ then into G m h₁ else 0) ≤ 3 := by
        by_cases hs : Sink h₁
        · rw [if_pos hs]; have := cap h₁ hs; simp [cs] at this; exact this
        · simp [hs]
      have c2 : (if Sink h₂ then into G m h₂ else 0) ≤ 3 := by
        by_cases hs : Sink h₂
        · rw [if_pos hs]; have := cap h₂ hs; simp [cs] at this; exact this
        · simp [hs]
      rw [hit] at ht
      by_cases s1 : Sink h₁ <;> by_cases s2 : Sink h₂ <;> simp only [s1, s2, ite_true, ite_false] at ht hw c1 c2 <;> omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hdel hge2)))
  · exact .inr hcut

open Classical in
/-- **`menger_cap` with one empty door `d₁` (`cap 2`), one odd hub `h₂` (`cap 3`, `B h₂ ≥ 1`, `h₂ ~ d₂ ~ r`, `h₂ ≠ d₁`),
    and odd `N(r)` (`cap 1`), `k = 5`.** Either `B` delivers 2 to `r`, OR cut `R` of value `< 5`. -/
theorem menger_hub_door {B : Board V} {sup : V → Nat} {Pass : V → Prop} {d₁ h₂ d₂ : V}
    (dr₁ : G.adj d₁ r) (hd₂ : G.adj h₂ d₂) (dr₂ : G.adj d₂ r) (bh₂ : 1 ≤ B h₂) (ne : d₁ ≠ h₂)
    (Sink : V → Prop) (hSink : ∀ v, Sink v ↔ v = d₁ ∨ v = h₂ ∨ (G.adj v r ∧ 1 ≤ B v))
    (sup0 : ∀ v, Sink v → sup v = 0)
    (hB : ∀ v, ¬ Sink v → (if Pass v then 1 else 0) + 2 * sup v ≤ B v) :
    Delivers G B r 2 ∨
    ∃ R : V → Prop, (∀ v, R v → ¬ Sink v) ∧
      total G.verts (fun v => if ¬ R v then sup v else 0) +
      total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
        (if Sink w then (if w = d₁ then 2 else if w = h₂ then 3 else 1) else if Pass w then 1 else 0) else 0) < 5 := by
  let cs : V → Nat := fun w => if w = d₁ then 2 else if w = h₂ then 3 else 1
  rcases menger_cap (G := G) sup cs Pass Sink 5 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | hcut
  · left
    have hcan := can_of_menger_cap adj stop bal hB
    let E : Board V := fun v => if Sink v then B v + into G m v else 0
    have hdel : Delivers G E r (total G.verts (fun v => if Sink v then
        (if v = d₁ then (into G m v) / 2 else if v = h₂ then (into G m v) / 3 else into G m v) else 0)) := by
      refine delivers_of_sink_sum (B := E) (S := Sink) (fun v => Classical.propDecidable (Sink v)) fun v hv => ?_
      have hEv : E v = B v + into G m v := by simp only [E, if_pos hv]
      rw [hEv]
      by_cases e1 : v = d₁
      · subst e1; rw [if_pos rfl]
        exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (odd_door_delivers dr₁ (into G m v))
      · rw [if_neg e1]
        by_cases e2 : v = h₂
        · subst e2; rw [if_pos rfl]
          have hle3 : into G m v ≤ 3 := by have := cap v hv; dsimp only [cs] at this; rw [if_neg e1, if_pos rfl] at this; exact this
          by_cases h3 : into G m v = 3
          · rw [h3]
            exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (hub_four_delivers hd₂ dr₂)
          · have : into G m v / 3 = 0 := by omega
            rw [this]; exact ⟨_, .refl _, Nat.zero_le _⟩
        · rw [if_neg e2]
          have hvr : G.adj v r ∧ 1 ≤ B v := ((hSink v).1 hv).resolve_left e1 |>.resolve_left e2
          have hle1 : into G m v ≤ 1 := by have := cap v hv; dsimp only [cs] at this; rw [if_neg e1, if_neg e2] at this; exact this
          rcases (by omega : into G m v = 0 ∨ into G m v = 1) with h0 | h1
          · rw [h0]; exact ⟨_, .refl _, Nat.zero_le _⟩
          · rw [h1]
            exact dmono (fun x => by by_cases e : x = v <;> simp [single, e] <;> omega) (near_two hvr.1 (lone v 2))
    have hge2 : 2 ≤ total G.verts (fun v => if Sink v then
        (if v = d₁ then (into G m v) / 2 else if v = h₂ then (into G m v) / 3 else into G m v) else 0) := by
      have ht : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => if Sink v ∧ v ≠ d₁ ∧ v ≠ h₂ then into G m v else 0) +
          (if Sink d₁ then into G m d₁ else 0) + (if Sink h₂ then into G m h₂ else 0) := by
        rw [← total_ite_eq G.nodup (G.complete d₁) (if Sink d₁ then into G m d₁ else 0),
          ← total_ite_eq G.nodup (G.complete h₂) (if Sink h₂ then into G m h₂ else 0), ← total_add, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases e1 : v = d₁
        · subst e1; by_cases hs : Sink v <;> simp [hs, ne]
        · by_cases e2 : v = h₂
          · subst e2; by_cases hs : Sink v <;> simp [hs, e1]
          · by_cases hs : Sink v <;> simp [hs, e1, e2]
      have hw : total G.verts (fun v => if Sink v then
            (if v = d₁ then (into G m v) / 2 else if v = h₂ then (into G m v) / 3 else into G m v) else 0) =
          total G.verts (fun v => if Sink v ∧ v ≠ d₁ ∧ v ≠ h₂ then into G m v else 0) +
          (if Sink d₁ then (into G m d₁) / 2 else 0) + (if Sink h₂ then (into G m h₂) / 3 else 0) := by
        rw [← total_ite_eq G.nodup (G.complete d₁) (if Sink d₁ then (into G m d₁) / 2 else 0),
          ← total_ite_eq G.nodup (G.complete h₂) (if Sink h₂ then (into G m h₂) / 3 else 0), ← total_add, ← total_add]
        refine total_congr fun v _ => ?_
        by_cases e1 : v = d₁
        · subst e1; by_cases hs : Sink v <;> simp [hs, ne]
        · by_cases e2 : v = h₂
          · subst e2; by_cases hs : Sink v <;> simp [hs, e1]
          · by_cases hs : Sink v <;> simp [hs, e1, e2]
      have c1 : (if Sink d₁ then into G m d₁ else 0) ≤ 2 := by
        by_cases hs : Sink d₁
        · rw [if_pos hs]; have := cap d₁ hs; simp [cs] at this; exact this
        · simp [hs]
      have c2 : (if Sink h₂ then into G m h₂ else 0) ≤ 3 := by
        by_cases hs : Sink h₂
        · rw [if_pos hs]; have := cap h₂ hs; simp [cs, ne.symm] at this; exact this
        · simp [hs]
      rw [hit] at ht
      by_cases s1 : Sink d₁ <;> by_cases s2 : Sink h₂ <;> simp only [s1, s2, ite_true, ite_false] at ht hw c1 c2 <;> omega
    exact Can.deliver.1 (hcan.trans (Can.deliver.2 (delivers_of_ge hdel hge2)))
  · exact .inr hcut

/-! ## 5. Local odd-region 3-pair delivery to an odd hub -/

open Classical in
/-- Inside a region `R` of odd sites (`1 ≤ C v`, `C v % 2 = 1`) with `h ∉ R`, if `a, b ∈ R` (possibly `a = b`)
    hold 2 pairs adjacent to `h`, and a third pair `p ∈ R` (distinct from `a, b` or adding a pair on `a` or `b`)
    reaches a neighbor of `h` inside `R`, then `R` delivers 3 pebbles to `h`. -/
theorem hub_three_of_join {C : Board V} {R : V → Prop} {a b p h : V}
    (hodd : ∀ v, R v → C v % 2 = 1)
    (hpa : ∀ v, single a 2 v + single b 2 v + single p 2 v ≤ 2 * (C v / 2))
    (ha : R a) (hb : R b) (hp : R p) (ah : G.adj a h) (bh : G.adj b h)
    {t : V} (ht : Join G R p t) (th : G.adj t h) (hR : ¬ R h) :
    Gives G C R (single h 3) := by
  have hp1 : Can G (onSet R ⊞ single p 2) (single h 1) :=
    (go ht th hR).more fun v => by
      have := Tri.single_two p v; simp only [addBoard]; omega
  have ha1 : Can G (single a 2) (single h 1) := Can.move ah
  have hb1 : Can G (single b 2) (single h 1) := Can.move bh
  have hall : Can G (onSet R ⊞ single p 2 ⊞ single a 2 ⊞ single b 2) (single h 3) :=
    ((hp1.add ha1).add hb1).less fun v => by
      by_cases e : v = h <;> simp [addBoard, single, e]
  obtain ⟨E, reach, le⟩ := hall
  refine ⟨onSet R ⊞ single p 2 ⊞ single a 2 ⊞ single b 2, E, fun v => ?_, fun v hv => ?_, reach, le⟩
  · have h3 := hpa v
    by_cases rv : R v
    · have ov := hodd v rv; simp only [addBoard, onSet, if_pos rv]; omega
    · have hna : v ≠ a := fun e => rv (e ▸ ha)
      have hnb : v ≠ b := fun e => rv (e ▸ hb)
      have hnp : v ≠ p := fun e => rv (e ▸ hp)
      have za : single a 2 v = 0 := by simp [single, hna]
      have zb : single b 2 v = 0 := by simp [single, hnb]
      have zp : single p 2 v = 0 := by simp [single, hnp]
      simp only [addBoard, onSet, if_neg rv, za, zb, zp]; omega
  · by_cases rv : R v
    · exact rv
    · have hna : v ≠ a := fun e => rv (e ▸ ha)
      have hnb : v ≠ b := fun e => rv (e ▸ hb)
      have hnp : v ≠ p := fun e => rv (e ▸ hp)
      have za : single a 2 v = 0 := by simp [single, hna]
      have zb : single b 2 v = 0 := by simp [single, hnb]
      have zp : single p 2 v = 0 := by simp [single, hnp]
      simp only [addBoard, onSet, if_neg rv, za, zb, zp] at hv; omega

end Seven
#print axioms Seven.law_one
#print axioms Seven.manyTight_of_leafSix
#print axioms Seven.manySharp_of_leafSix
#print axioms Seven.leafLast_of_leafSix
#print axioms Seven.leafSeven_of_leafSix
#print axioms Seven.wide_of_leafSix
#print axioms Seven.Filled.finish5
#print axioms Seven.upN_barrier
#print axioms Seven.upN_two_pairs
#print axioms Seven.upN_three_pairs
#print axioms Seven.upN_split_three
#print axioms Seven.upN_region_open
#print axioms Seven.menger_two_doors
#print axioms Seven.menger_two_hubs
#print axioms Seven.menger_hub_door
#print axioms Seven.hub_three_of_join
