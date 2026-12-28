import SevenLeafSixTools

/-! # Shared Bridge and Universal Core Lemmas for `Seven.LeafSix` (`m = 6, 7`, `6-NF-A`)

    1. `Filled.step_explicit` and `Filled.finish65`: exact 4-way counterexample-free descent from
       `pairSum G C = 7, evenCount G C = 6` into:
       - `7-FF`: `FillFree G C`
       - `6-FF`: `FillFree G D` with `pairSum G D = 6, evenCount G D = 5`
       - `6-NF-A`: `D` (`pairSum = 6, ¬ FillFree`) one explicit fill-step above `FillFree` 5-pair `E`
       - `5-B`: `E` (`pairSum = 5, ¬ FillFree`) one explicit fill-step above `FillFree` 4-pair `D₀`
         (already closed by `SevenLeafSixFive.leafSix_fiveB`).
       Crucially, `finish65` NEVER descends from `6-NF-A` into the refuted 5-pair/3-door `5-A` state.
    2. `Filled.shape_canon`, `Filled.full_at`, `Filled.hub_not_adj_r`, `Filled.hub_not_adj_other_door`,
       `Filled.pair_not_adj_r`, `Filled.hub_nbr_door_zero`, `five_sites`.
    3. `L1` (`upN_region_deliver_two`): `sites G D + 1 ≤ 2 * mass G U` ⇒ some `d ∈ D` gets `2` pebbles.
    4. `L2` (`split_cut_vertex_reach`): exact 3-mode cut-vertex simulation splitting `Solves G (A_in ⊞ onSet S_out) r`.
    5. `L3` (`GuardCode`, `GuardCode.typeA`, `GuardCode.typeB`, `GuardCode.run`, `guard_two_stage`):
       reusable multi-coding `SevenGuard.guard` engine for `|Z| ≤ 5`.
    6. `L4` (`menger_hub_exit_four_one`, `menger_hub_exit_four`, `menger_hub_exit_four_r`,
       `menger_hub_exit_four_door`): value-4 Menger inside a connected odd component holding two full groups
       plus an extra pebble `single u 1` and external target `t ∉ K`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-! ## Section 1: Explicit 1-step fill and `Filled.finish65` -/

/-- One explicit fill-step on any non-`FillFree` `Filled` board: either drops 1 from an even pile `≥ 2`,
    or (when all piles are odd/zero) hops a pair into an empty neighbor. -/
theorem Filled.step_explicit {C D : Board V} (F : Filled G r C D) (nf : ¬ FillFree G D) :
    ∃ D', Filled G r C D' ∧ pairSum G D' + 1 = pairSum G D ∧ evenCount G D' + 1 = evenCount G D ∧
      ((∃ x, D x % 2 = 0 ∧ 2 ≤ D x ∧ D' = fun v => if v = x then D v - 1 else D v) ∨
       ((∀ v, D v = 0 ∨ D v % 2 = 1) ∧ ∃ x y, 2 ≤ D x ∧ G.adj x y ∧ D y = 0 ∧ D' = hop D x y)) := by
  classical
  by_cases ex : ∃ x, D x % 2 = 0 ∧ 2 ≤ D x
  · obtain ⟨x, ex_ev, ex_2⟩ := ex
    have xr : x ≠ r := fun e => by rw [e, F.root] at ex_2; omega
    let D' : Board V := fun v => if v = x then D v - 1 else D v
    have le : leBoard D' D := fun v => by dsimp only [D']; split <;> omega
    have c := counts (G := G) (D := D) (D' := D') (x := x) (y := x)
      (fun v => by
        dsimp only [D']
        by_cases e : v = x
        · subst e; simp only [if_true]; omega
        · simp only [if_neg e]; omega)
      (fun v => by
        dsimp only [D']
        by_cases e : v = x
        · subst e; simp only [if_true]; rw [if_pos ex_ev, if_neg (by omega)]
        · simp only [if_neg e]; omega)
    have F' : Filled G r C D' := by
      refine ⟨fun v h => F.pile v (Nat.le_trans h (le v)), fun v h => ?_, ?_,
        fun W l s => F.cost W (fun v => Nat.le_trans (l v) (le v)) s,
        fun h => F.up (delivers_mono (G := G) le h), ?_⟩
      · apply F.zero v
        dsimp only [D'] at h
        by_cases e : v = x
        · subst e; simp only [if_true] at h; omega
        · simpa only [if_neg e] using h
      · show (if r = x then D r - 1 else D r) = 0; rw [if_neg xr.symm]; exact F.root
      · have := F.num; omega
    exact ⟨D', F', c.1, c.2, .inl ⟨x, ex_ev, ex_2, rfl⟩⟩
  · have odd : ∀ v, D v = 0 ∨ D v % 2 = 1 := fun v => by
      by_cases h : D v % 2 = 0
      · exact .inl (Classical.byContradiction fun hne => ex ⟨v, h, by omega⟩)
      · exact .inr (by omega)
    have fm : ∃ x y, 2 ≤ D x ∧ G.adj x y ∧ D y = 0 := by
      apply Classical.byContradiction; intro no
      exact nf ⟨odd, fun x y a b => (odd y).resolve_left fun z => no ⟨x, y, a, b, z⟩⟩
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
    let D' := hop D x y
    have c := counts (G := G) (D := D) (D' := D') (x := x) (y := y)
      (fun v => by
        dsimp only [D', hop]
        by_cases e : v = x
        · subst e; simp only [if_true]; omega
        · by_cases e' : v = y
          · subst e'; simp only [if_neg e, if_true]; omega
          · simp only [if_neg e, if_neg e']; omega)
      (fun v => by
        dsimp only [D', hop]
        by_cases e : v = x
        · subst e; simp only [if_true, if_neg xy]
          have : (D v - 2) % 2 = D v % 2 := by omega
          rw [this]; omega
        · by_cases e' : v = y
          · subst e'; simp only [if_neg e, if_true]; rw [if_pos (by omega), if_neg (by omega)]
          · simp only [if_neg e, if_neg e']; omega)
    have F' : Filled G r C D' := by
      refine ⟨fun v h => ?_, fun v h => ?_, ?_, fun W l s => ?_, fun h => F.up ?_, ?_⟩
      · dsimp only [D', hop] at h
        by_cases e : v = x
        · subst e; exact cx
        · by_cases e' : v = y
          · subst e'; simp only [if_neg e, if_true] at h; omega
          · simp only [if_neg e, if_neg e'] at h; exact F.pile v h
      · dsimp only [D', hop] at h
        by_cases e : v = x
        · subst e; simp only [if_true] at h; have := odd v; omega
        · by_cases e' : v = y
          · subst e'; exact cy
          · simp only [if_neg e, if_neg e'] at h; exact F.zero v h
      · dsimp only [D', hop]; rw [if_neg xr.symm, if_neg yr.symm]; exact F.root
      · by_cases wy : W y = 0
        · refine F.cost W (fun v => ?_) s
          have := l v; dsimp only [D', hop] at this
          by_cases e : v = x
          · subst e; simp only [if_true] at this; omega
          · by_cases e' : v = y
            · subst e'; omega
            · simp only [if_neg e, if_neg e'] at this; exact this
        · have wy1 : W y = 1 := by
            have := l y; dsimp only [D', hop] at this; simp only [if_neg xy.symm, if_true] at this; omega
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
            have := l v; dsimp only [D', hop] at this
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
    exact ⟨D', F', c.1, c.2, .inr ⟨odd, x, y, two, a, z, rfl⟩⟩

/-- **Exact 4-way counterexample-free descent for `LeafSix` (`Filled.finish65`).**
    Never descends into the refuted 5-pair/3-door `FillFree` state `5-A`. -/
theorem Filled.finish65 (d : Within G r) {C : Board V} (h7 : pairSum G C = 7) (hev6 : evenCount G C = 6)
    (FC : Filled G r C C) :
    FillFree G C ∨
    (∃ D, Filled G r C D ∧ FillFree G D ∧ pairSum G D = 6 ∧ evenCount G D = 5) ∨
    (∃ D E, Filled G r C D ∧ pairSum G D = 6 ∧ evenCount G D = 5 ∧ ¬ FillFree G D ∧
      Filled G r C E ∧ FillFree G E ∧ pairSum G E = 5 ∧ evenCount G E = 4 ∧
      ((∃ s, D s % 2 = 0 ∧ 2 ≤ D s ∧ E = fun v => if v = s then D v - 1 else D v) ∨
       ((∀ v, D v = 0 ∨ D v % 2 = 1) ∧ ∃ p s, 2 ≤ D p ∧ G.adj p s ∧ D s = 0 ∧ E = hop D p s))) ∨
    (∃ E D₀, Filled G r C E ∧ pairSum G E = 5 ∧ evenCount G E = 4 ∧ ¬ FillFree G E ∧
      Filled G r C D₀ ∧ FillFree G D₀ ∧ pairSum G D₀ = 4 ∧ evenCount G D₀ = 3 ∧
      ((∃ s, E s % 2 = 0 ∧ 2 ≤ E s ∧ D₀ = fun v => if v = s then E v - 1 else E v) ∨
       ((∀ v, E v = 0 ∨ E v % 2 = 1) ∧ ∃ p s, 2 ≤ E p ∧ G.adj p s ∧ E s = 0 ∧ D₀ = hop E p s))) := by
  by_cases ffC : FillFree G C
  · exact .inl ffC
  obtain ⟨D, FD, hD6, hevD5, _⟩ := FC.step_explicit ffC
  by_cases ffD : FillFree G D
  · exact .inr (.inl ⟨D, FD, ffD, by omega, by omega⟩)
  obtain ⟨E, FE, hE5, hevE4, hDE⟩ := FD.step_explicit ffD
  by_cases ffE : FillFree G E
  · exact .inr (.inr (.inl ⟨D, E, FD, by omega, by omega, ffD, FE, ffE, by omega, by omega, hDE⟩))
  obtain ⟨D₀, F₀, hD₀4, hevD₀3, hED₀⟩ := FE.step_explicit ffE
  have ff₀ : FillFree G D₀ := F₀.fillFree_of_four d (by omega) (by omega)
  exact .inr (.inr (.inr ⟨E, D₀, FE, by omega, by omega, ffE, F₀, ff₀, by omega, by omega, hED₀⟩))

/-! ## Section 2: Canonical `Filled.shape_canon`, free structural facts, and `five_sites` -/

/-- Canonical hubs and doors for ANY `FillFree` `Filled` board: the door `(q x).2` depends ONLY on
    the hub `(q x).1`, so distinct loaded doors ALWAYS have distinct hubs (even for two half-groups!). -/
theorem Filled.shape_canon {C D : Board V} (F : Filled G r C D) (ff : FillFree G D) (d : Within G r) :
    ∃ q, HubDoor G r D q ∧
      ∀ x y, 2 ≤ D x → 2 ≤ D y → (q x).1 = (q y).1 → (q x).2 = (q y).2 := by
  classical
  let dr : V → V := fun u => if h : ∃ w, G.adj u w ∧ G.adj w r then Classical.choose h else r
  have hdr : ∀ u, (∃ w, G.adj u w ∧ G.adj w r) → G.adj u (dr u) ∧ G.adj (dr u) r := fun u h => by
    simp only [dr, dif_pos h]; exact Classical.choose_spec h
  have ex : ∀ x, ∃ u : V, 2 ≤ D x → G.adj x u ∧ D u = 1 ∧ G.adj u (dr u) ∧ Exit G r D (dr u) := by
    intro x
    by_cases two : 2 ≤ D x
    · have cx := F.pile x two
      have xr : x ≠ r := fun e => by rw [e, F.root] at two; omega
      have nr : ¬ G.adj x r := fun a => by have := ff.2 x r two a; rw [F.root] at this; omega
      have nm : ¬ ∃ w, G.adj x w ∧ G.adj w r := by
        rintro ⟨w, a, b⟩
        have ow := ff.2 x w two a
        have xw : x ≠ w := fun e => G.irrefl _ (e ▸ a)
        refine F.cheap (W := addBoard (single x 2) (single w 1)) (T := addBoard (single x 2) (single w 2)) (fun v => ?_)
          (near_two b (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone x 2)) (lone w 1)))
          (by rw [mass_add, mass_single, mass_single]; omega) (fun v => ?_)
        · by_cases h : v = x
          · subst h; simp only [addBoard, single, if_true, if_neg xw]; omega
          · by_cases h' : v = w
            · subst h'; simp only [addBoard, single, if_true, if_neg h]; omega
            · simp only [addBoard, single, if_neg h, if_neg h']; omega
        · by_cases h : v = x
          · subst h; simp only [dear, addBoard, single, if_true, if_neg xw]; rw [if_neg (by omega)]; omega
          · by_cases h' : v = w
            · subst h'; simp only [dear, addBoard, single, if_true, if_neg h]; split <;> omega
            · simp only [dear, addBoard, single, if_neg h, if_neg h']; simp
      obtain ⟨u, a, m⟩ := outer_nbr d (show Outer G r x from ⟨xr, nr, nm⟩)
      obtain ⟨b, c⟩ := hdr u m.2.2
      let w := dr u
      have ou := ff.2 x u two a
      have xu : x ≠ u := fun e => G.irrefl _ (e ▸ a)
      have uw : u ≠ w := fun e => G.irrefl u (by change G.adj u w at b; rw [← e] at b; exact b)
      have xw : x ≠ w := fun e => nr (e ▸ c)
      have w0 : D w = 0 := by
        apply Classical.byContradiction; intro dw
        refine F.cheap (W := addBoard (single x 2) (addBoard (single u 1) (single w 1)))
          (T := addBoard (single x 2) (addBoard (single u 2) (single w 2))) (fun v => ?_)
          (near_two c ?_) (by rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega) (fun v => ?_)
        · by_cases h : v = x
          · subst h; simp only [addBoard, single, if_true, if_neg xw, if_neg xu]; omega
          · by_cases h' : v = u
            · subst h'; simp only [addBoard, single, if_true, if_neg h, if_neg uw]; omega
            · by_cases h'' : v = w
              · subst h''; simp only [addBoard, single, if_true, if_neg h, if_neg h']; omega
              · simp only [addBoard, single, if_neg h, if_neg h', if_neg h'']; omega
        · have g := delivers_plus (i := 1) (j := 1) (move_one (k := 1) b
            (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone x 2)) (lone u 1))) (lone w 1)
          exact delivers_mono (G := G) (fun v => Nat.le_of_eq (Nat.add_assoc _ _ _)) g
        · by_cases h : v = x
          · subst h; simp only [dear, addBoard, single, if_true, if_neg xw, if_neg xu]; rw [if_neg (by omega)]; omega
          · by_cases h' : v = u
            · subst h'; simp only [dear, addBoard, single, if_true, if_neg h, if_neg uw]; split <;> omega
            · by_cases h'' : v = w
              · subst h''; simp only [dear, addBoard, single, if_true, if_neg h, if_neg h']; split <;> omega
              · simp only [dear, addBoard, single, if_neg h, if_neg h', if_neg h'']; simp
      have u1 : D u = 1 := by
        apply Classical.byContradiction; intro h
        have := ff.2 u w (by omega) b; omega
      exact ⟨u, fun _ => ⟨a, u1, b, c, w0⟩⟩
    · exact ⟨r, fun h => absurd h two⟩
  refine ⟨fun x => (Classical.choose (ex x), dr (Classical.choose (ex x))),
    ⟨fun x => Classical.choose_spec (ex x)⟩, fun x y _ _ e => congrArg dr e⟩

/-- `FullAt` constructor on a `Filled` board (using `F.same` instead of `Costly`). -/
theorem Filled.full_at {C D : Board V} (F : Filled G r C D) {q : V → V × V} (H : HubDoor G r D q)
    {w x : V} (two : mass G (load D q w) = 2) (cx : 2 ≤ D x) (xw : (q x).2 = w) :
    FullAt G r D (fun v => 2 * load D q w v) (q x).1 w := by
  obtain ⟨_, hh, hw, door⟩ := H.pick x cx
  have near : ∀ y, 1 ≤ load D q w y → G.adj y (q x).1 := fun y hy => by
    obtain ⟨a, b⟩ := load_at hy
    exact F.same H b cx (a.trans xw.symm) ▸ (H.pick y b).1
  exact ⟨xw ▸ door, xw ▸ hw, hh, by rw [mass_double]; omega, fun v => by show 2 * _ % 2 = 0; omega,
    load_le, fun y hy => near y (by have : 1 ≤ 2 * load D q w y := hy; omega), gather_pairs 2 _ two near⟩

/-- No pair in a `Filled` board is adjacent to `r`. -/
theorem Filled.pair_not_adj_r {C D : Board V} (F : Filled G r C D) {x : V} (cx : 2 ≤ D x) :
    ¬ G.adj x r := fun xr => by
  have pc := F.pile x cx
  refine F.cheap (W := single x 2) (T := single x 2) (fun v => ?_) (near_two xr (lone x 2))
    (by rw [mass_single]; omega) (fun v => ?_)
  · by_cases e : v = x
    · subst v; simp [single]; exact cx
    · simp [single, e]
  · by_cases e : v = x
    · subst v; simp only [dear, single, if_true]; split <;> omega
    · simp [dear, single, e]

/-- No odd hub `h` adjacent to a pair `x` in a `Filled` board is adjacent to `r`. -/
theorem Filled.hub_not_adj_r {C D : Board V} (F : Filled G r C D) {x h : V}
    (cx : 2 ≤ D x) (xh : G.adj x h) (dh : 1 ≤ D h) : ¬ G.adj h r := fun hr => by
  have pc := F.pile x cx
  have xh_ne : x ≠ h := fun e => G.irrefl _ (e ▸ xh)
  have win : Solves G (single x 2 ⊞ single h 1) r := by
    have c : Can G (single x 2 ⊞ single h 1) (single h 2) :=
      ((Can.move xh).add (Can.refl (G := G) (single h 1))).less fun v => by
        by_cases e : v = h <;> simp [addBoard, single, e]
    obtain ⟨B, rc, br⟩ := Can.deliver.1 (c.trans (Can.move hr))
    exact ⟨B, rc, by omega⟩
  refine F.cheap (W := single x 2 ⊞ single h 1) (T := single x 2 ⊞ single h 2) (fun v => ?_) win
    (by simp only [mass_add, mass_single]; omega) (fun v => ?_)
  · by_cases e1 : v = x
    · subst v; simp [addBoard, single, xh_ne]; omega
    · by_cases e2 : v = h
      · subst v; simp [addBoard, single, e1]; omega
      · simp [addBoard, single, e1, e2]
  · by_cases e1 : v = x
    · subst v; simp only [dear, addBoard, single, if_true, if_neg xh_ne]; split <;> omega
    · by_cases e2 : v = h
      · subst v; simp only [dear, addBoard, single, if_neg e1, if_true]; split <;> omega
      · simp [dear, addBoard, single, e1, e2]

/-- Any neighbor `w ~ r` of an odd hub `h` (`x ~ h`) in a `Filled` board MUST be empty (`D w = 0`). -/
theorem Filled.hub_nbr_door_zero {C D : Board V} (F : Filled G r C D) {x h w : V}
    (cx : 2 ≤ D x) (xh : G.adj x h) (dh : 1 ≤ D h) (hw : G.adj h w) (wr : G.adj w r) : D w = 0 := by
  apply Classical.byContradiction; intro dw
  have pc := F.pile x cx
  have xh_ne : x ≠ h := fun e => G.irrefl _ (e ▸ xh)
  have hw_ne : h ≠ w := fun e => G.irrefl _ (e ▸ hw)
  have xw_ne : x ≠ w := fun e => F.pair_not_adj_r cx (e ▸ wr)
  have win : Solves G (single x 2 ⊞ single h 1 ⊞ single w 1) r :=
    near_two wr (delivers_plus (i := 1) (j := 1)
      (move_one (k := 1) hw (delivers_plus (i := 1) (j := 1) (move_one (k := 1) xh (lone x 2)) (lone h 1))) (lone w 1))
  refine F.cheap (W := single x 2 ⊞ single h 1 ⊞ single w 1) (T := single x 2 ⊞ single h 2 ⊞ single w 2)
    (fun v => ?_) win (by simp only [mass_add, mass_single]; omega) (fun v => ?_)
  · by_cases e1 : v = x
    · subst v; simp [addBoard, single, xh_ne, xw_ne]; omega
    · by_cases e2 : v = h
      · subst v; simp [addBoard, single, e1, hw_ne]; omega
      · by_cases e3 : v = w
        · subst v; simp [addBoard, single, e1, e2]; omega
        · simp [addBoard, single, e1, e2, e3]
  · by_cases e1 : v = x
    · subst v; simp only [dear, addBoard, single, if_true, if_neg xh_ne, if_neg xw_ne]; split <;> omega
    · by_cases e2 : v = h
      · subst v; simp only [dear, addBoard, single, if_neg e1, if_true, if_neg hw_ne]; split <;> omega
      · by_cases e3 : v = w
        · subst v; simp only [dear, addBoard, single, if_neg e1, if_neg e2, if_true]; split <;> omega
        · simp [dear, addBoard, single, e1, e2, e3]

/-- No odd hub `h` of a pair `x` is adjacent to the door `w'` of another pair `y` with distinct hub `h' ≠ h`. -/
theorem Filled.hub_not_adj_other_door {C D : Board V} (F : Filled G r C D) {x h y h' w' : V}
    (cx : 2 ≤ D x) (xh : G.adj x h) (dh : D h = 1)
    (cy : 2 ≤ D y) (yh' : G.adj y h') (dh' : D h' = 1) (h'w' : G.adj h' w') (w'r : G.adj w' r)
    (hh' : h ≠ h') (xy : x ≠ y) : ¬ G.adj h w' := fun hw' => by
  have pcx := F.pile x cx
  have pcy := F.pile y cy
  have win : Solves G ((single x 2 ⊞ single h 1) ⊞ (single y 2 ⊞ single h' 1)) r := by
    have c1 := LeafFiveProof.can_half_door xh hw'
    have c2 := LeafFiveProof.can_half_door yh' h'w'
    obtain ⟨B, rc, br⟩ := Can.deliver.1 (LeafFiveProof.can_join_door w'r c1 c2)
    exact ⟨B, rc, by omega⟩
  have hxh : x ≠ h := fun e => by rw [e] at cx; omega
  have hxh' : x ≠ h' := fun e => by rw [e] at cx; omega
  have hyh : y ≠ h := fun e => by rw [e] at cy; omega
  have hyh' : y ≠ h' := fun e => by rw [e] at cy; omega
  refine F.cheap (W := (single x 2 ⊞ single h 1) ⊞ (single y 2 ⊞ single h' 1))
    (T := (single x 2 ⊞ single h 2) ⊞ (single y 2 ⊞ single h' 2)) (fun v => ?_) win
    (by simp only [mass_add, mass_single]; omega) (fun v => ?_)
  · by_cases e1 : v = x
    · subst v; simp [addBoard, single, hxh, xy, hxh']; omega
    · by_cases e2 : v = y
      · subst v; simp [addBoard, single, e1, hyh, hyh']; omega
      · by_cases e3 : v = h
        · subst v; simp [addBoard, single, e1, e2, hh']; omega
        · by_cases e4 : v = h'
          · subst v; simp [addBoard, single, e1, e2, e3]; omega
          · simp [addBoard, single, e1, e2, e3, e4]
  · by_cases e1 : v = x
    · subst v; simp only [dear, addBoard, single, if_true, if_neg hxh, if_neg xy, if_neg hxh']; split <;> omega
    · by_cases e2 : v = y
      · subst v; simp only [dear, addBoard, single, if_neg e1, if_true, if_neg hyh, if_neg hyh']; split <;> omega
      · by_cases e3 : v = h
        · subst v; simp only [dear, addBoard, single, if_neg e1, if_neg e2, if_true, if_neg hh']; split <;> omega
        · by_cases e4 : v = h'
          · subst v; simp only [dear, addBoard, single, if_neg e1, if_neg e2, if_neg e3, if_true]; split <;> omega
          · simp [dear, addBoard, single, e1, e2, e3, e4]

/-- Extract the 5 distinct elements of a predicate with `sites G p = 5`. -/
theorem five_sites {p : V → Prop} (h : sites G p = 5) :
    ∃ w₁ w₂ w₃ w₄ w₅, p w₁ ∧ p w₂ ∧ p w₃ ∧ p w₄ ∧ p w₅ ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₁ ≠ w₅ ∧
      w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₂ ≠ w₅ ∧
      w₃ ≠ w₄ ∧ w₃ ≠ w₅ ∧ w₄ ≠ w₅ ∧
      ∀ v, p v → v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = w₅ := by
  classical
  obtain ⟨a, ha⟩ := site_of (G := G) (p := p) (by omega)
  have h1 := sites_drop (G := G) ha
  obtain ⟨b, c, d, e, hb, hc, hd, he, bc, bd, be, cd, ce, de, only4⟩ :=
    LeafFiveProof.four_sites (G := G) (p := fun v => p v ∧ v ≠ a) (by omega)
  refine ⟨a, b, c, d, e, ha, hb.1, hc.1, hd.1, he.1,
    hb.2.symm, hc.2.symm, hd.2.symm, he.2.symm, bc, bd, be, cd, ce, de, fun v hv => ?_⟩
  by_cases va : v = a
  · exact .inl va
  · rcases only4 v ⟨hv, va⟩ with h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))

/-! ## Section 3: Lemma L1 (`upN_region_deliver_two`) -/

open Classical in
/-- **Lemma L1 (`upN_region_deliver_two`):**
    If a region `S` (`r ∉ S`) exits only to `D` (`r ∉ D`, `S ∩ D = ∅`), and `U` is supported on `S`
    with `sites G D + 1 ≤ 2 * mass G U`, then `onSet S ⊞ (2 * U)` delivers `2` pebbles to some `d ∈ D`. -/
theorem upN_region_deliver_two (up : UpN G r) {S D : V → Prop} {U : Board V}
    (sr : ¬ S r) (dr : ¬ D r) (disj : ∀ v, S v → ¬ D v)
    (ex : ∀ u v, S u → G.adj u v → S v ∨ D v)
    (supp : ∀ v, 1 ≤ U v → S v) (few : sites G D + 1 ≤ 2 * mass G U) :
    ∃ d, D d ∧ Delivers G (onSet S ⊞ fun v => 2 * U v) d 2 := by
  apply Classical.byContradiction
  intro no
  let B₀ : Board V := onSet S ⊞ fun v => 2 * U v
  let L : Board V := fun v => (if v = r ∨ D v then 0 else 1) + 2 * U v
  have hsol : Solves G L r := upN_barrier up U D dr few
  have hB₀_d : ∀ E_S, Reach G B₀ E_S → ∀ d, D d → E_S d ≤ 1 := fun E_S hR d hd => by
    apply Classical.byContradiction; intro big
    exact no ⟨d, hd, E_S, hR, by omega⟩
  have inv : ∀ E, Reach G L E →
      ∃ E_S, Reach G B₀ E_S ∧ (∀ v, S v ∨ D v → E v ≤ E_S v) ∧
        (∀ v, ¬ S v → ¬ D v → E v ≤ if v = r then 0 else 1) := by
    intro E hR
    induction hR with
    | refl =>
      refine ⟨B₀, .refl B₀, fun v hv => ?_, fun v nS nD => ?_⟩
      · rcases hv with sv | dv
        · have vr : v ≠ r := fun e => sr (e ▸ sv)
          have nD : ¬ D v := disj v sv
          simp only [L, B₀, addBoard, onSet, if_neg (not_or.2 ⟨vr, nD⟩), if_pos sv]; exact Nat.le_refl _
        · have nS : ¬ S v := fun s => disj v s dv
          have u0 : U v = 0 := Classical.byContradiction fun h => nS (supp v (by omega))
          simp only [L, B₀, addBoard, onSet, if_pos (Or.inr dv), if_neg nS, u0]; omega
      · have u0 : U v = 0 := Classical.byContradiction fun h => nS (supp v (by omega))
        by_cases vr : v = r
        · subst v; simp [L, u0]
        · simp [L, vr, nD, u0]
    | @tail A E _ st ih =>
      obtain ⟨E_S, hRS, hle, hout⟩ := ih
      obtain ⟨x, y, xy, two, ax, ay, rest⟩ := st
      have xy_ne : x ≠ y := fun e => G.irrefl _ (e ▸ xy)
      have sx : S x := by
        by_cases sx : S x; · exact sx
        exfalso
        by_cases dx : D x
        · have := hle x (.inr dx); have := hB₀_d E_S hRS x dx; omega
        · have := hout x sx dx; split at this <;> omega
      have hy : S y ∨ D y := ex x y sx xy
      have eSx : 2 ≤ E_S x := Nat.le_trans two (hle x (.inl sx))
      refine ⟨hop E_S x y, Reach.tail hRS (hop_step xy eSx), fun v hv => ?_, fun v nS nD => ?_⟩
      · by_cases vx : v = x
        · subst v; have := hle x (.inl sx); simp only [hop, if_true]; omega
        · by_cases vy : v = y
          · subst v; have := hle y hy; simp only [hop, if_neg vx, if_true]; omega
          · rw [rest v vx vy]; simp only [hop, if_neg vx, if_neg vy]; exact hle v hv
      · have vx : v ≠ x := fun e => nS (e ▸ sx)
        have vy : v ≠ y := fun e => hy.elim (fun s => nS (e ▸ s)) (fun d => nD (e ▸ d))
        rw [rest v vx vy]; exact hout v nS nD
  obtain ⟨E, hR, hr⟩ := hsol
  obtain ⟨_, _, _, hout⟩ := inv E hR
  have := hout r sr dr
  simp only [if_true] at this; omega

/-- Corollary of L1: `2` pairs in `S` with `≤ 3` exits `D` put `2` pebbles on some `d ∈ D`. -/
theorem upN_region_two_pairs (up : UpN G r) {S D : V → Prop} {U : Board V}
    (sr : ¬ S r) (dr : ¬ D r) (disj : ∀ v, S v → ¬ D v)
    (ex : ∀ u v, S u → G.adj u v → S v ∨ D v)
    (supp : ∀ v, 1 ≤ U v → S v) (m2 : 2 ≤ mass G U) (few : sites G D ≤ 3) :
    ∃ d, D d ∧ Delivers G (onSet S ⊞ fun v => 2 * U v) d 2 :=
  upN_region_deliver_two up sr dr disj ex supp (by omega)

/-- Corollary of L1: `3` pairs in `S` with `≤ 5` exits `D` put `2` pebbles on some `d ∈ D`. -/
theorem upN_region_three_pairs (up : UpN G r) {S D : V → Prop} {U : Board V}
    (sr : ¬ S r) (dr : ¬ D r) (disj : ∀ v, S v → ¬ D v)
    (ex : ∀ u v, S u → G.adj u v → S v ∨ D v)
    (supp : ∀ v, 1 ≤ U v → S v) (m3 : 3 ≤ mass G U) (few : sites G D ≤ 5) :
    ∃ d, D d ∧ Delivers G (onSet S ⊞ fun v => 2 * U v) d 2 :=
  upN_region_deliver_two up sr dr disj ex supp (by omega)

/-! ## Section 4: Lemma L2 (`split_cut_vertex_reach`) -/

open Classical in
/-- **Lemma L2 (`split_cut_vertex_reach`):**
    Exact 3-mode simulation across a cut vertex `c` separating `S_in` (`r ∉ S_in`) from
    `S_out := {v | v ≠ r ∧ ¬ S_in v ∧ v ≠ c ∧ ¬ D v}` with shared boundary `D`. -/
theorem split_cut_vertex_reach {S_in D : V → Prop} {c : V} {A_in : Board V}
    (sr : ¬ S_in r) (dr : ¬ D r) (cr : c ≠ r)
    (sc : ¬ S_in c) (dc : ¬ D c) (disj : ∀ v, S_in v → ¬ D v)
    (ex : ∀ u v, S_in u → G.adj u v → S_in v ∨ v = c ∨ D v)
    (supp : ∀ v, 1 ≤ A_in v → S_in v ∨ v = c ∨ D v)
    (sol : Solves G (A_in ⊞ onSet (fun v => v ≠ r ∧ ¬ S_in v ∧ v ≠ c ∧ ¬ D v)) r) :
    (∃ w, D w ∧ Can G A_in (single w 2)) ∨
    Can G A_in (single c 4) ∨
    (Can G A_in (single c 2) ∧ ReachR G r (fun v => v = c ∨ (v ≠ r ∧ ¬ S_in v ∧ v ≠ c ∧ ¬ D v)) c) ∨
    (∃ w, D w ∧ Can G A_in (single c 2 ⊞ single w 1) ∧
      ∃ u, Join G (fun v => v = c ∨ (v ≠ r ∧ ¬ S_in v ∧ v ≠ c ∧ ¬ D v)) c u ∧ G.adj u w) := by
  apply Classical.byContradiction; intro no
  have h1 : ∀ w, D w → ¬ Can G A_in (single w 2) := fun w hw hc => no (.inl ⟨w, hw, hc⟩)
  have h2 : ¬ Can G A_in (single c 4) := fun hc => no (.inr (.inl hc))
  let S_out : V → Prop := fun v => v ≠ r ∧ ¬ S_in v ∧ v ≠ c ∧ ¬ D v
  let OutC : V → Prop := fun v => v = c ∨ S_out v
  have h3 : Can G A_in (single c 2) → ¬ ReachR G r OutC c := fun hc hr => no (.inr (.inr (.inl ⟨hc, hr⟩)))
  have h4 : ∀ w, D w → Can G A_in (single c 2 ⊞ single w 1) → ¬ (∃ u, Join G OutC c u ∧ G.adj u w) :=
    fun w hw hc hj => no (.inr (.inr (.inr ⟨w, hw, hc, hj⟩)))
  let In : V → Prop := fun v => S_in v ∨ v = c ∨ D v
  let C_out : V → Prop := fun v => S_out v ∧ Join G OutC c v
  let D_out : V → Prop := fun w => D w ∧ ∃ u, Join G OutC c u ∧ G.adj u w
  have can_single_of_reach : ∀ {E_in : Board V} {v : V} {k : Nat}, Reach G A_in E_in → k ≤ E_in v →
      Can G A_in (single v k) := fun {E_in v k} hR hk =>
    ⟨E_in, hR, fun u => by
      by_cases e : u = v
      · subst u; simp [single]; exact hk
      · simp [single, e]⟩
  have hE_d : ∀ {E_in : Board V}, Reach G A_in E_in → ∀ w, D w → E_in w ≤ 1 := fun hR w hw =>
    Classical.byContradiction fun big => h1 w hw (can_single_of_reach hR (by omega))
  have hE_c : ∀ {E_in : Board V}, Reach G A_in E_in → E_in c ≤ 3 := fun hR =>
    Classical.byContradiction fun big => h2 (can_single_of_reach hR (by omega))
  have hE_dw : ∀ {E_in : Board V}, Reach G A_in E_in → 2 ≤ E_in c → ∀ w, D_out w → E_in w = 0 :=
    fun {E_in} hR hc2 w ⟨dw, hj⟩ => by
      apply Classical.byContradiction; intro nz
      have cw : c ≠ w := fun e => dc (e ▸ dw)
      refine h4 w dw ⟨E_in, hR, fun u => ?_⟩ hj
      by_cases e1 : u = c
      · subst u; simp [addBoard, single, cw]; exact hc2
      · by_cases e2 : u = w
        · subst u; simp [addBoard, single, e1]; omega
        · simp [addBoard, single, e1, e2]
  have h_no_in_out : ∀ {u v : V}, S_out u → G.adj u v → ¬ S_in v := fun {u v} hu uv sv => by
    rcases ex v u sv (G.symm uv) with s | e | d
    · exact hu.2.1 s
    · exact hu.2.2.1 e
    · exact hu.2.2.2 d
  -- 3-mode simulation invariant on `Reach G (A_in ⊞ onSet S_out) E`:
  let Inv : Board V → Prop := fun E =>
    E r = 0 ∧
    ((∃ E_in, Reach G A_in E_in ∧ (∀ v, In v → E v ≤ E_in v) ∧ (∀ v, S_out v → E v ≤ 1)) ∨
     (∃ E_in p, Reach G A_in E_in ∧ 2 ≤ E_in c ∧ C_out p ∧
        (∀ v, In v → E v + (if v = c then 2 else 0) ≤ E_in v) ∧
        (∀ v, S_out v → E v ≤ if v = p then 2 else 1)) ∨
     (∃ E_in w₀, Reach G A_in E_in ∧ 2 ≤ E_in c ∧ D_out w₀ ∧
        (∀ v, In v → E v + (if v = c then 2 else 0) ≤ E_in v + (if v = w₀ then 1 else 0)) ∧
        (∀ v, S_out v → E v ≤ 1)))
  have main : ∀ E, Reach G (A_in ⊞ onSet S_out) E → Inv E := by
    intro E hR
    induction hR with
    | refl =>
      have a_r : A_in r = 0 := Classical.byContradiction fun h => by
        rcases supp r (by omega) with s | e | d
        · exact sr s
        · exact cr e.symm
        · exact dr d
      refine ⟨by simp [addBoard, onSet, S_out, a_r], .inl ⟨A_in, .refl A_in, fun v hv => ?_, fun v hv => ?_⟩⟩
      · have nO : ¬ S_out v := fun o => hv.elim o.2.1 (fun h => h.elim o.2.2.1 o.2.2.2)
        simp [addBoard, onSet, nO]
      · have a0 : A_in v = 0 := Classical.byContradiction fun h =>
          (supp v (by omega)).elim hv.2.1 (fun h' => h'.elim hv.2.2.1 hv.2.2.2)
        simp [addBoard, onSet, hv, a0]
    | @tail A E _ st ih =>
      obtain ⟨Ar, hmode⟩ := ih
      obtain ⟨x, y, xy, two, ax, ay, rest⟩ := st
      have xy_ne : x ≠ y := fun e => G.irrefl _ (e ▸ xy)
      have xr : x ≠ r := fun e => by rw [e, Ar] at two; omega
      have hV_part : ∀ v, v = r ∨ In v ∨ S_out v := fun v => by
        by_cases vr : v = r; · exact .inl vr
        by_cases iv : In v; · exact .inr (.inl iv)
        exact .inr (.inr ⟨vr, fun s => iv (.inl s), fun e => iv (.inr (.inl e)), fun d => iv (.inr (.inr d))⟩)
      rcases hmode with ⟨E_in, hRS, hIn, hOut⟩ | ⟨E_in, p, hRS, hc2, hp, hIn, hOut⟩ | ⟨E_in, w₀, hRS, hc2, hw₀, hIn, hOut⟩
      · -- Mode 0
        have xIn : In x := by
          rcases hV_part x with rfl | i | o
          · exact absurd rfl xr
          · exact i
          · have := hOut x o; omega
        have nDx : ¬ D x := fun dx => by have := hIn x (.inr (.inr dx)); have := hE_d hRS x dx; omega
        rcases xIn with sx | xc | dx
        · -- `S_in x` → `In y`
          have yIn : In y := ex x y sx xy
          have yr : y ≠ r := fun e => yIn.elim (fun s => sr (e ▸ s)) (fun h => h.elim (fun h => cr (h.symm.trans e)) (fun d => dr (e ▸ d)))
          have eSx : 2 ≤ E_in x := Nat.le_trans two (hIn x (.inl sx))
          refine ⟨by rw [rest r xr.symm yr.symm]; exact Ar,
            .inl ⟨hop E_in x y, Reach.tail hRS (hop_step xy eSx), fun v hv => ?_, fun v hv => ?_⟩⟩
          · by_cases vx : v = x
            · subst v; have := hIn x (.inl sx); simp only [hop, if_true]; omega
            · by_cases vy : v = y
              · subst v; have := hIn y yIn; simp only [hop, if_neg vx, if_true]; omega
              · rw [rest v vx vy]; simp only [hop, if_neg vx, if_neg vy]; exact hIn v hv
          · have vx : v ≠ x := fun e => hv.2.1 (e ▸ sx)
            have vy : v ≠ y := fun e => yIn.elim (fun s => hv.2.1 (e ▸ s)) (fun h => h.elim (fun h => hv.2.2.1 (e.trans h)) (fun d => hv.2.2.2 (e ▸ d)))
            rw [rest v vx vy]; exact hOut v hv
        · -- `x = c`
          subst xc
          have eSc : 2 ≤ E_in x := Nat.le_trans two (hIn x (.inr (.inl rfl)))
          rcases hV_part y with rfl | yIn | yOut
          · exact absurd ⟨x, .refl (.inl rfl), xy⟩ (h3 (can_single_of_reach hRS eSc))
          · have yr : y ≠ r := fun e => yIn.elim (fun s => sr (e ▸ s)) (fun h => h.elim (fun h => cr (h.symm.trans e)) (fun d => dr (e ▸ d)))
            refine ⟨by rw [rest r xr.symm yr.symm]; exact Ar,
              .inl ⟨hop E_in x y, Reach.tail hRS (hop_step xy eSc), fun v hv => ?_, fun v hv => ?_⟩⟩
            · by_cases vx : v = x
              · subst v; have := hIn x (.inr (.inl rfl)); simp only [hop, if_true]; omega
              · by_cases vy : v = y
                · subst v; have := hIn y yIn; simp only [hop, if_neg vx, if_true]; omega
                · rw [rest v vx vy]; simp only [hop, if_neg vx, if_neg vy]; exact hIn v hv
            · have vx : v ≠ x := hv.2.2.1
              have vy : v ≠ y := fun e => yIn.elim (fun s => hv.2.1 (e ▸ s)) (fun h => h.elim (fun h => hv.2.2.1 (e.trans h)) (fun d => hv.2.2.2 (e ▸ d)))
              rw [rest v vx vy]; exact hOut v hv
          · -- `y ∈ S_out` → transitions to Mode 1 with `(E_in, p := y)`!
            refine ⟨by rw [rest r xr.symm yOut.1.symm]; exact Ar,
              .inr (.inl ⟨E_in, y, hRS, eSc, ⟨yOut, (Join.refl (.inl rfl)).tail xy (.inr yOut)⟩, fun v hv => ?_, fun v hv => ?_⟩)⟩
            · by_cases vc : v = x
              · subst v; have := hIn x (.inr (.inl rfl)); simp only [if_true]; omega
              · have vy : v ≠ y := fun e => hv.elim (fun s => yOut.2.1 (e ▸ s)) (fun h => h.elim (fun h => yOut.2.2.1 (e.symm.trans h)) (fun d => yOut.2.2.2 (e ▸ d)))
                rw [rest v vc vy]; simp only [if_neg vc]; have := hIn v hv; omega
            · by_cases vy : v = y
              · subst v; have := hOut y yOut; simp only [if_true]; omega
              · rw [rest v hv.2.2.1 vy]; simp only [if_neg vy]; exact hOut v hv
        · exact absurd dx nDx
      · -- Mode 1 (`E_in, p ∈ C_out`)
        have xc : x ≠ c := fun e => by
          have hc := hIn c (.inr (.inl rfl)); have he := hE_c hRS; simp only [if_true] at hc; rw [e] at two; omega
        have nDx : ¬ D x := fun dx => by
          have hx := hIn x (.inr (.inr dx)); have he := hE_d hRS x dx
          simp only [if_neg xc] at hx; omega
        rcases hV_part x with rfl | xIn | xOut
        · exact absurd rfl xr
        · have sx : S_in x := xIn.resolve_right fun h => h.elim xc nDx
          have yIn : In y := ex x y sx xy
          have yr : y ≠ r := fun e => yIn.elim (fun s => sr (e ▸ s)) (fun h => h.elim (fun h => cr (h.symm.trans e)) (fun d => dr (e ▸ d)))
          have eSx : 2 ≤ E_in x := by have hx := hIn x (.inl sx); simp only [if_neg xc] at hx; omega
          refine ⟨by rw [rest r xr.symm yr.symm]; exact Ar,
            .inr (.inl ⟨hop E_in x y, p, Reach.tail hRS (hop_step xy eSx), ?_, hp, fun v hv => ?_, fun v hv => ?_⟩)⟩
          · by_cases cy : c = y
            · subst cy; simp only [hop, if_neg xc.symm, if_true]; omega
            · simp only [hop, if_neg xc.symm, if_neg cy]; exact hc2
          · by_cases vx : v = x
            · subst v; have hx := hIn x (.inl sx); simp only [hop, if_true, if_neg xc] at hx ⊢; omega
            · by_cases vy : v = y
              · subst v; have hy := hIn y yIn; simp only [hop, if_neg vx, if_true]
                by_cases vc : y = c
                · subst vc; simp only [if_true] at hy ⊢; omega
                · simp only [if_neg vc] at hy ⊢; omega
              · rw [rest v vx vy]; simp only [hop, if_neg vx, if_neg vy]; exact hIn v hv
          · have vx : v ≠ x := fun e => hv.2.1 (e ▸ sx)
            have vy : v ≠ y := fun e => yIn.elim (fun s => hv.2.1 (e ▸ s)) (fun h => h.elim (fun h => hv.2.2.1 (e.trans h)) (fun d => hv.2.2.2 (e ▸ d)))
            rw [rest v vx vy]; exact hOut v hv
        · -- `x ∈ S_out`, so `x = p`!
          have xp : x = p := Classical.byContradiction fun h => by have := hOut x xOut; simp only [if_neg h] at this; omega
          subst xp
          rcases hV_part y with rfl | yIn | yOut
          · exact absurd ⟨x, hp.2, xy⟩ (h3 (can_single_of_reach hRS hc2))
          · rcases yIn with sy | yc | dy
            · exact absurd sy (h_no_in_out hp.1 xy)
            · -- `y = c`: drops back to Mode 0!
              subst yc
              refine ⟨by rw [rest r xr.symm cr.symm]; exact Ar,
                .inl ⟨E_in, hRS, fun v hv => ?_, fun v hv => ?_⟩⟩
              · by_cases vc : v = y
                · subst v; have := hIn y (.inr (.inl rfl)); simp only [if_true] at this; omega
                · have vx : v ≠ x := fun e => hv.elim (fun s => hp.1.2.1 (e ▸ s)) (fun h => h.elim (fun h => hp.1.2.2.1 (e.symm.trans h)) (fun d => hp.1.2.2.2 (e ▸ d)))
                  rw [rest v vx vc]; have := hIn v hv; simp only [if_neg vc] at this; omega
              · by_cases vx : v = x
                · subst v; have := hOut x xOut; simp only [if_true] at this; omega
                · rw [rest v vx hv.2.2.1]; have := hOut v hv; simp only [if_neg vx] at this; exact this
            · -- `y ∈ D`: transitions to Mode 2 with `(E_in, w₀ := y)`!
              have yr : y ≠ r := fun e => dr (e ▸ dy)
              refine ⟨by rw [rest r xr.symm yr.symm]; exact Ar,
                .inr (.inr ⟨E_in, y, hRS, hc2, ⟨dy, x, hp.2, xy⟩, fun v hv => ?_, fun v hv => ?_⟩)⟩
              · by_cases vy : v = y
                · subst v; have := hIn y (.inr (.inr dy)); have yc : y ≠ c := fun e => dc (e ▸ dy)
                  simp only [if_neg yc, if_true] at this ⊢; omega
                · have vx : v ≠ x := fun e => hv.elim (fun s => hp.1.2.1 (e ▸ s)) (fun h => h.elim (fun h => hp.1.2.2.1 (e.symm.trans h)) (fun d => hp.1.2.2.2 (e ▸ d)))
                  rw [rest v vx vy]; simp only [if_neg vy]; have := hIn v hv; omega
              · by_cases vx : v = x
                · subst v; have := hOut x xOut; simp only [if_true] at this; omega
                · have vy : v ≠ y := fun e => hv.2.2.2 (e ▸ dy)
                  rw [rest v vx vy]; have := hOut v hv; simp only [if_neg vx] at this; exact this
          · -- `y ∈ S_out`: stays in Mode 1 with `(E_in, p := y)`!
            refine ⟨by rw [rest r xr.symm yOut.1.symm]; exact Ar,
              .inr (.inl ⟨E_in, y, hRS, hc2, ⟨yOut, hp.2.tail xy (.inr yOut)⟩, fun v hv => ?_, fun v hv => ?_⟩)⟩
            · have vx : v ≠ x := fun e => hv.elim (fun s => hp.1.2.1 (e ▸ s)) (fun h => h.elim (fun h => hp.1.2.2.1 (e.symm.trans h)) (fun d => hp.1.2.2.2 (e ▸ d)))
              have vy : v ≠ y := fun e => hv.elim (fun s => yOut.2.1 (e ▸ s)) (fun h => h.elim (fun h => yOut.2.2.1 (e.symm.trans h)) (fun d => yOut.2.2.2 (e ▸ d)))
              rw [rest v vx vy]; exact hIn v hv
            · by_cases vy : v = y
              · subst v; have := hOut y yOut; simp only [if_neg xy_ne.symm, if_true] at this ⊢; omega
              · by_cases vx : v = x
                · subst v; have := hOut x xOut; simp only [if_true, if_neg vy] at this ⊢; omega
                · rw [rest v vx vy]; have := hOut v hv; simp only [if_neg vx, if_neg vy] at this ⊢; exact this
      · -- Mode 2 (`E_in, w₀ ∈ D_out`)
        have cw₀ : c ≠ w₀ := fun e => dc (e ▸ hw₀.1)
        have xc : x ≠ c := fun e => by
          have hc := hIn c (.inr (.inl rfl)); have he := hE_c hRS; simp only [if_true, if_neg cw₀] at hc; rw [e] at two; omega
        have nDx : ¬ D x := fun dx => by
          by_cases xw : x = w₀
          · subst xw; have hx := hIn x (.inr (.inr dx)); have he := hE_dw hRS hc2 x hw₀
            simp only [if_neg xc, if_true] at hx; omega
          · have hx := hIn x (.inr (.inr dx)); have he := hE_d hRS x dx
            simp only [if_neg xc, if_neg xw] at hx; omega
        have xIn : In x := by
          rcases hV_part x with rfl | i | o
          · exact absurd rfl xr
          · exact i
          · have := hOut x o; omega
        have sx : S_in x := xIn.resolve_right fun h => h.elim xc nDx
        have xw₀ : x ≠ w₀ := fun e => disj x sx (e ▸ hw₀.1)
        have yIn : In y := ex x y sx xy
        have yr : y ≠ r := fun e => yIn.elim (fun s => sr (e ▸ s)) (fun h => h.elim (fun h => cr (h.symm.trans e)) (fun d => dr (e ▸ d)))
        have eSx : 2 ≤ E_in x := by have hx := hIn x (.inl sx); simp only [if_neg xc, if_neg xw₀] at hx; omega
        refine ⟨by rw [rest r xr.symm yr.symm]; exact Ar,
          .inr (.inr ⟨hop E_in x y, w₀, Reach.tail hRS (hop_step xy eSx), ?_, hw₀, fun v hv => ?_, fun v hv => ?_⟩)⟩
        · by_cases cy : c = y
          · subst cy; simp only [hop, if_neg xc.symm, if_true]; omega
          · simp only [hop, if_neg xc.symm, if_neg cy]; exact hc2
        · by_cases vx : v = x
          · subst v; have hx := hIn x (.inl sx); simp only [hop, if_true, if_neg xc, if_neg xw₀] at hx ⊢; omega
          · by_cases vy : v = y
            · subst v; have hy := hIn y yIn; simp only [hop, if_neg vx, if_true]
              by_cases vc : y = c
              · subst vc; simp only [if_true, if_neg cw₀] at hy ⊢; omega
              · by_cases vw : y = w₀
                · subst vw; simp only [if_neg vc, if_true] at hy ⊢; omega
                · simp only [if_neg vc, if_neg vw] at hy ⊢; omega
            · rw [rest v vx vy]; simp only [hop, if_neg vx, if_neg vy]; exact hIn v hv
        · have vx : v ≠ x := fun e => hv.2.1 (e ▸ sx)
          have vy : v ≠ y := fun e => yIn.elim (fun s => hv.2.1 (e ▸ s)) (fun h => h.elim (fun h => hv.2.2.1 (e.trans h)) (fun d => hv.2.2.2 (e ▸ d)))
          rw [rest v vx vy]; exact hOut v hv
  obtain ⟨E, hR, hr⟩ := sol
  have := (main E hR).1
  omega

/-! ## Section 5: Lemma L3 (`GuardCode` Type A & Type B multi-coding engine) -/

open Classical in
/-- A single coding `k : V → Nat` with threshold `N` on `L(Z, x) = (1 off {r} ∪ Z) + single x 6`
    over a guarded region `W`. -/
structure GuardCode (G : Graph V) (r : V) (Z W : V → Prop) (x : V) where
  k : V → Nat
  N : Nat
  edge : ∀ u v, W u → G.adj u v → gain (k v) ≤ loss (k u)
  start : total G.verts (fun v => wo (k v) ((if v = r ∨ Z v then 0 else 1) + if v = x then 6 else 0)) ≤ N

open Classical in
/-- Run any indexed family of `GuardCode`s against `UpN G r` (`|Z| ≤ 5`). -/
theorem GuardCode.run {ι : Type} {Z W : V → Prop} {x : V} (up : UpN G r)
    (zr : ¬ Z r) (few : sites G Z ≤ 5) (hx : W x) (wr : ¬ W r)
    (codes : ι → GuardCode G r Z W x)
    (exit : ∀ u v, W u → G.adj u v → ¬ W v → v ≠ r ∧ ∃ i, (codes i).N < wo ((codes i).k v) 2) : False := by
  let L : Board V := fun v => (if v = r ∨ Z v then 0 else 1) + if v = x then 6 else 0
  have hL : Solves G L r := upN_three_pairs up zr few x
  have h_out : ∀ v, ¬ W v → L v ≤ 1 := fun v hv => by
    have vx : v ≠ x := fun e => hv (e ▸ hx)
    simp only [L, if_neg vx]; split <;> omega
  have h_r0 : L r = 0 := by
    have rx : r ≠ x := fun e => wr (e ▸ hx)
    simp [L, rx]
  exact guard (ι := ι) (W := W) (k := fun i => (codes i).k) (N := fun i => (codes i).N)
    (fun i u v hu uv => (codes i).edge u v hu uv) exit (fun i => (codes i).start) h_out wr h_r0 hL

open Classical in
/-- **Type A coding (`N = 3`):** `k = 1` on `X` (`x ∈ X`), `k = 2` on `H_A ⊆ Z` (`L = 0`),
    `k = 3` on `M`, `k = 4` on `D_A ⊆ Z` (`wo 4 2 = 4 > 3`). -/
noncomputable def GuardCode.typeA {Z W : V → Prop} {x : V}
    (X H_A M D_A : V → Prop) (hx : X x)
    (hH : ∀ v, H_A v → Z v) (hD : ∀ v, D_A v → Z v)
    (coverW : ∀ u, W u → X u ∨ H_A u ∨ M u)
    (ex1 : ∀ u v, W u → X u → G.adj u v → X v ∨ H_A v)
    (ex23 : ∀ u v, W u → (H_A u ∨ M u) → G.adj u v → X v ∨ H_A v ∨ M v ∨ D_A v) :
    GuardCode G r Z W x where
  k := fun v => if X v then 1 else if H_A v then 2 else if M v then 3 else if D_A v then 4 else 0
  N := 3
  edge := fun u v hu uv => by
    by_cases xu : X u
    · simp only [if_pos xu]
      rcases ex1 u v hu xu uv with xv | hv
      · simp only [if_pos xv]; decide
      · by_cases xv : X v
        · simp only [if_pos xv]; decide
        · simp only [if_neg xv, if_pos hv]; decide
    · have hm : H_A u ∨ M u := (coverW u hu).resolve_left xu
      have l2 : 2 ≤ loss (if X u then 1 else if H_A u then 2 else if M u then 3 else if D_A u then 4 else 0) := by
        simp only [if_neg xu]
        by_cases ha : H_A u
        · simp only [if_pos ha]; decide
        · simp only [if_neg ha, if_pos (hm.resolve_left ha)]; decide
      have g2 : gain (if X v then 1 else if H_A v then 2 else if M v then 3 else if D_A v then 4 else 0) ≤ 2 := by
        split; decide; split; decide; split; decide; split <;> decide
      exact Nat.le_trans g2 l2
  start := by
    refine start_le (a := x) (b := x) (c := x) (n := 3) (m := 0) (l := 0) (fun v => ?_) (by omega)
    by_cases vx : v = x
    · subst v; simp only [if_pos hx, if_true, wo]; split <;> omega
    · simp only [if_neg vx, Nat.add_zero]
      by_cases xv : X v
      · simp only [if_pos xv, wo]; split <;> omega
      · by_cases hv : H_A v
        · simp only [if_neg xv, if_pos hv, if_pos (Or.inr (hH v hv)), wo]; omega
        · by_cases mv : M v
          · simp only [if_neg xv, if_neg hv, if_pos mv, wo]; split <;> omega
          · by_cases dv : D_A v
            · simp only [if_neg xv, if_neg hv, if_neg mv, if_pos dv, if_pos (Or.inr (hD v dv)), wo]; omega
            · simp only [if_neg xv, if_neg hv, if_neg mv, if_neg dv, wo]; omega

open Classical in
/-- Helper: a `GuardCode.typeA` blocks any `v ∈ D_A` outside `X ∪ H_A ∪ M`. -/
theorem GuardCode.typeA_blocks {Z W : V → Prop} {x v : V}
    {X H_A M D_A : V → Prop} {hx : X x} {hH : ∀ u, H_A u → Z u} {hD : ∀ u, D_A u → Z u}
    {coverW : ∀ u, W u → X u ∨ H_A u ∨ M u}
    {ex1 : ∀ u w, W u → X u → G.adj u w → X w ∨ H_A w}
    {ex23 : ∀ u w, W u → (H_A u ∨ M u) → G.adj u w → X w ∨ H_A w ∨ M w ∨ D_A w}
    (dv : D_A v) (nx : ¬ X v) (nh : ¬ H_A v) (nm : ¬ M v) :
    (GuardCode.typeA (G := G) (r := r) (Z := Z) (W := W) (x := x) X H_A M D_A hx hH hD coverW ex1 ex23).N <
      wo ((GuardCode.typeA (G := G) (r := r) (Z := Z) (W := W) (x := x) X H_A M D_A hx hH hD coverW ex1 ex23).k v) 2 := by
  simp only [GuardCode.typeA, if_neg nx, if_neg nh, if_neg nm, if_pos dv]; decide

open Classical in
/-- **Type B coding (`N = 6`):** `k = 1` on `X` (`x ∈ X`), `k = 2` on `{q} ∪ H₀` (`H₀ ⊆ Z`),
    `k = 3` on `M`, `k = 4` on `{h} ∪ H₄` (`H₄ ⊆ Z`), `k = 5` on `U_far`, `k = 6` on `D_B ⊆ Z` (`wo 6 2 = 8 > 6`).
    Needs ZERO disjointness assumptions between `x, q, h, X, H₀, M, H₄, U_far`! -/
noncomputable def GuardCode.typeB {Z W : V → Prop} {x : V}
    (X : V → Prop) (q : V) (H₀ M : V → Prop) (h : V) (H₄ U_far D_B : V → Prop) (hx : X x)
    (hH₀ : ∀ v, H₀ v → Z v) (hH₄ : ∀ v, H₄ v → Z v) (hD : ∀ v, D_B v → Z v)
    (coverW : ∀ u, W u → X u ∨ u = q ∨ H₀ u ∨ M u ∨ u = h ∨ H₄ u ∨ U_far u)
    (ex1 : ∀ u v, W u → X u → G.adj u v → X v ∨ v = q ∨ H₀ v)
    (ex23 : ∀ u v, W u → (u = q ∨ H₀ u ∨ M u) → G.adj u v → X v ∨ v = q ∨ H₀ v ∨ M v ∨ v = h ∨ H₄ v)
    (ex45 : ∀ u v, W u → (u = h ∨ H₄ u ∨ U_far u) → G.adj u v →
      X v ∨ v = q ∨ H₀ v ∨ M v ∨ v = h ∨ H₄ v ∨ U_far v ∨ D_B v) :
    GuardCode G r Z W x where
  k := fun v =>
    if X v then 1
    else if v = q ∨ H₀ v then 2
    else if M v then 3
    else if v = h ∨ H₄ v then 4
    else if U_far v then 5
    else if D_B v then 6
    else 0
  N := 6
  edge := fun u v hu uv => by
    by_cases xu : X u
    · simp only [if_pos xu]
      rcases ex1 u v hu xu uv with xv | qv
      · simp only [if_pos xv]; decide
      · by_cases xv : X v
        · simp only [if_pos xv]; decide
        · simp only [if_neg xv, if_pos qv]; decide
    · by_cases q2 : u = q ∨ H₀ u ∨ M u
      · have l2 : 2 ≤ loss (if X u then 1 else if u = q ∨ H₀ u then 2 else if M u then 3
            else if u = h ∨ H₄ u then 4 else if U_far u then 5 else if D_B u then 6 else 0) := by
          simp only [if_neg xu]
          by_cases a : u = q ∨ H₀ u
          · simp only [if_pos a]; decide
          · have mu : M u := by rcases q2 with e | e | e; exact absurd (.inl e) a; exact absurd (.inr e) a; exact e
            simp only [if_neg a, if_pos mu]; decide
        have g2 : gain (if X v then 1 else if v = q ∨ H₀ v then 2 else if M v then 3
            else if v = h ∨ H₄ v then 4 else if U_far v then 5 else if D_B v then 6 else 0) ≤ 2 := by
          have hv := ex23 u v hu q2 uv
          by_cases xv : X v; · simp only [if_pos xv]; decide
          by_cases a : v = q ∨ H₀ v; · simp only [if_neg xv, if_pos a]; decide
          by_cases mv : M v; · simp only [if_neg xv, if_neg a, if_pos mv]; decide
          have b : v = h ∨ H₄ v := by
            rcases hv with h' | h' | h' | h' | h' | h'
            · exact absurd h' xv
            · exact absurd (.inl h') a
            · exact absurd (.inr h') a
            · exact absurd h' mv
            · exact .inl h'
            · exact .inr h'
          simp only [if_neg xv, if_neg a, if_neg mv, if_pos b]; decide
        exact Nat.le_trans g2 l2
      · have h45 : u = h ∨ H₄ u ∨ U_far u := by
          rcases coverW u hu with e | e | e | e | e | e | e
          · exact absurd e xu
          · exact absurd (.inl e) q2
          · exact absurd (.inr (.inl e)) q2
          · exact absurd (.inr (.inr e)) q2
          · exact .inl e
          · exact .inr (.inl e)
          · exact .inr (.inr e)
        have nq2 : ¬ (u = q ∨ H₀ u) := fun e => q2 (e.elim .inl (fun h' => .inr (.inl h')))
        have nm : ¬ M u := fun e => q2 (.inr (.inr e))
        have l4 : 4 ≤ loss (if X u then 1 else if u = q ∨ H₀ u then 2 else if M u then 3
            else if u = h ∨ H₄ u then 4 else if U_far u then 5 else if D_B u then 6 else 0) := by
          simp only [if_neg xu, if_neg nq2, if_neg nm]
          by_cases a : u = h ∨ H₄ u
          · simp only [if_pos a]; decide
          · have uf : U_far u := by rcases h45 with e | e | e; exact absurd (.inl e) a; exact absurd (.inr e) a; exact e
            simp only [if_neg a, if_pos uf]; decide
        have g4 : gain (if X v then 1 else if v = q ∨ H₀ v then 2 else if M v then 3
            else if v = h ∨ H₄ v then 4 else if U_far v then 5 else if D_B v then 6 else 0) ≤ 4 := by
          split; decide; split; decide; split; decide; split; decide; split; decide; split <;> decide
        exact Nat.le_trans g4 l4
  start := by
    refine start_le (a := x) (b := q) (c := h) (n := 3) (m := 1) (l := 2) (fun v => ?_) (by omega)
    by_cases vx : v = x
    · subst v; simp only [if_pos hx, if_true, wo]; split <;> omega
    · simp only [if_neg vx, Nat.add_zero]
      by_cases xv : X v
      · simp only [if_pos xv, wo]; split <;> omega
      · by_cases vq : v = q
        · subst v; simp only [if_neg xv, if_true, true_or, wo]; split <;> omega
        · by_cases h0v : H₀ v
          · simp only [if_neg xv, if_pos (Or.inr h0v : v = q ∨ H₀ v), if_pos (Or.inr (hH₀ v h0v)), wo]; omega
          · have n2 : ¬ (v = q ∨ H₀ v) := not_or.2 ⟨vq, h0v⟩
            by_cases mv : M v
            · simp only [if_neg xv, if_neg n2, if_pos mv, wo]; split <;> omega
            · by_cases vh : v = h
              · subst v; simp only [if_neg xv, if_neg n2, if_neg mv, if_true, true_or, wo]; split <;> omega
              · by_cases h4v : H₄ v
                · simp only [if_neg xv, if_neg n2, if_neg mv, if_pos (Or.inr h4v : v = h ∨ H₄ v),
                    if_pos (Or.inr (hH₄ v h4v)), wo]; omega
                · have n4 : ¬ (v = h ∨ H₄ v) := not_or.2 ⟨vh, h4v⟩
                  by_cases ufv : U_far v
                  · simp only [if_neg xv, if_neg n2, if_neg mv, if_neg n4, if_pos ufv, wo]; split <;> omega
                  · by_cases dbv : D_B v
                    · simp only [if_neg xv, if_neg n2, if_neg mv, if_neg n4, if_neg ufv, if_pos dbv,
                        if_pos (Or.inr (hD v dbv)), wo]; omega
                    · simp only [if_neg xv, if_neg n2, if_neg mv, if_neg n4, if_neg ufv, if_neg dbv, wo]; omega

open Classical in
/-- Helper: a `GuardCode.typeB` blocks any `v ∈ D_B` outside layers 1..5. -/
theorem GuardCode.typeB_blocks {Z W : V → Prop} {x q h v : V}
    {X H₀ M H₄ U_far D_B : V → Prop} {hx : X x}
    {hH₀ : ∀ u, H₀ u → Z u} {hH₄ : ∀ u, H₄ u → Z u} {hD : ∀ u, D_B u → Z u}
    {coverW : ∀ u, W u → X u ∨ u = q ∨ H₀ u ∨ M u ∨ u = h ∨ H₄ u ∨ U_far u}
    {ex1 : ∀ u w, W u → X u → G.adj u w → X w ∨ w = q ∨ H₀ w}
    {ex23 : ∀ u w, W u → (u = q ∨ H₀ u ∨ M u) → G.adj u w → X w ∨ w = q ∨ H₀ w ∨ M w ∨ w = h ∨ H₄ w}
    {ex45 : ∀ u w, W u → (u = h ∨ H₄ u ∨ U_far u) → G.adj u w →
      X w ∨ w = q ∨ H₀ w ∨ M w ∨ w = h ∨ H₄ w ∨ U_far w ∨ D_B w}
    (dv : D_B v) (nx : ¬ X v) (nq : v ≠ q) (nh0 : ¬ H₀ v) (nm : ¬ M v) (nh : v ≠ h) (nh4 : ¬ H₄ v) (nuf : ¬ U_far v) :
    (GuardCode.typeB (G := G) (r := r) (Z := Z) (W := W) (x := x) X q H₀ M h H₄ U_far D_B hx hH₀ hH₄ hD coverW ex1 ex23 ex45).N <
      wo ((GuardCode.typeB (G := G) (r := r) (Z := Z) (W := W) (x := x) X q H₀ M h H₄ U_far D_B hx hH₀ hH₄ hD coverW ex1 ex23 ex45).k v) 2 := by
  simp only [GuardCode.typeB, if_neg nx, if_neg (not_or.2 ⟨nq, nh0⟩), if_neg nm, if_neg (not_or.2 ⟨nh, nh4⟩), if_neg nuf, if_pos dv]
  decide

open Classical in
/-- Single-coding convenience wrapper for Type B (`N = 6`). -/
theorem guard_two_stage (up : UpN G r) {Z X H₀ M H₄ U_far : V → Prop} {x q h : V}
    (zr : ¬ Z r) (few : sites G Z ≤ 5) (hx : X x)
    (X_sub : ∀ v, X v → v ≠ r ∧ ¬ Z v) (qr : q ≠ r) (hr : h ≠ r)
    (hH₀ : ∀ v, H₀ v → Z v) (M_sub : ∀ v, M v → v ≠ r ∧ ¬ Z v)
    (hH₄ : ∀ v, H₄ v → Z v) (U_sub : ∀ v, U_far v → v ≠ r ∧ ¬ Z v)
    (ex1 : ∀ u v, X u → G.adj u v → X v ∨ v = q ∨ H₀ v)
    (ex23 : ∀ u v, (u = q ∨ H₀ u ∨ M u) → G.adj u v → X v ∨ v = q ∨ H₀ v ∨ M v ∨ v = h ∨ H₄ v)
    (ex45 : ∀ u v, (u = h ∨ H₄ u ∨ U_far u) → G.adj u v →
      X v ∨ v = q ∨ H₀ v ∨ M v ∨ v = h ∨ H₄ v ∨ U_far v ∨ Z v) : False := by
  let W : V → Prop := fun v => X v ∨ v = q ∨ H₀ v ∨ M v ∨ v = h ∨ H₄ v ∨ U_far v
  have wr : ¬ W r := fun h' => by
    rcases h' with e | e | e | e | e | e | e
    · exact (X_sub r e).1 rfl
    · exact qr e.symm
    · exact zr (hH₀ r e)
    · exact (M_sub r e).1 rfl
    · exact hr e.symm
    · exact zr (hH₄ r e)
    · exact (U_sub r e).1 rfl
  let code := GuardCode.typeB (r := r) (Z := Z) (W := W) (x := x) X q H₀ M h H₄ U_far Z hx hH₀ hH₄ (fun _ h' => h')
    (fun _ h' => h') (fun u v _ => ex1 u v) (fun u v _ => ex23 u v) (fun u v _ => ex45 u v)
  refine GuardCode.run (ι := Unit) up zr few (.inl hx) wr (fun _ => code) fun u v hu uv hv => ?_
  have zv : Z v := by
    rcases hu with e | e | e | e | e | e | e
    · rcases ex1 u v e uv with a | a | a
      · exact absurd (.inl a) hv
      · exact absurd (.inr (.inl a)) hv
      · exact absurd (.inr (.inr (.inl a))) hv
    · exact absurd (by rcases ex23 u v (.inl e) uv with a | a | a | a | a | a <;> simp [W, a]) hv
    · exact absurd (by rcases ex23 u v (.inr (.inl e)) uv with a | a | a | a | a | a <;> simp [W, a]) hv
    · exact absurd (by rcases ex23 u v (.inr (.inr e)) uv with a | a | a | a | a | a <;> simp [W, a]) hv
    · rcases ex45 u v (.inl e) uv with a | a | a | a | a | a | a | a
      · exact absurd (.inl a) hv
      · exact absurd (.inr (.inl a)) hv
      · exact absurd (.inr (.inr (.inl a))) hv
      · exact absurd (.inr (.inr (.inr (.inl a)))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inl a))))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inr (.inl a)))))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inr (.inr a)))))) hv
      · exact a
    · rcases ex45 u v (.inr (.inl e)) uv with a | a | a | a | a | a | a | a
      · exact absurd (.inl a) hv
      · exact absurd (.inr (.inl a)) hv
      · exact absurd (.inr (.inr (.inl a))) hv
      · exact absurd (.inr (.inr (.inr (.inl a)))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inl a))))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inr (.inl a)))))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inr (.inr a)))))) hv
      · exact a
    · rcases ex45 u v (.inr (.inr e)) uv with a | a | a | a | a | a | a | a
      · exact absurd (.inl a) hv
      · exact absurd (.inr (.inl a)) hv
      · exact absurd (.inr (.inr (.inl a))) hv
      · exact absurd (.inr (.inr (.inr (.inl a)))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inl a))))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inr (.inl a)))))) hv
      · exact absurd (.inr (.inr (.inr (.inr (.inr (.inr a)))))) hv
      · exact a
  refine ⟨fun e => zr (e ▸ zv), (), GuardCode.typeB_blocks zv
    (fun a => hv (.inl a)) (fun a => hv (.inr (.inl a))) (fun a => hv (.inr (.inr (.inl a))))
    (fun a => hv (.inr (.inr (.inr (.inl a))))) (fun a => hv (.inr (.inr (.inr (.inr (.inl a))))))
    (fun a => hv (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
    (fun a => hv (.inr (.inr (.inr (.inr (.inr (.inr a)))))))⟩

/-! ## Section 6: Lemma L4 (`menger_hub_exit_four`) -/

/-- If `K` is connected and `M ⊆ K` has `Shell(K, M) ⊆ {y}`, then `K \ M` is connected! -/
theorem comp_compl_of_shell_one {K M : V → Prop} {y a b : V}
    (hconn : ∀ u v, K u → K v → Join G K u v)
    (hsh : ∀ u v, M u → G.adj u v → K v → ¬ M v → v = y)
    (ka : K a) (na : ¬ M a) (kb : K b) (nb : ¬ M b) :
    Join G (fun v => K v ∧ ¬ M v) a b := by
  have j := hconn a b ka kb
  rcases j.suffix_out nb with ⟨_, j'⟩ | ⟨p, c, jp, hp, pc, jc⟩
  · exact j'
  · have cy : c = y := hsh p c hp pc jc.first.1 jc.first.2
    subst cy
    have jy : Join G (fun v => K v ∧ ¬ M v) a c := by
      rcases jp.symm.suffix_out na with ⟨nhp, _⟩ | ⟨q, d, _, hq, qd, jd⟩
      · exact absurd hp nhp
      · have dy : d = c := hsh q d hq qd jd.first.1 jd.first.2
        subst dy; exact jd.symm
    exact jy.trans jc

/-- Helper: if `S` is connected (`∀ a b, S a → S b → Join G S a b`) and `T ⊆ S` is nonempty with
    `¬ T x` (`S x`), then `∃ a b, T a ∧ S b ∧ ¬ T b ∧ G.adj a b`. -/
theorem exists_shell_of_conn {S T : V → Prop} {a₀ x : V}
    (hconn : ∀ a b, S a → S b → Join G S a b) (ha₀ : S a₀) (hTa₀ : T a₀) (hx : S x) (hnx : ¬ T x) :
    ∃ a b, T a ∧ S b ∧ ¬ T b ∧ G.adj a b := by
  obtain ⟨a, b, _, ta, sb, ntb, ab⟩ := (hconn a₀ x ha₀ hx).cross hTa₀ hnx
  exact ⟨a, b, ta, sb, ntb, ab⟩

/-- Two single-shell cuts `M₁, M₂ ⊆ K` both containing `u` and avoiding `h` (`K h`) are nested:
    either `M₁ ⊆ M₂` or `M₂ ⊆ M₁`. -/
theorem single_shell_nested {K M₁ M₂ : V → Prop} {u h y₁ y₂ : V}
    (hconn : ∀ a b, K a → K b → Join G K a b)
    (sub1 : ∀ v, M₁ v → K v) (sub2 : ∀ v, M₂ v → K v)
    (conn1 : ∀ v, M₁ v → Join G M₁ u v) (conn2 : ∀ v, M₂ v → Join G M₂ u v)
    (u1 : M₁ u) (u2 : M₂ u) (kh : K h) (nh1 : ¬ M₁ h) (nh2 : ¬ M₂ h)
    (sh1 : ∀ a b, M₁ a → G.adj a b → K b → ¬ M₁ b → b = y₁)
    (sh2 : ∀ a b, M₂ a → G.adj a b → K b → ¬ M₂ b → b = y₂) :
    (∀ v, M₁ v → M₂ v) ∨ (∀ v, M₂ v → M₁ v) := by
  have j := hconn h u kh (sub1 u u1)
  rcases j.cross (U := fun v => ¬ M₁ v ∧ ¬ M₂ v) ⟨nh1, nh2⟩ (fun z => z.1 u1) with
    ⟨q, p, kq, ⟨nq1, nq2⟩, kp, hp, qp⟩
  by_cases p1 : M₁ p
  · have qy1 : q = y₁ := sh1 p q p1 (G.symm qp) kq nq1
    have ny1_2 : ¬ M₂ y₁ := qy1 ▸ nq2
    right
    intro v hv
    exact (conn2 v hv).stay u1 fun a b ha ab m2b =>
      Classical.byContradiction fun n1b => ny1_2 (sh1 a b ha ab (sub2 b m2b) n1b ▸ m2b)
  · have p2 : M₂ p := Classical.byContradiction fun n2 => hp ⟨p1, n2⟩
    have qy2 : q = y₂ := sh2 p q p2 (G.symm qp) kq nq2
    have ny2_1 : ¬ M₁ y₂ := qy2 ▸ nq1
    left
    intro v hv
    exact (conn1 v hv).stay u2 fun a b ha ab m1b =>
      Classical.byContradiction fun n2b => ny2_1 (sh2 a b ha ab (sub1 b m1b) n2b ▸ m1b)

/-- Helper: a single-shell component `M ⊆ K` (`Shell(K, M) = {y}`, `y ∈ K \ M`) satisfies
    `∃ z, Join G M a z ∧ G.adj z y` for every `a ∈ M`. -/
theorem reach_unique_shell {K M : V → Prop} {a y : V}
    (hconn : ∀ u v, K u → K v → Join G K u v) (sub : ∀ v, M v → K v)
    (ha : M a) (ky : K y) (ny : ¬ M y)
    (sh : ∀ u v, M u → G.adj u v → K v → ¬ M v → v = y) :
    ∃ z, Join G M a z ∧ G.adj z y := by
  let C := Join G M a
  have hCa : C a := .refl ha
  have nCy : ¬ C y := fun j => ny j.last
  obtain ⟨z, w, cz, kw, ncw, zw⟩ := exists_shell_of_conn hconn (sub a ha) hCa ky nCy
  have nMw : ¬ M w := fun mw => ncw (cz.tail zw mw)
  have wy : w = y := sh z w cz.last zw kw nMw
  exact ⟨z, cz, wy ▸ zw⟩

open Classical in
/-- **One-sided Lemma L4 (`menger_hub_exit_four_one`):**
    Inside a connected odd component `K` holding two full groups `(P₁, h₁, w₁)`, `(P₂, h₂, w₂)`
    plus an extra pebble `single u 1` (`u ∈ K \ {h₁, h₂}`, with `h₁, h₂` joined in `K \ {u}`),
    and an external target `t ∉ K` (`t ∈ N(K)`, `h₁, h₂ ≁ t`), EITHER:
    - `Can G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1) (single r 1 ⊞ single t 1)` (or `Can ... (single t 2)` when `cap_t = 2`),
    - OR there is a cut `M ⊆ K` with `h₁ ∉ M ∪ N(M)`, `supp P₁ ⊆ K \ M`, `h₂ ∈ M`, `supp P₂ ⊆ M`, `u ∈ M`,
      `t ∉ N(M)`, unique `Shell(K, M) = {y}` (`K y, ¬ M y, y ≠ h₁, y ≠ h₂`), AND `¬ Join G M u h₂`. -/
theorem menger_hub_exit_four_one {C P₁ P₂ : Board V} {K : V → Prop} {h₁ w₁ h₂ w₂ u t : V}
    (hconn : ∀ a b, K a → K b → Join G K a b)
    (f₁ : FullAt G r C P₁ h₁ w₁) (f₂ : FullAt G r C P₂ h₂ w₂)
    (h₁₂ : h₁ ≠ h₂) (h₁K : K h₁) (h₂K : K h₂)
    (sP₁ : ∀ v, 1 ≤ P₁ v → K v) (sP₂ : ∀ v, 1 ≤ P₂ v → K v)
    (uK : K u) (uh₁ : u ≠ h₁) (uh₂ : u ≠ h₂)
    (h12_nu : Join G (fun v => K v ∧ v ≠ u) h₁ h₂)
    (nt : ¬ K t) (htK : ∃ v, K v ∧ G.adj v t) (nh₁t : ¬ G.adj h₁ t) (nh₂t : ¬ G.adj h₂ t)
    (cap_t : Nat) (hcap : cap_t = 1 ∨ cap_t = 2) :
    Can G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1) (single r 1 ⊞ single t 1) ∨
    (cap_t = 2 ∧ Can G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1) (single t 2)) ∨
    ∃ M : V → Prop, ∃ y : V,
      (∀ v, M v → K v) ∧ ¬ M h₁ ∧ (∀ a, M a → ¬ G.adj a h₁) ∧ (∀ v, 1 ≤ P₁ v → ¬ M v) ∧
      M h₂ ∧ (∀ v, 1 ≤ P₂ v → M v) ∧ M u ∧ (∀ a, M a → ¬ G.adj a t) ∧
      K y ∧ ¬ M y ∧ y ≠ h₁ ∧ y ≠ h₂ ∧ (∀ a b, M a → G.adj a b → K b → ¬ M b → b = y) ∧
      ¬ Join G M u h₂ := by
  let B : Board V := onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1
  have h₁t : h₁ ≠ t := fun e => nt (e ▸ h₁K)
  have h₂t : h₂ ≠ t := fun e => nt (e ▸ h₂K)
  have ut : u ≠ t := fun e => nt (e ▸ uK)
  have p1h1 : P₁ h₁ = 0 := by have := f₁.le h₁; have := f₁.even h₁; have := f₁.hub; omega
  have p2h1 : P₂ h₁ = 0 := by have := f₂.le h₁; have := f₂.even h₁; have := f₁.hub; omega
  have p1h2 : P₁ h₂ = 0 := by have := f₁.le h₂; have := f₁.even h₂; have := f₂.hub; omega
  have p2h2 : P₂ h₂ = 0 := by have := f₂.le h₂; have := f₂.even h₂; have := f₂.hub; omega
  have p1t : P₁ t = 0 := Classical.byContradiction fun h => nt (sP₁ t (by omega))
  have p2t : P₂ t = 0 := Classical.byContradiction fun h => nt (sP₂ t (by omega))
  let Sink : V → Prop := fun v => v = h₁ ∨ v = t
  let cs : V → Nat := fun v => if v = h₁ then 3 else cap_t
  let Pass : V → Prop := fun v => K v ∧ v ≠ h₁ ∧ v ≠ u
  let sup : V → Nat := fun v => P₁ v / 2 + P₂ v / 2 + if v = u then 1 else 0
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hv => by
    rcases hv with rfl | rfl
    · simp [sup, p1h1, p2h1, uh₁.symm]
    · simp [sup, p1t, p2t, ut.symm]
  have hB : ∀ v, ¬ Sink v → (@ite _ (Pass v) (Classical.propDecidable _) 1 0) + 2 * sup v ≤ B v := fun v hv => by
    have vh1 : v ≠ h₁ := fun e => hv (.inl e)
    have e1 := f₁.even v; have e2 := f₂.even v
    by_cases kv : K v
    · by_cases vu : v = u
      · subst vu
        have np : ¬ Pass v := fun p => p.2.2 rfl
        rw [if_neg np]; simp only [B, addBoard, onSet, single, sup, if_pos kv, if_true]; omega
      · have hp : Pass v := ⟨kv, vh1, vu⟩
        rw [if_pos hp]; simp only [B, addBoard, onSet, single, sup, if_pos kv, if_neg vu]; omega
    · have z1 : P₁ v = 0 := Classical.byContradiction fun h => kv (sP₁ v (by omega))
      have z2 : P₂ v = 0 := Classical.byContradiction fun h => kv (sP₂ v (by omega))
      have vu : v ≠ u := fun e => kv (e ▸ uK)
      have np : ¬ Pass v := fun p => kv p.1
      rw [if_neg np]; simp only [sup, if_neg vu, z1, z2]; omega
  rcases menger_cap (G := G) sup cs Pass Sink 4 sup0 with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨R, subR, small⟩
  · -- Flow of value 4 succeeded!
    have hcan := can_of_menger_cap (B := B) adj stop bal hB
    have hsum : into G m h₁ + into G m t = 4 := by
      have eq2 : total G.verts (fun v => if Sink v then into G m v else 0) =
          total G.verts (fun v => (if v = h₁ then into G m h₁ else 0) + (if v = t then into G m t else 0)) :=
        total_congr fun v _ => by
          by_cases e1 : v = h₁
          · subst e1; have hs : Sink v := .inl rfl; simp only [if_pos hs, if_true, if_neg h₁t, Nat.add_zero]
          · by_cases e2 : v = t
            · subst e2; have hs : Sink v := .inr rfl; simp only [if_pos hs, if_neg e1, if_true, Nat.zero_add]
            · have ns : ¬ Sink v := fun h => h.elim e1 e2; simp only [if_neg ns, if_neg e1, if_neg e2, Nat.add_zero]
      have hit' : total G.verts (fun v => if Sink v then into G m v else 0) = 4 :=
        (total_congr fun v _ => by by_cases hs : Sink v <;> simp [hs]).trans hit
      rw [eq2, total_add, total_ite_eq G.nodup (G.complete h₁), total_ite_eq G.nodup (G.complete t)] at hit'
      exact hit'
    have c1 : into G m h₁ ≤ 3 := by have := cap h₁ (.inl rfl); simp [cs] at this; exact this
    have c2 : into G m t ≤ cap_t := by have := cap t (.inr rfl); simp [cs, h₁t.symm] at this; exact this
    by_cases ht2 : 2 ≤ into G m t
    · refine .inr (.inl ⟨by omega, hcan.less fun v => ?_⟩)
      by_cases e : v = t
      · subst e; have hs : Sink v := .inr rfl; simp only [if_pos hs, single, if_true]; omega
      · simp [single, e]
    · have ih1 : into G m h₁ = 3 := by omega
      have it1 : into G m t = 1 := by omega
      have h41 : Can G B (single h₁ 4 ⊞ single t 1) := hcan.less fun v => by
        by_cases e1 : v = h₁
        · subst e1; have hs : Sink v := .inl rfl
          simp only [if_pos hs, B, addBoard, onSet, single, if_pos h₁K, if_true, if_neg h₁t]; omega
        · by_cases e2 : v = t
          · subst e2; have hs : Sink v := .inr rfl
            simp only [if_pos hs, addBoard, single, if_neg e1, if_true]; omega
          · simp [addBoard, single, e1, e2]
      have hwin : Can G (single h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers f₁.hw f₁.door.1)
      exact .inl (h41.trans (hwin.left (single t 1)))
  · -- Cut `R` of value `< 4`!
    let M : V → Prop := fun v => R v ∧ K v
    have hM_sub : ∀ v, M v → K v := fun _ h => h.2
    have hM_nh1 : ¬ M h₁ := fun h => subR h₁ h.1 (.inl rfl)
    have hM_nt : ¬ M t := fun h => nt h.2
    have hsup_eq : total G.verts (fun v => if ¬ M v then sup v else 0) =
        total G.verts (fun v => if ¬ R v then sup v else 0) :=
      total_congr fun v _ => by
        by_cases kv : K v
        · by_cases rv : R v <;> simp [M, rv, kv]
        · have z1 : P₁ v = 0 := Classical.byContradiction fun h => kv (sP₁ v (by omega))
          have z2 : P₂ v = 0 := Classical.byContradiction fun h => kv (sP₂ v (by omega))
          have vu : v ≠ u := fun e => kv (e ▸ uK)
          simp [sup, z1, z2, vu]
    have hcut_le : total G.verts (fun w => if ¬ M w ∧ ∃ a, M a ∧ G.adj a w then
          (if Sink w then cs w else if Pass w then 1 else 0) else 0) ≤
        total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
          (if Sink w then cs w else if Pass w then 1 else 0) else 0) :=
      total_le_total fun w _ => by
        by_cases h1 : ¬ M w ∧ ∃ a, M a ∧ G.adj a w
        · by_cases rw : R w
          · have nkw : ¬ K w := fun kw => h1.1 ⟨rw, kw⟩
            have nsw : ¬ Sink w := fun sw => subR w rw sw
            have npw : ¬ Pass w := fun pw => nkw pw.1
            simp [h1, nsw, npw]
          · obtain ⟨a, ha, aw⟩ := h1.2
            have h2 : ¬ R w ∧ ∃ u, R u ∧ G.adj u w := ⟨rw, a, ha.1, aw⟩
            simp [h1, h2]
        · simp [h1]
    have hsmall : total G.verts (fun v => if ¬ M v then sup v else 0) +
        total G.verts (fun w => if ¬ M w ∧ ∃ a, M a ∧ G.adj a w then
          (if Sink w then cs w else if Pass w then 1 else 0) else 0) ≤ 3 := by
      have eqA : total G.verts (fun v => if ¬ R v then sup v else 0) =
          total G.verts (fun v => @ite _ (¬ R v) (Classical.propDecidable _) (sup v) 0) :=
        total_congr fun v _ => by by_cases h : ¬ R v <;> simp [h]
      have eqB : total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (if Sink w then cs w else if Pass w then 1 else 0) else 0) =
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) :=
        total_congr fun w _ => by
          by_cases h : ¬ R w ∧ ∃ u, R u ∧ G.adj u w
          · by_cases s : Sink w <;> by_cases p : Pass w <;> simp [h, s, p]
          · simp [h]
      have hsm : total G.verts (fun v => if ¬ R v then sup v else 0) +
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (if Sink w then cs w else if Pass w then 1 else 0) else 0) < 4 := by
        rw [eqB]; exact small
      omega
    have hbd_split : ∀ (a_h1 : Prop) (a_t : Prop),
        (a_h1 ↔ ∃ a, M a ∧ G.adj a h₁) → (a_t ↔ ∃ a, M a ∧ G.adj a t) →
        total G.verts (fun w => if ¬ M w ∧ ∃ a, M a ∧ G.adj a w then
          (if Sink w then cs w else if Pass w then 1 else 0) else 0) =
        (if a_h1 then 3 else 0) + (if a_t then cap_t else 0) +
        sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) := by
      intro ah1 at_ h1_iff h2_iff
      unfold sites
      rw [← total_ite_eq G.nodup (G.complete h₁) (if ah1 then 3 else 0),
        ← total_ite_eq G.nodup (G.complete t) (if at_ then cap_t else 0), ← total_add, ← total_add]
      refine total_congr fun w _ => ?_
      by_cases e1 : w = h₁
      · subst e1; simp only [if_true, if_neg h₁t, Sink, cs, Pass, hM_nh1, not_false_eq_true, true_and, and_false, false_and, if_false, Nat.add_zero]
        by_cases ha : ah1
        · rw [if_pos ha, if_pos (h1_iff.1 ha)]; simp
        · rw [if_neg ha, if_neg (fun h => ha (h1_iff.2 h))]; simp
      · by_cases e2 : w = t
        · subst e2; simp only [if_neg e1, if_true, Sink, cs, Pass, hM_nt, nt, not_false_eq_true, true_and, false_and, if_false, Nat.zero_add, Nat.add_zero]
          by_cases ha : at_
          · rw [if_pos ha, if_pos (h2_iff.1 ha)]; simp
          · rw [if_neg ha, if_neg (fun h => ha (h2_iff.2 h))]
        · have ns : ¬ Sink w := fun h => h.elim e1 e2
          simp only [if_neg e1, if_neg e2, if_neg ns, Nat.zero_add]
          by_cases h : ¬ M w ∧ ∃ a, M a ∧ G.adj a w
          · by_cases pw : Pass w <;> simp [h, pw]
          · have nh : ¬ (¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) := fun k => h ⟨k.1, k.2.2⟩
            simp [h, nh]
    have hsplit := hbd_split (∃ a, M a ∧ G.adj a h₁) (∃ a, M a ∧ G.adj a t) Iff.rfl Iff.rfl
    rw [hsplit] at hsmall
    -- Helper: `sup_out` ≥ any single vertex's `sup` and ≥ `2` when `P₁` is outside `M`.
    by_cases hh1N : ∃ a, M a ∧ G.adj a h₁
    · -- **Subcase 2a (`h₁ ∈ N(M)`):** `sup_out = 0`, `t ∉ N(M)`, `PassShell = 0` → ALWAYS WINS `single r 1 ⊞ single t 1`!
      left
      rw [if_pos hh1N] at hsmall
      have hsup0 : total G.verts (fun v => if ¬ M v then sup v else 0) = 0 := by omega
      have hntN : ¬ ∃ a, M a ∧ G.adj a t := fun ht => by rw [if_pos ht] at hsmall; omega
      have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by omega
      have huM : M u := by
        apply Classical.byContradiction; intro nu
        have hle := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete u)
        rw [if_pos nu, hsup0] at hle; simp only [sup, if_true] at hle; omega
      have hP2M : ∀ v, 1 ≤ P₂ v → M v := fun v hv => by
        apply Classical.byContradiction; intro nv
        have hle := le_total_of_mem (f := fun x => if ¬ M x then sup x else 0) (G.complete v)
        have ev := f₂.even v
        rw [if_pos nv, hsup0] at hle; simp only [sup] at hle; omega
      have hno_pass_exit : ∀ a w, M a → G.adj a w → K w → ¬ M w → w = h₁ := fun a w ma aw kw nmw => by
        apply Classical.byContradiction; intro wh1
        have wu : w ≠ u := fun e => nmw (e ▸ huM)
        have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := w)
          ⟨nmw, ⟨kw, wh1, wu⟩, a, ma, aw⟩
        omega
      have hh2M : M h₂ := by
        obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair f₂
        apply Classical.byContradiction; intro nh2
        exact h₁₂.symm (hno_pass_exit x₂ h₂ (hP2M x₂ (by omega)) x₂h₂ h₂K nh2)
      obtain ⟨v_t, kv_t, v_t_t⟩ := htK
      have nv_tM : ¬ M v_t := fun hm => hntN ⟨v_t, hm, v_t_t⟩
      have v_t_nh1 : v_t ≠ h₁ := fun e => nh₁t (e ▸ v_t_t)
      let Out : V → Prop := fun v => K v ∧ ¬ M v ∧ v ≠ h₁
      let C_t : V → Prop := Join G Out v_t
      have hCt_out : ∀ v, C_t v → Out v := fun _ h => h.last
      have hCt_h1 : ∃ c, C_t c ∧ G.adj h₁ c := by
        have j := hconn u v_t uK kv_t
        rcases j.suffix_out (P := fun v => M v ∨ v = h₁) (fun h => h.elim nv_tM v_t_nh1) with
          ⟨nPu, _⟩ | ⟨p, c, _, hp, pc, jc⟩
        · exact absurd (.inl huM) nPu
        · have jc' : Join G Out c v_t := jc.mono fun x hx => ⟨hx.1, fun m => hx.2 (.inl m), fun e => hx.2 (.inr e)⟩
          rcases hp with mp | rfl
          · exact absurd (hno_pass_exit p c mp pc jc'.first.1 jc'.first.2.1) jc'.first.2.2
          · exact ⟨c, jc'.symm, pc⟩
      obtain ⟨c_t, hct_mem, h1ct⟩ := hCt_h1
      have c_t_send : Can G (onSet C_t ⊞ single h₁ 2) (single t 1) :=
        (((Can.move h1ct).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp hct_mem.symm hct_mem) v_t_t (fun h => nt h.last.1)).more fun v => by
            simp only [addBoard, C_t]; omega)
      by_cases hu2 : Join G M u h₂
      · -- `u` reaches `h₂` in `M`: `M ⊞ P₂ ⊞ single u 1 → r(1)` and `P₁ ⊞ C_t → t(1)`!
        have w1 : Can G (onSet M ⊞ P₂ ⊞ single u 1) (single r 1) := LeafFiveProof.full_win_with_extra f₂ hu2
        have w2 : Can G (onSet C_t ⊞ P₁) (single t 1) :=
          (((Can.deliver.2 f₁.two).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            (c_t_send.more fun v => by simp only [addBoard]; omega)
        refine (w1.add w2).more fun v => ?_
        have hon : onSet M v + onSet C_t v ≤ onSet K v := by
          by_cases mv : M v
          · have nc : ¬ C_t v := fun c => c.last.2.1 mv
            simp [onSet, mv, nc, hM_sub v mv]
          · by_cases cv : C_t v
            · simp [onSet, mv, cv, cv.last.1]
            · simp [onSet, mv, cv]
        simp only [B, addBoard]; omega
      · -- `u` and `h₂` in disjoint components `M_u, M_2` of `M`, BOTH touching `h₁`!
        let M_u : V → Prop := Join G M u
        let M_2 : V → Prop := Join G M h₂
        have disj_u2 : ∀ v, M_u v → ¬ M_2 v := fun v ju j2 => hu2 (ju.trans j2.symm)
        obtain ⟨z_u, jzu, zuh1⟩ := reach_unique_shell hconn hM_sub huM h₁K hM_nh1 hno_pass_exit
        obtain ⟨z_2, jz2, z2h1⟩ := reach_unique_shell hconn hM_sub hh2M h₁K hM_nh1 hno_pass_exit
        have c_u : Can G (onSet M_u ⊞ single u 1) (single h₁ 1) :=
          go (Join.in_comp jzu (.refl huM)) zuh1 (fun h => hM_nh1 h.last)
        have h1_4 : Can G (onSet M_u ⊞ P₁ ⊞ single u 1 ⊞ single h₁ 1) (single h₁ 2 ⊞ single h₁ 2) :=
          (((c_u.add (Can.deliver.2 f₁.two)).add (Can.refl (G := G) (single h₁ 1))).more fun v => by
            simp only [addBoard]; omega).less fun v => by by_cases e : v = h₁ <;> simp [addBoard, single, e]
        have w2_m2 : Can G (onSet M_2 ⊞ P₂ ⊞ single h₁ 2) (single r 1) :=
          (((Can.move (G.symm z2h1)).left (onSet M_2 ⊞ P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra f₂ (Join.in_comp jz2.symm jz2)).more fun v => by
              simp only [addBoard, M_2]; omega)
        have wall : Can G ((onSet M_u ⊞ P₁ ⊞ single u 1 ⊞ single h₁ 1) ⊞ (onSet M_2 ⊞ P₂) ⊞ onSet C_t)
            (single r 1 ⊞ single t 1) :=
          ((h1_4.left ((onSet M_2 ⊞ P₂) ⊞ onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            ((w2_m2.add c_t_send).more fun v => by simp only [addBoard]; omega)
        refine wall.more fun v => ?_
        have hon : onSet M_u v + single h₁ 1 v + onSet M_2 v + onSet C_t v ≤ onSet K v := by
          by_cases mu : M_u v
          · have nh : v ≠ h₁ := fun e => hM_nh1 (e ▸ mu.last)
            have n2 : ¬ M_2 v := disj_u2 v mu
            have nc : ¬ C_t v := fun c => c.last.2.1 mu.last
            simp [onSet, single, mu, nh, n2, nc, hM_sub v mu.last]
          · by_cases eh : v = h₁
            · subst v; have n2 : ¬ M_2 h₁ := fun j => hM_nh1 j.last
              have nc : ¬ C_t h₁ := fun c => c.last.2.2 rfl
              simp [onSet, single, mu, n2, nc, h₁K]
            · by_cases m2 : M_2 v
              · have nc : ¬ C_t v := fun c => c.last.2.1 m2.last
                simp [onSet, single, mu, eh, m2, nc, hM_sub v m2.last]
              · by_cases cv : C_t v
                · simp [onSet, single, mu, eh, m2, cv, cv.last.1]
                · simp [onSet, single, mu, eh, m2, cv]
        simp only [B, addBoard]; omega
    · -- **Subcase 2b (`h₁ ∉ N(M)`):** `P₁` lies outside `M` (`sup_out ≥ 2`), `u ∈ M` (via `h12_nu`), `|Shell| = 1`, `t ∉ N(M)`!
      rw [if_neg hh1N] at hsmall
      have hP1_out : ∀ v, 1 ≤ P₁ v → ¬ M v := fun v hv mv => hh1N ⟨v, mv, f₁.near v hv⟩
      have hsup_ge2 : 2 ≤ total G.verts (fun v => if ¬ M v then sup v else 0) := by
        have hle : total G.verts (fun v => P₁ v / 2) ≤ total G.verts (fun v => if ¬ M v then sup v else 0) :=
          total_le_total fun v _ => by
            by_cases p1v : 1 ≤ P₁ v
            · rw [if_pos (hP1_out v p1v)]; simp only [sup]; omega
            · have : P₁ v = 0 := by omega
              rw [this]; simp
        have h2 := half_four f₁.four f₁.even
        omega
      -- Show `M u` using `h12_nu`!
      have huM : M u := by
        apply Classical.byContradiction; intro nu
        have hsup_ge3 : 3 ≤ total G.verts (fun v => if ¬ M v then sup v else 0) := by
          have hle : total G.verts (fun v => (P₁ v / 2) + if v = u then 1 else 0) ≤
              total G.verts (fun v => if ¬ M v then sup v else 0) :=
            total_le_total fun v _ => by
              by_cases vu : v = u
              · subst vu; rw [if_pos nu]; simp only [sup, if_true]; omega
              · rw [if_neg vu, Nat.add_zero]
                by_cases p1v : 1 ≤ P₁ v
                · rw [if_pos (hP1_out v p1v)]; simp only [sup]; omega
                · have : P₁ v = 0 := by omega
                  rw [this]; simp
          rw [total_add, total_ite_eq G.nodup (G.complete u) 1, half_four f₁.four f₁.even] at hle
          omega
        have hsh0 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 0 := by omega
        have hP2_in : ∀ v, 1 ≤ P₂ v → M v := fun v hv => by
          apply Classical.byContradiction; intro nv
          have hle : total G.verts (fun x => (P₁ x / 2) + (if x = u then 1 else 0) + (if x = v then 1 else 0)) ≤
              total G.verts (fun x => if ¬ M x then sup x else 0) :=
            total_le_total fun x _ => by
              by_cases xu : x = u
              · subst xu; rw [if_pos nu]
                by_cases xv : x = v
                · subst xv; have := f₂.even x; simp only [sup, if_true]; omega
                · simp only [sup, if_true, if_neg xv]; omega
              · by_cases xv : x = v
                · subst xv; rw [if_pos nv]; have := f₂.even x; simp only [sup, if_neg xu, if_true]; omega
                · simp only [if_neg xu, if_neg xv, Nat.add_zero]
                  by_cases p1x : 1 ≤ P₁ x
                  · rw [if_pos (hP1_out x p1x)]; simp only [sup]; omega
                  · have : P₁ x = 0 := by omega
                    rw [this]; simp
          rw [total_add, total_add, total_ite_eq G.nodup (G.complete u) 1,
            total_ite_eq G.nodup (G.complete v) 1, half_four f₁.four f₁.even] at hle
          omega
        obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair f₂
        have hh2M : M h₂ := by
          apply Classical.byContradiction; intro nh2
          have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := h₂)
            ⟨nh2, ⟨h₂K, h₁₂.symm, uh₂.symm⟩, x₂, hP2_in x₂ (by omega), x₂h₂⟩
          omega
        obtain ⟨a', b', ⟨ka', au'⟩, nma', _, mb', ab'⟩ := h12_nu.cross (U := fun v => ¬ M v) hM_nh1 (fun h => h hh2M)
        have mb'' : M b' := Classical.byContradiction mb'
        have a'h1 : a' ≠ h₁ := fun e => hh1N ⟨b', mb'', G.symm (e ▸ ab')⟩
        have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := a')
          ⟨nma', ⟨ka', a'h1, au'⟩, b', mb'', G.symm ab'⟩
        omega
      -- Now `M u` holds! Hence `PassShell = Shell(K, M)` and `|Shell| ≥ 1`, forcing `|Shell| = 1`, `sup_out = 2`, `t ∉ N(M)`!
      have hsh_pos : 1 ≤ sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) := by
        obtain ⟨a, b, ma, kb, nmb, ab⟩ := exists_shell_of_conn hconn uK huM h₁K hM_nh1
        have bh1 : b ≠ h₁ := fun e => hh1N ⟨a, ma, e ▸ ab⟩
        have bu : b ≠ u := fun e => nmb (e ▸ huM)
        have := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (a := b)
          ⟨nmb, ⟨kb, bh1, bu⟩, a, ma, ab⟩
        omega
      have hsup_eq2 : total G.verts (fun v => if ¬ M v then sup v else 0) = 2 := by omega
      have hntN : ¬ ∃ a, M a ∧ G.adj a t := fun ht => by rw [if_pos ht] at hsmall; omega
      have hsh_eq1 : sites G (fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) = 1 := by omega
      have hP2M : ∀ v, 1 ≤ P₂ v → M v := fun v hv => by
        apply Classical.byContradiction; intro nv
        have hle : total G.verts (fun x => (P₁ x / 2) + if x = v then 1 else 0) ≤
            total G.verts (fun x => if ¬ M x then sup x else 0) :=
          total_le_total fun x _ => by
            by_cases xv : x = v
            · subst xv; rw [if_pos nv]; have := f₂.even x; simp only [sup, if_true]; omega
            · rw [if_neg xv, Nat.add_zero]
              by_cases p1x : 1 ≤ P₁ x
              · rw [if_pos (hP1_out x p1x)]; simp only [sup]; omega
              · have : P₁ x = 0 := by omega
                rw [this]; simp
        rw [total_add, total_ite_eq G.nodup (G.complete v) 1, half_four f₁.four f₁.even] at hle
        omega
      obtain ⟨y, hy⟩ := site_of (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) (by omega)
      have hsh_uniq : ∀ a b, M a → G.adj a b → K b → ¬ M b → b = y := fun a b ma ab kb nmb => by
        apply Classical.byContradiction; intro by_ne
        have bh1 : b ≠ h₁ := fun e => hh1N ⟨a, ma, e ▸ ab⟩
        have bu : b ≠ u := fun e => nmb (e ▸ huM)
        have d1 := sites_drop (G := G) (p := fun w => ¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) hy
        have d2 := sites_drop (G := G) (p := fun w => (¬ M w ∧ Pass w ∧ ∃ a, M a ∧ G.adj a w) ∧ w ≠ y)
          (a := b) ⟨⟨nmb, ⟨kb, bh1, bu⟩, a, ma, ab⟩, by_ne⟩
        omega
      by_cases hyh2 : y = h₂
      · -- **Subcase 2b-i (`y = h₂`):** ALWAYS WINS `single r 1 ⊞ single t 1`!
        subst y; left
        obtain ⟨z_u, jzu, zuh2⟩ := reach_unique_shell hconn hM_sub huM h₂K hy.1 hsh_uniq
        have c_u : Can G (onSet M ⊞ single u 1) (single h₂ 1) := go jzu zuh2 (fun h => hy.1 h)
        have h2_4 : Can G (onSet M ⊞ P₂ ⊞ single u 1 ⊞ single h₂ 1) (single h₂ 4) :=
          (((c_u.add (Can.deliver.2 f₂.two)).add (Can.refl (G := G) (single h₂ 1))).more fun v => by
            simp only [addBoard]; omega).less fun v => by by_cases e : v = h₂ <;> simp [addBoard, single, e]
        obtain ⟨v_t, kv_t, v_t_t⟩ := htK
        have nv_tM : ¬ M v_t := fun hm => hntN ⟨v_t, hm, v_t_t⟩
        have v_t_nh2 : v_t ≠ h₂ := fun e => nh₂t (e ▸ v_t_t)
        let K' : V → Prop := fun v => K v ∧ ¬ M v ∧ v ≠ h₂
        have hK'_h1 : K' h₁ := ⟨h₁K, hM_nh1, h₁₂⟩
        have hK'_vt : K' v_t := ⟨kv_t, nv_tM, v_t_nh2⟩
        by_cases hj1t : Join G K' h₁ v_t
        · obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair f₁
          have x1_K' : K' x₁ := ⟨sP₁ x₁ (by omega), hP1_out x₁ (by omega), fun e => by rw [e, p1h2] at px₁; omega⟩
          have jx1t : Join G K' x₁ v_t := ((Join.refl x1_K').tail x₁h₁ hK'_h1).trans hj1t
          have w2 : Can G (onSet K' ⊞ P₁) (single t 1) :=
            (go jx1t v_t_t (fun h => nt h.1)).more fun v => by
              by_cases e : v = x₁; · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]
          have w1 : Can G (onSet M ⊞ P₂ ⊞ single u 1 ⊞ single h₂ 1) (single r 1) :=
            h2_4.trans (Can.deliver.2 (hub_four_delivers f₂.hw f₂.door.1))
          refine (w1.add w2).more fun v => ?_
          have hon : onSet M v + single h₂ 1 v + onSet K' v ≤ onSet K v := by
            by_cases mv : M v
            · have nh2 : v ≠ h₂ := fun e => hy.1 (e ▸ mv)
              simp [onSet, single, mv, nh2, K', hM_sub v mv]
            · by_cases eh2 : v = h₂
              · subst v; simp [onSet, single, mv, K', h₂K]
              · by_cases kv : K v <;> simp [onSet, single, mv, eh2, K', kv]
          simp only [B, addBoard]; omega
        · let C₁ : V → Prop := Join G K' h₁
          let C_t : V → Prop := Join G K' v_t
          have disj1t : ∀ v, C₁ v → ¬ C_t v := fun v j1 jt => hj1t (j1.trans jt.symm)
          have hC_touch : ∀ x, K' x → ∃ c, Join G K' x c ∧ G.adj h₂ c := fun x hx => by
            have j := hconn h₂ x h₂K hx.1
            rcases j.suffix_out (P := fun v => M v ∨ v = h₂) (fun h => h.elim hx.2.1 hx.2.2) with
              ⟨nP, _⟩ | ⟨p, c, _, hp, pc, jc⟩
            · exact absurd (.inr rfl) nP
            · have jc' : Join G K' c x := jc.mono fun v hv => ⟨hv.1, fun m => hv.2 (.inl m), fun e => hv.2 (.inr e)⟩
              rcases hp with mp | rfl
              · exact absurd (hsh_uniq p c mp pc jc'.first.1 jc'.first.2.1) jc'.first.2.2
              · exact ⟨c, jc'.symm, pc⟩
          obtain ⟨c₁, hc1, h2c1⟩ := hC_touch h₁ hK'_h1
          obtain ⟨c_t, hct, h2ct⟩ := hC_touch v_t hK'_vt
          have w1_c1 : Can G (onSet C₁ ⊞ P₁ ⊞ single h₂ 2) (single r 1) :=
            (((Can.move h2c1).left (onSet C₁ ⊞ P₁)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra f₁ (Join.in_comp hc1.symm hc1)).more fun v => by
                simp only [addBoard, C₁]; omega)
          have w2_ct : Can G (onSet C_t ⊞ single h₂ 2) (single t 1) :=
            (((Can.move h2ct).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp hct.symm hct) v_t_t (fun h => nt h.last.1)).more fun v => by simp only [addBoard, C_t]; omega)
          have h2_22 : Can G (onSet M ⊞ P₂ ⊞ single u 1 ⊞ single h₂ 1) (single h₂ 2 ⊞ single h₂ 2) :=
            h2_4.less fun v => by by_cases e : v = h₂ <;> simp [addBoard, single, e]
          have wall : Can G ((onSet M ⊞ P₂ ⊞ single u 1 ⊞ single h₂ 1) ⊞ (onSet C₁ ⊞ P₁) ⊞ onSet C_t)
              (single r 1 ⊞ single t 1) :=
            ((h2_22.left ((onSet C₁ ⊞ P₁) ⊞ onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((w1_c1.add w2_ct).more fun v => by simp only [addBoard]; omega)
          refine wall.more fun v => ?_
          have hon : onSet M v + single h₂ 1 v + onSet C₁ v + onSet C_t v ≤ onSet K v := by
            by_cases mv : M v
            · have nh2 : v ≠ h₂ := fun e => hy.1 (e ▸ mv)
              have n1 : ¬ C₁ v := fun c => c.last.2.1 mv
              have nt' : ¬ C_t v := fun c => c.last.2.1 mv
              simp [onSet, single, mv, nh2, n1, nt', hM_sub v mv]
            · by_cases eh2 : v = h₂
              · subst v
                have n1 : ¬ C₁ h₂ := fun c => c.last.2.2 rfl
                have nt' : ¬ C_t h₂ := fun c => c.last.2.2 rfl
                simp [onSet, single, mv, n1, nt', h₂K]
              · by_cases c1 : C₁ v
                · simp [onSet, single, mv, eh2, c1, disj1t v c1, c1.last.1]
                · by_cases ct : C_t v
                  · simp [onSet, single, mv, eh2, c1, ct, ct.last.1]
                  · simp [onSet, single, mv, eh2, c1, ct]
          simp only [B, addBoard]; omega
      · -- **Subcase 2b-ii (`y ≠ h₂`):** `h₂ ∈ M`! If `Join G M u h₂` → delivery; else return leftover cut `(M, y)`!
        have hh2M : M h₂ := by
          obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair f₂
          apply Classical.byContradiction; intro nh2
          exact hyh2 (hsh_uniq x₂ h₂ (hP2M x₂ (by omega)) x₂h₂ h₂K nh2).symm
        by_cases hu2 : Join G M u h₂
        · left
          obtain ⟨v_t, kv_t, v_t_t⟩ := htK
          have nv_tM : ¬ M v_t := fun hm => hntN ⟨v_t, hm, v_t_t⟩
          obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair f₁
          have j1t : Join G (fun v => K v ∧ ¬ M v) x₁ v_t :=
            comp_compl_of_shell_one hconn hsh_uniq (sP₁ x₁ (by omega)) (hP1_out x₁ (by omega)) kv_t nv_tM
          have w1 : Can G (onSet M ⊞ P₂ ⊞ single u 1) (single r 1) := LeafFiveProof.full_win_with_extra f₂ hu2
          have w2 : Can G (onSet (fun v => K v ∧ ¬ M v) ⊞ P₁) (single t 1) :=
            (go j1t v_t_t (fun h => nt h.1)).more fun v => by
              by_cases e : v = x₁; · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]
          refine (w1.add w2).more fun v => ?_
          have hon : onSet M v + onSet (fun v => K v ∧ ¬ M v) v ≤ onSet K v := by
            by_cases mv : M v
            · simp [onSet, mv, hM_sub v mv]
            · by_cases kv : K v <;> simp [onSet, mv, kv]
          simp only [B, addBoard]; omega
        · exact .inr (.inr ⟨M, y, hM_sub, hM_nh1, fun a ha ah => hh1N ⟨a, ha, ah⟩, hP1_out,
            hh2M, hP2M, huM, fun a ha at' => hntN ⟨a, ha, at'⟩, hy.2.1.1, hy.1, hy.2.1.2.1, hyh2, hsh_uniq, hu2⟩)

open Classical in
/-- **Symmetric Lemma L4 (`menger_hub_exit_four`):**
    Runs `menger_hub_exit_four_one` in BOTH orientations `(h₁, h₂)` and `(h₂, h₁)`:
    either wins immediately, OR produces BOTH cuts `(M, y)` and `(M', y')` whose `u`-components
    `M_u := Join G M u` and `M'_u := Join G M' u` are NESTED (`M_u ⊆ M'_u ∨ M'_u ⊆ M_u`)! -/
theorem menger_hub_exit_four {C P₁ P₂ : Board V} {K : V → Prop} {h₁ w₁ h₂ w₂ u t : V}
    (hconn : ∀ a b, K a → K b → Join G K a b)
    (f₁ : FullAt G r C P₁ h₁ w₁) (f₂ : FullAt G r C P₂ h₂ w₂)
    (h₁₂ : h₁ ≠ h₂) (h₁K : K h₁) (h₂K : K h₂)
    (sP₁ : ∀ v, 1 ≤ P₁ v → K v) (sP₂ : ∀ v, 1 ≤ P₂ v → K v)
    (uK : K u) (uh₁ : u ≠ h₁) (uh₂ : u ≠ h₂)
    (h12_nu : Join G (fun v => K v ∧ v ≠ u) h₁ h₂)
    (nt : ¬ K t) (htK : ∃ v, K v ∧ G.adj v t) (nh₁t : ¬ G.adj h₁ t) (nh₂t : ¬ G.adj h₂ t)
    (cap_t : Nat) (hcap : cap_t = 1 ∨ cap_t = 2) :
    Can G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1) (single r 1 ⊞ single t 1) ∨
    (cap_t = 2 ∧ Can G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1) (single t 2)) ∨
    ∃ M M' : V → Prop, ∃ y y' : V,
      (∀ v, M v → K v) ∧ ¬ M h₁ ∧ (∀ a, M a → ¬ G.adj a h₁) ∧ (∀ v, 1 ≤ P₁ v → ¬ M v) ∧
      M h₂ ∧ (∀ v, 1 ≤ P₂ v → M v) ∧ M u ∧ (∀ a, M a → ¬ G.adj a t) ∧
      K y ∧ ¬ M y ∧ y ≠ h₁ ∧ y ≠ h₂ ∧ (∀ a b, M a → G.adj a b → K b → ¬ M b → b = y) ∧ ¬ Join G M u h₂ ∧
      (∀ v, M' v → K v) ∧ ¬ M' h₂ ∧ (∀ a, M' a → ¬ G.adj a h₂) ∧ (∀ v, 1 ≤ P₂ v → ¬ M' v) ∧
      M' h₁ ∧ (∀ v, 1 ≤ P₁ v → M' v) ∧ M' u ∧ (∀ a, M' a → ¬ G.adj a t) ∧
      K y' ∧ ¬ M' y' ∧ y' ≠ h₂ ∧ y' ≠ h₁ ∧ (∀ a b, M' a → G.adj a b → K b → ¬ M' b → b = y') ∧ ¬ Join G M' u h₁ ∧
      ((∀ v, Join G M u v → Join G M' u v) ∨ (∀ v, Join G M' u v → Join G M u v)) := by
  rcases menger_hub_exit_four_one hconn f₁ f₂ h₁₂ h₁K h₂K sP₁ sP₂ uK uh₁ uh₂ h12_nu nt htK nh₁t nh₂t cap_t hcap with
    w | w | ⟨M, y, hM⟩
  · exact .inl w
  · exact .inr (.inl w)
  rcases menger_hub_exit_four_one hconn f₂ f₁ h₁₂.symm h₂K h₁K sP₂ sP₁ uK uh₂ uh₁ h12_nu.symm nt htK nh₂t nh₁t cap_t hcap with
    w | ⟨hc2, w⟩ | ⟨M', y', hM'⟩
  · exact .inl (w.more fun v => by simp only [addBoard]; omega)
  · exact .inr (.inl ⟨hc2, w.more fun v => by simp only [addBoard]; omega⟩)
  have shMu : ∀ a b, Join G M u a → G.adj a b → K b → ¬ Join G M u b → b = y := fun a b ha ab kb nb =>
    hM.2.2.2.2.2.2.2.2.2.2.2.2.1 a b ha.last ab kb fun mb => nb (ha.tail ab mb)
  have shM'u : ∀ a b, Join G M' u a → G.adj a b → K b → ¬ Join G M' u b → b = y' := fun a b ha ab kb nb =>
    hM'.2.2.2.2.2.2.2.2.2.2.2.2.1 a b ha.last ab kb fun mb => nb (ha.tail ab mb)
  have hnest := single_shell_nested (K := K) (M₁ := Join G M u) (M₂ := Join G M' u) (u := u) (h := h₁)
    (y₁ := y) (y₂ := y') hconn (fun v j => hM.1 v j.last) (fun v j => hM'.1 v j.last)
    (fun v j => Join.in_comp j (.refl hM.2.2.2.2.2.2.1))
    (fun v j => Join.in_comp j (.refl hM'.2.2.2.2.2.2.1))
    (.refl hM.2.2.2.2.2.2.1) (.refl hM'.2.2.2.2.2.2.1) h₁K
    (fun j => hM.2.1 j.last) hM'.2.2.2.2.2.2.2.2.2.2.2.2.2 shMu shM'u
  exact .inr (.inr ⟨M, M', y, y', hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1,
    hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.1,
    hM.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hM'.1, hM'.2.1, hM'.2.2.1, hM'.2.2.2.1, hM'.2.2.2.2.1, hM'.2.2.2.2.2.1,
    hM'.2.2.2.2.2.2.1, hM'.2.2.2.2.2.2.2.1, hM'.2.2.2.2.2.2.2.2.1, hM'.2.2.2.2.2.2.2.2.2.1,
    hM'.2.2.2.2.2.2.2.2.2.2.1, hM'.2.2.2.2.2.2.2.2.2.2.2.1, hM'.2.2.2.2.2.2.2.2.2.2.2.2.1, hM'.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hnest⟩)

/-- **Corollary of L4 for `t = r`:** either `Delivers G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1) r 2`,
    OR nested single-shell cuts `(M, y)` and `(M', y')`. -/
theorem menger_hub_exit_four_r {C P₁ P₂ : Board V} {K : V → Prop} {h₁ w₁ h₂ w₂ u : V}
    (hconn : ∀ a b, K a → K b → Join G K a b)
    (f₁ : FullAt G r C P₁ h₁ w₁) (f₂ : FullAt G r C P₂ h₂ w₂)
    (h₁₂ : h₁ ≠ h₂) (h₁K : K h₁) (h₂K : K h₂)
    (sP₁ : ∀ v, 1 ≤ P₁ v → K v) (sP₂ : ∀ v, 1 ≤ P₂ v → K v)
    (uK : K u) (uh₁ : u ≠ h₁) (uh₂ : u ≠ h₂)
    (h12_nu : Join G (fun v => K v ∧ v ≠ u) h₁ h₂)
    (nr : ¬ K r) (hrK : ∃ v, K v ∧ G.adj v r) (nh₁r : ¬ G.adj h₁ r) (nh₂r : ¬ G.adj h₂ r) :
    Delivers G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1) r 2 ∨
    ∃ M M' : V → Prop, ∃ y y' : V,
      (∀ v, M v → K v) ∧ ¬ M h₁ ∧ (∀ a, M a → ¬ G.adj a h₁) ∧ (∀ v, 1 ≤ P₁ v → ¬ M v) ∧
      M h₂ ∧ (∀ v, 1 ≤ P₂ v → M v) ∧ M u ∧ (∀ a, M a → ¬ G.adj a r) ∧
      K y ∧ ¬ M y ∧ y ≠ h₁ ∧ y ≠ h₂ ∧ (∀ a b, M a → G.adj a b → K b → ¬ M b → b = y) ∧ ¬ Join G M u h₂ ∧
      (∀ v, M' v → K v) ∧ ¬ M' h₂ ∧ (∀ a, M' a → ¬ G.adj a h₂) ∧ (∀ v, 1 ≤ P₂ v → ¬ M' v) ∧
      M' h₁ ∧ (∀ v, 1 ≤ P₁ v → M' v) ∧ M' u ∧ (∀ a, M' a → ¬ G.adj a r) ∧
      K y' ∧ ¬ M' y' ∧ y' ≠ h₂ ∧ y' ≠ h₁ ∧ (∀ a b, M' a → G.adj a b → K b → ¬ M' b → b = y') ∧ ¬ Join G M' u h₁ ∧
      ((∀ v, Join G M u v → Join G M' u v) ∨ (∀ v, Join G M' u v → Join G M u v)) := by
  rcases menger_hub_exit_four hconn f₁ f₂ h₁₂ h₁K h₂K sP₁ sP₂ uK uh₁ uh₂ h12_nu nr hrK nh₁r nh₂r 2 (.inr rfl) with
    w | ⟨_, w⟩ | cuts
  · exact .inl (Can.deliver.1 (w.less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]))
  · exact .inl (Can.deliver.1 w)
  · exact .inr cuts

/-- **Corollary of L4 for a door `t = w ~ r` with `single w 1` waiting:**
    either `Delivers G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1 ⊞ single w 1) r 2`,
    OR nested single-shell cuts `(M, y)` and `(M', y')`. -/
theorem menger_hub_exit_four_door {C P₁ P₂ : Board V} {K : V → Prop} {h₁ w₁ h₂ w₂ u w : V}
    (hconn : ∀ a b, K a → K b → Join G K a b)
    (f₁ : FullAt G r C P₁ h₁ w₁) (f₂ : FullAt G r C P₂ h₂ w₂)
    (h₁₂ : h₁ ≠ h₂) (h₁K : K h₁) (h₂K : K h₂)
    (sP₁ : ∀ v, 1 ≤ P₁ v → K v) (sP₂ : ∀ v, 1 ≤ P₂ v → K v)
    (uK : K u) (uh₁ : u ≠ h₁) (uh₂ : u ≠ h₂)
    (h12_nu : Join G (fun v => K v ∧ v ≠ u) h₁ h₂)
    (nw : ¬ K w) (hwK : ∃ v, K v ∧ G.adj v w) (wr : G.adj w r) (nh₁w : ¬ G.adj h₁ w) (nh₂w : ¬ G.adj h₂ w) :
    Delivers G (onSet K ⊞ P₁ ⊞ P₂ ⊞ single u 1 ⊞ single w 1) r 2 ∨
    ∃ M M' : V → Prop, ∃ y y' : V,
      (∀ v, M v → K v) ∧ ¬ M h₁ ∧ (∀ a, M a → ¬ G.adj a h₁) ∧ (∀ v, 1 ≤ P₁ v → ¬ M v) ∧
      M h₂ ∧ (∀ v, 1 ≤ P₂ v → M v) ∧ M u ∧ (∀ a, M a → ¬ G.adj a w) ∧
      K y ∧ ¬ M y ∧ y ≠ h₁ ∧ y ≠ h₂ ∧ (∀ a b, M a → G.adj a b → K b → ¬ M b → b = y) ∧ ¬ Join G M u h₂ ∧
      (∀ v, M' v → K v) ∧ ¬ M' h₂ ∧ (∀ a, M' a → ¬ G.adj a h₂) ∧ (∀ v, 1 ≤ P₂ v → ¬ M' v) ∧
      M' h₁ ∧ (∀ v, 1 ≤ P₁ v → M' v) ∧ M' u ∧ (∀ a, M' a → ¬ G.adj a w) ∧
      K y' ∧ ¬ M' y' ∧ y' ≠ h₂ ∧ y' ≠ h₁ ∧ (∀ a b, M' a → G.adj a b → K b → ¬ M' b → b = y') ∧ ¬ Join G M' u h₁ ∧
      ((∀ v, Join G M u v → Join G M' u v) ∨ (∀ v, Join G M' u v → Join G M u v)) := by
  rcases menger_hub_exit_four hconn f₁ f₂ h₁₂ h₁K h₂K sP₁ sP₂ uK uh₁ uh₂ h12_nu nw hwK nh₁w nh₂w 1 (.inl rfl) with
    w_can | ⟨h12, _⟩ | cuts
  · left
    have hstep : Can G (single r 1 ⊞ single w 1 ⊞ single w 1) (single r 2) :=
      ((Can.refl (G := G) (single r 1)).add ((Can.refl (G := G) (single w 2)).trans (Can.move wr))).more (fun v => by
        by_cases e : v = w <;> simp [addBoard, single, e] <;> omega) |>.less fun v => by
        by_cases e : v = r <;> simp [addBoard, single, e]
    exact Can.deliver.1 ((w_can.left (single w 1)).trans hstep)
  · omega
  · exact .inr cuts

end Seven
#print axioms Seven.Filled.step_explicit
#print axioms Seven.Filled.finish65
#print axioms Seven.Filled.shape_canon
#print axioms Seven.Filled.full_at
#print axioms Seven.Filled.pair_not_adj_r
#print axioms Seven.Filled.hub_not_adj_r
#print axioms Seven.Filled.hub_nbr_door_zero
#print axioms Seven.Filled.hub_not_adj_other_door
#print axioms Seven.five_sites
#print axioms Seven.upN_region_deliver_two
#print axioms Seven.split_cut_vertex_reach
#print axioms Seven.GuardCode.run
#print axioms Seven.GuardCode.typeA
#print axioms Seven.GuardCode.typeB
#print axioms Seven.guard_two_stage
#print axioms Seven.menger_hub_exit_four_one
#print axioms Seven.menger_hub_exit_four
#print axioms Seven.menger_hub_exit_four_r
#print axioms Seven.menger_hub_exit_four_door
