import SevenWideOne

/-! # The three-group geometry from a hub
    `geom_of_hub` is the one-copy part of `fill_free_s2_f6_geom` (`SevenGroups.lean`): its proof text
    is kept, but the site next to every pile is a hypothesis and the prism is not used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem geom_of_hub (d : Within G r) (k : IsKConnected G 2) {B : Board V}
    (hBr : B r = 0) (hff : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1)
    (hfail2 : ¬ Delivers G B r 2)
    (hno8 : ∀ W, leBoard W B → mass G W ≤ 8 → ¬ Solves G W r)
    (hev4 : evenCount G B = 4) (hf6 : pairSum G B = 6) {v₀ : V} (hBv0 : B v₀ = 1)
    (hub : ∀ x, 2 ≤ B x → G.adj x v₀) : Nonempty (S2F6Geom G r B) := by
  classical
  obtain ⟨L, u_of, w_of, hlip, hgeom, hload_le2, hsame_u, _, _⟩ :=
    fill_free_structure d k hBr hff hno8
  let load1 (w : V) : Nat := total G.verts (fun x => if 2 ≤ B x ∧ w_of x = w then B x / 2 else 0)
  let E1 (w : V) : Prop := L.d w = 1 ∧ B w = 0
  have hpair_eq : pairSum G B = total G.verts (fun w => if E1 w then load1 w else 0) := by
    have h1 : pairSum G B = total G.verts (fun x => if 2 ≤ B x then B x / 2 else 0) := by
      unfold pairSum; exact total_congr fun x _ => by by_cases h : 2 ≤ B x <;> simp [h] <;> omega
    rw [h1, ← total_sum_fiber G.verts G.verts G.nodup w_of (fun x => B x / 2) (fun x => 2 ≤ B x)
      (fun x _ _ => G.complete (w_of x))]
    refine total_congr fun w _ => ?_
    by_cases hw : E1 w
    · rw [if_pos hw]
    · rw [if_neg hw]
      exact total_zero_of_all_zero fun x _ => by
        by_cases hx : 2 ≤ B x ∧ w_of x = w
        · exact (hw (hx.2 ▸ ⟨(hgeom x hx.1).2.2.2.2.2.1, (hgeom x hx.1).2.2.2.2.2.2⟩)).elim
        · simp [hx]
  have hE1_le_ev : total G.verts (fun w => if E1 w then 1 else 0) + 1 ≤ evenCount G B := by
    have hle : total G.verts (fun v => (if E1 v then 1 else 0) + (if v = r then 1 else 0)) ≤ evenCount G B := by
      unfold evenCount; apply total_le_total; intro v _
      by_cases hvr : v = r
      · subst v; simp [E1, L.zero, hBr]
      · by_cases h1 : E1 v <;> simp [hvr, h1, E1] at * <;> omega
    rw [total_add, total_ite_eq G.nodup (G.complete r)] at hle; exact hle
  have h2E1 : pairSum G B ≤ 2 * total G.verts (fun w => if E1 w then 1 else 0) := by
    rw [hpair_eq, ← total_const_mul]
    apply total_le_total; intro w _
    have hl := hload_le2 w; by_cases hw : E1 w <;> simp [hw] <;> omega
  have hE1_eq3 : total G.verts (fun w => if E1 w then 1 else 0) = 3 := by omega
  obtain ⟨w, hw_inj, hw_iff⟩ := exists_fin3_of_total_eq_three E1 hE1_eq3
  -- Every even site of `B` is `r` or some `w i`!
  have heven_iff : ∀ v, B v % 2 = 0 ↔ v = r ∨ ∃ i : Fin 3, v = w i := by
    intro v
    constructor
    · intro hev
      apply Classical.byContradiction; intro hnot
      have hvr : v ≠ r := fun q => hnot (Or.inl q)
      have hnE1 : ¬ E1 v := fun h => hnot (Or.inr ((hw_iff v).mp h))
      have hgt : total G.verts (fun z => (if E1 z then 1 else 0) + (if z = r then 1 else 0)) < evenCount G B := by
        unfold evenCount
        refine total_lt (fun z _ => ?_) (G.complete v) ?_
        · by_cases hzr : z = r
          · subst z; simp [E1, L.zero, hBr]
          · by_cases h1 : E1 z <;> simp [hzr, h1, E1] at * <;> omega
        · simp [hvr, hnE1, hev]
      rw [total_add, total_ite_eq G.nodup (G.complete r)] at hgt; omega
    · rintro (rfl | ⟨i, rfl⟩)
      · omega
      · have := (hw_iff (w i)).mpr ⟨i, rfl⟩; omega
  -- Every `w i` has `load1 (w i) = 2`!
  have hload_wi : ∀ i : Fin 3, load1 (w i) = 2 := by
    intro i
    have hle := hload_le2 (w i)
    apply Nat.le_antisymm hle
    apply Nat.le_of_not_gt; intro hlt
    have hlt_tot : total G.verts (fun z => if E1 z then load1 z else 0) <
        total G.verts (fun z => if E1 z then 2 else 0) := by
      refine total_lt (fun z _ => ?_) (G.complete (w i)) ?_
      · have := hload_le2 z; by_cases hz : E1 z <;> simp [hz] <;> omega
      · have hE : E1 (w i) := (hw_iff (w i)).mpr ⟨i, rfl⟩
        simp [hE]; omega
    have htwo : total G.verts (fun z => if E1 z then 2 else 0) =
        2 * total G.verts (fun z => if E1 z then 1 else 0) := by
      rw [← total_const_mul]; exact total_congr fun z _ => by by_cases hz : E1 z <;> simp [hz]
    omega
  have hw_spec : ∀ i, L.d (w i) = 1 ∧ B (w i) = 0 ∧ G.adj (w i) r := fun i => by
    have hE := (hw_iff (w i)).mpr ⟨i, rfl⟩
    exact ⟨hE.1, hE.2, adj_r_of_d1 hE.1⟩
  let grp (i : Fin 3) (x : V) : Prop := 2 ≤ B x ∧ w_of x = w i
  have hgrp_ne : ∀ i, ∃ x, grp i x := fun i => by
    apply Classical.byContradiction; intro no
    have hz : load1 (w i) = 0 := total_zero_of_all_zero fun x _ => by
      by_cases h : 2 ≤ B x ∧ w_of x = w i
      · exact (no ⟨x, h⟩).elim
      · simp [h]
    have := hload_wi i; omega
  let x0 (i : Fin 3) : V := Classical.choose (hgrp_ne i)
  have hx0 : ∀ i, grp i (x0 i) := fun i => Classical.choose_spec (hgrp_ne i)
  let u (i : Fin 3) : V := u_of (x0 i)
  have hu_eq_grp : ∀ i x, grp i x → u_of x = u i := fun i x hx =>
    hsame_u (w i) x (x0 i) hx.1 hx.2 (hx0 i).1 (hx0 i).2
  have hu_spec : ∀ i, L.d (u i) = 2 ∧ B (u i) = 1 ∧ G.adj (u i) (w i) := fun i => by
    have hg := hgeom (x0 i) (hx0 i).1
    have hw0 := (hx0 i).2
    exact ⟨hg.2.2.1, hg.2.2.2.1, hw0 ▸ hg.2.2.2.2.1⟩
  have hgrp_cover : ∀ x, 2 ≤ B x → ∃ i : Fin 3, grp i x := fun x hx2 => by
    have hg := hgeom x hx2
    obtain ⟨i, hi⟩ := (hw_iff (w_of x)).mp ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩
    exact ⟨i, hx2, hi⟩
  have hgrp_disj : ∀ i j x, grp i x → grp j x → i = j := fun i j x hi hj =>
    hw_inj i j (hi.2.symm.trans hj.2)
  have hgrp_odd : ∀ i x, grp i x → B x % 2 = 1 := fun i x hx => by
    have hd3 := (hgeom x hx.1).1
    by_cases hev : B x % 2 = 0
    · rcases (heven_iff x).mp hev with rfl | ⟨j, rfl⟩
      · have := L.zero; omega
      · have := (hw_spec j).1; omega
    · omega
  -- Helper: `grpBoard i` delivers `2` to `u i`, and with `+1` at `x ∈ grp i` (or `u i`) solves `r`!
  let grpB (i : Fin 3) : Board V := fun v => if grp i v then B v else if v = u i then 1 else 0
  have hgrp_split : ∀ i x, grp i x → ∃ x', grp i x' ∧
      leBoard (addBoard (single x 2) (single x' 2)) (fun v => if grp i v then B v else 0) := by
    intro i x hx
    by_cases h4 : 4 ≤ B x
    · refine ⟨x, hx, fun v => ?_⟩
      by_cases hv : v = x
      · subst v; simp [addBoard, single, hx]; omega
      · simp [addBoard, single, hv]
    · have hex : ∃ x', x' ≠ x ∧ grp i x' := by
        apply Classical.byContradiction; intro no
        have heq : load1 (w i) = B x / 2 := by
          unfold load1
          have hc : total G.verts (fun z => if 2 ≤ B z ∧ w_of z = w i then B z / 2 else 0) =
              total G.verts (fun z => if z = x then B x / 2 else 0) :=
            total_congr fun z _ => by
              by_cases hz : z = x
              · subst z; rw [if_pos ⟨hx.1, hx.2⟩, if_pos rfl]
              · have hn : ¬ (2 ≤ B z ∧ w_of z = w i) := fun q => no ⟨z, hz, q⟩
                rw [if_neg hn, if_neg hz]
          rw [hc, total_ite_eq G.nodup (G.complete x)]
        have := hload_wi i; omega
      obtain ⟨x', hne, hx'⟩ := hex
      refine ⟨x', hx', fun v => ?_⟩
      by_cases h1 : v = x
      · subst v; simp [addBoard, single, hne.symm, hx]; omega
      by_cases h2 : v = x'
      · subst v; simp [addBoard, single, h1, hx']; omega
      · simp [addBoard, single, h1, h2]
  have hgrp_win_extra_u : ∀ i, Solves G (addBoard (grpB i) (single (u i) 1)) r := by
    intro i
    obtain ⟨x, hx⟩ := hgrp_ne i
    obtain ⟨x', hx', hsp⟩ := hgrp_split i x hx
    have hax : G.adj x (u i) := hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1
    have hax' : G.adj x' (u i) := hu_eq_grp i x' hx' ▸ (hgeom x' hx'.1).2.1
    have hd2 : Delivers G (addBoard (single x 2) (single x' 2)) (u i) 2 :=
      plus (parcel hax 1) (parcel hax' 1)
    have hle : leBoard (addBoard (addBoard (single x 2) (single x' 2)) (single (u i) 2))
        (addBoard (grpB i) (single (u i) 1)) := fun v => by
      have hsv := hsp v
      dsimp only [grpB, addBoard, single] at hsv ⊢
      by_cases hvu : v = u i
      · subst v
        have hnu : ¬ grp i (u i) := fun q => by have := (hgeom (u i) q.1).1; have := (hu_spec i).1; omega
        have hux : u i ≠ x := fun q => by have := (hgeom x hx.1).1; have := (hu_spec i).1; rw [← q] at *; omega
        have hux' : u i ≠ x' := fun q => by have := (hgeom x' hx'.1).1; have := (hu_spec i).1; rw [← q] at *; omega
        simp [hnu, hux, hux']
      · simp only [if_neg hvu, Nat.add_zero] at ⊢
        by_cases hg : grp i v
        · rw [if_pos hg] at hsv ⊢; exact hsv
        · rw [if_neg hg] at hsv ⊢; omega
    have hdel4 : Delivers G (addBoard (grpB i) (single (u i) 1)) (u i) 4 :=
      delivers_mono G hle (plus hd2 (self (H := G) (t := u i) 2))
    exact send (send hdel4 (hu_spec i).2.2 (k := 2) (by omega)) (hw_spec i).2.2 (k := 1) (by omega)
  have hgrp_win_extra_cost6 : ∀ i x, grp i x →
      ∃ W : Board V, leBoard W (grpB i) ∧ mass G W ≤ 6 ∧
        Solves G (addBoard W (single x 1)) r := by
    intro i x hx
    have hax : G.adj x (u i) := hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1
    have hxu : x ≠ u i := fun q => by have := (hgeom x hx.1).1; have := (hu_spec i).1; rw [q] at *; omega
    have hodd := hgrp_odd i x hx
    by_cases h5 : 5 ≤ B x
    · let W := addBoard (single x 5) (single (u i) 1)
      have hW_le : leBoard W (grpB i) := fun v => by
        dsimp only [W, grpB, addBoard, single]
        by_cases h1 : v = x
        · subst v; simp [hx, hxu]; omega
        by_cases h2 : v = u i
        · subst v; simp [h1]; split <;> omega
        · simp [h1, h2]
      have hW_m : mass G W ≤ 6 := by dsimp only [W]; rw [mass_add, mass_single, mass_single]; omega
      have hW_win : Solves G (addBoard W (single x 1)) r := by
        have hle4 : leBoard (addBoard (single x 6) (single (u i) 1)) (addBoard W (single x 1)) := fun v => by
          dsimp only [W, addBoard, single]
          by_cases h1 : v = x
          · subst v; simp [hxu]
          by_cases h2 : v = u i
          · subst v; simp [h1]
          · simp [h1, h2]
        have hdel4 : Delivers G (addBoard W (single x 1)) (u i) 4 :=
          delivers_mono G hle4 (plus (parcel hax 3) (self (H := G) (t := u i) 1))
        exact send (send hdel4 (hu_spec i).2.2 (k := 2) (by omega)) (hw_spec i).2.2 (k := 1) (by omega)
      exact ⟨W, hW_le, hW_m, hW_win⟩
    · have hBx3 : B x = 3 := by omega
      obtain ⟨x', hx', hsp⟩ := hgrp_split i x hx
      have hne' : x' ≠ x := fun q => by
        have hv := hsp x; rw [q] at hv; simp [addBoard, single, hx] at hv; omega
      have hax' : G.adj x' (u i) := hu_eq_grp i x' hx' ▸ (hgeom x' hx'.1).2.1
      have hx'u : x' ≠ u i := fun q => by have := (hgeom x' hx'.1).1; have := (hu_spec i).1; rw [q] at *; omega
      let W := addBoard (addBoard (single x 3) (single x' 2)) (single (u i) 1)
      have hW_le : leBoard W (grpB i) := fun v => by
        dsimp only [W, grpB, addBoard, single]
        by_cases h1 : v = x
        · subst v; simp [hx, hne'.symm, hxu]; omega
        by_cases h2 : v = x'
        · subst v; simp [h1, hx', hx'u]; omega
        by_cases h3 : v = u i
        · subst v; simp [h1, h2]; split <;> omega
        · simp [h1, h2, h3]
      have hW_m : mass G W ≤ 6 := by
        dsimp only [W]; rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega
      have hW_win : Solves G (addBoard W (single x 1)) r := by
        have hle4 : leBoard (addBoard (addBoard (single x 4) (single x' 2)) (single (u i) 1))
            (addBoard W (single x 1)) := fun v => by
          dsimp only [W, addBoard, single]
          by_cases h1 : v = x
          · subst v; simp [hne'.symm, hxu]
          by_cases h2 : v = x'
          · subst v; simp [h1, hx'u]
          by_cases h3 : v = u i
          · subst v; simp [h1, h2]
          · simp [h1, h2, h3]
        have hdel4 : Delivers G (addBoard W (single x 1)) (u i) 4 :=
          delivers_mono G hle4 (plus (plus (parcel hax 2) (parcel hax' 1)) (self (H := G) (t := u i) 1))
        exact send (send hdel4 (hu_spec i).2.2 (k := 2) (by omega)) (hw_spec i).2.2 (k := 1) (by omega)
      exact ⟨W, hW_le, hW_m, hW_win⟩
  have hgrp_win_extra : ∀ i x, grp i x → Solves G (addBoard (grpB i) (single x 1)) r := fun i x hx => by
    obtain ⟨W, hle, _, hwin⟩ := hgrp_win_extra_cost6 i x hx
    exact delivers_mono G (fun v => by dsimp only [addBoard]; have := hle v; omega) hwin
  have hgrpB_le : ∀ i, leBoard (grpB i) B := fun i v => by
    dsimp only [grpB]
    by_cases h1 : grp i v
    · simp [h1]
    by_cases h2 : v = u i
    · subst v; have := (hu_spec i).2.1; simp [h1]; omega
    · simp [h1, h2]
  -- Local structure: `u_inj`, no cross-`D_2` edge from `P_i`, no edge between `P_i` and `P_j`!
  have hno_cross_D2 : ∀ i x z, grp i x → L.d z = 2 → G.adj x z → z = u i := by
    intro i x z hx hdz hxz
    apply Classical.byContradiction; intro hne_u
    have hBz_odd := hff x z hx.1 hxz
    have hBz1 : B z = 1 := by
      have : B z < 2 := Nat.lt_of_not_ge fun h2 => by have := (hgeom z h2).1; omega
      omega
    obtain ⟨w', hzw', hdw'⟩ := L.down z (by omega)
    have hdw'1 : L.d w' = 1 := by omega
    have hw'r := adj_r_of_d1 hdw'1
    by_cases hBw' : 1 ≤ B w'
    · -- `x(2) → z(1) → w'(1) → r` costs 4 ≤ 8!
      have hxz_ne : x ≠ z := fun q => G.irrefl x (q ▸ hxz)
      have hxw'_ne : x ≠ w' := fun q => by have := (hgeom x hx.1).1; rw [q] at this; omega
      have hzw'_ne : z ≠ w' := fun q => G.irrefl z (q ▸ hzw')
      let W := addBoard (addBoard (single x 2) (single z 1)) (single w' 1)
      have hle : leBoard W B := fun v => by
        dsimp only [W, addBoard, single]
        by_cases h1 : v = x
        · subst v; simp [hxz_ne, hxw'_ne]; omega
        by_cases h2 : v = z
        · subst v; simp [h1, hzw'_ne]; omega
        by_cases h3 : v = w'
        · subst v; simp [h1, h2]; omega
        · simp [h1, h2, h3]
      have hm : mass G W ≤ 8 := by
        dsimp only [W]; rw [mass_add, mass_add, mass_single, mass_single, mass_single]; omega
      exact hno8 W hle hm (win_cost4 hxz hzw' hw'r)
    · have hBw'0 : B w' = 0 := by omega
      obtain ⟨j, hj⟩ := (hw_iff w').mp ⟨hdw'1, hBw'0⟩
      subst hj
      by_cases hij : j = i
      · subst j
        -- `x(2) → z(1) → w i` + `x'(2) → u i(1) → w i` costs 6 ≤ 8!
        obtain ⟨x', hx', hsp⟩ := hgrp_split i x hx
        have hax' : G.adj x' (u i) := hu_eq_grp i x' hx' ▸ (hgeom x' hx'.1).2.1
        have hdel1 : Delivers G (addBoard (single x 2) (single z 1)) (w i) 1 :=
          send (plus (parcel hxz 1) (self (H := G) (t := z) 1)) hzw' (k := 1) (by omega)
        have hdel2 : Delivers G (addBoard (single x' 2) (single (u i) 1)) (w i) 1 :=
          send (plus (parcel hax' 1) (self (H := G) (t := u i) 1)) (hu_spec i).2.2 (k := 1) (by omega)
        let W := addBoard (addBoard (single x 2) (single z 1)) (addBoard (single x' 2) (single (u i) 1))
        have hle : leBoard W B := fun v => by
          have hsv := hsp v
          dsimp only [W, addBoard, single] at hsv ⊢
          by_cases hvz : v = z
          · subst v
            have hnz : ¬ grp i z := fun q => by have := (hgeom z q.1).1; omega
            rw [if_neg hnz] at hsv; simp [hne_u]; omega
          by_cases hvu : v = u i
          · subst v
            have hnu : ¬ grp i (u i) := fun q => by have := (hgeom (u i) q.1).1; have := (hu_spec i).1; omega
            rw [if_neg hnu] at hsv; have := (hu_spec i).2.1; simp [hvz]; omega
          · simp only [if_neg hvz, if_neg hvu, Nat.add_zero]
            by_cases hg : grp i v
            · rw [if_pos hg] at hsv; exact hsv
            · rw [if_neg hg] at hsv; omega
        have hm : mass G W ≤ 8 := by
          dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
        exact hno8 W hle hm (send (plus hdel1 hdel2) (hw_spec i).2.2 (k := 1) (by omega))
      · by_cases hzu : z = u j
        · -- `x(2) → u j` + `grpB j` costs `2 + 5 = 7 ≤ 8`!
          subst hzu
          obtain ⟨y, hy⟩ := hgrp_ne j
          obtain ⟨y', hy', hsp⟩ := hgrp_split j y hy
          have hay : G.adj y (u j) := hu_eq_grp j y hy ▸ (hgeom y hy.1).2.1
          have hay' : G.adj y' (u j) := hu_eq_grp j y' hy' ▸ (hgeom y' hy'.1).2.1
          let W := addBoard (addBoard (single x 2) (addBoard (single y 2) (single y' 2))) (single (u j) 1)
          have hle : leBoard W B := fun v => by
            have hsv := hsp v; dsimp only [W, addBoard, single] at hsv ⊢
            by_cases h1 : v = x
            · subst v
              have hnx : ¬ grp j x := fun q => hij (hgrp_disj j i x q hx)
              have hxu : x ≠ u j := fun q => G.irrefl x (q ▸ hxz)
              rw [if_neg hnx] at hsv; simp [hxu]; omega
            by_cases h2 : v = u j
            · subst v
              have hnu : ¬ grp j (u j) := fun q => by have := (hgeom (u j) q.1).1; have := (hu_spec j).1; omega
              rw [if_neg hnu] at hsv; have := (hu_spec j).2.1; simp [h1]; omega
            · simp only [if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
              by_cases hg : grp j v
              · rw [if_pos hg] at hsv; exact hsv
              · rw [if_neg hg] at hsv; omega
          have hm : mass G W ≤ 8 := by
            dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
          have hdel4 : Delivers G W (u j) 4 :=
            plus (plus (parcel hxz 1) (plus (parcel hay 1) (parcel hay' 1))) (self (H := G) (t := u j) 1)
          exact hno8 W hle hm (send (send hdel4 (hu_spec j).2.2 (k := 2) (by omega)) (hw_spec j).2.2 (k := 1) (by omega))
        · -- `x(2) → z(1) → w j` + `y(2) → u j(1) → w j` costs 6 ≤ 8!
          obtain ⟨y, hy⟩ := hgrp_ne j
          have hay : G.adj y (u j) := hu_eq_grp j y hy ▸ (hgeom y hy.1).2.1
          have hxy : x ≠ y := fun q => hij (hgrp_disj j i x (q ▸ hy) hx)
          have hxz_ne : x ≠ z := fun q => G.irrefl x (q ▸ hxz)
          have hxu : x ≠ u j := fun q => by have := (hgeom x hx.1).1; have := (hu_spec j).1; rw [q] at *; omega
          have hyz : y ≠ z := fun q => by have := (hgeom y hy.1).1; rw [q] at *; omega
          have hyu : y ≠ u j := fun q => by have := (hgeom y hy.1).1; have := (hu_spec j).1; rw [q] at *; omega
          let W := addBoard (addBoard (single x 2) (single z 1)) (addBoard (single y 2) (single (u j) 1))
          have hle : leBoard W B := fun v => by
            dsimp only [W, addBoard, single]
            by_cases h1 : v = x
            · subst v; simp [hxz_ne, hxy, hxu]; omega
            by_cases h2 : v = z
            · subst v; simp [h1, hyz.symm, hzu]; omega
            by_cases h3 : v = y
            · subst v; simp [h1, h2, hyu]; omega
            by_cases h4 : v = u j
            · subst v; have := (hu_spec j).2.1; simp [h1, h2, h3]; omega
            · simp [h1, h2, h3, h4]
          have hm : mass G W ≤ 8 := by
            dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
          have hd1 := send (plus (parcel hxz 1) (self (H := G) (t := z) 1)) hzw' (k := 1) (by omega)
          have hd2 := send (plus (parcel hay 1) (self (H := G) (t := u j) 1)) (hu_spec j).2.2 (k := 1) (by omega)
          exact hno8 W hle hm (send (plus hd1 hd2) (hw_spec j).2.2 (k := 1) (by omega))
  have hu_inj : ∀ i j, u i = u j → i = j := fun i j heq => by
    obtain ⟨x, hx⟩ := hgrp_ne i
    have hax : G.adj x (u j) := heq ▸ (hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1)
    have h1 : u j = u i := hno_cross_D2 i x (u j) hx (hu_spec j).1 hax
    apply Classical.byContradiction; intro hne
    obtain ⟨y, hy⟩ := hgrp_ne j
    obtain ⟨y', hy', hsp⟩ := hgrp_split j y hy
    have hay : G.adj y (u j) := hu_eq_grp j y hy ▸ (hgeom y hy.1).2.1
    have hay' : G.adj y' (u j) := hu_eq_grp j y' hy' ▸ (hgeom y' hy'.1).2.1
    let W := addBoard (addBoard (single x 2) (addBoard (single y 2) (single y' 2))) (single (u j) 1)
    have hle : leBoard W B := fun v => by
      have hsv := hsp v; dsimp only [W, addBoard, single] at hsv ⊢
      by_cases h1 : v = x
      · subst v
        have hnx : ¬ grp j x := fun q => hne (hgrp_disj i j x hx q)
        have hxu : x ≠ u j := fun q => G.irrefl x (q ▸ hax)
        rw [if_neg hnx] at hsv; simp [hxu]; omega
      by_cases h2 : v = u j
      · subst v
        have hnu : ¬ grp j (u j) := fun q => by have := (hgeom (u j) q.1).1; have := (hu_spec j).1; omega
        rw [if_neg hnu] at hsv; have := (hu_spec j).2.1; simp [h1]; omega
      · simp only [if_neg h1, if_neg h2, Nat.zero_add, Nat.add_zero]
        by_cases hg : grp j v
        · rw [if_pos hg] at hsv; exact hsv
        · rw [if_neg hg] at hsv; omega
    have hm : mass G W ≤ 8 := by
      dsimp only [W]; rw [mass_add, mass_add, mass_add, mass_single, mass_single, mass_single, mass_single]; omega
    have hd4 : Delivers G W (u j) 4 :=
      plus (plus (parcel hax 1) (plus (parcel hay 1) (parcel hay' 1))) (self (H := G) (t := u j) 1)
    exact hno8 W hle hm (send (send hd4 (hu_spec j).2.2 (k := 2) (by omega)) (hw_spec j).2.2 (k := 1) (by omega))
  -- No edge between `P_i` and `P_j` (`i ≠ j`)!
  have hno_grp_edge : ∀ i j x y, i ≠ j → grp i x → grp j y → ¬ G.adj x y := by
    intro i j x y hij hx hy hadj
    obtain ⟨W, hW_le, hW_m, hW_win⟩ := hgrp_win_extra_cost6 j y hy
    let W' := addBoard (single x 2) W
    have hle : leBoard W' B := fun v => by
      have hwv := hW_le v; have hbv := hgrpB_le j v
      dsimp only [W', addBoard, single, grpB] at hwv ⊢
      by_cases hvx : v = x
      · subst v
        have hnx : ¬ grp j x := fun q => hij (hgrp_disj i j x hx q)
        have hxu : x ≠ u j := fun q => by have := (hgeom x hx.1).1; have := (hu_spec j).1; rw [q] at *; omega
        simp only [if_neg hnx, if_neg hxu] at hwv; simp; omega
      · simp only [if_neg hvx, Nat.zero_add]; exact Nat.le_trans hwv hbv
    have hm : mass G W' ≤ 8 := by dsimp only [W']; rw [mass_add, mass_single]; omega
    have hwin : Solves G W' r := by
      obtain ⟨E1, hr1, hE1⟩ := parcel hadj 1
      have hr : Reach G W' (addBoard E1 W) := reach_add_right G W hr1
      have hle2 : leBoard (addBoard W (single y 1)) (addBoard E1 W) := fun v => by
        dsimp only [addBoard, single]; by_cases h : v = y
        · subst v; simp; omega
        · simp [h]
      obtain ⟨E2, hr2, hE2⟩ := delivers_mono G hle2 hW_win
      exact ⟨E2, reach_trans hr hr2, hE2⟩
    exact hno8 W' hle hm hwin
  have hdv0 : L.d v₀ = 3 := by
    obtain ⟨a0, ha0⟩ := hgrp_ne 0
    obtain ⟨b0, hb0⟩ := hgrp_ne 1
    have hav := hub a0 ha0.1
    have hbv := hub b0 hb0.1
    have hbd := L.bound v₀
    have hge2 : 2 ≤ L.d v₀ := by have := hlip a0 v₀ hav; have := (hgeom a0 ha0.1).1; omega
    by_cases h2 : L.d v₀ = 2
    · have h1 := hno_cross_D2 0 a0 v₀ ha0 h2 hav
      have h2' := hno_cross_D2 1 b0 v₀ hb0 h2 hbv
      exact absurd (hu_inj 0 1 (h1.symm.trans h2')) (by decide)
    · omega
  -- Helper: given `x` with `G.adj x v` (`B v = 1, L.d v = 3`), `y ∈ grp j` with `G.adj y v`,
  -- `single x 2 + single v 1 + grpB j` solves `r`!
  have hwin_via : ∀ (j : Fin 3) (x y v : V), grp j y → G.adj x v → G.adj y v →
      Solves G (addBoard (addBoard (single x 2) (single v 1)) (grpB j)) r := by
    intro j x y v hy hxv hyv
    have hdel : Delivers G (addBoard (single x 2) (single v 1)) y 1 :=
      send (plus (parcel hxv 1) (self (H := G) (t := v) 1)) (G.symm hyv) (k := 1) (by omega)
    obtain ⟨E1, hr1, hE1⟩ := hdel
    have hr : Reach G (addBoard (addBoard (single x 2) (single v 1)) (grpB j)) (addBoard E1 (grpB j)) :=
      reach_add_right G (grpB j) hr1
    have hle : leBoard (addBoard (grpB j) (single y 1)) (addBoard E1 (grpB j)) := fun z => by
      dsimp only [addBoard, single]; by_cases h : z = y
      · subst z; simp; omega
      · simp [h]
    obtain ⟨E2, hr2, hE2⟩ := delivers_mono G hle (hgrp_win_extra j y hy)
    exact ⟨E2, reach_trans hr hr2, hE2⟩
  have hv0_all : ∀ i x, grp i x → G.adj x v₀ := fun i x hx => hub x hx.1
  -- Components `Q i` in `H := off G Ban`!
  let Ban (a : V) : Prop := a = r ∨ a = v₀ ∨ ∃ t : Fin 3, a = w t
  let H := off G Ban
  have hnotBan_odd : ∀ z, ¬ Ban z → B z % 2 = 1 := fun z hnb => by
    by_cases hev : B z % 2 = 0
    · rcases (heven_iff z).mp hev with rfl | ⟨t, rfl⟩
      · exact (hnb (Or.inl rfl)).elim
      · exact (hnb (Or.inr (Or.inr ⟨t, rfl⟩))).elim
    · omega
  have hu_notBan : ∀ i, ¬ Ban (u i) := fun i hb => by
    have h2 := (hu_spec i).1
    rcases hb with h | h | ⟨t, h⟩
    · rw [h] at h2; have := L.zero; omega
    · rw [h] at h2; omega
    · rw [h] at h2; have := (hw_spec t).1; omega
  have hgrp_notBan : ∀ i x, grp i x → ¬ Ban x := fun i x hx hb => by
    have h3 := (hgeom x hx.1).1
    rcases hb with rfl | rfl | ⟨t, rfl⟩
    · have := L.zero; omega
    · have := hx.1; omega
    · have := (hw_spec t).1; omega
  have hgrp_in_Q : ∀ i x, grp i x → ∃ l, WalkLen H (u i) x l := fun i x hx =>
    ⟨1, .step ⟨G.symm (hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1), hu_notBan i, hgrp_notBan i x hx⟩ (.refl x)⟩
  -- Fact 4.1: `Q i` and `Q j` (`i ≠ j`) are disjoint!
  have hQ_disj : ∀ i j z, (∃ l, WalkLen H (u i) z l) → (∃ l, WalkLen H (u j) z l) → i = j := by
    intro i j z ⟨l1, hw1⟩ ⟨l2, hw2⟩
    apply Classical.byContradiction; intro hij
    let S (a : V) : Prop := grp i a
    let T (a : V) : Prop := ∃ t : Fin 3, t ≠ i ∧ (grp t a ∨ a = u t)
    have hex_w : ∃ l a b, S a ∧ T b ∧ WalkLen H a b l := by
      obtain ⟨xi, hxi⟩ := hgrp_ne i
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      exact ⟨l0 + l1 + l2, xi, u j, hxi, ⟨j, Ne.symm hij, Or.inr rfl⟩,
        walkLen_trans (walkLen_trans (walkLen_symm hwi) hw1) (walkLen_symm hw2)⟩
    obtain ⟨xi, y, Int, _, hxi, ⟨j', hj'i, hy⟩, hInt_spec, hdel_H⟩ := shortest_walk_delivers S T hex_w
    have hdel_G : Delivers G (fun v => if v = xi then 2 else if Int v then 1 else 0) y 1 := by
      obtain ⟨E, hre, hE⟩ := hdel_H
      exact ⟨E, reach_sub (H := H) (K := G) (fun _ _ h => h.1) hre, hE⟩
    obtain ⟨m, hmi, hmj'⟩ := fin3_third i j' hj'i.symm
    obtain ⟨xi', hxi', hsp⟩ := hgrp_split i xi hxi
    obtain ⟨zm, hzm⟩ := hgrp_ne m
    -- Win 1: `xi(2) + Int(1) → y` + `grpB j'` wins `r`!
    have hwin1 : Solves G (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (grpB j')) r := by
      obtain ⟨E1, hr1, hE1⟩ := hdel_G
      have hr := reach_add_right G (grpB j') hr1
      have hle : leBoard (addBoard (grpB j') (single y 1)) (addBoard E1 (grpB j')) := fun v => by
        dsimp only [addBoard, single]; by_cases h : v = y
        · subst v; simp; omega
        · simp [h]
      have hwy : Solves G (addBoard (grpB j') (single y 1)) r := by
        rcases hy with hy_grp | rfl
        · exact hgrp_win_extra j' y hy_grp
        · exact hgrp_win_extra_u j'
      obtain ⟨E2, hr2, hE2⟩ := delivers_mono G hle hwy
      exact ⟨E2, reach_trans hr hr2, hE2⟩
    -- Win 2: `xi'(2) → v₀(1) → zm` + `grpB m` wins `r`!
    have hwin2 := hwin_via m xi' zm v₀ hzm (hv0_all i xi' hxi') (hv0_all m zm hzm)
    -- Disjointness: `Win 1 + Win 2 ≤ B`!
    have hInt_notBan : ∀ v, Int v → ¬ Ban v := fun v hv => by
      obtain ⟨hvx, _, _, _, ⟨l1, hw1⟩, _⟩ := hInt_spec v hv
      cases hw1 with
      | refl => exact (hvx rfl).elim
      | step e rest =>
        cases rest with
        | refl => exact e.2.2
        | step e2 rest2 =>
          -- last vertex of any nonempty walk in `H` has `¬ Ban`
          have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
            intro n; induction n with
            | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
            | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
          exact hend (.step e2 rest2)
    have hle_all : leBoard (addBoard
        (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (grpB j'))
        (addBoard (addBoard (single xi' 2) (single v₀ 1)) (grpB m))) B := fun v => by
      have hsv := hsp v; dsimp only [grpB, addBoard, single] at hsv ⊢
      have hnv0 : ∀ t, ¬ grp t v₀ := fun t ht => by have := ht.1; omega
      have hv0u : ∀ t, v₀ ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      by_cases hgi : grp i v
      · have hnj' : ¬ grp j' v := fun q => hj'i (hgrp_disj j' i v q hgi)
        have hnm : ¬ grp m v := fun q => hmi (hgrp_disj m i v q hgi)
        have hv_ne_v0 : v ≠ v₀ := fun q => hnv0 i (q ▸ hgi)
        have hvu_j' : v ≠ u j' := fun q => by have := (hgeom v hgi.1).1; have := (hu_spec j').1; rw [q] at *; omega
        have hvu_m : v ≠ u m := fun q => by have := (hgeom v hgi.1).1; have := (hu_spec m).1; rw [q] at *; omega
        have hnInt : ¬ Int v := fun q => (hInt_spec v q).2.2.1 hgi
        rw [if_pos hgi] at hsv
        simp only [if_neg hnInt, if_neg hnj', if_neg hvu_j', if_neg hv_ne_v0, if_neg hnm, if_neg hvu_m]
        by_cases hvx : v = xi <;> by_cases hvx' : v = xi' <;> simp [hvx, hvx'] at hsv ⊢ <;> omega
      · rw [if_neg hgi] at hsv
        have hvx : v ≠ xi := fun q => hgi (q ▸ hxi)
        have hvx' : v ≠ xi' := fun q => hgi (q ▸ hxi')
        simp only [if_neg hvx, if_neg hvx', Nat.zero_add]
        by_cases hv0 : v = v₀
        · subst v; have hnInt : ¬ Int v₀ := fun q => hInt_notBan v₀ q (Or.inr (Or.inl rfl))
          simp [hnInt, hnv0, hv0u]; omega
        simp only [if_neg hv0, Nat.zero_add]
        by_cases hIntv : Int v
        · have hnb := hInt_notBan v hIntv
          have hnt := (hInt_spec v hIntv).2.2.2.1
          have hnj' : ¬ grp j' v := fun q => hnt ⟨j', hj'i, Or.inl q⟩
          have hvuj' : v ≠ u j' := fun q => hnt ⟨j', hj'i, Or.inr q⟩
          have hnm : ¬ grp m v := fun q => hnt ⟨m, hmi, Or.inl q⟩
          have hvum : v ≠ u m := fun q => hnt ⟨m, hmi, Or.inr q⟩
          have hodd := hnotBan_odd v hnb
          simp [hIntv, hnj', hvuj', hnm, hvum]; omega
        · simp only [if_neg hIntv, Nat.zero_add]
          by_cases hgj' : grp j' v
          · have hnm : ¬ grp m v := fun q => hmj' (hgrp_disj m j' v q hgj')
            have hvum : v ≠ u m := fun q => by have := (hgeom v hgj'.1).1; have := (hu_spec m).1; rw [q] at *; omega
            simp [hgj', hnm, hvum]
          by_cases hgm : grp m v
          · have hvuj' : v ≠ u j' := fun q => by have := (hgeom v hgm.1).1; have := (hu_spec j').1; rw [q] at *; omega
            simp [hgj', hgm, hvuj']
          by_cases hvuj' : v = u j'
          · subst v; have hne_u : u j' ≠ u m := fun q => hmj' (hu_inj m j' q.symm)
            have := (hu_spec j').2.1; simp [hgj', hgm, hne_u]; omega
          by_cases hvum : v = u m
          · subst v; have := (hu_spec m).2.1; simp [hgj', hgm, hvuj']; omega
          · simp [hgj', hgm, hvuj', hvum]
    exact hfail2 (delivers_mono G hle_all (plus hwin1 hwin2))
  -- Fact 4.2: No vertex of `Q i` is adjacent to `r`!
  have hQ_no_r : ∀ i z, (∃ l, WalkLen H (u i) z l) → ¬ G.adj z r := by
    intro i z ⟨lz, hwz⟩ hzr
    let S (a : V) : Prop := grp i a
    let T (a : V) : Prop := ¬ Ban a ∧ G.adj a r
    have hz_notBan : ¬ Ban z := by
      cases hwz with
      | refl => exact hu_notBan i
      | step e rest =>
        have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
          intro n; induction n with
          | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
          | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
        exact hend (.step e rest)
    have hex_w : ∃ l a b, S a ∧ T b ∧ WalkLen H a b l := by
      obtain ⟨xi, hxi⟩ := hgrp_ne i
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      exact ⟨l0 + lz, xi, z, hxi, ⟨hz_notBan, hzr⟩, walkLen_trans (walkLen_symm hwi) hwz⟩
    obtain ⟨xi, y, Int, _, hxi, ⟨hy_nb, hyr⟩, hInt_spec, hdel_H⟩ := shortest_walk_delivers S T hex_w
    have hdel_G : Delivers G (fun v => if v = xi then 2 else if Int v then 1 else 0) y 1 := by
      obtain ⟨E, hre, hE⟩ := hdel_H
      exact ⟨E, reach_sub (H := H) (K := G) (fun _ _ h => h.1) hre, hE⟩
    -- `y` is in `Q i` (reachable from `xi`, which is in `Q i`) and `y ≠ xi` (since `L.d xi = 3`, `G.adj y r → L.d y = 1`)!
    have hxy_ne : xi ≠ y := fun q => by
      subst q; have := hlip xi r hyr; have := L.zero; have := (hgeom xi hxi.1).1; omega
    have hdy1 : L.d y = 1 := by
      have := hlip y r hyr; have h0 := L.zero
      have hyr_ne : y ≠ r := fun q => G.irrefl y (q ▸ hyr)
      have h0' : L.d y ≠ 0 := fun q => hyr_ne (d0_iff.mp q)
      omega
    obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i :=
      if h : i = 0 then ⟨1, by rw [h]; decide⟩ else ⟨0, Ne.symm h⟩
    obtain ⟨m, hmi, hmj⟩ := fin3_third i j hji.symm
    obtain ⟨yj, hyj⟩ := hgrp_ne j
    obtain ⟨zm, hzm⟩ := hgrp_ne m
    have hwin1 : Solves G (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1)) r :=
      send (plus hdel_G (self (H := G) (t := y) 1)) hyr (k := 1) (by omega)
    have hwin2 := hwin_via m yj zm v₀ hzm (hv0_all j yj hyj) (hv0_all m zm hzm)
    have hInt_in_Qi : ∀ v, Int v → ∃ l, WalkLen H (u i) v l := fun v hv => by
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      obtain ⟨l1, hw1⟩ := (hInt_spec v hv).2.2.2.2.1
      exact ⟨l0 + l1, walkLen_trans hwi hw1⟩
    have hInt_notBan : ∀ v, Int v → ¬ Ban v := fun v hv => by
      obtain ⟨hvx, _, _, _, ⟨l1, hw1⟩, _⟩ := hInt_spec v hv
      cases hw1 with
      | refl => exact (hvx rfl).elim
      | step e rest =>
        have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
          intro n; induction n with
          | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
          | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
        exact hend (.step e rest)
    have hle_all : leBoard (addBoard
        (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1))
        (addBoard (addBoard (single yj 2) (single v₀ 1)) (grpB m))) B := fun v => by
      dsimp only [grpB, addBoard, single]
      have hnv0 : ∀ t, ¬ grp t v₀ := fun t ht => by have := ht.1; omega
      have hv0u : ∀ t, v₀ ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      have hy_not_grp : ∀ t, ¬ grp t y := fun t ht => by have := (hgeom y ht.1).1; omega
      have hy_ne_u : ∀ t, y ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      have hy_ne_v0 : y ≠ v₀ := fun q => by rw [q] at hdy1; omega
      by_cases hvxi : v = xi
      · subst v
        have hne_yj : xi ≠ yj := fun q => hji (hgrp_disj j i xi (q ▸ hyj) hxi)
        have hnm : ¬ grp m xi := fun q => hmi (hgrp_disj m i xi q hxi)
        have hv_ne_v0 : xi ≠ v₀ := fun q => hnv0 i (q ▸ hxi)
        have hvu_m : xi ≠ u m := fun q => by have := (hgeom xi hxi.1).1; have := (hu_spec m).1; rw [q] at *; omega
        simp [hxy_ne, hne_yj, hv_ne_v0, hnm, hvu_m]; omega
      by_cases hvy : v = y
      · subst v
        have hnInt : ¬ Int y := fun q => (hInt_spec y q).2.1 rfl
        have hne_yj : y ≠ yj := fun q => hy_not_grp j (q ▸ hyj)
        have hodd := hnotBan_odd y hy_nb
        simp [hvxi, hnInt, hne_yj, hy_ne_v0, hy_not_grp, hy_ne_u]; omega
      simp only [if_neg hvxi, if_neg hvy, Nat.add_zero]
      by_cases hIntv : Int v
      · have hqi := hInt_in_Qi v hIntv
        have hnb := hInt_notBan v hIntv
        have hne_yj : v ≠ yj := fun q => hji (hQ_disj j i v (q ▸ hgrp_in_Q j yj hyj) hqi)
        have hnm : ¬ grp m v := fun q => hmi (hQ_disj m i v (hgrp_in_Q m v q) hqi)
        have hvum : v ≠ u m := fun q => hmi (hQ_disj m i v (q ▸ ⟨0, .refl _⟩) hqi)
        have hv0 : v ≠ v₀ := fun q => hnb (Or.inr (Or.inl q))
        have hodd := hnotBan_odd v hnb
        simp [hIntv, hne_yj, hv0, hnm, hvum]; omega
      · simp only [if_neg hIntv, Nat.zero_add]
        by_cases hvyj : v = yj
        · subst v
          have hnm : ¬ grp m yj := fun q => hmj (hgrp_disj m j yj q hyj)
          have hv0 : yj ≠ v₀ := fun q => hnv0 j (q ▸ hyj)
          have hvum : yj ≠ u m := fun q => by have := (hgeom yj hyj.1).1; have := (hu_spec m).1; rw [q] at *; omega
          simp [hv0, hnm, hvum]; omega
        by_cases hv0 : v = v₀
        · subst v; simp [hvyj, hnv0, hv0u]; omega
        simp only [if_neg hvyj, if_neg hv0, Nat.zero_add]
        by_cases hgm : grp m v
        · simp [hgm]
        by_cases hvum : v = u m
        · subst v; have := (hu_spec m).2.1; simp [hgm]; omega
        · simp [hgm, hvum]
    exact hfail2 (delivers_mono G hle_all (plus hwin1 hwin2))
  -- Fact 4.3: For `i ≠ j`, no vertex of `Q i` is adjacent to `w j`!
  have hQ_no_other_w : ∀ i j z, i ≠ j → (∃ l, WalkLen H (u i) z l) → ¬ G.adj z (w j) := by
    intro i j z hij ⟨lz, hwz⟩ hzw
    let S (a : V) : Prop := grp i a
    let T (a : V) : Prop := ¬ Ban a ∧ G.adj a (w j)
    have hz_notBan : ¬ Ban z := by
      cases hwz with
      | refl => exact hu_notBan i
      | step e rest =>
        have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
          intro n; induction n with
          | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
          | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
        exact hend (.step e rest)
    have hex_w : ∃ l a b, S a ∧ T b ∧ WalkLen H a b l := by
      obtain ⟨xi, hxi⟩ := hgrp_ne i
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      exact ⟨l0 + lz, xi, z, hxi, ⟨hz_notBan, hzw⟩, walkLen_trans (walkLen_symm hwi) hwz⟩
    obtain ⟨xi, y, Int, _, hxi, ⟨hy_nb, hyw⟩, hInt_spec, hdel_H⟩ := shortest_walk_delivers S T hex_w
    have hdel_G : Delivers G (fun v => if v = xi then 2 else if Int v then 1 else 0) y 1 := by
      obtain ⟨E, hre, hE⟩ := hdel_H
      exact ⟨E, reach_sub (H := H) (K := G) (fun _ _ h => h.1) hre, hE⟩
    -- Notice `y ≠ xi` (since `L.d xi = 3`, `L.d (w j) = 1`, `G.adj y (w j) → L.d y ≤ 2`)!
    have hdy_le2 : L.d y ≤ 2 := by have := hlip y (w j) hyw; have := (hw_spec j).1; omega
    have hxy_ne : xi ≠ y := fun q => by subst q; have := (hgeom xi hxi.1).1; omega
    -- Since `hdel_H` delivers `1` from `xi` to `y` in `H` on a board supported ONLY on `{xi} ∪ Int`,
    -- and every `v ∈ Int` has `WalkLen H xi v`, if `y ≠ xi` then `y` MUST have a walk from `xi` in `H`!
    -- Actually `hdel_H` starts with mass only on `{xi} ∪ Int` and reaches `y` (`≠ xi, ∉ Int`), so `y` is reachable from `xi` in `H`!
    -- Prove a tiny 5-line helper `walk_of_delivers`? Or even easier: check `G.adj y (w j)` — `y ≠ u j` since if `y = u j`, `Q i` and `Q j` intersect?
    -- Check whether `y = u j` can happen without modifying `shortest_walk_delivers`:
    -- If `y = u j`, `y ∈ Q j` (`⟨0, .refl _⟩`); we still need `y ∈ Q i` to apply `hQ_disj`!
    -- Prove `walk_of_delivers_pos` directly: if `Delivers H B y 1`, `B y = 0`, and `∀ v, 0 < B v → ∃ l, WalkLen H (u i) v l`, then `∃ l, WalkLen H (u i) y l`.
    have hy_in_Qi : ∃ l, WalkLen H (u i) y l := by
      have hreach_prop : ∀ {X Y : Board V}, Reach H X Y →
          (∀ v, 0 < X v → ∃ l, WalkLen H (u i) v l) →
          ∀ v, 0 < Y v → ∃ l, WalkLen H (u i) v l := by
        intro X Y hr
        induction hr with
        | refl => intro h v hv; exact h v hv
        | tail _ hstep ih =>
          intro h v hv
          obtain ⟨a, b, hab, ha2, _, _, hoth⟩ := hstep
          by_cases hvb : v = b
          · subst v
            obtain ⟨l, hwa⟩ := ih h a (by omega)
            exact ⟨l + 1, walkLen_trans hwa (.step hab (.refl _))⟩
          · by_cases hva : v = a
            · subst v; exact ih h a (by omega)
            · rw [hoth v hva hvb] at hv; exact ih h v hv
      obtain ⟨E, hrE, hEy⟩ := hdel_H
      refine hreach_prop hrE (fun v hv => ?_) y (by omega)
      by_cases hvx : v = xi
      · subst v; exact hgrp_in_Q i xi hxi
      · have hIv : Int v := by
          by_cases hc : Int v
          · exact hc
          · simp [hvx, hc] at hv
        obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
        obtain ⟨l1, hw1⟩ := (hInt_spec v hIv).2.2.2.2.1
        exact ⟨l0 + l1, walkLen_trans hwi hw1⟩
    obtain ⟨m, hmi, hmj⟩ := fin3_third i j hij
    obtain ⟨yj, hyj⟩ := hgrp_ne j
    obtain ⟨yj', hyj', hspj⟩ := hgrp_split j yj hyj
    obtain ⟨zm, hzm⟩ := hgrp_ne m
    have hayj : G.adj yj (u j) := hu_eq_grp j yj hyj ▸ (hgeom yj hyj.1).2.1
    -- Win 1: `(xi(2) + Int(1) → y(1) → w j)` + `(yj(2) → u j(1) → w j)` → `2` at `w j` → `1` at `r`!
    have hd_wj1 : Delivers G (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1)) (w j) 1 :=
      send (plus hdel_G (self (H := G) (t := y) 1)) hyw (k := 1) (by omega)
    have hd_wj2 : Delivers G (addBoard (single yj 2) (single (u j) 1)) (w j) 1 :=
      send (plus (parcel hayj 1) (self (H := G) (t := u j) 1)) (hu_spec j).2.2 (k := 1) (by omega)
    have hwin1 : Solves G (addBoard
        (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1))
        (addBoard (single yj 2) (single (u j) 1))) r :=
      send (plus hd_wj1 hd_wj2) (hw_spec j).2.2 (k := 1) (by omega)
    -- Win 2: `yj'(2) → v₀(1) → zm` + `grpB m` → `1` at `r`!
    have hwin2 := hwin_via m yj' zm v₀ hzm (hv0_all j yj' hyj') (hv0_all m zm hzm)
    have hInt_in_Qi : ∀ v, Int v → ∃ l, WalkLen H (u i) v l := fun v hv => by
      obtain ⟨l0, hwi⟩ := hgrp_in_Q i xi hxi
      obtain ⟨l1, hw1⟩ := (hInt_spec v hv).2.2.2.2.1
      exact ⟨l0 + l1, walkLen_trans hwi hw1⟩
    have hInt_notBan : ∀ v, Int v → ¬ Ban v := fun v hv => by
      obtain ⟨hvx, _, _, _, ⟨l1, hw1⟩, _⟩ := hInt_spec v hv
      cases hw1 with
      | refl => exact (hvx rfl).elim
      | step e rest =>
        have hend : ∀ {n : Nat} {a b : V}, WalkLen H a b (n + 1) → ¬ Ban b := by
          intro n; induction n with
          | zero => intro a b hw; cases hw with | step e' r' => cases r'; exact e'.2.2
          | succ k' ih' => intro a b hw; cases hw with | step _ r' => exact ih' r'
        exact hend (.step e rest)
    have hle_all : leBoard (addBoard
        (addBoard (addBoard (fun v => if v = xi then 2 else if Int v then 1 else 0) (single y 1))
          (addBoard (single yj 2) (single (u j) 1)))
        (addBoard (addBoard (single yj' 2) (single v₀ 1)) (grpB m))) B := fun v => by
      have hsv := hspj v; dsimp only [grpB, addBoard, single] at hsv ⊢
      have hnv0 : ∀ t, ¬ grp t v₀ := fun t ht => by have := ht.1; omega
      have hv0u : ∀ t, v₀ ≠ u t := fun t ht => by have := (hu_spec t).1; rw [← ht] at this; omega
      have hy_not_grp : ∀ t, ¬ grp t y := fun t ht => by have := (hgeom y ht.1).1; omega
      have hy_ne_uj : y ≠ u j := fun q => hij (hQ_disj i j y hy_in_Qi (q ▸ ⟨0, .refl _⟩))
      have hy_ne_um : y ≠ u m := fun q => hmi (hQ_disj m i y (q ▸ ⟨0, .refl _⟩) hy_in_Qi)
      have hy_ne_v0 : y ≠ v₀ := fun q => hy_nb (Or.inr (Or.inl q))
      by_cases hgj : grp j v
      · have hvxi : v ≠ xi := fun q => hij (hgrp_disj i j v (q ▸ hxi) hgj)
        have hvy : v ≠ y := fun q => hy_not_grp j (q ▸ hgj)
        have hnInt : ¬ Int v := fun q => hij (hQ_disj i j v (hInt_in_Qi v q) (hgrp_in_Q j v hgj))
        have hvuj : v ≠ u j := fun q => by have := (hgeom v hgj.1).1; have := (hu_spec j).1; rw [q] at *; omega
        have hv0 : v ≠ v₀ := fun q => hnv0 j (q ▸ hgj)
        have hnm : ¬ grp m v := fun q => hmj (hgrp_disj m j v q hgj)
        have hvum : v ≠ u m := fun q => by have := (hgeom v hgj.1).1; have := (hu_spec m).1; rw [q] at *; omega
        rw [if_pos hgj] at hsv
        simp only [if_neg hvxi, if_neg hnInt, if_neg hvy, if_neg hvuj, if_neg hv0, if_neg hnm, if_neg hvum]
        by_cases h1 : v = yj <;> by_cases h2 : v = yj' <;> simp [h1, h2] at hsv ⊢ <;> omega
      · rw [if_neg hgj] at hsv
        have hvyj : v ≠ yj := fun q => hgj (q ▸ hyj)
        have hvyj' : v ≠ yj' := fun q => hgj (q ▸ hyj')
        simp only [if_neg hvyj, if_neg hvyj', Nat.zero_add]
        by_cases hvxi : v = xi
        · subst v
          have hvuj : xi ≠ u j := fun q => by have := (hgeom xi hxi.1).1; have := (hu_spec j).1; rw [q] at *; omega
          have hv0 : xi ≠ v₀ := fun q => hnv0 i (q ▸ hxi)
          have hnm : ¬ grp m xi := fun q => hmi (hgrp_disj m i xi q hxi)
          have hvum : xi ≠ u m := fun q => by have := (hgeom xi hxi.1).1; have := (hu_spec m).1; rw [q] at *; omega
          simp [hxy_ne, hvuj, hv0, hnm, hvum]; omega
        by_cases hvy : v = y
        · subst v
          have hnInt : ¬ Int y := fun q => (hInt_spec y q).2.1 rfl
          have hodd := hnotBan_odd y hy_nb
          simp [hvxi, hnInt, hy_ne_uj, hy_ne_v0, hy_not_grp, hy_ne_um]; omega
        simp only [if_neg hvxi, if_neg hvy, Nat.add_zero]
        by_cases hIntv : Int v
        · have hqi := hInt_in_Qi v hIntv
          have hnb := hInt_notBan v hIntv
          have hvuj : v ≠ u j := fun q => hij (hQ_disj i j v hqi (q ▸ ⟨0, .refl _⟩))
          have hv0 : v ≠ v₀ := fun q => hnb (Or.inr (Or.inl q))
          have hnm : ¬ grp m v := fun q => hmi (hQ_disj m i v (hgrp_in_Q m v q) hqi)
          have hvum : v ≠ u m := fun q => hmi (hQ_disj m i v (q ▸ ⟨0, .refl _⟩) hqi)
          have hodd := hnotBan_odd v hnb
          simp [hIntv, hvuj, hv0, hnm, hvum]; omega
        · simp only [if_neg hIntv, Nat.zero_add]
          by_cases hvuj : v = u j
          · subst v
            have hv0 : u j ≠ v₀ := (hv0u j).symm
            have hnm : ¬ grp m (u j) := fun q => by have := (hgeom (u j) q.1).1; have := (hu_spec j).1; omega
            have hvum : u j ≠ u m := fun q => hmj (hu_inj m j q.symm)
            have := (hu_spec j).2.1; simp [hv0, hnm, hvum]; omega
          by_cases hv0 : v = v₀
          · subst v; simp [hvuj, hnv0, hv0u]; omega
          simp only [if_neg hvuj, if_neg hv0, Nat.zero_add]
          by_cases hgm : grp m v
          · simp [hgm]
          by_cases hvum : v = u m
          · subst v; have := (hu_spec m).2.1; simp [hgm]; omega
          · simp [hgm, hvum]
    exact hfail2 (delivers_mono G hle_all (plus hwin1 hwin2))
  exact ⟨{
    L := L
    w := w
    u := u
    v₀ := v₀
    grp := grp
    w_inj := hw_inj
    u_inj := hu_inj
    w_spec := hw_spec
    u_spec := hu_spec
    v0_spec := ⟨hdv0, hBv0⟩
    even_iff := heven_iff
    grp_spec := fun i x hx => ⟨(hgeom x hx.1).1, hx.1, hgrp_odd i x hx,
      hu_eq_grp i x hx ▸ (hgeom x hx.1).2.1, hv0_all i x hx⟩
    grp_cover := hgrp_cover
    grp_disj := hgrp_disj
    grp_nonempty := hgrp_ne
    grp_split := hgrp_split
    grp_win_extra := hgrp_win_extra
    grp_win_extra_u := hgrp_win_extra_u
    Q_disj := hQ_disj
    Q_no_r := hQ_no_r
    Q_no_other_w := hQ_no_other_w
  }⟩
end Seven
#print axioms Seven.geom_of_hub
