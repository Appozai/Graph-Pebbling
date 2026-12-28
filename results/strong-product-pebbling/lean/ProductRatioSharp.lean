import SpanningProductBound
import DemandMetric

open GraphPebbling.Core GraphPebbling.PaperD Prepub.Demand

namespace Prepub.Product

set_option maxHeartbeats 2500000

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}

/-- Swap coordinates of a product board on `V × W` to `W × V`. -/
def swapBoard (C : Board (V × W)) : Board (W × V) := fun p => C (p.2, p.1)

omit [DecidableEq V] [DecidableEq W] in
theorem swapBoard_mass (G : Graph V) (H : Graph W) (C : Board (V × W)) :
    mass (Cart H G) (swapBoard C) = mass (Cart G H) C := by
  have haux : ∀ (lv : List V) (lw : List W),
      total (lw.flatMap (fun w => lv.map (fun v => (w, v)))) (swapBoard C) =
      total (lv.flatMap (fun v => lw.map (fun w => (v, w)))) C := by
    intro lv; induction lv with
    | nil =>
      intro lw
      have h0 : ∀ l : List W,
          total (l.flatMap (fun _ => ([] : List (W × V)))) (swapBoard C) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => simp [List.flatMap_cons, ih]
      simp [h0]
    | cons a rest ih =>
      intro lw
      rw [List.flatMap_cons, total_append, ← ih lw]
      have hmap_r : ∀ l : List W,
          total (l.map (fun w => (a, w))) C = total l (fun w => C (a, w)) := by
        intro l; induction l with
        | nil => rfl
        | cons w ws ihw => simp only [List.map_cons, total_cons, ihw]
      have hflat_cons : ∀ l : List W,
          total (l.flatMap (fun w => (a :: rest).map (fun v => (w, v)))) (swapBoard C) =
          total l (fun w => C (a, w)) +
          total (l.flatMap (fun w => rest.map (fun v => (w, v)))) (swapBoard C) := by
        intro l; induction l with
        | nil => simp
        | cons w ws ihw =>
          rw [List.flatMap_cons, total_append, ihw, List.flatMap_cons, total_append,
              List.map_cons, total_cons, total_cons]
          dsimp only [swapBoard]
          omega
      rw [hmap_r, hflat_cons]
  exact haux G.verts H.verts

omit [DecidableEq V] [DecidableEq W] in
theorem swapBoard_strong_mass (G : Graph V) (H : Graph W) (C : Board (V × W)) :
    mass (Strong H G) (swapBoard C) = mass (Strong G H) C :=
  swapBoard_mass G H C

omit [DecidableEq V] [DecidableEq W] in
theorem reach_cart_swap (G : Graph V) (H : Graph W) {C D : Board (V × W)}
    (hr : Reach (Cart G H) C D) : Reach (Cart H G) (swapBoard C) (swapBoard D) := by
  induction hr with
  | refl => exact .refl _
  | @tail X Y _ hstep ih =>
    rcases hstep with ⟨u, v, e, hge, hu, hv, hoth⟩
    have e' : (Cart H G).adj (u.2, u.1) (v.2, v.1) := by
      rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inl ⟨h1, h2⟩
    refine .tail ih ⟨(u.2, u.1), (v.2, v.1), e', hge, hu, hv, ?_⟩
    intro p hp1 hp2
    have h1 : (p.2, p.1) ≠ u := fun h => hp1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have h2 : (p.2, p.1) ≠ v := fun h => hp2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    exact hoth (p.2, p.1) h1 h2

omit [DecidableEq V] [DecidableEq W] in
theorem reach_strong_swap (G : Graph V) (H : Graph W) {C D : Board (V × W)}
    (hr : Reach (Strong G H) C D) : Reach (Strong H G) (swapBoard C) (swapBoard D) := by
  induction hr with
  | refl => exact .refl _
  | @tail X Y _ hstep ih =>
    rcases hstep with ⟨u, v, e, hge, hu, hv, hoth⟩
    have e' : (Strong H G).adj (u.2, u.1) (v.2, v.1) := by
      rcases e with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact .inl (.inr ⟨h1, h2⟩)
      · exact .inl (.inl ⟨h1, h2⟩)
      · exact .inr ⟨h2, h1⟩
    refine .tail ih ⟨(u.2, u.1), (v.2, v.1), e', hge, hu, hv, ?_⟩
    intro p hp1 hp2
    have h1 : (p.2, p.1) ≠ u := fun h => hp1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have h2 : (p.2, p.1) ≠ v := fun h => hp2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    exact hoth (p.2, p.1) h1 h2

theorem piRooted_cart_symm (hG : Connected G) (hH : Connected H) (r : V) (s : W) :
    piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 =
      piRooted (Cart H G) (Cart_connected hH hG) (s, r) 1 := by
  apply Nat.le_antisymm
  · apply piRooted_le_of_upper
    intro C hC
    have hm : piRooted (Cart H G) (Cart_connected hH hG) (s, r) 1 ≤ mass (Cart H G) (swapBoard C) := by
      rw [swapBoard_mass]; exact hC
    obtain ⟨E, rE, hEs⟩ := (piRooted_spec (Cart H G) (Cart_connected hH hG) (s, r) 1).1 (swapBoard C) hm
    have rback := reach_cart_swap H G rE
    have hinv : swapBoard (swapBoard C) = C := rfl
    rw [hinv] at rback
    exact ⟨swapBoard E, rback, hEs⟩
  · apply piRooted_le_of_upper
    intro C hC
    have hm : piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 ≤ mass (Cart G H) (swapBoard C) := by
      rw [swapBoard_mass]; exact hC
    obtain ⟨E, rE, hEs⟩ := (piRooted_spec (Cart G H) (Cart_connected hG hH) (r, s) 1).1 (swapBoard C) hm
    have rback := reach_cart_swap G H rE
    have hinv : swapBoard (swapBoard C) = C := rfl
    rw [hinv] at rback
    exact ⟨swapBoard E, rback, hEs⟩

theorem piRooted_strong_symm (hG : Connected G) (hH : Connected H) (r : V) (s : W) :
    piRooted (Strong G H) (sc hG hH) (r, s) 1 =
      piRooted (Strong H G) (sc hH hG) (s, r) 1 := by
  apply Nat.le_antisymm
  · apply piRooted_le_of_upper
    intro C hC
    have hm : piRooted (Strong H G) (sc hH hG) (s, r) 1 ≤ mass (Strong H G) (swapBoard C) := by
      rw [swapBoard_strong_mass]; exact hC
    obtain ⟨E, rE, hEs⟩ := (piRooted_spec (Strong H G) (sc hH hG) (s, r) 1).1 (swapBoard C) hm
    have rback := reach_strong_swap H G rE
    have hinv : swapBoard (swapBoard C) = C := rfl
    rw [hinv] at rback
    exact ⟨swapBoard E, rback, hEs⟩
  · apply piRooted_le_of_upper
    intro C hC
    have hm : piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤ mass (Strong G H) (swapBoard C) := by
      rw [swapBoard_strong_mass]; exact hC
    obtain ⟨E, rE, hEs⟩ := (piRooted_spec (Strong G H) (sc hG hH) (r, s) 1).1 (swapBoard C) hm
    have rback := reach_strong_swap G H rE
    have hinv : swapBoard (swapBoard C) = C := rfl
    rw [hinv] at rback
    exact ⟨swapBoard E, rback, hEs⟩

/-- Number of rich `G`-fibres (`mass(C_w) ≥ π(G, r)`). -/
noncomputable def richFibres (hG : Connected G) (H : Graph W) (r : V) (C : Board (V × W)) : Nat :=
  total H.verts (fun w => if piRooted G hG r 1 ≤ mass G (fibre C w) then 1 else 0)

/-- Sum of `oddCount` over poor `G`-fibres (`mass(C_w) < π(G, r)`). -/
noncomputable def poorOddFibres (hG : Connected G) (H : Graph W) (r : V) (C : Board (V × W)) : Nat :=
  total H.verts (fun w => if piRooted G hG r 1 ≤ mass G (fibre C w) then 0 else oddCount G (fibre C w))

/-- **Sharpened Rich/Poor Bipartite-Sweep Bound on `G □ H` (`2 ≤ |H|`):**
    On any losing board `C` at `(r, s)`, strictly sharpens `cartesian_bipartite_bound` by
    separating rich fibres (at most `+1` each) from poor fibres (at most `oddCount(C_w) ≤ |G|` each):
    `4 * |C| ≤ 4 p (q - 1) + 3 |H| (p - 1) + richFibres + poorOddFibres`,
    and hence `4 * |C| + richFibres * (|G| - 1) ≤ 4 p (q - 1) + 3 |H| (p - 1) + |G| * |H|`. -/
theorem cartesian_rich_poor_bound (hG : Connected G) (hH : Connected H) (hord : 2 ≤ H.order)
    {r : V} {s : W} {C : Board (V × W)} (fail : ¬ Solves (Cart G H) C (r, s)) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * mass (Cart G H) C ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + richFibres hG H r C + poorOddFibres hG H r C ∧
    4 * mass (Cart G H) C + richFibres hG H r C * (G.order - 1) ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + G.order * H.order := by
  dsimp only
  let p := piRooted G hG r 1
  let q := piRooted H hH s 1
  have hp_ord : G.order ≤ p := piRooted_ge_order G hG r
  have hg_pos : 1 ≤ G.order := List.length_pos_of_mem (G.complete r)
  have hp_pos : 0 < p := by omega
  obtain ⟨col, mate, hbip⟩ := bfs_bipartition hH hord
  let M : W → Nat := fun w => mass G (fibre C w)
  let a : W → Nat := fun w => M w / p
  let rem : W → Nat := fun w => M w % p
  let f : W → Nat := fun w => if 0 < a w then rem w / 2 else pairSum G (fibre C w)
  have hf_cap : ∀ w, f w ≤ pairSum G (fibre C w) := by
    intro w; dsimp only [f]; split
    · next hpos =>
      have hdiv := Nat.div_add_mod (M w) p
      have hmo := mass_eq_two_pairSum_add_odd G (fibre C w)
      have hodd : oddCount G (fibre C w) ≤ G.order := List.length_filter_le _ _
      have hpa : p ≤ p * a w := Nat.le_mul_of_pos_right p hpos
      change p * a w + rem w = M w at hdiv
      change M w = 2 * pairSum G (fibre C w) + oddCount G (fibre C w) at hmo
      omega
    · exact Nat.le_refl _
  have hf_rem : ∀ w, 2 * f w ≤ rem w := by
    intro w; dsimp only [f]; split
    · omega
    · next hz =>
      have ha0 : a w = 0 := by omega
      have hdiv := Nat.div_add_mod (M w) p
      have hmo := mass_eq_two_pairSum_add_odd G (fibre C w)
      change p * a w + rem w = M w at hdiv
      change M w = 2 * pairSum G (fibre C w) + oddCount G (fibre C w) at hmo
      rw [ha0, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
  have sweep_side : ∀ b : Bool,
      let L := H.verts.filter (fun w => col w == b)
      let R := H.verts.filter (fun w => !(col w == b))
      p * total H.verts a + total R rem + total L f ≤ p * (q - 1) + R.length * (p - 1) := by
    intro b; dsimp only
    let L := H.verts.filter (fun w => col w == b)
    let R := H.verts.filter (fun w => !(col w == b))
    have hL_nd : L.Nodup := nodup_filter _ H.nodup
    have hR_nd : R.Nodup := nodup_filter _ H.nodup
    have hdisj : ∀ u ∈ L, mate u ∉ L := by
      intro u hu hm
      have h1 : (col u == b) = true := (List.mem_filter.mp hu).2
      have h2 : (col (mate u) == b) = true := (List.mem_filter.mp hm).2
      have hne := (hbip u).2
      cases hc1 : col u <;> cases hc2 : col (mate u) <;> cases b <;> simp_all
    have hmap : ∀ u ∈ L, mate u ∈ R := by
      intro u hu
      have h1 : (col u == b) = true := (List.mem_filter.mp hu).2
      have hne := (hbip u).2
      rw [List.mem_filter]; refine ⟨H.complete (mate u), ?_⟩
      cases hc1 : col u <;> cases hc2 : col (mate u) <;> cases b <;> simp_all
    obtain ⟨C', rC', hsrc, hdst⟩ := push_pairs_list G H mate f L hL_nd
      (fun u _ => (hbip u).1) hdisj C (fun u _ => hf_cap u)
    have fail' : ¬ Solves (Cart G H) C' (r, s) := fun ⟨E, rE, hE⟩ =>
      fail ⟨E, reach_trans rC' rE, hE⟩
    have hlt := fibre_quotient_lt hG hH fail'
    have hle_q : total H.verts (fun w => mass G (fibre C' w) / p) ≤ q - 1 := by
      change total H.verts (fun w => mass G (fibre C' w) / p) < q at hlt; omega
    have hsplit_a := total_filter_split H.verts (fun w => col w == b) a
    have hsplit_q := total_filter_split H.verts (fun w => col w == b)
      (fun w => mass G (fibre C' w) / p)
    have hL_ge : total L a ≤ total L (fun w => mass G (fibre C' w) / p) := by
      apply total_le_total; intro u hu
      have hmu := hsrc u hu
      have hdiv := Nat.div_add_mod (M u) p
      have hfr := hf_rem u
      change p * a u + rem u = mass G (fibre C u) at hdiv
      have hge : p * a u ≤ mass G (fibre C' u) := by omega
      have := Nat.div_le_div_right (c := p) hge
      rwa [Nat.mul_div_cancel_left (a u) hp_pos] at this
    have hR_ge : p * total R a + total R rem + total L f ≤
        p * total R (fun w => mass G (fibre C' w) / p) + R.length * (p - 1) := by
      have hsum_inc := total_fiber_sum L R hR_nd mate f hmap
      rw [← hsum_inc, ← total_scale_left, ← total_scale_left, ← total_const R (p - 1),
          ← total_add, ← total_add, ← total_add]
      apply total_le_total; intro v hv
      have hv_notL : v ∉ L := by
        intro hmem; have h1 := (List.mem_filter.mp hv).2; have h2 := (List.mem_filter.mp hmem).2; simp_all
      have hmv := hdst v hv_notL
      have hdiv1 := Nat.div_add_mod (M v) p
      have hdiv2 := Nat.div_add_mod (mass G (fibre C' v)) p
      have hmod2 := Nat.mod_lt (mass G (fibre C' v)) hp_pos
      change p * a v + rem v = mass G (fibre C v) at hdiv1
      omega
    have hmul := Nat.mul_le_mul_left p hle_q
    change p * total H.verts (fun w => mass G (fibre C' w) / p) ≤ p * (q - 1) at hmul
    rw [hsplit_q, Nat.mul_add] at hmul
    have hL_mul := Nat.mul_le_mul_left p hL_ge
    change p * total (H.verts.filter (fun w => col w == b)) a ≤
        p * total (H.verts.filter (fun w => col w == b)) (fun w => mass G (fibre C' w) / p) at hL_mul
    change p * total (H.verts.filter (fun w => !(col w == b))) a +
        total (H.verts.filter (fun w => !(col w == b))) rem +
        total (H.verts.filter (fun w => col w == b)) f ≤
        p * total (H.verts.filter (fun w => !(col w == b))) (fun w => mass G (fibre C' w) / p) +
        (H.verts.filter (fun w => !(col w == b))).length * (p - 1) at hR_ge
    rw [hsplit_a, Nat.mul_add]
    omega
  have sT := sweep_side true
  have sF := sweep_side false
  dsimp only at sT sF
  have hcomp_rem : total (H.verts.filter (fun w => !(col w == true))) rem +
      total (H.verts.filter (fun w => !(col w == false))) rem = total H.verts rem := by
    have h1 := total_filter_split H.verts (fun w => col w == true) rem
    have h2 : H.verts.filter (fun w => !(col w == false)) = H.verts.filter (fun w => col w == true) := by
      congr 1; funext w; cases col w <;> rfl
    rw [h2]; omega
  have hcomp_f : total (H.verts.filter (fun w => col w == true)) f +
      total (H.verts.filter (fun w => col w == false)) f = total H.verts f := by
    have h1 := total_filter_split H.verts (fun w => col w == true) f
    have h2 : H.verts.filter (fun w => col w == false) = H.verts.filter (fun w => !(col w == true)) := by
      congr 1; funext w; cases col w <;> rfl
    rw [h2]; omega
  have hcomp_len : (H.verts.filter (fun w => !(col w == true))).length +
      (H.verts.filter (fun w => !(col w == false))).length = H.order := by
    have h1 := total_filter_split H.verts (fun w => col w == true) (fun _ => 1)
    have h2 : H.verts.filter (fun w => !(col w == false)) = H.verts.filter (fun w => col w == true) := by
      congr 1; funext w; cases col w <;> rfl
    rw [total_const, total_const, total_const, Nat.mul_one, Nat.mul_one, Nat.mul_one] at h1
    rw [h2]; unfold Graph.order; omega
  have hboth : 2 * (p * total H.verts a) + total H.verts rem + total H.verts f ≤
      2 * (p * (q - 1)) + H.order * (p - 1) := by
    have hadd := Nat.add_le_add sT sF
    have hlen_mul : (H.verts.filter (fun w => !(col w == true))).length * (p - 1) +
        (H.verts.filter (fun w => !(col w == false))).length * (p - 1) = H.order * (p - 1) := by
      rw [← Nat.add_mul, hcomp_len]
    omega
  have hrem_sharp : total H.verts rem ≤
      2 * total H.verts f + richFibres hG H r C + poorOddFibres hG H r C := by
    unfold richFibres poorOddFibres
    rw [← total_scale_left, ← total_add, ← total_add]
    apply total_le_total; intro w _
    by_cases hrich : p ≤ M w
    · have ha_pos : 0 < a w := Nat.div_pos hrich hp_pos
      have hrich' : piRooted G hG r 1 ≤ mass G (fibre C w) := hrich
      simp only [f, ha_pos, hrich', ↓reduceIte]
      omega
    · have ha0 : a w = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hrich)
      have ha_not : ¬ (0 < a w) := by omega
      have hrich' : ¬ (piRooted G hG r 1 ≤ mass G (fibre C w)) := hrich
      have hdiv := Nat.div_add_mod (M w) p
      have hmo := mass_eq_two_pairSum_add_odd G (fibre C w)
      change p * a w + rem w = M w at hdiv
      change M w = 2 * pairSum G (fibre C w) + oddCount G (fibre C w) at hmo
      rw [ha0, Nat.mul_zero, Nat.zero_add] at hdiv
      simp only [f, ha_not, hrich', ↓reduceIte]
      omega
  have hmass_eq : mass (Cart G H) C = p * total H.verts a + total H.verts rem := by
    rw [mass_cart_eq_sum_fibres, ← total_scale_left, ← total_add]
    apply total_congr; intro w _
    exact (Nat.div_add_mod (M w) p).symm
  have hrem_hi : total H.verts rem ≤ H.order * (p - 1) := by
    unfold Graph.order
    rw [← total_const H.verts (p - 1)]
    apply total_le_total; intro w _
    have := Nat.mod_lt (M w) hp_pos
    change M w % p ≤ p - 1; omega
  have h1 : 4 * mass (Cart G H) C ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + richFibres hG H r C + poorOddFibres hG H r C := by
    have ha1 : 4 * (p * (q - 1)) = 4 * p * (q - 1) := (Nat.mul_assoc 4 p (q - 1)).symm
    have ha2 : 3 * (H.order * (p - 1)) = 3 * H.order * (p - 1) :=
      (Nat.mul_assoc 3 H.order (p - 1)).symm
    omega
  have hrich_poor_sum :
      richFibres hG H r C + poorOddFibres hG H r C + richFibres hG H r C * (G.order - 1) ≤
      G.order * H.order := by
    have hmul_eq : richFibres hG H r C + richFibres hG H r C * (G.order - 1) =
        G.order * richFibres hG H r C := by
      have hg : G.order = (G.order - 1) + 1 := by omega
      rw [Nat.mul_comm G.order]
      conv => rhs; rw [hg, Nat.mul_succ]
      omega
    have hgh : G.order * H.order = total H.verts (fun _ => G.order) := by
      unfold Graph.order; rw [total_const, Nat.mul_comm]
    have hsum : G.order * richFibres hG H r C + poorOddFibres hG H r C ≤ G.order * H.order := by
      rw [hgh]
      unfold richFibres poorOddFibres
      rw [← total_scale_left, ← total_add]
      apply total_le_total; intro w _
      by_cases hrich : piRooted G hG r 1 ≤ mass G (fibre C w)
      · simp [hrich]
      · simp only [hrich, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
        exact List.length_filter_le _ _
    omega
  dsimp only [p, q] at h1
  exact ⟨h1, by omega⟩

/-- Same sharpened rich/poor bound for the strong product `G ⊠ H`. -/
theorem strong_rich_poor_bound (hG : Connected G) (hH : Connected H) (hord : 2 ≤ H.order)
    {r : V} {s : W} {C : Board (V × W)} (fail : ¬ Solves (Strong G H) C (r, s)) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * mass (Strong G H) C ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + richFibres hG H r C + poorOddFibres hG H r C ∧
    4 * mass (Strong G H) C + richFibres hG H r C * (G.order - 1) ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + G.order * H.order := by
  have failC : ¬ Solves (Cart G H) C (r, s) := fun ⟨E, rE, hE⟩ =>
    fail ⟨E, reach_cart_to_strong G H rE, hE⟩
  exact cartesian_rich_poor_bound hG hH hord failC

/-- **Symmetric Order-to-Price Cartesian Bound (all connected `G, H`, `2 ≤ |G|, 2 ≤ |H|`):** -/
theorem cartesian_order_ratio_bound (hG : Connected G) (hH : Connected H)
    (hg2 : 2 ≤ G.order) (hh2 : 2 ≤ H.order) (r : V) (s : W) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + G.order * H.order + 4 ∧
    4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 ≤
      4 * q * (p - 1) + 3 * G.order * (q - 1) + G.order * H.order + 4 := by
  dsimp only
  have one_dir : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] {GA : Graph A} {GB : Graph B}
      (hA : Connected GA) (hB : Connected GB) (_ : 2 ≤ GB.order) (ra : A) (rb : B),
      4 * piRooted (Cart GA GB) (Cart_connected hA hB) (ra, rb) 1 ≤
        4 * piRooted GA hA ra 1 * (piRooted GB hB rb 1 - 1) +
        3 * GB.order * (piRooted GA hA ra 1 - 1) + GA.order * GB.order + 4 := by
    intro A B _ _ GA GB hA hB hB2 ra rb
    let N := (4 * piRooted GA hA ra 1 * (piRooted GB hB rb 1 - 1) +
      3 * GB.order * (piRooted GA hA ra 1 - 1) + GA.order * GB.order) / 4 + 1
    have hle : piRooted (Cart GA GB) (Cart_connected hA hB) (ra, rb) 1 ≤ N := by
      apply piRooted_le_of_upper
      intro C hC
      apply Classical.byContradiction; intro fail
      have hbd := (cartesian_rich_poor_bound hA hB hB2 fail).2
      dsimp only [N] at hC
      omega
    dsimp only [N] at hle
    omega
  refine ⟨one_dir hG hH hh2 r s, ?_⟩
  rw [piRooted_cart_symm hG hH r s]
  have h2 := one_dir hH hG hg2 s r
  rw [Nat.mul_comm H.order G.order] at h2
  exact h2

/-- **Symmetric Order-to-Price Strong-Product Bound:** -/
theorem strong_order_ratio_bound (hG : Connected G) (hH : Connected H)
    (hg2 : 2 ≤ G.order) (hh2 : 2 ≤ H.order) (r : V) (s : W) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + G.order * H.order + 4 ∧
    4 * piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      4 * q * (p - 1) + 3 * G.order * (q - 1) + G.order * H.order + 4 := by
  dsimp only
  have hsc : piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 := by
    apply piRooted_le_of_upper
    intro C hC
    obtain ⟨E, rE, hE⟩ := (piRooted_spec (Cart G H) (Cart_connected hG hH) (r, s) 1).1 C hC
    exact ⟨E, reach_cart_to_strong G H rE, hE⟩
  have hbd := cartesian_order_ratio_bound hG hH hg2 hh2 r s
  dsimp only at hbd
  omega

/-- **Universal Sub-2 Ratio Theorem Outside Near-Class-0 (`G □ H`, all connected `G, H`):**
    Whenever EITHER `a * |G| ≤ b * π(G, r)` OR `a * |H| ≤ b * π(H, s)` (`0 < a`),
    `a * π(G □ H, (r, s)) < (a + b) * π(G, r) * π(H, s)` strictly!
    In particular, `2 * |G| ≤ π(G, r) ∨ 2 * |H| ≤ π(H, s)` implies `2 * π(G □ H, (r, s)) < 3 * p * q`. -/
theorem cartesian_ratio_of_order_gap (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    {a b : Nat} (ha : 0 < a)
    (gap : a * G.order ≤ b * piRooted G hG r 1 ∨ a * H.order ≤ b * piRooted H hH s 1) :
    a * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 <
      (a + b) * (piRooted G hG r 1 * piRooted H hH s 1) := by
  let p := piRooted G hG r 1
  let q := piRooted H hH s 1
  have hg1 : 1 ≤ G.order := List.length_pos_of_mem (G.complete r)
  have hh1 : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
  have hp_ord : G.order ≤ p := piRooted_ge_order G hG r
  have hq_ord : H.order ≤ q := piRooted_ge_order H hH s
  have hb_pos : 0 < b := by
    rcases gap with h1 | h2
    · have : 0 < a * G.order := Nat.mul_pos ha hg1
      by_cases hb0 : b = 0
      · subst hb0; simp at h1; omega
      · omega
    · have : 0 < a * H.order := Nat.mul_pos ha hh1
      by_cases hb0 : b = 0
      · subst hb0; simp at h2; omega
      · omega
  -- Helper for `|H| = 1`: `piRooted (Cart G H) (r, s) 1 ≤ p`.
  have hsingleton : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] {GA : Graph A} {GB : Graph B}
      (hA : Connected GA) (hB : Connected GB) (ra : A) (rb : B), GB.order = 1 →
      piRooted (Cart GA GB) (Cart_connected hA hB) (ra, rb) 1 ≤ piRooted GA hA ra 1 := by
    intro A B _ _ GA GB hA hB ra rb h1
    apply piRooted_le_of_upper; intro C hC
    have hall : ∀ w : B, w = rb := by
      intro w
      have hw := GB.complete w
      have hrb := GB.complete rb
      match hl : GB.verts with
      | [] => rw [hl] at hrb; simp at hrb
      | [x] =>
        rw [hl] at hw hrb
        have hx1 := List.mem_singleton.mp hw
        have hx2 := List.mem_singleton.mp hrb
        exact hx1.trans hx2.symm
      | _ :: _ :: _ => unfold Graph.order at h1; rw [hl] at h1; simp at h1
    have hmf : mass GA (fibre C rb) = mass (Cart GA GB) C := by
      rw [mass_cart_eq_sum_fibres]
      match hl : GB.verts with
      | [] => have := GB.complete rb; rw [hl] at this; simp at this
      | [x] =>
        have hx : x = rb := hall x
        subst hx; simp [total_cons]
      | _ :: _ :: _ => unfold Graph.order at h1; rw [hl] at h1; simp at h1
    obtain ⟨E, rE, hE⟩ := (piRooted_spec GA hA ra 1).1 (fibre C rb) (by omega)
    obtain ⟨F, rF, hFr, _⟩ := reach_lift_fibre GA GB rb rE C rfl
    exact ⟨F, rF, by change 1 ≤ fibre F rb ra; rw [hFr]; exact hE⟩
  by_cases hh_one : H.order = 1
  · have hle := hsingleton hG hH r s hh_one
    have hq1 : 1 ≤ q := by omega
    have hp1 : 1 ≤ p := by omega
    have h1 : a * p < (a + b) * p := by
      rw [Nat.add_mul]
      have : 0 < b * p := Nat.mul_pos hb_pos hp1
      omega
    have h2 : (a + b) * p ≤ (a + b) * (p * q) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right p hq1)
    have h3 : a * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 ≤ a * p :=
      Nat.mul_le_mul_left a hle
    dsimp only [p, q] at h1 h2 h3
    omega
  by_cases hg_one : G.order = 1
  · rw [piRooted_cart_symm hG hH r s]
    have hle := hsingleton hH hG s r hg_one
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have h1 : a * q < (a + b) * q := by
      rw [Nat.add_mul]
      have : 0 < b * q := Nat.mul_pos hb_pos hq1
      omega
    have h2 : (a + b) * q ≤ (a + b) * (p * q) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left q hp1)
    have h3 : a * piRooted (Cart H G) (Cart_connected hH hG) (s, r) 1 ≤ a * q :=
      Nat.mul_le_mul_left a hle
    dsimp only [p, q] at h1 h2 h3
    omega
  have hg2 : 2 ≤ G.order := by omega
  have hh2 : 2 ≤ H.order := by omega
  have hbd := cartesian_order_ratio_bound hG hH hg2 hh2 r s
  dsimp only at hbd
  rcases gap with hgapG | hgapH
  · -- Use the second orientation (bound in terms of `G.order * q`)!
    have h2 := hbd.2
    have hgh_le : G.order * H.order ≤ G.order * q := Nat.mul_le_mul_left G.order hq_ord
    have h4pi : 4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 + 4 * q + 3 * G.order ≤
        4 * (p * q) + 4 * (G.order * q) + 4 := by
      have hqp : 4 * q * (p - 1) + 4 * q = 4 * (p * q) := by
        have hp1 : p = (p - 1) + 1 := by omega
        rw [Nat.mul_comm p q]
        conv => rhs; rw [hp1, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
      have h3g : 3 * G.order * (q - 1) + 3 * G.order = 3 * (G.order * q) := by
        have hq1 : q = (q - 1) + 1 := by omega
        conv => rhs; rw [hq1, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
      dsimp only [p, q] at hqp h3g hgh_le ⊢
      omega
    have hstrict : 4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 <
        4 * (p * q) + 4 * (G.order * q) := by omega
    have hmul_a : a * (4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1) <
        a * (4 * (p * q) + 4 * (G.order * q)) := Nat.mul_lt_mul_of_pos_left hstrict ha
    have hgap_q : a * (G.order * q) ≤ b * (p * q) := by
      have := Nat.mul_le_mul_right q hgapG
      rwa [Nat.mul_assoc, Nat.mul_assoc] at this
    have hrhs : a * (4 * (p * q) + 4 * (G.order * q)) ≤ 4 * ((a + b) * (p * q)) := by
      rw [Nat.mul_add, ← Nat.mul_assoc a 4, Nat.mul_comm a 4, Nat.mul_assoc 4 a,
          ← Nat.mul_assoc a 4, Nat.mul_comm a 4, Nat.mul_assoc 4 a, Nat.add_mul, Nat.mul_add]
      have := Nat.mul_le_mul_left 4 hgap_q
      omega
    have hlhs : a * (4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1) =
        4 * (a * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a 4, Nat.mul_assoc]
    dsimp only [p, q] at hmul_a hrhs
    omega
  · -- Use the first orientation (bound in terms of `p * H.order`)!
    have h1 := hbd.1
    have hgh_le : G.order * H.order ≤ p * H.order := Nat.mul_le_mul_right H.order hp_ord
    have h4pi : 4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 + 4 * p + 3 * H.order ≤
        4 * (p * q) + 4 * (p * H.order) + 4 := by
      have hpq : 4 * p * (q - 1) + 4 * p = 4 * (p * q) := by
        have hq1 : q = (q - 1) + 1 := by omega
        conv => rhs; rw [hq1, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
      have h3h : 3 * H.order * (p - 1) + 3 * H.order = 3 * (p * H.order) := by
        have hp1 : p = (p - 1) + 1 := by omega
        rw [Nat.mul_comm p H.order]
        conv => rhs; rw [hp1, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc]
      dsimp only [p, q] at hpq h3h hgh_le ⊢
      omega
    have hstrict : 4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 <
        4 * (p * q) + 4 * (p * H.order) := by omega
    have hmul_a : a * (4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1) <
        a * (4 * (p * q) + 4 * (p * H.order)) := Nat.mul_lt_mul_of_pos_left hstrict ha
    have hgap_p : a * (p * H.order) ≤ b * (p * q) := by
      have := Nat.mul_le_mul_left p hgapH
      calc a * (p * H.order) = p * (a * H.order) := by rw [← Nat.mul_assoc, Nat.mul_comm a p, Nat.mul_assoc]
        _ ≤ p * (b * q) := this
        _ = b * (p * q) := by rw [← Nat.mul_assoc, Nat.mul_comm p b, Nat.mul_assoc]
    have hrhs : a * (4 * (p * q) + 4 * (p * H.order)) ≤ 4 * ((a + b) * (p * q)) := by
      rw [Nat.mul_add, ← Nat.mul_assoc a 4, Nat.mul_comm a 4, Nat.mul_assoc 4 a,
          ← Nat.mul_assoc a 4, Nat.mul_comm a 4, Nat.mul_assoc 4 a, Nat.add_mul, Nat.mul_add]
      have := Nat.mul_le_mul_left 4 hgap_p
      omega
    have hlhs : a * (4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1) =
        4 * (a * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a 4, Nat.mul_assoc]
    dsimp only [p, q] at hmul_a hrhs
    omega

/-- **Universal Sub-2 Ratio Theorem Outside Near-Class-0 (`G ⊠ H`):** -/
theorem strong_ratio_of_order_gap (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    {a b : Nat} (ha : 0 < a)
    (gap : a * G.order ≤ b * piRooted G hG r 1 ∨ a * H.order ≤ b * piRooted H hH s 1) :
    a * piRooted (Strong G H) (sc hG hH) (r, s) 1 <
      (a + b) * (piRooted G hG r 1 * piRooted H hH s 1) := by
  have hsc : piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 := by
    apply piRooted_le_of_upper; intro C hC
    obtain ⟨E, rE, hE⟩ := (piRooted_spec (Cart G H) (Cart_connected hG hH) (r, s) 1).1 C hC
    exact ⟨E, reach_cart_to_strong G H rE, hE⟩
  have h1 := cartesian_ratio_of_order_gap hG hH r s ha gap
  have h2 := Nat.mul_le_mul_left a hsc
  omega

/-- **Double-Orientation Corner-Concentration Theorem:**
    On ANY losing board `C` for `(r, s)` in `G □ H` (`2 ≤ |G|, 2 ≤ |H|`), both `richFibres`
    orientations simultaneously satisfy the sharpened rich/poor inequality. -/
theorem cartesian_corner_concentration (hG : Connected G) (hH : Connected H)
    (hg2 : 2 ≤ G.order) (hh2 : 2 ≤ H.order) {r : V} {s : W} {C : Board (V × W)}
    (fail : ¬ Solves (Cart G H) C (r, s)) :
    let p := piRooted G hG r 1
    let q := piRooted H hH s 1
    4 * mass (Cart G H) C + richFibres hG H r C * (G.order - 1) ≤
      4 * p * (q - 1) + 3 * H.order * (p - 1) + G.order * H.order ∧
    4 * mass (Cart G H) C + richFibres hH G s (swapBoard C) * (H.order - 1) ≤
      4 * q * (p - 1) + 3 * G.order * (q - 1) + G.order * H.order := by
  dsimp only
  have failS : ¬ Solves (Cart H G) (swapBoard C) (s, r) := by
    rintro ⟨E, rE, hE⟩
    exact fail ⟨swapBoard E, reach_cart_swap H G rE, hE⟩
  have h1 := (cartesian_rich_poor_bound hG hH hh2 fail).2
  have h2 := (cartesian_rich_poor_bound hH hG hg2 failS).2
  rw [swapBoard_mass, Nat.mul_comm H.order G.order] at h2
  exact ⟨h1, h2⟩

/-- **Generic Affine-Stack Fibre Lifting Theorem (both `G □ H` and `G ⊠ H`):**
    If `π_{k+1}(G, r) ≤ A + B * k` for all `k` (`1 ≤ A`, `1 ≤ B`), then for EVERY
    connected partner `H`:
    `π(G □ H, (r, s)) ≤ |H| * (A - 1) + B * (π(H, s) - 1) + 1`, and same for `G ⊠ H`. -/
theorem affine_stack_product_bound (hG : Connected G) (hH : Connected H) (r : V) (s : W)
    {A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (aff : ∀ k, piRooted G hG r (k + 1) ≤ A + B * k) :
    piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 ≤
      H.order * (A - 1) + B * (piRooted H hH s 1 - 1) + 1 ∧
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      H.order * (A - 1) + B * (piRooted H hH s 1 - 1) + 1 := by
  have hcart : piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 ≤
      H.order * (A - 1) + B * (piRooted H hH s 1 - 1) + 1 := by
    apply piRooted_le_of_upper; intro C hC
    apply Classical.byContradiction; intro fail
    let Y : Board W := fun w =>
      if mass G (fibre C w) < A then 0 else (mass G (fibre C w) - A) / B + 1
    have hd : ∀ w, Delivers G (fibre C w) r (Y w) := by
      intro w; dsimp only [Y]
      split
      · exact ⟨fibre C w, .refl _, Nat.zero_le _⟩
      · next hge =>
        apply (piRooted_spec G hG r _).1
        have ha := aff ((mass G (fibre C w) - A) / B)
        have hd_le := Nat.mul_div_le (mass G (fibre C w) - A) B
        omega
    obtain ⟨D, rD, hDY⟩ := lift_all_fibres G H r hd
    have hY_lt : mass H Y < piRooted H hH s 1 := by
      apply Nat.lt_of_not_ge; intro hge
      obtain ⟨E, rE, hEs⟩ := (piRooted_spec H hH s 1).1 Y hge
      obtain ⟨F, rF, hFE⟩ := reach_lift_right G H r rE D hDY
      exact fail ⟨F, reach_trans rD rF, Nat.le_trans hEs (hFE s)⟩
    have hmass_le : mass (Cart G H) C ≤ H.order * (A - 1) + B * mass H Y := by
      rw [mass_cart_eq_sum_fibres]
      unfold mass Graph.order
      rw [← total_const H.verts (A - 1), ← total_scale_left, ← total_add]
      apply total_le_total; intro w _
      change mass G (fibre C w) ≤ A - 1 + B * Y w
      dsimp only [Y]
      split
      · omega
      · next hge =>
        have hdiv := Nat.div_add_mod (mass G (fibre C w) - A) B
        have hmod := Nat.mod_lt (mass G (fibre C w) - A) hB
        rw [Nat.mul_succ]
        omega
    have hY_mul : B * mass H Y ≤ B * (piRooted H hH s 1 - 1) :=
      Nat.mul_le_mul_left B (by omega)
    omega
  refine ⟨hcart, ?_⟩
  apply piRooted_le_of_upper; intro C hC
  have hC' : piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 ≤ mass (Cart G H) C := by
    change H.order * (A - 1) + B * (piRooted H hH s 1 - 1) + 1 ≤ mass (Cart G H) C at hC
    omega
  obtain ⟨E, rE, hE⟩ := (piRooted_spec (Cart G H) (Cart_connected hG hH) (r, s) 1).1 C hC'
  exact ⟨E, reach_cart_to_strong G H rE, hE⟩

/-- Helper: injective map from a `Nodup` list `L` into a `Nodup` list `R` implies `L.length ≤ R.length`. -/
private theorem nodup_inj_length_le {α β : Type} [DecidableEq β]
    {L : List α} {R : List β} (hL : L.Nodup) (f : α → β)
    (hmem : ∀ x ∈ L, f x ∈ R) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    L.length ≤ R.length := by
  have hsub : ∀ l : List α, l.Nodup → (∀ x ∈ l, f x ∈ R) →
      (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
    intro l; induction l with
    | nil => intro _ _ _; exact .nil
    | cons a tl ih =>
      intro hnd hm hi
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun x hx => hm x (.tail _ hx))
        (fun x hx y hy e => hi x (.tail _ hx) y (.tail _ hy) e)⟩
      intro hmem'
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem'
      have := hi a (.head _) y (.tail _ hy) heq.symm
      exact hnd.1 (this ▸ hy)
  have hnd_map := hsub L hL hmem hinj
  -- Every element of `L.map f` lies in `R`, and `L.map f` is nodup.
  have hlen : ∀ (A B : List β), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A; induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro B hnd hinc
      rw [List.nodup_cons] at hnd
      have hxB : x ∈ B := hinc x (.head _)
      let B' := B.filter (fun y => decide (y ≠ x))
      have hxs : ∀ y ∈ xs, y ∈ B' := by
        intro y hy
        rw [List.mem_filter]
        exact ⟨hinc y (.tail _ hy), decide_eq_true (fun h => hnd.1 (h ▸ hy))⟩
      have hB'_lt : B'.length < B.length := by
        have hlt : ∀ l : List β, x ∈ l → (l.filter (fun y => decide (y ≠ x))).length < l.length := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons z zs ihz =>
            intro hz
            rw [List.filter_cons]
            rcases List.mem_cons.mp hz with rfl | hz'
            · have hf : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
              rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have := List.length_filter_le (fun y => decide (y ≠ x)) zs
              omega
            · by_cases hzx : z = x
              · subst hzx
                have hf : decide (z ≠ z) = false := decide_eq_false (fun h => h rfl)
                rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                have := List.length_filter_le (fun y => decide (y ≠ z)) zs
                omega
              · have ht : decide (z ≠ x) = true := decide_eq_true hzx
                rw [ht]; simp only [↓reduceIte, List.length_cons]
                have := ihz hz'; omega
        exact hlt B hxB
      have hrec := ih B' hnd.2 hxs
      simp only [List.length_cons]
      omega
  have := hlen (L.map f) R hnd_map (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hmem x hx)
  rwa [List.length_map] at this

/-- **Eccentricity-2 Cost-4 Solution Theorem (arbitrary connected `G` with `ecc(r) ≤ 2`):**
    If `∀ v, d hG r v ≤ 2` and `2 * mass G B > 3 * (G.order - 1)`, then `B` contains a
    subboard `S ≤ B` of mass at most `4` solving `r`. -/
theorem ecc_two_cheap_four (hG : Connected G) {r : V} (ecc : ∀ v, d hG r v ≤ 2)
    {B : Board V} (big : 3 * (G.order - 1) < 2 * mass G B) :
    ∃ S : Board V, leBoard S B ∧ mass G S ≤ 4 ∧ Solves G S r := by
  apply Classical.byContradiction; intro no4
  have hBr : B r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    apply no4
    refine ⟨single r 1, fun v => by by_cases e : v = r <;> simp [single, e] <;> omega,
      by rw [mass_single]; omega, ⟨single r 1, .refl _, by simp [single]⟩⟩
  have hL1_cap : ∀ u, d hG r u = 1 → B u ≤ 1 := by
    intro u hu
    apply Nat.le_of_not_gt; intro h2
    apply no4
    have hadj : G.adj u r := by
      have hw := (metric hG r u).1; rw [hu] at hw
      cases hw with
      | step e h0 => cases h0; exact G.symm e
    refine ⟨single u 2, fun v => by by_cases e : v = u <;> simp [single, e] <;> omega,
      by rw [mass_single]; omega,
      delivers_of_walkLen G (.step hadj (.refl _)) (k := 1) (by simp [single])⟩
  have hL2_cap : ∀ x, d hG r x = 2 → B x ≤ 3 := by
    intro x hx
    apply Nat.le_of_not_gt; intro h4
    apply no4
    refine ⟨single x 4, fun v => by by_cases e : v = x <;> simp [single, e] <;> omega,
      by rw [mass_single]; omega,
      delivers_of_walkLen G (walkLen_symm (metric hG r x).1) (k := 1) (by simp [single, hx])⟩
  have hpar_ex : ∀ x, d hG r x = 2 → ∃ u, G.adj x u ∧ G.adj u r ∧ d hG r u = 1 := by
    intro x hx
    have hw := (metric hG r x).1; rw [hx] at hw
    cases hw with
    | @step _ u _ _ e1 h1 =>
      cases h1 with
      | @step _ _ _ _ e2 h0 =>
        cases h0
        have hu1 : d hG r u = 1 := by
          apply Nat.le_antisymm ((metric hG r u).2 1 (.step e1 (.refl _)))
          apply Nat.pos_of_ne_zero; intro h0'
          have hw0 := (metric hG r u).1; rw [h0'] at hw0; cases hw0
          exact G.irrefl _ e1
        exact ⟨u, G.symm e2, G.symm e1, hu1⟩
  let I1 : Board V := fun v => if d hG r v = 1 then 1 else 0
  let I2 : Board V := fun v => if d hG r v = 2 then 1 else 0
  let IQ : Board V := fun v => if d hG r v = 2 ∧ 2 ≤ B v then 1 else 0
  let IE1 : Board V := fun v => if d hG r v = 1 ∧ B v = 0 then 1 else 0
  -- Choose a parent `par x` for each `x` with `d(r, x) = 2`.
  let par : V → V := fun x =>
    if h2 : d hG r x = 2 then Classical.choose (hpar_ex x h2) else r
  have hpar_spec : ∀ x, d hG r x = 2 → G.adj x (par x) ∧ G.adj (par x) r ∧ d hG r (par x) = 1 := by
    intro x hx; simp only [par, hx, ↓reduceDIte]; exact Classical.choose_spec (hpar_ex x hx)
  have hpar_empty : ∀ x, d hG r x = 2 → 2 ≤ B x → B (par x) = 0 := by
    intro x hx hBx
    obtain ⟨exu, eur, hu1⟩ := hpar_spec x hx
    have hxu : x ≠ par x := fun h => G.irrefl (par x) (h ▸ exu)
    apply Nat.eq_zero_of_not_pos; intro hBu
    apply no4
    let S := addBoard (single x 2) (single (par x) 1)
    have hSle : leBoard S B := by
      intro v; by_cases hx' : v = x
      · subst hx'; simp [S, addBoard, single, hxu]; omega
      · by_cases hu' : v = par x
        · subst hu'; simp [S, addBoard, single, hx']; omega
        · simp [S, addBoard, single, hx', hu']
    have hSm : mass G S ≤ 4 := by simp only [S, mass_add, mass_single]; omega
    -- Move 2 from x to par x -> 2 at par x -> 1 at r!
    let M1 := single (par x) 2
    have hst1 : Step G S M1 := by
      refine ⟨x, par x, exu, by simp [S, addBoard, single, hxu], ?_, ?_, ?_⟩
      · simp [S, M1, addBoard, single, hxu]
      · simp [S, M1, addBoard, single, Ne.symm hxu]
      · intro v hv1 hv2; simp [S, M1, addBoard, single, hv1, hv2]
    have hsolM1 : Solves G M1 r :=
      delivers_of_walkLen G (.step eur (.refl _)) (k := 1) (by simp [M1, single])
    obtain ⟨E, rE, hEr⟩ := hsolM1
    exact ⟨S, hSle, hSm, ⟨E, reach_head hst1 rE, hEr⟩⟩
  have hpar_inj : ∀ x y, d hG r x = 2 → 2 ≤ B x → d hG r y = 2 → 2 ≤ B y →
      par x = par y → x = y := by
    intro x y hx hBx hy hBy heq
    apply Classical.byContradiction; intro hxy
    obtain ⟨exu, eur, _⟩ := hpar_spec x hx
    obtain ⟨eyu, _, _⟩ := hpar_spec y hy
    rw [← heq] at eyu
    have hxu : x ≠ par x := fun h => G.irrefl (par x) (h ▸ exu)
    have hyu : y ≠ par x := fun h => G.irrefl (par x) (h ▸ eyu)
    apply no4
    let S := addBoard (single x 2) (single y 2)
    have hSle : leBoard S B := by
      intro v; by_cases hx' : v = x
      · subst hx'; simp [S, addBoard, single, hxy]; omega
      · by_cases hy' : v = y
        · subst hy'; simp [S, addBoard, single, hx']; omega
        · simp [S, addBoard, single, hx', hy']
    have hSm : mass G S ≤ 4 := by simp only [S, mass_add, mass_single]; omega
    -- 2 from x to par x, 2 from y to par x -> 2 at par x -> 1 at r!
    let M1 := addBoard (single (par x) 1) (single y 2)
    let M2 := single (par x) 2
    have hst1 : Step G S M1 := by
      refine ⟨x, par x, exu, by simp [S, addBoard, single, hxy], ?_, ?_, ?_⟩
      · simp [S, M1, addBoard, single, hxy, hxu]
      · simp [S, M1, addBoard, single, Ne.symm hxu, Ne.symm hyu]
      · intro v hv1 hv2; simp [S, M1, addBoard, single, hv1, hv2]
    have hst2 : Step G M1 M2 := by
      refine ⟨y, par x, eyu, by simp [M1, addBoard, single, hyu], ?_, ?_, ?_⟩
      · simp [M1, M2, addBoard, single, hyu]
      · simp [M1, M2, addBoard, single, Ne.symm hyu]
      · intro v hv1 hv2; simp [M1, M2, addBoard, single, hv1, hv2]
    obtain ⟨E, rE, hEr⟩ := delivers_of_walkLen G (B := M2) (.step eur (.refl _)) (k := 1) (by simp [M2, single])
    exact ⟨S, hSle, hSm, ⟨E, reach_head hst1 (reach_head hst2 rE), hEr⟩⟩
  -- Compare `mass G IQ ≤ mass G IE1` via `nodup_inj_length_le`!
  let LQ := G.verts.filter (fun v => decide (d hG r v = 2 ∧ 2 ≤ B v))
  let LE1 := G.verts.filter (fun v => decide (d hG r v = 1 ∧ B v = 0))
  have hlen_eq : ∀ (P : V → Prop) [DecidablePred P],
      (G.verts.filter (fun v => decide (P v))).length = mass G (fun v => if P v then 1 else 0) := by
    intro P _; unfold mass
    have aux : ∀ l : List V, (l.filter (fun v => decide (P v))).length =
        total l (fun v => if P v then 1 else 0) := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filter_cons, total_cons]
        by_cases ha : P a <;> simp [ha, ih, Nat.add_comm]
    exact aux G.verts
  have hQ_le_E1 : mass G IQ ≤ mass G IE1 := by
    rw [← hlen_eq (fun v => d hG r v = 2 ∧ 2 ≤ B v), ← hlen_eq (fun v => d hG r v = 1 ∧ B v = 0)]
    apply nodup_inj_length_le (nodup_filter _ G.nodup) par
    · intro x hx
      have hmx := (List.mem_filter.mp hx).2
      have hpx : d hG r x = 2 ∧ 2 ≤ B x := of_decide_eq_true hmx
      rw [List.mem_filter]
      exact ⟨G.complete (par x), decide_eq_true ⟨(hpar_spec x hpx.1).2.2, hpar_empty x hpx.1 hpx.2⟩⟩
    · intro x hx y hy heq
      have hpx : d hG r x = 2 ∧ 2 ≤ B x := of_decide_eq_true (List.mem_filter.mp hx).2
      have hpy : d hG r y = 2 ∧ 2 ≤ B y := of_decide_eq_true (List.mem_filter.mp hy).2
      exact hpar_inj x y hpx.1 hpx.2 hpy.1 hpy.2 heq
  have hQ_le_I2 : mass G IQ ≤ mass G I2 := by
    apply mass_mono G; intro v; dsimp only [IQ, I2]
    by_cases h2 : d hG r v = 2
    · simp only [h2, true_and, ↓reduceIte]; split <;> omega
    · simp [h2]
  have hE1_le_I1 : mass G IE1 ≤ mass G I1 := by
    apply mass_mono G; intro v; dsimp only [IE1, I1]
    by_cases h1 : d hG r v = 1
    · simp only [h1, true_and, ↓reduceIte]; split <;> omega
    · simp [h1]
  have hord_sum : mass G I1 + mass G I2 + 1 = G.order := by
    have h1 : addBoard (addBoard I1 I2) (single r 1) = fun _ => 1 := by
      funext v
      have hdv := ecc v
      by_cases h0 : d hG r v = 0
      · have hvr : v = r := by
          have hw := (metric hG r v).1; rw [h0] at hw; cases hw; rfl
        subst hvr; simp [addBoard, I1, I2, single, h0]
      · have hvr : v ≠ r := by
          intro h; subst h
          exact h0 (dist_eq hG ⟨.refl _, fun _ _ => Nat.zero_le _⟩)
        by_cases h1 : d hG r v = 1
        · simp [addBoard, I1, I2, single, hvr, h1]
        · have h2 : d hG r v = 2 := by omega
          simp [addBoard, I1, I2, single, hvr, h2]
    have hm := congrArg (mass G) h1
    rw [mass_add, mass_add, mass_single] at hm
    have hone : mass G (fun _ => 1) = G.order := by unfold mass Graph.order; rw [total_const, Nat.mul_one]
    omega
  have hB_le : mass G B + mass G IE1 ≤ mass G I1 + mass G I2 + 2 * mass G IQ := by
    rw [← mass_add, ← scale_mass, ← mass_add, ← mass_add]
    apply mass_mono G; intro v
    have hdv := ecc v
    dsimp only [addBoard, scale, I1, I2, IQ, IE1]
    by_cases h0 : d hG r v = 0
    · have hvr : v = r := by
        have hw := (metric hG r v).1; rw [h0] at hw; cases hw; rfl
      subst hvr; simp [h0, hBr]
    · by_cases h1 : d hG r v = 1
      · have hc := hL1_cap v h1
        simp only [h1, ↓reduceIte]
        by_cases hb0 : B v = 0 <;> simp [hb0] <;> omega
      · have h2 : d hG r v = 2 := by omega
        have hc := hL2_cap v h2
        simp only [h2, ↓reduceIte]
        by_cases hb2 : 2 ≤ B v <;> simp [hb2] <;> omega
  omega

/-- **Universal Eccentricity-2 Affine Stack Bound (all connected `G` with `ecc(r) ≤ 2`, all `k`):**
    `π_{k+1}(G, r) ≤ 3 * (|G| - 1) / 2 + 1 + 4 * k`. -/
theorem ecc_two_affine_stack (hG : Connected G) {r : V} (ecc : ∀ v, d hG r v ≤ 2) (k : Nat) :
    piRooted G hG r (k + 1) ≤ 3 * (G.order - 1) / 2 + 1 + 4 * k := by
  induction k with
  | zero =>
    apply piRooted_le_of_upper; intro B hB
    obtain ⟨S, hSle, _, hSsol⟩ := ecc_two_cheap_four hG ecc (B := B) (by omega)
    exact solves_mono G hSle hSsol
  | succ k ih =>
    apply piRooted_le_of_upper; intro B hB
    obtain ⟨S, hSle, hSm, hSsol⟩ := ecc_two_cheap_four hG ecc (B := B) (by omega)
    let R : Board V := fun v => B v - S v
    have hsplit : addBoard S R = B := by
      funext v; have := hSle v; simp only [R, addBoard]; omega
    have hRm : mass G S + mass G R = mass G B := by rw [← mass_add, hsplit]
    have hRdel : Delivers G R r (k + 1) := (piRooted_spec G hG r (k + 1)).1 R (by omega)
    rw [show k + 1 + 1 = 1 + (k + 1) by omega]
    exact (delivers_split G B r 1 (k + 1)).mpr ⟨S, R, by rw [hsplit]; exact leBoard_refl _, hSsol, hRdel⟩

/-- **Universal Eccentricity-2 Product Bound (both `G □ H` and `G ⊠ H`, arbitrary connected `H`):**
    No `diam(G) ≤ 2` or 2-connectivity required — ONLY `ecc_G(r) ≤ 2`!
    Gives `π ≤ |H| * (3 * (|G| - 1) / 2) + 4 * (π(H, s) - 1) + 1`, and strictly `< 7/4`
    whenever `16 ≤ π(G, r)` (approaching `3/2`). -/
theorem ecc_two_product_bound (hG : Connected G) (hH : Connected H) {r : V} (s : W)
    (ecc : ∀ v, d hG r v ≤ 2) :
    piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 ≤
      H.order * (3 * (G.order - 1) / 2) + 4 * (piRooted H hH s 1 - 1) + 1 ∧
    piRooted (Strong G H) (sc hG hH) (r, s) 1 ≤
      H.order * (3 * (G.order - 1) / 2) + 4 * (piRooted H hH s 1 - 1) + 1 := by
  have haff := affine_stack_product_bound hG hH r s (A := 3 * (G.order - 1) / 2 + 1) (B := 4)
    (by omega) (by decide) (ecc_two_affine_stack hG ecc)
  simpa using haff

theorem ecc_two_ratio_7_4 (hG : Connected G) (hH : Connected H) {r : V} (s : W)
    (ecc : ∀ v, d hG r v ≤ 2) (hp16 : 16 ≤ piRooted G hG r 1) :
    4 * piRooted (Cart G H) (Cart_connected hG hH) (r, s) 1 <
      7 * (piRooted G hG r 1 * piRooted H hH s 1) ∧
    4 * piRooted (Strong G H) (sc hG hH) (r, s) 1 <
      7 * (piRooted G hG r 1 * piRooted H hH s 1) := by
  let p := piRooted G hG r 1
  let q := piRooted H hH s 1
  have hp_ord : G.order ≤ p := piRooted_ge_order G hG r
  have hq_ord : H.order ≤ q := piRooted_ge_order H hH s
  have hg1 : 1 ≤ G.order := List.length_pos_of_mem (G.complete r)
  have hh1 : 1 ≤ H.order := List.length_pos_of_mem (H.complete s)
  have hbd := ecc_two_product_bound hG hH s ecc
  have h1 : 2 * (3 * (G.order - 1) / 2) ≤ 3 * (G.order - 1) := by omega
  have h2 : H.order * (2 * (3 * (G.order - 1) / 2)) ≤ H.order * (3 * (G.order - 1)) :=
    Nat.mul_le_mul_left H.order h1
  have h3 : H.order * (3 * (G.order - 1)) ≤ 3 * (p * q) - 3 * H.order := by
    have hgp : G.order - 1 ≤ p - 1 := by omega
    have hmul1 : H.order * (G.order - 1) ≤ H.order * (p - 1) := Nat.mul_le_mul_left H.order hgp
    have hmul2 : H.order * p ≤ q * p := Nat.mul_le_mul_right p hq_ord
    have hsub : H.order * (p - 1) + H.order = H.order * p := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv => rhs; rw [hp1, Nat.mul_succ]
    have ha : H.order * (3 * (G.order - 1)) = 3 * (H.order * (G.order - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm H.order 3, Nat.mul_assoc]
    rw [Nat.mul_comm q p] at hmul2
    omega
  have h4 : 4 * (H.order * (3 * (G.order - 1) / 2)) ≤ 6 * (p * q) - 6 * H.order := by
    have ha : 4 * (H.order * (3 * (G.order - 1) / 2)) =
        2 * (H.order * (2 * (3 * (G.order - 1) / 2))) := by
      rw [← Nat.mul_assoc H.order 2, Nat.mul_comm H.order 2, Nat.mul_assoc 2,
          ← Nat.mul_assoc 2 2]
    omega
  have h16q : 16 * q ≤ p * q := Nat.mul_le_mul_right q hp16
  have hq4 : 4 * (q - 1) + 4 = 4 * q := by omega
  have h3h : 6 * H.order ≤ 6 * (p * q) := by
    have : H.order ≤ p * q := Nat.le_trans hq_ord (Nat.le_mul_of_pos_left q (by omega))
    omega
  dsimp only [p, q] at h4 h16q hq4 h3h
  omega

end Prepub.Product
