import StrongDomination

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.GateRow Prepub.Diagonal Prepub.Charge Prepub.Demand Prepub.Barrier

namespace Prepub.ZeroCascade

set_option maxHeartbeats 2000000

/-!
# Universal Zero-Component Cascade, Boundary Exclusivity & Product Connectivity

High-abstraction structural theorems valid for **ALL** finite simple graphs (no diameter bound):

1. **Zero-Loss Occupied Cascade (`occWalk_pair_solves`)**:
   Any pair (`2 ≤ C x`) connected to `r` by an all-occupied walk (`OccWalkLen G C r x k`)
   solves `r` at zero pebble loss.
2. **Occupied Component Barrier (`occComp_no_external_delivery`, `occComp_dist_tariff`)**:
   On any losing board `C` at `r`, no external subboard `A` supported outside `U₀(C)` can
   deliver even `1` pebble to ANY vertex of `U₀(C)`. Every vertex at distance `k ≥ 1` from
   `U₀(C)` satisfies `C x < 2 ^ k`.
3. **Zero-Boundary Exclusivity (`boundary_zero_no_two_delivery`, `boundary_zero_neighbor_lt_four`,
   `boundary_zero_unique_pair_neighbor`)**:
   On any losing board `C` at `r`, every zero `w` adjacent to `U₀(C)` cannot receive `2` pebbles
   from outside `U₀(C)`, has no neighbor with `≥ 4` pebbles, and is adjacent to **at most one**
   vertex carrying a pair.
4. **Universal `κ`-Connected Zero & Pair Forcing (`k_connected_zero_lower`, `k_connected_order_pair_lower`)**:
   On any `κ`-vertex-connected graph `G`, every losing board `C` containing at least one pair
   (in particular every losing board with `G.order ≤ mass G C`) satisfies `κ + 1 ≤ zeroCount G C`,
   and when `G.order ≤ mass G C` also `κ + 1 ≤ 2 * pairSum G C`.
5. **Universal Cartesian & Strong Product Connectivity (`cart_k_connected`, `strong_k_connected`)**:
   For ANY `κG`-connected `G` and `κH`-connected `H` (`1 ≤ κG`, `1 ≤ κH`), both `Cart G H`
   and `Strong G H` are `(κG + κH)`-vertex-connected, forcing `κG + κH + 1 ≤ zeroCount` on
   any losing product board with a pair!
-/

/-! ### Part 1: Zero-Loss Occupied Walk Cascade & Occupied Component `U₀(C)` -/

section Cascade

variable {V : Type} [DecidableEq V]

/-- A walk of length `k ≥ 1` from `x` to `r` whose every strictly intermediate vertex `w`
    satisfies `1 ≤ C w`. -/
inductive OccWalkLen (G : Graph V) (C : Board V) (r : V) : V → Nat → Prop where
  | adj {x : V} : G.adj x r → OccWalkLen G C r x 1
  | step {x y : V} {k : Nat} : G.adj x y → 1 ≤ C y → OccWalkLen G C r y k → OccWalkLen G C r x (k + 1)

omit [DecidableEq V] in
private theorem occWalk_pos {G : Graph V} {C : Board V} {r x : V} {k : Nat}
    (hw : OccWalkLen G C r x k) : 1 ≤ k := by
  cases hw with
  | adj _ => exact Nat.le_refl 1
  | step _ _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

omit [DecidableEq V] in
private theorem occWalk_mono {G : Graph V} {C C' : Board V} (hle : leBoard C C')
    {r x : V} {k : Nat} (hw : OccWalkLen G C r x k) : OccWalkLen G C' r x k := by
  induction hw with
  | adj e => exact .adj e
  | step e hy _ ih => exact .step e (Nat.le_trans hy (hle _)) ih

private theorem occWalk_avoid_or_shorter {G : Graph V} {C : Board V} {r u : V} :
    ∀ {x : V} {k : Nat}, OccWalkLen G C r x k →
      (∃ m, m < k ∧ OccWalkLen G C r u m) ∨
      ∀ (C' : Board V), (∀ w, w ≠ u → C w ≤ C' w) → OccWalkLen G C' r x k
  | _, _, .adj e => .inr (fun _ _ => .adj e)
  | _, _, @OccWalkLen.step _ _ _ _ _ y _ e hy rest => by
    by_cases hyu : y = u
    · subst hyu
      exact .inl ⟨_, Nat.lt_succ_self _, rest⟩
    · rcases occWalk_avoid_or_shorter (u := u) rest with ⟨m, hm, hwm⟩ | hpres
      · exact .inl ⟨m, Nat.lt_trans hm (Nat.lt_succ_self _), hwm⟩
      · exact .inr (fun C' hC' => .step e (Nat.le_trans hy (hC' y hyu)) (hpres C' hC'))

/-- **Zero-Loss Occupied Cascade Theorem:**
    If `x` has an occupied walk to `r` and `2 ≤ C x`, then `C` solves `r`! -/
theorem occWalk_pair_solves {G : Graph V} {C : Board V} {r x : V} {k : Nat}
    (hw : OccWalkLen G C r x k) (h2 : 2 ≤ C x) : Solves G C r := by
  induction k using Nat.strongRecOn generalizing x C with
  | ind k ih =>
    cases hw with
    | adj e =>
      have hxr : x ≠ r := fun eq => G.irrefl r (eq ▸ e)
      let C' : Board V := fun w => if w = x then C x - 2 else if w = r then C r + 1 else C w
      have hst : Step G C C' := by
        refine ⟨x, r, e, h2, ?_, ?_, ?_⟩
        · simp only [C', ↓reduceIte]; omega
        · simp [C', Ne.symm hxr]
        · intro w hwx hwr; simp [C', hwx, hwr]
      exact ⟨C', .tail (.refl C) hst, by simp [C', Ne.symm hxr]⟩
    | @step _ y k' e hy rest =>
      rcases occWalk_avoid_or_shorter (u := x) rest with ⟨m, hm, hwm⟩ | hpres
      · exact ih m (Nat.lt_trans hm (Nat.lt_succ_self _)) hwm h2
      · have hxy : x ≠ y := fun eq => G.irrefl y (eq ▸ e)
        let C' : Board V := fun w => if w = x then C x - 2 else if w = y then C y + 1 else C w
        have hst : Step G C C' := by
          refine ⟨x, y, e, h2, ?_, ?_, ?_⟩
          · simp only [C', ↓reduceIte]; omega
          · simp [C', Ne.symm hxy]
          · intro w hwx hwy; simp [C', hwx, hwy]
        have hw' : OccWalkLen G C' r y k' := hpres C' (fun w hwx => by
          by_cases hwy : w = y
          · subst hwy; simp only [C', hwx, ↓reduceIte]; omega
          · simp [C', hwx, hwy])
        have h2y : 2 ≤ C' y := by simp only [C', Ne.symm hxy, ↓reduceIte]; omega
        obtain ⟨E, hrc, hEr⟩ := ih k' (Nat.lt_succ_self _) hw' h2y
        exact ⟨E, reach_head hst hrc, hEr⟩

/-- The occupied component `U₀(C)` of `r` in `G - Z(C)`: either `y = r`, or `y` is occupied
    (`1 ≤ C y`) and connected to `r` via an all-occupied walk. -/
def InOccComp (G : Graph V) (C : Board V) (r y : V) : Prop :=
  y = r ∨ (1 ≤ C y ∧ ∃ k, OccWalkLen G C r y k)

omit [DecidableEq V] in
theorem occComp_root_zero_of_fail {G : Graph V} {C : Board V} {r : V}
    (hfail : ¬ Solves G C r) : C r = 0 := by
  by_cases h0 : C r = 0
  · exact h0
  · exact False.elim (hfail ⟨C, .refl C, by omega⟩)

/-- Every vertex in `U₀(C)` carries at most `1` pebble on a losing board. -/
theorem occComp_le_one_of_fail {G : Graph V} {C : Board V} {r : V}
    (hfail : ¬ Solves G C r) {y : V} (hy : InOccComp G C r y) : C y ≤ 1 := by
  rcases hy with rfl | ⟨_, k, hw⟩
  · have := occComp_root_zero_of_fail hfail; omega
  · apply Nat.le_of_not_gt; intro h2
    exact hfail (occWalk_pair_solves hw h2)

/-- **Occupied Component No-External-Delivery Barrier:**
    If `C` loses at `r`, NO subboard `A ≤ C` supported strictly outside `U₀(C)` can deliver
    even `1` pebble to ANY vertex `z ∈ U₀(C)`! -/
theorem occComp_no_external_delivery {G : Graph V} {C A : Board V} {r z : V}
    (hfail : ¬ Solves G C r) (hle : leBoard A C)
    (hext : ∀ y, InOccComp G C r y → A y = 0)
    (hz : InOccComp G C r z) : ¬ Delivers G A z 1 := by
  rintro ⟨Y, hrc, hYz⟩
  let R : Board V := fun x => C x - A x
  have hC : addBoard A R = C := by
    funext x; simp only [addBoard, R]; have := hle x; omega
  have hreachC : Reach G C (addBoard Y R) := by
    rw [← hC]; exact reach_add_right G R hrc
  have hR_occ : ∀ y, InOccComp G C r y → C y ≤ addBoard Y R y := by
    intro y hy; simp only [addBoard, R, hext y hy, Nat.sub_zero]; omega
  rcases hz with rfl | ⟨hCz, k, hw⟩
  · exact hfail ⟨addBoard Y R, hreachC, by simp only [addBoard]; omega⟩
  · have hwalk_pres : ∀ {u : V} {m : Nat}, OccWalkLen G C r u m →
        OccWalkLen G (addBoard Y R) r u m := by
      intro u m hw0
      induction hw0 with
      | adj e => exact .adj e
      | @step a b m' e hb rest ih =>
        have hb_in : InOccComp G C r b := .inr ⟨hb, m', rest⟩
        exact .step e (Nat.le_trans hb (hR_occ b hb_in)) ih
    have hw' := hwalk_pres hw
    have h2z : 2 ≤ addBoard Y R z := by
      have hRz : C z ≤ R z := by simp only [R, hext z (.inr ⟨hCz, k, hw⟩), Nat.sub_zero]; omega
      simp only [addBoard]; omega
    obtain ⟨E, hrcE, hEr⟩ := occWalk_pair_solves hw' h2z
    exact hfail ⟨E, reach_trans hreachC hrcE, hEr⟩

/-- **Occupied Component Distance Tariff:**
    If `C` loses at `r` and `x` is at distance `k ≥ 1` from ANY vertex `z ∈ U₀(C)`, then `C x < 2 ^ k`! -/
theorem occComp_dist_tariff {G : Graph V} {C : Board V} {r z x : V} {k : Nat}
    (hfail : ¬ Solves G C r) (hz : InOccComp G C r z) (hk : 1 ≤ k) (hw : WalkLen G x z k) :
    C x < 2 ^ k := by
  by_cases hxin : InOccComp G C r x
  · have h1 := occComp_le_one_of_fail hfail hxin
    have h2 : 2 ≤ 2 ^ k := by
      cases k with
      | zero => omega
      | succ m =>
        rw [Nat.pow_succ]; have := @Nat.one_le_two_pow m; omega
    omega
  · apply Nat.lt_of_not_ge; intro hge
    have hle : leBoard (single x (2 ^ k)) C := by
      intro w; by_cases e : w = x
      · subst e; simp [single, hge]
      · simp [single, e]
    have hext : ∀ y, InOccComp G C r y → single x (2 ^ k) y = 0 := by
      intro y hy
      have hne : y ≠ x := fun eq => hxin (eq ▸ hy)
      simp [single, hne]
    have hdel : Delivers G (single x (2 ^ k)) z 1 :=
      delivers_of_walkLen G hw (by simp [single])
    exact occComp_no_external_delivery hfail hle hext hz hdel

/-! ### Part 2: Zero-Boundary Exclusivity & `κ`-Connected Zero/Pair Lower Bounds -/

/-- A non-root zero vertex `w` adjacent to `U₀(C)` (the zero boundary `∂U₀(C)`). -/
def ZeroBoundary (G : Graph V) (C : Board V) (r w : V) : Prop :=
  C w = 0 ∧ w ≠ r ∧ ∃ y, G.adj w y ∧ InOccComp G C r y

/-- **Zero-Boundary No-Two-Delivery Barrier:**
    On any losing board `C` at `r`, no external subboard `A ≤ C` outside `U₀(C)` can deliver
    `2` pebbles to a boundary zero `w ∈ ∂U₀(C)`. -/
theorem boundary_zero_no_two_delivery {G : Graph V} {C A : Board V} {r w : V}
    (hfail : ¬ Solves G C r) (hw : ZeroBoundary G C r w) (hle : leBoard A C)
    (hext : ∀ y, InOccComp G C r y → A y = 0) : ¬ Delivers G A w 2 := by
  rintro ⟨Y, hrc, hYw⟩
  obtain ⟨_, _, y, hwy, hy⟩ := hw
  have hne : w ≠ y := fun eq => G.irrefl y (eq ▸ hwy)
  let Y' : Board V := fun u => if u = w then Y w - 2 else if u = y then Y y + 1 else Y u
  have hst : Step G Y Y' := by
    refine ⟨w, y, hwy, hYw, ?_, ?_, ?_⟩
    · simp only [Y', ↓reduceIte]; omega
    · simp [Y', Ne.symm hne]
    · intro u huw huy; simp [Y', huw, huy]
  have hdel : Delivers G A y 1 := ⟨Y', .tail hrc hst, by simp [Y', Ne.symm hne]⟩
  exact occComp_no_external_delivery hfail hle hext hy hdel

/-- On any losing board `C` at `r`, no vertex adjacent to a boundary zero `w ∈ ∂U₀(C)` can hold
    `4` or more pebbles. -/
theorem boundary_zero_neighbor_lt_four {G : Graph V} {C : Board V} {r w x : V}
    (hfail : ¬ Solves G C r) (hw : ZeroBoundary G C r w) (hadj : G.adj x w) : C x ≤ 3 := by
  by_cases hxin : InOccComp G C r x
  · have := occComp_le_one_of_fail hfail hxin; omega
  · apply Nat.le_of_not_gt; intro h4
    have hle : leBoard (single x 4) C := by
      intro u; by_cases e : u = x
      · subst e; simp only [single, ↓reduceIte]; omega
      · simp [single, e]
    have hext : ∀ y, InOccComp G C r y → single x 4 y = 0 := by
      intro y hy
      have hne : y ≠ x := fun eq => hxin (eq ▸ hy)
      simp [single, hne]
    have hdel : Delivers G (single x 4) w 2 :=
      delivers_of_walkLen G (.step hadj (.refl w)) (by simp [single])
    exact boundary_zero_no_two_delivery hfail hw hle hext hdel

/-- **Zero-Boundary Pair Exclusivity:**
    On any losing board `C` at `r`, every boundary zero `w ∈ ∂U₀(C)` is adjacent to **AT MOST ONE**
    vertex carrying a pair (`2 ≤ C x`)! -/
theorem boundary_zero_unique_pair_neighbor {G : Graph V} {C : Board V} {r w x1 x2 : V}
    (hfail : ¬ Solves G C r) (hw : ZeroBoundary G C r w)
    (e1 : G.adj x1 w) (e2 : G.adj x2 w) (h1 : 2 ≤ C x1) (h2 : 2 ≤ C x2) : x1 = x2 := by
  apply Classical.byContradiction; intro hne
  have hx1 : ¬ InOccComp G C r x1 := fun hin => by have := occComp_le_one_of_fail hfail hin; omega
  have hx2 : ¬ InOccComp G C r x2 := fun hin => by have := occComp_le_one_of_fail hfail hin; omega
  let A : Board V := addBoard (single x1 2) (single x2 2)
  have hle : leBoard A C := by
    intro u
    by_cases u1 : u = x1
    · subst u1; simp only [A, addBoard, single, hne, ↓reduceIte, Nat.add_zero]; exact h1
    · by_cases u2 : u = x2
      · subst u2; simp only [A, addBoard, single, u1, ↓reduceIte, Nat.zero_add]; exact h2
      · simp [A, addBoard, single, u1, u2]
  have hext : ∀ y, InOccComp G C r y → A y = 0 := by
    intro y hy
    have hy1 : y ≠ x1 := fun eq => hx1 (eq ▸ hy)
    have hy2 : y ≠ x2 := fun eq => hx2 (eq ▸ hy)
    simp [A, addBoard, single, hy1, hy2]
  have hd1 : Delivers G (single x1 2) w 1 :=
    delivers_of_walkLen G (.step e1 (.refl w)) (by simp [single])
  have hd2 : Delivers G (single x2 2) w 1 :=
    delivers_of_walkLen G (.step e2 (.refl w)) (by simp [single])
  have hdel2 : Delivers G A w 2 := (delivers_split G A w 1 1).mpr
    ⟨single x1 2, single x2 2, leBoard_refl _, hd1, hd2⟩
  exact boundary_zero_no_two_delivery hfail hw hle hext hdel2

private theorem walkAvoid_to_occWalk {G : Graph V} {C : Board V} {Z : List V}
    {x r : V} (hw : WalkAvoid G Z x r)
    (hZ : ∀ v, v ≠ r → C v = 0 → v ∈ Z) (hxr : x ≠ r) : ∃ k, OccWalkLen G C r x k := by
  induction hw with
  | refl _ => exact False.elim (hxr rfl)
  | @step u v w _ e rest ih =>
    by_cases hvw : v = w
    · subst hvw; exact ⟨1, .adj e⟩
    · have hvZ : v ∉ Z := by cases rest with | refl h => exact h | step h _ _ => exact h
      have hCv : 1 ≤ C v := by
        apply Nat.lt_of_not_ge; intro h0
        exact hvZ (hZ v hvw (by omega))
      obtain ⟨k, hwk⟩ := ih hZ hvw
      exact ⟨k + 1, .step e hCv hwk⟩

/-- **Universal `κ`-Connected Zero Lower Bound:**
    On ANY `κ`-vertex-connected graph `G`, EVERY losing board `C` at `r` containing at least
    one pair (`2 ≤ C x`) has at least `κ + 1` zeros (`κ + 1 ≤ zeroCount G C`)! -/
theorem k_connected_zero_lower {G : Graph V} {κ : Nat} (hcon : IsKConnected G κ)
    {C : Board V} {r : V} (hfail : ¬ Solves G C r) {x : V} (h2 : 2 ≤ C x) :
    κ + 1 ≤ zeroCount G C := by
  have hCr : C r = 0 := occComp_root_zero_of_fail hfail
  have hxr : x ≠ r := fun eq => by rw [eq] at h2; omega
  let Z : List V := G.verts.filter (fun v => decide (v ≠ r ∧ C v = 0))
  have hxZ : x ∉ Z := by
    simp only [Z, List.mem_filter, decide_eq_true_eq]; rintro ⟨_, _, hx0⟩; omega
  have hrZ : r ∉ Z := by
    simp only [Z, List.mem_filter, decide_eq_true_eq]; rintro ⟨_, hne, _⟩; exact hne rfl
  have hZlen : κ ≤ Z.length := by
    apply Nat.le_of_not_gt; intro hlt
    have hwa := hcon.2 Z hlt x r hxZ hrZ
    obtain ⟨k, hwk⟩ := walkAvoid_to_occWalk hwa
      (fun v hvr hv0 => by simp only [Z, List.mem_filter, decide_eq_true_eq]; exact ⟨G.complete v, hvr, hv0⟩)
      hxr
    exact hfail (occWalk_pair_solves hwk h2)
  have hcount : Z.length + 1 = zeroCount G C := by
    unfold zeroCount Z
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
    have hr1 : total G.verts (fun v => if v = r then 1 else 0) = 1 := by
      have hm := mass_single G r 1; unfold mass single at hm; exact hm
    have hsum : total G.verts (fun v => if v ≠ r ∧ C v = 0 then 1 else 0) +
        total G.verts (fun v => if v = r then 1 else 0) =
        total G.verts (fun v => if C v = 0 then 1 else 0) := by
      rw [← total_add]
      apply total_congr; intro v _
      by_cases hvr : v = r
      · subst hvr; simp [hCr]
      · by_cases hv0 : C v = 0 <;> simp [hvr, hv0]
    omega
  omega

/-- **Universal `κ`-Connected Order-Mass Pair & Zero Surplus:**
    On any `κ`-vertex-connected graph `G`, every losing board `C` at `r` with `G.order ≤ mass G C`
    satisfies BOTH `κ + 1 ≤ zeroCount G C` AND `κ + 1 ≤ 2 * pairSum G C`. -/
theorem k_connected_order_pair_lower {G : Graph V} {κ : Nat} (hcon : IsKConnected G κ)
    {C : Board V} {r : V} (hfail : ¬ Solves G C r) (hmass : G.order ≤ mass G C) :
    κ + 1 ≤ zeroCount G C ∧ κ + 1 ≤ 2 * pairSum G C := by
  have hCr : C r = 0 := occComp_root_zero_of_fail hfail
  have hex : ∃ x, 2 ≤ C x := by
    apply Classical.byContradiction; intro hno
    have hle : leBoard C (fun v => if v = r then 0 else 1) := by
      intro v; by_cases hvr : v = r
      · subst hvr; simp [hCr]
      · simp only [hvr, ↓reduceIte]
        exact Nat.le_of_not_gt fun h2 => hno ⟨v, h2⟩
    have hm1 := mass_mono G hle
    have hm2 : mass G (fun v => if v = r then 0 else 1) + 1 = G.order := by
      have h1 : total G.verts (fun v => if v = r then 1 else 0) = 1 := by
        have hm := mass_single G r 1; unfold mass single at hm; exact hm
      have hsum : total G.verts (fun v => if v = r then 0 else 1) +
          total G.verts (fun v => if v = r then 1 else 0) = G.order := by
        unfold Graph.order
        rw [← total_add, ← Nat.mul_one G.verts.length, ← total_const]
        apply total_congr; intro v _; split <;> simp
      unfold mass; omega
    omega
  obtain ⟨x, hx⟩ := hex
  have hz := k_connected_zero_lower hcon hfail hx
  have hpar := mass_eq_two_pairSum_add_odd G C
  have hsum := odd_zero_evenPile_sum G C
  exact ⟨hz, by omega⟩

end Cascade

/-! ### Part 3: Universal Cartesian & Strong Product Connectivity (`κ(G □ H) ≥ κ(G) + κ(H)`) -/

section ProductConnectivity

variable {V W : Type} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
private theorem walkAvoid_cart_trans {G : Graph V} {H : Graph W} {S : List (V × W)}
    {a b c : V × W} (h1 : WalkAvoid (Cart G H) S a b) (h2 : WalkAvoid (Cart G H) S b c) :
    WalkAvoid (Cart G H) S a c := by
  induction h1 with
  | refl _ => exact h2
  | step hp e _ ih => exact .step hp e (ih h2)

omit [DecidableEq V] [DecidableEq W] in
private theorem walkAvoid_cart_symm {G : Graph V} {H : Graph W} {S : List (V × W)}
    {a b : V × W} (hw : WalkAvoid (Cart G H) S a b) : WalkAvoid (Cart G H) S b a := by
  induction hw with
  | refl hx => exact .refl hx
  | @step u v w hx e rest ih =>
    have hy : v ∉ S := by cases rest with | refl hy => exact hy | step hy _ _ => exact hy
    exact walkAvoid_cart_trans ih (.step hy ((Cart G H).symm e) (.refl hx))

private theorem walkAvoid_lift_G {G : Graph V} (H : Graph W) (S : List (V × W)) (y : W)
    {u v : V} (hw : WalkAvoid G (G.verts.filter (fun x => decide ((x, y) ∈ S))) u v) :
    WalkAvoid (Cart G H) S (u, y) (v, y) := by
  induction hw with
  | @refl x hx =>
    refine .refl (fun hm => hx ?_)
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨G.complete x, hm⟩
  | @step a b c ha e _ ih =>
    have haS : (a, y) ∉ S := fun hm => ha (by
      simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨G.complete a, hm⟩)
    exact WalkAvoid.step (v := (b, y)) haS (.inr ⟨rfl, e⟩) ih

private theorem walkAvoid_lift_H (G : Graph V) {H : Graph W} (S : List (V × W)) (x : V)
    {u v : W} (hw : WalkAvoid H (H.verts.filter (fun y => decide ((x, y) ∈ S))) u v) :
    WalkAvoid (Cart G H) S (x, u) (x, v) := by
  induction hw with
  | @refl y hy =>
    refine .refl (fun hm => hy ?_)
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨H.complete y, hm⟩
  | @step a b c ha e _ ih =>
    have haS : (x, a) ∉ S := fun hm => ha (by
      simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨H.complete a, hm⟩)
    exact WalkAvoid.step (v := (x, b)) haS (.inl ⟨rfl, e⟩) ih

private theorem total_mem_le_length {α : Type} [DecidableEq α] (L S : List α)
    (hnd : L.Nodup) {dec : ∀ x : α, Decidable (x ∈ S)} :
    total L (fun x => @ite Nat (x ∈ S) (dec x) 1 0) ≤ S.length := by
  induction L generalizing S with
  | nil => simp [total_nil]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [total_cons]
    by_cases ha : a ∈ S
    · have hite : @ite Nat (a ∈ S) (dec a) 1 0 = 1 := by
        cases h : dec a with
        | isTrue _ => rfl
        | isFalse hf => exact False.elim (hf ha)
      rw [hite]
      let S' := S.filter (fun x => decide (x ≠ a))
      have hlen : S'.length + 1 ≤ S.length := by
        clear ih hnd hite dec
        induction S with
        | nil => simp at ha
        | cons s sr ihs =>
          simp only [List.mem_cons] at ha
          by_cases hsa : s = a
          · subst hsa
            have hle : (sr.filter (fun x => decide (¬x = s))).length ≤ sr.length :=
              List.length_filter_le _ _
            simp only [S', List.filter_cons, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have har : a ∈ sr := ha.resolve_left (Ne.symm hsa)
            have hih := ihs har
            simp only [S', List.filter_cons, ne_eq, hsa, not_false_eq_true, decide_true,
              ↓reduceIte, List.length_cons] at hih ⊢
            omega
      have hsub : total rest (fun x => @ite Nat (x ∈ S) (dec x) 1 0) =
          total rest (fun x => if x ∈ S' then 1 else 0) := by
        apply total_congr; intro x hx
        have hxa : x ≠ a := fun eq => hnd.1 (eq ▸ hx)
        have hiff : x ∈ S ↔ x ∈ S' := by simp [S', hxa]
        cases h : dec x with
        | isTrue hxS => simp only [hxS, hiff.mp hxS, ↓reduceIte]
        | isFalse hxS =>
          have hxS' : x ∉ S' := fun h' => hxS (hiff.mpr h')
          simp only [hxS, hxS', ↓reduceIte]
      rw [hsub]
      have := @ih S' hnd.2 (fun x => inferInstance)
      omega
    · have hite : @ite Nat (a ∈ S) (dec a) 1 0 = 0 := by
        cases h : dec a with
        | isTrue ht => exact False.elim (ha ht)
        | isFalse _ => rfl
      rw [hite, Nat.zero_add]
      exact @ih S hnd.2 dec

private theorem slice_G_sum_le (G : Graph V) (H : Graph W) (S : List (V × W)) :
    total H.verts (fun y => (G.verts.filter (fun x => decide ((x, y) ∈ S))).length) ≤ S.length := by
  have h1 : total H.verts (fun y => (G.verts.filter (fun x => decide ((x, y) ∈ S))).length) =
      total (Cart G H).verts (fun p => if p ∈ S then 1 else 0) := by
    have h2 : total H.verts (fun y => (G.verts.filter (fun x => decide ((x, y) ∈ S))).length) =
        total H.verts (fun y => total G.verts (fun x => if (x, y) ∈ S then 1 else 0)) := by
      apply total_congr; intro y _; exact filter_len_eq_total_prop _ _
    rw [h2]
    exact (mass_cart_eq_sum_fibres G H (fun p => if p ∈ S then 1 else 0)).symm
  rw [h1]
  exact total_mem_le_length (Cart G H).verts S (Cart G H).nodup

private theorem slice_H_sum_le (G : Graph V) (H : Graph W) (S : List (V × W)) :
    total G.verts (fun x => (H.verts.filter (fun y => decide ((x, y) ∈ S))).length) ≤ S.length := by
  have h1 : total G.verts (fun x => (H.verts.filter (fun y => decide ((x, y) ∈ S))).length) =
      total H.verts (fun y => (G.verts.filter (fun x => decide ((x, y) ∈ S))).length) := by
    have hG : ∀ x, (H.verts.filter (fun y => decide ((x, y) ∈ S))).length =
        total H.verts (fun y => if (x, y) ∈ S then 1 else 0) :=
      fun x => filter_len_eq_total_prop _ _
    have hH : ∀ y, (G.verts.filter (fun x => decide ((x, y) ∈ S))).length =
        total G.verts (fun x => if (x, y) ∈ S then 1 else 0) :=
      fun y => filter_len_eq_total_prop _ _
    rw [total_congr (fun x _ => hG x), total_congr (fun y _ => hH y)]
    exact transpose G.verts H.verts (fun y x => if (x, y) ∈ S then 1 else 0)
  rw [h1]
  exact slice_G_sum_le G H S

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    obtain ⟨b, hbr, hfb⟩ := List.mem_map.mp hm
    exact hnd.1 ((hinj b a hfb) ▸ hbr)

private theorem disjoint_fibres_sum_le (G : Graph V) (H : Graph W) (S : List (V × W))
    (x : V) (y : W) (hnot : (x, y) ∉ S) :
    (G.verts.filter (fun a => decide ((a, y) ∈ S))).length +
    (H.verts.filter (fun b => decide ((x, b) ∈ S))).length ≤ S.length := by
  let LG := (G.verts.filter (fun a => decide ((a, y) ∈ S))).map (fun a => (a, y))
  let LH := (H.verts.filter (fun b => decide ((x, b) ∈ S))).map (fun b => (x, b))
  have hndG : LG.Nodup :=
    nodup_map_inj (fun _ _ h => (Prod.mk.inj h).1) (G.nodup.filter _)
  have hndH : LH.Nodup :=
    nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) (H.nodup.filter _)
  have hdisj : ∀ p ∈ LG, p ∉ LH := by
    intro p hpG hpH
    simp only [LG, List.mem_map, List.mem_filter, decide_eq_true_eq] at hpG
    simp only [LH, List.mem_map, List.mem_filter, decide_eq_true_eq] at hpH
    obtain ⟨a, ⟨_, haS⟩, rfl⟩ := hpG
    obtain ⟨b, ⟨_, _⟩, heq⟩ := hpH
    have ⟨hax, _⟩ := Prod.mk.inj heq
    rw [← hax] at haS
    exact hnot haS
  have hnd : (LG ++ LH).Nodup :=
    List.nodup_append.mpr ⟨hndG, hndH, fun p hpG q hpH eq => hdisj p hpG (eq ▸ hpH)⟩
  have htot : total (LG ++ LH) (fun p => if p ∈ S then 1 else 0) = (LG ++ LH).length := by
    rw [← Nat.mul_one (LG ++ LH).length, ← total_const]
    apply total_congr; intro p hp
    simp only [List.mem_append, LG, LH, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨a, ⟨_, haS⟩, rfl⟩ | ⟨b, ⟨_, hbS⟩, rfl⟩
    · simp [haS]
    · simp [hbS]
  have hle : total (LG ++ LH) (fun p => if p ∈ S then 1 else 0) ≤ S.length :=
    total_mem_le_length (LG ++ LH) S hnd
  rw [htot, List.length_append, List.length_map, List.length_map] at hle
  exact hle

/-- **Universal Cartesian Product Connectivity Theorem (`κ(G □ H) ≥ κ(G) + κ(H)`):**
    For ALL `κG`-connected `G` and `κH`-connected `H` with `1 ≤ κG` and `1 ≤ κH`,
    `Cart G H` is `(κG + κH)`-vertex-connected! -/
theorem cart_k_connected {G : Graph V} {H : Graph W} {κG κH : Nat}
    (hG : IsKConnected G κG) (hH : IsKConnected H κH) (hkG : 1 ≤ κG) (hkH : 1 ≤ κH) :
    IsKConnected (Cart G H) (κG + κH) := by
  refine ⟨?_, ?_⟩
  · have hordG : κG + 1 ≤ G.order := hG.1
    have hordH : κH + 1 ≤ H.order := hH.1
    have hprod : (Cart G H).order = G.order * H.order := by
      have h1 := mass_cart_eq_sum_fibres G H (fun _ => 1)
      unfold mass at h1
      have hfib : ∀ w, total G.verts (fibre (fun _ : V × W => 1) w) = G.verts.length := by
        intro w; change total G.verts (fun _ => 1) = G.verts.length
        rw [total_const, Nat.mul_one]
      rw [total_const, Nat.mul_one, total_congr (fun w _ => hfib w), total_const] at h1
      unfold Graph.order
      rw [h1, Nat.mul_comm]
    rw [hprod]
    have hmul := Nat.mul_le_mul hordG hordH
    have hexp : (κG + 1) * (κH + 1) = κG * κH + κG + κH + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hpos : 1 ≤ κG * κH := Nat.mul_pos hkG hkH
    omega
  · intro S hSlen u v hu hv
    let SG : W → List V := fun y => G.verts.filter (fun x => decide ((x, y) ∈ S))
    let TH : V → List W := fun x => H.verts.filter (fun y => decide ((x, y) ∈ S))
    have hSG_sum : total H.verts (fun y => (SG y).length) ≤ S.length := slice_G_sum_le G H S
    have hTH_sum : total G.verts (fun x => (TH x).length) ≤ S.length := slice_H_sum_le G H S
    -- Step 1: Every good G-fibre contains a vertex (a, y) ∉ S whose H-fibre is also good.
    have hgoodG_to_H : ∀ y : W, (SG y).length < κG →
        ∃ a : V, (a, y) ∉ S ∧ (TH a).length < κH := by
      intro y hSy
      apply Classical.byContradiction; intro hno
      have hlb : total G.verts (fun a => if (a, y) ∈ S then 1 else κH) ≤
          total G.verts (fun a => (TH a).length) := by
        apply total_le_total; intro a _
        by_cases haS : (a, y) ∈ S
        · simp only [haS, ↓reduceIte]
          have hmem : y ∈ TH a := by simp [TH, H.complete y, haS]
          exact List.length_pos_of_mem hmem
        · simp only [haS, ↓reduceIte]
          exact Nat.le_of_not_gt fun hlt => hno ⟨a, haS, hlt⟩
      have hcnt : total G.verts (fun a => if (a, y) ∈ S then 1 else κH) =
          (SG y).length + (G.order - (SG y).length) * κH := by
        have hlenG : (SG y).length = total G.verts (fun a => if (a, y) ∈ S then 1 else 0) :=
          filter_len_eq_total_prop _ _
        have hleG : (SG y).length ≤ G.order := List.length_filter_le _ _
        have hmul1 : (G.order - (SG y).length) * κH =
            total G.verts (fun a => if (a, y) ∈ S then 0 else κH) := by
          have hsum : total G.verts (fun a => if (a, y) ∈ S then κH else 0) +
              total G.verts (fun a => if (a, y) ∈ S then 0 else κH) = G.order * κH := by
            unfold Graph.order; rw [← total_add, ← total_const]
            apply total_congr; intro a _; split <;> simp
          have h1 : total G.verts (fun a => if (a, y) ∈ S then κH else 0) = (SG y).length * κH := by
            rw [hlenG, Nat.mul_comm, ← total_scale_left]
            apply total_congr; intro a _; split <;> simp
          have h2 : (SG y).length * κH + (G.order - (SG y).length) * κH = G.order * κH := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hleG]
          omega
        rw [hmul1, hlenG, ← total_add]
        apply total_congr; intro a _; split <;> simp
      have hge2 : 2 ≤ G.order - (SG y).length := by have := hG.1; omega
      have hmul_ge : (G.order - (SG y).length) * κH ≥ (G.order - (SG y).length) + 2 * (κH - 1) := by
        have h1 : (G.order - (SG y).length) * κH =
            (G.order - (SG y).length) + (G.order - (SG y).length) * (κH - 1) := by
          have := (Nat.mul_add (G.order - (SG y).length) 1 (κH - 1)).symm
          rw [Nat.mul_one, show 1 + (κH - 1) = κH by omega] at this; exact this.symm
        have h2 := Nat.mul_le_mul_right (κH - 1) hge2
        omega
      have hleG : (SG y).length ≤ G.order := List.length_filter_le _ _
      have := hG.1
      omega
    -- Step 2: Every vertex p ∉ S connects in (G □ H) - S to some vertex in a good H-fibre.
    have hto_goodH : ∀ p : V × W, p ∉ S →
        ∃ q : V × W, q ∉ S ∧ (TH q.1).length < κH ∧ WalkAvoid (Cart G H) S p q := by
      rintro ⟨x, y⟩ hp
      by_cases hTx : (TH x).length < κH
      · exact ⟨(x, y), hp, hTx, .refl hp⟩
      · have hdisj : (SG y).length + (TH x).length ≤ S.length := disjoint_fibres_sum_le G H S x y hp
        have hSy : (SG y).length < κG := by omega
        obtain ⟨a, haS, hTa⟩ := hgoodG_to_H y hSy
        have hxa : x ∉ SG y := by simp [SG, hp]
        have ha' : a ∉ SG y := by simp [SG, haS]
        have hwG := hG.2 (SG y) hSy x a hxa ha'
        exact ⟨(a, y), haS, hTa, walkAvoid_lift_G H S y hwG⟩
    -- Step 3: Any two vertices in good H-fibres connect in (G □ H) - S.
    have hconn_goodH : ∀ p1 p2 : V × W, p1 ∉ S → p2 ∉ S →
        (TH p1.1).length < κH → (TH p2.1).length < κH → WalkAvoid (Cart G H) S p1 p2 := by
      rintro ⟨a1, y1⟩ ⟨a2, y2⟩ hp1 hp2 hT1 hT2
      by_cases haeq : a1 = a2
      · subst haeq
        have hy1' : y1 ∉ TH a1 := by simp [TH, hp1]
        have hy2' : y2 ∉ TH a1 := by simp [TH, hp2]
        exact walkAvoid_lift_H G S a1 (hH.2 (TH a1) hT1 y1 y2 hy1' hy2')
      · by_cases hex : ∃ b : W, (a1, b) ∉ S ∧ (a2, b) ∉ S ∧ (SG b).length < κG
        · obtain ⟨b, hb1, hb2, hSb⟩ := hex
          have hw1 := walkAvoid_lift_H G S a1
            (hH.2 (TH a1) hT1 y1 b (by simp [TH, hp1]) (by simp [TH, hb1]))
          have hw2 := walkAvoid_lift_G H S b
            (hG.2 (SG b) hSb a1 a2 (by simp [SG, hb1]) (by simp [SG, hb2]))
          have hw3 := walkAvoid_lift_H G S a2
            (hH.2 (TH a2) hT2 b y2 (by simp [TH, hb2]) (by simp [TH, hp2]))
          exact walkAvoid_cart_trans hw1 (walkAvoid_cart_trans hw2 hw3)
        · -- No single good G-fibre misses both a1 and a2.
          -- First: EVERY G-fibre must be good (otherwise some b* has |SG b*| ≥ κG, giving |S| ≥ κG + |H| - 1 ≥ κG + κH).
          have hall_goodG : ∀ b : W, (SG b).length < κG := by
            intro b0
            apply Classical.byContradiction; intro hbad
            have hge : κG ≤ (SG b0).length := Nat.le_of_not_gt hbad
            have hlb : total H.verts (fun b => if b = b0 then κG else 1) ≤
                total H.verts (fun b => (SG b).length) := by
              apply total_le_total; intro b _
              by_cases hbb : b = b0
              · subst hbb; simp [hge]
              · simp only [hbb, ↓reduceIte]
                by_cases h1 : (a1, b) ∈ S
                · have hmem : a1 ∈ SG b := by
                    simp only [SG, List.mem_filter, decide_eq_true_eq]; exact ⟨G.complete a1, h1⟩
                  exact List.length_pos_of_mem hmem
                · by_cases h2 : (a2, b) ∈ S
                  · have hmem : a2 ∈ SG b := by
                      simp only [SG, List.mem_filter, decide_eq_true_eq]; exact ⟨G.complete a2, h2⟩
                    exact List.length_pos_of_mem hmem
                  · have hbig : κG ≤ (SG b).length :=
                      Nat.le_of_not_gt fun hlt => hex ⟨b, h1, h2, hlt⟩
                    omega
            have hsum_eq : total H.verts (fun b => if b = b0 then κG else 1) = κG + (H.order - 1) := by
              have h1 : total H.verts (fun b => if b = b0 then κG else 0) = κG := by
                have hm := mass_single H b0 κG; unfold mass single at hm; exact hm
              have h2 : total H.verts (fun b => if b = b0 then 0 else 1) + 1 = H.order := by
                have hs1 : total H.verts (fun b => if b = b0 then 1 else 0) = 1 := by
                  have hm := mass_single H b0 1; unfold mass single at hm; exact hm
                have hadd : total H.verts (fun b => if b = b0 then 0 else 1) +
                    total H.verts (fun b => if b = b0 then 1 else 0) = H.order := by
                  unfold Graph.order
                  rw [← total_add, ← Nat.mul_one H.verts.length, ← total_const]
                  apply total_congr; intro b _; split <;> simp
                omega
              have h3 : total H.verts (fun b => if b = b0 then κG else 1) =
                  total H.verts (fun b => if b = b0 then κG else 0) +
                  total H.verts (fun b => if b = b0 then 0 else 1) := by
                rw [← total_add]; apply total_congr; intro b _; split <;> simp
              have hordH := hH.1
              omega
            have hordH := hH.1
            omega
          -- Since all G-fibres are good, every b ∈ H lies in TH a1 ∪ TH a2, so |TH a1| + |TH a2| ≥ |H|.
          have hT12 : H.order ≤ (TH a1).length + (TH a2).length := by
            have h1 : (TH a1).length = total H.verts (fun b => if (a1, b) ∈ S then 1 else 0) :=
              filter_len_eq_total_prop _ _
            have h2 : (TH a2).length = total H.verts (fun b => if (a2, b) ∈ S then 1 else 0) :=
              filter_len_eq_total_prop _ _
            unfold Graph.order
            rw [h1, h2, ← total_add, ← Nat.mul_one H.verts.length, ← total_const]
            apply total_le_total; intro b _
            by_cases hb1 : (a1, b) ∈ S
            · simp [hb1]
            · by_cases hb2 : (a2, b) ∈ S
              · simp [hb1, hb2]
              · exact False.elim (hex ⟨b, hb1, hb2, hall_goodG b⟩)
          -- Hence some third vertex x* ∈ G \ {a1, a2} has TH x* = [] (completely S-free H-fibre!).
          have hex_free : ∃ x : V, x ≠ a1 ∧ x ≠ a2 ∧ (TH x).length = 0 := by
            apply Classical.byContradiction; intro hno
            have hlb : (TH a1).length + (TH a2).length + (G.order - 2) ≤
                total G.verts (fun x => (TH x).length) := by
              have hsum1 : total G.verts (fun x => if x = a1 then (TH a1).length
                  else if x = a2 then (TH a2).length else 1) ≤
                  total G.verts (fun x => (TH x).length) := by
                apply total_le_total; intro x _
                by_cases x1 : x = a1
                · subst x1; simp
                · by_cases x2 : x = a2
                  · subst x2; simp [x1]
                  · simp only [x1, x2, ↓reduceIte]
                    by_cases h0 : (TH x).length = 0
                    · exact False.elim (hno ⟨x, x1, x2, h0⟩)
                    · omega
              have heval : total G.verts (fun x => if x = a1 then (TH a1).length
                  else if x = a2 then (TH a2).length else 1) =
                  (TH a1).length + (TH a2).length + (G.order - 2) := by
                have ha1m : total G.verts (fun x => if x = a1 then (TH a1).length else 0) = (TH a1).length := by
                  have hm := mass_single G a1 (TH a1).length; unfold mass single at hm; exact hm
                have ha2m : total G.verts (fun x => if x = a2 then (TH a2).length else 0) = (TH a2).length := by
                  have hm := mass_single G a2 (TH a2).length; unfold mass single at hm; exact hm
                have hrest : total G.verts (fun x => if x = a1 then 0 else if x = a2 then 0 else 1) + 2 = G.order := by
                  have h1 : total G.verts (fun x => if x = a1 then 1 else 0) = 1 := by
                    have hm := mass_single G a1 1; unfold mass single at hm; exact hm
                  have h2 : total G.verts (fun x => if x = a2 then 1 else 0) = 1 := by
                    have hm := mass_single G a2 1; unfold mass single at hm; exact hm
                  unfold Graph.order
                  rw [← Nat.mul_one G.verts.length, ← total_const]
                  have hadd : total G.verts (fun x => if x = a1 then 0 else if x = a2 then 0 else 1) +
                      total G.verts (fun x => if x = a1 then 1 else 0) +
                      total G.verts (fun x => if x = a2 then 1 else 0) =
                      total G.verts (fun _ => 1) := by
                    rw [← total_add, ← total_add]
                    apply total_congr; intro x _
                    by_cases x1 : x = a1
                    · subst x1; simp [haeq]
                    · by_cases x2 : x = a2
                      · subst x2; simp [Ne.symm haeq]
                      · simp [x1, x2]
                  rw [h1, h2] at hadd; omega
                have hsplit : total G.verts (fun x => if x = a1 then (TH a1).length
                    else if x = a2 then (TH a2).length else 1) =
                    total G.verts (fun x => if x = a1 then (TH a1).length else 0) +
                    total G.verts (fun x => if x = a2 then (TH a2).length else 0) +
                    total G.verts (fun x => if x = a1 then 0 else if x = a2 then 0 else 1) := by
                  rw [← total_add, ← total_add]
                  apply total_congr; intro x _
                  by_cases x1 : x = a1
                  · subst x1; simp [haeq]
                  · by_cases x2 : x = a2
                    · subst x2; simp [Ne.symm haeq]
                    · simp [x1, x2]
                have hordG := hG.1
                omega
              omega
            have hordG := hG.1; have hordH := hH.1
            omega
          obtain ⟨x, _, _, hTx0⟩ := hex_free
          have hx_free : ∀ b : W, (x, b) ∉ S := by
            intro b hb
            have hpos := List.length_pos_of_mem (show b ∈ TH x by simp [TH, H.complete b, hb])
            omega
          have hw1 := walkAvoid_lift_G H S y1
            (hG.2 (SG y1) (hall_goodG y1) a1 x (by simp [SG, hp1]) (by simp [SG, hx_free y1]))
          have hw2 := walkAvoid_lift_H G S x
            (hH.2 (TH x) (by omega) y1 y2 (by simp [TH, hx_free y1]) (by simp [TH, hx_free y2]))
          have hw3 := walkAvoid_lift_G H S y2
            (hG.2 (SG y2) (hall_goodG y2) x a2 (by simp [SG, hx_free y2]) (by simp [SG, hp2]))
          exact walkAvoid_cart_trans hw1 (walkAvoid_cart_trans hw2 hw3)
    obtain ⟨q1, hq1S, hq1T, hwu⟩ := hto_goodH u hu
    obtain ⟨q2, hq2S, hq2T, hwv⟩ := hto_goodH v hv
    exact walkAvoid_cart_trans hwu (walkAvoid_cart_trans (hconn_goodH q1 q2 hq1S hq2S hq1T hq2T)
      (walkAvoid_cart_symm hwv))

/-- **Universal Strong Product Connectivity Theorem (`κ(G ⊠ H) ≥ κ(G) + κ(H)`):** -/
theorem strong_k_connected {G : Graph V} {H : Graph W} {κG κH : Nat}
    (hG : IsKConnected G κG) (hH : IsKConnected H κH) (hkG : 1 ≤ κG) (hkH : 1 ≤ κH) :
    IsKConnected (Strong G H) (κG + κH) := by
  have hc := cart_k_connected hG hH hkG hkH
  refine ⟨hc.1, fun S hS u v hu hv => ?_⟩
  have hw := hc.2 S hS u v hu hv
  clear hu hv
  induction hw with
  | refl hx => exact .refl hx
  | step hx e _ ih => exact .step hx (.inl e) ih

/-- **Universal Cartesian Product Zero Forcing (`κG + κH + 1 ≤ zeroCount`):** -/
theorem cart_zero_lower {G : Graph V} {H : Graph W} {κG κH : Nat}
    (hG : IsKConnected G κG) (hH : IsKConnected H κH) (hkG : 1 ≤ κG) (hkH : 1 ≤ κH)
    {C : Board (V × W)} {p : V × W} (hfail : ¬ Solves (Cart G H) C p) {x : V × W} (h2 : 2 ≤ C x) :
    κG + κH + 1 ≤ zeroCount (Cart G H) C :=
  k_connected_zero_lower (cart_k_connected hG hH hkG hkH) hfail h2

/-- **Universal Strong Product Zero Forcing (`κG + κH + 1 ≤ zeroCount`):** -/
theorem strong_zero_lower {G : Graph V} {H : Graph W} {κG κH : Nat}
    (hG : IsKConnected G κG) (hH : IsKConnected H κH) (hkG : 1 ≤ κG) (hkH : 1 ≤ κH)
    {C : Board (V × W)} {p : V × W} (hfail : ¬ Solves (Strong G H) C p) {x : V × W} (h2 : 2 ≤ C x) :
    κG + κH + 1 ≤ zeroCount (Strong G H) C :=
  k_connected_zero_lower (strong_k_connected hG hH hkG hkH) hfail h2

end ProductConnectivity

end Prepub.ZeroCascade
