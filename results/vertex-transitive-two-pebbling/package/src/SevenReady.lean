import SevenSurplus

/-! Multi-step zero-loss locking (`ZeroLift.Wins`), Ready-avoidance for receivers,
    and the sharpened exact reduction `Seven.sharp2` for the rooted prism theorem. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. ZeroLift Prism Bridge and Pair-Sum Invariance -/

omit [DecidableEq V] in
theorem zeroLossStep_pairSum {B E : Board V} (s : ZeroLossStep G B E) :
    pairSum G E = pairSum G B := by
  classical
  obtain ⟨u, v, a, hu2, hvodd, hu, hv, hrest⟩ := s
  have hne : u ≠ v := ne a
  unfold pairSum
  have hadd_u : total G.verts (fun w => if w = u then 1 else 0) = 1 :=
    total_ite_eq G.nodup (G.complete u) 1
  have hadd_v : total G.verts (fun w => if w = v then 1 else 0) = 1 :=
    total_ite_eq G.nodup (G.complete v) 1
  have h1 : total G.verts (fun w => E w / 2 + if w = u then 1 else 0) =
      total G.verts (fun w => B w / 2 + if w = v then 1 else 0) := by
    apply total_congr
    intro w _
    by_cases hwu : w = u
    · subst w; simp [hne]; omega
    by_cases hwv : w = v
    · subst w; simp [hwu]; omega
    simp [hwu, hwv, hrest w hwu hwv]
  rw [total_add, total_add, hadd_u, hadd_v] at h1
  omega

omit [DecidableEq V] in
theorem zeroLossReach_pairSum {B E : Board V} (h : ZeroLossReach G B E) :
    pairSum G E = pairSum G B := by
  induction h with
  | refl => rfl
  | tail _ s ih => rw [zeroLossStep_pairSum s, ih]

/-- `ZeroLift.Wins` implies solving the two-layer prism board. -/
theorem zeroLift_wins_prism {A B : Board V} (h : ZeroLift.Wins G r A B) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  obtain ⟨E, hr, hs⟩ := h
  exact cross_after (zeroLossReach_to_reach hr) hs

/-! ## 2. Multi-Step Zero-Loss Locking (all graphs) -/

/-- **Multi-step Zero-Loss Locking:**
    One pebble short of the price (`p ≤ |A| + P(B) + 1`), if `ZeroLift.Wins G r A B` fails,
    then for EVERY board `E` zero-loss reachable from `B` and EVERY pair site `x` of `E`,
    there is a neighbor `y ∼ x` that is EVEN in `E` and through which the extra pebble exits
    to solve `G` at `r`. -/
theorem locked_zl {p : Nat} {A B E : Board V} (up : HasRootedUpper G r 1 p)
    (size : p ≤ mass G A + pairSum G B + 1)
    (bad : ¬ ZeroLift.Wins G r A B)
    (hr : ZeroLossReach G B E) {x : V} (pair : 2 ≤ E x) :
    ∃ y, G.adj x y ∧ E y % 2 = 0 ∧
      Solves G (addBoard A (addBoard (less (halfFloor E) x 1) (single y 1))) r := by
  have hp_eq : pairSum G E = pairSum G B := zeroLossReach_pairSum hr
  let R := addBoard A (less (halfFloor E) x 1)
  have hwhole : addBoard (less (halfFloor E) x 1) (single x 1) = halfFloor E := by
    funext u; unfold addBoard less single halfFloor; split
    · next e => subst e; omega
    · rfl
  have htotal : mass G R + 1 = mass G A + pairSum G E := by
    have hsum := mass_add G (less (halfFloor E) x 1) (single x 1)
    rw [hwhole, mass_single] at hsum
    have hall : mass G R = mass G A + mass G (less (halfFloor E) x 1) := mass_add G _ _
    have hpairs : mass G (halfFloor E) = pairSum G E := rfl
    omega
  have hwin : Solves G (addBoard R (single x 2)) r := by
    apply up
    rw [mass_add, mass_single]
    omega
  rcases greedy (x := x) (by simp only [addBoard, single, ite_true]; omega) hwin with h | ⟨y, a, h⟩
  · exfalso
    apply bad
    refine ⟨E, hr, solves_mono _ (fun u => ?_) h⟩
    by_cases hux : u = x
    · subst u; simp [R, addBoard, less, single, halfFloor]; omega
    · simp [R, addBoard, less, single, hux]
  · have hne : x ≠ y := ne a
    have hs : Solves G (addBoard A (addBoard (less (halfFloor E) x 1) (single y 1))) r := by
      refine solves_mono _ (fun u => ?_) h
      by_cases hux : u = x
      · subst u; simp [R, addBoard, less, single, hne]
      by_cases huy : u = y
      · subst u; simp [R, addBoard, less, single, hne.symm]; omega
      · simp [R, addBoard, less, single, hux, huy]
    refine ⟨y, a, ?_, hs⟩
    apply Classical.byContradiction
    intro hodd
    let E' : Board V := fun u => if u = x then E x - 2 else if u = y then E y + 1 else E u
    have hstep : ZeroLossStep G E E' :=
      ⟨x, y, a, pair, by omega, by simp [E']; omega, by simp [E', Ne.symm hne],
        fun u hux huy => by simp [E', hux, huy]⟩
    have hhalf : halfFloor E' = addBoard (less (halfFloor E) x 1) (single y 1) := by
      funext u
      simp only [E', halfFloor, addBoard, less, single]
      by_cases hux : u = x
      · subst hux; simp [hne]; omega
      by_cases huy : u = y
      · subst huy; simp [hux]; omega
      simp [hux, huy]
    exact bad ⟨E', .tail hr hstep, hhalf ▸ hs⟩

/-- Winning form of `locked_zl`: if ANY zero-loss reachable board `E` from `B` has a pair site `x`
    whose neighbors are ALL odd in `E`, then `ZeroLift.Wins` (and hence the prism!) wins
    one pebble short of the price. -/
theorem free_zl {p : Nat} {A B E : Board V} (up : HasRootedUpper G r 1 p)
    (size : p ≤ mass G A + pairSum G B + 1)
    (hr : ZeroLossReach G B E) {x : V} (pair : 2 ≤ E x)
    (hodd : ∀ y, G.adj x y → E y % 2 = 1) :
    ZeroLift.Wins G r A B := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨y, a, heven, _⟩ := locked_zl up size bad hr pair
  have := hodd y a
  omega

/-! ## 3. Ready-Site Avoidance and Closure (all graphs) -/

/-- `Ready` is preserved backward along donor moves. -/
theorem ready_of_reach {B E : Board V} {w : V} (hr : Reach G B E) (h : Ready G r E w) :
    Ready G r B w := by
  obtain ⟨X, hx, hx1, hx0⟩ := reach_lift_fibre G K2Graph 1 hr (two (single w 1) B) (two_one _ _)
  have hsame : X = two (single w 1) E := by
    rw [← layers X, hx1, hx0 0 (by decide), two_zero]
  rw [hsame] at hx
  obtain ⟨Z, hz, hzr⟩ := h
  exact ⟨Z, reach_trans hx hz, hzr⟩

/-- Any site `w` that wins with `B` via `ZeroLift.Wins` is `Ready`. -/
theorem ready_of_zeroLift {B : Board V} {w : V} (h : ZeroLift.Wins G r (single w 1) B) :
    Ready G r B w :=
  zeroLift_wins_prism h

/-- **Ready-Avoidance:** In any losing prism board `(A, B)`, the receiver `A` CANNOT solve
    the root `r` OR any `Ready` site `w` of the donor `B`! -/
theorem receiver_avoids_ready {A B : Board V}
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {w : V} (hw : w = r ∨ Ready G r B w) :
    ¬ Solves G A w := by
  intro hsol
  obtain ⟨A', hrA, hAw⟩ := hsol
  obtain ⟨X, hx, hx0, hx1⟩ := reach_lift_fibre G K2Graph 0 hrA (two A B) (two_zero A B)
  have hsame : X = two A' B := by
    rw [← layers X, hx0, hx1 1 (by decide), two_one]
  rw [hsame] at hx
  rcases hw with rfl | hready
  · exact bad ⟨two A' B, hx, by simpa [two] using hAw⟩
  · have hmono : Solves (Cart G K2Graph) (two A' B) (r, 0) := by
      refine solves_mono _ (two_mono ?_ (leBoard_refl B)) hready
      intro v; unfold single; split
      · next e => subst e; exact hAw
      · exact Nat.zero_le _
    obtain ⟨Z, hz, hzr⟩ := hmono
    exact bad ⟨Z, reach_trans hx hz, hzr⟩

/-! ## 4. Sharpened Reduction `Sharp2` for the rooted prism theorem -/

/-- Extended necessary conditions on a the rooted prism theorem counterexample, combining `Sharp` with:
    - failure of `ZeroLift.Wins` (`PZL-2PP`),
    - `receiver_avoids_ready` (`A` cannot solve `r` or any `Ready` site of `B`),
    - multi-step zero-loss locking `locked_zl` when `s = 1`,
    - no win of cost `≤ 8` inside `B` (and hence `B x ≤ 7`) when `s ≥ 2`. -/
structure Sharp2 (G : Graph V) (c : Connected G) (r : V) (C : Board (V × Fin 2)) : Prop where
  sharp : Sharp G c r C
  no_zl : ¬ ZeroLift.Wins G r (fibre C 0) (fibre C 1)
  avoids : ∀ w, (w = r ∨ Ready G r (fibre C 1) w) → ¬ Solves G (fibre C 0) w
  locked_all : piRooted G c r 1 ≤ mass G (fibre C 0) + pairSum G (fibre C 1) + 1 →
    ∀ E, ZeroLossReach G (fibre C 1) E → ∀ x, 2 ≤ E x →
      ∃ y, G.adj x y ∧ E y % 2 = 0 ∧
        Solves G (addBoard (fibre C 0) (addBoard (less (halfFloor E) x 1) (single y 1))) r
  surplus_two_no_cheap : 2 ≤ halfDeficit G (piRooted G c r 1) (fibre C 1) →
    ∀ W, leBoard W (fibre C 1) → mass G W ≤ 8 → ¬ Solves G W r

theorem sharpen2 (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {C : Board (V × Fin 2)} (t : Sharp G c r C)
    (bad : ¬ Solves (Cart G K2Graph) C (r, 0)) : Sharp2 G c r C := by
  have bad' : ¬ Solves (Cart G K2Graph) (two (fibre C 0) (fibre C 1)) (r, 0) := by
    rwa [layers C]
  have hno_zl : ¬ ZeroLift.Wins G r (fibre C 0) (fibre C 1) :=
    fun h => bad' (zeroLift_wins_prism h)
  refine ⟨t, hno_zl, fun w hw => receiver_avoids_ready bad' hw, ?_, ?_⟩
  · intro hsize E hr x hpair
    exact locked_zl (piRooted_spec G c r 1).1 hsize hno_zl hr hpair
  · intro hs2
    exact no_cheap_surplus_two c d k t.base.donor hs2

/-- Exact reduction of `Seven.Goal` to `Sharp2` boards. -/
theorem sharp2 : Goal ↔
    ∀ (X : Type) [DecidableEq X] (H : Graph X) (g : Connected H) (x : X),
      Within H x → IsKConnected H 2 → ∀ B : Board (X × Fin 2),
      Sharp2 H g x B → Solves (Cart H K2Graph) B (x, 0) := by
  constructor
  · intro h X inst H g x d k B t
    exact sharp.mp h X H g x d k B t.sharp
  · intro h
    apply sharp.mpr
    intro X inst H g x d k B t
    apply Classical.byContradiction
    intro bad
    exact bad (h X H g x d k B (sharpen2 g d k t bad))

end Seven
