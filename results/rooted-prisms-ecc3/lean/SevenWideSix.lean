import SevenWideHub

/-! # The bounded exception is closed
    In `WideSix` the donor `B` and the fill-free board `D = B + floor(A/2)` have half sums that
    differ by one, so they differ in parity class at one site `y`. `one_short` wins unless every
    pile of `B` has a `B`-even neighbour, and only `y` can be one. So `y` is next to every pile. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- **One-copy closure from a hub.** Six pairs, four even sites, fill free, price `n`, no win of
    eight or fewer, and an odd single next to every pile: the board delivers two. -/
theorem six_of_hub (d : Within G r) (k : IsKConnected G 2) (up : HasRootedUpper G r 1 G.order)
    {D : Board V} (r0 : D r = 0) (ff : ∀ x y, 2 ≤ D x → G.adj x y → D y % 2 = 1)
    (co : Costly G r D) (ev : evenCount G D = 4) (six : pairSum G D = 6) {y : V} (one : D y = 1)
    (hub : ∀ x, 2 ≤ D x → G.adj x y) : Delivers G D r 2 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨g⟩ := geom_of_hub d k r0 ff no (fun W le m win => by have := co W le win; omega)
    ev six one hub
  by_cases hM : ∃ z, G.adj z r ∧ ¬ g.Ban z ∧ ∃ l, WalkLen g.H_noE g.v₀ z l
  · exact g.case2 up no hM
  · exact g.case1 up no hM

theorem half_total (C : Board V) :
    total G.verts (fun v => (C v + 1) / 2) = oddCount G C + pairSum G C := by
  unfold oddCount pairSum
  rw [filter_len_eq_total_prop,← total_add]
  exact total_congr fun v _ => by by_cases h : C v % 2 = 1 <;> simp [h] <;> omega

theorem two_terms {g : V → Nat} {y z : V} (ne : y ≠ z) : g y + g z ≤ total G.verts g := by
  have a := total_ite_eq G.nodup (G.complete y) (g y)
  have b := total_ite_eq G.nodup (G.complete z) (g z)
  rw [← a,← b,← total_add]
  refine total_le_total fun v _ => ?_
  by_cases e : v = y
  · subst e; simp [ne]
  · by_cases e' : v = z
    · subst e'; simp [e]
    · simp [e,e']

/-- **The hub of the exception.** -/
theorem six_hub (c : Connected G) (d : Within G r) {A B : Board V}
    (pn : piRooted G c r 1 = G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (q : oddCount G B + pairSum G B = piRooted G c r 1 + 1)
    (six : pairSum G (addBoard B (halfFloor A)) = 6)
    (ev : evenCount G (addBoard B (halfFloor A)) = 4)
    (ff : ∀ x y, 2 ≤ addBoard B (halfFloor A) x → G.adj x y →
      addBoard B (halfFloor A) y % 2 = 1) :
    ∃ y, addBoard B (halfFloor A) y = 1 ∧ ∀ x, 2 ≤ addBoard B (halfFloor A) x → G.adj x y := by
  have up := (piRooted_spec G c r 1).1
  have no := drop_fails bad
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  generalize eD : addBoard B (halfFloor A) = D at *
  have mB := mass_eq_two_pairSum_add_odd G B
  have oD := evenCount_add_oddCount G D
  have oB := evenCount_add_oddCount G B
  -- piles of `D` are odd
  have odd : ∀ x, 2 ≤ D x → D x % 2 = 1 := by
    intro x pile
    apply Classical.byContradiction
    intro z
    have a := pair_less_even (G := G) (C := D) (x := x) (by omega) (by omega)
    have b := mass_less (G := G) (X := D) (x := x) (by omega)
    have t := mass_eq_two_pairSum_add_odd G (less D x 1)
    have t' := mass_eq_two_pairSum_add_odd G D
    have := fill_free_pairs c d (C := less D x 1) (s := 2) (fun u v p e => by
        have pu : 2 ≤ D u := Nat.le_trans p (less_le u)
        have od := ff u v pu e
        by_cases vx : v = x
        · subst vx; omega
        · simp only [less,if_neg vx]; exact od)
      (by omega) (by omega) (fun h => no (delivers_mono G less_le h))
    omega
  -- the half sums differ by one
  let g : V → Nat := fun v => (D v + 1) / 2 - (B v + 1) / 2
  have tg : total G.verts g = 1 := by
    have h1 := half_total (G := G) D
    have h2 := half_total (G := G) B
    have h3 : total G.verts (fun v => (B v + 1) / 2) + total G.verts g =
        total G.verts (fun v => (D v + 1) / 2) := by
      rw [← total_add]
      refine total_congr fun v _ => ?_
      have := le v
      simp only [g]; omega
    omega
  have uniq : ∀ u v, 1 ≤ g u → 1 ≤ g v → u = v := by
    intro u v a b
    apply Classical.byContradiction
    intro ne
    have := two_terms (G := G) (g := g) ne
    omega
  have small : ∀ v, g v ≤ 1 := by
    intro v
    have := le_total_of_mem (f := g) (G.complete v)
    omega
  -- every pile of `B` is next to a site where the parity changes
  have near : ∀ x, 2 ≤ B x → ∃ y, G.adj x y ∧ B y % 2 = 0 ∧ 1 ≤ g y := by
    intro x pile
    obtain ⟨y,a,e,_⟩ := critical (A := A) up (by omega) bad pile
    have od := ff x y (Nat.le_trans pile (le x)) a
    have := le y
    exact ⟨y,a,e,by simp only [g]; omega⟩
  have ex : ∃ x, 2 ≤ B x := by
    apply Classical.byContradiction
    intro z
    have : pairSum G B = 0 := total_zero_of_all_zero fun x _ => by
      have : B x < 2 := Nat.lt_of_not_ge fun h => z ⟨x,h⟩
      omega
    omega
  obtain ⟨x0,p0⟩ := ex
  obtain ⟨y,a0,e0,g0⟩ := near x0 p0
  have by0 : B y = 0 := by
    apply Classical.byContradiction
    intro z
    obtain ⟨y',a,_,g'⟩ := near y (by omega)
    exact G.irrefl y (uniq y' y g' g0 ▸ a)
  have od := ff x0 y (Nat.le_trans p0 (le x0)) a0
  have dy : D y = 1 := by
    have := small y
    simp only [g,by0] at this
    omega
  refine ⟨y,dy,fun x pile => ?_⟩
  by_cases h : 2 ≤ B x
  · obtain ⟨y',a,_,g'⟩ := near x h
    exact uniq y' y g' g0 ▸ a
  · have ox := odd x pile
    have : x = y := uniq x y (by simp only [g]; omega) g0
    subst this
    omega

/-- **`WideSix` holds.** -/
theorem wideSix : WideSix := by
  intro V _ G c r d k _ pn A B big q _ _ six ev ff sat
  obtain ⟨y,one,hub⟩ := six_hub c d pn big sat.1 q six ev ff
  have up := (piRooted_spec G c r 1).1
  have no := drop_fails sat.1
  have o := evenCount_add_oddCount G (addBoard B (halfFloor A))
  have m := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have co := costly_of_big up (by omega) no
  exact no (six_of_hub d k (pn ▸ up) (costly_root co) ff co ev six one hub)

/-- **`Wide` from the surplus-one law alone.** -/
theorem wide_of_leanOne (one : LeanOne) : Wide := wide_of_one one wideSix

theorem wide_of_seven_and_piles (seven : LeanSeven) (piles : OnePiles) : Wide :=
  wide_of_leanOne (one_iff_seven_and_piles.2 ⟨seven,piles⟩)

theorem goal_of_leanOne (one : LeanOne) (core : Core5) : Goal := goal_of_one one wideSix core
end Seven
#print axioms Seven.six_of_hub
#print axioms Seven.wideSix
#print axioms Seven.wide_of_leanOne
#print axioms Seven.wide_of_seven_and_piles
#print axioms Seven.goal_of_leanOne
