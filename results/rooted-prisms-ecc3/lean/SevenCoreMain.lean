import SevenCoreFive

/-! # Intermediate reduction of `Core`

`no_four_even`: no loss with one unit of surplus, five or six donor pairs, no receiver pair and at
most four even donor sites (the root included). Hence in `Core` the price equals the order, and
only `(f, j) = (5, 1)` and `(6, 0)` are left. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- A loss with one unit of surplus is one pebble short. -/
theorem short_of_loss (c : Connected G) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1) :
    Short G r A B (piRooted G c r 1) := by
  have up : HasRootedUpper G r 1 (piRooted G c r 1) := (piRooted_spec G c r 1).1
  have e := mass_eq_two_pairSum_add_odd G B
  refine ⟨up,by omega,bad,?_,B_root_zero up big bad⟩
  apply Nat.eq_zero_of_not_pos
  intro h; exact bad (done0 h)

/-- At most three even donor sites: no loss at all. -/
theorem no_three_even (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1) (pairs : 1 ≤ pairSum G B)
    (three : evenCount G B ≤ 3) : False := by
  have s := short_of_loss c big bad s1
  have some : ∃ x, 2 ≤ B x := by
    apply Classical.byContradiction
    intro no
    have : pairSum G B = 0 := total_zero_of_all_zero (fun v _ => by
      have : ¬ 2 ≤ B v := fun q => no ⟨v,q⟩
      omega)
    omega
  obtain ⟨x,px⟩ := some
  obtain ⟨y,a,e⟩ := fill_needed s.up bad s.size px
  obtain ⟨w,f,o⟩ := fill_hop (G:=G) a px e
  have q := even_ge_three c d hk w (fun h => bad (solves1 h)) (by omega)
  have e1 := evenCount_add_oddCount G B
  have e2 := evenCount_add_oddCount G (hop B x y)
  omega

/-- **Main theorem.** No loss with one unit of surplus, five or six donor pairs, no receiver
    pair, and at most four even donor sites. -/
theorem no_four_even (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1)
    (lo : 5 ≤ pairSum G B) (hi : pairSum G B ≤ 6) (j0 : pairSum G A = 0)
    (four : evenCount G B ≤ 4) : False := by
  have s := short_of_loss c big bad s1
  have one : ∀ v, A v ≤ 1 := by
    intro v
    have : halfFloor A v ≤ pairSum G A := le_total_of_mem (f := halfFloor A) (G.complete v)
    have e : halfFloor A v = A v / 2 := rfl
    omega
  obtain ⟨y,t,x,px⟩ := star_of_four c d hk s rfl (by omega) four (by omega)
  have uniq : ∀ v, 2 ≤ B v → v = x := fun v pv => t.single s one big px pv
  have bx : pairSum G B = B x / 2 := by
    have : halfFloor B = fun v => if v = x then B x / 2 else 0 := by
      funext v
      unfold halfFloor
      by_cases e : v = x
      · rw [if_pos e,e]
      · rw [if_neg e]
        have : ¬ 2 ≤ B v := fun q => e (uniq v q)
        omega
    unfold pairSum
    rw [show (fun v => B v / 2) = fun v => if v = x then B x / 2 else 0 from this]
    exact total_ite_eq G.nodup (G.complete x) _
  have P : Pile G r A B (piRooted G c r 1) x y :=
    ⟨s,t,one,by omega,by omega,uniq,t.odd s one px⟩
  obtain ⟨w0,wr,we⟩ := D1_has_B_even c d hk big bad
  rcases P.shape four wr we with ⟨w,S⟩ | ⟨u,S⟩
  · obtain ⟨z,F⟩ := S.frame P four hk
    have e := mass_eq_two_pairSum_add_odd G B
    by_cases six : 12 ≤ B x
    · exact F.six P six hk (by omega)
    · exact F.five P (by omega) hk (by have := s.size; omega)
        (fun t tr => minimal_D1_sum_le_one d hk below big bad tr)
  · exact S.no P four hk

/-- **`Core` with price above the order.** The whole case `δ = 1` is impossible. -/
theorem core_price_eq_order (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1)
    (lo : 5 ≤ pairSum G B) (hi : pairSum G B ≤ 6) (fj : pairSum G B + pairSum G A ≤ 6) :
    piRooted G c r 1 = G.order := by
  have n := piRooted_ge_order G c r
  have e := evenCount_add_oddCount G B
  apply Classical.byContradiction
  intro ne
  by_cases five : pairSum G B = 5
  · exact no_three_even c d hk big bad s1 (by omega) (by omega)
  · exact no_four_even c d hk below big bad s1 lo hi (by omega) (by omega)

/-- **`Core` with five donor pairs and no receiver pair** is impossible. -/
theorem core_five_needs_receiver_pair (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1)
    (five : pairSum G B = 5) : 1 ≤ pairSum G A := by
  have n := piRooted_ge_order G c r
  have e := evenCount_add_oddCount G B
  apply Classical.byContradiction
  intro no
  exact no_four_even c d hk below big bad s1 (by omega) (by omega) (by omega) (by omega)

/-- What remains of `Core`: price equal to the order, and `(f, j) = (5, 1)` or `(6, 0)`. -/
def Core2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
      oddCount G B + pairSum G B = piRooted G c r 1 + 1 →
      piRooted G c r 1 = G.order →
      (pairSum G B = 5 ∧ pairSum G A = 1) ∨ (pairSum G B = 6 ∧ pairSum G A = 0) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

/-- **Reduction of `Core`.** -/
theorem core_of_core2 (h : Core2) : Core := by
  intro V _ G c r d k below A B big s1 lo hi fj _ _ sat
  have pn := core_price_eq_order c d k below big sat.1 s1 lo hi fj
  refine h V G c r d k below A B big s1 pn ?_ sat
  by_cases five : pairSum G B = 5
  · have := core_five_needs_receiver_pair c d k below big sat.1 s1 five
    omega
  · omega

theorem goal_of_dense_and_core2 (law : DenseTwoFold) (h : Core2) : Goal :=
  goal_of_dense_and_core law (core_of_core2 h)
end Seven
#print axioms Seven.no_four_even
#print axioms Seven.core_price_eq_order
#print axioms Seven.core_five_needs_receiver_pair
#print axioms Seven.core_of_core2
#print axioms Seven.goal_of_dense_and_core2
