import SevenCoreSpare

/-! # The exact remaining statement -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {p : Nat}

/-- `A + floor(B/2)` misses the price in every loss. -/
theorem half_short (up : HasRootedUpper G r 1 p)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) : mass G A + pairSum G B + 1 ≤ p := by
  apply Nat.lt_of_not_ge
  intro h
  have win : Solves G (addBoard A (halfFloor B)) r := by
    apply up; rw [mass_add]; exact h
  obtain ⟨m,f,_⟩ := sourced_flow win
  refine bad (solves_of_biFlow (m0:=m) (m1:=none2) ⟨f.adj,none_adj,f.stop,none_stop,?_,?_,?_⟩)
  · have := f.hit
    simp only [addBoard,halfFloor,out_none,into_none] at *
    omega
  all_goals
    intro v vr
    have := f.bal v vr
    simp only [addBoard,halfFloor,out_none,into_none] at *
    omega

/-- **A loss with one unit of surplus has total exactly twice the price.** -/
theorem loss_exact (c : Connected G) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1) :
    mass G A + mass G B = 2 * piRooted G c r 1 ∧
      mass G A + pairSum G B + 1 = piRooted G c r 1 := by
  have q := half_short (piRooted_spec G c r 1).1 bad
  have e := mass_eq_two_pairSum_add_odd G B
  omega

/-- What is known about a loss that `Core2` still has to exclude. -/
structure Left (G : Graph V) (c : Connected G) (r : V) (A B : Board V) : Prop where
  price : piRooted G c r 1 = G.order
  total : mass G A + mass G B = 2 * G.order
  split : (pairSum G B = 5 ∧ pairSum G A = 1 ∧ evenCount G B = 4) ∨
    (pairSum G B = 6 ∧ pairSum G A = 0 ∧ evenCount G B = 5)
  star : pairSum G B = 5 → ∃ y, Star G r B y
  lone : pairSum G B = 6 → ∀ x, 2 ≤ B x → (∀ v, 2 ≤ B v → v = x) →
    A x = 1 ∧ ∀ z, x ≠ z → B z % 2 = 1 → Way G (fun c => B c % 2 = 1) z x →
      A z = 1 ∧ B z = 1 ∧ ¬ G.adj z r

theorem left_of_loss (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1)
    (lo : 5 ≤ pairSum G B) (hi : pairSum G B ≤ 6) (fj : pairSum G B + pairSum G A ≤ 6) :
    Left G c r A B := by
  have pn := core_price_eq_order c d hk below big bad s1 lo hi fj
  have ex := loss_exact c big bad s1
  have ev := evenCount_add_oddCount G B
  have s := short_of_loss c big bad s1
  have five := core_five_needs_receiver_pair c d hk below big bad s1
  refine ⟨pn,by omega,?_,?_,?_⟩
  · by_cases f : pairSum G B = 5
    · have := five f; exact Or.inl ⟨f,by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega,by omega⟩
  · intro f
    obtain ⟨y,t,_⟩ := star_of_four c d hk s rfl (by omega) (by omega) (by omega)
    exact ⟨y,t⟩
  · intro f x px uniq
    have one : ∀ v, A v ≤ 1 := by
      intro v
      have : halfFloor A v ≤ pairSum G A := le_total_of_mem (f := halfFloor A) (G.complete v)
      have e : halfFloor A v = A v / 2 := rfl
      omega
    have bx : pairSum G B = B x / 2 := by
      have : (fun v => B v / 2) = fun v => if v = x then B x / 2 else 0 := by
        funext v
        by_cases e : v = x
        · rw [if_pos e,e]
        · rw [if_neg e]
          have : ¬ 2 ≤ B v := fun q => e (uniq v q)
          omega
      unfold pairSum
      rw [this]
      exact total_ite_eq G.nodup (G.complete x) _
    have od := lone_odd s one uniq px
    have := one x
    refine ⟨by omega,fun z xz oz way => ?_⟩
    have q := lone_full s one uniq px xz oz way
    exact ⟨q.1,q.2,lone_far c d hk below big s one uniq px xz oz way⟩

/-- Reduced core branch predicate for the rooted prism induction step. -/
def Core3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, Left G c r A B →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem core_of_core3 (h : Core3) : Core := by
  intro V _ G c r d k below A B big s1 lo hi fj _ _ sat
  exact h V G c r d k below A B (left_of_loss c d k below big sat.1 s1 lo hi fj) sat

theorem goal_of_dense_and_core3 (law : DenseTwoFold) (h : Core3) : Goal :=
  goal_of_dense_and_core law (core_of_core3 h)

/-- The gap is exact: `Core3` also follows from `Core`. -/
theorem core3_of_core (h : Core) : Core3 := by
  intro V _ G c r d k below A B L sat
  have pn := L.price; have tot := L.total
  have big : 2 * piRooted G c r 1 ≤ mass G A + mass G B := by omega
  have ev := evenCount_add_oddCount G B
  have eB := mass_eq_two_pairSum_add_odd G B
  have eA := mass_eq_two_pairSum_add_odd G A
  have s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1 := by
    rcases L.split with q | q <;> omega
  have s := short_of_loss c big sat.1 s1
  have bo := both_odd (G:=G) (A:=A) (B:=B) s.ar s.br
  refine h V G c r d k below A B big s1 ?_ ?_ ?_ (by omega) ?_ sat
  all_goals rcases L.split with q | q <;> omega

theorem core_iff_core3 : Core ↔ Core3 := ⟨core3_of_core,core_of_core3⟩
end Seven
#print axioms Seven.half_short
#print axioms Seven.loss_exact
#print axioms Seven.left_of_loss
#print axioms Seven.core_of_core3
#print axioms Seven.goal_of_dense_and_core3
#print axioms Seven.core_iff_core3
