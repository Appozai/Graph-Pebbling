import ReserveMatch
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {Q L R : Board V}

/-- The original stacked prices still control the residual cuts.
    A unit matched by a direct pair gives one extra unit of slack. -/
theorem residual_cuts (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (empty : ∀ i, 0 < D i → C i = 0)
    (src : pairs C = addBoard Q R) (dem : D = addBoard L E)
    (eq : mass G Q = mass G L) :
    Valid G R (spare C) E (2 * mass G E - mass G R) := by
  have sm := congrArg (mass G) src
  have dm := congrArg (mass G) dem
  rw [mass_add] at sm dm
  have pay := stack_pairs h pos cash empty
  intro c
  by_cases x : ∃ v, c.a v = true
  · obtain ⟨v,hv⟩ := x
    by_cases bit : part G c.b E < mass G E
    · obtain ⟨y,hy,b⟩ := missed bit
      have sep := sep_root h c hv b pos
      have w := count_out c C D empty
      have m := decomp G C
      have bd : part G c.b D ≤ mass G L + part G c.b E := by
        rw [dem]; unfold part mass; rw [←total_add]
        apply total_le_total; intro i _
        cases g : c.b i <;> simp [addBoard]
      have cost := cash y (by rw [dem]; unfold addBoard; omega)
      unfold cap; omega
    unfold cap; omega
  have a : part G (outside G c) R = mass G R := by
    apply total_congr; intro z _
    have zz : c.a z = false := by cases g : c.a z <;> first | rfl | exact False.elim (x ⟨z,g⟩)
    simp [outside,zz]
  unfold cap; omega

/-- Pay the routed units first, then pair off the remaining pairs. -/
theorem remainder (h : Connected G) (pos : 0 < mass G D)
    (cash : Priced h C D) (empty : ∀ i, 0 < D i → C i = 0)
    (src : pairs C = addBoard Q R) (dem : D = addBoard L E)
    (eq : mass G Q = mass G L) (joint : Joint G R E) :
    CoversDist G (addBoard (scale 2 R) (spare C)) E := by
  have sm := congrArg (mass G) src
  have dm := congrArg (mass G) dem
  rw [mass_add] at sm dm
  have pay := stack_pairs h pos cash empty
  have val := residual_cuts h pos cash empty src dem eq
  obtain ⟨B,sub,mB,v⟩ := retain_sources val (by omega)
  obtain ⟨U,u,mU,ok⟩ := retain_targets v (by omega)
  have j := with_reserve (fun _ => 0) ok (by
    intro T W _ m _; exact noDemand G _ (by omega))
  have := minus_mass G sub
  have := minus_mass G u
  have q := joint_pay (P:=minus R B) (E:=minus E U)
    (fun x z y a b g => joint x z y (Nat.lt_of_lt_of_le a (Nat.sub_le ..))
      (Nat.lt_of_lt_of_le b (Nat.sub_le ..)) (Nat.lt_of_lt_of_le g (Nat.sub_le ..)))
    (by omega)
  have win := coversDist_add G q j
  rw [subtract u] at win
  refine coversDist_mono G ?_ win
  intro i; have := sub i; simp only [addBoard,pile,scale,minus]; omega

end Prepub.Reserve
