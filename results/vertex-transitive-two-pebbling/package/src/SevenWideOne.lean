import SevenWideCount

/-! # Surplus one
    The dense law is its surplus-one case together with one bounded exception, and for `Wide` the
    exception only matters when the receiver supplies a pair. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Intermediate branch predicate: Surplus one and at least seven pairs. -/
def LeanOne : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → piRooted G c r 1 ≤ G.order + 3 → ∀ C : Board V,
      7 ≤ pairSum G C → oddCount G C + pairSum G C = piRooted G c r 1 + 1 → Delivers G C r 2

/-- Intermediate branch predicate: The unbounded half of `LeanOne`: at least eight pairs, with everything proved here. -/
def OnePiles : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → piRooted G c r 1 ≤ G.order + 3 →
    ∀ C : Board V, 8 ≤ pairSum G C → oddCount G C + pairSum G C = piRooted G c r 1 + 1 →
      2 * piRooted G c r 1 + 4 ≤ pairSum G C + 2 * G.order →
      C r = 0 → FillFree G C → PileShape G r C →
      (∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W) →
      (∀ D, 7 ≤ pairSum G D → oddCount G D + pairSum G D = piRooted G c r 1 + 1 →
        pairSum G D < pairSum G C → Delivers G D r 2) →
      Delivers G C r 2

theorem one_iff_seven_and_piles : LeanOne ↔ LeanSeven ∧ OnePiles := by
  constructor
  · intro h
    exact ⟨fun V _ G c r d k pn C f q => h V G c r d k (by omega) C (by omega) q,
      fun V _ G c r d k pn C f q _ _ _ _ _ _ => h V G c r d k pn C (by omega) q⟩
  · rintro ⟨seven,piles⟩ V _ G c r d k pn
    have up := (piRooted_spec G c r 1).1
    have main : ∀ m, ∀ C : Board V, pairSum G C = m → 7 ≤ m →
        oddCount G C + pairSum G C = piRooted G c r 1 + 1 → Delivers G C r 2 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro C f big q
        apply Classical.byContradiction
        intro no
        by_cases eq : m = 7
        · by_cases low : piRooted G c r 1 ≤ G.order + 1
          · exact no (seven V G c r d k low C (by omega) q)
          · obtain ⟨E,j,w,g,o,ff⟩ := fill (G := G) C
            have noE := fails_after w no
            have ev := evens_ge_three (C := E) c d k (by omega) noE
            have sE := evenCount_add_oddCount G E
            have := fill_free_pairs c d (s := 1) ff (by omega) (by omega) noE
            omega
        have e := mass_eq_two_pairSum_add_odd G C
        have ev : ∀ v, C v = 0 ∨ C v % 2 = 1 := by
          intro v
          apply Classical.byContradiction
          intro z
          have pos : 1 ≤ C v := by omega
          have a := pair_less_even (G := G) pos (by omega)
          have b := mass_less (G := G) pos
          have t := mass_eq_two_pairSum_add_odd G (less C v 1)
          exact no (delivers_mono G less_le
            (ih (pairSum G (less C v 1)) (by omega) _ rfl (by omega) (by omega)))
        have ff : ∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1 := by
          intro x y pile a
          apply Classical.byContradiction
          intro z
          obtain ⟨E,w,g,o⟩ := fill_one a pile (by omega)
          exact fails_after w no (ih (pairSum G E) (by omega) E rfl (by omega) (by omega))
        have cost : ∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W := by
          intro W le win
          have := light up le win no
          omega
        have co : Costly G r C := fun W le win => by have := cost W le win; omega
        have few := fill_free_pairs c d (s := 1) ff q (by omega) no
        exact no (piles V G c r d k pn C (by omega) q (by omega) (costly_root co) ⟨ev,ff⟩
          (pile_shape d co ⟨ev,ff⟩) cost
          fun D a b lt => ih (pairSum G D) (by omega) D rfl a b)
    intro C f q
    exact main _ C rfl f q

/-- A board with `p` pairs delivers two: play half of it twice. -/
theorem pairs_lt {p : Nat} (up : HasRootedUpper G r 1 p) {C : Board V} (no : ¬ Delivers G C r 2) :
    pairSum G C < p := by
  apply Nat.lt_of_not_ge
  intro big
  have h : Solves G (halfFloor C) r := up _ big
  exact no (delivers_mono G (A := addBoard (halfFloor C) (halfFloor C))
    (fun v => by simp only [addBoard,halfFloor]; omega) (delivers_plus (i := 1) (j := 1) h h))

/-- From `p+9` pebbles on, surplus one is enough. -/
theorem twice_of_nine (one : LeanOne) (c : Connected G) (d : Within G r) (k : IsKConnected G 2)
    {C : Board V} (big : piRooted G c r 1 + 9 ≤ mass G C)
    (half : piRooted G c r 1 + 1 ≤ oddCount G C + pairSum G C) : Delivers G C r 2 := by
  apply Classical.byContradiction
  intro no
  have n := piRooted_ge_order G c r
  have hi : 3 * (oddCount G C + pairSum G C) ≤ 2 * G.order + piRooted G c r 1 + 9 := by
    apply Classical.byContradiction
    intro z
    exact no (twice_of_heavy c d (by omega) (by omega))
  have drop : ∀ D : Board V, ¬ Delivers G D r 2 →
      piRooted G c r 1 + 2 ≤ oddCount G D + pairSum G D → 1 ≤ oddCount G D →
      ∃ D', ¬ Delivers G D' r 2 ∧ pairSum G D' = pairSum G D ∧
        oddCount G D' + 1 = oddCount G D := by
    intro D nD _ o
    have ex : ∃ x, D x % 2 = 1 := by
      apply Classical.byContradiction
      intro z
      have : oddCount G D = 0 := by
        unfold oddCount
        rw [filter_len_eq_total_prop]
        exact total_zero_of_all_zero fun x _ => if_neg fun q => z ⟨x,q⟩
      omega
    obtain ⟨x,od⟩ := ex
    have a := pair_less_odd (G := G) od
    have b := mass_less (G := G) (X := D) (x := x) (by omega)
    have e := mass_eq_two_pairSum_add_odd G D
    have t := mass_eq_two_pairSum_add_odd G (less D x 1)
    exact ⟨less D x 1,fun h => nD (delivers_mono G less_le h),a,by omega⟩
  have e := mass_eq_two_pairSum_add_odd G C
  have s := evenCount_add_oddCount G C
  have lt := pairs_lt (piRooted_spec G c r 1).1 no
  by_cases s1 : oddCount G C + pairSum G C = piRooted G c r 1 + 1
  · exact no (one V G c r d k (by omega) C (by omega) s1)
  obtain ⟨E,j,w,f,o,ff⟩ := fill (G := G) C
  have noE := fails_after w no
  have evE := evens_ge_three (C := E) c d k (by omega) noE
  have sE := evenCount_add_oddCount G E
  by_cases s2 : oddCount G C + pairSum G C = piRooted G c r 1 + 2
  · by_cases o0 : 1 ≤ oddCount G C
    · obtain ⟨D,nD,a,b⟩ := drop C no (by omega) o0
      exact nD (one V G c r d k (by omega) D (by omega) (by omega))
    · omega
  · have s3 : oddCount G C + pairSum G C = piRooted G c r 1 + 3 := by omega
    by_cases small : mass G C = piRooted G c r 1 + 9
    · have := fill_free_pairs c d (s := 3) ff (by omega) (by omega) noE
      omega
    · by_cases o2 : 2 ≤ oddCount G C
      · obtain ⟨D,nD,a,b⟩ := drop C no (by omega) (by omega)
        obtain ⟨D',nD',a',b'⟩ := drop D nD (by omega) (by omega)
        exact nD' (one V G c r d k (by omega) D' (by omega) (by omega))
      · omega

/-- **The one-copy law, final form.** -/
theorem lean_iff_one_and_six : LeanDense ↔ LeanOne ∧ LeanSix := by
  constructor
  · intro h
    have t := lean_iff_seven_six_piles.1 h
    refine ⟨fun V _ G c r d k pn C f q => ?_,t.1.2⟩
    have e := mass_eq_two_pairSum_add_odd G C
    exact h V G c r d k C (by omega) (by omega) (by omega)
  · rintro ⟨one,six⟩ V _ G c r d k C big half hi
    by_cases nine : piRooted G c r 1 + 9 ≤ mass G C
    · exact twice_of_nine one c d k nine half
    · have seven := (one_iff_seven_and_piles.1 one).1
      have small := small_iff_two.2 (two_iff_seven_and_six.2 ⟨seven,six⟩)
      have e := mass_eq_two_pairSum_add_odd G C
      exact small V G c r d k C (by omega) half (by omega) hi

/-- Intermediate branch predicate: The bounded exception inside the prism: price `n`, seven pairs in all, one or more of
    them in the receiver, and the donor with the receiver pairs dropped in has the shape of
    `LeanSix`. -/
def WideSix : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → piRooted G c r 1 = G.order →
    ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
      oddCount G B + pairSum G B = piRooted G c r 1 + 1 → pairSum G B + pairSum G A = 7 →
      1 ≤ pairSum G A → pairSum G (addBoard B (halfFloor A)) = 6 →
      evenCount G (addBoard B (halfFloor A)) = 4 →
      (∀ x y, 2 ≤ addBoard B (halfFloor A) x → G.adj x y →
        addBoard B (halfFloor A) y % 2 = 1) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem wideSix_of_six (six : LeanSix) : WideSix := by
  intro V _ G c r d k _ pn A B _ q f _ g ev ff sat
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have e' := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  exact drop_fails sat.1 (six V G c r d k pn _ g (by omega) ev ff)

/-- **`Wide` from surplus one.** Donors of surplus two or more are removed for all graphs; the
    bounded exception is left only inside the prism. -/
theorem wide_of_one (one : LeanOne) (six : WideSix) : Wide := by
  intro V _ G c r d k below A B big half wide hi sat
  have n := piRooted_ge_order G c r
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have e' := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  have h := halves_mono (G := G) le
  have no := drop_fails sat.1
  by_cases nine : piRooted G c r 1 + 9 ≤ mass G (addBoard B (halfFloor A))
  · exact no (twice_of_nine one c d k nine (by omega))
  have s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1 := by
    apply Classical.byContradiction
    intro z
    exact sat.1 (surplus_two_cheap_wins c d k big (by omega) (by omega))
  have seven := (one_iff_seven_and_piles.1 one).1
  have hi' : 3 * (oddCount G (addBoard B (halfFloor A)) +
      pairSum G (addBoard B (halfFloor A))) ≤ 2 * G.order + piRooted G c r 1 + 9 := by
    apply Classical.byContradiction
    intro z
    exact no (twice_of_heavy c d (by omega) (by omega))
  have s := evenCount_add_oddCount G (addBoard B (halfFloor A))
  obtain ⟨E,j,w,f,o,ff⟩ := fill (G := G) (addBoard B (halfFloor A))
  have noE := fails_after w no
  have evE := evens_ge_three (C := E) c d k (by omega) noE
  have sE := evenCount_add_oddCount G E
  by_cases q1 : oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) =
      piRooted G c r 1 + 1
  · exact no (one V G c r d k (by omega) _ (by omega) q1)
  have q2 : oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) =
      piRooted G c r 1 + 2 := by omega
  have t := fill_free_pairs c d (s := 2) ff (by omega) (by omega) noE
  have pn : piRooted G c r 1 = G.order := by omega
  have ffC : ∀ x y, 2 ≤ addBoard B (halfFloor A) x → G.adj x y →
      addBoard B (halfFloor A) y % 2 = 1 := by
    intro x y p q
    apply Classical.byContradiction
    intro z
    obtain ⟨D,u,g,l⟩ := fill_one q p (by omega)
    obtain ⟨D',m',w',f',o',ff'⟩ := fill (G := G) D
    have nD := fails_after (reach_trans u w') no
    have hh := evens_ge_three (C := D') c d k (by omega) nD
    have ss := evenCount_add_oddCount G D'
    have := fill_free_pairs c d (s := 2) ff' (by omega) (by omega) nD
    omega
  by_cases j0 : 1 ≤ pairSum G A
  · exact six V G c r d k below pn A B big s1 (by omega) j0 (by omega) (by omega) ffC sat
  · -- no receiver pair: the dropped board is the donor itself
    have same : addBoard B (halfFloor A) = B := by
      funext v
      have h := le_total_of_mem (f := fun v => A v / 2) (G.complete v)
      have z : total G.verts (fun v => A v / 2) = pairSum G A := rfl
      simp only [addBoard,halfFloor]
      omega
    rw [same] at q2
    omega

/-- **Final reduction of `Goal`.** -/
theorem goal_of_one (one : LeanOne) (six : WideSix) (core : Core5) : Goal :=
  goal_of_wide_and_core5 (wide_of_one one six) core
end Seven
#print axioms Seven.one_iff_seven_and_piles
#print axioms Seven.twice_of_nine
#print axioms Seven.lean_iff_one_and_six
#print axioms Seven.wideSix_of_six
#print axioms Seven.wide_of_one
#print axioms Seven.goal_of_one
