import SevenKept

/-! # Which leaf serves which part of `Wide`
    The descent keeps pairs minus even sites. So the seven-pair leaf with five even sites (`LeafFive`) serves exactly the
    losses with `(p - n) + s = 2`. Intermediate reduction of `Wide` after it has `p = n` and `s = 1` (`WideTight`), and there both
    layers are still available. `LeafFive`, `WideTight`, and `CoreSix` are intermediate branch predicates closed downstream. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- Intermediate branch predicate: Seven pairs, five even sites counting the root, no fill move. -/
def LeafFive : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, pairSum G C = 7 → C r = 0 → Priced G r C → Costly G r C →
      evenCount G C = 5 → FillFree G C →
      (∃ (A B : Board V) (h w h' w' : V), FullAt G r C A h w ∧ FullAt G r C B h' w' ∧
        (∀ x, A x + B x ≤ C x) ∧ Comp G C h h' ∧
        (¬ Rim G C h r → (∀ z, Rim G C h z → C z = 0 → G.adj z r) → 5 ≤ pairsOn G C (Comp G C h))) →
      ¬ EdgeMaximal (fun H => Delivers H C r 2) G

theorem five_of_last (h : LeafLast) : LeafFive := fun V _ G r c d k C f root all co ev ff j =>
  h V G r c d k C f root all co (.inr ⟨ev,ff⟩) (fun _ => j)

/-- The descent with one even site more. -/
theorem law_two (five : LeafFive) (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {C : Board V} (f : 7 ≤ pairSum G C)
    (many : evenCount G C + 2 ≤ pairSum G C) (no : ¬ Delivers G C r 2) :
    ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1 := by
  have main : ∀ m, ∀ (G : Graph V), Connected G → Within G r → IsKConnected G 2 →
      ∀ C : Board V, pairSum G C = m → 7 ≤ m → evenCount G C + 2 ≤ m → ¬ Delivers G C r 2 →
        ∃ L : Board V, ¬ Solves G L r ∧ oddCount G C + pairSum G C ≤ mass G L + 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro G c d k C f big many no
      apply Classical.byContradiction
      intro none
      obtain ⟨H,x,sat⟩ := exists_edgeMaximal (fun H => Delivers H C r 2) G no
      have cH := x.connected c
      have dH := x.within d
      have kH := x.kConnected k
      have fH : pairSum H C = m := (x.pairSum C).trans f
      have oH := x.oddCount C
      have nH : H.order = G.order := x.order
      have evG := evenCount_add_oddCount G C
      have evH := evenCount_add_oddCount H C
      have all : ∀ L : Board V, oddCount H C + pairSum H C ≤ mass H L + 1 → Solves H L r := by
        intro L le
        apply Classical.byContradiction
        intro bad
        rw [x.mass L] at le
        exact none ⟨L,fun w => bad (x.solves w),by omega⟩
      have up : HasRootedUpper H r 1 (oddCount H C + pairSum H C - 1) := by
        intro L le
        exact all L (by omega)
      have e := mass_eq_two_pairSum_add_odd H C
      have cost : ∀ W, leBoard W C → Solves H W r → pairSum H C + 2 ≤ mass H W := by
        intro W le win
        have := light up le win sat.1
        omega
      have co : Costly H r C := fun W le win => by have := cost W le win; omega
      have root := costly_root co
      by_cases seven : m = 7
      · by_cases four : evenCount H C ≤ 4
        · exact sat.1 (leaf_high kH dH (by omega) root all co four)
        by_cases ff : FillFree H C
        · refine five V H r cH dH kH C (by omega) root all co (by omega) ff ?_ sat
          obtain ⟨A,B,y,w,y',w',a,b,le,cc⟩ := seven_joined kH dH (by omega) root all co ff (by omega) sat.1
          exact ⟨A,B,y,w,y',w',a,b,le,cc,fun off doors =>
            joined_five (by omega) root all ff.1 sat.1 a b le cc off doors⟩
        · exact sat.1 (one_spare kH dH (by omega) root all co (by omega) ff)
      have less_f : ∀ D : Board V, ¬ Delivers H D r 2 → pairSum H D + 1 = pairSum H C →
          oddCount H D + pairSum H D = oddCount H C + pairSum H C → False := by
        intro D nD a b
        have ev := evenCount_add_oddCount H D
        obtain ⟨L,bad,l⟩ := ih (pairSum H D) (by omega) H cH dH kH D rfl (by omega) (by omega) nD
        exact bad (all L (by omega))
      have odd : ∀ v, C v = 0 ∨ C v % 2 = 1 := by
        intro v
        apply Classical.byContradiction
        intro z
        have a := pair_less_even (G := H) (C := C) (x := v) (by omega) (by omega)
        have b := mass_less (G := H) (X := C) (x := v) (by omega)
        have t := mass_eq_two_pairSum_add_odd H (less C v 1)
        exact less_f (less C v 1) (fun h => sat.1 (delivers_mono H less_le h)) a (by omega)
      have ff : ∀ u v, 2 ≤ C u → H.adj u v → C v % 2 = 1 := by
        intro u v p a
        apply Classical.byContradiction
        intro z
        obtain ⟨E,w,g,o⟩ := fill_one a p (by omega)
        exact less_f E (fails_after w sat.1) g (by omega)
      obtain ⟨lo,hi⟩ := pairs_band cH dH (by omega) all sat.1
      exact leafSeparate V H r cH dH kH C (by omega) root all cost ⟨odd,ff⟩ (pile_shape dH co ⟨odd,ff⟩) lo hi
        (many_full dH all root cost ⟨odd,ff⟩ sat.1 (by omega)) sat
  exact main _ G c d k C rfl f many no

/-- With `LeafFive`, every loss in the range of `Wide` has `p = n` and surplus one. -/
theorem loss_tight (five : LeafFive) (c : Connected G) (d : Within G r) (k : IsKConnected G 2) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (wide : 8 ≤ pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1))
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) : oddCount G B + pairSum G B ≤ G.order + 1 := by
  have up := (piRooted_spec G c r 1).1
  have n := piRooted_ge_order G c r
  have gap := gap_pos up bad big
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have e' := mass_eq_two_pairSum_add_odd G (addBoard B (halfFloor A))
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  have h := halves_mono (G := G) le
  have no := drop_fails bad
  have ev := evenCount_add_oddCount G (addBoard B (halfFloor A))
  apply Classical.byContradiction
  intro far
  by_cases f : 7 ≤ pairSum G (addBoard B (halfFloor A))
  · obtain ⟨L,lose,l⟩ := law_two five c d k f (by omega) no
    exact lose (up L (by omega))
  · obtain ⟨E,j,w,g,o,ff⟩ := fill (G := G) (addBoard B (halfFloor A))
    have noE := fails_after w no
    have evE := evens_ge_three (C := E) c d k (by omega) noE
    have sE := evenCount_add_oddCount G E
    have t := fill_free_pairs c d
      (s := oddCount G (addBoard B (halfFloor A)) + pairSum G (addBoard B (halfFloor A)) - piRooted G c r 1)
      ff (by omega) (by omega) noE
    exact bad (surplus_two_cheap_wins c d k big (by omega) (by omega))

/-- Intermediate branch predicate: `Wide` with `p = n` and surplus one only. Both layers are present. -/
def WideTight : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → piRooted G c r 1 = G.order →
    ∀ A B : Board V, mass G A + mass G B = 2 * G.order →
      oddCount G B + pairSum G B = G.order + 1 → 7 ≤ pairSum G B + pairSum G A →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem wide_of_five (five : LeafFive) (tight : WideTight) : Wide := by
  intro V _ G c r d k below A B big a b _ sat
  have n := piRooted_ge_order G c r
  have t := loss_tight five c d k big b sat.1
  have x := loss_exact c big sat.1 (by omega)
  exact tight V G c r d k below (by omega) A B (by omega) (by omega) (by omega) sat

theorem goal_of_five (five : LeafFive) (tight : WideTight) (six : CoreSix) : Goal :=
  goal_iff_wide_and_coreSix.2 ⟨wide_of_five five tight,six⟩

/-- `WideTight` is necessary. -/
theorem tight_of_goal (goal : Goal) : WideTight := by
  intro V _ G c r d k below pn A B tot s f sat
  have big : 2 * piRooted G c r 1 ≤ mass G A + mass G B := by omega
  exact sat.1 ((piRooted_spec (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1).1 _ (by
    rw [mass_layers]; exact Nat.le_trans (goal _ G c r d k) big))
end Seven
#print axioms Seven.law_two
#print axioms Seven.loss_tight
#print axioms Seven.goal_of_five
#print axioms Seven.tight_of_goal
