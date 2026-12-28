import SevenLawFour
import SevenGap

/-! # Descent for the lean dense law
    A failing board of least mass has mass exactly `p+8`, or it is rigid: surplus one, all values
    odd or zero, and no pile next to an empty site. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem less_le {C : Board V} {x : V} {k : Nat} : leBoard (less C x k) C := by
  intro v; unfold less; split <;> omega

/-- Taking one pebble from an even pile costs one pair. -/
theorem pair_less_even {C : Board V} {x : V} (pos : 1 ≤ C x) (ev : C x % 2 = 0) :
    pairSum G (less C x 1) + 1 = pairSum G C := by
  have eq : addBoard (halfFloor (less C x 1)) (single x 1) = halfFloor C := by
    funext v
    by_cases vx : v = x
    · subst vx; simp only [addBoard,halfFloor,single,less,if_true]; omega
    · simp only [addBoard,halfFloor,single,less,if_neg vx]; omega
  have m := mass_add G (halfFloor (less C x 1)) (single x 1)
  rw [eq,mass_single] at m
  exact m.symm

/-- Taking one pebble from an odd site costs no pair. -/
theorem pair_less_odd {C : Board V} {x : V} (od : C x % 2 = 1) :
    pairSum G (less C x 1) = pairSum G C := by
  have eq : halfFloor (less C x 1) = halfFloor C := by
    funext v
    by_cases vx : v = x
    · subst vx; simp only [halfFloor,less,if_true]; omega
    · simp only [halfFloor,less,if_neg vx]
  unfold pairSum
  exact congrArg (fun B : Board V => mass G B) eq

theorem exists_pos {C : Board V} (h : 1 ≤ mass G C) : ∃ x, 1 ≤ C x := by
  apply Classical.byContradiction
  intro k
  have z : C = fun _ => 0 := by
    funext v; exact Classical.byContradiction fun q => k ⟨v,by omega⟩
  have e : mass G C = 0 := by
    rw [z]; unfold mass
    induction G.verts with
    | nil => rfl
    | cons a l ih => simp [total,ih]
  omega

/-- The range of the lean dense law, as a predicate on boards. -/
def InRange (G : Graph V) (p : Nat) (C : Board V) : Prop :=
  p + 8 ≤ mass G C ∧ p + 1 ≤ oddCount G C + pairSum G C ∧
    3 * (oddCount G C + pairSum G C) ≤ 2 * G.order + p + 9

/-- Every positive value is odd and no pile is next to an empty or even site. -/
def FillFree (G : Graph V) (C : Board V) : Prop :=
  (∀ v, C v = 0 ∨ C v % 2 = 1) ∧ ∀ x y, 2 ≤ C x → G.adj x y → C y % 2 = 1

/-- **Descent.** A failing board of the range that has more than `p+8` pebbles, all of whose
    smaller companions deliver two, has surplus one and is fill free. -/
theorem rigid_of_minimal {p : Nat} {C : Board V} (ran : InRange G p C) (big : p + 9 ≤ mass G C)
    (no : ¬ Delivers G C r 2)
    (min : ∀ D, InRange G p D → mass G D < mass G C → Delivers G D r 2) :
    oddCount G C + pairSum G C = p + 1 ∧ FillFree G C := by
  obtain ⟨_,lo,hi⟩ := ran
  have e := mass_eq_two_pairSum_add_odd G C
  have ev : ∀ v, C v = 0 ∨ C v % 2 = 1 := by
    intro v
    apply Classical.byContradiction
    intro k
    have pos : 1 ≤ C v := by omega
    have a := pair_less_even (G := G) pos (by omega)
    have b := mass_less (G := G) pos
    have c := mass_eq_two_pairSum_add_odd G (less C v 1)
    exact no (delivers_mono G less_le (min (less C v 1) ⟨by omega,by omega,by omega⟩ (by omega)))
  refine ⟨?_,ev,?_⟩
  · apply Classical.byContradiction
    intro k
    obtain ⟨x,pos⟩ := exists_pos (G := G) (C := C) (by omega)
    have od : C x % 2 = 1 := by have := ev x; omega
    have a := pair_less_odd (G := G) od
    have b := mass_less (G := G) pos
    have c := mass_eq_two_pairSum_add_odd G (less C x 1)
    exact no (delivers_mono G less_le (min (less C x 1) ⟨by omega,by omega,by omega⟩ (by omega)))
  · intro x y pile a
    apply Classical.byContradiction
    intro k
    obtain ⟨E,w,f,o⟩ := fill_one a pile (by omega)
    have c := mass_eq_two_pairSum_add_odd G E
    exact fails_after w no (min E ⟨by omega,by omega,by omega⟩ (by omega))

/-- The bounded half: mass exactly `p+8`, so at most seven pairs. -/
def LeanSmall : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 →
    ∀ C : Board V, mass G C = piRooted G c r 1 + 8 →
      piRooted G c r 1 + 1 ≤ oddCount G C + pairSum G C → pairSum G C ≤ 7 →
      3 * (oddCount G C + pairSum G C) ≤ 2 * G.order + piRooted G c r 1 + 9 → Delivers G C r 2

/-- The rigid half: surplus one, fill free, price at most `n+3`, every smaller board of the range
    delivers two. The number of pairs is at least eight and not bounded. -/
def LeanRigid : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → piRooted G c r 1 ≤ G.order + 3 →
    ∀ C : Board V, 8 ≤ pairSum G C → oddCount G C + pairSum G C = piRooted G c r 1 + 1 →
      FillFree G C →
      (∀ D, InRange G (piRooted G c r 1) D → mass G D < mass G C → Delivers G D r 2) →
      Delivers G C r 2

/-- **Reduction.** The lean dense law is its bounded half and its rigid half. -/
theorem lean_of_small_and_rigid (small : LeanSmall) (rigid : LeanRigid) : LeanDense := by
  intro V _ G c r d k
  have main : ∀ m, ∀ C : Board V, mass G C = m → InRange G (piRooted G c r 1) C →
      Delivers G C r 2 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro C hm ran
      have e := mass_eq_two_pairSum_add_odd G C
      obtain ⟨a,b,h⟩ := ran
      by_cases eq : mass G C = piRooted G c r 1 + 8
      · exact small V G c r d k C eq b (by omega) h
      · apply Classical.byContradiction
        intro no
        have min : ∀ D, InRange G (piRooted G c r 1) D → mass G D < mass G C →
            Delivers G D r 2 := fun D rD lt => ih (mass G D) (by omega) D rfl rD
        obtain ⟨s,ff⟩ := rigid_of_minimal ⟨a,b,h⟩ (by omega) no min
        exact no (rigid V G c r d k (by omega) C (by omega) s ff min)
  intro C a b h
  exact main _ C rfl ⟨a,b,h⟩

theorem lean_iff_small_and_rigid : LeanDense ↔ LeanSmall ∧ LeanRigid := by
  constructor
  · intro h
    refine ⟨fun V _ G c r d k C a b _ e => h V G c r d k C (by omega) b e,
      fun V _ G c r d k pn C f q _ _ => ?_⟩
    have e := mass_eq_two_pairSum_add_odd G C
    exact h V G c r d k C (by omega) (by omega) (by omega)
  · exact fun h => lean_of_small_and_rigid h.1 h.2
/-- **`Wide` from the two halves.** -/
theorem wide_of_small_and_rigid (small : LeanSmall) (rigid : LeanRigid) : Wide := by
  intro V _ G c r d k _ A B big half wide hi sat
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  have h := halves_mono (G := G) le
  exact drop_fails sat.1 (dense_of_lean (lean_of_small_and_rigid small rigid) V G c r d k _
    (by omega) (by omega))
end Seven
#print axioms Seven.wide_of_small_and_rigid
#print axioms Seven.rigid_of_minimal
#print axioms Seven.lean_iff_small_and_rigid
