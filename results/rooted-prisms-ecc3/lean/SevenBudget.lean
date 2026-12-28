import SevenLeast
import SevenLoad

/-! # The defect budget
    A *hole* is a site with an even number of pebbles in the root layer and an odd number in the donor layer; a *C-site* is the opposite.
    `hole_budget`: on every board with at least `2p` pebbles, holes ≤ C-sites + 2 (pairs of A) + 2 s, with `s = odd B + pairs B - p`.
    Any graph, any number of pairs. So for `s = 1` and no pair in A there are at most two holes more than C-sites, whatever the number of
    pairs is.
    `door_law`: at a neighbour `w` of the root, `2 A w + B w + (units of the pairs next to w) ≤ 3`.
    `least_facts`: what a least counterexample satisfies, in one place. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- Even in the root layer, odd in the donor layer. -/
def Hole (A B : Board V) (v : V) : Prop := A v % 2 = 0 ∧ B v % 2 = 1
/-- Odd in the root layer, even in the donor layer. -/
def Csite (A B : Board V) (v : V) : Prop := A v % 2 = 1 ∧ B v % 2 = 0

theorem hole_split : sites G (Hole A B) + evenCount G B = sites G (Csite A B) + evenCount G A := by
  classical
  unfold sites evenCount
  rw [← total_add,← total_add]
  refine total_congr fun v _ => ?_
  by_cases a : A v % 2 = 0 <;> by_cases b : B v % 2 = 0 <;> simp [Hole,Csite,a,b] <;> omega

/-- **The defect budget.** -/
theorem hole_budget {p : Nat} (big : 2 * p ≤ mass G A + mass G B) :
    sites G (Hole A B) + 2 * p ≤ sites G (Csite A B) + 2 * pairSum G A + 2 * (oddCount G B + pairSum G B) := by
  have h := hole_split (G:=G) (A:=A) (B:=B)
  have a := mass_eq_two_pairSum_add_odd G A
  have b := mass_eq_two_pairSum_add_odd G B
  have c := evenCount_add_oddCount G A
  have d := evenCount_add_oddCount G B
  omega

/-- **The door law.** -/
theorem door_law (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {w : V} (wr : G.adj w r) :
    2 * A w + B w + nearby G A B w r ≤ 3 := by
  classical
  apply Classical.byContradiction; intro no
  have wR := adj_ne wr
  have z : ∀ v, outOf G (fun _ _ => 0 : Arcs V) v = 0 := out_blank
  have z' : ∀ v, into G (fun _ _ => 0 : Arcs V) v = 0 := into_blank
  let T : V → Prop := fun t => 2 ≤ B t ∧ G.adj t w ∧ t ≠ r
  have same : supply G A B T (copies 1 w r) (fun _ _ => 0) = nearby G A B w r := by
    rw [← supply_nearby]
    unfold supply
    refine total_congr fun t _ => ?_
    by_cases h : T t
    · have h' : 2 ≤ B t ∧ G.adj t w ∧ t ≠ r := h
      simp only [if_pos h,if_pos h',spare,out_copies,into_copies,z,z',if_neg (adj_ne h.2.1),if_neg h.2.2]
    · have h' : ¬ (2 ≤ B t ∧ G.adj t w ∧ t ≠ r) := h
      simp only [if_neg h,if_neg h']
  refine bad (collect_any (e:=w) (T:=T) (m:=copies 1 w r) (k0:=fun _ _ => 0) wR (fun t h => ⟨h.1,h.2.1,h.2.2⟩)
    (fun a b h => copies_adj wr h) (fun b => copies_stop wR b) (by rw [into_copies,if_pos rfl]; exact Nat.le_refl _) (fun a b => Nat.zero_le _) (z' r) (z w)
    (fun t h => ?_) (fun v vr vw _ => ?_) (fun v vr vw _ => ?_) ?_)
  · rw [z t,z' t,out_copies,if_neg (adj_ne h.2.1)]; exact ⟨rfl,Nat.zero_le _,by omega⟩
  · rw [z v,z' v,out_copies,into_copies,if_neg vw,if_neg vr]; omega
  · rw [z v,z' v,out_copies,into_copies,if_neg vw,if_neg vr]; omega
  · rw [same,z' w,out_copies,into_copies,if_pos rfl,if_neg wR]; omega

/-- **A least counterexample.** Everything that holds on it for free, in one place. -/
theorem least_facts (c : Connected G) (d : Within G r) (k : IsKConnected G 2) (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    sites G (Hole A B) + 2 * piRooted G c r 1 ≤ sites G (Csite A B) + 2 * pairSum G A + 2 * (oddCount G B + pairSum G B) ∧
      (∀ w, G.adj w r → 2 * A w + B w + nearby G A B w r ≤ 3) ∧
      ∀ y g, y ≠ r → G.adj y g → G.adj g r → 2 * A y + B y + 4 * min 1 (A g) + nearby G A B y g ≤ 7 := by
  have br := B_root_zero (piRooted_spec G c r 1).1 big bad
  exact ⟨hole_budget big,fun w h => door_law bad br h,fun y g a b e => load_law bad br a b e⟩
end Seven
#print axioms Seven.hole_budget
#print axioms Seven.door_law
#print axioms Seven.least_facts
