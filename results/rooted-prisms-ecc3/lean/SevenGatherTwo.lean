import SevenGather

/-! # Two piles joined by single pebbles

In a loss with six donor pairs, five on an odd site `x` and one on `g`, no walk through sites of the
prism with an odd number of pebbles joins `g` to `x`, in either layer: `gather` would give a loss with
all six pairs on `x`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x g : V} {A B : Board V}

theorem fin01 (h : (0 : Fin 2) = 1) : False := absurd h (by decide)

theorem mass_shift (gx : g ≠ x) (pair : 2 ≤ B g) : mass G (shift B g x) = mass G B := by
  have h : addBoard (shift B g x) (single g 2) = addBoard B (single x 2) := by
    funext v
    simp only [addBoard,single]
    by_cases vx : v = x
    · subst vx; rw [shift_x,if_neg (Ne.symm gx),if_pos rfl]
    by_cases vg : v = g
    · subst vg; rw [shift_g gx,if_pos rfl,if_neg vx]; omega
    · rw [shift_o vx vg,if_neg vg,if_neg vx]
  have := congrArg (mass G) h
  rw [mass_add,mass_add,mass_single,mass_single] at this
  omega

theorem shift_mod (gx : g ≠ x) (pair : 2 ≤ B g) (v : V) : shift B g x v % 2 = B v % 2 := by
  by_cases vx : v = x
  · subst vx; rw [shift_x]; omega
  by_cases vg : v = g
  · subst vg; rw [shift_g gx]; omega
  · rw [shift_o vx vg]

theorem odd_shift (gx : g ≠ x) (pair : 2 ≤ B g) : oddCount G (shift B g x) = oddCount G B := by
  unfold oddCount
  have : (fun v => decide (shift B g x v % 2 = 1)) = fun v => decide (B v % 2 = 1) := by
    funext v; rw [shift_mod gx pair v]
  rw [this]

theorem even_shift (gx : g ≠ x) (pair : 2 ≤ B g) : evenCount G (shift B g x) = evenCount G B := by
  have a := evenCount_add_oddCount G (shift B g x)
  have b := evenCount_add_oddCount G B
  rw [odd_shift gx pair] at a; omega

theorem pair_shift (gx : g ≠ x) (pair : 2 ≤ B g) : pairSum G (shift B g x) = pairSum G B := by
  have a := mass_eq_two_pairSum_add_odd G (shift B g x)
  have b := mass_eq_two_pairSum_add_odd G B
  rw [odd_shift gx pair,mass_shift gx pair] at a; omega

/-- The move in the donor layer, seen in the prism. -/
theorem two_shift (g x : V) : two A (shift B g x) = shift (two A B) (g,(1 : Fin 2)) (x,1) := by
  funext q
  obtain ⟨v,i⟩ := q
  rcases (by omega : i = 0 ∨ i = 1) with e | e
  · subst e
    have a : ¬ ((v,(0 : Fin 2)) = (x,1)) := fun h => fin01 (congrArg Prod.snd h)
    have b : ¬ ((v,(0 : Fin 2)) = (g,1)) := fun h => fin01 (congrArg Prod.snd h)
    rw [shift_o a b]; rfl
  · subst e
    by_cases vx : v = x
    · subst vx; rw [shift_x]; show shift B g v v = B v + 2; exact shift_x
    have a : ¬ ((v,(1 : Fin 2)) = (x,1)) := fun h => vx (congrArg Prod.fst h)
    by_cases vg : v = g
    · subst vg; rw [shift_g a]; show shift B v x v = B v - 2; exact shift_g vx
    have b : ¬ ((v,(1 : Fin 2)) = (g,1)) := fun h => vg (congrArg Prod.fst h)
    rw [shift_o a b]; exact shift_o vx vg

/-- **Two piles, joined.** -/
theorem no_linked_pair {c : Connected G} (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (L : Left G c r A B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (six : pairSum G B = 6)
    (ar : A r = 0) (br : B r = 0) (one : ∀ v, A v ≤ 1) (gx : g ≠ x) (odd : B x % 2 = 1)
    (pair : 2 ≤ B g) (top : B g ≤ 3) (low : ∀ v, v ≠ x → v ≠ g → B v ≤ 1)
    (way : Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) : False := by
  have xr : x ≠ r := fun e => by rw [e,br] at odd; omega
  have gr : g ≠ r := fun e => by rw [e,br] at pair; omega
  have n1 : ∀ u v : V, ((u,(1 : Fin 2)) ≠ (v,0)) :=
    fun u v h => fin01 (congrArg Prod.snd h).symm
  have bad' : ¬ Solves (Cart G K2Graph) (two A (shift B g x)) (r,0) := by
    intro win
    rw [two_shift] at win
    refine bad (gather (r := ((r,(0 : Fin 2)) : V × Fin 2)) ar (n1 x r) (n1 g r)
      (fun h => gx (congrArg Prod.fst h)) odd pair top (fun q a b => ?_) way win)
    obtain ⟨v,i⟩ := q
    rcases (by omega : i = 0 ∨ i = 1) with e | e
    · subst e; exact one v
    · subst e
      exact low v (fun h => a (by rw [h])) (fun h => b (by rw [h]))
  have L' : Left G c r A (shift B g x) := by
    have pn := L.price; have tot := L.total
    have ev := evenCount_add_oddCount G B
    have eB := mass_eq_two_pairSum_add_odd G B
    have sp := L.split
    refine left_of_loss c d hk below ?_ bad' ?_ ?_ ?_ ?_
    · rw [mass_shift gx pair]; omega
    · rw [odd_shift gx pair,pair_shift gx pair]; omega
    · rw [pair_shift gx pair]; omega
    · rw [pair_shift gx pair]; omega
    · rw [pair_shift gx pair]; omega
  refine six_needs_two_piles (x := x) d hk below L' bad' (by rw [pair_shift gx pair]; exact six) ?_
  intro v q
  apply Classical.byContradiction; intro vx
  by_cases vg : v = g
  · subst vg; rw [shift_g vx] at q; omega
  · rw [shift_o vx vg] at q; have := low v vx vg; omega
end Seven
#print axioms Seven.gather
#print axioms Seven.no_linked_pair
