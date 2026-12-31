import SevenLock

/-! General bounds on a losing board of the prism. `f = pairSum B`, `j = pairSum A`,
    `s = oddCount B + f - p`. No distance or connectivity hypothesis is used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.deprecated false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- In a loss the donor with every receiver pair dropped into it cannot deliver two. -/
theorem drop_fails {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    ¬ Delivers G (addBoard B (halfFloor A)) r 2 := by
  intro h
  have e : K2Graph.adj 0 1 := show (0 : Fin 2) ≠ 1 by decide
  obtain ⟨D,w,l,_⟩ := reach_sweep_fibre G K2Graph e (two A B)
  rw [two_zero,two_one] at l
  obtain ⟨E,v,b⟩ := PrismObstruction.cross (delivers_mono _ l h)
  exact bad ⟨E,reach_trans w v,b⟩

/-- Every win inside the donor with the receiver pairs dropped in is expensive. -/
theorem both_light {p : Nat} {A B W : Board V} (up : HasRootedUpper G r 1 p)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (le : leBoard W (addBoard B (halfFloor A))) (win : Solves G W r) :
    mass G B + pairSum G A < p + mass G W := by
  have h := light up le win (drop_fails bad)
  rw [mass_add] at h
  exact h

/-- The bound `f + j + s < cost`, for a donor with `oddCount B + f = p + s`. -/
theorem pairs_bound {p s : Nat} {A B W : Board V} (up : HasRootedUpper G r 1 p)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (gap : p + s ≤ oddCount G B + pairSum G B)
    (le : leBoard W (addBoard B (halfFloor A))) (win : Solves G W r) :
    pairSum G B + pairSum G A + s < mass G W := by
  have a := both_light up bad le win
  have b := mass_eq_two_pairSum_add_odd G B
  omega

/-- A loss at total `2p` has `s ≥ 1`. -/
theorem gap_pos {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (size : 2 * p ≤ mass G A + mass G B) :
    p + 1 ≤ oddCount G B + pairSum G B := by
  have a : mass G (addBoard A (halfFloor B)) < p :=
    Nat.lt_of_not_ge fun t => sweep_loses bad (up _ t)
  rw [mass_add] at a
  have b := mass_eq_two_pairSum_add_odd G B
  have c : mass G (halfFloor B) = pairSum G B := rfl
  omega

/-- One donor move into an even site trades a pair for an odd site. -/
theorem fill_one {B : Board V} {x y : V} (a : G.adj x y) (pair : 2 ≤ B x) (even : B y % 2 = 0) :
    ∃ E, Reach G B E ∧ pairSum G E + 1 = pairSum G B ∧ oddCount G E = oddCount G B + 1 := by
  have ne : x ≠ y := fun e => G.irrefl x (by rw [← e] at a; exact a)
  let E : Board V := fun v => if v = x then B x - 2 else if v = y then B y + 1 else B v
  have st : Step G B E := by
    refine ⟨x,y,a,pair,?_,?_,?_⟩
    · simp only [E,if_true]; omega
    · simp only [E,if_neg (Ne.symm ne),if_true]
    · intro w wx wy; simp only [E,if_neg wx,if_neg wy]
  have half : pairSum G E + 1 = pairSum G B := by
    have eq : addBoard (halfFloor E) (single x 1) = halfFloor B := by
      funext v
      by_cases vx : v = x
      · subst vx; simp only [addBoard,halfFloor,single,E,if_true]; omega
      by_cases vy : v = y
      · subst vy; simp only [addBoard,halfFloor,single,E,if_neg vx,if_true]; omega
      simp only [addBoard,halfFloor,single,E,if_neg vx,if_neg vy]; omega
    have m := mass_add G (halfFloor E) (single x 1)
    rw [eq,mass_single] at m
    exact m.symm
  have m := step_mass G st
  have e1 := mass_eq_two_pairSum_add_odd G B
  have e2 := mass_eq_two_pairSum_add_odd G E
  exact ⟨E,.tail (.refl _) st,half,by omega⟩

/-- **Fill reduction.** Every donor plays, keeping `oddCount + pairSum`, to one whose pair
    sites have only odd neighbours. -/
theorem fill (B : Board V) : ∃ E k, Reach G B E ∧ pairSum G E + k = pairSum G B ∧
    oddCount G E = oddCount G B + k ∧ ∀ x y, 2 ≤ E x → G.adj x y → E y % 2 = 1 := by
  generalize h : pairSum G B = m
  induction m using Nat.strongRecOn generalizing B with
  | ind m ih =>
    by_cases c : ∃ x y, 2 ≤ B x ∧ G.adj x y ∧ B y % 2 = 0
    · obtain ⟨x,y,p,a,z⟩ := c
      obtain ⟨E,w,f,o⟩ := fill_one a p z
      obtain ⟨F,k,v,g,q,t⟩ := ih (pairSum G E) (by omega) E rfl
      exact ⟨F,k+1,reach_trans w v,by omega,by omega,t⟩
    · refine ⟨B,0,.refl _,by omega,by omega,?_⟩
      intro x y p a
      apply Classical.byContradiction
      intro z
      exact c ⟨x,y,p,a,by omega⟩

/-- Failing two is inherited along play. -/
theorem fails_after {B E : Board V} (w : Reach G B E) (fail : ¬ Delivers G B r 2) :
    ¬ Delivers G E r 2 :=
  fun ⟨F,v,h⟩ => fail ⟨F,reach_trans w v,h⟩

/-- A loss with `s = 1` needs a fill: a fill-free donor with a pair already wins. -/
theorem fill_needed {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (size : p ≤ mass G A + pairSum G B + 1) {x : V} (pair : 2 ≤ B x) :
    ∃ y, G.adj x y ∧ B y % 2 = 0 := by
  obtain ⟨y,a,e,_⟩ := critical up size bad pair
  exact ⟨y,a,e⟩

/-- Sites odd in both boards. -/
def bothOdd (G : Graph V) (A B : Board V) : Nat :=
  total G.verts (fun v => if A v % 2 = 1 ∧ B v % 2 = 1 then 1 else 0)

/-- Few sites fail to be odd in both boards. The root is the extra one on the left. -/
theorem both_odd {A B : Board V} (ra : A r = 0) (rb : B r = 0) :
    oddCount G A + oddCount G B + 1 ≤ G.order + bothOdd G A B := by
  have oa : oddCount G A = total G.verts (fun v => A v % 2) := by
    have a := mass_eq_two_pairSum_add_odd G A
    have b : mass G A = 2 * pairSum G A + total G.verts (fun v => A v % 2) := by
      unfold mass pairSum
      rw [← total_scale_left, ← total_add]
      exact total_congr fun v _ => by omega
    omega
  have ob : oddCount G B = total G.verts (fun v => B v % 2) := by
    have a := mass_eq_two_pairSum_add_odd G B
    have b : mass G B = 2 * pairSum G B + total G.verts (fun v => B v % 2) := by
      unfold mass pairSum
      rw [← total_scale_left, ← total_add]
      exact total_congr fun v _ => by omega
    omega
  have one : G.order = total G.verts (fun _ => 1) := by
    rw [total_const]; unfold Graph.order; omega
  have root : 1 = total G.verts (single r 1) := (mass_single G r 1).symm
  rw [oa,ob,one]
  unfold bothOdd
  rw [← total_add, ← total_add]
  calc _ = total G.verts (fun v => A v % 2 + B v % 2) + total G.verts (single r 1) := by rw [← root]
    _ = total G.verts (fun v => (A v % 2 + B v % 2) + single r 1 v) := (total_add _ _ _).symm
    _ ≤ _ := by
      apply total_le_total
      intro v _
      by_cases h : v = r
      · subst h; simp [single,ra,rb]
      · simp only [single,if_neg h]; split <;> omega
end Seven
