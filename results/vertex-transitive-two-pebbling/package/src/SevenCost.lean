import SevenSplit

/-! What a cheap winning sub-board of the donor gives. No distance hypothesis is used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `W` removed from `B`. -/
def rest (B W : Board V) : Board V := fun v => B v - W v

omit [DecidableEq V] in
theorem rest_add {B W : Board V} (le : leBoard W B) : addBoard W (rest B W) = B := by
  funext v; have := le v; simp only [addBoard,rest]; omega

omit [DecidableEq V] in
/-- If `B` cannot deliver two, removing a winning sub-board leaves a losing one. -/
theorem rest_loses {B W : Board V} (le : leBoard W B) (win : Solves G W r)
    (fail : ¬ Delivers G B r 2) : ¬ Solves G (rest B W) r := by
  intro h
  apply fail
  rw [← rest_add le]
  exact plus (a:=1) (b:=1) win h

omit [DecidableEq V] in
/-- A donor that cannot deliver two is lighter than the price plus any win inside it. -/
theorem light {p : Nat} {B W : Board V} (up : HasRootedUpper G r 1 p) (le : leBoard W B)
    (win : Solves G W r) (fail : ¬ Delivers G B r 2) : mass G B < p + mass G W := by
  have a : mass G (rest B W) < p :=
    Nat.lt_of_not_ge fun t => rest_loses le win fail (up _ t)
  have b : mass G B = mass G W + mass G (rest B W) := by rw [← mass_add,rest_add le]
  omega

omit [DecidableEq V] in
/-- A tight donor with a win of cost `k` has at most `k - 2` pairs. -/
theorem few_pairs {p : Nat} {B W : Board V} (up : HasRootedUpper G r 1 p)
    (t : IsOdd2PPFailure G r p B) (le : leBoard W B) (win : Solves G W r) :
    pairSum G B + 2 ≤ mass G W := by
  have a := light up le win t.1
  have b := t.2
  have c := mass_eq_two_pairSum_add_odd G B
  omega

omit [DecidableEq V] in
/-- The bound needed for the rooted prism theorem: a win of cost at most eight leaves at most six pairs. -/
theorem six_pairs {p : Nat} {B W : Board V} (up : HasRootedUpper G r 1 p)
    (t : IsOdd2PPFailure G r p B) (le : leBoard W B) (win : Solves G W r)
    (cheap : mass G W ≤ 8) : pairSum G B ≤ 6 := by
  have := few_pairs up t le win; omega

/-- With no receiver the splitting does hold: a losing donor is two losing boards
    and at most one further pebble. -/
theorem splits_alone {B : Board V} (fail : ¬ Delivers G B r 2) : Splits G r B := by
  have none : mass G (fun _ : V => 0) = 0 := total_zero_of_all_zero fun _ _ => rfl
  have all : ∀ n, ∀ W : Board V, mass G W = n → leBoard W B → Solves G W r → Splits G r B := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W size le win
      by_cases smaller : ∃ x, 1 ≤ W x ∧ Solves G (less W x 1) r
      · obtain ⟨x,pos,w⟩ := smaller
        have eq : addBoard (less W x 1) (single x 1) = W := by
          funext v; unfold addBoard less single; split
          · next e => subst e; omega
          · rfl
        have m : mass G W = mass G (less W x 1) + 1 := by
          have one : mass G (single x 1) = 1 := mass_single G x 1
          have sum := mass_add G (less W x 1) (single x 1)
          rw [eq,one] at sum; exact sum
        refine ih _ (by omega) _ rfl (fun v => Nat.le_trans ?_ (le v)) w
        unfold less; split <;> omega
      have some : ∃ x, 1 ≤ W x := by
        apply Classical.byContradiction
        intro no
        obtain ⟨E,u,e⟩ := win
        have a := reach_mass_le G u
        have z : mass G W = 0 := total_zero_of_all_zero fun v _ => by
          have : ¬ 1 ≤ W v := fun h => no ⟨v,h⟩
          omega
        have b : E r ≤ mass G E := le_total_of_mem (G.complete r)
        omega
      obtain ⟨x,pos⟩ := some
      refine ⟨less W x 1,rest B W,single x 1,?_,by rw [mass_single]; exact Nat.le_refl 1,
        fun h => smaller ⟨x,pos,h⟩,rest_loses le win fail⟩
      funext v; have := le v
      unfold addBoard less rest single; split
      · next e => subst e; omega
      · omega
  by_cases h : Solves G B r
  · exact all _ B rfl (leBoard_refl B) h
  · refine ⟨B,fun _ => 0,fun _ => 0,rfl,by omega,h,?_⟩
    rintro ⟨E,u,e⟩
    have a := reach_mass_le G u
    have b : E r ≤ mass G E := le_total_of_mem (G.complete r)
    omega
end Seven
