import TreeSpider
open GraphPebbling.Core
namespace Prepub.Tree.Spider
open Site
set_option maxHeartbeats 2100000
variable {m : Nat}

def seven : Board (Site m)
  | c _ => 7
  | _ => 0

def quota : Board (Site m)
  | b _ => 1
  | c _ => 3
  | _ => 0

def demand : Board (Site m)
  | a _ => 1
  | b _ => 3
  | _ => 0

theorem junction (x : Site m) : incoming (tree hub) quota x = demand x := by
  let donor := match x with
  | a j => b j
  | b j => c j
  | _ => hub
  have eq : (fun z => if z ≠ hub ∧ (tree hub).up z = x then quota z else 0)
      = single donor (demand x) := by
    funext z
    change (if z ≠ hub ∧ parent hub z = x then quota z else 0) = _
    cases x <;> cases z <;> simp [donor,demand,quota,parent,single]
  unfold incoming
  rw [eq]
  exact mass_single _ _ _

theorem seven_loses : ¬ Delivers (star m) seven hub 1 := by
  apply plain_fails (tree hub) (f:=quota)
  refine ⟨rfl,fun v => ?_⟩
  rw [junction]
  cases v <;> simp [quota,seven,demand]

theorem price_lower (m : Nat) : 7*m+1 ≤ piK (star m) (conn m) 1 := by
  have q := piK_gt_of_fail _ (conn m) 1 seven_loses
  rw [sum] at q
  change 0+total (List.finRange m) (fun _ => 7) < _ at q
  rw [total_const,List.length_finRange] at q; omega

/-- Transfer a worst root without choosing it or computing the tree price. -/
theorem product_lower (n : 1 ≤ m) (t : Nat) (pos : 1 ≤ t) :
    piK (star m) (conn m) t + m ≤
       piK (Strong (star m) edge2) (sc (conn m) ec) t := by
  have n2 : 2 ≤ (star m).order := by rw [size]; omega
  have hp := Nat.lt_of_lt_of_le (positive (tree hub) (conn m) pos)
    (piRooted_le_piK _ (conn m) hub t)
  obtain ⟨r,A,u,h⟩ := (piK_spec _ (conn m) t).2 hp
  have f := piRooted_gt_of_fail _ (conn m) r t h
  have p := piRooted_le_piK _ (sc (conn m) ec) (r,false) t
  rw [Tree.exact (tree r) (conn m) n2 false t pos] at p
  have := many r
  omega

/-- Even if the final additive constant 2 in AHK 4.4 is replaced by any
nonnegative R, a spider with R+2 arms violates the resulting bound.
All quantities are doubled to avoid rational arithmetic. -/
theorem arbitrary_gap (R : Nat) :
    let m := R+2
    max (piK (star m) (conn m) 1 * piK edge2 ec 1)
        (2 * (star m).order * edge2.order) + 2*R <
    2 * piK (Strong (star m) edge2) (sc (conn m) ec) 1 := by
  dsimp only
  have h := product_lower (m:=R+2) (by omega) 1 (by omega)
  have p := price_lower (R+2)
  have k := Nat.mul_le_mul_left (piK (star (R+2)) (conn (R+2)) 1)
    (piK_le_of_upper edge2 ec 1 edge_upper)
  rw [size,show edge2.order = 2 by rfl]
  omega

theorem beyond_conjecture (R : Nat) :
    let m := R+4
    max (piK (star m) (conn m) 1 * piK edge2 ec 1)
        (2 * (star m).order * edge2.order) + 4 + 2*R <
    2 * piK (Strong (star m) edge2) (sc (conn m) ec) 1 := by
  have h := arbitrary_gap (R+2)
  dsimp only at h ⊢
  rw [Nat.add_assoc,show 4+2*R = 2*(R+2) by omega] <;> try exact h
end Prepub.Tree.Spider
