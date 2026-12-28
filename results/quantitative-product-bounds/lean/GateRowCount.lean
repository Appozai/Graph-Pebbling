import GateRowBound
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.GateRow
open Diagonal Charge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x z : V} {s i j : W}
  {C D : Board (V × W)} {U Y : Board W} {F : V → Bool}

/-- A star forest whose centers are the root and a subset of its neighbors. -/
structure Forest (G : Graph V) (r : V) (f : V → V) : Prop where
  fixed : f r = r
  stable : ∀ x, f (f x) = f x
  step : ∀ x, Near G x (f x)
  last : ∀ x, Near G (f x) r

variable {f : V → V}

def meter (G : Graph V) (f : V → V) (C : Board (V × W)) (i : W) : Board V :=
  addBoard (fun z => C (z,i) % 2) (pushBoard G f (fun x => 2*(C (x,i)/2)))

theorem conserve (G : Graph V) (f : V → V) (C : Board (V × W)) (i : W) :
    mass G (meter G f C i) = mass G (fibre C i) := by
  unfold meter
  rw [mass_add,pushBoard_mass,← mass_add]
  have e : addBoard (fun z => C (z,i) % 2) (fun x => 2*(C (x,i)/2)) = fibre C i := by
    funext x; exact Nat.mod_add_div _ _
  rw [e]

theorem transpose (l : List V) (m : List W) (a : W → Board V) :
    total l (fun z => total m (fun i => a i z)) = total m (fun i => total l (a i)) := by
  induction l with
  | nil => simp [total_const]
  | cons z l ih => simp only [total_cons,ih,total_add]

theorem account (G : Graph V) (H : Graph W) (f : V → V) (C : Board (V × W)) :
    mass G (fun z => mass H (fun i => meter G f C i z)) = mass (Strong G H) C := by
  unfold mass
  rw [transpose G.verts H.verts (meter G f C)]
  change _ = mass (Cart G H) C
  rw [mass_cart_eq_sum_fibres]
  exact total_congr (fun i _ => conserve G f C i)

def assigned (f : V → V) (z x : V) := decide (x ≠ z ∧ f x = z)

theorem center (G : Graph V) (C : Board (V × W)) (a : f z=z) :
    (fun i => meter G f C i z) = score G (assigned f z) z C := by
  funext i
  have e : pushBoard G f (fun x => 2*(C (x,i)/2)) z =
      mass G (addBoard (single z (2*(C (z,i)/2))) (pairs G (assigned f z) C i)) := by
    apply total_congr
    intro x _
    by_cases q : x=z
    · subst x; simp [pairs,addBoard,assigned,single,a]
    simp [pairs,addBoard,assigned,single,q]
  simp only [meter, addBoard, score]
  rw [e,mass_add,mass_single]
  omega

theorem leaf (t : Forest G r f) (C : Board (V × W)) (a : f z ≠ z) (i : W) :
    meter G f C i z ≤ 1 := by
  have e : pushBoard G f (fun x => 2*(C (x,i)/2)) z = 0 := by
    apply total_zero_of_all_zero
    intro x _
    have u : f x ≠ z := by intro k; subst z; exact a (t.stable x)
    simp [u]
  simp only [meter, addBoard]
  rw [e]; omega

def allowance (f : V → V) (m q : Nat) : Board V := fun x => if f x=x then q else m

theorem ledger (b : Connected H) (ord : 2 ≤ H.order) (t : Forest G r f)
    (bad : Miss (Strong G H) C (r,s)) :
    mass (Strong G H) C + 1 ≤ mass G (allowance f H.order (piRooted H b s 1)) := by
  have l : leBoard (addBoard (fun z => mass H (fun i => meter G f C i z)) (single r 1))
      (allowance f H.order (piRooted H b s 1)) := by
    intro z
    simp only [addBoard,single,allowance]
    by_cases a : f z=z
    · rw [ite_eq_left a,center G C a]
      apply bound b ord (by simpa [a] using t.last z) (by simp [assigned]) _ bad
      intro x q
      simp [assigned] at q
      have e := t.step x
      rw [q.2] at e
      exact e.resolve_left q.1
    have d : z ≠ r := by rintro rfl; exact a t.fixed
    have w := mass_mono H (show leBoard (fun i => meter G f C i z) (fun _ => 1)
      from leaf t C a)
    simpa [mass,total_const,Graph.order,a,d] using w
  have e := mass_mono G l
  rw [mass_add,mass_single,account] at e
  exact e

end Prepub.GateRow
