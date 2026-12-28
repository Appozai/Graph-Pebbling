import GateRowCount
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.GateRow
open Diagonal Charge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x z : V} {s i j : W}
  {C D : Board (V × W)} {U Y : Board W} {F : V → Bool}

def RadiusTwo (G : Graph V) (r : V) :=
  ∀ x, ∃ z, Near G x z ∧ Near G z r

theorem select (a : RadiusTwo G r) : ∃ f, Forest G r f := by
  classical
  let f := fun x => if Near G x r then x else Classical.choose (a x)
  have k (x : V) : Near G x (f x) ∧ Near G (f x) r := by
    unfold f
    split
    · next p => exact ⟨.inl rfl,p⟩
    exact Classical.choose_spec (a x)
  have own (x : V) (p : Near G x r) : f x = x := by simp [f,p]
  exact ⟨f,own r (.inl rfl),fun x => own _ (k x).2,fun x => (k x).1,fun x => (k x).2⟩

theorem price (g : Connected G) (b : Connected H) (ord : 2 ≤ H.order)
    {f : V → V} (t : Forest G r f) (s : W) :
    piRooted (Strong G H) (sc g b) (r,s) 1 ≤
      mass G (allowance f H.order (piRooted H b s 1)) := by
  apply piRooted_le_of_upper
  intro C h
  apply Classical.byContradiction
  intro bad
  have := ledger b ord t (C:=C) (s:=s) bad
  omega

theorem one_side (g : Connected G) (b : Connected H) (a : RadiusTwo G r)
    (ord : 2 ≤ H.order) (s : W) :
    piRooted (Strong G H) (sc g b) (r,s) 1 ≤ G.order * piRooted H b s 1 := by
  obtain ⟨_,t⟩ := select a
  apply Nat.le_trans (price g b ord t s)
  rw [show G.order * piRooted H b s 1 = mass G (fun _ => piRooted H b s 1)
      from (total_const _ _).symm]
  apply mass_mono
  intro z
  unfold allowance
  split
  · exact Nat.le_refl _
  exact piRooted_ge_order H b s

theorem trivial (g : Connected G) (b : Connected H) (ord : H.order < 2)
    (r : V) (s : W) :
    piRooted (Strong G H) (sc g b) (r,s) 1 ≤ piRooted G g r 1 := by
  have v : H.verts = [s] := by
    have p := H.complete s
    unfold Graph.order at ord
    generalize H.verts = L at *
    cases L with
    | nil => contradiction
    | cons x xs =>
        cases xs with
        | nil => simp at p; rw [p]
        | cons y ys => simp at ord; omega
  apply piRooted_le_of_upper
  intro C h
  apply Classical.byContradiction
  intro bad
  have w := embed g (C:=C) (s:=s) (r:=r) bad
  change _ ≤ mass (Cart G H) C at h
  rw [mass_cart_eq_sum_fibres,v] at h
  simp at h
  omega

theorem rooted (g : Connected G) (b : Connected H) (a : RadiusTwo G r) (s : W) :
    piRooted (Strong G H) (sc g b) (r,s) 1 ≤ piRooted G g r 1 * piRooted H b s 1 := by
  by_cases p : 2 ≤ H.order
  · exact Nat.le_trans (one_side g b a p s) (Nat.mul_le_mul_right _ (piRooted_ge_order G g r))
  exact Nat.le_trans (trivial g b (by omega) r s) (Nat.le_mul_of_pos_right _
    (Nat.lt_of_lt_of_le (List.length_pos_of_mem (H.complete s)) (piRooted_ge_order H b s)))

theorem global_order (g : Connected G) (b : Connected H) (d : Dia G) (ord : 2 ≤ H.order) :
    piK (Strong G H) (sc g b) 1 ≤ G.order * piK H b 1 := by
  apply piK_le_of_upper
  rintro ⟨r,s⟩ C w
  have u : RadiusTwo G r := fun x => by
    obtain ⟨z,m,n⟩ := witness d x r
    exact ⟨_,m,reverse n⟩
  apply (piRooted_spec _ (sc g b) (r,s) 1).1
  exact Nat.le_trans (one_side g b u ord s)
    (Nat.le_trans (Nat.mul_le_mul_left _ (piRooted_le_piK H b s 1)) w)

theorem product (g : Connected G) (b : Connected H) (d : Dia G) :
    piK (Strong G H) (sc g b) 1 ≤ piK G g 1 * piK H b 1 := by
  apply piK_le_of_upper
  rintro ⟨r,s⟩ C w
  have u : RadiusTwo G r := fun x => by
    obtain ⟨z,m,n⟩ := witness d x r
    exact ⟨_,m,reverse n⟩
  apply (piRooted_spec _ (sc g b) (r,s) 1).1
  exact Nat.le_trans (rooted g b u s)
    (Nat.le_trans (Nat.mul_le_mul (piRooted_le_piK G g r 1) (piRooted_le_piK H b s 1)) w)

theorem necessary (g : Connected G) (b : Connected H)
    (bad : piK G g 1 * piK H b 1 < piK (Strong G H) (sc g b) 1) :
    ∃ r s, ¬ RadiusTwo G r ∧ ¬ RadiusTwo H s ∧
      piK G g 1 * piK H b 1 < piRooted (Strong G H) (sc g b) (r,s) 1 := by
  obtain ⟨⟨r,s⟩,C,w,l⟩ := (piK_spec _ (sc g b) 1).2 (by omega)
  have u := piRooted_gt_of_fail _ (sc g b) (r,s) 1 l
  have m := Nat.mul_le_mul (piRooted_le_piK G g r 1) (piRooted_le_piK H b s 1)
  refine ⟨r,s,fun k => ?_,fun k => ?_,by omega⟩
  · have := rooted g b k s; omega
  have v := Nat.le_trans (commute g b r s 1) (rooted b g k r)
  rw [Nat.mul_comm] at v
  omega

end Prepub.GateRow
