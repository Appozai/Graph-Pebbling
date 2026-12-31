import CutNine
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {B T : Board V} {r : V} {k : Nat} {F : TokenFrame G r}

/-- Every side at `r` with at most `m` border sites leaves only one vertex beyond the border. -/
def Lonely (G : Graph V) (r : V) (m : Nat) : Prop :=
  ∀ X, Side G r X → sites G (Border G X) ≤ m →
    ∀ p q, ¬ X p → ¬ Border G X p → ¬ X q → ¬ Border G X q → p = q

/-- Three moves out of a pile of six reach the root through an occupied site. -/
theorem piles_five (c : Connected G) (d : Within G r)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (p : Packed G B) (z1 : 1 ≤ zeroCount G B)
    (z : 6 ≤ zeroCount G B + (piK G c 1 - G.order)) : ∀ q, B q ≤ 5 := by
  intro q
  apply Nat.le_of_not_lt; intro big
  have hr := root_empty c sc bad
  have near := gates_low c sc bad (by omega)
  obtain ⟨n, ln, w⟩ := d q
  cases w with
  | refl => omega
  | @step _ u _ _ qu w =>
    have bu := p q (by omega) u qu
    have a1 : u ≠ q := fun i => G.irrefl q (i ▸ qu)
    cases w with
    | refl => omega
    | @step _ y _ _ uy w =>
      have pay : Delivers G (addBoard (single q 6) (single u 1)) y 2 :=
        move_one (k := 2) uy (delivers_plus (i := 3) (j := 1) (move_one (k := 3) qu (lone q 6)) (lone u 1))
      have le : leBoard (addBoard (single q 6) (single u 1)) B := fun t => by
        by_cases i : t = q
        · subst i; simp [addBoard, single, Ne.symm a1]; omega
        by_cases j : t = u
        · subst j; simp [addBoard, single, a1]; omega
        simp [addBoard, single, i, j]
      have win : Solves G (addBoard (single q 6) (single u 1)) r := by
        cases w with
        | refl => exact ⟨_, pay.choose_spec.1, Nat.le_trans (by decide) pay.choose_spec.2⟩
        | @step _ s _ _ ys w =>
          cases w with
          | step => omega
          | refl => exact near_two ys pay
      have := no_cheap c sc bad le win
      simp only [mass_add, mass_single] at this; omega

/-- Row win with a pile of four next to `p` and two more piles next to `p`: eleven pebbles. -/
theorem row_four (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (ten : 10 ≤ zeroCount G B + (piK G c 1 - G.order))
    {p x y g a b : V} (px : G.adj p x) (xy : G.adj x y) (yg : G.adj y g) (gr : G.adj g r)
    (ap : G.adj a p) (bp : G.adj b p) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (Bp : 2 ≤ B p) (Bx : 4 ≤ B x) (By : B y = 1) (Ba : 2 ≤ B a) (Bb : 2 ≤ B b) : False := by
  have w : Delivers G (addBoard (addBoard (addBoard (addBoard (single a 2) (single b 2)) (single p 2)) (single x 4))
      (single y 1)) g 2 :=
    move_one (k := 2) yg (delivers_plus (i := 3) (j := 1) (move_one (k := 3) xy
      (delivers_plus (i := 2) (j := 4) (move_one (k := 2) px (delivers_plus (i := 2) (j := 2)
        (delivers_plus (i := 1) (j := 1) (move_one (k := 1) ap (lone a 2)) (move_one (k := 1) bp (lone b 2)))
        (lone p 2))) (lone x 4))) (lone y 1))
  have e1 : p ≠ x := fun i => G.irrefl x (i ▸ px)
  have e2 : a ≠ p := fun i => G.irrefl p (i ▸ ap)
  have e3 : b ≠ p := fun i => G.irrefl p (i ▸ bp)
  have f (v : V) (h : 2 ≤ B v) : v ≠ y := fun i => by rw [i] at h; omega
  have f1 := f p Bp; have f2 := f x (by omega); have f3 := f a Ba; have f4 := f b Bb
  have := no_cheap c sc bad (fun t => by
    simp only [addBoard, single]
    by_cases i1 : t = a
    · subst i1; simp [ab, ax, e2, f3]; omega
    by_cases i2 : t = b
    · subst i2; simp [i1, bx, e3, f4]; omega
    by_cases i3 : t = p
    · subst i3; simp [i1, i2, e1, f1]; omega
    by_cases i4 : t = x
    · subst i4; simp [i1, i2, i3, f2]; omega
    by_cases i5 : t = y
    · subst i5; simp [i1, i2, i3, i4]; omega
    simp [i1, i2, i3, i4, i5]) (near_two gr w)
  simp only [mass_add, mass_single] at this; omega

/-- Row win with a feeder of three next to `p` and another feeder: eight pebbles. -/
theorem row_three (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (ten : 8 ≤ zeroCount G B + (piK G c 1 - G.order))
    {p x y g l : V} (px : G.adj p x) (xy : G.adj x y) (yg : G.adj y g) (gr : G.adj g r)
    (ly : G.adj l y) (lx : l ≠ x) (lp : l ≠ p)
    (Bp : 2 ≤ B p) (Bx : 3 ≤ B x) (By : B y = 1) (Bl : 2 ≤ B l) : False := by
  have w : Delivers G (addBoard (addBoard (addBoard (single p 2) (single x 3)) (single l 2)) (single y 1)) g 2 :=
    move_one (k := 2) yg (delivers_plus (i := 3) (j := 1) (delivers_plus (i := 2) (j := 1)
      (move_one (k := 2) xy (delivers_plus (i := 1) (j := 3) (move_one (k := 1) px (lone p 2)) (lone x 3)))
      (move_one (k := 1) ly (lone l 2))) (lone y 1))
  have e1 : p ≠ x := fun i => G.irrefl x (i ▸ px)
  have f (v : V) (h : 2 ≤ B v) : v ≠ y := fun i => by rw [i] at h; omega
  have f1 := f p Bp; have f2 := f x (by omega); have f3 := f l Bl
  have := no_cheap c sc bad (fun t => by
    simp only [addBoard, single]
    by_cases i1 : t = p
    · subst i1; simp [e1, Ne.symm lp, f1]; omega
    by_cases i2 : t = x
    · subst i2; simp [i1, Ne.symm lx, f2]; omega
    by_cases i3 : t = l
    · subst i3; simp [i1, i2, f3]; omega
    by_cases i5 : t = y
    · subst i5; simp [i1, i2, i3]; omega
    simp [i1, i2, i3, i5]) (near_two gr w)
  simp only [mass_add, mass_single] at this; omega

/-- The same row when the second feeder is `p` itself: ten pebbles. -/
theorem row_self (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (ten : 10 ≤ zeroCount G B + (piK G c 1 - G.order))
    {p x y g a b : V} (px : G.adj p x) (xy : G.adj x y) (yg : G.adj y g) (gr : G.adj g r) (py : G.adj p y)
    (ap : G.adj a p) (bp : G.adj b p) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (Bp : 2 ≤ B p) (Bx : 3 ≤ B x) (By : B y = 1) (Ba : 2 ≤ B a) (Bb : 2 ≤ B b) : False := by
  have e1 : p ≠ x := fun i => G.irrefl x (i ▸ px)
  have e2 : a ≠ p := fun i => G.irrefl p (i ▸ ap)
  have e3 : b ≠ p := fun i => G.irrefl p (i ▸ bp)
  have f (v : V) (h : 2 ≤ B v) : v ≠ y := fun i => by rw [i] at h; omega
  have f1 := f p Bp; have f2 := f x (by omega); have f3 := f a Ba; have f4 := f b Bb
  have w : Delivers G (addBoard (addBoard (addBoard (single a 2) (single b 2)) (single x 3))
      (addBoard (single p 2) (single y 1))) g 2 := by
    -- `a` and `p` feed `x`, `b` and nothing else is needed at `y`
    have q1 : Delivers G (addBoard (addBoard (single a 2) (single b 2)) (single p 2)) p 4 :=
      delivers_plus (i := 2) (j := 2) (delivers_plus (i := 1) (j := 1)
        (move_one (k := 1) ap (lone a 2)) (move_one (k := 1) bp (lone b 2))) (lone p 2)
    obtain ⟨E, r1, h1⟩ := q1
    have q2 : Delivers G (addBoard (single p 4) (addBoard (single x 3) (single y 1))) g 2 := by
      have s1 : Delivers G (addBoard (addBoard (single p 2) (single x 3)) (addBoard (single p 2) (single y 1))) g 2 :=
        move_one (k := 2) yg (delivers_plus (i := 2) (j := 2)
          (move_one (k := 2) xy (delivers_plus (i := 1) (j := 3) (move_one (k := 1) px (lone p 2)) (lone x 3)))
          (delivers_plus (i := 1) (j := 1) (move_one (k := 1) py (lone p 2)) (lone y 1)))
      exact GraphPebbling.Core.delivers_mono G (fun t => by
        simp only [addBoard, single]; split <;> omega) s1
    have q3 : Delivers G (addBoard E (addBoard (single x 3) (single y 1))) g 2 :=
      GraphPebbling.Core.delivers_mono G (fun t => by
        by_cases i : t = p
        · subst i; simp only [addBoard, single, ite_true]; omega
        · simp only [addBoard, single, i, ite_false]; omega) q2
    obtain ⟨H, r2, h2⟩ := q3
    refine GraphPebbling.Core.delivers_mono G (fun t => ?_) ⟨H, reach_trans (reach_add G r1 (.refl _)) r2, h2⟩
    simp only [addBoard]; omega
  have := no_cheap c sc bad (fun t => by
    simp only [addBoard, single]
    by_cases i1 : t = a
    · subst i1; simp [ab, ax, e2, f3]; omega
    by_cases i2 : t = b
    · subst i2; simp [i1, bx, e3, f4]; omega
    by_cases i3 : t = p
    · subst i3; simp [i1, i2, e1, f1]; omega
    by_cases i4 : t = x
    · subst i4; simp [i1, i2, i3, f2]; omega
    by_cases i5 : t = y
    · subst i5; simp [i1, i2, i3, i4]; omega
    simp [i1, i2, i3, i4, i5]) (near_two gr w)
  simp only [mass_add, mass_single] at this; omega

end Cut
#print axioms Cut.piles_five
#print axioms Cut.row_four
#print axioms Cut.row_three
#print axioms Cut.row_self
