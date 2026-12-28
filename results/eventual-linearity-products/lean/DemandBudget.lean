import LocalTools
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V}

/-- Cost of satisfying the demand from one pile. -/
def bill (G : Graph V) (c : V → V → Nat) (D : Board V) (x : V) :=
  mass G (fun y => D y * c x y)

def scale (k : Nat) (D : Board V) : Board V := fun y => k * D y

theorem scale_mass (G : Graph V) (k : Nat) (D : Board V) :
    mass G (scale k D) = k * mass G D := total_scale_left _ _ _

theorem scale_bill (G : Graph V) (k : Nat) (c : V → V → Nat) (D : Board V) (x : V) :
    bill G c (scale k D) x = k * bill G c D x := by
  unfold bill scale mass
  simp only [Nat.mul_assoc, total_scale_left]

theorem positive_site {B : Board V} (h : 0 < mass G B) : ∃ x, 0 < B x := by
  apply Classical.byContradiction
  intro bad
  have eq : mass G B = 0 := total_zero_of_all_zero fun x _ =>
    Nat.eq_zero_of_not_pos fun p => bad ⟨x,p⟩
  omega

theorem mass_le_bill (G : Graph V) {c : V → V → Nat}
    (pos : ∀ x y, 0 < c x y) (D : Board V) (x : V) :
    mass G D ≤ bill G c D x := by
  apply mass_mono
  intro y
  exact Nat.le_mul_of_pos_right (D y) (pos x y)

variable [DecidableEq V]

theorem take_pile (G : Graph V) {B : Board V} {x : V} {a : Nat} (h : a ≤ B x) :
    ∃ R, B = addBoard R (single x a) ∧ leBoard R B ∧ mass G B = mass G R + a := by
  let R := fun z => B z - single x a z
  have split : B = addBoard R (single x a) := by
    funext z
    by_cases e : z = x
    · subst z; simp [R, addBoard, single, Nat.sub_add_cancel h]
    simp [R, addBoard, single, e]
  refine ⟨R,split,fun _ => Nat.sub_le _ _,?_⟩
  rw [split,mass_add,mass_single]

theorem bill_add_one (G : Graph V) (c : V → V → Nat) (D : Board V) (x y : V) :
    bill G c (addBoard D (single y 1)) x = bill G c D x + c x y := by
  have e : (fun z => addBoard D (single y 1) z * c x z) =
      addBoard (fun z => D z * c x z) (single y (c x y)) := by
    funext z
    by_cases h : z = y
    · subst z; simp [single,addBoard,Nat.add_mul]
    simp [single,addBoard,h]
  unfold bill
  rw [e,mass_add,mass_single]

/-- Only sites with more than their reserve have to meet the current bill.
Paying a cheapest active site for the next unit preserves this invariant. -/
theorem allocate {c : V → V → Nat} (pos : ∀ x y, 0 < c x y)
    (path : ∀ x y, Delivers G (single x (c x y)) y 1)
    (R : Board V) (C D : Board V)
    (cap : ∀ x y, 0 < D y → c x y ≤ R x + 1)
    (live : 0 < mass G D → mass G R < mass G C)
    (budget : ∀ x, R x < C x → bill G c D x + mass G R ≤ mass G C) :
    CoversDist G C D := by
  induction n : mass G D using Nat.strongRecOn generalizing C D with
  | ind n ih =>
    by_cases zero : mass G D = 0
    · refine ⟨C,.refl _,fun z => ?_⟩
      have := (total_eq_zero_iff.mp zero) z (G.complete z)
      omega
    obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=D) (by omega)
    obtain ⟨E,de,sub,me⟩ := take_pile G (x:=y) (a:=1) hy
    have active : ∃ x, R x < C x := by
      apply Classical.byContradiction
      intro bad
      have h : leBoard C R := fun x => Nat.le_of_not_gt fun lt => bad ⟨x,lt⟩
      exact Nat.not_le_of_gt (live (by omega)) (mass_mono G h)
    obtain ⟨u,hu⟩ := active
    obtain ⟨a,⟨x,hx,hc⟩,least⟩ := nat_least (fun k => ∃ z, R z < C z ∧ c z y = k)
      ⟨_,u,hu,rfl⟩
    subst a
    obtain ⟨A,ca,subA,ma⟩ := take_pile G (x:=x) (a:=c x y)
      (Nat.le_trans (cap x y hy) hx)
    have drop (z : V) (hz : R z < C z) :
        bill G c E z + mass G R ≤ mass G A := by
      have l : c x y ≤ c z y := Nat.le_of_not_gt fun lt => least _ lt ⟨z,hz,rfl⟩
      have b := budget z hz
      rw [de,bill_add_one] at b
      omega
    have hE : CoversDist G A E := by
      apply ih (mass G E) (by omega) A E _ _ _ rfl
      · exact fun z w p => cap z w (Nat.lt_of_lt_of_le p (sub w))
      · intro p
        have := mass_le_bill G pos E x
        have := drop x hx
        omega
      · exact fun z h => drop z (Nat.lt_of_lt_of_le h (subA z))
    rw [ca,de]
    exact coversDist_add G hE (delivers_iff_coversDist_single.mp (path x y))

theorem budget_upper {c : V → V → Nat} (pos : ∀ x y, 0 < c x y)
    (path : ∀ x y, Delivers G (single x (c x y)) y 1)
    (R D : Board V) (cap : ∀ x y, 0 < D y → c x y ≤ R x + 1)
    {b : Nat} (bound : ∀ x, bill G c D x ≤ b) :
    HasDistUpper G D (b + mass G R) := by
  intro C m
  apply allocate pos path R C D cap
  · intro p
    obtain ⟨x,_⟩ := positive_site p
    have := mass_le_bill G pos D x
    have := bound x
    omega
  · intro x _
    have := bound x
    omega

end Prepub.Demand
