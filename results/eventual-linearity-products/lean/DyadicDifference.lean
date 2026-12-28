import DemandCutoff
open GraphPebbling.Core
namespace Prepub.Demand
variable {V : Type} {G : Graph V}
abbrev Test (V : Type) := Board V → Bool

def diff (U : Board V) (f : Test V) : Test V :=
  fun X => f X ^^ f (addBoard X U)

def power (U : Board V) : Nat → Test V → Test V
  | 0,f => f
  | n+1,f => diff U (power U n f)

def mixed : List (Board V) → Test V → Test V
  | [],f => f
  | A::l,f => diff A (mixed l f)

theorem diff_comm (U B : Board V) (f : Test V) :
    diff U (diff B f) = diff B (diff U f) := by
  funext X
  have e : addBoard (addBoard X U) B = addBoard (addBoard X B) U := by
    funext x; unfold addBoard; omega
  simp only [diff,e]
  cases f X <;> cases f (addBoard X B) <;> cases f (addBoard X U) <;>
    cases f (addBoard (addBoard X B) U) <;> rfl

theorem mixed_comm (l : List (Board V)) (U : Board V) (f : Test V) :
    diff U (mixed l f) = mixed l (diff U f) := by
  induction l with
  | nil => rfl
  | cons A l ih => rw [mixed,diff_comm,ih,mixed]

theorem power_comm (n : Nat) (U B : Board V) (f : Test V) :
    power U n (diff B f) = diff B (power U n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,ih,diff_comm,power]

theorem power_add (n m : Nat) (U : Board V) (f : Test V) :
    power U (n+m) f = power U m (power U n f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,power,ih,power]

theorem power_two (m : Nat) (U : Board V) (f : Test V) :
    power U (2^m) f = diff (scale (2^m) U) f := by
  induction m generalizing f with
  | zero =>
    have e : scale 1 U = U := by funext x; simp [scale]
    rw [Nat.pow_zero,e]; rfl
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_two,power_add,ih,ih]
    funext X
    have e : addBoard (addBoard X (scale (2^m) U)) (scale (2^m) U) =
        addBoard X (scale (2^m+2^m) U) := by
      funext x; simp only [addBoard,scale,Nat.add_mul]; omega
    simp only [diff,e]
    cases f X <;> cases f (addBoard X (scale (2^m) U)) <;>
      cases f (addBoard X (scale (2^m+2^m) U)) <;> rfl

variable [DecidableEq V]

theorem unit_change (G : Graph V) (f : Test V) (B X : Board V)
    (yes : diff B f X = true) :
    ∃ x Z, diff (single x 1) f Z = true := by
  apply Classical.byContradiction
  intro no
  have inv (x : V) (Z : Board V) : f Z = f (addBoard Z (single x 1)) := by
    have s : diff (single x 1) f Z ≠ true := fun a => no ⟨x,Z,a⟩
    unfold diff at s
    simpa using s
  have eq : f X = f (addBoard X B) := by
    clear yes
    induction e : mass G B using Nat.strongRecOn generalizing B with
    | ind n ih =>
      by_cases z : mass G B = 0
      · have s : addBoard X B = X := by
          funext x; simp [addBoard,total_eq_zero_iff.mp z x (G.complete x)]
        rw [s]
      obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=B) (by omega)
      obtain ⟨R,a,_,b⟩ := take_pile G (a:=1) (x:=x) hx
      have s : addBoard X B = addBoard (addBoard X R) (single x 1) := by
        rw [a]; funext z; simp [addBoard,Nat.add_assoc]
      rw [s,← inv,ih (mass G R) (by omega) R rfl]
  simp only [diff,← eq,Bool.xor_self] at yes
  contradiction

theorem degree (G : Graph V) (l : List (Board V)) (f : Test V) (R X : Board V)
    (cap : ∀ x, power (single x 1) (R x+1) f = fun _ => false)
    (yes : mixed l f X = true) : l.length ≤ mass G R := by
  induction l generalizing f R X with
  | nil => exact Nat.zero_le _
  | cons B l ih =>
    obtain ⟨x,Z,p⟩ := unit_change G (mixed l f) B X yes
    rw [mixed_comm] at p
    have hx : 1 ≤ R x := by
      apply Nat.le_of_not_gt
      intro z
      have e := cap x
      rw [show R x = 0 by omega] at e
      change diff (single x 1) f = _ at e
      have zero (as : List (Board V)) : mixed as (fun _ => false) = fun _ => false := by
        induction as with
        | nil => rfl
        | cons A l a => rw [mixed,a]; rfl
      rw [e,zero] at p
      contradiction
    obtain ⟨S,es,_,ms⟩ := take_pile G (x:=x) (a:=1) hx
    have c : ∀ z, power (single z 1) (S z+1) (diff (single x 1) f) = fun _ => false := by
      intro z
      have e := cap z
      have a := congrFun es z
      by_cases eq : z = x
      · subst z
        simp only [addBoard,single,↓reduceIte] at a
        rw [a,power] at e
        rw [power_comm]; exact e
      simp only [addBoard,single,eq,↓reduceIte,Nat.add_zero] at a
      rw [power_comm,← a,e]
      rfl
    have := ih _ S _ c p
    rw [List.length_cons]; omega

end Prepub.Demand
