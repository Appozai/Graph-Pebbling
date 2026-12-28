import PrivatePlay
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving Prepub.Reserve
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

variable [DecidableEq V]

/-- In each direction the exclusive payments can coexist with a
    payment of every demand away from the two specified sites. -/
def Competing (G : Graph V) (C D : Board V) :=
  ∀ x y, x ≠ y → 0 < D x → 0 < D y →
    ∃ B U R, D = addBoard B (addBoard (single x (D x)) (single y (D y))) ∧
      leBoard (addBoard U R) C ∧ CoversDist G U B ∧ Private G x y R (D x+1)

def Antichain (G : Graph V) (D : Board V) :=
  ∀ x y, x ≠ y → 0 < D x → 0 < D y → ¬ Below G x y

theorem incompatible (p : Competing G C D) (empty : ∀ i, 0 < D i → C i = 0) :
    Antichain G D := by
  intro x y n a b
  obtain ⟨_,_,_,_,s,_,q⟩ := p x y n a b
  exact exclusive q (by have := s x; have := empty _ a; unfold addBoard at *; omega)

theorem merge (bad : ¬ CoversDist G C D)
    (least : ∀ T, mass G T = mass G D → supportSize G T < supportSize G D →
      CoversDist G C T) : Competing G C D := by
  intro x y n a b
  obtain ⟨E,r,_,m⟩ := take_pile G (B:=D) (x:=y) (a:=D y) (Nat.le_refl _)
  have ex : E x = D x := by simpa [single,addBoard,n] using (congrFun r x).symm
  have ey : E y = 0 := by have := congrFun r y; simp [single,addBoard] at this; omega
  obtain ⟨B,s,_,k⟩ := take_pile G (B:=E) (x:=x) (a:=D x) (by omega)
  have d : D = addBoard B (addBoard (single x (D x)) (single y (D y))) := by
    funext i; have := congrFun r i; have := congrFun s i; unfold addBoard at *; omega
  let T := addBoard B (single x (D x + D y))
  have q : T = addBoard E (single x (D y)) := by
    unfold T; rw [s]; funext i
    by_cases e:i=x <;> simp [single,addBoard,e,Nat.add_assoc]
  have massEq : mass G T = mass G D := by rw [q,mass_add,mass_single]; omega
  have cost : marks D = addBoard (marks T) (single y 1) := by
    funext i
    by_cases f:i=y
    · subst i; simp [q,marks,ey,single,addBoard,b,Ne.symm n]
    by_cases g:i=x
    · subst i; simp [q,marks,ex,single,addBoard,n,a]; omega
    have j : D i = E i := by simpa [addBoard,single,f] using congrFun r i
    simp [q,marks,j,single,addBoard,g,f]
  have small : supportSize G T < supportSize G D := by
    rw [←marks_count,←marks_count,cost,mass_add,mass_single]; omega
  obtain ⟨U,R,h,w,u⟩ := (coversDist_split G C B (single x (D x+D y))).mp (least T massEq small)
  rcases private_or_pay (y:=y) (a:=D x) (b:=D y)
      (delivers_iff_coversDist_single.mpr u) with p|p
  · exact ⟨B,U,R,d,h,w,p⟩
  apply False.elim; apply bad
  have win := coversDist_mono G h (coversDist_add G w p)
  rwa [←d] at win

end Prepub.Vicinal
