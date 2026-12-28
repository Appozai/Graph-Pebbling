import SwitchForest
import Vacancy
open GraphPebbling.Core
namespace Prepub.Weight
variable {V : Type} [DecidableEq V] {G : Graph V} {w C : Board V} {r : V}
set_option maxHeartbeats 1800000

def earned (w : Board V) (fs : List (Fork V)) : Board V :=
  fun x => total fs (fun f => single f.left (w f.left) x)

theorem earned_mass (G : Graph V) (w : Board V) (fs : List (Fork V)) :
    mass G (earned w fs) = total fs (fun f => w f.left) := by
  induction fs with
  | nil => exact total_zero_of_all_zero (by simp [earned])
  | cons f fs ih =>
    change mass G (addBoard (single f.left (w f.left)) (earned w fs)) = _
    rw [mass_add,mass_single,ih]; rfl

theorem earned_at {fs : List (Fork V)} (ord : Ordered G w fs) (x : V) :
    earned w fs x = 0 ∨ (1 < w x ∧ earned w fs x = w x ∧ ∃ f ∈ fs, f.left = x) := by
  induction fs with
  | nil => left; rfl
  | cons f fs ih =>
    obtain ⟨p,a,b⟩ := ord
    change single f.left (w f.left) x + earned w fs x = _ ∨
      (1 < w x ∧ single f.left (w f.left) x + earned w fs x = _ ∧ _)
    by_cases e : x=f.left
    · subst x
      have z : earned w fs f.left = 0 := total_zero_of_all_zero
        (fun g j => by simp [single,(a g j).2.1])
      exact .inr ⟨p.2.1,by simp [z,single],f,by simp,rfl⟩
    simp only [single,e,↓reduceIte,Nat.zero_add]
    rcases ih b with z|⟨i,j,g,k,l⟩
    · exact .inl z
    exact .inr ⟨i,j,g,.tail _ k,l⟩

/-- Pointwise budgeting is the only stock constraint. The lowest-level holes
are charged in addition to the earned vacancies of all reserved switches. -/
theorem forest_loss (s : Strategy G r w) (h : ¬ Solves G C r)
    {fs : List (Fork V)} (ord : Ordered G w fs) (paid : leBoard (funds fs) C) :
    wt G w C + mass G (holes w C) + total fs (fun f => w f.left) ≤ mass G w := by
  let A := fun x => C x - funds fs x
  have eq : addBoard A (funds fs) = C := funext fun x => Nat.sub_add_cancel (paid x)
  obtain ⟨B,t,k,b,off,keep⟩ := realize s ord (C:=A) (by rw [eq]; exact h)
  rw [eq] at t k
  have low (x : V) (one : w x=1) : C x % 2 = B x % 2 := by
    have z (ls : List (Fork V)) (u : Ordered G w ls) : funds ls x % 2 = 0 := by
      induction ls with
      | nil => rfl
      | cons f fs ih =>
        obtain ⟨⟨_,_,_,_,a,_,_⟩,_,e⟩ := u
        have := a x one
        have := ih e
        change (f.reserve x + funds fs x) % 2 = 0
        omega
    have early (f : Fork V) (hf : f ∈ fs) : Before w x f := by
      have all (ls : List (Fork V)) (q : Ordered G w ls) (j : f ∈ ls) : Usable G w f := by
        induction ls with
        | nil => simp at j
        | cons y ys ih =>
          obtain ⟨a,_,e⟩ := q
          rcases List.mem_cons.mp j with rfl|t
          · exact a
          exact ih e t
      obtain ⟨_,p,u,_⟩ := all fs ord hf
      exact ⟨by omega,by rintro rfl; omega,by rintro rfl; omega⟩
    rw [keep x (by intro v i j; omega) early]
    have q := congrFun eq x
    unfold addBoard at q
    have := z fs ord
    omega
  have le : leBoard (addBoard (addBoard (fun x => w x * B x) (holes w C)) (earned w fs)) w := by
    intro x
    rcases earned_at ord x with z|⟨gt,u,f,v,l⟩
    · simp only [addBoard,z,Nat.add_zero,holes]
      by_cases p : w x=1
      · have := b x (by omega)
        simp only [p,↓reduceIte,low x p]; omega
      simp only [p,↓reduceIte,Nat.add_zero]
      by_cases a : w x=0
      · simp [a]
      simpa using Nat.mul_le_mul_left (w x) (b x (by omega))
    have zz : B x=0 := l ▸ off f v
    simp [addBoard,zz,holes,show w x ≠ 1 by omega,u]
  have j := mass_mono G le
  rw [mass_add,mass_add,earned_mass] at j
  rw [← k]; exact j

end Prepub.Weight
