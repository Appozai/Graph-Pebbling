import PaperD_TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperD
namespace ZeroLift
variable {V : Type} {G : Graph V} {A B C F : Board V} {r : V}

/-- A parity change can make an old zero-loss move illegal. In exactly
that case the new destination already dominates the desired pile. -/
theorem simulate (le : leBoard B C) (step : ZeroLossStep G B F) :
    leBoard F C ∨ ∃ D, ZeroLossStep G C D ∧ leBoard F D := by
  classical
  obtain ⟨x,y,e,src,odd,hx,hy,rest⟩ := step
  have ne : y ≠ x := fun t => by subst y; exact G.irrefl _ e
  have a := le x
  have b := le y
  by_cases h : B y < C y
  · left; intro z
    by_cases p : z=x
    · subst z; omega
    by_cases q : z=y
    · subst z; omega
    rw [rest _ p q]; exact le z
  let D := fun z => if z=x then C x-2 else if z=y then C y+1 else C z
  right
  refine ⟨D,⟨x,y,e,by omega,by omega,by simp [D]; omega,by simp [D,ne],
    fun z u v => by simp [D,u,v]⟩,?_⟩
  intro z
  by_cases p : z=x
  · subst z; simp [D]; omega
  by_cases q : z=y
  · subst z; simp [D,ne]; omega
  simp only [rest _ p q,D,p,q,ite_false]
  exact le z

theorem lift (le : leBoard B C) (reach : ZeroLossReach G B F) :
    ∃ D, ZeroLossReach G C D ∧ leBoard F D := by
  induction reach with
  | refl => exact ⟨_,.refl _,le⟩
  | tail _ st ih =>
    obtain ⟨D,path,dom⟩ := ih
    rcases simulate dom st with ok | ⟨E,t,h⟩
    · exact ⟨D,path,ok⟩
    exact ⟨E,.tail path t,h⟩

def Wins (G : Graph V) (r : V) (A B : Board V) :=
  ∃ F, ZeroLossReach G B F ∧ Solves G (addBoard A (halfFloor F)) r

theorem mono (le : leBoard B C) (win : Wins G r A B) : Wins G r A C := by
  obtain ⟨F,path,s⟩ := win
  obtain ⟨D,p,h⟩ := lift le path
  refine ⟨D,p,solves_mono _ ?_ s⟩
  intro x
  exact Nat.add_le_add_left (Nat.div_le_div_right (h x)) _
end ZeroLift
