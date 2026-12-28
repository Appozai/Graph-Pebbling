import PebblingCore
open GraphPebbling.Core
namespace Prepub.Batching
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {A B C D E : Board V}
    {W : V → V → Prop} {x y z : V} {m : Nat}

/-- B records requests in units of one source pair. D records arriving pebbles. -/
inductive Assign (W : V → V → Prop) : Board V → Board V → Prop where
  | nil : Assign W (fun _ => 0) (fun _ => 0)
  | push {B D : Board V} {x y : V} : W x y → Assign W B D →
      Assign W (addBoard B (single x 1)) (addBoard D (single y 1))

def possible (W : V → V → Prop) (B : Board V) (z : V) := ∃ x, 0 < B x ∧ W x z
noncomputable def size (G : Graph V) (p : V → Prop) := mass G (fun v => if p v then 1 else 0)
noncomputable def budget (G : Graph V) (W : V → V → Prop) (B C : Board V) :=
  size G (fun z => possible W B z ∧ C z%2=0)
def enough (G : Graph V) (W : V → V → Prop) (B : Board V) (m : Nat) :=
  ∀ x, 0 < B x → m ≤ size G (W x)
def plus (B : Board V) (x : V) := addBoard B (single x 1)

theorem rem {B : Board V} (t : 0 < B x) : ∃ D,B=plus D x := by
  refine ⟨fun v => B v - single x 1 v,?_⟩
  funext v;by_cases a : v=x
  · subst v;simp [plus,addBoard,single];omega
  simp [plus,addBoard,single,a]

theorem plus_size (G : Graph V) (B : Board V) (x : V) :
    mass G (plus B x)=mass G B+1 := by rw [plus,mass_add,mass_single]

theorem plus_le (B : Board V) (x : V) : leBoard B (plus B x) := fun _ => Nat.le_add_right _ _

theorem plus_pos (B : Board V) (x : V) : 0 < plus B x x := by simp [plus,addBoard,single]

theorem zeroBoard (h : ¬ ∃ x,0 < B x) : B=(fun _ => 0) := by
  funext x;exact Nat.eq_zero_of_not_pos (fun e => h ⟨x,e⟩)

theorem possible_up (l : leBoard A B) (p : possible W A z) : possible W B z := by
  obtain ⟨i,a,b⟩ := p;exact ⟨i,Nat.lt_of_lt_of_le a (l i),b⟩

theorem Assign.used (a : Assign W B D) (t : 0 < D z) : possible W B z := by
  induction a with
  | nil => exact False.elim (Nat.lt_irrefl 0 t)
  | @push B D x y p _ ih =>
    by_cases e : z=y
    · subst z;exact ⟨x,plus_pos B x,p⟩
    exact possible_up (plus_le B x) (ih (by simpa [addBoard,single,e] using t))

theorem Assign.legal (a : Assign W B D) (edge : ∀ x y,W x y → G.adj x y) :
    Reach G (addBoard B B) D := by
  induction a with
  | nil => exact .refl _
  | @push B D x y p _ ih =>
    have q := edge x y p
    have ne : x ≠ y := by rintro rfl;exact G.irrefl _ q
    have one : Step G (single x 2) (single y 1) := by
      refine ⟨x,y,q,?_,?_,?_,?_⟩
      · simp [single]
      · simp [single,ne]
      · simp [single,Ne.symm ne]
      intro v u t;simp [single,u,t]
    have eq : addBoard (addBoard B (single x 1)) (addBoard B (single x 1)) =
        addBoard (addBoard B B) (single x 2) := by
      funext i;by_cases e : i=x <;> simp [addBoard,single,e] <;> omega
    rw [eq];exact reach_add G ih (reach_step one)

theorem baseCost (G : Graph V) (l : leBoard A B) (C : Board V) (W : V → V → Prop) :
    budget G W A C ≤ budget G W B C := by
  apply mass_mono;intro z;dsimp only
  split
  · rename_i p;rw [ite_eq_left (And.intro (possible_up l p.1) p.2)];omega
  omega

theorem uniqueCost (G : Graph V) (alone : ∀ y,W x y → ¬possible W A y)
    (even : ∀ y,W x y → C y%2=0) :
    budget G W A C + size G (W x) ≤ budget G W (plus A x) C := by
  unfold budget size;rw [←mass_add];apply mass_mono;intro z
  by_cases e : W x z
  · have t : possible W (plus A x) z := ⟨x,plus_pos A x,e⟩
    simp [addBoard,e,alone z e,even z e,t]
  simp only [addBoard,e,↓reduceIte,Nat.add_zero]
  split
  · rename_i p;rw [ite_eq_left (And.intro (possible_up (plus_le A x) p.1) p.2)];omega
  omega

theorem gain (G : Graph V) (C D : Board V) (z : V) :
    pairSum G (addBoard C (plus D z)) =
      pairSum G (addBoard C D) + (C z+D z)%2 := by
  have eq : (fun i => addBoard C (plus D z) i / 2) =
      addBoard (fun i => addBoard C D i/2) (single z ((C z+D z)%2)) := by
    funext i;by_cases a : i=z
    · subst i;simp [plus,addBoard,single];omega
    simp [plus,addBoard,single,a]
  unfold pairSum;rw [eq]
  exact (mass_add G _ _).trans (by rw [mass_single];rfl)
end Prepub.Batching
