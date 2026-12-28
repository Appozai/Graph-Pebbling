import GateShadows
import GateLinks
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {C : Board Pt} {i j k : Idx}

def Meeting (C : Board Pt) (i j : Idx) :=
  ∃ x, chart i x=4 ∧ chart j x=4 ∧ C x%2=0
def Near (C : Board Pt) (i : Idx) := Calm (chart i) C ∧ Close (chart i) C
def Good (C : Board Pt) (i : Idx) := Near C i ∧ C (hub i)=0

theorem mirror (e : Meeting C i j) : Meeting C j i := by
  obtain ⟨x,u,v,t⟩ := e
  exact ⟨x,v,u,t⟩

theorem isolated (h : Losing C) (p : Near C i) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (m : Meeting C i j) : ¬ Meeting C i k := by
  obtain ⟨x,a,b,c⟩ := m
  rintro ⟨y,u,v,t⟩
  have e := single_even (ok i) h p.1 p.2 a u c t
  subst y
  have := no_three x i a j ij b k ik jk
  omega

theorem lock (ij : i ≠ j) (q : Near C j) (n : ¬ Meeting C i j) :
    Shut (chart i) (chart j) C := by
  intro A bad f x wx
  obtain ⟨a,b,c,d⟩ := cross i j ij x wx
  have u : Close (chart j) A := by unfold Close; rw [fixed_tally f]; exact q.2
  have v : C (bridge x j)%2=1 := by
    have z : C (bridge x j)%2 ≠ 0 := fun y => n ⟨_,b,c,y⟩
    omega
  exact enter (ok j) bad (fixed_calm f q.1) u a c d (by rw [f _ (by omega),v])

theorem pivot (h : Losing C) (p : Good C i) (q : Near C j) (r : Near C k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (m : ¬ Meeting C i j) (n : ¬ Meeting C i k) : False := by
  have shape : Shape (chart i) (hub i) := ⟨(sizes i).1,fun x => ((sizes i).2 x).1⟩
  have pair : Divide (chart i) (chart j) (chart k) := by
    constructor
    · intro x wx; exact ⟨(cross i j ij x wx).1,(cross i k ik x wx).1⟩
    intro y t
    by_cases a : chart j y=0
    · exact .inl a
    have b : chart j y=4 := by
      have g : ∀ x, ∀ i j : Idx, i ≠ j → chart i x=4 → chart j x=0 ∨ chart j x=4 := by decide
      exact (g y i j ij t).resolve_left a
    exact .inr (no_three y i t j ij b k ik jk)
  exact triangle (ok i) shape h p.1.1 p.1.2 p.2 pair (lock ij q m) (lock ik r n)

theorem forbid (h : Losing C) (p : Good C i) (q : Good C j) (r : Good C k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  by_cases m : Meeting C i j
  · exact pivot h r p.1 q.1 ik.symm jk.symm ij
      (fun x => isolated h p.1 ij ik jk m (mirror x))
      (fun x => isolated h q.1 ij.symm jk ik (mirror m) (mirror x))
  by_cases n : Meeting C i k
  · exact pivot h q p.1 r.1 ij.symm jk ik (fun x => m (mirror x))
      (fun x => isolated h r.1 ik.symm jk.symm ij (mirror n) (mirror x))
  exact pivot h p q.1 r.1 ij ik jk m n
end Prepub.K94.Packing
