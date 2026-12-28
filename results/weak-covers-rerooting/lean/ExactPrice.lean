import Harvest
namespace RootCover
open Stock Forest

def project : Stock → Stock
  | empty => empty
  | put b s t => put [b.sum] (project s) (project t)

theorem Step.projected {a s b t} (m : Step a s b t) :
    Step [a.sum] (project s) [b.sum] (project t) := by
  induction m with
  | @up l u p q x y s t =>
    simp only [project,List.sum_append,List.sum_cons]
    rw [show p.sum + (x+2+q.sum) = p.sum + (x+q.sum) + 2 by omega,
        show l.sum + (y+1+u.sum) = l.sum + (y+u.sum) + 1 by omega]
    exact .up (l:=[]) (p:=[]) (u:=[]) (q:=[])
  | @down l u p q x y s t =>
    simp only [project,List.sum_append,List.sum_cons]
    rw [show p.sum + (x+1+q.sum) = p.sum + (x+q.sum) + 1 by omega,
        show l.sum + (y+2+u.sum) = l.sum + (y+u.sum) + 2 by omega]
    exact .down (l:=[]) (p:=[]) (u:=[]) (q:=[])
  | child _ i => exact .child i
  | rest _ i => exact .rest i

theorem Run.projected {a s b t} (m : Run a s b t) :
    Run [a.sum] (project s) [b.sum] (project t) := by
  induction m with
  | refl => exact .refl
  | single e => exact .single e.projected
  | trans _ _ i j => exact .trans i j

theorem project_mass (s : Stock) : mass (project s) = mass s := by
  induction s with
  | empty => rfl
  | put b s t i j => simp [project,mass,i,j]

theorem project_potential (s : Stock) : potential (project s) = potential s := by
  induction s with
  | empty => rfl
  | put b s t i j => simp [project,potential,i,j]

theorem raise_stock {f s} (h : Fits false f s) :
    ∃ u, Fits true f u ∧ project u = s := by
  induction h with
  | nil => exact ⟨empty,.nil,rfl⟩
  | @branch b c r s t len _ _ i j =>
    obtain ⟨v,a,rfl⟩ := i
    obtain ⟨w,d,rfl⟩ := j
    have : b.length = 1 := len
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp this
    refine ⟨put (x::List.replicate (factor c - 1) 0) v w,.branch ?_ a d,?_⟩
    · have := positive c
      simp; omega
    simp [project]

theorem price_upper {f s} (h : Fits true f s) {a k : Nat}
    (m : cost f + factor f * k < a + mass s) : Wins a s (k+1) := by
  obtain ⟨t,v,p,u⟩ := harvest h
  refine ⟨[a+t],v,u [] [] a,?_⟩
  rw [List.sum_singleton]
  apply Nat.le_of_not_gt
  intro e
  have := Nat.mul_le_mul_left (factor f) (show a+t ≤ k by omega)
  rw [Nat.mul_add] at this
  have := Nat.le_mul_of_pos_left a (positive f)
  omega

/-- Exact threshold, including an explicit losing stock one below it. -/
def Exact (f : Forest) (wide : Bool) (d n : Nat) : Prop :=
    (∀ a s, Fits wide f s → n ≤ a + mass s → Wins a s d) ∧
    ∃ a s, Fits wide f s ∧ a + mass s + 1 = n ∧ ¬ Wins a s d

theorem tree_and_cover (f : Forest) (k : Nat) :
    Exact f false (k+1) (cost f + factor f * k + 1) ∧
    Exact f true (k+1) (cost f + factor f * k + 1) := by
  obtain ⟨a,s,b,e,m⟩ := extremal f k
  obtain ⟨u,w,rfl⟩ := raise_stock b
  refine ⟨⟨?_,a,project u,b,by omega,obstruction (by omega)⟩,
          ⟨fun _ _ h z => price_upper h z,a,u,w,?_,?_⟩⟩
  · intro x y hy h
    obtain ⟨v,q,rfl⟩ := raise_stock hy
    rw [project_mass] at h
    obtain ⟨z,t,r,le⟩ := price_upper q h
    exact ⟨_,_,by simpa using r.projected,by simpa using le⟩
  · rw [project_mass] at m
    omega
  rw [project_potential] at e
  exact obstruction (by omega)

theorem cover_class_zero {f s} (h : Fits true f s) {a : Nat}
    (m : 1 + order s ≤ a + mass s) : Wins a s 1 := by
  rw [wide_order h] at m
  exact (tree_and_cover f 0).2.1 a s h (by simp; omega)

end RootCover
