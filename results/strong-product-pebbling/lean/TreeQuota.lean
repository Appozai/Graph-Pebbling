import StrongProduct
open GraphPebbling.Core
namespace Prepub.Tree
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A tree oriented to r. Every nonroot points to an adjacent parent,
and the parent edges exhaust the graph. With connectivity this is a tree. -/
structure Rooting (G : Graph V) (r : V) where
  up : V → V
  edge : ∀ x, x ≠ r → G.adj x (up x)
  sides : ∀ x y, G.adj x y → (x ≠ r ∧ up x = y) ∨ (y ≠ r ∧ up y = x)

variable (T : Rooting G r)

def incoming (f : Board V) (x : V) :=
  total G.verts (fun y => if y ≠ r ∧ T.up y = x then f y else 0)

theorem incoming_edit {f g : Board V} {x : V} (nr : x ≠ r)
    (atx : g x = f x + 1) (rest : ∀ z, z ≠ x → g z = f z) (v : V) :
    incoming T g v = incoming T f v + (if v=T.up x then 1 else 0) := by
  conv => rhs; rhs; rw [← mass_single G x (if v=T.up x then 1 else 0)]
  unfold incoming mass
  rw [← total_add]
  apply total_congr
  intro z _
  by_cases e : z=x
  · subst z; by_cases k : v=T.up x
    · simp [single,nr,k,atx]
    simp [single,k,Ne.symm k]
  simp [single,e,rest _ e]

theorem incoming_zero (x : V) : incoming T (fun _ => 0) x = 0 :=
  total_zero_of_all_zero (by simp)

/-- At a nonroot, z is the total received from children, q the outgoing
quota, and a,b the stocks in the two sites. At the root a is the target. -/
def Slot (root : Prop) [Decidable root] (t a b z q : Nat) : Prop :=
  if root then a + b/2 + z < t
  else a/2 + b/2 ≤ q ∧ a+b+z ≤ 2*q+1+(if z=0 then 1 else 0)

abbrev Board2 (V : Type) := Board (V × Bool)

def Safe (i : Bool) (t : Nat) (C : Board2 V) (f : Board V) : Prop :=
  f r=0 ∧ ∀ x, Slot (x=r) t (C (x,i)) (C (x,!i)) (incoming T f x) (f x)

def Sealed (i : Bool) (t : Nat) (C : Board2 V) := ∃ f, Safe T i t C f

variable {i : Bool} {t : Nat} {C D : Board2 V} {f : Board V}
def Shift (i : Bool) (C D : Board2 V) (x : V) (k : Nat) :=
  (D (x,i) = C (x,i)+k ∧ D (x,!i) = C (x,!i)) ∨
  (D (x,!i) = C (x,!i)+k ∧ D (x,i) = C (x,i))

omit [DecidableEq V] in
theorem shift_at {j : Bool} {x : V} {k : Nat}
    (a : D (x,j) = C (x,j)+k) (b : D (x,!j) = C (x,!j)) : Shift i C D x k := by
  cases i <;> cases j <;> simp_all [Shift]

theorem change_quota {x : V} (nr : x ≠ r) {g : Board V}
    (off : ∀ v, v ≠ x → g v = f v)
    (fix : ∀ v, v ≠ x → v ≠ T.up x → incoming T g v = incoming T f v)
    (keep : ∀ v j, v ≠ x → v ≠ T.up x → D (v,j) = C (v,j))
    (safe : Safe T i t C f)
    (kid : Slot (x=r) t (D (x,i)) (D (x,!i)) (incoming T g x) (g x))
    (par : Slot (T.up x=r) t (D (T.up x,i)) (D (T.up x,!i))
       (incoming T g (T.up x)) (g (T.up x))) : Safe T i t D g := by
  refine ⟨(off r (Ne.symm nr)).trans safe.1,?_⟩
  intro v
  by_cases e : v=x
  · subst v; exact kid
  by_cases a : v=T.up x
  · subst v; exact par
  rw [keep _ _ e a,keep _ _ e a,fix _ e a,off _ e]
  exact safe.2 v

omit [DecidableEq V] in
theorem up_ne {x : V} (nr : x ≠ r) : T.up x ≠ x :=
  fun e => G.irrefl x (by simpa [e] using T.edge x nr)

/-- Increasing the child's quota by one. This serves for a downward move
and for reversing a greedy upward move. -/
theorem raise_quota {x : V} (nr : x ≠ r)
    (s : Safe T i t C f)
    (kid : Shift i C D x 1 ∨ Shift i C D x 2)
    (parent : Shift i D C (T.up x) 2 ∨
      (Shift i D C (T.up x) 1 ∧
       (T.up x = r → C (T.up x,i) = D (T.up x,i)+1) ∧
       (C (T.up x,i)%2=0 ∨ C (T.up x,!i)%2=0 ∨ T.up x = r)))
    (keep : ∀ v j, v ≠ x → v ≠ T.up x → D (v,j) = C (v,j)) :
    Sealed T i t D := by
  let g := addBoard f (single x 1)
  have a : g x=f x+1 := by simp [g,addBoard,single]
  have b : ∀ v, v ≠ x → g v=f v := by intro v e; simp [g,addBoard,single,e]
  have e := up_ne T nr
  have change := incoming_edit T nr a b
  refine ⟨g,change_quota T nr b (fun v _ z => by simp [change,z]) keep s ?_ ?_⟩
  · have h := s.2 x
    simp only [Slot,nr,↓reduceIte,change,Ne.symm e,Nat.add_zero,a] at h ⊢
    rcases kid with (k|k)|(k|k) <;> omega
  · have h := s.2 (T.up x)
    simp only [Slot,change,↓reduceIte,b _ e] at h ⊢
    split at h
    · rename_i p; split <;> try contradiction
      rcases parent with (q|q)|⟨q,l,_⟩
      · omega
      · omega
      have := l p; rcases q with q|q <;> omega
    · rename_i p; split <;> try contradiction
      have j : incoming T f (T.up x)+1 ≠ 0 := by omega
      simp only [j,↓reduceIte,Nat.add_zero]
      split at h <;> rcases parent with (q|q)|⟨q,_,l⟩ <;> try omega
      all_goals rcases l with l|l|l <;> first | contradiction | (rcases q with q|q <;> omega)

theorem lower_quota {x : V} (nr : x ≠ r)
    (s : Safe T i t C f) (kid : Shift i D C x 2)
    (par : Shift i C D (T.up x) 1)
    (keep : ∀ v j, v ≠ x → v ≠ T.up x → D (v,j) = C (v,j)) :
    Sealed T i t D := by
  have h := s.2 x
  simp only [Slot,nr,↓reduceIte] at h
  let g := fun v => if v=x then f x-1 else f v
  have a : f x=g x+1 := by simp [g]; rcases kid with k|k <;> omega
  have b : ∀ v, v ≠ x → g v=f v := by intro v e; simp [g,e]
  have e := up_ne T nr
  have change := incoming_edit T nr a (fun v k => (b v k).symm)
  refine ⟨g,change_quota T nr b (fun v _ z => by simp [change,z]) keep s ?_ ?_⟩
  · simp only [Slot,nr,↓reduceIte,change,Ne.symm e,Nat.add_zero] at h ⊢
    rcases kid with k|k <;> omega
  · have j := s.2 (T.up x)
    simp only [Slot,change,↓reduceIte,b _ e] at j ⊢
    split at j
    · rename_i p; split <;> try contradiction
      rcases par with k|k <;> omega
    · rename_i p; split <;> try contradiction
      split <;> split at j <;> rcases par with k|k <;> omega
end Prepub.Tree
