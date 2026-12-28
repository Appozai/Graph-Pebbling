/- A rooted tree is a forest under a distinguished parent. A board
   decorates each vertex with a list of pile sizes, one per copy. -/
namespace RootCover

inductive Forest where
  | nil
  | branch (children rest : Forest)

open Forest

def depth : Forest → Nat
  | nil => 0
  | branch c r => max (depth c + 1) (depth r)

def factor : Forest → Nat
  | nil => 1
  | branch c r => max (2 * factor c) (factor r)

theorem factor_pow (f : Forest) : factor f = 2 ^ depth f := by
  induction f with
  | nil => rfl
  | branch c r h k =>
    simp only [factor,depth,h,k]
    rcases Nat.le_total (depth c + 1) (depth r) with a | a
    · rw [Nat.max_eq_right a,Nat.mul_comm,← Nat.pow_succ]
      exact Nat.max_eq_right (Nat.pow_le_pow_right (by decide) a)
    rw [Nat.max_eq_left a,Nat.mul_comm,← Nat.pow_succ]
    exact Nat.max_eq_left (Nat.pow_le_pow_right (by decide) a)

theorem positive (f : Forest) : 1 ≤ factor f := by
  rw [factor_pow]
  exact Nat.pow_pos (by decide)

def cost : Forest → Nat
  | nil => 0
  | branch c r => factor c + cost c + cost r

inductive Stock where
  | empty
  | put (block : List Nat) (children rest : Stock)

open Stock

def mass : Stock → Nat
  | empty => 0
  | put b c r => b.sum + mass c + mass r

def order : Stock → Nat
  | empty => 0
  | put b c r => b.length + order c + order r

/-- An ordinary board has one copy. A wide board uses the height prescription. -/
inductive Fits (wide : Bool) : Forest → Stock → Prop where
  | nil : Fits wide nil empty
  | branch {b : List Nat} {c r : Forest} {s t : Stock}
      (len : b.length = if wide then factor c else 1)
      (child : Fits wide c s) (rest : Fits wide r t) :
      Fits wide (branch c r) (put b s t)

theorem wide_order {f : Forest} {s : Stock} (h : Fits true f s) :
    order s = cost f := by
  induction h with
  | nil => rfl
  | branch len _ _ i j => simp [order,cost,len,i,j]

/-- One unrestricted move. The parent block is kept separate. The two
    lists of untouched sites in a block can have any lengths. -/
inductive Step : List Nat → Stock → List Nat → Stock → Prop where
  | up {l u p q : List Nat} {x y : Nat} {s t : Stock} :
      Step (l ++ y :: u) (put (p ++ (x+2) :: q) s t)
           (l ++ (y+1) :: u) (put (p ++ x :: q) s t)
  | down {l u p q : List Nat} {x y : Nat} {s t : Stock} :
      Step (l ++ (y+2) :: u) (put (p ++ x :: q) s t)
           (l ++ y :: u) (put (p ++ (x+1) :: q) s t)
  | child {a b b' : List Nat} {s s' t : Stock} (m : Step b s b' s') :
      Step a (put b s t) a (put b' s' t)
  | rest {a a' b : List Nat} {s t t' : Stock} (m : Step a t a' t') :
      Step a (put b s t) a' (put b s t')

inductive Run : List Nat → Stock → List Nat → Stock → Prop where
  | refl {a s} : Run a s a s
  | single {a s b t} (m : Step a s b t) : Run a s b t
  | trans {a s b t c u} (m : Run a s b t) (n : Run b t c u) : Run a s c u

theorem Run.child {b s b' s'} (m : Run b s b' s') (a t) :
    Run a (put b s t) a (put b' s' t) := by
  induction m with
  | refl => exact .refl
  | single e => exact .single (.child e)
  | trans _ _ i j => exact .trans i j

theorem Run.rest {a t a' t'} (m : Run a t a' t') (b s) :
    Run a (put b s t) a' (put b s t') := by
  induction m with
  | refl => exact .refl
  | single e => exact .single (.rest e)
  | trans _ _ i j => exact .trans i j

def Wins (a : Nat) (s : Stock) (d : Nat) : Prop :=
  ∃ b t, Run [a] s b t ∧ d ≤ b.sum

/-- The potential computed after identifying copies is monotone under
    *both* directions of every allowed edge. -/
def potential : Stock → Nat
  | empty => 0
  | put b s t => (b.sum + potential s) / 2 + potential t

theorem Step.bound {a s b t} (m : Step a s b t) :
    b.sum + potential t ≤ a.sum + potential s := by
  induction m with
  | up | down => simp only [potential,List.sum_append,List.sum_cons]; omega
  | child _ h | rest _ h => simp only [potential]; omega

theorem Run.bound {a s b t} (m : Run a s b t) :
    b.sum + potential t ≤ a.sum + potential s := by
  induction m with
  | refl => exact Nat.le_refl _
  | single e => exact e.bound
  | trans _ _ i j => exact Nat.le_trans j i

theorem obstruction {a s d} (h : a + potential s < d) : ¬ Wins a s d := by
  rintro ⟨_,_,m,u⟩
  have := m.bound
  simp at this
  omega

/-- A sharp stock for every tree and every permitted root output k. -/
theorem extremal (f : Forest) (k : Nat) :
    ∃ a s, Fits false f s ∧ a + potential s = k ∧
    a + mass s = cost f + factor f * k := by
  induction f generalizing k with
  | nil => exact ⟨k,empty,.nil,by simp [potential],by simp [cost,mass,factor]⟩
  | branch c r i j =>
    rcases Nat.le_total (factor r) (2*factor c) with h | h
    · obtain ⟨a,s,b,m,q⟩ := i (2*k+1)
      obtain ⟨z,t,d,n,g⟩ := j 0
      refine ⟨z,put [a] s t,.branch rfl b d,?_,?_⟩
      · simp only [potential,List.sum_singleton]; omega
      simp only [factor,cost,mass,List.sum_singleton,Nat.max_eq_left h]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at q
      rw [Nat.mul_assoc]
      omega
    obtain ⟨a,s,b,m,q⟩ := i 1
    obtain ⟨z,t,d,n,g⟩ := j k
    refine ⟨z,put [a] s t,.branch rfl b d,?_,?_⟩
    · simp only [potential,List.sum_singleton]; omega
    simp only [factor,cost,mass,List.sum_singleton,Nat.max_eq_right h]
    rw [Nat.mul_one] at q
    omega

end RootCover
