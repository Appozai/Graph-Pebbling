import ExactPrice

namespace RootCover
open Forest Stock

/-- Off-path forests in order, with the first path vertex separated.
    The next vertex is always listed before the off-path branches. -/
def startAt (b : Forest) : List Forest → Forest
  | [] => b
  | c :: cs => branch (startAt c cs) b

/-- Walk the path in reverse, keeping each side forest at its own vertex. -/
def endAt (b : Forest) : List Forest → Forest
  | [] => b
  | c :: cs => endAt (branch b c) cs

def spinePile (d x : Nat) (s : Stock) : Nat :=
  match d,s with
  | 0,_ => x
  | k+1,put b c _ => spinePile k b.sum c
  | _+1,empty => 0

def sideCost : List Forest → Nat
  | [] => 0
  | c :: cs => cost c + sideCost cs

theorem path_depth (b : Forest) (cs : List Forest) :
    cs.length ≤ depth (startAt b cs) := by
  induction cs generalizing b with
  | nil => simp
  | cons c cs i =>
    have := i c
    simp only [List.length_cons,startAt,depth]
    omega

theorem spine_cost (b : Forest) (cs : List Forest)
    (far : depth (startAt b cs) = cs.length) :
    cost (startAt b cs) + 1 = cost b + sideCost cs + 2 ^ cs.length := by
  induction cs generalizing b with
  | nil => simp [sideCost,startAt]
  | cons c cs i =>
    have hd := path_depth c cs
    simp only [List.length_cons,startAt,depth] at far
    have eq : depth (startAt c cs) = cs.length := by omega
    have g := i c eq
    simp only [startAt,cost,sideCost,factor_pow,eq,List.length_cons,Nat.pow_succ]
    omega

theorem side_stock (b : Forest) :
    ∃ s, Fits false b s ∧ potential s = 0 ∧ mass s = cost b := by
  obtain ⟨x,s,h,p,q⟩ := extremal b 0
  exact ⟨s,h,by omega,by omega⟩

/-- An arbitrary initial stock on the first side forest, extended by
    zero-output maximizing stocks on all subsequent side forests. -/
theorem reverse_stock (cs : List Forest) {b : Forest} {s : Stock}
    (h : Fits false b s) (x : Nat) :
    ∃ y t, Fits false (endAt b cs) t ∧
      y + mass t = x + mass s + sideCost cs ∧
      (∀ j, spinePile (j+cs.length) y t = spinePile j x s) ∧
      (x + potential s < 2^cs.length → y + potential t = 0) := by
  induction cs generalizing b s x with
  | nil => exact ⟨x,s,h,rfl,fun _ => rfl,by simp⟩
  | cons c cs i =>
    obtain ⟨u,k,a,z⟩ := side_stock c
    obtain ⟨y,t,g,m,f,d⟩ :=
      i (b:=branch b c) (s:=put [x] s u) (.branch rfl h k) 0
    refine ⟨y,t,g,?_,?_,?_⟩
    · simp only [mass,List.sum_singleton] at m
      simp only [sideCost]
      omega
    · intro j
      rw [List.length_cons,show j + (cs.length + 1) = j+1 + cs.length by omega,f]
      simp [spinePile]
    intro e
    apply d
    rw [List.length_cons,Nat.pow_succ] at e
    simp only [potential,List.sum_singleton,a]
    omega

/-- The old root carries the full far pile. A nontrivial spine therefore
    gains at least one unit in the weighted rerooting inequality. -/
theorem weighted_reroot (b : Forest) (cs : List Forest)
    (far : depth (startAt b cs) = cs.length) (pos : 0 < cs.length) :
    ∃ y t, Fits false (endAt b cs) t ∧ ¬ Wins y t 1 ∧
      y + mass t = cost (startAt b cs) ∧
      spinePile cs.length y t + 1 = 2 ^ cs.length ∧
      cost (startAt b cs) + 1 ≤ y + mass t + spinePile cs.length y t := by
  have h := spine_cost b cs far
  obtain ⟨s,a,p,q⟩ := side_stock b
  have e : 2 ≤ 2 ^ cs.length := Nat.pow_le_pow_right (n:=2) (by decide) pos
  obtain ⟨y,t,g,m,f,d⟩ := reverse_stock cs a (2 ^ cs.length - 1)
  have u := f 0
  rw [Nat.zero_add,spinePile] at u
  have v := d (by omega)
  exact ⟨y,t,g,obstruction (by omega),by omega,by omega,by omega⟩

end RootCover
