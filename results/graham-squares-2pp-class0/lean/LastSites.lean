import SilentLevel
open BipartiteSquare BipartiteBalance BipartiteSquare.FinalEntry
namespace LastSites
open scoped Classical
noncomputable section
variable {L : Nat}

abbrev P (L : Nat) := PVert L
abbrev Y (h : 4 ≤ L) := Cart (JGraph L h) (JGraph L h)
def mark (h : 4 ≤ L) (a b : Letter L) : P L := (word7 h a,word7 h b)
def unitCost : Nat := 2^14

theorem inject {h : 4 ≤ L} {a b c e : Letter L} (eq : mark h a b = mark h c e) :
    a = c ∧ b = e := by
  have inj {u v : Letter L} (x : word7 h u = word7 h v) : u = v := by
    unfold word7 at x; cases x; rfl
  exact ⟨inj (Prod.mk.inj eq).1,inj (Prod.mk.inj eq).2⟩

theorem swap {V W : Type} (l : List V) (r : List W) (f : V → W → Nat) :
    total l (fun i => total r (f i)) = total r (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => simp [total_zero]
  | cons x l ih =>
    simp only [BipartiteBalance.total_cons]
    rw [ih,total_add]

def array (h : 4 ≤ L) (f : Letter L → Letter L → Nat) (p : P L) :=
  total (allLetters L) fun a => total (allLetters L) fun b =>
    if p = mark h a b then f a b else 0

theorem marked (h : 4 ≤ L) (f : Letter L → Letter L → Nat) (a b : Letter L) :
    array h f (mark h a b) = f a b := by
  have eq : (fun i j => if mark h a b = mark h i j then f i j else 0) =
      fun i j => if i = a then (if j = b then f a b else 0) else 0 := by
    funext i j
    by_cases e : mark h a b = mark h i j
    · obtain ⟨rfl,rfl⟩ := inject e; simp
    by_cases u : i = a
    · subst i
      have : j ≠ b := fun t => e (t ▸ rfl)
      simp [e,this]
    simp [e,u]
  unfold array
  have r : (fun i => total (allLetters L)
      (fun j => if mark h a b = mark h i j then f i j else 0)) =
      fun i => if i = a then f a b else 0 := by
    funext i
    rw [show (fun j => if mark h a b = mark h i j then f i j else 0) = _ from congrFun eq i]
    by_cases u : i = a
    · simp only [u,↓reduceIte]
      exact total_ite_eq (allLetters_nodup L) (mem_allLetters b) _
    simp only [u,↓reduceIte,total_zero]
  rw [r,total_ite_eq (allLetters_nodup L) (mem_allLetters a)]

theorem blank (h : 4 ≤ L) (f : Letter L → Letter L → Nat) {p : P L}
    (absent : ¬ ∃ a b, p = mark h a b) : array h f p = 0 := by
  apply total_eq_zero_of_all_zero
  intro a _
  apply total_eq_zero_of_all_zero
  intro b _
  have n : p ≠ mark h a b := fun e => absent ⟨a,b,e⟩
  simp [n]

theorem array_mass (h : 4 ≤ L) (f : Letter L → Letter L → Nat) :
    mass (Y h) (array h f) =
      total (allLetters L) (fun a => total (allLetters L) (f a)) := by
  unfold mass array
  rw [swap]
  apply total_congr
  intro a _
  rw [swap]
  apply total_congr
  intro b _
  exact total_ite_eq (Y h).nodup ((Y h).complete (mark h a b)) _

theorem array_weight (h : 4 ≤ L) (f : Letter L → Letter L → Nat) :
    rankWeight (Y h) prodRank (array h f) = unitCost * mass (Y h) (array h f) := by
  unfold rankWeight mass
  rw [← total_scale_left]
  apply total_congr
  intro p _
  by_cases ex : ∃ a b, p = mark h a b
  · obtain ⟨a,b,rfl⟩ := ex
    exact Nat.mul_comm _ _
  rw [blank h f ex,Nat.zero_mul,Nat.mul_zero]

def base (L n : Nat) (p : P L) : Nat := if p = (p0 L,p0 L) then n else 0

theorem base_mass (h : 4 ≤ L) (n : Nat) : mass (Y h) (base L n) = n :=
  total_ite_eq (Y h).nodup ((Y h).complete _) _

theorem base_weight (h : 4 ≤ L) (n : Nat) : rankWeight (Y h) prodRank (base L n) = n := by
  conv => rhs; rw [← base_mass h n]
  apply total_congr
  intro p _
  by_cases e : p = (p0 L,p0 L)
  · subst p; simp [prodRank,p0,JVert.rank]
  simp [base,e]

def one (a b : Letter L) := if Comp L a b then 1 else 0

def kept (cs : List (P L)) (a b : Letter L) :=
  if Comp L a b ∧ @decide (∃ s ∈ cs, matchesFinal s a b) (Classical.propDecidable _) then 1 else 0

def stock (h : 4 ≤ L) (n : Nat) := boardAdd (base L n) (array h one)
def charge (h : 4 ≤ L) (n : Nat) (cs : List (P L)) := boardAdd (base L n) (array h (kept cs))

theorem stock_size (h : 4 ≤ L) (n : Nat) :
    mass (Y h) (stock h n) = n + L * BParam L := by
  unfold mass stock boardAdd
  rw [total_add]
  change mass (Y h) (base L n) + mass (Y h) (array h one) = _
  rw [base_mass,array_mass]; exact congrArg (n + ·) (total_comp_pairs L)

theorem charge_bound (h : 4 ≤ L) (n : Nat) (cs : List (P L)) :
    rankWeight (Y h) prodRank (charge h n cs) ≤ n + unitCost * (cs.length * BParam L) := by
  unfold charge rankWeight boardAdd
  simp only [Nat.add_mul]
  rw [total_add]
  change rankWeight (Y h) prodRank (base L n) +
      rankWeight (Y h) prodRank (array h (kept cs)) ≤ _
  rw [base_weight,array_weight,array_mass]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (final_count_le cs)) _

end
end LastSites
