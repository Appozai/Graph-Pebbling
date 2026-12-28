import OrderFive
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

inductive Mode | large | middle | five
  deriving DecidableEq
inductive Round | external | adjacent | three | five
  deriving DecidableEq

/-- The same column represents a middle branch or a singleton. -/
structure Bill where
  load : Nat
  size : Nat
  units : Nat
  valid : (size = 1 ∧ load ≤ 1 ∧ units ≤ 1) ∨
    ∃ s : Shape, load = s.load ∧ size = s.size ∧ units = s.units
  holes : Nat

def Bill.cost (p : Bill) := 2*p.load - 3*p.size
def Mode.price (m : Mode) := if m = .five then 1 else 3

theorem bill_limits (p : Bill) :
    p.cost ≤ 5 ∧ (p.units ≤ 1 → p.cost = 0) ∧
    (p.units ≤ 2 → p.cost ≤ 1) ∧
    (4 ≤ p.cost → p.units = 3 ∧ (p.size = 3 ∨ p.size = 4) ∧
      (p.cost = 5 → p.load = 7 ∧ p.size = 3)) := by
  rcases p.valid with ⟨a,b,c⟩|⟨s,a,b,c⟩
  · unfold Bill.cost; omega
  have e : p.cost = s.excess := by unfold Bill.cost; rw [a,b]; rfl
  have ⟨j,k,m,q,_⟩ := s.classification
  have t : 4 ≤ p.cost → p.units = 3 ∧ (p.size = 3 ∨ p.size = 4) ∧
      (p.cost = 5 → p.load = 7 ∧ p.size = 3) := by
    intro h
    obtain ⟨a1,a2,_,u⟩ := q (by omega)
    have m1 : s.units = 3 := by simp [Shape.units,a1,a2]
    have m2 : p.size = 1+s.l+1 := by simp [b,Shape.size,m1]
    rcases u with u|u <;> omega
  by_cases z : 0 < s.excess
  · have := k z
    by_cases l : s.units ≤ 2
    · have := m z l; omega
    omega
  omega

/-- Position restrictions are local to a packet at the instant it retires.
No packet in a batch can contribute another gate to the charge. -/
def Eligible (m : Mode) (j : Round) (p : Bill) : Prop :=
  match j with
  | .external => 4 ≤ p.cost ∧ p.holes ≤ (if m = .large then p.size-2 else 1)
  | .adjacent => p.holes ≤ 1
  | .three => p.holes ≤ 1 ∧ (0 < p.holes →
      match m with
      | .large => p.units ≤ 2
      | .middle => p.units ≤ 1
      | .five => p.cost ≤ 4)
  | .five => m = .five ∧ p.cost ≤ 1 ∧ p.holes ≤ 1

def Round.extra (j : Round) : Nat := if j = .external then 2 else 0
def Round.limit : Round → Nat
  | .external => 1
  | .adjacent => 2
  | .three => 3
  | .five => 5

structure Batch (m : Mode) where
  phase : Round
  bills : List Bill
  short : bills.length ≤ phase.limit
  ok : ∀ p ∈ bills, Eligible m phase p
  last : phase = .five → m = .five

def Batch.debit {m : Mode} (s : Batch m) := 2*s.phase.extra + total s.bills Bill.cost
def Batch.fee {m : Mode} (s : Batch m) := m.price * total s.bills Bill.holes
def Batch.slack {m : Mode} (s : Batch m) := 16-(s.debit+s.fee)

def Rare {m : Mode} (s : Batch m) :=
  s.phase = .adjacent ∧ s.bills.length = 2 ∧
  ∀ p ∈ s.bills, p.load = 7 ∧ p.size = 3

def unitBudget (j : Round) : Nat :=
  match j with
  | .external => 11
  | .adjacent => 8
  | .three => 5
  | .five => 2

theorem one_bill {m : Mode} {j : Round} {p : Bill} (ok : Eligible m j p) :
    p.cost + m.price*p.holes ≤ unitBudget j := by
  have ⟨a,b,c,d⟩ := bill_limits p
  cases j with
  | external =>
    simp only [Eligible] at ok
    have := d ok.1
    cases m <;> simp [Mode.price,unitBudget] at ok ⊢ <;> omega
  | adjacent =>
    cases m <;> simp [Eligible,Mode.price,unitBudget] at ok ⊢ <;> omega
  | three =>
    cases m <;> simp [Eligible,Mode.price,unitBudget] at ok ⊢ <;> omega
  | five =>
    cases m <;> simp [Eligible,Mode.price,unitBudget] at ok ⊢ <;> omega

theorem settle_batch {m : Mode} (s : Batch m) :
    s.debit + s.fee + s.slack = 16 ∧ (s.slack = 0 → Rare s) := by
  have k : total s.bills (fun p => p.cost + m.price * p.holes) ≤
      total s.bills (fun _ => unitBudget s.phase) :=
    total_le_total (fun p i => one_bill (s.ok p i))
  rw [total_add,total_scale_left,total_const] at k
  have a := s.short
  have b : s.debit+s.fee ≤ 16 ∧
      (16 ≤ s.debit+s.fee → s.phase = .adjacent ∧ s.bills.length = 2) := by
    unfold Batch.debit Batch.fee
    cases h : s.phase <;> simp [h,Round.limit,Round.extra,unitBudget] at k a ⊢ <;> omega
  refine ⟨by unfold Batch.slack; omega,?_⟩
  intro z
  unfold Batch.slack at z
  obtain ⟨ph,len⟩ := b.2 (by omega)
  refine ⟨ph,len,?_⟩
  have hh : total s.bills Bill.holes ≤ total s.bills (fun _ => 1) := by
    apply total_le_total; intro p i
    have := s.ok p i; rw [ph] at this; exact this
  rw [total_const,len] at hh
  have u : s.fee ≤ 6 := by unfold Batch.fee Mode.price; split <;> omega
  have w : total s.bills Bill.cost ≥ 10 := by
    unfold Batch.debit at z; rw [ph] at z
    simp [Round.extra] at z; omega
  have q : total s.bills (fun p => p.cost + (5-p.cost)) ≤ total s.bills (fun _ => 5) :=
    total_le_total (by intro p _; have := (bill_limits p).1; omega)
  rw [total_add,total_const,len] at q
  intro p i
  have x := le_total_of_mem (f := fun b : Bill => 5-b.cost) i
  have y := (bill_limits p).1
  exact ((bill_limits p).2.2.2 (by omega)).2.2 (by omega)

theorem sum_ledger {m : Mode} (hist : List (Batch m)) :
    total hist Batch.debit + total hist Batch.fee + total hist Batch.slack =
      16*hist.length ∧
    (total hist Batch.slack = 0 → ∀ b ∈ hist, Rare b) := by
  induction hist with
  | nil => simp
  | cons b t ih =>
    simp only [total_cons,List.length_cons]
    have h := settle_batch b
    refine ⟨by omega,?_⟩
    intro k p i
    rcases List.mem_cons.mp i with rfl|j
    · exact h.2 (by omega)
    exact ih.2 (by omega) p j

theorem spent_hits (G : Graph V) (r : V) (hits : List (Board V))
    (stock : leBoard (pool id hits) C) (wins : ∀ D ∈ hits, Solves G D r) :
    Delivers G C r hits.length :=
  delivers_mono G stock (arrive id hits wins)

end ThreeOrder
