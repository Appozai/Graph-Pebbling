import Splitting
open GraphPebbling.Core
open scoped Classical
namespace ThreeOrder
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z : V} {A B C : Board V}

def Quiet (G : Graph V) (r : V) (C : Board V) :=
  ∀ A, leBoard A C → mass G A ≤ 8 → ¬Solves G A r

def Account (G : Graph V) (r : V) (C : Board V) :=
  ∃ h, Delivers G C r h ∧ 2 * mass G C ≤ 3 * (G.order - 1) + 16 * h + 5

theorem strip (q : ∀ B, Quiet G r B → Account G r B) (C : Board V) :
    Account G r C := by
  induction en : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases b : ∃ A, leBoard A C ∧ mass G A ≤ 8 ∧ Solves G A r
    · obtain ⟨A,a,k,E,d,e⟩ := b
      let B := fun i => C i - A i
      have eq : addBoard A B = C := by
        funext i; have := a i; simp only [B,addBoard]; omega
      have m := mass_add G A B
      rw [eq] at m
      have p : E r ≤ mass G E := le_total_of_mem (G.complete r)
      have j := reach_mass_le G d
      obtain ⟨h,w,s⟩ := ih _ (show mass G B < n by omega) B rfl
      exact ⟨1+h,(delivers_split G _ r 1 h).mpr
        ⟨A,B,fun i => Nat.le_of_eq (congrFun eq i),⟨E,d,e⟩,w⟩,by omega⟩
    exact q C fun A a k s => b ⟨A,a,k,s⟩

theorem global_bound (conn : Connected G)
    (q : ∀ r C, Quiet G r C → Account G r C) {t : Nat} (_pos : 1 ≤ t) :
    piK G conn t ≤ 3 * G.order / 2 + 8*t - 6 := by
  apply piK_le_of_upper
  intro r C m
  obtain ⟨h,⟨E,d,e⟩,s⟩ := strip (q r) C
  have : 1 ≤ G.order := List.length_pos_of_mem (G.complete r)
  exact ⟨E,d,by omega⟩

theorem combine {a b : Nat} (p : Delivers G A x a) (q : Delivers G B x b) :
    Delivers G (addBoard A B) x (a+b) :=
  (delivers_split G _ _ _ _).mpr ⟨_,_,leBoard_refl _,p,q⟩

theorem forward {a b : Nat} (p : Delivers G A x a) (e : G.adj x y) (k : 2*b ≤ a) :
    Delivers G A y b := by
  obtain ⟨E,d,l⟩ := p
  obtain ⟨D,h,j⟩ := delivers_of_walkLen G (B := E) (k := b) (.step e (.refl y))
    (by simp; omega)
  exact ⟨D,reach_trans d h,j⟩

theorem feed (p : Solves G A x) (q : Solves G (addBoard B (single x 1)) r) :
    Solves G (addBoard B A) r := by
  obtain ⟨E,d,e⟩ := p
  have m : leBoard (addBoard B (single x 1)) (addBoard B E) := by
    intro i; simp only [addBoard,single]; split <;> first | omega | subst i; omega
  obtain ⟨D,h,k⟩ := solves_mono G m q
  exact ⟨D,reach_trans (reach_add_left G B d) h,k⟩

def Short (G : Graph V) := ∀ x y, ∃ i, i ≤ 3 ∧ WalkLen G x y i

theorem route (diam : Short G) (p : Delivers G A x 4) (w : V) :
    Solves G A w ∨ ∃ v u, G.adj x v ∧ G.adj v u ∧ G.adj u w ∧
      Delivers G A v 2 ∧ Solves G A u ∧ ¬ G.adj v w ∧ v ≠ w := by
  by_cases h : Solves G A w
  · exact .inl h
  obtain ⟨d,k,s⟩ := diam x w
  cases s with
  | refl => obtain ⟨E,a,b⟩ := p; exact .inl ⟨E,a,by omega⟩
  | @step _ v _ i xv rem =>
    have p2 := forward p xv (b := 2) (by decide)
    cases rem with
    | refl => obtain ⟨E,a,b⟩ := p2; exact .inl ⟨E,a,by omega⟩
    | @step _ u _ j vu tail =>
      have p1 := forward p2 vu (b := 1) (by decide)
      cases tail with
      | refl => exact .inl p1
      | step uw last =>
        cases last with
        | step => omega
        | refl =>
          refine .inr ⟨v,u,xv,vu,uw,p2,p1,fun e => h (forward p2 e (by decide)),?_⟩
          intro ev; subst v; obtain ⟨E,a,b⟩ := p2; exact h ⟨E,a,by omega⟩

/-- A branch is described by its middle, total child pairs, child count
and count of odd children. These coordinates avoid enumerating trees. -/
structure Shape where
  c : Nat
  b : Nat
  l : Nat
  o : Nat
  parity : o ≤ l
  retained : l ≤ b
  empty : l = 0 → b = 0
  cap : c + b ≤ 3

namespace Shape
def units (s : Shape) := s.c+s.b
def size (s : Shape) := 1+s.l+(if s.units ≥ 2 then 1 else 0)
def load (s : Shape) := s.c+2*s.b+s.o
def excess (s : Shape) := 2*s.load-3*s.size
variable (s : Shape)
theorem classification :
    s.excess ≤ 5 ∧
    (0 < s.excess → 2 ≤ s.units ∧ 1 ≤ s.l ∧ s.l ≤ s.o+1) ∧
    (0 < s.excess → s.units ≤ 2 →
      s.c = 0 ∧ s.b = 2 ∧ s.l = 1 ∧ s.o = 1 ∧ s.load = 5 ∧ s.excess = 1) ∧
    (4 ≤ s.excess → s.c = 0 ∧ s.b = 3 ∧ s.o = s.l ∧
      ((s.l = 1 ∧ s.load = 7 ∧ s.excess = 5) ∨
       (s.l = 2 ∧ s.load = 8 ∧ s.excess = 4))) ∧
    (3 ≤ s.excess → s.o < s.l →
      s.c = 0 ∧ s.b = 3 ∧ s.l = 1 ∧ s.o = 0 ∧ s.load = 6 ∧ s.excess = 3) := by
  have := s.cap
  have := s.empty
  have := s.parity
  have := s.retained
  unfold excess size load units
  split <;> omega
end Shape
end ThreeOrder
