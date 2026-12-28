import SweepBound
open GraphPebbling.Core
namespace LayerMoves

def sum (n : Nat) (f : Nat → Nat) := total (List.range n) f
@[simp] theorem sum_zero (f : Nat → Nat) : sum 0 f = 0 := rfl
theorem sum_step (n : Nat) (f : Nat → Nat) : sum (n+1) f = sum n f + f n := by
  simp [sum,List.range_succ,total_append]

theorem split_sum {i n : Nat} (h : i < n) (f : Nat → Nat) :
    sum n f = sum i f + f i + sum (n-1-i) (fun x => f (n-1-x)) := by
  induction i using Nat.strongRecOn generalizing n with
  | ind i ih =>
    suffices aux : ∀ j, j ≤ n → sum n f =
        sum (n-j) f + sum j (fun x => f (n-1-x)) by
      have he := aux (n-1-i) (by omega)
      rw [show n-(n-1-i) = i+1 by omega,sum_step] at he
      exact he
    intro j hj
    induction j with
    | zero => simp
    | succ j hi =>
      have hh := hi (by omega)
      rw [show n-j = n-(j+1)+1 by omega,sum_step] at hh
      rw [sum_step,show n-1-j = n-(j+1) by omega]
      omega

variable {V : Type} [DecidableEq V] {G : Graph V} {D w : Nat}

/-- A spine with singleton ends, complete joins and internal cliques.
Vertices not on the spine may have arbitrary other edges. -/
structure Chain (G : Graph V) (D w : Nat) where
  l : Nat → List V
  o : V
  z : V
  start : l 0 = [o]
  finish : l D = [z]
  wide : Wide D w 0
  size : 16 ≤ w
  widths : ∀ i, 0 < i → i < D → w ≤ (l i).length
  edges : ∀ i, i < D → ∀ u ∈ l i, ∀ v ∈ l (i+1), G.adj u v
  clique : ∀ i, 0 < i → i < D → ∀ u ∈ l i, ∀ v ∈ l i, u ≠ v → G.adj u v

namespace Chain
variable (H : Chain G D w)

def row (i : Nat) := H.l (i+1)
def width (i : Nat) := (H.row i).length
def W := sum (D-1) H.width
def base (C : Board V) (i : Nat) := total (H.row i) C
def baseMass (C : Board V) := C H.o + C H.z + sum (D-1) (H.base C)
def baseBoard (C : Board V) (x : V) := single H.o (C H.o) x + single H.z (C H.z) x +
    sum (D-1) (fun i => load C (H.row i) x)

/-- A single allocation of extra stock, routed to the internal layers.
Destinations within each layer are chosen by the subsequent play. -/
structure Inputs (H : Chain G D w) where
  feed : ∀ i, Feed G (H.row i)
  cheap : ∀ i, i < D-1 → i = 0 ∨ i+2 = D → (feed i).u = 0
  dear : ∀ i, i < D-1 → i ≤ 1 ∨ D ≤ i+3 → (feed i).v = 0

namespace Inputs
variable {H} (F : Inputs H)

def charge (i : Nat) := 2*(F.feed i).u+4*(F.feed i).v
def cost := sum (D-1) F.charge
def stock (x : V) := sum (D-1) (fun i => (F.feed i).stock x)
def amount (C : Board V) (i : Nat) := H.base C i + F.charge i
def useAt (C : Board V) (x : V) (i : Nat) := load C (H.row i) x + (F.feed i).stock x
def budget (C : Board V) := leBoard (addBoard (H.baseBoard C) F.stock) C
def upper (C : Board V) := H.baseMass C + F.cost

theorem upper_eq (C : Board V) :
    F.upper C = C H.o + C H.z + sum (D-1) (F.amount C) := by
  unfold upper baseMass amount cost sum
  rw [total_add,Nat.add_assoc (C H.o + C H.z)]

theorem use_le {C : Board V} (hb : F.budget C) (x : V) :
    single H.o (C H.o) x + single H.z (C H.z) x +
    sum (D-1) (F.useAt C x) ≤ C x := by
  have h := hb x
  unfold useAt sum
  rw [total_add,← Nat.add_assoc]
  exact h

def leftStock (C : Board V) (i : Nat) (x : V) :=
  single H.o (C H.o) x + sum i (F.useAt C x)

def rightStock (C : Board V) (i : Nat) (x : V) :=
  single H.z (C H.z) x + sum i (fun k => F.useAt C x (D-2-k))

theorem left (C : Board V) (i : Nat) (hi : i < D) :
    ∃ P, Arm G w (H.l (i+1)) (F.leftStock C i) (C H.o) i
      (sum i H.width) (C H.o + sum i (F.amount C)) P := by
  induction i with
  | zero =>
    simp only [sum_zero,Nat.add_zero]
    have eq : F.leftStock C 0 = single H.o (C H.o) := by funext x; simp [leftStock]
    rw [eq]
    exact ⟨_,.start _ _ _ (H.edges 0 hi _ (by rw [H.start]; simp))⟩
  | succ i ih =>
    obtain ⟨P,a⟩ := ih (by omega)
    have hw := H.widths (i+1) (by omega) hi
    have hne : H.l (i+1) ≠ [] := by
      have := H.size; intro e; simp [e] at hw; omega
    have b := a.extend C (F.feed i) _ hne hw (H.edges (i+1) hi)
      (fun h => F.cheap i (by omega) (.inl h)) (fun h => F.dear i (by omega) (.inl h))
    have eq : F.leftStock C (i+1) = addBoard (load C (H.l (i+1)))
        (addBoard (F.leftStock C i) (F.feed i).stock) := by
      funext x; simp only [leftStock,sum_step,addBoard,useAt,row]; omega
    rw [eq,sum_step,sum_step]
    have em : C H.o + (sum i (F.amount C) + F.amount C i) =
        C H.o + sum i (F.amount C) + total (H.l (i+1)) C + 2*(F.feed i).u + 4*(F.feed i).v := by
      unfold amount base row charge; omega
    rw [em]
    exact ⟨_,b⟩

theorem right (C : Board V) (i : Nat) (hi : i < D) :
    ∃ P, Arm G w (H.l (D-1-i)) (F.rightStock C i) (C H.z) i
      (sum i (fun k => H.width (D-2-k)))
      (C H.z + sum i (fun k => F.amount C (D-2-k))) P := by
  induction i with
  | zero =>
    simp only [sum_zero,Nat.add_zero,Nat.sub_zero]
    have eq : F.rightStock C 0 = single H.z (C H.z) := by funext x; simp [rightStock]
    rw [eq]
    refine ⟨_,.start _ _ _ ?_⟩
    intro v hv
    exact G.symm (H.edges (D-1) (by omega) v hv _ (by
      rw [show D-1+1 = D by omega,H.finish]; simp))
  | succ i ih =>
    obtain ⟨P,a⟩ := ih (by omega)
    let j := D-2-i
    have ej : D-1-i = j+1 := by unfold j; omega
    have ej' : D-1-(i+1) = j := by unfold j; omega
    rw [ej] at a
    have hw := H.widths (j+1) (by omega) (by omega)
    have hne : H.l (j+1) ≠ [] := by
      have := H.size; intro e; simp [e] at hw; omega
    have b := a.extend C (F.feed j) (H.l j) hne hw
      (fun x hx v hv => G.symm (H.edges j (by omega) v hv x hx))
      (fun h => F.cheap j (by omega) (.inr (by omega)))
      (fun h => F.dear j (by omega) (.inr (by omega)))
    have eq : F.rightStock C (i+1) = addBoard (load C (H.l (j+1)))
        (addBoard (F.rightStock C i) (F.feed j).stock) := by
      funext x; simp only [rightStock,sum_step,addBoard,useAt,row,j]; omega
    rw [eq,ej',sum_step,sum_step]
    have em : C H.z + (sum i (fun k => F.amount C (D-2-k)) + F.amount C j) =
        C H.z + sum i (fun k => F.amount C (D-2-k)) + total (H.l (j+1)) C +
          2*(F.feed j).u + 4*(F.feed j).v := by
      unfold amount base row charge; omega
    rw [em]
    exact ⟨_,b⟩

end Inputs
end Chain
end LayerMoves
