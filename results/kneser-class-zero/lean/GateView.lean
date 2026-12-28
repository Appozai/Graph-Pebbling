import Gate128
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 30000000
set_option maxRecDepth 6000

def parent (i : Idx) (x : Pt) : Pt :=
  match i with
  | 0 => (data0 x).2.1
  | 1 => (data1 x).2.1
  | 2 => (data2 x).2.1
  | 3 => (data3 x).2.1
  | 4 => (data4 x).2.1

theorem levels : ∀ i x, (chart i x=4 → disj x (parent i x) ∧ chart i (parent i x)=8) ∧
    (chart i x=8 → disj x (hub i)) := by unfold disj; decide

theorem four : ∀ i, total graph.verts (fun x => if chart i x=8 then 1 else 0)=4 := by decide
theorem gates_hit : ∀ i, disj (hub i) 0 := by unfold disj; decide

variable {V : Type} [DecidableEq V] {C B : Board Pt}

/-- A simultaneous distribution from disjoint original piles. -/
def collect (G : Graph V) (p : V → Board V) : Board V := fun z => total G.verts (fun x => p x z)

theorem realize_all (G : Graph V) (F : Board V) (p : V → Board V)
    (ok : ∀ x, CoversDist G (single x (F x)) (p x)) :
    CoversDist G F (collect G p) := by
  have all (xs : List V) : CoversDist G (fun z => total xs (fun x => single x (F x) z))
      (fun z => total xs (fun x => p x z)) := by
    induction xs with
    | nil => exact ⟨_,.refl _,fun _ => Nat.le_refl _⟩
    | cons x xs ih => exact coversDist_add G (ok x) ih
  have eq : (fun z => total G.verts (fun x => single x (F x) z))=F := by
    funext z
    have h : (fun x => single x (F x) z) = fun x => if x=z then F z else 0 := by
      funext x; by_cases t : x=z <;> simp [single,t] <;> grind
    rw [h,total_ite_eq G.nodup (G.complete z)]
  have := all G.verts
  rwa [eq] at this

omit [DecidableEq V] in
theorem mass_collect (G : Graph V) (p : V → Board V) :
    mass G (collect G p) = total G.verts (fun x => mass G (p x)) := by
  suffices ∀ xs, mass G (fun z => total xs (fun x => p x z)) = total xs (fun x => mass G (p x)) from this _
  intro xs; induction xs with
  | nil => exact total_zero_of_all_zero (fun _ _ => rfl)
  | cons x xs ih =>
    change mass G (addBoard (p x) (fun z => total xs (fun t => p t z))) = _
    rw [mass_add,ih]; rfl

theorem descend (h : Losing C) (a : CoversDist graph C B) : Losing B := by
  obtain ⟨D,t,k⟩ := a
  intro b
  obtain ⟨E,u,v⟩ := solves_mono graph k b
  exact h ⟨_,reach_trans t u,v⟩

theorem packet_move (x y : Pt) (e : graph.adj x y) (n : Nat) :
    CoversDist graph (single x n) (single y (n/2)) := by
  apply coversDist_mono graph (A:=single x (2*(n/2)))
  · intro v; unfold single; split <;> omega
  exact ⟨_,reach_edge_push graph e (n/2),fun _ => Nat.le_refl _⟩

def packet (i : Idx) (C : Board Pt) (x : Pt) :=
  if chart i x=4 then single (parent i x) (C x/2)
  else if chart i x=8 ∨ chart i x=16 then single x (C x) else fun _ => 0

def view (i : Idx) (C : Board Pt) := collect graph (packet i C)
def sideScore (i : Idx) (C : Board Pt) := mass graph (view i C)+C (hub i)

theorem projected (h : Losing C) (i : Idx) : Losing (view i C) := by
  apply descend h
  apply realize_all
  intro x
  unfold packet
  split
  · rename_i a; exact packet_move _ _ ((levels i x).1 a).1 _
  split
  · exact ⟨_,.refl _,fun _ => Nat.le_refl _⟩
  exact ⟨_,.refl _,fun _ => Nat.zero_le _⟩

theorem at_gate (i : Idx) (C : Board Pt) : view i C (hub i) = C (hub i) := by
  have t := (sizes i).1
  have e : (fun x => packet i C x (hub i)) = fun x => if x=hub i then C (hub i) else 0 := by
    funext x
    by_cases j : x=hub i
    · subst x; simp [packet,t,single]
    by_cases q : chart i x=4
    · have n : hub i ≠ parent i x := by
        have a := ((levels i x).1 q).2
        intro d; rw [←d] at a; omega
      simp [packet,q,j,n,single]
    simp [packet,q,j]; split <;> simp [single,Ne.symm j]
  unfold view collect
  rw [e,total_ite_eq graph.nodup (graph.complete _)]

theorem supported (i : Idx) {x : Pt} (b : chart i x ≠ 8) (g : x ≠ hub i) :
    view i C x = 0 := by
  apply total_zero_of_all_zero
  intro y _
  unfold packet
  split
  · rename_i q
    have n : x ≠ parent i y := fun j => b (j ▸ ((levels i y).1 q).2)
    simp [single,n]
  split
  · rename_i t
    have n : x ≠ y := by
      intro e; subst y
      have a : chart i x=16 := t.resolve_left b
      rcases ((sizes i).2 x).1 with l|l|l|l
      · omega
      · omega
      · omega
      exact g l.2
    simp [single,n]
  rfl
end Prepub.K94.Packing
