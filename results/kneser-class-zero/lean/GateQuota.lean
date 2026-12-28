import GateView
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {C : Board Pt}

def payOne (i : Idx) (B : Board Pt) (x : Pt) :=
  if x=hub i then B x else if chart i x=8 then B x/2 else 0

theorem capacity (i : Idx) (h : Losing C) : mass graph (payOne i C) ≤ 1 := by
  let p x := single (hub i) (payOne i C x)
  have m : CoversDist graph C (collect graph p) := by
    apply realize_all
    intro x
    unfold p payOne
    by_cases z : x=hub i
    · subst x; simp only [↓reduceIte]; exact ⟨_,.refl _,fun _ => Nat.le_refl _⟩
    rw [ite_eq_right z]
    split
    · rename_i e; exact packet_move _ _ ((levels i x).2 e) _
    refine ⟨_,.refl _,?_⟩
    intro v; simp [single]
  have v : collect graph p (hub i)=mass graph (payOne i C) := by simp [collect,p,single,mass]
  apply Nat.le_of_not_gt; intro b
  apply descend h m
  have l : leBoard (single (hub i) 2) (collect graph p) := by
    intro x; by_cases e : x=hub i
    · subst x; simp [single,v]; omega
    simp [single,e]
  exact solves_mono graph l ⟨_,reach_edge_push graph (gates_hit i) 1,by simp [single]⟩

def parityAt (i : Idx) (C : Board Pt) (x : Pt) := if chart i x=8 then view i C x%2 else 0

theorem decomposition (i : Idx) (C : Board Pt) :
    sideScore i C = 2*mass graph (payOne i (view i C)) + mass graph (parityAt i C) := by
  unfold sideScore
  rw [←mass_single graph (hub i) (C (hub i))]
  unfold mass; rw [←total_add,←total_scale_left,←total_add]
  apply total_congr; intro x _
  by_cases e : x=hub i
  · subst x; simp [payOne,at_gate,single,parityAt,(sizes i).1]; omega
  by_cases v : chart i x=8
  · simp only [payOne,single,parityAt,v,e,↓reduceIte]; omega
  simp [payOne,parityAt,e,v,single,supported i v e]

theorem side_bound (i : Idx) (h : Losing C) :
    sideScore i C ≤ 6 ∧ (sideScore i C=6 → ∀ x, chart i x=8 → view i C x % 2=1) := by
  have d := decomposition i C
  have p := capacity i (projected h i)
  let xs (x : Pt) := if chart i x=8 then 1 else 0
  have eq : mass graph xs=4 := four i
  have l : leBoard (parityAt i C) xs := by intro x; unfold parityAt xs; split <;> omega
  have := mass_mono graph l
  refine ⟨by omega,?_⟩
  intro full x r
  apply Classical.byContradiction; intro no
  have b : leBoard (addBoard (parityAt i C) (single x 1)) xs := by
    intro y
    by_cases j : y=x
    · subst y; simp [addBoard,parityAt,single,r,xs]; omega
    simpa [addBoard,single,j] using l y
  have a := mass_mono graph b
  rw [mass_add,mass_single] at a; omega
end Prepub.K94.Packing
