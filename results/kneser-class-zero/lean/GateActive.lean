import GateLedger
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {C : Board Pt}

theorem empty_cost {x : Pt} (j : net x=7) (e : C x%2 ≠ 1) :
    1 ≤ mass graph (zEven C) := by
  have h := le_total_of_mem (f:=zEven C) (graph.complete x)
  unfold zEven at h; rw [ite_eq_left j] at h; unfold mass zEven; omega

theorem alternative (x : Pt) (j : net x=7) (w : Board Pt)
    (v : w=w0 ∨ w=w1 ∨ w=w2 ∨ w=w3 ∨ w=w4) (e : w x=1) :
    ∃ y, validNbr x y ∧ w y=2 := by
  have check : ∀ x, net x=7 →
      let a := (neighbors x).1
      let b := (neighbors x).2.1
      (w0 x=1 → w0 a=2 ∨ w0 b=2) ∧
      (w1 x=1 → w1 a=2 ∨ w1 b=2) ∧
      (w2 x=1 → w2 a=2 ∨ w2 b=2) ∧
      (w3 x=1 → w3 a=2 ∨ w3 b=2) ∧
      (w4 x=1 → w4 a=2 ∨ w4 b=2) := by decide
  obtain ⟨s,t,u,k,l⟩ := check x j
  obtain ⟨_,_,_,a,b,_⟩ := three_neighbors x j
  have r : w (neighbors x).1=2 ∨ w (neighbors x).2.1=2 := by
    rcases v with rfl|rfl|rfl|rfl|rfl
    · exact s e
    · exact t e
    · exact u e
    · exact k e
    exact l e
  exact r.elim (fun i => ⟨_,a,i⟩) (fun i => ⟨_,b,i⟩)

theorem dense (h : ¬ Solves graph C 0) {x : Pt} (j : net x=7) (b : 2 ≤ C x)
    (z : mass graph (zEven C)=0) : bill C ≤ 954 := by
  have line (w : Board Pt) (s : Certified w) (low : w x=1 ∨ w x=2)
      (v : w=w0 ∨ w=w1 ∨ w=w2 ∨ w=w3 ∨ w=w4) : tally w C + 2*w x ≤ 188+4*w x := by
    rcases low with one|two
    · obtain ⟨y,n,r⟩ := alternative x j w v one
      have odd : C y%2=1 := Classical.byContradiction (fun no => by have := empty_cost n.1 no; omega)
      have := adjacent s h n.2.1 b odd one r
      omega
    have := active s h (.inr two) b
    omega
  obtain ⟨a,c,d,e,f⟩ := (low_props x j).1
  have := line w0 ok0 a (by simp)
  have := line w1 ok1 c (by simp)
  have := line w2 ok2 d (by simp)
  have := line w3 ok3 e (by simp)
  have := line w4 ok4 f (by simp)
  unfold bill; unfold net at j; omega

theorem live_loss (h : ¬ Solves graph C 0) {x : Pt} (j : net x=7) (b : 2 ≤ C x) :
    8*mass graph C + 26 + mass graph (excess C) ≤ 1040+2*mass graph (zPairs C) := by
  have a := accounting h
  by_cases z : mass graph (zEven C)=0
  · have := dense h j b z; omega
  by_cases y : ∃ y, validNbr x y ∧ C y%2=1
  · obtain ⟨y,r,v⟩ := y
    have := upper_extra h j b r.2.1 r.2.2 r.1 v; omega
  have u := upper_active h j b
  obtain ⟨i,k,l,r,s,t⟩ := three_neighbors x j
  have cost {v} (m : validNbr x v) : zEven C v = 1 := by
    have q : C v%2 ≠ 1 := fun e => y ⟨_,m,e⟩
    unfold zEven; rw [ite_eq_left m.1]; omega
  generalize (neighbors x).1 = d at *
  generalize (neighbors x).2.1 = e at *
  generalize (neighbors x).2.2 = f at *
  have le : leBoard (addBoard (addBoard (single d 1) (single e 1)) (single f 1)) (zEven C) := by
    intro v
    by_cases v1 : v=d
    · subst v; simp [addBoard,single,i,k,cost r]
    by_cases v2 : v=e
    · subst v; simp [addBoard,single,v1,l,cost s]
    by_cases v3 : v=f
    · subst v; simp [addBoard,single,v1,v2,cost t]
    simp [addBoard,single,v1,v2,v3]
  have := mass_mono graph le
  rw [mass_add,mass_add,mass_single,mass_single,mass_single] at this
  omega

theorem quiet (h : ¬ Solves graph C 0) (m : 128 ≤ mass graph C) :
    ∀ x, net x=7 → C x ≤ 1 := by
  have l := ledger h
  have c := cap_limit C
  have sm : ∀ x, net x=7 → C x < 8 := by
    intro x j; apply Nat.lt_of_not_ge; intro b; have := large h j b; omega
  have low : ∀ x, net x=7 → C x < 6 := by
    intro x j; apply Nat.lt_of_not_ge; intro b
    have := (medium h sm j (by omega)).2 b
    have := positive j (show 2 ≤ C x by omega)
    omega
  have tiny : ∀ x, net x=7 → C x < 4 := by
    intro x j; apply Nat.lt_of_not_ge; intro b
    have := (medium h sm j b).1
    have := bounded 2 low
    have := live_loss h j (by omega)
    omega
  intro x j
  apply Nat.le_of_not_gt; intro b
  have := bounded 1 tiny
  have := live_loss h j b
  omega
end Prepub.K94.Packing
