import GateTotals
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {C D : Board Pt} {i : Idx}

theorem ledger_step {x y : Pt} (g : x ≠ y) (_a : D x+2=C x) (_b : D y=C y+1)
    (m : ∀ z, z ≠ x → z ≠ y → D z=C z)
    (f : Pt → Nat → Nat) (p q : Nat) (loss : f x (D x)+p=f x (C x)) (gain : f y (D y)=f y (C y)+q) :
    mass graph (fun z => f z (D z))+p=mass graph (fun z => f z (C z))+q := by
  have e : addBoard (fun z => f z (D z)) (single x p) =
      addBoard (fun z => f z (C z)) (single y q) := by
    funext z
    by_cases r : z=x
    · subst z; simp [addBoard,single,g,loss]
    by_cases t : z=y
    · subst z; simp [addBoard,single,r,gain]
    simp [addBoard,single,r,t,m z r t]
  have := congrArg (mass graph) e
  rwa [mass_add,mass_add,mass_single,mass_single] at this

theorem score_step {x y : Pt} (g : x ≠ y) (a : D x+2=C x) (b : D y=C y+1)
    (m : ∀ z, z ≠ x → z ≠ y → D z=C z)
    (p q : Nat) (sx : chart i x ≠ 16) (sy : chart i y ≠ 16)
    (loss : pts (chart i x) (D x)+p=pts (chart i x) (C x))
    (gain : pts (chart i y) (D y)=pts (chart i y) (C y)+q) :
    sideScore i D+p=sideScore i C+q := by
  have l := ledger_step g a b m (fun z => pts (chart i z)) p q loss gain
  have z := (sizes i).1
  have e := m (hub i) (by rintro rfl;omega) (by rintro rfl; omega)
  unfold sideScore; rw [projected_total,projected_total,e]
  omega

theorem enter_top (h : Losing C) (full : sideScore i C=6)
    {x y : Pt} (a : chart i x=0) (b : chart i y=4) (e : graph.adj x y) (odd : C y%2=1) :
    C x ≤ 1 := by
  apply Nat.le_of_not_gt; intro big
  obtain ⟨D,bad,k,j,m⟩ := step h e big
  have z := score_step (i:=i) (by rintro rfl; omega) k j m 0 1 (by omega) (by omega)
    (by simp [pts,a]) (by simp [pts,b,j]; omega)
  have := (side_bound i bad).1
  omega

theorem same_top (f : Fixed (chart i) C D) : sideScore i D=sideScore i C := by
  have e : (fun x => pts (chart i x) (D x)) = (fun x => pts (chart i x) (C x)) := by
    funext x
    by_cases t : 0 < chart i x
    · rw [f x t]
    simp [pts,show chart i x=0 by omega]
  unfold sideScore; rw [projected_total,projected_total,e,f (hub i) (by rw [(sizes i).1];decide)]

theorem lock_top {j : Idx} (ij : i ≠ j) (q : sideScore j C=6) (n : ¬ Meeting C i j) :
    Shut (chart i) (chart j) C := by
  intro A bad f x wx
  obtain ⟨a,b,c,d⟩ := cross i j ij x wx
  have v : C (bridge x j)%2=1 := by
    have z : C (bridge x j)%2 ≠ 0 := fun y => n ⟨_,b,c,y⟩
    omega
  exact enter_top bad ((same_top f).trans q) a c d (by rw [f _ (by omega),v])

theorem even_end (h : Losing C) (full : sideScore i C=6) (empty : C (hub i)=0)
    (idle : ∀ x, chart i x=4 → C x ≤ 1) (low : ∀ x, chart i x=8 → C x ≤ 2) : False := by
  have v : ∀ x, chart i x=8 → view i C x=C x := by
    intro x a
    have e : (fun z => packet i C z x) = (fun z => if z=x then C x else 0) := by
      funext z
      by_cases t : z=x
      · subst z; simp [packet,single,a]
      unfold packet
      split
      · rename_i q; have := idle z q
        simp [single,show C z/2=0 by omega]
      split <;> simp [single,Ne.symm t]
    unfold view collect; rw [e,total_ite_eq graph.nodup (graph.complete x)]
  have le : leBoard (view i C) (fun x => if chart i x=8 then 1 else 0) := by
    intro x
    by_cases a : chart i x=8
    · have := (side_bound i h).2 full x a
      rw [v x a] at this ⊢
      simp only [a,↓reduceIte]; have := low x a; omega
    by_cases j : x=hub i
    · subst x; rw [at_gate,empty]; exact Nat.zero_le _
    rw [supported i a j]; exact Nat.zero_le _
  have t : mass graph (view i C) ≤ 4 := Nat.le_trans (mass_mono graph le) (Nat.le_of_eq (four i))
  unfold sideScore at full; omega
end Prepub.K94.Packing
