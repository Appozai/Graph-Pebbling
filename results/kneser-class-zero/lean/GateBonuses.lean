import GatePartition
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
variable {C : Board Pt} {i : Idx} {x y : Pt}
def bandAt (i : Idx) : Band (chart i) :=
  match i with
  | 0 => band0
  | 1 => band1
  | 2 => band2
  | 3 => band3
  | 4 => band4

theorem m_on (h : Losing C) (a : chart i x=2) (b : 4 ≤ C x) :
    4 ≤ margin C i ∧ (6 ≤ C x → 8 ≤ margin C i) := by
  obtain ⟨u,v,ne,l,r,w,z⟩ := ((bandAt i).path x a).1
  have := rank_upgrade (d:=2) (loss:=2) (frames i) (ok i) h ne w z l r
    (by decide) (by omega) b (by omega)
  unfold margin cost
  refine ⟨by omega,?_⟩
  intro hi
  have := rank_upgrade (d:=2) (loss:=0) (frames i) (ok i) h ne w z l r
    (by decide) (by omega) b (by omega)
  omega

theorem m_off (h : Losing C) (a : chart i x=1) (b : 8 ≤ C x) :
    6 ≤ margin C i := by
  obtain ⟨y,z,_,adj,_,on,_⟩ := (ok i).strategy.choice x a
  obtain ⟨u,v,ne,l,r,w,t⟩ := ((bandAt i).path y on).1
  have := rank_upgrade (d:=3) (loss:=1) (frames i) (ok i) h ne w t
    (.step adj l) (.step adj r) (by decide) (by omega) b (by omega)
  unfold margin cost; omega

theorem m_odd (h : Losing C) (a : chart i x=1) (b : 6 ≤ C x)
    (e : graph.adj x y) (on : chart i y=2) (odd : C y%2=1) : 6 ≤ margin C i := by
  obtain ⟨u,v,ne,l,r,w,t⟩ := ((bandAt i).path y on).1
  let A := addBoard (single x 6) (single y 1)
  have n : x ≠ y := by rintro rfl; omega
  have go : Reach graph A (single y 4) := by
    have q := reach_add_right graph (single y 1) (reach_edge_push graph e 3)
    rw [show addBoard (single y 3) (single y 1) = single y 4 by
      funext z; simp [addBoard,single];split <;> rfl] at q
    exact q
  let g : Fork Pt := ⟨u,v,A⟩
  have use : Usable graph (chart i) g := by
    refine ⟨ne,show 1 < chart i u by omega,show chart i v=chart i u by omega,?_,?_,
      reach_trans go (reach_walk_push graph l 1),reach_trans go (reach_walk_push graph r 1)⟩
    · change wt graph (chart i) A = chart i u
      rw [w,show wt graph (chart i) A = _ from wt_add graph (chart i) (single x 6) (single y 1),
        wt_one,on]
      have eq : (fun z => chart i z*single x 6 z) = single x 6 := by
        funext z; by_cases q : z=x <;> simp [single,q,a]
      unfold wt; rw [eq,mass_single]
    intro z hz
    have q : z ≠ y := by rintro rfl; omega
    change A z%2=0; simp [A,addBoard,single,q];split <;> decide
  have aff : leBoard A C := by
    intro z; by_cases u : z=x
    · subst z; simp [A,addBoard,single,n,b]
    by_cases v : z=y
    · subst z; simp [A,addBoard,single,u];omega
    simp [A,addBoard,single,u,v]
  have a1 := extra_rank (frames i) (ok i) h (x:=x) (loss:=1) use w aff (by
    intro z
    by_cases u : z=x
    · subst z; simp [value,g,A,addBoard,single,n,a]; split <;> omega
    by_cases v : z=y
    · subst z; simp [value,g,A,addBoard,single,u]; split <;> split <;> omega
    simp [value,g,A,addBoard,single,u,v])
  unfold margin cost; omega

theorem count_on (x : Pt) (a : net x=7) : sumFive (fun i => chart i x)=7 := a

theorem bonus_big (h : Losing C) (a : net x=7) (b : 8 ≤ C x) : 34 ≤ J C := by
  have t := five_mono (f:=fun i => 4+2*chart i x) (g:=margin C) (by
    intro i
    rcases low_far x a i with r|r
    · have := m_off h r b; omega
    have := (m_on h r (by omega)).2 (by omega); omega)
  have := count_on x a; unfold J; simp only [sumFive] at *; omega

theorem bonus_four (h : Losing C) (a : net x=7) (b : 4 ≤ C x) :
    8 ≤ J C ∧ (6 ≤ C x → 16 ≤ J C) := by
  have q (n : Nat) (k : ∀ i, chart i x=2 → n ≤ margin C i) :
      2*n ≤ J C := by
    have a1 : sumFive (fun i => chart i x-1) = 2 := by
      have := count_on x a
      have := low_far x a 0; have := low_far x a 1; have := low_far x a 2
      have := low_far x a 3; have := low_far x a 4; simp only [sumFive] at *; omega
    have t := five_mono (f:=fun i => (chart i x-1)*n) (g:=margin C) (by
      intro i; rcases low_far x a i with r|r
      · simp [r]
      simpa [r] using k i r)
    unfold J; unfold sumFive at *
    rw [←a1]; simp only [Nat.add_mul]; exact t
  exact ⟨q 4 (fun _ r => (m_on h r b).1),fun d => q 8 (fun _ r => (m_on h r b).2 d)⟩
end Prepub.K94.Packing
